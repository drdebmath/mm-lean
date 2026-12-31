module

public import MobilityMatters.Assemble.Matter.Amoebot.Base
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# Programmable matter: the randomised amoebot engine

The amoebot engine of `Assemble/Matter/Amoebot/Base.lean` is deterministic: its programs flip no
coin, and it has no notion of probability.  The stochastic rows of the survey -- the Markov-chain
algorithms for **compression** ([Cannon2016Compression]), **alignment** ([Kedia2022Alignment]),
**bridging** ([AndresArroyo2018Bridging], [Oh2024Bridge]) and **separation**
([Cannon2019Separation]), the randomised **coating** of [Daymude2018Coating] and the randomised
**leader election** of [Derakhshandeh2015Leader], [Daymude2017Improved] and [Warner2026FaultTolerant]
-- need a program that flips coins and a scheduler that activates particles at random.  This file
is that engine (hub task #143, step-1 contract of 4 Dec 2026, approved 6 Dec 2026).

* **E1 instance** `RandInstance`: a `MatterInstance` with the number `q` of orientations and the
  initial spins (alignment), the land and the objects (bridging) and the crash times of the
  particles (fault-tolerant leader election).  The colour of `MatterInstance` is the colour of the
  separation family; it is visible to the particle (it is an argument of the initial state).
* **E2 program** `RandProgram k q`: the *Compute* phase returns a probability mass function on
  the action and the new state; it reads the states of the neighbouring particles.  The memory is
  constant: `k` states.  The *Look* and *Move* phases are those of the deterministic engine
  (`Matter.lookFrom`, `Matter.moveFrom`).
* **E3/E4 schedulers and laws.**
  (a) `uniStep`: the particle that acts is drawn uniformly at random -- the embedded jump chain of
  independent Poisson clocks of equal rate, the activation model of the Markov-chain papers;
  (b) `seqStep`: a sequential activation sequence fixed in advance (an **oblivious** adversary;
  DECLARED DEVIATION: the sources allow an adaptive adversary, so rows over (b) are stated with the
  note "oblivious adversary, weaker than the source" and are not booked PROVED as the source's
  row), with crashes.  `lawAt step c0 t` is the law of the configuration at time `t`.
* **E5 claim forms** `StationaryWhp` (S1), `WhpWithin` (S2) and `ExpectedWithin` (S3).
* **E6 goals** `Compressed`, `Aligned`, `Bridged` and `Separated`, each with its
  translation-invariance lemma, and `UniqueLeader`.
* **E7 sanity**: the never-moving program makes the law constant, and `StationaryWhp` then holds
  exactly for the goals that contain the start (non-vacuity both ways); a deterministic program
  embedded with `PMF.pure` has, on scheduler (b), the law `PMF.pure` of the configuration of the
  deterministic engine `execConf`; the alignment goal is not met at the start when the initial
  spins are not constant.
-/

namespace MobilityMatters.Assemble.Matter.Stochastic

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Schedule
open scoped ENNReal

/-! ## E1: the instance -/

/-- An **instance** of the randomised amoebot model: a `MatterInstance` and the data the
stochastic rows need.

* `q` and `spin0`: the number of orientations and the initial orientation (spin) of every
  particle ([Kedia2022Alignment], §3; the rows ask for `q ≥ 2`);
* `land` and `objects`: the land locations and the objects to bridge
  ([AndresArroyo2018Bridging], §1.3);
* `crash`: the round from which a particle has crashed, if it crashes (an oblivious crash
  schedule, [Warner2026FaultTolerant]).

The colour of separation is the field `colour` of the `MatterInstance`. -/
structure RandInstance extends MatterInstance where
  /-- the number of orientations (alignment) -/
  q : ℕ
  /-- the initial orientation of every particle (alignment) -/
  spin0 : Fin n → Fin q
  /-- the land locations (bridging) -/
  land : Set Node
  /-- the objects to bridge between (bridging) -/
  objects : Set Node
  /-- the round from which a particle has crashed, or `none` (fault-tolerant leader election) -/
  crash : Fin n → Option ℕ

/-- A **valid bridging instance** ([AndresArroyo2018Bridging], §1.3): (i) the objects and the
particles occupy land, (ii) the start connects the objects, and (iii) the start is connected.
"Connects the objects" is read as: the occupied nodes together with the objects form a connected
shape. -/
def RandInstance.BridgingValid (w : RandInstance) : Prop :=
  w.objects ⊆ w.land ∧ w.occupied ⊆ w.land ∧
    ConnectedShape (w.occupied ∪ w.objects) ∧ ConnectedShape w.occupied

/-! ## E2: the program -/

/-- A **randomised program** of the amoebot model with `k` states and `q` orientations.

* `init s b`: the initial state of a particle of initial spin `s` and colour `b`;
* `compute v s m`: from the view `v`, the own state `s` and the states `m` of the neighbouring
  particles (by local direction; `none` when no other particle is there), a probability mass
  function on the action and the new state -- the particle flips coins;
* `leader`: the states of a particle that believes it is the leader;
* `spin`: the orientation a state carries (alignment). -/
structure RandProgram (k q : ℕ) where
  /-- the initial state, from the initial spin and the colour -/
  init : Fin q → Bool → Fin k
  /-- the randomised *Compute* phase -/
  compute : AmpView → Fin k → (ZMod 6 → Option (Fin k)) → PMF (AmpAction × Fin k)
  /-- the leader states (leader election) -/
  leader : Fin k → Prop
  /-- the orientation a state carries (alignment) -/
  spin : Fin k → Fin q

/-- A **configuration** of the randomised engine: the shape and the state of every particle. -/
abbrev RConf (n k : ℕ) := Fin n → Amp × Fin k

/-- The **initial configuration** of a program on an instance. -/
def initConf (w : RandInstance) {k : ℕ} (P : RandProgram k w.q) : RConf w.n k :=
  fun i => (w.init i, P.init (w.spin0 i) (w.colour i))

/-- The **states of the neighbours** of particle `i` read in its local orientation `o`: in the
local direction `d`, the state of a particle other than `i` occupying the node seen there. -/
noncomputable def nbrStates {n k : ℕ} (c : RConf n k) (i : Fin n) (o : LocalOrientation) :
    ZMod 6 → Option (Fin k) := by
  classical
  exact fun d =>
    if h : ∃ j, j ≠ i ∧ (c i).1.neighbour o d ∈ (c j).1.occupied then
      some (c (Classical.choose h)).2
    else none

/-- One **activation** of particle `i` with local orientations `o`: Look (`lookFrom`), the
randomised Compute, and Move (`moveFrom`) -- the law of the next configuration. -/
noncomputable def actStep {n k q : ℕ} (P : RandProgram k q) (o : Fin n → LocalOrientation)
    (c : RConf n k) (i : Fin n) : PMF (RConf n k) :=
  (P.compute (lookFrom (fun j => (c j).1) (c i).1 (o i)) (c i).2 (nbrStates c i (o i))).map
    fun out => Function.update c i (moveFrom (fun j => (c j).1) (c i).1 (o i) out.1, out.2)

/-! ## E3/E4: the schedulers and the law at time `t` -/

/-- Scheduler (a), **uniform**: a particle drawn uniformly at random is activated.  This is the
embedded jump chain of independent Poisson clocks of equal rate ([Kedia2022Alignment], p. 7;
[Cannon2016Compression], §3.1; [AndresArroyo2018Bridging], Algorithm M;
[Cannon2019Separation], p. 8). -/
noncomputable def uniformFin (n : ℕ) [NeZero n] : PMF (Fin n) :=
  PMF.ofFintype (fun _ => ((n : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n))

/-- The uniform choice of a particle, written out (one particle with probability `1/n`). -/
noncomputable def uniStep {n k q : ℕ} [NeZero n] (P : RandProgram k q)
    (o : Fin n → LocalOrientation) (c : RConf n k) : PMF (RConf n k) :=
  (uniformFin n).bind (actStep P o c)

/-- A particle with crash time `t₀` has **crashed** by round `t` when `t₀ ≤ t`. -/
def crashedBy {n : ℕ} (crash : Fin n → Option ℕ) (t : ℕ) (i : Fin n) : Prop :=
  ∃ t₀, crash i = some t₀ ∧ t₀ ≤ t

/-- Scheduler (b), **sequential, fixed in advance**: in round `t` the particle `a t` acts with
the local orientations `adv t`, unless it has crashed; the probability is over the coins only.

DECLARED DEVIATION (coordinator ruling of 6 Dec 2026): the activation sequence is chosen before
the run (an **oblivious** adversary), weaker than the adaptive adversary of the sources; rows
over this scheduler carry the note "oblivious adversary, weaker than the source". -/
noncomputable def seqStep {n k q : ℕ} (P : RandProgram k q) (adv : ℕ → Fin n → LocalOrientation)
    (a : ℕ → Fin n) (crash : Fin n → Option ℕ) (t : ℕ) (c : RConf n k) : PMF (RConf n k) := by
  classical
  exact if crashedBy crash t (a t) then PMF.pure c else actStep P (adv t) c (a t)

/-- The round schedule of an activation sequence. -/
def schedOf {n : ℕ} (a : ℕ → Fin n) : RoundSchedule (Fin n) := fun t => {a t}

/-- An activation sequence is **fair** when every particle is activated infinitely often. -/
def FairActor {n : ℕ} (a : ℕ → Fin n) : Prop := ∀ i t, ∃ t', t ≤ t' ∧ a t' = i

/-- The **law at time `t`** of a chain with (time-dependent) transition `step`, started at
`c0`. -/
noncomputable def lawAt {α : Type*} (step : ℕ → α → PMF α) (c0 : α) : ℕ → PMF α
  | 0 => PMF.pure c0
  | t + 1 => (lawAt step c0 t).bind (step t)

@[simp] theorem lawAt_zero {α : Type*} (step : ℕ → α → PMF α) (c0 : α) :
    lawAt step c0 0 = PMF.pure c0 := rfl

theorem lawAt_succ {α : Type*} (step : ℕ → α → PMF α) (c0 : α) (t : ℕ) :
    lawAt step c0 (t + 1) = (lawAt step c0 t).bind (step t) := rfl

/-- The chain **augmented with a hit flag**: the flag records whether the goal has held at some
time so far. -/
noncomputable def hitStep {α : Type*} (step : ℕ → α → PMF α) (Goal : α → Prop) (t : ℕ)
    (x : α × Bool) : PMF (α × Bool) := by
  classical
  exact (step t x.1).map fun c => (c, x.2 || decide (Goal c))

/-- The probability that the goal has held at some time `≤ t`. -/
noncomputable def hitProb {α : Type*} (step : ℕ → α → PMF α) (Goal : α → Prop) (c0 : α)
    (t : ℕ) : ℝ≥0∞ := by
  classical
  exact (lawAt (hitStep step Goal) (c0, decide (Goal c0)) t).toOuterMeasure {x | x.2 = true}

/-! ## E5: the claim forms -/

/-- **S1, eventually in law.**  From every valid start, for every `ε > 0`, from some time on the
probability that the configuration is not good is at most `ζ + ε`.

This is a CONSEQUENCE of the papers' stationary-distribution statements ("a configuration drawn
from the stationary distribution is good with probability at least `1 - ζ`", together with the
convergence of the ergodic chain), not the stationary distribution itself: the papers' `π` lives on
configurations modulo translation, absolute configurations drift by translation, and every good
set used here is translation invariant (`Compressed.translate`, ...). -/
def StationaryWhp {α : Type*} (step : α → PMF α) (Valid : α → Prop) (Good : Set α)
    (ζ : ℝ≥0∞) : Prop :=
  ∀ c0, Valid c0 → ∀ ε : ℝ≥0∞, 0 < ε → ∃ T, ∀ t, T ≤ t →
    (lawAt (fun _ => step) c0 t).toOuterMeasure Goodᶜ ≤ ζ + ε

/-- **S2, with high probability within `T` asynchronous rounds.**  At every time by which `T`
epochs of the schedule `σ` (every particle activated once per epoch, `MatterEpochs`) have
completed, the goal has held with probability at least `1 - p`.  Rounds are counted from `s`
(the last crash, for [Warner2026FaultTolerant]).  If `σ` completes fewer than `T` epochs after
`s` the claim is vacuous, so rows must carry fairness (`FairActor`).  `MatterEpochs` counts every
scheduled particle, crashed ones included (a scheduled crashed particle counts as activated). -/
def WhpWithin {n : ℕ} {α : Type*} (σ : RoundSchedule (Fin n)) (step : ℕ → α → PMF α)
    (c0 : α) (Goal : α → Prop) (s T : ℕ) (p : ℝ≥0∞) : Prop :=
  ∀ u, MatterEpochs σ T s u → 1 - p ≤ hitProb step Goal c0 u

/-- **S3, expected time.**  The expected number of epochs before the goal holds is at most `B`,
in tail-sum form: for EVERY choice of times `e m` by which `m` epochs have completed, the
probabilities of not having reached the goal by these times sum to at most `B`.  Quantifying over
all such `e` includes the first completion times, which give the largest tails (coordinator fix at
acceptance, 8 Dec 2026: an existential `e` let the prover pick the latest time in each epoch
interval).  If the schedule completes fewer epochs the claim is vacuous: rows must carry fairness
(`FairActor`). -/
def ExpectedWithin {n : ℕ} {α : Type*} (σ : RoundSchedule (Fin n)) (step : ℕ → α → PMF α)
    (c0 : α) (Goal : α → Prop) (B : ℝ≥0∞) : Prop :=
  ∀ e : ℕ → ℕ, (∀ m, MatterEpochs σ m 0 (e m)) →
    ∑' m, (1 - hitProb step Goal c0 (e m)) ≤ B

/-! ## E6: the goals -/

/-- The nodes occupied in a configuration. -/
def occ {n k : ℕ} (c : RConf n k) : Finset Node :=
  (Finset.univ : Finset (Fin n)).biUnion fun i => (c i).1.occupied

/-- The number of times the lattice edge from `x` in direction `d` lies on the boundary of `S`:
the edge joins two nodes of `S`, and it is counted once for each of its two side nodes
`x + dirVec (d ± 1)` (the common neighbours of its ends) that is empty. -/
def bdryCount (S : Finset Node) (x : Node) (d : ZMod 6) : ℕ :=
  if x + dirVec d ∈ S then
    (if x + dirVec (d + 1) ∈ S then 0 else 1) + (if x + dirVec (d - 1) ∈ S then 0 else 1)
  else 0

/-- The **weighted perimeter** of a set of nodes for the edge weight `wt`: the summed weight of
the edges of its boundary walks, an edge counted once per side on which it faces an empty
triangle (the sum over directed edges counts every edge twice, hence the half).  For a connected
configuration with no holes this is the length of its boundary walk ([Cannon2016Compression],
§2; [AndresArroyo2018Bridging], §1.2); holes add their boundaries. -/
noncomputable def weightedPerimeter (wt : Node → Node → ℝ) (S : Finset Node) : ℝ :=
  (∑ x ∈ S, ∑ d : ZMod 6, (bdryCount S x d : ℝ) * wt x (x + dirVec d)) / 2

/-- The **perimeter**: every edge has weight one. -/
noncomputable def perimeter (S : Finset Node) : ℝ := weightedPerimeter (fun _ _ => 1) S

/-- The **minimum perimeter** of a connected configuration of `m` nodes. -/
noncomputable def pmin (m : ℕ) : ℝ :=
  sInf {p | ∃ S : Finset Node, S.card = m ∧ ConnectedShape (S : Set Node) ∧ perimeter S = p}

/-- **Compression** ([Cannon2016Compression], Def. 2.4): the perimeter is at most `α` times the
minimum perimeter of a connected configuration of as many nodes. -/
def Compressed {n k : ℕ} (α : ℝ) (c : RConf n k) : Prop :=
  perimeter (occ c) ≤ α * pmin (occ c).card

/-- The **edge weight of bridging** ([AndresArroyo2018Bridging], §1.2): `1` between land
locations, `cw > 1` between gap locations, `(1 + cw)/2` between land and gap. -/
noncomputable def bridgeWeight (land : Set Node) (cw : ℝ) (x y : Node) : ℝ := by
  classical
  exact if x ∈ land ∧ y ∈ land then 1 else if x ∉ land ∧ y ∉ land then cw else (1 + cw) / 2

/-- The **minimum weighted perimeter** of `m` nodes forming a connected configuration that,
with the objects, is connected. -/
noncomputable def pminW (land objects : Set Node) (cw : ℝ) (m : ℕ) : ℝ :=
  sInf {p | ∃ S : Finset Node, S.card = m ∧ ConnectedShape (S : Set Node) ∧
    ConnectedShape ((S : Set Node) ∪ objects) ∧ weightedPerimeter (bridgeWeight land cw) S = p}

/-- **Bridging** ([AndresArroyo2018Bridging], §1.3): the weighted perimeter is within a factor
`α` of its minimum possible value. -/
def Bridged {n k : ℕ} (land objects : Set Node) (cw α : ℝ) (c : RConf n k) : Prop :=
  weightedPerimeter (bridgeWeight land cw) (occ c) ≤
    α * pminW land objects cw (occ c).card

/-- **Alignment** ([Kedia2022Alignment], Def. 10): a configuration is `δ`-aligned when at least
`(1 - δ) n` particles carry the same orientation.  The row's "(1 - η)-aligned" is `δ = 1 - η`. -/
def Aligned {n k q : ℕ} (P : RandProgram k q) (δ : ℝ) (c : RConf n k) : Prop :=
  ∃ θ : Fin q, (1 - δ) * n ≤
    (((Finset.univ : Finset (Fin n)).filter fun i => P.spin (c i).2 = θ).card : ℝ)

/-- Two particles are **adjacent** when they occupy neighbouring nodes. -/
def PAdj {n k : ℕ} (c : RConf n k) (i j : Fin n) : Prop :=
  ∃ x ∈ (c i).1.occupied, ∃ y ∈ (c j).1.occupied, lattice.Adj x y

/-- **(β, δ)-separation** ([Cannon2019Separation], Def. 7.1, colour `c₁ = true`): there is a set
`R` of particles such that (1) at most `β √n` pairs of adjacent particles have one particle in
`R` and one outside, (2) the density of colour `c₁` in `R` is at least `1 - δ`, and (3) the
density of colour `c₁` outside `R` is at most `δ`. -/
def Separated {n k : ℕ} (col : Fin n → Bool) (β δ : ℝ) (c : RConf n k) : Prop := by
  classical
  exact ∃ R : Finset (Fin n),
    ((((R ×ˢ Rᶜ).filter fun p => PAdj c p.1 p.2).card : ℝ) ≤ β * Real.sqrt n) ∧
    (1 - δ) * R.card ≤ ((R.filter fun i => col i = true).card : ℝ) ∧
    ((Rᶜ.filter fun i => col i = true).card : ℝ) ≤ δ * (Rᶜ).card

/-- **Leader election**: exactly one particle is in a leader state. -/
def UniqueLeader {n k q : ℕ} (P : RandProgram k q) (c : RConf n k) : Prop :=
  ∃! i : Fin n, P.leader (c i).2

/-! ### Translation invariance -/

/-- A particle **translated** by `v`. -/
def ampTranslate (a : Amp) (v : Node) : Amp := ⟨a.head + v, a.tail.map (· + v)⟩

/-- A configuration **translated** by `v`; the states are unchanged. -/
def RConf.translate {n k : ℕ} (c : RConf n k) (v : Node) : RConf n k :=
  fun i => (ampTranslate (c i).1 v, (c i).2)

theorem occupied_ampTranslate (a : Amp) (v : Node) :
    (ampTranslate a v).occupied = a.occupied.map (addRightEmbedding v) := by
  rcases a with ⟨h, _ | t⟩ <;> simp [ampTranslate, Amp.occupied]

theorem occ_translate {n k : ℕ} (c : RConf n k) (v : Node) :
    occ (c.translate v) = (occ c).map (addRightEmbedding v) := by
  ext x
  simp only [occ, RConf.translate, occupied_ampTranslate, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_map]
  constructor
  · rintro ⟨i, a, ha, rfl⟩
    exact ⟨a, ⟨i, ha⟩, rfl⟩
  · rintro ⟨a, ⟨i, ha⟩, rfl⟩
    exact ⟨i, a, ha, rfl⟩

theorem mem_map_add (S : Finset Node) (v x : Node) :
    x + v ∈ S.map (addRightEmbedding v) ↔ x ∈ S := by
  simp [Finset.mem_map]

theorem bdryCount_translate (S : Finset Node) (x v : Node) (d : ZMod 6) :
    bdryCount (S.map (addRightEmbedding v)) (x + v) d = bdryCount S x d := by
  have e : ∀ w : Node, x + v + w = (x + w) + v := fun w => by abel
  simp only [bdryCount, e, mem_map_add]

theorem weightedPerimeter_translate (wt : Node → Node → ℝ) (S : Finset Node) (v : Node) :
    weightedPerimeter wt (S.map (addRightEmbedding v)) =
      weightedPerimeter (fun x y => wt (x + v) (y + v)) S := by
  unfold weightedPerimeter
  congr 1
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
  have e : x + v + dirVec d = (x + dirVec d) + v := by abel
  simp only [addRightEmbedding_apply, bdryCount_translate, e]

theorem perimeter_translate (S : Finset Node) (v : Node) :
    perimeter (S.map (addRightEmbedding v)) = perimeter S :=
  weightedPerimeter_translate _ S v

/-- Compression is **translation invariant**. -/
theorem Compressed.translate {n k : ℕ} (α : ℝ) (c : RConf n k) (v : Node) :
    Compressed α (c.translate v) ↔ Compressed α c := by
  simp only [Compressed, occ_translate, perimeter_translate, Finset.card_map]

theorem connectedShape_translate (S : Set Node) (v : Node) (h : ConnectedShape S) :
    ConnectedShape {x | x - v ∈ S} := by
  let f : induced S →g induced {x | x - v ∈ S} :=
    { toFun := fun x => ⟨x.1 + v, by simp [x.2]⟩
      map_rel' := by
        rintro ⟨x, _⟩ ⟨y, _⟩ ⟨d, hd⟩
        refine ⟨d, ?_⟩
        have hd' : y = x + dirVec d := hd
        show y + v = x + v + dirVec d
        rw [hd']; abel }
  refine h.map f ?_
  rintro ⟨y, hy⟩
  exact ⟨⟨y - v, hy⟩, by simp [f]⟩

theorem coe_map_add (S : Finset Node) (v : Node) :
    ((S.map (addRightEmbedding v) : Finset Node) : Set Node) = {x | x - v ∈ (S : Set Node)} := by
  ext x
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, addRightEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨x - v, hx, by abel⟩

theorem bridgeWeight_translate (land : Set Node) (cw : ℝ) (v : Node) :
    (fun x y => bridgeWeight {x | x - v ∈ land} cw (x + v) (y + v)) = bridgeWeight land cw := by
  funext x y
  have e : ∀ z : Node, z + v - v = z := fun z => by abel
  have hx : x + v ∈ {z | z - v ∈ land} ↔ x ∈ land := by
    show x + v - v ∈ land ↔ _
    rw [e]
  have hy : y + v ∈ {z | z - v ∈ land} ↔ y ∈ land := by
    show y + v - v ∈ land ↔ _
    rw [e]
  unfold bridgeWeight
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> rw [hx, hy] at * <;> first | rfl | (exfalso; tauto)

theorem pminW_set_subset (land objects : Set Node) (cw : ℝ) (m : ℕ) (v : Node) :
    {p | ∃ S : Finset Node, S.card = m ∧ ConnectedShape (S : Set Node) ∧
      ConnectedShape ((S : Set Node) ∪ objects) ∧ weightedPerimeter (bridgeWeight land cw) S = p} ⊆
    {p | ∃ S : Finset Node, S.card = m ∧ ConnectedShape (S : Set Node) ∧
      ConnectedShape ((S : Set Node) ∪ {x | x - v ∈ objects}) ∧
        weightedPerimeter (bridgeWeight {x | x - v ∈ land} cw) S = p} := by
  rintro p ⟨S, hc, hS, hSo, rfl⟩
  refine ⟨S.map (addRightEmbedding v), by simp [hc], ?_, ?_, ?_⟩
  · rw [coe_map_add]; exact connectedShape_translate _ v hS
  · rw [coe_map_add]
    have := connectedShape_translate _ v hSo
    simpa [Set.ofPred_or] using this
  · rw [weightedPerimeter_translate, bridgeWeight_translate]

theorem tr_tr (A : Set Node) (v : Node) : {x | x - -v ∈ {y | y - v ∈ A}} = A := by
  ext x; simp

/-- Bridging is **translation invariant** when the land and the objects are translated with the
configuration. -/
theorem Bridged.translate {n k : ℕ} (land objects : Set Node) (cw α : ℝ) (c : RConf n k)
    (v : Node) :
    Bridged {x | x - v ∈ land} {x | x - v ∈ objects} cw α (c.translate v) ↔
      Bridged land objects cw α c := by
  have hmin : ∀ m, pminW {x | x - v ∈ land} {x | x - v ∈ objects} cw m =
      pminW land objects cw m := by
    intro m
    unfold pminW
    congr 1
    refine Set.Subset.antisymm ?_ (pminW_set_subset land objects cw m v)
    have h := pminW_set_subset {x | x - v ∈ land} {x | x - v ∈ objects} cw m (-v)
    rwa [tr_tr, tr_tr] at h
  simp only [Bridged, occ_translate, weightedPerimeter_translate, bridgeWeight_translate,
    Finset.card_map, hmin]

/-- Alignment is **translation invariant**. -/
theorem Aligned.translate {n k q : ℕ} (P : RandProgram k q) (δ : ℝ) (c : RConf n k)
    (v : Node) : Aligned P δ (c.translate v) ↔ Aligned P δ c := Iff.rfl

theorem PAdj.translate {n k : ℕ} (c : RConf n k) (v : Node) (i j : Fin n) :
    PAdj (c.translate v) i j ↔ PAdj c i j := by
  simp only [PAdj, RConf.translate, occupied_ampTranslate, Finset.mem_map,
    addRightEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, d, hd⟩
    refine ⟨x, hx, y, hy, d, ?_⟩
    exact add_right_cancel (b := v) (by rw [hd]; abel)
  · rintro ⟨x, hx, y, hy, d, rfl⟩
    exact ⟨x + v, ⟨x, hx, rfl⟩, x + dirVec d + v, ⟨_, hy, rfl⟩, d, by abel⟩

/-- Separation is **translation invariant**. -/
theorem Separated.translate {n k : ℕ} (col : Fin n → Bool) (β δ : ℝ) (c : RConf n k)
    (v : Node) : Separated col β δ (c.translate v) ↔ Separated col β δ c := by
  have h : PAdj (c.translate v) = PAdj c := by
    funext i j
    exact propext (PAdj.translate c v i j)
  unfold Separated
  rw [h]

/-! ## E7: sanity -/

/-- The **never-moving** program: every particle stays and keeps its state. -/
noncomputable def stayProgram (k q : ℕ) (i0 : Fin q → Bool → Fin k) (sp : Fin k → Fin q) :
    RandProgram k q where
  init := i0
  compute := fun _ s _ => PMF.pure (AmpAction.stay, s)
  leader := fun _ => False
  spin := sp

theorem actStep_stay {n k q : ℕ} (i0 : Fin q → Bool → Fin k) (sp : Fin k → Fin q) (o : Fin n → LocalOrientation)
    (c : RConf n k) (i : Fin n) : actStep (stayProgram k q i0 sp) o c i = PMF.pure c := by
  simp only [actStep, stayProgram, PMF.pure_map]
  congr 1
  have : moveFrom (fun j => (c j).1) (c i).1 (o i) AmpAction.stay = (c i).1 := by
    simp [moveFrom]
  rw [this]
  exact Function.update_eq_self i c

/-- (E7 ii) Under the never-moving program the law is **constant**. -/
theorem lawAt_stay {n k q : ℕ} [NeZero n] (i0 : Fin q → Bool → Fin k) (sp : Fin k → Fin q)
    (o : Fin n → LocalOrientation) (c0 : RConf n k) (t : ℕ) :
    lawAt (fun _ => uniStep (stayProgram k q i0 sp) o) c0 t = PMF.pure c0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lawAt_succ, ih, PMF.pure_bind]
    have h : actStep (stayProgram k q i0 sp) o c0 = fun _ => PMF.pure c0 :=
      funext (actStep_stay i0 sp o c0)
    rw [uniStep, h, PMF.bind_const]

/-- (E7 ii) **Non-vacuity both ways**: under the never-moving program, `StationaryWhp` with
`ζ = 0` from the start `c0` holds exactly when the start is good. -/
theorem stationaryWhp_stay_iff {n k q : ℕ} [NeZero n] (i0 : Fin q → Bool → Fin k)
    (sp : Fin k → Fin q)
    (o : Fin n → LocalOrientation) (c0 : RConf n k) (Good : Set (RConf n k)) :
    StationaryWhp (uniStep (stayProgram k q i0 sp) o) (· = c0) Good 0 ↔ c0 ∈ Good := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := h c0 rfl (1 / 2) (by norm_num)
    have := hT T le_rfl
    rw [lawAt_stay, PMF.toOuterMeasure_pure_apply] at this
    by_contra hg
    simp only [Set.mem_compl_iff, hg, not_false_eq_true, ↓reduceIte, zero_add] at this
    exact absurd this (by norm_num)
  · intro hg c hc ε _
    subst hc
    refine ⟨0, fun t _ => ?_⟩
    rw [lawAt_stay, PMF.toOuterMeasure_pure_apply]
    simp [hg]

/-- (E7 iii) The **embedding of a deterministic program**: its Compute phase, as a Dirac mass
(the neighbours' states are not read, as in `MatterProgram.toAlgorithm`). -/
noncomputable def ofDet {k q : ℕ} (p : MatterProgram k q) : RandProgram k q where
  init := fun _ _ => p.init
  compute := fun v s _ =>
    PMF.pure ((p.compute v s (fun _ => none)).1, (p.compute v s (fun _ => none)).2.1)
  leader := p.leader
  spin := p.spin

/-- A configuration of the deterministic engine, read as a configuration of this engine. -/
def ofConf {n k : ℕ} (c : Configuration (amoebaSystem (Fin n)) (Fin k)) : RConf n k :=
  fun i => ((c i).1.1, (c i).2)

/-- (E7 iii) **Bridge to the deterministic engine**: a deterministic program embedded with
`PMF.pure`, run on scheduler (b) with no crash, has at time `t` the law `PMF.pure` of the
configuration the deterministic engine `execConf` produces on the same schedule. -/
theorem lawAt_ofDet {n k q : ℕ} (p : MatterProgram k q) (adv : ℕ → Fin n → LocalOrientation)
    (a : ℕ → Fin n) (c0 : Configuration (amoebaSystem (Fin n)) (Fin k)) (t : ℕ) :
    lawAt (seqStep (ofDet p) adv a (fun _ => none)) (ofConf c0) t =
      PMF.pure (ofConf (execConf (p.toAlgorithm n) (schedOf a) adv c0 t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lawAt_succ, ih, PMF.pure_bind]
    have hc : ¬ crashedBy (fun _ : Fin n => (none : Option ℕ)) t (a t) := by
      rintro ⟨_, h, _⟩
      cases h
    simp only [seqStep, hc, ite_false, actStep, ofDet, PMF.pure_map]
    congr 1
    funext j
    simp only [execConf, step, ofConf, schedOf, Set.mem_singleton_iff, amoebaSystem,
      MatterProgram.toAlgorithm]
    by_cases hj : j = a t
    · subst hj
      simp
    · simp [hj]
      rfl

/-- (E7 iv) The **alignment goal is not met at the start** when the initial spins are not
constant, the program's initial state carries the initial spin, and `δ n < 1`. -/
theorem not_aligned_initConf (w : RandInstance) {k : ℕ} (P : RandProgram k w.q)
    (hspin : ∀ s b, P.spin (P.init s b) = s) (hnc : ∃ i j, w.spin0 i ≠ w.spin0 j)
    (δ : ℝ) (hδ : δ * w.n < 1) : ¬ Aligned P δ (initConf w P) := by
  rintro ⟨θ, hθ⟩
  have hex : ∃ i, w.spin0 i ≠ θ := by
    obtain ⟨i, j, hij⟩ := hnc
    by_cases hi : w.spin0 i = θ
    · exact ⟨j, fun hj => hij (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hlt : ((Finset.univ : Finset (Fin w.n)).filter
      fun j => P.spin (initConf w P j).2 = θ).card < w.n := by
    have hss : ((Finset.univ : Finset (Fin w.n)).filter
        fun j => P.spin (initConf w P j).2 = θ) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have : i ∈ (Finset.univ : Finset (Fin w.n)).filter
          fun j => P.spin (initConf w P j).2 = θ := by rw [h]; exact Finset.mem_univ i
      simp only [Finset.mem_filter, initConf, hspin] at this
      exact hi this.2
    simpa using Finset.card_lt_card hss
  have hle : ((((Finset.univ : Finset (Fin w.n)).filter
      fun j => P.spin (initConf w P j).2 = θ).card : ℕ) : ℝ) ≤ (w.n : ℝ) - 1 := by
    have : (((Finset.univ : Finset (Fin w.n)).filter
      fun j => P.spin (initConf w P j).2 = θ).card : ℝ) + 1 ≤ w.n := by exact_mod_cast hlt
    linarith
  nlinarith

end MobilityMatters.Assemble.Matter.Stochastic
