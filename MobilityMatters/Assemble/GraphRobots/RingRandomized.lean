module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView
public import MobilityMatters.Common.Schedule
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The robots on graphs: oblivious robots that flip coins on a ring (hub task #829)

The routed engine of the variant `oblivious-exploration / ring-randomized-ssync` ("Rings,
probabilistic, SSYNC, terminating"), granted by the coordinator's ruling on #829 (8 Dec 2026).
The graph-robot engine has no random source (`scripts/generate_models.py`,
`UNIMPLEMENTED_VALUES`, graphrobots `algorithm = randomized`); this file gives the variant its
own model, `assemble`, routed by `VARIANT_MODELS` / `ROUTED_IMPLEMENTS` (generator patch text
posted on #829).  It imports the ring engine with the papers' whole view and Mathlib's
probability modules only (no `Survey`, no `Theorems`).

**The sources.**  [Devismes2013Probabilistic], read in INRIA report RR-6838 (2009), §2
pp. 5-7: anonymous oblivious robots without a common orientation on an anonymous ring, atomic
Look-Compute-Move cycles under a fair distributed (SSYNC, sequential allowed) scheduler; a
probabilistic robot draws a random bit when it computes; the robots see the **exact**
multiplicity of every node (to be re-checked on the PDF, §2 p. 5; hub task #298 follow-up 4);
the starts are the configurations without towers (p. 7); a protocol explores when every
computation visits every node and reaches, with probability 1, a configuration in which no robot
ever moves again.  [Devismes2010Small] §2 p. 2: the same model with the **weak** multiplicity
(0, 1, several) and starts without an overcrowded node.

**The Lean reading** (ruling of 8 Dec 2026).

| Source notion | Lean | Status |
|---|---|---|
| ring of `n ≥ 3` nodes | `ObliviousRingInstance` (shared with the deterministic ring models) | DEFINITION |
| view: exact multiplicities, read in the adversary's orientation | `view` (= the `look` of `RingWholeView.system n k id`) | DEFINITION |
| weak multiplicity of [Devismes2010Small] | not a separate model: a program that reads only `min (v x) 2` is a program of this model, so an upper bound for the weak view holds here, and a lower bound over exact counts implies the weak one | DOCUMENTED |
| the random bits of one activation | a fresh independent stream of fair bits per activation, `compute : RingView n → Bits → RingStep`, each `{b ∣ compute n v b = s}` measurable (`RandRingProgram`); every finite or measurable law on `RingStep` is covered, the paper's algorithms read one bit | DEFINITION |
| the coins of a run | `coins k = Measure.infinitePi` over the activations `(t, i)` of `bitLaw = Measure.infinitePi fairCoin` | DEFINITION |
| fair distributed scheduler | an adaptive strategy `Strategy` choosing the activated set and the orientations at round `t` from the current configuration and the earlier ones, i.e. strictly before the bits of round `t` (non-clairvoyant); fairness is `IsSSync` of the run's schedule (non-empty rounds, every robot activated infinitely often), **inside** the event | DEFINITION |
| towers allowed, start without towers | `Function.Injective c₀` | DEFINITION |
| terminating exploration with probability 1 | `Solves p w`: for every towerless start and every strategy, `coins {ω ∣ IsSSync (sched ω) → Explores (pos ω)} = 1`, `Explores` = every node visited and the configuration eventually constant | DEFINITION |
| admitted instances | `0 < k < n` (as the deterministic ring models) | DEFINITION |

The pathwise readings (`∀ ω`, which is the deterministic model, or `∃ ω`, too weak) are not used.

**Theorems (PROVED, standard axioms only).**
* `solves_ofDeterministic_iff`: a deterministic program, read as a coin-blind randomized one
  (`ofDeterministic`), solves a ring in this model iff every fair SSYNC execution of the
  deterministic engine (`RingWholeView.system n k id`, strong multiplicity) from a towerless start
  explores and stops (`DetSolves`) -- the old reading is recovered on `algorithm = deterministic`.
* `one_robot_fails`: a single randomized robot explores no ring of `n ≥ 3` nodes with
  probability 1 (the case `k = 1` of [Devismes2013Probabilistic] RR-6838 Thm 2 p. 11 / Cor 2
  p. 15).  The robot's view is the same everywhere; activated alone in every round, it stops for
  good with probability 0 if its law of moving is positive, and never leaves its node almost
  surely otherwise.

**Rows of `ring-randomized-ssync`** (`Formalization/Claims/ObliviousExploration/RingRandomizedSsync.lean`).

| Row | Source | Status here |
|---|---|---|
| `obligation_Devismes2013Probabilistic_ring_randomized_ssync_0` (4 robots, `8 < n`) | RR-6838 Thm 3 p. 23 | WITHHELD (possible gap in the proof of Lemma 7, case 4(c), p. 21; `Theorems/RingProbabilisticTime.lean`, `trap`) |
| `obligation_Devismes2010Small_ring_randomized_ssync_1` (4 robots, `4 < n ≤ 8`) | [Devismes2010Small] Thm 5 p. 5 | WITHHELD |
| `obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0` (`k ≤ 3` fail) | RR-6838 Thm 2 p. 11, Cor 2 p. 15 | STATED ONLY; the case `k = 1` is PROVED (`one_robot_fails`), `k = 2, 3` not formalised |
| `obligation_optimal_agents_ring_randomized_ssync` | both | CONDITIONAL on the two rows above |
| time `unknown`, open question | RR-6838 | text only |
-/

namespace MobilityMatters.Assemble.GraphRobots.RingRandomized

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-! ## Coins -/

/-- A stream of random bits: the bits one activation of a robot may read. -/
abbrev Bits : Type := ℕ → Bool

/-- One fair coin. -/
noncomputable def fairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

instance fairCoin_isProbabilityMeasure : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

/-- The law of the bit stream of one activation: independent fair bits. -/
noncomputable def bitLaw : Measure Bits :=
  Measure.infinitePi (fun _ : ℕ => fairCoin)

instance bitLaw_isProbabilityMeasure : IsProbabilityMeasure bitLaw := by
  unfold bitLaw
  infer_instance

/-- The coins of a run of `k` robots: one bit stream per activation `(round, robot)`. -/
abbrev Coins (k : ℕ) : Type := ℕ × Fin k → Bits

/-- The law of the coins: the streams of different activations are independent. -/
noncomputable def coins (k : ℕ) : Measure (Coins k) :=
  Measure.infinitePi (fun _ : ℕ × Fin k => bitLaw)

instance coins_isProbabilityMeasure (k : ℕ) : IsProbabilityMeasure (coins k) := by
  unfold coins
  infer_instance

/-! ## Programs, strategies and runs -/

/-- A **randomized program** of oblivious robots on a ring: the number of robots (the measure
`k`) and the *Compute* phase, a function of the view and of the fresh bit stream of the
activation; every outcome is a measurable event of the bits. -/
structure RandRingProgram where
  /-- the number of robots -- the measure `k` -/
  robots : ℕ
  /-- the *Compute* phase: the action, from the view and the bits of the activation -/
  compute : ∀ n : ℕ, RingView n → Bits → RingStep
  /-- every action is a measurable event of the bits -/
  measurableSet_compute : ∀ (n : ℕ) (v : RingView n) (s : RingStep),
    MeasurableSet {b : Bits | compute n v b = s}

/-- The positions of `k` robots on a ring of `n` nodes. -/
abbrev Placement (n k : ℕ) : Type := Fin k → ZMod n

/-- An **adaptive SSYNC strategy** of the adversary: at round `t`, from the current
configuration and the earlier ones (newest first), the set of activated robots and the
orientation of each robot.  It never reads the bits of round `t` or later. -/
structure Strategy (n k : ℕ) where
  /-- the activated robots of round `t` -/
  act : ℕ → Placement n k → List (Placement n k) → Set (Fin k)
  /-- the orientation of each robot in round `t` (`true`: towards `+1`) -/
  orient : ℕ → Placement n k → List (Placement n k) → Fin k → Bool

/-- The **view** of robot `i` in orientation `o`: the exact number of robots on each node,
read from its node (the `look` of `RingWholeView.system n k id`). -/
def view {n k : ℕ} (c : Placement n k) (o : Bool) (i : Fin k) : RingView n :=
  fun x => ringCount c (c i + ringSign n o * x)

/-- The **move** of a robot at `x` in orientation `o`. -/
def moveBy (n : ℕ) (o : Bool) (x : ZMod n) : RingStep → ZMod n
  | .stay => x
  | .forward => x + ringSign n o
  | .backward => x - ringSign n o

/-- One **round**: the activated robots look, read their bits and move; the others stay. -/
noncomputable def round (p : RandRingProgram) (n : ℕ) (A : Set (Fin p.robots))
    (o : Fin p.robots → Bool) (b : Fin p.robots → Bits) (c : Placement n p.robots) :
    Placement n p.robots :=
  open Classical in
  fun i => if i ∈ A then moveBy n (o i) (c i) (p.compute n (view c (o i) i) (b i)) else c i

/-- The configuration at round `t` together with the earlier ones (newest first). -/
noncomputable def trace (p : RandRingProgram) (n : ℕ) (σ : Strategy n p.robots)
    (c₀ : Placement n p.robots) (ω : Coins p.robots) :
    ℕ → Placement n p.robots × List (Placement n p.robots)
  | 0 => (c₀, [])
  | t + 1 =>
    let x := trace p n σ c₀ ω t
    (round p n (σ.act t x.1 x.2) (σ.orient t x.1 x.2) (fun i => ω (t, i)) x.1, x.1 :: x.2)

/-- The positions of the robots at round `t` of the run. -/
noncomputable def pos (p : RandRingProgram) (n : ℕ) (σ : Strategy n p.robots)
    (c₀ : Placement n p.robots) (ω : Coins p.robots) (t : ℕ) : Placement n p.robots :=
  (trace p n σ c₀ ω t).1

/-- The schedule of the run: the robots the strategy activates in each round. -/
noncomputable def sched (p : RandRingProgram) (n : ℕ) (σ : Strategy n p.robots)
    (c₀ : Placement n p.robots) (ω : Coins p.robots) : RoundSchedule (Fin p.robots) :=
  fun t => σ.act t (trace p n σ c₀ ω t).1 (trace p n σ c₀ ω t).2

/-- The orientations of the run. -/
noncomputable def orientAt (p : RandRingProgram) (n : ℕ) (σ : Strategy n p.robots)
    (c₀ : Placement n p.robots) (ω : Coins p.robots) (t : ℕ) : Fin p.robots → Bool :=
  σ.orient t (trace p n σ c₀ ω t).1 (trace p n σ c₀ ω t).2

/-- The run starts at the given start: for any program `p`, ring size `n`, strategy `σ`, start `c₀` and coins `ω`, the configuration at round `0` is `c₀`. Holds by `rfl`. -/
theorem pos_zero (p : RandRingProgram) (n : ℕ) (σ : Strategy n p.robots)
    (c₀ : Placement n p.robots) (ω : Coins p.robots) : pos p n σ c₀ ω 0 = c₀ := rfl

/-- One step of a run: for any program `p`, ring size `n`, strategy `σ`, start `c₀`, coins `ω` and round `t`, the configuration at round `t + 1` is `round` applied to the configuration at round `t`, with the activated set `sched`, the orientations `orientAt` of round `t`, and the bit streams `ω (t, i)` of round `t`. Holds by `rfl`. -/
theorem pos_succ (p : RandRingProgram) (n : ℕ) (σ : Strategy n p.robots)
    (c₀ : Placement n p.robots) (ω : Coins p.robots) (t : ℕ) :
    pos p n σ c₀ ω (t + 1) =
      round p n (sched p n σ c₀ ω t) (orientAt p n σ c₀ ω t) (fun i => ω (t, i))
        (pos p n σ c₀ ω t) := rfl

/-! ## The goal and the model -/

/-- **Terminating exploration** of a run: every node is visited, and from some round on the
configuration never changes again. -/
def Explores {n k : ℕ} (c : ℕ → Placement n k) : Prop :=
  (∀ v : ZMod n, ∃ t i, c t i = v) ∧ ∃ T, ∀ t ≥ T, c t = c T

/-- **The program explores the ring and stops with probability 1**: from every start without
towers, against every adaptive SSYNC strategy, the fair runs explore and stop almost surely. -/
def Solves (p : RandRingProgram) (w : ObliviousRingInstance) : Prop :=
  ∀ c₀ : Placement w.n p.robots, Function.Injective c₀ → ∀ σ : Strategy w.n p.robots,
    coins p.robots
      {ω | IsSSync (sched p w.n σ c₀ ω) → Explores (pos p w.n σ c₀ ω)} = 1

/-- **The model of `ring-randomized-ssync`**: the instances of the deterministic ring models,
the randomized programs, and almost-sure terminating exploration; admitted on the rings with
more nodes than robots. -/
noncomputable def assemble (axes : GraphRobotAxes) (goal : GraphRobotGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := ObliviousRingInstance
  Algo := RandRingProgram
  goal p w := RingRandomized.Solves p w
  Solves p w := RingRandomized.Solves p w
  team _ := 0
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents p := p.robots
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0
  admits p w := 0 < p.robots ∧ p.robots < w.n

/-! ## Deterministic programs -/

/-- A deterministic program as a randomized one that ignores its bits. -/
abbrev ofDeterministic (p : ObliviousRingProgram) : RandRingProgram where
  robots := p.robots
  compute n v _ := p.compute n v
  measurableSet_compute _ _ _ := MeasurableSet.const _

/-- The system of the deterministic ring engine with the exact multiplicity. -/
abbrev DetSystem (p : ObliviousRingProgram) (n : ℕ) : System (Fin p.robots) :=
  Assumptions.Model.Topology.RingWholeView.system n p.robots id

/-- The algorithm of a deterministic program in that system. -/
abbrev detAlg (p : ObliviousRingProgram) (n : ℕ) : Algorithm (DetSystem p n) Unit :=
  Assumptions.Model.Topology.RingWholeView.toAlgorithm p n id

/-- **Pathwise solving in the deterministic engine**: every fair SSYNC execution from a start
without towers explores and stops. -/
def DetSolves (p : ObliviousRingProgram) (w : ObliviousRingInstance) : Prop :=
  ∀ c₀ : Placement w.n p.robots, Function.Injective c₀ →
    ∀ e : Execution (DetSystem p w.n) (detAlg p w.n),
      e.conf 0 = initialConfiguration (DetSystem p w.n) (detAlg p w.n) c₀ →
      IsSSync e.sched → Explores (fun t i => (e.conf t i).1.1)

/-- The run of `ofDeterministic p` is an execution of the deterministic engine. -/
noncomputable def detExecution (p : ObliviousRingProgram) (n : ℕ)
    (σ : Strategy n p.robots) (c₀ : Placement n p.robots) (ω : Coins p.robots) :
    Execution (DetSystem p n) (detAlg p n) where
  conf t := fun i => ((pos (ofDeterministic p) n σ c₀ ω t i, ()), ())
  sched := sched (ofDeterministic p) n σ c₀ ω
  adv := orientAt (ofDeterministic p) n σ c₀ ω
  step_eq t := by
    funext i
    show ((round (ofDeterministic p) n (sched (ofDeterministic p) n σ c₀ ω t)
      (orientAt (ofDeterministic p) n σ c₀ ω t) (fun j => ω (t, j))
      (pos (ofDeterministic p) n σ c₀ ω t) i, ()), ()) = _
    by_cases hi : i ∈ sched (ofDeterministic p) n σ c₀ ω t
    · simp only [Common.step, round, hi, ite_true]
      have hm : ∀ s : RingStep, moveBy n (orientAt (ofDeterministic p) n σ c₀ ω t i)
          (pos (ofDeterministic p) n σ c₀ ω t i) s =
          (DetSystem p n).move (orientAt (ofDeterministic p) n σ c₀ ω t)
            (fun j => (pos (ofDeterministic p) n σ c₀ ω t j, ())) i s := by
        intro s
        cases s <;> rfl
      exact congrArg (fun x => ((x, ()), ())) (hm _)
    · simp only [Common.step, round, hi, ite_false]
      rfl

/-- **The deterministic reading is recovered**: a coin-blind program solves a ring with
probability 1 iff it solves it on every fair SSYNC execution of the deterministic engine. -/
theorem solves_ofDeterministic_iff (p : ObliviousRingProgram) (w : ObliviousRingInstance) :
    Solves (ofDeterministic p) w ↔ DetSolves p w := by
  constructor
  · intro hsol c₀ hc₀ e h0 hs
    by_contra hf
    let σ : Strategy w.n p.robots := ⟨fun t _ _ => e.sched t, fun t _ _ => e.adv t⟩
    have hconf : ∀ ω, e.conf = (detExecution p w.n σ c₀ ω).conf := fun ω =>
      Execution.unique (h0.trans rfl) rfl rfl
    have hempty : {ω | IsSSync (sched (ofDeterministic p) w.n σ c₀ ω) →
        Explores (pos (ofDeterministic p) w.n σ c₀ ω)} = (∅ : Set (Coins p.robots)) := by
      refine Set.subset_empty_iff.mp (fun ω h => ?_)
      apply hf
      have hx := h hs
      have hc := hconf ω
      rw [hc]
      exact hx
    have := hsol c₀ hc₀ σ
    rw [hempty, measure_empty] at this
    exact zero_ne_one this
  · intro hdet c₀ hc₀ σ
    have huniv : {ω | IsSSync (sched (ofDeterministic p) w.n σ c₀ ω) →
        Explores (pos (ofDeterministic p) w.n σ c₀ ω)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro hs
      exact hdet c₀ hc₀ (detExecution p w.n σ c₀ ω) rfl hs
    rw [huniv, measure_univ]

/-! ## One robot never suffices -/

/-- **One randomized robot explores no ring with probability 1** (the case `k = 1` of
[Devismes2013Probabilistic], RR-6838 Thm 2 p. 11 / Cor 2 p. 15): on every ring of `n ≥ 3`
nodes, the strategy that activates the robot in every round with the orientation `+1` makes the
event "explores and stops" a null set. -/
theorem one_robot_fails (p : RandRingProgram) (hp : p.robots = 1) (w : ObliviousRingInstance) :
    ¬ Solves p w := by
  intro hsol
  have : Fact (1 < w.n) := ⟨by have := w.hn; omega⟩
  let i0 : Fin p.robots := ⟨0, by omega⟩
  have hsub : ∀ j : Fin p.robots, j = i0 := fun j => Fin.ext (by have := j.isLt; simp [i0]; omega)
  let c₀ : Placement w.n p.robots := fun _ => 0
  have hc₀ : Function.Injective c₀ := fun a b _ => (hsub a).trans (hsub b).symm
  let σ : Strategy w.n p.robots := ⟨fun _ _ _ => Set.univ, fun _ _ _ _ => true⟩
  have h1 := hsol c₀ hc₀ σ
  -- the view of the robot is the same everywhere
  let V : RingView w.n := fun x => (Finset.univ.filter fun _ : Fin p.robots => x = 0).card
  have hview : ∀ c : Placement w.n p.robots, view c true i0 = V := by
    intro c
    funext x
    simp only [view, V, ringCount, ringSign, one_mul]
    congr 1
    apply Finset.filter_congr
    intro j _
    rw [hsub j]
    constructor
    · intro h
      have := congrArg (fun y => y - c i0) h
      simpa using this.symm
    · intro h
      rw [h, add_zero]
  have hstep : ∀ ω t, pos p w.n σ c₀ ω (t + 1) i0 =
      moveBy w.n true (pos p w.n σ c₀ ω t i0) (p.compute w.n V (ω (t, i0))) := by
    intro ω t
    rw [pos_succ]
    simp only [round, sched, orientAt, σ, Set.mem_univ, ite_true, hview]
  let S : Set Bits := {b | p.compute w.n V b = .stay}
  have hS : MeasurableSet S := p.measurableSet_compute w.n V .stay
  let A : ℕ → Set (Coins p.robots) := fun t => {ω | ω (t, i0) ∈ S}
  have hA_meas : ∀ t, MeasurableSet (A t) := fun t =>
    hS.preimage (measurable_pi_apply (t, i0))
  have hone : (1 : ZMod w.n) ≠ 0 := one_ne_zero
  -- a constant round is a `stay`
  have hconst : ∀ ω t, pos p w.n σ c₀ ω (t + 1) i0 = pos p w.n σ c₀ ω t i0 → ω ∈ A t := by
    intro ω t h
    rw [hstep] at h
    show p.compute w.n V (ω (t, i0)) = .stay
    cases hc : p.compute w.n V (ω (t, i0)) with
    | stay => rfl
    | forward =>
      rw [hc] at h
      simp only [moveBy, ringSign, add_eq_left] at h
      exact absurd h hone
    | backward =>
      rw [hc] at h
      simp only [moveBy, ringSign, sub_eq_self] at h
      exact absurd h hone
  have hstay : ∀ ω t, ω ∈ A t → pos p w.n σ c₀ ω (t + 1) i0 = pos p w.n σ c₀ ω t i0 := by
    intro ω t h
    rw [hstep]
    have h' : p.compute w.n V (ω (t, i0)) = .stay := h
    rw [h']
    rfl
  -- the event is inside the bad set
  have hfair : ∀ ω, IsSSync (sched p w.n σ c₀ ω) :=
    fun ω => ⟨fun _ => ⟨i0, Set.mem_univ _⟩, fun a t => ⟨t, le_refl t, Set.mem_univ a⟩⟩
  have hbad : {ω | IsSSync (sched p w.n σ c₀ ω) → Explores (pos p w.n σ c₀ ω)} ⊆
      {ω | ∃ T, ∀ t ≥ T, ω ∈ A t} ∩ {ω | ∃ t, ω ∉ A t} := by
    intro ω hω
    obtain ⟨hvis, T, hT⟩ := hω (hfair ω)
    refine ⟨⟨T, fun t ht => hconst ω t ?_⟩, ?_⟩
    · rw [hT (t + 1) (by omega), hT t ht]
    · by_contra hall'
      have hall : ∀ t, ω ∈ A t := fun t => by
        by_contra h
        exact hall' ⟨t, h⟩
      have hzero : ∀ t, pos p w.n σ c₀ ω t i0 = 0 := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih => rw [hstay ω t (hall t), ih]
      obtain ⟨t, i, hti⟩ := hvis 1
      rw [hsub i, hzero t] at hti
      exact hone hti.symm
  -- the law of one activation's outcome
  let q : ℝ≥0∞ := bitLaw S
  have hlaw : ∀ j : ℕ × Fin p.robots,
      coins p.robots ((fun ω : Coins p.robots => ω j) ⁻¹' S) = q := by
    intro j
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ × Fin p.robots => bitLaw) j).measure_preimage
      hS.nullMeasurableSet
  have hnull : coins p.robots ({ω | ∃ T, ∀ t ≥ T, ω ∈ A t} ∩ {ω | ∃ t, ω ∉ A t}) = 0 := by
    rcases (prob_le_one : q ≤ 1).lt_or_eq with hq | hq
    · -- stopping for good has probability zero
      apply measure_mono_null Set.inter_subset_left
      have hset : {ω : Coins p.robots | ∃ T, ∀ t ≥ T, ω ∈ A t} =
          ⋃ T, {ω | ∀ t ≥ T, ω ∈ A t} := by
        ext ω; simp
      rw [hset]
      apply measure_iUnion_null
      intro T
      have hind := iIndepFun_infinitePi (P := fun _ : ℕ × Fin p.robots => bitLaw)
        (X := fun _ => id) (fun _ => measurable_id)
      have hbound : ∀ m : ℕ, coins p.robots {ω | ∀ t ≥ T, ω ∈ A t} ≤ q ^ m := by
        intro m
        let s : Finset (ℕ × Fin p.robots) := (Finset.range m).image fun d => (T + d, i0)
        have hcard : s.card = m := by
          rw [Finset.card_image_of_injective _ (fun a b h => by
            simp only [Prod.mk.injEq] at h; omega), Finset.card_range]
        have hprod := hind.measure_inter_preimage_eq_mul s (sets := fun _ => S)
          (fun _ _ => hS)
        calc coins p.robots {ω | ∀ t ≥ T, ω ∈ A t}
            ≤ coins p.robots (⋂ j ∈ s, (fun ω : Coins p.robots => id (ω j)) ⁻¹' S) := by
              apply measure_mono
              intro ω hω
              simp only [Set.mem_iInter]
              intro j hj
              obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hj
              exact hω (T + d) (by omega)
          _ = q ^ m := by
              rw [show coins p.robots = Measure.infinitePi (fun _ : ℕ × Fin p.robots => bitLaw)
                from rfl] at hlaw ⊢
              rw [hprod]
              simp only [id]
              rw [Finset.prod_congr rfl (fun j _ => hlaw j), Finset.prod_const, hcard]
      have hlim : Tendsto (fun m : ℕ => q ^ m) atTop (nhds 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
      exact le_antisymm (ge_of_tendsto' hlim hbound) bot_le
    · -- never moving has probability one
      apply measure_mono_null Set.inter_subset_right
      have hset : {ω : Coins p.robots | ∃ t, ω ∉ A t} = ⋃ t, (A t)ᶜ := by
        ext ω; simp
      rw [hset]
      apply measure_iUnion_null
      intro t
      rw [prob_compl_eq_zero_iff (hA_meas t)]
      exact (hlaw (t, i0)).trans hq
  rw [measure_mono_null hbad hnull] at h1
  exact zero_ne_one h1

end MobilityMatters.Assemble.GraphRobots.RingRandomized
