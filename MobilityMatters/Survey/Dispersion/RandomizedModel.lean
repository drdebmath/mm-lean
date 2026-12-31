module

public import MobilityMatters.Assemble.GraphAgents.RandomizedExecution
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of `dispersion/anonymous-randomized` (hub task #806)

**What this file is.**  The hand-written leaf of the Step-1 model contract of #806 (notes of
9 Dec 2026), approved by the coordinator with amendments A1-A4 and rulings (iv)-(viii) (ruling of
8 Dec 2026).  It assembles a `Model` over the randomized execution of the graph-agent engine
(`Assemble/GraphAgents/RandomizedExecution.lean`, E-RAND #3108): anonymous robots with private
fair coins, communication subrounds before one move, terminated robots silent and invisible, the
oblivious port-access adversary of [Molla2019Randomness] at the robots' own memory allowance, and
success and time read almost surely.  No generated, engine or hub file is edited; the generator
route (`VARIANT_MODELS`, `ROUTED_IMPLEMENTS`, `ROUTED_AXES_UNREAD`, `MODEL_NOTES`) is the
coordinator's step 2b.

**Sources.**  [DBS] = [Das2021MemoryOptimal] §2 p.3, §3.1-3.2 p.4, Thms 5-7 pp.11-12;
[M] = [Molla2019Randomness] §2 pp.6-7, Thm 1 p.8, Thm 4 p.12, §8, Thm 7 pp.17-18;
[K] = [Kshemkalyani2019Efficient] Thm 2.1 pp.5-6.

**M1, charged programs** (the #3108 consumer caveats; A1).  An algorithm is a
`GraphRandomizedSubroundProgram` with a memory allowance `mem w` and a coin block length `r`:
* (a) `StorageOn`: on every admitted world, every admitted access adversary at allowance
  `mem w`, every coin outcome, round and subround phase value (phase `0` is the robot record
  itself), `recordSize ≤ mem w`.  The states and data states are charged by type
  (`clog2`, program constants); the light's port slot, label and register **by value** (A1),
  so a stored port, of rank below `min (deg, 2^b)`, costs at most `b + 1` bits.
* (b) `CoinCharged`: `talk` reads the subround index and the stream only through the block
  `fun i : Fin r => w (r * j + i)`; `move` only through `fun i : Fin r => w i` (ruling (v)).
* (c) `CountCharged`: `talk` and `move` read the co-located lights only through
  `capCount o m = min (count m o) 2` (ruling (iv): none / one / several, [M] Thm 1 p.8, [DBS]
  §3.1 p.4; a deterministic idealisation of [DBS] p.3 "receives only a subset", generous only
  to upper bounds); `move` ignores `view.extra`.  `activeCoLights` excludes the robot itself.

**M2, the model** `assemble_anonymous_randomized`: `admits := Admitted ∧ 1 ≤ k` (A2: the port
bound `D` is not tied to `Δ`), `Solves = goal = SolvesAS prog (mem w) {w}`, `bits := mem w`,
`time := sInf {T | AsBy alg w T}` (almost-sure movement-round time, ruling (vi)),
`timeBounded := ∃ T, AsBy alg w T`, `degree := maxDeg` (A2), `diameter := diam` (ruling (vii)),
`edges := (∑ deg)/2`, `team = teamAt := k`, `colours := 1`.

| source | Lean name | status |
|---|---|---|
| contract M1 (a)-(c) | `StorageOn`, `CoinCharged`, `CountCharged`, `Charged`, `ChargedProgram` | DEFINED |
| run from any start (addendum, for #807) | `trajFrom`, `trajFrom_rooted` | DEFINED / PROVED |
| contract M2 | `assemble_anonymous_randomized`, `maxDeg`, `diam`, `AsBy` | DEFINED |
| ruling (vii) | `diam_le`, `diam_pathTwo` | PROVED |
| S1 an admitted world | `pathTwo_admits` | PROVED |
| S2 a charged solver, time `≤ 2` | `lle2Charged`, `lle2_solves`, `lle2_time_le`, `lle2Charged_mem_const` | PROVED |
| S3 a charged failing algorithm | `stayCharged`, `stay_not_solves` | PROVED |
| A1 non-vacuity: the charge alone forces nothing | `stayCharged_mem` | PROVED |
| M4 [K] Thm 2.1 path argument (core of row 3) | `path_time_lower`, `path_time_model` | PROVED |
| M4 [M] Thm 7, graph fixed before `b` (core of row 4) | `hidden_port_lower`, `hidden_port_not_solves` | PROVED |
-/

noncomputable section

namespace MobilityMatters.Survey.Dispersion.RandomizedModel

open MeasureTheory
open MobilityMatters.Formalization
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Randomized
open GraphRandomizedSubroundProgram

/-! ## M1. Charged programs -/

/-- The size of a stored port, by value (A1): `0` for none, `Nat.size (q + 1)` otherwise. -/
def portSize {D : ℕ} : Option (Fin D) → ℕ
  | none => 0
  | some q => Nat.size (q.val + 1)

/-- The size of a stored label, by value (A1). -/
def labelSize : Option ℕ → ℕ
  | none => 0
  | some l => Nat.size (l + 1)

/-- The size of a light by value: its port slot, its label and its register. -/
def lightSize (p : GraphRandomizedSubroundProgram) {D : ℕ} (x : p.base.Mem D) : ℕ :=
  portSize x.mem.entry + labelSize x.label + regSize p.base.usesReg x.reg

/-- The memory of a robot record: the states and data states by type, the light by value. -/
def recordSize (p : GraphRandomizedSubroundProgram) {D : ℕ} (x : p.base.Mem D) : ℕ :=
  Nat.clog 2 p.base.states + Nat.clog 2 p.base.dataStates + lightSize p x

/-- The robots placed at `pos`, in the initial state and light, active. -/
def startAt (p : GraphRandomizedSubroundProgram) {ι : Type} {n D : ℕ} (pos : ι → Fin n) :
    Conf p ι n D := fun a =>
  { node := pos a, state := p.base.init, light := p.base.initLight D, entry := none,
    active := true }

/-- The run from the configuration `c0` (addendum: `Nat.rec` over the leaf step). -/
def trajFrom (p : GraphRandomizedSubroundProgram) {ι : Type} [Fintype ι] [DecidableEq ι]
    {n D : ℕ} (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (c0 : Conf p ι n D) :
    ℕ → Conf p ι n D
  | 0 => c0
  | t + 1 => step p G acc ω t (trajFrom p G acc ω c0 t)

theorem trajFrom_rooted (p : GraphRandomizedSubroundProgram) {ι : Type} [Fintype ι]
    [DecidableEq ι] {n D : ℕ} (G : PortGraph (Fin n) D) (acc : Access ι n D) (root : Fin n)
    (ω : Bits ι) : trajFrom p G acc ω (startAt p (fun _ => root)) = traj p G acc root ω := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    show step p G acc ω t (trajFrom p G acc ω _ t) = step p G acc ω t (traj p G acc root ω t)
    rw [ih]

/-- The rooted starts of a world. -/
def rootedStarts (w : World) : Set (Fin w.k → Fin w.n) := {fun _ => w.root}

/-- **(a) Storage** over the runs from the starts `S`: every subround phase value (phase `0` is
the robot record) of every run, under every admitted access adversary at allowance `mem w`. -/
def StorageOn (p : GraphRandomizedSubroundProgram) (mem : World → ℕ)
    (S : (w : World) → Set (Fin w.k → Fin w.n)) : Prop :=
  ∀ w : World, w.Admitted → ∀ pos ∈ S w, ∀ acc : Access (Fin w.k) w.n w.D,
    AccessOk w.G acc (mem w) → ∀ (ω : Bits (Fin w.k)) (t j : ℕ) (a : Fin w.k),
      recordSize p (phase p (trajFrom p w.G acc ω (startAt p pos) t) (stream ω t) j a).2 ≤ mem w

/-- **(b) Coins**: `talk` reads the subround index and the stream only through the fresh block
of `r` bits of the subround; `move` only through the first block. -/
def CoinCharged (p : GraphRandomizedSubroundProgram) (r : ℕ) : Prop :=
  (∀ D j j' s x o (w w' : ℕ → Bool), (∀ i : Fin r, w (r * j + i) = w' (r * j' + i)) →
      p.talk D j s x o w = p.talk D j' s x o w') ∧
    ∀ D s v (w w' : ℕ → Bool), (∀ i : Fin r, w i = w' i) → p.move D s v w = p.move D s v w'

/-- The count of a light among the co-located ones, capped at `2` (none / one / several). -/
def capCount {α : Type} [DecidableEq α] (o : Multiset α) (m : α) : ℕ := min (o.count m) 2

/-- Two multisets of lights that no capped count tells apart. -/
def CapEq {α : Type} [DecidableEq α] (o o' : Multiset α) : Prop := ∀ m, capCount o m = capCount o' m

theorem mem_iff_of_capEq {α : Type} {_inst : DecidableEq α} {o o' : Multiset α} (h : CapEq o o')
    (y : α) : y ∈ o ↔ y ∈ o' := by
  rw [← Multiset.count_pos, ← Multiset.count_pos]
  have := h y
  unfold capCount at this
  omega

open Classical in
/-- **(c) Co-located count**: `talk` and `move` read the co-located lights only through
`capCount`, and `move` ignores `view.extra`. -/
def CountCharged (p : GraphRandomizedSubroundProgram) : Prop :=
  (∀ D j s x o o' w, CapEq o o' → p.talk D j s x o w = p.talk D j s x o' w) ∧
    ∀ D s (v : p.base.View D) o e w, CapEq o v.others →
      p.move D s { v with others := o, extra := e } w = p.move D s v w

/-- **The charge of the contract** (M1 (a)-(c)), over the rooted starts. -/
def Charged (p : GraphRandomizedSubroundProgram) (mem : World → ℕ) (r : ℕ) : Prop :=
  CoinCharged p r ∧ CountCharged p ∧ StorageOn p mem rootedStarts ∧
    ∀ w : World, w.Admitted → r ≤ mem w

/-- **An algorithm of the model**: a charged program. -/
structure ChargedProgram where
  prog : GraphRandomizedSubroundProgram
  mem : World → ℕ
  r : ℕ
  charged : Charged prog mem r

/-! ### Storage from a light invariant -/

theorem applyOut_light {S M : Type} {n D : ℕ} (G : PortGraph (Fin n) D) (A : Finset (Fin D))
    (r : Robot S M n D) (o : S × M × AgentAct (Fin D)) : (applyOut G A r o).light = o.2.1 := by
  obtain ⟨s, l, act⟩ := o
  cases act with
  | stay => rfl
  | terminate => rfl
  | leave i =>
    show (applyAct G A r s l (.leave i)).light = l
    simp only [applyAct]
    split <;> rfl

section Inv

variable (p : GraphRandomizedSubroundProgram) {ι : Type} [Fintype ι] [DecidableEq ι] {n D : ℕ}

theorem phase_inv (P : p.base.Mem D → Prop)
    (htalk : ∀ j s x o w, P x → P (p.talk D j s x o w).2) (c : Conf p ι n D)
    (hc : ∀ a, P (c a).light) (w : ι → ℕ → Bool) : ∀ j a, P (phase p c w j a).2 := by
  intro j
  induction j with
  | zero => intro a; exact hc a
  | succ j ih =>
    intro a
    show P (subStep p j c w (phase p c w j) a).2
    unfold subStep
    split_ifs
    · exact htalk _ _ _ _ _ (ih a)
    · exact ih a

theorem trajFrom_inv (P : p.base.Mem D → Prop)
    (htalk : ∀ j s x o w, P x → P (p.talk D j s x o w).2)
    (hmove : ∀ s (v : p.base.View D) w, P v.own → P (p.move D s v w).2.1)
    (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (c0 : Conf p ι n D)
    (h0 : ∀ a, P (c0 a).light) : ∀ t a, P (trajFrom p G acc ω c0 t a).light := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro a
    show P (step p G acc ω t (trajFrom p G acc ω c0 t) a).light
    by_cases hd : ∃ j, PhaseDone p (trajFrom p G acc ω c0 t) (stream ω t) j
    · rw [step_of_done p G acc ω t _ hd]
      simp only [moveRobot]
      split_ifs
      · rw [applyOut_light]
        exact hmove _ _ _ (phase_inv p P htalk _ ih _ _ a)
      · exact ih a
    · rw [step_of_stalls p G acc ω t _ hd]
      exact ih a

/-- Storage from a bound `c` on the light size that `talk` and `move` keep. -/
theorem storageOn_of_light (mem : World → ℕ) (S : (w : World) → Set (Fin w.k → Fin w.n))
    (c : ℕ) (htalk : ∀ D j s (x : p.base.Mem D) o w, lightSize p x ≤ c →
      lightSize p (p.talk D j s x o w).2 ≤ c)
    (hmove : ∀ D s (v : p.base.View D) w, lightSize p v.own ≤ c →
      lightSize p (p.move D s v w).2.1 ≤ c)
    (hinit : ∀ D, lightSize p (p.base.initLight D) ≤ c)
    (hmem : ∀ w : World, Nat.clog 2 p.base.states + Nat.clog 2 p.base.dataStates + c ≤ mem w) :
    StorageOn p mem S := by
  intro w _ pos _ acc _ ω t j a
  have hl := phase_inv p (fun x => lightSize p x ≤ c) (htalk w.D) _
    (trajFrom_inv p (fun x => lightSize p x ≤ c) (htalk w.D) (hmove w.D) w.G acc ω
      (startAt p pos) (fun _ => hinit w.D) t) (stream ω t) j a
  have := hmem w
  unfold recordSize
  omega

end Inv

/-! ## M2. The model -/

/-- The maximum degree `Δ` of the world (A2). -/
def maxDeg (w : World) : ℕ := Finset.univ.sup w.G.degree

/-- The number of edges. -/
def edgesOf (w : World) : ℕ := (∑ v, w.G.degree v) / 2

/-- The nodes within `m` hops of `u` along valid ports. -/
def ball {n D : ℕ} (G : PortGraph (Fin n) D) (u : Fin n) : ℕ → Finset (Fin n)
  | 0 => {u}
  | m + 1 => ball G u m ∪ (ball G u m).biUnion (fun x => (validPorts G x).image (G.nbr x))

/-- The least hop count from `u` to `v`. -/
def hop {n D : ℕ} (G : PortGraph (Fin n) D) (u v : Fin n) : ℕ := sInf {m | v ∈ ball G u m}

/-- **The diameter** (ruling (vii)): the least hop count, maximised over pairs. -/
def diam (w : World) : ℕ := Finset.univ.sup fun uv : Fin w.n × Fin w.n => hop w.G uv.1 uv.2

/-- Success almost surely by round `T`, under every admitted access adversary. -/
def AsBy (alg : ChargedProgram) (w : World) (T : ℕ) : Prop :=
  ∀ acc : Access (Fin w.k) w.n w.D, AccessOk w.G acc (alg.mem w) →
    bitLaw (Fin w.k) {ω | ¬ ∃ t ≤ T, SucceedsBy alg.prog w acc ω t} = 0

/-- **The model of `dispersion/anonymous-randomized`** (contract M2 with A1-A4). -/
def assemble_anonymous_randomized : Model where
  assumptions := [("algorithm", "randomized"), ("communication", "local"),
    ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"),
    ("faults", "none"), ("ids", "anonymous"), ("timing", "sync")]
  World := World
  Algo := ChargedProgram
  goal alg w := SolvesAS alg.prog (alg.mem w) {w}
  Solves alg w := SolvesAS alg.prog (alg.mem w) {w}
  team w := w.k
  size w := w.n
  edges := edgesOf
  degree := maxDeg
  agents _ := 0
  colours _ := 1
  bits alg w := alg.mem w
  time alg w := sInf {T | AsBy alg w T}
  admits _ w := w.Admitted ∧ 1 ≤ w.k
  timeBounded alg w := ∃ T, AsBy alg w T
  teamAt _ w := w.k
  diameter := diam

theorem time_le_of_asBy {alg : ChargedProgram} {w : World} {T : ℕ} (h : AsBy alg w T) :
    assemble_anonymous_randomized.time alg w ≤ T :=
  Nat.sInf_le h

theorem asBy_time {alg : ChargedProgram} {w : World}
    (h : assemble_anonymous_randomized.timeBounded alg w) :
    AsBy alg w (assemble_anonymous_randomized.time alg w) :=
  Nat.sInf_mem h

/-- An almost-sure bound has a successful coin outcome under every admitted adversary. -/
theorem exists_succeeds_of_asBy {alg : ChargedProgram} {w : World} {T : ℕ} (h : AsBy alg w T)
    (acc : Access (Fin w.k) w.n w.D) (hacc : AccessOk w.G acc (alg.mem w)) :
    ∃ ω t, t ≤ T ∧ SucceedsBy alg.prog w acc ω t := by
  by_contra hne
  have hall : {ω | ¬ ∃ t ≤ T, SucceedsBy alg.prog w acc ω t} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rintro ⟨t, ht, hs⟩
    exact hne ⟨ω, t, ht, hs⟩
  have := h acc hacc
  rw [hall, measure_univ] at this
  exact one_ne_zero this

/-! ### The diameter -/

section Ball

variable {n D : ℕ} (G : PortGraph (Fin n) D) (u : Fin n)

theorem ball_succ_sub (m : ℕ) : ball G u m ⊆ ball G u (m + 1) := Finset.subset_union_left

theorem ball_mono {m m' : ℕ} (h : m ≤ m') : ball G u m ⊆ ball G u m' :=
  monotone_nat_of_le_succ (fun m => ball_succ_sub G u m) h

theorem ball_step {m : ℕ} {x : Fin n} (hx : x ∈ ball G u m) (q : Fin D) (hq : q.val < G.degree x) :
    G.nbr x q ∈ ball G u (m + 1) := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩)
  exact Finset.mem_image.mpr ⟨q, by simp [validPorts, hq], rfl⟩

theorem ball_of_reach {v : Fin n} (h : Relation.ReflTransGen (PortStep G) u v) :
    ∃ m, v ∈ ball G u m := by
  induction h with
  | refl => exact ⟨0, Finset.mem_singleton_self u⟩
  | tail _ hbc ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨q, hq, rfl⟩ := hbc
    exact ⟨m + 1, ball_step G u hm q hq⟩

theorem ball_stable {m : ℕ} (h : ball G u (m + 1) = ball G u m) :
    ∀ j, ball G u (m + j) = ball G u m := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : ball G u (m + (j + 1)) = ball G u (m + j) ∪
        (ball G u (m + j)).biUnion (fun x => (validPorts G x).image (G.nbr x)) := rfl
    rw [e, ih]
    exact h

theorem ball_grow (m : ℕ) :
    m + 1 ≤ (ball G u m).card ∨ ∃ i ≤ m, ball G u (i + 1) = ball G u i := by
  induction m with
  | zero => left; simp [ball]
  | succ m ih =>
    rcases ih with h | ⟨i, hi, h⟩
    · by_cases he : ball G u (m + 1) = ball G u m
      · exact Or.inr ⟨m, by omega, he⟩
      · left
        have hss : ball G u m ⊂ ball G u (m + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨ball_succ_sub G u m, Ne.symm he⟩
        have := Finset.card_lt_card hss
        omega
    · exact Or.inr ⟨i, by omega, h⟩

theorem ball_le {j : ℕ} {v : Fin n} (hv : v ∈ ball G u j) : v ∈ ball G u (n - 1) := by
  have hn : 1 ≤ n := by have := u.isLt; omega
  rcases ball_grow G u (n - 1) with h | ⟨i, hi, h⟩
  · have hc : (ball G u (n - 1)).card = Fintype.card (Fin n) := by
      have := Finset.card_le_univ (ball G u (n - 1))
      simp only [Fintype.card_fin] at this ⊢
      omega
    rw [Finset.eq_univ_of_card _ hc]
    exact Finset.mem_univ v
  · apply ball_mono G u hi
    by_cases hj : j ≤ i
    · exact ball_mono G u hj hv
    · have := ball_stable G u h (j - i)
      rw [show i + (j - i) = j by omega] at this
      rw [← this]
      exact hv

theorem hop_le (hG : PortConnected G) (v : Fin n) : hop G u v ≤ n - 1 := by
  obtain ⟨m, hm⟩ := ball_of_reach G u (hG u v)
  exact Nat.sInf_le (ball_le G u hm)

end Ball

/-- **The diameter is at most `n - 1`** on a connected world (ruling (vii)). -/
theorem diam_le (w : World) (hw : PortConnected w.G) : diam w ≤ w.n - 1 :=
  Finset.sup_le fun uv _ => hop_le w.G uv.1 hw uv.2

/-- **The diameter of the two-node path is `1`** (ruling (vii)). -/
theorem diam_pathTwo : diam pathTwoWorld = 1 := by
  apply le_antisymm (diam_le pathTwoWorld pathTwo_connected)
  have h1 : (1 : Fin 2) ∈ ball pathTwo 0 1 := by
    have := ball_step pathTwo 0 (m := 0) (Finset.mem_singleton_self 0) 0 (by decide)
    have e : pathTwo.nbr 0 0 = 1 := by decide
    rwa [e] at this
  have hne : {m | (1 : Fin 2) ∈ ball pathTwo 0 m}.Nonempty := ⟨1, h1⟩
  have hpos : 1 ≤ hop pathTwo 0 1 := by
    by_contra h0
    have hmem := Nat.sInf_mem hne
    have hz : hop pathTwo 0 1 = 0 := by omega
    unfold hop at hz
    rw [hz] at hmem
    simp [ball] at hmem
  exact le_trans hpos
    (Finset.le_sup (f := fun uv : Fin 2 × Fin 2 => hop pathTwo uv.1 uv.2)
      (Finset.mem_univ ((0, 1) : Fin 2 × Fin 2)))

/-! ## M3. Sanity -/

/-- **S1**: the two-node path with two rooted robots is admitted. -/
theorem pathTwo_admits (alg : ChargedProgram) :
    assemble_anonymous_randomized.admits alg pathTwoWorld :=
  ⟨rootedWorld_admitted.1, by decide⟩

theorem regSize_false (r : RegType false) : regSize false r = 0 := by
  simp [regSize, regCode]

/-! ### S2. The charged two-robot election -/

theorem lle2_coinCharged : CoinCharged lle2 1 := by
  refine ⟨?_, fun _ _ _ _ _ _ => rfl⟩
  intro D j j' s x o w w' h
  have h0 := h ⟨0, Nat.one_pos⟩
  simp only [one_mul, add_zero] at h0
  show lle2Talk D j s x o w = lle2Talk D j' s x o w'
  unfold lle2Talk
  rw [h0]

theorem lle2Talk_congr (D j : ℕ) (s : Fin 5) (x : GraphAgentMem 2 D Unit)
    (o o' : Multiset (GraphAgentMem 2 D Unit)) (hmem : ∀ y, y ∈ o ↔ y ∈ o') (w : ℕ → Bool) :
    lle2Talk D j s x o w = lle2Talk D j s x o' w := by
  have hc : (∃ y ∈ o, y.mem.data ≠ x.mem.data) ↔ (∃ y ∈ o', y.mem.data ≠ x.mem.data) :=
    exists_congr fun y => and_congr_left' (hmem y)
  unfold lle2Talk
  by_cases h1 : ∃ y ∈ o, y.mem.data ≠ x.mem.data
  · rw [ite_eq_left h1, ite_eq_left (hc.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hc.mpr h1)]

theorem lle2_countCharged : CountCharged lle2 := by
  refine ⟨?_, fun _ _ _ _ _ _ _ => rfl⟩
  intro D j s x o o' w h
  exact lle2Talk_congr D j s x o o' (mem_iff_of_capEq h) w

theorem lle2_storage : StorageOn lle2 (fun _ => Nat.clog 2 5 + Nat.clog 2 2) rootedStarts := by
  apply storageOn_of_light lle2 _ _ 0
  · intro D j s x o w hx
    show lightSize lle2 (lle2Talk D j s x o w).2 ≤ 0
    unfold lle2Talk
    split_ifs <;> exact hx
  · intro D s v w hv
    show lightSize lle2 (lle2Move D s v w).2.1 ≤ 0
    unfold lle2Move
    split_ifs <;> exact hv
  · intro D
    show portSize none + labelSize none + regSize false () ≤ 0
    simp [portSize, labelSize, regSize_false]
  · intro _
    exact le_rfl

/-- **S2**: the two-robot election of #3108 as a charged program, with a constant memory
(independent of `D`, A4). -/
def lle2Charged : ChargedProgram where
  prog := lle2
  mem := fun _ => Nat.clog 2 5 + Nat.clog 2 2
  r := 1
  charged := ⟨lle2_coinCharged, lle2_countCharged, lle2_storage, fun _ _ => by
    have : 0 < Nat.clog 2 2 := Nat.clog_pos (by norm_num) (by norm_num)
    show 1 ≤ Nat.clog 2 5 + Nat.clog 2 2
    omega⟩

/-- A4: the memory of `lle2Charged` does not depend on the world (nor on `D`). -/
theorem lle2Charged_mem_const (w w' : World) : lle2Charged.mem w = lle2Charged.mem w' := rfl

/-- **S2**: `lle2Charged` solves the two-node path. -/
theorem lle2_solves : assemble_anonymous_randomized.Solves lle2Charged pathTwoWorld :=
  lle2_solvesAS _

theorem lle2_asBy : AsBy lle2Charged pathTwoWorld 2 := by
  intro acc hacc
  apply measure_mono_null _ sameCoins_null
  intro ω hω
  show ∀ j, ω (0, 0, j) = ω (0, 1, j)
  intro j
  by_contra hj
  exact hω ⟨2, le_rfl, lle2_succeeds acc hacc ω ⟨j, hj⟩⟩

/-- **S2**: its time is bounded, by `2` rounds. -/
theorem lle2_time_le : assemble_anonymous_randomized.timeBounded lle2Charged pathTwoWorld ∧
    assemble_anonymous_randomized.time lle2Charged pathTwoWorld ≤ 2 :=
  ⟨⟨2, lle2_asBy⟩, time_le_of_asBy lle2_asBy⟩

/-! ### S3. The charged stay program -/

theorem stay_coinCharged : CoinCharged stayProg 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem stay_countCharged : CountCharged stayProg :=
  ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem stay_storage : StorageOn stayProg (fun _ => 0) rootedStarts := by
  apply storageOn_of_light stayProg _ _ 0
  · intro D j s x o w hx; exact hx
  · intro D s v w hv; exact hv
  · intro D
    show portSize none + labelSize none + regSize false () ≤ 0
    simp [portSize, labelSize, regSize_false]
  · intro _
    show Nat.clog 2 1 + Nat.clog 2 1 + 0 ≤ 0
    simp

/-- **S3**: the always-stay program as a charged program, with memory `0`. -/
def stayCharged : ChargedProgram where
  prog := stayProg
  mem := fun _ => 0
  r := 0
  charged := ⟨stay_coinCharged, stay_countCharged, stay_storage, fun _ _ => le_rfl⟩

/-- **A1 non-vacuity**: a charged program with a constant memory, on every world (so the charge
alone never forces `log2 Δ` bits). -/
theorem stayCharged_mem (w : World) : assemble_anonymous_randomized.bits stayCharged w = 0 := rfl

/-- **S3**: `stayCharged` does not solve the two-node path. -/
theorem stay_not_solves : ¬ assemble_anonymous_randomized.Solves stayCharged pathTwoWorld := by
  intro h
  have hacc : AccessOk pathTwo (fullAccess (ι := Fin 2) pathTwo) 0 :=
    fullAccess_ok pathTwo 0 (fun _ => le_rfl)
  have h0 := h pathTwoWorld rfl (fullAccess pathTwo) hacc
  have hall : {ω : Bits (Fin 2) | ¬ ∃ T, SucceedsBy stayProg pathTwoWorld (fullAccess pathTwo) ω T}
      = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rintro ⟨T, hT⟩
    exact stay_fails pathTwo (fullAccess pathTwo) 0 ω T hT.2.1
  change bitLaw (Fin 2) {ω | ¬ ∃ T, SucceedsBy stayProg pathTwoWorld (fullAccess pathTwo) ω T} = 0
    at h0
  rw [hall, measure_univ] at h0
  exact one_ne_zero h0

/-! ## M4. Model-level lower-bound lemmas -/

/-! ### The path ([Kshemkalyani2019Efficient] Thm 2.1) -/

/-- **The `n`-node path** (`n ≥ 3`): the spider with one leaf, `1 - 0 - 2 - 3 - ⋯ - (n-1)`,
all `k` robots at the endpoint `1`. -/
def pathWorld (n k : ℕ) (hn : 3 ≤ n) : World where
  n := n
  D := 2
  k := k
  G := spider 1 n le_rfl hn
  root := ⟨1, by omega⟩

theorem pathWorld_admitted (n k : ℕ) (hn : 3 ≤ n) (hk : k ≤ n) : (pathWorld n k hn).Admitted :=
  ⟨portConnected_of_reach _ _ (spider_reach 1 n le_rfl hn), hk⟩

theorem pathWorld_maxDeg_le (n k : ℕ) (hn : 3 ≤ n) : maxDeg (pathWorld n k hn) ≤ 2 :=
  Finset.sup_le fun v _ => (spider 1 n le_rfl hn).degree_le v

/-- The distance from the endpoint `1` along the path. -/
def pathPos (v : ℕ) : ℕ := if v = 0 then 1 else if v = 1 then 0 else v

theorem pathPos_inj (u v : ℕ) (h : pathPos u = pathPos v) : u = v := by
  unfold pathPos at h
  split_ifs at h <;> omega

/-- **M4, core of row 3**: on the `n`-node path with all `k` robots at an endpoint, every program,
access adversary and coin outcome needs `k - 1` rounds to disperse. -/
theorem path_time_lower (n k : ℕ) (hn : 3 ≤ n) (p : GraphRandomizedSubroundProgram)
    (acc : Access (Fin k) n 2) (ω : Bits (Fin k)) (T : ℕ)
    (h : DispersedAt (traj p (spider 1 n le_rfl hn) acc ⟨1, by omega⟩ ω T)) : k ≤ T + 1 := by
  have hpos : ∀ t a, pathPos (traj p (spider 1 n le_rfl hn) acc ⟨1, by omega⟩ ω t a).node.val ≤ t := by
    intro t
    induction t with
    | zero => intro a; show pathPos 1 ≤ 0; simp [pathPos]
    | succ t ih =>
      intro a
      rw [traj_succ]
      rcases step_node p (spider 1 n le_rfl hn) acc ω t _ a with he | ⟨q, _, he⟩
      · rw [he]; exact Nat.le_succ_of_le (ih a)
      · rw [he]
        have hi := ih a
        set v := (traj p (spider 1 n le_rfl hn) acc ⟨1, by omega⟩ ω t a).node
        show pathPos (spiderNbrVal 1 n v.val q.val) ≤ t + 1
        have := v.isLt
        have := q.isLt
        unfold pathPos at hi ⊢
        unfold spiderNbrVal
        split_ifs at hi ⊢ <;> omega
  let f : Fin k → Fin (T + 1) := fun a =>
    ⟨pathPos (traj p (spider 1 n le_rfl hn) acc ⟨1, by omega⟩ ω T a).node.val,
      Nat.lt_succ_of_le (hpos T a)⟩
  have hf : Function.Injective f := by
    intro a a' haa
    apply h
    exact Fin.ext (pathPos_inj _ _ (congrArg Fin.val haa))
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at this
  exact this

/-- **M4, row 3 in the model**: a time-bounded algorithm on the path world takes at least
`k - 1` rounds. -/
theorem path_time_model (n k : ℕ) (hn : 3 ≤ n) (alg : ChargedProgram)
    (hb : assemble_anonymous_randomized.timeBounded alg (pathWorld n k hn)) :
    k ≤ assemble_anonymous_randomized.time alg (pathWorld n k hn) + 1 := by
  obtain ⟨ω, t, ht, hs⟩ := exists_succeeds_of_asBy (asBy_time hb)
    (prefixAccess (pathWorld n k hn).G (alg.mem (pathWorld n k hn)))
    (prefixAccess_ok _ _)
  have := path_time_lower n k hn alg.prog _ ω t hs.2.1
  omega

/-! ### The hidden port ([Molla2019Randomness] Thm 7, graph fixed before `b`) -/

/-- **The spider world**: the root with `L` leaves and one cut port to a path, `k` robots at the
root; the graph does not depend on the allowance `b`. -/
def spiderWorld (L n k : ℕ) (hL : 1 ≤ L) (hn : L + 2 ≤ n) : World where
  n := n
  D := L + 1
  k := k
  G := spider L n hL hn
  root := ⟨0, by omega⟩

theorem spiderWorld_admitted (L n k : ℕ) (hL : 1 ≤ L) (hn : L + 2 ≤ n) (hk : k ≤ n) :
    (spiderWorld L n k hL hn).Admitted :=
  ⟨portConnected_of_reach _ _ (spider_reach L n hL hn), hk⟩

theorem spiderWorld_maxDeg (L n k : ℕ) (hL : 1 ≤ L) (hn : L + 2 ≤ n) :
    maxDeg (spiderWorld L n k hL hn) = L + 1 := by
  apply le_antisymm (Finset.sup_le fun v _ => (spider L n hL hn).degree_le v)
  have := Finset.le_sup (f := (spider L n hL hn).degree) (Finset.mem_univ ⟨0, by omega⟩)
  have h0 : (spider L n hL hn).degree ⟨0, by omega⟩ = L + 1 := by
    show spiderDeg L n 0 = L + 1
    simp [spiderDeg]
  rw [h0] at this
  exact this

/-- **M4, core of row 4**: with `2^b < L + 1 ≤ k - 1` and `k ≤ n`, no program solves the spider
world with probability one at allowance `b`: under the prefix adversary every coin outcome fails. -/
theorem hidden_port_lower (b L n k : ℕ) (hL : 1 ≤ L) (hn : L + 2 ≤ n) (hb : 2 ^ b < L + 1)
    (hk : L + 2 ≤ k) (p : GraphRandomizedSubroundProgram) :
    ¬ SolvesAS p b {spiderWorld L n k hL hn} := by
  intro h
  have h0 := h _ rfl (prefixAccess (spider L n hL hn) b) (prefixAccess_ok _ b)
  have hfail : ∀ (ω : Bits (Fin k)) (T : ℕ),
      ¬ DispersedAt (traj p (spider L n hL hn) (prefixAccess (spider L n hL hn) b)
        ⟨0, by omega⟩ ω T) := by
    intro ω T hinj
    have hclosed : ∀ (t : ℕ) (a : Fin k) (v : Fin n) (q : Fin (L + 1)),
        v ∈ {v : Fin n | v.val ≤ 2 ^ b} → q ∈ prefixAccess (spider L n hL hn) b t a v →
        (spider L n hL hn).nbr v q ∈ {v : Fin n | v.val ≤ 2 ^ b} := by
      intro t a v q hv hq
      simp only [prefixAccess, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Set.mem_ofPred_eq] at hv ⊢
      show spiderNbrVal L n v.val q.val ≤ 2 ^ b
      change q.val < min (spiderDeg L n v.val) (2 ^ b) at hq
      unfold spiderNbrVal
      unfold spiderDeg at hq
      split_ifs at hq ⊢ <;> omega
    have hC := traj_closed p (spider L n hL hn) (prefixAccess (spider L n hL hn) b)
      ⟨0, by omega⟩ ω {v | v.val ≤ 2 ^ b} (by show 0 ≤ 2 ^ b; exact Nat.zero_le _) hclosed T
    let f : Fin k → Fin (2 ^ b + 1) := fun a =>
      ⟨(traj p (spider L n hL hn) (prefixAccess (spider L n hL hn) b) ⟨0, by omega⟩ ω T a).node.val,
        Nat.lt_succ_of_le (hC a)⟩
    have hf : Function.Injective f := by
      intro a a' haa
      have h' := congrArg Fin.val haa
      exact hinj (Fin.ext h')
    have := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at this
    omega
  have hall : {ω : Bits (Fin k) | ¬ ∃ T, SucceedsBy p (spiderWorld L n k hL hn)
      (prefixAccess (spider L n hL hn) b) ω T} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rintro ⟨T, hT⟩
    exact hfail ω T hT.2.1
  change bitLaw (Fin k) {ω | ¬ ∃ T, SucceedsBy p (spiderWorld L n k hL hn)
      (prefixAccess (spider L n hL hn) b) ω T} = 0 at h0
  rw [hall, measure_univ] at h0
  exact one_ne_zero h0

/-- **M4, row 4 in the model**: an algorithm whose memory on the spider world has
`2^(mem) < Δ = maxDeg` with `Δ + 1 ≤ k` does not solve it. -/
theorem hidden_port_not_solves (L n k : ℕ) (hL : 1 ≤ L) (hn : L + 2 ≤ n) (hk : L + 2 ≤ k)
    (alg : ChargedProgram)
    (hb : 2 ^ (assemble_anonymous_randomized.bits alg (spiderWorld L n k hL hn)) < L + 1) :
    ¬ assemble_anonymous_randomized.Solves alg (spiderWorld L n k hL hn) :=
  hidden_port_lower _ L n k hL hn hb hk alg.prog

end MobilityMatters.Survey.Dispersion.RandomizedModel
