module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Assemble.Search.DiskInstances
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskPriorityTwo
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskPriorityTwoSearch2
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskPriorityTwoLower

@[expose] public section

/-!
# Priority evacuation with two servants (`evacuation` / `disk_priority_two`): the rows

Hub task 429. The two generated rows of the variant, over the **unchanged generated model**
`Models.model_disk_priority_two` (audit #221, accepted, commit `dd87946e`).

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2018GodSaveQueen] Thm 3.3 (arXiv 1804.06011; survey Thm 10), time ≤ 3.8327 | `obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0` (`RClaim … atMost 3.8328`) | PROVED (via lemma `LemmasDiskPriorityTwo.search2_upper`, subtasks #523/#533) |
| [Czyzowicz2018GodSaveQueen] Thm 4.6 (arXiv; survey Thm 19), time ≥ 3.6307 | `obligation_lb_Czyzowicz2018GodSaveQueen_disk_priority_two_0` (`RNeeds 3.6306`) | PROVED (via lemma `LemmasDiskPriorityTwo.queen_lower`, subtask #524) |

Both rows are proved from the lemma files `Lemmas/DiskPriorityTwoSearch2.lean` (with
`Lemmas/DiskPriorityTwoSearch2Cost.lean`) and `Lemmas/DiskPriorityTwoLower.lean`, all sorry-free.

**Upper row.** A causal unit-speed three-robot strategy of the hand-written disk model
(`UnitStrategy 3 OneExit OneExit.exits`) whose robot `0` is at the exit at `3.8328` becomes a native
strategy (`nativePlan`): robot `i` of the generated instance plays robot `role w i` (the swap of `0`
and the queen `w.queen`, part of the shape, known to the strategy: audit #221, EF1), so the queen
plays robot `0`. Its admissibility (team, start, speeds, disk, wireless `CommOk`, reliable reports,
deterministic) is proved from `Physical`; its cost is the deadline `3.8328` (EF2).

**Lower row.** For an admissible strategy that solves every admitted instance, the runs of the
instances `exitInstance 0 p` (queen `0`, exit `p`; same shape) form a run family of the lemma: start,
unit speed, disk, agreement from the generated wireless `CommOk` (faults none), and the queen at `p`
by `T`. The bound `T ≥ 3.6306` is attained in every instance (`cost = T`), so `RNeeds` holds.

**Declared deviations of the audit used.**
* N1: the model reads `speeds := .distinct`, forced to `1` on the disk with goal `queen`
  (`one_le_speeds_disk`; the lower bridge reads the unit profile of `exitInstance`).
* N2 (lower row): the engine's wireless lets every robot receive; [Czyzowicz2018GodSaveQueen] p. 2
  lets only the queen receive. The lemma `queen_lower` is stated for runs in which every robot may
  react, so it is a statement about the engine's (larger) class of algorithms. Its proof (subtask
  #524, grid form of the source's Lemmas 4.4-4.9) uses no reception, so the source's argument
  transfers and N2 does not weaken the row. The upper row is implied (more reception).
* EF1 (the queen's index is shape, known), EF2 (the score is the constant `alg.T`).
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriorityTwo

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## Common facts of the generated model -/

/-- A well-formed instance `w` of `Models.parts_disk_priority_two` has three robots: `w.k = 3`. -/
theorem wf_team {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_priority_two w) : w.k = 3 := hw.1

/-- In a well-formed instance `w` of `Models.parts_disk_priority_two`, the queen index `w.queen` is one of the three robots: `w.queen < 3`. -/
theorem wf_queen {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_priority_two w) : w.queen < 3 := by
  have h := hw.2.2.2.1
  rw [wf_team hw] at h
  exact h

/-- In a well-formed instance `w` of `Models.parts_disk_priority_two`, the exit set is exactly the singleton of the hidden point: `w.exits = {w.hidden}`. -/
theorem wf_exits {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_priority_two w) : w.exits = {w.hidden} := by
  classical
  have hcard : w.exits.card = 1 := hw.2.1
  have hmem : w.hidden ∈ w.exits := hw.2.2.1.2.2.2
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  rw [he] at hmem
  have heq : w.hidden = e := Finset.mem_singleton.mp hmem
  simpa only [heq] using he

/-- In a well-formed instance `w` of `Models.parts_disk_priority_two`, the hidden point `w.hidden` lies on the unit sphere `S1`. -/
theorem wf_hidden {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_priority_two w) : w.hidden ∈ S1 :=
  hw.2.2.1.1

/-- In a well-formed instance `w` of `Models.parts_disk_priority_two`, all robots start at the origin: `w.start = 0`. -/
theorem wf_start {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_priority_two w) : w.start = 0 :=
  hw.2.2.1.2.2.1

/-- In a well-formed instance `w` of `Models.parts_disk_priority_two`, the domain is the unit disk `unitDisk`. -/
theorem wf_domain {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_priority_two w) : w.domain = unitDisk :=
  hw.2.2.1.2.1

/-- For a well-formed instance `w` of `Models.parts_disk_priority_two`, the exit of `OneExit.ofSearch w` is located at the hidden point: `(OneExit.ofSearch w).exit.pos = w.hidden`. -/
theorem actual_exit {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_priority_two w) :
    (OneExit.ofSearch w).exit.pos = w.hidden := by
  simp only [OneExit.ofSearch, dite_eq_left (wf_hidden hw)]

/-! ## The upper row -/

/-- The queen's role: robot `w.queen` plays robot `0` of the hand-written strategy. -/
def queenFin (w : SearchInstance) : Fin 3 := ⟨w.queen % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The role of robot `i` in the instance `w`: the swap of `0` and the queen. -/
def role (w : SearchInstance) (i : Fin 3) : Fin 3 := Equiv.swap 0 (queenFin w) i

/-- The queen's role in `w` is robot `0` of the hand-written strategy: `role w (queenFin w) = 0`. -/
theorem role_queen (w : SearchInstance) : role w (queenFin w) = 0 := by
  simp [role]

/-- The role map `role w` is an involution: applying it twice returns the original robot index `i`. -/
theorem role_role (w : SearchInstance) (i : Fin 3) : role w (role w i) = i := by
  simp [role]

/-- The native strategy of a hand-written unit-speed strategy for three robots. -/
noncomputable def nativePlan (S : UnitStrategy 3 OneExit OneExit.exits) : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => S.γ (OneExit.ofSearch w) (role w i) t
  T := (38328 : ℝ) / 10000
  reports := fun w i t =>
    if S.γ (OneExit.ofSearch w) (role w i) t = w.hidden then some w.hidden else none

/-- A `FoundExit` of the hand-written strategy `S` at instance `OneExit.ofSearch w`, robot `j` and time `u`, becomes a `Found` of `nativePlan S` in the well-formed generated instance `w` at the corresponding robot `role w j` and the same time `u`. -/
theorem found_native (S : UnitStrategy 3 OneExit OneExit.exits) {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_priority_two w) (j : Fin 3) (u : ℝ)
    (h : FoundExit S.γ OneExit.exits (OneExit.ofSearch w) j u) :
    Found (nativePlan S) w (role w j) u := by
  obtain ⟨s', hs0, hs1, e, he, hreach⟩ := h
  have he' : e = (OneExit.ofSearch w).exit := by simpa [OneExit.exits] using he
  refine ⟨s', hs0, hs1, ?_⟩
  change S.γ (OneExit.ofSearch w) (role w (role w j)) s' = w.hidden
  rw [role_role, hreach, he']
  exact actual_exit hw

/-- The native strategy `nativePlan S` of a hand-written unit-speed strategy `S` is admissible for `Models.parts_disk_priority_two`: it has three robots, starts at `w.start`, moves at unit speed inside the disk, is causal under same-shape instances, and gives reliable reports. -/
theorem native_admissible (S : UnitStrategy 3 OneExit OneExit.exits) :
    Compose.Admissible Models.parts_disk_priority_two (nativePlan S) := by
  obtain ⟨horig, hspeed, hdisk, hcausal⟩ := S.physical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (3 : ℕ) = 3
    rfl
  · intro w hw r i
    change S.γ (OneExit.ofSearch w) (role w i) 0 = w.start
    rw [horig, wf_start hw]
  · intro w hw
    apply speedOk_of_unit (Or.inr rfl)
    · intro i
      exact hspeed _ _
    · intro _ i
      exact one_le_speeds_disk hw rfl rfl i
  · intro w hw r i t ht
    rw [wf_domain hw]
    exact hdisk _ _ t ht
  · intro w w' hw hw' hshape r i s hne
    have hne' : S.γ (OneExit.ofSearch w) (role w i) s ≠
        S.γ (OneExit.ofSearch w') (role w' i) s := hne
    have hq : queenFin w = queenFin w' := by
      have : w.queen = w'.queen := hshape.2.2.2.2.2.2.1
      simp [queenFin, this]
    have hrole : role w' i = role w i := by simp [role, hq]
    rw [hrole] at hne'
    obtain ⟨j, t, ht0, ht1, hfound⟩ :=
      S.physical.wirelessComm (OneExit.ofSearch w) (OneExit.ofSearch w') (role w i) s hne'
    refine ⟨role w j, t, ht0, ht1, ?_⟩
    rcases hfound with h | h
    · exact Or.inl ⟨ht1, found_native S hw j t h⟩
    · have h' := found_native S hw' j t h
      rw [show role w' j = role w j by simp [role, hq]] at h'
      exact Or.inr ⟨ht1, h'⟩
  · intro w _
    change MobilityMatters.Search.NoFaults
      (fun i t => S.γ (OneExit.ofSearch w) (role w i) t) w.hidden ((nativePlan S).reports w)
    intro i
    exact reports_reliable (γ := fun i t => S.γ (OneExit.ofSearch w) (role w i) t)
      (fun _ _ => rfl) i
  · intro _ w r r' i t
    rfl
  · intro _ i
    rfl

/-- A concrete admitted instance: the exit at `(1, 0)`, three robots, queen `0`. -/
noncomputable def exampleInstance : SearchInstance :=
  { SearchInstance.ofDisk ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩ with k := 3 }

/-- `exampleInstance` — three robots, queen `0`, and the exit at `(1, 0)` — is a well-formed instance of `Models.parts_disk_priority_two`. -/
theorem exampleInstance_wf : Compose.WellFormed Models.parts_disk_priority_two exampleInstance := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change MobilityMatters.Problems.OneExit
      ({circlePoint 0} : Finset (EuclideanSpace ℝ (Fin 2)))
    simp [MobilityMatters.Problems.OneExit]
  · exact ⟨circlePoint_mem_sphere 0, rfl, rfl, by simp [exampleInstance, SearchInstance.ofDisk]⟩
  · change (0 : ℕ) < 3
    omega
  · change (0 : ℕ) < 3
    omega
  · change (∅ : Finset ℕ).card ≤ 0
    simp
  · exact ⟨fun _ => one_pos, fun _ => rfl⟩
  · intro h
    cases h

/-- The native strategy of a hand-written strategy, as an algorithm of the generated model. -/
noncomputable def solver (S : UnitStrategy 3 OneExit OneExit.exits) :
    Models.model_disk_priority_two.Algo :=
  ⟨nativePlan S, native_admissible S⟩

theorem solver_admits (S : UnitStrategy 3 OneExit OneExit.exits)
    (w : Models.model_disk_priority_two.World) : Models.model_disk_priority_two.admits (solver S) w := by
  change w.1.k = 3
  exact wf_team w.2

theorem solver_cost (S : UnitStrategy 3 OneExit OneExit.exits)
    (w : Models.model_disk_priority_two.World) :
    Models.model_disk_priority_two.cost (solver S) w = (38328 : ℝ) / 10000 := by
  change (nativePlan S).dist.expect (fun _ => (nativePlan S).T) = (38328 : ℝ) / 10000
  exact SearchDistribution.expect_const _ _

theorem solver_solves (S : UnitStrategy 3 OneExit OneExit.exits)
    (hS : ∀ w : OneExit, S.γ w 0 ((38328 : ℝ) / 10000) = w.exit.pos)
    (w : Models.model_disk_priority_two.World) : Models.model_disk_priority_two.Solves (solver S) w := by
  have hq := wf_queen w.2
  change ∃ (i : Fin 3) (t : ℝ), i.val = w.val.queen ∧ 0 ≤ t ∧ t ≤ (38328 : ℝ) / 10000 ∧
    ∃ e ∈ w.val.exits, S.γ (OneExit.ofSearch w.val) (role w.val i) t = e
  refine ⟨queenFin w.val, (38328 : ℝ) / 10000, ?_, by norm_num, le_rfl, w.val.hidden, ?_, ?_⟩
  · simp [queenFin, Nat.mod_eq_of_lt hq]
  · rw [wf_exits w.2]
    exact Finset.mem_singleton_self _
  · rw [role_queen, hS, actual_exit w.2]

/-- **The upper row** from the hand-written strategy of the lemma file. -/
theorem upper_of (S : UnitStrategy 3 OneExit OneExit.exits)
    (hS : ∀ w : OneExit, S.γ w 0 ((38328 : ℝ) / 10000) = w.exit.pos) :
    Claims.evacuation.obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0
      Models.model_disk_priority_two Models.model_disk_priority_two_assumptions := by
  refine ⟨solver S, trivial, trivial, trivial, ?_,
    ⟨⟨exampleInstance, exampleInstance_wf⟩, solver_admits S _⟩, fun w _ => solver_solves S hS w⟩
  intro w
  change Models.model_disk_priority_two.cost (solver S) w ≤ (38328 : ℝ) / 10000
  rw [solver_cost S w]

/-! ## The lower row -/

/-- The instance with three robots, queen `q`, and its single exit at `p`. -/
noncomputable def exitInstance (q : ℕ) (p : E) : SearchInstance :=
  { exampleInstance with hidden := p, exits := {p}, queen := q }

theorem exitInstance_wf {q : ℕ} (hq : q < 3) {p : E} (hp : p ∈ S1) :
    Compose.WellFormed Models.parts_disk_priority_two (exitInstance q p) := by
  refine ⟨rfl, ?_, ?_, hq, ?_, ?_, ?_, ?_⟩
  · change MobilityMatters.Problems.OneExit ({p} : Finset (EuclideanSpace ℝ (Fin 2)))
    simp [MobilityMatters.Problems.OneExit]
  · exact ⟨hp, rfl, rfl, by simp [exitInstance]⟩
  · change (0 : ℕ) < 3
    omega
  · change (∅ : Finset ℕ).card ≤ 0
    simp
  · exact ⟨fun _ => one_pos, fun _ => rfl⟩
  · intro h
    cases h

theorem exitInstance_sameShape (q : ℕ) (p p' : E) :
    SameShape (exitInstance q p) (exitInstance q p') := by
  simp [SameShape, exitInstance]

/-- Every admissible strategy of the generated model that solves every admitted instance
has deadline at least `3.6306`. -/
theorem deadline_ge
    (A : Models.model_disk_priority_two.Algo)
    (hsol : ∀ w, Models.model_disk_priority_two.admits A w →
      Models.model_disk_priority_two.Solves A w) :
    (36306 : ℝ) / 10000 ≤ A.val.T := by
  have hadm : Compose.Admissible Models.parts_disk_priority_two A.val := A.property
  obtain ⟨hk, hstart, hspeed, hdom, hcomm, -, -, -⟩ := hadm
  have hk3 : A.val.k = 3 := hk
  let c : Fin 3 → Fin A.val.k := Fin.cast hk3.symm
  let run : E → Fin 3 → ℝ → E := fun p i t => A.val.γ (exitInstance 0 p) A.val.coins (c i) t
  refine LemmasDiskPriorityTwo.queen_lower (run := run) (q := 0) ?_ ?_ ?_ ?_ ?_
  · intro p hp i
    have h := hstart _ (exitInstance_wf (q := 0) (by norm_num) hp) A.val.coins (c i)
    exact h.trans rfl
  · intro p hp i
    have h := hspeed _ (exitInstance_wf (q := 0) (by norm_num) hp)
    exact h.2 (c i)
  · intro p hp i t ht
    have h := hdom _ (exitInstance_wf (q := 0) (by norm_num) hp) A.val.coins (c i) t ht
    exact h
  · intro p p' hp hp' s hs0 hnp hnp' i
    by_contra hne
    obtain ⟨j, u, hu0, hus, hfound⟩ :=
      CommOk.found_of_none rfl (hcomm _ _ (exitInstance_wf (q := 0) (by norm_num) hp)
        (exitInstance_wf (q := 0) (by norm_num) hp')) (exitInstance_sameShape 0 p p')
        A.val.coins (c i) s hne
    rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
    · exact hnp (Fin.cast hk3 j) s' hs'0 (by linarith) hs'
    · exact hnp' (Fin.cast hk3 j) s' hs'0 (by linarith) hs'
  · intro p hp
    have h := hsol ⟨exitInstance 0 p, exitInstance_wf (q := 0) (by norm_num) hp⟩ (by
      change (3 : ℕ) = A.val.k
      rw [hk3])
    change ∃ (i : Fin A.val.k) (t : ℝ), i.val = 0 ∧ 0 ≤ t ∧ t ≤ A.val.T ∧
      ∃ e ∈ ({p} : Finset E), A.val.γ (exitInstance 0 p) A.val.coins i t = e at h
    obtain ⟨i, t, hi, ht0, htT, e, he, het⟩ := h
    refine ⟨t, ht0, htT, ?_⟩
    have hci : c 0 = i := Fin.ext (by simp [c, hi])
    have : e = p := Finset.mem_singleton.mp he
    change A.val.γ (exitInstance 0 p) A.val.coins (c 0) t = p
    rw [hci, het, this]

/-- The real measure of an algorithm of the generated model is its deadline. -/
theorem cost_eq (A : Models.model_disk_priority_two.Algo) (w : Models.model_disk_priority_two.World) :
    Models.model_disk_priority_two.cost A w = A.val.T := by
  change A.val.dist.expect (fun _ => A.val.T) = A.val.T
  exact SearchDistribution.expect_const _ _

/-! ## The rows -/

/-- **[Czyzowicz2018GodSaveQueen] Theorem 3.3** (survey Thm 10): the queen and two servants
evacuate the queen in time at most `3.8328`, over the generated model. -/
theorem obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0 :
    Claims.evacuation.obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0
      Models.model_disk_priority_two Models.model_disk_priority_two_assumptions := by
  obtain ⟨S, hS⟩ := LemmasDiskPriorityTwo.search2_upper
  exact upper_of S hS

/-- **[Czyzowicz2018GodSaveQueen] Theorem 4.6** (survey Thm 19): no algorithm of the generated
model evacuates the queen in time below `3.6306` (attained in every instance). -/
theorem obligation_lb_Czyzowicz2018GodSaveQueen_disk_priority_two_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2018GodSaveQueen_disk_priority_two_0
      Models.model_disk_priority_two Models.model_disk_priority_two_assumptions := by
  intro A hsol ε hε
  refine ⟨⟨exampleInstance, exampleInstance_wf⟩, ?_⟩
  have h1 := cost_eq A ⟨exampleInstance, exampleInstance_wf⟩
  have h2 := deadline_ge A hsol
  linarith

end MobilityMatters.Survey.Evacuation.RowsDiskPriorityTwo
