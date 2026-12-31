module

public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-! # Admissibility facts about composed plane models

The instance and program constraints read from the assumption parts, moved verbatim from
`Assemble/Plane/ComposeFacts.lean` (hub task 1966) so that importers needing only these facts do
not depend on the family goal modules. `Parts.uniform_admissible` matches on the axes only to
choose the light-system lemma (positionally, so it must be updated when an axis field is added).
No survey status is changed.
-/
namespace MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane

/-- The instance constraint read from the parts. -/
abbrev Parts.WellFormed (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) :=
  (X.readings axes goal).wellFormed

/-- The instance constraint, with the start condition of the parts (hub task 374) unguarded: the
team, the body's start condition, the parts' start condition and the goal's. -/
theorem Parts.wellFormed_iff (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) (w : PlaneWorld) :
    X.WellFormed axes goal w ↔ TeamOk goal.team w.1 ∧ X.body.holds w.2.start ∧
      X.startCondition.holds w.2.start ∧ X.goal.start axes X.visibility w :=
  and_congr Iff.rfl (and_congr Iff.rfl (StartCondition.guard_iff _ _ _))

/-- At the default start condition `.any` the instance constraint is the old one: the team, the
body's start condition and the goal's (hub task 374). -/
theorem Parts.wellFormed_of_any (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (h : X.startCondition = .any) (w : PlaneWorld) :
    X.WellFormed axes goal w ↔ TeamOk goal.team w.1 ∧ X.body.holds w.2.start ∧
      X.goal.start axes X.visibility w := by
  rw [Parts.wellFormed_iff, h]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)

/-- The program constraint read from the parts. -/
abbrev Parts.Admissible (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    {k : ℕ} (p : PlaneProgram axes k) : Prop := (X.readings axes goal).admissible k p

/-- Extract the constraint on each pattern-specific algorithm. -/
theorem Parts.admissible_at (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} {p : PlaneProgram axes k} (h : X.Admissible axes goal p) (F : Multiset P) :
    X.algorithm.holds (p.at F) := h.2.1 F

/-- Construct admissibility for a constant program from the parts' constraints. -/
theorem Parts.admissible_ofAlgo (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} (a : PlaneAlgo axes k)
    (hl : LightConstraint X.memory.access (PlaneAlgo.system axes a))
    (ha : X.algorithm.holds a) (ht : TeamOk goal.team k) :
    X.Admissible axes goal (PlaneProgram.ofAlgo a) := ⟨hl, fun _ => ha, ht⟩

/-- In the round branch, a solver is precisely a proof for every admitted run. -/
theorem solves_iff_runs {axes : PlaneAxes} {goal : PlaneGoal} (R : Readings axes)
    (hne : ¬ R.events) (a : (modelOf axes goal R).Algo)
    (w : (modelOf axes goal R).World) :
    (modelOf axes goal R).Solves a w ↔ a.1 = w.1.1 ∧
      ∀ (h : w.1.1 = a.1) (e : PlaneRun axes (a.2.1.at w.1.2.pattern)),
        Admitted R a.2.1 h w.1.2 e → R.goalRun _ _ e w.1.2.pattern := by
  change (a.1 = w.1.1 ∧ (if R.events then _ else _)) ↔ _
  rw [ite_eq_right hne]
  constructor
  · rintro ⟨ht, hs⟩
    exact ⟨ht, fun h e he => hs h e he.1 he.2.1 he.2.2.1 he.2.2.2⟩
  · rintro ⟨ht, hs⟩
    exact ⟨ht, fun h e hi hσ hf hd => hs h e ⟨hi, hσ, hf, hd⟩⟩


/-- Uniform programs satisfy the parts' program constraints when their light access fits. -/
theorem Parts.uniform_admissible (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (h : X.memory.access = axes.memory.access) (u : PlaneUniformProgram axes) :
    ∀ k, TeamOk goal.team k → X.Admissible axes goal (u.run k) := by
  intro k hk
  refine ⟨?_, ?_, hk⟩
  · rw [h]
    cases axes with
    | mk body scheduler memory frames movement multiplicity visibility opacity faults
        faultBudget algorithm ids crashAllButOne recorded connectedGatheringStart connectedGatheringStart_valid atomicAsync =>
      cases opacity with
      | transparent =>
        cases memory with
        | oblivious => exact planeLightSystem_oblivious k multiplicity.level visibility.visibility movement.movement
        | fsta => exact planeLightSystem_fsta k multiplicity.level visibility.visibility movement.movement u.c
        | fcom => exact planeLightSystem_fcom k multiplicity.level visibility.visibility movement.movement u.c
        | lights => exact planeLightSystem_lumi k multiplicity.level visibility.visibility movement.movement u.c
      | «opaque» =>
        cases memory with
        | oblivious => exact planeSightSystem_oblivious k multiplicity.level visibility.visibility movement.movement _
        | fsta => exact planeSightSystem_fsta k multiplicity.level visibility.visibility movement.movement u.c _
        | fcom => exact planeSightSystem_fcom k multiplicity.level visibility.visibility movement.movement u.c _
        | lights => exact planeSightSystem_lumi k multiplicity.level visibility.visibility movement.movement u.c _
  · intro F
    exact X.algorithm.holds_of_stateBlind _ (by intro s s' v; rfl)

/-- The group constraint follows from the parts' frames reading. -/
theorem Parts.frames_allowed (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} {a : PlaneAlgo axes k} {e : PlaneRun axes a}
    (h : (X.readings axes goal).frames k a e) :
    Common.FramesAllowed Common.Plane.Similarity X.frames.group
      .selfInconsistent k (fun t i => Frame.similarity ((e.adv t).frames i)) :=
  Assumptions.Model.FramePersistence.framesAllowed_selfInconsistent
    (p := X.framePersistence) (PlaneUnit.withUnit.left h)

/-- Unit-scale frames satisfying the group meet the parts' frames constraint. -/
theorem Parts.frames_of_one (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} {a : PlaneAlgo axes k} {e : PlaneRun axes a}
    (h : Common.FramesAllowed Common.Plane.Similarity X.frames.group
      .selfInconsistent k (fun t i => Frame.similarity ((e.adv t).frames i)))
    (h1 : ∀ t i, ((e.adv t).frames i).scale = 1)
    (hp : X.framePersistence.guard True
      (∀ t i, Frame.similarity ((e.adv t).frames i) = Frame.similarity ((e.adv 0).frames i)) :=
      by trivial) :
    (X.readings axes goal).frames k a e :=
  PlaneUnit.withUnit_intro
    ((Assumptions.Model.FramePersistence.framesAllowed_mode_iff X.framePersistence).2
      (Assumptions.Model.FramePersistence.guard_map (fun _ => h) id hp))
    (PlaneUnit.holds_of_one _ h1)


/-- The algorithm-level constraint, without a quantifier over input patterns. -/
def Parts.AlgoAdmissible (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    {k : ℕ} (a : PlaneAlgo axes k) : Prop :=
  LightConstraint X.memory.access (PlaneAlgo.system axes a) ∧
    X.algorithm.holds a ∧ TeamOk goal.team k

/-- Each pattern of an admissible program gives an admissible algorithm. -/
theorem Parts.algoAdmissible_at (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} {p : PlaneProgram axes k} (h : X.Admissible axes goal p) (F : Multiset P) :
    X.AlgoAdmissible axes goal (p.at F) := ⟨h.1, h.2.1 F, h.2.2⟩


end MobilityMatters.Assemble.Plane.Compose
