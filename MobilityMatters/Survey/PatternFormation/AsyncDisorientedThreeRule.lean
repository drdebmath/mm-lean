module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedChoice
public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedSeqCert
public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeDefs
public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeGeom
public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeTypeI
public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeTypeII

@[expose] public section

/-!
# Pattern formation without agreement: three robots, the ad-hoc algorithm of Thm 2 (split of hub task 1732, restubbed)

[Cicerone2019Asynchronous] Thm 2 (§6 p.11-12): three robots form every non-point pattern of three
points (multiplicities allowed) from every injective leader configuration, in
`model_async_disoriented`.  Restubbed on 27 Nov 2026: the first stub asked for a
similarity-equivariant rule with a `BatchCert`, which is false for collinear starts (Lean
counterexample `three_batch_false`, `ownscratch/lane1/ThreeFalse.lean`).  The rule is now read in
the robot's frame and the adversary chooses among the targets (`ChoiceCert`,
`AsyncDisorientedChoice.lean`).

The rule (`threeRule`) picks one point of the frame-free target sets `Three.threeT F`
(`AsyncDisorientedThreeDefs.lean`, design of the hub task 1744 notes, 3-4 Dec 2026: one mover per
good configuration, straight moves replacing the paper's rotation).  The certificate comes from
`certI` (patterns with a strictly longest side or a double point) and `certII` (isosceles and
equilateral patterns), through `seq_of_set`, `choice_of_seq` and `choiceCert_transfer`
(`AsyncDisorientedSeqCert.lean`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2019Asynchronous] Thm 2 (§6 p.11-12), three robots | `three_choice` | PROVED from the subtasks `certI`, `certII`, `threeT_equivariant` (hub 2860-2863) |
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule

open MobilityMatters.Plane

/-- `ThreeCert F` is `SetCert (threeT F) F 3`. -/
def Three.ThreeCert.toSetCert {F : Multiset P} (C : Three.ThreeCert F) : SetCert (Three.threeT F) F 3 where
  Good := C.Good
  measure := C.measure
  start := C.start
  stay := C.stay
  final := C.final
  single := C.single
  keep := C.keep
  next := C.next

open Classical in
/-- The rule of `three_choice`: for each pattern of three points that is not a point, one point
of the target set `Three.threeT F`. -/
noncomputable def threeRule : GlobalRule := fun F =>
  if F.card = 3 ∧ ¬ ∃ p : P, F = Multiset.replicate 3 p then setTargetRule (Three.threeT F) F
  else fun _ x => x

/-- **[Cicerone2019Asynchronous] Thm 2**: three robots form every non-point pattern of three
points (multiplicities allowed), as a rule with a choice certificate. -/
theorem three_choice : ∃ D : GlobalRule,
    ∀ F : Multiset P, F.card = 3 → (¬ ∃ p : P, F = Multiset.replicate 3 p) →
      Nonempty (ChoiceCert D F 3) := by
  refine ⟨threeRule, fun F hF hnp => ?_⟩
  have h : F.card = 3 ∧ ¬ ∃ p : P, F = Multiset.replicate 3 p := ⟨hF, hnp⟩
  have hDF : threeRule F = setTargetRule (Three.threeT F) F := by
    unfold threeRule
    exact ite_eq_left_of_eq_true _ _ (eq_true h)
  have hc : (∀ S x, (Three.threeT F S x).Nonempty) ∧ Nonempty (Three.ThreeCert F) := by
    by_cases hII : Three.IsTypeII F
    · exact Three.certII F hF hII
    · exact Three.certI F hF hnp hII
  obtain ⟨hne, ⟨C⟩⟩ := hc
  exact ⟨choiceCert_transfer hDF (choice_of_seq
    (seq_of_set (Three.threeT F) (Three.threeT_equivariant F) hne F 3 C.toSetCert))⟩

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule
