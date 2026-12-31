module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameDest

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a local rule realizes `genDest` in every similarity frame

Source: [Flocchini2017Uniform] (arXiv version). Subtask of #732; see the task brief.

Robots compute the same objects whatever their frame (Remark 4.1.13, p. 26; §4.2, p. 32): for
walker, finish and critical-point rules that commute with similarities, `genDest` commutes with
every frame (`genDest_frame`, in `AsyncCircleFrameDest`, subtasks #759-#762). `genDest` is never
empty (`genDest_nonempty`: `orStay`), so the local rule `genTarget` reads its view, picks a point
of `genDest` in its own coordinates, and that point is a destination of `genDest` in global
coordinates for every frame.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2 `genDest` is nonempty | `genDest_nonempty` | PROVED |
| §4.2 the local rule | `genTarget` | DEFINITION |
| §4.2, Remark 4.1.13: a local rule realizes `genDest` in every frame | `exists_genSpec` | PROVED (uses `genDest_frame`, proved in subtasks #759-#762) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- `genDest` is never empty: a robot without destination stays. -/
theorem genDest_nonempty (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (S : Finset P)
    (x : P) : (genDest W Fs Cr S x).Nonempty := by
  unfold genDest orStay
  split_ifs with h
  · exact h
  · exact Set.singleton_nonempty x

/-- The local rule: a chosen destination of `genDest`, read in the robot's own coordinates. -/
noncomputable def genTarget (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule)
    (v : View .none) : P :=
  (genDest_nonempty W Fs Cr v.seen v.own).choose

theorem exists_genSpec {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hW : WalkerEquivariant W) (hF : FinishEquivariant Fs) (hC : CritEquivariant Cr) :
    ∃ target : View .none → P, GenSpec target W Fs Cr := by
  refine ⟨genTarget W Fs Cr, fun F S x hx => ?_⟩
  have h : genTarget W Fs Cr ⟨F.toLocal x, S.image F.toLocal⟩ ∈
      genDest W Fs Cr (S.image F.toLocal) (F.toLocal x) :=
    (genDest_nonempty W Fs Cr (S.image F.toLocal) (F.toLocal x)).choose_spec
  have h' : genTarget W Fs Cr ⟨F.toLocal x, S.image F.toLocal⟩ ∈
      F.toLocal '' genDest W Fs Cr S x := genDest_frame hW hF hC F hx ▸ h
  obtain ⟨y, hy, hxy⟩ := h'
  rw [← hxy, Frame.toGlobal_toLocal]
  exact hy

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
