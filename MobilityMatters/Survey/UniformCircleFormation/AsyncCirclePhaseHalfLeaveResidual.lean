module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadial

@[expose] public section

/-!
# Half-disk exit with lateral motion on a pending leg

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, p. 63 (non-Co-radial exit) | `half_exit_noncoradial_interior` | PROVED |
| Flocchini2017Uniform, Lemma 5.3.6, p. 63 | `half_exit_lateral_freezes` | PROVED: branch (ii) is empty (contradicts `HalfExitAt`); branch (i) by `half_exit_coRadial_freezes` (subtask #4857, built, standard axioms) |

Branch (ii) (not Co-radial, a pending leg whose robot is not inside `SED/3`) is empty: by
`HalfExitAt` (clause 3 as repaired on 18 Dec 2026) such a robot is on an `EarlyRadial` leg (then it
is inside `SED/3`), on a `HalfLateral` leg (then it is co-radial) or on a `HalfRefill` leg (then it is
co-radial with the robot `e` on `SEC`); the last two contradict non-Co-radiality.
Branch (i) (Co-radial with non-frozen legs) is Lemma 5.3.5 (pp. 59-61) from a non-frozen start:
`half_exit_coRadial_freezes` (hub #4857, `AsyncCirclePhaseHalfExitCoRadial.lean`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- At a Half-disk exit time that is not Co-radial, every robot with a pending leg is inside
`SED/3` (Flocchini2017Uniform, Lemma 5.3.6, p. 63: "the hypotheses of Lemma 5.3.4 are satisfied
at t4"). -/
theorem half_exit_noncoradial_interior {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {t : ℕ} (hx : HalfExitAt r t)
    (hnc : ¬ IsCoRadial (cfgAt r t)) :
    ∀ i, pcPend r t i ≠ r.posAt t i → InInt3 (cfgAt r t) (r.posAt t i) := by
  intro i hne
  by_contra hin
  obtain ⟨-, -, h3, -⟩ := hx
  rcases h3 i with h | h | ⟨-, hco⟩ | ⟨e, he, hex, -, hray, -⟩
  · exact hne h
  · exact hin h.2.1
  · exact hnc ⟨_, rif_mem r t i, hco hin⟩
  · exact hnc ⟨_, rif_mem r t i, e, he, fun h => hex h.symm, hray⟩

/-- The two residual branches of the Half-disk hand-off contain a lateral pending move.
The co-radial branch cannot use a same-ray hand-off; the non-co-radial branch has a
nontrivial pending leg whose robot is on the boundary of `SED/3`. -/
theorem half_exit_lateral_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t4 : ℕ}
    (hx : HalfExitAt r t4)
    (hbranch :
      (IsCoRadial (cfgAt r t4) ∧
        ¬ (∀ i, pcPend r t4 i = r.posAt t4 i ∨
          (EarlyRadial (cfgAt r t4) (r.posAt t4 i) (pcPend r t4 i) ∧
            SameRay ℝ (pcPend r t4 i - center (cfgAt r t4))
              (r.posAt t4 i - center (cfgAt r t4))))) ∨
      (¬ IsCoRadial (cfgAt r t4) ∧
        ¬ (∀ i, pcPend r t4 i ≠ r.posAt t4 i → InInt3 (cfgAt r t4) (r.posAt t4 i)))) :
    ∃ t, t4 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  rcases hbranch with ⟨hco, _hnot⟩ | ⟨hnc, hnot⟩
  · exact half_exit_coRadial_freezes hn hR hC hT r hI hF hx hco
  · exact absurd (half_exit_noncoradial_interior r hx hnc) hnot

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
