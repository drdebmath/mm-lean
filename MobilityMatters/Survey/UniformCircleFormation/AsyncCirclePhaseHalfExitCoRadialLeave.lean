module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeaveOuter
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeaveInner
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeaveClean

@[expose] public section

/-!
# Half-disk exit, first non-Co-radial time: the invariant of Lemma 5.3.4

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.5 pp. 59-61 at the Half-disk exit of Lemma 5.3.6 p. 63 | `half_exit_coRadial_leave` | PROVED (assembled from #5149 `half_exit_coRadial_leave_outer`, #5150 `half_exit_coRadial_leave_inner`, #5151 `half_exit_coRadial_leave_clean`, all proved; standard axioms) |

Import closure: 87 files, over the budget of 60; the fixed stub import `AsyncCirclePhaseHalfDefs` alone has 75.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.5 (p. 61) from a non-frozen Half-disk exit time `t4`: at the first time `t1` at which
the configuration is not Co-radial, the invariant `rifInv` of the proof of Lemma 5.3.4 holds
around the disk at `t1` (clean legs; robots at distance `≥ R/3` frozen; the others inside
`SED/3` with legs in `SED/3`). Assembly of the three `rifInv` conjuncts, proved as pieces
#5149 (`half_exit_coRadial_leave_outer`), #5150 (`half_exit_coRadial_leave_inner`) and
#5151 (`half_exit_coRadial_leave_clean`). -/
theorem half_exit_coRadial_leave {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t1 : ℕ}
    (hx : HalfExitAt r t4) (h41 : t4 ≤ t1)
    (hco : ∀ t, t4 ≤ t → t < t1 → IsCoRadial (cfgAt r t)) (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    rifInv (center (cfgAt r t1)) (radius (cfgAt r t1)) (r.posAt t1) (r.posAt t1)
      (pcPend r t1) := by
  refine ⟨half_exit_coRadial_leave_clean hn hT r hI hx h41 hco hnco, ?_,
    half_exit_coRadial_leave_inner hn hT r hI hx h41 hco hnco⟩
  intro i hi
  exact ⟨rfl, half_exit_coRadial_leave_outer hn hT r hI hx h41 hco hnco i hi⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
