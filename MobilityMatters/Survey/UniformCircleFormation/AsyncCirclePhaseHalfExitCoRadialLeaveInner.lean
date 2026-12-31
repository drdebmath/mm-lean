module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeaveInnerDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeaveInnerLegs

@[expose] public section

/-!
# Uniform circle formation in ASYNC: inner robots at the first non-Co-radial time after the Half-disk exit

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.5 pp. 59-61 and Lemma 5.3.6 pp. 61-63
(hand-off from the Half-disk exit `t4` to the first non-Co-radial time `t1`). Hub #5150, the inner
conjunct of `rifInv` for hub #5144.

The disk is fixed on `[t4, t1]` (`half_exit_coRadial_disk_fixed`, #5170), and every pending end is the
robot's position or lies on a segment from it to a point of the closed `SED/3`
(`half_exit_coRadial_leave_inner_legs`, #5171); convexity gives the pending end of an inner robot in
`SED/3`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 63 / Lemma 5.3.5 pp. 59-61, inner conjunct of `rifInv` at `t1` | `half_exit_coRadial_leave_inner` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Inner conjunct of `rifInv` at the first non-Co-radial time after the Half-disk exit. -/
theorem half_exit_coRadial_leave_inner {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t1 : ℕ}
    (hx : HalfExitAt r t4) (h41 : t4 ≤ t1)
    (hco : ∀ t, t4 ≤ t → t < t1 → IsCoRadial (cfgAt r t)) (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    ∀ i, dist (r.posAt t1 i) (center (cfgAt r t1)) < radius (cfgAt r t1) / 3 → dist (r.posAt t1 i) (center (cfgAt r t1)) ≤ radius (cfgAt r t1) / 3 ∧ dist (pcPend r t1 i) (center (cfgAt r t1)) ≤ radius (cfgAt r t1) / 3 ∧ (pcPend r t1 i ≠ r.posAt t1 i → dist (r.posAt t1 i) (center (cfgAt r t1)) < radius (cfgAt r t1) / 3) := by
  intro i hi
  refine ⟨le_of_lt hi, ?_, fun _ => hi⟩
  exact half_exit_coRadial_leave_inner_legs hn hT r hI hx h41 hco hnco (half_exit_coRadial_disk_fixed hn hT r hI hx h41 hco hnco) i hi

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
