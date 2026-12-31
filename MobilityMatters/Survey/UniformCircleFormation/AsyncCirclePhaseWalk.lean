module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinish
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseLinkTwo

@[expose] public section

/-!
# Uniform circle formation in ASYNC: from the finish lines to the next walker configuration

Source: [Flocchini2017Uniform] (arXiv version), §5.3 Lemmas 5.3.8-5.3.9 pp. 63-66 and the second
paragraph of the proof of Lemma 5.3.13 p. 70 (non-walkers to `SEC`, new walkers to `SEC/3`).
Subtask of #964 (part C of #751, shared with #731).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.8-5.3.9 (pp. 63-66) from `finishCfg Fs R(t_i)`, with the footprint set unchanged; proof of Lemma 5.3.13, second paragraph (p. 70) | `walk_phase` | PROVED, assuming `RulesOk`, `CritOk`, `GenSpec`, collision freedom `hI` (#962), fairness, `¬ Goal`, `LinkAt` |

The proof is `walk_phase_two` (`AsyncCirclePhaseLinkTwo`, #6991). The Biangular partial move of
`waiting_moves_all_foot` (#1268) does not occur here: `finishCfg Fs R(t_i)` is Valid and Ready, and
from such a configuration Move All to SEC selects every internal robot (`ready_subset_selectC`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemmas 5.3.8-5.3.9: once the internal robots of `R(t_i)` stand frozen on their finish lines,
the run reaches a later time `t_(i+1)` (`LinkAt`) by radial moves only (footprint set unchanged). -/
theorem walk_phase {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) {t1 : ℕ}
    (ht1 : t ≤ t1) (hz : FrozenAt r t1) (hc : cfgAt r t1 = finishCfg Fs (cfgAt r t)) :
    ∃ t' > t1, LinkAt W r t' ∧ footSet (cfgAt r t') = footSet (cfgAt r t1) := by
  exact walk_phase_two hn hR hC hT r h0 hI hF hG hL ht1 hz hc

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
