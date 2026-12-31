module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseStart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseWalk

@[expose] public section

/-!
# Uniform circle formation in ASYNC: one link `t_i → t_(i+1)` of the frozen walker configurations

Source: [Flocchini2017Uniform] (arXiv version), §5.3 Lemmas 5.3.8-5.3.10 pp. 63-66 and the second
paragraph of the proof of Lemma 5.3.13 p. 70 (`R(t_(i+1))` is obtained from `R(t_i)` by moving the
internal robots to their finish lines, then the non-walkers to `SEC` and the new walkers to
`SEC/3`; `S_i = F(R(t_i))`). Subtask of #751 (part of #732, shared with #731).

The proof composes `link_footSet` and `finish_phase` (Lemma 5.3.10, `AsyncCirclePhaseFinish`,
#973) with `walk_phase` (Lemmas 5.3.8-5.3.9, `AsyncCirclePhaseWalk`, #974).

| Source | Lean name | Status |
| --- | --- | --- |
| second paragraph of the proof of Lemma 5.3.13 (p. 70), with Lemmas 5.3.8-5.3.10 | `phases_link` | PROVED, assuming `RulesOk`, `CritOk`, `GenSpec`, collision freedom `hI` (#962), fairness, `¬ Goal`, `LinkAt` at `t` |

`S_(i+1) = S_i` is not excluded: if the internal robots of `R(t_i)` already stand on their finish
lines, the link is trivial (`link_home_stay`, `AsyncCirclePhaseLinkTwo`). That the chain ends is
the subject of Lemmas 5.3.11-5.3.12, not of this file.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- One link of the proof of Lemma 5.3.13: from a time `t_i` a fair collision-free run that never
reaches the goal reaches a later time `t_(i+1)`, and the footprint sets form a `ValidChainLink`. -/
theorem phases_link {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) :
    ∃ t' > t, LinkAt W r t' ∧
      ValidChainLink W Fs n (footSet (cfgAt r t)) (footSet (cfgAt r t')) := by
  obtain ⟨hcard, hV, hS, hW, hnext⟩ := link_footSet hn hR hC hT r h0 hI hF hG hL
  obtain ⟨t1, ht1, hz, hc⟩ := finish_phase hn hR hC hT r h0 hI hF hG hL
  obtain ⟨t', ht', hL', hfoot⟩ := walk_phase hn hR hC hT r h0 hI hF hG hL ht1 hz hc
  refine ⟨t', by omega, hL', hcard, hV, hS, hW, ?_⟩
  rw [hfoot, hc, hnext]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
