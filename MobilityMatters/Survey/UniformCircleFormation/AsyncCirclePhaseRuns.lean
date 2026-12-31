module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseSafety
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseLink

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the phases over the event runs

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.3.1–5.3.10. Subtask of #732.

The phase proofs (`phases_injective`, `phases_start`, `phases_link`) use `CritOk.annulus_stop` to
prevent a partially completed cautious move from reentering Ready, `CritOk.finite_stops` to apply
Lemma 5.1.1, and `CritOk.intercept` once a frozen start and `CautiousPrefix` have been established.

| Source | Lean statement | Status |
| --- | --- | --- |
| §5.1 Lemma 5.1.1, Theorem 5.1.2; §5.3 Lemmas 5.3.1–5.3.10 (pp. 57–66); proof of Lemma 5.3.13, first part (pp. 69–71) | `phases` | PROVED, for every walker, finish and critical-point rule with `RulesOk`, `CritOk` and `GenSpec` (from `phases_injective` #962, `phases_start` #963, `phases_link` #964, all proved) |

`RulesOk`, `CritOk` and `GenSpec` are the interface to the concrete rules and are hypotheses of
`phases`; this file does not prove them for any rule. A link with `S_(i+1) = S_i` is not
excluded, and that the chain of links ends (Lemmas 5.3.11–5.3.13) is not proved here.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

theorem phases {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0)) :
    (∀ t, Function.Injective (r.posAt t)) ∧
      (r.Fair → UniformCircleFormation.Goal r.posAt ∨
        ∃ ts : ℕ → ℕ, StrictMono ts ∧ ∀ i, FrozenAt r (ts i) ∧
          ValidChainLink W Fs n (footSet (cfgAt r (ts i))) (footSet (cfgAt r (ts (i + 1))))) := by
  have hI := phases_injective hn hR hC hT r h0
  refine ⟨hI, fun hF => ?_⟩
  by_cases hG : UniformCircleFormation.Goal r.posAt
  · exact Or.inl hG
  right
  obtain ⟨t0, ht0⟩ := phases_start hn hR hC hT r h0 hI hF hG
  have step : ∀ s : {t // LinkAt W r t}, ∃ s' : {t // LinkAt W r t}, s.1 < s'.1 ∧
      ValidChainLink W Fs n (footSet (cfgAt r s.1)) (footSet (cfgAt r s'.1)) := by
    intro s
    obtain ⟨t', ht', hL, hV⟩ := phases_link hn hR hC hT r h0 hI hF hG s.2
    exact ⟨⟨t', hL⟩, ht', hV⟩
  choose g hg using step
  have hs : ∀ i, g^[i + 1] ⟨t0, ht0⟩ = g (g^[i] ⟨t0, ht0⟩) := fun i =>
    Function.iterate_succ_apply' g i _
  refine ⟨fun i => (g^[i] ⟨t0, ht0⟩).1, strictMono_nat_of_lt_succ fun i => ?_,
    fun i => ⟨(g^[i] ⟨t0, ht0⟩).2.1, ?_⟩⟩
  · simp only [hs]
    exact (hg _).1
  · simp only [hs]
    exact (hg _).2

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
