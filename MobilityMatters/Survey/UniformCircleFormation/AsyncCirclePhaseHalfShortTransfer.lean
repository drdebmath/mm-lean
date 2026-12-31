module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortTransferDest
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRelayStart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRelayStep
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRelayProgress
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRelayFinish

@[expose] public section

/-!
# Finite relay from one robot to two on the short ray

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_transfer` | PROVED |

Proof. `halfShort_relay_start` gives the relay invariant after the first departure,
`halfShort_relay_step` preserves it through each event while the mover is off its fixed negative
SEC/3 destination, `halfShort_relay_reaches` (fairness, unit-minimum progress) gives arrival, and
`halfShort_relay_finish` freezes a two-on-short-ray configuration.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem halfShort_transfer {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 1 i q) :
    ∃ u, t ≤ u ∧ FrozenAt r u ∧ HalfShortLine (cfgAt r u) v 2 := by
  obtain ⟨s, j, a, side, hts, hG, hAt⟩ := halfShort_relay_start hn hT r hI hF hturn
  let c := center (cfgAt r t)
  let R := radius (cfgAt r t)
  obtain ⟨u, hsu, hu, hAtu⟩ :=
    halfShort_relay_reaches hT r hF i (c - (R / 3) • v)
      (fun k => HalfShortRelayAt r k (r.posAt t) v i j c R a side) hAt
      (fun k _ hk hoff => halfShort_relay_step hn hT r (hI k) hG hk hoff)
  obtain ⟨w, huw, hfrozen, hline⟩ := halfShort_relay_finish hn hT r hI hF hG hAtu hu
  exact ⟨w, hts.trans (hsu.trans huw), hfrozen, hline⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
