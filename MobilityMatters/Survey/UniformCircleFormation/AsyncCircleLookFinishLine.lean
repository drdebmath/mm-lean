module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookEarly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishWindow
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishFrozen

@[expose] public section

/-!
# Looks during finish-line movements

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform | `look_during_finish_line` | PROVED (from `finish_line_window_safe` #1001 and `finish_line_first_frozen` #1002, both sorry-free; under the stated premises, incl. the `hresume` hand-off) |

Restub (#976 retry, 23 Nov 2026): statement unchanged, but `LookPathLaws` (restubbed in #968)
now has the field `moving` (a moving robot's path is exactly the rest of its segment), which
excludes the retained-chord five-event obstruction of the earlier #979 attempt. Source:
Flocchini2017Uniform arXiv Lemma 5.3.10, pp. 65-66.

Proof (#979 retry): take the first frozen time `v` in `(u, t]`. If there is none, the Look at `t`
lies in the finish-line window and `finish_line_window_safe` (#1001) applies. Otherwise
`finish_line_first_frozen` (#1002) makes `v` an `InnerDiskEntry`, where `hresume` applies, or a
`MatchingEntry`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem look_during_finish_line {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {tg : View .none → P}
    (hT : GenSpec tg W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (t : ℕ) (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (u : ℕ) (hu : u ≤ t) (hentry : InnerDiskEntry r path u)
    (hfrozen : FrozenAt r u) (hvalid : IsValid (cfgAt r u)) (hready : IsReady (cfgAt r u))
    (houtside : ¬ ∃ x ∈ cfgAt r u, InInt3 (cfgAt r u) x)
    (hoff : ∃ x ∈ intPts (cfgAt r u), ¬ OnFinishLine Fs (cfgAt r u) x)
    (hresume : ∀ v, u < v → v ≤ t → InnerDiskEntry r path v →
      LookPathsSafe r path t ∨ ∃ w, v ≤ w ∧ w ≤ t ∧ MatchingEntry r w) :
    LookPathsSafe r path t ∨ ∃ v, u ≤ v ∧ v ≤ t ∧ MatchingEntry r v := by
  classical
  by_cases hex : ∃ w, u < w ∧ w ≤ t ∧ FrozenAt r w
  · let v := Nat.find hex
    obtain ⟨huv, hvt, hfv⟩ : u < v ∧ v ≤ t ∧ FrozenAt r v := Nat.find_spec hex
    have hmin : ∀ w, u < w → w < v → ¬ FrozenAt r w := fun w huw hwv hfw =>
      Nat.find_min hex hwv ⟨huw, hwv.le.trans hvt, hfw⟩
    have hDv : ∀ s ≤ v, ∀ i j, i ≠ j → Disjoint (path s i) (path s j) :=
      fun s hs => hD s (hs.trans hvt)
    rcases finish_line_first_frozen hn hR hC hT r path hpath v hDv u huv hentry hfrozen hvalid
        hready houtside hoff hfv hmin with hE | hM
    · rcases hresume v huv hvt hE with h | ⟨w, hvw, hwt, hw⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, huv.le.trans hvw, hwt, hw⟩
    · exact Or.inr ⟨v, huv.le, hvt, hM⟩
  · exact Or.inl (finish_line_window_safe hn hR hC hT r path hpath t hD u hu hentry hfrozen
      hvalid hready houtside hoff fun w huw hwt hfw => hex ⟨w, huw, hwt, hfw⟩)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
