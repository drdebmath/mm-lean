module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseStart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinishSafe
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinishHome

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.3.10 over the event runs

Source: [Flocchini2017Uniform] (arXiv version), §5.3 Lemma 5.3.10 pp. 65-66. Subtask of #973
(part of #964/#751/#732, shared with #731). From a time `t_i` (`LinkAt`) the internal robots
reach their finish lines on `SEC/3` (finish set unchanged) and the swarm is frozen there. The
conclusion is `finishCfg Fs (cfgAt r t)` of `AsyncCirclePhaseFinish`, written out.

Route: `t1` is the first time at which every internal robot of `cfgAt r t` stands at its finish
target (`FinHome`; it exists by `finish_run_home`, subtask #1019). Up to that time the invariant of
`finish_run_safe` (subtask #1018) holds: the external robots have not moved, and at `t1` every
pending *Move* is trivial, so the swarm is frozen at `extPts R ∪ F'(Fs R (I(R)))`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.10, pp. 65-66 | `finish_phase_run` | PROVED assuming collision freedom (`hI`); uses `finish_run_safe` (#1018) and `finish_run_home` (#1019), both proved |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.10 over the actual event runs: from a time `t_i` there is a frozen time `t1 ≥ t_i`
at which the internal robots stand on `SEC/3` at the anti-footprints of their finish points. -/
theorem finish_phase_run {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) :
    ∃ t1 ≥ t, FrozenAt r t1 ∧ cfgAt r t1 = extPts (cfgAt r t) ∪
      ((intPts (cfgAt r t)).image (Fs (cfgAt r t))).image (antiFoot (cfgAt r t)) := by
  classical
  have hex : ∃ s, t ≤ s ∧ FinHome Fs r t s := by
    obtain ⟨s0, hs0t, hs0⟩ := finish_run_home hn hR hC hT r h0 hI hF hG hL
    exact ⟨s0, hs0t, hs0⟩
  have hs : t ≤ Nat.find hex ∧ FinHome Fs r t (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ u, t ≤ u → u < Nat.find hex → ¬ FinHome Fs r t u :=
    fun u hu hus hH => Nat.find_min hex hus ⟨hu, hH⟩
  obtain ⟨-, -, -, -, -, -, hext, -, hfz⟩ :=
    finish_run_safe hn hR hC hT r h0 hI hF hG hL hs.1 hmin
  refine ⟨Nat.find hex, hs.1, hfz hs.2, ?_⟩
  ext y
  rw [Finset.mem_union, Finset.image_image]
  constructor
  · intro hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have hR0 : r.posAt t i ∈ cfgAt r t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    by_cases he : OnSEC (cfgAt r t) (r.posAt t i)
    · have he' : r.posAt t i ∈ extPts (cfgAt r t) := Finset.mem_filter.2 ⟨hR0, he⟩
      left
      rw [(hext i he').1]
      exact he'
    · have hi' : r.posAt t i ∈ intPts (cfgAt r t) := Finset.mem_filter.2 ⟨hR0, he⟩
      right
      rw [hs.2 i hi']
      exact Finset.mem_image.2 ⟨_, hi', rfl⟩
  · rintro (hy | hy)
    · obtain ⟨hyR, -⟩ := Finset.mem_filter.1 hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hyR
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (hext i hy).1⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hxR, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxR
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hs.2 i hx⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
