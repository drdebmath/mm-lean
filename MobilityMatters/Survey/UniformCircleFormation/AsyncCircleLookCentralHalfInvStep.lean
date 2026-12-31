module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepEngine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepFrame
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepRays
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass1
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass2
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass4
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStepClass5

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #1080: `centralHalf_inv_step_core` is `centralHalf_inv_step` stated for `CentralHalfInvCore`
(a definitional copy of `CentralHalfInv`, see AsyncCircleLookCentralHalfInvDefs.lean).

The step is assembled from the pieces of task #2417 (subtasks 2453–2460): the engine fact (one event
moves at most one robot, along its *Move*), the frame (centre, radius, anchors), the ray clause, and
one lemma per class of the invariant at `s`. A fresh Look of `i` makes `i` idle with a singleton path,
so it is handled by the class-1 piece.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_inv_step_core` | PROVED (from subtasks 2453–2460) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- One event inside the Half-disk prefix keeps the invariant. -/
theorem centralHalf_inv_step_core {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start s : ℕ)
    (hD : ∀ u, s ≤ u → u ≤ s + 1 → ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hinv : CentralHalfInvCore r path start s) (hhalf : IsHalfDisk (cfgAt r (s + 1))) :
    CentralHalfInvCore r path start (s + 1) := by
  have hE := centralHalf_step_engine r s
  obtain ⟨hle, -, -, -, hc, hrad, -, -, a, b, hab⟩ := id hinv
  have hfr := centralHalf_step_frame hn r path laws start s hD hinv hhalf a b hab hE
  have hray := centralHalf_step_rays hn r path laws start s hD hinv hhalf a b hab hE hfr
  have hcls : ∀ i, _ := fun i => by
    by_cases hf : r.ev s = .look i ∧ (r.state s).phase i = .idle
    · exact centralHalf_step_class1 hn r path laws start s hD hinv hhalf a b hab hE hfr i
        (laws.idle s i hf.2)
    · rcases hab.2.2.2.2 i with h | h | h | h | h
      · exact centralHalf_step_class1 hn r path laws start s hD hinv hhalf a b hab hE hfr i h
      · exact centralHalf_step_class2 hn r path laws start s hD hinv hhalf a b hab hE hfr i hf h
      · exact centralHalf_step_class3 hn r path laws start s hD hinv hhalf a b hab hE hfr i hf h
      · exact centralHalf_step_class4 hn r path laws start s hD hinv hhalf a b hab hE hfr i hf h
      · exact centralHalf_step_class5 hn r path laws start s hD hinv hhalf a b hab hE hfr i hf h
  obtain ⟨hc', hr', -, -, hsa, hsb, hant, hnc, hrp, hsed⟩ := hfr
  unfold CentralHalfInvCore
  intro S x o
  exact ⟨by omega, hhalf, hnc, hrp, hc'.trans hc, hr'.trans hrad, hsed,
    fun i q hq => (hcls i).2 q hq, a, b, hant, hsa, hsb, hray, fun i => (hcls i).1⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
