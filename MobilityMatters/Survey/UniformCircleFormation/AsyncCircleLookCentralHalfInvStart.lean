module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, start

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #1080: `centralHalf_inv_start_core` is `centralHalf_inv_start` stated for `CentralHalfInvCore`
(a definitional copy of `CentralHalfInv`, see AsyncCircleLookCentralHalfInvDefs.lean).

At the start every path is a singleton except possibly the radial path of `c`, which lies on the
ray of `x c` inside `SED/3` and away from the centre; so every path is class 1 or class 2, the ray
clause holds by its left disjunct, and the SEC antipodes keep singleton paths (an `Int3` robot is not
on `SEC`). No robot sits at the centre because the configuration is not Central.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6, start | `centralHalf_inv_start_core` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

-- `hn` and `hD` are not needed at the start; they stay for the uniform signature of #1080.
set_option linter.unusedVariables false in
/-- The invariant holds at the Half-disk start. -/
theorem centralHalf_inv_start_core {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start : ℕ)
    (hD : ∀ i j, i ≠ j → Disjoint (path start i) (path start j))
    (hstart : CentralHalfStart r path start) :
    CentralHalfInvCore r path start start := by
  dsimp only [CentralHalfStart] at hstart
  obtain ⟨hH, hC, hr, ⟨a, b, hab⟩, c, hsing, hc⟩ := hstart
  dsimp only [CentralHalfInvCore]
  set S := cfgAt r start with hS
  set x := r.posAt start with hx
  have hne : ∀ j, x j ≠ center S := by
    intro j h
    apply hC
    show center S ∈ S
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hp : ∀ i, path start i = {x i} ∨
      (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧
        ∀ q ∈ path start i, q ≠ center S ∧ InSED3 S q ∧
          SameRay ℝ (x i - center S) (q - center S)) := by
    intro i
    by_cases hi : i = c
    · subst hi
      rcases hc with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h2, h3, h1⟩
    · exact Or.inl (hsing i hi)
  have hray : ∀ i, ∀ q ∈ path start i, SameRay ℝ (x i - center S) (q - center S) := by
    intro i q hq
    rcases hp i with h | ⟨-, -, h⟩
    · rw [h, Set.mem_singleton_iff] at hq
      subst hq
      exact SameRay.refl _
    · exact (h q hq).2.2
  have hsec : ∀ i, OnSEC S (x i) → path start i = {x i} := by
    intro i hon
    rcases hp i with h | ⟨-, h3, -⟩
    · exact h
    · exfalso
      unfold OnSEC at hon
      unfold InInt3 at h3
      linarith
  refine ⟨le_rfl, hH, hC, hr, rfl, rfl, ?_, ?_, a, b, hab, hsec a hab.1, hsec b hab.2.1, ?_, ?_⟩
  · refine ⟨c, ?_⟩
    rcases hc with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact (h _ (laws.pos_mem start c)).2.1
  · intro i q hq
    rcases hp i with h | ⟨-, -, h⟩
    · rw [h, Set.mem_singleton_iff] at hq
      subst hq
      exact hne i
    · exact (h q hq).1
  · intro i j _ q hq q' hq' _
    exact ⟨Or.inl (hray i q hq), Or.inl (hray j q' hq')⟩
  · intro i
    rcases hp i with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2, fun q hq => (h3 q hq).2.1⟩)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
