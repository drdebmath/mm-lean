module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSecEnumeration
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleOneClassWord
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleBiangularPolygon

@[expose] public section

/-!
# Uniform circle formation in ASYNC: walkers on SEC/3 give a Valid and Ready set (Lemma 5.3.7); one analogy class on SEC

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.7 p. 63 and the first paragraph of the proof of Lemma 5.3.8 p. 63 (Equiangular or Biangular sets on SEC are Regular or Pre-regular, §3.1 p. 7). Subtask of #1200 (#963).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.7 | `walkers_set_ready` | PROVED (from subtasks #1273 `movable_class_radial_geometry`, #1274 `walkers_radial_mu`; hypothesis `RulesOk`) |
| proof of Lemma 5.3.8, first paragraph | `single_class_regular_or_preRegular` | PROVED (from subtasks #1275 `sec_clockwise_enumeration`, #1276 `one_class_gap_pattern`, #1277 `alternating_sec_pairs_preRegular`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.7: moving the walkers of a Valid and Waiting set on `SEC` (with more than one analogy
class) radially to `SEC/3` gives a Valid, Waiting and Ready set whose walkers are the moved points. -/
theorem walkers_set_ready {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {S : Finset P} (hc : S.card = n) (hV : IsValid S) (hW : IsWaiting S)
    (hS : ∀ x ∈ S, OnSEC S x) (hk : 1 < numClasses S) :
    ((S \ W S) ∪ (W S).image (antiFoot S)).card = n ∧
      IsValid ((S \ W S) ∪ (W S).image (antiFoot S)) ∧
      IsWaiting ((S \ W S) ∪ (W S).image (antiFoot S)) ∧
      IsReady ((S \ W S) ∪ (W S).image (antiFoot S)) ∧
      W ((S \ W S) ∪ (W S).image (antiFoot S)) = (W S).image (antiFoot S) := by
  have hM := hR.walker_movable S hc hV hW hS hk
  obtain ⟨himg, hinj, hray, hcen, hnCR, hnHD, hon, hfoot, hint, hintEq, hext, hrel⟩ :=
    movable_class_radial_geometry hV hS hM
  set g : P → P := fun x => if x ∈ W S then antiFoot S x else x with hg
  set C := W S with hCdef
  set T := (S \ C) ∪ C.image (antiFoot S) with hTdef
  have hcard : T.card = n := by rw [← himg, Finset.card_image_of_injOn hinj, hc]
  have hCS : C ⊆ S := by
    obtain ⟨x, -, hCx⟩ := hM.1
    rw [hCx]; exact Finset.filter_subset _ _
  have hCclass : ∀ c ∈ C, ∀ c' ∈ C, mu S c = mu S c' := by
    obtain ⟨x, -, hCx⟩ := hM.1
    intro c hc' c' hc''
    rw [hCx] at hc' hc''
    unfold analogyClass at hc' hc''
    rw [(Finset.mem_filter.1 hc').2, (Finset.mem_filter.1 hc'').2]
  have hmuT : ∀ x ∈ S, mu T (g x) = mu S x :=
    walkers_radial_mu hcen hV.2.1 hnCR (by have := hV.1; omega) himg hinj hray
  have hgC : ∀ c ∈ C, mu T (antiFoot S c) = mu S c := by
    intro c hc'
    have h := hmuT c (hCS hc')
    simp only [hg, hc', ite_true] at h
    exact h
  have hWait : IsWaiting T := by
    refine ⟨fun x hx hlt => ?_, fun x hx y hy => ?_⟩
    · unfold InInt3 at hlt
      have hd := dist_nonneg (x := x) (y := center T)
      rcases hon x hx with h | h
      · unfold OnSEC at h; linarith
      · unfold OnSEC3 at h; linarith
    · rw [hintEq] at hx hy
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨c', hc'', rfl⟩ := Finset.mem_image.1 hy
      rw [hgC c hc', hgC c' hc'']
      exact hCclass c hc' c' hc''
  have hValid : IsValid T := ⟨by rw [hcard, ← hc]; exact hV.1, hnCR, hnHD, Or.inr hWait⟩
  have hReady : IsReady T := by
    refine ⟨fun x hx => (hon x hx).imp id (fun h => ?_), C, hrel, ?_⟩
    · unfold OnSEC3 at h; unfold InSED3; exact h.le
    · rw [hext, Finset.sdiff_union_of_subset hCS]; exact hM.1
  have hfs : footSet T = S := by
    ext y; unfold footSet; rw [Finset.mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← himg] at hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      rw [hfoot s hs]; exact hs
    · intro hy
      exact ⟨g y, himg ▸ Finset.mem_image_of_mem _ hy, hfoot y hy⟩
  have hWT : W T = C.image (antiFoot S) := by
    rw [hR.walker_foot T hcard hValid hWait, hfs, ← hCdef, ← hintEq]
    ext y; rw [Finset.mem_filter]; constructor
    · rintro ⟨hy, hfy⟩
      rw [← himg] at hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
      rw [hfoot s hs] at hfy
      exact (hint s hs).2 hfy
    · intro hy
      have hyT : y ∈ T := Finset.mem_union_right _ (hintEq ▸ hy)
      refine ⟨hyT, ?_⟩
      rw [← himg] at hyT
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hyT
      rw [hfoot s hs]; exact (hint s hs).1 hy
  exact ⟨hcard, hValid, hWait, hReady, hWT⟩

/-- A set of at least five points on its `SEC` with a single analogy class is Equiangular or
Biangular, hence Regular or Pre-regular (proof of Lemma 5.3.8, first paragraph). -/
theorem single_class_regular_or_preRegular {S : Finset P} (h5 : 5 ≤ S.card)
    (hS : ∀ x ∈ S, OnSEC S x) (hk : numClasses S = 1) : IsRegular S ∨ IsPreRegular S := by
  obtain ⟨hR, p, a, hSk, hnext, hcyc, hpv, hgap⟩ := sec_clockwise_enumeration h5 hS
  have hseq : ∀ i m, cwSeq S (p i) m = p (i + m) := by
    intro i m
    induction m with
    | zero => rfl
    | succ m ih =>
      show (cwNext S)^[m + 1] (p i) = p (i + (m + 1))
      rw [Function.iterate_succ_apply']
      show cwNext S (cwSeq S (p i) m) = _
      rw [ih, ← hnext]; rfl
  have hmu : ∀ i, mu S (p i) =
      min (List.ofFn fun j : Fin S.card => a (i + j) - a (i + j + 1))
        (List.ofFn fun j : Fin S.card => a (i + j) - a (i + j + 1)).reverse := by
    intro i
    have h : alphaSeq S (p i) = List.ofFn fun j : Fin S.card => a (i + j) - a (i + j + 1) := by
      unfold alphaSeq
      congr 1; funext j
      rw [hseq, hseq, ← add_assoc, (hgap (i + j)).2]
    simp only [mu, betaSeq, h]
  have hmem : ∀ i, p i ∈ S := by
    intro i
    have h := hSk i
    rw [h]
    exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  unfold numClasses at hk
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 hk
  have hall : ∀ i, mu S (p i) = l := fun i => by
    have h : mu S (p i) ∈ S.image (mu S) := Finset.mem_image_of_mem _ (hmem i)
    rw [hl] at h; exact Finset.mem_singleton.1 h
  have hclass : ∀ i,
      min (List.ofFn fun j : Fin S.card => a (i + j) - a (i + j + 1))
        (List.ofFn fun j : Fin S.card => a (i + j) - a (i + j + 1)).reverse =
      min (List.ofFn fun j : Fin S.card => a j - a (j + 1))
        (List.ofFn fun j : Fin S.card => a j - a (j + 1)).reverse := by
    intro i
    have h0 := hmu 0
    simp only [zero_add] at h0
    rw [← hmu i, ← h0, hall, hall]
  rcases one_class_gap_pattern (n := S.card) h5 hcyc (fun i => (hgap i).1) hclass with
    hreg | ⟨k, δ, he, hδ, hsm, h1, h2⟩
  · left
    refine ⟨center S, radius S, a 0 - 2 * Real.pi * ((S.card : ℝ) - 1) / S.card, hR, ?_⟩
    have hv : ∀ j, j < S.card →
        polyVertex (center S) (radius S) (a 0 - 2 * Real.pi * ((S.card : ℝ) - 1) / S.card)
          S.card j = p (S.card - 1 - j) := by
      intro j hj
      rw [hpv, hreg (S.card - 1 - j)]
      have hc : ((S.card - 1 - j : ℕ) : ℝ) = (S.card : ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have harg : a 0 - 2 * Real.pi * ((S.card : ℝ) - 1) / S.card + 2 * Real.pi * (j : ℝ) / S.card
          = a 0 - 2 * Real.pi * ((S.card - 1 - j : ℕ) : ℝ) / S.card
            + 2 * Real.pi * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
        rw [hc]; push_cast; ring
      unfold polyVertex
      rw [harg]
    ext x; constructor
    · intro hx
      rw [hSk 0] at hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hi
      refine Finset.mem_image.2 ⟨S.card - 1 - i, Finset.mem_range.2 (by omega), ?_⟩
      rw [hv _ (by omega)]; congr 1; omega
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hj
      rw [hv j hj]; exact hmem _
  · right
    refine alternating_sec_pairs_preRegular (p := fun i => p (k + i)) (o := center S)
      (r := radius S) (φ := a k) (δ := δ) h5 he hR hδ hsm (hSk k) ?_ ?_
    · intro j; show p (k + 2 * j) = _; rw [hpv, h1]
    · intro j; show p (k + (2 * j + 1)) = _; rw [hpv, h2]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
