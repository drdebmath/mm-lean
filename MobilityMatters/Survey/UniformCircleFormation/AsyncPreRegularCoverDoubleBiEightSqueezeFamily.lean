module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightSqueezeEndpoints
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiJob

@[expose] public section

/-!
# Sliding a companion completion along its still edges (Lemma 5.2.21, n = 8)

Flocchini2017Uniform (arXiv), Lemma 5.2.21 pp. 48–49; Lemmas 5.2.3, 5.2.7, Obs. 5.2.13; §4.2.1
pp. 33–34. Subtask of #1829 (#1109): the static geometry behind `d8_squeeze`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.21 (the one-parameter family A, B, E, F of companion completions) | `d8q_family` | PROVED (interpolation of the endpoint certificate `d8q_endpoints`, #2299) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Affine interpolation along a common edge: if `x₀` lies on edge `j` of the octagon centred at `o₀` and `x₁` on edge `j` of the octagon centred at `o₁` (same radius and phase), then for `t ∈ [0,1]` the point `(1 - t) • x₀ + t • x₁` lies on edge `j` of the octagon centred at `(1 - t) • o₀ + t • o₁`. -/
private theorem d8q_edge_lerp {o₀ o₁ x₀ x₁ : P} {ρ φ t : ℝ} {n j : ℕ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₀ : x₀ ∈ segment ℝ (polyVertex o₀ ρ φ n j) (polyVertex o₀ ρ φ n (j + 1)))
    (h₁ : x₁ ∈ segment ℝ (polyVertex o₁ ρ φ n j) (polyVertex o₁ ρ φ n (j + 1))) :
    (1 - t) • x₀ + t • x₁ ∈ segment ℝ
      (polyVertex ((1 - t) • o₀ + t • o₁) ρ φ n j)
      (polyVertex ((1 - t) • o₀ + t • o₁) ρ φ n (j + 1)) := by
  rw [segment_eq_image] at h₀ h₁ ⊢
  obtain ⟨s, ⟨hs₀, hs₁⟩, rfl⟩ := h₀
  obtain ⟨u, ⟨hu₀, hu₁⟩, rfl⟩ := h₁
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  refine ⟨(1 - t) * s + t * u, ⟨by positivity, ?_⟩, ?_⟩
  · have hs := mul_le_mul_of_nonneg_left hs₁ ht'
    have hu := mul_le_mul_of_nonneg_left hu₁ ht₀
    linarith
  · simp only [polyVertex]
    module

/-- Residual distances along a ray. If `a`, `x₀`, `x₁` all lie on the ray from `e` in direction `v` (offsets `k > 0`, `k₀ ≥ 0`, `k₁ ≥ 0`), then the interpolant `x = (1 - t) • x₀ + t • x₁` has `dist x e` equal to the same convex combination of `dist x₀ e` and `dist x₁ e`, and if `dist x e ≤ dist a e` then `x` lies on the segment from `a` to `e`. -/
private theorem d8q_residual_lerp {e a x₀ x₁ v : P} {k k₀ k₁ t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hk : 0 < k)
    (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (ha : a - e = k • v) (h₀ : x₀ - e = k₀ • v) (h₁ : x₁ - e = k₁ • v) :
    let x := (1 - t) • x₀ + t • x₁
    dist x e = (1 - t) * dist x₀ e + t * dist x₁ e ∧
      (dist x e ≤ dist a e → x ∈ segment ℝ a e) := by
  dsimp only
  set x := (1 - t) • x₀ + t • x₁ with hx
  set s := (1 - t) * k₀ + t * k₁ with hs
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hs₀ : 0 ≤ s := by rw [hs]; positivity
  have hxe : x - e = s • v := by
    have h : x - e = (1 - t) • (x₀ - e) + t • (x₁ - e) := by rw [hx]; module
    rw [h, h₀, h₁, hs]
    module
  have hd {y : P} {q : ℝ} (hq : 0 ≤ q) (hy : y - e = q • v) :
      dist y e = q * ‖v‖ := by
    rw [dist_eq_norm, hy, norm_smul, Real.norm_of_nonneg hq]
  refine ⟨?_, ?_⟩
  · rw [hd hs₀ hxe, hd hk₀ h₀, hd hk₁ h₁, hs]
    ring
  · intro h
    by_cases hv : v = 0
    · have hxa : x = a := by
        apply sub_left_injective (b := e)
        change x - e = a - e
        rw [hxe, ha, hv, smul_zero, smul_zero]
      rw [hxa]
      exact left_mem_segment ℝ _ _
    · have hsk : s ≤ k := by
        rw [hd hs₀ hxe, hd hk.le ha] at h
        exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp h
      have hθ₀ : 0 ≤ s / k := div_nonneg hs₀ hk.le
      have hθ₁ : s / k ≤ 1 := (div_le_one hk).mpr hsk
      rw [segment_symm, segment_eq_image]
      refine ⟨s / k, ⟨hθ₀, hθ₁⟩, ?_⟩
      have hh : (s / k) • (a - e) = x - e := by
        rw [ha, hxe, smul_smul, div_mul_cancel₀ _ hk.ne']
      calc
        (1 - s / k) • e + (s / k) • a = e + (s / k) • (a - e) := by module
        _ = x := by rw [hh]; abel

/-- A point on octagon edge `k` is never in the open segment of an edge `e` of opposite parity (`k % 2 ≠ e % 2`), for a regular octagon of positive radius: edges of different parity meet at most in endpoints. -/
private theorem d8q_edge_not_open (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {k e : ℕ}
    (hpar : k % 2 ≠ e % 2) {x : P} (hx : x ∈ supEdge o ρ φ 8 k) :
    x ∉ openSegment ℝ (polyVertex o ρ φ 8 e) (polyVertex o ρ φ 8 (e + 1)) := by
  intro hxe
  have h8 : 0 < 8 := by norm_num
  have hv : ∀ i j : ℕ, i % 8 = j % 8 → polyVertex o ρ φ 8 i = polyVertex o ρ φ 8 j := by
    intro i j h
    rw [polyVertex_mod o ρ φ h8 i, h, ← polyVertex_mod o ρ φ h8 j]
  have hxk : x ∈ segment ℝ (polyVertex o ρ φ 8 (k % 8)) (polyVertex o ρ φ 8 (k % 8 + 1)) := by
    rwa [hv (k % 8) k (by omega), hv (k % 8 + 1) (k + 1) (by omega)]
  have hxe' : x ∈ openSegment ℝ (polyVertex o ρ φ 8 (e % 8))
      (polyVertex o ρ φ 8 (e % 8 + 1)) := by
    rwa [hv (e % 8) e (by omega), hv (e % 8 + 1) (e + 1) (by omega)]
  have hne := polyVertex_succ_ne o φ (by norm_num : 3 ≤ 8) hρ (e % 8)
  have hL : x ≠ polyVertex o ρ φ 8 (e % 8) := by
    rintro rfl; exact hne (left_mem_openSegment_iff.1 hxe')
  have hR : x ≠ polyVertex o ρ φ 8 (e % 8 + 1) := by
    rintro rfl; exact hne (right_mem_openSegment_iff.1 hxe')
  rcases polyEdge_inter o φ (by norm_num) hρ (Nat.mod_lt k h8) (Nat.mod_lt e h8) hxk
      (openSegment_subset_segment _ _ _ hxe') with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h1', h2⟩
  · omega
  · exact hL h2
  · exact hR (h2.trans (hv _ _ (by omega)))
  · exact hR (h2.trans (hv _ _ (by omega)))
  · exact hL h2

/-- Eight distinct points `f i`, assigned to four edges of one parity class of a regular octagon (`edge`, two points per edge via `hcard`) and lying on those edges (`hmem`), form a pre-regular configuration: each of the four chosen edges carries exactly two points and the opposite-parity open edges carry none. -/
private theorem d8q_support_of_edges {f : Fin 8 → P} (hf : Function.Injective f)
    {o : P} {ρ φ : ℝ} (hρ : 0 < ρ) (p : ℕ) (edge : Fin 8 → Fin 4)
    (hcard : ∀ j, (Finset.univ.filter fun i => edge i = j).card = 2)
    (hmem : ∀ i, f i ∈ supEdge o ρ φ 8 (2 * (edge i).val + p)) :
    IsPreRegular (Finset.univ.image f) := by
  classical
  have hc : (Finset.univ.image f).card = 8 := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  refine ⟨by omega, o, ρ, φ, p, hρ, by rw [hc]; decide, fun j => ⟨?_, ?_⟩⟩
  · unfold EdgePair
    rw [hc]
    let r : Fin 4 := ⟨j % 4, Nat.mod_lt _ (by decide)⟩
    have heq : (Finset.univ.image f).filter (fun x => x ∈ segment ℝ
          (polyVertex o ρ φ 8 (2 * j + p)) (polyVertex o ρ φ 8 (2 * j + p + 1))) =
        (Finset.univ.filter fun i => edge i = r).image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        refine ⟨i, Fin.ext ?_, rfl⟩
        change (edge i).val = j % 4
        have he := supUnique_idx o φ (by decide : 3 ≤ 8) (by decide : 2 ∣ 8) hρ
          (by omega : (2 * j + p) % 2 = (2 * (edge i).val + p) % 2) (hmem i) hi
        have hlt := (edge i).isLt
        omega
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        change f i ∈ supEdge o ρ φ 8 (2 * j + p)
        rw [supUnique_edge_mod o ρ φ (by decide : 0 < 8)
          (show (2 * j + p) % 8 = (2 * (edge i).val + p) % 8 by
            have he := congrArg Fin.val hi
            change (edge i).val = j % 4 at he
            omega)]
        exact hmem i
    rw [heq, Finset.card_image_of_injective _ hf, hcard]
  · unfold EdgeEmpty
    rw [hc]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact d8q_edge_not_open o hρ φ (by omega) (hmem i)

/-- Interpolation from the endpoint certificate `D8QEndpoints a b E movers`: with `b` fixing non-movers and moving the others along their segments towards `E`, there are a side labelling and a path `F` with `F 0 = b`, equal residuals on the same side, linearly interpolated residuals on opposite sides, and for every `t ∈ [0,1]` a pre-regular injective configuration that fixes non-movers at `a` and keeps movers on the segment `[a i, E i]` whenever they have not passed `a i`. -/
private theorem d8q_interpolate {a b E : Fin 8 → P} {movers : Finset (Fin 8)}
    (hdata : D8QEndpoints a b E movers) (hfix : ∀ i ∉ movers, b i = a i)
    (hseg : ∀ i ∈ movers, b i ∈ segment ℝ (a i) (E i)) :
    ∃ (side : Fin 8 → Bool) (F : ℝ → Fin 8 → P),
      (∀ i, F 0 i = b i) ∧
      (∀ i ∈ movers, ∀ j ∈ movers, side i = side j → dist (b i) (E i) = dist (b j) (E j)) ∧
      (∀ i ∈ movers, ∀ j ∈ movers, side i ≠ side j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        dist (F t i) (E i) = (1 - t) * dist (b i) (E i) + t * dist (b j) (E j)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        IsPreRegular (Finset.univ.image (F t)) ∧ Function.Injective (F t) ∧
        (∀ i ∉ movers, F t i = a i) ∧
        ∀ i ∈ movers, dist (F t i) (E i) ≤ dist (a i) (E i) → F t i ∈ segment ℝ (a i) (E i) := by
  obtain ⟨side, b₁, o₀, o₁, ρ, φ, p, edge, hρ, hcard, hmem, hfix₁, hend, hsame, hswap,
    hray, hsep⟩ := hdata
  let F := fun (t : ℝ) (i : Fin 8) => (1 - t) • b i + t • b₁ i
  have hres (i : Fin 8) (hi : i ∈ movers) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
      dist (F t i) (E i) = (1 - t) * dist (b i) (E i) + t * dist (b₁ i) (E i) ∧
      (dist (F t i) (E i) ≤ dist (a i) (E i) → F t i ∈ segment ℝ (a i) (E i)) := by
    have h := hseg i hi
    rw [segment_symm, segment_eq_image] at h
    obtain ⟨s, hs, he⟩ := h
    obtain ⟨u, hu, hu'⟩ := hend i hi
    have hs' : b i - E i = s • (a i - E i) := by rw [← he]; module
    exact d8q_residual_lerp ht₀ ht₁ (by norm_num : (0 : ℝ) < 1)
      hs.1 hu (one_smul ℝ _).symm hs' hu'
  refine ⟨side, F, by intro i; simp [F], hsame, ?_, ?_⟩
  · intro i hi j hj hij t ht₀ ht₁
    rw [(hres i hi t ht₀ ht₁).1, hswap i hi j hj hij]
  · intro t ht₀ ht₁
    let c := center (Finset.univ.image a)
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
    have hF (i : Fin 8) : ∃ s : ℝ, 0 < s ∧ F t i - c = s • (a i - c) := by
      obtain ⟨s, u, hs, hu, h₀, h₁⟩ := hray i
      refine ⟨(1 - t) * s + t * u, ?_, ?_⟩
      · rcases ht₀.eq_or_lt with ht | ht
        · rw [← ht]; simpa using hs
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ht' hs.le) (mul_pos ht hu)
      · have h : F t i - c = (1 - t) • (b i - c) + t • (b₁ i - c) := by
          unfold F
          module
        rw [h, h₀, h₁]
        module
    have hinj : Function.Injective (F t) := by
      intro i j h
      obtain ⟨s, hs, he⟩ := hF i
      obtain ⟨u, hu, he'⟩ := hF j
      exact hsep i j s u hs hu (by rw [← he, ← he', h])
    refine ⟨d8q_support_of_edges hinj (o := (1 - t) • o₀ + t • o₁) (φ := φ) hρ p edge hcard ?_, hinj, ?_,
      fun i hi => (hres i hi t ht₀ ht₁).2⟩
    · intro i
      exact d8q_edge_lerp ht₀ ht₁ (hmem i).1 (hmem i).2
    · intro i hi
      simp only [F, hfix i hi, hfix₁ i hi, ← add_smul, sub_add_cancel, one_smul]


/-- Lemma 5.2.21 (n = 8): for an injective configuration `a` of class 2 whose cautious job is `(dir, movers)`, and a pre-regular injective `b` that fixes non-movers, moves movers along `[a i, E i]` (`E i` the `d8_end` target) and is not a companion-completion obstruction (`¬ d8_nc`), there is a family `F t`, `t ∈ [0,1]`, of pre-regular injective completions starting at `b`, fixing non-movers, with residuals to `E` interpolating linearly between opposite sides and staying on `[a i, E i]`. Obtained from `d8q_endpoints` by `d8q_interpolate`. -/
theorem d8q_family {a b : Fin 8 → P} (ha : Function.Injective a)
    {movers : Finset (Fin 8)} {dir : Bool} {E : Fin 8 → P}
    (hjob : cautiousJob stdWalker stdFinish (Finset.univ.image a) = some (dir, movers.image a))
    (h2 : ucfClass (Finset.univ.image a) = 2)
    (hE : ∀ i ∈ movers, E i = d8_end (Finset.univ.image a) dir (a i))
    (hpre : IsPreRegular (Finset.univ.image b)) (hb : Function.Injective b)
    (hfix : ∀ i ∉ movers, b i = a i)
    (hseg : ∀ i ∈ movers, b i ∈ segment ℝ (a i) (E i))
    (hnc : ¬ d8_nc (Finset.univ.image a) (movers.image a) (Finset.univ.image b))
    (hoff : ∀ i ∈ movers, a i ≠ E i) :
    ∃ (side : Fin 8 → Bool) (F : ℝ → Fin 8 → P),
      (∀ i, F 0 i = b i) ∧
      (∀ i ∈ movers, ∀ j ∈ movers, side i = side j → dist (b i) (E i) = dist (b j) (E j)) ∧
      (∀ i ∈ movers, ∀ j ∈ movers, side i ≠ side j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        dist (F t i) (E i) = (1 - t) * dist (b i) (E i) + t * dist (b j) (E j)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        IsPreRegular (Finset.univ.image (F t)) ∧ Function.Injective (F t) ∧
        (∀ i ∉ movers, F t i = a i) ∧
        ∀ i ∈ movers, dist (F t i) (E i) ≤ dist (a i) (E i) → F t i ∈ segment ℝ (a i) (E i) := by
  exact d8q_interpolate (d8q_endpoints ha hjob h2 hE hpre hb hfix hseg hnc hoff) hfix hseg

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
