module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Lemma 5.3.12, Bi-aperiodic locked case: the perpendicular antipodal pair is an analogy class

Source: [Flocchini2017Uniform] (arXiv version), finish-set definition p. 30 (Bi-aperiodic
branch), Proposition 4.1.20 and Lemma 5.3.12 pp. 68-69. Subtask of #1050.

| Source | Lean name | Status |
| --- | --- | --- |
| finish set p. 30, Figure 6(b) (R' is an analogy class of E(M) ∪ R', or the set is the regular hexagon) | `mllbe_class` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The displacement of `antipode S x` from `center S` is the negation of the displacement of `x` from `center S`: `antipode S x` is the reflection of `x` through `center S`. -/
private theorem mllbe_anti_sub (S : Finset P) (x : P) :
    antipode S x - center S = -(x - center S) := by
  unfold antipode
  abel

/-- Taking the antipode twice returns `x`: reflecting `x` through `center S` and then reflecting the result through `center S` restores `x`. -/
private theorem mllbe_anti_invol (S : Finset P) (x : P) :
    antipode S (antipode S x) = x := by
  unfold antipode
  abel

/-- The dot product `dot` is symmetric in its two arguments `u` and `w`. -/
private theorem mllbe_dot_comm (u w : P) : dot u w = dot w u := by
  simp only [dot]
  ring

/-- Negating the first argument `u` of `dot` negates the result `dot u w`. -/
private theorem mllbe_dot_neg (u w : P) : dot (-u) w = -dot u w := by
  simp only [dot, PiLp.neg_apply]
  ring

/-- Negating the first argument `u` of the signed two-dimensional cross product `cross` negates the result `cross u w`. -/
private theorem mllbe_cross_neg (u w : P) : cross (-u) w = -cross u w := by
  simp only [cross, PiLp.neg_apply]
  ring

/-- For `a` with `0 ≤ a` and `a < 2 * Real.pi`, `Real.sin a` is nonnegative exactly when `a ≤ Real.pi`. -/
private theorem mllbe_sin_nonneg {a : ℝ} (h₀ : 0 ≤ a) (h₂ : a < 2 * Real.pi) :
    0 ≤ Real.sin a ↔ a ≤ Real.pi := by
  constructor
  · intro hs
    by_contra! h
    have hh := Real.sin_pos_of_pos_of_lt_pi (x := a - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hh
    linarith
  · exact Real.sin_nonneg_of_nonneg_of_le_pi h₀

/-- For `a` with `0 ≤ a` and `a < 2 * Real.pi`, `Real.sin a` is positive exactly when `0 < a` and `a < Real.pi`. -/
private theorem mllbe_sin_pos {a : ℝ} (h₀ : 0 ≤ a) (h₂ : a < 2 * Real.pi) :
    0 < Real.sin a ↔ 0 < a ∧ a < Real.pi := by
  constructor
  · intro hs
    have hπ := (mllbe_sin_nonneg h₀ h₂).1 hs.le
    refine ⟨lt_of_le_of_ne h₀ ?_, lt_of_le_of_ne hπ ?_⟩
    · intro h
      rw [← h, Real.sin_zero] at hs
      exact (lt_irrefl 0) hs
    · intro h
      rw [h, Real.sin_pi] at hs
      exact (lt_irrefl 0) hs
  · rintro ⟨h, hπ⟩
    exact Real.sin_pos_of_pos_of_lt_pi h hπ

/-- An angle in `[0, 2 * Real.pi)` is determined by its cosine and the sign of its sine: if `ha` and `hb` place `a` and `b` in that range, `hc` gives `Real.cos a = Real.cos b`, and `hs` says `0 ≤ Real.sin a` holds exactly when `0 ≤ Real.sin b` holds, then `a = b`. -/
private theorem mllbe_angle_inj {a b : ℝ}
    (ha : 0 ≤ a ∧ a < 2 * Real.pi) (hb : 0 ≤ b ∧ b < 2 * Real.pi)
    (hc : Real.cos a = Real.cos b) (hs : (0 ≤ Real.sin a ↔ 0 ≤ Real.sin b)) :
    a = b := by
  have hhalf : a ≤ Real.pi ↔ b ≤ Real.pi :=
    (mllbe_sin_nonneg ha.1 ha.2).symm.trans (hs.trans (mllbe_sin_nonneg hb.1 hb.2))
  by_cases h : a ≤ Real.pi
  · exact Real.injOn_cos ⟨ha.1, h⟩ ⟨hb.1, hhalf.1 h⟩ hc
  · have h' : Real.pi < b := lt_of_not_ge (fun hb' => h (hhalf.2 hb'))
    have h'' : Real.pi < a := lt_of_not_ge h
    have hflip (x : ℝ) : Real.cos (2 * Real.pi - x) = Real.cos x := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero]
    have he : 2 * Real.pi - a = 2 * Real.pi - b :=
      Real.injOn_cos ⟨by linarith [ha.2], by linarith⟩
        ⟨by linarith [hb.2], by linarith⟩ (by rw [hflip, hflip, hc])
    linarith

/-- For a valid set `S` with `hS : IsValid S` whose members all satisfy `hsec : ∀ z ∈ S, OnSEC S z`, and `x y` in `S`, the cosine and sine of `cw (center S) x y` recover the dot and cross products of the displacements from `center S`, scaled by `radius S ^ 2`, with a minus sign on the cross product. -/
private theorem mllbe_projections {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    Real.cos (cw (center S) x y) * radius S ^ 2 = dot (x - center S) (y - center S) ∧
    Real.sin (cw (center S) x y) * radius S ^ 2 = -cross (x - center S) (y - center S) := by
  have hn (z : P) (hz : z ∈ S) : ‖z - center S‖ = radius S := by
    rw [← dist_eq_norm]
    exact hsec z hz
  have hc (z : P) (hz : z ∈ S) : z ≠ center S := by
    intro he
    have hh := hn z hz
    rw [he, sub_self, norm_zero] at hh
    linarith [ft_radius_pos hS]
  constructor
  · have h := mlg_cos_cw (hc x hx) (hc y hy)
    rwa [mlg_cplx_norm, mlg_cplx_norm, hn x hx, hn y hy, ← pow_two] at h
  · have h := ft_sin_cw (hc x hx) (hc y hy)
    rwa [mlg_cplx_norm, mlg_cplx_norm, hn x hx, hn y hy, ← pow_two] at h

/-- If `0 < n` and `s * n = -k`, then `s` is nonnegative exactly when `k ≤ 0`: the sign of `s` is the opposite of the sign of `k`, since `n` is positive. -/
private theorem mllbe_sine_sign {s k n : ℝ} (hn : 0 < n) (h : s * n = -k) :
    0 ≤ s ↔ k ≤ 0 := by
  constructor
  · intro hs
    linarith [mul_nonneg hs hn.le]
  · intro hk
    by_contra! hs
    linarith [mul_neg_of_neg_of_pos hs hn]

/-- For a valid set `S` with `hS : IsValid S` whose members all satisfy `hsec : ∀ z ∈ S, OnSEC S z`, the clockwise angle `cw (center S) p (antipode S p)` from `p` to its antipode is `Real.pi`, provided `p` and `antipode S p` are both in `S`. -/
private theorem mllbe_cw_anti {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) {p : P} (hp : p ∈ S) (hp' : antipode S p ∈ S) :
    cw (center S) p (antipode S p) = Real.pi := by
  have hn : ‖p - center S‖ = radius S := by
    rw [← dist_eq_norm]
    exact hsec p hp
  have h := mllbe_projections hS hsec hp hp'
  have hd : dot (p - center S) (antipode S p - center S) = -(radius S ^ 2) := by
    rw [mllbe_anti_sub, mllbe_dot_comm (p - center S), mllbe_dot_neg, ← mlg_norm_sq, hn]
  have hc : cross (p - center S) (antipode S p - center S) = 0 := by
    rw [mllbe_anti_sub]
    simp only [cross, PiLp.neg_apply]
    ring
  have hπ := Real.pi_pos
  have hR := pow_pos (ft_radius_pos hS) 2
  apply mllbe_angle_inj (ucf_cw_mem _ _ _) ⟨hπ.le, by linarith⟩
  · apply mul_right_cancel₀ hR.ne'
    rw [h.1, hd, Real.cos_pi, neg_one_mul]
  · rw [Real.sin_pi]
    exact (mllbe_sine_sign hR h.2).trans (by rw [hc])

/-- For a valid set `S` with `hS : IsValid S` whose members all satisfy `hsec : ∀ z ∈ S, OnSEC S z`, and `a b x y` in `S`, equality of the dot products of the displacements from `center S` together with `cross (a - center S) (b - center S) = k * cross (x - center S) (y - center S)` for a positive `k` gives `cw (center S) a b = cw (center S) x y`: the dot equality fixes the cosine and the positive factor preserves the sign of the cross product, hence of the sine. -/
private theorem mllbe_match_cw {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) {a b x y : P}
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hd : dot (a - center S) (b - center S) = dot (x - center S) (y - center S))
    {k : ℝ} (hk : 0 < k)
    (hc : cross (a - center S) (b - center S) = k * cross (x - center S) (y - center S)) :
    cw (center S) a b = cw (center S) x y := by
  have hab := mllbe_projections hS hsec ha hb
  have hxy := mllbe_projections hS hsec hx hy
  have hR := pow_pos (ft_radius_pos hS) 2
  apply mllbe_angle_inj (ucf_cw_mem _ _ _) (ucf_cw_mem _ _ _)
  · exact mul_right_cancel₀ hR.ne' (hab.1.trans (hd.trans hxy.1.symm))
  · rw [mllbe_sine_sign hR hab.2, mllbe_sine_sign hR hxy.2, hc]
    constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge h) (mul_pos hk hn)
    · exact mul_nonpos_of_nonneg_of_nonpos hk.le

private theorem mllbe_dot_dist (c x y : P) :
    2 * dot (x - c) (y - c) = dist x c ^ 2 + dist y c ^ 2 - dist x y ^ 2 := by
  simp only [dist_eq_norm, mlg_norm_sq, dot, PiLp.sub_apply]
  ring

private theorem mllbe_frame_cross (F : Frame) (hs : F.scale = 1) (c x y : P) :
    cross (F.toLocal x - F.toLocal c) (F.toLocal y - F.toLocal c) =
      F.R.det * cross (x - c) (y - c) := by
  have hlin (z : P) : F.toLocal z - F.toLocal c = linF F (z - c) := by
    simp only [toLocal_eq_linF, ← map_sub]
    congr 1
    abel
  have hcoord (u : P) (i : Fin 2) :
      (linF F u).ofLp i = F.R i 0 * u.ofLp 0 + F.R i 1 * u.ofLp 1 := by
    change (WithLp.toLp 2 (F.scale • F.R.mulVec u.ofLp)).ofLp i = _
    rw [hs, one_smul]
    change (F.R.mulVec u.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hlin x, hlin y, Matrix.det_fin_two]
  simp only [cross, hcoord]
  ring

private theorem mllbe_det_ne (F : Frame) : F.R.det ≠ 0 := by
  have h := congrArg Matrix.det F.orthogonal
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

private theorem mllbe_frame_cw {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) (hne : S.Nonempty) (F : Frame)
    (hF : S.image F.toLocal = S) :
    (0 < F.R.det → ∀ x ∈ S, ∀ y ∈ S,
      cw (center S) (F.toLocal x) (F.toLocal y) = cw (center S) x y) ∧
    (F.R.det < 0 → ∀ x ∈ S, ∀ y ∈ S,
      cw (center S) (F.toLocal x) (F.toLocal y) = cw (center S) y x) := by
  have hm (x : P) (hx : x ∈ S) : F.toLocal x ∈ S := by
    rw [← hF]
    exact Finset.mem_image_of_mem _ hx
  have hc : F.toLocal (center S) = center S := by
    simpa only [hF] using (center_frame F hne).symm
  have hdist (x : P) (hx : x ∈ S) : dist x (center S) = radius S := hsec x hx
  obtain ⟨z, hz⟩ := hne
  have hs : F.scale = 1 := by
    have h := frame_dist F z (center S)
    rw [hc, hdist _ (hm z hz), hdist z hz] at h
    exact mul_right_cancel₀ (ft_radius_pos hS).ne' (by simpa only [one_mul] using h.symm)
  have hd (x y : P) : dist (F.toLocal x) (F.toLocal y) = dist x y := by
    rw [frame_dist, hs, one_mul]
  have hdot (x y : P) :
      dot (F.toLocal x - center S) (F.toLocal y - center S) =
        dot (x - center S) (y - center S) := by
    have hx : dist (F.toLocal x) (center S) = dist x (center S) := by
      simpa only [hc] using hd x (center S)
    have hy : dist (F.toLocal y) (center S) = dist y (center S) := by
      simpa only [hc] using hd y (center S)
    have h := mllbe_dot_dist (center S) (F.toLocal x) (F.toLocal y)
    rw [hx, hy, hd] at h
    linarith [mllbe_dot_dist (center S) x y]
  have hcross (x y : P) :
      cross (F.toLocal x - center S) (F.toLocal y - center S) =
        F.R.det * cross (x - center S) (y - center S) := by
    simpa only [hc] using mllbe_frame_cross F hs (center S) x y
  constructor
  · intro hk x hx y hy
    exact mllbe_match_cw hS hsec (hm x hx) (hm y hy) hx hy (hdot x y) hk (hcross x y)
  · intro hk x hx y hy
    refine mllbe_match_cw hS hsec (hm x hx) (hm y hy) hy hx
      ((hdot x y).trans (mllbe_dot_comm _ _)) (neg_pos.mpr hk) ?_
    rw [hcross]
    simp only [cross]
    ring

private theorem mllbe_lower_phase {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) {p v : P} (hp : p ∈ S) (hv : v ≠ 0)
    (ho : dot (p - center S) v = 0) (hk : 0 < cross (p - center S) v)
    {x : P} (hx : x ∈ S) :
    dot v (x - center S) < 0 ↔
      0 < cw (center S) p x ∧ cw (center S) p x < Real.pi := by
  have hvv : 0 < dot v v := by
    rw [← mlg_norm_sq]
    exact pow_pos (norm_pos_iff.2 hv) 2
  have hrel :
      dot v v * cross (p - center S) (x - center S) =
        cross (p - center S) v * dot v (x - center S) +
          dot (p - center S) v * cross v (x - center S) := by
    simp only [dot, cross]
    ring
  rw [ho, zero_mul, add_zero] at hrel
  have hsign : dot v (x - center S) < 0 ↔ cross (p - center S) (x - center S) < 0 := by
    constructor
    · intro h
      by_contra! hc
      have ha := mul_nonneg hvv.le hc
      rw [hrel] at ha
      exact (not_lt_of_ge ha) (mul_neg_of_pos_of_neg hk h)
    · intro h
      by_contra! hd
      have ha := mul_neg_of_pos_of_neg hvv h
      rw [hrel] at ha
      exact (not_lt_of_ge (mul_nonneg hk.le hd)) ha
  have hsin := (mllbe_projections hS hsec hp hx).2
  have hR := pow_pos (ft_radius_pos hS) 2
  have hstrict : cross (p - center S) (x - center S) < 0 ↔
      0 < Real.sin (cw (center S) p x) := by
    constructor
    · intro h
      by_contra! hs
      linarith [mul_nonpos_of_nonpos_of_nonneg hs hR.le]
    · intro h
      linarith [mul_pos h hR]
  exact hsign.trans (hstrict.trans (mllbe_sin_pos (ucf_cw_mem _ _ _).1 (ucf_cw_mem _ _ _).2))

def mllbe_phase_step (T : Finset ℝ) (d : ℝ) : Prop :=
  ∀ {x y : ℝ}, (0 ≤ x ∧ x < 2 * Real.pi) → (0 ≤ y ∧ y < 2 * Real.pi) →
    (x + d = y ∨ x + d = y + 2 * Real.pi) → (x ∈ T ↔ y ∈ T)

private theorem mllbe_phase_action {S : Finset P} {p : P} (hp : p ∈ S)
    (g : P → P) (hg : S.image g = S)
    (hang : ∀ x ∈ S, ∀ y ∈ S, cw (center S) (g x) (g y) = cw (center S) x y)
    (hd₀ : 0 < cw (center S) p (g p)) :
    mllbe_phase_step (S.image (cw (center S) p)) (cw (center S) p (g p)) := by
  let c := center S
  let a := cw c p
  let d := a (g p)
  change mllbe_phase_step (S.image a) d
  change 0 < d at hd₀
  have hd₂ : d < 2 * Real.pi := (ucf_cw_mem c p (g p)).2
  have hrev : cw c (g p) p = 2 * Real.pi - d := by
    rw [ucf_cw_trans c p (g p) p, fc_cw_self]
    change toIcoMod Real.two_pi_pos 0 (0 - d) = _
    rw [zero_sub, ucf_tm_neg (by linarith) (by linarith)]
    ring
  have hshift (z : P) (hz : z ∈ S) :
      a z + d = a (g z) ∨ a z + d = a (g z) + 2 * Real.pi := by
    have he : a (g z) = toIcoMod Real.two_pi_pos 0 (a z - (2 * Real.pi - d)) := by
      change cw c p (g z) = _
      rw [ucf_cw_trans c (g p) p (g z), hang p hp z hz, hrev]
    have ha₀ : 0 ≤ a z := (ucf_cw_mem c p z).1
    have ha₂ : a z < 2 * Real.pi := (ucf_cw_mem c p z).2
    by_cases ht : a z + d < 2 * Real.pi
    · left
      rw [he, ucf_tm_neg (by linarith) (by linarith)]
      ring
    · right
      have ht' := le_of_not_gt ht
      rw [he, ucf_tm_nonneg (by linarith) (by linarith)]
      ring
  intro x y hx hy hxy
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    have hgz : g z ∈ S := by
      rw [← hg]
      exact Finset.mem_image_of_mem g hz
    have hr := ucf_cw_mem c p (g z)
    change 0 ≤ a (g z) ∧ a (g z) < 2 * Real.pi at hr
    have he : a (g z) = y := by
      rcases hshift z hz with h₁ | h₁ <;> rcases hxy with h₂ | h₂ <;>
        linarith [hr.1, hr.2, hy.1, hy.2]
    exact Finset.mem_image.2 ⟨g z, hgz, he⟩
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
    rw [← hg] at hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    have hr := ucf_cw_mem c p z
    change 0 ≤ a z ∧ a z < 2 * Real.pi at hr
    have he : a z = x := by
      rcases hshift z hz with h₁ | h₁ <;> rcases hxy with h₂ | h₂ <;>
        linarith [hr.1, hr.2, hx.1, hx.2]
    exact Finset.mem_image.2 ⟨z, hz, he⟩

private theorem mllbe_phase_grid {T : Finset ℝ}
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 2 * Real.pi) (hzero : 0 ∈ T) (hpi : Real.pi ∈ T)
    (hlow : (T.filter fun t => 0 < t ∧ t < Real.pi).card = 2)
    {d : ℝ} (hd₀ : 0 < d) (hdπ : d < Real.pi) (hd : mllbe_phase_step T d) :
    ∀ t : ℝ, t ∈ T ↔ ∃ i : Fin 6, t = (i.val : ℝ) * (Real.pi / 3) := by
  have hπ := Real.pi_pos
  have hadd {x y : ℝ} (hx : x ∈ T) (hy₀ : 0 ≤ y) (hy₂ : y < 2 * Real.pi)
      (he : x + d = y ∨ x + d = y + 2 * Real.pi) : y ∈ T :=
    (hd (hT _ hx) ⟨hy₀, hy₂⟩ he).1 hx
  have hsub {x y : ℝ} (hy : y ∈ T) (hx₀ : 0 ≤ x) (hx₂ : x < 2 * Real.pi)
      (he : x + d = y ∨ x + d = y + 2 * Real.pi) : x ∈ T :=
    (hd ⟨hx₀, hx₂⟩ (hT _ hy) he).2 hy
  have hpair {a b x : ℝ} (ha : a ∈ T) (ha₀ : 0 < a) (haπ : a < Real.pi)
      (hb : b ∈ T) (hb₀ : 0 < b) (hbπ : b < Real.pi) (hab : a ≠ b)
      (hx : x ∈ T) (hx₀ : 0 < x) (hxπ : x < Real.pi) : x = a ∨ x = b := by
    have hsubset : ({a, b} : Finset ℝ) ⊆ T.filter (fun t => 0 < t ∧ t < Real.pi) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.2 ⟨ha, ha₀, haπ⟩
      · exact Finset.mem_filter.2 ⟨hb, hb₀, hbπ⟩
    have he := Finset.eq_of_subset_of_card_le hsubset (by simp [hlow, hab])
    have hm : x ∈ ({a, b} : Finset ℝ) := he.symm ▸ Finset.mem_filter.2 ⟨hx, hx₀, hxπ⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hdm : d ∈ T := hadd hzero hd₀.le (by linarith) (Or.inl (zero_add _))
  have hpd : Real.pi - d ∈ T :=
    hsub hpi (by linarith) (by linarith) (Or.inl (by ring))
  have hd_cases : d = Real.pi / 3 ∨ d = 2 * (Real.pi / 3) := by
    rcases lt_trichotomy d (Real.pi / 2) with hh | hh | hh
    · have hm : 2 * d ∈ T :=
        hadd hdm (by linarith) (by linarith) (Or.inl (by ring))
      rcases hpair hdm hd₀ hdπ hpd (by linarith) (by linarith) (by linarith)
        hm (by linarith) (by linarith) with he | he
      · exfalso
        linarith
      · exact Or.inl (by linarith)
    · exfalso
      have hex : ∃ x ∈ T.filter (fun t => 0 < t ∧ t < Real.pi), x ≠ d := by
        by_contra! hn
        have hs : T.filter (fun t => 0 < t ∧ t < Real.pi) ⊆ ({d} : Finset ℝ) := by
          intro x hx
          exact Finset.mem_singleton.2 (hn x hx)
        have hc := Finset.card_le_card hs
        rw [hlow, Finset.card_singleton] at hc
        omega
      obtain ⟨x, hx, hxd⟩ := hex
      obtain ⟨hxm, hx₀, hxπ⟩ := Finset.mem_filter.1 hx
      by_cases hxlt : x < d
      · have hm : x + d ∈ T := hadd hxm (by linarith) (by linarith) (Or.inl rfl)
        rcases hpair hdm hd₀ hdπ hxm hx₀ hxπ hxd.symm hm (by linarith) (by linarith)
          with he | he <;> linarith
      · have hdx : d < x := lt_of_le_of_ne (le_of_not_gt hxlt) hxd.symm
        have hm : x - d ∈ T := hsub hxm (by linarith) (by linarith) (Or.inl (by ring))
        rcases hpair hdm hd₀ hdπ hxm hx₀ hxπ hxd.symm hm (by linarith) (by linarith)
          with he | he <;> linarith
    · have hπd : Real.pi + d ∈ T :=
        hadd hpi (by linarith) (by linarith) (Or.inl rfl)
      have hm : 2 * d - Real.pi ∈ T :=
        hadd hπd (by linarith) (by linarith) (Or.inr (by ring))
      rcases hpair hdm hd₀ hdπ hpd (by linarith) (by linarith) (by linarith)
        hm (by linarith) (by linarith) with he | he
      · exfalso
        linarith
      · exact Or.inr (by linarith)
  let q := Real.pi / 3
  have hq : 0 < q := by dsimp [q]; linarith
  have h3q : 3 * q = Real.pi := by dsimp [q]; ring
  change d = q ∨ d = 2 * q at hd_cases
  have hqm : q ∈ T := by
    rcases hd_cases with he | he
    · rwa [← he]
    · have hh : Real.pi - d = q := by linarith
      rwa [← hh]
  have htwo {x y : ℝ} (hx : 0 ≤ x) (hy : y < 2 * Real.pi) (he : y = x + 2 * q) :
      x ∈ T ↔ y ∈ T := by
    rcases hd_cases with h | h
    · have h₁ : x ∈ T ↔ x + q ∈ T :=
        hd ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩ (Or.inl (by rw [h]))
      have h₂ : x + q ∈ T ↔ y ∈ T :=
        hd ⟨by linarith, by linarith⟩ ⟨by linarith, hy⟩ (Or.inl (by linarith))
      exact h₁.trans h₂
    · exact hd ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ (Or.inl (by linarith))
  have h₂ : 2 * q ∈ T := (htwo (x := 0) (by linarith) (by linarith) (by ring)).1 hzero
  have h₃ : 3 * q ∈ T := by rwa [h3q]
  have h₄ : 4 * q ∈ T := (htwo (by linarith) (by linarith) (by ring)).1 h₂
  have h₅ : 5 * q ∈ T := (htwo (by linarith) (by linarith) (by ring)).1 h₃
  have hbase {x : ℝ} (hx : x ∈ T) (hx₂ : x < 2 * q) : x = 0 ∨ x = q := by
    rcases (hT x hx).1.eq_or_lt with hz | hz
    · exact Or.inl hz.symm
    · rcases hpair hqm hq (by linarith) h₂ (by linarith) (by linarith) (by linarith)
        hx hz (by linarith) with he | he
      · exact Or.inr he
      · exfalso
        linarith
  intro t
  change t ∈ T ↔ ∃ i : Fin 6, t = (i.val : ℝ) * q
  constructor
  · intro ht
    have hr := hT t ht
    by_cases ht₂ : t < 2 * q
    · rcases hbase ht ht₂ with he | he
      · exact ⟨0, by simpa using he⟩
      · exact ⟨1, by simpa using he⟩
    · have ht₂' := le_of_not_gt ht₂
      have hm : t - 2 * q ∈ T := (htwo (by linarith) hr.2 (by ring)).2 ht
      by_cases ht₄ : t < 4 * q
      · rcases hbase hm (by linarith) with he | he
        · refine ⟨2, ?_⟩
          change t = 2 * q
          linarith
        · refine ⟨3, ?_⟩
          change t = 3 * q
          linarith
      · have ht₄' := le_of_not_gt ht₄
        have hm' : t - 4 * q ∈ T :=
          (htwo (by linarith) (by linarith [hr.2]) (by ring)).2 hm
        rcases hbase hm' (by linarith [hr.2]) with he | he
        · refine ⟨4, ?_⟩
          change t = 4 * q
          linarith
        · refine ⟨5, ?_⟩
          change t = 5 * q
          linarith
  · rintro ⟨i, rfl⟩
    fin_cases i
    · change ((0 : ℕ) : ℝ) * q ∈ T
      simpa only [Nat.cast_zero, zero_mul] using hzero
    · change ((1 : ℕ) : ℝ) * q ∈ T
      simpa only [Nat.cast_one, one_mul] using hqm
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅

private theorem mllbe_regular_grid {S : Finset P} (hC : ¬ IsCoRadial S) (p : P)
    (hgrid : ∀ t : ℝ, t ∈ S.image (cw (center S) p) ↔
      ∃ i : Fin 6, t = (i.val : ℝ) * (Real.pi / 3)) :
    S.card = 6 ∧ ∀ x ∈ S, cw (center S) x (cwNext S x) = Real.pi / 3 := by
  let c := center S
  let q := Real.pi / 3
  have hq : 0 < q := by dsimp [q]; linarith [Real.pi_pos]
  have h6q : 6 * q = 2 * Real.pi := by dsimp [q]; ring
  let a := cw c p
  let b : Fin 6 → ℝ := fun i => (i.val : ℝ) * q
  change ∀ t : ℝ, t ∈ S.image a ↔ ∃ i : Fin 6, t = b i at hgrid
  have hinj : Set.InjOn a (S : Set P) := by
    intro x hx y hy h
    exact fc_theta_inj hC (Finset.mem_coe.1 hx) (Finset.mem_coe.1 hy) h
  have hbinj : Function.Injective b := by
    intro i j h
    apply Fin.ext
    change (i.val : ℝ) * q = (j.val : ℝ) * q at h
    exact_mod_cast mul_right_cancel₀ hq.ne' h
  have himg : S.image a = (Finset.univ : Finset (Fin 6)).image b := by
    ext t
    rw [hgrid, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ _, hi.symm⟩
    · rintro ⟨i, -, hi⟩
      exact ⟨i, hi.symm⟩
  have hcard : S.card = 6 := by
    rw [← Finset.card_image_of_injOn hinj, himg,
      Finset.card_image_of_injective _ hbinj]
    simp
  have hindex (x : P) (hx : x ∈ S) : ∃ i : Fin 6, a x = b i :=
    (hgrid (a x)).1 (Finset.mem_image_of_mem a hx)
  have hpoint (i : Fin 6) : ∃ y ∈ S, a y = b i :=
    Finset.mem_image.1 ((hgrid (b i)).2 ⟨i, rfl⟩)
  have hmin (x : P) (hx : x ∈ S) (y : P) (hy : y ∈ S) (hne : x ≠ y) :
      q ≤ cw c x y := by
    obtain ⟨i, hi⟩ := hindex x hx
    obtain ⟨j, hj⟩ := hindex y hy
    have hij : i ≠ j := by
      intro h
      apply hne
      apply hinj (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)
      rw [hi, hj, h]
    let t : ℝ := (j.val : ℝ) - (i.val : ℝ)
    have hi₀ : 0 ≤ (i.val : ℝ) := by positivity
    have hj₀ : 0 ≤ (j.val : ℝ) := by positivity
    have hi₅ : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
    have hj₅ : (j.val : ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
    have hleft : -5 ≤ t := by dsimp [t]; linarith
    have hright : t ≤ 5 := by dsimp [t]; linarith
    have he : a y - a x = t * q := by rw [hi, hj]; dsimp [b, t]; ring
    rw [ucf_cw_trans c p x y]
    change q ≤ toIcoMod Real.two_pi_pos 0 (a y - a x)
    rw [he]
    have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases h : i.val < j.val
    · have hcast : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast (show i.val + 1 ≤ j.val by omega)
      have ht : 1 ≤ t := by dsimp [t]; linarith
      have hlo := mul_le_mul_of_nonneg_right ht hq.le
      have hhi := mul_le_mul_of_nonneg_right hright hq.le
      rw [ucf_tm_nonneg (by linarith) (by linarith)]
      linarith
    · have hcast : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
        exact_mod_cast (show j.val + 1 ≤ i.val by omega)
      have ht : t < 0 := by dsimp [t]; linarith
      have hlo := mul_le_mul_of_nonneg_right hleft hq.le
      rw [ucf_tm_neg (by linarith) (mul_neg_of_neg_of_pos ht hq)]
      linarith
  have hstep (x : P) (hx : x ∈ S) : ∃ y ∈ S, cw c x y = q := by
    obtain ⟨i, hi⟩ := hindex x hx
    by_cases h : i.val < 5
    · let j : Fin 6 := ⟨i.val + 1, by omega⟩
      obtain ⟨y, hy, hj⟩ := hpoint j
      have he : a y - a x = q := by
        rw [hi, hj]
        change ((i.val + 1 : ℕ) : ℝ) * q - (i.val : ℝ) * q = q
        push_cast
        ring
      refine ⟨y, hy, ?_⟩
      rw [ucf_cw_trans c p x y]
      change toIcoMod Real.two_pi_pos 0 (a y - a x) = q
      rw [he, ucf_tm_nonneg hq.le (by linarith)]
    · obtain ⟨y, hy, hj⟩ := hpoint 0
      have hi₅ : (i.val : ℝ) = 5 := by exact_mod_cast (show i.val = 5 by omega)
      have he : a y - a x = -(5 * q) := by
        rw [hi, hj]
        change ((0 : ℕ) : ℝ) * q - (i.val : ℝ) * q = -(5 * q)
        simp only [Nat.cast_zero, zero_mul, hi₅, zero_sub]
      refine ⟨y, hy, ?_⟩
      rw [ucf_cw_trans c p x y]
      change toIcoMod Real.two_pi_pos 0 (a y - a x) = q
      rw [he, ucf_tm_neg (by linarith) (by linarith)]
      linarith
  refine ⟨hcard, ?_⟩
  intro x hx
  have he : (S.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx, hcard]
    decide
  obtain ⟨hn, hnext⟩ := fc_next_spec he
  obtain ⟨y, hy, hyq⟩ := hstep x hx
  have hyne : y ≠ x := by
    intro hh
    rw [hh, fc_cw_self] at hyq
    linarith
  have hlo := hmin x hx (cwNext S x) (Finset.mem_of_mem_erase hn)
    (Finset.ne_of_mem_erase hn).symm
  have hhi := hnext y (Finset.mem_erase.2 ⟨hyne, hy⟩)
  rw [hyq] at hhi
  exact le_antisymm hhi hlo

private theorem mllbe_rot_hex {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) {p v : P} (hp : p ∈ S) (hp' : antipode S p ∈ S)
    (hv : v ≠ 0) (ho : dot (p - center S) v = 0) (hk : 0 < cross (p - center S) v)
    (hlow : (S.filter fun x => dot v (x - center S) < 0).card = 2)
    (g : P → P) (hg : S.image g = S)
    (hang : ∀ x ∈ S, ∀ y ∈ S, cw (center S) (g x) (g y) = cw (center S) x y)
    (hout : ∃ x ∈ ({p, antipode S p} : Finset P), g x ∉ ({p, antipode S p} : Finset P)) :
    S.card = 6 ∧ ∀ x ∈ S, cw (center S) x (cwNext S x) = Real.pi / 3 := by
  let c := center S
  let a := cw c p
  let T := S.image a
  let d := a (g p)
  have hgm (x : P) (hx : x ∈ S) : g x ∈ S := by
    rw [← hg]
    exact Finset.mem_image_of_mem g hx
  have hanti : cw c p (antipode S p) = Real.pi := mllbe_cw_anti hS hsec hp hp'
  have hantib : cw c (antipode S p) p = Real.pi := by
    simpa only [mllbe_anti_invol] using
      (mllbe_cw_anti hS hsec hp' (show antipode S (antipode S p) ∈ S by
        simpa only [mllbe_anti_invol]))
  have houtside : g p ∉ ({p, antipode S p} : Finset P) := by
    intro h
    have he := (hang p hp (antipode S p) hp').trans hanti
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    have hother : g (antipode S p) ∈ ({p, antipode S p} : Finset P) := by
      rcases h with h | h
      · rw [h] at he
        have hg' := fc_theta_inj hS.2.1 (hgm _ hp') hp' (he.trans hanti.symm)
        simp [hg']
      · rw [h] at he
        have hg' := fc_theta_inj hS.2.1 (hgm _ hp') hp (he.trans hantib.symm)
        simp [hg']
    obtain ⟨x, hx, hnx⟩ := hout
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hnx (by simpa only [Finset.mem_insert, Finset.mem_singleton] using h)
    · exact hnx hother
  have hd₀ : 0 < d := by
    refine lt_of_le_of_ne (ucf_cw_mem c p (g p)).1 ?_
    intro h
    have he : cw c p (g p) = cw c p p := h.symm.trans (fc_cw_self c p).symm
    have hh := fc_theta_inj hS.2.1 (hgm _ hp) hp he
    exact houtside (by simp [hh])
  have hdπ : d ≠ Real.pi := by
    intro h
    have he : cw c p (g p) = cw c p (antipode S p) := h.trans hanti.symm
    have hh := fc_theta_inj hS.2.1 (hgm _ hp) hp' he
    exact houtside (by simp [hh])
  have hd₂ : d < 2 * Real.pi := (ucf_cw_mem c p (g p)).2
  have hstep : mllbe_phase_step T d := mllbe_phase_action hp g hg hang hd₀
  have hT (t : ℝ) (ht : t ∈ T) : 0 ≤ t ∧ t < 2 * Real.pi := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ht
    exact ucf_cw_mem c p x
  have h0T : 0 ∈ T := Finset.mem_image.2 ⟨p, hp, fc_cw_self c p⟩
  have hπT : Real.pi ∈ T := Finset.mem_image.2 ⟨antipode S p, hp', hanti⟩
  have hL : (T.filter fun t => 0 < t ∧ t < Real.pi).card = 2 := by
    have hi : Set.InjOn a (S : Set P) := by
      intro x hx y hy he
      exact fc_theta_inj hS.2.1 (Finset.mem_coe.1 hx) (Finset.mem_coe.1 hy) he
    have he : T.filter (fun t => 0 < t ∧ t < Real.pi) =
        (S.filter fun x => dot v (x - c) < 0).image a := by
      ext t
      constructor
      · intro ht
        obtain ⟨ht, ht'⟩ := Finset.mem_filter.1 ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
        exact Finset.mem_image.2 ⟨x,
          Finset.mem_filter.2 ⟨hx, (mllbe_lower_phase hS hsec hp hv ho hk hx).2 ht'⟩, rfl⟩
      · intro ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem a hx,
          (mllbe_lower_phase hS hsec hp hv ho hk hx).1 hx'⟩
    rw [he, Finset.card_image_of_injOn, hlow]
    intro x hx y hy h
    exact hi (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)
      (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1) h
  apply mllbe_regular_grid hS.2.1 p
  by_cases hh : d < Real.pi
  · exact mllbe_phase_grid hT h0T hπT hL hd₀ hh hstep
  · have hh' : Real.pi < d := lt_of_le_of_ne (le_of_not_gt hh) hdπ.symm
    have hr : mllbe_phase_step T (2 * Real.pi - d) := by
      intro x y hx hy hxy
      apply (hstep hy hx ?_).symm
      rcases hxy with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    exact mllbe_phase_grid hT h0T hπT hL (by linarith) (by linarith) hr

/-- A Valid set on its `SEC`, symmetric in the line through the centre with direction `v`, with
an antipodal pair `r`, `r*` on the perpendicular line and exactly two points strictly on one side
of that line: `{r, r*}` is an analogy class, unless the set is the regular hexagon. -/
theorem mllbe_class {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (h6 : 6 ≤ S.card) {r v : P} (hr : r ∈ S) (hr' : antipode S r ∈ S) (hv : IsAxis S v)
    (hrv : dot v (r - center S) = 0)
    (hlow : (S.filter fun x => dot v (x - center S) < 0).card = 2) :
    IsAnalogyClass S {r, antipode S r} ∨
      (S.card = 6 ∧ ∀ x ∈ S, cw (center S) x (cwNext S x) = Real.pi / 3) := by
  have hne : S.Nonempty := ⟨r, hr⟩
  have hu : dot (r - center S) v = 0 := (mllbe_dot_comm _ _).trans hrv
  have hu' : dot (antipode S r - center S) v = 0 := by
    rw [mllbe_anti_sub, mllbe_dot_neg, hu, neg_zero]
  have hvv : 0 < dot v v := by
    rw [← mlg_norm_sq]
    exact pow_pos (norm_pos_iff.2 hv.1) 2
  let J := mlgFrame (center S) (mlgRef v v) (mlgRef_orth hvv.ne' rfl)
  have hJ : J.toLocal = reflect (center S) v := funext (mlgRef_reflect hvv.ne')
  have hJS : S.image J.toLocal = S := by rw [hJ]; exact hv.2
  have hswap (x : P) (hx : dot (x - center S) v = 0) :
      J.toLocal x = antipode S x := by
    rw [hJ]
    simp [reflect, antipode, hx]
  have hJr : J.toLocal r = antipode S r := hswap r hu
  have hJr' : J.toLocal (antipode S r) = r :=
    (hswap _ hu').trans (mllbe_anti_invol S r)
  have hmur : mu S (antipode S r) = mu S r := by
    have h := mu_frame J hne hS.2.1 hr
    rwa [hJS, hJr] at h
  by_cases hall : ∀ x ∈ S, mu S x = mu S r → x ∈ ({r, antipode S r} : Finset P)
  · left
    refine ⟨r, hr, ?_⟩
    ext x
    change x ∈ ({r, antipode S r} : Finset P) ↔ x ∈ S.filter (fun y => mu S y = mu S r)
    constructor
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hr, rfl⟩
      · exact Finset.mem_filter.2 ⟨hr', hmur⟩
    · intro hx
      exact hall x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
  · right
    push Not at hall
    obtain ⟨e, he, hmu, heout⟩ := hall
    obtain ⟨F, hFS, hFr⟩ := mlg_iso hS hsec hr he hmu.symm
    obtain ⟨g, hg, hang, hout⟩ :
        ∃ g : P → P, S.image g = S ∧
          (∀ x ∈ S, ∀ y ∈ S, cw (center S) (g x) (g y) = cw (center S) x y) ∧
          ∃ x ∈ ({r, antipode S r} : Finset P), g x ∉ ({r, antipode S r} : Finset P) := by
      have hFa := mllbe_frame_cw hS hsec hne F hFS
      by_cases hd : 0 < F.R.det
      · exact ⟨F.toLocal, hFS, hFa.1 hd, r, by simp, by rwa [hFr]⟩
      · have hd' : F.R.det < 0 := lt_of_le_of_ne (le_of_not_gt hd) (mllbe_det_ne F)
        have hJdet : J.R.det < 0 :=
          lt_of_le_of_ne (le_of_not_gt (mlgRef_det hvv.ne' rfl)) (mllbe_det_ne J)
        have hJa := (mllbe_frame_cw hS hsec hne J hJS).2 hJdet
        have hJm (x : P) (hx : x ∈ S) : J.toLocal x ∈ S := by
          rw [← hJS]
          exact Finset.mem_image_of_mem J.toLocal hx
        refine ⟨F.toLocal ∘ J.toLocal, ?_, ?_, antipode S r, by simp, ?_⟩
        · rw [← Finset.image_image, hJS, hFS]
        · intro x hx y hy
          change cw (center S) (F.toLocal (J.toLocal x)) (F.toLocal (J.toLocal y)) = _
          rw [hFa.2 hd' _ (hJm x hx) _ (hJm y hy), hJa y hy x hx]
        · change F.toLocal (J.toLocal (antipode S r)) ∉ _
          rwa [hJr', hFr]
    have hn : ‖r - center S‖ = radius S := by
      rw [← dist_eq_norm]
      exact hsec r hr
    have huu : 0 < dot (r - center S) (r - center S) := by
      rw [← mlg_norm_sq, hn]
      exact pow_pos (ft_radius_pos hS) 2
    have hcne : cross (r - center S) v ≠ 0 := by
      intro hc
      have hi : dot (r - center S) v ^ 2 + cross (r - center S) v ^ 2 =
          dot (r - center S) (r - center S) * dot v v := by
        simp only [dot, cross]
        ring
      rw [hu, hc] at hi
      linarith [mul_pos huu hvv]
    obtain ⟨p, hp, hp', hpo, hpk, hpair⟩ :
        ∃ p : P, p ∈ S ∧ antipode S p ∈ S ∧ dot (p - center S) v = 0 ∧
          0 < cross (p - center S) v ∧
          ({p, antipode S p} : Finset P) = {r, antipode S r} := by
      by_cases hc : 0 < cross (r - center S) v
      · exact ⟨r, hr, hr', hu, hc, rfl⟩
      · refine ⟨antipode S r, hr', by simpa only [mllbe_anti_invol] using hr, hu', ?_, ?_⟩
        · rw [mllbe_anti_sub, mllbe_cross_neg]
          exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hc) hcne)
        · rw [mllbe_anti_invol]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
    exact mllbe_rot_hex hS hsec hp hp' hv.1 hpo hpk hlow g hg hang (by rwa [hpair])

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
