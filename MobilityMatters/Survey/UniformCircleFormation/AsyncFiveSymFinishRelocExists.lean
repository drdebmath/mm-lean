module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishMiddle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairExistsValid
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishRelocGeom

@[expose] public section

/-!
# Five robots, Bi finish guard: the antipodal relocation exists

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_sym_finish_reloc_exists` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Two planar vectors that are parallel (zero cross product in coordinates) and have equal squared norm are equal or opposite: `a = b ∨ a = -b`. -/
private theorem fsre_pm {a b : P} (hx : a.ofLp 0 * b.ofLp 1 = a.ofLp 1 * b.ofLp 0)
    (hn : dot a a = dot b b) : a = b ∨ a = -b := by
  have e : dot a b * dot a b + (a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0) ^ 2 =
      dot a a * dot b b := by
    unfold dot
    ring
  rw [hx, sub_self, ← hn] at e
  have e' : dot a b * dot a b = dot a a * dot a a := by linarith [e]
  rcases mul_self_eq_mul_self_iff.1 e' with h | h
  · left
    have hs : (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2 = 0 := by
      unfold dot at h hn
      linear_combination (-2) * h - hn
    have h0 : (a.ofLp 0 - b.ofLp 0) ^ 2 = 0 := by
      linarith [sq_nonneg (a.ofLp 0 - b.ofLp 0), sq_nonneg (a.ofLp 1 - b.ofLp 1)]
    have h1 : (a.ofLp 1 - b.ofLp 1) ^ 2 = 0 := by
      linarith [sq_nonneg (a.ofLp 0 - b.ofLp 0), sq_nonneg (a.ofLp 1 - b.ofLp 1)]
    exact mlg_pt_ext (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))
      (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1))
  · right
    have hs : (a.ofLp 0 + b.ofLp 0) ^ 2 + (a.ofLp 1 + b.ofLp 1) ^ 2 = 0 := by
      unfold dot at h hn
      linear_combination 2 * h - hn
    have h0 : (a.ofLp 0 + b.ofLp 0) ^ 2 = 0 := by
      linarith [sq_nonneg (a.ofLp 0 + b.ofLp 0), sq_nonneg (a.ofLp 1 + b.ofLp 1)]
    have h1 : (a.ofLp 1 + b.ofLp 1) ^ 2 = 0 := by
      linarith [sq_nonneg (a.ofLp 0 + b.ofLp 0), sq_nonneg (a.ofLp 1 + b.ofLp 1)]
    have e0 := (pow_eq_zero_iff two_ne_zero).1 h0
    have e1 := (pow_eq_zero_iff two_ne_zero).1 h1
    apply mlg_pt_ext
    · simp only [PiLp.neg_apply]
      linarith
    · simp only [PiLp.neg_apply]
      linarith

/-- If `v ≠ 0` and both `a` and `b` are orthogonal to `v`, then `a` and `b` are parallel: `a₀ b₁ = a₁ b₀`. -/
private theorem fsre_perp {v a b : P} (hv : v ≠ 0) (ha : dot v a = 0) (hb : dot v b = 0) :
    a.ofLp 0 * b.ofLp 1 = a.ofLp 1 * b.ofLp 0 := by
  have hvv := mllbe_dot_pos hv
  have h : dot v v * (a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0) = 0 := by
    unfold dot at ha hb ⊢
    linear_combination (v.ofLp 1 * a.ofLp 0 - v.ofLp 0 * a.ofLp 1) * hb +
      (v.ofLp 0 * b.ofLp 1 - v.ofLp 1 * b.ofLp 0) * ha
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · linarith

/-- If `v ≠ 0` and both `a` and `b` have zero cross product with `v` (are parallel to `v`), then `a` and `b` are parallel to each other: `a₀ b₁ = a₁ b₀`. -/
private theorem fsre_par {v a b : P} (hv : v ≠ 0) (ha : cross v a = 0) (hb : cross v b = 0) :
    a.ofLp 0 * b.ofLp 1 = a.ofLp 1 * b.ofLp 0 := by
  have hvv := mllbe_dot_pos hv
  have h : dot v v * (a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0) = 0 := by
    unfold dot cross at *
    linear_combination (v.ofLp 0 * a.ofLp 0 + v.ofLp 1 * a.ofLp 1) * hb -
      (v.ofLp 0 * b.ofLp 0 + v.ofLp 1 * b.ofLp 1) * ha
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · linarith

/-- A point `y` fixed by the reflection `reflect c v` lies on the axis through `c` with direction `v`: `cross v (y - c) = 0`. -/
private theorem fsre_fix {c v y : P} (h : reflect c v y = y) : cross v (y - c) = 0 := by
  have h0 := congrArg (fun p : P => p.ofLp 0) h
  have h1 := congrArg (fun p : P => p.ofLp 1) h
  simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  unfold cross
  simp only [PiLp.sub_apply]
  linear_combination (v.ofLp 1 / 2) * h0 - (v.ofLp 0 / 2) * h1

/-- Linearity of `dot v` on the combination `k • u - w`: `dot v (k • u - w) = k * dot v u - dot v w`. -/
private theorem fsre_dot_lin (v u w : P) (k : ℝ) :
    dot v (k • u - w) = k * dot v u - dot v w := by
  unfold dot
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- For `v ≠ 0`, the reflection `reflect c v` preserves the component along `v` of the offset from `c`: `dot v (reflect c v y - c) = dot v (y - c)`. -/
private theorem fsre_dot_refl {c v : P} (hv : v ≠ 0) (y : P) :
    dot v (reflect c v y - c) = dot v (y - c) := by
  have hvv := (mllbe_dot_pos hv).ne'
  have e : reflect c v y - c = (2 * dot (y - c) v / dot v v) • v - (y - c) := by
    unfold reflect
    abel
  rw [e, fsre_dot_lin, div_mul_cancel₀ _ hvv, mllbe_dot_comm (y - c) v]
  ring

/-- For `v ≠ 0`, the reflection `reflect c v` is an involution: reflecting twice returns `y`. -/
private theorem fsre_refl_invol {c v : P} (hv : v ≠ 0) (y : P) :
    reflect c v (reflect c v y) = y := by
  have h1 : dot (reflect c v y - c) v = dot (y - c) v := by
    rw [mllbe_dot_comm, fsre_dot_refl hv, mllbe_dot_comm]
  rw [reflect, h1]
  unfold reflect
  abel

/-- The reflection `reflect c v` commutes with the point reflection through `c`: the reflection of `c - (y - c)` is `c - (reflect c v y - c)`. -/
private theorem fsre_refl_anti (c v y : P) :
    reflect c v (c - (y - c)) = c - (reflect c v y - c) := by
  apply mlg_pt_ext <;>
    simp only [reflect, dot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

/-- If `r - c` is orthogonal to `v`, then `reflect c v r` is the point reflection of `r` through `c`, namely `c - (r - c)`. -/
private theorem fsre_refl_perp {c v r : P} (h : dot v (r - c) = 0) :
    reflect c v r = c - (r - c) := by
  unfold reflect
  rw [mllbe_dot_comm (r - c) v, h]
  simp

/-- The `v`-component of the offset of the point reflection of `y` through `c` is the negative of that of `y`: `dot v (c - (y - c) - c) = -dot v (y - c)`. -/
private theorem fsre_anti_dot (c v y : P) :
    dot v (c - (y - c) - c) = -dot v (y - c) := by
  rw [show c - (y - c) - c = -(y - c) by abel, mllbe_dot_neg]

/-- The perpendicular antipodal pair in a symmetric five-point set is one analogy class. -/
private theorem fsre_class {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (h5 : S.card = 5) {r v : P} (hr : r ∈ S) (hr' : antipode S r ∈ S) (hv : IsAxis S v)
    (hrv : dot v (r - center S) = 0) : IsAnalogyClass S {r, antipode S r} := by
  have hne : S.Nonempty := ⟨r, hr⟩
  have hv0 : v ≠ 0 := hv.1
  have hvv : 0 < dot v v := mllbe_dot_pos hv0
  have hρ := ft_radius_pos hS
  have hσm : ∀ y ∈ S, reflect (center S) v y ∈ S := by
    intro y hy
    have h1 := Finset.mem_image_of_mem (reflect (center S) v) hy
    rwa [hv.2] at h1
  have hσinj : ∀ y z, reflect (center S) v y = reflect (center S) v z → y = z := by
    intro y z hyz
    rw [← fsre_refl_invol hv0 y, hyz, fsre_refl_invol hv0 z]
  have hn : ∀ y ∈ S, dot (y - center S) (y - center S) = radius S ^ 2 := by
    intro y hy
    rw [← mlg_norm_sq, ← dist_eq_norm, show dist y (center S) = radius S from hsec y hy]
  have hflip : ∀ y : P, y - center S = -(r - center S) → y = center S - (r - center S) := by
    intro y hy
    calc
      y = (y - center S) + center S := by abel
      _ = -(r - center S) + center S := by rw [hy]
      _ = center S - (r - center S) := by abel
  have hperp : ∀ y ∈ S, dot v (y - center S) = 0 → y = r ∨ y = antipode S r := by
    intro y hy h0
    rcases fsre_pm (fsre_perp hv0 h0 hrv) ((hn y hy).trans (hn r hr).symm) with h | h
    · exact Or.inl (sub_left_injective h)
    · exact Or.inr (hflip y h)
  have hfix : ∀ y ∈ S, ∀ z ∈ S, reflect (center S) v y = y → reflect (center S) v z = z →
      z = y ∨ z = center S - (y - center S) := by
    intro y hy z hz hy' hz'
    rcases fsre_pm (fsre_par hv0 (fsre_fix hz') (fsre_fix hy'))
      ((hn z hz).trans (hn y hy).symm) with h | h
    · exact Or.inl (sub_left_injective h)
    · right
      calc
        z = (z - center S) + center S := by abel
        _ = -(y - center S) + center S := by rw [h]
        _ = center S - (y - center S) := by abel
  have hnc : ∀ y ∈ S, y ≠ center S - (y - center S) := by
    intro y hy he
    have e : y - center S = -(y - center S) := by
      conv_lhs => rw [he]
      abel
    have h2 := congrArg (dot (y - center S)) e
    rw [mllbe_dot_neg] at h2
    have h1 := hn y hy
    nlinarith [pow_pos hρ 2]
  let J := mlgFrame (center S) (mlgRef v v) (mlgRef_orth hvv.ne' rfl)
  have hJf : J.toLocal = reflect (center S) v := funext (mlgRef_reflect hvv.ne')
  have hJS : S.image J.toLocal = S := by rw [hJf]; exact hv.2
  have hσr : reflect (center S) v r = antipode S r := fsre_refl_perp hrv
  have hmur : mu S (antipode S r) = mu S r := by
    have h := mu_frame J hne hS.2.1 hr
    rwa [hJS, hJf, hσr] at h
  have hDr' : dot v (antipode S r - center S) = 0 := by
    rw [show antipode S r = center S - (r - center S) from rfl, fsre_anti_dot, hrv, neg_zero]
  have hmain : ∀ x ∈ S, mu S x = mu S r → x = r ∨ x = antipode S r := by
    intro x hx hmu
    obtain ⟨F, hFS, hFr⟩ := mlg_iso hS hsec hr hx hmu.symm
    have hFc : F.toLocal (center S) = center S := by
      have hc := center_frame F hne
      rw [hFS] at hc
      exact hc.symm
    have hFa : F.toLocal (antipode S r) = center S - (x - center S) := by
      have key : F.toLocal (center S - (r - center S)) =
          F.toLocal (center S) - (F.toLocal r - F.toLocal (center S)) := by
        rw [toLocal_eq_linF, toLocal_eq_linF, toLocal_eq_linF, ← map_sub, ← map_sub]
        congr 1
        abel
      rw [show antipode S r = center S - (r - center S) from rfl, key, hFc, hFr]
    have hxs : center S - (x - center S) ∈ S := by
      have hm := Finset.mem_image_of_mem F.toLocal hr'
      rwa [hFS, hFa] at hm
    by_contra hcon
    push Not at hcon
    obtain ⟨hxr, hxr'⟩ := hcon
    obtain ⟨xs, hxsd⟩ : ∃ xs, xs = center S - (x - center S) := ⟨_, rfl⟩
    rw [← hxsd] at hxs
    have hxback : x = center S - (xs - center S) := by rw [hxsd]; abel
    have hDxs : dot v (xs - center S) = -dot v (x - center S) := by
      rw [hxsd, fsre_anti_dot]
    have hDx : dot v (x - center S) ≠ 0 := by
      intro h0
      rcases hperp x hx h0 with h | h
      · exact hxr h
      · exact hxr' h
    have hxx' : x ≠ xs := by rw [hxsd]; exact hnc x hx
    have hrr' : r ≠ antipode S r := hnc r hr
    have hxsr : xs ≠ r := by
      intro h
      apply hxr'
      rw [hxback, h]
      rfl
    have hxsr' : xs ≠ antipode S r := by
      intro h
      apply hxr
      rw [hxback, h, show antipode S r = center S - (r - center S) from rfl]
      abel
    have hnr : ∀ y, dot v (y - center S) ≠ 0 → y ≠ r ∧ y ≠ antipode S r := by
      intro y hy
      exact ⟨fun h => hy (h ▸ hrv), fun h => hy (h ▸ hDr')⟩
    have hsub : ({r, antipode S r, x, xs} : Finset P) ⊆ S := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hr
      · exact hr'
      · exact hx
      · exact hxs
    have h4 : ({r, antipode S r, x, xs} : Finset P).card = 4 := by
      have a1 : r ∉ ({antipode S r, x, xs} : Finset P) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hrr', fun h => hxr h.symm, fun h => hxsr h.symm⟩
      have a2 : antipode S r ∉ ({x, xs} : Finset P) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hxr' h.symm, fun h => hxsr' h.symm⟩
      rw [Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
        Finset.card_pair hxx']
    have hQ : (S \ {r, antipode S r, x, xs}).card = 1 := by
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      rw [h4, h5] at hc
      omega
    obtain ⟨z, hQz⟩ := Finset.card_eq_one.1 hQ
    have hinQ : ∀ y ∈ S, y ≠ r → y ≠ antipode S r → y ≠ x → y ≠ xs → y = z := by
      intro y hy h1 h2 h3 h4
      have hm : y ∈ S \ {r, antipode S r, x, xs} := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hy, h1, h2, h3, h4⟩
      rw [hQz] at hm
      exact Finset.mem_singleton.1 hm
    have hzQ : z ∈ S \ {r, antipode S r, x, xs} := by
      rw [hQz]
      exact Finset.mem_singleton_self z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hzQ
    obtain ⟨hz, hzr, hzr', hzx, hzxs⟩ := hzQ
    have hD := fsre_dot_refl (c := center S) hv0
    have hA : reflect (center S) v xs = center S - (reflect (center S) v x - center S) := by
      rw [hxsd]
      exact fsre_refl_anti _ _ _
    -- Any second antipodal pair would force three fixed points on the axis.
    have hσx : reflect (center S) v x = x := by
      by_contra h1
      have hDσx : dot v (reflect (center S) v x - center S) ≠ 0 := by rw [hD]; exact hDx
      have e1 := hinQ _ (hσm x hx) (hnr _ hDσx).1 (hnr _ hDσx).2 h1 (by
        intro h
        have he := hD x
        rw [h, hDxs] at he
        exact hDx (by linarith))
      by_cases h2 : reflect (center S) v xs = xs
      · apply h1
        rw [hA] at h2
        calc
          reflect (center S) v x
              = center S - ((center S - (reflect (center S) v x - center S)) - center S) := by abel
          _ = center S - (xs - center S) := by rw [h2]
          _ = x := hxback.symm
      · have hDσxs : dot v (reflect (center S) v xs - center S) ≠ 0 := by
          rw [hD, hDxs]
          exact neg_ne_zero.2 hDx
        have e2 := hinQ _ (hσm xs hxs) (hnr _ hDσxs).1 (hnr _ hDσxs).2 (by
          intro h
          have he := hD xs
          rw [h, hDxs] at he
          exact hDx (by linarith)) h2
        exact hxx' (hσinj _ _ (e1.trans e2.symm))
    have hσxs : reflect (center S) v xs = xs := by rw [hA, hσx, hxsd]
    have hDz : dot v (z - center S) ≠ 0 := by
      intro h0
      rcases hperp z hz h0 with h | h
      · exact hzr h
      · exact hzr' h
    have hDσz : dot v (reflect (center S) v z - center S) ≠ 0 := by rw [hD]; exact hDz
    have hσz : reflect (center S) v z = z :=
      hinQ _ (hσm z hz) (hnr _ hDσz).1 (hnr _ hDσz).2
        (fun h => hzx (hσinj _ _ (h.trans hσx.symm)))
        (fun h => hzxs (hσinj _ _ (h.trans hσxs.symm)))
    rcases hfix x hx z hz hσx hσz with h | h
    · exact hzx h
    · exact hzxs (h.trans hxsd.symm)
  refine ⟨r, hr, ?_⟩
  ext y
  simp only [analogyClass, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨hr, rfl⟩
    · exact ⟨hr', hmur⟩
  · rintro ⟨hy, hmy⟩
    exact hmain y hy hmy

/-- Five robots, Bi finish guard (Flocchini2017Uniform, Thm 5.4.3, pp. 74–75). Given a valid chain link `fiveWalker`/`fiveFinish` of size 5 from `A` to `B` with a common symmetry axis `v` of both, and the Bi finish guard on the middle configuration `M` (the non-walker robots of `A` together with the antipodal feet of the walker robots), there is a relocation `R` of `M` with two robots, antipodal in `M`, such that `R` is one analogy class of `extPts M ∪ R` and every point of `R` is orthogonal to the axis `v` relative to `center A`. -/
theorem five_sym_finish_reloc_exists {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) :
    let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
    ∃ R : Finset P, IsRelocation M R ∧ R.card = 2 ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Antipodal M x y) ∧ IsAnalogyClass (extPts M ∪ R) R ∧
      ∀ x ∈ R, dot v (x - center A) = 0 := by
  intro M
  obtain ⟨hMc, hMv, hcM, -⟩ : M.card = 5 ∧ IsValid M ∧ center M = center A ∧
      radius M = radius A := five_sym_finish_middle h hvA hvB hguard
  obtain ⟨r, hrOn, hrv, hrel, hEimg, -, -⟩ : ∃ r : P, OnSEC M r ∧
      dot v (r - center A) = 0 ∧ IsRelocation M {r, antipode M r} ∧
      (extPts M).image (reflect (center A) v) = extPts M ∧
      (∃ a ∈ extPts M, dot v (a - center A) < 0) ∧
      (∃ b ∈ extPts M, 0 < dot v (b - center A)) :=
    five_sym_finish_reloc_geom h hvA hvB hguard
  let R : Finset P := {r, antipode M r}
  let S := extPts M ∪ R
  have hrelR : IsRelocation M R := hrel
  have hrR : r ∈ R := by simp [R]
  have hr'R : antipode M r ∈ R := by simp [R]
  have hr'On : OnSEC M (antipode M r) := fr_reloc_onSEC hrelR hr'R
  have hrr' : r ≠ antipode M r := by
    intro he
    have hp := mht_cw_pi (fc_sec_ne (ft_radius_pos hMv) hrOn)
    change cw (center M) r (antipode M r) = Real.pi at hp
    rw [← he, fc_cw_self] at hp
    exact Real.pi_ne_zero hp.symm
  have hRcard : R.card = 2 := Finset.card_pair hrr'
  obtain ⟨f, hf, hRf⟩ := id hrelR
  have hI2 : (intPts M).card = 2 := by
    rw [← hRcard, hRf, Finset.card_image_of_injOn hf.1]
  have hE3 : (extPts M).card = 3 := by
    have hpart : (extPts M).card + (intPts M).card = M.card := by
      have hfilter := Finset.card_filter_add_card_filter_not (s := M) (fun x => OnSEC M x)
      unfold extPts intPts
      convert hfilter
    omega
  have hdisj : Disjoint (extPts M) R := by
    rw [Finset.disjoint_left]
    intro y hyE hyR
    rw [hRf] at hyR
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hyR
    exact mht_not_mem (hf.2 x hx).2 hyE
  have hS5 : S.card = 5 := by
    have hc := Finset.card_union_add_card_inter (extPts M) R
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, add_zero, hE3, hRcard] at hc
    exact hc
  obtain ⟨hSv, hSon⟩ : IsValid S ∧ (∀ x ∈ S, OnSEC S x) :=
    std_relocation_valid hMv hrelR
  have hSc : center S = center A :=
    (ft_center_radius (ft_valid_nonempty hMv)
      (show extPts M ⊆ S from Finset.subset_union_left) (by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact (fc_ext_mem hx).2
        · exact fr_reloc_onSEC hrelR hx)).1.trans hcM
  have hanti : antipode M r = center A - (r - center A) := by
    unfold antipode
    rw [hcM]
  have hantiS : antipode S r = antipode M r := by
    unfold antipode
    rw [hSc, hcM]
  have hσr : reflect (center A) v r = antipode M r := by
    rw [hanti]
    exact fsre_refl_perp hrv
  have hσr' : reflect (center A) v (antipode M r) = r := by
    rw [← hσr, fsre_refl_invol hvA.1]
  have hSax : IsAxis S v := by
    refine ⟨hvA.1, ?_⟩
    change S.image (reflect (center S) v) = S
    rw [hSc]
    change (extPts M ∪ ({r, antipode M r} : Finset P)).image (reflect (center A) v) =
      extPts M ∪ {r, antipode M r}
    rw [Finset.image_union, hEimg, Finset.image_insert, Finset.image_singleton, hσr, hσr',
      Finset.pair_comm]
  have hrS : r ∈ S := Finset.mem_union_right _ hrR
  have hr'S : antipode S r ∈ S := by
    rw [hantiS]
    exact Finset.mem_union_right _ hr'R
  have hcl := fsre_class hSv hSon hS5 hrS hr'S hSax (by rw [hSc]; exact hrv)
  rw [hantiS] at hcl
  refine ⟨R, hrelR, hRcard, ?_, hcl, ?_⟩
  · intro x hx y hy hxy
    change x ∈ ({r, antipode M r} : Finset P) at hx
    change y ∈ ({r, antipode M r} : Finset P) at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨hrOn, hr'On, by unfold antipode; abel⟩
    · exact ⟨hr'On, hrOn, by unfold antipode; abel⟩
    · exact absurd rfl hxy
  · intro x hx
    change x ∈ ({r, antipode M r} : Finset P) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hrv
    · rw [hanti, fsre_anti_dot, hrv, neg_zero]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
