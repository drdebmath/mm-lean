module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChxDotPos
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishMiddle

@[expose] public section

/-!
# Five robots, Bi finish guard: the antipodal relocation is unique

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_sym_finish_reloc_unique` | PROVED |
| helper: an antipodal analogous pair is perpendicular to a symmetry point of `E` | `fsru_perp_axis` | PROVED |
| helper: two symmetry axes through points of `E` exclude two such pairs with one sector profile | `fsru_two_axes_false` | PROVED |

Proof. `five_sym_finish_middle` gives `|M| = 5` and `M` Valid; a relocation `R` of the two internal
points makes `E(M) ∪ R` Valid on the same circle (`std_relocation_valid`, `ft_center_radius`), and
`|E(M)| = 3`. For `R = {x, x*}` an analogy class, `mlg_iso` gives an isometry `F` of `E(M) ∪ R` fixing
the centre with `F x = x*`; it maps `E(M)` onto itself and reverses the sign of `(z - c)·(x - c)`, so
(`|E(M)|` odd) some `e ∈ E(M)` is perpendicular to `x - c`, `F e = e`, and `F` is the reflection in the
line through `e` (`fsru_perp_axis`). If the two relocations give the same `e`, they are the two points
of `SEC` perpendicular to `e - c`, so they are equal. Otherwise `E(M)` has two symmetry axes through
distinct points `e, e'`, hence is equilateral (`(e - c)·(e' - c) = -ρ²/2`); then one of `y, y*` lies in
the sector of `E(M)` opposite `e` and neither `x` nor `x*` does, which contradicts the common sector
profile given by the two relocation maps (`fsru_two_axes_false`). The guard is used only through
`five_sym_finish_middle`. No paper theorem is assumed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A nonzero vector of the plane has strictly positive dot product with itself. -/
theorem fsru_dot_pos {v : P} (hv : v ≠ 0) : 0 < dot v v :=
  ucf_dot_pos hv

/-- The dot product of two plane vectors is symmetric. -/
theorem fsru_dot_comm (a b : P) : dot a b = dot b a := by unfold dot; ring

/-- The dot product is additive in the first argument over subtraction: `(a - b)·u = a·u - b·u`. -/
theorem fsru_dot_sub (a b u : P) : dot (a - b) u = dot a u - dot b u := by
  unfold dot; simp only [PiLp.sub_apply]; ring

/-- Negating the second argument negates the dot product: `a·(-b) = -(a·b)`. -/
theorem fsru_dot_neg (a b : P) : dot a (-b) = -dot a b := by
  unfold dot; simp only [PiLp.neg_apply]; ring

/-- Dot product of `k • w - v` with `u` equals `k * (w·u) - v·u`. -/
theorem fsru_dot_smul_sub (k : ℝ) (w v u : P) : dot (k • w - v) u = k * dot w u - dot v u := by
  unfold dot; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- A vector orthogonal to two nonzero orthogonal vectors is zero. -/
theorem fsru_zero {d u w : P} (hu : u ≠ 0) (hw : w ≠ 0) (huw : dot u w = 0)
    (hdu : dot d u = 0) (hdw : dot d w = 0) : d = 0 := by
  have hww := fsru_dot_pos hw
  have huu := fsru_dot_pos hu
  have hx : d.ofLp 0 * u.ofLp 1 = d.ofLp 1 * u.ofLp 0 := by
    have h : dot w w * (d.ofLp 0 * u.ofLp 1 - d.ofLp 1 * u.ofLp 0) = 0 := by
      unfold dot at huw hdw ⊢
      linear_combination (w.ofLp 1 * d.ofLp 0 - w.ofLp 0 * d.ofLp 1) * huw +
        (w.ofLp 0 * u.ofLp 1 - w.ofLp 1 * u.ofLp 0) * hdw
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  have e : dot d u * dot d u + (d.ofLp 0 * u.ofLp 1 - d.ofLp 1 * u.ofLp 0) ^ 2 =
      dot d d * dot u u := by
    unfold dot; ring
  rw [hx, sub_self, hdu] at e
  have hdd : dot d d = 0 := by
    have : dot d d * dot u u = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  unfold dot at hdd
  have h0 : d.ofLp 0 = 0 := by nlinarith [sq_nonneg (d.ofLp 0), sq_nonneg (d.ofLp 1)]
  have h1 : d.ofLp 1 = 0 := by nlinarith [sq_nonneg (d.ofLp 0), sq_nonneg (d.ofLp 1)]
  exact mlg_pt_ext (by simp [h0]) (by simp [h1])

/-- Two vectors perpendicular to `w ≠ 0` with equal length are equal or opposite. -/
theorem fsru_pm {a b w : P} (hw : w ≠ 0) (ha : dot w a = 0) (hb : dot w b = 0)
    (hn : dot a a = dot b b) : a = b ∨ a = -b := by
  have hww := fsru_dot_pos hw
  have hx : a.ofLp 0 * b.ofLp 1 = a.ofLp 1 * b.ofLp 0 := by
    have h : dot w w * (a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0) = 0 := by
      unfold dot at ha hb ⊢
      linear_combination (w.ofLp 1 * a.ofLp 0 - w.ofLp 0 * a.ofLp 1) * hb +
        (w.ofLp 0 * b.ofLp 1 - w.ofLp 1 * b.ofLp 0) * ha
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  have e : dot a b * dot a b + (a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0) ^ 2 =
      dot a a * dot b b := by
    unfold dot; ring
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
    · simp only [PiLp.neg_apply]; linarith
    · simp only [PiLp.neg_apply]; linarith

/-- Let `T = E ∪ {x, x*}` be Valid with every point on the SEC, `|E| = 3`, `x*` the antipode of `x` about the centre, both `x, x*` outside `E`, and `x`, `x*` with equal analogy class (`mu`). Then some `e ∈ E` has `x - c` perpendicular to `e - c`, and `E` is invariant under the reflection in the line through `c` in direction `e - c`. Proof: an isometry of `T` fixing the centre swaps `x` and `x*`, maps `E` to itself and flips the sign of `(z - c)·(x - c)`; since `|E|` is odd some `e` is perpendicular, and the isometry is that reflection. -/
theorem fsru_perp_axis {T E : Finset P} {x : P} (hT : IsValid T)
    (hon : ∀ z ∈ T, OnSEC T z) (hE3 : E.card = 3)
    (hTE : T = E ∪ {x, center T - (x - center T)}) (hxE : x ∉ E)
    (hx'E : center T - (x - center T) ∉ E)
    (hmu : mu T x = mu T (center T - (x - center T))) :
    ∃ e ∈ E, dot (x - center T) (e - center T) = 0 ∧
      E.image (reflect (center T) (e - center T)) = E := by
  have hρ := ft_radius_pos hT
  have hxT : x ∈ T := by
    have h : x ∈ E ∪ {x, center T - (x - center T)} := by simp
    rwa [← hTE] at h
  have hx'T : center T - (x - center T) ∈ T := by
    have h : center T - (x - center T) ∈ E ∪ {x, center T - (x - center T)} := by simp
    rwa [← hTE] at h
  have hTne : T.Nonempty := ⟨x, hxT⟩
  have hET : ∀ z ∈ E, z ∈ T := fun z hz => by
    have h : z ∈ E ∪ {x, center T - (x - center T)} := Finset.mem_union_left _ hz
    rwa [← hTE] at h
  obtain ⟨F, hFT, hFx⟩ := mlg_iso hT hon hxT hx'T hmu
  set c := center T with hc
  have hxc : x ≠ c := fc_sec_ne hρ (hon x hxT)
  have hu : x - c ≠ 0 := sub_ne_zero.2 hxc
  have hFc : F.toLocal c = c := by
    have := center_frame F hTne
    rw [hFT] at this
    exact this.symm
  have hs : F.scale = 1 := by
    have h1 := radius_frame F hTne
    rw [hFT] at h1
    have h2 : (F.scale - 1) * radius T = 0 := by rw [sub_mul, one_mul]; linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  have hdot : ∀ a b, dot (F.toLocal a - c) (F.toLocal b - c) = dot (a - c) (b - c) := by
    intro a b
    have := frame_dot F a c b c
    rw [hFc, hs, one_pow, one_mul] at this
    exact this
  have hFx' : F.toLocal (c - (x - c)) = x := by
    have h1 := toLocal_sub' F (c - (x - c)) c
    have h2 := toLocal_sub' F x c
    rw [show c - (x - c) - c = -(x - c) by abel, map_neg, ← h2, hFx, hFc] at h1
    calc F.toLocal (c - (x - c)) = (F.toLocal (c - (x - c)) - c) + c := by abel
      _ = x := by rw [h1]; abel
  have hinj := frame_injective F
  have hmapE : ∀ z ∈ E, F.toLocal z ∈ E := by
    intro z hz
    have h1 : F.toLocal z ∈ T := by rw [← hFT]; exact Finset.mem_image_of_mem _ (hET z hz)
    rw [hTE] at h1
    rcases Finset.mem_union.1 h1 with h1 | h1
    · exact h1
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1
      · rw [← hFx'] at h1
        exact hx'E (hinj h1 ▸ hz)
      · rw [← hFx] at h1
        exact hxE (hinj h1 ▸ hz)
  have himgE : E.image F.toLocal = E := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact hmapE z hz
    · rw [Finset.card_image_of_injective _ hinj]
  have hflip : ∀ z, dot (F.toLocal z - c) (x - c) = -dot (z - c) (x - c) := by
    intro z
    have := hdot z (c - (x - c))
    rw [hFx', show c - (x - c) - c = -(x - c) by abel, fsru_dot_neg] at this
    exact this
  -- the sign count
  let hh : P → ℝ := fun z => dot (z - c) (x - c)
  have hpn : (E.filter fun z => 0 < hh z).card ≤ (E.filter fun z => hh z < 0).card := by
    apply Finset.card_le_card_of_injOn F.toLocal
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      refine ⟨hmapE z hz.1, ?_⟩
      show dot (F.toLocal z - c) (x - c) < 0
      rw [hflip]
      have := hz.2
      simp only [hh] at this
      linarith
    · exact hinj.injOn
  have hnp : (E.filter fun z => hh z < 0).card ≤ (E.filter fun z => 0 < hh z).card := by
    apply Finset.card_le_card_of_injOn F.toLocal
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      refine ⟨hmapE z hz.1, ?_⟩
      show 0 < dot (F.toLocal z - c) (x - c)
      rw [hflip]
      have := hz.2
      simp only [hh] at this
      linarith
    · exact hinj.injOn
  have c1 := Finset.card_filter_add_card_filter_not (s := E) (fun z => 0 < hh z)
  have c2 := Finset.card_filter_add_card_filter_not
    (s := E.filter fun z => ¬ 0 < hh z) (fun z => hh z < 0)
  rw [Finset.filter_filter, Finset.filter_filter] at c2
  have e1 : (E.filter fun z => ¬ 0 < hh z ∧ hh z < 0) = E.filter fun z => hh z < 0 :=
    Finset.filter_congr (fun z _ => ⟨fun h' => h'.2, fun h' => ⟨by linarith, h'⟩⟩)
  have e2 : (E.filter fun z => ¬ 0 < hh z ∧ ¬ hh z < 0) = E.filter fun z => hh z = 0 :=
    Finset.filter_congr (fun z _ => ⟨fun h' => by linarith [not_lt.1 h'.1, not_lt.1 h'.2],
      fun h' => ⟨by linarith, by linarith⟩⟩)
  rw [e1, e2] at c2
  set Z := E.filter fun z => hh z = 0 with hZ
  have hZodd : Z.card = 1 ∨ Z.card = 3 := by omega
  obtain ⟨e, heZ⟩ : Z.Nonempty := Finset.card_pos.1 (by omega)
  have heE : e ∈ E := (Finset.mem_filter.1 heZ).1
  have he0 : hh e = 0 := (Finset.mem_filter.1 heZ).2
  have hdist : ∀ z ∈ E, dot (z - c) (z - c) = radius T ^ 2 := by
    intro z hz
    rw [← mlg_norm_sq, ← dist_eq_norm, show dist z c = radius T from hon z (hET z hz)]
  have hZpm : ∀ z ∈ Z, z - c = e - c ∨ z - c = -(e - c) := by
    intro z hz
    have hz0 : hh z = 0 := (Finset.mem_filter.1 hz).2
    refine fsru_pm hu ?_ ?_ ((hdist z (Finset.mem_filter.1 hz).1).trans (hdist e heE).symm)
    · rw [fsru_dot_comm]; exact hz0
    · rw [fsru_dot_comm]; exact he0
  have hFeZ : F.toLocal e ∈ Z := by
    rw [hZ, Finset.mem_filter]
    refine ⟨hmapE e heE, ?_⟩
    show dot (F.toLocal e - c) (x - c) = 0
    rw [hflip]
    have : dot (e - c) (x - c) = 0 := he0
    rw [this, neg_zero]
  have hFe : F.toLocal e = e := by
    by_contra hne
    have hneg : F.toLocal e - c = -(e - c) := by
      rcases hZpm _ hFeZ with h | h
      · exact absurd (sub_left_injective h) hne
      · exact h
    have hc3 : Z.card = 3 := by
      rcases hZodd with h | h
      · exfalso
        have := Finset.card_le_one.1 (le_of_eq h) _ hFeZ _ heZ
        exact hne this
      · exact h
    have hcard : ((Z.erase e).erase (F.toLocal e)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hFeZ⟩),
        Finset.card_erase_of_mem heZ, hc3]
    obtain ⟨d, hd⟩ : ((Z.erase e).erase (F.toLocal e)).Nonempty :=
      Finset.card_pos.1 (by omega)
    have hd1 := Finset.ne_of_mem_erase hd
    have hd2 := Finset.mem_erase.1 (Finset.mem_of_mem_erase hd)
    rcases hZpm d hd2.2 with h | h
    · exact hd2.1 (sub_left_injective h)
    · exact hd1 (sub_left_injective (h.trans hneg.symm))
  have hw : e - c ≠ 0 := sub_ne_zero.2 (fc_sec_ne hρ (hon e (hET e heE)))
  have hww := fsru_dot_pos hw
  have hwu : dot (e - c) (x - c) = 0 := he0
  have hFref : ∀ z, F.toLocal z = reflect c (e - c) z := by
    intro z
    have hr0 : reflect c (e - c) z - c =
        (2 * dot (z - c) (e - c) / dot (e - c) (e - c)) • (e - c) - (z - c) := by
      unfold reflect; abel
    have hk : 2 * dot (z - c) (e - c) / dot (e - c) (e - c) * dot (e - c) (e - c) =
        2 * dot (z - c) (e - c) := by field_simp
    have hd := fsru_zero (d := (F.toLocal z - c) - (reflect c (e - c) z - c)) hu hw
      (by rw [fsru_dot_comm]; exact hwu)
      (by rw [fsru_dot_sub, hflip, hr0, fsru_dot_smul_sub, hwu]; ring)
      (by
        have h1 := hdot z e
        rw [hFe] at h1
        rw [fsru_dot_sub, h1, hr0, fsru_dot_smul_sub, hk]; ring)
    have := sub_eq_zero.1 hd
    calc F.toLocal z = (F.toLocal z - c) + c := by abel
      _ = reflect c (e - c) z := by rw [this]; abel
  refine ⟨e, heE, by rw [fsru_dot_comm]; exact hwu, ?_⟩
  calc E.image (reflect c (e - c)) = E.image F.toLocal :=
        Finset.image_congr (by intro z _; exact (hFref z).symm)
    _ = E := himgE


/-- Two vectors with zero cross product and equal length are equal or opposite. -/
theorem fsru_pm0 {a b : P} (hx : a.ofLp 0 * b.ofLp 1 = a.ofLp 1 * b.ofLp 0)
    (hn : dot a a = dot b b) : a = b ∨ a = -b := by
  rcases lt_or_eq_of_le (show 0 ≤ dot b b by unfold dot; nlinarith) with hb | hb
  · 
    -- the perpendicular of `b`
    obtain ⟨w, hw0, hw1⟩ : ∃ w : P, w.ofLp 0 = -b.ofLp 1 ∧ w.ofLp 1 = b.ofLp 0 :=
      ⟨WithLp.toLp 2 ![-b.ofLp 1, b.ofLp 0], by simp, by simp⟩
    have hw : w ≠ 0 := by
      intro h
      have h1 : dot w w = dot b b := by unfold dot; rw [hw0, hw1]; ring
      have h2 : dot (0 : P) (0 : P) = 0 := by simp [dot]
      rw [h, h2] at h1
      linarith
    exact fsru_pm hw (by unfold dot; rw [hw0, hw1]; linarith)
      (by unfold dot; rw [hw0, hw1]; ring) hn
  · have ha : a = 0 := by
      have h1 : dot a a = 0 := by rw [hn, ← hb]
      unfold dot at h1
      have h0 : a.ofLp 0 = 0 := by nlinarith [sq_nonneg (a.ofLp 0), sq_nonneg (a.ofLp 1)]
      have h1' : a.ofLp 1 = 0 := by nlinarith [sq_nonneg (a.ofLp 0), sq_nonneg (a.ofLp 1)]
      exact mlg_pt_ext (by simp [h0]) (by simp [h1'])
    have hb' : b = 0 := by
      have h1 : dot b b = 0 := hb.symm
      unfold dot at h1
      have h0 : b.ofLp 0 = 0 := by nlinarith [sq_nonneg (b.ofLp 0), sq_nonneg (b.ofLp 1)]
      have h1' : b.ofLp 1 = 0 := by nlinarith [sq_nonneg (b.ofLp 0), sq_nonneg (b.ofLp 1)]
      exact mlg_pt_ext (by simp [h0]) (by simp [h1'])
    left; rw [ha, hb']

/-- A fixed point of the reflection lies on its line. -/
theorem fsru_fix {c v y : P} (h : reflect c v y = y) : cross v (y - c) = 0 := by
  have h0 := congrArg (fun p : P => p.ofLp 0) h
  have h1 := congrArg (fun p : P => p.ofLp 1) h
  simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  unfold cross
  simp only [PiLp.sub_apply]
  linear_combination (v.ofLp 1 / 2) * h0 - (v.ofLp 0 / 2) * h1

/-- On the circle, a fixed point of the reflection in the line of `e - c` is `e` or its antipode. -/
theorem fsru_fix_pm {c e z : P} {ρ : ℝ} (he : dist e c = ρ) (hz : dist z c = ρ)
    (h : reflect c (e - c) z = z) : z = e ∨ z - c = -(e - c) := by
  have hx := fsru_fix h
  unfold cross at hx
  have hn : dot (z - c) (z - c) = dot (e - c) (e - c) := by
    rw [← mlg_norm_sq, ← mlg_norm_sq, ← dist_eq_norm, ← dist_eq_norm, he, hz]
  rcases fsru_pm0 (a := z - c) (b := e - c) (by linarith) hn with h | h
  · exact Or.inl (sub_left_injective h)
  · exact Or.inr h

/-- For `e ≠ c`, the reflection in the line through `c` with direction `e - c` fixes `e`. -/
theorem fsru_refl_self {c e : P} (he : e ≠ c) : reflect c (e - c) e = e := by
  have hw := fsru_dot_pos (sub_ne_zero.2 he)
  have : reflect c (e - c) e - c = e - c := by
    unfold reflect
    rw [show 2 * dot (e - c) (e - c) / dot (e - c) (e - c) = 2 by field_simp]
    rw [two_smul]; abel
  calc reflect c (e - c) e = (reflect c (e - c) e - c) + c := by abel
    _ = e := by rw [this]; abel

/-- Three points, symmetric in the line through `e`: the reflection swaps the other two. -/
theorem fsru_swap {E : Finset P} {c e e' f : P} {ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ z ∈ E, dist z c = ρ) (he : e ∈ E) (he' : e' ∈ E) (hf : f ∈ E)
    (hee : e ≠ e') (hfe : f ≠ e) (hfe' : f ≠ e')
    (hthird : ∀ z ∈ E, z ≠ e → z ≠ e' → z = f)
    (hsym : E.image (reflect c (e - c)) = E) : reflect c (e - c) e' = f := by
  have hinj : Set.InjOn (reflect c (e - c)) E := by
    rw [← Finset.card_image_iff, hsym]
  have hec : e ≠ c := by
    intro h; have := hE e he; rw [h, dist_self] at this; linarith
  have hσe := fsru_refl_self hec
  have hmem : ∀ z ∈ E, reflect c (e - c) z ∈ E := fun z hz => by
    rw [← hsym]; exact Finset.mem_image_of_mem _ hz
  have hne_e : ∀ z ∈ E, z ≠ e → reflect c (e - c) z ≠ e := by
    intro z hz hze h
    exact hze (hinj hz he (h.trans hσe.symm))
  apply hthird _ (hmem e' he') (hne_e e' he' (Ne.symm hee))
  intro hfix
  rcases fsru_fix_pm (hE e he) (hE e' he') hfix with h | h
  · exact hee h.symm
  · have hσf : reflect c (e - c) f = f := by
      apply hthird _ (hmem f hf) (hne_e f hf hfe)
      intro h2
      exact hfe' (hinj hf he' (h2.trans hfix.symm))
    rcases fsru_fix_pm (hE e he) (hE f hf) hσf with h2 | h2
    · exact hfe h2
    · exact hfe' (sub_left_injective (h2.trans h.symm))

/-- On `[0, π]` cosine is strictly decreasing: if `cos s < cos t` for `s, t ∈ [0, π]` then `t < s`. -/
theorem fsru_cos_lt {s t : ℝ} (hs0 : 0 ≤ s) (_hs : s ≤ Real.pi) (_ht0 : 0 ≤ t) (ht : t ≤ Real.pi)
    (h : Real.cos s < Real.cos t) : t < s := by
  by_contra hle
  have := Real.cos_le_cos_of_nonneg_of_le_pi hs0 ht (not_lt.1 hle)
  linarith

theorem fsru_cos_lt' {s t : ℝ} (hs0 : Real.pi ≤ s) (hs : s ≤ 2 * Real.pi) (ht0 : Real.pi ≤ t)
    (ht : t ≤ 2 * Real.pi) (h : Real.cos s < Real.cos t) : s < t := by
  have e1 := Real.cos_two_pi_sub s
  have e2 := Real.cos_two_pi_sub t
  have := fsru_cos_lt (s := 2 * Real.pi - s) (t := 2 * Real.pi - t) (by linarith) (by linarith)
    (by linarith) (by linarith) (by rw [e1, e2]; exact h)
  linarith

/-- If `u ∈ [0, 2π)` and `sin u > 0` then `u < π`. -/
theorem fsru_sin_pos {u : ℝ} (_h0 : 0 ≤ u) (h2 : u < 2 * Real.pi) (h : 0 < Real.sin u) :
    u < Real.pi := by
  by_contra hle
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := u - Real.pi) (by linarith [not_lt.1 hle])
    (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

/-- If `0 ≤ u` and `sin u < 0` then `π < u`. -/
theorem fsru_sin_neg {u : ℝ} (h0 : 0 ≤ u) (h : Real.sin u < 0) : Real.pi < u := by
  by_contra hle
  have := Real.sin_nonneg_of_nonneg_of_le_pi h0 (not_lt.1 hle)
  linarith

/-- The angular core: a point at a right angle from `e` and a point beyond the two other
vertices of the equilateral triangle are separated by one of those vertices. -/
theorem fsru_real {Z W U L : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z < 2 * Real.pi) (hW0 : 0 ≤ W)
    (hW : W < 2 * Real.pi) (hU0 : 0 ≤ U) (hU : U < 2 * Real.pi) (hL0 : 0 ≤ L)
    (hL : L < 2 * Real.pi) (hcZ : Real.cos Z = 0) (hcW : Real.cos W < -1 / 2)
    (hcU : Real.cos U = -1 / 2) (hsU : 0 < Real.sin U) (hcL : Real.cos L = -1 / 2)
    (hsL : Real.sin L < 0) :
    U ∈ Set.Icc (min Z W) (max Z W) ∨ L ∈ Set.Icc (min Z W) (max Z W) := by
  have hpi := Real.pi_pos
  have hUpi := fsru_sin_pos hU0 hU hsU
  have hLpi := fsru_sin_neg hL0 hsL
  rcases le_or_gt Z Real.pi with hZpi | hZpi
  · left
    have hZU : Z < U := fsru_cos_lt hU0 hUpi.le hZ0 hZpi (by rw [hcU, hcZ]; norm_num)
    rcases le_or_gt W Real.pi with hWpi | hWpi
    · have hUW : U < W := fsru_cos_lt hW0 hWpi hU0 hUpi.le (by rw [hcU]; exact hcW)
      exact ⟨min_le_left _ _ |>.trans hZU.le, le_max_of_le_right hUW.le⟩
    · exact ⟨min_le_left _ _ |>.trans hZU.le, le_max_of_le_right (by linarith)⟩
  · right
    have hLZ : L < Z := fsru_cos_lt' hLpi.le hL.le hZpi.le hZ.le (by rw [hcL, hcZ]; norm_num)
    rcases le_or_gt Real.pi W with hWpi | hWpi
    · have hWL : W < L := fsru_cos_lt' hWpi hW.le hLpi.le hL.le (by rw [hcL]; exact hcW)
      exact ⟨min_le_right _ _ |>.trans hWL.le, le_max_of_le_left hLZ.le⟩
    · exact ⟨min_le_right _ _ |>.trans (by linarith), le_max_of_le_left hLZ.le⟩

/-- `cos` and `sin` of the clockwise angle from `e`, on the circle `(c, ρ)`. -/
theorem fsru_trig {c e z : P} {ρ : ℝ} (hρ : 0 < ρ) (he : dist e c = ρ) (hz : dist z c = ρ) :
    Real.cos (cw c e z) * (ρ * ρ) = dot (e - c) (z - c) ∧
      Real.sin (cw c e z) * (ρ * ρ) = -cross (e - c) (z - c) := by
  have hec : e ≠ c := by intro h; rw [h, dist_self] at he; linarith
  have hzc : z ≠ c := by intro h; rw [h, dist_self] at hz; linarith
  have h1 := mlg_cos_cw hec hzc
  have h2 := ft_sin_cw hec hzc
  rw [mlg_cplx_norm, mlg_cplx_norm, ← dist_eq_norm, ← dist_eq_norm, he, hz] at h1 h2
  exact ⟨h1, h2⟩

/-- Contradiction: let `E` be three points of the circle `(c, ρ)` with two distinct points `e, e'` each a point of a symmetry axis of `E` (reflection invariance of `E`), and let `x, y` on the circle be perpendicular to `e - c`, resp. `e' - c`. If `x, y` lie in the same sector of `E` and their antipodes also lie in the same sector, then `False`. Proof: `E` is equilateral, and one of `y, y*` lies in the sector opposite `e` while neither `x` nor `x*` does. -/
theorem fsru_two_axes_false {E : Finset P} {c x y e e' : P} {ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ z ∈ E, dist z c = ρ) (hE3 : E.card = 3) (he : e ∈ E) (he' : e' ∈ E)
    (hee : e ≠ e') (hsym : E.image (reflect c (e - c)) = E)
    (hsym' : E.image (reflect c (e' - c)) = E) (hx : dist x c = ρ) (hy : dist y c = ρ)
    (hxe : dot (x - c) (e - c) = 0) (hye : dot (y - c) (e' - c) = 0)
    (hxy : SameSector c E x y) (hxy' : SameSector c E (c - (x - c)) (c - (y - c))) :
    False := by
  have hρ2 : 0 < ρ * ρ := mul_pos hρ hρ
  have hn : ∀ z, dist z c = ρ → dot (z - c) (z - c) = ρ * ρ := by
    intro z hz; rw [← mlg_norm_sq, ← dist_eq_norm, hz, sq]
  -- the third point
  have hc1 : ((E.erase e).erase e').card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hee, he'⟩),
      Finset.card_erase_of_mem he, hE3]
  obtain ⟨f, hf1⟩ := Finset.card_eq_one.1 hc1
  have hfm : f ∈ (E.erase e).erase e' := by rw [hf1]; exact Finset.mem_singleton_self f
  have hfe' := Finset.ne_of_mem_erase hfm
  have hfe := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hfm)
  have hf := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hfm)
  have hthird : ∀ z ∈ E, z ≠ e → z ≠ e' → z = f := by
    intro z hz h1 h2
    have : z ∈ (E.erase e).erase e' := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hz⟩⟩
    rw [hf1] at this
    exact Finset.mem_singleton.1 this
  have hthird' : ∀ z ∈ E, z ≠ e' → z ≠ e → z = f := fun z hz h1 h2 => hthird z hz h2 h1
  have hs1 := fsru_swap hρ hE he he' hf hee hfe hfe' hthird hsym
  have hs2 := fsru_swap hρ hE he' he hf (Ne.symm hee) hfe' hfe hthird' hsym'
  -- coordinates
  have hna := hn e (hE e he)
  have hnb := hn e' (hE e' he')
  have k1 : f - c = (2 * dot (e' - c) (e - c) / dot (e - c) (e - c)) • (e - c) - (e' - c) := by
    rw [← hs1]; unfold reflect; abel
  have k2 : f - c = (2 * dot (e - c) (e' - c) / dot (e' - c) (e' - c)) • (e' - c) - (e - c) := by
    rw [← hs2]; unfold reflect; abel
  rw [hna, fsru_dot_comm] at k1
  rw [hnb] at k2
  set t := 2 * dot (e - c) (e' - c) / (ρ * ρ) with ht
  have a0 := congrArg (fun p : P => p.ofLp 0) (k1.symm.trans k2)
  have a1 := congrArg (fun p : P => p.ofLp 1) (k1.symm.trans k2)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at a0 a1
  have ht1 : t = -1 := by
    by_contra htne
    have htne' : t + 1 ≠ 0 := fun h => htne (by linarith)
    apply hee
    have q0 : (t + 1) * (e.ofLp 0 - e'.ofLp 0) = 0 := by linear_combination a0
    have q1 : (t + 1) * (e.ofLp 1 - e'.ofLp 1) = 0 := by linear_combination a1
    have r0 := (mul_eq_zero.1 q0).resolve_left htne'
    have r1 := (mul_eq_zero.1 q1).resolve_left htne'
    exact mlg_pt_ext (by linarith) (by linarith)
  have hab : dot (e - c) (e' - c) = -(ρ * ρ) / 2 := by
    have : 2 * dot (e - c) (e' - c) / (ρ * ρ) * (ρ * ρ) = -1 * (ρ * ρ) := by rw [← ht, ht1]
    field_simp at this
    linarith
  -- the vertex `f`
  have g0 : (f - c).ofLp 0 = -(e - c).ofLp 0 - (e' - c).ofLp 0 := by
    have := congrArg (fun p : P => p.ofLp 0) k1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ht1] at this ⊢
    linarith
  have g1 : (f - c).ofLp 1 = -(e - c).ofLp 1 - (e' - c).ofLp 1 := by
    have := congrArg (fun p : P => p.ofLp 1) k1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ht1] at this ⊢
    linarith
  have hag : dot (e - c) (f - c) = -(ρ * ρ) / 2 := by
    have : dot (e - c) (f - c) = -dot (e - c) (e - c) - dot (e - c) (e' - c) := by
      unfold dot; rw [g0, g1]; ring
    rw [this, hna, hab]; ring
  have hcg : cross (e - c) (f - c) = -cross (e - c) (e' - c) := by
    unfold cross; rw [g0, g1]; ring
  have hcross : cross (e - c) (e' - c) ^ 2 = 3 / 4 * ((ρ * ρ) * (ρ * ρ)) := by
    have : dot (e - c) (e' - c) ^ 2 + cross (e - c) (e' - c) ^ 2 =
        dot (e - c) (e - c) * dot (e' - c) (e' - c) := by unfold dot cross; ring
    rw [hna, hnb, hab] at this
    linarith
  -- the point `y` or its antipode lies beyond `e'` and `f`
  have hyq : dot (e - c) (y - c) ^ 2 = 3 / 4 * ((ρ * ρ) * (ρ * ρ)) := by
    have i1 : dot (e' - c) (e' - c) * dot (e - c) (y - c) =
        -(cross (e' - c) (y - c)) * cross (e - c) (e' - c) := by
      unfold dot at hye
      unfold dot cross
      linear_combination ((e - c).ofLp 0 * (e' - c).ofLp 0 + (e - c).ofLp 1 * (e' - c).ofLp 1) * hye
    have i2 : cross (e' - c) (y - c) ^ 2 = dot (e' - c) (e' - c) * dot (y - c) (y - c) := by
      have : dot (e' - c) (y - c) ^ 2 + cross (e' - c) (y - c) ^ 2 =
          dot (e' - c) (e' - c) * dot (y - c) (y - c) := by unfold dot cross; ring
      rw [fsru_dot_comm, hye] at this
      linarith
    rw [hnb] at i1 i2
    rw [hn y hy] at i2
    have i3 : (ρ * ρ) ^ 2 * dot (e - c) (y - c) ^ 2 =
        (ρ * ρ) ^ 2 * (3 / 4 * ((ρ * ρ) * (ρ * ρ))) := by
      have := congrArg (fun r : ℝ => r ^ 2) i1
      linear_combination this + cross (e - c) (e' - c) ^ 2 * i2 + (ρ * ρ) * (ρ * ρ) * hcross
    have hp : (ρ * ρ) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hp i3
  have hρe := hE e he
  have hρe' := hE e' he'
  have hρf := hE f hf
  have hx' : dist (c - (x - c)) c = ρ := by
    rw [dist_eq_norm, show c - (x - c) - c = -(x - c) by abel, norm_neg, ← dist_eq_norm, hx]
  have hy' : dist (c - (y - c)) c = ρ := by
    rw [dist_eq_norm, show c - (y - c) - c = -(y - c) by abel, norm_neg, ← dist_eq_norm, hy]
  -- the two vertices other than `e`, one on each side
  obtain ⟨u, hu, l, hl, hcu, hsu, hcl, hsl⟩ : ∃ u ∈ E, ∃ l ∈ E,
      Real.cos (cw c e u) = -1 / 2 ∧ 0 < Real.sin (cw c e u) ∧
      Real.cos (cw c e l) = -1 / 2 ∧ Real.sin (cw c e l) < 0 := by
    obtain ⟨c1, s1⟩ := fsru_trig hρ hρe hρe'
    obtain ⟨c2, s2⟩ := fsru_trig hρ hρe hρf
    rw [hab] at c1
    rw [hag] at c2
    rw [hcg] at s2
    have cu : Real.cos (cw c e e') = -1 / 2 := by
      have h3 : (Real.cos (cw c e e') + 1 / 2) * (ρ * ρ) = 0 := by linarith
      have := (mul_eq_zero.1 h3).resolve_right hρ2.ne'
      linarith
    have cf : Real.cos (cw c e f) = -1 / 2 := by
      have h3 : (Real.cos (cw c e f) + 1 / 2) * (ρ * ρ) = 0 := by linarith
      have := (mul_eq_zero.1 h3).resolve_right hρ2.ne'
      linarith
    have hne : cross (e - c) (e' - c) ≠ 0 := by
      intro h0
      rw [h0] at hcross
      have : 0 < (ρ * ρ) * (ρ * ρ) := by positivity
      norm_num at hcross
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨e', he', f, hf, cu, ?_, cf, ?_⟩
      · by_contra hle
        have := mul_le_mul_of_nonneg_right (not_lt.1 hle) hρ2.le
        linarith
      · by_contra hle
        have := mul_le_mul_of_nonneg_right (not_lt.1 hle) hρ2.le
        linarith
    · refine ⟨f, hf, e', he', cf, ?_, cu, ?_⟩
      · by_contra hle
        have := mul_le_mul_of_nonneg_right (not_lt.1 hle) hρ2.le
        linarith
      · by_contra hle
        have := mul_le_mul_of_nonneg_right (not_lt.1 hle) hρ2.le
        linarith
  -- the separation
  have hsep : ∀ z w : P, dist z c = ρ → dist w c = ρ → dot (e - c) (z - c) = 0 →
      dot (e - c) (w - c) < -(ρ * ρ) / 2 → ¬ SameSector c E z w := by
    intro z w hz hw hz0 hw0 hS
    rw [mht_sector_iff he] at hS
    obtain ⟨cz, -⟩ := fsru_trig hρ hρe hz
    obtain ⟨cw', -⟩ := fsru_trig hρ hρe hw
    have hcz : Real.cos (cw c e z) = 0 := by
      rw [hz0] at cz
      rcases mul_eq_zero.1 cz with h | h
      · exact h
      · linarith
    have hcw : Real.cos (cw c e w) < -1 / 2 := by
      by_contra hle
      have := mul_le_mul_of_nonneg_right (not_lt.1 hle) hρ2.le
      linarith
    rcases fsru_real (fc_cw_mem c e z).1 (fc_cw_mem c e z).2 (fc_cw_mem c e w).1
        (fc_cw_mem c e w).2 (fc_cw_mem c e u).1 (fc_cw_mem c e u).2 (fc_cw_mem c e l).1
        (fc_cw_mem c e l).2 hcz hcw hcu hsu hcl hsl with h | h
    · exact hS u hu h
    · exact hS l hl h
  have hxe' : dot (e - c) (x - c) = 0 := by rw [fsru_dot_comm]; exact hxe
  have hxe'' : dot (e - c) (c - (x - c) - c) = 0 := by
    rw [show c - (x - c) - c = -(x - c) by abel, fsru_dot_neg, hxe', neg_zero]
  have hyneg : dot (e - c) (c - (y - c) - c) = -dot (e - c) (y - c) := by
    rw [show c - (y - c) - c = -(y - c) by abel, fsru_dot_neg]
  have hRR : 0 < (ρ * ρ) * (ρ * ρ) := by positivity
  have hsq : dot (e - c) (y - c) * dot (e - c) (y - c) = 3 / 4 * ((ρ * ρ) * (ρ * ρ)) := by
    rw [← hyq]; ring
  rcases lt_or_ge (dot (e - c) (y - c)) 0 with hneg | hpos
  · refine hsep x y hx hy hxe' ?_ hxy
    by_contra hle
    have h1 := not_lt.1 hle
    have h2 := mul_le_mul_of_nonpos_right h1 hneg.le
    have h3 := mul_le_mul_of_nonneg_left (show -dot (e - c) (y - c) ≤ ρ * ρ / 2 by linarith)
      (show (0 : ℝ) ≤ ρ * ρ / 2 by positivity)
    nlinarith
  · refine hsep _ _ hx' hy' hxe'' ?_ hxy'
    rw [hyneg]
    by_contra hle
    have h1 := not_lt.1 hle
    have h2 := mul_le_mul_of_nonneg_right (show dot (e - c) (y - c) ≤ ρ * ρ / 2 by linarith) hpos
    have h3 := mul_le_mul_of_nonneg_left (show dot (e - c) (y - c) ≤ ρ * ρ / 2 by linarith)
      (show (0 : ℝ) ≤ ρ * ρ / 2 by positivity)
    linarith

/-- A two-point set of antipodal points of `SEC(M)`. -/
theorem fsru_pair {M R : Finset P} (hc : R.card = 2)
    (ha : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Antipodal M x y) :
    ∃ x, OnSEC M x ∧ R = {x, center M - (x - center M)} ∧
      x ≠ center M - (x - center M) := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hc
  obtain ⟨h1, -, h3⟩ := ha x (by simp) y (by simp) hxy
  have hy : y = center M - (x - center M) := by
    have h4 : y - center M = -(x - center M) := by rw [h3, neg_neg]
    calc y = (y - center M) + center M := by abel
      _ = center M - (x - center M) := by rw [h4]; abel
  exact ⟨x, h1, by rw [hy], hy ▸ hxy⟩

/-- Flocchini2017Uniform, Thm 5.4.3, pp. 74–75. Five robots, symmetric configuration `A → B` along a valid chain link with common axis `v`, under the Bi finish guard: for `M` the middle configuration, any two relocations `R₁, R₂` of the two internal points that are antipodal pairs on the SEC and analogy classes of `E(M) ∪ R` are equal. The antipodal relocation is unique. -/
theorem five_sym_finish_reloc_unique {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) :
    let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
    ∀ R₁ R₂ : Finset P,
      (IsRelocation M R₁ ∧ R₁.card = 2 ∧ (∀ x ∈ R₁, ∀ y ∈ R₁, x ≠ y → Antipodal M x y) ∧
        IsAnalogyClass (extPts M ∪ R₁) R₁) →
      (IsRelocation M R₂ ∧ R₂.card = 2 ∧ (∀ x ∈ R₂, ∀ y ∈ R₂, x ≠ y → Antipodal M x y) ∧
        IsAnalogyClass (extPts M ∪ R₂) R₂) →
      R₁ = R₂ := by
  intro M R₁ R₂ h₁ h₂
  obtain ⟨hM5, hMv, -, -⟩ : M.card = 5 ∧ IsValid M ∧ center M = center A ∧
      radius M = radius A := five_sym_finish_middle h hvA hvB hguard
  have hρ := ft_radius_pos hMv
  obtain ⟨f₁, hf₁, hR₁⟩ := h₁.1
  obtain ⟨f₂, hf₂, hR₂⟩ := h₂.1
  have hI2 : (intPts M).card = 2 := by
    rw [← h₁.2.1, hR₁, Finset.card_image_of_injOn hf₁.1]
  have hE3 : (extPts M).card = 3 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := M) (fun x => OnSEC M x)
    have h2 : (extPts M).card + (intPts M).card = M.card := by
      unfold extPts intPts
      convert h1
    omega
  obtain ⟨e0, he0⟩ : (extPts M).Nonempty := Finset.card_pos.1 (by omega)
  have hEd : ∀ z ∈ extPts M, dist z (center M) = radius M := fun z hz => (fc_ext_mem hz).2
  -- each antipodal analogous relocation is perpendicular to a symmetry point of `E(M)`
  have key : ∀ R : Finset P, (IsRelocation M R ∧ R.card = 2 ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Antipodal M x y) ∧ IsAnalogyClass (extPts M ∪ R) R) →
      ∃ x e, OnSEC M x ∧ R = {x, center M - (x - center M)} ∧
        x ≠ center M - (x - center M) ∧ e ∈ extPts M ∧
        dot (x - center M) (e - center M) = 0 ∧
        (extPts M).image (reflect (center M) (e - center M)) = extPts M := by
    rintro R ⟨hrel, hcard, hanti, hcl⟩
    obtain ⟨x, hxOn, hRx, hxx⟩ := fsru_pair hcard hanti
    obtain ⟨hTv, hTon⟩ := std_relocation_valid hMv hrel
    obtain ⟨f, hf, hRf⟩ := hrel
    have hcT : center (extPts M ∪ R) = center M :=
      (ft_center_radius (ft_valid_nonempty hMv) Finset.subset_union_left (by
        rw [hRf]; exact fc_union_onSEC hf)).1
    have hxR : x ∈ R := by rw [hRx]; simp
    have hx'R : center M - (x - center M) ∈ R := by rw [hRx]; simp
    have hnotE : ∀ y ∈ R, y ∉ extPts M := by
      intro y hy
      rw [hRf] at hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact mht_not_mem (hf.2 i hi).2
    obtain ⟨z, -, hRz⟩ := hcl
    have hmux : mu (extPts M ∪ R) x = mu (extPts M ∪ R) z := by
      have := hRz ▸ hxR
      exact (Finset.mem_filter.1 this).2
    have hmux' : mu (extPts M ∪ R) (center M - (x - center M)) = mu (extPts M ∪ R) z := by
      have := hRz ▸ hx'R
      exact (Finset.mem_filter.1 this).2
    obtain ⟨e, he, hdot, hsym⟩ := fsru_perp_axis (x := x) hTv hTon hE3
      (by rw [hcT, ← hRx]) (hnotE x hxR) (by rw [hcT]; exact hnotE _ hx'R)
      (by rw [hcT, hmux, hmux'])
    rw [hcT] at hdot hsym
    exact ⟨x, e, hxOn, hRx, hxx, he, hdot, hsym⟩
  obtain ⟨x, e₁, hxOn, hR₁x, hxx, he₁, hxe, hs₁⟩ := key R₁ h₁
  obtain ⟨y, e₂, hyOn, hR₂y, hyy, he₂, hye, hs₂⟩ := key R₂ h₂
  have hxd : dist x (center M) = radius M := hxOn
  have hyd : dist y (center M) = radius M := hyOn
  by_cases hee : e₁ = e₂
  · subst hee
    have hw : e₁ - center M ≠ 0 :=
      sub_ne_zero.2 (fc_sec_ne hρ (fc_ext_mem he₁).2)
    have hn : dot (y - center M) (y - center M) = dot (x - center M) (x - center M) := by
      rw [← mlg_norm_sq, ← mlg_norm_sq, ← dist_eq_norm, ← dist_eq_norm, hxd, hyd]
    rcases fsru_pm hw (by unfold dot at hye ⊢; linarith) (by unfold dot at hxe ⊢; linarith)
      hn with h | h
    · have : y = x := sub_left_injective h
      rw [hR₁x, hR₂y, this]
    · have hy' : y = center M - (x - center M) := by
        calc y = (y - center M) + center M := by abel
          _ = center M - (x - center M) := by rw [h]; abel
      have hx' : center M - (y - center M) = x := by rw [hy']; abel
      rw [hR₁x, hR₂y, hx', hy', Finset.pair_comm]
  · exfalso
    have hxR : x ∈ R₁ := by rw [hR₁x]; simp
    have hx'R : center M - (x - center M) ∈ R₁ := by rw [hR₁x]; simp
    rw [hR₁] at hxR hx'R
    obtain ⟨i, hi, hfi⟩ := Finset.mem_image.1 hxR
    obtain ⟨j, hj, hfj⟩ := Finset.mem_image.1 hx'R
    have hij : i ≠ j := by
      intro hij
      apply hxx
      rw [← hij, hfi] at hfj
      exact hfj
    have hsi : SameSector (center M) (extPts M) x (f₂ i) := by
      have := (hf₁.2 i hi).2
      rw [hfi] at this
      exact mht_trans he0 this (hf₂.2 i hi).2
    have hsj : SameSector (center M) (extPts M) (center M - (x - center M)) (f₂ j) := by
      have := (hf₁.2 j hj).2
      rw [hfj] at this
      exact mht_trans he0 this (hf₂.2 j hj).2
    have h2i : f₂ i ∈ R₂ := by rw [hR₂]; exact Finset.mem_image_of_mem f₂ hi
    have h2j : f₂ j ∈ R₂ := by rw [hR₂]; exact Finset.mem_image_of_mem f₂ hj
    have hne : f₂ i ≠ f₂ j := fun e => hij (hf₂.1 hi hj e)
    rw [hR₂y] at h2i h2j
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2i h2j
    have hE := hEd
    rcases h2i with h2i | h2i
    · have h2j' : f₂ j = center M - (y - center M) := by
        rcases h2j with h2j | h2j
        · exact absurd (h2i.trans h2j.symm) hne
        · exact h2j
      rw [h2i] at hsi
      rw [h2j'] at hsj
      exact fsru_two_axes_false hρ hE hE3 he₁ he₂ hee hs₁ hs₂ hxd hyd hxe hye hsi hsj
    · have h2j' : f₂ j = y := by
        rcases h2j with h2j | h2j
        · exact h2j
        · exact absurd (h2i.trans h2j.symm) hne
      rw [h2i] at hsi
      rw [h2j', show y = center M - ((center M - (y - center M)) - center M) by abel] at hsj
      have hy'd : dist (center M - (y - center M)) (center M) = radius M := by
        rw [dist_eq_norm, show center M - (y - center M) - center M = -(y - center M) by abel,
          norm_neg, ← dist_eq_norm, hyd]
      have hy'e : dot (center M - (y - center M) - center M) (e₂ - center M) = 0 := by
        rw [show center M - (y - center M) - center M = -(y - center M) by abel]
        unfold dot at hye ⊢
        simp only [PiLp.neg_apply]
        linarith
      exact fsru_two_axes_false hρ hE hE3 he₁ he₂ hee hs₁ hs₂ hxd hy'd hxe hy'e hsi hsj

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
