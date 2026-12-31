module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FasfCwCases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoArgPolar
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk

@[expose] public section

/-!
# Walker targets preserve clockwise order

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 pp. 66–68 (reachable targets and the
point-target correspondence, pp. 24–26). Subtask #1094 of #1075.

Seen from a fixed point `e`, every image `f x` stays strictly between the original points that
precede and follow `x` (`mwo_loc`, from `Reachable`). A reversal of two points would therefore
need two clockwise-neighbouring walkers whose targets lie inside their gap (less than `π`,
`mlg_gap_lt_pi`) in reverse order, so the clockwise angle between the two targets exceeds `π`;
but the targets are neighbouring vertices of the regular `n`-gon, `2π/n` apart (`mwo_poly_gap`).
The preserved angular order from `e` then gives the clockwise successor. The hypothesis `hW`
of the fixed stub is not needed.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 66–68 | `many_link_walker_target_order` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Case split on the clockwise angles from `b` about `c`: either `x` comes no later than `w` and the clockwise angle from `x` to `w` is the difference, or `w` comes earlier and that angle is the difference plus `2π`. -/
private theorem mwo_cw_cases (c b x w : P) :
    (cw c b x ≤ cw c b w ∧ cw c x w = cw c b w - cw c b x) ∨
    (cw c b w < cw c b x ∧ cw c x w = cw c b w - cw c b x + 2 * Real.pi) := ucf_cw_cases c b x w

/-- The argument of the point at polar coordinates `(r, s)` about `c`, for `r > 0`, is `s` reduced to the interval `(-π, π]`. -/
private theorem mwo_arg_polar (c : P) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    argAt c (c + !₂[r * Real.cos s, r * Real.sin s]) =
      toIocMod Real.two_pi_pos (-Real.pi) s := ucf_arg_polar c hr s

/-- On a regular `n`-gon about `c`, the clockwise angle from vertex `a` to vertex `j` is `2π(a − j)/n` reduced to `[0, 2π)`. -/
private theorem mwo_poly_cw (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) (n a j : ℕ) :
    cw c (polyVertex c r φ n a) (polyVertex c r φ n j) =
      toIcoMod Real.two_pi_pos 0 (2 * Real.pi * a / n - 2 * Real.pi * j / n) := by
  unfold polyVertex cw
  rw [mwo_arg_polar c hr, mwo_arg_polar c hr,
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (φ + 2 * Real.pi * a / n),
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (φ + 2 * Real.pi * j / n)]
  rw [show φ + 2 * Real.pi * a / n -
      toIocDiv Real.two_pi_pos (-Real.pi) (φ + 2 * Real.pi * a / n) • (2 * Real.pi) -
      (φ + 2 * Real.pi * j / n -
        toIocDiv Real.two_pi_pos (-Real.pi) (φ + 2 * Real.pi * j / n) • (2 * Real.pi)) =
      (2 * Real.pi * a / n - 2 * Real.pi * j / n) +
        (toIocDiv Real.two_pi_pos (-Real.pi) (φ + 2 * Real.pi * j / n) -
          toIocDiv Real.two_pi_pos (-Real.pi) (φ + 2 * Real.pi * a / n)) • (2 * Real.pi) by
      rw [sub_zsmul]; abel]
  exact toIcoMod_add_zsmul _ _ _ _

/-- Each vertex of a regular `n`-gon (`n ≥ 5`) has its clockwise successor less than `π` away. -/
private theorem mwo_poly_gap (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 5 ≤ n)
    {u : P} (hu : u ∈ (Finset.range n).image (polyVertex c r φ n)) :
    cw c u (cwNext ((Finset.range n).image (polyVertex c r φ n)) u) < Real.pi := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
  have hk' := Finset.mem_range.1 hk
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hpi := Real.pi_pos
  have hcw : cw c (polyVertex c r φ n k) (polyVertex c r φ n ((k + n - 1) % n)) =
      2 * Real.pi / n := by
    rw [mwo_poly_cw c hr]
    by_cases hk0 : k = 0
    · subst hk0
      have hm : (0 + n - 1) % n = n - 1 := by rw [Nat.mod_eq_of_lt] <;> omega
      rw [hm]
      have hd : 2 * Real.pi * ((0 : ℕ) : ℝ) / n - 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / n =
          2 * Real.pi / n - 2 * Real.pi := by
        rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
      have hlt : 2 * Real.pi / n < 2 * Real.pi := by
        rw [div_lt_iff₀ hnpos]; nlinarith
      have hge : 0 ≤ 2 * Real.pi / n := by positivity
      rw [hd, fc_tm_neg (by linarith) (by linarith)]; ring
    · have hm : (k + n - 1) % n = k - 1 := by
        rw [show k + n - 1 = (k - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have hd : 2 * Real.pi * (k : ℝ) / n - 2 * Real.pi * ((k - 1 : ℕ) : ℝ) / n =
          2 * Real.pi / n := by
        rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
      have hlt : 2 * Real.pi / n < 2 * Real.pi := by
        rw [div_lt_iff₀ hnpos]; nlinarith
      rw [hd, fc_tm_nonneg (by positivity) hlt]
  have hmem : polyVertex c r φ n ((k + n - 1) % n) ∈
      (Finset.range n).image (polyVertex c r φ n) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
  have hne : polyVertex c r φ n ((k + n - 1) % n) ≠ polyVertex c r φ n k := by
    intro h
    rw [h, fc_cw_self] at hcw
    have : 0 < 2 * Real.pi / n := by positivity
    linarith
  obtain ⟨-, hmin⟩ := fc_next_spec ⟨_, Finset.mem_erase.2 ⟨hne, hmem⟩⟩
  have h1 := hmin _ (Finset.mem_erase.2 ⟨hne, hmem⟩)
  rw [(acc_poly_center c hr φ (by omega)).1, hcw] at h1
  have h2 : 2 * Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hnpos]; nlinarith
  linarith

/-- Lemma 5.3.11: if the robots in `W` move to their reachable targets and the others stay fixed (with at least one fixed robot), and `f` is a bijection from `A` onto the valid configuration `T` with the same centre, then `f` is an order isomorphism, i.e. it preserves the clockwise successor. -/
theorem many_link_walker_target_order {A T W : Finset P} {f : P → P}
    (hv : IsValid A) (hon : ∀ x ∈ A, OnSEC A x)
    (hTv : IsValid T) (hc : center T = center A)
    (hτ : IsTargetMap A (target A)) (hW : W ⊆ A)
    (hfix : ∀ x ∈ A \ W, f x = x) (he : (A \ W).Nonempty)
    (hmove : ∀ x ∈ W, f x = target A x ∧ Reachable A x (target A x))
    (hf : Set.BijOn f (A : Set P) (T : Set P)) : IsOrderIso A T f := by
  have _hWA : W ⊆ A := hW
  have hCA : ¬ IsCoRadial A := hv.2.1
  have hCT : ¬ IsCoRadial T := hTv.2.1
  have hcard : 5 ≤ A.card := hv.1
  have hr : 0 < radius A := ft_radius_pos hv
  obtain ⟨e, heAW⟩ := he
  have heA : e ∈ A := (Finset.mem_sdiff.1 heAW).1
  have heW : e ∉ W := (Finset.mem_sdiff.1 heAW).2
  have hfe : f e = e := hfix e heAW
  have hfT : ∀ x ∈ A, f x ∈ T := fun x hx => hf.mapsTo hx
  have hee : cw (center A) e e = 0 := fc_cw_self _ _
  have hbd : ∀ p : P, 0 ≤ cw (center A) e p ∧ cw (center A) e p < 2 * Real.pi :=
    fun p => fc_cw_mem _ _ _
  have hpos : ∀ x ∈ A, x ≠ e → 0 < cw (center A) e x := by
    intro x hx hxe
    rcases (hbd x).1.lt_or_eq with h | h
    · exact h
    · exact absurd (fc_theta_inj hCA heA hx (hee.trans h)).symm hxe
  -- the target map
  obtain ⟨σ, φ, τ', hτ⟩ := hτ
  dsimp only at hτ
  obtain ⟨hσ, hσfix, hτ', hτeq, -⟩ := hτ
  have hσid : ∀ x ∈ A, σ x = x := fun x hx =>
    hσfix x (Finset.mem_filter.2 ⟨hx, hon x hx⟩)
  have hxP : ∀ x ∈ A, x ∈ primeSet A := by
    intro x hx
    have := hσ.1.mapsTo hx
    rw [hσid x hx] at this
    exact this
  have hTg : ∀ x ∈ A, target A x ∈
      (Finset.range A.card).image (polyVertex (center A) (radius A) φ A.card) := by
    intro x hx
    rw [hτeq x hx, hσid x hx]
    exact hτ'.1.mapsTo (hxP x hx)
  have hTnext : ∀ x ∈ A, target A (cwNext A x) =
      cwNext ((Finset.range A.card).image (polyVertex (center A) (radius A) φ A.card))
        (target A x) := by
    intro x hx
    have hn := fc_next_mem hx
    have h1 := hσ.2 x hx
    rw [hσid _ hn, hσid x hx] at h1
    rw [hτeq _ hn, hσid _ hn, hτeq x hx, hσid x hx, h1]
    exact hτ'.2 x (hxP x hx)
  have hgapT : ∀ x ∈ A, cw (center A) (target A x) (target A (cwNext A x)) < Real.pi := by
    intro x hx
    rw [hTnext x hx]
    exact mwo_poly_gap _ hr φ hcard (hTg x hx)
  -- every image stays between the neighbours of its source, seen from `e`
  have hloc : ∀ x ∈ A, ∀ z ∈ A, z ≠ x →
      (cw (center A) e z < cw (center A) e x → cw (center A) e z < cw (center A) e (f x)) ∧
      (cw (center A) e x < cw (center A) e z → cw (center A) e (f x) < cw (center A) e z) := by
    intro x hx z hz hzx
    by_cases hxW : x ∈ W
    · obtain ⟨hfx, hR⟩ := hmove x hxW
      rw [hfx]
      have hxe : x ≠ e := fun h => heW (h ▸ hxW)
      have hax := hpos x hx hxe
      have hzm : z ∈ A.erase x := Finset.mem_erase.2 ⟨hzx, hz⟩
      have hem : e ∈ A.erase x := Finset.mem_erase.2 ⟨hxe.symm, heA⟩
      obtain ⟨b1, b2⟩ := hbd (target A x)
      obtain ⟨b3, b4⟩ := hbd z
      unfold Reachable SameSector at hR
      rcases hR with hR | hR
      · have h1 := hR e hem
        have h2 := hR z hzm
        rcases mwo_cw_cases (center A) e x e with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
        rcases mwo_cw_cases (center A) e x (target A x) with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
        rcases mwo_cw_cases (center A) e x z with ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
        constructor <;> intro h <;> linarith
      · have h1 := hR e hem
        have h2 := hR z hzm
        rcases mwo_cw_cases (center A) e (target A x) x with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
        rcases mwo_cw_cases (center A) e (target A x) e with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
        rcases mwo_cw_cases (center A) e (target A x) z with ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
        constructor <;> intro h <;> linarith
    · rw [hfix x (Finset.mem_sdiff.2 ⟨hx, hxW⟩)]
      exact ⟨id, id⟩
  -- the angular order from `e` is preserved
  have hop : ∀ x ∈ A, ∀ y ∈ A, cw (center A) e x < cw (center A) e y →
      cw (center A) e (f x) < cw (center A) e (f y) := by
    intro x hx y hy hxy
    by_contra hcon
    push Not at hcon
    have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
    by_cases hbet : ∃ z ∈ A, cw (center A) e x < cw (center A) e z ∧
        cw (center A) e z < cw (center A) e y
    · obtain ⟨z, hz, h1, h2⟩ := hbet
      have hzx : z ≠ x := by rintro rfl; exact lt_irrefl _ h1
      have hzy : z ≠ y := by rintro rfl; exact lt_irrefl _ h2
      have := (hloc x hx z hz hzx).2 h1
      have := (hloc y hy z hz hzy).1 h2
      linarith
    · push Not at hbet
      have l1 := (hloc x hx y hy hne.symm).2 hxy
      have l2 := (hloc y hy x hx hne).1 hxy
      by_cases hxW : x ∈ W
      swap
      · rw [hfix x (Finset.mem_sdiff.2 ⟨hx, hxW⟩)] at hcon; linarith
      by_cases hyW : y ∈ W
      swap
      · rw [hfix y (Finset.mem_sdiff.2 ⟨hy, hyW⟩)] at hcon; linarith
      have hnext : cwNext A x = y := by
        apply fc_next_eq hCA (Finset.mem_erase.2 ⟨hne.symm, hy⟩)
        intro z hz
        obtain ⟨hzx, hzA⟩ := Finset.mem_erase.1 hz
        have hzne : cw (center A) e x ≠ cw (center A) e z := fun h =>
          hzx (fc_theta_inj hCA hx hzA h).symm
        obtain ⟨b1, b2⟩ := hbd y
        obtain ⟨b3, b4⟩ := hbd z
        rcases lt_or_gt_of_ne hzne with h | h
        · have := hbet z hzA h
          rcases mwo_cw_cases (center A) e x y with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
          rcases mwo_cw_cases (center A) e x z with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;> linarith
        · rcases mwo_cw_cases (center A) e x y with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
          rcases mwo_cw_cases (center A) e x z with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;> linarith
      have hgap : cw (center A) x y < Real.pi := by
        rw [← hnext]
        exact mlg_gap_lt_pi hCA hv.2.2.1 hx ⟨y, Finset.mem_erase.2 ⟨hne.symm, hy⟩⟩
      have hgap' := hgapT x hx
      rw [hnext, ← (hmove x hxW).1, ← (hmove y hyW).1] at hgap'
      have hfne : cw (center A) e (f y) ≠ cw (center A) e (f x) := by
        intro h
        rw [← hc] at h
        exact hne (hf.injOn hx hy (fc_theta_inj hCT (hfT y hy) (hfT x hx) h).symm)
      have hlt := lt_of_le_of_ne hcon hfne
      rcases mwo_cw_cases (center A) e x y with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
      rcases mwo_cw_cases (center A) e (f x) (f y) with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;> linarith
  have hpair : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      (cw (center A) e u < cw (center A) e v ∧
        cw (center A) e (f u) < cw (center A) e (f v)) ∨
      (cw (center A) e v < cw (center A) e u ∧
        cw (center A) e (f v) < cw (center A) e (f u)) := by
    intro u hu v hv' huv
    have : cw (center A) e u ≠ cw (center A) e v := fun h => huv (fc_theta_inj hCA hu hv' h)
    rcases lt_or_gt_of_ne this with h | h
    · exact Or.inl ⟨h, hop u hu v hv' h⟩
    · exact Or.inr ⟨h, hop v hv' u hu h⟩
  -- the clockwise successor
  refine ⟨hf, fun x hx => ?_⟩
  have hne : (A.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
  obtain ⟨hym, hmin⟩ := fc_next_spec hne
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.1 hym
  symm
  apply fc_next_eq hCT
    (Finset.mem_erase.2 ⟨fun h => hyx (hf.injOn hy hx h), hfT _ hy⟩)
  intro z' hz'
  obtain ⟨hz'x, hz'T⟩ := Finset.mem_erase.1 hz'
  obtain ⟨z, hz, rfl⟩ := hf.surjOn hz'T
  have hzx : z ≠ x := by rintro rfl; exact hz'x rfl
  rw [hc]
  by_cases hzy : z = cwNext A x
  · rw [hzy]
  have hle := hmin z (Finset.mem_erase.2 ⟨hzx, hz⟩)
  obtain ⟨b1, b2⟩ := hbd (cwNext A x)
  obtain ⟨b3, b4⟩ := hbd z
  obtain ⟨b5, b6⟩ := hbd (f (cwNext A x))
  obtain ⟨b7, b8⟩ := hbd (f z)
  rcases hpair x hx _ hy (Ne.symm hyx) with ⟨o1, i1⟩ | ⟨o1, i1⟩ <;>
  rcases hpair x hx z hz (Ne.symm hzx) with ⟨o2, i2⟩ | ⟨o2, i2⟩ <;>
  rcases hpair _ hy z hz (Ne.symm hzy) with ⟨o3, i3⟩ | ⟨o3, i3⟩ <;>
  rcases mwo_cw_cases (center A) e x (cwNext A x) with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
  rcases mwo_cw_cases (center A) e x z with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
  rcases mwo_cw_cases (center A) e (f x) (f (cwNext A x)) with ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
  rcases mwo_cw_cases (center A) e (f x) (f z) with ⟨p4, q4⟩ | ⟨p4, q4⟩ <;>
  linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
