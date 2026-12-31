module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-!
# Five robots in ASYNC, locked symmetric case: the five points at angles 0, θ/2, θ, 2π-θ, 2π-θ/2 form a Valid set with SED (o, r)

Part of `five_link_sym_locked_guard` (hub #1322). Source: Flocchini2017Uniform, proof of
Theorem 5.4.3, pp. 73-75, with §4.1-4.2.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric locked case (pp. 74-75) | `fsl_T_valid` | PROVED |
| helper: reflection keeps the distance to its centre | `fslv_reflect_dist` | PROVED |
| helper: `cross u (x - o)` from the angle `cw o a x` | `fslv_lin` | PROVED |
| helper: no closed half-plane through `o` holds `a, c, c'` | `fslv_key` | PROVED |

Proof. All five points lie on the circle `(o, r)` (the reflection keeps distances to `o`), and
their clockwise angles from `a` are pairwise distinct, so `T.card = 5`. Writing
`cross u (x - o) = cos φ · cross u (a - o) - sin φ · dot u (a - o)` with `φ = cw o a x`, the
three points `a, c, c'` (angles `0, θ, 2π - θ`, `cos θ < 0 < sin θ`) lie in no closed half-plane
through `o` unless `u = 0` (`fslv_key`). Hence a disk of radius `< r` cannot cover `T` (its centre
`c₀ ≠ o` would put `a, c, c'` in the open half-plane `dot (c₀ - o) (x - o) > 0`), so `(o, r)` is
`SED(T)` (`isSED_unique`); `T` is not Half-disk (same lemma), not Co-radial (equal norms on a
ray force equality), and Waiting since all points are on `SEC` (`ft_waiting`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Reflecting `x` in the line through `o` with nonzero direction `v` keeps its distance to `o`: `dist (reflect o v x) o = dist x o`. -/
theorem fslv_reflect_dist {o v : P} (hv : v ≠ 0) (x : P) :
    dist (reflect o v x) o = dist x o := by
  have hvv : dot v v ≠ 0 := by
    rw [← mlg_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hsq : dot (reflect o v x - o) (reflect o v x - o) = dot (x - o) (x - o) := by
    have hr : reflect o v x - o = (2 * dot (x - o) v / dot v v) • v - (x - o) := by
      unfold reflect; abel
    rw [hr]
    have hs : (2 * dot (x - o) v / dot v v) * dot v v = 2 * dot (x - o) v :=
      div_mul_cancel₀ _ hvv
    generalize 2 * dot (x - o) v / dot v v = s at hs ⊢
    generalize x - o = w at hs ⊢
    have he : dot (s • v - w) (s • v - w) = s * (s * dot v v) - 2 * s * dot w v + dot w w := by
      simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [he, hs]
    unfold dot; ring
  rw [dist_eq_norm, dist_eq_norm]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by rw [mlg_norm_sq, mlg_norm_sq, hsq])

/-- For `a, x` on the circle `(o, r)`, `cross u (x - o)` in terms of the angle `cw o a x`. -/
theorem fslv_lin {o a x u : P} {r : ℝ} (hr : 0 < r) (hao : dist a o = r) (hxo : dist x o = r) :
    cross u (x - o) =
      Real.cos (cw o a x) * cross u (a - o) - Real.sin (cw o a x) * dot u (a - o) := by
  obtain ⟨A, B, hA, hB, hcr, hdt⟩ := cw_cross_dot_trig o a x
  have hee : dot (a - o) (a - o) = r ^ 2 := by rw [← mlg_norm_sq, ← dist_eq_norm, hao]
  have hyy : dot (x - o) (x - o) = r ^ 2 := by rw [← mlg_norm_sq, ← dist_eq_norm, hxo]
  have hid : dot (a - o) (a - o) * dot (x - o) (x - o) =
      dot (a - o) (x - o) ^ 2 + cross (a - o) (x - o) ^ 2 := by
    unfold dot cross; ring
  rw [hee, hyy, hdt, hcr] at hid
  have hK2 : (A * B) ^ 2 = (r ^ 2) ^ 2 := by
    linear_combination (-1 : ℝ) * hid - (A * B) ^ 2 * Real.sin_sq_add_cos_sq (cw o a x)
  have hK : A * B = r ^ 2 :=
    (pow_left_inj₀ (mul_nonneg hA hB) (by positivity) two_ne_zero).1 hK2
  have hident : dot (a - o) (a - o) * cross u (x - o) =
      dot (a - o) (x - o) * cross u (a - o) + cross (a - o) (x - o) * dot u (a - o) := by
    unfold dot cross; ring
  rw [hee, hdt, hcr, hK] at hident
  have hr2 : r ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hr2
  linear_combination hident

/-- No closed half-plane through `o` contains `a, c, c'` at angles `0, θ, 2π - θ`
(`π/2 < θ < π`) unless its normal vanishes. -/
theorem fslv_key {o a c c' u : P} {r θ : ℝ} (hr : 0 < r) (hao : dist a o = r)
    (hco : dist c o = r) (hc'o : dist c' o = r) (hc : cw o a c = θ)
    (hc' : cw o a c' = 2 * Real.pi - θ) (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi)
    (h1 : cross u (a - o) ≤ 0) (h2 : cross u (c - o) ≤ 0) (h3 : cross u (c' - o) ≤ 0) :
    u = 0 := by
  rw [fslv_lin hr hao hco, hc] at h2
  rw [fslv_lin hr hao hc'o, hc', Real.cos_two_pi_sub, Real.sin_two_pi_sub] at h3
  have hpi := Real.pi_pos
  have hcos : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  have hU1 : cross u (a - o) = 0 := le_antisymm h1 (by nlinarith)
  rw [hU1] at h2 h3
  have hU2 : dot u (a - o) = 0 := le_antisymm (by nlinarith) (by nlinarith)
  have hne : a - o ≠ 0 := by
    intro h
    rw [dist_eq_norm, h, norm_zero] at hao
    linarith
  exact ft_zero_of hne (by unfold cross at hU1 ⊢; linarith) (by unfold dot at hU2 ⊢; linarith)

/-- Symmetric locked case of Theorem 5.4.3: for `a, p, c` on the circle `(o, r)` with clockwise angles `0, θ/2, θ` from `a` (`π/2 < θ < π`), `a` fixed by the reflection in direction `v ≠ 0`, and the reflections of `c, p` at angles `2π - θ, 2π - θ/2`, the set `T = {a, p, c, c', p'}` has five points, is Valid, and has smallest enclosing disk centre `o` and radius `r`. -/
theorem fsl_T_valid {o v a p c : P} {r θ : ℝ} (hr : 0 < r) (hv : v ≠ 0)
    (hao : dist a o = r) (hpo : dist p o = r) (hco : dist c o = r)
    (ha : reflect o v a = a) (hp : cw o a p = θ / 2) (hc : cw o a c = θ)
    (hc' : cw o a (reflect o v c) = 2 * Real.pi - θ)
    (hp' : cw o a (reflect o v p) = 2 * Real.pi - θ / 2)
    (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi)
    {T : Finset P} (hT : T = {a, p, c, reflect o v c, reflect o v p}) :
    T.card = 5 ∧ IsValid T ∧ center T = o ∧ radius T = r := by
  have _u := ha
  have hpi := Real.pi_pos
  have hc'o : dist (reflect o v c) o = r := by rw [fslv_reflect_dist hv, hco]
  have hp'o : dist (reflect o v p) o = r := by rw [fslv_reflect_dist hv, hpo]
  set c' := reflect o v c with hc'def
  set p' := reflect o v p with hp'def
  have ha0 : cw o a a = 0 := fc_cw_self o a
  have hne : ∀ x y : P, cw o a x ≠ cw o a y → x ≠ y := fun x y h e => h (by rw [e])
  have n1 : a ≠ p := hne _ _ (by rw [ha0, hp]; intro h; linarith)
  have n2 : a ≠ c := hne _ _ (by rw [ha0, hc]; intro h; linarith)
  have n3 : a ≠ c' := hne _ _ (by rw [ha0, hc']; intro h; linarith)
  have n4 : a ≠ p' := hne _ _ (by rw [ha0, hp']; intro h; linarith)
  have n5 : p ≠ c := hne _ _ (by rw [hp, hc]; intro h; linarith)
  have n6 : p ≠ c' := hne _ _ (by rw [hp, hc']; intro h; linarith)
  have n7 : p ≠ p' := hne _ _ (by rw [hp, hp']; intro h; linarith)
  have n8 : c ≠ c' := hne _ _ (by rw [hc, hc']; intro h; linarith)
  have n9 : c ≠ p' := hne _ _ (by rw [hc, hp']; intro h; linarith)
  have n10 : c' ≠ p' := hne _ _ (by rw [hc', hp']; intro h; linarith)
  have hcard : T.card = 5 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [n1, n2, n3, n4]),
      Finset.card_insert_of_notMem (by simp [n5, n6, n7]),
      Finset.card_insert_of_notMem (by simp [n8, n9]), Finset.card_pair n10]
  have hTr : ∀ x ∈ T, dist x o = r := by
    intro x hx
    rw [hT] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have haT : a ∈ T := by rw [hT]; simp
  have hcT : c ∈ T := by rw [hT]; simp
  have hc'T : c' ∈ T := by rw [hT]; simp
  have hSED : IsSED T o r := by
    refine ⟨fun x hx => (hTr x hx).le, fun c0 ρ hcov => ?_⟩
    by_contra hlt
    push Not at hlt
    have hpos : ∀ x ∈ T, 0 < dot (c0 - o) (x - o) := by
      intro x hx
      have h1 := ft_dist_sq x o (c0 - o) 1
      rw [show o + (1 : ℝ) • (c0 - o) = c0 by simp, hTr x hx] at h1
      have hd : dist x c0 < r := lt_of_le_of_lt (hcov x hx) hlt
      have h0 := dist_nonneg (x := x) (y := c0)
      have hww := ft_dot_self_nonneg (c0 - o)
      nlinarith [mul_self_lt_mul_self h0 hd]
    obtain ⟨u, hcu⟩ : ∃ u : P, ∀ y, cross u y = -dot (c0 - o) y :=
      ⟨!₂[-(c0 - o).ofLp 1, (c0 - o).ofLp 0], fun y => by simp [cross, dot]; ring⟩
    have hu0 : u = 0 := fslv_key hr hao hco hc'o hc hc' hθ1 hθ2
      (by rw [hcu]; linarith [hpos a haT]) (by rw [hcu]; linarith [hpos c hcT])
      (by rw [hcu]; linarith [hpos c' hc'T])
    have h0 : cross u (a - o) = 0 := by rw [hu0]; simp [cross]
    linarith [hcu (a - o), hpos a haT]
  obtain ⟨hcen, hrad⟩ := isSED_unique (isSED_center ⟨a, haT⟩) hSED
  refine ⟨hcard, ⟨by omega, ?_, ?_, Or.inr ?_⟩, hcen, hrad⟩
  · unfold IsCoRadial IsCoRadialPt CoRadialWith
    rintro ⟨x, hx, y, hy, hxy, hray⟩
    rw [hcen] at hray
    apply hxy
    exact sub_left_injective (hray.eq_of_norm_eq
      (by rw [← dist_eq_norm, ← dist_eq_norm, hTr x hx, hTr y hy]))
  · unfold IsHalfDisk IsPrincipalDir
    rintro ⟨w, hw0, hw⟩
    rw [hcen] at hw
    exact hw0 (fslv_key hr hao hco hc'o hc hc' hθ1 hθ2 (hw a haT) (hw c hcT) (hw c' hc'T))
  · exact ft_waiting (S := T) (by rw [hrad]; exact hr)
      (fun t ht => by unfold OnSEC; rw [hcen, hrad]; exact hTr t ht) ⟨rfl, rfl⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
