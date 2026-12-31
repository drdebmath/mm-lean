module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeSED
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4cExt

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 completions, structure of the radial completion (12 | n)

Source: [Flocchini2017Uniform] (arXiv version), Obs. 5.2.25 p. 50 (with Lemma 5.2.24 p. 50). Subtask of #1171 (`pt3_centre`).

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 5.2.25 p. 50 (the `n/3` class is a regular `m`-gon on SEC, two points of `T` in every gap) | `pt3c_struct` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! Helpers copied from `p4c_ext`, `p4c_pt`, `p4c_pv`, `p4c_wpos`, `p4c_polar`, `p4c_ray`
(AsyncPreRegularCoverPeriodicFourCentre.lean) to keep the import closure small. -/

/-- Two points of the plane are equal when both coordinates agree (copy of `p4c_ext`). -/
theorem p3t_ext {u v : P} (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v :=
  p4c_ext h0 h1

/-- Coordinates of the point at polar coordinates `(r, t)` around `c`: `c + (r cos t, r sin t)`
(copy of `p4c_pt`). -/
theorem p3t_pt (c : P) (r t : ℝ) :
    (c + !₂[r * Real.cos t, r * Real.sin t]).ofLp 0 = c.ofLp 0 + r * Real.cos t ∧
    (c + !₂[r * Real.cos t, r * Real.sin t]).ofLp 1 = c.ofLp 1 + r * Real.sin t := by
  simp

/-- In a non-Co-radial set of more than five points, the clockwise gap around the centre from the
`l`-th to the `(l + 1)`-th point of the clockwise sequence from `y` is positive (copy of
`p4c_wpos`). Used for the gaps `w` in `pt3c_struct`. -/
theorem p3t_wpos {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S)
    (l : ℕ) : 0 < cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) := by
  have hzS : ∀ l, cwSeq S y l ∈ S := fun l => fc_seq_mem hy l
  have hnext : cwSeq S y (l + 1) ≠ cwSeq S y l := by
    have he : (S.erase (cwSeq S y l)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hzS l)]; omega
    rw [fc_seq_succ S y l]
    exact Finset.ne_of_mem_erase (fc_next_spec he).1
  refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hnext ?_)
  exact (fc_inj hC (hzS l) (hzS (l + 1)) h0.symm).symm

/-- Polar form of `x` around `C`, with the angle measured from the ray of `y`: `x` is at distance
`‖x - C‖` and argument `argAt C y - cw C y x` (copy of `p4c_polar`). -/
theorem p3t_polar (C x y : P) :
    x = C + !₂[‖x - C‖ * Real.cos (argAt C y - cw C y x),
      ‖x - C‖ * Real.sin (argAt C y - cw C y x)] := by
  have hcw : argAt C y - cw C y x = argAt C x +
      (toIcoDiv Real.two_pi_pos 0 (argAt C y - argAt C x) : ℝ) * (2 * Real.pi) := by
    unfold cw; rw [toIcoMod, zsmul_eq_mul]; ring
  rw [hcw, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have e0 := Complex.norm_mul_cos_arg (⟨(x - C).ofLp 0, (x - C).ofLp 1⟩ : ℂ)
  have e1 := Complex.norm_mul_sin_arg (⟨(x - C).ofLp 0, (x - C).ofLp 1⟩ : ℂ)
  rw [p3s_cnorm] at e0 e1
  unfold argAt
  apply p3t_ext
  · rw [(p3t_pt C _ _).1, e0]; simp
  · rw [(p3t_pt C _ _).2, e1]; simp

/-- A point moved along its own ray: if `x` has polar form `(ρx, φ)` around `C` and
`x' - C = κ • (x - C)`, then `x'` has polar form `(κ * ρx, φ)` (copy of `p4c_ray`). -/
theorem p3t_ray {C x x' : P} {κ ρx φ : ℝ} (hx : x = C + !₂[ρx * Real.cos φ, ρx * Real.sin φ])
    (h : x' - C = κ • (x - C)) :
    x' = C + !₂[κ * ρx * Real.cos φ, κ * ρx * Real.sin φ] := by
  have h0 : x'.ofLp 0 - C.ofLp 0 = κ * (x.ofLp 0 - C.ofLp 0) := by
    have := congrArg (fun v : P => v.ofLp 0) h; simpa using this
  have h1 : x'.ofLp 1 - C.ofLp 1 = κ * (x.ofLp 1 - C.ofLp 1) := by
    have := congrArg (fun v : P => v.ofLp 1) h; simpa using this
  have x0 : x.ofLp 0 = C.ofLp 0 + ρx * Real.cos φ := by rw [hx]; exact (p3t_pt C ρx φ).1
  have x1 : x.ofLp 1 = C.ofLp 1 + ρx * Real.sin φ := by rw [hx]; exact (p3t_pt C ρx φ).2
  rw [x0] at h0
  rw [x1] at h1
  apply p3t_ext
  · rw [(p3t_pt C _ _).1]; linear_combination h0
  · rw [(p3t_pt C _ _).2]; linear_combination h1

/-- Unfolds `polyVertex`: the `k`-th vertex of the regular `m`-gon centred at `c` with radius `R`
and phase `θ` is at polar coordinates `(R, θ + 2πk/m)` (copy of `p4c_pv`). -/
theorem p3t_pv (c : P) (R θ : ℝ) (m k : ℕ) :
    polyVertex c R θ m k = c + !₂[R * Real.cos (θ + 2 * Real.pi * k / m),
      R * Real.sin (θ + 2 * Real.pi * k / m)] := rfl

/-- Obs. 5.2.25 p. 50 for period 3 and `12 ∣ n` ([Flocchini2017Uniform]). Let `S` (more than five
points, not Co-radial, period 3) be moved by an injective `g` that fixes the points outside `M` and
moves the points of `M` outward or inward along their own rays, staying between `SEC/3` and `SEC`;
assume (`hF`) that each analogy class of size `n/3` lies outside `M` and on `SEC`. Then with
`n = |T| = 3m`, `4 ≤ m` and `4 ∣ m`, the radius is positive, the regular `m`-gon on `SEC(S)` with
phase `θ` has all its vertices in `T`, and every open angular sector between consecutive vertices
holds two points of `T` at angles `t < t'`. The hypotheses `hM` and `hMS` are not used. -/
theorem pt3c_struct {S M T : Finset P} {g : P → P} (h12 : 12 ∣ S.card) (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (hp : period S = 3)
    (hM : 3 * M.card = 2 * S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S) :
    ∃ (m : ℕ) (θ : ℝ), 4 ≤ m ∧ 4 ∣ m ∧ T.card = 3 * m ∧ 0 < radius S ∧
      (∀ k < m, polyVertex (center S) (radius S) θ m k ∈ T) ∧
      ∀ k < m, ∃ y ∈ T, ∃ y' ∈ T, ∃ r r' t t' : ℝ, 0 < r ∧ 0 < r' ∧
        θ + 2 * Real.pi * (k : ℝ) / (m : ℝ) < t ∧ t < t' ∧
        t' < θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ) ∧
        y = center S + !₂[r * Real.cos t, r * Real.sin t] ∧
        y' = center S + !₂[r' * Real.cos t', r' * Real.sin t'] := by
  -- `hM` and `hMS` are not needed: points outside the class move along rays or stay fixed
  clear hMS
  obtain ⟨hn3, y, hy, hB3, hcl⟩ := p3s_class h5 hC hp
  obtain ⟨m, hm⟩ : ∃ m, S.card = 3 * m := ⟨S.card / 3, by omega⟩
  have h4m : 4 ∣ m := by
    obtain ⟨q, hq⟩ := h12
    exact ⟨q, by omega⟩
  have hm4 : 4 ≤ m := by
    obtain ⟨q, hq⟩ := h4m
    omega
  have hmR : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have hpos : 0 < S.card := by omega
  -- the class `{cwSeq S y (3j)}` lies outside `M` and on `SEC(S)`
  have hclass : ∀ j, cwSeq S y (3 * j) ∉ M ∧ OnSEC S (cwSeq S y (3 * j)) := by
    intro j
    have hal : alphaSeq S (cwSeq S y (3 * j)) = alphaSeq S y := by
      rw [p3s_alpha_rot hC hy, p3s_rot_mod hB3, show 3 * j % 3 = 0 by omega, List.rotate_zero]
    have hmu : mu S (cwSeq S y (3 * j)) = mu S y := by
      unfold mu betaSeq; rw [hal]
    apply hF _ (fc_seq_mem hy _)
    rw [hmu]
    exact hcl
  have hinjp : ∀ i j, i < S.card → j < S.card → cwSeq S y i = cwSeq S y j → i = j := by
    intro i j hi hj hij
    have hi' := fc_seq_rank hC hy i hi
    have hj' := fc_seq_rank hC hy j hj
    rw [hij] at hi'
    omega
  -- clockwise gaps and their partial sums
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ l, w l = cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hwpos : ∀ l, 0 < w l := fun l => by rw [hw]; exact p3t_wpos h5 hC hy l
  have hpart : ∀ l, l < S.card → cw (center S) y (cwSeq S y l) = ∑ i ∈ Finset.range l, w i := by
    intro l hl
    rw [p3s_partial hC hy l hl]
    exact Finset.sum_congr rfl (fun i _ => (hw i).symm)
  have hs3 : ∀ i, i ≤ m → ∑ l ∈ Finset.range (3 * i), w l = i * (2 * Real.pi / m) := by
    intro i hi
    rcases Nat.lt_or_ge i m with h | h
    · rw [← hpart _ (by omega)]
      exact p3s_gap h5 hC hm hy hB3 i (by omega)
    · have hi' : i = m := le_antisymm hi h
      have hsum : ∑ l ∈ Finset.range S.card, w l = 2 * Real.pi := by
        rw [← p3s_sum hC hy (by omega)]
        exact Finset.sum_congr rfl (fun l _ => hw l)
      have hmd : (m : ℝ) * (2 * Real.pi / m) = 2 * Real.pi := by field_simp
      rw [hi', ← hm, hsum, hmd]
  -- positions
  have hy0 : OnSEC S y := (hclass 0).2
  have hyc : y ≠ center S := fc_ne_center hC hy (fc_seq_mem hy 1)
    (fun h => by have := hinjp 0 1 (by omega) (by omega) h; omega)
  have hRpos : 0 < radius S := by
    rw [← hy0]; exact dist_pos.2 hyc
  have hnorm : ∀ i, ‖cwSeq S y (3 * i) - center S‖ = radius S := fun i => by
    rw [← dist_eq_norm]; exact (hclass i).2
  have hTS : ∀ x ∈ S, g x ∈ T := fun x hx => by rw [hT]; exact Finset.mem_image_of_mem _ hx
  have hpT : ∀ i, cwSeq S y (3 * i) ∈ T := fun i => by
    rw [← hfix _ (fc_seq_mem hy _) (hclass i).1]; exact hTS _ (fc_seq_mem hy _)
  have hray' : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) := by
    intro x hx
    by_cases hxM : x ∈ M
    · obtain ⟨k, hk, he, -, -⟩ := hray x hxM
      exact ⟨k, hk, he⟩
    · exact ⟨1, one_pos, by rw [hfix x hx hxM, one_smul]⟩
  have hTcard : T.card = S.card := by rw [hT]; exact Finset.card_image_of_injOn hinj
  refine ⟨m, argAt (center S) y, hm4, h4m, by rw [hTcard]; omega, hRpos, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi, hki⟩ : ∃ i, i < m ∧ ((k = 0 ∧ i = 0) ∨ k + i = m) := by
      by_cases k0 : k = 0
      · exact ⟨0, by omega, Or.inl ⟨k0, rfl⟩⟩
      · exact ⟨m - k, by omega, Or.inr (by omega)⟩
    have hx := p3t_polar (center S) (cwSeq S y (3 * i)) y
    rw [p3s_gap h5 hC hm hy hB3 i (by omega), hnorm i] at hx
    have e : polyVertex (center S) (radius S) (argAt (center S) y) m k = cwSeq S y (3 * i) := by
      rw [p3t_pv, hx]
      rcases hki with ⟨rfl, rfl⟩ | hki
      · simp
      · have hkr : (k : ℝ) + i = m := by exact_mod_cast hki
        have ha : argAt (center S) y + 2 * Real.pi * k / m =
            argAt (center S) y - i * (2 * Real.pi / m) + 2 * Real.pi := by
          rw [show (k : ℝ) = m - i by linarith]; field_simp; ring
        rw [ha, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [e]; exact hpT i
  · intro k hk
    obtain ⟨i, hi, hki⟩ : ∃ i, i < m ∧ k + 1 + i = m := ⟨m - 1 - k, by omega, by omega⟩
    have e0 := hs3 i hi.le
    have e3 := hs3 (i + 1) hi
    rw [show 3 * (i + 1) = 3 * i + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, e0] at e3
    have e3' : w (3 * i) + w (3 * i + 1) + w (3 * i + 1 + 1) = 2 * Real.pi / m := by
      push_cast at e3
      linear_combination e3
    have c1 : cw (center S) y (cwSeq S y (3 * i + 1)) = i * (2 * Real.pi / m) + w (3 * i) := by
      rw [hpart _ (by omega), Finset.sum_range_succ, e0]
    have c2 : cw (center S) y (cwSeq S y (3 * i + 1 + 1)) =
        i * (2 * Real.pi / m) + (w (3 * i) + w (3 * i + 1)) := by
      rw [hpart _ (by omega), Finset.sum_range_succ, Finset.sum_range_succ, e0]; ring
    have hkr : ((k + 1 : ℕ) : ℝ) + i = m := by exact_mod_cast hki
    have hkk : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m = 2 * Real.pi * k / m + 2 * Real.pi / m := by
      push_cast; ring
    -- the point `3i + 1`
    have hx1S : cwSeq S y (3 * i + 1) ∈ S := fc_seq_mem hy _
    obtain ⟨κ1, hκ1, hg1⟩ := hray' _ hx1S
    have hx1c : cwSeq S y (3 * i + 1) ≠ center S := fc_ne_center hC hx1S hy
      (fun h => by have := hinjp _ 0 (by omega) (by omega) h; omega)
    have hρ1 : 0 < ‖cwSeq S y (3 * i + 1) - center S‖ := norm_pos_iff.2 (sub_ne_zero.2 hx1c)
    have hx1 := p3t_polar (center S) (cwSeq S y (3 * i + 1)) y
    rw [c1] at hx1
    have ha1 : argAt (center S) y - (i * (2 * Real.pi / m) + w (3 * i)) =
        (argAt (center S) y + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m - w (3 * i)) - 2 * Real.pi := by
      rw [show ((k + 1 : ℕ) : ℝ) = m - i by linarith]; field_simp; ring
    rw [ha1, Real.cos_sub_two_pi, Real.sin_sub_two_pi] at hx1
    -- the point `3i + 2`
    have hx2S : cwSeq S y (3 * i + 1 + 1) ∈ S := fc_seq_mem hy _
    obtain ⟨κ2, hκ2, hg2⟩ := hray' _ hx2S
    have hx2c : cwSeq S y (3 * i + 1 + 1) ≠ center S := fc_ne_center hC hx2S hy
      (fun h => by have := hinjp _ 0 (by omega) (by omega) h; omega)
    have hρ2 : 0 < ‖cwSeq S y (3 * i + 1 + 1) - center S‖ := norm_pos_iff.2 (sub_ne_zero.2 hx2c)
    have hx2 := p3t_polar (center S) (cwSeq S y (3 * i + 1 + 1)) y
    rw [c2] at hx2
    have ha2 : argAt (center S) y - (i * (2 * Real.pi / m) + (w (3 * i) + w (3 * i + 1))) =
        (argAt (center S) y + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m - (w (3 * i) + w (3 * i + 1))) -
          2 * Real.pi := by
      rw [show ((k + 1 : ℕ) : ℝ) = m - i by linarith]; field_simp; ring
    rw [ha2, Real.cos_sub_two_pi, Real.sin_sub_two_pi] at hx2
    have w0 := hwpos (3 * i)
    have w1 := hwpos (3 * i + 1)
    have w2 := hwpos (3 * i + 1 + 1)
    refine ⟨g (cwSeq S y (3 * i + 1 + 1)), hTS _ hx2S, g (cwSeq S y (3 * i + 1)), hTS _ hx1S,
      κ2 * ‖cwSeq S y (3 * i + 1 + 1) - center S‖, κ1 * ‖cwSeq S y (3 * i + 1) - center S‖,
      argAt (center S) y + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m - (w (3 * i) + w (3 * i + 1)),
      argAt (center S) y + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / m - w (3 * i),
      mul_pos hκ2 hρ2, mul_pos hκ1 hρ1, ?_, ?_, ?_, p3t_ray hx2 hg2, p3t_ray hx1 hg1⟩
    · linarith
    · linarith
    · linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
