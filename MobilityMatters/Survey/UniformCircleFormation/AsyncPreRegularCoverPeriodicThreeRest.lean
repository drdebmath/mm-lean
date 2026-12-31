module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeCentreStruct
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeCentreOrder
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeEnd
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeRestStep

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 completions with n not divisible by 12

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.26 pp. 50-51 (n ≡ 6 mod 12; paper's Lemma 5.2.24 step does not apply). Subtask of #1145 (`pt3_core`, Lemma 5.2.26).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.26 pp. 50-51 (n ≡ 6 mod 12; paper's Lemma 5.2.24 step does not apply) | `pt3_rest` | PROVED (uses `p3r_step`, subtask #1251, proved in AsyncPreRegularCoverPeriodicThreeRestStep.lean) |
| Obs 5.2.25 (n/3 class = regular m-gon on SEC, two points per sector), m even, m ≥ 6 | `p3r_struct` | PROVED |
| new argument replacing Lemma 5.2.24's antipodal step: polygon centre = SED centre | `p3r_centre`, `p3r_trig` | PROVED |

The paper's step (antipodal class points on opposite parallel edges) needs `4 ∣ m` (m = n/3).
Here: `IsMarkedSupporting` makes `n` even and period 3 makes `3 ∣ n`, so `m` is even, and
`¬ 12 ∣ n`, `n ≠ 6` give `m ≥ 6`. `p3r_step` (#1251, Lemma 5.2.7) puts the class points `2j` on
the marked edges `2 (b + 3j) + p`; the normals of those edges turn by `4π/m` per step, exactly
as the class points do, so `c - o` has the same projection on three directions `4π/m` apart,
which forces `o = c` (`p3r_centre`). The endgame is `pt3_end` (#1172). `p3r_struct` repeats
the proof of `pt3c_struct` (#1207) with `2 ∣ m, 6 ≤ m` in place of `4 ∣ m`.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Structure of the image `T` in the period-3 case with `n = |S|` even, `n ≠ 6`, `12 ∤ n` (Obs 5.2.25, m = n/3). Given the marked class points off `M` on `SEC(S)`, injective `g` fixing points outside `M` and moving points of `M` along rays from the centre, it produces `m ≥ 6`, even, with `|T| = 3m`, `0 < radius S`, the regular `m`-gon on `SEC(S)` contained in `T`, and in each open sector between consecutive polygon vertices two points of `T` (strictly inside the sector, at positive radii). -/
theorem p3r_struct {S M T : Finset P} {g : P → P} (h12 : ¬ 12 ∣ S.card) (h6 : S.card ≠ 6) (hev : Even S.card)
    (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (hp : period S = 3)
    (hM : 3 * M.card = 2 * S.card) (_hMS : M ⊆ S)
    (hF : ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S) :
    ∃ (m : ℕ) (θ : ℝ), 6 ≤ m ∧ 2 ∣ m ∧ T.card = 3 * m ∧ 0 < radius S ∧
      (∀ k < m, polyVertex (center S) (radius S) θ m k ∈ T) ∧
      ∀ k < m, ∃ y ∈ T, ∃ y' ∈ T, ∃ r r' t t' : ℝ, 0 < r ∧ 0 < r' ∧
        θ + 2 * Real.pi * (k : ℝ) / (m : ℝ) < t ∧ t < t' ∧
        t' < θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ) ∧
        y = center S + !₂[r * Real.cos t, r * Real.sin t] ∧
        y' = center S + !₂[r' * Real.cos t', r' * Real.sin t'] := by
  -- `hMS` is not needed: points outside the class move along rays or stay fixed
  obtain ⟨hn3, y, hy, hB3, hcl⟩ := p3s_class h5 hC hp
  obtain ⟨m, hm⟩ : ∃ m, S.card = 3 * m := ⟨S.card / 3, by omega⟩
  have h4m : 2 ∣ m := by
    obtain ⟨q, hq⟩ := hev
    exact ⟨q - m, by omega⟩
  have hm4 : 6 ≤ m := by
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

/-- Three equal projections on directions `ψ`, `ψ + δ`, `ψ + 2δ` with `0 < δ < π` force the
vector `(u, v)` to vanish. -/
theorem p3r_trig {u v ψ δ K : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi)
    (h0 : u * Real.cos ψ + v * Real.sin ψ = K)
    (h1 : u * Real.cos (ψ + δ) + v * Real.sin (ψ + δ) = K)
    (h2 : u * Real.cos (ψ + 2 * δ) + v * Real.sin (ψ + 2 * δ) = K) : u = 0 ∧ v = 0 := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδ
  have hp := Real.sin_sq_add_cos_sq ψ
  have hd := Real.sin_sq_add_cos_sq δ
  have hc : Real.cos δ - 1 ≠ 0 := by
    intro h
    have : Real.sin δ ^ 2 = 0 := by nlinarith
    nlinarith
  rw [Real.cos_add, Real.sin_add] at h1
  rw [Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul] at h2
  have hKc : K * (Real.cos δ - 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * h2 - Real.cos δ * h1 + (1 / 2 : ℝ) * h0
  have hK : K = 0 := (mul_eq_zero.1 hKc).resolve_right hc
  have hX : u * Real.cos ψ + v * Real.sin ψ = 0 := h0.trans hK
  have hYs : (v * Real.cos ψ - u * Real.sin ψ) * Real.sin δ = 0 := by
    linear_combination h1 - Real.cos δ * h0 - hKc
  have hY : v * Real.cos ψ - u * Real.sin ψ = 0 := (mul_eq_zero.1 hYs).resolve_right hs.ne'
  constructor
  · linear_combination Real.cos ψ * hX - Real.sin ψ * hY - u * hp
  · linear_combination Real.sin ψ * hX + Real.cos ψ * hY - v * hp

/-- If the class points `2j` of the regular `m`-gon `(c, R, θ)` lie on the marked edges
`2 (b + 3j) + p` of the `3m`-gon `(o, ρ, φ)`, then `o = c` (`m ≥ 6`): the normals of those
edges turn with the class points, so `c - o` has the same projection on three directions
`4π/m` apart. -/
theorem p3r_centre {T : Finset P} {c o : P} {R ρ φ θ : ℝ} {m p b : ℕ} (hm : 6 ≤ m)
    (hTc : T.card = 3 * m)
    (hb : ∀ j : ℕ, 2 * j < m →
      polyVertex c R θ m (2 * j) ∈ supEdge o ρ φ T.card (2 * (b + 3 * j) + p)) :
    o = c := by
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hn : (T.card : ℝ) = 3 * m := by exact_mod_cast hTc
  set ψ : ℝ := φ + Real.pi * (2 * (2 * (b : ℝ) + p) + 1) / (3 * m) with hψ
  set δ : ℝ := 4 * Real.pi / m with hδ
  have key : ∀ j : ℕ, 2 * j < m →
      (c.ofLp 0 - o.ofLp 0) * Real.cos (ψ + j * δ) +
          (c.ofLp 1 - o.ofLp 1) * Real.sin (ψ + j * δ) =
        ρ * Real.cos (Real.pi / T.card) - R * Real.cos (θ - ψ) := by
    intro j hj
    have h := supUnique_sv_eq o ρ φ T.card _ (hb j hj)
    rw [p3o_in, p3o_nrm0, p3o_nrm1, p3o_pv, p3o_pt0, p3o_pt1] at h
    have e1 : φ + Real.pi * (2 * ((2 * (b + 3 * j) + p : ℕ) : ℝ) + 1) / T.card =
        ψ + j * δ := by
      rw [hn, hψ, hδ]; push_cast; field_simp; ring
    have e2 : θ + 2 * Real.pi * ((2 * j : ℕ) : ℝ) / m = θ + j * δ := by
      rw [hδ]; push_cast; field_simp; ring
    rw [e1, e2] at h
    have hc := Real.cos_sub (θ + j * δ) (ψ + j * δ)
    rw [show θ + j * δ - (ψ + j * δ) = θ - ψ by ring] at hc
    linear_combination h + R * hc
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at k0 k1 k2
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδπ : δ < Real.pi := by
    rw [hδ, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  obtain ⟨hu, hv⟩ := p3r_trig hδ0 hδπ k0 k1 k2
  exact p3t_ext (by linarith) (by linarith)

/-- Lemma 5.2.26: the remaining period-3 case (`n` not divisible by 12, `n ≠ 6`, `n > 5`, class 3) cannot produce a marked supporting polygon. From `p3r_struct`, `p3r_step` and `p3r_centre` the polygon centre equals the centre of `S`, and `pt3_end` then derives `False` from the hypotheses `hsup : IsMarkedSupporting T o ρ φ p`, with `T` the image of `S` under `g` preserving centre, radius, non-co-radiality and views. -/
theorem pt3_rest {S M T : Finset P} {g : P → P} {o : P} {ρ φ : ℝ} {p : ℕ} (h12 : ¬ 12 ∣ S.card) (h6 : S.card ≠ 6) (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 3)
    (hM : 3 * M.card = 2 * S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hcT : center T = center S) (hrT : radius T = radius S) (hCT : ¬ IsCoRadial T)
    (hα : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x)
    (hsup : IsMarkedSupporting T o ρ φ p) :
    False := by
  have hTc : T.card = S.card := by rw [hT]; exact Finset.card_image_of_injOn hinj
  have hev : Even S.card := hTc ▸ hsup.2.1
  obtain ⟨m, θ, hm, hm2, hTm, hR, hV, hY⟩ :=
    p3r_struct h12 h6 hev h5 hC hp hM hMS hF hinj hT hfix hray
  obtain ⟨b, hb⟩ := p3r_step hm hm2 hTm hR hV hY hsup
  exact pt3_end (p3r_centre hm hTm hb) h5 hC h3 hp hM hMS hF hinj hT hfix hray hcT hrT hCT hα hsup

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
