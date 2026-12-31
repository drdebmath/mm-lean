module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasSum
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasCosCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasTheta0

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the angle structure of a Biangular set

Source: [Flocchini2017Uniform] (arXiv version), §4.1 (angle sequences, period, Biangular) and
§5.2.3 p. 44. Subtask of #1353 (Lemma 5.2.17).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 / §5.2.3 (Biangular structure) | `bas_struct` | PROVED |

Proof notes. With period 2 the angle sequence `A = α^(x)` is fixed by the shift by 2 and not by
the shift by 1 (`bas_rot`), so `n` is even and the points of even index are exactly those with
the angle sequence of `x`. As in `p4e_gapw` (period 4), every clockwise gap equals its angle
(a gap above `π` would meet an equal angle two steps on, and the two gaps would fill the circle),
and the gaps alternate, so two consecutive ones sum to `2π/(n/2) = 4π/n` (`bas_gap`). The point
two steps on is then at clockwise angle `4π/n` (`bas_cw2`), which is the stated rotation
(`bas_rotv`, via `Complex.cos_arg`/`Complex.sin_arg`). Helpers `bas_cw_add` … `bas_theta0` are
copies of the `p4e_*` helpers of AsyncPreRegularCoverPeriodicFourEnd.lean, restated so that no
other proof file is imported; the shared facts on `cwSeq`, `alphaSeq`, norms and inner products (`ucf_*`) come from Shared/Helpers01.lean (cleanup #4621). `bas_partial` is not a copy: it is the thin application `ucf_cw_partial hC hy` of the proof in Shared/BasSum.lean (cleanup #4863). `hc` gives nonzero rays; `hH` is not needed (periodicity already
bounds every gap by `π`). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Copied helpers (origin: `p4e_*`) -/


/-- Reversing a nonzero clockwise angle: if `cw c a b ≠ 0`, then `cw c b a = 2 * π - cw c a b`. Thin application of `ucf_cw_rev` (Shared/BasSum.lean, cleanup #4947). -/
theorem bas_cw_add {c a b : P} (h : cw c a b ≠ 0) : cw c b a = 2 * Real.pi - cw c a b :=
  ucf_cw_rev h

/-- For a non-Co-radial finite set `S`, the clockwise angle from `y` to `cwSeq S y i` strictly increases with `i` while `i + 1 < S.card`. -/
theorem bas_mono {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) {i : ℕ}
    (hi : i + 1 < S.card) :
    cw (center S) y (cwSeq S y i) < cw (center S) y (cwSeq S y (i + 1)) := by
  exact ucf_cw_mono hC hy hi

/-- The clockwise angle from `y` to `cwSeq S y i` equals the telescoping sum of the consecutive clockwise gaps along `cwSeq S y` up to `i`, for `i < S.card`. Thin application of `ucf_cw_partial` (Shared/BasSum.lean, cleanup #4863). -/
theorem bas_partial {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) :
    ∀ i, i < S.card → cw (center S) y (cwSeq S y i) =
      ∑ l ∈ Finset.range i, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
  ucf_cw_partial hC hy

/-- In a non-Co-radial set `S` with at least two points, the clockwise gaps around `cwSeq S y` sum to `2 * π`. -/
theorem bas_sum {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) (h2 : 2 ≤ S.card) :
    ∑ l ∈ Finset.range S.card, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      2 * Real.pi := by
  exact ucf_cw_sum hC hy h2

/-- Squared Euclidean norm of a plane point `v : P` in coordinates: `‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2`. -/
theorem bas_normsq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]


/-- When `a` and `b` are distinct from `c`, the cosine of the Euclidean angle `a c b` equals the cosine of the clockwise angle `cw c a b`. Thin application of `ucf_cos_cw` (Shared/BasCosCw.lean, cleanup #4976). -/
theorem bas_cos_cw {c a b : P} (ha : a ≠ c) (hb : b ≠ c) :
    Real.cos (EuclideanGeometry.angle a c b) = Real.cos (cw c a b) :=
  ucf_cos_cw ha hb

/-- For a nonempty set `S`, equal angle sequences `alphaSeq S z = alphaSeq S y` imply equal initial angles to the clockwise next points: `theta S z (cwNext S z) = theta S y (cwNext S y)`. -/
theorem bas_theta0 {S : Finset P} (hpos : 0 < S.card) {z y : P}
    (hal : alphaSeq S z = alphaSeq S y) :
    theta S z (cwNext S z) = theta S y (cwNext S y) :=
  ucf_theta0 hpos hal

/-! ## Period 2 -/

/-- If a list `A` is invariant under rotation by 2 (`A.rotate 2 = A`), then its rotation by any `i` equals its rotation by `i % 2`. -/
theorem bas_rot_mod {A : List ℝ} (h : A.rotate 2 = A) (i : ℕ) : A.rotate i = A.rotate (i % 2) := by
  have hk : ∀ k j, A.rotate (j + 2 * k) = A.rotate j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [show j + 2 * (k + 1) = 2 + (j + 2 * k) by ring, ← List.rotate_rotate, h, ih]
  conv_lhs => rw [← Nat.mod_add_div i 2]
  exact hk _ _

/-- For a non-Co-radial set `S` with `period S = 2` and any `w ∈ S`, the angle sequence of `w` is fixed by rotation by 2 but not by rotation by 1. -/
theorem bas_rot {S : Finset P} (hC : ¬ IsCoRadial S) (hp : period S = 2) {w : P} (hw : w ∈ S) :
    (alphaSeq S w).rotate 2 = alphaSeq S w ∧ (alphaSeq S w).rotate 1 ≠ alphaSeq S w := by
  obtain ⟨A, hA⟩ : ∃ A, alphaSeq S w = A := ⟨_, rfl⟩
  rw [hA]
  have hI : ∀ i, A.rotate i ∈ S.image (alphaSeq S) := fun i => by
    rw [← hA, ← ucf_alpha_rot hC hw i]; exact Finset.mem_image_of_mem _ (fc_seq_mem hw i)
  have hJ : ∀ L ∈ S.image (alphaSeq S), ∃ i, L = A.rotate i := by
    intro L hL
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hw hz
    exact ⟨i, by rw [ucf_alpha_rot hC hw i, hA]⟩
  unfold period at hp
  have h1 : A.rotate 1 ≠ A := by
    intro h1
    have hall : ∀ i, A.rotate i = A := by
      intro i
      induction i with
      | zero => exact List.rotate_zero A
      | succ i ih => rw [← List.rotate_rotate, ih, h1]
    have hsub : S.image (alphaSeq S) ⊆ {A} := by
      intro L hL
      obtain ⟨i, rfl⟩ := hJ L hL
      rw [hall]; exact Finset.mem_singleton_self _
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  refine ⟨?_, h1⟩
  by_contra h2
  have hsub : ({A, A.rotate 1, A.rotate 2} : Finset (List ℝ)) ⊆ S.image (alphaSeq S) := by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl
    · simpa using hI 0
    · exact hI 1
    · exact hI 2
  have h12 : A.rotate 1 ≠ A.rotate 2 := by
    intro h
    apply h1
    rw [show A.rotate 2 = (A.rotate 1).rotate 1 by rw [List.rotate_rotate]] at h
    exact List.rotate_eq_rotate.1 h.symm
  have hcard : ({A, A.rotate 1, A.rotate 2} : Finset (List ℝ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h1, Ne.symm h2⟩
  have := Finset.card_le_card hsub
  omega

/-- Period 2 (copy of `p4e_gapw` with shift 2): every clockwise gap is its angle and two
consecutive gaps sum to `2π/m` where `n = 2m`. -/
theorem bas_gap {S : Finset P} {m : ℕ} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hm : S.card = 2 * m) {y : P} (hy : y ∈ S) (hB2 : (alphaSeq S y).rotate 2 = alphaSeq S y) :
    ∀ l, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) +
      cw (center S) (cwSeq S y (l + 1)) (cwSeq S y (l + 1 + 1)) = 2 * Real.pi / m := by
  have hzS : ∀ l, cwSeq S y l ∈ S := fun l => fc_seq_mem hy l
  have hnext : ∀ l, cwSeq S y (l + 1) ≠ cwSeq S y l := by
    intro l
    have he : (S.erase (cwSeq S y l)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hzS l)]; omega
    rw [fc_seq_succ S y l]
    exact Finset.ne_of_mem_erase (fc_next_spec he).1
  have hzc : ∀ l, cwSeq S y l ≠ center S := fun l =>
    fc_ne_center hC (hzS l) (hzS (l + 1)) (hnext l).symm
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ l, w l = cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = theta S (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hwpos : ∀ l, 0 < w l := by
    intro l
    rw [hw]
    refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hnext l ?_)
    exact (fc_inj hC (hzS l) (hzS (l + 1)) h0.symm).symm
  have hwlt : ∀ l, w l < 2 * Real.pi := fun l => by rw [hw]; exact (fc_cw_mem _ _ _).2
  have ht0 : ∀ l, 0 ≤ t l := fun l => by rw [ht]; exact EuclideanGeometry.angle_nonneg _ _ _
  have htpi : ∀ l, t l ≤ Real.pi := fun l => by
    rw [ht]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hcos : ∀ l, Real.cos (w l) = Real.cos (t l) := by
    intro l
    rw [hw, ht]
    exact (bas_cos_cw (hzc l) (hzc (l + 1))).symm
  have hper : ∀ l, cwSeq S y (l + S.card) = cwSeq S y l := by
    intro l
    rw [← ucf_seq_mod hC hy (l + S.card), Nat.add_mod_right, ucf_seq_mod hC hy l]
  have hrot : ∀ l, (alphaSeq S y).rotate (l + 2) = (alphaSeq S y).rotate l := by
    intro l
    rw [show l + 2 = 2 + l by omega, ← List.rotate_rotate, hB2]
  have hpos : 0 < S.card := by omega
  have ht2 : ∀ l, t (l + 2) = t l := by
    intro l
    rw [ht, ht, fc_seq_succ S y (l + 2), fc_seq_succ S y l]
    apply bas_theta0 hpos
    rw [ucf_alpha_rot hC hy, ucf_alpha_rot hC hy, hrot]
  have htN : ∀ l, t (l + S.card) = t l := by
    intro l
    rw [ht, ht, show l + S.card + 1 = l + 1 + S.card by omega, hper, hper]
  have hwt : ∀ l, w l ≤ Real.pi → w l = t l := fun l h =>
    Real.injOn_cos ⟨(hwpos l).le, h⟩ ⟨ht0 l, htpi l⟩ (hcos l)
  have hsumN : ∑ l ∈ Finset.range S.card, w l = 2 * Real.pi := by
    rw [← bas_sum hC hy (by omega)]
    exact Finset.sum_congr rfl (fun l _ => hw l)
  have hle : ∀ l < S.card, w l ≤ Real.pi := by
    intro l hl
    by_contra hgt
    push Not at hgt
    have hc2 : t l = 2 * Real.pi - w l := by
      apply Real.injOn_cos ⟨ht0 l, htpi l⟩ ⟨by linarith [hwlt l], by linarith⟩
      rw [Real.cos_two_pi_sub, hcos]
    obtain ⟨l', hl'N, hl'ne, htl'⟩ : ∃ l', l' < S.card ∧ l' ≠ l ∧ t l' = t l := by
      by_cases h4 : l + 2 < S.card
      · exact ⟨l + 2, h4, by omega, ht2 l⟩
      · refine ⟨l + 2 - S.card, by omega, by omega, ?_⟩
        rw [← htN (l + 2 - S.card), show l + 2 - S.card + S.card = l + 2 by omega, ht2]
    have hpair : 2 * Real.pi ≤ w l + w l' := by
      by_cases hw' : w l' ≤ Real.pi
      · rw [hwt l' hw', htl', hc2]; linarith
      · push Not at hw'; linarith
    have hlm : l ∈ Finset.range S.card := Finset.mem_range.2 hl
    have hl'm : l' ∈ (Finset.range S.card).erase l :=
      Finset.mem_erase.2 ⟨hl'ne, Finset.mem_range.2 hl'N⟩
    have hne : (((Finset.range S.card).erase l).erase l').Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hl'm, Finset.card_erase_of_mem hlm,
        Finset.card_range]; omega
    have hrest : 0 < ∑ i ∈ ((Finset.range S.card).erase l).erase l', w i :=
      Finset.sum_pos (fun i _ => hwpos i) hne
    rw [← Finset.add_sum_erase (Finset.range S.card) w hlm,
      ← Finset.add_sum_erase ((Finset.range S.card).erase l) w hl'm] at hsumN
    linarith
  have hwall : ∀ l, w l = t l := by
    intro l
    have hmod : w l = w (l % S.card) := by
      rw [hw, hw, fc_seq_succ S y l, fc_seq_succ S y (l % S.card), ucf_seq_mod hC hy l]
    apply hwt
    rw [hmod]
    exact hle _ (Nat.mod_lt _ hpos)
  have hw2 : ∀ l, w (l + 2) = w l := fun l => by rw [hwall, hwall, ht2]
  have hw2j : ∀ i r, w (2 * i + r) = w r := by
    intro i r
    induction i with
    | zero => simp
    | succ i ih => rw [show 2 * (i + 1) + r = 2 * i + r + 2 by ring, hw2, ih]
  have hsum2 : ∀ i, ∑ l ∈ Finset.range (2 * i), w l = i * (w 0 + w 1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h0 : w (2 * i) = w 0 := by simpa using hw2j i 0
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, h0, hw2j i 1]
      push_cast; ring
  have hs : (m : ℝ) * (w 0 + w 1) = 2 * Real.pi := by
    rw [← hsum2 m, ← hm, hsumN]
  have hm0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    exact_mod_cast this.ne'
  have hs' : w 0 + w 1 = 2 * Real.pi / m := by
    rw [eq_div_iff hm0]; linear_combination hs
  have hpair : ∀ l, w l + w (l + 1) = w 0 + w 1 := by
    intro l
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · have e1 : l = 2 * (l / 2) + 0 := by omega
      have e2 : l + 1 = 2 * (l / 2) + 1 := by omega
      rw [e2, hw2j, e1, hw2j]
    · have e1 : l = 2 * (l / 2) + 1 := by omega
      have e2 : l + 1 = 2 * (l / 2 + 1) + 0 := by omega
      rw [e2, hw2j, e1, hw2j]; ring
  intro l
  rw [← hw l, ← hw (l + 1), hpair l, hs']

/-- Two steps on at clockwise angle `θ ∈ (0, 2π)` given by the two gaps. -/
theorem bas_cw2 {c a b d : P} {θ : ℝ} (hθ : θ < 2 * Real.pi)
    (h : cw c a b + cw c b d = θ) : cw c a d = θ := by
  have htr := fc_cw_trans c a b d
  have h1 := fc_cw_mem c a b
  have h2 := fc_cw_mem c b d
  have h3 := fc_cw_mem c a d
  by_cases hX : 0 ≤ cw c a d - cw c a b
  · rw [fc_tm_nonneg hX (by linarith)] at htr; linarith
  · push Not at hX
    rw [fc_tm_neg (by linarith) hX] at htr; linarith

/-- A point at clockwise angle `θ` from `a` is a positive multiple of the clockwise rotation of
`a - c` by `θ`. -/
theorem bas_rotv {c a b : P} (ha : a ≠ c) (hb : b ≠ c) (θ : ℝ) (h : cw c a b = θ) :
    ∃ s : ℝ, 0 < s ∧ b - c = s •
      !₂[Real.cos θ * (a - c).ofLp 0 + Real.sin θ * (a - c).ofLp 1,
        -Real.sin θ * (a - c).ofLp 0 + Real.cos θ * (a - c).ofLp 1] := by
  have hnu : 0 < ‖a - c‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have hnv : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have hza : (⟨(a - c).ofLp 0, (a - c).ofLp 1⟩ : ℂ) ≠ 0 := by
    intro h0; apply hnu.ne'; rw [← ucf_cplx_norm, h0, norm_zero]
  have hzb : (⟨(b - c).ofLp 0, (b - c).ofLp 1⟩ : ℂ) ≠ 0 := by
    intro h0; apply hnv.ne'; rw [← ucf_cplx_norm, h0, norm_zero]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, argAt c b = argAt c a - θ + k * (2 * Real.pi) := by
    refine ⟨-toIcoDiv Real.two_pi_pos 0 (argAt c a - argAt c b), ?_⟩
    have e := h
    unfold cw at e
    rw [toIcoMod] at e
    simp only [zsmul_eq_mul] at e
    push_cast
    linarith
  have hcos : Real.cos (argAt c b) = Real.cos (argAt c a - θ) := by
    rw [hk]; exact Real.cos_add_int_mul_two_pi _ _
  have hsin : Real.sin (argAt c b) = Real.sin (argAt c a - θ) := by
    rw [hk]; exact Real.sin_add_int_mul_two_pi _ _
  rw [Real.cos_sub] at hcos
  rw [Real.sin_sub] at hsin
  unfold argAt at hcos hsin
  rw [Complex.cos_arg hzb, Complex.cos_arg hza, Complex.sin_arg, ucf_cplx_norm, ucf_cplx_norm] at hcos
  rw [Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hza, ucf_cplx_norm, ucf_cplx_norm] at hsin
  refine ⟨‖b - c‖ / ‖a - c‖, div_pos hnv hnu, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul] at hcos ⊢
    field_simp at hcos ⊢
    simp
    simp only [PiLp.sub_apply] at hcos
    linear_combination hcos
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul] at hsin ⊢
    field_simp at hsin ⊢
    simp
    simp only [PiLp.sub_apply] at hsin
    linear_combination hsin

/-- A Biangular set (period 2) that is not Co-radial and not Half-disk, read clockwise from any
point `x`: `n` is even, the sequence is `n`-periodic and covers the set, its points of even index
are exactly those with the angle sequence of `x`, two consecutive gaps sum to `4π/n`, and the point
two steps on is the clockwise rotation by `4π/n` of the current one, scaled from the centre. -/
theorem bas_struct {T : Finset P} (h6 : 6 ≤ T.card) (hC : ¬ IsCoRadial T) (hc : center T ∉ T)
    (hH : ¬ IsHalfDisk T) (hB : IsBiangular T) {x : P} (hx : x ∈ T) :
    Even T.card ∧
    (∀ l, cwSeq T x (l + T.card) = cwSeq T x l) ∧
    (∀ l, cwSeq T x l ∈ T) ∧
    (∀ p ∈ T, ∃ l, cwSeq T x l = p) ∧
    (∀ l, (alphaSeq T (cwSeq T x l) = alphaSeq T x ↔ Even l)) ∧
    (∀ l, cw (center T) (cwSeq T x l) (cwSeq T x (l + 1)) +
        cw (center T) (cwSeq T x (l + 1)) (cwSeq T x (l + 2)) = 4 * Real.pi / (T.card : ℝ)) ∧
    (∀ l, ∃ s : ℝ, 0 < s ∧ cwSeq T x (l + 2) - center T = s •
      !₂[Real.cos (4 * Real.pi / (T.card : ℝ)) * (cwSeq T x l - center T).ofLp 0 +
          Real.sin (4 * Real.pi / (T.card : ℝ)) * (cwSeq T x l - center T).ofLp 1,
        -Real.sin (4 * Real.pi / (T.card : ℝ)) * (cwSeq T x l - center T).ofLp 0 +
          Real.cos (4 * Real.pi / (T.card : ℝ)) * (cwSeq T x l - center T).ofLp 1]) := by
  have _hH : ¬ IsHalfDisk T := hH
  have hp : period T = 2 := hB
  obtain ⟨h2, h1⟩ := bas_rot hC hp hx
  have hlen : (alphaSeq T x).length = T.card := List.length_ofFn
  have hev : T.card % 2 = 0 := by
    have e := List.rotate_length (alphaSeq T x)
    rw [hlen, bas_rot_mod h2] at e
    rcases Nat.mod_two_eq_zero_or_one T.card with h | h
    · exact h
    · rw [h] at e; exact absurd e h1
  obtain ⟨m, hm⟩ : ∃ m, T.card = 2 * m := ⟨T.card / 2, by omega⟩
  have hper : ∀ l, cwSeq T x (l + T.card) = cwSeq T x l := by
    intro l
    rw [← ucf_seq_mod hC hx (l + T.card), Nat.add_mod_right, ucf_seq_mod hC hx l]
  have hn6 : (6 : ℝ) ≤ T.card := by exact_mod_cast h6
  have hgap : ∀ l, cw (center T) (cwSeq T x l) (cwSeq T x (l + 1)) +
      cw (center T) (cwSeq T x (l + 1)) (cwSeq T x (l + 2)) = 4 * Real.pi / (T.card : ℝ) := by
    intro l
    have e := bas_gap (by omega) hC hm hx h2 l
    rw [show l + 1 + 1 = l + 2 by omega] at e
    rw [e, hm]
    have hm0 : (m : ℝ) ≠ 0 := by
      have : 0 < m := by omega
      exact_mod_cast this.ne'
    push_cast
    field_simp
    ring
  have hlt : 4 * Real.pi / (T.card : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  refine ⟨Nat.even_iff.2 hev, hper, fun l => fc_seq_mem hx l, fun p hp => ?_, ?_, hgap, ?_⟩
  · obtain ⟨i, -, hi⟩ := ucf_seq_surj hC hx hp
    exact ⟨i, hi⟩
  · intro l
    rw [ucf_alpha_rot hC hx, bas_rot_mod h2, Nat.even_iff]
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · rw [h]; simp
    · rw [h]; simp [h1]
  · intro l
    have hzc : ∀ k, cwSeq T x k ≠ center T := fun k h => hc (h ▸ fc_seq_mem hx k)
    exact bas_rotv (hzc l) (hzc (l + 2)) _ (bas_cw2 hlt (hgap l))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
