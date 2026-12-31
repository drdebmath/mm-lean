module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacQuarters
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarBasics
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolyAngles
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridMul

@[expose] public section

/-!
# Shared fact: the half-step polygon is symmetric about the cut axis

Helper (no paper statement; Flocchini2017Uniform, Section 4.1, pp. 25-27 supplies the context).
The proof of `lac_halfstep_symmetry` was repeated in four files of `Survey/UniformCircleFormation`
(`AsyncManyLinkAxisCut`, `AsyncManyLinkSymMeanCases`, `AsyncManyLinkSymMiddleCase3`,
`AsyncManyLinkSymMiddleCase4`), each over its own suffixed depth, grid and polygon definitions, which
are all definitionally equal to the ones here (cleanup task #6548). Each file keeps its name as a
one-line application. Each of the four files now keeps its suffixed names as one-line aliases of the
definitions here, and its helper lemmas as one-line applications of the `ulhs_*`
lemmas below (cleanup task #6560).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_halfstep_symmetry` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The depth of an angle `q`, folded into `[0, Real.pi / 2]` by quarter: `q` if `q ≤ Real.pi / 2`, `Real.pi - q` if `q ≤ Real.pi`, `q - Real.pi` if `q ≤ 3 * Real.pi / 2`, and `2 * Real.pi - q` otherwise. -/
noncomputable def ulhsDepth (q : ℝ) : ℝ :=
  if q ≤ Real.pi / 2 then q
  else if q ≤ Real.pi then Real.pi - q
  else if q ≤ 3 * Real.pi / 2 then q - Real.pi
  else 2 * Real.pi - q

/-- The representative of a depth `d` in the quarter containing `q`: `d` if `q ≤ Real.pi / 2`, `Real.pi - d` if `q ≤ Real.pi`, `Real.pi + d` if `q ≤ 3 * Real.pi / 2`, and `2 * Real.pi - d` otherwise. -/
noncomputable def ulhsEnd (q d : ℝ) : ℝ :=
  if q ≤ Real.pi / 2 then d
  else if q ≤ Real.pi then Real.pi - d
  else if q ≤ 3 * Real.pi / 2 then Real.pi + d
  else 2 * Real.pi - d

/-- Every angle `q` lies in one of the four quarters, and in that quarter `ulhsDepth q` and `ulhsEnd q d` take the corresponding forms: either `q = ulhsDepth q` and `ulhsEnd q d = d`, or `q = Real.pi - ulhsDepth q` and `ulhsEnd q d = Real.pi - d`, or `q = Real.pi + ulhsDepth q` and `ulhsEnd q d = Real.pi + d`, or `q = 2 * Real.pi - ulhsDepth q` and `ulhsEnd q d = 2 * Real.pi - d`. -/
theorem ulhs_quarters (q d : ℝ) :
    (q = ulhsDepth q ∧ ulhsEnd q d = d) ∨
    (q = Real.pi - ulhsDepth q ∧ ulhsEnd q d = Real.pi - d) ∨
    (q = Real.pi + ulhsDepth q ∧ ulhsEnd q d = Real.pi + d) ∨
    (q = 2 * Real.pi - ulhsDepth q ∧ ulhsEnd q d = 2 * Real.pi - d) :=
  ucf_lac_quarters ulhsDepth ulhsEnd (fun _ => rfl) (fun _ _ => rfl) q d


/-- The depth of an angle in `[0, 2 * Real.pi]` lies in `[0, Real.pi / 2]`: if `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`, then `0 ≤ ulhsDepth q` and `ulhsDepth q ≤ Real.pi / 2`. -/
theorem ulhs_depth_bounds {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    0 ≤ ulhsDepth q ∧ ulhsDepth q ≤ Real.pi / 2 := by
  unfold ulhsDepth
  split_ifs <;> constructor <;> linarith


/-- The absolute sine of an angle in `[0, 2 * Real.pi]` is the sine of its depth: if `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`, then `|Real.sin q| = Real.sin (ulhsDepth q)`. -/
theorem ulhs_abs_sin_depth {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    |Real.sin q| = Real.sin (ulhsDepth q) := by
  obtain ⟨hd0, hd1⟩ := ulhs_depth_bounds h0 h2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos])
  rcases ulhs_quarters q 0 with ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩
  all_goals
    conv_lhs => rw [hq]
    simp [Real.sin_add, Real.sin_sub, Real.sin_pi, Real.cos_pi, Real.sin_two_pi,
      Real.cos_two_pi, abs_of_nonneg hs]

/-- The value `lineDist c (lacPolar 0 s a) x` (the distance from `x` to the line through `c` in direction `lacPolar 0 s a`, scaled by the length `s` of that direction) is `(s * r) * Real.sin (ulhsDepth (cw c (lacPolar c r a) x))`, provided `hr : 0 < r`, `hs : 0 < s` and `hx : ‖x - c‖ = r`. -/
theorem ulhs_line_depth {c x : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x =
      (s * r) * Real.sin (ulhsDepth (cw c (lacPolar c r a) x)) := by
  let q := cw c (lacPolar c r a) x
  have hx' : x = lacPolar c r (a - q) := ucf_lac_polar_of_cw hr hx a
  have he : cross (lacPolar 0 s a) (lacPolar c r (a - q) - c) =
      -(s * r) * Real.sin q := by
    simp [lacPolar, cross, Real.cos_sub, Real.sin_sub]
    linear_combination (-(s * r) * Real.sin q) * Real.sin_sq_add_cos_sq a
  change lineDist c (lacPolar 0 s a) x = (s * r) * Real.sin (ulhsDepth q)
  conv_lhs => rw [hx']
  rw [lineDist, he, abs_mul, abs_neg, abs_of_pos (mul_pos hs hr),
    ulhs_abs_sin_depth (fc_cw_mem _ _ _).1 (fc_cw_mem _ _ _).2.le]


/-- The `k`-th step of the `n`-point grid: `2 * (k : ℝ) * Real.pi / n`. -/
noncomputable def ulhsStep (n k : ℕ) : ℝ :=
  2 * (k : ℝ) * Real.pi / n

/-- The `k`-th grid angle for `n` points: `Real.pi / n + ulhsStep n k`, i.e. the odd multiples of `Real.pi / n`. -/
noncomputable def ulhsGrid (n k : ℕ) : ℝ :=
  Real.pi / n + ulhsStep n k

/-- The `k`-th grid angle `ulhsGrid n k` is the odd multiple `(2 * (k : ℝ) + 1) * (Real.pi / n)` of `Real.pi / n`. -/
theorem ulhs_grid_mul (n k : ℕ) :
    ulhsGrid n k = (2 * (k : ℝ) + 1) * (Real.pi / n) :=
  ucf_lac_grid_mul n k (by unfold ulhsGrid ulhsStep; rfl)

/-- For `0 < n` and `k < n`, the `k`-th grid angle `ulhsGrid n k` lies between the first and last odd multiples of `Real.pi / n`: `Real.pi / n ≤ ulhsGrid n k ≤ 2 * Real.pi - Real.pi / n`. -/
theorem ulhs_grid_bounds {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    Real.pi / n ≤ ulhsGrid n k ∧ ulhsGrid n k ≤ 2 * Real.pi - Real.pi / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
  have hd := (div_pos Real.pi_pos hnR).le
  have he : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  rw [ulhs_grid_mul]
  constructor
  · have h := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 2 * (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]) hd
    simpa only [one_mul] using h
  · have h := mul_le_mul_of_nonneg_right (show 2 * (k : ℝ) + 1 ≤ 2 * n - 1 by linarith) hd
    linarith only [h, he]

/-- For `0 < n` and `k < n`, with `n` even in the form `n = 2 * (n / 2)`, the depth `ulhsDepth (ulhsGrid n k)` of the `k`-th grid angle is at least the grid spacing `Real.pi / n`. -/
theorem ulhs_grid_depth {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (heven : n = 2 * (n / 2)) : Real.pi / n ≤ ulhsDepth (ulhsGrid n k) := by
  obtain ⟨hl, hu⟩ := ulhs_grid_bounds hn hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := (div_pos Real.pi_pos hnR).le
  have he : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  have hm : Real.pi / n ≤ Real.pi - ulhsGrid n k ∨
      Real.pi / n ≤ ulhsGrid n k - Real.pi := by
    rw [ulhs_grid_mul]
    by_cases h : k < n / 2
    · left
      have hN : (2 : ℝ) * k + 2 ≤ n := by
        exact_mod_cast (show 2 * k + 2 ≤ n by omega)
      have hh := mul_le_mul_of_nonneg_right hN hd
      linarith only [hh, he]
    · right
      have hN : (n : ℝ) ≤ 2 * k := by
        exact_mod_cast (show n ≤ 2 * k by omega)
      have hh := mul_le_mul_of_nonneg_right hN hd
      linarith only [hh, he]
  unfold ulhsDepth
  split_ifs <;> rcases hm with hm | hm <;> linarith

/-- For `0 < n` and `k < n`, reversing the index sends the `k`-th grid angle to its mirror about `Real.pi`: `ulhsGrid n (n - 1 - k) = 2 * Real.pi - ulhsGrid n k`. -/
theorem ulhs_grid_reverse {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    ulhsGrid n (n - 1 - k) = 2 * Real.pi - ulhsGrid n k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ulhs_grid_mul, ulhs_grid_mul, Nat.cast_sub (show k ≤ n - 1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  field_simp [hnR.ne']
  ring


noncomputable abbrev ulhsPoly (c : P) (r φ : ℝ) (n : ℕ) : Finset P :=
  (Finset.range n).image (polyVertex c r φ n)

/-- For `r > 0` and `0 < n`, the clockwise angles `cw c b z` of the points `z` of `ulhsPoly c r φ n` are exactly the angles `cw c b (polyVertex c r φ n j) + ulhsStep n k` for `k < n`, provided `polyVertex c r φ n j` is a starting vertex in the sense of `h`: either it has minimal `cw c b`-angle among the polygon, or every step from it stays strictly below `2 * Real.pi`. -/
theorem ulhs_poly_angles {c b : P} {r : ℝ} (hr : 0 < r)
    (φ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (h : (∀ z ∈ ulhsPoly c r φ n, cw c b (polyVertex c r φ n j) ≤ cw c b z) ∨
      ∀ k < n, cw c b (polyVertex c r φ n j) + ulhsStep n k < 2 * Real.pi) :
    ∀ u : ℝ, (∃ z ∈ ulhsPoly c r φ n, cw c b z = u) ↔
      ∃ k < n, u = cw c b (polyVertex c r φ n j) + ulhsStep n k := by
  exact ucf_lac_poly_angles hn _ _ j
    (fun k hk => by unfold ulhsStep; exact acc_poly_w c hr φ hn j hk)
    (acc_poly_img c hr φ hn j).symm (fun x w => acc_cw_cases c b x w) h

/-- The half-step regular polygon `B := ulhsPoly c r (a - Real.pi / n) n` (with `r > 0`, `s > 0`, `5 ≤ n` and `n` even) is symmetric about the line through `c` in direction `lacPolar 0 s a`: its image under the reflection in that line is itself, no point of `B` lies on the line, and the clockwise angles from `lacPolar c r a` of its points are exactly the grid angles `ulhsGrid n k`, `k < n`. -/
theorem ucf_lac_halfstep_symmetry {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) {n : ℕ} (hn : 5 ≤ n)
    (heven : n = 2 * (n / 2)) :
    let B := ulhsPoly c r (a - Real.pi / n) n
    let q := cw c (lacPolar c r a)
    let f := reflect c (lacPolar 0 s a)
    B.image f = B ∧ (∀ t ∈ B, ¬ OnLine c (lacPolar 0 s a) t) ∧
      ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = ulhsGrid n k := by
  dsimp only
  let δ := Real.pi / n
  let B := ulhsPoly c r (a - δ) n
  let q := cw c (lacPolar c r a)
  let f := reflect c (lacPolar 0 s a)
  change B.image f = B ∧ (∀ t ∈ B, ¬ OnLine c (lacPolar 0 s a) t) ∧
    ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = ulhsGrid n k
  have hn0 : 0 < n := by omega
  obtain ⟨hδ0, hδ1⟩ := ucf_lac_delta_bounds (show 3 ≤ n by omega)
  have hbase : q (polyVertex c r (a - δ) n 0) = δ := by
    change cw c (lacPolar c r a)
      (lacPolar c r (a - δ + 2 * Real.pi * (0 : ℕ) / n)) = δ
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [lac_polar_cw c hr, show a - (a - δ) = δ by ring]
    exact fc_tm_nonneg hδ0.le (by linarith [Real.pi_pos])
  have hg : ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = ulhsGrid n k := by
    have hb : ∀ k < n, q (polyVertex c r (a - δ) n 0) + ulhsStep n k < 2 * Real.pi := by
      intro k hk
      rw [hbase, ← show ulhsGrid n k = δ + ulhsStep n k from rfl]
      exact (ulhs_grid_bounds hn0 hk).2.trans_lt (by linarith)
    intro u
    have hg' := ulhs_poly_angles (b := lacPolar c r a) hr (a - δ) hn0 0 (Or.inr hb) u
    change (∃ z ∈ B, q z = u) ↔
      ∃ k < n, u = q (polyVertex c r (a - δ) n 0) + ulhsStep n k at hg'
    simpa only [hbase, ulhsGrid] using hg'
  have hnB : ∀ x ∈ B, ‖x - c‖ = r := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact acc_poly_norm c hr.le _ n j
  have hmap : ∀ x ∈ B, f x ∈ B ∧ q (f x) = 2 * Real.pi - q x := by
    intro x hx
    obtain ⟨k, hk, hq⟩ := (hg _).1 ⟨x, hx, rfl⟩
    have hx0 : 0 < q x := by
      rw [hq]
      exact hδ0.trans_le (ulhs_grid_bounds hn0 hk).1
    obtain ⟨hfn, hfq⟩ := ucf_lac_reflected_cw hr hs (hnB x hx) a hx0
    change ‖f x - c‖ = r at hfn
    change q (f x) = 2 * Real.pi - q x at hfq
    obtain ⟨z, hz, hzq⟩ := (hg (2 * Real.pi - q x)).2
      ⟨n - 1 - k, by omega, by rw [hq, ulhs_grid_reverse hn0 hk]⟩
    have hEq : f x = z := mlg_eq_of_cw (hfn.trans (hnB z hz).symm) (hfq.trans hzq.symm)
    exact ⟨hEq ▸ hz, hfq⟩
  refine ⟨?_, ?_, hg⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact (hmap z hz).1
    · intro hx
      obtain ⟨hy, hyq⟩ := hmap x hx
      obtain ⟨hz, hzq⟩ := hmap (f x) hy
      exact Finset.mem_image.2 ⟨f x, hy,
        mlg_eq_of_cw ((hnB _ hz).trans (hnB x hx).symm) (show q (f (f x)) = q x by linarith)⟩
  · intro x hx hline
    obtain ⟨k, hk, hq⟩ := (hg _).1 ⟨x, hx, rfl⟩
    have hd0 : 0 < ulhsDepth (q x) := by
      rw [hq]
      exact hδ0.trans_le (ulhs_grid_depth hn0 hk heven)
    have hd1 := (ulhs_depth_bounds (fc_cw_mem c (lacPolar c r a) x).1
      (fc_cw_mem c (lacPolar c r a) x).2.le).2
    have hz : lineDist c (lacPolar 0 s a) x = 0 := by
      simpa [lineDist, OnLine] using hline
    rw [ulhs_line_depth hr hs (hnB x hx) a] at hz
    exact (mul_pos (mul_pos hs hr)
      (Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos]))).ne' hz

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
