module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfstepSymmetry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridEndCommon
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMeanOrder
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacSortedIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfCard
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacEndData
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacQuarters
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarBasics
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacCircleAngles
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolyAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridMul
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankFirst
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinDepthLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinRank
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacNearerEndCommon

@[expose] public section

/-!
# The mean-angle target map in both symmetric cases

Flocchini2017Uniform.arxiv.pdf, §4.1 pp. 25–26 (third and fourth cases of the point-target
correspondence) and Lemma 5.3.11 pp. 66–67. Subtask of #998.

For a Valid set `S` on its SEC with an axis, `primeSet S = S` and `σ = id`.

* Third case (an occupied axis): every on-axis point is its own mean target
  (`symMeanTarget_onAxis`), and the mean targets form a regular polygon in order
  (`symMeanTarget_order`).
* Fourth case (no point on an axis): cut at the axis ray `b`. Reflection pairs the clockwise
  angles from `b` (`q`, `2π - q`), so they sum to `nπ`. By `acc_cw_cases`, the angle sum from a
  point `x` of rank `k` is `nπ - n q(x) + 2πk`, so its mean target lies `(2k+1)π/n` clockwise
  from `b` (`smc_key`). The mean targets are therefore the rank-matching vertices of the
  half-step polygon used in `AsyncManyLinkAxisCut.lac_unoccupied_exists`. The nearest-vertex
  guard then follows from that file's end-point comparison (`lac_best_end`).

The private helpers `lac_*` repeat those of `AsyncManyLinkAxisCut` for this file's names `lacDepth`,
`LacAngles`, `lacPoly`, … (`lacDepth`, `lacEnd`, `lacStep`, `lacGrid`, `lacPoly` are aliases of the
`ulhs*` definitions in `Shared/LacHalfstepSymmetry.lean`); the lemmas that mention none of these definitions are shared in
`Shared/LacPolarBasics.lean`.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 pp. 25–26, mean target `(2k+1)π/n` from the cut | `smc_key` | PROVED |
| §4.1 pp. 25–26, cases 3 and 4 for the mean-angle map | `symMeanTarget_isTargetMap` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Restated from `AsyncManyLinkAxisCut` (private there) -/


/-- The depth of an angle `q`: its distance, measured along the circle, to the nearest multiple of `Real.pi`. It folds `q` into `[0, Real.pi / 2]` by the four quarter-circle cases, returning `q`, `Real.pi - q`, `q - Real.pi`, or `2 * Real.pi - q`. -/
noncomputable abbrev lacDepth_AsyncManyLinkSymMeanCases (q : ℝ) : ℝ :=
  ulhsDepth q

/-- The end-point angle corresponding to a depth `d` for an angle `q` in the same quarter as `q`. It returns `d`, `Real.pi - d`, `Real.pi + d`, or `2 * Real.pi - d`, according as `q` lies in the first, second, third, or fourth quarter-circle. -/
noncomputable abbrev lacEnd_AsyncManyLinkSymMeanCases (q d : ℝ) : ℝ :=
  ulhsEnd q d

/-- Every pair `q` and `d` lies in one of the four quarter cases: `q` is `lacDepth q`, `Real.pi - lacDepth q`, `Real.pi + lacDepth q`, or `2 * Real.pi - lacDepth q`, and in the corresponding case `lacEnd q d` is `d`, `Real.pi - d`, `Real.pi + d`, or `2 * Real.pi - d`. -/
private theorem lac_quarters (q d : ℝ) :
    (q = lacDepth_AsyncManyLinkSymMeanCases q ∧ lacEnd_AsyncManyLinkSymMeanCases q d = d) ∨
    (q = Real.pi - lacDepth_AsyncManyLinkSymMeanCases q ∧ lacEnd_AsyncManyLinkSymMeanCases q d = Real.pi - d) ∨
    (q = Real.pi + lacDepth_AsyncManyLinkSymMeanCases q ∧ lacEnd_AsyncManyLinkSymMeanCases q d = Real.pi + d) ∨
    (q = 2 * Real.pi - lacDepth_AsyncManyLinkSymMeanCases q ∧ lacEnd_AsyncManyLinkSymMeanCases q d = 2 * Real.pi - d) := ulhs_quarters q d

/-- For an angle `q` in the closed interval `[0, 2 * Real.pi]`, its depth `lacDepth q` lies in `[0, Real.pi / 2]`. The hypotheses are `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`. -/
private theorem lac_depth_bounds {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    0 ≤ lacDepth_AsyncManyLinkSymMeanCases q ∧ lacDepth_AsyncManyLinkSymMeanCases q ≤ Real.pi / 2 := ulhs_depth_bounds h0 h2

/-- For an angle `q` strictly between `0` and `2 * Real.pi` and different from `Real.pi`, its depth is strictly positive. The hypotheses are `h0 : 0 < q`, `h2 : q < 2 * Real.pi`, and `hπ : q ≠ Real.pi`. -/
private theorem lac_depth_pos {q : ℝ} (h0 : 0 < q) (h2 : q < 2 * Real.pi)
    (hπ : q ≠ Real.pi) : 0 < lacDepth_AsyncManyLinkSymMeanCases q := by
  have hp := Real.pi_pos
  have hn := lt_or_gt_of_ne hπ
  unfold lacDepth_AsyncManyLinkSymMeanCases ulhsDepth
  split_ifs <;> rcases hn with hn | hn <;> linarith

/-- For `q` in the closed interval `[0, 2 * Real.pi]`, the absolute value of `Real.sin q` equals `Real.sin (lacDepth q)`. The hypotheses are `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`. -/
private theorem lac_abs_sin_depth {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    |Real.sin q| = Real.sin (lacDepth_AsyncManyLinkSymMeanCases q) := ulhs_abs_sin_depth h0 h2

/-- The distance from `x` to the line through `c` in direction `lacPolar 0 s a` equals `s * r` times the sine of the depth of the clockwise angle from `lacPolar c r a` to `x`. It requires `hr : 0 < r`, `hs : 0 < s`, and `hx : ‖x - c‖ = r`. -/
private theorem lac_line_depth {c x : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x =
      (s * r) * Real.sin (lacDepth_AsyncManyLinkSymMeanCases (cw c (lacPolar c r a) x)) := ulhs_line_depth hr hs hx a

/-- For points `x` and `y` at distance `r` from `c`, the comparison of their distances to the line through `c` in direction `lacPolar 0 s a` is equivalent to the comparison of the depths of their clockwise angles from `lacPolar c r a`. It requires `hr : 0 < r`, `hs : 0 < s`, `hx : ‖x - c‖ = r`, and `hy : ‖y - c‖ = r`. -/
private theorem lac_line_le {c x y : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (hy : ‖y - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x ≤ lineDist c (lacPolar 0 s a) y ↔
      lacDepth_AsyncManyLinkSymMeanCases (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkSymMeanCases (cw c (lacPolar c r a) y) := by
  -- shared proof: `ucf_lac_line_le` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_line_le hr hs hx hy a

/-- The end point `lacEnd q d` is strictly nearer, in cosine, than any other quarter form
of `d`. Given `hq0 : 0 < lacDepth q`, `hq1 : lacDepth q < Real.pi / 2`, `hd0 : 0 < d` and
`hd1 : d < Real.pi / 2`, if `hu` says `u` is one of `d`, `Real.pi - d`, `Real.pi + d` or
`2 * Real.pi - d` and `hne : u ≠ lacEnd q d`, then
`Real.cos (q - u) < Real.cos (q - lacEnd q d)`. -/
private theorem lac_nearer_end {q d u : ℝ} (hq0 : 0 < lacDepth_AsyncManyLinkSymMeanCases q)
    (hq1 : lacDepth_AsyncManyLinkSymMeanCases q < Real.pi / 2) (hd0 : 0 < d) (hd1 : d < Real.pi / 2)
    (hu : u = d ∨ u = Real.pi - d ∨ u = Real.pi + d ∨ u = 2 * Real.pi - d)
    (hne : u ≠ lacEnd_AsyncManyLinkSymMeanCases q d) :
    Real.cos (q - u) < Real.cos (q - lacEnd_AsyncManyLinkSymMeanCases q d) := by
  -- shared proof: `ucf_lac_nearer_end` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_nearer_end hq0 hq1 hd0 hd1 hu hne

/-- Angles on a finite set `A` paired by a mirror map `f`. The angle function `q` is
injective on `A` (`inj`); every `x ∈ A` has `0 < q x < 2 * Real.pi` and `q x ≠ Real.pi`
(`bounds`); and `f` maps `A` to itself while sending each angle to its supplement
`2 * Real.pi - q x` (`mirror`). -/
structure LacAngles_AsyncManyLinkSymMeanCases (A : Finset P) (q : P → ℝ) (f : P → P) : Prop where
  inj : Set.InjOn q (A : Set P)
  bounds : ∀ x ∈ A, 0 < q x ∧ q x < 2 * Real.pi ∧ q x ≠ Real.pi
  mirror : ∀ x ∈ A, f x ∈ A ∧ q (f x) = 2 * Real.pi - q x

/-- Clockwise angles from a polar reference point give a `LacAngles` structure when the
set is reflection-invariant and off the axis. Given `hr : 0 < r`, `hs : 0 < s` and `a : ℝ`,
if `hnorm` puts every `x ∈ A` at distance `r` from `c`, `himage` says reflecting `A` in
the axis through `c` in direction `lacPolar 0 s a` leaves `A` unchanged, and `hoff` says
no `x ∈ A` lies on that line, then `LacAngles A (cw c (lacPolar c r a))
(reflect c (lacPolar 0 s a))` holds. -/
private theorem lac_circle_angles {A : Finset P} {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) (hnorm : ∀ x ∈ A, ‖x - c‖ = r)
    (himage : A.image (reflect c (lacPolar 0 s a)) = A)
    (hoff : ∀ x ∈ A, ¬ OnLine c (lacPolar 0 s a) x) :
    LacAngles_AsyncManyLinkSymMeanCases A (cw c (lacPolar c r a)) (reflect c (lacPolar 0 s a)) := by
  -- shared proof: `ucf_lac_circle_angles` (Shared/LacCircleAngles, cleanup #4975)
  obtain ⟨hinj, hb, hmir⟩ := ucf_lac_circle_angles hr hs a hnorm himage hoff
  exact ⟨hinj, hb, hmir⟩

/-- A `LacAngles` set splits evenly by angle. From `h : LacAngles A q f`, exactly half of
`A` (in integer division by two) has `q x < Real.pi`, and `A.card` is twice that quotient. -/
private theorem lac_half_card {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkSymMeanCases A q f) :
    (A.filter fun x => q x < Real.pi).card = A.card / 2 ∧
      A.card = 2 * (A.card / 2) := by
  -- shared proof: `ucf_lac_half_card` (Shared/LacHalfCard, cleanup #5045)
  exact ucf_lac_half_card h.inj h.bounds h.mirror

/-- The rank of `x` among the angles `q` on `A`: the number of `y ∈ A` with `q y < q x`. -/
noncomputable def lacRank_AsyncManyLinkSymMeanCases (A : Finset P) (q : P → ℝ) (x : P) : ℕ :=
  (A.filter fun y => q y < q x).card

/-- The rank an end point should have in a set of cardinality `n`, read off the quarter of
`q`: `0` when `q ≤ Real.pi / 2`, `n / 2 - 1` when `q ≤ Real.pi`, `n / 2` when
`q ≤ 3 * Real.pi / 2`, and `n - 1` otherwise. -/
noncomputable def lacEndRank_AsyncManyLinkSymMeanCases (n : ℕ) (q : ℝ) : ℕ :=
  if q ≤ Real.pi / 2 then 0
  else if q ≤ Real.pi then n / 2 - 1
  else if q ≤ 3 * Real.pi / 2 then n / 2
  else n - 1

/-- A depth-minimal angle has the end-point rank. Given `h : LacAngles A q f`, `hx : x ∈ A`
and `hm` saying `lacDepth (q x)` is at most `lacDepth (q y)` for every `y ∈ A`, the rank
`lacRank A q x` equals `lacEndRank A.card (q x)`. -/
private theorem lac_min_rank {A : Finset P} {q : P → ℝ} {f : P → P} (h : LacAngles_AsyncManyLinkSymMeanCases A q f)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkSymMeanCases (q x) ≤ lacDepth_AsyncManyLinkSymMeanCases (q y)) :
    lacRank_AsyncManyLinkSymMeanCases A q x = lacEndRank_AsyncManyLinkSymMeanCases A.card (q x) := by
  -- shared proof: `ucf_lac_min_rank` (Shared/LacMinRank, cleanup #5075)
  exact ucf_lac_min_rank lacDepth_AsyncManyLinkSymMeanCases lacRank_AsyncManyLinkSymMeanCases lacEndRank_AsyncManyLinkSymMeanCases (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) h.inj h.bounds h.mirror hx hm

/-- A depth-minimal angle is strictly inside the first quarter. Given `h : LacAngles A q f`,
`hn : 2 < A.card` and `hm` saying `lacDepth (q x)` is at most `lacDepth (q y)` for every
`y ∈ A`, then `lacDepth (q x) < Real.pi / 2`. -/
private theorem lac_min_depth_lt {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkSymMeanCases A q f) (hn : 2 < A.card) {x : P}
    (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkSymMeanCases (q x) ≤ lacDepth_AsyncManyLinkSymMeanCases (q y)) :
    lacDepth_AsyncManyLinkSymMeanCases (q x) < Real.pi / 2 := by
  -- shared proof: `ucf_lac_min_depth_lt` (Shared/LacMinDepthLt, cleanup #5035)
  exact ucf_lac_min_depth_lt lacDepth_AsyncManyLinkSymMeanCases (fun _ => rfl) h.inj h.bounds hn hm

/-- The `k`-th step of the half-step angle grid for `n` points: `2 * (k : ℝ) * Real.pi / n`. -/
noncomputable abbrev lacStep_AsyncManyLinkSymMeanCases (n k : ℕ) : ℝ :=
  ulhsStep n k

/-- The `k`-th point of the half-step angle grid for `n` points: the offset `Real.pi / n`
plus `lacStep n k`. -/
noncomputable abbrev lacGrid_AsyncManyLinkSymMeanCases (n k : ℕ) : ℝ :=
  ulhsGrid n k

private theorem lac_grid_mul (n k : ℕ) :
    lacGrid_AsyncManyLinkSymMeanCases n k = (2 * (k : ℝ) + 1) * (Real.pi / n) := ulhs_grid_mul n k

private theorem lac_grid_bounds {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    Real.pi / n ≤ lacGrid_AsyncManyLinkSymMeanCases n k ∧ lacGrid_AsyncManyLinkSymMeanCases n k ≤ 2 * Real.pi - Real.pi / n := ulhs_grid_bounds hn hk

private theorem lac_grid_depth {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (heven : n = 2 * (n / 2)) : Real.pi / n ≤ lacDepth_AsyncManyLinkSymMeanCases (lacGrid_AsyncManyLinkSymMeanCases n k) := ulhs_grid_depth hn hk heven


private theorem lac_grid_end {n : ℕ} (hn : 5 ≤ n) (heven : n = 2 * (n / 2)) (q : ℝ) :
    ∃ k < n, lacEnd_AsyncManyLinkSymMeanCases q (Real.pi / n) = lacGrid_AsyncManyLinkSymMeanCases n k :=
  -- shared proof: `ucf_lac_grid_end` (Shared/LacGridEndCommon, cleanup #6753)
  ucf_lac_grid_end hn heven q

private theorem lac_end_data (n : ℕ) (q : ℝ) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < Real.pi / 2) :
    lacDepth_AsyncManyLinkSymMeanCases (lacEnd_AsyncManyLinkSymMeanCases q d) = d ∧ lacEndRank_AsyncManyLinkSymMeanCases n (lacEnd_AsyncManyLinkSymMeanCases q d) = lacEndRank_AsyncManyLinkSymMeanCases n q := by
  exact ucf_lac_end_data lacDepth_AsyncManyLinkSymMeanCases lacEnd_AsyncManyLinkSymMeanCases lacEndRank_AsyncManyLinkSymMeanCases (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) n q hd0 hd1

noncomputable abbrev lacPoly_AsyncManyLinkSymMeanCases (c : P) (r φ : ℝ) (n : ℕ) : Finset P :=
  ulhsPoly c r φ n

private theorem lac_poly_angles {c b : P} {r : ℝ} (hr : 0 < r)
    (φ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (h : (∀ z ∈ lacPoly_AsyncManyLinkSymMeanCases c r φ n, cw c b (polyVertex c r φ n j) ≤ cw c b z) ∨
      ∀ k < n, cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkSymMeanCases n k < 2 * Real.pi) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkSymMeanCases c r φ n, cw c b z = u) ↔
      ∃ k < n, u = cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkSymMeanCases n k := ulhs_poly_angles hr φ hn j h
private theorem lac_poly_grid {c b : P} {r : ℝ} (hr : 0 < r) (φ : ℝ)
    {n : ℕ} (hn : 0 < n) {f : P → P}
    (h : LacAngles_AsyncManyLinkSymMeanCases (lacPoly_AsyncManyLinkSymMeanCases c r φ n) (cw c b) f) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkSymMeanCases c r φ n, cw c b z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkSymMeanCases n k := by
  have hne : (lacPoly_AsyncManyLinkSymMeanCases c r φ n).Nonempty :=
    (Finset.nonempty_range_iff.2 hn.ne').image _
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (cw c b) hne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
  let p := polyVertex c r φ n j
  have hg := lac_poly_angles (b := b) hr φ hn j (Or.inl hmin)
  have hlast : ∀ z ∈ lacPoly_AsyncManyLinkSymMeanCases c r φ n, cw c b z ≤ cw c b p + lacStep_AsyncManyLinkSymMeanCases n (n - 1) := by
    intro z hz
    obtain ⟨k, hk, he⟩ := (hg _).1 ⟨z, hz, rfl⟩
    rw [he]
    have hkR : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ n - 1 by omega)
    unfold lacStep_AsyncManyLinkSymMeanCases ulhsStep
    gcongr
  obtain ⟨z, hz, hzq⟩ := (hg (cw c b p + lacStep_AsyncManyLinkSymMeanCases n (n - 1))).2 ⟨n - 1, by omega, rfl⟩
  obtain ⟨hfz, hfzq⟩ := h.mirror z hz
  obtain ⟨hfp, hfpq⟩ := h.mirror p hp
  have h₁ := hmin (f z) hfz
  have h₂ := hlast (f p) hfp
  change cw c b p ≤ cw c b (f z) at h₁
  rw [hfzq, hzq] at h₁
  rw [hfpq] at h₂
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : lacStep_AsyncManyLinkSymMeanCases n (n - 1) = 2 * Real.pi - 2 * (Real.pi / n) := by
    unfold lacStep_AsyncManyLinkSymMeanCases ulhsStep
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    field_simp [hnR.ne']
  have hpq : cw c b p = Real.pi / n := by linarith only [h₁, h₂, he]
  intro u
  simpa only [show polyVertex c r φ n j = p from rfl, hpq, lacGrid_AsyncManyLinkSymMeanCases, lacStep_AsyncManyLinkSymMeanCases, ulhsGrid, ulhsStep] using hg u


private theorem lac_halfstep_symmetry {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) {n : ℕ} (hn : 5 ≤ n)
    (heven : n = 2 * (n / 2)) :
    let B := lacPoly_AsyncManyLinkSymMeanCases c r (a - Real.pi / n) n
    let q := cw c (lacPolar c r a)
    let f := reflect c (lacPolar 0 s a)
    B.image f = B ∧ (∀ t ∈ B, ¬ OnLine c (lacPolar 0 s a) t) ∧
      ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkSymMeanCases n k :=
  -- shared proof: `ucf_lac_halfstep_symmetry` (Shared/LacHalfstepSymmetry, cleanup #6548)
  ucf_lac_halfstep_symmetry hr hs a hn heven

private theorem lac_best_end {A B : Finset P} {c : P} {r : ℝ} (hr : 0 < r)
    (a : ℝ) {f : P → P} (hn : 5 ≤ A.card) (hcard : B.card = A.card)
    (hA : LacAngles_AsyncManyLinkSymMeanCases A (cw c (lacPolar c r a)) f)
    (hB : LacAngles_AsyncManyLinkSymMeanCases B (cw c (lacPolar c r a)) f)
    (hnA : ∀ x ∈ A, ‖x - c‖ = r) (hnB : ∀ x ∈ B, ‖x - c‖ = r)
    (hg : ∀ u : ℝ, (∃ z ∈ B, cw c (lacPolar c r a) z = u) ↔
      ∃ k < A.card, u = lacGrid_AsyncManyLinkSymMeanCases A.card k)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A,
      lacDepth_AsyncManyLinkSymMeanCases (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkSymMeanCases (cw c (lacPolar c r a) y)) :
    let q := cw c (lacPolar c r a)
    ∃ y ∈ B, lacRank_AsyncManyLinkSymMeanCases A q x = lacRank_AsyncManyLinkSymMeanCases B q y ∧
      (∀ t ∈ B, lacDepth_AsyncManyLinkSymMeanCases (q y) ≤ lacDepth_AsyncManyLinkSymMeanCases (q t)) ∧
      ∀ t ∈ B, (∀ z ∈ B, lacDepth_AsyncManyLinkSymMeanCases (q t) ≤ lacDepth_AsyncManyLinkSymMeanCases (q z)) →
        t = y ∨ dist x y < dist x t := by
  dsimp only
  let q := cw c (lacPolar c r a)
  let n := A.card
  let d := Real.pi / n
  have hn0 : 0 < n := by dsimp [n]; omega
  have heven : n = 2 * (n / 2) := (lac_half_card hA).2
  obtain ⟨hd0, hd1⟩ := ucf_lac_delta_bounds (show 3 ≤ A.card by omega)
  obtain ⟨y, hy, hyq⟩ := (hg (lacEnd_AsyncManyLinkSymMeanCases (q x) d)).2 (lac_grid_end hn heven (q x))
  have hyq' : q y = lacEnd_AsyncManyLinkSymMeanCases (q x) d := hyq
  obtain ⟨hyD, hyR⟩ := lac_end_data n (q x) hd0 hd1
  have hD : lacDepth_AsyncManyLinkSymMeanCases (q y) = d := by rw [hyq', hyD]
  have hym : ∀ t ∈ B, lacDepth_AsyncManyLinkSymMeanCases (q y) ≤ lacDepth_AsyncManyLinkSymMeanCases (q t) := by
    intro t ht
    obtain ⟨k, hk, htq⟩ := (hg _).1 ⟨t, ht, rfl⟩
    change q t = lacGrid_AsyncManyLinkSymMeanCases n k at htq
    rw [hD, htq]
    exact lac_grid_depth hn0 hk heven
  have hR : lacRank_AsyncManyLinkSymMeanCases A q x = lacRank_AsyncManyLinkSymMeanCases B q y := by
    calc
      lacRank_AsyncManyLinkSymMeanCases A q x = lacEndRank_AsyncManyLinkSymMeanCases A.card (q x) := lac_min_rank hA hx hm
      _ = lacEndRank_AsyncManyLinkSymMeanCases B.card (q y) :=
        hyR.symm.trans (congrArg₂ lacEndRank_AsyncManyLinkSymMeanCases hcard.symm hyq'.symm)
      _ = lacRank_AsyncManyLinkSymMeanCases B q y := (lac_min_rank hB hy hym).symm
  refine ⟨y, hy, hR, hym, ?_⟩
  intro t ht htm
  by_cases hty : t = y
  · exact Or.inl hty
  · right
    have htD : lacDepth_AsyncManyLinkSymMeanCases (q t) = d := le_antisymm ((htm y hy).trans hD.le)
      (hD.ge.trans (hym t ht))
    have htq : q t = d ∨ q t = Real.pi - d ∨ q t = Real.pi + d ∨ q t = 2 * Real.pi - d := by
      rcases lac_quarters (q t) d with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl (h.trans htD)
      · exact Or.inr (Or.inl (h.trans (by rw [htD])))
      · exact Or.inr (Or.inr (Or.inl (h.trans (by rw [htD]))))
      · exact Or.inr (Or.inr (Or.inr (h.trans (by rw [htD]))))
    obtain ⟨hx0, hx2, hxπ⟩ := hA.bounds x hx
    have hcos := lac_nearer_end (lac_depth_pos hx0 hx2 hxπ)
      (lac_min_depth_lt hA (by omega) hm) hd0 hd1 htq
      (fun h => hty (hB.inj ht hy (h.trans hyq'.symm)))
    rw [← hyq'] at hcos
    have hsq : dist x y ^ 2 < dist x t ^ 2 := by
      rw [ucf_lac_chord_sq hr (hnA x hx) (hnB y hy) a, ucf_lac_chord_sq hr (hnA x hx) (hnB t ht) a]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left hcos 1) (by positivity)
    by_contra! hge
    have hprod := mul_nonneg (sub_nonneg.2 hge)
      (add_nonneg (dist_nonneg (x := x) (y := y)) (dist_nonneg (x := x) (y := t)))
    nlinarith only [hprod, hsq]

private theorem lac_rank_lt {A : Finset P} {q : P → ℝ} {x y : P} (hx : x ∈ A) :
    q x < q y ↔ lacRank_AsyncManyLinkSymMeanCases A q x < lacRank_AsyncManyLinkSymMeanCases A q y := by
  -- shared proof: `ucf_lac_rank_lt` (Shared/LacRankLt, cleanup #5135)
  unfold lacRank_AsyncManyLinkSymMeanCases
  exact ucf_lac_rank_lt hx

private theorem lac_rank_inj {A : Finset P} {q : P → ℝ} (hq : Set.InjOn q (A : Set P))
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (he : lacRank_AsyncManyLinkSymMeanCases A q x = lacRank_AsyncManyLinkSymMeanCases A q y) :
    x = y := by
  -- shared proof: `ucf_lac_rank_inj` (Shared/LacRankInj, cleanup #5024)
  exact ucf_lac_rank_inj hq hx hy he

private theorem lac_rank_first {A : Finset P} {c b p : P} (hc : center A = c)
    (hp : ∀ z ∈ A, cw c b p ≤ cw c b z) {x : P} (hx : x ∈ A) :
    lacRank_AsyncManyLinkSymMeanCases A (cw c b) x = (A.filter fun z => cw (center A) p z < cw (center A) p x).card := by
  unfold lacRank_AsyncManyLinkSymMeanCases
  exact ucf_lac_rank_first hc hp hx

private theorem lac_sorted_iso {A B : Finset P} {c b : P} (hcA : center A = c)
    (hcB : center B = c) (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B)
    (hcard : B.card = A.card) (hne : A.Nonempty) :
    ∃ g, IsOrderIso A B g ∧ ∀ x ∈ A, lacRank_AsyncManyLinkSymMeanCases B (cw c b) (g x) = lacRank_AsyncManyLinkSymMeanCases A (cw c b) x := by
  obtain ⟨g, hg, hgr⟩ := ucf_lac_sorted_iso hcA hcB hCA hCB hcard hne
    (fun hx hy => acc_iso hCA hCB hcard hx hy) mlg_iso_congr
  refine ⟨g, hg, ?_⟩
  intro x hx
  unfold lacRank_AsyncManyLinkSymMeanCases
  exact hgr x hx


/-! ## The mean target in the fourth case -/

private theorem smc_grid_lt {n i j : ℕ} (hn : 0 < n) : lacGrid_AsyncManyLinkSymMeanCases n i < lacGrid_AsyncManyLinkSymMeanCases n j ↔ i < j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold lacGrid_AsyncManyLinkSymMeanCases ulhsGrid ulhsStep
  constructor
  · intro h
    by_contra h'
    have h2 : (j : ℝ) ≤ i := by exact_mod_cast not_lt.1 h'
    have : 2 * (j : ℝ) * Real.pi / n ≤ 2 * (i : ℝ) * Real.pi / n := by
      apply div_le_div_of_nonneg_right _ hn'.le
      nlinarith [Real.pi_pos]
    linarith
  · intro h
    have h2 : (i : ℝ) < j := by exact_mod_cast h
    have : 2 * (i : ℝ) * Real.pi / n < 2 * (j : ℝ) * Real.pi / n := by
      apply div_lt_div_of_pos_right _ hn'
      nlinarith [Real.pi_pos]
    linarith

private theorem smc_rank_lt {A : Finset P} {q : P → ℝ} {x : P} (hx : x ∈ A) :
    lacRank_AsyncManyLinkSymMeanCases A q x < A.card := by
  unfold lacRank_AsyncManyLinkSymMeanCases
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h hx
  simp at this

private theorem smc_polar (S : Finset P) (x : P) :
    symMeanTarget S x = lacPolar (center S) (radius S) (symMeanPhase S x) := by
  simp [symMeanTarget, polyVertex, lacPolar]

/-- The mean target of a point of rank `k` from the cut lies `(2k+1)π/n` clockwise from it. -/
private theorem smc_key {S : Finset P} (hS : IsValid S) (hsec : ∀ z ∈ S, OnSEC S z)
    {s : ℝ} (a : ℝ)
    (hA : LacAngles_AsyncManyLinkSymMeanCases S (cw (center S) (lacPolar (center S) (radius S) a))
      (reflect (center S) (lacPolar 0 s a)))
    (hsym : S.image (reflect (center S) (lacPolar 0 s a)) = S) {x : P} (hx : x ∈ S) :
    cw (center S) (lacPolar (center S) (radius S) a) (symMeanTarget S x) =
      lacGrid_AsyncManyLinkSymMeanCases S.card (lacRank_AsyncManyLinkSymMeanCases S (cw (center S) (lacPolar (center S) (radius S) a)) x) := by
  have hr := ft_radius_pos hS
  have hn : 5 ≤ S.card := hS.1
  set c := center S with hc
  set r := radius S with hrr
  set q := cw c (lacPolar c r a) with hq
  set f := reflect c (lacPolar 0 s a) with hf
  set k := lacRank_AsyncManyLinkSymMeanCases S q x with hk
  have hnR : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  -- the angles from the cut sum to `nπ`
  have hfinj : ∀ y ∈ S, ∀ z ∈ S, f y = f z → y = z := by
    intro y hy z hz he
    apply hA.inj hy hz
    have h1 := (hA.mirror y hy).2
    have h2 := (hA.mirror z hz).2
    rw [he] at h1
    linarith
  have hsum : ∑ z ∈ S, q z = S.card * Real.pi := by
    have h1 : ∑ z ∈ S, q (f z) = ∑ z ∈ S, q z := by
      rw [← Finset.sum_image hfinj, hsym]
    have h2 : ∑ z ∈ S, q (f z) = ∑ z ∈ S, (2 * Real.pi - q z) :=
      Finset.sum_congr rfl fun z hz => (hA.mirror z hz).2
    rw [h2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  -- the angle sum from `x`
  have hterm : ∀ z ∈ S, cw c x z =
      q z - q x + (if q z < q x then 2 * Real.pi else 0) := by
    intro z _
    rcases acc_cw_cases c (lacPolar c r a) x z with ⟨h, he⟩ | ⟨h, he⟩
    · rw [he, ite_eq_right (not_lt.2 h), add_zero]
    · rw [he, ite_eq_left h]
  have hsumx : ∑ z ∈ S, cw c x z =
      S.card * Real.pi - S.card * q x + 2 * Real.pi * k := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum,
      Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hk]
    unfold lacRank_AsyncManyLinkSymMeanCases
    ring
  -- rewrite the target as a polar point
  have hxn : ‖x - c‖ = r := by rw [← dist_eq_norm]; exact hsec x hx
  have hxp : lacPolar c r (argAt c x) = x := ucf_lac_polar_of_arg hr hxn
  have hqx : q x = toIcoMod Real.two_pi_pos 0 (a - argAt c x) := by
    rw [hq]
    conv_lhs => rw [← hxp]
    exact lac_polar_cw c hr a (argAt c x)
  have hm := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (a - argAt c x)
  rw [← hqx] at hm
  generalize toIcoDiv Real.two_pi_pos 0 (a - argAt c x) = m at hm
  rw [smc_polar]
  change cw c (lacPolar c r a) (lacPolar c r (symMeanPhase S x)) = lacGrid_AsyncManyLinkSymMeanCases S.card k
  rw [lac_polar_cw c hr a]
  have hpsi : a - symMeanPhase S x =
      lacGrid_AsyncManyLinkSymMeanCases S.card k + m • (2 * Real.pi) := by
    have h1 : a - symMeanPhase S x = (a - argAt c x) +
        ((∑ z ∈ S, cw c x z) - Real.pi * ((S.card : ℝ) - 1)) / S.card := by
      unfold symMeanPhase
      ring
    rw [h1, hsumx, ← hm]
    unfold lacGrid_AsyncManyLinkSymMeanCases ulhsGrid ulhsStep
    rw [zsmul_eq_mul]
    field_simp
    ring
  rw [hpsi, toIcoMod_add_zsmul, toIcoMod_eq_self]
  have hb := lac_grid_bounds (show 0 < S.card by omega) (smc_rank_lt (q := q) hx)
  have hpn : 0 < Real.pi / S.card := div_pos Real.pi_pos hnR
  constructor <;> linarith [hb.1, hb.2]

/-! ## The target map -/

theorem symMeanTarget_isTargetMap {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) (ha : HasAxis S) :
    IsTargetMap S (symMeanTarget S) := by
  have hr := ft_radius_pos hS
  have hn : 5 ≤ S.card := hS.1
  have hP := acc_primeSet hr hsec
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hne
  by_cases hocc : ∃ x ∈ S, OnSomeAxis S x
  · refine ⟨id, symMeanPhase S x0, symMeanTarget S, ?_⟩
    dsimp only
    rw [hP]
    exact ⟨⟨Set.bijOn_id _, fun x _ => rfl⟩, fun x _ => rfl, symMeanTarget_order hS hsec hx0,
      fun x _ => rfl, Or.inr (Or.inr (Or.inl ⟨ha, hocc,
        fun x hx hax => symMeanTarget_onAxis hS hsec hx hax⟩))⟩
  obtain ⟨v, hvax⟩ := ha
  let c := center S
  let r := radius S
  let a := argAt 0 v
  let s := ‖v‖
  have hs : 0 < s := norm_pos_iff.2 hvax.1
  have hvp : lacPolar 0 s a = v := ucf_lac_polar_of_arg hs (by rw [sub_zero])
  let q := cw c (lacPolar c r a)
  have hnS : ∀ x ∈ S, ‖x - c‖ = r := fun x hx => by
    rw [← dist_eq_norm]
    exact hsec x hx
  have hSsym : S.image (reflect c (lacPolar 0 s a)) = S := by
    rw [hvp]
    exact hvax.2
  have hoff : ∀ x ∈ S, ¬ OnLine c (lacPolar 0 s a) x := by
    intro x hx h
    rw [hvp] at h
    exact hocc ⟨x, hx, v, hvax, h⟩
  have hSA := lac_circle_angles hr hs a hnS hSsym hoff
  let φ := a - Real.pi / S.card
  let B := lacPoly_AsyncManyLinkSymMeanCases c r φ S.card
  obtain ⟨hBs, hBo, hg⟩ := lac_halfstep_symmetry (c := c) hr hs a hn (lac_half_card hSA).2
  have hnB : ∀ x ∈ B, ‖x - c‖ = r := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact acc_poly_norm c hr.le φ S.card j
  have hB := lac_circle_angles hr hs a hnB hBs hBo
  have hcard : B.card = S.card := acc_poly_card c hr φ (by omega)
  let τ := symMeanTarget S
  have hkey : ∀ x ∈ S, q (τ x) = lacGrid_AsyncManyLinkSymMeanCases S.card (lacRank_AsyncManyLinkSymMeanCases S q x) :=
    fun x hx => smc_key hS hsec a hSA hSsym hx
  have hmemB : ∀ x ∈ S, τ x ∈ B := by
    intro x hx
    obtain ⟨z, hz, hzq⟩ := (hg _).2 ⟨lacRank_AsyncManyLinkSymMeanCases S q x, smc_rank_lt hx, rfl⟩
    have hτn : ‖τ x - c‖ = r := by
      change ‖symMeanTarget S x - c‖ = r
      rw [smc_polar]
      exact lac_polar_norm c hr.le _
    have he : τ x = z := mlg_eq_of_cw (c := c) (p := lacPolar c r a)
      (hτn.trans (hnB z hz).symm) ((hkey x hx).trans hzq.symm)
    rw [he]
    exact hz
  -- the polygon of `symMeanTarget_order` is `B`
  have ho := symMeanTarget_order hS hsec hx0
  have hT0 : (Finset.range S.card).image
      (polyVertex (center S) (radius S) (symMeanPhase S x0) S.card) = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := ho.1.surjOn ht
      exact hmemB x hx
    · rw [hcard, acc_poly_card c hr _ (by omega)]
  have hiso : IsOrderIso S B τ := hT0 ▸ ho
  have himg : S.image τ = B := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact hiso.1.image_eq
  have hgR : ∀ x ∈ S, lacRank_AsyncManyLinkSymMeanCases B q (τ x) = lacRank_AsyncManyLinkSymMeanCases S q x := by
    intro x hx
    unfold lacRank_AsyncManyLinkSymMeanCases
    rw [← himg, Finset.filter_image, Finset.card_image_of_injOn
      (hiso.1.injOn.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    congr 1
    apply Finset.filter_congr
    intro y hy
    rw [hkey y hy, hkey x hx, smc_grid_lt (show 0 < S.card by omega)]
    exact (lac_rank_lt hy).symm
  refine ⟨id, φ, τ, ?_⟩
  dsimp only
  rw [hP]
  refine ⟨⟨Set.bijOn_id _, fun x _ => rfl⟩, fun x _ => rfl, hiso, fun x _ => rfl,
    Or.inr (Or.inr (Or.inr ⟨⟨v, hvax⟩, hocc, v, hvax, ?_, ?_, ?_⟩))⟩
  · change B.image (reflect c v) = B
    simpa only [hvp] using hBs
  · intro t ht
    exact hvp ▸ hBo t ht
  · intro x hx hm
    have hmD : ∀ z ∈ S, lacDepth_AsyncManyLinkSymMeanCases (q x) ≤ lacDepth_AsyncManyLinkSymMeanCases (q z) := by
      intro z hz
      apply (lac_line_le hr hs (hnS x hx) (hnS z hz) a).1
      rw [hvp]
      exact hm z hz
    obtain ⟨y, hy, hyR, hym, hnear⟩ :=
      lac_best_end hr a hn hcard hSA hB hnS hnB hg hx hmD
    have hey : τ x = y := lac_rank_inj hB.inj (hiso.1.mapsTo hx) hy ((hgR x hx).trans hyR)
    change τ x ∈ _ ∧ _
    rw [hey]
    refine ⟨Finset.mem_filter.2 ⟨hy, ?_⟩, ?_⟩
    · intro t ht
      have h := (lac_line_le hr hs (hnB y hy) (hnB t ht) a).2 (hym t ht)
      simpa only [hvp] using h
    · intro t ht
      obtain ⟨htB, htm⟩ := Finset.mem_filter.1 ht
      rcases hnear t htB (fun z hz => (lac_line_le hr hs (hnB t htB) (hnB z hz) a).1
        (by rw [hvp]; exact htm z hz)) with he | he
      · rw [he]
      · exact he.le

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
