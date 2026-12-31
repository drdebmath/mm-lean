module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupLteReflectFix
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LctReflectFixedOnLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacSortedIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfCard
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacEndData
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacQuarters
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoIsoUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarBasics
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacCircleAngles
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolyAngles
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridMul
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankFirst
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinDepthLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinRank
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.AuConcSymm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteReflectInvol
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacNearerEndCommon

@[expose] public section

/-!
# A target map of a symmetric set on its circle fixes its unique heaviest concordance class

Source: [Flocchini2017Uniform] (arXiv version), concordance p. 22, targets pp. 25-26 (the axis
cases of the point-target correspondence), Lemma 5.3.11 pp. 66-68. Subtask of #1084.

`U` lies on its SEC, so `primeSet U = extPts U = U` and `τ = τ'` on `U`; the axis rules out the
first two clauses of `IsTargetMap`. An axis reflection reverses clockwise angles (`axf_cw`), so it
preserves concordance (`axf_conc`) and maps the unique heaviest class `C` into itself
(`axf_class`). An order isomorphism onto the regular polygon that fixes `x₀` fixes every point
concordant with `x₀` (`axf_iso_fix`). Clause 3 (an occupied axis `w` through `x₀`): a point
`z ∈ C` off `w` is concordant with its mirror, and from the base `x₀` the residue of the mirror is
`-accRes x₀ z - 4π` (`axf_res_reflect`), so `accRes x₀ z = -2π = accRes x₀ x₀` and `z` is
concordant with the fixed point `x₀`. Clause 4 (no point on any axis): measured clockwise from the
axis, a point concordant with its mirror sits at `(2k+1)π/n` where `k` is its rank (`axf_grid`);
the polygon's vertices do too, and the nearest-point rule forces `τ'` to keep ranks
(`axf_unoccupied`, using the unoccupied-axis lemmas of `AsyncManyLinkAxisCut.lean`, restated here
for this file's own `lacDepth`, `LacAngles`, … and with `n ≥ 3` in place of `n ≥ 5`; the lemmas that
mention none of these definitions are shared in `Shared/LacPolarBasics.lean` and
`Shared/FsuoIsoUnique.lean`).

| Source | Lean name | Status |
| --- | --- | --- |
| targets pp. 25-26, axis clauses; concordance p. 22 | `mlug_axis_target_fix` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane


/-- The depth of an angle `q`: `q` itself for `q ≤ Real.pi / 2`, `Real.pi - q` for `q ≤ Real.pi`, `q - Real.pi` for `q ≤ 3 * Real.pi / 2`, and `2 * Real.pi - q` otherwise. It folds the four quarters of the circle onto the first quarter. -/
noncomputable def lacDepth_AsyncManyLinkAxisTargetFix (q : ℝ) : ℝ :=
  if q ≤ Real.pi / 2 then q
  else if q ≤ Real.pi then Real.pi - q
  else if q ≤ 3 * Real.pi / 2 then q - Real.pi
  else 2 * Real.pi - q

/-- The angle in the quarter containing `q` whose depth is `d`: `d` for `q ≤ Real.pi / 2`, `Real.pi - d` for `q ≤ Real.pi`, `Real.pi + d` for `q ≤ 3 * Real.pi / 2`, and `2 * Real.pi - d` otherwise. -/
noncomputable def lacEnd_AsyncManyLinkAxisTargetFix (q d : ℝ) : ℝ :=
  if q ≤ Real.pi / 2 then d
  else if q ≤ Real.pi then Real.pi - d
  else if q ≤ 3 * Real.pi / 2 then Real.pi + d
  else 2 * Real.pi - d

/-- For any `q` and `d`, exactly the quarter containing `q` holds: `q` equals `lacDepth q`, `Real.pi - lacDepth q`, `Real.pi + lacDepth q` or `2 * Real.pi - lacDepth q`, and correspondingly `lacEnd q d` equals `d`, `Real.pi - d`, `Real.pi + d` or `2 * Real.pi - d`. -/
private theorem lac_quarters (q d : ℝ) :
    (q = lacDepth_AsyncManyLinkAxisTargetFix q ∧ lacEnd_AsyncManyLinkAxisTargetFix q d = d) ∨
    (q = Real.pi - lacDepth_AsyncManyLinkAxisTargetFix q ∧ lacEnd_AsyncManyLinkAxisTargetFix q d = Real.pi - d) ∨
    (q = Real.pi + lacDepth_AsyncManyLinkAxisTargetFix q ∧ lacEnd_AsyncManyLinkAxisTargetFix q d = Real.pi + d) ∨
    (q = 2 * Real.pi - lacDepth_AsyncManyLinkAxisTargetFix q ∧ lacEnd_AsyncManyLinkAxisTargetFix q d = 2 * Real.pi - d) :=
  ucf_lac_quarters lacDepth_AsyncManyLinkAxisTargetFix lacEnd_AsyncManyLinkAxisTargetFix (fun _ => rfl) (fun _ _ => rfl) q d

/-- If `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`, then `0 ≤ lacDepth q` and `lacDepth q ≤ Real.pi / 2`: the depth of an angle in `[0, 2 * Real.pi]` lies in the first quarter. -/
private theorem lac_depth_bounds {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    0 ≤ lacDepth_AsyncManyLinkAxisTargetFix q ∧ lacDepth_AsyncManyLinkAxisTargetFix q ≤ Real.pi / 2 := by
  unfold lacDepth_AsyncManyLinkAxisTargetFix
  split_ifs <;> constructor <;> linarith

/-- If `h0 : 0 < q`, `h2 : q < 2 * Real.pi` and `hπ : q ≠ Real.pi`, then `0 < lacDepth q`: strictly inside `(0, 2 * Real.pi)` and away from `Real.pi`, the angle does not lie on a multiple of `Real.pi`, where the depth would be `0`. -/
private theorem lac_depth_pos {q : ℝ} (h0 : 0 < q) (h2 : q < 2 * Real.pi)
    (hπ : q ≠ Real.pi) : 0 < lacDepth_AsyncManyLinkAxisTargetFix q := by
  have hp := Real.pi_pos
  have hn := lt_or_gt_of_ne hπ
  unfold lacDepth_AsyncManyLinkAxisTargetFix
  split_ifs <;> rcases hn with hn | hn <;> linarith

/-- If `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`, then `|Real.sin q| = Real.sin (lacDepth q)`: folding `q` to its depth does not change the absolute sine. -/
private theorem lac_abs_sin_depth {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    |Real.sin q| = Real.sin (lacDepth_AsyncManyLinkAxisTargetFix q) := by
  obtain ⟨hd0, hd1⟩ := lac_depth_bounds h0 h2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos])
  rcases lac_quarters q 0 with ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩
  all_goals
    conv_lhs => rw [hq]
    simp [Real.sin_add, Real.sin_sub, Real.sin_pi, Real.cos_pi, Real.sin_two_pi,
      Real.cos_two_pi, abs_of_nonneg hs]

/-- If `hr : 0 < r`, `hs : 0 < s` and `hx : ‖x - c‖ = r`, then the distance from `x` to the line through `c` in the direction `lacPolar 0 s a` is `(s * r) * Real.sin (lacDepth (cw c (lacPolar c r a) x))`: the depth of the clockwise angle from `lacPolar c r a` to `x` controls the line distance. -/
private theorem lac_line_depth {c x : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x =
      (s * r) * Real.sin (lacDepth_AsyncManyLinkAxisTargetFix (cw c (lacPolar c r a) x)) := by
  let q := cw c (lacPolar c r a) x
  have hx' : x = lacPolar c r (a - q) := ucf_lac_polar_of_cw hr hx a
  have he : cross (lacPolar 0 s a) (lacPolar c r (a - q) - c) =
      -(s * r) * Real.sin q := by
    simp [lacPolar, cross, Real.cos_sub, Real.sin_sub]
    linear_combination (-(s * r) * Real.sin q) * Real.sin_sq_add_cos_sq a
  change lineDist c (lacPolar 0 s a) x = (s * r) * Real.sin (lacDepth_AsyncManyLinkAxisTargetFix q)
  conv_lhs => rw [hx']
  rw [lineDist, he, abs_mul, abs_neg, abs_of_pos (mul_pos hs hr),
    lac_abs_sin_depth (fc_cw_mem _ _ _).1 (fc_cw_mem _ _ _).2.le]

/-- If `hr : 0 < r`, `hs : 0 < s`, `hx : ‖x - c‖ = r` and `hy : ‖y - c‖ = r`, then `x` is no farther from the line through `c` in the direction `lacPolar 0 s a` than `y` if and only if `lacDepth (cw c (lacPolar c r a) x) ≤ lacDepth (cw c (lacPolar c r a) y)`: ordering by line distance is ordering by depth of the clockwise angle from `lacPolar c r a`. -/
private theorem lac_line_le {c x y : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (hy : ‖y - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x ≤ lineDist c (lacPolar 0 s a) y ↔
      lacDepth_AsyncManyLinkAxisTargetFix (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkAxisTargetFix (cw c (lacPolar c r a) y) := by
  -- shared proof: `ucf_lac_line_le` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_line_le hr hs hx hy a

/-- If `hq0 : 0 < lacDepth q`, `hq1 : lacDepth q < Real.pi / 2`, `hd0 : 0 < d` and `hd1 : d < Real.pi / 2`, and `u` is one of the four quarter representatives `d`, `Real.pi - d`, `Real.pi + d` or `2 * Real.pi - d` of the depth `d`, then `u ≠ lacEnd q d` implies `Real.cos (q - u) < Real.cos (q - lacEnd q d)`: among the four representatives, the one in the same quarter as `q` is strictly nearest to `q`. -/
private theorem lac_nearer_end {q d u : ℝ} (hq0 : 0 < lacDepth_AsyncManyLinkAxisTargetFix q)
    (hq1 : lacDepth_AsyncManyLinkAxisTargetFix q < Real.pi / 2) (hd0 : 0 < d) (hd1 : d < Real.pi / 2)
    (hu : u = d ∨ u = Real.pi - d ∨ u = Real.pi + d ∨ u = 2 * Real.pi - d)
    (hne : u ≠ lacEnd_AsyncManyLinkAxisTargetFix q d) :
    Real.cos (q - u) < Real.cos (q - lacEnd_AsyncManyLinkAxisTargetFix q d) := by
  -- shared proof: `ucf_lac_nearer_end` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_nearer_end hq0 hq1 hd0 hd1 hu hne

/-- A package saying that the angle function `q` on the finite set `A` is injective, takes values in `(0, 2 * Real.pi)` other than `Real.pi`, and that the map `f` preserves `A` and reflects angles: `q (f x) = 2 * Real.pi - q x` for `x ∈ A`. -/
structure LacAngles_AsyncManyLinkAxisTargetFix (A : Finset P) (q : P → ℝ) (f : P → P) : Prop where
  inj : Set.InjOn q (A : Set P)
  bounds : ∀ x ∈ A, 0 < q x ∧ q x < 2 * Real.pi ∧ q x ≠ Real.pi
  mirror : ∀ x ∈ A, f x ∈ A ∧ q (f x) = 2 * Real.pi - q x

/-- If `hr : 0 < r`, `hs : 0 < s`, every `x ∈ A` satisfies `hnorm : ‖x - c‖ = r`, reflection in the line through `c` in the direction `lacPolar 0 s a` maps `A` onto itself (`himage`), and no `x ∈ A` lies on that line (`hoff`), then the clockwise angles from `lacPolar c r a` together with that reflection form a `LacAngles` structure on `A`. -/
private theorem lac_circle_angles {A : Finset P} {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) (hnorm : ∀ x ∈ A, ‖x - c‖ = r)
    (himage : A.image (reflect c (lacPolar 0 s a)) = A)
    (hoff : ∀ x ∈ A, ¬ OnLine c (lacPolar 0 s a) x) :
    LacAngles_AsyncManyLinkAxisTargetFix A (cw c (lacPolar c r a)) (reflect c (lacPolar 0 s a)) := by
  -- shared proof: `ucf_lac_circle_angles` (Shared/LacCircleAngles, cleanup #4975)
  obtain ⟨hinj, hb, hmir⟩ := ucf_lac_circle_angles hr hs a hnorm himage hoff
  exact ⟨hinj, hb, hmir⟩

/-- If `h : LacAngles A q f`, then exactly half the elements of `A` have `q x < Real.pi`: `(A.filter fun x => q x < Real.pi).card = A.card / 2`, and `A.card` is even, in the form `A.card = 2 * (A.card / 2)`. -/
private theorem lac_half_card {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkAxisTargetFix A q f) :
    (A.filter fun x => q x < Real.pi).card = A.card / 2 ∧
      A.card = 2 * (A.card / 2) := by
  -- shared proof: `ucf_lac_half_card` (Shared/LacHalfCard, cleanup #5045)
  exact ucf_lac_half_card h.inj h.bounds h.mirror

/-- The rank of `x` among `A` by the angle function `q`: the number of `y ∈ A` with `q y < q x`, counted as the cardinality of `A.filter fun y => q y < q x`. -/
noncomputable def lacRank_AsyncManyLinkAxisTargetFix (A : Finset P) (q : P → ℝ) (x : P) : ℕ :=
  (A.filter fun y => q y < q x).card

/-- The rank of the quarter-end representative of an angle `q` for a set of `n` angles: `0` if `q ≤ Real.pi / 2`, `n / 2 - 1` if `q ≤ Real.pi`, `n / 2` if `q ≤ 3 * Real.pi / 2`, and `n - 1` otherwise. -/
noncomputable def lacEndRank_AsyncManyLinkAxisTargetFix (n : ℕ) (q : ℝ) : ℕ :=
  if q ≤ Real.pi / 2 then 0
  else if q ≤ Real.pi then n / 2 - 1
  else if q ≤ 3 * Real.pi / 2 then n / 2
  else n - 1

/-- If `h : LacAngles A q f`, `hx : x ∈ A`, and `hm : ∀ y ∈ A, lacDepth (q x) ≤ lacDepth (q y)` says `x` has minimal depth, then `lacRank A q x = lacEndRank A.card (q x)`: a minimum-depth point has the rank determined by its quarter. -/
private theorem lac_min_rank {A : Finset P} {q : P → ℝ} {f : P → P} (h : LacAngles_AsyncManyLinkAxisTargetFix A q f)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkAxisTargetFix (q x) ≤ lacDepth_AsyncManyLinkAxisTargetFix (q y)) :
    lacRank_AsyncManyLinkAxisTargetFix A q x = lacEndRank_AsyncManyLinkAxisTargetFix A.card (q x) := by
  -- shared proof: `ucf_lac_min_rank` (Shared/LacMinRank, cleanup #5075)
  exact ucf_lac_min_rank lacDepth_AsyncManyLinkAxisTargetFix lacRank_AsyncManyLinkAxisTargetFix lacEndRank_AsyncManyLinkAxisTargetFix (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) h.inj h.bounds h.mirror hx hm

/-- If `h : LacAngles A q f`, `hn : 2 < A.card`, and `hm : ∀ y ∈ A, lacDepth (q x) ≤ lacDepth (q y)` says `x` has minimal depth, then `lacDepth (q x) < Real.pi / 2`: with at least three angles, a minimum depth cannot lie on the quarter boundary `Real.pi / 2`. -/
private theorem lac_min_depth_lt {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkAxisTargetFix A q f) (hn : 2 < A.card) {x : P}
    (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkAxisTargetFix (q x) ≤ lacDepth_AsyncManyLinkAxisTargetFix (q y)) :
    lacDepth_AsyncManyLinkAxisTargetFix (q x) < Real.pi / 2 := by
  -- shared proof: `ucf_lac_min_depth_lt` (Shared/LacMinDepthLt, cleanup #5035)
  exact ucf_lac_min_depth_lt lacDepth_AsyncManyLinkAxisTargetFix (fun _ => rfl) h.inj h.bounds hn hm

/-- The `k`th step of the regular `n`-gon grid: `2 * (k : ℝ) * Real.pi / n`, i.e. `k` times the angular spacing `2 * Real.pi / n`. -/
noncomputable def lacStep_AsyncManyLinkAxisTargetFix (n k : ℕ) : ℝ :=
  2 * (k : ℝ) * Real.pi / n

/-- The `k`th half-step grid angle for `n` points: `Real.pi / n + lacStep n k`, the `k`th step offset by half a spacing, so the grid points sit midway between the regular `n`-gon vertices. -/
noncomputable def lacGrid_AsyncManyLinkAxisTargetFix (n k : ℕ) : ℝ :=
  Real.pi / n + lacStep_AsyncManyLinkAxisTargetFix n k

/-- The `k`th half-step grid angle `lacGrid n k` is `(2 * (k : ℝ) + 1) * (Real.pi / n)`: the odd multiple of the half-spacing `Real.pi / n` corresponding to `k`. -/
private theorem lac_grid_mul (n k : ℕ) :
    lacGrid_AsyncManyLinkAxisTargetFix n k = (2 * (k : ℝ) + 1) * (Real.pi / n) :=
  ucf_lac_grid_mul n k (by unfold lacGrid_AsyncManyLinkAxisTargetFix lacStep_AsyncManyLinkAxisTargetFix; rfl)

/-- If `hn : 0 < n` and `hk : k < n`, then the half-step grid angle `lacGrid n k` lies between the first and last half-spacings: `Real.pi / n ≤ lacGrid n k ∧ lacGrid n k ≤ 2 * Real.pi - Real.pi / n`. -/
private theorem lac_grid_bounds {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    Real.pi / n ≤ lacGrid_AsyncManyLinkAxisTargetFix n k ∧ lacGrid_AsyncManyLinkAxisTargetFix n k ≤ 2 * Real.pi - Real.pi / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
  have hd := (div_pos Real.pi_pos hnR).le
  have he : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  rw [lac_grid_mul]
  constructor
  · have h := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 2 * (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]) hd
    simpa only [one_mul] using h
  · have h := mul_le_mul_of_nonneg_right (show 2 * (k : ℝ) + 1 ≤ 2 * n - 1 by linarith) hd
    linarith only [h, he]

/-- If `hn : 0 < n`, `hk : k < n` and `heven : n = 2 * (n / 2)`, then the depth of the half-step grid angle `lacGrid n k` is at least the half-spacing: `Real.pi / n ≤ lacDepth (lacGrid n k)`. Every grid point is at least one half-spacing from a multiple of `Real.pi`. -/
private theorem lac_grid_depth {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (heven : n = 2 * (n / 2)) : Real.pi / n ≤ lacDepth_AsyncManyLinkAxisTargetFix (lacGrid_AsyncManyLinkAxisTargetFix n k) := by
  obtain ⟨hl, hu⟩ := lac_grid_bounds hn hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := (div_pos Real.pi_pos hnR).le
  have he : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  have hm : Real.pi / n ≤ Real.pi - lacGrid_AsyncManyLinkAxisTargetFix n k ∨
      Real.pi / n ≤ lacGrid_AsyncManyLinkAxisTargetFix n k - Real.pi := by
    rw [lac_grid_mul]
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
  unfold lacDepth_AsyncManyLinkAxisTargetFix
  split_ifs <;> rcases hm with hm | hm <;> linarith

/-- If `hn : 0 < n` and `hk : k < n`, then reversing the index sends a half-step grid angle to its mirror in `(0, 2 * Real.pi)`: `lacGrid n (n - 1 - k) = 2 * Real.pi - lacGrid n k`. -/
private theorem lac_grid_reverse {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    lacGrid_AsyncManyLinkAxisTargetFix n (n - 1 - k) = 2 * Real.pi - lacGrid_AsyncManyLinkAxisTargetFix n k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lac_grid_mul, lac_grid_mul, Nat.cast_sub (show k ≤ n - 1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  field_simp [hnR.ne']
  ring

/-- If `hn : 3 ≤ n` and `heven : n = 2 * (n / 2)`, then for every angle `q` the quarter-end representative `lacEnd q (Real.pi / n)` at the half-spacing depth is a half-step grid angle: there exists `k < n` with `lacEnd q (Real.pi / n) = lacGrid n k`. -/
private theorem lac_grid_end {n : ℕ} (hn : 3 ≤ n) (heven : n = 2 * (n / 2)) (q : ℝ) :
    ∃ k < n, lacEnd_AsyncManyLinkAxisTargetFix q (Real.pi / n) = lacGrid_AsyncManyLinkAxisTargetFix n k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast heven
  have hmul : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  have hh : ((n / 2 : ℕ) : ℝ) * (Real.pi / n) = Real.pi / 2 := by
    have h : (2 * ((n / 2 : ℕ) : ℝ)) * (Real.pi / n) = Real.pi :=
      (congrArg (fun t : ℝ => t * (Real.pi / n)) hm.symm).trans hmul
    rw [mul_assoc] at h
    linarith only [h]
  unfold lacEnd_AsyncManyLinkAxisTargetFix
  split_ifs
  · refine ⟨0, by omega, ?_⟩
    simp [lacGrid_AsyncManyLinkAxisTargetFix, lacStep_AsyncManyLinkAxisTargetFix]
  · refine ⟨n / 2 - 1, by omega, ?_⟩
    rw [lac_grid_mul, Nat.cast_sub (show 1 ≤ n / 2 by omega), Nat.cast_one]
    linarith only [hh]
  · exact ⟨n / 2, by omega, by rw [lac_grid_mul]; linarith only [hh]⟩
  · refine ⟨n - 1, by omega, ?_⟩
    rw [lac_grid_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    linarith only [hmul]

/-- If `hd0 : 0 < d` and `hd1 : d < Real.pi / 2`, then the quarter-end representative `lacEnd q d` has depth exactly `d` and the same `lacEndRank n` as `q`: `lacDepth (lacEnd q d) = d ∧ lacEndRank n (lacEnd q d) = lacEndRank n q`. -/
private theorem lac_end_data (n : ℕ) (q : ℝ) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < Real.pi / 2) :
    lacDepth_AsyncManyLinkAxisTargetFix (lacEnd_AsyncManyLinkAxisTargetFix q d) = d ∧ lacEndRank_AsyncManyLinkAxisTargetFix n (lacEnd_AsyncManyLinkAxisTargetFix q d) = lacEndRank_AsyncManyLinkAxisTargetFix n q := by
  exact ucf_lac_end_data lacDepth_AsyncManyLinkAxisTargetFix lacEnd_AsyncManyLinkAxisTargetFix lacEndRank_AsyncManyLinkAxisTargetFix (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) n q hd0 hd1

/-- The regular `n`-gon with centre `c`, radius `r` and initial angle `φ`: the finite set of its vertices `polyVertex c r φ n j` for `j` ranging over `Finset.range n`. -/
noncomputable abbrev lacPoly_AsyncManyLinkAxisTargetFix (c : P) (r φ : ℝ) (n : ℕ) : Finset P :=
  (Finset.range n).image (polyVertex c r φ n)

/-- If `hr : 0 < r`, `hn : 0 < n` and `h` says either the `j`th vertex `polyVertex c r φ n j` is clockwise-minimal in `lacPoly c r φ n` from `b`, or its clockwise angle plus every step `lacStep n k` stays below `2 * Real.pi`, then the clockwise angles from `b` attained on `lacPoly c r φ n` are exactly the steps `lacStep n k` from the `j`th vertex, for `k < n`. -/
private theorem lac_poly_angles {c b : P} {r : ℝ} (hr : 0 < r)
    (φ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (h : (∀ z ∈ lacPoly_AsyncManyLinkAxisTargetFix c r φ n, cw c b (polyVertex c r φ n j) ≤ cw c b z) ∨
      ∀ k < n, cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkAxisTargetFix n k < 2 * Real.pi) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkAxisTargetFix c r φ n, cw c b z = u) ↔
      ∃ k < n, u = cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkAxisTargetFix n k := by
  exact ucf_lac_poly_angles hn _ _ j
    (fun k hk => by unfold lacStep_AsyncManyLinkAxisTargetFix; exact acc_poly_w c hr φ hn j hk)
    (acc_poly_img c hr φ hn j).symm (fun x w => acc_cw_cases c b x w) h
/-- If `hr : 0 < r`, `hn : 0 < n` and `h : LacAngles (lacPoly c r φ n) (cw c b) f`, then the clockwise angles from `b` attained on the regular `n`-gon `lacPoly c r φ n` are exactly the half-step grid angles `lacGrid n k`, for `k < n`: the polygon is in half-step position relative to `b`. -/
private theorem lac_poly_grid {c b : P} {r : ℝ} (hr : 0 < r) (φ : ℝ)
    {n : ℕ} (hn : 0 < n) {f : P → P}
    (h : LacAngles_AsyncManyLinkAxisTargetFix (lacPoly_AsyncManyLinkAxisTargetFix c r φ n) (cw c b) f) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkAxisTargetFix c r φ n, cw c b z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkAxisTargetFix n k := by
  have hne : (lacPoly_AsyncManyLinkAxisTargetFix c r φ n).Nonempty :=
    (Finset.nonempty_range_iff.2 hn.ne').image _
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (cw c b) hne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
  let p := polyVertex c r φ n j
  have hg := lac_poly_angles (b := b) hr φ hn j (Or.inl hmin)
  have hlast : ∀ z ∈ lacPoly_AsyncManyLinkAxisTargetFix c r φ n, cw c b z ≤ cw c b p + lacStep_AsyncManyLinkAxisTargetFix n (n - 1) := by
    intro z hz
    obtain ⟨k, hk, he⟩ := (hg _).1 ⟨z, hz, rfl⟩
    rw [he]
    have hkR : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ n - 1 by omega)
    unfold lacStep_AsyncManyLinkAxisTargetFix
    gcongr
  obtain ⟨z, hz, hzq⟩ := (hg (cw c b p + lacStep_AsyncManyLinkAxisTargetFix n (n - 1))).2 ⟨n - 1, by omega, rfl⟩
  obtain ⟨hfz, hfzq⟩ := h.mirror z hz
  obtain ⟨hfp, hfpq⟩ := h.mirror p hp
  have h₁ := hmin (f z) hfz
  have h₂ := hlast (f p) hfp
  change cw c b p ≤ cw c b (f z) at h₁
  rw [hfzq, hzq] at h₁
  rw [hfpq] at h₂
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : lacStep_AsyncManyLinkAxisTargetFix n (n - 1) = 2 * Real.pi - 2 * (Real.pi / n) := by
    unfold lacStep_AsyncManyLinkAxisTargetFix
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    field_simp [hnR.ne']
  have hpq : cw c b p = Real.pi / n := by linarith only [h₁, h₂, he]
  intro u
  simpa only [show polyVertex c r φ n j = p from rfl, hpq, lacGrid_AsyncManyLinkAxisTargetFix] using hg u

/-- If `hr : 0 < r`, `hs : 0 < s`, `hn : 3 ≤ n` and `heven : n = 2 * (n / 2)`, then the half-step polygon `B := lacPoly c r (a - Real.pi / n) n`, with angles `q := cw c (lacPolar c r a)` and reflection `f := reflect c (lacPolar 0 s a)`, is invariant under `f`, no point of `B` lies on the line through `c` in direction `lacPolar 0 s a`, and the angles `q` attained on `B` are exactly the half-step grid angles `lacGrid n k`, for `k < n`. -/
private theorem lac_halfstep_symmetry {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) {n : ℕ} (hn : 3 ≤ n)
    (heven : n = 2 * (n / 2)) :
    let B := lacPoly_AsyncManyLinkAxisTargetFix c r (a - Real.pi / n) n
    let q := cw c (lacPolar c r a)
    let f := reflect c (lacPolar 0 s a)
    B.image f = B ∧ (∀ t ∈ B, ¬ OnLine c (lacPolar 0 s a) t) ∧
      ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkAxisTargetFix n k := by
  dsimp only
  let δ := Real.pi / n
  let B := lacPoly_AsyncManyLinkAxisTargetFix c r (a - δ) n
  let q := cw c (lacPolar c r a)
  let f := reflect c (lacPolar 0 s a)
  change B.image f = B ∧ (∀ t ∈ B, ¬ OnLine c (lacPolar 0 s a) t) ∧
    ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkAxisTargetFix n k
  have hn0 : 0 < n := by omega
  obtain ⟨hδ0, hδ1⟩ := ucf_lac_delta_bounds hn
  have hbase : q (polyVertex c r (a - δ) n 0) = δ := by
    change cw c (lacPolar c r a)
      (lacPolar c r (a - δ + 2 * Real.pi * (0 : ℕ) / n)) = δ
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [lac_polar_cw c hr, show a - (a - δ) = δ by ring]
    exact fc_tm_nonneg hδ0.le (by linarith [Real.pi_pos])
  have hg : ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkAxisTargetFix n k := by
    have hb : ∀ k < n, q (polyVertex c r (a - δ) n 0) + lacStep_AsyncManyLinkAxisTargetFix n k < 2 * Real.pi := by
      intro k hk
      rw [hbase, ← show lacGrid_AsyncManyLinkAxisTargetFix n k = δ + lacStep_AsyncManyLinkAxisTargetFix n k from rfl]
      exact (lac_grid_bounds hn0 hk).2.trans_lt (by linarith)
    intro u
    have hg' := lac_poly_angles (b := lacPolar c r a) hr (a - δ) hn0 0 (Or.inr hb) u
    change (∃ z ∈ B, q z = u) ↔
      ∃ k < n, u = q (polyVertex c r (a - δ) n 0) + lacStep_AsyncManyLinkAxisTargetFix n k at hg'
    simpa only [hbase, lacGrid_AsyncManyLinkAxisTargetFix] using hg'
  have hnB : ∀ x ∈ B, ‖x - c‖ = r := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact acc_poly_norm c hr.le _ n j
  have hmap : ∀ x ∈ B, f x ∈ B ∧ q (f x) = 2 * Real.pi - q x := by
    intro x hx
    obtain ⟨k, hk, hq⟩ := (hg _).1 ⟨x, hx, rfl⟩
    have hx0 : 0 < q x := by
      rw [hq]
      exact hδ0.trans_le (lac_grid_bounds hn0 hk).1
    obtain ⟨hfn, hfq⟩ := ucf_lac_reflected_cw hr hs (hnB x hx) a hx0
    change ‖f x - c‖ = r at hfn
    change q (f x) = 2 * Real.pi - q x at hfq
    obtain ⟨z, hz, hzq⟩ := (hg (2 * Real.pi - q x)).2
      ⟨n - 1 - k, by omega, by rw [hq, lac_grid_reverse hn0 hk]⟩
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
    have hd0 : 0 < lacDepth_AsyncManyLinkAxisTargetFix (q x) := by
      rw [hq]
      exact hδ0.trans_le (lac_grid_depth hn0 hk heven)
    have hd1 := (lac_depth_bounds (fc_cw_mem c (lacPolar c r a) x).1
      (fc_cw_mem c (lacPolar c r a) x).2.le).2
    have hz : lineDist c (lacPolar 0 s a) x = 0 := by
      simpa [lineDist, OnLine] using hline
    rw [lac_line_depth hr hs (hnB x hx) a] at hz
    exact (mul_pos (mul_pos hs hr)
      (Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos]))).ne' hz

/-- If `hr : 0 < r`, `hn : 3 ≤ A.card`, `hcard : B.card = A.card`, `hA` and `hB` are `LacAngles` structures for `A` and `B` by the clockwise angles `q := cw c (lacPolar c r a)`, every point of `A` and of `B` lies at distance `r` from `c` (`hnA`, `hnB`), the angles attained on `B` are the half-step grid angles `lacGrid A.card k` (`hg`), `hx : x ∈ A`, and `hm` says `x` has minimal depth in `A`, then `B` contains a point `y` of the same rank as `x` and of minimal depth in `B`, and every other minimum-depth point `t` of `B` is strictly farther from `x` than `y` is. -/
private theorem lac_best_end {A B : Finset P} {c : P} {r : ℝ} (hr : 0 < r)
    (a : ℝ) {f : P → P} (hn : 3 ≤ A.card) (hcard : B.card = A.card)
    (hA : LacAngles_AsyncManyLinkAxisTargetFix A (cw c (lacPolar c r a)) f)
    (hB : LacAngles_AsyncManyLinkAxisTargetFix B (cw c (lacPolar c r a)) f)
    (hnA : ∀ x ∈ A, ‖x - c‖ = r) (hnB : ∀ x ∈ B, ‖x - c‖ = r)
    (hg : ∀ u : ℝ, (∃ z ∈ B, cw c (lacPolar c r a) z = u) ↔
      ∃ k < A.card, u = lacGrid_AsyncManyLinkAxisTargetFix A.card k)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A,
      lacDepth_AsyncManyLinkAxisTargetFix (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkAxisTargetFix (cw c (lacPolar c r a) y)) :
    let q := cw c (lacPolar c r a)
    ∃ y ∈ B, lacRank_AsyncManyLinkAxisTargetFix A q x = lacRank_AsyncManyLinkAxisTargetFix B q y ∧
      (∀ t ∈ B, lacDepth_AsyncManyLinkAxisTargetFix (q y) ≤ lacDepth_AsyncManyLinkAxisTargetFix (q t)) ∧
      ∀ t ∈ B, (∀ z ∈ B, lacDepth_AsyncManyLinkAxisTargetFix (q t) ≤ lacDepth_AsyncManyLinkAxisTargetFix (q z)) →
        t = y ∨ dist x y < dist x t := by
  dsimp only
  let q := cw c (lacPolar c r a)
  let n := A.card
  let d := Real.pi / n
  have hn0 : 0 < n := by dsimp [n]; omega
  have heven : n = 2 * (n / 2) := (lac_half_card hA).2
  obtain ⟨hd0, hd1⟩ := ucf_lac_delta_bounds hn
  obtain ⟨y, hy, hyq⟩ := (hg (lacEnd_AsyncManyLinkAxisTargetFix (q x) d)).2 (lac_grid_end hn heven (q x))
  have hyq' : q y = lacEnd_AsyncManyLinkAxisTargetFix (q x) d := hyq
  obtain ⟨hyD, hyR⟩ := lac_end_data n (q x) hd0 hd1
  have hD : lacDepth_AsyncManyLinkAxisTargetFix (q y) = d := by rw [hyq', hyD]
  have hym : ∀ t ∈ B, lacDepth_AsyncManyLinkAxisTargetFix (q y) ≤ lacDepth_AsyncManyLinkAxisTargetFix (q t) := by
    intro t ht
    obtain ⟨k, hk, htq⟩ := (hg _).1 ⟨t, ht, rfl⟩
    change q t = lacGrid_AsyncManyLinkAxisTargetFix n k at htq
    rw [hD, htq]
    exact lac_grid_depth hn0 hk heven
  have hR : lacRank_AsyncManyLinkAxisTargetFix A q x = lacRank_AsyncManyLinkAxisTargetFix B q y := by
    calc
      lacRank_AsyncManyLinkAxisTargetFix A q x = lacEndRank_AsyncManyLinkAxisTargetFix A.card (q x) := lac_min_rank hA hx hm
      _ = lacEndRank_AsyncManyLinkAxisTargetFix B.card (q y) :=
        hyR.symm.trans (congrArg₂ lacEndRank_AsyncManyLinkAxisTargetFix hcard.symm hyq'.symm)
      _ = lacRank_AsyncManyLinkAxisTargetFix B q y := (lac_min_rank hB hy hym).symm
  refine ⟨y, hy, hR, hym, ?_⟩
  intro t ht htm
  by_cases hty : t = y
  · exact Or.inl hty
  · right
    have htD : lacDepth_AsyncManyLinkAxisTargetFix (q t) = d := le_antisymm ((htm y hy).trans hD.le)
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

/-- If `hx : x ∈ A`, then `q x < q y` if and only if `lacRank A q x < lacRank A q y`: the rank order by `q` is the order of the values of `q`. -/
private theorem lac_rank_lt {A : Finset P} {q : P → ℝ} {x y : P} (hx : x ∈ A) :
    q x < q y ↔ lacRank_AsyncManyLinkAxisTargetFix A q x < lacRank_AsyncManyLinkAxisTargetFix A q y := by
  -- shared proof: `ucf_lac_rank_lt` (Shared/LacRankLt, cleanup #5135)
  unfold lacRank_AsyncManyLinkAxisTargetFix
  exact ucf_lac_rank_lt hx

private theorem lac_rank_inj {A : Finset P} {q : P → ℝ} (hq : Set.InjOn q (A : Set P))
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (he : lacRank_AsyncManyLinkAxisTargetFix A q x = lacRank_AsyncManyLinkAxisTargetFix A q y) :
    x = y := by
  -- shared proof: `ucf_lac_rank_inj` (Shared/LacRankInj, cleanup #5024)
  exact ucf_lac_rank_inj hq hx hy he

private theorem lac_rank_first {A : Finset P} {c b p : P} (hc : center A = c)
    (hp : ∀ z ∈ A, cw c b p ≤ cw c b z) {x : P} (hx : x ∈ A) :
    lacRank_AsyncManyLinkAxisTargetFix A (cw c b) x = (A.filter fun z => cw (center A) p z < cw (center A) p x).card := by
  unfold lacRank_AsyncManyLinkAxisTargetFix
  exact ucf_lac_rank_first hc hp hx

private theorem lac_sorted_iso {A B : Finset P} {c b : P} (hcA : center A = c)
    (hcB : center B = c) (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B)
    (hcard : B.card = A.card) (hne : A.Nonempty) :
    ∃ g, IsOrderIso A B g ∧ ∀ x ∈ A, lacRank_AsyncManyLinkAxisTargetFix B (cw c b) (g x) = lacRank_AsyncManyLinkAxisTargetFix A (cw c b) x := by
  obtain ⟨g, hg, hgr⟩ := ucf_lac_sorted_iso hcA hcB hCA hCB hcard hne
    (fun hx hy => acc_iso hCA hCB hcard hx hy) mlg_iso_congr
  refine ⟨g, hg, ?_⟩
  intro x hx
  unfold lacRank_AsyncManyLinkAxisTargetFix
  exact hgr x hx

theorem axf_dot_ne {v : P} (hv : v ≠ 0) : dot v v ≠ 0 := by
  exact ucf_dot_self_ne hv

theorem axf_invol {c v : P} (hs : dot v v ≠ 0) (y : P) :
    reflect c v (reflect c v y) = y :=
  ucf_reflect_invol hs y

theorem axf_fix {c v x : P} (hs : dot v v ≠ 0) (h : OnLine c v x) :
    reflect c v x = x :=
  ucf_reflect_fix hs h

theorem axf_line {c v p : P} (h : reflect c v p = p) : OnLine c v p := by
  exact ucf_reflect_fixed_on_line h

/-- A reflection in a line through `c` reverses clockwise angles. -/
theorem axf_cw {c v a b : P} (hs : dot v v ≠ 0) (ha : a ≠ c) (hb : b ≠ c) :
    cw c (reflect c v a) (reflect c v b) = cw c b a := by
  have hG := frame_cw (mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)) c a b ha hb
  have hd : ¬ 0 < (mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)).R.det := mlgRef_det hs rfl
  rw [mlgFrame_center, mlgRef_reflect hs a, mlgRef_reflect hs b] at hG
  simp only [hd, ↓reduceIte] at hG
  exact hG

theorem axf_ne_center {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) (hr : 0 < radius U) {x : P}
    (hx : x ∈ U) : x ≠ center U := by
  intro h
  have := hU x hx
  unfold OnSEC at this
  rw [h, dist_self] at this
  linarith

theorem axf_mem {U : Finset P} {v : P} (hvax : IsAxis U v) {x : P} (hx : x ∈ U) :
    reflect (center U) v x ∈ U := by
  have h := Finset.mem_image_of_mem (reflect (center U) v) hx
  rw [hvax.2] at h
  exact h

theorem axf_count {U : Finset P} {v : P} (hvax : IsAxis U v) (Q : P → Prop) :
    (U.filter fun z => Q (reflect (center U) v z)).card = (U.filter Q).card := by
  have hs := axf_dot_ne hvax.1
  have hinj : Function.Injective (reflect (center U) v) :=
    Function.LeftInverse.injective (axf_invol hs)
  conv_rhs => rw [← hvax.2, Finset.filter_image]
  rw [Finset.card_image_of_injective _ hinj]

/-- Thin application of `ucf_conc_symm` (`Shared/AuConcSymm`). -/
theorem axf_conc_symm {S : Finset P} {x y : P} (h : Concordant S x y) : Concordant S y x :=
  ucf_conc_symm h

theorem axf_conc_side {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) (hr : 0 < radius U) {v : P}
    (hvax : IsAxis U v) {x y : P} (hx : x ∈ U) (hy : y ∈ U) {k : ℕ}
    (h1 : cw (center U) x y = 2 * k * Real.pi / U.card)
    (h2 : (U.filter fun z => cw (center U) x z ≤ cw (center U) x y).card = k + 1) :
    cw (center U) (reflect (center U) v y) (reflect (center U) v x) =
        2 * k * Real.pi / U.card ∧
      (U.filter fun z => cw (center U) (reflect (center U) v y) z ≤
        cw (center U) (reflect (center U) v y) (reflect (center U) v x)).card = k + 1 := by
  have hs := axf_dot_ne hvax.1
  have hxc := axf_ne_center hU hr hx
  have hyc := axf_ne_center hU hr hy
  rw [axf_cw hs hyc hxc]
  refine ⟨h1, ?_⟩
  rw [← axf_count hvax, ← h2]
  congr 1
  apply Finset.filter_congr
  intro z hz
  rw [axf_cw hs hyc (axf_ne_center hU hr hz)]
  have hm := (fc_cw_mem (center U) x z).2
  rcases acc_cw_cases (center U) x z y with ⟨hle, he⟩ | ⟨hlt, he⟩
  · rw [he]
    constructor
    · intro _; exact hle
    · intro _; linarith [(fc_cw_mem (center U) x z).1]
  · rw [he]
    constructor
    · intro h; linarith
    · intro h; linarith

theorem axf_conc {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) (hr : 0 < radius U) {v : P}
    (hvax : IsAxis U v) {x y : P} (hx : x ∈ U) (hy : y ∈ U) (h : Concordant U x y) :
    Concordant U (reflect (center U) v x) (reflect (center U) v y) := by
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨k, Or.inr (axf_conc_side hU hr hvax hx hy h1 h2)⟩
  · exact ⟨k, Or.inl (axf_conc_side hU hr hvax hy hx h1 h2)⟩

/-- An axis reflection maps the unique heaviest concordance class into itself. -/
theorem axf_class {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) (hr : 0 < radius U) {y : P}
    (hy : y ∈ U) (huniq : ∀ D ∈ heaviestClasses U Finset.card, D = concordanceClass U y)
    {v : P} (hvax : IsAxis U v) {z : P} (hz : z ∈ concordanceClass U y) :
    reflect (center U) v z ∈ concordanceClass U y := by
  have hs := axf_dot_ne hvax.1
  set ρ := reflect (center U) v with hρ
  have hinj : Function.Injective ρ := Function.LeftInverse.injective (axf_invol hs)
  have hne : U.Nonempty := ⟨y, hy⟩
  obtain ⟨D0, hD0, hmax⟩ :=
    Finset.exists_max_image (U.image (concordanceClass U)) Finset.card (hne.image _)
  have hD0h : D0 ∈ heaviestClasses U Finset.card := by
    unfold heaviestClasses
    exact Finset.mem_filter.2 ⟨hD0, hmax⟩
  have hCh := huniq D0 hD0h
  have hyD : ρ y ∈ U := axf_mem hvax hy
  have hsub : (concordanceClass U y).image ρ ⊆ concordanceClass U (ρ y) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨huU, hyu⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨axf_mem hvax huU, axf_conc hU hr hvax hy huU hyu⟩
  have hcard : (concordanceClass U y).card ≤ (concordanceClass U (ρ y)).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj] at this
  have hDh : concordanceClass U (ρ y) ∈ heaviestClasses U Finset.card := by
    unfold heaviestClasses
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hyD, fun E hE => ?_⟩
    have := hmax E hE
    rw [hCh] at this
    omega
  rw [← huniq _ hDh]
  exact hsub (Finset.mem_image_of_mem _ hz)

theorem axf_class_conc {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) {y x z : P}
    (hy : y ∈ U) (hx : x ∈ concordanceClass U y) (hz : z ∈ concordanceClass U y) :
    Concordant U x z := by
  obtain ⟨hxU, hyx⟩ := Finset.mem_filter.1 hx
  obtain ⟨hzU, hyz⟩ := Finset.mem_filter.1 hz
  exact concordant_trans hU hxU hy hzU (axf_conc_symm hyx) hyz

/-- An order isomorphism onto a regular polygon on the circle of `U` that fixes `x₀` fixes every
point concordant with `x₀`. -/
theorem axf_iso_fix {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) (hr : 0 < radius U)
    (h2 : 2 ≤ U.card) {φ : ℝ} {g : P → P}
    (hg : IsOrderIso U
      ((Finset.range U.card).image (polyVertex (center U) (radius U) φ U.card)) g)
    {x0 x : P} (hx0 : x0 ∈ U) (hx : x ∈ U) (hg0 : g x0 = x0) (hc : Concordant U x0 x) :
    g x = x := by
  have hn0 : 0 < U.card := by omega
  have hnR : (0 : ℝ) < U.card := by exact_mod_cast hn0
  have hC := fc_noCoRad_onSEC hU
  obtain ⟨k, hk1, hk2⟩ := acc_of_res hC x0 hx0 hx ((acc_concordant_iff hC x0 hx0 hx).1 hc)
  have hk : k < U.card := by
    have h := (fc_cw_mem (center U) x0 x).2
    rw [hk1, div_lt_iff₀ hnR] at h
    have h3 : (k : ℝ) < U.card := by nlinarith [Real.pi_pos]
    exact_mod_cast h3
  have hrank : (U.filter fun w => cw (center U) x0 w < cw (center U) x0 x).card = k := by
    rw [acc_le_card hC hx] at hk2
    omega
  have hxseq : cwSeq U x0 k = x := acc_seq_rank_eq hC hx0 hx hrank
  have hx0T : x0 ∈ (Finset.range U.card).image
      (polyVertex (center U) (radius U) φ U.card) := by
    have h := hg.1.mapsTo hx0
    rw [hg0] at h
    exact h
  have hgx : g x = cwSeq ((Finset.range U.card).image
      (polyVertex (center U) (radius U) φ U.card)) x0 k := by
    rw [← hxseq, mlg_seq_iso hg hx0 k, hg0]
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx0T
  have hcT := (acc_poly_center (center U) hr φ h2).1
  have hCT := acc_poly_noCoRad (center U) hr φ h2
  have hw := acc_poly_w (center U) hr φ hn0 a hk
  have hw' : cw (center U) x0 (polyVertex (center U) (radius U) φ U.card
      ((a + U.card - k) % U.card)) = 2 * k * Real.pi / U.card := by
    rw [← ha]; exact hw
  have hWx : polyVertex (center U) (radius U) φ U.card ((a + U.card - k) % U.card) = x := by
    apply mlg_eq_of_cw (c := center U) (p := x0)
    · rw [acc_poly_norm _ hr.le, ← dist_eq_norm]
      exact (hU x hx).symm
    · rw [hw', hk1]
  have hWT : polyVertex (center U) (radius U) φ U.card ((a + U.card - k) % U.card) ∈
      (Finset.range U.card).image (polyVertex (center U) (radius U) φ U.card) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hn0))
  have hlt := acc_poly_card_lt (center U) hr φ hn0 a hk.le
  rw [ha] at hlt
  rw [hgx, ← hWx]
  apply acc_seq_rank_eq hCT hx0T hWT
  rw [hcT, hw']
  exact hlt

/-- Seen from a point `x₀` of an axis `w`, the residue of the mirror image of `z` is
`-accRes x₀ z - 4π`. -/
theorem axf_res_reflect {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) (hr : 0 < radius U) {w : P}
    (hwax : IsAxis U w) {x0 z : P} (hx0 : x0 ∈ U) (hz : z ∈ U)
    (hx0w : reflect (center U) w x0 = x0) (hzx : z ≠ x0) :
    accRes U x0 (reflect (center U) w z) = -accRes U x0 z - 4 * Real.pi := by
  have hs := axf_dot_ne hwax.1
  have hC := fc_noCoRad_onSEC hU
  set c := center U with hc
  set ρ := reflect c w with hρ
  have hx0c := axf_ne_center hU hr hx0
  -- clockwise angle from `x₀` to a mirror image
  have hcwρ : ∀ u ∈ U, cw c x0 (ρ u) = cw c u x0 := by
    intro u hu
    have := axf_cw (c := c) (v := w) hs hx0c (axf_ne_center hU hr hu)
    rwa [show reflect c w x0 = x0 from hx0w] at this
  have hrev : ∀ u ∈ U, u ≠ x0 → 0 < cw c x0 u ∧ cw c u x0 = 2 * Real.pi - cw c x0 u := by
    intro u hu hux
    have hpos : 0 < cw c x0 u := by
      rcases (fc_cw_mem c x0 u).1.lt_or_eq with h | h
      · exact h
      · exact absurd (fc_inj hC hx0 hu h.symm) (Ne.symm hux)
    refine ⟨hpos, ?_⟩
    rw [fc_cw_trans c x0 u x0, fc_cw_self, zero_sub,
      fc_tm_neg (by linarith [(fc_cw_mem c x0 u).2]) (by linarith)]
    ring
  obtain ⟨hzpos, hzrev⟩ := hrev z hz hzx
  -- the count
  have hset : (U.filter fun u => cw c x0 u ≤ cw c x0 (ρ z)) =
      (U.filter fun u => cw c x0 (ρ u) ≤ cw c x0 (ρ z)).image ρ := by
    conv_lhs => rw [← hwax.2]
    rw [Finset.filter_image]
  have hinj : Function.Injective ρ := Function.LeftInverse.injective (axf_invol hs)
  have hcount : (U.filter fun u => cw c x0 u ≤ cw c x0 (ρ z)).card + 1 +
      (U.filter fun u => cw c x0 u ≤ cw c x0 z).card = U.card + 3 := by
    rw [hset, Finset.card_image_of_injective _ hinj]
    have hB : (U.filter fun u => cw c x0 (ρ u) ≤ cw c x0 (ρ z)) =
        insert x0 (U.filter fun u => ¬ cw c x0 u < cw c x0 z) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, not_lt]
      constructor
      · rintro ⟨hu, h⟩
        by_cases hux : u = x0
        · exact Or.inl hux
        · right
          refine ⟨hu, ?_⟩
          rw [hcwρ u hu, hcwρ z hz, (hrev u hu hux).2, hzrev] at h
          linarith
      · rintro (hux | ⟨hu, h⟩)
        · rw [hux]
          refine ⟨hx0, ?_⟩
          rw [hcwρ _ hx0, hcwρ z hz, fc_cw_self]
          exact (fc_cw_mem c z x0).1
        · refine ⟨hu, ?_⟩
          have hux : u ≠ x0 := by
            rintro rfl
            rw [fc_cw_self] at h
            linarith
          rw [hcwρ u hu, hcwρ z hz, (hrev u hu hux).2, hzrev]
          linarith
    have hx0n : x0 ∉ U.filter fun u => ¬ cw c x0 u < cw c x0 z := by
      rw [Finset.mem_filter, fc_cw_self]
      push Not
      intro _
      exact hzpos
    rw [hB, Finset.card_insert_of_notMem hx0n, acc_le_card hC hz]
    have := Finset.card_filter_add_card_filter_not
      (s := U) (fun u => cw c x0 u < cw c x0 z)
    rw [← hc]
    omega
  unfold accRes
  rw [← hc]
  generalize (U.filter fun u => cw c x0 u ≤ cw c x0 (ρ z)).card = A at hcount ⊢
  generalize (U.filter fun u => cw c x0 u ≤ cw c x0 z).card = B at hcount ⊢
  rw [hcwρ z hz, hzrev]
  have hR : (A : ℝ) + 1 + B = U.card + 3 := by exact_mod_cast hcount
  linear_combination (-2 * Real.pi) * hR

theorem axf_res_self {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) {x0 : P} (hx0 : x0 ∈ U) :
    accRes U x0 x0 = -2 * Real.pi := by
  have hC := fc_noCoRad_onSEC hU
  unfold accRes
  rw [acc_le_card hC hx0, fc_cw_self]
  have h0 : (U.filter fun w => cw (center U) x0 w < 0) = ∅ :=
    Finset.filter_false_of_mem fun w _ => not_lt.2 (fc_cw_mem _ _ _).1
  rw [h0]
  simp

theorem axf_count_of {X : Finset P} {f : P → P} (hinj : Function.Injective f)
    (himg : X.image f = X) (Q : P → Prop) :
    (X.filter fun z => Q (f z)).card = (X.filter Q).card := by
  conv_rhs => rw [← himg, Finset.filter_image]
  rw [Finset.card_image_of_injective _ hinj]

private theorem axf_le_rank {X : Finset P} {q : P → ℝ} (hinj : Set.InjOn q (X : Set P)) {z : P}
    (hz : z ∈ X) : (X.filter fun w => q w ≤ q z).card = lacRank_AsyncManyLinkAxisTargetFix X q z + 1 := by
  have heq : (X.filter fun w => q w ≤ q z) = insert z (X.filter fun w => q w < q z) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw, h⟩
      rcases h.lt_or_eq with h' | h'
      · exact Or.inr ⟨hw, h'⟩
      · exact Or.inl (hinj hw hz h')
    · rintro (h | ⟨hw, h⟩)
      · rw [h]; exact ⟨hz, le_rfl⟩
      · exact ⟨hw, h.le⟩
  rw [heq, Finset.card_insert_of_notMem (by simp)]
  rfl

/-- A point concordant with its mirror image sits on the half-step grid at its own rank. -/
private theorem axf_grid {X : Finset P} {c : P} {r s : ℝ} (hs : 0 < s) (a : ℝ)
    (hcX : center X = c) (hC : ¬ IsCoRadial X)
    (hX : LacAngles_AsyncManyLinkAxisTargetFix X (cw c (lacPolar c r a)) (reflect c (lacPolar 0 s a)))
    (himg : X.image (reflect c (lacPolar 0 s a)) = X) {z : P} (hz : z ∈ X)
    (hzc : Concordant X z (reflect c (lacPolar 0 s a) z)) :
    cw c (lacPolar c r a) z = lacGrid_AsyncManyLinkAxisTargetFix X.card (lacRank_AsyncManyLinkAxisTargetFix X (cw c (lacPolar c r a)) z) := by
  have hv0 : lacPolar 0 s a ≠ 0 := by
    intro h
    have := lac_polar_norm (0 : P) hs.le a
    rw [h, sub_zero, norm_zero] at this
    linarith
  have hinjf : Function.Injective (reflect c (lacPolar 0 s a)) :=
    Function.LeftInverse.injective (axf_invol (axf_dot_ne hv0))
  obtain ⟨hfz, hqf⟩ := hX.mirror z hz
  have h := (acc_concordant_iff hC (lacPolar c r a) hz hfz).1 hzc
  unfold accRes at h
  rw [hcX] at h
  have hn0 : 0 < X.card := Finset.card_pos.2 ⟨z, hz⟩
  have hnR : (0 : ℝ) < X.card := by exact_mod_cast hn0
  -- counts
  have h1 := axf_le_rank hX.inj hz
  have h2 : (X.filter fun w => cw c (lacPolar c r a) w ≤
      cw c (lacPolar c r a) (reflect c (lacPolar 0 s a) z)).card +
      lacRank_AsyncManyLinkAxisTargetFix X (cw c (lacPolar c r a)) z = X.card := by
    rw [← axf_count_of hinjf himg]
    have hc : (X.filter fun w => cw c (lacPolar c r a) (reflect c (lacPolar 0 s a) w) ≤
        cw c (lacPolar c r a) (reflect c (lacPolar 0 s a) z)) =
        X.filter fun w => ¬ cw c (lacPolar c r a) w < cw c (lacPolar c r a) z := by
      apply Finset.filter_congr
      intro w hw
      rw [(hX.mirror w hw).2, hqf, not_lt]
      constructor <;> intro h <;> linarith
    rw [hc]
    unfold lacRank_AsyncManyLinkAxisTargetFix
    have := Finset.card_filter_add_card_filter_not (s := X)
      (fun w => cw c (lacPolar c r a) w < cw c (lacPolar c r a) z)
    omega
  rw [h1] at h
  generalize (X.filter fun w => cw c (lacPolar c r a) w ≤
      cw c (lacPolar c r a) (reflect c (lacPolar 0 s a) z)).card = M at h h2
  rw [hqf] at h
  generalize lacRank_AsyncManyLinkAxisTargetFix X (cw c (lacPolar c r a)) z = k at h h2 ⊢
  have h2R : (M : ℝ) + k = X.card := by exact_mod_cast h2
  rw [lac_grid_mul]
  have hk : (X.card : ℝ) * cw c (lacPolar c r a) z = (2 * k + 1) * Real.pi := by
    push_cast at h
    linear_combination h / 2 - Real.pi * h2R
  field_simp
  linear_combination hk

/-- Clause 4 of the point-target correspondence: at an unoccupied axis the order isomorphism
sends the point of rank `k` (clockwise from the axis) to the vertex of rank `k`, so it fixes every
point concordant with its mirror image. -/
private theorem axf_unoccupied {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) (hr : 0 < radius U)
    (h3 : 3 ≤ U.card) {φ : ℝ} {τ' : P → P}
    (hiso : IsOrderIso U (lacPoly_AsyncManyLinkAxisTargetFix (center U) (radius U) φ U.card) τ')
    (hno : ¬ ∃ x ∈ U, OnSomeAxis U x) {v : P} (hvax : IsAxis U v)
    (hBs : (lacPoly_AsyncManyLinkAxisTargetFix (center U) (radius U) φ U.card).image (reflect (center U) v) =
      lacPoly_AsyncManyLinkAxisTargetFix (center U) (radius U) φ U.card)
    (hBo : ∀ t ∈ lacPoly_AsyncManyLinkAxisTargetFix (center U) (radius U) φ U.card, ¬ OnLine (center U) v t)
    (hmin : ∀ x ∈ U, (∀ y ∈ U, lineDist (center U) v x ≤ lineDist (center U) v y) →
      τ' x ∈ (lacPoly_AsyncManyLinkAxisTargetFix (center U) (radius U) φ U.card).filter
        (fun t => ∀ u ∈ lacPoly_AsyncManyLinkAxisTargetFix (center U) (radius U) φ U.card,
          lineDist (center U) v t ≤ lineDist (center U) v u) ∧
      ∀ t ∈ (lacPoly_AsyncManyLinkAxisTargetFix (center U) (radius U) φ U.card).filter
        (fun t => ∀ u ∈ lacPoly_AsyncManyLinkAxisTargetFix (center U) (radius U) φ U.card,
          lineDist (center U) v t ≤ lineDist (center U) v u),
        dist x (τ' x) ≤ dist x t)
    {z : P} (hz : z ∈ U) (hzc : Concordant U z (reflect (center U) v z)) : τ' z = z := by
  have hC := fc_noCoRad_onSEC hU
  have hn0 : 0 < U.card := by omega
  have hne : U.Nonempty := Finset.card_pos.1 hn0
  let c := center U
  let r := radius U
  let a := argAt 0 v
  let s := ‖v‖
  have hs : 0 < s := norm_pos_iff.2 hvax.1
  have hvp : lacPolar 0 s a = v := ucf_lac_polar_of_arg hs (by rw [sub_zero])
  have hnS : ∀ x ∈ U, ‖x - c‖ = r := fun x hx => by
    rw [← dist_eq_norm]
    exact hU x hx
  have hSsym : U.image (reflect c (lacPolar 0 s a)) = U := by
    rw [hvp]
    exact hvax.2
  have hoff : ∀ x ∈ U, ¬ OnLine c (lacPolar 0 s a) x := by
    intro x hx h
    rw [hvp] at h
    exact hno ⟨x, hx, v, hvax, h⟩
  have hS := lac_circle_angles hr hs a hnS hSsym hoff
  let B := lacPoly_AsyncManyLinkAxisTargetFix c r φ U.card
  have hnB : ∀ x ∈ B, ‖x - c‖ = r := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact acc_poly_norm c hr.le φ U.card j
  have hBs' : B.image (reflect c (lacPolar 0 s a)) = B := by
    rw [hvp]
    exact hBs
  have hBo' : ∀ t ∈ B, ¬ OnLine c (lacPolar 0 s a) t := by
    intro t ht
    rw [hvp]
    exact hBo t ht
  have hB := lac_circle_angles hr hs a hnB hBs' hBo'
  have hcB : center B = c := (acc_poly_center c hr φ (by omega : 2 ≤ U.card)).1
  have hCB : ¬ IsCoRadial B := acc_poly_noCoRad c hr φ (by omega)
  have hcard : B.card = U.card := acc_poly_card c hr φ hn0
  have hg := lac_poly_grid (b := lacPolar c r a) hr φ hn0 hB
  obtain ⟨x, hx, hxm⟩ := Finset.exists_min_image U
    (fun z => lacDepth_AsyncManyLinkAxisTargetFix (cw c (lacPolar c r a) z)) hne
  obtain ⟨y, hy, hyR, hym, hnear⟩ :=
    lac_best_end hr a h3 hcard hS hB hnS hnB hg hx hxm
  have hlx : ∀ y' ∈ U, lineDist c v x ≤ lineDist c v y' := by
    intro y' hy'
    have h := (lac_line_le hr hs (hnS x hx) (hnS y' hy') a).2 (hxm y' hy')
    rwa [hvp] at h
  obtain ⟨hτx, hτd⟩ := hmin x hx hlx
  obtain ⟨hτB, hτm⟩ := Finset.mem_filter.1 hτx
  have hyl : y ∈ B.filter (fun t => ∀ u ∈ B, lineDist c v t ≤ lineDist c v u) := by
    refine Finset.mem_filter.2 ⟨hy, fun t ht => ?_⟩
    have h := (lac_line_le hr hs (hnB y hy) (hnB t ht) a).2 (hym t ht)
    rwa [hvp] at h
  have hτy : τ' x = y := by
    rcases hnear (τ' x) hτB (fun z hz => (lac_line_le hr hs (hnB _ hτB) (hnB z hz) a).1
        (by rw [hvp]; exact hτm z hz)) with he | he
    · exact he
    · exact absurd (hτd y hyl) (not_le.2 he)
  obtain ⟨g, hgiso, hgR⟩ := lac_sorted_iso (b := lacPolar c r a) rfl hcB hC hCB hcard hne
  have hey : g x = y := lac_rank_inj hB.inj (hgiso.1.mapsTo hx) hy ((hgR x hx).trans hyR)
  have hagree := ucf_iso_unique hC hgiso hiso hx (hey.trans hτy.symm)
  have hrank : lacRank_AsyncManyLinkAxisTargetFix B (cw c (lacPolar c r a)) (τ' z) =
      lacRank_AsyncManyLinkAxisTargetFix U (cw c (lacPolar c r a)) z := by
    rw [← hagree z hz]
    exact hgR z hz
  have hτzB : τ' z ∈ B := hiso.1.mapsTo hz
  have hKU := axf_grid hs a rfl hC hS hSsym hz (by rw [hvp]; exact hzc)
  have hfB : reflect c (lacPolar 0 s a) (τ' z) ∈ B := (hB.mirror _ hτzB).1
  have hKB := axf_grid hs a hcB hCB hB hBs' hτzB
    (acc_poly_conc c hr φ (by omega) hτzB hfB)
  rw [hcard, hrank, ← hKU] at hKB
  apply mlg_eq_of_cw (c := c) (p := lacPolar c r a)
  · rw [hnB _ hτzB, hnS z hz]
  · exact hKB


theorem mlug_axis_target_fix {U : Finset P} (hU : ∀ x ∈ U, OnSEC U x) (hr : 0 < radius U)
    (h3 : 3 ≤ U.card) {y : P} (hy : y ∈ U)
    (huniq : ∀ D ∈ heaviestClasses U Finset.card, D = concordanceClass U y)
    (hax : HasAxis U) {τ : P → P} (hτ : IsTargetMap U τ) :
    ∀ x ∈ concordanceClass U y, τ x = x := by
  have hC := fc_noCoRad_onSEC hU
  have hP := acc_primeSet hr hU
  have hE : extPts U = U := Finset.filter_true_of_mem hU
  obtain ⟨σ, φ, τ', hbody⟩ := hτ
  dsimp only at hbody
  rw [hP] at hbody
  obtain ⟨-, hσ, hiso, hττ, h5⟩ := hbody
  have he : ∀ x ∈ U, τ x = τ' x := fun x hx => by
    rw [hττ x hx, hσ x (by rw [hE]; exact hx)]
  intro x hx
  have hxU : x ∈ U := (Finset.mem_filter.1 hx).1
  rw [he x hxU]
  rcases h5 with ⟨hna, -⟩ | ⟨hna, -⟩ | ⟨-, ⟨x0, hx0, w, hwax, hx0w⟩, hfixax⟩ |
      ⟨-, hno, v, hvax, hBs, hBo, hmin⟩
  · exact absurd hax hna
  · exact absurd hax hna
  · have hs := axf_dot_ne hwax.1
    have hx0f : reflect (center U) w x0 = x0 := axf_fix hs hx0w
    by_cases hxf : reflect (center U) w x = x
    · exact hfixax x hxU ⟨w, hwax, axf_line hxf⟩
    · have hxx0 : x ≠ x0 := by
        rintro rfl
        exact hxf hx0f
      have hρx := axf_class hU hr hy huniq hwax hx
      have hcx := axf_class_conc hU hy hx hρx
      have h1 := (acc_concordant_iff hC x0 hxU (Finset.mem_filter.1 hρx).1).1 hcx
      rw [axf_res_reflect hU hr hwax hx0 hxU hx0f hxx0] at h1
      have h2 : accRes U x0 x0 = accRes U x0 x := by
        rw [axf_res_self hU hx0]
        linarith
      exact axf_iso_fix hU hr (by omega) hiso hx0 hxU (hfixax x0 hx0 ⟨w, hwax, hx0w⟩)
        ((acc_concordant_iff hC x0 hx0 hxU).2 h2)
  · have hρx := axf_class hU hr hy huniq hvax hx
    exact axf_unoccupied hU hr h3 hiso hno hvax hBs hBo hmin hxU
      (axf_class_conc hU hy hx hρx)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
