module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfstepSymmetry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridEndCommon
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
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacNearerEndCommon

@[expose] public section

/-!
# Target maps at an unoccupied axis

Flocchini2017Uniform (arXiv), §4.1, printed pp. 25–27. Subtask of #1039 (parent #1032).
A Valid set on its SEC whose axes contain none of its points has a target map (fourth
guard of `IsTargetMap`), and every fixed-point-free target map is aligned with the clockwise
rank order at a common angular cut.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, pp. 25–26, unoccupied axis | `lac_unoccupied_exists` | PROVED |
| Prop. 4.1.16, p. 27, cut at an unoccupied axis | `lac_cut` | PROVED (common-cut step) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane


/-- The depth of an angle `q`, folded into `[0, Real.pi / 2]` by quarter: `q` if `q ≤ Real.pi / 2`, `Real.pi - q` if `q ≤ Real.pi`, `q - Real.pi` if `q ≤ 3 * Real.pi / 2`, and `2 * Real.pi - q` otherwise. -/
noncomputable abbrev lacDepth_AsyncManyLinkAxisCut (q : ℝ) : ℝ :=
  ulhsDepth q

/-- The representative of a depth `d` in the quarter containing `q`: `d` if `q ≤ Real.pi / 2`, `Real.pi - d` if `q ≤ Real.pi`, `Real.pi + d` if `q ≤ 3 * Real.pi / 2`, and `2 * Real.pi - d` otherwise. -/
noncomputable abbrev lacEnd_AsyncManyLinkAxisCut (q d : ℝ) : ℝ :=
  ulhsEnd q d

/-- Every angle `q` lies in one of the four quarters, and in that quarter `lacDepth q` and `lacEnd q d` take the corresponding forms: either `q = lacDepth q` and `lacEnd q d = d`, or `q = Real.pi - lacDepth q` and `lacEnd q d = Real.pi - d`, or `q = Real.pi + lacDepth q` and `lacEnd q d = Real.pi + d`, or `q = 2 * Real.pi - lacDepth q` and `lacEnd q d = 2 * Real.pi - d`. -/
private theorem lac_quarters (q d : ℝ) :
    (q = lacDepth_AsyncManyLinkAxisCut q ∧ lacEnd_AsyncManyLinkAxisCut q d = d) ∨
    (q = Real.pi - lacDepth_AsyncManyLinkAxisCut q ∧ lacEnd_AsyncManyLinkAxisCut q d = Real.pi - d) ∨
    (q = Real.pi + lacDepth_AsyncManyLinkAxisCut q ∧ lacEnd_AsyncManyLinkAxisCut q d = Real.pi + d) ∨
    (q = 2 * Real.pi - lacDepth_AsyncManyLinkAxisCut q ∧ lacEnd_AsyncManyLinkAxisCut q d = 2 * Real.pi - d) := ulhs_quarters q d

/-- The depth of an angle in `[0, 2 * Real.pi]` lies in `[0, Real.pi / 2]`: if `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`, then `0 ≤ lacDepth q` and `lacDepth q ≤ Real.pi / 2`. -/
private theorem lac_depth_bounds {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    0 ≤ lacDepth_AsyncManyLinkAxisCut q ∧ lacDepth_AsyncManyLinkAxisCut q ≤ Real.pi / 2 := ulhs_depth_bounds h0 h2

/-- The depth of an interior angle is positive: if `h0 : 0 < q`, `h2 : q < 2 * Real.pi` and `hπ : q ≠ Real.pi`, then `0 < lacDepth q`. -/
private theorem lac_depth_pos {q : ℝ} (h0 : 0 < q) (h2 : q < 2 * Real.pi)
    (hπ : q ≠ Real.pi) : 0 < lacDepth_AsyncManyLinkAxisCut q := by
  have hp := Real.pi_pos
  have hn := lt_or_gt_of_ne hπ
  unfold lacDepth_AsyncManyLinkAxisCut ulhsDepth
  split_ifs <;> rcases hn with hn | hn <;> linarith

/-- The absolute sine of an angle in `[0, 2 * Real.pi]` is the sine of its depth: if `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`, then `|Real.sin q| = Real.sin (lacDepth q)`. -/
private theorem lac_abs_sin_depth {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    |Real.sin q| = Real.sin (lacDepth_AsyncManyLinkAxisCut q) := ulhs_abs_sin_depth h0 h2

/-- The value `lineDist c (lacPolar 0 s a) x` (the distance from `x` to the line through `c` in direction `lacPolar 0 s a`, scaled by the length `s` of that direction) is `(s * r) * Real.sin (lacDepth (cw c (lacPolar c r a) x))`, provided `hr : 0 < r`, `hs : 0 < s` and `hx : ‖x - c‖ = r`. -/
private theorem lac_line_depth {c x : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x =
      (s * r) * Real.sin (lacDepth_AsyncManyLinkAxisCut (cw c (lacPolar c r a) x)) := ulhs_line_depth hr hs hx a

/-- Comparing line distances is comparing depths: under `hr : 0 < r`, `hs : 0 < s`, `hx : ‖x - c‖ = r` and `hy : ‖y - c‖ = r`, `lineDist c (lacPolar 0 s a) x ≤ lineDist c (lacPolar 0 s a) y` if and only if `lacDepth (cw c (lacPolar c r a) x) ≤ lacDepth (cw c (lacPolar c r a) y)`. -/
private theorem lac_line_le {c x y : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (hy : ‖y - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x ≤ lineDist c (lacPolar 0 s a) y ↔
      lacDepth_AsyncManyLinkAxisCut (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkAxisCut (cw c (lacPolar c r a) y) := by
  -- shared proof: `ucf_lac_line_le` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_line_le hr hs hx hy a

/-- The quarter representative of `d` in the quarter of `q` is strictly nearer to `q` than any other quarter representative: if `hq0 : 0 < lacDepth q`, `hq1 : lacDepth q < Real.pi / 2`, `hd0 : 0 < d`, `hd1 : d < Real.pi / 2`, `hu` says `u` is one of `d`, `Real.pi - d`, `Real.pi + d`, `2 * Real.pi - d`, and `hne : u ≠ lacEnd q d`, then `Real.cos (q - u) < Real.cos (q - lacEnd q d)`. -/
private theorem lac_nearer_end {q d u : ℝ} (hq0 : 0 < lacDepth_AsyncManyLinkAxisCut q)
    (hq1 : lacDepth_AsyncManyLinkAxisCut q < Real.pi / 2) (hd0 : 0 < d) (hd1 : d < Real.pi / 2)
    (hu : u = d ∨ u = Real.pi - d ∨ u = Real.pi + d ∨ u = 2 * Real.pi - d)
    (hne : u ≠ lacEnd_AsyncManyLinkAxisCut q d) :
    Real.cos (q - u) < Real.cos (q - lacEnd_AsyncManyLinkAxisCut q d) := by
  -- shared proof: `ucf_lac_nearer_end` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_nearer_end hq0 hq1 hd0 hd1 hu hne

/-- Angles of a finite set `A` under an angle function `q` with a mirroring map `f`: `inj` says `q` is injective on `A`; `bounds` says every `q x` for `x ∈ A` lies strictly between `0` and `2 * Real.pi` and is not `Real.pi`; and `mirror` says `f` maps `A` to itself and reflects angles, `q (f x) = 2 * Real.pi - q x`. -/
structure LacAngles_AsyncManyLinkAxisCut (A : Finset P) (q : P → ℝ) (f : P → P) : Prop where
  inj : Set.InjOn q (A : Set P)
  bounds : ∀ x ∈ A, 0 < q x ∧ q x < 2 * Real.pi ∧ q x ≠ Real.pi
  mirror : ∀ x ∈ A, f x ∈ A ∧ q (f x) = 2 * Real.pi - q x

/-- Clockwise angles from an axis point give `LacAngles` for a set preserved by the axis reflection: if `hr : 0 < r`, `hs : 0 < s`, `hnorm` says every point of `A` is at distance `r` from `c`, `himage` says reflection in the axis through `c` in direction `lacPolar 0 s a` preserves `A`, and `hoff` says no point of `A` lies on that axis line, then `LacAngles A (cw c (lacPolar c r a)) (reflect c (lacPolar 0 s a))`. -/
private theorem lac_circle_angles {A : Finset P} {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) (hnorm : ∀ x ∈ A, ‖x - c‖ = r)
    (himage : A.image (reflect c (lacPolar 0 s a)) = A)
    (hoff : ∀ x ∈ A, ¬ OnLine c (lacPolar 0 s a) x) :
    LacAngles_AsyncManyLinkAxisCut A (cw c (lacPolar c r a)) (reflect c (lacPolar 0 s a)) := by
  -- shared proof: `ucf_lac_circle_angles` (Shared/LacCircleAngles, cleanup #4975)
  obtain ⟨hinj, hb, hmir⟩ := ucf_lac_circle_angles hr hs a hnorm himage hoff
  exact ⟨hinj, hb, hmir⟩

/-- A set with `LacAngles` has an even cardinality split evenly by `Real.pi`: if `h : LacAngles A q f`, then exactly `A.card / 2` points of `A` satisfy `q x < Real.pi`, and `A.card = 2 * (A.card / 2)`. -/
private theorem lac_half_card {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkAxisCut A q f) :
    (A.filter fun x => q x < Real.pi).card = A.card / 2 ∧
      A.card = 2 * (A.card / 2) := by
  -- shared proof: `ucf_lac_half_card` (Shared/LacHalfCard, cleanup #5045)
  exact ucf_lac_half_card h.inj h.bounds h.mirror

/-- The clockwise rank of `x` in `A` under the angle function `q`: the number of points `y` in `A` with `q y < q x`. -/
noncomputable def lacRank_AsyncManyLinkAxisCut (A : Finset P) (q : P → ℝ) (x : P) : ℕ :=
  (A.filter fun y => q y < q x).card

/-- The rank of the quarter containing an angle `q`, for a set of cardinality `n`: `0` if `q ≤ Real.pi / 2`, `n / 2 - 1` if `q ≤ Real.pi`, `n / 2` if `q ≤ 3 * Real.pi / 2`, and `n - 1` otherwise. -/
noncomputable def lacEndRank_AsyncManyLinkAxisCut (n : ℕ) (q : ℝ) : ℕ :=
  if q ≤ Real.pi / 2 then 0
  else if q ≤ Real.pi then n / 2 - 1
  else if q ≤ 3 * Real.pi / 2 then n / 2
  else n - 1

/-- A depth-minimal point has the rank of its quarter: if `h : LacAngles A q f`, `hx : x ∈ A`, and `hm` says `lacDepth (q x) ≤ lacDepth (q y)` for every `y ∈ A`, then `lacRank A q x = lacEndRank A.card (q x)`. -/
private theorem lac_min_rank {A : Finset P} {q : P → ℝ} {f : P → P} (h : LacAngles_AsyncManyLinkAxisCut A q f)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkAxisCut (q x) ≤ lacDepth_AsyncManyLinkAxisCut (q y)) :
    lacRank_AsyncManyLinkAxisCut A q x = lacEndRank_AsyncManyLinkAxisCut A.card (q x) := by
  -- shared proof: `ucf_lac_min_rank` (Shared/LacMinRank, cleanup #5075)
  exact ucf_lac_min_rank lacDepth_AsyncManyLinkAxisCut lacRank_AsyncManyLinkAxisCut lacEndRank_AsyncManyLinkAxisCut (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) h.inj h.bounds h.mirror hx hm

/-- A point of depth at most every depth in a set with at least three points has (membership `x ∈ A` is not required) depth strictly below `Real.pi / 2`: if `h : LacAngles A q f`, `hn : 2 < A.card`, and `hm` says `lacDepth (q x) ≤ lacDepth (q y)` for every `y ∈ A`, then `lacDepth (q x) < Real.pi / 2`. -/
private theorem lac_min_depth_lt {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkAxisCut A q f) (hn : 2 < A.card) {x : P}
    (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkAxisCut (q x) ≤ lacDepth_AsyncManyLinkAxisCut (q y)) :
    lacDepth_AsyncManyLinkAxisCut (q x) < Real.pi / 2 := by
  -- shared proof: `ucf_lac_min_depth_lt` (Shared/LacMinDepthLt, cleanup #5035)
  exact ucf_lac_min_depth_lt lacDepth_AsyncManyLinkAxisCut (fun _ => rfl) h.inj h.bounds hn hm

/-- The `k`-th step of the `n`-point grid: `2 * (k : ℝ) * Real.pi / n`. -/
noncomputable abbrev lacStep_AsyncManyLinkAxisCut (n k : ℕ) : ℝ :=
  ulhsStep n k

/-- The `k`-th grid angle for `n` points: `Real.pi / n + lacStep n k`, i.e. the odd multiples of `Real.pi / n`. -/
noncomputable abbrev lacGrid_AsyncManyLinkAxisCut (n k : ℕ) : ℝ :=
  ulhsGrid n k

private theorem lac_grid_mul (n k : ℕ) :
    lacGrid_AsyncManyLinkAxisCut n k = (2 * (k : ℝ) + 1) * (Real.pi / n) := ulhs_grid_mul n k

private theorem lac_grid_bounds {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    Real.pi / n ≤ lacGrid_AsyncManyLinkAxisCut n k ∧ lacGrid_AsyncManyLinkAxisCut n k ≤ 2 * Real.pi - Real.pi / n := ulhs_grid_bounds hn hk

private theorem lac_grid_depth {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (heven : n = 2 * (n / 2)) : Real.pi / n ≤ lacDepth_AsyncManyLinkAxisCut (lacGrid_AsyncManyLinkAxisCut n k) := ulhs_grid_depth hn hk heven


private theorem lac_grid_end {n : ℕ} (hn : 5 ≤ n) (heven : n = 2 * (n / 2)) (q : ℝ) :
    ∃ k < n, lacEnd_AsyncManyLinkAxisCut q (Real.pi / n) = lacGrid_AsyncManyLinkAxisCut n k :=
  -- shared proof: `ucf_lac_grid_end` (Shared/LacGridEndCommon, cleanup #6753)
  ucf_lac_grid_end hn heven q

private theorem lac_end_data (n : ℕ) (q : ℝ) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < Real.pi / 2) :
    lacDepth_AsyncManyLinkAxisCut (lacEnd_AsyncManyLinkAxisCut q d) = d ∧ lacEndRank_AsyncManyLinkAxisCut n (lacEnd_AsyncManyLinkAxisCut q d) = lacEndRank_AsyncManyLinkAxisCut n q := by
  exact ucf_lac_end_data lacDepth_AsyncManyLinkAxisCut lacEnd_AsyncManyLinkAxisCut lacEndRank_AsyncManyLinkAxisCut (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) n q hd0 hd1

noncomputable abbrev lacPoly_AsyncManyLinkAxisCut (c : P) (r φ : ℝ) (n : ℕ) : Finset P :=
  ulhsPoly c r φ n

private theorem lac_poly_angles {c b : P} {r : ℝ} (hr : 0 < r)
    (φ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (h : (∀ z ∈ lacPoly_AsyncManyLinkAxisCut c r φ n, cw c b (polyVertex c r φ n j) ≤ cw c b z) ∨
      ∀ k < n, cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkAxisCut n k < 2 * Real.pi) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkAxisCut c r φ n, cw c b z = u) ↔
      ∃ k < n, u = cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkAxisCut n k := ulhs_poly_angles hr φ hn j h
private theorem lac_poly_grid {c b : P} {r : ℝ} (hr : 0 < r) (φ : ℝ)
    {n : ℕ} (hn : 0 < n) {f : P → P}
    (h : LacAngles_AsyncManyLinkAxisCut (lacPoly_AsyncManyLinkAxisCut c r φ n) (cw c b) f) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkAxisCut c r φ n, cw c b z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkAxisCut n k := by
  have hne : (lacPoly_AsyncManyLinkAxisCut c r φ n).Nonempty :=
    (Finset.nonempty_range_iff.2 hn.ne').image _
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (cw c b) hne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
  let p := polyVertex c r φ n j
  have hg := lac_poly_angles (b := b) hr φ hn j (Or.inl hmin)
  have hlast : ∀ z ∈ lacPoly_AsyncManyLinkAxisCut c r φ n, cw c b z ≤ cw c b p + lacStep_AsyncManyLinkAxisCut n (n - 1) := by
    intro z hz
    obtain ⟨k, hk, he⟩ := (hg _).1 ⟨z, hz, rfl⟩
    rw [he]
    have hkR : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ n - 1 by omega)
    unfold lacStep_AsyncManyLinkAxisCut ulhsStep
    gcongr
  obtain ⟨z, hz, hzq⟩ := (hg (cw c b p + lacStep_AsyncManyLinkAxisCut n (n - 1))).2 ⟨n - 1, by omega, rfl⟩
  obtain ⟨hfz, hfzq⟩ := h.mirror z hz
  obtain ⟨hfp, hfpq⟩ := h.mirror p hp
  have h₁ := hmin (f z) hfz
  have h₂ := hlast (f p) hfp
  change cw c b p ≤ cw c b (f z) at h₁
  rw [hfzq, hzq] at h₁
  rw [hfpq] at h₂
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : lacStep_AsyncManyLinkAxisCut n (n - 1) = 2 * Real.pi - 2 * (Real.pi / n) := by
    unfold lacStep_AsyncManyLinkAxisCut ulhsStep
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    field_simp [hnR.ne']
  have hpq : cw c b p = Real.pi / n := by linarith only [h₁, h₂, he]
  intro u
  simpa only [show polyVertex c r φ n j = p from rfl, hpq, lacGrid_AsyncManyLinkAxisCut, lacStep_AsyncManyLinkAxisCut, ulhsGrid, ulhsStep] using hg u


private theorem lac_halfstep_symmetry {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) {n : ℕ} (hn : 5 ≤ n)
    (heven : n = 2 * (n / 2)) :
    let B := lacPoly_AsyncManyLinkAxisCut c r (a - Real.pi / n) n
    let q := cw c (lacPolar c r a)
    let f := reflect c (lacPolar 0 s a)
    B.image f = B ∧ (∀ t ∈ B, ¬ OnLine c (lacPolar 0 s a) t) ∧
      ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkAxisCut n k :=
  -- shared proof: `ucf_lac_halfstep_symmetry` (Shared/LacHalfstepSymmetry, cleanup #6548)
  ucf_lac_halfstep_symmetry hr hs a hn heven

private theorem lac_best_end {A B : Finset P} {c : P} {r : ℝ} (hr : 0 < r)
    (a : ℝ) {f : P → P} (hn : 5 ≤ A.card) (hcard : B.card = A.card)
    (hA : LacAngles_AsyncManyLinkAxisCut A (cw c (lacPolar c r a)) f)
    (hB : LacAngles_AsyncManyLinkAxisCut B (cw c (lacPolar c r a)) f)
    (hnA : ∀ x ∈ A, ‖x - c‖ = r) (hnB : ∀ x ∈ B, ‖x - c‖ = r)
    (hg : ∀ u : ℝ, (∃ z ∈ B, cw c (lacPolar c r a) z = u) ↔
      ∃ k < A.card, u = lacGrid_AsyncManyLinkAxisCut A.card k)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A,
      lacDepth_AsyncManyLinkAxisCut (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkAxisCut (cw c (lacPolar c r a) y)) :
    let q := cw c (lacPolar c r a)
    ∃ y ∈ B, lacRank_AsyncManyLinkAxisCut A q x = lacRank_AsyncManyLinkAxisCut B q y ∧
      (∀ t ∈ B, lacDepth_AsyncManyLinkAxisCut (q y) ≤ lacDepth_AsyncManyLinkAxisCut (q t)) ∧
      ∀ t ∈ B, (∀ z ∈ B, lacDepth_AsyncManyLinkAxisCut (q t) ≤ lacDepth_AsyncManyLinkAxisCut (q z)) →
        t = y ∨ dist x y < dist x t := by
  dsimp only
  let q := cw c (lacPolar c r a)
  let n := A.card
  let d := Real.pi / n
  have hn0 : 0 < n := by dsimp [n]; omega
  have heven : n = 2 * (n / 2) := (lac_half_card hA).2
  obtain ⟨hd0, hd1⟩ := ucf_lac_delta_bounds (show 3 ≤ A.card by omega)
  obtain ⟨y, hy, hyq⟩ := (hg (lacEnd_AsyncManyLinkAxisCut (q x) d)).2 (lac_grid_end hn heven (q x))
  have hyq' : q y = lacEnd_AsyncManyLinkAxisCut (q x) d := hyq
  obtain ⟨hyD, hyR⟩ := lac_end_data n (q x) hd0 hd1
  have hD : lacDepth_AsyncManyLinkAxisCut (q y) = d := by rw [hyq', hyD]
  have hym : ∀ t ∈ B, lacDepth_AsyncManyLinkAxisCut (q y) ≤ lacDepth_AsyncManyLinkAxisCut (q t) := by
    intro t ht
    obtain ⟨k, hk, htq⟩ := (hg _).1 ⟨t, ht, rfl⟩
    change q t = lacGrid_AsyncManyLinkAxisCut n k at htq
    rw [hD, htq]
    exact lac_grid_depth hn0 hk heven
  have hR : lacRank_AsyncManyLinkAxisCut A q x = lacRank_AsyncManyLinkAxisCut B q y := by
    calc
      lacRank_AsyncManyLinkAxisCut A q x = lacEndRank_AsyncManyLinkAxisCut A.card (q x) := lac_min_rank hA hx hm
      _ = lacEndRank_AsyncManyLinkAxisCut B.card (q y) :=
        hyR.symm.trans (congrArg₂ lacEndRank_AsyncManyLinkAxisCut hcard.symm hyq'.symm)
      _ = lacRank_AsyncManyLinkAxisCut B q y := (lac_min_rank hB hy hym).symm
  refine ⟨y, hy, hR, hym, ?_⟩
  intro t ht htm
  by_cases hty : t = y
  · exact Or.inl hty
  · right
    have htD : lacDepth_AsyncManyLinkAxisCut (q t) = d := le_antisymm ((htm y hy).trans hD.le)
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
    q x < q y ↔ lacRank_AsyncManyLinkAxisCut A q x < lacRank_AsyncManyLinkAxisCut A q y := by
  -- shared proof: `ucf_lac_rank_lt` (Shared/LacRankLt, cleanup #5135)
  unfold lacRank_AsyncManyLinkAxisCut
  exact ucf_lac_rank_lt hx

private theorem lac_rank_inj {A : Finset P} {q : P → ℝ} (hq : Set.InjOn q (A : Set P))
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (he : lacRank_AsyncManyLinkAxisCut A q x = lacRank_AsyncManyLinkAxisCut A q y) :
    x = y := by
  -- shared proof: `ucf_lac_rank_inj` (Shared/LacRankInj, cleanup #5024)
  exact ucf_lac_rank_inj hq hx hy he

private theorem lac_rank_first {A : Finset P} {c b p : P} (hc : center A = c)
    (hp : ∀ z ∈ A, cw c b p ≤ cw c b z) {x : P} (hx : x ∈ A) :
    lacRank_AsyncManyLinkAxisCut A (cw c b) x = (A.filter fun z => cw (center A) p z < cw (center A) p x).card := by
  unfold lacRank_AsyncManyLinkAxisCut
  exact ucf_lac_rank_first hc hp hx

private theorem lac_sorted_iso {A B : Finset P} {c b : P} (hcA : center A = c)
    (hcB : center B = c) (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B)
    (hcard : B.card = A.card) (hne : A.Nonempty) :
    ∃ g, IsOrderIso A B g ∧ ∀ x ∈ A, lacRank_AsyncManyLinkAxisCut B (cw c b) (g x) = lacRank_AsyncManyLinkAxisCut A (cw c b) x := by
  obtain ⟨g, hg, hgr⟩ := ucf_lac_sorted_iso hcA hcB hCA hCB hcard hne
    (fun hx hy => acc_iso hCA hCB hcard hx hy) mlg_iso_congr
  refine ⟨g, hg, ?_⟩
  intro x hx
  unfold lacRank_AsyncManyLinkAxisCut
  exact hgr x hx

/-- An unoccupied axis admits a target map (the fourth guard of `IsTargetMap`). -/
theorem lac_unoccupied_exists {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (ha : HasAxis S) (hno : ¬ ∃ x ∈ S, OnSomeAxis S x) : ∃ τ, IsTargetMap S τ := by
  have hr := ft_radius_pos hv
  have hn : 5 ≤ S.card := hv.1
  have hC := fc_noCoRad_onSEC hsec
  have hP := acc_primeSet hr hsec
  obtain ⟨v, hvax⟩ := ha
  let c := center S
  let r := radius S
  let a := argAt 0 v
  let s := ‖v‖
  have hs : 0 < s := norm_pos_iff.2 hvax.1
  have hvp : lacPolar 0 s a = v := ucf_lac_polar_of_arg hs (by rw [sub_zero])
  let q := cw c (lacPolar c r a)
  let f := reflect c (lacPolar 0 s a)
  have hnS : ∀ x ∈ S, ‖x - c‖ = r := fun x hx => by
    rw [← dist_eq_norm]
    exact hsec x hx
  have hSsym : S.image f = S := by
    change S.image (reflect c (lacPolar 0 s a)) = S
    rw [hvp]
    exact hvax.2
  have hoff : ∀ x ∈ S, ¬ OnLine c (lacPolar 0 s a) x := by
    intro x hx h
    rw [hvp] at h
    exact hno ⟨x, hx, v, hvax, h⟩
  have hS := lac_circle_angles hr hs a hnS hSsym hoff
  let φ := a - Real.pi / S.card
  let B := lacPoly_AsyncManyLinkAxisCut c r φ S.card
  obtain ⟨hBs, hBo, hg⟩ := lac_halfstep_symmetry (c := c) hr hs a hn (lac_half_card hS).2
  have hnB : ∀ x ∈ B, ‖x - c‖ = r := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact acc_poly_norm c hr.le φ S.card j
  have hB := lac_circle_angles hr hs a hnB hBs hBo
  have hcB : center B = c := (acc_poly_center c hr φ (by omega : 2 ≤ S.card)).1
  have hCB : ¬ IsCoRadial B := acc_poly_noCoRad c hr φ (by omega)
  have hcard : B.card = S.card := acc_poly_card c hr φ (by omega)
  obtain ⟨g, hiso, hgR⟩ := lac_sorted_iso (b := lacPolar c r a) rfl hcB hC hCB hcard
    (Finset.card_pos.1 (by omega))
  refine ⟨g, id, φ, g, ?_⟩
  dsimp only
  rw [hP]
  refine ⟨⟨Set.bijOn_id _, fun x _ => rfl⟩, fun x _ => rfl, hiso, fun x _ => rfl,
    Or.inr (Or.inr (Or.inr ⟨⟨v, hvax⟩, hno, v, hvax, ?_, ?_, ?_⟩))⟩
  · change B.image (reflect c v) = B
    simpa only [hvp] using hBs
  · intro t ht
    exact hvp ▸ hBo t ht
  · intro x hx hm
    have hmD : ∀ z ∈ S, lacDepth_AsyncManyLinkAxisCut (q x) ≤ lacDepth_AsyncManyLinkAxisCut (q z) := by
      intro z hz
      apply (lac_line_le hr hs (hnS x hx) (hnS z hz) a).1
      rw [hvp]
      exact hm z hz
    obtain ⟨y, hy, hyR, hym, hnear⟩ :=
      lac_best_end hr a hn hcard hS hB hnS hnB hg hx hmD
    have hey : g x = y := lac_rank_inj hB.inj (hiso.1.mapsTo hx) hy ((hgR x hx).trans hyR)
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

/-- With no fixed target, an unoccupied axis gives a common angular origin for the
clockwise enumeration of the robots and their respective targets. -/
theorem lac_cut {S : Finset P} (hv : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) {τ : P → P} (hτ : IsTargetMap S τ)
    (hfix : ∀ x ∈ S, τ x ≠ x) :
    ∃ a : P, ∀ x ∈ S, ∀ y ∈ S,
      cw (center S) a x < cw (center S) a y ↔
        cw (center S) a (τ x) < cw (center S) a (τ y) := by
  have hr := ft_radius_pos hv
  have hn : 5 ≤ S.card := hv.1
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hC := fc_noCoRad_onSEC hsec
  have hE : extPts S = S := Finset.filter_true_of_mem hsec
  obtain ⟨σ, φ, g, hbody⟩ := hτ
  dsimp only at hbody
  rw [acc_primeSet hr hsec, hE] at hbody
  obtain ⟨-, hσ, hg, hτg, hguard⟩ := hbody
  have he : ∀ x ∈ S, τ x = g x := fun x hx => by rw [hτg x hx, hσ x hx]
  obtain ⟨hno, v, hvax, hBs, hBo, hmin⟩ :
      (¬ ∃ x ∈ S, OnSomeAxis S x) ∧ ∃ v, IsAxis S v ∧
        (lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card).image (reflect (center S) v) =
          lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card ∧
        (∀ t ∈ lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card, ¬ OnLine (center S) v t) ∧
        ∀ x ∈ S, (∀ y ∈ S, lineDist (center S) v x ≤ lineDist (center S) v y) →
          g x ∈ (lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card).filter (fun t =>
            ∀ u ∈ lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card,
              lineDist (center S) v t ≤ lineDist (center S) v u) ∧
          ∀ t ∈ (lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card).filter (fun t =>
            ∀ u ∈ lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card,
              lineDist (center S) v t ≤ lineDist (center S) v u),
            dist x (g x) ≤ dist x t := by
    rcases hguard with ⟨-, -, C, hCh, hfixC⟩ | ⟨-, hR, -⟩ |
      ⟨-, ⟨x, hx, hax⟩, hfixA⟩ | ⟨-, h⟩
    · obtain ⟨x, hxC, -⟩ := hCh.2
      obtain ⟨⟨w, hw, hCw⟩, -⟩ := acc_class_of_heavy (acc_pool1_sub S hCh.1)
      have hx : x ∈ S := by
        have hxClass : x ∈ concordanceClass S w := hCw ▸ hxC
        exact (Finset.mem_filter.1 hxClass).1
      exact (hfix x hx ((he x hx).trans (hfixC x hxC))).elim
    · exact (acc_not_ready hsec hR).elim
    · exact (hfix x hx ((he x hx).trans (hfixA x hx hax))).elim
    · exact h
  let c := center S
  let r := radius S
  let a := argAt 0 v
  let s := ‖v‖
  let B := lacPoly_AsyncManyLinkAxisCut c r φ S.card
  let b := lacPolar c r a
  let q := cw c b
  let f := reflect c (lacPolar 0 s a)
  have hs : 0 < s := norm_pos_iff.2 hvax.1
  have hvp : lacPolar 0 s a = v := ucf_lac_polar_of_arg hs (by rw [sub_zero])
  have hnS : ∀ x ∈ S, ‖x - c‖ = r := fun x hx => by
    rw [← dist_eq_norm]
    exact hsec x hx
  have hnB : ∀ x ∈ B, ‖x - c‖ = r := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact acc_poly_norm c hr.le φ S.card j
  have hS : LacAngles_AsyncManyLinkAxisCut S q f := lac_circle_angles hr hs a hnS (by simpa only [hvp] using hvax.2)
    (fun x hx hline => hno ⟨x, hx, v, hvax, by simpa only [hvp] using hline⟩)
  have hB : LacAngles_AsyncManyLinkAxisCut B q f := lac_circle_angles hr hs a hnB
    (by simpa only [hvp] using hBs) (by simpa only [hvp] using hBo)
  have hgrid := lac_poly_grid hr φ (by omega : 0 < S.card) hB
  have hcB : center B = c := (acc_poly_center c hr φ (by omega : 2 ≤ S.card)).1
  have hCB : ¬ IsCoRadial B := acc_poly_noCoRad c hr φ (by omega)
  have hcard : B.card = S.card := acc_poly_card c hr φ (by omega)
  obtain ⟨g', hg', hg'R⟩ := lac_sorted_iso (b := b) rfl hcB hC hCB hcard hne
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image S (lineDist c v) hne
  have hm : ∀ z ∈ S, lacDepth_AsyncManyLinkAxisCut (q x) ≤ lacDepth_AsyncManyLinkAxisCut (q z) := by
    intro z hz
    apply (lac_line_le hr hs (hnS x hx) (hnS z hz) a).1
    rw [hvp]
    exact hxmin z hz
  obtain ⟨y, hy, hyR, hym, hnear⟩ := lac_best_end hr a hn hcard hS hB hnS hnB hgrid hx hm
  obtain ⟨hgt, hgd⟩ := hmin x hx hxmin
  obtain ⟨hgB, hgm⟩ := Finset.mem_filter.1 hgt
  have hgD : ∀ t ∈ B, lacDepth_AsyncManyLinkAxisCut (q (g x)) ≤ lacDepth_AsyncManyLinkAxisCut (q t) := by
    intro t ht
    apply (lac_line_le hr hs (hnB (g x) hgB) (hnB t ht) a).1
    rw [hvp]
    exact hgm t ht
  have hymin : y ∈ B.filter (fun t => ∀ u ∈ B, lineDist c v t ≤ lineDist c v u) := by
    refine Finset.mem_filter.2 ⟨hy, fun t ht => ?_⟩
    have h := (lac_line_le hr hs (hnB y hy) (hnB t ht) a).2 (hym t ht)
    simpa only [hvp] using h
  have hgy : g x = y := (hnear (g x) hgB hgD).resolve_right (not_lt_of_ge (hgd y hymin))
  have hg'y : g' x = y :=
    lac_rank_inj hB.inj (hg'.1.mapsTo hx) hy ((hg'R x hx).trans hyR)
  have heq := ucf_iso_unique hC hg hg' hx (hgy.trans hg'y.symm)
  refine ⟨b, fun z hz w hw => ?_⟩
  rw [he z hz, he w hw, heq z hz, heq w hw]
  change q z < q w ↔ q (g' z) < q (g' w)
  rw [lac_rank_lt hz, lac_rank_lt (hg'.1.mapsTo hz), hg'R z hz, hg'R w hw]

/-- `lac_cut` for a set with an axis but no robot on any axis, with the location of the cut:
the angular origin lies on an axis of symmetry of `S`, away from the centre (hub #1106,
Lemma 5.3.12). -/
theorem lac_cut_axis {S : Finset P} (hv : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) {τ : P → P} (hτ : IsTargetMap S τ)
    (ha : HasAxis S) (hnone : ¬ ∃ x ∈ S, OnSomeAxis S x) :
    ∃ v a : P, IsAxis S v ∧ OnLine (center S) v a ∧ a ≠ center S ∧ ∀ x ∈ S, ∀ y ∈ S,
      cw (center S) a x < cw (center S) a y ↔
        cw (center S) a (τ x) < cw (center S) a (τ y) := by
  have hr := ft_radius_pos hv
  have hn : 5 ≤ S.card := hv.1
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hC := fc_noCoRad_onSEC hsec
  have hE : extPts S = S := Finset.filter_true_of_mem hsec
  obtain ⟨σ, φ, g, hbody⟩ := hτ
  dsimp only at hbody
  rw [acc_primeSet hr hsec, hE] at hbody
  obtain ⟨-, hσ, hg, hτg, hguard⟩ := hbody
  have he : ∀ x ∈ S, τ x = g x := fun x hx => by rw [hτg x hx, hσ x hx]
  obtain ⟨hno, v, hvax, hBs, hBo, hmin⟩ :
      (¬ ∃ x ∈ S, OnSomeAxis S x) ∧ ∃ v, IsAxis S v ∧
        (lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card).image (reflect (center S) v) =
          lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card ∧
        (∀ t ∈ lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card, ¬ OnLine (center S) v t) ∧
        ∀ x ∈ S, (∀ y ∈ S, lineDist (center S) v x ≤ lineDist (center S) v y) →
          g x ∈ (lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card).filter (fun t =>
            ∀ u ∈ lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card,
              lineDist (center S) v t ≤ lineDist (center S) v u) ∧
          ∀ t ∈ (lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card).filter (fun t =>
            ∀ u ∈ lacPoly_AsyncManyLinkAxisCut (center S) (radius S) φ S.card,
              lineDist (center S) v t ≤ lineDist (center S) v u),
            dist x (g x) ≤ dist x t := by
    rcases hguard with ⟨hnA, -⟩ | ⟨-, hR, -⟩ | ⟨-, hocc, -⟩ | ⟨-, h⟩
    · exact (hnA ha).elim
    · exact (acc_not_ready hsec hR).elim
    · exact (hnone hocc).elim
    · exact h
  let c := center S
  let r := radius S
  let a := argAt 0 v
  let s := ‖v‖
  let B := lacPoly_AsyncManyLinkAxisCut c r φ S.card
  let b := lacPolar c r a
  let q := cw c b
  let f := reflect c (lacPolar 0 s a)
  have hs : 0 < s := norm_pos_iff.2 hvax.1
  have hvp : lacPolar 0 s a = v := ucf_lac_polar_of_arg hs (by rw [sub_zero])
  have hnS : ∀ x ∈ S, ‖x - c‖ = r := fun x hx => by
    rw [← dist_eq_norm]
    exact hsec x hx
  have hnB : ∀ x ∈ B, ‖x - c‖ = r := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact acc_poly_norm c hr.le φ S.card j
  have hS : LacAngles_AsyncManyLinkAxisCut S q f := lac_circle_angles hr hs a hnS (by simpa only [hvp] using hvax.2)
    (fun x hx hline => hno ⟨x, hx, v, hvax, by simpa only [hvp] using hline⟩)
  have hB : LacAngles_AsyncManyLinkAxisCut B q f := lac_circle_angles hr hs a hnB
    (by simpa only [hvp] using hBs) (by simpa only [hvp] using hBo)
  have hgrid := lac_poly_grid hr φ (by omega : 0 < S.card) hB
  have hcB : center B = c := (acc_poly_center c hr φ (by omega : 2 ≤ S.card)).1
  have hCB : ¬ IsCoRadial B := acc_poly_noCoRad c hr φ (by omega)
  have hcard : B.card = S.card := acc_poly_card c hr φ (by omega)
  obtain ⟨g', hg', hg'R⟩ := lac_sorted_iso (b := b) rfl hcB hC hCB hcard hne
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image S (lineDist c v) hne
  have hm : ∀ z ∈ S, lacDepth_AsyncManyLinkAxisCut (q x) ≤ lacDepth_AsyncManyLinkAxisCut (q z) := by
    intro z hz
    apply (lac_line_le hr hs (hnS x hx) (hnS z hz) a).1
    rw [hvp]
    exact hxmin z hz
  obtain ⟨y, hy, hyR, hym, hnear⟩ := lac_best_end hr a hn hcard hS hB hnS hnB hgrid hx hm
  obtain ⟨hgt, hgd⟩ := hmin x hx hxmin
  obtain ⟨hgB, hgm⟩ := Finset.mem_filter.1 hgt
  have hgD : ∀ t ∈ B, lacDepth_AsyncManyLinkAxisCut (q (g x)) ≤ lacDepth_AsyncManyLinkAxisCut (q t) := by
    intro t ht
    apply (lac_line_le hr hs (hnB (g x) hgB) (hnB t ht) a).1
    rw [hvp]
    exact hgm t ht
  have hymin : y ∈ B.filter (fun t => ∀ u ∈ B, lineDist c v t ≤ lineDist c v u) := by
    refine Finset.mem_filter.2 ⟨hy, fun t ht => ?_⟩
    have h := (lac_line_le hr hs (hnB y hy) (hnB t ht) a).2 (hym t ht)
    simpa only [hvp] using h
  have hgy : g x = y := (hnear (g x) hgB hgD).resolve_right (not_lt_of_ge (hgd y hymin))
  have hg'y : g' x = y :=
    lac_rank_inj hB.inj (hg'.1.mapsTo hx) hy ((hg'R x hx).trans hyR)
  have heq := ucf_iso_unique hC hg hg' hx (hgy.trans hg'y.symm)
  refine ⟨v, b, hvax, ?_, ?_, fun z hz w hw => ?_⟩
  · rw [← hvp]
    simp only [OnLine, cross, b, lacPolar, PiLp.sub_apply, PiLp.add_apply, zero_add]
    simp
    ring
  · intro hbc
    have h1 : ‖b - c‖ = r := lac_polar_norm c hr.le a
    rw [hbc, sub_self, norm_zero] at h1
    exact (ne_of_gt hr) h1.symm
  rw [he z hz, he w hw, heq z hz, heq w hw]
  change q z < q w ↔ q (g' z) < q (g' w)
  rw [lac_rank_lt hz, lac_rank_lt (hg'.1.mapsTo hz), hg'R z hz, hg'R w hw]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
