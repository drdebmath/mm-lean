module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfstepSymmetry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridEndCommon
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleFacts
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacSortedIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfCard
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacEndData
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacQuarters
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoIsoUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarBasics
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacCircleAngles
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolyAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymmetryShift
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridMul
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankFirst
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinDepthLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinRank
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacNearerEndCommon

@[expose] public section

/-!
# Symmetric unlocked link: target case 3 for the prime set of the intermediate set

Source: Flocchini2017Uniform.arxiv.pdf, target cases 3-4 pp. 25-26, Lemma 5.3.11 pp. 66-67. Subtask of #1093.

Proof. Two points of `T = primeSet M` on axes of `T` are concordant (`lss_axis_concordant`;
`T` is Valid and on its SEC by `std_relocation_valid`), so an order isomorphism onto the regular
polygon that fixes one of them fixes all (`msc3_fix_of_conc`). It remains to find one fixed point.
If `A` is in target case 3 (#1101), a point `e` of `A` on an axis is its own target, hence
satisfied, hence not a walker, hence fixed by `g`, so `τ' e = e`, and `e` is on an axis of `T`.
If `A` is in target case 4 with axis `v` (`msc3_unocc`): `g` fixes a non-walker `e` and its
mirror image, so the arcs `[e, ρ e]` and `[ρ e, e]` hold as many points of `T` as of `A`
(`mlg_count_eq`); in `A` these counts are even (mirror pairs, nothing on the line of `v`), so
`T` has no point on the line of `v` either (`msc3_noline`). Then, as in #1103, `τ'` preserves
ranks from the ray of `v`; a point `x` of `T` on an axis (moved to angle `< π` by the reflection,
`msc3_axis_reflect`) is concordant with its mirror image, which puts it at angle
`(2 · rank + 1) π / n` (`msc3_q_rank`, `mlc4_count`), the angle of the vertex of the same rank.
The private helpers `lac_*`, `mlc4_*` repeat those of `AsyncManyLinkSymMiddleCase4` (#1103) for this
file's names `lacDepth`, `LacAngles`, `lacPoly`, … (`lacDepth`, `lacEnd`, `lacStep`, `lacGrid`,
`lacPoly` are aliases of the `ulhs*` definitions in `Shared/LacHalfstepSymmetry.lean`); the lemmas that mention none of these
definitions are shared in `Shared/LacPolarBasics.lean` and `Shared/FsuoIsoUnique.lean`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 66, target case 3 p. 26 | `many_link_symmetric_middle_case3` | PROVED |
| same without `hu` (lock-free, used by #1105; `hu` was only passed on) | `many_link_symmetric_middle_case3_lf` | PROVED (same proof) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane


/-! ## Restated from `AsyncManyLinkAxisCut` (private there) -/


/-- The depth of an angle `q`: its distance to the nearest of `0`, `Real.pi` and `2 * Real.pi`, given piecewise as `q` for `q ≤ Real.pi / 2`, `Real.pi - q` for `q ≤ Real.pi`, `q - Real.pi` for `q ≤ 3 * Real.pi / 2`, and `2 * Real.pi - q` otherwise. -/
noncomputable abbrev lacDepth_AsyncManyLinkSymMiddleCase3 (q : ℝ) : ℝ :=
  ulhsDepth q

/-- The end of an angle `q` at offset `d` from the nearest of `0`, `Real.pi` and `2 * Real.pi`, given piecewise as `d` for `q ≤ Real.pi / 2`, `Real.pi - d` for `q ≤ Real.pi`, `Real.pi + d` for `q ≤ 3 * Real.pi / 2`, and `2 * Real.pi - d` otherwise. -/
noncomputable abbrev lacEnd_AsyncManyLinkSymMiddleCase3 (q d : ℝ) : ℝ :=
  ulhsEnd q d

/-- Every angle `q` falls in one of the four quarters determined by `lacDepth q` and `lacEnd q d`: either `q = lacDepth q` and `lacEnd q d = d`, or `q = Real.pi - lacDepth q` and `lacEnd q d = Real.pi - d`, or `q = Real.pi + lacDepth q` and `lacEnd q d = Real.pi + d`, or `q = 2 * Real.pi - lacDepth q` and `lacEnd q d = 2 * Real.pi - d`. -/
private theorem lac_quarters (q d : ℝ) :
    (q = lacDepth_AsyncManyLinkSymMiddleCase3 q ∧ lacEnd_AsyncManyLinkSymMiddleCase3 q d = d) ∨
    (q = Real.pi - lacDepth_AsyncManyLinkSymMiddleCase3 q ∧ lacEnd_AsyncManyLinkSymMiddleCase3 q d = Real.pi - d) ∨
    (q = Real.pi + lacDepth_AsyncManyLinkSymMiddleCase3 q ∧ lacEnd_AsyncManyLinkSymMiddleCase3 q d = Real.pi + d) ∨
    (q = 2 * Real.pi - lacDepth_AsyncManyLinkSymMiddleCase3 q ∧ lacEnd_AsyncManyLinkSymMiddleCase3 q d = 2 * Real.pi - d) := ulhs_quarters q d

/-- For `q` in `[0, 2 * Real.pi]`, the depth `lacDepth q` lies in `[0, Real.pi / 2]`. -/
private theorem lac_depth_bounds {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    0 ≤ lacDepth_AsyncManyLinkSymMiddleCase3 q ∧ lacDepth_AsyncManyLinkSymMiddleCase3 q ≤ Real.pi / 2 := ulhs_depth_bounds h0 h2

/-- For `q` strictly between `0` and `2 * Real.pi` and different from `Real.pi`, the depth `lacDepth q` is strictly positive; the three excluded angles `0`, `Real.pi` and `2 * Real.pi` are exactly the points of depth `0`. -/
private theorem lac_depth_pos {q : ℝ} (h0 : 0 < q) (h2 : q < 2 * Real.pi)
    (hπ : q ≠ Real.pi) : 0 < lacDepth_AsyncManyLinkSymMiddleCase3 q := by
  have hp := Real.pi_pos
  have hn := lt_or_gt_of_ne hπ
  unfold lacDepth_AsyncManyLinkSymMiddleCase3 ulhsDepth
  split_ifs <;> rcases hn with hn | hn <;> linarith

/-- For `q` in `[0, 2 * Real.pi]`, `|Real.sin q| = Real.sin (lacDepth q)`: the sine of the depth (which lies in `[0, Real.pi / 2]`) recovers the absolute sine of `q`. -/
private theorem lac_abs_sin_depth {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    |Real.sin q| = Real.sin (lacDepth_AsyncManyLinkSymMiddleCase3 q) := ulhs_abs_sin_depth h0 h2

/-- With `r > 0`, `s > 0` and `‖x - c‖ = r`, the distance from `x` to the line through `c` in the direction `lacPolar 0 s a` equals `(s * r) * Real.sin (lacDepth (cw c (lacPolar c r a) x))`: the line distance depends on the clockwise angle of `x` from `lacPolar c r a` only through its depth. -/
private theorem lac_line_depth {c x : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x =
      (s * r) * Real.sin (lacDepth_AsyncManyLinkSymMiddleCase3 (cw c (lacPolar c r a) x)) := ulhs_line_depth hr hs hx a

/-- With `r > 0`, `s > 0` and both `‖x - c‖ = r` and `‖y - c‖ = r`, the distance from `x` to the line through `c` in the direction `lacPolar 0 s a` is at most the distance from `y` to that line if and only if `lacDepth (cw c (lacPolar c r a) x) ≤ lacDepth (cw c (lacPolar c r a) y)`. -/
private theorem lac_line_le {c x y : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (hy : ‖y - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x ≤ lineDist c (lacPolar 0 s a) y ↔
      lacDepth_AsyncManyLinkSymMiddleCase3 (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (cw c (lacPolar c r a) y) := by
  -- shared proof: `ucf_lac_line_le` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_line_le hr hs hx hy a

/-- The end `lacEnd q d` is strictly nearer to `q` than any other quarter-end position. Namely, if `0 < lacDepth q < Real.pi / 2` and `0 < d < Real.pi / 2`, and `u` is one of `d`, `Real.pi - d`, `Real.pi + d` or `2 * Real.pi - d` with `u ≠ lacEnd q d`, then `Real.cos (q - u) < Real.cos (q - lacEnd q d)`. -/
private theorem lac_nearer_end {q d u : ℝ} (hq0 : 0 < lacDepth_AsyncManyLinkSymMiddleCase3 q)
    (hq1 : lacDepth_AsyncManyLinkSymMiddleCase3 q < Real.pi / 2) (hd0 : 0 < d) (hd1 : d < Real.pi / 2)
    (hu : u = d ∨ u = Real.pi - d ∨ u = Real.pi + d ∨ u = 2 * Real.pi - d)
    (hne : u ≠ lacEnd_AsyncManyLinkSymMiddleCase3 q d) :
    Real.cos (q - u) < Real.cos (q - lacEnd_AsyncManyLinkSymMiddleCase3 q d) := by
  -- shared proof: `ucf_lac_nearer_end` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_nearer_end hq0 hq1 hd0 hd1 hu hne

/-- A finite set `A` of points with an angle function `q` and a mirror map `f` is a `LacAngles` when `q` is injective on `A`, every `q x` for `x ∈ A` lies strictly between `0` and `2 * Real.pi` and differs from `Real.pi`, and `f` preserves `A` while sending each `q x` to `2 * Real.pi - q x`. -/
structure LacAngles_AsyncManyLinkSymMiddleCase3 (A : Finset P) (q : P → ℝ) (f : P → P) : Prop where
  inj : Set.InjOn q (A : Set P)
  bounds : ∀ x ∈ A, 0 < q x ∧ q x < 2 * Real.pi ∧ q x ≠ Real.pi
  mirror : ∀ x ∈ A, f x ∈ A ∧ q (f x) = 2 * Real.pi - q x

/-- Points of `A` on the circle of radius `r > 0` about `c`, invariant as a set under reflection in the line through `c` in the direction `lacPolar 0 s a` (with `s > 0`), and with no point on that line, form a `LacAngles` for the clockwise angle `cw c (lacPolar c r a)` and that reflection. -/
private theorem lac_circle_angles {A : Finset P} {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) (hnorm : ∀ x ∈ A, ‖x - c‖ = r)
    (himage : A.image (reflect c (lacPolar 0 s a)) = A)
    (hoff : ∀ x ∈ A, ¬ OnLine c (lacPolar 0 s a) x) :
    LacAngles_AsyncManyLinkSymMiddleCase3 A (cw c (lacPolar c r a)) (reflect c (lacPolar 0 s a)) := by
  -- shared proof: `ucf_lac_circle_angles` (Shared/LacCircleAngles, cleanup #4975)
  obtain ⟨hinj, hb, hmir⟩ := ucf_lac_circle_angles hr hs a hnorm himage hoff
  exact ⟨hinj, hb, hmir⟩

/-- For a `LacAngles` set `A`, exactly half its points have angle `q x < Real.pi`: `(A.filter fun x => q x < Real.pi).card = A.card / 2`, and hence `A.card = 2 * (A.card / 2)`, so `A.card` is even. -/
private theorem lac_half_card {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkSymMiddleCase3 A q f) :
    (A.filter fun x => q x < Real.pi).card = A.card / 2 ∧
      A.card = 2 * (A.card / 2) := by
  -- shared proof: `ucf_lac_half_card` (Shared/LacHalfCard, cleanup #5045)
  exact ucf_lac_half_card h.inj h.bounds h.mirror

/-- The rank of `x` in `A` under the angle function `q`: the number of points `y` of `A` with `q y < q x`, counted as the cardinality of `A.filter fun y => q y < q x`. -/
noncomputable def lacRank_AsyncManyLinkSymMiddleCase3 (A : Finset P) (q : P → ℝ) (x : P) : ℕ :=
  (A.filter fun y => q y < q x).card

/-- The rank of the quarter-end at angle `q` for a set of `n` points, given piecewise by the quarter containing `q`: `0` for `q ≤ Real.pi / 2`, `n / 2 - 1` for `q ≤ Real.pi`, `n / 2` for `q ≤ 3 * Real.pi / 2`, and `n - 1` otherwise. -/
noncomputable def lacEndRank_AsyncManyLinkSymMiddleCase3 (n : ℕ) (q : ℝ) : ℕ :=
  if q ≤ Real.pi / 2 then 0
  else if q ≤ Real.pi then n / 2 - 1
  else if q ≤ 3 * Real.pi / 2 then n / 2
  else n - 1

/-- If `x ∈ A` has minimal depth among the points of the `LacAngles` set `A`, in the sense that `lacDepth (q x) ≤ lacDepth (q y)` for every `y ∈ A`, then its rank `lacRank A q x` is the quarter-end rank `lacEndRank A.card (q x)`. -/
private theorem lac_min_rank {A : Finset P} {q : P → ℝ} {f : P → P} (h : LacAngles_AsyncManyLinkSymMiddleCase3 A q f)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkSymMiddleCase3 (q x) ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (q y)) :
    lacRank_AsyncManyLinkSymMiddleCase3 A q x = lacEndRank_AsyncManyLinkSymMiddleCase3 A.card (q x) := by
  -- shared proof: `ucf_lac_min_rank` (Shared/LacMinRank, cleanup #5075)
  exact ucf_lac_min_rank lacDepth_AsyncManyLinkSymMiddleCase3 lacRank_AsyncManyLinkSymMiddleCase3 lacEndRank_AsyncManyLinkSymMiddleCase3 (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) h.inj h.bounds h.mirror hx hm

/-- For a `LacAngles` set `A` with `2 < A.card`, a point `x ∈ A` of minimal depth, in the sense that `lacDepth (q x) ≤ lacDepth (q y)` for every `y ∈ A`, has depth strictly below `Real.pi / 2`: `lacDepth (q x) < Real.pi / 2`. -/
private theorem lac_min_depth_lt {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkSymMiddleCase3 A q f) (hn : 2 < A.card) {x : P}
    (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkSymMiddleCase3 (q x) ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (q y)) :
    lacDepth_AsyncManyLinkSymMiddleCase3 (q x) < Real.pi / 2 := by
  -- shared proof: `ucf_lac_min_depth_lt` (Shared/LacMinDepthLt, cleanup #5035)
  exact ucf_lac_min_depth_lt lacDepth_AsyncManyLinkSymMiddleCase3 (fun _ => rfl) h.inj h.bounds hn hm

/-- The `k`-th step of the regular angular grid for `n` points: `2 * (k : ℝ) * Real.pi / n`, i.e. `k` full steps of `2 * Real.pi / n`. -/
noncomputable abbrev lacStep_AsyncManyLinkSymMiddleCase3 (n k : ℕ) : ℝ :=
  ulhsStep n k

/-- The `k`-th grid angle for `n` points: `Real.pi / n + lacStep n k`, the odd multiples `(2 * (k : ℝ) + 1) * (Real.pi / n)` of `Real.pi / n`. -/
noncomputable abbrev lacGrid_AsyncManyLinkSymMiddleCase3 (n k : ℕ) : ℝ :=
  ulhsGrid n k

/-- The `k`-th grid angle `lacGrid n k` is the odd multiple `(2 * (k : ℝ) + 1) * (Real.pi / n)` of `Real.pi / n`. No hypothesis is needed: this is the definition of `lacGrid` in terms of `lacStep`. -/
private theorem lac_grid_mul (n k : ℕ) :
    lacGrid_AsyncManyLinkSymMiddleCase3 n k = (2 * (k : ℝ) + 1) * (Real.pi / n) := ulhs_grid_mul n k

/-- For `0 < n` and `k < n`, the `k`-th grid angle `lacGrid n k` lies between the first and last odd multiples of `Real.pi / n`: `Real.pi / n ≤ lacGrid n k ≤ 2 * Real.pi - Real.pi / n`. -/
private theorem lac_grid_bounds {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    Real.pi / n ≤ lacGrid_AsyncManyLinkSymMiddleCase3 n k ∧ lacGrid_AsyncManyLinkSymMiddleCase3 n k ≤ 2 * Real.pi - Real.pi / n := ulhs_grid_bounds hn hk

/-- For `0 < n` and `k < n`, with `n` even in the form `n = 2 * (n / 2)`, the depth `lacDepth (lacGrid n k)` of the `k`-th grid angle is at least the grid spacing `Real.pi / n`. -/
private theorem lac_grid_depth {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (heven : n = 2 * (n / 2)) : Real.pi / n ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (lacGrid_AsyncManyLinkSymMiddleCase3 n k) := ulhs_grid_depth hn hk heven


/-- For `5 ≤ n` with `n = 2 * (n / 2)`, every angle `q` has its quarter-end at offset `Real.pi / n`, namely `lacEnd q (Real.pi / n)`, equal to some grid angle `lacGrid n k` with `k < n`. -/
private theorem lac_grid_end {n : ℕ} (hn : 5 ≤ n) (heven : n = 2 * (n / 2)) (q : ℝ) :
    ∃ k < n, lacEnd_AsyncManyLinkSymMiddleCase3 q (Real.pi / n) = lacGrid_AsyncManyLinkSymMiddleCase3 n k :=
  -- shared proof: `ucf_lac_grid_end` (Shared/LacGridEndCommon, cleanup #6753)
  ucf_lac_grid_end hn heven q

/-- For `0 < d < Real.pi / 2`, moving an angle `q` to its quarter-end `lacEnd q d` preserves both data used later: the depth becomes exactly `d` (`lacDepth (lacEnd q d) = d`), and the quarter-end rank is unchanged (`lacEndRank n (lacEnd q d) = lacEndRank n q`). -/
private theorem lac_end_data (n : ℕ) (q : ℝ) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < Real.pi / 2) :
    lacDepth_AsyncManyLinkSymMiddleCase3 (lacEnd_AsyncManyLinkSymMiddleCase3 q d) = d ∧ lacEndRank_AsyncManyLinkSymMiddleCase3 n (lacEnd_AsyncManyLinkSymMiddleCase3 q d) = lacEndRank_AsyncManyLinkSymMiddleCase3 n q := by
  exact ucf_lac_end_data lacDepth_AsyncManyLinkSymMiddleCase3 lacEnd_AsyncManyLinkSymMiddleCase3 lacEndRank_AsyncManyLinkSymMiddleCase3 (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) n q hd0 hd1

/-- The regular `n`-gon about `c` of radius `r` and phase `φ`: the image of `Finset.range n` under `polyVertex c r φ n`. -/
noncomputable abbrev lacPoly_AsyncManyLinkSymMiddleCase3 (c : P) (r φ : ℝ) (n : ℕ) : Finset P :=
  ulhsPoly c r φ n

/-- For `r > 0` and `0 < n`, the clockwise angles `cw c b z` of the points `z` of `lacPoly c r φ n` are exactly the angles `cw c b (polyVertex c r φ n j) + lacStep n k` for `k < n`, provided `polyVertex c r φ n j` is a starting vertex in the sense of `h`: either it has minimal `cw c b`-angle among the polygon, or every step from it stays strictly below `2 * Real.pi`. -/
private theorem lac_poly_angles {c b : P} {r : ℝ} (hr : 0 < r)
    (φ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (h : (∀ z ∈ lacPoly_AsyncManyLinkSymMiddleCase3 c r φ n, cw c b (polyVertex c r φ n j) ≤ cw c b z) ∨
      ∀ k < n, cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkSymMiddleCase3 n k < 2 * Real.pi) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkSymMiddleCase3 c r φ n, cw c b z = u) ↔
      ∃ k < n, u = cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkSymMiddleCase3 n k := ulhs_poly_angles hr φ hn j h
/-- For `r > 0` and `0 < n`, if `lacPoly c r φ n` is a `LacAngles` set for the angle function `cw c b` and mirror map `f`, then the clockwise angles `cw c b z` of its points `z` are exactly the grid angles `lacGrid n k` for `k < n`. -/
private theorem lac_poly_grid {c b : P} {r : ℝ} (hr : 0 < r) (φ : ℝ)
    {n : ℕ} (hn : 0 < n) {f : P → P}
    (h : LacAngles_AsyncManyLinkSymMiddleCase3 (lacPoly_AsyncManyLinkSymMiddleCase3 c r φ n) (cw c b) f) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkSymMiddleCase3 c r φ n, cw c b z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkSymMiddleCase3 n k := by
  have hne : (lacPoly_AsyncManyLinkSymMiddleCase3 c r φ n).Nonempty :=
    (Finset.nonempty_range_iff.2 hn.ne').image _
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (cw c b) hne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
  let p := polyVertex c r φ n j
  have hg := lac_poly_angles (b := b) hr φ hn j (Or.inl hmin)
  have hlast : ∀ z ∈ lacPoly_AsyncManyLinkSymMiddleCase3 c r φ n, cw c b z ≤ cw c b p + lacStep_AsyncManyLinkSymMiddleCase3 n (n - 1) := by
    intro z hz
    obtain ⟨k, hk, he⟩ := (hg _).1 ⟨z, hz, rfl⟩
    rw [he]
    have hkR : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ n - 1 by omega)
    unfold lacStep_AsyncManyLinkSymMiddleCase3 ulhsStep
    gcongr
  obtain ⟨z, hz, hzq⟩ := (hg (cw c b p + lacStep_AsyncManyLinkSymMiddleCase3 n (n - 1))).2 ⟨n - 1, by omega, rfl⟩
  obtain ⟨hfz, hfzq⟩ := h.mirror z hz
  obtain ⟨hfp, hfpq⟩ := h.mirror p hp
  have h₁ := hmin (f z) hfz
  have h₂ := hlast (f p) hfp
  change cw c b p ≤ cw c b (f z) at h₁
  rw [hfzq, hzq] at h₁
  rw [hfpq] at h₂
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : lacStep_AsyncManyLinkSymMiddleCase3 n (n - 1) = 2 * Real.pi - 2 * (Real.pi / n) := by
    unfold lacStep_AsyncManyLinkSymMiddleCase3 ulhsStep
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    field_simp [hnR.ne']
  have hpq : cw c b p = Real.pi / n := by linarith only [h₁, h₂, he]
  intro u
  simpa only [show polyVertex c r φ n j = p from rfl, hpq, lacGrid_AsyncManyLinkSymMiddleCase3, lacStep_AsyncManyLinkSymMiddleCase3, ulhsGrid, ulhsStep] using hg u

/-- The half-step polygon `B := lacPoly c r (a - Real.pi / n) n` (with `r > 0`, `s > 0`, `5 ≤ n` and `n = 2 * (n / 2)`) is symmetric about the line through `c` in the direction `lacPolar 0 s a`: its image under the reflection `f := reflect c (lacPolar 0 s a)` is itself, no point of `B` lies on that line, and the clockwise angles `q z := cw c (lacPolar c r a) z` of its points are exactly the grid angles `lacGrid n k` for `k < n`. -/
private theorem lac_halfstep_symmetry {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) {n : ℕ} (hn : 5 ≤ n)
    (heven : n = 2 * (n / 2)) :
    let B := lacPoly_AsyncManyLinkSymMiddleCase3 c r (a - Real.pi / n) n
    let q := cw c (lacPolar c r a)
    let f := reflect c (lacPolar 0 s a)
    B.image f = B ∧ (∀ t ∈ B, ¬ OnLine c (lacPolar 0 s a) t) ∧
      ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkSymMiddleCase3 n k :=
  -- shared proof: `ucf_lac_halfstep_symmetry` (Shared/LacHalfstepSymmetry, cleanup #6548)
  ucf_lac_halfstep_symmetry hr hs a hn heven

/-- Let `q := cw c (lacPolar c r a)` with `r > 0`. If `5 ≤ A.card`, `B.card = A.card`, both `A` and `B` are `LacAngles` for `q` and `f`, every point of each lies at distance `r` from `c`, the angles of `B` are exactly the grid angles `lacGrid A.card k` (`k < A.card`), and `x ∈ A` has minimal `lacDepth (q ·)` among points of `A`, then some `y ∈ B` has the same rank as `x` (`lacRank A q x = lacRank B q y`), minimal depth among points of `B`, and is at least as close to `x` as every other minimal-depth point `t ∈ B` (with `t = y` or `dist x y < dist x t`). -/
private theorem lac_best_end {A B : Finset P} {c : P} {r : ℝ} (hr : 0 < r)
    (a : ℝ) {f : P → P} (hn : 5 ≤ A.card) (hcard : B.card = A.card)
    (hA : LacAngles_AsyncManyLinkSymMiddleCase3 A (cw c (lacPolar c r a)) f)
    (hB : LacAngles_AsyncManyLinkSymMiddleCase3 B (cw c (lacPolar c r a)) f)
    (hnA : ∀ x ∈ A, ‖x - c‖ = r) (hnB : ∀ x ∈ B, ‖x - c‖ = r)
    (hg : ∀ u : ℝ, (∃ z ∈ B, cw c (lacPolar c r a) z = u) ↔
      ∃ k < A.card, u = lacGrid_AsyncManyLinkSymMiddleCase3 A.card k)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A,
      lacDepth_AsyncManyLinkSymMiddleCase3 (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (cw c (lacPolar c r a) y)) :
    let q := cw c (lacPolar c r a)
    ∃ y ∈ B, lacRank_AsyncManyLinkSymMiddleCase3 A q x = lacRank_AsyncManyLinkSymMiddleCase3 B q y ∧
      (∀ t ∈ B, lacDepth_AsyncManyLinkSymMiddleCase3 (q y) ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (q t)) ∧
      ∀ t ∈ B, (∀ z ∈ B, lacDepth_AsyncManyLinkSymMiddleCase3 (q t) ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (q z)) →
        t = y ∨ dist x y < dist x t := by
  dsimp only
  let q := cw c (lacPolar c r a)
  let n := A.card
  let d := Real.pi / n
  have hn0 : 0 < n := by dsimp [n]; omega
  have heven : n = 2 * (n / 2) := (lac_half_card hA).2
  obtain ⟨hd0, hd1⟩ := ucf_lac_delta_bounds (show 3 ≤ A.card by omega)
  obtain ⟨y, hy, hyq⟩ := (hg (lacEnd_AsyncManyLinkSymMiddleCase3 (q x) d)).2 (lac_grid_end hn heven (q x))
  have hyq' : q y = lacEnd_AsyncManyLinkSymMiddleCase3 (q x) d := hyq
  obtain ⟨hyD, hyR⟩ := lac_end_data n (q x) hd0 hd1
  have hD : lacDepth_AsyncManyLinkSymMiddleCase3 (q y) = d := by rw [hyq', hyD]
  have hym : ∀ t ∈ B, lacDepth_AsyncManyLinkSymMiddleCase3 (q y) ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (q t) := by
    intro t ht
    obtain ⟨k, hk, htq⟩ := (hg _).1 ⟨t, ht, rfl⟩
    change q t = lacGrid_AsyncManyLinkSymMiddleCase3 n k at htq
    rw [hD, htq]
    exact lac_grid_depth hn0 hk heven
  have hR : lacRank_AsyncManyLinkSymMiddleCase3 A q x = lacRank_AsyncManyLinkSymMiddleCase3 B q y := by
    calc
      lacRank_AsyncManyLinkSymMiddleCase3 A q x = lacEndRank_AsyncManyLinkSymMiddleCase3 A.card (q x) := lac_min_rank hA hx hm
      _ = lacEndRank_AsyncManyLinkSymMiddleCase3 B.card (q y) :=
        hyR.symm.trans (congrArg₂ lacEndRank_AsyncManyLinkSymMiddleCase3 hcard.symm hyq'.symm)
      _ = lacRank_AsyncManyLinkSymMiddleCase3 B q y := (lac_min_rank hB hy hym).symm
  refine ⟨y, hy, hR, hym, ?_⟩
  intro t ht htm
  by_cases hty : t = y
  · exact Or.inl hty
  · right
    have htD : lacDepth_AsyncManyLinkSymMiddleCase3 (q t) = d := le_antisymm ((htm y hy).trans hD.le)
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

/-- For `x ∈ A`, the angle order agrees with the rank order: `q x < q y` if and only if `lacRank A q x < lacRank A q y`. The hypothesis `hx` places `x` in the finite set `A` whose points `lacRank` counts. -/
private theorem lac_rank_lt {A : Finset P} {q : P → ℝ} {x y : P} (hx : x ∈ A) :
    q x < q y ↔ lacRank_AsyncManyLinkSymMiddleCase3 A q x < lacRank_AsyncManyLinkSymMiddleCase3 A q y := by
  -- shared proof: `ucf_lac_rank_lt` (Shared/LacRankLt, cleanup #5135)
  unfold lacRank_AsyncManyLinkSymMiddleCase3
  exact ucf_lac_rank_lt hx

private theorem lac_rank_inj {A : Finset P} {q : P → ℝ} (hq : Set.InjOn q (A : Set P))
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (he : lacRank_AsyncManyLinkSymMiddleCase3 A q x = lacRank_AsyncManyLinkSymMiddleCase3 A q y) :
    x = y := by
  -- shared proof: `ucf_lac_rank_inj` (Shared/LacRankInj, cleanup #5024)
  exact ucf_lac_rank_inj hq hx hy he

private theorem lac_rank_first {A : Finset P} {c b p : P} (hc : center A = c)
    (hp : ∀ z ∈ A, cw c b p ≤ cw c b z) {x : P} (hx : x ∈ A) :
    lacRank_AsyncManyLinkSymMiddleCase3 A (cw c b) x = (A.filter fun z => cw (center A) p z < cw (center A) p x).card := by
  unfold lacRank_AsyncManyLinkSymMiddleCase3
  exact ucf_lac_rank_first hc hp hx

private theorem lac_sorted_iso {A B : Finset P} {c b : P} (hcA : center A = c)
    (hcB : center B = c) (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B)
    (hcard : B.card = A.card) (hne : A.Nonempty) :
    ∃ g, IsOrderIso A B g ∧ ∀ x ∈ A, lacRank_AsyncManyLinkSymMiddleCase3 B (cw c b) (g x) = lacRank_AsyncManyLinkSymMiddleCase3 A (cw c b) x := by
  obtain ⟨g, hg, hgr⟩ := ucf_lac_sorted_iso hcA hcB hCA hCB hcard hne
    (fun hx hy => acc_iso hCA hCB hcard hx hy) mlg_iso_congr
  refine ⟨g, hg, ?_⟩
  intro x hx
  unfold lacRank_AsyncManyLinkSymMiddleCase3
  exact hgr x hx

/-! ## Ranks of a fixed point -/

/-- On a mirror-symmetric set, a point `e` at clockwise angle `< π` from the cut has rank
`(|X| - #[e, f e]) / 2`. -/
private theorem mlc4_count {X : Finset P} {c b : P} {f : P → P}
    (hX : LacAngles_AsyncManyLinkSymMiddleCase3 X (cw c b) f) {e : P} (he : e ∈ X) (hlt : cw c b e < Real.pi) :
    X.card = 2 * lacRank_AsyncManyLinkSymMiddleCase3 X (cw c b) e +
      (X.filter fun z => cw c e z ≤ cw c e (f e)).card := by
  obtain ⟨-, hqfe⟩ := hX.mirror e he
  have heb := hX.bounds e he
  have hfe' : cw c e (f e) = 2 * Real.pi - 2 * cw c b e := by
    rcases acc_cw_cases c b e (f e) with ⟨-, h⟩ | ⟨h1, -⟩
    · rw [h, hqfe]
      ring
    · rw [hqfe] at h1
      exfalso
      linarith
  have hmid : ∀ z ∈ X, (cw c e z ≤ cw c e (f e) ↔
      (¬ cw c b z < cw c b e ∧ ¬ 2 * Real.pi - cw c b e < cw c b z)) := by
    intro z hz
    have hzb := hX.bounds z hz
    rw [hfe']
    rcases acc_cw_cases c b e z with ⟨h1, h⟩ | ⟨h1, h⟩
    · rw [h]
      constructor
      · intro h2
        exact ⟨not_lt.2 h1, not_lt.2 (by linarith)⟩
      · rintro ⟨-, h2⟩
        linarith [not_lt.1 h2]
    · rw [h]
      constructor
      · intro h2
        exfalso
        linarith [hzb.1]
      · rintro ⟨h2, -⟩
        exact absurd h1 h2
  have hL : lacRank_AsyncManyLinkSymMiddleCase3 X (cw c b) e = (X.filter fun z => cw c b z < cw c b e).card := rfl
  have hsplit1 := Finset.card_filter_add_card_filter_not
    (s := X) (fun z => cw c b z < cw c b e)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := X.filter fun z => ¬ cw c b z < cw c b e) (fun z => 2 * Real.pi - cw c b e < cw c b z)
  beta_reduce at hsplit1 hsplit2
  have hH : (X.filter fun z => ¬ cw c b z < cw c b e).filter
      (fun z => 2 * Real.pi - cw c b e < cw c b z) =
      X.filter fun z => 2 * Real.pi - cw c b e < cw c b z := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro z _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨not_lt.2 (by linarith), h⟩
  have hMid : (X.filter fun z => ¬ cw c b z < cw c b e).filter
      (fun z => ¬ 2 * Real.pi - cw c b e < cw c b z) =
      X.filter fun z => cw c e z ≤ cw c e (f e) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro z hz
    exact (hmid z hz).symm
  have hImg : (X.filter fun z => cw c b z < cw c b e).image f =
      X.filter fun z => 2 * Real.pi - cw c b e < cw c b z := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨hw, hwq⟩, rfl⟩
      obtain ⟨hfw, hq⟩ := hX.mirror w hw
      exact ⟨hfw, by rw [hq]; linarith⟩
    · rintro ⟨hz, hzq⟩
      obtain ⟨hfz, hq⟩ := hX.mirror z hz
      obtain ⟨hffz, hq'⟩ := hX.mirror (f z) hfz
      refine ⟨f z, ⟨hfz, by rw [hq]; linarith⟩, ?_⟩
      exact hX.inj hffz hz (by rw [hq', hq]; ring)
  have hinj : Set.InjOn f ((X.filter fun z => cw c b z < cw c b e : Finset P) : Set P) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
    have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
    apply hX.inj hx' hy'
    have h1 := (hX.mirror x hx').2
    have h2 := (hX.mirror y hy').2
    rw [hxy] at h1
    linarith
  have hcardH := Finset.card_image_of_injOn hinj
  rw [hImg] at hcardH
  rw [hH, hMid] at hsplit2
  rw [hL]
  omega

/-- An order isomorphism between mirror-symmetric sets fixing `e` and its mirror image keeps the
rank of `e` from the cut. -/
private theorem mlc4_rank_fixed {A T : Finset P} {c b : P} {f g : P → P}
    (hA : LacAngles_AsyncManyLinkSymMiddleCase3 A (cw c b) f) (hT : LacAngles_AsyncManyLinkSymMiddleCase3 T (cw c b) f) (hg : IsOrderIso A T g)
    (hcA : center A = c) (hcT : center T = c) (hCA : ¬ IsCoRadial A) (hCT : ¬ IsCoRadial T)
    (hcard : T.card = A.card) {e : P} (he : e ∈ A) (hlt : cw c b e < Real.pi)
    (hge : g e = e) (hgf : g (f e) = f e) :
    lacRank_AsyncManyLinkSymMiddleCase3 T (cw c b) e = lacRank_AsyncManyLinkSymMiddleCase3 A (cw c b) e := by
  have heT : e ∈ T := by
    have h := hg.1.mapsTo he
    rw [hge] at h
    exact h
  have h1 := mlc4_count hA he hlt
  have h2 := mlc4_count hT heT hlt
  have h3 := mlg_count_eq hg hCA hCT hcard he (hA.mirror e he).1 hge hgf
  rw [hcA, hcT] at h3
  omega

/-! ## New for this file: the prime set has no point on the axis of `A` -/

private theorem msc3_card3 {X : Finset P} {p a b d : P → Prop} [DecidablePred p]
    [DecidablePred a] [DecidablePred b] [DecidablePred d]
    (h : ∀ x ∈ X, (p x ↔ a x ∨ b x ∨ d x)) (hab : ∀ x ∈ X, ¬ (a x ∧ b x))
    (had : ∀ x ∈ X, ¬ (a x ∧ d x)) (hbd : ∀ x ∈ X, ¬ (b x ∧ d x)) :
    (X.filter p).card = (X.filter a).card + (X.filter b).card + (X.filter d).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := h x hx
  have h2 := hab x hx
  have h3 := had x hx
  have h4 := hbd x hx
  by_cases ha : a x <;> by_cases hb : b x <;> by_cases hd : d x <;> simp_all

/-- Mirror pairs: a window inside `(0, π)` and its mirror window hold equally many points. -/
private theorem msc3_pair {X : Finset P} {q : P → ℝ} {f : P → P}
    (hinj : Set.InjOn q (X : Set P))
    (hmir : ∀ z ∈ X, 0 < q z → f z ∈ X ∧ q (f z) = 2 * Real.pi - q z)
    {p : ℝ → Prop} [DecidablePred p] (hp : ∀ u, p u → 0 < u ∧ u < Real.pi) :
    (X.filter fun z => p (q z)).card = (X.filter fun z => p (2 * Real.pi - q z)).card := by
  have hinjf : ∀ z ∈ X, ∀ z' ∈ X, 0 < q z → 0 < q z' → f z = f z' → z = z' := by
    intro z hz z' hz' h0 h0' he
    have h1 := (hmir z hz h0).2
    have h2 := (hmir z' hz' h0').2
    rw [he] at h1
    exact hinj hz hz' (by linarith)
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn f
    · intro z hz
      obtain ⟨hzX, hzp⟩ := Finset.mem_filter.1 hz
      have h0 := (hp _ hzp).1
      obtain ⟨h1, h2⟩ := hmir z hzX h0
      refine Finset.mem_filter.2 ⟨h1, ?_⟩
      rw [h2, sub_sub_cancel]
      exact hzp
    · intro z hz z' hz' he
      obtain ⟨hzX, hzp⟩ := Finset.mem_filter.1 hz
      obtain ⟨hzX', hzp'⟩ := Finset.mem_filter.1 hz'
      exact hinjf z hzX z' hzX' (hp _ hzp).1 (hp _ hzp').1 he
  · apply Finset.card_le_card_of_injOn f
    · intro z hz
      obtain ⟨hzX, hzp⟩ := Finset.mem_filter.1 hz
      have h0 : 0 < q z := by linarith [(hp _ hzp).2, Real.pi_pos]
      obtain ⟨h1, h2⟩ := hmir z hzX h0
      refine Finset.mem_filter.2 ⟨h1, ?_⟩
      rw [h2]
      exact hzp
    · intro z hz z' hz' he
      obtain ⟨hzX, hzp⟩ := Finset.mem_filter.1 hz
      obtain ⟨hzX', hzp'⟩ := Finset.mem_filter.1 hz'
      exact hinjf z hzX z' hzX' (by linarith [(hp _ hzp).2, Real.pi_pos])
        (by linarith [(hp _ hzp').2, Real.pi_pos]) he

/-- The arc `[e, f e]` through angle `π`. -/
private theorem msc3_arc1 {X : Finset P} {c b e : P} {f : P → P}
    (hinj : Set.InjOn (cw c b) (X : Set P))
    (hmir : ∀ z ∈ X, 0 < cw c b z → f z ∈ X ∧ cw c b (f z) = 2 * Real.pi - cw c b z)
    (he0 : 0 < cw c b e) (heπ : cw c b e < Real.pi)
    (hfe : cw c b (f e) = 2 * Real.pi - cw c b e) :
    (X.filter fun z => cw c e z ≤ cw c e (f e)).card =
      2 * (X.filter fun z => cw c b e ≤ cw c b z ∧ cw c b z < Real.pi).card +
        (X.filter fun z => cw c b z = Real.pi).card := by
  have hcw : cw c e (f e) = 2 * Real.pi - 2 * cw c b e := by
    rcases acc_cw_cases c b e (f e) with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [h2, hfe]; ring
    · linarith
  have h3 := msc3_card3 (X := X) (p := fun z => cw c e z ≤ cw c e (f e))
    (a := fun z => cw c b e ≤ cw c b z ∧ cw c b z < Real.pi)
    (b := fun z => cw c b z = Real.pi)
    (d := fun z => Real.pi < cw c b z ∧ cw c b z ≤ 2 * Real.pi - cw c b e)
    (fun z _ => by
      have hm := fc_cw_mem c b z
      rw [hcw]
      rcases acc_cw_cases c b e z with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]
        constructor
        · intro h
          rcases lt_trichotomy (cw c b z) Real.pi with h' | h' | h'
          · exact Or.inl ⟨h1, h'⟩
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr ⟨h', by linarith⟩)
        · rintro (⟨-, h'⟩ | h' | ⟨-, h'⟩) <;> linarith
      · rw [h2]
        constructor
        · intro h
          linarith
        · rintro (⟨h', -⟩ | h' | ⟨h', -⟩) <;> linarith)
    (fun z _ h => by linarith [h.1.2, h.2])
    (fun z _ h => by linarith [h.1.2, h.2.1])
    (fun z _ h => by linarith [h.1, h.2.1])
  have h5 : (X.filter fun z => cw c b e ≤ 2 * Real.pi - cw c b z ∧
      2 * Real.pi - cw c b z < Real.pi) =
      X.filter fun z => Real.pi < cw c b z ∧ cw c b z ≤ 2 * Real.pi - cw c b e := by
    apply Finset.filter_congr
    intro z _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have h4 : (X.filter fun z => cw c b e ≤ cw c b z ∧ cw c b z < Real.pi).card =
      (X.filter fun z => Real.pi < cw c b z ∧ cw c b z ≤ 2 * Real.pi - cw c b e).card := by
    rw [← h5]
    exact msc3_pair hinj hmir (p := fun u => cw c b e ≤ u ∧ u < Real.pi)
      (fun u hu => ⟨by linarith [hu.1], hu.2⟩)
  rw [h3, ← h4]
  ring

/-- The arc `[f e, e]` through angle `0`. -/
private theorem msc3_arc2 {X : Finset P} {c b e : P} {f : P → P}
    (hinj : Set.InjOn (cw c b) (X : Set P))
    (hmir : ∀ z ∈ X, 0 < cw c b z → f z ∈ X ∧ cw c b (f z) = 2 * Real.pi - cw c b z)
    (he0 : 0 < cw c b e) (heπ : cw c b e < Real.pi)
    (hfe : cw c b (f e) = 2 * Real.pi - cw c b e) :
    (X.filter fun z => cw c (f e) z ≤ cw c (f e) e).card =
      2 * (X.filter fun z => 0 < cw c b z ∧ cw c b z ≤ cw c b e).card +
        (X.filter fun z => cw c b z = 0).card := by
  have hcw : cw c (f e) e = 2 * cw c b e := by
    rcases acc_cw_cases c b (f e) e with ⟨h1, -⟩ | ⟨-, h2⟩
    · linarith
    · rw [h2, hfe]; ring
  have h3 := msc3_card3 (X := X) (p := fun z => cw c (f e) z ≤ cw c (f e) e)
    (a := fun z => 0 < cw c b z ∧ cw c b z ≤ cw c b e)
    (b := fun z => cw c b z = 0)
    (d := fun z => 2 * Real.pi - cw c b e ≤ cw c b z)
    (fun z _ => by
      have hm := fc_cw_mem c b z
      rw [hcw]
      rcases acc_cw_cases c b (f e) z with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]
        constructor
        · intro _
          exact Or.inr (Or.inr (by linarith))
        · intro _
          linarith
      · rw [h2, hfe]
        constructor
        · intro h
          rcases lt_or_eq_of_le hm.1 with h' | h'
          · exact Or.inl ⟨h', by linarith⟩
          · exact Or.inr (Or.inl h'.symm)
        · rintro (⟨-, h'⟩ | h' | h') <;> linarith)
    (fun z _ h => by linarith [h.1.1, h.2])
    (fun z _ h => by linarith [h.1.2, h.2])
    (fun z _ h => by linarith [h.1, h.2])
  have h5 : (X.filter fun z => 0 < 2 * Real.pi - cw c b z ∧
      2 * Real.pi - cw c b z ≤ cw c b e) =
      X.filter fun z => 2 * Real.pi - cw c b e ≤ cw c b z := by
    apply Finset.filter_congr
    intro z _
    have hm := fc_cw_mem c b z
    constructor
    · rintro ⟨h1, h2⟩
      linarith
    · intro h
      exact ⟨by linarith, by linarith⟩
  have h4 : (X.filter fun z => 0 < cw c b z ∧ cw c b z ≤ cw c b e).card =
      (X.filter fun z => 2 * Real.pi - cw c b e ≤ cw c b z).card := by
    rw [← h5]
    exact msc3_pair hinj hmir (p := fun u => 0 < u ∧ u ≤ cw c b e)
      (fun u hu => ⟨hu.1, by linarith [hu.2]⟩)
  rw [h3, ← h4]
  ring

private theorem msc3_le_one {X : Finset P} {q : P → ℝ} (hinj : Set.InjOn q (X : Set P)) (u : ℝ) :
    (X.filter fun z => q z = u).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro z hz z' hz'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hz'
  exact hinj h1 h1' (h2.trans h2'.symm)

/-- A mirror-symmetric set with the same counts on both arcs as a set off the axis is off the
axis. -/
private theorem msc3_noline {X Y : Finset P} {c b e : P} {f : P → P}
    (hY : LacAngles_AsyncManyLinkSymMiddleCase3 Y (cw c b) f) (hinj : Set.InjOn (cw c b) (X : Set P))
    (hmir : ∀ z ∈ X, 0 < cw c b z → f z ∈ X ∧ cw c b (f z) = 2 * Real.pi - cw c b z)
    (heY : e ∈ Y) (heπ : cw c b e < Real.pi)
    (h1 : (X.filter fun z => cw c e z ≤ cw c e (f e)).card =
      (Y.filter fun z => cw c e z ≤ cw c e (f e)).card)
    (h2 : (X.filter fun z => cw c (f e) z ≤ cw c (f e) e).card =
      (Y.filter fun z => cw c (f e) z ≤ cw c (f e) e).card) :
    ∀ z ∈ X, 0 < cw c b z ∧ cw c b z ≠ Real.pi := by
  have he0 := (hY.bounds e heY).1
  have hfe := (hY.mirror e heY).2
  have hYmir : ∀ z ∈ Y, 0 < cw c b z → f z ∈ Y ∧ cw c b (f z) = 2 * Real.pi - cw c b z :=
    fun z hz _ => hY.mirror z hz
  have hYπ : (Y.filter fun z => cw c b z = Real.pi).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z hz => (hY.bounds z hz).2.2)
  have hY0 : (Y.filter fun z => cw c b z = 0).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z hz => (hY.bounds z hz).1.ne')
  have a1X := msc3_arc1 hinj hmir he0 heπ hfe
  have a1Y := msc3_arc1 hY.inj hYmir he0 heπ hfe
  have a2X := msc3_arc2 hinj hmir he0 heπ hfe
  have a2Y := msc3_arc2 hY.inj hYmir he0 heπ hfe
  have lπ := msc3_le_one hinj Real.pi
  have l0 := msc3_le_one hinj 0
  have hπ : (X.filter fun z => cw c b z = Real.pi).card = 0 := by omega
  have h0 : (X.filter fun z => cw c b z = 0).card = 0 := by omega
  intro z hz
  have hm := fc_cw_mem c b z
  refine ⟨lt_of_le_of_ne hm.1 fun h => ?_, fun h => ?_⟩
  · exact (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0)) hz h.symm
  · exact (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hπ)) hz h

/-! ## New for this file: reflected axes, angle of an occupied axis -/

private theorem msc3_dot_ne {v : P} (hv : v ≠ 0) : dot v v ≠ 0 := by
  exact ucf_dot_self_ne hv

private theorem msc3_refl_dot {v u : P} (hv : dot v v ≠ 0) :
    dot (reflect 0 v u) (reflect 0 v u) = dot u u := by
  simp only [reflect, dot, sub_zero, zero_add, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [dot] at hv
  have hv2 : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 ≠ 0 := by simpa [sq] using hv
  field_simp
  ring

private theorem msc3_refl_conj {c v u : P} (hv : dot v v ≠ 0) (hu : dot u u ≠ 0) (z : P) :
    reflect c (reflect 0 v u) z = reflect c v (reflect c u (reflect c v z)) := by
  have hd := msc3_refl_dot (u := u) hv
  change c + (2 * dot (z - c) (reflect 0 v u) / dot (reflect 0 v u) (reflect 0 v u)) •
    reflect 0 v u - (z - c) = _
  rw [hd]
  simp only [dot] at hv hu
  have hv2 : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 ≠ 0 := by simpa [sq] using hv
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 ≠ 0 := by simpa [sq] using hu
  apply mlg_pt_ext <;>
    simp only [reflect, dot, sub_zero, zero_add, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

private theorem msc3_refl_cross {c v u x : P} (hv : dot v v ≠ 0) :
    cross (reflect 0 v u) (reflect c v x - c) = -cross u (x - c) := by
  simp only [reflect, dot, cross, sub_zero, zero_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  simp only [dot] at hv
  have hv2 : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 ≠ 0 := by simpa [sq] using hv
  field_simp
  ring

/-- The mirror image of a point on an axis lies on an axis. -/
private theorem msc3_axis_reflect {T : Finset P} {v x : P} (hv : IsAxis T v)
    (hx : OnSomeAxis T x) : OnSomeAxis T (reflect (center T) v x) := by
  obtain ⟨u, hu, hl⟩ := hx
  have hsv := msc3_dot_ne hv.1
  have hsu := msc3_dot_ne hu.1
  have hd := msc3_refl_dot (u := u) hsv
  refine ⟨reflect 0 v u, ⟨fun h => ?_, ?_⟩, ?_⟩
  · rw [h] at hd
    apply hsu
    rw [← hd]
    simp [dot]
  · rw [show reflect (center T) (reflect 0 v u) =
        (reflect (center T) v ∘ reflect (center T) u) ∘ reflect (center T) v from
        funext (msc3_refl_conj hsv hsu),
      ← Finset.image_image, ← Finset.image_image, hv.2, hu.2, hv.2]
  · unfold OnLine at hl ⊢
    rw [msc3_refl_cross hsv, hl, neg_zero]

/-- On a mirror-symmetric set, a point at angle `< π` from the cut that is concordant with its
mirror image sits at angle `(2 · rank + 1) π / |X|`. -/
private theorem msc3_q_rank {X : Finset P} {c b : P} {f : P → P}
    (hX : LacAngles_AsyncManyLinkSymMiddleCase3 X (cw c b) f) (hC : ¬ IsCoRadial X) (hcX : center X = c) {x : P}
    (hx : x ∈ X) (hlt : cw c b x < Real.pi) (hcon : Concordant X x (f x)) :
    cw c b x = (2 * lacRank_AsyncManyLinkSymMiddleCase3 X (cw c b) x + 1) * Real.pi / X.card := by
  have hfx := (hX.mirror x hx).1
  obtain ⟨k, hk1, hk2⟩ := acc_of_res hC x hx hfx ((acc_concordant_iff hC x hx hfx).1 hcon)
  rw [hcX] at hk1 hk2
  have hcnt := mlc4_count hX hx hlt
  have hqf := (hX.mirror x hx).2
  have hcw : cw c x (f x) = 2 * Real.pi - 2 * cw c b x := by
    rcases acc_cw_cases c b x (f x) with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [h2, hqf]; ring
    · linarith
  have hN : (X.card : ℝ) = 2 * (lacRank_AsyncManyLinkSymMiddleCase3 X (cw c b) x : ℝ) + k + 1 := by
    have : X.card = 2 * lacRank_AsyncManyLinkSymMiddleCase3 X (cw c b) x + k + 1 := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < X.card := by
    rw [hN]
    positivity
  rw [hcw] at hk1
  rw [eq_div_iff hNpos.ne']
  rw [eq_div_iff hNpos.ne'] at hk1
  linear_combination (-1 / 2 : ℝ) * hk1 + Real.pi * hN

/-- Target case 4 for `A`: some point of `T` on an axis of `T` is fixed by `τ'`. -/
private theorem msc3_unocc {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A)
    {g τ' : P → P} {φ : ℝ}
    (hgo : IsOrderIso A (primeSet (manyLinkMiddle A)) g)
    (hgf : ∀ x ∈ A \ stdWalker A, g x = x)
    (hτ' : IsOrderIso (primeSet (manyLinkMiddle A))
      ((Finset.range (manyLinkMiddle A).card).image
        (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ
          (manyLinkMiddle A).card)) τ')
    (hcomp : ∀ x ∈ A, τ' (g x) = target A x)
    (hA4 : ¬ ∃ x ∈ A, OnSomeAxis A x)
    (hx : ∃ x ∈ primeSet (manyLinkMiddle A), OnSomeAxis (primeSet (manyLinkMiddle A)) x) :
    ∃ x ∈ primeSet (manyLinkMiddle A), OnSomeAxis (primeSet (manyLinkMiddle A)) x ∧ τ' x = x := by
  have hAv : IsValid A := h.2.1
  have hsecA : ∀ x ∈ A, OnSEC A x := h.2.2.1
  have hn5 : 5 ≤ A.card := hAv.1
  have hneA : A.Nonempty := Finset.card_pos.1 (by omega)
  have hCA : ¬ IsCoRadial A := hAv.2.1
  have hcases := many_link_symmetric_middle_target_cases_lf hn h hm hg hp ha hgo hgf hτ' hcomp
  have haxis : ∀ v, IsAxis A v → center (primeSet (manyLinkMiddle A)) = center A ∧
      IsAxis (primeSet (manyLinkMiddle A)) v :=
    fun v hv => many_link_symmetric_middle_axis_of_lf hn h hm hg hp ha hv
  have hMne : (manyLinkMiddle A).Nonempty := Finset.card_pos.1 (by rw [hm.card_eq]; omega)
  have hPdef : primeSet (manyLinkMiddle A) =
      extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A) := by
    unfold primeSet
    simp only [hm.ready, ↓reduceIte]
  have hTv := std_relocation_valid hm.valid hp.1
  rw [← hPdef] at hTv
  have hTon : ∀ t ∈ primeSet (manyLinkMiddle A), OnSEC (manyLinkMiddle A) t := by
    rw [hPdef]
    obtain ⟨f, hf, he⟩ := hp.1
    rw [he]
    exact fc_union_onSEC hf
  have hCT : ¬ IsCoRadial (primeSet (manyLinkMiddle A)) := fc_noCoRad_onSEC hTon
  have hr : 0 < radius (manyLinkMiddle A) := ft_radius_pos hm.valid
  have hnT : ∀ t ∈ primeSet (manyLinkMiddle A),
      ‖t - center (manyLinkMiddle A)‖ = radius (manyLinkMiddle A) := fun t ht => by
    rw [← dist_eq_norm]
    exact hTon t ht
  have hnA : ∀ t ∈ A, ‖t - center (manyLinkMiddle A)‖ = radius (manyLinkMiddle A) :=
    fun t ht => by
      rw [hm.center_eq, hm.radius_eq, ← dist_eq_norm]
      exact hsecA t ht
  dsimp only at hcases
  rcases hcases with ⟨hocc, -⟩ | ⟨hnoA, v, hvA, hTgs, hTgo, hnearA⟩
  · exact (hA4 hocc).elim
  -- the walkers are invariant under the reflection in `v`
  have hsv : dot v v ≠ 0 := by
    rw [← inner_eq_dot]
    exact inner_self_ne_zero.2 hvA.1
  let F := mlgFrame (center A) (mlgRef v v) (mlgRef_orth hsv rfl)
  have hFe : F.toLocal = reflect (center A) v := funext (mlgRef_reflect hsv)
  have hFA : A.image F.toLocal = A := by
    rw [hFe]
    exact hvA.2
  obtain ⟨w, hw, hWw⟩ := hm.movable.1
  have hW : (stdWalker A).image F.toLocal = stdWalker A := by
    have hmu := mu_frame F hneA hCA hw
    rw [hFA] at hmu
    have hclass := analogyClass_frame F hneA hCA hw
    rw [hFA] at hclass
    have he : analogyClass A (F.toLocal w) = analogyClass A w := by
      unfold analogyClass
      rw [hmu]
    rw [hWw, ← hclass, he]
  have hWsub : stdWalker A ⊆ A := by
    rw [hWw]
    exact Finset.filter_subset _ _
  obtain ⟨e0, he0A, he0W⟩ : ∃ e ∈ A, e ∉ stdWalker A := by
    by_contra hcon
    push_neg at hcon
    exact hm.movable.2.1 (Finset.Subset.antisymm hWsub fun z hz => hcon z hz)
  have hRW : ∀ z ∈ A, z ∉ stdWalker A → reflect (center A) v z ∉ stdWalker A := by
    intro z _ hzW hRz
    rw [← hW] at hRz
    obtain ⟨u, huW, hu⟩ := Finset.mem_image.1 hRz
    have hzu : u = z := frame_injective F (hu.trans (congrFun hFe z).symm)
    exact hzW (hzu ▸ huW)
  obtain ⟨hcT, hvT⟩ := haxis v hvA
  have hcardM := hm.card_eq
  have hcM := hm.center_eq
  clear haxis hTon hPdef
  generalize hTd : primeSet (manyLinkMiddle A) = T at *
  generalize hMd : manyLinkMiddle A = M at *
  generalize hcd : center M = c at *
  generalize hrd : radius M = r at *
  generalize hNd : M.card = N at *
  have hcA : center A = c := hcM.symm
  have hcT' : center T = c := hcT.trans hcA
  have hcardTA : T.card = A.card := ucf_lac_bij_card hgo.1
  have hcardTN : T.card = N := hcardTA.trans hcardM.symm
  set Tg := (Finset.range N).image (polyVertex c r φ N) with hTgd
  have hnTg : ∀ t ∈ Tg, ‖t - c‖ = r := by
    intro t ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    exact acc_poly_norm c hr.le φ N j
  have hcTg : center Tg = c := (acc_poly_center c hr φ (by omega : 2 ≤ N)).1
  have hCTg : ¬ IsCoRadial Tg := acc_poly_noCoRad c hr φ (by omega)
  have hcardTg : Tg.card = N := acc_poly_card c hr φ (by omega)
  let a := argAt 0 v
  let s := ‖v‖
  have hs : 0 < s := norm_pos_iff.2 hvA.1
  have hvp : lacPolar 0 s a = v := ucf_lac_polar_of_arg hs (by rw [sub_zero])
  let b := lacPolar c r a
  let q := cw c b
  let f := reflect c (lacPolar 0 s a)
  have hfR : f = reflect (center A) v := by
    show reflect c (lacPolar 0 s a) = reflect (center A) v
    rw [hvp, hcA]
  have hA : LacAngles_AsyncManyLinkSymMiddleCase3 A q f := lac_circle_angles hr hs a hnA
    (by rw [hvp, ← hcA]; exact hvA.2)
    (fun z hz hline => hnoA ⟨z, hz, v, hvA, by rw [hcA]; rwa [hvp] at hline⟩)
  have hTg : LacAngles_AsyncManyLinkSymMiddleCase3 Tg q f := lac_circle_angles hr hs a hnTg
    (by rw [hvp]; exact hTgs) (by rw [hvp]; exact hTgo)
  have hgrid := lac_poly_grid (b := b) hr φ (by omega : 0 < N) hTg
  -- a non-walker `e` at angle `< π` and its mirror image, both fixed by `g`
  have hRA : ∀ z ∈ A, z ∉ stdWalker A → f z ∈ A ∧ f z ∉ stdWalker A := fun z hz hzW =>
    ⟨(hA.mirror z hz).1, by rw [hfR]; exact hRW z hz hzW⟩
  obtain ⟨e, heA, heW, hqe⟩ : ∃ e ∈ A, e ∉ stdWalker A ∧ q e < Real.pi := by
    rcases lt_or_gt_of_ne (hA.bounds e0 he0A).2.2 with h1 | h1
    · exact ⟨e0, he0A, he0W, h1⟩
    · obtain ⟨h2, h3⟩ := hRA e0 he0A he0W
      refine ⟨f e0, h2, h3, ?_⟩
      rw [(hA.mirror e0 he0A).2]
      linarith
  have hge : g e = e := hgf e (Finset.mem_sdiff.2 ⟨heA, heW⟩)
  have hgfe : g (f e) = f e := by
    obtain ⟨h1, h2⟩ := hRA e heA heW
    exact hgf _ (Finset.mem_sdiff.2 ⟨h1, h2⟩)
  -- no point of `T` lies on the line of `v`
  have hTimg : T.image f = T := by
    show T.image (reflect c (lacPolar 0 s a)) = T
    rw [hvp, ← hcT']
    exact hvT.2
  have hTinj : Set.InjOn q (T : Set P) :=
    fun x hx y hy h => mlg_eq_of_cw ((hnT x hx).trans (hnT y hy).symm) h
  have hTmir : ∀ z ∈ T, 0 < q z → f z ∈ T ∧ q (f z) = 2 * Real.pi - q z := by
    intro z hz h0
    have hf := Finset.mem_image_of_mem f hz
    rw [hTimg] at hf
    exact ⟨hf, (ucf_lac_reflected_cw hr hs (hnT z hz) a h0).2⟩
  have hc1 := mlg_count_eq hgo hCA hCT hcardTA heA (hA.mirror e heA).1 hge hgfe
  have hc2 := mlg_count_eq hgo hCA hCT hcardTA (hA.mirror e heA).1 heA hgfe hge
  rw [hcA, hcT'] at hc1 hc2
  have hoff := msc3_noline hA hTinj hTmir heA hqe hc1 hc2
  have hT : LacAngles_AsyncManyLinkSymMiddleCase3 T q f :=
    ⟨hTinj, fun z hz => ⟨(hoff z hz).1, (fc_cw_mem c b z).2, (hoff z hz).2⟩,
      fun z hz => hTmir z hz (hoff z hz).1⟩
  -- `target A = τ' ∘ g` preserves ranks from the cut
  obtain ⟨x0, hx0, hx0min⟩ := Finset.exists_min_image A (lineDist c v) hneA
  have hm0 : ∀ z ∈ A, lacDepth_AsyncManyLinkSymMiddleCase3 (q x0) ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (q z) := by
    intro z hz
    apply (lac_line_le hr hs (hnA x0 hx0) (hnA z hz) a).1
    rw [hvp]
    exact hx0min z hz
  have hcardTgA : Tg.card = A.card := hcardTg.trans hcardM
  have hgridA : ∀ u : ℝ, (∃ z ∈ Tg, q z = u) ↔ ∃ k < A.card, u = lacGrid_AsyncManyLinkSymMiddleCase3 A.card k := by
    rw [← hcardM]
    exact hgrid
  obtain ⟨y, hy, hyR, hym, hnear⟩ := lac_best_end hr a hn5 hcardTgA hA hTg hnA hnTg hgridA hx0 hm0
  obtain ⟨hgt, hgd⟩ := hnearA x0 hx0 hx0min
  obtain ⟨hgB, hgm⟩ := Finset.mem_filter.1 hgt
  have hgD : ∀ t ∈ Tg, lacDepth_AsyncManyLinkSymMiddleCase3 (q (target A x0)) ≤ lacDepth_AsyncManyLinkSymMiddleCase3 (q t) := by
    intro t ht
    apply (lac_line_le hr hs (hnTg _ hgB) (hnTg t ht) a).1
    rw [hvp]
    exact hgm t ht
  have hymin : y ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u) := by
    refine Finset.mem_filter.2 ⟨hy, fun t ht => ?_⟩
    have h1 := (lac_line_le hr hs (hnTg y hy) (hnTg t ht) a).2 (hym t ht)
    simpa only [hvp] using h1
  have hty : target A x0 = y := (hnear _ hgB hgD).resolve_right (not_lt_of_ge (hgd y hymin))
  obtain ⟨gA, hgA, hgAR⟩ := lac_sorted_iso (b := b) hcA hcTg hCA hCTg hcardTgA hneA
  have hgAy : gA x0 = y := lac_rank_inj hTg.inj (hgA.1.mapsTo hx0) hy ((hgAR x0 hx0).trans hyR)
  have hcompIso : IsOrderIso A Tg (fun z => τ' (g z)) := mlg_iso_comp hgo hτ'
  have heq1 := ucf_iso_unique hCA hcompIso hgA hx0
    (show τ' (g x0) = gA x0 by rw [hcomp x0 hx0, hty, hgAy])
  have hR1 : ∀ z ∈ A, lacRank_AsyncManyLinkSymMiddleCase3 Tg q (τ' (g z)) = lacRank_AsyncManyLinkSymMiddleCase3 A q z := by
    intro z hz
    rw [show τ' (g z) = gA z from heq1 z hz]
    exact hgAR z hz
  -- `g` preserves ranks from the cut
  have hrk := mlc4_rank_fixed hA hT hgo hcA hcT' hCA hCT hcardTA heA hqe hge hgfe
  obtain ⟨gT, hgT, hgTR⟩ := lac_sorted_iso (b := b) hcA hcT' hCA hCT hcardTA hneA
  have heT : e ∈ T := by
    have h1 := hgo.1.mapsTo heA
    rw [hge] at h1
    exact h1
  have hgTe : gT e = e := lac_rank_inj hT.inj (hgT.1.mapsTo heA) heT ((hgTR e heA).trans hrk.symm)
  have heq2 := ucf_iso_unique hCA hgo hgT heA (hge.trans hgTe.symm)
  have hR2 : ∀ z ∈ A, lacRank_AsyncManyLinkSymMiddleCase3 T q (g z) = lacRank_AsyncManyLinkSymMiddleCase3 A q z := by
    intro z hz
    rw [heq2 z hz]
    exact hgTR z hz
  -- hence `τ'` preserves ranks from the cut
  have hτR : ∀ t ∈ T, lacRank_AsyncManyLinkSymMiddleCase3 Tg q (τ' t) = lacRank_AsyncManyLinkSymMiddleCase3 T q t := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := hgo.1.surjOn ht
    rw [hR1 z hz, hR2 z hz]
  -- an occupied axis point at angle `< π` from the cut
  have hfT : ∀ z, f z = reflect (center T) v z := fun z => by
    show reflect c (lacPolar 0 s a) z = _
    rw [hvp, hcT']
  obtain ⟨x1, hx1T, hax1, hq1⟩ : ∃ x1 ∈ T, OnSomeAxis T x1 ∧ q x1 < Real.pi := by
    obtain ⟨x0', hx0'T, hax0'⟩ := hx
    rcases lt_or_gt_of_ne (hT.bounds x0' hx0'T).2.2 with h1 | h1
    · exact ⟨x0', hx0'T, hax0', h1⟩
    · refine ⟨f x0', (hT.mirror x0' hx0'T).1, ?_, ?_⟩
      · rw [hfT]
        exact msc3_axis_reflect hvT hax0'
      · rw [(hT.mirror x0' hx0'T).2]
        linarith
  have hcon : Concordant T x1 (f x1) := by
    apply lss_axis_concordant hTv.1 hTv.2 hx1T (hT.mirror x1 hx1T).1 hax1
    rw [hfT]
    exact msc3_axis_reflect hvT hax1
  have hqx1 := msc3_q_rank hT hCT hcT' hx1T hq1 hcon
  have hyT : τ' x1 ∈ Tg := hτ'.1.mapsTo hx1T
  have hrk1 := hτR x1 hx1T
  have hhalfT := lac_half_card hT
  have hhalfTg := lac_half_card hTg
  have hlt1 : lacRank_AsyncManyLinkSymMiddleCase3 T q x1 < T.card / 2 := by
    rw [← hhalfT.1]
    unfold lacRank_AsyncManyLinkSymMiddleCase3
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun hsub => ?_⟩
    · obtain ⟨hzT, hzq⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hzT, hzq.trans hq1⟩
    · have := Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hx1T, hq1⟩))
      exact lt_irrefl _ this.2
  refine ⟨x1, hx1T, hax1, ?_⟩
  rcases lt_or_gt_of_ne (hTg.bounds _ hyT).2.2 with hqy | hqy
  · have hcony : Concordant Tg (τ' x1) (f (τ' x1)) :=
      acc_poly_conc c hr φ (by omega) hyT (hTg.mirror _ hyT).1
    have hqy' := msc3_q_rank hTg hCTg hcTg hyT hqy hcony
    rw [hrk1, hcardTg, ← hcardTN, ← hqx1] at hqy'
    exact mlg_eq_of_cw ((hnTg _ hyT).trans (hnT x1 hx1T).symm) hqy'
  · exfalso
    have hge2 : Tg.card / 2 ≤ lacRank_AsyncManyLinkSymMiddleCase3 Tg q (τ' x1) := by
      rw [← hhalfTg.1]
      unfold lacRank_AsyncManyLinkSymMiddleCase3
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hzT, hzq⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hzT, hzq.trans hqy⟩
    rw [hrk1, hcardTg, ← hcardTN] at hge2
    omega

/-- An order isomorphism onto a regular polygon fixing `e` fixes every point concordant
with `e`. -/
theorem msc3_fix_of_conc {T : Finset P} {c : P} {r φ : ℝ} {m : ℕ} {τ : P → P}
    (hm2 : 2 ≤ m) (hr : 0 < r) (hTsec : ∀ z ∈ T, OnSEC T z) (hc : center T = c)
    (hrT : radius T = r)
    (hτ : IsOrderIso T ((Finset.range m).image (polyVertex c r φ m)) τ)
    {e x : P} (he : e ∈ T) (hx : x ∈ T) (hfix : τ e = e) (hcon : Concordant T e x) :
    τ x = x := by
  have hC : ¬ IsCoRadial T := fc_noCoRad_onSEC hTsec
  have hm0 : 0 < m := by omega
  have himg : T.image τ = (Finset.range m).image (polyVertex c r φ m) := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact hτ.1.image_eq
  have hcard : T.card = m := by
    have h1 := Finset.card_image_of_injOn hτ.1.injOn (s := T)
    rw [himg, acc_poly_card c hr φ hm0] at h1
    exact h1.symm
  obtain ⟨k, hk1, hk2⟩ := acc_of_res hC e he hx ((acc_concordant_iff hC e he hx).1 hcon)
  have hle := acc_le_card hC (x := e) hx
  have hlt : (T.filter fun w => cw (center T) e w < cw (center T) e x).card = k := by omega
  have hseq : cwSeq T e k = x := acc_seq_rank_eq hC he hx hlt
  have hkm : k < m := by
    have := Finset.card_filter_le T (fun z => cw (center T) e z ≤ cw (center T) e x)
    omega
  have he' : e ∈ (Finset.range m).image (polyVertex c r φ m) := by
    have := hτ.1.mapsTo he
    rw [hfix] at this
    exact this
  obtain ⟨a, -, hae⟩ := Finset.mem_image.1 he'
  have hzT : polyVertex c r φ m ((a + m - k) % m) ∈ (Finset.range m).image (polyVertex c r φ m) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hm0))
  have hzcw : cw c e (polyVertex c r φ m ((a + m - k) % m)) = 2 * k * Real.pi / m := by
    rw [← hae]
    exact acc_poly_w c hr φ hm0 a hkm
  have hTgc := (acc_poly_center c hr φ hm2).1
  have hcnt : (((Finset.range m).image (polyVertex c r φ m)).filter fun w =>
      cw (center ((Finset.range m).image (polyVertex c r φ m))) e w <
        cw (center ((Finset.range m).image (polyVertex c r φ m))) e
          (polyVertex c r φ m ((a + m - k) % m))).card = k := by
    rw [hTgc, hzcw, ← hae]
    exact acc_poly_card_lt c hr φ hm0 a hkm.le
  have hseqg := acc_seq_rank_eq (acc_poly_noCoRad c hr φ hm2) he' hzT hcnt
  have hτx : τ x = polyVertex c r φ m ((a + m - k) % m) := by
    rw [← hseq, mlg_seq_iso hτ he k, hfix, hseqg]
  rw [hτx]
  apply mlg_eq_of_cw (c := c) (p := e)
  · rw [acc_poly_norm c hr.le, ← dist_eq_norm, ← hc, ← hrT]
    exact (hTsec x hx).symm
  · rw [hzcw, ← hc, hk1, hcard]

theorem many_link_symmetric_middle_case3_lf {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A)
    {g τ' : P → P} {φ : ℝ}
    (hgo : IsOrderIso A (primeSet (manyLinkMiddle A)) g)
    (hgf : ∀ x ∈ A \ stdWalker A, g x = x)
    (hτ' : IsOrderIso (primeSet (manyLinkMiddle A))
      ((Finset.range (manyLinkMiddle A).card).image
        (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ
          (manyLinkMiddle A).card)) τ')
    (hcomp : ∀ x ∈ A, τ' (g x) = target A x)
    (hx : ∃ x ∈ primeSet (manyLinkMiddle A), OnSomeAxis (primeSet (manyLinkMiddle A)) x) :
    ∀ x ∈ primeSet (manyLinkMiddle A), OnSomeAxis (primeSet (manyLinkMiddle A)) x → τ' x = x := by
  have hAv : IsValid A := h.2.1
  have hsecA : ∀ x ∈ A, OnSEC A x := h.2.2.1
  have hMne : (manyLinkMiddle A).Nonempty :=
    Finset.card_pos.1 (by rw [hm.card_eq]; have := hAv.1; omega)
  have hTeq : primeSet (manyLinkMiddle A) =
      extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A) := by
    unfold primeSet
    simp only [hm.ready, ↓reduceIte]
  have hTv := std_relocation_valid hm.valid hp.1
  rw [← hTeq] at hTv
  have hTon : ∀ t ∈ extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A),
      OnSEC (manyLinkMiddle A) t := by
    obtain ⟨f, hf, he⟩ := hp.1
    rw [he]
    exact fc_union_onSEC hf
  have hcr := ft_center_radius hMne Finset.subset_union_left hTon
  rw [← hTeq] at hcr
  have hr : 0 < radius (manyLinkMiddle A) := ft_radius_pos hm.valid
  have hm2 : 2 ≤ (manyLinkMiddle A).card := by rw [hm.card_eq]; have := hAv.1; omega
  have hfix : ∀ e ∈ primeSet (manyLinkMiddle A), OnSomeAxis (primeSet (manyLinkMiddle A)) e →
      τ' e = e → ∀ x ∈ primeSet (manyLinkMiddle A),
        OnSomeAxis (primeSet (manyLinkMiddle A)) x → τ' x = x :=
    fun e he hae hfe x hx hax => msc3_fix_of_conc hm2 hr hTv.2 hcr.1 hcr.2 hτ' he hx hfe
      (lss_axis_concordant hTv.1 hTv.2 he hx hae hax)
  by_cases hocc : ∃ x ∈ A, OnSomeAxis A x
  · have hcases := many_link_symmetric_middle_target_cases_lf hn h hm hg hp ha hgo hgf hτ' hcomp
    dsimp only at hcases
    rcases hcases with ⟨-, h3⟩ | ⟨hn4, -⟩
    · obtain ⟨e, heA, hae⟩ := hocc
      have hte : target A e = e := h3 e heA hae
      have heW : e ∉ stdWalker A := by
        intro hw
        apply hg.walkers_unsatisfied e hw
        unfold Satisfied
        rw [mlg_foot_self (ft_radius_pos hAv) (hsecA e heA), hte]
      have hge : g e = e := hgf e (Finset.mem_sdiff.2 ⟨heA, heW⟩)
      have heT : e ∈ primeSet (manyLinkMiddle A) := by
        have := hgo.1.mapsTo heA
        rw [hge] at this
        exact this
      have hτe : τ' e = e := by
        have := hcomp e heA
        rwa [hge, hte] at this
      obtain ⟨v, hv, hl⟩ := hae
      obtain ⟨hcT, hvT⟩ := many_link_symmetric_middle_axis_of_lf hn h hm hg hp ha hv
      exact hfix e heT ⟨v, hvT, by rw [hcT]; exact hl⟩ hτe
    · exact absurd hocc hn4
  · obtain ⟨e, heT, haeT, hτe⟩ :=
      msc3_unocc hn h hm hg hp ha hgo hgf hτ' hcomp hocc hx
    exact hfix e heT haeT hτe

theorem many_link_symmetric_middle_case3 {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A)
    {g τ' : P → P} {φ : ℝ}
    (hgo : IsOrderIso A (primeSet (manyLinkMiddle A)) g)
    (hgf : ∀ x ∈ A \ stdWalker A, g x = x)
    (hτ' : IsOrderIso (primeSet (manyLinkMiddle A))
      ((Finset.range (manyLinkMiddle A).card).image
        (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ
          (manyLinkMiddle A).card)) τ')
    (hcomp : ∀ x ∈ A, τ' (g x) = target A x)
    (hx : ∃ x ∈ primeSet (manyLinkMiddle A), OnSomeAxis (primeSet (manyLinkMiddle A)) x) :
    ∀ x ∈ primeSet (manyLinkMiddle A), OnSomeAxis (primeSet (manyLinkMiddle A)) x → τ' x = x :=
  many_link_symmetric_middle_case3_lf hn h hm hg hp ha hgo hgf hτ' hcomp hx

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
