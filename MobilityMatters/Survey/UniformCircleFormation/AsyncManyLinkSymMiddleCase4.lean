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
# Symmetric unlocked link: target case 4 for the prime set of the intermediate set

Source: Flocchini2017Uniform.arxiv.pdf, target cases 3-4 pp. 25-26, Lemma 5.3.11 pp. 66-67. Subtask of #1093.

Proof. Case 3 for `A` is impossible: a point of `A` on an axis is its own target, hence
satisfied, hence not a walker, hence fixed by `g` and on an axis of `T` (`#1101`). In case 4
for `A` with axis `v` (an axis of `T` by `#1101`), cut the circle at the ray of `v` and rank
points by clockwise angle from it. `target A = τ' ∘ g` preserves ranks (it is the rank-sorted
map, as in `lac_cut`), and so does `g`: it fixes a non-walker `e` with clockwise angle `< π`
and its mirror image (walkers form an analogy class, so the reflection keeps them), and the
rank of `e` is `(n - #[e, R e]) / 2` in both sets (`mlc4_count`, `mlg_count_eq`). Hence `τ'`
preserves ranks and the nearest-vertex guard follows from `lac_best_end` as in
`lac_unoccupied_exists`. The private helpers `lac_*` repeat those of
`AsyncManyLinkAxisCut` for this file's names `lacDepth`, `LacAngles`, `lacPoly`, … (`lacDepth`, `lacEnd`, `lacStep`,
`lacGrid`, `lacPoly` are aliases of the `ulhs*` definitions in `Shared/LacHalfstepSymmetry.lean`); the lemmas that mention none of these
definitions are shared in `Shared/LacPolarBasics.lean` and `Shared/FsuoIsoUnique.lean`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 66, target case 4 p. 26 | `many_link_symmetric_middle_case4` | PROVED |
| same without `hu` (lock-free, used by #1105; `hu` was only passed on) | `many_link_symmetric_middle_case4_lf` | PROVED (same proof) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Restated from `AsyncManyLinkAxisCut` (private there) -/


/-- The angular depth of `q`: its distance to the nearest of `0`, `Real.pi` and `2 * Real.pi`, folded into `[0, Real.pi / 2]` by the four quarter cases `q ≤ Real.pi / 2`, `q ≤ Real.pi`, `q ≤ 3 * Real.pi / 2`, and otherwise. -/
noncomputable abbrev lacDepth_AsyncManyLinkSymMiddleCase4 (q : ℝ) : ℝ :=
  ulhsDepth q

/-- For an angle `q` and an offset `d`, the endpoint reached by moving `d` from the nearest of `0`, `Real.pi` and `2 * Real.pi` in the direction of the quarter containing `q`: `d`, `Real.pi - d`, `Real.pi + d` or `2 * Real.pi - d`, using the same four quarter cases as `lacDepth`. -/
noncomputable abbrev lacEnd_AsyncManyLinkSymMiddleCase4 (q d : ℝ) : ℝ :=
  ulhsEnd q d

/-- For any `q` and `d`, one of the four quarter cases holds simultaneously for `q` and `lacDepth q` and for `lacEnd q d`: `q = lacDepth q ∧ lacEnd q d = d`, or `q = Real.pi - lacDepth q ∧ lacEnd q d = Real.pi - d`, or `q = Real.pi + lacDepth q ∧ lacEnd q d = Real.pi + d`, or `q = 2 * Real.pi - lacDepth q ∧ lacEnd q d = 2 * Real.pi - d`. -/
private theorem lac_quarters (q d : ℝ) :
    (q = lacDepth_AsyncManyLinkSymMiddleCase4 q ∧ lacEnd_AsyncManyLinkSymMiddleCase4 q d = d) ∨
    (q = Real.pi - lacDepth_AsyncManyLinkSymMiddleCase4 q ∧ lacEnd_AsyncManyLinkSymMiddleCase4 q d = Real.pi - d) ∨
    (q = Real.pi + lacDepth_AsyncManyLinkSymMiddleCase4 q ∧ lacEnd_AsyncManyLinkSymMiddleCase4 q d = Real.pi + d) ∨
    (q = 2 * Real.pi - lacDepth_AsyncManyLinkSymMiddleCase4 q ∧ lacEnd_AsyncManyLinkSymMiddleCase4 q d = 2 * Real.pi - d) := ulhs_quarters q d

/-- If `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`, then `0 ≤ lacDepth q ∧ lacDepth q ≤ Real.pi / 2`. -/
private theorem lac_depth_bounds {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    0 ≤ lacDepth_AsyncManyLinkSymMiddleCase4 q ∧ lacDepth_AsyncManyLinkSymMiddleCase4 q ≤ Real.pi / 2 := ulhs_depth_bounds h0 h2

/-- If `h0 : 0 < q`, `h2 : q < 2 * Real.pi` and `hπ : q ≠ Real.pi`, then `0 < lacDepth q`; the excluded endpoints `0` and `2 * Real.pi` and the antipode `Real.pi` are exactly the angles of depth `0`. -/
private theorem lac_depth_pos {q : ℝ} (h0 : 0 < q) (h2 : q < 2 * Real.pi)
    (hπ : q ≠ Real.pi) : 0 < lacDepth_AsyncManyLinkSymMiddleCase4 q := by
  have hp := Real.pi_pos
  have hn := lt_or_gt_of_ne hπ
  unfold lacDepth_AsyncManyLinkSymMiddleCase4 ulhsDepth
  split_ifs <;> rcases hn with hn | hn <;> linarith

/-- If `h0 : 0 ≤ q` and `h2 : q ≤ 2 * Real.pi`, then `|Real.sin q| = Real.sin (lacDepth q)`: the sine of the folded depth in `[0, Real.pi / 2]` recovers the absolute sine of `q`. -/
private theorem lac_abs_sin_depth {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2 * Real.pi) :
    |Real.sin q| = Real.sin (lacDepth_AsyncManyLinkSymMiddleCase4 q) := ulhs_abs_sin_depth h0 h2

/-- Under `hr : 0 < r`, `hs : 0 < s` and `hx : ‖x - c‖ = r`, the distance `lineDist c (lacPolar 0 s a) x` of `x` from the line through `c` in direction `lacPolar 0 s a` is `(s * r) * Real.sin (lacDepth (cw c (lacPolar c r a) x))`, in terms of the clockwise angle from `lacPolar c r a` to `x` on the circle of centre `c` and radius `r`. -/
private theorem lac_line_depth {c x : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x =
      (s * r) * Real.sin (lacDepth_AsyncManyLinkSymMiddleCase4 (cw c (lacPolar c r a) x)) := ulhs_line_depth hr hs hx a

/-- Under `hr : 0 < r`, `hs : 0 < s`, `hx : ‖x - c‖ = r` and `hy : ‖y - c‖ = r`, `lineDist c (lacPolar 0 s a) x ≤ lineDist c (lacPolar 0 s a) y` if and only if `lacDepth (cw c (lacPolar c r a) x) ≤ lacDepth (cw c (lacPolar c r a) y)`. -/
private theorem lac_line_le {c x y : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (hy : ‖y - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x ≤ lineDist c (lacPolar 0 s a) y ↔
      lacDepth_AsyncManyLinkSymMiddleCase4 (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (cw c (lacPolar c r a) y) := by
  -- shared proof: `ucf_lac_line_le` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_line_le hr hs hx hy a

/-- If `0 < lacDepth q < Real.pi / 2` and `0 < d < Real.pi / 2`, and `u` is one of the four quarter endpoints `d`, `Real.pi - d`, `Real.pi + d` or `2 * Real.pi - d` distinct from `lacEnd q d` (the endpoint in the quarter containing `q`), then `Real.cos (q - u) < Real.cos (q - lacEnd q d)`: the quarter endpoint nearest to `q` maximises the cosine, hence minimises the chord from `q`. -/
private theorem lac_nearer_end {q d u : ℝ} (hq0 : 0 < lacDepth_AsyncManyLinkSymMiddleCase4 q)
    (hq1 : lacDepth_AsyncManyLinkSymMiddleCase4 q < Real.pi / 2) (hd0 : 0 < d) (hd1 : d < Real.pi / 2)
    (hu : u = d ∨ u = Real.pi - d ∨ u = Real.pi + d ∨ u = 2 * Real.pi - d)
    (hne : u ≠ lacEnd_AsyncManyLinkSymMiddleCase4 q d) :
    Real.cos (q - u) < Real.cos (q - lacEnd_AsyncManyLinkSymMiddleCase4 q d) := by
  -- shared proof: `ucf_lac_nearer_end` (Shared/LacNearerEndCommon, cleanup #6782)
  exact ucf_lac_nearer_end hq0 hq1 hd0 hd1 hu hne

/-- A mirror-symmetric angle assignment for a finite set `A` of points: an angle function `q : P → ℝ` injective on `A`, taking values in `(0, 2 * Real.pi)` and never `Real.pi` on `A`, together with an involution-like mirror map `f : P → P` sending `A` to itself and reversing the angle, `q (f x) = 2 * Real.pi - q x` for `x ∈ A`. -/
structure LacAngles_AsyncManyLinkSymMiddleCase4 (A : Finset P) (q : P → ℝ) (f : P → P) : Prop where
  inj : Set.InjOn q (A : Set P)
  bounds : ∀ x ∈ A, 0 < q x ∧ q x < 2 * Real.pi ∧ q x ≠ Real.pi
  mirror : ∀ x ∈ A, f x ∈ A ∧ q (f x) = 2 * Real.pi - q x

/-- If `hr : 0 < r`, `hs : 0 < s`, every point of `A` is at distance `r` from `c` (`hnorm`), reflection in the line through `c` and `lacPolar 0 s a` preserves `A` (`himage`), and no point of `A` lies on that line (`hoff`), then the clockwise angle from `lacPolar c r a` together with that reflection is a `LacAngles` assignment for `A`. -/
private theorem lac_circle_angles {A : Finset P} {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) (hnorm : ∀ x ∈ A, ‖x - c‖ = r)
    (himage : A.image (reflect c (lacPolar 0 s a)) = A)
    (hoff : ∀ x ∈ A, ¬ OnLine c (lacPolar 0 s a) x) :
    LacAngles_AsyncManyLinkSymMiddleCase4 A (cw c (lacPolar c r a)) (reflect c (lacPolar 0 s a)) := by
  -- shared proof: `ucf_lac_circle_angles` (Shared/LacCircleAngles, cleanup #4975)
  obtain ⟨hinj, hb, hmir⟩ := ucf_lac_circle_angles hr hs a hnorm himage hoff
  exact ⟨hinj, hb, hmir⟩

/-- For a `LacAngles` assignment `h : LacAngles A q f`, the points with angle below `Real.pi` are exactly half of `A`: their count is `A.card / 2` and `A.card = 2 * (A.card / 2)`. -/
private theorem lac_half_card {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkSymMiddleCase4 A q f) :
    (A.filter fun x => q x < Real.pi).card = A.card / 2 ∧
      A.card = 2 * (A.card / 2) := by
  -- shared proof: `ucf_lac_half_card` (Shared/LacHalfCard, cleanup #5045)
  exact ucf_lac_half_card h.inj h.bounds h.mirror

/-- The rank of `x` among the points of `A` ordered by the angle function `q`: the number of `y ∈ A` with `q y < q x`. -/
noncomputable def lacRank_AsyncManyLinkSymMiddleCase4 (A : Finset P) (q : P → ℝ) (x : P) : ℕ :=
  (A.filter fun y => q y < q x).card

/-- The rank, in a set of `n` mirror-symmetric points, of the point at angle `q` in the quarter determined by `q` when it is the endpoint of minimal depth: `0` for `q ≤ Real.pi / 2`, `n / 2 - 1` for `q ≤ Real.pi`, `n / 2` for `q ≤ 3 * Real.pi / 2`, and `n - 1` otherwise. -/
noncomputable def lacEndRank_AsyncManyLinkSymMiddleCase4 (n : ℕ) (q : ℝ) : ℕ :=
  if q ≤ Real.pi / 2 then 0
  else if q ≤ Real.pi then n / 2 - 1
  else if q ≤ 3 * Real.pi / 2 then n / 2
  else n - 1

/-- If `h : LacAngles A q f`, `hx : x ∈ A`, and `x` has minimal angular depth (`hm : ∀ y ∈ A, lacDepth (q x) ≤ lacDepth (q y)`), then its rank is the quarter endpoint rank `lacEndRank A.card (q x)`. -/
private theorem lac_min_rank {A : Finset P} {q : P → ℝ} {f : P → P} (h : LacAngles_AsyncManyLinkSymMiddleCase4 A q f)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkSymMiddleCase4 (q x) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (q y)) :
    lacRank_AsyncManyLinkSymMiddleCase4 A q x = lacEndRank_AsyncManyLinkSymMiddleCase4 A.card (q x) := by
  -- shared proof: `ucf_lac_min_rank` (Shared/LacMinRank, cleanup #5075)
  exact ucf_lac_min_rank lacDepth_AsyncManyLinkSymMiddleCase4 lacRank_AsyncManyLinkSymMiddleCase4 lacEndRank_AsyncManyLinkSymMiddleCase4 (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) h.inj h.bounds h.mirror hx hm

/-- If `h : LacAngles A q f`, `hn : 2 < A.card`, and `x` has minimal angular depth (`hm`), then that minimal depth is strictly below `Real.pi / 2`: `lacDepth (q x) < Real.pi / 2`. -/
private theorem lac_min_depth_lt {A : Finset P} {q : P → ℝ} {f : P → P}
    (h : LacAngles_AsyncManyLinkSymMiddleCase4 A q f) (hn : 2 < A.card) {x : P}
    (hm : ∀ y ∈ A, lacDepth_AsyncManyLinkSymMiddleCase4 (q x) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (q y)) :
    lacDepth_AsyncManyLinkSymMiddleCase4 (q x) < Real.pi / 2 := by
  -- shared proof: `ucf_lac_min_depth_lt` (Shared/LacMinDepthLt, cleanup #5035)
  exact ucf_lac_min_depth_lt lacDepth_AsyncManyLinkSymMiddleCase4 (fun _ => rfl) h.inj h.bounds hn hm

/-- The angular step between consecutive grid points for a regular `n`-gon, scaled by the index `k`: `2 * (k : ℝ) * Real.pi / n`. -/
noncomputable abbrev lacStep_AsyncManyLinkSymMiddleCase4 (n k : ℕ) : ℝ :=
  ulhsStep n k

/-- The angle of the `k`-th grid point for a regular `n`-gon cut at `Real.pi / n` offset: `Real.pi / n + lacStep n k`. -/
noncomputable abbrev lacGrid_AsyncManyLinkSymMiddleCase4 (n k : ℕ) : ℝ :=
  ulhsGrid n k

private theorem lac_grid_mul (n k : ℕ) :
    lacGrid_AsyncManyLinkSymMiddleCase4 n k = (2 * (k : ℝ) + 1) * (Real.pi / n) := ulhs_grid_mul n k

private theorem lac_grid_bounds {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    Real.pi / n ≤ lacGrid_AsyncManyLinkSymMiddleCase4 n k ∧ lacGrid_AsyncManyLinkSymMiddleCase4 n k ≤ 2 * Real.pi - Real.pi / n := ulhs_grid_bounds hn hk

private theorem lac_grid_depth {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (heven : n = 2 * (n / 2)) : Real.pi / n ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (lacGrid_AsyncManyLinkSymMiddleCase4 n k) := ulhs_grid_depth hn hk heven


private theorem lac_grid_end {n : ℕ} (hn : 5 ≤ n) (heven : n = 2 * (n / 2)) (q : ℝ) :
    ∃ k < n, lacEnd_AsyncManyLinkSymMiddleCase4 q (Real.pi / n) = lacGrid_AsyncManyLinkSymMiddleCase4 n k :=
  -- shared proof: `ucf_lac_grid_end` (Shared/LacGridEndCommon, cleanup #6753)
  ucf_lac_grid_end hn heven q

private theorem lac_end_data (n : ℕ) (q : ℝ) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < Real.pi / 2) :
    lacDepth_AsyncManyLinkSymMiddleCase4 (lacEnd_AsyncManyLinkSymMiddleCase4 q d) = d ∧ lacEndRank_AsyncManyLinkSymMiddleCase4 n (lacEnd_AsyncManyLinkSymMiddleCase4 q d) = lacEndRank_AsyncManyLinkSymMiddleCase4 n q := by
  exact ucf_lac_end_data lacDepth_AsyncManyLinkSymMiddleCase4 lacEnd_AsyncManyLinkSymMiddleCase4 lacEndRank_AsyncManyLinkSymMiddleCase4 (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) n q hd0 hd1

noncomputable abbrev lacPoly_AsyncManyLinkSymMiddleCase4 (c : P) (r φ : ℝ) (n : ℕ) : Finset P :=
  ulhsPoly c r φ n

private theorem lac_poly_angles {c b : P} {r : ℝ} (hr : 0 < r)
    (φ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (h : (∀ z ∈ lacPoly_AsyncManyLinkSymMiddleCase4 c r φ n, cw c b (polyVertex c r φ n j) ≤ cw c b z) ∨
      ∀ k < n, cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkSymMiddleCase4 n k < 2 * Real.pi) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkSymMiddleCase4 c r φ n, cw c b z = u) ↔
      ∃ k < n, u = cw c b (polyVertex c r φ n j) + lacStep_AsyncManyLinkSymMiddleCase4 n k := ulhs_poly_angles hr φ hn j h
private theorem lac_poly_grid {c b : P} {r : ℝ} (hr : 0 < r) (φ : ℝ)
    {n : ℕ} (hn : 0 < n) {f : P → P}
    (h : LacAngles_AsyncManyLinkSymMiddleCase4 (lacPoly_AsyncManyLinkSymMiddleCase4 c r φ n) (cw c b) f) :
    ∀ u : ℝ, (∃ z ∈ lacPoly_AsyncManyLinkSymMiddleCase4 c r φ n, cw c b z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkSymMiddleCase4 n k := by
  have hne : (lacPoly_AsyncManyLinkSymMiddleCase4 c r φ n).Nonempty :=
    (Finset.nonempty_range_iff.2 hn.ne').image _
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (cw c b) hne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
  let p := polyVertex c r φ n j
  have hg := lac_poly_angles (b := b) hr φ hn j (Or.inl hmin)
  have hlast : ∀ z ∈ lacPoly_AsyncManyLinkSymMiddleCase4 c r φ n, cw c b z ≤ cw c b p + lacStep_AsyncManyLinkSymMiddleCase4 n (n - 1) := by
    intro z hz
    obtain ⟨k, hk, he⟩ := (hg _).1 ⟨z, hz, rfl⟩
    rw [he]
    have hkR : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ n - 1 by omega)
    unfold lacStep_AsyncManyLinkSymMiddleCase4 ulhsStep
    gcongr
  obtain ⟨z, hz, hzq⟩ := (hg (cw c b p + lacStep_AsyncManyLinkSymMiddleCase4 n (n - 1))).2 ⟨n - 1, by omega, rfl⟩
  obtain ⟨hfz, hfzq⟩ := h.mirror z hz
  obtain ⟨hfp, hfpq⟩ := h.mirror p hp
  have h₁ := hmin (f z) hfz
  have h₂ := hlast (f p) hfp
  change cw c b p ≤ cw c b (f z) at h₁
  rw [hfzq, hzq] at h₁
  rw [hfpq] at h₂
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : lacStep_AsyncManyLinkSymMiddleCase4 n (n - 1) = 2 * Real.pi - 2 * (Real.pi / n) := by
    unfold lacStep_AsyncManyLinkSymMiddleCase4 ulhsStep
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    field_simp [hnR.ne']
  have hpq : cw c b p = Real.pi / n := by linarith only [h₁, h₂, he]
  intro u
  simpa only [show polyVertex c r φ n j = p from rfl, hpq, lacGrid_AsyncManyLinkSymMiddleCase4, lacStep_AsyncManyLinkSymMiddleCase4, ulhsGrid, ulhsStep] using hg u


private theorem lac_halfstep_symmetry {c : P} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : ℝ) {n : ℕ} (hn : 5 ≤ n)
    (heven : n = 2 * (n / 2)) :
    let B := lacPoly_AsyncManyLinkSymMiddleCase4 c r (a - Real.pi / n) n
    let q := cw c (lacPolar c r a)
    let f := reflect c (lacPolar 0 s a)
    B.image f = B ∧ (∀ t ∈ B, ¬ OnLine c (lacPolar 0 s a) t) ∧
      ∀ u : ℝ, (∃ z ∈ B, q z = u) ↔ ∃ k < n, u = lacGrid_AsyncManyLinkSymMiddleCase4 n k :=
  -- shared proof: `ucf_lac_halfstep_symmetry` (Shared/LacHalfstepSymmetry, cleanup #6548)
  ucf_lac_halfstep_symmetry hr hs a hn heven

private theorem lac_best_end {A B : Finset P} {c : P} {r : ℝ} (hr : 0 < r)
    (a : ℝ) {f : P → P} (hn : 5 ≤ A.card) (hcard : B.card = A.card)
    (hA : LacAngles_AsyncManyLinkSymMiddleCase4 A (cw c (lacPolar c r a)) f)
    (hB : LacAngles_AsyncManyLinkSymMiddleCase4 B (cw c (lacPolar c r a)) f)
    (hnA : ∀ x ∈ A, ‖x - c‖ = r) (hnB : ∀ x ∈ B, ‖x - c‖ = r)
    (hg : ∀ u : ℝ, (∃ z ∈ B, cw c (lacPolar c r a) z = u) ↔
      ∃ k < A.card, u = lacGrid_AsyncManyLinkSymMiddleCase4 A.card k)
    {x : P} (hx : x ∈ A) (hm : ∀ y ∈ A,
      lacDepth_AsyncManyLinkSymMiddleCase4 (cw c (lacPolar c r a) x) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (cw c (lacPolar c r a) y)) :
    let q := cw c (lacPolar c r a)
    ∃ y ∈ B, lacRank_AsyncManyLinkSymMiddleCase4 A q x = lacRank_AsyncManyLinkSymMiddleCase4 B q y ∧
      (∀ t ∈ B, lacDepth_AsyncManyLinkSymMiddleCase4 (q y) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (q t)) ∧
      ∀ t ∈ B, (∀ z ∈ B, lacDepth_AsyncManyLinkSymMiddleCase4 (q t) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (q z)) →
        t = y ∨ dist x y < dist x t := by
  dsimp only
  let q := cw c (lacPolar c r a)
  let n := A.card
  let d := Real.pi / n
  have hn0 : 0 < n := by dsimp [n]; omega
  have heven : n = 2 * (n / 2) := (lac_half_card hA).2
  obtain ⟨hd0, hd1⟩ := ucf_lac_delta_bounds (show 3 ≤ A.card by omega)
  obtain ⟨y, hy, hyq⟩ := (hg (lacEnd_AsyncManyLinkSymMiddleCase4 (q x) d)).2 (lac_grid_end hn heven (q x))
  have hyq' : q y = lacEnd_AsyncManyLinkSymMiddleCase4 (q x) d := hyq
  obtain ⟨hyD, hyR⟩ := lac_end_data n (q x) hd0 hd1
  have hD : lacDepth_AsyncManyLinkSymMiddleCase4 (q y) = d := by rw [hyq', hyD]
  have hym : ∀ t ∈ B, lacDepth_AsyncManyLinkSymMiddleCase4 (q y) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (q t) := by
    intro t ht
    obtain ⟨k, hk, htq⟩ := (hg _).1 ⟨t, ht, rfl⟩
    change q t = lacGrid_AsyncManyLinkSymMiddleCase4 n k at htq
    rw [hD, htq]
    exact lac_grid_depth hn0 hk heven
  have hR : lacRank_AsyncManyLinkSymMiddleCase4 A q x = lacRank_AsyncManyLinkSymMiddleCase4 B q y := by
    calc
      lacRank_AsyncManyLinkSymMiddleCase4 A q x = lacEndRank_AsyncManyLinkSymMiddleCase4 A.card (q x) := lac_min_rank hA hx hm
      _ = lacEndRank_AsyncManyLinkSymMiddleCase4 B.card (q y) :=
        hyR.symm.trans (congrArg₂ lacEndRank_AsyncManyLinkSymMiddleCase4 hcard.symm hyq'.symm)
      _ = lacRank_AsyncManyLinkSymMiddleCase4 B q y := (lac_min_rank hB hy hym).symm
  refine ⟨y, hy, hR, hym, ?_⟩
  intro t ht htm
  by_cases hty : t = y
  · exact Or.inl hty
  · right
    have htD : lacDepth_AsyncManyLinkSymMiddleCase4 (q t) = d := le_antisymm ((htm y hy).trans hD.le)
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
    q x < q y ↔ lacRank_AsyncManyLinkSymMiddleCase4 A q x < lacRank_AsyncManyLinkSymMiddleCase4 A q y := by
  -- shared proof: `ucf_lac_rank_lt` (Shared/LacRankLt, cleanup #5135)
  unfold lacRank_AsyncManyLinkSymMiddleCase4
  exact ucf_lac_rank_lt hx

private theorem lac_rank_inj {A : Finset P} {q : P → ℝ} (hq : Set.InjOn q (A : Set P))
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (he : lacRank_AsyncManyLinkSymMiddleCase4 A q x = lacRank_AsyncManyLinkSymMiddleCase4 A q y) :
    x = y := by
  -- shared proof: `ucf_lac_rank_inj` (Shared/LacRankInj, cleanup #5024)
  exact ucf_lac_rank_inj hq hx hy he

private theorem lac_rank_first {A : Finset P} {c b p : P} (hc : center A = c)
    (hp : ∀ z ∈ A, cw c b p ≤ cw c b z) {x : P} (hx : x ∈ A) :
    lacRank_AsyncManyLinkSymMiddleCase4 A (cw c b) x = (A.filter fun z => cw (center A) p z < cw (center A) p x).card := by
  unfold lacRank_AsyncManyLinkSymMiddleCase4
  exact ucf_lac_rank_first hc hp hx

private theorem lac_sorted_iso {A B : Finset P} {c b : P} (hcA : center A = c)
    (hcB : center B = c) (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B)
    (hcard : B.card = A.card) (hne : A.Nonempty) :
    ∃ g, IsOrderIso A B g ∧ ∀ x ∈ A, lacRank_AsyncManyLinkSymMiddleCase4 B (cw c b) (g x) = lacRank_AsyncManyLinkSymMiddleCase4 A (cw c b) x := by
  obtain ⟨g, hg, hgr⟩ := ucf_lac_sorted_iso hcA hcB hCA hCB hcard hne
    (fun hx hy => acc_iso hCA hCB hcard hx hy) mlg_iso_congr
  refine ⟨g, hg, ?_⟩
  intro x hx
  unfold lacRank_AsyncManyLinkSymMiddleCase4
  exact hgr x hx

/-! ## Ranks of a fixed point -/

/-- On a mirror-symmetric set, a point `e` at clockwise angle `< π` from the cut has rank
`(|X| - #[e, f e]) / 2`. -/
private theorem mlc4_count {X : Finset P} {c b : P} {f : P → P}
    (hX : LacAngles_AsyncManyLinkSymMiddleCase4 X (cw c b) f) {e : P} (he : e ∈ X) (hlt : cw c b e < Real.pi) :
    X.card = 2 * lacRank_AsyncManyLinkSymMiddleCase4 X (cw c b) e +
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
  have hL : lacRank_AsyncManyLinkSymMiddleCase4 X (cw c b) e = (X.filter fun z => cw c b z < cw c b e).card := rfl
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
    (hA : LacAngles_AsyncManyLinkSymMiddleCase4 A (cw c b) f) (hT : LacAngles_AsyncManyLinkSymMiddleCase4 T (cw c b) f) (hg : IsOrderIso A T g)
    (hcA : center A = c) (hcT : center T = c) (hCA : ¬ IsCoRadial A) (hCT : ¬ IsCoRadial T)
    (hcard : T.card = A.card) {e : P} (he : e ∈ A) (hlt : cw c b e < Real.pi)
    (hge : g e = e) (hgf : g (f e) = f e) :
    lacRank_AsyncManyLinkSymMiddleCase4 T (cw c b) e = lacRank_AsyncManyLinkSymMiddleCase4 A (cw c b) e := by
  have heT : e ∈ T := by
    have h := hg.1.mapsTo he
    rw [hge] at h
    exact h
  have h1 := mlc4_count hA he hlt
  have h2 := mlc4_count hT heT hlt
  have h3 := mlg_count_eq hg hCA hCT hcard he (hA.mirror e he).1 hge hgf
  rw [hcA, hcT] at h3
  omega

theorem many_link_symmetric_middle_case4_lf {n : ℕ} (hn : 5 < n) {A B : Finset P}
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
    (hx : ¬ ∃ x ∈ primeSet (manyLinkMiddle A), OnSomeAxis (primeSet (manyLinkMiddle A)) x) :
    let c := center (manyLinkMiddle A)
    let T := primeSet (manyLinkMiddle A)
    let Tg := (Finset.range (manyLinkMiddle A).card).image
      (polyVertex c (radius (manyLinkMiddle A)) φ (manyLinkMiddle A).card)
    ∃ v, IsAxis T v ∧
      Tg.image (reflect c v) = Tg ∧ (∀ t ∈ Tg, ¬ OnLine c v t) ∧
      ∀ x ∈ T, (∀ y ∈ T, lineDist c v x ≤ lineDist c v y) →
        τ' x ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u) ∧
        ∀ t ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u),
          dist x (τ' x) ≤ dist x t := by
  have hAv : IsValid A := h.2.1
  have hsecA : ∀ x ∈ A, OnSEC A x := h.2.2.1
  have hn5 : 5 ≤ A.card := hAv.1
  have hneA : A.Nonempty := Finset.card_pos.1 (by omega)
  have hCA : ¬ IsCoRadial A := hAv.2.1
  have hrA : 0 < radius A := ft_radius_pos hAv
  have hcases := many_link_symmetric_middle_target_cases_lf hn h hm hg hp ha hgo hgf hτ' hcomp
  have haxis : ∀ v, IsAxis A v → center (primeSet (manyLinkMiddle A)) = center A ∧
      IsAxis (primeSet (manyLinkMiddle A)) v :=
    fun v hv => many_link_symmetric_middle_axis_of_lf hn h hm hg hp ha hv
  have hMne : (manyLinkMiddle A).Nonempty := Finset.card_pos.1 (by rw [hm.card_eq]; omega)
  have hPdef : primeSet (manyLinkMiddle A) =
      extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A) := by
    unfold primeSet
    rw [if_pos hm.ready]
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
  dsimp only at hcases ⊢
  rcases hcases with ⟨⟨x, hxA, hxax⟩, hfix⟩ | ⟨hnoA, v, hvA, hTgs, hTgo, hnearA⟩
  · -- case 3 for `A` is impossible
    exfalso
    have hxW : x ∉ stdWalker A := by
      intro hxW
      apply hg.walkers_unsatisfied x hxW
      show foot A x = target A x
      rw [mlg_foot_self hrA (hsecA x hxA), hfix x hxA hxax]
    have hgx : g x = x := hgf x (Finset.mem_sdiff.2 ⟨hxA, hxW⟩)
    have hxT : x ∈ primeSet (manyLinkMiddle A) := by
      have h1 := hgo.1.mapsTo hxA
      rw [hgx] at h1
      exact h1
    obtain ⟨u, hu', hl⟩ := hxax
    obtain ⟨hc, hT⟩ := haxis u hu'
    exact hx ⟨x, hxT, u, hT, by rw [hc]; exact hl⟩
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
  refine ⟨v, hvT, hTgs, hTgo, ?_⟩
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
  have hA : LacAngles_AsyncManyLinkSymMiddleCase4 A q f := lac_circle_angles hr hs a hnA
    (by rw [hvp, ← hcA]; exact hvA.2)
    (fun z hz hline => hnoA ⟨z, hz, v, hvA, by rw [hcA]; rwa [hvp] at hline⟩)
  have hT : LacAngles_AsyncManyLinkSymMiddleCase4 T q f := lac_circle_angles hr hs a hnT
    (by rw [hvp, ← hcT']; exact hvT.2)
    (fun z hz hline => hx ⟨z, hz, v, hvT, by rw [hcT']; rwa [hvp] at hline⟩)
  have hTg : LacAngles_AsyncManyLinkSymMiddleCase4 Tg q f := lac_circle_angles hr hs a hnTg
    (by rw [hvp]; exact hTgs) (by rw [hvp]; exact hTgo)
  have hgrid := lac_poly_grid (b := b) hr φ (by omega : 0 < N) hTg
  -- `target A = τ' ∘ g` preserves ranks from the cut
  obtain ⟨x0, hx0, hx0min⟩ := Finset.exists_min_image A (lineDist c v) hneA
  have hm0 : ∀ z ∈ A, lacDepth_AsyncManyLinkSymMiddleCase4 (q x0) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (q z) := by
    intro z hz
    apply (lac_line_le hr hs (hnA x0 hx0) (hnA z hz) a).1
    rw [hvp]
    exact hx0min z hz
  have hcardTgA : Tg.card = A.card := hcardTg.trans hcardM
  have hgridA : ∀ u : ℝ, (∃ z ∈ Tg, q z = u) ↔ ∃ k < A.card, u = lacGrid_AsyncManyLinkSymMiddleCase4 A.card k := by
    rw [← hcardM]
    exact hgrid
  obtain ⟨y, hy, hyR, hym, hnear⟩ := lac_best_end hr a hn5 hcardTgA hA hTg hnA hnTg hgridA hx0 hm0
  obtain ⟨hgt, hgd⟩ := hnearA x0 hx0 hx0min
  obtain ⟨hgB, hgm⟩ := Finset.mem_filter.1 hgt
  have hgD : ∀ t ∈ Tg, lacDepth_AsyncManyLinkSymMiddleCase4 (q (target A x0)) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (q t) := by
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
  have hR1 : ∀ z ∈ A, lacRank_AsyncManyLinkSymMiddleCase4 Tg q (τ' (g z)) = lacRank_AsyncManyLinkSymMiddleCase4 A q z := by
    intro z hz
    rw [show τ' (g z) = gA z from heq1 z hz]
    exact hgAR z hz
  -- `g` preserves ranks from the cut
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
  have hrk := mlc4_rank_fixed hA hT hgo hcA hcT' hCA hCT hcardTA heA hqe hge hgfe
  obtain ⟨gT, hgT, hgTR⟩ := lac_sorted_iso (b := b) hcA hcT' hCA hCT hcardTA hneA
  have heT : e ∈ T := by
    have h1 := hgo.1.mapsTo heA
    rw [hge] at h1
    exact h1
  have hgTe : gT e = e := lac_rank_inj hT.inj (hgT.1.mapsTo heA) heT ((hgTR e heA).trans hrk.symm)
  have heq2 := ucf_iso_unique hCA hgo hgT heA (hge.trans hgTe.symm)
  have hR2 : ∀ z ∈ A, lacRank_AsyncManyLinkSymMiddleCase4 T q (g z) = lacRank_AsyncManyLinkSymMiddleCase4 A q z := by
    intro z hz
    rw [heq2 z hz]
    exact hgTR z hz
  -- hence `τ'` preserves ranks from the cut
  have hτR : ∀ t ∈ T, lacRank_AsyncManyLinkSymMiddleCase4 Tg q (τ' t) = lacRank_AsyncManyLinkSymMiddleCase4 T q t := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := hgo.1.surjOn ht
    rw [hR1 z hz, hR2 z hz]
  -- the nearest-vertex guard
  have hn5T : 5 ≤ T.card := by omega
  have hcardTgT : Tg.card = T.card := hcardTg.trans hcardTN.symm
  have hgridT : ∀ u : ℝ, (∃ z ∈ Tg, q z = u) ↔ ∃ k < T.card, u = lacGrid_AsyncManyLinkSymMiddleCase4 T.card k := by
    rw [hcardTN]
    exact hgrid
  intro x hxT hxm
  have hmD : ∀ z ∈ T, lacDepth_AsyncManyLinkSymMiddleCase4 (q x) ≤ lacDepth_AsyncManyLinkSymMiddleCase4 (q z) := by
    intro z hz
    apply (lac_line_le hr hs (hnT x hxT) (hnT z hz) a).1
    rw [hvp]
    exact hxm z hz
  obtain ⟨y', hy', hyR', hym', hnear'⟩ :=
    lac_best_end hr a hn5T hcardTgT hT hTg hnT hnTg hgridT hxT hmD
  have hey : τ' x = y' :=
    lac_rank_inj hTg.inj (hτ'.1.mapsTo hxT) hy' ((hτR x hxT).trans hyR')
  rw [hey]
  refine ⟨Finset.mem_filter.2 ⟨hy', ?_⟩, ?_⟩
  · intro t ht
    have h1 := (lac_line_le hr hs (hnTg y' hy') (hnTg t ht) a).2 (hym' t ht)
    simpa only [hvp] using h1
  · intro t ht
    obtain ⟨htB, htm⟩ := Finset.mem_filter.1 ht
    rcases hnear' t htB (fun z hz => (lac_line_le hr hs (hnTg t htB) (hnTg z hz) a).1
      (by rw [hvp]; exact htm z hz)) with he | he
    · rw [he]
    · exact he.le

theorem many_link_symmetric_middle_case4 {n : ℕ} (hn : 5 < n) {A B : Finset P}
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
    (hx : ¬ ∃ x ∈ primeSet (manyLinkMiddle A), OnSomeAxis (primeSet (manyLinkMiddle A)) x) :
    let c := center (manyLinkMiddle A)
    let T := primeSet (manyLinkMiddle A)
    let Tg := (Finset.range (manyLinkMiddle A).card).image
      (polyVertex c (radius (manyLinkMiddle A)) φ (manyLinkMiddle A).card)
    ∃ v, IsAxis T v ∧
      Tg.image (reflect c v) = Tg ∧ (∀ t ∈ Tg, ¬ OnLine c v t) ∧
      ∀ x ∈ T, (∀ y ∈ T, lineDist c v x ≤ lineDist c v y) →
        τ' x ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u) ∧
        ∀ t ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u),
          dist x (τ' x) ≤ dist x t :=
  many_link_symmetric_middle_case4_lf hn h hm hg hp ha hgo hgf hτ' hcomp hx

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
