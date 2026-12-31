module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.Split
public import MobilityMatters.Survey.EvacuationRows.Shared.FirsthitSpec
public import MobilityMatters.Survey.EvacuationRows.Repaired
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TriangleTwoWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TriangleBoundaryManyWireless

@[expose] public section

/-!
# Wireless robots starting on the boundary of the triangle: `y + 3/2` (11 Nov 2026)

[Czyzowicz2015Wireless] Theorems 1 and 3: robots that start together at a point of the boundary of
the unit equilateral triangle at distance `y` from the nearest midpoint of an edge evacuate in time
`y + 3/2`.  The rows of [Georgiou2026Triangle] (`(a+b+c)/2` for every non-obtuse triangle, hub task
389) are STATED ONLY; their equilateral special case is proved in `TriangleEquilateral.lean`.

**The strategy** (`tbs`).  All robots walk straight to the nearest midpoint `m` of an edge
`[u, v]` (time `y`); robot `1` then walks `m → u → w` and every other robot `m → v → w`
(`w` the third vertex), at unit speed.  At the first time `F` some robot is at the exit it
broadcasts, and every robot walks straight to it.  After the split the two walkers are at most
`3/2 − τ` apart at the time `y + τ` (`walkers_close`: `2τ ≤ 3/2 − τ` on the first edge, and
`(1 − σ)|v − u|` on the legs), and every point of the boundary is reached by `τ = 3/2`
(`covered`), so every robot is at the exit by `y + 3/2`.

The claimed time is the strategy's `startBound` at the start (the assembler's field since
11 Nov 2026), `3/2 + y`.
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleBoundarySplit

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Polygons
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.Polyline (clampUnit clampUnit_of_mem)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. Segments and walks -/

/-- If `e` lies on the segment from `a` to `b`, then the walk `go a b` reaches `e` at time `dist a e`, the distance from the starting point `a`. -/
theorem go_of_mem_segment {a b e : E} (h : e ∈ segment ℝ a b) : go a b (dist a e) = e := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := h
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hθ0]
  rcases (dist_nonneg : 0 ≤ dist a b).eq_or_lt with hab | hab
  · have : a = b := dist_eq_zero.mp hab.symm
    subst this
    simp [go]
  · unfold go
    rw [mul_div_assoc, div_self hab.ne', mul_one, clampUnit_of_mem hθ0 hθ1]

/-- A point `e` on the segment from `a` to `b` is no farther from `a` than `b` is: `dist a e ≤ dist a b`. -/
theorem dist_seg {a b e : E} (h : e ∈ segment ℝ a b) : dist a e ≤ dist a b := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := h
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hθ0]
  nlinarith [dist_nonneg (x := a) (y := b)]

/-- When `a` and `b` are at distance `1` and `σ ∈ [0, 1]`, the unit-speed walk `go a b σ` agrees with the affine parametrisation `AffineMap.lineMap a b σ` of the segment from `a` to `b`. -/
theorem go_eq_lineMap {a b : E} (hab : dist a b = 1) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    go a b σ = AffineMap.lineMap a b σ := by
  unfold go
  rw [hab, div_one, clampUnit_of_mem h0 h1]

/-- For `t ≥ 0`, the walker `go a b t` is at distance at most `t` from the starting point `a`, since it moves at unit speed. -/
theorem dist_go_start (a b : E) {t : ℝ} (ht : 0 ≤ t) : dist a (go a b t) ≤ t := by
  have := go_lip a b 0 t
  rw [go_zero, sub_zero, abs_of_nonneg ht] at this
  exact this

/-- A point of `[u, v]` is on one of the halves from the midpoint. -/
theorem mem_halves {u v e : E} (h : e ∈ segment ℝ u v) :
    e ∈ segment ℝ (midpoint ℝ u v) v ∨ e ∈ segment ℝ (midpoint ℝ u v) u := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := h
  rcases le_total (1 / 2) θ with hθ | hθ
  · left
    rw [segment_eq_image_lineMap]
    refine ⟨2 * θ - 1, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]
    module
  · right
    rw [segment_eq_image_lineMap]
    refine ⟨1 - 2 * θ, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]
    module

/-! ## 2. A labelled triangle -/

/-- The unit equilateral triangle with its vertices in the order `u, v, w`. -/
structure Tri where
  u : E
  v : E
  w : E
  huv : dist u v = 1
  hvw : dist v w = 1
  hwu : dist w u = 1
  hu : u ∈ unitTriangle
  hv : v ∈ unitTriangle
  hw : w ∈ unitTriangle
  cover : ∀ e ∈ frontier unitTriangle,
    e ∈ segment ℝ u v ∨ e ∈ segment ℝ v w ∨ e ∈ segment ℝ w u

/-- Each of the three vertices `triangleA`, `triangleB` and `triangleC` of the unit equilateral triangle lies in `unitTriangle`. -/
theorem verts : triangleA ∈ unitTriangle ∧ triangleB ∈ unitTriangle ∧ triangleC ∈ unitTriangle :=
  triangleVertices_mem_unitTriangle

/-- The labelled triangle with `u = triangleA`, `v = triangleB` and `w = triangleC`, with side lengths `1` and frontier covered by its three edges. -/
noncomputable def triAB : Tri :=
  ⟨triangleA, triangleB, triangleC, dist_AB, dist_BC, dist_CA, verts.1, verts.2.1, verts.2.2,
    fun _ he => triangle_frontier_edges he⟩

/-- The labelled triangle with `u = triangleB`, `v = triangleC` and `w = triangleA`, the cyclic permutation of `triAB`, with side lengths `1` and frontier covered by its three edges. -/
noncomputable def triBC : Tri :=
  ⟨triangleB, triangleC, triangleA, dist_BC, dist_CA, dist_AB, verts.2.1, verts.2.2, verts.1,
    fun e he => by
      rcases triangle_frontier_edges he with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)⟩

/-- The labelled triangle with `u = triangleC`, `v = triangleA` and `w = triangleB`, the cyclic permutation of `triBC`, with side lengths `1` and frontier covered by its three edges. -/
noncomputable def triCA : Tri :=
  ⟨triangleC, triangleA, triangleB, dist_CA, dist_AB, dist_BC, verts.2.2, verts.1, verts.2.1,
    fun e he => by
      rcases triangle_frontier_edges he with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h⟩

namespace Tri

variable (T : Tri)

/-- The midpoint of `[u, v]`. -/
noncomputable def m : E := midpoint ℝ T.u T.v

/-- The midpoint `T.m` of `[T.u, T.v]` is at distance `1 / 2` from `T.v`, since `T.huv` gives `dist T.u T.v = 1`. -/
theorem dist_m_v : dist T.m T.v = 1 / 2 := by
  unfold m; rw [dist_midpoint_right, T.huv]; norm_num

/-- The midpoint `T.m` of `[T.u, T.v]` is at distance `1 / 2` from `T.u`, since `T.huv` gives `dist T.u T.v = 1`. -/
theorem dist_m_u : dist T.m T.u = 1 / 2 := by
  unfold m; rw [dist_midpoint_left, T.huv]; norm_num

/-- The midpoint `T.m` of `[T.u, T.v]` lies in `unitTriangle`, by convexity of `unitTriangle` and `T.hu`, `T.hv`. -/
theorem m_mem : T.m ∈ unitTriangle :=
  convex_unitTriangle.midpoint_mem T.hu T.hv

/-- The walker of the side `v`: `m → v → w`. -/
noncomputable def P0 : ℝ → E := glue (1 / 2) (go T.m T.v) (go T.v T.w)

/-- The walker of the side `u`: `m → u → w`. -/
noncomputable def P1 : ℝ → E := glue (1 / 2) (go T.m T.u) (go T.u T.w)

/-- The walker `T.P0`, glued from `go T.m T.v` on `[0, 1 / 2]` and `go T.v T.w` afterwards, is `Lip1`: it moves at unit speed. -/
theorem P0_lip : Lip1 T.P0 :=
  glue_lip (by norm_num) (go_lip1 _ _) (go_lip1 _ _) (by rw [go_zero, go_reach _ _ (by
    rw [T.dist_m_v])])

theorem P1_lip : Lip1 T.P1 :=
  glue_lip (by norm_num) (go_lip1 _ _) (go_lip1 _ _) (by rw [go_zero, go_reach _ _ (by
    rw [T.dist_m_u])])

theorem P0_zero : T.P0 0 = T.m := by unfold P0; rw [glue_before _ _ (by norm_num), go_zero]
theorem P1_zero : T.P1 0 = T.m := by unfold P1; rw [glue_before _ _ (by norm_num), go_zero]

theorem P0_mem (t : ℝ) (ht : 0 ≤ t) : T.P0 t ∈ unitTriangle :=
  glue_mem (fun t _ => go_mem convex_unitTriangle T.m_mem T.hv t)
    (fun t _ => go_mem convex_unitTriangle T.hv T.hw t) t ht

theorem P1_mem (t : ℝ) (ht : 0 ≤ t) : T.P1 t ∈ unitTriangle :=
  glue_mem (fun t _ => go_mem convex_unitTriangle T.m_mem T.hu t)
    (fun t _ => go_mem convex_unitTriangle T.hu T.hw t) t ht

theorem P0_leg {σ : ℝ} (h0 : 0 ≤ σ) : T.P0 (1 / 2 + σ) = go T.v T.w σ := by
  unfold P0
  exact glue_after (by rw [go_zero, go_reach _ _ (by rw [T.dist_m_v])]) h0

theorem P1_leg {σ : ℝ} (h0 : 0 ≤ σ) : T.P1 (1 / 2 + σ) = go T.u T.w σ := by
  unfold P1
  exact glue_after (by rw [go_zero, go_reach _ _ (by rw [T.dist_m_u])]) h0

/-- **The two walkers are close**: at the time `τ ≤ 3/2` after the split they are at most
`3/2 − τ` apart. -/
theorem walkers_close {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 3 / 2) :
    dist (T.P0 τ) (T.P1 τ) ≤ 3 / 2 - τ := by
  rcases le_total τ (1 / 2) with hτ | hτ
  · unfold P0 P1
    rw [glue_before _ _ hτ, glue_before _ _ hτ]
    have a := dist_go_start T.m T.v h0
    have b := dist_go_start T.m T.u h0
    have := dist_triangle (go T.m T.v τ) T.m (go T.m T.u τ)
    rw [dist_comm] at a
    linarith
  · obtain ⟨σ, hσ, rfl⟩ : ∃ σ, 0 ≤ σ ∧ τ = 1 / 2 + σ := ⟨τ - 1 / 2, by linarith, by ring⟩
    rw [T.P0_leg hσ, T.P1_leg hσ, go_eq_lineMap T.hvw hσ (by linarith),
      go_eq_lineMap (by rw [dist_comm]; exact T.hwu) hσ (by linarith)]
    have e : (AffineMap.lineMap T.v T.w σ : E) - AffineMap.lineMap T.u T.w σ =
        (1 - σ) • (T.v - T.u) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      ← dist_eq_norm T.v T.u, dist_comm, T.huv]
    linarith

/-- **Every point of the boundary is reached by a walker** by the time `3/2`. -/
theorem covered {e : E} (he : e ∈ frontier unitTriangle) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ 3 / 2 ∧ (T.P0 τ = e ∨ T.P1 τ = e) := by
  rcases T.cover e he with h | h | h
  · rcases mem_halves h with h' | h'
    · have hd : dist T.m e ≤ 1 / 2 := (dist_seg h').trans_eq T.dist_m_v
      refine ⟨dist T.m e, dist_nonneg, by linarith, Or.inl ?_⟩
      unfold P0; rw [glue_before _ _ hd]; exact go_of_mem_segment h'
    · have hd : dist T.m e ≤ 1 / 2 := (dist_seg h').trans_eq T.dist_m_u
      refine ⟨dist T.m e, dist_nonneg, by linarith, Or.inr ?_⟩
      unfold P1; rw [glue_before _ _ hd]; exact go_of_mem_segment h'
  · have hd : dist T.v e ≤ 1 := (dist_seg h).trans_eq T.hvw
    refine ⟨1 / 2 + dist T.v e, by positivity, by linarith, Or.inl ?_⟩
    rw [T.P0_leg dist_nonneg]; exact go_of_mem_segment h
  · rw [segment_symm] at h
    have hd : dist T.u e ≤ 1 := (dist_seg h).trans_eq (by rw [dist_comm]; exact T.hwu)
    refine ⟨1 / 2 + dist T.u e, by positivity, by linarith, Or.inr ?_⟩
    rw [T.P1_leg dist_nonneg]; exact go_of_mem_segment h

end Tri

/-! ## 3. The nearest midpoint -/

open Classical in
/-- The labelled triangle of the nearest midpoint of an edge. -/
noncomputable def pick (s : E) : Tri :=
  if dist s triAB.m ≤ dist s triBC.m ∧ dist s triAB.m ≤ dist s triCA.m then triAB
  else if dist s triBC.m ≤ dist s triCA.m then triBC else triCA

theorem pick_le (s : E) :
    dist s (pick s).m ≤ dist s triAB.m ∧ dist s (pick s).m ≤ dist s triBC.m ∧
      dist s (pick s).m ≤ dist s triCA.m := by
  unfold pick
  split_ifs with h1 h2
  · exact ⟨le_rfl, h1.1, h1.2⟩
  · refine ⟨?_, le_rfl, h2⟩
    push Not at h1
    by_contra hlt; push Not at hlt
    rcases le_or_gt (dist s triAB.m) (dist s triCA.m) with h | h
    · exact absurd (h1 hlt.le) (not_lt.mpr h)
    · linarith
  · push Not at h1 h2
    refine ⟨?_, h2.le, le_rfl⟩
    by_contra hlt; push Not at hlt
    have := h1 (by linarith)
    linarith

theorem pick_mem (s : E) : (pick s).m = triAB.m ∨ (pick s).m = triBC.m ∨ (pick s).m = triCA.m := by
  unfold pick; split_ifs <;> simp

/-- **The offset of the start is the distance to the picked midpoint.** -/
theorem startOffset_eq {w : SearchInstance} (hD : w.domain = unitTriangle) :
    startOffsetOf w = dist w.start (pick w.start).m := by
  have hCA : triCA.m = midpoint ℝ triangleA triangleC := by
    show midpoint ℝ triangleC triangleA = _; exact midpoint_comm _ _
  unfold startOffsetOf
  simp only [hD, ↓reduceIte]
  set S : Set E := {midpoint ℝ triangleA triangleB, midpoint ℝ triangleB triangleC,
    midpoint ℝ triangleA triangleC} with hS
  have hmemS : (pick w.start).m ∈ S := by
    rcases pick_mem w.start with h | h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [hCA]; exact Or.inr (Or.inr rfl)
  apply le_antisymm (Metric.infDist_le_dist_of_mem hmemS)
  rw [Metric.le_infDist ⟨_, hmemS⟩]
  obtain ⟨h1, h2, h3⟩ := pick_le w.start
  rintro y (rfl | rfl | rfl)
  · exact h1
  · exact h2
  · rw [← hCA]; exact h3

/-! ## 4. The strategy -/

/-- The time to the picked midpoint. -/
noncomputable def xs (s : E) : ℝ := dist s (pick s).m

/-- The exploration of robot `i`: to the midpoint, then `P1` (robot `1`) or `P0`. -/
noncomputable def base (k : ℕ) (s : E) (i : Fin k) : ℝ → E :=
  glue (xs s) (go s (pick s).m) (if i.val = 1 then (pick s).P1 else (pick s).P0)

theorem base_lip (k : ℕ) (s : E) (i : Fin k) : Lip1 (base k s i) := by
  unfold base
  refine glue_lip dist_nonneg (go_lip1 _ _) ?_ ?_
  · split_ifs; exact (pick s).P1_lip; exact (pick s).P0_lip
  · have : go s (pick s).m (xs s) = (pick s).m := go_reach _ _ le_rfl
    rw [this]; split_ifs; exact (pick s).P1_zero; exact (pick s).P0_zero

theorem base_zero (k : ℕ) (s : E) (i : Fin k) : base k s i 0 = s := by
  unfold base; rw [glue_before _ _ (show (0:ℝ) ≤ xs s from dist_nonneg), go_zero]

theorem base_mem (k : ℕ) {s : E} (hs : s ∈ unitTriangle) (i : Fin k) (t : ℝ) (ht : 0 ≤ t) :
    base k s i t ∈ unitTriangle := by
  unfold base
  refine glue_mem (fun t _ => go_mem convex_unitTriangle hs (pick s).m_mem t) ?_ t ht
  intro t ht
  split_ifs; exact (pick s).P1_mem t ht; exact (pick s).P0_mem t ht

theorem base_after (k : ℕ) (s : E) (i : Fin k) {τ : ℝ} (hτ : 0 ≤ τ) :
    base k s i (xs s + τ) = if i.val = 1 then (pick s).P1 τ else (pick s).P0 τ := by
  unfold base
  rw [glue_after _ hτ]
  · split_ifs <;> rfl
  · have : go s (pick s).m (xs s) = (pick s).m := go_reach _ _ le_rfl
    rw [this]; split_ifs; exact (pick s).P1_zero; exact (pick s).P0_zero

/-- The hit times of `e`. -/
def hitSet (k : ℕ) (s e : E) : Set ℝ := {t | 0 ≤ t ∧ ∃ i, base k s i t = e}

/-- The first discovery of `e`. -/
noncomputable def firstHit (k : ℕ) (s e : E) : ℝ := sInf (hitSet k s e)

theorem firstHit_nonneg (k : ℕ) (s e : E) : 0 ≤ firstHit k s e :=
  Real.sInf_nonneg (fun _ ht => ht.1)

theorem firstHit_spec {k : ℕ} {s e : E} (hne : (hitSet k s e).Nonempty) :
    (∃ j, base k s j (firstHit k s e) = e) ∧ ∀ t ∈ hitSet k s e, firstHit k s e ≤ t := by
  exact MobilityMatters.Survey.EvacuationRows.Shared.team_firstHit_spec
    (fun i => (base_lip k s i).speedBounded) hne

/-- **Every boundary point is found by `xs s + 3/2`** (two robots at least). -/
theorem hit_le {k : ℕ} (hk : 2 ≤ k) (s : E) {e : E} (he : e ∈ frontier unitTriangle) :
    (hitSet k s e).Nonempty ∧ firstHit k s e ≤ xs s + 3 / 2 := by
  obtain ⟨τ, hτ0, hτ1, h0 | h1⟩ := (pick s).covered he
  · have hmem : xs s + τ ∈ hitSet k s e := ⟨by unfold xs; positivity, ⟨0, by omega⟩, by
      rw [base_after k s _ hτ0]; simpa using h0⟩
    exact ⟨⟨_, hmem⟩, ((firstHit_spec ⟨_, hmem⟩).2 _ hmem).trans (by linarith)⟩
  · have hmem : xs s + τ ∈ hitSet k s e := ⟨by unfold xs; positivity, ⟨1, by omega⟩, by
      rw [base_after k s _ hτ0]; simpa using h1⟩
    exact ⟨⟨_, hmem⟩, ((firstHit_spec ⟨_, hmem⟩).2 _ hmem).trans (by linarith)⟩

/-- Robot `i` explores until the first discovery of `e`, then walks straight to it. -/
noncomputable def wRun (k : ℕ) (s e : E) (i : Fin k) : ℝ → E :=
  glue (firstHit k s e) (base k s i) (go (base k s i (firstHit k s e)) e)

/-- **Every robot reaches the exit by `xs s + 3/2`.** -/
theorem wRun_reach {k : ℕ} (hk : 2 ≤ k) (s : E) {e : E} (he : e ∈ frontier unitTriangle)
    (i : Fin k) : ∃ t, 0 ≤ t ∧ t ≤ xs s + 3 / 2 ∧ wRun k s e i t = e := by
  obtain ⟨hne, hF⟩ := hit_le hk s he
  obtain ⟨⟨j, hj⟩, -⟩ := firstHit_spec hne
  set F := firstHit k s e with hFdef
  have hF0 := firstHit_nonneg k s e
  refine ⟨F + dist (base k s i F) e, by positivity, ?_, glue_go_reach _ _ _⟩
  rcases le_or_gt F (xs s) with hle | hlt
  · -- found on the common walk: every robot is at the exit
    have hall : ∀ i' : Fin k, base k s i' F = go s (pick s).m F := fun i' => by
      unfold base; rw [glue_before _ _ hle]
    rw [hall i, ← hall j, hj, dist_self]
    linarith
  · obtain ⟨τ, hτ, hFτ⟩ : ∃ τ, 0 < τ ∧ F = xs s + τ := ⟨F - xs s, by linarith, by ring⟩
    have hτ1 : τ ≤ 3 / 2 := by linarith
    have hpos : ∀ i' : Fin k, base k s i' F = (pick s).P0 τ ∨ base k s i' F = (pick s).P1 τ := by
      intro i'
      rw [hFτ, base_after k s i' hτ.le]
      split_ifs; exact Or.inr rfl; exact Or.inl rfl
    have hclose := (pick s).walkers_close hτ.le hτ1
    have hd : dist (base k s i F) e ≤ 3 / 2 - τ := by
      rcases hpos i with hi | hi <;> rcases hpos j with hj' | hj' <;> rw [hi, ← hj, hj']
      · rw [dist_self]; linarith
      · exact hclose
      · rw [dist_comm]; exact hclose
      · rw [dist_self]; linarith
    linarith

/-- **The strategy** of `k` robots, claiming `3/2 + y`. -/
noncomputable def tbs (k : ℕ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => wRun k w.start w.hidden i t
  T := 3 / 2
  startBound := fun s => 3 / 2 + xs s
  reports := fun w i t => if wRun k w.start w.hidden i t = w.hidden then some w.hidden else none

theorem wRun_lip (k : ℕ) (s e : E) (i : Fin k) : Lip1 (wRun k s e i) :=
  glue_lip (firstHit_nonneg k s e) (base_lip k s i) (go_lip1 _ _) (go_zero _ _)

theorem wRun_zero (k : ℕ) (s e : E) (i : Fin k) : wRun k s e i 0 = s := by
  unfold wRun; rw [glue_before _ _ (firstHit_nonneg k s e), base_zero]

/-- The facts of a well-formed instance on the boundary of the triangle. -/
theorem tbFacts {P : Parts} (hd : P.domain = Family.Domain.TriangleBoundary.meaning)
    {w : SearchInstance} (hw : WellFormed P w) :
    w.start ∈ frontier unitTriangle ∧ w.hidden ∈ frontier unitTriangle ∧
      w.domain = unitTriangle ∧ w.hidden ∈ w.exits := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨⟨-, hs, he⟩, hmem, hD⟩ := hdom
  rw [hD] at hs he
  exact ⟨hs, he, hD, hmem⟩

/-- **The strategy is admissible** in a wireless, fault-free variant on the boundary of the
triangle. -/
theorem tbs_admissible {P : Parts} (hd : P.domain = Family.Domain.TriangleBoundary.meaning)
    (hc : P.communication = Model.Communication.Wireless.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    {k : ℕ} (hk : P.robots.ok k) (hk2 : 2 ≤ k)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (tbs k) := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    exact wRun_zero k _ _ i
  · intro w _
    rw [hs]
    exact fun i => (wRun_lip k _ _ i).speedBounded
  · intro w hw r i t ht
    obtain ⟨hst, he, hD, -⟩ := tbFacts hd hw
    rw [hD]
    have hs' : w.start ∈ unitTriangle := isClosed_unitTriangle.frontier_subset hst
    have he' : w.hidden ∈ unitTriangle := isClosed_unitTriangle.frontier_subset he
    exact glue_mem (fun t ht => base_mem k hs' i t ht)
      (fun t _ => go_mem convex_unitTriangle (base_mem k hs' i _ (firstHit_nonneg k _ _)) he' t)
      t ht
  · intro w w' hw hw'
    unfold Compose.CommOk
    rw [hf, hc]
    intro hshape r i s hne
    obtain ⟨-, -, -, -, hstart', -⟩ := hshape
    have hne' : wRun k w.start w.hidden i s ≠ wRun k w'.start w'.hidden i s := hne
    have key : ∀ (v : SearchInstance), WellFormed P v → firstHit k v.start v.hidden < s →
        ∃ j, 0 ≤ firstHit k v.start v.hidden ∧ firstHit k v.start v.hidden ≤ s ∧
          wRun k v.start v.hidden j (firstHit k v.start v.hidden) = v.hidden := by
      intro v hv hlt
      obtain ⟨-, he, -, -⟩ := tbFacts hd hv
      obtain ⟨hne, -⟩ := hit_le hk2 v.start he
      obtain ⟨⟨j, hj⟩, -⟩ := firstHit_spec hne
      refine ⟨j, firstHit_nonneg k _ _, hlt.le, ?_⟩
      unfold wRun
      rw [glue_before _ _ le_rfl, hj]
    by_cases h1 : s ≤ firstHit k w.start w.hidden
    · by_cases h2 : s ≤ firstHit k w'.start w'.hidden
      · exact absurd (by unfold wRun; rw [glue_before _ _ h1, glue_before _ _ h2, hstart']) hne'
      · obtain ⟨j, hF0, hFs, hj⟩ := key w' hw' (lt_of_not_ge h2)
        exact ⟨j, _, hF0, hFs, Or.inr ⟨hFs, _, hF0, le_rfl, hj⟩⟩
    · obtain ⟨j, hF0, hFs, hj⟩ := key w hw (lt_of_not_ge h1)
      exact ⟨j, _, hF0, hFs, Or.inl ⟨hFs, _, hF0, le_rfl, hj⟩⟩
  · intro w _
    rw [hf]
    intro i
    exact reports_reliable (fun _ _ => rfl) i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

/-! ## 5. The rows -/

/-- The goal `all` of `evacuation` has the common start. -/
theorem startOk_of_all {P : Parts} (hg : P.goal = Family.Evacuation.Goal.All.meaning) :
    P.goal.startOk = Goal.commonStart := by
  rw [hg]; rfl

/-- The deterministic algorithms accept a coin-free strategy. -/
theorem coins_of_det {P : Parts} (hr : P.algorithm = Model.Algorithm.Deterministic.meaning) :
    P.algorithm.AdmitsCoinFree := by
  rw [hr]; exact Model.Algorithm.Deterministic.admitsCoinFree

/-- The strategy solves every admitted instance of a wireless triangle-boundary variant. -/
theorem tbs_solves {axes : SearchAxes} {P : Parts}
    (hd : P.domain = Family.Domain.TriangleBoundary.meaning)
    (hc : P.communication = Model.Communication.Wireless.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hg : P.goal = Family.Evacuation.Goal.All.meaning)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning)
    (hr : P.algorithm = Model.Algorithm.Deterministic.meaning) {k : ℕ} (hk : P.robots.ok k)
    (hk2 : 2 ≤ k) (w : (assemble axes evacuationGoal P).World) :
    (assemble axes evacuationGoal P).Solves
      ⟨tbs k, tbs_admissible hd hc hf hs hk hk2 (startOk_of_all hg) (coins_of_det hr)⟩ w := by
  obtain ⟨-, he, -, hmem⟩ := tbFacts hd w.2
  change P.movement.constrain P.domain.closedFence (tbs k) w.1
    (P.goal.within P.algorithm
      (withDeadline (tbs k) (P.goal.deadline P.domain P.speeds (tbs k) w.1)) w.1)
  rw [hmv, hd, hg]
  intro i _
  obtain ⟨t, ht0, htT, ht⟩ := wRun_reach hk2 w.1.start he i
  refine ⟨t, ht0, ?_, w.1.hidden, hmem, ht⟩
  show t ≤ 3 / 2 + xs w.1.start
  linarith

/-- The cost of the strategy, in a triangle-boundary variant whose goal has the measure of
`evacuation`. -/
theorem tbs_cost {axes : SearchAxes} {P : Parts}
    (hd : P.domain = Family.Domain.TriangleBoundary.meaning)
    (hm : P.goal.measure = Family.Evacuation.measure) {k : ℕ}
    (A : (assemble axes evacuationGoal P).Algo) (hA : A.1 = tbs k)
    (w : (assemble axes evacuationGoal P).World) :
    (assemble axes evacuationGoal P).cost A w =
      3 / 2 + (assemble axes evacuationGoal P).realParam .startOffset w := by
  obtain ⟨-, -, hD, -⟩ := tbFacts hd w.2
  show A.1.dist.expect (fun _ => P.goal.measure P.domain P.speeds A.1 w.1) =
    3 / 2 + startOffsetOf w.1
  rw [SearchDistribution.expect_const, startOffset_eq hD]
  have : P.goal.measure P.domain P.speeds A.1 w.1 = A.1.startBound w.1.start := by
    rw [hm, hd]; rfl
  rw [this, hA]
  rfl

/-- The midpoint of `[A, B]` is on the boundary. -/
theorem mAB_frontier : triAB.m ∈ frontier unitTriangle := by
  rw [isClosed_unitTriangle.frontier_eq]
  refine ⟨triAB.m_mem, fun hint => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  have hm1 : triAB.m 1 = 0 := by
    show (midpoint ℝ triangleA triangleB) 1 = 0
    simp [midpoint_eq_smul_add, triangleA, triangleB]
  have hout : triAB.m + !₂[0, -(ε / 2)] ∉ unitTriangle := fun h => by
    have := unitTriangle_subset_above _ h
    simp only [PiLp.add_apply, hm1] at this
    simp at this
    linarith
  apply hout (hball _)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]
  rw [Real.sqrt_sq (by linarith)]
  linarith

/-- **The strategy on every non-obtuse triangle** (hub task 389): `tbs` on the unit equilateral
triangle; on any other triangle the robots stay at the start (the row asks nothing there). -/
noncomputable def tbsG (k : ℕ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => if w.domain = unitTriangle then wRun k w.start w.hidden i t else w.start
  T := 3 / 2
  shapeBound := fun _ s => 3 / 2 + xs s
  reports := fun w i t =>
    if (if w.domain = unitTriangle then wRun k w.start w.hidden i t else w.start) = w.hidden then
      some w.hidden else none

/-- **The strategy is admissible** in a wireless, fault-free variant on the boundary of the
non-obtuse triangles. -/
theorem tbsG_admissible {P : Parts}
    (hd : P.domain = Family.Domain.TriangleBoundaryGeneral.meaning)
    (hc : P.communication = Model.Communication.Wireless.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    {k : ℕ} (hk : P.robots.ok k) (hk2 : 2 ≤ k)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (tbsG k) := by
  have hγ : ∀ {w : SearchInstance}, w.domain = unitTriangle → (tbsG k).γ w = (tbs k).γ w :=
    fun h => by funext r i t; exact if_pos h
  have hγ' : ∀ {w : SearchInstance}, w.domain ≠ unitTriangle →
      ∀ r i t, (tbsG k).γ w r i t = w.start := fun h r i t => if_neg h
  have hfacts : ∀ {w : SearchInstance}, WellFormed P w → w.domain = unitTriangle →
      w.start ∈ frontier unitTriangle ∧ w.hidden ∈ frontier unitTriangle := by
    intro w hw hD
    have hdom := hw.2.2.1
    rw [hd] at hdom
    obtain ⟨⟨-, h1, h2⟩, -⟩ := hdom
    rw [hD] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _
    rw [hstart]
    intro r i
    by_cases h : w.domain = unitTriangle
    · rw [hγ h]; exact wRun_zero k _ _ i
    · exact hγ' h r i 0
  · intro w _
    rw [hs]
    intro i
    by_cases h : w.domain = unitTriangle
    · rw [hγ h]; exact (wRun_lip k _ _ i).speedBounded
    · intro s t _ hst
      rw [hγ' h, hγ' h, dist_self]; linarith
  · intro w hw r i t ht
    by_cases h : w.domain = unitTriangle
    · obtain ⟨hst, he⟩ := hfacts hw h
      rw [hγ h, h]
      have hs' : w.start ∈ unitTriangle := isClosed_unitTriangle.frontier_subset hst
      have he' : w.hidden ∈ unitTriangle := isClosed_unitTriangle.frontier_subset he
      exact glue_mem (fun t ht => base_mem k hs' i t ht)
        (fun t _ => go_mem convex_unitTriangle (base_mem k hs' i _ (firstHit_nonneg k _ _)) he' t)
        t ht
    · rw [hγ' h]
      have hdom := hw.2.2.1
      rw [hd] at hdom
      exact hdom.1.start_mem
  · intro w w' hw hw'
    unfold Compose.CommOk
    rw [hf, hc]
    intro hshape r i s hne
    obtain ⟨-, -, -, hdom', hstart', -⟩ := hshape
    by_cases hD : w.domain = unitTriangle
    · have hD' : w'.domain = unitTriangle := hdom' ▸ hD
      have hne' : wRun k w.start w.hidden i s ≠ wRun k w'.start w'.hidden i s := by
        rw [hγ hD, hγ hD'] at hne; exact hne
      have key : ∀ (v : SearchInstance), WellFormed P v → v.domain = unitTriangle →
          firstHit k v.start v.hidden < s →
          ∃ j, 0 ≤ firstHit k v.start v.hidden ∧ firstHit k v.start v.hidden ≤ s ∧
            (tbsG k).γ v r j (firstHit k v.start v.hidden) = v.hidden := by
        intro v hv hvD hlt
        obtain ⟨hne, -⟩ := hit_le hk2 v.start (hfacts hv hvD).2
        obtain ⟨⟨j, hj⟩, -⟩ := firstHit_spec hne
        refine ⟨j, firstHit_nonneg k _ _, hlt.le, ?_⟩
        rw [hγ hvD]
        show wRun k v.start v.hidden j _ = _
        unfold wRun
        rw [glue_before _ _ le_rfl, hj]
      by_cases h1 : s ≤ firstHit k w.start w.hidden
      · by_cases h2 : s ≤ firstHit k w'.start w'.hidden
        · exact absurd (by unfold wRun; rw [glue_before _ _ h1, glue_before _ _ h2, hstart']) hne'
        · obtain ⟨j, hF0, hFs, hj⟩ := key w' hw' hD' (lt_of_not_ge h2)
          exact ⟨j, _, hF0, hFs, Or.inr ⟨hFs, _, hF0, le_rfl, hj⟩⟩
      · obtain ⟨j, hF0, hFs, hj⟩ := key w hw hD (lt_of_not_ge h1)
        exact ⟨j, _, hF0, hFs, Or.inl ⟨hFs, _, hF0, le_rfl, hj⟩⟩
    · exact absurd (by rw [hγ' hD, hγ' (hdom' ▸ hD), hstart']) hne
  · intro w _
    rw [hf]
    intro i
    exact reports_reliable (fun _ _ => rfl) i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

/-- **[Czyzowicz2015Wireless] Theorem 1, `triangle-two-wireless`** — `y + 3/2` on the unit
equilateral triangle (the sides `1, 1, 1` of the model's non-obtuse triangles), exactly as
generated. -/
theorem obligation_Czyzowicz2015Wireless_triangle_two_wireless_0 :
    Claims.evacuation.obligation_Czyzowicz2015Wireless_triangle_two_wireless_0
      Models.model_triangle_two_wireless Models.model_triangle_two_wireless_assumptions := by
  have hk : Models.parts_triangle_two_wireless.robots.ok 2 := (rfl : 2 = 2)
  let A : Models.model_triangle_two_wireless.Algo :=
    ⟨tbsG 2, tbsG_admissible (P := Models.parts_triangle_two_wireless) rfl rfl rfl rfl hk le_rfl rfl
      Model.Algorithm.Deterministic.admitsCoinFree⟩
  have hwf : WellFormed Models.parts_triangle_two_wireless (instanceOf .triangleBoundary .one 2) :=
    wellFormed_instanceOf Models.parts_triangle_two_wireless .triangleBoundary .one 2 hk
      (by norm_num) (exitsOne_ok_instanceOf _ _ _)
      (Family.Domain.TriangleBoundaryGeneral.ok_of_triangleBoundary (Repaired.tb_ok_instanceOf 2))
      trivial (fun h => nomatch h)
  refine ⟨A, trivial, trivial, trivial, ⟨⟨_, hwf⟩, rfl, ?_⟩, fun w _ hD => ?_⟩
  · show (triSides unitTriangle).1 = 1 ∧ (triSides unitTriangle).2.1 = 1 ∧
      (triSides unitTriangle).2.2 = 1
    rw [triSides_unitTriangle]
    exact ⟨rfl, rfl, rfl⟩
  · have hsides : triSides w.1.domain = (1, 1, 1) := Prod.ext hD.1 (Prod.ext hD.2.1 hD.2.2)
    obtain ⟨⟨-, -, he⟩, hmem, hdom⟩ :=
      (Family.Domain.TriangleBoundaryGeneral.ok_iff_of_unit w.1).2 ⟨w.2.2.2.1, hsides⟩
    rw [hdom] at he
    constructor
    · intro i _
      obtain ⟨t, ht0, htT, ht⟩ := wRun_reach le_rfl w.1.start he i
      refine ⟨t, ht0, ?_, w.1.hidden, hmem, (if_pos hdom).trans ht⟩
      show t ≤ 3 / 2 + xs w.1.start
      linarith
    · show A.1.dist.expect (fun _ => 3 / 2 + xs w.1.start) ≤ 3 / 2 + startOffsetOf w.1
      rw [SearchDistribution.expect_const, startOffset_eq hdom]
      exact le_rfl


/-- **[Czyzowicz2015Wireless] Theorems 1 and 3, `triangle-boundary-many-wireless`** —
`y + 3/2` for every team `k ≥ 2`, exactly as generated. -/
theorem obligation_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0 :
    Claims.evacuation.obligation_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0
      Models.model_triangle_boundary_many_wireless
      Models.model_triangle_boundary_many_wireless_assumptions := by
  intro k hk2
  have hk : Models.parts_triangle_boundary_many_wireless.robots.ok k := by
    show Problems.RobotsAny k
    simp [Problems.RobotsAny]; omega
  let A : Models.model_triangle_boundary_many_wireless.Algo :=
    ⟨tbs k, tbs_admissible (P := Models.parts_triangle_boundary_many_wireless) rfl rfl rfl rfl hk hk2
      rfl Model.Algorithm.Deterministic.admitsCoinFree⟩
  obtain ⟨w0, hw0⟩ := admits_instanceOf_one _ _ A .triangleBoundary hk (show 1 ≤ k by omega) rfl
    (Repaired.tb_ok_instanceOf _) trivial (fun h => nomatch h)
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w0, hw0, trivial⟩, fun w _ _ =>
    ⟨tbs_solves (P := Models.parts_triangle_boundary_many_wireless) rfl rfl rfl rfl rfl rfl rfl hk hk2 w,
      le_of_eq (tbs_cost (P := Models.parts_triangle_boundary_many_wireless) rfl rfl A rfl w)⟩⟩

/-! ## 6. The lower bound `x + 3/2` (Theorem 1, any team)

The start `s` is on an edge `[u, v]` of the triangle; let `x' = |s − m|` for its midpoint `m`
(so `x' ≥ x`, the offset).  The far end `a` of the edge is at `1/2 + x'` from `s`, and so is
at least the opposite vertex `b` (`|s − b|² = 1 − θ + θ²` for `s = (1−θ)u + θv`).  Whichever of
`a, b` the team discovers first (the wireless adversary `corner_adversary`), the exit is put
at the other one: the deadline is at least `1/2 + x' + 1`. -/

/-- **The distance to the opposite vertex** of a point of an edge. -/
theorem dist_lineMap_opp_sq (T : Tri) (θ : ℝ) :
    dist (AffineMap.lineMap T.u T.v θ : E) T.w ^ 2 = 1 - θ + θ ^ 2 := by
  set a : E := T.u - T.w
  set b : E := T.v - T.w
  have ha : ‖a‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact T.hwu
  have hb : ‖b‖ = 1 := by rw [← dist_eq_norm]; exact T.hvw
  have hab : ‖a - b‖ = 1 := by
    rw [show a - b = T.u - T.v by simp [a, b], ← dist_eq_norm]; exact T.huv
  have hinner : inner ℝ a b = 1 / 2 := by
    have := norm_sub_sq_real a b
    rw [ha, hb, hab] at this
    linarith
  have e : (AffineMap.lineMap T.u T.v θ : E) - T.w = (1 - θ) • a + θ • b := by
    simp only [AffineMap.lineMap_apply_module, a, b]
    module
  rw [dist_eq_norm, e, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, hinner, ha, hb, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- **Two vertices far from a point of an edge**, one apart. -/
theorem edge_far (T : Tri) {s : E} (hs : s ∈ segment ℝ T.u T.v) :
    ∃ a : E, (a = T.u ∨ a = T.v) ∧ 1 / 2 + dist s T.m ≤ dist s a ∧
      1 / 2 + dist s T.m ≤ dist s T.w ∧ dist a T.w = 1 := by
  rw [segment_eq_image_lineMap] at hs
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hs
  have hm : dist (AffineMap.lineMap T.u T.v θ : E) T.m = |θ - 1 / 2| := by
    have : T.m = AffineMap.lineMap T.u T.v (1 / 2 : ℝ) := by
      simp [Tri.m, midpoint, invOf_eq_inv]
    rw [this, dist_lineMap_lineMap, T.huv, mul_one, Real.dist_eq]
  have hw := dist_lineMap_opp_sq T θ
  have hw0 := dist_nonneg (x := (AffineMap.lineMap T.u T.v θ : E)) (y := T.w)
  rw [hm]
  rcases le_total θ (1 / 2) with h | h
  · refine ⟨T.v, Or.inr rfl, ?_, ?_, T.hvw⟩
    · rw [dist_lineMap_right, T.huv, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (show (0:ℝ) ≤ 1 - θ by linarith),
        abs_of_nonpos (show θ - 1 / 2 ≤ 0 by linarith)]
      linarith
    · rw [abs_of_nonpos (show θ - 1 / 2 ≤ 0 by linarith)]
      nlinarith
  · refine ⟨T.u, Or.inl rfl, ?_, ?_, by rw [dist_comm]; exact T.hwu⟩
    · rw [dist_lineMap_left, T.huv, mul_one, Real.norm_eq_abs, abs_of_nonneg hθ0,
        abs_of_nonneg (show (0:ℝ) ≤ θ - 1 / 2 by linarith)]
      linarith
    · rw [abs_of_nonneg (show (0:ℝ) ≤ θ - 1 / 2 by linarith)]
      nlinarith

/-- The vertices of the three labelled triangles are on the boundary. -/
theorem tri_verts_frontier {T : Tri} (hT : T = triAB ∨ T = triBC ∨ T = triCA) :
    T.u ∈ frontier unitTriangle ∧ T.v ∈ frontier unitTriangle ∧ T.w ∈ frontier unitTriangle := by
  obtain ⟨hA, hB, hC⟩ := triangleVertex_mem_frontier
  rcases hT with rfl | rfl | rfl
  · exact ⟨hA, hB, hC⟩
  · exact ⟨hB, hC, hA⟩
  · exact ⟨hC, hA, hB⟩

/-- A point of the boundary is on an edge of one of the three labelled triangles. -/
theorem frontier_tri {s : E} (hs : s ∈ frontier unitTriangle) :
    ∃ T : Tri, (T = triAB ∨ T = triBC ∨ T = triCA) ∧ s ∈ segment ℝ T.u T.v := by
  rcases triangle_frontier_edges hs with h | h | h
  · exact ⟨triAB, Or.inl rfl, h⟩
  · exact ⟨triBC, Or.inr (Or.inl rfl), h⟩
  · exact ⟨triCA, Or.inr (Or.inr rfl), h⟩

/-- The instance `w` with its exit moved to `z`. -/
noncomputable def moved (w : SearchInstance) (z : E) : SearchInstance :=
  { w with hidden := z, exits := {z} }

/-- **The lower bound on the deadline**: every algorithm of a wireless, fault-free
triangle-boundary variant that solves its admitted instances has `startBound s ≥ x + 3/2` at
every admitted start, for every team. -/
theorem lower_startBound {axes : SearchAxes} {P : Parts}
    (hd : P.domain = Family.Domain.TriangleBoundary.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hg : P.goal = Family.Evacuation.Goal.All.meaning) (he : P.exits = Family.Exits.One.meaning)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning) (hb : P.budget = 0)
    (hpos : P.robots.Positive) (alg : (assemble axes evacuationGoal P).Algo)
    (hsol : ∀ w : (assemble axes evacuationGoal P).World, (assemble axes evacuationGoal P).admits alg w →
      (assemble axes evacuationGoal P).Solves alg w)
    (w₀ : (assemble axes evacuationGoal P).World) (hw₀ : (assemble axes evacuationGoal P).admits alg w₀) :
    3 / 2 + startOffsetOf w₀.1 ≤ alg.1.startBound w₀.1.start := by
  have hadm : Admissible P alg.1 := alg.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadm
  rw [startOk_of_all hg] at hstart
  rw [hs] at hspeed
  have hwf₀ : WellFormed P w₀.1 := w₀.2
  obtain ⟨hst, -, hD, -⟩ := tbFacts hd hwf₀
  obtain ⟨T, hT, hseg⟩ := frontier_tri hst
  obtain ⟨a, ha, hρa, hρb, hab⟩ := edge_far T hseg
  obtain ⟨hu, hv, hw⟩ := tri_verts_frontier hT
  have haF : a ∈ frontier unitTriangle := by rcases ha with rfl | rfl; exact hu; exact hv
  have hx : startOffsetOf w₀.1 ≤ dist w₀.1.start T.m := by
    rw [startOffset_eq hD]
    obtain ⟨h1, h2, h3⟩ := pick_le w₀.1.start
    rcases hT with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hfaulty : w₀.1.faulty = ∅ :=
    Finset.card_eq_zero.mp (Nat.le_zero.mp (hwf₀.card_faulty.trans_eq hb))
  let v : Fin 2 → E := ![a, T.w]
  have hvF : ∀ i, v i ∈ frontier unitTriangle := by
    intro i; fin_cases i
    · exact haF
    · exact hw
  have hwf : ∀ i, WellFormed P (moved w₀.1 (v i)) := by
    intro i
    obtain ⟨h1, -, hdom, h4, h5, h6, h7, -⟩ := hwf₀
    rw [hd] at hdom
    obtain ⟨⟨hshape, hs, -⟩, -, hD'⟩ := hdom
    refine ⟨h1, ?_, ?_, h4, h5, h6, h7, ?_⟩
    · rw [he]; show ({v i} : Finset E).card = 1; simp
    · rw [hd]
      refine ⟨⟨hshape, hs, ?_⟩, Finset.mem_singleton_self _, hD'⟩
      show v i ∈ frontier w₀.1.domain
      rw [hD']; exact hvF i
    · rw [hg]; exact fun h => nomatch h
  let inst : Fin 2 → (assemble axes evacuationGoal P).World :=
    fun i => ⟨moved w₀.1 (v i), hwf i⟩
  let run : Fin 2 → Fin alg.1.k → ℝ → E := fun i => alg.1.γ (inst i).1 alg.1.coins
  have hk1 : 0 < alg.1.k := hpos _ hk
  obtain ⟨a₀, -, hbound⟩ := corner_adversary (k := alg.1.k) hk1 Finset.univ
    Finset.univ_nonempty v w₀.1.start (ρ := 1 / 2 + dist w₀.1.start T.m)
    (T := alg.1.startBound w₀.1.start) (by positivity) run
    (fun i _ j => hstart _ (hwf i) _ j)
    (fun i _ j => hspeed _ (hwf i) j)
    (fun i _ => by fin_cases i; exact hρa; exact hρb)
    (by
      intro i _ j _ s hs0 hni hnj r
      by_contra hne
      obtain ⟨l, u, hu0, hus, hfound⟩ :=
        CommOk.found_of_none hf (hcomm _ _ (hwf i) (hwf j)) (by simp [SameShape, moved])
          alg.1.coins r s hne
      rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
      · exact hni l s' hs'0 (by linarith) hs'
      · exact hnj l s' hs'0 (by linarith) hs')
    (by
      intro i _ r
      have h0 := hsol (inst i) hw₀
      change P.movement.constrain P.domain.closedFence alg.1 (moved w₀.1 (v i))
        (P.goal.within P.algorithm (withDeadline alg.1
          (P.goal.deadline P.domain P.speeds alg.1 (moved w₀.1 (v i)))) (moved w₀.1 (v i))) at h0
      rw [hmv, hd, hg] at h0
      have h : ∀ r : Fin alg.1.k, r.val ∉ (moved w₀.1 (v i)).faulty →
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ alg.1.startBound w₀.1.start ∧
            ∃ e ∈ (moved w₀.1 (v i)).exits, alg.1.γ (moved w₀.1 (v i)) alg.1.coins r t = e :=
        h0
      obtain ⟨t, ht0, htT, e, he, het⟩ := h r (by simp [moved, hfaulty])
      have : e = v i := by simpa [moved] using he
      exact ⟨t, ht0, htT, het.trans this⟩)
  have hfin : 1 ≤ dist (v a₀) (v (1 - a₀)) := by
    fin_cases a₀
    · simp [v, hab]
    · simp [v, dist_comm, hab]
  have := hbound (1 - a₀) (Finset.mem_univ _)
  linarith

/-- The cost of an algorithm of `triangle-boundary-many-wireless` is its deadline at the start. -/
theorem cost_eq (alg : Models.model_triangle_boundary_many_wireless.Algo) (w : Models.model_triangle_boundary_many_wireless.World) :
    Models.model_triangle_boundary_many_wireless.cost alg w = alg.1.startBound w.1.start := by
  show alg.1.dist.expect (fun _ => measureOf Models.parts_triangle_boundary_many_wireless alg.1 w.1) = _
  rw [SearchDistribution.expect_const]
  rfl

/-- **[Czyzowicz2015Wireless] Theorems 1 and 3 (lower bound),
`triangle-boundary-many-wireless`** — `x + 3/2` for every team, exactly as generated. -/
theorem obligation_lb_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0
      Models.model_triangle_boundary_many_wireless Models.model_triangle_boundary_many_wireless_assumptions := by
  intro alg hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have h1 := lower_startBound (P := Models.parts_triangle_boundary_many_wireless)
    rfl rfl rfl rfl rfl rfl rfl (fun k (hk : Problems.RobotsAny k) => hk) alg hsol w₀ hw₀
  have h2 := cost_eq alg w₀
  rw [h2]
  show 3 / 2 + startOffsetOf w₀.1 - ε ≤ _
  linarith

/-- **The optimality row of `triangle-boundary-many-wireless`**: `x + 3/2` is tight for every
team `k ≥ 2`. -/
theorem obligation_optimal_time_triangle_boundary_many_wireless :
    Claims.evacuation.obligation_optimal_time_triangle_boundary_many_wireless
      Models.model_triangle_boundary_many_wireless Models.model_triangle_boundary_many_wireless_assumptions :=
  ⟨obligation_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0,
    obligation_lb_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0⟩

#print axioms obligation_Czyzowicz2015Wireless_triangle_two_wireless_0
#print axioms obligation_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0
#print axioms obligation_lb_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0
#print axioms obligation_optimal_time_triangle_boundary_many_wireless

end MobilityMatters.Survey.EvacuationRows.TriangleBoundarySplit
