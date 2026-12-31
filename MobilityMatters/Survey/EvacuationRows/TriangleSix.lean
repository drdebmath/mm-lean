module

public import MobilityMatters.Survey.EvacuationRows.Broadcast

@[expose] public section

/-!
# Six wireless explorers evacuate the triangle in the optimal time `1 + √3/3`

[Bagheri2019Triangles] Theorem 5.2 (and [Czyzowicz2015Wireless], where six robots with
unlimited range reach the lower bound): every vertex of the unit equilateral triangle is
reached by two robots at the time `ρ = √3/3` (the distance from the centroid), and the two
explore the two sides at that vertex, each up to the midpoint.  A robot that finds the exit
broadcasts it, and every robot walks straight to it.

**The deadline** (`explorers_close`).  At the time `ρ + t`, `0 ≤ t ≤ 1/2`, the six explorers
are at the points `lineMap V W t` (`V` a vertex, `W` another), and any two of them are within
`1 - t` of each other: with `A = |V - V'|²`, `B = |W - W'|²`, `C = |V - W'|²`, `D = |V' - W|²`
(each `0` or `1`),
`|lineMap V W t - lineMap V' W' t|² = (1-t)²A + t²B + t(1-t)(C + D - 2)` (`lineMap_dist_sq`),
and the three cases `V = V'`, `C + D ≤ 1`, and `C = D = 1` (then `W = W'`, the third vertex)
give at most `(1-t)²` for `t ≤ 1/2`.  An exit at the distance `t ≤ 1/2` from its nearest vertex
is passed by an explorer at the time `ρ + t`, so every robot reaches it by
`ρ + t + (1 - t) = 1 + √3/3` (`Broadcast.Explore.wRun_reach_of`).

A team of `k ≥ 6` robots runs the explorer `i mod 6` (the extra robots duplicate explorers),
so the bound holds for every `k ≥ 6`, in particular for the survey's `k ≥ 8`; with the lower
bound of `Polygons.lean` it makes `optimal_time_triangle_many_wireless` an equality.
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleSix

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationRows.Polyline
open MobilityMatters.Survey.EvacuationRows.Polygons
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.Broadcast

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The geometry of two explorers -/

/-- The squared distance of two points moving on two segments at the same parameter. -/
theorem lineMap_dist_sq (V W V' W' : E) (t : ℝ) :
    dist (AffineMap.lineMap V W t) (AffineMap.lineMap V' W' t) ^ 2 =
      (1 - t) ^ 2 * dist V V' ^ 2 + t ^ 2 * dist W W' ^ 2 +
        t * (1 - t) * (dist V W' ^ 2 + dist V' W ^ 2 - dist V W ^ 2 - dist V' W' ^ 2) := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
    AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `0` for equal vertices, `1` otherwise. -/
def δ (a b : Fin 3) : ℕ := if a = b then 0 else 1

/-- The squared distance between the vertices `triV a` and `triV b` is `(δ a b : ℝ)`: `0` when `a = b`, and `1` when `a ≠ b`, since distinct vertices of the unit triangle are at distance `1`. -/
theorem triV_dist_sq (a b : Fin 3) : dist (triV a) (triV b) ^ 2 = (δ a b : ℝ) := by
  unfold δ
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, triV_dist a b h]; norm_num

/-- The three cases of two pairs of distinct vertices of a triangle. -/
theorem vertex_cases : ∀ a b a' b' : Fin 3, a ≠ b → a' ≠ b' →
    (δ a a' = 0 ∧ δ a b' = 1 ∧ δ a' b = 1) ∨ (δ a a' = 1 ∧ δ a b' + δ a' b ≤ 1) ∨
      (δ a a' = 1 ∧ δ b b' = 0 ∧ δ a b' = 1 ∧ δ a' b = 1) := by
  unfold δ; decide

/-- The value of `δ a b`, cast to `ℝ`, is at most `1`: by definition `δ a b` is `0` if `a = b` and `1` otherwise. -/
theorem δ_le_one (a b : Fin 3) : (δ a b : ℝ) ≤ 1 := by
  unfold δ; split_ifs <;> norm_num

/-- The value of `δ a b`, cast to `ℝ`, is nonnegative, since `δ a b` is a natural number (`0` if `a = b`, `1` otherwise). -/
theorem δ_nonneg (a b : Fin 3) : (0 : ℝ) ≤ δ a b := Nat.cast_nonneg _

/-- If `a ≠ b`, then `(δ a b : ℝ) = 1`: distinct vertices take the `else` branch of the definition of `δ`. -/
theorem δ_ne {a b : Fin 3} (h : a ≠ b) : (δ a b : ℝ) = 1 := by
  unfold δ; rw [if_neg h]; norm_num

/-- **Two explorers are within `1 - t`** at the parameter `t ≤ 1/2`. -/
theorem explorers_close (a b a' b' : Fin 3) (hab : a ≠ b) (hab' : a' ≠ b') {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    dist (AffineMap.lineMap (triV a) (triV b) t) (AffineMap.lineMap (triV a') (triV b') t) ≤
      1 - t := by
  have hsq := lineMap_dist_sq (triV a) (triV b) (triV a') (triV b') t
  simp only [triV_dist_sq, δ_ne hab, δ_ne hab'] at hsq
  set d := dist (AffineMap.lineMap (triV a) (triV b) t) (AffineMap.lineMap (triV a') (triV b') t)
  have hd : 0 ≤ d := dist_nonneg
  have hB0 := δ_nonneg b b'
  have hB1 := δ_le_one b b'
  have hC0 := δ_nonneg a b'
  have hD0 := δ_nonneg a' b
  have ht : 0 ≤ t * (1 - t) := mul_nonneg h0 (by linarith)
  have hsq' : d ^ 2 ≤ (1 - t) ^ 2 := by
    rcases vertex_cases a b a' b' hab hab' with ⟨hA, hC, hD⟩ | ⟨hA, hCD⟩ | ⟨hA, hB, hC, hD⟩
    · have hA' : (δ a a' : ℝ) = 0 := by exact_mod_cast hA
      have hC' : (δ a b' : ℝ) = 1 := by exact_mod_cast hC
      have hD' : (δ a' b : ℝ) = 1 := by exact_mod_cast hD
      rw [hA', hC', hD'] at hsq
      nlinarith [mul_le_mul_of_nonneg_left hB1 (sq_nonneg t)]
    · have hA' : (δ a a' : ℝ) = 1 := by exact_mod_cast hA
      have hCD' : (δ a b' : ℝ) + δ a' b ≤ 1 := by exact_mod_cast hCD
      rw [hA'] at hsq
      nlinarith [mul_le_mul_of_nonneg_left hB1 (sq_nonneg t),
        mul_le_mul_of_nonneg_left hCD' ht]
    · have hA' : (δ a a' : ℝ) = 1 := by exact_mod_cast hA
      have hB' : (δ b b' : ℝ) = 0 := by exact_mod_cast hB
      have hC' : (δ a b' : ℝ) = 1 := by exact_mod_cast hC
      have hD' : (δ a' b : ℝ) = 1 := by exact_mod_cast hD
      rw [hA', hB', hC', hD'] at hsq
      nlinarith
  by_contra h
  push_neg at h
  nlinarith

/-! ## Every exit is near a vertex -/

theorem triV_mem (a : Fin 3) : triV a ∈ unitTriangle := by
  obtain ⟨hA, hB, hC⟩ := triangleVertices_mem_unitTriangle
  fin_cases a
  · exact hA
  · exact hB
  · exact hC

/-- Every point `x` of the segment from `triV a` to `triV b`, with `hab : a ≠ b`, is `AffineMap.lineMap (triV a') (triV b') t` for some distinct vertices `a' ≠ b'` and some parameter `t` with `0 ≤ t ≤ 1 / 2`: take `(a, b)` when the segment parameter is at most `1 / 2`, and the reversed pair `(b, a)` with parameter `1 - s` otherwise. -/
theorem seg_cover {a b : Fin 3} (hab : a ≠ b) {x : E}
    (hx : x ∈ segment ℝ (triV a) (triV b)) :
    ∃ a' b' : Fin 3, a' ≠ b' ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 2 ∧
      x = AffineMap.lineMap (triV a') (triV b') t := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx
  by_cases hs : s ≤ 1 / 2
  · exact ⟨a, b, hab, s, hs0, hs, rfl⟩
  · refine ⟨b, a, fun h => hab h.symm, 1 - s, by linarith, by linarith, ?_⟩
    rw [AffineMap.lineMap_apply_one_sub]

/-- **Every point of the boundary is at the parameter `t ≤ 1/2` of a side, from a vertex.** -/
theorem frontier_near_vertex {x : E} (hx : x ∈ frontier unitTriangle) :
    ∃ a b : Fin 3, a ≠ b ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 2 ∧
      x = AffineMap.lineMap (triV a) (triV b) t := by
  rcases triangle_frontier_edges hx with h | h | h
  · exact seg_cover (a := 0) (b := 1) (by decide) h
  · exact seg_cover (a := 1) (b := 2) (by decide) h
  · exact seg_cover (a := 2) (b := 0) (by decide) h

/-! ## The six explorers -/

/-- The vertex explorer `e` goes to. -/
def vtx : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

/-- The vertex explorer `e` walks towards. -/
def nbr : Fin 6 → Fin 3 := ![1, 2, 2, 0, 0, 1]

/-- For every explorer `e`, its start vertex `vtx e` differs from the vertex `nbr e` it walks towards, so each explorer walks along a genuine side of the triangle. -/
theorem vtx_ne_nbr : ∀ e, vtx e ≠ nbr e := by decide

/-- Every ordered pair of distinct vertices `a ≠ b` occurs as `(vtx e, nbr e)` for some explorer `e`: the six explorers cover the six directed sides of the triangle. -/
theorem pair_explorer : ∀ a b : Fin 3, a ≠ b → ∃ e, vtx e = a ∧ nbr e = b := by decide

/-- The centroid `triangleCentroid` is at distance `Real.sqrt 3 / 3` from every vertex `triV a`, for each of the three vertices. -/
theorem dist_centroid_triV (a : Fin 3) : dist triangleCentroid (triV a) = Real.sqrt 3 / 3 := by
  fin_cases a
  · exact dist_GA
  · exact dist_GB
  · exact dist_GC

/-- **Explorer `e`**: to its vertex (time `√3/3`), then along a side. -/
noncomputable def explorer (e : Fin 6) : ℝ → E :=
  glue (Real.sqrt 3 / 3) (go triangleCentroid (triV (vtx e))) (go (triV (vtx e)) (triV (nbr e)))

/-- The two legs of `explorer e` meet at the junction: the side walk `go (triV (vtx e)) (triV (nbr e))` at time `0` is at `triV (vtx e)`, where the centroid walk `go triangleCentroid (triV (vtx e))` has arrived by time `Real.sqrt 3 / 3` (the distance `dist_centroid_triV`). -/
theorem explorer_join (e : Fin 6) :
    go (triV (vtx e)) (triV (nbr e)) 0 = go triangleCentroid (triV (vtx e)) (Real.sqrt 3 / 3) := by
  rw [go_zero, go_reach _ _ (dist_centroid_triV _).le]

/-- Explorer `e` starts at time `0` at `triangleCentroid`: before the junction time `Real.sqrt 3 / 3`, `explorer e` follows the centroid walk, which starts at its first endpoint. -/
theorem explorer_zero (e : Fin 6) : explorer e 0 = triangleCentroid := by
  unfold explorer
  rw [glue_before _ _ sqrt3_div3_nonneg, go_zero]

/-- Explorer `e` moves at unit speed: `Lip1 (explorer e)`, obtained by gluing the two unit-speed walks `go triangleCentroid (triV (vtx e))` and `go (triV (vtx e)) (triV (nbr e))` at time `Real.sqrt 3 / 3` via `explorer_join`. -/
theorem explorer_lip (e : Fin 6) : Lip1 (explorer e) :=
  glue_lip sqrt3_div3_nonneg (go_lip1 _ _) (go_lip1 _ _) (explorer_join e)

/-- At every time `t`, explorer `e` is in `unitTriangle`: each of its two legs is a `go` walk between two points of the convex set `unitTriangle` (the centroid and vertices `triV (vtx e)`, `triV (nbr e)`). -/
theorem explorer_mem (e : Fin 6) (t : ℝ) : explorer e t ∈ unitTriangle := by
  unfold explorer glue
  split_ifs
  · exact go_mem convex_unitTriangle triangleCentroid_mem_unitTriangle (triV_mem _) _
  · exact go_mem convex_unitTriangle (triV_mem _) (triV_mem _) _

/-- At the time `√3/3 + t`, `0 ≤ t ≤ 1`, explorer `e` is at the parameter `t` of its side. -/
theorem explorer_at (e : Fin 6) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    explorer e (Real.sqrt 3 / 3 + t) = AffineMap.lineMap (triV (vtx e)) (triV (nbr e)) t := by
  unfold explorer
  rw [glue_after (explorer_join e) h0]
  unfold go
  rw [triV_dist _ _ (vtx_ne_nbr e), div_one, clampUnit_of_mem h0 h1]

/-- The explorer robot `i` runs. -/
def slot {k : ℕ} (i : Fin k) : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by norm_num)⟩

/-- **The exploration of a team of `k`**: robot `i` is explorer `i mod 6`. -/
noncomputable def six (k : ℕ) : Explore k where
  D := unitTriangle
  c := triangleCentroid
  base := fun i => explorer (slot i)
  convex := convex_unitTriangle
  base_zero := fun _ => explorer_zero _
  base_lip := fun _ => explorer_lip _
  base_mem := fun _ t => explorer_mem _ t

/-- With at least six robots every explorer is run. -/
theorem slot_surj {k : ℕ} (hk : 6 ≤ k) (e : Fin 6) : ∃ j : Fin k, slot j = e :=
  ⟨⟨e.val, by omega⟩, Fin.ext (Nat.mod_eq_of_lt e.isLt)⟩

/-- **Every exit is found, and every robot reaches it, by `1 + √3/3`.** -/
theorem six_witness {k : ℕ} (hk : 6 ≤ k) {x : E} (hx : x ∈ frontier unitTriangle) :
    ∃ τ, 0 ≤ τ ∧ ∃ j, (six k).base j τ = x ∧
      ∀ i, τ + dist ((six k).base i τ) x ≤ 1 + Real.sqrt 3 / 3 := by
  obtain ⟨a, b, hab, t, h0, h1, rfl⟩ := frontier_near_vertex hx
  obtain ⟨e, he, hn⟩ := pair_explorer a b hab
  obtain ⟨j, hj⟩ := slot_surj hk e
  have hpos := sqrt3_div3_nonneg
  refine ⟨Real.sqrt 3 / 3 + t, by linarith, j, ?_, fun i => ?_⟩
  · show explorer (slot j) _ = _
    rw [hj, explorer_at e h0 (by linarith), he, hn]
  · show _ + dist (explorer (slot i) _) _ ≤ _
    rw [explorer_at _ h0 (by linarith)]
    have := explorers_close _ _ a b (vtx_ne_nbr (slot i)) hab h0 h1
    linarith

/-- The six explorers fit every well-formed instance of parts with the domain `triangle` (stated
over the parts of the composed engine since task 90; the form over an axes record of the reference
engine is checked equivalent in `Assemble/Search/RestateCheckCleanup.lean`). -/
theorem six_fits {P : Parts} (hd : P.domain = Family.Domain.Triangle.meaning) {k : ℕ} (hk : 6 ≤ k) :
    (six k).FitsParts P := by
  intro w hw
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨hex, hD, -, hs⟩ := hdom
  obtain ⟨τ, hτ, j, hj, -⟩ := six_witness hk hex
  exact ⟨hs, hD, isClosed_unitTriangle.frontier_subset hex, τ, hτ, j, hj⟩

/-! ## The rows -/

/-- **[Bagheri2019Triangles] Theorem 5.2 (unlimited range), for every team `k ≥ 6`**: the
wireless broadcast over the six explorers evacuates the triangle from its centroid by
`1 + √3/3`, over the generated model. -/
theorem triangle_six_upper (k : ℕ) (hk : 6 ≤ k) :
    RClaimAt Models.model_triangle_many_wireless (Bound.exact k) Bound.finite Bound.finite
      (fun _ => True) (fun _ => (1 : ℝ) + Real.sqrt 3 / 3) := by
  let T : ℝ := 1 + Real.sqrt 3 / 3
  let A : Models.model_triangle_many_wireless.Algo :=
    ⟨(six k).wireless T, (six k).wireless_admissible_parts
      (P := Models.parts_triangle_many_wireless) rfl rfl rfl (show 1 ≤ k by omega) T
      (six_fits rfl hk) rfl Model.Algorithm.Deterministic.admitsCoinFree⟩
  obtain ⟨w₀, hw₀⟩ := admits_instanceOf_one _ _ A .triangle (show 1 ≤ k by omega)
    (show 1 ≤ k by omega) rfl
    ⟨vertex_mem_frontier_unitTriangle, rfl, mem_exitsOf _ _, rfl⟩
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun h => nomatch h)
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w₀, hw₀, trivial⟩, fun w _ _ => ⟨?_, ?_⟩⟩
  · show ∀ i : Fin k, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ T ∧
      ∃ e ∈ w.1.exits, (six k).wRun w.1.hidden i t = e
    intro i _
    obtain ⟨hex, -, hmem, -⟩ := w.2.2.2.1
    obtain ⟨τ, hτ, j, hj, hall⟩ := six_witness hk hex
    obtain ⟨t, ht0, htT, ht⟩ := (six k).wRun_reach_of hτ hj hall i
    exact ⟨t, ht0, htT, w.1.hidden, hmem, ht⟩
  · change ((six k).wireless T).dist.expect (fun _ => T) ≤ T
    rw [SearchDistribution.expect_const]

/-- **`obligation_Bagheri2019Triangles_triangle_many_wireless_1`**: for every `k ≥ 8`,
`1 + √3/3`. -/
theorem Bagheri2019Triangles_triangle_many_wireless_1 :
    Claims.evacuation.obligation_Bagheri2019Triangles_triangle_many_wireless_1
      Models.model_triangle_many_wireless Models.model_triangle_many_wireless_assumptions :=
  fun k hk => triangle_six_upper k (by omega)

/-- **`obligation_optimal_time_triangle_many_wireless`**: the upper half (every `k ≥ 8`,
`triangle_six_upper`) and the lower half (any team, `Polygons`). -/
theorem optimal_time_triangle_many_wireless :
    Claims.evacuation.obligation_optimal_time_triangle_many_wireless
      Models.model_triangle_many_wireless Models.model_triangle_many_wireless_assumptions :=
  ⟨fun k hk => triangle_six_upper k (by omega), optimal_time_triangle_many_wireless_weakened⟩

end MobilityMatters.Survey.EvacuationRows.TriangleSix
