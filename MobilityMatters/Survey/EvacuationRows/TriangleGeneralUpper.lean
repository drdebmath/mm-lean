module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Techniques.Trajectories.UnitSpeed
public import MobilityMatters.Survey.EvacuationRows.Shared.FirsthitSpec
public import MobilityMatters.Search.TriangleSides
public import MobilityMatters.Formalization.Bound.Evacuation.TriangleTwoWireless
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Two wireless robots evacuate every non-obtuse triangle in `(a+b+c)/2` (hub task 7977)

[Georgiou2026Triangle] (arXiv 2209.08544), Theorem 1 (p. 4), upper bound: two wireless robots
evacuate a non-obtuse triangle with sides `a ≥ b ≥ c` in time `(a+b+c)/2` when the algorithm chooses
the start.  The start is the point `P` of the shortest side `AB` that halves the perimeter with the
opposite vertex `C` (Lemmas 15 and 18, pp. 19-20; `perimeterSplitPoint`).

**The strategy** (`opp`, the paper's OppositeSearch).  From `P` robot `1` walks `P → A → C` and robot
`0` walks `P → B → C`, at unit speed; both paths have length `s = (a+b+c)/2`.  The robot that finds
the exit broadcasts and the other one walks straight to it.  From any other start both robots first
walk straight to `P`, so the goal is met from every start of the boundary, in time at most
`s + |start − P|`.

**The analysis** (`walkers_close`).  At the time `τ ≤ s` after the split the robots are at most
`s − τ` apart.  While both are on `AB` this is `2τ ≤ s − τ`, from `2|PB| = b + c − a ≤ a`.
Afterwards each robot moves linearly between the times `|PB|`, `|PA|` and `s`, so the distance is
convex between them (`linear_between`) and it is enough to check these times: at `|PA|` one robot
is at `A`, the other one on `BC`, at most `max(b, c) = b = s − |PA|` away; at `s` both are at `C`.
This replaces the case analysis of Lemmas 13 to 18.  It uses the order of the sides, and the
hypothesis "non-obtuse" only through the domain of the model.

The time is a function of the triangle and the start (`SearchStrategy.shapeBound`).

| source | Lean name | status |
|---|---|---|
| [Georgiou2026Triangle] Theorem 1, p. 4, upper bound (the row) | `obligation_Georgiou2026Triangle_triangle_two_wireless_1_at_model` | PROVED |
| the cost of OppositeSearch from the best start (Lemmas 15 and 18, pp. 19-20) | `walkers_close`, `covered` | PROVED (another argument) |
| every start of the boundary: the goal is met by `(a+b+c)/2 + ‖start − P‖` | `opp_solves`, `opp_cost` | PROVED (not a claim of the paper) |
| the boundary of the triangle is its three sides | `frontier_canonTriangle_sides` | PROVED |
| [Georgiou2026Triangle] Lemmas 13, 14, 16, 17 (other starts and edges, worst starts) | - | NOT STATED |
| [Georgiou2026Triangle] Theorem 1, lower bound | - | NOT STATED here (hub task 7978) |
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleGeneralUpper

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.Polyline (clampUnit clampUnit_of_mem)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The boundary of the triangle -/

/-- A point of the first axis between two others is on their segment. -/
theorem axis_mem_segment {t u v : ℝ} (h : t ∈ Set.uIcc u v) :
    (!₂[t, 0] : E) ∈ segment ℝ (!₂[u, 0] : E) !₂[v, 0] := by
  rw [← segment_eq_uIcc] at h
  obtain ⟨α, β, hα, hβ, hs, rfl⟩ := h
  refine ⟨α, β, hα, hβ, hs, ?_⟩
  ext i
  fin_cases i <;> simp

/-- **The boundary of the triangle is its three sides**: the side `AB` on the first axis, `AC` and
`BC`. -/
theorem frontier_canonTriangle_sides {a b c : ℝ} (h : NonObtuseSides a b c) {e : E}
    (he : e ∈ frontier (canonTriangle a b c)) :
    (∃ t, 0 ≤ t ∧ t ≤ c ∧ e = !₂[t, 0]) ∨ e ∈ segment ℝ (!₂[0, 0] : E) (apex a b c) ∨
      e ∈ segment ℝ (!₂[c, 0] : E) (apex a b c) := by
  have hy := apexY_pos h
  have hc := h.c_pos
  obtain ⟨h1, h2, h3⟩ := (mem_canonTriangle h e).1 (isClosed_canonTriangle.frontier_subset he)
  have hle : e 1 ≤ apexY a b c :=
    le_of_mul_le_mul_left (by linarith : c * e 1 ≤ c * apexY a b c) hc
  have hθ0 : 0 ≤ e 1 / apexY a b c := div_nonneg h1 hy.le
  have hθ1 : e 1 / apexY a b c ≤ 1 := (div_le_one hy).2 hle
  rcases h1.eq_or_lt with g1 | g1
  · left
    rw [← g1, mul_zero] at h2 h3
    refine ⟨e 0, nonneg_of_mul_nonneg_right h2 hy, ?_, ?_⟩
    · linarith [nonneg_of_mul_nonneg_right h3 hy]
    · ext i
      fin_cases i
      · rfl
      · exact g1.symm
  rcases h2.eq_or_lt with g2 | g2
  · right; left
    refine ⟨1 - e 1 / apexY a b c, e 1 / apexY a b c, by linarith, hθ0, by ring, ?_⟩
    ext i
    fin_cases i
    · show (1 - e 1 / apexY a b c) * 0 + e 1 / apexY a b c * apexX a b c = e 0
      field_simp
      linarith
    · show (1 - e 1 / apexY a b c) * 0 + e 1 / apexY a b c * apexY a b c = e 1
      field_simp
      ring
  rcases h3.eq_or_lt with g3 | g3
  · right; right
    refine ⟨1 - e 1 / apexY a b c, e 1 / apexY a b c, by linarith, hθ0, by ring, ?_⟩
    ext i
    fin_cases i
    · show (1 - e 1 / apexY a b c) * c + e 1 / apexY a b c * apexX a b c = e 0
      field_simp
      linarith
    · show (1 - e 1 / apexY a b c) * 0 + e 1 / apexY a b c * apexY a b c = e 1
      field_simp
      ring
  · exfalso
    have hopen : IsOpen {p : E | 0 < p 1 ∧ apexX a b c * p 1 < apexY a b c * p 0 ∧
        (c - apexX a b c) * p 1 < apexY a b c * (c - p 0)} := by
      refine (isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and (isOpen_lt ?_ ?_)) <;> fun_prop
    exact he.2 (interior_maximal
      (fun p hp => (mem_canonTriangle h p).2 ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) hopen ⟨g1, g2, g3⟩)

/-! ## 2. A walk along two segments -/

/-- The walk along a segment is linear in the time. -/
theorem go_linear (a b : E) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ dist a b) :
    go a b σ = a + σ • ((dist a b)⁻¹ • (b - a)) := by
  unfold go
  rw [clampUnit_of_mem (div_nonneg h0 dist_nonneg) (div_le_one_of_le₀ h1 dist_nonneg),
    AffineMap.lineMap_apply_module', smul_smul, div_eq_mul_inv, add_comm]

/-- The walk along a segment meets each point `e` of it, at the time `dist a e`. -/
theorem go_hits {a b e : E} (h : e ∈ segment ℝ a b) : dist a e ≤ dist a b ∧ go a b (dist a e) = e := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := h
  have hd : dist a (AffineMap.lineMap a b θ : E) = θ * dist a b := by
    rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hθ0]
  have hle : θ * dist a b ≤ dist a b := mul_le_of_le_one_left dist_nonneg hθ1
  rw [hd]
  refine ⟨hle, ?_⟩
  rw [go_linear a b (mul_nonneg hθ0 dist_nonneg) hle, AffineMap.lineMap_apply_module', add_comm]
  congr 1
  rcases (dist_nonneg : 0 ≤ dist a b).eq_or_lt with hab | hab
  · rw [dist_eq_zero.1 hab.symm, sub_self, smul_zero, smul_zero, smul_zero]
  · rw [smul_smul, mul_assoc, mul_inv_cancel₀ hab.ne', mul_one]

/-- The walk `p → v → z` at unit speed. -/
noncomputable def walk (p v z : E) : ℝ → E := glue (dist p v) (go p v) (go v z)

theorem walk_join (p v z : E) : go v z 0 = go p v (dist p v) := by
  rw [go_zero, go_reach _ _ le_rfl]

theorem walk_lip (p v z : E) : Lip1 (walk p v z) :=
  glue_lip dist_nonneg (go_lip1 _ _) (go_lip1 _ _) (walk_join p v z)

theorem walk_before (p v z : E) {τ : ℝ} (h : τ ≤ dist p v) : walk p v z τ = go p v τ :=
  glue_before _ _ h

theorem walk_after (p v z : E) {τ : ℝ} (h : dist p v ≤ τ) :
    walk p v z τ = go v z (τ - dist p v) := by
  have := glue_after (walk_join p v z) (sub_nonneg.2 h)
  rwa [add_sub_cancel] at this

theorem walk_zero (p v z : E) : walk p v z 0 = p := by
  rw [walk_before _ _ _ dist_nonneg, go_zero]

theorem walk_mem {D : Set E} (hD : Convex ℝ D) {p v z : E} (hp : p ∈ D) (hv : v ∈ D) (hz : z ∈ D)
    {t : ℝ} (ht : 0 ≤ t) : walk p v z t ∈ D :=
  glue_mem (fun t _ => go_mem hD hp hv t) (fun t _ => go_mem hD hv hz t) t ht

/-- **The walk meets every point of its two segments**, within its length. -/
theorem walk_hits {p v z e : E} (h : e ∈ segment ℝ p v ∨ e ∈ segment ℝ v z) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ dist p v + dist v z ∧ walk p v z τ = e := by
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := go_hits h
    exact ⟨dist p e, dist_nonneg, by linarith [dist_nonneg (x := v) (y := z)],
      (walk_before _ _ _ h1).trans h2⟩
  · obtain ⟨h1, h2⟩ := go_hits h
    refine ⟨dist p v + dist v e, by positivity, by linarith, ?_⟩
    rw [walk_after _ _ _ (by linarith [dist_nonneg (x := v) (y := e)]), add_sub_cancel_left, h2]

/-! ## 3. The two robots are close -/

/-- **Two linear motions**: if they are at most `s − t` apart at the times `t = l` and `t = r`, then
also at every time between (the distance is convex in the time). -/
theorem linear_between (u v u' v' : E) {l r τ s : ℝ} (hl : l ≤ τ) (hr : τ ≤ r)
    (h1 : dist (u + l • v) (u' + l • v') ≤ s - l) (h2 : dist (u + r • v) (u' + r • v') ≤ s - r) :
    dist (u + τ • v) (u' + τ • v') ≤ s - τ := by
  have hτ : τ ∈ segment ℝ l r := by rw [segment_eq_Icc (hl.trans hr)]; exact ⟨hl, hr⟩
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hτ
  obtain rfl : α = 1 - β := by linarith
  rw [dist_eq_norm] at h1 h2 ⊢
  have e : u + ((1 - β) • l + β • r) • v - (u' + ((1 - β) • l + β • r) • v') =
      (1 - β) • (u + l • v - (u' + l • v')) + β • (u + r • v - (u' + r • v')) := by
    simp only [smul_eq_mul]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  have m1 := mul_le_mul_of_nonneg_left h1 hα
  have m2 := mul_le_mul_of_nonneg_left h2 hβ
  simp only [smul_eq_mul]
  linarith

/-- **The two robots are close**: robot `0` walks `p → B → C`, robot `1` walks `p → A → C`, on paths
of the same length `s`; at the time `τ ≤ s` they are at most `s − τ` apart. -/
theorem walkers_close {p A B C : E} {s : ℝ} (hA : dist p A + dist A C = s)
    (hB : dist p B + dist B C = s) (hAB : dist A B ≤ dist A C) (hle : dist p B ≤ dist p A)
    (h2 : 2 * dist p B ≤ dist B C) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ s) :
    dist (walk p B C τ) (walk p A C τ) ≤ s - τ := by
  have nAC := dist_nonneg (x := A) (y := C)
  have npB := dist_nonneg (x := p) (y := B)
  have early : ∀ t, 0 ≤ t → t ≤ dist p B → dist (walk p B C t) (walk p A C t) ≤ s - t := by
    intro t ht0 ht1
    have x := walk_lip p B C 0 t le_rfl ht0
    have y := walk_lip p A C 0 t le_rfl ht0
    rw [walk_zero] at x y
    have := dist_triangle_left (walk p B C t) (walk p A C t) p
    linarith
  have L0 : ∀ t, dist p B ≤ t → t ≤ s → walk p B C t =
      (B - dist p B • ((dist B C)⁻¹ • (C - B))) + t • ((dist B C)⁻¹ • (C - B)) := by
    intro t ht0 ht1
    rw [walk_after _ _ _ ht0, go_linear _ _ (by linarith) (by linarith), sub_smul]
    abel
  have L1 : ∀ t, 0 ≤ t → t ≤ dist p A → walk p A C t = p + t • ((dist p A)⁻¹ • (A - p)) := by
    intro t ht0 ht1
    rw [walk_before _ _ _ ht1, go_linear _ _ ht0 ht1]
  have L2 : ∀ t, dist p A ≤ t → t ≤ s → walk p A C t =
      (A - dist p A • ((dist A C)⁻¹ • (C - A))) + t • ((dist A C)⁻¹ • (C - A)) := by
    intro t ht0 ht1
    rw [walk_after _ _ _ ht0, go_linear _ _ (by linarith) (by linarith), sub_smul]
    abel
  have atA : dist (walk p B C (dist p A)) (walk p A C (dist p A)) ≤ s - dist p A := by
    rw [walk_before p A C le_rfl, go_reach _ _ le_rfl, walk_after _ _ _ hle]
    have := go_mem (convex_closedBall A (dist A C))
      (Metric.mem_closedBall.2 ((dist_comm _ _).trans_le hAB))
      (Metric.mem_closedBall.2 (dist_comm C A).le) (dist p A - dist p B)
    rw [Metric.mem_closedBall] at this
    linarith
  have atC : dist (walk p B C s) (walk p A C s) ≤ s - s := by
    rw [walk_after p B C (by linarith [dist_nonneg (x := B) (y := C)]),
      walk_after p A C (by linarith), go_reach _ _ (by linarith), go_reach _ _ (by linarith),
      dist_self, sub_self]
  rcases le_total τ (dist p B) with hτ | hτ
  · exact early τ h0 hτ
  rcases le_total τ (dist p A) with hτ' | hτ'
  · have k1 := early _ npB le_rfl
    have k2 := atA
    rw [L0 _ le_rfl (by linarith), L1 _ npB hle] at k1
    rw [L0 _ hle (by linarith), L1 _ (by linarith) le_rfl] at k2
    rw [L0 _ hτ h1, L1 _ h0 hτ']
    exact linear_between _ _ _ _ hτ hτ' k1 k2
  · have k1 := atA
    have k2 := atC
    rw [L0 _ hle (by linarith), L2 _ le_rfl (by linarith)] at k1
    rw [L0 _ (by linarith) le_rfl, L2 _ (by linarith) le_rfl] at k2
    rw [L0 _ hτ h1, L2 _ hτ' h1]
    exact linear_between _ _ _ _ hτ' h1 k1 k2

/-! ## 4. The two walks of a triangle, read from the domain -/

/-- Half the perimeter of the triangle `D`. -/
noncomputable def half (D : Set E) : ℝ := ((triSides D).1 + (triSides D).2.1 + (triSides D).2.2) / 2

/-- The walk of robot `i` from the splitting point: `P → A → C` (robot `1`) or `P → B → C`. -/
noncomputable def leg (D : Set E) (i : Fin 2) : ℝ → E :=
  walk (splitPointOf D) (if i = 1 then !₂[0, 0] else !₂[(triSides D).2.2, 0])
    (apex (triSides D).1 (triSides D).2.1 (triSides D).2.2)

/-- The triangles of the model. -/
def IsTri (D : Set E) : Prop := ∃ a b c, NonObtuseSides a b c ∧ D = canonTriangle a b c

theorem leg_one {a b c : ℝ} (h : NonObtuseSides a b c) : leg (canonTriangle a b c) 1 =
    walk (perimeterSplitPoint a b c) !₂[0, 0] (apex a b c) := by
  unfold leg; rw [splitPointOf_canonTriangle h, triSides_canonTriangle h, ite_eq_left rfl]

theorem leg_zero {a b c : ℝ} (h : NonObtuseSides a b c) : leg (canonTriangle a b c) 0 =
    walk (perimeterSplitPoint a b c) !₂[c, 0] (apex a b c) := by
  unfold leg; rw [splitPointOf_canonTriangle h, triSides_canonTriangle h, ite_eq_right (by decide)]

theorem half_canonTriangle {a b c : ℝ} (h : NonObtuseSides a b c) :
    half (canonTriangle a b c) = (a + b + c) / 2 := by
  unfold half; rw [triSides_canonTriangle h]

theorem split_mem {D : Set E} (hD : IsTri D) : splitPointOf D ∈ D := by
  obtain ⟨a, b, c, h, rfl⟩ := hD
  rw [splitPointOf_canonTriangle h]
  exact isClosed_canonTriangle.frontier_subset (perimeterSplitPoint_mem_frontier h)

theorem leg_mem {D : Set E} (hD : IsTri D) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : leg D i t ∈ D := by
  have hs := split_mem hD
  obtain ⟨a, b, c, h, rfl⟩ := hD
  rw [splitPointOf_canonTriangle h] at hs
  have h0 := (base_mem_canonTriangle_iff h 0).2 ⟨le_rfl, h.c_pos.le⟩
  have hc := (base_mem_canonTriangle_iff h c).2 ⟨h.c_pos.le, le_rfl⟩
  fin_cases i
  · show leg (canonTriangle a b c) 0 t ∈ _
    rw [leg_zero h]; exact walk_mem convex_canonTriangle hs hc apex_mem_canonTriangle ht
  · show leg (canonTriangle a b c) 1 t ∈ _
    rw [leg_one h]; exact walk_mem convex_canonTriangle hs h0 apex_mem_canonTriangle ht

/-- **After the split the robots are at most `(a+b+c)/2 − τ` apart.** -/
theorem legs_close {D : Set E} (hD : IsTri D) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ half D) :
    dist (leg D 0 τ) (leg D 1 τ) ≤ half D - τ := by
  obtain ⟨a, b, c, h, rfl⟩ := hD
  rw [half_canonTriangle h] at h1 ⊢
  rw [leg_zero h, leg_one h]
  have hPA : dist (perimeterSplitPoint a b c) !₂[0, 0] = (a + c - b) / 2 := by
    linarith [perimeterSplitPoint_path_left h, dist_A_apex h]
  have hPB : dist (perimeterSplitPoint a b c) !₂[c, 0] = (b + c - a) / 2 := by
    linarith [perimeterSplitPoint_path_right h, dist_B_apex h]
  refine walkers_close (perimeterSplitPoint_path_left h) (perimeterSplitPoint_path_right h)
    ?_ ?_ ?_ h0 h1
  · rw [dist_A_B h, dist_A_apex h]; exact h.2.1
  · rw [hPA, hPB]; linarith [h.1]
  · rw [hPB, dist_B_apex h]; linarith [h.1, h.2.1]

/-- **Every point of the boundary is reached by a robot** by the time `(a+b+c)/2` after the split. -/
theorem covered {D : Set E} (hD : IsTri D) {e : E} (he : e ∈ frontier D) :
    ∃ i τ, 0 ≤ τ ∧ τ ≤ half D ∧ leg D i τ = e := by
  obtain ⟨a, b, c, h, rfl⟩ := hD
  rw [half_canonTriangle h]
  have key : (e ∈ segment ℝ (perimeterSplitPoint a b c) (!₂[0, 0] : E) ∨
      e ∈ segment ℝ (!₂[0, 0] : E) (apex a b c)) ∨
      (e ∈ segment ℝ (perimeterSplitPoint a b c) (!₂[c, 0] : E) ∨
      e ∈ segment ℝ (!₂[c, 0] : E) (apex a b c)) := by
    rcases frontier_canonTriangle_sides h he with ⟨t, ht0, htc, rfl⟩ | h' | h'
    · rcases le_total t ((a + c - b) / 2) with ht | ht
      · exact Or.inl (Or.inl (axis_mem_segment (Set.mem_uIcc.2 (Or.inr ⟨ht0, ht⟩))))
      · exact Or.inr (Or.inl (axis_mem_segment (Set.mem_uIcc.2 (Or.inl ⟨ht, htc⟩))))
    · exact Or.inl (Or.inr h')
    · exact Or.inr (Or.inr h')
  rcases key with k | k
  · obtain ⟨τ, h0, h1, h2⟩ := walk_hits k
    exact ⟨1, τ, h0, h1.trans_eq (perimeterSplitPoint_path_left h), by rw [leg_one h, h2]⟩
  · obtain ⟨τ, h0, h1, h2⟩ := walk_hits k
    exact ⟨0, τ, h0, h1.trans_eq (perimeterSplitPoint_path_right h), by rw [leg_zero h, h2]⟩

/-! ## 5. The strategy -/

/-- The exploration of robot `i` from the start `s`: to the splitting point, then its walk. -/
noncomputable def base (D : Set E) (s : E) (i : Fin 2) : ℝ → E :=
  glue (dist s (splitPointOf D)) (go s (splitPointOf D)) (leg D i)

theorem base_join (D : Set E) (s : E) (i : Fin 2) :
    leg D i 0 = go s (splitPointOf D) (dist s (splitPointOf D)) := by
  rw [go_reach _ _ le_rfl]; exact walk_zero _ _ _

theorem base_lip (D : Set E) (s : E) (i : Fin 2) : Lip1 (base D s i) :=
  glue_lip dist_nonneg (go_lip1 _ _) (walk_lip _ _ _) (base_join D s i)

theorem base_zero (D : Set E) (s : E) (i : Fin 2) : base D s i 0 = s := by
  unfold base; rw [glue_before _ _ dist_nonneg, go_zero]

theorem base_after (D : Set E) (s : E) (i : Fin 2) {τ : ℝ} (hτ : 0 ≤ τ) :
    base D s i (dist s (splitPointOf D) + τ) = leg D i τ := glue_after (base_join D s i) hτ

theorem base_mem {D : Set E} (hD : IsTri D) {s : E} (hs : s ∈ D) (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
    base D s i t ∈ D := by
  have hconv : Convex ℝ D := by obtain ⟨a, b, c, -, rfl⟩ := hD; exact convex_canonTriangle
  exact glue_mem (fun t _ => go_mem hconv hs (split_mem hD) t) (fun t ht => leg_mem hD i ht) t ht

/-- The hit times of `e`. -/
def hitSet (D : Set E) (s e : E) : Set ℝ := {t | 0 ≤ t ∧ ∃ i, base D s i t = e}

/-- The first discovery of `e`. -/
noncomputable def firstHit (D : Set E) (s e : E) : ℝ := sInf (hitSet D s e)

theorem firstHit_nonneg (D : Set E) (s e : E) : 0 ≤ firstHit D s e :=
  Real.sInf_nonneg (fun _ ht => ht.1)

theorem firstHit_spec {D : Set E} {s e : E} (hne : (hitSet D s e).Nonempty) :
    (∃ j, base D s j (firstHit D s e) = e) ∧ ∀ t ∈ hitSet D s e, firstHit D s e ≤ t :=
  Shared.team_firstHit_spec (fun i => (base_lip D s i).speedBounded) hne

/-- **Every boundary point is found** by the time `(a+b+c)/2` after the split. -/
theorem hit_le {D : Set E} (hD : IsTri D) (s : E) {e : E} (he : e ∈ frontier D) :
    (hitSet D s e).Nonempty ∧ firstHit D s e ≤ half D + dist s (splitPointOf D) := by
  obtain ⟨i, τ, h0, h1, h2⟩ := covered hD he
  have hmem : dist s (splitPointOf D) + τ ∈ hitSet D s e :=
    ⟨by positivity, i, (base_after D s i h0).trans h2⟩
  exact ⟨⟨_, hmem⟩, ((firstHit_spec ⟨_, hmem⟩).2 _ hmem).trans (by linarith)⟩

/-- Robot `i` explores until the first discovery of `e`, then walks straight to it. -/
noncomputable def run (D : Set E) (s e : E) (i : Fin 2) : ℝ → E :=
  glue (firstHit D s e) (base D s i) (go (base D s i (firstHit D s e)) e)

theorem run_lip (D : Set E) (s e : E) (i : Fin 2) : Lip1 (run D s e i) :=
  glue_lip (firstHit_nonneg D s e) (base_lip D s i) (go_lip1 _ _) (go_zero _ _)

theorem run_zero (D : Set E) (s e : E) (i : Fin 2) : run D s e i 0 = s := by
  unfold run; rw [glue_before _ _ (firstHit_nonneg D s e), base_zero]

/-- **Both robots reach the exit** by `(a+b+c)/2 + |s − P|`, from every start `s`. -/
theorem run_reach {D : Set E} (hD : IsTri D) (s : E) {e : E} (he : e ∈ frontier D) (i : Fin 2) :
    ∃ t, 0 ≤ t ∧ t ≤ half D + dist s (splitPointOf D) ∧ run D s e i t = e := by
  obtain ⟨hne, hF⟩ := hit_le hD s he
  obtain ⟨⟨j, hj⟩, -⟩ := firstHit_spec hne
  have hF0 := firstHit_nonneg D s e
  refine ⟨firstHit D s e + dist (base D s i (firstHit D s e)) e, by positivity, ?_,
    glue_go_reach _ _ _⟩
  generalize firstHit D s e = F at *
  rcases le_or_gt F (dist s (splitPointOf D)) with hle | hlt
  · have hall : ∀ i', base D s i' F = go s (splitPointOf D) F := fun i' => glue_before _ _ hle
    rw [hall i, ← hall j, hj, dist_self]
    linarith
  · obtain ⟨τ, hτ, rfl⟩ : ∃ τ, 0 ≤ τ ∧ F = dist s (splitPointOf D) + τ :=
      ⟨F - dist s (splitPointOf D), by linarith, by ring⟩
    have hτ1 : τ ≤ half D := by linarith
    have hclose := legs_close hD hτ hτ1
    rw [base_after D s _ hτ] at hj ⊢
    have hd : dist (leg D i τ) e ≤ half D - τ := by
      rw [← hj]
      fin_cases i <;> fin_cases j
      · exact (dist_self _).trans_le (by linarith)
      · exact hclose
      · exact (dist_comm _ _).trans_le hclose
      · exact (dist_self _).trans_le (by linarith)
    linarith

open Classical in
/-- **OppositeSearch** of two robots from the perimeter-splitting point, with the time
`(a+b+c)/2 + |s − P|` for the triangle and the start `s`. -/
noncomputable def opp : SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => run w.domain w.start w.hidden i t
  T := 0
  shapeBound := fun D s => half D + dist s (splitPointOf D)
  reports := fun w i t =>
    if run w.domain w.start w.hidden i t = w.hidden then some w.hidden else none

/-- The facts of a well-formed instance. -/
theorem wf_facts {w : SearchInstance} (hw : WellFormed Models.parts_triangle_two_wireless w) :
    IsTri w.domain ∧ w.start ∈ w.domain ∧ w.hidden ∈ w.domain ∧ w.hidden ∈ frontier w.domain ∧
      w.hidden ∈ w.exits := by
  obtain ⟨⟨-, hs, he⟩, hmem, hD⟩ := hw.2.2.1
  have hcl : IsClosed w.domain := by
    obtain ⟨a, b, c, -, h⟩ := hD; rw [h]; exact isClosed_canonTriangle
  exact ⟨hD, hcl.frontier_subset hs, hcl.frontier_subset he, he, hmem⟩

/-- **The strategy is admissible**: a robot leaves its exploration only after the first discovery
of the exit, which is broadcast. -/
theorem opp_admissible : Admissible Models.parts_triangle_two_wireless opp := by
  refine ⟨(rfl : 2 = 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _ r i
    exact run_zero _ _ _ i
  · intro w _ i
    exact (run_lip _ _ _ i).speedBounded
  · intro w hw r i t ht
    obtain ⟨hD, hs, he, -, -⟩ := wf_facts hw
    have hconv : Convex ℝ w.domain := by
      obtain ⟨a, b, c, -, h⟩ := hD; rw [h]; exact convex_canonTriangle
    exact glue_mem (fun t ht => base_mem hD hs i t ht)
      (fun t _ => go_mem hconv (base_mem hD hs i _ (firstHit_nonneg _ _ _)) he t) t ht
  · intro w w' hw hw' hshape r i s hne
    obtain ⟨-, -, -, hdom, hstart, -⟩ := hshape
    have hne' : run w.domain w.start w.hidden i s ≠ run w'.domain w'.start w'.hidden i s := hne
    have key : ∀ (v : SearchInstance), WellFormed Models.parts_triangle_two_wireless v →
        firstHit v.domain v.start v.hidden < s →
        ∃ j, 0 ≤ firstHit v.domain v.start v.hidden ∧ firstHit v.domain v.start v.hidden ≤ s ∧
          run v.domain v.start v.hidden j (firstHit v.domain v.start v.hidden) = v.hidden := by
      intro v hv hlt
      obtain ⟨hD, -, -, he, -⟩ := wf_facts hv
      obtain ⟨⟨j, hj⟩, -⟩ := firstHit_spec (hit_le hD v.start he).1
      refine ⟨j, firstHit_nonneg _ _ _, hlt.le, ?_⟩
      unfold run
      rw [glue_before _ _ le_rfl, hj]
    by_cases h1 : s ≤ firstHit w.domain w.start w.hidden
    · by_cases h2 : s ≤ firstHit w'.domain w'.start w'.hidden
      · exact absurd (by
          unfold run; rw [glue_before _ _ h1, glue_before _ _ h2, hdom, hstart]) hne'
      · obtain ⟨j, hF0, hFs, hj⟩ := key w' hw' (lt_of_not_ge h2)
        exact ⟨j, _, hF0, hFs, Or.inr ⟨hFs, _, hF0, le_rfl, hj⟩⟩
    · obtain ⟨j, hF0, hFs, hj⟩ := key w hw (lt_of_not_ge h1)
      exact ⟨j, _, hF0, hFs, Or.inl ⟨hFs, _, hF0, le_rfl, hj⟩⟩
  · intro w _ i
    exact reports_reliable (fun _ _ => rfl) i
  · exact Model.Algorithm.Deterministic.admitsCoinFree _ (fun _ _ _ _ _ => rfl)
  · intro _ i
    rfl

/-- The strategy as an algorithm of the model. -/
noncomputable def oppAlgo : Models.model_triangle_two_wireless.Algo := ⟨opp, opp_admissible⟩

/-! ## 6. The row -/

/-- **The goal is met on every instance of the model**: every non-obtuse triangle, every start and
every exit on its boundary. -/
theorem opp_solves (w : Models.model_triangle_two_wireless.World) :
    Models.model_triangle_two_wireless.Solves oppAlgo w := by
  intro i _
  obtain ⟨hD, -, -, he, hmem⟩ := wf_facts w.2
  obtain ⟨t, ht0, htT, ht⟩ := run_reach hD w.1.start he i
  exact ⟨t, ht0, htT, w.1.hidden, hmem, ht⟩

/-- **The evacuation time on every instance**: `(a+b+c)/2` plus the distance of the start from the
perimeter-splitting point. -/
theorem opp_cost (w : Models.model_triangle_two_wireless.World) :
    Models.model_triangle_two_wireless.cost oppAlgo w =
      half w.1.domain + startSplitOffsetOf w.1 := by
  show opp.dist.expect (fun _ => half w.1.domain + dist w.1.start (splitPointOf w.1.domain)) = _
  rw [SearchDistribution.expect_const]
  rfl

/-- An instance at the best start: the exit at the vertex `C` of the unit triangle. -/
noncomputable def splitInst : SearchInstance :=
  { instanceOf .triangleBoundary .one 2 with
    domain := canonTriangle 1 1 1
    start := perimeterSplitPoint 1 1 1
    hidden := apex 1 1 1
    exits := {apex 1 1 1} }

theorem splitInst_wf : WellFormed Models.parts_triangle_two_wireless splitInst := by
  refine ⟨(rfl : 2 = 2), ?_, Family.Domain.TriangleBoundaryGeneral.ok_split_start nonObtuseSides_one
    (apex_mem_frontier nonObtuseSides_one) _, ?_, ?_, ?_, trivial, fun h => nomatch h⟩
  · show ({apex 1 1 1} : Finset E).card = 1
    simp
  · show 1 ≤ 2
    norm_num
  · show 1 ≤ 2
    norm_num
  · simp [splitInst, instanceOf]

/-- **[Georgiou2026Triangle] Theorem 1, upper bound**: one algorithm evacuates two wireless robots
from every non-obtuse triangle with sides `a ≥ b ≥ c` in time at most `(a+b+c)/2`, from the point
of the shortest side that halves the perimeter with the opposite vertex. -/
theorem obligation_Georgiou2026Triangle_triangle_two_wireless_1_at_model :
    Claims.evacuation.obligation_Georgiou2026Triangle_triangle_two_wireless_1_at_model := by
  refine ⟨oppAlgo, trivial, trivial, trivial, ⟨⟨splitInst, splitInst_wf⟩, rfl, ?_⟩,
    fun w _ hD => ⟨opp_solves w, ?_⟩⟩
  · show dist (perimeterSplitPoint 1 1 1) (splitPointOf (canonTriangle 1 1 1)) = 0
    rw [splitPointOf_canonTriangle nonObtuseSides_one, dist_self]
  · have h0 : startSplitOffsetOf w.1 = 0 := hD
    rw [opp_cost, h0, add_zero]
    exact le_rfl

#print axioms opp_solves
#print axioms obligation_Georgiou2026Triangle_triangle_two_wireless_1_at_model

end MobilityMatters.Survey.EvacuationRows.TriangleGeneralUpper
