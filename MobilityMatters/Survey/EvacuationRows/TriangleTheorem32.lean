module

public import MobilityMatters.Survey.EvacuationRows.TriangleCases
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# Theorem 3.2 of [Chuangpishit2020Triangles]: two face-to-face robots need `1 + 2/√3`

§4.2–§4.4, §4.11 and §5.6 of `proof/triangle-theorem32-design.md`.  Two unit-speed robots
start at the centroid of the unit equilateral triangle, communicate face to face, and must both
reach an unknown exit on the boundary.  `triangle_boundary_lower` says that every family of
runs needs time at least `1 + 2/√3`; it is exactly the premise of
`triangle_two_row_of_boundary_lower`, so `Chuangpishit2020Triangles_triangle_two_f2f_lower`
proves the generated row.

* `late_among_three` (Lemma A), `late_vertex_lower` (Lemma V) and its three instances
  `late_vertex_A/B/C`: a vertex found late, but not last, forces `L ≤ T` (Cases 1 and 2).
* `fifth_bounds` (Lemma B): the fifth discovery among the six marked points is at a time in
  `[1 + y, U)`.
* `midpoint_last_lower` (Case 2), `case3a_lower` (Case 3a), and the six pairs of Case 3b from
  `TriangleCases.lean`.
* `dispatch33`: the thirty pairs `(fifth, last)`; `theorem32_lower`; `triangle_boundary_lower`.
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## A vertex found late (§4.2) -/

/-- **Lemma A.**  Of three marked points found no later than `a`, one is found after
`y + 1/2`. -/
theorem late_among_three (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (a q₁ q₂ q₃ : Boundary33)
    (h₁ : V.F q₁ ≤ V.F a) (h₂ : V.F q₂ ≤ V.F a) (h₃ : V.F q₃ ≤ V.F a)
    (hO₁ : y33 ≤ dist triangleCentroid q₁.val) (hO₂ : y33 ≤ dist triangleCentroid q₂.val)
    (hO₃ : y33 ≤ dist triangleCentroid q₃.val)
    (h₁₂ : 1/2 ≤ dist q₁.val q₂.val) (h₁₃ : 1/2 ≤ dist q₁.val q₃.val)
    (h₂₃ : 1/2 ≤ dist q₂.val q₃.val) :
    y33 + 1/2 ≤ V.F q₁ ∨ y33 + 1/2 ≤ V.F q₂ ∨ y33 + 1/2 ≤ V.F q₃ := by
  have fnd : ∀ q, V.F q ≤ V.F a → ∃ i, V.run a i (V.F q) = q.val := fun q hq => by
    obtain ⟨i, hi⟩ := (earlier_discovery_on_last_run V a q hq).1
    exact ⟨i, by rw [hi, hex]⟩
  obtain ⟨i₁, k₁⟩ := fnd q₁ h₁
  obtain ⟨i₂, k₂⟩ := fnd q₂ h₂
  obtain ⟨i₃, k₃⟩ := fnd q₃ h₃
  have pair : ∀ (p q : Boundary33) (i : Fin 2), V.run a i (V.F p) = p.val →
      V.run a i (V.F q) = q.val → y33 ≤ dist triangleCentroid p.val →
      y33 ≤ dist triangleCentroid q.val → 1/2 ≤ dist p.val q.val →
      y33 + 1/2 ≤ V.F p ∨ y33 + 1/2 ≤ V.F q := by
    intro p q i hp hq hOp hOq hpq
    rcases le_total (V.F p) (V.F q) with h | h
    · exact Or.inr (chain2_33 V hc (V.F_spec p).1 h hp hq hOp hpq)
    · exact Or.inl (chain2_33 V hc (V.F_spec q).1 h hq hp hOq (hpq.trans_eq (dist_comm _ _)))
  have hsame : i₁ = i₂ ∨ i₁ = i₃ ∨ i₂ = i₃ := by
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> simp
  rcases hsame with h | h | h
  · subst h
    rcases pair q₁ q₂ i₁ k₁ k₂ hO₁ hO₂ h₁₂ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · subst h
    rcases pair q₁ q₃ i₁ k₁ k₃ hO₁ hO₃ h₁₃ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · subst h
    rcases pair q₂ q₃ i₂ k₂ k₃ hO₂ hO₃ h₂₃ with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **Lemma V (a late vertex).**  If `w ≠ a` is found no later than `a`, at a time in
`[1 + y, U)`, and the three marked points `q_k` of the side opposite to `w` are found no later
than `a`, then `L ≤ T`: the finder of `w` moves as in the run of the late `q_k`, and must
still cross the height. -/
theorem late_vertex_lower (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (a w q₁ q₂ q₃ : Boundary33)
    (hw : V.F w ≤ V.F a) (hwa : 0 < dist a.val w.val)
    (h₁ : V.F q₁ ≤ V.F a) (h₂ : V.F q₂ ≤ V.F a) (h₃ : V.F q₃ ≤ V.F a)
    (hO₁ : y33 ≤ dist triangleCentroid q₁.val) (hO₂ : y33 ≤ dist triangleCentroid q₂.val)
    (hO₃ : y33 ≤ dist triangleCentroid q₃.val)
    (h₁₂ : 1/2 ≤ dist q₁.val q₂.val) (h₁₃ : 1/2 ≤ dist q₁.val q₃.val)
    (h₂₃ : 1/2 ≤ dist q₂.val q₃.val)
    (hf₁ : h33 ≤ dist q₁.val w.val) (hf₂ : h33 ≤ dist q₂.val w.val)
    (hf₃ : h33 ≤ dist q₃.val w.val)
    (hlo : 1 + y33 ≤ V.F w) (hhi : V.F w < U33) : L33 ≤ V.T := by
  have hv (p : Boundary33) : V.v p = p.val := congrFun hex p
  have hy := y33_bounds
  have hh : h33 = 3*y33 := rfl
  have hL : L33 = 1 + 4*y33 := rfl
  have hU : U33 = 1/2 + 4*y33 := rfl
  obtain ⟨i, hi⟩ := (earlier_discovery_on_last_run V a w hw).1
  have hi' : V.run a i (V.F w) = w.val := by rw [hi, hv]
  have main : ∀ q : Boundary33, y33 + 1/2 ≤ V.F q → h33 ≤ dist q.val w.val → L33 ≤ V.T := by
    intro q hq hf
    have key := visit_then_far_exit V a q i (V.F_spec w).1 hi'
      (by rw [hv]; linarith) (by rw [hv]; linarith)
    rw [hv, dist_comm] at key
    linarith
  rcases late_among_three V hex hc a q₁ q₂ q₃ h₁ h₂ h₃ hO₁ hO₂ hO₃ h₁₂ h₁₃ h₂₃ with h | h | h
  · exact main q₁ h hf₁
  · exact main q₂ h hf₂
  · exact main q₃ h hf₃

/-- Distinct marked points have positively separated underlying points: if `p` and `q` are points of `Boundary33` with `h : p ≠ q`, then `0 < dist p.val q.val`. The hypothesis `h` gives `p.val ≠ q.val`, since equal underlying points would imply `p = q` by extensionality for subtypes. -/
theorem dist_pos_of_ne33 {p q : Boundary33} (h : p ≠ q) : 0 < dist p.val q.val :=
  dist_pos.mpr fun e => h (Subtype.ext e)

/-- Lemma V for `w = A` (opposite side `B, F, C`). -/
theorem late_vertex_A (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (pa : Boundary33)
    (hAa : V.F a33 ≤ V.F pa) (hBa : V.F b33 ≤ V.F pa) (hFa : V.F f33 ≤ V.F pa)
    (hCa : V.F c33 ≤ V.F pa) (hne : pa ≠ a33)
    (hlo : 1 + y33 ≤ V.F a33) (hhi : V.F a33 < U33) : L33 ≤ V.T :=
  late_vertex_lower V hex hc pa a33 b33 f33 c33 hAa (dist_pos_of_ne33 hne) hBa hFa hCa
    (marked_centroid 1) (marked_centroid 5) (marked_centroid 2)
    (marked_sep 1 5 (by decide)) (marked_sep 1 2 (by decide)) (marked_sep 5 2 (by decide))
    opp_far_A.1 opp_far_A.2.1 opp_far_A.2.2 hlo hhi

/-- Lemma V for `w = B` (opposite side `A, E, C`). -/
theorem late_vertex_B (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (pa : Boundary33)
    (hBa : V.F b33 ≤ V.F pa) (hAa : V.F a33 ≤ V.F pa) (hEa : V.F e33 ≤ V.F pa)
    (hCa : V.F c33 ≤ V.F pa) (hne : pa ≠ b33)
    (hlo : 1 + y33 ≤ V.F b33) (hhi : V.F b33 < U33) : L33 ≤ V.T :=
  late_vertex_lower V hex hc pa b33 a33 e33 c33 hBa (dist_pos_of_ne33 hne) hAa hEa hCa
    (marked_centroid 0) (marked_centroid 4) (marked_centroid 2)
    (marked_sep 0 4 (by decide)) (marked_sep 0 2 (by decide)) (marked_sep 4 2 (by decide))
    opp_far_B.1 opp_far_B.2.1 opp_far_B.2.2 hlo hhi

/-- Lemma V for `w = C` (opposite side `A, D, B`). -/
theorem late_vertex_C (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (pa : Boundary33)
    (hCa : V.F c33 ≤ V.F pa) (hAa : V.F a33 ≤ V.F pa) (hDa : V.F d33 ≤ V.F pa)
    (hBa : V.F b33 ≤ V.F pa) (hne : pa ≠ c33)
    (hlo : 1 + y33 ≤ V.F c33) (hhi : V.F c33 < U33) : L33 ≤ V.T :=
  late_vertex_lower V hex hc pa c33 a33 d33 b33 hCa (dist_pos_of_ne33 hne) hAa hDa hBa
    (marked_centroid 0) (marked_centroid 3) (marked_centroid 1)
    (marked_sep 0 3 (by decide)) (marked_sep 0 1 (by decide)) (marked_sep 3 1 (by decide))
    opp_far_C.1 opp_far_C.2.1 opp_far_C.2.2 hlo hhi

/-! ## The fifth discovery (§4.3) -/

/-- **Lemma B.**  If `m33 ia` is found last and `m33 ie` fifth, then
`1 + y ≤ V.F (m33 ie) < U`. -/
theorem fifth_bounds (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (hT : V.T < L33) (ia ie : Fin 6) (hne : ie ≠ ia)
    (hmax : ∀ k, V.F (m33 k) ≤ V.F (m33 ia))
    (hfifth : ∀ k, k ≠ ia → V.F (m33 k) ≤ V.F (m33 ie)) :
    1 + y33 ≤ V.F (m33 ie) ∧ V.F (m33 ie) < U33 := by
  classical
  have hv (p : Boundary33) : V.v p = p.val := congrFun hex p
  constructor
  · have fnd : ∀ k, ∃ i, V.run (m33 ia) i (V.F (m33 k)) = (m33 k).val := fun k => by
      obtain ⟨i, hi⟩ := (earlier_discovery_on_last_run V (m33 ia) (m33 k) (hmax k)).1
      exact ⟨i, by rw [hi, hv]⟩
    choose φ hφ using fnd
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := Finset.univ.erase ia) (t := (Finset.univ : Finset (Fin 2))) (f := φ) (n := 2)
      (fun _ _ => Finset.mem_univ _)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
    obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hj
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk₁ hk₂ hk₃
    have e1 : V.run (m33 ia) j (V.F (m33 k₁)) = (m33 k₁).val := hk₁.2 ▸ hφ k₁
    have e2 : V.run (m33 ia) j (V.F (m33 k₂)) = (m33 k₂).val := hk₂.2 ▸ hφ k₂
    have e3 : V.run (m33 ia) j (V.F (m33 k₃)) = (m33 k₃).val := hk₃.2 ▸ hφ k₃
    rcases three_same_finder_time V hc (m33 ia) (m33 k₁) (m33 k₂) (m33 k₃) j e1 e2 e3
      (marked_centroid _) (marked_centroid _) (marked_centroid _)
      (marked_sep _ _ h12) (marked_sep _ _ h13) (marked_sep _ _ h23) with h | h | h
    · exact h.trans (hfifth k₁ hk₁.1)
    · exact h.trans (hfifth k₂ hk₂.1)
    · exact h.trans (hfifth k₃ hk₃.1)
  · have k := two_unvisited_lower V (m33 ie) (m33 ia) (τ := V.F (m33 ie)) le_rfl (hmax ie)
    rw [hv, hv] at k
    have := marked_sep ie ia hne
    have hL : L33 = 1 + 4*y33 := rfl
    have hU : U33 = 1/2 + 4*y33 := rfl
    linarith

/-! ## Case 2 and Case 3a (§4.4) -/

/-- **Case 2**: the last discovery `pa` is a midpoint, and the three vertices are found before
`U`.  Two vertices have the same finder; the later one is found after `1 + 2y`, and Lemma V
applies to it. -/
theorem midpoint_last_lower (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (pa : Boundary33)
    (hA : V.F a33 ≤ V.F pa) (hB : V.F b33 ≤ V.F pa) (hC : V.F c33 ≤ V.F pa)
    (hD : V.F d33 ≤ V.F pa) (hE : V.F e33 ≤ V.F pa) (hF : V.F f33 ≤ V.F pa)
    (hAa : pa ≠ a33) (hBa : pa ≠ b33) (hCa : pa ≠ c33)
    (hUA : V.F a33 < U33) (hUB : V.F b33 < U33) (hUC : V.F c33 < U33) : L33 ≤ V.T := by
  have hv (p : Boundary33) : V.v p = p.val := congrFun hex p
  have hy := y33_bounds
  have fnd : ∀ q, V.F q ≤ V.F pa → ∃ i, V.run pa i (V.F q) = q.val := fun q hq => by
    obtain ⟨i, hi⟩ := (earlier_discovery_on_last_run V pa q hq).1
    exact ⟨i, by rw [hi, hv]⟩
  obtain ⟨iA, kA⟩ := fnd a33 hA
  obtain ⟨iB, kB⟩ := fnd b33 hB
  obtain ⟨iC, kC⟩ := fnd c33 hC
  have kA' : V.run pa iA (V.F a33) = l33A := kA
  have kB' : V.run pa iB (V.F b33) = l33B := kB
  have kC' : V.run pa iC (V.F c33) = l33C := kC
  have ha0 := (V.F_spec a33).1
  have hb0 := (V.F_spec b33).1
  have hc0 := (V.F_spec c33).1
  have LA := late_vertex_A V hex hc pa hA hB hF hC hAa
  have LB := late_vertex_B V hex hc pa hB hA hE hC hBa
  have LC := late_vertex_C V hex hc pa hC hA hD hB hCa
  have hsame : iA = iB ∨ iA = iC ∨ iB = iC := by
    fin_cases iA <;> fin_cases iB <;> fin_cases iC <;> simp
  rcases hsame with h | h | h
  · subst h
    rcases le_total (V.F a33) (V.F b33) with h | h
    · have k1 := start_eq33 V hc ha0 kA' dist_O_A33
      have k2 := hop_eq33 V ha0 h kA' kB' dist_A_B33
      exact LB (by linarith) hUB
    · have k1 := start_eq33 V hc hb0 kB' dist_O_B33
      have k2 := hop_eq33' V hb0 h kB' kA' dist_A_B33
      exact LA (by linarith) hUA
  · subst h
    rcases le_total (V.F a33) (V.F c33) with h | h
    · have k1 := start_eq33 V hc ha0 kA' dist_O_A33
      have k2 := hop_eq33 V ha0 h kA' kC' dist_A_C33
      exact LC (by linarith) hUC
    · have k1 := start_eq33 V hc hc0 kC' dist_O_C33
      have k2 := hop_eq33' V hc0 h kC' kA' dist_A_C33
      exact LA (by linarith) hUA
  · subst h
    rcases le_total (V.F b33) (V.F c33) with h | h
    · have k1 := start_eq33 V hc hb0 kB' dist_O_B33
      have k2 := hop_eq33 V hb0 h kB' kC' dist_B_C33
      exact LC (by linarith) hUC
    · have k1 := start_eq33 V hc hc0 kC' dist_O_C33
      have k2 := hop_eq33' V hc0 h kC' kB' dist_B_C33
      exact LB (by linarith) hUB

/-- **Case 3a**: the fifth discovery `pe` is a midpoint and the last `pa` is the opposite
vertex. -/
theorem case3a_lower (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (pa pe : Boundary33) (hea : V.F pe ≤ V.F pa) (hd : h33 ≤ dist pe.val pa.val)
    (hlo : 1 + y33 ≤ V.F pe) : L33 ≤ V.T := by
  have hv (p : Boundary33) : V.v p = p.val := congrFun hex p
  have k := two_unvisited_lower V pe pa (τ := V.F pe) le_rfl hea
  rw [hv, hv] at k
  have hh : h33 = 3*y33 := rfl
  have hL : L33 = 1 + 4*y33 := rfl
  linarith

/-! ## The thirty pairs `(fifth, last)` (§4.4, §4.11) -/

/-- The marked points `a33` and `b33` are distinct: `a33` is `m33 0` and `b33` is `m33 1`, and `m33` is injective, with `0 ≠ 1` as indices in `Fin 6`. -/
theorem ne33_ab : a33 ≠ b33 := m33_injective.ne (by decide : (0:Fin 6) ≠ 1)
/-- The marked points `a33` and `c33` are distinct: `a33` is `m33 0` and `c33` is `m33 2`, and `m33` is injective, with `0 ≠ 2` as indices in `Fin 6`. -/
theorem ne33_ac : a33 ≠ c33 := m33_injective.ne (by decide : (0:Fin 6) ≠ 2)
/-- The marked points `a33` and `d33` are distinct: `a33` is `m33 0` and `d33` is `m33 3`, and `m33` is injective, with `0 ≠ 3` as indices in `Fin 6`. -/
theorem ne33_ad : a33 ≠ d33 := m33_injective.ne (by decide : (0:Fin 6) ≠ 3)
/-- The marked points `a33` and `e33` are distinct: `a33` is `m33 0` and `e33` is `m33 4`, and `m33` is injective, with `0 ≠ 4` as indices in `Fin 6`. -/
theorem ne33_ae : a33 ≠ e33 := m33_injective.ne (by decide : (0:Fin 6) ≠ 4)
/-- The marked points `a33` and `f33` are distinct: `a33` is `m33 0` and `f33` is `m33 5`, and `m33` is injective, with `0 ≠ 5` as indices in `Fin 6`. -/
theorem ne33_af : a33 ≠ f33 := m33_injective.ne (by decide : (0:Fin 6) ≠ 5)
/-- The marked points `b33` and `a33` are distinct: `b33` is `m33 1` and `a33` is `m33 0`, and `m33` is injective, with `1 ≠ 0` as indices in `Fin 6`. -/
theorem ne33_ba : b33 ≠ a33 := m33_injective.ne (by decide : (1:Fin 6) ≠ 0)
/-- The marked points `b33` and `c33` are distinct: `b33` is `m33 1` and `c33` is `m33 2`, and `m33` is injective, with `1 ≠ 2` as indices in `Fin 6`. -/
theorem ne33_bc : b33 ≠ c33 := m33_injective.ne (by decide : (1:Fin 6) ≠ 2)
/-- The marked points `b33` and `d33` are distinct: `b33` is `m33 1` and `d33` is `m33 3`, and `m33` is injective, with `1 ≠ 3` as indices in `Fin 6`. -/
theorem ne33_bd : b33 ≠ d33 := m33_injective.ne (by decide : (1:Fin 6) ≠ 3)
/-- The marked points `b33` and `e33` are distinct: `b33` is `m33 1` and `e33` is `m33 4`, and `m33` is injective, with `1 ≠ 4` as indices in `Fin 6`. -/
theorem ne33_be : b33 ≠ e33 := m33_injective.ne (by decide : (1:Fin 6) ≠ 4)
/-- The marked points `b33` and `f33` are distinct: `b33` is `m33 1` and `f33` is `m33 5`, and `m33` is injective, with `1 ≠ 5` as indices in `Fin 6`. -/
theorem ne33_bf : b33 ≠ f33 := m33_injective.ne (by decide : (1:Fin 6) ≠ 5)
/-- The marked points `c33` and `a33` are distinct: `c33` is `m33 2` and `a33` is `m33 0`, and `m33` is injective, with `2 ≠ 0` as indices in `Fin 6`. -/
theorem ne33_ca : c33 ≠ a33 := m33_injective.ne (by decide : (2:Fin 6) ≠ 0)
theorem ne33_cb : c33 ≠ b33 := m33_injective.ne (by decide : (2:Fin 6) ≠ 1)
theorem ne33_cd : c33 ≠ d33 := m33_injective.ne (by decide : (2:Fin 6) ≠ 3)
theorem ne33_ce : c33 ≠ e33 := m33_injective.ne (by decide : (2:Fin 6) ≠ 4)
theorem ne33_cf : c33 ≠ f33 := m33_injective.ne (by decide : (2:Fin 6) ≠ 5)
theorem ne33_da : d33 ≠ a33 := m33_injective.ne (by decide : (3:Fin 6) ≠ 0)
theorem ne33_db : d33 ≠ b33 := m33_injective.ne (by decide : (3:Fin 6) ≠ 1)
theorem ne33_dc : d33 ≠ c33 := m33_injective.ne (by decide : (3:Fin 6) ≠ 2)
theorem ne33_de : d33 ≠ e33 := m33_injective.ne (by decide : (3:Fin 6) ≠ 4)
theorem ne33_df : d33 ≠ f33 := m33_injective.ne (by decide : (3:Fin 6) ≠ 5)
theorem ne33_ea : e33 ≠ a33 := m33_injective.ne (by decide : (4:Fin 6) ≠ 0)
theorem ne33_eb : e33 ≠ b33 := m33_injective.ne (by decide : (4:Fin 6) ≠ 1)
theorem ne33_ec : e33 ≠ c33 := m33_injective.ne (by decide : (4:Fin 6) ≠ 2)
theorem ne33_ed : e33 ≠ d33 := m33_injective.ne (by decide : (4:Fin 6) ≠ 3)
theorem ne33_ef : e33 ≠ f33 := m33_injective.ne (by decide : (4:Fin 6) ≠ 5)
theorem ne33_fa : f33 ≠ a33 := m33_injective.ne (by decide : (5:Fin 6) ≠ 0)
theorem ne33_fb : f33 ≠ b33 := m33_injective.ne (by decide : (5:Fin 6) ≠ 1)
theorem ne33_fc : f33 ≠ c33 := m33_injective.ne (by decide : (5:Fin 6) ≠ 2)
theorem ne33_fd : f33 ≠ d33 := m33_injective.ne (by decide : (5:Fin 6) ≠ 3)
theorem ne33_fe : f33 ≠ e33 := m33_injective.ne (by decide : (5:Fin 6) ≠ 4)
theorem m33_cases (k : Fin 6) :
    m33 k = a33 ∨ m33 k = b33 ∨ m33 k = c33 ∨ m33 k = d33 ∨ m33 k = e33 ∨ m33 k = f33 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- **The case analysis of Theorem 3.2**: `pa` is found last and `pe` fifth among the six
marked points, with `1 + y ≤ V.F pe < U`.  Fifteen pairs are Case 1 (`pe` a vertex), six are
Case 2, three are Case 3a and six are Case 3b. -/
theorem dispatch33 (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (pa pe : Boundary33)
    (hpa : pa = a33 ∨ pa = b33 ∨ pa = c33 ∨ pa = d33 ∨ pa = e33 ∨ pa = f33)
    (hpe : pe = a33 ∨ pe = b33 ∨ pe = c33 ∨ pe = d33 ∨ pe = e33 ∨ pe = f33)
    (hne : pe ≠ pa)
    (hA : V.F a33 ≤ V.F pa) (hB : V.F b33 ≤ V.F pa) (hC : V.F c33 ≤ V.F pa)
    (hD : V.F d33 ≤ V.F pa) (hE : V.F e33 ≤ V.F pa) (hF : V.F f33 ≤ V.F pa)
    (fA : a33 ≠ pa → V.F a33 ≤ V.F pe) (fB : b33 ≠ pa → V.F b33 ≤ V.F pe)
    (fC : c33 ≠ pa → V.F c33 ≤ V.F pe) (fD : d33 ≠ pa → V.F d33 ≤ V.F pe)
    (fE : e33 ≠ pa → V.F e33 ≤ V.F pe) (fF : f33 ≠ pa → V.F f33 ≤ V.F pe)
    (hlo : 1 + y33 ≤ V.F pe) (hhi : V.F pe < U33) : L33 ≤ V.T := by
  rcases hpa with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact late_vertex_B V hex hc _ hB hA hE hC ne33_ab hlo hhi
  · exact late_vertex_C V hex hc _ hC hA hD hB ne33_ac hlo hhi
  · exact case3_DA V hex hc ⟨(fC ne33_ca), (fB ne33_ba), (fE ne33_ea), (fF ne33_fa),
      hD, hlo, hhi⟩
  · exact case3_std V hex hc ⟨(fB ne33_ba), (fC ne33_ca), (fD ne33_da), (fF ne33_fa),
      hE, hlo, hhi⟩
  · exact case3a_lower V hex _ _ hF opp_far_A.2.1 hlo
  · exact late_vertex_A V hex hc _ hA hB hF hC ne33_ba hlo hhi
  · exact absurd rfl hne
  · exact late_vertex_C V hex hc _ hC hA hD hB ne33_bc hlo hhi
  · exact case3_DB V hex hc ⟨(fC ne33_cb), (fA ne33_ab), (fF ne33_fb), (fE ne33_eb),
      hD, hlo, hhi⟩
  · exact case3a_lower V hex _ _ hE opp_far_B.2.1 hlo
  · exact case3_FB V hex hc ⟨(fA ne33_ab), (fC ne33_cb), (fD ne33_db), (fE ne33_eb),
      hF, hlo, hhi⟩
  · exact late_vertex_A V hex hc _ hA hB hF hC ne33_ca hlo hhi
  · exact late_vertex_B V hex hc _ hB hA hE hC ne33_cb hlo hhi
  · exact absurd rfl hne
  · exact case3a_lower V hex _ _ hD opp_far_C.2.1 hlo
  · exact case3_EC V hex hc ⟨(fB ne33_bc), (fA ne33_ac), (fF ne33_fc), (fD ne33_dc),
      hE, hlo, hhi⟩
  · exact case3_FC V hex hc ⟨(fA ne33_ac), (fB ne33_bc), (fE ne33_ec), (fD ne33_dc),
      hF, hlo, hhi⟩
  · exact late_vertex_A V hex hc _ hA hB hF hC ne33_da hlo hhi
  · exact late_vertex_B V hex hc _ hB hA hE hC ne33_db hlo hhi
  · exact late_vertex_C V hex hc _ hC hA hD hB ne33_dc hlo hhi
  · exact absurd rfl hne
  · exact midpoint_last_lower V hex hc _ hA hB hC hD hE hF ne33_da ne33_db ne33_dc
      ((fA ne33_ad).trans_lt hhi) ((fB ne33_bd).trans_lt hhi) ((fC ne33_cd).trans_lt hhi)
  · exact midpoint_last_lower V hex hc _ hA hB hC hD hE hF ne33_da ne33_db ne33_dc
      ((fA ne33_ad).trans_lt hhi) ((fB ne33_bd).trans_lt hhi) ((fC ne33_cd).trans_lt hhi)
  · exact late_vertex_A V hex hc _ hA hB hF hC ne33_ea hlo hhi
  · exact late_vertex_B V hex hc _ hB hA hE hC ne33_eb hlo hhi
  · exact late_vertex_C V hex hc _ hC hA hD hB ne33_ec hlo hhi
  · exact midpoint_last_lower V hex hc _ hA hB hC hD hE hF ne33_ea ne33_eb ne33_ec
      ((fA ne33_ae).trans_lt hhi) ((fB ne33_be).trans_lt hhi) ((fC ne33_ce).trans_lt hhi)
  · exact absurd rfl hne
  · exact midpoint_last_lower V hex hc _ hA hB hC hD hE hF ne33_ea ne33_eb ne33_ec
      ((fA ne33_ae).trans_lt hhi) ((fB ne33_be).trans_lt hhi) ((fC ne33_ce).trans_lt hhi)
  · exact late_vertex_A V hex hc _ hA hB hF hC ne33_fa hlo hhi
  · exact late_vertex_B V hex hc _ hB hA hE hC ne33_fb hlo hhi
  · exact late_vertex_C V hex hc _ hC hA hD hB ne33_fc hlo hhi
  · exact midpoint_last_lower V hex hc _ hA hB hC hD hE hF ne33_fa ne33_fb ne33_fc
      ((fA ne33_af).trans_lt hhi) ((fB ne33_bf).trans_lt hhi) ((fC ne33_cf).trans_lt hhi)
  · exact midpoint_last_lower V hex hc _ hA hB hC hD hE hF ne33_fa ne33_fb ne33_fc
      ((fA ne33_af).trans_lt hhi) ((fB ne33_bf).trans_lt hhi) ((fC ne33_cf).trans_lt hhi)
  · exact absurd rfl hne
/-! ## Theorem 3.2 -/

/-- **Theorem 3.2** in the coordinates of the file: `L = 1 + 4y ≤ T`. -/
theorem theorem32_lower (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) : L33 ≤ V.T := by
  classical
  by_contra hn
  have hT : V.T < L33 := lt_of_not_ge hn
  obtain ⟨ia, -, hia⟩ := Finset.exists_max_image Finset.univ (fun k => V.F (m33 k))
    Finset.univ_nonempty
  have hne5 : (Finset.univ.erase ia).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
  obtain ⟨ie, hie, hiemax⟩ := Finset.exists_max_image (Finset.univ.erase ia)
    (fun k => V.F (m33 k)) hne5
  have hneq : ie ≠ ia := Finset.ne_of_mem_erase hie
  have hall : ∀ k, V.F (m33 k) ≤ V.F (m33 ia) := fun k => hia k (Finset.mem_univ k)
  have hfifth : ∀ k, k ≠ ia → V.F (m33 k) ≤ V.F (m33 ie) := fun k hk =>
    hiemax k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hf (k : Fin 6) : m33 k ≠ m33 ia → V.F (m33 k) ≤ V.F (m33 ie) := fun h =>
    hfifth k (fun h' => h (by rw [h']))
  obtain ⟨hlo, hhi⟩ := fifth_bounds V hex hc hT ia ie hneq hall hfifth
  exact hn (dispatch33 V hex hc (m33 ia) (m33 ie) (m33_cases ia) (m33_cases ie)
    (m33_injective.ne hneq) (hall 0) (hall 1) (hall 2) (hall 3) (hall 4) (hall 5)
    (hf 0) (hf 1) (hf 2) (hf 3) (hf 4) (hf 5) hlo hhi)

/-- **Theorem 3.2 of [Chuangpishit2020Triangles]**, as the premise of
`triangle_two_row_of_boundary_lower`: every family of runs of two face-to-face robots from
the centroid, one run for every exit on the boundary of the unit equilateral triangle, needs
time at least `1 + 2/√3`. -/
theorem triangle_boundary_lower :
    ∀ {k : ℕ} (V : VertexRuns {p : E // TriangleExit p} k), k = 2 →
      V.v = (fun p => p.val) → V.c = triangleCentroid → 1 + 2 / Real.sqrt 3 ≤ V.T := by
  intro k V hk hv hc
  subst hk
  rw [← lemma33_exact_constant]
  exact theorem32_lower V hv hc

/-- **The generated row**: two face-to-face robots from the centroid of the equilateral
triangle need `1 + 2/√3`. -/
theorem Chuangpishit2020Triangles_triangle_two_f2f_lower :
    Claims.evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0
      MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f
      MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f_assumptions :=
  triangle_two_row_of_boundary_lower triangle_boundary_lower

end MobilityMatters.Survey.EvacuationRows.TriangleTwoLower
