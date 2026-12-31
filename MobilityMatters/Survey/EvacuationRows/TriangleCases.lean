module

public import MobilityMatters.Survey.EvacuationRows.TriangleLemma35

@[expose] public section

/-!
# Theorem 3.2 of [Chuangpishit2020Triangles]: the standard position and its images

§4.5, §4.6 and §5.5 of `proof/triangle-theorem32-design.md`.

* `chain2_33`, `chain3_33`, `three_same_finder_time`: a robot that is at two (three) marked
  points has walked at least `y + 1/2` (`1 + y`) by the last of the times.
* `case3_R1`: the standard position (`MidpointVertex33 V`, `R1` finds `E`) gives `L ≤ T`, by
  the sixteen assignments of the finders of `B, C, D, F` (§4.6): eight by `same_finder_BC`, three
  impossible (`R1_CD_impossible`, `R1_BDF_impossible`), and Lemmas 3.2–3.6.
* `case3_std`: the same when the finder of `E` is `R2` (exchange the robots, `swapV`).
* `case3_EC`, `case3_DA`, `case3_DB`, `case3_FC`, `case3_FB`: the other five pairs
  `(fifth, last)` of Case 3b, by the reflections (`mirBCV`, `mirACV`), as in the table of §4.5.
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Visits of several marked points by one robot -/

/-- A robot at `P` and then at `Q`, with `|OP| ≥ y` and `|PQ| ≥ 1/2`, is at `Q` after
`y + 1/2`. -/
theorem chain2_33 (V : VertexRuns Boundary33 2) (hc : V.c = triangleCentroid)
    {a : Boundary33} {i : Fin 2} {s t : ℝ} {P Q : E} (hs : 0 ≤ s) (hst : s ≤ t)
    (hP : V.run a i s = P) (hQ : V.run a i t = Q)
    (hOP : y33 ≤ dist triangleCentroid P) (hPQ : 1/2 ≤ dist P Q) : y33 + 1/2 ≤ t := by
  have k1 := start_ge33 V hc hs hP hOP
  have k2 := hop_ge33 V hs hst hP hQ hPQ
  linarith

/-- A robot at `P`, `Q`, `R` in this order, with `|OP| ≥ y`, `|PQ|, |QR| ≥ 1/2`, is at `R`
after `1 + y`. -/
theorem chain3_33 (V : VertexRuns Boundary33 2) (hc : V.c = triangleCentroid)
    {a : Boundary33} {i : Fin 2} {s t u : ℝ} {P Q R : E} (hs : 0 ≤ s) (hst : s ≤ t)
    (htu : t ≤ u) (hP : V.run a i s = P) (hQ : V.run a i t = Q) (hR : V.run a i u = R)
    (hOP : y33 ≤ dist triangleCentroid P) (hPQ : 1/2 ≤ dist P Q) (hQR : 1/2 ≤ dist Q R) :
    1 + y33 ≤ u := by
  have k1 := chain2_33 V hc hs hst hP hQ hOP hPQ
  have k2 := hop_ge33 V (hs.trans hst) htu hQ hR hQR
  linarith

/-- **Three marked points with the same finder** (the core of Lemma B): one of the three
first-discovery times is at least `1 + y`. -/
theorem three_same_finder_time (V : VertexRuns Boundary33 2) (hc : V.c = triangleCentroid)
    (a p q r : Boundary33) (i : Fin 2)
    (hp : V.run a i (V.F p) = p.val) (hq : V.run a i (V.F q) = q.val)
    (hr : V.run a i (V.F r) = r.val)
    (hOp : y33 ≤ dist triangleCentroid p.val) (hOq : y33 ≤ dist triangleCentroid q.val)
    (hOr : y33 ≤ dist triangleCentroid r.val)
    (hpq : 1/2 ≤ dist p.val q.val) (hpr : 1/2 ≤ dist p.val r.val)
    (hqr : 1/2 ≤ dist q.val r.val) :
    1 + y33 ≤ V.F p ∨ 1 + y33 ≤ V.F q ∨ 1 + y33 ≤ V.F r := by
  have hp0 := (V.F_spec p).1
  have hq0 := (V.F_spec q).1
  have hr0 := (V.F_spec r).1
  have hqp := hpq.trans_eq (dist_comm _ _)
  have hrp := hpr.trans_eq (dist_comm _ _)
  have hrq := hqr.trans_eq (dist_comm _ _)
  rcases le_total (V.F p) (V.F q) with h1 | h1 <;> rcases le_total (V.F q) (V.F r) with h2 | h2 <;>
    rcases le_total (V.F p) (V.F r) with h3 | h3
  · exact Or.inr (Or.inr (chain3_33 V hc hp0 h1 h2 hp hq hr hOp hpq hqr))
  · exact Or.inr (Or.inr (chain3_33 V hc hp0 h1 h2 hp hq hr hOp hpq hqr))
  · exact Or.inr (Or.inl (chain3_33 V hc hp0 h3 h2 hp hr hq hOp hpr hrq))
  · exact Or.inr (Or.inl (chain3_33 V hc hr0 h3 h1 hr hp hq hOr hrp hpq))
  · exact Or.inr (Or.inr (chain3_33 V hc hq0 h1 h3 hq hp hr hOq hqp hpr))
  · exact Or.inl (chain3_33 V hc hq0 h2 h3 hq hr hp hOq hqr hrp)
  · exact Or.inl (chain3_33 V hc hr0 h2 h1 hr hq hp hOr hrq hqp)
  · exact Or.inl (chain3_33 V hc hr0 h2 h1 hr hq hp hOr hrq hqp)

/-! ## The sixteen assignments (§4.6) -/

section Standard

variable (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
include H

/-- (i) `B` and `C` have the same finder. -/
theorem same_finder_BC (i : Fin 2) (hB : Hit33 V i b33) (hC : Hit33 V i c33) :
    L33 ≤ V.T := by
  have hex := H.exits
  have hc := H.centroid
  have hv (p : Boundary33) : V.v p = p.val := congrFun hex p
  have hy := y33_bounds
  have h3 := lemma33_height_lt_one
  have hh : h33 = 3*y33 := rfl
  have hL : L33 = 1 + 4*y33 := rfl
  have hB' : V.run a33 i (V.F b33) = l33B := hB
  have hC' : V.run a33 i (V.F c33) = l33C := hC
  have hb0 := (V.F_spec b33).1
  have hc0 := (V.F_spec c33).1
  have hA := H.e_lower.trans H.e_le
  rcases le_total (V.F b33) (V.F c33) with h | h
  · have k1 := start_eq33 V hc hb0 hB' dist_O_B33
    have k2 := hop_eq33 V hb0 h hB' hC' dist_B_C33
    have k := two_unvisited_lower V c33 a33 (τ := 1 + y33) (by linarith) hA
    rw [hv, hv] at k
    change 1 + y33 + dist l33C l33A ≤ V.T at k
    rw [dist_comm, dist_A_C33] at k
    linarith
  · have k1 := start_eq33 V hc hc0 hC' dist_O_C33
    have k2 := hop_eq33' V hc0 h hC' hB' dist_B_C33
    have k := two_unvisited_lower V b33 a33 (τ := 1 + y33) (by linarith) hA
    rw [hv, hv] at k
    change 1 + y33 + dist l33B l33A ≤ V.T at k
    rw [dist_comm, dist_A_B33] at k
    linarith

/-- (ii) `R1` cannot find `C`, `D` and `E`. -/
theorem R1_CD_impossible (hC : Hit33 V 0 c33) (hD : Hit33 V 0 d33) : False := by
  have hc := H.centroid
  have hy := y33_bounds
  have hh : h33 = 3*y33 := rfl
  have hU : V.F e33 < 1/2 + 4*y33 := H.e_upper
  have hC' : V.run a33 0 (V.F c33) = l33C := hC
  have hD' : V.run a33 0 (V.F d33) = l33D := hD
  have hE' : V.run a33 0 (V.F e33) = l33E := H.hitE
  have hc0 := (V.F_spec c33).1
  have hd0 := (V.F_spec d33).1
  have hCD : dist l33C l33D = h33 := lemma33_marked_distances.2.2.2.2.2.1
  rcases le_total (V.F c33) (V.F d33) with h | h
  · have k1 := start_eq33 V hc hc0 hC' dist_O_C33
    have k2 := hop_eq33 V hc0 h hC' hD' hCD
    have k3 := hop_eq33 V hd0 H.d_le hD' hE' dist_D_E33
    linarith
  · have k1 := start_eq33 V hc hd0 hD' dist_O_D33
    have k2 := hop_eq33' V hd0 h hD' hC' hCD
    have k3 := hop_eq33 V hc0 H.c_le hC' hE' dist_C_E33
    linarith

/-- (iii) `R1` cannot find `B`, `D`, `F` and `E`. -/
theorem R1_BDF_impossible (hB : Hit33 V 0 b33) (hD : Hit33 V 0 d33) (hF : Hit33 V 0 f33) :
    False := by
  have hc := H.centroid
  have hy := y33_bounds
  have h3 := lemma33_height_lt_one
  have hh := half_le_h33
  have hU : V.F e33 < 1/2 + 4*y33 := H.e_upper
  have hE' : V.run a33 0 (V.F e33) = l33E := H.hitE
  obtain ⟨hAB, hAC, hAD, hAE, hAF, hBC, hBD, hBE, hBF, hCD, hCE, hCF, hDE, hDF, hEF⟩ :=
    marked_sep_list
  have hyl : y33 ≤ 2 * y33 := by linarith
  have key := three_same_finder_time V hc a33 b33 d33 f33 0 hB hD hF
    (by change y33 ≤ dist triangleCentroid l33B; rw [dist_O_B33]; exact hyl)
    (by change y33 ≤ dist triangleCentroid l33D; rw [dist_O_D33])
    (by change y33 ≤ dist triangleCentroid l33F; rw [dist_O_F33]) hBD hBF hDF
  have hBE' : dist l33B l33E = h33 := lemma33_marked_distances.2.2.1
  rcases key with k | k | k
  · have k2 := hop_eq33 V (V.F_spec b33).1 H.b_le hB hE' hBE'
    linarith
  · have k2 := hop_eq33 V (V.F_spec d33).1 H.d_le hD hE' dist_D_E33
    linarith
  · have k2 := hop_eq33 V (V.F_spec f33).1 H.f_le hF hE' dist_F_E33
    linarith

end Standard

/-- A marked point found no later than `A` has a finder in the run of `A`. -/
theorem finder_on_A (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (p : Boundary33) (hp : V.F p ≤ V.F a33) : ∃ i, Hit33 V i p := by
  obtain ⟨i, hi⟩ := (earlier_discovery_on_last_run V a33 p hp).1
  refine ⟨i, ?_⟩
  unfold Hit33
  rw [hi, hex]

/-- **The standard position** (§4.6): `A` found last, `E` fifth, by `R1`. -/
theorem case3_R1 (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V) : L33 ≤ V.T := by
  have hex := H.exits
  obtain ⟨iB, hB⟩ := finder_on_A V hex b33 (H.b_le.trans H.e_le)
  obtain ⟨iC, hC⟩ := finder_on_A V hex c33 (H.c_le.trans H.e_le)
  obtain ⟨iD, hD⟩ := finder_on_A V hex d33 (H.d_le.trans H.e_le)
  obtain ⟨iF, hF⟩ := finder_on_A V hex f33 (H.f_le.trans H.e_le)
  fin_cases iB <;> fin_cases iC <;> fin_cases iD <;> fin_cases iF
  all_goals first
    | exact same_finder_BC V H _ hB hC
    | exact (R1_CD_impossible V H hC hD).elim
    | exact (R1_BDF_impossible V H hB hD hF).elim
    | exact lemma32_lower V H hB hD hF hC
    | exact lemma33_lower V ⟨H, hB, hD, hC, hF⟩
    | exact lemma34_lower V H hB hF hC hD
    | exact lemma35_lower V H hB hD hC hF
    | exact lemma36_lower V H hB hC hF hD

/-- **Case 3b, the pair `(E, A)`**: `E` found fifth and `A` last; either robot may find `E`. -/
theorem case3_std (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (H : Flag33 V a33 b33 c33 d33 e33 f33) : L33 ≤ V.T := by
  obtain ⟨i, hE⟩ := finder_on_A V hex e33 H.e_le
  fin_cases i
  · exact case3_R1 V (MidpointVertex33.of_flag hex hc H hE)
  · have key := case3_R1 (swapV V hex hc)
      (MidpointVertex33.of_flag rfl rfl (Flag33.transport (e := id) H)
        (transport33_hit V hex hc id id swap2 _ _ _ _ rfl hE))
    exact key

/-- The pair `(E, C)`: `V^{ρ'}` is in the standard position. -/
theorem case3_EC (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (H : Flag33 V c33 b33 a33 f33 e33 d33) : L33 ≤ V.T :=
  case3_std (mirACV V hex hc) rfl rfl (Flag33.transport (by
    rw [mirACb_a, mirACb_b, mirACb_c, mirACb_d, mirACb_e, mirACb_f]; exact H))

/-- The pair `(D, A)`: `V^ρ` is in the standard position. -/
theorem case3_DA (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (H : Flag33 V a33 c33 b33 e33 d33 f33) : L33 ≤ V.T :=
  case3_std (mirBCV V hex hc) rfl rfl (Flag33.transport (by
    rw [mirBCb_a, mirBCb_b, mirBCb_c, mirBCb_d, mirBCb_e, mirBCb_f]; exact H))

/-- The pair `(D, B)`: `V^ρ` is the case `(E, C)`. -/
theorem case3_DB (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (H : Flag33 V b33 c33 a33 f33 d33 e33) : L33 ≤ V.T :=
  case3_EC (mirBCV V hex hc) rfl rfl (Flag33.transport (by
    rw [mirBCb_a, mirBCb_b, mirBCb_c, mirBCb_d, mirBCb_e, mirBCb_f]; exact H))

/-- The pair `(F, C)`: `V^{ρ'}` is the case `(D, A)`. -/
theorem case3_FC (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (H : Flag33 V c33 a33 b33 e33 f33 d33) : L33 ≤ V.T :=
  case3_DA (mirACV V hex hc) rfl rfl (Flag33.transport (by
    rw [mirACb_a, mirACb_b, mirACb_c, mirACb_d, mirACb_e, mirACb_f]; exact H))

/-- The pair `(F, B)`: `V^{ρ'}` is the case `(D, B)`. -/
theorem case3_FB (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (H : Flag33 V b33 a33 c33 d33 f33 e33) : L33 ≤ V.T :=
  case3_DB (mirACV V hex hc) rfl rfl (Flag33.transport (by
    rw [mirACb_a, mirACb_b, mirACb_c, mirACb_d, mirACb_e, mirACb_f]; exact H))

end MobilityMatters.Survey.EvacuationRows.TriangleTwoLower
