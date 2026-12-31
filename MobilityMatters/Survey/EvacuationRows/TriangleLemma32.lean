module

public import MobilityMatters.Survey.EvacuationRows.TriangleTools

@[expose] public section

/-!
# Lemma 3.2 of [Chuangpishit2020Triangles], with a fixed witness

§4.7 and §5.5 of `proof/triangle-theorem32-design.md`.  In the standard position
(`MidpointVertex33 V`: `A` found last, `E` found fifth by `R1`, `1 + y ≤ t_E < U`), if `R2`
finds `B`, `D` and `F` and `R1` finds `C`, then `L ≤ T`.

The paper uses "the closest point to `B` on `BD` not visited by `R2` before `F`", which need
not exist.  The repair uses one fixed boundary point, `P = side33 (1/3)` (one third of the way
from `B` to `A`), whose deadline `σ = 4y + 1/3` satisfies `σ + |AP| = L`: below `L`, some robot
must be at `P` by `σ` (`forced_visit33`), and neither can.

This file also has the geometry of the two witnesses `P = side33 (1/3)` and
`Q = ce33 (1/3)` used again in Lemma 3.4, and the helper `hop_ge33`.
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## A hop along a run -/

/-- **P1, additive form**: a robot at `P` at the time `s` and at `Q` at the later time `t`,
with `d ≤ |PQ|`, has `s + d ≤ t`. -/
theorem hop_ge33 (V : VertexRuns Boundary33 2) {a : Boundary33} {i : Fin 2} {s t d : ℝ}
    {P Q : E} (hs : 0 ≤ s) (hst : s ≤ t) (hP : V.run a i s = P) (hQ : V.run a i t = Q)
    (hd : d ≤ dist P Q) : s + d ≤ t := by
  have := hop33 V hs hst hP hQ
  linarith

/-- **P1 from the start, additive form.** -/
theorem start_ge33 (V : VertexRuns Boundary33 2) (hc : V.c = triangleCentroid)
    {a : Boundary33} {i : Fin 2} {t d : ℝ} {P : E} (ht : 0 ≤ t) (hP : V.run a i t = P)
    (hd : d ≤ dist triangleCentroid P) : d ≤ t := by
  have := from_centroid33 V hc ht hP
  linarith

/-! ## The witnesses `P = side33 (1/3)` and `Q = ce33 (1/3)` -/

theorem side33_third : side33 (1/3) = (!₂[1/6, Real.sqrt 3 / 6] : E) := by
  rw [side33_eq]; congr 1; norm_num; ring

theorem dist_O_p33 : dist triangleCentroid (side33 (1/3)) = 1/3 := by
  rw [centroid33_eq, side33_third]
  exact dist_pt_eq33 (by norm_num) (by ring)

theorem dist_p33_B : dist (side33 (1/3)) l33B = 1/3 :=
  lemma33_side_B_distance (by norm_num)

theorem dist_p33_D : dist (side33 (1/3)) l33D = 1/6 := by
  rw [side33_third, l33D_eq]
  exact dist_pt_eq33 (by norm_num) (by linear_combination (1/144 : ℝ) * Polygons.sqrt3_sq)

theorem dist_A_p33 : dist l33A (side33 (1/3)) = 2/3 := by
  rw [dist_A_side33 (by norm_num)]; norm_num

/-- Every point of the line `AB` is at least `h/2` from `F`. -/
theorem dist_F_side33 (u : ℝ) : h33 / 2 ≤ dist l33F (side33 u) := by
  rw [l33F_eq, side33_eq]
  apply le_dist_pt33
  unfold h33 y33
  have hs := Polygons.sqrt3_sq
  have hsu : Real.sqrt 3 ^ 2 * u ^ 2 = 3 * u ^ 2 := by rw [hs]
  nlinarith [sq_nonneg (u - 1/4)]

theorem dist_q33_E : dist (ce33 (1/3)) l33E = 1/6 := by
  rw [ce33_third, l33E_eq]
  exact dist_pt_eq33 (by norm_num) (by linear_combination (1/144 : ℝ) * Polygons.sqrt3_sq)

theorem dist_p33_q33 : dist (side33 (1/3)) (ce33 (1/3)) = 2/3 := by
  rw [side33_third, ce33_third]
  exact dist_pt_eq33 (by norm_num) (by ring)

/-- `P = side33 (1/3)` as a boundary point. -/
noncomputable def p33 : Boundary33 := ⟨side33 (1/3), side33_frontier ⟨by norm_num, by norm_num⟩⟩

/-- `Q = ce33 (1/3)` as a boundary point. -/
noncomputable def q33 : Boundary33 := ⟨ce33 (1/3), ce33_frontier ⟨by norm_num, by norm_num⟩⟩

/-! ## Lemma 3.2 -/

/-- **Lemma 3.2** (§4.7).  In the standard position, if `R2` finds `B`, `D` and `F` and `R1`
finds `C`, the deadline is at least `L = 1 + 2/√3`. -/
theorem lemma32_lower (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
    (hB : Hit33 V 1 b33) (hD : Hit33 V 1 d33) (hF : Hit33 V 1 f33)
    (hC : Hit33 V 0 c33) : L33 ≤ V.T := by
  by_contra hn
  have hT : V.T < L33 := lt_of_not_ge hn
  have hex := H.exits
  have hc := H.centroid
  have hv (p : Boundary33) : V.v p = p.val := congrFun hex p
  have hy := y33_bounds
  have hylo := lemma33_y_lower
  have hL : L33 = 1 + 4*y33 := rfl
  have hU : V.F e33 < 1/2 + 4*y33 := H.e_upper
  have hEl : 1 + y33 ≤ V.F e33 := H.e_lower
  have hh : h33 = 3*y33 := rfl
  have hB' : V.run a33 1 (V.F b33) = l33B := hB
  have hD' : V.run a33 1 (V.F d33) = l33D := hD
  have hF' : V.run a33 1 (V.F f33) = l33F := hF
  have hC' : V.run a33 0 (V.F c33) = l33C := hC
  have hE' : V.run a33 0 (V.F e33) = l33E := H.hitE
  have hb0 := (V.F_spec b33).1
  have hd0 := (V.F_spec d33).1
  have hf0 := (V.F_spec f33).1
  have hc0 := (V.F_spec c33).1
  have he0 := (V.F_spec e33).1
  have hDE : V.F d33 ≤ V.F e33 := H.d_le
  have hEA : V.F e33 ≤ V.F a33 := H.e_le
  obtain ⟨-, hDB, hBE, hAE, -, -, -, -, -⟩ := lemma33_marked_distances
  -- Step 1: `t_B < y + 1/2`
  have step1 : V.F b33 < y33 + 1/2 := by
    by_contra h1
    push Not at h1
    have key := visit_then_far_exit V a33 b33 0 he0 hE'
      (by rw [hv]; change V.F e33 < V.F a33 + dist l33A l33E; rw [hAE]; linarith)
      (by rw [hv]; change V.F e33 < V.F b33 + dist l33B l33E; rw [hBE]; linarith)
    rw [hv] at key
    change V.F e33 + dist l33E l33B ≤ V.T at key
    rw [dist_comm, hBE] at key
    linarith
  -- Step 2: `R2` is at `B`, `F`, `D` in this order
  have hOB := start_ge33 V hc hb0 hB' (le_of_eq dist_O_B33.symm)
  have hBF : V.F b33 ≤ V.F f33 := by
    by_contra h
    push Not at h
    have h1 := start_ge33 V hc hf0 hF' (le_of_eq dist_O_F33.symm)
    have h2 := hop_ge33 V hf0 h.le hF' hB' (le_of_eq (by rw [dist_comm, dist_B_F33]))
    linarith
  have hBD : V.F b33 ≤ V.F d33 := by
    by_contra h
    push Not at h
    have h1 := start_ge33 V hc hd0 hD' (le_of_eq dist_O_D33.symm)
    have h2 := hop_ge33 V hd0 h.le hD' hB' (le_of_eq hDB.symm)
    linarith
  have hFD : V.F f33 ≤ V.F d33 := by
    by_contra h
    push Not at h
    have h1 := hop_ge33 V hb0 hBD hB' hD' (le_of_eq dist_B_D33.symm)
    have h2 := hop_ge33 V hd0 h.le hD' hF' (le_of_eq dist_D_F33.symm)
    have key := two_unvisited_lower V f33 a33 (τ := 1 + y33) (by linarith) (by linarith)
    rw [hv, hv] at key
    change 1 + y33 + dist l33F l33A ≤ V.T at key
    rw [dist_comm, dist_A_F33] at key
    linarith
  have hBF' := hop_ge33 V hb0 hBF hB' hF' (le_of_eq dist_B_F33.symm)
  have hFD' := hop_ge33 V hf0 hFD hF' hD' (le_of_eq (by rw [dist_comm, dist_D_F33]))
  have hOC := start_ge33 V hc hc0 hC' (le_of_eq dist_O_C33.symm)
  -- Step 3: the witness `P`
  have hσ0 : (0:ℝ) ≤ 4*y33 + 1/3 := by linarith
  have hA := A_unvisited_before V hex (s := 4*y33 + 1/3) (by linarith)
  obtain ⟨i, r, hr0, hrs, hrP⟩ := forced_visit33 V hex hT p33 hσ0
    (by change L33 ≤ _ + dist l33A (side33 (1/3)); rw [dist_A_p33]; linarith) hA
  change V.run a33 i r = side33 (1/3) at hrP
  have hOP := start_ge33 V hc hr0 hrP (le_of_eq dist_O_p33.symm)
  have dPC := dist_C_side33 (1/3)
  have dPE := dist_side_E33 (1/3)
  have dPF := dist_F_side33 (1/3)
  fin_cases i
  · -- `R1` is not at `P` by `σ`
    rcases le_total r (V.F c33) with hrc | hcr
    · have h1 := hop_ge33 V hr0 hrc hrP hC' (dPC.trans_eq (dist_comm _ _))
      have h2 := hop_ge33 V hc0 H.c_le hC' hE' (le_of_eq dist_C_E33.symm)
      linarith
    · have h1 := hop_ge33 V hc0 hcr hC' hrP dPC
      have h2 := hop_ge33 V hr0 (by linarith) hrP hE' dPE
      linarith
  · -- `R2` is not at `P` by `σ`
    rcases le_total r (V.F b33) with hrb | hbr
    · have h1 := hop_ge33 V hr0 hrb hrP hB' (le_of_eq dist_p33_B.symm)
      linarith
    · rcases le_total r (V.F f33) with hrf | hfr
      · have h1 := hop_ge33 V hb0 hbr hB' hrP (le_of_eq (by rw [dist_comm, dist_p33_B]))
        have h2 := hop_ge33 V hr0 hrf hrP hF' (dPF.trans_eq (dist_comm _ _))
        linarith
      · have h1 := hop_ge33 V hf0 hfr hF' hrP dPF
        have h2 := hop_ge33 V hr0 (by linarith) hrP hD' (le_of_eq dist_p33_D.symm)
        linarith

end MobilityMatters.Survey.EvacuationRows.TriangleTwoLower
