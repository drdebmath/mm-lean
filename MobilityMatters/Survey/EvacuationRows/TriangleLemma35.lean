module

public import MobilityMatters.Survey.EvacuationRows.TriangleLemma34

@[expose] public section

/-!
# Lemma 3.5 of [Chuangpishit2020Triangles], with three fixed witnesses

§4.10 and §5.5 of `proof/triangle-theorem32-design.md`.  In the standard position, if `R1`
finds `B` and `D` and `R2` finds `C` and `F`, then `L ≤ T`.

The witnesses are `W = base33 (23/100)` (deadline `4y + 1/10`), `R = side33 (23/40)` (on `DA`,
`|DR| = 3/40`, deadline `4y + 23/40`) and `S = ce33 (47/100)` (on `CE`, `|SE| = 3/100`,
deadline `4y + 47/100`).  `R1` must visit `W` and loses `9/200`; then it can visit neither `R`
nor `S` in time, so `R2` visits `C`, `F`, `R`, `S`, which is too long.  All arithmetic uses the
enclosure `0.2886 < y < 0.2887` (`y33_tight`).

The paper's constants (`|DR| = 0.05`, `t_D ≥ 1.13155`) do not support its step; see §4.10,
Remark 2, of the design.
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The geometry of the three witnesses -/

theorem base33_eq' (x : ℝ) : base33 x = (!₂[x, 0] : E) := rfl

section Geometry35

open Polygons

theorem d35_OW : 79/200 ≤ dist triangleCentroid (base33 (23/100)) := by
  rw [centroid33_eq, base33_eq']; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_AW : 9/10 ≤ dist l33A (base33 (23/100)) := by
  rw [l33A_eq, base33_eq']; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_WD : 43/100 ≤ dist (base33 (23/100)) l33D := by
  rw [l33D_eq, base33_eq']; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_BW : dist l33B (base33 (23/100)) = 23/100 := by
  rw [dist_comm]; exact lemma33_base_B_distance (by norm_num)
theorem d35_CW : dist l33C (base33 (23/100)) = 77/100 := by
  rw [l33C_eq, base33_eq']; exact dist_pt_eq33 (by norm_num) (by ring)

theorem d35_BR : dist l33B (side33 (23/40)) = 23/40 := by
  rw [dist_comm]; exact lemma33_side_B_distance (by norm_num)
theorem d35_RD : dist (side33 (23/40)) l33D = 3/40 := by
  rw [side33_eq, l33D_eq]; exact dist_pt_eq33 (by norm_num) (by nlinarith [sqrt3_sq])
theorem d35_RE : 467/1000 ≤ dist (side33 (23/40)) l33E := by
  rw [side33_eq, l33E_eq]; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_FR : 107/200 ≤ dist l33F (side33 (23/40)) := by
  rw [side33_eq, l33F_eq]; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_CR : 43/50 ≤ dist l33C (side33 (23/40)) := by
  rw [side33_eq, l33C_eq]; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_AR : dist l33A (side33 (23/40)) = 17/40 := by
  rw [dist_A_side33 (by norm_num)]; norm_num

theorem d35_OS : 29/100 ≤ dist triangleCentroid (ce33 (47/100)) := by
  rw [centroid33_eq, ce33_eq]; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_SB : 43/50 ≤ dist (ce33 (47/100)) l33B := by
  rw [ce33_eq, l33B_eq]; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_DS : 103/200 ≤ dist l33D (ce33 (47/100)) := by
  rw [ce33_eq, l33D_eq]; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_FS : 97/200 ≤ dist l33F (ce33 (47/100)) := by
  rw [ce33_eq, l33F_eq]; apply le_dist_pt33; nlinarith [sqrt3_sq]
theorem d35_CS : dist l33C (ce33 (47/100)) = 47/100 := by
  rw [ce33_eq, l33C_eq]; exact dist_pt_eq33 (by norm_num) (by nlinarith [sqrt3_sq])
theorem d35_SE : dist (ce33 (47/100)) l33E = 3/100 := by
  rw [ce33_eq, l33E_eq]; exact dist_pt_eq33 (by norm_num) (by nlinarith [sqrt3_sq])
theorem d35_AS : dist l33A (ce33 (47/100)) = 53/100 := by
  rw [ce33_eq, l33A_eq]; exact dist_pt_eq33 (by norm_num) (by nlinarith [sqrt3_sq])
theorem d35_SR : 121/250 ≤ dist (ce33 (47/100)) (side33 (23/40)) := by
  rw [ce33_eq, side33_eq]; apply le_dist_pt33; nlinarith [sqrt3_sq]

end Geometry35

/-- `W = base33 (23/100)`. -/
noncomputable def w35 : Boundary33 := ⟨base33 (23/100), base33_frontier ⟨by norm_num, by norm_num⟩⟩
/-- `R = side33 (23/40)`. -/
noncomputable def r35 : Boundary33 := ⟨side33 (23/40), side33_frontier ⟨by norm_num, by norm_num⟩⟩
/-- `S = ce33 (47/100)`. -/
noncomputable def s35 : Boundary33 := ⟨ce33 (47/100), ce33_frontier ⟨by norm_num, by norm_num⟩⟩

/-! ## Lemma 3.5 -/

/-- **Lemma 3.5** (§4.10).  In the standard position, if `R1` finds `B` and `D` and `R2` finds
`C` and `F`, the deadline is at least `L = 1 + 2/√3`. -/
theorem lemma35_lower (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
    (hB : Hit33 V 0 b33) (hD : Hit33 V 0 d33)
    (hC : Hit33 V 1 c33) (hF : Hit33 V 1 f33) : L33 ≤ V.T := by
  by_contra hn
  have hT : V.T < L33 := lt_of_not_ge hn
  have hex := H.exits
  have hc := H.centroid
  have hv (p : Boundary33) : V.v p = p.val := congrFun hex p
  have hy := y33_tight
  have hL : L33 = 1 + 4*y33 := rfl
  have hU : V.F e33 < 1/2 + 4*y33 := H.e_upper
  have hEl : 1 + y33 ≤ V.F e33 := H.e_lower
  have hEA : V.F e33 ≤ V.F a33 := H.e_le
  have hh : h33 = 3*y33 := rfl
  have hB' : V.run a33 0 (V.F b33) = l33B := hB
  have hD' : V.run a33 0 (V.F d33) = l33D := hD
  have hE' : V.run a33 0 (V.F e33) = l33E := H.hitE
  have hC' : V.run a33 1 (V.F c33) = l33C := hC
  have hF' : V.run a33 1 (V.F f33) = l33F := hF
  have hb0 := (V.F_spec b33).1
  have hd0 := (V.F_spec d33).1
  have hc0 := (V.F_spec c33).1
  have hf0 := (V.F_spec f33).1
  have he0 := (V.F_spec e33).1
  obtain ⟨-, hDB, hBE, hAE, -, -, -, -, -⟩ := lemma33_marked_distances
  have hOB := start_eq33 V hc hb0 hB' dist_O_B33
  have hOC := start_eq33 V hc hc0 hC' dist_O_C33
  have hOF := start_eq33 V hc hf0 hF' dist_O_F33
  -- Step 1: the order of `R1`
  have hBD : V.F b33 ≤ V.F d33 := by
    by_contra h
    push Not at h
    have k1 := start_eq33 V hc hd0 hD' dist_O_D33
    have k2 := hop_eq33 V hd0 h.le hD' hB' hDB
    have k3 := hop_eq33 V hb0 H.b_le hB' hE' hBE
    linarith
  have hBD' := hop_eq33 V hb0 hBD hB' hD' dist_B_D33
  have hDE' := hop_eq33 V hd0 H.d_le hD' hE' dist_D_E33
  -- Step 2: the deadlines of `C` and `F`
  have hC4 : V.F c33 < 4*y33 := by
    by_contra h
    push Not at h
    have key := two_unvisited_lower V c33 a33 (τ := 4*y33) h (by linarith)
    rw [hv, hv] at key
    change 4*y33 + dist l33C l33A ≤ V.T at key
    rw [dist_comm, dist_A_C33] at key
    linarith
  have hF1 : V.F f33 < 1 + y33 := by
    by_contra h
    push Not at h
    have key := two_unvisited_lower V f33 a33 (τ := 1 + y33) h (by linarith)
    rw [hv, hv] at key
    change 1 + y33 + dist l33F l33A ≤ V.T at key
    rw [dist_comm, dist_A_F33] at key
    linarith
  -- Step 3: `R1` visits `W` early, and loses `9/200`
  have hdelay : 2*y33 + 1/2 + 9/200 ≤ V.F d33 := by
    have hsW : (0:ℝ) ≤ 4*y33 + 1/10 := by linarith
    have hA := A_unvisited_before V hex (s := 4*y33 + 1/10) (by linarith)
    obtain ⟨i, r, hr0, hrs, hrW⟩ := forced_visit33 V hex hT w35 hsW
      (by change L33 ≤ _ + dist l33A (base33 (23/100)); linarith [d35_AW]) hA
    change V.run a33 i r = base33 (23/100) at hrW
    have hOW := start_ge33 V hc hr0 hrW d35_OW
    fin_cases i
    · rcases le_total r (V.F b33) with h1 | h1
      · have k1 := hop_eq33' V hr0 h1 hrW hB' d35_BW
        linarith
      · rcases le_total r (V.F d33) with h2 | h2
        · have k1 := hop_eq33 V hb0 h1 hB' hrW d35_BW
          have k2 := hop_ge33 V hr0 h2 hrW hD' d35_WD
          linarith
        · have k1 := hop_ge33' V hd0 h2 hD' hrW d35_WD
          linarith
    · exfalso
      rcases le_total r (V.F c33) with h1 | h1
      · have k1 := hop_eq33' V hr0 h1 hrW hC' d35_CW
        linarith
      · have k1 := hop_eq33 V hc0 h1 hC' hrW d35_CW
        linarith
  -- No robot is at `A` by `σ_R = 4y + 23/40`
  have hAR : ∀ i t, 0 ≤ t → t ≤ 4*y33 + 23/40 → V.run a33 i t ≠ l33A := by
    intro i t ht0 hts hit
    have htA := (V.F_spec a33).2.2 i t ht0 (by rw [hv]; exact hit)
    fin_cases i
    · have k1 := hop_eq33' V he0 (by linarith) hE' hit hAE
      linarith
    · rcases le_total (V.F c33) (V.F f33) with h1 | h1
      · have k1 := hop_eq33 V hc0 h1 hC' hF' dist_C_F33
        have k2 := hop_eq33 V hf0 (by linarith [H.f_le]) hF' hit ((dist_comm _ _).trans dist_A_F33)
        linarith
      · have k1 := hop_eq33' V hf0 h1 hF' hC' dist_C_F33
        have k2 := hop_eq33 V hc0 (by linarith [H.c_le]) hC' hit ((dist_comm _ _).trans dist_A_C33)
        linarith
  -- Step 4: `R2` must visit `R`
  obtain ⟨rR, hrR0, hrRs, hrR⟩ : ∃ t, 0 ≤ t ∧ t ≤ 4*y33 + 23/40 ∧
      V.run a33 1 t = side33 (23/40) := by
    obtain ⟨i, r, hr0, hrs, hrR⟩ := forced_visit33 V hex hT r35 (s := 4*y33 + 23/40) (by linarith)
      (by change L33 ≤ _ + dist l33A (side33 (23/40)); rw [d35_AR]; linarith) hAR
    change V.run a33 i r = side33 (23/40) at hrR
    fin_cases i
    · exfalso
      have hOR := start_ge33 V hc hr0 hrR (lemma33_centroid_side_lower (23/40))
      rcases le_total r (V.F b33) with h1 | h1
      · have k1 := hop_eq33' V hr0 h1 hrR hB' d35_BR
        linarith
      · rcases le_total r (V.F d33) with h2 | h2
        · have k1 := hop_eq33 V hb0 h1 hB' hrR d35_BR
          have k2 := hop_eq33 V hr0 h2 hrR hD' d35_RD
          linarith
        · rcases le_total r (V.F e33) with h3 | h3
          · have k1 := hop_eq33' V hd0 h2 hD' hrR d35_RD
            have k2 := hop_ge33 V hr0 h3 hrR hE' d35_RE
            linarith
          · have k1 := hop_ge33' V he0 h3 hE' hrR d35_RE
            linarith
    · exact ⟨r, hr0, hrs, hrR⟩
  -- Step 5: `R2` must visit `S`
  obtain ⟨rS, hrS0, hrSs, hrS⟩ : ∃ t, 0 ≤ t ∧ t ≤ 4*y33 + 47/100 ∧
      V.run a33 1 t = ce33 (47/100) := by
    obtain ⟨i, r, hr0, hrs, hrS⟩ := forced_visit33 V hex hT s35 (s := 4*y33 + 47/100) (by linarith)
      (by change L33 ≤ _ + dist l33A (ce33 (47/100)); rw [d35_AS]; linarith)
      (fun i t ht0 hts => hAR i t ht0 (by linarith))
    change V.run a33 i r = ce33 (47/100) at hrS
    fin_cases i
    · exfalso
      have hOS := start_ge33 V hc hr0 hrS d35_OS
      rcases le_total r (V.F b33) with h1 | h1
      · have k1 := hop_ge33 V hr0 h1 hrS hB' d35_SB
        linarith
      · rcases le_total r (V.F d33) with h2 | h2
        · have k1 := hop_ge33' V hb0 h1 hB' hrS d35_SB
          have k2 := hop_ge33' V hr0 h2 hrS hD' d35_DS
          linarith
        · rcases le_total r (V.F e33) with h3 | h3
          · have k1 := hop_ge33 V hd0 h2 hD' hrS d35_DS
            have k2 := hop_eq33 V hr0 h3 hrS hE' d35_SE
            linarith
          · have k1 := hop_eq33' V he0 h3 hE' hrS d35_SE
            linarith
    · exact ⟨r, hr0, hrs, hrS⟩
  -- Step 6: `R2` cannot visit `C`, `F`, `R`, `S` in time
  have hOR := start_ge33 V hc hrR0 hrR (lemma33_centroid_side_lower (23/40))
  have hOS := start_ge33 V hc hrS0 hrS d35_OS
  have dCR := dist_C_side33 (23/40)
  rcases le_total rR (V.F c33) with h1 | h1
  · have k1 := hop_ge33' V hrR0 h1 hrR hC' dCR
    linarith
  rcases le_total rR (V.F f33) with h2 | h2
  · have k1 := hop_ge33 V hc0 h1 hC' hrR d35_CR
    have k2 := hop_ge33' V hrR0 h2 hrR hF' d35_FR
    linarith
  rcases le_total (V.F c33) (V.F f33) with hCF | hCF
  · have kCF := hop_eq33 V hc0 hCF hC' hF' dist_C_F33
    rcases le_total rS (V.F c33) with s1 | s1
    · -- row 1: `S, C, F, R`
      have k1 := hop_eq33' V hrS0 s1 hrS hC' d35_CS
      have k2 := hop_ge33 V hf0 h2 hF' hrR d35_FR
      linarith
    rcases le_total rS (V.F f33) with s2 | s2
    · -- row 2: `C, S, F`
      have k1 := hop_eq33 V hc0 s1 hC' hrS d35_CS
      have k2 := hop_ge33' V hrS0 s2 hrS hF' d35_FS
      linarith
    rcases le_total rS rR with s3 | s3
    · -- row 3: `C, F, S, R`
      have k1 := hop_ge33 V hf0 s2 hF' hrS d35_FS
      have k2 := hop_ge33 V hrS0 s3 hrS hrR d35_SR
      linarith
    · -- row 4: `C, F, R, S`
      have k1 := hop_ge33 V hf0 h2 hF' hrR d35_FR
      have k2 := hop_ge33' V hrR0 s3 hrR hrS d35_SR
      linarith
  · have kFC := hop_eq33' V hf0 hCF hF' hC' dist_C_F33
    rcases le_total rS (V.F f33) with s1 | s1
    · -- row 5: `S, F, C`
      have k1 := hop_ge33' V hrS0 s1 hrS hF' d35_FS
      linarith
    rcases le_total rS (V.F c33) with s2 | s2
    · -- row 6: `F, S, C`
      have k1 := hop_ge33 V hf0 s1 hF' hrS d35_FS
      have k2 := hop_eq33' V hrS0 s2 hrS hC' d35_CS
      linarith
    rcases le_total rS rR with s3 | s3
    · -- row 7: `F, C, S, R`
      have k1 := hop_eq33 V hc0 s2 hC' hrS d35_CS
      have k2 := hop_ge33 V hrS0 s3 hrS hrR d35_SR
      linarith
    · -- row 8: `F, C, R, S`
      have k1 := hop_ge33 V hc0 h1 hC' hrR d35_CR
      have k2 := hop_ge33' V hrR0 s3 hrR hrS d35_SR
      linarith

end MobilityMatters.Survey.EvacuationRows.TriangleTwoLower
