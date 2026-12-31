module

public import MobilityMatters.Survey.EvacuationRows.TriangleLemma32
public import MobilityMatters.Survey.EvacuationRows.TriangleSymmetry

@[expose] public section

/-!
# Lemmas 3.4 and 3.6 of [Chuangpishit2020Triangles], with two fixed witnesses

§4.8, §4.9 and §5.5 of `proof/triangle-theorem32-design.md`.

* `lemma34_core` (Lemma 3.4′): if `R1` is at `B`, `F`, `E` at their first-discovery times and
  `R2` at `C` at its first-discovery time, in the run of `A`, with `t_B, t_F ≤ t_E ≤ t_A` and
  `t_E < U`, then `L ≤ T`.  Nothing is assumed about `D` or about `1 + y ≤ t_E`.  The two
  witnesses are `P = side33 (1/3)` and `Q = ce33 (1/3)`, both with deadline `σ = 4y + 1/3`.
* `lemma34_lower` (Lemma 3.4): the standard position with `R1` finding `B`, `F` and `R2`
  finding `C`, `D`.
* `lemma36_lower` (Lemma 3.6): the standard position with `R1` finding `B` and `R2` finding
  `C`, `F`, `D`; it is Lemma 3.4′ for the mirror image `V^{ρ, swap}`.

The paper's Lemma 3.4 takes its witness at distance `0.3` from `B`, where its numerical claim
is false; one third works (§4.8 of the design).
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Hops with the distance in either orientation -/

theorem hop_ge33' (V : VertexRuns Boundary33 2) {a : Boundary33} {i : Fin 2} {s t d : ℝ}
    {P Q : E} (hs : 0 ≤ s) (hst : s ≤ t) (hP : V.run a i s = P) (hQ : V.run a i t = Q)
    (hd : d ≤ dist Q P) : s + d ≤ t :=
  hop_ge33 V hs hst hP hQ (hd.trans_eq (dist_comm _ _))

theorem hop_eq33 (V : VertexRuns Boundary33 2) {a : Boundary33} {i : Fin 2} {s t d : ℝ}
    {P Q : E} (hs : 0 ≤ s) (hst : s ≤ t) (hP : V.run a i s = P) (hQ : V.run a i t = Q)
    (hd : dist P Q = d) : s + d ≤ t :=
  hop_ge33 V hs hst hP hQ hd.symm.le

theorem hop_eq33' (V : VertexRuns Boundary33 2) {a : Boundary33} {i : Fin 2} {s t d : ℝ}
    {P Q : E} (hs : 0 ≤ s) (hst : s ≤ t) (hP : V.run a i s = P) (hQ : V.run a i t = Q)
    (hd : dist Q P = d) : s + d ≤ t :=
  hop_ge33' V hs hst hP hQ hd.symm.le

theorem start_eq33 (V : VertexRuns Boundary33 2) (hc : V.c = triangleCentroid)
    {a : Boundary33} {i : Fin 2} {t d : ℝ} {P : E} (ht : 0 ≤ t) (hP : V.run a i t = P)
    (hd : dist triangleCentroid P = d) : d ≤ t :=
  start_ge33 V hc ht hP hd.symm.le

/-! ## Lemma 3.4′ -/

/-- **Lemma 3.4′** (§4.8): the tour `B, F, E` of `R1` against `C` for `R2`. -/
theorem lemma34_core (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid)
    (hB : Hit33 V 0 b33) (hF : Hit33 V 0 f33) (hE : Hit33 V 0 e33) (hC : Hit33 V 1 c33)
    (hBE : V.F b33 ≤ V.F e33) (hFE : V.F f33 ≤ V.F e33) (hEA : V.F e33 ≤ V.F a33)
    (hEU : V.F e33 < U33) : L33 ≤ V.T := by
  by_contra hn
  have hT : V.T < L33 := lt_of_not_ge hn
  have hv (p : Boundary33) : V.v p = p.val := congrFun hex p
  have hy := y33_bounds
  have hL : L33 = 1 + 4*y33 := rfl
  have hU : V.F e33 < 1/2 + 4*y33 := hEU
  have hh : h33 = 3*y33 := rfl
  have hB' : V.run a33 0 (V.F b33) = l33B := hB
  have hF' : V.run a33 0 (V.F f33) = l33F := hF
  have hE' : V.run a33 0 (V.F e33) = l33E := hE
  have hC' : V.run a33 1 (V.F c33) = l33C := hC
  have hb0 := (V.F_spec b33).1
  have hf0 := (V.F_spec f33).1
  have hc0 := (V.F_spec c33).1
  have hBEd : dist l33B l33E = h33 := lemma33_marked_distances.2.2.1
  have hOB := start_eq33 V hc hb0 hB' dist_O_B33
  have hOC := start_eq33 V hc hc0 hC' dist_O_C33
  -- Step 1: `R1` is at `B`, `F`, `E` in this order
  have hBF : V.F b33 ≤ V.F f33 := by
    by_contra h
    push Not at h
    have h1 := start_eq33 V hc hf0 hF' dist_O_F33
    have h2 := hop_eq33' V hf0 h.le hF' hB' dist_B_F33
    have h3 := hop_eq33 V hb0 hBE hB' hE' hBEd
    linarith
  have hBF' := hop_eq33 V hb0 hBF hB' hF' dist_B_F33
  have hFE' := hop_eq33 V hf0 hFE hF' hE' dist_F_E33
  -- Step 2: `t_C < 4y`
  have hC4 : V.F c33 < 4*y33 := by
    by_contra h
    push Not at h
    have key := two_unvisited_lower V c33 a33 (τ := 4*y33) h (by linarith)
    rw [hv, hv] at key
    change 4*y33 + dist l33C l33A ≤ V.T at key
    rw [dist_comm, dist_A_C33] at key
    linarith
  -- Step 3: the witnesses `P` and `Q`
  have hσ0 : (0:ℝ) ≤ 4*y33 + 1/3 := by linarith
  have hA := A_unvisited_before V hex (s := 4*y33 + 1/3) (by linarith)
  obtain ⟨i, r, hr0, hrs, hrP⟩ := forced_visit33 V hex hT p33 hσ0
    (by change L33 ≤ _ + dist l33A (side33 (1/3)); rw [dist_A_p33]; linarith) hA
  change V.run a33 i r = side33 (1/3) at hrP
  obtain ⟨j, r', hr0', hrs', hrQ⟩ := forced_visit33 V hex hT q33 hσ0
    (by change L33 ≤ _ + dist l33A (ce33 (1/3)); rw [dist_A_P33]; linarith) hA
  change V.run a33 j r' = ce33 (1/3) at hrQ
  have dPC := dist_C_side33 (1/3)
  have dPE := dist_side_E33 (1/3)
  have dPF := dist_F_side33 (1/3)
  have dQF := dist_P_F33
  have dQB := dist_P_B33
  -- `R1` is not at `P` by `σ`
  have hi : i = 1 := by
    fin_cases i
    · exfalso
      have hOP := start_eq33 V hc hr0 hrP dist_O_p33
      rcases le_total r (V.F b33) with h1 | h1
      · have k1 := hop_eq33 V hr0 h1 hrP hB' dist_p33_B
        linarith
      · rcases le_total r (V.F f33) with h2 | h2
        · have k1 := hop_eq33' V hb0 h1 hB' hrP dist_p33_B
          have k2 := hop_ge33' V hr0 h2 hrP hF' dPF
          linarith
        · have k1 := hop_ge33 V hf0 h2 hF' hrP dPF
          have k2 := hop_ge33 V hr0 (by linarith) hrP hE' dPE
          linarith
    · rfl
  -- `R1` is not at `Q` by `σ`
  have hj : j = 1 := by
    fin_cases j
    · exfalso
      have hOQ := start_eq33 V hc hr0' hrQ dist_O_P33
      rcases le_total r' (V.F b33) with h1 | h1
      · have k1 := hop_ge33 V hr0' h1 hrQ hB' dQB
        linarith
      · rcases le_total r' (V.F f33) with h2 | h2
        · have k1 := hop_ge33' V hb0 h1 hB' hrQ dQB
          have k2 := hop_ge33 V hr0' h2 hrQ hF' dQF
          linarith
        · have k1 := hop_ge33' V hf0 h2 hF' hrQ dQF
          have k2 := hop_eq33 V hr0' (by linarith) hrQ hE' dist_q33_E
          linarith
    · rfl
  subst hi hj
  -- `R2` cannot visit `C`, `P` and `Q` in time
  have hOP := start_eq33 V hc hr0 hrP dist_O_p33
  have hOQ := start_eq33 V hc hr0' hrQ dist_O_P33
  rcases le_total r (V.F c33) with h1 | h1
  · have k1 := hop_ge33' V hr0 h1 hrP hC' dPC
    linarith
  · rcases le_total r' (V.F c33) with h2 | h2
    · have k1 := hop_eq33' V hr0' h2 hrQ hC' dist_C_P33
      have k2 := hop_ge33 V hc0 h1 hC' hrP dPC
      linarith
    · rcases le_total r' r with h3 | h3
      · have k1 := hop_eq33 V hc0 h2 hC' hrQ dist_C_P33
        have k2 := hop_eq33' V hr0' h3 hrQ hrP dist_p33_q33
        linarith
      · have k1 := hop_ge33 V hc0 h1 hC' hrP dPC
        have k2 := hop_eq33 V hr0 h3 hrP hrQ dist_p33_q33
        linarith

/-- **Lemma 3.4** (§4.8): the standard position, `R1` finds `B` and `F`, `R2` finds `C` and
`D`.  The hypothesis on `D` is not used. -/
theorem lemma34_lower (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
    (hB : Hit33 V 0 b33) (hF : Hit33 V 0 f33)
    (hC : Hit33 V 1 c33) (_hD : Hit33 V 1 d33) : L33 ≤ V.T :=
  lemma34_core V H.exits H.centroid hB hF H.hitE hC H.b_le H.f_le H.e_le H.e_upper

/-! ## Lemma 3.6 -/

/-- **Lemma 3.6** (§4.9): the standard position, `R1` finds `B`, `R2` finds `C`, `F` and `D`.
After Steps 1–3 it is Lemma 3.4′ for the mirror image `V^{ρ, swap}` (reflection in the axis
through `A`, robots exchanged), whose tour `B, F, E` is the tour `C, F, D` of `R2`. -/
theorem lemma36_lower (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
    (hB : Hit33 V 0 b33) (hC : Hit33 V 1 c33)
    (hF : Hit33 V 1 f33) (hD : Hit33 V 1 d33) : L33 ≤ V.T := by
  by_contra hn
  have hT : V.T < L33 := lt_of_not_ge hn
  have hex := H.exits
  have hc := H.centroid
  have hv (p : Boundary33) : V.v p = p.val := congrFun hex p
  have hy := y33_bounds
  have hL : L33 = 1 + 4*y33 := rfl
  have hU : V.F e33 < 1/2 + 4*y33 := H.e_upper
  have hEl : 1 + y33 ≤ V.F e33 := H.e_lower
  have hh : h33 = 3*y33 := rfl
  have hC' : V.run a33 1 (V.F c33) = l33C := hC
  have hF' : V.run a33 1 (V.F f33) = l33F := hF
  have hD' : V.run a33 1 (V.F d33) = l33D := hD
  have hc0 := (V.F_spec c33).1
  have hd0 := (V.F_spec d33).1
  have hCD : dist l33C l33D = h33 := lemma33_marked_distances.2.2.2.2.2.1
  -- Step 1: `t_C < 4y`
  have hC4 : V.F c33 < 4*y33 := by
    by_contra h
    push Not at h
    have key := two_unvisited_lower V c33 a33 (τ := 4*y33) h (by linarith [H.e_le])
    rw [hv, hv] at key
    change 4*y33 + dist l33C l33A ≤ V.T at key
    rw [dist_comm, dist_A_C33] at key
    linarith
  -- Step 2: `t_C ≤ t_D`
  have hCDle : V.F c33 ≤ V.F d33 := by
    by_contra h
    push Not at h
    have k1 := start_eq33 V hc hd0 hD' dist_O_D33
    have k2 := hop_eq33' V hd0 h.le hD' hC' hCD
    linarith
  -- Step 3: `t_F ≤ t_D`
  have hFD : V.F f33 ≤ V.F d33 := by
    by_contra h
    push Not at h
    have k1 := start_eq33 V hc hc0 hC' dist_O_C33
    have k2 := hop_eq33 V hc0 hCDle hC' hD' hCD
    have k3 := hop_eq33 V hd0 h.le hD' hF' dist_D_F33
    linarith [H.f_le]
  -- Step 4: Lemma 3.4′ for the mirror image
  have key := lemma34_core (mirBCswapV V hex hc) rfl rfl
    (transport33_hit V hex hc _ _ _ _ _ _ _ mirBCb_a (by rw [mirBCb_b]; exact hC))
    (transport33_hit V hex hc _ _ _ _ _ _ _ mirBCb_a (by rw [mirBCb_f]; exact hF))
    (transport33_hit V hex hc _ _ _ _ _ _ _ mirBCb_a (by rw [mirBCb_e]; exact hD))
    (transport33_hit V hex hc _ _ _ _ _ _ _ mirBCb_a (by rw [mirBCb_c]; exact hB))
    (by rw [transport33_F, transport33_F, mirBCb_b, mirBCb_e]; exact hCDle)
    (by rw [transport33_F, transport33_F, mirBCb_f, mirBCb_e]; exact hFD)
    (by rw [transport33_F, transport33_F, mirBCb_e, mirBCb_a]; exact H.d_le.trans H.e_le)
    (by rw [transport33_F, mirBCb_e]; exact lt_of_le_of_lt H.d_le H.e_upper)
  rw [transport33_T] at key
  exact hn key

end MobilityMatters.Survey.EvacuationRows.TriangleTwoLower
