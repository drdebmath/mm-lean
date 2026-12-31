module

public import MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

@[expose] public section

/-!
# Lemma 3.3 of [Chuangpishit2020Triangles], repaired

The repaired proof is `proof/triangle-lemma33-repair.md` (§3–§4); its Lean interface is §5.
Two face-to-face robots start at the centroid `O` of the unit equilateral triangle.  In the
relabelling of the report, `A = l33A`, `B = l33B`, `C = l33C` are the vertices, `D, E, F` the
midpoints of `AB, AC, BC`, robot `0` is `R1` (it discovers `C, F, E`) and robot `1` is `R2`
(it discovers `B, D`); the reference run is the run `a33` of the exit `A`.  The conclusion is
`lemma33_lower : L33 ≤ V.T` with `L33 = 1 + 4y = 1 + 2/√3`.

## Where the sixteen lemmas of §5.2 are

The §5.1 declarations (`Boundary33`, `l33A … l33F`, `y33`, `h33`, `L33`, `U33`, `tau33`,
`base33`, `side33`, `ce33`, `radius33`, `lineDistance33`, `a33 … f33`, `Hit33`,
`MidpointVertex33`, `Case33`) and lemmas 2, 3, 4, 6, 7, 8, 10, 11, 12 and 13 were already
proved in `TriangleTwoLower.lean`, in this namespace (commit `dab7e5ea`); declaring them again
here would clash, so this file imports them.  This file adds the rest:

| § 5.2 | Lean name | file |
|---|---|---|
| 1 | `lemma33_geometry` (bundle; pieces in both files) | here |
| 2 | `unvisited_reference_to_own`, `two_unvisited_on_reference` | `TriangleTwoLower` |
| 3 | `agree_through_visit_of_cone_gaps` | `TriangleTwoLower` |
| 4 | `lemma33_B_before_D` | `TriangleTwoLower` |
| 5 | `lemma33_C_before_F_impossible` | here |
| 6 | `lemma33_base_covered_before_tau` | `TriangleTwoLower` |
| 7 | `lemma33_C_run_at_D`, `lemma33_D_before_tau`, `lemma33_ordered_visit_times` | `TriangleTwoLower` |
| 8 | `lemma33_shared_base_point`, `lemma33_shared_base_time` | `TriangleTwoLower` |
| 9 | `lemma33_R1_avoids_AB_through_E` (and `lemma33_R1_avoids_line_through_E`) | here |
| 10 | `lemma33_useful_C_divergence` | `TriangleTwoLower` |
| 11 | `lemma33_max_AB_before` | `TriangleTwoLower` |
| 12 | `lemma33_path_charge`, `lemma33_combined_charge` | `TriangleTwoLower` |
| 13 | `lemma33_detour_arithmetic` | `TriangleTwoLower` |
| 14 | `lemma33_two_unvisited_witness` | here |
| 15 | `lemma33_F_before_C_impossible` | here |
| 16 | `lemma33_lower` | here |
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Lemma 1: coordinates and geometry -/

theorem l33A_eq : l33A = (!₂[1/2, Real.sqrt 3 / 2] : E) := rfl
theorem l33B_eq : l33B = (!₂[0, 0] : E) := rfl
theorem l33C_eq : l33C = (!₂[1, 0] : E) := rfl
theorem l33D_eq : l33D = (!₂[1/4, Real.sqrt 3 / 4] : E) := rfl
theorem l33E_eq : l33E = (!₂[3/4, Real.sqrt 3 / 4] : E) := rfl
theorem l33F_eq : l33F = (!₂[1/2, 0] : E) := rfl
theorem centroid33_eq : triangleCentroid = (!₂[1/2, Real.sqrt 3 / 6] : E) := rfl

theorem side33_eq (u : ℝ) : side33 u = (!₂[u/2, u * (Real.sqrt 3 / 2)] : E) := by
  ext i; fin_cases i <;> simp [side33, l33A, triangleC, PiLp.smul_apply, smul_eq_mul]
  ring

theorem side33_one : side33 1 = l33A := by
  simp [side33]

/-- The fixed witness of §4.2: the point of `CE` one third of the way from `C` to `A`. -/
theorem ce33_third : ce33 (1/3) = (!₂[5/6, Real.sqrt 3 / 6] : E) := by
  ext i; fin_cases i <;>
    simp [ce33, l33A, l33C, triangleC, triangleB, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] <;> ring

theorem ce33_eq (z : ℝ) : ce33 z = (!₂[1 - z/2, z * (Real.sqrt 3 / 2)] : E) := by
  ext i; fin_cases i <;>
    simp [ce33, l33A, l33C, triangleC, triangleB, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
  ring

theorem le_dist_pt33 {a b c d L : ℝ} (h : L ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2) :
    L ≤ dist (!₂[a, b] : E) !₂[c, d] := by
  rw [Polygons.dist_pt]
  exact (le_abs_self L).trans (Real.abs_le_sqrt h)

theorem dist_pt_eq33 {a b c d r : ℝ} (hr : 0 ≤ r) (h : (a - c) ^ 2 + (b - d) ^ 2 = r ^ 2) :
    dist (!₂[a, b] : E) !₂[c, d] = r :=
  Polygons.dist_of_sq hr (Polygons.dist_pt _ _ _ _) h

/-- `3/2 < √3 < 7/4`, in the form used below. -/
theorem y33_bounds : 1/4 < y33 ∧ y33 < 7/24 := by
  have hs := Real.sqrt_nonneg 3
  have hs2 := Polygons.sqrt3_sq
  unfold y33
  constructor <;> nlinarith

theorem dist_O_C33 : dist triangleCentroid l33C = 2 * y33 := by
  rw [show l33C = triangleB from rfl, Polygons.dist_GB]; unfold y33; ring

theorem dist_O_B33 : dist triangleCentroid l33B = 2 * y33 := by
  rw [show l33B = triangleA from rfl, Polygons.dist_GA]; unfold y33; ring

theorem dist_C_E33 : dist l33C l33E = 1/2 := by
  rw [l33C_eq, l33E_eq]
  exact dist_pt_eq33 (by norm_num) (by linear_combination (1/16 : ℝ) * Polygons.sqrt3_sq)

theorem dist_C_F33 : dist l33C l33F = 1/2 := lemma33_marked_distances.2.2.2.2.2.2.1
theorem dist_F_E33 : dist l33F l33E = 1/2 := lemma33_marked_distances.2.2.2.2.2.2.2.1
theorem dist_B_D33 : dist l33B l33D = 1/2 := lemma33_marked_distances.2.2.2.2.1

theorem l33C_ne_l33F : l33C ≠ l33F := by
  intro h
  have := dist_C_F33
  rw [h, dist_self] at this
  norm_num at this

/-- Distance along `AB` from `A`. -/
theorem dist_A_side33 {w : ℝ} (hw : w ≤ 1) : dist l33A (side33 w) = 1 - w := by
  rw [l33A_eq, side33_eq]
  exact dist_pt_eq33 (by linarith)
    (by linear_combination ((1 - w) ^ 2 / 4) * Polygons.sqrt3_sq)

/-- Every point of the line `AB` is at least the height `h` from `C`. -/
theorem dist_C_side33 (u : ℝ) : h33 ≤ dist l33C (side33 u) := by
  rw [l33C_eq, side33_eq]
  apply le_dist_pt33
  unfold h33 y33
  have hs := Polygons.sqrt3_sq
  have hsu : Real.sqrt 3 ^ 2 * u ^ 2 = 3 * u ^ 2 := by rw [hs]
  nlinarith [sq_nonneg (u - 1/2)]

/-- Every point of the line `AB` is at least `h/2` from `E`. -/
theorem dist_side_E33 (u : ℝ) : h33 / 2 ≤ dist (side33 u) l33E := by
  rw [l33E_eq, side33_eq]
  apply le_dist_pt33
  unfold h33 y33
  have hs := Polygons.sqrt3_sq
  have hsu : Real.sqrt 3 ^ 2 * u ^ 2 = 3 * u ^ 2 := by rw [hs]
  have hsu1 : Real.sqrt 3 ^ 2 * u = 3 * u := by rw [hs]
  nlinarith [sq_nonneg (u - 3/4)]

theorem dist_O_P33 : dist triangleCentroid (ce33 (1/3)) = 1/3 := by
  rw [centroid33_eq, ce33_third]
  exact dist_pt_eq33 (by norm_num) (by ring)

theorem dist_C_P33 : dist l33C (ce33 (1/3)) = 1/3 := by
  rw [l33C_eq, ce33_third]
  exact dist_pt_eq33 (by norm_num) (by linear_combination (1/36 : ℝ) * Polygons.sqrt3_sq)

theorem dist_A_P33 : dist l33A (ce33 (1/3)) = 2/3 := by
  rw [l33A_eq, ce33_third]
  exact dist_pt_eq33 (by norm_num) (by linear_combination (1/9 : ℝ) * Polygons.sqrt3_sq)

theorem dist_P_F33 : h33 / 2 ≤ dist (ce33 (1/3)) l33F := by
  rw [ce33_third, l33F_eq]
  apply le_dist_pt33
  unfold h33 y33
  nlinarith [Polygons.sqrt3_sq]

theorem dist_P_B33 : h33 ≤ dist (ce33 (1/3)) l33B := by
  rw [ce33_third, l33B_eq]
  apply le_dist_pt33
  unfold h33 y33
  nlinarith [Polygons.sqrt3_sq]

theorem dist_P_D33 : 7/12 ≤ dist (ce33 (1/3)) l33D := by
  rw [ce33_third, l33D_eq]
  apply le_dist_pt33
  nlinarith [Polygons.sqrt3_sq]

/-- Every point of the segment `CE` (`z ∈ [0, 1/2]`) is at least `h/2` from `F`. -/
theorem dist_CE_F33 (z : ℝ) : h33 / 2 ≤ dist (ce33 z) l33F := by
  rw [ce33_eq, l33F_eq]
  apply le_dist_pt33
  unfold h33 y33
  have hs := Polygons.sqrt3_sq
  have hsz : Real.sqrt 3 ^ 2 * z ^ 2 = 3 * z ^ 2 := by rw [hs]
  nlinarith [sq_nonneg (z - 1/4)]

/-- Every point of the segment `CE` (`z ∈ [0, 1/2]`) is at least `1/2` from `D`.  (Beyond
`E`, on `EA`, this fails: `ce33 (3/4)` is at `√3/4 < 1/2` from `D`.) -/
theorem dist_CE_D33 {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) (1/2)) : 1/2 ≤ dist (ce33 z) l33D := by
  rw [ce33_eq, l33D_eq]
  apply le_dist_pt33
  have hs := Polygons.sqrt3_sq
  have hsz : Real.sqrt 3 ^ 2 * z ^ 2 = 3 * z ^ 2 := by rw [hs]
  have hsz1 : Real.sqrt 3 ^ 2 * z = 3 * z := by rw [hs]
  nlinarith [mul_nonneg (show 0 ≤ 1/2 - z by linarith [hz.2]) (show 0 ≤ 1 - z by linarith [hz.2])]

/-- **Lemma 1** of §5.2, bundled: the constants, the inequalities of §3.2, the boundary
memberships, and the fixed witness `ce33 (1/3)` of §4.2. -/
theorem lemma33_geometry :
    L33 = 1 + 2 / Real.sqrt 3 ∧ 0 < 1/2 - 3*y33/2 ∧
    (∀ x ∈ Set.Icc (0:ℝ) (1/2),
      y33 ≤ radius33 x ∧ radius33 x+x ≤ y33+1/2 ∧ radius33 x+x/2 ≤ 2*y33) ∧
    (∀ x u : ℝ, u-x/2 ≤ dist (base33 x) (side33 u)) ∧
    (∀ x u : ℝ, 1/2 ≤ u → h33/2 ≤ dist (base33 x) (side33 u)) ∧
    (∀ (M : E) (u : ℝ), lineDistance33 M ≤ dist (side33 u) M) ∧
    (∀ M : E, h33 ≤ dist l33C M + lineDistance33 M) ∧
    (∀ u : ℝ, y33 ≤ dist triangleCentroid (side33 u) ∧ h33 ≤ dist l33C (side33 u) ∧
      h33/2 ≤ dist (side33 u) l33E) ∧
    (∀ x : ℝ, h33/2 ≤ dist l33D (base33 x)) ∧
    (∀ z ∈ Set.Icc (0:ℝ) (1/2), h33/2 ≤ dist (ce33 z) l33F ∧ 1/2 ≤ dist (ce33 z) l33D) ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, TriangleExit (base33 x)) ∧
    (∀ u ∈ Set.Icc (0:ℝ) 1, TriangleExit (side33 u)) ∧
    (∀ z ∈ Set.Icc (0:ℝ) 1, TriangleExit (ce33 z)) ∧
    dist triangleCentroid (ce33 (1/3)) = 1/3 ∧ dist l33C (ce33 (1/3)) = 1/3 ∧
    dist l33A (ce33 (1/3)) = 2/3 ∧ (1/3:ℝ) ∈ Set.Icc (0:ℝ) (1/2) ∧ dist l33C l33E = 1/2 ∧
    (dist triangleCentroid l33D = y33 ∧ dist l33D l33B = 1/2 ∧
      dist l33B l33E = h33 ∧ dist l33A l33E = 1/2 ∧
      dist l33B l33D = 1/2 ∧ dist l33C l33D = h33 ∧
      dist l33C l33F = 1/2 ∧ dist l33F l33E = 1/2 ∧
      dist l33A l33D = 1/2) :=
  ⟨lemma33_exact_constant, lemma33_positive_margin, fun _ hx => lemma33_radius_bounds hx,
    lemma33_base_side_projection, fun x u hu => lemma33_base_side_height x u hu,
    lemma33_line_side_distance, lemma33_line_height,
    fun u => ⟨lemma33_centroid_side_lower u, dist_C_side33 u, dist_side_E33 u⟩,
    lemma33_base_D_height, fun z hz => ⟨dist_CE_F33 z, dist_CE_D33 hz⟩,
    fun _ hx => base33_frontier hx, fun _ hu => side33_frontier hu,
    fun _ hz => ce33_frontier hz, dist_O_P33, dist_C_P33, dist_A_P33,
    ⟨by norm_num, by norm_num⟩, dist_C_E33, lemma33_marked_distances⟩

/-- A robot at `P` at the time `s` and at `Q` at the later time `t`. -/
theorem hop33 (V : VertexRuns Boundary33 2) {a : Boundary33} {i : Fin 2} {s t : ℝ} {P Q : E}
    (hs : 0 ≤ s) (hst : s ≤ t) (hP : V.run a i s = P) (hQ : V.run a i t = Q) :
    dist P Q ≤ t - s := by
  have h := V.gap (a := a) (i := i) hs hst
  rw [hP, hQ] at h
  exact h

/-! ## Lemma 5: the order `C, F, E` (§4.2) -/

/-- **Lemma 5** (§4.2).  With `C` before `F`, the fixed boundary point `P = ce33 (1/3)` and
the exit `A` are both unvisited in the reference run through `s = 1/3 + 4y = L - |AP|`. -/
theorem lemma33_C_before_F_impossible (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hT : V.T < L33) (hBD : V.F b33 < V.F d33) (hCF : V.F c33 < V.F f33) : False := by
  have hv (p : Boundary33) : V.v p = p.val := congrFun H.exits p
  have hy := y33_bounds
  have hU : V.F e33 < 1/2 + 4*y33 := H.e_upper
  have hO : ∀ i, V.run a33 i 0 = triangleCentroid := fun i => (V.start a33 i).trans H.centroid
  have hC : V.run a33 0 (V.F c33) = l33C := H.hitC
  have hF : V.run a33 0 (V.F f33) = l33F := H.hitF
  have hE : V.run a33 0 (V.F e33) = l33E := H.hitE
  have hB : V.run a33 1 (V.F b33) = l33B := H.hitB
  have hD : V.run a33 1 (V.F d33) = l33D := H.hitD
  have hc0 := (V.F_spec c33).1
  have hf0 := (V.F_spec f33).1
  have hb0 := (V.F_spec b33).1
  have hd0 := (V.F_spec d33).1
  have hOC := hop33 V le_rfl hc0 (hO 0) hC
  rw [dist_O_C33] at hOC
  have hCF' := hop33 V hc0 hCF.le hC hF
  rw [dist_C_F33] at hCF'
  have hFE := hop33 V hf0 H.f_le hF hE
  rw [dist_F_E33] at hFE
  have hOB := hop33 V le_rfl hb0 (hO 1) hB
  rw [dist_O_B33] at hOB
  have hBD' := hop33 V hb0 hBD.le hB hD
  rw [dist_B_D33] at hBD'
  have hDE := H.d_le
  have hs0 : (0:ℝ) ≤ 1/3 + 4*y33 := by linarith
  -- `A` is unvisited through `s`, since `F_A ≥ t_E ≥ 1 + 2y > s`
  have hA : ∀ i t, 0 ≤ t → t ≤ 1/3 + 4*y33 → V.run a33 i t ≠ V.v a33 := by
    intro i t ht0 hts hit
    have := (V.F_spec a33).2.2 i t ht0 hit
    linarith [H.e_le]
  let P : Boundary33 := ⟨ce33 (1/3), ce33_frontier ⟨by norm_num, by norm_num⟩⟩
  have hPF := dist_P_F33
  have hPB := dist_P_B33
  have hPD := dist_P_D33
  unfold h33 at hPF hPB
  -- neither robot visits `P` through `s`
  have hP : ∀ i t, 0 ≤ t → t ≤ 1/3 + 4*y33 → V.run a33 i t ≠ V.v P := by
    rw [hv P]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · -- `R1`: before `C`, between `C` and `F`, after `F`
      intro t ht0 hts hit
      change V.run a33 0 t = ce33 (1/3) at hit
      rcases le_total t (V.F c33) with htc | hct
      · have h1 := hop33 V le_rfl ht0 (hO 0) hit
        have h2 := hop33 V ht0 htc hit hC
        rw [dist_O_P33] at h1
        rw [dist_comm, dist_C_P33] at h2
        linarith
      · rcases le_total t (V.F f33) with htf | hft
        · have h1 := hop33 V hc0 hct hC hit
          have h2 := hop33 V ht0 htf hit hF
          rw [dist_C_P33] at h1
          linarith
        · have h1 := hop33 V hf0 hft hF hit
          rw [dist_comm] at h1
          linarith
    · -- `R2`: before `B`, between `B` and `D`, after `D`
      intro t ht0 hts hit
      change V.run a33 1 t = ce33 (1/3) at hit
      rcases le_total t (V.F b33) with htb | hbt
      · have h1 := hop33 V le_rfl ht0 (hO 1) hit
        have h2 := hop33 V ht0 htb hit hB
        rw [dist_O_P33] at h1
        linarith
      · rcases le_total t (V.F d33) with htd | hdt
        · have h1 := hop33 V hb0 hbt hB hit
          have h2 := hop33 V ht0 htd hit hD
          rw [dist_comm] at h1
          linarith
        · have h1 := hop33 V hd0 hdt hD hit
          rw [dist_comm] at h1
          linarith
  have key := two_unvisited_on_reference V a33 P hs0 hA hP
  rw [hv a33, hv P] at key
  change 1/3 + 4*y33 + dist l33A (ce33 (1/3)) ≤ V.T at key
  rw [dist_A_P33] at key
  have hL : L33 = 1 + 4*y33 := rfl
  linarith

/-! ## Lemma 9: `R1` stays off `AB` through its visit to `E` -/

/-- `R1` does not reach the **line** `AB` by `t_E`: before `C` it would need
`y + h + 1/2 = U`, after `C` at least `2y + h + h/2 > U`. -/
theorem lemma33_R1_avoids_line_through_E (V : VertexRuns Boundary33 2) (H : Case33 V) :
    ∀ u : ℝ, ∀ s, 0 ≤ s → s ≤ V.F e33 → V.run a33 0 s ≠ side33 u := by
  intro u s hs hse hZ
  have hy := y33_bounds
  have hU : V.F e33 < 1/2 + 4*y33 := H.e_upper
  have hO : V.run a33 0 0 = triangleCentroid := (V.start a33 0).trans H.centroid
  have hC : V.run a33 0 (V.F c33) = l33C := H.hitC
  have hE : V.run a33 0 (V.F e33) = l33E := H.hitE
  have hc0 := (V.F_spec c33).1
  have hCZ := dist_C_side33 u
  have hZE := dist_side_E33 u
  have hOZ := lemma33_centroid_side_lower u
  unfold h33 at hCZ hZE
  rcases le_total s (V.F c33) with hsc | hcs
  · have h1 := hop33 V le_rfl hs hO hZ
    have h2 := hop33 V hs hsc hZ hC
    have h3 := hop33 V hc0 H.c_le hC hE
    rw [dist_C_E33] at h3
    rw [dist_comm] at h2
    linarith
  · have h1 := hop33 V le_rfl hc0 hO hC
    have h2 := hop33 V hc0 hcs hC hZ
    have h3 := hop33 V hs hse hZ hE
    rw [dist_O_C33] at h1
    linarith

/-- **Lemma 9** in the form of §5.2. -/
theorem lemma33_R1_avoids_AB_through_E (V : VertexRuns Boundary33 2) (H : Case33 V) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ s, 0 ≤ s → s ≤ V.F e33 → V.run a33 0 s ≠ side33 u :=
  fun u _ => lemma33_R1_avoids_line_through_E V H u

/-! ## Lemmas 14–16: the order `F, C, E` (§4.6) and the conclusion -/

/-- **Lemma 14** (§4.6).  From a useful information point `M` (time `m`) and the maximum
progress `u` of `R2` on `AB` through `m`, with the combined charge, there is an ordinary
`ε > 0` such that `A` and `Q = side33 (u + ε)` are unvisited by both robots of the reference
run through `s = L - |AQ| = 4y + u + ε`. -/
theorem lemma33_two_unvisited_witness (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hT : V.T < L33) {m u : ℝ} {M : E}
    (hm : V.run a33 1 m = M)
    (hnews : V.F c33 + dist l33C M ≤ m) (htail : m + dist M l33C ≤ V.T)
    (hu : u ∈ Set.Icc (1/2:ℝ) 1) (hu1 : u < 1)
    (hmax : ∀ w ∈ Set.Icc (0:ℝ) 1, ∀ s,
      0 ≤ s → s ≤ m → V.run a33 1 s = side33 w → w ≤ u)
    (hcharge : 1+2*y33+u+lineDistance33 M ≤ m+V.F c33) :
    ∃ ε s, 0 < ε ∧ u+ε < 1 ∧
      s = L33-dist l33A (side33 (u+ε)) ∧ 0 ≤ s ∧
      (∀ i t, 0 ≤ t → t ≤ s → V.run a33 i t ≠ l33A) ∧
      (∀ i t, 0 ≤ t → t ≤ s → V.run a33 i t ≠ side33 (u+ε)) := by
  have hy := y33_bounds
  have hL : L33 = 1 + 4*y33 := rfl
  have hheight := lemma33_line_height M
  obtain ⟨hcu, hlong⟩ := lemma33_detour_arithmetic hT hcharge hnews
    (by rw [dist_comm] at htail; exact htail) hheight
  have hδ := lemma33_positive_margin
  obtain ⟨ε, hε0, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1-u ∧ ε < L33 - V.T ∧
      ε < 1/2 - 3*y33/2 := by
    set e₁ := (1-u)/2 with he₁
    set e₂ := (L33 - V.T)/2 with he₂
    set e₃ := (1/2 - 3*y33/2)/2 with he₃
    refine ⟨min (min e₁ e₂) e₃, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    · have := (min_le_left (min e₁ e₂) e₃).trans (min_le_left e₁ e₂)
      linarith
    · have := (min_le_left (min e₁ e₂) e₃).trans (min_le_right e₁ e₂)
      linarith
    · have := min_le_right (min e₁ e₂) e₃
      linarith
  have hmpos : 0 ≤ m := by linarith [(V.F_spec c33).1, dist_nonneg (x := l33C) (y := M)]
  -- `R2` reaches no point of `AB` beyond `u` by `s`: not by `m` (maximum progress), and
  -- after `m` only at `m + d > s`
  have hR2 : ∀ w, u < w → w ≤ 1 → ∀ t, 0 ≤ t → t ≤ 4*y33+u+ε →
      V.run a33 1 t ≠ side33 w := by
    intro w huw hw1 t ht0 hts hit
    rcases le_total t m with htm | hmt
    · have := hmax w ⟨by linarith [hu.1], hw1⟩ t ht0 htm hit
      linarith
    · have hg := hop33 V hmpos hmt hm hit
      have hl := lemma33_line_side_distance M w
      rw [dist_comm] at hl
      linarith
  -- `R1` reaches no point of the line `AB` by `s`: not by `t_E` (lemma 9), and after `t_E`
  -- only at `t_C + 1/2 + h/2 > s`
  have hR1 : ∀ w, ∀ t, 0 ≤ t → t ≤ 4*y33+u+ε → V.run a33 0 t ≠ side33 w := by
    intro w t ht0 hts hit
    rcases le_total t (V.F e33) with hte | het
    · exact lemma33_R1_avoids_line_through_E V H w t ht0 hte hit
    · have hE : V.run a33 0 (V.F e33) = l33E := H.hitE
      have hC : V.run a33 0 (V.F c33) = l33C := H.hitC
      have h1 := hop33 V (V.F_spec c33).1 H.c_le hC hE
      have h2 := hop33 V (V.F_spec e33).1 het hE hit
      have hEZ := dist_side_E33 w
      rw [dist_C_E33] at h1
      rw [dist_comm] at h2
      unfold h33 at hEZ
      linarith
  refine ⟨ε, 4*y33+u+ε, hε0, by linarith, ?_, by linarith [hu.1], ?_, ?_⟩
  · rw [dist_A_side33 (by linarith), hL]
    ring
  · rw [← side33_one]
    exact Fin.forall_fin_two.mpr ⟨hR1 1, hR2 1 hu1 le_rfl⟩
  · exact Fin.forall_fin_two.mpr ⟨hR1 (u+ε), hR2 (u+ε) (by linarith) (by linarith)⟩

/-- **Lemma 15** (§4.3–§4.6).  The order `F, C, E` is impossible below `L`. -/
theorem lemma33_F_before_C_impossible (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hT : V.T < L33) (hBD : V.F b33 < V.F d33) (hFC : V.F f33 < V.F c33) : False := by
  have hv (p : Boundary33) : V.v p = p.val := congrFun H.exits p
  obtain ⟨m, M, hdm, hm, -, -, hnews, htail⟩ :=
    lemma33_useful_C_divergence V H hT hBD.le hFC.le
  obtain ⟨u, hu, hu1, ⟨q, hq, hqhit⟩, hmax⟩ := lemma33_max_AB_before V H hT hdm.le hm htail
  obtain ⟨x, hx, s₁, hs₁, s₂, hs₂, hp₁, hp₂⟩ := lemma33_shared_base_point V H hT hBD.le hFC.le
  have hcharge := lemma33_combined_charge V H hx hu hBD.le hdm.le hs₁ hs₂ hq hp₁ hp₂ hqhit hm
  obtain ⟨ε, s, hε, huε, hs, hs0, hA, hQ⟩ :=
    lemma33_two_unvisited_witness V H hT hm hnews htail hu hu1 hmax hcharge
  let Q : Boundary33 := ⟨side33 (u+ε), side33_frontier ⟨by linarith [hu.1], huε.le⟩⟩
  have key := two_unvisited_on_reference V a33 Q hs0
    (by rw [hv a33]; exact hA) (by rw [hv Q]; exact hQ)
  rw [hv a33, hv Q] at key
  change s + dist l33A (side33 (u+ε)) ≤ V.T at key
  rw [hs] at key
  linarith

/-- **Lemma 16: Lemma 3.3 of [Chuangpishit2020Triangles], repaired.**  In the branch of
Theorem 3.2 in which `R1` discovers `C, F, E`, `R2` discovers `B, D`, `A` is discovered last
and `1 + y ≤ t_E < 1/2 + 4y`, the common deadline is at least `L = 1 + 2/√3`. -/
theorem lemma33_lower (V : VertexRuns Boundary33 2) (H : Case33 V) : L33 ≤ V.T := by
  by_contra hn
  have hT : V.T < L33 := lt_of_not_ge hn
  have hBD := lemma33_B_before_D V H hT
  rcases lt_trichotomy (V.F c33) (V.F f33) with hCF | hCF | hFC
  · exact lemma33_C_before_F_impossible V H hT hBD hCF
  · have hC : V.run a33 0 (V.F c33) = l33C := H.hitC
    have hF : V.run a33 0 (V.F f33) = l33F := H.hitF
    rw [hCF] at hC
    exact l33C_ne_l33F (hC.symm.trans hF)
  · exact lemma33_F_before_C_impossible V H hT hBD hFC

end MobilityMatters.Survey.EvacuationRows.TriangleTwoLower
