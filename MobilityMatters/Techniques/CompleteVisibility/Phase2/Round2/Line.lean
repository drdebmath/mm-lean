module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import Mathlib.Analysis.Convex.Side
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Anchor

@[expose] public section

/-!
# Phase 2, round 2 (hub task #2073 split): the side line is the unique supporting line through two seen stationary robots

The scout stands strictly outside its side line (`hh`), every stationary robot weakly inside it
(`Phase2Edge.supports`), and the flank data `hfl` places every crossing of the segment from the
scout to an inside robot between the two seen stationary robots `j1`, `j2`.

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `dc_line` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- A stationary robot (colour not `2`) keeps its original position in round 2. -/
private theorem dc_stationary {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (hj : (D.state 2 j).2 ≠ 2) : (D.state 2 j).1 = p j := by
  classical
  by_cases hc : j ∈ D.corners
  · simp [Phase2Layout.state, hc]
  · by_cases hs : D.scout j
    · exact absurd (by simp [Phase2Layout.state, hc, hs]) hj
    · simp [Phase2Layout.state, hc, hs]

/-- A point of height zero is the endpoint `p e.a` plus a multiple of `p e.b - p e.a`. -/
private theorem dc_coord {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {z : P}
    (hz : e.height z = 0) : ∃ t : ℝ, z = p e.a + t • (p e.b - p e.a) := by
  have hstop : p e.b - p e.a = e.length • e.u := by rw [e.stop]; abel
  refine ⟨e.along z / e.length, ?_⟩
  rw [hstop, smul_smul, div_mul_cancel₀ _ e.length_pos.ne']
  exact an_on_line e z hz

/-- The edge line is exactly the set of points of height zero. -/
private theorem dc_mem_line {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {z : P} :
    z ∈ line[ℝ, p e.a, p e.b] ↔ e.height z = 0 := by
  constructor
  · intro hz
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
    obtain ⟨c, hc⟩ := hz
    rw [← hc, AffineMap.lineMap_apply_module,
      an_height_comb e (p e.a) (p e.b) (1 - c) c (by ring), (sc_edge_a e).2, (sc_edge_b e).2]
    ring
  · intro hz
    obtain ⟨t, ht⟩ := dc_coord e hz
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module,
      show (1 - t) • p e.a + t • p e.b = p e.a + t • (p e.b - p e.a) by
        rw [smul_sub, sub_smul, one_smul]; abel,
      ← ht]

/-- A point of the form `A + s₁ • v` lies on the line through `A + s₂ • v` and `A + s₃ • v`
when `s₂ ≠ s₃`. -/
private theorem dc_on_span {A v : P} {s₁ s₂ s₃ : ℝ} (h : s₂ ≠ s₃) :
    A + s₁ • v ∈ line[ℝ, A + s₂ • v, A + s₃ • v] := by
  have hne : s₃ - s₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  set r := (s₁ - s₂) / (s₃ - s₂) with hr
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨r, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  have hcoef1 : (1 - r) + r = 1 := by ring
  have hcoef2 : (1 - r) * s₂ + r * s₃ = s₁ := by
    rw [hr]
    field_simp
    ring
  calc (1 - r) • (A + s₂ • v) + r • (A + s₃ • v)
      = ((1 - r) + r) • A + ((1 - r) * s₂ + r * s₃) • v := by module
    _ = A + s₁ • v := by rw [hcoef1, hcoef2, one_smul]

/-- Two distinct points of height zero span the edge line. -/
private theorem dc_line_eq {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {x y : P}
    (hxy : x ≠ y) (hx : e.height x = 0) (hy : e.height y = 0) :
    line[ℝ, x, y] = line[ℝ, p e.a, p e.b] := by
  refine le_antisymm ?_ ?_
  · intro z hz
    rw [dc_mem_line e]
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
    obtain ⟨c, hc⟩ := hz
    rw [← hc, AffineMap.lineMap_apply_module,
      an_height_comb e x y (1 - c) c (by ring), hx, hy]
    ring
  · obtain ⟨tx, htx⟩ := dc_coord e hx
    obtain ⟨ty, hty⟩ := dc_coord e hy
    have hne : tx ≠ ty := by
      intro h
      exact hxy (by rw [htx, hty, h])
    have hpa : p e.a ∈ line[ℝ, x, y] := by
      rw [htx, hty]
      simpa using dc_on_span (A := p e.a) (v := p e.b - p e.a) (s₁ := 0) (s₂ := tx)
        (s₃ := ty) hne
    have hpb : p e.b ∈ line[ℝ, x, y] := by
      have h1 : p e.a + (1 : ℝ) • (p e.b - p e.a) = p e.b := by rw [one_smul]; abel
      rw [← h1, htx, hty]
      exact dc_on_span (A := p e.a) (v := p e.b - p e.a) (s₁ := 1) (s₂ := tx) (s₃ := ty) hne
    exact affineSpan_pair_le_of_mem_of_mem hpa hpb

/-- Weakly opposite sides of the edge line from the signs of the heights. -/
private theorem dc_wOppSide {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {x y : P}
    (hx : 0 < e.height x) (hy : e.height y ≤ 0) :
    line[ℝ, p e.a, p e.b].WOppSide x y := by
  have hmem : ∀ c : ℝ, p e.a + c • e.u ∈ line[ℝ, p e.a, p e.b] := by
    intro c
    rw [dc_mem_line e]
    unfold Phase2Edge.height
    rw [show p e.a + c • e.u - p e.a = c • e.u by abel, inner_smul_right, sc_nu, mul_zero]
  have hx' : x - (p e.a + e.along x • e.u) = e.height x • e.n := by
    have h := sc_rel e x (p e.a)
    rw [(sc_edge_a e).1, (sc_edge_a e).2, sub_zero, sub_zero] at h
    calc x - (p e.a + e.along x • e.u) = (x - p e.a) - e.along x • e.u := by abel
      _ = e.height x • e.n := by rw [h]; abel
  have hy' : y - (p e.a + e.along y • e.u) = e.height y • e.n := by
    have h := sc_rel e y (p e.a)
    rw [(sc_edge_a e).1, (sc_edge_a e).2, sub_zero, sub_zero] at h
    calc y - (p e.a + e.along y • e.u) = (y - p e.a) - e.along y • e.u := by abel
      _ = e.height y • e.n := by rw [h]; abel
  exact AffineSubspace.wOppSide_of_vsub_eq_smul (s := line[ℝ, p e.a, p e.b]) (m := e.n)
    (hmem (e.along x)) (hmem (e.along y)) hx' hy' (mul_nonpos_of_nonneg_of_nonpos hx.le hy)

/-- A point of the segment between two points weakly beyond a line is itself weakly beyond it. -/
private theorem dc_wOppSide_segment {s : AffineSubspace ℝ P} {x u v z : P}
    (hx : x ∉ s) (hu : s.WOppSide x u) (hv : s.WOppSide x v) (hz : z ∈ segment ℝ u v) :
    s.WOppSide x z := by
  obtain ⟨p₀, hp₀⟩ := hu.nonempty
  have key : ∀ y : P, s.WOppSide x y ↔
      ∃ t : ℝ, t ≤ 0 ∧ ∃ q ∈ (s : Set P), t • (x - p₀) + q = y := by
    intro y
    change y ∈ {z : P | s.WOppSide x z} ↔ _
    rw [AffineSubspace.setOfPred_wOppSide_eq_image2 hx hp₀]
    simp [Set.mem_image2, vsub_eq_sub, vadd_eq_add]
  rw [key u] at hu
  rw [key v] at hv
  rw [key z]
  obtain ⟨t₁, ht₁, q₁, hq₁, rfl⟩ := hu
  obtain ⟨t₂, ht₂, q₂, hq₂, rfl⟩ := hv
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨a * t₁ + b * t₂, ?_, a • q₁ + b • q₂, ?_, ?_⟩
  · have h₁ : a * t₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha ht₁
    have h₂ : b * t₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb ht₂
    linarith
  · have heq : a • q₁ + b • q₂ = b • (q₂ - q₁) + q₁ := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      module
    rw [heq]
    exact AffineSubspace.smul_vsub_vadd_mem s b hq₂ hq₁ hq₁
  · module

/-- The segment from the scout's round-2 position to a robot inside its side line crosses the
side line strictly between the scout and that robot, and that crossing is weakly beyond any line
through two seen stationary robots while the scout is not. -/
private theorem dc_cross_contra {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {qi pA u v : P}
    (hh : 0 < e.height qi) (hA : e.height pA < 0)
    (hfl : ∀ X ∈ segment ℝ qi pA, e.height X = 0 → X ∈ segment ℝ u v)
    (M : AffineSubspace ℝ P) (hqiM : qi ∉ M) (hpAM : pA ∈ M)
    (hu : M.WOppSide qi u) (hv : M.WOppSide qi v) : False := by
  have hden : 0 < e.height qi - e.height pA := by linarith
  set t := e.height qi / (e.height qi - e.height pA) with ht
  have ht0 : 0 < t := by rw [ht]; exact div_pos hh hden
  have ht1 : t < 1 := by rw [ht, div_lt_one hden]; linarith
  set X := (1 - t) • qi + t • pA with hX
  have hXopen : X ∈ openSegment ℝ qi pA :=
    ⟨1 - t, t, by linarith, ht0, by ring, hX.symm⟩
  have hXh : e.height X = 0 := by
    rw [hX, an_height_comb e qi pA (1 - t) t (by ring), ht]
    have hd : e.height qi - e.height pA ≠ 0 := hden.ne'
    field_simp
    ring
  have hXseg : X ∈ segment ℝ qi pA := openSegment_subset_segment ℝ qi pA hXopen
  have hW : M.WOppSide qi X :=
    dc_wOppSide_segment hqiM hu hv (hfl X hXseg hXh)
  have hsame : M.SSameSide qi X := by
    have h1 : M.SSameSide qi (AffineMap.lineMap pA qi (1 - t)) :=
      AffineSubspace.sSameSide_lineMap_right hpAM hqiM (t := 1 - t) (by linarith)
    have hlm : AffineMap.lineMap pA qi (1 - t) = X := by
      rw [AffineMap.lineMap_apply_module, hX]
      module
    rwa [hlm] at h1
  exact hsame.not_wOppSide hW

theorem dc_line {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k)
    (hh : 0 < (D.sideEdge i).height (D.state 2 i).1) (j1 j2 : Fin k)
    (h1 : j1 ≠ i) (hs1 : SeesOpaque (fun l => (D.state 2 l).1) i j1)
    (h2 : j2 ≠ i) (hs2 : SeesOpaque (fun l => (D.state 2 l).1) i j2)
    (hc1 : (D.state 2 j1).2 ≠ 2) (hc2 : (D.state 2 j2).2 ≠ 2) (hne : p j1 ≠ p j2)
    (hz1 : (D.sideEdge i).height (p j1) = 0) (hz2 : (D.sideEdge i).height (p j2) = 0)
    (hfl : ∀ j, (D.sideEdge i).height (p j) < 0 → ∀ X ∈ segment ℝ (D.state 2 i).1 (p j),
        (D.sideEdge i).height X = 0 → X ∈ segment ℝ (p j1) (p j2)) :
    (D.state 2 i).1 ∉ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] ∧
    (∀ j, (D.state 2 j).2 ≠ 2 →
      line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b].WOppSide (D.state 2 i).1 (D.state 2 j).1) ∧
    (D.state 2 j1).1 ≠ (D.state 2 j2).1 ∧
    line[ℝ, (D.state 2 j1).1, (D.state 2 j2).1] = line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] ∧
    ∀ A B, A ≠ i → SeesOpaque (fun l => (D.state 2 l).1) i A →
      B ≠ i → SeesOpaque (fun l => (D.state 2 l).1) i B →
      (D.state 2 A).2 ≠ 2 → (D.state 2 B).2 ≠ 2 → (D.state 2 A).1 ≠ (D.state 2 B).1 →
      (D.state 2 i).1 ∉ line[ℝ, (D.state 2 A).1, (D.state 2 B).1] →
      (∀ j, j ≠ i → SeesOpaque (fun l => (D.state 2 l).1) i j → (D.state 2 j).2 ≠ 2 →
        line[ℝ, (D.state 2 A).1, (D.state 2 B).1].WOppSide (D.state 2 i).1 (D.state 2 j).1) →
      line[ℝ, (D.state 2 A).1, (D.state 2 B).1] =
        line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] := by
  classical
  set e := D.sideEdge i with he
  have hq1 : (D.state 2 j1).1 = p j1 := dc_stationary D hc1
  have hq2 : (D.state 2 j2).1 = p j2 := dc_stationary D hc2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dc_mem_line e]
    exact ne_of_gt hh
  · intro j hj
    rw [dc_stationary D hj]
    exact dc_wOppSide e hh (by simpa [Phase2Edge.height] using e.supports j)
  · rw [hq1, hq2]
    exact hne
  · rw [hq1, hq2]
    exact dc_line_eq e hne hz1 hz2
  · intro A B hAi hsA hBi hsB hcA hcB hABne hqiM hMopp
    have hqA : (D.state 2 A).1 = p A := dc_stationary D hcA
    have hqB : (D.state 2 B).1 = p B := dc_stationary D hcB
    have hoppA : line[ℝ, (D.state 2 A).1, (D.state 2 B).1].WOppSide (D.state 2 i).1 (p j1) := by
      simpa [hq1] using hMopp j1 h1 hs1 hc1
    have hoppB : line[ℝ, (D.state 2 A).1, (D.state 2 B).1].WOppSide (D.state 2 i).1 (p j2) := by
      simpa [hq2] using hMopp j2 h2 hs2 hc2
    by_cases hA0 : e.height (p A) = 0
    · by_cases hB0 : e.height (p B) = 0
      · rw [hqA, hqB]
        refine dc_line_eq e ?_ hA0 hB0
        intro h
        exact hABne (by rw [hqA, hqB, h])
      · exfalso
        have hle : e.height (p B) ≤ 0 := by simpa [Phase2Edge.height] using e.supports B
        have hlt : e.height (p B) < 0 := lt_of_le_of_ne hle hB0
        exact dc_cross_contra e hh hlt (fun X hX hX0 => hfl B hlt X hX hX0)
          (line[ℝ, (D.state 2 A).1, (D.state 2 B).1]) hqiM
          (by rw [hqB]; exact right_mem_affineSpan_pair ℝ _ _) hoppA hoppB
    · exfalso
      have hle : e.height (p A) ≤ 0 := by simpa [Phase2Edge.height] using e.supports A
      have hlt : e.height (p A) < 0 := lt_of_le_of_ne hle hA0
      exact dc_cross_contra e hh hlt (fun X hX hX0 => hfl A hlt X hX hX0)
        (line[ℝ, (D.state 2 A).1, (D.state 2 B).1]) hqiM
        (by rw [hqA]; exact left_mem_affineSpan_pair ℝ _ _) hoppA hoppB

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
