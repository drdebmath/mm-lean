module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import Mathlib.Analysis.Convex.Side
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Anchor

@[expose] public section

/-!
# Phase 2, round 2 (hub task #2073 split): a corner hidden from the scout is an endpoint of its side, behind the other scout of that side

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `dc_hidden` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- A stationary robot (colour not `2`) keeps its original position in round 2. -/
private theorem hidden_stationary {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (hj : ¬ D.scout j) : (D.state 2 j).1 = p j ∧ (D.state 2 j).2 ≠ 2 := by
  classical
  by_cases hc : j ∈ D.corners <;> simp [Phase2Layout.state, hc, hj]

/-- A scout is its side robot lifted along the outward normal. -/
private theorem hidden_scout_pos {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (hj : D.scout j) :
    (D.state 2 j).1 = p j + D.scoutHeight j • (D.sideEdge j).n := by
  classical
  simp [Phase2Layout.state, hj.1, hj]

/-- A scout keeps its abscissa and gains the scout height. -/
private theorem hidden_state_scout {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (hj : D.scout j) :
    (D.sideEdge j).along (D.state 2 j).1 = (D.sideEdge j).along (p j) ∧
      (D.sideEdge j).height (D.state 2 j).1 = D.scoutHeight j := by
  classical
  have hq := hidden_scout_pos D hj
  rw [hq]
  constructor
  · unfold Phase2Edge.along
    rw [show p j + D.scoutHeight j • (D.sideEdge j).n - p (D.sideEdge j).a =
      (p j - p (D.sideEdge j).a) + D.scoutHeight j • (D.sideEdge j).n by abel]
    simp [inner_add_right, inner_smul_right, (D.sideEdge j).orthogonal]
  · rw [an_normal_shift, (sc_side D hj.1).1, real_inner_self_eq_norm_sq, (D.sideEdge j).unit_n]
    ring

/-- The edge line is exactly the set of points of height zero. -/
private theorem hidden_mem_line {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {z : P} :
    z ∈ line[ℝ, p e.a, p e.b] ↔ e.height z = 0 := by
  constructor
  · intro hz
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
    obtain ⟨c, hc⟩ := hz
    rw [← hc, AffineMap.lineMap_apply_module,
      an_height_comb e (p e.a) (p e.b) (1 - c) c (by ring), (sc_edge_a e).2, (sc_edge_b e).2]
    ring
  · intro hz
    have hstop : p e.b - p e.a = e.length • e.u := by rw [e.stop]; abel
    have hcoord : p e.a + (e.along z / e.length) • (p e.b - p e.a) = z := by
      rw [hstop, smul_smul, div_mul_cancel₀ _ e.length_pos.ne', ← an_on_line e z hz]
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨e.along z / e.length, ?_⟩
    rw [AffineMap.lineMap_apply_module,
      show (1 - e.along z / e.length) • p e.a + (e.along z / e.length) • p e.b =
        p e.a + (e.along z / e.length) • (p e.b - p e.a) by
        rw [smul_sub, sub_smul, one_smul]; abel]
    exact hcoord

/-- A side robot of one edge lies strictly inside every other edge line. -/
private theorem hidden_side_inside {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i m : Fin k)
    (hi : i ∉ D.corners) (hm : D.edgeAt m ≠ D.edgeAt i) :
    (D.sideEdge m).height (p i) < 0 := by
  classical
  have hsupp : ∀ j, (D.sideEdge m).height (p j) ≤ 0 := fun j => by
    simpa [Phase2Edge.height] using (D.sideEdge m).supports j
  refine lt_of_le_of_ne (hsupp i) ?_
  intro h0
  have hside := sc_side D hi
  have hpi_open : p i ∈ openSegment ℝ (p (D.sideEdge i).a) (p (D.sideEdge i).b) :=
    an_open_line' (D.sideEdge i) (p i) (p (D.sideEdge i).a) (p (D.sideEdge i).b)
      hside.1 (sc_edge_a (D.sideEdge i)).2 (sc_edge_b (D.sideEdge i)).2
      (by
        rw [(sc_edge_a (D.sideEdge i)).1, (sc_edge_b (D.sideEdge i)).1]
        exact Or.inl ⟨hside.2.1, hside.2.2⟩)
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hpi_open
  have hfpi : (D.sideEdge m).height (p i) =
      a * (D.sideEdge m).height (p (D.sideEdge i).a) +
        b * (D.sideEdge m).height (p (D.sideEdge i).b) := by
    rw [← hcomb, an_height_comb (D.sideEdge m) (p (D.sideEdge i).a) (p (D.sideEdge i).b) a b hab]
  rcases D.unique_edge (D.edgeAt i) (D.edgeAt m) hm.symm with h1 | h1
  · have hneg : (D.sideEdge m).height (p i) < 0 := by
      rw [hfpi]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha h1)
        (mul_nonpos_of_nonneg_of_nonpos hb.le (hsupp _))
    linarith
  · have hneg : (D.sideEdge m).height (p i) < 0 := by
      rw [hfpi]
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha.le (hsupp _))
        (mul_neg_of_pos_of_neg hb h1)
    linarith

/-- A point strictly between the relative interior of an edge and a corner off its line lies in
the interior of the hull. -/
private theorem hidden_interior {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (c : Fin k)
    (hlt : e.height (p c) < 0) (X : P) (hXh : e.height X = 0)
    (hX0 : 0 < e.along X) (hXL : e.along X < e.length)
    (z : P) (hz : z ∈ openSegment ℝ X (p c)) :
    z ∈ interior (convexHull ℝ (Set.range p)) := by
  obtain ⟨a, b, ha, hb, hab, hz'⟩ := hz
  set L := e.length with hLdef
  have hL : 0 < L := e.length_pos
  have hXa : X = p e.a + e.along X • e.u := an_on_line e X hXh
  have hpb : p e.b = p e.a + L • e.u := e.stop
  have hne : p e.a ≠ p e.b := by
    intro h
    have := (sc_edge_b e).1
    rw [← h, (sc_edge_a e).1] at this
    linarith
  have hind : AffineIndependent ℝ ![p e.a, p e.b, p c] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    have hmem := hcol.mem_affineSpan_of_mem_of_ne (p₃ := p c) (by simp) (by simp) (by simp) hne
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hmem
    have : e.height (p c) = 0 := by
      rw [← hr, AffineMap.lineMap_apply, hpb]
      simp only [Phase2Edge.height, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left,
        add_sub_cancel_right, real_inner_smul_right, sc_nu]
      ring
    linarith
  have htop : affineSpan ℝ (Set.range ![p e.a, p e.b, p c]) = ⊤ :=
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let B : AffineBasis (Fin 3) ℝ P := ⟨_, hind, htop⟩
  set cc := a * (e.along X / L) with hccdef
  let wt : Fin 3 → ℝ := ![a - cc, cc, b]
  have hsum : ∑ t, wt t = 1 := by
    rw [Fin.sum_univ_three]
    show a - cc + cc + b = 1
    linarith
  have hccL : cc * L = a * e.along X := by rw [hccdef]; field_simp
  have hcomb : Finset.univ.affineCombination ℝ B wt = z := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_three]
    show (a - cc) • p e.a + cc • p e.b + b • p c = z
    rw [← hz', hXa, hpb]
    linear_combination (norm := module) hccL • e.u
  have hw0 : 0 < a - cc := by
    have hlt' : cc < a := by
      rw [hccdef]
      have h1 : e.along X / L < 1 := (div_lt_one hL).2 hXL
      nlinarith
    linarith
  have hw1 : 0 < cc := by rw [hccdef]; positivity
  have hrange : Set.range B ⊆ Set.range p := by
    rintro _ ⟨t, rfl⟩
    fin_cases t
    · exact ⟨e.a, rfl⟩
    · exact ⟨e.b, rfl⟩
    · exact ⟨c, rfl⟩
  refine interior_mono (convexHull_mono hrange) ?_
  rw [B.interior_convexHull]
  intro t
  rw [← hcomb, B.coord_apply_combination_of_mem (Finset.mem_univ t) hsum]
  fin_cases t
  · exact hw0
  · exact hw1
  · exact hb

/-- A scout blocking another side's scout must belong to the observer's own side. -/
private theorem hidden_scout_side {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (hcross : ∀ m, D.scout m → 0 < (D.sideEdge m).height (D.state 2 m).1 ∧
      ∀ j, (D.sideEdge m).height (p j) < 0 → ∀ X ∈ segment ℝ (D.state 2 m).1 (p j),
        (D.sideEdge m).height X = 0 → ∀ l, l ≠ m → (D.sideEdge m).height (p l) = 0 →
          2 * |(D.sideEdge m).along X - (D.sideEdge m).along (p m)| <
            |(D.sideEdge m).along (p l) - (D.sideEdge m).along (p m)|)
    (hinside : ∀ m m', D.scout m → D.scout m' → (D.sideEdge m).height (p m') < 0 →
      (D.sideEdge m).height (D.state 2 m').1 < 0)
    {i c l : Fin k} (hi : D.scout i) (hl : D.scout l) (_hli : l ≠ i)
    (hseg : (D.state 2 l).1 ∈ openSegment ℝ ((D.state 2 i).1) (p c)) :
    D.sideEdge l = D.sideEdge i := by
  classical
  let f := D.sideEdge l
  by_contra hne
  have hfpi : f.height (p i) < 0 :=
    hidden_side_inside D i l hi.1 (fun h => hne (congrArg D.edges h))
  have hfl : 0 < f.height (D.state 2 l).1 := (hcross l hl).1
  have hfc : f.height (p c) ≤ 0 := by simpa [Phase2Edge.height] using f.supports c
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hqlH : f.height (D.state 2 l).1 =
      a * f.height (D.state 2 i).1 + b * f.height (p c) := by
    rw [← hcomb, an_height_comb f (D.state 2 i).1 (p c) a b hab]
  have hqih : 0 < f.height (D.state 2 i).1 := by nlinarith [hfl, hfc, ha, hb, hqlH]
  have hneg := hinside l i hl hi hfpi
  linarith

/-- A corner hidden from the scout cannot be off the scout's side line. -/
private theorem hidden_contra {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (hcross : ∀ m, D.scout m → 0 < (D.sideEdge m).height (D.state 2 m).1 ∧
      ∀ j, (D.sideEdge m).height (p j) < 0 → ∀ X ∈ segment ℝ (D.state 2 m).1 (p j),
        (D.sideEdge m).height X = 0 → ∀ l, l ≠ m → (D.sideEdge m).height (p l) = 0 →
          2 * |(D.sideEdge m).along X - (D.sideEdge m).along (p m)| <
            |(D.sideEdge m).along (p l) - (D.sideEdge m).along (p m)|)
    (hinside : ∀ m m', D.scout m → D.scout m' → (D.sideEdge m).height (p m') < 0 →
      (D.sideEdge m).height (D.state 2 m').1 < 0)
    (i : Fin k) (hi : D.scout i) (c : Fin k) (hc : c ∈ D.corners)
    (l : Fin k) (hli : l ≠ i)
    (hlseg : (D.state 2 l).1 ∈ openSegment ℝ ((D.state 2 i).1) (p c))
    (hlt : (D.sideEdge i).height (p c) < 0) : False := by
  classical
  let e := D.sideEdge i
  let q := fun m => (D.state 2 m).1
  have hqc : q c = p c := by simp [q, Phase2Layout.state, hc]
  have hqi : q i = p i + D.scoutHeight i • e.n := hidden_scout_pos D hi
  have hh0 : e.height (p i) = 0 := (sc_side D hi.1).1
  have hx0 : 0 < e.along (p i) := (sc_side D hi.1).2.1
  have hxL : e.along (p i) < e.length := (sc_side D hi.1).2.2
  have hhpos : 0 < e.height (q i) := (hcross i hi).1
  have hqiAlong : e.along (q i) = e.along (p i) := by
    rw [hqi]
    unfold Phase2Edge.along
    rw [show p i + D.scoutHeight i • e.n - p e.a =
      (p i - p e.a) + D.scoutHeight i • e.n by abel,
      inner_add_right, inner_smul_right, e.orthogonal, mul_zero, add_zero]
  have hsegkeep : q l ∈ openSegment ℝ (q i) (p c) := hlseg
  obtain ⟨a, b, ha, hb, hab, hqcomb⟩ := hsegkeep
  have hqlH : ∀ f : Phase2Edge p, f.height (q l) =
      a * f.height (q i) + b * f.height (p c) := by
    intro f
    rw [show q l = a • q i + b • p c from hqcomb.symm,
      an_height_comb f (q i) (p c) a b hab]
  have hqlA : e.along (q l) = a * e.along (q i) + b * e.along (p c) := by
    rw [show q l = a • q i + b • p c from hqcomb.symm,
      an_along_comb e (q i) (p c) a b hab]
  -- the crossing of the segment with the side line
  have hden : 0 < e.height (q i) - e.height (p c) := by linarith
  set tX := e.height (q i) / (e.height (q i) - e.height (p c)) with htX
  have htX0 : 0 < tX := div_pos hhpos hden
  have htX1 : tX < 1 := by rw [htX, div_lt_one hden]; linarith
  set X := (1 - tX) • q i + tX • p c with hXdef
  have hXsum : (1 - tX) + tX = 1 := by ring
  have hXseg : X ∈ segment ℝ (q i) (p c) :=
    ⟨1 - tX, tX, by linarith, htX0.le, hXsum, rfl⟩
  have hXh : e.height X = 0 := by
    rw [hXdef, an_height_comb e (q i) (p c) (1 - tX) tX hXsum, htX]
    field_simp
    ring
  have hXalong : e.along X - e.along (p i) =
      tX * (e.along (p c) - e.along (p i)) := by
    rw [hXdef, an_along_comb e (q i) (p c) (1 - tX) tX hXsum, hqiAlong]
    ring
  have hcross_e : ∀ (Y : P), Y ∈ segment ℝ (q i) (p c) → e.height Y = 0 →
      ∀ l, l ≠ i → e.height (p l) = 0 →
        2 * |e.along Y - e.along (p i)| < |e.along (p l) - e.along (p i)| :=
    fun Y hY h0 l hl hpl => (hcross i hi).2 c hlt Y hY h0 l hl hpl
  have hA : 2 * |e.along X - e.along (p i)| < e.along (p i) := by
    have h := hcross_e X hXseg hXh (D.edges (D.edgeAt i)).a
      (fun h' => hi.1 (h' ▸ (D.ends (D.edgeAt i)).1)) (sc_edge_a e).2
    have hca : e.along (p (D.edges (D.edgeAt i)).a) = 0 := (sc_edge_a e).1
    rw [hca, zero_sub, abs_neg, abs_of_pos hx0] at h
    linarith
  have hB : 2 * |e.along X - e.along (p i)| < e.length - e.along (p i) := by
    have h := hcross_e X hXseg hXh (D.edges (D.edgeAt i)).b
      (fun h' => hi.1 (h' ▸ (D.ends (D.edgeAt i)).2)) (sc_edge_b e).2
    have hcb : e.along (p (D.edges (D.edgeAt i)).b) = e.length := (sc_edge_b e).1
    rw [hcb, abs_of_pos (by linarith : 0 < e.length - e.along (p i))] at h
    linarith
  have hX0 : 0 < e.along X := by
    have := (abs_lt.mp (by linarith : |e.along X - e.along (p i)| < e.along (p i) / 2)).1
    linarith
  have hXL : e.along X < e.length := by
    have := (abs_lt.mp (by linarith :
      |e.along X - e.along (p i)| < (e.length - e.along (p i)) / 2)).2
    linarith
  by_cases hsl : D.scout l
  · -- the blocker is a scout, and it is a scout of the observer's own side
    have hside_eq : D.sideEdge l = e := hidden_scout_side D hcross hinside hi hsl hli hlseg
    have hqH : e.height (q l) = D.scoutHeight l := by
      have := (hidden_state_scout D hsl).2
      rwa [hside_eq] at this
    have hqA : e.along (q l) = e.along (p l) := by
      have := (hidden_state_scout D hsl).1
      rwa [hside_eq] at this
    have hplH : e.height (p l) = 0 := by
      have := (sc_side D hsl.1).1
      rwa [hside_eq] at this
    have hslpos : 0 < e.height (q l) := by
      have hSc := (hcross l hsl).1
      rwa [hside_eq] at hSc
    have hb_lt : b < tX := by
      rw [htX, lt_div_iff₀ hden]
      have h1 : 0 < a * e.height (q i) + b * e.height (p c) := (hqlH e) ▸ hslpos
      nlinarith [hab]
    have hAbl : e.along (p l) - e.along (p i) =
        b * (e.along (p c) - e.along (p i)) := by
      rw [← hqA, hqlA, hqiAlong]
      have hab' : a = 1 - b := by linarith
      rw [hab']
      ring
    have hbound : |e.along (p l) - e.along (p i)| ≤
        |e.along X - e.along (p i)| := by
      rw [hAbl, hXalong, abs_mul, abs_mul, abs_of_nonneg hb.le,
        abs_of_nonneg htX0.le]
      exact mul_le_mul_of_nonneg_right hb_lt.le (abs_nonneg _)
    have h := (hcross i hi).2 c hlt X hXseg hXh l hli hplH
    linarith [abs_nonneg (e.along X - e.along (p i))]
  · -- the blocker is stationary
    have hstat := hidden_stationary D hsl
    have hqlp : q l = p l := hstat.1
    have hle : e.height (p l) ≤ 0 := by simpa [Phase2Edge.height] using e.supports l
    have hqlHle : e.height (q l) ≤ 0 := by rw [hqlp]; exact hle
    have hb_ge : tX ≤ b := by
      rw [htX, div_le_iff₀ hden]
      nlinarith [hqlH e, hqlHle, hab]
    rcases lt_or_eq_of_le hb_ge with hbgt | hbeq
    · have hb1 : b < 1 := by linarith
      have h1tX : 0 < 1 - tX := by linarith
      set s := (b - tX) / (1 - tX) with hs
      have hs0 : 0 < s := div_pos (by linarith) h1tX
      have hs1 : s < 1 := by rw [hs, div_lt_one h1tX]; linarith
      have hsdef : s * (1 - tX) = b - tX := by rw [hs]; field_simp
      have hzseg : q l ∈ openSegment ℝ X (p c) := by
        refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
        have ha' : a = 1 - b := by linarith
        have e1 : (1 - s) * (1 - tX) = 1 - b := by linear_combination (-1 : ℝ) * hsdef
        have e2 : (1 - s) * tX + s = b := by linear_combination hsdef
        rw [hXdef, ← hqcomb, ha']
        calc (1 - s) • ((1 - tX) • q i + tX • p c) + s • p c
            = ((1 - s) * (1 - tX)) • q i + ((1 - s) * tX + s) • p c := by module
          _ = (1 - b) • q i + b • p c := by rw [e1, e2]
      have hint := hidden_interior e c hlt X hXh hX0 hXL (q l) hzseg
      rw [hqlp] at hint
      exact D.boundary.2 l hint
    · have hqlX : q l = X := by
        rw [hXdef, ← hqcomb]
        rw [show a = 1 - tX by linarith, show b = tX from hbeq.symm]
      have hplH : e.height (p l) = 0 := by
        have h1 : e.height (q l) = 0 := by rw [hqlX]; exact hXh
        rwa [hqlp] at h1
      have hplA : e.along (p l) = e.along X := by
        have h1 : e.along (q l) = e.along X := by rw [hqlX]
        rwa [hqlp] at h1
      have h := (hcross i hi).2 c hlt X hXseg hXh l hli hplH
      rw [hplA] at h
      linarith [abs_nonneg (e.along X - e.along (p i))]

theorem dc_hidden {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (hcross : ∀ m, D.scout m → 0 < (D.sideEdge m).height (D.state 2 m).1 ∧
      ∀ j, (D.sideEdge m).height (p j) < 0 → ∀ X ∈ segment ℝ (D.state 2 m).1 (p j),
        (D.sideEdge m).height X = 0 → ∀ l, l ≠ m → (D.sideEdge m).height (p l) = 0 →
          2 * |(D.sideEdge m).along X - (D.sideEdge m).along (p m)| <
            |(D.sideEdge m).along (p l) - (D.sideEdge m).along (p m)|)
    (hinside : ∀ m m', D.scout m → D.scout m' → (D.sideEdge m).height (p m') < 0 →
      (D.sideEdge m).height (D.state 2 m').1 < 0)
    (i : Fin k) (hi : D.scout i) (c : Fin k) (hc : c ∈ D.corners)
    (hn : ¬ SeesOpaque (fun l => (D.state 2 l).1) i c) :
    p c ∈ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] ∧
    ∃ j, j ≠ i ∧ SeesOpaque (fun l => (D.state 2 l).1) i j ∧ (D.state 2 j).2 = 2 ∧
      line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b].SSameSide (D.state 2 i).1 (D.state 2 j).1 ∧
      (D.state 2 j).1 ∈ openSegment ℝ (D.state 2 i).1 (p c) := by
  classical
  let e := D.sideEdge i
  let q := fun m => (D.state 2 m).1
  have hqc : q c = p c := by simp [q, Phase2Layout.state, hc]
  have hqcH : e.height (q c) = e.height (p c) := by rw [hqc]
  have hhpos : 0 < e.height (q i) := (hcross i hi).1
  have hle : e.height (p c) ≤ 0 := by simpa [Phase2Edge.height] using e.supports c
  -- a blocker nearest to the scout
  have hex : ∃ m, m ≠ i ∧ m ≠ c ∧ q m ∈ openSegment ℝ (q i) (q c) := by
    by_contra h
    apply hn
    intro m hmi hmc hm
    exact h ⟨m, hmi, hmc, hm⟩
  let S := Finset.univ.filter (fun m => m ≠ i ∧ m ≠ c ∧ q m ∈ openSegment ℝ (q i) (q c))
  obtain ⟨l, hlS, hmin⟩ := S.exists_min_image (fun m => dist (q i) (q m)) (by
    obtain ⟨m, hm⟩ := hex
    exact ⟨m, by simp [S, hm]⟩)
  have hlmem : l ≠ i ∧ l ≠ c ∧ q l ∈ openSegment ℝ (q i) (q c) := by simpa [S] using hlS
  obtain ⟨hli, hlc, hlseg⟩ := hlmem
  have hqi_qc : q i ≠ q c := by
    intro h
    have h1 : e.height (q i) = e.height (q c) := by rw [h]
    rw [hqcH] at h1
    linarith
  have hlseen : SeesOpaque q i l := by
    intro m hmi hml hm
    have hmseg : q m ∈ openSegment ℝ (q i) (q c) := by
      obtain ⟨a, b, ha, hb, hab, hmb⟩ := hm
      obtain ⟨a', b', ha', hb', hab', hlb⟩ := hlseg
      refine ⟨a + b * a', b * b', by positivity, by positivity, ?_, ?_⟩
      · rw [show a + b * a' + b * b' = a + b * (a' + b') by ring, hab', mul_one, hab]
      · rw [← hmb, ← hlb]
        module
    have hmc : m ≠ c := by
      intro h
      rw [h] at hmseg
      exact hqi_qc (right_mem_openSegment_iff.1 hmseg)
    have hmemS : m ∈ S := by simp [S, hmseg, hmi, hmc]
    have hd := hmin m hmemS
    have hlne : q l ≠ q i := by
      intro h
      have h2 : q i ∈ openSegment ℝ (q i) (q c) := h ▸ hlseg
      exact hqi_qc (left_mem_openSegment_iff.1 h2)
    obtain ⟨a, b, ha, hb, hab, hmb⟩ := hm
    have hb1 : b < 1 := by linarith
    have hsub := seg_sub_aux hab hmb
    have hposn : 0 < ‖q l - q i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hlne)
    have h1 : dist (q i) (q m) = b * ‖q l - q i‖ := by
      rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hb.le]
    have h2 : dist (q i) (q l) = ‖q l - q i‖ := by rw [dist_comm, dist_eq_norm]
    rw [h1, h2] at hd
    nlinarith [hd, hposn]
  -- the hidden corner is on the side line
  have hpc0 : e.height (p c) = 0 := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hidden_contra D hcross hinside i hi c hc l hli (hqc ▸ hlseg) hlt)
        (by simp)
    · exact heq
  -- the blocker is a scout of the observer's own side
  have hqlpos : 0 < e.height (q l) := by
    have hsegq : q l ∈ openSegment ℝ (q i) (q c) := hlseg
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hsegq
    have h1 : e.height (q l) = a * e.height (q i) + b * e.height (q c) := by
      rw [show q l = a • q i + b • q c from hcomb.symm,
        an_height_comb e (q i) (q c) a b hab]
    rw [h1, hqcH, hpc0, mul_zero, add_zero]
    exact mul_pos ha hhpos
  have hsl : D.scout l := by
    by_contra hns
    have hstat := hidden_stationary D hns
    have hqlpq : q l = p l := hstat.1
    rw [hqlpq] at hqlpos
    exact absurd hqlpos (not_lt.mpr (by simpa [Phase2Edge.height] using e.supports l))
  have hcol2 : (D.state 2 l).2 = 2 := by
    simp [Phase2Layout.state, hsl.1, hsl]
  have hside_eq : D.sideEdge l = e :=
    hidden_scout_side D hcross hinside hi hsl hli (hqc ▸ hlseg)
  have hplH : e.height (p l) = 0 := by
    have := (sc_side D hsl.1).1
    rwa [hside_eq] at this
  have hqiH : e.height (q i) = D.scoutHeight i := by
    rw [show q i = p i + D.scoutHeight i • e.n from hidden_scout_pos D hi,
      an_normal_shift, (sc_side D hi.1).1, real_inner_self_eq_norm_sq, e.unit_n]
    ring
  have hqi_sub : q i -ᵥ p i = e.height (q i) • e.n := by
    have hq : q i = p i + D.scoutHeight i • e.n := hidden_scout_pos D hi
    have hH : e.height (p i + D.scoutHeight i • e.n) = D.scoutHeight i := by
      rw [← hq]; exact hqiH
    rw [hq, vsub_eq_sub, hH, add_sub_cancel_left]
  have hql_sub : q l -ᵥ p l = D.scoutHeight l • e.n := by
    have hq : q l = p l + D.scoutHeight l • e.n := by
      have h := hidden_scout_pos D hsl
      rw [hside_eq] at h
      exact h
    rw [hq, vsub_eq_sub, add_sub_cancel_left]
  refine ⟨(hidden_mem_line e).mpr hpc0, l, hli, hlseen, hcol2, ?_, hqc ▸ hlseg⟩
  have hqlH2 : e.height (q l) = D.scoutHeight l := by
    have := (hidden_state_scout D hsl).2
    rwa [hside_eq] at this
  refine AffineSubspace.sSameSide_of_vsub_eq_smul (s := line[ℝ, p e.a, p e.b]) (m := e.n)
    ((hidden_mem_line e).mpr (sc_side D hi.1).1)
    ((hidden_mem_line e).mpr hplH) hqi_sub hql_sub
    (mul_nonneg hhpos.le (by rw [← hqlH2]; exact hqlpos.le)) ?_ ?_
  · intro h
    exact absurd ((hidden_mem_line e).mp h) (ne_of_gt hhpos)
  · intro h
    exact absurd ((hidden_mem_line e).mp h) (ne_of_gt hqlpos)

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
