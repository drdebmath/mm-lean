module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules

@[expose] public section

/-!
# Edge destinations preserve distinctness and lie on the hull boundary

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1Endpoints | Proof obligations for the construction |
| same | `p1_endpoints` | PROVED: the final positions are distinct, noncollinear and none is interior to the hull |

Proof outline. Marked corners stay, every landing is a point `a + e • (b - a)` with `0 < e < 1/3`
on a directed supporting edge of the marked corner set `C`. (1) Such a landing is not in `C`
(`p1End_land_not_mem`). (2) Two landings that agree come from the same directed edge, since the
strict edge functional forces both endpoints onto the other edge, and opposite directions use
disjoint first thirds (`p1End_edge_unique`); equal code then gives equal `x`
(`p1End_land_inj`). (3) All final positions lie in the hull of `C` and contain `C`; every corner
and every landing has a nonzero supporting functional, hence is not interior
(`p1End_corner_not_interior`, `p1End_edge_point_not_interior`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- A point where a functional is nonnegative on a set, and which has a direction of strict
increase, is not an interior point of the set. -/
theorem p1End_not_interior (S : Set P) (L : P →ₗ[ℝ] ℝ) (z d : P)
    (hS : ∀ w ∈ S, 0 ≤ L (w - z)) (hd : 0 < L d) : z ∉ interior S := by
  intro hz
  have hn : S ∈ nhds z := mem_interior_iff_mem_nhds.mp hz
  have hc : Continuous fun t : ℝ => z - t • d := by fun_prop
  have h0 : Filter.Tendsto (fun t : ℝ => z - t • d) (nhds 0) (nhds z) := by
    have := hc.tendsto 0
    simpa using this
  have hev : ∀ᶠ t in nhds (0 : ℝ), z - t • d ∈ S := h0.eventually hn
  obtain ⟨t, ht, htS⟩ := hev.exists_gt
  have h1 := hS _ htS
  have e : z - t • d - z = -(t • d) := by abel
  rw [e, map_neg, map_smul, smul_eq_mul] at h1
  nlinarith

/-- If a linear functional `L` is nonnegative on `w - z` for every point `w` of `C`, the same holds on the whole convex hull of `C`. -/
theorem p1End_hull_half (C : Set P) (L : P →ₗ[ℝ] ℝ) (z : P)
    (hC : ∀ w ∈ C, 0 ≤ L (w - z)) : ∀ w ∈ convexHull ℝ C, 0 ≤ L (w - z) := by
  have hconv : Convex ℝ {w : P | L z ≤ L w} := convex_halfSpace_ge L.isLinear (L z)
  have hsub : C ⊆ {w : P | L z ≤ L w} := by
    intro w hw
    have := hC w hw
    rw [map_sub] at this
    simp only [Set.mem_ofPred_eq]
    linarith
  intro w hw
  have h1 := convexHull_min hsub hconv hw
  simp only [Set.mem_ofPred_eq] at h1
  rw [map_sub]
  linarith

/-- A noncollinear finite set of corners contains a corner different from any given point `z`. -/
theorem p1End_exists_other (C : Finset P) (hnc : ¬ Collinear ℝ (C : Set P)) (z : P) :
    ∃ c ∈ C, c ≠ z := by
  by_contra h
  push Not at h
  apply hnc
  have hs : (C : Set P) ⊆ {z} := fun w hw => h w hw
  exact (collinear_singleton ℝ z).subset hs

/-- An exposed corner `z` of a noncollinear corner set `C` is not an interior point of the convex hull of `C`. -/
theorem p1End_corner_not_interior (C : Finset P) (z : P) (hz : P1Exposed (C : Set P) z)
    (hnc : ¬ Collinear ℝ (C : Set P)) :
    z ∉ interior (convexHull ℝ (C : Set P)) := by
  obtain ⟨L, hL⟩ := hz
  obtain ⟨c, hc, hcz⟩ := p1End_exists_other C hnc z
  have hd : 0 < L (c - z) := lt_of_lt_of_le one_pos (hL c hc hcz)
  have hCnn : ∀ w ∈ (C : Set P), 0 ≤ L (w - z) := by
    intro w hw
    by_cases hwz : w = z
    · subst hwz
      simp
    · exact le_trans zero_le_one (hL w hw hwz)
  exact p1End_not_interior _ L z (c - z) (p1End_hull_half _ L z hCnn) hd

/-- Nonnegativity of the edge functional on all corners. -/
theorem p1End_edge_nonneg {C : Finset P} {a b : P} (h : P1Edge C a b) :
    ∃ L : P →ₗ[ℝ] ℝ, L (b - a) = 0 ∧ (∀ w ∈ C, 0 ≤ L (w - a)) ∧
      ∀ w ∈ C, w ≠ a → w ≠ b → 0 < L (w - a) := by
  obtain ⟨_, _, _, L, hL0, hL⟩ := h
  refine ⟨L, hL0, fun w hw => ?_, hL⟩
  by_cases hwa : w = a
  · subst hwa
    simp
  · by_cases hwb : w = b
    · subst hwb
      exact hL0.ge
    · exact (hL w hw hwa hwb).le

/-- For a noncollinear corner set `C` and a directed supporting edge `a → b`, no point `a + e • (b - a)` of the edge line is interior to the convex hull of `C`. -/
theorem p1End_edge_point_not_interior (C : Finset P) (hnc : ¬ Collinear ℝ (C : Set P))
    {a b : P} (h : P1Edge C a b) {e : ℝ} :
    a + e • (b - a) ∉ interior (convexHull ℝ (C : Set P)) := by
  obtain ⟨L, hL0, hnn, hpos⟩ := p1End_edge_nonneg h
  have hex : ∃ c ∈ C, c ≠ a ∧ c ≠ b := by
    by_contra hcon
    push Not at hcon
    apply hnc
    have hs : (C : Set P) ⊆ {a, b} := by
      intro w hw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · exact Or.inr (hcon w hw hwa)
    exact (collinear_pair ℝ a b).subset hs
  obtain ⟨c, hc, hca, hcb⟩ := hex
  have hd : 0 < L (c - a) := hpos c hc hca hcb
  have hhull := p1End_hull_half (C : Set P) L a (fun w hw => hnn w hw)
  refine p1End_not_interior _ L _ (c - a) (fun w hw => ?_) hd
  have h1 := hhull w hw
  have h2 : w - (a + e • (b - a)) = (w - a) - e • (b - a) := by abel
  rw [h2, map_sub, map_smul, hL0, smul_zero, sub_zero]
  exact h1

/-- A point `a + e • (b - a)` with `0 < e < 1` on a directed edge `a → b` of `C` is not itself a corner of `C`. -/
theorem p1End_land_not_mem (C : Finset P) {a b : P} (h : P1Edge C a b) {e : ℝ}
    (he0 : 0 < e) (he1 : e < 1) : a + e • (b - a) ∉ C := by
  intro hq
  obtain ⟨ha, hb, hab, L, hL0, hL⟩ := h
  by_cases hqa : a + e • (b - a) = a
  · have h1 : e • (b - a) = 0 := by
      calc e • (b - a) = (a + e • (b - a)) - a := by abel
        _ = 0 := by rw [hqa]; simp
    rcases smul_eq_zero.mp h1 with h2 | h2
    · exact he0.ne' h2
    · exact hab (sub_eq_zero.mp h2).symm
  · by_cases hqb : a + e • (b - a) = b
    · have h1 : (1 - e) • (b - a) = 0 := by
        calc (1 - e) • (b - a) = b - (a + e • (b - a)) := by module
          _ = 0 := by rw [hqb]; simp
      rcases smul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact hab (sub_eq_zero.mp h2).symm
    · have h1 := hL _ hq hqa hqb
      have h2 : a + e • (b - a) - a = e • (b - a) := by abel
      rw [h2, map_smul, hL0, smul_zero] at h1
      exact lt_irrefl _ h1

/-- Landing points on two directed edges agree only for the same directed edge. -/
theorem p1End_edge_unique (C : Finset P) {a b a' b' : P} (h : P1Edge C a b)
    (h' : P1Edge C a' b') {e e' : ℝ} (he0 : 0 < e) (he1 : e < 1 / 3) (_he0' : 0 < e')
    (he1' : e' < 1 / 3) (hq : a + e • (b - a) = a' + e' • (b' - a')) : a = a' ∧ b = b' := by
  have hab := h.2.2.1
  have hab' := h'.2.2.1
  obtain ⟨L, hL0, hnn, hpos⟩ := p1End_edge_nonneg h'
  have hLq : L (a + e • (b - a) - a') = 0 := by
    rw [hq]
    have : a' + e' • (b' - a') - a' = e' • (b' - a') := by abel
    rw [this, map_smul, hL0, smul_zero]
  have hsplit : a + e • (b - a) - a' = (1 - e) • (a - a') + e • (b - a') := by module
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hLq
  have hna := hnn a h.1
  have hnb := hnn b h.2.1
  have hfa : L (a - a') = 0 := by
    by_contra hne
    have : 0 < L (a - a') := lt_of_le_of_ne hna (Ne.symm hne)
    nlinarith [mul_pos (show 0 < 1 - e by linarith) this, mul_nonneg he0.le hnb]
  have hfb : L (b - a') = 0 := by
    by_contra hne
    have : 0 < L (b - a') := lt_of_le_of_ne hnb (Ne.symm hne)
    nlinarith [mul_pos he0 this, mul_nonneg (show 0 ≤ 1 - e by linarith) hna]
  have haa : a = a' ∨ a = b' := by
    by_contra hcon
    push Not at hcon
    have := hpos a h.1 hcon.1 hcon.2
    linarith
  have hbb : b = a' ∨ b = b' := by
    by_contra hcon
    push Not at hcon
    have := hpos b h.2.1 hcon.1 hcon.2
    linarith
  rcases haa with h1 | h1 <;> rcases hbb with h2 | h2
  · exact absurd (h1.trans h2.symm) hab
  · exact ⟨h1, h2⟩
  · subst h1
    subst h2
    exfalso
    have h3 : (1 - e - e') • (a - b) = 0 := by
      calc (1 - e - e') • (a - b) = (a + e • (b - a)) - (b + e' • (a - b)) := by module
        _ = 0 := sub_eq_zero.mpr hq
    rcases smul_eq_zero.mp h3 with h4 | h4
    · linarith
    · exact hab (sub_eq_zero.mp h4)
  · exact absurd (h1.trans h2.symm) hab

/-- A landing from position `x` under the code `E` has the form `a + e • (b - a)` for a directed edge `a → b` of `C` and some `0 < e < 1/3`. -/
theorem p1End_land_form (E : P1Code) (C : Finset P) {x q : P} (h : P1Land E C x q) :
    ∃ a b : P, ∃ e : ℝ, P1Edge C a b ∧ 0 < e ∧ e < 1 / 3 ∧ q = a + e • (b - a) := by
  obtain ⟨a, b, u, v, he, _, hq⟩ := h
  exact ⟨a, b, E.encode (u, v), he, (E.bounds (u, v)).1, (E.bounds (u, v)).2, hq⟩

/-- Landings are injective: if two starting positions both land at the same point `q`, they are equal. -/
theorem p1End_land_inj (E : P1Code) (C : Finset P) {x x' q : P} (h : P1Land E C x q)
    (h' : P1Land E C x' q) : x = x' := by
  obtain ⟨a, b, u, v, he, hx, hq⟩ := h
  obtain ⟨a', b', u', v', he', hx', hq'⟩ := h'
  have hqq : a + E.encode (u, v) • (b - a) = a' + E.encode (u', v') • (b' - a') :=
    hq.symm.trans hq'
  obtain ⟨h1, h2⟩ := p1End_edge_unique C he he' (E.bounds (u, v)).1 (E.bounds (u, v)).2
    (E.bounds (u', v')).1 (E.bounds (u', v')).2 hqq
  subst h1
  subst h2
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm he.2.2.1)
  have h3 := add_left_cancel hqq
  have h4 : E.encode (u, v) = E.encode (u', v') := smul_left_injective ℝ hba h3
  have h5 := E.injective h4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
  rw [hx, hx']

/-- Phase 1 endpoints: marked robots stay and every other robot lands on an edge of the marked corner set; the final positions are distinct, noncollinear, and none is interior to their hull (`OnBoundary`). -/
theorem p1_endpoints (E : P1Code) {k : ℕ} (x : Fin k → P × Fin 2) (y : Fin k → P)
    (hx : P1AfterFirst x)
    (hy : ∀ i, if (x i).2 = 1 then y i = (x i).1 else P1Land E (p1Marked x) (x i).1 (y i)) :
    OnBoundary k y := by
  have hmem : ∀ i, (x i).2 = 1 → (x i).1 ∈ p1Marked x := by
    intro i hi
    simp only [p1Marked, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, rfl⟩
  have hmarked : ∀ i, (x i).2 = 1 → y i = (x i).1 := fun i hi => by
    simpa [hi] using hy i
  have hland : ∀ i, (x i).2 ≠ 1 → P1Land E (p1Marked x) (x i).1 (y i) := fun i hi => by
    simpa [hi] using hy i
  have hsub : (p1Marked x : Set P) ⊆ Set.range y := by
    intro z hz
    have hz' : z ∈ p1Marked x := hz
    simp only [p1Marked, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
    obtain ⟨i, hi, rfl⟩ := hz'
    exact ⟨i, hmarked i hi⟩
  have hnc := hx.noncollinear
  have hhull : ∀ i, y i ∈ convexHull ℝ (p1Marked x : Set P) := by
    intro i
    by_cases hi : (x i).2 = 1
    · rw [hmarked i hi]
      exact subset_convexHull ℝ _ (hmem i hi)
    · obtain ⟨a, b, e, he, he0, he1, hq⟩ := p1End_land_form E _ (hland i hi)
      rw [hq]
      exact (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ he.1)
        (subset_convexHull ℝ _ he.2.1) ⟨he0.le, by linarith⟩
  have hinj : Function.Injective y := by
    intro i j hij
    by_cases hi : (x i).2 = 1 <;> by_cases hj : (x j).2 = 1
    · apply hx.injective
      show (x i).1 = (x j).1
      rw [← hmarked i hi, ← hmarked j hj]
      exact hij
    · exfalso
      obtain ⟨a, b, e, he, he0, he1, hq⟩ := p1End_land_form E _ (hland j hj)
      apply p1End_land_not_mem _ he he0 (by linarith)
      rw [← hq, ← hij, hmarked i hi]
      exact hmem i hi
    · exfalso
      obtain ⟨a, b, e, he, he0, he1, hq⟩ := p1End_land_form E _ (hland i hi)
      apply p1End_land_not_mem _ he he0 (by linarith)
      rw [← hq, hij, hmarked j hj]
      exact hmem j hj
    · apply hx.injective
      show (x i).1 = (x j).1
      exact p1End_land_inj E _ (hland i hi) (by rw [hij]; exact hland j hj)
  have hint : ∀ i, y i ∉ interior (convexHull ℝ (p1Marked x : Set P)) := by
    intro i
    by_cases hi : (x i).2 = 1
    · rw [hmarked i hi]
      exact p1End_corner_not_interior _ _ (hx.exposed _ (hmem i hi)) hnc
    · obtain ⟨a, b, e, he, he0, he1, hq⟩ := p1End_land_form E _ (hland i hi)
      rw [hq]
      exact p1End_edge_point_not_interior _ hnc he
  refine ⟨⟨⟨hinj, hx.team⟩, ?_⟩, fun i hi' => ?_⟩
  · intro hcol
    exact hnc (hcol.subset hsub)
  · have hh : convexHull ℝ (Set.range y) ⊆ convexHull ℝ (p1Marked x : Set P) :=
      convexHull_min (by rintro _ ⟨j, rfl⟩; exact hhull j) (convex_convexHull ℝ _)
    exact hint i (interior_mono hh hi')

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
