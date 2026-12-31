module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Shifted corners stay exposed and noncollinear

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1Extreme | Proof obligations for the construction |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- Exposure passes to subsets: if `x` is exposed in `S` and `T ⊆ S`, then `x` is exposed in `T` (the same functional works). -/
theorem p1_exposed_mono {S T : Set P} {x : P} (h : T ⊆ S) (hx : P1Exposed S x) :
    P1Exposed T x := by
  obtain ⟨L, hL⟩ := hx
  exact ⟨L, fun y hy hne => hL y (h hy) hne⟩

/-- The points seen from robot `i` (including its own) all lie in the range of the position map `p`. -/
theorem p1Sight_subset_range {k : ℕ} (p : Fin k → P) (i : Fin k) :
    p1Sight p i ⊆ Set.range p := by
  unfold p1Sight
  exact Set.image_subset_range _ _

/-- Robot `i` itself, and every robot `l` it sees (`SeesOpaque p i l`), has its position `p l` in `p1Sight p i`. -/
theorem p1Sight_mem {k : ℕ} (p : Fin k → P) (i l : Fin k) (hl : l = i ∨ SeesOpaque p i l) :
    p l ∈ p1Sight p i := by
  unfold p1Sight
  exact ⟨l, hl, rfl⟩

/-- A unit gap on the seen points extends to every point, along the rays through seen points. -/
theorem p1_sight_ray {k : ℕ} {p : Fin k → P} (hp : Function.Injective p) (i : Fin k)
    {L : P →ₗ[ℝ] ℝ} (hL : ∀ y ∈ p1Sight p i, y ≠ p i → 1 ≤ L (y - p i)) (j : Fin k)
    (hj : p j ≠ p i) : 1 ≤ L (p j - p i) := by
  obtain ⟨l, hl, μ, hμ, hlj⟩ := exists_seen_ray p hp i j
  have hpl : p l ≠ p i := by
    intro e
    apply hj
    have : p j - p i = 0 := by rw [hlj, e, sub_self, smul_zero]
    exact sub_eq_zero.mp this
  have h1 : 1 ≤ L (p l - p i) := hL (p l) (p1Sight_mem p i l hl) hpl
  rw [hlj, map_smul, smul_eq_mul]
  nlinarith

/-- For injective `p`, the position of robot `i` is exposed in the points it sees exactly when it is exposed in the whole configuration `Set.range p`. -/
theorem p1_exposed_sight_iff {k : ℕ} (p : Fin k → P) (hp : Function.Injective p)
    (i : Fin k) : P1Exposed (p1Sight p i) (p i) ↔ P1Exposed (Set.range p) (p i) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rintro _ ⟨j, rfl⟩ hj
    exact p1_sight_ray hp i hL j hj
  · exact p1_exposed_mono (p1Sight_subset_range p i)

/-- The functional of a shifted corner has gap more than `1/3` to every other shifted point. -/
theorem p1_shift_gap {k : ℕ} {p q : Fin k → P} {marked : Fin k → Prop}
    (hp : Function.Injective p) (hm : P1Moves p q marked) {i : Fin k} (hi : marked i) :
    ∃ L : P →ₗ[ℝ] ℝ, ∀ j, j ≠ i → 1 / 3 < L (q j - q i) := by
  obtain ⟨-, ⟨L, hL, hLq⟩, -⟩ := (hm i).1 hi
  refine ⟨L, fun j hji => ?_⟩
  have hray := p1_sight_ray hp i hL
  have hnn : ∀ m, 0 ≤ L (p m - p i) := by
    intro m
    by_cases h : p m = p i
    · simp [h]
    · exact le_trans zero_le_one (hray m h)
  have hpji : p j ≠ p i := fun e => hji (hp e)
  have hsplit : L (q j - q i) = L (q j - p i) - L (q i - p i) := by
    have : q j - q i = (q j - p i) - (q i - p i) := by abel
    rw [this, map_sub]
  rw [hsplit]
  by_cases hj : marked j
  · obtain ⟨⟨a, ha, b, hb, u, v, hu, hv, huv, hq⟩, -, -⟩ := (hm j).1 hj
    obtain ⟨ma, rfl⟩ := p1Sight_subset_range p j ha
    obtain ⟨mb, rfl⟩ := p1Sight_subset_range p j hb
    have e : q j - p i =
        (1 - u - v) • (p j - p i) + u • (p ma - p i) + v • (p mb - p i) := by
      rw [hq]; module
    have e2 : L (q j - p i) = (1 - u - v) * L (p j - p i) + u * L (p ma - p i)
        + v * L (p mb - p i) := by
      rw [e]; simp only [map_add, map_smul, smul_eq_mul]
    have h1 := hray j hpji
    have h2 := hnn ma
    have h3 := hnn mb
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - u - v by linarith) (sub_nonneg.2 h1),
      mul_nonneg hu.le h2, mul_nonneg hv.le h3]
  · have hq := (hm j).2.1 hj
    have h1 := hray j hpji
    rw [hq]
    linarith

/-- If `p` is injective and `q` is a Phase 1 shift of `p` (`P1Moves p q marked`), then every marked robot `i` has `q i` exposed in `Set.range q`. -/
theorem p1_shift_exposes {k : ℕ} {p q : Fin k → P} {marked : Fin k → Prop}
    (hp : Function.Injective p) (hm : P1Moves p q marked) :
    ∀ i, marked i → P1Exposed (Set.range q) (q i) := by
  intro i hi
  obtain ⟨L, hL⟩ := p1_shift_gap hp hm hi
  refine ⟨(3 : ℝ) • L, ?_⟩
  rintro _ ⟨j, rfl⟩ hj
  have hji : j ≠ i := fun e => hj (by rw [e])
  have h := hL j hji
  rw [LinearMap.smul_apply, smul_eq_mul]
  linarith

/-- A Phase 1 shift of an injective configuration is again injective: shifted corners stay distinct from all other robots. -/
theorem p1_shift_injective {k : ℕ} {p q : Fin k → P} {marked : Fin k → Prop}
    (hp : Function.Injective p) (hm : P1Moves p q marked) :
    Function.Injective q := by
  intro i j hij
  by_contra hne
  by_cases hi : marked i
  · obtain ⟨L, hL⟩ := p1_shift_gap hp hm hi
    have h := hL j (Ne.symm hne)
    rw [hij, sub_self, map_zero] at h
    linarith
  · by_cases hj : marked j
    · obtain ⟨L, hL⟩ := p1_shift_gap hp hm hj
      have h := hL i hne
      rw [← hij, sub_self, map_zero] at h
      linarith
    · have e1 := (hm i).2.1 hi
      have e2 := (hm j).2.1 hj
      exact hne (hp (e1.symm.trans (hij.trans e2)))

/-- Every extreme point of the hull of a finite set is exposed with a unit gap. -/
theorem p1_exposed_extreme {S : Set P} (hS : S.Finite) {x : P}
    (hx : x ∈ (convexHull ℝ S).extremePoints ℝ) : x ∈ S ∧ P1Exposed S x := by
  have hxS : x ∈ S := extremePoints_convexHull_subset hx
  refine ⟨hxS, ?_⟩
  have hconv : Convex ℝ (convexHull ℝ S \ {x}) :=
    ((convex_convexHull ℝ S).mem_extremePoints_iff_convex_sdiff.1 hx).2
  have hsub : convexHull ℝ (S \ {x}) ⊆ convexHull ℝ S \ {x} :=
    convexHull_min (fun z hz => ⟨subset_convexHull ℝ S hz.1, hz.2⟩) hconv
  have hxnot : x ∉ convexHull ℝ (S \ {x}) := fun h => (hsub h).2 rfl
  have hfin : (S \ {x}).Finite := hS.subset Set.sdiff_subset
  have hsep : ∃ (f : P →L[ℝ] ℝ) (u : ℝ), f x < u ∧ ∀ b ∈ convexHull ℝ (S \ {x}), u < f b :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ (S \ {x}))
      (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed hxnot
  obtain ⟨f, u, hfx, hfb⟩ := hsep
  have hδ : 0 < u - f x := sub_pos.2 hfx
  refine ⟨(u - f x)⁻¹ • (f : P →ₗ[ℝ] ℝ), ?_⟩
  intro y hy hyx
  have hyD : y ∈ convexHull ℝ (S \ {x}) := subset_convexHull ℝ _ ⟨hy, hyx⟩
  have h1 := hfb y hyD
  have e : f (y - x) = f y - f x := map_sub f y x
  change 1 ≤ (u - f x)⁻¹ • f (y - x)
  rw [e, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hδ]
  linarith

/-- A finite noncollinear set has three distinct exposed points. -/
theorem p1_exists_three_exposed {S : Set P} (hS : S.Finite) (hnc : ¬ Collinear ℝ S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      P1Exposed S a ∧ P1Exposed S b ∧ P1Exposed S c := by
  by_contra hcon
  have hEexp : ∀ x ∈ (convexHull ℝ S).extremePoints ℝ, x ∈ S ∧ P1Exposed S x :=
    fun x hx => p1_exposed_extreme hS hx
  have hE2 : ∃ a b : P, (convexHull ℝ S).extremePoints ℝ ⊆ {a, b} := by
    by_cases h : ∃ a ∈ (convexHull ℝ S).extremePoints ℝ,
        ∃ b ∈ (convexHull ℝ S).extremePoints ℝ, a ≠ b
    · obtain ⟨a, ha, b, hb, hab⟩ := h
      refine ⟨a, b, fun c hc => ?_⟩
      by_contra hcab
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
      exact hcon ⟨a, (hEexp a ha).1, b, (hEexp b hb).1, c, (hEexp c hc).1, hab,
        fun e => hcab.1 e.symm, fun e => hcab.2 e.symm, (hEexp a ha).2, (hEexp b hb).2,
        (hEexp c hc).2⟩
    · push Not at h
      rcases ((convexHull ℝ S).extremePoints ℝ).eq_empty_or_nonempty with he | ⟨a, ha⟩
      · exact ⟨0, 0, by rw [he]; exact Set.empty_subset _⟩
      · exact ⟨a, a, fun c hc => by rw [h c hc a ha]; simp⟩
  obtain ⟨a, b, hab⟩ := hE2
  have hKM : closure (convexHull ℝ ((convexHull ℝ S).extremePoints ℝ)) = convexHull ℝ S :=
    closure_convexHull_extremePoints (hS.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ S)
  have hcl : IsClosed (affineSpan ℝ ({a, b} : Set P) : Set P) :=
    (affineSpan ℝ ({a, b} : Set P)).closed_of_finiteDimensional
  have hsub : convexHull ℝ S ⊆ (affineSpan ℝ ({a, b} : Set P) : Set P) := by
    rw [← hKM]
    exact closure_minimal
      ((convexHull_subset_affineSpan _).trans
        (SetLike.coe_subset_coe.2 (affineSpan_mono ℝ hab))) hcl
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun y hy => ?_⟩
  have hy' : y ∈ affineSpan ℝ ({a, b} : Set P) := hsub (subset_convexHull ℝ S hy)
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hy'
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

/-- Three distinct points of `T`, each exposed in `T`, are not collinear. -/
theorem p1_not_collinear_of_exposed {T : Set P} {a b c : P} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ea : P1Exposed T a) (eb : P1Exposed T b) (ec : P1Exposed T c) : ¬ Collinear ℝ T := by
  intro hcol
  have h3 : Collinear ℝ ({a, b, c} : Set P) := by
    refine hcol.subset ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have key : ∀ {x y z : P}, x ∈ T → z ∈ T → y ≠ x → y ≠ z → Wbtw ℝ x y z →
      P1Exposed T y → False := by
    intro x y z hx hz hyx hyz hw ey
    obtain ⟨L, hL⟩ := ey
    obtain ⟨t, ⟨ht0, ht1⟩, hty⟩ := hw
    have hy : y = x + t • (z - x) := by
      rw [← hty, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    have e1 : x - y = -(t • (z - x)) := by rw [hy]; module
    have e2 : z - y = (1 - t) • (z - x) := by rw [hy]; module
    have h1 := hL x hx (Ne.symm hyx)
    have h2 := hL z hz (Ne.symm hyz)
    rw [e1, map_neg, map_smul, smul_eq_mul] at h1
    rw [e2, map_smul, smul_eq_mul] at h2
    rcases le_or_gt 0 (L (z - x)) with hs | hs
    · nlinarith [mul_nonneg ht0 hs]
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 hs.le)]
  rcases h3.wbtw_or_wbtw_or_wbtw with hw | hw | hw
  · exact key ha hc hab.symm hbc hw eb
  · exact key hb ha hbc.symm hac.symm hw ec
  · exact key hc hb hac hab hw ea

/-- For a spread configuration `p` and a Phase 1 shift `q`, the shifted positions of the marked robots are not collinear. -/
theorem p1_shift_marked_noncollinear {k : ℕ} {p q : Fin k → P} {marked : Fin k → Prop}
    (hp : Spread k p) (hm : P1Moves p q marked) :
    ¬ Collinear ℝ (q '' {i | marked i}) := by
  obtain ⟨⟨hinj, -⟩, hnc⟩ := hp
  have hqinj := p1_shift_injective hinj hm
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, ea, eb, ec⟩ :=
    p1_exists_three_exposed (Set.finite_range p) hnc
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨l, rfl⟩ := hc
  have mi : marked i := (hm i).2.2.2 ea
  have mj : marked j := (hm j).2.2.2 eb
  have ml : marked l := (hm l).2.2.2 ec
  have sub : q '' {i | marked i} ⊆ Set.range q := Set.image_subset_range _ _
  exact p1_not_collinear_of_exposed (a := q i) (b := q j) (c := q l)
    ⟨i, mi, rfl⟩ ⟨j, mj, rfl⟩ ⟨l, ml, rfl⟩
    (fun e => hab (congrArg p (hqinj e))) (fun e => hac (congrArg p (hqinj e)))
    (fun e => hbc (congrArg p (hqinj e)))
    (p1_exposed_mono sub (p1_shift_exposes hinj hm i mi))
    (p1_exposed_mono sub (p1_shift_exposes hinj hm j mj))
    (p1_exposed_mono sub (p1_shift_exposes hinj hm l ml))

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
