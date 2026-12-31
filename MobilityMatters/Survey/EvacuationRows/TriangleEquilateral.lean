module

public import MobilityMatters.Survey.EvacuationRows.TriangleBoundarySplit

@[expose] public section

/-!
# The equilateral instance of `triangle-two-wireless` (hub task 389)

Since hub task 389 the domain of `triangle-two-wireless` is every non-obtuse triangle, and the rows
of [Georgiou2026Triangle] (arXiv 2209.08544, Theorem 1, p. 4: `(a+b+c)/2`) are STATED ONLY over it.
This file keeps what was proved for the unit equilateral triangle: the same statements over the
model restricted to the instances on `canonTriangle 1 1 1` (`equilateral`).  They are **special
cases** and do not prove the rows.

`equilateral` changes only the admitted instances of the model.  So an upper bound asks for a
solution on the equilateral triangle only, and a lower bound is about every algorithm that solves
the equilateral instances, whatever it does on the other triangles.

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2015Wireless] Theorem 1 (`3/2 + y`) | `obligation_Czyzowicz2015Wireless_triangle_two_wireless_0_equilateral` | PROVED (the row itself: `TriangleBoundarySplit`) |
| [Georgiou2026Triangle] Theorem 1, upper bound, `a = b = c = 1` | `obligation_Georgiou2026Triangle_triangle_two_wireless_1_equilateral` | PROVED (special case) |
| [Georgiou2026Triangle] Theorem 1, lower bound, `a = b = c = 1`, per start offset | `obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_equilateral` | PROVED (special case) |
| the optimality row, `a = b = c = 1` | `obligation_optimal_time_triangle_two_wireless_equilateral` | PROVED (special case) |
| some algorithm solves every equilateral instance | `triangle_two_wireless_tour_equilateral` | PROVED |
| the two rows with the time unconstrained | `Czyzowicz2015Wireless_triangle_two_wireless_0_weakened_equilateral`, `Georgiou2026Triangle_triangle_two_wireless_1_weakened_equilateral` | PROVED (WEAKENED) |
| [Georgiou2026Triangle] Theorem 1 for every non-obtuse triangle | - | STATED ONLY (the rows of the claims file) |
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleEquilateral

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationRows.TriangleBoundarySplit

/-- **The model of `triangle-two-wireless` on the unit equilateral triangle**: the model of the
variant, where an algorithm admits only the instances on `canonTriangle 1 1 1`. -/
noncomputable def equilateral : Model :=
  { Models.model_triangle_two_wireless with
    admits := fun alg w =>
      Models.model_triangle_two_wireless.admits alg w ∧ w.1.domain = canonTriangle 1 1 1 }

/-- It carries the assumptions of the variant. -/
theorem equilateral_assumptions :
    equilateral.assumptions = Claims.evacuation.assumptions_triangle_two_wireless :=
  Models.model_triangle_two_wireless_assumptions

/-! ## 1. The parameters of an equilateral instance -/

/-- The sides of an equilateral instance are `1, 1, 1`. -/
theorem sides_eq {w : SearchInstance} (h : w.domain = canonTriangle 1 1 1) :
    triSides w.domain = (1, 1, 1) := by
  rw [h, triSides_canonTriangle nonObtuseSides_one]

/-- An admitted instance with the sides `1, 1, 1` is on the equilateral triangle. -/
theorem domain_eq {w : SearchInstance} (h : Family.Domain.TriangleBoundaryGeneral.meaning.ok w)
    (hs : (triSides w.domain).1 = 1 ∧ (triSides w.domain).2.1 = 1 ∧ (triSides w.domain).2.2 = 1) :
    w.domain = canonTriangle 1 1 1 := by
  have := (Family.Domain.TriangleBoundaryGeneral.sides_spec h).2
  rwa [hs.1, hs.2.1, hs.2.2] at this

/-- The bound `(a+b+c)/2` of an equilateral instance is `3/2`. -/
theorem bound_eq {w : SearchInstance} (h : w.domain = canonTriangle 1 1 1) :
    ((triSides w.domain).1 + (triSides w.domain).2.1 + (triSides w.domain).2.2) / 2 = 3 / 2 := by
  rw [sides_eq h]; norm_num

/-- The best start of [Georgiou2026Triangle] on the equilateral triangle is the midpoint of
`[A, B]`, whose offset is `0`. -/
theorem startOffset_zero {w : SearchInstance} (h : w.domain = canonTriangle 1 1 1)
    (hs : startSplitOffsetOf w = 0) : startOffsetOf w = 0 := by
  rw [canonTriangle_one] at h
  have hst : w.start = triAB.m := by
    have := dist_eq_zero.1 hs
    rwa [h, splitPointOf_unitTriangle] at this
  unfold startOffsetOf
  simp only [h, ↓reduceIte, hst]
  exact Metric.infDist_zero_of_mem (Or.inl rfl)

/-- An instance whose start is the midpoint of `[A, B]`. -/
noncomputable def midInst (k : ℕ) : SearchInstance :=
  { instanceOf .triangleBoundary .one k with start := triAB.m }

theorem midInst_wf {k : ℕ} (hk : Models.parts_triangle_two_wireless.robots.ok k) :
    WellFormed Models.parts_triangle_two_wireless (midInst k) := by
  have hk1 : 1 ≤ k := by
    have : k = 2 := hk
    omega
  have h := wellFormed_instanceOf Models.parts_triangle_two_wireless .triangleBoundary .one k hk hk1
    (exitsOne_ok_instanceOf _ _ _)
    (Family.Domain.TriangleBoundaryGeneral.ok_of_triangleBoundary (Repaired.tb_ok_instanceOf k))
    trivial (fun h => nomatch h)
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨⟨htri, -, hx⟩, hmem, hD⟩ := Repaired.tb_ok_instanceOf k
  refine ⟨h1, h2, Family.Domain.TriangleBoundaryGeneral.ok_of_triangleBoundary
    ⟨⟨htri, ?_, hx⟩, hmem, hD⟩, h4, h5, h6, h7, h8⟩
  show triAB.m ∈ frontier (instanceOf .triangleBoundary .one k).domain
  rw [show (instanceOf .triangleBoundary .one k).domain = unitTriangle from hD]
  exact mAB_frontier

theorem midInst_domain (k : ℕ) : (midInst k).domain = canonTriangle 1 1 1 :=
  canonTriangle_one.symm

theorem midInst_splitOffset (k : ℕ) : startSplitOffsetOf (midInst k) = 0 := by
  unfold startSplitOffsetOf
  rw [midInst_domain, canonTriangle_one, splitPointOf_unitTriangle]
  exact dist_self _

/-! ## 2. The upper bounds -/

/-- **[Czyzowicz2015Wireless] Theorem 1** over the equilateral instances: `3/2 + y`. -/
theorem obligation_Czyzowicz2015Wireless_triangle_two_wireless_0_equilateral :
    Claims.evacuation.obligation_Czyzowicz2015Wireless_triangle_two_wireless_0
      equilateral equilateral_assumptions := by
  obtain ⟨A, h1, h2, h3, ⟨w0, hw0, hD0⟩, hA⟩ :=
    obligation_Czyzowicz2015Wireless_triangle_two_wireless_0
  exact ⟨A, h1, h2, h3, ⟨w0, ⟨hw0, domain_eq w0.2.2.2.1 hD0⟩, hD0⟩, fun w hw hD => hA w hw.1 hD⟩

/-- **[Georgiou2026Triangle] Theorem 1 (upper bound) on the equilateral triangle**:
`(a+b+c)/2 = 3/2` from the best start, a midpoint. -/
theorem obligation_Georgiou2026Triangle_triangle_two_wireless_1_equilateral :
    Claims.evacuation.obligation_Georgiou2026Triangle_triangle_two_wireless_1
      equilateral equilateral_assumptions := by
  obtain ⟨A, h1, h2, h3, -, hA⟩ := obligation_Czyzowicz2015Wireless_triangle_two_wireless_0
  have hk : Models.parts_triangle_two_wireless.robots.ok A.1.k := A.2.1
  refine ⟨A, h1, h2, h3, ⟨⟨midInst A.1.k, midInst_wf hk⟩, ⟨rfl, midInst_domain _⟩,
    midInst_splitOffset _⟩, fun w hw hD => ?_⟩
  have hdom : w.1.domain = canonTriangle 1 1 1 := hw.2
  have hs := sides_eq hdom
  obtain ⟨hsol, hcost⟩ := hA w hw.1
    ⟨congrArg Prod.fst hs, congrArg (fun s => s.2.1) hs, congrArg (fun s => s.2.2) hs⟩
  refine ⟨hsol, hcost.trans ?_⟩
  show 3 / 2 + startOffsetOf w.1 ≤
    ((triSides w.1.domain).1 + (triSides w.1.domain).2.1 + (triSides w.1.domain).2.2) / 2
  rw [startOffset_zero hdom hD, bound_eq hdom, add_zero]

/-! ## 3. The lower bound

An algorithm of the model, read on the unit triangle, is an algorithm of the variant whose domain
is the unit triangle only, with the time `shapeBound unitTriangle`; `lower_startBound` applies. -/

/-- The parts of the variant with the unit equilateral triangle as the only domain. -/
noncomputable def unitParts : Parts :=
  { Models.parts_triangle_two_wireless with domain := Family.Domain.TriangleBoundary.meaning }

/-- The strategy with its time on the unit triangle as a function of the start. -/
noncomputable def unitAlg (alg : SearchStrategy) : SearchStrategy :=
  { alg with startBound := alg.shapeBound unitTriangle }

theorem wf_general {w : SearchInstance} (h : WellFormed unitParts w) :
    WellFormed Models.parts_triangle_two_wireless w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, Family.Domain.TriangleBoundaryGeneral.ok_of_triangleBoundary h3, h4, h5, h6, h7, h8⟩

theorem wf_unit {w : SearchInstance} (h : WellFormed Models.parts_triangle_two_wireless w)
    (hD : w.domain = unitTriangle) : WellFormed unitParts w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, ⟨h3.1, h3.2.1, hD⟩, h4, h5, h6, h7, h8⟩

theorem unitAlg_admissible {alg : SearchStrategy}
    (h : Admissible Models.parts_triangle_two_wireless alg) : Admissible unitParts (unitAlg alg) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, fun w hw => h2 w (wf_general hw), fun w hw => h3 w (wf_general hw),
    fun w hw => h4 w (wf_general hw), fun w w' hw hw' => h5 w w' (wf_general hw) (wf_general hw'),
    fun w hw => h6 w (wf_general hw), h7, h8⟩

/-- **The time of an algorithm that solves the equilateral instances** is at least `3/2 + y`. -/
theorem lower_shapeBound (alg : equilateral.Algo)
    (hsol : ∀ w : equilateral.World, equilateral.admits alg w → equilateral.Solves alg w)
    (w₀ : equilateral.World) (hw₀ : equilateral.admits alg w₀) :
    3 / 2 + startOffsetOf w₀.1 ≤ alg.1.shapeBound w₀.1.domain w₀.1.start := by
  have hD₀ : w₀.1.domain = unitTriangle := hw₀.2.trans canonTriangle_one
  rw [hD₀]
  refine lower_startBound (axes := Models.axes_triangle_two_wireless) (P := unitParts)
    rfl rfl rfl rfl rfl rfl rfl (fun k (hk : k = 2) => by omega)
    ⟨unitAlg alg.1, unitAlg_admissible alg.2⟩ ?_ ⟨w₀.1, wf_unit w₀.2 hD₀⟩ hw₀.1
  intro w hw
  have hD : w.1.domain = unitTriangle := w.2.2.2.1.2.2
  have h : ∀ i : Fin alg.1.k, i.val ∉ w.1.faulty →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ alg.1.shapeBound w.1.domain w.1.start ∧
        ∃ e ∈ w.1.exits, alg.1.γ w.1 alg.1.coins i t = e :=
    hsol ⟨w.1, wf_general w.2⟩ ⟨hw, hD.trans canonTriangle_one.symm⟩
  rw [hD] at h
  exact h

/-- **[Georgiou2026Triangle] Theorem 1 (lower bound) on the equilateral triangle**:
`(a+b+c)/2 = 3/2`, for every start offset. -/
theorem obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_equilateral :
    Claims.evacuation.obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0
      equilateral equilateral_assumptions := by
  intro alg hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have h1 := lower_shapeBound alg hsol w₀ hw₀
  have h0 : 0 ≤ startOffsetOf w₀.1 := by
    unfold startOffsetOf; split_ifs <;> exact Metric.infDist_nonneg
  have h2 : equilateral.cost alg w₀ = alg.1.shapeBound w₀.1.domain w₀.1.start := by
    show alg.1.dist.expect (fun _ => measureOf Models.parts_triangle_two_wireless alg.1 w₀.1) = _
    rw [SearchDistribution.expect_const]
    rfl
  rw [h2]
  show ((triSides w₀.1.domain).1 + (triSides w₀.1.domain).2.1 + (triSides w₀.1.domain).2.2) / 2 - ε ≤ _
  rw [bound_eq hw₀.2]
  linarith

/-- **The optimality row on the equilateral triangle**: `3/2` is tight from the best start. -/
theorem obligation_optimal_time_triangle_two_wireless_equilateral :
    Claims.evacuation.obligation_optimal_time_triangle_two_wireless
      equilateral equilateral_assumptions :=
  ⟨obligation_Georgiou2026Triangle_triangle_two_wireless_1_equilateral,
    obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_equilateral⟩

/-! ## 4. The time unconstrained (from `Repaired.lean`) -/

/-- Two robots evacuate the equilateral triangle from every start on its boundary. -/
theorem triangle_two_wireless_tour_equilateral :
    ∃ A : equilateral.Algo, (∃ w, equilateral.admits A w) ∧
      ∀ w, equilateral.admits A w → equilateral.Solves A w := by
  obtain ⟨A, -, -, -, ⟨w0, hw0, -⟩, hA⟩ :=
    obligation_Czyzowicz2015Wireless_triangle_two_wireless_0_equilateral
  refine ⟨A, ⟨w0, hw0⟩, fun w hw => ?_⟩
  have hs := sides_eq (w := w.1) hw.2
  exact (hA w hw
    ⟨congrArg Prod.fst hs, congrArg (fun s => s.2.1) hs, congrArg (fun s => s.2.2) hs⟩).1

/-- [Czyzowicz2015Wireless] Theorem 1 on the equilateral triangle — **weakened**: the time is
unconstrained (the survey's `3/2 + y`). -/
theorem Czyzowicz2015Wireless_triangle_two_wireless_0_weakened_equilateral :
    Claim equilateral Bound.finite Bound.finite Bound.finite Bound.finite := by
  obtain ⟨A, hin, hA⟩ := triangle_two_wireless_tour_equilateral
  exact ⟨A, trivial, trivial, trivial, trivial, hin, hA⟩

/-- [Georgiou2026Triangle] Theorem 1 on the equilateral triangle — **weakened**: the time is
unconstrained (the survey's `(a+b+c)/2`), and the source treats every non-obtuse triangle. -/
theorem Georgiou2026Triangle_triangle_two_wireless_1_weakened_equilateral :
    Claim equilateral Bound.finite Bound.finite Bound.finite Bound.finite :=
  Czyzowicz2015Wireless_triangle_two_wireless_0_weakened_equilateral

#print axioms obligation_Czyzowicz2015Wireless_triangle_two_wireless_0_equilateral
#print axioms obligation_optimal_time_triangle_two_wireless_equilateral
#print axioms Georgiou2026Triangle_triangle_two_wireless_1_weakened_equilateral

end MobilityMatters.Survey.EvacuationRows.TriangleEquilateral
