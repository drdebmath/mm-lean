module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign

@[expose] public section

/-!
# A robot hidden from a balanced robot can have a rotational view: `HiddenViewStmt` is false

Hub task 7119, obligation B of `HiddenRuleDesign.lean` (#7069).  Source of the survey row: [Pramanick2026Mutual],
publisher PDF, pp. 470-486; Theorem 1, p. 486; mobility faults at any time, pp. 472, 474.  **The program of
#7069 is our own; the printed algorithm of [Pramanick2026Mutual] is not treated here, and nothing in this file
speaks for or against Theorem 1.  No survey row is booked.**

**The statement.**  `HiddenViewStmt`: if `c` is balanced, the team is not on one line and `z` does not see
`c`, then the view of `z` has no rotational symmetry about `z`, and no mirror whose normal is the line from
`z` to `c`.

**The answer.**  The first half is false (`not_hiddenViewStmt`): the view can have a rotation by 120 degrees.
The counterexample has 17 robots.  In the lattice coordinates `(a, b) = a (1, 0) + b (1/2, √3/2)`:
* `z = (0, 0)`, `c = (35, 0)`;
* `z` sees nine robots, three orbits of the rotation `(a, b) ↦ (-a - b, a)` by 120 degrees:
  `(30, 0), (-30, 30), (0, -30)`; `(40, 20), (-60, 40), (20, -60)`; `(60, -20), (-40, 60), (-20, -40)`;
* `z` does not see `c`, `(40, 0)`, `(45, 0)`, `(126, -42)`, `(84, 42)`, `(168, -56)`, `(112, 56)`;
* `c` is strictly between the two robots of every pair of `pair`.

**Why the hand argument of #7069 fails.**  It takes a seen robot at the least angle to the line `z c` and
says that its image points away from `c`.  This holds for a half-turn and for a mirror with normal `z c`, but
not for a rotation of odd order.  The tests of #7069 used rational points, and a finite set of rational points
that is not on one line has no rotation of order three.

**Consequences.**  `StableSafeStmt` has `HiddenViewStmt` as a premise, so as it stands it is true for no
reason (`stableSafeStmt_vacuous`); this is not a proof of safety.  `noLiveSteering_of_levels`, `Design.goal`,
`Design.row` and `row_of_stmts` have a false hypothesis.  No repair is proposed in this file.

## Status

| source | Lean name | status |
|---|---|---|
| own, #7069, B: views of robots hidden from a balanced robot | `not_hiddenViewStmt` | REFUTED: the negation is PROVED, no hypotheses |
| own, the configuration | `exists_rotational_hidden` | PROVED, no hypotheses |
| own, #7069, C with the premise B | `stableSafeStmt_vacuous` | `_vacuous`: the premise is false; safety stays open |
| own, #7069, second half of B: no mirror with normal `z c` | none | NOT STATED here; hand argument in the notes of #7119 |
| p. 486 Theorem 1, the row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenView

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop (Sim)
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign

noncomputable section

open Classical

/-! ## The triangular lattice -/

/-- The point with lattice coordinates `(a, b)`: `a (1, 0) + b (1/2, √3/2)`. -/
def lp (a : ℤ × ℤ) : P := !₂[(a.1 : ℝ) + a.2 / 2, (a.2 : ℝ) * (√3 / 2)]

theorem lp_zero (a : ℤ × ℤ) : lp a 0 = (a.1 : ℝ) + a.2 / 2 := by simp [lp]

theorem lp_one (a : ℤ × ℤ) : lp a 1 = (a.2 : ℝ) * (√3 / 2) := by simp [lp]

theorem sqrt3_half_pos : (0 : ℝ) < √3 / 2 := by positivity

theorem lp_injective : Function.Injective lp := fun a b h => by
  have h0 := congrArg (fun x : P => x 0) h
  have h1 := congrArg (fun x : P => x 1) h
  simp only [lp_zero, lp_one] at h0 h1
  have e2 : (a.2 : ℝ) = b.2 := mul_right_cancel₀ sqrt3_half_pos.ne' h1
  have e1 : (a.1 : ℝ) = b.1 := by rw [e2] at h0; linarith
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

/-- Strict betweenness in lattice coordinates: the two vectors from `p` have determinant `0` and a
negative inner product (twice it is the second expression). -/
def LB (a p b : ℤ × ℤ) : Prop :=
  (a.1 - p.1) * (b.2 - p.2) = (a.2 - p.2) * (b.1 - p.1) ∧
    2 * ((a.1 - p.1) * (b.1 - p.1)) + 2 * ((a.2 - p.2) * (b.2 - p.2)) +
      (a.1 - p.1) * (b.2 - p.2) + (a.2 - p.2) * (b.1 - p.1) < 0

instance (a p b : ℤ × ℤ) : Decidable (LB a p b) := inferInstanceAs (Decidable (_ ∧ _))

theorem norm_form_pos {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < 2 * (x * x) + 2 * (y * y) + x * y + y * x := by
  rcases h with h | h
  · nlinarith [sq_nonneg (x + 2 * y), mul_self_pos.2 h]
  · nlinarith [sq_nonneg (2 * x + y), mul_self_pos.2 h]

theorem sbtw_lp {a p b : ℤ × ℤ} : Sbtw ℝ (lp a) (lp p) (lp b) ↔ LB a p b := by
  have hc := sqrt3_half_pos
  constructor
  · intro h
    obtain ⟨hne, t, ht, e⟩ := sbtw_iff_opp.1 h
    have h0 := congrArg (fun x : P => x 0) e
    have h1 := congrArg (fun x : P => x 1) e
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, lp_zero, lp_one] at h0 h1
    have v2 : (b.2 : ℝ) - p.2 = -(t * (a.2 - p.2)) :=
      mul_right_cancel₀ hc.ne' (by linear_combination h1)
    have v1 : (b.1 : ℝ) - p.1 = -(t * (a.1 - p.1)) := by linear_combination h0 - v2 / 2
    have hu : (a.1 : ℝ) - p.1 ≠ 0 ∨ (a.2 : ℝ) - p.2 ≠ 0 := by
      by_contra hn
      push Not at hn
      refine hne (congrArg lp (Prod.ext ?_ ?_))
      · exact_mod_cast sub_eq_zero.1 hn.1
      · exact_mod_cast sub_eq_zero.1 hn.2
    have hN := mul_pos ht (norm_form_pos hu)
    constructor
    · have : ((a.1 : ℝ) - p.1) * (b.2 - p.2) = (a.2 - p.2) * (b.1 - p.1) := by rw [v1, v2]; ring
      exact_mod_cast this
    · have : 2 * (((a.1 : ℝ) - p.1) * (b.1 - p.1)) + 2 * ((a.2 - p.2) * (b.2 - p.2)) +
          (a.1 - p.1) * (b.2 - p.2) + (a.2 - p.2) * (b.1 - p.1) < 0 := by
        rw [v1, v2]; linarith
      exact_mod_cast this
  · rintro ⟨h0, h1⟩
    have hne : a ≠ p := by rintro rfl; simp at h1
    have g0 : ((a.1 : ℝ) - p.1) * (b.2 - p.2) = (a.2 - p.2) * (b.1 - p.1) := by exact_mod_cast h0
    have g1 : 2 * (((a.1 : ℝ) - p.1) * (b.1 - p.1)) + 2 * ((a.2 - p.2) * (b.2 - p.2)) +
          (a.1 - p.1) * (b.2 - p.2) + (a.2 - p.2) * (b.1 - p.1) < 0 := by exact_mod_cast h1
    have hu : (a.1 : ℝ) - p.1 ≠ 0 ∨ (a.2 : ℝ) - p.2 ≠ 0 := by
      by_contra hn
      push Not at hn
      rw [hn.1, hn.2] at g1; simp at g1
    have hN := norm_form_pos hu
    refine sbtw_iff_opp.2 ⟨lp_injective.ne hne, _, div_pos (neg_pos.2 g1) hN, ?_⟩
    ext m
    fin_cases m
    · simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, lp_zero]
      rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff hN.ne']
      linear_combination (-(3 / 2) * ((a.2 : ℝ) - p.2)) * g0
    · simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, lp_one]
      rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff hN.ne']
      linear_combination ((2 * ((a.1 : ℝ) - p.1) + (a.2 - p.2)) * (√3 / 2)) * g0

/-! ## The rotation by 120 degrees -/

/-- The rotation by 120 degrees in lattice coordinates. -/
def rot (a : ℤ × ℤ) : ℤ × ℤ := (-a.1 - a.2, a.1)

/-- The cube root of unity `-1/2 + (√3/2) i`. -/
def ω : Circle := ⟨⟨-1 / 2, √3 / 2⟩, by
  refine mem_sphere_zero_iff_norm.2 ?_
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h : ‖(⟨-1 / 2, √3 / 2⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h⟩

/-- The rotation by 120 degrees about the origin. -/
def R : P ≃ₗᵢ[ℝ] P := (cx.trans (rotation ω)).trans cx.symm

theorem cx_R (v : P) : cx (R v) = (⟨-1 / 2, √3 / 2⟩ : ℂ) * cx v := by
  show cx (cx.symm (rotation ω (cx v))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply]; rfl

theorem R_lp (a : ℤ × ℤ) : R (lp a) = lp (rot a) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine cx.injective ?_
  rw [cx_R]
  apply Complex.ext
  · rw [Complex.mul_re, cx_re, cx_im, cx_re]
    simp only [lp_zero, lp_one, rot, Int.cast_sub, Int.cast_neg]
    linear_combination (-(a.2 : ℝ) / 4) * h3
  · rw [Complex.mul_im, cx_re, cx_im, cx_im]
    simp only [lp_zero, lp_one, rot]
    ring

/-- The rotation fixes no direction. -/
theorem R_fix {v : P} (h : R v = v) : v = 0 := by
  have h1 := cx_R v
  rw [h] at h1
  have h2 : ((⟨-1 / 2, √3 / 2⟩ : ℂ) - 1) * cx v = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have := congrArg Complex.re h3
    norm_num at this
  · exact (LinearIsometryEquiv.map_eq_zero_iff cx).1 h3

/-! ## The configuration -/

/-- The 17 robots in lattice coordinates; robot 0 is `z`, robot 1 is `c`, robot 2 hides `c` from `z`. -/
def pts17 : Fin 17 → ℤ × ℤ :=
  ![(0, 0), (35, 0), (30, 0), (40, 0), (45, 0), (-30, 30), (0, -30), (40, 20), (-60, 40), (20, -60),
    (60, -20), (-40, 60), (-20, -40), (126, -42), (84, 42), (168, -56), (112, 56)]

/-- The team. -/
def team : Config 17 := fun i => lp (pts17 i)

/-- The robot on the other side of `c`. -/
def pair : Fin 17 → Fin 17 := ![3, 1, 4, 0, 2, 13, 14, 9, 15, 7, 11, 10, 16, 5, 6, 8, 12]

/-- The points that `z` sees, in lattice coordinates. -/
def seen9 : Finset (ℤ × ℤ) :=
  {(30, 0), (-30, 30), (0, -30), (40, 20), (-60, 40), (20, -60), (60, -20), (-40, 60), (-20, -40)}

theorem pts17_injective : Function.Injective pts17 := by decide +kernel

theorem team_injective : Function.Injective team := lp_injective.comp pts17_injective

theorem team_nonLinear : NonLinear team := by
  refine ⟨0, 2, 5, ?_⟩
  have h : (0 : ℝ) < √3 := by positivity
  have : cr (team 0) (team 2) (team 5) = 450 * √3 := by
    simp only [cr, wedge, PiLp.sub_apply, team, lp_zero, lp_one]
    simp [pts17]; ring
  rw [this]; positivity

theorem team_balanced : Balanced team 1 := by
  have hp : Function.Involutive pair := by unfold Function.Involutive; decide +kernel
  have h : ∀ i, i ≠ 1 → LB (pts17 i) (pts17 1) (pts17 (pair i)) := by decide +kernel
  exact ⟨hp.toPerm, fun i hi => sbtw_lp.2 (h i hi)⟩

/-- Sight in the team, in integers. -/
theorem sees_team {i j : Fin 17} :
    SeesOpaque team i j ↔ ∀ l, ¬ LB (pts17 i) (pts17 l) (pts17 j) := by
  refine ⟨fun h l hl => not_sees_of_sbtw (s := team) (sbtw_lp.2 hl) h, fun h l h1 h2 hm => ?_⟩
  exact h l (sbtw_lp.1 ⟨mem_segment_iff_wbtw.1 (openSegment_subset_segment _ _ _ hm),
    team_injective.ne h1, team_injective.ne h2⟩)

theorem team_hidden : ¬ SeesOpaque team 0 1 := fun h => sees_team.1 h 2 (by decide +kernel)

theorem hview_team : hview team 0 = (lp (0, 0), seen9.image lp) := by
  have h1 : ∀ j : Fin 17, j ≠ 0 → (∀ l, ¬ LB (pts17 0) (pts17 l) (pts17 j)) → pts17 j ∈ seen9 := by
    decide +kernel
  have h2 : ∀ a ∈ seen9, ∃ j : Fin 17, (j ≠ 0 ∧ ∀ l, ¬ LB (pts17 0) (pts17 l) (pts17 j)) ∧
      pts17 j = a := by decide +kernel
  refine Prod.ext rfl ?_
  ext q
  simp only [hview, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hj, hs⟩, rfl⟩
    exact ⟨_, h1 j hj (sees_team.1 hs), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, ⟨hj, hs⟩, rfl⟩ := h2 a ha
    exact ⟨j, ⟨hj, sees_team.2 hs⟩, rfl⟩

theorem team_rotational : Rotational (hview team 0) := by
  have h0 : ∀ v, R.toLinearEquiv.toAffineEquiv v = R v := fun _ => rfl
  refine ⟨R.toLinearEquiv.toAffineEquiv, 1, ⟨one_pos, fun x y => ?_⟩, ?_, fun v hv => R_fix hv⟩
  · rw [h0, h0, R.dist_map, one_mul]
  · have hrot : seen9.image rot = seen9 := by decide +kernel
    rw [hview_team]
    refine Prod.ext ?_ ?_
    · show R (lp (0, 0)) = _
      rw [R_lp]; rfl
    · show (seen9.image lp).image (fun v => R v) = seen9.image lp
      conv_rhs => rw [← hrot]
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun a _ => R_lp a

/-! ## The answer -/

/-- **A hidden robot with a rotational view**: 17 robots at distinct points, not on one line, robot 1
balanced, robot 0 does not see robot 1, and the view of robot 0 has a rotation by 120 degrees. -/
theorem exists_rotational_hidden : ∃ s : Config 17, Function.Injective s ∧ NonLinear s ∧
    Balanced s 1 ∧ ¬ SeesOpaque s 0 1 ∧ Rotational (hview s 0) :=
  ⟨team, team_injective, team_nonLinear, team_balanced, team_hidden, team_rotational⟩

/-- **`HiddenViewStmt` (B of #7069) is false.** -/
theorem not_hiddenViewStmt : ¬ HiddenViewStmt := fun h =>
  (h 17 team 1 0 team_injective team_nonLinear team_balanced team_hidden).1 team_rotational

/-- `StableSafeStmt` (C of #7069) as it stands holds only because its premise `HiddenViewStmt` is false.
**This is not a proof that a level is safe.** -/
theorem stableSafeStmt_vacuous : StableSafeStmt := fun h => absurd h not_hiddenViewStmt

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenView
