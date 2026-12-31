module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram
public import MobilityMatters.Survey.MutualVisibility.Shared.PtExt

@[expose] public section

/-!
# Steering against the seven-colour program: a hop along the line to the dead centre

Hub task 6937, on open point O3 of the contract of task 6917.  The program studied is **our own**
(repaired) program of `RepairedProgram.lean`, not the printed algorithm of [Pramanick2026Mutual]
(publisher PDF, pp. 470-486; Theorem 1, p. 486).  No survey row is booked here, and nothing here
speaks against Theorem 1 itself.

**The start** `steerStart d`, nine OFF robots, `d > 0` small: robot 0 at `q = (0,0)`, robot 1 at
`x = (3,-3)`, robot 2 at `-(1+d) x`, and the pairs `±(3,1)`, `±(9,-1)`, `±(6,0)`.  Robots 0 and 2 are
faulty from the beginning, robot 1 becomes faulty during hop 0, the other six are not faulty.

**The attack.**  Robot 2 is hidden from robot 1 behind `q`, so the view of robot 1 does not depend
on `d`.  In this view `q` and `c = (6,0)` are both best possible centres, without error.  The line
`x c` is perpendicular to `x q`, so with the centre `c` robot 1 hops along the line through `q` and
`x`.  It loses its mobility at `(1+d) x`.  Now the positions are symmetric under the half-turn about
the dead robot 0, and the start was symmetric about no robot.  The mantissa is irrelevant: only the
hop length `> 0` is used.  No hypothesis on the mantissa (O2) is needed.

**What is not in Lean.**  The continuation: under a half-turn symmetric schedule with symmetric
frames the six other robots stay in opposite pairs, and `opposite_hidden` then hides each pair for
ever.  This was run with exact fractions (`attack.py`, notes of task 6937), as was the check that
E1, E2 and E3 do not apply (`excluded` in the script; the coordinator reran it on 24 Dec 2026); E0 is
excluded by `steerStart_not_halfTurn`.  `steering` speaks about positions only: that the lights are
symmetric too is checked by the script, not in Lean.  An engine run, and hence
the negation of `WholeProgramStmt`, is NOT formalised.

The hop need not lie exactly on the line: with all second coordinates times `1001/1000`, robots 1 and 2
can both stop at opposite points of slightly oblique hops, with the same end (exact simulation only).
So a rule "never hop along a seen line" is not enough.

The proposed change of the rule, for views with several best centres, is in the notes of task 6937;
it is a conjecture and is not stated here.

| source | Lean name | status |
|---|---|---|
| own, the view of robot 1 does not depend on `d` | `steerStart_view` | PROVED (`0 < d`) |
| own, both `q` and `c` are best centres | `bestCentre_q`, `bestCentre_c` | PROVED |
| own, a hop has a length, and it is positive | `exists_hopLength`, `hopLength_pos` | PROVED |
| own, the start is symmetric about no robot (no E0) | `steerStart_not_halfTurn` | PROVED (`0 < d`) |
| own, a stop on the hop makes the positions symmetric about robot 0 | `steering` | PROVED (every mantissa, `0 < d ≤ d₀`) |
| own, opposite robots are hidden from each other | `opposite_hidden` | PROVED |
| own, robot 1 need not wait at the start | `x_not_blocked` | PROVED |
| own, the full run and `¬ WholeProgramStmt` | none | NOT STATED; run by exact simulation only |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedSteering

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram

noncomputable section

open Classical

/-! ## Points and the start -/

/-- The point with coordinates `(a, b)`. -/
def pt (a b : ℝ) : P := !₂[a, b]

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := by simp [pt]

@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := by simp [pt]

theorem pt_ext {u v : P} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  Shared.PtExt.pt_ext h0 h1

theorem pt_inj {a b a' b' : ℝ} : pt a b = pt a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun p : P => p 0) h, by simpa using congrArg (fun p : P => p 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Strict betweenness in coordinates. -/
theorem pt_mem_openSegment {a b a₁ b₁ a₂ b₂ : ℝ} :
    pt a b ∈ openSegment ℝ (pt a₁ b₁) (pt a₂ b₂) ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ a = a₁ + t * (a₂ - a₁) ∧ b = b₁ + t * (b₂ - b₁) := by
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, h⟩
    refine ⟨t, h0, h1, ?_, ?_⟩
    · simpa using (congrArg (fun p : P => p 0) h).symm
    · simpa using (congrArg (fun p : P => p 1) h).symm
  · rintro ⟨t, h0, h1, ha, hb⟩
    exact ⟨t, ⟨h0, h1⟩, pt_ext (by simp [ha]) (by simp [hb])⟩

/-- The point `x` of robot 1. -/
def xPos : P := pt 3 (-3)

/-- The **start** of the attack. -/
def steerStart (d : ℝ) : Config 9 :=
  ![pt 0 0, pt 3 (-3), pt (-3 * (1 + d)) (3 * (1 + d)), pt 3 1, pt (-3) (-1), pt 9 (-1), pt (-9) 1,
    pt 6 0, pt (-6) 0]

/-- The view of robot 1, its own point included; every robot shows OFF. -/
def xView : HView :=
  {(pt 0 0, .off), (pt 3 (-3), .off), (pt 3 1, .off), (pt (-3) (-1), .off), (pt 9 (-1), .off),
    (pt 6 0, .off)}

theorem mem_pts_xView {z : P} : z ∈ pts xView ↔
    z = pt 0 0 ∨ z = pt 3 (-3) ∨ z = pt 3 1 ∨ z = pt (-3) (-1) ∨ z = pt 9 (-1) ∨ z = pt 6 0 := by
  simp [pts, xView]

/-- Robot 1 sees exactly the robots 0, 3, 4, 5, 7 and itself. -/
theorem sees_iff {d : ℝ} (hd : 0 < d) (j : Fin 9) :
    SeesOpaque (steerStart d) 1 j ↔ j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 := by
  have hid2 : ¬ SeesOpaque (steerStart d) 1 2 := fun h => by
    refine h 0 (by decide) (by decide) ?_
    simp only [steerStart, Matrix.cons_val]
    rw [pt_mem_openSegment]
    have : (0 : ℝ) < 2 + d := by linarith
    refine ⟨1 / (2 + d), by positivity, by rw [div_lt_one this]; linarith, ?_, ?_⟩ <;>
      field_simp <;> ring
  have hid6 : ¬ SeesOpaque (steerStart d) 1 6 := fun h => by
    refine h 4 (by decide) (by decide) ?_
    simp only [steerStart, Matrix.cons_val]
    rw [pt_mem_openSegment]
    exact ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hid8 : ¬ SeesOpaque (steerStart d) 1 8 := fun h => by
    refine h 4 (by decide) (by decide) ?_
    simp only [steerStart, Matrix.cons_val]
    rw [pt_mem_openSegment]
    exact ⟨2 / 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have key : ∀ j : Fin 9, j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 →
      SeesOpaque (steerStart d) 1 j := by
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) l h1 h2 h <;> fin_cases l <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (simp only [steerStart, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta] at h
         rw [pt_mem_openSegment] at h
         obtain ⟨t, h0, h1, ha, hb⟩ := h
         linarith)
  refine ⟨fun h => ?_, key j⟩
  fin_cases j <;> first | decide | exact absurd h hid2 | exact absurd h hid6 | exact absurd h hid8

/-- **The view of robot 1 does not depend on `d`**: robot 2 is hidden behind robot 0. -/
theorem steerStart_view {d : ℝ} (hd : 0 < d) :
    (Finset.univ.filter fun j => SeesOpaque (steerStart d) 1 j).image
      (fun j => (steerStart d j, HopColour.off)) = xView := by
  have : (Finset.univ.filter fun j => SeesOpaque (steerStart d) 1 j) = {0, 1, 3, 4, 5, 7} := by
    ext j; simp [sees_iff hd]
  rw [this]
  simp [Finset.image_insert, steerStart, xView]

/-! ## Two best centres -/

theorem bestCentre_of_exact {p c : P} {O : HView} (hc : Candidate p O c) (h : CentreUpTo p O c 0)
    (hs : c ∈ pts O) : BestCentre p O c :=
  ⟨hc, 0, h, fun _ _ _ h' => ⟨h'.1, fun _ _ => hs⟩⟩

theorem cr_pt (a b a₁ b₁ a₂ b₂ : ℝ) : cr (pt a b) (pt a₁ b₁) (pt a₂ b₂) =
    (a₁ - a) * (b₂ - b) - (b₁ - b) * (a₂ - a) := by simp [cr, wedge]

theorem opp_pt (a b a' b' : ℝ) :
    pt a b + (1 : ℝ) • (pt a b - pt a' b') = pt (2 * a - a') (2 * b - b') :=
  pt_ext (by simp; ring) (by simp; ring)

/-- A robot may stand behind a seen robot. -/
theorem mayStand_behind {a b a' b' : ℝ} (hb : pt a' b' ∈ pts xView) (hne : b' ≠ -3) (t : ℝ)
    (h0 : 0 < t) (h1 : t < 1) (ha : a' = 3 + t * (a - 3)) (hb' : b' = -3 + t * (b - -3)) :
    MayStand xPos xView (pt a b) :=
  Or.inr ⟨_, hb, fun h => hne (pt_inj.1 h).2, pt_mem_openSegment.2 ⟨t, h0, h1, ha, hb'⟩⟩

/-- **The dead robot 0 is a best centre** in the view of robot 1. -/
theorem bestCentre_q : BestCentre xPos xView (pt 0 0) := by
  have hq : pt 0 0 ∈ pts xView := by simp [mem_pts_xView]
  refine bestCentre_of_exact ⟨?_, ⟨pt 6 0, by simp [mem_pts_xView], ?_⟩, Or.inl hq⟩
    ⟨le_rfl, fun z hz hcr => ⟨1, one_pos, by norm_num, by norm_num, ?_⟩⟩ hq
  · rw [xPos, Ne, pt_inj]; norm_num
  · rw [xPos, cr_pt]; norm_num
  · rw [mem_pts_xView] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [opp_pt]
    · exact absurd (by rw [xPos, cr_pt]; norm_num) hcr
    · exact absurd (by rw [xPos, cr_pt]; norm_num) hcr
    · exact Or.inl (by rw [mem_pts_xView]; norm_num [pt_inj])
    · exact Or.inl (by rw [mem_pts_xView]; norm_num [pt_inj])
    · exact mayStand_behind (a' := -3) (b' := -1) (by simp [mem_pts_xView]) (by norm_num) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact mayStand_behind (a' := -3) (b' := -1) (by simp [mem_pts_xView]) (by norm_num) (2 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Robot 7, at `(6,0)`, is a best centre too**: the wrong one. -/
theorem bestCentre_c : BestCentre xPos xView (pt 6 0) := by
  have hq : pt 6 0 ∈ pts xView := by simp [mem_pts_xView]
  refine bestCentre_of_exact ⟨?_, ⟨pt 0 0, by simp [mem_pts_xView], ?_⟩, Or.inl hq⟩
    ⟨le_rfl, fun z hz hcr => ⟨1, one_pos, by norm_num, by norm_num, ?_⟩⟩ hq
  · rw [xPos, Ne, pt_inj]; norm_num
  · rw [xPos, cr_pt]; norm_num
  · rw [mem_pts_xView] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [opp_pt]
    · exact mayStand_behind (a' := 9) (b' := -1) (by simp [mem_pts_xView]) (by norm_num) (2 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact absurd (by rw [xPos, cr_pt]; norm_num) hcr
    · exact Or.inl (by rw [mem_pts_xView]; norm_num [pt_inj])
    · exact mayStand_behind (a' := 9) (b' := -1) (by simp [mem_pts_xView]) (by norm_num) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact Or.inl (by rw [mem_pts_xView]; norm_num [pt_inj])
    · exact absurd (by rw [xPos, cr_pt]; norm_num) hcr

/-! ## The length of a hop -/

/-- A hop has positive length. -/
theorem hopLength_pos {μ : Mantissa} {p : P} {c : HopColour} {O : HView} {δ : ℝ}
    (h : IsHopLength μ p c O δ) : 0 < δ := by
  obtain ⟨ρ, ⟨⟨z, _, hz, rfl⟩, _⟩, n, rfl, _⟩ := h
  have h1 : 0 < μ.val p c O := lt_of_lt_of_le (by norm_num) (μ.mem p c O).1
  have h2 : 0 < dist p z := dist_pos.2 (Ne.symm hz)
  positivity

/-- **A hop length exists** as soon as another robot is seen. -/
theorem exists_hopLength (μ : Mantissa) (p : P) (c : HopColour) (O : HView)
    (h : ∃ z ∈ pts O, z ≠ p) : ∃ δ, IsHopLength μ p c O δ := by
  obtain ⟨z₀, hz₀, hne₀⟩ := h
  obtain ⟨z, hz, hmin⟩ := ((pts O).filter (· ≠ p)).exists_min_image (dist p)
    ⟨z₀, Finset.mem_filter.2 ⟨hz₀, hne₀⟩⟩
  rw [Finset.mem_filter] at hz
  have hf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (μ.val p c O * dist p z))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (μ.val p c O * dist p z)
  have h1 : ∀ᶠ n in Filter.atTop, ∀ w ∈ pts O, w ≠ p →
      32 * ((1 / 2 : ℝ) ^ n * (μ.val p c O * dist p z)) ≤ dist p w := by
    rw [Filter.eventually_all_finset]
    intro w _
    by_cases hw : w = p
    · exact Filter.Eventually.of_forall fun _ h => absurd hw h
    · have := (hf.const_mul 32).eventually_le_const
        (by simpa using dist_pos.2 (Ne.symm hw) : (32 : ℝ) * 0 < dist p w)
      exact this.mono fun _ h _ => h
  have h2 : ∀ᶠ n in Filter.atTop, ∀ a ∈ pts O, ∀ b ∈ pts O, ∀ e ∈ pts O, cr a b e ≠ 0 →
      32 * ((1 / 2 : ℝ) ^ n * (μ.val p c O * dist p z) * dist a b) ≤ |cr a b e| := by
    simp only [Filter.eventually_all_finset]
    intro a _ b _ e _
    by_cases hw : cr a b e = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hw h
    · have := ((hf.mul_const (dist a b)).const_mul 32).eventually_le_const
        (by simpa using abs_pos.2 hw : (32 : ℝ) * (0 * dist a b) < |cr a b e|)
      exact this.mono fun _ h _ => h
  have h3 : ∃ n : ℕ, SmallStep p O ((1 / 2 : ℝ) ^ n * (μ.val p c O * dist p z)) :=
    (h1.and h2).exists
  exact ⟨_, dist p z, ⟨⟨z, hz.1, hz.2, rfl⟩, fun w hw hwp => hmin w (Finset.mem_filter.2 ⟨hw, hwp⟩)⟩,
    Nat.find h3, rfl, Nat.find_spec h3, fun m hm => Nat.find_min h3 hm⟩

/-! ## The direction and the steering -/

/-- The unit vector from `q` towards robot 1. -/
def outDir : P := (√2)⁻¹ • pt 1 (-1)

theorem hopDirection_out : HopDirection xPos xView outDir := by
  refine ⟨?_, Or.inl ⟨_, bestCentre_c, ?_⟩⟩
  · have h : ‖pt 1 (-1)‖ = √2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    rw [outDir, norm_smul, h, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    exact inv_mul_cancel₀ (by positivity)
  · rw [outDir, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [xPos]

/-- **The start is symmetric about no robot**, so the exclusion E0 does not apply. -/
theorem steerStart_not_halfTurn {d : ℝ} (hd : 0 < d) (b : Fin 9) :
    ¬ HalfTurnAbout (steerStart d) b := by
  intro h
  have key : ∀ i j : Fin 9, steerStart d j = Equiv.pointReflection (steerStart d b) (steerStart d i) →
      steerStart d j 0 = 2 * steerStart d b 0 - steerStart d i 0 ∧
        steerStart d j 1 = 2 * steerStart d b 1 - steerStart d i 1 := by
    intro i j e
    rw [e, pointReflection_eq]
    constructor <;> simp <;> ring
  obtain ⟨j, hj⟩ := h (![1, 0, 0, 1, 2, 0, 0, 0, 0] b)
  obtain ⟨e0, e1⟩ := key _ j hj
  clear hj key h
  fin_cases b <;> fin_cases j <;> simp [steerStart] at e0 e1 <;> linarith

/-- The robot opposite to `i`. -/
def opp : Fin 9 → Fin 9 := ![0, 2, 1, 4, 3, 6, 5, 8, 7]

/-- Robot 1 stopped at `(1+d) x` makes the positions symmetric about robot 0. -/
theorem stopped_halfTurn (d : ℝ) :
    HalfTurnAbout (Function.update (steerStart d) 1 (pt (3 * (1 + d)) (-3 * (1 + d)))) 0 := by
  intro i
  refine ⟨opp i, ?_⟩
  rw [pointReflection_eq]
  fin_cases i <;> refine pt_ext ?_ ?_ <;> simp [opp, steerStart, Function.update]

/-- **Steering** (O3 fails).  For every mantissa robot 1 has a hop from the start such that for every
small `d > 0`: its view is `xView`, the start is symmetric about no robot, and some stop on the way
makes the positions symmetric under the half-turn about robot 0. -/
theorem steering (μ : Mantissa) :
    ∃ y, IsHop μ xPos .off xView y ∧ ∃ d₀ > 0, ∀ d, 0 < d → d ≤ d₀ →
      (Finset.univ.filter fun j => SeesOpaque (steerStart d) 1 j).image
          (fun j => (steerStart d j, HopColour.off)) = xView ∧
        (∀ b, ¬ HalfTurnAbout (steerStart d) b) ∧
        ∃ s ∈ segment ℝ xPos y, HalfTurnAbout (Function.update (steerStart d) 1 s) 0 := by
  obtain ⟨δ, hδ⟩ := exists_hopLength μ xPos .off xView
    ⟨pt 0 0, by simp [mem_pts_xView], by rw [xPos, Ne, pt_inj]; norm_num⟩
  have hp := hopLength_pos hδ
  refine ⟨_, ⟨δ, outDir, hδ, hopDirection_out, rfl⟩, δ / 5, by positivity, fun d hd hle =>
    ⟨steerStart_view hd, steerStart_not_halfTurn hd, _, ?_, stopped_halfTurn d⟩⟩
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < √2 := by positivity
  have h53 : 3 * √2 ≤ 5 := by nlinarith
  rw [segment_eq_image']
  refine ⟨3 * √2 * d / δ, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one hp]
    calc 3 * √2 * d ≤ 5 * (δ / 5) := by gcongr
      _ = δ := by ring
  · refine pt_ext ?_ ?_ <;> (simp [xPos, outDir]; field_simp; try ring)

/-- **Opposite robots are hidden from each other** by the robot at the centre. -/
theorem opposite_hidden {k : ℕ} {s : Config k} {a b c : Fin k} (hab : b ≠ a) (hcb : b ≠ c)
    (h : s c = Equiv.pointReflection (s b) (s a)) : ¬ SeesOpaque s a c := by
  intro hs
  refine hs b hab hcb ?_
  rw [openSegment_eq_image', h, pointReflection_eq]
  refine ⟨1 / 2, by norm_num, pt_ext ?_ ?_⟩ <;> (simp; ring)

/-! ## Robot 1 is free to hop -/

/-- Robot 1 is **not blocked** at the start: it makes hop 0 at once. -/
theorem x_not_blocked : ¬ HopBlocked xPos xView := by
  rintro ⟨a, ha, b, hb, hne, -, -, h⟩
  have ha' : a.1 ∈ pts xView := Finset.mem_image_of_mem _ ha
  have hb' : b.1 ∈ pts xView := Finset.mem_image_of_mem _ hb
  rw [mem_pts_xView] at ha' hb'
  rcases ha' with e | e | e | e | e | e <;> rcases hb' with e' | e' | e' | e' | e' | e' <;>
    rw [e, e'] at h hne <;> first
    | exact hne rfl
    | (rw [xPos, pt_mem_openSegment] at h
       obtain ⟨t, h0, h1, -, h3⟩ := h
       linarith)

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedSteering
