module

public import Mathlib.Analysis.Real.Cardinality
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopMargin
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopNoCollision
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedSteering

@[expose] public section

/-!
# Rule T does not prevent steering: `SteerFreeStmtT` is false

Hub task 6988.  `SteerFreeStmtT` of `RepairedHop.lean` (design, task 6971) says: given `MarginStmt`,
for every mantissa, in every admitted run, a robot `b` that never moves and about which the start is
not symmetric never becomes a centre of symmetry.  **This file proves the negation**
(`not_steerFreeStmtT`).  Source of the row: [Pramanick2026Mutual], publisher PDF, pp. 470-486;
Theorem 1, p. 486.  **The program is our own, not the printed algorithm of [Pramanick2026Mutual]**;
nothing here says anything about Theorem 1.  No survey row is booked.

**The run.**  Eleven OFF robots.  With `d = 10^-7` and up to a scale factor they start at

* 0: `q = (0,0)`;
* 1: `z = (28,98)` and 2: `w = -(1+d) z`;
* 3: `t = (28,-98)` and 4: `s = -(1+e) t`, where `e = -d/(1+2d)`;
* 5, 6: `±(28,0)`;  7, 8: `±(133,0)`;  9, 10: `±(0,128)`.

The robots 1 to 4 all look at the start, compute, and are stopped on their way; robot 0 is faulty from
the beginning, the robots 1 to 4 from time 12, where they then stand.  For none of the four a line is
trusted (`not_trusted`, `movers_free`), so each hops in its clearest direction.  For `d = 0` the two widest
gaps of each of them are equal, and the small displacement decides differently for the two robots of a
pair.  So the hops of 1 and 2 cross the line through `q` obliquely, and there are points on the two hops
that are opposite about `q`; the same holds for 3 and 4 (`pair_meet`).  Stopped there, all eleven robots
are symmetric about robot 0, which never moves, and the start is not (`steered`).

**Where the hand argument of `RepairedHop.lean` fails.**  It treats one pair and takes from a robot off
the line that is hidden from `x` that `y` makes a very short step, so that the two cannot become
opposite.  Here both robots of a pair make hops that are long against their displacement `d`.

**Generality.**  `steered` holds for every mantissa and every program that agrees with rule T, so
`steerFree_fails` refutes the property for each single mantissa.  A mantissa exists
(`mantissa_exists`, point O1 of `RepairedProgram.lean`): the classes of views are at most as many as
the reals.  `MarginStmt` is discharged by `HopMargin.margin`.

**Method.**  The start is scaled to integer points.  For each of the four robots a certificate `Cert`
(gaps, sines, signs) is checked by `decide +kernel` and carried over to the reals.

**What is not proved here.**  That non-faulty robots stay hidden for ever after time 12 was only seen in
an exact simulation (three values of `d`, a symmetric schedule): there the pairs (5,6), (7,8) and (9,10)
stay hidden and the goal is not reached.  So this file does not refute `WholeProgramStmtT`.  But
`wholeProgram_of` now has a false hypothesis and gives nothing, and `HopSpreadStmtT` covers only runs
without steering.  No repair is proposed.

| source | Lean name | status |
|---|---|---|
| own, O1: a mantissa exists | `mantissa_exists` : `MantissaExistsStmt` | PROVED |
| own, the four hops from the start | `target` | PROVED (hypotheses: `AgreesT`; the snapshot is the start, all OFF; a certificate `Cert.OK`, proved for 1 to 4 in `okZ`, `okW`, `okT`, `okS`) |
| own, the start is not excluded for robot 0 | `start_not_halfTurn`, `not_exclE2`, `not_exclE3` | PROVED |
| own, every robot completes cycles again and again | `run_fair` | PROVED |
| own, an admitted run that steers | `steered` | PROVED (hypothesis: `AgreesT`) |
| own, no single mantissa helps | `steerFree_fails` | PROVED |
| own, the negation of `SteerFreeStmtT` | `not_steerFreeStmtT` | PROVED (no hypothesis) |
| own, some non-faulty robots stay hidden for ever | none | NOT STATED; exact simulation only |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopSteerFree

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopNoCollision
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedSteering (pt pt_zero pt_one pt_ext)

noncomputable section

/-! ## Integer points -/

/-- The integer point as a point of the plane. -/
def toP (a : ℤ × ℤ) : P := pt a.1 a.2

/-- The signed area of two integer vectors. -/
def wz (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- The inner product of two integer vectors. -/
def dz (a b : ℤ × ℤ) : ℤ := a.1 * b.1 + a.2 * b.2

/-- The signed area of three integer points. -/
def crz (p a b : ℤ × ℤ) : ℤ := wz (a - p) (b - p)

theorem toP_sub (a b : ℤ × ℤ) : toP (a - b) = toP a - toP b :=
  pt_ext (by simp [toP]) (by simp [toP])

theorem toP_inj {a b : ℤ × ℤ} (h : toP a = toP b) : a = b := by
  have h0 := congrArg (fun x : P => x 0) h
  have h1 := congrArg (fun x : P => x 1) h
  simp only [toP, pt_zero, pt_one, Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

theorem wedge_toP (a b : ℤ × ℤ) : wedge (toP a) (toP b) = (wz a b : ℝ) := by
  simp [wedge, toP, wz]

theorem dotc_toP (a b : ℤ × ℤ) : dotc (toP a) (toP b) = (dz a b : ℝ) := by
  simp [dotc, toP, dz]

theorem norm_toP (a : ℤ × ℤ) : ‖toP a‖ ^ 2 = (dz a a : ℝ) := by
  rw [norm_sq_coord]; simp [toP, dz]; ring

theorem cr_toP (p a b : ℤ × ℤ) : cr (toP p) (toP a) (toP b) = (crz p a b : ℝ) := by
  rw [cr, ← toP_sub, ← toP_sub, wedge_toP, crz]

theorem dist_toP (a b : ℤ × ℤ) : dist (toP a) (toP b) = ‖toP (b - a)‖ := by
  rw [dist_comm, dist_eq_norm, toP_sub]

/-- Strict betweenness of integer points. -/
theorem toP_mem_openSegment {a b c : ℤ × ℤ} (hab : a ≠ b) :
    toP c ∈ openSegment ℝ (toP a) (toP b) ↔ crz c a b = 0 ∧ dz (a - c) (b - c) < 0 := by
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, h⟩
    have e0 := congrArg (fun x : P => x 0) h
    have e1 := congrArg (fun x : P => x 1) h
    simp only [toP, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt_zero,
      pt_one] at e0 e1
    have hpos : 0 < ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 := by
      by_contra hn
      have h2 : (b.1 : ℝ) - a.1 = 0 := by nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
      have h3 : (b.2 : ℝ) - a.2 = 0 := by nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
      exact hab (Prod.ext (by exact_mod_cast (sub_eq_zero.1 h2).symm)
        (by exact_mod_cast (sub_eq_zero.1 h3).symm))
    constructor
    · have : ((crz c a b : ℤ) : ℝ) = 0 := by
        simp only [crz, wz, Prod.fst_sub, Prod.snd_sub]; push_cast
        rw [← e0, ← e1]; ring
      exact_mod_cast this
    · have : ((dz (a - c) (b - c) : ℤ) : ℝ) < 0 := by
        simp only [dz, Prod.fst_sub, Prod.snd_sub]; push_cast
        rw [← e0, ← e1]
        have : 0 < t * (1 - t) * (((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2) :=
          mul_pos (mul_pos h0 (by linarith)) hpos
        nlinarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : ((a.1 : ℝ) - c.1) * (b.2 - c.2) - (a.2 - c.2) * (b.1 - c.1) = 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h1
      simp only [crz, wz, Prod.fst_sub, Prod.snd_sub] at this; push_cast at this; linarith
    have h2' : ((a.1 : ℝ) - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2) < 0 := by
      have : ((dz (a - c) (b - c) : ℤ) : ℝ) < 0 := by exact_mod_cast h2
      simp only [dz, Prod.fst_sub, Prod.snd_sub] at this; push_cast at this; linarith
    set u0 := (a.1 : ℝ) - c.1
    set u1 := (a.2 : ℝ) - c.2
    set v0 := (b.1 : ℝ) - c.1
    set v1 := (b.2 : ℝ) - c.2
    have hu : 0 < u0 ^ 2 + u1 ^ 2 := by
      by_contra hn
      have e0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
      have e1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
      rw [e0, e1] at h2'; linarith
    set D := u0 ^ 2 + u1 ^ 2 - (u0 * v0 + u1 * v1) with hD
    have hD0 : 0 < D := by linarith
    refine ⟨(u0 ^ 2 + u1 ^ 2) / D, ⟨by positivity, by rw [div_lt_one hD0]; linarith⟩, ?_⟩
    have b0 : (b.1 : ℝ) - a.1 = v0 - u0 := by simp only [v0, u0]; ring
    have b1 : (b.2 : ℝ) - a.2 = v1 - u1 := by simp only [v1, u1]; ring
    have c0 : (c.1 : ℝ) = a.1 - u0 := by simp only [u0]; ring
    have c1 : (c.2 : ℝ) = a.2 - u1 := by simp only [u1]; ring
    refine pt_ext ?_ ?_
    · simp only [toP, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt_zero]
      rw [b0, c0]; field_simp; rw [hD]; linear_combination (-u1) * h1'
    · simp only [toP, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt_one]
      rw [b1, c1]; field_simp; rw [hD]; linear_combination u0 * h1'

/-! ## Unit vectors far from given lines -/

/-- `s x ≤ y` from the squares. -/
theorem le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (le_abs_self x).trans (abs_le_of_sq_le_sq h hy)

theorem pos_of_sq {x : ℝ} (hx : 0 ≤ x) (h : 0 < x ^ 2) : 0 < x :=
  lt_of_le_of_ne hx fun h0 => by rw [← h0] at h; norm_num at h

/-- In coordinates along and across a unit vector. -/
theorem unit_split {v a : P} (hv : ‖v‖ = 1) : wedge v a ^ 2 + dotc v a ^ 2 = ‖a‖ ^ 2 := by
  rw [wedge_dot_sq, hv, one_mul]

theorem unit_dot {v a b : P} (hv : ‖v‖ = 1) :
    dotc a b = dotc v a * dotc v b + wedge v a * wedge v b := by
  have h : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_coord, hv]; norm_num
  simp only [dotc, wedge]; linear_combination (-(a 0 * b 0 + a 1 * b 1)) * h

theorem unit_wedge {v a b : P} (hv : ‖v‖ = 1) :
    wedge a b = dotc v a * wedge v b - wedge v a * dotc v b := by
  have h : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_coord, hv]; norm_num
  simp only [dotc, wedge]; linear_combination (-(a 0 * b 1 - a 1 * b 0)) * h

/-- **A narrow gap.**  If the angle between `a` and `b` is less than twice the angle with sine `σ`,
a unit vector that keeps the clearance `σ` to both lines has both vectors on one side. -/
theorem same_side {v a b : P} {σ : ℝ} (hv : ‖v‖ = 1) (hσ : 0 < σ) (hσ1 : 0 < 1 - 2 * σ ^ 2)
    (hb0 : 0 < ‖b‖) (ha : σ * ‖a‖ ≤ |wedge v a|) (hb : σ * ‖b‖ ≤ |wedge v b|)
    (hab : (1 - 2 * σ ^ 2) * (‖a‖ * ‖b‖) < dotc a b) (h : 0 < wedge v a) : 0 < wedge v b := by
  by_contra hn
  have hn' : wedge v b ≤ 0 := not_lt.1 hn
  rw [abs_of_pos h] at ha
  rw [abs_of_nonpos hn'] at hb
  have e1 := unit_split (a := a) hv
  have e2 := unit_split (a := b) hv
  have e3 := unit_dot (a := a) (b := b) hv
  have hA := norm_nonneg a
  have hxy : (σ * ‖a‖) * (σ * ‖b‖) ≤ wedge v a * -wedge v b :=
    mul_le_mul ha hb (by positivity) h.le
  have c1 : dotc v a ^ 2 ≤ (1 - σ ^ 2) * ‖a‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) ha 2; nlinarith
  have c2 : dotc v b ^ 2 ≤ (1 - σ ^ 2) * ‖b‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hb 2; nlinarith
  have hs : 0 ≤ 1 - σ ^ 2 := by nlinarith [sq_nonneg σ]
  have c3 : dotc v a * dotc v b ≤ (1 - σ ^ 2) * (‖a‖ * ‖b‖) := by
    refine le_of_sq (by positivity) ?_
    have := mul_le_mul c1 c2 (sq_nonneg _) (by positivity)
    nlinarith
  nlinarith

/-- **The widest gap is only just wide enough**: the clearance to one side cannot be much larger. -/
theorem not_far {v a b : P} {σ τ N : ℝ} (hv : ‖v‖ = 1) (hσ : 0 < σ) (hτ : 0 < τ)
    (hb : σ * ‖b‖ ≤ wedge v b) (hab : dotc a b < 0)
    (hN' : N ≤ ‖a‖ * ‖b‖)
    (hK : wedge a b ^ 2 < (τ ^ 2 + σ ^ 2) * (‖a‖ * ‖b‖) ^ 2 + 2 * τ * σ * (-dotc a b) * N) :
    wedge v a < τ * ‖a‖ := by
  by_contra hn
  have hn' := not_lt.1 hn
  have hA := norm_nonneg a
  have hB := norm_nonneg b
  have e1 := unit_split (a := a) hv
  have e2 := unit_split (a := b) hv
  have key : wedge a b ^ 2 = wedge v a ^ 2 * ‖b‖ ^ 2 + wedge v b ^ 2 * ‖a‖ ^ 2 +
      2 * (wedge v a * wedge v b) * (-dotc a b) := by
    rw [unit_wedge (a := a) (b := b) hv, unit_dot (a := a) (b := b) hv, ← e1, ← e2]; ring
  have i1 : τ ^ 2 * ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ wedge v a ^ 2 * ‖b‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hn' 2
    rw [mul_pow] at this
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have i2 : σ ^ 2 * ‖b‖ ^ 2 * ‖a‖ ^ 2 ≤ wedge v b ^ 2 * ‖a‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow] at this
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have i3 : τ * σ * N ≤ wedge v a * wedge v b := by
    calc τ * σ * N ≤ τ * σ * (‖a‖ * ‖b‖) := by gcongr
      _ = (τ * ‖a‖) * (σ * ‖b‖) := by ring
      _ ≤ _ := mul_le_mul hn' hb (by positivity) (le_trans (by positivity) hn')
  have i4 := mul_le_mul_of_nonneg_right i3 (by linarith : 0 ≤ -dotc a b)
  nlinarith

/-! ## Two hops that end at opposite points -/

/-- **Two directions on different sides reach every small vector between them.** -/
theorem meet {V V' a b o : P} {m n K R c χ : ℝ} (hχ : χ = 1 ∨ χ = -1) (hm : 0 < m) (hn : 0 < n)
    (hR0 : 0 < R) (h1 : m ≤ wedge V a) (h2 : m ≤ wedge V b) (h3 : wedge V' a ≤ -n) (h4 : n ≤ wedge V' b)
    (hK : 0 < χ * wedge a b) (hK' : χ * wedge a b ≤ K) (s1 : 0 < χ * wedge o V')
    (s2 : 0 < χ * wedge V o) (r1 : |wedge o V'| ≤ R) (r2 : |wedge V o| ≤ R)
    (hc : R * K ≤ 2 * m * n * c) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ c ∧ 0 < β ∧ β ≤ c ∧ α • V + β • V' = o := by
  have hK0 : 0 < K := hK.trans_le hK'
  have pl : wedge V V' * wedge a b = wedge V a * wedge V' b - wedge V b * wedge V' a := by
    simp only [wedge]; ring
  have h5 : 2 * m * n ≤ wedge V V' * wedge a b := by
    rw [pl]
    have i1 := mul_le_mul h1 h4 hn.le (hm.le.trans h1)
    have i2 := mul_le_mul h2 (by linarith : n ≤ -wedge V' a) hn.le (hm.le.trans h2)
    nlinarith
  have hχ2 : χ * χ = 1 := by rcases hχ with rfl | rfl <;> norm_num
  have hmn : 0 < 2 * m * n := by positivity
  have h6 : 2 * m * n ≤ (χ * wedge V V') * (χ * wedge a b) := by
    calc _ ≤ _ := h5
      _ = (χ * χ) * (wedge V V' * wedge a b) := by rw [hχ2, one_mul]
      _ = _ := by ring
  have hQ : 0 < χ * wedge V V' := by
    by_contra hq
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hq)) hK.le]
  have h7 : 2 * m * n ≤ (χ * wedge V V') * K := h6.trans (mul_le_mul_of_nonneg_left hK' hQ.le)
  have hc0 : 0 < c := by
    by_contra hq
    nlinarith [mul_pos hR0 hK0, mul_nonneg hmn.le (neg_nonneg.2 (not_lt.1 hq))]
  have h8 : R ≤ c * (χ * wedge V V') := by
    have : R * K ≤ c * (χ * wedge V V') * K := by nlinarith
    exact le_of_mul_le_mul_right this hK0
  have ab : ∀ x : ℝ, 0 < χ * x → χ * x = |x| := by
    rcases hχ with rfl | rfl <;> intro x hx
    · rw [one_mul] at hx ⊢; exact (abs_of_pos hx).symm
    · rw [abs_of_neg (by linarith)]; ring
  refine ⟨(χ * wedge o V') / (χ * wedge V V'), (χ * wedge V o) / (χ * wedge V V'), by positivity,
    ?_, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hQ, ab _ s1]; linarith
  · rw [div_le_iff₀ hQ, ab _ s2]; linarith
  · have hq : wedge V V' ≠ 0 := fun h => by rw [h] at hQ; simp at hQ
    have hx : χ ≠ 0 := by rcases hχ with rfl | rfl <;> norm_num
    rw [mul_div_mul_left _ _ hx, mul_div_mul_left _ _ hx]
    ext i
    fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;>
      field_simp <;> simp only [wedge] <;> ring

/-! ## The length of a hop from below -/

/-- **A hop is not too short**: if `2 c` is a small step then the hop is at least `c`. -/
theorem hop_long {μ : Mantissa} {p : P} {c : HopColour} {O : HView} {δ e : ℝ}
    (h : IsHopLengthT μ p c O δ) (hs : SmallStepT p O (2 * e)) : e ≤ δ := by
  obtain ⟨ρ, ⟨⟨z, hz, hzp, hρ⟩, -⟩, n, rfl, -, hmin⟩ := h
  obtain ⟨v, σ, hv, hd, ht⟩ := hs
  have hm := (μ.mem p c O).1
  have hρ0 : 0 < ρ := by rw [← hρ]; exact dist_pos.2 hzp.symm
  have hσ : σ ≤ 1 := by
    have h1 := hv.2 z hz hzp
    have h2 := abs_wedge_le v (z - p)
    rw [hv.1, one_mul, ← dist_eq_norm, dist_comm] at h2
    rw [hρ] at h1 h2
    by_contra hc
    nlinarith [not_le.1 hc]
  cases n with
  | zero =>
    have h1 := hd z hz hzp
    rw [hρ] at h1
    rw [pow_zero, one_mul]
    nlinarith
  | succ n =>
    by_contra hlt
    refine hmin n (Nat.lt_succ_self n) ⟨v, σ, hv, ?_⟩
    have hle : (1 / 2 : ℝ) ^ n * (μ.val p c O * ρ) ≤ 2 * e := by
      rw [pow_succ] at hlt; linarith [not_le.1 hlt]
    refine ⟨fun x hx hxp => ?_, fun a ha b hb d hd' hne => ?_⟩
    · linarith [hd x hx hxp]
    · have := ht a ha b hb d hd' hne
      have := mul_le_mul_of_nonneg_right hle (dist_nonneg (x := a) (y := b))
      linarith

/-! ## The start and the certificates of the four views -/

/-- The **start**, eleven OFF robots, times `10^7 (10^7 + 2)`: `q = 0`, `z = (28,98)`,
`w = -(1 + 10^-7) z`, `t = (28,-98)`, `s = -(1 - 1/(10^7+2)) t`, `±(28,0)`, `±(133,0)`, `±(0,128)`. -/
def pos : Fin 11 → ℤ × ℤ := ![
    (0, 0),
    (2800000560000000, 9800001960000000),
    (-2800000840000056, -9800002940000196),
    (2800000560000000, -9800001960000000),
    (-2800000280000000, 9800000980000000),
    (2800000560000000, 0),
    (-2800000560000000, 0),
    (13300002660000000, 0),
    (-13300002660000000, 0),
    (0, 12800002560000000),
    (0, -12800002560000000)]

/-- No third robot stands strictly between the robots `i` and `j`. -/
abbrev Visz (i j : Fin 11) : Prop :=
  ∀ l, l ≠ i → l ≠ j → ¬ (crz (pos l) (pos i) (pos j) = 0 ∧ dz (pos i - pos l) (pos j - pos l) < 0)

/-- The data of one view: integers that certify what the robot `i` computes. -/
structure Cert where
  /-- the robot that looks -/
  i : Fin 11
  /-- the robots it sees, by the angle of their lines, beginning behind the widest gap -/
  ord : Fin 8 → Fin 11
  /-- the side of the hop on which each robot lies -/
  ε : Fin 11 → ℤ
  /-- the clearance, times `10^14` -/
  sn : ℤ
  /-- a slightly larger number -/
  s1 : ℤ
  /-- a direction with that clearance -/
  g : ℤ × ℤ
  /-- a small step -/
  C : ℤ
  /-- a lower bound for a product of two lengths -/
  N : ℤ
  /-- the length of the first vector, rounded down -/
  m0 : ℤ
  /-- the length of the last vector, rounded down -/
  m7 : ℤ
  /-- the seen robot whose partner is hidden -/
  z0 : Fin 8
  /-- covectors that separate the seen robots from the points opposite to `z0` -/
  cov : Fin 8 → ℤ × ℤ
  /-- a line with a smaller error with possible partners -/
  jb : Fin 8
  /-- its partners: behind which robot -/
  px : Fin 8 → Fin 8
  /-- how far behind, numerator -/
  pn : Fin 8 → ℤ
  /-- how far behind, denominator -/
  pd : Fin 8 → ℤ
  /-- the position of robot 0 in `ord` -/
  n0 : Fin 8
  /-- the partners for the centre at robot 0: behind which robot -/
  qx : Fin 8 → Fin 8
  /-- how far behind -/
  qn : Fin 8 → ℤ
  /-- their error -/
  η : ℤ

/-- The view of the robot `z` at the start. -/
def certZ : Cert where
  i := 1
  ord := ![4, 8, 6, 0, 10, 5, 9, 7]
  ε := ![-1, 0, 0, 0, -1, -1, -1, -1, -1, 1, -1]
  sn := 36670479635608
  s1 := 36707150115243
  g := (1731055268242853, -682318075360037)
  C := 630126224742
  N := 80431703503528126878766499352301
  m0 := 5600000840000085
  m7 := 14362802042638067
  z0 := 0
  cov := ![(-56, 196), (-161, 98), (-56, 98), (-28, 98), (-17, 5), (0, 98), (-28, 226), (105, 98)]
  jb := 2
  px := ![3, 5, 0, 2, 0, 2, 3, 1]
  pn := ![2, 1, 1, 1, 3, 5, 7, 5]
  pd := ![1, 1, 1, 1, 2, 4, 3, 4]
  n0 := 3
  qx := ![5, 7, 5, 0, 6, 2, 4, 1]
  qn := ![2, 1, 1, 1, 1, 1, 1, 1]
  η := 2040000408

/-- The view of the robot `w` at the start. -/
def certW : Cert where
  i := 2
  ord := ![10, 8, 3, 7, 5, 0, 9, 6]
  ε := ![-1, 0, 0, -1, 0, -1, -1, -1, 1, -1, -1]
  sn := 36670485121506
  s1 := 36707155606627
  g := (-682318377376599, 1731055123027357)
  C := 630123739836
  N := 40215852635365945462092067879986
  m0 := 4103657201082954
  m7 := 9800002940000200
  z0 := 2
  cov := ![(28, -226), (-105, -98), (56, -196), (161, -98), (56, -98), (28, -98), (17, -5), (0, -98)]
  jb := 4
  px := ![5, 3, 5, 7, 0, 4, 2, 4]
  pn := ![7, 5, 2, 1, 1, 1, 3, 5]
  pd := ![3, 4, 1, 1, 1, 1, 2, 4]
  n0 := 5
  qx := ![6, 3, 7, 1, 7, 0, 0, 4]
  qn := ![1, 1, 2, 1, 1, 1, 1, 1]
  η := 2040000408

/-- The view of the robot `t` at the start. -/
def certT : Cert where
  i := 3
  ord := ![5, 9, 0, 6, 8, 2, 7, 10]
  ε := ![1, 0, 1, 0, 0, 1, 1, -1, 1, 1, 1]
  sn := 36670471495157
  s1 := 36707141966652
  g := (682318250360011, 1731055268242869)
  C := 630123505690
  N := 40215853762555733603667528647970
  m0 := 9800001960000000
  m7 := 4103657726468019
  z0 := 5
  cov := ![(0, -98), (-17, -5), (-28, -98), (-56, -98), (-161, -98), (-56, -196), (105, -98), (-28, -226)]
  jb := 3
  px := ![3, 5, 3, 0, 0, 2, 4, 2]
  pn := ![5, 3, 1, 1, 1, 2, 5, 7]
  pd := ![4, 2, 1, 1, 1, 1, 4, 3]
  n0 := 2
  qx := ![3, 7, 0, 0, 6, 0, 4, 1]
  qn := ![1, 1, 1, 1, 1, 2, 1, 1]
  η := 2040000408

/-- The view of the robot `s` at the start. -/
def certS : Cert where
  i := 4
  ord := ![8, 9, 6, 10, 0, 5, 7, 1]
  ε := ![1, 1, 0, 0, 0, 1, 1, 1, 1, -1, 1]
  sn := 36670462812904
  s1 := 36707133275716
  g := (-1731055311353689, -682318379169800)
  C := 630125935670
  N := 80431700905260000312401237147966
  m0 := 14362801578661686
  m7 := 5600000840000085
  z0 := 7
  cov := ![(-105, 98), (28, 226), (0, 98), (17, 5), (28, 98), (56, 98), (161, 98), (56, 196)]
  jb := 5
  px := ![6, 4, 5, 7, 5, 0, 2, 4]
  pn := ![5, 7, 5, 3, 1, 1, 1, 2]
  pd := ![4, 3, 4, 2, 1, 1, 1, 1]
  n0 := 4
  qx := ![6, 3, 5, 1, 0, 2, 0, 2]
  qn := ![1, 1, 1, 1, 1, 1, 1, 2]
  η := 2040000408

namespace Cert

variable (c : Cert)

/-- The vector from the robot to the `n`-th seen robot. -/
def a (n : Fin 8) : ℤ × ℤ := pos (c.ord n) - pos c.i

/-- The same, turned to the side of the hop. -/
def v (n : Fin 8) : ℤ × ℤ := (c.ε (c.ord n) * (c.a n).1, c.ε (c.ord n) * (c.a n).2)

/-- The robot itself and the seen robots. -/
def all (n : Fin 9) : Fin 11 := Fin.cons (α := fun _ => Fin 11) c.i c.ord n

/-- The sum of the vectors to the seen robots, turned by a right angle. -/
def G : ℤ × ℤ := (-∑ n, (c.a n).2, ∑ n, (c.a n).1)

/-- A lower bound for `x` times a number between `sn m` and `s1 (m + 1)`. -/
def low (x m : ℤ) : ℤ := if 0 ≤ x then x * c.sn * m else x * c.s1 * (m + 1)

/-- `ord` lists the seen robots. -/
def ViewOK : Prop :=
  (∀ n, c.ord n ≠ c.i ∧ Visz c.i (c.ord n)) ∧ (∀ j, j = c.i ∨ ¬ Visz c.i j ∨ ∃ n, c.ord n = j) ∧
    (∀ n m, c.ord n = c.ord m → n = m) ∧ ∀ n, c.ε (c.ord n) = 1 ∨ c.ε (c.ord n) = -1

/-- `g` has the clearance `sn`, and every gap but one is too narrow for it. -/
def ClearOK : Prop :=
  0 < c.sn ∧ c.sn < c.s1 ∧ 2 * c.sn ^ 2 < (10 ^ 14) ^ 2 ∧ 0 < dz c.g c.g ∧
    (∀ n, 0 < dz (c.v n) (c.v n) ∧
      c.sn ^ 2 * (dz c.g c.g * dz (c.v n) (c.v n)) ≤ (10 ^ 14 * wz c.g (c.v n)) ^ 2) ∧
    ∀ n : Fin 7, 0 < dz (c.v n.castSucc) (c.v n.succ) ∧
      ((10 ^ 14) ^ 2 - 2 * c.sn ^ 2) ^ 2 *
        (dz (c.v n.castSucc) (c.v n.castSucc) * dz (c.v n.succ) (c.v n.succ)) <
          ((10 ^ 14) ^ 2 * dz (c.v n.castSucc) (c.v n.succ)) ^ 2

/-- The average of the view lies on the side of the hop. -/
def OrientOK : Prop :=
  0 < wz (c.v 0) (c.v 7) ∧ dz (c.v 0) (c.v 7) < 0 ∧ 0 ≤ c.N ∧
    c.N ^ 2 ≤ dz (c.v 0) (c.v 0) * dz (c.v 7) (c.v 7) ∧
    (10 ^ 14) ^ 2 * wz (c.v 0) (c.v 7) ^ 2 <
      (c.s1 ^ 2 + c.sn ^ 2) * (dz (c.v 0) (c.v 0) * dz (c.v 7) (c.v 7)) +
        2 * c.s1 * c.sn * (-dz (c.v 0) (c.v 7)) * c.N ∧
    0 ≤ c.m0 ∧ c.m0 ^ 2 ≤ dz (c.v 0) (c.v 0) ∧ dz (c.v 0) (c.v 0) ≤ (c.m0 + 1) ^ 2 ∧
    0 ≤ c.m7 ∧ c.m7 ^ 2 ≤ dz (c.v 7) (c.v 7) ∧ dz (c.v 7) (c.v 7) ≤ (c.m7 + 1) ^ 2 ∧
    0 < c.low (wz c.G (c.v 7)) c.m0 + c.low (wz (c.v 0) c.G) c.m7

/-- `C` is a small step. -/
def StepOK : Prop :=
  0 < c.C ∧ (∀ n, (128 * c.C * 10 ^ 14) ^ 2 ≤ c.sn ^ 2 * dz (c.a n) (c.a n)) ∧
    ∀ j k l, crz (pos (c.all j)) (pos (c.all k)) (pos (c.all l)) = 0 ∨
      (128 * c.C * 10 ^ 14) ^ 2 * dz (pos (c.all k) - pos (c.all j)) (pos (c.all k) - pos (c.all j)) ≤
        (c.sn * crz (pos (c.all j)) (pos (c.all k)) (pos (c.all l))) ^ 2

/-- `d` times the vector from the point opposite to robot `n` about robot `b` to the point `r / d`
times as far as robot `x`. -/
def gap (b n x : Fin 8) (r d : ℤ) : ℤ × ℤ :=
  (d * ((pos c.i).1 - (2 * (pos (c.ord b)).1 - (pos (c.ord n)).1)) + r * (c.a x).1,
    d * ((pos c.i).2 - (2 * (pos (c.ord b)).2 - (pos (c.ord n)).2)) + r * (c.a x).2)

/-- The line through robot `b` has possible partners up to the error `F`. -/
def PossOK (b : Fin 8) (x : Fin 8 → Fin 8) (r d : Fin 8 → ℤ) (F : ℤ) : Prop :=
  0 ≤ F ∧ ∀ n, crz (pos c.i) (pos (c.ord b)) (pos (c.ord n)) = 0 ∨
    (0 < d n ∧ d n ≤ r n ∧ dz (c.gap b n (x n) (r n) (d n)) (c.gap b n (x n) (r n) (d n)) ≤
      (F * d n) ^ 2)

/-- `18` units, a lower bound for the error of the line through robot 0. -/
def E : ℤ := 18 * (10 ^ 7 * (10 ^ 7 + 2))

/-- No line is trusted. -/
def TrustOK : Prop :=
  c.ord c.n0 = 0 ∧ (∀ n, crz (pos c.i) (pos (c.ord n)) (pos 0) = 0 → n = c.n0) ∧
    c.PossOK c.n0 c.qx c.qn (fun _ => 1) c.η ∧ 5 * c.η < 256 * c.C ∧
    c.PossOK c.jb c.px c.pn c.pd (50 * (10 ^ 7 * (10 ^ 7 + 2))) ∧ c.jb ≠ c.n0 ∧
    crz (pos c.i) (pos 0) (pos (c.ord c.z0)) ≠ 0 ∧
    ∀ n, dz (c.cov n) (pos 0 - pos c.i) ≤ 0 ∧
      0 < dz (c.cov n) (pos (c.ord n) + pos (c.ord c.z0)) ∧
      E ^ 2 * dz (c.cov n) (c.cov n) ≤ dz (c.cov n) (pos (c.ord n) + pos (c.ord c.z0)) ^ 2

/-- All checks of one view. -/
structure OK : Prop where
  view : c.ViewOK
  clear : c.ClearOK
  orient : c.OrientOK
  step : c.StepOK
  trust : c.TrustOK

end Cert

theorem okZ : certZ.OK := by
  constructor <;> simp only [Cert.ViewOK, Cert.ClearOK, Cert.OrientOK, Cert.StepOK, Cert.TrustOK,
    Cert.PossOK] <;> decide +kernel

theorem okW : certW.OK := by
  constructor <;> simp only [Cert.ViewOK, Cert.ClearOK, Cert.OrientOK, Cert.StepOK, Cert.TrustOK,
    Cert.PossOK] <;> decide +kernel

theorem okT : certT.OK := by
  constructor <;> simp only [Cert.ViewOK, Cert.ClearOK, Cert.OrientOK, Cert.StepOK, Cert.TrustOK,
    Cert.PossOK] <;> decide +kernel

theorem okS : certS.OK := by
  constructor <;> simp only [Cert.ViewOK, Cert.ClearOK, Cert.OrientOK, Cert.StepOK, Cert.TrustOK,
    Cert.PossOK] <;> decide +kernel

/-- No mover stands between two robots. -/
theorem movers_free : ∀ i : Fin 11, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 → ∀ j k,
    ¬ (crz (pos i) (pos j) (pos k) = 0 ∧ dz (pos j - pos i) (pos k - pos i) < 0) := by
  decide +kernel

theorem pos_inj : ∀ i j, pos i = pos j → i = j := by decide +kernel

/-! ## What the certificates say about the rule -/

namespace Cert

variable {c : Cert}

/-- `s / 10^14`. -/
def sc (s : ℤ) : ℝ := (s : ℝ) / 10 ^ 14

/-- `O` shows the robot `c.i` and the robots of `c.ord`. -/
def IsView (c : Cert) (O : HView) : Prop :=
  ∀ z, z ∈ pts O ↔ z = toP (pos c.i) ∨ ∃ n, z = toP (pos (c.ord n))

theorem toP_a (n : Fin 8) : toP (c.a n) = toP (pos (c.ord n)) - toP (pos c.i) := toP_sub _ _

theorem toP_v (n : Fin 8) : toP (c.v n) = (c.ε (c.ord n) : ℝ) • toP (c.a n) :=
  pt_ext (by simp [toP, v]) (by simp [toP, v])

theorem wedge_v (u : P) (n : Fin 8) :
    wedge u (toP (c.v n)) = (c.ε (c.ord n) : ℝ) * wedge u (toP (c.a n)) := by
  rw [toP_v, wedge_smul_right]

theorem abs_eps (h : c.OK) (n : Fin 8) : |(c.ε (c.ord n) : ℝ)| = 1 := by
  rcases h.view.2.2.2 n with h | h <;> rw [h] <;> norm_num

theorem norm_v (h : c.OK) (n : Fin 8) : ‖toP (c.v n)‖ = ‖toP (c.a n)‖ := by
  rw [toP_v, norm_smul, Real.norm_eq_abs, abs_eps h, one_mul]

theorem norm_v_pos (h : c.OK) (n : Fin 8) : 0 < ‖toP (c.v n)‖ := by
  have h1 : (0 : ℝ) < dz (c.v n) (c.v n) := by exact_mod_cast (h.clear.2.2.2.2.1 n).1
  rw [← norm_toP] at h1
  exact pos_of_sq (norm_nonneg _) h1

theorem sc_pos (h : c.OK) : 0 < sc c.sn := by
  have : (0 : ℝ) < c.sn := by exact_mod_cast h.clear.1
  unfold sc; positivity

theorem sc_lt (h : c.OK) : 0 < 1 - 2 * sc c.sn ^ 2 := by
  have : (2 * (c.sn : ℝ) ^ 2) < (10 ^ 14) ^ 2 := by exact_mod_cast h.clear.2.2.1
  unfold sc
  rw [div_pow, ← mul_div_assoc, sub_pos, div_lt_one (by positivity)]
  exact this

/-- A seen point other than the own one. -/
theorem other {O : HView} (hO : c.IsView O) {z : P} (hz : z ∈ pts O) (hzp : z ≠ toP (pos c.i)) :
    ∃ n, z = toP (pos (c.ord n)) := ((hO z).1 hz).resolve_left hzp

theorem ord_ne (h : c.OK) (n : Fin 8) : toP (pos (c.ord n)) ≠ toP (pos c.i) := fun e =>
  (h.view.1 n).1 (pos_inj _ _ (toP_inj e))

/-- The certified direction. -/
def dir (c : Cert) : P := ‖toP c.g‖⁻¹ • toP c.g

theorem dir_clear (h : c.OK) {O : HView} (hO : c.IsView O) :
    ClearBy (toP (pos c.i)) O c.dir (sc c.sn) := by
  have hg : 0 < ‖toP c.g‖ := by
    have h1 : (0 : ℝ) < dz c.g c.g := by exact_mod_cast h.clear.2.2.2.1
    rw [← norm_toP] at h1
    exact pos_of_sq (norm_nonneg _) h1
  refine ⟨by rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg.ne'], fun z hz hzp => ?_⟩
  obtain ⟨n, rfl⟩ := other hO hz hzp
  have h1 := (h.clear.2.2.2.2.1 n).2
  have h2 : (c.sn : ℝ) ^ 2 * (‖toP c.g‖ ^ 2 * ‖toP (c.v n)‖ ^ 2) ≤
      (10 ^ 14 * wedge (toP c.g) (toP (c.v n))) ^ 2 := by
    rw [norm_toP, norm_toP, wedge_toP]; exact_mod_cast h1
  have h3 : sc c.sn * ‖toP (c.v n)‖ * ‖toP c.g‖ ≤ |wedge (toP c.g) (toP (c.v n))| := by
    refine le_of_sq (abs_nonneg _) ?_
    rw [sq_abs]
    have e : (sc c.sn * ‖toP (c.v n)‖ * ‖toP c.g‖) ^ 2 =
        (c.sn : ℝ) ^ 2 * (‖toP c.g‖ ^ 2 * ‖toP (c.v n)‖ ^ 2) / (10 ^ 14) ^ 2 := by
      unfold sc; ring
    rw [e, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h2
      _ = _ := by ring
  have e1 : wedge c.dir (toP (c.a n)) = ‖toP c.g‖⁻¹ * wedge (toP c.g) (toP (c.a n)) := by
    simp only [dir, wedge, PiLp.smul_apply, smul_eq_mul]; ring
  rw [dist_comm, dist_eq_norm, ← toP_a, e1, abs_mul, abs_of_pos (inv_pos.2 hg)]
  rw [norm_v h, wedge_v, abs_mul, abs_eps h, one_mul] at h3
  rw [inv_mul_eq_div, le_div_iff₀ hg]
  exact h3

/-- All seen robots are on one side of a unit vector with the clearance `sn`. -/
theorem one_side (h : c.OK) {u : P} (hu : ‖u‖ = 1)
    (hc : ∀ n, sc c.sn * ‖toP (c.v n)‖ ≤ |wedge u (toP (c.v n))|) (h0 : 0 < wedge u (toP (c.v 0))) :
    ∀ n, 0 < wedge u (toP (c.v n)) := by
  intro n
  induction n using Fin.induction with
  | zero => exact h0
  | succ n ih =>
    refine same_side hu (sc_pos h) (sc_lt h) (norm_v_pos h _) (hc _) (hc _) ?_ ih
    obtain ⟨h1, h2⟩ := h.clear.2.2.2.2.2 n
    have h1' : (0 : ℝ) < dz (c.v n.castSucc) (c.v n.succ) := by exact_mod_cast h1
    have h2' : ((10 ^ 14 : ℝ) ^ 2 - 2 * (c.sn : ℝ) ^ 2) ^ 2 *
        (‖toP (c.v n.castSucc)‖ ^ 2 * ‖toP (c.v n.succ)‖ ^ 2) <
          ((10 ^ 14) ^ 2 * (dz (c.v n.castSucc) (c.v n.succ) : ℝ)) ^ 2 := by
      rw [norm_toP, norm_toP]; exact_mod_cast h2
    rw [dotc_toP]
    refine lt_of_pow_lt_pow_left₀ 2 h1'.le ?_
    have e : ((1 - 2 * sc c.sn ^ 2) * (‖toP (c.v n.castSucc)‖ * ‖toP (c.v n.succ)‖)) ^ 2 =
        ((10 ^ 14 : ℝ) ^ 2 - 2 * (c.sn : ℝ) ^ 2) ^ 2 *
          (‖toP (c.v n.castSucc)‖ ^ 2 * ‖toP (c.v n.succ)‖ ^ 2) / ((10 ^ 14) ^ 2) ^ 2 := by
      unfold sc; field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    calc _ < _ := h2'
      _ = _ := by ring

theorem low_le (h : c.OK) {x m : ℤ} {A y : ℝ} (hm : 0 ≤ m) (h1 : (m : ℝ) ≤ A) (h2 : A ≤ m + 1)
    (h3 : sc c.sn * A ≤ y) (h4 : y ≤ sc c.s1 * A) : (c.low x m : ℝ) ≤ 10 ^ 14 * (x * y) := by
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (0 : ℝ) < c.sn := by exact_mod_cast h.clear.1
  have hs1 : (0 : ℝ) < c.s1 := by exact_mod_cast h.clear.1.trans h.clear.2.1
  have e3 : c.sn * A ≤ 10 ^ 14 * y := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 10 ^ 14)
    calc _ = 10 ^ 14 * (sc c.sn * A) := by unfold sc; field_simp
      _ ≤ _ := this
  have e4 : 10 ^ 14 * y ≤ c.s1 * A := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 10 ^ 14)
    calc _ ≤ _ := this
      _ = _ := by unfold sc; field_simp
  unfold low
  split_ifs with hx
  · have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
    push_cast
    have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 hs.le).trans e3) hx'
    nlinarith
  · have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hx).le
    push_cast
    have := mul_le_mul_of_nonpos_left (e4.trans (mul_le_mul_of_nonneg_left h2 hs1.le)) hx'
    nlinarith

/-- The hop goes to the side of the average. -/
theorem mean_side (h : c.OK) {u : P} (hu : ‖u‖ = 1)
    (hc : ∀ n, sc c.sn * ‖toP (c.v n)‖ ≤ wedge u (toP (c.v n))) :
    0 < ∑ n, inner ℝ u (toP (c.a n)) := by
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := h.orient
  have hs1 : 0 < sc c.s1 := by
    have : (0 : ℝ) < c.s1 := by exact_mod_cast h.clear.1.trans h.clear.2.1
    unfold sc; positivity
  have k1' : dotc (toP (c.v 0)) (toP (c.v 7)) < 0 := by rw [dotc_toP]; exact_mod_cast k1
  have hN : (c.N : ℝ) ≤ ‖toP (c.v 0)‖ * ‖toP (c.v 7)‖ := by
    refine le_of_sq (by positivity) ?_
    rw [mul_pow, norm_toP, norm_toP]; exact_mod_cast k3
  have hK : wedge (toP (c.v 0)) (toP (c.v 7)) ^ 2 <
      (sc c.s1 ^ 2 + sc c.sn ^ 2) * (‖toP (c.v 0)‖ * ‖toP (c.v 7)‖) ^ 2 +
        2 * sc c.s1 * sc c.sn * (-dotc (toP (c.v 0)) (toP (c.v 7))) * c.N := by
    rw [mul_pow, norm_toP, norm_toP, dotc_toP, wedge_toP]
    have k4' : ((10 : ℝ) ^ 14) ^ 2 * (wz (c.v 0) (c.v 7) : ℝ) ^ 2 <
      ((c.s1 : ℝ) ^ 2 + (c.sn : ℝ) ^ 2) * (dz (c.v 0) (c.v 0) * dz (c.v 7) (c.v 7)) +
        2 * c.s1 * c.sn * (-dz (c.v 0) (c.v 7)) * c.N := by exact_mod_cast k4
    refine lt_of_mul_lt_mul_left (a := ((10 : ℝ) ^ 14) ^ 2) ?_ (by positivity)
    calc _ < _ := k4'
      _ = _ := by unfold sc; field_simp
  have n1 := not_far hu (sc_pos h) hs1 (hc 7) k1' hN hK
  have n2 := not_far (a := toP (c.v 7)) (b := toP (c.v 0)) (N := c.N) (τ := sc c.s1) hu (sc_pos h) hs1
    (hc 0) (by unfold dotc at k1' ⊢; linarith) (by linarith) (by
      have e1 : wedge (toP (c.v 7)) (toP (c.v 0)) = -wedge (toP (c.v 0)) (toP (c.v 7)) := by
        simp only [wedge]; ring
      have e2 : dotc (toP (c.v 7)) (toP (c.v 0)) = dotc (toP (c.v 0)) (toP (c.v 7)) := by
        simp only [dotc]; ring
      rw [e1, e2, neg_sq, mul_comm ‖toP (c.v 7)‖]; exact hK)
  have bd : ∀ (m : ℤ) (n : Fin 8), 0 ≤ m → m ^ 2 ≤ dz (c.v n) (c.v n) →
      dz (c.v n) (c.v n) ≤ (m + 1) ^ 2 → (m : ℝ) ≤ ‖toP (c.v n)‖ ∧ ‖toP (c.v n)‖ ≤ m + 1 := by
    intro m n h0 h1 h2
    have h0' : (0 : ℝ) ≤ m := by exact_mod_cast h0
    constructor
    · refine le_of_sq (norm_nonneg _) ?_
      rw [norm_toP]; exact_mod_cast h1
    · refine le_of_sq (by linarith) ?_
      rw [norm_toP]; exact_mod_cast h2
  obtain ⟨b1, b2⟩ := bd _ _ k5 k6 k7
  obtain ⟨b3, b4⟩ := bd _ _ k8 k9 k10
  have l1 := low_le h (x := wz c.G (c.v 7)) k5 b1 b2 (hc 0) n1.le
  have l2 := low_le h (x := wz (c.v 0) c.G) k8 b3 b4 (hc 7) n2.le
  have k11' : (0 : ℝ) < c.low (wz c.G (c.v 7)) c.m0 + c.low (wz (c.v 0) c.G) c.m7 := by
    exact_mod_cast k11
  have e : ∑ n, inner ℝ u (toP (c.a n)) = wedge u (toP c.G) := by
    have : ∀ n, inner ℝ u (toP (c.a n)) = u 0 * (c.a n).1 + u 1 * (c.a n).2 := by
      intro n; simp [PiLp.inner_apply, Fin.sum_univ_two, toP]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [wedge, toP, G]
  have id : wedge (toP (c.v 0)) (toP (c.v 7)) * wedge u (toP c.G) =
      wedge (toP c.G) (toP (c.v 7)) * wedge u (toP (c.v 0)) +
        wedge (toP (c.v 0)) (toP c.G) * wedge u (toP (c.v 7)) := by
    simp only [wedge]; ring
  rw [wedge_toP, wedge_toP, wedge_toP] at id
  rw [e]
  have k0' : (0 : ℝ) < wz (c.v 0) (c.v 7) := by exact_mod_cast k0
  have : 0 < (wz (c.v 0) (c.v 7) : ℝ) * wedge u (toP c.G) := by rw [id]; linarith
  exact (mul_pos_iff_of_pos_left k0').1 this

/-- The average of the view, seen from the robot. -/
theorem mean_view (h : c.OK) {O : HView} (hO : c.IsView O) (u : P) :
    ∃ r : ℝ, 0 < r ∧
      inner ℝ u (mean (pts O) - toP (pos c.i)) = r * ∑ n, inner ℝ u (toP (c.a n)) := by
  classical
  have e : pts O = insert (toP (pos c.i)) (Finset.univ.image fun n => toP (pos (c.ord n))) := by
    ext z
    rw [hO z, Finset.mem_insert, Finset.mem_image]
    simp [eq_comm]
  have hn : toP (pos c.i) ∉ Finset.univ.image fun n => toP (pos (c.ord n)) := by
    simpa using fun n => ord_ne h n
  have hinj : Function.Injective fun n => toP (pos (c.ord n)) := fun a b hab =>
    h.view.2.2.1 _ _ (pos_inj _ _ (toP_inj hab))
  have hcard : (pts O).card = 9 := by
    rw [e, Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hinj]; simp
  refine ⟨(9 : ℝ)⁻¹, by norm_num, ?_⟩
  have e2 : mean (pts O) - toP (pos c.i) = (9 : ℝ)⁻¹ • ∑ n, toP (c.a n) := by
    rw [mean, hcard, e, Finset.sum_insert hn, Finset.sum_image fun a _ b _ hab => hinj hab]
    simp only [toP_a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  rw [e2, inner_smul_right, inner_sum]

/-- **The clearest direction**: all seen robots lie on the certified side of it. -/
theorem clearest_side (h : c.OK) {O : HView} (hO : c.IsView O) {u : P}
    (hu : Clearest (toP (pos c.i)) O u) :
    ‖u‖ = 1 ∧ ∀ n, sc c.sn * ‖toP (c.v n)‖ ≤ wedge u (toP (c.v n)) := by
  obtain ⟨σ, h1, h2, h3⟩ := hu
  have hσ := h2 _ _ (dir_clear h hO)
  have hc : ∀ n, sc c.sn * ‖toP (c.v n)‖ ≤ |wedge u (toP (c.v n))| := by
    intro n
    have := h1.2 _ ((hO _).2 (.inr ⟨n, rfl⟩)) (ord_ne h n)
    rw [dist_comm, dist_eq_norm, ← toP_a] at this
    rw [norm_v h, wedge_v, abs_mul, abs_eps h, one_mul]
    exact (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans this
  refine ⟨h1.1, ?_⟩
  have wn : ∀ x : P, wedge (-u) x = -wedge u x := fun x => by simp [wedge]; ring
  have h0 : wedge u (toP (c.v 0)) ≠ 0 := fun h0 => by
    have := hc 0
    rw [h0, abs_zero] at this
    exact absurd (mul_pos (sc_pos h) (norm_v_pos h 0)) (not_lt.2 this)
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exfalso
    have hu' : ‖-u‖ = 1 := by rw [norm_neg]; exact h1.1
    have hc' : ∀ n, sc c.sn * ‖toP (c.v n)‖ ≤ |wedge (-u) (toP (c.v n))| := fun n => by
      rw [wn, abs_neg]; exact hc n
    have hs := one_side h hu' hc' (by rw [wn]; linarith)
    have hm := mean_side h hu' fun n => (hc' n).trans (abs_of_pos (hs n)).le
    have hcl : ClearBy (toP (pos c.i)) O (-u) σ := ⟨hu', fun z hz hzp => by
      rw [wn, abs_neg]; exact h1.2 z hz hzp⟩
    have h4 := h3 _ hcl
    obtain ⟨r, hr, er⟩ := mean_view h hO u
    rw [inner_neg_left, er] at h4
    simp only [inner_neg_left, Finset.sum_neg_distrib] at hm
    nlinarith [mul_pos hr hm]
  · exact fun n => (hc n).trans (abs_of_pos (one_side h h1.1 hc hpos n)).le

/-- `C` is a small step in the sense of the rule. -/
theorem step_small (h : c.OK) {O : HView} (hO : c.IsView O) :
    SmallStepT (toP (pos c.i)) O c.C := by
  obtain ⟨h0, h1, h2⟩ := h.step
  have hs : (0 : ℝ) < c.sn := by exact_mod_cast h.clear.1
  have mem : ∀ z ∈ pts O, ∃ j, z = toP (pos (c.all j)) := by
    intro z hz
    rcases (hO z).1 hz with rfl | ⟨n, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨n.succ, rfl⟩
  refine ⟨c.dir, sc c.sn, dir_clear h hO, fun z hz hzp => ?_, fun x hx y hy z hz hne => ?_⟩
  · obtain ⟨n, rfl⟩ := other hO hz hzp
    rw [dist_comm, dist_eq_norm, ← toP_a]
    have : ((128 * c.C * 10 ^ 14 : ℝ)) ^ 2 ≤ (c.sn : ℝ) ^ 2 * ‖toP (c.a n)‖ ^ 2 := by
      rw [norm_toP]; exact_mod_cast h1 n
    have := le_of_sq (by positivity) (this.trans (mul_pow _ _ 2).ge)
    unfold sc
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact this
  · obtain ⟨j, rfl⟩ := mem x hx
    obtain ⟨k, rfl⟩ := mem y hy
    obtain ⟨l, rfl⟩ := mem z hz
    rw [cr_toP] at hne ⊢
    have h3 := (h2 j k l).resolve_left (by exact_mod_cast hne)
    rw [dist_toP]
    have h4 : ((128 * c.C * 10 ^ 14 : ℝ) * ‖toP (pos (c.all k) - pos (c.all j))‖) ^ 2 ≤
        ((c.sn : ℝ) * |(crz (pos (c.all j)) (pos (c.all k)) (pos (c.all l)) : ℝ)|) ^ 2 := by
      rw [mul_pow, norm_toP, mul_pow _ |_|, sq_abs, ← mul_pow]; exact_mod_cast h3
    have := le_of_sq (by positivity) h4
    unfold sc
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

theorem poss_of (h : c.OK) {O : HView} (hO : c.IsView O) {b : Fin 8} {x : Fin 8 → Fin 8}
    {r d : Fin 8 → ℤ} {F : ℤ} (hp : c.PossOK b x r d F) :
    PossCentre (toP (pos c.i)) O (toP (pos (c.ord b))) F := by
  refine ⟨by exact_mod_cast hp.1, 1, le_rfl, fun z hz hne => ?_⟩
  have hzp : z ≠ toP (pos c.i) := by
    rintro rfl; exact hne (by simp [cr, wedge])
  obtain ⟨n, rfl⟩ := other hO hz hzp
  rw [cr_toP] at hne
  obtain ⟨h1, h2, h3⟩ := (hp.2 n).resolve_left (by exact_mod_cast hne)
  have h1' : (0 : ℝ) < d n := by exact_mod_cast h1
  have h2' : (d n : ℝ) ≤ r n := by exact_mod_cast h2
  have hF : (0 : ℝ) ≤ F := by exact_mod_cast hp.1
  set l : ℝ := r n / d n with hl
  have hl1 : 1 ≤ l := by rw [hl, le_div_iff₀ h1']; linarith
  have hxp := ord_ne h (x n)
  have hx : toP (pos (c.ord (x n))) ∈ pts O := (hO _).2 (.inr ⟨_, rfl⟩)
  refine ⟨toP (pos c.i) + l • toP (c.a (x n)), ?_, ?_, ?_⟩
  · rcases hl1.eq_or_lt with e | e
    · left; rw [← e, one_smul, toP_a, add_sub_cancel]; exact hx
    · right
      refine ⟨_, hx, hxp, ?_⟩
      rw [openSegment_eq_image']
      refine ⟨l⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ e⟩, ?_⟩
      show toP (pos c.i) + l⁻¹ • (toP (pos c.i) + l • toP (c.a (x n)) - toP (pos c.i)) = _
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, toP_a,
        add_sub_cancel]
  · intro e
    have h0 : l • toP (c.a (x n)) = 0 := by simpa using e
    rcases smul_eq_zero.1 h0 with h0 | h0
    · linarith
    · exact hxp (sub_eq_zero.1 (by rw [← toP_a]; exact h0))
  · have e : (d n : ℝ) • (toP (pos c.i) + l • toP (c.a (x n)) -
        oppAt (toP (pos c.i)) (toP (pos (c.ord b))) 1 (toP (pos (c.ord n)))) =
        toP (c.gap b n (x n) (r n) (d n)) := by
      have hd : (d n : ℝ) * l = r n := by rw [hl]; field_simp
      refine pt_ext ?_ ?_
      · simp only [oppAt, toP, gap, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          pt_zero]
        push_cast; linear_combination ((c.a (x n)).1 : ℝ) * hd
      · simp only [oppAt, toP, gap, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          pt_one]
        push_cast; linear_combination ((c.a (x n)).2 : ℝ) * hd
    have h4 : ‖toP (c.gap b n (x n) (r n) (d n))‖ ≤ F * d n := by
      refine le_of_sq (by positivity) ?_
      rw [norm_toP]; exact_mod_cast h3
    rw [← e, norm_smul, Real.norm_of_nonneg h1'.le, ← dist_eq_norm] at h4
    exact le_of_mul_le_mul_left (by linarith) h1'

/-- The error with seen partners of the line through robot 0. -/
theorem seen_low (h : c.OK) {O : HView} (hO : c.IsView O) {ε : ℝ}
    (hS : SeenCentre (toP (pos c.i)) O (toP (pos 0)) ε) : (E : ℝ) ≤ ε := by
  obtain ⟨-, -, -, -, -, -, hz, hcov⟩ := h.trust
  obtain ⟨hε, t, ht, hS⟩ := hS
  obtain ⟨w, hw, hwp, hd⟩ := hS (toP (pos (c.ord c.z0))) ((hO _).2 (.inr ⟨_, rfl⟩))
    (by rw [cr_toP]; exact_mod_cast hz)
  obtain ⟨n, rfl⟩ := other hO hw hwp
  obtain ⟨k1, k2, k3⟩ := hcov n
  set x := toP (pos (c.ord n)) - oppAt (toP (pos c.i)) (toP (pos 0)) t (toP (pos (c.ord c.z0)))
    with hx
  rw [dist_eq_norm] at hd
  have k1' : (dz (c.cov n) (pos 0 - pos c.i) : ℝ) ≤ 0 := by exact_mod_cast k1
  have k2' : (0 : ℝ) < dz (c.cov n) (pos (c.ord n) + pos (c.ord c.z0)) := by exact_mod_cast k2
  have hE : (0 : ℝ) ≤ E := by norm_num [E]
  have k3' : (E : ℝ) * ‖toP (c.cov n)‖ ≤ dz (c.cov n) (pos (c.ord n) + pos (c.ord c.z0)) := by
    refine le_of_sq k2'.le ?_
    rw [mul_pow, norm_toP]; exact_mod_cast k3
  have e : dotc (toP (c.cov n)) x = dz (c.cov n) (pos (c.ord n) + pos (c.ord c.z0)) -
      2 * (t - 1) * dz (c.cov n) (pos 0 - pos c.i) := by
    have p0 : pos 0 = 0 := rfl
    rw [hx, p0]
    simp only [dotc, oppAt, toP, dz, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      pt_zero, pt_one, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero]
    push_cast; ring
  have h1 : (E : ℝ) * ‖toP (c.cov n)‖ ≤ dotc (toP (c.cov n)) x := by
    rw [e]; nlinarith [mul_nonneg (by linarith : 0 ≤ t - 1) (neg_nonneg.2 k1')]
  have h2 : dotc (toP (c.cov n)) x ≤ ‖toP (c.cov n)‖ * ‖x‖ :=
    le_of_sq (by positivity) (by nlinarith [wedge_dot_sq (toP (c.cov n)) x, sq_nonneg (wedge (toP (c.cov n)) x)])
  have h3 : 0 < ‖toP (c.cov n)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    have : dotc (toP (c.cov n)) x ≤ 0 := by rw [← h0, zero_mul] at h2; exact h2
    have : 0 < dotc (toP (c.cov n)) x := by
      rw [e]; nlinarith [mul_nonneg (by linarith : 0 ≤ t - 1) (neg_nonneg.2 k1')]
    linarith
  have h4 : ‖toP (c.cov n)‖ * E ≤ ‖toP (c.cov n)‖ * ‖x‖ := by linarith
  exact (le_of_mul_le_mul_left h4 h3).trans hd

/-- **No line of the view is trusted.** -/
theorem not_trusted (h : c.OK) {O : HView} (hO : c.IsView O) :
    ¬ ∃ b, TrustedLine (toP (pos c.i)) O b := by
  rintro ⟨b, hb, hbp, ε, hS, hT⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, -⟩ := h.trust
  obtain ⟨n, rfl⟩ := other hO hb hbp
  have hp : toP (pos c.i) ∈ pts O := (hO _).2 (.inl rfl)
  have mem : ∀ n, toP (pos (c.ord n)) ∈ pts O := fun n => (hO _).2 (.inr ⟨n, rfl⟩)
  by_cases hz : crz (pos c.i) (pos (c.ord n)) (pos 0) = 0
  · obtain rfl := t1 n hz
    have hne : cr (toP (pos c.i)) (toP (pos (c.ord c.n0))) (toP (pos (c.ord c.jb))) ≠ 0 := by
      rw [cr_swap, cr_toP, t0]
      have : crz (pos c.i) (pos (c.ord c.jb)) (pos 0) ≠ 0 := fun h0 => t5 (t1 _ h0)
      exact neg_ne_zero.2 (by exact_mod_cast this)
    have h1 := hT _ (mem c.jb) (ord_ne h _) hne _ (poss_of h hO t4)
    rw [t0] at hS
    have h2 := seen_low h hO hS
    norm_num [E] at h1 h2
    linarith
  · have hne : cr (toP (pos c.i)) (toP (pos (c.ord n))) (toP (pos (c.ord c.n0))) ≠ 0 := by
      rw [cr_toP, t0]; exact_mod_cast hz
    have hP := poss_of h hO t2
    have h1 := hT _ (mem c.n0) (ord_ne h _) hne _ hP
    have h2 := margin_double hp hb hbp (mem c.n0) hne (step_small h hO) hS hP
    have h3 : (5 * c.η : ℝ) < 256 * c.C := by exact_mod_cast t3
    linarith

/-- **The hop from a certified view**: at least `C / 2` long, and all seen robots lie on the
certified side of its direction. -/
theorem hop (h : c.OK) {O : HView} (hO : c.IsView O) {μ : Mantissa} {col : HopColour} {y : P}
    (hy : IsHopT μ (toP (pos c.i)) col O y) :
    ∃ (δ : ℝ) (u : P), (c.C : ℝ) / 2 ≤ δ ∧ y = toP (pos c.i) + δ • u ∧ ‖u‖ = 1 ∧
      ∀ n, sc c.sn * ‖toP (c.a n)‖ ≤ c.ε (c.ord n) * wedge u (toP (c.a n)) := by
  obtain ⟨δ, u, h1, ⟨-, h2⟩, rfl⟩ := hy
  have h3 := (h2.resolve_left fun ⟨b, hb, _⟩ => not_trusted h hO ⟨b, hb⟩).2
  obtain ⟨h4, h5⟩ := clearest_side h hO h3
  refine ⟨δ, u, hop_long h1 ?_, rfl, h4, fun n => ?_⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]; exact step_small h hO
  · rw [← wedge_v, ← norm_v h]; exact h5 n

end Cert

/-! ## The views at the start -/

/-- The start in the plane. -/
def start (j : Fin 11) : P := toP (pos j)

theorem start_injective : Function.Injective start := fun i j h => pos_inj i j (toP_inj h)

theorem sees_iff {i j : Fin 11} (hij : i ≠ j) : SeesOpaque start i j ↔ Visz i j := by
  unfold SeesOpaque Visz start
  refine forall_congr' fun l => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [toP_mem_openSegment fun h => hij (pos_inj _ _ h)]

theorem isView_start {L : Type} {c : Cert} (h : c.OK) (ι : HopColour ≃ L) {cf : Fin 11 → P × L}
    (hcf : ∀ j, (cf j).1 = start j) : c.IsView (recol ι (viewOf cf c.i)) := by
  have e : (fun j => (cf j).1) = start := funext hcf
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := LayerRun.mem_view_iff hy
    show (cf j).1 = _ ∨ ∃ n, (cf j).1 = _
    rw [hcf]
    rw [e] at hj
    by_cases hji : j = c.i
    · left; rw [hji]; rfl
    · right
      have hv := (sees_iff (Ne.symm hji)).1 (hj.resolve_left hji)
      rcases h.view.2.1 j with h1 | h1 | ⟨n, h1⟩
      · exact absurd h1 hji
      · exact absurd hv h1
      · exact ⟨n, by rw [h1]; rfl⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · have := mem_pts_recol (ι := ι) (LayerRun.mem_view (cf := cf) (i := c.i) (j := c.i) (.inl rfl))
      rw [hcf] at this; exact this
    · have hs := (sees_iff (Ne.symm (h.view.1 n).1)).2 (h.view.1 n).2
      have := mem_pts_recol (ι := ι) (LayerRun.mem_view (cf := cf) (i := c.i) (j := c.ord n)
        (.inr (by rw [e]; exact hs)))
      rw [hcf] at this; exact this

theorem not_blocked {c : Cert} (hi : c.i = 1 ∨ c.i = 2 ∨ c.i = 3 ∨ c.i = 4) {O : HView}
    (hO : c.IsView O) : ¬ HopBlocked (toP (pos c.i)) O := by
  rintro ⟨a, ha, b, hb, hab, -, -, hs⟩
  have mem : ∀ x ∈ O, ∃ j, x.1 = toP (pos j) := by
    intro x hx
    rcases (hO x.1).1 (LayerRun.mem_pts hx) with e | ⟨n, e⟩
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  obtain ⟨j, hj⟩ := mem a ha
  obtain ⟨k, hk⟩ := mem b hb
  rw [hj, hk] at hs hab
  exact movers_free _ hi j k ((toP_mem_openSegment fun e => hab (by rw [e])).1 hs)

/-- **What a mover computes from the start**, for every program that agrees with the rule. -/
theorem target {μ : Mantissa} {alg : PlaneAlgo axes_mobility_async 11} {ι : HopColour ≃ Fin alg.c}
    (hA : AgreesT μ alg ι) (a : PlaneAdv 11) {cf : Fin 11 → P × Fin alg.c}
    (hcf : ∀ j, (cf j).1 = start j) (hcol : ∀ j, (cf j).2 = ι .off) {c : Cert} (h : c.OK)
    (hi : c.i = 1 ∨ c.i = 2 ∨ c.i = 3 ∨ c.i = 4) :
    ∃ (δ : ℝ) (u : P), (c.C : ℝ) / 2 ≤ δ ∧
      (a.frames c.i).toGlobal (outOf alg (engineView alg a cf c.i)).2 = start c.i + δ • u ∧
      ‖u‖ = 1 ∧ ∀ n, Cert.sc c.sn * ‖toP (c.a n)‖ ≤ c.ε (c.ord n) * wedge u (toP (c.a n)) := by
  have hne : ∃ j, (cf c.i).1 ≠ (cf j).1 := ⟨0, by
    rw [hcf, hcf]
    intro e
    have := start_injective e
    rcases hi with h | h | h | h <;> rw [h] at this <;> exact absurd this (by decide)⟩
  have T := agreesT_global hA a cf c.i hne
  have hO := isView_start h ι hcf
  rw [hcf, hcol, ι.symm_apply_apply] at T
  exact Cert.hop h hO (T.2 (not_blocked hi hO)).2

/-! ## The two pairs -/

/-- `11` millionths of a unit: more than any pair is out of place. -/
def Rz : ℤ := 1100000220

/-- `30` units. -/
def Mz : ℤ := 3000000600000000

/-- `10290` square units. -/
def Kz : ℤ := 102900041160004116000000000000000

/-- How far the pair is out of place. -/
def offz (x y : Fin 11) : ℤ × ℤ := -(pos x + pos y)

/-- The integer facts about a pair: the robots 5, 7 seen by the first and 6, 8 seen by the second
separate the two directions. -/
def PairOK (c c' : Cert) (a5 a7 a0 b6 b8 b0 : Fin 8) (k k' s s' : ℤ) : Prop :=
  (c.ord a5 = 5 ∧ c.ord a7 = 7 ∧ c.ord a0 = 0 ∧ c'.ord b6 = 6 ∧ c'.ord b8 = 8 ∧ c'.ord b0 = 0) ∧
    c.ε 5 = c'.ε 6 ∧ c.ε 7 = -c'.ε 8 ∧ (0 < k ∧ 0 < k' ∧ s * s = 1 ∧ s' * s' = 1) ∧
    (k * (offz c.i c'.i).1 = s * (pos 0 - pos c.i).1 ∧ k * (offz c.i c'.i).2 = s * (pos 0 - pos c.i).2) ∧
    (k' * (offz c.i c'.i).1 = s' * (pos 0 - pos c'.i).1 ∧
      k' * (offz c.i c'.i).2 = s' * (pos 0 - pos c'.i).2) ∧
    s = c.ε 0 ∧ s' = -c'.ε 0 ∧ dz (offz c.i c'.i) (offz c.i c'.i) ≤ Rz ^ 2 ∧
    (0 < c.ε 5 * c.ε 7 * crz (pos c.i) (pos 5) (pos 7) ∧
      c.ε 5 * c.ε 7 * crz (pos c.i) (pos 5) (pos 7) ≤ Kz) ∧
    ((Mz * 10 ^ 14) ^ 2 ≤ c.sn ^ 2 * dz (c.a a5) (c.a a5) ∧
      (Mz * 10 ^ 14) ^ 2 ≤ c.sn ^ 2 * dz (c.a a7) (c.a a7) ∧
      (Mz * 10 ^ 14) ^ 2 ≤ c'.sn ^ 2 * dz (c'.a b6) (c'.a b6) ∧
      (Mz * 10 ^ 14) ^ 2 ≤ c'.sn ^ 2 * dz (c'.a b8) (c'.a b8)) ∧
    (Rz * Kz ≤ Mz * (Mz - Rz) * c.C ∧ Rz * Kz ≤ Mz * (Mz - Rz) * c'.C) ∧
    (c.ε 5 = 1 ∨ c.ε 5 = -1) ∧ (c.ε 7 = 1 ∨ c.ε 7 = -1)

theorem pairZW : PairOK certZ certW 5 7 3 7 1 5 10000000 10000001 (-1) 1 := by
  simp only [PairOK]; decide +kernel

theorem pairTS : PairOK certT certS 0 6 2 2 0 4 10000002 10000001 1 (-1) := by
  simp only [PairOK]; decide +kernel

theorem opp56 : pos 6 = -pos 5 ∧ pos 8 = -pos 7 := by decide +kernel

/-- **The two hops of a pair reach opposite points.** -/
theorem pair_meet {c c' : Cert} (hc : c.OK) (hc' : c'.OK) {a5 a7 a0 b6 b8 b0 : Fin 8}
    {k k' s s' : ℤ} (H : PairOK c c' a5 a7 a0 b6 b8 b0 k k' s s') {u u' : P} (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1)
    (su : ∀ n, Cert.sc c.sn * ‖toP (c.a n)‖ ≤ c.ε (c.ord n) * wedge u (toP (c.a n)))
    (su' : ∀ n, Cert.sc c'.sn * ‖toP (c'.a n)‖ ≤ c'.ε (c'.ord n) * wedge u' (toP (c'.a n))) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ (c.C : ℝ) / 2 ∧ 0 < β ∧ β ≤ (c'.C : ℝ) / 2 ∧
      start c.i + α • u = -(start c'.i + β • u') := by
  obtain ⟨⟨o5, o7, o0, o6, o8, o0'⟩, e5, e7, ⟨hk, hk', hs, hs'⟩, ⟨x1, x2⟩, ⟨y1, y2⟩, z1, z2, hR,
    ⟨K1, K2⟩, ⟨m1, m2, m3, m4⟩, ⟨C1, C2⟩, f5, f7⟩ := H
  set o := toP (offz c.i c'.i) with ho
  have hRz : (0 : ℝ) < Rz := by norm_num [Rz]
  have hMz : (0 : ℝ) < Mz := by norm_num [Mz]
  have hMR : (0 : ℝ) < Mz - Rz := by norm_num [Mz, Rz]
  have hoR : ‖o‖ ≤ Rz := by
    refine le_of_sq hRz.le ?_
    rw [ho, norm_toP]; exact_mod_cast hR
  -- the lower bounds `Mz`
  have low : ∀ {d : Cert} (_ : d.OK) {w : P}
      (_ : ∀ n, Cert.sc d.sn * ‖toP (d.a n)‖ ≤ d.ε (d.ord n) * wedge w (toP (d.a n))) (n : Fin 8),
      (Mz * 10 ^ 14) ^ 2 ≤ d.sn ^ 2 * dz (d.a n) (d.a n) →
        (Mz : ℝ) ≤ d.ε (d.ord n) * wedge w (toP (d.a n)) := by
    intro d hd w hw n h1
    refine le_trans ?_ (hw n)
    have hsn : (0 : ℝ) < d.sn := by exact_mod_cast hd.clear.1
    have h2 : ((Mz : ℝ) * 10 ^ 14) ^ 2 ≤ (d.sn * ‖toP (d.a n)‖) ^ 2 := by
      rw [mul_pow _ ‖_‖, norm_toP]; exact_mod_cast h1
    have := le_of_sq (by positivity) h2
    unfold Cert.sc
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact this
  have w5 := low hc su a5 m1
  have w7 := low hc su a7 m2
  have w6 := low hc' su' b6 m3
  have w8 := low hc' su' b8 m4
  have pa : ∀ (d : Cert) n, toP (d.a n) = toP (pos (d.ord n)) - toP (pos d.i) := fun d n =>
    toP_sub _ _
  have neg : ∀ x : ℤ × ℤ, toP (-x) = -toP x := fun x =>
    pt_ext (by simp [toP]) (by simp [toP])
  have add : ∀ x y : ℤ × ℤ, toP (x + y) = toP x + toP y := fun x y =>
    pt_ext (by simp [toP]) (by simp [toP])
  have ho' : o = -(toP (pos c.i) + toP (pos c'.i)) := by rw [ho, offz, neg, add]
  have q5 : toP (c.a a5) = o - toP (c'.a b6) := by
    rw [pa, pa, o5, o6, opp56.1, neg, ho']; abel
  have q7 : toP (c.a a7) = o - toP (c'.a b8) := by
    rw [pa, pa, o7, o8, opp56.2, neg, ho']; abel
  rw [o5] at w5
  rw [o7] at w7
  rw [o6] at w6
  rw [o8] at w8
  have hw : ∀ w : P, ‖w‖ = 1 → |wedge w o| ≤ Rz := fun w h => by
    have := abs_wedge_le w o
    rw [h, one_mul] at this; exact this.trans hoR
  have hw' : |wedge o u'| ≤ Rz := by
    have := hw u' hu'
    rwa [show wedge o u' = -wedge u' o by simp only [wedge]; ring, abs_neg]
  have bd := abs_le.1 (hw u' hu')
  have F5 : (c.ε 5 : ℝ) = c'.ε 6 := by exact_mod_cast e5
  have F7 : (c.ε 7 : ℝ) = -c'.ε 8 := by exact_mod_cast e7
  -- the four side conditions
  have g3 : wedge u' ((c.ε 5 : ℝ) • toP (c.a a5)) ≤ -(Mz - Rz : ℝ) := by
    rw [wedge_smul_right, q5, wedge_sub_right, mul_sub]
    nth_rewrite 2 [F5]
    have : (c.ε 5 : ℝ) * wedge u' o ≤ Rz := by
      rcases f5 with h | h <;> rw [h] <;> push_cast <;> linarith [bd.1, bd.2]
    linarith
  have g4 : (Mz - Rz : ℝ) ≤ wedge u' ((c.ε 7 : ℝ) • toP (c.a a7)) := by
    rw [wedge_smul_right, q7, wedge_sub_right, mul_sub]
    nth_rewrite 2 [F7]
    have : -(Rz : ℝ) ≤ (c.ε 7 : ℝ) * wedge u' o := by
      rcases f7 with h | h <;> rw [h] <;> push_cast <;> linarith [bd.1, bd.2]
    linarith
  have gK : wedge ((c.ε 5 : ℝ) • toP (c.a a5)) ((c.ε 7 : ℝ) • toP (c.a a7)) =
      ((c.ε 5 * c.ε 7 * crz (pos c.i) (pos 5) (pos 7) : ℤ) : ℝ) := by
    have : wedge ((c.ε 5 : ℝ) • toP (c.a a5)) ((c.ε 7 : ℝ) • toP (c.a a7)) =
        (c.ε 5 * c.ε 7 : ℝ) * wedge (toP (c.a a5)) (toP (c.a a7)) := by
      simp only [wedge, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, wedge_toP]
    simp only [crz, Cert.a, o5, o7]; push_cast; ring
  -- the direction of the offset
  have dirn : ∀ {d : Cert} (_ : d.OK) {w : P}
      (_ : ∀ n, Cert.sc d.sn * ‖toP (d.a n)‖ ≤ d.ε (d.ord n) * wedge w (toP (d.a n))) {n : Fin 8}
      (_ : d.ord n = 0) {l r : ℤ} (_ : 0 < l) (_ : l * (offz c.i c'.i).1 = r * (pos 0 - pos d.i).1)
      (_ : l * (offz c.i c'.i).2 = r * (pos 0 - pos d.i).2) (_ : r * r = 1),
      0 < (r * d.ε 0 : ℝ) * wedge w o := by
    intro d hd w hw n hn l r hl h1 h2 hr
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have e : (l : ℝ) • o = (r : ℝ) • toP (d.a n) := by
      have h1' : (l : ℝ) * (offz c.i c'.i).1 = r * ((pos 0 - pos d.i).1 : ℤ) := by exact_mod_cast h1
      have h2' : (l : ℝ) * (offz c.i c'.i).2 = r * ((pos 0 - pos d.i).2 : ℤ) := by exact_mod_cast h2
      rw [Cert.a, hn]
      exact pt_ext (by simpa only [ho, toP, PiLp.smul_apply, smul_eq_mul, pt_zero] using h1')
        (by simpa only [ho, toP, PiLp.smul_apply, smul_eq_mul, pt_one] using h2')
    have h3 : 0 < (d.ε 0 : ℝ) * wedge w (toP (d.a n)) := by
      have h4 := hw n
      rw [hn] at h4
      refine lt_of_lt_of_le ?_ h4
      rw [← Cert.norm_v hd]; exact mul_pos (Cert.sc_pos hd) (Cert.norm_v_pos hd n)
    have h5 : (l : ℝ) * wedge w o = r * wedge w (toP (d.a n)) := by
      rw [← wedge_smul_right, e, wedge_smul_right]
    have hr' : (r : ℝ) * r = 1 := by exact_mod_cast hr
    have h6 : (l : ℝ) * ((r * d.ε 0 : ℝ) * wedge w o) = d.ε 0 * wedge w (toP (d.a n)) := by
      calc _ = (r * d.ε 0 : ℝ) * (l * wedge w o) := by ring
        _ = (r * r : ℝ) * (d.ε 0 * wedge w (toP (d.a n))) := by rw [h5]; ring
        _ = _ := by rw [hr', one_mul]
    exact (mul_pos_iff_of_pos_left hl').1 (by rw [h6]; exact h3)
  have s2 := dirn hc su o0 hk x1 x2 hs
  have s1 := dirn hc' su' o0' hk' y1 y2 hs'
  have t2 : (s * c.ε 0 : ℝ) = 1 := by rw [← z1]; exact_mod_cast hs
  have t1 : (s' * c'.ε 0 : ℝ) = -1 := by
    have : c'.ε 0 = -s' := by rw [z2]; ring
    rw [this]; push_cast
    have : (s' : ℝ) * s' = 1 := by exact_mod_cast hs'
    linarith
  rw [t2] at s2
  rw [t1] at s1
  have hCC : (Rz : ℝ) * Kz ≤ 2 * Mz * (Mz - Rz) * min ((c.C : ℝ) / 2) (c'.C / 2) := by
    have h1 : (Rz : ℝ) * Kz ≤ Mz * (Mz - Rz) * c.C := by exact_mod_cast C1
    have h2 : (Rz : ℝ) * Kz ≤ Mz * (Mz - Rz) * c'.C := by exact_mod_cast C2
    rcases min_choice ((c.C : ℝ) / 2) (c'.C / 2) with h | h <;> rw [h] <;> linarith
  obtain ⟨α, β, h1, h2, h3, h4, h5⟩ := meet (V := u) (V' := u') (a := (c.ε 5 : ℝ) • toP (c.a a5))
    (b := (c.ε 7 : ℝ) • toP (c.a a7)) (o := o) (m := Mz) (n := Mz - Rz) (K := Kz) (R := Rz)
    (χ := 1) (.inl rfl) hMz hMR hRz (by rw [wedge_smul_right]; exact w5)
    (by rw [wedge_smul_right]; exact w7) g3 g4 (by rw [one_mul, gK]; exact_mod_cast K1)
    (by rw [one_mul, gK]; exact_mod_cast K2)
    (by rw [show wedge o u' = -wedge u' o by simp only [wedge]; ring]; linarith) s2 hw' (hw u hu) hCC
  refine ⟨α, β, h1, h2.trans (min_le_left _ _), h3, h4.trans (min_le_right _ _), ?_⟩
  have : α • u + β • u' = -(start c.i + start c'.i) := by rw [h5, ho']; rfl
  calc start c.i + α • u = start c.i + (α • u + β • u') - β • u' := by abel
    _ = _ := by rw [this]; abel

/-! ## A mantissa exists -/

theorem alike_refl (p : P) (O : HView) : Alike p O p O :=
  ⟨AffineEquiv.refl ℝ P, 1, one_pos, fun x y => by simp, rfl, by simp⟩

theorem alike_iff {p : P} {O : HView} {p' : P} {O' : HView} :
    Alike p O p' O' ↔ ∃ (g : P ≃ᵃ[ℝ] P) (s : ℝ), Sim g s ∧ g p = p' ∧ O' = img g O :=
  ⟨fun ⟨g, s, h0, h1, h2, h3⟩ => ⟨g, s, ⟨h0, h1⟩, h2, h3⟩,
    fun ⟨g, s, h, h2, h3⟩ => ⟨g, s, h.pos, h.dist, h2, h3⟩⟩

theorem alike_symm {p : P} {O : HView} {p' : P} {O' : HView} (h : Alike p O p' O') :
    Alike p' O' p O := by
  obtain ⟨g, s, hg, rfl, rfl⟩ := alike_iff.1 h
  exact alike_iff.2 ⟨g.symm, s⁻¹, hg.symm, g.symm_apply_apply p, (img_symm g O).symm⟩

theorem alike_trans {p : P} {O : HView} {p' : P} {O' : HView} {p'' : P} {O'' : HView}
    (h : Alike p O p' O') (h' : Alike p' O' p'' O'') : Alike p O p'' O'' := by
  obtain ⟨g, s, hg, rfl, rfl⟩ := alike_iff.1 h
  obtain ⟨g', s', hg', rfl, rfl⟩ := alike_iff.1 h'
  refine alike_iff.2 ⟨g.trans g', s' * s, ⟨mul_pos hg'.pos hg.pos, fun x y => ?_⟩, rfl, ?_⟩
  · simp only [AffineEquiv.trans_apply]; rw [hg'.dist, hg.dist, mul_assoc]
  · simp [img, Finset.image_image, Function.comp_def]

/-- Own point, own colour and view, up to a similarity. -/
def viewSetoid : Setoid (P × HopColour × HView) where
  r x y := x.2.1 = y.2.1 ∧ Alike x.1 x.2.2 y.1 y.2.2
  iseqv := ⟨fun _ => ⟨rfl, alike_refl _ _⟩, fun h => ⟨h.1.symm, alike_symm h.2⟩,
    fun h h' => ⟨h.1.trans h'.1, alike_trans h.2 h'.2⟩⟩

open Cardinal in
/-- **A mantissa exists** (O1 of `RepairedProgram.lean`): there are no more views than real numbers. -/
theorem mantissa_exists : MantissaExistsStmt := by
  have hP : #P = 𝔠 := by
    have e : P ≃ ℝ × ℝ := (EuclideanSpace.equiv (Fin 2) ℝ).toEquiv.trans (finTwoArrowEquiv ℝ)
    rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real,
      Cardinal.continuum_mul_self]
  have : Infinite P := Cardinal.infinite_iff.2 (by rw [hP]; exact Cardinal.aleph0_le_continuum)
  have hC : #HopColour ≤ 𝔠 :=
    (Cardinal.lt_aleph0_of_finite HopColour).le.trans Cardinal.aleph0_le_continuum
  have hPC : #(P × HopColour) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hP]
    exact (mul_le_mul' le_rfl hC).trans Cardinal.continuum_mul_self.le
  have hX : #(P × HopColour × HView) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.lift_id, hP]
    have h1 : #HView ≤ 𝔠 := by
      have : Nonempty HopColour := ⟨.off⟩
      have : Infinite (P × HopColour) := Prod.infinite_of_left
      rw [show #HView = #(Finset (P × HopColour)) from rfl, Cardinal.mk_finset_of_infinite]
      exact hPC
    exact (mul_le_mul' le_rfl ((mul_le_mul' hC h1).trans Cardinal.continuum_mul_self.le)).trans
      Cardinal.continuum_mul_self.le
  have hQ : #(Quotient viewSetoid) ≤ #(Set.Ico (1 / 2 : ℝ) 1) := by
    rw [Cardinal.mk_Ico_real (by norm_num)]
    exact Cardinal.mk_quotient_le.trans hX
  obtain ⟨f⟩ := Cardinal.le_def _ _ |>.1 hQ
  refine ⟨⟨fun p c O => (f (Quotient.mk viewSetoid (p, c, O)) : ℝ), fun p c O => (f _).2,
    fun p c O p' c' O' => ?_⟩⟩
  rw [Subtype.coe_inj, f.injective.eq_iff, Quotient.eq]
  rfl

/-! ## The run is not excluded -/

theorem start_not_halfTurn : ¬ HalfTurnAbout start 0 := by
  intro h
  obtain ⟨j, hj⟩ := h 1
  have key : ∀ j, pos j ≠ pos 0 + pos 0 - pos 1 := by decide +kernel
  refine key j (toP_inj ?_)
  rw [pointReflection_eq] at hj
  have add : ∀ x y : ℤ × ℤ, toP (x + y) = toP x + toP y := fun x y =>
    pt_ext (by simp [toP]) (by simp [toP])
  rw [toP_sub, add]; exact hj

open Classical in
/-- A robot farthest in some direction is on the outer layer. -/
theorem mem_hullLayer_of_max {A : Finset P} {p v : P} (hp : p ∈ A) (hv : v ≠ 0)
    (hmax : ∀ q ∈ A, inner ℝ v q ≤ inner ℝ v p) : p ∈ hullLayer A := by
  refine Finset.mem_filter.2 ⟨hp, ?_⟩
  refine ⟨subset_closure (subset_convexHull ℝ _ hp), fun hint => ?_⟩
  have hsub : convexHull ℝ (A : Set P) ⊆ {q | inner ℝ v q ≤ inner ℝ v p} :=
    convexHull_min (fun q hq => hmax q hq) (convex_halfSpace_le
      ⟨fun x y => inner_add_right v x y, fun r x => inner_smul_right v x r⟩ _)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : p + (δ / (2 * ‖v‖)) • v ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (by positivity)]
    field_simp; linarith
  have h1 := hsub (interior_subset (hball hmem))
  simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have : 0 < δ / (2 * ‖v‖) * ‖v‖ ^ 2 := by positivity
  linarith

open Classical in
theorem peel_subset (j : ℕ) (B : Finset P) : peelLayer^[j] B ⊆ B := by
  induction j generalizing B with
  | zero => exact subset_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]; exact (ih _).trans Finset.sdiff_subset

theorem inner_toP (a b : ℤ × ℤ) : inner ℝ (toP a) (toP b) = (dz a b : ℝ) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, toP, dz]; ring

theorem not_exclE2 : ¬ MobilityExclE2 start 0 := by
  rintro ⟨-, ρ, -, θ, hset⟩
  have hc : start 0 = 0 := pt_ext (by simp [start, toP, pos]) (by simp [start, toP, pos])
  have hn : ∀ i : Fin 11, i ≠ 0 → start i 0 ^ 2 + start i 1 ^ 2 = ρ ^ 2 := by
    intro i hi
    have : start i ∈ {p : P | ∃ i, i ≠ 0 ∧ start i = p} := ⟨i, hi, rfl⟩
    rw [hset] at this
    obtain ⟨l, hl⟩ := this
    rw [← hl, hc]
    simp only [polygonVertex, zero_add, PiLp.smul_apply, smul_eq_mul]
    simp
    nlinarith [Real.cos_sq_add_sin_sq (θ + 2 * Real.pi * ((l : ℕ) : ℝ) / 10)]
  have h1 := hn 5 (by decide)
  have h2 := hn 7 (by decide)
  simp [start, toP, pos] at h1 h2
  linarith

open Classical in
/-- The robot `z` stands in the interior of the hull of the start. -/
theorem z_interior : start 1 ∉ hullLayer (Finset.univ.image start) := by
  intro h
  refine (Finset.mem_filter.1 h).2.2 ?_
  set X : ℝ := 13300002660000000 with hX
  set Y : ℝ := 12800002560000000 with hY
  let U : Set P := {p : P | 0 < p 0 ∧ 0 < p 1 ∧ p 0 / X + p 1 / Y < 1}
  have k0 : Continuous fun p : P => p 0 := by fun_prop
  have k1 : Continuous fun p : P => p 1 := by fun_prop
  have hU : IsOpen U := (isOpen_lt continuous_const k0).inter ((isOpen_lt continuous_const k1).inter
    (isOpen_lt ((k0.div_const X).add (k1.div_const Y)) continuous_const))
  have hsub : U ⊆ convexHull ℝ ((Finset.univ.image start : Finset P) : Set P) := by
    rintro p ⟨h0, h1, h2⟩
    have mem : ∀ j, start j ∈ convexHull ℝ ((Finset.univ.image start : Finset P) : Set P) :=
      fun j => subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ((Finset.univ.image start : Finset P) : Set P)
    have hx : 0 ≤ p 0 / X := by positivity
    have hy : 0 ≤ p 1 / Y := by positivity
    have := hconv.sum_mem (t := Finset.univ) (w := ![p 0 / X, p 1 / Y, 1 - p 0 / X - p 1 / Y])
      (z := ![start 7, start 9, start 0])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three])
      (by intro i _; fin_cases i <;> simp <;> exact subset_convexHull ℝ _ (by simp))
    convert this using 1
    simp only [Fin.sum_univ_three]
    refine pt_ext ?_ ?_ <;> (simp [start, toP, pos]; field_simp; rfl)
  refine interior_maximal hsub hU ⟨?_, ?_, ?_⟩ <;>
    norm_num [start, toP, pos, X, Y]

open Classical in
theorem not_exclE3 : ¬ MobilityExclE3 start 0 := by
  rintro ⟨T, ⟨j, hj, -, -⟩, hcol, -, a, c, haT, hbT, hcT, hS, -, -, hd, -⟩
  have hc0 : start 0 = 0 := pt_ext (by simp [start, toP, pos]) (by simp [start, toP, pos])
  have hT : T ⊆ Finset.univ.image start := hj ▸ peel_subset j _
  -- `c` is opposite to `a`
  have hca : start c = -start a := by
    obtain ⟨⟨r, ⟨r0, r1⟩, hr⟩, h1, h2⟩ := hS
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hc0] at hr
    rw [hc0] at h1 h2 hd
    rw [dist_zero_right, dist_zero_left] at hd
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact h1 hr.symm
    have e : r • start c = -((1 - r) • start a) := by
      have : r • start c - r • start a + start a = 0 := by rw [← smul_sub]; exact hr
      calc r • start c = (r • start c - r • start a + start a) - (1 - r) • start a := by module
        _ = _ := by rw [this, zero_sub]
    have e2 := congrArg norm e
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg r0, Real.norm_of_nonneg (by linarith),
      ← hd] at e2
    have hn : ‖start a‖ ≠ 0 := norm_ne_zero_iff.2 h1.symm
    have e3 : r = 1 - r := mul_right_cancel₀ hn e2
    rw [← e3, ← smul_neg] at e
    exact smul_right_injective P hr0 e
  have ha0 : a ≠ 0 := fun h => hS.2.1 (by rw [h])
  have hca' : pos c = -pos a := toP_inj (hca.trans (pt_ext (by simp [start, toP]) (by simp [start, toP])))
  -- so one of the two is robot 5, 7 or 9
  have key : ∀ a c : Fin 11, a ≠ 0 → pos c = -pos a →
      (a = 5 ∨ c = 5) ∨ (a = 7 ∨ c = 7) ∨ (a = 9 ∨ c = 9) := by decide +kernel
  have mem : ∀ {n : Fin 11}, a = n ∨ c = n → start n ∈ T := by
    rintro n (rfl | rfl) <;> assumption
  have col : ∀ x y : Fin 11, start x ∈ T → start y ∈ T → crz (pos 0) (pos x) (pos y) ≠ 0 → False := by
    intro x y hx hy hne
    have h3 := hcol.subset (s₁ := {start 0, start x, start y}) (by
      rintro p (rfl | rfl | rfl) <;> assumption)
    rw [collinear_iff_of_mem (p₀ := start 0) (by simp)] at h3
    obtain ⟨v, hv⟩ := h3
    obtain ⟨r, hr⟩ := hv (start x) (by simp)
    obtain ⟨r', hr'⟩ := hv (start y) (by simp)
    apply hne
    have : ((crz (pos 0) (pos x) (pos y) : ℤ) : ℝ) = 0 := by
      rw [← cr_toP]
      show cr (start 0) (start x) (start y) = 0
      rw [cr, hr, hr']; simp [wedge]; ring
    exact_mod_cast this
  have outer : ∀ n : Fin 11, pos n ≠ 0 → (∀ i, dz (pos n) (pos i) ≤ dz (pos n) (pos n)) →
      start n ∉ peelLayer (Finset.univ.image start) := by
    intro n hn hm h
    refine (Finset.mem_sdiff.1 h).2 (mem_hullLayer_of_max (v := start n) (by simp) ?_ ?_)
    · intro e; exact hn (toP_inj (e.trans (hc0.symm.trans rfl)))
    · intro q hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      show inner ℝ (toP _) (toP _) ≤ inner ℝ (toP _) (toP _)
      rw [inner_toP, inner_toP]; exact_mod_cast hm i
  have o7 := outer 7 (by decide +kernel) (by decide +kernel)
  have o9 := outer 9 (by decide +kernel) (by decide +kernel)
  have o8 := outer 8 (by decide +kernel) (by decide +kernel)
  cases j with
  | zero =>
    have hT' : ∀ i, start i ∈ T := fun i => by rw [← hj]; simp
    exact col 5 9 (hT' 5) (hT' 9) (by decide +kernel)
  | succ j =>
    rw [Function.iterate_succ_apply] at hj
    have hT1 : T ⊆ peelLayer (Finset.univ.image start) := hj ▸ peel_subset j _
    rcases key a c ha0 hca' with h | h | h
    · have h5 := mem h
      cases j with
      | zero =>
        have h1 : start 1 ∈ T := by
          rw [← hj]; exact Finset.mem_sdiff.2 ⟨by simp, z_interior⟩
        exact col 5 1 h5 h1 (by decide +kernel)
      | succ j =>
        rw [Function.iterate_succ_apply] at hj
        have h6 : start 5 ∈ peelLayer (peelLayer (Finset.univ.image start)) :=
          (hj ▸ peel_subset j _ : T ⊆ _) h5
        refine (Finset.mem_sdiff.1 h6).2 (mem_hullLayer_of_max (v := start 5) (hT1 h5) ?_ ?_)
        · intro e
          exact absurd (toP_inj (e.trans (hc0.symm.trans rfl)) : pos 5 = pos 0) (by decide +kernel)
        · intro q hq
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hq).1
          have hi7 : i ≠ 7 := fun e => o7 (e ▸ hq)
          have : ∀ i : Fin 11, i ≠ 7 → dz (pos 5) (pos i) ≤ dz (pos 5) (pos 5) := by decide +kernel
          show inner ℝ (toP _) (toP _) ≤ inner ℝ (toP _) (toP _)
          rw [inner_toP, inner_toP]; exact_mod_cast this i hi7
    · exact o7 (hT1 (mem h))
    · exact o9 (hT1 (mem h))

/-! ## The run -/

section Steps

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}
  {d : MobilityData n} {adv : sys.Adv} {t : ℕ} {s s' : EState sys S} {i : Fin n}

theorem step_look (e : s' = s.mrun alg paths d adv t (.look i)) (h : s.phase i = .idle) :
    s'.conf = s.conf ∧ s'.phase = Function.update s.phase i (.looked adv s.seen) := by
  subst e; simp only [EState.mrun, EState.run, h, and_self]

theorem step_compute (e : s' = s.mrun alg paths d adv t (.compute i)) {a : sys.Adv}
    {cf : Fin n → sys.Pos × sys.Light} (h : s.phase i = .looked a cf) :
    (∀ j, (s'.conf j).1.1 = (s.conf j).1.1) ∧ s'.phase = Function.update s.phase i
      (.moving (sys.move a cf i (alg.compute (s.conf i).2 (sys.look a cf i)).2.2)) := by
  subst e
  simp only [EState.mrun, EState.run, h, and_true]
  intro j
  by_cases hj : j = i
  · subst hj; rw [conf_update_self]
  · rw [conf_update_ne hj]

theorem step_progress {q : sys.Pos} (e : s' = s.mrun alg paths d adv t (.progress i q))
    (hd : ¬ d.Immobile t i) {y : sys.Pos} (h : s.phase i = .moving y)
    (hq : paths.on (s.conf i).1.1 y q) :
    (s'.conf i).1.1 = q ∧ (∀ j, j ≠ i → s'.conf j = s.conf j) ∧ s'.phase = s.phase := by
  subst e
  simp only [EState.mrun, EState.run, hd, h, hq, ite_true, ite_false, and_true]
  exact ⟨by rw [conf_update_self], fun j hj => conf_update_ne hj _ _⟩

theorem step_look_ne (e : s' = s.mrun alg paths d adv t (.look i)) : s'.phase i ≠ .idle := by
  subst e
  rw [EState.mrun_phase]
  cases hp : s.phase i <;> simp [EState.run, hp]

theorem step_compute_moving (e : s' = s.mrun alg paths d adv t (.compute i))
    (h : s.phase i ≠ .idle) : ∃ y, s'.phase i = .moving y := by
  subst e
  rw [EState.mrun_phase]
  cases hp : s.phase i with
  | idle => exact absurd hp h
  | looked a cf => simp [EState.run, hp]
  | moving y => exact ⟨y, by simp [EState.run, hp]⟩

end Steps

section Run

variable {alg : PlaneAlgo axes_mobility_async 11}

/-- The instance with the start `start`. -/
def world : PlaneInstance 11 := ⟨start, 0⟩

/-- The adversary uses the global frame. -/
def glob : PlaneAdv 11 := ⟨fun _ => ⟨0, 1, one_pos, 1, by simp⟩, fun _ => 1⟩

/-- The robots 1 to 4, in turn. -/
def mv (n : ℕ) : Fin 11 := Fin.ofNat 11 (n + 1)

/-- The **events**: the robots 1 to 4 look, compute, and stop on their way at `q`; then all robots
complete one cycle after the other. -/
def events (q : Fin 11 → P) (t : ℕ) : Ev 11 P :=
  if t < 4 then .look (mv t)
  else if t < 8 then .compute (mv (t - 4))
  else if t < 12 then .progress (mv (t - 8)) (q (mv (t - 8)))
  else if (t - 12) % 3 = 0 then .look (Fin.ofNat 11 ((t - 12) / 3))
  else if (t - 12) % 3 = 1 then .compute (Fin.ofNat 11 ((t - 12) / 3))
  else .arrive (Fin.ofNat 11 ((t - 12) / 3))

/-- The **faults**: robot 0 at time 0, the robots 1 to 4 at time 12, on their way. -/
def faults : MobilityData 11 := ⟨{i | i ≤ 4}, fun i => if i = 0 then 0 else 12⟩

/-- The **run**. -/
def steerRun (alg : PlaneAlgo axes_mobility_async 11) (q : Fin 11 → P) :
    PlaneMobilityRun axes_mobility_async alg where
  c₀ := PlaneInstance.initialConf axes_mobility_async alg rfl world
  ev := events q
  adv := fun _ => glob
  data := faults

/-- What the robots see at the start. -/
def cf0 (alg : PlaneAlgo axes_mobility_async 11) : Fin 11 → P × Fin alg.c :=
  fun j => (start j, alg.initLight)

/-- The target that robot `i` computes from the start. -/
def tgt (alg : PlaneAlgo axes_mobility_async 11) (i : Fin 11) : P :=
  (glob.frames i).toGlobal (outOf alg (engineView alg glob (cf0 alg) i)).2

theorem mv_val {n : ℕ} (h : n < 4) : (mv n : ℕ) = n + 1 := by
  simp [mv, Fin.ofNat]; omega

variable (q : Fin 11 → P)

theorem run_succ (t : ℕ) : (steerRun alg q).state (t + 1) =
    ((steerRun alg q).state t).mrun (PlaneAlgo.algorithm axes_mobility_async alg)
      (planePaths axes_mobility_async alg) faults glob t (events q t) := rfl

theorem run_step {t : ℕ} {e : Ev 11 P} (h : events q t = e) : (steerRun alg q).state (t + 1) =
    ((steerRun alg q).state t).mrun (PlaneAlgo.algorithm axes_mobility_async alg)
      (planePaths axes_mobility_async alg) faults glob t e := h ▸ run_succ q t

/-- After `n` Looks. -/
theorem run_looks : ∀ n ≤ 4, ((steerRun alg q).state n).conf =
      PlaneInstance.initialConf axes_mobility_async alg rfl world ∧
    ∀ j : Fin 11, ((steerRun alg q).state n).phase j =
      if 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n then .looked glob (cf0 alg) else .idle := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨rfl, fun j => by rw [ite_eq_right (by omega)]; rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hv := mv_val (n := n) (by omega)
    have hi : ((steerRun alg q).state n).phase (mv n) = .idle := by
      rw [h2, ite_eq_right (by omega)]
    have hs : ((steerRun alg q).state n).seen = cf0 alg := by
      unfold EState.seen; rw [h1]; rfl
    have ev : events q n = .look (mv n) := ite_eq_left (by omega)
    obtain ⟨g1, g2⟩ := step_look (run_step q ev) hi
    refine ⟨g1.trans h1, fun j => ?_⟩
    rw [g2, hs]
    by_cases hj : j = mv n
    · subst hj
      rw [Function.update_self, ite_eq_left (by omega)]
    · have hj' : (j : ℕ) ≠ n + 1 := fun h => hj (Fin.ext (by omega))
      rw [Function.update_of_ne hj, h2]
      by_cases h : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- After `n` Computes. -/
theorem run_computes : ∀ n ≤ 4,
    (∀ j, (((steerRun alg q).state (4 + n)).conf j).1.1 = start j) ∧
    ∀ j : Fin 11, ((steerRun alg q).state (4 + n)).phase j =
      if 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n then .moving (tgt alg j)
      else if 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 4 then .looked glob (cf0 alg) else .idle := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨h1, h2⟩ := run_looks (alg := alg) q 4 le_rfl
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [Nat.add_zero, h1]; rfl
    · rw [Nat.add_zero, h2, ite_eq_right (c := 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 0) (by omega)]
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hv := mv_val (n := n) (by omega)
    have hi : ((steerRun alg q).state (4 + n)).phase (mv n) = .looked glob (cf0 alg) := by
      rw [h2, ite_eq_right (by omega), ite_eq_left (by omega)]
    have ev : events q (4 + n) = .compute (mv n) := by
      rw [events, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    obtain ⟨g1, g2⟩ := step_compute (run_step q ev) hi
    rw [← Nat.add_assoc]
    refine ⟨fun j => (g1 j).trans (h1 j), fun j => ?_⟩
    rw [g2]
    by_cases hj : j = mv n
    · subst hj; rw [Function.update_self, ite_eq_left (by omega)]; rfl
    · have hj' : (j : ℕ) ≠ n + 1 := fun h => hj (Fin.ext (by omega))
      rw [Function.update_of_ne hj, h2]
      by_cases h : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (c := 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n + 1) (by omega)]

theorem mover_mobile {t : ℕ} (ht : t < 12) {n : ℕ} (hn : n < 4) : ¬ faults.Immobile t (mv n) := by
  rintro ⟨-, h⟩
  have hv := mv_val hn
  have : mv n ≠ 0 := fun h0 => by rw [h0] at hv; simp at hv
  simp only [faults, ite_eq_right this] at h
  omega

/-- After `n` moves. -/
theorem run_moves (hq : ∀ j : Fin 11, 1 ≤ (j : ℕ) → (j : ℕ) ≤ 4 → q j ∈ segment ℝ (start j) (tgt alg j)) :
    ∀ n ≤ 4, (∀ j : Fin 11, (((steerRun alg q).state (8 + n)).conf j).1.1 =
      if 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n then q j else start j) ∧
    ∀ j : Fin 11, 1 ≤ (j : ℕ) → (j : ℕ) ≤ 4 →
      ((steerRun alg q).state (8 + n)).phase j = .moving (tgt alg j) := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨h1, h2⟩ := run_computes (alg := alg) q 4 le_rfl
    refine ⟨fun j => ?_, fun j hj hj' => ?_⟩
    · rw [ite_eq_right (by omega)]; exact h1 j
    · exact (h2 j).trans (ite_eq_left ⟨hj, hj'⟩)
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hv := mv_val (n := n) (by omega)
    have hi := h2 (mv n) (by omega) (by omega)
    have hon : (planePaths axes_mobility_async alg).on
        (((steerRun alg q).state (8 + n)).conf (mv n)).1.1 (tgt alg (mv n)) (q (mv n)) := by
      rw [h1, ite_eq_right (by omega)]; exact hq _ (by omega) (by omega)
    have ev : events q (8 + n) = .progress (mv n) (q (mv n)) := by
      rw [events, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    obtain ⟨g1, g2, g3⟩ := step_progress (run_step q ev)
      (mover_mobile (by omega) (by omega)) hi hon
    rw [← Nat.add_assoc]
    refine ⟨fun j => ?_, fun j hj hj' => (congrFun g3 j).trans (h2 j hj hj')⟩
    by_cases hj : j = mv n
    · subst hj; rw [ite_eq_left (by omega)]; exact g1
    · have hj' : (j : ℕ) ≠ n + 1 := fun h => hj (Fin.ext (by omega))
      rw [g2 j hj, h1]
      by_cases h : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Every robot completes a cycle again and again. -/
theorem run_fair : MRun.Fair (steerRun alg q) := by
  intro i T
  set m := 11 * T + (i : ℕ) with hm
  have hi : Fin.ofNat 11 m = i := Fin.ext (by simp [Fin.ofNat, hm])
  have a0 : (12 + 3 * m - 12) / 3 = m := by omega
  have a1 : (12 + 3 * m + 1 - 12) / 3 = m := by omega
  have a2 : (12 + 3 * m + 2 - 12) / 3 = m := by omega
  have e0 : events q (12 + 3 * m) = .look i := by
    rw [events, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), a0, hi]
  have e1 : events q (12 + 3 * m + 1) = .compute i := by
    rw [events, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), a1, hi]
  have e2 : events q (12 + 3 * m + 2) = .arrive i := by
    rw [events, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), a2, hi]
  have p2 := step_compute_moving (run_step q e1) (step_look_ne (run_step (alg := alg) q e0))
  exact ⟨12 + 3 * m + 2, by omega, e2, p2⟩

end Run

/-! ## The refutation -/

/-- The robot opposite to each robot. -/
def opp : Fin 11 → Fin 11 := ![0, 2, 1, 4, 3, 6, 5, 8, 7, 10, 9]

/-- **Steering against rule T.**  For every mantissa and every program that agrees with rule T, the
start `start` is not symmetric about robot 0, and there is an admitted (not excluded) run from it in
which robot 0 never moves and at time 12 all positions are symmetric about robot 0.  From time 12 on
the robots 0 to 4 are immobile; the other six are not faulty. -/
theorem steered {μ : Mantissa} {alg : PlaneAlgo axes_mobility_async 11} {ι : HopColour ≃ Fin alg.c}
    (hA : AgreesT μ alg ι) :
    ∃ r : PlaneMobilityRun axes_mobility_async alg,
      MobilityAdmitted parts_mobility_async axes_mobility_async
        (PlaneInstance.initialConf axes_mobility_async alg rfl world) r ∧
      r.data = faults ∧ NeverMoves r.posAt r.data 0 ∧ ¬ HalfTurnAbout (r.posAt 0) 0 ∧
      HalfTurnAbout (r.posAt 12) 0 := by
  have hcol : ∀ j, (cf0 alg j).2 = ι .off := fun _ => hA.init
  obtain ⟨δ1, u1, d1, t1, n1, s1⟩ := target hA glob (cf := cf0 alg) (fun _ => rfl) hcol okZ (by decide)
  obtain ⟨δ2, u2, d2, t2, n2, s2⟩ := target hA glob (cf := cf0 alg) (fun _ => rfl) hcol okW (by decide)
  obtain ⟨δ3, u3, d3, t3, n3, s3⟩ := target hA glob (cf := cf0 alg) (fun _ => rfl) hcol okT (by decide)
  obtain ⟨δ4, u4, d4, t4, n4, s4⟩ := target hA glob (cf := cf0 alg) (fun _ => rfl) hcol okS (by decide)
  obtain ⟨a1, a2, p1, l1, p2, l2, m1⟩ := pair_meet okZ okW pairZW n1 n2 s1 s2
  obtain ⟨a3, a4, p3, l3, p4, l4, m2⟩ := pair_meet okT okS pairTS n3 n4 s3 s4
  have seg : ∀ {i : Fin 11} {δ a C : ℝ} {u : P}, C / 2 ≤ δ → tgt alg i = start i + δ • u → 0 < a →
      a ≤ C / 2 → start i + a • u ∈ segment ℝ (start i) (tgt alg i) := by
    intro i δ a C u h1 h2 h3 h4
    have hδ : 0 < δ := by linarith
    rw [segment_eq_image', h2]
    refine ⟨a / δ, ⟨by positivity, by rw [div_le_one hδ]; linarith⟩, ?_⟩
    show start i + (a / δ) • (start i + δ • u - start i) = _
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hδ.ne']
  let q : Fin 11 → P := ![0, start 1 + a1 • u1, start 2 + a2 • u2, start 3 + a3 • u3,
    start 4 + a4 • u4, 0, 0, 0, 0, 0, 0]
  have hq : ∀ j : Fin 11, 1 ≤ (j : ℕ) → (j : ℕ) ≤ 4 → q j ∈ segment ℝ (start j) (tgt alg j) := by
    intro j h1 h2
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
      rcases j with ⟨j, hj⟩; simp only [Fin.ext_iff] at *; simp at *; omega
    rcases this with rfl | rfl | rfl | rfl
    · exact seg d1 t1 p1 l1
    · exact seg d2 t2 p2 l2
    · exact seg d3 t3 p3 l3
    · exact seg d4 t4 p4 l4
  have hq0 : ∀ j : Fin 11, 1 ≤ (j : ℕ) → (j : ℕ) ≤ 4 → q j ≠ start j := by
    intro j h1 h2 h
    have mvd : ∀ {i : Fin 11} {a : ℝ} {u : P}, 0 < a → ‖u‖ = 1 → start i + a • u ≠ start i := by
      intro i a u ha hu h
      rcases smul_eq_zero.1 (add_eq_left.1 h) with h | h
      · exact ha.ne' h
      · rw [h, norm_zero] at hu; exact zero_ne_one hu
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
      rcases j with ⟨j, hj⟩; simp only [Fin.ext_iff] at *; simp at *; omega
    rcases this with rfl | rfl | rfl | rfl
    · exact mvd p1 n1 h
    · exact mvd p2 n2 h
    · exact mvd p3 n3 h
    · exact mvd p4 n4 h
  have h0 : (steerRun alg q).posAt 0 = start := rfl
  have h12 : ∀ j : Fin 11, (steerRun alg q).posAt 12 j =
      if 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 4 then q j else start j := (run_moves q hq 4 le_rfl).1
  have hnm : NeverMoves (steerRun alg q).posAt (steerRun alg q).data 0 :=
    neverMoves_of_zero _ 0 (show (0 : Fin 11) ≤ 4 by decide) rfl
  have hns : ¬ HalfTurnAbout ((steerRun alg q).posAt 0) 0 := start_not_halfTurn
  refine ⟨steerRun alg q, ⟨rfl, fun _ _ => trivial, ?_, ?_, run_fair q⟩, rfl, hnm, hns, ?_⟩
  · have e : ({i | i ≤ 4} : Set (Fin 11)) = ((Finset.univ.filter fun i : Fin 11 => i ≤ 4 : Finset _) :
        Set (Fin 11)) := by ext; simp
    show ({i | i ≤ 4} : Set (Fin 11)).ncard < 11
    rw [e, Set.ncard_coe_finset]; decide
  · rintro ⟨b, ⟨hb, hstay⟩, hE⟩
    have hb0 : b = 0 := by
      by_contra hne
      have hb4 : b ≤ 4 := hb
      have h1 : 1 ≤ (b : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hne (Fin.ext h)
      have h2 : (b : ℕ) ≤ 4 := hb4
      have := hstay 12
      rw [h12, ite_eq_left ⟨h1, h2⟩, h0] at this
      exact hq0 b h1 h2 this
    subst hb0
    rw [h0] at hE
    rcases hE with h | h | h | h
    · exact absurd h.1 (by decide)
    · exact not_exclE2 h
    · exact start_not_halfTurn h.1
    · exact not_exclE3 h
  · intro i
    refine ⟨opp i, ?_⟩
    have hs0 : start 0 = 0 := pt_ext (by simp [start, toP, pos]) (by simp [start, toP, pos])
    rw [h12 0, ite_eq_right (by decide), hs0, pointReflection_eq, add_zero, zero_sub, h12, h12]
    have neg : ∀ x y : Fin 11, pos x = -pos y → start x = -start y := fun x y h => by
      unfold start; rw [h]; exact pt_ext (by simp [toP]) (by simp [toP])
    have b1 : start 1 + a1 • u1 = -(start 2 + a2 • u2) := m1
    have b2 : start 3 + a3 • u3 = -(start 4 + a4 • u4) := m2
    fin_cases i
    · exact neg 0 0 (by decide +kernel)
    · show start 2 + a2 • u2 = -(start 1 + a1 • u1); rw [b1, neg_neg]
    · exact b1
    · show start 4 + a4 • u4 = -(start 3 + a3 • u3); rw [b2, neg_neg]
    · exact b2
    · exact neg 6 5 (by decide +kernel)
    · exact neg 5 6 (by decide +kernel)
    · exact neg 8 7 (by decide +kernel)
    · exact neg 7 8 (by decide +kernel)
    · exact neg 10 9 (by decide +kernel)
    · exact neg 9 10 (by decide +kernel)

/-- **No mantissa protects rule T from steering**: for every mantissa some admitted run makes a start
symmetric about a robot that never moves. -/
theorem steerFree_fails (μ : Mantissa) : ¬ InAllRunsT μ fun _ r => SteerFreeIn r := by
  intro h
  obtain ⟨alg, ι, hA⟩ := exists_agreesT μ 11
  obtain ⟨r, hr, -, h1, h2, h3⟩ := steered hA
  exact h 11 alg ι (by norm_num) hA world start_injective r hr 0 h1 h2 12 h3

/-- **`SteerFreeStmtT` is false.** -/
theorem not_steerFreeStmtT : ¬ SteerFreeStmtT := by
  obtain ⟨μ⟩ := mantissa_exists
  exact fun h => steerFree_fails μ (h margin μ)

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopSteerFree
