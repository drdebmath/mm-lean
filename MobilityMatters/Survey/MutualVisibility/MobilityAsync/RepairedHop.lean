module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram

@[expose] public section

/-!
# The seven-colour program with a new hop rule: only centres with seen partners are followed

Hub task 6971, a design.  It follows the refutation of O3 in `RepairedSteering.lean` (task 6937).
Source of the row: [Pramanick2026Mutual], publisher PDF, pp. 470-486; Theorem 1, p. 486.  **This is our
own program, not the printed algorithm of [Pramanick2026Mutual]**, and nothing here speaks against
Theorem 1.  It was a **conjectured** program; rule T is now given up: NoCollision, Detect, Certify and
Margin are proved, SteerFreeStmtT is refuted in Lean, and HopSpreadStmtT and WholeProgramStmtT are
refuted by a run, not in Lean.  No survey row is booked.

Colours (seven; the limit of the row is 35), waiting, the three hops and the mantissa are those of
`RepairedProgram.lean`.  The mantissa is still not computable.  Two things change.

**Direction.**  Take the line from the robot `p` through a seen robot `b`, and as centres the points of
this line at `b` or behind `b`.
* The error **with seen partners** (`SeenCentre`): opposite to every seen robot off the line another
  robot is *seen*, up to this distance.
* The error **with possible partners** (`PossCentre`): the partner may also be hidden behind a seen
  robot.
* The line is **trusted** (`TrustedLine`) if four times its error with seen partners is at most the error
  with possible partners of every other line through a seen robot.
The robot hops perpendicular to a trusted line.  Without one it takes the clearest direction
(`Clearest`, as before).

**Length.**  A hop is at most `σ / 128` of the least distance and of every altitude of the view, where
`σ` is the sine of the angle that a clearest direction keeps to all seen lines.  Before it was `1 / 32`.

## Why not rule A

Rule A (proposed in task 6937): one best centre, hop perpendicular as before; several best centres on
different lines, hop far from all these lines.  **It fails, and so does the rule of
`RepairedProgram.lean`, on the same run.**  This is an exact simulation, not a Lean proof.  Start with 13
OFF robots: `q = (0,0)`, `x = (2,0)`, `y = -(1+d) x`, `±(2/3,4/3)`, `±(2,2)`, `±(10/3,8/3)`,
`±(1/2,1)`, `±m` with `m = (8,4)`, and `d = 2^-40` or `-2^-40`.  Faulty: `q` and `y` from time 0, and `x`,
`m`, `-m` during hop 0; the other eight are not faulty.
1. `m` and `-m` look at the start.  `m` hops and stops.
2. `x` looks.  Now `(2,2)` is the only best centre, and the line to it is perpendicular to the line
   `x q`.  So `x` hops along `x q`, and dies at `-y`.
3. `-m`, whose Look is old, stops at the point opposite to `m`.
Now all is symmetric about the dead `q`, and four non-faulty pairs stay hidden for ever.  The script's
test of the excluded runs is false for `q` and for `y`.  So one wrong centre is enough, once an old Look
has broken the tie.  A later rule must pass this run too.

## What protects the new rule

Let `x`, `y` be a pair on one line through a dead `q`, at different distances from `q`.
* **Every robot off the line is seen by `x`.**  Then the line through `q` has a small error with seen
  partners.  With `MarginStmt` it is trusted (`trusted_of_margin`), no other line is
  (`trusted_unique`), `x` and `y` both hop perpendicular to it, and the ratio of their distances from `q`
  never changes (`perp_hops_keep_ratio`).
* **A robot off the line is hidden from `x`.**  Then `y`, which is slightly out of place, sees a very thin
  triple and makes a very short step.  The hop of `x` keeps an angle to the line, so the two cannot
  become opposite (`oblique_hop_not_opposite`).
Hence the pair that is farthest out of place stays out of place.  That `y` sees such a triple, that a
trusted line is never nearly perpendicular to the line through `q` in the second case, and the
combination for ASYNC runs with old Looks were **hand arguments, not proved**.  They were the content
of `SteerFreeStmtT`, which is refuted (`not_steerFreeStmtT`, `HopSteerFree.lean`): both robots of a
pair can make long hops against their displacement.

The reason for the word *seen*: a centre with seen partners on one line excludes every centre on
another line, hidden partners included (`seen_excludes_possible`, for error 0).

## Open and settled points

* **Margin, PROVED** (`MarginStmt`): `margin` in `HopMargin.lean` proves it with no hypothesis;
  `margin_double` gives 64 small steps instead of the 32 asked.  The numerical hill climb was over
  views of 3 to 11 seen robots in the contract of task 6971 (an earlier draft here said 2 to 9 and
  11); the Lean theorem `margin` holds for every finite view, with no bound on the number of seen
  robots, so the climb is evidence only.
* **SteerFree, REFUTED** (`SteerFreeStmtT`): `not_steerFreeStmtT` in `HopSteerFree.lean` proves
  `¬ SteerFreeStmtT`, and `steered` gives an admitted 11-robot run, for every mantissa and every
  program that agrees with rule T, where a start not symmetric about robot 0 becomes symmetric about
  it.
* **O1, PROVED** (`MantissaExistsStmt`): `mantissa_exists` in `HopSteerFree.lean` proves a mantissa
  exists.  O2 (three robots that all hop) remains open.
* **O4, PROVED for rule T**: `hopDetect_stmtT` in `HopDetect.lean` proves `HopDetectStmtT`, and
  `DetectRun.all_done` gives `2 k + 5` epochs suffice (the `4 k + 16` of `RepairedProgram.lean` was
  a guess for its rule H and remains a guess there).  O3 is replaced by Margin and SteerFree.
* **Spread and whole program, refuted by a run, not in Lean** (#6989): the exact 15-robot run makes
  `HopSpreadStmtT` and `WholeProgramStmtT` false for rule T (coordinator ruling, 24 Dec 2026);
  no Lean theorem states their negation.

## What was tested, and what was not

Simulations with exact positions; the choice of the trusted line is computed in floating point and
over finitely many centres, the clearest direction is rounded, the mantissa is a 60-bit hash.  This is
evidence, not a proof.  **No failure of the new rule was found.**
* The start of `RepairedSteering.lean` and four other affine images, `1001/1000` included, three values of
  `d`: 60 pairs of hops.  The runs above that break rule A, in 12 variants.
* A robot hops between the Looks of `x` and `y`, 7 robots: 6,706 starts.  An earlier version with an
  absolute tolerance instead of the comparison of two errors failed here in 24 of 2,326 starts.
* The steering of task 6917: 18,540 starts at the first hop; at all three hop levels under a symmetric
  schedule about 2,380 starts.  In two of these one pair became symmetric, each time the pair that was
  less out of place, and the goal was reached.
* Real hops of other robots before and between the two Looks, 5 to 15 robots: 69,688 pairs of hops.  The
  pair farthest out of place never became symmetric; the closest case needs 139 times the hop.
* Random ASYNC schedules, 4 to 11 robots: 388 runs, all reach the goal.  Synchronous runs, 3 to 12
  robots: 858 runs, 831 reach the goal, 27 are excluded.
* Two trusted lines never occurred.
* **Not done:** no exhaustive search over schedules, and nothing beyond 15 robots.

## Status

| source | Lean name | status |
|---|---|---|
| own, the new direction and length | `TrustedLine`, `HopDirectionT`, `IsHopT`, `TableT` | DEFINED |
| own, a centre with seen partners excludes all others (error 0) | `seen_excludes_possible` | PROVED |
| own, at most one trusted line | `trusted_unique` | PROVED |
| own, small displacements keep a line trusted | `trusted_of_margin` | PROVED (CONDITIONAL: `MarginStmt`, discharged by `margin` in `HopMargin.lean`; unconditional version `trusted_of_small_error` in `HopMargin.lean`) |
| own, perpendicular hops keep the ratio | `perp_hops_keep_ratio` | PROVED |
| own, an oblique hop against a short step | `oblique_hop_not_opposite` | PROVED |
| own, the rule is equivariant | `tableT_equivariant` | PROVED |
| own, a program exists for every mantissa | `exists_agreesT` | PROVED |
| own, a mantissa exists (O1, `RepairedProgram.lean`) | `MantissaExistsStmt` | PROVED (`mantissa_exists`, `HopSteerFree.lean`) |
| own, the margin | `MarginStmt` | PROVED (`margin`, `HopMargin.lean`; `margin_double` gives 64 small steps) |
| own, no steering, given the margin; every mantissa | `SteerFreeStmtT` | REFUTED (`not_steerFreeStmtT`, `HopSteerFree.lean`; `steered`, `steerFree_fails`) |
| own, no two robots meet; every mantissa | `HopNoCollisionStmtT` | PROVED (`hopNoCollision_stmtT`, `HopNoCollision.lean`) |
| own, everybody ends its hops; every mantissa | `HopDetectStmtT` | PROVED (`hopDetect_stmtT`, `HopDetect.lean`; `DetectRun.all_done` gives `2 k + 5` epochs) |
| own, a robot at its start after hop 0 is faulty; every mantissa | `HopCertifyStmtT` | PROVED (`hopCertify_stmtT`, `HopCertify.lean`) |
| own, mutual visibility in runs without steering; a chosen mantissa | `HopSpreadStmtT` | refuted by a run, not in Lean (#6989, 15 robots; coordinator ruling 24 Dec 2026) |
| own, the whole program | `wholeProgram_of` | PROVED (CONDITIONAL: `HopNoCollisionStmtT`, `HopDetectStmtT`, `HopCertifyStmtT`, `MarginStmt`, `SteerFreeStmtT`, `HopSpreadStmtT`; `SteerFreeStmtT` is refuted and `HopSpreadStmtT` is refuted by a run, not in Lean, so the hypotheses are false) |
| own, the whole program with rule T | `WholeProgramStmtT` | refuted by a run, not in Lean (#6989, 15 robots; coordinator ruling 24 Dec 2026) |
| own, rule A fails | none | NOT STATED; exact simulation only |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram

noncomputable section

open Classical

/-! ## The rule: trusted lines -/

/-- The point opposite to `z` about the centre `p + t (b - p)` on the line through `p` and `b`. -/
def oppAt (p b : P) (t : ℝ) (z : P) : P := (2 : ℝ) • (p + t • (b - p)) - z

/-- Up to the error `ε`, the line from `p` through `b` has a centre **with seen partners**: a point at
`b` or behind `b` such that opposite to every seen robot off the line another robot is seen. -/
def SeenCentre (p : P) (O : HView) (b : P) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ t : ℝ, 1 ≤ t ∧ ∀ z ∈ pts O, cr p b z ≠ 0 →
    ∃ w, w ∈ pts O ∧ w ≠ p ∧ dist w (oppAt p b t z) ≤ ε

/-- The same **with possible partners**: a seen robot, or a point hidden behind a seen robot. -/
def PossCentre (p : P) (O : HView) (b : P) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ t : ℝ, 1 ≤ t ∧ ∀ z ∈ pts O, cr p b z ≠ 0 →
    ∃ w, MayStand p O w ∧ w ≠ p ∧ dist w (oppAt p b t z) ≤ ε

/-- The line from `p` through the seen robot `b` is **trusted**: its error with seen partners is at
most a quarter of the error, with possible partners, of every other line through a seen robot. -/
def TrustedLine (p : P) (O : HView) (b : P) : Prop :=
  b ∈ pts O ∧ b ≠ p ∧ ∃ ε, SeenCentre p O b ε ∧
    ∀ b' ∈ pts O, b' ≠ p → cr p b b' ≠ 0 → ∀ ε', PossCentre p O b' ε' → 4 * ε ≤ ε'

/-- The robot at `p` may take the direction `v`: perpendicular to a trusted line; without one, a
clearest direction.  Where several directions are left the frame decides. -/
def HopDirectionT (p : P) (O : HView) (v : P) : Prop :=
  ‖v‖ = 1 ∧ ((∃ b, TrustedLine p O b ∧ inner ℝ v (b - p) = 0) ∨
    ((¬ ∃ b, TrustedLine p O b) ∧ Clearest p O v))

/-- A step of length `δ` is **small**: for some direction that keeps the angle with sine `σ` to all
seen lines, it is at most `σ / 128` of the distance to every seen robot and of every altitude of
every non-collinear triple of the view. -/
def SmallStepT (p : P) (O : HView) (δ : ℝ) : Prop :=
  ∃ v σ, ClearBy p O v σ ∧ (∀ z ∈ pts O, z ≠ p → 128 * δ ≤ σ * dist p z) ∧
    ∀ a ∈ pts O, ∀ b ∈ pts O, ∀ c ∈ pts O, cr a b c ≠ 0 →
      128 * (δ * dist a b) ≤ σ * |cr a b c|

/-- `δ` is the **length of the hop**: mantissa times least distance, halved as often as needed. -/
def IsHopLengthT (μ : Mantissa) (p : P) (c : HopColour) (O : HView) (δ : ℝ) : Prop :=
  ∃ ρ, IsNear p O ρ ∧ ∃ n : ℕ, δ = (1 / 2 : ℝ) ^ n * (μ.val p c O * ρ) ∧ SmallStepT p O δ ∧
    ∀ m < n, ¬ SmallStepT p O ((1 / 2 : ℝ) ^ m * (μ.val p c O * ρ))

/-- `y` is the target of a **hop** from `p`. -/
def IsHopT (μ : Mantissa) (p : P) (c : HopColour) (O : HView) (y : P) : Prop :=
  ∃ δ v, IsHopLengthT μ p c O δ ∧ HopDirectionT p O v ∧ y = p + δ • v

/-- **The rule** as a condition on the output: `TableH` with the new hop. -/
def TableT (μ : Mantissa) (p : P) (c : HopColour) (O : HView) (out : HopColour × P) : Prop :=
  match c with
  | .off => (HopBlocked p O → out = (.off, p)) ∧
      (¬ HopBlocked p O → out.1 = .move 0 ∧ IsHopT μ p .off O out.2)
  | .move h => out = (.done h, p)
  | .done h =>
      if h2 : (h : ℕ) + 1 < 3 then
        (SeesEarlier (.done h) O → out = (.done h, p)) ∧
          (¬ SeesEarlier (.done h) O →
            out.1 = .move ⟨h + 1, h2⟩ ∧ IsHopT μ p (.done h) O out.2)
      else out = (.done h, p)

/-! ## A centre with seen partners excludes every other centre -/

/-- The coordinate along `b - p` in the basis `b - p`, `b' - p`. -/
def crdA (p b b' z : P) : ℝ := cr p z b' / cr p b b'

/-- The coordinate along `b' - p` in the basis `b - p`, `b' - p`. -/
def crdB (p b b' z : P) : ℝ := cr p b z / cr p b b'

theorem crdA_opp {p b b' : P} (h : cr p b b' ≠ 0) (t : ℝ) (z : P) :
    crdA p b b' (oppAt p b t z) = 2 * t - crdA p b b' z := by
  unfold crdA; field_simp; simp [cr, wedge, oppAt]; ring

theorem crdB_opp {p b b' : P} (h : cr p b b' ≠ 0) (t : ℝ) (z : P) :
    crdB p b b' (oppAt p b t z) = -crdB p b b' z := by
  unfold crdB; field_simp; simp [cr, wedge, oppAt]; ring

theorem crdA_opp' {p b b' : P} (h : cr p b b' ≠ 0) (t : ℝ) (z : P) :
    crdA p b b' (oppAt p b' t z) = -crdA p b b' z := by
  unfold crdA; field_simp; simp [cr, wedge, oppAt]; ring

theorem crdB_opp' {p b b' : P} (h : cr p b b' ≠ 0) (t : ℝ) (z : P) :
    crdB p b b' (oppAt p b' t z) = 2 * t - crdB p b b' z := by
  unfold crdB; field_simp; simp [cr, wedge, oppAt]; ring

theorem crdA_line (p b b' x : P) (l : ℝ) :
    crdA p b b' (p + l • (x - p)) = l * crdA p b b' x := by
  unfold crdA; rw [← mul_div_assoc]; congr 1; simp [cr, wedge]; ring

theorem crdB_line (p b b' x : P) (l : ℝ) :
    crdB p b b' (p + l • (x - p)) = l * crdB p b b' x := by
  unfold crdB; rw [← mul_div_assoc]; congr 1; simp [cr, wedge]; ring

/-- Where a robot may stand, a seen robot stands on the way there. -/
theorem mayStand_scale {p x : P} {O : HView} (h : MayStand p O x) :
    ∃ l : ℝ, 0 < l ∧ p + l • (x - p) ∈ pts O := by
  rcases h with h | ⟨b, hb, -, hs⟩
  · exact ⟨1, one_pos, by simpa using h⟩
  · rw [openSegment_eq_image'] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    exact ⟨l, hl.1, hb⟩

/-- **Key lemma.**  A centre with seen partners on the line `p b` excludes every centre, even with
possible partners only, on any other line `p b'` through a seen robot. -/
theorem seen_excludes_possible {p b b' : P} {O : HView} (hb' : b' ∈ pts O)
    (h : SeenCentre p O b 0) (h' : PossCentre p O b' 0) : cr p b b' = 0 := by
  by_contra hD
  obtain ⟨-, t, ht, hS⟩ := h
  obtain ⟨-, t', ht', hP⟩ := h'
  set α := crdA p b b' with hα
  set β := crdB p b b' with hβ
  -- through both half-turns: from a robot off the first line to a seen robot
  have step : ∀ z ∈ pts O, β z ≠ 0 → 2 * t - α z ≠ 0 →
      ∃ w ∈ pts O, ∃ l : ℝ, 0 < l ∧ α w = l * (α z - 2 * t) ∧ β w = l * (2 * t' + β z) := by
    intro z hz h1 h2
    obtain ⟨w, hw, -, hd⟩ := hS z hz fun h0 => h1 (by simp [hβ, crdB, h0])
    obtain rfl : w = oppAt p b t z := dist_le_zero.1 hd
    have hA : α (oppAt p b t z) = 2 * t - α z := crdA_opp hD t z
    have hB : β (oppAt p b t z) = -β z := crdB_opp hD t z
    obtain ⟨x, hx, -, hd⟩ := hP _ hw fun h0 => h2 (by
      rw [← hA, hα]; unfold crdA; rw [cr_swap, h0]; simp)
    obtain rfl : x = oppAt p b' t' (oppAt p b t z) := dist_le_zero.1 hd
    obtain ⟨l, hl, hm⟩ := mayStand_scale hx
    refine ⟨_, hm, l, hl, ?_, ?_⟩
    · rw [hα, crdA_line, crdA_opp' hD, ← hα, hA]; ring
    · rw [hβ, crdB_line, crdB_opp' hD, ← hβ, hB]; ring
  let S := (pts O).filter fun v => α v < 0 ∧ 0 < α v * t' + β v * t
  have hne : S.Nonempty := by
    have a0 : α b' = 0 := by simp [hα, crdA, cr, wedge]; left; ring
    have b1 : β b' = 1 := by simp [hβ, crdB, hD]
    obtain ⟨w, hw, l, hl, h1, h2⟩ := step b' hb' (by rw [b1]; norm_num) (by rw [a0]; linarith)
    rw [a0] at h1; rw [b1] at h2
    refine ⟨w, Finset.mem_filter.2 ⟨hw, by rw [h1]; nlinarith, ?_⟩⟩
    have : α w * t' + β w * t = l * t := by rw [h1, h2]; ring
    rw [this]; exact mul_pos hl (by linarith)
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun v => β v / -α v) hne
  obtain ⟨hv, ha, hs⟩ := Finset.mem_filter.1 hv
  have hb : 0 < β v := by
    by_contra hc
    nlinarith [mul_neg_of_neg_of_pos ha (by linarith : 0 < t')]
  obtain ⟨w, hw, l, hl, h1, h2⟩ := step v hv hb.ne' (by linarith)
  have hw' : w ∈ S := by
    refine Finset.mem_filter.2 ⟨hw, by rw [h1]; exact mul_neg_of_pos_of_neg hl (by linarith), ?_⟩
    have : α w * t' + β w * t = l * (α v * t' + β v * t) := by rw [h1, h2]; ring
    rw [this]; exact mul_pos hl hs
  have := hmin w hw'
  have e : β w / -α w = (2 * t' + β v) / (2 * t - α v) := by
    rw [h1, h2, show -(l * (α v - 2 * t)) = l * (2 * t - α v) by ring,
      mul_div_mul_left _ _ hl.ne']
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)] at this
  nlinarith

theorem SeenCentre.poss {p b : P} {O : HView} {ε : ℝ} (h : SeenCentre p O b ε) :
    PossCentre p O b ε := by
  obtain ⟨h0, t, ht, h⟩ := h
  refine ⟨h0, t, ht, fun z hz hc => ?_⟩
  obtain ⟨w, hw, h1, h2⟩ := h z hz hc
  exact ⟨w, .inl hw, h1, h2⟩

/-- **There is at most one trusted line.** -/
theorem trusted_unique {p b b' : P} {O : HView} (h : TrustedLine p O b)
    (h' : TrustedLine p O b') : cr p b b' = 0 := by
  by_contra hD
  obtain ⟨hb, hbp, ε, hs, hr⟩ := h
  obtain ⟨hb', hbp', ε', hs', hr'⟩ := h'
  have h1 := hr b' hb' hbp' hD ε' hs'.poss
  have h2 := hr' b hb hbp (by rw [cr_swap]; simpa using hD) ε hs.poss
  have h3 := hs.1
  have h4 := hs'.1
  obtain rfl : ε = 0 := by linarith
  obtain rfl : ε' = 0 := by linarith
  exact hD (seen_excludes_possible hb' hs hs'.poss)

/-! ## What protects the program: the proved parts -/

/-- **Perpendicular hops keep the ratio.**  `x` and `y` stand on one line through `q`, on opposite
sides, at distances in ratio `r`.  If both hop perpendicular to the line and are again on one line
through `q`, the ratio is again `r`.  So they are opposite after the hops only if they were before. -/
theorem perp_hops_keep_ratio {q x y u v : P} {r r' : ℝ} (hx : x ≠ q)
    (hy : y - q = -(r • (x - q))) (hu : inner ℝ u (x - q) = 0) (hv : inner ℝ v (x - q) = 0)
    (h : y + v - q = -(r' • (x + u - q))) : r' = r := by
  have h1 := congrArg (fun z => inner ℝ z (x - q)) h
  have e1 : y + v - q = (y - q) + v := by abel
  have e2 : x + u - q = (x - q) + u := by abel
  simp only [e1, e2, hy, inner_add_left, inner_neg_left, inner_smul_left, hu, hv] at h1
  have h2 : inner ℝ (x - q) (x - q) ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 hx)
  simp only [conj_trivial, add_zero, neg_inj] at h1
  exact (mul_right_cancel₀ h2 h1).symm

/-- **An oblique hop against a partner with a short step.**  `y` is opposite to `x` about `q` up to
the offset `d (x - q)`.  If the direction `u` keeps an angle with sine at least `σ` to the line
through `q`, and the displacement `w` of `y` is shorter than `σ` times the offset, then no stop of `x`
on its hop makes the two opposite. -/
theorem oblique_hop_not_opposite {q x y u w : P} {d σ s : ℝ}
    (hy : y - q = -((1 + d) • (x - q))) (hu : σ * dist q x ≤ |wedge u (x - q)|)
    (hw : ‖w‖ < σ * (|d| * dist q x)) (h1 : ‖u‖ = 1) :
    y + w - q ≠ -(x + s • u - q) := by
  intro h
  have e : w = d • (x - q) - s • u := by
    have e1 : w = (y + w - q) - (y - q) := by abel
    rw [e1, h, hy]; module
  have e2 : wedge u w = d * wedge u (x - q) := by
    rw [e, wedge_sub_right, wedge_smul_right, wedge_smul_right]; simp [wedge]; right; ring
  have h2 := abs_wedge_le u w
  rw [e2, abs_mul, h1, one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left hu (abs_nonneg d)
  nlinarith

/-- **Margin** (PROVED in `HopMargin.lean`, `margin`), for a view that shows the robot's own point: on two different lines the error
with seen partners and the error with possible partners add up to at least 32 small steps.  For error 0
on both lines this is `seen_excludes_possible`. -/
def MarginStmt : Prop :=
  ∀ (p : P) (O : HView) (b b' : P) (ε ε' δ : ℝ), p ∈ pts O → b ∈ pts O → b ≠ p →
    b' ∈ pts O → b' ≠ p → cr p b b' ≠ 0 → SmallStepT p O δ → SeenCentre p O b ε → PossCentre p O b' ε' →
      32 * δ ≤ ε + ε'

/-- With the margin, a line whose seen partners are out of place by at most six small steps (three
hops of each of two robots) is trusted. -/
theorem trusted_of_margin (hM : MarginStmt) {p b : P} {O : HView} {δ : ℝ} (hp : p ∈ pts O)
    (hb : b ∈ pts O) (hbp : b ≠ p) (hδ : SmallStepT p O δ) (h : SeenCentre p O b (6 * δ)) :
    TrustedLine p O b := by
  refine ⟨hb, hbp, _, h, fun b' hb' hbp' hD ε' h' => ?_⟩
  have := hM p O b b' _ ε' δ hp hb hbp hb' hbp' hD hδ h h'
  linarith [h.1]

/-! ## Equivariance -/

/-- `g` is a similarity with factor `s` (reflections included). -/
structure Sim (g : P ≃ᵃ[ℝ] P) (s : ℝ) : Prop where
  pos : 0 < s
  dist : ∀ x y, dist (g x) (g y) = s * dist x y

/-- The view in the other coordinates. -/
def img (g : P ≃ᵃ[ℝ] P) (O : HView) : HView := O.image fun x => (g x.1, x.2)

/-- A direction in the other coordinates. -/
def dirOf (g : P ≃ᵃ[ℝ] P) (s : ℝ) (v : P) : P := s⁻¹ • g.linear v

theorem img_symm (g : P ≃ᵃ[ℝ] P) (O : HView) : img g.symm (img g O) = O := by
  simp [img, Finset.image_image, Function.comp_def]

theorem pts_img (g : P ≃ᵃ[ℝ] P) (O : HView) : pts (img g O) = (pts O).image g := by
  simp [img, pts, Finset.image_image, Function.comp_def]

theorem mem_pts_img {g : P ≃ᵃ[ℝ] P} {O : HView} {z : P} (h : z ∈ pts O) : g z ∈ pts (img g O) := by
  rw [pts_img]; exact Finset.mem_image_of_mem _ h

theorem forall_img {g : P ≃ᵃ[ℝ] P} {O : HView} {Q : P → Prop} (h : ∀ z ∈ pts O, Q (g z)) :
    ∀ z ∈ pts (img g O), Q z := by
  rw [pts_img]; simpa using h

theorem lin_sub (g : P ≃ᵃ[ℝ] P) (x y : P) : g.linear (x - y) = g x - g y := by
  simpa using (g.toAffineMap.linear_apply_vsub x y)

namespace Sim

variable {g : P ≃ᵃ[ℝ] P} {s : ℝ}

theorem symm (h : Sim g s) : Sim g.symm s⁻¹ := by
  refine ⟨inv_pos.2 h.pos, fun x y => ?_⟩
  have := h.dist (g.symm x) (g.symm y)
  rw [g.apply_symm_apply, g.apply_symm_apply] at this
  rw [this, inv_mul_cancel_left₀ h.pos.ne']

theorem norm_lin (h : Sim g s) (u : P) : ‖g.linear u‖ = s * ‖u‖ := by
  have := h.dist u 0
  rwa [dist_eq_norm, dist_eq_norm, ← lin_sub, sub_zero] at this

theorem inner_lin (h : Sim g s) (u v : P) :
    inner ℝ (g.linear u) (g.linear v) = s ^ 2 * inner ℝ u v := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    h.norm_lin, h.norm_lin, h.norm_lin]
  ring

theorem dotc_eq (u v : P) : dotc u v = inner ℝ u v := by
  simp [dotc, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem abs_wedge_lin (h : Sim g s) (u v : P) :
    |wedge (g.linear u) (g.linear v)| = s ^ 2 * |wedge u v| := by
  have h1 := wedge_dot_sq (g.linear u) (g.linear v)
  have h2 := wedge_dot_sq u v
  rw [dotc_eq, h.inner_lin, h.norm_lin, h.norm_lin] at h1
  rw [dotc_eq] at h2
  have h3 : wedge (g.linear u) (g.linear v) ^ 2 = (s ^ 2 * wedge u v) ^ 2 := by
    linear_combination h1 - s ^ 4 * h2
  rw [sq_eq_sq_iff_abs_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s)] at h3
  exact h3

theorem abs_cr (h : Sim g s) (a b c : P) : |cr (g a) (g b) (g c)| = s ^ 2 * |cr a b c| := by
  unfold cr; rw [← lin_sub, ← lin_sub, h.abs_wedge_lin]

theorem cr_ne (h : Sim g s) {a b c : P} (hc : cr (g a) (g b) (g c) ≠ 0) : cr a b c ≠ 0 := by
  intro h0
  have := h.abs_cr a b c
  rw [h0, abs_zero, mul_zero, abs_eq_zero] at this
  exact hc this

theorem map_step (h : Sim g s) (p v : P) (δ : ℝ) :
    g (p + δ • v) = g p + (s * δ) • dirOf g s v := by
  have h1 := lin_sub g (p + δ • v) p
  rw [add_sub_cancel_left, map_smul] at h1
  have h2 : (s * δ) • dirOf g s v = δ • g.linear v := by
    unfold dirOf; rw [smul_smul]; congr 1; field_simp [h.pos.ne']
  rw [h2, h1]; abel

theorem norm_dir (h : Sim g s) {v : P} (hv : ‖v‖ = 1) : ‖dirOf g s v‖ = 1 := by
  unfold dirOf
  rw [norm_smul, h.norm_lin, hv, norm_inv, Real.norm_of_nonneg h.pos.le, mul_one,
    inv_mul_cancel₀ h.pos.ne']

theorem inner_dir (h : Sim g s) (v x y : P) :
    inner ℝ (dirOf g s v) (g x - g y) = s * inner ℝ v (x - y) := by
  unfold dirOf
  rw [← lin_sub, inner_smul_left, h.inner_lin]
  simp only [conj_trivial]
  field_simp [h.pos.ne']

theorem wedge_dir (h : Sim g s) (v x y : P) :
    |wedge (dirOf g s v) (g x - g y)| = s * |wedge v (x - y)| := by
  have e : wedge (dirOf g s v) (g x - g y) = s⁻¹ * wedge (g.linear v) (g.linear (x - y)) := by
    rw [lin_sub]; simp [dirOf, wedge]; ring
  rw [e, abs_mul, h.abs_wedge_lin, abs_of_pos (inv_pos.2 h.pos)]
  field_simp [h.pos.ne']

theorem opp (g : P ≃ᵃ[ℝ] P) (p b : P) (t : ℝ) (z : P) :
    g (oppAt p b t z) = oppAt (g p) (g b) t (g z) := by
  have h0 : ∀ x, g x = g.linear x + g 0 := fun x => by
    have := lin_sub g x 0; rw [sub_zero] at this; rw [this]; abel
  rw [h0 (oppAt p b t z), h0 p, h0 b, h0 z]
  simp only [oppAt, map_sub, map_add, map_smul]
  module

theorem mean_img (g : P ≃ᵃ[ℝ] P) {O : HView} (hO : (pts O).Nonempty) :
    mean (pts (img g O)) = g (mean (pts O)) := by
  have h0 : ∀ x, g x = g.linear x + g 0 := fun x => by
    have := lin_sub g x 0; rw [sub_zero] at this; rw [this]; abel
  have hc : ((pts O).card : ℝ) ≠ 0 := by exact_mod_cast hO.card_ne_zero
  rw [pts_img, mean, mean, Finset.card_image_of_injective _ g.injective,
    Finset.sum_image fun x _ y _ hxy => g.injective hxy, h0 (_ • _), map_smul, map_sum]
  rw [Finset.sum_congr rfl fun x _ => h0 x, Finset.sum_add_distrib, Finset.sum_const, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem mayStand (g : P ≃ᵃ[ℝ] P) {p x : P} {O : HView} (h : MayStand p O x) :
    MayStand (g p) (img g O) (g x) := by
  rcases h with h | ⟨b, hb, hbp, hs⟩
  · exact .inl (mem_pts_img h)
  · refine .inr ⟨g b, mem_pts_img hb, g.injective.ne hbp, ?_⟩
    have := Set.mem_image_of_mem g.toAffineMap hs
    rw [image_openSegment] at this
    exact this

theorem isNear (h : Sim g s) {p : P} {O : HView} {ρ : ℝ} (hn : IsNear p O ρ) :
    IsNear (g p) (img g O) (s * ρ) := by
  obtain ⟨⟨z, hz, hzp, rfl⟩, hm⟩ := hn
  refine ⟨⟨g z, mem_pts_img hz, g.injective.ne hzp, h.dist _ _⟩, forall_img fun w hw hwp => ?_⟩
  rw [h.dist]
  exact mul_le_mul_of_nonneg_left (hm w hw fun e => hwp (by rw [e])) h.pos.le

theorem clearBy (h : Sim g s) {p v : P} {O : HView} {σ : ℝ} (hc : ClearBy p O v σ) :
    ClearBy (g p) (img g O) (dirOf g s v) σ := by
  refine ⟨h.norm_dir hc.1, forall_img fun z hz hzp => ?_⟩
  rw [h.wedge_dir, h.dist]
  have := mul_le_mul_of_nonneg_left (hc.2 z hz fun e => hzp (by rw [e])) h.pos.le
  linarith

theorem smallStep (h : Sim g s) {p : P} {O : HView} {δ : ℝ} (hc : SmallStepT p O δ) :
    SmallStepT (g p) (img g O) (s * δ) := by
  obtain ⟨v, σ, h1, h2, h3⟩ := hc
  refine ⟨_, σ, h.clearBy h1, forall_img fun z hz hzp => ?_,
    forall_img fun a ha => forall_img fun b hb => forall_img fun c hc hn => ?_⟩
  · rw [h.dist]
    have := mul_le_mul_of_nonneg_left (h2 z hz fun e => hzp (by rw [e])) h.pos.le
    linarith
  · rw [h.dist, h.abs_cr]
    have := mul_le_mul_of_nonneg_left (h3 a ha b hb c hc (h.cr_ne hn)) (sq_nonneg s)
    linarith

theorem smallStep_iff (h : Sim g s) {p : P} {O : HView} {δ : ℝ} :
    SmallStepT (g p) (img g O) (s * δ) ↔ SmallStepT p O δ := by
  refine ⟨fun hc => ?_, h.smallStep⟩
  have := h.symm.smallStep hc
  rwa [img_symm, g.symm_apply_apply, inv_mul_cancel_left₀ h.pos.ne'] at this

theorem val_eq (h : Sim g s) (μ : Mantissa) (p : P) (c : HopColour) (O : HView) :
    μ.val (g p) c (img g O) = μ.val p c O :=
  ((μ.eq_iff _ _ _ _ _ _).2 ⟨rfl, g, s, h.pos, h.dist, rfl, rfl⟩).symm

theorem isHopLength (h : Sim g s) {μ : Mantissa} {p : P} {c : HopColour} {O : HView} {δ : ℝ}
    (hc : IsHopLengthT μ p c O δ) : IsHopLengthT μ (g p) c (img g O) (s * δ) := by
  obtain ⟨ρ, h1, n, rfl, h2, h3⟩ := hc
  have e : ∀ m : ℕ, (1 / 2 : ℝ) ^ m * (μ.val (g p) c (img g O) * (s * ρ)) =
      s * ((1 / 2 : ℝ) ^ m * (μ.val p c O * ρ)) := fun m => by rw [h.val_eq]; ring
  refine ⟨_, h.isNear h1, n, (e n).symm, h.smallStep h2, fun m hm hs => h3 m hm ?_⟩
  rw [e] at hs
  exact h.smallStep_iff.1 hs

theorem seenCentre (h : Sim g s) {p b : P} {O : HView} {ε : ℝ} (hc : SeenCentre p O b ε) :
    SeenCentre (g p) (img g O) (g b) (s * ε) := by
  obtain ⟨h0, t, ht, hc⟩ := hc
  refine ⟨mul_nonneg h.pos.le h0, t, ht, forall_img fun z hz hn => ?_⟩
  obtain ⟨w, hw, hwp, hd⟩ := hc z hz (h.cr_ne hn)
  refine ⟨g w, mem_pts_img hw, g.injective.ne hwp, ?_⟩
  rw [← opp, h.dist]
  exact mul_le_mul_of_nonneg_left hd h.pos.le

theorem possCentre (h : Sim g s) {p b : P} {O : HView} {ε : ℝ} (hc : PossCentre p O b ε) :
    PossCentre (g p) (img g O) (g b) (s * ε) := by
  obtain ⟨h0, t, ht, hc⟩ := hc
  refine ⟨mul_nonneg h.pos.le h0, t, ht, forall_img fun z hz hn => ?_⟩
  obtain ⟨w, hw, hwp, hd⟩ := hc z hz (h.cr_ne hn)
  refine ⟨g w, mayStand g hw, g.injective.ne hwp, ?_⟩
  rw [← opp, h.dist]
  exact mul_le_mul_of_nonneg_left hd h.pos.le

theorem trusted (h : Sim g s) {p b : P} {O : HView} (hc : TrustedLine p O b) :
    TrustedLine (g p) (img g O) (g b) := by
  obtain ⟨hb, hbp, ε, h1, h2⟩ := hc
  refine ⟨mem_pts_img hb, g.injective.ne hbp, _, h.seenCentre h1,
    forall_img fun b' hb' hbp' hn ε' hp => ?_⟩
  have h3 := h.symm.possCentre hp
  rw [img_symm, g.symm_apply_apply, g.symm_apply_apply] at h3
  have h4 := h2 b' hb' (fun e => hbp' (by rw [e])) (h.cr_ne hn) _ h3
  have h5 := mul_le_mul_of_nonneg_left h4 h.pos.le
  rw [mul_inv_cancel_left₀ h.pos.ne'] at h5
  linarith

theorem dir_symm (h : Sim g s) (v : P) : dirOf g s (dirOf g.symm s⁻¹ v) = v := by
  unfold dirOf
  rw [map_smul, inv_inv, smul_smul, inv_mul_cancel₀ h.pos.ne', one_smul]
  exact g.linear.apply_symm_apply v

theorem clearest (h : Sim g s) {p v : P} {O : HView} (hO : (pts O).Nonempty)
    (hc : Clearest p O v) : Clearest (g p) (img g O) (dirOf g s v) := by
  obtain ⟨σ, h1, h2, h3⟩ := hc
  have back : ∀ {v' σ'}, ClearBy (g p) (img g O) v' σ' → ClearBy p O (dirOf g.symm s⁻¹ v') σ' := by
    intro v' σ' h'
    have := h.symm.clearBy h'
    rwa [img_symm, g.symm_apply_apply] at this
  refine ⟨σ, h.clearBy h1, fun v' σ' h' => h2 _ _ (back h'), fun v' h' => ?_⟩
  rw [mean_img g hO, ← h.dir_symm v', h.inner_dir, h.inner_dir]
  exact mul_le_mul_of_nonneg_left (h3 _ (back h')) h.pos.le

theorem hopDirection (h : Sim g s) {p v : P} {O : HView} (hO : (pts O).Nonempty)
    (hc : HopDirectionT p O v) : HopDirectionT (g p) (img g O) (dirOf g s v) := by
  refine ⟨h.norm_dir hc.1, ?_⟩
  rcases hc.2 with ⟨b, hb, hi⟩ | ⟨hn, hc⟩
  · exact .inl ⟨g b, h.trusted hb, by rw [h.inner_dir, hi, mul_zero]⟩
  · refine .inr ⟨fun ⟨b, hb⟩ => hn ⟨g.symm b, ?_⟩, h.clearest hO hc⟩
    have := h.symm.trusted hb
    rwa [img_symm, g.symm_apply_apply] at this

/-- **A hop is equivariant** under all similarities, reflections included. -/
theorem isHop (h : Sim g s) {μ : Mantissa} {p y : P} {c : HopColour} {O : HView}
    (hc : IsHopT μ p c O y) : IsHopT μ (g p) c (img g O) (g y) := by
  obtain ⟨δ, v, h1, h2, rfl⟩ := hc
  have hO : (pts O).Nonempty := by
    obtain ⟨ρ, ⟨⟨z, hz, -⟩, -⟩, -⟩ := h1
    exact ⟨z, hz⟩
  exact ⟨_, _, h.isHopLength h1, h.hopDirection hO h2, h.map_step p v δ⟩

theorem blocked (g : P ≃ᵃ[ℝ] P) {p : P} {O : HView} (h : HopBlocked p O) :
    HopBlocked (g p) (img g O) := by
  obtain ⟨a, ha, b, hb, hab, h1, h2, hs⟩ := h
  refine ⟨(g a.1, a.2), Finset.mem_image_of_mem _ ha, (g b.1, b.2), Finset.mem_image_of_mem _ hb,
    g.injective.ne hab, h1, h2, ?_⟩
  have := Set.mem_image_of_mem g.toAffineMap hs
  rw [image_openSegment] at this
  exact this

theorem blocked_iff (g : P ≃ᵃ[ℝ] P) {p : P} {O : HView} :
    HopBlocked (g p) (img g O) ↔ HopBlocked p O := by
  refine ⟨fun h => ?_, blocked g⟩
  have := blocked g.symm h
  rwa [img_symm, g.symm_apply_apply] at this

theorem seesEarlier_iff (g : P ≃ᵃ[ℝ] P) {c : HopColour} {O : HView} :
    SeesEarlier c (img g O) ↔ SeesEarlier c O := by
  simp only [SeesEarlier, img, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨_, ⟨x, hx, rfl⟩, h⟩

theorem table (h : Sim g s) {μ : Mantissa} {p : P} {c : HopColour} {O : HView}
    {out : HopColour × P} (hc : TableT μ p c O out) :
    TableT μ (g p) c (img g O) (out.1, g out.2) := by
  cases c with
  | off =>
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hc.1 ((blocked_iff g).1 hb)]
    · have := hc.2 fun h' => hb ((blocked_iff g).2 h')
      exact ⟨this.1, h.isHop this.2⟩
  | move i =>
    have : out = (.done i, p) := hc
    rw [this]; rfl
  | done i =>
    by_cases h2 : (i : ℕ) + 1 < 3
    · dsimp only [TableT] at hc ⊢
      rw [dite_eq_left h2] at hc ⊢
      refine ⟨fun hb => ?_, fun hb => ?_⟩
      · rw [hc.1 ((seesEarlier_iff g).1 hb)]
      · have := hc.2 fun h' => hb ((seesEarlier_iff g).2 h')
        exact ⟨this.1, h.isHop this.2⟩
    · dsimp only [TableT] at hc ⊢
      rw [dite_eq_right h2] at hc ⊢
      rw [hc]

end Sim

/-- **The rule is equivariant**: in the coordinates of any frame (a similarity, reflections included)
the allowed outputs are the images of the allowed outputs. -/
theorem tableT_equivariant {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) {μ : Mantissa} {p : P}
    {c : HopColour} {O : HView} {out : HopColour × P} :
    TableT μ (g p) c (img g O) (out.1, g out.2) ↔ TableT μ p c O out := by
  refine ⟨fun hc => ?_, h.table⟩
  have := h.symm.table hc
  simpa only [img_symm, g.symm_apply_apply] using this

/-! ## Programs that follow the rule -/

variable {k : ℕ}

/-- The program **agrees with the rule** `TableT`; the reading is that of `AgreesH`. -/
structure AgreesT (μ : Mantissa) (alg : PlaneAlgo axes_mobility_async k)
    (ι : HopColour ≃ Fin alg.c) : Prop where
  init : alg.initLight = ι .off
  rule : ∀ (v : LightView Multiplicity.none (Fin alg.c) k) (c : HopColour),
    v.ownLight = some (ι c) → (v.own, ι c) ∈ v.othersLights →
      (∃ a ∈ v.othersLights, a.1 ≠ v.own) →
      TableT μ v.own c (Finset.image (fun x : P × Fin alg.c => (x.1, ι.symm x.2)) v.othersLights)
        (ι.symm (alg.compute v).2.1, (alg.compute v).2.2)

/-- With another robot in view there is a clearest direction, and its clearance is positive. -/
theorem exists_clearest (p : P) (O : HView) (h : ∃ z ∈ pts O, z ≠ p) :
    (∃ v, Clearest p O v) ∧ ∃ v σ, 0 < σ ∧ ClearBy p O v σ := by
  obtain ⟨z, hz, hzp⟩ := h
  have hne : ((pts O).filter (· ≠ p)).Nonempty := ⟨z, Finset.mem_filter.2 ⟨hz, hzp⟩⟩
  let f : P → ℝ := fun v => ((pts O).filter (· ≠ p)).inf' hne fun z => |wedge v (z - p)| / dist p z
  have hf : Continuous f := by
    refine Continuous.finset_inf'_apply hne fun z _ => ?_
    unfold wedge
    fun_prop
  have hc : ∀ v σ, ClearBy p O v σ ↔ ‖v‖ = 1 ∧ σ ≤ f v := by
    intro v σ
    refine and_congr_right fun _ => ?_
    simp only [f, Finset.le_inf'_iff, Finset.mem_filter, and_imp]
    refine forall₃_congr fun z _ hzp => ?_
    rw [le_div_iff₀ (dist_pos.2 (Ne.symm hzp))]
  constructor
  · have hS : IsCompact (Metric.sphere (0 : P) 1) := isCompact_sphere _ _
    obtain ⟨v₀, hv₀, hm⟩ := hS.exists_isMaxOn
      ⟨EuclideanSpace.single 0 1, by simp⟩ hf.continuousOn
    have hK : IsCompact (Metric.sphere (0 : P) 1 ∩ {v | f v₀ ≤ f v}) :=
      hS.inter_right (isClosed_le continuous_const hf)
    obtain ⟨v, hv, hv'⟩ := hK.exists_isMaxOn (f := fun v => inner ℝ v (mean (pts O) - p))
      ⟨v₀, hv₀, le_refl (f v₀)⟩ (by fun_prop)
    refine ⟨v, f v₀, (hc _ _).2 ⟨by simpa using hv.1, hv.2⟩, fun v' σ' h => ?_, fun v' h => ?_⟩
    · have := (hc _ _).1 h
      exact this.2.trans (hm (by simpa using this.1))
    · have := (hc _ _).1 h
      exact hv' ⟨by simpa using this.1, this.2⟩
  · -- finitely many lines through the origin do not cover the vectors `(1, r)`
    let T : Finset ℝ := (pts O).image fun z => (z - p) 1 / (z - p) 0
    obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset (insert 0 T)
    let u : P := !₂[1, r]
    have hu : ∀ z ∈ pts O, z ≠ p → wedge u (z - p) ≠ 0 := by
      intro z hz hzp h0
      have h1 : (z - p) 1 = r * (z - p) 0 := by
        simp only [wedge, u] at h0; simp at h0 ⊢; linarith
      by_cases h2 : (z - p) 0 = 0
      · apply hzp
        rw [h2, mul_zero] at h1
        rw [← sub_eq_zero]
        ext i; fin_cases i
        · simpa using h2
        · simpa using h1
      · exact hr (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, hz, by
          rw [h1]; field_simp⟩))
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun h0 => by
      have := congrArg (fun x : P => x 0) h0
      simp [u] at this
    let v : P := ‖u‖⁻¹ • u
    have hv : ‖v‖ = 1 := by
      simp only [v]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']
    refine ⟨v, f v, ?_, (hc _ _).2 ⟨hv, le_rfl⟩⟩
    simp only [f]
    rw [Finset.lt_inf'_iff]
    intro z hz
    obtain ⟨hz, hzp⟩ := Finset.mem_filter.1 hz
    have e : wedge v (z - p) = ‖u‖⁻¹ * wedge u (z - p) := by simp [v, wedge]; ring
    refine div_pos (abs_pos.2 ?_) (dist_pos.2 (Ne.symm hzp))
    rw [e]
    exact mul_ne_zero (inv_ne_zero hu0.ne') (hu z hz hzp)

theorem exists_hopLengthT (μ : Mantissa) (p : P) (c : HopColour) (O : HView)
    (h : ∃ z ∈ pts O, z ≠ p) : ∃ δ, IsHopLengthT μ p c O δ := by
  obtain ⟨v, σ, hσ, hv⟩ := (exists_clearest p O h).2
  obtain ⟨z, hz, hzp⟩ := h
  obtain ⟨y, hy, hmin⟩ := ((pts O).filter (· ≠ p)).exists_min_image (dist p)
    ⟨z, Finset.mem_filter.2 ⟨hz, hzp⟩⟩
  rw [Finset.mem_filter] at hy
  have hn : IsNear p O (dist p y) := ⟨⟨y, hy.1, hy.2, rfl⟩, fun z hz hzp =>
    hmin z (Finset.mem_filter.2 ⟨hz, hzp⟩)⟩
  have ht : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (μ.val p c O * dist p y)) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (μ.val p c O * dist p y)
  have key : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ r > 0, ∀ᶠ δ in nhds (0 : ℝ), f δ ≤ r := by
    intro f hf h0 r hr
    have := hf.tendsto 0
    rw [h0] at this
    exact (this.eventually (gt_mem_nhds hr)).mono fun _ h => le_of_lt h
  have hs : ∀ᶠ δ in nhds (0 : ℝ), SmallStepT p O δ := by
    have h1 : ∀ᶠ δ in nhds (0 : ℝ), ∀ z ∈ pts O, z ≠ p → 128 * δ ≤ σ * dist p z := by
      refine (Filter.eventually_all_finset _).2 fun z _ => ?_
      by_cases hz : z = p
      · exact Filter.Eventually.of_forall fun _ h => absurd hz h
      · exact (key (fun δ => 128 * δ) (by fun_prop) (by simp) _
          (mul_pos hσ (dist_pos.2 (Ne.symm hz)))).mono fun _ h _ => h
    have h2 : ∀ᶠ δ in nhds (0 : ℝ), ∀ a ∈ pts O, ∀ b ∈ pts O, ∀ c ∈ pts O, cr a b c ≠ 0 →
        128 * (δ * dist a b) ≤ σ * |cr a b c| := by
      refine (Filter.eventually_all_finset _).2 fun a _ => (Filter.eventually_all_finset _).2
        fun b _ => (Filter.eventually_all_finset _).2 fun c _ => ?_
      by_cases hz : cr a b c = 0
      · exact Filter.Eventually.of_forall fun _ h => absurd hz h
      · exact (key (fun δ => 128 * (δ * dist a b)) (by fun_prop) (by simp) _
          (mul_pos hσ (abs_pos.2 hz))).mono fun _ h _ => h
    exact (h1.and h2).mono fun δ h => ⟨v, σ, hv, h.1, h.2⟩
  have hex := (ht.eventually hs).exists
  exact ⟨_, _, hn, Nat.find hex, rfl, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩

theorem exists_hopT (μ : Mantissa) (p : P) (c : HopColour) (O : HView) (h : ∃ z ∈ pts O, z ≠ p) :
    ∃ y, IsHopT μ p c O y := by
  obtain ⟨δ, hδ⟩ := exists_hopLengthT μ p c O h
  have : ∃ v, HopDirectionT p O v := by
    by_cases hb : ∃ b, TrustedLine p O b
    · obtain ⟨b, hb⟩ := hb
      have hw : b - p ≠ 0 := sub_ne_zero.2 hb.2.1
      let u : P := !₂[-(b - p) 1, (b - p) 0]
      have hu : u ≠ 0 := by
        intro h0
        apply hw
        have h1 := congrArg (fun x : P => x 0) h0
        have h2 := congrArg (fun x : P => x 1) h0
        ext i
        fin_cases i
        · simpa [u] using h2
        · have h3 : -((b - p) 1) = 0 := by simpa [u] using h1
          simpa using neg_eq_zero.1 h3
      refine ⟨‖u‖⁻¹ • u, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)],
        .inl ⟨b, hb, ?_⟩⟩
      rw [inner_smul_left]
      simp [u, PiLp.inner_apply, Fin.sum_univ_two]
      right; ring
    · obtain ⟨v, hv⟩ := (exists_clearest p O h).1
      exact ⟨v, hv.choose_spec.1.1, .inr ⟨hb, hv⟩⟩
  obtain ⟨v, hv⟩ := this
  exact ⟨_, δ, v, hδ, hv, rfl⟩

theorem exists_out (μ : Mantissa) (p : P) (c : HopColour) (O : HView) (h : ∃ z ∈ pts O, z ≠ p) :
    ∃ out, TableT μ p c O out := by
  cases c with
  | off =>
    by_cases hb : HopBlocked p O
    · exact ⟨_, fun _ => rfl, fun h => absurd hb h⟩
    · obtain ⟨y, hy⟩ := exists_hopT μ p .off O h
      exact ⟨(.move 0, y), fun h => absurd h hb, fun _ => ⟨rfl, hy⟩⟩
  | move h => exact ⟨_, rfl⟩
  | done i =>
    by_cases h2 : (i : ℕ) + 1 < 3
    · by_cases hb : SeesEarlier (.done i) O
      · refine ⟨(.done i, p), ?_⟩
        dsimp only [TableT]; rw [dite_eq_left h2]
        exact ⟨fun _ => rfl, fun h => absurd hb h⟩
      · obtain ⟨y, hy⟩ := exists_hopT μ p (.done i) O h
        refine ⟨(.move ⟨i + 1, h2⟩, y), ?_⟩
        dsimp only [TableT]; rw [dite_eq_left h2]
        exact ⟨fun h => absurd h hb, fun _ => ⟨rfl, hy⟩⟩
    · refine ⟨(.done i, p), ?_⟩
      dsimp only [TableT]; rw [dite_eq_right h2]

/-- **For every mantissa and every team size some program agrees with the rule**, so the statements
below are not empty on that account. -/
theorem exists_agreesT (μ : Mantissa) (k : ℕ) :
    ∃ (alg : PlaneAlgo axes_mobility_async k) (ι : HopColour ≃ Fin alg.c), AgreesT μ alg ι := by
  let ι : HopColour ≃ Fin 7 := Fintype.equivFinOfCardEq card_hopColour
  let T (v : LightView Multiplicity.none (Fin 7) k) (x : HopColour × P) : Prop :=
    ∀ c : HopColour, v.ownLight = some (ι c) → (v.own, ι c) ∈ v.othersLights →
      (∃ a ∈ v.othersLights, a.1 ≠ v.own) →
      TableT μ v.own c (Finset.image (fun x : P × Fin 7 => (x.1, ι.symm x.2)) v.othersLights) x
  have hT : ∀ v, ∃ x, T v x := by
    intro v
    by_cases h : ∃ c, v.ownLight = some (ι c) ∧ ∃ a ∈ v.othersLights, a.1 ≠ v.own
    · obtain ⟨c, hc, a, ha, hne⟩ := h
      obtain ⟨x, hx⟩ := exists_out μ v.own c
        (Finset.image (fun x : P × Fin 7 => (x.1, ι.symm x.2)) v.othersLights)
        ⟨a.1, Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨a, ha, rfl⟩, rfl⟩, hne⟩
      refine ⟨x, fun c' hc' _ _ => ?_⟩
      have : c' = c := ι.injective (Option.some.inj (hc'.symm.trans hc))
      exact this ▸ hx
    · exact ⟨(.off, 0), fun c hc _ ha => absurd ⟨c, hc, ha⟩ h⟩
  choose F hF using hT
  refine ⟨{ c := 7, init := fun _ => false, initLight := ι .off,
            compute := fun v => (fun _ => false, ι (F v).1, (F v).2) }, ι, rfl, ?_⟩
  intro v c h1 h2 h3
  have := hF v c h1 h2 h3
  simpa using this

/-! ## The obligations -/

/-- In this run a start that is not symmetric under the half-turn about a robot that is faulty and
never moves is never made symmetric about it. -/
def SteerFreeIn {alg : PlaneAlgo axes_mobility_async k}
    (r : PlaneMobilityRun axes_mobility_async alg) : Prop :=
  ∀ b, NeverMoves r.posAt r.data b → ¬ HalfTurnAbout (r.posAt 0) b →
    ∀ t, ¬ HalfTurnAbout (r.posAt t) b

/-- The property `Q` holds **in all runs for the mantissa `μ`** of the programs that agree with
`TableT`; otherwise as `InAllRuns`. -/
def InAllRunsT (μ : Mantissa)
    (Q : ∀ {k : ℕ} {alg : PlaneAlgo axes_mobility_async k}, (HopColour ≃ Fin alg.c) →
      PlaneMobilityRun axes_mobility_async alg → Prop) : Prop :=
  ∀ (k : ℕ) (alg : PlaneAlgo axes_mobility_async k) (ι : HopColour ≃ Fin alg.c),
    2 ≤ k → AgreesT μ alg ι → ∀ w : PlaneInstance k, Function.Injective w.start →
      ∀ r : PlaneMobilityRun axes_mobility_async alg,
        MobilityAdmitted parts_mobility_async axes_mobility_async
          (PlaneInstance.initialConf axes_mobility_async alg rfl w) r → Q ι r

/-- **NoCollision** (PROVED in `HopNoCollision.lean`, `hopNoCollision_stmtT`), every mantissa. -/
def HopNoCollisionStmtT : Prop := ∀ μ, InAllRunsT μ fun _ r => NoCollisionIn r

/-- **Detect** (PROVED in `HopDetect.lean`, `hopDetect_stmtT`), every mantissa; `DetectRun.all_done` gives `2 k + 5` epochs suffice. -/
def HopDetectStmtT : Prop := ∀ μ, InAllRunsT μ fun ι r => DetectIn ι r

/-- **Certify** (PROVED in `HopCertify.lean`, `hopCertify_stmtT`), every mantissa. -/
def HopCertifyStmtT : Prop := ∀ μ, InAllRunsT μ fun ι r => CertifyIn ι r

/-- **SteerFree**, every mantissa, from the margin (REFUTED in `HopSteerFree.lean`, `not_steerFreeStmtT`). -/
def SteerFreeStmtT : Prop := MarginStmt → ∀ μ, InAllRunsT μ fun _ r => SteerFreeIn r

/-- **Spread**, a chosen mantissa, for the runs without steering (refuted by a run, not in Lean; #6989). -/
def HopSpreadStmtT : Prop := ∃ μ, InAllRunsT μ fun _ r => SteerFreeIn r → SpreadIn r

/-- **The whole program** with the new hop: for one chosen mantissa all properties hold in all
runs (refuted by a run, not in Lean; #6989). -/
def WholeProgramStmtT : Prop :=
  ∃ μ, InAllRunsT μ fun ι r => NoCollisionIn r ∧ DetectIn ι r ∧ CertifyIn ι r ∧ SpreadIn r

/-- **Assembly**: the six named obligations give the whole program (PROVED, conditional; `SteerFreeStmtT` is refuted and `HopSpreadStmtT` is refuted by a run, not in Lean). -/
theorem wholeProgram_of (h1 : HopNoCollisionStmtT) (h2 : HopDetectStmtT) (h3 : HopCertifyStmtT)
    (hM : MarginStmt) (h4 : SteerFreeStmtT) (h5 : HopSpreadStmtT) : WholeProgramStmtT := by
  obtain ⟨μ, h⟩ := h5
  exact ⟨μ, fun k alg ι hk ha w hw r hr => ⟨h1 μ k alg ι hk ha w hw r hr,
    h2 μ k alg ι hk ha w hw r hr, h3 μ k alg ι hk ha w hw r hr,
    h k alg ι hk ha w hw r hr (h4 hM μ k alg ι hk ha w hw r hr)⟩⟩

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop
