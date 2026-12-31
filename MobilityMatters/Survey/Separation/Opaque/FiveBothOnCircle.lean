module

public import MobilityMatters.Survey.Separation.Opaque.FiveFresh
public import MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, both low robots on the semicircle

Hub task #7332 (item 1 of the list in `Opaque/FiveSingleBlind.lean`, #7314), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`,
#7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; stage 3 is on p. 11 and the ends that go
inside belong to Lemma 3, pp. 18-19).  **Items (1) and (2) of the task are proved: which robot moves with both low robots on the semicircle and where it lands,
and at most 8 rounds with a move while the end `e` rests, without exception, so there is no endless run.  Item (3) is proved in part: at most `9 K + 8` rounds if
`e` moves in `K` rounds; a bound on `K` is OPEN.**  No survey row is booked.

`f` is on top: all others are strictly lower and strictly further on the side `o` (`FivePairRoundsTop`).  `e` is the outermost robot of the side `o`; `a` is level
with `e`; `x` and `y` are lower (`FiveSingleBlindBase`).  In the state `FiveSingleBlindBoth` both `x` and `y` are on the semicircle over `a`, `e`.  "A move" is a
move of a robot that is no end.  `f` never moves here.

| source | Lean name | status |
|---|---|---|
| one move in the frame of the robot, both low robots on the semicircle | `FiveBothOnCircleMove`, `fiveBothOnCircle_frame` | PROVED for every `n`, hypotheses: distinct places, level ends in order, only `x` and `y` on their semicircle, both lower than the ends, the robot sees only the ends and `x`, it moves; the choice `χ` is arbitrary |
| **item (1): the move of a low robot in this state** | `fiveBothOnCircle_view` | PROVED, hypotheses: `Chooser χ`, distinct places, `o = 1` or `-1`, `f` on top, `e` the end of the side `o`, frames `1` or `-1`, the five places, both low robots on the semicircle |
| **after a landing on the semicircle nobody but `e` moves any more** | `FiveBothOnCircleStill`, `fiveBothOnCircle_rest` | PROVED, hypotheses: as in the row above for the places before and after the move, only `y` changed its place, it did not see `f`, its move is as in the row above and ends on the semicircle |
| **item (1) for a round of a run: only `y` moves; it lands on the semicircle and all is still, or it goes into the disc from a rational place, with `x` on a rational place too** | `fiveBothOnCircle_move` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top before and after the round, `e` rests in it, the state |
| **item (1): whether the state comes back: a robot moves in it at most twice, and the second time is the last move of all** | `fiveBothOnCircle_twice` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top and `e` rests from the first of these rounds on; that two such moves occur is not claimed |
| **item (2): at most 8 rounds with a move** | `fiveBothOnCircle_count` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top and the end of the side `o` rests in all these rounds; that 8 is reached is not claimed |
| item (2): no endless run | `fiveBothOnCircle_stops` | PROVED, hypotheses: as in the row above for all later rounds |
| **item (3) in part: at most `9 K + 8` rounds with a move** | `FiveBothOnCircleEnd`, `fiveBothOnCircle_ends` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top in all these rounds; `K` is the number of rounds in which `e` moves |
| a bound on `K`; six robots or more | no name | OPEN |
| the other open statements | `Leaves5`, `Wides5`, `Quiet5`, `FlagBack5`, `Lifts5`, `Relays5`, `Answers5` | `FlagBack5` is FALSE (`FiveFlagFive.fiveFlagFive_not`); the others OPEN; not used |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

* Places are taken in units of the radius: the column `u` from the middle, and the depth `v` (`fiveBothOnCircleAt`).  With one colour nobody moves.  Otherwise
  the mover makes one of these moves.  It goes to the first or second grid point of its half, by its rank.  Or both robots are not higher than the first grid
  point, and it lands on the semicircle with `|u| < 2/3`.  Or it dives: both robots are on rational places, and it lands inside the disc, not in the column of `x`.
* The chord lemma (`fiveBothOnCircle_chord`, `fiveBothOnCircle_hide`): if `f` is on the line through the end `a` and a place `p` of the semicircle, and on the
  line through two more places `w`, `q` of it, then the angle of `p` from `a` is larger than the sum of the angles of `w` and `q`.
* After a landing on the semicircle a robot `i` that moves again must be hidden from `f`.  A line has at most two places on a circle, so not both the old and
  the new hiding robot can be the same.  In the other cases the chord lemma holds for the old place of `y`, its new place and `x`; the places of the moves
  above contradict it (`fiveBothOnCircle_other`, `fiveBothOnCircle_first`, `fiveBothOnCircle_second`).
* A dive needs rank 6 (`fiveSingleBlindRank`) and leaves rank 5; every move outside the state lowers the rank.  So there is no second dive with both low robots
  on the semicircle, and any other move in the state is the last one.  With two blind robots at the start one round comes first, then one with a single blind robot,
  then at most six: together 8.
* A round in which `e` moves starts the count again, and a robot that is no end can move in the same round; this gives `9 K + 8`.

## The search before the proof

Scratch programs in Python, about 3.3 CPU-minutes, in the notes of #7332 (not in the repository); 1500 bits, not symbolic.  All 121152 starts were planted, none
is idle: 17570 had a move, 91 had two (a dive, then a move of the other robot), none had three, and none had two moves in a row in the state.  As a control,
1329 of 1329 whole runs with four and five robots ended separated.  This is evidence, no proof, and no theorem uses it.

## What is left, as a flat list

1. Five robots, `f` alone on top: a bound on the number of rounds in which `e` moves.
2. Six robots or more.
3. `Leaves5`: how often an end goes inside, over all pairs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveBothOnCircle

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid (unwarp_warp unwarp_lt warp_bounds side_bend)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveLonely
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveCircleMoves
open MobilityMatters.Survey.Separation.Opaque.FiveManyCircle
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind

noncomputable section

open Classical

/-! ## Places in units of the semicircle -/

section Units

/-- The place `z` over the ends `a`, `b`, in units of the radius: the column, counted from the middle, and the depth under the level of the ends. -/
def fiveBothOnCircleAt (a b z : P) : ℝ × ℝ := ((Program.unit a b z).1, -(Program.unit a b z).2)

/-- The place of the grid point with the number `r` in the plane, if a robot counts four robots on the semicircle and its ends. -/
def fiveBothOnCircleGrid (m r : ℕ) : ℝ × ℝ :=
  (Real.cos (warp (numV 4 m) (r * (numV 4 m).alpha)), Real.sin (warp (numV 4 m) (r * (numV 4 m).alpha)))

/-- The depth is the sine of a rational multiple of `π`. -/
def FiveBothOnCircleRat (z : ℝ × ℝ) : Prop := ∃ r : ℚ, z.2 = Real.sin (r * Real.pi)

/-- **Stage 3**: a robot at `z` goes to a grid point of its own half: to the second one if the other robot, at `w`, is in this half and higher, else to
the first one. -/
def FiveBothOnCirclePack (m : ℕ) (z w x : ℝ × ℝ) : Prop :=
  ∃ (ε : ℝ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧ (z.1 ≠ 0 → 0 < ε * z.1) ∧ ((0 < ε * w.1 ∧ w.2 < z.2) → r = 2) ∧ (¬ (0 < ε * w.1 ∧ w.2 < z.2) → r = 1) ∧
    x = (ε * (fiveBothOnCircleGrid m r).1, (fiveBothOnCircleGrid m r).2)

/-- **All other moves**: both robots are not higher than the first grid point; the robot lands on the semicircle near its lowest point, or it goes into
the disc, and then both robots were on rational places. -/
def FiveBothOnCircleNear (m : ℕ) (z w x : ℝ × ℝ) : Prop :=
  (fiveBothOnCircleGrid m 1).2 ≤ z.2 ∧ (fiveBothOnCircleGrid m 1).2 ≤ w.2 ∧ ((x.1 ^ 2 + x.2 ^ 2 = 1 ∧ |x.1| < 2 / 3) ∨
    (FiveBothOnCircleRat z ∧ FiveBothOnCircleRat w ∧ x.1 ^ 2 + x.2 ^ 2 < 1 ∧ x.1 ≠ w.1))

/-- **One move from `z` to `x` if both low robots are on the semicircle**; the other one is at `w`. -/
def FiveBothOnCircleMove (m : ℕ) (z w x : ℝ × ℝ) : Prop :=
  2 ≤ m ∧ 0 < x.2 ∧ (FiveBothOnCirclePack m z w x ∨ FiveBothOnCircleNear m z w x)

variable {m r : ℕ} {D : View m} {a b z : P} {s : ℝ}

theorem fiveBothOnCircle_cos (hm : 2 ≤ m) {t : ℝ} (h0 : D.alpha / 2 ≤ t) (h1 : t ≤ Real.pi / 2) :
    0 ≤ Real.cos (warp D t) ∧ Real.cos (warp D t) < 2 / 5 := by
  obtain ⟨c0, c1⟩ := warp_low (D := D) (by omega) h0 h1
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have c2 : (4 / 5 : ℝ) / m ≤ 2 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact ⟨c0, by linarith⟩

/-- The two first grid points are near the lowest point, and not in its column. -/
theorem fiveBothOnCircle_grid (hm : 2 ≤ m) (h1 : r = 1 ∨ r = 2) : 0 < (fiveBothOnCircleGrid m r).1 ∧ (fiveBothOnCircleGrid m r).1 < 2 / 5 ∧
    229 / 250 < (fiveBothOnCircleGrid m r).2 ∧ (fiveBothOnCircleGrid m r).1 ^ 2 + (fiveBothOnCircleGrid m r).2 ^ 2 = 1 := by
  have hm0 : 0 < m := by omega
  have hp := Real.pi_pos
  have ha := StageGrid.alpha_pos (D := numV 4 m) hm0
  have hI : (numV 4 m).I = 2 * 4 * m := by unfold View.I; rw [numV_n (by norm_num) hm0]
  have hr : (r : ℝ) + 1 ≤ (numV 4 m).I := by
    have : r + 1 ≤ (numV 4 m).I := by rw [hI]; omega
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by rcases h1 with h | h <;> rw [h] <;> norm_num
  have e := StageGrid.I_alpha (D := numV 4 m) hm0
  have t1 : r * (numV 4 m).alpha < Real.pi / 2 := by nlinarith
  have t0 : 0 < r * (numV 4 m).alpha := by nlinarith
  obtain ⟨w0, w1⟩ := warp_bounds (D := numV 4 m) hm0 t0 t1.le
  have w2 : warp (numV 4 m) (r * (numV 4 m).alpha) < Real.pi / 2 := by
    refine lt_of_le_of_ne w1 fun h => ?_
    have := unwarp_warp (D := numV 4 m) hm0 (r * (numV 4 m).alpha)
    rw [h, unwarp_half hm0] at this
    linarith
  obtain ⟨-, c1⟩ := fiveBothOnCircle_cos (D := numV 4 m) hm (by nlinarith) t1.le
  have c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, w2⟩
  have s0 := Real.sin_pos_of_pos_of_lt_pi w0 (by linarith)
  have sq := Real.sin_sq_add_cos_sq (warp (numV 4 m) (r * (numV 4 m).alpha))
  refine ⟨c0, c1, ?_, by unfold fiveBothOnCircleGrid; linarith⟩
  show 229 / 250 < Real.sin (warp (numV 4 m) (r * (numV 4 m).alpha))
  by_contra h
  push Not at h
  nlinarith

theorem fiveBothOnCircle_warp_num {D' : View m} (h : D.n = D'.n) : warp D = warp D' := by
  funext t; unfold warp; rw [alpha_num h]

/-- A place that is in the chart not higher than the first grid point is so in the plane. -/
theorem fiveBothOnCircle_depth (hm : 0 < m) {v : ℝ × ℝ} (hC : OnC v) (hv : v.2 < 0) (h : (bend (unwarp D) v).2 ≤ -Real.sin D.alpha) :
    Real.sin (warp D D.alpha) ≤ -v.2 := by
  obtain ⟨e, θ, he, h0, h1, rfl⟩ := onC_polar hC hv
  have hp := Real.pi_pos
  rw [bend_polar (unwarp_half hm) he h0 h1] at h
  obtain ⟨k0, k1, -⟩ := unwarp_bounds (D := D) hm h0 h1
  have ha := StageGrid.alpha_pos (D := D) hm
  have hg := StageGrid.grid_ang (D := D) hm (i := 1) (by have := two_le_I (E := D) hm; omega)
  rw [Nat.cast_one, one_mul] at hg
  have e1 : (polar e (unwarp D θ) 1).2 = -Real.sin (unwarp D θ) := by simp [polar]
  have e2 : (polar e θ 1).2 = -Real.sin θ := by simp [polar]
  rw [e1] at h
  have h2 : D.alpha ≤ unwarp D θ := by
    by_contra h2
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hg.2 (not_le.1 h2)
    linarith
  have h3 : warp D D.alpha ≤ θ := by
    by_contra h3
    have := unwarp_lt (D := D) hm (not_le.1 h3)
    rw [unwarp_warp hm] at this
    linarith
  obtain ⟨w0, -⟩ := warp_bounds (D := D) hm ha hg.2
  rw [e2, neg_neg]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 h3

/-- The chart keeps the order of the heights. -/
theorem fiveBothOnCircle_order (hm : 0 < m) {v v' : ℝ × ℝ} (hC : OnC v) (hv : v.2 < 0) (hC' : OnC v') (hv' : v'.2 < 0) :
    (bend (unwarp D) v).2 < (bend (unwarp D) v').2 ↔ v.2 < v'.2 := by
  obtain ⟨e, θ, he, h0, h1, rfl⟩ := onC_polar hC hv
  obtain ⟨e', θ', he', h0', h1', rfl⟩ := onC_polar hC' hv'
  have hp := Real.pi_pos
  rw [bend_polar (unwarp_half hm) he h0 h1, bend_polar (unwarp_half hm) he' h0' h1']
  obtain ⟨k0, k1, -⟩ := unwarp_bounds (D := D) hm h0 h1
  obtain ⟨k0', k1', -⟩ := unwarp_bounds (D := D) hm h0' h1'
  have e2 : ∀ e t : ℝ, (polar e t 1).2 = -Real.sin t := fun e t => by simp [polar]
  have mono : StrictMono (unwarp D) := fun _ _ h => unwarp_lt hm h
  rw [e2, e2, e2, e2, neg_lt_neg_iff, neg_lt_neg_iff, Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith, k1'⟩ ⟨by linarith, k1⟩,
    Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith, h1'⟩ ⟨by linarith, h1⟩, mono.lt_iff_lt]

/-- A long move ends near the lowest point. -/
theorem fiveBothOnCircle_deep (hm : 2 ≤ m) {u : ℝ × ℝ} (hT : Target u) (hu : u.2 ≤ -Real.sin (D.alpha / 2)) : |(bend (warp D) u).1| < 2 / 5 := by
  have hm0 : 0 < m := by omega
  obtain ⟨e, he, q, h0, h1, rfl⟩ := hT
  obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := D) hm0
  have h2 : D.alpha / 2 ≤ q * Real.pi := by
    by_contra h
    have h3 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) a1.le (not_le.1 h)
    have h4 : (polar e (q * Real.pi) 1).2 = -Real.sin (q * Real.pi) := by simp [polar]
    rw [h4] at hu; linarith
  obtain ⟨c0, c1⟩ := fiveBothOnCircle_cos hm h2 h1
  rw [bend_polar (warp_half hm0) he h0 h1]
  have e1 : (polar e (warp D (q * Real.pi)) 1).1 = e * Real.cos (warp D (q * Real.pi)) := by simp [polar]
  rw [e1, abs_mul, abs_of_nonneg c0]
  rcases he with h | h <;> rw [h] <;> norm_num <;> exact c1

/-- A leader or a robot on a grid point is not higher than the first grid point. -/
theorem fiveBothOnCircle_grid_low (hm : 0 < m) {v : ℝ × ℝ} (h : D.Arc v ∨ 0 < D.idx v) : v.2 ≤ -Real.sin D.alpha := by
  have hp := Real.pi_pos
  have ha := StageGrid.alpha_pos (D := D) hm
  have key : ∀ t : ℝ, 1 ≤ t → t * D.alpha ≤ Real.pi / 2 → -Real.sin (t * D.alpha) ≤ -Real.sin D.alpha := fun t h1 h2 =>
    neg_le_neg (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 (by nlinarith))
  rcases h with h | h
  · have hI : (2 : ℝ) ≤ D.I := by exact_mod_cast two_le_I (E := D) hm
    have e := StageGrid.I_alpha (D := D) hm
    exact h.2.le.trans (key _ (by linarith) (by nlinarith))
  · obtain ⟨h1, h2⟩ := StageGrid.idx_spec h
    rw [h2]
    exact key _ (by exact_mod_cast h) (StageGrid.grid_ang (D := D) hm h1.le).2

/-- A target of the protocol is a rational place in the plane. -/
theorem fiveBothOnCircle_rat (hm : 0 < m) (h : Target (bend (unwarp D) (Program.unit a b z))) : FiveBothOnCircleRat (fiveBothOnCircleAt a b z) := by
  obtain ⟨⟨e, -, q, -, -, h1⟩, -⟩ := target_bend (D := D) hm h
  rw [bend_back hm] at h1
  refine ⟨q, ?_⟩
  show -(Program.unit a b z).2 = _
  rw [h1]; simp [polar]

theorem fiveBothOnCircle_circ (hab : a 0 ≠ b 0) : (fiveBothOnCircleAt a b z).1 ^ 2 + (fiveBothOnCircleAt a b z).2 ^ 2 = 1 ↔ OnCirc a b z := by
  have hR : radius a b ≠ 0 := by unfold radius; exact div_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 hab.symm)) two_ne_zero
  have hR2 : radius a b ^ 2 ≠ 0 := pow_ne_zero 2 hR
  unfold fiveBothOnCircleAt Program.unit OnCirc
  simp only
  rw [neg_sq, div_pow, div_pow, ← add_div, div_eq_iff hR2, one_mul]

theorem fiveBothOnCircle_pos (hab : a 0 ≠ b 0) : 0 < radius a b := by
  unfold radius; exact div_pos (abs_pos.2 (sub_ne_zero.2 hab.symm)) two_pos

theorem fiveBothOnCircle_low (hab : a 0 ≠ b 0) : 0 < (fiveBothOnCircleAt a b z).2 ↔ z 1 < a 1 := by
  have hR := fiveBothOnCircle_pos hab
  unfold fiveBothOnCircleAt Program.unit
  simp only
  rw [neg_pos, div_lt_iff₀ hR, zero_mul, sub_neg]

theorem fiveBothOnCircle_swap (hl : a 1 = b 1) : fiveBothOnCircleAt b a z = fiveBothOnCircleAt a b z := by
  have h1 : midX b a = midX a b := by unfold midX; ring
  have h2 : radius b a = radius a b := by unfold radius; rw [abs_sub_comm]
  unfold fiveBothOnCircleAt Program.unit; rw [h1, h2, hl]

theorem fiveBothOnCircle_at_flip (hs : s = 1 ∨ s = -1) : fiveBothOnCircleAt (Program.flip s a) (Program.flip s b) (Program.flip s z) =
    (s * (fiveBothOnCircleAt a b z).1, (fiveBothOnCircleAt a b z).2) := by
  have s1 : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hm : midX (Program.flip s a) (Program.flip s b) = s * midX a b := by unfold midX; rw [flip_zero', flip_zero']; ring
  have hr : radius (Program.flip s a) (Program.flip s b) = radius a b := by
    unfold radius; rw [flip_zero', flip_zero', ← mul_sub, abs_mul, s1, one_mul]
  unfold fiveBothOnCircleAt Program.unit
  simp only [hm, hr, flip_zero', flip_one']
  refine Prod.ext ?_ rfl
  show (s * z 0 - s * midX a b) / radius a b = s * ((z 0 - midX a b) / radius a b)
  ring

/-- The kind of a move does not depend on the sign of the frame. -/
theorem fiveBothOnCircle_flip {z w x : ℝ × ℝ} (hs : s = 1 ∨ s = -1) (M : FiveBothOnCircleMove m z w x) :
    FiveBothOnCircleMove m (s * z.1, z.2) (s * w.1, w.2) (s * x.1, x.2) := by
  have s0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have s1 : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have s2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have e : ∀ ε t : ℝ, s * ε * (s * t) = ε * t := fun ε t => by linear_combination ε * t * s2
  obtain ⟨hm, h0, h⟩ := M
  refine ⟨hm, h0, ?_⟩
  rcases h with ⟨ε, r, h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨s * ε, r, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hs with h | h <;> rcases h1 with h' | h' <;> rw [h, h'] <;> norm_num
    · intro h; simp only at h ⊢; rw [e]; exact h2 fun h' => h (by rw [h', mul_zero])
    · simp only; rw [e]; exact h3
    · simp only; rw [e]; exact h4
    · rw [h5]; refine Prod.ext ?_ rfl; simp only; ring
  · refine Or.inr ⟨h1, h2, ?_⟩
    simp only [mul_pow, abs_mul, s1, one_mul]
    rw [show s ^ 2 = 1 by rw [sq, s2], one_mul]
    exact h3.imp id fun ⟨k1, k2, k3, k4⟩ => ⟨k1, k2, k3, fun h => k4 (mul_left_cancel₀ s0 h)⟩

end Units

/-! ## The sum of the angles

Coordinates in units of the radius: the end `a` is at `(-1, 0)`, and depths are positive. -/

section Angles

/-- **The chord lemma.**  `f` is on the ray from `p` through the end `a`, and on the ray from `q` through `w`.  In angles from `a` along the semicircle:
the angle of `p` is larger than the sum of those of `w` and `q`. -/
theorem fiveBothOnCircle_chord {up vp uw vw uq vq l k F0 F1 : ℝ} (cp : up ^ 2 + vp ^ 2 = 1) (cw : uw ^ 2 + vw ^ 2 = 1) (cq : uq ^ 2 + vq ^ 2 = 1)
    (vp0 : 0 < vp) (vw0 : 0 < vw) (vq0 : 0 < vq) (l0 : 0 < l) (k0 : 0 < k) (e0 : F0 = -1 - l * (1 + up)) (e1 : F1 = -l * vp)
    (g0 : F0 = uw + k * (uw - uq)) (g1 : F1 = vw + k * (vw - vq)) : vp * (vq + vw) < -(uq + uw) * (1 + up) := by
  have up1 : 0 < 1 + up := by nlinarith
  have uw1 : 0 < 1 + uw := by nlinarith
  have uq1 : 0 < 1 + uq := by nlinarith
  have hd : k * (uq - uw) = 1 + uw + l * (1 + up) := by linarith
  have hδ : k * (vq - vw) = vw + l * vp := by linarith
  have d0 : 0 < uq - uw := by
    have : 0 < k * (uq - uw) := by rw [hd]; positivity
    exact (mul_pos_iff_of_pos_left k0).1 this
  have S0 : 0 < vq + vw := by linarith
  have h1 : (vq + vw) * (vw * (uq - uw) - (vq - vw) * (1 + uw)) = (uq - uw) * (vw * vq + (1 + uw) * (1 + uq)) := by
    linear_combination (-(1 + uw)) * cq + ((1 + uw) + (uq - uw)) * cw
  have h2 : 0 < vw * (uq - uw) - (vq - vw) * (1 + uw) := by
    have : 0 < (vq + vw) * (vw * (uq - uw) - (vq - vw) * (1 + uw)) := by rw [h1]; positivity
    exact (mul_pos_iff_of_pos_left S0).1 this
  have h3 : 0 < l * (vw * (1 + up) - vp * (1 + uw)) := by
    have := mul_pos k0 h2
    have e : k * (vw * (uq - uw) - (vq - vw) * (1 + uw)) = vw * (k * (uq - uw)) - k * (vq - vw) * (1 + uw) := by ring
    rw [e, hd, hδ] at this
    linarith
  have h4 := (mul_pos_iff_of_pos_left l0).1 h3
  have h5 : 0 < (vq - vw) * (1 + up) - (uq - uw) * vp := by
    have e : k * ((vq - vw) * (1 + up) - (uq - uw) * vp) = vw * (1 + up) - vp * (1 + uw) := by
      have : k * ((vq - vw) * (1 + up) - (uq - uw) * vp) = k * (vq - vw) * (1 + up) - k * (uq - uw) * vp := by ring
      rw [this, hd, hδ]; ring
    exact (mul_pos_iff_of_pos_left k0).1 (by rw [e]; exact h4)
  have h6 : (vq + vw) * ((vq - vw) * (1 + up) - (uq - uw) * vp) = (uq - uw) * (-(uq + uw) * (1 + up) - vp * (vq + vw)) := by
    linear_combination (1 + up) * cq - (1 + up) * cw
  have h7 := mul_pos S0 h5
  rw [h6] at h7
  linarith [(mul_pos_iff_of_pos_left d0).1 h7]

/-- A bound that the chord lemma excludes. -/
theorem fiveBothOnCircle_gap {s t v r A T V R : ℝ} (hs : -A < s) (t0 : 0 ≤ t) (hT : t ≤ T) (A0 : 0 ≤ A) (V0 : 0 ≤ V) (hv : V ≤ v) (R0 : 0 ≤ R) (hr : R ≤ r)
    (h : A * T ≤ V * R) : ¬ v * r < -s * t := fun h' => by
  have h1 : 0 ≤ (A + s) * t := mul_nonneg (by linarith) t0
  have h2 : A * t ≤ A * T := mul_le_mul_of_nonneg_left hT A0
  have h3 : V * R ≤ v * r := mul_le_mul hv hr R0 (V0.trans hv)
  linarith

theorem fiveBothOnCircle_abs {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) (hv : 229 / 250 < v) : -(201 / 500) < u ∧ u < 201 / 500 := by
  constructor <;> nlinarith

variable {m : ℕ} {z0 z1 z2 w : ℝ × ℝ}

/-- The robot stays in the left half, and `p` is its old place. -/
theorem fiveBothOnCircle_left {u0 v0 u1 v1 uw vw : ℝ} (c0 : u0 ^ 2 + v0 ^ 2 = 1) (p0 : 0 < v0) (h0 : u0 ≤ 0) (h1 : 229 / 250 < v1) (hw : 229 / 250 < vw)
    (c1 : u1 ^ 2 + v1 ^ 2 = 1) (cw : uw ^ 2 + vw ^ 2 = 1) : ¬ v0 * (v1 + vw) < -(u1 + uw) * (1 + u0) := fun h => by
  obtain ⟨a1, -⟩ := fiveBothOnCircle_abs c1 h1
  obtain ⟨a2, -⟩ := fiveBothOnCircle_abs cw hw
  have t0 : 0 < 1 + u0 := by nlinarith
  have k : 1 + u0 ≤ v0 := by nlinarith
  have k1 : 0 ≤ (201 / 250 + (u1 + uw)) * (1 + u0) := mul_nonneg (by linarith) t0.le
  nlinarith

/-- **After a move that keeps both robots on the semicircle, the other robot does not come behind the robot that moved.** -/
theorem fiveBothOnCircle_other (M : FiveBothOnCircleMove m z0 w z1) (c0 : z0.1 ^ 2 + z0.2 ^ 2 = 1) (c1 : z1.1 ^ 2 + z1.2 ^ 2 = 1)
    (cw : w.1 ^ 2 + w.2 ^ 2 = 1) (p0 : 0 < z0.2) (hw : z1.2 < w.2) : ¬ z0.2 * (z1.2 + w.2) < -(z1.1 + w.1) * (1 + z0.1) := fun C => by
  obtain ⟨hm, p1, h⟩ := M
  rcases h with ⟨ε, r, h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  · have hr : r = 1 ∨ r = 2 := by by_cases h : 0 < ε * w.1 ∧ w.2 < z0.2; exacts [Or.inr (h3 h), Or.inl (h4 h)]
    obtain ⟨g0, g1, g2, -⟩ := fiveBothOnCircle_grid hm hr
    have e1 : z1.1 = ε * (fiveBothOnCircleGrid m r).1 := by rw [h5]
    have e2 : z1.2 = (fiveBothOnCircleGrid m r).2 := by rw [h5]
    rw [← e2] at g2
    rcases h1 with rfl | rfl
    · have u0 : 0 ≤ z0.1 := by
        by_cases h : z0.1 = 0
        · exact h.ge
        · linarith [h2 h]
      have u1 : 0 < z1.1 := by rw [e1]; linarith
      have : 0 < -(z1.1 + w.1) * (1 + z0.1) := lt_trans (mul_pos p0 (by linarith)) C
      have : 0 < -(z1.1 + w.1) := (mul_pos_iff_of_pos_right (by linarith)).1 this
      nlinarith
    · have u0 : z0.1 ≤ 0 := by
        by_cases h : z0.1 = 0
        · exact h.le
        · linarith [h2 h]
      exact fiveBothOnCircle_left c0 p0 u0 g2 (g2.trans hw) c1 cw C
  · obtain ⟨-, -, g2, -⟩ := fiveBothOnCircle_grid hm (Or.inl rfl)
    rcases h3 with ⟨-, h3⟩ | ⟨-, -, h3, -⟩
    swap
    · linarith
    obtain ⟨a1, a2⟩ := abs_lt.1 h3
    obtain ⟨b1, b2⟩ := fiveBothOnCircle_abs c0 (g2.trans_le h1)
    obtain ⟨d1, d2⟩ := fiveBothOnCircle_abs cw (g2.trans_le h2)
    have v1 : 149 / 200 < z1.2 := by nlinarith
    exact fiveBothOnCircle_gap (A := 201 / 500 + 2 / 3) (T := 701 / 500) (V := 229 / 250) (R := 149 / 200 + 229 / 250) (by linarith) (by linarith)
      (by linarith) (by norm_num) (by norm_num) (g2.trans_le h1).le (by norm_num) (by linarith) (by norm_num) C

/-- **The robot does not move again, first case**: the end hid `f` before the move, the other robot hides it now. -/
theorem fiveBothOnCircle_first (M : FiveBothOnCircleMove m z0 w z1) (M' : FiveBothOnCircleMove m z1 w z2) (hne : z2 ≠ z1)
    (c0 : z0.1 ^ 2 + z0.2 ^ 2 = 1) (c1 : z1.1 ^ 2 + z1.2 ^ 2 = 1) (cw : w.1 ^ 2 + w.2 ^ 2 = 1) (p0 : 0 < z0.2) (pw : 0 < w.2) (hw : w.2 < z1.2) :
    ¬ z0.2 * (z1.2 + w.2) < -(z1.1 + w.1) * (1 + z0.1) := fun C => by
  obtain ⟨hm, p1, h⟩ := M
  have t0 : 0 < 1 + z0.1 := by nlinarith
  rcases h with ⟨ε, r, h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  swap
  · obtain ⟨-, -, g2, -⟩ := fiveBothOnCircle_grid hm (Or.inl rfl)
    rcases h3 with ⟨-, h3⟩ | ⟨-, -, h3, -⟩
    swap
    · linarith
    obtain ⟨a1, a2⟩ := abs_lt.1 h3
    obtain ⟨b1, b2⟩ := fiveBothOnCircle_abs c0 (g2.trans_le h1)
    obtain ⟨d1, d2⟩ := fiveBothOnCircle_abs cw (g2.trans_le h2)
    have v1 : 149 / 200 < z1.2 := by nlinarith
    exact fiveBothOnCircle_gap (A := 201 / 500 + 2 / 3) (T := 701 / 500) (V := 229 / 250) (R := 149 / 200 + 229 / 250) (by linarith) (by linarith)
      (by linarith) (by norm_num) (by norm_num) (g2.trans_le h1).le (by norm_num) (by linarith) (by norm_num) C
  have hr : r = 1 ∨ r = 2 := by by_cases h : 0 < ε * w.1 ∧ w.2 < z0.2; exacts [Or.inr (h3 h), Or.inl (h4 h)]
  obtain ⟨g0, g1, g2, -⟩ := fiveBothOnCircle_grid hm hr
  have e1 : z1.1 = ε * (fiveBothOnCircleGrid m r).1 := by rw [h5]
  have e2 : z1.2 = (fiveBothOnCircleGrid m r).2 := by rw [h5]
  have g3 := g2
  rw [← e2] at g3
  -- on the right side the other robot is on the left side
  have right : ε = 1 → w.1 < -z1.1 ∧ 0 < z1.1 := fun h => by
    subst h
    have u0 : 0 ≤ z0.1 := by
      by_cases h : z0.1 = 0
      · exact h.ge
      · linarith [h2 h]
    have u1 : 0 < z1.1 := by rw [e1]; linarith
    have : 0 < -(z1.1 + w.1) * (1 + z0.1) := lt_trans (mul_pos p0 (by linarith)) C
    have : 0 < -(z1.1 + w.1) := (mul_pos_iff_of_pos_right (by linarith)).1 this
    exact ⟨by linarith, u1⟩
  have left : ε = -1 → z0.1 ≤ 0 := fun h => by
    subst h
    by_cases h : z0.1 = 0
    · exact h.le
    · linarith [h2 h]
  obtain ⟨-, -, h'⟩ := M'
  rcases h' with ⟨ε', r', k1, k2, k3, k4, k5⟩ | ⟨-, k2, -⟩
  · have ee : ε' = ε := by
      have := k2 (by rw [e1]; rcases h1 with h | h <;> rw [h] <;> [skip; skip] <;> intro h' <;> linarith)
      rw [e1] at this
      rcases h1 with rfl | rfl <;> rcases k1 with rfl | rfl <;> first | rfl | (exfalso; linarith)
    subst ee
    by_cases c : 0 < ε' * w.1 ∧ w.2 < z0.2
    · exact hne (by rw [k5, h5, k3 ⟨c.1, hw⟩, h3 c])
    by_cases c' : 0 < ε' * w.1
    swap
    · exact hne (by rw [k5, h5, k4 fun h => c' h.1, h4 c])
    have hv : z0.2 ≤ w.2 := by by_contra h; exact c ⟨c', not_le.1 h⟩
    rcases h1 with h1 | h1
    · obtain ⟨q1, q2⟩ := right h1
      rw [h1] at c'; linarith
    · have u0 := left h1
      rw [h1] at c' e1
      have uw : z0.1 ≤ w.1 := by nlinarith
      have k : 1 + z0.1 ≤ z0.2 := by nlinarith
      have q1 : 0 ≤ (2 / 5 - z0.1 + (z1.1 + w.1)) * (1 + z0.1) := mul_nonneg (by linarith) t0.le
      have q2 : z0.2 * (229 / 250 + z0.2) ≤ z0.2 * (z1.2 + w.2) := mul_le_mul_of_nonneg_left (by linarith) p0.le
      nlinarith
  · obtain ⟨-, -, g4, -⟩ := fiveBothOnCircle_grid hm (Or.inl rfl)
    rcases h1 with h1 | h1
    · obtain ⟨q1, q2⟩ := right h1
      have hc : ¬ (0 < ε * w.1 ∧ w.2 < z0.2) := fun h => by rw [h1] at h; linarith [h.1]
      rw [e2, h4 hc] at hw
      linarith
    · exact fiveBothOnCircle_left c0 p0 (left h1) g3 (g4.trans_le k2) c1 cw C

/-- **The robot does not move again, second case**: the other robot hid `f` before the move, the end hides it now. -/
theorem fiveBothOnCircle_second (M : FiveBothOnCircleMove m z0 w z1) (M' : FiveBothOnCircleMove m z1 w z2) (hne : z2 ≠ z1)
    (c0 : z0.1 ^ 2 + z0.2 ^ 2 = 1) (c1 : z1.1 ^ 2 + z1.2 ^ 2 = 1) (cw : w.1 ^ 2 + w.2 ^ 2 = 1) (hw : w.2 < z0.2) :
    ¬ z1.2 * (z0.2 + w.2) < -(z0.1 + w.1) * (1 + z1.1) := fun C => by
  obtain ⟨hm, p1, h⟩ := M
  have deep : 229 / 250 < w.2 → |z1.1| < 2 / 3 → False := fun h1 h3 => by
    obtain ⟨a1, a2⟩ := abs_lt.1 h3
    obtain ⟨b1, b2⟩ := fiveBothOnCircle_abs c0 (h1.trans hw)
    obtain ⟨d1, d2⟩ := fiveBothOnCircle_abs cw h1
    have v1 : 149 / 200 < z1.2 := by nlinarith
    exact fiveBothOnCircle_gap (A := 201 / 250) (T := 5 / 3) (V := 149 / 200) (R := 229 / 125) (by linarith) (by linarith)
      (by linarith) (by norm_num) (by norm_num) v1.le (by norm_num) (by linarith) (by norm_num) C
  rcases h with ⟨ε, r, h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  swap
  · obtain ⟨-, -, g2, -⟩ := fiveBothOnCircle_grid hm (Or.inl rfl)
    rcases h3 with ⟨-, h3⟩ | ⟨-, -, h3, -⟩
    · exact deep (g2.trans_le h2) h3
    · linarith
  have hr : r = 1 ∨ r = 2 := by by_cases h : 0 < ε * w.1 ∧ w.2 < z0.2; exacts [Or.inr (h3 h), Or.inl (h4 h)]
  obtain ⟨g0, g1, g2, -⟩ := fiveBothOnCircle_grid hm hr
  have e1 : z1.1 = ε * (fiveBothOnCircleGrid m r).1 := by rw [h5]
  have e2 : z1.2 = (fiveBothOnCircleGrid m r).2 := by rw [h5]
  have d1 : |z1.1| < 2 / 3 := by
    rw [e1, abs_lt]; rcases h1 with h | h <;> rw [h] <;> constructor <;> linarith
  obtain ⟨-, -, h'⟩ := M'
  rcases h' with ⟨ε', r', k1, k2, k3, k4, k5⟩ | ⟨-, k2, -⟩
  · have ee : ε' = ε := by
      have := k2 (by rw [e1]; rcases h1 with h | h <;> rw [h] <;> [skip; skip] <;> intro h' <;> linarith)
      rw [e1] at this
      rcases h1 with rfl | rfl <;> rcases k1 with rfl | rfl <;> first | rfl | (exfalso; linarith)
    subst ee
    by_cases c : 0 < ε' * w.1
    swap
    · exact hne (by rw [k5, h5, k4 fun h => c h.1, h4 fun h => c h.1])
    by_cases c' : w.2 < z1.2
    · exact hne (by rw [k5, h5, k3 ⟨c, c'⟩, h3 ⟨c, hw⟩])
    · exact deep (by linarith) d1
  · obtain ⟨-, -, g4, -⟩ := fiveBothOnCircle_grid hm (Or.inl rfl)
    exact deep (g4.trans_le k2) d1

end Angles

/-! ## One move, in the frame of the robot -/

section Frame

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b x y : Fin n} {χ : Choice}

theorem fiveBothOnCircle_side {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (v : ℝ × ℝ) : side v = ε ↔ 0 < ε * v.1 := by
  unfold side
  rcases hε with rfl | rfl <;> split_ifs with h1 h2 <;> constructor <;> intro h <;> linarith

/-- `act3` gives a small shift only to a robot on the signalling arc whose way to its grid point is not free. -/
theorem fiveBothOnCircle_project {E : View m} {g : Prop} (h : act3 E g = .project) : E.pack = .stay ∧ E.Arc E.me := by
  have hp : E.pack ≠ .project := by unfold View.pack; split_ifs <;> simp
  have hl : lead3 E ≠ .project := by unfold lead3 leadTwo3 leadOne3; split_ifs <;> simp
  have hf : follow3 E g ≠ .project := by unfold follow3; split_ifs <;> simp
  have hu : unled3 E g ≠ .project := by unfold unled3 goIn3; split_ifs <;> simp
  unfold act3 at h
  split_ifs at h with c1 c2 c3 c4 c5 c6 <;> first
    | exact absurd h hp
    | exact absurd h hl
    | exact absurd h hf
    | exact absurd h hu
    | exact ⟨by tauto, by tauto⟩

/-- What `y` sees and how its view reads, when it sees the level ends `a`, `b` and the robot `x`, and `x` and `y` are on the semicircle. -/
structure FiveBothOnCircleFacts (m : ℕ) (q : Config n) (col : Fin n → Fin m) (a b x y : Fin n) : Prop where
  hm : 0 < m
  hab : q a 0 < q b 0
  xy : x ≠ y
  lx : q x 1 < q a 1
  ly : q y 1 < q a 1
  Cx : OnCirc (q a) (q b) (q x)
  Cy : OnCirc (q a) (q b) (q y)
  ya : y ≠ a
  yb : y ≠ b
  mx : x ∈ Bod q a b
  my : y ∈ Bod q a b
  only : ∀ j ∈ Bod q a b, j = x ∨ j = y
  ha : q a ∈ ((globalView col q y).image Prod.fst)
  hb : q b ∈ ((globalView col q y).image Prod.fst)
  hx : q x ∈ ((globalView col q y).image Prod.fst)
  hz : q y ∉ ((globalView col q y).image Prod.fst)
  hD : (viewAt (q a) (q b) (q y) (globalView col q y)).n = (numV 4 m).n
  hE : (cv q col a b y).n = (numV 4 m).n
  H : Reads (cv q col a b y) (fun j => cp (numV 4 m) (q a) (q b) (q j)) col (Bod q a b) a b y
  low : ∀ j ∈ Bod q a b, OnC (cp (numV 4 m) (q a) (q b) (q j)) ∧ (cp (numV 4 m) (q a) (q b) (q j)).2 < 0
  ulow : ∀ j ∈ Bod q a b, OnC (Program.unit (q a) (q b) (q j)) ∧ (Program.unit (q a) (q b) (q j)).2 < 0
  hcard : (Bod q a b).card < (cv q col a b y).I
  ea : (cv q col a b y).alpha = (numV 4 m).alpha
  depth : ∀ j ∈ Bod q a b, (cp (numV 4 m) (q a) (q b) (q j)).2 ≤ -Real.sin (cv q col a b y).alpha →
    (fiveBothOnCircleGrid m 1).2 ≤ (fiveBothOnCircleAt (q a) (q b) (q j)).2

theorem fiveBothOnCircle_facts (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (hB : Bod q a b = {x, y})
    (xy : x ≠ y) (lx : q x 1 < q a 1) (ly : q y 1 < q a 1) (si : ∀ i, i ≠ y → SeesOpaque q y i → i = a ∨ i = b ∨ i = x) :
    FiveBothOnCircleFacts m q col a b x y := by
  have hm : 0 < m := Fin.pos (col y)
  have hR := radius_pos' hab
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  have mx : x ∈ Bod q a b := by rw [hB]; simp
  have my : y ∈ Bod q a b := by rw [hB]; simp
  obtain ⟨xa, xb, Cx⟩ := mem_bod.1 mx
  obtain ⟨ya, yb, Cy⟩ := mem_bod.1 my
  have only : ∀ j ∈ Bod q a b, j = x ∨ j = y := fun j hj => by rw [hB] at hj; simpa using hj
  have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by rcases only j hj with h | h <;> rw [h] <;> assumption
  have sc : ∀ j, j ≠ y → SeesOpaque q y j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
    rcases si j h1 h2 with h | h | h <;> rw [h] <;> assumption
  have mem : ∀ j, j ≠ y → OnCirc (q a) (q b) (q j) → q j ∈ (globalView col q y).image Prod.fst := fun j h1 h2 =>
    mem_vis.2 ⟨j, h1, long_sees_circ hq Cy sc h2 h1, rfl⟩
  have ha := mem a ya.symm ca
  have hb := mem b yb.symm cb
  have hx := mem x xy Cx
  have hz := own_not (col := col) (i := y) hq
  have hN : Num q m a b = numV 4 m := by unfold Num; rw [hB, Finset.card_pair xy]
  have hD : (viewAt (q a) (q b) (q y) (globalView col q y)).n = (numV 4 m).n := by rw [view_num hm hq hl hab Cy sc, hN]
  have hE : (cv q col a b y).n = (numV 4 m).n := (chart_n hm).trans hD
  have H := reads_cv (col := col) hm hq hl hab my sc hlow
  rw [hN] at H
  have low : ∀ j ∈ Bod q a b, OnC (cp (numV 4 m) (q a) (q b) (q j)) ∧ (cp (numV 4 m) (q a) (q b) (q j)).2 < 0 := fun j hj =>
    cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)
  have ulow : ∀ j ∈ Bod q a b, OnC (Program.unit (q a) (q b) (q j)) ∧ (Program.unit (q a) (q b) (q j)).2 < 0 := fun j hj =>
    ⟨(unit_onC hab).2 (mem_bod.1 hj).2.2, (unit_neg hab).2 (hlow j hj)⟩
  have hcard : (Bod q a b).card < (cv q col a b y).I := by
    rw [hB, Finset.card_pair xy]; unfold View.I; rw [hE, numV_n (by norm_num) hm]; omega
  have eα : (cv q col a b y).alpha = (numV 4 m).alpha := alpha_num hE
  have g1 : (fiveBothOnCircleGrid m 1).2 = Real.sin (warp (numV 4 m) (numV 4 m).alpha) := by
    unfold fiveBothOnCircleGrid; rw [Nat.cast_one, one_mul]
  -- the depth of a robot that is low in the chart
  have depth : ∀ j ∈ Bod q a b, (cp (numV 4 m) (q a) (q b) (q j)).2 ≤ -Real.sin (cv q col a b y).alpha →
      (fiveBothOnCircleGrid m 1).2 ≤ (fiveBothOnCircleAt (q a) (q b) (q j)).2 := fun j hj h => by
    rw [g1]; rw [eα] at h
    exact fiveBothOnCircle_depth hm (ulow j hj).1 (ulow j hj).2 h
  exact ⟨hm, hab, xy, lx, ly, Cx, Cy, ya, yb, mx, my, only, ha, hb, hx, hz, hD, hE, H, low, ulow, hcard, eα, depth⟩

/-- With the two level ends and robots of the semicircle in sight the rule is the one of `act3`, and with a palette of one colour nobody moves. -/
theorem fiveBothOnCircle_rule (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (hB : Bod q a b = {x, y})
    (xy : x ≠ y) (lx : q x 1 < q a 1) (ly : q y 1 < q a 1) (si : ∀ i, i ≠ y → SeesOpaque q y i → i = a ∨ i = b ∨ i = x)
    (hne : midRule5By χ (q a) (q b) (q y) (globalView col q y) ((globalView col q y).image Prod.fst) ≠ q y) : 2 ≤ m ∧
    midRule5By χ (q a) (q b) (q y) (globalView col q y) ((globalView col q y).image Prod.fst) =
      perform3 (viewAt (q a) (q b) (q y) (globalView col q y)) (q a) (q b) (q y) ((globalView col q y).image Prod.fst) (act3 (cv q col a b y) (Apart3 (viewAt (q a) (q b) (q y) (globalView col q y)))) := by
  have hm : 0 < m := Fin.pos (col y)
  have hR := radius_pos' hab
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  have mx : x ∈ Bod q a b := by rw [hB]; simp
  have my : y ∈ Bod q a b := by rw [hB]; simp
  obtain ⟨xa, xb, Cx⟩ := mem_bod.1 mx
  obtain ⟨ya, yb, Cy⟩ := mem_bod.1 my
  have only : ∀ j ∈ Bod q a b, j = x ∨ j = y := fun j hj => by rw [hB] at hj; simpa using hj
  have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by rcases only j hj with h | h <;> rw [h] <;> assumption
  have sc : ∀ j, j ≠ y → SeesOpaque q y j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
    rcases si j h1 h2 with h | h | h <;> rw [h] <;> assumption
  have mem : ∀ j, j ≠ y → OnCirc (q a) (q b) (q j) → q j ∈ (globalView col q y).image Prod.fst := fun j h1 h2 =>
    mem_vis.2 ⟨j, h1, long_sees_circ hq Cy sc h2 h1, rfl⟩
  have ha := mem a ya.symm ca
  have hb := mem b yb.symm cb
  have hx := mem x xy Cx
  have hz := own_not (col := col) (i := y) hq
  have inv : ∀ v ∈ (globalView col q y).image Prod.fst, v = q a ∨ v = q b ∨ v = q x := fun v hv => by
    obtain ⟨j, h1, h2, rfl⟩ := mem_vis.1 hv
    rcases si j h1 h2 with h | h | h <;> rw [h] <;> simp
  have nA : ¬ ∃ v, Above (q a) (q b) ((globalView col q y).image Prod.fst) v := by
    rintro ⟨v, h1, h2, h3, h4⟩
    rcases inv v h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · rw [h] at h4; linarith
  have nL : ∀ v, ¬ Loose (q a) (q b) ((globalView col q y).image Prod.fst) v := by
    rintro v ⟨h1, h2, h3, h4, h5⟩
    rcases inv v h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · rw [h] at h5; exact h5 Cx
  have hrule : midRule5By χ (q a) (q b) (q y) (globalView col q y) ((globalView col q y).image Prod.fst) =
      perform3 (viewAt (q a) (q b) (q y) (globalView col q y)) (q a) (q b) (q y) ((globalView col q y).image Prod.fst)
        (act3 (cv q col a b y) (Apart3 (viewAt (q a) (q b) (q y) (globalView col q y)))) := by
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right ly.ne, ite_eq_right (not_or.2 ⟨not_lt.2 ly.le, nA⟩), ite_eq_left Cy]
    unfold circleRule5By
    rw [ite_eq_left (Or.inl nL)]; rfl
  refine ⟨?_, hrule⟩
  rw [hrule] at hne
  by_contra h
  refine hne ?_
  have hk := k_le (cv q col a b y)
  unfold act3
  rw [ite_eq_left (show (cv q col a b y).k ≤ 1 by omega)]; rfl

/-- A long move. -/
theorem fiveBothOnCircle_go (F : FiveBothOnCircleFacts m q col a b x y) (h2m : 2 ≤ m) {u : ℝ × ℝ}
    (h : act3 (cv q col a b y) (Apart3 (viewAt (q a) (q b) (q y) (globalView col q y))) = (.go u))
    (hne : perform3 (viewAt (q a) (q b) (q y) (globalView col q y)) (q a) (q b) (q y) ((globalView col q y).image Prod.fst) (.go u) ≠ q y) :
    FiveBothOnCircleMove m (fiveBothOnCircleAt (q a) (q b) (q y)) (fiveBothOnCircleAt (q a) (q b) (q x))
      (fiveBothOnCircleAt (q a) (q b) (perform3 (viewAt (q a) (q b) (q y) (globalView col q y)) (q a) (q b) (q y) ((globalView col q y).image Prod.fst) (.go u))) := by
  obtain ⟨hm, hab, xy, lx, ly, Cx, Cy, ya, yb, mx, my, only, ha, hb, hx, hz, hD, hE, H, low, ulow, hcard, eα, depth⟩ := F
  have hR := radius_pos' hab
  have hab' : q a 0 ≠ q b 0 := hab.ne
  have circ : ∀ {v}, OnCirc (q a) (q b) v → (fiveBothOnCircleAt (q a) (q b) v).1 ^ 2 + (fiveBothOnCircleAt (q a) (q b) v).2 ^ 2 = 1 := fun h =>
    (fiveBothOnCircle_circ hab').2 h
  have stays : u ≠ cp (numV 4 m) (q a) (q b) (q y) := fun e => by
    refine hne ?_
    have e' : bend (warp (viewAt (q a) (q b) (q y) (globalView col q y))) u = Program.unit (q a) (q b) (q y) := by
      rw [e, ← cp_num hD]; exact bend_back hm _
    show Program.perform (q a) (q b) (q y) ((globalView col q y).image Prod.fst) (.go (bend (warp (viewAt (q a) (q b) (q y) (globalView col q y))) u)) = q y
    rw [e']
    refine P_ext ?_ ?_
    · show midX (q a) (q b) + radius (q a) (q b) * ((q y 0 - midX (q a) (q b)) / radius (q a) (q b)) = q y 0
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']; ring
    · show q a 1 + radius (q a) (q b) * ((q y 1 - q a 1) / radius (q a) (q b)) = q y 1
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']; ring
  have hd := (FiveDistinct.act_deep H hm (fun j hj => (low j hj).2) hcard h).resolve_left stays
  obtain ⟨hT, -, hP⟩ := (H.act_prot hm (fun j hj => (low j hj).2) hcard h).resolve_left stays
  obtain ⟨k1, k2, -, k4⟩ := go_spec (D := viewAt (q a) (q b) (q y) (globalView col q y)) (z := q y) hm ((globalView col q y).image Prod.fst) hab hT
  generalize perform3 (viewAt (q a) (q b) (q y) (globalView col q y)) (q a) (q b) (q y) ((globalView col q y).image Prod.fst) (.go u) = X at k1 k2 k4 ⊢
  have eX : Program.unit (q a) (q b) X = bend (warp (numV 4 m)) u := by
    rw [← k4, cp_num hD]; exact (bend_back hm _).symm
  rw [eα] at hd
  have dX : |(fiveBothOnCircleAt (q a) (q b) X).1| < 2 / 5 := by
    show |(Program.unit (q a) (q b) X).1| < _
    rw [eX]; exact fiveBothOnCircle_deep h2m hT hd
  refine ⟨h2m, (fiveBothOnCircle_low hab').2 k2, ?_⟩
  have near : GridB (cv q col a b y) (fun j => cp (numV 4 m) (q a) (q b) (q j)) (Bod q a b) →
      FiveBothOnCircleNear m (fiveBothOnCircleAt (q a) (q b) (q y)) (fiveBothOnCircleAt (q a) (q b) (q x)) (fiveBothOnCircleAt (q a) (q b) X) :=
    fun hG => ⟨depth y my (fiveBothOnCircle_grid_low hm (hG.2 y my)), depth x mx (fiveBothOnCircle_grid_low hm (hG.2 x mx)),
      Or.inl ⟨circ k1, by linarith⟩⟩
  rcases hP with ⟨-, hs⟩ | ⟨-, -, -, e, he, hs, hu⟩ | ⟨-, -, hG, -⟩ | ⟨-, -, hG, -⟩ | ⟨-, -, hG, -⟩ | ⟨-, -, hG, -⟩ | ⟨-, -, hG, -⟩
  · rcases hs with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h ya
    · exact absurd h yb
  swap; · exact Or.inr (near hG)
  swap; · exact Or.inr (near hG)
  swap; · exact Or.inr (near hG)
  swap; · exact Or.inr (near hG)
  swap; · exact Or.inr (near hG)
  left
  have sb : ∀ j ∈ Bod q a b, side (cp (numV 4 m) (q a) (q b) (q j)) = side (Program.unit (q a) (q b) (q j)) := fun j hj => side_bend hm (ulow j hj)
  have cond : (side (cp (numV 4 m) (q a) (q b) (q x)) = e ∧ (cp (numV 4 m) (q a) (q b) (q y)).2 < (cp (numV 4 m) (q a) (q b) (q x)).2) ↔
      (0 < e * (fiveBothOnCircleAt (q a) (q b) (q x)).1 ∧ (fiveBothOnCircleAt (q a) (q b) (q x)).2 < (fiveBothOnCircleAt (q a) (q b) (q y)).2) := by
    rw [sb x mx, fiveBothOnCircle_side he]
    refine and_congr Iff.rfl ?_
    unfold cp
    rw [fiveBothOnCircle_order hm (ulow y my).1 (ulow y my).2 (ulow x mx).1 (ulow x mx).2]
    exact neg_lt_neg_iff.symm
  have rk1 : (0 < e * (fiveBothOnCircleAt (q a) (q b) (q x)).1 ∧ (fiveBothOnCircleAt (q a) (q b) (q x)).2 < (fiveBothOnCircleAt (q a) (q b) (q y)).2) →
      Rk (Bod q a b) (fun j => side (cp (numV 4 m) (q a) (q b) (q j))) (fun j => (cp (numV 4 m) (q a) (q b) (q j)).2) e y = 2 := fun h => by
    have : (Bod q a b).filter (fun j => side (cp (numV 4 m) (q a) (q b) (q j)) = e ∧
        (cp (numV 4 m) (q a) (q b) (q y)).2 < (cp (numV 4 m) (q a) (q b) (q j)).2) = {x} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact (only j h1).resolve_right fun e => lt_irrefl _ (e ▸ h3)
      · rintro rfl; exact ⟨mx, cond.2 h⟩
    unfold Rk; rw [this, Finset.card_singleton]
  have rk2 : ¬ (0 < e * (fiveBothOnCircleAt (q a) (q b) (q x)).1 ∧ (fiveBothOnCircleAt (q a) (q b) (q x)).2 < (fiveBothOnCircleAt (q a) (q b) (q y)).2) →
      Rk (Bod q a b) (fun j => side (cp (numV 4 m) (q a) (q b) (q j))) (fun j => (cp (numV 4 m) (q a) (q b) (q j)).2) e y = 1 := fun h => by
    have : (Bod q a b).filter (fun j => side (cp (numV 4 m) (q a) (q b) (q j)) = e ∧
        (cp (numV 4 m) (q a) (q b) (q y)).2 < (cp (numV 4 m) (q a) (q b) (q j)).2) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun j hj h' => ?_
      rcases only j hj with rfl | rfl
      · exact h (cond.1 h')
      · exact lt_irrefl _ h'.2
    unfold Rk; rw [this, Finset.card_empty]
  refine ⟨e, _, he, fun h => ?_, rk1, rk2, ?_⟩
  · rw [sb y my] at hs
    have h' : (Program.unit (q a) (q b) (q y)).1 ≠ 0 := h
    rcases hs with hs | hs
    · exact (fiveBothOnCircle_side he _).1 hs
    · rcases InnerPoint.side_pm h' with h'' | h'' <;> rw [h''] at hs <;> norm_num at hs
  · generalize hr : Rk (Bod q a b) (fun j => side (cp (numV 4 m) (q a) (q b) (q j))) (fun j => (cp (numV 4 m) (q a) (q b) (q j)).2) e y = r at rk1 rk2 hu ⊢
    have hr' : r = 1 ∨ r = 2 := by
      by_cases h : 0 < e * (fiveBothOnCircleAt (q a) (q b) (q x)).1 ∧ (fiveBothOnCircleAt (q a) (q b) (q x)).2 < (fiveBothOnCircleAt (q a) (q b) (q y)).2
      exacts [Or.inr (rk1 h), Or.inl (rk2 h)]
    have hI : r ≤ (numV 4 m).I := by unfold View.I; rw [numV_n (by norm_num) hm]; omega
    have ha := StageGrid.alpha_pos (D := numV 4 m) hm
    have hr0 : (0 : ℝ) < r := by rcases hr' with h | h <;> rw [h] <;> norm_num
    have e1 : u = polar e (r * (numV 4 m).alpha) 1 := by rw [hu, StageGrid.grid_num hE]; rfl
    show ((Program.unit (q a) (q b) X).1, -(Program.unit (q a) (q b) X).2) = _
    rw [eX, e1, bend_polar (warp_half hm) he (mul_pos hr0 ha) (StageGrid.grid_ang hm hI).2]
    simp [polar, fiveBothOnCircleGrid]

/-- If the way of `y` to its grid point is not free, then `x` is on the signalling arc or below it. -/
theorem fiveBothOnCircle_packed (F : FiveBothOnCircleFacts m q col a b x y) (c1 : (cv q col a b y).pack = .stay) (c2 : (cv q col a b y).Arc (cv q col a b y).me) :
    (cp (numV 4 m) (q a) (q b) (q x)).2 ≤ -Real.sin (cv q col a b y).alpha := by
  obtain ⟨hm, hab, xy, lx, ly, Cx, Cy, ya, yb, mx, my, only, ha, hb, hx, hz, hD, hE, H, low, ulow, hcard, eα, depth⟩ := F
  have hI : 2 ≤ (cv q col a b y).I := two_le_I hm
  unfold View.pack at c1
  split_ifs at c1 with d
  obtain ⟨w, hw, -, d2⟩ := d
  obtain ⟨j, hj, jy, rfl⟩ := (H.mem _).1 (Finset.mem_filter.1 hw).1
  have hjx := (only j hj).resolve_right jy
  rw [hjx] at d2
  have hc : ((cv q col a b y).half.filter fun o => (cv q col a b y).me.2 < o.1.2).card ≤ 1 := by
    refine Finset.card_le_one.2 fun o ho o' ho' => ?_
    have key : ∀ o ∈ (cv q col a b y).half.filter fun o => (cv q col a b y).me.2 < o.1.2, o = (cp (numV 4 m) (q a) (q b) (q x), col x) := fun o ho => by
      obtain ⟨i, hi, iy, rfl⟩ := (H.mem _).1 (Finset.mem_filter.1 (Finset.mem_filter.1 ho).1).1
      rw [(only i hi).resolve_right iy]
    rw [key o ho, key o' ho']
  refine d2.trans (max_le ?_ (fiveBothOnCircle_grid_low hm (Or.inl c2)))
  unfold View.packPt
  rw [grid_snd]
  have ha := StageGrid.alpha_pos (D := cv q col a b y) hm
  generalize ((cv q col a b y).half.filter fun o => (cv q col a b y).me.2 < o.1.2).card = k at hc ⊢
  have hk : (0 : ℝ) ≤ k * (cv q col a b y).alpha := mul_nonneg (Nat.cast_nonneg k) ha.le
  refine neg_le_neg (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (StageGrid.grid_ang hm (by omega)).2 ?_)
  push_cast; linarith

/-- A small shift. -/
theorem fiveBothOnCircle_shift (F : FiveBothOnCircleFacts m q col a b x y) (h2m : 2 ≤ m)
    (h : act3 (cv q col a b y) (Apart3 (viewAt (q a) (q b) (q y) (globalView col q y))) = .project) :
    FiveBothOnCircleMove m (fiveBothOnCircleAt (q a) (q b) (q y)) (fiveBothOnCircleAt (q a) (q b) (q x))
      (fiveBothOnCircleAt (q a) (q b) (perform3 (viewAt (q a) (q b) (q y) (globalView col q y)) (q a) (q b) (q y) ((globalView col q y).image Prod.fst) .project)) := by
  have F' := F
  obtain ⟨hm, hab, xy, lx, ly, Cx, Cy, ya, yb, mx, my, only, ha, hb, hx, hz, hD, hE, H, low, ulow, hcard, eα, depth⟩ := F
  have hR := radius_pos' hab
  have hab' : q a 0 ≠ q b 0 := hab.ne
  have circ : ∀ {v}, OnCirc (q a) (q b) v → (fiveBothOnCircleAt (q a) (q b) v).1 ^ 2 + (fiveBothOnCircleAt (q a) (q b) v).2 ^ 2 = 1 := fun h =>
    (fiveBothOnCircle_circ hab').2 h
  obtain ⟨c1, c2⟩ := fiveBothOnCircle_project h
  have hne0 : q x 0 ≠ q y 0 := fun e => by
    refine hz ?_
    rw [← P_ext e ?_]; exact hx
    unfold OnCirc at Cx Cy
    rw [e] at Cx
    nlinarith
  have hdx := fiveBothOnCircle_packed F' c1 c2
  have dx := depth x mx hdx
  have dy := depth y my (by rw [← show (cv q col a b y).me = cp (numV 4 m) (q a) (q b) (q y) from H.me]; exact fiveBothOnCircle_grid_low hm (Or.inl c2))
  obtain ⟨g0, g1, g2, g3⟩ := fiveBothOnCircle_grid h2m (r := 1) (Or.inl rfl)
  have mid : ∀ {v}, OnCirc (q a) (q b) v → (fiveBothOnCircleGrid m 1).2 ≤ (fiveBothOnCircleAt (q a) (q b) v).2 →
      -(2 / 5) < (fiveBothOnCircleAt (q a) (q b) v).1 ∧ (fiveBothOnCircleAt (q a) (q b) v).1 < 2 / 5 := fun h h' => by
    have := circ h
    exact abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num))
  obtain ⟨x1, x2⟩ := mid Cx dx
  obtain ⟨y1, y2⟩ := mid Cy dy
  obtain ⟨-, -, k3, -⟩ := slide_short hab ha hb hz Cy ly
  have k5 := horiz_le hx hne0
  have hs : OnCirc (q a) (q b) (slide (q a) (q b) (q y) ((globalView col q y).image Prod.fst)) ∧
      slide (q a) (q b) (q y) ((globalView col q y).image Prod.fst) 1 < q a 1 := by
    obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := (globalView col q y).image Prod.fst) (z := q y)
      fun w => lower (q a) (q b) (q y 0 + away (q a) (q b) (q y) * w.1 * slideStep (q a) (q b) (q y) ((globalView col q y).image Prod.fst))
    unfold slide; rw [e]
    exact FourRise.slide_place hab ha hb hz Cy ly w0 w1
  change FiveBothOnCircleMove m _ _ (fiveBothOnCircleAt (q a) (q b) (slide (q a) (q b) (q y) ((globalView col q y).image Prod.fst)))
  generalize slide (q a) (q b) (q y) ((globalView col q y).image Prod.fst) = X at k3 hs ⊢
  refine ⟨h2m, (fiveBothOnCircle_low hab').2 hs.2, Or.inr ⟨dy, dx, Or.inl ⟨circ hs.1, ?_⟩⟩⟩
  have e0 : ∀ v : P, v 0 = midX (q a) (q b) + radius (q a) (q b) * (fiveBothOnCircleAt (q a) (q b) v).1 := fun v => by
    show v 0 = midX (q a) (q b) + radius (q a) (q b) * ((v 0 - midX (q a) (q b)) / radius (q a) (q b))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']; ring
  have k6 : |X 0 - q y 0| < |q x 0 - q y 0| / 3 := by linarith
  rw [e0 X, e0 (q x), e0 (q y), add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hR,
    mul_div_assoc] at k6
  have k7 := lt_of_mul_lt_mul_left k6 hR.le
  have k8 : |(fiveBothOnCircleAt (q a) (q b) (q x)).1 - (fiveBothOnCircleAt (q a) (q b) (q y)).1| < 4 / 5 := abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨k9, k10⟩ := abs_lt.1 k7
  -- the way is less than a third of the distance, and both are near the middle
  rw [abs_lt]
  rcases abs_cases ((fiveBothOnCircleAt (q a) (q b) (q x)).1 - (fiveBothOnCircleAt (q a) (q b) (q y)).1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at k9 k10 <;>
    constructor <;> linarith

/-- A dive. -/
theorem fiveBothOnCircle_jump (F : FiveBothOnCircleFacts m q col a b x y) (h2m : 2 ≤ m) {r : ℝ}
    (h : act3 (cv q col a b y) (Apart3 (viewAt (q a) (q b) (q y) (globalView col q y))) = (.jump r)) :
    FiveBothOnCircleMove m (fiveBothOnCircleAt (q a) (q b) (q y)) (fiveBothOnCircleAt (q a) (q b) (q x))
      (fiveBothOnCircleAt (q a) (q b) (perform3 (viewAt (q a) (q b) (q y) (globalView col q y)) (q a) (q b) (q y) ((globalView col q y).image Prod.fst) (.jump r))) := by
  obtain ⟨hm, hab, xy, lx, ly, Cx, Cy, ya, yb, mx, my, only, ha, hb, hx, hz, hD, hE, H, low, ulow, hcard, eα, depth⟩ := F
  have hR := radius_pos' hab
  have hab' : q a 0 ≠ q b 0 := hab.ne
  have circ : ∀ {v}, OnCirc (q a) (q b) v → (fiveBothOnCircleAt (q a) (q b) v).1 ^ 2 + (fiveBothOnCircleAt (q a) (q b) v).2 ^ 2 = 1 := fun h =>
    (fiveBothOnCircle_circ hab').2 h
  obtain ⟨hL, hU, hr⟩ := act3_jump h
  obtain ⟨r0, r1, r2⟩ := dive_strip hm hab (globalView col q y) hL hU
  have hr' : r = ((cv q col a b y).sect ((cv q col a b y).idx (cv q col a b y).me) : ℝ) / (cv q col a b y).k := hr
  change 0 < ((cv q col a b y).sect ((cv q col a b y).idx (cv q col a b y).me) : ℝ) / (cv q col a b y).k at r0
  change _ < ((cv q col a b y).sect ((cv q col a b y).idx (cv q col a b y).me) : ℝ) / (cv q col a b y).k * _ at r2
  have rl : r < 1 := by
    have hk := hU.2
    have hk0 : (0 : ℝ) < (cv q col a b y).k := by exact_mod_cast (Nat.zero_le _).trans_lt hk
    rw [hr', div_lt_one hk0]; exact_mod_cast hk
  rw [← hr'] at r0 r2
  have hG := H.gridOK.1 hL.1.1
  have rat : ∀ j ∈ Bod q a b, Target (cp (numV 4 m) (q a) (q b) (q j)) → FiveBothOnCircleRat (fiveBothOnCircleAt (q a) (q b) (q j)) := fun j _ h =>
    fiveBothOnCircle_rat hm h
  have ty : Target (cp (numV 4 m) (q a) (q b) (q y)) := by
    refine FiveFresh.target_idx (E := cv q col a b y) hm (low y my).1 ((hG.2 y my).resolve_left fun h => hU.1.2 ?_)
    rw [H.me]; exact h
  have tx : Target (cp (numV 4 m) (q a) (q b) (q x)) := by
    rcases hG.2 x mx with hA | hA
    · have ho := H.mem_arcs.2 ⟨x, mx, xy, hA, rfl⟩
      have h1 := hL.2.2.2
      rw [ite_eq_left (Or.inr ⟨_, ho⟩)] at h1
      exact FiveFresh.target_codes (E := cv q col a b y) hm (low x mx).1 (h1.2.2.1 _ ho).1
    · exact FiveFresh.target_idx (E := cv q col a b y) hm (low x mx).1 hA
  obtain ⟨k1, -⟩ := fiveSingleBlind_dive (S := (globalView col q y).image Prod.fst) hm hab ha hb Cy ly r0 rl.le r2
  obtain ⟨k3, k4⟩ := dive_column hm hab ha hb Cy ly r
  rw [horiz_insert] at k4
  have kc := fiveSingleBlind_col hx k3 k4
  have k5 : (dive m (q a) (q b) (q y) ((globalView col q y).image Prod.fst) r 0 - midX (q a) (q b)) ^ 2 +
      (dive m (q a) (q b) (q y) ((globalView col q y).image Prod.fst) r 1 - q a 1) ^ 2 < radius (q a) (q b) ^ 2 := by
    have e1 : dive m (q a) (q b) (q y) ((globalView col q y).image Prod.fst) r 1 = q a 1 -
        √((r * radius (q a) (q b)) ^ 2 - (dive m (q a) (q b) (q y) ((globalView col q y).image Prod.fst) r 0 - midX (q a) (q b)) ^ 2) := by
      unfold dive diveAt
      simp only [lower, Matrix.cons_val_one, Matrix.cons_val_zero, mid_in, radius_in (mul_pos r0 hR).le, in_level]
    have e2 := Real.sqrt_pos.1 (show 0 < √((r * radius (q a) (q b)) ^ 2 - (dive m (q a) (q b) (q y) ((globalView col q y).image Prod.fst) r 0 - midX (q a) (q b)) ^ 2) by linarith)
    have e3 := Real.sq_sqrt e2.le
    have e4 : (r * radius (q a) (q b)) ^ 2 < radius (q a) (q b) ^ 2 := pow_lt_pow_left₀ (by nlinarith) (mul_pos r0 hR).le two_ne_zero
    rw [e1, show ∀ s : ℝ, q a 1 - s - q a 1 = -s from fun s => by ring, neg_sq, e3]; linarith
  change FiveBothOnCircleMove m _ _ (fiveBothOnCircleAt (q a) (q b) (dive m (q a) (q b) (q y) ((globalView col q y).image Prod.fst) r))
  generalize dive m (q a) (q b) (q y) ((globalView col q y).image Prod.fst) r = X at k1 kc k5 ⊢
  refine ⟨h2m, (fiveBothOnCircle_low hab').2 k1, Or.inr ⟨depth y my (fiveBothOnCircle_grid_low hm (hG.2 y my)),
    depth x mx (fiveBothOnCircle_grid_low hm (hG.2 x mx)), Or.inr ⟨rat y my ty, rat x mx tx, ?_, fun h => kc ?_⟩⟩⟩
  · unfold fiveBothOnCircleAt Program.unit
    simp only
    rw [neg_sq, div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
    exact k5
  · have h' : (X 0 - midX (q a) (q b)) / radius (q a) (q b) = (q x 0 - midX (q a) (q b)) / radius (q a) (q b) := h
    rw [div_left_inj' hR.ne'] at h'
    linarith

/-- **One move of `y` in its own frame**: it sees the level ends `a`, `b` and the robot `x`, and `x` and `y` are on the semicircle over the ends. -/
theorem fiveBothOnCircle_frame (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (hB : Bod q a b = {x, y})
    (xy : x ≠ y) (lx : q x 1 < q a 1) (ly : q y 1 < q a 1) (si : ∀ i, i ≠ y → SeesOpaque q y i → i = a ∨ i = b ∨ i = x)
    (hne : midRule5By χ (q a) (q b) (q y) (globalView col q y) ((globalView col q y).image Prod.fst) ≠ q y) :
    FiveBothOnCircleMove m (fiveBothOnCircleAt (q a) (q b) (q y)) (fiveBothOnCircleAt (q a) (q b) (q x))
      (fiveBothOnCircleAt (q a) (q b) (midRule5By χ (q a) (q b) (q y) (globalView col q y) ((globalView col q y).image Prod.fst))) := by
  have F := fiveBothOnCircle_facts (col := col) hq hl hab hB xy lx ly si
  obtain ⟨h2m, e⟩ := fiveBothOnCircle_rule hq hl hab hB xy lx ly si hne
  rw [e] at hne ⊢
  cases h : act3 (cv q col a b y) (Apart3 (viewAt (q a) (q b) (q y) (globalView col q y))) with
  | stay => rw [h] at hne; exact absurd rfl hne
  | go u => rw [h] at hne; exact fiveBothOnCircle_go F h2m h hne
  | project => rw [h] at hne; exact fiveBothOnCircle_shift F h2m h
  | jump r => rw [h] at hne; exact fiveBothOnCircle_jump F h2m h

end Frame

/-! ## Lines through `f` and the circle -/

section Lines

/-- `P` is on the line through `F` in the direction `(d0, d1)`. -/
def FiveBothOnCircleLine (F : P) (d0 d1 : ℝ) (X : P) : Prop := ∃ c : ℝ, X 0 = F 0 + c * d0 ∧ X 1 = F 1 + c * d1

variable {a b F K X Y Z A w q : P} {d0 d1 s t o : ℝ}

/-- **A line has at most two places on a circle.** -/
theorem fiveBothOnCircle_three (hX : FiveBothOnCircleLine F d0 d1 X) (hY : FiveBothOnCircleLine F d0 d1 Y) (hZ : FiveBothOnCircleLine F d0 d1 Z)
    (cX : OnCirc a b X) (cY : OnCirc a b Y) (cZ : OnCirc a b Z) (XY : X ≠ Y) (XZ : X ≠ Z) : Y = Z := by
  obtain ⟨x, x0, x1⟩ := hX
  obtain ⟨y, y0, y1⟩ := hY
  obtain ⟨z, z0, z1⟩ := hZ
  have h1 : x ≠ y := fun h => XY (P_ext (by rw [x0, y0, h]) (by rw [x1, y1, h]))
  have h2 : x ≠ z := fun h => XZ (P_ext (by rw [x0, z0, h]) (by rw [x1, z1, h]))
  unfold OnCirc at cX cY cZ
  rw [x0, x1] at cX
  rw [y0, y1] at cY
  rw [z0, z1] at cZ
  have k1 : (d0 ^ 2 + d1 ^ 2) * (x + y) + 2 * ((F 0 - midX a b) * d0 + (F 1 - a 1) * d1) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h1) (by linear_combination cX - cY)
  have k2 : (d0 ^ 2 + d1 ^ 2) * (x + z) + 2 * ((F 0 - midX a b) * d0 + (F 1 - a 1) * d1) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h2) (by linear_combination cX - cZ)
  have k3 : (d0 ^ 2 + d1 ^ 2) * (y - z) = 0 := by linear_combination k1 - k2
  rcases mul_eq_zero.1 k3 with h | h
  · have e0 : d0 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
    have e1 : d1 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
    exact P_ext (by rw [y0, z0, e0]; ring) (by rw [y1, z1, e1]; ring)
  · have : y = z := by linarith
    exact P_ext (by rw [y0, z0, this]) (by rw [y1, z1, this])

theorem fiveBothOnCircle_line_self : FiveBothOnCircleLine F (K 0 - F 0) (K 1 - F 1) K := ⟨1, by ring, by ring⟩

theorem fiveBothOnCircle_line_far (R : FiveManyCircleRay F K X t) (h : FiveBothOnCircleLine F d0 d1 K) : FiveBothOnCircleLine F d0 d1 X := by
  obtain ⟨t0, r0, r1⟩ := R
  obtain ⟨c, c0, c1⟩ := h
  have e : c / t * t = c := div_mul_cancel₀ _ t0.ne'
  exact ⟨c / t, mul_left_cancel₀ t0.ne' (by linear_combination c0 - r0 - d0 * e), mul_left_cancel₀ t0.ne' (by linear_combination c1 - r1 - d1 * e)⟩

/-- The place in the frame of the level ends `a`, `b`, column and depth. -/
theorem fiveBothOnCircle_place (hab : a 0 ≠ b 0) (X : P) : X 0 - midX a b - radius a b * (fiveBothOnCircleAt a b X).1 = 0 ∧
    X 1 - a 1 + radius a b * (fiveBothOnCircleAt a b X).2 = 0 := by
  have hR := (fiveBothOnCircle_pos hab).ne'
  constructor
  · show X 0 - midX a b - radius a b * ((X 0 - midX a b) / radius a b) = 0
    rw [mul_div_cancel₀ _ hR]; ring
  · show X 1 - a 1 + radius a b * -((X 1 - a 1) / radius a b) = 0
    rw [mul_neg, mul_div_cancel₀ _ hR]; ring

theorem fiveBothOnCircle_at_inj (hab : a 0 ≠ b 0) (h : fiveBothOnCircleAt a b X = fiveBothOnCircleAt a b Y) : X = Y := by
  obtain ⟨x0, x1⟩ := fiveBothOnCircle_place hab X
  obtain ⟨y0, y1⟩ := fiveBothOnCircle_place hab Y
  rw [h] at x0 x1
  exact P_ext (by linarith) (by linarith)

/-- The robot nearer to `F` on a ray from `F` is higher. -/
theorem fiveBothOnCircle_higher (hab : a 0 ≠ b 0) (R : FiveManyCircleRay F K X t) (t1 : t < 1) (hF : X 1 < F 1) :
    (fiveBothOnCircleAt a b K).2 < (fiveBothOnCircleAt a b X).2 := by
  have hR := fiveBothOnCircle_pos hab
  obtain ⟨-, k1⟩ := fiveBothOnCircle_place hab K
  obtain ⟨-, x1⟩ := fiveBothOnCircle_place hab X
  have := R.2.2
  exact lt_of_mul_lt_mul_left (by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hF)]) hR.le

/-- **The chord lemma for places**: `F` is on the line through the end `A` and `z`, and on the line through `w` and `q`; `z`, `w`, `q` are on the
semicircle. -/
theorem fiveBothOnCircle_hide {z : P} (ho : o = 1 ∨ o = -1) (hab : o * A 0 < o * b 0) (cz : OnCirc A b z) (cw : OnCirc A b w) (cq : OnCirc A b q)
    (lz : z 1 < A 1) (lw : w 1 < A 1) (lq : q 1 < A 1) (R : FiveManyCircleRay F A z s) (s1 : s < 1) (R' : FiveManyCircleRay F w q t) (t1 : t < 1) :
    (fiveBothOnCircleAt A b z).2 * ((fiveBothOnCircleAt A b q).2 + (fiveBothOnCircleAt A b w).2) <
      -(o * (fiveBothOnCircleAt A b q).1 + o * (fiveBothOnCircleAt A b w).1) * (1 + o * (fiveBothOnCircleAt A b z).1) := by
  have h0 : A 0 ≠ b 0 := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  have hR := fiveBothOnCircle_pos h0
  have o2 : o * o = 1 := by rcases ho with rfl | rfl <;> norm_num
  have sq : ∀ {v}, OnCirc A b v → (o * (fiveBothOnCircleAt A b v).1) ^ 2 + (fiveBothOnCircleAt A b v).2 ^ 2 = 1 := fun h => by
    rw [← (fiveBothOnCircle_circ h0).2 h]; linear_combination (fiveBothOnCircleAt A b _).1 ^ 2 * o2
  have hA : o * (A 0 - midX A b) + radius A b = 0 := by
    unfold midX radius
    rcases ho with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  have hs : 0 < 1 - s := by linarith
  have ht : 0 < 1 - t := by linarith
  have es : s / (1 - s) * (1 - s) = s := div_mul_cancel₀ _ hs.ne'
  have et : t / (1 - t) * (1 - t) = t := div_mul_cancel₀ _ ht.ne'
  have l0 : 0 < s / (1 - s) := div_pos R.1 hs
  have k0 : 0 < t / (1 - t) := div_pos R'.1 ht
  generalize s / (1 - s) = l at es l0
  generalize t / (1 - t) = k at et k0
  obtain ⟨-, r0, r1⟩ := R
  obtain ⟨-, r0', r1'⟩ := R'
  have f0 : F 0 = A 0 + l * (A 0 - z 0) := mul_left_cancel₀ hs.ne' (by linear_combination (-1) * r0 - (A 0 - z 0) * es)
  have f1 : F 1 = A 1 + l * (A 1 - z 1) := mul_left_cancel₀ hs.ne' (by linear_combination (-1) * r1 - (A 1 - z 1) * es)
  have g0 : F 0 = w 0 + k * (w 0 - q 0) := mul_left_cancel₀ ht.ne' (by linear_combination (-1) * r0' - (w 0 - q 0) * et)
  have g1 : F 1 = w 1 + k * (w 1 - q 1) := mul_left_cancel₀ ht.ne' (by linear_combination (-1) * r1' - (w 1 - q 1) * et)
  obtain ⟨F0, F1⟩ := fiveBothOnCircle_place h0 F
  obtain ⟨Z0, Z1⟩ := fiveBothOnCircle_place h0 z
  obtain ⟨W0, W1⟩ := fiveBothOnCircle_place h0 w
  obtain ⟨Q0, Q1⟩ := fiveBothOnCircle_place h0 q
  refine fiveBothOnCircle_chord (F0 := o * (fiveBothOnCircleAt A b F).1) (F1 := (fiveBothOnCircleAt A b F).2) (sq cz) (sq cw) (sq cq)
    ((fiveBothOnCircle_low h0).2 lz) ((fiveBothOnCircle_low h0).2 lw) ((fiveBothOnCircle_low h0).2 lq) l0 k0 ?_ ?_ ?_ ?_
  · exact mul_left_cancel₀ hR.ne' (by linear_combination (-o) * F0 + o * f0 + (1 + l) * hA - l * o * Z0)
  · exact mul_left_cancel₀ hR.ne' (by linear_combination F1 + l * Z1 - f1)
  · exact mul_left_cancel₀ hR.ne' (by linear_combination (-o) * F0 + o * W0 + k * o * (W0 - Q0) + o * g0)
  · exact mul_left_cancel₀ hR.ne' (by linear_combination F1 - W1 - k * (W1 - Q1) - g1)

end Lines

/-! ## The view of the robot that moves, and the state after its move -/

section View

variable {n m : ℕ} {p p' : Config n} {col : Fin n → Fin m} {o : ℝ} {e f a b x y : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- The move of `y` when `a` is the left end and `b` the right end of its view. -/
theorem fiveBothOnCircle_seen (hp : Function.Injective p) (n1 : ¬ Outer 1 p y) (n2 : ¬ Outer (-1) p y) (hs : s y = 1 ∨ s y = -1)
    (hl : p a 1 = p b 1) (hab : s y * p a 0 < s y * p b 0) (ya : y ≠ a) (yb : y ≠ b) (xy : x ≠ y) (xa : x ≠ a) (xb : x ≠ b)
    (cx : OnCirc (p a) (p b) (p x)) (cy : OnCirc (p a) (p b) (p y)) (lx : p x 1 < p a 1) (ly : p y 1 < p a 1)
    (hB : ∀ i, i ≠ a → i ≠ b → OnCirc (p a) (p b) (p i) → i = x ∨ i = y) (sa : SeesOpaque p y a) (sb : SeesOpaque p y b)
    (si : ∀ i, i ≠ y → SeesOpaque p y i → i = a ∨ i = b ∨ i = x) (hj : step5 χ n m col τ s p y ≠ p y) :
    FiveBothOnCircleMove m (fiveBothOnCircleAt (p a) (p b) (p y)) (fiveBothOnCircleAt (p a) (p b) (p x))
      (fiveBothOnCircleAt (p a) (p b) (step5 χ n m col τ s p y)) := by
  have hσ : y ∈ τ := by by_contra hσ; exact hj (ite_eq_right hσ)
  have e1 : step5 χ n m col τ s p y = Program.flip (s y) (rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y)) := by
    rw [← dest5 hs]; exact ite_eq_left hσ
  have hT := fivePairRounds_mid (col := col) hs hp n1 n2
  have hq := fl_inj hs hp
  have hq0 : ∀ i, fl (s y) p i 0 = s y * p i 0 := fun i => flip_zero' _ _
  have hq1 : ∀ i, fl (s y) p i 1 = p i 1 := fun i => flip_one' _ _
  have vs : ∀ k, SeesOpaque (fl (s y) p) y k ↔ SeesOpaque p y k := fun k => sees_flip hs p y k
  have cf : ∀ i, OnCirc (fl (s y) p a) (fl (s y) p b) (fl (s y) p i) ↔ OnCirc (p a) (p b) (p i) := fun i => fiveEndlessRun_circ_flip hs _ _ _
  have hab' : fl (s y) p a 0 < fl (s y) p b 0 := by rw [hq0, hq0]; exact hab
  obtain ⟨x1, x2⟩ := RevisedThree.circ_between hab' ((cf x).2 cx) (by rw [hq1, hq1]; exact lx)
  have ma : fl (s y) p a ∈ (globalView col (fl (s y) p) y).image Prod.fst := mem_vis.2 ⟨a, ya.symm, (vs a).2 sa, rfl⟩
  have mb : fl (s y) p b ∈ (globalView col (fl (s y) p) y).image Prod.fst := mem_vis.2 ⟨b, yb.symm, (vs b).2 sb, rfl⟩
  have inv : ∀ v ∈ (globalView col (fl (s y) p) y).image Prod.fst, v = fl (s y) p a ∨ v = fl (s y) p b ∨ v = fl (s y) p x := fun v hv => by
    obtain ⟨i, h1, h2, rfl⟩ := mem_vis.1 hv
    rcases si i h1 ((vs i).1 h2) with h | h | h <;> rw [h] <;> simp
  obtain ⟨hAS, hAL⟩ := left_mem ⟨_, ma⟩
  obtain ⟨hBS, hBR⟩ := right_mem ⟨_, ma⟩
  have eA : leftEnd ((globalView col (fl (s y) p) y).image Prod.fst) = fl (s y) p a := by
    have := hAL _ ma
    rcases inv _ hAS with h | h | h
    · exact h
    · rw [h] at this; linarith
    · rw [h] at this; linarith
  have eB : rightEnd ((globalView col (fl (s y) p) y).image Prod.fst) = fl (s y) p b := by
    have := hBR _ mb
    rcases inv _ hBS with h | h | h
    · rw [h] at this; linarith
    · exact h
    · rw [h] at this; linarith
  have hrule : rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y) =
      midRule5By χ (fl (s y) p a) (fl (s y) p b)
        (fl (s y) p y) (globalView col (fl (s y) p) y) ((globalView col (fl (s y) p) y).image Prod.fst) := by
    rw [← eA, ← eB]; unfold rule5By; exact ite_eq_right hT
  have ne : rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y) ≠ fl (s y) p y := fun h => hj (by
    rw [e1, h]; exact Program.flip_flip hs _)
  generalize step5 χ n m col τ s p y = X at hj e1 ⊢
  have hy : rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y) = Program.flip (s y) X := by
    rw [e1]; exact (Program.flip_flip hs _).symm
  rw [hrule] at ne hy
  have hBod : Bod (fl (s y) p) a b = {x, y} := by
    ext i
    rw [mem_bod, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact hB i h1 h2 ((cf i).1 h3)
    · rintro (rfl | rfl)
      · exact ⟨xa, xb, (cf _).2 cx⟩
      · exact ⟨ya, yb, (cf _).2 cy⟩
  have M := fiveBothOnCircle_frame (col := col) (χ := χ) hq (by rw [hq1, hq1]; exact hl) hab' hBod xy (by rw [hq1, hq1]; exact lx)
    (by rw [hq1, hq1]; exact ly) (fun i i1 i2 => si i i1 ((vs i).1 i2)) ne
  rw [hy] at M
  have at' : ∀ X : P, fiveBothOnCircleAt (fl (s y) p a) (fl (s y) p b) (Program.flip (s y) X) =
      (s y * (fiveBothOnCircleAt (p a) (p b) X).1, (fiveBothOnCircleAt (p a) (p b) X).2) := fun X => fiveBothOnCircle_at_flip hs
  have M' := fiveBothOnCircle_flip hs M
  rw [show fl (s y) p y = Program.flip (s y) (p y) from rfl, show fl (s y) p x = Program.flip (s y) (p x) from rfl, at', at', at'] at M'
  have s2 : ∀ u : ℝ, s y * (s y * u) = u := fun u => by rcases hs with h | h <;> rw [h] <;> ring
  simpa only [s2] using M'

theorem fiveBothOnCircle_order_ends (hp : Function.Injective p) (hE : Outer o p e) (ho : o = 1 ∨ o = -1) (B : FiveSingleBlindBase p e f a x y) :
    o * p a 0 < o * p e 0 := by
  refine lt_of_le_of_ne (hE.le a) fun h => B.ae (hp (P_ext ?_ B.lev))
  exact mul_left_cancel₀ (by rcases ho with rfl | rfl <;> norm_num) h

/-- **Item (1): the move of a low robot `y` if both low robots are on the semicircle over the level ends `a`, `e`.** -/
theorem fiveBothOnCircle_view (hχ : Chooser χ) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f) (hE : Outer o p e)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (B : FiveSingleBlindBase p e f a x y) (cx : OnCirc (p a) (p e) (p x)) (cy : OnCirc (p a) (p e) (p y))
    (hj : step5 χ n m col τ s p y ≠ p y) :
    FiveBothOnCircleMove m (fiveBothOnCircleAt (p a) (p e) (p y)) (fiveBothOnCircleAt (p a) (p e) (p x))
      (fiveBothOnCircleAt (p a) (p e) (step5 χ n m col τ s p y)) := by
  have yO : ¬ Outer o p y := fun h => B.ye (outer_unique h hE)
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H B.yf yO
  have hb := fivePairRounds_blind hp ho H hs n1 n2 B.yf hj
  have oae := fiveBothOnCircle_order_ends hp hE ho B
  have lev := B.lev
  have only : ∀ i, i ≠ y → SeesOpaque p y i → i = a ∨ i = e ∨ i = x := fun i i1 i2 => by
    rcases B.all i with h | h | h | h | h
    · exact absurd (h ▸ i2) hb
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact absurd h i1
  have hB : ∀ i, i ≠ a → i ≠ e → OnCirc (p a) (p e) (p i) → i = x ∨ i = y := fun i i1 i2 i3 => by
    rcases B.all i with h | h | h | h | h
    · exfalso
      have h1 := H.out a B.af
      rw [h] at i3
      unfold OnCirc midX radius at i3
      rw [div_pow, sq_abs] at i3
      have h2 : (o * p f 0 - o * p a 0) * (o * p f 0 - o * p e 0) + (p f 1 - p a 1) ^ 2 = 0 := by
        have o2 : o * o = 1 := by rcases ho with rfl | rfl <;> norm_num
        linear_combination i3 + (p f 0 - p a 0) * (p f 0 - p e 0) * o2
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 (h1.trans oae)), sq_nonneg (p f 1 - p a 1)]
    · exact absurd h i2
    · exact absurd h i1
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨u, v, uj, vj, su, sv, hl, -, huv, -⟩ := fiveSingleBlind_open (col := col) (τ := τ) hχ hp ho H hs B.yf yO hj
  have see : SeesOpaque p y a ∧ SeesOpaque p y e := by
    have lx := B.lx
    have uv : u ≠ v := fun h => by rw [h] at huv; exact lt_irrefl _ huv
    rcases only u uj su with h | h | h <;> rcases only v vj sv with h' | h' | h' <;> rw [h] at su hl uv <;> rw [h'] at sv hl uv <;>
      first
      | exact absurd rfl uv
      | exact ⟨su, sv⟩
      | exact ⟨sv, su⟩
      | (exfalso; linarith)
  have h0 : p a 0 ≠ p e 0 := fun h => by rw [h] at oae; exact lt_irrefl _ oae
  rcases lt_or_gt_of_ne (show s y * p a 0 ≠ s y * p e 0 from fun h => h0 (mul_left_cancel₀ (by rcases hs y with h | h <;> rw [h] <;> norm_num) h)) with h | h
  · exact fiveBothOnCircle_seen hp n1 n2 (hs y) lev h B.ay.symm B.ye B.xy B.ax.symm B.xe cx cy B.lx B.ly hB see.1 see.2 only hj
  · have M := fiveBothOnCircle_seen (a := e) (b := a) (x := x) hp n1 n2 (hs y) lev.symm h B.ye B.ay.symm B.xy B.xe B.ax.symm
      (by rw [fiveEndlessRun_circ_swap lev.symm]; exact cx) (by rw [fiveEndlessRun_circ_swap lev.symm]; exact cy) (by rw [← lev]; exact B.lx)
      (by rw [← lev]; exact B.ly) (fun i i1 i2 i3 => hB i i2 i1 (by rw [← fiveEndlessRun_circ_swap lev.symm]; exact i3)) see.2 see.1
      (fun i i1 i2 => by rcases only i i1 i2 with h | h | h <;> simp [h]) hj
    rwa [fiveBothOnCircle_swap lev, fiveBothOnCircle_swap lev, fiveBothOnCircle_swap lev] at M

/-- What hides `f` from a low robot, or from the end `a`: nothing hides it from `a`. -/
theorem fiveBothOnCircle_near (hp : Function.Injective p) (H : FivePairRoundsTop o p f) (hE : Outer o p e)
    (B : FiveSingleBlindBase p e f a x y) {i : Fin n} (hi : i ≠ f) (h : ¬ SeesOpaque p i f) : i ≠ a ∧
    (StageInside.Between p f a i ∨ (i ≠ x ∧ StageInside.Between p f x i) ∨ (i ≠ y ∧ StageInside.Between p f y i)) := by
  obtain ⟨l, li, lf, ⟨t, t0, t1, l0, l1⟩, -⟩ := StageInside.nearest hp h
  have hB : StageInside.Between p f l i := ⟨1 - t, by linarith, by linarith, by rw [l0]; ring, by rw [l1]; ring⟩
  have le : l ≠ e := fun h => by
    have g : o * p l 0 = o * p i 0 + t * (o * p f 0 - o * p i 0) := by rw [l0]; ring
    have g1 := hE.le i
    rw [h] at g
    nlinarith [mul_pos t0 (sub_pos.2 (H.out i hi))]
  have lx := B.lx
  have ly := B.ly
  refine ⟨fun h => ?_, ?_⟩
  · have g := mul_pos t0 (sub_pos.2 (H.low i hi))
    rw [h] at l1 g li
    rcases B.all l with h | h | h | h | h
    · exact lf h
    · exact le h
    · exact li h
    · rw [h] at l1; linarith
    · rw [h] at l1; linarith
  rcases B.all l with h | h | h | h | h
  · exact absurd h lf
  · exact absurd h le
  · exact Or.inl (h ▸ hB)
  · exact Or.inr (Or.inl (h ▸ ⟨li.symm, hB⟩))
  · exact Or.inr (Or.inr (h ▸ ⟨li.symm, hB⟩))

/-- Nobody but `e` moves in the configuration `p`, whoever is active and whatever the frames are. -/
def FiveBothOnCircleStill (χ : Choice) (col : Fin n → Fin m) (p : Config n) (e f : Fin n) : Prop :=
  ∀ (τ : Set (Fin n)) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) → ∀ i, i ≠ f → i ≠ e → step5 χ n m col τ s p i = p i

/-- **If both low robots are on the semicircle, `y` moves and lands on the semicircle, then nobody but `e` can move afterwards.** -/
theorem fiveBothOnCircle_rest (hχ : Chooser χ) (hp : Function.Injective p) (hp' : Function.Injective p') (ho : o = 1 ∨ o = -1)
    (H : FivePairRoundsTop o p f) (H' : FivePairRoundsTop o p' f) (hE : Outer o p e) (hE' : Outer o p' e)
    (B : FiveSingleBlindBase p e f a x y) (B' : FiveSingleBlindBase p' e f a x y) (cx : OnCirc (p a) (p e) (p x)) (cy : OnCirc (p a) (p e) (p y))
    (cy' : OnCirc (p a) (p e) (p' y)) (rest : ∀ i, i ≠ y → p' i = p i) (hb : ¬ SeesOpaque p y f) (hy : p' y ≠ p y)
    (M : FiveBothOnCircleMove m (fiveBothOnCircleAt (p a) (p e) (p y)) (fiveBothOnCircleAt (p a) (p e) (p x)) (fiveBothOnCircleAt (p a) (p e) (p' y))) :
    FiveBothOnCircleStill χ col p' e f := by
  intro τ s hs i hi ie
  by_contra hno
  have iO : ¬ Outer o p' i := fun h => ie (outer_unique h hE')
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H' hi iO
  have hb' := fivePairRounds_blind hp' ho H' hs n1 n2 hi hno
  have oae := fiveBothOnCircle_order_ends hp hE ho B
  have h0 : p a 0 ≠ p e 0 := fun h => by rw [h] at oae; exact lt_irrefl _ oae
  have ea := rest a B.ay
  have ee := rest e B.ye.symm
  have ef := rest f B.yf.symm
  have ex := rest x B.xy
  have ca : OnCirc (p a) (p e) (p a) := (circ_ends (q := p) B.lev).1
  have ly' : p' y 1 < p a 1 := by rw [← ea]; exact B'.ly
  have ax : p a ≠ p x := fun h => B.ax (hp h)
  have ay : p a ≠ p y := fun h => B.ay (hp h)
  have xy : p x ≠ p y := fun h => B.xy (hp h)
  have ay' : p a ≠ p' y := fun h => B.ay (hp' (ea.trans h))
  have xy' : p x ≠ p' y := fun h => B.xy (hp' (ex.trans h))
  have fy' : p' y 1 < p f 1 := by rw [← ef]; exact H'.low y B.yf
  have Mo := fiveBothOnCircle_flip ho M
  have o2 : o * o = 1 := by rcases ho with rfl | rfl <;> norm_num
  have sq : ∀ {v}, OnCirc (p a) (p e) v → (o * (fiveBothOnCircleAt (p a) (p e) v).1) ^ 2 + (fiveBothOnCircleAt (p a) (p e) v).2 ^ 2 = 1 := fun h => by
    rw [← (fiveBothOnCircle_circ h0).2 h]; linear_combination (fiveBothOnCircleAt (p a) (p e) _).1 ^ 2 * o2
  have py := (fiveBothOnCircle_low h0).2 B.ly
  have px := (fiveBothOnCircle_low h0).2 B.lx
  have old := (fiveBothOnCircle_near hp H hE B B.yf hb).2
  obtain ⟨ia, new⟩ := fiveBothOnCircle_near hp' H' hE' B' hi hb'
  rcases B.all i with h | h | h | h | h
  · exact hi h
  · exact ie h
  · exact ia h
  · -- the robot `x` moves
    rw [h] at new
    rcases new with N | ⟨N, -⟩ | ⟨-, N⟩
    · obtain ⟨u, -, R⟩ := fiveManyCircle_ray N
      rw [ef, ea, ex] at R
      have L1 : FiveBothOnCircleLine (p f) (p a 0 - p f 0) (p a 1 - p f 1) (p a) := fiveBothOnCircle_line_self
      have L2 := fiveBothOnCircle_line_far R L1
      rcases old with O | ⟨-, O⟩ | ⟨O, -⟩
      · obtain ⟨v, -, R'⟩ := fiveManyCircle_ray O
        exact xy (fiveBothOnCircle_three L1 L2 (fiveBothOnCircle_line_far R' L1) ca cx cy ax ay)
      · obtain ⟨v, -, R'⟩ := fiveManyCircle_ray O
        exact xy (fiveBothOnCircle_three L1 L2 (fiveBothOnCircle_line_far R' L2) ca cx cy ax ay)
      · exact O rfl
    · exact N rfl
    · obtain ⟨u, u1, R⟩ := fiveManyCircle_ray N
      rw [ef, ex] at R
      rcases old with O | ⟨-, O⟩ | ⟨O, -⟩
      · obtain ⟨v, v1, R'⟩ := fiveManyCircle_ray O
        have C := fiveBothOnCircle_hide ho oae cy cy' cx B.ly ly' B.lx R' v1 R u1
        refine fiveBothOnCircle_other Mo (sq cy) (sq cy') (sq cx) py (fiveBothOnCircle_higher h0 R u1 (H.low x B.xf)) ?_
        show _ * (_ + _) < -(_ + _) * _
        rw [add_comm (fiveBothOnCircleAt (p a) (p e) (p' y)).2, add_comm (o * (fiveBothOnCircleAt (p a) (p e) (p' y)).1)]
        exact C
      · obtain ⟨v, -, R'⟩ := fiveManyCircle_ray O
        have L1 : FiveBothOnCircleLine (p f) (p' y 0 - p f 0) (p' y 1 - p f 1) (p' y) := fiveBothOnCircle_line_self
        have L2 := fiveBothOnCircle_line_far R L1
        exact xy (fiveBothOnCircle_three L1 L2 (fiveBothOnCircle_line_far R' L2) cy' cx cy xy'.symm hy)
      · exact O rfl
  · -- the robot `y` moves again
    subst h
    have cx' : OnCirc (p' a) (p' e) (p' x) := by rw [ea, ee, ex]; exact cx
    have M' := fiveBothOnCircle_view hχ hp' ho H' hE' hs B' cx' (by rw [ea, ee]; exact cy') hno
    rw [ea, ee, ex] at M'
    have Mo' := fiveBothOnCircle_flip ho M'
    have hne : (o * (fiveBothOnCircleAt (p a) (p e) (step5 χ n m col τ s p' i)).1, (fiveBothOnCircleAt (p a) (p e) (step5 χ n m col τ s p' i)).2) ≠
        (o * (fiveBothOnCircleAt (p a) (p e) (p' i)).1, (fiveBothOnCircleAt (p a) (p e) (p' i)).2) := fun h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact hno (fiveBothOnCircle_at_inj h0 (Prod.ext (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one o2) h1) h2))
    rcases new with N | ⟨-, N⟩ | ⟨N, -⟩
    · obtain ⟨u, u1, R⟩ := fiveManyCircle_ray N
      rw [ef, ea] at R
      rcases old with O | ⟨-, O⟩ | ⟨O, -⟩
      · obtain ⟨v, -, R'⟩ := fiveManyCircle_ray O
        have L1 : FiveBothOnCircleLine (p f) (p a 0 - p f 0) (p a 1 - p f 1) (p a) := fiveBothOnCircle_line_self
        exact hy (fiveBothOnCircle_three L1 (fiveBothOnCircle_line_far R L1) (fiveBothOnCircle_line_far R' L1) ca cy' cy ay' ay)
      · obtain ⟨v, v1, R'⟩ := fiveManyCircle_ray O
        exact fiveBothOnCircle_second Mo Mo' hne (sq cy) (sq cy') (sq cx) (fiveBothOnCircle_higher h0 R' v1 (H.low i hi))
          (fiveBothOnCircle_hide ho oae cy' cx cy ly' B.lx B.ly R u1 R' v1)
      · exact O rfl
    · obtain ⟨u, u1, R⟩ := fiveManyCircle_ray N
      rw [ef, ex] at R
      rcases old with O | ⟨-, O⟩ | ⟨O, -⟩
      · obtain ⟨v, v1, R'⟩ := fiveManyCircle_ray O
        exact fiveBothOnCircle_first Mo Mo' hne (sq cy) (sq cy') (sq cx) py px (fiveBothOnCircle_higher h0 R u1 fy')
          (fiveBothOnCircle_hide ho oae cy cx cy' B.ly B.lx ly' R' v1 R u1)
      · obtain ⟨v, -, R'⟩ := fiveManyCircle_ray O
        have L1 : FiveBothOnCircleLine (p f) (p x 0 - p f 0) (p x 1 - p f 1) (p x) := fiveBothOnCircle_line_self
        exact hy (fiveBothOnCircle_three L1 (fiveBothOnCircle_line_far R L1) (fiveBothOnCircle_line_far R' L1) cx cy' cy xy' xy)
      · exact O rfl
    · exact N rfl

end View

/-! ## The rounds while `e` rests -/

section Rounds

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f a x y : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r t T N K : ℕ}

/-- **Item (1): a round in which `y` moves while both low robots are on the semicircle over the level ends `a`, `e`, and `e` rests.**  Only `y` moves, and it did
not see `f`.  Either it lands on the semicircle, and then nobody but `e` can move afterwards; or both robots were on rational places, and `y` lands inside the
disc, in another column than `x`. -/
theorem fiveBothOnCircle_move (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (hE : Outer o (c r) e) (he : c (r + 1) e = c r e) (B : FiveSingleBlindBase (c r) e f a x y)
    (cx : OnCirc (c r a) (c r e) (c r x)) (cy : OnCirc (c r a) (c r e) (c r y)) (hj : c (r + 1) y ≠ c r y) :
    ¬ SeesOpaque (c r) y f ∧ (∀ i, i ≠ y → c (r + 1) i = c r i) ∧ FiveSingleBlindBase (c (r + 1)) e f a x y ∧
      ((OnCirc (c r a) (c r e) (c (r + 1) y) ∧ FiveBothOnCircleStill χ col (c (r + 1)) e f) ∨
        (¬ OnCirc (c r a) (c r e) (c (r + 1) y) ∧ InDisc (c r a) (c r e) (c (r + 1) y) ∧ FiveSingleBlindRat (c r a) (c r e) (c r y) ∧
          FiveSingleBlindRat (c r a) (c r e) (c r x) ∧ c (r + 1) y 0 ≠ c r x 0)) := by
  have rest : ∀ i, i ≠ y → c (r + 1) i = c r i := fun i hi => fiveSingleBlind_others hχ hr hn ho H hE he B.yf B.ye hj hi
  have hb : ¬ SeesOpaque (c r) y f := fun h => hj (fiveManyCircle_still hr ho H B.yf (fun h' => B.ye (outer_unique h' hE)) h)
  have oae := fiveBothOnCircle_order_ends (hr.inj r) hE ho B
  have h0 : c r a 0 ≠ c r e 0 := fun h => by rw [h] at oae; exact lt_irrefl _ oae
  have M : FiveBothOnCircleMove m (fiveBothOnCircleAt (c r a) (c r e) (c r y)) (fiveBothOnCircleAt (c r a) (c r e) (c r x))
      (fiveBothOnCircleAt (c r a) (c r e) (c (r + 1) y)) := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at hj ⊢
    exact fiveBothOnCircle_view hχ (hr.inj r) ho H hE hs B cx cy hj
  have B' : FiveSingleBlindBase (c (r + 1)) e f a x y := ⟨B.af, B.ae, B.xf, B.xe, B.yf, B.ye, B.ax, B.ay, B.xy, B.all,
    by rw [rest a B.ay, he]; exact B.lev, by rw [rest x B.xy, rest a B.ay]; exact B.lx,
    by rw [rest a B.ay]; exact (fiveBothOnCircle_low h0).1 M.2.1⟩
  refine ⟨hb, rest, B', ?_⟩
  by_cases hC : OnCirc (c r a) (c r e) (c (r + 1) y)
  · exact Or.inl ⟨hC, fiveBothOnCircle_rest hχ (hr.inj r) (hr.inj (r + 1)) ho H H' hE (fiveManyCircle_ends hχ hr ho H hE).2 B B' cx cy hC rest hb hj M⟩
  have hR := fiveBothOnCircle_pos h0
  obtain ⟨p0, p1⟩ := fiveBothOnCircle_place h0 (c (r + 1) y)
  have rat : ∀ {v : P}, FiveBothOnCircleRat (fiveBothOnCircleAt (c r a) (c r e) v) → FiveSingleBlindRat (c r a) (c r e) v := fun {v} ⟨q, hq⟩ => ⟨q, by
    have : -(Program.unit (c r a) (c r e) v).2 = Real.sin (q * Real.pi) := hq
    linarith⟩
  have no : ¬ (fiveBothOnCircleAt (c r a) (c r e) (c (r + 1) y)).1 ^ 2 + (fiveBothOnCircleAt (c r a) (c r e) (c (r + 1) y)).2 ^ 2 = 1 := fun h =>
    hC ((fiveBothOnCircle_circ h0).1 h)
  right
  rcases M.2.2 with ⟨ε, k, he', -, h3, h4, h5⟩ | ⟨-, -, ⟨h, -⟩ | ⟨h1, h2, h3, h4⟩⟩
  · exfalso
    have hk : k = 1 ∨ k = 2 := by
      by_cases h : 0 < ε * (fiveBothOnCircleAt (c r a) (c r e) (c r x)).1 ∧
          (fiveBothOnCircleAt (c r a) (c r e) (c r x)).2 < (fiveBothOnCircleAt (c r a) (c r e) (c r y)).2
      exacts [Or.inr (h3 h), Or.inl (h4 h)]
    obtain ⟨-, -, -, g⟩ := fiveBothOnCircle_grid M.1 hk
    refine no ?_
    rw [h5, ← g]
    rcases he' with rfl | rfl <;> ring
  · exact absurd h no
  · refine ⟨hC, ?_, rat h1, rat h2, fun h => h4 ?_⟩
    · show (c (r + 1) y 0 - midX (c r a) (c r e)) ^ 2 + (c (r + 1) y 1 - c r a 1) ^ 2 ≤ radius (c r a) (c r e) ^ 2
      have e0 : c (r + 1) y 0 - midX (c r a) (c r e) = radius (c r a) (c r e) * (fiveBothOnCircleAt (c r a) (c r e) (c (r + 1) y)).1 := by linarith
      have e1 : c (r + 1) y 1 - c r a 1 = -(radius (c r a) (c r e) * (fiveBothOnCircleAt (c r a) (c r e) (c (r + 1) y)).2) := by linarith
      rw [e0, e1]
      nlinarith [mul_nonneg (sq_nonneg (radius (c r a) (c r e))) (sub_nonneg.2 h3.le)]
    · show (c (r + 1) y 0 - midX (c r a) (c r e)) / _ = (c r x 0 - midX (c r a) (c r e)) / _
      rw [h]

/-- The states from which at most `N` rounds with a move are left while `e` rests. -/
def FiveBothOnCircleLeft (χ : Choice) (col : Fin n → Fin m) (o : ℝ) (p : Config n) (f : Fin n) (N : ℕ) : Prop :=
  8 ≤ N ∨ (7 ≤ N ∧ FiveManyCircleOne o p f) ∨ (∃ e a x y, Outer o p e ∧ FiveSingleBlindBase p e f a x y ∧
    fiveSingleBlindRank (p a) (p e) (p x) (p y) ≤ 5 ∧ fiveSingleBlindRank (p a) (p e) (p x) (p y) + 1 ≤ N) ∨
    FiveCircleMovesCalm o p f ∨ (∃ e k w j, Outer o p e ∧ FiveSingleBlindDead o p e f k w j) ∨ ∃ e, Outer o p e ∧ FiveBothOnCircleStill χ col p e f

theorem fiveBothOnCircle_of_left {p : Config n} {M : ℕ} (hM : M ≤ 5) (h : FiveSingleBlindLeft o p f M) : FiveBothOnCircleLeft χ col o p f (M + 1) := by
  rcases h with h | ⟨h, -⟩ | ⟨e, a, x, y, h1, h2, h3⟩ | h | h
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inl ⟨e, a, x, y, h1, h2, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- A round with a move that starts with both low robots on the semicircle. -/
theorem fiveBothOnCircle_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (hE : Outer o (c r) e) (he : c (r + 1) e = c r e) (B : FiveSingleBlindBase (c r) e f a x y)
    (cx : OnCirc (c r a) (c r e) (c r x)) (cy : OnCirc (c r a) (c r e) (c r y)) (hj : c (r + 1) y ≠ c r y) :
    FiveBothOnCircleLeft χ col o (c (r + 1)) f 0 ∨
      (6 ≤ fiveSingleBlindRank (c r a) (c r e) (c r x) (c r y) ∧ FiveBothOnCircleLeft χ col o (c (r + 1)) f 6) := by
  obtain ⟨-, rest, B', h⟩ := fiveBothOnCircle_move hχ hr hn ho H H' hE he B cx cy hj
  have hE' := (fiveManyCircle_ends hχ hr ho H hE).2
  rcases h with ⟨-, h⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, hE', h⟩)))))
  · refine Or.inr ⟨?_, Or.inr (Or.inr (Or.inl ⟨e, a, x, y, hE', B', ?_⟩))⟩
    · unfold fiveSingleBlindRank fiveSingleBlindVal
      rw [ite_eq_left cx, ite_eq_left cy, ite_eq_left h3, ite_eq_left h4]; omega
    · rw [rest a B.ay, rest x B.xy, he]
      have : fiveSingleBlindRank (c r a) (c r e) (c r x) (c (r + 1) y) = 5 := by
        unfold fiveSingleBlindRank fiveSingleBlindVal
        rw [ite_eq_left cx, ite_eq_right h1, ite_eq_left h2, ite_eq_left h4, ite_eq_right (Ne.symm h5)]
      omega

/-- **Every round with a move uses up one of the rounds that are left**, without exception. -/
theorem fiveBothOnCircle_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (he : ∀ e, Outer o (c r) e → c (r + 1) e = c r e) (hB : FiveInsideBusy c r)
    (h : FiveBothOnCircleLeft χ col o (c r) f N) : ∃ M, M < N ∧ FiveBothOnCircleLeft χ col o (c (r + 1)) f M := by
  obtain ⟨e, hE⟩ := exists_outer (hr.inj r) f ho
  obtain ⟨-, hE'⟩ := fiveManyCircle_ends hχ hr ho H hE
  have hee := he e hE
  obtain ⟨j, n1, n2, hj⟩ := id hB
  have jf : j ≠ f := fun h => by
    have := fivePairRounds_outer H
    rw [← h] at this
    rcases ho with rfl | rfl
    · exact n2 this
    · exact n1 (by simpa using this)
  have je : j ≠ e := fun h => by
    rw [h] at n1 n2
    rcases ho with rfl | rfl
    · exact n1 hE
    · exact n2 hE
  have jO : ¬ Outer o (c r) j := fun h => je (outer_unique h hE)
  -- the mover is one of the two low robots
  have low : ∀ {a x y}, FiveSingleBlindBase (c r) e f a x y → j = x ∨ j = y := fun {a x y} B => by
    rcases B.all j with h' | h' | h' | h' | h'
    · exact absurd h' jf
    · exact absurd h' je
    · exact absurd h' (fiveBothOnCircle_near (hr.inj r) H hE B jf fun h => hj (fiveManyCircle_still hr ho H jf jO h)).1
    · exact Or.inl h'
    · exact Or.inr h'
  have both : FiveSingleBlindBoth o (c r) f → 6 < N → ∃ M, M < N ∧ FiveBothOnCircleLeft χ col o (c (r + 1)) f M := fun ⟨e', a, x, y, hO, B, cx, cy⟩ hN => by
    obtain rfl := outer_unique hO hE
    rcases low B with h' | h'
    · rcases fiveBothOnCircle_both hχ hr hn ho H H' hE hee B.symm cy cx (h' ▸ hj) with g | ⟨-, g⟩
      exacts [⟨0, by omega, g⟩, ⟨6, hN, g⟩]
    · rcases fiveBothOnCircle_both hχ hr hn ho H H' hE hee B cx cy (h' ▸ hj) with g | ⟨-, g⟩
      exacts [⟨0, by omega, g⟩, ⟨6, hN, g⟩]
  have one : FiveManyCircleOne o (c r) f → 7 ≤ N → ∃ M, M < N ∧ FiveBothOnCircleLeft χ col o (c (r + 1)) f M := fun h1 hN => by
    by_cases hnb : FiveSingleBlindBoth o (c r) f
    · exact both hnb (by omega)
    · exact ⟨6, by omega, fiveBothOnCircle_of_left le_rfl (fiveSingleBlind_single hχ hr hn ho H H' hE hee h1 hnb jf je hj)⟩
  rcases h with h | ⟨h, h1⟩ | ⟨e', a, x, y, hO, B, h, hN⟩ | h | ⟨e', k, w, i, hO, D⟩ | ⟨e', hO, D⟩
  · by_cases h1 : FiveManyCircleOne o (c r) f
    · exact one h1 (by omega)
    refine ⟨7, by omega, Or.inr (Or.inl ⟨le_rfl, ?_⟩)⟩
    obtain ⟨j', jf', jO', hb', jj⟩ : ∃ j', j' ≠ f ∧ ¬ Outer o (c r) j' ∧ ¬ SeesOpaque (c r) j' f ∧ j ≠ j' := by
      by_contra hno
      push Not at hno
      exact h1 fun i i' a b d a' b' d' => (hno i a b d).symm.trans (hno i' a' b' d')
    have hA := (fiveManyCircle_after hχ hr hn ho H hE hee jf je jf' (fun h => jO' (h ▸ hE)) jj hb' hj).2.2
    intro i i' a b d a' b' d'
    have k1 : i = j' := by by_contra h; exact d (hA i a b h)
    have k2 : i' = j' := by by_contra h; exact d' (hA i' a' b' h)
    rw [k1, k2]
  · exact one h1 h
  · obtain rfl := outer_unique hO hE
    have key : ∀ {x y}, FiveSingleBlindBase (c r) e' f a x y → c (r + 1) y ≠ c r y → fiveSingleBlindRank (c r a) (c r e') (c r x) (c r y) ≤ 5 →
        fiveSingleBlindRank (c r a) (c r e') (c r x) (c r y) + 1 ≤ N → ∃ M, M < N ∧ FiveBothOnCircleLeft χ col o (c (r + 1)) f M := fun {x y} B hy h5 hN => by
      by_cases hc : OnCirc (c r a) (c r e') (c r y) ∧ OnCirc (c r a) (c r e') (c r x)
      · rcases fiveBothOnCircle_both hχ hr hn ho H H' hE hee B hc.2 hc.1 hy with g | ⟨g, -⟩
        · exact ⟨0, by omega, g⟩
        · omega
      · obtain ⟨-, B', h⟩ := fiveSingleBlind_base hχ hr hn ho H hE hee B hy fun h h' => hc ⟨h, h'⟩
        exact ⟨_, by omega, Or.inr (Or.inr (Or.inl ⟨e', a, x, y, hE', B', by omega, le_rfl⟩))⟩
    rcases low B with h' | h'
    · rw [fiveSingleBlind_rank_comm] at h hN
      exact key B.symm (h' ▸ hj) h hN
    · exact key B (h' ▸ hj) h hN
  · exact absurd (fiveManyCircle_still hr ho H jf jO (h j jf jO)) hj
  · obtain rfl := outer_unique hO hE
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at hj
    exact absurd (fiveSingleBlind_dead hχ (hr.inj r) ho H hE hs D jf je) hj
  · obtain rfl := outer_unique hO hE
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at hj
    exact absurd (D _ s hs j jf je) hj

/-- If no robot moves that is no end, and `e` rests, the configuration stays. -/
theorem fiveBothOnCircle_idle (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c t) f)
    (he : ∀ e, Outer o (c t) e → c (t + 1) e = c t e) (hB : ¬ FiveInsideBusy c t) : c (t + 1) = c t := by
  obtain ⟨e, hE⟩ := exists_outer (hr.inj t) f ho
  funext i
  by_cases hO : Outer o (c t) i
  · exact he i hO
  by_cases hi : i = f
  · rw [hi]; exact (fiveManyCircle_ends hχ hr ho H hE).1
  by_contra hno
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H hi hO
  exact hB ⟨i, n1, n2, hno⟩

/-- The rounds in which the end moves. -/
def FiveBothOnCircleEnd (o : ℝ) (c : ℕ → Config n) (k : ℕ) : Prop := ∃ e, Outer o (c k) e ∧ c (k + 1) e ≠ c k e

theorem fiveBothOnCircle_sum (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (d : ℕ) : ∀ t N,
    (∀ k, t ≤ k → k ≤ t + d → FivePairRoundsTop o (c k) f) → FiveBothOnCircleLeft χ col o (c t) f N →
    fiveInsideMoves c t (t + d) ≤ N + 9 * ((Finset.Ico t (t + d)).filter fun k => FiveBothOnCircleEnd o c k).card := by
  induction d with
  | zero => intro t N _ _; simp [fiveInsideMoves]
  | succ d ih =>
    intro t N H h
    have e1 : t + (d + 1) = t + 1 + d := by omega
    have hsum : ∀ Q : ℕ → Prop, ((Finset.Ico t (t + (d + 1))).filter fun k => Q k).card =
        (if Q t then 1 else 0) + ((Finset.Ico (t + 1) (t + 1 + d)).filter fun k => Q k).card := fun Q => by
      simp only [Finset.card_filter]
      rw [e1, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have next := fun M hM => ih (t + 1) M (fun k a b => H k (by omega) (by omega)) hM
    have H0 := H t le_rfl (by omega)
    unfold fiveInsideMoves at next ⊢
    rw [hsum, hsum]
    by_cases hK : FiveBothOnCircleEnd o c t
    · have := next 8 (Or.inl le_rfl)
      rw [ite_eq_left hK]
      split_ifs <;> omega
    have he0 : ∀ e, Outer o (c t) e → c (t + 1) e = c t e := fun e h => by by_contra h'; exact hK ⟨e, h, h'⟩
    rw [ite_eq_right hK]
    by_cases hB : FiveInsideBusy c t
    · obtain ⟨M, hM, h'⟩ := fiveBothOnCircle_round hχ hr hn ho H0 (H (t + 1) (by omega) (by omega)) he0 hB h
      have := next M h'
      rw [ite_eq_left hB]; omega
    · have hs := fiveBothOnCircle_idle hχ hr ho H0 he0 hB
      have := next N (by rw [hs]; exact h)
      rw [ite_eq_right hB]; omega

/-- **Item (3) in part: five robots, `f` alone on top.  If the end `e` moves in `K` rounds, the robots that are no ends move in at most `9 K + 8` rounds**; for
every choice and every schedule.  `K` is not bounded here. -/
theorem fiveBothOnCircle_ends (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k ≤ T → FivePairRoundsTop o (c k) f) :
    fiveInsideMoves c t T ≤ 9 * ((Finset.Ico t T).filter fun k => FiveBothOnCircleEnd o c k).card + 8 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htT
  exact (fiveBothOnCircle_sum hχ hr hn ho d t 8 H (Or.inl le_rfl)).trans_eq (add_comm _ _)

/-- **Item (2): five robots, `f` alone on top, `e` at rest: the robots that are no ends move in at most 8 rounds**; for every choice and every schedule. -/
theorem fiveBothOnCircle_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k ≤ T → FivePairRoundsTop o (c k) f) (he : ∀ k, t ≤ k → k < T → ∀ e, Outer o (c k) e → c (k + 1) e = c k e) :
    fiveInsideMoves c t T ≤ 8 := by
  have h := fiveBothOnCircle_ends hχ hr hn ho htT H
  have h0 : ((Finset.Ico t T).filter fun k => FiveBothOnCircleEnd o c k) = ∅ := Finset.filter_eq_empty_iff.2 fun k hk ⟨e, h1, h2⟩ =>
    h2 (he k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2 e h1)
  rw [h0, Finset.card_empty] at h
  exact h

/-- **No endless run**: with `f` alone on top and `e` at rest from round `t` on, there is a round after which no robot that is no end moves. -/
theorem fiveBothOnCircle_stops (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1)
    (H : ∀ k, t ≤ k → FivePairRoundsTop o (c k) f) (he : ∀ k, t ≤ k → ∀ e, Outer o (c k) e → c (k + 1) e = c k e) :
    ∃ u, ∀ k, u ≤ k → ¬ FiveInsideBusy c k := by
  by_contra hno
  push Not at hno
  have hinf : {k | t ≤ k ∧ FiveInsideBusy c k}.Infinite := Set.infinite_of_forall_exists_gt fun v => by
    obtain ⟨k, h1, h2⟩ := hno (t + v + 1)
    exact ⟨k, ⟨by omega, h2⟩, by omega⟩
  obtain ⟨F, hF, h9⟩ := hinf.exists_subset_card_eq 9
  have h := fiveBothOnCircle_count (T := t + F.sup id + 1) hχ hr hn ho (by omega) (fun k a _ => H k a) (fun k a _ => he k a)
  have hsub : F ⊆ (Finset.Ico t (t + F.sup id + 1)).filter fun k => FiveInsideBusy c k := fun k hk => by
    have h1 := hF hk
    have h2 : k ≤ F.sup id := Finset.le_sup (f := id) hk
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1.1, by omega⟩, h1.2⟩
  have h3 := Finset.card_le_card hsub
  unfold fiveInsideMoves at h
  omega

theorem fiveBothOnCircle_mono {p : Config n} {M : ℕ} (hM : M ≤ N) (h : FiveBothOnCircleLeft χ col o p f M) : FiveBothOnCircleLeft χ col o p f N := by
  rcases h with h | ⟨h, h'⟩ | ⟨e, a, x, y, h1, h2, h3, h4⟩ | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, h'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, a, x, y, h1, h2, h3, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- While `e` rests the number of rounds that are left does not grow. -/
theorem fiveBothOnCircle_keep (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k ≤ T → FivePairRoundsTop o (c k) f) (he : ∀ k, t ≤ k → k < T → ∀ e, Outer o (c k) e → c (k + 1) e = c k e)
    (h : FiveBothOnCircleLeft χ col o (c t) f N) : FiveBothOnCircleLeft χ col o (c T) f N := by
  induction T, htT using Nat.le_induction with
  | base => exact h
  | succ T hT ih =>
    have h1 := ih (fun k a b => H k a (by omega)) fun k a b => he k a (by omega)
    have H0 := H T hT (by omega)
    have he0 := he T hT (by omega)
    by_cases hB : FiveInsideBusy c T
    · obtain ⟨M, hM, h'⟩ := fiveBothOnCircle_round hχ hr hn ho H0 (H (T + 1) (by omega) le_rfl) he0 hB h1
      exact fiveBothOnCircle_mono hM.le h'
    · rw [fiveBothOnCircle_idle hχ hr ho H0 he0 hB]; exact h1

/-- **A state with both low robots on the semicircle is left by a move at most twice while `e` rests, and the second such move is the last move of all.**  A
robot moves in such a state at the rounds `r < K`; then no robot that is no end moves at a round `T > K`. -/
theorem fiveBothOnCircle_twice (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (hrK : r < K) (hKT : K < T)
    (H : ∀ k, r ≤ k → k ≤ T + 1 → FivePairRoundsTop o (c k) f) (he : ∀ k, r ≤ k → k ≤ T → ∀ e, Outer o (c k) e → c (k + 1) e = c k e)
    (hB : FiveInsideBusy c r) (h : FiveSingleBlindBoth o (c r) f) (hB' : FiveInsideBusy c K) (h' : FiveSingleBlindBoth o (c K) f) :
    ¬ FiveInsideBusy c T := fun hT => by
  -- the robot that moves in such a state is a low one
  have mover : ∀ k, r ≤ k → k ≤ T → FiveInsideBusy c k → FiveSingleBlindBoth o (c k) f → ∃ e a x y, Outer o (c k) e ∧ FiveSingleBlindBase (c k) e f a x y ∧
      (FiveBothOnCircleLeft χ col o (c (k + 1)) f 0 ∨
        (6 ≤ fiveSingleBlindRank (c k a) (c k e) (c k x) (c k y) ∧ FiveBothOnCircleLeft χ col o (c (k + 1)) f 6)) := by
    rintro k k1 k2 ⟨j, n1, n2, hj⟩ ⟨e, a, x, y, hE, B, cx, cy⟩
    have H0 := H k k1 (by omega)
    have H1 := H (k + 1) (by omega) (by omega)
    have hee := he k k1 k2 e hE
    have jO : ¬ Outer o (c k) j := by
      rcases ho with rfl | rfl
      · exact n1
      · exact n2
    rcases B.all j with h | h | h | h | h
    · exact absurd (h ▸ (fiveManyCircle_ends hχ hr ho H0 hE).1) hj
    · exact absurd (h ▸ hE) jO
    · have jf : j ≠ f := h ▸ B.af
      exact absurd h (fiveBothOnCircle_near (hr.inj k) H0 hE B jf fun h => hj (fiveManyCircle_still hr ho H0 jf jO h)).1
    · exact ⟨e, a, y, x, hE, B.symm, fiveBothOnCircle_both hχ hr hn ho H0 H1 hE hee B.symm cy cx (h ▸ hj)⟩
    · exact ⟨e, a, x, y, hE, B, fiveBothOnCircle_both hχ hr hn ho H0 H1 hE hee B cx cy (h ▸ hj)⟩
  have zero : ∀ k, r ≤ k → k ≤ T → FiveInsideBusy c k → ¬ FiveBothOnCircleLeft χ col o (c k) f 0 := fun k k1 k2 hk h0 => by
    obtain ⟨M, hM, -⟩ := fiveBothOnCircle_round hχ hr hn ho (H k k1 (by omega)) (H (k + 1) (by omega) (by omega)) (he k k1 k2) hk h0
    omega
  have six : FiveBothOnCircleLeft χ col o (c (r + 1)) f 6 := by
    obtain ⟨_, _, _, _, _, _, g⟩ := mover r le_rfl (by omega) hB h
    rcases g with g | ⟨-, g⟩
    exacts [fiveBothOnCircle_mono (by omega) g, g]
  have sixK := fiveBothOnCircle_keep hχ hr hn ho (show r + 1 ≤ K by omega) (fun k a b => H k (by omega) (by omega)) (fun k a b => he k (by omega) (by omega)) six
  obtain ⟨e, a, x, y, hE, B, g⟩ := mover K (by omega) (by omega) hB' h'
  have last : FiveBothOnCircleLeft χ col o (c (K + 1)) f 0 := by
    refine g.resolve_right fun ⟨g, _⟩ => ?_
    rcases sixK with h | ⟨h, -⟩ | ⟨e', a', x', y', hE', B', h5, -⟩ | h
    · omega
    · omega
    · obtain rfl := outer_unique hE' hE
      have l1 := B.lx
      have l2 := B.ly
      have l3 := B.lev
      have l1' := B'.lx
      have l2' := B'.ly
      have l3' := B'.lev
      have ea : a = a' := by
        rcases B'.all a with h | h | h | h | h
        · exact absurd h B.af
        · exact absurd h B.ae
        · exact h
        · rw [h] at l3; linarith
        · rw [h] at l3; linarith
      subst ea
      have low : ∀ i, i ≠ f → i ≠ e' → i ≠ a → i = x' ∨ i = y' := fun i i1 i2 i3 => by
        rcases B'.all i with h | h | h | h | h
        exacts [absurd h i1, absurd h i2, absurd h i3, Or.inl h, Or.inr h]
      rcases low x B.xf B.xe B.ax.symm with h | h <;> rcases low y B.yf B.ye B.ay.symm with h' | h'
      · exact B.xy (h.trans h'.symm)
      · rw [h, h'] at g; omega
      · rw [h, h', fiveSingleBlind_rank_comm] at g; omega
      · exact B.xy (h.trans h'.symm)
    · exact zero K (by omega) (by omega) hB' (Or.inr (Or.inr (Or.inr h)))
  exact zero T (by omega) le_rfl hT
    (fiveBothOnCircle_keep hχ hr hn ho (show K + 1 ≤ T by omega) (fun k a b => H k (by omega) (by omega)) (fun k a b => he k (by omega) (by omega)) last)

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.FiveBothOnCircle
