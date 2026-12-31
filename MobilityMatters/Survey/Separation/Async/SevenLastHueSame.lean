module

public import MobilityMatters.Survey.Separation.Async.SevenLastHueLast

@[expose] public section

/-!
# Even teams, exactly three colours, C2 with the true colour of last rank: `HueSame` occurs, `n = 10`

Hub task 7839, after 7831 (`SevenLastHueLast.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: item (1) of the task is proved, items (2) and (3) are OPEN.**

## Result

**`HueSame` occurs at a first last step after a rest** (`same_reached`).  For ten robots, three colours and every least move `0 < δ ≤ 1/50` there is an admitted run from idle robots, `RestRooted` at time `0`, and a time `t` with these
properties.  The start is not over up to `t`.  The first last step is at `t`.  Both leaders are on their base columns with their targets.  Follower `6` is called at `t`; its target is `1/4` under its row.  `HueSame` holds at `t`.

So the residual of `SevenLastHueLast.over_or_hueSame` is not empty, and `HueSame` cannot be removed by a proof that it does not occur at such a step.  This does not refute the revision: what follows `t` is not studied.

## The run

The robots `0`, ..., `9` stand on the columns `-9/2`, ..., `9/2`; `0` and `9` are the leaders.  The ranks of the colours are `3 1 2 3 3 | 3 3 2 1 3` (`tri`).  All followers start at height `0`, and the level is `0`.  So the rows are
`-3/2`, `-5/2`, `-7/2` for the ranks `1`, `2`, `3`.

*Signal points* (`sg₁`, ..., `sg₄`).  They are on the circle of radius `1/3` about the level on the base column, inwards and down.  Its angle under the level is `6°`, `30°`, `54°`, `72°` for the true ranks of the four followers of a half, from the nearest
one.  For the wrong rank `3` it is `18°` for the nearest follower and `36°` for the second one.  A follower does not see its own colour, so a leader at a wrong point makes it take rank `3` for its own.

*One half* (robots of the right half).  The leader is over the point of `18°` at height `1/2`, sees nothing sound, and dives (`d1`).  It stops at `18°` and `8` takes the target `-7/2` (`d3`).  The leader stops at the height of `36°`.  Follower `8` stops on its row
`-3/2`.  The leader sees no service there and goes level outwards (`d7`).  It stops at `36°` and `7` takes the target `-7/2` (`d9`).  It goes on to the ray of `54°` and follower `7` stops on its row `-5/2`.  Now the service is sound: it goes to `54°` (`d12`) and calls
`6` truly (`d14`).  The left half does the same with `1`, `2`, `3` (`d5`, `d17`, `d21`, `d23`, `d26`, `d28`); at the start its leader is parked on the ray of `1`, and it looks for its dive while the right leader is on no ray.

*The second follower of rank `3`* is new against the run for eight robots (`SevenLastManyRoot.root_reached`).  From `54°` a leader that sees a sound service would go home before the last follower of its half is called.  So each leader looks at its point of `54°`
while the other one is on no ray (`d19`, `d31`).  It sees no service and goes level outwards, and it is stopped on the ray of `72°`.  Then the right leader calls `5` (`d34`, `d36`) and goes home (`d38`), and the left one calls `4` (`d40`, `d42`) and goes home (`d44`).

*The last step.*  At `t` all followers are on their rows (`late`).  The targets of the four foreign followers `1`, `2`, `7`, `8` are still on `-7/2`, the row of `6` (`late'`); all others rest.  Follower `6` looks, reads its own colour and the level `0`, and is called (`look_last`).
All robots but the foreign followers have the colour of `6`, so there are two foreign followers in each half (`late_pair`) and C1 does not hold (`late_free`).

*Why there is no earlier last step* (`Now`, `no_last`).  Before `t` the left leader is strictly inside.  The state is not over either (`now_open`).

## Status

*Here* means the ten robots with the colours `tri` in the fixed reading `plc r 1 0`, `tgt r 1 0`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`same_reached`** (item 1) | `0 < δ ≤ 1/50`; Here, the start `first` | PROVED: a run is given |
| `to_last`, `run_one`, `run_two`, `run_three` | the same: the run up to the last look, and its three parts | PROVED |
| `Comes.zero`, `Comes.move`, `Comes.look` | the state before is reached (`a : Comes`), the places before and after, and the states after are `Now`; `Comes.move`: a point on the way of `i`; `Comes.look`: `i` is idle, `hd : Dest` (what its look gives), the new target is in its cell, and the place used by the next move is on the way and is the target or at least `δ` away | PROVED |
| `d1`, `d3`, ..., `d44` | none; one look of the run each (the number is the event) | PROVED |
| `look_call`, `look_third`, `look_fourth`, `look_home`, `look_final`, `look_break`, `dest_ex` | one state with `Post` (or `Cells`), the place of the looking robot and the heights in its half | PROVED, one view |
| `serve_on` | any even team (`h : Team`) and the service, leader and ray named in the statement | PROVED, one view |
| `late_step`, `look_last`, `late_views`, `read_of` | none for the first three (the state `late`); `read_of`: all followers seen are on their rows, and one is seen | PROVED, one view |
| `off_iff`, `foreign_iff`, `late_free`, `late_pair`, `late_both` | `ex`, and `ey` where it is named: the places at `t` are `late`, the targets `late'`; `late_pair` also `hβ`: `β` is a base | PROVED, one state |
| `now_open`, `no_last` | `h : Now` (a state of the run); `no_last` also `h' : Now` at `t + 1` and `hr` (a look moves nobody and is made by an idle robot) | PROVED, one state |
| `now_side`, `now_quiet`, `now_in`, `now_on`, `not_clean`, `two_clean` | states of the run | PROVED |
| `blind_off`, `blind_deep`, `no_reach`, `off_up`, `off_low`, `off_call`, `off_mid`, `served_*`, `post_mk`, `sig_at`, `sg₁`, ..., `sg₄`, `nums`, `more`, `sqs`, `stops` and the other lemmas | places and numbers for ten robots, as in the statements | PROVED |
| `tri`, `Side`, `st`, `late`, `late'`, `first`, `Now`, `Served`, `Dest`, `Comes`, `Ends`, `InL`, `InR`, `BL`, `BR`, `Ray`, `Off`, `cA`, `sA`, `cB`, `sB`, `cC`, `sC`, `cD`, `sD`, `tP`, `oB`, `oA` | | DEFINED |
| Item (2): over in time after `HueSame`, or a run with `HueSame` that is never over | | OPEN |
| Item (3): the three joins without `HueSame` | | OPEN, they need (2) |

**No computation.**  No simulation and no search was run for this file.  The run was found by hand, and all statements are proofs.

**Not covered here.**

* **What follows `HueSame`** (item 2): neither that the start is over in time, nor a run that is never over.  This is open for the run given here too; after `t` it is only some fair continuation.
* **The joins without `HueSame`** (item 3).  `SevenLastHueLast.over_or_hueSame`, `over_or_crowdSame` and `over_or_huesSame` stay as they are, with `HueSame` as a residual.
* **`HueSame` for other teams**: `n ≥ 12`, other colourings of ten robots, other starts, `δ > 1/50`.  The run is given for one colouring and one start only.
* **`EightLeft`**, C1 with `n = 8` and three or more colours, and **`StopLeft`**, any palette, as in `SevenLastBareJoin.lean`: not touched.
* A start that is not `RestRooted`; a start with a leader outside.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenLastHueSame

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff at_col on_col shows_lead foll_far sig_point sig_shift)
open SevenRowsNear (foll_of shown)
open SevenPoor (In in_left in_right view_half desc_sig called_step)
open SevenNotRich (points framed_points team)
open SevenSeenInside (seenBy)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Good Norm vis Ext init look_ext move_ext fair_run even_run part_one)
open SevenLastFalls (Views)
open SevenLastHomeOld (r1 r2)
open SevenLastManyRoot renaming pt → inw
open SevenLastManyRoot (Post part_zero way_pt way_v way_h way_f full full' frac wv wh wv' sq_v)
open SevenLastTwoOld (offRows)
open SevenLastManyPlaces (C1)
open SevenLastHueLeft (foreign mem_foreign LastRank)
open SevenLastHueLast (BothLast HueSame)
open SevenSeenService (halfOf mem_half)

/-! ## 1. Ten robots, three colours -/

section ten

/-- The colours, from the left base to the right one: in each half the closest follower has the first colour, the second one the second colour; the two others and the leader have the last one. -/
def tri : Fin 10 → Fin 3 := ![2, 0, 1, 2, 2, 2, 2, 1, 0, 2]

theorem five10 : 5 ≤ 10 := by norm_num
theorem odd10 : ¬ Odd 10 := by decide
theorem half10 : half 10 = 9 / 2 := by unfold half; norm_num
theorem two_hues : ∃ i j : Fin 10, tri i ≠ tri j := by decide
theorem twice : ∀ i : Fin 10, ∃ j, j ≠ i ∧ tri j = tri i := by decide
theorem pal : palette tri = Finset.univ := by unfold palette; decide
theorem card3 : (palette tri).card = 3 := by rw [pal]; rfl
theorem rk0 : rk (palette tri) 0 = 1 := by rw [pal]; unfold rk; decide
theorem rk1 : rk (palette tri) 1 = 2 := by rw [pal]; unfold rk; decide
theorem rk2 : rk (palette tri) 2 = 3 := by rw [pal]; unfold rk; decide
theorem mem3 (a : Fin 3) : a ∈ palette tri := by rw [pal]; exact Finset.mem_univ a
theorem r3 (X : ℝ) : row X 3 = X - 7 / 2 := by unfold row; norm_num
theorem base10 (b : ℝ) : Base 10 b ↔ b = 9 / 2 ∨ b = -(9 / 2) := by rw [base_even odd10, half10]
theorem baseL : Base 10 (-(9 / 2)) := (base10 _).2 (.inr rfl)
theorem baseR : Base 10 (9 / 2) := (base10 _).2 (.inl rfl)
theorem col10 (j : Fin 10) : colOf (Equiv.refl _) j = ((j : ℕ) : ℝ) - 9 / 2 := by show ((j : ℕ) : ℝ) - half 10 = _; rw [half10]
theorem in_l {f : Fin 10} : In (Equiv.refl _) (-(9 / 2)) f ↔ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 := by
  rw [← half10, in_left five10 odd10]; revert f; decide
theorem in_r {f : Fin 10} : In (Equiv.refl _) (9 / 2) f ↔ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 := by
  rw [← half10, in_right five10 odd10]; revert f; decide

theorem fol10 {j : Fin 10} : Fol (Equiv.refl _) j ↔ j ≠ 0 ∧ j ≠ 9 := by
  constructor
  · intro h
    refine ⟨fun h0 => h ?_, fun h0 => h ?_⟩ <;> rw [h0, col10]
    · show Base 10 (((0 : ℕ) : ℝ) - 9 / 2)
      convert baseL using 1; norm_num
    · show Base 10 (((9 : ℕ) : ℝ) - 9 / 2)
      convert baseR using 1; norm_num
  · intro h
    obtain h | h : (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) ∨ (j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) := by revert h; revert j; decide
    · exact (in_l.2 h).1
    · exact (in_r.2 h).1

theorem offs_l {u : ℝ} : offs (-(9 / 2)) u = -(u + 9 / 2) := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]; ring

theorem offs_r {u : ℝ} : offs (9 / 2) u = u - 9 / 2 := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]; ring

theorem cell_l {u : ℝ} (h : -5 ≤ u ∧ u < -(9 / 2) + 1 / 3) : FCol 10 ((0 : Fin 10) : ℕ) u := by
  have e : (((0 : Fin 10) : ℕ) : ℝ) - half 10 = -(9 / 2) := by rw [half10]; show ((0 : ℕ) : ℝ) - 9 / 2 = _; norm_num
  unfold FCol; rw [e]
  exact .inl ⟨baseL, (wide_neg_half (by norm_num)).2 ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem cell_r {u : ℝ} (h : 9 / 2 - 1 / 3 < u ∧ u ≤ 5) : FCol 10 ((9 : Fin 10) : ℕ) u := by
  have e : (((9 : Fin 10) : ℕ) : ℝ) - half 10 = 9 / 2 := by rw [half10]; show ((9 : ℕ) : ℝ) - 9 / 2 = _; norm_num
  unfold FCol; rw [e]
  exact .inl ⟨baseR, (wide_half (by norm_num)).2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- A half: its base `b`, its leader `l`, its followers from the base inwards. -/
def Side (b : ℝ) (l f₁ f₂ f₃ f₄ : Fin 10) : Prop :=
  (b = 9 / 2 ∧ l = 9 ∧ f₁ = 8 ∧ f₂ = 7 ∧ f₃ = 6 ∧ f₄ = 5) ∨ (b = -(9 / 2) ∧ l = 0 ∧ f₁ = 1 ∧ f₂ = 2 ∧ f₃ = 3 ∧ f₄ = 4)

theorem sideR : Side (9 / 2) 9 8 7 6 5 := .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem sideL : Side (-(9 / 2)) 0 1 2 3 4 := .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {b X u v y : ℝ} {l f₁ f₂ f₃ f₄ : Fin 10} {x : Fin 10 → ℝ × ℝ}

theorem Side.base (S : Side b l f₁ f₂ f₃ f₄) : Base 10 b := by
  rcases S with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [baseR, baseL]

theorem Side.sign (S : Side b l f₁ f₂ f₃ f₄) : b ≠ 0 ∧ Real.sign b * Real.sign b = 1 := by
  rcases S with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [Real.sign_of_pos (by norm_num)]; norm_num
  · rw [Real.sign_of_neg (by norm_num)]; norm_num

theorem Side.mem (S : Side b l f₁ f₂ f₃ f₄) {f : Fin 10} : In (Equiv.refl _) b f ↔ f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄ := by
  rcases S with ⟨rfl, -, rfl, rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl, rfl, rfl⟩
  · rw [in_r]; tauto
  · rw [in_l]

theorem Side.hues (S : Side b l f₁ f₂ f₃ f₄) : tri l = 2 ∧ tri f₁ = 0 ∧ tri f₂ = 1 ∧ tri f₃ = 2 ∧ tri f₄ = 2 := by
  rcases S with ⟨-, rfl, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl, rfl⟩ <;> decide

theorem Side.lead (S : Side b l f₁ f₂ f₃ f₄) : l = 0 ∨ l = 9 := by
  rcases S with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide

theorem Side.sq (S : Side b l f₁ f₂ f₃ f₄) : |Real.sign b| = 1 := by
  rcases mul_self_eq_one_iff.1 S.sign.2 with h | h <;> rw [h] <;> norm_num

theorem offs_pt (S : Side b l f₁ f₂ f₃ f₄) : offs b (inw b u v).1 = -u := by
  unfold offs inw
  rw [ite_eq_right S.sign.1]
  linear_combination (-u) * S.sign.2

theorem cols (S : Side b l f₁ f₂ f₃ f₄) : colOf (Equiv.refl _) f₁ = b - Real.sign b * (((0 : ℕ) : ℝ) + 1) ∧ colOf (Equiv.refl _) f₂ = b - Real.sign b * (((1 : ℕ) : ℝ) + 1) ∧
    colOf (Equiv.refl _) f₃ = b - Real.sign b * (((2 : ℕ) : ℝ) + 1) ∧ colOf (Equiv.refl _) f₄ = b - Real.sign b * (((3 : ℕ) : ℝ) + 1) := by
  rcases S with ⟨rfl, -, rfl, rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl, rfl, rfl⟩
  · rw [Real.sign_of_pos (by norm_num), col10, col10, col10, col10]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((8 : ℕ) : ℝ) - 9 / 2 = _; norm_num
    · show ((7 : ℕ) : ℝ) - 9 / 2 = _; norm_num
    · show ((6 : ℕ) : ℝ) - 9 / 2 = _; norm_num
    · show ((5 : ℕ) : ℝ) - 9 / 2 = _; norm_num
  · rw [Real.sign_of_neg (by norm_num), col10, col10, col10, col10]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((1 : ℕ) : ℝ) - 9 / 2 = _; norm_num
    · show ((2 : ℕ) : ℝ) - 9 / 2 = _; norm_num
    · show ((3 : ℕ) : ℝ) - 9 / 2 = _; norm_num
    · show ((4 : ℕ) : ℝ) - 9 / 2 = _; norm_num

theorem dists (S : Side b l f₁ f₂ f₃ f₄) : |colOf (Equiv.refl _) f₁ - b| = 1 ∧ |colOf (Equiv.refl _) f₂ - b| = 2 ∧ |colOf (Equiv.refl _) f₃ - b| = 3 ∧
    |colOf (Equiv.refl _) f₄ - b| = 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := cols S
  rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, S.sq] <;> norm_num

/-- The signal points of the follower at the distance `i + 1` from the base: steps of `π/30`. -/
theorem sig_at (S : Side b l f₁ f₂ f₃ f₄) (i k : ℕ) : sig 10 3 b X (b - Real.sign b * ((i : ℝ) + 1)) k =
    inw b (Real.cos ((3 * i + k) * (Real.pi / 30)) / 3) (X - Real.sin ((3 * i + k) * (Real.pi / 30)) / 3) := by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h1 : |b - Real.sign b * ((i : ℝ) + 1) - b| = (i : ℝ) + 1 ∧ Real.sign (b - Real.sign b * ((i : ℝ) + 1) - b) = -Real.sign b := by
    rcases S with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 9 / 2)]
      rw [show (9 / 2 - 1 * ((i : ℝ) + 1) - 9 / 2 : ℝ) = -((i : ℝ) + 1) by ring, abs_neg, abs_of_pos hi, Real.sign_of_neg (by linarith)]
      exact ⟨rfl, rfl⟩
    · rw [Real.sign_of_neg (by norm_num : (-(9 / 2) : ℝ) < 0)]
      rw [show (-(9 / 2) - -1 * ((i : ℝ) + 1) - -(9 / 2) : ℝ) = (i : ℝ) + 1 by ring, abs_of_pos hi, Real.sign_of_pos hi]
      exact ⟨rfl, by norm_num⟩
  have h2 : ang 10 3 b (b - Real.sign b * ((i : ℝ) + 1)) k = (3 * i + k) * (Real.pi / 30) := by
    unfold ang; rw [h1.1]; push_cast; ring
  unfold sig inw; rw [h2, h1.2]
  exact Prod.ext (by simp only; ring) rfl

/-- `cos (π/10) / 3` and `sin (π/10) / 3`: the signal point of the closest follower for rank `3`; the two numbers in the other order: the one of the fourth follower. -/
def cA : ℝ := Real.cos (Real.pi / 10) / 3
@[inherit_doc cA] def sA : ℝ := Real.sin (Real.pi / 10) / 3
/-- `cos (π/5) / 3` and `sin (π/5) / 3`: the signal point of the second follower for rank `3`; the two numbers in the other order: the one of the third follower. -/
def cB : ℝ := Real.cos (Real.pi / 5) / 3
@[inherit_doc cB] def sB : ℝ := Real.sin (Real.pi / 5) / 3
/-- The true signal point of the closest follower, for rank `1`. -/
def cC : ℝ := Real.cos (Real.pi / 30) / 3
@[inherit_doc cC] def sC : ℝ := Real.sin (Real.pi / 30) / 3
/-- The true signal point of the second follower, for rank `2`. -/
def cD : ℝ := Real.cos (Real.pi / 6) / 3
@[inherit_doc cD] def sD : ℝ := Real.sin (Real.pi / 6) / 3

theorem nums : ((3 / 10 < cA ∧ cA < 1 / 3) ∧ 1 / 10 < sA ∧ sA < 11 / 100) ∧ ((26 / 100 < cB ∧ cB < 27 / 100) ∧ 19 / 100 < sB ∧ sB < 1 / 5) ∧
    cA ^ 2 + sA ^ 2 = 1 / 9 ∧ cB ^ 2 + sB ^ 2 = 1 / 9 := by
  have p := Real.pi_pos
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg _
  have q1 : 2236 / 1000 < √5 := by nlinarith
  have q2 : √5 < 2237 / 1000 := by nlinarith
  have eB := Real.cos_pi_div_five
  have a1 : 0 < Real.sin (Real.pi / 10) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have a2 : 0 < Real.cos (Real.pi / 10) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have a3 : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have e1 := Real.cos_sq (Real.pi / 10)
  rw [show 2 * (Real.pi / 10) = Real.pi / 5 by ring, eB] at e1
  have e2 := Real.sin_sq_add_cos_sq (Real.pi / 10)
  have e3 := Real.sin_sq_add_cos_sq (Real.pi / 5)
  have b1 : 9 / 10 < Real.cos (Real.pi / 10) := by nlinarith
  have b2 : Real.cos (Real.pi / 10) < 1 := by nlinarith
  have b3 : 3 / 10 < Real.sin (Real.pi / 10) := by nlinarith
  have b4 : Real.sin (Real.pi / 10) < 33 / 100 := by nlinarith
  have c1 : 809 / 1000 ≤ Real.cos (Real.pi / 5) := by rw [eB]; linarith
  have c2 : Real.cos (Real.pi / 5) < 81 / 100 := by rw [eB]; linarith
  have b5 : 57 / 100 < Real.sin (Real.pi / 5) := by nlinarith
  have b6 : Real.sin (Real.pi / 5) < 6 / 10 := by nlinarith
  unfold cA sA cB sB
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_, ?_⟩
  · linear_combination (1 / 9) * e2
  · linear_combination (1 / 9) * e3

theorem more : ((cA < cC ∧ cC ≤ 1 / 3) ∧ 0 < sC ∧ sC < sA) ∧ ((cB < cD ∧ cD < cA) ∧ 0 < sD ∧ sD < cD) := by
  have p := Real.pi_pos
  obtain ⟨⟨⟨-, -⟩, h1, h2⟩, ⟨⟨h3, h4⟩, -, -⟩, -, -⟩ := nums
  have a1 : Real.cos (Real.pi / 10) < Real.cos (Real.pi / 30) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a2 : Real.cos (Real.pi / 5) < Real.cos (Real.pi / 6) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a7 : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 10) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a3 : 0 < Real.sin (Real.pi / 30) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have a4 : Real.sin (Real.pi / 30) < Real.sin (Real.pi / 10) := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have a5 := Real.sin_pi_div_six
  have a6 := Real.cos_le_one (Real.pi / 30)
  unfold cA sA cB cC sC cD sD at *
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem sqs : cC ^ 2 + sC ^ 2 = 1 / 9 ∧ cD ^ 2 + sD ^ 2 = 1 / 9 := by
  have e0 := Real.sin_sq_add_cos_sq (Real.pi / 30)
  have e1 := Real.sin_sq_add_cos_sq (Real.pi / 6)
  unfold cC sC cD sD
  exact ⟨by linear_combination (1 / 9) * e0, by linear_combination (1 / 9) * e1⟩

theorem sg₁ (S : Side b l f₁ f₂ f₃ f₄) : sig 10 3 b X (colOf (Equiv.refl _) f₁) 1 = inw b cC (X - sC) ∧ sig 10 3 b X (colOf (Equiv.refl _) f₁) 3 = inw b cA (X - sA) := by
  have h1 := sig_at (X := X) S 0 1
  have h2 := sig_at (X := X) S 0 3
  rw [show (3 * ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (Real.pi / 30) = Real.pi / 30 by push_cast; ring] at h1
  rw [show (3 * ((0 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) * (Real.pi / 30) = Real.pi / 10 by push_cast; ring] at h2
  rw [(cols S).1]
  exact ⟨h1, h2⟩

theorem sg₂ (S : Side b l f₁ f₂ f₃ f₄) : sig 10 3 b X (colOf (Equiv.refl _) f₂) 2 = inw b cD (X - sD) ∧ sig 10 3 b X (colOf (Equiv.refl _) f₂) 3 = inw b cB (X - sB) := by
  have h1 := sig_at (X := X) S 1 2
  have h2 := sig_at (X := X) S 1 3
  rw [show (3 * ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / 30) = Real.pi / 6 by push_cast; ring] at h1
  rw [show (3 * ((1 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) * (Real.pi / 30) = Real.pi / 5 by push_cast; ring] at h2
  rw [(cols S).2.1]
  exact ⟨h1, h2⟩

theorem sg₃ (S : Side b l f₁ f₂ f₃ f₄) : sig 10 3 b X (colOf (Equiv.refl _) f₃) 3 = inw b sB (X - cB) := by
  have h2 := sig_at (X := X) S 2 3
  rw [show (3 * ((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) * (Real.pi / 30) = Real.pi / 2 - Real.pi / 5 by push_cast; ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at h2
  rw [(cols S).2.2.1]
  exact h2

theorem sg₄ (S : Side b l f₁ f₂ f₃ f₄) : sig 10 3 b X (colOf (Equiv.refl _) f₄) 3 = inw b sA (X - cA) := by
  have h2 := sig_at (X := X) S 3 3
  rw [show (3 * ((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) * (Real.pi / 30) = Real.pi / 2 - Real.pi / 10 by push_cast; ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at h2
  rw [(cols S).2.2.2]
  exact h2

/-! ## 2. The places that are not sound -/

/-- The directions of the four true signal points of a half. -/
def Ray (C D : ℝ) : Prop := (C = cC ∧ D = sC) ∨ (C = cD ∧ D = sD) ∨ (C = sB ∧ D = cB) ∨ (C = sA ∧ D = cA)

/-- The place at the distance `u` inside of the base and at the height `y` is on none of the four segments from the base to the true signal points under `0`. -/
def Off (u y : ℝ) : Prop := ∀ t, 0 ≤ t → t ≤ 1 → ∀ C D, Ray C D → u = t * C → -y = t * D → False

theorem ray_num {C D : ℝ} (h : Ray C D) : 0 < D ∧ C ^ 2 + D ^ 2 = 1 / 9 := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, n1, n2⟩ := nums
  obtain ⟨⟨-, m1, -⟩, -, m2, -⟩ := more
  obtain ⟨n3, n4⟩ := sqs
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨m1, n3⟩, ⟨m2, n4⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩]

theorem off_up : Off u (1 / 2) := fun t t0 _ C D h _ e => by linarith [mul_nonneg t0 (ray_num h).1.le]

theorem off_low : Off cA (-sB) := fun t t0 t1 C D h e1 e2 => by
  obtain ⟨⟨-, a3, a4⟩, ⟨-, b3, b4⟩, n1, -⟩ := nums
  have h2 := (ray_num h).2
  have e3 : cA ^ 2 + (- -sB) ^ 2 = t ^ 2 * (C ^ 2 + D ^ 2) := by rw [e2, e1]; ring
  rw [h2] at e3
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0 t1
  nlinarith

theorem off_call : Off cA (-sA) := fun t t0 t1 C D h e1 e2 => by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, n1, n2⟩ := nums
  obtain ⟨⟨⟨m0, -⟩, -⟩, ⟨-, m2⟩, -⟩ := more
  have h2 := (ray_num h).2
  have e3 : cA ^ 2 + (- -sA) ^ 2 = t ^ 2 * (C ^ 2 + D ^ 2) := by rw [e2, e1]; ring
  rw [h2, neg_neg, n1] at e3
  have h3 : (t - 1) * (t + 1) = 0 := by linear_combination (-9) * e3
  have h4 : t = 1 := by rcases mul_eq_zero.1 h3 with h | h <;> linarith
  rw [h4, one_mul] at e1
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith

theorem off_mid : Off (3 / 20) (-cB) := fun t t0 t1 C D h e1 e2 => by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, n1, n2⟩ := nums
  obtain ⟨⟨⟨m0, m0'⟩, m1, m1'⟩, ⟨m2, -⟩, m3, m4⟩ := more
  have e3 : 3 / 20 * D = cB * C := by
    have e2 : cB = t * D := by linarith
    calc 3 / 20 * D = t * C * D := by rw [← e1]
      _ = t * D * C := by ring
      _ = cB * C := by rw [← e2]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith

/-- In a service the leader is at most `1/3` from the height. -/
theorem lead_abs {Y : ℝ} {j : Fin 10} {S : GridView 3} (hl : Leads x b l) (hV : Shows tri x j v S) (hX : InService 10 (palette tri) S Y) : |(x l).2 - v - Y| ≤ 1 / 3 := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  rcases hX.2.2 b hl.1 _ hcS hl.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
  · have h : (x l).2 - v = Y := congrArg Prod.snd h
    rw [h, sub_self, abs_zero]; norm_num
  · have e2 : (x l).2 - v - Y = s * ((sigOf 10 (palette tri) b Y q).2 - Y) := e2
    have e3 : (sigOf 10 (palette tri) b Y q).2 - Y = -(Real.sin (ang 10 (palette tri).card b q.1.1 (rk (palette tri) q.2)) / 3) := by unfold sigOf sig; ring
    rw [e2, e3, abs_mul, abs_of_nonneg s0, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.abs_sin_le_one (ang 10 (palette tri).card b q.1.1 (rk (palette tri) q.2))
    have h2 := abs_nonneg (Real.sin (ang 10 (palette tri).card b q.1.1 (rk (palette tri) q.2)))
    nlinarith

/-- A follower on the side of `b` is in the half of `b`, if the leader is near. -/
theorem in_of (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (nearl : Near (x l).1 b) {k : Fin 10} (hf : Foll 10 (x k).1) (ho : Own b (x k).1) :
    In (Equiv.refl (Fin 10)) b k := by
  by_cases hin : Fol (Equiv.refl (Fin 10)) k
  · exact ⟨hin, by rw [at_col five10 hc hin] at ho; exact ho⟩
  exfalso
  have hk2 : Leads x (colOf (Equiv.refl _) k) k := (Settle.lead_iff five10 hc).2 ⟨not_not.1 hin, rfl⟩
  generalize colOf (Equiv.refl _) k = b' at hk2
  have same : b' = b → False := fun e => by
    rw [e] at hk2
    obtain rfl := Settle.lead_one five10 hc hl hk2
    exact hf b hl.1 nearl
  have hw := hk2.2
  unfold Own at ho
  rcases (base10 _).1 hk2.1 with rfl | rfl <;> rcases (base10 _).1 hl.1 with rfl | rfl
  · exact same rfl
  · linarith [((wide_half (by norm_num)).1 hw).1]
  · linarith [((wide_neg_half (by norm_num)).1 hw).1]
  · exact same rfl

theorem near_pt (S : Side b l f₁ f₂ f₃ f₄) (u0 : 0 ≤ u) (u1 : u < 1 / 3) : Near (inw b u v).1 b := by
  unfold Near inw
  rw [show b - Real.sign b * u - b = -(Real.sign b * u) by ring, abs_neg, abs_mul, S.sq, abs_of_nonneg u0]; linarith

/-- A leader off the four segments does not reach the height `0`. -/
theorem no_reach (S : Side b l f₁ f₂ f₃ f₄) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = inw b u y) (hu : 0 < u ∧ u < 1 / 3) (ho : Off u y)
    {j : Fin 10} (nj : ∀ f, In (Equiv.refl (Fin 10)) b f → f ≠ j) {W : GridView 3} (hV : Shows tri x j v W) {Y : ℝ} (eY : 0 - v = Y) :
    ¬ Reach 10 (palette tri) W b Y ((x l).1, (x l).2 - v) := by
  obtain ⟨-, u1, u2, u3, u4⟩ := S.hues
  have ab : (x l).1 = b - Real.sign b * u := by rw [h]; rfl
  have yy : (x l).2 = y := by rw [h]; rfl
  rintro (h4 | ⟨p, hp, hf, how, ⟨t, t0, t1, h4, h5⟩, -⟩)
  · have h4 := congrArg Prod.fst h4
    have h4 : (x l).1 = b := h4
    rw [ab] at h4
    have h5 : Real.sign b * u = 0 := by linarith
    have : u = 0 := by linear_combination Real.sign b * h5 - u * S.sign.2
    linarith [hu.1]
  obtain ⟨k, hk, hkc⟩ := hV.back p hp
  have hpi : p.1.1 = (x k).1 := by rw [hk]
  rw [hpi] at hf how
  have hkf := in_of hc hl (by rw [h]; exact near_pt S hu.1.le hu.2) hf how
  have hp2 : p.2 = tri k := hkc ((fol_iff five10 hc).1 hkf.1) (nj k hkf)
  have h4 : (x l).1 - b = t * ((sigOf 10 (palette tri) b Y p).1 - b) := h4
  have h5 : (x l).2 - v - Y = t * ((sigOf 10 (palette tri) b Y p).2 - Y) := h5
  have so : sigOf 10 (palette tri) b Y p = sig 10 3 b Y (colOf (Equiv.refl _) k) (rk (palette tri) (tri k)) := by
    unfold sigOf; rw [hpi, hp2, at_col five10 hc hkf.1, card3]
  have key : ∀ C D : ℝ, sigOf 10 (palette tri) b Y p = inw b C (Y - D) → Ray C D → False := fun C D e hR => by
    rw [e] at h4 h5
    have h4 : (x l).1 - b = t * (b - Real.sign b * C - b) := h4
    have h5 : (x l).2 - v - Y = t * (Y - D - Y) := h5
    rw [ab] at h4; rw [yy] at h5
    exact ho t t0 t1 C D hR (by linear_combination (-Real.sign b) * h4 - (u - t * C) * S.sign.2) (by linear_combination eY - h5)
  rcases S.mem.1 hkf with rfl | rfl | rfl | rfl
  · rw [u1, rk0, (sg₁ S).1] at so; exact key _ _ so (.inl ⟨rfl, rfl⟩)
  · rw [u2, rk1, (sg₂ S).1] at so; exact key _ _ so (.inr (.inl ⟨rfl, rfl⟩))
  · rw [u3, rk2, sg₃ S] at so; exact key _ _ so (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · rw [u4, rk2, sg₄ S] at so; exact key _ _ so (.inr (.inr (.inr ⟨rfl, rfl⟩)))

/-- **A leader inside, off the four segments**, while the fourth follower of its half is at height `0`: not sound for the true colours. -/
theorem blind_off (S : Side b l f₁ f₂ f₃ f₄) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = inw b u y) (hu : sA < u ∧ u < 1 / 3) (hy : y ≤ 1 / 2) (ho : Off u y) (h4 : (x f₄).2 = 0)
    {j : Fin 10} (hj : j = 0 ∨ j = 9) {W : GridView 3} (hV : Shows tri x j v W) : ¬ Sound 10 (palette tri) W := by
  obtain ⟨⟨-, a3, -⟩, -⟩ := nums
  obtain ⟨-, -, -, -, u4⟩ := S.hues
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  have i4 : In (Equiv.refl (Fin 10)) b f₄ := S.mem.2 (.inr (.inr (.inr rfl)))
  have nj : ∀ f, In (Equiv.refl (Fin 10)) b f → f ≠ j := fun f hf e => by
    have := fol10.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  have mm := shown five10 hc hV i4.1 (nj _ i4)
  rintro ⟨-, Y, hX⟩
  obtain ⟨h1, h2⟩ := view_half S.sign.1 hl neg hV hX
  have yy : (x l).2 = y := by rw [h]; rfl
  rw [yy, abs_le] at h1
  have R4 : row Y (rk (palette tri) (tri f₄)) = Y - 7 / 2 := by rw [u4, rk2, r3]
  have eY : 0 - v = Y := by
    rcases h2 _ mm (foll_of five10 hc i4.1) with (h5 | h5) | h5
    · have h5 : (x f₄).2 - v = Y := h5; rw [← h5, h4]
    · have h5 : (x f₄).2 - v = row Y (rk (palette tri) (tri f₄)) := h5
      rw [R4, h4] at h5; linarith [h1.1, h1.2]
    · have h5 := desc_sig five10 hc hl i4 hV rfl h5
      have h5 : ((x l).1, (x l).2 - v) = sig 10 (palette tri).card b Y (colOf (Equiv.refl _) f₄) (rk (palette tri) (tri f₄)) := h5
      rw [u4, rk2, card3, sg₄ S] at h5
      have h6 := congrArg Prod.fst h5
      have h6 : (x l).1 = (inw b sA (Y - cA)).1 := h6
      have h7 := offs_pt (u := sA) (v := Y - cA) S
      rw [← h6, h, offs_pt S] at h7
      linarith [hu.1]
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all l
    exact no_reach S hc hl h ⟨by linarith [hu.1], hu.2⟩ ho nj hV eY (hX.2.2 b hl.1 _ hcS hl.2)
  · have h5 := SevenRowsNear.sig_right S.sign.1 hV hX hl neg _ mm (foll_of five10 hc i4.1)
    have h5 : (x f₄).2 - v = row Y (rk (palette tri) (tri f₄)) := h5
    rw [R4, h4] at h5; linarith

/-- **The closest follower `3/4` below its row `-3/2`**, with the next one at `0` or on its row `-5/2` and its leader at `-1/3` or higher: not sound. -/
theorem blind_deep (S : Side b l f₁ f₂ f₃ f₄) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h1 : (x f₁).2 = -(9 / 4)) (h2 : (x f₂).2 = 0 ∨ (x f₂).2 = -(5 / 2)) (h : -(1 / 3) ≤ (x l).2)
    {j : Fin 10} (hj : j = 0 ∨ j = 9) {W : GridView 3} (hV : Shows tri x j v W) : ¬ Sound 10 (palette tri) W := by
  obtain ⟨-, u1, u2, -⟩ := S.hues
  have i1 : In (Equiv.refl (Fin 10)) b f₁ := S.mem.2 (.inl rfl)
  have i2 : In (Equiv.refl (Fin 10)) b f₂ := S.mem.2 (.inr (.inl rfl))
  have nj : ∀ f, In (Equiv.refl (Fin 10)) b f → f ≠ j := fun f hf e => by
    have := fol10.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  have m1 := shown five10 hc hV i1.1 (nj _ i1)
  have m2 := shown five10 hc hV i2.1 (nj _ i2)
  rintro ⟨-, Y, hX | hX⟩
  · have h3 := abs_le.1 (lead_abs hl hV hX)
    rcases hX.2.1 _ m1 (foll_of five10 hc i1.1) with (h4 | h4) | ⟨-, -, -, ⟨h4, -⟩, -⟩
    · have h4 : (x f₁).2 - v = Y := h4; rw [h1] at h4; linarith [h3.1, h3.2]
    · have h4 : (x f₁).2 - v = row Y (rk (palette tri) (tri f₁)) := h4
      rw [u1, rk0, r1, h1] at h4; linarith [h3.1, h3.2]
    · have h4 : row Y (rk (palette tri) (tri f₁)) < (x f₁).2 - v := h4
      rw [u1, rk0, r1, h1] at h4; linarith [h3.1, h3.2]
  · have h3 := (hX.1 _ m1 (foll_of five10 hc i1.1)).1
    have h4 := (hX.1 _ m2 (foll_of five10 hc i2.1)).1
    have h3 : |(x f₁).2 - v - row Y (rk (palette tri) (tri f₁))| ≤ 1 / 4 := h3
    have h4 : |(x f₂).2 - v - row Y (rk (palette tri) (tri f₂))| ≤ 1 / 4 := h4
    rw [u1, rk0, r1, h1, abs_le] at h3
    rw [u2, rk1, r2, abs_le] at h4
    rcases h2 with h2 | h2 <;> rw [h2] at h4 <;> linarith [h3.1, h3.2, h4.1, h4.2]

end ten

section ten

variable {b X u v y : ℝ} {l f₁ f₂ f₃ f₄ : Fin 10} {x : Fin 10 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈' : ℝ}

/-! ## 3. The states of the run -/

/-- The leaders are at their bases. -/
def Ends (L R : ℝ × ℝ) : Prop := (-5 ≤ L.1 ∧ L.1 < -(9 / 2) + 1 / 3) ∧ 9 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 5

/-- Places (or targets): the leaders at `L` and `R`, the followers `1` to `8` at the heights `h₁` to `h₈`. -/
def st (L R : ℝ × ℝ) (h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ : ℝ) : Fin 10 → ℝ × ℝ :=
  ![L, (-(7 / 2), h₁), (-(5 / 2), h₂), (-(3 / 2), h₃), (-(1 / 2), h₄), (1 / 2, h₅), (3 / 2, h₆), (5 / 2, h₇), (7 / 2, h₈), R]

theorem upd_l (v : ℝ × ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 0 v = st v R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ := by funext j; fin_cases j <;> rfl
theorem upd_r (v : ℝ × ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 9 v = st L v h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ := by funext j; fin_cases j <;> rfl
theorem upd_1 (z : ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 1 (-(7 / 2), z) = st L R z h₂ h₃ h₄ h₅ h₆ h₇ h₈ := by funext j; fin_cases j <;> rfl
theorem upd_2 (z : ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 2 (-(5 / 2), z) = st L R h₁ z h₃ h₄ h₅ h₆ h₇ h₈ := by funext j; fin_cases j <;> rfl
theorem upd_3 (z : ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 3 (-(3 / 2), z) = st L R h₁ h₂ z h₄ h₅ h₆ h₇ h₈ := by funext j; fin_cases j <;> rfl
theorem upd_4 (z : ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 4 (-(1 / 2), z) = st L R h₁ h₂ h₃ z h₅ h₆ h₇ h₈ := by funext j; fin_cases j <;> rfl
theorem upd_5 (z : ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 5 (1 / 2, z) = st L R h₁ h₂ h₃ h₄ z h₆ h₇ h₈ := by funext j; fin_cases j <;> rfl
theorem upd_6 (z : ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 6 (3 / 2, z) = st L R h₁ h₂ h₃ h₄ h₅ z h₇ h₈ := by funext j; fin_cases j <;> rfl
theorem upd_7 (z : ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 7 (5 / 2, z) = st L R h₁ h₂ h₃ h₄ h₅ h₆ z h₈ := by funext j; fin_cases j <;> rfl
theorem upd_8 (z : ℝ) : Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) 8 (7 / 2, z) = st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ z := by funext j; fin_cases j <;> rfl

theorem st_l : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 0 = L := rfl
theorem st_r : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 9 = R := rfl
theorem st_1 : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 1 = (-(7 / 2), h₁) := rfl
theorem st_2 : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 2 = (-(5 / 2), h₂) := rfl
theorem st_3 : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 3 = (-(3 / 2), h₃) := rfl
theorem st_4 : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 4 = (-(1 / 2), h₄) := rfl
theorem st_5 : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 5 = (1 / 2, h₅) := rfl
theorem st_6 : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 6 = (3 / 2, h₆) := rfl
theorem st_7 : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 7 = (5 / 2, h₇) := rfl
theorem st_8 : st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ 8 = (7 / 2, h₈) := rfl

theorem cells_st (h : Ends L R) : Cells (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) (Equiv.refl _) := fun j => by
  by_cases h0 : j = 0
  · subst h0; exact cell_l h.1
  by_cases h9 : j = 9
  · subst h9; exact cell_r h.2
  refine .inr ⟨fol10.2 ⟨h0, h9⟩, ?_⟩
  have h := col10 j
  unfold colOf at h
  rw [h]
  fin_cases j
  · exact absurd rfl h0
  · show (-(7 / 2) : ℝ) = ((1 : ℕ) : ℝ) - 9 / 2; norm_num
  · show (-(5 / 2) : ℝ) = ((2 : ℕ) : ℝ) - 9 / 2; norm_num
  · show (-(3 / 2) : ℝ) = ((3 : ℕ) : ℝ) - 9 / 2; norm_num
  · show (-(1 / 2) : ℝ) = ((4 : ℕ) : ℝ) - 9 / 2; norm_num
  · show (1 / 2 : ℝ) = ((5 : ℕ) : ℝ) - 9 / 2; norm_num
  · show (3 / 2 : ℝ) = ((6 : ℕ) : ℝ) - 9 / 2; norm_num
  · show (5 / 2 : ℝ) = ((7 : ℕ) : ℝ) - 9 / 2; norm_num
  · show (7 / 2 : ℝ) = ((8 : ℕ) : ℝ) - 9 / 2; norm_num
  · exact absurd rfl h9

theorem Side.leads (S : Side b l f₁ f₂ f₃ f₄) (hc : Cells x (Equiv.refl _)) : Leads x b l := by
  refine (Settle.lead_iff five10 hc).2 ⟨S.base, ?_⟩
  rw [half10]
  rcases S with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · show _ = ((9 : ℕ) : ℝ) - 9 / 2; norm_num
  · show _ = ((0 : ℕ) : ℝ) - 9 / 2; norm_num

theorem lead_or (hc : Cells x (Equiv.refl _)) {β : ℝ} {p : Fin 10} (hp : Leads x β p) : (β = 9 / 2 ∧ p = 9) ∨ (β = -(9 / 2) ∧ p = 0) := by
  rcases (base10 β).1 hp.1 with rfl | rfl
  · exact .inl ⟨rfl, Settle.lead_one five10 hc hp (sideR.leads hc)⟩
  · exact .inr ⟨rfl, Settle.lead_one five10 hc hp (sideL.leads hc)⟩

/-- The left leader strictly inside. -/
def InL (L : ℝ × ℝ) : Prop := -(9 / 2) < L.1 ∧ L.1 < -(9 / 2) + 1 / 3
/-- The right leader inside or on its base column. -/
def InR (R : ℝ × ℝ) : Prop := 9 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 9 / 2

theorem ends_of (hL : InL L) (hR : InR R) : Ends L R := ⟨⟨by linarith [hL.1], hL.2⟩, hR.1, by linarith [hR.2]⟩

/-- The bases with the height `0`. -/
def BL : ℝ × ℝ := (-(9 / 2), 0)
@[inherit_doc BL] def BR : ℝ × ℝ := (9 / 2, 0)

theorem inR_BR : InR BR := by unfold InR BR; constructor <;> norm_num
theorem ends_B : Ends BL BR := by unfold Ends BL BR; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

/-- **The places of the last step**, and the targets before it. -/
abbrev late : Fin 10 → ℝ × ℝ := st BL BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))
@[inherit_doc late] abbrev late' : Fin 10 → ℝ × ℝ := st BL BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))

theorem pt_R : inw (9 / 2) u v = (9 / 2 - u, v) := by unfold inw; rw [Real.sign_of_pos (by norm_num), one_mul]
theorem pt_L : inw (-(9 / 2)) u v = (-(9 / 2) + u, v) := by unfold inw; rw [Real.sign_of_neg (by norm_num)]; exact Prod.ext (by simp only; ring) rfl

theorem inL_pt (u0 : 0 < u) (u1 : u < 1 / 3) : InL (inw (-(9 / 2)) u v) := by rw [pt_L]; unfold InL; constructor <;> simp only <;> linarith
theorem inR_pt (u0 : 0 ≤ u) (u1 : u < 1 / 3) : InR (inw (9 / 2) u v) := by rw [pt_R]; unfold InR; constructor <;> simp only <;> linarith

/-- **The states up to the last step**: (one) the right leader inside at the distance `cA`, before the first call; (two) follower `8` has the target `-7/2`, and the left leader is strictly inside; (last) the state of
the last step. -/
inductive Now : (Fin 10 → ℝ × ℝ) × (Fin 10 → ℝ × ℝ) → Prop
  | one {L L' R' : ℝ × ℝ} {y h₁ h₂ h₃ h₄ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈' : ℝ} (hL : InL L) (hy : y ≤ 1 / 2) (ho : Off cA y) :
      Now (st L (inw (9 / 2) cA y) h₁ h₂ h₃ h₄ 0 h₆ h₇ h₈, st L' R' h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈')
  | two {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' : ℝ} (hL : InL L) (hR : InR R) (hb : R.1 = 9 / 2 → R' = R) (hr : -(1 / 3) ≤ R.2)
      (h7 : h₇ = 0 ∨ h₇ = -(5 / 2)) (h8 : h₈ = 0 ∨ h₈ = -(3 / 2)) : Now (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, st L' R' h₁' h₂' h₃' h₄' h₅' h₆' h₇' (-(7 / 2)))
  | last : Now (late, late')

theorem now_side {q : (Fin 10 → ℝ × ℝ) × (Fin 10 → ℝ × ℝ)} (h : Now q) : Cells q.1 (Equiv.refl _) ∧ ((offs (-(9 / 2)) (q.1 0).1 < 0 ∧ offs (9 / 2) (q.1 9).1 ≤ 0) ∨ (q = (late, late'))) := by
  obtain ⟨⟨⟨c0, c1⟩, -⟩, -⟩ := nums
  rcases h with ⟨hL, -, -⟩ | ⟨hL, hR, -, -, -, -⟩ | _
  · refine ⟨cells_st (ends_of hL (inR_pt (by linarith) c1)), .inl ⟨?_, ?_⟩⟩
    · rw [offs_l]; exact neg_lt_zero.2 (by have := hL.1; exact neg_lt_iff_pos_add.1 this)
    · show offs (9 / 2) (inw _ _ _).1 ≤ 0
      rw [offs_pt sideR]; linarith
  · refine ⟨cells_st (ends_of hL hR), .inl ⟨?_, ?_⟩⟩
    · rw [offs_l]; exact neg_lt_zero.2 (by have := hL.1; exact neg_lt_iff_pos_add.1 this)
    · rw [offs_r]; exact sub_nonpos.2 hR.2
  · exact ⟨cells_st ends_B, .inr rfl⟩

/-- What a last step says of a state. -/
theorem now_quiet {q : (Fin 10 → ℝ × ℝ) × (Fin 10 → ℝ × ℝ)} (h : Now q) : ((q.1 0).1 = -(9 / 2) → q = (late, late')) ∧
    ((q.1 0).1 = -(9 / 2) → q.2 0 = q.1 0) ∧ ((q.1 9).1 = 9 / 2 → q.2 9 = q.1 9) := by
  obtain ⟨⟨⟨c0, c1⟩, -⟩, -⟩ := nums
  rcases h with ⟨hL, -, -⟩ | ⟨hL, hR, hb', -, -, -⟩ | _
  · refine ⟨fun h => absurd h hL.1.ne', fun h => absurd h hL.1.ne', fun h => ?_⟩
    have h : (inw (9 / 2) cA _).1 = 9 / 2 := h
    rw [pt_R] at h
    have h : 9 / 2 - cA = 9 / 2 := h
    linarith
  · exact ⟨fun h => absurd h hL.1.ne', fun h => absurd h hL.1.ne', fun h => hb' h⟩
  · exact ⟨fun _ => rfl, fun _ => by show late' 0 = late 0; unfold late late'; rw [st_l, st_l], fun _ => by show late' 9 = late 9; unfold late late'; rw [st_r, st_r]⟩

end ten

section ten

variable {b X u v y : ℝ} {l f₁ f₂ f₃ f₄ : Fin 10} {x : Fin 10 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈' : ℝ}

variable {δ : ℝ} {x₀ : Fin 10 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five10 twice δ x₀ h₀} {t : ℕ}

/-- A clean state is sound at every mixture of places and targets. -/
theorem not_clean {x y z : Fin 10 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (s : Fin 10 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 3), Shows tri z 0 0 S → ¬ Sound 10 (palette tri) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) tri := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 10, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨tri j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

/-- With follower `8` on its way to `-7/2` the state is not clean. -/
theorem two_clean (hE : Ends L R) (hr : -(1 / 3) ≤ R.2) (h7 : h₇ = 0 ∨ h₇ = -(5 / 2)) (h8 : h₈ = 0 ∨ h₈ = -(3 / 2))
    (ex : plc r 1 0 t = st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) (ey : tgt r 1 0 t = st L' R' h₁' h₂' h₃' h₄' h₅' h₆' h₇' (-(7 / 2))) : ¬ Clean 1 0 (r.posAt t) (aimAt r t) tri := by
  have hc : Cells (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ (-(9 / 4))) (Equiv.refl _) := cells_st hE
  refine not_clean (z := st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ (-(9 / 4))) ex ey (fun i => if i = 8 then (if h₈ = 0 then 9 / 14 else 3 / 8) else 0) (fun i => by split_ifs <;> norm_num) (fun i => ?_)
    (fun S hV => blind_deep sideR hc (sideR.leads hc) rfl h7 hr (.inl rfl) hV)
  by_cases hi : i = 8
  · subst hi
    rw [ite_eq_left rfl]
    show partWay (7 / 2, h₈) (7 / 2, -(7 / 2)) _ = (7 / 2, -(9 / 4))
    unfold partWay
    rcases h8 with rfl | rfl
    · rw [ite_eq_left rfl]; refine Prod.ext ?_ ?_ <;> norm_num
    · rw [ite_eq_right (by norm_num)]; refine Prod.ext ?_ ?_ <;> norm_num
  · rw [ite_eq_right hi, part_zero, ← upd_8 (L := L) (R := R) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h₆ := h₆) (h₇ := h₇) (h₈ := h₈) (-(9 / 4)), Function.update_of_ne hi]

theorem now_open (h : Now (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨⟨⟨c0, c1⟩, -, c3⟩, -⟩ := nums
  obtain ⟨hc, hs⟩ := now_side h
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := hc
  have l0 := sideL.leads hc
  have l9 := sideR.leads hc
  have o0 : offs (-(9 / 2)) (plc r 1 0 t 0).1 ≤ 0 := by
    rcases hs with h | h
    · exact h.1.le
    · have : plc r 1 0 t = late := congrArg Prod.fst h
      rw [this, offs_l]; show -((-(9 / 2) : ℝ) + 9 / 2) ≤ 0; norm_num
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with ⟨hL, hy, ho⟩ | ⟨hL, hR, hb, hr, h7, h8⟩ | _
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      rw [show plc r 1 0 t = _ from ex] at hc l9
      exact not_clean ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _)
        (fun S hV => blind_off sideR hc l9 rfl ⟨by linarith, c1⟩ hy ho rfl (.inl rfl) hV) hC
    · exact two_clean (ends_of hL hR) hr h7 h8 (congrArg Prod.fst e) (congrArg Prod.snd e) hC
    · exact two_clean ends_B (by unfold BR; norm_num) (.inr rfl) (.inr rfl) (congrArg Prod.fst e) (congrArg Prod.snd e) hC
  · have h : offs (-(9 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    linarith
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases hs with ⟨h1, -⟩ | h
    · exact absurd (hA.2.1 _ _ l0).1.1 (not_le.2 h1)
    · have ex : plc r 1 0 t = late := congrArg Prod.fst h
      obtain ⟨b, l, hl, hne⟩ := hA.2.2
      rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ex] at hne <;> exact hne rfl

/-- **There is no last step in these states.** -/
theorem no_last (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (h : Now (plc r 1 0 t, tgt r 1 0 t))
    (h' : Now (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := (now_side h).1
  have k := now_quiet h
  have k' := now_quiet h'
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have h0 : (plc r 1 0 t 0).1 = -(9 / 2) := hall _ _ (sideL.leads hc)
    have e1 : tgt r 1 0 t = late' := congrArg Prod.snd (k.1 h0)
    have e2 : tgt r 1 0 (t + 1) = late' := congrArg Prod.snd (k'.1 (by rw [← h0]; exact congrArg (fun z => (z 0).1) a1))
    exact hne (by rw [e2, ← e1]; exact a2)
  · obtain ⟨a1, -⟩ := hr p hl
    have k2 := k'.2
    simp only at k2
    rw [a1] at k2
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (k2.2 hb)
    · exact hne (k2.1 hb)

end ten

section ten

variable {b X u v y : ℝ} {l f₁ f₂ f₃ f₄ : Fin 10} {x : Fin 10 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈' : ℝ}

/-! ## 4. The looks of the run -/

/-- **One half of a service** under `0` for the colours `κ`: its leader is on the ray of `u`. -/
def Served (κ : Fin 10 → Fin 3) (x : Fin 10 → ℝ × ℝ) (b : ℝ) (l f₁ f₂ f₃ f₄ : Fin 10) : Prop :=
  ∃ u s, 0 ≤ s ∧ s ≤ 1 ∧ (u = f₁ ∨ u = f₂ ∨ u = f₃ ∨ u = f₄) ∧ x l = onWay b 0 (sig 10 3 b 0 (colOf (Equiv.refl _) u) (rk (palette tri) (κ u))) s ∧
    (∀ f, f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄ → |colOf (Equiv.refl _) f - b| < |colOf (Equiv.refl _) u - b| → (x f).2 = row 0 (rk (palette tri) (κ f))) ∧
    ∀ f, f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄ → (x f).2 = 0 ∨ (x f).2 = row 0 (rk (palette tri) (κ f))

theorem post_mk {κ : Fin 10 → Fin 3} (hc : Cells x (Equiv.refl _)) (two : ∃ f g : Fin 10, (f ≠ 0 ∧ f ≠ 9) ∧ (g ≠ 0 ∧ g ≠ 9) ∧ κ f ≠ κ g)
    (HL : Served κ x (-(9 / 2)) 0 1 2 3 4) (HR : Served κ x (9 / 2) 9 8 7 6 5) : Post (Equiv.refl _) tri κ 0 x := by
  have key : ∀ {b l f₁ f₂ f₃ f₄}, Side b l f₁ f₂ f₃ f₄ → Served κ x b l f₁ f₂ f₃ f₄ → ∃ l u s, Leads x b l ∧ In (Equiv.refl _) b u ∧ 0 ≤ s ∧ s ≤ 1 ∧
      x l = onWay b 0 (sig 10 (palette tri).card b 0 (colOf (Equiv.refl _) u) (rk (palette tri) (κ u))) s ∧
      (∀ f, In (Equiv.refl _) b f → |colOf (Equiv.refl _) f - b| < |colOf (Equiv.refl _) u - b| → (x f).2 = row 0 (rk (palette tri) (κ f))) ∧
      ∀ f, In (Equiv.refl _) b f → (x f).2 = 0 ∨ (x f).2 = row 0 (rk (palette tri) (κ f)) := fun {b l f₁ f₂ f₃ f₄} S ⟨u, s, s0, s1, hu, h, h1, h2⟩ =>
    ⟨l, u, s, S.leads hc, S.mem.2 hu, s0, s1, by rw [card3]; exact h, fun f hf => h1 f (S.mem.1 hf), fun f hf => h2 f (S.mem.1 hf)⟩
  refine ⟨hc, fun j => mem3 _, ?_, fun b hb => ?_⟩
  · obtain ⟨f, g, hf, hg, h⟩ := two
    exact ⟨f, g, fol10.2 hf, fol10.2 hg, h⟩
  · rcases (base10 b).1 hb with rfl | rfl
    exacts [key sideR HR, key sideL HL]

section served

variable {κ : Fin 10 → Fin 3} (S : Side b l f₁ f₂ f₃ f₄)
include S

/-- The leader is on the ray of the closest follower for the colour that `κ` gives it, and all followers of the half are at `0`. -/
theorem served_flat {s C D : ℝ} {k : ℕ} (hk : rk (palette tri) (κ f₁) = k) (hs : sig 10 3 b 0 (colOf (Equiv.refl _) f₁) k = inw b C (0 - D)) (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : x l = inw b (s * C) (-(s * D)))
    (h1 : (x f₁).2 = 0) (h2 : (x f₂).2 = 0) (h3 : (x f₃).2 = 0) (h4 : (x f₄).2 = 0) : Served κ x b l f₁ f₂ f₃ f₄ := by
  obtain ⟨d1, d2, d3, d4⟩ := dists S
  refine ⟨f₁, s, s0, s1, .inl rfl, by rw [hk, hs, way_pt, h], fun f hf hlt => ?_, fun f hf => ?_⟩
  · exfalso
    rcases hf with rfl | rfl | rfl | rfl <;> rw [d1] at hlt
    · exact lt_irrefl _ hlt
    · rw [d2] at hlt; norm_num at hlt
    · rw [d3] at hlt; norm_num at hlt
    · rw [d4] at hlt; norm_num at hlt
  · rcases hf with rfl | rfl | rfl | rfl
    exacts [.inl h1, .inl h2, .inl h3, .inl h4]

theorem served_ray (k1 : κ f₁ = 0) (h : x l = inw b cA (-(cA / cC * sC))) (h1 : (x f₁).2 = 0) (h2 : (x f₂).2 = 0) (h3 : (x f₃).2 = 0) (h4 : (x f₄).2 = 0) : Served κ x b l f₁ f₂ f₃ f₄ := by
  obtain ⟨⟨⟨c0, c1⟩, -⟩, -⟩ := nums
  obtain ⟨⟨⟨m1, m2⟩, -⟩, -⟩ := more
  have p : 0 < cC := by linarith
  exact served_flat S (s := cA / cC) (by rw [k1, rk0]) (sg₁ S).1 (div_nonneg (by linarith) p.le) ((div_le_one p).2 m1.le) (by rw [h, div_mul_cancel₀ _ p.ne']) h1 h2 h3 h4

theorem served_1 (k1 : κ f₁ = 2) (h : x l = inw b cA (-sA)) (h1 : (x f₁).2 = 0) (h2 : (x f₂).2 = 0) (h3 : (x f₃).2 = 0) (h4 : (x f₄).2 = 0) : Served κ x b l f₁ f₂ f₃ f₄ :=
  served_flat S (s := 1) (by rw [k1, rk2]) (sg₁ S).2 zero_le_one le_rfl (by rw [h, one_mul, one_mul]) h1 h2 h3 h4

theorem served_2 (k1 : κ f₁ = 0) (k2 : κ f₂ = 2) (h : x l = inw b cB (-sB)) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = 0) (h3 : (x f₃).2 = 0) (h4 : (x f₄).2 = 0) : Served κ x b l f₁ f₂ f₃ f₄ := by
  obtain ⟨d1, d2, d3, d4⟩ := dists S
  have e1 : (x f₁).2 = row 0 (rk (palette tri) (κ f₁)) := by rw [k1, rk0, r1, h1]; norm_num
  refine ⟨f₂, 1, zero_le_one, le_rfl, .inr (.inl rfl), by rw [k2, rk2, (sg₂ S).2, way_pt, h, one_mul, one_mul], fun f hf hlt => ?_, fun f hf => ?_⟩
  · rw [d2] at hlt
    rcases hf with rfl | rfl | rfl | rfl
    · exact e1
    · rw [d2] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [d3] at hlt; norm_num at hlt
    · rw [d4] at hlt; norm_num at hlt
  · rcases hf with rfl | rfl | rfl | rfl
    exacts [.inr e1, .inl h2, .inl h3, .inl h4]

theorem served_3 {s : ℝ} (k1 : κ f₁ = 0) (k2 : κ f₂ = 1) (k3 : κ f₃ = 2) (k4 : κ f₄ = 2) (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : x l = inw b (s * sB) (-(s * cB))) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(5 / 2))
    (h3 : (x f₃).2 = 0 ∨ (x f₃).2 = -(7 / 2)) (h4 : (x f₄).2 = 0 ∨ (x f₄).2 = -(7 / 2)) : Served κ x b l f₁ f₂ f₃ f₄ := by
  obtain ⟨d1, d2, d3, d4⟩ := dists S
  have e1 : (x f₁).2 = row 0 (rk (palette tri) (κ f₁)) := by rw [k1, rk0, r1, h1]; norm_num
  have e2 : (x f₂).2 = row 0 (rk (palette tri) (κ f₂)) := by rw [k2, rk1, r2, h2]; norm_num
  refine ⟨f₃, s, s0, s1, .inr (.inr (.inl rfl)), by rw [k3, rk2, sg₃ S, way_pt, h], fun f hf hlt => ?_, fun f hf => ?_⟩
  · rw [d3] at hlt
    rcases hf with rfl | rfl | rfl | rfl
    · exact e1
    · exact e2
    · rw [d3] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [d4] at hlt; norm_num at hlt
  · rcases hf with rfl | rfl | rfl | rfl
    exacts [.inr e1, .inr e2, h3.imp_right fun h3 => by rw [k3, rk2, r3, h3]; norm_num, h4.imp_right fun h4 => by rw [k4, rk2, r3, h4]; norm_num]

theorem served_4 {s : ℝ} (k1 : κ f₁ = 0) (k2 : κ f₂ = 1) (k3 : κ f₃ = 2) (k4 : κ f₄ = 2) (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : x l = inw b (s * sA) (-(s * cA))) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(5 / 2))
    (h3 : (x f₃).2 = -(7 / 2)) (h4 : (x f₄).2 = 0 ∨ (x f₄).2 = -(7 / 2)) : Served κ x b l f₁ f₂ f₃ f₄ := by
  obtain ⟨d1, d2, d3, d4⟩ := dists S
  have e1 : (x f₁).2 = row 0 (rk (palette tri) (κ f₁)) := by rw [k1, rk0, r1, h1]; norm_num
  have e2 : (x f₂).2 = row 0 (rk (palette tri) (κ f₂)) := by rw [k2, rk1, r2, h2]; norm_num
  have e3 : (x f₃).2 = row 0 (rk (palette tri) (κ f₃)) := by rw [k3, rk2, r3, h3]; norm_num
  refine ⟨f₄, s, s0, s1, .inr (.inr (.inr rfl)), by rw [k4, rk2, sg₄ S, way_pt, h], fun f hf hlt => ?_, fun f hf => ?_⟩
  · rw [d4] at hlt
    rcases hf with rfl | rfl | rfl | rfl
    · exact e1
    · exact e2
    · exact e3
    · rw [d4] at hlt; exact absurd hlt (lt_irrefl _)
  · rcases hf with rfl | rfl | rfl | rfl
    exacts [.inr e1, .inr e2, .inr e3, h4.imp_right fun h4 => by rw [k4, rk2, r3, h4]; norm_num]

end served

/-- The destination of the look of `i` at the places `x` is `d`. -/
def Dest (x : Fin 10 → ℝ × ℝ) (i : Fin 10) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) tri i Q → GridStep 1 10 (palette tri) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- **A follower at the end of a signal for rank `3` obeys**, whatever its own colour is: `i` takes the last colour for its own. -/
theorem look_call (S : Side b l f₁ f₂ f₃ f₄) {κ : Fin 10 → Fin 3} (T : Post (Equiv.refl _) tri κ 0 x) {i : Fin 10} (hκ : ∀ j, j ≠ i → κ j = tri j)
    (hi : In (Equiv.refl _) b i) (hs : x l = sig 10 3 b 0 (colOf (Equiv.refl _) i) 3) (h0 : (x i).2 = 0) : Dest x i ((x i).1, -(7 / 2)) := fun Q s hQ hG => by
  have hc := T.cells
  have H : SevenPoor.Called (Equiv.refl _) tri x b i 0 3 := by
    refine ⟨S.base, hi, by norm_num, by rw [card3], ⟨l, S.leads hc, by rw [card3]; exact hs⟩, fun g hg hb => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, h5⟩ := T.lead b S.base
    have := h5 g hb
    rw [hκ g hg] at this
    exact this
  rw [called_step five10 odd10 hc H (by rw [r3, h0]; norm_num) h0.le hQ (T.gate five10 odd10 hκ hQ) hG, r3]
  exact Prod.ext rfl (by simp only; ring)

theorem no_fol0 {p : Fin 10} (hp : p = 0 ∨ p = 9) : ¬ Fol (Equiv.refl (Fin 10)) p := fun h => by
  have := fol10.1 h; rcases hp with rfl | rfl; exacts [this.1 rfl, this.2 rfl]

/-- A follower off its row in the half of `b`. -/
theorem off_in (T : Post (Equiv.refl _) tri tri 0 x) (S : Side b l f₁ f₂ f₃ f₄) {g : Fin 10} (hg : Service.OffRow tri x 0 g) (ho : Own b (x g).1) : g = f₁ ∨ g = f₂ ∨ g = f₃ ∨ g = f₄ :=
  S.mem.1 (in_of T.cells (S.leads T.cells) (T.near five10 odd10 (S.leads T.cells)).1 hg.1 ho)

theorem at_f (hc : Cells x (Equiv.refl _)) {f : Fin 10} (hf : In (Equiv.refl _) b f) : Foll 10 (x f).1 ∧ Own b (x f).1 :=
  ⟨foll_of five10 hc hf.1, by rw [at_col five10 hc hf.1]; exact hf.2⟩

theorem sigFor₃ (S : Side b l f₁ f₂ f₃ f₄) (hc : Cells x (Equiv.refl _)) : signalFor tri x b 0 f₃ = inw b sB (0 - cB) ∧ signalFor tri x b 0 f₄ = inw b sA (0 - cA) := by
  unfold signalFor
  rw [at_col five10 hc (S.mem.2 (.inr (.inr (.inl rfl)))).1, at_col five10 hc (S.mem.2 (.inr (.inr (.inr rfl)))).1, card3, S.hues.2.2.2.1, S.hues.2.2.2.2, rk2, sg₃ S, sg₄ S]
  exact ⟨rfl, rfl⟩

theorem rowOf₀ (S : Side b l f₁ f₂ f₃ f₄) : rowOf tri 0 f₁ = -(3 / 2) ∧ rowOf tri 0 f₂ = -(5 / 2) ∧ rowOf tri 0 f₃ = -(7 / 2) ∧ rowOf tri 0 f₄ = -(7 / 2) := by
  obtain ⟨-, u1, u2, u3, u4⟩ := S.hues
  refine ⟨?_, ?_, ?_, ?_⟩
  · show row 0 (rk (palette tri) (tri f₁)) = _; rw [u1, rk0, r1]; norm_num
  · show row 0 (rk (palette tri) (tri f₂)) = _; rw [u2, rk1, r2]; norm_num
  · show row 0 (rk (palette tri) (tri f₃)) = _; rw [u3, rk2, r3]; norm_num
  · show row 0 (rk (palette tri) (tri f₄)) = _; rw [u4, rk2, r3]; norm_num

/-- **The rule SIGNAL on a ray**: a leader strictly inside on the ray of a follower `f` of its half that is off its row goes to the signal point of `f`, if it is on the ray of no other such follower.  As
`SevenLastManyRoot.serve_go`, which asks that `f` is the only follower off its row. -/
theorem serve_on {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {i f : Fin n} {b Ξ s : ℝ} {t : ℝ × ℝ} (h : Team x col e) (hS : Serve col x x Ξ) (hl : Leads x b i)
    (hne : (x i).1 ≠ b) (hu : Service.UnitDest col x i t) (hf : Service.OffRow col x Ξ f) (ho : Own b (x f).1) (s0 : 0 < s) (ex : x i = onWay b Ξ (signalFor col x b Ξ f) s)
    (only : ∀ g s', Service.OffRow col x Ξ g → Own b (x g).1 → 0 < s' → x i = onWay b Ξ (signalFor col x b Ξ g) s' → g = f) : t = signalFor col x b Ξ f := by
  obtain ⟨Q, σ, s', hσ, hQ, hs, rfl⟩ := hu
  have hT := Service.team_shift h (x i).2
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hl' : Leads (lower (x i).2 x) b i := hl
  rcases hs with ⟨hin, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hin b hl.1)
  obtain rfl := h.lead_base (b := b') ⟨hb', hw'⟩ hl
  have back : ∀ {z : ℝ × ℝ}, s' = (z.1, z.2 - (x i).2) → ((s'.1, s'.2 + (x i).2) : ℝ × ℝ) = z := by
    rintro z rfl; exact Prod.ext rfl (by simp)
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  -- on a ray, in the view and in the plane
  have plane : ∀ g, OnRay n (palette col) b' (x i).1 (Ξ - (x i).2) (lower (x i).2 x g, col g) → ∃ s₁, 0 < s₁ ∧ x i = onWay b' Ξ (signalFor col x b' Ξ g) s₁ := by
    rintro g ⟨s₁, p1, p2, p3⟩
    have p2 : (x i).1 - b' = s₁ * ((signalFor col (lower (x i).2 x) b' (Ξ - (x i).2) g).1 - b') := p2
    have p3 : 0 - (Ξ - (x i).2) = s₁ * ((signalFor col (lower (x i).2 x) b' (Ξ - (x i).2) g).2 - (Ξ - (x i).2)) := p3
    rw [Service.signal_shift] at p2 p3
    simp only at p2 p3
    refine ⟨s₁, p1, Prod.ext ?_ ?_⟩
    · show (x i).1 = b' + s₁ * ((signalFor col x b' Ξ g).1 - b'); linear_combination p2
    · show (x i).2 = Ξ + s₁ * ((signalFor col x b' Ξ g).2 - Ξ); linear_combination p3
  rcases Service.leader_go hT (serve_shift (x i).2 hS) hQ h0 ⟨f, (Service.offRow_shift _ f).2 hf⟩ hl' hs with ⟨e1, g, hg⟩ | hs
  · have hg := (Service.obeys_shift _).1 hg
    obtain rfl := only g 1 ⟨hg.1, hg.2.2.1.ne'⟩ hg.2.1 one_pos (by rw [hg.2.2.2.2]; unfold onWay; exact Prod.ext (by simp only; ring) (by simp only; ring))
    exact (back e1).trans hg.2.2.2.2
  · rcases hs with ⟨h1, -⟩ | ⟨-, ⟨-, q, hq, hqt, hqr, rfl⟩ | ⟨hno, rfl⟩⟩
    · exact absurd h1.1 hne
    · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      obtain ⟨s₁, p1, p2⟩ := plane g hqr
      obtain rfl := only g s₁ ((Service.offRow_shift _ g).1 ⟨hqt.1, hqt.2.2⟩) hqt.2.1 p1 p2
      exact back (Service.signal_shift _ g)
    · refine absurd ⟨_, hQ.mem (fne hf.1), ⟨hf.1, ho, ((Service.offRow_shift _ f).2 hf).2⟩, s, s0, ?_, ?_⟩ hno
      · show (x i).1 - b' = s * ((signalFor col (lower (x i).2 x) b' (Ξ - (x i).2) f).1 - b')
        rw [Service.signal_shift]
        conv_lhs => rw [ex]
        unfold onWay; simp only; ring
      · show 0 - (Ξ - (x i).2) = s * ((signalFor col (lower (x i).2 x) b' (Ξ - (x i).2) f).2 - (Ξ - (x i).2))
        rw [Service.signal_shift]
        have : (x i).2 = Ξ + s * ((signalFor col x b' Ξ f).2 - Ξ) := congrArg Prod.snd ex
        simp only
        linear_combination this

/-- The rays of the third and the fourth follower meet only at the base. -/
theorem rays_apart (S : Side b l f₁ f₂ f₃ f₄) {s s' : ℝ} (s0 : 0 < s) (e : onWay b 0 (inw b sB (0 - cB)) s = onWay b 0 (inw b sA (0 - cA)) s') : False := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  rw [way_pt, way_pt] at e
  have e1 := congrArg (fun z => offs b z.1) e
  simp only [offs_pt S] at e1
  have e2 : -(s * cB) = -(s' * cA) := congrArg Prod.snd e
  have h1 : s * sB * cA = s * cB * sA := by linear_combination (-cA) * e1 + sA * e2
  have h2 : s * (sB * cA - cB * sA) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · exact s0.ne' h
  · nlinarith

/-- **The leader on the ray of the third follower goes to its signal point**, if the two closer ones are on their rows; the fourth one may be off its row. -/
theorem look_third (S : Side b l f₁ f₂ f₃ f₄) (T : Post (Equiv.refl _) tri tri 0 x) {s : ℝ} (s0 : 0 < s) (h : x l = inw b (s * sB) (-(s * cB))) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(5 / 2))
    (h3 : (x f₃).2 = 0) : Dest x l (inw b sB (-cB)) := fun Q s' hQ hG => by
  obtain ⟨-, ⟨-, b3, -⟩, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five10 odd10 two_hues twice
  obtain ⟨a1, a2, a3, a4⟩ := rowOf₀ S
  have i3 := S.mem.2 (.inr (.inr (.inl rfl)) : f₃ = f₁ ∨ f₃ = f₂ ∨ f₃ = f₃ ∨ f₃ = f₄)
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; nlinarith
  have o3 : Service.OffRow tri x 0 f₃ := ⟨(at_f hc i3).1, by rw [a3, h3]; norm_num⟩
  have ex : x l = onWay b 0 (signalFor tri x b 0 f₃) s := by rw [(sigFor₃ S hc).1, way_pt, h]
  refine (serve_on tm (T.serve five10 odd10 tm) hl (fun e => ?_) (T.unit five10 odd10 hl neg hQ hG) o3 (at_f hc i3).2 s0 ex fun g s₁ hg ho p1 p2 => ?_).trans ?_
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rcases off_in T S hg ho with rfl | rfl | rfl | rfl
    · exact absurd (h1.trans a1.symm) hg.2
    · exact absurd (h2.trans a2.symm) hg.2
    · rfl
    · rw [ex, (sigFor₃ S hc).1, (sigFor₃ S hc).2] at p2
      exact (rays_apart S s0 p2).elim
  · rw [(sigFor₃ S hc).1, zero_sub]

/-- **The leader on the ray of the fourth follower goes to its signal point**, if the three others of its half are on their rows. -/
theorem look_fourth (S : Side b l f₁ f₂ f₃ f₄) (T : Post (Equiv.refl _) tri tri 0 x) {s : ℝ} (s0 : 0 < s) (h : x l = inw b (s * sA) (-(s * cA))) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(5 / 2))
    (h3 : (x f₃).2 = -(7 / 2)) (h4 : (x f₄).2 = 0) : Dest x l (inw b sA (-cA)) := fun Q s' hQ hG => by
  obtain ⟨⟨-, b3, -⟩, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five10 odd10 two_hues twice
  obtain ⟨a1, a2, a3, a4⟩ := rowOf₀ S
  have i4 := S.mem.2 (.inr (.inr (.inr rfl)) : f₄ = f₁ ∨ f₄ = f₂ ∨ f₄ = f₃ ∨ f₄ = f₄)
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; nlinarith
  have o4 : Service.OffRow tri x 0 f₄ := ⟨(at_f hc i4).1, by rw [a4, h4]; norm_num⟩
  refine (serve_on tm (T.serve five10 odd10 tm) hl (fun e => ?_) (T.unit five10 odd10 hl neg hQ hG) o4 (at_f hc i4).2 s0 (by rw [(sigFor₃ S hc).2, way_pt, h]) fun g s₁ hg ho p1 p2 => ?_).trans ?_
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rcases off_in T S hg ho with rfl | rfl | rfl | rfl
    · exact absurd (h1.trans a1.symm) hg.2
    · exact absurd (h2.trans a2.symm) hg.2
    · exact absurd (h3.trans a3.symm) hg.2
    · rfl
  · rw [(sigFor₃ S hc).2, zero_sub]

/-- **The leader goes home** when its half is on its rows and the other one is not. -/
theorem look_home (S : Side b l f₁ f₂ f₃ f₄) (T : Post (Equiv.refl _) tri tri 0 x) (h : x l = inw b sA (-cA)) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(5 / 2))
    (h3 : (x f₃).2 = -(7 / 2)) (h4 : (x f₄).2 = -(7 / 2)) (todo : ∃ f, Service.OffRow tri x 0 f) : Dest x l (b, 0) := fun Q s' hQ hG => by
  obtain ⟨⟨-, b3, -⟩, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five10 odd10 two_hues twice
  obtain ⟨a1, a2, a3, a4⟩ := rowOf₀ S
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  refine (SevenLastManyRoot.serve_go tm (T.serve five10 odd10 tm) todo hl (fun e => ?_) (T.unit five10 odd10 hl neg hQ hG)).1 fun g hg ho => ?_
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rcases off_in T S hg ho with rfl | rfl | rfl | rfl
    · exact hg.2 (h1.trans a1.symm)
    · exact hg.2 (h2.trans a2.symm)
    · exact hg.2 (h3.trans a3.symm)
    · exact hg.2 (h4.trans a4.symm)

/-- **A leader inside whose view is not sound breaks**: straight down if all followers are at `0`, level outwards if one is at `-3/2`. -/
theorem look_break (S : Side b l f₁ f₂ f₃ f₄) (hc : Cells x (Equiv.refl _)) (near : ∀ b j, Leads x b j → Near (x j).1 b) (h : x l = inw b u y) (u0 : 0 < u)
    (blind : ∀ (v : ℝ) (W : GridView 3), Shows tri x l v W → ¬ Sound 10 (palette tri) W) :
    ((∀ j, Fol (Equiv.refl _) j → (x j).2 = 0) → -1 < y ∧ y ≤ 3 / 4 → Dest x l (inw b u (-8))) ∧
      ((∃ j, Fol (Equiv.refl _) j ∧ (x j).2 = -(3 / 2)) → -(3 / 4) < y → Dest x l (inw b (-(1 / 2)) y)) := by
  have hl := S.leads hc
  have on : offs b (x l).1 = -u := by rw [h, offs_pt S]
  have yy : (x l).2 = y := by rw [h]; rfl
  have nl := no_fol0 S.lead
  have κ3 : (((palette tri).card : ℕ) : ℝ) = 3 := by rw [card3]; norm_num
  have key : ∀ Q s, Sight (lower (x l).2 x) tri l Q → GridStep 1 10 (palette tri) Q (x l).1 s →
      ∃ w, (∃ j, Fol (Equiv.refl _) j ∧ w = (x j).2 - y) ∧ (∀ j, Fol (Equiv.refl _) j → w ≤ (x j).2 - y) ∧ BreakAt 1 10 (palette tri).card Q b (x l).1 w s := fun Q s hQ hs => by
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · have := (((homeAt_iff hv).1 h).2.1 _ _ hl).1.1
      rw [on] at this; linarith
    · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
      rw [on] at this; linarith
    · exact absurd hl.2 (h' _ hl.1)
    obtain rfl := wide_unique five10 hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
    · exact absurd hS (blind _ _ (shows_lead hQ k))
    have hT : tidy 10 Q = Q := tidy_eq fun q hq b' hb' hw => by
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact near b' j ⟨hb', hw⟩
    rw [hT] at hq hw
    refine ⟨w, ?_, fun j hj => ?_, hB⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      have hqw : (x j).2 - (x l).2 = w := hqw
      refine ⟨j, fun hb => hqf _ hb (near _ j ((Settle.lead_iff five10 hc).2 ⟨hb, rfl⟩)), by rw [← hqw, yy]⟩
    · have := hw _ (hQ.mem (j := j) fun e => nl (e ▸ hj)) (foll_of five10 hc hj)
      have this : w ≤ (x j).2 - (x l).2 := this
      rwa [yy] at this
  constructor
  · rintro flat ⟨hy0, hy⟩ Q s hQ hs
    obtain ⟨w, ⟨j, hj, e⟩, -, hB⟩ := key Q s hQ hs
    rw [flat j hj, zero_sub] at e
    unfold BreakAt at hB
    rw [on, κ3] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨-, h2⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · rw [e] at h2; linarith
    · exfalso; rw [e] at h2; linarith
    · rw [yy, h]
      refine Prod.ext rfl ?_
      show w - 2 * 3 - 2 + y = -8
      rw [e]; ring
  · rintro ⟨j, hj, e0⟩ hy Q s hQ hs
    obtain ⟨w, -, hw, hB⟩ := key Q s hQ hs
    have hw := hw j hj
    rw [e0] at hw
    unfold BreakAt at hB
    rw [on, κ3] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
    · linarith
    · linarith
    · unfold outward
      rw [ite_eq_right S.sign.1, yy]
      exact Prod.ext (by show b + Real.sign b / 2 = b - Real.sign b * -(1 / 2); ring) (zero_add _)
    · exact absurd ⟨by linarith, by linarith⟩ h2

end ten

section ten

variable {b X u v y : ℝ} {l f₁ f₂ f₃ f₄ : Fin 10} {x : Fin 10 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈' : ℝ}

/-! ## 5. The last look of a leader, and the look of the last step -/

/-- There is a unique destination, in the cell of the robot. -/
theorem dest_ex (hc : Cells x (Equiv.refl _)) (i : Fin 10) : ∃ d : ℝ × ℝ, Dest x i d ∧ FCol 10 (i : ℕ) d.1 ∧ Turn tri x i 1 d := by
  have hQ : Sight (lower (x i).2 x) tri i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, tri j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five10 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  have hd : FCol 10 (i : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF (hc i) h₀
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, hd, ⟨_, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, (part_one _ _).symm, .inl rfl⟩⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-- **The leader goes home from the signal point of the fourth follower** when all followers are on their rows. -/
theorem look_final (S : Side b l f₁ f₂ f₃ f₄) (T : Post (Equiv.refl _) tri tri 0 x) (h : x l = inw b sA (-cA)) (hr : ∀ f, Foll 10 (x f).1 → (x f).2 = rowOf tri 0 f) :
    Dest x l (b, 0) := by
  obtain ⟨⟨⟨c0, c1⟩, p0, p1⟩, -, n1, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five10 odd10 two_hues twice
  have on : offs b (x l).1 = -sA := by rw [h, offs_pt S]
  have hf₁ : Foll 10 (x f₁).1 := (at_f hc (S.mem.2 (.inl rfl))).1
  obtain ⟨d, h1, -, hT⟩ := dest_ex hc l
  have hW : ¬ ∃ H, WaitX x H := fun ⟨H, h⟩ => by have := (h.1 _ _ hl).1; rw [on] at this; linarith
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, h⟩ => by have := (h.2.1 _ _ hl).1.1; rw [on] at this; linarith
  have nl := no_fol0 S.lead
  have hI : InService 10 (palette tri) (seenBy tri x l 2) 0 := T.service five10 odd10 (fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, rfl, fun hj => ite_eq_right fun e : j = l => nl (e ▸ hj)⟩)
    fun j => ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩, fun hj => ite_eq_right fun e : j = l => nl (e ▸ hj)⟩
  have ne : (x l).1 ≠ b := fun e => by rw [e, offs_base S.sign.1] at on; linarith
  obtain ⟨zt, β, b0, b1, ez, hd, hzt⟩ := SevenSeenOver.lead_go tm odd10 hl hT hH hW (fun b l hl => (T.near five10 odd10 hl).2) (mem3 2)
    (SevenServiceFirst.final_of_rows tm hl hI hr) ⟨f₁, hf₁, by unfold gap; rw [hr f₁ hf₁, sub_self]⟩
  have e : zt = (b, 0) := by
    rcases hzt with ⟨-, h⟩ | ⟨h, -⟩
    exacts [h, absurd h ne]
  have eβ : β = 1 := by
    refine hd.resolve_right fun h' => ?_
    rw [ez, e, h] at h'
    have h' : (1 : ℝ) ^ 2 ≤ (b - Real.sign b * sA + β * (b - (b - Real.sign b * sA)) - (b - Real.sign b * sA)) ^ 2 + (-cA + β * (0 - -cA) - -cA) ^ 2 := by
      unfold Service.sqDist partWay inw at h'
      exact h'
    have e2 : (b - Real.sign b * sA + β * (b - (b - Real.sign b * sA)) - (b - Real.sign b * sA)) ^ 2 + (-cA + β * (0 - -cA) - -cA) ^ 2 = β ^ 2 * (1 / 9) := by
      linear_combination (β ^ 2 * sA ^ 2) * S.sign.2 + β ^ 2 * n1
    rw [e2] at h'
    have : β ^ 2 ≤ 1 := pow_le_one₀ b0 b1
    linarith
  rw [ez, eβ, part_one, e] at h1
  exact h1

theorem served_home (S : Side b l f₁ f₂ f₃ f₄) (h : x l = (b, 0)) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(5 / 2))
    (h3 : (x f₃).2 = -(7 / 2)) (h4 : (x f₄).2 = -(7 / 2)) : Served tri x b l f₁ f₂ f₃ f₄ :=
  served_4 (s := 0) S S.hues.2.1 S.hues.2.2.1 S.hues.2.2.2.1 S.hues.2.2.2.2 le_rfl zero_le_one (by rw [h]; unfold inw; exact Prod.ext (by simp) (by simp)) h1 h2 h3 (.inr h4)

theorem late_cells : Cells late (Equiv.refl _) := cells_st ends_B

theorem late_post : Post (Equiv.refl _) tri tri 0 late :=
  post_mk late_cells ⟨1, 3, by decide, by decide, by decide⟩ (served_home sideL rfl rfl rfl rfl rfl) (served_home sideR rfl rfl rfl rfl rfl)

theorem late_team : Team late tri (Equiv.refl _) := late_post.team five10 odd10 two_hues twice

theorem late_home {β : ℝ} {p : Fin 10} (hp : Leads late β p) : (late p).1 = β ∧ late p = (β, 0) := by
  rcases lead_or late_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem late_rows (j : Fin 10) (hj : j ≠ 0 ∧ j ≠ 9) : (late j).2 = rowOf tri 0 j := by
  obtain ⟨a1, a2, a3, a4⟩ := rowOf₀ sideL
  obtain ⟨b1, b2, b3, b4⟩ := rowOf₀ sideR
  fin_cases j
  · exact absurd rfl hj.1
  · exact a1.symm
  · exact a2.symm
  · exact a3.symm
  · exact a4.symm
  · exact b4.symm
  · exact b3.symm
  · exact b2.symm
  · exact b1.symm
  · exact absurd rfl hj.2

theorem late_foll {j : Fin 10} : Foll 10 (late j).1 → j ≠ 0 ∧ j ≠ 9 := fun hf => fol10.1 fun hb => late_team.not_foll ((Settle.lead_iff five10 late_cells).2 ⟨hb, rfl⟩) hf

theorem tri_two : ∀ {j : Fin 10}, j ≠ 0 ∧ j ≠ 9 → tri j = 2 → j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide

/-- **What follower `6` reads at the last step**: its true colour and the level `0`. -/
theorem late_views : Views tri late 6 2 0 := by
  have g : ∀ f, Foll 10 (late f).1 → gap tri late 0 f = 0 := fun f hf => by unfold gap; rw [late_rows f (late_foll hf), sub_self]
  have o : (late 6).2 - row 0 (rk (palette tri) 2) = 0 := by rw [rk2, r3]; show (-(7 / 2) : ℝ) - _ = 0; norm_num
  refine ⟨mem3 2, fun f _ hf => ?_, ?_⟩
  · rw [g f hf, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
  · rw [o, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩

/-- If all followers are on their rows, that height is read, and it is legitimate. -/
theorem read_of {W : GridView 3} {Ξ : ℝ} (hr : ∀ q ∈ W, Foll 10 q.1.1 → off (palette tri) Ξ q = 0) (hne : ∃ q ∈ W, Foll 10 q.1.1) :
    Reading 10 (palette tri) W Ξ ∧ Legit 10 (palette tri) W Ξ := by
  have nc : ∀ q ∈ W, Foll 10 q.1.1 → ∀ b, ¬ Calls 10 (palette tri) W Ξ q b := fun q hq hf b hc => by
    rcases hc.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hr q hq hf] at h <;> exact lt_irrefl _ h
  have leg : Legit 10 (palette tri) W Ξ := fun q hq hf b hc => absurd hc (nc q hq hf b)
  obtain ⟨q0, hq0, hf0⟩ := hne
  refine ⟨⟨⟨⟨⟨q0, hq0, hf0, sub_eq_zero.1 (hr q0 hq0 hf0)⟩, fun q hq hf => ⟨by rw [hr q hq hf, abs_zero]; norm_num, fun h => absurd (hr q hq hf) h⟩,
    fun q hq q' _ hf _ b hc => absurd hc (nc q hq hf b)⟩, fun q hq q' _ hf _ h => absurd (hr q hq hf) h⟩, .inl leg, ?_⟩, leg⟩
  rintro Ξ' ⟨⟨⟨q, hq, hf, e⟩, -⟩, -⟩ -
  have e1 := hr q hq hf
  have e2 : off (palette tri) Ξ' q = 0 := sub_eq_zero.2 e
  unfold off row at e1 e2
  linarith

/-- **The last signal of follower `6`**: `1/4` below its row, by the rules. -/
theorem late_step {Q : GridView 3} (hQ : Sight (lower (late 6).2 late) tri 6 Q) : GridStep 1 10 (palette tri) Q (late 6).1 ((late 6).1, -(1 / 4)) := by
  have hc := late_cells
  have tm := late_team
  have h4 : (late 6).2 = -(7 / 2) := rfl
  have F4 : Fol (Equiv.refl (Fin 10)) 6 := fol10.2 (by decide)
  have hf4 : Foll 10 (late 6).1 := foll_of five10 hc F4
  have hv := view_pts hQ
  have o0 : ∀ {b j}, Leads late b j → offs b (late j).1 = 0 := fun hl => by rw [(late_home hl).1, offs_base (ne_zero five10 odd10 hl.1)]
  have c1 : ¬ ∃ H, HomeAt 10 (pts Q (late 6).1) H := fun ⟨H, h⟩ => by
    obtain ⟨b, l, hl, hne⟩ := ((homeAt_iff hv).1 h).2.2
    exact hne (late_home hl).1
  have c2 : ¬ ∃ h, WaitAt 10 (pts Q (late 6).1) h := fun ⟨H, h⟩ => by
    have := (((waitAt_iff hv).1 h).1 _ _ (sideR.leads hc)).1
    rw [o0 (sideR.leads hc)] at this; norm_num at this
  have hT : tidy 10 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact tm.lead_near (show Leads late b' j from ⟨hb', hw⟩)
  obtain ⟨W, hW⟩ : ∃ W, W = insert (((late 6).1, (0 : ℝ)), (2 : Fin 3)) Q := ⟨_, rfl⟩
  have hI : ∀ q, q ∈ W ↔ ∃ j, q = (((late j).1, (late j).2 + 7 / 2), tri j) := fun q => by
    rw [hW, Finset.mem_insert, hQ q]
    have low : ∀ j, lower (late 6).2 late j = ((late j).1, (late j).2 + 7 / 2) := fun j => Prod.ext rfl (by show (late j).2 - (late 6).2 = _; rw [h4, sub_neg_eq_add])
    constructor
    · rintro (rfl | ⟨j, -, rfl⟩)
      · exact ⟨6, Prod.ext (Prod.ext rfl (by rw [h4]; simp)) rfl⟩
      · exact ⟨j, by rw [low]⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 6
      · subst hj; exact .inl (Prod.ext (Prod.ext rfl (by rw [h4]; simp)) rfl)
      · exact .inr ⟨j, hj, by rw [low]⟩
  have m : ∀ j, (((late j).1, (late j).2 + 7 / 2), tri j) ∈ W := fun j => (hI _).2 ⟨j, rfl⟩
  have hr : ∀ q ∈ W, Foll 10 q.1.1 → off (palette tri) (7 / 2) q = 0 := fun q hq hf => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    have h := late_rows j (late_foll hf)
    unfold rowOf row at h
    unfold off row
    simp only
    rw [h]; ring
  have R := read_of hr ⟨_, m 6, hf4⟩
  have leads : ∀ {b l}, Base 10 b → l ∈ W → Near l.1.1 b → l.1 = (b, 7 / 2) ∧ l.2 = 2 := by
    intro b l hb hl hn
    obtain ⟨j, rfl⟩ := (hI l).1 hl
    have hl : Leads late b j := ⟨hb, wide_of_near hn⟩
    have h2 := (late_home hl).2
    refine ⟨by rw [h2]; simp, ?_⟩
    rcases lead_or hc hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have need : Needs 10 (palette tri) W (7 / 2) (late 6).1 2 (9 / 2) := by
    refine ⟨baseR, fun q hq hf hcol => ?_, _, m 9, rfl, by decide, ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      have hcol : tri j = 2 := hcol
      rcases tri_two (late_foll hf) hcol with rfl | rfl | rfl | rfl
      · show |(3 / 2 : ℝ) - 9 / 2| ≤ |(-(3 / 2) : ℝ) - 9 / 2|
        rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
      · show |(3 / 2 : ℝ) - 9 / 2| ≤ |(-(1 / 2) : ℝ) - 9 / 2|
        rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
      · show |(3 / 2 : ℝ) - 9 / 2| ≤ |(1 / 2 : ℝ) - 9 / 2|
        rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
      · exact le_rfl
    · rw [rk2, r3]; show (0 : ℝ) + 7 / 2 ≠ _; norm_num
  have own : Own (9 / 2) (late 6).1 := by show (0 : ℝ) ≤ 3 / 2 * (9 / 2); norm_num
  have rep : Reply 10 (palette tri) W (late 6).1 2 (7 / 2) ((late 6).1, -(1 / 4)) := by
    refine .inr ⟨fun h => h.2 R.2, .inl ⟨⟨⟨_, need⟩, ?_⟩, .inl ⟨⟨fun b hb l hl hn => ?_, fun q hq hf _ => sub_eq_zero.1 (hr q hq hf)⟩,
      .inl ⟨⟨_, need, own⟩, ?_⟩⟩⟩⟩
    · rintro ⟨b, hb, l, hl, hn, hlt, -⟩
      rw [(leads hb hl hn).2] at hlt
      exact lt_irrefl _ hlt
    · rw [(leads hb hl hn).1]; exact ⟨rfl, .inl rfl⟩
    · rw [rk2, r3]; norm_num
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨(fol_iff five10 hc).1 F4, .inl ⟨late_post.gate five10 odd10 (fun _ _ => rfl) hQ, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hT]
    rintro ⟨t', b, hb, l, hl, hn, Ξ, k, ⟨hs, k1, k2, ho, -⟩, -⟩
    rw [(leads hb (by rw [hW]; exact Finset.mem_insert_of_mem hl) hn).1] at hs
    have h1 := (sig_point (Ξ := Ξ) five10 odd10 hb (tm.onCol hf4) ho hf4 k1 k2).1
    have h2 := congrArg Prod.fst hs
    have h2 : b = (sig 10 (palette tri).card b Ξ (late 6).1 k).1 := h2
    rw [← h2, offs_base (ne_zero five10 odd10 hb)] at h1
    exact lt_irrefl _ h1
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    exact hne (late_home (show Leads late b j from ⟨hb, hw⟩)).1
  · rw [hT]; exact ⟨2, mem3 2, _, hW ▸ R.1⟩
  · rw [hT]; exact ⟨2, mem3 2, 7 / 2, hW ▸ R.1, hW ▸ rep⟩

/-- **The look of the last step**: follower `6` gives a last signal, `1/4` below its row. -/
theorem look_last : Dest late 6 (3 / 2, -(15 / 4)) := by
  obtain ⟨d, h1, -, ⟨Q, -, -, -, -, hQ, -⟩⟩ := dest_ex late_cells 6
  have h2 := h1 Q _ hQ (late_step hQ)
  have h3 : ((late 6).1, -(1 / 4) + (late 6).2) = ((3 / 2 : ℝ), (-(15 / 4) : ℝ)) := by
    show ((3 / 2 : ℝ), -(1 / 4) + (-(7 / 2) : ℝ)) = _
    norm_num
  rw [← h2, h3] at h1
  exact h1

end ten

section ten

variable {b X u v y : ℝ} {l f₁ f₂ f₃ f₄ : Fin 10} {x : Fin 10 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈' : ℝ}

/-! ## 6. The run -/

/-- The depth of the parking place of the left leader, on the ray of its closest follower. -/
def tP : ℝ := cA / cC * sC
/-- The distance from the base of the place at the depth `sB` on the ray of the third follower. -/
def oB : ℝ := sB / cB * sB
/-- The distance from the base of the place at the depth `cB` on the ray of the fourth follower. -/
def oA : ℝ := cB / cA * sA

theorem stops : (0 < tP ∧ tP < sA) ∧ (0 < oB ∧ oB < sB) ∧ 0 < oA ∧ oA < sA := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨⟨m1, m2⟩, m3, m4⟩, -⟩ := more
  have p0 : 0 < cC := by linarith
  have p1 : 0 < cA := by linarith
  have p2 : 0 < cB := by linarith
  have e1 : cA / cC < 1 := (div_lt_one p0).2 m1
  have e2 : sB / cB < 1 := (div_lt_one p2).2 (by linarith)
  have e3 : cB / cA < 1 := (div_lt_one p1).2 (by linarith)
  have p3 : 0 < sB := by linarith
  have p4 : 0 < sA := by linarith
  unfold tP oB oA
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, by positivity, ?_⟩
  · nlinarith [mul_pos (sub_pos.2 e1) m3]
  · nlinarith [mul_pos (sub_pos.2 e2) p3]
  · nlinarith [mul_pos (sub_pos.2 e3) p4]

theorem at_oB : inw b oB (-sB) = inw b (sB / cB * sB) (-(sB / cB * cB)) := by
  obtain ⟨-, ⟨⟨b1, -⟩, -⟩, -⟩ := nums
  rw [div_mul_cancel₀ _ (by linarith : cB ≠ 0)]; rfl

theorem at_oA : inw b oA (-cB) = inw b (cB / cA * sA) (-(cB / cA * cA)) := by
  obtain ⟨⟨⟨a1, -⟩, -⟩, -⟩ := nums
  rw [div_mul_cancel₀ _ (by linarith : cA ≠ 0)]; rfl

theorem on_oB : 0 < sB / cB ∧ sB / cB ≤ 1 := by
  obtain ⟨-, ⟨⟨b1, b2⟩, b3, b4⟩, -⟩ := nums
  exact ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem on_oA : 0 < cB / cA ∧ cB / cA ≤ 1 := by
  obtain ⟨⟨⟨a1, a2⟩, -⟩, ⟨⟨b1, b2⟩, -⟩, -⟩ := nums
  exact ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- The distances of the run. -/
theorem in_all : (0 < cA ∧ cA < 1 / 3) ∧ (0 < cB ∧ cB < 1 / 3) ∧ (0 < sB ∧ sB < 1 / 3) ∧ (0 < sA ∧ sA < 1 / 3) ∧ (0 < oB ∧ oB < 1 / 3) ∧ 0 < oA ∧ oA < 1 / 3 := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨-, ⟨o1, o2⟩, o3, o4⟩ := stops
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem i_cA : 0 < cA ∧ cA < 1 / 3 := in_all.1
theorem i_cB : 0 < cB ∧ cB < 1 / 3 := in_all.2.1
theorem i_sB : 0 < sB ∧ sB < 1 / 3 := in_all.2.2.1
theorem i_sA : 0 < sA ∧ sA < 1 / 3 := in_all.2.2.2.1
theorem i_oB : 0 < oB ∧ oB < 1 / 3 := in_all.2.2.2.2.1
theorem i_oA : 0 < oA ∧ oA < 1 / 3 := in_all.2.2.2.2.2
theorem i_m : (0 : ℝ) < 3 / 20 ∧ (3 / 20 : ℝ) < 1 / 3 := by norm_num

theorem endL (h : 0 < u ∧ u < 1 / 3) : -5 ≤ (inw (-(9 / 2)) u v).1 ∧ (inw (-(9 / 2)) u v).1 < -(9 / 2) + 1 / 3 := by
  rw [pt_L]; constructor <;> simp only <;> linarith [h.1, h.2]
theorem endR (h : 0 < u ∧ u < 1 / 3) : 9 / 2 - 1 / 3 < (inw (9 / 2) u v).1 ∧ (inw (9 / 2) u v).1 ≤ 5 := by
  rw [pt_R]; constructor <;> simp only <;> linarith [h.1, h.2]
theorem endL' : -5 ≤ (inw (-(9 / 2)) (-(1 / 2)) v).1 ∧ (inw (-(9 / 2)) (-(1 / 2)) v).1 < -(9 / 2) + 1 / 3 := by
  rw [pt_L]; constructor <;> simp only <;> norm_num
theorem endR' : 9 / 2 - 1 / 3 < (inw (9 / 2) (-(1 / 2)) v).1 ∧ (inw (9 / 2) (-(1 / 2)) v).1 ≤ 5 := by
  rw [pt_R]; constructor <;> simp only <;> norm_num
theorem ends_BL : -5 ≤ BL.1 ∧ BL.1 < -(9 / 2) + 1 / 3 := ends_B.1
theorem ends_BR : 9 / 2 - 1 / 3 < BR.1 ∧ BR.1 ≤ 5 := ends_B.2
theorem inL (h : 0 < u ∧ u < 1 / 3) : InL (inw (-(9 / 2)) u v) := inL_pt h.1 h.2

theorem near_L (h : 0 < u ∧ u < 1 / 3) : Near (inw (-(9 / 2)) u v).1 (-(9 / 2)) := near_pt sideL h.1.le h.2
theorem near_R (h : 0 < u ∧ u < 1 / 3) : Near (inw (9 / 2) u v).1 (9 / 2) := near_pt sideR h.1.le h.2
theorem near_BR : Near BR.1 (9 / 2) := by unfold Near BR; norm_num

theorem near_st (hL : Near L.1 (-(9 / 2))) (hR : Near R.1 (9 / 2)) (hc : Cells (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) (Equiv.refl _)) :
    ∀ b j, Leads (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) b j → Near (st L R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ j).1 b := fun b j hl => by
  rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hR, hL]

theorem flat_st {j : Fin 10} (hj : Fol (Equiv.refl _) j) : (st L R 0 0 0 0 0 0 0 0 j).2 = 0 := by
  have := fol10.1 hj
  fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2

theorem now_in (hL : InL L) (hu : 0 < u ∧ u < 1 / 3) (hv : -(1 / 3) ≤ v) (h7 : h₇ = 0 ∨ h₇ = -(5 / 2)) (h8 : h₈ = 0 ∨ h₈ = -(3 / 2)) :
    Now (st L (inw (9 / 2) u v) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, st L' R' h₁' h₂' h₃' h₄' h₅' h₆' h₇' (-(7 / 2))) :=
  .two hL (inR_pt hu.1.le hu.2) (fun h => by rw [pt_R] at h; simp only at h; linarith [hu.1]) hv h7 h8

theorem now_on (hL : InL L) (h7 : h₇ = 0 ∨ h₇ = -(5 / 2)) (h8 : h₈ = 0 ∨ h₈ = -(3 / 2)) :
    Now (st L BR h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, st L' BR h₁' h₂' h₃' h₄' h₅' h₆' h₇' (-(7 / 2))) :=
  .two hL inR_BR (fun _ => rfl) (by unfold BR; norm_num) h7 h8

theorem cell_1 (y : ℝ) : FCol 10 ((1 : Fin 10) : ℕ) ((-(7 / 2), y) : ℝ × ℝ).1 := (cells_st (h₁ := y) (h₂ := y) (h₃ := y) (h₄ := y) (h₅ := y) (h₆ := y) (h₇ := y) (h₈ := y) ends_B) 1
theorem cell_2 (y : ℝ) : FCol 10 ((2 : Fin 10) : ℕ) ((-(5 / 2), y) : ℝ × ℝ).1 := (cells_st (h₁ := y) (h₂ := y) (h₃ := y) (h₄ := y) (h₅ := y) (h₆ := y) (h₇ := y) (h₈ := y) ends_B) 2
theorem cell_3 (y : ℝ) : FCol 10 ((3 : Fin 10) : ℕ) ((-(3 / 2), y) : ℝ × ℝ).1 := (cells_st (h₁ := y) (h₂ := y) (h₃ := y) (h₄ := y) (h₅ := y) (h₆ := y) (h₇ := y) (h₈ := y) ends_B) 3
theorem cell_4 (y : ℝ) : FCol 10 ((4 : Fin 10) : ℕ) ((-(1 / 2), y) : ℝ × ℝ).1 := (cells_st (h₁ := y) (h₂ := y) (h₃ := y) (h₄ := y) (h₅ := y) (h₆ := y) (h₇ := y) (h₈ := y) ends_B) 4
theorem cell_5 (y : ℝ) : FCol 10 ((5 : Fin 10) : ℕ) ((1 / 2, y) : ℝ × ℝ).1 := (cells_st (h₁ := y) (h₂ := y) (h₃ := y) (h₄ := y) (h₅ := y) (h₆ := y) (h₇ := y) (h₈ := y) ends_B) 5
theorem cell_6 (y : ℝ) : FCol 10 ((6 : Fin 10) : ℕ) ((3 / 2, y) : ℝ × ℝ).1 := (cells_st (h₁ := y) (h₂ := y) (h₃ := y) (h₄ := y) (h₅ := y) (h₆ := y) (h₇ := y) (h₈ := y) ends_B) 6
theorem cell_7 (y : ℝ) : FCol 10 ((7 : Fin 10) : ℕ) ((5 / 2, y) : ℝ × ℝ).1 := (cells_st (h₁ := y) (h₂ := y) (h₃ := y) (h₄ := y) (h₅ := y) (h₆ := y) (h₇ := y) (h₈ := y) ends_B) 7
theorem cell_8 (y : ℝ) : FCol 10 ((8 : Fin 10) : ℕ) ((7 / 2, y) : ℝ × ℝ).1 := (cells_st (h₁ := y) (h₂ := y) (h₃ := y) (h₄ := y) (h₅ := y) (h₆ := y) (h₇ := y) (h₈ := y) ends_B) 8

theorem at_home (b : ℝ) : ((b, 0) : ℝ × ℝ) = inw b (0 * sA) (-(0 * cA)) := by unfold inw; exact Prod.ext (by simp) (by simp)

theorem d1 : Dest (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (1 / 2)) 0 0 0 0 0 0 0 0) 9 (inw (9 / 2) cA (-8)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (1 / 2)) 0 0 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_cA⟩
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  exact (look_break sideR hc (near_st (near_L i_cA) (near_R i_cA) hc) rfl i_cA.1 fun v W hV => blind_off sideR hc (sideR.leads hc) rfl ⟨by linarith, i_cA.2⟩ (by linarith) off_up rfl (.inr rfl) hV).1 (fun _ hj => flat_st hj) ⟨by linarith, by linarith⟩

theorem d3 : Dest (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sA)) 0 0 0 0 0 0 0 0) 8 (7 / 2, -(7 / 2)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sA)) 0 0 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_cA⟩
  have T := post_mk (κ := Function.update tri 8 2) hc ⟨3, 7, by decide, by decide, by decide⟩ (served_ray sideL (by decide) rfl rfl rfl rfl rfl) (served_1 sideR (by decide) rfl rfl rfl rfl rfl)
  exact look_call sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) ((sg₁ sideR).2.trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d5 : Dest (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 0) 0 (inw (-(9 / 2)) cA (-8)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_cA⟩
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  exact (look_break sideL hc (near_st (near_L i_cA) (near_R i_cA) hc) rfl i_cA.1 fun v W hV => blind_off sideR hc (sideR.leads hc) rfl ⟨by linarith, i_cA.2⟩ (by linarith) off_low rfl (.inl rfl) hV).1 (fun _ hj => flat_st hj) ⟨by linarith, by linarith⟩

theorem d7 : Dest (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 (-(3 / 2))) 9 (inw (9 / 2) (-(1 / 2)) (-sB)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_cA⟩
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  exact (look_break sideR hc (near_st (near_L i_cA) (near_R i_cA) hc) rfl i_cA.1 fun v W hV => blind_off sideR hc (sideR.leads hc) rfl ⟨by linarith, i_cA.2⟩ (by linarith) off_low rfl (.inr rfl) hV).2 ⟨8, fol10.2 (by decide), rfl⟩ (by linarith)

theorem d9 : Dest (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cB (-sB)) 0 0 0 0 0 0 0 (-(3 / 2))) 7 (5 / 2, -(7 / 2)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cB (-sB)) 0 0 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_cB⟩
  have T := post_mk (κ := Function.update tri 7 2) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_ray sideL (by decide) rfl rfl rfl rfl rfl) (served_2 sideR (by decide) (by decide) rfl rfl rfl rfl rfl)
  exact look_call sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) ((sg₂ sideR).2.trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d12 : Dest (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 (-(5 / 2)) (-(3 / 2))) 9 (inw (9 / 2) sB (-cB)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_oB⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_ray sideL (by decide) rfl rfl rfl rfl rfl) (served_3 sideR (by decide) (by decide) (by decide) (by decide) on_oB.1.le on_oB.2 at_oB rfl rfl (.inl rfl) (.inl rfl))
  exact look_third sideR T on_oB.1 at_oB rfl rfl rfl

theorem d14 : Dest (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 0 (-(5 / 2)) (-(3 / 2))) 6 (3 / 2, -(7 / 2)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_sB⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_ray sideL (by decide) rfl rfl rfl rfl rfl) (served_3 sideR (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl (.inl rfl) (.inl rfl))
  exact look_call sideR T (fun _ _ => rfl) (sideR.mem.2 (by decide)) ((sg₃ sideR).trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d17 : Dest (st (inw (-(9 / 2)) cA (-sA)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 1 (-(7 / 2), -(7 / 2)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-sA)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_sB⟩
  have T := post_mk (κ := Function.update tri 1 2) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_1 sideL (by decide) rfl rfl rfl rfl rfl) (served_3 sideR (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl (.inr rfl) (.inl rfl))
  exact look_call sideL T (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) ((sg₁ sideL).2.trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d19 : Dest (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 9 (inw (9 / 2) (-(1 / 2)) (-cB)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_sB⟩
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  exact (look_break sideR hc (near_st (near_L i_cA) (near_R i_sB) hc) rfl i_sB.1 fun v W hV => blind_off sideL hc (sideL.leads hc) rfl ⟨by linarith, i_cA.2⟩ (by linarith) off_low rfl (.inr rfl) hV).2 ⟨8, fol10.2 (by decide), rfl⟩ (by linarith)

theorem d21 : Dest (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 0 (inw (-(9 / 2)) (-(1 / 2)) (-sB)) := by
  have hc : Cells (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_sB⟩
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  exact (look_break sideL hc (near_st (near_L i_cA) (near_R i_sB) hc) rfl i_cA.1 fun v W hV => blind_off sideL hc (sideL.leads hc) rfl ⟨by linarith, i_cA.2⟩ (by linarith) off_low rfl (.inl rfl) hV).2 ⟨1, fol10.2 (by decide), rfl⟩ (by linarith)

theorem d23 : Dest (st (inw (-(9 / 2)) cB (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 2 (-(5 / 2), -(7 / 2)) := by
  have hc : Cells (st (inw (-(9 / 2)) cB (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_cB, endR i_sB⟩
  have T := post_mk (κ := Function.update tri 2 2) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_2 sideL (by decide) (by decide) rfl rfl rfl rfl rfl) (served_3 sideR (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl (.inr rfl) (.inl rfl))
  exact look_call sideL T (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) ((sg₂ sideL).2.trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d26 : Dest (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 0 (inw (-(9 / 2)) sB (-cB)) := by
  have hc : Cells (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_oB, endR i_sB⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_3 sideL (by decide) (by decide) (by decide) (by decide) on_oB.1.le on_oB.2 at_oB rfl rfl (.inl rfl) (.inl rfl)) (served_3 sideR (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl (.inr rfl) (.inl rfl))
  exact look_third sideL T on_oB.1 at_oB rfl rfl rfl

theorem d28 : Dest (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 3 (-(3 / 2), -(7 / 2)) := by
  have hc : Cells (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_sB, endR i_sB⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_3 sideL (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl (.inl rfl) (.inl rfl)) (served_3 sideR (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl (.inr rfl) (.inl rfl))
  exact look_call sideL T (fun _ _ => rfl) (sideL.mem.2 (by decide)) ((sg₃ sideL).trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d31 : Dest (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) (3 / 20) (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 0 (inw (-(9 / 2)) (-(1 / 2)) (-cB)) := by
  have hc : Cells (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) (3 / 20) (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_sB, endR i_m⟩
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  exact (look_break sideL hc (near_st (near_L i_sB) (near_R i_m) hc) rfl i_sB.1 fun v W hV => blind_off sideR hc (sideR.leads hc) rfl ⟨by linarith, i_m.2⟩ (by linarith) off_mid rfl (.inl rfl) hV).2 ⟨1, fol10.2 (by decide), rfl⟩ (by linarith)

theorem d34 : Dest (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) oA (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 9 (inw (9 / 2) sA (-cA)) := by
  have hc : Cells (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) oA (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_oA, endR i_oA⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_4 sideL (by decide) (by decide) (by decide) (by decide) on_oA.1.le on_oA.2 at_oA rfl rfl rfl (.inl rfl)) (served_4 sideR (by decide) (by decide) (by decide) (by decide) on_oA.1.le on_oA.2 at_oA rfl rfl rfl (.inl rfl))
  exact look_fourth sideR T on_oA.1 at_oA rfl rfl rfl rfl

theorem d36 : Dest (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 5 (1 / 2, -(7 / 2)) := by
  have hc : Cells (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_oA, endR i_sA⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_4 sideL (by decide) (by decide) (by decide) (by decide) on_oA.1.le on_oA.2 at_oA rfl rfl rfl (.inl rfl)) (served_4 sideR (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl rfl (.inl rfl))
  exact look_call sideR T (fun _ _ => rfl) (sideR.mem.2 (by decide)) ((sg₄ sideR).trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d38 : Dest (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 9 BR := by
  have hc : Cells (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_oA, endR i_sA⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_4 sideL (by decide) (by decide) (by decide) (by decide) on_oA.1.le on_oA.2 at_oA rfl rfl rfl (.inl rfl)) (served_4 sideR (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl rfl (.inr rfl))
  refine look_home sideR T rfl rfl rfl rfl rfl ⟨4, foll_of five10 hc (fol10.2 (by decide)), ?_⟩
  rw [(rowOf₀ sideL).2.2.2]; show (0 : ℝ) ≠ _; norm_num

theorem d40 : Dest (st (inw (-(9 / 2)) oA (-cB)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 0 (inw (-(9 / 2)) sA (-cA)) := by
  have hc : Cells (st (inw (-(9 / 2)) oA (-cB)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_oA, ends_BR⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_4 sideL (by decide) (by decide) (by decide) (by decide) on_oA.1.le on_oA.2 at_oA rfl rfl rfl (.inl rfl)) (served_4 sideR (by decide) (by decide) (by decide) (by decide) le_rfl zero_le_one (at_home (9 / 2)) rfl rfl rfl (.inr rfl))
  exact look_fourth sideL T on_oA.1 at_oA rfl rfl rfl rfl

theorem d42 : Dest (st (inw (-(9 / 2)) sA (-cA)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 4 (-(1 / 2), -(7 / 2)) := by
  have hc : Cells (st (inw (-(9 / 2)) sA (-cA)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_sA, ends_BR⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_4 sideL (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl rfl (.inl rfl)) (served_4 sideR (by decide) (by decide) (by decide) (by decide) le_rfl zero_le_one (at_home (9 / 2)) rfl rfl rfl (.inr rfl))
  exact look_call sideL T (fun _ _ => rfl) (sideL.mem.2 (by decide)) ((sg₄ sideL).trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d44 : Dest (st (inw (-(9 / 2)) sA (-cA)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 0 BL := by
  have hc : Cells (st (inw (-(9 / 2)) sA (-cA)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL i_sA, ends_BR⟩
  have T := post_mk (κ := tri) hc ⟨3, 8, by decide, by decide, by decide⟩ (served_4 sideL (by decide) (by decide) (by decide) (by decide) zero_le_one le_rfl (by rw [one_mul, one_mul]; rfl) rfl rfl rfl (.inr rfl)) (served_4 sideR (by decide) (by decide) (by decide) (by decide) le_rfl zero_le_one (at_home (9 / 2)) rfl rfl rfl (.inr rfl))
  refine look_final sideL T rfl fun f hf => ?_
  have tm := T.team five10 odd10 two_hues twice
  have hj := fol10.1 fun hb => tm.not_foll ((Settle.lead_iff five10 hc).2 ⟨hb, rfl⟩) hf
  rw [← late_rows f hj]
  fin_cases f <;> first | rfl | exact absurd rfl hj.1

end ten

section ten

variable {b X u v y : ℝ} {l f₁ f₂ f₃ f₄ : Fin 10} {x : Fin 10 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈' : ℝ}

/-- The start: all robots idle, the followers at the height `0`, the right leader `1/2` higher. -/
abbrev first : Fin 10 → ℝ × ℝ := st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (1 / 2)) 0 0 0 0 0 0 0 0

theorem first_cells : Cells first (Equiv.refl _) := cells_st ⟨endL i_cA, endR i_cA⟩

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `Now`. -/
def Comes (δ : ℝ) (x y : Fin 10 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five10 twice δ first first_cells) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Now (vis (r.state s))) ∧ Norm tri (r.state N) x y

variable {δ : ℝ} {x' y y' : Fin 10 → ℝ × ℝ} {z d : ℝ × ℝ}

theorem Comes.move {y : Fin 10 → ℝ × ℝ} {p g : ℝ × ℝ} (a : Comes δ x y) (i : Fin 10) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (hc : Cells x' (Equiv.refl _)) (h1 : Now (x', y)) : Comes δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : Now (x, y) := by rw [← m.vis five10]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := Now) odd10 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Comes.look {y y' : Fin 10 → ℝ × ℝ} {p : ℝ × ℝ} (a : Comes δ x y) (i : Fin 10) (hp : x i = p) (hy : y i = p) (hd : Dest x i d) (hcd : FCol 10 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Now (x, y')) : Comes δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : Now (x, y) := by rw [← m.vis five10]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := Now) odd10 two_hues g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem to_first (a : ℝ) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (a, 0) (a, -(7 / 2)) β = (a, -(3 / 2)) := by
  obtain ⟨β, b0, b1, e⟩ := frac (v := 0) (v' := -(3 / 2)) (w := -(7 / 2)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨β, b0, b1, by rw [way_f, e]⟩

theorem to_second (a : ℝ) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (a, 0) (a, -(7 / 2)) β = (a, -(5 / 2)) := by
  obtain ⟨β, b0, b1, e⟩ := frac (v := 0) (v' := -(5 / 2)) (w := -(7 / 2)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨β, b0, b1, by rw [way_f, e]⟩

theorem wh' (S : Side b l f₁ f₂ f₃ f₄) {w u' : ℝ} (hδ : 0 < δ) (h1 : w ≤ u') (h2 : δ ≤ u - u') (h3 : w < u) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (inw b u v) (inw b w v) β = inw b u' v ∧
    (β = 1 ∨ δ ^ 2 ≤ Service.sqDist (inw b u v) (inw b u' v)) := by
  obtain ⟨β, b0, b1, e⟩ := wh (b := b) (v := v) h1 (by linarith) h3
  have h : Service.sqDist (inw b u v) (inw b u' v) = (u' - u) ^ 2 := by
    unfold Service.sqDist inw; simp only; linear_combination (u' - u) ^ 2 * S.sign.2
  exact ⟨β, b0, b1, e, .inr (by rw [h]; nlinarith)⟩

theorem Comes.zero (δ : ℝ) : Comes δ first first := by
  obtain ⟨r, g, m⟩ := init five10 twice δ first first_cells
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five10]; exact .one (inL i_cA) le_rfl off_up, m⟩

end ten

section ten

variable {δ : ℝ}

/-- **First part**: the right leader calls `8` and `7` wrongly on its way, then `6`; the left leader looks for its own dive. -/
theorem run_one (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨t0, t1⟩, ⟨o1, o2⟩, o3, o4⟩ := stops
  have q0 := Comes.zero δ
  have q1 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (1 / 2)) 0 0 0 0 0 0 0 0) (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 0) :=
    q0.look 9 st_r st_r d1 (cell_r (endR i_cA)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd_r _) (cells_st ⟨endL i_cA, endR i_cA⟩) (.one (inL i_cA) (by linarith) off_up)
  have q2 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sA)) 0 0 0 0 0 0 0 0) (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 0) :=
    q1.move 9 st_r st_r (wv (by linarith) (by linarith) (by linarith)) (upd_r _) (cells_st ⟨endL i_cA, endR i_cA⟩) (.one (inL i_cA) (by linarith) off_call)
  have q3 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sA)) 0 0 0 0 0 0 0 0) (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 (-(7 / 2))) :=
    q2.look 8 st_8 st_8 d3 (cell_8 _) (full' δ _ _) (upd_8 _) (cells_st ⟨endL i_cA, endR i_cA⟩) (now_in (inL i_cA) i_cA (by linarith) (.inl rfl) (.inl rfl))
  have q4 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 0) (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 (-(7 / 2))) :=
    q3.move 9 st_r st_r (full _ _) (upd_r _) (cells_st ⟨endL i_cA, endR i_cA⟩) (now_in (inL i_cA) i_cA (by linarith) (.inl rfl) (.inl rfl))
  have q5 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 0) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 (-(7 / 2))) :=
    q4.look 0 st_l st_l d5 (cell_l (endL i_cA)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd_l _) (cells_st ⟨endL i_cA, endR i_cA⟩) (now_in (inL i_cA) i_cA (by linarith) (.inl rfl) (.inl rfl))
  have q6 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 (-(7 / 2))) :=
    q5.move 8 st_8 st_8 (to_first _) (upd_8 _) (cells_st ⟨endL i_cA, endR i_cA⟩) (now_in (inL i_cA) i_cA (by linarith) (.inl rfl) (.inr rfl))
  have q7 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cA (-sB)) 0 0 0 0 0 0 0 (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 0 (-(7 / 2))) :=
    q6.look 9 st_r st_r d7 (cell_r endR') (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd_r _) (cells_st ⟨endL i_cA, endR i_oB⟩) (now_in (inL i_cA) i_cA (by linarith) (.inl rfl) (.inr rfl))
  have q8 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cB (-sB)) 0 0 0 0 0 0 0 (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 0 (-(7 / 2))) :=
    q7.move 9 st_r st_r (wh (by linarith) (by linarith) (by linarith)) (upd_r _) (cells_st ⟨endL i_cA, endR i_cB⟩) (now_in (inL i_cA) i_cB (by linarith) (.inl rfl) (.inr rfl))
  have q9 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) cB (-sB)) 0 0 0 0 0 0 0 (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    q8.look 7 st_7 st_7 d9 (cell_7 _) (full' δ _ _) (upd_7 _) (cells_st ⟨endL i_cA, endR i_oB⟩) (now_in (inL i_cA) i_cB (by linarith) (.inl rfl) (.inr rfl))
  have q10 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 0 (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    q9.move 9 st_r st_r (full _ _) (upd_r _) (cells_st ⟨endL i_cA, endR i_oB⟩) (now_in (inL i_cA) i_oB (by linarith) (.inl rfl) (.inr rfl))
  have q11 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    q10.move 7 st_7 st_7 (to_second _) (upd_7 _) (cells_st ⟨endL i_cA, endR i_oB⟩) (now_in (inL i_cA) i_oB (by linarith) (.inr rfl) (.inr rfl))
  have q12 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) oB (-sB)) 0 0 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    q11.look 9 st_r st_r d12 (cell_r (endR i_sB)) (full' δ _ _) (upd_r _) (cells_st ⟨endL i_cA, endR i_sB⟩) (now_in (inL i_cA) i_oB (by linarith) (.inr rfl) (.inr rfl))
  have q13 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    q12.move 9 st_r st_r (full _ _) (upd_r _) (cells_st ⟨endL i_cA, endR i_sB⟩) (now_in (inL i_cA) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q14 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q13.look 6 st_6 st_6 d14 (cell_6 _) (full' δ _ _) (upd_6 _) (cells_st ⟨endL i_cA, endR i_sB⟩) (now_in (inL i_cA) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q15 : Comes δ (st (inw (-(9 / 2)) cA (-tP)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q14.move 6 st_6 st_6 (full _ _) (upd_6 _) (cells_st ⟨endL i_cA, endR i_sB⟩) (now_in (inL i_cA) i_sB (by linarith) (.inr rfl) (.inr rfl))
  exact q15

end ten

section ten

variable {δ : ℝ}

/-- **Second part**, in the left half in the same way: `1` and `2` are called wrongly, then `3`; in between the right leader looks while the left one is off the four segments. -/
theorem run_two (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comes δ (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨t0, t1⟩, ⟨o1, o2⟩, o3, o4⟩ := stops
  have q15 := run_one hδ hδ'
  have q16 : Comes δ (st (inw (-(9 / 2)) cA (-sA)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q15.move 0 st_l st_l (wv (by linarith) (by linarith) (by linarith)) (upd_l _) (cells_st ⟨endL i_cA, endR i_sB⟩) (now_in (inL i_cA) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q17 : Comes δ (st (inw (-(9 / 2)) cA (-sA)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) (-(7 / 2)) 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q16.look 1 st_1 st_1 d17 (cell_1 _) (full' δ _ _) (upd_1 _) (cells_st ⟨endL i_cA, endR i_sB⟩) (now_in (inL i_cA) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q18 : Comes δ (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) (-(7 / 2)) 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q17.move 0 st_l st_l (full _ _) (upd_l _) (cells_st ⟨endL i_cA, endR i_sB⟩) (now_in (inL i_cA) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q19 : Comes δ (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) 0 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q18.look 9 st_r st_r d19 (cell_r endR') (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd_r _) (cells_st ⟨endL i_cA, endR i_oA⟩) (now_in (inL i_cA) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q20 : Comes δ (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q19.move 1 st_1 st_1 (to_first _) (upd_1 _) (cells_st ⟨endL i_cA, endR i_sB⟩) (now_in (inL i_cA) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q21 : Comes δ (st (inw (-(9 / 2)) cA (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q20.look 0 st_l st_l d21 (cell_l endL') (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd_l _) (cells_st ⟨endL i_oB, endR i_oA⟩) (now_in (inL i_cA) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q22 : Comes δ (st (inw (-(9 / 2)) cB (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) 0 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q21.move 0 st_l st_l (wh (by linarith) (by linarith) (by linarith)) (upd_l _) (cells_st ⟨endL i_cB, endR i_sB⟩) (now_in (inL i_cB) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q23 : Comes δ (st (inw (-(9 / 2)) cB (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q22.look 2 st_2 st_2 d23 (cell_2 _) (full' δ _ _) (upd_2 _) (cells_st ⟨endL i_oB, endR i_oA⟩) (now_in (inL i_cB) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q24 : Comes δ (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) 0 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q23.move 0 st_l st_l (full _ _) (upd_l _) (cells_st ⟨endL i_oB, endR i_sB⟩) (now_in (inL i_oB) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q25 : Comes δ (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q24.move 2 st_2 st_2 (to_second _) (upd_2 _) (cells_st ⟨endL i_oB, endR i_sB⟩) (now_in (inL i_oB) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q26 : Comes δ (st (inw (-(9 / 2)) oB (-sB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q25.look 0 st_l st_l d26 (cell_l (endL i_sB)) (full' δ _ _) (upd_l _) (cells_st ⟨endL i_sB, endR i_oA⟩) (now_in (inL i_oB) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q27 : Comes δ (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q26.move 0 st_l st_l (full _ _) (upd_l _) (cells_st ⟨endL i_sB, endR i_sB⟩) (now_in (inL i_sB) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q28 : Comes δ (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q27.look 3 st_3 st_3 d28 (cell_3 _) (full' δ _ _) (upd_3 _) (cells_st ⟨endL i_sB, endR i_oA⟩) (now_in (inL i_sB) i_sB (by linarith) (.inr rfl) (.inr rfl))
  have q29 : Comes δ (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) sB (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q28.move 3 st_3 st_3 (full _ _) (upd_3 _) (cells_st ⟨endL i_sB, endR i_sB⟩) (now_in (inL i_sB) i_sB (by linarith) (.inr rfl) (.inr rfl))
  exact q29

end ten

section ten

variable {δ : ℝ}

/-- **Third part**: the left leader looks while the right one is off the four segments; then `5` and `4` are called, and both leaders go home. -/
theorem run_three (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comes δ late late' := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, -, -⟩ := nums
  obtain ⟨⟨t0, t1⟩, ⟨o1, o2⟩, o3, o4⟩ := stops
  have q29 := run_two hδ hδ'
  have q30 : Comes δ (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) (3 / 20) (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q29.move 9 st_r st_r (wh (by linarith) (by linarith) (by linarith)) (upd_r _) (cells_st ⟨endL i_sB, endR i_m⟩) (now_in (inL i_sB) i_m (by linarith) (.inr rfl) (.inr rfl))
  have q31 : Comes δ (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) (3 / 20) (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q30.look 0 st_l st_l d31 (cell_l endL') (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd_l _) (cells_st ⟨endL i_oA, endR i_oA⟩) (now_in (inL i_sB) i_m (by linarith) (.inr rfl) (.inr rfl))
  have q32 : Comes δ (st (inw (-(9 / 2)) sB (-cB)) (inw (9 / 2) oA (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q31.move 9 st_r st_r (full _ _) (upd_r _) (cells_st ⟨endL i_sB, endR i_oA⟩) (now_in (inL i_sB) i_oA (by linarith) (.inr rfl) (.inr rfl))
  have q33 : Comes δ (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) oA (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) oA (-cB)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q32.move 0 st_l st_l (full _ _) (upd_l _) (cells_st ⟨endL i_oA, endR i_oA⟩) (now_in (inL i_oA) i_oA (by linarith) (.inr rfl) (.inr rfl))
  have q34 : Comes δ (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) oA (-cB)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q33.look 9 st_r st_r d34 (cell_r (endR i_sA)) (full' δ _ _) (upd_r _) (cells_st ⟨endL i_oA, endR i_sA⟩) (now_in (inL i_oA) i_oA (by linarith) (.inr rfl) (.inr rfl))
  have q35 : Comes δ (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q34.move 9 st_r st_r (full _ _) (upd_r _) (cells_st ⟨endL i_oA, endR i_sA⟩) (now_in (inL i_oA) i_sA (by linarith) (.inr rfl) (.inr rfl))
  have q36 : Comes δ (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q35.look 5 st_5 st_5 d36 (cell_5 _) (full' δ _ _) (upd_5 _) (cells_st ⟨endL i_oA, endR i_sA⟩) (now_in (inL i_oA) i_sA (by linarith) (.inr rfl) (.inr rfl))
  have q37 : Comes δ (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q36.move 5 st_5 st_5 (full _ _) (upd_5 _) (cells_st ⟨endL i_oA, endR i_sA⟩) (now_in (inL i_oA) i_sA (by linarith) (.inr rfl) (.inr rfl))
  have q38 : Comes δ (st (inw (-(9 / 2)) oA (-cB)) (inw (9 / 2) sA (-cA)) (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oA (-cB)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q37.look 9 st_r st_r d38 (cell_r (ends_BR)) (full' δ _ _) (upd_r _) (cells_st ⟨endL i_oA, ends_BR⟩) (now_in (inL i_oA) i_sA (by linarith) (.inr rfl) (.inr rfl))
  have q39 : Comes δ (st (inw (-(9 / 2)) oA (-cB)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) oA (-cB)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q38.move 9 st_r st_r (full _ _) (upd_r _) (cells_st ⟨endL i_oA, ends_BR⟩) (now_on (inL i_oA) (.inr rfl) (.inr rfl))
  have q40 : Comes δ (st (inw (-(9 / 2)) oA (-cB)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sA (-cA)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q39.look 0 st_l st_l d40 (cell_l (endL i_sA)) (full' δ _ _) (upd_l _) (cells_st ⟨endL i_sA, ends_BR⟩) (now_on (inL i_oA) (.inr rfl) (.inr rfl))
  have q41 : Comes δ (st (inw (-(9 / 2)) sA (-cA)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sA (-cA)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q40.move 0 st_l st_l (full _ _) (upd_l _) (cells_st ⟨endL i_sA, ends_BR⟩) (now_on (inL i_sA) (.inr rfl) (.inr rfl))
  have q42 : Comes δ (st (inw (-(9 / 2)) sA (-cA)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sA (-cA)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q41.look 4 st_4 st_4 d42 (cell_4 _) (full' δ _ _) (upd_4 _) (cells_st ⟨endL i_sA, ends_BR⟩) (now_on (inL i_sA) (.inr rfl) (.inr rfl))
  have q43 : Comes δ (st (inw (-(9 / 2)) sA (-cA)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st (inw (-(9 / 2)) sA (-cA)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q42.move 4 st_4 st_4 (full _ _) (upd_4 _) (cells_st ⟨endL i_sA, ends_BR⟩) (now_on (inL i_sA) (.inr rfl) (.inr rfl))
  have q44 : Comes δ (st (inw (-(9 / 2)) sA (-cA)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st BL BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q43.look 0 st_l st_l d44 (cell_l (ends_BL)) (full' δ _ _) (upd_l _) (cells_st ⟨ends_BL, ends_BR⟩) (now_on (inL i_sA) (.inr rfl) (.inr rfl))
  have q45 : Comes δ (st BL BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (st BL BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    q44.move 0 st_l st_l (full _ _) (upd_l _) (cells_st ⟨ends_BL, ends_BR⟩) (.last)
  exact q45

end ten

section ten

variable {δ : ℝ} {x₀ : Fin 10 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five10 twice δ x₀ h₀} {t : ℕ}

/-! ## 7. The state of the last step -/

theorem late_inner {j : Fin 10} : Inner 10 (late j).1 ↔ j ≠ 0 ∧ j ≠ 9 := (fol_iff five10 late_cells).symm.trans fol10

theorem late_tgt {j : Fin 10} (hj : j ≠ 0 ∧ j ≠ 9) : (late' j).2 = -(7 / 2) := by
  fin_cases j
  · exact absurd rfl hj.1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hj.2

theorem row_tri (j : Fin 10) : (tri j = 0 → rowOf tri 0 j = -(3 / 2)) ∧ (tri j = 1 → rowOf tri 0 j = -(5 / 2)) ∧ (tri j = 2 → rowOf tri 0 j = -(7 / 2)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · show row 0 (rk (palette tri) (tri j)) = _; rw [h, rk0, r1]; norm_num
  · show row 0 (rk (palette tri) (tri j)) = _; rw [h, rk1, r2]; norm_num
  · show row 0 (rk (palette tri) (tri j)) = _; rw [h, rk2, r3]; norm_num

/-- The targets at the last step: the followers `3` to `6` are at rest on their rows; the four others have targets at least `1` below theirs. -/
theorem late_two {j : Fin 10} (hj : j ≠ 0 ∧ j ≠ 9) : (tri j = 2 ∧ (late' j).2 - rowOf tri 0 j = 0) ∨ (tri j ≠ 2 ∧ (late' j).2 - rowOf tri 0 j ≤ -1) := by
  rw [late_tgt hj]
  obtain h | h | h : tri j = 0 ∨ tri j = 1 ∨ tri j = 2 := by generalize tri j = a; revert a; decide
  · exact .inr ⟨by rw [h]; decide, by rw [(row_tri j).1 h]; norm_num⟩
  · exact .inr ⟨by rw [h]; decide, by rw [(row_tri j).2.1 h]; norm_num⟩
  · exact .inl ⟨h, by rw [(row_tri j).2.2 h, sub_self]⟩

theorem off_iff (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') (j : Fin 10) : j ∈ offRows r 1 0 0 t ↔ (j ≠ 0 ∧ j ≠ 9) ∧ tri j ≠ 2 := by
  have h : j ∈ offRows r 1 0 0 t ↔ Inner 10 (plc r 1 0 t j).1 ∧ 1 / 4 < |(tgt r 1 0 t j).2 - rowOf tri 0 j| := SevenLastTwoOld.mem_off
  rw [h, ex, ey, late_inner]
  refine and_congr_right fun hj => ⟨fun h => ?_, fun h => ?_⟩
  · rcases late_two hj with ⟨-, h1⟩ | ⟨h1, -⟩
    · rw [h1, abs_zero] at h; norm_num at h
    · exact h1
  · rcases late_two hj with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 h
    · rw [abs_of_neg (by linarith)]; linarith

/-- The followers that have not the last colour. -/
theorem four_iff : ∀ j : Fin 10, ((j ≠ 0 ∧ j ≠ 9) ∧ tri j ≠ tri 6 ↔ j ∈ ({1, 2, 7, 8} : Finset (Fin 10))) ∧ (j ∈ ({1, 2, 7, 8} : Finset (Fin 10)) → (j ≠ 0 ∧ j ≠ 9) ∧ tri j ≠ 2) := by decide

theorem four_half : ∀ j : Fin 10, j ∈ ({1, 2, 7, 8} : Finset (Fin 10)) → (j = 8 ∨ j = 7 ∨ j = 6 ∨ j = 5 → j = 8 ∨ j = 7) ∧ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 → j = 1 ∨ j = 2) := by decide

theorem foreign_iff (ex : plc r 1 0 t = late) (j : Fin 10) : j ∈ foreign r 1 0 (6 : Fin 10) t ↔ j ∈ ({1, 2, 7, 8} : Finset (Fin 10)) := by
  have h : j ∈ foreign r 1 0 (6 : Fin 10) t ↔ Inner 10 (plc r 1 0 t j).1 ∧ tri j ≠ tri 6 := mem_foreign
  rw [h, ex, late_inner]; exact (four_iff j).1

/-- Follower `5` is on its row with its target, and follower `6` of the same colour is closer to its leader: C1 does not hold. -/
theorem late_free (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') : ¬ C1 r 1 0 0 t := fun h => by
  have o : ∀ j : Fin 10, tri j = 2 → j ∉ offRows r 1 0 0 t := fun j h hj => ((off_iff ex ey j).1 hj).2 h
  refine h ⟨(5 : Fin 10), (6 : Fin 10), o 5 (by decide), by rw [ex]; exact late_inner.2 (by decide), by rw [ex, ey]; unfold late late'; rw [st_5, st_5], ?_, o 6 (by decide), by rw [ex]; exact late_inner.2 (by decide), (by decide : (6 : Fin 10) ≠ 5)⟩
  rintro ⟨β, p, hp, -, hk⟩
  have k6 := hk (6 : Fin 10) (o 6 (by decide)) (by rw [ex]; exact (late_inner.2 (by decide)).foll) rfl
  have k3 := hk (3 : Fin 10) (o 3 (by decide)) (by rw [ex]; exact (late_inner.2 (by decide)).foll) rfl
  rw [ex] at hp k6 k3
  rcases lead_or late_cells hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have k6 : |(1 / 2 : ℝ) - 9 / 2| ≤ |(3 / 2 : ℝ) - 9 / 2| := k6
    rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)] at k6; norm_num at k6
  · have k3 : |(1 / 2 : ℝ) - -(9 / 2)| ≤ |(-(3 / 2) : ℝ) - -(9 / 2)| := k3
    rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at k3; norm_num at k3

/-- The foreign followers of one half. -/
theorem late_pair (ex : plc r 1 0 t = late) {β : ℝ} (hβ : Base 10 β) : (foreign r 1 0 (6 : Fin 10) t ∩ halfOf (plc r 1 0 t) β).card = 2 := by
  have h : ∀ {b l f₁ f₂ f₃ f₄}, Side b l f₁ f₂ f₃ f₄ → f₁ ≠ f₂ ∧ (f₁ ∈ ({1, 2, 7, 8} : Finset (Fin 10)) ∧ f₂ ∈ ({1, 2, 7, 8} : Finset (Fin 10))) ∧
      (∀ j ∈ ({1, 2, 7, 8} : Finset (Fin 10)), j = f₁ ∨ j = f₂ ∨ j = f₃ ∨ j = f₄ → j = f₁ ∨ j = f₂) := fun {b l f₁ f₂ f₃ f₄} S => by
    rcases S with ⟨-, -, rfl, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl, rfl, rfl⟩
    · exact ⟨by decide, by decide, fun j hj => (four_half j hj).1⟩
    · exact ⟨by decide, by decide, fun j hj => (four_half j hj).2⟩
  have key : ∀ {b l f₁ f₂ f₃ f₄}, Side b l f₁ f₂ f₃ f₄ → (foreign r 1 0 (6 : Fin 10) t ∩ halfOf (plc r 1 0 t) b).card = 2 := fun {b l f₁ f₂ f₃ f₄} S => by
    obtain ⟨ne, ⟨m1, m2⟩, only⟩ := h S
    refine Finset.card_eq_two.2 ⟨f₁, f₂, ne, Finset.ext fun j => ?_⟩
    have two : j ∈ ({f₁, f₂} : Finset (Fin 10)) ↔ j = f₁ ∨ j = f₂ := by simp
    rw [Finset.mem_inter, foreign_iff ex, mem_half, ex]
    refine Iff.trans ?_ two.symm
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact only j h1 (S.mem.1 (in_of late_cells (S.leads late_cells) (late_team.lead_near (S.leads late_cells)) h2 h3))
    · intro h2
      exact ⟨by rcases h2 with rfl | rfl <;> assumption, at_f late_cells (S.mem.2 (h2.imp_right .inl))⟩
  rcases (base10 β).1 hβ with rfl | rfl
  exacts [key sideR, key sideL]

/-- **The state of the last step is `BothLast`** for follower `6` and the level `0`. -/
theorem late_both (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') : BothLast r 1 0 (6 : Fin 10) 0 t := by
  have e : foreign r 1 0 (6 : Fin 10) t = ({1, 2, 7, 8} : Finset (Fin 10)) := Finset.ext (foreign_iff ex)
  have c4 : (foreign r 1 0 (6 : Fin 10) t).card = 4 := by rw [e]; exact (by decide : ({1, 2, 7, 8} : Finset (Fin 10)).card = 4)
  have r6 : rowOf tri 0 6 = -(7 / 2) := (row_tri 6).2.2 (by decide)
  have mem : ∀ j : Fin 10, j ∈ foreign r 1 0 (6 : Fin 10) t → (j ≠ 0 ∧ j ≠ 9) ∧ tri j ≠ 2 := fun j hj => by
    exact (four_iff j).2 ((foreign_iff ex j).1 hj)
  have lead : ∀ β p, Leads (plc r 1 0 t) β p → tri p = tri 6 := fun β p hp => by
    rw [ex] at hp
    rcases lead_or late_cells hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have l9 : Leads (plc r 1 0 t) (9 / 2) 9 := by rw [ex]; exact sideR.leads late_cells
  refine ⟨⟨card3, rk2, ⟨9 / 2, 9, l9, lead _ _ l9⟩, fun h => absurd h (by show ¬ (10 : ℕ) = 8; norm_num), fun j hj => ?_, by rw [c4]; norm_num, fun β hβ => (late_pair ex hβ).le, late_free ex ey⟩,
    le_rfl, lead, c4, fun β hβ => late_pair ex hβ, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := mem j hj
    have h3 := late_rows j h1
    refine ⟨fun h => ?_, ?_⟩
    · rw [ex, ey] at h
      rcases late_two h1 with ⟨h4, -⟩ | ⟨-, h4⟩
      · exact h2 h4
      · rw [h, h3, sub_self] at h4; norm_num at h4
    · show (tgt r 1 0 t j).2 ≤ rowOf tri 0 6 + 1 / 4
      rw [ey, late_tgt h1, r6]; norm_num
  · show gap tri (plc r 1 0 t) 0 j = 0
    rw [ex]; unfold gap; rw [late_rows j (mem j hj).1, sub_self]
  · show rowOf tri 0 6 ≤ (tgt r 1 0 t j).2
    rw [ey, late_tgt (mem j hj).1, r6]

/-! ## 8. The state is reached from rest -/

/-- The run up to the last look. -/
theorem to_last {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five10 twice δ first first_cells) (N t : ℕ), SevenLooseRun.Good r ∧ t < N ∧ (∀ s ≤ t, Now (vis (r.state s))) ∧
    r.Looks t 6 ∧ vis (r.state t) = (late, late') ∧ (vis (r.state (t + 1))).2 6 = (3 / 2, -(15 / 4)) := by
  obtain ⟨r, N, g, ok, m⟩ := run_three hδ hδ'
  obtain ⟨r', N', g', E, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 6) (d := (3 / 2, -(15 / 4))) odd10 two_hues g m (by unfold late late'; rw [st_6, st_6]) look_last
    (cell_6 _) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd_6 _) (cells_st ends_B) trivial trivial
  refine ⟨r', N', t, g', t2, fun s hs => ?_, hl, vt, by
    rw [vt']
    exact st_6 (L := BL) (R := BR) (h₁ := -(7 / 2)) (h₂ := -(7 / 2)) (h₃ := -(7 / 2)) (h₄ := -(7 / 2)) (h₅ := -(7 / 2)) (h₆ := -(15 / 4)) (h₇ := -(7 / 2)) (h₈ := -(7 / 2))⟩
  rcases le_total s N with h | h
  · rw [E.old s h]; exact ok s h
  · rw [hall s h hs]; exact .last

/-- **`HueSame` occurs at a first last step after a rest**: ten robots, the three colours `tri`, every least move `0 < δ ≤ 1/50`.  There is an admitted run from idle robots in a frame, `RestRooted` at time `0`, and a
time `t` with: the start is not over up to `t`; the first last step is at `t`; at `t` both leaders are on their base columns with their targets; follower `6` is called and gets the target `1/4` below its row; and
`HueSame` holds at `t`. -/
theorem same_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five10 twice δ first first_cells) (t : ℕ),
    (EAdmitted (axesAt δ) (SevenNotRich.team five10 tri twice first first_cells).1 r ∧ Duo r 1 0 (Equiv.refl _) (9 / 2) (-(9 / 2)) 9 0 ∧ IsFrame 10 1 0 (Finset.univ.image (points first)) ∧
      (plc r 1 0 0 = first ∧ tgt r 1 0 0 = first) ∧ SevenLastOutsideOld.RestRooted r 1 0 (9 / 2) (-(9 / 2)) 9 0 0) ∧
    ((∀ s ≤ t, ¬ Over r 1 0 s) ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t) ∧
    (plc r 1 0 t = late ∧ tgt r 1 0 t = late' ∧ ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β) ∧
    (SevenLooseCut.Called r 1 0 t 6 ∧ tgt r 1 0 (t + 1) 6 = (3 / 2, -(15 / 4))) ∧ HueSame r 1 0 t := by
  obtain ⟨r₀, N, t, g, htN, hO, hl, vt, vt'⟩ := to_last hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd10 two_hues hδ hr
  have hF := (framed_points five10 first_cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 6 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, Now (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = late := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = late' := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) 6 = (3 / 2, -(15 / 4)) := (congrArg (fun q => q.2 6) (V (t + 1) htN)).trans vt'
  have D : Duo r 1 0 (Equiv.refl _) (9 / 2) (-(9 / 2)) 9 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(9 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads late_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or late_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => now_open (nw s h)
  have e0 : plc r 1 0 0 = first := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (9 / 2) (-(9 / 2)) 9 0 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = first := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => no_last (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W : offs (9 / 2) (plc r 1 0 0 9).1 ≤ 0 ∧ offs (-(9 / 2)) (plc r 1 0 0 0).1 ≤ 0 := by
    obtain ⟨c0, -⟩ := i_cA
    rw [e0]
    exact ⟨by rw [show first 9 = _ from st_r, offs_pt sideR]; linarith, by rw [show first 0 = _ from st_l, offs_pt sideL]; linarith⟩
  have K := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 10; norm_num) (f0.trans e0.symm) W
  have home : ∀ β p, Leads (plc r 1 0 t) β p → plc r 1 0 t p = (β, 0) ∧ tgt r 1 0 t p = (β, 0) := fun β p hp => by
    rw [xt] at hp ⊢
    rw [yt]
    rcases lead_or late_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have C : SevenLooseCut.Called r 1 0 t 6 := by
    refine ⟨by rw [xt]; exact late_inner.2 (by decide), L, fun h => ?_⟩
    rw [zt, xt] at h
    have h : (-(15 / 4) : ℝ) = -(7 / 2) := congrArg Prod.snd h
    norm_num at h
  refine ⟨r, t, ⟨hr, D, hF, ⟨e0, f0⟩, K⟩, ⟨no, nl, .inl ⟨6, C, fun β p hp => by rw [(home β p hp).1]⟩⟩, ⟨xt, yt, fun β p hp => by rw [(home β p hp).1, (home β p hp).2]; exact ⟨rfl, rfl⟩⟩,
    ⟨C, zt⟩, 6, 0, C, by rw [xt]; exact late_views, ?_, ⟨1, by rw [xt]; exact late_inner.2 (by decide), ?_⟩, late_both xt yt⟩
  · rintro ⟨i, j, ⟨i1, i2⟩, ⟨j1, j2⟩, ne⟩
    have key : ∀ k : Fin 10, k ∉ offRows r 1 0 0 t → Inner 10 (plc r 1 0 t k).1 → tri k = 2 := fun k k1 k2 => by
      rw [xt] at k2
      by_contra h
      exact k1 ((off_iff xt yt k).2 ⟨late_inner.1 k2, h⟩)
    exact ne ((key i i1 i2).trans (key j j1 j2).symm)
  · show (tgt r 1 0 t 1).2 - rowOf tri 0 1 ≤ -(3 / 4)
    rcases late_two (j := 1) (by decide) with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by decide)
    · rw [yt]; linarith

end ten


end SevenLastHueSame

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
