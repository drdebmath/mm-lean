module

public import MobilityMatters.Survey.Separation.Async.SevenOddCrew
public import MobilityMatters.Survey.Separation.Async.SevenOddFinal

/-!
# Seventh revision, seven or nine robots, two colours: every run after an `Entry` ends in time, or it comes to one state

Hub task 7594, after tasks 7585, 7591 and 7593 (`SevenOddLeftLast.lean`, `SevenOddReach.lean`); task 7604 has generalised it from `n = 7`: the count to every odd `n ≥ 5`, the final phase to `7 ≤ n ≤ 9`; task 7607 has relaxed `7 ≤ n` to `5 ≤ n` in helper lemmas (named in the table) for `SevenOddTwoFive.lean`.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189
(the signals p. 187, the last signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The accounts, the states and the numbers are ours.  No survey row is booked.

**Results.**  Two colours, a leader `l` of any rank, every admitted run.  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near the row.

* `stopped_last`: **for every odd `n ≥ 5`** and every team, from any time after `Dropped` the run ends or comes to its first `LastPhase` within `steps n (δ / α)` epochs, and there the account `StopAcc` holds.
* `stopped_ends`, `stopped_held`: for odd `n` with `7 ≤ n ≤ 9` the run ends, or this `LastPhase` is the state `StopLevel`.
* `stopped_loose`: **the statement of `SevenOddLeft.LooseTwo` for `n = 7` holds if two followers have the colour of the leader**, with the constant `1008`.  The last four hypotheses of `LooseTwo` are not needed.
* `stopped_any`: for **every** team, from `Held` the run ends in this time, or it comes to the state `StopLevel`: the leader is on the middle column, only one follower `i` has its colour, and the others have targets at `ρ - 1/10` or higher.
* `stopped_level_run`: **`StopLevel` occurs after an `Entry`**, at the time of `Held`, and there the step below fails: for no level `V` the run is in one of the three states of `stopped_final`.

**What this does not say.**  This file does not prove `LooseTwo` for `n = 7` in full: teams in which only one follower has the colour of the leader are left at `StopLevel`; `SevenOddLevel.lean` goes on from there.  For odd `n ≥ 11` nothing is said about the time after the first `LastPhase`; for `n = 5` `stopped_low` and `stopped_state` say something about it, and `SevenOddTwoFive.lean` goes on from there.  `stopped_level_run` refutes a step of the proof, not the bound: it does not say that the run is long.
A run that ends has come to `Over` or to rest once; what follows is not said here.

## Which step needs three colours

*What bounds the level from below.*  With three colours `SevenOddWrongCalls.Acc` uses that the wrong calls for the last rank are few.  With two colours the prices alone suffice.  Rule W leaves `1/10` for all wrong calls together.

* `n ≤ 9`.  Two calls, one of them next to the middle column and the other at most two columns from it, cost more than `1/10` (`stopped_near`).  A follower is only called for a wrong rank after the followers nearer to the middle, except the one that looks, have been paid.  So **at most one follower is paid, and it is next to the middle column** (`StopAcc.one`).
* `n ≥ 11`.  Several followers can be paid.  All followers together cost at least `(1 - sin τ) / 3`, `τ = π / (2n)`, and one costs at most `τ / 3`, so after any three are left out there is still one that is not paid (`stop_dear`).

So the level stays in `[ρ - 1/10, ρ]`, and whichever follower is left out, another one is neither paid nor called (`StopAcc.pin`).  A leader that comes home from a signal point during a call pays for it by the way down (`SevenOddCount.homecoming_pays`); for `n ≤ 9` it is too low for that (`stopped_too_low`).
The account `StopAcc` is a new structure since `Acc` is not true here: a break is `6` deep and not `7`, and there is no list of wrong calls.

*The count* (`stopped_last`) is that of `SevenOddReach`: `StopAcc` has the interface `SevenOddReach.Sys` (`stop_sys`), so `SevenOddReach.Tr.ends` bounds the epochs up to the first `LastPhase`.

*The first `LastPhase`* (`stopped_rows`) is the step that needs more than two colours, or a second follower with the colour of the leader.  From here on `7 ≤ n ≤ 9`.  The leader sees all followers but one on a pattern.  If two of them have different ranks, or one has been served, the pattern fixes the level: they rest on their rows for `V`
(`StopTwo`).  Then the run is in one of three states (`stopped_final`): nobody is above its row (`StopLow`), the missing follower `i` is above its row (`StopUp`), or `i` rests on the level (`SevenOddHeld.In`).  Each has a bound (`stop_low_end`, `stop_up_end`, `SevenOddLeft.calm`).
Three colours give two ranks among the followers of the pattern.  With two colours this fails exactly if `i` is the only follower with the colour of the leader (`stopped_level`): **followers of one colour that nobody has called yet, side by side near the row, are also a pattern**.
Then `i` reads a last signal for a false level, and its target can rise.  In the run of `SevenOddPended.raised_signal`, which starts in the same way, it does rise.

## Status

`Run`: `0 < δ`, an admitted run, `n ≥ 5` odd, two different colours, `palette` of size `2`, an `Entry` at `s`, `l` leads at `s`, `t₀ ≥ s` with `Dropped` for the row `ρ`.  `Fix`: as in `SevenOddHeld`.  `Quiet`: no complete break (`WaitAt`) in the places.
`Acc₂`: `StopAcc`, `Fix`, two colours.  `Event`: one move or one *Look* (`Ev`).  `Look i`: robot `i` rests, looks and gets the target `y' i`, the other targets stay.  `Fresh t`: since `t₀` and before `t` the run was not over and not in the final phase.
`Going`: `SevenOddHeld.Going` from `s` to `T`, and not `Soon` in this time; it only negates the conclusion of `stopped_last_ends`, where it is proved.

| statement | status | hypotheses |
|---|---|---|
| `stop_near_iff`, `stop_tau`, `stopped_wt` | PROVED | `Fix`; for `stop_near_iff` a follower; for the others the number of robots and columns named, two colours |
| `stopped_near`, `stopped_too_low` | PROVED | `n ≤ 9`, two colours, `Fix`; followers in the named columns; for the last a signal point |
| `stop_dear` | PROVED | `n ≥ 11`, two colours, `Fix`, a set of followers that costs at most `1/10` |
| `StopAcc.pos`, `.top`, `.one`, `.pin`, `.level`, `.paid` | PROVED | `Acc₂`; for `.one` `n ≤ 9`; for `.level` and `.paid` all followers but `i` on `Ξ` or on their rows and the leader at most `1/3` under `Ξ`, nearer than `2/5`; for `.paid` a pending call whose cost is covered |
| `StopAcc.sides`, `.settled`, `.move` | PROVED | `StopAcc`, `Fix`; for `.settled` a complete break; for `.move` a move, `Fix` after it |
| `StopAcc.of_call`, `.of_view`, `.good_view` | PROVED | `Acc₂` (`.of_view` without the colours), the leader on a signal point or on the way to one in a good view under `Ξ`, and the fields of the new account as named |
| `StopAcc.foll_look`, `.lead_look` | PROVED | `Acc₂`, `Quiet`, `Look`; **alternative in the conclusion**: `LastPhase` |
| `stop_sid_move`, `stop_sid_foll`, `stop_sid_lead`, `stop_call_out`, `stop_md_move`, `stop_arrive`, `stop_ry_move`, `stop_lead_mid`, `stop_look_md` | PROVED | `Acc₂` with the invariants `Sid`, `Md`, `StopRy` before the event (each only where it is named), `Quiet` and `Look`, or a move; `n ≤ 9` for `stop_sid_foll`, `stop_lead_mid`, `stop_look_md`; **alternative** for a *Look*: `LastPhase` |
| `stop_anew` | PROVED | `Acc₂` for the row `R`, the leader on a signal point of `i` under `Ξ`, all others on `Ξ` or on their rows, those with targets at `R - 1/10` or higher at rest, the target of `i` at most `Ξ - 1` |
| `stop_step`, `stop_sys`, `stop_deep` | PROVED | two colours; `Fix`, `Quiet`, not `LastPhase`, an `Event`; for `stop_deep` a *Look* of the leader at `ρ - 43/5` or higher, all followers at `ρ - 13/5` or higher |
| `stop_start` | PROVED | the followers have targets at `ρ - 1/10` or higher, the leader rests at `ρ`, nearer than `2/5` to the middle |
| `stopped_account` | PROVED | `Run`, `n ≤ 9`; **alternative**: `Over` or `LastPhase` before `t` |
| `stopped_last` | PROVED | `Run`, `Fresh t`, `steps n (δ / α)` epochs; the conclusion is the end or the first `LastPhase`, with `StopAcc` |
| `StopBnd.*`, `StopGone.*`, `StopLow.*`, `StopFall.move`, `StopUp.*`, `stop_mid`, `stop_serve`, `stop_break`, `stop_first`, `stop_rows` | PROVED | the state named, `Fix`, two colours, `Quiet` and an `Event` where they are named; `n ≥ 5` for `StopLow.step`; **`StopSize`** (`7 ≤ n`, or `n ≥ 5` and all followers but `i` rest on their rows) for most of `StopUp`; `StopLow.step` with the leader off the middle column; `StopUp.step` if not all robots rest |
| `stop_two` | PROVED | `7 ≤ n` |
| `stop_pair` | PROVED | `n ≥ 5` |
| `StopSize.next` | PROVED | `StopSize`, an `Event` after which the followers at rest but `i` are at rest |
| `stopped_two` | PROVED | `Fix`, **two followers with the colour of the leader** |
| `stopped_level` | PROVED | `StopAcc`, `Fix`, the leader on the middle column, not `StopTwo` |
| `stopped_low` | PROVED | `Acc₂` (`n ≥ 5`), `Sid`, the leader on the middle column, a pattern without `i`, **`StopTwo`** |
| `stopped_base` | PROVED | `StopAcc`, `Md`, `Fix`, the leader on the middle column, no pending call, a follower that is not paid on its row for `V` |
| `stopped_state` | PROVED | `Acc₂`, `Sid`, `Md`, `StopRy`, `5 ≤ n ≤ 9`, the leader on the middle column, no pending call; the followers but `i` not above their rows, those that are not paid at rest there |
| `stopped_rows`, `stopped_final` | PROVED | `Acc₂`, `Sid`, the leader on the middle column, a pattern without `i`, `7 ≤ n ≤ 9`, **`StopTwo`**; for `stopped_final` also `Md`, `StopRy` |
| `stop_quiet`, `stop_gone_end`, `stop_low_end`, `stop_exit_end`, `stop_up_end` | PROVED | `Going`, two colours, the state named, the epochs named; `n ≥ 5`, and `StopSize` for `stop_up_end` |
| `stopped_last_ends` | PROVED | `Run`, `7 ≤ n ≤ 9`, `Fresh t`, `LastPhase` at `t`; **alternative**: `StopLevel` at `t` |
| `stopped_ends` | PROVED | `Run`, `7 ≤ n ≤ 9`, `Fresh t`, `stoppedTime n (δ / α)` epochs; **alternative**: the first `LastPhase` is `StopLevel` |
| `stop_level_two` | PROVED | two followers with the colour of the leader |
| `stopped_time_le` | PROVED | `0 < δ`, `0 < α`, `n = 7`, the size of the start |
| `stopped_held` | PROVED | `0 < δ`, an admitted run, `n` odd, `7 ≤ n ≤ 9`, two different colours, `palette` of size `2`, an `Entry` at `s`, `Held` at `t₁`; **alternative**: `StopLevel` |
| `stopped_any` | PROVED | as `stopped_held`, `n = 7`, `1008` times `epochs` epochs; **alternative**: `StopLevel` |
| `stopped_loose` | PROVED | as `stopped_any`, and **two followers with the colour of the leader** |
| `stop_olds` | PROVED | `0 ≤ q ≤ 1/100` |
| `stopped_level_run`: `stopped_final` without `StopTwo` is **REFUTED** at a state after an `Entry` | PROVED | the colours of `SevenOddPended.tint`, spacing `1`, `0 < δ ≤ 1/100` |
| `SevenOddLeft.LooseTwo` for `n = 7` and one follower with the colour of the leader | here only up to `StopLevel`; PROVED in `SevenOddLevel.lean` | |
| the end after the first `LastPhase` for `n = 5` | not here; PROVED in `SevenOddTwoFive.lean` | |
| the end after the first `LastPhase` for odd `n ≥ 11` | OPEN | |

Items (2) and (3) of the task (the first low target with `Team`, and the way on after `RisingServed`) were for the case that the count fails.  If two followers have the colour of the leader, `stopped_loose` gives the end from `Held` without them.  They were not attempted for the other teams.

**No search was run for this file.**  The count was carried over by hand from three colours, and the run of `stopped_level_run` was found by hand; the theorems prove every step.

## Open, with remarks by hand that are not proved

1. `n ≥ 11`: at the first `LastPhase` several followers can be below their rows, and `StopLow` and `StopUp` have one at most.  The states are listed in `SevenOddTwoNine.TwoNineLeft`.
2. `n = 5`: besides `i` and a paid follower only two others are left, and they do not fix the level of the pattern.  The states that come from this are in `SevenOddTwoFive.lean`, where the end is proved.

## Adapted, not reused

`StopAcc` and its lemmas follow `SevenOddWrongCalls.Acc`, the invariants follow `SevenOddAfterLast`, and `StopBnd`, `StopLow`, `StopUp` follow `SevenOddLeftLast`; those are stated for three colours and other bounds.  The start of `stopped_level_run` repeats that of
`SevenOddPended.raised_signal`, which does not give the state at its middle.
-/

@[expose] public section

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

namespace SevenOddStopped

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff same_col col_at mix_abs)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Brk Sd Dn rad lead_see way_ray event)
open SevenOddShort (goal)
open SevenOddSink (wt wt_eq wt_le wt_pos serve)
open SevenOddTwo (cost)
open SevenOddAfterLast (Sid Md SidAt MdAt row_mono ray_keeps)
open SevenOddEnter (Entry Soon NearRow)
open SevenRowRest (Dropped)
open SevenOddReach (Call call_of left ranks ranks_le ranks_mono ranks_lt left_mono left_drop Short Sys sig_level)
open SevenOddLeftLast (Ev look_of persist Ldr dn_low dn_move brk_flat Om ev_at idle_at rest_all later not_soon)
open SevenOddSink (Rd)
open SevenOddMates (Hi hi_ray)
open SevenOddHeld (out_step rad_ge rad_eq lev gd_two)
open SevenQuiet (looks_in)
open SevenOddWrongCalls (Ended Had LastPhase Fl Pend Free Bk nearer pays on_ring same_side home_turn)

/-! ## The prices for two colours -/

/-- **The follower `j` is in a column next to the middle one.** -/
def StopNear {n : ℕ} (e : Fin n ≃ Fin n) (j : Fin n) : Prop := |((e j : ℕ) : ℝ) - half n| = 1

section prices

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {p : ℝ × ℝ} {ρ V : ℝ} {k : ℕ}

theorem stop_near_iff (C : Fix col x y e l) (hj : j ≠ l) : StopNear e j ↔ |(x j).1| = 1 := by
  unfold StopNear; rw [col_at C.hc (C.inn hj)]

/-- The step `π / (2 n)` of the angles of the signals, for at most nine robots. -/
theorem stop_tau (hn : 5 ≤ n) (h9 : n ≤ 9) : 0.1745 ≤ Real.pi / ((n : ℝ) * (2 : ℕ)) ∧ Real.pi / ((n : ℝ) * (2 : ℕ)) ≤ 0.3142 := by
  have h1 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ 9 := by exact_mod_cast h9
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith
  · rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith

/-- **The price of a follower** at the distance `d` from the middle column. -/
theorem stopped_wt (c2 : (palette col).card = 2) (C : Fix col x y e l) (hj : j ≠ l) {d : ℕ} (h : |(x j).1| = d) :
    wt n (palette col).card e j = 2 * Real.sin (Real.pi / ((n : ℝ) * (2 : ℕ)) / 2) * Real.cos ((2 * d - 1 / 2) * (Real.pi / ((n : ℝ) * (2 : ℕ)))) / 3 := by
  have ea : ang n 2 0 (x j).1 2 = 2 * d * (Real.pi / ((n : ℝ) * (2 : ℕ))) := by
    unfold ang; rw [sub_zero, h]; push_cast; ring
  rw [wt_eq C hj, c2]
  unfold cost
  rw [ea, Real.sin_sub_sin]
  congr 3 <;> ring_nf

/-- **A price next to the middle column and one at the distance `1` or `2` are together more than `1/10`**, for at most nine robots.  This is false for `n = 11`: two followers next to the middle cost `.093` there. -/
theorem stopped_near (c2 : (palette col).card = 2) (C : Fix col x y e l) (h9 : n ≤ 9) (hj : j ≠ l) (hq : q ≠ l) (h1 : |(x j).1| = 1) {d : ℕ} (d2 : d ≤ 2) (hd : |(x q).1| = d) :
    1 / 10 < wt n (palette col).card e j + wt n (palette col).card e q := by
  obtain ⟨t1, t2⟩ := stop_tau C.hn h9
  rw [stopped_wt c2 C hj (d := 1) (by rw [h1]; norm_num), stopped_wt c2 C hq hd]
  generalize Real.pi / ((n : ℝ) * (2 : ℕ)) = t at *
  have s1 := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
  have c1 := Real.one_sub_sq_div_two_le_cos (x := (2 * (1 : ℕ) - 1 / 2) * t)
  have c3 := Real.one_sub_sq_div_two_le_cos (x := (2 * (d : ℝ) - 1 / 2) * t)
  have hd' : (0 : ℝ) ≤ d ∧ (d : ℝ) ≤ 2 := ⟨Nat.cast_nonneg d, by exact_mod_cast d2⟩
  have c4 : ((2 * (d : ℝ) - 1 / 2) * t) ^ 2 ≤ (7 / 2 * t) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith
  have s2 : 0.0868 + (t - 0.1745) * 0.48 ≤ Real.sin (t / 2) := by nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2)]
  have c5 : 2 - 29 / 4 * t ^ 2 ≤ Real.cos ((2 * (1 : ℕ) - 1 / 2) * t) + Real.cos ((2 * (d : ℝ) - 1 / 2) * t) := by push_cast at c1 ⊢; nlinarith
  have c6 : 0 < 2 - 29 / 4 * t ^ 2 := by nlinarith
  have key : 0.15 < (0.0868 + (t - 0.1745) * 0.48) * (2 - 29 / 4 * t ^ 2) := by
    have a := sub_nonneg.2 t1
    have b := sub_nonneg.2 t2
    nlinarith [mul_nonneg a b, mul_nonneg (mul_nonneg a b) a, mul_nonneg (mul_nonneg a b) b]
  have := mul_le_mul s2 c5 c6.le (by linarith)
  linarith

/-- **All followers but three cost more than `1/10`**, two colours, eleven robots or more. -/
theorem stop_dear (c2 : (palette col).card = 2) (C : Fix col x y e l) (h11 : 11 ≤ n) {P : Finset (Fin n)} (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (i q g : Fin n) :
    ∃ j, j ≠ l ∧ j ≠ i ∧ j ≠ q ∧ j ≠ g ∧ j ∉ P := by
  by_contra hc
  push Not at hc
  have hnr : (11 : ℝ) ≤ n := by exact_mod_cast h11
  obtain ⟨h, hh⟩ := id C.ho
  have hhr : (n : ℝ) = 2 * h + 1 := by exact_mod_cast hh
  have hlc : ((e l : ℕ) : ℝ) = h := by rw [SevenOddCount.lead_col C]; unfold half; rw [hhr]; ring
  have hel : (e l : ℕ) = h := by exact_mod_cast hlc
  obtain ⟨t, ht⟩ : ∃ t, t = Real.pi / ((n : ℝ) * (2 : ℕ)) := ⟨_, rfl⟩
  have hpi : (n : ℝ) * t = Real.pi / 2 := by rw [ht]; push_cast; field_simp
  have t0 : 0 < t := by rw [ht]; have := Real.pi_pos; positivity
  have t1 : t ≤ 0.143 := by nlinarith [Real.pi_lt_d4]
  let f : ℕ → ℝ := fun d => (Real.sin (2 * d * t) - Real.sin (2 * d * t - t)) / 3
  have ew : ∀ j, j ≠ l → wt n (palette col).card e j = f (if (e j : ℕ) < h then h - (e j : ℕ) else (e j : ℕ) - h) := fun j hj => by
    have key : ∀ d : ℕ, |(x j).1| = d → wt n (palette col).card e j = f d := fun d hd => by
      have ea : ang n 2 0 (x j).1 2 = 2 * d * t := by unfold ang; rw [sub_zero, hd, ← ht]; push_cast; ring
      rw [wt_eq C hj, c2]; unfold cost; rw [ea, ← ht]
    refine key _ ?_
    rw [col_at C.hc (C.inn hj), show half n = h by unfold half; rw [hhr]; ring]
    split_ifs with hlt
    · rw [Nat.cast_sub hlt.le, abs_sub_comm, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hlt.le])]
    · have hlt := not_lt.1 hlt
      rw [Nat.cast_sub hlt, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hlt])]
  have sup : ∀ j, j ≠ l → wt n (palette col).card e j ≤ t / 3 := fun j hj => by
    have key : ∀ d : ℕ, f d ≤ t / 3 := fun d => by
      show (Real.sin (2 * d * t) - Real.sin (2 * d * t - t)) / 3 ≤ t / 3
      linarith [SevenOddCount.sin_step_le (a := 2 * d * t) t0.le (by linarith)]
    rw [ew j hj]; exact key _
  have e1 : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j = 2 * ∑ i ∈ Finset.range h, f (i + 1) := by
    have e3 : ∑ c ∈ Finset.range n, (if c = h then 0 else f (if c < h then h - c else c - h)) = 2 * ∑ i ∈ Finset.range h, f (i + 1) := by rw [hh]; exact SevenOddCount.sum_sides f h
    rw [← e3, ← Fin.sum_univ_eq_sum_range (fun c => if c = h then 0 else f (if c < h then h - c else c - h)), ← Equiv.sum_comp e, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    rw [show (if (e l : ℕ) = h then (0 : ℝ) else f (if (e l : ℕ) < h then h - (e l : ℕ) else (e l : ℕ) - h)) = 0 from ite_eq_left hel, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.ne_of_mem_erase hj
    rw [ew j hj]
    exact (ite_eq_right fun h' => hj (e.injective (Fin.ext (Eq.trans h' hel.symm)))).symm
  have e2 : (1 - Real.sin t) / 6 ≤ ∑ i ∈ Finset.range h, f (i + 1) := by
    have h1 := Finset.sum_range_sub (fun i : ℕ => Real.sin ((2 * i + 1) * t) / 6) h
    have h2 : ∑ i ∈ Finset.range h, (Real.sin ((2 * ((i + 1 : ℕ) : ℝ) + 1) * t) / 6 - Real.sin ((2 * (i : ℝ) + 1) * t) / 6) ≤ ∑ i ∈ Finset.range h, f (i + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi : ((i : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Finset.mem_range.1 hi
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have b1 : 2 * ((i : ℝ) + 1) * t ≤ n * t := mul_le_mul_of_nonneg_right (by rw [hhr]; linarith) t0.le
      have b2 : 0 ≤ Real.sin (2 * ((i : ℝ) + 1) * t) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      show _ ≤ (Real.sin (2 * ((i + 1 : ℕ) : ℝ) * t) - Real.sin (2 * ((i + 1 : ℕ) : ℝ) * t - t)) / 3
      push_cast
      rw [show (2 * ((i : ℝ) + 1) + 1) * t = 2 * ((i : ℝ) + 1) * t + t by ring, show (2 * (i : ℝ) + 1) * t = 2 * ((i : ℝ) + 1) * t - t by ring, Real.sin_add, Real.sin_sub]
      nlinarith [mul_nonneg b2 (sub_nonneg.2 (Real.cos_le_one t))]
    rw [h1] at h2
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at h2
    rw [← hhr, hpi, Real.sin_pi_div_two] at h2
    linarith
  have pos : ∀ j, j ≠ l → 0 ≤ wt n (palette col).card e j := fun j hj => (wt_pos C hj).le
  have hQ : ∀ j ∈ ({i, q, g} : Finset (Fin n)).erase l, j ≠ l := fun j hj => Finset.ne_of_mem_erase hj
  have hP : ∀ j ∈ P, j ≠ l := fun j hj h => hl (h ▸ hj)
  have a1 : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ ∑ j ∈ P ∪ ({i, q, g} : Finset (Fin n)).erase l, wt n (palette col).card e j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => pos j ((Finset.mem_union.1 hj).elim (hP j) (hQ j))
    have hj := Finset.ne_of_mem_erase hj
    by_cases h1 : j = i
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hj, by simp [h1]⟩)
    by_cases h2 : j = q
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hj, by simp [h2]⟩)
    by_cases h3 : j = g
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hj, by simp [h3]⟩)
    exact Finset.mem_union_left _ (hc j hj h1 h2 h3)
  have a2 := Finset.sum_union_inter (s₁ := P) (s₂ := ({i, q, g} : Finset (Fin n)).erase l) (f := fun j => wt n (palette col).card e j)
  have a3 : 0 ≤ ∑ j ∈ P ∩ ({i, q, g} : Finset (Fin n)).erase l, wt n (palette col).card e j := Finset.sum_nonneg fun j hj => pos j (hP j (Finset.mem_inter.1 hj).1)
  have a4 := Finset.sum_le_card_nsmul (({i, q, g} : Finset (Fin n)).erase l) (fun j => wt n (palette col).card e j) (t / 3) fun j hj => sup j (hQ j hj)
  have a5 : (((({i, q, g} : Finset (Fin n)).erase l).card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_le_three
  rw [nsmul_eq_mul] at a4
  have b3 : (((({i, q, g} : Finset (Fin n)).erase l).card : ℕ) : ℝ) * (t / 3) ≤ 3 * (t / 3) := mul_le_mul_of_nonneg_right a5 (by linarith)
  linarith [Real.sin_le t0.le]

/-- **A signal point is too low for a homecoming**, two colours, at most nine robots. -/
theorem stopped_too_low (c2 : (palette col).card = 2) (C : Fix col x y e l) (h9 : n ≤ 9) (hq : q ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hp : p = sig n (palette col).card 0 V (x q).1 k) :
    p.2 < V - 1 / 10 + |p.1| / 4 ∧ |p.1| < 1 / 3 := by
  refine ⟨?_, (C.facts hq k1 k2 hp).2.2.2.2⟩
  obtain ⟨N, s, N1, hs, -, hlt, hsig⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 k2
  rw [hp, hsig, c2]
  rw [c2] at hlt
  obtain ⟨t1, t2⟩ := stop_tau C.hn h9
  generalize Real.pi / ((n : ℝ) * (2 : ℕ)) = t at *
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have s1 := Real.sin_gt_sub_cube (x := t) (by linarith)
  have s2 : Real.sin t ≤ Real.sin (N * t) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hlt.le (le_mul_of_one_le_left (by linarith) N1')
  have s3 : 0.1 < Real.sin t := by nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2)]
  have cA : 0 < Real.cos (N * t) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hlt⟩
  have := SevenOddWrongCalls.one_le_add (by linarith) cA (Real.sin_sq_add_cos_sq (N * t))
  have e1 : |s * (Real.cos (N * t) / 3)| = Real.cos (N * t) / 3 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < Real.cos (N * t) / 3)]
    rcases hs with h | h <;> rw [h] <;> norm_num
  simp only
  rw [e1]
  linarith

end prices

/-- What makes a complete break settled for two colours: as `SevenOddWrongCalls.Bk`, but a break is only `6` deep. -/
def StopBk {n : ℕ} (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop := |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨
  ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 1 / 10) ∨ (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ ρ - 6)

/-- **The account for two colours**: `SevenOddWrongCalls.Acc` without the list of the wrong calls and without the field on the last rank.  `ρ` is the height of the row, `V` the level of the last call that was obeyed or of the last good view, `P` the
followers whose calls are paid, `q` the follower that is called now, for the rank `k`, or the leader if there is none.  Targets are at `V - 5/2` or higher, and a break is `6` deep. -/
structure StopAcc {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) (q : Fin n) (k : ℕ) : Prop where
  lv : ρ - 1 / 10 ≤ V
  pay : V + ∑ j ∈ P, wt n (palette col).card e j ≤ ρ
  nl : l ∉ P
  no : n ≤ 9 → ∀ j ∈ P, StopNear e j
  nr : n ≤ 9 → P.card ≤ 1
  fo : ∀ j, j ≠ l → V - 5 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ V
  gd : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y V j
  xl : (x l).2 ≤ ρ ∧ (y l).2 ≤ ρ
  hh : |(x l).1| < 2 / 5 → (V - 1 / 3 ≤ (x l).2 ∧ V - 1 / 3 ≤ (y l).2) ∨ ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2
  bk : StopBk x y l ρ
  ld : (q = l ∧ Free col x y l ρ V P) ∨ (q ≠ l ∧ Pend col x y l V P q k)

/-! ## The account for two colours -/

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {p z : ℝ × ℝ} {ρ V Ξ t δ : ℝ} {k : ℕ} {P : Finset (Fin n)}

namespace StopAcc

variable (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2)
include I C

theorem pos (hj : j ∈ P) : 0 < wt n (palette col).card e j := wt_pos C fun h => I.nl (h ▸ hj)

theorem top : V ≤ ρ := by
  have := Finset.sum_nonneg fun j (hj : j ∈ P) => (I.pos C hj).le
  linarith [I.pay]

include c2

set_option linter.unusedSectionVars false in
/-- **At most one follower is paid, and it is next to the middle column.** -/
theorem one (h9 : n ≤ 9) : P = ∅ ∨ ∃ p, p ≠ l ∧ StopNear e p ∧ P = {p} := by
  rcases P.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · exact .inl h
  · exact .inr ⟨p, fun h => I.nl (h ▸ hp), I.no h9 p hp, Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun j hj => Finset.card_le_one.1 (I.nr h9) j hj p hp⟩⟩

/-- A follower that rests or has an old target. -/
theorem pin (i : Fin n) : ∃ j, j ≠ l ∧ j ≠ i ∧ j ≠ q ∧ j ∉ P := by
  by_cases h9 : n ≤ 9
  swap
  · obtain ⟨h, hh⟩ := id C.ho
    obtain ⟨j, j1, j2, j3, -, j4⟩ := stop_dear c2 C (by omega) I.nl (by linarith [I.pay, I.lv]) i q q
    exact ⟨j, j1, j2, j3, j4⟩
  have h1 := Finset.card_insert_le l (insert i (insert q P))
  have h2 := Finset.card_insert_le i (insert q P)
  have h3 := Finset.card_insert_le q P
  have h4 := I.nr h9
  have h5 := C.hn
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := insert l (insert i (insert q P))) (t := (Finset.univ : Finset (Fin n))) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_insert, not_or] at hp
  exact ⟨p, hp⟩

/-- **The level of a call or of a good view** is between `ρ - 1/10` and the present level, and it is the present one if some follower rests on its row for this. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (h3 : |(x l).1| < 2 / 5) :
    ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V ∧ ∀ j, j ≠ l → j ≠ i → Dn col x y V j → Ξ = V := by
  obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c2 i
  have hr := rr_one col j
  have hv := I.top C
  have hx := I.xl.1
  have hl := I.lv
  have key : ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V := by
    obtain ⟨-, f2, f3⟩ := I.fo j j1
    rcases I.gd j j1 j3 j4 with h | ⟨h, h'⟩
    · rcases hG j j1 j2 with g | g
      · exact ⟨by linarith, by linarith⟩
      · rw [row_eq] at g; linarith
    · have hh := (I.hh h3).resolve_right fun h5 => by have := h5 j j1 j3 j4; rw [h, h', row_eq] at this; linarith
      rcases hG j j1 j2 with g | g
      · rw [h', row_eq] at g; linarith [hh.1]
      · rw [h', row_eq, row_eq] at g; exact ⟨by linarith, by linarith⟩
  refine ⟨key.1, key.2, fun j j1 j2 ⟨_, h'⟩ => ?_⟩
  have hr := rr_one col j
  rcases hG j j1 j2 with g | g
  · rw [h', row_eq] at g; linarith [key.1]
  · rw [h', row_eq, row_eq] at g; linarith

/-- **A call is paid.**  `q` was called, and the next call (of `i`) or the next good view has a level lower by the price: `q` is paid now.  With at most nine robots it is the only paid follower: the calls of two followers cost more than rule W leaves. -/
theorem paid (hq : q ≠ l) (H : Pend col x y l V P q k) (hc : Ξ + cost n (palette col).card (x q).1 k ≤ V) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j)
    (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (h3 : |(x l).1| < 2 / 5) :
    Ξ < V ∧ Ξ + ∑ j ∈ insert q P, wt n (palette col).card e j ≤ ρ ∧ (n ≤ 9 → ∀ j ∈ insert q P, StopNear e j) ∧ (n ≤ 9 → (insert q P).card ≤ 1) ∧ ∀ j, j ≠ l → j ≠ i → j ∉ insert q P → ρ - 1 / 10 ≤ (y j).2 := by
  obtain ⟨k1, k2, -, -, -, hn⟩ := H
  obtain ⟨hlow, -, hd⟩ := I.level C c2 hG h1 h2 h3
  have w1 := wt_le C hq k1 k2
  have w0 := wt_pos C hq
  have hlt : Ξ < V := by linarith
  have nd : ∀ j, j ≠ l → j ≠ i → ¬ Dn col x y V j := fun j j1 j2 h => hlt.ne (hd j j1 j2 h)
  have near : ∀ j, j ≠ l → j ≠ i → |(x j).1| < |(x q).1| → j ∈ P := fun j j1 j2 h => (hn j j1 h).resolve_right (nd j j1 j2)
  have core : n ≤ 9 → (∀ j ∈ P, j = q) ∧ |(x q).1| = 1 := fun h9 => by
    obtain ⟨a, b, a1, b1, ab, a2, b2⟩ := SevenOddLarge.beside C
    obtain ⟨d, d1, d2, -, d4⟩ := SevenOddFinal.dist C hq
    have hd3 : d ≤ 2 := by
      by_contra hc
      have hd3 : 3 ≤ d := by omega
      have big : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      obtain ⟨a', b', a1', b1', ab', a2', b2'⟩ := SevenOddFinal.at_col C (d := 2) (by norm_num) (by omega)
      have two : ∀ u v, u ∈ P → v ∈ P → u = v := fun u v hu hv => Finset.card_le_one.1 (I.nr h9) u hu v hv
      push_cast at a2' b2'
      by_cases h : a = i ∨ b = i
      · have hne : ∀ c, |(x c).1| = 2 → c ≠ i := fun c hc h' => by
          rcases h with h | h
          · rw [h', ← h, a2] at hc; norm_num at hc
          · rw [h', ← h, b2] at hc; norm_num at hc
        exact ab' (two a' b' (near a' a1' (hne a' a2') (by rw [a2', d4]; linarith)) (near b' b1' (hne b' b2') (by rw [b2', d4]; linarith)))
      · push Not at h
        exact ab (two a b (near a a1 h.1 (by rw [a2, d4]; linarith)) (near b b1 h.2 (by rw [b2, d4]; linarith)))
    have only : ∀ j ∈ P, j = q := fun j hj => by
      by_contra hne
      have jl : j ≠ l := fun h => I.nl (h ▸ hj)
      have h5 := stopped_near c2 C h9 jl hq ((stop_near_iff C jl).1 (I.no h9 j hj)) hd3 d4
      have h6 : wt n (palette col).card e j ≤ ∑ j ∈ P, wt n (palette col).card e j := Finset.single_le_sum (f := fun j => wt n (palette col).card e j) (fun a ha => (I.pos C ha).le) hj
      linarith [I.pay]
    have hN : |(x q).1| = 1 := by
      by_contra hne
      have h5 : 1 < |(x q).1| := lt_of_le_of_ne (SevenOddLarge.one_of C hq) (Ne.symm hne)
      by_cases h : a = i
      · exact hne (by rw [← only b (near b b1 (fun h' => ab (h.trans h'.symm)) (by rw [b2]; exact h5))]; exact b2)
      · exact hne (by rw [← only a (near a a1 h (by rw [a2]; exact h5))]; exact a2)
    exact ⟨only, hN⟩
  refine ⟨hlt, ?_, fun h9 j hj => ?_, fun h9 => Finset.card_le_one.2 fun u hu v hv => ?_, fun j j1 j2 j3 => ?_⟩
  · have hp := I.pay
    by_cases hP : q ∈ P
    · rw [Finset.insert_eq_of_mem hP]; linarith
    · rw [Finset.sum_insert hP]; linarith
  · have : j = q := (Finset.mem_insert.1 hj).elim id ((core h9).1 j)
    rw [this]; exact (stop_near_iff C hq).2 (core h9).2
  · exact ((Finset.mem_insert.1 hu).elim id ((core h9).1 u)).trans ((Finset.mem_insert.1 hv).elim id ((core h9).1 v)).symm
  · have hj := fun h => j3 (Finset.mem_insert.2 h)
    exact (I.gd j j1 (fun h => hj (.inl h)) fun h => hj (.inr h)).resolve_right (nd j j1 j2)

omit c2

/-- The sides of the leader, and that it does not come back over `2/5`. -/
theorem sides : 0 ≤ (x l).1 * (y l).1 ∧ (2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|) := by
  rcases I.ld with ⟨-, ⟨-, h⟩ | ⟨g, hg, t, t', t0, t1, t0', -, h1, h2, -⟩ | ⟨h, -⟩ | ⟨h1, h2, -⟩⟩ | ⟨-, -, -, -, h, -⟩
  · exact ⟨h.side.le, h.far⟩
  · refine ⟨?_, fun h => by linarith [(C.ray hg t0 t1 h1).2.2.2]⟩
    have e1 : (x l).1 = t * (signalFor col x 0 V g).1 := by rw [h1]; unfold onWay; simp only; ring
    have e2 : (y l).1 = t' * (signalFor col x 0 V g).1 := by rw [h2]; unfold onWay; simp only; ring
    rw [e1, e2]; have := mul_nonneg (mul_nonneg t0 t0') (sq_nonneg (signalFor col x 0 V g).1); nlinarith
  · exact ⟨by rw [h, zero_mul], fun h' => by rw [h, abs_zero] at h'; norm_num at h'⟩
  · exact ⟨h2, fun h => absurd h (not_le.2 h1)⟩
  · exact ⟨h.side.le, h.far⟩

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have hy := (I.sides C).2 h1.ge
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ ρ - 6 := by
    rcases I.bk (.inl h1.le) with h' | ⟨-, j, hj, h'⟩ | ⟨h', -, h''⟩
    · exact absurd hy (not_le.2 h')
    · have := h3 j (C.inn hj); linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have := (I.fo f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1
  linarith [key.2, I.lv]

/-- **A move keeps the account.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : StopAcc col x' y e l ρ V P q k := by
  have dn : ∀ {j}, Dn col x y V j → Dn col x' y V j := fun {j} ⟨h1, h3⟩ => by
    have hx := h.fix h1
    exact ⟨by rw [hx]; exact h1, by rw [hx]; exact h3⟩
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  obtain ⟨sd, fa⟩ := I.sides C
  have lt : |(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 := fun hx => by
    by_contra hc
    have hc := not_lt.1 hc
    have hy := fa hc
    have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hc; norm_num at hc
    have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hy; norm_num at hy
    rw [e1, (mix_abs (lt_of_le_of_ne sd (mul_ne_zero p1 p2).symm) b0 b1).1] at hx
    nlinarith [mul_nonneg b0 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hc)]
  refine ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => ?_, fun j j1 j2 j3 => (I.gd j j1 j2 j3).imp_right dn, ⟨h.le I.xl.1 I.xl.2, I.xl.2⟩,
    fun hx => (I.hh (lt hx)).imp_left fun h' => ⟨h.ge h'.1 h'.2, h'.2⟩, fun hx => ?_, ?_⟩
  · obtain ⟨f1, f2, f3⟩ := I.fo j hj
    exact ⟨f1, h.ge f2 le_rfl, h.le f3 (f2.trans f3)⟩
  · have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n1; linarith
      have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n2; linarith
      rw [e1, (mix_abs (lt_of_le_of_ne sd (mul_ne_zero p1 p2).symm) b0 b1).1] at hx
      rcases b0.eq_or_lt with h' | h'
      · rw [← h'] at hx; linarith
      · nlinarith
    have heq : (y l).2 = (x l).2 → (y l).2 = (x' l).2 := fun h' => by rw [e2, h']; ring
    rcases I.bk hx' with h1 | ⟨h1, j, hj, h3⟩ | ⟨h1, h3, h4⟩
    · exact .inl h1
    · refine .inr (.inl ⟨heq h1, j, hj, ?_⟩)
      rw [← heq h1, h1]
      exact lt_of_le_of_lt (h.le le_rfl (I.fo j hj).2.1) h3
    · exact .inr (.inr ⟨h1, heq h3, by rw [← heq h3, h3]; exact h4⟩)
  have out : (x l).1 ≠ 0 → Out (x l) (y l) (fun _ : Fin n => False) x → (x' l).1 ≠ 0 ∧ Out (x' l) (y l) (fun _ : Fin n => False) x' := fun h0 h1 => by
    have hm := h1.move b0 b1
    rw [← hβ] at hm
    exact ⟨fun h' => by have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim⟩
  have hs : ∀ {g}, g ≠ l → signalFor col x' 0 V g = signalFor col x 0 V g := fun {g} hg => by unfold signalFor; rw [C.same C' hg]
  rcases I.ld with ⟨hq, h1⟩ | ⟨hq, k1, k2, ⟨p, hp, hF⟩, ho, hy, hn⟩
  · refine .inl ⟨hq, ?_⟩
    rcases h1 with ⟨h0, h1⟩ | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h0, h1, h3⟩ | ⟨h1, h3, h4, h5, h6⟩
    · exact .inl (out h0 h1)
    · refine .inr (.inl ⟨g, hg, t + β * (t' - t), t', ?_, ?_, t0', t1', ?_, ?_, fun ht => ?_⟩)
      · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
      · rw [hs hg, hβ, ← way_ray, ← h1, ← h3]
      · rw [hs hg]; exact h3
      · rcases t1.lt_or_eq with ht1 | ht1
        · left
          rcases b1.lt_or_eq with hb | hb
          · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
          · rw [hb] at ht; linarith
        · exact (h4 ht1).imp_right fun h5 => h.le h5 ((I.fo g hg).2.1.trans h5)
    · by_cases h0' : (x' l).1 = 0
      · refine .inr (.inr (.inl ⟨h0', by rw [e2]; nlinarith, h3.imp_right fun h3 => ?_⟩))
        rw [e2, h3]; ring
      · have h3 : (y l).2 = (x l).2 := h3.resolve_left fun h3 => h0' (by rw [e1, h0, h3]; ring)
        exact .inl ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 h3 (by rw [← hβ]; exact h0')⟩
    · have a1 : (x' l).1 * (y l).1 = (1 - β) * ((x l).1 * (y l).1) + β * (y l).1 ^ 2 := by rw [e1]; ring
      have a2 : |(y l).1| ≤ |(x' l).1| ∧ |(x' l).1| ≤ |(x l).1| := by
        by_cases hy0 : (y l).1 = 0
        · refine ⟨by rw [hy0, abs_zero]; exact abs_nonneg _, ?_⟩
          rw [e1, hy0, show (x l).1 + β * (0 - (x l).1) = (1 - β) * (x l).1 from by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
          nlinarith [abs_nonneg (x l).1]
        · have hx0 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at h4; exact hy0 (abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _)))
          rw [e1, (mix_abs (lt_of_le_of_ne sd (mul_ne_zero hx0 hy0).symm) b0 b1).1]
          constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h4)]
      refine .inr (.inr (.inr ⟨a2.2.trans_lt h1, by rw [a1]; exact add_nonneg (mul_nonneg (sub_nonneg.2 b1) h3) (mul_nonneg b0 (sq_nonneg _)), a2.1, fun j hj => ?_, h6⟩))
      obtain ⟨g1, g2⟩ := h5 j hj
      have := h.le le_rfl (I.fo j hj).2.1
      exact ⟨this.trans (h.ge g1 g2), this.trans g2⟩
  · refine .inr ⟨hq, k1, k2, ⟨p, by rw [C.same C' hq]; exact hp, ?_⟩, ?_, hy, fun j j1 j2 => (hn j j1 (by rwa [C.same C' j1, C.same C' hq] at j2)).imp_right dn⟩
    · have hw := SevenOddHeld.out_step (x := x) ho b0 b1
      rw [← hβ] at hw
      refine ⟨?_, fun hx => ?_⟩
      · have a1 := hF.1
        have a2 := hw.side
        exact same_side a1 a2
      · obtain ⟨w1, w2, -⟩ := hw.near (lt hx)
        obtain ⟨f1, f2⟩ := hF.2 (lt hx)
        exact ⟨f1.trans w1, w2.trans f2⟩
    · exact (out (fun h' => by have := ho.side; rw [h', zero_mul] at this; exact lt_irrefl _ this) ho).2



include c2

/-- **The account with a new call.** -/
theorem of_call {P' : Finset (Fin n)} {k' : ℕ} (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k')
    (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hN : ∀ j, j ≠ l → |(x j).1| < |(x i).1| → (x j).2 = rowOf col Ξ j) (r1 : (x i).2 ≤ Ξ) (r2 : row Ξ k' ≤ (y' i).2) (r3 : (y' i).2 ≤ (x i).2)
    (hv : ρ - 1 / 10 ≤ Ξ) (hV : Ξ ≤ V) (hp : Ξ + ∑ j ∈ P', wt n (palette col).card e j ≤ ρ) (hl : l ∉ P') (hn : n ≤ 9 → ∀ j ∈ P', StopNear e j) (hx : n ≤ 9 → P'.card ≤ 1)
    (ho : ∀ j, j ≠ l → j ≠ i → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) (hh : Ξ - 1 / 3 ≤ (y l).2 ∨ ∀ j, j ≠ l → j ≠ i → j ∉ P' → ρ - 1 / 10 ≤ (y j).2)
    (hO : Out (x l) (y l) (fun _ : Fin n => False) x) : StopAcc col x y' e l ρ Ξ P' i k' := by
  have hyl : y' l = y l := hy l hi.symm
  have hr := rr_one col
  have hk : (k' : ℝ) ≤ 2 := by exact_mod_cast k2.trans c2.le
  have hG' : ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ Ξ := fun j j1 j2 => by
    rcases hG j j1 j2 with h | h
    · exact h.le
    · rw [h, row_eq]; linarith [hr j]
  have dn : ∀ {j}, j ≠ i → Dn col x y Ξ j → Dn col x y' Ξ j := fun {j} j1 h => by unfold Dn at h ⊢; rw [hy j j1]; exact h
  have hρ : Ξ ≤ ρ := by linarith [I.top C]
  obtain ⟨-, -, h3, h4, -⟩ := C.facts hi k1 k2 hs
  unfold row at r2
  refine ⟨hv, hp, hl, hn, hx, fun j hj => ?_, fun j j1 j2 j3 => ?_, by rw [hyl]; exact I.xl, fun _ => ?_, by unfold StopBk; rw [hyl]; exact I.bk,
    .inr ⟨hi, k1, k2, ⟨_, hs, Fl.self h4⟩, by rw [hyl]; exact hO, by linarith, fun j j1 j2 => ?_⟩⟩
  · by_cases hj' : j = i
    · rw [hj']; exact ⟨by linarith, r3, r1⟩
    · rw [hy j hj']
      exact ⟨by linarith [(I.fo j hj).1], (I.fo j hj).2.1, hG' j hj hj'⟩
  · rw [hy j j2]; exact (ho j j1 j2 j3).imp_right fun h => by have := dn j2 h; exact this
  · rcases hh with h | h
    · exact .inl ⟨h3.le, by rw [hyl]; exact h⟩
    · exact .inr fun j j1 j2 j3 => by rw [hy j j2]; exact h j j1 j2 j3
  · have hj : j ≠ i := fun h => by rw [h] at j2; exact lt_irrefl _ j2
    by_contra hc
    push Not at hc
    rcases ho j j1 hj hc.1 with h | h
    · have a1 := hN j j1 j2
      rw [row_eq] at a1
      linarith [hr j, (I.fo j j1).2.1]
    · exact hc.2 (dn hj h)


/-- **A follower looks**: the final phase, or the account goes on, and a wrong call of this follower is in it. -/
theorem foll_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) :
    LastPhase col x l ∨ ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' := by
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]
    exact .inr ⟨V, P, q, k, I⟩
  by_cases h0 : (x l).1 = 0
  · rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h0, i, M, h⟩
    · exact absurd h0 h
  right
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨Ξ, k', k1, k2, hs, hG, hN, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hi hL hz
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, v3⟩ := I.level C c2 hG f3.le f2.le hlt
  have hdn : ∀ {j}, Ξ = V → Dn col x y V j → Dn col x y Ξ j := fun {j} h h' => by rw [h]; exact h'
  -- the call at the present level, or with a new level, without a payment
  have same : (∀ j, j ≠ l → j ≠ i → j ≠ q) → Out (x l) (y l) (fun _ : Fin n => False) x →
      ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' := fun hq hO => by
    refine ⟨Ξ, P, i, k', I.of_call C c2 hi hy k1 k2 hs hG hN r2 z2 z3 v1 v2 (by linarith [I.pay]) I.nl I.no I.nr (fun j j1 j2 j3 => ?_) ?_ hO⟩
    · exact (I.gd j j1 (hq j j1 j2) j3).imp_right fun h => hdn (v3 j j1 j2 h) h
    · rcases I.hh hlt with h | h
      · exact .inl (by linarith [h.2])
      · exact .inr fun j j1 j2 j3 => h j j1 (hq j j1 j2) j3
  rcases I.ld with ⟨rfl, H⟩ | ⟨hq, H⟩
  · refine same (fun j j1 _ => j1) ?_
    rcases H with ⟨-, h⟩ | ⟨g, hg, t, t', t0, t1, -, -, h1, h3, h4⟩ | ⟨h, -⟩ | ⟨-, -, -, h5, h6⟩
    · exact h
    · obtain ⟨g1, -, g3, -⟩ := C.ray hg t0 t1 h1
      obtain ⟨ht, hV⟩ := on_ring t0 t1 g1 f1 f2 v2
      rw [ht, onWay_one] at h1
      obtain ⟨rfl, hk⟩ := C.dec hi hg k1 k2 (rk_pos (mem_palette col g)) (rk_le _ _) hs h1
      rcases h4 ht with h4 | h4
      · rw [h4, onWay_one, ← h1] at h3
        rw [h3]; exact Out.self h0
      · exfalso
        have hr : (x i).2 ≤ row Ξ k' := by rw [hk, hV]; exact h4
        have : (y' i).2 = (x i).2 := le_antisymm z3 (hr.trans z2)
        exact hz (Prod.ext z1 this)
    · exact absurd h h0
    · exfalso
      obtain ⟨j, j1, j2, -, j4⟩ := I.pin C c2 i
      have hr := rr_one col j
      rcases hG j j1 j2 with g | g
      · linarith [(h5 j j1).1]
      · rw [row_eq] at g
        linarith [h6 j j1 j4, (I.fo j j1).2.1, I.top C]
  · obtain ⟨m1, m2, ⟨p, hp, hF⟩, hO, hyq, hn⟩ := id H
    rcases pays C hq hi m1 m2 k1 k2 hp hF zero_le_one le_rfl (by rw [onWay_one]; exact hs) with hc | ⟨-, -, rfl, rfl⟩
    · obtain ⟨w1, w2, w3, w4, w5⟩ := I.paid C c2 hq H hc hG f3.le f2.le hlt
      refine ⟨Ξ, insert q P, i, k', I.of_call C c2 hi hy k1 k2 hs hG hN r2 z2 z3 v1 v2 w2 (fun h => ?_) w3 w4
        (fun j j1 j2 j3 => .inl (w5 j j1 j2 j3)) (.inr w5) hO⟩
      · rcases Finset.mem_insert.1 h with h | h
        · exact hq h.symm
        · exact I.nl h
    · exact same (fun j _ j2 => j2) hO

omit c2 in
/-- **The account with a good view.** -/
theorem of_view {P' : Finset (Fin n)} {g : Fin n} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t') (h3 : t = 1 → (x g).2 = rowOf col Ξ g)
    (hv : ρ - 1 / 10 ≤ Ξ) (hV : Ξ ≤ V) (hp : Ξ + ∑ j ∈ P', wt n (palette col).card e j ≤ ρ) (hl : l ∉ P') (hn : n ≤ 9 → ∀ j ∈ P', StopNear e j) (hx : n ≤ 9 → P'.card ≤ 1)
    (ho : ∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) : StopAcc col x y' e l ρ Ξ P' l 0 := by
  have hr := rr_one col
  have hρ := I.top C
  obtain ⟨-, a1, a2, -⟩ := C.ray hg t0 t1 h1
  obtain ⟨-, b1, b2, b3⟩ := C.ray hg t0' t1' h2
  refine ⟨hv, hp, hl, hn, hx, fun j hj => ?_, fun j j1 _ j3 => ?_, ⟨by linarith, by linarith⟩, fun _ => .inl ⟨a1, b1⟩, fun _ => .inl (by linarith),
    .inl ⟨rfl, .inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, fun h => .inr (h3 h).le⟩)⟩⟩
  · rw [hy j hj]
    refine ⟨by linarith [(I.fo j hj).1], (I.fo j hj).2.1, ?_⟩
    rcases hG j hj with h | h
    · exact h.le
    · rw [h, row_eq]; linarith [hr j]
  · have := ho j j1 j3
    unfold Dn at this ⊢; rw [hy j j1]; exact this

/-- **A good view under `Ξ`**: no call is pending under the new level, and the call before is paid if it was not the right one. -/
theorem good_view {g : Fin n} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t') (h3 : t = 1 → (x g).2 = rowOf col Ξ g) : ∃ P', StopAcc col x y' e l ρ Ξ P' l 0 := by
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg t0 t1 h1
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hG j h
  obtain ⟨v1, v2, v3⟩ := I.level C c2 hG' a1 a2 hlt
  have hdn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y Ξ j := fun {j} j1 h' => by rw [v3 j j1 j1 h']; exact h'
  have same : (∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) →
      ∃ P', StopAcc col x y' e l ρ Ξ P' l 0 := fun h =>
    ⟨P, I.of_view C hy hg hG t0 t1 t0' t1' h1 h2 h3 v1 v2 (by linarith [I.pay]) I.nl I.no I.nr h⟩
  rcases I.ld with ⟨rfl, -⟩ | ⟨hq, H⟩
  · exact same fun j j1 j3 => (I.gd j j1 j1 j3).imp_right (hdn j1)
  obtain ⟨m1, m2, ⟨p, hp, hF⟩, -, hyq, -⟩ := id H
  rcases pays C hq hg m1 m2 (rk_pos (mem_palette col g)) (rk_le _ _) hp hF t0 t1 h1 with hc | ⟨-, ht, rfl, hk⟩
  · obtain ⟨w1, w2, w3, w4, w5⟩ := I.paid C c2 hq H hc hG' a1 a2 hlt
    refine ⟨insert q P, I.of_view C hy hg hG t0 t1 t0' t1' h1 h2 h3 v1 v2 w2 (fun h => ?_) w3 w4 (fun j j1 j3 => .inl (w5 j j1 j1 j3))⟩
    · rcases Finset.mem_insert.1 h with h | h
      · exact hq h.symm
      · exact I.nl h
  · have hk : k = rr col g := hk.symm
    have xg := h3 ht
    refine same fun j j1 j3 => ?_
    by_cases hj : j = g
    · right
      subst hj
      refine ⟨Prod.ext (C.yx j1) (le_antisymm (I.fo j j1).2.1 ?_), xg⟩
      rw [xg, row_eq, ← hk]; linarith
    · exact (I.gd j j1 hj j3).imp_right (hdn j1)

/-- **The leader looks**: the final phase, or the account goes on. -/
theorem lead_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) :
    LastPhase col x l ∨ ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, k, I⟩
  have hr := rr_one col
  have hρ := I.top C
  have hlv := I.lv
  have dn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y' V j := fun {j} j1 h => by unfold Dn at h ⊢; rw [hy j j1]; exact h
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · -- a homecoming
    have hlt : |(x l).1| < 2 / 5 := by
      refine lt_of_le_of_ne h2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact h, rfl⟩
      · rw [h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), h3, h]; linarith
    have old : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2 := fun j j1 j2 j3 => (I.gd j j1 j2 j3).resolve_right fun ⟨g1, g2⟩ => by
      have a1 := h1 j j1
      rw [g2, row_eq] at a1
      rcases I.hh hlt with h | h
      · linarith [h.1, hr j]
      · have := h j j1 j2 j3
        rw [g1, g2, row_eq] at this; linarith [hr j]
    obtain ⟨j, j1, -, j3, j4⟩ := I.pin C c2 l
    have hH : ρ - 1 / 10 ≤ H := by rw [← h1 j j1]; exact (old j j1 j3 j4).trans (I.fo j j1).2.1
    rcases I.ld with ⟨rfl, -⟩ | ⟨hq, m1, m2, ⟨p, hp, hF⟩, -⟩
    · obtain ⟨β, b0, b1, hβ⟩ := home_turn C hT h0 h1 h2 h3
      have e1 : (y' q).1 = (1 - β) * (x q).1 := by rw [hβ]; unfold partWay; simp only; ring
      have e2 : (y' q).2 = H + (1 - β) * (|(x q).1| / 4) := by rw [hβ]; unfold partWay; simp only; rw [h3]; ring
      have a0 := abs_nonneg (x q).1
      have e3 : |(y' q).1| ≤ |(x q).1| := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]; exact mul_le_of_le_one_left a0 (by linarith)
      have e4 : 0 ≤ (1 - β) * (|(x q).1| / 4) := mul_nonneg (sub_nonneg.2 b1) (by linarith)
      have e6 : (1 - β) * (|(x q).1| / 4) ≤ |(x q).1| / 4 := mul_le_of_le_one_left (by linarith) (by linarith)
      have e5 : (y' q).2 ≤ (x q).2 := by rw [e2, h3]; linarith
      have old' : ∀ j, j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y' j).2 := fun j j1 j3 => by rw [hy j j1]; exact old j j1 j1 j3
      refine .inr ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 _ j3 => .inl (old' j j1 j3), 
        ⟨I.xl.1, e5.trans I.xl.1⟩, fun _ => .inr fun j j1 _ j3 => old' j j1 j3, fun _ => .inl (e3.trans_lt hlt),
        .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩⟩⟩
      · rw [e1, show (x q).1 * ((1 - β) * (x q).1) = (1 - β) * (x q).1 ^ 2 from by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
      · rw [h1 j hj, e2, h3]; constructor <;> linarith
    · -- the homecoming pays for the pending call; with at most nine robots it is not possible
      obtain ⟨f1, f2⟩ := hF.2 hlt
      have no9 : ¬ n ≤ 9 := fun h9 => by linarith [(stopped_too_low c2 C h9 hq m1 m2 hp).1]
      have hpay := SevenOddCount.homecoming_pays C hq m1 m2 hp
      have hc : H + cost n (palette col).card (x q).1 k ≤ V := by linarith
      have w0 := wt_pos C hq
      have w1 := wt_le C hq m1 m2
      obtain ⟨β, b0, b1, hβ⟩ := home_turn C hT h0 h1 h2 h3
      have e1 : (y' l).1 = (1 - β) * (x l).1 := by rw [hβ]; unfold partWay; simp only; ring
      have e2 : (y' l).2 = H + (1 - β) * (|(x l).1| / 4) := by rw [hβ]; unfold partWay; simp only; rw [h3]; ring
      have a0 := abs_nonneg (x l).1
      have e3 : |(y' l).1| ≤ |(x l).1| := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]; exact mul_le_of_le_one_left a0 (by linarith)
      have e4 : 0 ≤ (1 - β) * (|(x l).1| / 4) := mul_nonneg (sub_nonneg.2 b1) (by linarith)
      have e6 : (1 - β) * (|(x l).1| / 4) ≤ |(x l).1| / 4 := mul_le_of_le_one_left (by linarith) (by linarith)
      have e5 : (y' l).2 ≤ (x l).2 := by rw [e2, h3]; linarith
      have old' : ∀ j, j ≠ l → j ∉ insert q P → ρ - 1 / 10 ≤ (y' j).2 := fun j j1 j3 => by
        rw [hy j j1]; exact old j j1 (fun h => j3 (Finset.mem_insert.2 (.inl h))) fun h => j3 (Finset.mem_insert_of_mem h)
      refine .inr ⟨H, insert q P, l, 0, ⟨hH, ?_, fun h => ?_, fun h => absurd h no9, fun h => absurd h no9, fun j hj => ?_, fun j j1 _ j3 => .inl (old' j j1 j3),
        ⟨I.xl.1, e5.trans I.xl.1⟩, fun _ => .inr fun j j1 _ j3 => old' j j1 j3, fun _ => .inl (e3.trans_lt hlt),
        .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩⟩⟩
      · have hp := I.pay
        by_cases hP : q ∈ P
        · rw [Finset.insert_eq_of_mem hP]; linarith
        · rw [Finset.sum_insert hP]; linarith
      · rcases Finset.mem_insert.1 h with h | h
        · exact hq h.symm
        · exact I.nl h
      · obtain ⟨g1, g2, -⟩ := I.fo j hj
        rw [hy j hj]
        exact ⟨by linarith, g2, (h1 j hj).le⟩
      · rw [e1, show (x l).1 * ((1 - β) * (x l).1) = (1 - β) * (x l).1 ^ 2 from by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
      · rw [h1 j hj, e2, h3]; constructor <;> linarith
  · -- a break
    refine .inr ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 j2 j3 => ?_,  ⟨I.xl.1, K.le.trans I.xl.1⟩, fun hx => ?_,
      fun hx => ?_, ?_⟩⟩
    · have := I.gd j j1 j2 j3
      unfold Dn at this ⊢; rw [hy j j1]; exact this
    · by_cases hc : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2
      · exact .inr fun j j1 j2 j3 => by rw [hy j j1]; exact hc j j1 j2 j3
      · left
        obtain ⟨h, -⟩ := (I.hh hx).resolve_right hc
        push Not at hc
        obtain ⟨j, j1, j2, j3, j4⟩ := hc
        have hd := ((I.gd j j1 j2 j3).resolve_left (not_le.2 j4)).2
        rw [row_eq] at hd
        have : (y' l).2 = (x l).2 := le_antisymm K.le (not_lt.1 fun h' => by linarith [K.dn hx h' j j1, hr j])
        exact ⟨h, by rw [this]; exact h⟩
    · rcases K.bk hx with h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨j, j1, -⟩ := I.pin C c2 l
        have h3 := h3 j j1
        rw [c2] at h3
        push_cast at h3
        exact .inr (.inr ⟨h1, h2, by linarith [(I.fo j j1).2.2]⟩)
    · have out : (x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x := fun h0 => (K.out h0).mono fun j hj => hj.elim
      rcases I.ld with ⟨hq, -⟩ | ⟨hq, m1, m2, ⟨p, hp, hF⟩, -, hyq, hn⟩
      · refine .inl ⟨hq, ?_⟩
        by_cases h0 : (x l).1 = 0
        · exact .inr (.inr (.inl ⟨h0, K.le, K.mid h0⟩))
        · exact .inl ⟨h0, out h0⟩
      · exact .inr ⟨hq, m1, m2, ⟨p, hp, hF⟩, out fun h => (by have := hF.1; rw [h, mul_zero] at this; exact lt_irrefl _ this), by rw [hy q hq]; exact hyq,
          fun j j1 j2 => (hn j j1 j2).imp_right (dn j1)⟩
  -- a good view
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, g, hg, hG, t, t', t0, t1, t0', t1', b1, b2, b3⟩ := serve C h0 hS hSd hz
    obtain ⟨P', h⟩ := I.good_view C c2 hy hg hG t0 t1 t0' t1' b1 b2 b3
    exact .inr ⟨Ξ, P', l, 0, h⟩
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hx : x l = onWay 0 (x l).2 (signalFor col x 0 (x l).2 f) 0 := by rw [onWay_zero]; exact Prod.ext h0 rfl
    obtain ⟨P', h⟩ := I.good_view C c2 hy hf hG le_rfl zero_le_one b0 b1 hx h3 fun h => absurd h zero_ne_one
    exact .inr ⟨_, P', l, 0, h⟩
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

end StopAcc

end state

section seven

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a : Fin n} {ρ V δ M : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **A move keeps it.** -/
theorem stop_sid_move (S : Sid col x y l ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : Sid col x' y l ρ := by
  intro a ha h1 h2
  have le : ∀ j, j ≠ l → (x' j).2 ≤ (x j).2 := fun j hj => h.le le_rfl (I.fo j hj).2.1
  obtain ⟨s1, s2⟩ := S a ha h1 (h2.trans_le (le a ha))
  refine ⟨fun j hj hlt => (le j hj).trans (s1 j hj (by rwa [C.same C' hj, C.same C' ha] at hlt)), fun h3 => ?_⟩
  rw [C.same C' ha] at h3 ⊢
  obtain ⟨u1, u2, u3⟩ := s2 h3
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have hw := u2.way b0 b1
  have hm := u2.move b0 b1
  have hst := (SevenOddHeld.out_step (x := x) u2 b0 b1).side
  rw [← hβ] at hw hm hst
  refine ⟨?_, hm.mono fun j hj => hj.elim, fun hx => ?_⟩
  · have a1 : 0 < (x a).1 * (x l).1 := by linarith
    have := same_side a1 hst
    linarith
  · obtain ⟨w1, w2, w3⟩ := hw.1 hx
    linarith [u3 w1]

/-- **When a call is obeyed the leader is on its way outwards or down.** -/
theorem stop_call_out (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) {Ξ : ℝ} {k' : ℕ} {z : ℝ × ℝ} (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k') (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (z1 : z.1 = (x i).1) (z2 : row Ξ k' ≤ z.2) (z3 : z.2 ≤ (x i).2) (hz : z ≠ x i) :
    Out (x l) (y l) (fun _ : Fin n => False) x := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, v3⟩ := I.level C c2 hG f3.le f2.le hlt
  rcases I.ld with ⟨rfl, H⟩ | ⟨hq, H⟩
  swap
  · exact H.2.2.2.1
  rcases H with ⟨-, h⟩ | ⟨g, hg, t, t', t0, t1, -, -, h1, h3, h4⟩ | ⟨h, -⟩ | ⟨-, -, -, h5, h6⟩
  · exact h
  · obtain ⟨g1, -, g3, -⟩ := C.ray hg t0 t1 h1
    obtain ⟨ht, hV⟩ := SevenOddWrongCalls.on_ring t0 t1 g1 f1 f2 v2
    rw [ht, onWay_one] at h1
    obtain ⟨rfl, hk⟩ := C.dec hi hg k1 k2 (rk_pos (mem_palette col g)) (rk_le _ _) hs h1
    rcases h4 ht with h4 | h4
    · rw [h4, onWay_one, ← h1] at h3
      rw [h3]; exact Out.self h0
    · exfalso
      have hr : (x i).2 ≤ row Ξ k' := by rw [hk, hV]; exact h4
      exact hz (Prod.ext z1 (le_antisymm z3 (hr.trans z2)))
  · exact absurd h h0
  · exfalso
    obtain ⟨j, j1, j2, -, j4⟩ := I.pin C c2 i
    have hr := rr_one col j
    rcases hG j j1 j2 with g | g
    · linarith [(h5 j j1).1]
    · rw [row_eq] at g
      linarith [h6 j j1 j4, (I.fo j j1).2.1, I.top C]

/-- **A follower looks.** -/
theorem stop_sid_foll (S : Sid col x y l ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : n ≤ 9) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) : LastPhase col x l ∨ Sid col x y' l ρ := by
  have old : ∀ a, a ≠ l → a ≠ i → (y' a).2 < ρ - 1 / 10 → rowOf col ρ a < (x a).2 → (∀ j, j ≠ l → |(x j).1| < |(x a).1| → (x j).2 ≤ rowOf col ρ j) ∧
      (|(x a).1| = 1 → 0 < (x l).1 * (x a).1 ∧ Out (x l) (y' l) (fun _ : Fin n => False) x ∧ (|(x l).1| < 2 / 5 → (x l).2 < ρ - 1 / 10 + |(x l).1| / 4)) :=
    fun a ha hai h1 h2 => by rw [hy a hai] at h1; rw [hy l hi.symm]; exact S a ha h1 h2
  by_cases hz : y' i = x i
  · refine .inr fun a ha h1 h2 => ?_
    by_cases hai : a = i
    · subst hai
      rw [hz, ← hyi] at h1; rw [hy l hi.symm]; exact S a ha h1 h2
    · exact old a ha hai h1 h2
  by_cases h0 : (x l).1 = 0
  · rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h0, i, M, h⟩
    · exact absurd h0 h
  right
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨Ξ, k', k1, k2, hs, hG, hN, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hi hL hz
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  obtain ⟨v1, v2, v3⟩ := I.level C c2 hG f3.le f2.le (by linarith)
  have hρ : Ξ ≤ ρ := v2.trans (I.top C)
  intro a ha h1 h2
  by_cases hai : a = i
  · subst hai
    refine ⟨fun j hj hlt => (hN j hj hlt).le.trans (row_mono hρ j), fun _ => ⟨?_, ?_, fun _ => ?_⟩⟩
    · rw [hs]; exact SevenSpanMid.sig_side C.ho (C.onc ha) (C.fol ha) k1 k2 Ξ
    · rw [hy l hi.symm]; exact stop_call_out I C c2 h0 hi k1 k2 hs hG z1 z2 z3 hz
    · linarith [(stopped_too_low c2 C h9 hi k1 k2 hs).1]
  · exact old a ha hai h1 h2

/-- **The leader looks.** -/
theorem stop_sid_lead (S : Sid col x y l ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) : Sid col x y' l ρ := by
  intro a ha h1 h2
  rw [hy a ha] at h1
  obtain ⟨s1, s2⟩ := S a ha h1 h2
  refine ⟨s1, fun h3 => ?_⟩
  obtain ⟨u1, -, u3⟩ := s2 h3
  refine ⟨u1, ?_, u3⟩
  have h0 : (x l).1 ≠ 0 := fun h => by rw [h, zero_mul] at u1; exact lt_irrefl _ u1
  have hr := rr_one col
  have hlv := I.lv
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, b1, b2, b3⟩ | K | ⟨hS, hSd⟩
  · exfalso
    have hlt : |(x l).1| < 2 / 5 := by
      refine lt_of_le_of_ne b2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact h, rfl⟩
      · rw [b1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), b3, h]; linarith
    obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c2 l
    have hH : ρ - 1 / 10 ≤ H := by
      rw [← b1 j j1]
      rcases I.gd j j1 j3 j4 with g | ⟨g1, g2⟩
      · exact g.trans (I.fo j j1).2.1
      · exfalso
        rw [b1 j j1, row_eq] at g2
        rcases I.hh hlt with h | h
        · linarith [h.1, hr j]
        · have := h j j1 j3 j4
          rw [g1, b1 j j1] at this
          linarith [hr j, I.top C]
    linarith [u3 hlt]
  · exact (K.out h0).mono fun j hj => hj.elim
  by_cases hz : y' l = x l
  · rw [hz]; exact Out.self h0
  obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
  have hg := (hSd.resolve_left hz).1 Ξ h0 hSr
  obtain ⟨g, hg', ⟨t, t0, t1, ht⟩, hN, -⟩ := hSr
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg' t0 t1 ht
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hg j h
  obtain ⟨-, v2, -⟩ := I.level C c2 hG' a1 a2 hlt
  have hρ : Ξ ≤ ρ := v2.trans (I.top C)
  have hne : (x a).2 ≠ rowOf col Ξ a := fun h => by linarith [row_mono (col := col) hρ a]
  have hg1 : |(x g).1| = 1 := le_antisymm (not_lt.1 fun h => hne (hN a ha (by rw [h3]; exact h))) (SevenOddLarge.one_of C hg')
  have tp : 0 < t := t0.lt_of_ne fun h => h0 (by rw [ht, ← h, onWay_zero])
  have hs : 0 < (x l).1 * (x g).1 := by
    have h4 : 0 < (signalFor col x 0 Ξ g).1 * (x g).1 := SevenSpanMid.sig_side C.ho (C.onc hg') (C.fol hg') (rk_pos (mem_palette col g)) (rk_le _ _) Ξ
    have h5 : (x l).1 = t * (signalFor col x 0 Ξ g).1 := by rw [ht]; unfold onWay; simp only; ring
    rw [h5, mul_assoc]; exact mul_pos tp h4
  have hag : a = g := by
    refine same_col C.hc (C.inn ha) (C.inn hg') ?_
    have h6 : 0 < (x a).1 * (x g).1 := same_side (by linarith) hs
    rcases abs_eq_abs.1 (h3.trans hg1.symm) with h | h
    · exact h
    · rw [h, neg_mul] at h6; exact absurd h6 (not_lt.2 (neg_nonpos.2 (mul_self_nonneg _)))
  subst hag
  exact ray_keeps C h0 hW hS hT hg ha tp t1 ht hne

theorem stop_md_move (D : Md x y l ρ V P) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (h : Mv x y x') : Md x' y l ρ V P := by
  intro h0'
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  by_cases h0 : (x l).1 = 0
  · refine (D h0).imp_left fun ⟨d1, d2⟩ => ⟨?_, d2⟩
    by_cases hy : (y l).1 = 0
    · rw [e2, d2 hy, d1]; ring
    · rw [h0'] at e1
      have : β = 0 := (mul_eq_zero.1 (by linarith : β * ((y l).1 - (x l).1) = 0)).resolve_right (by rw [h0, sub_zero]; exact hy)
      rw [e2, this, d1]; ring
  have out : ¬ Out (x l) (y l) (fun _ : Fin n => False) x := fun ho => by
    have := (ho.move b0 b1).side
    rw [← hβ, h0', zero_mul] at this; exact lt_irrefl _ this
  rcases I.ld with ⟨rfl, h | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, -⟩ | ⟨h, -⟩ | h⟩ | ⟨-, h⟩
  · exact absurd h.2 out
  · left
    obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 V g) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
    have q1 : x' q = onWay 0 V (signalFor col x 0 V g) (t + β * (t' - t)) := by rw [hβ, ← SevenOddHeld.way_ray, ← h1, ← h2]
    have q2 : (x' q).1 = (t + β * (t' - t)) * (signalFor col x 0 V g).1 := by rw [q1]; unfold onWay; simp only; ring
    have q3 : t + β * (t' - t) = 0 := (mul_eq_zero.1 (q2.symm.trans h0')).resolve_right c4
    refine ⟨by rw [q1, q3, onWay_zero], fun hy => ?_⟩
    have q4 : (y q).1 = t' * (signalFor col x 0 V g).1 := by rw [h2]; unfold onWay; simp only; ring
    rw [h2, (mul_eq_zero.1 (q4.symm.trans hy)).resolve_right c4, onWay_zero]
  · exact absurd h h0
  · exact .inr h.2.2.2.2
  · exact absurd h.2.2.2.1 out

/-- **A leader on the middle column with a target at another height has seen a follower on the level**: its target is at the level `V`, or some follower has a target within `1/10` of the row. -/
def StopRy {n : ℕ} (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ V : ℝ) : Prop := (x l).1 = 0 → (y l).2 = V ∨ ∃ g, g ≠ l ∧ ρ - 1 / 10 ≤ (y g).2

/-- A leader that comes to the middle column has a target on it. -/
theorem stop_arrive {n : ℕ} {x y x' : Fin n → ℝ × ℝ} {l : Fin n} (sd : 0 ≤ (x l).1 * (y l).1) (h : Mv x y x') (h0 : (x l).1 ≠ 0) (h0' : (x' l).1 = 0) : (y l).1 = 0 := by
  by_contra hy
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have s : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne sd (mul_ne_zero h0 hy).symm
  have q : 0 < (x l).1 ^ 2 := by positivity
  have e2 : (1 - β) * (x l).1 ^ 2 + β * ((x l).1 * (y l).1) = 0 := by
    have : (x l).1 * (x' l).1 = 0 := by rw [h0', mul_zero]
    rw [e1] at this; linarith
  rcases b0.eq_or_lt with h' | h'
  · rw [← h'] at e2; linarith
  · linarith [mul_pos h' s, mul_nonneg (sub_nonneg.2 b1) q.le]

theorem stop_ry_move (Y : StopRy x y l ρ V) (D' : Md x' y l ρ V P) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h : Mv x y x') : StopRy x' y l ρ V := by
  intro h0'
  by_cases h0 : (x l).1 = 0
  · exact Y h0
  have hy := stop_arrive (I.sides C).1 h h0 h0'
  obtain ⟨j, j1, -, -, j4⟩ := I.pin C c2 l
  exact (D' h0').imp (fun h => h.2 hy) fun h => ⟨j, j1, h j j1 j4⟩

/-- **The leader looks on the middle column.** -/
theorem stop_lead_mid (D : Md x y l ρ V P) (Y : StopRy x y l ρ V) (S : Sid col x y l ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : n ≤ 9) (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) :
    LastPhase col x l ∨ ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' ∧ Md x y' l ρ V' P' ∧ StopRy x y' l ρ V' := by
  have hr := rr_one col
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
    · exact h
    · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, k, I, D, Y⟩
  have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h, -⟩ | K | ⟨hS, hSd⟩
  · exact absurd h0 h
  · right
    have low : (y' l).2 < (x l).2 → ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2 := fun h j j1 j3 => by
      by_contra hc
      have hd := ((I.gd j j1 (by rw [ql]; exact j1) j3).resolve_left hc).2
      rw [row_eq] at hd
      have h1 := ((I.hh hlt).resolve_right fun h' => hc (h' j j1 (by rw [ql]; exact j1) j3)).1
      linarith [K.dn hlt h j j1, hr j]
    refine ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 j2 j3 => ?_, ⟨I.xl.1, K.le.trans I.xl.1⟩, fun _ => ?_,
      fun hx => ?_, .inl ⟨ql, .inr (.inr (.inl ⟨h0, K.le, K.mid h0⟩))⟩⟩, fun _ => ?_, fun _ => ?_⟩
    · have := I.gd j j1 j2 j3
      unfold Dn at this ⊢; rw [hy j j1]; exact this
    · rcases K.le.lt_or_eq with h | h
      · exact .inr fun j j1 j2 j3 => by rw [hy j j1]; exact low h j j1 j3
      · exact (I.hh hlt).imp (fun h' => ⟨h'.1, by rw [h]; exact h'.1⟩) fun h' j j1 j2 j3 => by rw [hy j j1]; exact h' j j1 j2 j3
    · rcases K.bk hx with h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨j, j1, -⟩ := I.pin C c2 l
        have h3 := h3 j j1
        rw [c2] at h3
        push_cast at h3
        exact .inr (.inr ⟨h1, h2, by linarith [(I.fo j j1).2.2, I.top C]⟩)
    · rcases K.le.lt_or_eq with h | h
      · exact .inr fun j j1 j3 => by rw [hy j j1]; exact low h j j1 j3
      · refine (D h0).imp (fun h' => ⟨h'.1, fun _ => h.trans h'.1⟩) fun h' j j1 j3 => by rw [hy j j1]; exact h' j j1 j3
    · obtain ⟨j, j1, -, -, j4⟩ := I.pin C c2 l
      rcases K.le.lt_or_eq with h | h
      · exact .inr ⟨j, j1, by rw [hy j j1]; exact low h j j1 j4⟩
      · exact (D h0).imp (fun h' => h.trans h'.1) fun h' => ⟨j, j1, by rw [hy j j1]; exact h' j j1 j4⟩
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
  by_cases hall : ∀ a, a ≠ l → (x a).2 = rowOf col (x l).2 a
  · refine .inl ⟨h0, l, (x l).2 - 1 / 2, fun j hj => ?_, fun j g hj _ h => absurd ?_ h⟩ <;> rw [hall j hj.1, row_eq]
    · constructor <;> linarith
    · ring
  push Not at hall
  obtain ⟨a, ha, hne'⟩ := hall
  have xa := (hG a ha).resolve_right hne'
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hx : x l = onWay 0 (x l).2 (signalFor col x 0 (x l).2 f) 0 := by rw [onWay_zero]; exact Prod.ext h0 rfl
    obtain ⟨P', h⟩ := I.good_view C c2 hy hf hG le_rfl zero_le_one b0 b1 hx h3 fun h => absurd h zero_ne_one
    have old : ρ - 1 / 10 ≤ (y a).2 := by
      by_contra hlow
      have hlv := h.lv
      have hra := hr a
      by_cases haP : a ∈ P
      · have hN : StopNear e a := by
          rcases I.one C c2 h9 with h' | ⟨p, -, hN, h'⟩
          · rw [h'] at haP; simp at haP
          · rw [h', Finset.mem_singleton] at haP; rw [haP]; exact hN
        have hu : |(x a).1| = 1 := (stop_near_iff C ha).1 hN
        have := ((S a ha (not_le.1 hlow) (by rw [row_eq]; linarith)).2 hu).1
        rw [h0, zero_mul] at this; exact lt_irrefl _ this
      · have hd := ((I.gd a ha (by rw [ql]; exact ha) haP).resolve_left hlow).2
        rw [row_eq] at hd; linarith [I.top C]
    refine .inr ⟨_, P', l, 0, h, fun _ => .inl ⟨rfl, fun hy0 => ?_⟩, fun _ => .inr ⟨a, ha, by rw [hy a ha]; exact old⟩⟩
    obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 (x l).2 f) (Ξ := (x l).2) hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl
    have q4 : (y' l).1 = β * (signalFor col x 0 (x l).2 f).1 := by rw [h3]; unfold onWay; simp only; ring
    rw [h3, (mul_eq_zero.1 (q4.symm.trans hy0)).resolve_right c4, onWay_zero]
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

/-- **Any *Look*, with `Md`.** -/
theorem stop_look_md (D : Md x y l ρ V P) (Y : StopRy x y l ρ V) (S : Sid col x y l ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : n ≤ 9) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) :
    LastPhase col x l ∨ ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' ∧ Md x y' l ρ V' P' ∧ StopRy x y' l ρ V' := by
  by_cases hi : i = l
  · subst hi
    by_cases h0 : (x i).1 = 0
    · exact stop_lead_mid D Y S I C c2 h9 h0 hW hyi hy hT
    · exact (I.lead_look C c2 hW hyi hy hT).imp_right fun ⟨V', P', q', k', h⟩ => ⟨V', P', q', k', h, fun h' => absurd h' h0, fun h' => absurd h' h0⟩
  by_cases h0 : (x l).1 = 0
  swap
  · exact (I.foll_look C c2 hW hi hyi hy hT).imp_right fun ⟨V', P', q', k', h⟩ => ⟨V', P', q', k', h, fun h' => absurd h' h0, fun h' => absurd h' h0⟩
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]
    exact .inr ⟨V, P, q, k, I, D, Y⟩
  rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
  · exact .inl ⟨h0, i, M, h⟩
  · exact absurd h0 h

end seven

section count

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {ρ R V Ξ d : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **The account begins anew after a complete call.**  All followers with targets at `ρ - 1/10` or higher rest, so they are on the level `Ξ` of the call: the account holds for the row `Ξ + 1/10`, and all later levels are at least `Ξ`. -/
theorem stop_anew (I : StopAcc col x y e l R V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) {k' : ℕ} (hi : i ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k') (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hr : ∀ j, j ≠ l → j ≠ i → R - 1 / 10 ≤ (y j).2 → y j = x j) (hy : (y i).2 ≤ Ξ - 1) :
    R ≤ Ξ + 1 / 10 ∧ StopAcc col x y e l (Ξ + 1 / 10) V P q k := by
  obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hs
  obtain ⟨v1, v2, -⟩ := I.level C c2 hG f3.le f2.le (by linarith)
  have hV := I.top C
  have up : ∀ j, j ≠ l → R - 1 / 10 ≤ (y j).2 → Ξ + 1 / 10 - 1 / 10 ≤ (y j).2 := fun j j1 h => by
    by_cases hj : j = i
    · rw [hj] at h; linarith
    have h1 := hr j j1 hj h
    rw [h1] at h ⊢
    rcases hG j j1 hj with g | g
    · linarith
    · rw [row_eq] at g; linarith [rr_one col j]
  have hR : R ≤ Ξ + 1 / 10 := by linarith
  refine ⟨hR, by linarith, I.pay.trans hR, I.nl, I.no, I.nr, I.fo, fun j j1 j2 j3 => (I.gd j j1 j2 j3).imp_left (up j j1), ⟨I.xl.1.trans hR, I.xl.2.trans hR⟩,
    fun h => (I.hh h).imp_right fun h' j j1 j2 j3 => up j j1 (h' j j1 j2 j3), fun h => (I.bk h).imp_right fun h => h.imp_right fun h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩, ?_⟩
  refine I.ld.imp_left fun ⟨h, h'⟩ => ⟨h, ?_⟩
  rcases h' with h' | h' | h' | ⟨a1, a2, a3, a4, a5⟩
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr ⟨a1, a2, a3, a4, fun j j1 j2 => up j j1 (a5 j j1 j2)⟩))

/-- **Every event keeps the account**, for any row `R`. -/
theorem stop_step (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (hL : ¬ LastPhase col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' d)
    (I : ∃ V P q k, StopAcc col x y e l R V P q k) : ∃ V P q k, StopAcc col x' y' e l R V P q k := by
  obtain ⟨V, P, q, k, I⟩ := I
  rcases H with ⟨rfl, H⟩ | ⟨i, hyi, rfl, hy, hT⟩
  · exact ⟨V, P, q, k, I.move C H C'⟩
  by_cases hi : i = l
  · subst hi
    exact (I.lead_look C c2 hW hyi hy hT).resolve_left hL
  · exact (I.foll_look C c2 hW hi hyi hy hT).resolve_left hL

/-- **Two colours, every odd `n ≥ 5`: the account `StopAcc` can be used by the count** of `SevenOddReach`. -/
theorem stop_sys (c2 : (palette col).card = 2) : Sys col e l d fun R x y => ∃ V P q k, StopAcc col x y e l R V P q k where
  step C C' hL hW H I := stop_step C C' c2 hL hW H I
  call := fun C hi k1 k2 hs hG ⟨V, P, q, k', I⟩ => by
    obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hs
    linarith [(I.level C c2 hG f3.le f2.le (by linarith)).2.1, I.top C]
  anew := fun C hi k1 k2 hs hG hr hy ⟨V, P, q, k', I⟩ => by
    obtain ⟨h1, h2⟩ := stop_anew I C c2 hi k1 k2 hs hG hr hy
    exact ⟨h1, V, P, q, k', h2⟩
  foll := fun C ⟨V, P, q, k', I⟩ j hj => by
    obtain ⟨f1, f2, f3⟩ := I.fo j hj
    exact ⟨by linarith [I.lv], f2, f3.trans (I.top C)⟩
  lead := fun ⟨_, _, _, _, I⟩ => I.xl
  settled := fun C ⟨_, _, _, _, I⟩ h => I.settled C h

end count

section deep

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {ρ d : ℝ}

/-- **How deep the leader can be**: a *Look* does not bring it lower than `6` below all followers. -/
theorem stop_deep (low : ∀ j, j ≠ l → ρ - 13 / 5 ≤ (x j).2) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hL : ¬ LastPhase col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hT : Turn col x l d (y' l)) (hx : ρ - 43 / 5 ≤ (x l).2) : ρ - 43 / 5 ≤ (y' l).2 := by
  have kk : ((palette col).card : ℝ) = 2 := by rw [c2]; norm_num
  obtain ⟨p, hp, -⟩ := SevenSpanOdd.fourth C.hn l l l
  have lev : ∀ {Ξ}, (∀ j, j ≠ l → Gd col x Ξ j) → ρ - 13 / 5 ≤ Ξ := fun {Ξ} hG => by
    have h1 := low p hp
    rcases hG p hp with h | h
    · linarith
    · rw [row_eq] at h; linarith [rr_one col p]
  have mix : ∀ {H β : ℝ}, 0 ≤ β → β ≤ 1 → ρ - 13 / 5 ≤ H → y' l = partWay (x l) (0, H) β → ρ - 43 / 5 ≤ (y' l).2 := fun {H β} b0 b1 h h' => by
    have : (y' l).2 = (x l).2 + β * (H - (x l).2) := by rw [h']; rfl
    rw [this]
    nlinarith [mul_nonneg b0 (by linarith : 0 ≤ H - (ρ - 43 / 5)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hx)]
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · obtain ⟨β, b0, b1, hβ⟩ := SevenOddWrongCalls.home_turn C hT h0 h1 h2 h3
    exact mix b0 b1 (by rw [← h1 p hp]; exact low p hp) hβ
  · have := K.ge (ρ - 13 / 5) low (by rw [kk]; linarith)
    rw [kk] at this; linarith
  by_cases hz : y' l = x l
  · rw [hz]; exact hx
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, g, hg, hG, t, t', -, -, t0', t1', -, b2, -⟩ := SevenOddSink.serve C h0 hS hSd hz
    linarith [(C.ray hg t0' t1' b2).2.1, lev hG]
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩
  · exact absurd ⟨h0, l, M, hP.mono fun j hj => hj.1⟩ hL
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · linarith [(C.ray hf b0 b1 h3).2.1, lev hG]
  · exact absurd h0 h1
  · exact mix b0 b1 (lev hG) h1

end deep

/-! ## Along the run -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l : Fin w.1.n} {s t₀ t T : ℕ}

/-- **The account at the row**: all followers have old targets, the leader rests on the row nearer than `2/5`. -/
theorem stop_start {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {ρ : ℝ} (hx1 : y l = x l) (hx2 : |(x l).1| < 2 / 5) (d1 : (x l).2 = ρ)
    (df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ ρ) : StopAcc col x y e l ρ ρ ∅ l 0 := by
  refine ⟨by linarith, by simp, by simp, by simp, by simp, fun j hj => ⟨by linarith [df j hj], (df j hj).2⟩, fun j hj _ _ => .inl (df j hj).1,
      by rw [hx1, d1]; exact ⟨le_rfl, le_rfl⟩, fun _ => .inl (by rw [hx1, d1]; constructor <;> linarith), fun _ => .inl (by rw [hx1]; exact hx2), .inl ⟨rfl, ?_⟩⟩
  by_cases h0 : (x l).1 = 0
  · exact .inr (.inr (.inl ⟨h0, by rw [hx1], .inr (by rw [hx1])⟩))
  · exact .inl ⟨h0, by rw [hx1]; exact Out.self h0⟩

/-- **The account together with `Sid`, `Md` and `StopRy`**, along every run after an `Entry`, as long as the run has not been over or in the final phase **before** the time `t`; so it still holds at the first time of `LastPhase`. -/
theorem stopped_account (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h9 : w.1.n ≤ 9) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (SidAt r α c ρ l t ∧ ∃ V P q k, StopAcc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k ∧ MdAt r α c ρ l V P t ∧ StopRy (plc r α c t) (tgt r α c t) l ρ V)) := by
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have hn : 5 ≤ n := hn
  have ho : Odd n := ho
  have h9 : n ≤ 9 := h9
  obtain ⟨hα, e, he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have fx : ∀ t ≥ s, Fix col (plc r α c t) (tgt r α c t) e l := fun t t1 =>
    ⟨ho, hn, h2, hw.2.2, fun j => ((sy t t1).2 j).1, fun j => ((sy t t1).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (sy t t1) hl⟩
  refine ⟨e, fun t ht => ⟨fx t (hs.trans ht), ?_⟩⟩
  suffices h : (∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)) ∨ (Sid col (plc r α c t) (tgt r α c t) l ρ ∧ ∃ V P q k, StopAcc col (plc r α c t) (tgt r α c t) e l ρ V P q k ∧ Md (plc r α c t) (tgt r α c t) l ρ V P ∧ StopRy (plc r α c t) (tgt r α c t) l ρ V) from h
  induction t, ht using Nat.le_induction with
  | base =>
    right
    have C := fx t₀ hs
    obtain ⟨D, hx⟩ := hD
    obtain ⟨hx1, hx2⟩ := hx l C.hl
    have d1 : (plc r α c t₀ l).2 = ρ := (D.lead l C.hl).1
    have df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (tgt r α c t₀ j).2 ∧ (tgt r α c t₀ j).2 ≤ (plc r α c t₀ j).2 ∧ (plc r α c t₀ j).2 ≤ ρ := fun j hj => D.foll j (C.inn hj)
    have hx1 : tgt r α c t₀ l = plc r α c t₀ l := hx1
    have hx2 : |(plc r α c t₀ l).1| < 2 / 5 := hx2
    obtain ⟨j, j1, -⟩ := SevenSpanOdd.fourth hn l l l
    exact ⟨fun a ha h1 => absurd h1 (not_lt.2 (df a ha).1), ρ, ∅, l, 0, stop_start hx1 hx2 d1 df, fun _ => .inr fun j j1 _ => (df j j1).1, fun _ => .inr ⟨j, j1, (df j j1).1⟩⟩
  | succ t ht ih =>
    have mono : (∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)) → ∃ u, t₀ ≤ u ∧ u < t + 1 ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l) := fun ⟨u, u1, u2, h⟩ => ⟨u, u1, by omega, h⟩
    rcases ih with h | ⟨S, V, P, q, k, I, D, Y⟩
    · exact .inl (mono h)
    have C := fx t (hs.trans ht)
    have C' := fx (t + 1) (by omega)
    by_cases hW : ∃ h, WaitAt n (Finset.univ.image (plc r α c t)) h
    · exact .inl ⟨t, ht, by omega, .inl (.inr (.inl (I.settled C hW)))⟩
    have fin : LastPhase col (plc r α c t) l → ∃ u, t₀ ≤ u ∧ u < t + 1 ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l) := fun h => ⟨t, ht, by omega, .inr h⟩
    rcases event hδ hr hn h2 (sy t (hs.trans ht)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
    · right
      rw [h1] at C' ⊢
      exact ⟨stop_sid_move S I C h3 C', V, P, q, k, I.move C h3 C', stop_md_move D I C h3, stop_ry_move Y (stop_md_move D I C h3) I C c2 h3⟩
    · rw [h3]
      rcases stop_look_md D Y S I C c2 h9 hW h1 h4 hT with h | h
      · exact .inl (fin h)
      by_cases hi : i = l
      · subst hi
        exact .inr ⟨stop_sid_lead S I C c2 hW h1 h4 hT, h⟩
      · exact (stop_sid_foll S I C c2 h9 hW hi h1 h4 hT).imp fin fun h' => ⟨h', h⟩

/-- **From any time after `Dropped` the run ends, or it comes to the final phase**, within `steps n (δ / α)` epochs, and there the account holds: every odd `n ≥ 5`, two colours, any team, a leader of any rank.  This is `SevenOddReach.run_last` for the account `StopAcc`; the
bounds of `NearRow` are other ones for two colours. -/
theorem stopped_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀)
    (ht : t₀ ≤ t) (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (SevenOddReach.steps w.1.n (δ / α)) t T) :
    Soon r α c (ρ * α) t T ∨ ∃ u, t ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l ∧
      ∃ e, Fix w.1.col (plc r α c u) (tgt r α c u) e l ∧ ∃ V P q k, StopAcc w.1.col (plc r α c u) (tgt r α c u) e l ρ V P q k := by
  have l1 := epochs_le hE
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have hn : 5 ≤ n := hn
  have ho : Odd n := ho
  obtain ⟨hα, e, he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have H : ∀ u, t₀ ≤ u → Fix col (plc r α c u) (tgt r α c u) e l := fun u hu =>
    ⟨ho, hn, h2, hw.2.2, fun j => ((sy u (hs.trans hu)).2 j).1, fun j => ((sy u (hs.trans hu)).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (sy u (hs.trans hu)) hl⟩
  let A : ℝ → (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → Prop := fun R x y => ∃ V P q k, StopAcc col x y e l R V P q k
  have S : SevenOddReach.Sys col e l (δ / α) A := stop_sys c2
  have hA : A ρ (plc r α c t₀) (tgt r α c t₀) := by
    obtain ⟨D, hx⟩ := hD
    have C := H t₀ le_rfl
    obtain ⟨hx1, hx2⟩ := hx l C.hl
    exact ⟨ρ, ∅, l, 0, stop_start hx1 hx2 (D.lead l C.hl).1 fun j hj => D.foll j (C.inn hj)⟩
  have foll : ∀ {x y}, Fix col x y e l → A ρ x y → ∀ j, j ≠ l → ρ - 13 / 5 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ ρ := fun C ⟨V, P, q, k, I⟩ j hj => by
    obtain ⟨f1, f2, f3⟩ := I.fo j hj
    exact ⟨by linarith [I.lv], f2, f3.trans (I.top C)⟩
  have ev : ∀ t, t₀ ≤ t → Ev col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) (δ / α) := fun t h => event hδ hr hn h2 (sy t (hs.trans h))
  -- the account up to the first end
  let No := fun u => ∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase col (plc r α c u') l
  have ovr : ∀ u, t₀ ≤ u → A ρ (plc r α c u) (tgt r α c u) → ¬ Over r α c u → ¬ ∃ h, WaitAt n (Finset.univ.image (plc r α c u)) h := fun u hu I hO hW =>
    hO (.inr (.inl (S.settled (H u hu) I hW)))
  have ac : ∀ u, t₀ ≤ u → No u → A ρ (plc r α c u) (tgt r α c u) := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => hA
    | succ u hu ih =>
      intro h
      have I := ih fun u' g1 g2 => h u' g1 (by omega)
      obtain ⟨n1, n2⟩ := h u hu (Nat.lt_succ_self u)
      exact S.step (H u hu) (H (u + 1) (by omega)) n2 (ovr u hu I n1) (ev u hu) I
  have deep : ∀ u, t₀ ≤ u → No u → ρ - 43 / 5 ≤ (plc r α c u l).2 ∧ ρ - 43 / 5 ≤ (tgt r α c u l).2 := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨d1, d2⟩ := hD.1.lead l (H t₀ le_rfl).hl
      have d1 : (plc r α c t₀ l).2 = ρ := d1
      have d2 : (tgt r α c t₀ l).2 = ρ := d2
      rw [d1, d2]; constructor <;> linarith
    | succ u hu ih =>
      intro h
      have hu' : No u := fun u' g1 g2 => h u' g1 (by omega)
      obtain ⟨b1, b2⟩ := ih hu'
      obtain ⟨n1, n2⟩ := h u hu (Nat.lt_succ_self u)
      have I := ac u hu hu'
      rcases ev u hu with ⟨g1, g2⟩ | ⟨i, g1, g2, g3, g4⟩
      · rw [g1]; exact ⟨g2.ge b1 b2, b2⟩
      · rw [g2]
        refine ⟨b1, ?_⟩
        by_cases hi : i = l
        · subst hi
          exact stop_deep (fun j hj => by obtain ⟨f1, f2, -⟩ := foll (H u hu) I j hj; linarith) (H u hu) c2 n2 (ovr u hu I n1) g4 b1
        · rw [g3 l (Ne.symm hi)]; exact b2
  have near : ∀ u, t₀ ≤ u → No u → NearRow r α (ρ * α) u := fun u hu h => by
    have I := ac u hu h
    obtain ⟨b1, b2⟩ := deep u hu h
    have kk : ((palette col).card : ℝ) = 2 := by rw [c2]; norm_num
    refine SevenOddEnter.near_of_close (c := c) hα fun i => ?_
    change |(plc r α c u i).2 - ρ| ≤ 3 * ((palette col).card : ℝ) + 3 ∧ |(tgt r α c u i).2 - ρ| ≤ 3 * ((palette col).card : ℝ) + 3
    rw [kk]
    have key : ∀ {z : ℝ}, ρ - 43 / 5 ≤ z → z ≤ ρ → |z - ρ| ≤ 3 * 2 + 3 := fun h h' => abs_le.2 ⟨by linarith, by linarith⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key b1 (S.lead I).1, key b2 (S.lead I).2⟩
    · obtain ⟨f1, f2, f3⟩ := foll (H u hu) I i hi
      exact ⟨key (by linarith) (by linarith), key (by linarith) (by linarith)⟩
  by_cases hex : ∃ u, t ≤ u ∧ u ≤ T ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)
  · obtain ⟨u1, u2, h⟩ := Nat.find_spec hex
    have hmin : No (Nat.find hex) := fun u' g1 g2 => by
      by_cases h' : u' < t
      · exact hno u' g1 h'
      · exact not_or.1 fun h'' => Nat.find_min hex g2 ⟨not_lt.1 h', by omega, h''⟩
    generalize Nat.find hex = u at u1 u2 h hmin
    by_cases hO : Over r α c u
    · exact .inl ⟨u, u1, u2, .inl hO, near u (ht.trans u1) hmin⟩
    · exact .inr ⟨u, u1, u2, hmin, h.resolve_left hO, e, H u (ht.trans u1), ac u (ht.trans u1) hmin⟩
  push Not at hex
  have no : ∀ u, u ≤ T → No u := fun u hu u' g1 g2 => by
    by_cases h' : u' < t
    · exact hno u' g1 h'
    · exact hex u' (not_lt.1 h') (by omega)
  left
  by_contra hS
  refine SevenOddReach.Tr.ends (col := col) (x := plc r α c) (y := tgt r α c) (e := e) (l := l) (ρ := ρ) (E := fun k s t => r.EpochsBetween k s t) (a := t) (T := T)
    ⟨div_pos hδ hα, S, c2.le.trans (by norm_num), fun u hu => H u (ht.trans hu), fun u hu => ev u (ht.trans hu), fun u u1 u2 => ac u (ht.trans u1) (no u u2), fun u u1 u2 => (hex u u1 u2).2,
      fun u u1 u2 => ovr u (ht.trans u1) (ac u (ht.trans u1) (no u u2)) (hex u u1 u2).1, fun u u1 u2 h => hS ⟨u, u1, u2, .inr (SevenOddEnter.rests_of_units (c := c) ho hα h), near u (ht.trans u1) (no u u2)⟩,
      fun p => epochs_add p, epochs_le, fun h h' => epochs_earlier h h', fun {u v} hu h i => ?_⟩ l1 hE
  obtain ⟨p, p1, p2, p3⟩ := SevenQuiet.looks_in h i
  exact ⟨p, p1, p2, (SevenOddHeld.look_turn hδ hr hn h2 (sy p (by omega)) p3).1⟩

end run
section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a p q g : Fin n} {z : ℝ × ℝ} {v V δ M Ξ : ℝ} {k : ℕ}

/-- **The bounds.**  `SevenOddLeftLast.Bnd` with the numbers for two colours, but a target of a follower may be above its place. -/
structure StopBnd (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) : Prop where
  fx : ∀ j, j ≠ l → V - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ V
  fy : ∀ j, j ≠ l → V - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ V
  xl : V - 35 / 4 ≤ (x l).2 ∧ (x l).2 ≤ V
  yl : V - 35 / 4 ≤ (y l).2 ∧ (y l).2 ≤ V
  sd : 0 ≤ (x l).1 * (y l).1
  hh : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → (V - 1 / 2 ≤ (x l).2 ∧ V - 1 / 2 ≤ (y l).2) ∨
    ((y l).2 = (x l).2 ∧ (x l).2 ≤ V - 11 / 4 ∧ 2 / 5 ≤ |(y l).1| ∧ |(y l).1| ≤ |(x l).1|)

namespace StopBnd

theorem move (I : StopBnd x y l V) (H : Mv x y x') : StopBnd x' y l V := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  refine ⟨fun j hj => ⟨H.ge (I.fx j hj).1 (I.fy j hj).1, H.le (I.fx j hj).2 (I.fy j hj).2⟩, I.fy,
    ⟨H.ge I.xl.1 I.yl.1, H.le I.xl.2 I.yl.2⟩, I.yl, ?_, fun hx => ?_⟩
  · rw [e1]; nlinarith [I.sd, mul_nonneg (sub_nonneg.2 b1) I.sd, mul_nonneg b0 (mul_self_nonneg (y l).1)]
  have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
    by_contra hno
    push Not at hno
    obtain ⟨n1, n2⟩ := hno
    have hx := hx.resolve_right (not_le.2 n2)
    have s : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne I.sd fun h => by
      rcases mul_eq_zero.1 h.symm with h | h
      · rw [h, abs_zero] at n1; linarith
      · rw [h, abs_zero] at n2; linarith
    rw [e1, (mix_abs s b0 b1).1] at hx
    nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.le)]
  rcases I.hh hx' with ⟨p1, p2⟩ | ⟨p1, p2, p3, p4⟩
  · exact .inl ⟨H.ge p1 p2, p2⟩
  · right
    have s : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne I.sd fun h => by
      rcases mul_eq_zero.1 h.symm with h | h
      · rw [h, abs_zero] at p4; linarith
      · rw [h, abs_zero] at p3; linarith
    have e3 : |(x' l).1| = |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact (mix_abs s b0 b1).1
    have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
    exact ⟨by rw [e4]; exact p1, by rw [e4]; exact p2, p3, by rw [e3]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p4)]⟩

/-- **A complete break is settled.** -/
theorem settled (I : StopBnd x y l V) (C : Fix col x y e l) (hp : p ≠ l) (hd : Dn col x y V p) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  have low := dn_low hd
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  obtain ⟨-, p2, p3, p4⟩ := (I.hh (.inl h1.le)).resolve_left fun h' => by
    have := h3 p (C.inn hp)
    linarith [h'.1]
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact le_antisymm (p4.trans h1.le) p3⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [(I.fy f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1]

/-- A follower gets a new target. -/
theorem put (I : StopBnd x y l V) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h : V - 11 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ V) : StopBnd x y' l V := by
  have hl := hy l hi.symm
  refine ⟨I.fx, fun j hj => ?_, I.xl, by rw [hl]; exact I.yl, by rw [hl]; exact I.sd, by rw [hl]; exact I.hh⟩
  by_cases h' : j = i
  · rw [h']; exact h
  · rw [hy j h']; exact I.fy j hj

/-- The leader gets a new target near the level. -/
theorem near (I : StopBnd x y l V) (hy : ∀ j, j ≠ l → y' j = y j) (h : V - 1 / 2 ≤ (x l).2) (h1 : V - 1 / 2 ≤ (y' l).2 ∧ (y' l).2 ≤ V) (h2 : 0 ≤ (x l).1 * (y' l).1) : StopBnd x y' l V :=
  ⟨I.fx, fun j hj => by rw [hy j hj]; exact I.fy j hj, I.xl, ⟨by linarith, h1.2⟩, h2, fun _ => .inl ⟨h, h1.1⟩⟩

/-- **The leader breaks.** -/
theorem brk (I : StopBnd x y l V) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hp : p ≠ l) (hd : Dn col x y V p) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) (K : Brk col x l (y' l)) : StopBnd x y' l V := by
  have low := dn_low hd
  have kk : ((palette col).card : ℝ) = 2 := by rw [c2]; norm_num
  have high : |(x l).1| ≤ 2 / 5 → V - 1 / 2 ≤ (x l).2 := fun hx => by
    rcases I.hh (.inl hx) with ⟨p, -⟩ | ⟨-, p2, p3, -⟩
    · exact p
    exfalso
    rw [hyl] at p3
    refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun g hg => ?_⟩)
    · obtain ⟨rfl, rfl⟩ := C.ld hb
      exact ⟨by rw [offs_mid]; exact le_antisymm hx p3, rfl⟩
    · linarith [(I.fx g ((foll_iff C.ho C.hn C.hc C.hl).1 hg)).1]
  have near : (x l).1 ≠ 0 → Snd col x l → |(x l).1| ≤ 1 / 3 := fun h0 h => by
    obtain ⟨-, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
    exact (C.ray hq t0 t1 ht).2.2.2
  refine ⟨I.fx, fun j hj => by rw [hy j hj]; exact I.fy j hj, I.xl, ⟨?_, K.le.trans I.xl.2⟩, ?_, fun hp' => ?_⟩
  · have := K.ge (V - 11 / 4) (fun j hj => (I.fx j hj).1) (by rw [kk]; linarith [I.xl.1])
    rw [kk] at this; linarith
  · by_cases h0 : (x l).1 = 0
    · rw [h0, zero_mul]
    · exact (K.out h0).side.le
  by_cases hx : |(x l).1| ≤ 2 / 5
  · left
    have p1 := high hx
    refine ⟨p1, ?_⟩
    rcases hx.lt_or_eq with hlt | heq
    · by_contra hlt'
      have := K.dn hlt (by linarith [not_le.1 hlt']) p hp
      linarith
    · have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at heq; norm_num at heq
      rcases K.bk (.inl hx) with h | ⟨h, -⟩ | ⟨-, h, -⟩
      · exact absurd ((K.out h0).far heq.ge) (not_le.2 h)
      · rw [h]; exact p1
      · rw [h]; exact p1
  · rw [not_le] at hx
    have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at hx; norm_num at hx
    have hz := hp'.resolve_left (not_le.2 hx)
    have hfa := (K.out h0).far hx.le
    obtain ⟨β, s, w, t, -, -, hw, ⟨e1, e2⟩, -, hB⟩ := SevenOddExact.breaks_home C (fun h => by linarith [near h0 h]) hW
      (fun H h => by have := (h.2.1 0 l C.hl).1.2; rw [offs_mid] at this; linarith) hT
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, ht⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ht⟩⟩⟩
    · exact absurd h hx.ne'
    · rw [kk] at h
      exact .inr ⟨by rw [e2, ht]; ring, by linarith [hw p hp], hfa, hz.trans hx.le⟩
    · exact absurd h.1 (not_lt.2 hx.le)
    · rw [e1, ht] at hz; simp only [sub_self, mul_zero, add_zero] at hz; linarith

end StopBnd

/-- **The leader has left for ever**, with the call of `g`; `p` and `q` rest on their rows.  As `SevenOddHeld.Ex`, but the other followers may rise, and the leader may still rest at a **wrong** signal point. -/
structure StopGone (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (g p q : Fin n) : Prop where
  b : StopBnd x y l V
  gl : g ≠ l
  pl : p ≠ l
  ql : q ≠ l
  pg : p ≠ g
  qg : q ≠ g
  pq : p ≠ q
  hp : Dn col x y V p
  hq : Dn col x y V q
  dh : |(x l).1| < 2 / 5 → V - 1 / 3 ≤ (x l).2 ∧ V - 1 / 3 ≤ (y l).2
  o0 : (x l).1 ≠ 0
  ou : Out (x l) (y l) (fun _ : Fin n => False) x
  dx : 1 / 9 ≤ rad V (x l)
  ca : rad V (x l) = 1 / 9 → ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 V (x g).1 k ∧ (y l = x l → k ≠ rr col g)

namespace StopGone

theorem move (E : StopGone col x y l V g p q) (C : Fix col x y e l) (H : Mv x y x') (C' : Fix col x' y e l) : StopGone col x' y l V g p q := by
  obtain ⟨β, b0, b1, hβ⟩ := H l
  have hs := out_step (x := x) E.ou b0 b1
  have hm := E.ou.move b0 b1
  have hw := (E.ou.way b0 b1).1
  rw [← hβ] at hs hm hw
  have fp := H.fix E.hp.1
  have fq := H.fix E.hq.1
  have hr := rad_ge hs E.b.xl.2
  refine ⟨E.b.move H, E.gl, E.pl, E.ql, E.pg, E.qg, E.pq, ⟨by rw [fp]; exact E.hp.1, by rw [fp]; exact E.hp.2⟩, ⟨by rw [fq]; exact E.hq.1, by rw [fq]; exact E.hq.2⟩, fun h => ?_, fun h' => ?_,
    hm.mono fun j hj => hj.elim, ?_, fun h' => ?_⟩
  · obtain ⟨p1, p2⟩ := E.dh (hw h).1
    exact ⟨H.ge p1 p2, p2⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · rcases hr with hr | hr
    · exact E.dx.trans hr
    · linarith
  · have h1 : rad V (x l) = 1 / 9 := by
      rcases hr with hr | hr
      · exact le_antisymm (hr.trans h'.le) E.dx
      · linarith
    obtain ⟨k, k1, k2, k3, k4⟩ := E.ca h1
    have hx := rad_eq hs (C.facts E.gl k1 k2 k3).2.1 h1 h'.le
    exact ⟨k, k1, k2, by rw [hx, C.same C' E.gl]; exact k3, fun h => k4 (h.trans hx)⟩

/-- **A follower looks.**  Only the call of `g` can be repeated, and only from the signal point. -/
theorem foll (E : StopGone col x y l V g p q) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) : StopGone col x y' l V g p q ∧ (y' = y ∨ (i = g ∧ rad V (x l) = 1 / 9)) := by
  have hyl : y' l = y l := hy l hi.symm
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl E.o0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    exact ⟨by rw [this]; exact E, .inl this⟩
  obtain ⟨c1, d2, c4, -, c5⟩ := C.facts hi k1 k2 k3
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain rfl : Ξ = V := by
    by_cases h : p = i
    · exact lev (.inr E.hq.2) (hG q E.ql fun h' => E.pq (h.trans h'.symm)) c4.le d2.le E.b.xl.2 fun _ => (E.dh hlt).1
    · exact lev (.inr E.hp.2) (hG p E.pl h) c4.le d2.le E.b.xl.2 fun _ => (E.dh hlt).1
  obtain ⟨k', k1', k2', k3', -⟩ := E.ca c1
  obtain ⟨rfl, -⟩ := C.dec hi E.gl k1 k2 k1' k2' k3 k3'
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast k2.trans c2.le
  have hb : StopBnd x y' l Ξ := E.b.put hi hy ⟨by unfold row at z2; linarith, z3.trans r2⟩
  refine ⟨⟨hb, E.gl, E.pl, E.ql, E.pg, E.qg, E.pq, ⟨by rw [hy p E.pg]; exact E.hp.1, E.hp.2⟩, ⟨by rw [hy q E.qg]; exact E.hq.1, E.hq.2⟩, by rw [hyl]; exact E.dh, E.o0,
    by rw [hyl]; exact E.ou, E.dx, by rw [hyl]; exact E.ca⟩, .inr ⟨rfl, c1⟩⟩

/-- **The leader looks.**  Its view is not good. -/
theorem lead (E : StopGone col x y l V g p q) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l δ (y' l)) : StopGone col x y' l V g p q := by
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hSnd, -⟩
  · exact (C.no_home hW E.pl (.inr E.hp.2) E.b.xl.2 (fun _ hlt => (E.dh hlt).1) h0 h1 h2 h3).elim
  · refine ⟨E.b.brk C c2 E.pl E.hp hW hyl hy hT K, E.gl, E.pl, E.ql, E.pg, E.qg, E.pq, ⟨by rw [hy p E.pl]; exact E.hp.1, E.hp.2⟩, ⟨by rw [hy q E.ql]; exact E.hq.1, E.hq.2⟩, fun h => ?_, E.o0,
      (K.out E.o0).mono fun j hj => hj.elim, E.dx, fun h => ?_⟩
    · rw [brk_flat K E.pl E.hp h (E.dh h).1]; exact ⟨(E.dh h).1, (E.dh h).1⟩
    · obtain ⟨k, k1, k2, k3, k4⟩ := E.ca h
      exact ⟨k, k1, k2, k3, fun _ => k4 hyl⟩
  · exfalso
    obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl E.o0 hSnd
    obtain ⟨rfl, q', hq', t, t0, t1, ht⟩ := C.srv_lev E.pl E.ql E.pq (.inr E.hp.2) (.inr E.hq.2) hS E.b.xl.2 fun _ hlt => (E.dh hlt).1
    have r1 := (C.ray hq' t0 t1 ht).1
    have r2 := E.dx
    have ht1 : t = 1 := by nlinarith
    obtain ⟨k, k1, k2, k3, k4⟩ := E.ca (by rw [r1, ht1]; norm_num)
    rw [ht1, onWay_one] at ht
    obtain ⟨rfl, hk⟩ := C.dec E.gl hq' k1 k2 (rk_pos (mem_palette col q')) (rk_le _ _) k3 ht
    exact k4 hyl hk

/-- On its way from the circle the leader goes outside it. -/
theorem far (E : StopGone col x y l V g p q) (C : Fix col x y e l) (h : y l ≠ x l ∨ 1 / 9 < rad V (x l)) : 1 / 9 < rad V (y l) := by
  have key : 1 / 9 < rad V (x l) → 1 / 9 < rad V (y l) := fun h => by
    rcases rad_ge E.ou E.b.xl.2 with h' | h' <;> linarith
  rcases E.dx.eq_or_lt with h1 | h1
  · obtain ⟨k, k1, k2, k3, -⟩ := E.ca h1.symm
    rcases h with h | h
    · exact not_le.1 fun h' => h (rad_eq E.ou (C.facts E.gl k1 k2 k3).2.1 h1.symm h')
    · exact key h
  · exact key h1

end StopGone

/-- **One event after the leader has left.**  The other followers stop for good; once the leader is on its way outside the circle this holds for `g` too. -/
theorem StopGone.step (E : StopGone col x y l V g p q) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' δ) :
    StopGone col x' y' l V g p q ∧ (∀ j, j ≠ l → y j = x j → (j = g → 1 / 9 < rad V (x l)) → y' j = x' j) ∧ (1 / 9 < rad V (y l) → 1 / 9 < rad V (y' l)) ∧
      (1 / 9 < rad V (x l) → 1 / 9 < rad V (x' l)) := by
  rcases H with ⟨rfl, H⟩ | ⟨i, hyi, rfl, hy, hT⟩
  · refine ⟨E.move C H C', fun j _ h _ => by rw [H.fix h, h], id, fun h => ?_⟩
    obtain ⟨β, b0, b1, hβ⟩ := H l
    rw [hβ]
    rcases rad_ge (out_step (x := x) E.ou b0 b1) E.b.xl.2 with h' | h' <;> linarith
  by_cases hi : i = l
  · subst hi
    have E' := E.lead C c2 hW hyi hy hT
    exact ⟨E', fun j hj h _ => by rw [hy j hj, h], fun h => E'.far C' (.inr (by rw [← hyi]; exact h)), id⟩
  · obtain ⟨E', h⟩ := E.foll C c2 hW hi hyi hy (look_of hT)
    refine ⟨E', fun j hj h1 h2 => ?_, fun h' => by rw [hy l (Ne.symm hi)]; exact h', id⟩
    rcases h with h | ⟨rfl, h⟩
    · rw [h, h1]
    · by_cases hji : j = i
      · exact absurd h (h2 hji).ne'
      · rw [hy j hji, h1]

end state

section last

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a p q g : Fin n} {z : ℝ × ℝ} {v V δ M Ξ : ℝ} {k : ℕ}

/-- **The follower `a` that still falls**: of the first rank, not above its row, with a target below its row and not below the lowest row. -/
def StopFall (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (V : ℝ) (a : Fin n) : Prop :=
  rr col a = 1 ∧ (V - 5 / 2 ≤ (y a).2 ∧ (y a).2 < V - 3 / 2) ∧ (y a).2 ≤ (x a).2 ∧ (x a).2 ≤ V - 3 / 2

/-- **No follower is above its row for `V`**, and all but one, `a` of the first rank, rest on their rows. -/
structure StopLow (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (a : Fin n) : Prop where
  b : StopBnd x y l V
  ld : Ldr col x y l V
  al : a ≠ l
  ra : rr col a = 1
  ya : V - 5 / 2 ≤ (y a).2 ∧ (y a).2 ≤ (x a).2 ∧ (x a).2 ≤ V - 3 / 2
  dn : ∀ j, j ≠ l → j ≠ a → Dn col x y V j
  sd : (x l).1 = 0 → (y l).2 = V

/-- On the middle column the leader has a target at the level if it was off this column before. -/
theorem stop_mid (L : Ldr col x' y l V) (sd : 0 ≤ (x l).1 * (y l).1) (H : Mv x y x') (h : (x l).1 ≠ 0 ∨ (y l).2 = V) : (x' l).1 = 0 → (y l).2 = V := fun h' => by
  by_cases h0 : (x l).1 = 0
  · exact h.resolve_left fun h => h h0
  · exact (L.md h').2 (stop_arrive sd H h0 h')

/-- **The new target of a leader beside the middle column in a good view.** -/
theorem stop_serve (C : Fix col x y e l) (B : StopBnd x y l V) (L : Ldr col x y l V) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (hS : Snd col x l) (hSd : SevenOddHeld.Sd col x l (y' l)) (hz : y' l ≠ x l)
    (hp : p ≠ l) (hd : Dn col x y V p) (ho : ∀ j, j ≠ l → (x j).2 = rowOf col V j → (y j).2 ≤ (x j).2) :
    StopBnd x y' l V ∧ Ldr col x y' l V ∧ (∀ j, j ≠ l → Gd col x V j) ∧ ∃ q t, q ≠ l ∧ 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 V (signalFor col x 0 V q) t := by
  obtain ⟨Ξ, q, hq, hG, t, t', t0, t1, t0', t1', c1, c2, c4⟩ := SevenOddSink.serve C h0 hS hSd hz
  obtain ⟨-, a1, a2, a3⟩ := C.ray hq t0 t1 c1
  obtain rfl : Ξ = V := lev (.inr hd.2) (hG p hp) a1 a2 B.xl.2 fun _ => (L.dp (by linarith)).1
  obtain ⟨-, b1, b2, -⟩ := C.ray hq t0' t1' c2
  have q1 : (x l).1 = t * (signalFor col x 0 Ξ q).1 := by rw [c1]; unfold onWay; simp only; ring
  have q2 : (y' l).1 = t' * (signalFor col x 0 Ξ q).1 := by rw [c2]; unfold onWay; simp only; ring
  refine ⟨B.near hy (by linarith) ⟨by linarith, b2⟩ ?_, ⟨.inr (.inl ⟨q, hq, t, t', t0, t1, t0', t1', c1, c2, fun ht => .inr ?_⟩), fun _ => ⟨a1, b1⟩, fun h => absurd h h0, L.hi⟩, hG, q, t, hq, t0, t1, c1⟩
  · rw [q1, q2]
    have := mul_nonneg (mul_nonneg t0 t0') (mul_self_nonneg (signalFor col x 0 Ξ q).1)
    linarith
  · have h1 := c4 ht
    have h2 := ho q hq h1
    rw [hy q hq]
    rw [h1, row_eq] at h2; exact h2

/-- **The leader breaks** near a follower that rests on its row. -/
theorem stop_break (C : Fix col x y e l) (c2 : (palette col).card = 2) (B : StopBnd x y l V) (L : Ldr col x y l V) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l δ (y' l)) (K : SevenOddHeld.Brk col x l (y' l)) (hp : p ≠ l) (hd : Dn col x y V p) :
    StopBnd x y' l V ∧ Ldr col x y' l V ∧ ((x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x) ∧ ((x l).1 = 0 → (y' l).2 = V) := by
  have B' := B.brk C c2 hp hd hW hyl hy hT K
  have fl : |(x l).1| < 2 / 5 → (y' l).2 = (x l).2 := fun h => brk_flat K hp hd h (L.dp h).1
  by_cases h0 : (x l).1 = 0
  · obtain ⟨m1, -⟩ := L.md h0
    have h1 : (y' l).2 = V := (fl (by rw [h0, abs_zero]; norm_num)).trans m1
    exact ⟨B', ⟨.inr (.inr ⟨h0, by rw [h1, m1], .inr (h1.trans m1.symm)⟩), fun _ => by rw [h1, m1]; constructor <;> linarith, fun _ => ⟨m1, fun _ => h1⟩, L.hi⟩, fun h => absurd h0 h, fun _ => h1⟩
  · have hO := (K.out h0).mono (F' := fun _ : Fin n => False) (s := x) fun j hj => hj.elim
    exact ⟨B', ⟨.inl ⟨h0, hO, fl⟩, fun h => by rw [fl h]; exact ⟨(L.dp h).1, (L.dp h).1⟩, fun h => absurd h h0, L.hi⟩, fun _ => hO, fun h => absurd h h0⟩

/-- **Two of the followers** other than two given robots and the leader. -/
theorem stop_pair (h5 : 5 ≤ n) (l a b : Fin n) : ∃ p q, p ≠ q ∧ (p ≠ l ∧ p ≠ a ∧ p ≠ b) ∧ q ≠ l ∧ q ≠ a ∧ q ≠ b := by
  have hc : 1 < ((Finset.univ \ {l, a, b}) : Finset (Fin n)).card := by
    have h1 := Finset.le_card_sdiff {l, a, b} (Finset.univ : Finset (Fin n))
    have h2 : ({l, a, b} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hc
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
  exact ⟨p, q, hpq, hp, hq⟩

/-- **Two of the followers** other than three given robots and the leader. -/
theorem stop_two (h7 : 7 ≤ n) (l a b c : Fin n) : ∃ p q, p ≠ q ∧ (p ≠ l ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c) ∧ q ≠ l ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c := by
  have hc : 1 < ((Finset.univ \ {l, a, b, c}) : Finset (Fin n)).card := by
    have h1 := Finset.le_card_sdiff {l, a, b, c} (Finset.univ : Finset (Fin n))
    have h2 : ({l, a, b, c} : Finset (Fin n)).card ≤ 4 := Finset.card_le_four
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hc
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
  exact ⟨p, q, hpq, hp, hq⟩

namespace StopLow

variable (S : StopLow col x y l V a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h5 : 5 ≤ n)
include S

/-- No follower is above its row, and no target is above its place. -/
theorem le (hj : j ≠ l) : (x j).2 ≤ rowOf col V j ∧ (y j).2 ≤ (x j).2 := by
  by_cases h : j = a
  · rw [h, row_eq, S.ra]; push_cast; exact ⟨by linarith [S.ya.2.2], S.ya.2.1⟩
  · have := S.dn j hj h; exact ⟨this.2.le, by rw [this.1]⟩

include C c2 h5

/-- **One event while the leader is beside the middle column.**  Followers at rest stay at rest, or the leader has left for ever. -/
theorem step (C' : Fix col x' y' e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (H : Ev col x y x' y' δ) :
    (StopLow col x' y' l V a ∧ ∀ j, j ≠ l → y j = x j → y' j = x' j) ∨ ∃ g p q, StopGone col x' y' l V g p q := by
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · have L := S.ld.move C C' H
    exact .inl ⟨⟨S.b.move H, L, S.al, S.ra, ⟨S.ya.1, H.ge S.ya.2.1 le_rfl, H.le S.ya.2.2 (S.ya.2.1.trans S.ya.2.2)⟩, fun j j1 j2 => dn_move (S.dn j j1 j2) H, stop_mid L S.b.sd H (.inl h0)⟩,
      fun j _ h => by rw [H.fix h, h]⟩
  obtain ⟨p, q, pq, ⟨p1, p2, p3⟩, q1, q2, q3⟩ := stop_pair h5 l a g
  have dp := S.dn p p1 p2
  have dq := S.dn q q1 q2
  by_cases hg : g = l
  · subst hg
    have mk : StopBnd x' y' g V → Ldr col x' y' g V → StopLow col x' y' g V a := fun B L =>
      ⟨B, L, S.al, S.ra, by rw [hy a S.al]; exact S.ya, fun j j1 j2 => by have := S.dn j j1 j2; unfold Dn at this ⊢; rw [hy j j1]; exact this, fun h => absurd h h0⟩
    refine .inl ⟨?_, fun j hj h => by rw [hy j hj, h]⟩
    by_cases hz : y' g = x' g
    · have hs : y' = y := funext fun j => by
        by_cases hj : j = g
        · rw [hj, hz, hyg]
        · exact hy j hj
      rw [hs]; exact S
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
    · exact (C.no_home hW p1 (.inr dp.2) S.b.xl.2 (fun _ hlt => (S.ld.dp hlt).1) h0 h1 h2 h3).elim
    · obtain ⟨B, L, -⟩ := stop_break C c2 S.b S.ld hW hyg hy hT K p1 dp
      exact mk B L
    · obtain ⟨B, L, -⟩ := stop_serve C S.b S.ld hy h0 hS hSd hz p1 dp fun j hj _ => (S.le hj).2
      exact mk B L
  have still : y' g = x' g → y' = y := fun h => funext fun j => by
    by_cases hj : j = g
    · rw [hj, h, hyg]
    · exact hy j hj
  have stay : y' = y → StopLow col x' y' l V a ∧ ∀ j, j ≠ l → y j = x' j → y' j = x' j := fun h => by rw [h]; exact ⟨S, fun _ _ h => h⟩
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hg hW (look_of hT) with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (stay (still h))
  by_cases hz : (y' g).2 = (x' g).2
  · exact .inl (stay (still (Prod.ext z1 hz)))
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hg k1 k2 k3
  obtain rfl : Ξ = V := lev (.inr dp.2) (hG p p1 p3) f3.le f2.le S.b.xl.2 fun _ => (S.ld.dp (by linarith)).1
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast k2.trans c2.le
  have hr : k ≠ rr col g := fun h => by
    have h2 : row Ξ k = rowOf col Ξ g := by rw [h]; rfl
    exact hz (le_antisymm z3 ((S.le hg).1.trans (by rw [← h2]; exact z2)))
  have hyl := hy l (Ne.symm hg)
  exact .inr ⟨g, p, q, S.b.put hg hy ⟨by unfold row at z2; linarith, z3.trans r2⟩, hg, p1, q1, p3, q3, pq, ⟨by rw [hy p p3]; exact dp.1, dp.2⟩, ⟨by rw [hy q q3]; exact dq.1, dq.2⟩,
    by rw [hyl]; exact S.ld.dp, f4, by rw [hyl]; exact S.ld.ring C hg k1 k2 k3 (.inl hr), f1.ge, fun _ => ⟨k, k1, k2, k3, fun _ => hr⟩⟩

omit C h5 in
/-- **On the middle column the end is known**: `MateCalls` or `CallSignals` of `SevenOddLeft`. -/
theorem closed (h0 : (x l).1 = 0) : SevenOddLeft.MateCalls col x y l V ∨ SevenOddLeft.CallSignals col x y l V a := by
  obtain ⟨m1, -⟩ := S.ld.md h0
  have ly := (S.ld.dp (by rw [h0, abs_zero]; norm_num)).2
  have hyl := S.sd h0
  have dn := fun j j1 j2 => S.dn j j1 j2
  have ya := S.ya
  rcases SevenOddFresh.two_or c2 l with rl | rl
  · refine .inl ⟨c2, rl, fun j j1 j2 => ?_, fun j j1 j2 => ?_, h0, by rw [m1]; constructor <;> linarith, by rw [hyl, m1]; constructor <;> linarith⟩
    · obtain ⟨d1, d2⟩ := dn j j1 fun h => by rw [h, S.ra] at j2; omega
      rw [row_eq, j2] at d2; push_cast at d2; exact ⟨d1, by linarith⟩
    · by_cases hj : j = a
      · rw [hj]; exact ⟨by linarith, ya.2⟩
      · obtain ⟨d1, d2⟩ := dn j j1 hj
        rw [row_eq, j2] at d2; push_cast at d2; rw [d1]; exact ⟨by linarith, le_rfl, by linarith⟩
  · refine .inr ⟨c2, S.al, S.ra, rl, ya, fun j j1 j2 => .inl ?_, .inl ⟨Prod.ext h0 m1, .inl hyl⟩⟩
    obtain ⟨d1, d2⟩ := dn j j1 j2
    rw [row_eq] at d2; exact ⟨d1, d2⟩

end StopLow

/-! ### One follower above its row -/

/-- **The leader has called `i` for its right rank and has not come home since**: it goes outwards or stays, on the signal point of `i` or outside the circle of the signals. -/
def StopCalled (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (i : Fin n) : Prop :=
  (x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧ 1 / 9 ≤ rad V (x l) ∧ (rad V (x l) = 1 / 9 → x l = signalFor col x 0 V i)

/-- **`i` is above its row for `V`.**  The others rest on their rows, or one still falls (`StopFall`).  `hy`: `i` is on its way below the level, or rests on the level while another one falls.  `kp`: if the target of `i` is not above its row, then the
leader does not serve it again from the middle column. -/
structure StopUp (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l i : Fin n) (V : ℝ) : Prop where
  il : i ≠ l
  b : StopBnd x y l V
  ld : Ldr col x y l V
  hx : rowOf col V i < (x i).2
  hy : (y i).2 < V ∨ ((x i).2 = V ∧ (y i).2 = V ∧ ∃ a, a ≠ l ∧ a ≠ i ∧ StopFall col x y V a)
  yi : V - 5 / 2 ≤ (y i).2
  ot : (∀ j, j ≠ l → j ≠ i → Dn col x y V j) ∨ (rowOf col V i ≤ (y i).2 ∧ ∃ a, a ≠ l ∧ a ≠ i ∧ StopFall col x y V a ∧ ∀ j, j ≠ l → j ≠ i → j ≠ a → Dn col x y V j)
  kp : rowOf col V i < (y i).2 ∨ ((x i).2 < V ∧ ((x l).1 = 0 → (y l).2 = V)) ∨ StopCalled col x y l V i

/-- **No good view can come**: `i` is below the level, or another follower is below its row. -/
def StopNo (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) (V : ℝ) : Prop := (x i).2 < V ∨ ∃ a, a ≠ l ∧ a ≠ i ∧ (x a).2 < rowOf col V a

/-- A way out: nobody is above its row, or the leader has left for ever. -/
def StopExit (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) : Prop := (∃ a, StopLow col x y l V a) ∨ ∃ g p q, StopGone col x y l V g p q

theorem StopFall.move (F : StopFall col x y V a) (H : Mv x y x') : StopFall col x' y V a :=
  ⟨F.1, F.2.1, H.ge F.2.2.1 le_rfl, H.le F.2.2.2 F.2.1.2.le⟩

/-- Some follower has the first rank. -/
theorem stop_first (C : Fix col x y e l) (c2 : (palette col).card = 2) : ∃ a, a ≠ l ∧ rr col a = 1 := by
  obtain ⟨p, q, hp, hq, hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  rcases SevenOddFresh.two_or c2 p with h | h
  · exact ⟨p, hp, h⟩
  rcases SevenOddFresh.two_or c2 q with h' | h'
  · exact ⟨q, hq, h'⟩
  · exact absurd (h.trans h'.symm) hne

/-- **All followers rest on their rows**: the state `StopLow`. -/
theorem stop_rows (C : Fix col x y e l) (c2 : (palette col).card = 2) (B : StopBnd x y l V) (L : Ldr col x y l V) (hd : ∀ j, j ≠ l → Dn col x y V j) (sd : (x l).1 = 0 → (y l).2 = V) : ∃ a, StopLow col x y l V a := by
  obtain ⟨a, ha, ra⟩ := stop_first C c2
  obtain ⟨d1, d2⟩ := hd a ha
  rw [row_eq, ra] at d2; push_cast at d2
  exact ⟨a, B, L, ha, ra, by rw [d1]; exact ⟨by linarith, le_rfl, by linarith⟩, fun j j1 _ => hd j j1, sd⟩

/-- **The size that `StopUp` needs**: seven robots or more, or five or more if all followers but `i` rest on their rows. -/
def StopSize (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l i : Fin n) (V : ℝ) : Prop := 7 ≤ n ∨ (5 ≤ n ∧ ∀ j, j ≠ l → j ≠ i → Dn col x y V j)

/-- An event after which the followers at rest but `i` are still at rest keeps the size. -/
theorem StopSize.next (Z : StopSize col x y l i V) (H : Ev col x y x' y' δ) (h : ∀ j, j ≠ l → j ≠ i → y j = x j → y' j = x' j) : StopSize col x' y' l i V :=
  Z.imp_right fun ⟨h5, hd⟩ => ⟨h5, fun j j1 j2 => by
    obtain ⟨d1, d2⟩ := hd j j1 j2
    refine ⟨h j j1 j2 d1, ?_⟩
    rcases H with ⟨-, H⟩ | ⟨-, -, hx, -⟩
    · rw [H.fix d1]; exact d2
    · rw [hx]; exact d2⟩

namespace StopUp

variable (U : StopUp col x y l i V) (C : Fix col x y e l) (h7 : StopSize col x y l i V)
include U

/-- No other follower is above its row, and no other target is above its place. -/
theorem le (hj : j ≠ l) (hji : j ≠ i) : (x j).2 ≤ rowOf col V j ∧ (y j).2 ≤ (x j).2 := by
  have dn : Dn col x y V j → (x j).2 ≤ rowOf col V j ∧ (y j).2 ≤ (x j).2 := fun h => ⟨h.2.le, by rw [h.1]⟩
  rcases U.ot with h | ⟨-, a, -, -, F, h⟩
  · exact dn (h j hj hji)
  · by_cases h1 : j = a
    · rw [h1, row_eq, F.1]; push_cast; exact ⟨by linarith [F.2.2.2], F.2.2.1⟩
    · exact dn (h j hj hji h1)

/-- The level is an upper bound for the target of `i`. -/
theorem yle : (y i).2 ≤ V := U.hy.elim le_of_lt fun h => h.2.1.le

include h7

/-- **Two followers that rest on their rows**, other than `i` and any `g`. -/
theorem pins (g : Fin n) : ∃ p q, p ≠ q ∧ (p ≠ l ∧ p ≠ i ∧ p ≠ g ∧ Dn col x y V p) ∧ q ≠ l ∧ q ≠ i ∧ q ≠ g ∧ Dn col x y V q := by
  have one : (∀ j, j ≠ l → j ≠ i → Dn col x y V j) → 5 ≤ n → ∃ p q, p ≠ q ∧ (p ≠ l ∧ p ≠ i ∧ p ≠ g ∧ Dn col x y V p) ∧ q ≠ l ∧ q ≠ i ∧ q ≠ g ∧ Dn col x y V q := fun h h5 => by
    obtain ⟨p, q, pq, ⟨p1, p2, p3⟩, q1, q2, q3⟩ := stop_pair h5 l i g
    exact ⟨p, q, pq, ⟨p1, p2, p3, h p p1 p2⟩, q1, q2, q3, h q q1 q2⟩
  rcases h7 with h7 | ⟨h5, h⟩
  swap
  · exact one h h5
  rcases U.ot with h | ⟨-, a, -, -, -, h⟩
  · exact one h (by omega)
  · obtain ⟨p, q, pq, ⟨p1, p2, p3, p4⟩, q1, q2, q3, q4⟩ := stop_two h7 l i g a
    exact ⟨p, q, pq, ⟨p1, p2, p3, h p p1 p2 p4⟩, q1, q2, q3, h q q1 q2 q4⟩

include C

/-- **The level of a pattern** in which at most one follower `g` is missing; for five robots only if this is `i`, or nobody. -/
theorem pat (hg : 7 ≤ n ∨ g = i ∨ g = l) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ g) M) : M = V - 1 / 2 := by
  obtain ⟨p, -, -, ⟨p1, -, p3, p4⟩, -⟩ := U.pins h7 g
  have h1 := (hP.1 p ⟨p1, p3⟩).2
  have h2 := p4.2
  rw [row_eq] at h2
  refine le_antisymm (not_lt.1 fun hlt => ?_) (by linarith)
  have hc : 2 < ((Finset.univ \ {l, i, g}) : Finset (Fin n)).card := by
    have h1 := Finset.le_card_sdiff {l, i, g} (Finset.univ : Finset (Fin n))
    have h2 : ({l, i, g} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    have h3 := C.hn
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rcases hg with hg | hg
    · omega
    · have h4 : ({l, i, g} : Finset (Fin n)).card ≤ 2 := (Finset.card_le_card (t := {l, i}) fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        rcases hg with hg | hg <;> rw [hg] at hj <;> tauto).trans Finset.card_le_two
      omega
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 hc
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc
  have off : ∀ j, j ≠ l ∧ j ≠ i ∧ j ≠ g → (x j).2 ≠ M - rr col j := fun j hj h => by
    have := (U.le hj.1 hj.2.1).1
    rw [row_eq] at this; linarith
  exact SevenOddSink.three_far C ha.1 hb.1 hc.1 ab ac bc (hP.2 a b ⟨ha.1, ha.2.2⟩ ⟨hb.1, hb.2.2⟩ (off a ha) (off b hb)) (hP.2 a c ⟨ha.1, ha.2.2⟩ ⟨hc.1, hc.2.2⟩ (off a ha) (off c hc))

/-- **While `i` is above its row no other robot can read a pattern**: neither another follower nor the leader. -/
theorem no_pat (hg : 7 ≤ n ∨ g = l) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ g) M) : g = i := by
  by_contra h
  have h1 := U.pat C h7 (hg.imp_right .inr) hP
  have h2 := (hP.1 i ⟨U.il, Ne.symm h⟩).2
  have h3 := U.hx
  rw [row_eq] at h3; linarith

/-- **No other follower gets a last signal** while `i` is above its row.  For five robots two of the others remain in the pattern, and the one that looks is not as far out as they are (`LastSig.pair`). -/
theorem no_sig {k : ℕ} (hj : j ≠ l) (hji : j ≠ i) (L : SevenSpanMid.LastSig col x l j z M k) : False := by
  rcases id h7 with h | ⟨-, hd⟩
  · exact hji (U.no_pat C h7 (.inl h) L.pat)
  obtain ⟨p, q, pq, ⟨p1, p2, p3, p4⟩, q1, q2, q3, q4⟩ := U.pins h7 j
  have a1 := L.pat.1 i ⟨U.il, Ne.symm hji⟩
  have a2 := (L.pat.1 p ⟨p1, p3⟩).1
  have hx := U.hx
  have dp := p4.2
  have dq := q4.2
  have dj := (hd j hj hji).2
  rw [row_eq] at hx dp dq dj
  have hM : V - 1 / 2 < M := by linarith [a1.2]
  have hk : k = rr col j := by
    have o1 := L.own
    have b1 : ((rr col j : ℕ) : ℝ) < k + 1 := by linarith [o1.1]
    have b2 : ((k : ℕ) : ℝ) < rr col j + 1 := by linarith [o1.2]
    have b1 : rr col j < k + 1 := by exact_mod_cast b1
    have b2 : k < rr col j + 1 := by exact_mod_cast b2
    omega
  have nj : (x j).2 ≠ M - k := by rw [hk, dj]; intro h; linarith
  exact SevenOddSink.three_far C hj p1 q1 (Ne.symm p3) (Ne.symm q3) pq (L.pair nj p p1 p3 (by rw [dp]; intro h; linarith)).symm (L.pair nj q q1 q3 (by rw [dq]; intro h; linarith)).symm

omit C in
/-- The level of a call. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ g → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (hlt : |(x l).1| < 2 / 5) : Ξ = V := by
  obtain ⟨p, -, -, ⟨p1, -, p3, p4⟩, -⟩ := U.pins h7 g
  exact lev (.inr p4.2) (hG p p1 p3) h1 h2 U.b.xl.2 fun _ => (U.ld.dp hlt).1

omit C h7 in
theorem same (h : y' = y) : StopUp col x y' l i V := by rw [h]; exact U

omit h7 in
/-- **A move**: `i` stays above its row, or nobody is above its row any more. -/
theorem move (c2 : (palette col).card = 2) (C' : Fix col x' y e l) (H : Mv x y x') : StopUp col x' y l i V ∨ ∃ a, StopLow col x' y l V a := by
  have B := U.b.move H
  have L := U.ld.move C C' H
  have hx := U.hx
  obtain ⟨β, b0, b1, hβ⟩ := id H i
  have e2 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hβ]; rfl
  by_cases h : rowOf col V i < (x' i).2
  · refine .inl ⟨U.il, B, L, h, ?_, U.yi, ?_, ?_⟩
    · refine U.hy.imp_right fun ⟨h1, h2, a, a1, a2, F⟩ => ⟨by rw [e2, h1, h2]; ring, h2, a, a1, a2, F.move H⟩
    · exact U.ot.imp (fun h j j1 j2 => dn_move (h j j1 j2) H) fun ⟨h1, a, a1, a2, F, h⟩ => ⟨h1, a, a1, a2, F.move H, fun j j1 j2 j3 => dn_move (h j j1 j2 j3) H⟩
    · by_cases hr : rowOf col V i < (y i).2
      · exact .inl hr
      have lowr : rowOf col V i < V := by rw [row_eq]; linarith [rr_one col i]
      rcases U.kp.resolve_left hr with ⟨h1, h2⟩ | ⟨o0, ou, dx, ca⟩
      · refine .inr (.inl ⟨?_, stop_mid L U.b.sd H ?_⟩)
        · rw [e2]; nlinarith [mul_nonneg b0 (by linarith [not_lt.1 hr] : 0 ≤ V - (y i).2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1.le)]
        · by_cases h0 : (x l).1 = 0
          · exact .inr (h2 h0)
          · exact .inl h0
      · right; right
        obtain ⟨β, b0, b1, hβ⟩ := id H l
        have hs := out_step (x := x) ou b0 b1
        have hm := ou.move b0 b1
        rw [← hβ] at hs hm
        have hr := rad_ge hs U.b.xl.2
        refine ⟨fun h' => ?_, hm.mono fun j hj => hj.elim, ?_, fun h' => ?_⟩
        · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
        · rcases hr with hr | hr
          · exact dx.trans hr
          · linarith
        · have h1 : rad V (x l) = 1 / 9 := by
            rcases hr with hr | hr
            · exact le_antisymm (hr.trans h'.le) dx
            · linarith
          have h3 := ca h1
          have hx := rad_eq hs (C.facts (p := x l) (Ξ := V) U.il (rk_pos (mem_palette col i)) (rk_le _ _) h3).2.1 h1 h'.le
          rw [hx, h3]; unfold signalFor; rw [C.same C' U.il]
  -- `i` comes to its row
  right
  have hyr : (y i).2 ≤ rowOf col V i := not_lt.1 fun hlt => h (by
    rcases b1.lt_or_eq with hb | hb
    · rw [e2]; nlinarith [mul_nonneg b0 (sub_pos.2 hlt).le, mul_pos (sub_pos.2 hb) (sub_pos.2 hx)]
    · rw [e2, hb]; linarith)
  have sd : (x' l).1 = 0 → (y l).2 = V := stop_mid L U.b.sd H (by
    rcases U.kp.resolve_left (not_lt.2 hyr) with ⟨-, h2⟩ | h2
    · by_cases h0 : (x l).1 = 0
      · exact .inr (h2 h0)
      · exact .inl h0
    · exact .inl h2.1)
  have rest : rowOf col V i ≤ (y i).2 → Dn col x' y V i := fun hy => by
    have h1 : (x' i).2 = rowOf col V i := le_antisymm (not_lt.1 h) (H.ge hx.le hy)
    exact ⟨Prod.ext (C'.yx U.il) ((le_antisymm hyr hy).trans h1.symm), h1⟩
  rcases U.ot with hD | ⟨h1, a, a1, a2, F, hD⟩
  · rcases SevenOddFresh.two_or c2 i with ri | ri
    · have hxr := not_lt.1 h
      rw [row_eq, ri] at hxr hyr; push_cast at hxr hyr
      exact ⟨i, B, L, U.il, ri, ⟨U.yi, H.ge (hyr.trans (by rw [row_eq, ri] at hx; push_cast at hx; linarith)) le_rfl, by linarith⟩, fun j j1 j2 => dn_move (hD j j1 j2) H, sd⟩
    · refine stop_rows C' c2 B L (fun j hj => ?_) sd
      by_cases hji : j = i
      · rw [hji]; exact rest (by rw [row_eq, ri]; push_cast; linarith [U.yi])
      · exact dn_move (hD j hj hji) H
  · have F' := F.move H
    refine ⟨a, B, L, a1, F.1, ⟨F.2.1.1, F'.2.2⟩, fun j j1 j2 => ?_, sd⟩
    by_cases hji : j = i
    · rw [hji]; exact rest h1
    · exact dn_move (hD j j1 hji j2) H

/-- The call of `g`, from a point that the leader leaves for ever. -/
theorem gone (hg : g ≠ l) (hy : ∀ j, j ≠ g → y' j = y j) (hb : StopBnd x y' l V) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 V (x g).1 k)
    (hr : k ≠ rr col g ∨ (y l ≠ x l ∧ rowOf col V g < (y g).2)) : ∃ p q, StopGone col x y' l V g p q := by
  obtain ⟨p, q, pq, ⟨p1, -, p3, p4⟩, q1, -, q3, q4⟩ := U.pins h7 g
  obtain ⟨f1, -, -, f4, -⟩ := C.facts hg k1 k2 hs
  have hyl := hy l hg.symm
  exact ⟨p, q, hb, hg, p1, q1, p3, q3, pq, ⟨by rw [hy p p3]; exact p4.1, p4.2⟩, ⟨by rw [hy q q3]; exact q4.1, q4.2⟩, by rw [hyl]; exact U.ld.dp, f4, by rw [hyl]; exact U.ld.ring C hg k1 k2 hs hr, f1.ge,
    fun _ => ⟨k, k1, k2, hs, fun h => hr.resolve_right fun h' => h'.1 (hyl.symm.trans h)⟩⟩

omit C h7 in
/-- The other followers after a new target of `i` that is not below its row. -/
theorem others (hy : ∀ j, j ≠ i → y' j = y j) (h : rowOf col V i ≤ (y' i).2) :
    (∀ j, j ≠ l → j ≠ i → Dn col x y' V j) ∨ (rowOf col V i ≤ (y' i).2 ∧ ∃ a, a ≠ l ∧ a ≠ i ∧ StopFall col x y' V a ∧ ∀ j, j ≠ l → j ≠ i → j ≠ a → Dn col x y' V j) := by
  have dn : ∀ {j}, j ≠ i → Dn col x y V j → Dn col x y' V j := fun h2 h => by unfold Dn at h ⊢; rw [hy _ h2]; exact h
  exact U.ot.imp (fun h j j1 j2 => dn j2 (h j j1 j2)) fun ⟨_, a, a1, a2, F, h'⟩ => ⟨h, a, a1, a2, by unfold StopFall at F ⊢; rw [hy a a2]; exact F, fun j j1 j2 j3 => dn j2 (h' j j1 j2 j3)⟩

/-- **`i` looks**: it stays, or it gets a last signal (the leader is on the middle column), or it gets the right call from a leader at rest; or the leader has left for ever. -/
theorem foll_i (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    (StopUp col x y' l i V ∧ (y' = y ∨ (x l).1 = 0 ∨ y l = x l)) ∨ ∃ p q, StopGone col x y' l V i p q := by
  have r3 : ((rr col i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (rk_le (palette col) (col i)).trans c2.le
  have still : y' i = x i → y' = y := fun h => funext fun j => by
    by_cases hj : j = i
    · rw [hj, h, hyi]
    · exact hy j hj
  have hx := U.hx
  by_cases h0 : (x l).1 = 0
  · left
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 U.il hW hL with h | ⟨M, k, h⟩
    · exact ⟨U.same (still h), .inl (still h)⟩
    have hM := U.pat C h7 (.inr (.inl rfl)) h.pat
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h.k1
    rw [row_eq] at hx
    have hk : ((k : ℕ) : ℝ) + 1 ≤ rr col i := by
      have : ((k : ℕ) : ℝ) < rr col i := by linarith [h.own.2]
      have : k < rr col i := by exact_mod_cast this
      exact_mod_cast this
    obtain ⟨z1, z2⟩ := h.new
    have hz : rowOf col V i < (y' i).2 := by rw [row_eq]; linarith
    exact ⟨⟨U.il, U.b.put U.il hy ⟨by linarith, by linarith⟩, U.ld.put C U.il hy (.inl h0), U.hx, .inl (by linarith), by linarith, U.others hy hz.le, .inl hz⟩, .inr (.inl h0)⟩
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 U.il hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl ⟨U.same (still h), .inl (still h)⟩
  by_cases hz : (y' i).2 = (x i).2
  · have := still (Prod.ext z1 hz); exact .inl ⟨U.same this, .inl this⟩
  obtain ⟨f1, f2, f3, -, f5⟩ := C.facts U.il k1 k2 k3
  obtain rfl : Ξ = V := U.level h7 hG f3.le f2.le (by linarith)
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast k2.trans c2.le
  have hb : StopBnd x y' l Ξ := U.b.put U.il hy ⟨by unfold row at z2; linarith, z3.trans r2⟩
  by_cases hc : k = rr col i ∧ y l = x l
  · have hyl := hy l U.il.symm
    refine .inl ⟨⟨U.il, hb, U.ld.put C U.il hy (.inr (by rw [hyi]; exact z3)), hx, .inl (lt_of_lt_of_le (lt_of_le_of_ne z3 hz) r2), by unfold row at z2; linarith, U.others hy ?_,
      .inr (.inr ⟨h0, by rw [hyl, hc.2]; exact Out.self h0, f1.ge, fun _ => ?_⟩)⟩, .inr (.inr hc.2)⟩
    · rw [hc.1] at z2; exact z2
    · rw [k3, hc.1]; rfl
  · refine .inr (U.gone C h7 U.il hy hb k1 k2 k3 ?_)
    by_cases h : k = rr col i
    · exact .inr ⟨fun h' => hc ⟨h, h'⟩, by rw [hyi]; exact hx⟩
    · exact .inl h

/-- **Another follower looks**: it stays, or it is called for a wrong rank and the leader has left for ever. -/
theorem foll_j (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hj : j ≠ l) (hji : j ≠ i) (hyj : y j = x j) (hy : ∀ g, g ≠ j → y' g = y g) (hL : Look col x j (y' j)) :
    y' = y ∨ ∃ p q, StopGone col x y' l V j p q := by
  have still : y' j = x j → y' = y := fun h => funext fun g => by
    by_cases hg : g = j
    · rw [hg, h, hyj]
    · exact hy g hg
  by_cases h0 : (x l).1 = 0
  · rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hj hW hL with h | ⟨M, k, h⟩
    · exact .inl (still h)
    · exact (U.no_sig C h7 hj hji h).elim
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hj hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (still h)
  by_cases hz : (y' j).2 = (x j).2
  · exact .inl (still (Prod.ext z1 hz))
  obtain ⟨-, f2, f3, -, f5⟩ := C.facts hj k1 k2 k3
  obtain rfl : Ξ = V := U.level h7 hG f3.le f2.le (by linarith)
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast k2.trans c2.le
  refine .inr (U.gone C h7 hj hy (U.b.put hj hy ⟨by unfold row at z2; linarith, z3.trans r2⟩) k1 k2 k3 (.inl fun h => ?_))
  have h1 := (U.le hj hji).1
  have h2 : row Ξ k = rowOf col Ξ j := by rw [h]; rfl
  exact hz (le_antisymm z3 (h1.trans (by rw [← h2]; exact z2)))

omit C h7 in
/-- A view is not good under the level if `StopNo` holds. -/
theorem no_good (N : StopNo col x l i V) (hG : ∀ j, j ≠ l → Gd col x V j) : False := by
  rcases N with h | ⟨a, a1, a2, h⟩
  · rcases hG i U.il with h' | h'
    · exact h.ne h'
    · exact U.hx.ne' h'
  · rcases hG a a1 with h' | h'
    · have := (U.le a1 a2).1
      rw [h', row_eq] at this; linarith [rr_one col a]
    · exact h.ne h'

/-- **The leader looks.**  If no good view can come, it goes sideways or outwards, or stays. -/
theorem lead (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) :
    StopUp col x y' l i V ∧ (StopNo col x l i V → ((x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x) ∧ ((x l).1 = 0 → (y' l).2 = V)) := by
  obtain ⟨p, -, -, ⟨p1, p2, -, p4⟩, -⟩ := U.pins h7 i
  have fall : ∀ {a}, a ≠ l → StopFall col x y V a → StopFall col x y' V a := fun h F => by unfold StopFall at F ⊢; rw [hy _ h]; exact F
  have dn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y' V j := fun h1 h => by unfold Dn at h ⊢; rw [hy _ h1]; exact h
  have hyi := hy i U.il
  have mk : StopBnd x y' l V → Ldr col x y' l V → (rowOf col V i < (y i).2 ∨ ((x i).2 < V ∧ ((x l).1 = 0 → (y' l).2 = V)) ∨ StopCalled col x y' l V i) → StopUp col x y' l i V := fun B L K =>
    ⟨U.il, B, L, U.hx, by rw [hyi]; exact U.hy.imp_right fun ⟨h1, h2, a, a1, a2, F⟩ => ⟨h1, h2, a, a1, a2, fall a1 F⟩, by rw [hyi]; exact U.yi,
      by rw [hyi]; exact U.ot.imp (fun h j j1 j2 => dn j1 (h j j1 j2)) fun ⟨h, a, a1, a2, F, h'⟩ => ⟨h, a, a1, a2, fall a1 F, fun j j1 j2 j3 => dn j1 (h' j j1 j2 j3)⟩, by rw [hyi]; exact K⟩
  by_cases hz : y' l = x l
  · have hs : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    refine ⟨U.same hs, fun _ => ⟨fun h0 => by rw [hz]; exact Out.self h0, fun h0 => by rw [hz]; exact (U.ld.md h0).1⟩⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · exact (C.no_home hW p1 (.inr p4.2) U.b.xl.2 (fun _ hlt => (U.ld.dp hlt).1) h0 h1 h2 h3).elim
  · obtain ⟨B, L, o1, o2⟩ := stop_break C c2 U.b U.ld hW hyl hy hT K p1 p4
    refine ⟨mk B L (U.kp.imp_right fun h => h.imp (fun h => ⟨h.1, o2⟩) fun ⟨o0, _, dx, ca⟩ => ⟨o0, o1 o0, dx, ca⟩), fun _ => ⟨o1, o2⟩⟩
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨B, L, hG, q, t, hq, t0, t1, c1⟩ := stop_serve C U.b U.ld hy h0 hS hSd hz p1 p4 fun j hj h => by
      by_cases hji : j = i
      · rw [hji] at h; exact absurd h U.hx.ne'
      · exact (U.le hj hji).2
    refine ⟨mk B L (U.kp.imp_right fun h => h.imp (fun h => ⟨h.1, fun h' => absurd h' h0⟩) fun ⟨o0, _, dx, ca⟩ => ⟨o0, ?_, dx, ca⟩), fun N => (U.no_good N hG).elim⟩
    have r1 := (C.ray hq t0 t1 c1).1
    have ht : t = 1 := by
      rw [r1] at dx
      nlinarith
    have hs := ca (by rw [r1, ht]; norm_num)
    exact SevenOddAfterLast.ray_keeps C h0 hW hS hT hG U.il zero_lt_one le_rfl (by rw [onWay_one]; exact hs) U.hx.ne'
  have nP : ∀ M, ¬ Pat col x (fun j => j ≠ l) M := fun M hP => U.il (U.no_pat C h7 (g := l) (.inr rfl) (hP.mono fun j hj => hj.1)).symm
  obtain ⟨m1, -⟩ := U.ld.md h0
  have hG := (SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS).resolve_left fun ⟨M, hP⟩ => nP M hP
  rw [m1] at hG
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  obtain ⟨Ξ, hG', β, b0, b1, h⟩ := hSd.resolve_left fun ⟨M, hP, _⟩ => nP M hP
  obtain ⟨p₁, p₂, h1, h2, hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := gd_two (hG p₁ h1) (hG p₂ h2) (hG' p₁ h1) (hG' p₂ h2) hne
  rcases h with ⟨-, -, q, hq, h3⟩ | ⟨h1, -⟩ | ⟨-, h3⟩
  · obtain ⟨-, c1, d2, -⟩ := C.ray hq b0 b1 h3
    have c4 := (C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl).2.2.2.1
    have q2 : (y' l).1 = β * (signalFor col x 0 Ξ q).1 := by rw [h3]; unfold onWay; simp only; ring
    refine ⟨mk (U.b.near hy (by linarith) ⟨by linarith, d2⟩ (by rw [h0, zero_mul])) ⟨.inr (.inl ⟨q, hq, 0, β, le_rfl, zero_le_one, b0, b1, by rw [onWay_zero]; exact Prod.ext h0 m1, h3, fun h => absurd h zero_ne_one⟩),
      fun _ => ⟨by linarith, c1⟩, fun _ => ⟨m1, fun h => ?_⟩, U.ld.hi⟩ (U.kp.imp_right fun h => ?_), fun N => (U.no_good N hG).elim⟩
    · rw [h3, (mul_eq_zero.1 (q2.symm.trans h)).resolve_right c4, onWay_zero]
    · rcases h with h | h
      · exact (U.no_good (.inl h.1) hG).elim
      · exact absurd h0 h.1
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), Ξ) = x l := Prod.ext h0.symm m1.symm
    rw [h3, this]; exact mix_self _ _

omit C h7 in
theorem om (h : y l = x l) : Om x y l V := by
  by_cases h0 : (x l).1 = 0
  · exact .inr ⟨h0, (U.ld.md h0).2 (by rw [h]; exact h0)⟩
  · exact .inl ⟨h0, by rw [h]; exact Out.self h0⟩

/-- **One event while `i` is above its row**, and what it keeps. -/
theorem step (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (hne : y ≠ x) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (H : Ev col x y x' y' δ) : StopExit col x' y' l V ∨ (StopUp col x' y' l i V ∧ (∀ j, j ≠ l → j ≠ i → y j = x j → y' j = x' j) ∧ (StopNo col x l i V → StopNo col x' l i V) ∧
      (StopNo col x l i V → Om x y l V → Om x' y' l V) ∧ (StopNo col x l i V → Om x y l V → ((x l).1 ≠ 0 ∨ (y l).1 ≠ 0) → ((x' l).1 ≠ 0 ∨ (y' l).1 ≠ 0)) ∧ (Om x y l V → (x l).1 ≠ 0 → (x' l).1 ≠ 0) ∧
      ((x l).1 ≠ 0 → (∀ j, j ≠ l → y j = x j) → y' i = x' i)) := by
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · rcases U.move C c2 C' H with U' | h
    · right
      have side : Om x y' l V → (x l).1 ≠ 0 → (x' l).1 ≠ 0 ∧ Out (x' l) (y' l) (fun _ : Fin n => False) x' := fun O h0 => by
        obtain ⟨-, hO⟩ := O.resolve_right fun h => h0 h.1
        obtain ⟨β, b0, b1, hβ⟩ := id H l
        have hm := hO.move b0 b1
        rw [← hβ] at hm
        exact ⟨fun h' => by have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim⟩
      refine ⟨U', fun j _ _ h => by rw [H.fix h, h], fun h => ?_, fun _ O => ?_, fun _ O h => ?_, fun O h => (side O h).1, fun _ h => by rw [H.fix (h i U.il), h i U.il]⟩
      · refine h.imp (fun h => ?_) fun ⟨a, a1, a2, h⟩ => ⟨a, a1, a2, lt_of_le_of_lt (H.le le_rfl (U.le a1 a2).2) h⟩
        obtain ⟨β, b0, b1, hβ⟩ := H i
        have e2 : (x' i).2 = (x i).2 + β * ((y' i).2 - (x i).2) := by rw [hβ]; rfl
        have := U.hy.resolve_right fun h' => h.ne h'.1
        rcases b1.lt_or_eq with hb | hb
        · nlinarith [mul_nonneg b0 (sub_nonneg.2 this.le), mul_pos (sub_pos.2 hb) (sub_pos.2 h)]
        · rw [e2, hb]; linarith
      · by_cases h0 : (x l).1 = 0
        · have h2 := (O.resolve_left fun h => h.1 h0).2
          by_cases h0' : (x' l).1 = 0
          · exact .inr ⟨h0', h2⟩
          · obtain ⟨β, b0, b1, hβ⟩ := H l
            exact .inl ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 (h2.trans (U.ld.md h0).1.symm) (by rw [← hβ]; exact h0')⟩
        · exact .inl (side O h0)
      · by_cases h0 : (x l).1 = 0
        · exact .inr (h.resolve_left fun h => h h0)
        · exact .inl (side O h0).1
    · exact .inl (.inl h)
  by_cases hg : g = l
  · subst hg
    obtain ⟨U', hL⟩ := U.lead C h7 c2 hW hyg hy hT
    refine .inr ⟨U', fun j hj _ h => by rw [hy j hj, h], id, fun h _ => ?_, fun _ _ h => .inl ?_, fun _ h => h, fun _ h => by rw [hy i U.il, h i U.il]⟩
    · by_cases h0 : (x' g).1 = 0
      · exact .inr ⟨h0, (hL h).2 h0⟩
      · exact .inl ⟨h0, (hL h).1 h0⟩
    · rw [hyg] at h; exact h.elim id id
  have hyl := hy l (Ne.symm hg)
  by_cases hgi : g = i
  · subst hgi
    rcases U.foll_i C h7 c2 hW hyg hy (look_of hT) with ⟨U', h⟩ | ⟨p, q, h⟩
    · refine .inr ⟨U', fun j _ hj h => by rw [hy j hj, h], id, fun _ O => by unfold Om; rw [hyl]; exact O, fun _ _ => by rw [hyl]; exact id, fun _ h => h, fun h0 ha => ?_⟩
      rcases h with h | h | h
      · rw [h, hyg]
      · exact absurd h h0
      · exact absurd (funext fun j => by
          by_cases hj : j = l
          · rw [hj]; exact h
          · exact ha j hj) hne
    · exact .inl (.inr ⟨g, p, q, h⟩)
  · rcases U.foll_j C h7 c2 hW hg hgi hyg hy (look_of hT) with h | ⟨p, q, h⟩
    · exact .inr ⟨U.same h, fun j _ _ h' => by rw [h, h'], id, fun _ O => by rw [h]; exact O, fun _ _ => by rw [h]; exact id, fun _ h => h, fun _ ha => by rw [h, ha i U.il]⟩
    · exact .inl (.inr ⟨g, p, q, h⟩)

end StopUp

end last

section ends

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i a g p q : Fin w.1.n} {s t t₀ T : ℕ}
variable (hno : ¬ Soon r α c (v * α) s T) (G : SevenOddHeld.Going r α c v e l (fun j => j ≠ l) s T)
include G hno

/-- **A state within the bounds that is not over soon** is not at rest and is no complete break. -/
theorem stop_quiet (c2 : (palette w.1.col).card = 2) (hv : V ≤ v ∧ v ≤ V + 3 / 50) (h1 : s ≤ t) (h2 : t ≤ T) (B : StopBnd (plc r α c t) (tgt r α c t) l V) (hp : p ≠ l) (hd : Dn w.1.col (plc r α c t) (tgt r α c t) V p) :
    tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := by
  have hα := (G.stay s le_rfl).1
  have kk : ((palette w.1.col).card : ℝ) = 2 := by rw [c2]; norm_num
  have C := G.fix h1
  have hN : NearRow r α (v * α) t := SevenOddEnter.near_of_close (c := c) hα fun i => by
    change |(plc r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    rw [kk]
    have key : ∀ {z : ℝ}, V - 35 / 4 ≤ z ∧ z ≤ V → |z - v| ≤ 3 * 2 + 3 := fun h => abs_le.2 ⟨by linarith [h.1, hv.2], by linarith [h.2, hv.1]⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key B.xl, key B.yl⟩
    · have a1 := B.fx i hi
      have a3 := B.fy i hi
      exact ⟨key ⟨by linarith [a1.1], a1.2⟩, key ⟨by linarith [a3.1], a3.2⟩⟩
  exact ⟨fun h => hno ⟨t, h1, h2, .inr (SevenOddEnter.rests_of_units (c := c) C.ho hα h), hN⟩, fun h => hno ⟨t, h1, h2, .inl (.inr (.inl (B.settled C hp hd h))), hN⟩⟩

/-- **After the leader has left for ever the run ends within five epochs.** -/
theorem stop_gone_end (c2 : (palette w.1.col).card = 2) (hv : V ≤ v ∧ v ≤ V + 3 / 50) (E : StopGone w.1.col (plc r α c s) (tgt r α c s) l V g p q) (hE : r.EpochsBetween 5 s T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u2, e2, hE⟩ := epochs_add 1 (b := 3) hE
  obtain ⟨u3, e3, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u4, e4, e5⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have Q : ∀ {t}, s ≤ t → t ≤ T → StopGone w.1.col (plc r α c t) (tgt r α c t) l V g p q → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun h1 h2 E => stop_quiet hno G c2 hv h1 h2 E.b E.pl E.hp
  have at_ := persist (T := T) (P := fun t => StopGone w.1.col (plc r α c t) (tgt r α c t) l V g p q) E fun t h1 h2 E =>
    (E.step (G.fix h1) (G.fix (h1.trans (Nat.le_succ t))) c2 (Q h1 h2.le E).2 (ev_at G h1)).1
  have st := fun {t : ℕ} (h1 : s ≤ t) (h2 : t < T) => ((at_ t h1 h2.le).step (G.fix h1) (G.fix (h1.trans (Nat.le_succ t))) c2 (Q h1 h2.le (at_ t h1 h2.le)).2 (ev_at G h1)).2
  have F1 : ∀ j, j ≠ l → j ≠ g → ∀ t, u1 ≤ t → t ≤ T → tgt r α c t j = plc r α c t j := fun j hj hg t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
    exact persist (T := T) (P := fun t => tgt r α c t j = plc r α c t j) (idle_at G p1 p3) (fun t h1 h2 h => (st (by omega) h2).1 j hj h fun h => absurd h hg) t (by omega) t2
  obtain ⟨p2, a1, a2, a3⟩ := looks_in e2 g
  have F2 := persist (T := T) (P := fun t => 1 / 9 < rad V (tgt r α c t l))
    ((at_ p2 (by omega) (by omega)).far (G.fix (by omega)) (.inl fun h => rest_all (Q (by omega) (by omega) (at_ p2 (by omega) (by omega))).1 (fun j hj => by
      by_cases hg : j = g
      · rw [hg]; exact idle_at G (by omega) a3
      · exact F1 j hj hg p2 a1 (by omega)) h)) fun t h1 h2 h => (st (by omega) h2).2.1 h
  obtain ⟨p3, b1, b2, b3⟩ := looks_in e3 l
  have F3 := persist (T := T) (P := fun t => 1 / 9 < rad V (plc r α c t l)) (by have := F2 p3 (by omega) (by omega); rwa [idle_at G (by omega) b3] at this) fun t h1 h2 h => (st (by omega) h2).2.2 h
  obtain ⟨p4, d1, d2, d3⟩ := looks_in e4 g
  have F4 := persist (T := T) (P := fun t => tgt r α c t g = plc r α c t g) (idle_at G (by omega) d3) fun t h1 h2 h => (st (by omega) h2).1 g E.gl h fun _ => F3 t (by omega) h2.le
  obtain ⟨p5, f1, f2, f3⟩ := looks_in e5 l
  refine rest_all (Q (by omega) (by omega) (at_ p5 (by omega) (by omega))).1 (fun j hj => ?_) (idle_at G (by omega) f3)
  by_cases hg : j = g
  · rw [hg]; exact F4 p5 (by omega) (by omega)
  · exact F1 j hj hg p5 (by omega) (by omega)

end ends

section seven

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a : Fin n} {ρ V δ M : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **If two followers have the colour of the leader, then any five followers have two ranks.** -/
theorem stopped_two {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} (C : Fix col x y e l) (H : ∃ a b, a ≠ b ∧ a ≠ l ∧ b ≠ l ∧ col a = col l ∧ col b = col l) (i : Fin n) :
    ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr col p ≠ rr col g := by
  obtain ⟨a, b, ab, al, bl, ca, cb⟩ := H
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, p ≠ l ∧ p ≠ i ∧ col p = col l := by
    by_cases h : a = i
    · exact ⟨b, bl, fun h' => ab (h.trans h'.symm), cb⟩
    · exact ⟨a, al, h, ca⟩
  obtain ⟨g₀, hg⟩ : ∃ g, col g ≠ col l := by
    obtain ⟨u, v, h⟩ := C.h2
    by_cases hu : col u = col l
    · exact ⟨v, fun hv => h (hu.trans hv.symm)⟩
    · exact ⟨u, hu⟩
  obtain ⟨g₁, g1, g2⟩ := C.tw g₀
  obtain ⟨g, q1, q2⟩ : ∃ g, g ≠ i ∧ col g ≠ col l := by
    by_cases h : g₀ = i
    · exact ⟨g₁, fun h' => g1 (h'.trans h.symm), by rw [g2]; exact hg⟩
    · exact ⟨g₀, h, hg⟩
  exact ⟨p, g, p1, p2, fun h => q2 (by rw [h]), q1, fun h => q2 ((SevenSpanMid.rr_col h).symm.trans p3)⟩

/-- **What the level of a pattern needs** when `i` is the missing follower: two of the others have different ranks, or the target of one of them is not an old one. -/
def StopTwo {n m : ℕ} (col : Fin n → Fin m) (y : Fin n → ℝ × ℝ) (l i : Fin n) (ρ : ℝ) : Prop :=
  (∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr col p ≠ rr col g) ∨ ∃ j, j ≠ l ∧ j ≠ i ∧ (y j).2 < ρ - 1 / 10

/-- **The state that is left**: the leader is on the middle column, `i` is the only follower of its colour, and the others have old targets, at `ρ - 1/10` or higher. -/
def StopLevel {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l i : Fin n) (ρ : ℝ) : Prop :=
  (x l).1 = 0 ∧ i ≠ l ∧ col i = col l ∧ ∀ j, j ≠ l → j ≠ i → col j ≠ col l ∧ ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ ρ

/-- **Without `StopTwo` the state is `StopLevel`.** -/
theorem stopped_level (T : ¬ StopTwo col y l i ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (h0 : (x l).1 = 0) : StopLevel col x y l i ρ := by
  unfold StopTwo at T
  push Not at T
  obtain ⟨T1, T2⟩ := T
  have same : ∀ p g, p ≠ l → p ≠ i → g ≠ l → g ≠ i → col p = col g := fun p g p1 p2 g1 g2 => SevenSpanMid.rr_col (T1 p g p1 p2 g1 g2)
  obtain ⟨u, v, huv⟩ := C.h2
  have il : i ≠ l := fun h => by
    obtain ⟨a, a1, a2⟩ := C.tw l
    have all : ∀ j, col j = col l := fun j => by
      by_cases hj : j = l
      · rw [hj]
      · exact (same j a hj (h ▸ hj) a1 (h ▸ a1)).trans a2
    exact huv ((all u).trans (all v).symm)
  have no : ∀ j, j ≠ l → j ≠ i → col j ≠ col l := fun j j1 j2 hj => by
    have all' : ∀ g, g ≠ i → col g = col l := fun g hg => by
      by_cases h : g = l
      · rw [h]
      · exact (same g j h hg j1 j2).trans hj
    obtain ⟨a, a1, a2⟩ := C.tw i
    have all : ∀ g, col g = col l := fun g => by
      by_cases h : g = i
      · rw [h, ← a2]; exact all' a a1
      · exact all' g h
    exact huv ((all u).trans (all v).symm)
  have hi : col i = col l := by
    obtain ⟨a, a1, a2⟩ := C.tw l
    by_cases h : a = i
    · rw [← h]; exact a2
    · exact absurd a2 (no a a1 h)
  exact ⟨h0, il, hi, fun j j1 j2 => ⟨no j j1 j2, T2 j j1 j2, (I.fo j j1).2.1, (I.fo j j1).2.2.trans (I.top C)⟩⟩

/-- **At a `LastPhase` under `StopTwo`** (`T`) no call is pending, some pattern follower that is not paid rests on its row for `V`, and so does each of them whose target is not an old one because it is in the pattern.  For `n ≥ 5`. -/
theorem stopped_low (T : StopTwo col y l i ρ) (I : StopAcc col x y e l ρ V P q k) (S : Sid col x y l ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    q = l ∧ ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
    · exact h
    · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  -- some pattern follower rests on its row
  have key : ∃ j, j ≠ l ∧ j ≠ i ∧ j ∉ P ∧ (y j).2 < ρ - 1 / 10 := by
    by_contra hc
    push Not at hc
    obtain ⟨j₁, a1, a2, -, a4⟩ := I.pin C c2 i
    have hM : ρ + 9 / 10 ≤ M := by linarith [hc j₁ a1 a2 a4, (I.fo j₁ a1).2.1, (hP.1 j₁ ⟨a1, a2⟩).2, hr j₁]
    have up : ∀ j, j ≠ l → j ≠ i → rowOf col ρ j < (x j).2 := fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).1]
    have high : ∀ j, j ≠ l → j ≠ i → ρ - 1 / 10 ≤ (y j).2 := fun j j1 j2 => by
      by_contra hlow
      obtain ⟨s1, s2⟩ := S j j1 (not_le.1 hlow) (up j j1 j2)
      by_cases h1 : |(x j).1| = 1
      · have := (s2 h1).1; rw [h0, zero_mul] at this; exact lt_irrefl _ this
      have h1 : 1 < |(x j).1| := lt_of_le_of_ne (SevenOddLarge.one_of C j1) (Ne.symm h1)
      obtain ⟨a, b, a1, b1, ab, a2, b2⟩ := SevenOddLarge.beside C
      have near : ∀ c, c ≠ l → |(x c).1| = 1 → c = i := fun c hl hc => by
        by_contra hne
        exact absurd (s1 c hl (by rw [hc]; exact h1)) (not_le.2 (up c hl hne))
      exact ab ((near a a1 a2).trans (near b b1 b2).symm)
    have same : ∀ j g, j ≠ l → j ≠ i → g ≠ l → g ≠ i → rr col j = rr col g := fun j g j1 j2 g1 g2 => by
      have a1 := hP.1 j ⟨j1, j2⟩
      have a2 := hP.1 g ⟨g1, g2⟩
      have a3 := high j j1 j2
      have a4 := high g g1 g2
      have a5 := I.fo j j1
      have a6 := I.fo g g1
      by_contra hne
      rcases SevenOddSeveral.rank_gap hne with h | h <;> linarith
    rcases T with ⟨p, g, p1, p2, g1, g2, hne⟩ | ⟨j, j1, j2, j3⟩
    · exact hne (same p g p1 p2 g1 g2)
    · exact absurd (high j j1 j2) (not_le.2 j3)
  obtain ⟨j₀, a1, a2, a3, a4⟩ := key
  have d0 := (I.gd j₀ a1 (by rw [ql]; exact a1) a3).resolve_left (not_le.2 a4)
  have b0 := hP.1 j₀ ⟨a1, a2⟩
  have b1 := d0.2
  rw [row_eq] at b1
  have all : ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j := fun j j1 j2 j3 => (I.gd j j1 (by rw [ql]; exact j1) j3).resolve_left fun h => by
    linarith [(I.fo j j1).2.1, (hP.1 j ⟨j1, j2⟩).2, hr j]
  exact ⟨ql, all⟩

/-- **At a `LastPhase` the level is known under `StopTwo`** (`T`).  `SevenOddAfterLast.last_rows` for two colours, where `T` does not follow from the number of the colours: no call is pending, the pattern is under
`V - 1/2`, and every pattern follower that is not paid rests on its row for `V`. -/
theorem stopped_rows (T : StopTwo col y l i ρ) (I : StopAcc col x y e l ρ V P q k) (S : Sid col x y l ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h7 : 7 ≤ n) (h9 : n ≤ 9) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    q = l ∧ M = V - 1 / 2 ∧ ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j := by
  obtain ⟨ql, all⟩ := stopped_low T I S C c2 h0 hP
  refine ⟨ql, ?_, all⟩
  by_contra hM
  have hS : 2 < ((Finset.univ \ (insert l (insert i P))) : Finset (Fin n)).card := by
    have h1 := Finset.le_card_sdiff (insert l (insert i P)) (Finset.univ : Finset (Fin n))
    have h2 := Finset.card_insert_le l (insert i P)
    have h3 := Finset.card_insert_le i P
    have h4 := I.nr h9
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 hS
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at ha hb hc
  have off : ∀ j, j ≠ l ∧ j ≠ i ∧ j ∉ P → (x j).2 ≠ M - rr col j := fun j hj h => hM (by
    have := (all j hj.1 hj.2.1 hj.2.2).2
    rw [row_eq] at this; linarith)
  have eab := hP.2 a b ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ (off a ha) (off b hb)
  have eac := hP.2 a c ⟨ha.1, ha.2.1⟩ ⟨hc.1, hc.2.1⟩ (off a ha) (off c hc)
  have col_ne : ∀ {f g}, f ≠ l → g ≠ l → f ≠ g → (x f).1 ≠ (x g).1 := fun {f g} h1 h2 h h' => h (same_col C.hc (C.inn h1) (C.inn h2) h')
  have p1 := (abs_eq_abs.1 eab).resolve_left (col_ne ha.1 hb.1 ab)
  have p2 := (abs_eq_abs.1 eac).resolve_left (col_ne ha.1 hc.1 ac)
  exact col_ne hb.1 hc.1 bc (by linarith)

/-- **The bounds and the leader** at a time when it is on the middle column, no call is pending and some follower that is not paid rests on its row for `V`. -/
theorem stopped_base {j₀ : Fin n} (ql : q = l) (a1 : j₀ ≠ l) (a4 : j₀ ∉ P) (d0 : Dn col x y V j₀) (I : StopAcc col x y e l ρ V P q k) (D : Md x y l ρ V P) (C : Fix col x y e l) (h0 : (x l).1 = 0) :
    ((x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)) ∧ V - 1 / 3 ≤ (y l).2 ∧ (Rd col x y l V ∧ (y l).2 ≤ V) ∧ StopBnd x y l V ∧ Ldr col x y l V := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  have low0 : (y j₀).2 < ρ - 1 / 10 := by
    have := d0.2
    rw [d0.1, this, row_eq]; linarith [hr j₀]
  have hm := (D h0).resolve_right fun h => absurd (h j₀ a1 a4) (not_le.2 low0)
  have hyl := ((I.hh (by rw [h0, abs_zero]; norm_num)).resolve_right fun h => absurd (h j₀ a1 (by rw [ql]; exact a1) a4) (not_le.2 low0)).2
  have rd : Rd col x y l V ∧ (y l).2 ≤ V := by
    rcases I.ld with ⟨-, h | ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, -⟩ | h | h⟩ | ⟨h, -⟩
    · exact absurd h0 h.1
    · refine ⟨.inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, fun h => ?_⟩), (C.ray hg t0' t1' b2).2.2.1⟩
      rw [h, onWay_one] at b1
      exact absurd h0 (C.facts (p := x l) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) b1).2.2.2.1
    · exact ⟨.inr (.inr h), h.2.1.trans hm.1.le⟩
    · have h3 := h.2.2.1
      rw [h0, abs_zero] at h3
      have h4 : (y l).1 = 0 := abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))
      exact ⟨.inr (.inr ⟨h0, by rw [hm.2 h4, hm.1], .inl h4⟩), (hm.2 h4).le⟩
    · exact absurd ql h
  have B : StopBnd x y l V := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [hm.1]; constructor <;> linarith, ⟨by linarith, rd.2⟩, by rw [h0, zero_mul], fun _ => .inl ⟨by rw [hm.1]; linarith, by linarith⟩⟩ <;>
    · obtain ⟨b1, b2, b3⟩ := I.fo j hj
      constructor <;> linarith
  have L : Ldr col x y l V := ⟨rd.1, fun _ => ⟨by rw [hm.1]; linarith, hyl⟩, fun _ => hm, fun h => absurd h0 h⟩
  exact ⟨hm, hyl, rd, B, L⟩

/-- **One of three states**, if the followers but `i` are not above their rows and those that are not paid rest there: nobody is above its row (`StopLow`), or `i` is (`StopUp`), or `i` rests on the level and all others rest on their rows
(`SevenOddHeld.In`).  For `n ≥ 5`. -/
theorem stopped_state (ql : q = l) (hrow : ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j) (xrow : ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ rowOf col V j) (I : StopAcc col x y e l ρ V P q k) (S : Sid col x y l ρ)
    (D : Md x y l ρ V P) (Y : StopRy x y l ρ V) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : n ≤ 9) (h0 : (x l).1 = 0) :
    (∃ a, StopLow col x y l V a) ∨ StopUp col x y l i V ∨ SevenOddHeld.In col x y l V (fun j => j ≠ l) := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  obtain ⟨j₀, a1, a2, -, a4⟩ := I.pin C c2 i
  have d0 := hrow j₀ a1 a2 a4
  have low0 : (y j₀).2 < ρ - 1 / 10 := by
    have := d0.2
    rw [d0.1, this, row_eq]; linarith [hr j₀]
  obtain ⟨hm, hyl, rd, B, L⟩ := stopped_base ql a1 a4 d0 I D C h0
  have dn : ∀ j, j ≠ l → (x j).2 ≤ rowOf col V j → rowOf col V j ≤ (y j).2 → Dn col x y V j := fun j j1 g1 g2 =>
    ⟨Prod.ext (C.yx j1) (le_antisymm (I.fo j j1).2.1 (g1.trans g2)), le_antisymm g1 (g2.trans (I.fo j j1).2.1)⟩
  have low : ∀ j, j ≠ l → (x j).2 ≤ rowOf col V j → (y j).2 < ρ - 1 / 10 := fun j j1 h => by
    rw [row_eq] at h; linarith [hr j, (I.fo j j1).2.1]
  -- a follower that is not above its row rests on it, or it still falls
  have two : ∀ j, j ≠ l → (x j).2 ≤ rowOf col V j → Dn col x y V j ∨ StopFall col x y V j := fun j j1 h => by
    obtain ⟨f1, f2, -⟩ := I.fo j j1
    rcases SevenOddFresh.two_or c2 j with rj | rj
    · by_cases hy : rowOf col V j ≤ (y j).2
      · exact .inl (dn j j1 h hy)
      · rw [row_eq, rj] at h hy; push_cast at h hy
        exact .inr ⟨rj, ⟨f1, by linarith [not_le.1 hy]⟩, f2, by linarith⟩
    · exact .inl (dn j j1 h (by rw [row_eq, rj]; push_cast; linarith))
  have unpaid : ∀ j, j ≠ l → j ∉ P → (x j).2 ≤ rowOf col V j → Dn col x y V j := fun j j1 j2 h =>
    (I.gd j j1 (by rw [ql]; exact j1) j2).resolve_left (not_le.2 (low j j1 h))
  by_cases hi : i = l ∨ (x i).2 ≤ rowOf col V i
  · left
    have all : ∀ j, j ≠ l → (x j).2 ≤ rowOf col V j := fun j j1 => by
      by_cases hj : j = i
      · rw [hj] at j1 ⊢; exact hi.resolve_left j1
      · exact xrow j j1 hj
    have sd : (x l).1 = 0 → (y l).2 = V := fun h => (Y h).resolve_right fun ⟨g, g1, g2⟩ => absurd g2 (not_le.2 (low g g1 (all g g1)))
    rcases I.one C c2 h9 with h | ⟨p, p1, -, h⟩
    · exact stop_rows C c2 B L (fun j j1 => unpaid j j1 (by rw [h]; simp) (all j j1)) sd
    have oth : ∀ j, j ≠ l → j ≠ p → Dn col x y V j := fun j j1 j2 => unpaid j j1 (by rw [h, Finset.mem_singleton]; exact j2) (all j j1)
    rcases two p p1 (all p p1) with h | F
    · refine stop_rows C c2 B L (fun j j1 => ?_) sd
      by_cases hj : j = p
      · rw [hj]; exact h
      · exact oth j j1 hj
    · exact ⟨p, B, L, p1, F.1, ⟨F.2.1.1, F.2.2⟩, oth, sd⟩
  right
  push Not at hi
  obtain ⟨il, hx⟩ := hi
  obtain ⟨f1, f2, f3⟩ := I.fo i il
  have hxi : rowOf col V i < V := by rw [row_eq]; linarith [hr i]
  have oth : (∀ j, j ≠ l → j ≠ i → Dn col x y V j) ∨ (ρ - 1 / 10 ≤ (y i).2 ∧ ∃ a, a ≠ l ∧ a ≠ i ∧ StopFall col x y V a ∧ ∀ j, j ≠ l → j ≠ i → j ≠ a → Dn col x y V j) := by
    rcases I.one C c2 h9 with h | ⟨p, p1, -, h⟩
    · exact .inl fun j j1 j2 => unpaid j j1 (by rw [h]; simp) (xrow j j1 j2)
    have o : ∀ j, j ≠ l → j ≠ i → j ≠ p → Dn col x y V j := fun j j1 j2 j3 => unpaid j j1 (by rw [h, Finset.mem_singleton]; exact j3) (xrow j j1 j2)
    by_cases hpi : p = i
    · exact .inl fun j j1 j2 => o j j1 j2 (by rw [hpi]; exact j2)
    rcases two p p1 (xrow p p1 hpi) with d | F
    · left
      intro j j1 j2
      by_cases hj : j = p
      · rw [hj]; exact d
      · exact o j j1 j2 hj
    · exact .inr ⟨(I.gd i il (by rw [ql]; exact il) (by rw [h, Finset.mem_singleton]; exact Ne.symm hpi)).resolve_right fun d => hx.ne' d.2, p, p1, hpi, F, o⟩
  have kp : rowOf col V i < (y i).2 ∨ ((x i).2 < V ∧ ((x l).1 = 0 → (y l).2 = V)) := by
    by_cases hy : rowOf col V i < (y i).2
    · exact .inl hy
    right
    have hlow : (y i).2 < ρ - 1 / 10 := by rw [row_eq] at hy; linarith [hr i, not_lt.1 hy]
    have hd := oth.resolve_right fun h => absurd h.1 (not_le.2 hlow)
    refine ⟨?_, fun h => (Y h).resolve_right fun ⟨g, g1, g2⟩ => ?_⟩
    · by_contra hV
      have hiP : i ∈ P := by_contra fun h => (I.gd i il (by rw [ql]; exact il) h).elim (not_le.2 hlow) fun d => hx.ne' d.2
      have hN : StopNear e i := by
        rcases I.one C c2 h9 with h | ⟨p, -, hN, h⟩
        · rw [h] at hiP; simp at hiP
        · rw [h, Finset.mem_singleton] at hiP; rw [hiP]; exact hN
      have hu : |(x i).1| = 1 := (stop_near_iff C il).1 hN
      have := ((S i il hlow (by rw [row_eq]; linarith [not_lt.1 hV, hr i])).2 hu).1
      rw [h0, zero_mul] at this; exact lt_irrefl _ this
    · by_cases hg : g = i
      · rw [hg] at g2; linarith
      · exact absurd g2 (not_le.2 (low g g1 (xrow g g1 hg)))
  by_cases hV : (y i).2 < V
  · exact .inl ⟨il, B, L, hx, .inl hV, f1, oth.imp_right fun ⟨h, h'⟩ => ⟨by rw [row_eq]; linarith [hr i], h'⟩, kp.imp_right .inl⟩
  have yV : (y i).2 = V := le_antisymm (f2.trans f3) (not_lt.1 hV)
  have xV : (x i).2 = V := le_antisymm f3 (by linarith)
  rcases oth with hd | ⟨h, h'⟩
  swap
  · refine .inl ⟨il, B, L, hx, .inr ⟨xV, yV, ?_⟩, f1, .inr ⟨by rw [yV]; exact hxi.le, h'⟩, kp.imp_right .inl⟩
    obtain ⟨a, b1, b2, F, -⟩ := h'
    exact ⟨a, b1, b2, F⟩
  right
  have kk : ((palette col).card : ℝ) = 2 := by rw [c2]; norm_num
  have a0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  have yi : y i = x i := Prod.ext (C.yx il) (yV.trans xV.symm)
  have dl := dn_low d0
  refine ⟨⟨fun j hj => ?_, ?_, ?_, B.sd, fun h => absurd h (not_le.2 a0), fun h => ?_⟩, fun j hj => ?_, fun j hj => .inl ?_, fun _ _ => ⟨by linarith [hm.1], hyl⟩, .inr ?_, fun _ => .inr ⟨i, il, by linarith⟩⟩
  · obtain ⟨f1, f2, f3⟩ := I.fo j hj
    rw [kk]; exact ⟨by linarith, f2, f3⟩
  · rw [kk, hm.1]; constructor <;> linarith
  · rw [kk]; exact ⟨by linarith, rd.2⟩
  · rcases rd.1 with h | ⟨g, hg, t, t', -, -, t0', t1', -, b2, -⟩ | ⟨-, -, h | h⟩
    · exact absurd h0 h.1
    · exact .inl (by linarith [(C.ray hg t0' t1' b2).2.2.2])
    · exact .inl (by rw [h, abs_zero]; norm_num)
    · exact .inr (.inl ⟨h, j₀, a1, by rw [hm.1]; linarith⟩)
  · by_cases hj' : j = i
    · rw [hj']; exact .inl (by linarith)
    · exact .inr (.inl (hd j hj hj'))
  · by_cases hj' : j = i
    · rw [hj']; exact ⟨yi, .inl xV⟩
    · exact ⟨(hd j hj hj').1, .inr (hd j hj hj').2⟩
  · rcases rd.1 with h | ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, -⟩ | ⟨-, -, h⟩
    · exact absurd h0 h.1
    · refine .inl ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, fun h => ?_⟩
      rw [h, onWay_one] at b1
      exact absurd h0 (C.facts (p := x l) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) b1).2.2.2.1
    · exact .inr ⟨h0, h⟩

/-- **At the first `LastPhase`, under `StopTwo`, the run is in one of three states**: nobody is above its row (`StopLow`), or `i` is above its row (`StopUp`), or `i` rests on the level and all others rest on their rows (`SevenOddHeld.In`). -/
theorem stopped_final (T : StopTwo col y l i ρ) (I : StopAcc col x y e l ρ V P q k) (S : Sid col x y l ρ) (D : Md x y l ρ V P) (Y : StopRy x y l ρ V) (C : Fix col x y e l)
    (c2 : (palette col).card = 2) (h7 : 7 ≤ n) (h9 : n ≤ 9) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    (∃ a, StopLow col x y l V a) ∨ StopUp col x y l i V ∨ SevenOddHeld.In col x y l V (fun j => j ≠ l) := by
  obtain ⟨ql, hM, hrow⟩ := stopped_rows T I S C c2 h7 h9 h0 hP
  exact stopped_state ql hrow (fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).2]) I S D Y C c2 h9 h0

end seven

section ends

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i a : Fin w.1.n} {s t t₀ t₁ T : ℕ}

section go

variable (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T)
include hno G

/-- **Nobody above its row**: the end, within two epochs and the time of `SevenOddLeft.closed`. -/
theorem stop_low_end (h5 : 5 ≤ w.1.n) (c2 : (palette w.1.col).card = 2) (S : StopLow w.1.col (plc r α c s) (tgt r α c s) l V a) (hE : r.EpochsBetween (2 + SevenOddEqual.time w.1.n (δ / α)) s T) : False := by
  obtain ⟨u2, hE, eX⟩ := epochs_add 2 hE
  obtain ⟨u1, e1, e2⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le eX
  have hv : V ≤ V ∧ V ≤ V + 3 / 50 := ⟨le_rfl, by linarith⟩
  obtain ⟨p, -, -, ⟨p1, p2, -⟩, -⟩ := stop_pair h5 l a a
  have off : ∀ {t}, s ≤ t → t ≤ u2 → StopLow w.1.col (plc r α c t) (tgt r α c t) l V a → (plc r α c t l).1 ≠ 0 := fun {t} t1 t2 S h0 => by
    have H : SevenOddLeft.Closed r α c l t := .inr (.inr ((S.closed c2 h0).imp (fun h => ⟨V, h⟩) fun h => ⟨V, a, h⟩))
    obtain ⟨Y, h⟩ := SevenOddLeft.closed G.pos G.adm G.odd G.n5 G.two c2 (G.stay t t1).framed (G.fix t1).hl H (epochs_earlier t2 eX)
    exact not_soon (hno Y) t1 h
  have Q : ∀ {t}, s ≤ t → t ≤ T → StopLow w.1.col (plc r α c t) (tgt r α c t) l V a → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h1 h2 S =>
    stop_quiet (hno _) G c2 hv h1 h2 S.b p1 (S.dn p p1 p2)
  have nx : ∀ {t}, s ≤ t → t < u2 → StopLow w.1.col (plc r α c t) (tgt r α c t) l V a → _ := fun {t} h1 h2 S =>
    (S.step (G.fix h1) c2 h5 (G.fix (h1.trans (Nat.le_succ t))) (Q h1 (by omega) S).2 (off h1 h2.le S) (ev_at G h1)).resolve_right fun ⟨g, p, q, X⟩ =>
      stop_gone_end (not_soon (hno _) (by omega)) (later G (by omega)) c2 hv X (epochs_fewer (epochs_earlier h2 eX) (by unfold SevenOddEqual.time; omega))
  have at_ := persist (T := u2) (P := fun t => StopLow w.1.col (plc r α c t) (tgt r α c t) l V a) S fun t h1 h2 S => (nx h1 h2 S).1
  have F1 : ∀ j, j ≠ l → ∀ t, u1 ≤ t → t ≤ u2 → tgt r α c t j = plc r α c t j := fun j hj t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
    exact persist (T := u2) (P := fun t => tgt r α c t j = plc r α c t j) (idle_at G p1 p3) (fun t h1 h2 h => (nx (by omega) h2 (at_ t (by omega) h2.le)).2 j hj h) t (by omega) t2
  obtain ⟨p, g1, g2, g3⟩ := looks_in e2 l
  exact rest_all (Q (by omega) (by omega) (at_ p (by omega) (by omega))).1 (fun j hj => F1 j hj p g1 g2.le) (idle_at G (by omega) g3)

/-- **From every way out the run ends.** -/
theorem stop_exit_end (h5 : 5 ≤ w.1.n) (c2 : (palette w.1.col).card = 2) (X : StopExit w.1.col (plc r α c s) (tgt r α c s) l V) (hE : r.EpochsBetween (2 + SevenOddEqual.time w.1.n (δ / α)) s T) : False := by
  rcases X with ⟨a, S⟩ | ⟨g, p, q, E⟩
  · exact stop_low_end hno G h5 c2 S hE
  · exact stop_gone_end (hno _) G c2 ⟨le_rfl, by linarith⟩ E (epochs_fewer hE (by unfold SevenOddEqual.time; omega))

/-- **A follower above its row**: the end, within nine epochs and the time of `SevenOddLeft.closed`. -/
theorem stop_up_end (h7 : StopSize w.1.col (plc r α c s) (tgt r α c s) l i V) (c2 : (palette w.1.col).card = 2) (U : StopUp w.1.col (plc r α c s) (tgt r α c s) l i V) (hE : r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) s T) : False := by
  obtain ⟨u7, hE, eX⟩ := epochs_add 7 hE
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 6) hE
  obtain ⟨v1, e1', hE⟩ := epochs_add 1 (b := 5) hE
  obtain ⟨u2, e2, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u3, e3, hE⟩ := epochs_add 1 (b := 3) hE
  obtain ⟨u4, e4, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u5, e5, e6⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l1' := epochs_le e1'
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have l6 := epochs_le e6
  have l7 := epochs_le eX
  have Q : ∀ {t}, s ≤ t → t ≤ T → StopUp w.1.col (plc r α c t) (tgt r α c t) l i V → StopSize w.1.col (plc r α c t) (tgt r α c t) l i V → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h1 h2 U h7 => by
    obtain ⟨p, -, -, ⟨q1, -, -, q4⟩, -⟩ := U.pins h7 l
    exact stop_quiet (hno _) G c2 ⟨le_rfl, by linarith⟩ h1 h2 U.b q1 q4
  have nx : ∀ {t}, s ≤ t → t < u7 → StopUp w.1.col (plc r α c t) (tgt r α c t) l i V → StopSize w.1.col (plc r α c t) (tgt r α c t) l i V → _ := fun {t} h1 h2 U h7 =>
    (U.step (G.fix h1) h7 (G.fix (h1.trans (Nat.le_succ t))) c2 (Q h1 (by omega) U h7).1 (Q h1 (by omega) U h7).2 (ev_at G h1)).resolve_left fun X =>
      stop_exit_end (fun Y => not_soon (hno Y) (by omega)) (later G (by omega)) G.n5 c2 X (epochs_earlier h2 eX)
  have both := persist (T := u7) (P := fun t => StopUp w.1.col (plc r α c t) (tgt r α c t) l i V ∧ StopSize w.1.col (plc r α c t) (tgt r α c t) l i V) ⟨U, h7⟩ fun t h1 h2 U =>
    ⟨(nx h1 h2 U.1 U.2).1, U.2.next (ev_at G h1) (nx h1 h2 U.1 U.2).2.1⟩
  have at_ := fun (t : ℕ) (h1 : s ≤ t) (h2 : t ≤ u7) => (both t h1 h2).1
  have sz := fun (t : ℕ) (h1 : s ≤ t) (h2 : t ≤ u7) => (both t h1 h2).2
  have st := fun {t : ℕ} (h1 : s ≤ t) (h2 : t < u7) => (nx h1 h2 (at_ t h1 h2.le) (sz t h1 h2.le)).2
  -- the first epoch: the other followers stop
  have F1 : ∀ j, j ≠ l → j ≠ i → ∀ t, u1 ≤ t → t ≤ u7 → tgt r α c t j = plc r α c t j := fun j hj hi t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
    exact persist (T := u7) (P := fun t => tgt r α c t j = plc r α c t j) (idle_at G p1 p3) (fun t h1 h2 h => (st (by omega) h2).1 j hj hi h) t (by omega) t2
  -- the second: no good view can come any more
  have F2 : ∀ t, v1 ≤ t → t ≤ u7 → StopNo w.1.col (plc r α c t) l i V := fun t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := looks_in e1' i
    refine persist (p := p) (T := u7) (P := fun t => StopNo w.1.col (plc r α c t) l i V) ?_ (fun t h1 h2 h => (st (by omega) h2).2.1 h) t (by omega) t2
    show StopNo w.1.col (plc r α c p) l i V
    rcases (at_ p (by omega) (by omega)).hy with h | ⟨-, -, a, a1, a2, F⟩
    · exact .inl (by rw [← idle_at G (by omega) p3]; exact h)
    · refine .inr ⟨a, a1, a2, ?_⟩
      rw [← F1 a a1 a2 p p1 (by omega), row_eq, F.1]; push_cast; linarith [F.2.1.2]
  -- the third: the leader goes sideways or outwards
  obtain ⟨p2, a1, a2, a3⟩ := looks_in e2 l
  have F3 := persist (T := u7) (P := fun t => Om (plc r α c t) (tgt r α c t) l V) ((at_ p2 (by omega) (by omega)).om (idle_at G (by omega) a3)) fun t h1 h2 h =>
    (st (by omega) h2).2.2.1 (F2 t (by omega) h2.le) h
  -- the fourth: it moves, for `i` rests
  obtain ⟨p3, b1, b2, b3⟩ := looks_in e3 i
  have all : ∀ {t}, u1 ≤ t → t ≤ u7 → tgt r α c t i = plc r α c t i → ∀ j, j ≠ l → tgt r α c t j = plc r α c t j := fun {t} t1 t2 h j hj => by
    by_cases hi : j = i
    · rw [hi]; exact h
    · exact F1 j hj hi t t1 t2
  have mv : ∀ {t}, u1 ≤ t → t ≤ u7 → tgt r α c t i = plc r α c t i → tgt r α c t l ≠ plc r α c t l := fun {t} t1 t2 h h' =>
    rest_all (Q (by omega) (by omega) (at_ t (by omega) t2) (sz t (by omega) t2)).1 (all t1 t2 h) h'
  have F4 := persist (T := u7) (P := fun t => (plc r α c t l).1 ≠ 0 ∨ (tgt r α c t l).1 ≠ 0) (by
    by_contra h
    push Not at h
    have h1 := (F3 p3 (by omega) (by omega)).resolve_left fun h' => h'.1 h.1
    exact mv (by omega) (by omega) (idle_at G (by omega) b3) (Prod.ext (h.2.trans h.1.symm) (h1.2.trans ((at_ p3 (by omega) (by omega)).ld.md h.1).1.symm))) fun t h1 h2 h =>
      (st (by omega) h2).2.2.2.1 (F2 t (by omega) h2.le) (F3 t (by omega) h2.le) h
  -- the fifth: it is off the middle column
  obtain ⟨p4, d1, d2, d3⟩ := looks_in e4 l
  have F5 := persist (T := u7) (P := fun t => (plc r α c t l).1 ≠ 0) (by have := F4 p4 (by omega) (by omega); rw [idle_at G (by omega) d3] at this; exact this.elim id id) fun t h1 h2 h =>
    (st (by omega) h2).2.2.2.2.1 (F3 t (by omega) h2.le) h
  -- the sixth: `i` stops
  obtain ⟨p5, f1, f2, f3⟩ := looks_in e5 i
  have F6 := persist (T := u7) (P := fun t => tgt r α c t i = plc r α c t i) (idle_at G (by omega) f3) fun t h1 h2 h =>
    (st (by omega) h2).2.2.2.2.2 (F5 t (by omega) h2.le) (all (by omega) h2.le h)
  -- the seventh: all rest
  obtain ⟨p6, g1, g2, g3⟩ := looks_in e6 l
  exact mv (by omega) (by omega) (F6 p6 (by omega) (by omega)) (idle_at G (by omega) g3)

end go

/-- The number of epochs, for the least step `d` in grid units: until the final phase, and from there to the end. -/
def stoppedTime (n : ℕ) (d : ℝ) : ℕ := SevenOddReach.steps n d + (7 + (2 + SevenOddEqual.time n d))

/-- **From the first `LastPhase` to the end, or the state `StopLevel`.**  Seven or nine robots, two colours, any team. -/
theorem stopped_last_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h7 : 7 ≤ w.1.n) (h9 : w.1.n ≤ 9) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) t T) :
    (∃ Y, Soon r α c Y t T) ∨ ∃ i, StopLevel w.1.col (plc r α c t) (tgt r α c t) l i ρ := by
  obtain ⟨e, H⟩ := stopped_account hδ hr ho (by omega) h9 h2 c2 hEn hl hs hD
  obtain ⟨C, h | ⟨S, V, P, q, k, I, D, Y⟩⟩ := H t ht
  · obtain ⟨u, u1, u2, h⟩ := h
    exact absurd h (not_or.2 (hno u u1 u2))
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e₀, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hEn.framed
  have hFr := p2_frame δ hδ _ r hr hn h2 α c s hEn.framed t (hs.trans ht)
  have hl' : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t (hs.trans ht)) hl
  obtain ⟨h0, i, M, hP⟩ := hL
  by_cases T2 : StopTwo w.1.col (tgt r α c t) l i ρ
  swap
  · right
    refine ⟨i, ?_⟩
    clear hce H hE
    exact stopped_level T2 I C h0
  left
  by_contra hN
  push Not at hN
  obtain ⟨e', G⟩ := SevenOddLeft.going_of hδ hr ho hn h2 hFr hl' (SevenOddPending.crew_all hn h2 w.2.2.2 l) (hN (V * α))
  have key : (∃ a, StopLow w.1.col (plc r α c t) (tgt r α c t) l V a) ∨ StopUp w.1.col (plc r α c t) (tgt r α c t) l i V ∨ SevenOddHeld.In w.1.col (plc r α c t) (tgt r α c t) l V (fun j => j ≠ l) := by
    clear G hce hN hE H
    exact stopped_final T2 I S D Y C c2 h7 h9 h0 hP
  rcases key with ⟨a, X⟩ | U | X
  · exact stop_low_end hN G hn c2 X (epochs_fewer hE (by omega))
  · exact stop_up_end hN G (.inl h7) c2 U hE
  · exact hN (V * α) (SevenOddLeft.calm hδ hr ho hn h2 hFr hl' (SevenOddPending.crew_all hn h2 w.2.2.2 l) X (epochs_fewer hE (by omega)))

/-- **Two followers with the colour of the leader exclude `StopLevel`.** -/
theorem stop_level_two {x y : Fin w.1.n → ℝ × ℝ} (hm : ∃ a b, a ≠ b ∧ a ≠ l ∧ b ≠ l ∧ w.1.col a = w.1.col l ∧ w.1.col b = w.1.col l) : ¬ StopLevel w.1.col x y l i ρ := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨a, b, ab, a1, b1, a2, b2⟩ := hm
  by_cases ha : a = i
  · exact (h b b1 fun hb => ab (ha.trans hb.symm)).1 b2
  · exact (h a a1 ha).1 a2

/-- **From any time after `Dropped` the run ends, or its first `LastPhase` is a state `StopLevel`**: seven or nine robots, two colours, any team.  Before `t` the run was not over and not in the final phase. -/
theorem stopped_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h7 : 7 ≤ w.1.n) (h9 : w.1.n ≤ 9) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (stoppedTime w.1.n (δ / α)) t T) :
    (∃ Y, Soon r α c Y t T) ∨ ∃ u i, t ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l ∧
      StopLevel w.1.col (plc r α c u) (tgt r α c u) l i ρ := by
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ hE
  have l2 := epochs_le e2
  rcases stopped_last hδ hr ho (by omega) h2 c2 hEn hl hs hD ht hno e1 with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h3, h4, -⟩
  · exact .inl ⟨_, u, u1, u2.trans l2, h⟩
  · rcases stopped_last_ends hδ hr ho h7 h9 h2 c2 hEn hl hs hD (ht.trans u1) h3 h4 (epochs_earlier u2 e2) with ⟨Y, u', g1, g2, h⟩ | ⟨i, h⟩
    · exact .inl ⟨Y, u', u1.trans g1, g2, h⟩
    · exact .inr ⟨u, i, u1, u2.trans l2, h3, h4, h⟩

/-- The number of epochs in the size of the start. -/
theorem stopped_time_le (hδ : 0 < δ) (hα : 0 < α) (h7 : w.1.n = 7) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) : stoppedTime w.1.n (δ / α) ≤ 1008 * epochs δ w.1 := by
  have hd : 0 < δ / α := div_pos hδ hα
  have h := SevenOddEqual.time_le (w := w) hδ hα (by omega) hsp
  rw [h7] at h ⊢
  unfold stoppedTime
  have h9 : 7 + (2 + SevenOddEqual.time 7 (δ / α)) ≤ 2 * (252 * epochs δ w.1) := by
    have : 9 ≤ SevenOddEqual.time 7 (δ / α) := by unfold SevenOddEqual.time SevenOddEqual.Nn; omega
    omega
  have h8 : SevenOddReach.steps 7 (δ / α) ≤ 2 * (252 * epochs δ w.1) := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 h)
    generalize δ / α = d at hd
    have h1 : ⌊24 / d⌋₊ ≤ 16 * ⌊3 / 2 / d⌋₊ + 15 := by
      refine Nat.lt_succ_iff.1 ((Nat.floor_lt (div_nonneg (by norm_num) hd.le)).2 ?_)
      have := Nat.lt_floor_add_one (3 / 2 / d)
      push_cast
      rw [show 24 / d = 16 * (3 / 2 / d) by ring]; linarith
    have h3 : SevenOddReach.steps 7 d = 39 * (⌊24 / d⌋₊ + 1) := by unfold SevenOddReach.steps; norm_num
    rw [h3]
    unfold SevenOddEqual.time SevenOddEqual.Nn SevenOddEqual.top
    omega
  omega

/-- **From `Held`**, for any team of seven or nine robots with two colours: within `stoppedTime w.1.n (δ / α)` epochs the run is over, or all robots rest, or it is in the state `StopLevel`. -/
theorem stopped_held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h7 : 7 ≤ w.1.n) (h9 : w.1.n ≤ 9) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hH : SevenOddEnter.Held r α c ρ s t₁ l) (hE : r.EpochsBetween (stoppedTime w.1.n (δ / α)) t₁ T) :
    (∃ Y, Soon r α c Y s T) ∨ ∃ u i, s ≤ u ∧ u ≤ T ∧ LastPhase w.1.col (plc r α c u) l ∧ StopLevel w.1.col (plc r α c u) (tgt r α c u) l i ρ := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  rcases stopped_ends hδ hr ho h7 h9 h2 c2 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) (epochs_earlier h3 hE) with ⟨Y, u, u1, u2, h⟩ | ⟨u, i, u1, u2, -, h4, h⟩
  · exact .inl ⟨Y, u, h1.trans u1, u2, h⟩
  · exact .inr ⟨u, i, h1.trans u1, u2, h4, h⟩

end ends

/-- **`SevenOddLeft.LooseTwo` for seven robots, up to one state**, for every team: the run ends, or it comes to the state `StopLevel`, in which the colour of the leader has only one follower.  The last four hypotheses of `LooseTwo` are not needed. -/
theorem stopped_any : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 7 → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → SevenOddEnter.Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
    (∃ Y, Soon r α c Y s T) ∨ ∃ u i, s ≤ u ∧ u ≤ T ∧ LastPhase w.1.col (plc r α c u) l ∧ StopLevel w.1.col (plc r α c u) (tgt r α c u) l i ρ :=
  ⟨1008, fun _ hδ _ h7 h2 c2 _ hr _ _ _ _ _ _ hEn hH _ hT => stopped_held hδ hr (by rw [h7]; decide) h7.ge (by omega) h2 c2 hEn hH (epochs_fewer hT (stopped_time_le hδ hEn.framed.1 h7 hEn.size))⟩

/-- **`SevenOddLeft.LooseTwo` for seven robots, if the colour of the leader occurs at two followers or more**, without its last four hypotheses (no crowd, no state `Closed`, no rest far from a height, two pending robots in every epoch), which are not needed. -/
theorem stopped_loose : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 7 → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → SevenOddEnter.Held r α c ρ s t₁ l →
    (∃ a b, a ≠ b ∧ a ≠ l ∧ b ≠ l ∧ w.1.col a = w.1.col l ∧ w.1.col b = w.1.col l) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  obtain ⟨K, h⟩ := stopped_any
  exact ⟨K, fun δ hδ w h7 h2 c2 r hr α c ρ s t₁ l hEn hH hm T hT => (h δ hδ w h7 h2 c2 r hr α c ρ s t₁ l hEn hH T hT).resolve_right fun ⟨_, _, _, _, _, h⟩ => stop_level_two hm h⟩

/-! ## A run that comes to `StopLevel` -/

section reach

open SevenColumnFirst (sight_ex)
open SevenLossRun (move_full)
open SevenOddLoose (Go plane plane_shape shape_plane World Run vis Fr fr_of init look_ext move_ext chain_ext fair_run isFrame_of)
open SevenOddEntry (odd7 seven st hts st_l st_f upd_lead level level_f level_hts level_cells passing first first_inj first_no_frame)
open SevenOddPended (tint tint_twice tint_two card_tint aims Fresh fresh_out fresh_home fresh_open drop_look to_middle hts_of)

/-- The states while the followers get their targets of rule W. -/
def StopOld (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop := ∃ S, p = (level (-(2 / 5)), aims (-(2 / 25)) (-(2 / 25)) S)

/-- All followers *Look* while the leader passes the abscissa `-2/5`. -/
theorem stop_olds {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) (S : Finset (Fin 7)) :
    Relation.ReflTransGen (Go tint q StopOld) (level (-(2 / 5)), aims (-(2 / 25)) (-(2 / 25)) ∅) (level (-(2 / 5)), aims (-(2 / 25)) (-(2 / 25)) S) := by
  induction S using Finset.induction_on with
  | empty => exact .refl
  | insert i S hi ih =>
    by_cases h : i = 3
    · have e1 : aims (-(2 / 25)) (-(2 / 25)) (insert i S) = aims (-(2 / 25)) (-(2 / 25)) S := funext fun j => by
        by_cases h3 : j = 3
        · rw [h3]; rfl
        unfold aims; rw [st_f h3, st_f h3]
        simp only [Finset.mem_insert, show j ≠ i from fun e' => h3 (e'.trans h), false_or]
      rw [e1]; exact ih
    · exact ih.tail ⟨drop_look hq (by norm_num) le_rfl (by norm_num) h hi, _, rfl⟩

/-- **`StopLevel` occurs after an `Entry`, and there the level is not known.**  The colours are those of `SevenOddPended.raised_signal`: robot `2` is the only follower with the colour of the leader `3`.  There is an admitted run with an `Entry` at `s` and the
state `Held` at `t₁`, not over from `s` to `t₁`, in which `t₁` is a `LastPhase` and a state `StopLevel`; all followers are on the row and have pending moves, so for no level `V` one of the three states of `stopped_final` holds. -/
theorem stopped_level_run {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Run seven tint_twice first_inj δ, EAdmitted (axesAt δ) (World seven tint_twice first_inj).1 r ∧ ∃ s t₁, Entry r 1 0 s ∧ SevenOddEnter.Held r 1 0 0 s t₁ (3 : Fin 7) ∧
      (∀ u, s ≤ u → u ≤ t₁ → ¬ Over r 1 0 u) ∧ LastPhase tint (plc r 1 0 t₁) (3 : Fin 7) ∧ StopLevel tint (plc r 1 0 t₁) (tgt r 1 0 t₁) (3 : Fin 7) (2 : Fin 7) 0 ∧
      (∀ j : Fin 7, j ≠ 3 → (plc r 1 0 t₁ j).2 = 0 ∧ (tgt r 1 0 t₁ j).2 = -(2 / 25)) ∧
      ∀ V, (¬ ∃ a, StopLow tint (plc r 1 0 t₁) (tgt r 1 0 t₁) (3 : Fin 7) V a) ∧ (∀ i, ¬ StopUp tint (plc r 1 0 t₁) (tgt r 1 0 t₁) (3 : Fin 7) i V) ∧
        ¬ SevenOddHeld.In tint (plc r 1 0 t₁) (tgt r 1 0 t₁) (3 : Fin 7) V (fun j => j ≠ 3) := by
  set v : ℝ := -(2 / 25) with hv
  have hq : 0 ≤ δ ∧ δ ≤ 1 / 100 := ⟨h0.le, h1⟩
  have fl : first 3 = (-(3 / 5), 0) := rfl
  have eA : aims v v ∅ = level 0 := funext fun j => by
    by_cases hj : j = 3
    · rw [hj]; rfl
    · unfold aims; rw [st_f hj, level_f _ hj]; simp only [Finset.notMem_empty, ite_false]
  have eU : aims v v Finset.univ = st (0, 0) (hts v v v) := by unfold aims; simp only [Finset.mem_univ, ite_true]
  have hvs : ∀ j, j ≠ 3 → hts v v v j = v := hts_of (P := fun t => t = v) rfl rfl rfl
  have zero : ∀ j, j ≠ 3 → hts 0 0 0 j = 0 := hts_of (P := fun t => t = 0) rfl rfl rfl
  obtain ⟨r₀, g₀, m₀⟩ := init (x₀ := first) seven tint_twice δ first_inj
  obtain ⟨r₁, N₁, g₁, E₁, m₁, -⟩ := look_ext (O := fun p => p.1 = first ∨ p = (level (-(2 / 5)), level 0)) odd7 g₀ m₀ (i := 3) (d := (0, 0)) rfl
    (to_middle tint_twice (a := 0) (b := 2) (by decide) (by decide) (by decide)) (z := (0, 0)) (β := 1) zero_le_one le_rfl
    (by rw [fl]; unfold partWay; exact Prod.ext (by simp) (by simp)) (.inl rfl) (y' := level 0) upd_lead (.inl rfl) (.inl rfl)
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := move_ext (O := fun p => p.1 = first ∨ p = (level (-(2 / 5)), level 0)) (i := 3) (β := 1 / 3) odd7 g₁ m₁
    (by norm_num) (by norm_num) (.inl rfl) (x' := level (-(2 / 5))) (by
      have e : partWay (first 3) (level 0 3) (1 / 3) = (-(2 / 5), 0) := by
        rw [fl]; show partWay _ (0, 0) _ = _
        unfold partWay
        exact Prod.ext (by norm_num) (by norm_num)
      rw [e]; exact upd_lead) (.inr rfl)
  have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
  have p00 : |(0 : ℝ)| ≤ 1 / 2 := by rw [abs_zero]; norm_num
  have F₂ : Fr (r₂.state N₂) := fr_of (m₂.vis odd7) (level_cells p25) (level_cells p00)
  have ch := stop_olds hq Finset.univ
  rw [← hv, eA] at ch
  obtain ⟨r₃, N₃, g₃, E₃, m₃, -⟩ := chain_ext odd7 tint_two h0 ch ⟨∅, by rw [← hv, eA]⟩ g₂ le_rfl F₂ m₂
  rw [eU] at m₃
  have frh : Fresh (st (0, 0) (hts 0 0 0), st (0, 0) (hts v v v)) :=
    fresh_home (by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num) (fun j hj => by rw [zero j hj]; norm_num) (f := 0) (by decide) (by rw [zero 0 (by decide), hvs 0 (by decide)]; norm_num [hv])
  have fro : ∀ p, StopOld p → Fresh p := by rintro _ ⟨S, rfl⟩; exact fresh_out S
  have last : (level (-(2 / 5)), st (0, 0) (hts v v v)) = ((level (-(2 / 5)), aims v v Finset.univ) : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) := by rw [eU]
  obtain ⟨r₄, N₄, g₄, E₄, m₄⟩ := move_ext (O := Fresh) (i := 3) (β := 1) odd7 g₃ m₃ zero_le_one le_rfl (by rw [last]; exact fresh_out _) (x' := st (0, 0) (hts 0 0 0)) (by
      rw [level_hts]
      have e : partWay (st (-(2 / 5), 0) (hts 0 0 0) 3) (st (0, 0) (hts v v v) 3) 1 = (0, 0) := by
        rw [st_l, st_l]; unfold partWay; exact Prod.ext (by norm_num) (by norm_num)
      rw [e]; exact upd_lead) frh
  obtain ⟨r, hr, sr, -⟩ := fair_run g₄ N₄
  have i3 := E₃.le
  have i4 := E₄.le
  have s3 : ∀ u ≤ N₃, r.state u = r₃.state u := fun u hu => (sr u (by omega)).trans (E₄.old u hu)
  have s2 : ∀ u ≤ N₂, r.state u = r₂.state u := fun u hu => (s3 u (by omega)).trans (E₃.old u hu)
  have H1 : ∀ u ≤ N₂, (vis (r.state u)).1 = first ∨ vis (r.state u) = (level (-(2 / 5)), level 0) := fun u hu => by
    rw [s2 u hu]; exact (E₁.trans E₂).ok u (Nat.zero_le u) hu
  have H2 : ∀ u, N₂ ≤ u → u ≤ N₃ → StopOld (vis (r.state u)) := fun u u1 u2 => by rw [s3 u u2]; exact E₃.ok u u1 u2
  have V2 : vis (r.state N₂) = (level (-(2 / 5)), level 0) := by rw [s2 _ le_rfl]; exact m₂.vis odd7
  have V3 : vis (r.state N₃) = (level (-(2 / 5)), st (0, 0) (hts v v v)) := by rw [s3 _ le_rfl]; exact m₃.vis odd7
  have V4 : vis (r.state N₄) = (st (0, 0) (hts 0 0 0), st (0, 0) (hts v v v)) := by rw [sr _ le_rfl]; exact m₄.vis odd7
  have isF : ∀ u, vis (r.state u) = (level (-(2 / 5)), level 0) → IsFrame 7 1 0 (Finset.univ.image (r.posAt u)) := fun u hu =>
    isFrame_of (e := Equiv.refl _) (by
      have : shape 7 1 0 (r.posAt u) = level (-(2 / 5)) := congrArg Prod.fst hu
      rw [this]; exact level_cells p25)
  have noF : ∀ u, (vis (r.state u)).1 = first → ∀ α c, ¬ IsFrame 7 α c (Finset.univ.image (r.posAt u)) := fun u hu α c => by
    have e : r.posAt u = plane first := (plane_shape odd7 (r.posAt u)).symm.trans (congrArg plane hu)
    rw [e]; exact first_no_frame
  obtain ⟨s, sN, ⟨α, c, hs⟩, hmin⟩ := first_frame (r := r) ⟨1, 0, isF N₂ V2⟩
  have Vs : vis (r.state s) = (level (-(2 / 5)), level 0) := (H1 s sN).resolve_left fun h => noF s h α c hs
  have s0 : s ≠ 0 := by
    rintro rfl
    have h1 : (vis (r.state 0)).1 = first := by
      have e : r.posAt 0 = plane first := start_at hr
      show shape 7 1 0 (r.posAt 0) = first
      rw [e]; exact shape_plane odd7 first
    exact noF 0 h1 α c hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero s0
  have hF := isF _ Vs
  have hE : Entry r 1 0 (d + 1) := ⟨hmin, p2_enter δ h0 _ r hr seven tint_two 1 0 _ hF,
    enterRow δ h0 _ r hr seven tint_two 1 0 d (fun u hu => hmin u (by omega)) hF, spacing δ h0 _ r hr seven tint_two 1 0 _ hmin hF⟩
  -- up to `N₃` the leader passes `-2/5` on its way to the middle column
  have old : ∀ u, d + 1 ≤ u → u ≤ N₃ → StopOld (vis (r.state u)) := fun u u1 u2 => by
    rcases le_total u N₂ with h | h
    · rcases H1 u h with h' | h'
      · exact absurd (p2_frame δ h0 _ r hr seven tint_two 1 0 _ hE.framed u u1).isFrame (noF u h' 1 0)
      · exact ⟨∅, by rw [h', ← hv, eA]⟩
    · exact H2 u h u2
  have way : ∀ u, d + 1 ≤ u → u ≤ N₃ → plc r 1 0 u (3 : Fin 7) = (-(2 / 5), 0) ∧ tgt r 1 0 u (3 : Fin 7) = (0, 0) := fun u u1 u2 => by
    obtain ⟨S, h⟩ := old u u1 u2
    exact ⟨congrFun (congrArg Prod.fst h) 3, congrFun (congrArg Prod.snd h) 3⟩
  have fresh : ∀ u, d + 1 ≤ u → u ≤ N₄ → Fresh (vis (r.state u)) := fun u u1 u2 => by
    rcases le_total u N₃ with h | h
    · exact fro _ (old u u1 h)
    · rw [sr u u2]; exact E₄.ok u h u2
  -- a follower gets its target by rule W
  obtain ⟨t, t1, t2, t3⟩ : ∃ t, N₂ ≤ t ∧ t < N₃ ∧ tgt r 1 0 (t + 1) (0 : Fin 7) ≠ tgt r 1 0 t (0 : Fin 7) := by
    by_contra h
    push Not at h
    have key : ∀ t, N₂ ≤ t → t ≤ N₃ → tgt r 1 0 t (0 : Fin 7) = tgt r 1 0 N₂ (0 : Fin 7) := fun t t1 => by
      induction t, t1 using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ t t1 ih => exact fun t2 => (h t t1 (by omega)).trans (ih (by omega))
    have e1 := key N₃ i3 le_rfl
    have e2 : tgt r 1 0 N₃ (0 : Fin 7) = st (0, 0) (hts v v v) 0 := congrFun (congrArg Prod.snd V3) 0
    have e3 : tgt r 1 0 N₂ (0 : Fin 7) = level 0 0 := congrFun (congrArg Prod.snd V2) 0
    rw [e2, e3, st_f (by decide), level_f _ (by decide), hvs 0 (by decide)] at e1
    have e1 : v = 0 := congrArg Prod.snd e1
    norm_num [hv] at e1
  have ex : plc r 1 0 N₄ = st (0, 0) (hts 0 0 0) := congrArg Prod.fst V4
  have ey : tgt r 1 0 N₄ = st (0, 0) (hts v v v) := congrArg Prod.snd V4
  have xj : ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 N₄ j).2 = 0 := fun j hj => by rw [ex, st_f hj]; exact zero j hj
  have yj : ∀ j : Fin 7, j ≠ 3 → (tgt r 1 0 N₄ j).2 = v := fun j hj => by rw [ey, st_f hj]; exact hvs j hj
  have xl : plc r 1 0 N₄ (3 : Fin 7) = (0, 0) := by rw [ex]; rfl
  have yl : tgt r 1 0 N₄ (3 : Fin 7) = (0, 0) := by rw [ey]; rfl
  have pend : ∀ j : Fin 7, j ≠ 3 → tgt r 1 0 N₄ j ≠ plc r 1 0 N₄ j := fun j hj h => by
    have h := congrArg Prod.snd h
    rw [yj j hj, xj j hj] at h; norm_num [hv] at h
  have hls : Leads (plc r 1 0 (d + 1)) 0 (3 : Fin 7) := by
    have : plc r 1 0 (d + 1) = level (-(2 / 5)) := congrArg Prod.fst Vs
    rw [this]; exact SevenOddEntry.level_leads p25
  obtain ⟨e, Fx⟩ := SevenOddPrice.entry_fix (w := World seven tint_twice first_inj) hr odd7 seven tint_two hE hls
  have C := (Fx N₄ (by omega)).2
  have sN4 : d + 1 ≤ N₄ := by omega
  have hD : Dropped r 1 0 0 N₄ := by
    refine ⟨⟨fun l' h => ?_, fun f hf => ?_⟩, fun l' h => ?_⟩
    · obtain rfl : l' = (3 : Fin 7) := (C.ld h).2
      exact ⟨congrArg Prod.snd xl, congrArg Prod.snd yl⟩
    · have hf : f ≠ (3 : Fin 7) := (SevenCalledEnds.inner_ne odd7 seven C.hc C.hl).1 hf
      show (0 : ℝ) - 1 / 10 ≤ (tgt r 1 0 N₄ f).2 ∧ (tgt r 1 0 N₄ f).2 ≤ (plc r 1 0 N₄ f).2 ∧ (plc r 1 0 N₄ f).2 ≤ 0
      rw [xj f hf, yj f hf]; norm_num [hv]
    · obtain rfl : l' = (3 : Fin 7) := (C.ld h).2
      refine ⟨yl.trans xl.symm, ?_⟩
      show |(plc r 1 0 N₄ (3 : Fin 7)).1| < 2 / 5
      rw [xl]; norm_num
  have ones : ∀ j : Fin 7, j ≠ 3 → j ≠ 2 → rr tint j = 1 := fun j j1 j2 => by
    show rk (palette tint) (tint j) = 1
    rw [SevenOddPended.rk_tint]
    have : ∀ j : Fin 7, j ≠ 3 → j ≠ 2 → (tint j : ℕ) + 1 = 1 := by decide
    exact this j j1 j2
  have three : ∀ a b : Fin 7, ∃ j : Fin 7, j ≠ 3 ∧ j ≠ a ∧ j ≠ b := by decide
  refine ⟨r, hr, d + 1, N₄, hE, ⟨hls, ⟨t, by omega, fun u u1 u2 h => ?_, ?_, 0, by decide, t3⟩, ⟨N₄, sN4, le_rfl, hD, .inl ⟨congrArg Prod.fst xl, rfl⟩⟩, 0, by decide, pend 0 (by decide)⟩,
    fun u u1 u2 => fresh_open (fresh u u1 u2), ⟨congrArg Prod.fst xl, 2, 1, fun j hj => ?_, fun j g hj hg h => ?_⟩, ⟨congrArg Prod.fst xl, by decide, rfl, fun j j3 j2 => ⟨?_, ?_⟩⟩,
    fun j hj => ⟨xj j hj, yj j hj⟩, fun V => ⟨fun ⟨a, S⟩ => ?_, fun i U => ?_, fun I => ?_⟩⟩
  · obtain ⟨h1, h3⟩ := way u u1 (by omega)
    have h : tgt r 1 0 u (3 : Fin 7) = plc r 1 0 u (3 : Fin 7) := h
    rw [h1, h3] at h
    have := congrArg Prod.fst h
    norm_num at this
  · show |(plc r 1 0 t (3 : Fin 7)).1| = 2 / 5
    rw [(way t (by omega) (by omega)).1]; exact passing
  · have rj := ones j hj.1 hj.2
    rw [xj j hj.1, rj]; norm_num
  · have rj := ones j hj.1 hj.2
    rw [xj j hj.1, rj] at h; norm_num at h
  · revert j; decide
  · rw [xj j j3, yj j j3]; norm_num [hv]
  · obtain ⟨j, j1, j2, -⟩ := three a a
    exact pend j j1 (S.dn j j1 j2).1
  · obtain ⟨p, -, -, ⟨p1, -, -, h⟩, -⟩ := U.pins (.inl le_rfl) (3 : Fin 7)
    exact pend p p1 h.1
  · -- a pending follower has a call from a signal point, and the leader is on the middle column
    rcases I.an 0 (by decide) with h | h
    · exact pend 0 (by decide) h.1
    · obtain ⟨-, k, k1, k2, hs, -⟩ := h
      exact (C.facts (j := (0 : Fin 7)) (by decide) k1 k2 hs).2.2.2.1 (congrArg Prod.fst xl)

end reach

end SevenOddStopped

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
