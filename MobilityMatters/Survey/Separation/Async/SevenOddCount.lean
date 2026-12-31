module

public import MobilityMatters.Survey.Separation.Async.SevenOddReach

/-!
# Seventh revision, nine robots or more, three or four colours: an account with a pin, and every run comes to its end or to the final phase

Hub task 7593, after task 7591 (`SevenOddReach.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last
signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**Since task 7614 this file is for three or four colours** (`κ`; it was for three).  Three things are new.  (1) The last row is `V - κ - 1/2` (`Acct.fo`).  (2) The account carries `SevenOddFinal.Nest` (`Acct.ns`): when a follower is paid, all nearer followers but at most one have been paid.  `Acct.nest` keeps it.
(3) For four colours the pin comes from `dear4`, which needs `Nest`: the prices alone are not enough, since for `n = 9` the six cheapest followers cost `.0900` (floating point).  The definitions `Nest`, `dist`, `at_col` were moved here from `SevenOddFinal.lean` with their names, and the prices for four colours from
`SevenOddFourColours.lean`.  `steps_le`, `drop_last` and `held_last` have their old three-colour statements and follow from `stepsM_le`, `drop_last34` and `held_last34`.

**Results.**  Every odd `n ≥ 9`, three or four colours, a leader of any rank, every admitted run after an `Entry`.

* **Item (1), the account, in full** (`account_nine`, `signal_level`, `view_level`): from `Dropped` until the run is over or in the final phase, the level of every signal and of every good view is at most `1/10` below the row `ρ` of the entry
  and not above it, and besides the called follower there is a **pin**: a follower that has an old target, at `ρ - 1/10` or higher, or rests on its row for this level.
* **The count, without the end** (`drop_last34`, `held_last34`): within a constant (for fixed `n`) times `epochs` after `Held` the run is over, or all robots rest, or it is for the first time in `LastPhase`.
* **Item (4), `n = 5`** (`six_of_three`): three colours, each used twice, need six robots.  So `SevenOddDrain.LooseDrain` says nothing for `n = 5`.
* **Items (2) and (3) are not in this file**: for the end from the first `LastPhase`, and `LooseDrain` for a leader that does not have the last rank, see `SevenOddFinal` (task 7596).

## The prices

Three colours: `τ = π / (3 n)`.  The least price of a follower `i` columns from the middle is `(sin (3 i τ) - sin ((3 i - 1) τ)) / 3`.  Computed in floating point, not in Lean:

| `n` | prices for `i = 1, 2, …` | all followers | all but the two dearest | most followers that `1/10` can pay |
|---|---|---|---|---|
| 7 | .0464 .0339 .0147 | .190 | .097 | 4 of 6 |
| 9 | .0371 .0311 .0213 .0089 | .197 | .123 | 5 of 8 |
| 11 | .0308 .0275 .0219 .0145 .0060 | .202 | .140 | 6 of 10 |
| 13 | .0263 .0243 .0208 .0161 .0105 .0043 | .205 | .152 | 7 of 12 |
| 1001 | .0003 … | .222 | .221 | 629 of 1000 |

So the number of paid calls is **not** bounded by two, as `SevenOddWrongCalls.few` says for `n = 7`.  But this is not needed.  A pin exists if three followers are not paid, and for `n ≥ 9` **all followers but any two cost more than `1/10`** (`dear`).
For `n = 7` this just fails, and there the account also had to know which columns are paid.

## Why

*The sum* (`wt_all`).  A step of the sine is at least a third of the three steps around it (`sin_step`), so the prices of one side are at least a telescoping sum, and all prices together are at least `(2/9) (cos (τ/2) - sin τ)`.  One price is at most
`τ / 3` (`wt_step`).  For `τ ≤ π / 27` the difference is above `1/10`.

*The account* `Acct` is `SevenOddWrongCalls.Acc` without the fields `no`, `nr` and `lw`, which speak about the outermost columns, the columns next to the middle and the first rank for `n = 7`.  Level, pin and count do not use them.  `Acc` itself is not
changed, because the proofs about the final phase for `n = 7` need these fields; the proofs for one event are those of `Acc` where nothing else is said.

*A homecoming with a pending call.*  For `n = 7` it does not occur: a signal point is too low for it (`SevenOddWrongCalls.too_low`).  **For `n ≥ 21` this bound is false** (`low_fails`).  But a homecoming from the signal point `p` goes to the height
`p.2 - |p.1| / 4` or lower, and this is lower than the level by more than the price of the call (`homecoming_pays`).  So the call is paid, the height of the homecoming is the new level, and the account goes on (`Acct.lead_look`).

## Status

`Fix`: as in `SevenOddHeld`.  `Run`: `0 < δ`, an admitted run, odd `n ≥ 9`, three or four colours, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with `Dropped` for the row `ρ`.  `Before`: `t ≥ t₀`, and not `Ended` (over, or in `LastPhase`) between `t₀`
and `t`.

| statement | status | hypotheses |
|---|---|---|
| `sum_sides`, `sin_step`, `sin_step_le`, `tau_le` | PROVED | none; `0 ≤ t ≤ 1`, for `sin_step` also a cosine that is not negative; `n ≥ 9` |
| `wt_at`, `wt_step`, `wt_all` | PROVED | the distance of the column from the middle; `n ≥ 9`; odd `n ≥ 9` and `l` in the middle column |
| `lead_col` | PROVED | `Fix` |
| `dear` | PROVED | `Fix`, three colours, `n ≥ 9`, a set of followers whose prices are together at most `1/10` |
| `cost_mid` | PROVED | `0 < κ`, `0 < n`, a column at the distance `d`; any number of colours |
| `wt_least`, `total4` | PROVED | `Fix`, exactly four colours; a follower at the distance `d` / `n = 2 h + 1` |
| `tau4`, `least4_le` | PROVED | `n ≥ 9`; for `least4_le` also `1 ≤ d`, `2 d + 1 ≤ n` |
| `cover` | PROVED | `Fix`, `Nest`, `n = 2 h + 1`, all followers but three are paid |
| `inner4`; `low4`, `inner5` | PROVED | `n = 2 h + 1`, `4 ≤ h`; `5 ≤ h` |
| `dear4` | PROVED | `Fix`, exactly four colours, `n ≥ 9`, a nested set of followers whose prices are together at most `1/10` |
| `dear34` | PROVED | the same for three or four colours; two robots are left out |
| `homecoming_pays` | PROVED | `Fix`, a signal point of a follower; any number of colours |
| `Acct.pos`, `Acct.top`, `Acct.sides`, `Acct.settled`, `Acct.move` | PROVED | `Acct`, `Fix`; for `settled` three or four colours and a complete break, for `move` a move |
| `Acct.pin`, `Acct.level`, `Acct.paid`, `Acct.call_sum`, `Acct.anew` | PROVED | `Acct`, `Fix`, three or four colours, `n ≥ 9`; the call or the good view that is named; for `anew` the followers with targets at `ρ - 1/10` or higher at rest |
| `Acct.of_call`, `Acct.of_view` | PROVED | `Acct`, `Fix`, a call or a good view, with the paid followers of the new state, which are nested |
| `Acct.nest` | PROVED | `Acct`, `Fix`, the step `Paid` of the paid followers |
| `dist`, `at_col`, `Nest.move` | PROVED | `Fix`; a follower / a column `1 ≤ d`, `2 d + 1 ≤ n` / a move |
| `Acct.start` | PROVED | `Fix`, the leader rests on the row nearer than `2/5`, old targets |
| `Acct.foll_step`, `Acct.good_step`, `Acct.lead_step` (since task 7596: they also say what the step was), `Acct.foll_look`, `Acct.lead_look` | PROVED | `Acct`, `Fix`, three or four colours, `n ≥ 9`, a *Look* or a good view; for a *Look* no complete break |
| `sys_nine` | PROVED | three or four colours, `n ≥ 9` |
| `account_nine` (item (1)) | PROVED | `Run`; the conclusion at each `t ≥ t₀` is `Ended` or `Acct` |
| `signal_level` (item (1)) | PROVED | `Run`, `Before`, the leader at a signal point of `i` under `Ξ`, all other followers on `Ξ` or on their rows |
| `view_level` (item (1)) | PROVED | `Run`, `Before`, the leader at a place of a service under `Ξ` (`Srv`), all followers on `Ξ` or on their rows |
| `wrong_sum` | PROVED | `Run`, `Before`, a wrong call at `t` |
| `drop_last34`; `drop_last` for three colours | PROVED | `Run`, `SevenOddReach.stepsM n (δ / α) κ` epochs from `t₀` |
| `stepsM_le`; `steps_le` for `M = 3`; `steps_le4` | PROVED | `0 < δ`, `0 < α`, `n ≥ 5`, the size of the start; `M ≥ 3` / three or four colours.  The bound is `12 M ^ 2 n` times `epochs`: `108 n` for three colours, `192 n` for four |
| `held_last34`; `held_last` for three colours | PROVED | `0 < δ`, an admitted run, odd `n ≥ 9`, three or four colours, an `Entry`, `Held`; the constant is `192 n` |
| `six_of_three` (item (4)) | PROVED | three colours or more |
| `low_fails` | PROVED | `n ≥ 21`; about the point only |
| item (2): the end from the first `LastPhase` | `SevenOddFinal.last_ends`, but for one state | see there |
| item (3): `SevenOddDrain.LooseDrain` for `n ≥ 9` | `SevenOddFifteen.drain_all` for every fixed odd `n ≥ 9` and exactly three colours, `SevenOddFourColours.fourColours_ends` for exactly four, and `SevenOddFiveEnds.five_per_size` (`PerSizeEnds n k`, constant depending on `n` and `k`) for five colours or more | see there |

## Limits

* **What item (2) needs** (by hand, as seen in task 7593; `SevenOddFinal` does it in another way).  For `n = 7`, `SevenOddAfterLast.last_rows` says that at the first `LastPhase` the pattern is that of the level.  Its proof uses `too_low`, to keep the leader away while a called follower next to the
  middle is on its way.  For `n ≥ 21` this step breaks, and a pattern of another level is not excluded; for `9 ≤ n ≤ 19` it was not carried over.  After that, `SevenOddLeftLast` uses that at most two followers are paid (`Oth`), and `SevenOddMates` uses numbers for
  `n = 7`; for `n ≥ 9` more followers can be low at once.
* The constant of `held_last` grows with `n`: the count allows `6 (n - 1) + 3` epochs for each short call.  `LooseDrain` for all `n` at once needs a constant that does not; for one fixed `n` this does not matter.
* Three or four colours.  Five colours or more are not treated: there the least prices are not enough even with `Nest` (`n = 11`, five colours: eight of ten followers for `.0968`; floating point).  Two colours and even teams are not treated here either.
* "All robots rest" is said of one moment, as in `Soon`.  No search was run.  Item (1) is proved here; item (2) is not claimed here: `SevenOddFinal.last_ends` takes the first `LastPhase` to the end or to `TwoOff` (three or four colours); item (3) (`LooseDrain`) is proved for exactly three colours (`SevenOddFifteen.drain_all`) and exactly four (`SevenOddFourColours.fourColours_ends`), and is proved for five colours or more in `SevenOddFiveEnds` (`five_per_size`, `five_solved`).
* Import closure: 160 modules of this library with this file (limit 175).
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

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff mix_abs)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Brk Sd Dn rad lead_see way_ray event)
open SevenOddShort (goal)
open SevenOddSink (wt wt_eq wt_le wt_pos serve)
open SevenOddTwo (cost)
open SevenOddEnter (Entry Soon Held NearRow)
open SevenOddWrongCalls (nearer home_turn Fl pays Wrong Bk Free Pend LastPhase on_ring same_side Had Ended)
open SevenRowRest (Dropped)
open SevenSpanOdd (same_col col_at)

namespace SevenOddCount

/-! ## What all followers but two cost together -/

section prices

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j l : Fin n}

/-- A sum over the columns that depends only on the distance from the middle one. -/
theorem sum_sides (g : ℕ → ℝ) (h : ℕ) : ∑ c ∈ Finset.range (2 * h + 1), (if c = h then 0 else g (if c < h then h - c else c - h)) = 2 * ∑ i ∈ Finset.range h, g (i + 1) := by
  rw [show 2 * h + 1 = h + (1 + h) by ring, Finset.sum_range_add, Finset.sum_range_add, two_mul]
  congr 1
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_range.1 hc
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · rw [Finset.sum_range_one, ite_eq_left (by omega), zero_add]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1; omega

/-- A step of the sine is at least a third of the three steps around it. -/
theorem sin_step {t a : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h0 : 0 ≤ Real.cos (a - t / 2)) : (Real.sin (a + t) - Real.sin (a - 2 * t)) / 3 ≤ Real.sin a - Real.sin (a - t) := by
  have e1 : Real.sin (a + t) - Real.sin (a - 2 * t) = 2 * Real.sin (3 * (t / 2)) * Real.cos (a - t / 2) := by
    rw [Real.sin_sub_sin]; congr 2 <;> ring_nf
  have e2 : Real.sin a - Real.sin (a - t) = 2 * Real.sin (t / 2) * Real.cos (a - t / 2) := by
    rw [Real.sin_sub_sin]; congr 2 <;> ring_nf
  have h1 : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  rw [e1, e2, Real.sin_three_mul]
  have h2 : 0 ≤ Real.sin (t / 2) ^ 3 * Real.cos (a - t / 2) := mul_nonneg (pow_nonneg h1 3) h0
  nlinarith

/-- One step of the sine is at most the step of the angle. -/
theorem sin_step_le {t a : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : Real.sin a - Real.sin (a - t) ≤ t := by
  have e2 : Real.sin a - Real.sin (a - t) = 2 * Real.sin (t / 2) * Real.cos (a - t / 2) := by
    rw [Real.sin_sub_sin]; congr 2 <;> ring_nf
  have h1 : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  have h2 : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
  rw [e2]; nlinarith [Real.cos_le_one (a - t / 2)]

/-- The step `π / (3 n)` of the angles of the signals, for nine robots or more. -/
theorem tau_le (h9 : 9 ≤ n) : 0 < Real.pi / ((n : ℝ) * (3 : ℕ)) ∧ Real.pi / ((n : ℝ) * (3 : ℕ)) ≤ 0.1164 := by
  have hn : (9 : ℝ) ≤ n := by exact_mod_cast h9
  have hp := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [Real.pi_lt_d4]

/-- The price of a follower `i` columns from the middle. -/
theorem wt_at {i : ℕ} (hi : |((e j : ℕ) : ℝ) - half n| = i) :
    wt n 3 e j = (Real.sin (3 * i * (Real.pi / ((n : ℝ) * (3 : ℕ)))) - Real.sin (3 * i * (Real.pi / ((n : ℝ) * (3 : ℕ))) - Real.pi / ((n : ℝ) * (3 : ℕ)))) / 3 := by
  have : ang n 3 0 (((e j : ℕ) : ℝ) - half n) 3 = 3 * i * (Real.pi / ((n : ℝ) * (3 : ℕ))) := by
    unfold ang; rw [sub_zero, hi]; push_cast; ring
  unfold wt cost
  rw [this]

/-- **One price is at most a third of the step.** -/
theorem wt_step (h9 : 9 ≤ n) : wt n 3 e j ≤ Real.pi / ((n : ℝ) * (3 : ℕ)) / 3 := by
  obtain ⟨t0, t1⟩ := tau_le h9
  unfold wt cost
  linarith [sin_step_le (a := ang n 3 0 (((e j : ℕ) : ℝ) - half n) 3) t0.le (by linarith)]

/-- **All followers together cost at least `(2/9) (cos (τ/2) - sin τ)`**, `τ = π / (3 n)`. -/
theorem wt_all (ho : Odd n) (h9 : 9 ≤ n) (hl : ((e l : ℕ) : ℝ) = half n) :
    2 / 9 * (Real.cos (Real.pi / ((n : ℝ) * (3 : ℕ)) / 2) - Real.sin (Real.pi / ((n : ℝ) * (3 : ℕ)))) ≤ ∑ j ∈ Finset.univ.erase l, wt n 3 e j := by
  obtain ⟨t0, t1⟩ := tau_le h9
  obtain ⟨h, rfl⟩ := ho
  obtain ⟨t, ht⟩ : ∃ t, t = Real.pi / (((2 * h + 1 : ℕ) : ℝ) * (3 : ℕ)) := ⟨_, rfl⟩
  rw [← ht] at t0 t1 ⊢
  have hh : half (2 * h + 1) = h := by unfold half; push_cast; ring
  have hel : (e l : ℕ) = h := by rw [hh] at hl; exact_mod_cast hl
  have hpi : (3 * h + 1) * t = Real.pi / 2 - t / 2 := by
    have : t * (((2 * h + 1 : ℕ) : ℝ) * (3 : ℕ)) = Real.pi := by rw [ht]; field_simp
    push_cast at this; linarith
  let g : ℕ → ℝ := fun i => (Real.sin (3 * i * t) - Real.sin (3 * i * t - t)) / 3
  have ew : ∀ j, j ≠ l → wt (2 * h + 1) 3 e j = g (if (e j : ℕ) < h then h - (e j : ℕ) else (e j : ℕ) - h) := fun j hj => by
    rw [wt_at (i := if (e j : ℕ) < h then h - (e j : ℕ) else (e j : ℕ) - h), ← ht]
    rw [hh]
    split_ifs with hc
    · rw [Nat.cast_sub hc.le, abs_sub_comm, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hc.le])]
    · have hc := not_lt.1 hc
      rw [Nat.cast_sub hc, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hc])]
  have e1 : ∑ j ∈ Finset.univ.erase l, wt (2 * h + 1) 3 e j = 2 * ∑ i ∈ Finset.range h, g (i + 1) := by
    rw [← sum_sides, ← Fin.sum_univ_eq_sum_range (fun c => if c = h then 0 else g (if c < h then h - c else c - h)), ← Equiv.sum_comp e, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), ite_eq_left hel, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.ne_of_mem_erase hj
    rw [ew j hj, ite_eq_right fun h' => hj (e.injective (Fin.ext (Eq.trans h' hel.symm)))]
  have e2 : (Real.sin ((3 * h + 1) * t) - Real.sin t) / 9 ≤ ∑ i ∈ Finset.range h, g (i + 1) := by
    have h1 := Finset.sum_range_sub (fun i : ℕ => Real.sin ((3 * i + 1) * t) / 9) h
    have h2 : ∑ i ∈ Finset.range h, (Real.sin ((3 * ((i + 1 : ℕ) : ℝ) + 1) * t) / 9 - Real.sin ((3 * (i : ℝ) + 1) * t) / 9) ≤ ∑ i ∈ Finset.range h, g (i + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi : ((i : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Finset.mem_range.1 hi
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have b1 : 3 * ((i : ℝ) + 1) * t ≤ 3 * h * t := by nlinarith
      have b0 : 0 ≤ (i : ℝ) * t := mul_nonneg i0 t0.le
      have := sin_step (a := 3 * ((i : ℝ) + 1) * t) t0.le (by linarith) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith))
      show _ ≤ (Real.sin (3 * ((i + 1 : ℕ) : ℝ) * t) - Real.sin (3 * ((i + 1 : ℕ) : ℝ) * t - t)) / 3
      push_cast
      rw [show (3 * ((i : ℝ) + 1) + 1) * t = 3 * ((i : ℝ) + 1) * t + t by ring, show (3 * (i : ℝ) + 1) * t = 3 * ((i : ℝ) + 1) * t - 2 * t by ring]
      linarith
    rw [h1] at h2
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at h2
    linarith
  rw [hpi, Real.sin_pi_div_two_sub] at e2
  rw [e1]; linarith

/-- The leader is in the middle column. -/
theorem lead_col (C : Fix col x y e l) : ((e l : ℕ) : ℝ) = half n := by
  obtain ⟨h, hn⟩ := C.ho
  have hh : half n = h := by unfold half; rw [hn]; push_cast; ring
  have hlt : h < n := by omega
  by_contra hne
  have hj : e (e.symm ⟨h, hlt⟩) = ⟨h, hlt⟩ := by simp
  have hjl : e.symm ⟨h, hlt⟩ ≠ l := fun h' => hne (by rw [← h', hj, hh])
  exact SevenSpanMid.foll_zero C.ho C.hn C.hc C.hl hjl (by rw [SevenSpanOdd.col_at C.hc (C.inn hjl), hj, hh, sub_self])

/-- **All followers but two cost more than `1/10`**, three colours, nine robots or more. -/
theorem dear (C : Fix col x y e l) (c3 : (palette col).card = 3) (h9 : 9 ≤ n) {P : Finset (Fin n)} (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (i q : Fin n) :
    ∃ j, j ≠ l ∧ j ≠ i ∧ j ≠ q ∧ j ∉ P := by
  by_contra h
  push Not at h
  obtain ⟨t0, t1⟩ := tau_le h9
  have pos : ∀ j, j ≠ l → 0 ≤ wt n (palette col).card e j := fun j hj => (wt_pos C hj).le
  have hQ : ∀ j ∈ ({i, q} : Finset (Fin n)).erase l, j ≠ l := fun j hj => Finset.ne_of_mem_erase hj
  have hP : ∀ j ∈ P, j ≠ l := fun j hj h => hl (h ▸ hj)
  have a1 : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ ∑ j ∈ P ∪ ({i, q} : Finset (Fin n)).erase l, wt n (palette col).card e j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => pos j ((Finset.mem_union.1 hj).elim (hP j) (hQ j))
    have hj := Finset.ne_of_mem_erase hj
    by_cases h1 : j = i
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hj, by simp [h1]⟩)
    by_cases h2 : j = q
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hj, by simp [h2]⟩)
    exact Finset.mem_union_left _ (h j hj h1 h2)
  have a2 := Finset.sum_union_inter (s₁ := P) (s₂ := ({i, q} : Finset (Fin n)).erase l) (f := fun j => wt n (palette col).card e j)
  have a3 : 0 ≤ ∑ j ∈ P ∩ ({i, q} : Finset (Fin n)).erase l, wt n (palette col).card e j := Finset.sum_nonneg fun j hj => pos j (hP j (Finset.mem_inter.1 hj).1)
  have a4 := Finset.sum_le_card_nsmul (({i, q} : Finset (Fin n)).erase l) (fun j => wt n (palette col).card e j) (Real.pi / ((n : ℝ) * (3 : ℕ)) / 3) fun j _ => by
    simp only [c3]; exact wt_step h9
  have a5 : (((({i, q} : Finset (Fin n)).erase l).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_le_two
  rw [nsmul_eq_mul] at a4
  have a6 := wt_all C.ho h9 (lead_col C)
  rw [c3] at a1 a2 a3 a4 hp
  generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t at *
  have b1 := Real.sin_le t0.le
  have b2 := Real.one_sub_sq_div_two_le_cos (x := t / 2)
  have b3 : (((({i, q} : Finset (Fin n)).erase l).card : ℕ) : ℝ) * (t / 3) ≤ 2 * (t / 3) := mul_le_mul_of_nonneg_right a5 (by linarith)
  nlinarith

end prices

end SevenOddCount

/-! ## Nested followers (moved here from `SevenOddFinal`, with the old names) -/

namespace SevenOddFinal

open SevenOddCount (lead_col)

section team

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l : Fin n} {P : Finset (Fin n)}

/-- **Of the followers nearer to the middle than a paid one, at most one is not paid.** -/
def Nest {n : ℕ} (x : Fin n → ℝ × ℝ) (l : Fin n) (P : Finset (Fin n)) : Prop :=
  ∀ c ∈ P, ∀ j j', j ≠ l → j' ≠ l → j ≠ j' → |(x j).1| < |(x c).1| → |(x j').1| < |(x c).1| → j ∈ P ∨ j' ∈ P

/-- A follower is a number `d ≥ 1` of columns from the middle one. -/
theorem dist (C : Fix col x y e l) (hj : j ≠ l) : ∃ d : ℕ, 1 ≤ d ∧ 2 * d + 1 ≤ n ∧ |((e j : ℕ) : ℝ) - half n| = d ∧ |(x j).1| = d := by
  have hm := lead_col C
  obtain ⟨h, hn⟩ := C.ho
  have hh : half n = h := by unfold half; rw [hn]; push_cast; ring
  have hel : (e l : ℕ) = h := by rw [hh] at hm; exact_mod_cast hm
  have hne : (e j : ℕ) ≠ h := fun h' => hj (e.injective (Fin.ext (h'.trans hel.symm)))
  have hlt := (e j).isLt
  have key : ∃ d : ℕ, 1 ≤ d ∧ 2 * d + 1 ≤ n ∧ |((e j : ℕ) : ℝ) - half n| = d := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · refine ⟨h - (e j : ℕ), by omega, by omega, ?_⟩
      rw [hh, Nat.cast_sub h1.le, abs_sub_comm, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 h1.le])]
    · refine ⟨(e j : ℕ) - h, by omega, by omega, ?_⟩
      rw [hh, Nat.cast_sub h1.le, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 h1.le])]
  obtain ⟨d, d1, d2, d3⟩ := key
  exact ⟨d, d1, d2, d3, by rw [col_at C.hc (C.inn hj)]; exact d3⟩

/-- **Two followers in the columns at the distance `d`.** -/
theorem at_col (C : Fix col x y e l) {d : ℕ} (d1 : 1 ≤ d) (d2 : 2 * d + 1 ≤ n) : ∃ a b, a ≠ l ∧ b ≠ l ∧ a ≠ b ∧ |(x a).1| = d ∧ |(x b).1| = d := by
  have hm := lead_col C
  obtain ⟨h, hn⟩ := C.ho
  have hh : half n = h := by unfold half; rw [hn]; push_cast; ring
  have hel : (e l : ℕ) = h := by rw [hh] at hm; exact_mod_cast hm
  have ha : ((e (e.symm ⟨h - d, by omega⟩) : Fin n) : ℕ) = h - d := by rw [e.apply_symm_apply]
  have hb : ((e (e.symm ⟨h + d, by omega⟩) : Fin n) : ℕ) = h + d := by rw [e.apply_symm_apply]
  have a1 : e.symm ⟨h - d, by omega⟩ ≠ l := fun h' => by rw [h', hel] at ha; omega
  have b1 : e.symm ⟨h + d, by omega⟩ ≠ l := fun h' => by rw [h', hel] at hb; omega
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨_, _, a1, b1, fun h' => by rw [h', hb] at ha; omega, ?_, ?_⟩
  · rw [col_at C.hc (C.inn a1), ha, hh, Nat.cast_sub (by omega), show (h : ℝ) - d - h = -d by ring, abs_neg, abs_of_nonneg d0]
  · rw [col_at C.hc (C.inn b1), hb, hh]; push_cast; rw [show (h : ℝ) + d - h = d by ring, abs_of_nonneg d0]

theorem Nest.move (N : Nest x l P) (C : Fix col x y e l) (C' : Fix col x' y' e l) (hl : l ∉ P) : Nest x' l P := fun c hc j j' j1 j2 h => by
  rw [C.same C' j1, C.same C' j2, C.same C' fun h' => hl (h' ▸ hc)]
  exact N c hc j j' j1 j2 h

end team

end SevenOddFinal

namespace SevenOddCount

open SevenOddFinal (Nest dist at_col)

/-! ## Four colours: what all followers but three cost together -/

section four

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j l a b c : Fin n} {u : ℝ} {κ d : ℕ} {P : Finset (Fin n)}

/-- A price with the angle in the middle of its step, any number of colours and any rank. -/
theorem cost_mid (hκ : 0 < κ) (hn : 0 < n) (hu : |u| = d) (k : ℕ) :
    cost n κ u k = 2 / 3 * (Real.sin (Real.pi / ((n : ℝ) * κ) / 2) * Real.cos ((κ * ((d : ℝ) - 1) + k - 1 / 2) * (Real.pi / ((n : ℝ) * κ)))) := by
  have h : ang n κ 0 u k = (κ * ((d : ℝ) - 1) + k) * (Real.pi / ((n : ℝ) * κ)) := by
    have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold ang; rw [sub_zero, hu]; ring
  unfold cost
  rw [h, Real.sin_sub_sin]
  generalize Real.pi / ((n : ℝ) * κ) = t
  generalize κ * ((d : ℝ) - 1) + (k : ℝ) = z
  rw [show (z * t - (z * t - t)) / 2 = t / 2 by ring, show (z * t + (z * t - t)) / 2 = (z - 1 / 2) * t by ring]
  ring

/-- The least price of a follower `d` columns from the middle, four colours. -/
def least4 (n d : ℕ) : ℝ := 2 / 3 * (Real.sin (Real.pi / ((n : ℝ) * (4 : ℕ)) / 2) * Real.cos ((4 * d - 1 / 2) * (Real.pi / ((n : ℝ) * (4 : ℕ)))))

theorem wt_least (C : Fix col x y e l) (c4 : (palette col).card = 4) (hj : j ≠ l) (hd : |(x j).1| = d) : wt n (palette col).card e j = least4 n d := by
  rw [wt_eq C hj, c4, cost_mid (by norm_num) (by have := C.hn; omega) hd]
  unfold least4
  congr 4; push_cast; ring

/-- The step `τ = π / (4 n)` of the angles of the signals, for nine robots or more. -/
theorem tau4 (h9 : 9 ≤ n) : 0 < Real.pi / ((n : ℝ) * (4 : ℕ)) ∧ Real.pi / ((n : ℝ) * (4 : ℕ)) ≤ 0.08727 ∧ 4 * (n : ℝ) * (Real.pi / ((n : ℝ) * (4 : ℕ))) = Real.pi := by
  have hn : (9 : ℝ) ≤ n := by exact_mod_cast h9
  have hp := Real.pi_pos
  refine ⟨by positivity, ?_, by field_simp; push_cast; ring⟩
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [Real.pi_lt_d4]

/-- **If all followers but three are paid and the paid ones are nested**, then all are paid but the two in the outermost columns and one more. -/
theorem cover (C : Fix col x y e l) {h : ℕ} (hn : n = 2 * h + 1) (N : Nest x l P) (H : ∀ j, j ≠ l → j ≠ a → j ≠ b → j ≠ c → j ∈ P) :
    ∃ u v w, u ≠ l ∧ v ≠ l ∧ w ≠ l ∧ |(x u).1| = h ∧ |(x v).1| = h ∧ ∀ j, j ≠ l → j ∉ P → j = u ∨ j = v ∨ j = w := by
  obtain ⟨u, v, hu, hv, huv, eu, ev⟩ := at_col C (d := h) (by have := C.hn; omega) (by omega)
  have far : ∀ j, j ≠ l → j ≠ u → j ≠ v → |(x j).1| < h := fun j j1 j2 j3 => by
    obtain ⟨d, d1, d2, -, d4⟩ := dist C j1
    rw [d4]
    have : d ≤ h := by omega
    refine lt_of_le_of_ne (by exact_mod_cast this) fun hd => ?_
    rw [← d4] at hd
    have no : ∀ {f g : Fin n}, f ≠ l → g ≠ l → f ≠ g → (x f).1 ≠ (x g).1 := fun h1 h2 h3 h4 => h3 (same_col C.hc (C.inn h1) (C.inn h2) h4)
    have g1 := (abs_eq_abs.1 (hd.trans eu.symm)).resolve_left (no j1 hu j2)
    have g2 := (abs_eq_abs.1 (hd.trans ev.symm)).resolve_left (no j1 hv j3)
    exact no hu hv huv (by linarith)
  by_cases hw : ∃ w, w ≠ l ∧ w ≠ u ∧ w ≠ v ∧ w ∉ P
  swap
  · push Not at hw
    exact ⟨u, v, u, hu, hv, hu, eu, ev, fun j j1 j2 => by
      by_contra h'
      push Not at h'
      exact j2 (hw j j1 h'.1 h'.2.1)⟩
  obtain ⟨w, w1, w2, w3, w4⟩ := hw
  refine ⟨u, v, w, hu, hv, w1, eu, ev, fun j j1 j2 => ?_⟩
  by_contra h'
  push Not at h'
  obtain ⟨g1, g2, g3⟩ := h'
  have hj := far j j1 g1 g2
  have hw := far w w1 w2 w3
  have uP : u ∉ P := fun h => (N u h j w j1 w1 g3 (by rw [eu]; exact hj) (by rw [eu]; exact hw)).elim j2 w4
  have vP : v ∉ P := fun h => (N v h j w j1 w1 g3 (by rw [ev]; exact hj) (by rw [ev]; exact hw)).elim j2 w4
  have h4 : ({j, w, u, v} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [g1, g2, g3]), Finset.card_insert_of_notMem (by simp [w2, w3]), Finset.card_pair huv]
  have h5 : ({j, w, u, v} : Finset (Fin n)) ⊆ {a, b, c} := fun z hz => by
    have : z ≠ l ∧ z ∉ P := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨j1, j2⟩
      · exact ⟨w1, w4⟩
      · exact ⟨hu, uP⟩
      · exact ⟨hv, vP⟩
    by_contra h'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h'
    exact this.2 (H z this.1 h'.1 h'.2.1 h'.2.2)
  have := (Finset.card_le_card h5).trans Finset.card_le_three
  omega

/-- All followers together, four colours. -/
theorem total4 (C : Fix col x y e l) (c4 : (palette col).card = 4) {h : ℕ} (hn : n = 2 * h + 1) : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j = 2 * ∑ i ∈ Finset.range h, least4 n (i + 1) := by
  subst hn
  have hh : half (2 * h + 1) = h := by unfold half; push_cast; ring
  have hel : (e l : ℕ) = h := by have := lead_col C; rw [hh] at this; exact_mod_cast this
  have ew : ∀ j, j ≠ l → wt (2 * h + 1) (palette col).card e j = least4 (2 * h + 1) (if (e j : ℕ) < h then h - (e j : ℕ) else (e j : ℕ) - h) := fun j hj => by
    refine wt_least C c4 hj ?_
    rw [col_at C.hc (C.inn hj), hh]
    split_ifs with hc
    · rw [Nat.cast_sub hc.le, abs_sub_comm, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hc.le])]
    · have hc := not_lt.1 hc
      rw [Nat.cast_sub hc, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hc])]
  rw [← sum_sides, ← Fin.sum_univ_eq_sum_range (fun c => if c = h then 0 else least4 (2 * h + 1) (if c < h then h - c else c - h)), ← Equiv.sum_comp e, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), ite_eq_left hel, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.ne_of_mem_erase hj
  rw [ew j hj, ite_eq_right fun h' => hj (e.injective (Fin.ext (Eq.trans h' hel.symm)))]

/-- One least price is at most that of a follower next to the middle column, and at most `τ / 3`. -/
theorem least4_le (h9 : 9 ≤ n) (d1 : 1 ≤ d) (d2 : 2 * d + 1 ≤ n) : least4 n d ≤ least4 n 1 ∧ least4 n d ≤ Real.pi / ((n : ℝ) * (4 : ℕ)) / 3 := by
  obtain ⟨t0, t1, ht⟩ := tau4 h9
  unfold least4
  generalize Real.pi / ((n : ℝ) * (4 : ℕ)) = t at *
  have e1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
  have e2 : 2 * (d : ℝ) + 1 ≤ n := by exact_mod_cast d2
  have s0 : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  have s1 : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
  have c1 : Real.cos ((4 * d - 1 / 2) * t) ≤ Real.cos ((4 * (1 : ℕ) - 1 / 2) * t) := Real.cos_le_cos_of_nonneg_of_le_pi (by push_cast; nlinarith) (by nlinarith) (by push_cast; nlinarith)
  have h1 := mul_le_mul_of_nonneg_left c1 s0
  have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one ((4 * d - 1 / 2) * t)) s0
  exact ⟨by linarith, by linarith⟩

/-- **The inner columns from below**, four colours, eleven robots or more: all but the outermost column, on one side. -/
theorem low4 {h : ℕ} (hn : n = 2 * h + 1) (h5 : 5 ≤ h) : (Real.cos (4 * (Real.pi / ((n : ℝ) * (4 : ℕ)))) - Real.sin (2 * (Real.pi / ((n : ℝ) * (4 : ℕ))))) / 12 ≤ ∑ i ∈ Finset.range (h - 1), least4 n (i + 1) := by
  obtain ⟨t0, t1, ht⟩ := tau4 (n := n) (by omega)
  have hh : (n : ℝ) = 2 * h + 1 := by rw [hn]; push_cast; ring
  unfold least4
  generalize Real.pi / ((n : ℝ) * (4 : ℕ)) = t at *
  have tele := Finset.sum_range_sub (fun i : ℕ => Real.sin ((4 * i + 2) * t) / 12) (h - 1)
  have top : Real.sin ((4 * ((h - 1 : ℕ) : ℝ) + 2) * t) = Real.cos (4 * t) := by
    rw [← Real.sin_pi_div_two_sub, Nat.cast_sub (by omega)]
    congr 1; push_cast; rw [hh] at ht; linarith
  rw [top] at tele
  simp only [Nat.cast_zero, mul_zero, zero_add] at tele
  rw [sub_div, ← tele]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi : ((i : ℕ) : ℝ) + 2 ≤ h := by exact_mod_cast (by have := Finset.mem_range.1 hi; omega : i + 2 ≤ h)
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have b0 : 0 ≤ (i : ℝ) * t := mul_nonneg i0 t0.le
  have b1 : ((i : ℝ) + 2) * t ≤ h * t := mul_le_mul_of_nonneg_right hi t0.le
  have b2 : 4 * (h * t) = Real.pi / 2 - 2 * t := by rw [hh] at ht; linarith
  have e1 : Real.sin ((4 * ((i + 1 : ℕ) : ℝ) + 2) * t) - Real.sin ((4 * (i : ℝ) + 2) * t) = 2 * Real.sin (4 * (t / 2)) * Real.cos (4 * ((i : ℝ) + 1) * t) := by
    rw [Real.sin_sub_sin]; push_cast; congr 2 <;> ring_nf
  have s0 : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  have s4 : Real.sin (4 * (t / 2)) ≤ 4 * Real.sin (t / 2) := by
    rw [show 4 * (t / 2) = 2 * (2 * (t / 2)) by ring, Real.sin_two_mul, Real.sin_two_mul]
    have q1 := Real.cos_le_one (t / 2)
    have q2 := Real.cos_le_one (2 * (t / 2))
    have q3 : 0 ≤ Real.cos (t / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
    have q4 := mul_nonneg s0 q3
    nlinarith [mul_le_mul_of_nonneg_left q1 s0]
  have c0 : 0 ≤ Real.cos (4 * ((i : ℝ) + 1) * t) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos]) (by nlinarith)
  have c1 : Real.cos (4 * ((i : ℝ) + 1) * t) ≤ Real.cos ((4 * ((i + 1 : ℕ) : ℝ) - 1 / 2) * t) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by push_cast; nlinarith) (by nlinarith [Real.pi_pos]) (by push_cast; nlinarith)
  have m1 := mul_le_mul_of_nonneg_right s4 c0
  have m2 := mul_le_mul_of_nonneg_left c1 s0
  rw [← sub_div, e1]
  linarith

/-- **The inner columns**: all followers outside the outermost columns but one cost more than `1/10`, four colours, nine robots or more. -/
theorem inner4 {h : ℕ} (hn : n = 2 * h + 1) (h4 : 4 ≤ h) : 1 / 10 < 2 * ∑ i ∈ Finset.range (h - 1), least4 n (i + 1) - least4 n 1 := by
  obtain ⟨t0, t1, ht⟩ := tau4 (n := n) (by omega)
  have hu := (least4_le (n := n) (d := 1) (by omega) le_rfl (by omega)).2
  rcases h4.eq_or_lt with h4 | h5
  · -- nine robots
    obtain rfl : h = 4 := h4.symm
    have n9 : (n : ℝ) = 9 := by rw [hn]; norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show 4 - 1 = 3 from rfl]
    unfold least4
    generalize Real.pi / ((n : ℝ) * (4 : ℕ)) = t at *
    rw [n9] at ht
    have t2 : 0.08726 ≤ t := by linarith [Real.pi_gt_d4]
    have s2 := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
    have s3 : 0.0436 ≤ Real.sin (t / 2) := by
      have : (t / 2) ^ 3 ≤ 0.0001 := by
        have := pow_le_pow_left₀ (by linarith : 0 ≤ t / 2) (by linarith : t / 2 ≤ 0.0437) 3
        exact this.trans (by norm_num)
      linarith
    have cb : ∀ z w c : ℝ, 0 ≤ z → z ≤ w → c ≤ 1 - w ^ 2 / 2 → c ≤ Real.cos z := fun z w c z0 z1 h => by
      have := Real.one_sub_sq_div_two_le_cos (x := z)
      nlinarith
    have c1 : 0.953 ≤ Real.cos ((4 * ((0 + 1 : ℕ) : ℝ) - 1 / 2) * t) := cb _ 0.30545 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    have c2 : 0.785 ≤ Real.cos ((4 * ((1 + 1 : ℕ) : ℝ) - 1 / 2) * t) := cb _ 0.65453 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    have c3 : 0.496 ≤ Real.cos ((4 * ((2 + 1 : ℕ) : ℝ) - 1 / 2) * t) := cb _ 1.00361 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    have m1 := mul_le_mul s3 c1 (by norm_num) (by linarith)
    have m2 := mul_le_mul s3 c2 (by norm_num) (by linarith)
    have m3 := mul_le_mul s3 c3 (by norm_num) (by linarith)
    norm_num at m1 m2 m3 ⊢
    linarith
  -- eleven or more
  have n11 : (11 : ℝ) ≤ n := by exact_mod_cast (by omega : 11 ≤ n)
  have hh : (n : ℝ) = 2 * h + 1 := by rw [hn]; push_cast; ring
  have t3 : Real.pi / ((n : ℝ) * (4 : ℕ)) ≤ 0.0715 := by nlinarith [Real.pi_lt_d4]
  have low := low4 hn h5
  generalize Real.pi / ((n : ℝ) * (4 : ℕ)) = t at *
  have b1 := Real.sin_le (x := 2 * t) (by linarith)
  have b2 := Real.one_sub_sq_div_two_le_cos (x := 4 * t)
  nlinarith

/-- **The inner columns once more**, eleven robots or more: `inner4` with one price of the last but one column less. -/
theorem inner5 {h : ℕ} (hn : n = 2 * h + 1) (h5 : 5 ≤ h) : 1 / 10 < 2 * ∑ i ∈ Finset.range (h - 1), least4 n (i + 1) - least4 n 1 - least4 n (h - 1) := by
  obtain ⟨t0, t1, ht⟩ := tau4 (n := n) (by omega)
  have hu := (least4_le (n := n) (d := 1) (by omega) le_rfl (by omega)).2
  have low := low4 hn h5
  have n11 : (11 : ℝ) ≤ n := by exact_mod_cast (by omega : 11 ≤ n)
  have hh : (n : ℝ) = 2 * h + 1 := by rw [hn]; push_cast; ring
  have t3 : Real.pi / ((n : ℝ) * (4 : ℕ)) ≤ 0.0715 := by nlinarith [Real.pi_lt_d4]
  have hw : least4 n (h - 1) ≤ 13 / 6 * (Real.pi / ((n : ℝ) * (4 : ℕ))) ^ 2 := by
    unfold least4
    generalize Real.pi / ((n : ℝ) * (4 : ℕ)) = t at *
    have h1 : Real.cos ((4 * ((h - 1 : ℕ) : ℝ) - 1 / 2) * t) = Real.sin (13 / 2 * t) := by
      rw [← Real.cos_pi_div_two_sub, Nat.cast_sub (by omega)]
      congr 1; push_cast; rw [hh] at ht; linarith
    rw [h1]
    have h2 := Real.sin_le (x := 13 / 2 * t) (by linarith)
    have h3 := Real.sin_le (x := t / 2) (by linarith)
    have h4 : 0 ≤ Real.sin (13 / 2 * t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have := mul_le_mul h3 h2 h4 (by linarith)
    nlinarith
  generalize Real.pi / ((n : ℝ) * (4 : ℕ)) = t at *
  have b1 := Real.sin_le (x := 2 * t) (by linarith)
  have b2 := Real.one_sub_sq_div_two_le_cos (x := 4 * t)
  nlinarith

/-- **All followers but three cost more than `1/10`, four colours, any odd number of robots from nine on**, if the paid followers are nested.  For `n = 9` the prices alone do not even give this for all followers but two. -/
theorem dear4 (C : Fix col x y e l) (c4 : (palette col).card = 4) (h9 : 9 ≤ n) (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (N : Nest x l P) (a b c : Fin n) :
    ∃ j, j ≠ l ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ∉ P := by
  by_contra hno
  push Not at hno
  obtain ⟨h, hn⟩ := C.ho
  obtain ⟨u, v, w, hu, hv, hw, eu, ev, cov⟩ := cover C hn N hno
  have pos : ∀ j, j ≠ l → 0 ≤ wt n (palette col).card e j := fun j hj => (wt_pos C hj).le
  have key : ∀ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ (if j ∈ P then wt n (palette col).card e j else 0) + (if j = u then wt n (palette col).card e u else 0) +
      (if j = v then wt n (palette col).card e v else 0) + (if j = w then wt n (palette col).card e w else 0) := fun j hj => by
    have hj := Finset.ne_of_mem_erase hj
    have p1 := pos u hu
    have p2 := pos v hv
    have p3 := pos w hw
    have z1 : 0 ≤ if j = u then wt n (palette col).card e u else 0 := by split_ifs <;> simp [p1]
    have z2 : 0 ≤ if j = v then wt n (palette col).card e v else 0 := by split_ifs <;> simp [p2]
    have z3 : 0 ≤ if j = w then wt n (palette col).card e w else 0 := by split_ifs <;> simp [p3]
    by_cases hP : j ∈ P
    · rw [ite_eq_left hP]; linarith
    rw [ite_eq_right hP]
    rcases cov j hj hP with rfl | rfl | rfl
    · rw [ite_eq_left (rfl : j = j)]; linarith
    · rw [ite_eq_left (rfl : j = j)]; linarith
    · rw [ite_eq_left (rfl : j = j)]; linarith
  have s := Finset.sum_le_sum key
  have hP : (Finset.univ.erase l).filter (· ∈ P) = P := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨fun h' => hl (h' ▸ h), h⟩⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, hP, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩),
    ite_eq_left (Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩), ite_eq_left (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩), total4 C c4 hn, wt_least C c4 hu eu, wt_least C c4 hv ev] at s
  obtain ⟨d, d1, d2, -, d4⟩ := dist C hw
  rw [wt_least C c4 hw d4] at s
  have h1 := (least4_le h9 d1 d2).1
  have h2 := inner4 hn (by omega)
  have h3 : ∑ i ∈ Finset.range h, least4 n (i + 1) = ∑ i ∈ Finset.range (h - 1), least4 n (i + 1) + least4 n h := by
    obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
  linarith

/-- **All followers but two cost more than `1/10`**, three or four colours, nine robots or more, if the followers are nested. -/
theorem dear34 (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (N : Nest x l P)
    (i q : Fin n) : ∃ j, j ≠ l ∧ j ≠ i ∧ j ≠ q ∧ j ∉ P := by
  rcases c3 with c3 | c4
  · exact dear C c3 h9 hl hp i q
  · obtain ⟨j, j1, j2, j3, -, j5⟩ := dear4 C c4 h9 hl hp N i q q
    exact ⟨j, j1, j2, j3, j5⟩

end four

/-! ## The account for nine robots or more -/

/-- **The account.**  `ρ` is the height of the row, `V` the level of the last call that was obeyed, of the last good view or of the last homecoming with a pending call, `P` the followers whose calls are paid, `q` the follower that is called
now, for the rank `k`, or the leader if there is none, and `B` the followers that had a wrong call.  This is `SevenOddWrongCalls.Acc` without its three fields about outermost columns, columns next to the middle and low targets of the first
rank, which are made for `n = 7`. -/
structure Acct {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) (q : Fin n) (k : ℕ) (B : Fin n → Prop) : Prop where
  lv : ρ - 1 / 10 ≤ V
  pay : V + ∑ j ∈ P, wt n (palette col).card e j ≤ ρ
  nl : l ∉ P
  fo : ∀ j, j ≠ l → V - (palette col).card - 1 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ V
  gd : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y V j
  ba : ∀ j, B j → j ∈ P ∨ (j = q ∧ q ≠ l ∧ k ≠ rr col q)
  xl : (x l).2 ≤ ρ ∧ (y l).2 ≤ ρ
  hh : |(x l).1| < 2 / 5 → (V - 1 / 3 ≤ (x l).2 ∧ V - 1 / 3 ≤ (y l).2) ∨ ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2
  bk : Bk x y l ρ
  ld : (q = l ∧ Free col x y l ρ V P) ∨ (q ≠ l ∧ Pend col x y l V P q k)
  ns : Nest x l P

/-- **The step of the paid followers** in a *Look* of `i`: they are the same, or the follower `q` that was called before is new among them, and then no other follower but `i` has a low target. -/
def Paid {n : ℕ} (y : Fin n → ℝ × ℝ) (l i q : Fin n) (ρ : ℝ) (P P' : Finset (Fin n)) : Prop :=
  P' = P ∨ (q ≠ l ∧ P' = insert q P ∧ ∀ j, j ≠ l → j ≠ i → j ∉ P' → ρ - 1 / 10 ≤ (y j).2)

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {p z : ℝ × ℝ} {ρ V Ξ t δ : ℝ} {k : ℕ} {P : Finset (Fin n)} {B B' : Fin n → Prop}

/-- **A homecoming from a signal point would be so low that it pays for the call**: `p` is the signal point under `V`, and the height of a homecoming from there is `p.2 - |p.1| / 4`.  For large `n` such a homecoming is not excluded;
`SevenOddWrongCalls.too_low` excludes it for `n = 7`. -/
theorem homecoming_pays (C : Fix col x y e l) (hq : q ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hp : p = sig n (palette col).card 0 V (x q).1 k) :
    p.2 - |p.1| / 4 + cost n (palette col).card (x q).1 k ≤ V := by
  obtain ⟨N, s, N1, hs, hN, hlt, hsig⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 k2
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have hκ : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  have t0 : 0 < Real.pi / ((n : ℝ) * ((palette col).card : ℝ)) := div_pos Real.pi_pos (mul_pos hn hκ)
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have h1 : p.2 = V - Real.sin (N * (Real.pi / (n * (palette col).card))) / 3 := by rw [hp, hsig V]
  have h2 : 0 ≤ Real.sin (N * (Real.pi / (n * (palette col).card)) - Real.pi / (n * (palette col).card)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by linarith [Real.pi_pos])
  unfold cost
  rw [hN, h1]
  linarith [abs_nonneg p.1]

namespace Acct

variable (I : Acct col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n)
include I C

theorem pos (hj : j ∈ P) : 0 < wt n (palette col).card e j := wt_pos C fun h => I.nl (h ▸ hj)

theorem top : V ≤ ρ := by
  have := Finset.sum_nonneg fun j (hj : j ∈ P) => (I.pos C hj).le
  linarith [I.pay]

/-- **A new paid follower keeps the nesting**: at its call the nearer followers were paid or on their rows, and now nobody but `i` has a low target without being paid. -/
theorem nest {P' : Finset (Fin n)} (H : Paid y l i q ρ P P') : Nest x l P' := by
  have N := I.ns
  rcases H with rfl | ⟨hq, rfl, high⟩
  · exact N
  intro c hc j j' j1 j2 hne h1 h2
  rcases Finset.mem_insert.1 hc with rfl | hc
  · obtain ⟨-, -, -, -, -, -, hn⟩ := I.ld.resolve_left fun h => hq h.1
    have key : ∀ j, j ≠ l → |(x j).1| < |(x c).1| → j ∉ insert c P → j = i := fun j j1 h1 j3 => by
      by_contra hji
      obtain ⟨d1, d2⟩ := (hn j j1 h1).resolve_left fun h => j3 (Finset.mem_insert_of_mem h)
      have := high j j1 hji j3
      rw [d1, d2, row_eq] at this
      linarith [rr_one col j, I.top C]
    by_contra hc
    push Not at hc
    exact hne ((key j j1 h1 hc.1).trans (key j' j2 h2 hc.2).symm)
  · exact (N c hc j j' j1 j2 hne h1 h2).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem

include c3 h9

/-- **A pin**: besides any two followers there is one that rests or has an old target. -/
theorem pin (i : Fin n) : ∃ j, j ≠ l ∧ j ≠ i ∧ j ≠ q ∧ j ∉ P := dear34 C c3 h9 I.nl (by linarith [I.pay, I.lv]) I.ns i q

/-- **The level of a call or of a good view** is between `ρ - 1/10` and the present level, and it is the present one if some follower rests on its row for this. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (h3 : |(x l).1| < 2 / 5) :
    ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V ∧ ∀ j, j ≠ l → j ≠ i → Dn col x y V j → Ξ = V := by
  obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c3 h9 i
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

/-- **A call is paid.**  `q` was called, and the next call (of `i`) or the next good view has a level lower by the price: `q` goes to the paid followers. -/
theorem paid (hq : q ≠ l) (H : Pend col x y l V P q k) (hc : Ξ + cost n (palette col).card (x q).1 k ≤ V) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j)
    (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (h3 : |(x l).1| < 2 / 5) :
    Ξ < V ∧ Ξ + ∑ j ∈ insert q P, wt n (palette col).card e j ≤ ρ ∧ ∀ j, j ≠ l → j ≠ i → j ∉ insert q P → ρ - 1 / 10 ≤ (y j).2 := by
  obtain ⟨k1, k2, -⟩ := H
  obtain ⟨-, -, hd⟩ := I.level C c3 h9 hG h1 h2 h3
  have w1 := wt_le C hq k1 k2
  have w0 := wt_pos C hq
  have hlt : Ξ < V := by linarith
  refine ⟨hlt, ?_, fun j j1 j2 j3 => ?_⟩
  · have hp := I.pay
    by_cases hP : q ∈ P
    · rw [Finset.insert_eq_of_mem hP]; linarith
    · rw [Finset.sum_insert hP]; linarith
  · have hj := fun h => j3 (Finset.mem_insert.2 h)
    exact (I.gd j j1 (fun h => hj (.inl h)) fun h => hj (.inr h)).resolve_right fun h => hlt.ne (hd j j1 j2 h)

omit c3 h9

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

include c3 in
/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have hy := (I.sides C).2 h1.ge
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ ρ - 7 := by
    rcases I.bk (.inl h1.le) with h' | ⟨-, j, hj, h'⟩ | ⟨h', -, h''⟩
    · exact absurd hy (not_le.2 h')
    · have := h3 j (C.inn hj); linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have := (I.fo f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1
  have : ((palette col).card : ℝ) ≤ 4 := by exact_mod_cast (by omega : (palette col).card ≤ 4)
  linarith [key.2, I.lv]

/-- **A move keeps the account.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Acct col x' y e l ρ V P q k B := by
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
  refine ⟨I.lv, I.pay, I.nl, fun j hj => ?_, fun j j1 j2 j3 => (I.gd j j1 j2 j3).imp_right dn, I.ba, ⟨h.le I.xl.1 I.xl.2, I.xl.2⟩,
    fun hx => (I.hh (lt hx)).imp_left fun h' => ⟨h.ge h'.1 h'.2, h'.2⟩, fun hx => ?_, ?_, I.ns.move C C' I.nl⟩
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

/-- **The account with a new call.** -/
theorem of_call {P' : Finset (Fin n)} {k' : ℕ} (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k')
    (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hN : ∀ j, j ≠ l → |(x j).1| < |(x i).1| → (x j).2 = rowOf col Ξ j) (r1 : (x i).2 ≤ Ξ) (r2 : row Ξ k' ≤ (y' i).2) (r3 : (y' i).2 ≤ (x i).2)
    (hv : ρ - 1 / 10 ≤ Ξ) (hV : Ξ ≤ V) (hp : Ξ + ∑ j ∈ P', wt n (palette col).card e j ≤ ρ) (hl : l ∉ P') (hN' : Nest x l P')
    (ho : ∀ j, j ≠ l → j ≠ i → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) (hh : Ξ - 1 / 3 ≤ (y l).2 ∨ ∀ j, j ≠ l → j ≠ i → j ∉ P' → ρ - 1 / 10 ≤ (y j).2)
    (hO : Out (x l) (y l) (fun _ : Fin n => False) x) (hB : ∀ j, B' j → j ∈ P' ∨ (j = i ∧ k' ≠ rr col i)) : Acct col x y' e l ρ Ξ P' i k' B' := by
  have hyl : y' l = y l := hy l hi.symm
  have hr := rr_one col
  have hk : (k' : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have hG' : ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ Ξ := fun j j1 j2 => by
    rcases hG j j1 j2 with h | h
    · exact h.le
    · rw [h, row_eq]; linarith [hr j]
  have dn : ∀ {j}, j ≠ i → Dn col x y Ξ j → Dn col x y' Ξ j := fun {j} j1 h => by unfold Dn at h ⊢; rw [hy j j1]; exact h
  have hρ : Ξ ≤ ρ := by linarith [I.top C]
  obtain ⟨-, -, h3, h4, -⟩ := C.facts hi k1 k2 hs
  unfold row at r2
  refine ⟨hv, hp, hl, fun j hj => ?_, fun j j1 j2 j3 => ?_, fun j hj => (hB j hj).imp_right fun h => ⟨h.1, hi, h.2⟩, by rw [hyl]; exact I.xl, fun _ => ?_, by unfold Bk; rw [hyl]; exact I.bk,
    .inr ⟨hi, k1, k2, ⟨_, hs, Fl.self h4⟩, by rw [hyl]; exact hO, by linarith, fun j j1 j2 => ?_⟩, hN'⟩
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

include c3 h9

/-- **A follower looks**, with all that is known of the step: the final phase; or nothing is new; or the follower is called for a rank `k'` under a level `Ξ`, and the paid followers go on as in `Paid`. -/
theorem foll_step (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i))
    (hB : ∀ j, B' j → B j ∨ (j = i ∧ (y' i).2 < (x i).2 ∧ ∃ Ξ k', 1 ≤ k' ∧ k' ≤ (palette col).card ∧ k' ≠ rr col i ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k')) :
    LastPhase col x l ∨ (y' = y ∧ Acct col x y' e l ρ V P q k B') ∨ ∃ Ξ P' k', (1 ≤ k' ∧ k' ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k') ∧ (x l).1 ≠ 0 ∧ Ξ ≤ V ∧
      (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) ∧ (∀ j, j ≠ l → |(x j).1| < |(x i).1| → (x j).2 = rowOf col Ξ j) ∧ Acct col x y' e l ρ Ξ P' i k' B' ∧ Paid y l i q ρ P P' := by
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    refine .inr (.inl ⟨this, ?_⟩)
    rw [this]
    exact { I with ba := fun j hj => I.ba j ((hB j hj).resolve_right fun h => by rw [hz] at h; exact lt_irrefl _ h.2.1) }
  by_cases h0 : (x l).1 = 0
  · rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h0, i, M, h⟩
    · exact absurd h0 h
  refine .inr (.inr ?_)
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨Ξ, k', k1, k2, hs, hG, hN, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hi hL hz
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, v3⟩ := I.level C c3 h9 hG f3.le f2.le hlt
  have bad : ∀ j, B' j → B j ∨ (j = i ∧ k' ≠ rr col i) := fun j hj => (hB j hj).imp_right fun ⟨h1, _, Ξ', k'', a1, a2, a3, a4⟩ =>
    ⟨h1, by rw [(C.dec hi hi k1 k2 a1 a2 hs a4).2]; exact a3⟩
  have hdn : ∀ {j}, Ξ = V → Dn col x y V j → Dn col x y Ξ j := fun {j} h h' => by rw [h]; exact h'
  -- the call at the present level, or with a new level, without a payment
  have same : (∀ j, j ≠ l → j ≠ i → j ≠ q) → Out (x l) (y l) (fun _ : Fin n => False) x → (∀ j, B' j → j ∈ P ∨ (j = i ∧ k' ≠ rr col i)) →
      ∃ Ξ P' k', (1 ≤ k' ∧ k' ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k') ∧ (x l).1 ≠ 0 ∧ Ξ ≤ V ∧
      (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) ∧ (∀ j, j ≠ l → |(x j).1| < |(x i).1| → (x j).2 = rowOf col Ξ j) ∧ Acct col x y' e l ρ Ξ P' i k' B' ∧ Paid y l i q ρ P P' := fun hq hO hb => by
    refine ⟨Ξ, P, k', ⟨k1, k2, hs⟩, h0, v2, hG, hN, I.of_call C hi hy k1 k2 hs hG hN r2 z2 z3 v1 v2 (by linarith [I.pay]) I.nl I.ns (fun j j1 j2 j3 => ?_) ?_ hO hb, .inl rfl⟩
    · exact (I.gd j j1 (hq j j1 j2) j3).imp_right fun h => hdn (v3 j j1 j2 h) h
    · rcases I.hh hlt with h | h
      · exact .inl (by linarith [h.2])
      · exact .inr fun j j1 j2 j3 => h j j1 (hq j j1 j2) j3
  rcases I.ld with ⟨rfl, H⟩ | ⟨hq, H⟩
  · refine same (fun j j1 _ => j1) ?_ fun j hj => (bad j hj).imp_left fun h => (I.ba j h).resolve_right fun h' => h'.2.1 rfl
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
      obtain ⟨j, j1, j2, -, j4⟩ := I.pin C c3 h9 i
      have hr := rr_one col j
      rcases hG j j1 j2 with g | g
      · linarith [(h5 j j1).1]
      · rw [row_eq] at g
        linarith [h6 j j1 j4, (I.fo j j1).2.1, I.top C]
  · obtain ⟨m1, m2, ⟨p, hp, hF⟩, hO, hyq, hn⟩ := id H
    rcases pays C hq hi m1 m2 k1 k2 hp hF zero_le_one le_rfl (by rw [onWay_one]; exact hs) with hc | ⟨-, -, rfl, rfl⟩
    · obtain ⟨w1, w2, w5⟩ := I.paid C c3 h9 hq H hc hG f3.le f2.le hlt
      refine ⟨Ξ, insert q P, k', ⟨k1, k2, hs⟩, h0, v2, hG, hN, I.of_call C hi hy k1 k2 hs hG hN r2 z2 z3 v1 v2 w2 (fun h => ?_) (I.nest C (.inr ⟨hq, rfl, w5⟩))
        (fun j j1 j2 j3 => .inl (w5 j j1 j2 j3)) (.inr w5) hO fun j hj => ?_, .inr ⟨hq, rfl, w5⟩⟩
      · rcases Finset.mem_insert.1 h with h | h
        · exact hq h.symm
        · exact I.nl h
      · refine (bad j hj).imp_left fun h => ?_
        rcases I.ba j h with h | h
        · exact Finset.mem_insert_of_mem h
        · rw [h.1]; exact Finset.mem_insert_self _ _
    · refine same (fun j _ j2 => j2) hO fun j hj => ?_
      rcases bad j hj with h | h
      · exact (I.ba j h).imp_right fun h => ⟨h.1, h.2.2⟩
      · exact .inr h

/-- **A follower looks**: the final phase, or the account goes on, and a wrong call of this follower is in it. -/
theorem foll_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i))
    (hB : ∀ j, B' j → B j ∨ (j = i ∧ (y' i).2 < (x i).2 ∧ ∃ Ξ k', 1 ≤ k' ∧ k' ≤ (palette col).card ∧ k' ≠ rr col i ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k')) :
    LastPhase col x l ∨ ∃ V' P' q' k', Acct col x y' e l ρ V' P' q' k' B' :=
  (I.foll_step C c3 h9 hW hi hyi hy hT hB).imp_right fun h => h.elim (fun h => ⟨V, P, q, k, h.2⟩) fun ⟨Ξ, P', k', _, _, _, _, _, h, _⟩ => ⟨Ξ, P', i, k', h⟩

omit c3 h9 in
/-- **The account with a good view.** -/
theorem of_view {P' : Finset (Fin n)} {g : Fin n} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t') (h3 : t = 1 → (x g).2 = rowOf col Ξ g)
    (hv : ρ - 1 / 10 ≤ Ξ) (hV : Ξ ≤ V) (hp : Ξ + ∑ j ∈ P', wt n (palette col).card e j ≤ ρ) (hl : l ∉ P') (hN' : Nest x l P')
    (ho : ∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) (hB : ∀ j, B' j → j ∈ P') : Acct col x y' e l ρ Ξ P' l 0 B' := by
  have hr := rr_one col
  have hρ := I.top C
  obtain ⟨-, a1, a2, -⟩ := C.ray hg t0 t1 h1
  obtain ⟨-, b1, b2, b3⟩ := C.ray hg t0' t1' h2
  refine ⟨hv, hp, hl, fun j hj => ?_, fun j j1 _ j3 => ?_, fun j hj => .inl (hB j hj), ⟨by linarith, by linarith⟩, fun _ => .inl ⟨a1, b1⟩, fun _ => .inl (by linarith),
    .inl ⟨rfl, .inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, fun h => .inr (h3 h).le⟩)⟩, hN'⟩
  · rw [hy j hj]
    refine ⟨by linarith [(I.fo j hj).1], (I.fo j hj).2.1, ?_⟩
    rcases hG j hj with h | h
    · exact h.le
    · rw [h, row_eq]; linarith [hr j]
  · have := ho j j1 j3
    unfold Dn at this ⊢; rw [hy j j1]; exact this

/-- **A good view under `Ξ`**: no call is pending under the new level, and the call before is paid if it was not the right one. -/
theorem good_step {g : Fin n} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hB : ∀ j, B' j → B j) (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t') (h3 : t = 1 → (x g).2 = rowOf col Ξ g) :
    Ξ ≤ V ∧ ∃ P', Acct col x y' e l ρ Ξ P' l 0 B' ∧ Paid y l l q ρ P P' := by
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg t0 t1 h1
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hG j h
  obtain ⟨v1, v2, v3⟩ := I.level C c3 h9 hG' a1 a2 hlt
  have hdn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y Ξ j := fun {j} j1 h' => by rw [v3 j j1 j1 h']; exact h'
  refine ⟨v2, ?_⟩
  have same : (∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) → (∀ j, B' j → j ∈ P) →
      ∃ P', Acct col x y' e l ρ Ξ P' l 0 B' ∧ Paid y l l q ρ P P' := fun h h' =>
     ⟨P, I.of_view C hy hg hG t0 t1 t0' t1' h1 h2 h3 v1 v2 (by linarith [I.pay]) I.nl I.ns h h', .inl rfl⟩
  rcases I.ld with ⟨rfl, -⟩ | ⟨hq, H⟩
  · exact same (fun j j1 j3 => (I.gd j j1 j1 j3).imp_right (hdn j1)) fun j hj => (I.ba j (hB j hj)).resolve_right fun h => h.2.1 rfl
  obtain ⟨m1, m2, ⟨p, hp, hF⟩, -, hyq, -⟩ := id H
  rcases pays C hq hg m1 m2 (rk_pos (mem_palette col g)) (rk_le _ _) hp hF t0 t1 h1 with hc | ⟨-, ht, rfl, hk⟩
  · obtain ⟨w1, w2, w5⟩ := I.paid C c3 h9 hq H hc hG' a1 a2 hlt
    refine ⟨insert q P, I.of_view C hy hg hG t0 t1 t0' t1' h1 h2 h3 v1 v2 w2 (fun h => ?_) (I.nest C (.inr ⟨hq, rfl, w5⟩)) (fun j j1 j3 => .inl (w5 j j1 j1 j3)) fun j hj => ?_, .inr ⟨hq, rfl, w5⟩⟩
    · rcases Finset.mem_insert.1 h with h | h
      · exact hq h.symm
      · exact I.nl h
    · rcases I.ba j (hB j hj) with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [h.1]; exact Finset.mem_insert_self _ _
  · have hk : k = rr col g := hk.symm
    have xg := h3 ht
    refine same (fun j j1 j3 => ?_) fun j hj => (I.ba j (hB j hj)).resolve_right fun h => h.2.2 (by rw [h.1] at *; exact hk)
    by_cases hj : j = g
    · right
      subst hj
      refine ⟨Prod.ext (C.yx j1) (le_antisymm (I.fo j j1).2.1 ?_), xg⟩
      rw [xg, row_eq, ← hk]; linarith
    · exact (I.gd j j1 hj j3).imp_right (hdn j1)

/-- **The leader looks**, with all that is known of the step: the final phase; or a rest or a break, with the same account; or a homecoming, with all followers at one height `H`; or a good view under `Ξ`. -/
theorem lead_step (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) (hB : ∀ j, B' j → B j) :
    LastPhase col x l ∨ (Acct col x y' e l ρ V P q k B' ∧ (y' = y ∨ Brk col x l (y' l))) ∨
      ((x l).1 ≠ 0 ∧ |(x l).1| < 2 / 5 ∧ (∃ H, ρ - 1 / 10 ≤ H ∧ (∀ j, j ≠ l → (x j).2 = H) ∧ (x l).2 = H + |(x l).1| / 4) ∧ ∃ V' P' q' k', Acct col x y' e l ρ V' P' q' k' B' ∧ Paid y l l q ρ P P') ∨
      ∃ Ξ P', Ξ ≤ V ∧ Acct col x y' e l ρ Ξ P' l 0 B' ∧ Paid y l l q ρ P P' ∧ (∀ j, j ≠ l → Gd col x Ξ j) ∧ Snd col x l ∧ Sd col x l (y' l) ∧
        ∃ g t t', g ≠ l ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t ∧ y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t' := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    refine .inr (.inl ⟨?_, .inl this⟩)
    rw [this]; exact { I with ba := fun j hj => I.ba j (hB j hj) }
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
    obtain ⟨j, j1, -, j3, j4⟩ := I.pin C c3 h9 l
    have hH : ρ - 1 / 10 ≤ H := by rw [← h1 j j1]; exact (old j j1 j3 j4).trans (I.fo j j1).2.1
    refine .inr (.inr (.inl ⟨h0, hlt, ⟨H, hH, h1, h3⟩, ?_⟩))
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
      refine ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 _ j3 => .inl (old' j j1 j3), fun j hj => I.ba j (hB j hj),
        ⟨I.xl.1, e5.trans I.xl.1⟩, fun _ => .inr fun j j1 _ j3 => old' j j1 j3, fun _ => .inl (e3.trans_lt hlt),
        .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩, I.ns⟩, .inl rfl⟩
      · rw [e1, show (x q).1 * ((1 - β) * (x q).1) = (1 - β) * (x q).1 ^ 2 from by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
      · rw [h1 j hj, e2, h3]; constructor <;> linarith
    · -- the homecoming pays for the pending call
      obtain ⟨f1, f2⟩ := hF.2 hlt
      have hpay := homecoming_pays C hq m1 m2 hp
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
      refine ⟨H, insert q P, l, 0, ⟨hH, ?_, fun h => ?_, fun j hj => ?_, fun j j1 _ j3 => .inl (old' j j1 j3), fun j hj => .inl ?_,
        ⟨I.xl.1, e5.trans I.xl.1⟩, fun _ => .inr fun j j1 _ j3 => old' j j1 j3, fun _ => .inl (e3.trans_lt hlt),
        .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩, I.nest C (i := l) (.inr ⟨hq, rfl, fun j j1 _ j3 => by rw [← hy j j1]; exact old' j j1 j3⟩)⟩, .inr ⟨hq, rfl, fun j j1 _ j3 => by rw [← hy j j1]; exact old' j j1 j3⟩⟩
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
      · rcases I.ba j (hB j hj) with h | h
        · exact Finset.mem_insert_of_mem h
        · rw [h.1]; exact Finset.mem_insert_self _ _
      · rw [e1, show (x l).1 * ((1 - β) * (x l).1) = (1 - β) * (x l).1 ^ 2 from by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
      · rw [h1 j hj, e2, h3]; constructor <;> linarith
  · -- a break
    refine .inr (.inl ⟨⟨I.lv, I.pay, I.nl, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 j2 j3 => ?_, fun j hj => I.ba j (hB j hj), ⟨I.xl.1, K.le.trans I.xl.1⟩, fun hx => ?_,
      fun hx => ?_, ?_, I.ns⟩, .inr K⟩)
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
      · obtain ⟨j, j1, -⟩ := I.pin C c3 h9 l
        have h3 := h3 j j1
        have : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast (by omega : 3 ≤ (palette col).card)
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
    obtain ⟨v, P', h, h'⟩ := I.good_step C c3 h9 hy hB hg hG t0 t1 t0' t1' b1 b2 b3
    exact .inr (.inr (.inr ⟨Ξ, P', v, h, h', hG, hS, hSd, g, t, t', hg, b1, b2⟩))
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨-, hSd'⟩ := hSd.resolve_left hz
  rcases hSd' with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hx : x l = onWay 0 (x l).2 (signalFor col x 0 (x l).2 f) 0 := by rw [onWay_zero]; exact Prod.ext h0 rfl
    obtain ⟨v, P', h, h'⟩ := I.good_step C c3 h9 hy hB hf hG le_rfl zero_le_one b0 b1 hx h3 fun h => absurd h zero_ne_one
    exact .inr (.inr (.inr ⟨_, P', v, h, h', hG, hS, hSd, f, 0, β, hf, hx, h3⟩))
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

/-- **The leader looks**: the final phase, or the account goes on.  A homecoming with a pending call pays for this call. -/
theorem lead_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) (hB : ∀ j, B' j → B j) :
    LastPhase col x l ∨ ∃ V' P' q' k', Acct col x y' e l ρ V' P' q' k' B' := by
  rcases I.lead_step C c3 h9 hW hyl hy hT hB with h | ⟨h, -⟩ | ⟨-, -, -, V', P', q', k', h, -⟩ | ⟨Ξ, P', -, h, -⟩
  · exact .inl h
  · exact .inr ⟨V, P, q, k, h⟩
  · exact .inr ⟨V', P', q', k', h⟩
  · exact .inr ⟨Ξ, P', l, 0, h⟩

include c3 h9

/-- **The account at a call** of `i` under `Ξ`, right or wrong: the prices of the followers that had a wrong call before, but not of `i`, are paid. -/
theorem call_sum {S : Finset (Fin n)} {k' : ℕ} (hi : i ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k') (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j)
    (hS : ∀ j ∈ S, B j) (hiS : i ∉ S) : (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V) ∧ Ξ + ∑ j ∈ S, wt n (palette col).card e j ≤ ρ := by
  obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hs
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, -⟩ := I.level C c3 h9 hG f3.le f2.le hlt
  have hp := I.pay
  have sub : (∀ j ∈ S, j ∈ P) → Ξ + ∑ j ∈ S, wt n (palette col).card e j ≤ ρ := fun h => by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => wt n (palette col).card e j) (fun j hj => h j hj : S ⊆ P) fun j hj _ => (I.pos C hj).le
    linarith
  refine ⟨⟨v1, v2⟩, ?_⟩
  rcases I.ld with ⟨rfl, -⟩ | ⟨hq, H⟩
  · exact sub fun j hj => (I.ba j (hS j hj)).resolve_right fun h => h.2.1 rfl
  obtain ⟨m1, m2, ⟨p, hp', hF⟩, -⟩ := id H
  rcases pays C hq hi m1 m2 k1 k2 hp' hF zero_le_one le_rfl (by rw [onWay_one]; exact hs) with hc | ⟨-, -, rfl, -⟩
  · obtain ⟨-, w2, -⟩ := I.paid C c3 h9 hq H hc hG f3.le f2.le hlt
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => wt n (palette col).card e j) (fun j hj => by
      rcases I.ba j (hS j hj) with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [h.1]; exact Finset.mem_insert_self _ _ : S ⊆ insert q P) fun j hj _ => (wt_pos C fun h => by
        rcases Finset.mem_insert.1 hj with h' | h'
        · exact hq (h'.symm.trans h)
        · exact I.nl (h ▸ h')).le
    linarith
  · exact sub fun j hj => (I.ba j (hS j hj)).resolve_right fun h => hiS (h.1 ▸ hj)

/-- **The account begins anew after a complete call**, as `SevenOddReach.anew`: if all followers with targets at `ρ - 1/10` or higher rest, the account holds for the row `Ξ + 1/10`. -/
theorem anew (hi : i ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k') (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j)
    (hr : ∀ j, j ≠ l → j ≠ i → ρ - 1 / 10 ≤ (y j).2 → y j = x j) (hy : (y i).2 ≤ Ξ - 1) : ρ ≤ Ξ + 1 / 10 ∧ Acct col x y e l (Ξ + 1 / 10) V P q k B := by
  obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hs
  obtain ⟨v1, v2, -⟩ := I.level C c3 h9 hG f3.le f2.le (by linarith)
  have hV := I.top C
  have up : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (y j).2 → Ξ + 1 / 10 - 1 / 10 ≤ (y j).2 := fun j j1 h => by
    by_cases hj : j = i
    · rw [hj] at h; linarith
    have h1 := hr j j1 hj h
    rw [h1] at h ⊢
    rcases hG j j1 hj with g | g
    · linarith
    · rw [row_eq] at g; linarith [rr_one col j]
  have hR : ρ ≤ Ξ + 1 / 10 := by linarith
  refine ⟨hR, by linarith, I.pay.trans hR, I.nl, I.fo, fun j j1 j2 j3 => (I.gd j j1 j2 j3).imp_left (up j j1), I.ba, ⟨I.xl.1.trans hR, I.xl.2.trans hR⟩,
    fun h => (I.hh h).imp_right fun h' j j1 j2 j3 => up j j1 (h' j j1 j2 j3), fun h => (I.bk h).imp_right fun h => h.imp_right fun h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩, ?_, I.ns⟩
  refine I.ld.imp_left fun ⟨h, h'⟩ => ⟨h, ?_⟩
  rcases h' with h' | h' | h' | ⟨a1, a2, a3, a4, a5⟩
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr ⟨a1, a2, a3, a4, fun j j1 j2 => up j j1 (a5 j j1 j2)⟩))

end Acct

/-- **The start of the account**: the leader rests on the row, nearer than `2/5` to the middle, and the followers have their old targets. -/
theorem Acct.start (_ : Fix col x y e l) (hyl : y l = x l) (h1 : |(x l).1| < 2 / 5) (h2 : (x l).2 = ρ) (df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ ρ) (hB : ∀ j, ¬ B j) :
    Acct col x y e l ρ ρ ∅ l 0 B := by
  refine ⟨by linarith, by simp, by simp, fun j hj => ⟨by linarith [df j hj], (df j hj).2⟩, fun j hj _ _ => .inl (df j hj).1, fun j h => absurd h (hB j),
    by rw [hyl, h2]; exact ⟨le_rfl, le_rfl⟩, fun _ => .inl (by rw [hyl, h2]; constructor <;> linarith), fun _ => .inl (by rw [hyl]; exact h1), .inl ⟨rfl, ?_⟩, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  by_cases h0 : (x l).1 = 0
  · exact .inr (.inr (.inl ⟨h0, by rw [hyl], .inr (by rw [hyl])⟩))
  · exact .inl ⟨h0, by rw [hyl]; exact Out.self h0⟩

end state

/-- **The account can be used by the count of `SevenOddReach`**, for every odd `n ≥ 9` and three or four colours. -/
theorem sys_nine {n m : ℕ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {d : ℝ} (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) :
    SevenOddReach.Sys col e l d (fun R x y => ∃ V P q k, Acct col x y e l R V P q k (fun _ => False)) (palette col).card where
  step := fun C C' hL hW H ⟨V, P, q, k, I⟩ => by
    rcases H with ⟨rfl, H⟩ | ⟨i, hyi, rfl, hy, hT⟩
    · exact ⟨V, P, q, k, I.move C H C'⟩
    by_cases hi : i = l
    · subst hi
      exact (I.lead_look C c3 h9 hW hyi hy hT fun _ h => h.elim).resolve_left hL
    · exact (I.foll_look C c3 h9 hW hi hyi hy hT fun _ h => h.elim).resolve_left hL
  call := fun C hi k1 k2 hs hG ⟨V, P, q, k', I⟩ => by
    obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hs
    linarith [(I.level C c3 h9 hG f3.le f2.le (by linarith)).2.1, I.top C]
  anew := fun C hi k1 k2 hs hG hr hy ⟨V, P, q, k', I⟩ => by
    obtain ⟨h1, h2⟩ := I.anew C c3 h9 hi k1 k2 hs hG hr hy
    exact ⟨h1, V, P, q, k', h2⟩
  foll := fun C ⟨V, P, q, k', I⟩ j hj => by
    obtain ⟨f1, f2, f3⟩ := I.fo j hj
    exact ⟨by linarith [I.lv], f2, f3.trans (I.top C)⟩
  lead := fun ⟨_, _, _, _, I⟩ => I.xl
  settled := fun C ⟨_, _, _, _, I⟩ h => I.settled C c3 h

/-! ## Every run after an `Entry` -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Ξ : ℝ} {l : Fin w.1.n} {s t₀ t t₁ T : ℕ}

/-- **Item (1): the account holds along every run after an `Entry`**, for every odd `n ≥ 9` and three or four colours, from the time `t₀` of `Dropped` until the run is over or in the final phase. -/
theorem account_nine (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧
      (Ended r α c l t₀ t ∨ ∃ V P q k, Acct w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k (Had r α c l t₀ t)) := by
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three (c3.elim (fun h => h.ge) fun h => (by norm_num : 3 ≤ 4).trans h.ge)
  have hn : 5 ≤ n := le_trans (by norm_num) h9
  obtain ⟨hα, e, he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have fx : ∀ t ≥ s, Fix col (plc r α c t) (tgt r α c t) e l := fun t t1 =>
    ⟨ho, hn, h2, hw.2.2, fun j => ((sy t t1).2 j).1, fun j => ((sy t t1).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (sy t t1) hl⟩
  refine ⟨e, fun t ht => ⟨fx t (hs.trans ht), ?_⟩⟩
  induction t, ht using Nat.le_induction with
  | base =>
    right
    have C := fx t₀ hs
    obtain ⟨D, hx⟩ := hD
    obtain ⟨hx1, hx2⟩ := hx l C.hl
    obtain ⟨d1, d2⟩ := D.lead l C.hl
    have df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (tgt r α c t₀ j).2 ∧ (tgt r α c t₀ j).2 ≤ (plc r α c t₀ j).2 ∧ (plc r α c t₀ j).2 ≤ ρ := fun j hj => D.foll j (C.inn hj)
    have hx1 : tgt r α c t₀ l = plc r α c t₀ l := hx1
    have hx2 : |(plc r α c t₀ l).1| < 2 / 5 := hx2
    have d1 : (plc r α c t₀ l).2 = ρ := d1
    exact ⟨ρ, ∅, l, 0, .start C hx1 hx2 d1 df fun j ⟨t', _, _, h1, h3, _⟩ => by omega⟩
  | succ t ht ih =>
    rcases ih with ⟨u, u1, u2, h⟩ | ⟨V, P, q, k, I⟩
    · exact .inl ⟨u, u1, by omega, h⟩
    have C := fx t (hs.trans ht)
    have C' := fx (t + 1) (by omega)
    by_cases hW : ∃ h, WaitAt n (Finset.univ.image (plc r α c t)) h
    · exact .inl ⟨t, ht, by omega, .inl (.inr (.inl (I.settled C c3 hW)))⟩
    have fin : LastPhase col (plc r α c t) l → Ended r α c l t₀ (t + 1) := fun h => ⟨t, ht, by omega, .inr h⟩
    have had : ∀ j, Had r α c l t₀ (t + 1) j → Had r α c l t₀ t j ∨ ∃ Ξ k', Wrong r α c l j Ξ k' t := fun j ⟨t', Ξ, k', h1, h3, h4⟩ => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h | h
      · exact .inl ⟨t', Ξ, k', h1, h, h4⟩
      · subst h; exact .inr ⟨Ξ, k', h4⟩
    have only : ∀ {j Ξ k'}, tgt r α c (t + 1) j = tgt r α c t j → ¬ Wrong r α c l j Ξ k' t := fun {j Ξ k'} h ⟨_, _, _, _, h3, h4⟩ => by
      rw [h, h3] at h4; exact lt_irrefl _ h4
    rcases event hδ hr hn h2 (sy t (hs.trans ht)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
    · right
      have J := I.move C h3 ⟨C'.ho, C'.hn, C'.h2, C'.tw, C'.hc, C.hy, C'.hl⟩
      rw [h1]
      exact ⟨V, P, q, k, { J with ba := fun j hj => J.ba j ((had j hj).resolve_right fun ⟨_, _, h⟩ => only (congrFun h1 j) h) }⟩
    · rw [h3]
      by_cases hi : i = l
      · subst hi
        exact (I.lead_look C c3 h9 hW h1 h4 hT fun j hj => (had j hj).resolve_right fun ⟨_, _, h⟩ => only (h4 j h.2.1) h).imp_left fin
      · refine (I.foll_look C c3 h9 hW hi h1 h4 hT fun j hj => (had j hj).imp_right fun ⟨Ξ, k', h⟩ => ?_).imp_left fin
        have hj : j = i := by by_contra hne; exact only (h4 j hne) h
        subst hj
        obtain ⟨-, -, ⟨g1, g2, g3⟩, g4, -, g5⟩ := h
        exact ⟨rfl, g5, Ξ, k', g1, g2, g3, g4⟩

section corollaries

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
  (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hE : ¬ Ended r α c l t₀ t)
include hδ hr ho h9 c3 hEn hl hs hD ht hE

/-- **Item (1), the level of the signals and a pin.**  At any time after `Dropped`, before the run is over or in the final phase: if the leader is at the signal point of `i` for a rank `k` under `Ξ` and all other followers are on `Ξ` or on
their rows, then `Ξ` is within `1/10` below the row of the entry.  And there is a pin: a follower other than `i` that has an old target, at `ρ - 1/10` or higher, or rests on its row for `Ξ`. -/
theorem signal_level {i : Fin w.1.n} {k : ℕ} (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card) (hsg : plc r α c t l = sig w.1.n (palette w.1.col).card 0 Ξ (plc r α c t i).1 k)
    (hG : ∀ j, j ≠ l → j ≠ i → Gd w.1.col (plc r α c t) Ξ j) :
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) := by
  obtain ⟨e, H⟩ := account_nine hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨C, hA⟩ := H t ht
  obtain ⟨V, P, q, k', I⟩ := hA.resolve_left hE
  obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hsg
  obtain ⟨v1, v2, v3⟩ := I.level C c3 h9 hG f3.le f2.le (by linarith)
  obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c3 h9 i
  exact ⟨⟨v1, v2.trans (I.top C)⟩, j, j1, j2, (I.gd j j1 j3 j4).imp_right fun h => by rw [v3 j j1 j2 h]; exact h⟩

/-- **Item (1), the level of a good view**, with a pin besides any one follower `i`. -/
theorem view_level (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) :
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∀ i, ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) := by
  obtain ⟨e, H⟩ := account_nine hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨C, hA⟩ := H t ht
  obtain ⟨V, P, q, k', I⟩ := hA.resolve_left hE
  obtain ⟨g, hg, ⟨u, u0, u1, hu⟩, -, -⟩ := hSr
  obtain ⟨-, b1, b2, b3⟩ := C.ray hg u0 u1 hu
  obtain ⟨v1, v2, v3⟩ := I.level C c3 h9 (i := l) (fun j h _ => hG j h) b1 b2 (by linarith)
  refine ⟨⟨v1, v2.trans (I.top C)⟩, fun i => ?_⟩
  obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c3 h9 i
  exact ⟨j, j1, j2, (I.gd j j1 j3 j4).imp_right fun h => by rw [v3 j j1 j1 h]; exact h⟩

/-- **What the wrong calls cost together**, as `SevenOddWrongCalls.wrong_sum`: at a wrong call of `i` under `Ξ`, the level and the least prices of all **other** followers that had a wrong call since `t₀`, each counted once, are at most `ρ`. -/
theorem wrong_sum {i : Fin w.1.n} {k : ℕ} (hC : Wrong r α c l i Ξ k t) {S : Finset (Fin w.1.n)} (hS : ∀ j ∈ S, Had r α c l t₀ t j) (hiS : i ∉ S) :
    ∃ e : Fin w.1.n ≃ Fin w.1.n, (∀ j, FCol w.1.n (e j) (plc r α c t j).1) ∧ ρ - 1 / 10 ≤ Ξ ∧ Ξ + ∑ j ∈ S, wt w.1.n (palette w.1.col).card e j ≤ ρ := by
  obtain ⟨e, H⟩ := account_nine hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨C, hA⟩ := H t ht
  obtain ⟨V, P, q, k', I⟩ := hA.resolve_left hE
  obtain ⟨hL, hi, ⟨k1, k2, -⟩, hsg, hyi, hlt⟩ := hC
  have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h => hE ⟨t, ht, le_rfl, .inl (.inr (.inl (I.settled C c3 h)))⟩
  have h0 : (plc r α c t l).1 ≠ 0 := (C.facts hi k1 k2 hsg).2.2.2.1
  have hn : 5 ≤ w.1.n := le_trans (by norm_num) h9
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := C.h2
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have hT := (SevenOddHeld.look_turn hδ hr hn h2 (SevenReturns.stay_run hr hn h2 ⟨hα, he⟩ t (hs.trans ht)) hL).2
  have hz : tgt r α c (t + 1) i ≠ plc r α c t i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨Ξ', k'', a1, a2, a3, hG, -⟩ := nearer C hW h0 hi (SevenOddLeftLast.look_of hT) hz
  obtain ⟨-, rfl⟩ := C.dec hi hi k1 k2 a1 a2 hsg a3
  obtain rfl : Ξ = Ξ' := SevenOddReach.sig_level (hsg.symm.trans a3)
  obtain ⟨⟨v1, -⟩, v2⟩ := I.call_sum C c3 h9 hi k1 k2 hsg hG hS hiS
  exact ⟨e, C.hc, v1, v2⟩

end corollaries

/-- **From `Dropped` to the final phase**: within `SevenOddReach.stepsM n (δ / α) κ` epochs the run is over or all robots rest, or it is for the first time in the final phase.  For every odd `n ≥ 9` and three or four colours. -/
theorem drop_last34 (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (hE : r.EpochsBetween (SevenOddReach.stepsM w.1.n (δ / α) (palette w.1.col).card) t₀ T) :
    Soon r α c (ρ * α) t₀ T ∨ ∃ u, t₀ ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l := by
  obtain ⟨e, H⟩ := account_nine hδ hr ho h9 c3 hEn hl hs hD
  by_cases hx : Ended r α c l t₀ t₀
  · obtain ⟨u, u1, u2, h⟩ := hx
    obtain rfl := le_antisymm u2 u1
    have hT := epochs_le hE
    rcases h with h | h
    · refine .inl ⟨u, le_rfl, hT, .inl h, ?_⟩
      have C := (H u le_rfl).1
      obtain ⟨d1, d2⟩ := hD.1.lead l C.hl
      refine SevenOddEnter.near_of_close (c := c) hEn.framed.1 fun i => ?_
      have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      change |(plc r α c u i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c u i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
      by_cases hi : i = l
      · have d1 : (plc r α c u l).2 = ρ := d1
        have d2 : (tgt r α c u l).2 = ρ := d2
        rw [hi, d1, d2, sub_self, abs_zero]; constructor <;> linarith
      · obtain ⟨f1, f2, f3⟩ : ρ - 1 / 10 ≤ (tgt r α c u i).2 ∧ (tgt r α c u i).2 ≤ (plc r α c u i).2 ∧ (plc r α c u i).2 ≤ ρ := hD.1.foll i (C.inn hi)
        constructor <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact .inr ⟨u, le_rfl, hT, fun u' g1 g2 => absurd g1 (not_le.2 g2), h⟩
  have hA : ∃ V P q k, Acct w.1.col (plc r α c t₀) (tgt r α c t₀) e l ρ V P q k (fun _ => False) := by
    obtain ⟨V, P, q, k, I⟩ := (H t₀ le_rfl).2.resolve_left hx
    exact ⟨V, P, q, k, { I with ba := fun _ h => h.elim }⟩
  exact SevenOddReach.run_lastM hδ hr (le_trans (by norm_num) h9) ho rfl hEn hs hD (sys_nine c3 h9) (fun t ht => (H t ht).1) hA le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) hE (by omega)

/-- `drop_last34` for exactly three colours, in the form that the files on three colours use. -/
theorem drop_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (hE : r.EpochsBetween (SevenOddReach.steps w.1.n (δ / α)) t₀ T) :
    Soon r α c (ρ * α) t₀ T ∨ ∃ u, t₀ ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l :=
  drop_last34 hδ hr ho h9 (.inl c3) hEn hl hs hD (by rw [c3, SevenOddReach.stepsM_three]; exact hE)

/-- The number of epochs in the size of the start: `12 M² n` times `epochs` for `M ≥ 3` colours, so `108 n` times for three. -/
theorem stepsM_le (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (M : ℕ) (hM : 3 ≤ M) :
    SevenOddReach.stepsM w.1.n (δ / α) M ≤ 12 * M ^ 2 * w.1.n * epochs δ w.1 := by
  have hd : 0 < δ / α := div_pos hδ hα
  have h := SevenOddEqual.time_le (w := w) hδ hα hn hsp
  generalize δ / α = d at hd h ⊢
  unfold SevenOddEqual.time SevenOddEqual.Nn SevenOddEqual.top at h
  unfold SevenOddReach.stepsM
  generalize epochs δ w.1 = N at h ⊢
  clear hsp
  generalize w.1.n = n at h hn ⊢
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : ⌊((M : ℝ) + 1) * ((m : ℕ) : ℝ) / d⌋₊ + 1 ≤ M * m * (⌊3 / 2 / d⌋₊ + 1) := by
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have M3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
    have hF := Nat.lt_floor_add_one (3 / 2 / d)
    have hp : 0 < 3 / 2 / d := by positivity
    refine (Nat.floor_lt (by positivity)).2 ?_
    push_cast
    have e1 : ((M : ℝ) + 1) * (m : ℝ) / d = 2 / 3 * ((M : ℝ) + 1) * m * (3 / 2 / d) := by field_simp
    have hm : (0 : ℝ) < m := by linarith
    have a1 : 2 / 3 * ((M : ℝ) + 1) * m ≤ M * m := mul_le_mul_of_nonneg_right (by linarith) hm.le
    rw [e1]
    exact (mul_le_mul_of_nonneg_right a1 hp.le).trans_lt (mul_lt_mul_of_pos_left hF (by positivity))
  generalize ⌊3 / 2 / d⌋₊ = F at h h1
  have h2 : 6 + 2 * (24 * ((m + 1) * (F + 4) + 1) + 1) ≤ 252 * N := h
  have h3 : (m + 1) * (F + 4) ≤ 6 * N := by omega
  have h4 : 2 * M * m + 3 ≤ 2 * M * (m + 1) := by rw [mul_add]; omega
  calc (2 * M * m + 3) * (⌊((M : ℝ) + 1) * ((m : ℕ) : ℝ) / d⌋₊ + 1) ≤ (2 * M * (m + 1)) * (M * (m + 1) * (F + 4)) :=
        Nat.mul_le_mul h4 (h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)))
    _ = 2 * M ^ 2 * (m + 1) * ((m + 1) * (F + 4)) := by ring
    _ ≤ 2 * M ^ 2 * (m + 1) * (6 * N) := Nat.mul_le_mul_left _ h3
    _ = 12 * M ^ 2 * (m + 1) * N := by ring

/-- `stepsM_le` for exactly three colours, in the form that the files on three colours use. -/
theorem steps_le (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) : SevenOddReach.steps w.1.n (δ / α) ≤ 108 * w.1.n * epochs δ w.1 :=
  (SevenOddReach.stepsM_three _ _).symm.le.trans (stepsM_le hδ hα hn hsp 3 le_rfl)

/-- One number for three and for four colours: `192 n` times `epochs`. -/
theorem steps_le4 (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) :
    SevenOddReach.stepsM w.1.n (δ / α) (palette w.1.col).card ≤ 12 * 4 ^ 2 * w.1.n * epochs δ w.1 :=
  (stepsM_le hδ hα hn hsp (palette w.1.col).card (by omega)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))))

/-- **From `Held` to the end or to the first final phase**, for every fixed odd `n ≥ 9` and three or four colours, in the shape of `SevenOddDrain.LooseDrain`: what was missing for this `n`, the end from the first `LastPhase`, is now in `SevenOddFinal.last_ends` (to `TwoOff`), and the end from `TwoOff` in `SevenOddTwoOff.nine_ends`, `SevenOddEleven.eleven_ends`, `SevenOddThirteen.thirteen_ends` and, for odd `n ≥ 15`, `SevenOddFifteen.odd_ends`.  The constant depends on `n`. -/
theorem held_last34 (n : ℕ) (ho : Odd n) (h9 : 9 ≤ n) : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = n → ((palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
      (∃ Y, Soon r α c Y s T) ∨ ∃ t₀ u, (s ≤ t₀ ∧ Dropped r α c ρ t₀) ∧ t₀ ≤ u ∧ u ≤ T ∧
        (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l := by
  refine ⟨12 * 4 ^ 2 * n, fun δ hδ w hn c3 r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  subst hn
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  have hE := epochs_earlier h2 (epochs_fewer hT (steps_le4 hδ hEn.framed.1 (le_trans (by norm_num) h9) hEn.size c3))
  rcases drop_last34 hδ hr ho h9 c3 hEn hH.lead h1 hD hE with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h3, h4⟩
  · exact .inl ⟨_, u, h1.trans u1, u2, h⟩
  · exact .inr ⟨t₀, u, ⟨h1, hD⟩, u1, u2, h3, h4⟩

/-- `held_last34` for exactly three colours, in the form that the files on three colours use. -/
theorem held_last (n : ℕ) (ho : Odd n) (h9 : 9 ≤ n) : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = n → (palette w.1.col).card = 3 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
      (∃ Y, Soon r α c Y s T) ∨ ∃ t₀ u, (s ≤ t₀ ∧ Dropped r α c ρ t₀) ∧ t₀ ≤ u ∧ u ≤ T ∧
        (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l :=
  (held_last34 n ho h9).imp fun _ h δ hδ w hn c3 => h δ hδ w hn (.inl c3)

end run

/-! ## Five robots, and what is different for `n ≥ 21` -/

/-- **Item (4): three colours need at least six robots**, since every colour is used twice.  So for `n = 5` the statement `SevenOddDrain.LooseDrain`, which asks for three colours, says nothing. -/
theorem six_of_three (w : SepWorld) (h3 : 3 ≤ (palette w.1.col).card) : 6 ≤ w.1.n := by
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have h1 := Finset.card_eq_sum_card_image col (Finset.univ : Finset (Fin n))
  have h2 := Finset.card_nsmul_le_sum (Finset.univ.image col) (fun b => (Finset.univ.filter fun i => col i = b).card) 2 fun b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨j, hj, hc⟩ := hw.2.2 i
    exact Finset.one_lt_card.2 ⟨i, by simp, j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, hj.symm⟩
  rw [← h1, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  change 3 ≤ (Finset.univ.image col).card at h3
  change 6 ≤ n
  omega

/-- **`SevenOddWrongCalls.too_low` is false for `n ≥ 21`**, three colours: the signal point of the follower next to the middle for the rank `1` is higher than `V - 1/10 + |p.1| / 4`.  So the bounds of the account do not exclude a homecoming
while a call is pending.  This is a statement about the point only; no run with such a homecoming is given. -/
theorem low_fails {n : ℕ} (h : 21 ≤ n) (V : ℝ) : V - 1 / 10 + |(sig n 3 0 V 1 1).1| / 4 < (sig n 3 0 V 1 1).2 := by
  have hn : (21 : ℝ) ≤ n := by exact_mod_cast h
  have e1 : ang n 3 0 1 1 = Real.pi / ((n : ℝ) * (3 : ℕ)) := by unfold ang; norm_num
  have t0 : 0 ≤ Real.pi / ((n : ℝ) * (3 : ℕ)) := by positivity
  have t1 : Real.pi / ((n : ℝ) * (3 : ℕ)) < 0.05 := by
    rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_lt_d4]
  unfold sig
  rw [e1]
  simp only [sub_zero, zero_add, Real.sign_one, one_mul]
  have h1 := Real.sin_le t0
  have h2 : |Real.cos (Real.pi / ((n : ℝ) * (3 : ℕ))) / 3| ≤ 1 / 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [Real.abs_cos_le_one (Real.pi / ((n : ℝ) * (3 : ℕ)))]
  linarith

end SevenOddCount

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
