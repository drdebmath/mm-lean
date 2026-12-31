module

public import MobilityMatters.Survey.Separation.Async.SevenOddTwoNine

/-!
# Seventh revision, eleven robots and more, two colours: the end from the first `LastPhase` when several followers are paid

Hub task 7608, after task 7604 (`SevenOddTwoNine.lean`); task 7615 has separated the steps that need two followers of the leader's colour (`eleven_set_end_of`, `eleven_low_end_of`, `eleven_two_ends`), for `SevenOddElevenOne.lean`.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The account, the states and the numbers are ours.  No survey row is booked.

**Results.**  Two colours, a leader `l` of any rank, every admitted run.  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near some height.

* `eleven_two`: **the statement of `SevenOddLeft.LooseTwo` for odd `n` with `11 ≤ n ≤ 29`, if at least two followers have the colour of the leader** (`ElevenMates`), without its last four hypotheses.  One constant, `558`, serves all these `n`.
* `eleven_robots`: `n = 11` and **any team**: within `558 * epochs` epochs after `Held` the run ends, or its first `LastPhase` is a state `ElevenLeft`.  `eleven_held` is the same for `11 ≤ n ≤ 29`.
* `eleven_first`: for **every** odd `n ≥ 5`, `SevenOddTwoNine.two_nine_first` with `54 * epochs` in place of `108 * n * epochs`.

**One constant for all `n`.**  The factor `n` of `two_nine_first` is not needed: `epochs δ w` is `n` times a sum of two terms, and the count `SevenOddReach.steps` is at most `54 * epochs` for every `n ≥ 5` (`eleven_steps`).  The time after the first `LastPhase` is at most
`504 * epochs` for every `n ≥ 5` (`SevenOddEqual.time_le`, used in `eleven_time`).  So no number of epochs used here forces a constant that grows with `n`, and `LooseTwo` need not be changed for this reason.  This does not prove `LooseTwo`.

**What is left by this file**, with the reason.  The first item is closed for `11 ≤ n ≤ 29` in `SevenOddElevenOne.lean`.

* `ElevenLeft`: **only one follower `i` has the colour of the leader**, and one of two things holds.
  * `SevenOddStopped.StopLevel`: `i` is the missing follower of the pattern and all others have the other colour and old targets.  Then the pattern does not fix the level.  `SevenOddLevel` closes this state for `n ≤ 9`; its proof uses that at most one follower is paid, and for `n = 11` the prices allow two (computed by hand).
  * The leader has the last rank.  Then `i` is the only follower of the last rank, and without it all others can show a level `3/2` too low.  `ElevenSet.lev` needs a follower of this rank besides the one that looks.
* **Odd `n ≥ 31`.**  `eleven_account` uses that a signal point is too low for a homecoming during a call (`eleven_too_low`, `n ≤ 29`).  By a computation outside Lean the least price of a homecoming is just above `1/10` for `n = 31` and below it for `n = 33`, so for `n ≥ 33` it can be paid, and then `ElevenStrict` is not known.  The bound `29` leaves room for the numerical estimate.  `SevenOddHomecoming.lean` closes `n = 31` (with `eleven_too_low_of`) and, for `n ≥ 33`, the teams with at least three followers of the last rank and two of the first; it uses `eleven_lead_any`, where such a homecoming pays for the call and `ElevenStrict` goes on.
* `n = 5` is not treated here, except in `eleven_first`.

No run is given that comes to such a state and does not end.  A run that ends has come to `Over` or to rest once; what follows is not said here.  The constants are not sharp.

## The proof

1. **The account** (`eleven_account`, from `eleven_account_with`).  `SevenOddStopped.stopped_account` for `n ≤ 29`, with one more clause: no target of a follower is as low as `V - 5/2` unless the follower rests on its row or is being called (`ElevenStrict`).
2. **Unpaid followers** (`eleven_dear`).  For `n ≥ 11` there is an unpaid follower outside any four given robots.  This replaces "at most one follower is paid".
3. **The first `LastPhase`** (`eleven_final`).  Nobody is above its row (`ElevenLow`), or the missing follower `i` is (`ElevenUp`), or all others rest on their rows and `i` on the level (`SevenOddHeld.In`).  Any number of paid followers of the first rank can still fall (`StopFall`).
4. **`i` above its row** (`eleven_up_end`).  Within seven epochs `i` is on its row or below it, or the leader has left for ever (`StopGone`).
5. **Nobody above its row** (`eleven_low_mid`).  Within two epochs the leader is on the middle column.  With a leader of the first rank this is `SevenOddLeft.MateCalls`.
6. **A leader of the last rank** (`ElevenSet`).  This is `SevenOddMate.St0` for a set of low followers.  After one epoch a follower of the first rank only goes up.  The lemmas on the state ask only that every view beside the middle column has the level `V` (`ElevenLev`); two followers of the last rank give this (`ElevenSet.lev_pair`).  While one of the first rank is off its row, a follower of the last rank gets at most one new target.  So the numbers `upc` count the steps until all of them are on
   their rows (`eleven_set_end`), and then `SevenOddShort.done` applies.  A wrong call leads to `StopGone`.

**Copies.**  `eleven_too_low`, `eleven_foll`, `eleven_view`, `eleven_lead`, `eleven_sid`, `eleven_account`, `eleven_rows`, `eleven_final`, `ElevenUp.*`, `ElevenLow.step`, `eleven_up_end`, `eleven_low_mid` follow proofs of `SevenOddStopped` stated there for `n ≤ 9` or for one falling follower; the lemmas of `ElevenSet` on the leader follow
those of `SevenOddMate.St0`.  They are restated because accepted files were not edited for this task.

## Status

`Run`: `0 < δ`, an admitted run, `n` odd, two different colours, `palette` of size `2`, an `Entry` at `s`.  `Going`: `SevenOddHeld.Going`, a run that goes on, and not `Soon` for any height.  `Quiet`: no complete break (`WaitAt`).  `Free`: `ElevenFree`.  `Team`: `ElevenTeam`.  `Pair`: `ElevenPair`, two followers of the last rank.  `Lev`: `ElevenLev`.

| statement | status | hypotheses |
|---|---|---|
| `eleven_too_low` | PROVED | `Fix`, two colours, `n ≤ 29`, a signal point of a follower |
| `eleven_dear` | PROVED | `Fix`, two colours, `n ≥ 11`, a set `P` without the leader whose prices are at most `1/10` together, a set `Q` of at most four robots |
| `eleven_steps`, `eleven_time` | PROVED | `0 < δ`, `0 < α`, `n ≥ 5`, the size of the start |
| `ElevenStrict.move`, `.next` | PROVED | `ElevenStrict`; a move; for `.next` also `StopAcc` and a level that is not higher |
| `eleven_foll`, `eleven_view`, `eleven_lead_exact`, `eleven_lead`, `eleven_sid` | PROVED | `StopAcc`, `ElevenStrict`, `Fix`, two colours, `n ≤ 29`, `Quiet`, one *Look*; `Md` or `Sid` where it is kept |
| `eleven_too_low_of`, `eleven_sid_of`, `eleven_account_of` | PROVED | as the theorems without `_of`, with `n ≤ 31` in place of `n ≤ 29` (hub task 7616) |
| `eleven_account_with` | PROVED | `Run` with `n ≥ 5`, the leader `l` at `s`, `Dropped` at `t₀ ≥ s`, and a companion `Z` that holds at the start and goes on with a move and with each *Look*; no bound on `n`; **alternative in the conclusion**: as `eleven_account` (hub task 7665) |
| `eleven_lead_any` | PROVED | as `eleven_lead_exact`, without a bound on `n` (hub task 7616) |
| `eleven_final_of` | PROVED | as `eleven_final`, with the conclusion of `eleven_rows` in place of `StopTwo`, `Sid` and `Free` (hub task 7616) |
| `eleven_rows_of` | PROVED | `Fix`, `Free`, a pattern without `i`, all unpaid followers of it on their rows (hub task 7616) |
| `eleven_ends_of` | PROVED | as `eleven_two_ends`, from a state of `eleven_final_of` (hub task 7616) |
| `eleven_account` | PROVED | `Run`, `5 ≤ n ≤ 29`, the leader `l` at `s`, `Dropped` at `t₀ ≥ s`; **alternative in the conclusion**: `Over` or `LastPhase` before |
| `ElevenUp.le`, `.yle`, `.pins`, `.pat`, `.no_pat`, `.level`, `.same`, `.move`, `.gone`, `.others`, `.foll_i`, `.foll_j`, `.no_good`, `.lead`, `.om`, `.step` | PROVED | `ElevenUp`; `Fix`, `Free`, two colours, `Quiet` and an event where a robot looks or moves; **alternative** in `.step`: `ElevenExit` |
| `ElevenLow.le`, `.pins`, `.mates`, `.step`, `.set` | PROVED | `ElevenLow`; `Free` for `.pins`; the leader on the middle column with the first rank for `.mates`, with the last for `.set`, beside it for `.step`; **alternative** in `.step`: `StopGone` |
| `eleven_low_mid` | PROVED | `Going`, `Free`, two colours, `ElevenLow`, `2 + K` epochs with `K ≥ 5` |
| `eleven_up_end` | PROVED | `Going`, `Free`, two colours, `ElevenUp`, `7 + K` epochs, and that from every `ElevenExit` fewer than `K` epochs are left (discharged in `eleven_last_ends`) |
| `eleven_rows`, `eleven_final` | PROVED | `StopTwo`, `StopAcc`, `Sid`, `Fix`, two colours, `Free`, the leader on the middle column, a pattern without `i`; for `eleven_final` also `Md`, `ElevenStrict` |
| `ElevenSet.*` | PROVED | `ElevenSet`, `Team`, `Fix`; a follower of the last rank besides `i` for `.lev`, `Pair` for `.lev_pair`; `Lev` for `.snd_off`, `.lead_off`, `.lead_look`, `.foll`; `Quiet` and one *Look* for `.foll`, `.lead_look` and its parts; **alternative** in `.foll`: `StopGone` |
| `eleven_near`, `eleven_team` | PROVED | `Fix`; for the second two colours, `Free`, a leader of the last rank |
| `eleven_pair` | PROVED | a leader of the last rank, two followers of its colour |
| `eleven_set_goes`, `eleven_set_done`, `eleven_set_end` | PROVED | `Going`, `Team`, `ElevenSet`; for the last two `Pair`, `n ≥ 7` and `4 (n cap + 1)` or `1 + 6 (n cap + 1)` epochs for the last two; for `eleven_set_done` all followers of the first rank rest on their rows |
| `eleven_set_end_of` | PROVED | `Going`, `Team`, `ElevenSet`, `n ≥ 7`, `1 + 6 (n cap + 1)` epochs, and a condition `J` on times that holds at the start, goes on with the state, gives `Lev`, and from which the run ends once all followers of the first rank rest on their rows |
| `eleven_low_end_of` | PROVED | `Going`, `Free`, two colours, `ElevenLow`, `2 + SevenOddEqual.time` epochs, and **`hX`**: the run ends from `ElevenLow` with a leader of the last rank on the middle column |
| `eleven_two_ends` | PROVED | `0 < δ`, an admitted run, `n ≥ 5` odd, two colours, `Fix`, `Free`, `StopTwo` and the account with its companions at `t`, a pattern without `i`, and **`hlow`**: the run ends from every later `ElevenLow` |
| `eleven_low_end` | PROVED | `Going`, `Free`, two colours, `ElevenLow`, `ElevenMates` if the leader has the last rank, `2 + SevenOddEqual.time` epochs |
| `eleven_last_ends` | PROVED | `Run`, `11 ≤ n ≤ 29`, `Dropped` at `t₀`, the first `LastPhase` at `t`; **alternative in the conclusion**: `ElevenLeft` |
| `eleven_held` | PROVED | `Run`, `11 ≤ n ≤ 29`, `Held`, `stoppedTime` epochs; **alternative in the conclusion**: a first `LastPhase` with `ElevenLeft` |
| `eleven_first` | PROVED | `Run`, `n ≥ 5`, `Held`, `54 * epochs` epochs; **alternative in the conclusion**: a first `LastPhase` with `TwoNineLeft` |
| `eleven_two` | PROVED | `Run`, `11 ≤ n ≤ 29`, `Held`, `ElevenMates`, `558 * epochs` epochs |
| `eleven_robots` | PROVED | `Run`, `n = 11`, `Held`, `558 * epochs` epochs; **alternative in the conclusion**: `ElevenLeft` |
| the end after `ElevenLeft` | not here; PROVED for `11 ≤ n ≤ 29` in `SevenOddElevenOne.lean` | |
| the end for odd `n ≥ 31` | OPEN here | in part in `SevenOddHomecoming.lean` |
| `SevenOddLeft.LooseTwo` | OPEN | |

**No search was run for this file.**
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

namespace SevenOddTwoEleven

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
open SevenOddStopped
open SevenOddServed (mv_lt)
open SevenOddExact (Go Hm)
open SevenOddMate (Fd Crew0 Crew Lev St0 Hh mid_good last_place breaks_low place)

/-! ## The prices, and one constant for the epochs -/

section prices

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {p : ℝ × ℝ} {V : ℝ} {k : ℕ}

/-- **A signal point is too low for a homecoming**, two colours, at most `31` robots.  `SevenOddStopped.stopped_too_low` has this for nine. -/
theorem eleven_too_low_of (c2 : (palette col).card = 2) (C : Fix col x y e l) (h31 : n ≤ 31) (hq : q ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hp : p = sig n (palette col).card 0 V (x q).1 k) :
    p.2 < V - 1 / 10 + |p.1| / 4 ∧ |p.1| < 1 / 3 := by
  refine ⟨?_, (C.facts hq k1 k2 hp).2.2.2.2⟩
  obtain ⟨N, s, N1, hs, -, hlt, hsig⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 k2
  rw [hp, hsig, c2]
  rw [c2] at hlt
  have h1 : (5 : ℝ) ≤ n := by exact_mod_cast C.hn
  have h2 : (n : ℝ) ≤ 31 := by exact_mod_cast h31
  have t1 : 0.05066 ≤ Real.pi / ((n : ℝ) * (2 : ℕ)) := by rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_gt_d4]
  have t2 : Real.pi / ((n : ℝ) * (2 : ℕ)) ≤ 0.3142 := by rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_lt_d4]
  generalize Real.pi / ((n : ℝ) * (2 : ℕ)) = t at *
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have s0 := Real.sin_gt_sub_cube (x := 0.05066) (by norm_num)
  have s1 : Real.sin 0.05066 ≤ Real.sin t := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) t1
  have s2 : Real.sin t ≤ Real.sin (N * t) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hlt.le (le_mul_of_one_le_left (by linarith) N1')
  have s3 : 0.0506 < Real.sin (N * t) := by norm_num at s0; linarith
  have cA : 0 < Real.cos (N * t) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hlt⟩
  have key : 1.2 < 4 * Real.sin (N * t) + Real.cos (N * t) := by
    by_cases h : 0.3 ≤ Real.sin (N * t)
    · linarith
    · have c1 := Real.sin_sq_add_cos_sq (N * t)
      have h := not_le.1 h
      generalize Real.sin (N * t) = s at *
      generalize Real.cos (N * t) = c at *
      have c3 : 1 - 0.6 * s ^ 2 ≤ c := by
        refine le_of_sq_le_sq ?_ cA.le
        have h2 : s ^ 2 ≤ 0.09 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 h2)]
      nlinarith
  have e1 : |s * (Real.cos (N * t) / 3)| = Real.cos (N * t) / 3 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < Real.cos (N * t) / 3)]
    rcases hs with h | h <;> rw [h] <;> norm_num
  simp only
  rw [e1]
  linarith

/-- `eleven_too_low_of` for at most `29` robots. -/
theorem eleven_too_low (c2 : (palette col).card = 2) (C : Fix col x y e l) (h29 : n ≤ 29) (hq : q ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hp : p = sig n (palette col).card 0 V (x q).1 k) :
    p.2 < V - 1 / 10 + |p.1| / 4 ∧ |p.1| < 1 / 3 :=
  eleven_too_low_of c2 C (h29.trans (by norm_num)) hq k1 k2 hp

/-- **All followers but four cost more than `1/10`**, two colours, eleven robots or more.  All followers together cost `(1 - tan (t / 2)) / 3` with `t = π / (2 n)`. -/
theorem eleven_dear (c2 : (palette col).card = 2) (C : Fix col x y e l) (h11 : 11 ≤ n) {P : Finset (Fin n)} (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (Q : Finset (Fin n)) (hQ4 : Q.card ≤ 4) :
    ∃ j, j ≠ l ∧ j ∉ Q ∧ j ∉ P := by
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
  have e2 : Real.cos (t / 2) * ∑ i ∈ Finset.range h, f (i + 1) = (Real.cos (t / 2) - Real.sin (t / 2)) / 6 := by
    have h1 := Finset.sum_range_sub (fun i : ℕ => Real.sin ((2 * i + 1 / 2) * t) / 6) h
    have h2 : Real.cos (t / 2) * ∑ i ∈ Finset.range h, f (i + 1) = ∑ i ∈ Finset.range h, (Real.sin ((2 * ((i + 1 : ℕ) : ℝ) + 1 / 2) * t) / 6 - Real.sin ((2 * (i : ℝ) + 1 / 2) * t) / 6) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show Real.cos (t / 2) * ((Real.sin (2 * ((i + 1 : ℕ) : ℝ) * t) - Real.sin (2 * ((i + 1 : ℕ) : ℝ) * t - t)) / 3) = _
      push_cast
      generalize hb : 2 * ((i : ℝ) + 1) * t - t / 2 = b
      rw [show 2 * ((i : ℝ) + 1) * t = b + t / 2 by rw [← hb]; ring, show b + t / 2 - t = b - t / 2 by ring, show (2 * ((i : ℝ) + 1) + 1 / 2) * t = b + (t / 2 + t / 2) by rw [← hb]; ring,
        show (2 * (i : ℝ) + 1 / 2) * t = b - (t / 2 + t / 2) by rw [← hb]; ring]
      simp only [Real.sin_add, Real.sin_sub]
      ring
    rw [h2, h1]
    have : (2 * (h : ℝ) + 1 / 2) * t = Real.pi / 2 - t / 2 := by rw [← hpi, hhr]; ring
    rw [this, Real.sin_pi_div_two_sub]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [show 1 / 2 * t = t / 2 by ring]; ring
  have pos : ∀ j, j ≠ l → 0 ≤ wt n (palette col).card e j := fun j hj => (wt_pos C hj).le
  have hQ : ∀ j ∈ Q.erase l, j ≠ l := fun j hj => Finset.ne_of_mem_erase hj
  have hP : ∀ j ∈ P, j ≠ l := fun j hj h => hl (h ▸ hj)
  have a1 : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ ∑ j ∈ P ∪ Q.erase l, wt n (palette col).card e j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => pos j ((Finset.mem_union.1 hj).elim (hP j) (hQ j))
    have hj := Finset.ne_of_mem_erase hj
    by_cases h1 : j ∈ Q
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hj, h1⟩)
    · exact Finset.mem_union_left _ (hc j hj h1)
  have a2 := Finset.sum_union_inter (s₁ := P) (s₂ := Q.erase l) (f := fun j => wt n (palette col).card e j)
  have a3 : 0 ≤ ∑ j ∈ P ∩ Q.erase l, wt n (palette col).card e j := Finset.sum_nonneg fun j hj => pos j (hP j (Finset.mem_inter.1 hj).1)
  have a4 := Finset.sum_le_card_nsmul (Q.erase l) (fun j => wt n (palette col).card e j) (t / 3) fun j hj => sup j (hQ j hj)
  have a5 : (((Q.erase l).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans hQ4
  rw [nsmul_eq_mul] at a4
  have b3 : (((Q.erase l).card : ℕ) : ℝ) * (t / 3) ≤ 4 * (t / 3) := mul_le_mul_of_nonneg_right a5 (by linarith)
  have c1 := Real.one_sub_sq_div_two_le_cos (x := t / 2)
  have c3 := Real.sin_le (x := t / 2) (by linarith)
  have tot : 2 * ∑ i ∈ Finset.range h, f (i + 1) ≤ 1 / 10 + 4 * (t / 3) := by linarith
  have c4 : 0.99 ≤ Real.cos (t / 2) := by nlinarith
  have := mul_le_mul_of_nonneg_left tot (by linarith : 0 ≤ Real.cos (t / 2))
  nlinarith [mul_nonneg (sub_nonneg.2 c4) (by linarith : 0 ≤ 1 / 3 - 1 / 10 - 4 * (t / 3))]

/-- **The count until the final phase needs one constant for all `n`**: `54 * epochs`.  `SevenOddCount.steps_le` has the factor `108 * n`; it does not use that `epochs` contains the factor `n` already. -/
theorem eleven_steps {δ α : ℝ} {w : SepWorld} (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    SevenOddReach.steps w.1.n (δ / α) ≤ 54 * epochs δ w.1 := by
  have hnr : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have h1 := Nat.le_ceil (height w.1 / δ)
  have h3 := Nat.le_ceil (width w.1 / δ)
  unfold epochs SevenOddReach.steps
  generalize ⌈height w.1 / δ⌉₊ = A at *
  generalize ⌈width w.1 / δ⌉₊ = B at *
  have e1 : ((w.1.n - 1 : ℕ) : ℝ) = w.1.n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have A0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have h4 : 4 * ((w.1.n - 1 : ℕ) : ℝ) / (δ / α) ≤ ((8 * (A + B) : ℕ) : ℝ) := by
    have e2 : 4 * ((w.1.n - 1 : ℕ) : ℝ) / (δ / α) = 4 * (2 * (α * half w.1.n) / δ) := by rw [e1, hh]; field_simp
    have h5 := div_le_div_of_nonneg_right hsp hδ.le
    rw [add_div, mul_div_assoc 2 (height w.1)] at h5
    rw [e2]; push_cast; linarith
  have h6 : ⌊4 * ((w.1.n - 1 : ℕ) : ℝ) / (δ / α)⌋₊ ≤ 8 * (A + B) := (Nat.floor_le_floor h4).trans (Nat.floor_natCast _).le
  have h7 : 1 ≤ A + B := by
    by_contra h0
    have : A + B = 0 := by omega
    rw [this] at h4
    have : 0 < 4 * ((w.1.n - 1 : ℕ) : ℝ) / (δ / α) := div_pos (by rw [e1]; linarith) (div_pos hδ hα)
    norm_num at h4; linarith
  calc (6 * (w.1.n - 1) + 3) * (⌊4 * ((w.1.n - 1 : ℕ) : ℝ) / (δ / α)⌋₊ + 1) ≤ (6 * w.1.n) * (9 * (A + B)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 54 * (w.1.n * (A + B)) := by ring

end prices

/-! ## The account for at most `29` robots, with strict targets -/

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {ρ V Ξ δ : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **No target is as low as the lowest row for `V`, except on its own row.**  The account has only `≥`.  It is strict since the level has fallen after every wrong call but the pending one, of `q`. -/
def ElevenStrict (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (q : Fin n) : Prop := ∀ j, j ≠ l → j ≠ q → V - 5 / 2 < (y j).2 ∨ Dn col x y V j

/-- A move keeps it. -/
theorem ElevenStrict.move (S : ElevenStrict col x y l V q) (H : Mv x y x') : ElevenStrict col x' y l V q := fun j j1 j2 => (S j j1 j2).imp_right fun h => dn_move h H

/-- It holds at a new level if all robots that are left out at the old level are also left out at the new one. -/
theorem ElevenStrict.next (S : ElevenStrict col x y l V q) (I : StopAcc col x y e l ρ V P q k) (hy : ∀ j, j ≠ i → y' j = y j) (hV : Ξ ≤ V) (hq : Ξ = V → ∀ j, j ≠ l → j ≠ i → j = q → Dn col x y V j) : ElevenStrict col x y' l Ξ i := fun j j1 j2 => by
  unfold Dn
  rw [hy j j2]
  rcases hV.lt_or_eq with h | h
  · exact .inl (by linarith [(I.fo j j1).1])
  · rw [h]
    by_cases hj : j = q
    · exact .inr (hq h j j1 j2 hj)
    · exact S j j1 hj

variable (I : StopAcc col x y e l ρ V P q k) (S : ElevenStrict col x y l V q) (C : Fix col x y e l) (c2 : (palette col).card = 2)
include I S C c2

/-- **A follower looks**: `StopAcc.foll_look`, with strict targets. -/
theorem eleven_foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) :
    LastPhase col x l ∨ ((x l).1 = 0 ∧ y' = y) ∨ ((x l).1 ≠ 0 ∧ ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' ∧ ElevenStrict col x y' l V' q') := by
  by_cases hz : y' i = x i
  · have h : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    by_cases h0 : (x l).1 = 0
    · exact .inr (.inl ⟨h0, h⟩)
    · rw [h]; exact .inr (.inr ⟨h0, V, P, q, k, I, S⟩)
  by_cases h0 : (x l).1 = 0
  · rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h0, i, M, h⟩
    · exact absurd h0 h
  refine .inr (.inr ⟨h0, ?_⟩)
  obtain ⟨Ξ, k', k1, k2, hs, hG, hN, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hi (look_of hT) hz
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, v3⟩ := I.level C c2 hG f3.le f2.le hlt
  have hdn : ∀ {j}, Ξ = V → Dn col x y V j → Dn col x y Ξ j := fun {j} h h' => by rw [h]; exact h'
  have hO := stop_call_out I C c2 h0 hi k1 k2 hs hG z1 z2 z3 hz
  have same : (∀ j, j ≠ l → j ≠ i → j ≠ q) → ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' ∧ ElevenStrict col x y' l V' q' := fun hq => by
    refine ⟨Ξ, P, i, k', I.of_call C c2 hi hy k1 k2 hs hG hN r2 z2 z3 v1 v2 (by linarith [I.pay]) I.nl I.no I.nr (fun j j1 j2 j3 => ?_) ?_ hO,
      S.next I hy v2 fun _ j j1 j2 h => absurd h (hq j j1 j2)⟩
    · exact (I.gd j j1 (hq j j1 j2) j3).imp_right fun h => hdn (v3 j j1 j2 h) h
    · rcases I.hh hlt with h | h
      · exact .inl (by linarith [h.2])
      · exact .inr fun j j1 j2 j3 => h j j1 (hq j j1 j2) j3
  rcases I.ld with ⟨rfl, -⟩ | ⟨hq, H⟩
  · exact same fun j j1 _ => j1
  obtain ⟨m1, m2, ⟨p, hp, hF⟩, -, -, -⟩ := id H
  rcases SevenOddWrongCalls.pays C hq hi m1 m2 k1 k2 hp hF zero_le_one le_rfl (by rw [onWay_one]; exact hs) with hc | ⟨-, -, rfl, rfl⟩
  · obtain ⟨w1, w2, w3, w4, w5⟩ := I.paid C c2 hq H hc hG f3.le f2.le hlt
    refine ⟨Ξ, insert q P, i, k', I.of_call C c2 hi hy k1 k2 hs hG hN r2 z2 z3 v1 v2 w2 (fun h => ?_) w3 w4 (fun j j1 j2 j3 => .inl (w5 j j1 j2 j3)) (.inr w5) hO,
      S.next I hy v2 fun h => absurd h w1.ne⟩
    rcases Finset.mem_insert.1 h with h | h
    · exact hq h.symm
    · exact I.nl h
  · exact same fun j _ j2 => j2

/-- **A good view**: `StopAcc.good_view`, with strict targets. -/
theorem eleven_view {g : Fin n} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t') (h3 : t = 1 → (x g).2 = rowOf col Ξ g) :
    ∃ P', StopAcc col x y' e l ρ Ξ P' l 0 ∧ ElevenStrict col x y' l Ξ l := by
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg t0 t1 h1
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hG j h
  obtain ⟨v1, v2, v3⟩ := I.level C c2 hG' a1 a2 hlt
  obtain ⟨P', h⟩ := I.good_view C c2 hy hg hG t0 t1 t0' t1' h1 h2 h3
  refine ⟨P', h, S.next I hy v2 fun hv j j1 _ hj => ?_⟩
  rcases I.ld with ⟨rfl, -⟩ | ⟨hq, H⟩
  · exact absurd hj j1
  obtain ⟨m1, m2, ⟨p, hp, hF⟩, -, hyq, -⟩ := id H
  rcases SevenOddWrongCalls.pays C hq hg m1 m2 (rk_pos (mem_palette col g)) (rk_le _ _) hp hF t0 t1 h1 with hc | ⟨-, ht, rfl, hk⟩
  · linarith [(I.paid C c2 hq H hc hG' a1 a2 hlt).1]
  · have xg := h3 ht
    have hk : k = rr col g := hk.symm
    rw [hj]
    refine ⟨Prod.ext (C.yx hg) (le_antisymm (I.fo g hg).2.1 ?_), by rw [← hv]; exact xg⟩
    rw [xg, row_eq, ← hk]; linarith

/-- **The leader looks**: `StopAcc.lead_look`, with strict targets and `Md`.  The first alternative is exact: the leader is on the middle column and all followers show a pattern.
For every odd `n ≥ 5`: a homecoming during a call pays for the call (`SevenOddCount.homecoming_pays`), and the targets stay strict, for the new level is lower. -/
theorem eleven_lead_any (D : Md x y l ρ V P) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) :
    ((x l).1 = 0 ∧ ∃ M, Pat col x (fun j => j ≠ l) M) ∨ ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' ∧ ElevenStrict col x y' l V' q' ∧ Md x y' l ρ V' P' := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, k, I, S, D⟩
  have hr := rr_one col
  have hρ := I.top C
  have hlv := I.lv
  have dn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y' V j := fun {j} j1 h => by unfold Dn at h ⊢; rw [hy j j1]; exact h
  have S' : ElevenStrict col x y' l V q := fun j j1 j2 => by rw [hy j j1]; exact (S j j1 j2).imp_right (dn j1)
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
    swap
    · -- it pays for the pending call
      obtain ⟨f1, f2⟩ := hF.2 hlt
      have no9 : ¬ n ≤ 9 := fun h9 => by linarith [(stopped_too_low c2 C h9 hq m1 m2 hp).1]
      have hpay := SevenOddCount.homecoming_pays C hq m1 m2 hp
      have hc : H + cost n (palette col).card (x q).1 k ≤ V := by linarith
      have w0 := wt_pos C hq
      have w1 := wt_le C hq m1 m2
      obtain ⟨β, b0, b1, hβ⟩ := SevenOddWrongCalls.home_turn C hT h0 h1 h2 h3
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
        .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩⟩, fun j j1 _ => .inl ?_, fun h => absurd h h0⟩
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
      · rw [hy j j1]; linarith [(I.fo j j1).1]
    obtain ⟨β, b0, b1, hβ⟩ := SevenOddWrongCalls.home_turn C hT h0 h1 h2 h3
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
      .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩⟩, S', fun h => absurd h h0⟩
    · rw [e1, show (x q).1 * ((1 - β) * (x q).1) = (1 - β) * (x q).1 ^ 2 from by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
    · rw [h1 j hj, e2, h3]; constructor <;> linarith
  · -- a break
    refine .inr ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 j2 j3 => ?_, ⟨I.xl.1, K.le.trans I.xl.1⟩, fun hx => ?_,
      fun hx => ?_, ?_⟩, S', fun h0 => ?_⟩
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
    · -- on the middle column
      have ql : q = l := by
        rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
        · exact h
        · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
      have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
      rcases K.le.lt_or_eq with h | h
      · refine .inr fun j j1 j3 => ?_
        rw [hy j j1]
        by_contra hc
        have hd := ((I.gd j j1 (by rw [ql]; exact j1) j3).resolve_left hc).2
        rw [row_eq] at hd
        have h1 := ((I.hh hlt).resolve_right fun h' => hc (h' j j1 (by rw [ql]; exact j1) j3)).1
        linarith [K.dn hlt h j j1, hr j]
      · exact (D h0).imp (fun h' => ⟨h'.1, fun _ => h.trans h'.1⟩) fun h' j j1 j3 => by rw [hy j j1]; exact h' j j1 j3
  -- a good view
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, g, hg, hG, t, t', t0, t1, t0', t1', b1, b2, b3⟩ := serve C h0 hS hSd hz
    obtain ⟨P', h, h'⟩ := eleven_view I S C c2 hy hg hG t0 t1 t0' t1' b1 b2 b3
    exact .inr ⟨Ξ, P', l, 0, h, h', fun h => absurd h h0⟩
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
  · exact .inl ⟨h0, M, hP⟩
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl ⟨h0, M, hP⟩
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hx : x l = onWay 0 (x l).2 (signalFor col x 0 (x l).2 f) 0 := by rw [onWay_zero]; exact Prod.ext h0 rfl
    obtain ⟨P', h, h'⟩ := eleven_view I S C c2 hy hf hG le_rfl zero_le_one b0 b1 hx h3 fun h => absurd h zero_ne_one
    refine .inr ⟨_, P', l, 0, h, h', fun _ => .inl ⟨rfl, fun hy0 => ?_⟩⟩
    obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 (x l).2 f) (Ξ := (x l).2) hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl
    have q4 : (y' l).1 = β * (signalFor col x 0 (x l).2 f).1 := by rw [h3]; unfold onWay; simp only; ring
    rw [h3, (mul_eq_zero.1 (q4.symm.trans hy0)).resolve_right c4, onWay_zero]
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

set_option linter.unusedVariables false in
/-- `eleven_lead_any` for at most `29` robots; the bound is not needed. -/
theorem eleven_lead_exact (h29 : n ≤ 29) (D : Md x y l ρ V P) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) :
    ((x l).1 = 0 ∧ ∃ M, Pat col x (fun j => j ≠ l) M) ∨ ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' ∧ ElevenStrict col x y' l V' q' ∧ Md x y' l ρ V' P' :=
  eleven_lead_any I S C c2 D hW hyl hy hT

/-- `eleven_lead_exact` with `LastPhase`. -/
theorem eleven_lead (h29 : n ≤ 29) (D : Md x y l ρ V P) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) :
    LastPhase col x l ∨ ∃ V' P' q' k', StopAcc col x y' e l ρ V' P' q' k' ∧ ElevenStrict col x y' l V' q' ∧ Md x y' l ρ V' P' :=
  (eleven_lead_exact I S C c2 h29 D hW hyl hy hT).imp_left fun ⟨h0, M, hP⟩ => ⟨h0, l, M, hP.mono fun _ hj => hj.1⟩

omit S in
/-- **`Sid` after a *Look* of a follower**: `SevenOddStopped.stop_sid_foll`, with `eleven_too_low_of` in the place of the bound for nine robots. -/
theorem eleven_sid_of (h31 : n ≤ 31) (Z : Sid col x y l ρ) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) : LastPhase col x l ∨ Sid col x y' l ρ := by
  have old : ∀ a, a ≠ l → a ≠ i → (y' a).2 < ρ - 1 / 10 → rowOf col ρ a < (x a).2 → (∀ j, j ≠ l → |(x j).1| < |(x a).1| → (x j).2 ≤ rowOf col ρ j) ∧
      (|(x a).1| = 1 → 0 < (x l).1 * (x a).1 ∧ Out (x l) (y' l) (fun _ : Fin n => False) x ∧ (|(x l).1| < 2 / 5 → (x l).2 < ρ - 1 / 10 + |(x l).1| / 4)) :=
    fun a ha hai h1 h2 => by rw [hy a hai] at h1; rw [hy l hi.symm]; exact Z a ha h1 h2
  by_cases hz : y' i = x i
  · refine .inr fun a ha h1 h2 => ?_
    by_cases hai : a = i
    · subst hai
      rw [hz, ← hyi] at h1; rw [hy l hi.symm]; exact Z a ha h1 h2
    · exact old a ha hai h1 h2
  by_cases h0 : (x l).1 = 0
  · rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h0, i, M, h⟩
    · exact absurd h0 h
  right
  obtain ⟨Ξ, k', k1, k2, hs, hG, hN, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hi (look_of hT) hz
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  have hρ : Ξ ≤ ρ := (I.level C c2 hG f3.le f2.le (by linarith)).2.1.trans (I.top C)
  intro a ha h1 h2
  by_cases hai : a = i
  · subst hai
    refine ⟨fun j hj hlt => (hN j hj hlt).le.trans (row_mono hρ j), fun _ => ⟨?_, ?_, fun _ => ?_⟩⟩
    · rw [hs]; exact SevenSpanMid.sig_side C.ho (C.onc ha) (C.fol ha) k1 k2 Ξ
    · rw [hy l hi.symm]; exact stop_call_out I C c2 h0 hi k1 k2 hs hG z1 z2 z3 hz
    · linarith [(eleven_too_low_of c2 C h31 hi k1 k2 hs).1]
  · exact old a ha hai h1 h2

omit S in
/-- `eleven_sid_of` for at most `29` robots. -/
theorem eleven_sid (h29 : n ≤ 29) (Z : Sid col x y l ρ) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) : LastPhase col x l ∨ Sid col x y' l ρ :=
  eleven_sid_of I C c2 (h29.trans (by norm_num)) Z hW hi hyi hy hT

end state

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l : Fin w.1.n} {s t₀ : ℕ}

/-- **The account with strict targets and `Md`, with any companion `Z`**, along every run after an `Entry`, for every odd `n ≥ 5` and two colours, as long as the run has not been over or in the final phase before `t`.  `Z` has to hold when no target
of a follower is low (`h0`), and to go on with a move (`hm`), a *Look* of the leader (`hL`) and a *Look* of a follower, unless the final phase is there (`hf`).  `eleven_account_of` is the case `Sid`, `SevenOddHomecoming.homecoming_account` the case `SevenOddLarge.Sides`. -/
theorem eleven_account_with {Z : (Fin w.1.n → ℝ × ℝ) → (Fin w.1.n → ℝ × ℝ) → Prop} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀)
    (h0 : ∀ {x y : Fin w.1.n → ℝ × ℝ}, (∀ j, j ≠ l → ρ - 1 / 10 ≤ (y j).2) → Z x y)
    (hm : ∀ {x y x' : Fin w.1.n → ℝ × ℝ} {e V P q k}, Z x y → StopAcc w.1.col x y e l ρ V P q k → Fix w.1.col x y e l → Mv x y x' → Fix w.1.col x' y e l → Z x' y)
    (hL : ∀ {x y y' : Fin w.1.n → ℝ × ℝ} {e V P q k d}, Z x y → StopAcc w.1.col x y e l ρ V P q k → Fix w.1.col x y e l → (¬ ∃ h, WaitAt w.1.n (Finset.univ.image x) h) → y l = x l → (∀ j, j ≠ l → y' j = y j) →
      Turn w.1.col x l d (y' l) → Z x y')
    (hf : ∀ {x y y' : Fin w.1.n → ℝ × ℝ} {e V P q k d i}, Z x y → StopAcc w.1.col x y e l ρ V P q k → Fix w.1.col x y e l → (¬ ∃ h, WaitAt w.1.n (Finset.univ.image x) h) → i ≠ l → y i = x i → (∀ j, j ≠ i → y' j = y j) →
      Turn w.1.col x i d (y' i) → LastPhase w.1.col x l ∨ Z x y') : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (Z (plc r α c t) (tgt r α c t) ∧ ∃ V P q k, StopAcc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k ∧ ElevenStrict w.1.col (plc r α c t) (tgt r α c t) l V q ∧ Md (plc r α c t) (tgt r α c t) l ρ V P)) := by
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have hn : 5 ≤ n := hn
  have ho : Odd n := ho
  obtain ⟨hα, e, he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have fx : ∀ t ≥ s, Fix col (plc r α c t) (tgt r α c t) e l := fun t t1 =>
    ⟨ho, hn, h2, hw.2.2, fun j => ((sy t t1).2 j).1, fun j => ((sy t t1).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (sy t t1) hl⟩
  refine ⟨e, fun t ht => ⟨fx t (hs.trans ht), ?_⟩⟩
  suffices h : (∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)) ∨ (Z (plc r α c t) (tgt r α c t) ∧ ∃ V P q k, StopAcc col (plc r α c t) (tgt r α c t) e l ρ V P q k ∧
      ElevenStrict col (plc r α c t) (tgt r α c t) l V q ∧ Md (plc r α c t) (tgt r α c t) l ρ V P) from h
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
    exact ⟨h0 fun j hj => (df j hj).1, ρ, ∅, l, 0, stop_start hx1 hx2 d1 df, fun j j1 _ => .inl (by linarith [(df j j1).1]), fun _ => .inr fun j j1 _ => (df j j1).1⟩
  | succ t ht ih =>
    have mono : (∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)) → ∃ u, t₀ ≤ u ∧ u < t + 1 ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l) := fun ⟨u, u1, u2, h⟩ => ⟨u, u1, by omega, h⟩
    rcases ih with h | ⟨S, V, P, q, k, I, Q, D⟩
    · exact .inl (mono h)
    have C := fx t (hs.trans ht)
    have C' := fx (t + 1) (by omega)
    by_cases hW : ∃ h, WaitAt n (Finset.univ.image (plc r α c t)) h
    · exact .inl ⟨t, ht, by omega, .inl (.inr (.inl (I.settled C hW)))⟩
    have fin : LastPhase col (plc r α c t) l → ∃ u, t₀ ≤ u ∧ u < t + 1 ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l) := fun h => ⟨t, ht, by omega, .inr h⟩
    rcases event hδ hr hn h2 (sy t (hs.trans ht)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
    · right
      rw [h1] at C' ⊢
      exact ⟨hm S I C h3 C', V, P, q, k, I.move C h3 C', Q.move h3, stop_md_move D I C h3⟩
    · rw [h3]
      by_cases hi : i = l
      · subst hi
        exact (eleven_lead_any I Q C c2 D hW h1 h4 hT).imp (fun ⟨b0, M, hP⟩ => fin ⟨b0, i, M, hP.mono fun _ hj => hj.1⟩) fun h => ⟨hL S I C hW h1 h4 hT, h⟩
      · rcases eleven_foll I Q C c2 hW hi h1 h4 hT with h | h | ⟨b0, V', P', q', k', I', Q'⟩
        · exact .inl (fin h)
        · refine .inr ⟨?_, V, P, q, k, ?_⟩ <;> rw [h.2]
          · exact S
          · exact ⟨I, Q, D⟩
        · exact (hf S I C hW hi h1 h4 hT).imp fin fun Z => ⟨Z, V', P', q', k', I', Q', fun h => absurd h b0⟩

/-- **The account with strict targets, `Sid` and `Md` along every run after an `Entry`**, at most `31` robots, as long as the run has not been over or in the final phase before `t`.  `SevenOddStopped.stopped_account` has this for nine robots, with `StopRy` and without strict targets. -/
theorem eleven_account_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h31 : w.1.n ≤ 31) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (SidAt r α c ρ l t ∧ ∃ V P q k, StopAcc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k ∧ ElevenStrict w.1.col (plc r α c t) (tgt r α c t) l V q ∧ MdAt r α c ρ l V P t)) :=
  eleven_account_with (Z := fun x y => Sid w.1.col x y l ρ) hδ hr ho hn h2 c2 hEn hl hs hD (fun h a ha h1 => absurd h1 (not_lt.2 (h a ha))) (fun S I C h C' => stop_sid_move S I C h C')
    (fun S I C hW h1 h4 hT => stop_sid_lead S I C c2 hW h1 h4 hT) fun S I C hW hi h1 h4 hT => eleven_sid_of I C c2 h31 S hW hi h1 h4 hT

/-- `eleven_account_of` for at most `29` robots. -/
theorem eleven_account (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h29 : w.1.n ≤ 29) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (SidAt r α c ρ l t ∧ ∃ V P q k, StopAcc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k ∧ ElevenStrict w.1.col (plc r α c t) (tgt r α c t) l V q ∧ MdAt r α c ρ l V P t)) :=
  eleven_account_of hδ hr ho hn (h29.trans (by norm_num)) h2 c2 hEn hl hs hD

end run

/-! ## Several followers may still fall -/

section several

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a p q g : Fin n} {z : ℝ × ℝ} {v V δ M Ξ : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **Enough followers are not paid**: besides any four robots there is one outside `P`. -/
structure ElevenFree (l : Fin n) (P : Finset (Fin n)) : Prop where
  n7 : 7 ≤ n
  free : ∀ Q : Finset (Fin n), Q.card ≤ 4 → ∃ j, j ≠ l ∧ j ∉ Q ∧ j ∉ P

/-- **No follower is above its row for `V`**: each rests on it, or it is paid and still falls (`StopFall`).  Any number of them can fall. -/
structure ElevenLow (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (P : Finset (Fin n)) : Prop where
  b : StopBnd x y l V
  ld : Ldr col x y l V
  ot : ∀ j, j ≠ l → Dn col x y V j ∨ (j ∈ P ∧ StopFall col x y V j)
  st : ∀ j, j ≠ l → rr col j = 1 → V - 5 / 2 < (y j).2

/-- **`i` is above its row for `V`**; each other follower rests on its row or still falls. -/
structure ElevenUp (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l i : Fin n) (V : ℝ) (P : Finset (Fin n)) : Prop where
  il : i ≠ l
  b : StopBnd x y l V
  ld : Ldr col x y l V
  hx : rowOf col V i < (x i).2
  hy : (y i).2 < V ∨ ((x i).2 = V ∧ (y i).2 = V ∧ ∃ a, a ≠ l ∧ a ≠ i ∧ StopFall col x y V a)
  yi : V - 5 / 2 ≤ (y i).2
  iP : i ∉ P → rowOf col V i ≤ (y i).2
  ot : ∀ j, j ≠ l → j ≠ i → Dn col x y V j ∨ (j ∈ P ∧ StopFall col x y V j)
  st : ∀ j, j ≠ l → rr col j = 1 → V - 5 / 2 < (y j).2

/-- A way out: nobody is above its row, or the leader has left for ever. -/
def ElevenExit (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (P : Finset (Fin n)) : Prop := ElevenLow col x y l V P ∨ ∃ g p q, StopGone col x y l V g p q

namespace ElevenUp

variable (U : ElevenUp col x y l i V P) (C : Fix col x y e l) (h7 : ElevenFree l P)
include U

/-- No other follower is above its row, and no other target is above its place. -/
theorem le (hj : j ≠ l) (hji : j ≠ i) : (x j).2 ≤ rowOf col V j ∧ (y j).2 ≤ (x j).2 := by
  have dn : Dn col x y V j → (x j).2 ≤ rowOf col V j ∧ (y j).2 ≤ (x j).2 := fun h => ⟨h.2.le, by rw [h.1]⟩
  rcases U.ot j hj hji with h | ⟨-, F⟩
  · exact dn h
  · rw [row_eq, F.1]; push_cast; exact ⟨by linarith [F.2.2.2], F.2.2.1⟩

/-- The level is an upper bound for the target of `i`. -/
theorem yle : (y i).2 ≤ V := U.hy.elim le_of_lt fun h => h.2.1.le

include h7

/-- **Two followers that rest on their rows**, other than `i` and any `g`. -/
theorem pins (g : Fin n) : ∃ p q, p ≠ q ∧ (p ≠ l ∧ p ≠ i ∧ p ≠ g ∧ Dn col x y V p) ∧ q ≠ l ∧ q ≠ i ∧ q ≠ g ∧ Dn col x y V q := by
  obtain ⟨p, p1, p2, p3⟩ := h7.free {i, g} (Finset.card_le_two.trans (by norm_num))
  obtain ⟨q, q1, q2, q3⟩ := h7.free {i, g, p} (Finset.card_le_three.trans (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at p2 q2
  exact ⟨p, q, Ne.symm q2.2.2, ⟨p1, p2.1, p2.2, (U.ot p p1 p2.1).resolve_right fun h => p3 h.1⟩, q1, q2.1, q2.2.1, (U.ot q q1 q2.1).resolve_right fun h => q3 h.1⟩

include C

/-- **The level of a pattern** in which at most one follower `g` is missing. -/
theorem pat (hP : Pat col x (fun j => j ≠ l ∧ j ≠ g) M) : M = V - 1 / 2 := by
  obtain ⟨p, -, -, ⟨p1, -, p3, p4⟩, -⟩ := U.pins h7 g
  have h1 := (hP.1 p ⟨p1, p3⟩).2
  have h2 := p4.2
  rw [row_eq] at h2
  refine le_antisymm (not_lt.1 fun hlt => ?_) (by linarith)
  have hc : 2 < ((Finset.univ \ {l, i, g}) : Finset (Fin n)).card := by
    have h1 := Finset.le_card_sdiff {l, i, g} (Finset.univ : Finset (Fin n))
    have h2 : ({l, i, g} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have := h7.n7
    omega
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 hc
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc
  have off : ∀ j, j ≠ l ∧ j ≠ i ∧ j ≠ g → (x j).2 ≠ M - rr col j := fun j hj h => by
    have := (U.le hj.1 hj.2.1).1
    rw [row_eq] at this; linarith
  exact SevenOddSink.three_far C ha.1 hb.1 hc.1 ab ac bc (hP.2 a b ⟨ha.1, ha.2.2⟩ ⟨hb.1, hb.2.2⟩ (off a ha) (off b hb)) (hP.2 a c ⟨ha.1, ha.2.2⟩ ⟨hc.1, hc.2.2⟩ (off a ha) (off c hc))

/-- **While `i` is above its row no other robot can read a pattern**: neither another follower nor the leader. -/
theorem no_pat (hP : Pat col x (fun j => j ≠ l ∧ j ≠ g) M) : g = i := by
  by_contra h
  have h1 := U.pat C h7 hP
  have h2 := (hP.1 i ⟨U.il, Ne.symm h⟩).2
  have h3 := U.hx
  rw [row_eq] at h3; linarith

omit C in
/-- The level of a call. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ g → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (hlt : |(x l).1| < 2 / 5) : Ξ = V := by
  obtain ⟨p, -, -, ⟨p1, -, p3, p4⟩, -⟩ := U.pins h7 g
  exact lev (.inr p4.2) (hG p p1 p3) h1 h2 U.b.xl.2 fun _ => (U.ld.dp hlt).1

omit C h7 in
theorem same (h : y' = y) : ElevenUp col x y' l i V P := by rw [h]; exact U

omit h7 in
/-- **A move**: `i` stays above its row, or nobody is above its row any more. -/
theorem move (c2 : (palette col).card = 2) (C' : Fix col x' y e l) (H : Mv x y x') : ElevenUp col x' y l i V P ∨ ElevenLow col x' y l V P := by
  have B := U.b.move H
  have L := U.ld.move C C' H
  have hx := U.hx
  have ot : ∀ j, j ≠ l → j ≠ i → Dn col x' y V j ∨ (j ∈ P ∧ StopFall col x' y V j) := fun j j1 j2 => (U.ot j j1 j2).imp (fun h => dn_move h H) fun h => ⟨h.1, h.2.move H⟩
  obtain ⟨β, b0, b1, hβ⟩ := id H i
  have e2 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hβ]; rfl
  by_cases h : rowOf col V i < (x' i).2
  · exact .inl ⟨U.il, B, L, h, U.hy.imp_right fun ⟨h1, h2, a, a1, a2, F⟩ => ⟨by rw [e2, h1, h2]; ring, h2, a, a1, a2, F.move H⟩, U.yi, U.iP, ot, U.st⟩
  right
  have hyr : (y i).2 ≤ rowOf col V i := not_lt.1 fun hlt => h (by
    rcases b1.lt_or_eq with hb | hb
    · rw [e2]; nlinarith [mul_nonneg b0 (sub_pos.2 hlt).le, mul_pos (sub_pos.2 hb) (sub_pos.2 hx)]
    · rw [e2, hb]; linarith)
  have rest : rowOf col V i ≤ (y i).2 → Dn col x' y V i := fun hy => by
    have h1 : (x' i).2 = rowOf col V i := le_antisymm (not_lt.1 h) (H.ge hx.le hy)
    exact ⟨Prod.ext (C'.yx U.il) ((le_antisymm hyr hy).trans h1.symm), h1⟩
  refine ⟨B, L, fun j j1 => ?_, U.st⟩
  by_cases hji : j = i
  · subst hji
    by_cases hy : rowOf col V j ≤ (y j).2
    · exact .inl (rest hy)
    have hP : j ∈ P := by_contra fun h => hy (U.iP h)
    have hxr := not_lt.1 h
    have yi := U.yi
    rcases SevenOddFresh.two_or c2 j with ri | ri
    · rw [row_eq, ri] at hxr hyr hy hx; push_cast at hxr hyr hy hx
      exact .inr ⟨hP, ri, ⟨yi, by linarith [not_le.1 hy]⟩, H.ge (by linarith) le_rfl, by linarith⟩
    · rw [row_eq, ri] at hy; push_cast at hy; exact absurd (by linarith) hy
  · exact ot j j1 hji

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
    (i ∉ P → rowOf col V i ≤ (y' i).2) ∧ (∀ j, j ≠ l → j ≠ i → Dn col x y' V j ∨ (j ∈ P ∧ StopFall col x y' V j)) ∧ ∀ j, j ≠ l → rr col j = 1 → V - 5 / 2 < (y' j).2 := by
  refine ⟨fun _ => h, fun j j1 j2 => ?_, fun j j1 j2 => ?_⟩
  · unfold Dn StopFall; rw [hy j j2]; exact U.ot j j1 j2
  · by_cases hj : j = i
    · rw [hj] at j2 ⊢; rw [row_eq, j2] at h; push_cast at h; linarith
    · rw [hy j hj]; exact U.st j j1 j2

/-- **`i` looks**: it stays, or it gets a last signal (the leader is on the middle column), or it gets the right call from a leader at rest; or the leader has left for ever. -/
theorem foll_i (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    (ElevenUp col x y' l i V P ∧ (y' = y ∨ (x l).1 = 0 ∨ y l = x l)) ∨ ∃ p q, StopGone col x y' l V i p q := by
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
    have hM := U.pat C h7 h.pat
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h.k1
    rw [row_eq] at hx
    have hk : ((k : ℕ) : ℝ) + 1 ≤ rr col i := by
      have : ((k : ℕ) : ℝ) < rr col i := by linarith [h.own.2]
      have : k < rr col i := by exact_mod_cast this
      exact_mod_cast this
    obtain ⟨z1, z2⟩ := h.new
    have hz : rowOf col V i < (y' i).2 := by rw [row_eq]; linarith
    exact ⟨⟨U.il, U.b.put U.il hy ⟨by linarith, by linarith⟩, U.ld.put C U.il hy (.inl h0), U.hx, .inl (by linarith), by linarith, (U.others hy hz.le).1, (U.others hy hz.le).2.1, (U.others hy hz.le).2.2⟩, .inr (.inl h0)⟩
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 U.il hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl ⟨U.same (still h), .inl (still h)⟩
  by_cases hz : (y' i).2 = (x i).2
  · have := still (Prod.ext z1 hz); exact .inl ⟨U.same this, .inl this⟩
  obtain ⟨f1, f2, f3, -, f5⟩ := C.facts U.il k1 k2 k3
  obtain rfl : Ξ = V := U.level h7 hG f3.le f2.le (by linarith)
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast k2.trans c2.le
  have hb : StopBnd x y' l Ξ := U.b.put U.il hy ⟨by unfold row at z2; linarith, z3.trans r2⟩
  by_cases hc : k = rr col i ∧ y l = x l
  · have hro : rowOf col Ξ i ≤ (y' i).2 := by rw [hc.1] at z2; exact z2
    have ho := U.others hy hro
    exact .inl ⟨⟨U.il, hb, U.ld.put C U.il hy (.inr (by rw [hyi]; exact z3)), hx, .inl (lt_of_lt_of_le (lt_of_le_of_ne z3 hz) r2), by unfold row at z2; linarith, ho.1, ho.2.1, ho.2.2⟩, .inr (.inr hc.2)⟩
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
    · exact absurd (U.no_pat C h7 h.pat) hji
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
    ElevenUp col x y' l i V P ∧ (StopNo col x l i V → ((x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x) ∧ ((x l).1 = 0 → (y' l).2 = V)) := by
  obtain ⟨p, -, -, ⟨p1, p2, -, p4⟩, -⟩ := U.pins h7 i
  have mk : StopBnd x y' l V → Ldr col x y' l V → ElevenUp col x y' l i V P := fun B L => by
    have hyi := hy i U.il
    refine ⟨U.il, B, L, U.hx, ?_, by rw [hyi]; exact U.yi, by rw [hyi]; exact U.iP, fun j j1 j2 => by unfold Dn StopFall; rw [hy j j1]; exact U.ot j j1 j2, fun j j1 j2 => by rw [hy j j1]; exact U.st j j1 j2⟩
    rw [hyi]
    exact U.hy.imp_right fun ⟨h1, h2, a, a1, a2, F⟩ => ⟨h1, h2, a, a1, a2, by unfold StopFall at F ⊢; rw [hy a a1]; exact F⟩
  by_cases hz : y' l = x l
  · have hs : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    refine ⟨U.same hs, fun _ => ⟨fun h0 => by rw [hz]; exact Out.self h0, fun h0 => by rw [hz]; exact (U.ld.md h0).1⟩⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · exact (C.no_home hW p1 (.inr p4.2) U.b.xl.2 (fun _ hlt => (U.ld.dp hlt).1) h0 h1 h2 h3).elim
  · obtain ⟨B, L, o1, o2⟩ := stop_break C c2 U.b U.ld hW hyl hy hT K p1 p4
    exact ⟨mk B L, fun _ => ⟨o1, o2⟩⟩
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨B, L, hG, q, t, hq, t0, t1, c1⟩ := stop_serve C U.b U.ld hy h0 hS hSd hz p1 p4 fun j hj h => by
      by_cases hji : j = i
      · rw [hji] at h; exact absurd h U.hx.ne'
      · exact (U.le hj hji).2
    exact ⟨mk B L, fun N => (U.no_good N hG).elim⟩
  have nP : ∀ M, ¬ Pat col x (fun j => j ≠ l) M := fun M hP => p2 (U.no_pat C h7 (g := p) (hP.mono fun j hj => hj.1))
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
      fun _ => ⟨by linarith, c1⟩, fun _ => ⟨m1, fun h => ?_⟩, U.ld.hi⟩ , fun N => (U.no_good N hG).elim⟩
    rw [h3, (mul_eq_zero.1 (q2.symm.trans h)).resolve_right c4, onWay_zero]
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
    (H : Ev col x y x' y' δ) : ElevenExit col x' y' l V P ∨ (ElevenUp col x' y' l i V P ∧ (∀ j, j ≠ l → j ≠ i → y j = x j → y' j = x' j) ∧ (StopNo col x l i V → StopNo col x' l i V) ∧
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


end ElevenUp

end several

section low

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a p q g : Fin n} {z : ℝ × ℝ} {v V δ M Ξ : ℝ} {k : ℕ} {P : Finset (Fin n)}

namespace ElevenLow

variable (S : ElevenLow col x y l V P) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h7 : ElevenFree l P)
include S

/-- No follower is above its row, and no target is above its place. -/
theorem le (hj : j ≠ l) : (x j).2 ≤ rowOf col V j ∧ (y j).2 ≤ (x j).2 := by
  rcases S.ot j hj with h | ⟨-, F⟩
  · exact ⟨h.2.le, by rw [h.1]⟩
  · rw [row_eq, F.1]; push_cast; exact ⟨by linarith [F.2.2.2], F.2.2.1⟩

include h7 in
/-- **Two followers that rest on their rows**, other than any `g`. -/
theorem pins (g : Fin n) : ∃ p q, p ≠ q ∧ (p ≠ l ∧ p ≠ g ∧ Dn col x y V p) ∧ q ≠ l ∧ q ≠ g ∧ Dn col x y V q := by
  obtain ⟨p, p1, p2, p3⟩ := h7.free {g} ((Finset.card_singleton g).le.trans (by norm_num))
  obtain ⟨q, q1, q2, q3⟩ := h7.free {g, p} (Finset.card_le_two.trans (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at p2 q2
  exact ⟨p, q, Ne.symm q2.2, ⟨p1, p2, (S.ot p p1).resolve_right fun h => p3 h.1⟩, q1, q2.1, (S.ot q q1).resolve_right fun h => q3 h.1⟩

include c2 in
/-- **The leader has the first rank and is on the middle column**: `SevenOddLeft.MateCalls`. -/
theorem mates (rl : rr col l = 1) (h0 : (x l).1 = 0) : SevenOddLeft.MateCalls col x y l V := by
  obtain ⟨m1, -⟩ := S.ld.md h0
  have ly := (S.ld.dp (by rw [h0, abs_zero]; norm_num)).2
  refine ⟨c2, rl, fun j j1 j2 => ?_, fun j j1 j2 => ?_, h0, by rw [m1]; constructor <;> linarith, by rw [m1]; exact ⟨by linarith, S.b.yl.2⟩⟩
  · obtain ⟨d1, d2⟩ := (S.ot j j1).resolve_right fun h => by have := h.2.1; omega
    rw [row_eq, j2] at d2; push_cast at d2; exact ⟨d1, by linarith⟩
  · obtain ⟨h1, h2⟩ := S.le j1
    rw [row_eq, j2] at h1; push_cast at h1
    exact ⟨by linarith [S.st j j1 j2], h2, by linarith⟩

include C c2 h7

/-- **One event while the leader is beside the middle column.**  Followers at rest stay at rest, or the leader has left for ever. -/
theorem step (C' : Fix col x' y' e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (H : Ev col x y x' y' δ) :
    (ElevenLow col x' y' l V P ∧ ∀ j, j ≠ l → y j = x j → y' j = x' j) ∨ ∃ g p q, StopGone col x' y' l V g p q := by
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · have L := S.ld.move C C' H
    exact .inl ⟨⟨S.b.move H, L, fun j j1 => (S.ot j j1).imp (fun h => dn_move h H) fun h => ⟨h.1, h.2.move H⟩, S.st⟩,
      fun j _ h => by rw [H.fix h, h]⟩
  obtain ⟨p, q, pq, ⟨p1, p3, dp⟩, q1, q3, dq⟩ := S.pins h7 g
  by_cases hg : g = l
  · subst hg
    have mk : StopBnd x' y' g V → Ldr col x' y' g V → ElevenLow col x' y' g V P := fun B L =>
      ⟨B, L, fun j j1 => by unfold Dn StopFall; rw [hy j j1]; exact S.ot j j1, fun j j1 j2 => by rw [hy j j1]; exact S.st j j1 j2⟩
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
  have stay : y' = y → ElevenLow col x' y' l V P ∧ ∀ j, j ≠ l → y j = x' j → y' j = x' j := fun h => by rw [h]; exact ⟨S, fun _ _ h => h⟩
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

end ElevenLow

end low

section ends

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i a : Fin w.1.n} {s t t₀ t₁ T : ℕ} {P : Finset (Fin w.1.n)}

section go

variable (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T)
include hno G

/-- **Nobody above its row**: within two epochs the leader is on the middle column. -/
theorem eleven_low_mid (h7 : ElevenFree l P) (c2 : (palette w.1.col).card = 2) (S : ElevenLow w.1.col (plc r α c s) (tgt r α c s) l V P) {K : ℕ} (h5 : 5 ≤ K) (hE : r.EpochsBetween (2 + K) s T) :
    ∃ t, s ≤ t ∧ ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P ∧ (plc r α c t l).1 = 0 ∧ r.EpochsBetween K t T := by
  by_contra hc
  push Not at hc
  obtain ⟨u2, hE, eX⟩ := epochs_add 2 hE
  obtain ⟨u1, e1, e2⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le eX
  have hv : V ≤ V ∧ V ≤ V + 3 / 50 := ⟨le_rfl, by linarith⟩
  have off : ∀ {t}, s ≤ t → t ≤ u2 → ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P → (plc r α c t l).1 ≠ 0 := fun {t} t1 t2 S h0 =>
    hc t t1 S h0 (epochs_earlier t2 eX)
  have Q : ∀ {t}, s ≤ t → t ≤ T → ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h1 h2 S => by
    obtain ⟨p, -, -, ⟨p1, -, p2⟩, -⟩ := S.pins h7 l
    exact stop_quiet (hno _) G c2 hv h1 h2 S.b p1 p2
  have nx : ∀ {t}, s ≤ t → t < u2 → ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P → _ := fun {t} h1 h2 S =>
    (S.step (G.fix h1) c2 h7 (G.fix (h1.trans (Nat.le_succ t))) (Q h1 (by omega) S).2 (off h1 h2.le S) (ev_at G h1)).resolve_right fun ⟨g, p, q, X⟩ =>
      stop_gone_end (not_soon (hno _) (by omega)) (later G (by omega)) c2 hv X (epochs_fewer (epochs_earlier h2 eX) h5)
  have at_ := persist (T := u2) (P := fun t => ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P) S fun t h1 h2 S => (nx h1 h2 S).1
  have F1 : ∀ j, j ≠ l → ∀ t, u1 ≤ t → t ≤ u2 → tgt r α c t j = plc r α c t j := fun j hj t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
    exact persist (T := u2) (P := fun t => tgt r α c t j = plc r α c t j) (idle_at G p1 p3) (fun t h1 h2 h => (nx (by omega) h2 (at_ t (by omega) h2.le)).2 j hj h) t (by omega) t2
  obtain ⟨p, g1, g2, g3⟩ := looks_in e2 l
  exact rest_all (Q (by omega) (by omega) (at_ p (by omega) (by omega))).1 (fun j hj => F1 j hj p g1 g2.le) (idle_at G (by omega) g3)

/-- **A follower above its row**: a way out comes within seven epochs. -/
theorem eleven_up_end (h7 : ElevenFree l P) (c2 : (palette w.1.col).card = 2) (U : ElevenUp w.1.col (plc r α c s) (tgt r α c s) l i V P) {K : ℕ}
    (hX : ∀ t, s ≤ t → ElevenExit w.1.col (plc r α c t) (tgt r α c t) l V P → ¬ r.EpochsBetween K t T) (hE : r.EpochsBetween (7 + K) s T) : False := by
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
  have Q : ∀ {t}, s ≤ t → t ≤ T → ElevenUp w.1.col (plc r α c t) (tgt r α c t) l i V P → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h1 h2 U => by
    obtain ⟨p, -, -, ⟨q1, -, -, q4⟩, -⟩ := U.pins h7 l
    exact stop_quiet (hno _) G c2 ⟨le_rfl, by linarith⟩ h1 h2 U.b q1 q4
  have nx : ∀ {t}, s ≤ t → t < u7 → ElevenUp w.1.col (plc r α c t) (tgt r α c t) l i V P → _ := fun {t} h1 h2 U =>
    (U.step (G.fix h1) h7 (G.fix (h1.trans (Nat.le_succ t))) c2 (Q h1 (by omega) U).1 (Q h1 (by omega) U).2 (ev_at G h1)).resolve_left fun X =>
      hX _ (by omega) X (epochs_earlier h2 eX)
  have at_ := persist (T := u7) (P := fun t => ElevenUp w.1.col (plc r α c t) (tgt r α c t) l i V P) U fun t h1 h2 U => (nx h1 h2 U).1
  have st := fun {t : ℕ} (h1 : s ≤ t) (h2 : t < u7) => (nx h1 h2 (at_ t h1 h2.le)).2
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
    rest_all (Q (by omega) (by omega) (at_ t (by omega) t2)).1 (all t1 t2 h) h'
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

end ends

/-! ## The state at the first `LastPhase` -/

section arrival

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a : Fin n} {ρ V δ M : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **The level of a pattern**: if the unpaid followers of a pattern rest on their rows for `V`, then `M = V - 1/2`.  For three unpaid followers cannot be equally far from the middle column. -/
theorem eleven_rows_of (C : Fix col x y e l) (h7 : ElevenFree l P) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) (all : ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j) : M = V - 1 / 2 := by
  by_contra hM
  obtain ⟨a, g1, g2, g3⟩ := h7.free {i} ((Finset.card_singleton i).le.trans (by norm_num))
  obtain ⟨b, g4, g5, g6⟩ := h7.free {i, a} (Finset.card_le_two.trans (by norm_num))
  obtain ⟨c, g7, g8, g9⟩ := h7.free {i, a, b} (Finset.card_le_three.trans (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at g2 g5 g8
  have ha : a ≠ l ∧ a ≠ i ∧ a ∉ P := ⟨g1, g2, g3⟩
  have hb : b ≠ l ∧ b ≠ i ∧ b ∉ P := ⟨g4, g5.1, g6⟩
  have hc : c ≠ l ∧ c ≠ i ∧ c ∉ P := ⟨g7, g8.1, g9⟩
  have ab : a ≠ b := Ne.symm g5.2
  have ac : a ≠ c := Ne.symm g8.2.1
  have bc : b ≠ c := Ne.symm g8.2.2
  have off : ∀ j, j ≠ l ∧ j ≠ i ∧ j ∉ P → (x j).2 ≠ M - rr col j := fun j hj h => hM (by
    have := (all j hj.1 hj.2.1 hj.2.2).2
    rw [row_eq] at this; linarith)
  have eab := hP.2 a b ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ (off a ha) (off b hb)
  have eac := hP.2 a c ⟨ha.1, ha.2.1⟩ ⟨hc.1, hc.2.1⟩ (off a ha) (off c hc)
  have col_ne : ∀ {f g}, f ≠ l → g ≠ l → f ≠ g → (x f).1 ≠ (x g).1 := fun {f g} h1 h2 h h' => h (same_col C.hc (C.inn h1) (C.inn h2) h')
  have p1 := (abs_eq_abs.1 eab).resolve_left (col_ne ha.1 hb.1 ab)
  have p2 := (abs_eq_abs.1 eac).resolve_left (col_ne ha.1 hc.1 ac)
  exact col_ne hb.1 hc.1 bc (by linarith)

/-- **At a `LastPhase` the level is known under `StopTwo`**: `SevenOddStopped.stopped_rows` with `ElevenFree` for `n ≤ 9`.  The proof is the same. -/
theorem eleven_rows (T : StopTwo col y l i ρ) (I : StopAcc col x y e l ρ V P q k) (S : Sid col x y l ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h7 : ElevenFree l P) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    q = l ∧ M = V - 1 / 2 ∧ ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j := by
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
  exact ⟨ql, eleven_rows_of C h7 hP all, all⟩

/-- **When the level of the pattern is known** (`hR`): nobody is above its row (`ElevenLow`), or `i` is (`ElevenUp`), or `i` rests on the level and all others on their rows (`SevenOddHeld.In`). -/
theorem eleven_final_of (hR : q = l ∧ M = V - 1 / 2 ∧ ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j) (I : StopAcc col x y e l ρ V P q k) (D : Md x y l ρ V P) (W : ElevenStrict col x y l V q) (C : Fix col x y e l)
    (c2 : (palette col).card = 2) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    ElevenLow col x y l V P ∨ ElevenUp col x y l i V P ∨ SevenOddHeld.In col x y l V (fun j => j ≠ l) := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  obtain ⟨ql, hM, hrow⟩ := hR
  obtain ⟨j₀, a1, a2, -, a4⟩ := I.pin C c2 i
  have d0 := hrow j₀ a1 a2 a4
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
  have dn : ∀ j, j ≠ l → (x j).2 ≤ rowOf col V j → rowOf col V j ≤ (y j).2 → Dn col x y V j := fun j j1 g1 g2 =>
    ⟨Prod.ext (C.yx j1) (le_antisymm (I.fo j j1).2.1 (g1.trans g2)), le_antisymm g1 (g2.trans (I.fo j j1).2.1)⟩
  have xrow : ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ rowOf col V j := fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).2]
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
  have cls : ∀ j, j ≠ l → (x j).2 ≤ rowOf col V j → Dn col x y V j ∨ (j ∈ P ∧ StopFall col x y V j) := fun j j1 h => by
    by_cases hj : j ∈ P
    · exact (two j j1 h).imp_right fun h => ⟨hj, h⟩
    · exact .inl (unpaid j j1 hj h)
  have st : ∀ j, j ≠ l → rr col j = 1 → V - 5 / 2 < (y j).2 := fun j j1 j2 => by
    rcases W j j1 (by rw [ql]; exact j1) with h | h
    · exact h
    · have := h.2
      rw [h.1, this, row_eq, j2]; push_cast; linarith
  by_cases hi : i = l ∨ (x i).2 ≤ rowOf col V i
  · left
    refine ⟨B, L, fun j j1 => cls j j1 ?_, st⟩
    by_cases hj : j = i
    · rw [hj] at j1 ⊢; exact hi.resolve_left j1
    · exact xrow j j1 hj
  right
  push Not at hi
  obtain ⟨il, hx⟩ := hi
  obtain ⟨f1, f2, f3⟩ := I.fo i il
  have iP : i ∉ P → rowOf col V i ≤ (y i).2 := fun h => by
    have := (I.gd i il (by rw [ql]; exact il) h).resolve_right fun d => hx.ne' d.2
    rw [row_eq]; linarith [hr i]
  have ot : ∀ j, j ≠ l → j ≠ i → Dn col x y V j ∨ (j ∈ P ∧ StopFall col x y V j) := fun j j1 j2 => cls j j1 (xrow j j1 j2)
  by_cases hV : (y i).2 < V
  · exact .inl ⟨il, B, L, hx, .inl hV, f1, iP, ot, st⟩
  have yV : (y i).2 = V := le_antisymm (f2.trans f3) (not_lt.1 hV)
  have xV : (x i).2 = V := le_antisymm f3 (by linarith)
  by_cases hF : ∃ a, a ≠ l ∧ a ≠ i ∧ StopFall col x y V a
  · exact .inl ⟨il, B, L, hx, .inr ⟨xV, yV, hF⟩, f1, iP, ot, st⟩
  have hd : ∀ j, j ≠ l → j ≠ i → Dn col x y V j := fun j j1 j2 => (ot j j1 j2).resolve_right fun h => hF ⟨j, j1, j2, h.2⟩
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

/-- **At the first `LastPhase`, under `StopTwo`**: nobody is above its row (`ElevenLow`), or `i` is (`ElevenUp`), or `i` rests on the level and all others on their rows (`SevenOddHeld.In`). -/
theorem eleven_final (T : StopTwo col y l i ρ) (I : StopAcc col x y e l ρ V P q k) (S : Sid col x y l ρ) (D : Md x y l ρ V P) (W : ElevenStrict col x y l V q) (C : Fix col x y e l)
    (c2 : (palette col).card = 2) (h7 : ElevenFree l P) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    ElevenLow col x y l V P ∨ ElevenUp col x y l i V P ∨ SevenOddHeld.In col x y l V (fun j => j ≠ l) := eleven_final_of (eleven_rows T I S C c2 h7 h0 hP) I D W C c2 h0 hP

end arrival

/-! ## The leader has the last rank -/

section set

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {u : Fin n → ℝ} {v Ξ M ρ : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **`j` is a nearest follower of the last rank.**  `u` are the abscissae. -/
def ElevenNear (col : Fin n → Fin m) (u : Fin n → ℝ) (l j : Fin n) : Prop := rr col j = 2 ∧ ∀ i, i ≠ l → rr col i = 2 → |u j| ≤ |u i|

/-- **The team**: two colours, a leader of the last rank, two followers of the first rank and one or more of the last, and besides any two robots an unpaid follower that is not a nearest one of the last rank. -/
structure ElevenTeam (col : Fin n → Fin m) (u : Fin n → ℝ) (l : Fin n) (P : Finset (Fin n)) : Prop where
  k2 : (palette col).card = 2
  rl : rr col l = 2
  one : ∀ i, ∃ a, a ≠ l ∧ a ≠ i ∧ rr col a = 1
  two : ∃ h, h ≠ l ∧ rr col h = 2
  free : ∀ i b, ∃ p, p ≠ l ∧ p ∉ P ∧ ¬ ElevenNear col u l p ∧ p ≠ i ∧ p ≠ b

/-- **Two followers of the last rank**: besides any robot there is one. -/
def ElevenPair (col : Fin n → Fin m) (l : Fin n) : Prop := ∀ i, ∃ h, h ≠ l ∧ h ≠ i ∧ rr col h = 2

/-- **Every view beside the middle column in which all followers but one are good has the level `v`.** -/
def ElevenLev (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  ∀ ⦃i Ξ⦄, (x l).1 ≠ 0 → i ≠ l → Ξ - 1 / 3 ≤ (x l).2 → (x l).2 < Ξ → |(x l).1| ≤ 1 / 3 → (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) → Ξ = v

namespace ElevenTeam

variable (K : ElevenTeam col u l P)
include K

theorem kc : ((palette col).card : ℝ) = 2 := by rw [K.k2]; norm_num

theorem num (j : Fin n) : (rr col j = 1 ∧ ((rr col j : ℕ) : ℝ) = 1) ∨ (rr col j = 2 ∧ ((rr col j : ℕ) : ℝ) = 2) := by
  rcases SevenOddFresh.two_or K.k2 j with h | h
  · exact .inl ⟨h, by rw [h]; norm_num⟩
  · exact .inr ⟨h, by rw [h]; norm_num⟩

end ElevenTeam

/-- **Any number of low followers of the first rank, the leader of the last rank**: `SevenOddMate.St0` for a set.  No target of the first rank is on the lowest row; the unpaid followers of the first rank and the farther ones
of the last rank rest on their rows.  A follower of the last rank goes up only if the leader is on the lowest row or below it. -/
structure ElevenSet (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (P : Finset (Fin n)) : Prop where
  ab : ∀ j, j ≠ l → (x j).1 = u j
  f1 : ∀ j, j ≠ l → rr col j = 1 → (v - 5 / 2 < (x j).2 ∧ (x j).2 ≤ v - 3 / 2) ∧ v - 5 / 2 < (y j).2 ∧ (y j).2 ≤ v - 3 / 2
  f2 : ∀ j, j ≠ l → rr col j = 2 → (v - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - 5 / 2) ∧ v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - 5 / 2
  dn : ∀ j, j ≠ l → (j ∉ P ∨ rr col j = 2) → ¬ ElevenNear col u l j → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2
  xl : v - 35 / 4 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 35 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v
  hh : Hh x y l v
  up : (x l).1 = 0 → (y l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2
  rs : ∀ j, j ≠ l → rr col j = 2 → (x j).2 < (y j).2 → (x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2
  ld : Go x y l ∨ Hm col x y l v

namespace ElevenSet

variable (I : ElevenSet col x y u l v P) (K : ElevenTeam col u l P) (C : Fix col x y e l)
include I

include K in
theorem fx (j : Fin n) (hj : j ≠ l) : v - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2 := by
  rcases K.num j with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h']
  · have := I.f1 j hj h; constructor <;> linarith [this.1.1, this.1.2]
  · have := I.f2 j hj h; constructor <;> linarith [this.1.1, this.1.2]

include K in
theorem fy (j : Fin n) (hj : j ≠ l) : v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2 := by
  rcases K.num j with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h']
  · have := I.f1 j hj h; constructor <;> linarith [this.2.1, this.2.2]
  · have := I.f2 j hj h; constructor <;> linarith [this.2.1, this.2.2]

include K

/-- A follower of the last rank. -/
theorem last : ∃ h, h ≠ l ∧ rr col h = 2 ∧ v - 11 / 4 ≤ (x h).2 ∧ (x h).2 ≤ v - 5 / 2 := by
  obtain ⟨h, h1, h2⟩ := K.two
  exact ⟨h, h1, h2, (I.f2 h h1 h2).1⟩

/-- **The level of a view in which all followers but `i` are good is `v`**, wherever the leader is, if one of the others has the last rank. -/
theorem lev (hh : ∃ h, h ≠ l ∧ h ≠ i ∧ rr col h = 2) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) : Ξ = v := by
  obtain ⟨a, a1, a2, a3⟩ := K.one i
  obtain ⟨h, h1, h2, h3⟩ := hh
  obtain ⟨p, p1, p2, p3, p4, -⟩ := K.free i i
  have xa := (I.f1 a a1 a3).1
  have xh := (I.f2 h h1 h3).1
  have xp := (I.dn p p1 (.inl p2) p3).2
  have ga := hG a a1 a2
  have gh := hG h h1 h2
  have gp := hG p p1 p4
  simp only [Gd, row_eq] at ga gh gp
  rw [a3] at ga; rw [h3] at gh; push_cast at ga gh
  rcases K.num p with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] at xp gp <;> rcases ga with ga | ga <;> rcases gh with gh | gh <;> rcases gp with gp | gp <;> linarith [xa.1, xa.2, xh.1, xh.2]

/-- With two followers of the last rank every view has the level `v`. -/
theorem lev_pair (hh : ElevenPair col l) : ElevenLev col x l v := fun i _ _ _ _ _ _ hG => I.lev K (hh i) hG

/-- If all followers are good, all are on their rows under `v`. -/
theorem lev_mid (hG : ∀ j, j ≠ l → Gd col x Ξ j) : Ξ = v ∧ ∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2 := by
  obtain ⟨g, g1, -, g2⟩ := K.one l
  obtain ⟨h, h1, h2⟩ := K.two
  obtain rfl := I.lev K (i := g) ⟨h, h1, fun h' => by rw [h', g2] at h2; omega, h2⟩ fun j hj _ => hG j hj
  refine ⟨rfl, fun j hj => ?_⟩
  have := (I.fx K j hj).2
  have := rr_one col j
  rcases hG j hj with h | h
  · linarith
  · rw [row_eq] at h; exact h

/-- **A pattern of last signals is that of `v`.** -/
theorem pin (C : Fix col x y e l) (hi : i ≠ l) (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = v - 1 / 2 := by
  obtain ⟨p, p1, p2, p3, p4, -⟩ := K.free i i
  have hx := (I.dn p p1 (.inl p2) p3).2
  have h1 := (h.1 p ⟨p1, p4⟩).2
  obtain ⟨g, g1, g2, g3⟩ := h.exact C.ho C.hn C.hc C.hl hi
  have := (I.fx K g g1).2
  linarith

include C

/-- **A good view beside the middle column**: all followers are on their rows, and the leader is on a ray of the signals of `v`. -/
theorem snd_off (L : ElevenLev col x l v) (h0 : (x l).1 ≠ 0) (h : Snd col x l) : (∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2) ∧
    ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t := by
  obtain ⟨-, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -, hf⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
  obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  have r2 : (x l).2 < Ξ := by
    obtain ⟨-, d2, -, -, -⟩ := C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
    refine lt_of_le_of_ne r2 fun h => h0 ?_
    have e2 : (x l).2 = Ξ + t * ((signalFor col x 0 Ξ q).2 - Ξ) := by rw [ht]; rfl
    have e3 : t * ((signalFor col x 0 Ξ q).2 - Ξ) = 0 := by linarith
    have e4 : t = 0 := (mul_eq_zero.1 e3).resolve_right fun h => by linarith
    rw [ht, e4]; unfold onWay; simp
  have hv : Ξ = v := by
    by_cases hj : ∃ j, j ≠ l ∧ ¬ Gd col x Ξ j
    · obtain ⟨j, j1, j2⟩ := hj
      have hs := ((or_assoc.2 (hf j j1)).resolve_left j2).2.2
      refine L h0 j1 r1 r2 (by linarith) fun i i1 i2 => ?_
      rcases or_assoc.2 (hf i i1) with h | ⟨-, -, h⟩
      · exact h
      · exact absurd (C.dec i1 j1 (rk_pos (mem_palette col i)) (rk_le _ _) (rk_pos (mem_palette col j)) (rk_le _ _) h hs).1 i2
    · push Not at hj
      exact (I.lev_mid K hj).1
  subst hv
  have hE : ∀ j, j ≠ l → (x j).2 = Ξ - rr col j - 1 / 2 := fun j hj => by
    have h3 := (I.fx K j hj).2
    have := rr_one col j
    rcases hf j hj with h | h | ⟨h, -⟩
    · linarith
    · rw [row_eq] at h; exact h
    · rw [row_eq] at h; linarith
  exact ⟨hE, q, hq, t, t0, t1, ht⟩

/-- **No homecoming.** -/
theorem no_home (H : ℝ) : ¬ SevenOver.HomeX x H := fun ⟨h1, h2, b', l', hl', hne⟩ => by
  obtain ⟨rfl, rfl⟩ := C.ld hl'
  obtain ⟨h, h3, -, hx1, hx2⟩ := I.last K
  obtain ⟨⟨-, h4⟩, h5⟩ := h2 0 l' C.hl
  rw [offs_mid] at h4 h5
  have hf := h1 h (C.inn h3)
  have := abs_nonneg (x l').1
  rcases I.hh (.inl hne) (.inl h4) with ⟨p, -⟩ | ⟨-, -, j, j1, p, -⟩ | ⟨p, -, -⟩
  · linarith
  · linarith [h1 j (C.inn j1)]
  · linarith

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  obtain ⟨g, g1, -, g2, g3⟩ := I.last K
  have hg := h3 g (C.inn g1)
  have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at h1; norm_num at h1
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ v - 13 / 4 := by
    rcases I.hh (.inl h0) (.inl h1.le) with ⟨p, -⟩ | ⟨-, p, -⟩ | ⟨p, -, q⟩
    · linarith
    · linarith
    refine ⟨le_antisymm (q h1.le) ?_, p⟩
    rcases I.ld with (⟨-, o⟩ | ⟨h, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩
    · exact o.far h1.ge
    · exact absurd h h0
    · linarith [(C.ray hq (t0.trans t1) t2 p1).2.2.2]
  intro b' l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [(I.fy K f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1, key.2]

omit K in
/-- **A move keeps the state.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : ElevenSet col x' y u l v P := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have sg : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun hq => by unfold signalFor; rw [C.same C' hq]
  have hm : Hm col x y l v → Hm col x' y l v ∧ v - 1 / 3 ≤ (x' l).2 ∧ v - 1 / 3 ≤ (y l).2 := fun ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ => by
    have e3 : x' l = onWay 0 v (signalFor col x 0 v q) (t + β * (t' - t)) := by rw [hβ, p1, p2, way_ray]
    have s0 : t' ≤ t + β * (t' - t) := by nlinarith
    have s1 : t + β * (t' - t) ≤ t := by nlinarith
    exact ⟨⟨q, hq, _, t', t0, s0, s1.trans t2, by rw [sg hq]; exact e3, by rw [sg hq]; exact p2⟩,
      (C.ray hq (t0.trans s0) (s1.trans t2) e3).2.1, (C.ray hq t0 (t1.trans t2) p2).2.1⟩
  have hh : (((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ (x l).1 = 0) → Hh x' y l v := fun G hne hx => by
    have hne' : (x l).1 ≠ 0 ∨ (y l).1 ≠ 0 := by
      by_contra hno
      push Not at hno
      rcases hne with h | h
      · exact h (by rw [e1, hno.1, hno.2]; ring)
      · exact h hno.2
    have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      rcases G with ⟨-, h1⟩ | h0
      swap
      · left; rw [h0, abs_zero]; norm_num
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      rw [e1, (mix_abs h1.side b0 b1).1] at hx
      nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.le)]
    rcases I.hh hne' hx' with ⟨p1, p2⟩ | ⟨p1, p2, j, j1, j2, j3⟩ | ⟨p1, p2, p3⟩
    · exact .inl ⟨h.ge p1 p2, p2⟩
    · have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
      exact .inr (.inl ⟨by rw [e4]; exact p1, by rw [e4]; exact p2, j, j1, by rw [e4]; exact mv_lt h j2 j3, by rw [e4]; exact j3⟩)
    · refine .inr (.inr ⟨h.le p1 p2, p2, fun h5 => ?_⟩)
      by_contra h6
      rcases G with ⟨-, h1⟩ | h0
      · by_cases h7 : |(x l).1| ≤ 2 / 5
        · exact h6 (p3 h7)
        · rw [not_le] at h6 h7
          rw [e1, (mix_abs h1.side b0 b1).1] at h5
          nlinarith [mul_nonneg b0 (sub_nonneg.2 h6.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h7.le)]
      · exact h6 (p3 (by rw [h0, abs_zero]; norm_num))
  refine ⟨fun j hj => (C.same C' hj).trans (I.ab j hj), fun j hj r1 => ?_, fun j hj r2 => ?_, fun j hj hp hb => ?_, ⟨h.ge I.xl.1 I.yl.1, h.le I.xl.2 I.yl.2⟩, I.yl, ?_, fun h0 => ?_, fun j hj r2 hlt => ?_, ?_⟩
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := I.f1 j hj r1
    refine ⟨⟨not_le.1 fun h' => ?_, h.le a2 a4⟩, a3, a4⟩
    have := h.ge (j := j) (b := min (x j).2 (y j).2) (min_le_left _ _) (min_le_right _ _)
    exact absurd (this.trans h') (not_le.2 (lt_min a1 a3))
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := I.f2 j hj r2
    exact ⟨⟨h.ge a1 a3, h.le a2 a4⟩, a3, a4⟩
  · rw [h.fix (I.dn j hj hp hb).1]; exact I.dn j hj hp hb
  · rcases I.ld with (G | ⟨h0, -⟩) | H
    · exact hh (.inl G)
    · exact hh (.inr h0)
    · exact fun _ _ => .inl (hm H).2
  · by_cases hx0 : (x l).1 = 0
    · rcases I.up hx0 with h1 | h1
      · exact .inl (by rw [e2]; nlinarith)
      · rcases le_or_gt (y l).2 (x l).2 with h3 | h3
        · exact .inl (by rw [e2]; nlinarith)
        · exact .inr (by rw [e2]; nlinarith)
    · rcases I.ld with (⟨-, o⟩ | ⟨h1, -⟩) | H
      · have := (out_step (x := x) o b0 b1).side
        rw [← hβ, h0, mul_zero] at this; exact absurd this (lt_irrefl _)
      · exact absurd h1 hx0
      · exact .inr (by linarith [(hm H).2.1])
  · obtain ⟨h1, h3⟩ := I.rs j hj r2 (not_le.1 fun h' => absurd (h.ge h' le_rfl) (not_le.2 hlt))
    exact ⟨h.le h1 h3, h3⟩
  · exact I.ld.imp (fun G => G.move h) fun H => (hm H).1

omit K C in
/-- The leader with a new target. -/
theorem steer (hy : ∀ j, j ≠ l → y' j = y j) (h1 : v - 35 / 4 ≤ (y' l).2 ∧ (y' l).2 ≤ v) (h2 : Hh x y' l v) (h3 : (x l).1 = 0 → (y' l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2)
    (h4 : (x l).2 ≤ v - 5 / 2 → (y' l).2 ≤ v - 5 / 2) (h5 : Go x y' l ∨ Hm col x y' l v) : ElevenSet col x y' u l v P :=
  ⟨I.ab, fun j hj r => by rw [hy j hj]; exact I.f1 j hj r, fun j hj r => by rw [hy j hj]; exact I.f2 j hj r, fun j hj hp hb => by rw [hy j hj]; exact I.dn j hj hp hb,
    I.xl, h1, h2, h3, fun j hj r hlt => by rw [hy j hj] at hlt; have h := (I.rs j hj r hlt).1; exact ⟨h, h4 h⟩, h5⟩

/-- **The leader looks on the middle column.** -/
theorem lead_mid (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 = 0) (hT : Turn col x l ρ (y' l)) :
    ElevenSet col x y' u l v P := by
  have hL : Look col x l (y' l) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨X1, X2⟩ := I.xl
  by_cases hS : Snd col x l
  · have hlow : v - 5 / 2 ≤ (x l).2 ∧ ∀ a, a ≠ l → rr col a = 1 → (x a).2 ≠ v - 3 / 2 → v - 3 / 2 ≤ (x l).2 := by
      rcases place C h0 hS with hG | ⟨Ξ, h1, h2, h3⟩
      · have := (I.lev_mid K hG).1
        exact ⟨by linarith, fun _ _ _ _ => by linarith⟩
      · obtain ⟨p, p1, p2, p3, -⟩ := K.free l l
        have hx := (I.dn p p1 (.inl p2) p3).2
        have h5 := (h1 p p1).2
        rw [K.kc] at h2
        have hΞ : v ≤ Ξ := by linarith
        refine ⟨by linarith, fun a al ra hne => ?_⟩
        have h6 := h3 a al
        rw [ra] at h6; push_cast at h6
        have := (I.f1 a al ra).1.2
        by_cases h : (x a).2 = Ξ - 1 - 1 / 2
        · exact absurd (by linarith) hne
        · linarith [h6 h]
    have fin : (y' l).1 = 0 → v - 5 / 2 ≤ (y' l).2 → (y' l).2 ≤ v → ((y' l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2) → ElevenSet col x y' u l v P :=
      fun z1 z2 z3 z4 => I.steer hy ⟨by linarith, z3⟩ (fun h => absurd h (by push Not; exact ⟨h0, z1⟩)) (fun _ => z4)
        (fun h => by rcases z4 with h' | h' <;> linarith) (.inl (.inr ⟨h0, .inl z1⟩))
    rcases mid_good C h0 hS hL with h | ⟨Ξ, hG, j, j1, j2⟩ | ⟨z1, M, hP, β, T, b0, b1, hz, hT'⟩
    · exact fin (by rw [h]; exact h0) (by rw [h]; exact hlow.1) (by rw [h]; exact X2) (.inl (by rw [h]))
    · exfalso
      obtain ⟨rfl, h⟩ := I.lev_mid K hG
      exact j2 (by rw [row_eq]; exact h j j1)
    · obtain ⟨g, g1, -⟩ := K.one l
      obtain rfl := I.pin K C g1 (hP.mono fun j hj => hj.1)
      rw [K.kc] at hT'
      have hT2 : v - 5 / 2 ≤ T ∧ T ≤ v ∧ (T ≤ (x l).2 ∨ v - 5 / 2 < (x l).2) := by
        rcases hT' with ⟨h, h'⟩ | h | ⟨j, j1, j2, h⟩
        · exact ⟨by linarith, by linarith, .inr (lt_of_le_of_ne hlow.1 fun h => h' (by linarith))⟩
        · rw [h]; exact ⟨hlow.1, X2, .inl le_rfl⟩
        · rcases K.num j with ⟨e, e'⟩ | ⟨-, e'⟩
          · rw [e'] at h j2
            have := hlow.2 j j1 e (by linarith)
            exact ⟨by linarith, by linarith, .inl (by linarith)⟩
          · rw [e'] at h
            exact ⟨by linarith, by linarith, .inl (by linarith [hlow.1])⟩
      obtain ⟨t1, t2, t3⟩ := hT2
      refine fin z1 (by rw [hz]; nlinarith [hlow.1]) (by rw [hz]; nlinarith) (t3.imp_left fun h => by rw [hz]; nlinarith)
  · obtain ⟨β, s, w, t, ⟨b0, b1⟩, hs, ⟨⟨j, j1, jw⟩, hw⟩, ⟨e1, e2⟩, hβ, hB⟩ := breaks_low C hS hW (I.no_home K C) hT
    obtain ⟨g, g1, -, g2, g3⟩ := I.last K
    have hwg := hw g g1
    have hj := I.fx K j j1
    have hjr := rr_one col j
    rw [h0] at e1
    rw [K.kc, h0, abs_zero] at hB
    have as : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs0 : s ≠ 0 := fun h => by rw [h, abs_zero] at as; norm_num at as
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨h, ⟨⟨-, h'⟩, rfl⟩ | ⟨h', rfl⟩⟩⟩
    · norm_num at h
    · -- far below
      simp only at e1 e2
      have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
      have z1 : (y' l).1 = β * s * (2 / 5) := by rw [e1]; ring
      have za : |(y' l).1| ≤ 2 / 5 := by rw [z1, abs_mul, abs_mul, as, abs_of_nonneg b0, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]; linarith
      exact I.steer hy (by rw [z2]; exact I.xl) (fun _ _ => .inr (.inr ⟨by linarith, by linarith, fun _ => za⟩)) (fun _ => .inl z2.le) (fun h => by rw [z2]; exact h)
        (.inl (.inr ⟨h0, .inr z2.le⟩))
    · -- sideways
      simp only at e1 e2
      have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
      have z1 : (y' l).1 = β * (s / 2) := by rw [e1]; ring
      have hv : v - 2 < (x l).2 := by linarith
      have wit : ∃ g, g ≠ l ∧ (x g).2 < (x l).2 - 3 / 4 ∧ (y g).2 < (x l).2 - 3 / 4 := by
        rcases K.num j with ⟨e, -⟩ | ⟨e, -⟩
        · have q3 := (I.f1 j j1 e).1.1
          obtain ⟨q, q1, q2⟩ := K.two
          have q4 := I.f2 q q1 q2
          exact ⟨q, q1, by linarith [q4.1.2], by linarith [q4.2.2]⟩
        · refine ⟨j, j1, by linarith, ?_⟩
          by_contra hge
          have := (I.rs j j1 e (by linarith [not_lt.1 hge])).1
          linarith
      obtain ⟨q, q1, q2, q3⟩ := wit
      exact I.steer hy (by rw [z2]; exact I.xl) (fun _ _ => .inr (.inl ⟨z2, hv, q, q1, q2, by rw [hy q q1]; exact q3⟩)) (fun _ => .inl z2.le) (fun h => by rw [z2]; exact h)
        (.inl (.inr ⟨h0, .inr z2.le⟩))
    · -- straight down
      simp only at e1 e2
      have z1 : (y' l).1 = 0 := by rw [e1]; ring
      have hw6 : w < 6 := by linarith [not_le.1 h]
      have hwl : -(3 / 4) ≤ w := by
        by_contra hlt
        exact h' ⟨by norm_num, by linarith [not_le.1 hlt]⟩
      have z2 : (y' l).2 ≤ (x l).2 := by rw [e2]; nlinarith
      have z3 : v - 35 / 4 ≤ (y' l).2 := by rw [e2]; nlinarith
      exact I.steer hy ⟨z3, z2.trans X2⟩ (fun h => absurd h (by push Not; exact ⟨h0, z1⟩)) (fun _ => .inl z2) (fun h => z2.trans h)
        (.inl (.inr ⟨h0, .inr z2⟩))

/-- **The leader breaks beside the middle column.** -/
theorem lead_brk (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (hS : ¬ Snd col x l)
    (K' : Brk col x l (y' l)) (hT : Turn col x l ρ (y' l)) :
    Out (x l) (y' l) (fun _ : Fin n => False) x ∧ Hh x y' l v := by
  have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K'.out h0).mono fun j hj => hj.elim
  obtain ⟨β, s, w, t, ⟨b0, b1⟩, hs, ⟨⟨j, j1, jw⟩, hw⟩, ⟨e1, e2⟩, hβ, hB⟩ := breaks_low C hS hW (I.no_home K C) hT
  obtain ⟨g, g1, -, g2, g3⟩ := I.last K
  have hwg := hw g g1
  have hj := I.fx K j j1
  rw [K.kc] at hB
  have as : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the part near the level
  have side : |(x l).1| < 2 / 5 → w + 3 / 4 < 0 → (y' l).2 = (x l).2 ∧ (y' l).1 = (x l).1 + β * (s / 2 - (x l).1) := fun h1 h3 => by
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
    · exact absurd h h1.ne
    · linarith
    · exact ⟨by rw [e2]; simp, by rw [e1]; simp⟩
    · exact absurd ⟨h1, h3⟩ h
  refine ⟨hO, fun _ hp => ?_⟩
  · by_cases hx : |(x l).1| ≤ 2 / 5
    · have hz2 : |(x l).1| = 2 / 5 → (y' l).2 = (x l).2 := fun h => by
        rcases hB with ⟨-, h'⟩ | ⟨h', -⟩
        · rw [e2, h', mul_zero, add_zero]
        · exact absurd h h'
      have hz : w + 3 / 4 < 0 → (y' l).2 = (x l).2 := fun h => hx.lt_or_eq.elim (fun h' => (side h' h).1) hz2
      rcases I.hh (.inl h0) (.inl hx) with ⟨p1, -⟩ | ⟨-, p2, i, i1, i2, i3⟩ | ⟨p1, -, -⟩
      · exact .inl ⟨p1, by rw [hz (by linarith)]; exact p1⟩
      · exact .inr (.inl ⟨hz (by linarith [hw i i1]), p2, i, i1, i2, by rw [hy i i1]; exact i3⟩)
      · refine .inr (.inr ⟨p1, K'.le.trans p1, fun _ => ?_⟩)
        rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨⟨-, h⟩, -⟩ | ⟨-, rfl⟩⟩⟩
        · exfalso
          refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b' l' hb => ?_, fun q hq => ?_⟩)
          · obtain ⟨rfl, rfl⟩ := C.ld hb
            exact ⟨by rw [offs_mid]; exact h, rfl⟩
          · linarith [(I.fx K q ((foll_iff C.ho C.hn C.hc C.hl).1 hq)).1]
        · have := SevenOddHeld.abs_mix (X := (x l).1) (Y := 0 + s * (2 / 5)) b0 b1
          rw [← e1] at this
          have h5 : |0 + s * (2 / 5)| = 2 / 5 := by rw [zero_add, abs_mul, as, one_mul]; norm_num
          rw [h5] at this
          nlinarith
        · linarith
        · simp only [sub_self, mul_zero, add_zero] at e1
          rw [e1]; exact hx
    · have hz := hp.resolve_left hx
      rw [not_le] at hx
      rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨-, ⟨⟨h, -⟩, -⟩ | ⟨-, rfl⟩⟩⟩
      · linarith
      · have h3 : (y' l).2 = (x l).2 := by rw [e2]; simp
        exact .inr (.inr ⟨by linarith, by linarith, fun h => absurd h (not_le.2 hx)⟩)
      · linarith
      · simp only [sub_self, mul_zero, add_zero] at e1
        rw [e1] at hz; linarith

/-- **The leader looks beside the middle column.** -/
theorem lead_off (L : ElevenLev col x l v) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (hT : Turn col x l ρ (y' l)) :
    ElevenSet col x y' u l v P := by
  obtain ⟨X1, X2⟩ := I.xl
  by_cases hS : Snd col x l
  · obtain ⟨a, al, -, ra⟩ := K.one l
    obtain ⟨hE, q, hq, t, t0, t1, ht⟩ := I.snd_off K C L h0 hS
    obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
    have hab : ∀ p : ℝ × ℝ, v - 1 / 3 ≤ p.2 → y' l = p → Hh x y' l v := fun p hp h _ _ => .inl ⟨r1, by rw [h]; exact hp⟩
    have fin : v - 1 / 3 ≤ (y' l).2 → (y' l).2 ≤ v → (Go x y' l ∨ Hm col x y' l v) → ElevenSet col x y' u l v P := fun h1 h2 h3 =>
      I.steer hy ⟨by linarith, h2⟩ (hab _ h1 rfl) (fun h => absurd h h0) (fun h => by linarith) h3
    have home : ∀ β, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, v) β → ElevenSet col x y' u l v P := fun β b0 b1 h => by
      have e0 : ((0 : ℝ), v) = onWay 0 v (signalFor col x 0 v q) 0 := by unfold onWay; simp
      have h : y' l = onWay 0 v (signalFor col x 0 v q) (t + β * (0 - t)) := by rw [h, e0]; nth_rw 1 [ht]; rw [way_ray]
      have s0 : 0 ≤ t + β * (0 - t) := by nlinarith
      have s1 : t + β * (0 - t) ≤ t := by nlinarith
      obtain ⟨-, q1, q2, -⟩ := C.ray hq s0 (s1.trans t1) h
      exact fin q1 q2 (.inr ⟨q, hq, t, _, s0, s1, t1, ht, h⟩)
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -, -⟩ | K' | ⟨-, hD⟩
    · exfalso
      obtain ⟨g, g1, g4, -, -⟩ := I.last K
      have e1 := (h1 g g1).symm.trans (hE g g1)
      have e3 := (h1 a al).symm.trans (hE a al)
      rw [g4] at e1; rw [ra] at e3; push_cast at e1 e3; linarith
    · have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K'.out h0).mono fun j hj => hj.elim
      obtain ⟨g, g1, -, g2, g3⟩ := I.last K
      have hz : (x l).2 ≤ (y' l).2 := by
        by_contra hlt
        have := K'.dn (by linarith) (not_le.1 hlt) g g1
        linarith
      exact fin (r1.trans hz) (K'.le.trans r2) (.inl (.inl ⟨h0, hO⟩))
    rcases hD with h | ⟨-, ⟨M, hP, h⟩ | ⟨Ξ, hG, β, b0, b1, h⟩⟩
    · exact fin (by rw [h]; exact r1) (by rw [h]; exact r2) (.inl (.inl ⟨h0, by rw [h]; exact Out.self h0⟩))
    · obtain ⟨β, b0, b1, h⟩ := h h0
      have hM : M = v - 1 / 2 := by
        obtain ⟨g, g1, -, g3⟩ := (hP.mono (F' := fun j => j ≠ l ∧ j ≠ a) fun j hj => hj.1).exact C.ho C.hn C.hc C.hl al
        linarith [hE g g1]
      exact home β b0 b1 (by rw [h, hM, sub_add_cancel])
    have hv : Ξ = v := by
      obtain ⟨g, g1, g4, -, -⟩ := I.last K
      have e1 := hE g g1
      have e3 := hE a al
      have d1 := hG g g1
      have d3 := hG a al
      simp only [Gd, row_eq] at d1 d3
      rw [g4] at e1 d1; rw [ra] at e3 d3; push_cast at e1 d1 e3 d3
      rcases d1 with d1 | d1 <;> rcases d3 with d3 | d3 <;> linarith
    subst hv
    rcases h with ⟨h, -⟩ | ⟨-, g, hg, s, s0, p1, h⟩ | ⟨-, h⟩
    · exact absurd h h0
    swap
    · exact home β b0 b1 h
    obtain ⟨c1, c2, -, -, c5⟩ := C.facts (p := signalFor col x 0 Ξ g) (Ξ := Ξ) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
    have e1 : (x l).1 = s * (signalFor col x 0 Ξ g).1 := by rw [p1]; unfold onWay; simp only; ring
    have e2 : (x l).2 = Ξ + s * ((signalFor col x 0 Ξ g).2 - Ξ) := by rw [p1]; rfl
    have s1 : s ≤ 1 := by
      have : rad Ξ (x l) = s ^ 2 * (1 / 9) := by rw [← c1]; unfold rad; rw [e1, e2]; ring
      rw [r0] at this
      nlinarith
    have h : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) (s + β * (1 - s)) := by
      rw [h, p1]; unfold partWay onWay; ext <;> simp only <;> ring
    have u0 : s ≤ s + β * (1 - s) := by nlinarith
    have u1 : s + β * (1 - s) ≤ 1 := by nlinarith
    generalize s + β * (1 - s) = w at h u0 u1
    obtain ⟨-, q1, q2, -⟩ := C.ray hg (s0.le.trans u0) u1 h
    have e4 : (y' l).1 = w * (signalFor col x 0 Ξ g).1 := by rw [h]; unfold onWay; simp only; ring
    have e5 : (y' l).2 = Ξ + w * ((signalFor col x 0 Ξ g).2 - Ξ) := by rw [h]; rfl
    refine fin q1 q2 (.inl (.inl ⟨h0, ?_, fun _ => ⟨?_, by rw [e2, e5]; nlinarith, fun _ _ h => h.elim⟩, fun h' => by linarith⟩))
    · have : 0 < (signalFor col x 0 Ξ g).1 ^ 2 := sq_pos_of_ne_zero fun h' => h0 (by rw [e1, h', mul_zero])
      have := mul_pos (mul_pos s0 (s0.trans_le u0)) this
      rw [e1, e4]; linarith
    · rw [e1, e4, abs_mul, abs_mul, abs_of_pos s0, abs_of_pos (s0.trans_le u0)]
      exact mul_le_mul_of_nonneg_right u0 (abs_nonneg _)
  · have K' : Brk col x l (y' l) := by
      rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K' | ⟨h, -⟩
      · exfalso
        refine I.no_home K C V ⟨fun f hf => h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), fun b' l' hb => ?_, 0, l, C.hl, h0⟩
        obtain ⟨rfl, rfl⟩ := C.ld hb
        rw [offs_mid]
        exact ⟨⟨abs_nonneg _, h2⟩, h3⟩
      · exact K'
      · exact absurd h hS
    obtain ⟨hO, hh⟩ := I.lead_brk K C hW hy h0 hS K' hT
    refine I.steer hy ⟨?_, K'.le.trans X2⟩ hh (fun h => absurd h h0) (fun h => K'.le.trans h) (.inl (.inl ⟨h0, hO⟩))
    have := K'.ge (v - 11 / 4) (fun j hj => (I.fx K j hj).1) (by rw [K.kc]; linarith)
    rw [K.kc] at this; linarith

/-- **The leader looks.** -/
theorem lead_look (L : ElevenLev col x l v) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : ElevenSet col x y' u l v P := by
  by_cases h0 : (x l).1 = 0
  · exact I.lead_mid K C hW hy h0 hT
  · exact I.lead_off K C L hW hy h0 hT

end ElevenSet

end set

section turn

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {u : Fin n → ℝ} {v Ξ M ρ : ℝ} {k : ℕ} {P : Finset (Fin n)}

namespace ElevenSet

variable (I : ElevenSet col x y u l v P) (K : ElevenTeam col u l P) (C : Fix col x y e l)
include I K

/-- A follower gets a new target while the leader is on the middle column. -/
theorem put (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h1 : rr col i = 1 → v - 5 / 2 < (y' i).2 ∧ (y' i).2 ≤ v - 3 / 2) (h2 : rr col i = 2 → v - 11 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ v - 5 / 2)
    (h3 : i ∈ P ∧ rr col i = 1 ∨ ElevenNear col u l i) (h4 : rr col i = 2 → (x i).2 < (y' i).2 → (x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2) : ElevenSet col x y' u l v P := by
  have hl := hy l hi.symm
  refine ⟨I.ab, fun j hj r => ⟨(I.f1 j hj r).1, ?_⟩, fun j hj r => ⟨(I.f2 j hj r).1, ?_⟩, fun j hj hp hb => ?_, I.xl, by rw [hl]; exact I.yl, fun hne hx => ?_, by rw [hl]; exact I.up, fun j hj r hlt => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; exact h1 r
    · rw [hy j h]; exact (I.f1 j hj r).2
  · by_cases h : j = i
    · subst h; exact h2 r
    · rw [hy j h]; exact (I.f2 j hj r).2
  · by_cases h : j = i
    · subst h
      rcases h3 with ⟨a1, a2⟩ | h3
      · rcases hp with hp | hp
        · exact absurd a1 hp
        · omega
      · exact absurd h3 hb
    · rw [hy j h]; exact I.dn j hj hp hb
  · rw [hl] at hne hx ⊢
    refine (I.hh hne hx).imp_right (Or.imp_left fun ⟨p1, p2, j, j1, j2, j3⟩ => ⟨p1, p2, ?_⟩)
    by_cases h : j = i
    · subst h
      rcases K.num j with ⟨r, -⟩ | ⟨r, -⟩
      · obtain ⟨g, g1, g3⟩ := K.two
        have g2 : g ≠ j := fun h' => by rw [h', r] at g3; omega
        have a1 := (I.f1 j j1 r).1.1
        have a2 := I.f2 g g1 g3
        exact ⟨g, g1, by linarith [a2.1.2], by rw [hy g g2]; linarith [a2.2.2]⟩
      · refine ⟨j, j1, j2, ?_⟩
        by_contra hge
        have := (h4 r (by linarith [not_lt.1 hge])).1
        linarith
    · exact ⟨j, j1, j2, by rw [hy j h]; exact j3⟩
  · rw [hl]
    by_cases h : j = i
    · subst h; exact h4 r hlt
    · rw [hy j h] at hlt; exact I.rs j hj r hlt
  · have h5 := I.ld
    unfold Go Hm at h5 ⊢
    rw [hl]; exact h5

include C

/-- **A follower looks.**  It stays; or it is called for a wrong rank and the leader has left for ever; or a follower of the first rank goes up; or one of the last rank signals, downwards, and if it was not on its row then all
followers of the first rank are; or one of the last rank goes up, and all followers of the first rank are on their rows.  In the last three cases the leader is on the middle column, and a follower of the first rank goes up only if
all of the last rank are on their row. -/
theorem foll (L : ElevenLev col x l v) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x i ρ (y' i)) :
    y' = y ∨ (∃ p q, StopGone col x y' l v i p q) ∨ (ElevenSet col x y' u l v P ∧ ((x l).1 = 0 ∧ (rr col i = 1 → ∀ j, j ≠ l → rr col j = 2 → (x j).2 = v - 5 / 2)) ∧
      ((rr col i = 1 ∧ (x i).2 < (y' i).2 ∧ ((y' i).2 ∈ SevenOddShort.ends v ∨ ρ ≤ (y' i).2 - (x i).2)) ∨
        (rr col i = 2 ∧ (y' i).2 < (x i).2 ∧ ((∃ a, a ≠ l ∧ rr col a = 1 ∧ (x a).2 ≠ v - 3 / 2) → (x i).2 = v - 5 / 2)) ∨
        (rr col i = 2 ∧ ∀ a, a ≠ l → rr col a = 1 → (x a).2 = v - 3 / 2))) := by
  by_cases hz : y' i = x i
  · refine .inl (funext fun j => ?_)
    by_cases hj : j = i
    · rw [hj, hz, hyi]
    · exact hy j hj
  have hL : Look col x i (y' i) := look_of hT
  have two : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 → (k = 1 ∧ ((k : ℕ) : ℝ) = 1) ∨ (k = 2 ∧ ((k : ℕ) : ℝ) = 2) := fun {k} k1 k2 => by
    have : k = 1 ∨ k = 2 := by omega
    rcases this with h | h
    · exact .inl ⟨h, by rw [h]; norm_num⟩
    · exact .inr ⟨h, by rw [h]; norm_num⟩
  right
  by_cases h0 : (x l).1 = 0
  · right
    obtain ⟨-, M, k, k1, k2, hP, ⟨o1, o2⟩, hc, hd⟩ := (goal C hi hW hT hz).resolve_right fun h => h.1 h0
    obtain rfl := I.pin K C hi hP
    obtain ⟨M, k', hs⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    obtain rfl := I.pin K C hi hs.pat
    have hz2 : (y' i).2 ≠ (x i).2 := fun h => hz (Prod.ext hs.side h)
    obtain ⟨M, k'', q1, q2, q3, hP', hup, -⟩ := last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz2
    obtain rfl := I.pin K C hi hP'
    have p1 := hs.k1
    have p2 := hs.k2
    obtain ⟨p3, p4⟩ := hs.own
    obtain ⟨z1, z2⟩ := hs.new
    rw [K.k2] at k2 p2 q2
    rcases K.num i with ⟨r, -⟩ | ⟨r, -⟩
    · obtain ⟨a1, a2⟩ := (I.f1 i hi r).1
      have e1 : k = 1 := by rcases two k1 k2 with ⟨h, -⟩ | ⟨-, h⟩; exacts [h, by rw [h] at o2; linarith]
      have e2 : k' = 1 := by rcases two p1 p2 with ⟨h, -⟩ | ⟨-, h⟩; exacts [h, by rw [h] at p4; linarith]
      have e3 : k'' = 1 := by rcases two q1 q2 with ⟨h, -⟩ | ⟨-, h⟩; exacts [h, by have := q3.2; rw [h] at this; linarith]
      rw [e1] at hd; rw [e2] at z1 z2; push_cast at hd z1 z2
      have hlt : (x i).2 < (y' i).2 := by
        rcases lt_or_gt_of_ne hz2 with h | h
        · have := (hs.down h).1; rw [e2, K.rl] at this; omega
        · exact h
      have hr := (hup hlt).1
      rw [e3] at hr; push_cast at hr
      have hP : i ∈ P := by
        by_contra hP
        have := (I.dn i hi (.inl hP) fun h => by have := h.1; omega).2
        rw [r] at this; push_cast at this; linarith
      refine ⟨I.put K hi hy (fun _ => ⟨by linarith, by linarith⟩) (fun h => by omega) (.inl ⟨hP, r⟩) (fun h => by omega), ⟨h0, fun _ j j1 j2 => by_contra fun hne => ?_⟩, .inl ⟨r, hlt, ?_⟩⟩
      · have := hc (by rw [e1]; push_cast; intro h; linarith) j j1 (fun h' => by rw [h', r] at j2; omega) (by rw [j2]; push_cast; intro h'; exact hne (by linarith))
        omega
      unfold SevenOddShort.ends
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hd with h | h | h
      · exact .inl (.inl (by linarith))
      · exact .inl (.inr (.inl (by linarith)))
      · exact .inr ((sq_le_sq₀ hρ.le (by linarith)).1 h)
    · obtain ⟨a1, a2⟩ := (I.f2 i hi r).1
      have e1 : k = 2 := by rcases two k1 k2 with ⟨-, h⟩ | ⟨h, -⟩; exacts [by rw [h] at o1; linarith, h]
      have e2 : k' = 2 := by rcases two p1 p2 with ⟨-, h⟩ | ⟨h, -⟩; exacts [by rw [h] at p3; linarith, h]
      have e3 : k'' = 2 := by rcases two q1 q2 with ⟨-, h⟩ | ⟨h, -⟩; exacts [by have := q3.1; rw [h] at this; linarith, h]
      rw [e2] at z1 z2; push_cast at z1 z2
      have off : (x i).2 ≠ v - 5 / 2 → ∀ a, a ≠ l → rr col a = 1 → (x a).2 = v - 3 / 2 := fun h a al ra => by
        by_contra hne
        have := hc (by rw [e1]; push_cast; intro h'; exact h (by linarith)) a al (fun h' => by rw [h', r] at ra; omega) (by rw [ra]; push_cast; intro h'; exact hne (by linarith))
        omega
      rcases lt_or_gt_of_ne hz2 with h | h
      · obtain ⟨-, d2, -⟩ := hs.down h
        have hN : ElevenNear col u l i := ⟨r, fun j j1 j2 => by
          by_cases hj : j = i
          · rw [hj]
          · rw [← I.ab i hi, ← I.ab j j1]; exact d2 j j1 hj (by rw [j2, e2])⟩
        exact ⟨I.put K hi hy (fun h => by omega) (fun _ => ⟨by linarith, by linarith⟩) (.inr hN) (fun _ h' => absurd h' (not_lt.2 h.le)), ⟨h0, fun h => by omega⟩,
          .inr (.inl ⟨r, h, fun ⟨a, b1, b2, b3⟩ => by_contra fun h' => b3 (off h' a b1 b2)⟩)⟩
      · obtain ⟨g1, g2⟩ := hup h
        have g3 := g2 (by rw [e3, K.rl])
        rw [e3] at g1 g3; push_cast at g1 g3
        have hN : ElevenNear col u l i := by
          by_contra hN
          have := (I.dn i hi (.inr r) hN).2
          rw [r] at this; push_cast at this; linarith
        exact ⟨I.put K hi hy (fun h => by omega) (fun _ => ⟨by linarith, by linarith⟩) (.inr hN) (fun _ _ => ⟨by linarith, (I.up h0).elim (fun h => by linarith) fun h => by linarith⟩), ⟨h0, fun h => by omega⟩,
          .inr (.inr ⟨r, off (by linarith)⟩)⟩
  -- a call
  left
  obtain ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts hi k1 k2 k3
  obtain rfl := L h0 hi c3.le c2 (by linarith) hG
  have hlt : (y' i).2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
  have hr : k ≠ rr col i := fun h => by
    have h2 : row Ξ k = rowOf col Ξ i := by rw [h]; rfl
    have h3 := (I.fx K i hi).2
    rw [h2, row_eq] at z2; linarith
  have hk : (k : ℝ) ≤ 2 := by rw [← K.kc]; exact_mod_cast k2
  obtain ⟨p, p1, p2, p3, p4, -⟩ := K.free i i
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := K.free i p
  have hyl := hy l hi.symm
  have near : Ξ - 1 / 3 ≤ (y l).2 := by
    rcases I.hh (.inl h0) (.inl (by linarith)) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [h]; exact c3.le
    · linarith
  have hO : Out (x l) (y l) (fun _ : Fin n => False) x := by
    rcases I.ld with (⟨-, o⟩ | ⟨h, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩
    · exact o
    · exact absurd h h0
    · exfalso
      have hr' := (C.ray hq (t0.trans t1) t2 p1).1
      have ht : t = 1 := by rw [c1] at hr'; nlinarith
      have p1 : x l = signalFor col x 0 Ξ q := by rw [p1, ht, onWay_one]
      obtain ⟨h5, h6⟩ := C.dec hq hi (rk_pos (mem_palette col q)) (rk_le _ _) k1 k2 p1 k3
      rw [h5] at h6; exact hr h6.symm
  have bd : ∀ j, j ≠ l → (Ξ - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ Ξ) ∧ Ξ - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ Ξ := fun j hj => by
    have a1 := I.fx K j hj
    have a2 := I.fy K j hj
    have := rr_one col j
    exact ⟨⟨a1.1, by linarith [a1.2]⟩, a2.1, by linarith [a2.2]⟩
  have hb : StopBnd x y' l Ξ := StopBnd.put ⟨fun j hj => (bd j hj).1, fun j hj => (bd j hj).2, I.xl, I.yl, hO.side.le, fun _ => .inl ⟨by linarith, by linarith⟩⟩ hi hy
    ⟨by unfold row at z2; linarith, z3.trans r2⟩
  have dn : ∀ p, p ≠ l → p ∉ P → ¬ ElevenNear col u l p → p ≠ i → Dn col x y' Ξ p := fun p p1 p2 p3 p4 => by
    obtain ⟨h1, h2⟩ := I.dn p p1 (.inl p2) p3
    exact ⟨by rw [hy p p4]; exact h1, by rw [row_eq]; exact h2⟩
  exact ⟨p, q, hb, hi, p1, q1, p4, q4, Ne.symm q5, dn p p1 p2 p3 p4, dn q q1 q2 q3 q4, fun _ => ⟨c3.le, by rw [hyl]; exact near⟩, h0, by rw [hyl]; exact hO, c1.ge, fun _ => ⟨k, k1, k2, k3, fun _ => hr⟩⟩

end ElevenSet

end turn

section lastrank

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a g : Fin n} {u : Fin n → ℝ} {v V : ℝ} {P : Finset (Fin n)}

/-- **At most two followers are nearest ones of the last rank.** -/
theorem eleven_near (C : Fix col x y e l) : ∃ h h', ∀ j, j ≠ l → ElevenNear col (fun j => (x j).1) l j → j = h ∨ j = h' := by
  by_cases h1 : ∃ h, h ≠ l ∧ ElevenNear col (fun j => (x j).1) l h
  swap
  · exact ⟨l, l, fun j j1 j2 => absurd ⟨j, j1, j2⟩ h1⟩
  obtain ⟨h, hl, hh⟩ := h1
  by_cases h2 : ∃ h', h' ≠ l ∧ h' ≠ h ∧ ElevenNear col (fun j => (x j).1) l h'
  swap
  · exact ⟨h, h, fun j j1 j2 => .inl (by_contra fun h3 => h2 ⟨j, j1, h3, j2⟩)⟩
  obtain ⟨h', hl', hne, hh'⟩ := h2
  have eq : ∀ {a b}, a ≠ l → b ≠ l → ElevenNear col (fun j => (x j).1) l a → ElevenNear col (fun j => (x j).1) l b → |(x a).1| = |(x b).1| := fun a1 b1 a2 b2 =>
    le_antisymm (a2.2 _ b1 b2.1) (b2.2 _ a1 a2.1)
  refine ⟨h, h', fun j j1 j2 => ?_⟩
  by_contra hc
  push Not at hc
  exact SevenOddSink.three_far C hl hl' j1 (Ne.symm hne) (Ne.symm hc.1) (Ne.symm hc.2) (eq hl hl' hh hh') (eq hl j1 hh j2)

/-- **The team of `ElevenSet`**: the leader has the last rank. -/
theorem eleven_team (C : Fix col x y e l) (c2 : (palette col).card = 2) (h7 : ElevenFree l P) (rl : rr col l = 2) :
    ElevenTeam col (fun j => (x j).1) l P := by
  refine ⟨c2, rl, fun i => ?_, ?_, fun i b => ?_⟩
  · obtain ⟨a, a1, a2⟩ := stop_first C c2
    by_cases h : a = i
    · obtain ⟨b, b1, b2⟩ := C.tw a
      have rb : rr col b = 1 := by rw [← a2]; unfold rr; rw [b2]
      exact ⟨b, fun h' => by rw [h', rl] at rb; omega, fun h' => b1 (h'.trans h.symm), rb⟩
    · exact ⟨a, a1, h, a2⟩
  · obtain ⟨h, h1, h2⟩ := C.tw l
    exact ⟨h, h1, by rw [← rl]; unfold rr; rw [h2]⟩
  · obtain ⟨h, h', H⟩ := eleven_near C
    obtain ⟨p, p1, p2, p3⟩ := h7.free {h, h', i, b} Finset.card_le_four
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at p2
    exact ⟨p, p1, p3, fun hN => (H p p1 hN).elim p2.1 p2.2.1, p2.2.2.1, p2.2.2.2⟩

/-- Two followers of the colour of the leader, which has the last rank. -/
theorem eleven_pair (rl : rr col l = 2) (hm : ∃ a b, a ≠ b ∧ a ≠ l ∧ b ≠ l ∧ col a = col l ∧ col b = col l) : ElevenPair col l := fun i => by
  obtain ⟨a, b, ab, a1, b1, a2, b2⟩ := hm
  have r : ∀ {j}, col j = col l → rr col j = 2 := fun h => by rw [← rl]; unfold rr; rw [h]
  by_cases h : a = i
  · exact ⟨b, b1, fun h' => ab (h.trans h'.symm), r b2⟩
  · exact ⟨a, a1, h, r a2⟩

/-- **From `ElevenLow` with the leader on the middle column.** -/
theorem ElevenLow.set (S : ElevenLow col x y l V P) (h0 : (x l).1 = 0) : ElevenSet col x y (fun j => (x j).1) l V P := by
  obtain ⟨m1, -⟩ := S.ld.md h0
  have ly := (S.ld.dp (by rw [h0, abs_zero]; norm_num)).2
  have two : ∀ j, j ≠ l → rr col j = 2 → Dn col x y V j := fun j j1 r => (S.ot j j1).resolve_right fun h => by have := h.2.1; omega
  refine ⟨fun _ _ => rfl, fun j j1 r => ?_, fun j j1 r => ?_, fun j j1 hp _ => ?_, S.b.xl, S.b.yl, fun _ _ => .inl ⟨by linarith, ly⟩, fun _ => .inl (by rw [m1]; exact S.b.yl.2),
    fun j j1 r h => ?_, .inl (.inr ⟨h0, .inr (by rw [m1]; exact S.b.yl.2)⟩)⟩
  · have h1 := S.st j j1 r
    obtain ⟨h2, h3⟩ := S.le j1
    rw [row_eq, r] at h2; push_cast at h2
    exact ⟨⟨by linarith, by linarith⟩, h1, by linarith⟩
  · obtain ⟨d1, d2⟩ := two j j1 r
    rw [row_eq, r] at d2; push_cast at d2
    rw [d1]; constructor <;> constructor <;> linarith
  · have : Dn col x y V j := by
      rcases hp with hp | hp
      · exact (S.ot j j1).resolve_right fun h => hp h.1
      · exact two j j1 hp
    exact ⟨this.1, by have := this.2; rwa [row_eq] at this⟩
  · rw [(two j j1 r).1] at h; exact absurd h (lt_irrefl _)

end lastrank

section lastrun

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i a : Fin w.1.n} {s t T : ℕ} {P : Finset (Fin w.1.n)} {u : Fin w.1.n → ℝ}

/-- **A state `ElevenSet` of a run that is not over soon** is not at rest and no complete break. -/
theorem eleven_set_goes (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (K : ElevenTeam w.1.col u l P) (h1 : s ≤ t) (h2 : t ≤ T)
    (S : ElevenSet w.1.col (plc r α c t) (tgt r α c t) u l V P) : tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := by
  have hα := (G.stay s le_rfl).1
  have hN : NearRow r α (V * α) t := SevenOddEnter.near_of_close (c := c) hα fun i => by
    change |(plc r α c t i).2 - V| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - V| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    rw [K.kc]
    have key : ∀ {z : ℝ}, V - 35 / 4 ≤ z → z ≤ V → |z - V| ≤ 3 * 2 + 3 := fun h1 h3 => abs_le.2 ⟨by linarith, by linarith⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key S.xl.1 S.xl.2, key S.yl.1 S.yl.2⟩
    · have := rr_one w.1.col i
      exact ⟨key (by linarith [(S.fx K i hi).1]) (by linarith [(S.fx K i hi).2]), key (by linarith [(S.fy K i hi).1]) (by linarith [(S.fy K i hi).2])⟩
  exact ⟨fun h => hno _ ⟨t, h1, h2, .inr (SevenOddEnter.rests_of_units (c := c) G.odd hα h), hN⟩,
    fun h => hno _ ⟨t, h1, h2, .inl (.inr (.inl (S.settled K (G.fix h1) h))), hN⟩⟩

/-- **When all followers of the first rank rest on their rows**, `ElevenSet` is the state `SevenOddMate.St0` for any one of them, and the run ends (`SevenOddShort.done`). -/
theorem eleven_set_done (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (K : ElevenTeam w.1.col u l P) (hp : ElevenPair w.1.col l) (h7 : 7 ≤ w.1.n)
    (S : ElevenSet w.1.col (plc r α c s) (tgt r α c s) u l V P) (hR : ∀ a, a ≠ l → rr w.1.col a = 1 → tgt r α c s a = plc r α c s a ∧ (plc r α c s a).2 = V - 3 / 2)
    (hE : r.EpochsBetween (4 * (w.1.n * SevenOddShort.cap (δ / α) + 1)) s T) : False := by
  have C := G.fix le_rfl
  obtain ⟨a, a1, -, ra⟩ := K.one l
  obtain ⟨f, f1, -, rf⟩ := hp l
  obtain ⟨g, g1, g2, rg⟩ := hp f
  have K' := SevenOddMate.crew_seven C h7 K.k2 a1 ra K.rl f1 g1 (Ne.symm g2) rf rg
  have S0 : St0 w.1.col (plc r α c s) (tgt r α c s) (fun j => (plc r α c s j).1) l V a a := by
    refine ⟨fun _ _ => rfl, fun j hj _ => ?_, S.fx K, S.fy K, S.xl, S.yl, S.hh, S.up, fun j j1 h => ?_, .inl ⟨rfl, S.ld⟩⟩
    · obtain ⟨j1, -, h⟩ := hj
      rcases K.num j with ⟨h', r⟩ | ⟨h', -⟩
      · obtain ⟨b1, b2⟩ := hR j j1 h'
        exact ⟨b1, by rw [r]; linarith⟩
      · obtain ⟨i, i1, i2, i3⟩ := h.resolve_left fun h => by omega
        refine S.dn j j1 (.inr h') fun hN => absurd (hN.2 i i1 i2) (not_le.2 ?_)
        rw [← S.ab i i1, ← S.ab j j1]; exact i3
    · rcases K.num j with ⟨h', -⟩ | ⟨h', -⟩
      · rw [(hR j j1 h').1] at h; exact absurd h (lt_irrefl _)
      · exact .inl (S.rs j j1 h' h)
  refine SevenOddShort.done G K'.toCrew0 (fun q q1 q2 ⟨b, S'⟩ => ?_) S0 (by rw [(hR a a1 ra).1]) hE
  have := SevenOddMate.st0_goes G K'.toCrew0 ⟨le_rfl, by linarith⟩ le_rfl (hno _) q1 q2 S'
  exact ⟨this.1, this.2, fun b S => S.lev K'⟩

/-- **From `ElevenSet` the run ends** within `1 + 6 (n cap + 1)` epochs, if some condition `J` that goes on with the state fixes the level of the views (`hL`), and if the run ends once all followers of the first rank rest on their rows (`hd`). -/
theorem eleven_set_end_of {J : ℕ → Prop} (hL : ∀ t, s ≤ t → t ≤ T → ElevenSet w.1.col (plc r α c t) (tgt r α c t) u l V P → J t → ElevenLev w.1.col (plc r α c t) l V) (hJ0 : J s)
    (hJ : ∀ t, s ≤ t → t < T → ElevenSet w.1.col (plc r α c t) (tgt r α c t) u l V P → ElevenSet w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) u l V P → J t → J (t + 1))
    (hd : ∀ t, s ≤ t → t ≤ T → ElevenSet w.1.col (plc r α c t) (tgt r α c t) u l V P → J t → (∀ a, a ≠ l → rr w.1.col a = 1 → tgt r α c t a = plc r α c t a ∧ (plc r α c t a).2 = V - 3 / 2) →
      ¬ r.EpochsBetween (4 * (w.1.n * SevenOddShort.cap (δ / α) + 1)) t T)
    (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (K : ElevenTeam w.1.col u l P) (h7 : 7 ≤ w.1.n)
    (S : ElevenSet w.1.col (plc r α c s) (tgt r α c s) u l V P) (hE : r.EpochsBetween (1 + (2 * (w.1.n * SevenOddShort.cap (δ / α) + 1) + 4 * (w.1.n * SevenOddShort.cap (δ / α) + 1))) s T) : False := by
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 hE
  obtain ⟨u2, e2, e3⟩ := epochs_add _ hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have c5 : 5 ≤ 4 * (w.1.n * SevenOddShort.cap (δ / α) + 1) := by
    have h1 : 1 ≤ SevenOddShort.cap (δ / α) := by unfold SevenOddShort.cap; omega
    have := Nat.mul_le_mul h7 h1
    omega
  -- one event
  have nx : ∀ t, s ≤ t → t < u2 → ElevenSet w.1.col (plc r α c t) (tgt r α c t) u l V P ∧ J t → ElevenSet w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) u l V P ∧
      ∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨ (plc r α c (t + 1) = plc r α c t ∧ tgt r α c t i = plc r α c t i ∧
        ((rr w.1.col i = 1 ∧ (plc r α c t i).2 < (tgt r α c (t + 1) i).2 ∧ ((tgt r α c (t + 1) i).2 ∈ SevenOddShort.ends V ∨ δ / α ≤ (tgt r α c (t + 1) i).2 - (plc r α c t i).2)) ∨
        (rr w.1.col i = 2 ∧ (tgt r α c (t + 1) i).2 < (plc r α c t i).2 ∧ ((∃ a, a ≠ l ∧ rr w.1.col a = 1 ∧ (plc r α c t a).2 ≠ V - 3 / 2) → (plc r α c t i).2 = V - 5 / 2)) ∨
        (rr w.1.col i = 2 ∧ ∀ a, a ≠ l → rr w.1.col a = 1 → (plc r α c t a).2 = V - 3 / 2))) := fun t t1 t2 ⟨S, j⟩ => by
    have C := G.fix t1
    have L := hL t t1 (by omega) S j
    have C' := G.fix (t := t + 1) (by omega)
    have hW := (eleven_set_goes hno G K t1 (by omega) S).2
    rcases event G.pos G.adm G.n5 G.two (G.stay t t1) with ⟨g1, g3⟩ | ⟨i, g1, g3, g4, hT⟩
    · rw [g1] at C' ⊢
      exact ⟨S.move C g3 C', fun _ _ => .inl rfl⟩
    rw [g3]
    by_cases hi : i = l
    · subst hi
      exact ⟨S.lead_look K C L hW g4 hT, fun j hj => .inl (g4 j hj)⟩
    rcases S.foll K C L hW hi g1 g4 hρ hT with h | ⟨p, q, X⟩ | ⟨S', -, h⟩
    · rw [h]; exact ⟨S, fun _ _ => .inl rfl⟩
    · exfalso
      refine stop_gone_end (s := t + 1) (T := T) (not_soon (hno _) (by omega)) (later G (by omega)) K.k2 (v := V) ⟨le_rfl, by linarith⟩ (by rw [g3]; exact X) ?_
      exact epochs_fewer (epochs_earlier (by omega) e3) c5
    · refine ⟨S', fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji; exact .inr ⟨rfl, g1, h⟩
      · exact .inl (g4 j hji)
  have at' := persist (T := u2) (P := fun t => ElevenSet w.1.col (plc r α c t) (tgt r α c t) u l V P ∧ J t) ⟨S, hJ0⟩ fun t h1 h2 S =>
    ⟨(nx t h1 h2 S).1, hJ t h1 (by omega) S.1 (nx t h1 h2 S).1 S.2⟩
  have at_ := fun t h1 h2 => (at' t h1 h2).1
  -- after one epoch no follower of the first rank goes down
  have R : ∀ a, a ≠ l → rr w.1.col a = 1 → ∀ t, u1 ≤ t → t ≤ u2 → (plc r α c t a).2 ≤ (tgt r α c t a).2 := fun a a1 ra t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := looks_in e1 a
    refine persist (p := p) (T := u2) (P := fun t => (plc r α c t a).2 ≤ (tgt r α c t a).2) (by rw [idle_at G p1 p3]) (fun t h1 h2 h => ?_) t (by omega) t2
    rcases (nx t (by omega) h2 (at' t (by omega) h2.le)).2 a a1 with h' | ⟨h', -, h'' | ⟨h'', -⟩ | ⟨h'', -⟩⟩
    · rw [h']
      rcases event G.pos G.adm G.n5 G.two (G.stay t (by omega)) with ⟨-, g⟩ | ⟨-, -, g, -⟩
      · exact g.le h le_rfl
      · rw [g]; exact h
    · rw [h']; exact h''.2.1.le
    · omega
    · omega
  by_cases hx : ∃ t, u1 ≤ t ∧ t ≤ u2 ∧ ∀ a, a ≠ l → rr w.1.col a = 1 → (plc r α c t a).2 = V - 3 / 2
  · obtain ⟨t, t1, t2, h⟩ := hx
    refine hd t (by omega) (by omega) (at_ t (by omega) t2) (at' t (by omega) t2).2 (fun a a1 ra => ⟨?_, h a a1 ra⟩) (epochs_earlier t2 e3)
    have h1 := R a a1 ra t t1 t2
    have h2 := ((at_ t (by omega) t2).f1 a a1 ra).2.2
    exact Prod.ext ((G.fix (t := t) (by omega)).yx a1) (le_antisymm (by rw [h a a1 ra]; exact h2) h1)
  push Not at hx
  have G' : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) u1 u2 := by
    have G1 := later G (s := s) l1
    exact ⟨G1.pos, G1.adm, G1.n5, G1.odd, G1.two, G1.stay, G1.lead, G1.crew, fun t t1 t2 B => G1.goes t t1 (t2.trans l3) B⟩
  refine SevenOddShort.count G' (fun t t1 t2 => (eleven_set_goes hno G K (by omega) (by omega) (at_ t (by omega) t2)).1)
    (fun i p => if rr w.1.col i = 1 then SevenOddShort.upc (δ / α) V p else if p = V - 5 / 2 then 1 else 0) (fun t t1 t2 i hi => ?_) (w.1.n * SevenOddShort.cap (δ / α)) u1 le_rfl ?_ e2
  · obtain ⟨S', h⟩ := nx t (by omega) t2 (at' t (by omega) t2.le)
    obtain ⟨b, b1, b2, b3⟩ := hx t t1 t2.le
    refine (h i hi).imp_right fun ⟨_, g1, h⟩ => ?_
    rw [g1]
    rcases h with ⟨r1, h1, h2⟩ | ⟨r2, h1, h2⟩ | ⟨-, h⟩
    · simp only [r1, ite_true]
      exact SevenOddShort.upc_lt hρ (S'.f1 i hi r1).2.2 h1 h2
    · have h3 := h2 ⟨b, b1, b2, b3⟩
      have hne : ¬ rr w.1.col i = 1 := by omega
      simp only [ite_eq_right hne, ite_eq_left h3, ite_eq_right (show ¬ (tgt r α c (t + 1) i).2 = V - 5 / 2 from fun h => by linarith)]
      exact one_pos
    · exact absurd (h b b1 b2) b3
  · have S1 := at_ u1 l1 l2
    have h : ∀ i ∈ (Finset.univ : Finset (Fin w.1.n)), (if i = l then 0 else if rr w.1.col i = 1 then SevenOddShort.upc (δ / α) V (tgt r α c u1 i).2 else if (tgt r α c u1 i).2 = V - 5 / 2 then 1 else 0) ≤ SevenOddShort.cap (δ / α) := fun i _ => by
      by_cases hi : i = l
      · rw [ite_eq_left hi]; exact Nat.zero_le _
      rw [ite_eq_right hi]
      by_cases r1 : rr w.1.col i = 1
      · rw [ite_eq_left r1]; exact SevenOddShort.upc_le hρ (S1.fy K i hi).1
      · rw [ite_eq_right r1]
        have : 1 ≤ SevenOddShort.cap (δ / α) := by unfold SevenOddShort.cap; omega
        split_ifs <;> omega
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **From `ElevenSet` the run ends** within `1 + 6 (n cap + 1)` epochs, if two followers have the last rank. -/
theorem eleven_set_end (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (K : ElevenTeam w.1.col u l P) (hp : ElevenPair w.1.col l) (h7 : 7 ≤ w.1.n)
    (S : ElevenSet w.1.col (plc r α c s) (tgt r α c s) u l V P) (hE : r.EpochsBetween (1 + (2 * (w.1.n * SevenOddShort.cap (δ / α) + 1) + 4 * (w.1.n * SevenOddShort.cap (δ / α) + 1))) s T) : False :=
  eleven_set_end_of (J := fun _ => True) (fun _ _ _ S _ => S.lev_pair K hp) trivial (fun _ _ _ _ _ _ => trivial)
    (fun _ t1 _ S _ hR hE => eleven_set_done (fun Y => not_soon (hno Y) t1) (later G t1) K hp h7 S hR hE) hno G K h7 S hE

end lastrun

/-! ## The end of a run -/

section final

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i a : Fin w.1.n} {s t t₀ t₁ T : ℕ} {P : Finset (Fin w.1.n)}

/-- The team has at least two followers with the colour of the leader. -/
def ElevenMates (w : SepWorld) (l : Fin w.1.n) : Prop := ∃ a b, a ≠ b ∧ a ≠ l ∧ b ≠ l ∧ w.1.col a = w.1.col l ∧ w.1.col b = w.1.col l

/-- **Nobody above its row**: the run ends, if it does for a leader of the last rank from `ElevenLow` with the leader on the middle column (`hX`). -/
theorem eleven_low_end_of (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (h7 : ElevenFree l P) (c2 : (palette w.1.col).card = 2)
    (hX : ∀ t, s ≤ t → rr w.1.col l = 2 → ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P → (plc r α c t l).1 = 0 →
      ¬ r.EpochsBetween (1 + (2 * (w.1.n * SevenOddShort.cap (δ / α) + 1) + 4 * (w.1.n * SevenOddShort.cap (δ / α) + 1))) t T)
    (S : ElevenLow w.1.col (plc r α c s) (tgt r α c s) l V P) (hE : r.EpochsBetween (2 + SevenOddEqual.time w.1.n (δ / α)) s T) : False := by
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have ht := SevenOddEqual.time_mono w.1.n hρ
  unfold SevenOddShort.time at ht
  have h5 : 5 ≤ SevenOddEqual.time w.1.n (δ / α) := by unfold SevenOddEqual.time; omega
  obtain ⟨t, t1, S, h0, hE⟩ := eleven_low_mid hno G h7 c2 S h5 hE
  rcases SevenOddFresh.two_or c2 l with rl | rl
  · have hE' := epochs_fewer (a' := 8 + 6 * (w.1.n * SevenOddShort.cap (δ / α) + 1)) hE (by
      have h1 : SevenOddShort.cap (δ / α) ≤ SevenOddEqual.top (δ / α) := Nat.add_le_add_right (Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hρ.le)) 4
      have := Nat.mul_le_mul_left w.1.n h1
      unfold SevenOddEqual.time SevenOddEqual.Nn
      omega)
    exact not_soon (hno _) t1 (SevenOddLeft.mates G.pos G.adm G.odd G.n5 G.two (G.stay t t1).framed (G.fix t1).hl (S.mates c2 rl h0) hE')
  · refine hX t t1 rl S h0 (epochs_fewer hE ?_)
    have h1 : SevenOddShort.cap (δ / α) ≤ SevenOddEqual.top (δ / α) := Nat.add_le_add_right (Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hρ.le)) 4
    have := Nat.mul_le_mul_left w.1.n h1
    unfold SevenOddEqual.time SevenOddEqual.Nn
    omega

/-- **Nobody above its row**: the run ends. -/
theorem eleven_low_end (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (h7 : ElevenFree l P) (c2 : (palette w.1.col).card = 2) (hm : rr w.1.col l = 2 → ElevenMates w l)
    (S : ElevenLow w.1.col (plc r α c s) (tgt r α c s) l V P) (hE : r.EpochsBetween (2 + SevenOddEqual.time w.1.n (δ / α)) s T) : False :=
  eleven_low_end_of hno G h7 c2 (fun _ t1 rl S h0 => eleven_set_end (fun Y => not_soon (hno Y) t1) (later G t1) (eleven_team (G.fix t1) c2 h7 rl) (eleven_pair rl (hm rl)) h7.n7 (S.set h0)) S hE

/-- **From a state of `eleven_final_of` to the end**, if the run ends from every later state `ElevenLow` (`hlow`). -/
theorem eleven_ends_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hF : ElevenFree l P)
    (key : ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P ∨ ElevenUp w.1.col (plc r α c t) (tgt r α c t) l i V P ∨ SevenOddHeld.In w.1.col (plc r α c t) (tgt r α c t) l V (fun j => j ≠ l))
    (hlow : ∀ (e' : Fin w.1.n ≃ Fin w.1.n) (t' : ℕ), t ≤ t' → (∀ Y, ¬ Soon r α c Y t' T) → SevenOddHeld.Going r α c V e' l (fun j => j ≠ l) t' T → ElevenLow w.1.col (plc r α c t') (tgt r α c t') l V P →
      ¬ r.EpochsBetween (2 + SevenOddEqual.time w.1.n (δ / α)) t' T)
    (hE : r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) t T) : ∃ Y, Soon r α c Y t T := by
  by_contra hN
  push Not at hN
  obtain ⟨e', G⟩ := SevenOddLeft.going_of hδ hr ho hn h2 hFr C.hl (SevenOddPending.crew_all hn h2 w.2.2.2 l) (hN (V * α))
  rcases key with X | U | X
  · exact hlow e' t le_rfl hN G X (epochs_fewer hE (by omega))
  · refine eleven_up_end hN G hF c2 U (fun t' t1 X hE' => ?_) hE
    rcases X with X | ⟨g, p, q, X⟩
    · exact hlow e' t' t1 (fun Y => not_soon (hN Y) t1) (later G t1) X hE'
    · exact stop_gone_end (not_soon (hN _) t1) (later G t1) c2 (v := V) ⟨le_rfl, by linarith⟩ X (epochs_fewer hE' (by unfold SevenOddEqual.time; omega))
  · exact hN (V * α) (SevenOddLeft.calm hδ hr ho hn h2 hFr C.hl (SevenOddPending.crew_all hn h2 w.2.2.2 l) X (epochs_fewer hE (by omega)))

/-- **From the first `LastPhase` under `StopTwo` to the end**, if the run ends from every later state `ElevenLow` (`hlow`). -/
theorem eleven_two_ends {q : Fin w.1.n} {k : ℕ} {M : ℝ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hF : ElevenFree l P)
    (T2 : StopTwo w.1.col (tgt r α c t) l i ρ) (I : StopAcc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k) (S : Sid w.1.col (plc r α c t) (tgt r α c t) l ρ) (D : Md (plc r α c t) (tgt r α c t) l ρ V P)
    (W : ElevenStrict w.1.col (plc r α c t) (tgt r α c t) l V q) (h0 : (plc r α c t l).1 = 0) (hP : Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) M)
    (hlow : ∀ (e' : Fin w.1.n ≃ Fin w.1.n) (t' : ℕ), t ≤ t' → (∀ Y, ¬ Soon r α c Y t' T) → SevenOddHeld.Going r α c V e' l (fun j => j ≠ l) t' T → ElevenLow w.1.col (plc r α c t') (tgt r α c t') l V P →
      ¬ r.EpochsBetween (2 + SevenOddEqual.time w.1.n (δ / α)) t' T)
    (hE : r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) t T) : ∃ Y, Soon r α c Y t T := by
  have key : ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P ∨ ElevenUp w.1.col (plc r α c t) (tgt r α c t) l i V P ∨ SevenOddHeld.In w.1.col (plc r α c t) (tgt r α c t) l V (fun j => j ≠ l) := by
    clear hE hlow
    exact eleven_final T2 I S D W C c2 hF h0 hP
  exact eleven_ends_of hδ hr ho hn h2 c2 hFr C hF key hlow hE

/-- **What is left at the first `LastPhase` for `11 ≤ n ≤ 29`**: only one follower `i` has the colour of the leader; and the leader has the last rank, or the state is `SevenOddStopped.StopLevel`. -/
def ElevenLeft {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l i : Fin n) (ρ : ℝ) : Prop :=
  (i ≠ l ∧ col i = col l ∧ ∀ j, j ≠ l → j ≠ i → col j ≠ col l) ∧ (rr col l = 2 ∨ StopLevel col x y l i ρ)

/-- **From the first `LastPhase` to the end**, two colours, any team of `11` to `29` robots, or a state `ElevenLeft`. -/
theorem eleven_last_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h29 : w.1.n ≤ 29) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) t T) :
    (∃ Y, Soon r α c Y t T) ∨ ∃ i, ElevenLeft w.1.col (plc r α c t) (tgt r α c t) l i ρ := by
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, H⟩ := eleven_account hδ hr ho hn h29 h2 c2 hEn hl hs hD
  obtain ⟨C, h | ⟨S, V, P, q, k, I, W, D⟩⟩ := H t ht
  · obtain ⟨u, u1, u2, h⟩ := h
    exact absurd h (not_or.2 (hno u u1 u2))
  obtain ⟨e₀, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hEn.framed
  have hFr := p2_frame δ hδ _ r hr hn h2 α c s hEn.framed t (hs.trans ht)
  have hl' : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t (hs.trans ht)) hl
  obtain ⟨h0, i, M, hP⟩ := hL
  have hF : ElevenFree l P := ⟨by omega, fun Q hQ => eleven_dear c2 C h11 I.nl (by linarith [I.lv, I.pay]) Q hQ⟩
  by_cases T2 : StopTwo w.1.col (tgt r α c t) l i ρ
  swap
  · right
    have X : StopLevel w.1.col (plc r α c t) (tgt r α c t) l i ρ := by
      clear hce H hE
      exact stopped_level T2 I C h0
    exact ⟨i, ⟨X.2.1, X.2.2.1, fun j j1 j2 => (X.2.2.2 j j1 j2).1⟩, .inr X⟩
  by_cases hm : rr w.1.col l = 2 → ElevenMates w l
  swap
  · right
    push Not at hm
    rcases SevenOddLevel.level_teams w l with ⟨i, h1, h3, h4⟩ | h
    · exact ⟨i, ⟨h1, h3, h4⟩, .inl hm.1⟩
    · exact absurd h hm.2
  left
  exact eleven_two_ends hδ hr ho hn h2 c2 hFr C hF T2 I S D W h0 hP (fun _ _ _ hN G S => eleven_low_end hN G hF c2 hm S) hE

/-- **From `Held` the run ends, or its first `LastPhase` is a state `ElevenLeft`**: `11` to `29` robots, two colours, any team. -/
theorem eleven_held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h29 : w.1.n ≤ 29) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hH : SevenOddEnter.Held r α c ρ s t₁ l) (hE : r.EpochsBetween (stoppedTime w.1.n (δ / α)) t₁ T) :
    (∃ Y, Soon r α c Y s T) ∨ ∃ t₀ u i, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ Dropped r α c ρ t₀ ∧ t₀ ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧
      LastPhase w.1.col (plc r α c u) l ∧ ElevenLeft w.1.col (plc r α c u) (tgt r α c u) l i ρ := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ (epochs_earlier h3 hE)
  have l2 := epochs_le e2
  rcases stopped_last hδ hr ho (by omega) h2 c2 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) e1 with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h4, h5, -⟩
  · exact .inl ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  · rcases eleven_last_ends hδ hr ho h11 h29 h2 c2 hEn hH.lead h1 hD u1 h4 h5 (epochs_earlier u2 e2) with ⟨Y, u', g1, g2, h⟩ | ⟨i, h⟩
    · exact .inl ⟨Y, u', h1.trans (u1.trans g1), g2, h⟩
    · exact .inr ⟨t₀, u, i, h1, h3, hD, u1, u2.trans l2, h4, h5, h⟩

/-- **One constant for the epochs**: no factor `n` beside `epochs`, for every `n ≥ 5`. -/
theorem eleven_time (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) : stoppedTime w.1.n (δ / α) ≤ 558 * epochs δ w.1 := by
  have h1 := eleven_steps (w := w) hδ hα hn hsp
  have h2 := SevenOddEqual.time_le (w := w) hδ hα hn hsp
  have h4 : 9 ≤ SevenOddEqual.time w.1.n (δ / α) := by unfold SevenOddEqual.time SevenOddEqual.Nn; omega
  unfold stoppedTime
  omega

/-- **Every odd `n ≥ 5`, two colours, any team: `SevenOddTwoNine.two_nine_first` with one constant.**  There the number of epochs is `108 * n` times `epochs`; `54` times `epochs` is enough, for `epochs` itself has the factor `n`. -/
theorem eleven_first (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hH : SevenOddEnter.Held r α c ρ s t₁ l) (hE : r.EpochsBetween (54 * epochs δ w.1) t₁ T) :
    Soon r α c (ρ * α) s T ∨ ∃ t₀ u, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ Dropped r α c ρ t₀ ∧ t₀ ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧
      ∃ e V P, Fix w.1.col (plc r α c u) (tgt r α c u) e l ∧ SevenOddTwoNine.TwoNineLeft w.1.col (plc r α c u) (tgt r α c u) e l ρ V P := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  have hT := epochs_earlier h3 (epochs_fewer hE (eleven_steps hδ hEn.framed.1 hn hEn.size))
  rcases stopped_last hδ hr ho hn h2 c2 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) hT with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h4, hL, e, C, V, P, q, k, I⟩
  · exact .inl ⟨u, h1.trans u1, u2, h⟩
  · exact .inr ⟨t₀, u, h1, h3, hD, u1, u2, h4, e, V, P, C, SevenOddTwoNine.two_nine_of I C c2 hL⟩

end final

/-- **`SevenOddLeft.LooseTwo` for `11 ≤ n ≤ 29` with one constant, if two followers have the colour of the leader** (`ElevenMates`), without its last four hypotheses.  The leader has any rank. -/
theorem eleven_two : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 11 ≤ w.1.n → w.1.n ≤ 29 → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → SevenOddEnter.Held r α c ρ s t₁ l → ElevenMates w l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  refine ⟨558, fun δ hδ w h11 h29 ho h2 c2 r hr α c ρ s t₁ l hEn hH hm T hT => ?_⟩
  rcases eleven_held hδ hr ho h11 h29 h2 c2 hEn hH (epochs_fewer hT (eleven_time hδ hEn.framed.1 (by omega) hEn.size)) with h | ⟨-, -, i, -, -, -, -, -, -, -, ⟨-, -, h⟩, -⟩
  · exact h
  obtain ⟨a, b, ab, a1, b1, a2, b2⟩ := hm
  by_cases ha : a = i
  · exact absurd b2 (h b b1 fun hb => ab (ha.trans hb.symm))
  · exact absurd a2 (h a a1 ha)

/-- **Eleven robots, any team**, with one constant: the run ends, or its first `LastPhase` is a state `ElevenLeft`, in which one follower has the colour of the leader. -/
theorem eleven_robots : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 11 → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → SevenOddEnter.Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → (∃ Y, Soon r α c Y s T) ∨ ∃ u i, s ≤ u ∧ u ≤ T ∧ LastPhase w.1.col (plc r α c u) l ∧ ElevenLeft w.1.col (plc r α c u) (tgt r α c u) l i ρ := by
  refine ⟨558, fun δ hδ w h11 h2 c2 r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  refine (eleven_held hδ hr (by rw [h11]; decide) h11.ge (by omega) h2 c2 hEn hH (epochs_fewer hT (eleven_time hδ hEn.framed.1 (by omega) hEn.size))).imp_right ?_
  rintro ⟨t₀, u, i, h1, -, -, h3, h4, -, h5, h6⟩
  exact ⟨u, i, h1.trans h3, h4, h5, h6⟩


end SevenOddTwoEleven

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
