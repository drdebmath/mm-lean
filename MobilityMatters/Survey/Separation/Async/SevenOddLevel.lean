module

public import MobilityMatters.Survey.Separation.Async.SevenOddStopped

/-!
# Seventh revision, seven or nine robots, two colours: the way on from `StopLevel`

Hub task 7599, after task 7594 (`SevenOddStopped.lean`); task 7604 has generalised it from `n = 7` to `7 ≤ n ≤ 9`, and task 7607 the steps before `LevEnd` to `5 ≤ n ≤ 9` (`level_from`), for `SevenOddTwoFive.lean`.  Task 7615 has separated the argument from the number of robots (`LevSys`, `level_run`), for `SevenOddElevenOne.lean`.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189
(the signals p. 187, the last signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The account, the states and the numbers are ours.  No survey row is booked.

**Results.**  Seven or nine robots (five to nine in `level_from`), two colours, a leader `l` of any rank, every admitted run.  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near some height.

* `level_ends`: **from `StopLevel` at the first `LastPhase` the run ends**, within `levTime n (δ / α)` epochs, which for `n = 7` is at most `2016` times `epochs` (`level_time_le`).
* `level_from`: for `5 ≤ n ≤ 9`, from `StopLevel` at the first `LastPhase` the run ends **if it ends within `K` epochs from every state `LevEnd`**; for `7 ≤ n` this is `level_fin`.
* `level_run`: the same for **every** `n ≥ 5` and every companion `A` of the account for which `LevSys` holds.  `lev_sys` proves `LevSys` for `5 ≤ n ≤ 9` with `A` the condition `StopRy`; `SevenOddElevenOne` proves it for `11 ≤ n ≤ 29` with `SevenOddTwoEleven.ElevenStrict`.
* `level_held`: from `Held` the run ends, for every team, within `stoppedTime n (δ / α) + levTime n (δ / α)` epochs.
* `level_loose`: **the statement of `SevenOddLeft.LooseTwo` for `n = 7` holds for every team**, with the constant `3024`: the hypothesis on the colours in `stopped_loose` is not needed, and neither are the last four hypotheses of `LooseTwo`.

**The teams.**  In a world of `SepWorld` every colour is used by two robots or more.  So a team in which **no** follower has the colour of the leader does not exist.  One follower `i` has it, or two or more have it (`level_teams`).  The second case is `stopped_loose`; the first is this file.

**What this does not say.**  For `n ≥ 11` there is only `level_run`, and its hypothesis `LevSys` is not proved here.  For `n = 5` there is only `level_from`; its hypothesis is proved in `SevenOddTwoFive.lean`.  The bound in `epochs` for `n = 9` is in `SevenOddTwoNine.lean`.  A run that ends has come to `Over` or to rest once; what follows is not said here.  The constants are not sharp.

## The argument

`i` is the only follower with the colour of the leader.  The others have one colour; near the row they are a pattern for `i`, although nobody has called them.  So `i` can get a target above its place, and `StopAcc` fails for the true targets.

*The state `LevSt`.*  The account is kept for other targets `w`, which differ from the true ones only at `i`.  If `i` has not been called since the row, `w i` is its place.  If it has been called, `w i` is the **complete** destination of the last call, which is below `ρ - 1/10`.
In the second case `Sid` says for `w` that with the leader on the middle column `i` is not above its row, if the others have old targets (`lev_side`).  Then `i` is too low for their pattern, so **`i` does not rise any more after a call**.
Before a call it rises at most to the highest place of the others (`lev_rise`), so it stays in the band `[ρ - 1/10, ρ]`, and there the account does not depend on its height (`lev_swap`), as long as it is not above the level `V`.

*The state `LevDead`.*  If `i` is above the level `V`, the account holds with `i` put on `V`.  Then no follower gets a new target: `i` and a follower that rests or has an old target never fit on one level or in one pattern.  Within two epochs all rest.

*The count.*  `levPot` adds the heights of the other targets and what is left for `i`.  In five epochs it falls by `min d 1`, or the run ends (`LevRun.window`): after one epoch the others rest, and then `i` has at most one complete event that does not count,
a rise to the highest of them or a call down to a row of their common level; two epochs without a new target of a follower bring all to rest.  When one of the others gets a target below `ρ - 1/10`, within one epoch `i` rests, the true account holds again, and `SevenOddReach.Tr.ends` counts the remaining epochs.
In the final phase the true account and two ranks, or a low target, give `StopTwo`, so `stopped_final` applies (`LevEnd`).

## Status

`Acc₂`: `StopAcc` with `Fix` and two colours.  `Core`: `LevCoreA A`, that is `StopAcc` with `Sid`, `Md` and the companion `A`; `LevCore` is the case `StopRy`.  `Sys`: `LevSys A`, that is two colours, an unpaid follower besides any two robots, and that `A` survives a change of the height of a follower in the band, a move and a *Look* before the final phase.  `Team`: `LevTm`, `i` is the only follower with the colour of the leader and there are two colours.  `Quiet`: no complete break (`WaitAt`) in the places.  `Look g`: robot `g` rests, looks and gets the target `y' g`,
the other targets stay.  `Event`: one move or one *Look* (`Ev`).  `Run`: `0 < δ`, an admitted run, `n` odd, `7 ≤ n ≤ 9`, two different colours, `palette` of size `2`, an `Entry` at `s`, `l` leads at `s`, `t₀ ≥ s` with `Dropped` for the row `ρ`.  `Fresh t`: since `t₀` and before `t` the run was not over and not in the final phase.
`LevRun`: `Team`, `Sys`, a number `B ≥ n/10 + 41/10`, `Fix` and `Event` at all times from `a` on; not at rest and `Quiet` up to `T` where the bounds `LevBd` hold; no `LevEnd` with `K ≥ 2` epochs left before `T`; the rules for epochs.  It only negates the conclusion of `level_run`, where it is proved.

| statement | status | hypotheses |
|---|---|---|
| `lev_out`, `levG_self`, `levG_ne`, `levG_one`, `lev_fix` | PROVED | none; for `lev_fix` `Fix` and the same columns |
| `lev_set`, `lev_ld` | PROVED | `StopAcc`, a follower `i` at `ρ - 1/10` or higher, `V ≤ ρ`; for `lev_set` the new heights of `i` in the band and not above the new level, and `LevLd` for them |
| `lev_swap` | PROVED | `Sys`, `Core`, `Fix`, `i` in the band before and after; **alternative in the conclusion**: `i` has risen above a level at which the account holds with `i` on it |
| `lev_raise` | PROVED | `Sys`, `Core`, the new target of `i` between the old one and its place |
| `LevCoreA.move` | PROVED | `Sys`, `Core`, `Fix`, a move |
| `lev_look` | PROVED | `Core` with `StopRy`, `Fix`, `n ≤ 9`, two colours, `Quiet`, `Look g`; **alternative**: `LastPhase` |
| `lev_sys` | PROVED | `5 ≤ n ≤ 9`, two colours |
| `lev_brk` | PROVED | `Acc₂`, a new target of the leader with `Brk` |
| `lev_deep_mid` | PROVED | followers at `ρ - 13/5` or higher, `Fix`, two colours, `Quiet`, `Look l`, the leader on the middle column at `ρ - 43/5` or higher; **alternative**: all followers show a pattern |
| `lev_lead_mid` | PROVED | `Core` with `StopRy`, `Fix`, `n ≤ 9`, two colours, `Quiet`, `Look l`, the leader on the middle column at `ρ - 43/5` or higher; **alternative**: all followers show a pattern |
| `LevTm.or`, `lev_pin`, `lev_old`, `lev_exact` | PROVED | `Team`; `StopAcc`, `7 ≤ n ≤ 9`; `StopAcc`; `Fix` and a pattern without `i` |
| `level_pin` | PROVED | `StopAcc`, `5 ≤ n ≤ 9`; the follower can be the one with the pending call |
| `level_mid` | PROVED | `StopAcc`, the leader on the middle column |
| `lev_over` | PROVED | `StopAcc` with a pending call, `Fix`, the leader on the signal point of a follower under a level above `V` |
| `lev_nopat` | PROVED | `Team`, `i` in the band, a second follower in the pattern that is at most at `V ≤ ρ`, and at `ρ - 1/10` or higher or on its row for `V` |
| `lev_rise` | PROVED | `Fix`, `Team`, two colours, `Quiet`, the leader on the middle column, `i` and one other follower in the band, a new target of `i` by a *Look* |
| `lev_call` | PROVED | `Fix`, two colours, `0 < d`, `Quiet`, the leader off the middle column, a new target of a follower by a *Look* |
| `lev_side` | PROVED | `Sid`, `Fix`, `Team`, the leader on the middle column, the target of `i` below `ρ - 1/10`, all others at `ρ - 1/10` or higher |
| `LevSt.fix`, `.real`, `.pat`, `.move`, `.foll`, `.settled` | PROVED | `LevSt`, `Fix`; for `.real` `i` rests or has been called; for `.real`, `.pat`, `.move` also `Sys`; for `.pat` a pattern with `i` in it, `Team`; for `.move` a move, `Team`; for `.settled` a complete break |
| `LevSt.step` | PROVED | `Sys`, `LevSt`, `Fix` before and after, `Team`, `0 < d`, `Quiet`, an `Event`; **alternatives**: `LevDead` after it or `LevEnd` before it |
| `lev_pot_one`, `lev_pot_i`, `lev_wait` | PROVED | one target changes, as named; for `lev_wait` `StopAcc`, `Fix`, a complete break, the followers' targets at `ρ - 13/5` or higher |
| `LevDead.foll`, `.settled`, `.step` | PROVED | `LevDead`, `Fix`; for `.settled` a complete break; for `.step` as `LevSt.step`, without alternatives |
| `LevReal.bd`, `.step`, `.st`, `.fin` | PROVED | `LevReal`, `Fix`; for `.step` and `.st` `Sys`; for `.step` `Quiet`, an `Event`, not `LastPhase`; for `.fin` `Team`, `LastPhase` and a low target of one of the others |
| `LevRun.idle`, `.still`, `.dead_go`, `.st_go`, `.real_go`, `.dead`, `.real`, `.low`, `.window`, `.count`, `.ends` | PROVED | `LevRun`, the state named, the epochs named |
| `level_run` | PROVED | `Run` with `5 ≤ n` in place of its bounds, `Sys`, `B ≥ n/10 + 41/10`, `Fix` from `t₀` on, `LevReal A` at `t₀`, `Fresh t`, `StopLevel` at `t`, the epochs named, `K ≥ 2`, and **`fin`: from every `LevEndA A` after `t` the run ends within `K` epochs** |
| `level_from` | PROVED | `Run` with `5 ≤ n ≤ 9`, `Fresh t`, `StopLevel` at `t`, the epochs named, `K ≥ 2`, and **`fin`: from every `LevEnd` after `t` the run ends within `K` epochs** |
| `level_fin` | PROVED | `0 < δ`, an admitted run, `7 ≤ n ≤ 9`, two colours, an `Entry` before `t`, `Fix`, `LevEnd` at `t`, the epochs of `stop_up_end` |
| `level_ends` | PROVED | `Run`, `Fresh t`, `StopLevel` at `t`, `levTime n (δ / α)` epochs |
| `level_dropped` | PROVED | `Run`, `Fresh t`, `stoppedTime n (δ / α) + levTime n (δ / α)` epochs |
| `level_time_le` | PROVED | `0 < δ`, `0 < α`, `n = 7`, the size of the start |
| `level_held` | PROVED | `0 < δ`, an admitted run, `n` odd, `7 ≤ n ≤ 9`, two different colours, `palette` of size `2`, an `Entry` at `s`, `Held` at `t₁`, the epochs of `level_dropped` |
| `level_loose` | PROVED | as `level_held`, `n = 7`, with `3024` times `epochs` epochs |
| `level_teams` | PROVED | a world of `SepWorld` |
| `SevenOddLeft.LooseTwo` for `n = 5` | not here; PROVED in `SevenOddTwoFive.lean` | |
| `SevenOddLeft.LooseTwo` for odd `n` from 11 to 29 | not here; PROVED in `SevenOddElevenOne.lean` | |
| `SevenOddLeft.LooseTwo` for odd `n ≥ 31` | OPEN | |

**No search was run for this file.**  The states were found by hand; the theorems prove every step.

**Adapted, not reused.**  `lev_lead_mid` is `SevenOddStopped.stop_lead_mid` with an exact first alternative and with the depth of the new target; `lev_pin` and `level_pin` are `StopAcc.pin` for two excluded followers; `lev_wait` is the proof of `StopAcc.settled` for changed places of followers;
`lev_call` contains the proof of `SevenOddReach.call_of`; `LevRun` is `SevenOddReach.Tr` with other fields; `level_run` and `level_fin` follow the proofs of `stopped_last` and `stopped_last_ends`, and `level_time_le` that of `stopped_time_le`.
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

namespace SevenOddLevel

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff same_col)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Brk Sd Dn lead_see event)
open SevenOddShort (goal)
open SevenOddSink (wt wt_pos serve)
open SevenOddAfterLast (Sid Md)
open SevenOddEnter (Entry Soon NearRow)
open SevenRowRest (Dropped)
open SevenOddReach (sig_level lower)
open SevenOddLeftLast (Ev look_of persist)
open SevenOddWrongCalls (LastPhase Pend Free nearer)
open SevenOddStopped

/-! ## The account with the follower `i` put at another height -/

section account

variable {n m : ℕ} {x y x' y' x₂ y₂ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q g : Fin n} {p z : ℝ × ℝ} {ρ V V' Ξ M δ d : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- What the account says of the leader. -/
def LevLd (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) (q : Fin n) (k : ℕ) : Prop :=
  (q = l ∧ Free col x y l ρ V P) ∨ (q ≠ l ∧ Pend col x y l V P q k)

theorem lev_out {a b : ℝ × ℝ} (h : Out a b (fun _ : Fin n => False) x) : Out a b (fun _ : Fin n => False) x₂ :=
  ⟨h.side, fun h' => ⟨(h.near h').1, (h.near h').2.1, fun _ _ hj => hj.elim⟩, h.far⟩

/-- **The account does not depend on the height of a follower `i` in the band** between `ρ - 1/10` and the level.  The level can also be lowered, if the other followers are not above the new one and those that are not paid have old targets. -/
theorem lev_set (I : StopAcc col x y e l ρ V P q k) (hi : i ≠ l) (b0 : ρ - 1 / 10 ≤ (x i).2) (hx : ∀ j, j ≠ i → x₂ j = x j) (hy : ∀ j, j ≠ i → y₂ j = y j)
    (a1 : ρ - 1 / 10 ≤ (y₂ i).2) (a2 : (y₂ i).2 ≤ (x₂ i).2) (a3 : (x₂ i).2 ≤ V') (hr : V ≤ ρ) (hle : V' ≤ V)
    (hV : V' = V ∨ ((∀ j, j ≠ l → j ≠ i → j ∉ P → ρ - 1 / 10 ≤ (y j).2) ∧ ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ V')) (hd : LevLd col x₂ y₂ l ρ V' P q k) :
    StopAcc col x₂ y₂ e l ρ V' P q k := by
  have xl : x₂ l = x l := hx l hi.symm
  have yl : y₂ l = y l := hy l hi.symm
  refine ⟨by linarith, by linarith [I.pay], I.nl, I.no, I.nr, fun j hj => ?_, fun j j1 j2 j3 => ?_, by rw [xl, yl]; exact I.xl, fun h => ?_, ?_, hd⟩
  · by_cases hj' : j = i
    · rw [hj']; exact ⟨by linarith, a2, a3⟩
    · rw [hx j hj', hy j hj']
      obtain ⟨f1, f2, f3⟩ := I.fo j hj
      refine ⟨by linarith, f2, ?_⟩
      rcases hV with h | ⟨-, h⟩
      · rw [h]; exact f3
      · exact h j hj hj'
  · by_cases hj' : j = i
    · rw [hj']; exact .inl a1
    · unfold Dn
      rw [hx j hj', hy j hj']
      rcases hV with h | ⟨h, -⟩
      · rw [h]; exact I.gd j j1 j2 j3
      · exact .inl (h j j1 hj' j3)
  · rw [xl] at h
    rw [xl, yl]
    refine (I.hh h).imp (fun h => ⟨by linarith [h.1], by linarith [h.2]⟩) fun h j j1 j2 j3 => ?_
    by_cases hj' : j = i
    · rw [hj']; exact a1
    · rw [hy j hj']; exact h j j1 j2 j3
  · unfold StopBk
    rw [xl, yl]
    refine fun h => (I.bk h).imp_right fun h => h.imp_left fun ⟨h1, j, h2, h3⟩ => ⟨h1, j, h2, ?_⟩
    have hj' : j ≠ i := fun h => by rw [h] at h3; linarith [I.xl.1]
    rw [hx j hj']; exact h3

/-- The way of the leader and the call do not depend on the height of `i` either, if the leader is not on its way home from a homecoming. -/
theorem lev_ld (I : StopAcc col x y e l ρ V P q k) (hi : i ≠ l) (b0 : ρ - 1 / 10 ≤ (x i).2) (hr : V ≤ ρ) :
    (∀ x₂ y₂ : Fin n → ℝ × ℝ, (∀ j, j ≠ i → x₂ j = x j) → (∀ j, j ≠ i → y₂ j = y j) → (x₂ i).1 = (x i).1 → ρ - 1 / 10 ≤ (y₂ i).2 → LevLd col x₂ y₂ l ρ V P q k) ∨
      (q = l ∧ |(x l).1| < 2 / 5 ∧ 0 ≤ (x l).1 * (y l).1 ∧ |(y l).1| ≤ |(x l).1| ∧ (∀ j, j ≠ l → (x j).2 ≤ (x l).2 ∧ (x j).2 ≤ (y l).2) ∧ ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2) := by
  by_cases h4 : (q = l ∧ |(x l).1| < 2 / 5 ∧ 0 ≤ (x l).1 * (y l).1 ∧ |(y l).1| ≤ |(x l).1| ∧ (∀ j, j ≠ l → (x j).2 ≤ (x l).2 ∧ (x j).2 ≤ (y l).2) ∧ ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2)
  · exact .inr h4
  refine .inl fun x₂ y₂ hx hy hx1 a1 => ?_
  have xl : x₂ l = x l := hx l hi.symm
  have yl : y₂ l = y l := hy l hi.symm
  have rone := rr_one col
  have x1 : ∀ j, (x₂ j).1 = (x j).1 := fun j => by
    by_cases h : j = i
    · rw [h]; exact hx1
    · rw [hx j h]
  have sg : ∀ g, signalFor col x₂ 0 V g = signalFor col x 0 V g := fun g => by unfold signalFor; rw [x1]
  rcases I.ld with ⟨hq, h | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, h3⟩ | h | h⟩ | ⟨hq, k1, k2, ⟨p, hp, hF⟩, hO, hyq, hn⟩
  · exact .inl ⟨hq, .inl (by rw [xl, yl]; exact ⟨h.1, lev_out h.2⟩)⟩
  · refine .inl ⟨hq, .inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', by rw [xl, sg]; exact h1, by rw [yl, sg]; exact h2, fun ht => ?_⟩)⟩
    refine (h3 ht).imp_right fun h => ?_
    have hgi : g ≠ i := fun h' => by rw [h', row_eq] at h; linarith [rone i]
    rw [hx g hgi]; exact h
  · exact .inl ⟨hq, .inr (.inr (.inl (by rw [xl, yl]; exact h)))⟩
  · exact absurd ⟨hq, h⟩ h4
  · refine .inr ⟨hq, k1, k2, ⟨p, by rw [x1]; exact hp, by rw [xl]; exact hF⟩, by rw [xl, yl]; exact lev_out hO, ?_, fun j j1 j2 => ?_⟩
    · by_cases hqi : q = i
      · have : (1 : ℝ) ≤ k := by exact_mod_cast k1
        rw [hqi]; linarith
      · rw [hy q hqi]; exact hyq
    · rw [x1, x1] at j2
      refine (hn j j1 j2).imp_right fun h => ?_
      have hji : j ≠ i := fun h' => by
        have := h.2
        rw [h', row_eq] at this; linarith [rone i]
      unfold Dn at h ⊢; rw [hx j hji, hy j hji]; exact h

/-- **The account with its companions**: `Sid` and `Md` of `SevenOddAfterLast`, and one more, `A`, that depends on the number of robots: it is `StopRy` for `n ≤ 9` (`LevCore`). -/
structure LevCoreA (A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) (q : Fin n) (k : ℕ) : Prop where
  S : Sid col x y l ρ
  I : StopAcc col x y e l ρ V P q k
  D : Md x y l ρ V P
  Y : A x y V q

/-- **The account with its companions, `n ≤ 9`**: `Sid`, `Md` and `StopRy` of `SevenOddAfterLast` and `SevenOddStopped`. -/
abbrev LevCore (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) (q : Fin n) (k : ℕ) : Prop :=
  LevCoreA (fun x y V _ => StopRy x y l ρ V) col x y e l ρ V P q k

/-- **What the argument needs of the number of robots and of the companion `A`**: two colours (`c2`), an unpaid follower besides any two robots (`pin`), and that `A` survives a change of the height of a follower in the band (`put` and `raise`), a move (`move`) and a *Look* of a follower (`look`) before the final phase.  The field `lead` is the corresponding statement for a *Look* of the leader on the middle column: from a `LevCoreA` state, with `Fix`, no `WaitAt`, the leader resting (`y l = x l`), the other targets unchanged, a `Turn` of the leader and the leader at `ρ - 43/5` or higher, either all followers show a pattern (`Pat` for `j ≠ l`) or the new target of the leader is at `ρ - 43/5` or higher and the account goes on (`LevCoreA` for some `V' P' q' k'`).
`lev_sys` proves it for `5 ≤ n ≤ 9` with `StopRy`; `SevenOddElevenOne` for `11 ≤ n ≤ 29` with another companion. -/
structure LevSys (A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (l : Fin n) (ρ : ℝ) : Prop where
  c2 : (palette col).card = 2
  pin : ∀ {x y : Fin n → ℝ × ℝ} {V : ℝ} {P : Finset (Fin n)} {q : Fin n} {k : ℕ}, StopAcc col x y e l ρ V P q k → Fix col x y e l → ∀ i j, ∃ p, p ≠ l ∧ p ≠ i ∧ p ≠ j ∧ p ∉ P
  put : ∀ {x y x₂ y₂ : Fin n → ℝ × ℝ} {V : ℝ} {i q : Fin n}, i ≠ l → V ≤ ρ → (∀ j, j ≠ i → x₂ j = x j) → (∀ j, j ≠ i → y₂ j = y j) → ρ - 1 / 10 ≤ (y₂ i).2 → A x y V q → A x₂ y₂ V q
  raise : ∀ {x y y₂ : Fin n → ℝ × ℝ} {V : ℝ} {i q : Fin n}, i ≠ l → (∀ j, j ≠ i → y₂ j = y j) → (y₂ i).1 = (y i).1 → (y i).2 ≤ (y₂ i).2 → (y₂ i).2 ≤ (x i).2 → A x y V q → A x y₂ V q
  move : ∀ {x y x' : Fin n → ℝ × ℝ} {V : ℝ} {P : Finset (Fin n)} {q : Fin n} {k : ℕ}, LevCoreA A col x y e l ρ V P q k → Fix col x y e l → Mv x y x' → Fix col x' y e l → A x' y V q
  look : ∀ {x y y' : Fin n → ℝ × ℝ} {V d : ℝ} {P : Finset (Fin n)} {q g : Fin n} {k : ℕ}, LevCoreA A col x y e l ρ V P q k → Fix col x y e l → (¬ ∃ h, WaitAt n (Finset.univ.image x) h) → y g = x g →
    (∀ j, j ≠ g → y' j = y j) → Turn col x g d (y' g) → LastPhase col x l ∨ ∃ V' P' q' k', LevCoreA A col x y' e l ρ V' P' q' k'
  lead : ∀ {x y y' : Fin n → ℝ × ℝ} {V d : ℝ} {P : Finset (Fin n)} {q : Fin n} {k : ℕ}, LevCoreA A col x y e l ρ V P q k → Fix col x y e l → (x l).1 = 0 → (¬ ∃ h, WaitAt n (Finset.univ.image x) h) → y l = x l →
    (∀ j, j ≠ l → y' j = y j) → Turn col x l d (y' l) → ρ - 43 / 5 ≤ (x l).2 →
    (∃ M, Pat col x (fun j => j ≠ l) M) ∨ (ρ - 43 / 5 ≤ (y' l).2 ∧ ∃ V' P' q' k', LevCoreA A col x y' e l ρ V' P' q' k')

/-- The places or targets with `i` put at the height `v`. -/
def levG (x : Fin n → ℝ × ℝ) (i : Fin n) (v : ℝ) : Fin n → ℝ × ℝ := Function.update x i ((x i).1, v)

theorem levG_self (v : ℝ) : levG x i v i = ((x i).1, v) := Function.update_self _ _ _
theorem levG_ne (v : ℝ) (h : j ≠ i) : levG x i v j = x j := Function.update_of_ne h _ _
theorem levG_one (v : ℝ) (j : Fin n) : (levG x i v j).1 = (x j).1 := by
  by_cases h : j = i
  · rw [h, levG_self]
  · rw [levG_ne v h]

/-- Heights of followers do not matter for `Fix`. -/
theorem lev_fix (C : Fix col x y e l) (h1 : ∀ j, (x₂ j).1 = (x j).1) (h2 : ∀ j, (y₂ j).1 = (y j).1) : Fix col x₂ y₂ e l :=
  ⟨C.ho, C.hn, C.h2, C.tw, fun j => by rw [h1]; exact C.hc j, fun j => by rw [h2]; exact C.hy j, ⟨C.hl.1, by rw [h1]; exact C.hl.2⟩⟩

/-- **`i` changes its height in the band**: the account goes on, or `i` is above a level at which the account holds with `i` put on this level. -/
theorem lev_swap {A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop} (Z : LevSys A col e l ρ) (H : LevCoreA A col x y e l ρ V P q k) (C : Fix col x y e l) (hi : i ≠ l) (b0 : ρ - 1 / 10 ≤ (x i).2) (hx : ∀ j, j ≠ i → x₂ j = x j) (hy : ∀ j, j ≠ i → y₂ j = y j)
    (hx1 : (x₂ i).1 = (x i).1) (a1 : ρ - 1 / 10 ≤ (y₂ i).2) (a2 : (y₂ i).2 ≤ (x₂ i).2) :
    LevCoreA A col x₂ y₂ e l ρ V P q k ∨ ∃ V', V' < (x₂ i).2 ∧ (x i).2 < (x₂ i).2 ∧ StopAcc col (levG x₂ i V') (levG y₂ i V') e l ρ V' P q k := by
  obtain ⟨S, I, D, Y⟩ := H
  have xl : x₂ l = x l := hx l hi.symm
  have yl : y₂ l = y l := hy l hi.symm
  have hr := I.top C
  have rone := rr_one col
  have gx : ∀ v j, j ≠ i → levG x₂ i v j = x j := fun v j h => (levG_ne v h).trans (hx j h)
  have gy : ∀ v j, j ≠ i → levG y₂ i v j = y j := fun v j h => (levG_ne v h).trans (hy j h)
  have full : StopAcc col x₂ y₂ e l ρ V P q k → LevCoreA A col x₂ y₂ e l ρ V P q k := fun I' => by
    have x1 : ∀ j, (x₂ j).1 = (x j).1 := fun j => by
      by_cases h : j = i
      · rw [h]; exact hx1
      · rw [hx j h]
    refine ⟨fun a ha h1 h2 => ?_, I', fun h0 => ?_, Z.put hi hr hx hy a1 Y⟩
    · have hai : a ≠ i := fun h => by rw [h] at h1; linarith
      rw [hy a hai] at h1
      rw [hx a hai] at h2 ⊢
      obtain ⟨s1, s2⟩ := S a ha h1 h2
      refine ⟨fun j j1 j2 => ?_, fun h => ?_⟩
      · rw [x1] at j2
        have := s1 j j1 j2
        have hji : j ≠ i := fun h => by rw [h, row_eq] at this; linarith [rone i]
        rw [hx j hji]; exact this
      · obtain ⟨u1, u2, u3⟩ := s2 h
        rw [xl, yl]; exact ⟨u1, lev_out u2, u3⟩
    · rw [xl] at h0; rw [xl, yl]
      refine (D h0).imp_right fun h j j1 j2 => ?_
      by_cases hj : j = i
      · rw [hj]; exact a1
      · rw [hy j hj]; exact h j j1 j2
  rcases lev_ld I hi b0 hr with h | ⟨hq, h1, h2, h3, h4, h5⟩
  · by_cases hV : (x₂ i).2 ≤ V
    · exact .inl (full (lev_set I hi b0 hx hy a1 a2 hV hr le_rfl (.inl rfl) (h x₂ y₂ hx hy hx1 a1)))
    · exact .inr ⟨V, not_le.1 hV, (I.fo i hi).2.2.trans_lt (not_le.1 hV), lev_set I hi b0 (gx V) (gy V) (by rw [levG_self]; exact I.lv) (by rw [levG_self, levG_self]) (by rw [levG_self]) hr le_rfl (.inl rfl)
        (h _ _ (gx V) (gy V) ((levG_one V i).trans hx1) (by rw [levG_self]; exact I.lv))⟩
  · obtain ⟨c1, c2⟩ := h4 i hi
    have home : ∀ (x₃ y₃ : Fin n → ℝ × ℝ) (V' : ℝ), (∀ j, j ≠ i → x₃ j = x j) → (∀ j, j ≠ i → y₃ j = y j) → (x₃ i).2 ≤ (x l).2 → (x₃ i).2 ≤ (y l).2 → ρ - 1 / 10 ≤ (y₃ i).2 → LevLd col x₃ y₃ l ρ V' P q k :=
      fun x₃ y₃ V' g1 g2 g3 g4 g5 => by
        refine .inl ⟨hq, .inr (.inr (.inr ?_))⟩
        rw [g1 l hi.symm, g2 l hi.symm]
        refine ⟨h1, h2, h3, fun j hj => ?_, fun j j1 j2 => ?_⟩
        · by_cases h : j = i
          · rw [h]; exact ⟨g3, g4⟩
          · rw [g1 j h]; exact h4 j hj
        · by_cases h : j = i
          · rw [h]; exact g5
          · rw [g2 j h]; exact h5 j j1 j2
    by_cases hm : (x₂ i).2 ≤ min V (min (x l).2 (y l).2)
    · obtain ⟨m1, m2⟩ := le_min_iff.1 hm
      obtain ⟨m2, m3⟩ := le_min_iff.1 m2
      exact .inl (full (lev_set I hi b0 hx hy a1 a2 m1 hr le_rfl (.inl rfl) (home _ _ V hx hy m2 m3 a1)))
    · obtain ⟨m, hme⟩ : ∃ m, m = min V (min (x l).2 (y l).2) := ⟨_, rfl⟩
      rw [← hme] at hm
      have m1 : m ≤ V := hme ▸ min_le_left _ _
      have m2 : m ≤ (x l).2 := hme ▸ (min_le_right _ _).trans (min_le_left _ _)
      have m3 : m ≤ (y l).2 := hme ▸ (min_le_right _ _).trans (min_le_right _ _)
      have m0 : ρ - 1 / 10 ≤ m := hme ▸ le_min I.lv (le_min (b0.trans c1) (b0.trans c2))
      have m4 : (x i).2 ≤ m := hme ▸ le_min (I.fo i hi).2.2 (le_min c1 c2)
      exact .inr ⟨m, not_le.1 hm, m4.trans_lt (not_le.1 hm), lev_set I hi b0 (gx m) (gy m) (by rw [levG_self]; exact m0) (by rw [levG_self, levG_self]) (by rw [levG_self]) hr m1
        (.inr ⟨fun j j1 _ j3 => h5 j j1 j3, fun j j1 _ => hme ▸ le_min (I.fo j j1).2.2 (le_min (h4 j j1).1 (h4 j j1).2)⟩)
        (home _ _ m (gx m) (gy m) (by rw [levG_self]; exact m2) (by rw [levG_self]; exact m3) (by rw [levG_self]; exact m0))⟩

/-- **The target of `i` can be raised up to its place.** -/
theorem lev_raise {A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop} (Z : LevSys A col e l ρ) (H : LevCoreA A col x y e l ρ V P q k) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y₂ j = y j) (hy1 : (y₂ i).1 = (y i).1) (a1 : (y i).2 ≤ (y₂ i).2) (a2 : (y₂ i).2 ≤ (x i).2) :
    LevCoreA A col x y₂ e l ρ V P q k := by
  obtain ⟨S, I, D, Y⟩ := H
  have yl : y₂ l = y l := hy l hi.symm
  have up : ∀ j, (y j).2 ≤ (y₂ j).2 := fun j => by
    by_cases h : j = i
    · rw [h]; exact a1
    · rw [hy j h]
  have dn : ∀ j, Dn col x y V j → Dn col x y₂ V j := fun j ⟨h1, h2⟩ => by
    by_cases h : j = i
    · subst h
      refine ⟨Prod.ext (hy1.trans (congrArg Prod.fst h1)) (le_antisymm a2 ?_), h2⟩
      rw [← h1]; exact a1
    · exact ⟨by rw [hy j h]; exact h1, h2⟩
  refine ⟨fun a ha h1 h2 => ?_, ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => ⟨(I.fo j hj).1.trans (up j), ?_, (I.fo j hj).2.2⟩, fun j j1 j2 j3 => (I.gd j j1 j2 j3).imp (fun h => h.trans (up j)) (dn j), by rw [yl]; exact I.xl,
    fun h => by rw [yl]; exact (I.hh h).imp_right fun h j j1 j2 j3 => (h j j1 j2 j3).trans (up j), by unfold StopBk; rw [yl]; exact I.bk, ?_⟩, fun h0 => ?_, Z.raise hi hy hy1 a1 a2 Y⟩
  · rw [yl]; exact S a ha ((up a).trans_lt h1) h2
  · by_cases h : j = i
    · rw [h]; exact a2
    · rw [hy j h]; exact (I.fo j hj).2.1
  · rcases I.ld with ⟨hq, h | h | h | ⟨h1, h2, h3, h4, h5⟩⟩ | ⟨hq, k1, k2, hp, hO, hyq, hn⟩
    · exact .inl ⟨hq, .inl (by rw [yl]; exact h)⟩
    · exact .inl ⟨hq, .inr (.inl (by rw [yl]; exact h))⟩
    · exact .inl ⟨hq, .inr (.inr (.inl (by rw [yl]; exact h)))⟩
    · exact .inl ⟨hq, .inr (.inr (.inr (by rw [yl]; exact ⟨h1, h2, h3, h4, fun j j1 j2 => (h5 j j1 j2).trans (up j)⟩)))⟩
    · exact .inr ⟨hq, k1, k2, hp, by rw [yl]; exact hO, hyq.trans (up q), fun j j1 j2 => (hn j j1 j2).imp_right (dn j)⟩
  · rw [yl]; exact (D h0).imp_right fun h j j1 j2 => (h j j1 j2).trans (up j)

/-- A move keeps it. -/
theorem LevCoreA.move {A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop} (H : LevCoreA A col x y e l ρ V P q k) (Z : LevSys A col e l ρ) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : LevCoreA A col x' y e l ρ V P q k :=
  ⟨stop_sid_move H.S H.I C h C', H.I.move C h C', stop_md_move H.D H.I C h, Z.move H C h C'⟩

/-- A *Look* keeps it before the final phase. -/
theorem lev_look (H : LevCore col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : n ≤ 9) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyi : y g = x g)
    (hy : ∀ j, j ≠ g → y' j = y j) (hT : Turn col x g δ (y' g)) : LastPhase col x l ∨ ∃ V' P' q' k', LevCore col x y' e l ρ V' P' q' k' := by
  rcases stop_look_md H.D H.Y H.S H.I C c2 h9 hW hyi hy hT with h | ⟨V', P', q', k', h1, h2, h3⟩
  · exact .inl h
  by_cases hg : g = l
  · subst hg
    exact .inr ⟨V', P', q', k', stop_sid_lead H.S H.I C c2 hW hyi hy hT, h1, h2, h3⟩
  · exact (stop_sid_foll H.S H.I C c2 h9 hW hg hyi hy hT).imp_right fun h => ⟨V', P', q', k', h, h1, h2, h3⟩

/-- **The account after a break of the leader** (`Brk`), with the same level. -/
theorem lev_brk (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hy : ∀ j, j ≠ l → y' j = y j) (K : Brk col x l (y' l)) : StopAcc col x y' e l ρ V P q k := by
  have hr := rr_one col
  refine ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 j2 j3 => ?_, ⟨I.xl.1, K.le.trans I.xl.1⟩, fun hx => ?_, fun hx => ?_, ?_⟩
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
      exact .inr (.inr ⟨h1, h2, by linarith [(I.fo j j1).2.2, I.top C]⟩)
  · have out : (x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x := fun h0 => (K.out h0).mono fun j hj => hj.elim
    rcases I.ld with ⟨hq, -⟩ | ⟨hq, m1, m2, ⟨p, hp, hF⟩, -, hyq, hn⟩
    · refine .inl ⟨hq, ?_⟩
      by_cases h0 : (x l).1 = 0
      · exact .inr (.inr (.inl ⟨h0, K.le, K.mid h0⟩))
      · exact .inl ⟨h0, out h0⟩
    · exact .inr ⟨hq, m1, m2, ⟨p, hp, hF⟩, out fun h => (by have := hF.1; rw [h, mul_zero] at this; exact lt_irrefl _ this), by rw [hy q hq]; exact hyq,
        fun j j1 j2 => (hn j j1 j2).imp_right fun h => by unfold Dn at h ⊢; rw [hy j j1]; exact h⟩

/-- **The leader looks on the middle column**: all followers show a pattern, or the account goes on.  This is `stop_lead_mid` with the first alternative made exact, and with the depth of the new target. -/
theorem lev_lead_mid (H : LevCore col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : n ≤ 9) (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) (lo : ρ - 43 / 5 ≤ (x l).2) :
    (∃ M, Pat col x (fun j => j ≠ l) M) ∨ (ρ - 43 / 5 ≤ (y' l).2 ∧ ∃ V' P' q' k', LevCore col x y' e l ρ V' P' q' k') := by
  obtain ⟨S, I, D, Y⟩ := H
  have hr := rr_one col
  have S' : Sid col x y' l ρ := stop_sid_lead S I C c2 hW hyl hy hT
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
    · exact h
    · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨by rw [hyl]; exact lo, V, P, q, k, S, I, D, Y⟩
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
    refine ⟨?_, V, P, q, k, S', lev_brk I C c2 hy K, fun _ => ?_, fun _ => ?_⟩
    · have := K.ge (ρ - 13 / 5) (fun j hj => by linarith [I.fo j hj, I.lv]) (by rw [c2]; push_cast; linarith)
      rw [c2] at this; push_cast at this; linarith
    · rcases K.le.lt_or_eq with h | h
      · exact .inr fun j j1 j3 => by rw [hy j j1]; exact low h j j1 j3
      · refine (D h0).imp (fun h' => ⟨h'.1, fun _ => h.trans h'.1⟩) fun h' j j1 j3 => by rw [hy j j1]; exact h' j j1 j3
    · obtain ⟨j, j1, -, -, j4⟩ := I.pin C c2 l
      rcases K.le.lt_or_eq with h | h
      · exact .inr ⟨j, j1, by rw [hy j j1]; exact low h j j1 j4⟩
      · exact (D h0).imp (fun h' => h.trans h'.1) fun h' => ⟨j, j1, by rw [hy j j1]; exact h' j j1 j4⟩
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with h | hG
  · exact .inl h
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl ⟨M, hP⟩
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
  by_cases hall : ∀ a, a ≠ l → (x a).2 = rowOf col (x l).2 a
  · refine .inl ⟨(x l).2 - 1 / 2, fun j hj => ?_, fun j g hj _ h => absurd ?_ h⟩ <;> rw [hall j hj, row_eq]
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
    refine .inr ⟨by linarith [(C.ray hf b0 b1 h3).2.1, h.lv], _, P', l, 0, S', h, fun _ => .inl ⟨rfl, fun hy0 => ?_⟩, fun _ => .inr ⟨a, ha, by rw [hy a ha]; exact old⟩⟩
    obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 (x l).2 f) (Ξ := (x l).2) hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl
    have q4 : (y' l).1 = β * (signalFor col x 0 (x l).2 f).1 := by rw [h3]; unfold onWay; simp only; ring
    rw [h3, (mul_eq_zero.1 (q4.symm.trans hy0)).resolve_right c4, onWay_zero]
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

/-- **The depth of a new target of a leader on the middle column**, if the followers do not all show a pattern: `SevenOddStopped.stop_deep` with this exact alternative. -/
theorem lev_deep_mid (low : ∀ j, j ≠ l → ρ - 13 / 5 ≤ (x j).2) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hT : Turn col x l δ (y' l)) (lo : ρ - 43 / 5 ≤ (x l).2) : (∃ M, Pat col x (fun j => j ≠ l) M) ∨ ρ - 43 / 5 ≤ (y' l).2 := by
  by_cases hP : ∃ M, Pat col x (fun j => j ≠ l) M
  · exact .inl hP
  right
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h, -⟩ | K | ⟨-, hSd⟩
  · exact absurd h0 h
  · have := K.ge (ρ - 13 / 5) low (by rw [c2]; push_cast; linarith)
    rw [c2] at this; push_cast at this; linarith
  by_cases hz : y' l = x l
  · rw [hz]; exact lo
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, h, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩
  · exact absurd ⟨M, h⟩ hP
  obtain ⟨p, hp, -⟩ := SevenSpanOdd.fourth C.hn l l l
  have hΞ : ρ - 13 / 5 ≤ Ξ := by
    have h1 := low p hp
    rcases hG p hp with h | h
    · linarith
    · rw [row_eq] at h; linarith [rr_one col p]
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · linarith [(C.ray hf b0 b1 h3).2.1]
  · exact absurd h0 h1
  · have : (y' l).2 = (x l).2 + β * (Ξ - (x l).2) := by rw [h1]; rfl
    rw [this]
    nlinarith [mul_nonneg b0 (by linarith : 0 ≤ Ξ - (ρ - 43 / 5)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 lo)]

/-- A follower that is not paid, and is not `i` or `j`.  If no call is pending it rests or has an old target. -/
theorem level_pin (I : StopAcc col x y e l ρ V P q k) (h5 : 5 ≤ n) (h9 : n ≤ 9) (i j : Fin n) : ∃ p, p ≠ l ∧ p ≠ i ∧ p ≠ j ∧ p ∉ P := by
  have hP := I.nr h9
  have h1 := Finset.card_insert_le l (insert i (insert j P))
  have h2 := Finset.card_insert_le i (insert j P)
  have h3 := Finset.card_insert_le j P
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := insert l (insert i (insert j P))) (t := (Finset.univ : Finset (Fin n))) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_insert, not_or] at hp
  exact ⟨p, hp⟩

/-- **The system for five to nine robots.** -/
theorem lev_sys (h5 : 5 ≤ n) (h9 : n ≤ 9) (c2 : (palette col).card = 2) : LevSys (fun x y V _ => StopRy x y l ρ V) col e l ρ where
  c2 := c2
  pin := fun I _ => level_pin I h5 h9
  put := fun {x y x₂ y₂ V i q} hi _ hx hy a Y h0 => by
    rw [hx l hi.symm] at h0; rw [hy l hi.symm]
    refine (Y h0).imp_right fun ⟨g, g1, g2⟩ => ⟨g, g1, ?_⟩
    by_cases hj : g = i
    · rw [hj]; exact a
    · rw [hy g hj]; exact g2
  raise := fun {x y y₂ V i q} hi hy _ a1 _ Y h0 => by
    rw [hy l hi.symm]
    refine (Y h0).imp_right fun ⟨g, g1, g2⟩ => ⟨g, g1, ?_⟩
    by_cases hj : g = i
    · rw [hj] at g2 ⊢; exact g2.trans a1
    · rw [hy g hj]; exact g2
  move := fun H C h _ => stop_ry_move H.Y (stop_md_move H.D H.I C h) H.I C c2 h
  look := fun H C hW hyi hy hT => lev_look H C c2 h9 hW hyi hy hT
  lead := fun H C h0 hW hyl hy hT lo => lev_lead_mid H C c2 h9 h0 hW hyl hy hT lo

end account

/-! ## The team and the states -/

section steps

variable {n m : ℕ} {x y w x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q g p : Fin n} {z : ℝ × ℝ} {ρ V M d : ℝ} {k : ℕ} {P : Finset (Fin n)} {b : Bool} {F : Fin n → Prop} {A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop}

/-- **The team**: `i` is the only follower with the colour of the leader, and there are two colours. -/
structure LevTm (col : Fin n → Fin m) (l i : Fin n) : Prop where
  il : i ≠ l
  eq : rr col i = rr col l
  two : ∀ j, j ≠ l → j ≠ i → rr col j + rr col i = 3

theorem LevTm.or (T : LevTm col l i) (h1 : j ≠ l) (h2 : j ≠ i) : ((rr col i : ℝ) = 1 ∧ (rr col j : ℝ) = 2) ∨ ((rr col i : ℝ) = 2 ∧ (rr col j : ℝ) = 1) := by
  have a := T.two j h1 h2
  have a1 : 1 ≤ rr col i := rk_pos (mem_palette col i)
  have a2 : 1 ≤ rr col j := rk_pos (mem_palette col j)
  have : (rr col i = 1 ∧ rr col j = 2) ∨ (rr col i = 2 ∧ rr col j = 1) := by omega
  exact this.imp (fun h => ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩) fun h => ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- **Before the row is left.**  `w` are the targets with another height for `i`: the place of `i` if it has not been called since the row (`b = false`), and the complete destination of its last call if it has (`b = true`).  For `w` the account
holds, and for the true targets it does not have to. -/
structure LevSt (A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l i : Fin n) (ρ : ℝ) (b : Bool) : Prop where
  ex : ∃ w V P q k, (∀ j, j ≠ i → w j = y j) ∧ LevCoreA A col x w e l ρ V P q k ∧ ((b = false ∧ w i = x i ∧ ρ - 1 / 10 ≤ (x i).2 ∧ ρ - 1 / 10 ≤ (y i).2 ∧ (y i).2 ≤ ρ) ∨
    (b = true ∧ (w i).1 = (x i).1 ∧ (w i).2 < ρ - 1 / 10 ∧ (w i).2 ≤ (y i).2 ∧ (y i).2 ≤ (x i).2))
  lo : ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2

/-- **`i` is too high**: it is above the level `V` of the account, which holds with `i` put on this level.  No follower is called any more. -/
structure LevDead (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l i : Fin n) (ρ : ℝ) : Prop where
  ex : ∃ V P q k, StopAcc col (levG x i V) (levG y i V) e l ρ V P q k ∧ V < (x i).2 ∧ V < (y i).2
  hi : (x i).2 ≤ ρ ∧ (y i).2 ≤ ρ
  lo : ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2

/-- **The final phase with the true account.** -/
def LevEndA (A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ : ℝ) : Prop :=
  (∃ V P q k, LevCoreA A col x y e l ρ V P q k) ∧ (x l).1 = 0 ∧ ∃ g M, Pat col x (fun j => j ≠ l ∧ j ≠ g) M ∧ StopTwo col y l g ρ

/-- `LevEndA` for `n ≤ 9`: **the final phase with the true account**, in which `stopped_final` applies. -/
abbrev LevEnd (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ : ℝ) : Prop := LevEndA (fun x y V _ => StopRy x y l ρ V) col x y e l ρ

/-- A follower that rests or has an old target, and is not `i`. -/
theorem lev_pin (I : StopAcc col x y e l ρ V P q k) (h7 : 7 ≤ n) (h9 : n ≤ 9) (i j : Fin n) : ∃ p, p ≠ l ∧ p ≠ i ∧ p ≠ j ∧ p ≠ q ∧ p ∉ P := by
  have hP := I.nr h9
  have h1 := Finset.card_insert_le l (insert i (insert j (insert q P)))
  have h2 := Finset.card_insert_le i (insert j (insert q P))
  have h3 := Finset.card_insert_le j (insert q P)
  have h4 := Finset.card_insert_le q P
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := insert l (insert i (insert j (insert q P)))) (t := (Finset.univ : Finset (Fin n))) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_insert, not_or] at hp
  exact ⟨p, hp⟩

/-- **On the middle column no call is pending.** -/
theorem level_mid (I : StopAcc col x y e l ρ V P q k) (h0 : (x l).1 = 0) : q = l := by
  rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
  · exact h
  · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)

/-- **No call comes from above the level while a call is pending**: the leader has been on the circle of the signals under `V` and has gone outwards, so it is outside the circle under every higher level. -/
theorem lev_over (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (hq : q ≠ l) (hg : g ≠ l) {Ξ : ℝ} {k' : ℕ} (hV : V < Ξ) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 Ξ (x g).1 k') : False := by
  obtain ⟨-, m1, m2, ⟨p, hp, hF⟩, -⟩ := I.ld.resolve_left fun h => hq h.1
  obtain ⟨a1, a2, -, -, -⟩ := C.facts hq m1 m2 hp
  obtain ⟨b1, -, -, -, b5⟩ := C.facts hg k1 k2 hs
  obtain ⟨c1, c2⟩ := hF.2 (by linarith)
  have h1 := sq_le_sq.2 c1
  unfold SevenOddHeld.rad at a1 b1
  nlinarith

/-- **No pattern has `i` in the band and a follower that rests or has an old target.** -/
theorem lev_nopat (T : LevTm col l i) (h1 : p ≠ l) (h2 : p ≠ i) (hP : Pat col x F M) (fi : F i) (fp : F p) (b1 : ρ - 1 / 10 ≤ (x i).2) (b2 : (x i).2 ≤ ρ) (hV : V ≤ ρ) (hp : (x p).2 ≤ V)
    (h : ρ - 1 / 10 ≤ (x p).2 ∨ (x p).2 = rowOf col V p) : False := by
  obtain ⟨a1, a2⟩ := hP.1 i fi
  obtain ⟨a3, a4⟩ := hP.1 p fp
  rw [row_eq] at h
  rcases T.or h1 h2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at a1 a2 <;> rw [r2] at a3 a4 h <;> rcases h with h | h <;> linarith

/-- The places of a pin of the account. -/
theorem lev_old (I : StopAcc col x y e l ρ V P q k) (h1 : p ≠ l) (h3 : p ≠ q) (h4 : p ∉ P) : ρ - 1 / 10 ≤ (x p).2 ∨ (x p).2 = rowOf col V p :=
  (I.gd p h1 h3 h4).imp (fun h => h.trans (I.fo p h1).2.1) fun h => h.2

/-- **A pattern without `i` has a follower that is exactly on its height.** -/
theorem lev_exact (C : Fix col x y e l) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : ∃ j, j ≠ l ∧ j ≠ i ∧ (x j).2 = M - rr col j := by
  by_contra hc
  push Not at hc
  have hn := C.hn
  have pick : ∀ d : ℕ, 1 ≤ d → 2 * d + 1 ≤ n → ∃ j, j ≠ l ∧ j ≠ i ∧ |(x j).1| = d := fun d d1 d2 => by
    obtain ⟨a, b, a1, b1, ab, a2, b2⟩ := SevenOddFinal.at_col C d1 d2
    by_cases h : a = i
    · exact ⟨b, b1, fun h' => ab (h.trans h'.symm), b2⟩
    · exact ⟨a, a1, h, a2⟩
  obtain ⟨a, a1, a2, a3⟩ := pick 1 le_rfl (by omega)
  obtain ⟨b, b1, b2, b3⟩ := pick 2 (by norm_num) (by omega)
  have := hP.2 a b ⟨a1, a2⟩ ⟨b1, b2⟩ (hc a a1 a2) (hc b b1 b2)
  rw [a3, b3] at this
  norm_num at this

/-- **`i` can only rise in the band**, at most to the highest place of the others, and it goes all the way or at least `d`. -/
theorem lev_rise (C : Fix col x y e l) (T : LevTm col l i) (c2 : (palette col).card = 2) (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x i d z) (hz : z ≠ x i)
    (b1 : ρ - 1 / 10 ≤ (x i).2) (b2 : (x i).2 ≤ ρ) (h1 : p ≠ l) (h2 : p ≠ i) (b3 : ρ - 1 / 10 ≤ (x p).2) (b4 : (x p).2 ≤ ρ) :
    (x i).2 < z.2 ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ z.2 ≤ (x j).2 ∧ (∀ a, a ≠ l → a ≠ i → (x a).2 ≤ (x j).2) ∧ (z.2 = (x j).2 ∨ (x i).2 + d ≤ z.2) := by
  rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 T.il hW (look_of hT) with h | ⟨M, k, L⟩
  · exact absurd h hz
  rcases goal C T.il hW hT hz with ⟨-, M', k', k1', k2', hP', hown', -, hg⟩ | ⟨h, -⟩
  swap
  · exact absurd h0 h
  have rk : ∀ a, a ≠ l → a ≠ i → rr col a = rr col p := fun a a1 a2 => by have := T.two a a1 a2; have := T.two p h1 h2; omega
  have lvl : ∀ {M : ℝ} {k : ℕ}, 1 ≤ k → k ≤ (palette col).card → Pat col x (fun j => j ≠ l ∧ j ≠ i) M → M - k - 1 / 4 ≤ (x i).2 → (x i).2 ≤ M - k → k = rr col p := fun {M k} k1 k2 hP g1 g2 => by
    obtain ⟨g3, g4⟩ := hP.1 p ⟨h1, h2⟩
    rw [c2] at k2
    have hk : k = 1 ∨ k = 2 := by omega
    rcases T.or h1 h2 with ⟨-, r2⟩ | ⟨-, r2⟩
    · have r2' : rr col p = 2 := by exact_mod_cast r2
      rcases hk with rfl | rfl
      · rw [r2] at g3 g4; push_cast at g1 g2; linarith
      · exact r2'.symm
    · have r2' : rr col p = 1 := by exact_mod_cast r2
      rcases hk with rfl | rfl
      · exact r2'.symm
      · rw [r2] at g3 g4; push_cast at g1 g2; linarith
  have e1 := lvl L.k1 L.k2 L.pat L.own.1 L.own.2
  have e2 := lvl k1' k2' hP' hown'.1 hown'.2
  obtain ⟨j, j1, j2, j3⟩ := lev_exact C L.pat
  obtain ⟨j', j1', j2', j3'⟩ := lev_exact C hP'
  have top : ∀ {M : ℝ}, Pat col x (fun j => j ≠ l ∧ j ≠ i) M → ∀ a, a ≠ l → a ≠ i → (x a).2 ≤ M - rr col p := fun hP a a1 a2 => by rw [← rk a a1 a2]; exact (hP.1 a ⟨a1, a2⟩).2
  rw [rk j j1 j2] at j3
  rw [rk j' j1' j2'] at j3'
  have hM : M = M' := by linarith [top hP' j j1 j2, top L.pat j' j1' j2']
  subst hM
  obtain ⟨n1, n2⟩ := L.new
  obtain ⟨o1, o2⟩ := L.own
  rw [e1] at n1 n2 o1 o2
  rw [e2] at hg
  have hge : (x i).2 ≤ z.2 := not_lt.1 fun h => by
    have := (L.down h).1
    have := T.two p h1 h2
    have := T.eq
    omega
  have hlt : (x i).2 < z.2 := lt_of_le_of_ne hge fun h => hz (Prod.ext L.side h.symm)
  refine ⟨hlt, j, j1, j2, by rw [j3]; exact n2, fun a a1 a2 => by rw [j3]; exact top L.pat a a1 a2, ?_⟩
  rcases hg with h | h | h
  · exact .inl (by rw [j3]; exact h)
  · linarith
  · right
    by_contra hc
    push Not at hc
    have t := mul_self_lt_mul_self (by linarith : 0 ≤ z.2 - (x i).2) (by linarith : z.2 - (x i).2 < d)
    linarith [(by ring : (z.2 - (x i).2) ^ 2 = (z.2 - (x i).2) * (z.2 - (x i).2)), sq d, (by ring : d * d = d ^ 2)]

/-- **A call, and its complete destination.** -/
theorem lev_call (C : Fix col x y e l) (c2 : (palette col).card = 2) (hd : 0 < d) (h0 : (x l).1 ≠ 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hg : g ≠ l) (hT : Turn col x g d z) (hz : z ≠ x g) :
    ∃ (z' : ℝ × ℝ) (Ξ : ℝ) (k : ℕ), Turn col x g 10 z' ∧ z'.1 = (x g).1 ∧ z'.2 = Ξ - k - 1 / 2 ∧ 1 ≤ k ∧ k ≤ 2 ∧ z'.2 ≤ z.2 ∧ z.2 < (x g).2 ∧ z.1 = (x g).1 ∧ (z.2 = Ξ - k - 1 / 2 ∨ z.2 ≤ (x g).2 - d) ∧
      (∀ j, j ≠ l → j ≠ g → Gd col x Ξ j) ∧ (x g).2 ≤ Ξ ∧ Ξ < (x l).2 + 1 / 3 ∧ (x l).2 < Ξ := by
  obtain ⟨Ξ, k, k1, k2, hs, hG, -, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hg (look_of hT) hz
  obtain ⟨-, f2, f3, -, -⟩ := C.facts hg k1 k2 hs
  have hlt : z.2 < (x g).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
  have lev : ∀ {Ξ' : ℝ} {k' : ℕ}, 1 ≤ k' → k' ≤ (palette col).card → x l = sig n (palette col).card 0 Ξ' (x g).1 k' → k' = k ∧ Ξ' = Ξ := fun h1 h2 h3 => by
    obtain ⟨-, rfl⟩ := C.dec hg hg k1 k2 h1 h2 hs h3
    exact ⟨rfl, sig_level (h3.symm.trans hs)⟩
  have how : ∀ {d' : ℝ} {z' : ℝ × ℝ}, Turn col x g d' z' → z' ≠ x g → z'.2 = row Ξ k ∨ d' ^ 2 ≤ (z'.2 - (x g).2) ^ 2 := fun hT' hz' => by
    rcases goal C hg hW hT' hz' with ⟨h, -⟩ | ⟨-, Ξ', k', k1', k2', hs', h⟩
    · exact absurd h h0
    · obtain ⟨rfl, rfl⟩ := lev k1' k2' hs'; exact h
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast k2.trans c2.le
  have er : row Ξ k = Ξ - k - 1 / 2 := by unfold row; ring
  obtain ⟨Q, σ, β, s, hσ, hQ, hst, -, -, hz1, -⟩ := id hT
  obtain ⟨z', hz'⟩ : ∃ z', z' = partWay (x g) (s.1, s.2 + (x g).2) 1 := ⟨_, rfl⟩
  have hT' : Turn col x g 10 z' := ⟨Q, σ, 1, s, hσ, hQ, hst, zero_le_one, le_rfl, hz', .inl rfl⟩
  have hne : z' ≠ x g := fun h => hz (by
    have h' := hz'.symm.trans h
    have h1 : (x g).1 + 1 * (s.1 - (x g).1) = (x g).1 := congrArg Prod.fst h'
    have h3 : (x g).2 + 1 * (s.2 + (x g).2 - (x g).2) = (x g).2 := congrArg Prod.snd h'
    have : ((s.1, s.2 + (x g).2) : ℝ × ℝ) = x g := Prod.ext (by show s.1 = _; linarith) (by show s.2 + (x g).2 = _; linarith)
    rw [hz1, this]; exact mix_self _ _)
  obtain ⟨Ξ', k', k1', k2', hs', -, -, -, -, y1, y2, y3⟩ := nearer C hW h0 hg (look_of hT') hne
  obtain ⟨rfl, rfl⟩ := lev k1' k2' hs'
  have e2 : z'.2 = row Ξ' k' := (how hT' hne).resolve_right fun h => by
    have t1 : 0 ≤ (x g).2 - z'.2 := by linarith
    have t2 : (x g).2 - z'.2 ≤ 5 / 2 := by linarith
    linarith [mul_nonneg t1 (sub_nonneg.2 t2), (by ring : (z'.2 - (x g).2) ^ 2 = ((x g).2 - z'.2) * ((x g).2 - z'.2))]
  exact ⟨z', Ξ', k', hT', y1, e2.trans er, k1, k2.trans c2.le, e2 ▸ z2, hlt, z1, by rw [← er]; exact (how hT hz).imp_right fun h => SevenOddReach.lower hd hlt h, hG, r2, by linarith, f2⟩

/-- **`i` with a low complete destination and the leader on the middle column is not above its row**, if all others have old targets. -/
theorem lev_side (S : Sid col x w l ρ) (C : Fix col x y e l) (T : LevTm col l i) (h0 : (x l).1 = 0) (hw : (w i).2 < ρ - 1 / 10) (old : ∀ j, j ≠ l → j ≠ i → ρ - 1 / 10 ≤ (x j).2) : (x i).2 ≤ rowOf col ρ i := by
  by_contra hc
  obtain ⟨s1, s2⟩ := S i T.il hw (not_le.1 hc)
  by_cases h : |(x i).1| = 1
  · have := (s2 h).1; rw [h0, zero_mul] at this; exact lt_irrefl _ this
  · obtain ⟨a, -, a1, -, -, a3, -⟩ := SevenOddLarge.beside C
    have := s1 a a1 (by rw [a3]; exact lt_of_le_of_ne (SevenOddLarge.one_of C T.il) (Ne.symm h))
    rw [row_eq] at this
    linarith [old a a1 fun h' => h (h' ▸ a3), rr_one col a]

/-- `Fix` for the changed targets. -/
theorem LevSt.fix (C : Fix col x y e l) (hw : ∀ j, j ≠ i → w j = y j) (h : (w i).1 = (x i).1) (hi : i ≠ l) : Fix col x w e l :=
  lev_fix C (fun _ => rfl) fun j => by
    by_cases hj : j = i
    · rw [hj, h, C.yx hi]
    · rw [hw j hj]

/-- **The true account**, if `i` rests or has been called. -/
theorem LevSt.real (S : LevSt A col x y e l i ρ b) (Z : LevSys A col e l ρ) (C : Fix col x y e l) (hi : i ≠ l) (h : b = true ∨ y i = x i) : ∃ V P q k, LevCoreA A col x y e l ρ V P q k := by
  obtain ⟨w, V, P, q, k, hw, H, h' | ⟨-, h1, -, h3, h4⟩⟩ := S.ex
  · have : w = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h'.2.1, h.resolve_left (by rw [h'.1]; decide)]
      · exact hw j hj
    exact ⟨V, P, q, k, this ▸ H⟩
  · exact ⟨V, P, q, k, lev_raise Z H hi (fun j hj => (hw j hj).symm) ((C.yx hi).trans h1.symm) h3 h4⟩

/-- **A pattern with `i` in it**: only after `i` has been called, and then the true account holds. -/
theorem LevSt.pat (S : LevSt A col x y e l i ρ b) (Z : LevSys A col e l ρ) (C : Fix col x y e l) (T : LevTm col l i) (h0 : (x l).1 = 0) (hg : g ≠ i) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ g) M) : LevEndA A col x y e l ρ := by
  obtain ⟨w, V, P, q, k, hw, H, ⟨-, h1, h2, -⟩ | ⟨h1, -⟩⟩ := S.ex
  · have Cw := LevSt.fix C hw (by rw [h1]) T.il
    obtain ⟨p, p1, p2, p3, p5⟩ := Z.pin H.I Cw i g
    have p4 : p ≠ q := by rw [level_mid H.I h0]; exact p1
    exact (lev_nopat T p1 p2 hP ⟨T.il, hg.symm⟩ ⟨p1, p3⟩ h2 ((H.I.fo i T.il).2.2.trans (H.I.top Cw)) (H.I.top Cw) (H.I.fo p p1).2.2 (lev_old H.I p1 p4 p5)).elim
  · refine ⟨S.real Z C T.il (.inl h1), h0, g, M, hP, .inl ?_⟩
    obtain ⟨p, p1, p2, p3⟩ := SevenSpanOdd.fourth C.hn l i g
    refine ⟨i, p, T.il, hg.symm, p1, p3, fun h => ?_⟩
    have := T.two p p1 p2
    omega

/-- **A move.** -/
theorem LevSt.move (S : LevSt A col x y e l i ρ b) (Z : LevSys A col e l ρ) (C : Fix col x y e l) (C' : Fix col x' y e l) (T : LevTm col l i) (h : Mv x y x') : LevDead col x' y e l i ρ ∨ LevSt A col x' y e l i ρ b := by
  have lo' : ρ - 43 / 5 ≤ (x' l).2 ∧ ρ - 43 / 5 ≤ (y l).2 := ⟨h.ge S.lo.1 S.lo.2, S.lo.2⟩
  have e1 : (x' i).1 = (x i).1 := C.same C' T.il
  obtain ⟨w, V, P, q, k, hw, H, ⟨hb, h1, h2, h3, h4⟩ | ⟨hb, h1, h2, h3, h4⟩⟩ := S.ex
  · have Cw := LevSt.fix C hw (by rw [h1]) T.il
    have hr := H.I.top Cw
    have hxi := (H.I.fo i T.il).2.2.trans hr
    let x₁ : Fin n → ℝ × ℝ := Function.update x' i (x i)
    have s1 : x₁ i = x i := Function.update_self _ _ _
    have o1 : ∀ j, j ≠ i → x₁ j = x' j := fun j hj => Function.update_of_ne hj _ _
    have C₁ : Fix col x₁ w e l := lev_fix C' (fun j => by
      by_cases hj : j = i
      · rw [hj, s1, e1]
      · rw [o1 j hj]) fun j => by
      by_cases hj : j = i
      · rw [hj, h1, C.yx T.il]
      · rw [hw j hj]
    have m1 : Mv x w x₁ := fun j => by
      by_cases hj : j = i
      · exact ⟨0, le_rfl, zero_le_one, by rw [hj, s1, h1, mix_self]⟩
      · rw [o1 j hj, hw j hj]; exact h j
    let w' : Fin n → ℝ × ℝ := Function.update w i (x' i)
    have s2 : w' i = x' i := Function.update_self _ _ _
    have o2 : ∀ j, j ≠ i → w' j = w j := fun j hj => Function.update_of_ne hj _ _
    have a1 : ρ - 1 / 10 ≤ (x' i).2 := h.ge h2 h3
    rcases lev_swap Z (x₂ := x') (y₂ := w') (H.move Z Cw m1 C₁) C₁ T.il (by rw [s1]; exact h2) (fun j hj => (o1 j hj).symm) o2 (by rw [s1, e1]) (by rw [s2]; exact a1) (by rw [s2]) with H' | ⟨V', v1, v2, I'⟩
    · exact .inr ⟨⟨w', V, P, q, k, fun j hj => (o2 j hj).trans (hw j hj), H', .inl ⟨hb, s2, a1, h3, h4⟩⟩, lo'⟩
    · rw [s1] at v2
      have up : (x' i).2 ≤ (y i).2 := by
        by_contra hc
        exact absurd (h.le le_rfl (h.lt (not_le.1 hc)).le) (not_le.2 v2)
      have : levG w' i V' = levG y i V' := funext fun j => by
        by_cases hj : j = i
        · rw [hj, levG_self, levG_self, s2, e1, C.yx T.il]
        · rw [levG_ne _ hj, levG_ne _ hj, o2 j hj, hw j hj]
      rw [this] at I'
      exact .inl ⟨⟨V', P, q, k, I', v1, v1.trans_le up⟩, ⟨h.le hxi h4, h4⟩, lo'⟩
  · right
    have Cw := LevSt.fix C hw h1 T.il
    have C₁ : Fix col x' w e l := LevSt.fix C' hw (h1.trans e1.symm) T.il
    have m1 : Mv x w x' := fun j => by
      by_cases hj : j = i
      · rw [hj]
        obtain ⟨β, b0, b1, hβ⟩ := h i
        by_cases hne : (x i).2 = (w i).2
        · have : y i = x i := Prod.ext (C.yx T.il) (by linarith)
          exact ⟨0, le_rfl, zero_le_one, by rw [hβ, this, mix_self]; unfold partWay; ext <;> simp⟩
        · have pos : 0 < (x i).2 - (w i).2 := by
            have := lt_of_le_of_ne (h3.trans h4) (Ne.symm hne); linarith
          refine ⟨β * (((x i).2 - (y i).2) / ((x i).2 - (w i).2)), mul_nonneg b0 (div_nonneg (by linarith) pos.le), ?_, ?_⟩
          · have : ((x i).2 - (y i).2) / ((x i).2 - (w i).2) ≤ 1 := (div_le_one pos).2 (by linarith)
            nlinarith [div_nonneg (by linarith : 0 ≤ (x i).2 - (y i).2) pos.le]
          · rw [hβ]
            unfold partWay
            refine Prod.ext ?_ ?_
            · simp only; rw [h1, C.yx T.il]; ring
            · simp only; field_simp; ring
      · rw [hw j hj]; exact h j
    exact ⟨⟨w, V, P, q, k, hw, H.move Z Cw m1 C₁, .inr ⟨hb, h1.trans e1.symm, h2, h3, h.ge h4 le_rfl⟩⟩, lo'⟩

/-- What counts the calls: the targets of the others above `ρ - 1/10`, and the target of `i`. -/
def levPot (y : Fin n → ℝ × ℝ) (l i : Fin n) (ρ : ℝ) (b : Bool) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ l ∧ j ≠ i), ((y j).2 - (ρ - 1 / 10)) + if b = true then (y i).2 - (ρ - 13 / 5) else ρ - (y i).2 + 4

/-- **A complete event of `i`**: it rises to the highest place of the others, or it is called down to the row of a level on which all others are. -/
def LevFull (x : Fin n → ℝ × ℝ) (l i : Fin n) (b : Bool) (z : ℝ × ℝ) : Prop :=
  (b = false ∧ (x i).2 < z.2 ∧ (∃ j, j ≠ l ∧ j ≠ i ∧ z.2 = (x j).2) ∧ ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ z.2) ∨
  (b = true ∧ z.2 < (x i).2 ∧ ∃ (Ξ : ℝ) (k : ℕ), (∀ j, j ≠ l → j ≠ i → (x j).2 = Ξ) ∧ z.2 = Ξ - k - 1 / 2)

/-- **What one event does** to the targets of the followers: one of the others gets low, or the count falls, or at most `i` has a complete event. -/
def LevNews (x y x' y' : Fin n → ℝ × ℝ) (l i : Fin n) (ρ d : ℝ) (b b' : Bool) : Prop :=
  (∃ j, j ≠ l ∧ j ≠ i ∧ (y' j).2 < ρ - 1 / 10) ∨ levPot y' l i ρ b' ≤ levPot y l i ρ b - min d 1 ∨
    (b' = b ∧ (∀ j, j ≠ l → j ≠ i → y' j = y j) ∧ (y' i = y i ∨ (y i = x i ∧ x' = x ∧ LevFull x l i b (y' i))))

theorem lev_pot_one (hj : j ≠ l) (hi : j ≠ i) (hy : ∀ a, a ≠ j → y' a = y a) (h : (y' j).2 ≤ (y j).2 - d) : levPot y' l i ρ b ≤ levPot y l i ρ b - min d 1 := by
  have hm : j ∈ Finset.univ.filter (fun j => j ≠ l ∧ j ≠ i) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hi⟩
  unfold levPot
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm, hy i hi.symm, Finset.sum_congr rfl fun a ha => by rw [hy a (Finset.ne_of_mem_erase ha)]]
  linarith [min_le_left d 1]

theorem lev_pot_i {b' : Bool} (hy : ∀ a, a ≠ i → y' a = y a) (h : (if b' = true then (y' i).2 - (ρ - 13 / 5) else ρ - (y' i).2 + 4) ≤ (if b = true then (y i).2 - (ρ - 13 / 5) else ρ - (y i).2 + 4) - min d 1) :
    levPot y' l i ρ b' ≤ levPot y l i ρ b - min d 1 := by
  unfold levPot
  rw [Finset.sum_congr rfl fun a ha => by rw [hy a (Finset.mem_filter.1 ha).2.2]]
  linarith

/-- **Every event before the row is left.** -/
theorem LevSt.step (S : LevSt A col x y e l i ρ b) (Z : LevSys A col e l ρ) (C : Fix col x y e l) (C' : Fix col x' y' e l) (T : LevTm col l i) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' d) :
    LevDead col x' y' e l i ρ ∨ LevEndA A col x y e l ρ ∨ ∃ b', LevSt A col x' y' e l i ρ b' ∧ (∀ j, j ≠ l → j ≠ i → (y' j).2 ≤ (y j).2) ∧ LevNews x y x' y' l i ρ d b b' := by
  have c2 := Z.c2
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · exact (S.move Z C C' T H).imp_right fun h => .inr ⟨b, h, fun _ _ _ => le_rfl, .inr (.inr ⟨rfl, fun _ _ _ => rfl, .inl rfl⟩)⟩
  right
  by_cases hz : y' g = x' g
  · have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]
    exact .inr ⟨b, S, fun _ _ _ => le_rfl, .inr (.inr ⟨rfl, fun _ _ _ => rfl, .inl rfl⟩)⟩
  obtain ⟨w, V, P, q, k, hw, H, ty⟩ := id S.ex
  have w1 : (w i).1 = (x' i).1 := by rcases ty with h | h; exacts [by rw [h.2.1], h.2.1]
  have Cw := LevSt.fix C hw w1 T.il
  have hρ := H.I.top Cw
  have xl := H.I.xl.1
  by_cases hgi : g = i
  · subst hgi
    have same : ∀ j, j ≠ l → j ≠ g → (y' j).2 ≤ (y j).2 := fun j _ h => by rw [hy j h]
    have lo' : ρ - 43 / 5 ≤ (x' l).2 ∧ ρ - 43 / 5 ≤ (y' l).2 := by rw [hy l T.il.symm]; exact S.lo
    by_cases h0 : (x' l).1 = 0
    · -- the leader is on the middle column
      by_cases low : ∃ j, j ≠ l ∧ j ≠ g ∧ (y j).2 < ρ - 1 / 10
      · rcases goal C T.il hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
        · exact .inl ⟨S.real Z C T.il (.inr hyg), h0, g, M, h, .inr low⟩
        · exact absurd h0 h
      push Not at low
      have old : ∀ j, j ≠ l → j ≠ g → ρ - 1 / 10 ≤ (x' j).2 := fun j j1 j2 => by
        have := (H.I.fo j j1).2.1; rw [hw j j2] at this; exact (low j j1 j2).trans this
      obtain ⟨p, p1, p2, -⟩ := SevenSpanOdd.fourth C.hn l g g
      rcases ty with ⟨rfl, t1, t2, t3, t4⟩ | ⟨rfl, t1, t2, t3, t4⟩
      · obtain ⟨u1, j, j1, j2, u2, u3, u4⟩ := lev_rise C T c2 h0 hW hT hz t2 ((H.I.fo g T.il).2.2.trans hρ) p1 p2 (old p p1 p2) ((H.I.fo p p1).2.2.trans hρ)
        refine .inr ⟨false, ⟨⟨w, V, P, q, k, fun j hj => (hw j hj).trans (hy j hj).symm, H, .inl ⟨rfl, t1, t2, t2.trans u1.le, u2.trans ((H.I.fo j j1).2.2.trans hρ)⟩⟩, lo'⟩, same, .inr ?_⟩
        rcases u4 with u4 | u4
        · exact .inr ⟨rfl, fun j _ h => hy j h, .inr ⟨hyg, rfl, .inl ⟨rfl, u1, ⟨j, j1, j2, u4⟩, by rw [u4]; exact u3⟩⟩⟩
        · refine .inl (lev_pot_i hy ?_)
          simp only [Bool.false_eq_true, ite_false]
          rw [hyg]; linarith [min_le_left d 1]
      · exfalso
        have a1 := lev_side H.S C T h0 t2 old
        rw [row_eq] at a1
        rcases goal C T.il hW hT hz with ⟨-, M, k', k1, k2, h, h', -⟩ | ⟨h, -⟩
        · have a2 := (h.1 p ⟨p1, p2⟩).2
          have hk : (k' : ℝ) ≤ 2 := by exact_mod_cast k2.trans c2.le
          have := old p p1 p2
          rcases T.or p1 p2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at a1 <;> rw [r2] at a2 <;> linarith [h'.1]
        · exact absurd h0 h
    · -- a call of `i`
      right
      obtain ⟨z', Ξ, k', hT', z1, z2, k1, k2, z3, z4, z5, z6, hG, z7, z8, z9⟩ := lev_call C c2 hd h0 hW T.il hT hz
      have hk1 : (1 : ℝ) ≤ k' := by exact_mod_cast k1
      let w₂ : Fin n → ℝ × ℝ := Function.update w g (x' g)
      have s1 : w₂ g = x' g := Function.update_self _ _ _
      have o1 : ∀ j, j ≠ g → w₂ j = w j := fun j hj => Function.update_of_ne hj _ _
      have H₂ : LevCoreA A col x' w₂ e l ρ V P q k := lev_raise Z H T.il o1 (by rw [s1, w1]) (by rw [s1]; exact (H.I.fo g T.il).2.1) (by rw [s1])
      have C₂ : Fix col x' w₂ e l := LevSt.fix C (fun j hj => (o1 j hj).trans (hw j hj)) (by rw [s1]) T.il
      let w₃ : Fin n → ℝ × ℝ := Function.update w g z'
      have s3 : w₃ g = z' := Function.update_self _ _ _
      have o3 : ∀ j, j ≠ g → w₃ j = w j := fun j hj => Function.update_of_ne hj _ _
      obtain ⟨V', P', q', k'', H₃⟩ := (Z.look (y' := w₃) H₂ C₂ hW s1 (fun j hj => (o3 j hj).trans (o1 j hj).symm) (by rw [s3]; exact hT')).resolve_left fun h => h0 h.1
      have S' : LevSt A col x' y' e l g ρ true := ⟨⟨w₃, V', P', q', k'', fun j hj => (o3 j hj).trans ((hw j hj).trans (hy j hj).symm), H₃, .inr ⟨rfl, by rw [s3]; exact z1, by rw [s3, z2]; linarith, by rw [s3]; exact z3, z4.le⟩⟩, lo'⟩
      by_cases low : ∃ j, j ≠ l ∧ j ≠ g ∧ (y' j).2 < ρ - 1 / 10
      · exact ⟨true, S', same, .inl low⟩
      push Not at low
      refine ⟨true, S', same, .inr ?_⟩
      rcases ty with ⟨rfl, t1, t2, t3, t4⟩ | ⟨rfl, t1, t2, t3, t4⟩
      · refine .inl (lev_pot_i hy ?_)
        simp only [Bool.false_eq_true, ite_false, ite_true]
        rw [hyg] at t4 ⊢
        linarith [min_le_right d 1]
      · rcases z6 with z6 | z6
        · refine .inr ⟨rfl, fun j _ h => hy j h, .inr ⟨hyg, rfl, .inr ⟨rfl, z4, Ξ, k', fun j j1 j2 => (hG j j1 j2).resolve_right fun h => ?_, z6⟩⟩⟩
          rw [row_eq] at h
          have a1 := low j j1 j2
          have a2 := (H.I.fo j j1).2.1
          rw [hw j j2, ← hy j j2] at a2
          linarith [rr_one col j]
        · refine .inl (lev_pot_i hy ?_)
          simp only [ite_true]
          rw [hyg]; linarith [min_le_left d 1]
  -- the leader or one of the others
  have hyi : y' i = y i := hy i (Ne.symm hgi)
  let w' : Fin n → ℝ × ℝ := Function.update w g (y' g)
  have s1 : w' g = y' g := Function.update_self _ _ _
  have o1 : ∀ j, j ≠ g → w' j = w j := fun j hj => Function.update_of_ne hj _ _
  have hwg : w g = x' g := (hw g hgi).trans hyg
  have off : ∀ j, j ≠ i → w' j = y' j := fun j hj => by
    by_cases h : j = g
    · rw [h, s1]
    · rw [o1 j h, hw j hj, hy j h]
  have hT' : Turn col x' g d (w' g) := by rw [s1]; exact hT
  have mk : (∃ V' P' q' k', LevCoreA A col x' w' e l ρ V' P' q' k') → ρ - 43 / 5 ≤ (y' l).2 → LevSt A col x' y' e l i ρ b := fun ⟨V', P', q', k', H'⟩ h =>
    ⟨⟨w', V', P', q', k', off, H', by rw [o1 i (Ne.symm hgi), hyi]; exact ty⟩, S.lo.1, h⟩
  by_cases hgl : g = l
  · subst hgl
    have fin : LevSt A col x' y' e g i ρ b → ∃ b', LevSt A col x' y' e g i ρ b' ∧ (∀ j, j ≠ g → j ≠ i → (y' j).2 ≤ (y j).2) ∧ LevNews x' y x' y' g i ρ d b b' := fun h =>
      ⟨b, h, fun j j1 _ => by rw [hy j j1], .inr (.inr ⟨rfl, fun j j1 _ => hy j j1, .inl hyi⟩)⟩
    by_cases h0 : (x' g).1 = 0
    · rcases Z.lead H Cw h0 hW hwg o1 hT' S.lo.1 with ⟨M, h⟩ | ⟨h, h'⟩
      · exact .inl (S.pat Z C T h0 hgi (h.mono fun j hj => hj.1))
      · exact .inr (fin (mk h' (by rw [← s1]; exact h)))
    · refine .inr (fin (mk ((Z.look H Cw hW hwg o1 hT').resolve_left fun h => h0 h.1) ?_))
      exact stop_deep (fun j hj => by obtain ⟨f1, f2, -⟩ := H.I.fo j hj; linarith [H.I.lv]) C c2 (fun h => h0 h.1) hW hT S.lo.1
  · by_cases h0 : (x' l).1 = 0
    · rcases goal C hgl hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
      · exact .inl (S.pat Z C T h0 hgi h)
      · exact absurd h0 h
    · right
      obtain ⟨z', Ξ, k', -, -, -, k1, -, -, z4, -, z6, -, -, z8, -⟩ := lev_call C c2 hd h0 hW hgl hT hz
      have hk1 : (1 : ℝ) ≤ k' := by exact_mod_cast k1
      refine ⟨b, mk ((Z.look H Cw hW hwg o1 hT').resolve_left fun h => h0 h.1) (by rw [hy l (Ne.symm hgl)]; exact S.lo.2), fun j j1 _ => ?_, ?_⟩
      · by_cases h : j = g
        · rw [h, hyg]; exact z4.le
        · rw [hy j h]
      · rcases z6 with z6 | z6
        · exact .inl ⟨g, hgl, hgi, by linarith⟩
        · exact .inr (.inl (lev_pot_one hgl hgi hy (by rw [hyg]; exact z6)))

/-- **A leader on a complete break is low.** -/
theorem lev_wait (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (hf : ∀ j, j ≠ l → (x' j).1 = (x j).1) (hl : x' l = x l) (hx : ∀ j, j ≠ l → (x j).2 < (x l).2 - 1 / 10 → (x' j).2 < (x l).2 - 1 / 10)
    (h : ∃ h, WaitAt n (Finset.univ.image x') h) (hy : ∀ j, j ≠ l → ρ - 13 / 5 ≤ (y' j).2) (hy' : y' l = y l) : Settled x' y' := by
  have h1x : ∀ j, (x' j).1 = (x j).1 := fun j => by
    by_cases hj : j = l
    · rw [hj, hl]
    · exact hf j hj
  have C' : Fix col x' y e l := lev_fix C h1x fun _ => rfl
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C'.hl
  rw [offs_mid, hl] at h1
  rw [hl] at h2
  have hy1 := (I.sides C).2 h1.ge
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ ρ - 6 := by
    rcases I.bk (.inl h1.le) with h' | ⟨-, j, hj, h'⟩ | ⟨h', -, h''⟩
    · exact absurd hy1 (not_le.2 h')
    · have := h3 j (C'.inn hj); have := hx j hj h'; linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C'.ld hb
  refine ⟨⟨by rw [offs_mid, hl]; exact h1, by rw [offs_mid, hy']; exact key.1⟩, fun f hf => ⟨by rw [hl, h2]; exact h3 f hf, ?_⟩⟩
  have := hy f ((foll_iff C'.ho C'.hn C'.hc C'.hl).1 hf)
  rw [hl]; linarith [key.2]

/-- The followers' targets are not too low. -/
theorem LevSt.foll (S : LevSt A col x y e l i ρ b) (C : Fix col x y e l) (hi : i ≠ l) : ((x l).2 ≤ ρ ∧ (y l).2 ≤ ρ) ∧ ∀ j, j ≠ l → (ρ - 13 / 5 ≤ (x j).2 ∧ (x j).2 ≤ ρ) ∧ ρ - 13 / 5 ≤ (y j).2 ∧ (y j).2 ≤ ρ := by
  obtain ⟨w, V, P, q, k, hw, H, ty⟩ := S.ex
  have w1 : (w i).1 = (x i).1 := by rcases ty with h | h; exacts [by rw [h.2.1], h.2.1]
  have hρ := H.I.top (LevSt.fix C hw w1 hi)
  have hv := H.I.lv
  refine ⟨by have := H.I.xl; rwa [hw l hi.symm] at this, fun j hj => ?_⟩
  obtain ⟨f1, f2, f3⟩ := H.I.fo j hj
  by_cases h : j = i
  · subst h
    rcases ty with ⟨-, t1, t2, t3, t4⟩ | ⟨-, t1, t2, t3, t4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [hw j h] at f1 f2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem LevSt.settled (S : LevSt A col x y e l i ρ b) (C : Fix col x y e l) (hi : i ≠ l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  have F := (S.foll C hi).2
  obtain ⟨w, V, P, q, k, hw, H, ty⟩ := S.ex
  have w1 : (w i).1 = (x i).1 := by rcases ty with h | h; exacts [by rw [h.2.1], h.2.1]
  exact lev_wait H.I (LevSt.fix C hw w1 hi) (fun _ _ => rfl) rfl (fun _ _ h => h) h (fun j hj => (F j hj).2.1) (hw l hi.symm).symm

/-! ## The dead state -/

theorem LevDead.foll (D : LevDead col x y e l i ρ) (C : Fix col x y e l) (hi : i ≠ l) : ((x l).2 ≤ ρ ∧ (y l).2 ≤ ρ) ∧ ∀ j, j ≠ l → (ρ - 13 / 5 ≤ (x j).2 ∧ (x j).2 ≤ ρ) ∧ ρ - 13 / 5 ≤ (y j).2 ∧ (y j).2 ≤ ρ := by
  obtain ⟨V, P, q, k, I, v1, v2⟩ := D.ex
  have hρ := I.top (lev_fix C (levG_one V) (levG_one V))
  have hv := I.lv
  refine ⟨by have := I.xl; rwa [levG_ne V hi.symm, levG_ne V hi.symm] at this, fun j hj => ?_⟩
  by_cases h : j = i
  · subst h
    refine ⟨⟨?_, D.hi.1⟩, ?_, D.hi.2⟩ <;> linarith
  · obtain ⟨f1, f2, f3⟩ := I.fo j hj
    rw [levG_ne V h] at f1 f2 f3
    rw [levG_ne V h] at f2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem LevDead.settled (D : LevDead col x y e l i ρ) (C : Fix col x y e l) (hi : i ≠ l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  have F := D.foll C hi
  obtain ⟨V, P, q, k, I, v1, v2⟩ := D.ex
  refine lev_wait I (lev_fix C (levG_one V) (levG_one V)) (fun j _ => (levG_one V j).symm) (levG_ne V hi.symm).symm (fun j hj h' => ?_) h (fun j hj => (F.2 j hj).2.1) (levG_ne V hi.symm).symm
  by_cases hj' : j = i
  · subst hj'
    rw [levG_self, levG_ne V hi.symm] at h'
    have : V < (x l).2 - 1 / 10 := h'
    linarith [I.lv, F.1.1]
  · rwa [levG_ne V hj'] at h'

/-- **In the dead state no follower gets a new target.** -/
theorem LevDead.step (D : LevDead col x y e l i ρ) (Z : LevSys A col e l ρ) (C : Fix col x y e l) (C' : Fix col x' y' e l) (T : LevTm col l i) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' d) :
    LevDead col x' y' e l i ρ ∧ ∀ j, j ≠ l → y' j = y j := by
  have c2 := Z.c2
  have F := D.foll C T.il
  obtain ⟨V, P, q, k, I, v1, v2⟩ := D.ex
  have CG := lev_fix C (levG_one (x := x) (i := i) V) (levG_one (x := y) (i := i) V)
  have hρ := I.top CG
  have hv := I.lv
  have xi := D.hi.1
  have xle : ∀ a, a ≠ l → a ≠ i → (x a).2 ≤ V := fun a a1 a2 => by have := (I.fo a a1).2.2; rwa [levG_ne V a2] at this
  have pin : ∀ g, (q = l ∨ g = l ∨ g = i) → ∃ p, p ≠ l ∧ p ≠ i ∧ p ≠ g ∧ (x p).2 ≤ V ∧ (ρ - 1 / 10 ≤ (x p).2 ∨ (x p).2 = rowOf col V p) := fun g hg => by
    obtain ⟨p, p1, p2, p3, p4, p5⟩ : ∃ p, p ≠ l ∧ p ≠ i ∧ p ≠ g ∧ p ≠ q ∧ p ∉ P := by
      rcases hg with hg | hg
      · obtain ⟨p, p1, p2, p3, p5⟩ := Z.pin I CG i g
        exact ⟨p, p1, p2, p3, by rw [hg]; exact p1, p5⟩
      · obtain ⟨p, p1, p2, p4, p5⟩ := I.pin CG c2 i
        exact ⟨p, p1, p2, by rcases hg with h | h <;> rw [h]; exacts [p1, p2], p4, p5⟩
    exact ⟨p, p1, p2, p3, xle p p1 p2, by have := lev_old I p1 p4 p5; rwa [levG_ne V p2] at this⟩
  have mq : (x l).1 = 0 → q = l := fun h => level_mid I (by rw [levG_one]; exact h)
  -- no level is good for `i` and a pin
  have nog : ∀ {Ξ : ℝ} {g : Fin n}, g ≠ i → (q = l ∨ g = l) → ¬ ∀ j, j ≠ l → j ≠ g → Gd col x Ξ j := fun {Ξ g} hg hq hG => by
    obtain ⟨p, p1, p2, p3, p4, p5⟩ := pin g (hq.imp_right .inl)
    have a1 := hG i T.il hg.symm
    have a2 := hG p p1 p3
    unfold Gd at a1 a2
    rw [row_eq] at a1 a2 p5
    rcases T.or p1 p2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at a1 <;> rw [r2] at a2 p5 <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases p5 with p5 | p5 <;> linarith
  have nop : ∀ {M : ℝ} {g : Fin n}, g ≠ i → (q = l ∨ g = l) → ¬ Pat col x (fun j => j ≠ l ∧ j ≠ g) M := fun {M g} hg hq hP => by
    obtain ⟨p, p1, p2, p3, p4, p5⟩ := pin g (hq.imp_right .inl)
    exact lev_nopat T p1 p2 hP ⟨T.il, hg.symm⟩ ⟨p1, p3⟩ (by linarith) xi hρ p4 p5
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · have e1 : (x' i).1 = (x i).1 := C.same C' T.il
    refine ⟨⟨⟨V, P, q, k, I.move CG (fun j => ?_) (lev_fix C' (levG_one V) (levG_one V)), ?_, v2⟩, ⟨H.le xi D.hi.2, D.hi.2⟩, H.ge D.lo.1 D.lo.2, D.lo.2⟩, fun _ _ => rfl⟩
    · by_cases hj : j = i
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [hj, levG_self, levG_self, e1]; unfold partWay; ext <;> simp
      · rw [levG_ne V hj, levG_ne V hj, levG_ne V hj]; exact H j
    · obtain ⟨β, b0, b1, h⟩ := H i
      have : (x' i).2 = (x i).2 + β * ((y' i).2 - (x i).2) := by rw [h]; rfl
      rw [this]
      rcases b0.eq_or_lt with h' | h'
      · rw [← h', zero_mul, add_zero]; exact v1
      · nlinarith [mul_pos h' (sub_pos.2 v2), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 v1).le]
  by_cases hz : y' g = x' g
  · have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact ⟨D, fun _ _ => rfl⟩
  by_cases hgl : g = l
  · subst hgl
    refine ⟨?_, fun j hj => hy j hj⟩
    have K : Brk col x' g (y' g) := by
      rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h, -⟩ | K | ⟨-, hS⟩
      · obtain ⟨p, p1, -, -, p4, -⟩ := pin g (.inr (.inl rfl))
        linarith [h i T.il, h p p1]
      · exact K
      · rcases (hS.resolve_left hz).2 with ⟨M, hP, -⟩ | ⟨Ξ, hG, -⟩
        · exact (nop (g := g) T.il.symm (.inr rfl) (hP.mono fun j hj => hj.1)).elim
        · exact (nog (g := g) T.il.symm (.inr rfl) fun j hj _ => hG j hj).elim
    have xl : levG x' i V g = x' g := levG_ne V T.il.symm
    have yl : levG y' i V g = y' g := levG_ne V T.il.symm
    have K' : Brk col (levG x' i V) g (levG y' i V g) := by
      rw [yl]
      obtain ⟨p, p1, p2, -, p4, -⟩ := pin g (.inr (.inl rfl))
      refine ⟨by rw [xl]; exact K.le, fun L hL hL' => ?_, fun h1 h2 j hj => ?_, fun h => ?_, fun h => by rw [xl] at h ⊢; exact K.mid h, fun h => ?_⟩
      · rw [xl] at hL'
        refine K.ge L (fun j hj => ?_) hL'
        have := hL j hj
        by_cases h : j = i
        · subst h; rw [levG_self] at this; exact le_trans this v1.le
        · rwa [levG_ne V h] at this
      · rw [xl] at h1 h2 ⊢
        by_cases h : j = i
        · subst h; rw [levG_self]; exact (K.dn h1 h2 p p1).trans p4
        · rw [levG_ne V h]; exact K.dn h1 h2 j hj
      · rw [xl] at h ⊢
        have O := K.out h
        exact ⟨O.side, fun h' => ⟨(O.near h').1, (O.near h').2.1, fun h2 j hj => by
          by_cases hj' : j = i
          · subst hj'; rw [levG_self]; exact ((O.near h').2.2 h2 p p1).trans p4
          · rw [levG_ne V hj']; exact (O.near h').2.2 h2 j hj⟩, O.far⟩
      · rw [xl] at h ⊢
        refine (K.bk h).imp_right (Or.imp (fun ⟨a1, j, j1, j2⟩ => ⟨a1, ?_⟩) fun ⟨a1, a2, a3⟩ => ⟨a1, a2, fun j hj => ?_⟩)
        · by_cases hj' : j = i
          · subst hj'; exact ⟨j, j1, by rw [levG_self]; exact v1.trans j2⟩
          · exact ⟨j, j1, by rw [levG_ne V hj']; exact j2⟩
        · by_cases hj' : j = i
          · subst hj'; rw [levG_self]; exact (a3 p p1).trans p4
          · rw [levG_ne V hj']; exact a3 j hj
    have hyi : y' i = y i := hy i T.il
    have I' := lev_brk (y' := levG y' i V) I CG c2 (fun j hj => by
      by_cases h : j = i
      · rw [h, levG_self, levG_self, hyi]
      · rw [levG_ne V h, levG_ne V h, hy j hj]) K'
    refine ⟨⟨V, P, q, k, I', v1, by rw [hyi]; exact v2⟩, ⟨xi, by rw [hyi]; exact D.hi.2⟩, D.lo.1, ?_⟩
    have := K.ge (ρ - 13 / 5) (fun j hj => (F.2 j hj).1.1) (by rw [c2]; push_cast; linarith [D.lo.1])
    rw [c2] at this; push_cast at this; linarith
  · exfalso
    by_cases h0 : (x' l).1 = 0
    · by_cases hgi : g = i
      · subst hgi
        rcases goal C hgl hW hT hz with ⟨-, M, k', k1, -, hP, h', -⟩ | ⟨h, -⟩
        · obtain ⟨p, p1, p2, -, p4, p5⟩ := pin g (.inr (.inr rfl))
          rcases p5 with p5 | p5
          · obtain ⟨u1, j, j1, j2, u2, -⟩ := lev_rise C T c2 h0 hW hT hz (by linarith) xi p1 p2 p5 (p4.trans hρ)
            linarith [xle j j1 j2]
          · have := (hP.1 p ⟨p1, p2⟩).1
            have hk : (1 : ℝ) ≤ k' := by exact_mod_cast k1
            rw [p5, row_eq] at this; linarith [h'.2]
        · exact absurd h0 h
      · rcases goal C hgl hW hT hz with ⟨-, M, k', -, -, hP, -⟩ | ⟨h, -⟩
        · exact nop hgi (.inl (mq h0)) hP
        · exact absurd h0 h
    · obtain ⟨z', Ξ, k', -, -, -, -, -, -, -, -, -, hG, z7, z8, -⟩ := lev_call C c2 hd h0 hW hgl hT hz
      by_cases hgi : g = i
      · subst hgi
        obtain ⟨p, p1, p2, -, p4, p5⟩ := pin g (.inr (.inr rfl))
        have := hG p p1 p2
        unfold Gd at this
        rw [row_eq] at this p5
        have hr := rr_one col p
        rcases this with h | h
        · linarith
        · rcases p5 with p5 | p5 <;> linarith [F.1.1]
      · by_cases hq : q = l
        · exact nog hgi (.inl hq) hG
        -- a call is pending: the leader is outside the circle under the height of `i`
        obtain ⟨Ξ', k₁, m1, m2, hs, hG', -⟩ := nearer C hW h0 hgl (look_of hT) hz
        obtain ⟨-, m3, m4, -, -⟩ := C.facts hgl m1 m2 hs
        have hi := hG' i T.il (Ne.symm hgi)
        unfold Gd at hi
        rw [row_eq] at hi
        have hr := rr_one col i
        have hΞ : (x' i).2 = Ξ' := hi.resolve_right fun h => by linarith [F.1.1]
        exact lev_over I CG hq hgl (Ξ := Ξ') (by linarith) m1 m2 (by rw [levG_ne V T.il.symm, levG_one]; exact hs)

end steps

/-! ## The count -/

section count

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {x₁ y₁ x₂ y₂ : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i : Fin n} {ρ d : ℝ} {a T K u v s : ℕ} {E : ℕ → ℕ → ℕ → Prop} {b : Bool} {A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop} {B : ℝ}

/-- The bounds of a state near the row. -/
def LevBd (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop :=
  (ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2) ∧ ((x l).2 ≤ ρ ∧ (y l).2 ≤ ρ) ∧ ∀ j, j ≠ l → (ρ - 13 / 5 ≤ (x j).2 ∧ (x j).2 ≤ ρ) ∧ ρ - 13 / 5 ≤ (y j).2 ∧ (y j).2 ≤ ρ

/-- **The true account with the bound for the leader.** -/
def LevReal (A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ : ℝ) : Prop :=
  (∃ V P q k, LevCoreA A col x y e l ρ V P q k) ∧ ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2

theorem LevReal.bd (R : LevReal A col x₁ y₁ e l ρ) (C : Fix col x₁ y₁ e l) : LevBd x₁ y₁ l ρ := by
  obtain ⟨⟨V, P, q, k, H⟩, h⟩ := R
  refine ⟨h, H.I.xl, fun j hj => ?_⟩
  obtain ⟨f1, f2, f3⟩ := H.I.fo j hj
  have := H.I.top C
  have := H.I.lv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **An event keeps the true account before the final phase**, and no target of a follower rises. -/
theorem LevReal.step (R : LevReal A col x₁ y₁ e l ρ) (Z : LevSys A col e l ρ) (C : Fix col x₁ y₁ e l) (C' : Fix col x₂ y₂ e l) (hL : ¬ LastPhase col x₁ l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x₁) h) (H : Ev col x₁ y₁ x₂ y₂ d) :
    LevReal A col x₂ y₂ e l ρ ∧ ∀ j, j ≠ l → (y₂ j).2 ≤ (y₁ j).2 := by
  have B := R.bd C
  obtain ⟨⟨V, P, q, k, H1⟩, h1, h2⟩ := R
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · exact ⟨⟨⟨V, P, q, k, H1.move Z C H C'⟩, H.ge h1 h2, h2⟩, fun _ _ => le_rfl⟩
  obtain ⟨V', P', q', k', H'⟩ := (Z.look H1 C hW hyg hy hT).resolve_left hL
  refine ⟨⟨⟨V', P', q', k', H'⟩, h1, ?_⟩, fun j hj => ?_⟩
  · by_cases h : g = l
    · subst h
      exact stop_deep (fun j hj => (B.2.2 j hj).1.1) C Z.c2 hL hW hT h1
    · rw [hy l (Ne.symm h)]; exact h2
  · by_cases h : j = g
    · rw [h, hyg]; exact (H'.I.fo g (h ▸ hj)).2.1
    · rw [hy j h]

/-- **From the true account to the state**, wherever `i` is. -/
theorem LevReal.st (R : LevReal A col x₁ y₁ e l ρ) (Z : LevSys A col e l ρ) (C : Fix col x₁ y₁ e l) (hi : i ≠ l) : ∃ b, LevSt A col x₁ y₁ e l i ρ b := by
  have B := (R.bd C).2.2 i hi
  obtain ⟨⟨V, P, q, k, H⟩, h⟩ := R
  have f2 := (H.I.fo i hi).2.1
  by_cases hc : (y₁ i).2 < ρ - 1 / 10
  · exact ⟨true, ⟨y₁, V, P, q, k, fun _ _ => rfl, H, .inr ⟨rfl, C.yx hi, hc, le_rfl, f2⟩⟩, h⟩
  · have hc := not_lt.1 hc
    have s1 : Function.update y₁ i (x₁ i) i = x₁ i := Function.update_self _ _ _
    have o1 : ∀ j, j ≠ i → Function.update y₁ i (x₁ i) j = y₁ j := fun j hj => Function.update_of_ne hj _ _
    exact ⟨false, ⟨Function.update y₁ i (x₁ i), V, P, q, k, o1, lev_raise Z H hi o1 (by rw [s1, C.yx hi]) (by rw [s1]; exact f2) (by rw [s1]), .inl ⟨rfl, s1, hc.trans f2, hc, B.2.2⟩⟩, h⟩

/-- **The final phase under the true account** has everything that `stopped_final` needs, if one of the others is low. -/
theorem LevReal.fin (R : LevReal A col x₁ y₁ e l ρ) (C : Fix col x₁ y₁ e l) (T : LevTm col l i) (low : ∃ j, j ≠ l ∧ j ≠ i ∧ (y₁ j).2 < ρ - 1 / 10) (hL : LastPhase col x₁ l) : LevEndA A col x₁ y₁ e l ρ := by
  obtain ⟨h0, g, M, hP⟩ := hL
  refine ⟨R.1, h0, g, M, hP, ?_⟩
  by_cases h : g = i
  · rw [h]; exact .inr low
  · obtain ⟨p, p1, p2, p3⟩ := SevenSpanOdd.fourth C.hn l i g
    refine .inl ⟨i, p, T.il, Ne.symm h, p1, p3, fun h' => ?_⟩
    have := T.two p p1 p2
    omega

/-- **What the count needs of a run**, as `SevenOddReach.Tr`: it is not over and never at rest near the row, and the end is known from `LevEnd` on, within `K` epochs. -/
structure LevRun (A : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ → Fin n → Prop) (B : ℝ) (col : Fin n → Fin m) (x y : ℕ → Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l i : Fin n) (ρ d : ℝ) (a T K : ℕ) (E : ℕ → ℕ → ℕ → Prop) : Prop where
  pos : 0 < d
  sy : LevSys A col e l ρ
  tm : LevTm col l i
  hB : (n : ℝ) / 10 + 41 / 10 ≤ B
  fx : ∀ t, a ≤ t → Fix col (x t) (y t) e l
  ev : ∀ t, a ≤ t → Ev col (x t) (y t) (x (t + 1)) (y (t + 1)) d
  go : ∀ t, a ≤ t → t ≤ T → LevBd (x t) (y t) l ρ → ((∃ h, WaitAt n (Finset.univ.image (x t)) h) → Settled (x t) (y t)) → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h
  en : ∀ t, a ≤ t → LevEndA A col (x t) (y t) e l ρ → ¬ E K t T
  two : 2 ≤ K
  ad : ∀ p {q s t}, E (p + q) s t → ∃ u, E p s u ∧ E q u t
  le : ∀ {p s t}, E p s t → s ≤ t
  er : ∀ {p s s' t}, s' ≤ s → E p s t → E p s' t
  fe : ∀ {p q s t}, E p s t → q ≤ p → E q s t
  lk : ∀ {s t}, a ≤ s → E 1 s t → ∀ i, ∃ p, s ≤ p ∧ p < t ∧ y p i = x p i

namespace LevRun

variable (H : LevRun A B col x y e l i ρ d a T K E)
include H

/-- A follower that rests stays at rest until it gets a new target. -/
theorem idle {j : Fin n} {t : ℕ} (ht : a ≤ t) (h : y t j = x t j) (h' : y (t + 1) j = y t j) : y (t + 1) j = x (t + 1) j := by
  rcases H.ev t ht with ⟨-, h1⟩ | ⟨g, -, h1, -⟩
  · rw [h', h1.fix h, h]
  · rw [h', h1, h]

/-- **Two epochs without a new target of a follower**: then all rest. -/
theorem still (hu : a ≤ u) (hE : E 2 u v) (hn : ∀ t, u ≤ t → t < v → ∀ j, j ≠ l → y (t + 1) j = y t j) (hne : ∀ t, u ≤ t → t ≤ v → y t ≠ x t) : False := by
  obtain ⟨c, e1, e2⟩ := H.ad 1 (q := 1) hE
  have l1 := H.le e1
  have l2 := H.le e2
  obtain ⟨p, p1, p2, p3⟩ := H.lk (hu.trans l1) e2 l
  refine hne p (l1.trans p1) p2.le (funext fun j => ?_)
  by_cases hj : j = l
  · rw [hj]; exact p3
  · obtain ⟨p', q1, q2, q3⟩ := H.lk hu e1 j
    exact persist (T := v) (P := fun t => y t j = x t j) q3 (fun t h1 h2 h => H.idle (by omega) h (hn t (by omega) h2 j hj)) p (by omega) p2.le

theorem dead_go (hu : a ≤ u) (hT : u ≤ T) (D : LevDead col (x u) (y u) e l i ρ) : y u ≠ x u ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x u)) h :=
  H.go u hu hT ⟨D.lo, D.foll (H.fx u hu) H.tm.il⟩ (D.settled (H.fx u hu) H.tm.il)

theorem st_go (hu : a ≤ u) (hT : u ≤ T) (S : LevSt A col (x u) (y u) e l i ρ b) : y u ≠ x u ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x u)) h :=
  H.go u hu hT ⟨S.lo, S.foll (H.fx u hu) H.tm.il⟩ (S.settled (H.fx u hu) H.tm.il)

theorem real_go (hu : a ≤ u) (hT : u ≤ T) (R : LevReal A col (x u) (y u) e l ρ) : y u ≠ x u ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x u)) h :=
  H.go u hu hT (R.bd (H.fx u hu)) fun h => by
    obtain ⟨⟨V, P, q, k, H1⟩, -⟩ := R
    exact H1.I.settled (H.fx u hu) h

/-- **The dead state ends.** -/
theorem dead (hu : a ≤ u) (D : LevDead col (x u) (y u) e l i ρ) (hE : E 2 u T) : False := by
  have st := fun t (h1 : u ≤ t) (h2 : t < T) (D : LevDead col (x t) (y t) e l i ρ) =>
    D.step H.sy (H.fx t (by omega)) (H.fx (t + 1) (by omega)) H.tm H.pos (H.dead_go (by omega) h2.le D).2 (H.ev t (by omega))
  have at_ := persist (T := T) (P := fun t => LevDead col (x t) (y t) e l i ρ) D fun t h1 h2 D => (st t h1 h2 D).1
  exact H.still hu hE (fun t h1 h2 => (st t h1 h2 (at_ t h1 h2.le)).2) fun t h1 h2 => (H.dead_go (by omega) h2 (at_ t h1 h2)).1

/-- **From the true account with a low target on**: the count of `SevenOddReach`. -/
theorem real (hu : a ≤ u) (R : LevReal A col (x u) (y u) e l ρ) (low : ∃ j, j ≠ l ∧ j ≠ i ∧ (y u j).2 < ρ - 1 / 10) (hE : E (SevenOddReach.steps n d + K) u T) : False := by
  obtain ⟨v, e1, e2⟩ := H.ad _ hE
  have l1 := H.le e1
  have l2 := H.le e2
  have nl : ∀ t, u ≤ t → t ≤ v → LevReal A col (x t) (y t) e l ρ → (∃ j, j ≠ l ∧ j ≠ i ∧ (y t j).2 < ρ - 1 / 10) → ¬ LastPhase col (x t) l := fun t h1 h2 R low hL =>
    H.en t (by omega) (R.fin (H.fx t (by omega)) H.tm low hL) (H.er h2 e2)
  have at_ := persist (T := v) (P := fun t => LevReal A col (x t) (y t) e l ρ ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ (y t j).2 < ρ - 1 / 10) ⟨R, low⟩ fun t h1 h2 ⟨R, low⟩ => by
    obtain ⟨R', h⟩ := R.step H.sy (H.fx t (by omega)) (H.fx (t + 1) (by omega)) (nl t h1 h2.le R low) (H.real_go (by omega) (by omega) R).2 (H.ev t (by omega))
    obtain ⟨j, j1, j2, j3⟩ := low
    exact ⟨R', j, j1, j2, (h j j1).trans_lt j3⟩
  refine SevenOddReach.Tr.ends (col := col) (x := x) (y := y) (e := e) (l := l) (ρ := ρ) (d := d) (E := E) (a := u) (T := v) (A := fun R x y => ∃ V P q k, StopAcc col x y e l R V P q k)
    ⟨H.pos, stop_sys H.sy.c2, H.sy.c2.le.trans (by norm_num), fun t h => H.fx t (hu.trans h), fun t h => H.ev t (hu.trans h), fun t h1 h2 => ?_, fun t h1 h2 => nl t h1 h2 (at_ t h1 h2).1 (at_ t h1 h2).2,
      fun t h1 h2 => (H.real_go (by omega) (by omega) (at_ t h1 h2).1).2, fun t h1 h2 => (H.real_go (by omega) (by omega) (at_ t h1 h2).1).1, H.ad, H.le, H.er, fun h => H.lk (hu.trans h)⟩ l1 ?_
  · obtain ⟨⟨V, P, q, k, H1⟩, -⟩ := (at_ t h1 h2).1
    exact ⟨V, P, q, k, H1.I⟩
  · exact e1

/-- **From the state with a low target on**: within one epoch `i` rests, and then the true account holds. -/
theorem low (hu : a ≤ u) (S : LevSt A col (x u) (y u) e l i ρ b) (low : ∃ j, j ≠ l ∧ j ≠ i ∧ (y u j).2 < ρ - 1 / 10) (hE : E (1 + (SevenOddReach.steps n d + K)) u T) : False := by
  obtain ⟨v, e1, e2⟩ := H.ad _ hE
  have l2 := H.le e2
  obtain ⟨p, p1, p2, p3⟩ := H.lk hu e1 i
  obtain ⟨⟨b', S'⟩, low'⟩ := persist (T := p) (P := fun t => (∃ b, LevSt A col (x t) (y t) e l i ρ b) ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ (y t j).2 < ρ - 1 / 10) ⟨⟨b, S⟩, low⟩ (fun t h1 h2 ⟨⟨b, S⟩, j, j1, j2, j3⟩ => by
    rcases S.step H.sy (H.fx t (by omega)) (H.fx (t + 1) (by omega)) H.tm H.pos (H.st_go (by omega) (by omega) S).2 (H.ev t (by omega)) with D | F | ⟨b', S', h, -⟩
    · exact (H.dead (by omega) D (H.er (by omega) (H.fe e2 (by have := H.two; omega)))).elim
    · exact (H.en t (by omega) F (H.er (by omega) (H.fe e2 (by omega)))).elim
    · exact ⟨⟨b', S'⟩, j, j1, j2, (h j j1 j2).trans_lt j3⟩) p p1 le_rfl
  exact H.real (hu.trans p1) ⟨S'.real H.sy (H.fx p (hu.trans p1)) H.tm.il (.inr p3), S'.lo⟩ low' (H.er p2.le e2)

/-- **In five epochs the count falls** by `min d 1`. -/
theorem window (hs : a ≤ s) (S : LevSt A col (x s) (y s) e l i ρ b) (hE : E 5 s v) (e2 : E (1 + (SevenOddReach.steps n d + K)) v T) :
    ∃ u b', s ≤ u ∧ u ≤ v ∧ LevSt A col (x u) (y u) e l i ρ b' ∧ levPot (y u) l i ρ b' ≤ levPot (y s) l i ρ b - min d 1 := by
  by_contra hno
  have lT := H.le e2
  -- one event
  have nx : ∀ t, s ≤ t → t < v → (LevSt A col (x t) (y t) e l i ρ b ∧ levPot (y t) l i ρ b ≤ levPot (y s) l i ρ b ∧ ∀ j, j ≠ l → j ≠ i → y t j = y s j) →
      LevSt A col (x (t + 1)) (y (t + 1)) e l i ρ b ∧ (∀ j, j ≠ l → j ≠ i → y (t + 1) j = y t j) ∧ (y (t + 1) i = y t i ∨ (y t i = x t i ∧ x (t + 1) = x t ∧ LevFull (x t) l i b (y (t + 1) i))) := fun t h1 h2 ⟨S, hp, ho⟩ => by
    rcases S.step H.sy (H.fx t (by omega)) (H.fx (t + 1) (by omega)) H.tm H.pos (H.st_go (by omega) (by omega) S).2 (H.ev t (by omega)) with D | F | ⟨b', S', -, h | h | ⟨rfl, h, h'⟩⟩
    · exact (H.dead (by omega) D (H.er (by omega) (H.fe e2 (by have := H.two; omega)))).elim
    · exact (H.en t (by omega) F (H.er (by omega) (H.fe e2 (by omega)))).elim
    · exact (H.low (by omega) S' h (H.er (by omega) e2)).elim
    · exact (hno ⟨t + 1, b', by omega, by omega, S', by linarith⟩).elim
    · exact ⟨S', h, h'⟩
  have same : ∀ t, a ≤ t → (∀ j, j ≠ l → j ≠ i → y (t + 1) j = y t j) → LevFull (x t) l i b (y (t + 1) i) → y t i = x t i → levPot (y (t + 1)) l i ρ b ≤ levPot (y t) l i ρ b := fun t _ h F hi => by
    unfold levPot
    rw [Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj).2.2]]
    rcases F with ⟨rfl, F, -⟩ | ⟨rfl, F, -⟩
    · simp only [Bool.false_eq_true, ite_false]; rw [hi]; linarith
    · simp only [ite_true]; rw [hi]; linarith
  have at_ := persist (T := v) (P := fun t => LevSt A col (x t) (y t) e l i ρ b ∧ levPot (y t) l i ρ b ≤ levPot (y s) l i ρ b ∧ ∀ j, j ≠ l → j ≠ i → y t j = y s j) ⟨S, le_rfl, fun _ _ _ => rfl⟩ fun t h1 h2 h => by
    obtain ⟨S', g1, g2⟩ := nx t h1 h2 h
    refine ⟨S', ?_, fun j j1 j2 => (g1 j j1 j2).trans (h.2.2 j j1 j2)⟩
    rcases g2 with g2 | ⟨g2, -, F⟩
    · refine le_trans (le_of_eq ?_) h.2.1
      unfold levPot
      rw [g2, Finset.sum_congr rfl fun j hj => by rw [g1 j (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj).2.2]]
    · exact (same t (by omega) g1 F g2).trans h.2.1
  have news := fun t (h1 : s ≤ t) (h2 : t < v) => (nx t h1 h2 (at_ t h1 h2.le)).2
  obtain ⟨u1, e3, hE⟩ := H.ad 1 (q := 4) hE
  obtain ⟨u2, e4, e5⟩ := H.ad 2 (q := 2) hE
  have l3 := H.le e3
  have l4 := H.le e4
  have l5 := H.le e5
  -- the others rest after one epoch
  have rest : ∀ j, j ≠ l → j ≠ i → ∀ t, u1 ≤ t → t ≤ v → x t j = y s j := fun j j1 j2 t t1 t2 => by
    obtain ⟨p, p1, p2, p3⟩ := H.lk hs e3 j
    have := persist (T := v) (P := fun t => y t j = x t j) p3 (fun t h1 h2 h => H.idle (by omega) h ((news t (by omega) h2).1 j j1 j2)) t (by omega) t2
    rw [← this]; exact (at_ t (by omega) t2).2.2 j j1 j2
  obtain ⟨p, p1, p2, -⟩ := SevenSpanOdd.fourth (H.fx s hs).hn l i i
  -- `i` has had its complete event
  let R : ℕ → Prop := fun t => (b = false ∧ ∀ j, j ≠ l → j ≠ i → (y s j).2 ≤ (y t i).2) ∨ (b = true ∧ ∃ k : ℕ, (y t i).2 = (y s p).2 - k - 1 / 2)
  have full : ∀ t, u1 ≤ t → t < v → y (t + 1) i ≠ y t i → R (t + 1) ∧ ¬ R t := fun t h1 h2 hne => by
    obtain ⟨g1, g2⟩ := news t (by omega) h2
    obtain ⟨g2, -, F⟩ := g2.resolve_left hne
    rcases F with ⟨hb, F1, ⟨j, j1, j2, F2⟩, F3⟩ | ⟨hb, F1, Ξ, k, F2, F3⟩
    · refine ⟨.inl ⟨hb, fun a a1 a2 => by rw [← rest a a1 a2 t h1 h2.le]; exact F3 a a1 a2⟩, ?_⟩
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · have := h j j1 j2
        rw [← rest j j1 j2 t h1 h2.le, ← F2, g2] at this
        linarith
      · rw [hb] at h; exact absurd h (by decide)
    · have hp := F2 p p1 p2
      rw [rest p p1 p2 t h1 h2.le] at hp
      refine ⟨.inr ⟨hb, k, by rw [hp]; exact F3⟩, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, k', h⟩)
      · rw [hb] at h; exact absurd h (by decide)
      · rw [hp] at h
        have : (k' : ℝ) < k := by rw [← g2] at F1; linarith
        have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast (by exact_mod_cast this : k' < k)
        have S' := at_ (t + 1) (by omega) (by omega)
        have hy : ∀ j, j ≠ i → j ≠ l → y (t + 1) j = y t j := fun j j1 j2 => g1 j j2 j1
        refine hno ⟨t + 1, b, by omega, by omega, S'.1, ?_⟩
        refine le_trans ?_ (sub_le_sub_right (at_ t (by omega) h2.le).2.1 _)
        unfold levPot
        rw [Finset.sum_congr rfl fun j hj => by rw [g1 j (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj).2.2], hb]
        simp only [ite_true]
        linarith [min_le_right d 1]
  have ne : ∀ t, s ≤ t → t ≤ v → y t ≠ x t := fun t h1 h2 => (H.st_go (by omega) (by omega) (at_ t h1 h2).1).1
  have quiet : ∀ {t}, u1 ≤ t → t < v → y (t + 1) i = y t i → ∀ j, j ≠ l → y (t + 1) j = y t j := fun {t} h1 h2 h j hj => by
    by_cases hji : j = i
    · rw [hji]; exact h
    · exact (news t (by omega) h2).1 j hj hji
  have ex : ∃ t, u1 ≤ t ∧ t ≤ u2 ∧ R t := by
    by_contra hc
    push Not at hc
    exact H.still (by omega) e4 (fun t h1 h2 => quiet h1 (by omega) (by_contra fun h => hc (t + 1) (by omega) (by omega) (full t h1 (by omega) h).1)) fun t h1 h2 => ne t (by omega) (by omega)
  obtain ⟨t, t1, t2, hR⟩ := ex
  have R' := persist (T := v) (P := R) hR fun t' h1 h2 h => by
    have : y (t' + 1) i = y t' i := by_contra fun h' => (full t' (by omega) h2 h').2 h
    show (b = false ∧ ∀ j, j ≠ l → j ≠ i → (y s j).2 ≤ (y (t' + 1) i).2) ∨ (b = true ∧ ∃ k : ℕ, (y (t' + 1) i).2 = (y s p).2 - k - 1 / 2)
    rw [this]; exact h
  exact H.still (by omega) e5 (fun t' h1 h2 => quiet (by omega) h2 (by_contra fun h => (full t' (by omega) h2 h).2 (R' t' (by omega) h2.le))) fun t' h1 h2 => ne t' (by omega) h2

/-- **The count.** -/
theorem count (N : ℕ) : ∀ (s : ℕ) (b : Bool), a ≤ s → LevSt A col (x s) (y s) e l i ρ b → levPot (y s) l i ρ b < N * min d 1 → ¬ E (5 * N + (1 + (SevenOddReach.steps n d + K))) s T := by
  induction N with
  | zero =>
    intro s b hs S hp hE
    by_cases low : ∃ j, j ≠ l ∧ j ≠ i ∧ (y s j).2 < ρ - 1 / 10
    · exact H.low hs S low (H.fe hE (by omega))
    push Not at low
    have h1 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ l ∧ j ≠ i), ((y s j).2 - (ρ - 1 / 10)) := Finset.sum_nonneg fun j hj => sub_nonneg.2 (low j (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj).2.2)
    have h2 := ((S.foll (H.fx s hs) H.tm.il).2 i H.tm.il).2
    unfold levPot at hp
    rw [Nat.cast_zero, zero_mul] at hp
    split_ifs at hp <;> linarith
  | succ N ih =>
    intro s b hs S hp hE
    by_cases low : ∃ j, j ≠ l ∧ j ≠ i ∧ (y s j).2 < ρ - 1 / 10
    · exact H.low hs S low (H.fe hE (by omega))
    push Not at low
    obtain ⟨v, e1, e2⟩ := H.ad 5 (q := 5 * N + (1 + (SevenOddReach.steps n d + K))) (by rw [← Nat.add_assoc]; exact H.fe hE (by omega))
    have e3 : E (1 + (SevenOddReach.steps n d + K)) v T := H.fe e2 (by omega)
    obtain ⟨u, b', u1, u2, S', h⟩ := H.window hs S e1 e3
    refine ih u b' (hs.trans u1) S' ?_ (H.er u2 e2)
    push_cast at hp; linarith

/-- **From every state before the row is left the run ends.** -/
theorem ends (hs : a ≤ s) (S : LevSt A col (x s) (y s) e l i ρ b) : ¬ E (5 * (⌊B / min d 1⌋₊ + 1) + (1 + (SevenOddReach.steps n d + K))) s T := by
  refine H.count _ s b hs S ?_
  have hd : 0 < min d 1 := lt_min H.pos one_pos
  have h := Nat.lt_floor_add_one (B / min d 1)
  rw [div_lt_iff₀ hd] at h
  push_cast
  refine lt_of_lt_of_le' h ?_
  have F := (S.foll (H.fx s hs) H.tm.il).2
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => j ≠ l ∧ j ≠ i), ((y s j).2 - (ρ - 1 / 10)) ≤ (Finset.univ.filter (fun j => j ≠ l ∧ j ≠ i)).card • (1 / 10 : ℝ) :=
    Finset.sum_le_card_nsmul _ _ _ fun j hj => by linarith [(F j (Finset.mem_filter.1 hj).2.1).2.2]
  have h2 : (((Finset.univ : Finset (Fin n)).filter (fun j => j ≠ l ∧ j ≠ i)).card : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => j ≠ l ∧ j ≠ i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [nsmul_eq_mul] at h1
  have hB := H.hB
  have hi := F i H.tm.il
  unfold levPot
  obtain ⟨w, V, P, q, k, -, -, ⟨hb, -, -, t3, -⟩ | ⟨hb, -⟩⟩ := S.ex <;> rw [hb]
  · simp only [Bool.false_eq_true, ite_false]; linarith
  · simp only [ite_true]; linarith [hi.2.2]

end LevRun

end count

/-! ## The runs -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l i : Fin w.1.n} {s t₀ t₁ t T : ℕ}

/-- The number of epochs from `StopLevel` to the end, for the least step `d` in grid units. -/
def levTime (n : ℕ) (d : ℝ) : ℕ := 5 * (⌊5 / min d 1⌋₊ + 1) + (1 + (SevenOddReach.steps n d + (7 + (2 + SevenOddEqual.time n d))))

/-- **From `StopLevel` at the first `LastPhase` the run ends, if it does so from `LevEndA`** within `K` epochs (`fin`), for every companion `A` with `LevSys` that holds at the row, two colours, one follower with the colour of the leader. -/
theorem level_run {K : ℕ} (hK : 2 ≤ K) {A : (Fin w.1.n → ℝ × ℝ) → (Fin w.1.n → ℝ × ℝ) → ℝ → Fin w.1.n → Prop} {B : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} (Z : LevSys A w.1.col e l ρ) (hB : (w.1.n : ℝ) / 10 + 41 / 10 ≤ B)
    (fin : ∀ u : ℕ, t ≤ u → Fix w.1.col (plc r α c u) (tgt r α c u) e l → LevEndA A w.1.col (plc r α c u) (tgt r α c u) e l ρ → r.EpochsBetween K u T → ∃ Y, Soon r α c Y u T)
    (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h5 : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hEn : Entry r α c s) (hs : s ≤ t₀) (ht : t₀ ≤ t)
    (H : ∀ u, t₀ ≤ u → Fix w.1.col (plc r α c u) (tgt r α c u) e l) (R0 : LevReal A w.1.col (plc r α c t₀) (tgt r α c t₀) e l ρ)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hS : StopLevel w.1.col (plc r α c t) (tgt r α c t) l i ρ)
    (hE : r.EpochsBetween (5 * (⌊B / min (δ / α) 1⌋₊ + 1) + (1 + (SevenOddReach.steps w.1.n (δ / α) + K))) t T) : ∃ Y, Soon r α c Y t T := by
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have hn : 5 ≤ n := h5
  have ho : Odd n := ho
  obtain ⟨-, il, hi, oth⟩ := hS
  have T' : LevTm col l i := by
    have hrr : rr col i = rr col l := by unfold rr; rw [show col i = col l from hi]
    refine ⟨il, hrr, fun j j1 j2 => ?_⟩
    have h1 : rr col j ≠ rr col i := fun h => (oth j j1 j2).1 (SevenSpanMid.rr_col (h.trans hrr))
    have a1 : 1 ≤ rr col i := rk_pos (mem_palette col i)
    have a2 : 1 ≤ rr col j := rk_pos (mem_palette col j)
    have a3 : rr col i ≤ (palette col).card := rk_le _ _
    have a4 : rr col j ≤ (palette col).card := rk_le _ _
    have c2 : (palette col).card = 2 := Z.c2
    omega
  have c2 : (palette col).card = 2 := Z.c2
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have ev : ∀ t, t₀ ≤ t → Ev col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) (δ / α) := fun t h => event hδ hr hn h2 (sy t (hs.trans h))
  -- the true account up to the final phase
  have real : ∀ u, t₀ ≤ u → u ≤ t → LevReal A col (plc r α c u) (tgt r α c u) e l ρ := persist R0 fun u hu hu' R => by
    obtain ⟨n1, n2⟩ := hno u hu hu'
    refine (R.step Z (H u hu) (H (u + 1) (by omega)) n2 (fun hW => n1 (.inr (.inl ?_))) (ev u hu)).1
    obtain ⟨⟨V, P, q, k, H1⟩, -⟩ := R
    exact H1.I.settled (H u hu) hW
  obtain ⟨b, S⟩ := (real t ht le_rfl).st Z (H t ht) il
  by_contra hN
  push Not at hN
  have G : LevRun A B col (plc r α c) (tgt r α c) e l i ρ (δ / α) t T K (fun k s t => r.EpochsBetween k s t) := by
    refine ⟨div_pos hδ hα, Z, T', hB, fun u hu => H u (ht.trans hu), fun u hu => ev u (ht.trans hu), fun u u1 u2 B hW => ?_, fun u hu F hE => ?_, hK, fun p => epochs_add p, epochs_le, fun h h' => epochs_earlier h h', fun h h' => epochs_fewer h h',
      fun {u v} hu h i => ?_⟩
    · have near : NearRow r α (ρ * α) u := by
        have kk : ((palette col).card : ℝ) = 2 := by exact_mod_cast c2
        refine SevenOddEnter.near_of_close (c := c) hα fun i => ?_
        change |(plc r α c u i).2 - ρ| ≤ 3 * ((palette col).card : ℝ) + 3 ∧ |(tgt r α c u i).2 - ρ| ≤ 3 * ((palette col).card : ℝ) + 3
        rw [kk]
        obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := B
        by_cases hi : i = l
        · rw [hi]; constructor <;> rw [abs_le] <;> constructor <;> linarith
        · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := b5 i hi
          constructor <;> rw [abs_le] <;> constructor <;> linarith
      exact ⟨fun h => hN _ ⟨u, u1, u2, .inr (SevenOddEnter.rests_of_units (c := c) ho hα h), near⟩, fun h => hN _ ⟨u, u1, u2, .inl (.inr (.inl (hW h))), near⟩⟩
    · obtain ⟨Y, h⟩ := fin u hu (H u (ht.trans hu)) F hE
      exact SevenOddLeftLast.not_soon (hN Y) hu h
    · obtain ⟨p, p1, p2, p3⟩ := SevenQuiet.looks_in h i
      exact ⟨p, p1, p2, (SevenOddHeld.look_turn hδ hr hn h2 (sy p (by omega)) p3).1⟩
  exact G.ends le_rfl S hE

/-- **From `StopLevel` at the first `LastPhase` the run ends, if it does so from `LevEnd`** within `K` epochs (`fin`), for five to nine robots, two colours, one follower with the colour of the leader. -/
theorem level_from {K : ℕ} (hK : 2 ≤ K) (fin : ∀ (e : Fin w.1.n ≃ Fin w.1.n) (u : ℕ), t ≤ u → Fix w.1.col (plc r α c u) (tgt r α c u) e l → LevEnd w.1.col (plc r α c u) (tgt r α c u) e l ρ →
      r.EpochsBetween K u T → ∃ Y, Soon r α c Y u T)
    (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h5 : 5 ≤ w.1.n) (h9 : w.1.n ≤ 9) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hS : StopLevel w.1.col (plc r α c t) (tgt r α c t) l i ρ)
    (hE : r.EpochsBetween (5 * (⌊5 / min (δ / α) 1⌋₊ + 1) + (1 + (SevenOddReach.steps w.1.n (δ / α) + K))) t T) : ∃ Y, Soon r α c Y t T := by
  obtain ⟨e, J⟩ := stopped_account hδ hr ho h5 h9 h2 c2 hEn hl hs hD
  have hB : (w.1.n : ℝ) / 10 + 41 / 10 ≤ 5 := by
    have : (w.1.n : ℝ) ≤ 9 := by exact_mod_cast h9
    linarith
  refine level_run hK (lev_sys h5 h9 c2) hB (fun u hu => fin e u hu) hδ hr ho h5 h2 hEn hs ht (fun u hu => (J u hu).1) ?_ hno hS hE
  rcases (J t₀ le_rfl).2 with ⟨u', h1, h3, -⟩ | ⟨S, V, P, q, k, I, D, Y⟩
  · omega
  · obtain ⟨d1, d2⟩ := hD.1.lead l (J t₀ le_rfl).1.hl
    have d1 : (plc r α c t₀ l).2 = ρ := d1
    have d2 : (tgt r α c t₀ l).2 = ρ := d2
    exact ⟨⟨V, P, q, k, S, I, D, Y⟩, by rw [d1]; linarith, by rw [d2]; linarith⟩

/-- **From `LevEnd` the run ends** within nine epochs and the time of `SevenOddLeft.closed`: seven or nine robots, two colours. -/
theorem level_fin (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : 7 ≤ w.1.n) (h9 : w.1.n ≤ 9) (c2 : (palette w.1.col).card = 2) (hEn : Entry r α c s) (hs : s ≤ t) {e : Fin w.1.n ≃ Fin w.1.n}
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (F : LevEnd w.1.col (plc r α c t) (tgt r α c t) e l ρ) (hE : r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) t T) : ∃ Y, Soon r α c Y t T := by
  obtain ⟨⟨V, P, q, k, F⟩, h0, g, M, hP, T2⟩ := F
  have key := stopped_final T2 F.I F.S F.D F.Y C c2 h7 h9 h0 hP
  by_contra hN
  push Not at hN
  have hFr := p2_frame δ hδ _ r hr C.hn C.h2 α c s hEn.framed t hs
  have hcr := SevenOddPending.crew_all C.hn C.h2 w.2.2.2 l
  obtain ⟨e₁, G⟩ := SevenOddLeft.going_of hδ hr C.ho C.hn C.h2 hFr C.hl hcr (hN (V * α))
  rcases key with ⟨a, X⟩ | U | X
  · exact stop_low_end hN G C.hn c2 X (epochs_fewer hE (by omega))
  · exact stop_up_end hN G (.inl h7) c2 U hE
  · exact hN (V * α) (SevenOddLeft.calm hδ hr C.ho C.hn C.h2 hFr C.hl hcr X (epochs_fewer hE (by omega)))

/-- **From `StopLevel` at the first `LastPhase` the run ends**, within `levTime w.1.n (δ / α)` epochs: seven or nine robots, two colours, one follower with the colour of the leader. -/
theorem level_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h7 : 7 ≤ w.1.n) (h9 : w.1.n ≤ 9) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hS : StopLevel w.1.col (plc r α c t) (tgt r α c t) l i ρ)
    (hE : r.EpochsBetween (levTime w.1.n (δ / α)) t T) : ∃ Y, Soon r α c Y t T :=
  level_from (by omega) (fun _ _ hu C F hE => level_fin hδ hr h7 h9 c2 hEn (hs.trans (ht.trans hu)) C F hE) hδ hr ho (by omega) h9 h2 c2 hEn hl hs hD ht hno hS hE

/-- **From any time after `Dropped` the run ends**: seven or nine robots, two colours, any team.  Before `t` the run was not over and not in the final phase. -/
theorem level_dropped (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h7 : 7 ≤ w.1.n) (h9 : w.1.n ≤ 9) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (stoppedTime w.1.n (δ / α) + levTime w.1.n (δ / α)) t T) :
    ∃ Y, Soon r α c Y t T := by
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ hE
  have l2 := epochs_le e2
  rcases stopped_ends hδ hr ho h7 h9 h2 c2 hEn hl hs hD ht hno e1 with ⟨Y, u, u1, u2, h⟩ | ⟨u, i, u1, u2, h3, -, h⟩
  · exact ⟨Y, u, u1, u2.trans l2, h⟩
  · obtain ⟨Y, u', g1, g2, h⟩ := level_ends hδ hr ho h7 h9 h2 c2 hEn hl hs hD (ht.trans u1) h3 h (epochs_earlier u2 e2)
    exact ⟨Y, u', u1.trans g1, g2, h⟩

/-- The number of epochs in the size of the start. -/
theorem level_time_le (hδ : 0 < δ) (hα : 0 < α) (h7 : w.1.n = 7) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) : levTime w.1.n (δ / α) ≤ 2016 * epochs δ w.1 := by
  have hd : 0 < δ / α := div_pos hδ hα
  have h := SevenOddEqual.time_le (w := w) hδ hα (by omega) hsp
  rw [h7] at h ⊢
  refine le_trans ?_ ((Nat.mul_le_mul_left 8 h).trans (by omega))
  generalize δ / α = d at hd
  have h1 : ⌊24 / d⌋₊ ≤ 16 * ⌊3 / 2 / d⌋₊ + 15 := by
    refine Nat.lt_succ_iff.1 ((Nat.floor_lt (div_nonneg (by norm_num) hd.le)).2 ?_)
    have := Nat.lt_floor_add_one (3 / 2 / d)
    push_cast
    rw [show 24 / d = 16 * (3 / 2 / d) by ring]; linarith
  have h3 : ⌊5 / min d 1⌋₊ ≤ ⌊24 / d⌋₊ + 5 := by
    have hm : 0 < min d 1 := lt_min hd one_pos
    refine Nat.lt_succ_iff.1 ((Nat.floor_lt (div_nonneg (by norm_num) hm.le)).2 ?_)
    have h4 := Nat.lt_floor_add_one (24 / d)
    have h5 : 0 < 24 / d := by positivity
    push_cast
    rcases le_total d 1 with h' | h'
    · rw [min_eq_left h']
      have : 5 / d ≤ 24 / d := div_le_div_of_nonneg_right (by norm_num) hd.le
      linarith
    · rw [min_eq_right h', div_one]; linarith
  have h4 : SevenOddReach.steps 7 d = 39 * (⌊24 / d⌋₊ + 1) := by unfold SevenOddReach.steps; norm_num
  unfold levTime
  rw [h4]
  unfold SevenOddEqual.time SevenOddEqual.Nn SevenOddEqual.top
  omega

/-- **From `Held` the run ends**, for any team of seven or nine robots with two colours. -/
theorem level_held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h7 : 7 ≤ w.1.n) (h9 : w.1.n ≤ 9) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hH : SevenOddEnter.Held r α c ρ s t₁ l) (hE : r.EpochsBetween (stoppedTime w.1.n (δ / α) + levTime w.1.n (δ / α)) t₁ T) : ∃ Y, Soon r α c Y s T := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  obtain ⟨Y, u, u1, u2, h⟩ := level_dropped hδ hr ho h7 h9 h2 c2 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) (epochs_earlier h3 hE)
  exact ⟨Y, u, h1.trans u1, u2, h⟩

end run

/-- **`SevenOddLeft.LooseTwo` for seven robots**, for every team, without its last four hypotheses and without the hypothesis of `stopped_loose` on the colours. -/
theorem level_loose : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 7 → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → SevenOddEnter.Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T :=
  ⟨3024, fun _ hδ _ h7 h2 c2 _ hr _ _ _ _ _ _ hEn hH _ hT => level_held hδ hr (by rw [h7]; decide) h7.ge (by omega) h2 c2 hEn hH
    (epochs_fewer hT (by have := stopped_time_le hδ hEn.framed.1 h7 hEn.size; have := level_time_le hδ hEn.framed.1 h7 hEn.size; omega))⟩

/-- **Every team is covered**: a colour is used by two robots or more, so the colour of the leader has one follower, or two or more. -/
theorem level_teams (w : SepWorld) (l : Fin w.1.n) : (∃ i, i ≠ l ∧ w.1.col i = w.1.col l ∧ ∀ j, j ≠ l → j ≠ i → w.1.col j ≠ w.1.col l) ∨
    ∃ a b, a ≠ b ∧ a ≠ l ∧ b ≠ l ∧ w.1.col a = w.1.col l ∧ w.1.col b = w.1.col l := by
  obtain ⟨i, h1, h2⟩ := w.2.2.2 l
  by_cases h : ∃ j, j ≠ l ∧ j ≠ i ∧ w.1.col j = w.1.col l
  · obtain ⟨j, j1, j2, j3⟩ := h
    exact .inr ⟨i, j, j2.symm, h1, j1, h2, j3⟩
  · push Not at h
    exact .inl ⟨i, h1, h2, h⟩

end SevenOddLevel

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
