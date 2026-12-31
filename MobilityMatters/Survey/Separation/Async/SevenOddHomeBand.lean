module

public import MobilityMatters.Survey.Separation.Async.SevenOddHomeOne
public import MobilityMatters.Survey.Separation.Async.SevenOddThreeUp

/-!
# Seventh revision, odd teams: one follower of the colour of the leader, every first final phase; all odd teams are solved

Hub task 7634, after `SevenOddHomeOne.lean` (task 7627) and `SevenOddThreeUp.lean` (task 7630).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The states, the account and the numbers are ours.  **No survey row is proved: the teams with an even number of robots are open.**

**Results.**  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near some height.

* `homeBand_ends`: two colours, odd `n ≥ 33`, exactly one follower `h` has the colour of the leader.  From every time up to and including the first `LastPhase` the run ends within `homeBandTime n (δ / α)` epochs.
* `homeBand_pattern_ends`: the alternative (A) that `SevenOddHomeOne.homeOne_ends` leaves (the first `LastPhase` is a pattern of all followers but `h`) ends.  It is a case of `homeBand_ends`.
* `homeBand_solved`: **every team of two colours with an odd `n ≥ 33` is solved**, from every start and for every `δ`, within `(A + A * epochs ^ 2) * epochs` epochs, one constant `A` for all of them.
* `homeBand_pair_solved`, `homeBand_odd_solved`: every team of `SevenOddThreeUp.ThreeUpPair` is solved, and so **every team with an odd number of robots**.
* `homeBand_row_of_even`: the row follows from the even teams alone.  They are a hypothesis there.

The bound is of the third power in `epochs`, not linear as in `SevenOddPerSize.PerSizeSolved`; the third power comes from `SevenOddHomeOne.homeOneStay`.  Whether a linear bound holds is not studied here.

**Which leader a team can have** (`homeBand_leader`).  A team of `ThreeUpPair` has two colours, one of them used by exactly two robots and the other by `n - 2 ≥ 31`.  If the leader has the colour of the many, two followers have its colour, and `SevenOddHomeLeft.homeLeft_mates` covers it.
If the leader is one of the two, exactly one follower has its colour, and `homeBand_ends` covers it; the leader and `h` can have the first or the last rank.

## The proof of `homeBand_ends`

`ρ` is the row, the band is from `ρ - 1/10` to `ρ`, "far" is more than `1` from the middle column, and `h` has one rank and all other followers have the other.

**1. The state** (`HomeBandCore`) is the account of `SevenOddHomecoming` with three companions: the depth of the leader, `HomeOneSink`, and `HomeBandNr` (all followers nearer than one with a target below the band are on their rows or lower).  It needs no pattern, so the proof starts at any time before the first final phase.

**2. Somebody is on its row for `ρ` or lower.**  Then the state is `HomeOneAcc`, and the count of `SevenOddHomeOne` ends the run (`HomeBandRun.count`).  So from here on all followers are above their rows (`HomeBandAbove`); then all far followers have old targets, and no far follower is called (`homeBand_far`).

**3. `h` has the last rank, is at `ρ - 5/6` or lower and the leader is on the middle column.**  Then the state is `HomeOneMid` (`HomeBandCore.zone`), and `HomeOneRun.mid` ends the run.

**4. Otherwise only `h` can read a pattern** (`HomeBandCore.nopat_above`, `HomeBandCore.rise`): it is at `ρ - 7/20` or higher, reads the pattern of the others for *their* rank, and rises to the highest far follower or at least by `d`.

**5. While `h` rises** (`HomeBandUp`) the state holds with the target of `h` replaced by its place.  When `h` has moved, the state holds at the new height, or `h` is above a level `U` for which two others on different distances are pins (`HomeBandCore.raise`).  In the second case nobody sees a pattern or a level any more (`HomeBandDead`), and the run ends in two epochs.
That a complete break is settled meanwhile is `HomeBandAway`.

**6. The leader** (`HomeBandRun.ends`).  The far followers besides `h` come to rest; `H` is the greatest height of one.  Off the middle column no follower rises, so the leader is on it after at most `1 + homeOneCount` epochs (`HomeBandRun.off`).
There `h` rises at most `⌈3 / d⌉` times, so the leader leaves the column (`HomeBandOn`); then it is not above `H`, or a follower is low, and there is no homecoming any more (`HomeBandOff`).  So it stays off the column, and the run ends.

**Cleanup (#7654).**  `HomeBandRun.idle` and `.calm` are now one-line wrappers of `SevenOddHomeOne.homeOne_idle_aux` / `homeOne_calm_aux` (the proof bodies were identical); the other listed pairs (`homeBand_dear`, `HomeBandDead`, `HomeBandRun.dead`/`.count`, `homeOne_side`, `homeOne_first`) were checked and left as adaptations, see the note on #7654.  **Adapted, not reused.**  `homeBand_dear` is `SevenOddTwoEleven.eleven_dear` with six robots for four; `homeBand_mid` follows `SevenOddHomeOne.homeOne_side`, `homeBand_sinks` `homeOne_sinks`, `HomeBandCore.put` `SevenOddLevel.lev_set` and `lev_ld`, `HomeBandDead` `HomeOneDead`, `HomeBandCore.zone` `homeOne_first`, `HomeBandRun` with `idle`, `calm`, `dead`, `count` the same names of `HomeOneRun` (which are for `h` of the last rank only), and `homeBand_ends` `homeOne_left_ends`.

**A simulation came first** (hub note on task 7634): about 70000 runs with `n = 33`, both rank orders; every one ended, none came back to an earlier state.  It is a computation with rounded signal points and not part of any proof.

## Status

`Run`: `0 < δ`, an admitted run, `n` odd, `palette` of size `2`, an `Entry` at `s`.  `First`: `l` leads at `s`, `Dropped` at `t₀ ≥ s`, `t ≥ t₀`, not over and no `LastPhase` from `t₀` to before `t`.  `One`: `h ≠ l` has the colour of `l`, and no other follower has it.
`Team`: `LevTm col l h`.  `Two`: two colours.  `Whole`: no complete break (`WaitAt`).  `Above`: `HomeBandAbove`.  `High`: `ρ - 7/20 ≤ (x h).2`.  `Look`: `g` rests, gets a new target by a `Turn`, and no other target changes.  `Not low`: if `h` has the last rank then `ρ - 5/6 < (x h).2`.
Everything is a proof for all `n` in the range; nothing is a finite computation.

| statement | status | hypotheses |
|---|---|---|
| `homeBand_two` | PROVED | `Fix`, `n ≥ 13` |
| `homeBand_dear` | PROVED | `Two`, `Fix`, `n ≥ 33`, `l ∉ P`, the prices of `P` sum up to `1/10` or less, at most six robots in `Q` |
| `homeBand_exact` | PROVED | a pattern that contains `p` and `p'`, on different distances |
| `homeBand_unpaid` | PROVED | `StopAcc`, `Fix`, `Two`, `n ≥ 33`, at most five robots in `Q` |
| `homeBand_level` | PROVED | `Team`, `Fix`, all followers good for `Ξ` and for `V` |
| `homeBand_mid` | PROVED | `Fix`, `Two`, the leader on the middle column, `Whole`, no pattern of all followers, a `Turn` of the leader; **alternatives in the conclusion** |
| `homeBand_sinks` | PROVED | `Team`, `Fix`, `Two`, `Whole`, a `Turn` of the leader, all followers at `ρ` or lower, no pattern of all followers if the leader is on the middle column |
| `homeBand_far` | PROVED | `Fix`, `Whole`, `Above`, the leader off the middle column and at `ρ` or lower, `g ≠ l` far, another follower in the band, a `Turn` of `g` |
| `HomeBandCore.fo`, `.sides`, `.bd` | PROVED | `HomeBandCore`, `Fix` |
| `HomeBandCore.move` | PROVED | `HomeBandCore`, `Fix` before and after, a move |
| `HomeBandCore.old` | PROVED | `HomeBandCore`, `Fix`, `Above`, `p ≠ l` far |
| `HomeBandCore.look` | PROVED | `HomeBandCore`, `Team`, `Fix`, `Two`, `Whole`, `Look`; on the middle column: no pattern of all followers if `g = l`, no new target if `g ≠ l` |
| `HomeBandCore.nopat` | PROVED | `HomeBandCore`, `Team`, `Fix`, `Two`, `n ≥ 33`, `High`, `g ≠ h`; for patterns that contain all followers but `g` |
| `HomeBandCore.pat_level` | PROVED | `HomeBandCore`, `Above`, `Fix`, `n ≥ 33`, a pattern that contains all followers but `h` and `g` |
| `HomeBandCore.nopat_above` | PROVED | `HomeBandCore`, `Team`, `Above`, `Fix`, `n ≥ 33`, `Not low`, `g ≠ h`; for patterns that contain all followers but `g` |
| `HomeBandCore.rise` | PROVED | `HomeBandCore`, `Team`, `Above`, `Fix`, `Two`, `n ≥ 33`, `Not low`, the leader on the middle column, `Whole`, a `Turn` of `h` with a new target |
| `HomeBandCore.put` | PROVED | `HomeBandCore`, `Fix`, `h ≠ l`, `HomeBandAway`, `h` at rest and `High`, only the height of `h` changes and grows, the account `StopAcc`, `ElevenStrict`, `Md`; the new height is not above the level (`f1`), not above `ρ - 1/12` in the case `f2`, not above the leader in the case `f3` |
| `HomeBandCore.raise` | PROVED | `HomeBandCore`, `Fix`, `Two`, `n ≥ 33`, `h ≠ l`, `HomeBandAway`, `h` at rest and `High`, only the height of `h` changes and grows; **alternative in the conclusion**: two pins |
| `HomeBandCore.step` | PROVED | `HomeBandCore`, `Team`, `Above`, `Fix` before and after, `Two`, `n ≥ 33`, `Not low` if the leader is on the middle column, `Whole`, an event `Ev`; **alternative in the conclusion**: `HomeBandUp` |
| `HomeBandCore.zone` | PROVED | `HomeBandCore`, `HomeOneTeam` (`h` has the last rank), `Above`, `Fix`, the leader on the middle column, `h` at `ρ - 5/6` or lower |
| `HomeBandAway.move` | PROVED | `HomeBandAway`, no follower but `h` rises, a move |
| `HomeBandAway.look` | PROVED | `HomeBandAway`, `h ≠ l`, `Fix`, `Two`, the leader rests, `Whole`, a `Turn` of the leader, `High`, `h` and the leader at `ρ` or lower, no pattern of all followers |
| `HomeBandAway.bk`, `.bk'` | PROVED | `HomeBandAway`, `High`, `StopBk`; `bk`: a place or target of the leader at most `2/5` out; `bk'`: no follower but `h` rises |
| `homeBand_cap` | PROVED | `Fix` |
| `HomeBandUp.fo`, `.bd` | PROVED | `HomeBandUp`, `Fix`, `h ≠ l` |
| `HomeBandUp.move`, `.look`, `.step` | PROVED | `HomeBandUp`, `Team`, `Fix`, `Two`, `n ≥ 33`; `move`: `Fix` after it, a move; `look`: `Whole`, `Look`; `step`: `Fix` after it, `Whole`, an event `Ev`; **alternatives in the conclusion** of `move` and `step`: `HomeBandCore`, `HomeBandUp`, `HomeBandDead` |
| `HomeBandPin.move` | PROVED | `HomeBandPin`, the pin does not rise, a move |
| `HomeBandDead.settled`, `.one`, `.nolev`, `.above`, `.nopat` | PROVED | `HomeBandDead`; `settled`: `Fix`, a complete break; `nolev`: a pin that is good for `Ξ`, `U < Ξ < ρ + 1`; `above`: `h` good for `Ξ`; `nopat`: `Team`, a pattern with `h` and a pin |
| `HomeBandDead.move`, `.look` | PROVED | `HomeBandDead`, `Fix`; `move`: `Fix` after it, a move; `look`: `Team`, `Two`, `0 < d`, `Whole`, `Look` |
| `HomeBandSt.cap`, `.bd`, `.fo`, `.side`, `.band`, `.low` | PROVED | `HomeBandSt`, `Fix`; all but `cap` and `band`: `h ≠ l`; `band`: `Above`, `p ≠ l`, `p ≠ h`, `p` far; `low`: `HomeBandLow`, an event `Ev` |
| `HomeBandSt.nopat` | PROVED | `HomeBandSt`, `Team`, `Above`, `Fix`, `Two`, `n ≥ 33`, `Not low` in the state `HomeBandCore`, the leader on the middle column |
| `HomeBandSt.far` | PROVED | `HomeBandSt`, `Team`, `Above`, `Fix`, `n ≥ 33`, `Whole`, on the middle column only `HomeBandNew` (`nm`, from the `step` theorems), `p ≠ l`, `p ≠ h`, `p` far, an event `Ev` |
| `HomeBandOn.step` | PROVED | `HomeBandOn`, `HomeBandSt` and `Fix` before and after, `Team`, `Two`, `Whole`, no pattern of all followers on the middle column, `ρ - 1/10 ≤ H`, a follower at `H`, an event `Ev`; **alternative in the conclusion**: `HomeBandOff` |
| `HomeBandOff.step` | PROVED | `HomeBandOff`, `HomeBandSt`, `Team`, `Above`, `Fix`, `Two`, `Whole`, `ρ - 1/10 ≤ H`, a follower at `H`, an event `Ev` |
| `HomeBandRun.idle`, `.calm`, `.still` | PROVED | `HomeBandRun`, times from `b` on; no new target of the robot (`idle`, `calm`; one epoch for `calm`); `still`: two epochs, never all at rest, no new target of a follower |
| `HomeBandRun.dead`, `.count`, `.gos` | PROVED | `HomeBandRun`, `b ≤ u`; `dead`: `HomeBandDead` at `u`, two epochs to `T`; `count`: `HomeOneAcc` at `u`, `homeOneCount n d + K` epochs to `T`; `gos`: `HomeBandSt` at `t ≤ T` |
| `HomeBandRun.abc`, `.zone`, `.above`, `.step` | PROVED | `HomeBandRun`, `b ≤ u`, `homeBandKeep n d K` epochs to `T` (one more for `above` and `step`); `abc`, `zone`: `HomeBandCore` at `u`; `zone`: the leader on the middle column, `h` of the last rank; `above`, `step`: `HomeBandSt` at `u`; `step`: the epochs count from some `v > u` |
| `HomeBandRun.off` | PROVED | `HomeBandRun`, `b ≤ u`, `w ≤ v`, `1 + homeBandKeep n d K` epochs from `v` to `T`, `1 + homeOneCount n d` from `u` to `w`, `HomeBandSt` and the leader off the middle column from `u` to `w` |
| `HomeBandRun.ends` | PROVED | `HomeBandRun`, `HomeBandSt` at `b`, `homeBandCount n d K` epochs from `b` to `T` |
| `homeBand_ends` | PROVED | `Run`, `n ≥ 33`, `One`, `First`, `homeBandTime n (δ / α)` epochs from `t` to `T` |
| `homeBand_pattern_ends` (item 1) | PROVED | as `homeBand_ends`, with `LastPhase` at `t` and a pattern of all followers but `h` at `t`; these two (`_hL`, `_hP`) are **unused** |
| `homeBand_time` | PROVED | `0 < δ`, `0 < α`, `n ≥ 33`, the spacing is at most as after an entry (`Entry.size`) |
| `homeBand_leader` (item 2) | PROVED | none |
| `homeBand_any`, `homeBand_solved` (item 2) | PROVED | `0 < δ`, odd `n ≥ 33`, `Two` |
| `homeBand_pair_solved` (item 2) | PROVED | odd `n`, `ThreeUpPair`, `0 < δ` |
| `homeBand_odd_solved` | PROVED | odd `n`, `0 < δ` |
| `homeBand_row_of_even` (item 3) | PROVED (CONDITIONAL: all teams with an even number of robots are solved, `δ = 1`) | none other |
| teams with an even number of robots, and so the row | OPEN | |

`HomeBandRun` is a list of facts of a run that does not end; its field `en` says that `K` epochs do not follow a pattern that is read with a witness.  `homeBand_ends` proves all fields from `Run`, with `K = homeOneFin`.
Import closure: 205 modules of this library with this file (limit 206); `SevenOddThreeUp` is used only in the last section.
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

open scoped Classical

noncomputable section

namespace SevenOddHomeBand

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out offs_mid foll_iff same_col Srv)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd LastSig)
open SevenMixed (Turn Snd)
open SevenOddHeld (Fix Dn Brk Sd lead_see event)
open SevenOddShort (goal)
open SevenOddSink (wt)
open SevenOddLarge (one_of beside Cl Sides Gone)
open SevenOddLeftLast (Ev look_of persist)
open SevenOddStopped
open SevenOddTwoEleven
open SevenOddLevel
open SevenOddHomeLeft
open SevenOddHomecoming
open SevenOddHomeOne
open SevenOddAfterLast (Md)
open SevenOddWrongCalls (LastPhase Free Pend nearer)

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l h g p p' : Fin n} {ρ V M Ξ d : ℝ} {z : ℝ × ℝ}

/-- **Two followers far from the middle**, on different distances, neither `h` nor `g`. -/
theorem homeBand_two (C : Fix col x y e l) (h13 : 13 ≤ n) (h g : Fin n) :
    ∃ p p', (p ≠ l ∧ p ≠ h ∧ p ≠ g ∧ 1 < |(x p).1|) ∧ (p' ≠ l ∧ p' ≠ h ∧ p' ≠ g ∧ 1 < |(x p').1|) ∧ |(x p).1| ≠ |(x p').1| := by
  obtain ⟨a, -, a1, -, -, a2, -⟩ := beside C
  obtain ⟨p₁, p₂, p₃, ⟨b1, -, b3, b4⟩, ⟨c1, -, c3, c4⟩, ⟨d1, -, d3, d4⟩, h12, h13', h23⟩ := homeOne_pick3 C h13 a2 1 |(x g).1|
  have far : ∀ {q}, q ≠ l → |(x q).1| ≠ 1 → 1 < |(x q).1| := fun {q} h1 h2 => lt_of_le_of_ne (one_of C h1) (Ne.symm h2)
  have ng : ∀ {q}, |(x q).1| ≠ |(x g).1| → q ≠ g := fun {q} h1 h2 => h1 (by rw [h2])
  by_cases e1 : p₁ = h
  · exact ⟨p₂, p₃, ⟨c1, fun h' => h12 (by rw [e1, h']), ng c4, far c1 c3⟩, ⟨d1, fun h' => h13' (by rw [e1, h']), ng d4, far d1 d3⟩, h23⟩
  by_cases e2 : p₂ = h
  · exact ⟨p₁, p₃, ⟨b1, e1, ng b4, far b1 b3⟩, ⟨d1, fun h' => h23 (by rw [e2, h']), ng d4, far d1 d3⟩, h13'⟩
  · exact ⟨p₁, p₂, ⟨b1, e1, ng b4, far b1 b3⟩, ⟨c1, e2, ng c4, far c1 c3⟩, h12⟩

/-- **All followers but six cost more than `1/10`**, two colours, `33` robots or more: `SevenOddTwoEleven.eleven_dear` with six for four. -/
theorem homeBand_dear (c2 : (palette col).card = 2) (C : Fix col x y e l) (h33 : 33 ≤ n) {P : Finset (Fin n)} (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (Q : Finset (Fin n)) (hQ6 : Q.card ≤ 6) :
    ∃ j, j ≠ l ∧ j ∉ Q ∧ j ∉ P := by
  by_contra hc
  push Not at hc
  have hnr : (33 : ℝ) ≤ n := by exact_mod_cast h33
  -- by `hc` everybody but `l` and the at most six of `Q` is in `P`, and `P` pays at most `1 / 10`
  obtain ⟨t, ht⟩ : ∃ t, t = Real.pi / ((n : ℝ) * (2 : ℕ)) := ⟨_, rfl⟩
  have hpi : (n : ℝ) * t = Real.pi / 2 := by rw [ht]; push_cast; field_simp
  have t0 : 0 < t := by rw [ht]; have := Real.pi_pos; positivity
  have t1 : t ≤ 0.048 := by
    have := mul_le_mul_of_nonneg_right hnr t0.le
    linarith [Real.pi_lt_d4]
  obtain ⟨k, hh⟩ := id C.ho
  have hhr : (n : ℝ) = 2 * k + 1 := by exact_mod_cast hh
  have hlc : ((e l : ℕ) : ℝ) = k := by rw [SevenOddCount.lead_col C]; unfold half; rw [hhr]; ring
  have hel : (e l : ℕ) = k := by exact_mod_cast hlc
  let f : ℕ → ℝ := fun d => (Real.sin (2 * d * t) - Real.sin (2 * d * t - t)) / 3
  have ew : ∀ j, j ≠ l → wt n (palette col).card e j = f (if (e j : ℕ) < k then k - (e j : ℕ) else (e j : ℕ) - k) := fun j hj => by
    have key : ∀ d : ℕ, |(x j).1| = d → wt n (palette col).card e j = f d := fun d hd => by
      have ea : ang n 2 0 (x j).1 2 = 2 * d * t := by unfold ang; rw [sub_zero, hd, ← ht]; push_cast; ring
      rw [SevenOddSink.wt_eq C hj, c2]; unfold SevenOddTwo.cost; rw [ea, ← ht]
    refine key _ ?_
    rw [SevenSpanOdd.col_at C.hc (C.inn hj), show half n = k by unfold half; rw [hhr]; ring]
    split_ifs with hlt
    · rw [Nat.cast_sub hlt.le, abs_sub_comm, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hlt.le])]
    · have hlt := not_lt.1 hlt
      rw [Nat.cast_sub hlt, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hlt])]
  have sup : ∀ j, j ≠ l → wt n (palette col).card e j ≤ t / 3 := fun j hj => by
    rw [ew j hj]
    show (Real.sin (2 * _ * t) - Real.sin (2 * _ * t - t)) / 3 ≤ t / 3
    linarith [SevenOddCount.sin_step_le (a := 2 * ((if (e j : ℕ) < k then k - (e j : ℕ) else (e j : ℕ) - k : ℕ) : ℝ) * t) t0.le (by linarith)]
  have e1 : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j = 2 * ∑ i ∈ Finset.range k, f (i + 1) := by
    have e3 : ∑ c ∈ Finset.range n, (if c = k then 0 else f (if c < k then k - c else c - k)) = 2 * ∑ i ∈ Finset.range k, f (i + 1) := by rw [hh]; exact SevenOddCount.sum_sides f k
    rw [← e3, ← Fin.sum_univ_eq_sum_range (fun c => if c = k then 0 else f (if c < k then k - c else c - k)), ← Equiv.sum_comp e, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    rw [show (if (e l : ℕ) = k then (0 : ℝ) else f (if (e l : ℕ) < k then k - (e l : ℕ) else (e l : ℕ) - k)) = 0 from ite_eq_left hel, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.ne_of_mem_erase hj
    rw [ew j hj]
    exact (ite_eq_right fun h' => hj (e.injective (Fin.ext (Eq.trans h' hel.symm)))).symm
  have e2 : (1 - Real.sin t) / 6 ≤ ∑ i ∈ Finset.range k, f (i + 1) := by
    have h1 := Finset.sum_range_sub (fun i : ℕ => Real.sin ((2 * i + 1) * t) / 6) k
    have h2 : ∑ i ∈ Finset.range k, (Real.sin ((2 * ((i + 1 : ℕ) : ℝ) + 1) * t) / 6 - Real.sin ((2 * (i : ℝ) + 1) * t) / 6) ≤ ∑ i ∈ Finset.range k, f (i + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hi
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
  have hQ : ∀ j ∈ Q.erase l, j ≠ l := fun j hj => Finset.ne_of_mem_erase hj
  have hP : ∀ j ∈ P, j ≠ l := fun j hj h => hl (h ▸ hj)
  have pos : ∀ j, j ≠ l → 0 ≤ wt n (palette col).card e j := fun j hj => (SevenOddSink.wt_pos C hj).le
  have a1 : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ ∑ j ∈ P ∪ Q.erase l, wt n (palette col).card e j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => pos j ((Finset.mem_union.1 hj).elim (hP j) (hQ j))
    have hj := Finset.ne_of_mem_erase hj
    by_cases h1 : j ∈ Q
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hj, h1⟩)
    · exact Finset.mem_union_left _ (hc j hj h1)
  have a2 := Finset.sum_union_inter (s₁ := P) (s₂ := Q.erase l) (f := fun j => wt n (palette col).card e j)
  have a3 : 0 ≤ ∑ j ∈ P ∩ Q.erase l, wt n (palette col).card e j := Finset.sum_nonneg fun j hj => pos j (hP j (Finset.mem_inter.1 hj).1)
  have a4 := Finset.sum_le_card_nsmul (Q.erase l) (fun j => wt n (palette col).card e j) (t / 3) fun j hj => sup j (hQ j hj)
  have a5 : (((Q.erase l).card : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans hQ6
  rw [nsmul_eq_mul] at a4
  have b3 : (((Q.erase l).card : ℕ) : ℝ) * (t / 3) ≤ 6 * (t / 3) := mul_le_mul_of_nonneg_right a5 (by linarith)
  linarith [Real.sin_le t0.le]

/-- **Two followers of one rank on different distances**: one of them is exactly on its row of the pattern. -/
theorem homeBand_exact {F : Fin n → Prop} (hP : Pat col x F M) (h1 : F p) (h2 : F p') (hne : |(x p).1| ≠ |(x p').1|) : (x p).2 = M - rr col p ∨ (x p').2 = M - rr col p' := by
  by_contra hc
  push Not at hc
  exact hne (hP.2 p p' h1 h2 hc.1 hc.2)

/-- **A target below the band**: all followers nearer to the middle are on their rows or lower. -/
def HomeBandNr (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop :=
  ∀ a, a ≠ l → (y a).2 < ρ - 1 / 10 → ∀ j, j ≠ l → |(x j).1| < |(x a).1| → (x j).2 ≤ rowOf col ρ j

/-- **The state while no follower rises**: the account of `SevenOddHomecoming` with its companions, the depth of the leader, `HomeOneSink` and `HomeBandNr`. -/
structure HomeBandCore (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ : ℝ) : Prop where
  S : Sides col x y l ρ
  N : HomeBandNr col x y l ρ
  B : HomeOneBook col x y e l ρ
  dep : ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2
  Z : HomeOneSink x y l ρ

/-- What the account says about the places and targets. -/
theorem HomeBandCore.fo (K : HomeBandCore col x y e l ρ) (C : Fix col x y e l) : ((x l).2 ≤ ρ ∧ (y l).2 ≤ ρ) ∧ ∀ j, j ≠ l → ρ - 13 / 5 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ ρ := by
  obtain ⟨V, P, q, k, I, -⟩ := K.B
  refine ⟨I.xl, fun j hj => ?_⟩
  obtain ⟨f1, f2, f3⟩ := I.fo j hj
  exact ⟨by linarith [I.lv], f2, f3.trans (I.top C)⟩

theorem HomeBandCore.sides (K : HomeBandCore col x y e l ρ) (C : Fix col x y e l) : 0 ≤ (x l).1 * (y l).1 ∧ (2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|) := by
  obtain ⟨V, P, q, k, I, -⟩ := K.B
  exact I.sides C

/-- **A move.** -/
theorem HomeBandCore.move (K : HomeBandCore col x y e l ρ) (C : Fix col x y e l) (C' : Fix col x' y e l) (hm : Mv x y x') : HomeBandCore col x' y e l ρ := by
  have fo := (K.fo C).2
  have sd := (K.sides C).1
  obtain ⟨S, N, ⟨V, P, q, k, I, W, D⟩, d, Z⟩ := K
  refine ⟨homecoming_move S I C hm C', fun a ha h1 j hj hlt => ?_, ⟨V, P, q, k, I.move C hm C', W.move hm, stop_md_move D I C hm⟩, ⟨hm.ge d.1 d.2, d.2⟩, Z.move sd (fun j hj => (fo j hj).2.1) hm⟩
  rw [C.same C' hj, C.same C' ha] at hlt
  exact (hm.le le_rfl (fo j hj).2.1).trans (N a ha h1 j hj hlt)

/-- **Nobody is on its row for `ρ` or lower.** -/
def HomeBandAbove (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop := ∀ j, j ≠ l → rowOf col ρ j < (x j).2

/-- Then all followers but the two next to the middle have old targets. -/
theorem HomeBandCore.old (K : HomeBandCore col x y e l ρ) (C : Fix col x y e l) (A : HomeBandAbove col x l ρ) (hp : p ≠ l) (hf : 1 < |(x p).1|) : ρ - 1 / 10 ≤ (y p).2 := by
  by_contra hc
  obtain ⟨a, -, a1, -, -, a2, -⟩ := beside C
  exact absurd (K.N p hp (not_le.1 hc) a a1 (by rw [a2]; exact hf)) (not_le.2 (A a a1))

/-- **A leader that looks from the middle column** and does not see a pattern of all followers: it stays on the column; or it goes sideways, and then a follower is more than `3/4` lower or all are `6` higher; or it is on a level for which all are good. -/
theorem homeBand_mid (C : Fix col x y e l) (c2 : (palette col).card = 2) (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hP : ¬ ∃ M, Pat col x (fun j => j ≠ l) M) (hT : Turn col x l d z) :
    z.1 = 0 ∨ (z.2 = (x l).2 ∧ ((∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 3 / 4) ∨ ∀ j, j ≠ l → (x l).2 + 6 ≤ (x j).2)) ∨ ∀ j, j ≠ l → Gd col x (x l).2 j := by
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (C.inn hj b hb)
  have e1 : z.1 = (x l).1 + β * (t.1 - (x l).1) := by rw [hz]; rfl
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · obtain ⟨-, -, b, l', hl', hne⟩ := (SevenOver.homeAt_iff hA).1 hH'
    obtain ⟨rfl, rfl⟩ := C.ld hl'
    exact absurd h0 hne
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd C.ho).1 hb'
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, hBot, hB⟩
  · right; right
    have hSnd : Snd col x l := by
      refine ⟨c, hcK, ?_⟩
      have h' := hS'
      rw [Length.sight_insert _ hQ rfl] at h'
      have h := Length.sound_down (-(x l).2) h'
      have back : ∀ S : GridView m, Length.down (-(x l).2) (Length.down (x l).2 S) = S := fun S => by
        unfold Length.down
        rw [Finset.image_image]
        refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
        show (((q.1.1, q.1.2 - (x l).2 - -(x l).2), q.2) : (ℝ × ℝ) × Fin m) = q
        rw [sub_neg_eq_add, sub_add_cancel]
      rwa [back] at h
    exact (SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hSnd).resolve_left hP
  rw [hTq] at hBot
  obtain ⟨⟨q, hq, -, hqw⟩, hlow⟩ := hBot
  obtain ⟨j₀, hj₀, rfl⟩ := (hQ q).1 hq
  have hqw : (x j₀).2 - (x l).2 = w := hqw
  have low : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hlow _ (hQ.mem hj) (C.fol hj)
  unfold BreakAt at hB
  rw [offs_mid, c2, h0, abs_zero] at hB
  push_cast at hB
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h6, ht⟩ | ⟨-, ⟨h4, ht⟩ | ⟨-, ht⟩⟩⟩
  · norm_num at h
  · right; left
    exact ⟨by rw [e2, ht]; ring, .inr fun j hj => by linarith [low j hj]⟩
  · exact .inr (.inl ⟨by rw [e2, ht]; ring, .inl ⟨j₀, hj₀, by linarith [h4.2]⟩⟩)
  · left
    rw [e1, ht, h0]
    simp

/-- **All followers are good for at most one level.** -/
theorem homeBand_level (T : LevTm col l h) (C : Fix col x y e l) (h1 : ∀ j, j ≠ l → Gd col x Ξ j) (h2 : ∀ j, j ≠ l → Gd col x V j) : Ξ = V := by
  obtain ⟨p, p1, p2, -⟩ := homeLeft_other C.hn l h h h
  have u1 := h1 h T.il
  have u2 := h1 p p1
  have u3 := h2 h T.il
  have u4 := h2 p p1
  unfold Gd at u1 u2 u3 u4
  rw [row_eq] at u1 u2 u3 u4
  rcases T.or p1 p2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at u1 u3 <;> rw [r2] at u2 u4 <;>
    rcases u1 with h | h <;> rcases u2 with h' | h' <;> rcases u3 with h'' | h'' <;> rcases u4 with h''' | h''' <;> linarith

/-- **The leader looks** and does not see a pattern of all followers: `SevenOddHomeOne.homeOne_sinks` for both ranks of `h`. -/
theorem homeBand_sinks (T : LevTm col l h) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l d (y' l)) (hx : ∀ j, j ≠ l → (x j).2 ≤ ρ)
    (hP : (x l).1 = 0 → ¬ ∃ M, Pat col x (fun j => j ≠ l) M) : HomeOneSink x y' l ρ := fun h0 => by
  have z0 : |(0 : ℝ)| < 2 / 5 := by rw [abs_zero]; norm_num
  have hlt : |(x l).1| < 2 / 5 := by rw [h0]; exact z0
  have hH : ∀ H, ¬ SevenOver.HomeX x H := fun H h => by
    obtain ⟨-, h2, b, l', hl', hne⟩ := h
    obtain ⟨rfl, rfl⟩ := C.ld hl'
    exact hne h0
  have low : ∀ hS : Snd col x l, ∀ j, j ≠ l → Gd col x (x l).2 j := fun hS => (SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS).resolve_left (hP h0)
  have hr := rr_one col
  have gap : Snd col x l → ∀ j, j ≠ l → (x j).2 < (x l).2 - 1 / 10 → (x j).2 < (x l).2 - 3 / 4 := fun hS j j1 j2 => by
    rcases low hS j j1 with h | h
    · linarith
    · rw [row_eq] at h; linarith [hr j]
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h, -⟩ | K | ⟨hS, hSd⟩
  · exact absurd h0 h
  · refine ⟨K.le, ?_⟩
    rcases homeOne_side C c2 hlt hW hH hT with h | ⟨h1, h2⟩ | ⟨hS, -⟩
    · exact .inl h
    · exact .inr ⟨h1, h2.imp_right fun ⟨h3, h4⟩ => ⟨by linarith [h3 h T.il, hx h T.il], h4⟩⟩
    · refine (K.bk (.inl hlt.le)).imp_right ?_
      rintro (⟨h1, j, j1, j2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, .inl ⟨j, j1, gap hS j j1 j2⟩⟩
      · refine ⟨h2, .inr ⟨?_, h1.le⟩⟩
        have := h3 h T.il
        rw [c2] at this; push_cast at this; linarith [hx h T.il]
  · rcases hSd with h | ⟨-, ⟨M, h, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩⟩
    · rw [h]; exact ⟨le_rfl, .inl hlt⟩
    · exact absurd ⟨M, h⟩ (hP h0)
    · have eΞ : Ξ = (x l).2 := homeBand_level T C hG (low hS)
      rcases h with ⟨-, -, q, hq, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · obtain ⟨-, r2, r3, r4⟩ := C.ray hq b0 b1 h
        exact ⟨by rw [← eΞ]; exact r3, .inl (r4.trans_lt (by norm_num))⟩
      · exact absurd h0 h
      · have : y' l = x l := by
          rw [h, eΞ, show ((0 : ℝ), (x l).2) = x l from Prod.ext h0.symm rfl]; unfold partWay; ext <;> simp
        rw [this]; exact ⟨le_rfl, .inl hlt⟩

/-- **A *Look* keeps the state**, if the leader does not see a pattern of all followers and no follower gets a new target while the leader is on the middle column. -/
theorem HomeBandCore.look (K : HomeBandCore col x y e l ρ) (T : LevTm col l h) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j)
    (hT : Turn col x g d (y' g)) (hl : g = l → (x l).1 = 0 → ¬ ∃ M, Pat col x (fun j => j ≠ l) M) (hg : g ≠ l → (x l).1 = 0 → y' g = x g) : HomeBandCore col x y' e l ρ := by
  have fo := (K.fo C).2
  have low : ∀ j, j ≠ l → ρ - 13 / 5 ≤ (x j).2 := fun j hj => (fo j hj).1.trans (fo j hj).2.1
  obtain ⟨S, N, ⟨V, P, q, k, I, W, D⟩, dep, Z⟩ := id K
  by_cases hgl : g = l
  · subst hgl
    refine ⟨homecoming_lead S I C c2 hW hy hT, fun a ha h1 => N a ha (by rw [← hy a ha]; exact h1), (eleven_lead_any I W C c2 D hW hyg hy hT).resolve_left fun h => hl rfl h.1 h.2, ⟨dep.1, ?_⟩,
      homeBand_sinks T C c2 hW hT (fun j hj => (fo j hj).2.2) (hl rfl)⟩
    by_cases h0 : (x g).1 = 0
    · exact (lev_deep_mid low C c2 h0 hW hT dep.1).resolve_left (hl rfl h0)
    · exact stop_deep low C c2 (fun h => h0 h.1) hW hT dep.1
  have hyl : y' l = y l := hy l (Ne.symm hgl)
  by_cases hz : y' g = x g
  · have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact K
  have h0 : (x l).1 ≠ 0 := fun h => hz (hg hgl h)
  refine ⟨(homecoming_foll S I C c2 hW hgl hyg hy hT).resolve_left fun h => h0 h.1, fun a ha h1 j hj hlt => ?_, ?_, ⟨dep.1, by rw [hyl]; exact dep.2⟩, fun h => absurd h h0⟩
  · by_cases hag : a = g
    · subst hag
      obtain ⟨Ξ, k', k1, k2, hs, hG, hN, -⟩ := nearer C hW h0 hgl (look_of hT) hz
      obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hgl k1 k2 hs
      obtain ⟨-, v2, -⟩ := I.level C c2 hG f3.le f2.le (by linarith)
      exact (hN j hj hlt).le.trans (SevenOddLarge.row_le (v2.trans (I.top C)) j)
    · exact N a ha (by rw [← hy a hag]; exact h1) j hj hlt
  · rcases eleven_foll I W C c2 hW hgl hyg hy hT with h | h | ⟨-, V', P', q', k', I', Q'⟩
    · exact absurd h.1 h0
    · exact absurd h.1 h0
    · exact ⟨V', P', q', k', I', Q', fun h => absurd h h0⟩

/-- An unpaid follower that is not called has an old target, or it rests on its row for the level. -/
theorem homeBand_unpaid {P : Finset (Fin n)} {q : Fin n} {k : ℕ} (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (Q : Finset (Fin n)) (hQ : Q.card ≤ 5) :
    ∃ p, p ≠ l ∧ p ≠ q ∧ p ∉ Q ∧ p ∉ P ∧ (ρ - 1 / 10 ≤ (y p).2 ∨ Dn col x y V p) := by
  obtain ⟨p, p1, p2, p3⟩ := homeBand_dear c2 C h33 I.nl (by linarith [I.lv, I.pay]) (insert q Q) ((Finset.card_insert_le _ _).trans (by omega))
  rw [Finset.mem_insert, not_or] at p2
  exact ⟨p, p1, p2.1, p2.2, p3, I.gd p p1 p2.1 p3⟩

/-- **No pattern contains `h` while it is high**: the other followers have the other rank. -/
theorem HomeBandCore.nopat (K : HomeBandCore col x y e l ρ) (T : LevTm col l h) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (hx : ρ - 7 / 20 ≤ (x h).2) (hgh : g ≠ h) {F : Fin n → Prop} (hF : ∀ j, j ≠ l → j ≠ g → F j) : ¬ ∃ M, Pat col x F M := by
  rintro ⟨M, hP⟩
  have fo := (K.fo C).2
  obtain ⟨V, P, q, k, I, -⟩ := K.B
  have hρ := I.top C
  have hlv := I.lv
  obtain ⟨p, p1, -, p2, -, p3⟩ := homeBand_unpaid I C c2 h33 {h, g} (Finset.card_le_two.trans (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at p2
  obtain ⟨a1, a2⟩ := hP.1 h (hF h T.il (Ne.symm hgh))
  obtain ⟨b1, b2⟩ := hP.1 p (hF p p1 p2.2)
  obtain ⟨-, f2, f3⟩ := fo p p1
  have g3 := (fo h T.il).2.2
  rcases p3 with h' | ⟨-, h'⟩ <;> rcases T.or p1 p2.1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at a1 a2 <;> rw [r2] at b1 b2 <;> try rw [row_eq, r2] at h'
  all_goals linarith

/-- **The level of a pattern that contains the far followers**: a far one is exactly on its row, and it is in the band. -/
theorem HomeBandCore.pat_level (K : HomeBandCore col x y e l ρ) (A : HomeBandAbove col x l ρ) (C : Fix col x y e l) (h33 : 33 ≤ n) (g : Fin n) {F : Fin n → Prop} (hF : ∀ j, j ≠ l → j ≠ h → j ≠ g → F j) (hP : Pat col x F M) :
    ∃ p, p ≠ l ∧ p ≠ h ∧ 1 < |(x p).1| ∧ (x p).2 = M - rr col p ∧ ρ - 1 / 10 ≤ (x p).2 ∧ (x p).2 ≤ ρ := by
  obtain ⟨p, p', ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, hne⟩ := homeBand_two C (by omega) h g
  have fo := (K.fo C).2
  rcases homeBand_exact hP (hF p a1 a2 a3) (hF p' b1 b2 b3) hne with h' | h'
  · exact ⟨p, a1, a2, a4, h', (K.old C A a1 a4).trans (fo p a1).2.1, (fo p a1).2.2⟩
  · exact ⟨p', b1, b2, b4, h', (K.old C A b1 b4).trans (fo p' b1).2.1, (fo p' b1).2.2⟩

/-- **No pattern contains `h`** while nobody is on its row, unless `h` has the last rank and is low. -/
theorem HomeBandCore.nopat_above (K : HomeBandCore col x y e l ρ) (T : LevTm col l h) (A : HomeBandAbove col x l ρ) (C : Fix col x y e l) (h33 : 33 ≤ n) (nz : rr col h = 2 → ρ - 5 / 6 < (x h).2) (hgh : g ≠ h) {F : Fin n → Prop}
    (hF : ∀ j, j ≠ l → j ≠ g → F j) : ¬ ∃ M, Pat col x F M := by
  rintro ⟨M, hP⟩
  obtain ⟨p, p1, p2, -, p3, p4, p5⟩ := K.pat_level A C h33 g (fun j j1 _ j3 => hF j j1 j3) hP
  obtain ⟨a1, a2⟩ := hP.1 h (hF h T.il (Ne.symm hgh))
  have g3 := ((K.fo C).2 h T.il).2.2
  rcases T.or p1 p2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at a1 a2 <;> rw [r2] at p3
  · linarith
  · linarith [nz (by exact_mod_cast r1)]

/-- **`h` looks and gets a new target while the leader is on the middle column**: it was close to the highest of the others, and it rises to it, or at least by `d`. -/
theorem HomeBandCore.rise (K : HomeBandCore col x y e l ρ) (T : LevTm col l h) (A : HomeBandAbove col x l ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (nz : rr col h = 2 → ρ - 5 / 6 < (x h).2) (h0 : (x l).1 = 0)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x h d z) (hz : z ≠ x h) :
    ((x h).2 < z.2 ∧ ρ - 7 / 20 ≤ (x h).2) ∧ ∃ p, p ≠ l ∧ p ≠ h ∧ 1 < |(x p).1| ∧ z.2 ≤ (x p).2 ∧ (∀ a, a ≠ l → a ≠ h → (x a).2 ≤ (x p).2) ∧ (z.2 = (x p).2 ∨ (x h).2 + d ≤ z.2) := by
  have g3 := ((K.fo C).2 h T.il).2.2
  rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 T.il hW (look_of hT) with h' | ⟨M, k, L⟩
  · exact absurd h' hz
  obtain ⟨-, M', k', k1', k2', hP', hown', -, hg⟩ := (goal C T.il hW hT hz).resolve_right fun h => h.1 h0
  have lvl : ∀ {M : ℝ} {k : ℕ}, 1 ≤ k → k ≤ (palette col).card → Pat col x (fun j => j ≠ l ∧ j ≠ h) M → M - k - 1 / 4 ≤ (x h).2 → (x h).2 ≤ M - k →
      ∃ p, p ≠ l ∧ p ≠ h ∧ 1 < |(x p).1| ∧ (x p).2 = M - k ∧ k = rr col p ∧ ρ - 1 / 10 ≤ (x p).2 := fun {M k} k1 k2 hP g1 g2 => by
    obtain ⟨p, p1, p2, pf, p3, p4, p5⟩ := K.pat_level A C h33 h (fun j j1 j2 _ => ⟨j1, j2⟩) hP
    rw [c2] at k2
    have hk : k = 1 ∨ k = 2 := by omega
    have key : k = rr col p := by
      rcases T.or p1 p2 with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · have r2' : rr col p = 2 := by exact_mod_cast r2
        rcases hk with rfl | rfl
        · rw [r2] at p3; push_cast at g1 g2; linarith
        · exact r2'.symm
      · have r2' : rr col p = 1 := by exact_mod_cast r2
        rcases hk with rfl | rfl
        · exact r2'.symm
        · have := nz (by exact_mod_cast r1)
          rw [r2] at p3; push_cast at g1 g2; linarith
    exact ⟨p, p1, p2, pf, by rw [p3, key], key, p4⟩
  obtain ⟨p, p1, p2, pf, p3, p4, p5⟩ := lvl L.k1 L.k2 L.pat L.own.1 L.own.2
  obtain ⟨p', p1', p2', pf', p3', p4', p5'⟩ := lvl k1' k2' hP' hown'.1 hown'.2
  have rk : ∀ a, a ≠ l → a ≠ h → rr col a = rr col p := fun a a1 a2 => by have := T.two a a1 a2; have := T.two p p1 p2; omega
  have top : ∀ {M : ℝ}, Pat col x (fun j => j ≠ l ∧ j ≠ h) M → ∀ a, a ≠ l → a ≠ h → (x a).2 ≤ M - rr col p := fun hP a a1 a2 => by rw [← rk a a1 a2]; exact (hP.1 a ⟨a1, a2⟩).2
  have ekk : k' = k := by rw [p4', p4]; exact rk p' p1' p2'
  subst ekk
  have t1 := top hP' p p1 p2
  have t2 := top L.pat p' p1' p2'
  rw [← p4] at t1 t2
  have hM : M = M' := by linarith
  subst hM
  obtain ⟨n1, n2⟩ := L.new
  obtain ⟨o1, o2⟩ := L.own
  have hge : (x h).2 ≤ z.2 := not_lt.1 fun h' => by
    have := (L.down h').1
    have := T.two p p1 p2
    have := T.eq
    omega
  have hlt : (x h).2 < z.2 := lt_of_le_of_ne hge fun h' => hz (Prod.ext L.side h'.symm)
  refine ⟨⟨hlt, by linarith⟩, p, p1, p2, pf, by rw [p3]; exact n2, fun a a1 a2 => by rw [p3, p4]; exact top L.pat a a1 a2, ?_⟩
  rcases hg with h' | h' | h'
  · exact .inl (by rw [p3]; exact h')
  · linarith
  · right
    by_contra hc
    push Not at hc
    have t := mul_self_lt_mul_self (by linarith : 0 ≤ z.2 - (x h).2) (by linarith : z.2 - (x h).2 < d)
    linarith [(by ring : (z.2 - (x h).2) ^ 2 = (z.2 - (x h).2) * (z.2 - (x h).2)), sq d, (by ring : d * d = d ^ 2)]

/-- **What keeps the leader from a complete break while `h` is high**: it stays less than `2/5` out, or it is deep, or another follower is low. -/
def HomeBandAway (x y : Fin n → ℝ × ℝ) (l h : Fin n) (ρ : ℝ) : Prop :=
  (|(x l).1| < 2 / 5 ∧ |(y l).1| < 2 / 5) ∨ ((x l).2 ≤ ρ - 5 ∧ (y l).2 ≤ ρ - 5) ∨ ∃ c, c ≠ l ∧ c ≠ h ∧ (x c).2 < ρ - 13 / 20

theorem HomeBandAway.move (A : HomeBandAway x y l h ρ) (fo : ∀ j, j ≠ l → j ≠ h → (y j).2 ≤ (x j).2) (hm : Mv x y x') : HomeBandAway x' y l h ρ := by
  rcases A with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨c, c1, c2, c3⟩
  · refine .inl ⟨?_, a2⟩
    obtain ⟨β, b0, b1, hβ⟩ := hm l
    have e1 : (x' l).1 = (1 - β) * (x l).1 + β * (y l).1 := by rw [hβ]; unfold partWay; simp only; ring
    rw [e1]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)]
    rcases b1.lt_or_eq with b1 | b1
    · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 a1), mul_nonneg b0 (sub_pos.2 a2).le]
    · rw [b1]; linarith
  · exact .inr (.inl ⟨hm.le a1 a2, a2⟩)
  · exact .inr (.inr ⟨c, c1, c2, ((homeOne_way hm c).2 (fo c c1 c2)).2.trans_lt c3⟩)

/-- **The leader looks.** -/
theorem HomeBandAway.look (A : HomeBandAway x y l h ρ) (hl : h ≠ l) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hyl : y l = x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l d (y' l))
    (lo : ρ - 7 / 20 ≤ (x h).2) (hh : (x h).2 ≤ ρ) (hxl : (x l).2 ≤ ρ) (hP : ¬ ∃ M, Pat col x (fun j => j ≠ l) M) : HomeBandAway x y' l h ρ := by
  have hr := rr_one col
  -- a level under which all followers are good
  have gd : ∀ {Ξ}, (∀ j, j ≠ l → Gd col x Ξ j) → ρ - 7 / 20 ≤ Ξ := fun {Ξ} hG => by
    rcases hG h hl with h' | h'
    · linarith
    · rw [row_eq] at h'; linarith [hr h]
  have off : (x l).1 ≠ 0 → Snd col x l → ρ - 7 / 20 - 1 / 3 ≤ (x l).2 := fun h0 hS => by
    obtain ⟨-, Ξ, g', hg', ⟨t, t0, t1, ht⟩, -, hf⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
    obtain ⟨-, a1, -, -⟩ := C.ray hg' t0 t1 ht
    rcases hf h hl with h' | h' | ⟨-, h', -⟩
    · linarith
    · rw [row_eq] at h'; linarith [hr h]
    · linarith
  have mid : (x l).1 = 0 → Snd col x l → ∀ j, j ≠ l → Gd col x (x l).2 j := fun h0 hS => (SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS).resolve_left hP
  rcases A with ⟨a1, -⟩ | ⟨a1, -⟩ | h'
  · have out : ∀ {β : ℝ} {v : ℝ}, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, v) β → |(y' l).1| < 2 / 5 := fun {β v} b0 b1 hz => by
      have : (y' l).1 = (1 - β) * (x l).1 := by rw [hz]; unfold partWay; simp only; ring
      rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
      nlinarith [abs_nonneg (x l).1]
    have home : ∀ {V}, (x l).1 ≠ 0 → (∀ j, j ≠ l → (x j).2 = V) → (x l).2 = V + |(x l).1| / 4 → |(y' l).1| < 2 / 5 := fun {V} h0 h1 h3 => by
      obtain ⟨β, b0, b1, hz⟩ := SevenOddWrongCalls.home_turn C hT h0 h1 a1.le h3
      exact out b0 b1 hz
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, V, h1, -, h3⟩ | K | ⟨hS, hSd⟩
    · exact .inl ⟨a1, home h0 h1 h3⟩
    · by_cases hH : ∃ H, SevenOver.HomeX x H
      · obtain ⟨H, h1, h2, b, l', hl', hne⟩ := hH
        obtain ⟨rfl, rfl⟩ := C.ld hl'
        have := (h2 0 l' hl').2
        rw [offs_mid] at this
        exact .inl ⟨a1, home hne (fun j hj => h1 j (C.inn hj)) this⟩
      rcases homeOne_side C c2 a1 hW (fun H h => hH ⟨H, h⟩) hT with h' | ⟨h1, ⟨j, j1, j2⟩ | ⟨h2, -⟩⟩ | ⟨hS, hz⟩
      · exact .inl ⟨a1, h'⟩
      · exact .inr (.inr ⟨j, j1, fun h' => by rw [h'] at j2; linarith, by linarith⟩)
      · have := h2 h hl
        exact .inr (.inl ⟨by linarith, by linarith⟩)
      · rcases hz with hz | hG
        · exact .inl ⟨a1, by rw [hz]; exact a1⟩
        rcases K.bk (.inl a1.le) with h' | ⟨-, j, j1, j2⟩ | ⟨-, h1, h2⟩
        · exact .inl ⟨a1, h'⟩
        · obtain ⟨Ξ, g1, g2, g3⟩ : ∃ Ξ, (∀ j, j ≠ l → Gd col x Ξ j) ∧ (x l).2 ≤ Ξ ∧ Ξ - 1 / 3 ≤ (x l).2 := by
            by_cases h0 : (x l).1 = 0
            · exact ⟨_, mid h0 hS, le_rfl, by linarith⟩
            · obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
              have hG := hG Ξ hSr
              obtain ⟨g', hg', ⟨t, t0, t1, ht⟩, -, -⟩ := hSr
              obtain ⟨-, a1, a2, -⟩ := C.ray hg' t0 t1 ht
              exact ⟨Ξ, hG, a2, a1⟩
          have hΞ : Ξ ≤ ρ := by
            rcases g1 h hl with h' | h'
            · linarith
            · rw [row_eq] at h'; linarith [hr h]
          have hj : (x j).2 < ρ - 13 / 20 := by
            rcases g1 j j1 with h' | h'
            · linarith
            · rw [row_eq] at h'; linarith [hr j]
          exact .inr (.inr ⟨j, j1, fun h' => by rw [h'] at hj; linarith, hj⟩)
        · have := h2 h hl
          rw [c2] at this; push_cast at this
          exact .inr (.inl ⟨by linarith, by linarith⟩)
    · refine .inl ⟨a1, ?_⟩
      rcases id hSd with h' | ⟨-, ⟨M, h', -⟩ | ⟨Ξ, hG, β, b0, b1, h'⟩⟩
      · rw [h']; exact a1
      · exact absurd ⟨M, h'⟩ hP
      · rcases h' with ⟨-, -, q, hq, h'⟩ | ⟨h0, -⟩ | ⟨-, h'⟩
        · obtain ⟨-, -, -, r4⟩ := C.ray hq b0 b1 h'
          exact r4.trans_lt (by norm_num)
        · by_cases hz : y' l = x l
          · rw [hz]; exact a1
          obtain ⟨Ξ', q, hq, -, t, t', -, -, t0, t1, -, h', -⟩ := SevenOddSink.serve C h0 hS hSd hz
          obtain ⟨-, -, -, r4⟩ := C.ray hq t0 t1 h'
          exact r4.trans_lt (by norm_num)
        · exact out b0 b1 h'
  · refine .inr (.inl ⟨a1, ?_⟩)
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -, h3⟩ | K | ⟨hS, -⟩
    · exfalso; linarith [h1 h hl, abs_nonneg (x l).1]
    · exact K.le.trans a1
    · exfalso
      by_cases h0 : (x l).1 = 0
      · linarith [gd (mid h0 hS)]
      · linarith [off h0 hS]
  · exact .inr (.inr h')

/-- **A complete break is settled**, with a witness that is not `h`. -/
theorem HomeBandAway.bk (A : HomeBandAway x y l h ρ) (lo : ρ - 7 / 20 ≤ (x h).2) (B : StopBk x y l ρ) (hx : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5) :
    |(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ j ≠ h ∧ (x j).2 < (x l).2 - 1 / 10) ∨ (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ ρ - 6) := by
  refine (B hx).elim .inl fun B => ?_
  rcases B with ⟨h1, j, j1, j2⟩ | h'
  · by_cases hj : j = h
    · subst hj
      rcases A with ⟨-, h2⟩ | ⟨h2, -⟩ | ⟨c, c1, c2, c3⟩
      · exact .inl h2
      · linarith
      · exact .inr (.inl ⟨h1, c, c1, c2, by linarith⟩)
    · exact .inr (.inl ⟨h1, j, j1, hj, j2⟩)
  · exact .inr (.inr h')

theorem HomeBandAway.bk' (A : HomeBandAway x y l h ρ) (fo : ∀ j, j ≠ l → j ≠ h → (y j).2 ≤ (x j).2) (lo : ρ - 7 / 20 ≤ (x h).2) (B : StopBk x y l ρ) : HomeOneBk x y l ρ :=
  fun hx => (A.bk lo B hx).imp_right (Or.imp_left fun ⟨h1, j, j1, j2, j3⟩ => ⟨h1, j, j1, fo j j1 j2, j3⟩)

/-- **The follower `h` is put higher**: the state is kept, if the new height is not above the level, not above a homecoming, and not above `ρ - 1/12` when all were below because of a call next to the middle. -/
theorem HomeBandCore.put {P : Finset (Fin n)} {q : Fin n} {k : ℕ} (K : HomeBandCore col x y e l ρ) (C : Fix col x y e l) (hl : h ≠ l) (A : HomeBandAway x y l h ρ) (hyh : y h = x h) (lo : ρ - 7 / 20 ≤ (x h).2)
    {x₂ y₂ : Fin n → ℝ × ℝ} (hx : ∀ j, j ≠ h → x₂ j = x j) (hy : ∀ j, j ≠ h → y₂ j = y j) (hx1 : (x₂ h).1 = (x h).1) (hyx : y₂ h = x₂ h) (up : (x h).2 < (x₂ h).2)
    (I : StopAcc col x y e l ρ V P q k) (W : ElevenStrict col x y l V q) (D : Md x y l ρ V P) (f1 : (x₂ h).2 ≤ V)
    (f2 : (∃ a, a ≠ l ∧ Cl col x y ρ a ∧ |(x a).1| = 1) → (∀ j, j ≠ l → (x j).2 ≤ ρ - 1 / 12) → (x₂ h).2 ≤ ρ - 1 / 12)
    (f3 : (∀ j, j ≠ l → (x j).2 ≤ (x l).2 ∧ (x j).2 ≤ (y l).2) → (∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2) → (x₂ h).2 ≤ (x l).2 ∧ (x₂ h).2 ≤ (y l).2) :
    HomeBandCore col x₂ y₂ e l ρ := by
  have hr := rr_one col
  have fo := (K.fo C).2
  obtain ⟨S, N, -, dep, Z⟩ := K
  have xl : x₂ l = x l := hx l hl.symm
  have yl : y₂ l = y l := hy l hl.symm
  have hyh2 : (y h).2 = (x h).2 := by rw [hyh]
  have hyx2 : (y₂ h).2 = (x₂ h).2 := by rw [hyx]
  have x1 : ∀ j, (x₂ j).1 = (x j).1 := fun j => by
    by_cases h' : j = h
    · rw [h']; exact hx1
    · rw [hx j h']
  have hV := I.top C
  have hlow : ∀ v ≤ ρ, rowOf col v h < (x h).2 := fun v hv => by rw [row_eq]; linarith [hr h]
  have cl : ∀ a, Cl col x₂ y₂ ρ a → Cl col x y ρ a := fun a ⟨h1, h2⟩ => by
    by_cases ha : a = h
    · subst ha; exact ⟨by linarith, hlow ρ le_rfl⟩
    · rw [hy a ha] at h1; rw [hx a ha] at h2; exact ⟨h1, h2⟩
  have gone : ∀ {b}, Gone x y l b → Gone x₂ y₂ l b := fun {b} ⟨h1, h2⟩ => by
    unfold Gone; rw [xl, yl]; exact ⟨lev_out h1, h2⟩
  have dn : ∀ j, Dn col x y V j → Dn col x₂ y₂ V j ∧ j ≠ h := fun j h1 => by
    have hj : j ≠ h := fun h' => by have := h1.2; rw [h'] at this; linarith [hlow V hV]
    refine ⟨?_, hj⟩
    unfold Dn at h1 ⊢; rw [hx j hj, hy j hj]; exact h1
  have old : ∀ j, ρ - 1 / 10 ≤ (y j).2 → ρ - 1 / 10 ≤ (y₂ j).2 := fun j h1 => by
    by_cases hj : j = h
    · subst hj; linarith
    · rw [hy j hj]; exact h1
  refine ⟨⟨fun a a1 a2 j j1 j2 => ?_, fun a a1 a2 a3 => ?_, fun a b a1 b1 a2 b2 a3 b3 => gone (S.two a b a1 b1 (cl a a2) (cl b b2) (by rw [← x1]; exact a3) (by rw [← x1, ← x1]; exact b3))⟩,
    fun a a1 a2 j j1 j2 => ?_, ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => ?_, fun j j1 j2 j3 => ?_, by rw [xl, yl]; exact I.xl, fun h' => ?_, ?_, ?_⟩, fun j j1 j2 => ?_, fun h' => ?_⟩, by rw [xl, yl]; exact dep, fun h' => ?_⟩
  · rw [x1, x1] at j2
    have t := S.nr a a1 (cl a a2) j j1 j2
    by_cases hj : j = h
    · subst hj; linarith [hlow ρ le_rfl]
    · rw [hx j hj]; exact t
  · rw [x1] at a3; rw [xl, x1]
    refine (S.one a a1 (cl a a2) a3).imp (fun ⟨h1, h2⟩ => ⟨h1, gone h2⟩) fun h1 j j1 => ?_
    by_cases hj : j = h
    · subst hj; exact f2 ⟨a, a1, cl a a2, a3⟩ h1
    · rw [hx j hj]; exact h1 j j1
  · rw [x1, x1] at j2
    have t := N a a1 (not_le.1 fun h' => absurd (old a h') (not_le.2 a2)) j j1 j2
    by_cases hj : j = h
    · subst hj; linarith [hlow ρ le_rfl]
    · rw [hx j hj]; exact t
  · by_cases hj' : j = h
    · subst hj'; exact ⟨by linarith [(I.fo j hj).1], hyx2.le, f1⟩
    · rw [hx j hj', hy j hj']; exact I.fo j hj
  · exact (I.gd j j1 j2 j3).imp (old j) fun h' => (dn j h').1
  · rw [xl] at h'
    rw [xl, yl]
    exact (I.hh h').imp_right fun h1 j j1 j2 j3 => old j (h1 j j1 j2 j3)
  · unfold StopBk
    rw [xl, yl]
    exact fun h' => (A.bk lo I.bk h').imp_right fun h' => h'.imp_left fun ⟨h1, j, j1, j2, j3⟩ => ⟨h1, j, j1, by rw [hx j j2]; exact j3⟩
  · have sg : ∀ g, signalFor col x₂ 0 V g = signalFor col x 0 V g := fun g => by unfold signalFor; rw [x1]
    rcases I.ld with ⟨hq, h' | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, h3⟩ | h' | ⟨h1, h2, h3, h4, h5⟩⟩ | ⟨hq, k1, k2, ⟨p, hp, hF⟩, hO, hyq, hn⟩
    · exact .inl ⟨hq, .inl (by rw [xl, yl]; exact ⟨h'.1, lev_out h'.2⟩)⟩
    · refine .inl ⟨hq, .inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', by rw [xl, sg]; exact h1, by rw [yl, sg]; exact h2, fun ht => ?_⟩)⟩
      refine (h3 ht).imp_right fun h' => ?_
      have hgi : g ≠ h := fun h1 => by rw [h1] at h'; linarith [hlow V hV]
      rw [hx g hgi]; exact h'
    · exact .inl ⟨hq, .inr (.inr (.inl (by rw [xl, yl]; exact h')))⟩
    · refine .inl ⟨hq, .inr (.inr (.inr ?_))⟩
      rw [xl, yl]
      refine ⟨h1, h2, h3, fun j j1 => ?_, fun j j1 j2 => old j (h5 j j1 j2)⟩
      by_cases hj : j = h
      · subst hj; exact f3 h4 h5
      · rw [hx j hj]; exact h4 j j1
    · refine .inr ⟨hq, k1, k2, ⟨p, by rw [x1]; exact hp, by rw [xl]; exact hF⟩, by rw [xl, yl]; exact lev_out hO, ?_, fun j j1 j2 => ?_⟩
      · by_cases hqi : q = h
        · subst hqi; linarith
        · rw [hy q hqi]; exact hyq
      · rw [x1, x1] at j2
        exact (hn j j1 j2).imp_right fun h' => (dn j h').1
  · refine (W j j1 j2).imp (fun h' => ?_) fun h' => (dn j h').1
    by_cases hj : j = h
    · subst hj; linarith
    · rw [hy j hj]; exact h'
  · rw [xl] at h'
    rw [xl, yl]
    exact (D h').imp_right fun h1 j j1 j2 => old j (h1 j j1 j2)
  · rw [xl] at h'
    rw [xl, yl]
    refine (Z h').imp_right (Or.imp_right (And.imp_right (Or.imp_left fun ⟨j, j1, j2⟩ => ⟨j, j1, ?_⟩)))
    have hj : j ≠ h := fun h1 => by rw [h1] at j2; linarith [I.xl.1]
    rw [hx j hj]; exact j2

/-- **A pin** for the level `U`: a follower besides `h` that is in the band and not above `U`, or rests on its row for `U`. -/
def HomeBandPin (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l h : Fin n) (ρ U : ℝ) (p : Fin n) : Prop :=
  p ≠ l ∧ p ≠ h ∧ ((ρ - 1 / 10 ≤ (y p).2 ∧ (x p).2 ≤ U) ∨ ((x p).2 = rowOf col U p ∧ (y p).2 = rowOf col U p))

/-- **The follower `h` rises**: the state is kept, or `h` is above a level that two others on different distances are pins for. -/
theorem HomeBandCore.raise (K : HomeBandCore col x y e l ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (hl : h ≠ l) (A : HomeBandAway x y l h ρ) (hyh : y h = x h) (lo : ρ - 7 / 20 ≤ (x h).2)
    {x₂ y₂ : Fin n → ℝ × ℝ} (hx : ∀ j, j ≠ h → x₂ j = x j) (hy : ∀ j, j ≠ h → y₂ j = y j) (hx1 : (x₂ h).1 = (x h).1) (hyx : y₂ h = x₂ h) (up : (x h).2 < (x₂ h).2) :
    HomeBandCore col x₂ y₂ e l ρ ∨ ∃ U, ρ - 1 / 10 ≤ U ∧ U < (x₂ h).2 ∧ ∃ p p', HomeBandPin col x y l h ρ U p ∧ HomeBandPin col x y l h ρ U p' ∧ |(x p).1| ≠ |(x p').1| := by
  have hr := rr_one col
  have fo := (K.fo C).2
  obtain ⟨V, P, q, k, I, W, D⟩ := id K.B
  by_cases ha : ∃ j, j ≠ l ∧ j ≠ h ∧ (x₂ h).2 ≤ (x j).2
  · obtain ⟨j, j1, j2, j3⟩ := ha
    exact .inl (K.put C hl A hyh lo hx hy hx1 hyx up I W D (j3.trans (I.fo j j1).2.2) (fun _ h' => j3.trans (h' j j1)) fun h' _ => ⟨j3.trans (h' j j1).1, j3.trans (h' j j1).2⟩)
  push Not at ha
  have hV := I.top C
  obtain ⟨a, b, a1, b1, hab, a2, b2⟩ := beside C
  -- two unpaid followers
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := homeBand_unpaid I C c2 h33 {h, a, b} (Finset.card_le_three.trans (by norm_num))
  obtain ⟨m', hm'⟩ : ∃ m', ∀ j, j ≠ l → j ≠ p → |(x j).1| = |(x p).1| → j = m' := by
    by_cases he : ∃ j, j ≠ l ∧ j ≠ p ∧ |(x j).1| = |(x p).1|
    · obtain ⟨j, j1, j2, j3⟩ := he
      refine ⟨j, fun i i1 i2 i3 => ?_⟩
      have s1 : (x j).1 = -(x p).1 := (abs_eq_abs.1 j3).resolve_left fun h' => j2 (same_col C.hc (C.inn j1) (C.inn p1) h')
      have s2 : (x i).1 = -(x p).1 := (abs_eq_abs.1 i3).resolve_left fun h' => i2 (same_col C.hc (C.inn i1) (C.inn p1) h')
      exact same_col C.hc (C.inn i1) (C.inn j1) (s2.trans s1.symm)
    · exact ⟨p, fun j j1 j2 j3 => absurd ⟨j, j1, j2, j3⟩ he⟩
  obtain ⟨p', p1', p2', p3', p4', p5'⟩ := homeBand_unpaid I C c2 h33 {h, a, b, p, m'} Finset.card_le_five
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at p3 p3'
  have hne : |(x p).1| ≠ |(x p').1| := fun h' => p3'.2.2.2.2 (hm' p' p1' p3'.2.2.2.1 h'.symm)
  have far : ∀ i, i ≠ l → i ≠ a → i ≠ b → 1 < |(x i).1| := fun i i1 i2 i3 => by
    refine lt_of_le_of_ne (one_of C i1) fun h' => ?_
    have s0 : (x b).1 = -(x a).1 := (abs_eq_abs.1 (b2.trans a2.symm)).resolve_left fun h' => hab (same_col C.hc (C.inn a1) (C.inn b1) h'.symm)
    have s1 : (x i).1 = -(x a).1 := (abs_eq_abs.1 (h'.symm.trans a2.symm)).resolve_left fun h' => i2 (same_col C.hc (C.inn i1) (C.inn a1) h')
    exact i3 (same_col C.hc (C.inn i1) (C.inn b1) (s1.trans s0.symm))
  have dnp : ∀ i, i ≠ h → Dn col x y V i → HomeBandPin col x y l h ρ V i ∨ i = l := fun i i1 h' => by
    by_cases hi : i = l
    · exact .inr hi
    · exact .inl ⟨hi, i1, .inr ⟨h'.2, by rw [h'.1]; exact h'.2⟩⟩
  rcases lt_or_ge V (x₂ h).2 with hz | hz
  · have key : ∀ i, i ≠ l → i ≠ h → (ρ - 1 / 10 ≤ (y i).2 ∨ Dn col x y V i) → HomeBandPin col x y l h ρ V i := fun i i1 i2 i3 =>
      i3.elim (fun h' => ⟨i1, i2, .inl ⟨h', (I.fo i i1).2.2⟩⟩) fun h' => (dnp i i2 h').resolve_right i1
    exact .inr ⟨V, I.lv, hz, p, p', key p p1 p3.1 p5, key p' p1' p3'.1 p5', hne⟩
  by_cases ho : ρ - 1 / 10 ≤ (y p).2 ∧ ρ - 1 / 10 ≤ (y p').2
  · refine .inr ⟨max (x p).2 (x p').2, (ho.1.trans (fo p p1).2.1).trans (le_max_left _ _), max_lt (ha p p1 p3.1) (ha p' p1' p3'.1), p, p', ⟨p1, p3.1, .inl ⟨ho.1, le_max_left _ _⟩⟩, ⟨p1', p3'.1, .inl ⟨ho.2, le_max_right _ _⟩⟩, hne⟩
  -- one of them is on its row: then nothing else can go wrong
  obtain ⟨i, i1, i2, i3, i4, i5, i6, i7⟩ : ∃ i, i ≠ l ∧ i ≠ h ∧ i ≠ a ∧ i ≠ b ∧ i ∉ P ∧ (y i).2 < ρ - 1 / 10 ∧ Dn col x y V i := by
    by_cases h' : ρ - 1 / 10 ≤ (y p).2
    · have h'' := fun h1 => ho ⟨h', h1⟩
      exact ⟨p', p1', p3'.1, p3'.2.1, p3'.2.2.1, p4', not_le.1 h'', p5'.resolve_left h''⟩
    · exact ⟨p, p1, p3.1, p3.2.1, p3.2.2, p4, not_le.1 h', p5.resolve_left h'⟩
  refine .inl (K.put C hl A hyh lo hx hy hx1 hyx up I W D hz (fun ⟨c, c1, c2, c3⟩ _ => ?_) fun _ h' => absurd (h' i i1 i5) (not_le.2 i6))
  exact absurd (K.N i i1 i6 c c1 (by rw [c3]; exact far i i1 i3 i4)) (not_le.2 c2.2)

theorem HomeBandPin.move {U : ℝ} (H : HomeBandPin col x y l h ρ U p) (hy : (y p).2 ≤ (x p).2) (hm : Mv x y x') : HomeBandPin col x' y l h ρ U p :=
  ⟨H.1, H.2.1, H.2.2.imp (fun ⟨h1, h2⟩ => ⟨h1, hm.le h2 (hy.trans h2)⟩) fun ⟨h1, h2⟩ => ⟨le_antisymm (hm.le h1.le h2.le) (hm.ge h1.ge h2.ge), h2⟩⟩

/-- **The dead state**: `h` is above a level `U` in the band and does not go below it, and two others on different distances from the middle column are pins for `U`. Nobody sees a pattern or a level. -/
structure HomeBandDead (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l h : Fin n) (ρ U : ℝ) : Prop where
  hU : ρ - 1 / 10 ≤ U
  bd : LevBd x y l ρ
  sd : 0 ≤ (x l).1 * (y l).1
  fa : 2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|
  bk : HomeOneBk x y l ρ
  aw : HomeBandAway x y l h ρ
  hi : U < (x h).2 ∧ U < (y h).2
  low : ∀ j, j ≠ l → j ≠ h → (y j).2 ≤ (x j).2
  pin : ∃ p p', HomeBandPin col x y l h ρ U p ∧ HomeBandPin col x y l h ρ U p' ∧ |(x p).1| ≠ |(x p').1|

namespace HomeBandDead

variable {U : ℝ}

theorem settled (D : HomeBandDead col x y l h ρ U) (C : Fix col x y e l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y :=
  D.bk.settled C D.fa (fun j hj => (D.bd.2.2 j hj).2.1) h

/-- A pin that is not `g`. -/
theorem one (D : HomeBandDead col x y l h ρ U) (g : Fin n) : ∃ p, p ≠ g ∧ HomeBandPin col x y l h ρ U p := by
  obtain ⟨p, p', h1, h2, h3⟩ := D.pin
  by_cases h' : p = g
  · exact ⟨p', fun h'' => h3 (by rw [h', h'']), h2⟩
  · exact ⟨p, h', h1⟩

/-- **No level** for `h` and a pin. -/
theorem nolev (D : HomeBandDead col x y l h ρ U) (hp : HomeBandPin col x y l h ρ U p) (h1 : U < Ξ) (h2 : Ξ < ρ + 1) (hG : Gd col x Ξ p) : False := by
  have hr := rr_one col p
  have hU := D.hU
  have := D.low p hp.1 hp.2.1
  unfold Gd at hG
  rw [row_eq] at hG
  rcases hp.2.2 with ⟨b1, b2⟩ | ⟨b1, -⟩
  · rcases hG with h | h <;> linarith
  · rw [row_eq] at b1; rcases hG with h | h <;> linarith

theorem above (D : HomeBandDead col x y l h ρ U) (hG : Gd col x Ξ h) : U < Ξ := by
  have hr := rr_one col h
  have := D.hi.1
  rcases hG with h | h
  · linarith
  · rw [row_eq] at h; linarith

/-- **No pattern** with `h` and a pin. -/
theorem nopat (D : HomeBandDead col x y l h ρ U) (T : LevTm col l h) (hp : HomeBandPin col x y l h ρ U p) {F : Fin n → Prop} (F1 : F h) (F2 : F p) (hP : Pat col x F M) : False := by
  obtain ⟨a1, a2⟩ := hP.1 h F1
  obtain ⟨b1, b2⟩ := hP.1 p F2
  have hU := D.hU
  have hh := D.hi.1
  have hρ := (D.bd.2.2 h T.il).1.2
  have := D.low p hp.1 hp.2.1
  rcases hp.2.2 with ⟨c1, c2⟩ | ⟨c1, -⟩ <;> rcases T.or hp.1 hp.2.1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at a1 a2 <;> rw [r2] at b1 b2 <;> try rw [row_eq, r2] at c1
  all_goals linarith

theorem move (D : HomeBandDead col x y l h ρ U) (C : Fix col x y e l) (C' : Fix col x' y e l) (hm : Mv x y x') : HomeBandDead col x' y l h ρ U := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := D.bd
  obtain ⟨β, b0, b1, hβ⟩ := id hm l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have hsd := D.sd
  refine ⟨D.hU, ⟨⟨hm.ge a1 a2, a2⟩, ⟨hm.le a3 a4, a4⟩, fun j hj => ?_⟩, ?_, fun hx => ?_, D.bk.move D.sd hm, D.aw.move D.low hm, ⟨(lt_min D.hi.1 D.hi.2).trans_le (hm.ge (min_le_left _ _) (min_le_right _ _)), D.hi.2⟩,
    fun j j1 j2 => ((homeOne_way hm j).2 (D.low j j1 j2)).1, ?_⟩
  · obtain ⟨⟨c1, c2⟩, c3, c4⟩ := a5 j hj
    exact ⟨⟨hm.ge c1 c3, hm.le c2 c4⟩, c3, c4⟩
  · rw [e1]
    have : ((x l).1 + β * ((y l).1 - (x l).1)) * (y l).1 = (1 - β) * ((x l).1 * (y l).1) + β * (y l).1 ^ 2 := by ring
    rw [this]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 b1) hsd) (mul_nonneg b0 (sq_nonneg _))
  · by_contra hc
    push Not at hc
    have h1 : |(x l).1| < 2 / 5 := by
      by_contra h'
      exact absurd (D.fa (not_lt.1 h')) (not_le.2 hc)
    have h2 : (x' l).1 = (1 - β) * (x l).1 + β * (y l).1 := by rw [e1]; ring
    rw [h2] at hx
    have h3 := abs_add_le ((1 - β) * (x l).1) (β * (y l).1)
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 b1), abs_of_nonneg b0] at h3
    rcases b1.lt_or_eq with b1 | b1
    · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 h1), mul_nonneg b0 (sub_pos.2 hc).le]
    · rw [b1, sub_self, zero_mul, zero_add, one_mul] at hx; linarith
  · obtain ⟨p, p', h1, h2, h3⟩ := D.pin
    exact ⟨p, p', h1.move (D.low p h1.1 h1.2.1) hm, h2.move (D.low p' h2.1 h2.2.1) hm, by rwa [C.same C' h1.1, C.same C' h2.1]⟩

/-- **One *Look* keeps the dead state**, and no follower gets a new target. -/
theorem look (D : HomeBandDead col x y l h ρ U) (T : LevTm col l h) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j)
    (hT : Turn col x g d (y' g)) : HomeBandDead col x y' l h ρ U ∧ ∀ j, j ≠ l → y' j = y j := by
  by_cases hz : y' g = x g
  · have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact ⟨D, fun _ _ => rfl⟩
  have hU := D.hU
  have hh := D.hi.1
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := D.bd
  have hρ := (a5 h T.il).1.2
  obtain ⟨p, pg, hp⟩ := D.one g
  by_cases hgl : g = l
  swap
  · exfalso
    by_cases h0 : (x l).1 = 0
    · obtain ⟨-, M, k, k1, k2, hP, ⟨w1, w2⟩, -, -⟩ := (goal C hgl hW hT hz).resolve_right fun h => h.1 h0
      by_cases hhg : h = g
      · subst hhg
        obtain ⟨p, p', h1, h2, h3⟩ := D.pin
        have key : ∀ {i}, HomeBandPin col x y l h ρ U i → (x i).2 = M - rr col i → False := fun {i} hi he => by
          have := D.low i hi.1 hi.2.1
          rw [c2] at k2
          have hk : k = 1 ∨ k = 2 := by omega
          have hr := rr_one col i
          rcases hi.2.2 with ⟨c1, c2⟩ | ⟨c1, -⟩
          · rcases T.or hi.1 hi.2.1 with ⟨-, r2⟩ | ⟨-, r2⟩ <;> rw [r2] at he <;> rcases hk with rfl | rfl <;> push_cast at w1 w2 <;> linarith
          · rw [row_eq] at c1
            have : (1 : ℝ) ≤ k := by exact_mod_cast k1
            linarith
        rcases homeBand_exact hP ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ h3 with h' | h'
        · exact key h1 h'
        · exact key h2 h'
      · exact D.nopat T hp ⟨T.il, hhg⟩ ⟨hp.1, pg⟩ hP
    · obtain ⟨-, Ξ, k, -, -, -, -, -, -, -, -, -, hG, h2, h3, -⟩ := lev_call C c2 hd h0 hW hgl hT hz
      refine D.nolev hp ?_ (by linarith) (hG p hp.1 pg)
      by_cases hhg : h = g
      · rw [← hhg] at h2; linarith
      · exact D.above (hG h T.il hhg)
  subst hgl
  have hP : ¬ ∃ M, Pat col x (fun j => j ≠ g) M := fun ⟨M, hP⟩ => D.nopat T hp T.il hp.1 hP
  have K : Brk col x g (y' g) := by
    have lev : ∀ {Ξ}, Ξ < ρ + 1 → (∀ j, j ≠ g → Gd col x Ξ j) → False := fun {Ξ} h2 hG => D.nolev hp (D.above (hG h T.il)) h2 (hG p hp.1)
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h', -⟩ | K | ⟨hS, hSd⟩
    · exact (lev (by linarith [h' h T.il]) fun j hj => .inl (h' j hj)).elim
    · exact K
    · exfalso
      by_cases h0 : (x g).1 = 0
      · exact lev (by linarith) ((SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS).resolve_left hP)
      · obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
        have hG := (hSd.resolve_left hz).1 Ξ h0 hSr
        obtain ⟨g', hg', ⟨t, t0, t1, ht⟩, -, -⟩ := hSr
        obtain ⟨-, a1, -, -⟩ := C.ray hg' t0 t1 ht
        exact lev (by linarith) hG
  have hge : ρ - 43 / 5 ≤ (y' g).2 := by
    have := K.ge (ρ - 13 / 5) (fun j hj => (a5 j hj).1.1) (by rw [c2]; push_cast; linarith)
    rw [c2] at this; push_cast at this; linarith
  have aw := D.aw.look T.il C c2 hyg hW hT (by linarith) hρ a3 hP
  have low : ∀ j, j ≠ g → j ≠ h → (y' j).2 ≤ (x j).2 := fun j j1 j2 => by rw [hy j j1]; exact D.low j j1 j2
  refine ⟨⟨hU, ⟨⟨a1, hge⟩, ⟨a3, K.le.trans a3⟩, fun j hj => by rw [hy j hj]; exact a5 j hj⟩, ?_, fun hx => ?_, aw.bk' low (by linarith) fun hx => ?_, aw, by rw [hy h T.il]; exact D.hi, low, ?_⟩, fun j hj => hy j hj⟩
  · by_cases h0 : (x g).1 = 0
    · rw [h0, zero_mul]
    · exact (K.out h0).side.le
  · by_cases h0 : (x g).1 = 0
    · rw [h0, abs_zero] at hx; norm_num at hx
    · exact (K.out h0).far hx
  · refine (K.bk hx).imp_right (Or.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩)
    have := h3 h T.il
    rw [c2] at this; push_cast at this; linarith
  · obtain ⟨p, p', h1, h2, h3⟩ := D.pin
    have key : ∀ {p}, HomeBandPin col x y g h ρ U p → HomeBandPin col x y' g h ρ U p := fun {p} h => by
      unfold HomeBandPin; rw [hy p h.1]; exact h
    exact ⟨p, p', key h1, key h2, h3⟩

end HomeBandDead

/-- **The state while `h` rises**: the state of `HomeBandCore`, if the target of `h` is replaced by its place. -/
structure HomeBandUp (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l h : Fin n) (ρ : ℝ) : Prop where
  K : HomeBandCore col x (Function.update y h (x h)) e l ρ
  lo : ρ - 7 / 20 ≤ (x h).2
  up : (x h).2 < (y h).2
  top : (y h).2 ≤ ρ
  aw : HomeBandAway x y l h ρ

theorem homeBand_cap (C : Fix col x y e l) (h : Fin n) : Fix col x (Function.update y h (x h)) e l :=
  ⟨C.ho, C.hn, C.h2, C.tw, C.hc, fun j => by
    by_cases hj : j = h
    · subst hj; rw [Function.update_self]; exact C.hc j
    · rw [Function.update_of_ne hj]; exact C.hy j, C.hl⟩

theorem HomeBandUp.fo (S : HomeBandUp col x y e l h ρ) (C : Fix col x y e l) (hl : h ≠ l) : ((x l).2 ≤ ρ ∧ (y l).2 ≤ ρ) ∧ ∀ j, j ≠ l → j ≠ h → ρ - 13 / 5 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ ρ := by
  obtain ⟨h1, h2⟩ := S.K.fo (homeBand_cap C h)
  rw [Function.update_of_ne hl.symm] at h1
  refine ⟨h1, fun j j1 j2 => ?_⟩
  have := h2 j j1
  rwa [Function.update_of_ne j2] at this

/-- Bounds, and a complete break is settled. -/
theorem HomeBandCore.bd (K : HomeBandCore col x y e l ρ) (C : Fix col x y e l) : LevBd x y l ρ ∧ ((∃ h, WaitAt n (Finset.univ.image x) h) → Settled x y) := by
  obtain ⟨h1, h2⟩ := K.fo C
  refine ⟨⟨K.dep, h1, fun j hj => ?_⟩, fun hW => ?_⟩
  · obtain ⟨f1, f2, f3⟩ := h2 j hj
    exact ⟨⟨f1.trans f2, f3⟩, f1, f2.trans f3⟩
  · obtain ⟨V, P, q, k, I, -⟩ := K.B
    exact I.settled C hW

theorem HomeBandUp.bd (S : HomeBandUp col x y e l h ρ) (C : Fix col x y e l) (hl : h ≠ l) : LevBd x y l ρ ∧ ((∃ h, WaitAt n (Finset.univ.image x) h) → Settled x y) := by
  obtain ⟨h1, h2⟩ := S.fo C hl
  have C₁ := homeBand_cap C h
  have dep := S.K.dep
  have sd := (S.K.sides C₁).2
  obtain ⟨V, P, q, k, I, -⟩ := S.K.B
  have bk := I.bk
  unfold StopBk at bk
  rw [Function.update_of_ne hl.symm] at dep sd bk
  have b : ∀ j, j ≠ l → (ρ - 13 / 5 ≤ (x j).2 ∧ (x j).2 ≤ ρ) ∧ ρ - 13 / 5 ≤ (y j).2 ∧ (y j).2 ≤ ρ := fun j hj => by
    by_cases h' : j = h
    · subst h'; have := S.lo; have := S.up; have := S.top; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨f1, f2, f3⟩ := h2 j hj h'
      exact ⟨⟨f1.trans f2, f3⟩, f1, f2.trans f3⟩
  exact ⟨⟨dep, h1, b⟩, (S.aw.bk' (fun j j1 j2 => (h2 j j1 j2).2.1) S.lo bk).settled C sd fun j hj => (b j hj).2.1⟩

/-- **A move while `h` rises.** -/
theorem HomeBandUp.move (S : HomeBandUp col x y e l h ρ) (T : LevTm col l h) (C : Fix col x y e l) (C' : Fix col x' y e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (hm : Mv x y x') :
    HomeBandCore col x' y e l ρ ∨ HomeBandUp col x' y e l h ρ ∨ ∃ U, HomeBandDead col x' y l h ρ U := by
  have C₁ := homeBand_cap C h
  obtain ⟨g1, g2⟩ := S.fo C T.il
  have low : ∀ j, j ≠ l → j ≠ h → (y j).2 ≤ (x j).2 := fun j j1 j2 => (g2 j j1 j2).2.1
  have aw' := S.aw.move low hm
  have wh := (homeOne_way hm h).1 S.up.le
  have hx1 : (x' h).1 = (x h).1 := C.same C' T.il
  have ul : ∀ {z}, Function.update y h z l = y l := Function.update_of_ne T.il.symm _ _
  -- first the others move
  have C₂ : Fix col (Function.update x' h (x h)) (Function.update y h (x h)) e l := by
    refine ⟨C.ho, C.hn, C.h2, C.tw, fun j => ?_, C₁.hy, ?_⟩
    · by_cases hj : j = h
      · subst hj; rw [Function.update_self]; exact C.hc j
      · rw [Function.update_of_ne hj]; exact C'.hc j
    · refine ⟨C'.hl.1, ?_⟩
      rw [Function.update_of_ne T.il.symm]; exact C'.hl.2
  have m1 : Mv x (Function.update y h (x h)) (Function.update x' h (x h)) := fun j => by
    by_cases hj : j = h
    · subst hj; rw [Function.update_self, Function.update_self]; exact ⟨0, le_rfl, zero_le_one, by unfold partWay; ext <;> simp⟩
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hm j
  have K₁ := S.K.move C₁ C₂ m1
  have aw₁ : HomeBandAway (Function.update x' h (x h)) (Function.update y h (x h)) l h ρ := by
    unfold HomeBandAway
    rw [Function.update_of_ne T.il.symm, ul]
    exact aw'.imp_right (Or.imp_right fun ⟨c, c1, c2, c3⟩ => ⟨c, c1, c2, by rw [Function.update_of_ne c2]; exact c3⟩)
  rcases wh.1.lt_or_eq with hlt | heq
  swap
  · refine .inr (.inl ⟨?_, by rw [← heq]; exact S.lo, by rw [← heq]; exact S.up, S.top, aw'⟩)
    have e1 : x' h = x h := Prod.ext hx1 heq.symm
    have e2 : Function.update x' h (x h) = x' := by rw [← e1]; exact Function.update_eq_self _ _
    rw [e2] at K₁; rw [e1]; exact K₁
  have R := K₁.raise (x₂ := x') (y₂ := Function.update y h (x' h)) C₂ c2 h33 T.il aw₁ (by rw [Function.update_self, Function.update_self]) (by rw [Function.update_self]; exact S.lo)
    (fun j hj => (Function.update_of_ne hj _ _).symm) (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj]) (by rw [Function.update_self]; exact hx1) (Function.update_self _ _ _) (by rw [Function.update_self]; exact hlt)
  have lo' : ρ - 7 / 20 ≤ (x' h).2 := S.lo.trans wh.1
  rcases R with K' | ⟨U, u1, u2, p, p', h1, h2, h3⟩
  · rcases wh.2.lt_or_eq with h' | h'
    · exact .inr (.inl ⟨K', lo', h', S.top, aw'⟩)
    · left
      have e1 : x' h = y h := by
        obtain ⟨β, -, -, hβ⟩ := hm h
        have h2 : (x' h).2 = (x h).2 + β * ((y h).2 - (x h).2) := by rw [hβ]; rfl
        have h3 : β = 1 := by
          have := S.up
          have : (β - 1) * ((y h).2 - (x h).2) = 0 := by linarith
          rcases mul_eq_zero.1 this with h' | h' <;> linarith
        rw [hβ, h3]; unfold partWay; ext <;> simp
      rw [e1, Function.update_eq_self] at K'
      exact K'
  · right; right
    have up' : HomeBandAway x' y l h ρ := aw'
    have sdf := K₁.sides C₂
    have dep := K₁.dep
    obtain ⟨V, P, q, k, I, -⟩ := K₁.B
    have xl := I.xl
    have bk := aw₁.bk (by rw [Function.update_self]; exact S.lo) I.bk
    have fo := (K₁.fo C₂).2
    rw [Function.update_of_ne T.il.symm, ul] at bk sdf dep xl
    have pin : ∀ {i}, HomeBandPin col (Function.update x' h (x h)) (Function.update y h (x h)) l h ρ U i → HomeBandPin col x' y l h ρ U i := fun {i} hi => by
      have := hi.2.2
      rw [Function.update_of_ne hi.2.1, Function.update_of_ne hi.2.1] at this
      exact ⟨hi.1, hi.2.1, this⟩
    have low' : ∀ j, j ≠ l → j ≠ h → ρ - 13 / 5 ≤ (y j).2 ∧ (y j).2 ≤ (x' j).2 ∧ (x' j).2 ≤ ρ := fun j j1 j2 => by
      have := fo j j1
      rwa [Function.update_of_ne j2, Function.update_of_ne j2] at this
    refine ⟨U, u1, ⟨dep, xl, fun j j1 => ?_⟩, sdf.1, sdf.2, ?_, aw', ⟨u2, u2.trans_le wh.2⟩, fun j j1 j2 => (low' j j1 j2).2.1, p, p', pin h1, pin h2, by rwa [Function.update_of_ne h1.2.1, Function.update_of_ne h2.2.1] at h3⟩
    · by_cases hj : j = h
      · subst hj; have := S.top; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · obtain ⟨f1, f2, f3⟩ := low' j j1 hj
        exact ⟨⟨f1.trans f2, f3⟩, f1, f2.trans f3⟩
    · exact fun hx => (bk hx).imp_right (Or.imp_left fun ⟨h1, j, j1, j2, j3⟩ => ⟨h1, j, j1, (low' j j1 j2).2.1, by rwa [Function.update_of_ne j2] at j3⟩)

/-- **A *Look* while `h` rises**: no follower gets a new target while the leader is on the middle column. -/
theorem HomeBandUp.look (S : HomeBandUp col x y e l h ρ) (T : LevTm col l h) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j)
    (hT : Turn col x g d (y' g)) : HomeBandUp col x y' e l h ρ ∧ y' h = y h ∧ (g ≠ l → (x l).1 = 0 → y' g = x g) := by
  have hgh : g ≠ h := fun h' => by have := S.up; rw [← h', hyg] at this; exact lt_irrefl _ this
  have C₁ := homeBand_cap C h
  have np : ∀ {F : Fin n → Prop}, (∀ j, j ≠ l → j ≠ g → F j) → ¬ ∃ M, Pat col x F M := fun hF => S.K.nopat T C₁ c2 h33 S.lo hgh hF
  have hg : g ≠ l → (x l).1 = 0 → y' g = x g := fun h1 h0 => by
    by_contra hz
    obtain ⟨-, M, k, -, -, hP, -⟩ := (goal C h1 hW hT hz).resolve_right fun h => h.1 h0
    exact np (F := fun j => j ≠ l ∧ j ≠ g) (fun j j1 j2 => ⟨j1, j2⟩) ⟨M, hP⟩
  have e1 : y' h = y h := hy h hgh.symm
  have K' := S.K.look (y' := Function.update y' h (x h)) (g := g) T C₁ c2 hW (by rw [Function.update_of_ne hgh]; exact hyg) (fun j hj => by
    by_cases h' : j = h
    · subst h'; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h', Function.update_of_ne h']; exact hy j hj) (by rw [Function.update_of_ne hgh]; exact hT) (fun h1 _ => np fun j j1 _ => j1) (fun h1 h0 => by rw [Function.update_of_ne hgh]; exact hg h1 h0)
  refine ⟨⟨K', S.lo, by rw [e1]; exact S.up, by rw [e1]; exact S.top, ?_⟩, e1, hg⟩
  by_cases hgl : g = l
  · subst hgl
    obtain ⟨g1, -⟩ := S.fo C T.il
    exact S.aw.look T.il C c2 hyg hW hT S.lo (S.up.le.trans S.top) g1.1 (np fun j j1 _ => j1)
  · unfold HomeBandAway; rw [hy l (Ne.symm hgl)]; exact S.aw

/-- **An event while `h` rises.** -/
theorem HomeBandUp.step (S : HomeBandUp col x y e l h ρ) (T : LevTm col l h) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' d) :
    (HomeBandCore col x' y' e l ρ ∨ HomeBandUp col x' y' e l h ρ ∨ ∃ U, HomeBandDead col x' y' l h ρ U) ∧ y' h = y h ∧ ((x l).1 = 0 → ∀ j, j ≠ l → y' j = y j) := by
  rcases H with ⟨h1, h2⟩ | ⟨g, h1, h2, h3, h4⟩
  · rw [h1] at C' ⊢
    exact ⟨S.move T C C' c2 h33 h2, rfl, fun _ _ _ => rfl⟩
  · rw [h2]
    obtain ⟨h5, h6, h7⟩ := S.look T C c2 h33 hW h1 h3 h4
    refine ⟨.inr (.inl h5), h6, fun h0 j hj => ?_⟩
    by_cases hjg : j = g
    · rw [hjg, h7 (by rw [← hjg]; exact hj) h0, h1]
    · exact h3 j hjg

/-- **The follower `h` gets a new target on the middle column**: it was close to the highest of the others, and rises to it, or at least by `d`. -/
def HomeBandNew (x y y' : Fin n → ℝ × ℝ) (l h : Fin n) (d : ℝ) : Prop :=
  y h = x h ∧ (∀ j, j ≠ h → y' j = y j) ∧ (y h).2 < (y' h).2 ∧ ∃ p, p ≠ l ∧ p ≠ h ∧ 1 < |(x p).1| ∧ (y' h).2 ≤ (x p).2 ∧ (∀ a, a ≠ l → a ≠ h → (x a).2 ≤ (x p).2) ∧ ((y' h).2 = (x p).2 ∨ (y h).2 + d ≤ (y' h).2)

/-- **An event while `h` does not rise**, nobody is on its row, and `h` is not low with the last rank. -/
theorem HomeBandCore.step (K : HomeBandCore col x y e l ρ) (T : LevTm col l h) (A : HomeBandAbove col x l ρ) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n)
    (nz : (x l).1 = 0 → rr col h = 2 → ρ - 5 / 6 < (x h).2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' d) :
    (HomeBandCore col x' y' e l ρ ∨ ((x l).1 = 0 ∧ HomeBandUp col x' y' e l h ρ)) ∧ ((x l).1 = 0 → (∀ j, j ≠ l → y' j = y j) ∨ (x' = x ∧ HomeBandNew x y y' l h d)) := by
  rcases H with ⟨h1, h2⟩ | ⟨g, h1, h2, h3, h4⟩
  · rw [h1] at C' ⊢
    exact ⟨.inl (K.move C C' h2), fun _ => .inl fun _ _ => rfl⟩
  rw [h2]
  by_cases h0 : (x l).1 = 0
  swap
  · exact ⟨.inl (K.look T C c2 hW h1 h3 h4 (fun _ h => absurd h h0) fun _ h => absurd h h0), fun h => absurd h h0⟩
  have nl : g = l → (x l).1 = 0 → ¬ ∃ M, Pat col x (fun j => j ≠ l) M := fun h' _ => K.nopat_above (g := g) T A C h33 (nz h0) (by rw [h']; exact T.il.symm) fun j j1 _ => j1
  by_cases hz : g ≠ l → y' g = x g
  · refine ⟨.inl (K.look T C c2 hW h1 h3 h4 nl fun h _ => hz h), fun _ => .inl fun j hj => ?_⟩
    by_cases hjg : j = g
    · rw [hjg, hz (by rw [← hjg]; exact hj), h1]
    · exact h3 j hjg
  push Not at hz
  obtain ⟨hgl, hz⟩ := hz
  by_cases hgh : g = h
  swap
  · obtain ⟨-, M, k, -, -, hP, -⟩ := (goal C hgl hW h4 hz).resolve_right fun h => h.1 h0
    exact absurd ⟨M, hP⟩ (K.nopat_above T A C h33 (nz h0) hgh fun j j1 j2 => ⟨j1, j2⟩)
  subst hgh
  obtain ⟨⟨r1, r2⟩, p, p1, p2, p3, p4, p5, p6⟩ := K.rise T A C c2 h33 (nz h0) h0 hW h4 hz
  have e1 : Function.update y' g (x g) = y := funext fun j => by
    by_cases hj : j = g
    · rw [hj, Function.update_self, h1]
    · rw [Function.update_of_ne hj]; exact h3 j hj
  have yl : y' l = y l := h3 l T.il.symm
  refine ⟨.inr ⟨h0, by rw [e1]; exact K, r2, r1, p4.trans ((K.fo C).2 p p1).2.2, ?_⟩, fun _ => .inr ⟨rfl, h1, h3, by rw [h1]; exact r1, p, p1, p2, p3, p4, p5, by rw [h1]; exact p6⟩⟩
  obtain ⟨s1, s2⟩ := K.Z h0
  have xl := (K.fo C).1.1
  unfold HomeBandAway
  rw [yl]
  rcases s2 with h' | ⟨h5, ⟨j, j1, j2⟩ | ⟨h6, -⟩⟩
  · exact .inl ⟨by rw [h0, abs_zero]; norm_num, h'⟩
  · exact .inr (.inr ⟨j, j1, fun h' => by rw [h'] at j2; linarith, by linarith⟩)
  · exact .inr (.inl ⟨by linarith, by linarith⟩)

/-- **The follower `h` of the last rank is low** and the leader is on the middle column: the state is `SevenOddHomeOne.HomeOneMid`. -/
theorem HomeBandCore.zone (K : HomeBandCore col x y e l ρ) (T : HomeOneTeam col l h) (A : HomeBandAbove col x l ρ) (C : Fix col x y e l) (h0 : (x l).1 = 0) (hx : (x h).2 ≤ ρ - 5 / 6) : ∃ v, HomeOneMid x y l h ρ v := by
  have fo := (K.fo C).2
  obtain ⟨S, N, ⟨V, P, q, k, I, W, D⟩, dep, Z⟩ := K
  have hlv := I.lv
  have hρ := I.top C
  have ql := level_mid I h0
  have hl := T.al
  have fh := fo h hl
  have ch : Cl col x y ρ h := ⟨by linarith, A h hl⟩
  obtain ⟨a, b, a1, b1, -, a2, b2⟩ := beside C
  have near : |(x h).1| = 1 := by
    by_contra h'
    exact absurd (S.nr h hl ch a a1 (by rw [a2]; exact lt_of_le_of_ne (one_of C hl) (Ne.symm h'))) (not_le.2 (A a a1))
  have low : ∀ j, j ≠ l → (x j).2 ≤ ρ - 1 / 12 := (S.one h hl ch near).resolve_left fun h' => by
    have := h'.1; rw [h0, zero_mul] at this; exact lt_irrefl _ this
  have old : ∀ j, j ≠ l → j ≠ h → ρ - 1 / 10 ≤ (y j).2 := fun j j1 j2 => not_lt.1 fun h' => by
    have cj : Cl col x y ρ j := ⟨h', A j j1⟩
    by_cases hj : |(x j).1| = 1
    · refine (S.two h j hl j1 ch cj near ?_).off h0
      exact (abs_eq_abs.1 (hj.trans near.symm)).resolve_left fun h => j2 (same_col C.hc (C.inn j1) (C.inn hl) h)
    · exact absurd (S.nr j j1 cj h hl (by rw [near]; exact lt_of_le_of_ne (one_of C j1) (Ne.symm hj))) (not_le.2 (A h hl))
  have hv : ∀ j, j ≠ l → (x j).2 ≤ min V (ρ - 1 / 12) := fun j hj => le_min (I.fo j hj).2.2 (low j hj)
  have v1 : min V (ρ - 1 / 12) ≤ V := min_le_left _ _
  obtain ⟨d1, d2⟩ := Z h0
  have ya : min V (ρ - 1 / 12) - 5 / 2 < (y h).2 := by
    rcases W h hl (by rw [ql]; exact hl) with h' | h'
    · linarith
    · have h1 := h'.2
      have h2 := A h hl
      rw [row_eq, T.a2] at h1 h2
      linarith
  have xl := I.xl.1
  refine ⟨min V (ρ - 1 / 12), ⟨⟨le_min hlv (by linarith), min_le_right _ _⟩, xl, fun j j1 j2 => ⟨(old j j1 j2).trans (fo j j1).2.1, hv j j1⟩, near, ya.trans_le fh.2.1, hx⟩, h0, d1, dep.2, d2.imp_right fun ⟨h1, h2⟩ => ⟨h1, h2.imp_left fun ⟨j, j1, j2⟩ => ?_⟩,
    fun j j1 j2 => ⟨old j j1 j2, (fo j j1).2.1.trans (hv j j1)⟩, ⟨ya, fh.2.1.trans hx⟩, fun h' => absurd fh.2.1 (not_le.2 h'), fun j g j1 _ _ _ h' => absurd (fo j j1).2.1 (not_le.2 h')⟩
  have hja : j = h := by
    by_contra hja
    linarith [old j j1 hja, (fo j j1).2.1]
  rw [hja] at j2
  exact ⟨j2, fh.2.1.trans_lt j2⟩

/-- **The state**: `h` does not rise, or it rises. -/
def HomeBandSt (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l h : Fin n) (ρ : ℝ) : Prop := HomeBandCore col x y e l ρ ∨ HomeBandUp col x y e l h ρ

/-- A follower is low. -/
def HomeBandLow (x : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop := ∃ c, c ≠ l ∧ (x c).2 < ρ - 13 / 20

/-- **A follower far from the middle column is not called** while nobody is on its row. -/
theorem homeBand_far (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (A : HomeBandAbove col x l ρ) (h0 : (x l).1 ≠ 0) (hxl : (x l).2 ≤ ρ) (hgl : g ≠ l) (hg : 1 < |(x g).1|)
    (hb : ∃ p, p ≠ l ∧ p ≠ g ∧ ρ - 1 / 10 ≤ (x p).2 ∧ (x p).2 ≤ ρ) (hT : Turn col x g d z) : z = x g := by
  by_contra hz
  obtain ⟨Ξ, k, k1, k2, hs, hG, hN, -⟩ := nearer C hW h0 hgl (look_of hT) hz
  obtain ⟨-, f2, f3, -, -⟩ := C.facts hgl k1 k2 hs
  obtain ⟨a, -, a1, -, -, a2, -⟩ := beside C
  have ha := hN a a1 (by rw [a2]; exact hg)
  have hA := A a a1
  rw [row_eq] at ha hA
  obtain ⟨p, p1, p2, p3, p4⟩ := hb
  have hr := rr_one col p
  rcases hG p p1 p2 with h' | h'
  · linarith
  · rw [row_eq] at h'; linarith

namespace HomeBandSt

variable (S : HomeBandSt col x y e l h ρ)
include S

/-- The state for the targets with `h` at rest. -/
theorem cap (C : Fix col x y e l) : ∃ y₁, Fix col x y₁ e l ∧ HomeBandCore col x y₁ e l ρ ∧ ∀ j, j ≠ h → y₁ j = y j := by
  rcases S with K | S
  · exact ⟨y, C, K, fun _ _ => rfl⟩
  · exact ⟨_, homeBand_cap C h, S.K, fun j hj => Function.update_of_ne hj _ _⟩

theorem bd (C : Fix col x y e l) (hl : h ≠ l) : LevBd x y l ρ ∧ ((∃ h, WaitAt n (Finset.univ.image x) h) → Settled x y) := S.elim (fun K => K.bd C) fun S => S.bd C hl

theorem fo (C : Fix col x y e l) (hl : h ≠ l) : ((x l).2 ≤ ρ ∧ (y l).2 ≤ ρ) ∧ (∀ j, j ≠ l → j ≠ h → (y j).2 ≤ (x j).2) ∧ ∀ j, j ≠ l → (x j).2 ≤ ρ := by
  obtain ⟨y₁, C₁, K, e1⟩ := S.cap C
  obtain ⟨h1, h2⟩ := K.fo C₁
  rw [e1 l hl.symm] at h1
  exact ⟨h1, fun j j1 j2 => by rw [← e1 j j2]; exact (h2 j j1).2.1, fun j j1 => (h2 j j1).2.2⟩

theorem side (C : Fix col x y e l) (hl : h ≠ l) : 0 ≤ (x l).1 * (y l).1 := by
  obtain ⟨y₁, C₁, K, e1⟩ := S.cap C
  have := (K.sides C₁).1
  rwa [e1 l hl.symm] at this

/-- The far followers besides `h` are in the band. -/
theorem band (C : Fix col x y e l) (A : HomeBandAbove col x l ρ) (hp : p ≠ l) (hh : p ≠ h) (hf : 1 < |(x p).1|) : ρ - 1 / 10 ≤ (y p).2 ∧ (y p).2 ≤ (x p).2 ∧ (x p).2 ≤ ρ := by
  obtain ⟨y₁, C₁, K, e1⟩ := S.cap C
  obtain ⟨-, h2, h3⟩ := (K.fo C₁).2 p hp
  have := K.old C₁ A hp hf
  rw [e1 p hh] at this h2
  exact ⟨this, h2, h3⟩

/-- **A low follower stays low.** -/
theorem low (L : HomeBandLow x l ρ) (C : Fix col x y e l) (hl : h ≠ l) (H : Ev col x y x' y' d) : HomeBandLow x' l ρ := by
  obtain ⟨c, c1, c2⟩ := L
  rcases H with ⟨-, h2⟩ | ⟨g, -, h2, -⟩
  · refine ⟨c, c1, ((homeOne_way h2 c).2 ?_).2.trans_lt c2⟩
    by_cases hc : c = h
    · rcases S with K | S
      · exact ((K.fo C).2 c c1).2.1
      · have := S.lo; rw [hc] at c2; linarith
    · exact (S.fo C hl).2.1 c c1 hc
  · exact ⟨c, c1, by rw [h2]; exact c2⟩

/-- **The leader sees no pattern of all followers.** -/
theorem nopat (T : LevTm col l h) (A : HomeBandAbove col x l ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (nz : HomeBandCore col x y e l ρ → (x l).1 = 0 → rr col h = 2 → ρ - 5 / 6 < (x h).2) (h0 : (x l).1 = 0) : ¬ ∃ M, Pat col x (fun j => j ≠ l) M := by
  rcases S with K | S
  · exact K.nopat_above T A C h33 (nz K h0) T.il.symm fun j j1 _ => j1
  · exact S.K.nopat T (homeBand_cap C h) c2 h33 S.lo T.il.symm fun j j1 _ => j1

/-- **The far followers besides `h` never get a new target.** -/
theorem far (T : LevTm col l h) (A : HomeBandAbove col x l ρ) (C : Fix col x y e l) (h33 : 33 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (nm : (x l).1 = 0 → (∀ j, j ≠ l → y' j = y j) ∨ (x' = x ∧ HomeBandNew x y y' l h d)) (hp : p ≠ l) (hh : p ≠ h) (hf : 1 < |(x p).1|) (H : Ev col x y x' y' d) : y' p = y p := by
  by_cases h0 : (x l).1 = 0
  · rcases nm h0 with h1 | ⟨-, -, h1, -⟩
    · exact h1 p hp
    · exact h1 p hh
  rcases H with ⟨h1, -⟩ | ⟨g, h1, -, h3, h4⟩
  · rw [h1]
  by_cases hg : p = g
  · subst hg
    obtain ⟨p₁, p₂, ⟨a1, a2, a3, a4⟩, -⟩ := homeBand_two C (by omega) h p
    have b := S.band C A a1 a2 a4
    rw [homeBand_far C hW A h0 (S.fo C T.il).1.1 hp hf ⟨p₁, a1, a3, b.1.trans b.2.1, b.2.2⟩ h4, h1]
  · exact h3 p hg

end HomeBandSt

/-- **The leader on the middle column before it leaves** for good: `H` is the height of the highest far follower. -/
def HomeBandOn (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ H : ℝ) : Prop := (x l).1 = 0 ∧ ((y l).1 = 0 ∨ ((y l).2 ≤ (x l).2 ∧ (x l).2 ≤ H) ∨ HomeBandLow x l ρ)

/-- **The leader off the middle column, after it has left**: it does not come back, for it is too low for a homecoming, or a follower is low. -/
def HomeBandOff (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ H : ℝ) : Prop := ((x l).1 ≠ 0 ∧ 0 < (x l).1 * (y l).1) ∧ (((x l).2 ≤ H ∧ (y l).2 ≤ H) ∨ HomeBandLow x l ρ)

/-- **One event while the leader is on the middle column.** -/
theorem HomeBandOn.step {H : ℝ} (O : HomeBandOn x y l ρ H) (S : HomeBandSt col x y e l h ρ) (S' : HomeBandSt col x' y' e l h ρ) (T : LevTm col l h) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (np : (x l).1 = 0 → ¬ ∃ M, Pat col x (fun j => j ≠ l) M) (hH : ρ - 1 / 10 ≤ H) (hp : p ≠ l) (hpH : (x p).2 = H) (E : Ev col x y x' y' d) : HomeBandOn x' y' l ρ H ∨ HomeBandOff x' y' l ρ H := by
  have low := fun L => S.low L C T.il E
  obtain ⟨h0, O⟩ := O
  have fo := S.fo C T.il
  rcases E with ⟨h1, h2⟩ | ⟨g, h1, h2, h3, h4⟩
  · obtain ⟨β, b0, b1, hβ⟩ := id h2 l
    have e1 : (x' l).1 = β * (y l).1 := by rw [hβ]; unfold partWay; simp only; rw [h0]; ring
    rw [h1]
    by_cases h0' : (x' l).1 = 0
    · refine .inl ⟨h0', O.imp_right (Or.imp (fun ⟨o1, o2⟩ => ?_) low)⟩
      have := (homeOne_way h2 l).2 o1
      exact ⟨this.1, this.2.trans o2⟩
    · have hy : (y l).1 ≠ 0 := fun h' => h0' (by rw [e1, h', mul_zero])
      have hβ0 : 0 < β := lt_of_le_of_ne b0 fun h' => h0' (by rw [e1, ← h', zero_mul])
      refine .inr ⟨⟨h0', by rw [e1, mul_assoc]; exact mul_pos hβ0 (mul_self_pos.2 hy)⟩, (O.resolve_left hy).imp (fun ⟨o1, o2⟩ => ?_) low⟩
      exact ⟨((homeOne_way h2 l).2 o1).2.trans o2, o1.trans o2⟩
  · rw [h2] at C' S' ⊢
    left
    by_cases hg : l = g
    swap
    · exact ⟨h0, by rw [h3 l hg]; exact O⟩
    subst hg
    refine ⟨h0, ?_⟩
    obtain ⟨y₁, C₁, K, e1⟩ := S'.cap C'
    have hs := (K.Z h0).1
    rw [e1 l T.il.symm] at hs
    rcases homeBand_mid C c2 h0 hW (np h0) h4 with h' | ⟨-, ⟨j, j1, j2⟩ | h'⟩ | h'
    · exact .inl h'
    · exact .inr (.inr ⟨j, j1, by linarith [fo.1.1]⟩)
    · exact .inr (.inl ⟨hs, by linarith [h' p hp]⟩)
    · refine .inr (.inl ⟨hs, ?_⟩)
      rcases h' p hp with h' | h'
      · linarith
      · rw [row_eq] at h'; linarith [rr_one col p, fo.1.1]

/-- **One event while the leader is off the middle column, after it has left.** -/
theorem HomeBandOff.step {H : ℝ} (O : HomeBandOff x y l ρ H) (S : HomeBandSt col x y e l h ρ) (T : LevTm col l h) (A : HomeBandAbove col x l ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hH : ρ - 1 / 10 ≤ H) (hp : p ≠ l) (hpH : (x p).2 = H) (E : Ev col x y x' y' d) : HomeBandOff x' y' l ρ H := by
  have low := fun L => S.low L C T.il E
  obtain ⟨⟨h0, h0'⟩, O⟩ := O
  rcases E with ⟨h1, h2⟩ | ⟨g, h1, h2, h3, h4⟩
  · obtain ⟨β, b0, b1, hβ⟩ := id h2 l
    have e1 : (x' l).1 = (1 - β) * (x l).1 + β * (y l).1 := by rw [hβ]; unfold partWay; simp only; ring
    have pos : 0 < (x' l).1 * (y l).1 := by
      have : (x' l).1 * (y l).1 = (1 - β) * ((x l).1 * (y l).1) + β * ((y l).1 * (y l).1) := by rw [e1]; ring
      rw [this]
      have hy : (y l).1 ≠ 0 := fun h' => by rw [h', mul_zero] at h0'; exact lt_irrefl _ h0'
      have := mul_self_pos.2 hy
      rcases b0.lt_or_eq with b0 | b0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 b1) h0'.le) (mul_pos b0 this)
      · rw [← b0]; linarith
    rw [h1]
    exact ⟨⟨fun h' => by rw [h', zero_mul] at pos; exact lt_irrefl _ pos, pos⟩, O.imp (fun ⟨o1, o2⟩ => ⟨h2.le o1 o2, o2⟩) low⟩
  · rw [h2]
    by_cases hg : l = g
    swap
    · rw [HomeBandOff, h3 l hg]; exact ⟨⟨h0, h0'⟩, O⟩
    subst hg
    obtain ⟨y₁, C₁, K, e1⟩ := S.cap C
    obtain ⟨V, P, q, k, I, -⟩ := K.B
    -- a homecoming is not possible
    have home : ∀ {V}, (∀ j, j ≠ l → (x j).2 = V) → (x l).2 = V + |(x l).1| / 4 → False := fun {V} g1 g2 => by
      have hV : V = H := by rw [← g1 p hp, hpH]
      rcases O with o | ⟨c, o1, o2⟩
      · linarith [o.1, abs_pos.2 h0]
      · linarith [g1 c o1]
    obtain ⟨a, a1, a2, a3⟩ : ∃ a, a ≠ l ∧ |(x a).1| = 1 ∧ 0 < (x l).1 * (x a).1 := by
      obtain ⟨a, b, a1, b1, hab, a2, b2⟩ := beside C
      have s0 : (x b).1 = -(x a).1 := (abs_eq_abs.1 (b2.trans a2.symm)).resolve_left fun h' => hab (same_col C.hc (C.inn a1) (C.inn b1) h'.symm)
      have ha : (x a).1 ≠ 0 := fun h' => by rw [h', abs_zero] at a2; norm_num at a2
      rcases lt_or_gt_of_ne (mul_ne_zero h0 ha) with h' | h'
      · exact ⟨b, b1, b2, by rw [s0]; linarith⟩
      · exact ⟨a, a1, a2, h'⟩
    have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := by
      rcases homecoming_goes I C₁ c2 hW h4 a1 (A a a1) a2 a3 with ⟨H', g1, -, g2, -⟩ | h'
      · exact (home g1 g2).elim
      · exact h'
    refine ⟨⟨h0, hO.side⟩, O.imp_left fun ⟨o1, o2⟩ => ⟨o1, ?_⟩⟩
    rcases lt_or_ge |(x l).1| (2 / 5) with hlt | hge
    · exact (hO.near hlt).2.1.trans o1
    rcases lead_see C.ho C.hn C.hc C.hl hW h4 with ⟨-, V, g1, -, g2⟩ | K | ⟨hS, -⟩
    · exact (home g1 g2).elim
    · exact K.le.trans o1
    · exfalso
      obtain ⟨-, Ξ, g', hg', ⟨t, t0, t1, ht⟩, -, -⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
      have := (C.ray hg' t0 t1 ht).2.2.2
      linarith

end state

section run

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l h j p : Fin n} {ρ H d : ℝ} {b T K s u t v w : ℕ} {E : ℕ → ℕ → ℕ → Prop}

/-- **What the argument needs of a run** (as `SevenOddHomeOne.HomeOneRun`, for a follower `h` of any rank): it is never over and never at rest near a row, and it ends within `K` epochs from every pattern that is read with a witness (`en`). -/
structure HomeBandRun (col : Fin n → Fin m) (x y : ℕ → Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l h : Fin n) (d : ℝ) (b T K : ℕ) (E : ℕ → ℕ → ℕ → Prop) : Prop where
  pos : 0 < d
  c2 : (palette col).card = 2
  h33 : 33 ≤ n
  tm : LevTm col l h
  fx : ∀ t, b ≤ t → Fix col (x t) (y t) e l
  ev : ∀ t, b ≤ t → Ev col (x t) (y t) (x (t + 1)) (y (t + 1)) d
  go : ∀ ρ t, b ≤ t → t ≤ T → LevBd (x t) (y t) l ρ → ((∃ h, WaitAt n (Finset.univ.image (x t)) h) → Settled (x t) (y t)) → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h
  ad : ∀ p {q s t}, E (p + q) s t → ∃ u, E p s u ∧ E q u t
  le : ∀ {p s t}, E p s t → s ≤ t
  er : ∀ {p s s' t}, s' ≤ s → E p s t → E p s' t
  fe : ∀ {p q s t}, E p s t → q ≤ p → E q s t
  lk : ∀ {s t}, b ≤ s → E 1 s t → ∀ i, ∃ p, s ≤ p ∧ p < t ∧ y p i = x p i ∧ Turn col (x p) i d (y (p + 1) i)
  hK : 3 ≤ K
  en : ∀ ρ t, b ≤ t → t ≤ T → HomeOneAcc col (x t) (y t) e l ρ → HomeOneRead col (x t) l → ¬ E K t T

/-- The epochs that are kept in reserve. -/
def homeBandKeep (n : ℕ) (d : ℝ) (K : ℕ) : ℕ := (homeOneStay n d + 1) + (2 + (homeOneCount n d + K))

/-- The number of steps of `h` up to the highest of the others. -/
def homeBandSteps (d : ℝ) : ℕ := ⌈3 / d⌉₊

/-- **The number of epochs to the end**, if `K` are enough from every pattern that is read. -/
def homeBandCount (n : ℕ) (d : ℝ) (K : ℕ) : ℕ := (1 + (1 + ((1 + homeOneCount n d) + (2 * (homeBandSteps d + 1) + (1 + homeOneCount n d))))) + (1 + homeBandKeep n d K)

namespace HomeBandRun

variable (R : HomeBandRun col x y e l h d b T K E)
include R

theorem idle (ht : b ≤ t) (h : y t j = x t j) (h' : y (t + 1) j = y t j) : y (t + 1) j = x (t + 1) j ∧ x (t + 1) j = x t j :=
  homeOne_idle_aux R.ev ht h h'

/-- **A robot without a new target rests after one epoch**, and does not move any more. -/
theorem calm (hs : b ≤ s) (hE : E 1 s u) (h : ∀ t, s ≤ t → t < w → y (t + 1) j = y t j) : ∀ t, u ≤ t → t ≤ w → y t j = x t j ∧ x t j = x u j :=
  homeOne_calm_aux (fun _t ht _j h h' => HomeBandRun.idle R ht h h') R.lk hs hE h

/-- **Two epochs without a new target of a follower** end the run. -/
theorem still (hs : b ≤ s) (hE : E 2 s u) (go : ∀ t, s ≤ t → t ≤ u → y t ≠ x t) (h : ∀ t, s ≤ t → t < u → ∀ j, j ≠ l → y (t + 1) j = y t j) : False := by
  obtain ⟨c, e1, e2⟩ := R.ad 1 (q := 1) hE
  have l1 := R.le e1
  have l2 := R.le e2
  obtain ⟨p, p1, p2, p3, -⟩ := R.lk (hs.trans l1) e2 l
  refine go p (by omega) p2.le (funext fun j => ?_)
  by_cases hj : j = l
  · rw [hj]; exact p3
  · exact (R.calm hs e1 (fun t h1 h2 => h t h1 h2 j hj) p p1 p2.le).1

/-- **The dead state ends** within two epochs. -/
theorem dead {U : ℝ} (hu : b ≤ u) (D : HomeBandDead col (x u) (y u) l h ρ U) (hE : E 2 u T) : False := by
  have go : ∀ t, u ≤ t → t ≤ T → HomeBandDead col (x t) (y t) l h ρ U → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := fun t h1 h2 D =>
    R.go ρ t (by omega) h2 D.bd (D.settled (R.fx t (by omega)))
  have st : ∀ t, u ≤ t → t < T → HomeBandDead col (x t) (y t) l h ρ U → HomeBandDead col (x (t + 1)) (y (t + 1)) l h ρ U ∧ ∀ j, j ≠ l → y (t + 1) j = y t j := fun t h1 h2 D => by
    have C := R.fx t (by omega)
    have C' := R.fx (t + 1) (by omega)
    rcases R.ev t (by omega) with ⟨h3, h4⟩ | ⟨g, h3, h4, h5, h6⟩
    · rw [h3] at C' ⊢; exact ⟨D.move C C' h4, fun _ _ => rfl⟩
    · rw [h4]; exact D.look R.tm C R.c2 R.pos (go t h1 h2.le D).2 h3 h5 h6
  have at_ := persist (T := T) (P := fun t => HomeBandDead col (x t) (y t) l h ρ U) D fun t h1 h2 D => (st t h1 h2 D).1
  exact R.still hu hE (fun t h1 h2 => (go t h1 h2 (at_ t h1 h2)).1) fun t h1 h2 => (st t h1 h2 (at_ t h1 h2.le)).2

/-- **From the state for the count the run ends**: `SevenOddHomeOne.HomeOneRun.count` for a follower `h` of any rank. -/
theorem count (hu : b ≤ u) (A : HomeOneAcc col (x u) (y u) e l ρ) (hE : E (homeOneCount n d + K) u T) : False := by
  obtain ⟨v, e1, e2⟩ := R.ad _ hE
  have l1 := R.le e1
  have l2 := R.le e2
  have go : ∀ t, u ≤ t → t ≤ T → HomeOneAcc col (x t) (y t) e l ρ → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := fun t h1 h2 A => by
    obtain ⟨h3, h4⟩ := A.bd (R.fx t (by omega))
    exact R.go ρ t (by omega) h2 h3 h4
  have nl : ∀ t, u ≤ t → t ≤ v → HomeOneAcc col (x t) (y t) e l ρ → ¬ HomeOneRead col (x t) l := fun t h1 h2 A hL => R.en ρ t (by omega) (by omega) A hL (R.er h2 e2)
  have at_ := persist (T := v) (P := fun t => HomeOneAcc col (x t) (y t) e l ρ) A fun t h1 h2 A =>
    A.step (R.fx t (by omega)) (R.fx (t + 1) (by omega)) R.c2 R.pos (go t h1 (by omega) A).2 (nl t h1 h2.le A) (R.ev t (by omega))
  refine HomeOneTr.ends (col := col) (x := x) (y := y) (e := e) (l := l) (ρ := ρ) (d := d) (E := E) (a := u) (T := v)
    ⟨R.pos, R.c2, fun t h => R.fx t (hu.trans h), fun t h => R.ev t (hu.trans h), fun t h1 h2 => (at_ t h1 h2).1, fun t h1 h2 => nl t h1 h2 (at_ t h1 h2),
      fun t h1 h2 => (go t h1 (by omega) (at_ t h1 h2)).2, fun t h1 h2 => (go t h1 (by omega) (at_ t h1 h2)).1, R.ad, R.le, R.er, fun h1 h i => ?_⟩ l1 e1
  obtain ⟨p, p1, p2, p3, -⟩ := R.lk (hu.trans h1) h i
  exact ⟨p, p1, p2, p3⟩

theorem gos (S : HomeBandSt col (x t) (y t) e l h ρ) (h1 : b ≤ t) (h2 : t ≤ T) : y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := by
  obtain ⟨h3, h4⟩ := S.bd (R.fx t h1) R.tm.il
  exact R.go ρ t h1 h2 h3 h4

/-- **With the reserve nobody is on its row** while `h` does not rise. -/
theorem abc (hu : b ≤ u) (S : HomeBandCore col (x u) (y u) e l ρ) (hE : E (homeBandKeep n d K) u T) : HomeBandAbove col (x u) l ρ := fun c hc => by
  by_contra h'
  exact R.count hu ⟨S.B, .inl ⟨c, hc, not_lt.1 h'⟩, S.dep⟩ (R.fe hE (by unfold homeBandKeep; omega))

/-- **With the reserve `h` is not low with the last rank** while the leader is on the middle column. -/
theorem zone (hu : b ≤ u) (S : HomeBandCore col (x u) (y u) e l ρ) (hE : E (homeBandKeep n d K) u T) (h0 : (x u l).1 = 0) (h2 : rr col h = 2) : ρ - 5 / 6 < (x u h).2 := by
  by_contra h'
  have T₁ : HomeOneTeam col l h := ⟨R.tm.il, h2, by rw [← R.tm.eq]; exact h2, fun j j1 j2 => by have := R.tm.two j j1 j2; omega⟩
  obtain ⟨v, M⟩ := S.zone T₁ (R.abc hu S hE) (R.fx u hu) h0 (not_lt.1 h')
  exact HomeOneRun.mid ⟨R.pos, R.c2, R.h33, T₁, R.fx, R.ev, R.go, R.ad, R.le, R.er, R.fe, R.lk⟩ hu M R.hK R.en hE

/-- **With one more epoch nobody is on its row** at all. -/
theorem above (hu : b ≤ u) (S : HomeBandSt col (x u) (y u) e l h ρ) (hE : E (1 + homeBandKeep n d K) u T) : HomeBandAbove col (x u) l ρ := by
  obtain ⟨w, e1, e2⟩ := R.ad 1 hE
  have l1 := R.le e1
  have l2 := R.le e2
  rcases S with S | S
  · exact R.abc hu S (R.er l1 e2)
  intro c hc
  by_contra h'
  obtain ⟨p, p1, p2, p3, -⟩ := R.lk hu e1 h
  have at_ := persist (T := p) (P := fun t => HomeBandUp col (x t) (y t) e l h ρ ∧ (x t c).2 ≤ rowOf col ρ c) ⟨S, not_lt.1 h'⟩ (fun t h1 h2 ⟨S, hc'⟩ => ?_) p p1 le_rfl
  · have := at_.1.up; rw [p3] at this; exact lt_irrefl _ this
  have C := R.fx t (by omega)
  have C' := R.fx (t + 1) (by omega)
  have hch : c ≠ h := fun h1 => by
    have := S.lo; have := (S.top); have := rr_one col h
    rw [h1, row_eq] at hc'; linarith
  have hx : (x (t + 1) c).2 ≤ rowOf col ρ c := by
    rcases R.ev t (by omega) with ⟨-, h3⟩ | ⟨g, -, h3, -⟩
    · exact ((homeOne_way h3 c).2 ((S.fo C R.tm.il).2 c hc hch).2.1).2.trans hc'
    · rw [h3]; exact hc'
  rcases (S.step R.tm C C' R.c2 R.h33 (R.gos (.inr S) (by omega) (by omega)).2 (R.ev t (by omega))).1 with K' | S' | ⟨U, D⟩
  · exact absurd (R.abc (by omega) K' (R.er (by omega : t + 1 ≤ w) e2) c hc) (not_lt.2 hx)
  · exact ⟨S', hx⟩
  · exact (R.dead (by omega) D (R.er (by omega : t + 1 ≤ w) (R.fe e2 (by unfold homeBandKeep; omega)))).elim

/-- **One event with the reserve.** -/
theorem step (hu : b ≤ u) (hv : u < v) (hE : E (1 + homeBandKeep n d K) v T) (S : HomeBandSt col (x u) (y u) e l h ρ) :
    HomeBandSt col (x (u + 1)) (y (u + 1)) e l h ρ ∧ ((x u l).1 = 0 → (∀ j, j ≠ l → y (u + 1) j = y u j) ∨ (x (u + 1) = x u ∧ HomeBandNew (x u) (y u) (y (u + 1)) l h d)) ∧
      ((x u l).1 ≠ 0 → HomeBandCore col (x u) (y u) e l ρ → HomeBandCore col (x (u + 1)) (y (u + 1)) e l ρ) := by
  have lv := R.le hE
  have C := R.fx u hu
  have C' := R.fx (u + 1) (by omega)
  have W := (R.gos S hu (by omega)).2
  have e1 := R.er hv.le hE
  have A := R.above hu S e1
  rcases S with S | S
  · obtain ⟨h1, h2⟩ := S.step R.tm A C C' R.c2 R.h33 (fun h0 => R.zone hu S (R.fe e1 (by omega)) h0) W (R.ev u hu)
    exact ⟨h1.imp_right And.right, h2, fun h0 _ => h1.resolve_right fun h' => h0 h'.1⟩
  · obtain ⟨h1, h2, h3⟩ := S.step R.tm C C' R.c2 R.h33 W (R.ev u hu)
    refine ⟨?_, fun h0 => .inl (h3 h0), fun _ K => ?_⟩
    · rcases h1 with h1 | h1 | ⟨U, D⟩
      · exact .inl h1
      · exact .inr h1
      · exact (R.dead (by omega) D (R.er (by omega : u + 1 ≤ v) (R.fe hE (by unfold homeBandKeep; omega)))).elim
    · exact absurd ((K.fo C).2 h R.tm.il).2.1 (not_le.2 S.up)

/-- **The leader is not off the middle column for `1 + homeOneCount` epochs.** -/
theorem off (hu : b ≤ u) (hv : w ≤ v) (hE : E (1 + homeBandKeep n d K) v T) (S : ∀ t, u ≤ t → t ≤ w → HomeBandSt col (x t) (y t) e l h ρ) (h0 : ∀ t, u ≤ t → t ≤ w → (x t l).1 ≠ 0) (hw : E (1 + homeOneCount n d) u w) : False := by
  obtain ⟨c, e1, e2⟩ := R.ad 1 hw
  have l1 := R.le e1
  have l2 := R.le e2
  have lv := R.le hE
  obtain ⟨p, p1, p2, p3, -⟩ := R.lk hu e1 h
  have K₀ : HomeBandCore col (x p) (y p) e l ρ := (S p p1 (by omega)).resolve_right fun S => by have := S.up; rw [p3] at this; exact lt_irrefl _ this
  have at_ := persist (T := w) (P := fun t => HomeBandCore col (x t) (y t) e l ρ) K₀ fun t h1 h2 K => (R.step (by omega) (by omega) hE (.inl K)).2.2 (h0 t (by omega) h2.le) K
  refine HomeOneTr.ends (col := col) (x := x) (y := y) (e := e) (l := l) (ρ := ρ) (d := d) (E := E) (a := p) (T := w)
    ⟨R.pos, R.c2, fun t h => R.fx t (by omega), fun t h => R.ev t (by omega), fun t h1 h2 => (at_ t h1 h2).B, fun t h1 h2 h => h0 t (by omega) h2 h.1,
      fun t h1 h2 => (R.gos (S t (by omega) h2) (by omega) (by omega)).2, fun t h1 h2 => (R.gos (S t (by omega) h2) (by omega) (by omega)).1, R.ad, R.le, R.er, fun h1 h i => ?_⟩ (by omega) (R.er p2.le e2)
  obtain ⟨p, p1, p2, p3, -⟩ := R.lk (by omega) h i
  exact ⟨p, p1, p2, p3⟩

/-- **The run ends.** -/
theorem ends (S₀ : HomeBandSt col (x b) (y b) e l h ρ) (hE : E (homeBandCount n d K) b T) : False := by
  have hl := R.tm.il
  obtain ⟨v, e0, eT⟩ := R.ad _ hE
  have lT := R.le eT
  have S : ∀ t, b ≤ t → t ≤ v → HomeBandSt col (x t) (y t) e l h ρ := persist (T := v) (P := fun t => HomeBandSt col (x t) (y t) e l h ρ) S₀ fun t h1 h2 S => (R.step h1 h2 eT S).1
  have A : ∀ t, b ≤ t → t ≤ v → HomeBandAbove col (x t) l ρ := fun t h1 h2 => R.above h1 (S t h1 h2) (R.er h2 eT)
  have W : ∀ t, b ≤ t → t ≤ v → ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := fun t h1 h2 => (R.gos (S t h1 h2) h1 (by omega)).2
  have nm := fun t h1 (h2 : t < v) => (R.step (u := t) h1 h2 eT (S t h1 h2.le)).2.1
  obtain ⟨b₁, e1, e0⟩ := R.ad _ e0
  obtain ⟨b₂, e2, e0⟩ := R.ad _ e0
  obtain ⟨b₃, e3, e0⟩ := R.ad _ e0
  obtain ⟨b₄, e4, e5⟩ := R.ad _ e0
  have l1 := R.le e1
  have l2 := R.le e2
  have l3 := R.le e3
  have l4 := R.le e4
  have l5 := R.le e5
  -- the far followers
  have sm : ∀ t, b ≤ t → ∀ j, j ≠ l → (x t j).1 = (x b j).1 := fun t h1 j hj => (R.fx b le_rfl).same (R.fx t h1) hj
  obtain ⟨F, hF⟩ : ∃ F : Fin n → Prop, ∀ j, F j ↔ j ≠ l ∧ j ≠ h ∧ 1 < |(x b j).1| := ⟨_, fun _ => Iff.rfl⟩
  have fF : ∀ j, F j → ∀ t, b₁ ≤ t → t ≤ v → x t j = x b₁ j := fun j hj t h1 h2 => by
    obtain ⟨j1, j2, j3⟩ := (hF j).1 hj
    refine (R.calm le_rfl e1 (w := v) (fun t h1 h2 => ?_) t h1 h2).2
    exact (S t h1 h2.le).far R.tm (A t h1 h2.le) (R.fx t h1) R.h33 (W t h1 h2.le) (nm t h1 h2) j1 j2 (by rw [sm t h1 j j1]; exact j3) (R.ev t h1)
  obtain ⟨p, hp, top⟩ : ∃ p, F p ∧ ∀ j, F j → (x b₁ j).2 ≤ (x b₁ p).2 := by
    obtain ⟨p, -, ⟨a1, a2, -, a4⟩, -⟩ := homeBand_two (R.fx b le_rfl) (by have := R.h33; omega) h h
    obtain ⟨q, q1, q2⟩ := Finset.exists_max_image (Finset.univ.filter F) (fun j => (x b₁ j).2) ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hF p).2 ⟨a1, a2, a4⟩⟩⟩
    exact ⟨q, (Finset.mem_filter.1 q1).2, fun j hj => q2 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
  obtain ⟨p1, p2, p3⟩ := (hF p).1 hp
  obtain ⟨H, hH⟩ : ∃ H, H = (x b₁ p).2 := ⟨_, rfl⟩
  have pH : ∀ t, b₁ ≤ t → t ≤ v → (x t p).2 = H := fun t h1 h2 => by rw [fF p hp t h1 h2, hH]
  have hHρ : ρ - 1 / 10 ≤ H ∧ H ≤ ρ := by
    obtain ⟨g1, g2, g3⟩ := (S b₁ l1 (by omega)).band (R.fx b₁ l1) (A b₁ l1 (by omega)) p1 p2 (by rw [sm b₁ l1 p p1]; exact p3)
    rw [hH]; exact ⟨g1.trans g2, g3⟩
  have np : ∀ t, b ≤ t → t ≤ v → (x t l).1 = 0 → ¬ ∃ M, Pat col (x t) (fun j => j ≠ l) M := fun t h1 h2 =>
    (S t h1 h2).nopat R.tm (A t h1 h2) (R.fx t h1) R.c2 R.h33 fun K h0 => R.zone h1 K (R.fe (R.er h2 eT) (by omega)) h0
  -- the leader rests, and later it is on the middle column
  obtain ⟨p₀, q1, q2, q3, -⟩ := R.lk l1 e2 l
  obtain ⟨t₁, r1, r2, r3, r4⟩ : ∃ t₁, p₀ ≤ t₁ ∧ t₁ ≤ b₃ ∧ (x t₁ l).1 = 0 ∧ (y t₁ l).1 = 0 := by
    have ex : ∃ t, p₀ ≤ t ∧ t ≤ b₃ ∧ (x t l).1 = 0 := by
      by_contra hc
      push Not at hc
      exact R.off (u := p₀) (w := b₃) (by omega) (by omega) eT (fun t h1 h2 => S t (by omega) (by omega)) hc (R.er q2.le e3)
    obtain ⟨g1, g2, g3⟩ := Nat.find_spec ex
    refine ⟨Nat.find ex, g1, g2, g3, ?_⟩
    rcases g1.eq_or_lt with g1 | g1
    · rw [← g1] at g3 ⊢; rw [q3]; exact g3
    obtain ⟨t, ht⟩ : ∃ t, Nat.find ex = t + 1 := ⟨Nat.find ex - 1, by omega⟩
    have g4 : (x t l).1 ≠ 0 := fun h' => Nat.find_min ex (m := t) (by omega) ⟨by omega, by omega, h'⟩
    rw [ht] at g3 g2 ⊢
    rcases R.ev t (by omega) with ⟨h3, h4⟩ | ⟨g, -, h4, -⟩
    · rw [h3]; exact stop_arrive ((S t (by omega) (by omega)).side (R.fx t (by omega)) hl) h4 g4 g3
    · rw [h4] at g3; exact absurd g3 g4
  -- it leaves the column
  obtain ⟨t₂, s1, s2, O⟩ : ∃ t, t₁ ≤ t ∧ t ≤ b₄ ∧ HomeBandOff (x t) (y t) l ρ H := by
    by_contra hc
    push Not at hc
    have on := persist (T := b₄) (P := fun t => HomeBandOn (x t) (y t) l ρ H) (p := t₁) ⟨r3, .inl r4⟩ fun t h1 h2 O =>
      (O.step (S t (by omega) (by omega)) (S (t + 1) (by omega) (by omega)) R.tm (R.fx t (by omega)) (R.fx (t + 1) (by omega)) R.c2 (W t (by omega) (by omega)) (np t (by omega) (by omega)) hHρ.1 p1 (pH t (by omega) (by omega)) (R.ev t (by omega))).resolve_right
        (hc (t + 1) (by omega) h2)
    have new : ∀ t, t₁ ≤ t → t < b₄ → (∀ j, j ≠ l → y (t + 1) j = y t j) ∨ ⌈(H - (y (t + 1) h).2) / d⌉₊ < ⌈(H - (y t h).2) / d⌉₊ := fun t h1 h2 => by
      refine (nm t (by omega) (by omega) (on t h1 h2.le).1).imp_right fun ⟨_, _, _, g3, i, i1, i2, i3, i4, i5, i6⟩ => ?_
      have hi : (x t i).2 = H := by
        have hFi : F i := (hF i).2 ⟨i1, i2, by rw [← sm t (by omega) i i1]; exact i3⟩
        refine le_antisymm ?_ (by rw [← pH t (by omega) (by omega)]; exact i5 p p1 p2)
        rw [fF i hFi t (by omega) (by omega), hH]; exact top i hFi
      rw [hi] at i4 i6
      exact homeOne_up R.pos g3 i4 i6
    have q0 : ⌈(H - (y t₁ h).2) / d⌉₊ ≤ homeBandSteps d := by
      have := (((S t₁ (by omega) (by omega)).bd (R.fx t₁ (by omega)) hl).1.2.2 h hl).2.1
      exact homeOne_ceil R.pos (by linarith [hHρ.2])
    have qm : ∀ t, t₁ ≤ t → t < b₄ → ⌈(H - (y (t + 1) h).2) / d⌉₊ ≤ ⌈(H - (y t h).2) / d⌉₊ := fun t h1 h2 => by
      rcases new t h1 h2 with h' | h'
      · rw [h' h hl]
      · exact h'.le
    obtain ⟨u, w, u1, u2, u3, u4⟩ := homeOne_quiet (E := E) R.ad R.le (f := fun t => ⌈(H - (y t h).2) / d⌉₊) (K := 2) (T := b₄) (homeBandSteps d) t₁ q0 qm (R.er r2 e4)
    exact R.still (by omega) u3 (fun t h1 h2 => (R.gos (S t (by omega) (by omega)) (by omega) (by omega)).1) fun t h1 h2 => (new t (by omega) (by omega)).resolve_right (not_lt.2 (u4 t h1 h2).ge)
  -- and does not come back
  have off := persist (T := v) (P := fun t => HomeBandOff (x t) (y t) l ρ H) O fun t h1 h2 O =>
    O.step (S t (by omega) (by omega)) R.tm (A t (by omega) (by omega)) (R.fx t (by omega)) R.c2 (W t (by omega) (by omega)) hHρ.1 p1 (pH t (by omega) (by omega)) (R.ev t (by omega))
  exact R.off (u := t₂) (w := v) (by omega) le_rfl eT (fun t h1 h2 => S t (by omega) h2) (fun t h1 h2 => (off t h1 h2).1.1) (R.er s2 e5)

end HomeBandRun

end run

section world

open SevenOddEnter (Entry Soon NearRow Held)
open SevenRowRest (Dropped)
open SevenOddPerSize

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l h : Fin w.1.n} {s t₀ t t₁ T : ℕ}

/-- **The number of epochs to the end**, for `n` robots and the least step `d` in grid units. -/
def homeBandTime (n : ℕ) (d : ℝ) : ℕ := homeBandCount n d (homeOneFin n d)

/-- **Only the follower `h` has the colour of the leader, every odd `n ≥ 33`**: from every time `t` after the row has been left, up to and including the first `LastPhase`, the run ends within `homeBandTime` epochs. -/
theorem homeBand_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h33 : 33 ≤ w.1.n) (c2 : (palette w.1.col).card = 2) (hl' : h ≠ l) (hc : w.1.col h = w.1.col l) (hu : ∀ j, j ≠ l → j ≠ h → w.1.col j ≠ w.1.col l)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (homeBandTime w.1.n (δ / α)) t T) : ∃ Y, Soon r α c Y t T := by
  have h2 := perSize_differ c2.ge
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, H⟩ := homecoming_account hδ hr ho hn h2 c2 hEn hl hs hD
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have ev : ∀ t, t₀ ≤ t → Ev w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) (δ / α) := fun t h => event hδ hr hn h2 (sy t (hs.trans h))
  have hd : 0 < δ / α := div_pos hδ hα
  have rh : rr w.1.col h = rr w.1.col l := by unfold rr; rw [hc]
  have rk : ∀ j, j ≠ l → j ≠ h → rr w.1.col j ≠ rr w.1.col h := fun j j1 j2 hj => hu j j1 j2 (SevenSpanMid.rr_col (hj.trans rh))
  have r1 : ∀ j, 1 ≤ rr w.1.col j := fun j => rk_pos (mem_palette _ j)
  have r2 : ∀ j, rr w.1.col j ≤ 2 := fun j => by rw [← c2]; exact rk_le _ _
  have TT : LevTm w.1.col l h := ⟨hl', rh, fun j j1 j2 => by have := rk j j1 j2; have := r1 j; have := r2 j; have := r1 h; have := r2 h; omega⟩
  -- the state holds up to the first final phase
  have K : ∀ u, t₀ ≤ u → u ≤ t → HomeBandCore w.1.col (plc r α c u) (tgt r α c u) e l ρ := by
    refine persist (T := t) (P := fun u => HomeBandCore w.1.col (plc r α c u) (tgt r α c u) e l ρ) ?_ fun u hu' hut K => ?_
    · obtain ⟨C₀, ⟨u, u1, u2, -⟩ | ⟨S, B⟩⟩ := H t₀ le_rfl
      · exact absurd u1 (not_le.2 u2)
      obtain ⟨d1, d2⟩ := hD.1.lead l C₀.hl
      have d1 : (plc r α c t₀ l).2 = ρ := d1
      have d2 : (tgt r α c t₀ l).2 = ρ := d2
      have d3 : tgt r α c t₀ l = plc r α c t₀ l := (hD.2 l C₀.hl).1
      have df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (tgt r α c t₀ j).2 := fun j hj => (hD.1.foll j (C₀.inn hj)).1
      refine ⟨S, fun a ha h' => absurd (df a ha) (not_le.2 h'), B, by rw [d1, d2]; constructor <;> linarith, fun h => ?_⟩
      rw [d3, h, abs_zero]; exact ⟨le_rfl, .inl (by norm_num)⟩
    · obtain ⟨n1, n2⟩ := hno u hu' hut
      have C := (H u hu').1
      have C' := (H (u + 1) (by omega)).1
      have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c u)) h := fun hW => n1 (.inr (.inl ((K.bd C).2 hW)))
      rcases ev u hu' with ⟨g1, g2⟩ | ⟨g, g1, g2, g3, g4⟩
      · rw [g1] at C' ⊢; exact K.move C C' g2
      · rw [g2]
        refine K.look TT C c2 hW g1 g3 g4 (fun _ h0 ⟨M, h⟩ => n2 ⟨h0, l, M, h.mono fun j hj => hj.1⟩) fun hg h0 => ?_
        by_contra hz
        obtain ⟨-, M, k, -, -, hP, -⟩ := (goal C hg hW g4 hz).resolve_right fun h => h.1 h0
        exact n2 ⟨h0, g, M, hP⟩
  by_contra hN
  push Not at hN
  refine HomeBandRun.ends (col := w.1.col) (x := plc r α c) (y := tgt r α c) (e := e) (l := l) (h := h) (ρ := ρ) (d := δ / α) (b := t) (T := T) (K := homeOneFin w.1.n (δ / α)) (E := fun k s t => r.EpochsBetween k s t)
    ⟨hd, c2, h33, TT, fun u hu => (H u (ht.trans hu)).1, fun u hu => ev u (ht.trans hu), fun ρ u u1 u2 B hW => ?_, fun p => epochs_add p, epochs_le, fun h h' => epochs_earlier h h', fun h h' => epochs_fewer h h', fun {u v} hu h i => ?_,
      by unfold homeOneFin; omega, fun ρ u u1 u2 A hR hE => ?_⟩ (.inl (K t ht le_rfl)) hE
  · have near : NearRow r α (ρ * α) u := by
      have kk : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast c2
      refine SevenOddEnter.near_of_close (c := c) hα fun i => ?_
      change |(plc r α c u i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c u i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
      rw [kk]
      obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := B
      by_cases hi : i = l
      · rw [hi]; constructor <;> rw [abs_le] <;> constructor <;> linarith
      · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := b5 i hi
        constructor <;> rw [abs_le] <;> constructor <;> linarith
    exact ⟨fun h => hN _ ⟨u, u1, u2, .inr (SevenOddEnter.rests_of_units (c := c) ho hα h), near⟩, fun h => hN _ ⟨u, u1, u2, .inl (.inr (.inl (hW h))), near⟩⟩
  · obtain ⟨p, p1, p2, p3⟩ := SevenQuiet.looks_in h i
    exact ⟨p, p1, p2, SevenOddHeld.look_turn hδ hr hn h2 (sy p (by omega)) p3⟩
  · obtain ⟨⟨V, P, q, k, I, W, D⟩, Wt, -⟩ := A
    have C := (H u (ht.trans u1)).1
    obtain ⟨i, M, hP, h⟩ := homeOne_real (e := e) (y := tgt r α c u) Wt hR
    obtain ⟨ql, all⟩ := h V P q k I
    obtain ⟨Y, u', g1, g2, h⟩ := homeLeft_fin hδ hr ho (by omega) h2 c2 hEn (hs.trans (ht.trans u1)) C I W D hR.1 hP ql all hE
    exact hN Y ⟨u', u1.trans g1, g2, h⟩

/-- **The alternative that `SevenOddHomeOne.homeOne_ends` leaves ends**: the first `LastPhase` is a pattern of all followers but `h`, the only follower of the colour of the leader. The pattern itself (`_hP`) is not used, `homeBand_ends` covers every first `LastPhase`. -/
theorem homeBand_pattern_ends {M : ℝ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h33 : 33 ≤ w.1.n) (c2 : (palette w.1.col).card = 2) (hl' : h ≠ l) (hc : w.1.col h = w.1.col l) (hu : ∀ j, j ≠ l → j ≠ h → w.1.col j ≠ w.1.col l)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (_hL : LastPhase w.1.col (plc r α c t) l) (_hP : Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ h) M)
    (hE : r.EpochsBetween (homeBandTime w.1.n (δ / α)) t T) : ∃ Y, Soon r α c Y t T :=
  homeBand_ends hδ hr ho h33 c2 hl' hc hu hEn hl hs hD ht hno hE

/-- **The number of epochs in the size of the start**: at most a constant times the third power of `epochs`. -/
theorem homeBand_time : ∃ A : ℕ, ∀ (δ α : ℝ) (w : SepWorld), 0 < δ → 0 < α → 33 ≤ w.1.n → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 → homeBandTime w.1.n (δ / α) ≤ A * epochs δ w.1 ^ 2 * epochs δ w.1 := by
  refine ⟨2000, fun δ α w hδ hα h33 hsp => ?_⟩
  have ht := SevenOddEqual.time_le (w := w) hδ hα (by omega) hsp
  have hnr : (33 : ℝ) ≤ w.1.n := by exact_mod_cast h33
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have h1 := Nat.le_ceil (height w.1 / δ)
  have h3 := Nat.le_ceil (width w.1 / δ)
  unfold homeBandTime homeBandCount homeBandKeep homeOneFin
  obtain ⟨N, hN⟩ : ∃ N, N = epochs δ w.1 := ⟨_, rfl⟩
  rw [← hN] at ht ⊢
  unfold epochs at hN
  generalize ⌈height w.1 / δ⌉₊ = a at *
  generalize ⌈width w.1 / δ⌉₊ = b at *
  generalize SevenOddEqual.time w.1.n (δ / α) = τ at *
  obtain ⟨q, hq⟩ : ∃ q, q = a + b := ⟨_, rfl⟩
  rw [← hq] at hN
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have e1 : ((w.1.n - 1 : ℕ) : ℝ) = w.1.n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  -- the inverse of the least step
  have key : (w.1.n - 1 : ℝ) * (α / δ) ≤ 2 * q := by
    have h5 := div_le_div_of_nonneg_right hsp hδ.le
    rw [add_div, mul_div_assoc 2 (height w.1), hh] at h5
    have : 2 * (α * (((w.1.n : ℝ) - 1) / 2)) / δ = (w.1.n - 1 : ℝ) * (α / δ) := by ring
    rw [this] at h5
    rw [hq]; push_cast; linarith
  have pos : 0 < α / δ := div_pos hα hδ
  have q1 : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this] at key; push_cast at key
    nlinarith
  have small : 16 * (α / δ) ≤ q := by nlinarith
  have s1 : homeOneSteps (δ / α) ≤ q := Nat.ceil_le.2 (by rw [show 12 / (δ / α) = 12 * (α / δ) by field_simp]; linarith)
  have s2 : homeBandSteps (δ / α) ≤ q := Nat.ceil_le.2 (by rw [show 3 / (δ / α) = 3 * (α / δ) by field_simp]; linarith)
  have s3 : homeOneCount w.1.n (δ / α) ≤ 28 * N := by
    have h6 : ⌊3 * ((w.1.n - 1 : ℕ) : ℝ) / (δ / α)⌋₊ ≤ 6 * q := by
      refine (Nat.floor_le_floor (b := ((6 * q : ℕ) : ℝ)) ?_).trans (Nat.floor_natCast _).le
      rw [e1, show 3 * ((w.1.n : ℝ) - 1) / (δ / α) = 3 * (((w.1.n : ℝ) - 1) * (α / δ)) by field_simp]
      push_cast; linarith
    unfold homeOneCount
    calc (4 * (w.1.n - 1) + 3) * (⌊3 * ((w.1.n - 1 : ℕ) : ℝ) / (δ / α)⌋₊ + 1) ≤ (4 * w.1.n) * (7 * q) := Nat.mul_le_mul (by omega) (by omega)
      _ = 28 * N := by rw [hN]; ring
  have n1 : 1 ≤ N := by rw [hN]; exact Nat.mul_pos (by omega) q1
  have qN : q ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left _ (by omega)
  have s4 : homeOneStay w.1.n (δ / α) ≤ 40 * (N * N * N) := by
    unfold homeOneStay homeOneQuiet
    have g1 : 2 * homeOneSteps (δ / α) + 1 ≤ 3 * N := by omega
    have g2 : 1 + (1 + 1 * (2 * homeOneSteps (δ / α) + 1)) * (2 * homeOneSteps (δ / α) + 1) ≤ 13 * (N * N) := by
      have := Nat.mul_le_mul (by omega : 1 + 1 * (2 * homeOneSteps (δ / α) + 1) ≤ 4 * N) g1
      have h8 : 1 ≤ N * N := Nat.mul_pos n1 n1
      calc _ ≤ 1 + 4 * N * (3 * N) := by omega
        _ = 1 + 12 * (N * N) := by ring
        _ ≤ _ := by omega
    have g3 : w.1.n * homeOneSteps (δ / α) + 2 ≤ 3 * N := by
      have := Nat.mul_le_mul_left w.1.n s1
      rw [← hN] at this; omega
    have h9 : 1 ≤ N * N * N := Nat.mul_pos (Nat.mul_pos n1 n1) n1
    have := Nat.mul_le_mul g2 g3
    calc _ ≤ 1 + 13 * (N * N) * (3 * N) := by omega
      _ = 1 + 39 * (N * N * N) := by ring
      _ ≤ _ := by omega
  have c3 : N ≤ N * N * N := by
    calc N = N * 1 := (Nat.mul_one N).symm
      _ ≤ N * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_pos n1 n1)
      _ = _ := by ring
  have e3 : 2000 * N ^ 2 * N = 2000 * (N * N * N) := by ring
  rw [e3]
  omega

/-! ## The teams -/

/-- **Which leader a team of two colours can have**: two followers have its colour (`SevenOddHomeLeft.homeLeft_mates`), or exactly one has (`homeBand_ends`). -/
theorem homeBand_leader (w : SepWorld) (l : Fin w.1.n) : ElevenMates w l ∨ ∃ h, h ≠ l ∧ w.1.col h = w.1.col l ∧ ∀ j, j ≠ l → j ≠ h → w.1.col j ≠ w.1.col l := by
  obtain ⟨h, h1, h2⟩ := w.2.2.2 l
  by_cases hm : ∃ j, j ≠ l ∧ j ≠ h ∧ w.1.col j = w.1.col l
  · obtain ⟨j, j1, j2, j3⟩ := hm
    exact .inl ⟨h, j, j2.symm, h1, j1, h2, j3⟩
  · push Not at hm
    exact .inr ⟨h, h1, h2, hm⟩

/-- **Two colours, every odd `n ≥ 33`: the run ends from `Held`**, within a constant times the third power of `epochs`; one constant for all `n`, `δ` and starts. -/
theorem homeBand_any : ∃ A : ℕ, ∀ (δ : ℝ) (w : SepWorld), 0 < δ → 33 ≤ w.1.n → Odd w.1.n → (palette w.1.col).card = 2 → SevenOddExact.LooseAnyAt (A * epochs δ w.1 ^ 2) δ w := by
  obtain ⟨A₁, mates⟩ := homeLeft_mates
  obtain ⟨A₂, time⟩ := homeBand_time
  refine ⟨A₁ + A₂, fun δ w hδ h33 ho c2 r hr α c ρ s t₁ l hEn _ _ hH _ T hT => ?_⟩
  have h1 := (SevenRowRest.budget hδ hEn.framed.1 (by omega) hEn.size).1
  have h1' : 1 ≤ epochs δ w.1 ^ 2 := Nat.pow_pos h1
  rcases homeBand_leader w l with hm | ⟨h, h2, h3, h4⟩
  · refine mates δ hδ w h33 ho c2 r hr α c ρ s t₁ l hEn hH hm T (epochs_fewer hT (Nat.mul_le_mul_right _ ?_))
    calc A₁ ≤ A₁ + A₂ := Nat.le_add_right _ _
      _ = (A₁ + A₂) * 1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1'
  · obtain ⟨t₀, g1, g3, hD, -⟩ := hH.drop
    have b := (time δ α w hδ hEn.framed.1 h33 hEn.size).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left A₂ A₁)))
    obtain ⟨Y, u, u1, u2, h'⟩ := homeBand_ends hδ hr ho h33 c2 h2 h3 h4 hEn hH.lead g1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) (epochs_earlier g3 (epochs_fewer hT b))
    exact ⟨Y, u, g1.trans u1, u2, h'⟩

/-- **Every team of two colours with an odd number `n ≥ 33` of robots is solved, from every start and for every `δ`**, within a constant times the third power of `epochs`; one constant for all `n`. -/
theorem homeBand_solved : ∃ A : ℕ, ∀ (δ : ℝ) (w : SepWorld), 0 < δ → 33 ≤ w.1.n → Odd w.1.n → (palette w.1.col).card = 2 →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk ((A + A * epochs δ w.1 ^ 2) * epochs δ w.1) := by
  obtain ⟨A, h⟩ := homeBand_any
  obtain ⟨C, h'⟩ := SevenOddExact.separates_of_any_at
  refine ⟨C + A, fun δ w hδ h33 ho c2 => ?_⟩
  obtain ⟨g1, g2⟩ := h' (A * epochs δ w.1 ^ 2) δ hδ w ho fun _ _ => h δ w hδ h33 ho c2
  exact ⟨g1, fun r hr T hT => g2 r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))))⟩

end world

/-! ## The teams that were left, and the row -/

section row

open SevenOddThreeUp

/-- **Every team of `SevenOddThreeUp.ThreeUpPair` is solved**, for every `δ`. -/
theorem homeBand_pair_solved (w : SepWorld) (ho : Odd w.1.n) (h : ThreeUpPair w) (δ : ℝ) (hδ : 0 < δ) : (modelAt δ).Solves program w := by
  obtain ⟨A, h'⟩ := homeBand_solved
  exact (h' δ w hδ h.1.2.1 ho h.1.2.2).1

/-- **Every team with an odd number of robots is solved**, from every start and for every `δ`. -/
theorem homeBand_odd_solved (w : SepWorld) (ho : Odd w.1.n) (δ : ℝ) (hδ : 0 < δ) : (modelAt δ).Solves program w := by
  by_cases h : ThreeUpPair w
  · exact homeBand_pair_solved w ho h δ hδ
  · obtain ⟨C, h'⟩ := threeUp_solved_pair _ ho
    exact (h' w rfl h δ hδ).1

/-- **The row from the teams with an even number of robots alone.**  They are open (hypothesis `he`), so this does not prove the row. -/
theorem homeBand_row_of_even (he : ∀ w : SepWorld, Even w.1.n → (modelAt 1).Solves program w) : Claims.separation.obligation_Flocchini2025Separation_async_1 model_async model_async_assumptions :=
  threeUp_row_pair he fun w ho h => homeBand_pair_solved w ho h 1 one_pos

end row

end SevenOddHomeBand

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
