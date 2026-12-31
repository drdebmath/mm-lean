module

public import MobilityMatters.Survey.Separation.Async.SevenOddHomeLeft

/-!
# Seventh revision, two colours, odd `n ≥ 33`: one follower of the colour of the leader, the case `HomecomingLeft`

Hub task 7627, item (3) of task 7622, after `SevenOddHomeLeft.lean`.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The states, the account and the numbers are ours.  No survey row is booked.

**Results.**  Exactly one follower `h` has the colour of the leader `l`.  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near some height.  `SevenOddHomeLeft.homeLeft_one` leaves two alternatives at the first final phase:
(A) it is a pattern of all followers but `h`; (B) the leader and `h` have the last rank, and the state is `HomecomingLeft` with `h` called.

* `homeOne_left_ends`: **the run ends from every first final phase that is a pattern of all followers but some `i ≠ h`**, within `homeOneTime n (δ / α)` epochs.  This contains all of (B).
* `homeOne_ends`: **`homeLeft_one` without alternative (B)**, for every odd `n ≥ 33`.
* **Alternative (A) stays open**, so no new team of robots is solved here, and `HomeLeftList` keeps its part with two colours.

## The proof of (B)

`a` is the called follower `h`, `ρ` the row, `v = min V (ρ - 1/12)`.  All other followers have the first rank.

**1. The first final phase** (`homeOne_first`).  If all unpaid followers of the pattern rest on their rows, `homeLeft_fin` ends the run.  Otherwise the left-out follower `i` is on its row or lower, and step 6 applies at once; or all followers but `a` are in the band from `ρ - 1/10` to `v`, and `a` is next to the middle at `ρ - 5/6` or lower: `HomeOneMid`.
That the leader does not rise there, and goes sideways only over a follower that is `3/4` lower, comes from the run before this phase (`HomeOneSink`).

**2. The leader is on the middle column** (`HomeOneMid`).  Here `a` and the followers of the first rank can read last signals.  `a` rises only if the leader is at `M - 2`, and falls only if it is at `M - 1`; a follower of the first rank only rises, to a height at which another one is.
The leader does not rise.  After one epoch the first new target of the followers of the first rank fixes the height to which all later ones rise, so they get boundedly many; and between two of them `a` and the leader get boundedly many (`homeOneQuiet`).  So the leader leaves the column within `homeOneStay n d + 1` epochs (`HomeOneRun.leaves`).

**3. Off the column, before a call** (`HomeOneOff`).  Nobody gets a new target except by a call of `a`: `a` is above its row for every level at which the others are.  Within two epochs `a` is called, or all rest (`HomeOneRun.call`).

**4. The call of `a`** (`HomeOneOff.start`) under a level `Ξ` finds all other followers exactly at `Ξ`.  The account `StopAcc` starts afresh for the row `Ξ`, with nobody paid and `a` pending, if no follower still rises.

**5. Followers that still rise from `Ξ`** (`HomeOneRise`) are all on one distance from the middle.  The account holds with their rises cut off (`homeOneCap`).  Within one epoch one of them comes above `Ξ`; then no follower gets a new target any more (`HomeOneDead`: three followers on different distances are not above `Ξ`), and all rest within two epochs.

**6. The count** (`HomeOneTr`, `HomeOneRun.count`).  The later run can be in `LastPhase` without an end: all followers but `a` show a pattern, but `a` is too low to read it.  So the count of `SevenOddReach.Tr` is repeated with "nobody can read a pattern" (`¬ HomeOneRead`) for "no `LastPhase`".
A pattern that is read is true if a follower is on its row or lower while the leader is on the middle column (`HomeOneWit`, `homeOne_real`); then `homeLeft_fin` ends the run.

## Status

`Run`: `0 < δ`, an admitted run, `n` odd, `palette` of size `2`, an `Entry` at `s`.  `First`: `l` leads at `s`, `Dropped` at `t₀ ≥ s`, `t ≥ t₀`, not over and no `LastPhase` from `t₀` to before `t`.  `One`: `h ≠ l` has the colour of `l`, and no other follower has it.  `Team`: `HomeOneTeam`.
`Two`: two colours.  `Whole`: no complete break (`WaitAt`).  Everything is a proof for all `n` in the range; nothing is a finite computation.

| statement | status | about | hypotheses |
|---|---|---|---|
| `homeOne_look_a`, `homeOne_look_o`, `homeOne_look_l` | PROVED | one *Look* | `HomeOnePlace`, `Team`, `Fix`, `Two`, `n ≥ 9`, `0 < d`, the leader on the middle column, `Whole`; for `look_o` the follower is neither `l` nor `a` |
| `homeOne_side` | PROVED | one *Look* | `Fix`, `Two`, the leader less than `2/5` from the middle, `Whole`, no homecoming (`HomeX`); **alternatives in the conclusion**, one of them a good view |
| `HomeOneMid.look`, `HomeOneMid.move` | PROVED | one event | `HomeOneMid`, `Team`, `Fix`; for a *Look* `Two`, `n ≥ 9`, `0 < d`, `Whole`; for a move the leader stays on the middle column |
| `HomeOneMid.leave` | PROVED | one event | `HomeOneMid`, `Team`, `Fix` before and after, a move with `(x' l).1 ≠ 0` |
| `HomeOneRun.leaves` | PROVED | runs | `HomeOneRun`, `HomeOneMid` at `s ≥ b`, `w ≤ T`, `homeOneStay n d + 1` epochs from `s` to `w` |
| `HomeOneOff.look` | PROVED | one event | `HomeOneOff`, `Team`, `Fix`, `Two`, `n ≥ 9`, `0 < d`, `Whole`; **alternative in the conclusion**: a call of `a` |
| `HomeOneOff.start` | PROVED | one event | `HomeOneOff` with `i = a`, `Team`, `Fix`, `Two`, `n ≥ 11`, `Whole`, a new target of `a`; **alternatives in the conclusion**: `HomeOneAcc`, `HomeOneRise` |
| `HomeOneRise.move`, `HomeOneRise.look`, `HomeOneRise.pre` | PROVED | one event, a state | `HomeOneRise`, `Fix`; for a move `a ≠ l`, with an **alternative**: a follower above `Ξ`; for a *Look* `Two`, `0 < d`, `Whole`; for `pre` `Team`, `n ≥ 13` |
| `HomeOneDead.look`, `HomeOneRun.dead` | PROVED | one event, runs | `HomeOneDead`, `r` above the level; `Fix`, `Two`, `0 < d`, `Whole`; for runs `HomeOneRun` and two epochs |
| `HomeOneAcc.step` | PROVED | one event | `HomeOneAcc`, `Fix` before and after, `Two`, `0 < d`, `Whole`, nobody can read a pattern |
| `HomeOneRun.call` | PROVED | runs | `HomeOneRun`, `b ≤ u`, `w ≤ T`, `HomeOneOff` at `u`, `E 2 u w`; the conclusion is a call of `a` within two epochs |
| `HomeOneRun.stay_l` | PROVED | runs | `HomeOneRun` and `HomeOneStay`, `b ≤ s`, `w ≤ T`, `s ≤ u`, `t ≤ w`, `E (1 + 1 * (2 * homeOneSteps d + 1)) u t`, no new target of a follower (`j ≠ l`) on `[u, t)` |
| `HomeOneRun.stay_a` | PROVED | runs | `HomeOneRun` and `HomeOneStay`, `b ≤ s`, `w ≤ T`, `s ≤ u`, `t ≤ w`, `E (1 + (1 + 1 * (2 * homeOneSteps d + 1)) * (2 * homeOneSteps d + 1)) u t`, no new target of a follower of the first rank (`j ≠ l`, `j ≠ a`) on `[u, t)` |
| `HomeOneRun.stay_o` | PROVED | runs | `HomeOneRun` and `HomeOneStay`, `b ≤ s`, `w ≤ T`, `E (homeOneStay n d) s w` |
| `HomeOneBook.step` | PROVED | one event | `HomeOneBook`, `Fix` before and after, `Two`, no complete break (`WaitAt`), nobody can read a pattern (`¬ HomeOneRead`), an event `Ev` |
| `HomeOneBook.anew` | PROVED | one event | `HomeOneBook`, `Fix`, `Two`, `i ≠ l`, `1 ≤ k' ≤ (palette col).card`, the leader at the signal point of `i`, all others good for `Ξ`, rested followers unchanged, `(y i).2 ≤ Ξ - 1` |
| `homeOne_bad` | PROVED | a state | `Team`, `ca` (the height of `a`), `p ≠ l`, `p ≠ a`, `p` in the band, `Ξ < ρ + 1`, `Gd` for `p` and for `a`; the hypothesis `_hv` on the band of `v` is **unused** (the proof does not use it) |
| `homeOne_real` | PROVED | a state | `HomeOneWit`, `HomeOneRead`; the conclusion is for every account `StopAcc` |
| `HomeOneTr.ends` | PROVED | runs | `HomeOneTr`, `a ≤ T`, `homeOneCount n d` epochs |
| `HomeOneRun.count`, `HomeOneRun.off`, `HomeOneRun.mid` | PROVED | runs | `HomeOneRun`, the state `HomeOneAcc`, `HomeOneOff`, `HomeOneMid` at `u ≥ b`, `K` epochs do not follow a pattern that is read (`en`; `homeOne_left_ends` proves it), `3 ≤ K` for the last two, the epochs of the statement |
| `homeOne_sinks` | PROVED | one *Look* | `Team`, `Fix`, `Two`, `n ≥ 9`, `Whole`, all followers at `ρ` or lower, no pattern of all followers if the leader is on the middle column |
| `homeOne_first` | PROVED | a state | `Team`, `StopAcc`, `ElevenStrict`, `Sides`, `HomeOneSink`, `Fix`, the leader on the middle column and its target at most `43/5` deep, a pattern without `i`, `HomecomingLeft`, a follower of the pattern with an old target; **alternatives in the conclusion** |
| `homeOne_left_ends` | PROVED | runs | `Run`, `n ≥ 33`, `One`, `First`, the leader on the middle column at `t`, a pattern without `i` at `t`, `i ≠ h`, `homeOneTime n (δ / α)` epochs from `t` to `T` |
| `homeOne_ends` | PROVED | runs | `Run`, `n ≥ 33`, `One`, `First`, `LastPhase` at `t`, the same epochs; **alternative in the conclusion**: (A), a pattern of all followers but `h` |
| (A): the end from a pattern of all followers but `h` | OPEN | | see below |
| two colours, one of them used by exactly two robots, `n ≥ 33`: solved | OPEN | | needs (A) |

`HomeOneRun` and `HomeOneTr` are lists of facts of a run that does not end; `homeOne_left_ends` proves the first from `Run`, and `HomeOneRun.count` the second from the first.

**What is missing for (A)**, by hand only, not proved here.  If all unpaid followers of the pattern rest on their rows, `homeLeft_fin` applies; if `h` is on its row or lower, `HomeOneWit` holds and the count applies.  There remains `h` above its row while another follower has an old target.
Then `h` can be in the band and read the pattern for the rank of the others, which is not its own.  `HomeOneMid` does not cover this: it has `h` at `ρ - 5/6` or lower.

**Adapted, not reused.**  `HomeOneTr` follows `SevenOddReach.Tr`, whose hypothesis `nl` (no `LastPhase`) is false here.  `homeOne_side` follows `SevenOddHeld.lead_see`, with `3/4` for `1/10`.  `HomeOneOff.start`, `HomeOneDead` and `homeOne_first` follow `homeLeft_start`, `LevDead` and `homeLeft_first`, which are for two followers of the last rank or for one that rises.

**A computation, not a proof.**  Before the proof 15837 random runs of (B) with `n = 33` were simulated exactly, only until the leader left the middle column: 2475 ended separated, in 13362 the leader left the column, and it never rose.  No theorem uses this.

Import closure: 187 modules of this library with this file (limit 195).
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

namespace SevenOddHomeOne

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out offs_mid foll_iff same_col)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd LastSig)
open SevenMixed (Turn Snd)
open SevenOddHeld (Fix Dn Brk Sd lead_see event)
open SevenOddShort (goal)
open SevenOddLarge (one_of Cl Sides)
open SevenOddLeftLast (Ev look_of persist)
open SevenOddStopped
open SevenOddTwoEleven
open SevenOddLevel
open SevenOddHomeLeft
open SevenOddHomecoming
open SevenOddAfterLast (Md)
open SevenOddWrongCalls (LastPhase Free Pend)

section look

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l a j g : Fin n} {ρ v M d : ℝ} {z : ℝ × ℝ}

/-- **The team**: `a` is the only follower of the last rank, and the leader has the last rank too. -/
structure HomeOneTeam (col : Fin n → Fin m) (l a : Fin n) : Prop where
  al : a ≠ l
  ra : rr col a = 2
  rl : rr col l = 2
  oth : ∀ j, j ≠ l → j ≠ a → rr col j = 1

theorem HomeOneTeam.one (T : HomeOneTeam col l a) (h1 : j ≠ l) (h2 : j ≠ a) : (rr col j : ℝ) = 1 := by rw [T.oth j h1 h2]; norm_num
theorem HomeOneTeam.a2 (T : HomeOneTeam col l a) : (rr col a : ℝ) = 2 := by rw [T.ra]; norm_num

/-- **The places while the leader is on the middle column**: `a` is next to the middle and low, but not on a row; the others are in the band. -/
structure HomeOnePlace (x : Fin n → ℝ × ℝ) (l a : Fin n) (ρ v : ℝ) : Prop where
  hv : ρ - 1 / 10 ≤ v ∧ v ≤ ρ - 1 / 12
  xl : (x l).2 ≤ ρ
  rest : ∀ j, j ≠ l → j ≠ a → ρ - 1 / 10 ≤ (x j).2 ∧ (x j).2 ≤ v
  near : |(x a).1| = 1
  ca : v - 5 / 2 < (x a).2 ∧ (x a).2 ≤ ρ - 5 / 6

/-- **Two followers of the first rank on different distances from the middle column**, not on the distance of `g`. -/
theorem homeOne_two (C : Fix col x y e l) (h9 : 9 ≤ n) (h1 : |(x a).1| = 1) (g : Fin n) :
    ∃ p p', (p ≠ l ∧ p ≠ a) ∧ (p' ≠ l ∧ p' ≠ a) ∧ |(x p).1| ≠ |(x p').1| ∧ |(x p).1| ≠ |(x g).1| ∧ |(x p').1| ≠ |(x g).1| := by
  have pick : ∀ d : ℕ, 2 ≤ d → 2 * d + 1 ≤ n → ∃ j, (j ≠ l ∧ j ≠ a) ∧ |(x j).1| = d := fun d d1 d2 => by
    obtain ⟨b, -, b1, -, -, b2, -⟩ := SevenOddFinal.at_col C (by omega : 1 ≤ d) d2
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast d1
    exact ⟨b, ⟨b1, fun h => by rw [h, h1] at b2; linarith⟩, b2⟩
  obtain ⟨p, p1, p2⟩ := pick 2 le_rfl (by omega)
  obtain ⟨q, q1, q2⟩ := pick 3 (by norm_num) (by omega)
  obtain ⟨s, s1, s2⟩ := pick 4 (by norm_num) (by omega)
  push_cast at p2 q2 s2
  by_cases hp : |(x p).1| = |(x g).1|
  · exact ⟨q, s, q1, s1, by rw [q2, s2]; norm_num, by rw [← hp, p2, q2]; norm_num, by rw [← hp, p2, s2]; norm_num⟩
  by_cases hq : |(x q).1| = |(x g).1|
  · exact ⟨p, s, p1, s1, by rw [p2, s2]; norm_num, hp, by rw [← hq, q2, s2]; norm_num⟩
  · exact ⟨p, q, p1, q1, by rw [p2, q2]; norm_num, hp, hq⟩

/-- **A pattern with the followers of the first rank but `g`**: one of them is exactly on its height, so this height is in the band. -/
theorem homeOne_exact {F : Fin n → Prop} (S : HomeOnePlace x l a ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (h9 : 9 ≤ n) (hF : ∀ j, j ≠ l → j ≠ a → j ≠ g → F j) (hP : Pat col x F M) :
    ∃ p, p ≠ l ∧ p ≠ a ∧ p ≠ g ∧ (x p).2 = M - 1 ∧ ρ - 1 / 10 ≤ M - 1 ∧ M - 1 ≤ v ∧ |(x p).1| ≠ |(x g).1| := by
  obtain ⟨p, p', hp, hp', h1, h2, h3⟩ := homeOne_two C h9 S.near g
  have pg : p ≠ g := fun h => h2 (by rw [h])
  have pg' : p' ≠ g := fun h => h3 (by rw [h])
  have key : (x p).2 = M - 1 ∨ (x p').2 = M - 1 := by
    by_contra hc
    push Not at hc
    refine h1 (hP.2 p p' (hF p hp.1 hp.2 pg) (hF p' hp'.1 hp'.2 pg') ?_ ?_)
    · rw [T.one hp.1 hp.2]; exact hc.1
    · rw [T.one hp'.1 hp'.2]; exact hc.2
  rcases key with h | h
  · have := S.rest p hp.1 hp.2; exact ⟨p, hp.1, hp.2, pg, h, by linarith, by linarith, h2⟩
  · have := S.rest p' hp'.1 hp'.2; exact ⟨p', hp'.1, hp'.2, pg', h, by linarith, by linarith, h3⟩

/-- **No good view**: `a` is above its row for every level at which the others are, and the leader is not `3/2` above the row. -/
theorem HomeOnePlace.bad (S : HomeOnePlace x l a ρ v) (T : HomeOneTeam col l a) {Ξ : ℝ} (h1 : j ≠ l) (h2 : j ≠ a) (hj : Gd col x Ξ j) (hΞ : Ξ < ρ + 1) : ¬ Gd col x Ξ a := fun ha => by
  obtain ⟨r1, r2⟩ := S.rest j h1 h2
  have := S.hv
  have hc := S.ca
  unfold Gd at hj ha
  rw [row_eq, T.one h1 h2] at hj
  rw [row_eq, T.a2] at ha
  rcases hj with h | h <;> rcases ha with h' | h' <;> linarith

/-- **`a` looks**, the leader on the middle column: it stays, or it gives a last signal; it rises only if the leader is on the height `M - 2`, and falls only if the leader is on the height `M - 1`. -/
theorem homeOne_look_a (S : HomeOnePlace x l a ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : 9 ≤ n) (hd : 0 < d) (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hT : Turn col x a d z) : z = x a ∨ ∃ M, Pat col x (fun j => j ≠ l ∧ j ≠ a) M ∧ (M - 9 / 4 ≤ (x a).2 ∧ (x a).2 ≤ M - 2) ∧ (M - 9 / 4 ≤ z.2 ∧ z.2 ≤ M - 2) ∧
      ((x a).2 < z.2 ∧ (x l).2 = M - 2 ∧ (z.2 = M - 2 ∨ (x a).2 + d ≤ z.2) ∨ z.2 < (x a).2 ∧ (x l).2 = M - 1 ∧ (z.2 = M - 9 / 4 ∨ z.2 ≤ (x a).2 - d)) := by
  by_cases hz : z = x a
  · exact .inl hz
  right
  have hv := S.hv
  have hca := S.ca
  have hxl := S.xl
  have hr1 : ∀ i, 1 ≤ rr col i := fun i => rk_pos (mem_palette col i)
  -- what the program does when `a` rises
  have both : ∀ M (k : ℕ), LastSig col x l a z M k → k = 2 → ρ - 1 / 10 ≤ M - 1 → ((x a).2 < z.2 → (x l).2 = M - 2) ∧ (z.2 < (x a).2 → (x l).2 = M - 1) := fun M k L hk hM1 => by
    obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hze, -⟩ := id hT
    have hA := SevenSpan.pts_iff hQ
    have hb0 : Base n 0 := C.hl.1
    have stay : t ≠ ((x a).1, 0) := fun h => hz (by rw [hze, h]; exact SevenSpan.way_self (x a) β)
    rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
    · exact absurd ht stay
    · exact absurd (C.inn T.al) hu
    · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
      exact absurd ⟨h + (x a).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
        ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
    rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
    swap
    · exact absurd (C.inn T.al) hu
    rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
    swap
    · exact absurd ht stay
    have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x a).1, (0 : ℝ)), c) Q) :=
      fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1)) (Finset.mem_insert_of_mem hq)
    have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
    unfold Three.FollowerStep at ht
    rw [hTq] at ht
    rcases ht with ⟨-, ⟨-, b, hb, l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, -, hfo, -⟩, -⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
    · exfalso
      obtain rfl := (base_odd C.ho).1 hb
      obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
      obtain rfl : j = l := SevenSpan.lead_one C.hn C.hc ⟨hb0, wide_of_near hnear⟩ C.hl
      exact (SevenSpanOdd.sig_facts C.ho (C.onc T.al) hfo k1 k2 Ξ).2.2.2.1 ((congrArg Prod.fst hsig).symm.trans h0)
    · exact absurd ht stay
    · exact absurd ht stay
    swap
    · exact absurd ht stay
    have hot : ∀ {j}, j ≠ a → (lower (x a).2 x j, col j) ∈ insert (((x a).1, (0 : ℝ)), c') Q := fun hj => Finset.mem_insert_of_mem (hQ.mem hj)
    have hpat := SevenSpanMid.pat_of C.ho (F := fun j => j ≠ l ∧ j ≠ a) (v := (x a).2) (fun j hj => hot hj.2) (fun j hj => C.fol hj.1) hR.1
    have eM : Ξ + (x a).2 - 1 / 2 = M := SevenSpanMid.pat_one C.ho C.hn C.hc C.hl T.al hpat L.pat
    have ez : z.2 = (x a).2 + β * t.2 := by rw [hze]; unfold partWay; simp only; ring
    -- the rank that `a` takes for its own
    have own1 := (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) (C.fol T.al)).1
    have eo : off (palette col) Ξ (((x a).1, (0 : ℝ)), c') = -(row Ξ (rk (palette col) c')) := by unfold off; simp only; ring
    rw [eo, abs_neg] at own1
    have hown := abs_le.1 own1
    have er : row Ξ (rk (palette col) c') = M - (rk (palette col) c' : ℕ) - (x a).2 := by rw [← eM]; unfold row; ring
    have hk' : rk (palette col) c' = 2 := by
      have o := L.own
      rw [hk] at o; push_cast at o
      rw [er] at hown
      refine SevenSpanMid.nat_near ?_ ?_ <;> push_cast <;> linarith
    have ecl : c' = col l := rk_inj hc' (mem_palette col l) (hk'.trans T.rl.symm)
    rw [hk'] at er
    push_cast at er
    have low : ¬ LowerOff n (palette col) (insert (((x a).1, (0 : ℝ)), c') Q) Ξ c' := by
      rintro ⟨b, hb, q, hq, hn', hlt', -⟩
      obtain rfl := (base_odd C.ho).1 hb
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact lt_irrefl _ hlt'
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        obtain rfl : j = l := SevenSpan.lead_one C.hn C.hc ⟨hb0, wide_of_near hn'⟩ C.hl
        rw [ecl] at hlt'; exact lt_irrefl _ hlt'
    have oa := L.own
    rw [hk] at oa; push_cast at oa
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    swap
    · -- the leader is in place
      have setl : Three.Settled n (palette col) (insert (((x a).1, (0 : ℝ)), c') Q) Ξ c' := by
        rcases hRep with ⟨h, -⟩ | ⟨-, ⟨hN, ⟨hSt, -⟩ | ⟨-, ht⟩⟩ | ⟨hN, ht⟩⟩
        · exact absurd C.ho h.1
        · exact hSt
        · exact absurd ht stay
        · exfalso
          rw [ez, ht, hk', er] at hlt
          have := mul_nonneg b0 (by linarith : 0 ≤ M - 2 - (x a).2)
          simp only at hlt
          linarith
      have hnl : Near (lower (x a).2 x l, col l).1.1 0 := by show |(x l).1 - 0| < 1 / 3; rw [h0]; norm_num
      rcases (setl.1 0 hb0 _ (hot (j := l) T.al.symm) hnl).2 with h | ⟨k₀, a1, a2, a3⟩
      · have h : (x l).2 - (x a).2 = Ξ := h
        linarith
      · have h : (x l).2 - (x a).2 = row Ξ k₀ := a3
        have er' : row Ξ k₀ = M - k₀ - (x a).2 := by rw [← eM]; unfold row; ring
        rw [c2] at a2
        have : k₀ = 1 ∨ k₀ = 2 := by omega
        rcases this with rfl | rfl
        · rw [er'] at h; push_cast at h; linarith
        · exfalso
          rw [er'] at h; push_cast at h
          rcases (L.down hlt).2.2.2 with h' | ⟨k₁, b1', b2', b3'⟩
          · linarith
          · have : (k₁ : ℝ) = (2 : ℕ) := by push_cast; linarith
            exact b2' (hk ▸ Nat.cast_injective this)
    by_contra hne
    have need : ∃ b, Needs n (palette col) (insert (((x a).1, (0 : ℝ)), c') Q) Ξ (x a).1 c' b := by
      refine ⟨0, hb0, fun q hq hf _ => ?_, _, hot (j := l) T.al.symm, h0, ecl.symm, fun h => hne ?_⟩
      · show |(x a).1 - 0| ≤ |q.1.1 - 0|
        rw [sub_zero, sub_zero]
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact le_rfl
        · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
          have hj : j ≠ l := fun h => by
            rw [h] at hf
            exact hf 0 hb0 (by show |(x l).1 - 0| < 1 / 3; rw [h0]; norm_num)
          show |(x a).1| ≤ |(x j).1|
          rw [S.near]; exact one_of C hj
      · have h : (x l).2 - (x a).2 = row Ξ (rk (palette col) c') := h
        rw [hk', er] at h; linarith
    rcases hRep with ⟨h, -⟩ | ⟨-, ⟨hN, ⟨hSt, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨-, ht⟩⟩ | ⟨hN, ht⟩⟩
    · exact absurd C.ho h.1
    · rw [ez, ht, hk', er] at hlt
      have := mul_nonneg b0 (by linarith : 0 ≤ -(M - 2 - (x a).2 - 1 / 4))
      simp only at hlt
      linarith
    · obtain ⟨⟨b, hN⟩, -⟩ := hN
      exact hno ⟨b, hN, by rw [(base_odd C.ho).1 hN.1]; exact SevenSpanOdd.own_mid _⟩
    · exact stay ht
    · exact hN ⟨need, low⟩
  rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 T.al hW (look_of hT) with h | ⟨M, k, L⟩
  · exact absurd h hz
  obtain ⟨p, p1, p2, -, p4, p5, p6, -⟩ := homeOne_exact (g := a) S T C h9 (fun j j1 j2 _ => ⟨j1, j2⟩) L.pat
  have hk : k = 2 := by
    have h1 := L.k1
    have h2 := L.k2
    rw [c2] at h2
    have : k = 1 ∨ k = 2 := by omega
    refine this.resolve_left fun h => ?_
    have := L.own.1
    rw [h] at this; push_cast at this
    linarith
  have o := L.own
  have w := L.new
  rw [hk] at o w; push_cast at o w
  have hne : z.2 ≠ (x a).2 := fun h => hz (Prod.ext L.side h)
  have far : z.2 = M - 2 ∨ z.2 = M - 9 / 4 ∨ d ^ 2 ≤ (z.2 - (x a).2) ^ 2 := by
    rcases goal C T.al hW hT hz with ⟨-, M', k', k1, k2, hP, o', -, h⟩ | ⟨h, -⟩
    · have eM : M' = M := SevenSpanMid.pat_one C.ho C.hn C.hc C.hl T.al hP L.pat
      rw [eM] at o' h
      have hk' : k' = 2 := SevenSpanMid.nat_near (by push_cast; linarith) (by push_cast; linarith)
      rw [hk'] at h; push_cast at h
      exact h.imp_right (Or.imp_left fun h => by linarith)
    · exact absurd h0 h
  refine ⟨M, L.pat, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · right
    refine ⟨hlt, ?_, ?_⟩
    · exact (both M k L hk p5).2 hlt
    · rcases far with h | h | h
      · linarith
      · exact .inl h
      · exact .inr (SevenOddReach.lower hd hlt h)
  · left
    refine ⟨hlt, (both M k L hk p5).1 hlt, ?_⟩
    rcases far with h | h | h
    · exact .inl h
    · linarith
    · right
      have := SevenOddReach.lower hd hlt (by nlinarith [h] : d ^ 2 ≤ ((x a).2 - z.2) ^ 2)
      linarith
/-- **A follower of the first rank looks**, the leader on the middle column: it stays, or it rises to a height at which another one is; all others that are not on this height are on its own distance. -/
theorem homeOne_look_o (S : HomeOnePlace x l a ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : 9 ≤ n) (hd : 0 < d) (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (h1 : g ≠ l) (h2 : g ≠ a) (hT : Turn col x g d z) : z = x g ∨ ∃ M, Pat col x (fun j => j ≠ l ∧ j ≠ g) M ∧ (x g).2 < z.2 ∧ z.2 ≤ M - 1 ∧ M - 1 ≤ v ∧ (∃ p, p ≠ l ∧ p ≠ a ∧ p ≠ g ∧ (x p).2 = M - 1) ∧
      (∀ j, j ≠ l → j ≠ a → (x j).2 ≠ M - 1 → |(x j).1| = |(x g).1|) ∧ (z.2 = M - 1 ∨ (x g).2 + d ≤ z.2) := by
  by_cases hz : z = x g
  · exact .inl hz
  right
  have hv := S.hv
  obtain ⟨r1, r2⟩ := S.rest g h1 h2
  rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 h1 hW (look_of hT) with h | ⟨M, k, L⟩
  · exact absurd h hz
  obtain ⟨p, p1, p2, p3, p4, p5, p6, -⟩ := homeOne_exact (g := g) S T C h9 (fun j j1 _ j3 => ⟨j1, j3⟩) L.pat
  have hk : k = 1 := by
    have h1 := L.k1
    have h2 := L.k2
    rw [c2] at h2
    have : k = 1 ∨ k = 2 := by omega
    refine this.resolve_right fun h => ?_
    have := L.own.2
    rw [h] at this; push_cast at this
    linarith
  have o := L.own
  have w := L.new
  rw [hk] at o w; push_cast at o w
  have hne : z.2 ≠ (x g).2 := fun h => hz (Prod.ext L.side h)
  have hlt : (x g).2 < z.2 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (Ne.symm hne)
    have := (L.down h).1
    rw [hk, T.rl] at this; omega
  refine ⟨M, L.pat, hlt, w.2, p6, ⟨p, p1, p2, p3, p4⟩, fun j j1 j2 j3 => ?_, ?_⟩
  · by_cases hj : j = g
    · rw [hj]
    · refine L.pair (by rw [hk]; push_cast; linarith) j j1 hj ?_
      rw [T.one j1 j2]; exact j3
  · rcases goal C h1 hW hT hz with ⟨-, M', k', k1, k2, hP, o', -, h⟩ | ⟨h, -⟩
    · have eM : M' = M := SevenSpanMid.pat_one C.ho C.hn C.hc C.hl h1 hP L.pat
      rw [eM] at o' h
      have hk' : k' = 1 := SevenSpanMid.nat_near (by push_cast; linarith) (by push_cast; linarith)
      rw [hk'] at h; push_cast at h
      rcases h with h | h | h
      · exact .inl h
      · linarith
      · right
        have := SevenOddReach.lower hd hlt (by nlinarith [h] : d ^ 2 ≤ ((x g).2 - z.2) ^ 2)
        linarith
    · exact absurd h0 h

open MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Service in
/-- **The leader looks on the middle column**: it stays; or it is called and goes down to `M - 2`; or it breaks, straight down to `6` under `a`, or sideways at its height, and then `a` is more than `3/4` lower or at least `6` higher. -/
theorem homeOne_look_l (S : HomeOnePlace x l a ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : 9 ≤ n) (hd : 0 < d) (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hT : Turn col x l d z) : z = x l ∨
      (z.1 = 0 ∧ z.2 < (x l).2 ∧ ∃ M, Pat col x (fun j => j ≠ l) M ∧ M - 2 ≤ z.2 ∧ (z.2 = M - 2 ∨ z.2 ≤ (x l).2 - d)) ∨
      (z.1 = 0 ∧ z.2 < (x l).2 ∧ (x a).2 - 6 ≤ z.2 ∧ (z.2 = (x a).2 - 6 ∨ z.2 ≤ (x l).2 - d)) ∨
      (z.2 = (x l).2 ∧ ((x a).2 < (x l).2 - 3 / 4 ∨ (|z.1| ≤ 2 / 5 ∧ (x l).2 + 6 ≤ (x a).2))) := by
  by_cases hzl : z = x l
  · exact .inl hzl
  right
  have hl := C.hl
  have hv := S.hv
  have hca := S.ca
  have hxl := S.xl
  have hb0 : Base n 0 := hl.1
  have hH : ∀ H, ¬ SevenOver.HomeX x H := fun H ⟨_, _, b, l', hb, h⟩ => by
    obtain ⟨rfl, rfl⟩ := C.ld hb
    exact h h0
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hfar⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (C.inn hj b hb)
  have e1 : z.1 = β * t.1 := by rw [hz]; unfold partWay; simp only; rw [h0]; ring
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  have pos : 0 < β := by
    refine lt_of_le_of_ne b0 fun h => hzl ?_
    rw [hz, ← h]; unfold partWay; simp
  have nst : t ≠ ((x l).1, 0) := fun h => hzl (by rw [hz, h]; exact SevenSpan.way_self (x l) β)
  -- straight down: all the way, or by `d`
  have straight : t.1 = 0 → t.2 < 0 → z.1 = 0 ∧ z.2 < (x l).2 ∧ (x l).2 + t.2 ≤ z.2 ∧ (z.2 = (x l).2 + t.2 ∨ z.2 ≤ (x l).2 - d) := fun t1 t2 => by
    have hneg := mul_neg_of_pos_of_neg pos t2
    have z1 : z.1 = 0 := by rw [e1, t1, mul_zero]
    refine ⟨z1, by linarith, by rw [e2]; nlinarith, ?_⟩
    rcases hfar with h | h
    · left; rw [e2, h]; ring
    · right
      unfold sqDist at h
      rw [z1, h0] at h
      exact SevenOddReach.lower hd (by linarith) (by nlinarith [h])
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ((SevenOver.homeAt_iff hA).1 hH') (hH _)
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd C.ho).1 hb'
  rcases hs with ⟨⟨c, hcK, hS⟩, hT⟩ | ⟨-, w, hBot, hB⟩
  · left
    have hO : ¬ Outside 0 (x l).1 := by unfold Outside; rw [ite_eq_left rfl, h0, abs_zero]; norm_num
    obtain ⟨-, Ξ₀, hS⟩ := hS
    -- the levels under which all are good are not possible
    have nog : ∀ Ξ, (∀ j, j ≠ l → Gd col x Ξ j) → Ξ ≤ (x l).2 → False := fun Ξ hG hΞ => by
      obtain ⟨p, -, hp, -⟩ := homeOne_two C h9 S.near a
      exact S.bad T hp.1 hp.2 (hG p hp.1) (by linarith) (hG a T.al)
    have hF : InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ₀ := by
      refine hS.resolve_left fun hSv => ?_
      obtain ⟨-, hg, hrch⟩ := hSv
      have hgood : ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ₀ q := fun q hq hf => (hg q (Finset.mem_insert_of_mem hq) hf).resolve_right (by
        rintro ⟨b, hb, -, -, q', hq', hw, e'⟩
        obtain rfl := (base_odd C.ho).1 hb
        obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        rcases Finset.mem_insert.1 hq' with rfl | hq'
        · exact (SevenSpanOdd.sig_facts C.ho (C.onc hj) (C.fol hj) (rk_pos (mem_palette col j)) (rk_le _ _) Ξ₀).2.2.2.1 ((congrArg Prod.fst e').symm.trans h0)
        · obtain ⟨g, hg, rfl⟩ := (hQ q').1 hq'
          exact C.inn hg 0 hb0 hw)
      have hl0 := hrch 0 hb0 _ (Finset.mem_insert_self _ _) hl.2
      have h00 : Ξ₀ = 0 := by
        rcases hl0 with h | ⟨q, hq, hf, -, ⟨s, -, -, s1, s2⟩, -⟩
        · exact (congrArg Prod.snd h).symm
        · have hq' : q ∈ Q := (Finset.mem_insert.1 hq).resolve_left fun h => by
            rw [h] at hf; exact hf 0 hb0 (by show |(x l).1 - 0| < 1 / 3; rw [h0]; norm_num)
          obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq'
          have c := (SevenSpanOdd.sig_facts C.ho (C.onc hj) (C.fol hj) (rk_pos (mem_palette col j)) (rk_le _ _) Ξ₀).2.2.2.1
          have s1 : (x l).1 - 0 = s * ((sigOf n (palette col) 0 Ξ₀ (lower (x l).2 x j, col j)).1 - 0) := s1
          rw [h0, sub_zero, sub_zero] at s1
          have hs0 : s = 0 := (mul_eq_zero.1 s1.symm).resolve_right c
          rw [hs0, zero_mul] at s2
          have s2 : (0 : ℝ) - Ξ₀ = 0 := s2
          linarith
      refine nog (Ξ₀ + (x l).2) (fun j hj => SevenSpanMid.gd_of (hgood _ (hQ.mem hj) (C.fol hj))) (by rw [h00]; linarith)
    have hgood : ∃ Ξ, InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ ∨ ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q := ⟨Ξ₀, .inl hF⟩
    rcases SevenSpanMid.sound_step C.ho C.hn C.hc hl hQ hO hgood hT with ht | ⟨Ξ, hP, ht⟩ | ⟨Ξ, hSv, -⟩
    · exact absurd ht nst
    swap
    · exfalso
      obtain ⟨s1, j, hj, s2⟩ := SevenSpanMid.serves C.ho C.hn C.hc hl hQ hSv
      obtain ⟨p, -, hp, -⟩ := homeOne_two C h9 S.near a
      by_cases hΞ : Ξ + (x l).2 < ρ + 1
      · exact S.bad T hp.1 hp.2 (s1 p hp.1) hΞ (s1 a T.al)
      · refine s2 ((s1 j hj).resolve_left fun h => ?_)
        by_cases hja : j = a
        · rw [hja] at h; linarith
        · linarith [(S.rest j hj hja).2]
    have hpat := SevenSpanMid.pat_of C.ho (F := fun j => j ≠ l) (v := (x l).2) (fun j hj => hQ.mem hj) (fun j hj => C.fol hj) hP
    obtain ⟨M, hM⟩ : ∃ M, M = Ξ + (x l).2 - 1 / 2 := ⟨_, rfl⟩
    rw [← hM] at hpat
    obtain ⟨p, p1, p2, -, p4, p5, p6, -⟩ := homeOne_exact (g := a) S T C h9 (fun j j1 _ _ => j1) hpat
    obtain ⟨p', q1, q2, -, q4, -, -, q7⟩ := homeOne_exact (g := p) S T C h9 (fun j j1 _ _ => j1) hpat
    have eo : ∀ Ξ' j, off (palette col) Ξ' (lower (x l).2 x j, col j) = (x j).2 - (x l).2 - Ξ' + rr col j + 1 / 2 := fun Ξ' j => by
      show (x j).2 - (x l).2 - row Ξ' (rr col j) = _; unfold row; ring
    have eΞ : Ξ₀ = Ξ := by
      by_contra hne
      have clo : ∀ j, j ≠ l → j ≠ a → (x j).2 = M - 1 → Closest n (insert (((x l).1, (0 : ℝ)), c) Q) (lower (x l).2 x j, col j) 0 := fun j j1 j2 j3 => by
        have h := (hF.1 _ (Finset.mem_insert_of_mem (hQ.mem j1)) (C.fol j1)).2 (by
          rw [eo, T.one j1 j2, j3, hM]; intro h; exact hne (by linarith))
        obtain ⟨b, q, -, -, -, hb, hcl, -⟩ := h.2.1
        obtain rfl := (base_odd C.ho).1 hb
        exact hcl
      have ec : col p = col p' := SevenSpanMid.rr_col ((T.oth p p1 p2).trans (T.oth p' q1 q2).symm)
      have a1 := clo p p1 p2 p4 _ (Finset.mem_insert_of_mem (hQ.mem q1)) (C.fol q1) ec.symm
      have a2 := clo p' q1 q2 q4 _ (Finset.mem_insert_of_mem (hQ.mem p1)) (C.fol p1) ec
      have a1 : |(x p).1 - 0| ≤ |(x p').1 - 0| := a1
      have a2 : |(x p').1 - 0| ≤ |(x p).1 - 0| := a2
      rw [sub_zero, sub_zero] at a1 a2
      exact q7 (le_antisymm a2 a1)
    rw [eΞ] at hF
    have er : ∀ k : ℕ, row Ξ k = M - k - (x l).2 := fun k => by rw [hM]; unfold row; ring
    -- only `a` can call
    have call : ∀ k, Called n (palette col) Q 0 Ξ k → k = 2 := by
      rintro k ⟨q, hq, hf, rfl, h⟩
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      by_cases hja : j = a
      · rw [hja]; exact T.ra
      · exfalso
        have h := (h.resolve_right fun h => h.1 (SevenSpanOdd.own_mid _)).2
        rw [eo, T.one hj hja] at h
        have := (S.rest j hj hja).1
        linarith
    have r12 : ∀ c' ∈ palette col, 1 ≤ rk (palette col) c' ∧ rk (palette col) c' ≤ 2 := fun c' hc' => ⟨rk_pos hc', c2 ▸ rk_le _ _⟩
    have place : M - 2 ≤ (x l).2 ∧ (0 = Ξ ∨ (∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ 0 = row Ξ k) ∨ ∃! k, Called n (palette col) Q 0 Ξ k) := by
      have hr := r12 c hcK
      have hr1 : (1 : ℝ) ≤ rk (palette col) c := by exact_mod_cast hr.1
      have hr2 : (rk (palette col) c : ℝ) ≤ 2 := by exact_mod_cast hr.2
      have at0 : (0 : ℝ) = Ξ → M - 2 ≤ (x l).2 := fun h => by rw [hM, ← h]; linarith
      rcases hF.2 0 hb0 _ (Finset.mem_insert_self _ _) hl.2 with ⟨-, -, h⟩ | h | ⟨-, h, -, q, hq, hf, hqc, hcall, hq4⟩ | ⟨-, h | ⟨h, -⟩⟩
      · have h : (0 : ℝ) = row Ξ (rk (palette col) c) := h
        refine ⟨?_, .inr (.inl ⟨_, hr.1, by rw [c2]; exact hr.2, h⟩)⟩
        rw [er] at h; linarith
      · have h : (0 : ℝ) = Ξ := congrArg Prod.snd h
        exact ⟨at0 h, .inl h⟩
      · have h : row Ξ (rk (palette col) c) ≤ 0 := h
        refine ⟨by rw [er] at h; linarith, .inr (.inr ?_)⟩
        have hq' : q ∈ Q := (Finset.mem_insert.1 hq).resolve_left fun h => by
          rw [h] at hf; exact hf 0 hb0 (by show |(x l).1 - 0| < 1 / 3; rw [h0]; norm_num)
        have hC : Called n (palette col) Q 0 Ξ (rk (palette col) q.2) := by
          refine ⟨q, hq', hf, rfl, ?_⟩
          rcases hcall.2.2 with ⟨h1, h2⟩ | ⟨-, h2⟩
          · left; refine ⟨h2, ?_⟩
            rw [abs_of_neg h1] at hq4; linarith
          · exact absurd (SevenSpanOdd.own_mid _) h2
        exact ⟨_, hC, fun k hk => (call k hk).trans (call _ hC).symm⟩
      · have h : (0 : ℝ) = Ξ := by
          rcases h with h | ⟨q, hq, hf, -, ⟨s, -, -, s1, s2⟩, -⟩
          · exact congrArg Prod.snd h
          · have hq' : q ∈ Q := (Finset.mem_insert.1 hq).resolve_left fun h => by
              rw [h] at hf; exact hf 0 hb0 (by show |(x l).1 - 0| < 1 / 3; rw [h0]; norm_num)
            obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq'
            have c := (SevenSpanOdd.sig_facts C.ho (C.onc hj) (C.fol hj) (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1
            have s1 : (x l).1 - 0 = s * ((sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).1 - 0) := s1
            rw [h0, sub_zero, sub_zero] at s1
            have hs0 : s = 0 := (mul_eq_zero.1 s1.symm).resolve_right c
            rw [hs0, zero_mul] at s2
            have s2 : (0 : ℝ) - Ξ = 0 := s2
            linarith
        exact ⟨at0 h, .inl h⟩
      · exfalso
        have hcc : rk (palette col) c = 1 ∨ rk (palette col) c = 2 := by omega
        rcases hcc with h' | h'
        · exact h _ (Finset.mem_insert_of_mem (hQ.mem p1)) (C.fol p1) (rk_inj (mem_palette col p) hcK ((T.oth p p1 p2).trans h'.symm))
        · exact h _ (Finset.mem_insert_of_mem (hQ.mem T.al)) (C.fol T.al) (rk_inj (mem_palette col a) hcK (T.ra.trans h'.symm))
    rcases ht with ⟨h | ⟨b, hb, hne, -⟩, -⟩ | ⟨-, ⟨-, k, hk, ht⟩ | ⟨hno, ⟨⟨h1, h2⟩, -⟩ | ⟨-, ht⟩⟩⟩
    · exact absurd h0 h
    · exact absurd ((base_odd C.ho).1 hb) hne
    · rw [call k hk, er] at ht
      push_cast at ht
      have t1 : t.1 = 0 := by rw [ht]
      have t2 : t.2 = M - 2 - (x l).2 := by rw [ht]
      have t3 : t.2 < 0 := lt_of_le_of_ne (by linarith [place.1]) fun h => nst (Prod.ext (t1.trans h0.symm) h)
      obtain ⟨g1, g2, g3, g4⟩ := straight t1 t3
      rw [t2] at g3 g4
      exact ⟨g1, g2, M, hpat, by linarith, g4.imp_left fun h => by linarith⟩
    · exfalso
      rcases place.2 with h | ⟨k, k1, k2, h⟩ | h
      · exact h1 h
      · exact h2 k k1 k2 h
      · exact hno h
    · exact absurd ht nst
  · right
    rw [hTq] at hBot
    have hw : w = (x a).2 - (x l).2 := by
      obtain ⟨⟨q, hq, -, hqw⟩, hlow⟩ := hBot
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      have hqw : (x j).2 - (x l).2 = w := hqw
      have h1 : w ≤ (x a).2 - (x l).2 := hlow _ (hQ.mem T.al) (C.fol T.al)
      by_cases hja : j = a
      · rw [← hqw, hja]
      · linarith [(S.rest j hj hja).1]
    have hs1 : outward σ 0 (x l).1 = σ := by unfold outward; rw [ite_eq_left rfl, ite_eq_left h0]
    have ha : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    unfold BreakAt at hB
    rw [offs_mid, h0, abs_zero, c2] at hB
    rw [h0] at hs1
    rw [hs1] at hB
    push_cast at hB
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h6, ht⟩ | ⟨h6, ⟨h4, ht⟩ | ⟨h4, ht⟩⟩⟩
    · norm_num at h
    · right
      refine ⟨by rw [e2, ht]; ring, .inr ⟨?_, by linarith⟩⟩
      rw [e1, ht]
      show |β * (0 + σ * (2 / 5))| ≤ 2 / 5
      rw [zero_add, abs_mul, abs_mul, ha, abs_of_nonneg b0]
      norm_num
      linarith
    · right
      exact ⟨by rw [e2, ht]; ring, .inl (by linarith [h4.2])⟩
    · left
      have t1 : t.1 = 0 := by rw [ht]
      have t2 : t.2 = w - 6 := by rw [ht]; simp only; ring
      obtain ⟨g1, g2, g3, g4⟩ := straight t1 (by rw [t2]; linarith [not_le.1 h6])
      rw [t2, hw] at g3 g4
      exact ⟨g1, g2, by linarith, g4.imp_left fun h => by linarith⟩
end look

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l a j g : Fin n} {ρ v M d : ℝ} {z : ℝ × ℝ}

/-- **The state while the leader is on the middle column.**  `bk`: a target off the column is at the height of the leader, and `a` is more than `3/4` lower or the leader is deep.  `ris`: while `a` rises the leader is at most `1/4` above it.
`pr`: of two rising followers on different distances from the middle one is already as high as the other will be. -/
structure HomeOneMid (x y : Fin n → ℝ × ℝ) (l a : Fin n) (ρ v : ℝ) : Prop where
  pl : HomeOnePlace x l a ρ v
  mid : (x l).1 = 0
  yl : (y l).2 ≤ (x l).2
  deep : ρ - 43 / 5 ≤ (y l).2
  bk : |(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ (((x a).2 < (x l).2 - 3 / 4 ∧ (y a).2 < (x l).2 - 3 / 4) ∨ ((x l).2 ≤ ρ - 6 ∧ |(y l).1| ≤ 2 / 5)))
  rest : ∀ j, j ≠ l → j ≠ a → ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ v
  ca : v - 5 / 2 < (y a).2 ∧ (y a).2 ≤ ρ - 5 / 6
  ris : (x a).2 < (y a).2 → (x l).2 ≤ (x a).2 + 1 / 4
  pr : ∀ j g, j ≠ l → j ≠ a → g ≠ l → g ≠ a → (x j).2 < (y j).2 → (x g).2 < (y g).2 → |(x j).1| = |(x g).1| ∨ (y j).2 ≤ (x g).2 ∨ (y g).2 ≤ (x j).2

open MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Service in
/-- **A break of a leader that is less than `2/5` out**: it stays less than `2/5` out, or it goes sideways at its height, and then a follower is more than `3/4` lower, or all are at least `6` higher and it goes to `2/5`.
(`SevenOddHeld.Brk` has `1/10` in the place of `3/4`.) -/
theorem homeOne_side (C : Fix col x y e l) (c2 : (palette col).card = 2) (hlt : |(x l).1| < 2 / 5) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hH : ∀ H, ¬ SevenOver.HomeX x H) (hT : Turn col x l d z) :
    |z.1| < 2 / 5 ∨ (z.2 = (x l).2 ∧ ((∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 3 / 4) ∨ ((∀ j, j ≠ l → (x l).2 + 6 ≤ (x j).2) ∧ |z.1| ≤ 2 / 5))) ∨ (Snd col x l ∧ (z = x l ∨ ∀ Ξ, SevenSpanOdd.Srv col x l Ξ → ∀ j, j ≠ l → Gd col x Ξ j)) := by
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (C.inn hj b hb)
  have e1 : z.1 = (x l).1 + β * (t.1 - (x l).1) := by rw [hz]; rfl
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ((SevenOver.homeAt_iff hA).1 hH') (hH _)
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd C.ho).1 hb'
  rcases hs with ⟨⟨c, hcK, hS'⟩, hT0⟩ | ⟨-, w, hBot, hB⟩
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
    refine ⟨hSnd, ?_⟩
    by_cases hz0 : z = x l
    · exact .inl hz0
    right
    rintro Ξ ⟨-, -, -, -, hfs⟩ j hj
    rcases hfs j hj with h | h | ⟨d1, d2, d3⟩
    · exact .inl h
    · exact .inr h
    exfalso
    have rj := rk_pos (mem_palette col j)
    have hLive : Two.Live n (palette col) Q 0 ((x l).1, 0) (Ξ - (x l).2) := by
      refine ⟨_, hQ.mem hj, rk (palette col) (col j), ⟨?_, rj, rk_le _ _, SevenSpanOdd.own_mid _, (C.inn hj).foll, fun q hq _ _ hne => ?_⟩, ?_, ?_⟩
      · have := SevenSpanOdd.sig_up (n := n) (palette col).card (Ξ - (x l).2) (x j).1 (x l).2 (rk (palette col) (col j))
        rw [sub_add_cancel] at this
        have d3 : x l = sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) (col j)) := d3
        rw [this] at d3
        refine Prod.ext (congrArg Prod.fst d3 :) ?_
        have := congrArg Prod.snd d3
        simp only at this
        show (0 : ℝ) = (sig n (palette col).card 0 (Ξ - (x l).2) (x j).1 (rk (palette col) (col j))).2
        linarith
      · obtain ⟨g, hg, rfl⟩ := (hQ q).1 hq
        rcases hfs g hg with h | h | ⟨-, -, h⟩
        · exact SevenSpanMid.of_gd (.inl h)
        · exact SevenSpanMid.of_gd (.inr h)
        · exfalso
          refine hne ?_
          have := (SevenSpanOdd.sig_dec C.ho (SevenSpanOdd.on_col C.hc (C.inn hg)) (C.inn hg).foll (SevenSpanOdd.on_col C.hc (C.inn hj)) (C.inn hj).foll
            (rk_pos (mem_palette col g)) (rk_le _ _) rj (rk_le _ _) (h.symm.trans d3)).1
          rw [same_col C.hc (C.inn hg) (C.inn hj) this]
      · show row _ _ < (x j).2 - (x l).2
        rw [row_eq] at d1; unfold row; linarith
      · show (x j).2 - (x l).2 ≤ _; linarith
    unfold Three.LeaderStep at hT0
    rw [hTq] at hT0
    rcases hT0 with ⟨-, ht⟩ | ⟨hno, -⟩
    · exact hz0 (by rw [hz, ht]; exact SevenSpan.way_self (x l) β)
    · exact hno ⟨_, hLive⟩
  rw [hTq] at hBot
  obtain ⟨⟨q, hq, -, hqw⟩, hlow⟩ := hBot
  obtain ⟨j₀, hj₀, rfl⟩ := (hQ q).1 hq
  have hqw : (x j₀).2 - (x l).2 = w := hqw
  have low : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hlow _ (hQ.mem hj) (C.fol hj)
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s, s = outward σ 0 (x l).1 ∧ (s = 1 ∨ s = -1) ∧ (x l).1 * s = |(x l).1| := by
    refine ⟨_, rfl, ?_⟩
    unfold outward
    rw [ite_eq_left rfl]
    by_cases h : (x l).1 = 0
    · rw [ite_eq_left h, h, zero_mul, abs_zero]; exact ⟨hσ, rfl⟩
    · rw [ite_eq_right h]
      rcases lt_or_gt_of_ne h with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; exact ⟨.inr rfl, by ring⟩
      · rw [Real.sign_of_pos h, abs_of_pos h]; exact ⟨.inl rfl, by ring⟩
  unfold BreakAt at hB
  rw [offs_mid, c2, ← hs] at hB
  push_cast at hB
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h6, ht⟩ | ⟨-, ⟨h4, ht⟩ | ⟨-, ht⟩⟩⟩
  · exact absurd h hlt.ne
  · right; left
    refine ⟨by rw [e2, ht]; ring, .inr ⟨fun j hj => by linarith [low j hj], ?_⟩⟩
    rw [e1, ht]
    show |(x l).1 + β * (0 + s * (2 / 5) - (x l).1)| ≤ 2 / 5
    rw [zero_add, SevenOddHeld.side_abs hs1 hs2 (by norm_num) b0 b1]
    nlinarith
  · exact .inr (.inl ⟨by rw [e2, ht]; ring, .inl ⟨j₀, hj₀, by linarith [h4.2]⟩⟩)
  · left
    rw [e1, ht]
    simpa using hlt

/-- A move does not take a robot past its target. -/
theorem homeOne_way (h : Mv x y x') (j : Fin n) : ((x j).2 ≤ (y j).2 → (x j).2 ≤ (x' j).2 ∧ (x' j).2 ≤ (y j).2) ∧ ((y j).2 ≤ (x j).2 → (y j).2 ≤ (x' j).2 ∧ (x' j).2 ≤ (x j).2) :=
  ⟨fun hj => ⟨h.ge le_rfl hj, h.le hj le_rfl⟩, fun hj => ⟨h.ge hj le_rfl, h.le le_rfl hj⟩⟩

/-- A robot that still rises after a move has risen before, and was not higher. -/
theorem homeOne_rise (h : Mv x y x') (hj : (x' j).2 < (y j).2) : (x j).2 < (y j).2 ∧ (x j).2 ≤ (x' j).2 := by
  have h1 : (x j).2 < (y j).2 := not_le.1 fun h' => absurd ((homeOne_way h j).2 h').1 (not_le.2 hj)
  exact ⟨h1, ((homeOne_way h j).1 h1.le).1⟩

/-- **Rising followers after a move.** -/
theorem homeOne_pr {A : Fin n → Prop} (h : Mv x y x') (h1 : ∀ j, A j → (x' j).1 = (x j).1) (pr : ∀ j g, A j → A g → (x j).2 < (y j).2 → (x g).2 < (y g).2 → |(x j).1| = |(x g).1| ∨ (y j).2 ≤ (x g).2 ∨ (y g).2 ≤ (x j).2) :
    ∀ j g, A j → A g → (x' j).2 < (y j).2 → (x' g).2 < (y g).2 → |(x' j).1| = |(x' g).1| ∨ (y j).2 ≤ (x' g).2 ∨ (y g).2 ≤ (x' j).2 := fun j g hj hg r1 r2 => by
  obtain ⟨s1, s2⟩ := homeOne_rise h r1
  obtain ⟨t1, t2⟩ := homeOne_rise h r2
  rw [h1 j hj, h1 g hg]
  exact (pr j g hj hg s1 t1).imp_right (Or.imp (fun h => h.trans t2) fun h => h.trans s2)

theorem HomeOnePlace.move (S : HomeOnePlace x l a ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (C' : Fix col x' y e l) (h : Mv x y x') (xl : (y l).2 ≤ ρ) (rest : ∀ j, j ≠ l → j ≠ a → ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ v)
    (ca : v - 5 / 2 < (y a).2 ∧ (y a).2 ≤ ρ - 5 / 6) : HomeOnePlace x' l a ρ v := by
  refine ⟨S.hv, h.le S.xl xl, fun j h1 h2 => ⟨h.ge (S.rest j h1 h2).1 (rest j h1 h2).1, h.le (S.rest j h1 h2).2 (rest j h1 h2).2⟩, by rw [C.same C' T.al]; exact S.near, ?_, h.le S.ca.2 ca.2⟩
  have := h.ge (j := a) (min_le_left (x a).2 (y a).2) (min_le_right _ _)
  exact (lt_min S.ca.1 ca.1).trans_le this

namespace HomeOneMid

/-- **A move keeps the state as long as the leader stays on the middle column.** -/
theorem move (S : HomeOneMid x y l a ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (C' : Fix col x' y e l) (h : Mv x y x') (h0 : (x' l).1 = 0) : HomeOneMid x' y l a ρ v := by
  have wl := (homeOne_way h l).2 S.yl
  refine ⟨S.pl.move T C C' h (S.yl.trans S.pl.xl) S.rest S.ca, h0, wl.1, S.deep, ?_, S.rest, S.ca, fun hr => ?_, fun j g j1 j2 g1 g2 => ?_⟩
  · refine S.bk.imp_right fun ⟨h1, h2⟩ => ?_
    have e1 : (x' l).2 = (x l).2 := le_antisymm wl.2 (h1.ge.trans wl.1)
    rw [e1]
    exact ⟨h1, h2.imp_left fun ⟨h3, h4⟩ => ⟨lt_of_le_of_lt (h.le (le_max_left _ _) (le_max_right _ _)) (max_lt h3 h4), h4⟩⟩
  · obtain ⟨r1, r2⟩ := homeOne_rise h hr
    linarith [S.ris r1]
  · exact homeOne_pr (A := fun j => j ≠ l ∧ j ≠ a) h (fun j hj => C.same C' hj.1) (fun j g hj hg => S.pr j g hj.1 hj.2 hg.1 hg.2) j g ⟨j1, j2⟩ ⟨g1, g2⟩

/-- **What a new target is**, for `a`: a last signal for the height `M`. -/
def SigA (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l a : Fin n) (d : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ M, Pat col x (fun j => j ≠ l ∧ j ≠ a) M ∧ (M - 9 / 4 ≤ z.2 ∧ z.2 ≤ M - 2) ∧
    ((x a).2 < z.2 ∧ (x l).2 = M - 2 ∧ (z.2 = M - 2 ∨ (x a).2 + d ≤ z.2) ∨ z.2 < (x a).2 ∧ (x l).2 = M - 1 ∧ (z.2 = M - 9 / 4 ∨ z.2 ≤ (x a).2 - d))

/-- **What a new target of a follower `g` of the first rank is**: it rises to a height at which others are. -/
def SigO (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l a g : Fin n) (d : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ M, Pat col x (fun j => j ≠ l ∧ j ≠ g) M ∧ (x g).2 < z.2 ∧ z.2 ≤ M - 1 ∧ (∀ j, j ≠ l → j ≠ a → (x j).2 ≠ M - 1 → |(x j).1| = |(x g).1|) ∧ (z.2 = M - 1 ∨ (x g).2 + d ≤ z.2)

/-- **What a new target of the leader is**: it goes down, or off the column. -/
def SigL (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l a : Fin n) (d : ℝ) (z : ℝ × ℝ) : Prop :=
  z.1 ≠ 0 ∨ (z.2 < (x l).2 ∧ ((∃ M, Pat col x (fun j => j ≠ l) M ∧ M - 2 ≤ z.2 ∧ (z.2 = M - 2 ∨ z.2 ≤ (x l).2 - d)) ∨ ((x a).2 - 6 ≤ z.2 ∧ (z.2 = (x a).2 - 6 ∨ z.2 ≤ (x l).2 - d))))

/-- **One *Look* keeps the state**, and a new target is one of the three kinds. -/
theorem look (S : HomeOneMid x y l a ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : 9 ≤ n) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j)
    (hT : Turn col x g d (y' g)) : HomeOneMid x y' l a ρ v ∧ (y' = y ∨ (g = a ∧ SigA col x l a d (y' g)) ∨ (g = l ∧ SigL col x l a d (y' g)) ∨ (g ≠ l ∧ g ≠ a ∧ SigO col x l a g d (y' g))) := by
  have hv := S.pl.hv
  have hca := S.pl.ca
  have hxl := S.pl.xl
  by_cases hz : y' g = x g
  · have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact ⟨S, .inl rfl⟩
  by_cases hga : g = a
  · subst hga
    obtain ⟨M, hP, o, w, h⟩ := (homeOne_look_a S.pl T C c2 h9 hd S.mid hW hT).resolve_left hz
    obtain ⟨p, p1, p2, -, p4, p5, p6, -⟩ := homeOne_exact (g := g) S.pl T C h9 (fun j j1 j2 _ => ⟨j1, j2⟩) hP
    have yl : y' l = y l := hy l T.al.symm
    refine ⟨⟨S.pl, S.mid, by rw [yl]; exact S.yl, by rw [yl]; exact S.deep, ?_, fun j j1 j2 => by rw [hy j j2]; exact S.rest j j1 j2, ⟨by linarith, by linarith⟩, fun hr => ?_, fun j i j1 j2 i1 i2 => by rw [hy j j2, hy i i2]; exact S.pr j i j1 j2 i1 i2⟩,
      .inr (.inl ⟨rfl, M, hP, w, h⟩)⟩
    · rw [yl]
      refine S.bk.imp_right fun ⟨h1, h2⟩ => ⟨h1, h2.imp_left fun ⟨h3, h4⟩ => ⟨h3, ?_⟩⟩
      rcases h with h | h
      · linarith [h.2.1]
      · linarith [h.1]
    · rcases h with h | h
      · linarith [h.2.1]
      · linarith [h.1]
  by_cases hgl : g = l
  · subst hgl
    have ha := hy a T.al
    have key := (homeOne_look_l S.pl T C c2 h9 hd S.mid hW hT).resolve_left hz
    have h1 : (y' g).2 ≤ (x g).2 := by
      rcases key with h | h | h
      · exact h.2.1.le
      · exact h.2.1.le
      · exact h.1.le
    have hlow : ρ - 43 / 5 ≤ (x g).2 := by have := S.deep; rwa [hyg] at this
    refine ⟨⟨S.pl, S.mid, h1, ?_, ?_, fun j j1 j2 => by rw [hy j j1]; exact S.rest j j1 j2, by rw [ha]; exact S.ca, fun hr => ?_, fun j i j1 j2 i1 i2 => by rw [hy j j1, hy i i1]; exact S.pr j i j1 j2 i1 i2⟩, .inr (.inr (.inl ⟨rfl, ?_⟩))⟩
    · rcases key with ⟨-, -, M, hP, h, -⟩ | h | h
      · obtain ⟨p, -, -, -, -, p5, -⟩ := homeOne_exact (g := a) S.pl T C h9 (fun j j1 _ _ => j1) hP
        linarith
      · linarith [h.2.2.1]
      · rw [h.1]; exact hlow
    · rcases key with h | h | ⟨h, h2⟩
      · exact .inl (by rw [h.1, abs_zero]; norm_num)
      · exact .inl (by rw [h.1, abs_zero]; norm_num)
      · refine .inr ⟨h, ?_⟩
        rcases h2 with h2 | h2
        · refine .inl ⟨h2, ?_⟩
          rw [ha]
          by_contra hc
          have := S.ris (by linarith [not_lt.1 hc])
          linarith
        · exact .inr ⟨by linarith [h2.2], h2.1⟩
    · rw [ha] at hr; exact S.ris hr
    · rcases key with h | h | ⟨h, h2⟩
      · exact .inr ⟨h.2.1, .inl h.2.2⟩
      · exact .inr ⟨h.2.1, .inr h.2.2⟩
      · refine .inl fun h0 => hz (Prod.ext (h0.trans S.mid.symm) h)
  · obtain ⟨M, hP, h1, h2, h3, -, h4, h5⟩ := (homeOne_look_o S.pl T C c2 h9 hd S.mid hW hgl hga hT).resolve_left hz
    have ya : y' a = y a := hy a (Ne.symm hga)
    have yl : y' l = y l := hy l (Ne.symm hgl)
    have rg := S.pl.rest g hgl hga
    refine ⟨⟨S.pl, S.mid, by rw [yl]; exact S.yl, by rw [yl]; exact S.deep, by rw [yl, ya]; exact S.bk, fun j j1 j2 => ?_, by rw [ya]; exact S.ca, by rw [ya]; exact S.ris, fun j i j1 j2 i1 i2 r1 r2 => ?_⟩,
      .inr (.inr (.inr ⟨hgl, hga, M, hP, h1, h2, h4, h5⟩))⟩
    · by_cases hj : j = g
      · rw [hj]; constructor <;> linarith
      · rw [hy j hj]; exact S.rest j j1 j2
    · by_cases hj : j = g
      · subst hj
        by_cases h : (x i).2 = M - 1
        · exact .inr (.inl (by rw [h]; exact h2))
        · exact .inl (h4 i i1 i2 h).symm
      by_cases hi : i = g
      · subst hi
        by_cases h : (x j).2 = M - 1
        · exact .inr (.inr (by rw [h]; exact h2))
        · exact .inl (h4 j j1 j2 h)
      · rw [hy j hj] at r1 ⊢
        rw [hy i hi] at r2 ⊢
        exact S.pr j i j1 j2 i1 i2 r1 r2

end HomeOneMid

end state

/-! ## Bounded potentials -/

section pot

variable {A u z d : ℝ}

/-- A rise by `d` or to the end `A` uses up a step. -/
theorem homeOne_up (hd : 0 < d) (h1 : u < z) (h2 : z ≤ A) (h : z = A ∨ u + d ≤ z) : ⌈(A - z) / d⌉₊ < ⌈(A - u) / d⌉₊ := by
  have hp : 0 < ⌈(A - u) / d⌉₊ := Nat.ceil_pos.2 (div_pos (by linarith) hd)
  rcases h with h | h
  · rw [h, sub_self, zero_div, Nat.ceil_zero]; exact h ▸ hp
  · have : (A - z) / d ≤ (A - u) / d - 1 := by
      rw [le_sub_iff_add_le, div_add_one hd.ne']; exact div_le_div_of_nonneg_right (by linarith) hd.le
    have := Nat.ceil_mono this
    rw [Nat.ceil_sub_one] at this
    omega

/-- A fall by `d` or to the end `A` uses up a step. -/
theorem homeOne_down (hd : 0 < d) (h1 : z < u) (h2 : A ≤ z) (h : z = A ∨ z ≤ u - d) : ⌈(z - A) / d⌉₊ < ⌈(u - A) / d⌉₊ := by
  have := homeOne_up (A := -A) (u := -u) (z := -z) hd (by linarith) (by linarith) (h.imp (fun h => by rw [h]) fun h => by linarith)
  rwa [show -A - -z = z - A by ring, show -A - -u = u - A by ring] at this

theorem homeOne_ceil (hd : 0 < d) (h : u ≤ z) : ⌈u / d⌉₊ ≤ ⌈z / d⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right h hd.le)

/-- **A quiet window**: a potential that does not rise and is at most `c` is constant during `K` of `K (c + 1)` epochs. -/
theorem homeOne_quiet {E : ℕ → ℕ → ℕ → Prop} (ad : ∀ p {q s t}, E (p + q) s t → ∃ u, E p s u ∧ E q u t) (le : ∀ {p s t}, E p s t → s ≤ t) {f : ℕ → ℕ} {K T : ℕ} :
    ∀ (c s : ℕ), f s ≤ c → (∀ t, s ≤ t → t < T → f (t + 1) ≤ f t) → E (K * (c + 1)) s T → ∃ u v, s ≤ u ∧ v ≤ T ∧ E K u v ∧ ∀ t, u ≤ t → t < v → f (t + 1) = f t := by
  intro c
  induction c with
  | zero =>
    intro s h0 hm hE
    have h := persist (T := T) (P := fun t => f t = 0) (Nat.le_zero.1 h0) fun t h1 h2 h => Nat.le_zero.1 ((hm t h1 h2).trans h.le)
    exact ⟨s, T, le_rfl, le_rfl, by simpa using hE, fun t h1 h2 => (h (t + 1) (by omega) h2).trans (h t h1 h2.le).symm⟩
  | succ c ih =>
    intro s h0 hm hE
    obtain ⟨w, e1, e2⟩ := ad K (q := K * (c + 1)) (by rw [show K + K * (c + 1) = K * (c + 1 + 1) by ring]; exact hE)
    have l1 := le e1
    have l2 := le e2
    by_cases hc : ∀ t, s ≤ t → t < w → f (t + 1) = f t
    · exact ⟨s, w, le_rfl, l2, e1, hc⟩
    push Not at hc
    obtain ⟨t, t1, t2, t3⟩ := hc
    have m1 := persist (T := T) (P := fun t => f t ≤ f s) le_rfl (fun t h1 h2 h => (hm t h1 h2).trans h) t t1 (by omega)
    have m2 := lt_of_le_of_ne (hm t t1 (by omega)) t3
    have m3 := persist (T := T) (P := fun u => f u ≤ f (t + 1)) (p := t + 1) le_rfl (fun u h1 h2 h => (hm u (by omega) h2).trans h) w (by omega) l2
    obtain ⟨u, v, u1, v1, h⟩ := ih w (by omega) (fun t h1 h2 => hm t (by omega) h2) e2
    exact ⟨u, v, l1.trans u1, v1, h⟩

end pot

/-! ## The count on the middle column -/

section count

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l a j : Fin n} {ρ v d : ℝ} {b T s w u t : ℕ} {E : ℕ → ℕ → ℕ → Prop}

/-- **What the count needs of a run** (as `SevenOddHomeLeft.HomeLeftRun`): it is never over and never at rest near a row. -/
structure HomeOneRun (col : Fin n → Fin m) (x y : ℕ → Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l a : Fin n) (d : ℝ) (b T : ℕ) (E : ℕ → ℕ → ℕ → Prop) : Prop where
  pos : 0 < d
  c2 : (palette col).card = 2
  h33 : 33 ≤ n
  tm : HomeOneTeam col l a
  fx : ∀ t, b ≤ t → Fix col (x t) (y t) e l
  ev : ∀ t, b ≤ t → Ev col (x t) (y t) (x (t + 1)) (y (t + 1)) d
  go : ∀ ρ t, b ≤ t → t ≤ T → LevBd (x t) (y t) l ρ → ((∃ h, WaitAt n (Finset.univ.image (x t)) h) → Settled (x t) (y t)) → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h
  ad : ∀ p {q s t}, E (p + q) s t → ∃ u, E p s u ∧ E q u t
  le : ∀ {p s t}, E p s t → s ≤ t
  er : ∀ {p s s' t}, s' ≤ s → E p s t → E p s' t
  fe : ∀ {p q s t}, E p s t → q ≤ p → E q s t
  lk : ∀ {s t}, b ≤ s → E 1 s t → ∀ i, ∃ p, s ≤ p ∧ p < t ∧ y p i = x p i ∧ Turn col (x p) i d (y (p + 1) i)

theorem HomeOneMid.bd {x y : Fin n → ℝ × ℝ} (S : HomeOneMid x y l a ρ v) : LevBd x y l ρ := by
  have hv := S.pl.hv
  have h1 := S.pl.ca
  have h2 := S.ca
  have h3 := S.pl.xl
  have h4 := S.yl
  have h5 := S.deep
  refine ⟨⟨by linarith, h5⟩, ⟨h3, by linarith⟩, fun j hj => ?_⟩
  by_cases hja : j = a
  · rw [hja]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have h6 := S.pl.rest j hj hja
    have h7 := S.rest j hj hja
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **A robot that rests and gets no new target stays at rest, at its place** (shared by
`HomeOneRun` and `SevenOddHomeBand.HomeBandRun`, which differ only in the run structure). -/
theorem homeOne_idle_aux (ev : ∀ t, b ≤ t → Ev col (x t) (y t) (x (t + 1)) (y (t + 1)) d)
    (ht : b ≤ t) (h : y t j = x t j) (h' : y (t + 1) j = y t j) :
    y (t + 1) j = x (t + 1) j ∧ x (t + 1) j = x t j := by
  rcases ev t ht with ⟨-, h1⟩ | ⟨g, -, h1, -⟩
  · have := h1.fix h; exact ⟨by rw [h', this, h], this⟩
  · rw [h', h1]; exact ⟨h, rfl⟩

/-- **A robot without a new target rests after one epoch**, and does not move any more
(shared by `HomeOneRun` and `SevenOddHomeBand.HomeBandRun`). -/
theorem homeOne_calm_aux
    (idle : ∀ t, b ≤ t → ∀ j, y t j = x t j → y (t + 1) j = y t j →
      y (t + 1) j = x (t + 1) j ∧ x (t + 1) j = x t j)
    (lk : ∀ {s t : ℕ}, b ≤ s → E 1 s t → ∀ i, ∃ p, s ≤ p ∧ p < t ∧ y p i = x p i ∧
      Turn col (x p) i d (y (p + 1) i))
    (hs : b ≤ s) (hE : E 1 s u) (h : ∀ t, s ≤ t → t < w → y (t + 1) j = y t j) :
    ∀ t, u ≤ t → t ≤ w → y t j = x t j ∧ x t j = x u j := fun t h1 h2 => by
  obtain ⟨p, p1, p2, p3, -⟩ := lk hs hE j
  have r := persist (T := w) (P := fun t => y t j = x t j) p3 fun t h1 h2 h' =>
    (idle t (by omega) j h' (h t (by omega) h2)).1
  exact ⟨r t (by omega) h2, persist (T := w) (P := fun t => x t j = x u j) rfl
    (fun t h1 h2 h' => (idle t (by omega) j (r t (by omega) h2.le) (h t (by omega) h2)).2.trans h') t h1 h2⟩

namespace HomeOneRun

variable (H : HomeOneRun col x y e l a d b T E)
include H

/-- A robot that rests and gets no new target stays at rest, at its place. -/
theorem idle (ht : b ≤ t) (h : y t j = x t j) (h' : y (t + 1) j = y t j) : y (t + 1) j = x (t + 1) j ∧ x (t + 1) j = x t j :=
  homeOne_idle_aux H.ev ht h h'

/-- **A robot without a new target rests after one epoch**, and does not move any more. -/
theorem calm (hs : b ≤ s) (hE : E 1 s u) (h : ∀ t, s ≤ t → t < w → y (t + 1) j = y t j) : ∀ t, u ≤ t → t ≤ w → y t j = x t j ∧ x t j = x u j :=
  homeOne_calm_aux (fun _t ht _j h h' => HomeOneRun.idle H ht h h') H.lk hs hE h

end HomeOneRun

/-- **The leader stays on the middle column** from `s` to `w`, with its targets. -/
def HomeOneStay (x y : ℕ → Fin n → ℝ × ℝ) (l a : Fin n) (ρ v : ℝ) (s w : ℕ) : Prop := ∀ t, s ≤ t → t ≤ w → HomeOneMid (x t) (y t) l a ρ v ∧ (y t l).1 = 0

/-- **The number of steps** that a height can take. -/
def homeOneSteps (d : ℝ) : ℕ := ⌈12 / d⌉₊

open HomeOneMid in
/-- The new target of one robot, of one of the three kinds. -/
def HomeOneNews (col : Fin n → Fin m) (x y y' : Fin n → ℝ × ℝ) (l a : Fin n) (d : ℝ) : Prop := ∃ g, y g = x g ∧ (∀ j, j ≠ g → y' j = y j) ∧
  ((g = a ∧ SigA col x l a d (y' g)) ∨ (g = l ∧ SigL col x l a d (y' g)) ∨ (g ≠ l ∧ g ≠ a ∧ SigO col x l a g d (y' g)))

namespace HomeOneRun

variable (H : HomeOneRun col x y e l a d b T E) (S : HomeOneStay x y l a ρ v s w)
include H S

/-- **One event while the leader stays**: a move, or a new target. -/
theorem news (hs : b ≤ s) (h1 : s ≤ t) (h2 : t < w) : (y (t + 1) = y t ∧ (x (t + 1) l).2 ≤ (x t l).2) ∨ (x (t + 1) = x t ∧ HomeOneNews col (x t) (y t) (y (t + 1)) l a d) := by
  obtain ⟨M, -⟩ := S t h1 h2.le
  have C := H.fx t (by omega)
  rcases H.ev t (by omega) with ⟨h3, h4⟩ | ⟨g, h3, h4, h5, h6⟩
  · exact .inl ⟨h3, ((homeOne_way h4 l).2 M.yl).2⟩
  · rcases (M.look H.tm C H.c2 (by have := H.h33; omega) H.pos (homeLeft_nowait C M.mid) h3 h5 h6).2 with h | h
    · exact .inl ⟨h, by rw [h4]⟩
    · exact .inr ⟨h4, g, h3, h5, h⟩

/-- **Not all robots are without a new target for one epoch.** -/
theorem still (hs : b ≤ s) (hw : w ≤ T) (h1 : s ≤ u) (h2 : t ≤ w) (hE : E 1 u t) (h : ∀ p, u ≤ p → p < t → y (p + 1) = y p) : False := by
  have l1 := H.le hE
  exact (H.go ρ t (by omega) (by omega) (S t (by omega) h2).1.bd fun h => absurd h (homeLeft_nowait (H.fx t (by omega)) (S t (by omega) h2).1.mid)).1
    (funext fun j => (H.calm (j := j) (hs.trans h1) hE (fun p p1 p2 => by rw [h p p1 p2]) t le_rfl le_rfl).1)

/-- **No long time without a new target of a follower**: the leader goes down, or off the column, and this ends. -/
theorem stay_l (hs : b ≤ s) (hw : w ≤ T) (h1 : s ≤ u) (h2 : t ≤ w) (hE : E (1 + 1 * (2 * homeOneSteps d + 1)) u t) (h : ∀ p, u ≤ p → p < t → ∀ j, j ≠ l → y (p + 1) j = y p j) : False := by
  obtain ⟨u', e1, e2⟩ := H.ad 1 hE
  have l1 := H.le e1
  have l2 := H.le e2
  have rest := fun j (hj : j ≠ l) => H.calm (j := j) (hs.trans h1) e1 (w := t) fun p p1 p2 => h p p1 p2 j hj
  have hd := H.pos
  have h9 : 9 ≤ n := by have := H.h33; omega
  obtain ⟨M₀, hM, hM'⟩ : ∃ M₀, ρ ≤ M₀ ∧ ∀ M p, u' ≤ p → p ≤ t → Pat col (x p) (fun j => j ≠ l) M → M = M₀ := by
    have back : ∀ M p, u' ≤ p → p ≤ t → Pat col (x p) (fun j => j ≠ l) M → Pat col (x u') (fun j => j ≠ l) M := fun M p p1 p2 hP => by
      have eq : ∀ j, j ≠ l → x p j = x u' j := fun j hj => (rest j hj p p1 p2).2
      refine ⟨fun j hj => by rw [← eq j hj]; exact hP.1 j hj, fun j g hj hg => by rw [← eq j hj, ← eq g hg]; exact hP.2 j g hj hg⟩
    by_cases hc : ∃ M, Pat col (x u') (fun j => j ≠ l) M
    · obtain ⟨M, hP⟩ := hc
      have C := H.fx u' (by omega)
      have Q := (S u' (by omega) (by omega)).1.pl
      obtain ⟨p, -, -, -, -, p5, -⟩ := homeOne_exact (g := a) Q H.tm C h9 (fun j j1 _ _ => j1) hP
      exact ⟨M, by linarith, fun M' p p1 p2 h => SevenSpanMid.pat_one C.ho C.hn C.hc C.hl H.tm.al ((back M' p p1 p2 h).mono fun _ h => h.1) (hP.mono fun _ h => h.1)⟩
    · exact ⟨ρ, le_rfl, fun M p p1 p2 h => absurd ⟨M, back M p p1 p2 h⟩ hc⟩
  have key : ∀ p, u' ≤ p → p < t → ⌈((y (p + 1) l).2 - (M₀ - 2)) / d⌉₊ + ⌈((y (p + 1) l).2 - ((x u' a).2 - 6)) / d⌉₊ ≤ ⌈((y p l).2 - (M₀ - 2)) / d⌉₊ + ⌈((y p l).2 - ((x u' a).2 - 6)) / d⌉₊ ∧
      (y (p + 1) ≠ y p → ⌈((y (p + 1) l).2 - (M₀ - 2)) / d⌉₊ + ⌈((y (p + 1) l).2 - ((x u' a).2 - 6)) / d⌉₊ < ⌈((y p l).2 - (M₀ - 2)) / d⌉₊ + ⌈((y p l).2 - ((x u' a).2 - 6)) / d⌉₊) := fun p p1 p2 => by
    rcases H.news S hs (t := p) (by omega) (by omega) with ⟨h3, -⟩ | ⟨-, g, g1, g2, h3⟩
    · rw [h3]; exact ⟨le_rfl, fun h => absurd rfl h⟩
    rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨h4, -, M, -, h3, -⟩
    · exfalso
      obtain ⟨M, -, -, h3⟩ := h3
      have := h p (by omega) p2 g H.tm.al
      rw [this, g1] at h3
      rcases h3 with h3 | h3 <;> exact lt_irrefl _ h3.1
    · have q := (S (p + 1) (by omega) (by omega)).2
      obtain ⟨z1, z2⟩ := h3.resolve_left (not_not.2 q)
      rw [← g1] at z1 z2
      have ea := (rest a H.tm.al p p1 p2.le).2
      have m1 := homeOne_ceil (u := (y (p + 1) g).2 - (M₀ - 2)) (z := (y p g).2 - (M₀ - 2)) hd (by linarith)
      have m2 := homeOne_ceil (u := (y (p + 1) g).2 - ((x u' a).2 - 6)) (z := (y p g).2 - ((x u' a).2 - 6)) hd (by linarith)
      rw [ea] at z2
      have : ⌈((y (p + 1) g).2 - (M₀ - 2)) / d⌉₊ + ⌈((y (p + 1) g).2 - ((x u' a).2 - 6)) / d⌉₊ < ⌈((y p g).2 - (M₀ - 2)) / d⌉₊ + ⌈((y p g).2 - ((x u' a).2 - 6)) / d⌉₊ := by
        rcases z2 with ⟨M, hP, z2, z3⟩ | ⟨z2, z3⟩
        · rw [hM' M p p1 p2.le hP] at z2 z3
          have := homeOne_down hd z1 z2 z3
          omega
        · have := homeOne_down hd z1 z2 z3
          omega
      exact ⟨this.le, fun _ => this⟩
    · exfalso
      rw [h p (by omega) p2 g h4, g1] at h3
      exact lt_irrefl _ h3
  have B := (S u' (by omega) (by omega)).1
  have b0 : ⌈((y u' l).2 - (M₀ - 2)) / d⌉₊ + ⌈((y u' l).2 - ((x u' a).2 - 6)) / d⌉₊ ≤ 2 * homeOneSteps d := by
    have t1 := B.yl
    have t2 := B.pl.xl
    have t3 := B.pl.ca
    have t4 := B.pl.hv
    have m1 := homeOne_ceil (u := (y u' l).2 - (M₀ - 2)) (z := 12) hd (by linarith)
    have m2 := homeOne_ceil (u := (y u' l).2 - ((x u' a).2 - 6)) (z := 12) hd (by linarith)
    unfold homeOneSteps; omega
  obtain ⟨p, q, p1, q1, hE', hq⟩ := homeOne_quiet H.ad H.le (f := fun p => ⌈((y p l).2 - (M₀ - 2)) / d⌉₊ + ⌈((y p l).2 - ((x u' a).2 - 6)) / d⌉₊) _ u' b0 (fun p p1 p2 => (key p p1 p2).1) e2
  exact H.still S hs hw (by omega) (q1.trans h2) hE' fun r r1 r2 => by_contra fun h => absurd (hq r r1 r2) ((key r (by omega) (by omega)).2 h).ne

/-- **No long time without a new target of a follower of the first rank**: `a` goes down while the leader is above the row of `a`, and up when it is on this row. -/
theorem stay_a (hs : b ≤ s) (hw : w ≤ T) (h1 : s ≤ u) (h2 : t ≤ w) (hE : E (1 + (1 + 1 * (2 * homeOneSteps d + 1)) * (2 * homeOneSteps d + 1)) u t) (h : ∀ p, u ≤ p → p < t → ∀ j, j ≠ l → j ≠ a → y (p + 1) j = y p j) : False := by
  obtain ⟨u', e1, e2⟩ := H.ad 1 hE
  have l1 := H.le e1
  have l2 := H.le e2
  have rest := fun j (hj : j ≠ l) (hj' : j ≠ a) => H.calm (j := j) (hs.trans h1) e1 (w := t) fun p p1 p2 => h p p1 p2 j hj hj'
  have hd := H.pos
  have h9 : 9 ≤ n := by have := H.h33; omega
  obtain ⟨M₀, hM, hMu, hM'⟩ : ∃ M₀, ρ ≤ M₀ ∧ M₀ ≤ ρ + 1 ∧ ∀ M p, u' ≤ p → p ≤ t → Pat col (x p) (fun j => j ≠ l ∧ j ≠ a) M → M = M₀ := by
    have back : ∀ M p, u' ≤ p → p ≤ t → Pat col (x p) (fun j => j ≠ l ∧ j ≠ a) M → Pat col (x u') (fun j => j ≠ l ∧ j ≠ a) M := fun M p p1 p2 hP => by
      have eq : ∀ j, j ≠ l ∧ j ≠ a → x p j = x u' j := fun j hj => (rest j hj.1 hj.2 p p1 p2).2
      refine ⟨fun j hj => by rw [← eq j hj]; exact hP.1 j hj, fun j g hj hg => by rw [← eq j hj, ← eq g hg]; exact hP.2 j g hj hg⟩
    by_cases hc : ∃ M, Pat col (x u') (fun j => j ≠ l ∧ j ≠ a) M
    · obtain ⟨M, hP⟩ := hc
      have C := H.fx u' (by omega)
      have Q := (S u' (by omega) (by omega)).1.pl
      obtain ⟨p, -, -, -, -, p5, p6, -⟩ := homeOne_exact (g := a) Q H.tm C h9 (fun j j1 j2 _ => ⟨j1, j2⟩) hP
      have := Q.hv
      exact ⟨M, by linarith, by linarith, fun M' p p1 p2 h => SevenSpanMid.pat_one C.ho C.hn C.hc C.hl H.tm.al (back M' p p1 p2 h) hP⟩
    · exact ⟨ρ, le_rfl, by linarith, fun M p p1 p2 h => absurd ⟨M, back M p p1 p2 h⟩ hc⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun p => if M₀ - 2 < (x p l).2 then homeOneSteps d + ⌈((y p a).2 - (M₀ - 9 / 4)) / d⌉₊ else if (x p l).2 = M₀ - 2 then ⌈(M₀ - 2 - (y p a).2) / d⌉₊ else 0 := ⟨_, rfl⟩
  have key : ∀ p, u' ≤ p → p < t → f (p + 1) ≤ f p ∧ (y (p + 1) a ≠ y p a → f (p + 1) < f p) := fun p p1 p2 => by
    have B := (S p (by omega) (by omega)).1
    have hB : ⌈(M₀ - 2 - (y p a).2) / d⌉₊ ≤ homeOneSteps d := homeOne_ceil hd (by have := B.ca; have := B.pl.hv; linarith)
    rcases H.news S hs (t := p) (by omega) (by omega) with ⟨h3, h4⟩ | ⟨h3, g, g1, g2, h4⟩
    · refine ⟨?_, fun h => absurd (by rw [h3]) h⟩
      rw [hf]; simp only; rw [h3]
      split_ifs <;> first | omega | (exfalso; linarith) | skip
      · exfalso
        rename_i q1 q2 q3
        rcases lt_or_eq_of_le (not_lt.1 q2) with h | h
        · linarith
        · exact q3 h
    · rcases h4 with ⟨rfl, M, hP, z1, z2⟩ | h4
      · rw [hM' M p p1 p2.le hP] at z1 z2
        rw [← g1] at z2
        have : f (p + 1) < f p := by
          rw [hf]; simp only; rw [h3]
          rcases z2 with ⟨z2, z3, z4⟩ | ⟨z2, z3, z4⟩
          · rw [ite_eq_right (by linarith), ite_eq_left z3, ite_eq_right (by linarith), ite_eq_left z3]
            exact homeOne_up hd z2 z1.2 z4
          · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
            have := homeOne_down hd z2 z1.1 z4
            omega
        exact ⟨this.le, fun _ => this⟩
      · have hga : a ≠ g := by
          rcases h4 with h4 | h4
          · rw [h4.1]; exact H.tm.al
          · exact h4.2.1.symm
        have : f (p + 1) = f p := by rw [hf]; simp only; rw [h3, g2 a hga]
        exact ⟨this.le, fun h => absurd (g2 a hga) h⟩
  have b0 : f u' ≤ 2 * homeOneSteps d := by
    have B := (S u' (by omega) (by omega)).1
    have t1 := B.ca
    have t2 := B.pl.hv
    have m1 := homeOne_ceil (u := (y u' a).2 - (M₀ - 9 / 4)) (z := 12) hd (by linarith)
    have m2 := homeOne_ceil (u := M₀ - 2 - (y u' a).2) (z := 12) hd (by linarith)
    rw [hf]; simp only; unfold homeOneSteps
    split_ifs <;> omega
  obtain ⟨p, q, p1, q1, hE', hq⟩ := homeOne_quiet H.ad H.le (f := f) _ u' b0 (fun p p1 p2 => (key p p1 p2).1) e2
  refine H.stay_l S hs hw (by omega) (q1.trans h2) hE' fun r r1 r2 j hj => ?_
  by_cases hja : j = a
  · rw [hja]; exact by_contra fun h => absurd (hq r r1 r2) ((key r (by omega) (by omega)).2 h).ne
  · exact h r (by omega) (by omega) j hj hja

end HomeOneRun

end count

section count

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l a j : Fin n} {ρ v d : ℝ} {b T s w u t : ℕ} {E : ℕ → ℕ → ℕ → Prop}

/-- **Two followers of the first rank on different distances from the middle**, on none of three given distances. -/
theorem homeOne_pick {x y : Fin n → ℝ × ℝ} (C : Fix col x y e l) (h13 : 13 ≤ n) (h1 : |(x a).1| = 1) (c₁ c₂ c₃ : ℝ) :
    ∃ p p', (p ≠ l ∧ p ≠ a) ∧ (p' ≠ l ∧ p' ≠ a) ∧ |(x p).1| ≠ |(x p').1| ∧ (|(x p).1| ≠ c₁ ∧ |(x p).1| ≠ c₂ ∧ |(x p).1| ≠ c₃) ∧ (|(x p').1| ≠ c₁ ∧ |(x p').1| ≠ c₂ ∧ |(x p').1| ≠ c₃) := by
  have pick : ∀ d : ℕ, 2 ≤ d → 2 * d + 1 ≤ n → ∃ j, (j ≠ l ∧ j ≠ a) ∧ |(x j).1| = d := fun d d1 d2 => by
    obtain ⟨b, -, b1, -, -, b2, -⟩ := SevenOddFinal.at_col C (by omega : 1 ≤ d) d2
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast d1
    exact ⟨b, ⟨b1, fun h => by rw [h, h1] at b2; linarith⟩, b2⟩
  let A : Finset ℕ := Finset.Icc 2 6
  let B : Finset ℕ := A.filter fun d => (d : ℝ) ∈ ({c₁, c₂, c₃} : Finset ℝ)
  have hB : B.card ≤ 3 := (Finset.card_le_card_of_injOn (fun d : ℕ => (d : ℝ)) (fun d hd => (Finset.mem_filter.1 hd).2) fun _ _ _ _ h => Nat.cast_injective h).trans Finset.card_le_three
  have hc : 1 < (A \ B).card := by
    have h := Finset.le_card_sdiff B A
    have : A.card = 5 := by decide
    omega
  obtain ⟨d, hd, d', hd', hne⟩ := Finset.one_lt_card.1 hc
  have out : ∀ d ∈ A \ B, (2 ≤ d ∧ d ≤ 6) ∧ (d : ℝ) ≠ c₁ ∧ (d : ℝ) ≠ c₂ ∧ (d : ℝ) ≠ c₃ := fun d hd => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hd
    refine ⟨Finset.mem_Icc.1 h1, ?_⟩
    have h2 : ¬ (d : ℝ) ∈ ({c₁, c₂, c₃} : Finset ℝ) := fun h => h2 (Finset.mem_filter.2 ⟨h1, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    exact h2
  obtain ⟨g1, g2⟩ := out d hd
  obtain ⟨g1', g2'⟩ := out d' hd'
  obtain ⟨p, p1, p2⟩ := pick d g1.1 (by omega)
  obtain ⟨p', q1, q2⟩ := pick d' g1'.1 (by omega)
  exact ⟨p, p', p1, q1, by rw [p2, q2]; exact fun h => hne (Nat.cast_injective h), by rw [p2]; exact g2, by rw [q2]; exact g2'⟩

/-- The epochs in which a follower of the first rank gets a new target. -/
def homeOneQuiet (d : ℝ) : ℕ := 1 + (1 + 1 * (2 * homeOneSteps d + 1)) * (2 * homeOneSteps d + 1)

/-- The epochs in which the leader leaves the middle column. -/
def homeOneStay (n : ℕ) (d : ℝ) : ℕ := 1 + homeOneQuiet d * (n * homeOneSteps d + 2)

namespace HomeOneRun

variable (H : HomeOneRun col x y e l a d b T E)
include H

/-- **The leader does not stay on the middle column for ever.**  After one epoch no follower of the first rank falls; the first of them that gets a new target fixes the height to which all later ones rise. -/
theorem stay_o (S : HomeOneStay x y l a ρ v s w) (hs : b ≤ s) (hw : w ≤ T) (hE : E (homeOneStay n d) s w) : False := by
  have hd := H.pos
  have h33 := H.h33
  obtain ⟨s₁, e1, hE⟩ := H.ad 1 hE
  rw [Nat.mul_succ, add_comm] at hE
  obtain ⟨s₂, e2, e3⟩ := H.ad _ hE
  have l1 := H.le e1
  have l2 := H.le e2
  have l3 := H.le e3
  -- nobody of the first rank falls
  have asc : ∀ j, j ≠ l → j ≠ a → ∀ t, s₁ ≤ t → t ≤ w → (x t j).2 ≤ (y t j).2 := fun j j1 j2 => by
    obtain ⟨p, p1, p2, p3, -⟩ := H.lk hs e1 j
    intro t t1 t2
    refine persist (T := w) (P := fun t => (x t j).2 ≤ (y t j).2) (by rw [p3]) (fun t t1 t2 h => ?_) t (by omega) t2
    rcases H.news S hs (t := t) (by omega) t2 with ⟨h3, -⟩ | ⟨h3, g, g1, g2, h4⟩
    · rcases H.ev t (by omega) with ⟨-, h4⟩ | ⟨g, -, h4, -⟩
      · rw [h3]; exact ((homeOne_way h4 j).1 h).2
      · rw [h3, h4]; exact h
    · rw [h3]
      by_cases hj : j = g
      · subst hj
        rcases h4 with h4 | h4 | ⟨-, -, M, -, h4, -⟩
        · exact absurd h4.1 j2
        · exact absurd h4.1 j1
        · exact h4.le
      · rw [g2 j hj]; exact h
  -- the first new target
  by_cases hc : ∀ p, s₁ ≤ p → p < s₂ → ∀ j, j ≠ l → j ≠ a → y (p + 1) j = y p j
  · exact H.stay_a S hs hw l1 l3 e2 hc
  push Not at hc
  obtain ⟨t₁, t1, t2, g, g1, g2, hne⟩ := hc
  have C₁ := H.fx t₁ (by omega)
  have B₁ := (S t₁ (by omega) (by omega)).1
  obtain ⟨hx₁, M, hP, z1, z2, z3, z4⟩ : x (t₁ + 1) = x t₁ ∧ HomeOneMid.SigO col (x t₁) l a g d (y (t₁ + 1) g) := by
    rcases H.news S hs (t := t₁) (by omega) (by omega) with ⟨h3, -⟩ | ⟨h3, g', -, h5, h4⟩
    · exact absurd (by rw [h3]) hne
    · have hg : g = g' := by_contra fun h => hne (h5 g h)
      subst hg
      rcases h4 with h4 | h4 | ⟨-, -, h4⟩
      · exact absurd h4.1 g2
      · exact absurd h4.1 g1
      · exact ⟨h3, h4⟩
  have sameC : ∀ t, b ≤ t → ∀ j, j ≠ l → (x t j).1 = (x t₁ j).1 := fun t ht j hj => C₁.same (H.fx t ht) hj
  -- the others are at this height, for ever
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, ∀ j, j ≠ l → j ≠ a → |(x t₁ j).1| ≠ |(x t₁ g).1| → |(x t₁ j).1| ≠ c' → (x t₁ j).2 = M - 1 ∧ (y t₁ j).2 = M - 1 := by
    have ex : ∀ j, j ≠ l → j ≠ a → |(x t₁ j).1| ≠ |(x t₁ g).1| → (x t₁ j).2 = M - 1 := fun j j1 j2 h => by_contra fun h' => h (z3 j j1 j2 h')
    by_cases hr : ∃ r, r ≠ l ∧ r ≠ a ∧ |(x t₁ r).1| ≠ |(x t₁ g).1| ∧ M - 1 < (y t₁ r).2
    · obtain ⟨r, r1, r2, r3, r4⟩ := hr
      refine ⟨|(x t₁ r).1|, fun j j1 j2 j3 j4 => ⟨ex j j1 j2 j3, ?_⟩⟩
      have a1 := asc j j1 j2 t₁ t1 (by omega)
      rw [ex j j1 j2 j3] at a1
      by_contra h
      have a2 : M - 1 < (y t₁ j).2 := lt_of_le_of_ne a1 (Ne.symm h)
      rcases B₁.pr j r j1 j2 r1 r2 (by rw [ex j j1 j2 j3]; exact a2) (by rw [ex r r1 r2 r3]; exact r4) with h' | h' | h'
      · exact j4 h'
      · rw [ex r r1 r2 r3] at h'; linarith
      · rw [ex j j1 j2 j3] at h'; linarith
    · push Not at hr
      refine ⟨0, fun j j1 j2 j3 _ => ⟨ex j j1 j2 j3, le_antisymm (hr j j1 j2 j3) ?_⟩⟩
      have := asc j j1 j2 t₁ t1 (by omega)
      rwa [ex j j1 j2 j3] at this
  have gone : ∀ t, t₁ ≤ t → t < w → (∀ j, j ≠ l → j ≠ a → |(x t₁ j).1| ≠ |(x t₁ g).1| → |(x t₁ j).1| ≠ c' → (x t j).2 = M - 1 ∧ (y t j).2 = M - 1) →
      ∀ i, i ≠ l → i ≠ a → HomeOneMid.SigO col (x t) l a i d (y (t + 1) i) → (x t i).2 < (y (t + 1) i).2 ∧ (y (t + 1) i).2 ≤ M - 1 ∧ ((y (t + 1) i).2 = M - 1 ∨ (x t i).2 + d ≤ (y (t + 1) i).2) := fun t t1 t2 h i i1 i2 h4 => by
    obtain ⟨M', -, w1, w2, w3, w4⟩ := h4
    obtain ⟨p, p', hp, hp', n1, n2, n3⟩ := homeOne_pick C₁ (by omega) B₁.pl.near |(x t₁ g).1| c' |(x t₁ i).1|
    have eM : M' = M := by
      by_contra hne
      have q1 := (h p hp.1 hp.2 n2.1 n2.2.1).1
      have := w3 p hp.1 hp.2 (by rw [q1]; intro h; exact hne (by linarith))
      rw [sameC t (by omega) p hp.1, sameC t (by omega) i i1] at this
      exact n2.2.2 this
    rw [eM] at w2 w4
    exact ⟨w1, w2, w4⟩
  have fixd := persist (T := w) (P := fun t => ∀ j, j ≠ l → j ≠ a → |(x t₁ j).1| ≠ |(x t₁ g).1| → |(x t₁ j).1| ≠ c' → (x t j).2 = M - 1 ∧ (y t j).2 = M - 1) hc' fun t t1 t2 h j j1 j2 j3 j4 => by
    obtain ⟨o1, o2⟩ := h j j1 j2 j3 j4
    rcases H.ev t (by omega) with ⟨h3, h4⟩ | ⟨i, h3, h4, h5, -⟩
    · rw [h3]
      have := (homeOne_way h4 j).1 (by rw [o1, o2])
      rw [o1, o2] at this
      exact ⟨le_antisymm this.2 this.1, o2⟩
    · rw [h4]
      refine ⟨o1, ?_⟩
      by_cases hj : j = i
      · subst hj
        rcases H.news S hs (t := t) (by omega) t2 with ⟨h6, -⟩ | ⟨-, i, -, h6, h7⟩
        · rw [h6]; exact o2
        · by_cases hj : j = i
          · subst hj
            rcases h7 with h7 | h7 | ⟨-, -, h7⟩
            · exact absurd h7.1 j2
            · exact absurd h7.1 j1
            · obtain ⟨w1, w2, -⟩ := gone t t1 t2 h j j1 j2 h7
              linarith
          · rw [h6 j hj]; exact o2
      · rw [h5 j hj]; exact o2
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun t => ∑ j ∈ Finset.univ.filter (fun j => j ≠ l ∧ j ≠ a), ⌈(M - 1 - (y t j).2) / d⌉₊ := ⟨_, rfl⟩
  have key : ∀ t, t₁ ≤ t → t < w → f (t + 1) ≤ f t ∧ ((∃ j, j ≠ l ∧ j ≠ a ∧ y (t + 1) j ≠ y t j) → f (t + 1) < f t) := fun t t1 t2 => by
    rcases H.news S hs (t := t) (by omega) t2 with ⟨h3, -⟩ | ⟨-, i, i1, i2, h4⟩
    · rw [hf]; simp only; rw [h3]
      exact ⟨le_rfl, fun ⟨_, _, _, h⟩ => absurd rfl h⟩
    by_cases hi : i ≠ l ∧ i ≠ a
    · have h4 : HomeOneMid.SigO col (x t) l a i d (y (t + 1) i) := by
        rcases h4 with h4 | h4 | h4
        · exact absurd h4.1 hi.2
        · exact absurd h4.1 hi.1
        · exact h4.2.2
      obtain ⟨w1, w2, w3⟩ := gone t t1 t2 (fixd t t1 t2.le) i hi.1 hi.2 h4
      rw [← i1] at w1 w3
      have : f (t + 1) < f t := by
        rw [hf]
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, homeOne_up hd w1 w2 w3⟩
        by_cases hj : j = i
        · rw [hj]; exact (homeOne_up hd w1 w2 w3).le
        · rw [i2 j hj]
      exact ⟨this.le, fun _ => this⟩
    · have eq : ∀ j, j ≠ l → j ≠ a → y (t + 1) j = y t j := fun j j1 j2 => i2 j fun h => hi (h ▸ ⟨j1, j2⟩)
      have : f (t + 1) = f t := by
        rw [hf]
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨-, j1, j2⟩ := Finset.mem_filter.1 hj
        rw [eq j j1 j2]
      exact ⟨this.le, fun ⟨j, j1, j2, h⟩ => absurd (eq j j1 j2) h⟩
  have b0 : f (t₁ + 1) ≤ n * homeOneSteps d := by
    refine (key t₁ le_rfl (by omega)).1.trans ?_
    rw [hf]
    refine (Finset.sum_le_card_nsmul _ _ (homeOneSteps d) fun j hj => ?_).trans ?_
    · obtain ⟨-, j1, j2⟩ := Finset.mem_filter.1 hj
      refine homeOne_ceil hd ?_
      obtain ⟨p, -, -, -, -, -, p6, -⟩ := homeOne_exact (g := g) B₁.pl H.tm C₁ (by omega) (fun j j1 _ j3 => ⟨j1, j3⟩) hP
      have := B₁.rest j j1 j2
      have := B₁.pl.hv
      linarith
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  obtain ⟨p, q, p1, q1, hE', hq⟩ := homeOne_quiet H.ad H.le (f := f) (K := homeOneQuiet d) (T := w) _ (t₁ + 1) b0 (fun p p1 p2 => (key p (by omega) p2).1) (H.er (by omega) e3)
  exact H.stay_a S hs hw (by omega) q1 hE' fun r r1 r2 j j1 j2 => by_contra fun h => absurd (hq r r1 r2) ((key r (by omega) (by omega)).2 ⟨j, j1, j2, h⟩).ne

/-- **The leader leaves the middle column.** -/
theorem leaves (hs : b ≤ s) (hw : w ≤ T) (S : HomeOneMid (x s) (y s) l a ρ v) (hE : E (homeOneStay n d + 1) s w) :
    ∃ u, s ≤ u ∧ u < w ∧ HomeOneMid (x u) (y u) l a ρ v ∧ (x (u + 1) l).1 ≠ 0 := by
  by_contra hc
  push Not at hc
  have at_ := persist (T := w) (P := fun t => HomeOneMid (x t) (y t) l a ρ v) S fun t h1 h2 S => by
    have h0 := hc t h1 h2 S
    have C := H.fx t (by omega)
    have C' := H.fx (t + 1) (by omega)
    rcases H.ev t (by omega) with ⟨h3, h4⟩ | ⟨g, h3, h4, h5, h6⟩
    · rw [h3] at C' ⊢; exact S.move H.tm C C' h4 h0
    · rw [h4]; exact (S.look H.tm C H.c2 (by have := H.h33; omega) H.pos (homeLeft_nowait C S.mid) h3 h5 h6).1
  obtain ⟨w', e1, e2⟩ := H.ad _ hE
  have l1 := H.le e1
  have l2 := H.le e2
  refine H.stay_o (w := w') (fun t h1 h2 => ⟨at_ t h1 (by omega), ?_⟩) hs (by omega) e1
  by_contra h0
  obtain ⟨p, p1, p2, p3, -⟩ := H.lk (by omega) e2 l
  have := persist (T := w) (P := fun t => (y t l).1 ≠ 0) h0 (fun t h3 h4 h => by
    rcases H.ev t (by omega) with ⟨h5, -⟩ | ⟨g, h5, -, h6, -⟩
    · rw [h5]; exact h
    · by_cases hg : l = g
      · exact absurd (by rw [hg] at h ⊢; rw [h5, ← hg]; exact (at_ t (by omega) h4.le).mid) h
      · rw [h6 l hg]; exact h) p (by omega) p2.le
  exact this (by rw [p3]; exact (at_ p (by omega) p2.le).mid)

end HomeOneRun

end count

section off

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l a i j g p : Fin n} {ρ v M Ξ d : ℝ} {z : ℝ × ℝ}

/-- `a` and a follower in the band are not both good for one level (`HomeOnePlace.bad` for single followers). -/
theorem homeOne_bad (T : HomeOneTeam col l a) (_hv : ρ - 1 / 10 ≤ v ∧ v ≤ ρ - 1 / 12) (ca : v - 5 / 2 < (x a).2 ∧ (x a).2 ≤ ρ - 5 / 6) (h1 : p ≠ l) (h2 : p ≠ a) (hp : ρ - 1 / 10 ≤ (x p).2 ∧ (x p).2 ≤ v) (hΞ : Ξ < ρ + 1)
    (gp : Gd col x Ξ p) (ga : Gd col x Ξ a) : False := by
  unfold Gd at gp ga
  rw [row_eq, T.one h1 h2] at gp
  rw [row_eq, T.a2] at ga
  rcases gp with h | h <;> rcases ga with h' | h' <;> linarith

/-- **What makes a complete break settled**, with a witness that does not rise. -/
def HomeOneBk (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop := |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨
  ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 < (x l).2 - 1 / 10) ∨ (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ ρ - 6)

theorem HomeOneBk.move (B : HomeOneBk x y l ρ) (sd : 0 ≤ (x l).1 * (y l).1) (h : Mv x y x') : HomeOneBk x' y l ρ := fun hx => by
  have hx0 : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
    by_contra hc
    push Not at hc
    obtain ⟨β, b0, b1, hβ⟩ := h l
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
    have h1 : 2 / 5 < |(x' l).1| := by
      rcases le_or_gt 0 (x l).1 with h0 | h0
      · have hy : 0 ≤ (y l).1 := by
          by_contra h'
          have h0' : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at hc; linarith [hc.1]
          have := mul_neg_of_pos_of_neg (lt_of_le_of_ne h0 (Ne.symm h0')) (not_le.1 h')
          linarith
        rw [abs_of_nonneg h0, abs_of_nonneg hy] at hc
        have : 2 / 5 < (x' l).1 := by rw [e1]; nlinarith [mul_nonneg b0 (sub_nonneg.2 hc.2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hc.1.le)]
        exact this.trans_le (le_abs_self _)
      · have hy : (y l).1 ≤ 0 := by
          by_contra h'
          have := mul_neg_of_neg_of_pos h0 (not_le.1 h')
          linarith
        rw [abs_of_neg h0, abs_of_nonpos hy] at hc
        have : 2 / 5 < -(x' l).1 := by rw [e1]; nlinarith [mul_nonneg b0 (sub_nonneg.2 hc.2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hc.1.le)]
        exact this.trans_le (neg_le_abs _)
    rcases hx with h | h
    · linarith
    · linarith [hc.2]
  have e1 : (y l).2 = (x l).2 → (x' l).2 = (x l).2 := fun h' => le_antisymm ((homeOne_way h l).2 h'.le).2 (h'.ge.trans ((homeOne_way h l).2 h'.le).1)
  refine (B hx0).imp_right (Or.imp (fun ⟨h1, j, j1, j2, j3⟩ => ?_) fun ⟨h1, h2, h3⟩ => ⟨h1, by rw [e1 h2]; exact h2, by rw [e1 h2]; exact h3⟩)
  obtain ⟨w1, w2⟩ := (homeOne_way h j).2 j2
  exact ⟨by rw [e1 h1]; exact h1, j, j1, w1, by rw [e1 h1]; exact w2.trans_lt j3⟩

/-- **A break keeps it.** -/
theorem HomeOneBk.brk (c2 : (palette col).card = 2) (K : Brk col x l (y' l)) (hj : ∀ j, j ≠ l → (x j).2 < (x l).2 - 1 / 10 → (y' j).2 ≤ (x j).2) (ha : ∃ j, j ≠ l ∧ (x j).2 ≤ ρ) : HomeOneBk x y' l ρ := fun h => by
  refine (K.bk h).imp_right (Or.imp (fun ⟨h1, j, j1, j2⟩ => ⟨h1, j, j1, hj j j1 j2, j2⟩) fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩)
  obtain ⟨j, j1, j2⟩ := ha
  have := h3 j j1
  rw [c2] at this; push_cast at this; linarith

/-- **A complete break is settled** (as `SevenOddLevel.lev_wait`). -/
theorem HomeOneBk.settled (B : HomeOneBk x y l ρ) (C : Fix col x y e l) (fa : 2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|) (hy : ∀ j, j ≠ l → ρ - 13 / 5 ≤ (y j).2) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have hy1 := fa h1.ge
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ ρ - 6 := by
    rcases B (.inl h1.le) with h' | ⟨-, j, hj, -, h'⟩ | ⟨h', -, h''⟩
    · exact absurd hy1 (not_le.2 h')
    · have := h3 j (C.inn hj); linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have := hy f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)
  linarith [key.2]

/-- **The state after the leader has left the middle column, before `a` is called.**  All followers of the first rank are in the band, or `i` is on its row for `ρ` or lower and does not rise. -/
structure HomeOneOff (x y : Fin n → ℝ × ℝ) (l a i : Fin n) (ρ v : ℝ) : Prop where
  hv : ρ - 1 / 10 ≤ v ∧ v ≤ ρ - 1 / 12
  off : (x l).1 ≠ 0
  out : Out (x l) (y l) (fun _ : Fin n => False) x
  xl : (x l).2 ≤ ρ
  yl : (y l).2 ≤ (x l).2
  deep : ρ - 43 / 5 ≤ (y l).2
  bk : HomeOneBk x y l ρ
  rest : ∀ j, j ≠ l → j ≠ a → ((ρ - 1 / 10 ≤ (x j).2 ∧ (x j).2 ≤ v) ∧ ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ v) ∨ (j = i ∧ (∀ g, g ≠ l → (y g).2 ≤ (x g).2) ∧ (x j).2 ≤ ρ - 3 / 2 ∧ v - 5 / 2 < (y j).2)
  near : |(x a).1| = 1
  ca : (v - 5 / 2 < (x a).2 ∧ (x a).2 ≤ ρ - 5 / 6) ∧ v - 5 / 2 < (y a).2 ∧ (y a).2 ≤ ρ - 5 / 6
  ris : (x a).2 < (y a).2 → (x l).2 ≤ ρ - 6 ∨ (|(x l).1| < 2 / 5 ∧ |(y l).1| < 2 / 5 ∧ (x l).2 ≤ (x a).2 + 1 / 4)
  pr : ∀ j g, j ≠ l → j ≠ a → g ≠ l → g ≠ a → (x j).2 < (y j).2 → (x g).2 < (y g).2 → |(x j).1| = |(x g).1| ∨ (y j).2 ≤ (x g).2 ∨ (y g).2 ≤ (x j).2

namespace HomeOneOff

/-- A follower in the band. -/
theorem band (S : HomeOneOff x y l a i ρ v) (C : Fix col x y e l) (h9 : 9 ≤ n) (g : Fin n) : ∃ p, p ≠ l ∧ p ≠ a ∧ p ≠ g ∧ ρ - 1 / 10 ≤ (x p).2 ∧ (x p).2 ≤ v := by
  obtain ⟨p, p', hp, hp', h1, h2, h3⟩ := homeOne_two C h9 S.near g
  by_cases h : p = i
  · have h' : p' ≠ i := fun h' => h1 (by rw [h, h'])
    exact ⟨p', hp'.1, hp'.2, fun h => h3 (by rw [h]), ((S.rest p' hp'.1 hp'.2).resolve_right fun q => h' q.1).1⟩
  · exact ⟨p, hp.1, hp.2, fun h => h2 (by rw [h]), ((S.rest p hp.1 hp.2).resolve_right fun q => h q.1).1⟩

theorem bd (S : HomeOneOff x y l a i ρ v) : LevBd x y l ρ := by
  have hv := S.hv
  have h1 := S.ca
  have h3 := S.xl
  have h4 := S.yl
  have h5 := S.deep
  refine ⟨⟨by linarith, h5⟩, ⟨h3, by linarith⟩, fun j hj => ?_⟩
  by_cases hja : j = a
  · rw [hja]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2]
  · rcases S.rest j hj hja with h | ⟨-, h, h6, h7⟩
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    · have := h j hj
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem settled (S : HomeOneOff x y l a i ρ v) (C : Fix col x y e l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y :=
  S.bk.settled C S.out.far (fun j hj => (S.bd.2.2 j hj).2.1) h

theorem move (S : HomeOneOff x y l a i ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (C' : Fix col x' y e l) (h : Mv x y x') : HomeOneOff x' y l a i ρ v := by
  have wl := (homeOne_way h l).2 S.yl
  obtain ⟨β, b0, b1, hβ⟩ := id h l
  have hO : Out (x' l) (y l) (fun _ : Fin n => False) x' := lev_out (by rw [hβ]; exact S.out.move b0 b1)
  refine ⟨S.hv, fun h0 => ?_, hO, wl.2.trans S.xl, wl.1, S.deep, S.bk.move S.out.side.le h, fun j j1 j2 => ?_, by rw [C.same C' T.al]; exact S.near,
    ⟨⟨(lt_min S.ca.1.1 S.ca.2.1).trans_le (h.ge (min_le_left _ _) (min_le_right _ _)), h.le S.ca.1.2 S.ca.2.2⟩, S.ca.2⟩, fun hr => ?_,
    fun j g j1 j2 g1 g2 => homeOne_pr (A := fun j => j ≠ l ∧ j ≠ a) h (fun j hj => C.same C' hj.1) (fun j g hj hg => S.pr j g hj.1 hj.2 hg.1 hg.2) j g ⟨j1, j2⟩ ⟨g1, g2⟩⟩
  · have := hO.side; rw [h0, zero_mul] at this; exact lt_irrefl _ this
  swap
  · obtain ⟨r1, r2⟩ := homeOne_rise h hr
    refine (S.ris r1).imp (fun h => wl.2.trans h) fun ⟨h1, h2, h3⟩ => ⟨?_, h2, by linarith [wl.2]⟩
    have := (SevenSpanOdd.mix_abs S.out.side b0 b1).1
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
    rw [e1, this]
    rcases b1.lt_or_eq with b1 | b1
    · nlinarith [mul_nonneg b0 (sub_pos.2 h2).le, mul_pos (sub_pos.2 b1) (sub_pos.2 h1)]
    · rw [b1]; linarith
  · refine (S.rest j j1 j2).imp (fun ⟨h1, h2⟩ => ⟨⟨h.ge h1.1 h2.1, h.le h1.2 h2.2⟩, h2⟩) fun ⟨h1, h2, h3, h4⟩ => ⟨h1, fun g hg => ((homeOne_way h g).2 (h2 g hg)).1, ((homeOne_way h j).2 (h2 j j1)).2.trans h3, h4⟩

/-- **One *Look* keeps the state** and gives no follower a new target, **except a call of `a`**. -/
theorem look (S : HomeOneOff x y l a i ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : 9 ≤ n) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j)
    (hT : Turn col x g d (y' g)) : (HomeOneOff x y' l a i ρ v ∧ ∀ j, j ≠ l → y' j = y j) ∨ (g = a ∧ y' a ≠ x a) := by
  by_cases hz : y' g = x g
  · have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact .inl ⟨S, fun _ _ => rfl⟩
  have hv := S.hv
  obtain ⟨p, p1, p2, p3, p4⟩ := S.band C h9 g
  by_cases hgl : g = l
  · subst hgl
    left
    refine ⟨?_, fun j hj => hy j hj⟩
    have K : Brk col x g (y' g) := by
      rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h, -⟩ | K | ⟨hS, hSd⟩
      · exfalso; linarith [h p p1, h a T.al, S.ca.1.2]
      · exact K
      · exfalso
        obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl S.off hS
        have hG := (hSd.resolve_left hz).1 Ξ S.off hSr
        obtain ⟨g', hg', ⟨t, t0, t1, ht⟩, -, -⟩ := hSr
        obtain ⟨-, a1, -, -⟩ := C.ray hg' t0 t1 ht
        exact homeOne_bad T hv S.ca.1 p1 p2 p4 (by linarith [S.xl]) (hG p p1) (hG a T.al)
    have ha := hy a T.al
    have hx1 : ρ - 43 / 5 ≤ (x g).2 := by have := S.deep; rwa [hyg] at this
    have hxl := S.xl
    have low : ∀ j, j ≠ g → j ≠ a → (x j).2 < (x g).2 - 1 / 10 → ∀ g', g' ≠ g → (y g').2 ≤ (x g').2 := fun j hj hja h => by
      rcases S.rest j hj hja with h' | h'
      · linarith [h'.1.1]
      · exact h'.2.1
    have side : |(x g).1| < 2 / 5 → |(y' g).1| < 2 / 5 ∨ ((y' g).2 = (x g).2 ∧ ((∃ j, j ≠ g ∧ (x j).2 < (x g).2 - 3 / 4) ∨ ((∀ j, j ≠ g → (x g).2 + 6 ≤ (x j).2) ∧ |(y' g).1| ≤ 2 / 5))) := fun hlt => by
      have hH : ∀ H, ¬ SevenOver.HomeX x H := fun H h => by linarith [h.1 p (C.inn p1), h.1 a (C.inn T.al), S.ca.1.2]
      rcases homeOne_side C c2 hlt hW hH hT with h | h | ⟨hS, h⟩
      · exact .inl h
      · exact .inr h
      · exfalso
        obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl S.off hS
        have hG := (h.resolve_left hz) Ξ hSr
        obtain ⟨g', hg', ⟨t, t0, t1, ht⟩, -, -⟩ := hSr
        obtain ⟨-, a1, -, -⟩ := C.ray hg' t0 t1 ht
        exact homeOne_bad T hv S.ca.1 p1 p2 p4 (by linarith [S.xl]) (hG p p1) (hG a T.al)
    have bk : HomeOneBk x y' g ρ := by
      by_cases hlt : |(x g).1| < 2 / 5
      · intro _
        rcases side hlt with h | ⟨h1, ⟨j, hj, hj'⟩ | ⟨h2, h3⟩⟩
        · exact .inl h
        · right
          by_cases hya : (y j).2 ≤ (x j).2
          · exact .inl ⟨h1, j, hj, by rw [hy j hj]; exact hya, by linarith⟩
          · exfalso
            have hja : j = a := by
              by_contra hja
              exact hya (low j hj hja (by linarith) j hj)
            subst hja
            rcases S.ris (not_le.1 hya) with h | h
            · linarith [S.ca.1.1]
            · linarith [h.2.2]
        · rcases h3.lt_or_eq with h3 | h3
          · exact .inl h3
          · exact .inr (.inr ⟨h3, h1, by linarith [h2 a T.al, S.ca.1.2]⟩)
      · refine HomeOneBk.brk c2 K (fun j hj h => ?_) ⟨p, p1, by linarith⟩
        rw [hy j hj]
        by_cases hja : j = a
        · subst hja
          by_contra hc
          rcases S.ris (not_le.1 hc) with h' | h'
          · linarith [S.ca.1.1]
          · exact hlt h'.1
        · exact low j hj hja h j hj
    have ris : (x a).2 < (y a).2 → (x g).2 ≤ ρ - 6 ∨ (|(x g).1| < 2 / 5 ∧ |(y' g).1| < 2 / 5 ∧ (x g).2 ≤ (x a).2 + 1 / 4) := fun hr => by
      rcases S.ris hr with h | ⟨h1, -, h3⟩
      · exact .inl h
      · rcases side h1 with h | ⟨-, ⟨j, hj, hj'⟩ | ⟨h2, -⟩⟩
        · exact .inr ⟨h1, h, h3⟩
        · exfalso
          have hja : j ≠ a := fun h => by rw [h] at hj'; linarith
          linarith [low j hj hja (by linarith) a T.al]
        · exact .inl (by linarith [h2 a T.al, S.ca.1.2])
    refine ⟨hv, S.off, (K.out S.off).mono fun j hj => hj.elim, S.xl, K.le, ?_, bk, fun j j1 j2 => ?_, S.near, by rw [ha]; exact S.ca, by rw [ha]; exact ris,
      fun j i j1 j2 i1 i2 => by rw [hy j j1, hy i i1]; exact S.pr j i j1 j2 i1 i2⟩
    · have := K.ge (ρ - 13 / 5) (fun j hj => (S.bd.2.2 j hj).1.1) (by rw [c2]; push_cast; linarith)
      rw [c2] at this; push_cast at this; linarith
    · rw [hy j j1]
      exact (S.rest j j1 j2).imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, fun g' hg => by rw [hy g' hg]; exact h2 g' hg, h3⟩
  by_cases hga : g = a
  · subst hga; exact .inr ⟨rfl, hz⟩
  · exfalso
    obtain ⟨-, Ξ, k, -, -, -, -, -, -, -, -, -, hG, -, h3, -⟩ := lev_call C c2 hd S.off hW hgl hT hz
    exact homeOne_bad T hv S.ca.1 p1 p2 p4 (by linarith [S.xl]) (hG p p1 p3) (hG a T.al (Ne.symm hga))

end HomeOneOff

/-- **The leader leaves the middle column.** -/
theorem HomeOneMid.leave (S : HomeOneMid x y l a ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (C' : Fix col x' y e l) (h : Mv x y x') (h0 : (x' l).1 ≠ 0) : HomeOneOff x' y l a a ρ v := by
  have wl := (homeOne_way h l).2 S.yl
  have Pl := S.pl.move T C C' h (S.yl.trans S.pl.xl) S.rest S.ca
  obtain ⟨β, b0, b1, hβ⟩ := id h l
  have ex : (x' l).1 = β * (y l).1 := by rw [hβ]; unfold partWay; simp only; rw [S.mid]; ring
  have hy0 : (y l).1 ≠ 0 := fun hy => h0 (by rw [ex, hy, mul_zero])
  have p0 : 0 < β := lt_of_le_of_ne b0 fun h' => h0 (by rw [ex, ← h', zero_mul])
  have hle : |(x' l).1| ≤ |(y l).1| := by rw [ex, abs_mul, abs_of_pos p0]; nlinarith [abs_nonneg (y l).1]
  have hxa : (x a).2 < (y a).2 → (x a).2 ≤ (x' a).2 := fun hr => ((homeOne_way h a).1 hr.le).1
  refine ⟨S.pl.hv, h0, ⟨by rw [ex, mul_assoc]; exact mul_pos p0 (mul_self_pos.2 hy0), fun _ => ⟨hle, wl.1, fun _ _ hj => hj.elim⟩, fun h' => h'.trans hle⟩, Pl.xl, wl.1, S.deep, fun _ => ?_,
    fun j j1 j2 => .inl ⟨Pl.rest j j1 j2, S.rest j j1 j2⟩, Pl.near, ⟨Pl.ca, S.ca⟩, fun hr => ?_,
    fun j g j1 j2 g1 g2 => homeOne_pr (A := fun j => j ≠ l ∧ j ≠ a) h (fun j hj => C.same C' hj.1) (fun j g hj hg => S.pr j g hj.1 hj.2 hg.1 hg.2) j g ⟨j1, j2⟩ ⟨g1, g2⟩⟩
  · rcases S.bk with h4 | ⟨h1, h2⟩
    · exact .inl h4
    have e1 : (x' l).2 = (x l).2 := le_antisymm wl.2 (h1.ge.trans wl.1)
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · right; left
      have hya : (y a).2 ≤ (x a).2 := by
        by_contra hc
        linarith [S.ris (not_le.1 hc)]
      obtain ⟨w1, w2⟩ := (homeOne_way h a).2 hya
      exact ⟨by rw [e1]; exact h1, a, T.al, w1, by rw [e1]; linarith⟩
    · rcases h4.lt_or_eq with h4 | h4
      · exact .inl h4
      · exact .inr (.inr ⟨h4, by rw [e1]; exact h1, by rw [e1]; exact h3⟩)
  · have hr' := (homeOne_rise h hr).1
    have := S.ris hr'
    rcases S.bk with h4 | ⟨h1, h2⟩
    · exact .inr ⟨hle.trans_lt h4, h4, by linarith [hxa hr', wl.2]⟩
    · rcases h2 with h2 | h2
      · linarith [h2.1]
      · exact .inl (wl.2.trans h2.1)

end off

section offrun

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l a i j : Fin n} {ρ v d : ℝ} {b T s w u t : ℕ} {E : ℕ → ℕ → ℕ → Prop}

/-- **After the leader has left the middle column, `a` is called** within two epochs. -/
theorem HomeOneRun.call (H : HomeOneRun col x y e l a d b T E) (hu : b ≤ u) (hw : w ≤ T) (S : HomeOneOff (x u) (y u) l a i ρ v) (hE : E 2 u w) :
    ∃ t, u ≤ t ∧ t < w ∧ HomeOneOff (x t) (y t) l a i ρ v ∧ x (t + 1) = x t ∧ y t a = x t a ∧ (∀ j, j ≠ a → y (t + 1) j = y t j) ∧ Turn col (x t) a d (y (t + 1) a) ∧ y (t + 1) a ≠ x t a := by
  by_contra hc
  push Not at hc
  have h9 : 9 ≤ n := by have := H.h33; omega
  have go : ∀ t, u ≤ t → t ≤ T → HomeOneOff (x t) (y t) l a i ρ v → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := fun t h1 h2 S =>
    H.go ρ t (by omega) h2 S.bd (S.settled (H.fx t (by omega)))
  have st : ∀ t, u ≤ t → t < w → HomeOneOff (x t) (y t) l a i ρ v → HomeOneOff (x (t + 1)) (y (t + 1)) l a i ρ v ∧ ∀ j, j ≠ l → y (t + 1) j = y t j := fun t h1 h2 S => by
    have C := H.fx t (by omega)
    have C' := H.fx (t + 1) (by omega)
    rcases H.ev t (by omega) with ⟨h3, h4⟩ | ⟨g, h3, h4, h5, h6⟩
    · rw [h3] at C' ⊢; exact ⟨S.move H.tm C C' h4, fun _ _ => rfl⟩
    · rw [h4]
      rcases S.look H.tm C H.c2 h9 H.pos (go t h1 (by omega) S).2 h3 h5 h6 with h | ⟨h, h'⟩
      · exact h
      · subst h; exact absurd h' (not_not.2 (hc t h1 h2 S h4 h3 h5 h6))
  have at_ := persist (T := w) (P := fun t => HomeOneOff (x t) (y t) l a i ρ v) S fun t h1 h2 S => (st t h1 h2 S).1
  obtain ⟨c, e1, e2⟩ := H.ad 1 (q := 1) hE
  have l1 := H.le e1
  have l2 := H.le e2
  obtain ⟨p, p1, p2, p3, -⟩ := H.lk (hu.trans l1) e2 l
  refine (go p (by omega) (by omega) (at_ p (by omega) p2.le)).1 (funext fun j => ?_)
  by_cases hj : j = l
  · rw [hj]; exact p3
  · obtain ⟨p', q1, q2, q3, -⟩ := H.lk hu e1 j
    exact persist (T := w) (P := fun t => y t j = x t j) q3 (fun t h1 h2 h => (H.idle (by omega) h ((st t (by omega) h2 (at_ t (by omega) h2.le)).2 j hj)).1) p (by omega) p2.le

end offrun

section dead

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l i j g p r b : Fin n} {ρ V M Ξ d : ℝ}

/-- **A pin** for the level `V`: a follower of the first rank that does not come above `V` and is old, or rests on its row for `V`. -/
def HomeOnePin (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ V : ℝ) (j : Fin n) : Prop :=
  j ≠ l ∧ rr col j = 1 ∧ (((ρ - 1 / 5 ≤ (x j).2 ∧ (x j).2 ≤ V) ∧ ρ - 1 / 5 ≤ (y j).2 ∧ (y j).2 ≤ V) ∨ ((x j).2 = V - 3 / 2 ∧ (y j).2 = V - 3 / 2))

theorem HomeOnePin.move (H : HomeOnePin col x y l ρ V j) (h : Mv x y x') : HomeOnePin col x' y l ρ V j :=
  ⟨H.1, H.2.1, H.2.2.imp (fun ⟨h1, h2⟩ => ⟨⟨h.ge h1.1 h2.1, h.le h1.2 h2.2⟩, h2⟩) fun ⟨h1, h2⟩ => ⟨le_antisymm (h.le h1.le h2.le) (h.ge h1.ge h2.ge), h2⟩⟩

/-- **The dead state**: the follower `r` of the first rank is above the level `V` (`V < (x r).2` is a hypothesis of its lemmas) or rises from it, and three pins on different distances from the middle are not. -/
structure HomeOneDead (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l r : Fin n) (ρ V : ℝ) : Prop where
  hV : ρ - 1 / 10 ≤ V
  bd : LevBd x y l ρ
  sd : 0 ≤ (x l).1 * (y l).1
  fa : 2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|
  bk : HomeOneBk x y l ρ
  rl : r ≠ l
  r1 : rr col r = 1
  hi : V ≤ (x r).2 ∧ V < (y r).2
  pin : ∃ p₁ p₂ p₃, HomeOnePin col x y l ρ V p₁ ∧ HomeOnePin col x y l ρ V p₂ ∧ HomeOnePin col x y l ρ V p₃ ∧ |(x p₁).1| ≠ |(x p₂).1| ∧ |(x p₁).1| ≠ |(x p₃).1| ∧ |(x p₂).1| ≠ |(x p₃).1|
  low : ∀ j, j ≠ l → (x j).2 < ρ - 1 / 10 → (y j).2 ≤ (x j).2

namespace HomeOneDead

/-- Two pins that are not `g`. -/
theorem two (D : HomeOneDead col x y l r ρ V) (g : Fin n) : ∃ b b', b ≠ g ∧ b' ≠ g ∧ HomeOnePin col x y l ρ V b ∧ HomeOnePin col x y l ρ V b' ∧ |(x b).1| ≠ |(x b').1| := by
  obtain ⟨p₁, p₂, p₃, h1, h2, h3, h12, h13, h23⟩ := D.pin
  by_cases g1 : p₁ = g
  · exact ⟨p₂, p₃, fun h => h12 (by rw [g1, h]), fun h => h13 (by rw [g1, h]), h2, h3, h23⟩
  by_cases g2 : p₂ = g
  · exact ⟨p₁, p₃, g1, fun h => h23 (by rw [g2, h]), h1, h3, h13⟩
  exact ⟨p₁, p₂, g1, g2, h1, h2, h12⟩

/-- **A pin is not good for a level above `V`.** -/
theorem lev (hV : ρ - 1 / 10 ≤ V) (hb : HomeOnePin col x y l ρ V b) (h1 : V < Ξ) (h2 : Ξ < ρ + 1) (hG : Gd col x Ξ b) : False := by
  obtain ⟨-, b1, b2⟩ := hb
  unfold Gd at hG
  rw [row_eq, b1] at hG
  push_cast at hG
  rcases hG with h | h <;> rcases b2 with b2 | b2 <;> linarith [b2.1]

/-- **No level** for `r` and a pin. -/
theorem nolev (D : HomeOneDead col x y l r ρ V) (hr₀ : V < (x r).2) (h : ∀ j, j ≠ l → Gd col x Ξ j) (h2 : Ξ < ρ + 1) : False := by
  obtain ⟨b, -, -, -, hb, -, -⟩ := D.two l
  have hr := h r D.rl
  unfold Gd at hr
  rw [row_eq, D.r1] at hr
  push_cast at hr
  exact lev D.hV hb (by rcases hr with h | h <;> linarith) h2 (h b hb.1)

/-- **No pattern with two pins** and a height that is above `V + 1`. -/
theorem nopat {F : Fin n → Prop} (hb : HomeOnePin col x y l ρ V b) (hb' : HomeOnePin col x y l ρ V p) (hne : |(x b).1| ≠ |(x p).1|) (F1 : F b) (F2 : F p) (hP : Pat col x F M) (hM : V < M - 1) : False := by
  refine hne (hP.2 b p F1 F2 ?_ ?_)
  · rw [hb.2.1]; push_cast; intro h; rcases hb.2.2 with h' | h' <;> linarith [h'.1]
  · rw [hb'.2.1]; push_cast; intro h; rcases hb'.2.2 with h' | h' <;> linarith [h'.1]

theorem settled (D : HomeOneDead col x y l r ρ V) (C : Fix col x y e l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y :=
  D.bk.settled C D.fa (fun j hj => (D.bd.2.2 j hj).2.1) h

theorem move (D : HomeOneDead col x y l r ρ V) (C : Fix col x y e l) (C' : Fix col x' y e l) (h : Mv x y x') : HomeOneDead col x' y l r ρ V := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := D.bd
  obtain ⟨β, b0, b1, hβ⟩ := id h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have hsd := D.sd
  refine ⟨D.hV, ⟨⟨h.ge a1 a2, a2⟩, ⟨h.le a3 a4, a4⟩, fun j hj => ?_⟩, ?_, fun hx => ?_, D.bk.move D.sd h, D.rl, D.r1, ⟨h.ge D.hi.1 D.hi.2.le, D.hi.2⟩, ?_, fun j hj hx => ?_⟩
  · obtain ⟨⟨c1, c2⟩, c3, c4⟩ := a5 j hj
    exact ⟨⟨h.ge c1 c3, h.le c2 c4⟩, c3, c4⟩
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
  · obtain ⟨p₁, p₂, p₃, h1, h2, h3, h12, h13, h23⟩ := D.pin
    refine ⟨p₁, p₂, p₃, h1.move h, h2.move h, h3.move h, ?_, ?_, ?_⟩ <;> simpa only [C.same C' h1.1, C.same C' h2.1, C.same C' h3.1]
  · rcases le_or_gt (y j).2 (x j).2 with h' | h'
    · exact ((homeOne_way h j).2 h').1
    · exfalso
      have := ((homeOne_way h j).1 h'.le).1
      linarith [D.low j hj (by linarith)]

/-- **One *Look* keeps the dead state**, and no follower gets a new target. -/
theorem look (D : HomeOneDead col x y l r ρ V) (hr₀ : V < (x r).2) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j)
    (hT : Turn col x g d (y' g)) : HomeOneDead col x y' l r ρ V ∧ ∀ j, j ≠ l → y' j = y j := by
  by_cases hz : y' g = x g
  · have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact ⟨D, fun _ _ => rfl⟩
  have hV := D.hV
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := D.bd
  obtain ⟨b, b', bg, bg', hb, hb', hne⟩ := D.two g
  have r1 : (rr col r : ℝ) = 1 := by rw [D.r1]; norm_num
  by_cases hgl : g = l
  swap
  · exfalso
    by_cases h0 : (x l).1 = 0
    · obtain ⟨-, M, k, k1, k2, hP, ⟨w1, w2⟩, -, -⟩ := (goal C hgl hW hT hz).resolve_right fun h => h.1 h0
      by_cases hrg : r = g
      · rw [← hrg] at w1 w2
        by_cases hM : V < M - 1
        · exact nopat hb hb' hne ⟨hb.1, bg⟩ ⟨hb'.1, bg'⟩ hP hM
        · have : (1 : ℝ) ≤ k := by exact_mod_cast k1
          linarith [hr₀]
      · have := (hP.1 r ⟨D.rl, hrg⟩).2
        rw [r1] at this
        exact nopat hb hb' hne ⟨hb.1, bg⟩ ⟨hb'.1, bg'⟩ hP (by linarith [hr₀])
    · obtain ⟨-, Ξ, k, -, -, -, -, -, -, -, -, -, hG, h2, h3, -⟩ := lev_call C c2 hd h0 hW hgl hT hz
      refine lev hV hb ?_ (by linarith) (hG b hb.1 bg)
      by_cases hrg : r = g
      · rw [← hrg] at h2; linarith [hr₀]
      · have := hG r D.rl hrg
        unfold Gd at this
        rw [row_eq, r1] at this
        rcases this with h | h <;> linarith [hr₀]
  subst hgl
  refine ⟨?_, fun j hj => hy j hj⟩
  have K : Brk col x g (y' g) := by
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h, -⟩ | K | ⟨hS, hSd⟩
    · exfalso
      have h1 := h r D.rl
      have h2 := h b hb.1
      rcases hb.2.2 with h' | h' <;> linarith [h'.1, hr₀]
    · exact K
    · exfalso
      by_cases h0 : (x g).1 = 0
      · rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
        · have := (hP.1 r D.rl).2
          rw [r1] at this
          exact nopat hb hb' hne hb.1 hb'.1 hP (by linarith [hr₀])
        · exact D.nolev hr₀ hG (by linarith)
      · obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
        have hG := (hSd.resolve_left hz).1 Ξ h0 hSr
        obtain ⟨g', hg', ⟨t, t0, t1, ht⟩, -, -⟩ := hSr
        obtain ⟨-, a1, -, -⟩ := C.ray hg' t0 t1 ht
        exact D.nolev hr₀ hG (by linarith)
  have hge : ρ - 43 / 5 ≤ (y' g).2 := by
    have := K.ge (ρ - 13 / 5) (fun j hj => (a5 j hj).1.1) (by rw [c2]; push_cast; linarith)
    rw [c2] at this; push_cast at this; linarith
  refine ⟨hV, ⟨⟨a1, hge⟩, ⟨a3, K.le.trans a3⟩, fun j hj => by rw [hy j hj]; exact a5 j hj⟩, ?_, fun hx => ?_, HomeOneBk.brk c2 K (fun j hj h => by rw [hy j hj]; exact D.low j hj (by linarith)) ⟨r, D.rl, (a5 r D.rl).1.2⟩,
    D.rl, D.r1, by rw [hy r D.rl]; exact D.hi, ?_, fun j hj => by rw [hy j hj]; exact D.low j hj⟩
  · by_cases h0 : (x g).1 = 0
    · rw [h0, zero_mul]
    · exact (K.out h0).side.le
  · by_cases h0 : (x g).1 = 0
    · rw [h0, abs_zero] at hx; norm_num at hx
    · exact (K.out h0).far hx
  · obtain ⟨p₁, p₂, p₃, h1, h2, h3, h⟩ := D.pin
    have key : ∀ {p}, HomeOnePin col x y g ρ V p → HomeOnePin col x y' g ρ V p := fun {p} h => by
      unfold HomeOnePin; rw [hy p h.1]; exact h
    exact ⟨p₁, p₂, p₃, key h1, key h2, key h3, h⟩

end HomeOneDead

end dead

section deadrun

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l a r : Fin n} {ρ V d : ℝ} {b T u : ℕ} {E : ℕ → ℕ → ℕ → Prop}

/-- **The dead state ends** within two epochs. -/
theorem HomeOneRun.dead (H : HomeOneRun col x y e l a d b T E) (hu : b ≤ u) (D : HomeOneDead col (x u) (y u) l r ρ V) (hr₀ : V < (x u r).2) (hE : E 2 u T) : False := by
  have go : ∀ t, u ≤ t → t ≤ T → HomeOneDead col (x t) (y t) l r ρ V → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := fun t h1 h2 D =>
    H.go ρ t (by omega) h2 D.bd (D.settled (H.fx t (by omega)))
  have st : ∀ t, u ≤ t → t < T → (HomeOneDead col (x t) (y t) l r ρ V ∧ V < (x t r).2) → (HomeOneDead col (x (t + 1)) (y (t + 1)) l r ρ V ∧ V < (x (t + 1) r).2) ∧ ∀ j, j ≠ l → y (t + 1) j = y t j := fun t h1 h2 ⟨D, hr⟩ => by
    have C := H.fx t (by omega)
    have C' := H.fx (t + 1) (by omega)
    rcases H.ev t (by omega) with ⟨h3, h4⟩ | ⟨g, h3, h4, h5, h6⟩
    · rw [h3] at C' ⊢; exact ⟨⟨D.move C C' h4, (lt_min hr D.hi.2).trans_le (h4.ge (min_le_left _ _) (min_le_right _ _))⟩, fun _ _ => rfl⟩
    · rw [h4]
      obtain ⟨D', h⟩ := D.look hr C H.c2 H.pos (go t h1 h2.le D).2 h3 h5 h6
      exact ⟨⟨D', hr⟩, h⟩
  have at_ := persist (T := T) (P := fun t => HomeOneDead col (x t) (y t) l r ρ V ∧ V < (x t r).2) ⟨D, hr₀⟩ fun t h1 h2 D => (st t h1 h2 D).1
  obtain ⟨c, e1, e2⟩ := H.ad 1 (q := 1) hE
  have l1 := H.le e1
  have l2 := H.le e2
  obtain ⟨p, p1, p2, p3, -⟩ := H.lk (hu.trans l1) e2 l
  refine (go p (by omega) p2.le (at_ p (by omega) p2.le).1).1 (funext fun j => ?_)
  by_cases hj : j = l
  · rw [hj]; exact p3
  · obtain ⟨p', q1, q2, q3, -⟩ := H.lk hu e1 j
    exact persist (T := T) (P := fun t => y t j = x t j) q3 (fun t h1 h2 h => (H.idle (by omega) h ((st t (by omega) h2 (at_ t (by omega) h2.le)).2 j hj)).1) p (by omega) p2.le

end deadrun

section account

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l i j g q a : Fin n} {ρ R V M Ξ d : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **The account for the row `R`** with its companions. -/
def HomeOneBook (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (R : ℝ) : Prop :=
  ∃ V P q k, StopAcc col x y e l R V P q k ∧ ElevenStrict col x y l V q ∧ Md x y l R V P

/-- **A witness that a pattern is no illusion**: a follower on its row for `ρ` or lower, or a called follower next to the middle, above which the leader is off the middle column. -/
def HomeOneWit (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop :=
  (∃ c, c ≠ l ∧ (x c).2 ≤ rowOf col ρ c) ∨ ∃ a, HomeLeftAux col x y l a ρ ∧ |(x a).1| = 1 ∧ (y a).2 ≤ ρ - 1 / 2

/-- **The state for the count.** -/
def HomeOneAcc (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ : ℝ) : Prop :=
  HomeOneBook col x y e l ρ ∧ HomeOneWit col x y l ρ ∧ ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2

/-- **Somebody can read a pattern**: the leader is on the middle column, and it sees a pattern of all followers, or a follower `g` sees one of all others and is at the height of a rank in it. -/
def HomeOneRead (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  (x l).1 = 0 ∧ ((∃ M, Pat col x (fun j => j ≠ l) M) ∨ ∃ g, g ≠ l ∧ ∃ (M : ℝ) (k : ℕ), 1 ≤ k ∧ k ≤ 2 ∧ Pat col x (fun j => j ≠ l ∧ j ≠ g) M ∧ M - k - 1 / 4 ≤ (x g).2 ∧ (x g).2 ≤ M - k)

theorem HomeOneWit.mid (W : HomeOneWit col x y l ρ) (h0 : (x l).1 = 0) : ∃ c, c ≠ l ∧ (x c).2 ≤ rowOf col ρ c := by
  rcases W with h | ⟨a, S, a1, a2⟩
  · exact h
  · refine ⟨a, S.al, not_lt.1 fun h => ?_⟩
    have := (S.out a S.al a1 a2 h).1.side
    rw [h0, zero_mul] at this; exact lt_irrefl _ this

/-- **With a witness every pattern that is read is true**: no call is pending, and all unpaid followers of the pattern rest on their rows. -/
theorem homeOne_real (W : HomeOneWit col x y l ρ) (Rd : HomeOneRead col x l) : ∃ i M, Pat col x (fun j => j ≠ l ∧ j ≠ i) M ∧
    ∀ V P q k, StopAcc col x y e l ρ V P q k → q = l ∧ ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j := by
  have hr := rr_one col
  obtain ⟨h0, h⟩ := Rd
  obtain ⟨c, c1, c2⟩ := W.mid h0
  rw [row_eq] at c2
  have key : ∃ i M, Pat col x (fun j => j ≠ l ∧ j ≠ i) M ∧ M ≤ ρ + 3 / 4 := by
    rcases h with ⟨M, hP⟩ | ⟨g, hg, M, k, k1, k2, hP, w1, w2⟩
    · exact ⟨l, M, hP.mono fun j hj => hj.1, by linarith [(hP.1 c c1).1]⟩
    · refine ⟨g, M, hP, ?_⟩
      by_cases hc : c = g
      · subst hc
        have : (k : ℝ) ≤ 2 := by exact_mod_cast k2
        linarith [hr c]
      · linarith [(hP.1 c ⟨c1, hc⟩).1]
  obtain ⟨i, M, hP, hM⟩ := key
  refine ⟨i, M, hP, fun V P q k I => ?_⟩
  have ql := level_mid I h0
  refine ⟨ql, fun j a1 a2 a3 => (I.gd j a1 (by rw [ql]; exact a1) a3).resolve_left fun near => ?_⟩
  linarith [(I.fo j a1).2.1, (hP.1 j ⟨a1, a2⟩).2, hr j]

/-- **On the middle column a follower gets a new target only by reading a pattern.** -/
theorem homeOne_noread (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hN : ¬ HomeOneRead col x l) (h0 : (x l).1 = 0) (hg : g ≠ l) (hT : Turn col x g d (y' g)) : y' g = x g := by
  by_contra hz
  obtain ⟨-, M, k, k1, k2, hP, ⟨w1, w2⟩, -, -⟩ := (goal C hg hW hT hz).resolve_right fun h => h.1 h0
  exact hN ⟨h0, .inr ⟨g, hg, M, k, k1, k2.trans c2.le, hP, w1, w2⟩⟩

/-- **Every event keeps the account**, for any row, if nobody can read a pattern. -/
theorem HomeOneBook.step (A : HomeOneBook col x y e l R) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hN : ¬ HomeOneRead col x l) (H : Ev col x y x' y' d) :
    HomeOneBook col x' y' e l R := by
  obtain ⟨V, P, q, k, I, Q, D⟩ := A
  rcases H with ⟨rfl, h⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · exact ⟨V, P, q, k, I.move C h C', Q.move h, stop_md_move D I C h⟩
  by_cases hg : g = l
  · subst hg
    exact (eleven_lead_any I Q C c2 D hW hyg hy hT).resolve_left fun h => hN ⟨h.1, .inl h.2⟩
  by_cases h0 : (x' l).1 = 0
  · have hz := homeOne_noread C c2 hW hN h0 hg hT
    have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact ⟨V, P, q, k, I, Q, D⟩
  rcases eleven_foll I Q C c2 hW hg hyg hy hT with h | h | ⟨-, V', P', q', k', I', Q'⟩
  · exact absurd h.1 h0
  · exact absurd h.1 h0
  · exact ⟨V', P', q', k', I', Q', fun h => absurd h h0⟩

/-- **Every event keeps the state for the count**, if nobody can read a pattern. -/
theorem HomeOneAcc.step (A : HomeOneAcc col x y e l ρ) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hN : ¬ HomeOneRead col x l) (H : Ev col x y x' y' d) :
    HomeOneAcc col x' y' e l ρ := by
  obtain ⟨B, W, d1, d2⟩ := A
  refine ⟨B.step C C' c2 hW hN H, ?_⟩
  obtain ⟨V, P, q, k, I, Q, D⟩ := B
  rcases H with ⟨rfl, h⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · refine ⟨W.imp (fun ⟨c, c1, c3⟩ => ⟨c, c1, (h.le le_rfl (I.fo c c1).2.1).trans c3⟩) fun ⟨a, S, a1, a2⟩ => ⟨a, S.move I C h C', by rw [C.same C' S.al]; exact a1, a2⟩, h.ge d1 d2, d2⟩
  by_cases hg : g = l
  · subst hg
    refine ⟨W.imp_right fun ⟨a, S, a1, a2⟩ => ⟨a, S.lead I C c2 hW hy hT, a1, by rw [hy a S.al]; exact a2⟩, d1, ?_⟩
    have low : ∀ j, j ≠ g → ρ - 13 / 5 ≤ (x' j).2 := fun j hj => by obtain ⟨f1, f2, -⟩ := I.fo j hj; linarith [I.lv]
    by_cases h0 : (x' g).1 = 0
    · exact (lev_deep_mid low C c2 h0 hW hT d1).resolve_left fun h => hN ⟨h0, .inl h⟩
    · exact stop_deep low C c2 (fun h => h0 h.1) hW hT d1
  refine ⟨?_, d1, by rw [hy l (Ne.symm hg)]; exact d2⟩
  by_cases h0 : (x' l).1 = 0
  · have hz := homeOne_noread C c2 hW hN h0 hg hT
    have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact W
  refine W.imp_right fun ⟨a, S, a1, a2⟩ => ⟨a, S.foll I C c2 hW hg hyg hy hT h0, a1, ?_⟩
  by_cases hag : a = g
  · subst hag
    by_cases hz : y' a = x' a
    · rw [hz, ← hyg]; exact a2
    · obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := lev_call C c2 hd h0 hW hg hT hz
      rw [← hyg] at h; linarith
  · rw [hy a hag]; exact a2

theorem HomeOneAcc.bd (A : HomeOneAcc col x y e l ρ) (C : Fix col x y e l) : LevBd x y l ρ ∧ ((∃ h, WaitAt n (Finset.univ.image x) h) → Settled x y) := by
  obtain ⟨⟨V, P, q, k, I, -⟩, -, d⟩ := A
  have := I.top C
  have := I.lv
  exact ⟨⟨d, I.xl, fun j hj => by obtain ⟨f1, f2, f3⟩ := I.fo j hj; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith⟩, fun h => I.settled C h⟩

/-- **The account begins anew after a complete call.** -/
theorem HomeOneBook.anew (A : HomeOneBook col x y e l R) (C : Fix col x y e l) (c2 : (palette col).card = 2) {k' : ℕ} (hi : i ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k') (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hr : ∀ j, j ≠ l → j ≠ i → R - 1 / 10 ≤ (y j).2 → y j = x j) (hy : (y i).2 ≤ Ξ - 1) :
    R ≤ Ξ + 1 / 10 ∧ HomeOneBook col x y e l (Ξ + 1 / 10) := by
  obtain ⟨V, P, q, k, I, Q, D⟩ := A
  obtain ⟨hR, J⟩ := stop_anew I C c2 hi k1 k2 hs hG hr hy
  obtain ⟨-, -, -, f4, -⟩ := C.facts hi k1 k2 hs
  exact ⟨hR, V, P, q, k, J, Q, fun h => absurd h f4⟩

end account

section count

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i j : Fin n} {ρ R d : ℝ} {a T u v t : ℕ} {E : ℕ → ℕ → ℕ → Prop}

open SevenOddReach (Call Short ranks ranks_le ranks_mono ranks_lt left left_mono left_drop call_of)

/-- **A run under the account from `a` to `T`** in which nobody can read a pattern.  This is `SevenOddReach.Tr` for two colours with `¬ HomeOneRead` in the place of `¬ LastPhase`: a pattern of all followers but one is allowed if nobody reads it. -/
structure HomeOneTr (col : Fin n → Fin m) (x y : ℕ → Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ d : ℝ) (a T : ℕ) (E : ℕ → ℕ → ℕ → Prop) : Prop where
  pos : 0 < d
  c2 : (palette col).card = 2
  fx : ∀ t, a ≤ t → Fix col (x t) (y t) e l
  ev : ∀ t, a ≤ t → Ev col (x t) (y t) (x (t + 1)) (y (t + 1)) d
  ac : ∀ t, a ≤ t → t ≤ T → HomeOneBook col (x t) (y t) e l ρ
  nl : ∀ t, a ≤ t → t ≤ T → ¬ HomeOneRead col (x t) l
  nw : ∀ t, a ≤ t → t ≤ T → ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h
  nr : ∀ t, a ≤ t → t ≤ T → y t ≠ x t
  ad : ∀ p {q s t}, E (p + q) s t → ∃ u, E p s u ∧ E q u t
  le : ∀ {p s t}, E p s t → s ≤ t
  er : ∀ {p s s' t}, s' ≤ s → E p s t → E p s' t
  lk : ∀ {s t}, a ≤ s → E 1 s t → ∀ i, ∃ p, s ≤ p ∧ p < t ∧ y p i = x p i

namespace HomeOneTr

variable (H : HomeOneTr col x y e l ρ d a T E)
include H

/-- **The new targets of one event**: none of a follower, or exactly one, by a call. -/
theorem news (h1 : a ≤ t) (h2 : t < T) : (∀ j, j ≠ l → y (t + 1) j = y t j) ∨
    ∃ i, i ≠ l ∧ y t i = x t i ∧ x (t + 1) = x t ∧ (∀ j, j ≠ i → y (t + 1) j = y t j) ∧ ∃ Ξ k, Call col (x t) l i d (y (t + 1) i) Ξ k := by
  rcases H.ev t h1 with ⟨h, -⟩ | ⟨i, hyi, hx, hy, hT⟩
  · exact .inl fun j _ => by rw [h]
  by_cases hi : i = l
  · exact .inl fun j hj => hy j (by rw [hi]; exact hj)
  by_cases hz : y (t + 1) i = x t i
  · refine .inl fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, hz, hyi]
    · exact hy j hj
  · have h0 : (x t l).1 ≠ 0 := fun h0 => hz (homeOne_noread (H.fx t h1) H.c2 (H.nw t h1 h2.le) (H.nl t h1 h2.le) h0 hi hT)
    exact .inr ⟨i, hi, hyi, hx, hy, call_of (H.fx t h1) H.pos (fun h => h0 h.1) (H.nw t h1 h2.le) hi hT hz⟩

theorem fall (h1 : a ≤ t) (h2 : t < T) (j : Fin n) (hj : j ≠ l) : (y (t + 1) j).2 ≤ (y t j).2 :=
  SevenOddReach.fall_of_news (fun t => H.news (t := t)) h1 h2 j hj

/-- A robot at rest that gets no new target stays at rest. -/
theorem keep (h1 : a ≤ t) (h : y t j = x t j) (h' : y (t + 1) j = y t j) : y (t + 1) j = x (t + 1) j :=
  SevenOddReach.keep_of_ev H.ev h1 h h'

/-- The level of a call. -/
theorem level (h1 : a ≤ t) (h2 : t ≤ T) {Ξ : ℝ} {k : ℕ} {z : ℝ × ℝ} (hi : i ≠ l) (K : Call col (x t) l i d z Ξ k) : Ξ ≤ ρ := by
  obtain ⟨V, P, q, k', I, -⟩ := H.ac t h1 h2
  exact (stop_sys (e := e) (l := l) (d := d) H.c2).call (H.fx t h1) hi K.k1 K.k2 K.at_ K.good ⟨V, P, q, k', I⟩

/-- **Without short calls a follower that rests, or has a low target, stays so.** -/
theorem high (h1 : a ≤ t) (h2 : t < T) (hS : ¬ Short y l d t) (hj : j ≠ l) (h : ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j) : ρ - 1 / 10 ≤ (y (t + 1) j).2 → y (t + 1) j = x (t + 1) j := fun h' => by
  have h3 := h (h'.trans (H.fall h1 h2 j hj))
  rcases H.news h1 h2 with g | ⟨i, hi, hyi, -, hy, Ξ, k, K⟩
  · exact H.keep h1 h3 (g j hj)
  by_cases hji : j = i
  · exfalso
    subst hji
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast K.k1
    rcases K.how with g | g
    · have := H.level h1 h2.le hj K
      unfold row at g; linarith
    · exact hS ⟨j, hj, by rw [hyi]; exact g⟩
  · exact H.keep h1 h3 (hy j hji)

/-- **Two epochs without a new target of a follower do not occur.** -/
theorem two (h1 : a ≤ u) (hv : v ≤ T) (hE : E 2 u v) : ∃ t, u ≤ t ∧ t < v ∧ ∃ i, i ≠ l ∧ y (t + 1) i ≠ y t i :=
  SevenOddReach.two_of H.ad H.le H.lk H.nr (fun t => H.keep (t := t)) h1 hv hE

/-- The account for the row `R` and the counts along the run. -/
theorem along (h1 : a ≤ u) (hv : v ≤ T) (I : HomeOneBook col (x u) (y u) e l R) :
    ∀ t, u ≤ t → t ≤ v → HomeOneBook col (x t) (y t) e l R ∧ ∀ j, j ≠ l → (y t j).2 ≤ (y u j).2 :=
  persist (T := v) (P := fun t => HomeOneBook col (x t) (y t) e l R ∧ ∀ j, j ≠ l → (y t j).2 ≤ (y u j).2) ⟨I, fun _ _ => le_rfl⟩ fun t t1 t2 h =>
    ⟨h.1.step (H.fx t (by omega)) (H.fx (t + 1) (by omega)) H.c2 (H.nw t (by omega) (by omega)) (H.nl t (by omega) (by omega)) (H.ev t (by omega)),
      fun j hj => (H.fall (by omega) (by omega) j hj).trans (h.2 j hj)⟩

/-- **One complete call** within two epochs without a short call. -/
theorem once (h1 : a ≤ u) (hR : ρ ≤ R) (I : HomeOneBook col (x u) (y u) e l R) (hr : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (y u j).2 → y u j = x u j)
    (hv : v ≤ T) (hS : ∀ t, u ≤ t → t < v → ¬ Short y l d t) (hE : E 2 u v) :
    ∃ t R', u ≤ t ∧ t < v ∧ ρ ≤ R' ∧ HomeOneBook col (x (t + 1)) (y (t + 1)) e l R' ∧ (∀ j, j ≠ l → ρ - 1 / 10 ≤ (y (t + 1) j).2 → y (t + 1) j = x (t + 1) j) ∧
      ranks (y (t + 1)) l R' 2 < ranks (y u) l R 2 := by
  obtain ⟨t, t1, t2, i₀, hi₀, hne⟩ := H.two h1 hv hE
  have ta : a ≤ t := h1.trans t1
  have tT : t < T := t2.trans_le hv
  obtain ⟨I', mono⟩ := H.along h1 hv I t t1 t2.le
  have hr' : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j := fun j hj =>
    persist (T := v) (P := fun t => ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j) (hr j hj) (fun t t1 t2 h => H.high (h1.trans t1) (t2.trans_le hv) (hS t t1 t2) hj h) t t1 t2.le
  obtain ⟨i, hi, hyi, hx, hy, Ξ, k, K⟩ := (H.news ta tT).resolve_left fun h => hne (h i₀ hi₀)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast K.k1
  have hz : (y (t + 1) i).2 = row Ξ k := K.how.resolve_right fun h => hS t t1 t2 ⟨i, hi, by rw [hyi]; exact h⟩
  have C' := H.fx (t + 1) (ta.trans (Nat.le_succ t))
  have J := I'.step (H.fx t ta) C' H.c2 (H.nw t ta tT.le) (H.nl t ta tT.le) (H.ev t ta)
  obtain ⟨hR', J'⟩ := J.anew (i := i) (Ξ := Ξ) C' H.c2 hi K.k1 K.k2 (by rw [hx]; exact K.at_) (fun j j1 j2 => by have := K.good j j1 j2; unfold Gd at this ⊢; rw [hx]; exact this)
    (fun j j1 j2 h => by rw [hy j j2, hx]; exact hr' j j1 (by rw [← hy j j2]; linarith)) (by rw [hz]; unfold row; linarith)
  exact ⟨t, Ξ + 1 / 10, t1, t2, hR.trans hR', J', fun j hj => H.high ta tT (hS t t1 t2) hj (hr' j hj),
    (ranks_lt (fun j hj => H.fall ta tT j hj) hR' hi K.k1 (K.k2.trans H.c2.le) hz (by rw [hyi]; exact K.lt)).trans_le (ranks_mono mono)⟩

/-- **At most `c` complete calls without a short one**, `c` the count of the ranks. -/
theorem complete (hv : v ≤ T) : ∀ (c u : ℕ) (R : ℝ), a ≤ u → ρ ≤ R → HomeOneBook col (x u) (y u) e l R → (∀ j, j ≠ l → ρ - 1 / 10 ≤ (y u j).2 → y u j = x u j) →
    ranks (y u) l R 2 ≤ c → (∀ t, u ≤ t → t < v → ¬ Short y l d t) → E (2 + 2 * c) u v → False := by
  intro c
  induction c with
  | zero =>
    intro u R h1 hR I hr hc hS hE
    obtain ⟨t, R', -, -, -, -, -, h⟩ := H.once h1 hR I hr hv hS hE
    omega
  | succ c ih =>
    intro u R h1 hR I hr hc hS hE
    obtain ⟨w, e1, e2⟩ := H.ad 2 hE
    have l2 := H.le e2
    obtain ⟨t, R', t1, t2, g1, g2, g3, h⟩ := H.once h1 hR I hr (l2.trans hv) (fun t t1 t2 => hS t t1 (t2.trans_le l2)) e1
    refine ih (t + 1) R' (by omega) g1 g2 g3 (by omega) (fun t' t1' t2' => hS t' (by omega) t2') (H.er t2 ?_)
    rw [show 2 + 2 * c = 2 * (c + 1) by ring]; exact e2

/-- **Within `4 (n - 1) + 3` epochs there is a short call.** -/
theorem short (h1 : a ≤ u) (hv : v ≤ T) (hE : E (4 * (n - 1) + 3) u v) : ∃ t, u ≤ t ∧ t < v ∧ Short y l d t := by
  by_contra hno
  push Not at hno
  obtain ⟨w, e1, e2⟩ := H.ad 1 (q := 2 + 2 * (2 * (n - 1))) (by rw [show 1 + (2 + 2 * (2 * (n - 1))) = 4 * (n - 1) + 3 by ring]; exact hE)
  have l1 := H.le e1
  have l2 := H.le e2
  refine H.complete hv (2 * (n - 1)) w ρ (by omega) le_rfl (H.ac w (by omega) (by omega)) (fun j hj => ?_) ranks_le (fun t t1 t2 => hno t (by omega) t2) e2
  obtain ⟨p, p1, p2, p3⟩ := H.lk (by omega) e1 j
  exact persist (T := w) (P := fun t => ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j) (fun _ => p3) (fun t t1 t2 h => H.high (by omega) (by omega) (hno t (by omega) (by omega)) hj h) w p2.le le_rfl

/-- What the followers can still fall, counted from `ρ - 3`, is between `0` and `3 (n - 1)`. -/
theorem left_bounds (h1 : a ≤ t) (h2 : t ≤ T) : 0 ≤ left (y t) l (ρ + 1) ∧ left (y t) l (ρ + 1) ≤ 3 * ((n - 1 : ℕ) : ℝ) := by
  obtain ⟨V, P, q, k, I, -⟩ := H.ac t h1 h2
  have hv := I.lv
  have ht := I.top (H.fx t h1)
  constructor
  · exact Finset.sum_nonneg fun j hj => by linarith [(I.fo j (Finset.ne_of_mem_erase hj)).1]
  · refine (Finset.sum_le_card_nsmul _ _ (3 : ℝ) fun j hj => ?_).trans ?_
    · obtain ⟨-, f2, f3⟩ := I.fo j (Finset.ne_of_mem_erase hj); linarith
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Every short call uses up `d`.** -/
theorem shorts : ∀ (K u : ℕ), a ≤ u → u ≤ T → left (y u) l (ρ + 1) < d * K → E ((4 * (n - 1) + 3) * K) u T → False := by
  intro K
  induction K with
  | zero => intro u h1 h2 h _; have := (H.left_bounds h1 h2).1; simp only [Nat.cast_zero, mul_zero] at h; linarith
  | succ K ih =>
    intro u h1 h2 h hE
    obtain ⟨v, e1, e2⟩ := H.ad (4 * (n - 1) + 3) (q := (4 * (n - 1) + 3) * K) (by rw [Nat.mul_succ, add_comm] at hE; exact hE)
    have l2 := H.le e2
    obtain ⟨t, t1, t2, i, hi, hS⟩ := H.short h1 l2 e1
    obtain ⟨-, mono⟩ := H.along h1 l2 (H.ac u h1 h2) t t1 t2.le
    have a1 := left_drop (ρ := ρ + 1) (fun j hj => H.fall (by omega) (by omega) j hj) hi hS
    have a2 := left_mono (ρ := ρ + 1) mono
    refine ih (t + 1) (by omega) (by omega) ?_ (H.er (by omega) e2)
    push_cast at h; linarith

end HomeOneTr

/-- The epochs of the count. -/
def homeOneCount (n : ℕ) (d : ℝ) : ℕ := (4 * (n - 1) + 3) * (⌊3 * ((n - 1 : ℕ) : ℝ) / d⌋₊ + 1)

theorem HomeOneTr.ends (H : HomeOneTr col x y e l ρ d a T E) (haT : a ≤ T) (hE : E (homeOneCount n d) a T) : False := by
  refine H.shorts _ a le_rfl haT ((H.left_bounds le_rfl haT).2.trans_lt ?_) hE
  have h := Nat.lt_floor_add_one (3 * ((n - 1 : ℕ) : ℝ) / d)
  rw [div_lt_iff₀ H.pos] at h
  push_cast at h ⊢; linarith

/-- **From the state for the count the run ends**, if it ends within `K` epochs from every pattern that is read. -/
theorem HomeOneRun.count {b K : ℕ} {f : Fin n} (H : HomeOneRun col x y e l f d b T E) (hu : b ≤ u) (A : HomeOneAcc col (x u) (y u) e l ρ)
    (en : ∀ t, b ≤ t → t ≤ T → HomeOneAcc col (x t) (y t) e l ρ → HomeOneRead col (x t) l → ¬ E K t T) (hE : E (homeOneCount n d + K) u T) : False := by
  obtain ⟨v, e1, e2⟩ := H.ad _ hE
  have l1 := H.le e1
  have l2 := H.le e2
  have go : ∀ t, u ≤ t → t ≤ T → HomeOneAcc col (x t) (y t) e l ρ → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := fun t h1 h2 A => by
    obtain ⟨h3, h4⟩ := A.bd (H.fx t (by omega))
    exact H.go ρ t (by omega) h2 h3 h4
  have nl : ∀ t, u ≤ t → t ≤ v → HomeOneAcc col (x t) (y t) e l ρ → ¬ HomeOneRead col (x t) l := fun t h1 h2 A hL => en t (by omega) (by omega) A hL (H.er h2 e2)
  have at_ := persist (T := v) (P := fun t => HomeOneAcc col (x t) (y t) e l ρ) A fun t h1 h2 A =>
    A.step (H.fx t (by omega)) (H.fx (t + 1) (by omega)) H.c2 H.pos (go t h1 (by omega) A).2 (nl t h1 h2.le A) (H.ev t (by omega))
  refine HomeOneTr.ends (col := col) (x := x) (y := y) (e := e) (l := l) (ρ := ρ) (d := d) (E := E) (a := u) (T := v)
    ⟨H.pos, H.c2, fun t h => H.fx t (hu.trans h), fun t h => H.ev t (hu.trans h), fun t h1 h2 => (at_ t h1 h2).1, fun t h1 h2 => nl t h1 h2 (at_ t h1 h2),
      fun t h1 h2 => (go t h1 (by omega) (at_ t h1 h2)).2, fun t h1 h2 => (go t h1 (by omega) (at_ t h1 h2)).1, H.ad, H.le, H.er, fun h1 h i => ?_⟩ l1 e1
  obtain ⟨p, p1, p2, p3, -⟩ := H.lk (hu.trans h1) h i
  exact ⟨p, p1, p2, p3⟩

end count

section rise

open SevenOddSink (wt)
open SevenOddWrongCalls (Fl nearer)

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l i j g p q r a : Fin n} {ρ v V M Ξ d : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **The targets with all rises cut off**: a follower that rises keeps its place. -/
def homeOneCap (x y : Fin n → ℝ × ℝ) (l j : Fin n) : ℝ × ℝ := if j ≠ l ∧ (x j).2 < (y j).2 then x j else y j

theorem homeOneCap_up (h : j ≠ l) (h' : (x j).2 < (y j).2) : homeOneCap x y l j = x j := ite_eq_left ⟨h, h'⟩

theorem homeOneCap_le (h' : (y j).2 ≤ (x j).2) : homeOneCap x y l j = y j := ite_eq_right fun h => absurd h.2 (not_lt.2 h')

theorem homeOneCap_l : homeOneCap x y l l = y l := ite_eq_right fun h => h.1 rfl

theorem homeOneCap_fst (h : ∀ j, j ≠ l → (y j).1 = (x j).1) (hj : j ≠ l) : (homeOneCap x y l j).1 = (x j).1 := by
  unfold homeOneCap; split_ifs
  · rfl
  · exact h j hj

/-- **Three followers of the first rank on different distances from the middle**, not on two given distances. -/
theorem homeOne_pick3 (C : Fix col x y e l) (h13 : 13 ≤ n) (h1 : |(x a).1| = 1) (c₁ c₂ : ℝ) :
    ∃ p₁ p₂ p₃, (p₁ ≠ l ∧ p₁ ≠ a ∧ |(x p₁).1| ≠ c₁ ∧ |(x p₁).1| ≠ c₂) ∧ (p₂ ≠ l ∧ p₂ ≠ a ∧ |(x p₂).1| ≠ c₁ ∧ |(x p₂).1| ≠ c₂) ∧ (p₃ ≠ l ∧ p₃ ≠ a ∧ |(x p₃).1| ≠ c₁ ∧ |(x p₃).1| ≠ c₂) ∧
      |(x p₁).1| ≠ |(x p₂).1| ∧ |(x p₁).1| ≠ |(x p₃).1| ∧ |(x p₂).1| ≠ |(x p₃).1| := by
  have pick : ∀ d : ℕ, 2 ≤ d → 2 * d + 1 ≤ n → ∃ j, (j ≠ l ∧ j ≠ a) ∧ |(x j).1| = d := fun d d1 d2 => by
    obtain ⟨b, -, b1, -, -, b2, -⟩ := SevenOddFinal.at_col C (by omega : 1 ≤ d) d2
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast d1
    exact ⟨b, ⟨b1, fun h => by rw [h, h1] at b2; linarith⟩, b2⟩
  let A : Finset ℕ := Finset.Icc 2 6
  let B : Finset ℕ := A.filter fun d => (d : ℝ) ∈ ({c₁, c₂} : Finset ℝ)
  have hB : B.card ≤ 2 := (Finset.card_le_card_of_injOn (fun d : ℕ => (d : ℝ)) (fun d hd => (Finset.mem_filter.1 hd).2) fun _ _ _ _ h => Nat.cast_injective h).trans Finset.card_le_two
  have hc : 2 < (A \ B).card := by
    have h := Finset.le_card_sdiff B A
    have : A.card = 5 := by decide
    omega
  obtain ⟨d₁, d₂, d₃, h1', h2', h3', h12, h13', h23⟩ := Finset.two_lt_card_iff.1 hc
  have out : ∀ d ∈ A \ B, (2 ≤ d ∧ d ≤ 6) ∧ (d : ℝ) ≠ c₁ ∧ (d : ℝ) ≠ c₂ := fun d hd => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hd
    refine ⟨Finset.mem_Icc.1 h1, ?_⟩
    have h2 : ¬ (d : ℝ) ∈ ({c₁, c₂} : Finset ℝ) := fun h => h2 (Finset.mem_filter.2 ⟨h1, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    exact h2
  obtain ⟨⟨a1, a2⟩, a3⟩ := out d₁ h1'
  obtain ⟨⟨b1, b2⟩, b3⟩ := out d₂ h2'
  obtain ⟨⟨e1, e2⟩, e3⟩ := out d₃ h3'
  obtain ⟨p₁, p1, p1'⟩ := pick d₁ a1 (by omega)
  obtain ⟨p₂, p2, p2'⟩ := pick d₂ b1 (by omega)
  obtain ⟨p₃, p3, p3'⟩ := pick d₃ e1 (by omega)
  refine ⟨p₁, p₂, p₃, ⟨p1.1, p1.2, ?_⟩, ⟨p2.1, p2.2, ?_⟩, ⟨p3.1, p3.2, ?_⟩, ?_, ?_, ?_⟩
  · rw [p1']; exact a3
  · rw [p2']; exact b3
  · rw [p3']; exact e3
  · rw [p1', p2']; exact fun h => h12 (Nat.cast_injective h)
  · rw [p1', p3']; exact fun h => h13' (Nat.cast_injective h)
  · rw [p2', p3']; exact fun h => h23 (Nat.cast_injective h)

/-- **The state while followers still rise after a call under `Ξ`**: `r` is one of them.  They are on the level `Ξ`, on one distance from the middle, and the account holds for the row `Ξ` with their rises cut off. -/
structure HomeOneRise (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l a r : Fin n) (ρ Ξ : ℝ) : Prop where
  hv : ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ
  acc : HomeOneAcc col x (homeOneCap x y l) e l Ξ
  dep : ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2
  near : |(x a).1| = 1
  rl : r ≠ l
  up : (x r).2 < (y r).2
  ris : ∀ j, j ≠ l → (x j).2 < (y j).2 → (x j).2 = Ξ ∧ (y j).2 ≤ ρ ∧ |(x j).1| = |(x r).1| ∧ rr col j = 1

namespace HomeOneRise

/-- The level of the account is `Ξ`, and nobody is paid. -/
theorem level (S : HomeOneRise col x y e l a r ρ Ξ) (C : Fix col x (homeOneCap x y l) e l) (I : StopAcc col x (homeOneCap x y l) e l Ξ V P q k) : V = Ξ ∧ P = ∅ := by
  have h1 := I.top C
  have h2 := (I.fo r S.rl).2.2
  rw [(S.ris r S.rl S.up).1] at h2
  have hV : V = Ξ := le_antisymm h1 h2
  refine ⟨hV, Finset.eq_empty_of_forall_notMem fun j hj => ?_⟩
  have h3 := Finset.single_le_sum (f := fun j => wt n (palette col).card e j) (fun j hj => (I.pos C hj).le) hj
  linarith [I.pos C hj, I.pay]

theorem capfix (C : Fix col x y e l) : Fix col x (homeOneCap x y l) e l :=
  lev_fix C (fun _ => rfl) fun j => by
    by_cases hj : j = l
    · rw [hj, homeOneCap_l]
    · rw [homeOneCap_fst (fun j hj => C.yx hj) hj, C.yx hj]

theorem bd (S : HomeOneRise col x y e l a r ρ Ξ) (C : Fix col x y e l) : LevBd x y l ρ ∧ ((∃ h, WaitAt n (Finset.univ.image x) h) → Settled x y) := by
  have hv := S.hv
  have CC := capfix C
  obtain ⟨⟨V, P, q, k, I, -⟩, -, -⟩ := S.acc
  obtain ⟨hV, -⟩ := S.level CC I
  have hl : homeOneCap x y l l = y l := homeOneCap_l
  have fo : ∀ j, j ≠ l → (Ξ - 5 / 2 ≤ (x j).2 ∧ (x j).2 ≤ Ξ) ∧ Ξ - 5 / 2 ≤ (y j).2 ∧ (y j).2 ≤ ρ := fun j hj => by
    obtain ⟨f1, f2, f3⟩ := I.fo j hj
    rw [hV] at f1 f3
    rcases lt_or_ge (x j).2 (y j).2 with h | h
    · obtain ⟨r1, r2, -⟩ := S.ris j hj h
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [homeOneCap_le h] at f1 f2
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hxl := I.xl
  rw [hl] at hxl
  refine ⟨⟨S.dep, ⟨by linarith [hxl.1], by linarith [hxl.2]⟩, fun j hj => ?_⟩, fun h => ?_⟩
  · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := fo j hj
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · exact lev_wait I CC (fun _ _ => rfl) rfl (fun _ _ h => h) h (fun j hj => by linarith [(fo j hj).2.1]) hl.symm

/-- **Nobody can read a pattern** while `r` rises from `Ξ`. -/
theorem noread (S : HomeOneRise col x y e l a r ρ Ξ) : ¬ HomeOneRead col x l := fun ⟨h0, h⟩ => by
  have hr := rr_one col
  obtain ⟨c, c1, c2⟩ := S.acc.2.1.mid h0
  obtain ⟨r1, -, -, r4⟩ := S.ris r S.rl S.up
  have r5 : (rr col r : ℝ) = 1 := by rw [r4]; norm_num
  have hcr : r ≠ c := fun h => by rw [← h, row_eq] at c2; linarith [hr r]
  rw [row_eq] at c2
  rcases h with ⟨M, hP⟩ | ⟨g, hg, M, k, k1, k2, hP, w1, w2⟩
  · linarith [(hP.1 c c1).1, (hP.1 r S.rl).2]
  · have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
    have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast k2
    by_cases hc : c = g
    · subst hc
      linarith [hr c, (hP.1 r ⟨S.rl, hcr⟩).2]
    · have h1 := (hP.1 c ⟨c1, hc⟩).1
      by_cases hrg : r = g
      · rw [← hrg] at w2; linarith
      · linarith [(hP.1 r ⟨S.rl, hrg⟩).2]

/-- **What is needed for the dead state** is there. -/
theorem pre (S : HomeOneRise col x y e l a r ρ Ξ) (T : HomeOneTeam col l a) (C : Fix col x y e l) (h13 : 13 ≤ n) : HomeOneDead col x y l r ρ Ξ := by
  have hv := S.hv
  have CC := capfix C
  have hb := (S.bd C).1
  obtain ⟨⟨V, P, q, k, I, -⟩, -, -⟩ := S.acc
  obtain ⟨rfl, rfl⟩ := S.level CC I
  have hl : homeOneCap x y l l = y l := homeOneCap_l
  obtain ⟨s1, s2⟩ := I.sides CC
  rw [hl] at s1 s2
  obtain ⟨r1, r2, r3, r4⟩ := S.ris r S.rl S.up
  have pin : ∀ {p}, p ≠ l → p ≠ a → |(x p).1| ≠ |(x r).1| → |(x p).1| ≠ |(x q).1| → HomeOnePin col x y l ρ V p := fun {p} p1 p2 p3 p4 => by
    have hle : (y p).2 ≤ (x p).2 := not_lt.1 fun h => p3 (S.ris p p1 h).2.2.1
    have rp := T.oth p p1 p2
    refine ⟨p1, rp, ?_⟩
    obtain ⟨-, -, f3⟩ := I.fo p p1
    rcases I.gd p p1 (fun h => p4 (by rw [h])) (Finset.notMem_empty p) with h | ⟨h1, h2⟩
    · rw [homeOneCap_le hle] at h
      left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [homeOneCap_le hle] at h1
      rw [row_eq, rp] at h2
      push_cast at h2
      right; exact ⟨by linarith, by rw [h1]; linarith⟩
  refine ⟨hv.1, hb, s1, s2, fun h => ?_, S.rl, r4, ⟨r1.ge, by rw [← r1]; exact S.up⟩, ?_, fun j hj h => ?_⟩
  · have := I.bk (by rw [hl]; exact h)
    rw [hl] at this
    refine this.imp_right (Or.imp (fun ⟨h1, j, j1, j2⟩ => ⟨h1, j, j1, ?_, j2⟩) fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩)
    by_contra hc
    linarith [(S.ris j j1 (not_le.1 hc)).1, I.xl.1]
  · obtain ⟨p₁, p₂, p₃, a1, a2, a3, h⟩ := homeOne_pick3 C h13 S.near |(x r).1| |(x q).1|
    exact ⟨p₁, p₂, p₃, pin a1.1 a1.2.1 a1.2.2.1 a1.2.2.2, pin a2.1 a2.2.1 a2.2.2.1 a2.2.2.2, pin a3.1 a3.2.1 a3.2.2.1 a3.2.2.2, h⟩
  · by_contra hc
    linarith [(S.ris j hj (not_le.1 hc)).1]

/-- **A move**: the state stays, or a follower has come above `Ξ`. -/
theorem move (S : HomeOneRise col x y e l a r ρ Ξ) (C : Fix col x y e l) (C' : Fix col x' y e l) (al : a ≠ l) (h : Mv x y x') :
    HomeOneRise col x' y e l a r ρ Ξ ∨ ∃ r', HomeOneRise col x y e l a r' ρ Ξ ∧ Ξ < (x' r').2 := by
  by_cases hc : ∃ r', r' ≠ l ∧ (x r').2 < (y r').2 ∧ Ξ < (x' r').2
  · obtain ⟨r', h1, h2, h3⟩ := hc
    have e1 := (S.ris r' h1 h2).2.2.1
    exact .inr ⟨r', ⟨S.hv, S.acc, S.dep, S.near, h1, h2, fun j hj hj' => by rw [e1]; exact S.ris j hj hj'⟩, h3⟩
  push Not at hc
  left
  have fixd : ∀ j, j ≠ l → (x j).2 < (y j).2 → x' j = x j := fun j hj hj' => by
    refine Prod.ext (C.same C' hj) (le_antisymm ?_ ((homeOne_way h j).1 hj'.le).1)
    rw [(S.ris j hj hj').1]; exact hc j hj hj'
  have hm : Mv x (homeOneCap x y l) x' := fun j => by
    by_cases hj : j ≠ l ∧ (x j).2 < (y j).2
    · rw [homeOneCap_up hj.1 hj.2, fixd j hj.1 hj.2]
      exact ⟨0, le_rfl, zero_le_one, by unfold partWay; ext <;> simp⟩
    · unfold homeOneCap; rw [ite_eq_right hj]; exact h j
  have hcap : homeOneCap x' y l = homeOneCap x y l := funext fun j => by
    by_cases hj : j = l
    · rw [hj, homeOneCap_l, homeOneCap_l]
    rcases lt_or_ge (x j).2 (y j).2 with h' | h'
    · rw [homeOneCap_up hj h', homeOneCap_up hj (by rw [fixd j hj h']; exact h'), fixd j hj h']
    · rw [homeOneCap_le h', homeOneCap_le ((homeOne_way h j).2 h').1]
  have CC := capfix C
  have CC' : Fix col x' (homeOneCap x y l) e l := by rw [← hcap]; exact capfix C'
  have back : ∀ j, (x' j).2 < (y j).2 → (x j).2 < (y j).2 := fun j hj => by
    by_contra hc'
    exact absurd ((homeOne_way h j).2 (not_lt.1 hc')).1 (not_le.2 hj)
  refine ⟨S.hv, ?_, ⟨h.ge S.dep.1 S.dep.2, S.dep.2⟩, by rw [C.same C' al]; exact S.near, S.rl, by rw [fixd r S.rl S.up]; exact S.up, fun j hj hj' => ?_⟩
  · rw [hcap]
    have A := S.acc
    exact ⟨by obtain ⟨V, P, q, k, I, Q, D⟩ := A.1; exact ⟨V, P, q, k, I.move CC hm CC', Q.move hm, stop_md_move D I CC hm⟩,
      by
        obtain ⟨V, P, q, k, I, -⟩ := A.1
        exact A.2.1.imp (fun ⟨c, c1, c3⟩ => ⟨c, c1, (hm.le le_rfl (I.fo c c1).2.1).trans c3⟩) fun ⟨b, S', a1, a2⟩ => ⟨b, S'.move I CC hm CC', by rw [C.same C' S'.al]; exact a1, a2⟩, hm.ge A.2.2.1 A.2.2.2, A.2.2.2⟩
  · have := back j hj'
    rw [fixd j hj this, fixd r S.rl S.up]; exact S.ris j hj this

/-- **A *Look* keeps the state.** -/
theorem look (S : HomeOneRise col x y e l a r ρ Ξ) (C : Fix col x y e l) (C' : Fix col x y' e l) (c2 : (palette col).card = 2) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j)
    (hT : Turn col x g d (y' g)) : HomeOneRise col x y' e l a r ρ Ξ := by
  have hv := S.hv
  have hN := S.noread
  have CC := capfix C
  have CC' := capfix C'
  have hle : g ≠ l → (y' g).2 ≤ (x g).2 := fun hg => by
    by_cases hz : y' g = x g
    · rw [hz]
    by_cases h0 : (x l).1 = 0
    · exact absurd (homeOne_noread C c2 hW hN h0 hg hT) hz
    · obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := lev_call C c2 hd h0 hW hg hT hz
      exact h.le
  have e1 : homeOneCap x y' l g = y' g := by
    by_cases hg : g = l
    · rw [hg, homeOneCap_l]
    · exact homeOneCap_le (hle hg)
  have e2 : homeOneCap x y l g = x g := by
    by_cases hg : g = l
    · subst hg; rw [homeOneCap_l, hyg]
    · rw [homeOneCap_le (by rw [hyg]), hyg]
  have e3 : ∀ j, j ≠ g → homeOneCap x y' l j = homeOneCap x y l j := fun j hj => by unfold homeOneCap; rw [hy j hj]
  have hrg : r ≠ g := fun h => by have := S.up; rw [h, hyg] at this; exact lt_irrefl _ this
  refine ⟨hv, S.acc.step CC CC' c2 hd hW hN (.inr ⟨g, e2, rfl, e3, by rw [e1]; exact hT⟩), ⟨S.dep.1, ?_⟩, S.near, S.rl, by rw [hy r hrg]; exact S.up, fun j hj hj' => ?_⟩
  · by_cases hg : g = l
    · subst hg
      have low : ∀ j, j ≠ g → ρ - 13 / 5 ≤ (x j).2 := fun j hj => ((S.bd C).1.2.2 j hj).1.1
      by_cases h0 : (x g).1 = 0
      · exact (lev_deep_mid low C c2 h0 hW hT S.dep.1).resolve_left fun h => hN ⟨h0, .inl h⟩
      · exact stop_deep low C c2 (fun h => h0 h.1) hW hT S.dep.1
    · rw [hy l (Ne.symm hg)]; exact S.dep.2
  · by_cases hjg : j = g
    · subst hjg; exact absurd hj' (not_lt.2 (hle hj))
    · rw [hy j hjg] at hj' ⊢; exact S.ris j hj hj'

end HomeOneRise

/-- **The call of `a`**: the account begins for the row `Ξ` of the call, or followers still rise from this level. -/
theorem HomeOneOff.start (S : HomeOneOff x y l a a ρ v) (T : HomeOneTeam col l a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h11 : 11 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (_hya : y a = x a) (hy : ∀ j, j ≠ a → y' j = y j)
    (hT : Turn col x a d (y' a)) (hz : y' a ≠ x a) : ∃ Ξ, HomeOneAcc col x y' e l Ξ ∨ ∃ r, HomeOneRise col x y' e l a r ρ Ξ := by
  have hv := S.hv
  have h0 := S.off
  have hO := S.out
  obtain ⟨Ξ, k, k1, k2, hs, hG, -, r1, r2, z1, z2, z3⟩ := nearer C hW h0 T.al (look_of hT) hz
  obtain ⟨-, f2, f3, -, -⟩ := C.facts T.al k1 k2 hs
  have xl := S.xl
  have yl := S.yl
  have ca := S.ca
  have rest : ∀ j, j ≠ l → j ≠ a → ((ρ - 1 / 10 ≤ (x j).2 ∧ (x j).2 ≤ v) ∧ ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ v) := fun j j1 j2 => (S.rest j j1 j2).resolve_right fun h => j2 h.1
  have lev : ∀ j, j ≠ l → j ≠ a → (x j).2 = Ξ := fun j j1 j2 => by
    rcases hG j j1 j2 with h | h
    · exact h
    · rw [row_eq, T.one j1 j2] at h
      linarith [(rest j j1 j2).1.1]
  obtain ⟨p, p1, p2, -, p3, p4⟩ := S.band C (by omega) a
  have hΞ : ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ v := by rw [← lev p p1 p2]; exact ⟨p3, p4⟩
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast k2.trans c2.le
  have z2' : Ξ - k - 1 / 2 ≤ (y' a).2 := by have : row Ξ k = Ξ - k - 1 / 2 := by unfold row; ring
                                            linarith
  have hl : y' l = y l := hy l T.al.symm
  have wl : homeOneCap x y' l l = y l := by rw [homeOneCap_l, hl]
  have wa : homeOneCap x y' l a = y' a := homeOneCap_le z3
  have wo : ∀ j, j ≠ l → j ≠ a → ρ - 1 / 10 ≤ (homeOneCap x y' l j).2 ∧ (homeOneCap x y' l j).2 ≤ (x j).2 := fun j j1 j2 => by
    obtain ⟨⟨o1, -⟩, o2, -⟩ := rest j j1 j2
    rcases lt_or_ge (x j).2 (y' j).2 with h | h
    · rw [homeOneCap_up j1 h]; exact ⟨o1, le_rfl⟩
    · rw [homeOneCap_le h]; exact ⟨by rw [hy j j2]; exact o2, h⟩
  have cases : ∀ {F : Fin n → Prop}, F a → (∀ j, j ≠ l → j ≠ a → F j) → ∀ j, j ≠ l → F j := fun {F} h1 h2 j hj => by
    by_cases ha : j = a
    · rw [ha]; exact h1
    · exact h2 j hj ha
  have A : HomeOneAcc col x (homeOneCap x y' l) e l Ξ := by
    refine ⟨⟨Ξ, ∅, a, k, ⟨by linarith, by simp, Finset.notMem_empty l, fun h => by omega, fun h => by omega, ?_, fun j j1 j2 _ => .inl ?_, ?_, fun _ => .inr fun j j1 j2 _ => ?_, ?_, .inr ⟨T.al, k1, k2, ⟨x l, hs, Fl.self h0⟩, ?_, ?_, fun j j1 j2 => ?_⟩⟩, fun j j1 j2 => .inl ?_, fun h => absurd h h0⟩,
      .inr ⟨a, ⟨T.al, by linarith [ca.1.2], ?_, ?_⟩, S.near, ?_⟩, ?_⟩
    · exact cases (F := fun j => Ξ - 5 / 2 ≤ (homeOneCap x y' l j).2 ∧ (homeOneCap x y' l j).2 ≤ (x j).2 ∧ (x j).2 ≤ Ξ) (by rw [wa]; exact ⟨by linarith, z3, r2⟩) fun j j1 j2 =>
        ⟨by linarith [(wo j j1 j2).1], (wo j j1 j2).2, (lev j j1 j2).le⟩
    · linarith [(wo j j1 j2).1]
    · rw [wl]; exact ⟨f2.le, by linarith⟩
    · linarith [(wo j j1 j2).1]
    · intro h
      rw [wl] at h ⊢
      refine (S.bk h).imp_right (Or.imp (fun ⟨h1, j, j1, _, j2⟩ => ⟨h1, j, j1, j2⟩) fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩)
    · rw [wl]; exact hO
    · rw [wa]; exact z2'
    · rw [S.near] at j2; exact absurd (one_of C j1) (not_le.2 j2)
    · linarith [(wo j j1 j2).1]
    · refine cases (F := fun b => (homeOneCap x y' l b).2 ≤ Ξ - 1 / 2 → rowOf col Ξ b < (x b).2 → ∀ j, j ≠ l → |(x j).1| < |(x b).1| → (x j).2 ≤ rowOf col Ξ j) (fun _ _ j j1 j2 => ?_) fun j j1 j2 h => ?_
      · rw [S.near] at j2; exact absurd (one_of C j1) (not_le.2 j2)
      · linarith [(wo j j1 j2).1]
    · rw [wl]
      refine cases (F := fun b => |(x b).1| = 1 → (homeOneCap x y' l b).2 ≤ Ξ - 1 / 2 → rowOf col Ξ b < (x b).2 → Out (x l) (y l) (fun _ : Fin n => False) x ∧ (0 < (x l).1 * (x b).1 ∨ (x b).2 ≤ Ξ - 1 / 2)) (fun _ _ _ => ⟨hO, .inr (by linarith [ca.1.2])⟩) fun j j1 j2 _ h => ?_
      linarith [(wo j j1 j2).1]
    · rw [wa]; linarith [ca.1.2]
    · rw [wl]; constructor <;> linarith [S.deep]
  refine ⟨Ξ, ?_⟩
  by_cases hc : ∃ r, r ≠ l ∧ (x r).2 < (y' r).2
  · obtain ⟨r, h1, h2⟩ := hc
    right
    have ra : ∀ j, (x j).2 < (y' j).2 → j ≠ a := fun j h h' => by rw [h'] at h; exact absurd z3 (not_le.2 h)
    refine ⟨r, ⟨hΞ.1, by linarith⟩, A, ⟨by linarith [S.deep], by rw [hl]; exact S.deep⟩, S.near, h1, h2, fun j j1 j2 => ?_⟩
    have ja := ra j j2
    have ra := ra r h2
    rw [hy j ja] at j2 ⊢
    rw [hy r ra] at h2
    refine ⟨lev j j1 ja, by linarith [(rest j j1 ja).2.2], ?_, T.oth j j1 ja⟩
    rcases S.pr j r j1 ja h1 ra j2 h2 with h | h | h
    · exact h
    · rw [lev r h1 ra, ← lev j j1 ja] at h; exact absurd h (not_le.2 j2)
    · rw [lev j j1 ja, ← lev r h1 ra] at h; exact absurd h (not_le.2 h2)
  · left
    push Not at hc
    have : homeOneCap x y' l = y' := funext fun j => by
      by_cases hj : j = l
      · rw [hj, homeOneCap_l]
      · exact homeOneCap_le (hc j hj)
    rw [← this]; exact A

end rise

section riserun

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l a r : Fin n} {ρ v Ξ d : ℝ} {b T u : ℕ} {E : ℕ → ℕ → ℕ → Prop}

/-- **While followers rise after the call**: within one epoch one of them comes above the level, and then the run ends. -/
theorem HomeOneRun.rise (H : HomeOneRun col x y e l a d b T E) (hu : b ≤ u) (R : HomeOneRise col (x u) (y u) e l a r ρ Ξ) (hE : E 3 u T) : False := by
  obtain ⟨v, e1, e2⟩ := H.ad 1 (q := 2) hE
  have l2 := H.le e2
  obtain ⟨p, p1, p2, p3, -⟩ := H.lk hu e1 r
  have := persist (T := p) (P := fun t => HomeOneRise col (x t) (y t) e l a r ρ Ξ) R (fun t h1 h2 R => by
    have C := H.fx t (by omega)
    have C' := H.fx (t + 1) (by omega)
    obtain ⟨h3, h4⟩ := R.bd C
    have go := (H.go ρ t (by omega) (by omega) h3 h4).2
    rcases H.ev t (by omega) with ⟨g1, g2⟩ | ⟨g, g1, g2, g3, g4⟩
    · rcases R.move C (by rw [← g1]; exact C') H.tm.al g2 with h | ⟨r', R', h⟩
      · rw [g1]; exact h
      · refine (H.dead (u := t + 1) (r := r') (ρ := ρ) (V := Ξ) (by omega) ?_ h (H.er (by omega) e2)).elim
        rw [g1]
        exact (R'.pre H.tm C (by have := H.h33; omega)).move C (by rw [← g1]; exact C') g2
    · rw [g2] at C' ⊢
      exact R.look C C' H.c2 H.pos go g1 g3 g4) p p1 le_rfl
  have h := this.up
  rw [p3] at h; exact lt_irrefl _ h

/-- **After the leader has left the middle column the run ends.** -/
theorem HomeOneRun.off {K : ℕ} (H : HomeOneRun col x y e l a d b T E) (hu : b ≤ u) (S : HomeOneOff (x u) (y u) l a a ρ v) (hK : 3 ≤ K)
    (en : ∀ ρ t, b ≤ t → t ≤ T → HomeOneAcc col (x t) (y t) e l ρ → HomeOneRead col (x t) l → ¬ E K t T) (hE : E (2 + (homeOneCount n d + K)) u T) : False := by
  obtain ⟨w, e1, e2⟩ := H.ad _ hE
  have l2 := H.le e2
  obtain ⟨t, t1, t2, S', h1, h2, h3, h4, h5⟩ := H.call hu l2 S e1
  have C := H.fx t (by omega)
  have h33 := H.h33
  have go := (H.go ρ t (by omega) (by omega) S'.bd (S'.settled C)).2
  obtain ⟨Ξ, A | ⟨r, R⟩⟩ := S'.start H.tm C H.c2 (by omega) go h2 h3 h4 h5
  · exact H.count (u := t + 1) (by omega) (by rw [h1]; exact A) (fun t => en Ξ t) (H.er t2 e2)
  · exact H.rise (u := t + 1) (by omega) (by rw [h1]; exact R) (H.er t2 (H.fe e2 (by omega)))

/-- **From the state on the middle column the run ends.** -/
theorem HomeOneRun.mid {K : ℕ} (H : HomeOneRun col x y e l a d b T E) (hu : b ≤ u) (S : HomeOneMid (x u) (y u) l a ρ v) (hK : 3 ≤ K)
    (en : ∀ ρ t, b ≤ t → t ≤ T → HomeOneAcc col (x t) (y t) e l ρ → HomeOneRead col (x t) l → ¬ E K t T) (hE : E ((homeOneStay n d + 1) + (2 + (homeOneCount n d + K))) u T) : False := by
  obtain ⟨w, e1, e2⟩ := H.ad _ hE
  have l2 := H.le e2
  obtain ⟨t, t1, t2, S', h0⟩ := H.leaves hu l2 S e1
  have C := H.fx t (by omega)
  have C' := H.fx (t + 1) (by omega)
  rcases H.ev t (by omega) with ⟨h3, h4⟩ | ⟨g, -, h4, -⟩
  · rw [h3] at C'
    exact H.off (u := t + 1) (by omega) (by rw [h3]; exact S'.leave H.tm C C' h4 h0) hK en (H.er t2 e2)
  · rw [h4] at h0; exact h0 S'.mid

end riserun

section first

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l i a g q j₀ : Fin n} {ρ V M d : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **What the leader does on the middle column**: it does not rise; and if its target is `2/5` or more beside the column, then the target is at its height, and a follower is more than `3/4` lower or the leader is `6` below `ρ`. -/
def HomeOneSink (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop := (x l).1 = 0 → (y l).2 ≤ (x l).2 ∧
  (|(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ ((∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 3 / 4) ∨ ((x l).2 ≤ ρ - 6 ∧ |(y l).1| ≤ 2 / 5))))

theorem HomeOneSink.move (S : HomeOneSink x y l ρ) (sd : 0 ≤ (x l).1 * (y l).1) (hf : ∀ j, j ≠ l → (y j).2 ≤ (x j).2) (h : Mv x y x') : HomeOneSink x' y l ρ := fun h0' => by
  obtain ⟨β, b0, b1, hβ⟩ := id h l
  have e1 : (x' l).1 = (1 - β) * (x l).1 + β * (y l).1 := by rw [hβ]; unfold partWay; simp only; ring
  have z0 : |(0 : ℝ)| < 2 / 5 := by rw [abs_zero]; norm_num
  by_cases h0 : (x l).1 = 0
  · obtain ⟨s1, s2⟩ := S h0
    have wl := (homeOne_way h l).2 s1
    refine ⟨wl.1, ?_⟩
    by_cases hy : (y l).1 = 0
    · left; rw [hy]; exact z0
    · have hb : β = 0 := by
        rw [h0, mul_zero, zero_add] at e1
        exact (mul_eq_zero.1 (e1.symm.trans h0')).resolve_right hy
      have hx : x' l = x l := by rw [hβ, hb]; unfold partWay; ext <;> simp
      rw [hx]
      exact s2.imp_right fun ⟨h1, h2⟩ => ⟨h1, h2.imp_left fun ⟨j, j1, j2⟩ => ⟨j, j1, ((homeOne_way h j).2 (hf j j1)).2.trans_lt j2⟩⟩
  · have hb : β = 1 ∧ (y l).1 = 0 := by
      rw [e1] at h0'
      have h2 : ((1 - β) * (x l).1 + β * (y l).1) * (x l).1 = 0 := by rw [h0', zero_mul]
      have h3 : (1 - β) * (x l).1 ^ 2 + β * ((x l).1 * (y l).1) = 0 := by linarith [h2, (by ring : ((1 - β) * (x l).1 + β * (y l).1) * (x l).1 = (1 - β) * (x l).1 ^ 2 + β * ((x l).1 * (y l).1))]
      have h4 : (1 - β) * (x l).1 ^ 2 = 0 := by linarith [mul_nonneg (sub_nonneg.2 b1) (sq_nonneg (x l).1), mul_nonneg b0 sd]
      have h5 : β = 1 := by have := (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 h0); linarith
      refine ⟨h5, ?_⟩
      rw [h5, sub_self, zero_mul, zero_add, one_mul] at h0'; exact h0'
    have hx : x' l = y l := by rw [hβ, hb.1]; unfold partWay; ext <;> simp
    rw [hx]
    exact ⟨le_rfl, .inl (by rw [hb.2]; exact z0)⟩

/-- **The leader looks** and does not see a pattern of all followers. -/
theorem homeOne_sinks (T : HomeOneTeam col l a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h9 : 9 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l d (y' l)) (hx : ∀ j, j ≠ l → (x j).2 ≤ ρ)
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
    · refine .inr ⟨h1, h2.imp_right fun ⟨h3, h4⟩ => ⟨?_, h4⟩⟩
      linarith [h3 a T.al, hx a T.al]
    · refine (K.bk (.inl hlt.le)).imp_right ?_
      rintro (⟨h1, j, j1, j2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, .inl ⟨j, j1, gap hS j j1 j2⟩⟩
      · refine ⟨h2, .inr ⟨?_, h1.le⟩⟩
        have := h3 a T.al
        rw [c2] at this; push_cast at this; linarith [hx a T.al]
  · rcases hSd with h | ⟨-, ⟨M, h, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩⟩
    · rw [h]; exact ⟨le_rfl, .inl hlt⟩
    · exact absurd ⟨M, h⟩ (hP h0)
    · have hl := low hS
      have eΞ : Ξ = (x l).2 := by
        obtain ⟨p, p1, p2⟩ : ∃ p, p ≠ l ∧ p ≠ a := by
          obtain ⟨p, p1, p2, -⟩ := homeLeft_other (by omega : 5 ≤ n) l a a a
          exact ⟨p, p1, p2⟩
        have u1 := hl a T.al
        have u2 := hl p p1
        have u3 := hG a T.al
        have u4 := hG p p1
        unfold Gd at u1 u2 u3 u4
        rw [row_eq, T.a2] at u1 u3
        rw [row_eq, T.one p1 p2] at u2 u4
        rcases u1 with h | h <;> rcases u2 with h' | h' <;> rcases u3 with h'' | h'' <;> rcases u4 with h''' | h''' <;> linarith
      rcases h with ⟨-, -, q, hq, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · obtain ⟨-, r2, r3, r4⟩ := C.ray hq b0 b1 h
        exact ⟨by rw [← eΞ]; exact r3, .inl (r4.trans_lt (by norm_num))⟩
      · exact absurd h0 h
      · have : y' l = x l := by
          rw [h, eΞ, show ((0 : ℝ), (x l).2) = x l from Prod.ext h0.symm rfl]; unfold partWay; ext <;> simp
        rw [this]; exact ⟨le_rfl, .inl hlt⟩

/-- **The state `HomecomingLeft` in a team with one follower of the last rank**: if an unpaid follower `j₀` of the pattern of all followers but `i` has an old target, then `i` is on its row or lower, or the state is `HomeOneMid`. -/
theorem homeOne_first (T : HomeOneTeam col l a) (I : StopAcc col x y e l ρ V P q k) (W : ElevenStrict col x y l V q) (S : Sides col x y l ρ) (D : HomeOneSink x y l ρ) (C : Fix col x y e l) (h0 : (x l).1 = 0)
    (deep : ρ - 43 / 5 ≤ (y l).2) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) (L : HomecomingLeft col x y l i a ρ) (a1 : j₀ ≠ l) (a2 : j₀ ≠ i) (a4 : ρ - 1 / 10 ≤ (y j₀).2) :
    (i ≠ l ∧ (x i).2 ≤ rowOf col ρ i) ∨ ∃ v, HomeOneMid x y l a ρ v := by
  by_cases hi : i ≠ l ∧ (x i).2 ≤ rowOf col ρ i
  · exact .inl hi
  right
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  have ql := level_mid I h0
  obtain ⟨ca, cr⟩ := L.call
  have hja : j₀ ≠ a := fun h => by rw [← h] at ca; linarith
  obtain ⟨m1, m2⟩ := hP.1 j₀ ⟨a1, a2⟩
  rw [T.one a1 hja] at m1 m2
  obtain ⟨-, f2, -⟩ := I.fo j₀ a1
  have l0 := L.low j₀ a1
  have only : ∀ j, j ≠ l → j ≠ a → ¬ Cl col x y ρ j := fun j j1 j2 h => by
    by_cases hj : |(x j).1| = 1
    · refine (S.two a j L.ne.1 j1 L.call h L.near ?_).off h0
      exact (abs_eq_abs.1 (hj.trans L.near.symm)).resolve_left fun h => j2 (same_col C.hc (C.inn j1) (C.inn L.ne.1) h)
    · have := S.nr j j1 h a L.ne.1 (by rw [L.near]; exact lt_of_le_of_ne (one_of C j1) (Ne.symm hj))
      linarith
  have hv : ∀ j, j ≠ l → (x j).2 ≤ min V (ρ - 1 / 12) := fun j hj => le_min (I.fo j hj).2.2 (L.low j hj)
  have v1 : min V (ρ - 1 / 12) ≤ V := min_le_left _ _
  have up : ∀ j, j ≠ l → j ≠ a → rowOf col ρ j < (x j).2 := fun j j1 j2 => by
    by_cases hji : j = i
    · subst hji; exact not_le.1 fun h => hi ⟨j1, h⟩
    · have := (hP.1 j ⟨j1, hji⟩).1
      rw [T.one j1 j2] at this
      rw [row_eq, T.one j1 j2]; linarith
  have old : ∀ j, j ≠ l → j ≠ a → ρ - 1 / 10 ≤ (y j).2 := fun j j1 j2 => not_lt.1 fun h => only j j1 j2 ⟨h, up j j1 j2⟩
  have fo : ∀ j, j ≠ l → (y j).2 ≤ (x j).2 := fun j hj => (I.fo j hj).2.1
  obtain ⟨d1, d2⟩ := D h0
  have xa : (x a).2 ≤ ρ - 5 / 6 := by
    have := (hP.1 a L.ne).2
    rw [T.a2] at this; linarith
  have ya : min V (ρ - 1 / 12) - 5 / 2 < (y a).2 := by
    rcases W a L.ne.1 (by rw [ql]; exact L.ne.1) with h | h
    · linarith
    · have := h.2
      rw [row_eq, T.a2] at this
      rw [row_eq, T.a2] at cr
      linarith
  have xl := I.xl.1
  refine ⟨min V (ρ - 1 / 12), ⟨⟨le_min hlv (by linarith), min_le_right _ _⟩, xl, fun j j1 j2 => ⟨(old j j1 j2).trans (fo j j1), hv j j1⟩, L.near, ya.trans_le (fo a L.ne.1), xa⟩, h0, d1, deep, d2.imp_right fun ⟨h1, h2⟩ => ⟨h1, h2.imp_left fun ⟨j, j1, j2⟩ => ?_⟩,
    fun j j1 j2 => ⟨old j j1 j2, (fo j j1).trans (hv j j1)⟩, ⟨ya, (fo a L.ne.1).trans xa⟩, fun h => absurd (fo a L.ne.1) (not_le.2 h), fun j g j1 _ _ _ h => absurd (fo j j1) (not_le.2 h)⟩
  have hja : j = a := by
    by_contra hja
    linarith [old j j1 hja, fo j j1]
  rw [hja] at j2
  exact ⟨j2, (fo a L.ne.1).trans_lt j2⟩

end first

section run

open SevenOddEnter (Entry Soon NearRow)
open SevenRowRest (Dropped)
open SevenOddPerSize

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l h : Fin w.1.n} {s t₀ t T : ℕ}

/-- The number of epochs from a pattern that is read to the end. -/
def homeOneFin (n : ℕ) (d : ℝ) : ℕ := 7 + (2 + SevenOddEqual.time n d)

/-- **The number of epochs from the first final phase to the end**, for `n` robots and the least step `d` in grid units. -/
def homeOneTime (n : ℕ) (d : ℝ) : ℕ := (homeOneStay n d + 1) + (2 + (homeOneCount n d + homeOneFin n d))

/-- **Alternative (B) of `SevenOddHomeLeft.homeLeft_one` ends**: from the state `HomecomingLeft` at the first final phase, the follower `h` called, the run ends within `homeOneTime` epochs, if the phase is a pattern of all followers but `i ≠ h`. -/
theorem homeOne_left_ends {i : Fin w.1.n} {M : ℝ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h33 : 33 ≤ w.1.n) (c2 : (palette w.1.col).card = 2) (hl' : h ≠ l) (hc : w.1.col h = w.1.col l) (hu : ∀ j, j ≠ l → j ≠ h → w.1.col j ≠ w.1.col l)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (h0 : (plc r α c t l).1 = 0) (hP : Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) M) (hi : i ≠ h)
    (hE : r.EpochsBetween (homeOneTime w.1.n (δ / α)) t T) : ∃ Y, Soon r α c Y t T := by
  have h2 := perSize_differ c2.ge
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, H⟩ := homecoming_account hδ hr ho hn h2 c2 hEn hl hs hD
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have ev : ∀ t, t₀ ≤ t → Ev w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) (δ / α) := fun t h => event hδ hr hn h2 (sy t (hs.trans h))
  obtain ⟨C, ⟨u, u1, u2, h'⟩ | ⟨S, V, P, q, k, I, W, D⟩⟩ := H t ht
  · exact absurd h' (not_or.2 (hno u u1 u2))
  have rh : rr w.1.col h = rr w.1.col l := by unfold rr; rw [hc]
  have rk : ∀ j, j ≠ l → j ≠ h → rr w.1.col j ≠ rr w.1.col h := fun j j1 j2 hj => hu j j1 j2 (SevenSpanMid.rr_col (hj.trans rh))
  have r1 : ∀ j, 1 ≤ rr w.1.col j := fun j => rk_pos (mem_palette _ j)
  have r2 : ∀ j, rr w.1.col j ≤ 2 := fun j => by rw [← c2]; exact rk_le _ _
  obtain ⟨g, g1, g2, g3, -⟩ := homeLeft_other hn l h i i
  have hfin : r.EpochsBetween (homeOneFin w.1.n (δ / α)) t T := epochs_fewer hE (by unfold homeOneTime; omega)
  obtain ⟨ql, h''⟩ := homecoming_rest ⟨h, g, hl', Ne.symm hi, g1, g3, (rk g g1 g2).symm⟩ I S C c2 h0 hP
  by_cases hj : ∃ j, j ≠ l ∧ j ≠ i ∧ j ∉ P ∧ ρ - 1 / 10 ≤ (tgt r α c t j).2
  swap
  · exact homeLeft_fin hδ hr ho (by omega) h2 c2 hEn (hs.trans ht) C I W D h0 hP ql (fun j j1 j2 j3 => (I.gd j j1 (by rw [ql]; exact j1) j3).resolve_left fun h => hj ⟨j, j1, j2, j3, h⟩) hfin
  obtain ⟨a, L⟩ : ∃ a, HomecomingLeft w.1.col (plc r α c t) (tgt r α c t) l i a ρ := by
    rcases h'' with all | h''
    · exfalso
      obtain ⟨j, j1, j2, j3, j4⟩ := hj
      obtain ⟨d1, d2⟩ := all j j1 j2 j3
      rw [d1, d2, row_eq] at j4
      linarith [rr_one w.1.col j, I.top C]
    · exact h''
  have ha : a = h := by
    by_contra ha
    obtain ⟨j, j1, j2, j3, j4⟩ := homeLeft_other hn l h i a
    have t1 := L.first j j1 j3 j4
    have t2 := rk j j1 j2
    have t3 := rk a L.ne.1 ha
    have := L.last
    have := r1 h; have := r2 h
    omega
  subst ha
  have TT : HomeOneTeam w.1.col l a := ⟨hl', L.last, by rw [← rh]; exact L.last, fun j j1 j2 => by have := rk j j1 j2; have := r1 j; have := r2 j; have := L.last; omega⟩
  have hd : 0 < δ / α := div_pos hδ hα
  -- the leader before this phase
  have old : ∀ u, t₀ ≤ u → u ≤ t → (ρ - 43 / 5 ≤ (plc r α c u l).2 ∧ ρ - 43 / 5 ≤ (tgt r α c u l).2) ∧ HomeOneSink (plc r α c u) (tgt r α c u) l ρ := by
    refine persist (T := t) (P := fun u => (ρ - 43 / 5 ≤ (plc r α c u l).2 ∧ ρ - 43 / 5 ≤ (tgt r α c u l).2) ∧ HomeOneSink (plc r α c u) (tgt r α c u) l ρ) ?_ fun u hu' hut ⟨⟨b1, b2⟩, Z⟩ => ?_
    · have C₀ := (H t₀ le_rfl).1
      obtain ⟨d1, d2⟩ := hD.1.lead l C₀.hl
      have d1 : (plc r α c t₀ l).2 = ρ := d1
      have d2 : (tgt r α c t₀ l).2 = ρ := d2
      have d3 : tgt r α c t₀ l = plc r α c t₀ l := (hD.2 l C₀.hl).1
      refine ⟨by rw [d1, d2]; constructor <;> linarith, fun h => ?_⟩
      rw [d3, h, abs_zero]; exact ⟨le_rfl, .inl (by norm_num)⟩
    · obtain ⟨n1, n2⟩ := hno u hu' hut
      obtain ⟨C, ⟨u', u1, u2, h⟩ | ⟨-, V, P, q, k, I, -⟩⟩ := H u hu'
      · exact absurd h (not_or.2 (hno u' u1 (by omega)))
      have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c u)) h := fun hW => n1 (.inr (.inl (I.settled C hW)))
      rcases ev u hu' with ⟨g1, g2⟩ | ⟨i, g1, g2, g3, g4⟩
      · rw [g1]; exact ⟨⟨g2.ge b1 b2, b2⟩, Z.move (I.sides C).1 (fun j hj => (I.fo j hj).2.1) g2⟩
      · rw [g2]
        by_cases hi : i = l
        · subst hi
          exact ⟨⟨b1, stop_deep (fun j hj => by obtain ⟨f1, f2, -⟩ := I.fo j hj; linarith [I.lv]) C c2 n2 hW g4 b1⟩,
            homeOne_sinks TT C c2 (by omega) hW g4 (fun j hj => (I.fo j hj).2.2.trans (I.top C)) fun h0 ⟨M, h⟩ => n2 ⟨h0, i, M, h.mono fun j hj => hj.1⟩⟩
        · have e1 := g3 l (Ne.symm hi)
          refine ⟨⟨b1, by rw [e1]; exact b2⟩, ?_⟩
          unfold HomeOneSink; rw [e1]; exact Z
  obtain ⟨⟨b1, b2⟩, Z⟩ := old t ht le_rfl
  obtain ⟨j₀, a1, a2, a3, a4⟩ := hj
  by_contra hN
  push Not at hN
  have R : HomeOneRun w.1.col (plc r α c) (tgt r α c) e l a (δ / α) t T (fun k s t => r.EpochsBetween k s t) := by
    refine ⟨hd, c2, h33, TT, fun u hu => (H u (ht.trans hu)).1, fun u hu => ev u (ht.trans hu), fun ρ u u1 u2 B hW => ?_, fun p => epochs_add p, epochs_le, fun h h' => epochs_earlier h h', fun h h' => epochs_fewer h h', fun {u v} hu h i => ?_⟩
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
  have en : ∀ ρ u, t ≤ u → u ≤ T → HomeOneAcc w.1.col (plc r α c u) (tgt r α c u) e l ρ → HomeOneRead w.1.col (plc r α c u) l → ¬ r.EpochsBetween (homeOneFin w.1.n (δ / α)) u T := fun ρ u u1 u2 A hR hE => by
    obtain ⟨⟨V, P, q, k, I, W, D⟩, Wt, -⟩ := A
    have C := (H u (ht.trans u1)).1
    obtain ⟨i, M, hP, h⟩ := homeOne_real (e := e) (y := tgt r α c u) Wt hR
    obtain ⟨ql, all⟩ := h V P q k I
    obtain ⟨Y, u', g1, g2, h⟩ := homeLeft_fin hδ hr ho (by omega) h2 c2 hEn (hs.trans (ht.trans u1)) C I W D hR.1 hP ql all hE
    exact hN Y ⟨u', u1.trans g1, g2, h⟩
  rcases homeOne_first TT I W S Z C h0 b2 hP L a1 a2 a4 with ⟨i1, i2⟩ | ⟨v, S₀⟩
  · exact R.count le_rfl ⟨⟨V, P, q, k, I, W, D⟩, .inl ⟨i, i1, i2⟩, b1, b2⟩ (fun u => en ρ u) (epochs_fewer hE (by unfold homeOneTime; omega))
  · exact R.mid le_rfl S₀ (by unfold homeOneFin; omega) en hE

/-- **Only the follower `h` has the colour of the leader, every odd `n ≥ 33`**: from the first `LastPhase` the run ends within `homeOneTime` epochs, or this phase is a pattern of all followers but `h`.  The second alternative of `SevenOddHomeLeft.homeLeft_one` that is left there,
the leader and `h` of the last rank in the state `HomecomingLeft`, ends. -/
theorem homeOne_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h33 : 33 ≤ w.1.n) (c2 : (palette w.1.col).card = 2) (hl' : h ≠ l) (hc : w.1.col h = w.1.col l) (hu : ∀ j, j ≠ l → j ≠ h → w.1.col j ≠ w.1.col l)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (homeOneTime w.1.n (δ / α)) t T) :
    (∃ Y, Soon r α c Y t T) ∨ ∃ M, Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ h) M := by
  obtain ⟨h0, i, M, hP⟩ := id hL
  by_cases hi : i = h
  · exact .inr ⟨M, hi ▸ hP⟩
  · exact .inl (homeOne_left_ends hδ hr ho h33 c2 hl' hc hu hEn hl hs hD ht hno h0 hP hi hE)

end run

end SevenOddHomeOne

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
