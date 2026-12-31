module

public import MobilityMatters.Survey.Separation.Async.SevenLastStart

@[expose] public section

/-!
# Even teams: a last step with moves still pending

Hub task 7661, after 7657 (`SevenLastStart.lean`); amended in 7698, whose file `SevenLastCross.lean` makes case D below smaller.  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result:
none of the items (1) to (3) of the task is proved in full.**

A **last step** (`SevenLooseInner.LastStep`) is of the first kind if a follower `g` gets a new target while all leaders are exactly on their base columns, and of the second kind if a leader on
its base column has a good view and gets a new target on this column.  `SevenLastStart.over_of_restStep` ends the start if all robots rest at that time.  Here some have old targets.

## Results

1. **At the first last step after `LooseOrder`** (`over_or_first`) `SevenLooseReturn.Loose` still holds, at this time itself: no old target of a follower is above its place.
   `SevenLooseInner.kept_through` gives its facts only up to `outEpochs N` epochs earlier.
2. **`LooseOrder` holds up to the first last step, and at this step itself** (`order_upto`, `order_at`), unless a leader has its target outside then.
3. **Any number of followers with wrong old targets** (`over_of_far`): the start is over within `J + N + 5` epochs if one of these targets is at least `3/4` off its row and, beside the
   followers with wrong targets, there are three that `Tame` allows, and the state is `Barred`: these have two colours, **or** some leader is, with its target, under the rows of all of them,
   **or** some follower of `M` is `Aside`: its place and target are on the same side of the rows of the others, and of its own row in a service on such a row.
   This is `SevenLastFalls.over_of_lost` for a set `M` in place of one follower, and with two more reasons why no service begins.
4. **For a last step of the first kind**: `over_of_foreignCall` (`g` takes a foreign colour for its own) and `over_of_trueCall` (it reads its true colour, and some old target is at least `3/4`
   below its row), both with any number of old targets.
5. **One follower `f` with an old target, `n ≥ 8`** (`over_of_onePending`): the start is over in time, wherever this target is and whatever colour `g` takes for its own, if the targets of the
   leaders are on their base columns and either the followers beside `f` and `g` have two colours, or some leader is under all of them (`UnderLeader`) and the colours of the leaders are `Present`.
   In general (`over_of_oneRead`) it is enough that the state is `Barred` for what `g` reads; if it is not, `Crosses` holds (`crosses_of`).
6. **The leader of the half of a pending follower** (`hangs_or_wrong`): it is more than `3/4` above some follower, with its target, or the follower was called for a wrong rank.
7. **What is left from `LooseOrder`** (`over_or_left`), `n ≥ 8`: four named cases, in the list below.

## Why

* A follower that moves reads the level `Ξ` rightly as long as one follower outside `M` calls nobody; of three at least one does so (`Crowd.free`), since each leader has one closest follower.
  So those outside `M` stay near their rows (`tame_look`), and one in `M` stays at its height, or near a row that is near this height (`wild_look`).
* **A leader under the others.**  In a service all leaders on their base columns are at the level `X`, and a follower that is exactly on its row under `Ξ` is at `X`, or `X = Ξ`.  A leader under
  the rows of the followers outside `M` is at neither height, so no service begins (`good_final`) and there is no homecoming (`Ring.no_home`).  It stays under them (`Ring.sunken_next`): a bad
  view does not lift it, and a final view does not if its colour is `Present`.
* **A follower that is `Aside`.**  If the followers outside `M` have one row `R` under `Ξ`, a service has the level `R` or `Ξ`.  At the level `R` each follower is on `R` or on its own row under
  `R`, and a follower that is `Aside` is on neither (`good_final`, third case); at the level `Ξ` all are on their rows and the view is final.  It stays `Aside` (`Ring.aside_next`): a new target is
  within `1/4` of a row under `Ξ` that is within `1/4` of its place, and the rows under `Ξ` and under `R` are `1/2` apart (`band_near`).
* Two followers of different colours near their rows exclude every view of a service while both leaders are on their base columns (`good_final`); a follower `3/4` off its row excludes every view
  of a final phase (`no_good`).  So one epoch later no leader has a good view, each of its looks brings it down by a least move (`Ring.falls`), and this ends the start (`Ring.falls_end`).
* **The quantity that falls** is the target height of a leader.  An old target is at most `κ + 1/2` below its place (`depth`), which bounds the number of these looks.

## Status

`D : Duo` is an admitted run of an even team with its two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each follower.  *Sizes* are `hN` and
`hJ`, lower bounds for `N` and `J`.  *Home* is `hb`: all leaders are on their base columns, and so are their targets.  *Epochs* is `hE`: that many epochs follow, up to `T`; the conclusion is
`Over` at some time `u ≤ T`, which may be before `t`.  *Sink* is `AllSink`: no target of a follower is above its place.  `V : Views`: what `g` reads.  *Crowd*: three followers outside `M`.
*Barred*: `bar`, two colours outside `M`, or `Present` and a leader `Sunken`, or a follower of `M` that is `Aside`.  *Team*, *even*, *home*: a team in one view, `n` even, the leaders on their base columns.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_far`** | `D`, `6 ≤ n`, Frame, Low, Sizes, Home, `hM` (`M` are followers), Crowd, Barred, `hK` (the followers outside `M` are `Tame`, places and targets), `hf`, `far` (one target in `M` is `3/4` off its row), `hD` (those in `M` at most `D₀`), `low` (places and targets of `M` more than `1/4` below `Ξ`), Epochs (`J + N + 5`) | PROVED here, over time |
| **`over_of_foreignCall`** | `D`, `6 ≤ n`, Frame, Low, Sizes, Home, Sink, `hl` (`g` looks), `V`, `ha` (a foreign colour), `hg` (`g` in `M`), `hM`, Crowd, Barred, `old` (targets outside `M` are `Tame`), Epochs (`J + N + 5`) | PROVED here, over time |
| **`over_of_trueCall`** | the same with the true colour in `V`, `hg` (`g` is a follower), and `hf`, `far` (one target in `M` at least `3/4` below its row) in place of `ha` | PROVED here, over time |
| **`over_of_onePending`** | `D`, `8 ≤ n`, Frame, Low, Sizes, Home, `hc` (`g` is called), `hf`, `rest` (all followers but `f` rest), `sink`, `two` (two colours beside `f` and `g`, or `Present` and `UnderLeader`), Epochs (`oneEpochs`) | PROVED here, over time |
| **`over_of_oneRead`** | as `over_of_onePending`, with `bar` in place of `two`: `Barred` for `M = {f, g}` and for all `a`, `X` that `g` can read; if `a` is the colour of `g`, asked only when `Present` holds and the target of `f` is `3/4` below its row | PROVED here, over time |
| **`crosses_of`** | `D`, `8 ≤ n`, `hb` (the leaders on their base columns), `hc` (`g` is called), `sink`, `V`, `far` (as in `over_of_oneRead`), `bar` (not `Barred`): then `Crosses` | PROVED here, one state |
| **`over_or_first`** | `D`, `6 ≤ n`, Frame, Low, Sizes, `K : LooseOrder`, Epochs (`boundLast + haltEpochs + N + 3 + k`): over, or a first last step with `Loose`, and `k` epochs left | PROVED here, over time |
| **`over_or_left`** | `D`, `8 ≤ n`, Frame, Low, Sizes, `K : LooseOrder`, Epochs (`leftEpochs`): over, or one of the four cases below | PROVED here, over time |
| `order_upto`, `order_at` | `D`, `6 ≤ n`, Frame, Low, `hN`, `hO` (open up to `T`), `K : LooseOrder` at `s`, `st : s ≤ t`, `first` (no last step before `t`), `h1`, `h2` (no target of a leader outside at `t`), Epochs (`outEpochs`): `LooseOrder` from `s` to `t`, for the first also `Indoors`; at `t` | PROVED here, over time |
| `hangs_or_wrong` | `D`, `6 ≤ n`, `J : Indoors`, `K : HalfKept`, `h1` (the leader of the half on its base column), `hf`, `old`, `sink` (`f` of this half has a target below its place) | PROVED here, one state |
| `order_of_rest` | `D`, `6 ≤ n`, all robots rest, no leader outside: `LooseOrder` | PROVED here, one state |
| `depth` | `O : Opn`, `g` a follower, `t ≤ T` | PROVED here, over time |
| `crowd_eight`, `barred_of_under`, `fit_views`, `tame_fit` | `D`, `8 ≤ n`; for the second `D`, Team, Crowd, `Present`, those outside `M` `Tame`, a leader under them; a true reading of `g`; a height that `SevenHaltSix.Fit` allows | PROVED here, one state |
| `SameBand.same`, `SameBand.ne`, `SameBand.mix`, `cross_of`, `band_near`, `SameBand.look`, `Aside.ne` | numbers and rows only; `B < A` for `ne`, `q ≤ p` for `cross_of`, two heights near the row of a colour that `k` does not have for `band_near`, `Lost` for `look`, `Aside` for the last | PROVED here |
| `First.same`, `Tame.same`, `Tame.mix`, `Tame.free`, `tame_views`, `Crowd.free` | Team (not for `mix`, `free`, `tame_views`); a reading of a follower of `M` for `tame_views`; Crowd and even for the last | PROVED here, one state |
| `tame_look`, `wild_look` | Team, even, Crowd, home, a look of a follower outside `M`, or in `M`; those outside `M` are `Tame`; for the second `Lost` and `hlow` | PROVED here, one look |
| `final_zero` | Team, even, Crowd, a leader, a final view | PROVED here, one view |
| `good_final`, `no_good` | Team, home, `Shut`, `free` (one follower outside `M` on its row), those outside `M` within `1/4` of their rows, those in `M` below `Ξ - 1/4`, a leader, for the first a good view; for the second even, Crowd and one follower `3/4` off its row | PROVED here, one view |
| `Ring.inner_at`, `inner_back`, `crowd_at`, `one`, `no_home`, `home_at`, `shut_at`, `good_look`, `sunken_next`, `aside_next`, `bar_next`, `rim_next`, `home_or_stay`, `next` | `A : Ring`, `S : Scatter` (not for the first four), `t ≤ T`; both leaders on their base columns for `home_at` and `shut_at`; a good view for `good_look`; `Present` and `Sunken` for `sunken_next`; `Aside` for `aside_next` | PROVED here, one event |
| `Ring.keeps`, `lost_keeps`, `column`, `falls`, `falls_end` | `A : Ring`, `S : Scatter`; for `falls` and `falls_end` all of `M` have landed; Epochs | PROVED here, over time |
| Item (1): one robot with an old target at the last step, all cases | | OPEN: cases A, B and D below |
| Item (2): any old targets that a run from `LooseOrder` can have | | OPEN: all four cases below |
| Item (3): from `LooseOrder` the start is over in a bounded number of epochs | | OPEN |

**Not covered here.**  These are the four cases of `over_or_left`, for `n ≥ 8`, less what the other theorems here end.  In B, C and D some robot has an old target; in A all robots may rest.
`LooseOrder` holds up to the last step, and at it, in each of them, unless a leader has its target outside then.

* **A.** The last step is of the second kind only.  The other leader may be strictly inside, at rest or not.
* **B.** Both leaders are on their base columns, and one has its old target off this column: inside on a signal ray, or outside.
* **C.** Two or more followers have old targets, both leaders are on their base columns, and the hypotheses of `over_of_foreignCall` and `over_of_trueCall` fail: fewer than three followers have
  allowed targets, or the state is not `Barred`, or `g` reads its true colour and no old target is `3/4` or more below its row.
* **D.** All leaders are on their base columns with their targets, all followers beside `f` rest, and `Crosses` holds for `f` and a reading `a`, `X` of `g`.  Either **`f` has an old target**, or
  **all followers rest**, `g` takes a colour for its own that it does not have, and **a leader has an old target on its base column**, at another height.  `Crosses` says: all followers beside `f` and `g` have the colour `a` that `g` takes for its own, with the
  row `R` under `X`; if the colours of the leaders are `Present`, no leader is, with its target, under all of these; **and the way of `f` comes to `R`, up to `1/4`, or to the row of `f` under
  `R`**.  If `a` is the true colour of `g`, then also `f` has another colour, `Present` holds, and the target of `f` is at least `3/4` below its row under `X`.
  In particular the case that `g` takes a colour which the followers beside `f` and `g` do not have is closed.  What is missing is a reason why both leaders are not at `R` when `f` is at one of the
  two heights.  `SevenLastCross.over_or_left_of_still` excludes a part of this case.

Also not covered: `n = 6` in items 5 and 7 (hub task 7655); odd teams; the correctness of the whole program and the headline row.

**Entries to the start.**  Lemmas that give `LooseOrder`: `SevenLooseInner.start_order` (the frame of the start, each leader inside or on its base column), `SevenLooseInner.order_of_pending` with
`SevenLoosePending.pendingOrder_of_rest` (a rest with both leaders strictly inside), and `order_of_rest` here (a rest at any time with no leader outside).  None gives it for a start with a leader
outside, for a first frame reached with old targets of the rules that act before a frame, or after a last step that lifts a follower.

No simulation and no search was run for this file.  It excludes no run that is never over in the cases A to D.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastPending

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (lev seenBy final_near)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of ne_of)
open SevenOver (HomeX WaitX)
open SevenHaltSix (Fit reads_of_final level_colour final_of_good final_look Rim rim_base at_home foll_ne)
open SevenLastFalls (Views Lost look_read gap_eq rk_close)

/-! ## One view, with a set `M` of followers left out of account -/

section static

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {M : Finset (Fin n)} {β Ξ X ρ d v : ℝ} {p i f j : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- `i` is the closest one to the base of a leader of its colour, if the followers in `M` are left out of account. -/
def First (M : Finset (Fin n)) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  ∃ β p, Leads x β p ∧ col p = col i ∧ ∀ k, k ∉ M → Foll n (x k).1 → col k = col i → |(x i).1 - β| ≤ |(x k).1 - β|

/-- The height `v` above its row is allowed for `i`: at most `1/4`, and not `0` only if `i` is `First`. -/
def Tame (M : Finset (Fin n)) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (v : ℝ) : Prop := |v| ≤ 1 / 4 ∧ (v ≠ 0 → First M col x i)

/-- Three followers outside `M`. -/
def Crowd (M : Finset (Fin n)) (x : Fin n → ℝ × ℝ) : Prop :=
  ∃ p q s, (p ∉ M ∧ Inner n (x p).1) ∧ (q ∉ M ∧ Inner n (x q).1) ∧ (s ∉ M ∧ Inner n (x s).1) ∧ q ≠ p ∧ s ≠ p ∧ s ≠ q

/-- Two followers outside `M` have different colours. -/
def TwoHues (M : Finset (Fin n)) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) : Prop :=
  ∃ i j, (i ∉ M ∧ Inner n (x i).1) ∧ (j ∉ M ∧ Inner n (x j).1) ∧ col i ≠ col j

/-- The height `y` is under the row of every follower outside `M`. -/
def Beneath (M : Finset (Fin n)) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ y : ℝ) : Prop := ∀ j, j ∉ M → Inner n (x j).1 → y < rowOf col Ξ j

/-- **A follower of `M` that fits no service**: it is not on the row `A` under `Ξ` of a follower outside `M`, and not on its own row under `A`. -/
def Misfit (M : Finset (Fin n)) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop :=
  ∃ j ∈ M, Foll n (x j).1 ∧ ∀ k, k ∉ M → Inner n (x k).1 → (x j).2 ≠ rowOf col Ξ k ∧ (x j).2 ≠ rowOf col (rowOf col Ξ k) j

/-- **What excludes a service**: two colours outside `M`, or a leader under the rows of the followers outside `M`, or a `Misfit` in `M`. -/
def Shut (M : Finset (Fin n)) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop :=
  TwoHues M col x ∨ (∃ β p, Leads x β p ∧ Beneath M col x Ξ (x p).2) ∨ Misfit M col x Ξ

/-- **The heights `p` and `q` are on the same side of `A` and of `B`**, where `B < A`; near `A` a margin of `1/4` is asked. -/
def SameBand (A B p q : ℝ) : Prop := (A + 1 / 4 < p ∧ A + 1 / 4 < q) ∨ ((p < A - 1 / 4 ∧ B < p) ∧ q < A - 1 / 4 ∧ B < q) ∨ (p < B ∧ q < B)

theorem SameBand.same {A B p q : ℝ} (h : SameBand A B p q) : SameBand A B p p := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  exacts [.inl ⟨h, h⟩, .inr (.inl ⟨h, h⟩), .inr (.inr ⟨h, h⟩)]

theorem SameBand.ne {A B p q : ℝ} (h : SameBand A B p q) (hB : B < A) : p ≠ A ∧ p ≠ B := by
  rcases h with ⟨h, -⟩ | ⟨⟨h, h'⟩, -⟩ | ⟨h, -⟩ <;> constructor <;> intro h3 <;> linarith

theorem SameBand.mix {A B p q s : ℝ} (h : SameBand A B p q) (s0 : 0 ≤ s) (s1 : s ≤ 1) : SameBand A B (p + s * (q - p)) q := by
  have up : ∀ {a}, a < p → a < q → a < p + s * (q - p) := fun {a} h1 h2 => by
    rcases s1.eq_or_lt with rfl | s1
    · linarith
    · nlinarith [mul_nonneg s0 (sub_nonneg.2 h2.le), mul_pos (sub_pos.2 s1) (sub_pos.2 h1)]
  have down : ∀ {a}, p < a → q < a → p + s * (q - p) < a := fun {a} h1 h2 => by
    rcases s1.eq_or_lt with rfl | s1
    · linarith
    · nlinarith [mul_nonneg s0 (sub_nonneg.2 h2.le), mul_pos (sub_pos.2 s1) (sub_pos.2 h1)]
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, h2⟩
  exacts [.inl ⟨up h1 h2, h2⟩, .inr (.inl ⟨⟨down h1 h3, up h2 h4⟩, h3, h4⟩), .inr (.inr ⟨down h1 h2, h2⟩)]

/-- A way down that does not stay in one band comes to `A`, up to `1/4`, or to `B`. -/
theorem cross_of {A B p q : ℝ} (h : ¬ SameBand A B p q) (hqp : q ≤ p) : (A - 1 / 4 ≤ p ∧ q ≤ A + 1 / 4) ∨ (B ≤ p ∧ q ≤ B) := by
  by_cases h1 : q ≤ A + 1 / 4
  swap
  · exact absurd (.inl ⟨by linarith, by linarith⟩) h
  by_cases h2 : A - 1 / 4 ≤ p
  · exact .inl ⟨h2, h1⟩
  by_cases h3 : B ≤ p
  · by_cases h4 : q ≤ B
    · exact .inr ⟨h3, h4⟩
    · exact absurd (.inr (.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)) h
  · exact absurd (.inr (.inr ⟨by linarith, by linarith⟩)) h

/-- **Two heights near one row under `Ξ`** are in one band for the row of `k`, if this is the row of another colour: the ranks are whole numbers. -/
theorem band_near {k : Fin n} {q : ℝ} (ha : a ∈ palette col) (hne : a ≠ col k) (hv : |v - row Ξ (rk (palette col) a)| ≤ 1 / 4)
    (hq : |q - row Ξ (rk (palette col) a)| ≤ 1 / 4) : SameBand (rowOf col Ξ k) (rowOf col (rowOf col Ξ k) j) v q := by
  obtain ⟨p1, p2⟩ := abs_le.1 hv
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have eB : rowOf col (rowOf col Ξ k) j = rowOf col Ξ k - rk (palette col) (col j) - 1 / 2 := by unfold rowOf row; ring
  have eA : rowOf col Ξ k = Ξ - rk (palette col) (col k) - 1 / 2 := by unfold rowOf row; ring
  have ea : row Ξ (rk (palette col) a) = Ξ - rk (palette col) a - 1 / 2 := by unfold row; ring
  rw [eB, eA]
  rw [ea] at p1 p2 q1 q2
  rcases Nat.lt_trichotomy (rk (palette col) a) (rk (palette col) (col k)) with h | h | h
  · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col k) := by exact_mod_cast h
    exact .inl ⟨by linarith, by linarith⟩
  · exact absurd (rk_eq_of_mem ha (mem_palette col k) h) hne
  · have h1 : (rk (palette col) (col k) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast h
    rcases Nat.lt_or_ge (rk (palette col) (col k) + rk (palette col) (col j)) (rk (palette col) a) with h' | h'
    · have : (rk (palette col) (col k) : ℝ) + rk (palette col) (col j) + 1 ≤ rk (palette col) a := by exact_mod_cast h'
      exact .inr (.inr ⟨by linarith, by linarith⟩)
    · have : (rk (palette col) a : ℝ) ≤ rk (palette col) (col k) + rk (palette col) (col j) := by exact_mod_cast h'
      exact .inr (.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)

/-- What `Lost` allows as a new height is in the same band as the old one. -/
theorem SameBand.look {k : Fin n} {q u : ℝ} (hL : Lost col j (v - rowOf col Ξ j) (u - rowOf col Ξ j))
    (h : SameBand (rowOf col Ξ k) (rowOf col (rowOf col Ξ k) j) v q) : SameBand (rowOf col Ξ k) (rowOf col (rowOf col Ξ k) j) v u := by
  rcases hL with h1 | ⟨a, ha, h1, h2⟩
  · rw [show u = v by linarith]; exact h.same
  have e : ∀ y : ℝ, y - rowOf col Ξ j - (rk (palette col) (col j) - rk (palette col) a) = y - row Ξ (rk (palette col) a) := fun y => by unfold rowOf row; ring
  rw [e] at h1 h2
  refine band_near ha (fun hk => ?_) h2 h1
  have eA : row Ξ (rk (palette col) a) = rowOf col Ξ k := by unfold rowOf; rw [hk]
  have eB : rowOf col (rowOf col Ξ k) j = rowOf col Ξ k - rk (palette col) (col j) - 1 / 2 := by unfold rowOf row; ring
  have r0 : (0 : ℝ) ≤ rk (palette col) (col j) := Nat.cast_nonneg _
  rw [eA] at h2
  rw [eB] at h
  obtain ⟨p1, p2⟩ := abs_le.1 h2
  rcases h with ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩ <;> linarith

theorem First.same (h : Team x col e) (h' : Team x' col e) (hi : Foll n (x i).1) (H : First M col x i) : First M col x' i := by
  obtain ⟨β, p, hp, hc, hk⟩ := H
  refine ⟨β, p, (h.same_lead h').2 hp, hc, fun k hkf hkF hkc => ?_⟩
  have hkF := (h.same_foll h').1 hkF
  rw [h.same_abs h' hi, h.same_abs h' hkF]
  exact hk k hkf hkF hkc

theorem Tame.same (h : Team x col e) (h' : Team x' col e) (hi : Foll n (x i).1) (H : Tame M col x i v) : Tame M col x' i v :=
  ⟨H.1, fun hv => (H.2 hv).same h h' hi⟩

theorem Tame.mix {s : ℝ} (hv : Tame M col x i v) (hd : Tame M col x i d) (s0 : 0 ≤ s) (s1 : s ≤ 1) : Tame M col x i (v + s * (d - v)) := by
  refine ⟨?_, fun hne => ?_⟩
  · have := SevenLastFalls.near_mix (q := 0) (by simpa using hv.1) (by simpa using hd.1) s0 s1
    simpa using this
  · by_cases h : v = 0
    · refine hd.2 fun h' => hne ?_
      rw [h, h']; ring
    · exact hv.2 h

theorem Tame.free (h : Tame M col x i v) (hf : ¬ First M col x i) : v = 0 := by
  by_contra hv; exact hf (h.2 hv)

/-- The heights that a look of `f` reads are allowed for the followers outside `M`, if `f` is in `M`. -/
theorem tame_views (V : Views col x f a X) (hf : f ∈ M) (hi : i ∉ M) (hF : Foll n (x i).1) : Tame M col x i (gap col x X i) := by
  obtain ⟨h1, h2⟩ := V.others i (fun h => hi (h ▸ hf)) hF
  refine ⟨h1, fun h0 => ?_⟩
  obtain ⟨β, p, hp, hc, -, H, -⟩ := h2 h0
  exact ⟨β, p, hp, hc, fun k hk => H k fun h => hk (h ▸ hf)⟩

/-- Some follower outside `M` is not `First`: three followers, and at most one is first for each leader. -/
theorem Crowd.free (C : Crowd M x) (h : Team x col e) (ho : ¬ Odd n) : ∃ k, k ∉ M ∧ Foll n (x k).1 ∧ ¬ First M col x k := by
  by_contra hno
  push Not at hno
  obtain ⟨p, q, s, ⟨p1, p4⟩, ⟨q1, q4⟩, ⟨s1, s4⟩, q2, s2, s3⟩ := C
  replace p4 := p4.foll
  replace q4 := q4.foll
  replace s4 := s4.foll
  have one : ∀ {j k β u u'}, j ∉ M → k ∉ M → Foll n (x j).1 → Foll n (x k).1 → Leads x β u → Leads x β u' → col u = col j → col u' = col k →
      (∀ i, i ∉ M → Foll n (x i).1 → col i = col j → |(x j).1 - β| ≤ |(x i).1 - β|) →
      (∀ i, i ∉ M → Foll n (x i).1 → col i = col k → |(x k).1 - β| ≤ |(x i).1 - β|) → j = k := by
    intro j k β u u' jf kf hj hk hu hu' c1 c2 h1 h2
    obtain rfl := h.lead_one hu hu'
    exact SevenHaltSix.only_one h ho hu.1 hj hk (h1 k kf hk (c2.symm.trans c1)) (h2 j jf hj (c1.symm.trans c2))
  obtain ⟨β₁, u₁, b1, c1, d1⟩ := hno p p1 p4
  obtain ⟨β₂, u₂, b2, c2, d2⟩ := hno q q1 q4
  obtain ⟨β₃, u₃, b3, c3, d3⟩ := hno s s1 s4
  have : β₁ = β₂ ∨ β₁ = β₃ ∨ β₂ = β₃ := by
    rcases (base_even ho).1 b1.1 with h1 | h1 <;> rcases (base_even ho).1 b2.1 with h2 | h2 <;> rcases (base_even ho).1 b3.1 with h3 | h3 <;> first
      | exact .inl (h1.trans h2.symm)
      | exact .inr (.inl (h1.trans h3.symm))
      | exact .inr (.inr (h2.trans h3.symm))
  rcases this with rfl | rfl | rfl
  · exact q2 (one q1 p1 q4 p4 b2 b1 c2 c1 d2 d1)
  · exact s2 (one s1 p1 s4 p4 b3 b1 c3 c1 d3 d1)
  · exact s3 (one s1 q1 s4 q4 b3 b2 c3 c2 d3 d2)

/-- **A look of a follower outside `M` keeps its height allowed**, wherever those in `M` are. -/
theorem tame_look (h : Team x col e) (ho : ¬ Odd n) (C : Crowd M x) (hi : Foll n (x i).1) (hif : i ∉ M) (hT : Turn col x i ρ z)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (hK : ∀ j, j ∉ M → Foll n (x j).1 → Tame M col x j (gap col x Ξ j)) :
    Tame M col x i (z.2 - rowOf col Ξ i) := by
  rcases look_read h ho hi hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, hs'⟩
  · exact hK _ hif hi
  obtain ⟨k, hkf, hk, hkN⟩ := C.free h ho
  have k0 := (hK k hkf hk).free hkN
  have sh : ∀ j, gap col x X j = gap col x Ξ j - (X - Ξ) := fun j => SevenHaltSix.gap_shift
  have o1 := abs_le.1 V.own.1
  have i1 := abs_le.1 (hK i hif hi).1
  obtain rfl : a = col i := by
    refine rk_close V.mem (mem_palette col i) ?_
    rw [gap_eq] at i1
    unfold row at o1
    rw [abs_lt]
    by_cases hki : k = i
    · subst hki
      obtain ⟨j, hjk, hjf, hj⟩ : ∃ j, j ≠ k ∧ j ∉ M ∧ Foll n (x j).1 := by
        obtain ⟨p, q, -, ⟨p1, p2⟩, ⟨q1, q2⟩, -, hqp, -⟩ := C
        by_cases hp : p = k
        · exact ⟨q, fun h => hqp (h.trans hp.symm), q1, q2.foll⟩
        · exact ⟨p, hp, p1, p2.foll⟩
      have j1 := abs_le.1 (hK j hjf hj).1
      have j2 := abs_le.1 (V.others j hjk hj).1
      rw [sh] at j2
      rw [gap_eq] at k0
      constructor <;> linarith [o1.1, o1.2, j1.1, j1.2, j2.1, j2.2]
    · have j2 := abs_le.1 (V.others k hki hk).1
      rw [sh, k0] at j2
      constructor <;> linarith [o1.1, o1.2, i1.1, i1.2, j2.1, j2.2]
  have full : (∃ β p, Leads x β p ∧ col p = col i ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = col i → |(x i).1 - β| ≤ |(x k).1 - β|) → First M col x i := by
    rintro ⟨β, p, hp, hc, H⟩
    refine ⟨β, p, hp, hc, fun j _ hj hjc => ?_⟩
    by_cases hji : j = i
    · rw [hji]
    · exact H j hji hj hjc
  obtain rfl : X = Ξ := by
    by_contra hX
    have k1 : gap col x X k ≠ 0 := by rw [sh, k0, zero_sub]; exact neg_ne_zero.2 (sub_ne_zero.2 hX)
    by_cases hki : k = i
    · subst hki
      obtain ⟨β, p, hp, hc, -, H⟩ := V.own.2 k1
      exact hkN (full ⟨β, p, hp, hc, H⟩)
    · obtain ⟨β, p, hp, hc, -, H, H'⟩ := (V.others k hki hk).2 k1
      refine hkN ⟨β, p, hp, hc, fun j _ hj hjc => ?_⟩
      by_cases hji : j = i
      · rw [hji]; exact H' (by rw [← hji]; exact hjc)
      · exact H j hji hj hjc
  have e1 : z.2 - rowOf col X i = gap col x X i + β * (s - gap col x X i) := by
    rw [hz]; unfold gap rowOf; ring
  rw [e1]
  exact (hK i hif hi).mix ⟨hs, fun h => full (hs' h)⟩ b0 b1

/-- **A look of a follower in `M`**: it stays at its height or near a row that is near this height, below the level `Ξ`. -/
theorem wild_look (h : Team x col e) (ho : ¬ Odd n) (C : Crowd M x) (hf : Foll n (x f).1) (hfM : f ∈ M) (hT : Turn col x f ρ z)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (hK : ∀ j, j ∉ M → Foll n (x j).1 → Tame M col x j (gap col x Ξ j))
    (hL : Lost col f d (gap col x Ξ f)) (hlow : (x f).2 < Ξ - 1 / 4) : Lost col f d (z.2 - rowOf col Ξ f) ∧ z.2 < Ξ - 1 / 4 := by
  rcases look_read h ho hf hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩
  · exact ⟨hL, hlow⟩
  obtain ⟨k, hkf, hk, hkN⟩ := C.free h ho
  have k0 := (hK k hkf hk).free hkN
  obtain rfl : X = Ξ := by
    by_contra hX
    have k1 : gap col x X k ≠ 0 := by rw [SevenHaltSix.gap_shift (Ξ := Ξ), k0, zero_sub]; exact neg_ne_zero.2 (sub_ne_zero.2 hX)
    exact hkN ((tame_views V hfM hkf hk).2 k1)
  have o1 := V.own.1
  have e0 : (x f).2 - row X (rk (palette col) a) = gap col x X f - (rk (palette col) (col f) - rk (palette col) a) := by
    unfold gap rowOf row; ring
  rw [e0] at o1
  have e1 : z.2 - rowOf col X f = gap col x X f + β * (rk (palette col) (col f) - rk (palette col) a + s - gap col x X f) := by
    rw [hz]; unfold gap rowOf row; ring
  refine ⟨.inr ⟨a, V.mem, ?_, hL.row V.mem o1⟩, ?_⟩
  · rw [e1]; exact SevenLastFalls.near_mix o1 (by rw [add_sub_cancel_left]; exact hs) b0 b1
  · have h1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
    have h2 : row X (rk (palette col) a) + s < X - 1 / 4 := by unfold row; linarith [(abs_le.1 hs).2]
    rw [hz]
    nlinarith [mul_nonneg b0 (sub_nonneg.2 h2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hlow.le)]

/-- In a final view one of three followers is exactly on its row. -/
theorem final_zero (h : Team x col e) (ho : ¬ Odd n) (C : Crowd M x) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p a) X) :
    ∃ j, j ∉ M ∧ Foll n (x j).1 ∧ gap col x X j = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨R1, R2⟩ := reads_of_final h hp hI
  obtain ⟨p, q, s, ⟨p1, p4⟩, ⟨q1, q4⟩, ⟨s1, s4⟩, q2, s2, s3⟩ := C
  replace p4 := p4.foll
  replace q4 := q4.foll
  replace s4 := s4.foll
  have p0 := hno p p1 p4
  have q0 := hno q q1 q4
  have s0 := hno s s1 s4
  obtain ⟨β₁, b1, d1, -⟩ := R1 p p4 p0
  obtain ⟨β₂, b2, d2, -⟩ := R1 q q4 q0
  obtain ⟨β₃, b3, d3, -⟩ := R1 s s4 s0
  have : β₁ = β₂ ∨ β₁ = β₃ ∨ β₂ = β₃ := by
    rcases (base_even ho).1 b1 with h1 | h1 <;> rcases (base_even ho).1 b2 with h2 | h2 <;> rcases (base_even ho).1 b3 with h3 | h3 <;> first
      | exact .inl (h1.trans h2.symm)
      | exact .inr (.inl (h1.trans h3.symm))
      | exact .inr (.inr (h2.trans h3.symm))
  rcases this with rfl | rfl | rfl
  · exact q2 (SevenHaltSix.only_one h ho b1 q4 p4 (d2 p p4 (R2 p q p4 q4 p0 q0)) (d1 q q4 (R2 q p q4 p4 q0 p0)))
  · exact s2 (SevenHaltSix.only_one h ho b1 s4 p4 (d3 p p4 (R2 p s p4 s4 p0 s0)) (d1 s s4 (R2 s p s4 p4 s0 p0)))
  · exact s3 (SevenHaltSix.only_one h ho b2 s4 q4 (d3 q q4 (R2 q s q4 s4 q0 s0)) (d2 s s4 (R2 s q s4 q4 s0 q0)))

/-- **A good view is final**, wherever the followers in `M` are below the level `Ξ`, if the places are `Shut` and one follower outside `M` is on its row. -/
theorem good_final (h : Team x col e) (home : ∀ b l, Leads x b l → (x l).1 = b) (sh : Shut M col x Ξ) (free : ∃ k, k ∉ M ∧ Foll n (x k).1 ∧ gap col x Ξ k = 0)
    (near : ∀ j, j ∉ M → Foll n (x j).1 → |gap col x Ξ j| ≤ 1 / 4)
    (hlow : ∀ f ∈ M, (x f).2 < Ξ - 1 / 4) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨a, ha, -, X, hX | hX⟩ := id hS
  swap
  · exact ⟨a, ha, X, hX⟩
  have good : ∀ k, Foll n (x k).1 → (x k).2 = X ∨ gap col x X k = 0 := fun k hk => SevenLastMono.service_good h hp hX hk fun b q hq _ => home b q hq
  rcases sh with ⟨i, j, ⟨hif, hi⟩, ⟨hjf, hj⟩, hne⟩ | ⟨β', q, hq, hq'⟩ | ⟨j, hjM, hj, hj'⟩
  rotate_left
  · exfalso
    obtain ⟨k, hkf, hk, k0⟩ := free
    have e1 : (x q).2 = X := congrArg Prod.snd (SevenLastMono.service_home h hp hX hq (home β' q hq))
    have e2 := hq' k hkf (inner_of h hk)
    have e3 : (x k).2 = rowOf col Ξ k := sub_eq_zero.1 k0
    rcases good k hk with h1 | h1
    · linarith
    · have e4 : (x k).2 = rowOf col X k := sub_eq_zero.1 h1
      have := rowOf_le col X k
      linarith
  · obtain ⟨k, hkf, hk, k0⟩ := free
    have e3 : (x k).2 = rowOf col Ξ k := sub_eq_zero.1 k0
    obtain ⟨n1, n2⟩ := hj' k hkf (inner_of h hk)
    have k2 : gap col x X k = 0 := (good k hk).resolve_left fun h1 => by
      rcases good j hj with h2 | h2
      · exact n1 (h2.trans (h1.symm.trans e3))
      · refine n2 ?_
        rw [← e3, h1]; exact sub_eq_zero.1 h2
    have e4 : X = Ξ := by rw [gap_eq] at k0 k2; linarith
    refine final_of_good h home (Ξ := Ξ) (fun f hf => ?_) hp hS
    have g0 : gap col x X f = 0 := (good f hf).resolve_left fun h1 => by
      by_cases hfM : f ∈ M
      · linarith [hlow f hfM]
      · have k3 := (abs_le.1 (near f hfM hf)).2
        have k4 : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
        rw [gap_eq] at k3
        linarith
    rw [← e4, g0, abs_zero]; norm_num
  obtain ⟨j, hjf, hj, j0⟩ : ∃ j, j ∉ M ∧ Foll n (x j).1 ∧ gap col x X j = 0 := by
    replace hi := hi.foll
    replace hj := hj.foll
    by_contra hno
    push Not at hno
    exact hne (level_colour (near i hif hi) (near j hjf hj)
      (((good i hi).resolve_right (hno i hif hi)).trans ((good j hj).resolve_right (hno j hjf hj)).symm))
  have j1 := abs_le.1 (near j hjf hj)
  refine final_of_good h home (Ξ := X) (fun k hk => ?_) hp hS
  have : gap col x X k = 0 := by
    refine (good k hk).resolve_left fun hkX => ?_
    rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at j0
    by_cases hkf : k ∈ M
    · linarith [j1.1, hlow k hkf]
    · have k1 := abs_le.1 (near k hkf hk)
      have k2 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
      rw [gap_eq] at k1
      linarith [k1.2, j1.2, j1.1]
  rw [this, abs_zero]; norm_num

/-- **No leader has a good view while one follower of `M` is at least `3/4` off its row**, if the places are `Shut`. -/
theorem no_good (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (C : Crowd M x) (sh : Shut M col x Ξ)
    (free : ∃ k, k ∉ M ∧ Foll n (x k).1 ∧ gap col x Ξ k = 0)
    (near : ∀ j, j ∉ M → Foll n (x j).1 → |gap col x Ξ j| ≤ 1 / 4) (hf : Foll n (x f).1) (hfar : 3 / 4 ≤ |gap col x Ξ f|)
    (hlow : ∀ f ∈ M, (x f).2 < Ξ - 1 / 4) (hp : Leads x β p) : ¬ Snd col x p := by
  intro hS
  obtain ⟨a, -, X, hI⟩ := good_final h home sh free near hlow hp hS
  obtain ⟨j, hjf, hj, j0⟩ := final_zero h ho C hp hI
  have j1 := abs_le.1 (near j hjf hj)
  have f1 := final_near hI (inner_of h hf) (ne_of h hf hp)
  rw [lev_gap, SevenHaltSix.gap_shift (Ξ := Ξ)] at f1
  obtain ⟨f1, f2⟩ := abs_le.1 f1
  rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at j0
  have : |gap col x Ξ f| ≤ 1 / 2 := abs_le.2 ⟨by linarith [j1.1], by linarith [j1.2]⟩
  linarith

end static

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n}
  {s t t₀ T N J : ℕ} {Ξ B D₀ H : ℝ} {M : Finset (Fin w.1.n)} {d : Fin w.1.n → ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- Place and target of the leader `p` are under the rows of the followers outside `M`. -/
def Sunken (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (M : Finset (Fin w.1.n)) (Ξ : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop :=
  Beneath M w.1.col x₀ Ξ (plc r α c t p).2 ∧ Beneath M w.1.col x₀ Ξ (tgt r α c t p).2

/-- Each leader has the colour of some follower. -/
def Present (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : Prop :=
  ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p

/-- **A follower `j` that stays away from every service**: its place and its target are on the same side of the row `A` of each follower outside `M`, and on the same side of its own row
under `A`. -/
def Aside (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (j : Fin w.1.n) (M : Finset (Fin w.1.n)) (Ξ : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop :=
  ∀ k, k ∉ M → Inner w.1.n (x₀ k).1 → SameBand (rowOf w.1.col Ξ k) (rowOf w.1.col (rowOf w.1.col Ξ k) j) (plc r α c t j).2 (tgt r α c t j).2

/-- **What excludes every service from now on**: two colours outside `M`, or a leader that is `Sunken`, if the colours of the leaders are `Present`, or a follower of `M` that is `Aside`. -/
def Barred (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (M : Finset (Fin w.1.n)) (Ξ : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop :=
  TwoHues M w.1.col x₀ ∨ (Present r α c l l' ∧ (Sunken r α c l M Ξ x₀ t ∨ Sunken r α c l' M Ξ x₀ t)) ∨ ∃ j ∈ M, Aside r α c j M Ξ x₀ t

theorem Barred.symm (h : Barred r α c l l' M Ξ x₀ t) : Barred r α c l' l M Ξ x₀ t := h.imp id fun h => h.imp (fun h => ⟨fun p hp => h.1 p hp.symm, h.2.symm⟩) id

/-- A follower that is `Aside` is on neither of the two rows. -/
theorem Aside.ne {j k : Fin w.1.n} (h : Aside r α c j M Ξ x₀ t) (hk : k ∉ M) (hi : Inner w.1.n (x₀ k).1) :
    (plc r α c t j).2 ≠ rowOf w.1.col Ξ k ∧ (plc r α c t j).2 ≠ rowOf w.1.col (rowOf w.1.col Ξ k) j := by
  refine (h k hk hi).ne ?_
  have r0 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := Nat.cast_nonneg _
  have eB : rowOf w.1.col (rowOf w.1.col Ξ k) j = rowOf w.1.col Ξ k - rk (palette w.1.col) (w.1.col j) - 1 / 2 := by unfold rowOf row; ring
  linarith

/-- **The state that lasts**: the followers outside `M` are near their rows with their targets; the targets of those in `M` stay near the heights `d`, and they are below the level `Ξ`;
the leaders are on their base columns or outside. -/
structure Scatter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (M : Finset (Fin w.1.n)) (Ξ : ℝ) (d : Fin w.1.n → ℝ)
    (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop where
  tame : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → Tame M w.1.col x₀ i (gap w.1.col (plc r α c t) Ξ i) ∧ Tame M w.1.col x₀ i ((tgt r α c t i).2 - rowOf w.1.col Ξ i)
  lost : ∀ f ∈ M, Lost w.1.col f (d f) ((tgt r α c t f).2 - rowOf w.1.col Ξ f)
  low : ∀ f ∈ M, (plc r α c t f).2 < Ξ - 1 / 4 ∧ (tgt r α c t f).2 < Ξ - 1 / 4
  rim : Rim r α c b l t
  rim' : Rim r α c b' l' t
  bar : Barred r α c l l' M Ξ x₀ t

theorem Scatter.symm (S : Scatter r α c b b' l l' M Ξ d x₀ t) : Scatter r α c b' b l' l M Ξ d x₀ t := ⟨S.tame, S.lost, S.low, S.rim', S.rim, S.bar.symm⟩

/-- What does not change: an open run, the set `M` of followers, one of them, `f`, far off, and the `Crowd` beside `M`. -/
structure Ring (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' f : Fin w.1.n) (M : Finset (Fin w.1.n))
    (d : Fin w.1.n → ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (B D₀ : ℝ) (N T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  six : 6 ≤ w.1.n
  nonneg : 0 ≤ B
  rel : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l t ∧ SevenLooseBreak.Rel r α c B l' t
  size : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)
  team : Team x₀ w.1.col e
  folls : ∀ f ∈ M, Inner w.1.n (plc r α c 0 f).1
  mem : f ∈ M
  far : 3 / 4 ≤ |d f|
  bound : ∀ f ∈ M, |d f| ≤ D₀
  crowd : Crowd M x₀
  cells : Cells x₀ e

theorem Ring.symm (A : Ring r α c e b b' l l' f M d x₀ B D₀ N T) : Ring r α c e b' b l' l f M d x₀ B D₀ N T :=
  ⟨A.opn.symm, A.six, A.nonneg, fun t ht => (A.rel t ht).symm, A.size, A.team, A.folls, A.mem, A.far, A.bound, A.crowd, A.cells⟩

namespace Ring

variable (A : Ring r α c e b b' l l' f M d x₀ B D₀ N T)
include A

theorem inner_at (t : ℕ) (hg : Inner w.1.n (x₀ g).1) : Inner w.1.n (plc r α c t g).1 := Settle.same_inner A.opn.duo.n5 A.cells (A.opn.duo.cells t) hg

theorem inner_back (hg : Inner w.1.n (plc r α c t g).1) : Inner w.1.n (x₀ g).1 := Settle.same_inner A.opn.duo.n5 (A.opn.duo.cells t) A.cells hg

/-- The three followers beside `M`, as robots strictly between the bases, and at every time. -/
theorem crowd_at (t : ℕ) : Crowd M (plc r α c t) := by
  obtain ⟨p, q, s, h1, h2, h3, h⟩ := A.crowd
  exact ⟨p, q, s, ⟨h1.1, A.inner_at t h1.2⟩, ⟨h2.1, A.inner_at t h2.2⟩, ⟨h3.1, A.inner_at t h3.2⟩, h⟩

theorem one : ∃ g, g ∉ M ∧ ∀ t, Inner w.1.n (plc r α c t g).1 := by
  obtain ⟨p, -, -, h1, -⟩ := A.crowd
  exact ⟨p, h1.1, fun t => A.inner_at t h1.2⟩

theorem no_home (S : Scatter r α c b b' l l' M Ξ d x₀ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  have D := A.opn.duo
  rintro ⟨H, hH, hH', -⟩
  rcases S.bar with ⟨i, j, ⟨hif, hi⟩, ⟨hjf, hj⟩, hne⟩ | ⟨-, hs⟩ | ⟨j, hjM, hs⟩
  rotate_right
  · obtain ⟨k, hkf, hk, hkN⟩ := A.crowd.free A.team D.even
    have hk₀ := inner_of A.team hk
    have hk' := A.inner_at t hk₀
    have k0 : (plc r α c t k).2 = rowOf w.1.col Ξ k := sub_eq_zero.1 ((S.tame k hkf hk').1.free hkN)
    exact (hs.ne hkf hk₀).1 ((hH j (D.inner t (A.folls j hjM))).trans ((hH k hk').symm.trans k0))
  · replace hi := A.inner_at t hi
    replace hj := A.inner_at t hj
    exact hne (level_colour (S.tame i hif hi).1.1 (S.tame j hjf hj).1.1 ((hH i hi).trans (hH j hj).symm))
  · obtain ⟨k, hkf, hk, hkN⟩ := A.crowd.free A.team D.even
    have hk₀ := inner_of A.team hk
    have hk' := A.inner_at t hk₀
    have k0 : (plc r α c t k).2 = rowOf w.1.col Ξ k := sub_eq_zero.1 ((S.tame k hkf hk').1.free hkN)
    have k1 := hH k hk'
    rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩
    · obtain ⟨⟨h3, -⟩, h4⟩ := hH' b l (D.lead t)
      linarith [h1 k hkf hk₀]
    · obtain ⟨⟨h3, -⟩, h4⟩ := hH' b' l' (D.lead' t)
      linarith [h1 k hkf hk₀]

/-- What the places look like while both leaders are exactly on their base columns. -/
theorem home_at (S : Scatter r α c b b' l l' M Ξ d x₀ t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧
      ∀ j, j ∉ M → Foll w.1.n (plc r α c t j).1 → Tame M w.1.col (plc r α c t) j (gap w.1.col (plc r α c t) Ξ j) := by
  have D := A.opn.duo
  have K := at_home (Ξ := Ξ) (K := fun _ _ => True) D (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  exact ⟨K.team, K.home, fun j hjf hj => (S.tame j hjf (inner_of K.team hj)).1.same A.team K.team ((A.team.same_foll K.team).1 hj)⟩

/-- With both leaders on their base columns: the places are `Shut`, and a follower outside `M` is on its row. -/
theorem shut_at (S : Scatter r α c b b' l l' M Ξ d x₀ t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Shut M w.1.col (plc r α c t) Ξ ∧ ∃ k, k ∉ M ∧ Foll w.1.n (plc r α c t k).1 ∧ gap w.1.col (plc r α c t) Ξ k = 0 := by
  have D := A.opn.duo
  obtain ⟨tm, -, hK⟩ := A.home_at S h1 h2
  obtain ⟨k, hkf, hk, hkN⟩ := (A.crowd_at t).free tm D.even
  refine ⟨?_, k, hkf, hk, (hK k hkf hk).free hkN⟩
  rcases S.bar with ⟨i, j, ⟨hif, hi⟩, ⟨hjf, hj⟩, hne⟩ | ⟨-, ⟨hs, -⟩ | ⟨hs, -⟩⟩ | ⟨j, hjM, hs⟩
  · exact .inl ⟨i, j, ⟨hif, A.inner_at t hi⟩, ⟨hjf, A.inner_at t hj⟩, hne⟩
  · exact .inr (.inl ⟨b, l, D.lead t, fun j hj hi => hs j hj (A.inner_back hi)⟩)
  · exact .inr (.inl ⟨b', l', D.lead' t, fun j hj hi => hs j hj (A.inner_back hi)⟩)
  · exact .inr (.inr ⟨j, hjM, (D.inner t (A.folls j hjM)).foll, fun k hk hi => hs.ne hk (A.inner_back hi)⟩)

/-- **A good view of a leader is final**: the leader is on its base column, and it stays there and does not go up, if its colour is `Present`. -/
theorem good_look (S : Scatter r α c b b' l l' M Ξ d x₀ t) (ht : t ≤ T) (hT : Turn w.1.col (plc r α c t) l' (δ / α) (tgt r α c (t + 1) l'))
    (hS : Snd w.1.col (plc r α c t) l') : offs b' (plc r α c t l').1 = 0 ∧ (tgt r α c (t + 1) l').1 = b' ∧
      (Present r α c l l' → (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2) := by
  have D := A.opn.duo
  have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 l' hS) S.rim.1
  have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) S.rim'.1
  obtain ⟨tm, home, hK⟩ := A.home_at S z1 z2
  obtain ⟨sh, free⟩ := A.shut_at S z1 z2
  obtain ⟨a, ha, X, hI⟩ := good_final tm home sh free (fun j h1 h2 => (hK j h1 h2).1) (fun f hf => (S.low f hf).1) (D.lead' t) hS
  obtain ⟨j, -, hj, j0⟩ := final_zero tm D.even (A.crowd_at t) (D.lead' t) hI
  obtain ⟨h3, h4⟩ := final_look tm D.even (D.lead' t) home hT (A.opn.no_wait ht) ha hI ⟨j, hj, j0⟩
  refine ⟨z2, h3, fun hP => h4 fun β p hp => ?_⟩
  obtain ⟨f, h1, h2⟩ := hP p ((D.third hp).imp And.right And.right)
  exact ⟨f, (D.inner t h1).foll, h2⟩

/-- **A `Sunken` leader stays so.** -/
theorem sunken_next (S : Scatter r α c b b' l l' M Ξ d x₀ t) (ht : t ≤ T) (hP : Present r α c l l') (L : Sunken r α c l' M Ξ x₀ t) :
    Sunken r α c l' M Ξ x₀ (t + 1) := by
  have D := A.opn.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
  · unfold Sunken
    rw [e2]
    refine ⟨fun j hj hi => ?_, L.2⟩
    have k1 := L.1 j hj hi
    have k2 := L.2 j hj hi
    rw [e1]
    show (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) < _
    rcases b1.eq_or_lt with rfl | b1
    · linarith
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 k2.le), mul_pos (sub_pos.2 b1) (sub_pos.2 k1)]
  · have h : (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · exact (A.good_look S ht hT hS).2.2 hP
      · exact (D.bad_mono hl ⟨A.no_home S, hS⟩).2
    unfold Sunken
    rw [e2]
    exact ⟨L.1, fun j hj hi => h.trans_lt (L.1 j hj hi)⟩

theorem rim_next (S : Scatter r α c b b' l l' M Ξ d x₀ t) (ht : t ≤ T) : Rim r α c b' l' (t + 1) := by
  have D := A.opn.duo
  obtain ⟨R1, R2, R3⟩ := S.rim'
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    unfold Rim
    rw [e2, e3]
    refine ⟨by nlinarith, R2, fun h3 => ?_⟩
    by_contra h4
    have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
    have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
    rw [h5, h6] at h3
    simp at h3
  · unfold Rim
    rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨z2, h3, -⟩ := A.good_look S ht hT hS
      rw [h3, z2, offs_base D.b0']
      exact ⟨le_rfl, le_rfl, id⟩
    · have h3 := (D.bad_mono hl ⟨A.no_home S, hS⟩).1
      exact ⟨R1, (le_min (by norm_num) R1).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩

/-- A follower that looks while a leader is outside stays. -/
theorem home_or_stay (S : Scatter r α c b b' l l' M Ξ d x₀ t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t g).1)
    (hT : Turn w.1.col (plc r α c t) g (δ / α) (tgt r α c (t + 1) g)) :
    tgt r α c (t + 1) g = plc r α c t g ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  have out : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) g = plc r α c t g := by
    intro β p hp h3
    have hb := ne_zero D.n5 D.even hp.1
    rcases SevenMixed.rule_foll D.n5 (D.cells t) hi hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
    · exact h
    · exact absurd ⟨h, h'⟩ (A.opn.no_wait ht)
    · exact h
    · refine absurd ?_ (h.1 β p hp).1
      unfold Outside
      rw [ite_eq_right hb, ← SevenReturns.offs_end hb]; exact h3
  rcases S.rim.1.eq_or_lt with z1 | z1
  · rcases S.rim'.1.eq_or_lt with z2 | z2
    · exact .inr ⟨z1.symm, z2.symm⟩
    · exact .inl (out (D.lead' t) z2)
  · exact .inl (out (D.lead t) z1)

/-- **A follower of `M` that is `Aside` stays so**: it moves inside its band, and a new target is near a row that is near its place. -/
theorem aside_next {j : Fin w.1.n} (S : Scatter r α c b b' l l' M Ξ d x₀ t) (ht : t ≤ T) (hj : j ∈ M) (L : Aside r α c j M Ξ x₀ t) : Aside r α c j M Ξ x₀ (t + 1) := by
  have D := A.opn.duo
  intro k hk hi
  have L := L k hk hi
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
  · rw [e1, e2]; exact L.mix b0 b1
  · rw [e2]
    have hf := D.inner t (A.folls j hj)
    rcases A.home_or_stay S ht hf hT with h | ⟨z1, z2⟩
    · rw [h]; exact L.same
    · obtain ⟨tm, home, hK⟩ := A.home_at S z1 z2
      exact SameBand.look (wild_look tm D.even (A.crowd_at t) hf.foll hj hT home hK (d := (plc r α c t j).2 - rowOf w.1.col Ξ j) (.inl rfl) (S.low j hj).1).1 L

theorem bar_next (S : Scatter r α c b b' l l' M Ξ d x₀ t) (ht : t ≤ T) : Barred r α c l l' M Ξ x₀ (t + 1) :=
  S.bar.imp id fun h => h.imp (fun h => ⟨h.1, h.2.imp (A.symm.sunken_next S.symm ht fun p hp => h.1 p hp.symm) (A.sunken_next S ht h.1)⟩)
    fun ⟨j, hj, h⟩ => ⟨j, hj, A.aside_next S ht hj h⟩

/-- **One event keeps the state.** -/
theorem next (S : Scatter r α c b b' l l' M Ξ d x₀ t) (ht : t ≤ T) : Scatter r α c b b' l l' M Ξ d x₀ (t + 1) := by
  have D := A.opn.duo
  have lostf : ∀ f ∈ M, Lost w.1.col f (d f) ((tgt r α c (t + 1) f).2 - rowOf w.1.col Ξ f) ∧ (plc r α c (t + 1) f).2 < Ξ - 1 / 4 ∧ (tgt r α c (t + 1) f).2 < Ξ - 1 / 4 := by
    intro f hfM
    have low := S.low f hfM
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
    · rw [e2]
      refine ⟨S.lost f hfM, ?_, low.2⟩
      rw [e1]
      show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) < _
      rcases b1.eq_or_lt with rfl | b1
      · linarith [low.2]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 low.2.le), mul_pos (sub_pos.2 b1) (sub_pos.2 low.1)]
    · rw [e2]
      have hf := D.inner t (A.folls f hfM)
      rcases A.home_or_stay S ht hf hT with h | ⟨z1, z2⟩
      · rw [h]
        exact ⟨by rw [← e0]; exact S.lost f hfM, low.1, low.1⟩
      · obtain ⟨tm, home, hK⟩ := A.home_at S z1 z2
        have := wild_look tm D.even (A.crowd_at t) hf.foll hfM hT home hK (d := d f) (by have := S.lost f hfM; rw [e0] at this; exact this) low.1
        exact ⟨this.1, low.1, this.2⟩
  refine ⟨fun i hif hi' => ?_, fun f hf => (lostf f hf).1, fun f hf => (lostf f hf).2, A.symm.rim_next S.symm ht, A.rim_next S ht, A.bar_next S ht⟩
  have hi := D.inner t hi'
  obtain ⟨k1, k2⟩ := S.tame i hif hi
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) Ξ i =
        gap w.1.col (plc r α c t) Ξ i + β * ((tgt r α c t i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c t) Ξ i) := by
      unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
    rw [e2, e3]
    exact ⟨k1.mix k2 b0 b1, k2⟩
  · rw [e2]
    refine ⟨k1, ?_⟩
    rcases A.home_or_stay S ht hi hT with h | ⟨z1, z2⟩
    · rw [h]; exact k1
    · obtain ⟨tm, home, hK⟩ := A.home_at S z1 z2
      exact (tame_look tm D.even (A.crowd_at t) hi.foll hif hT home hK).same tm A.team hi.foll

theorem keeps (S : Scatter r α c b b' l l' M Ξ d x₀ t₀) : ∀ t, t₀ ≤ t → t ≤ T → Scatter r α c b b' l l' M Ξ d x₀ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => A.next (ih (by omega)) (by omega)

/-- Once a follower of `M` has landed, it stays near its height. -/
theorem lost_keeps (S : Scatter r α c b b' l l' M Ξ d x₀ t₀) (hg : g ∈ M) (h : Lost w.1.col g (d g) (gap w.1.col (plc r α c t₀) Ξ g)) :
    ∀ t, t₀ ≤ t → t ≤ T → Lost w.1.col g (d g) (gap w.1.col (plc r α c t) Ξ g) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro hT
    have i1 := ih (by omega)
    rcases A.opn.duo.one t g with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
    · have e3 : gap w.1.col (plc r α c (t + 1)) Ξ g =
          gap w.1.col (plc r α c t) Ξ g + β * ((tgt r α c t g).2 - rowOf w.1.col Ξ g - gap w.1.col (plc r α c t) Ξ g) := by
        unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
      rw [e3]
      exact i1.mix ((A.keeps S t ht (by omega)).lost g hg) b0 b1
    · rw [e2]; exact i1

/-- A leader outside ends the start, so the leader is on its base column with its target, up to `N + 3` epochs before the end. -/
theorem column (S : Scatter r α c b b' l l' M Ξ d x₀ t) (hE : r.EpochsBetween (N + 2 + 1) t T) :
    offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0 := by
  obtain ⟨R1, R2, R3⟩ := S.rim'
  have z : offs b' (tgt r α c t l').1 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) R2
    obtain ⟨u, E, hE⟩ := hE
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look A.opn.duo E l'
    exact A.opn.outside_end A.nonneg A.rel (s := v) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩ (fun τ m1 m2 => A.no_home (A.keeps S τ (by omega) m2)) A.size
      (epochs_earlier v2.le hE)
  exact ⟨le_antisymm (not_lt.1 fun h => (R3 h).ne' z) R1, z⟩

/-- **A look of a leader once the followers of `M` have landed**: it has no good view and comes down by at least one least move; otherwise the start ends. -/
theorem falls (S : Scatter r α c b b' l l' M Ξ d x₀ t) (hL : ∀ g ∈ M, Lost w.1.col g (d g) (gap w.1.col (plc r α c t) Ξ g)) (hl : r.Looks t l')
    (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) :
    (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 - δ / α ∧ Ξ - 3 * (palette w.1.col).card - 3 - D₀ < (tgt r α c (t + 1) l').2 := by
  have O := A.opn
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hT : t + 1 ≤ T := epochs_le hE
  have hno := A.no_home S
  have z := (A.column S (epochs_earlier (Nat.le_succ t) hE)).1
  have z₁ := (A.symm.column S.symm (epochs_earlier (Nat.le_succ t) hE)).1
  have hS : ¬ Snd w.1.col (plc r α c t) l' := by
    obtain ⟨tm, home, hK⟩ := A.home_at S z₁ z
    obtain ⟨sh, free⟩ := A.shut_at S z₁ z
    exact no_good tm D.even home (A.crowd_at t) sh free (fun j h1 h2 => (hK j h1 h2).1) (D.inner t (A.folls f A.mem)).foll ((hL f A.mem).far A.far) (fun f hf => (S.low f hf).1) (D.lead' t)
  rcases O.break_leg (by omega) ⟨hl, hS, hno, O.no_wait (by omega)⟩ (by rw [z]; norm_num) with hf | ⟨-, h2, W, hW, h3⟩ | ⟨h2, h3, W, hW, h4⟩ | ⟨-, h2, -⟩
  · exact (O.finished_end A.nonneg A.rel hl hno hS hf A.size hE).elim
  · exfalso
    obtain ⟨g, hgf, hg⟩ := A.one
    have near : ∀ {τ}, t ≤ τ → τ ≤ T → |(plc r α c τ g).2 - rowOf w.1.col Ξ g| ≤ 1 / 4 ∧ |(tgt r α c τ g).2 - rowOf w.1.col Ξ g| ≤ 1 / 4 := fun m1 m2 => by
      have := (A.keeps S _ m1 m2).tame g hgf (hg _)
      exact ⟨this.1.1, this.2.1⟩
    obtain ⟨u, E, hE⟩ := hE
    have := epochs_le hE
    obtain ⟨v, v1, v2, -, v3, v4, -⟩ := SevenLooseBreak.leg D hl E
    refine O.lost_end A.nonneg A.rel (hg 0) (s := v) (.inr (SevenLooseBreak.deep_iff.2 ?_)) A.size (epochs_earlier v2.le hE)
    rw [v3, v4, h3]
    have k0 := hW.2 g (hg t)
    have k1 := abs_le.1 (near le_rfl (by omega)).1
    have k2 := abs_le.1 (near (by omega : t ≤ v) (by omega)).1
    have k3 := abs_le.1 (near (by omega : t ≤ v) (by omega)).2
    exact ⟨⟨by linarith [k1.2, k2.1], by linarith [k1.2, k3.1]⟩, by linarith [k1.2, k2.1], by linarith [k1.2, k3.1]⟩
  · refine ⟨h3, ?_⟩
    obtain ⟨⟨g, hg, hgW⟩, -⟩ := hW
    have k2 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    by_cases hgf : g ∈ M
    · have k1 := (hL g hgf).close
      rw [gap_eq] at k1
      linarith [(abs_le.1 (A.bound g hgf)).1]
    · have k1 := abs_le.1 (S.tame g hgf hg).1.1
      rw [gap_eq] at k1
      linarith [k1.1, (abs_nonneg _).trans (A.bound f A.mem)]
  · have z' := (A.column (A.next S (by omega)) hE).2
    have := D.step_pos
    linarith

/-- **The quantity that falls** is the target height of a leader: `J` least moves, and the start ends. -/
theorem falls_end : ∀ (J s : ℕ), Scatter r α c b b' l l' M Ξ d x₀ s → (∀ g ∈ M, Lost w.1.col g (d g) (gap w.1.col (plc r α c s) Ξ g)) →
    (tgt r α c s l').2 ≤ Ξ - 3 * (palette w.1.col).card - 3 - D₀ + J * (δ / α) → r.EpochsBetween (J + (N + 2 + 1) + 1) s T → False := by
  have D := A.opn.duo
  have hρ := D.step_pos
  intro J
  induction J with
  | zero =>
    rintro s S hL h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v ≤ T := by have := epochs_le E'; omega
    obtain ⟨k1, k2⟩ := A.falls (A.keeps S v v1 hv) (fun g hg => A.lost_keeps S hg (hL g hg) v v1 hv) v3 E'
    rw [v4] at k1
    push_cast at h2
    linarith
  | succ J ih =>
    rintro s S hL h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v + 1 ≤ T := epochs_le E'
    obtain ⟨k1, k2⟩ := A.falls (A.keeps S v v1 (by omega)) (fun g hg => A.lost_keeps S hg (hL g hg) v v1 (by omega)) v3 E'
    rw [v4] at k1
    push_cast at h2
    refine ih (v + 1) (A.keeps S _ (by omega) hv) (fun g hg => A.lost_keeps S hg (hL g hg) _ (by omega) hv) (by linarith) (epochs_earlier (by omega : v + 1 ≤ u) ?_)
    rw [show J + (N + 2 + 1) + 1 = J + 1 + (N + 2 + 1) by ring]; exact hE

end Ring

/-- **Any number of followers with wrong targets, one of them far off: the start is over in time**, moves of all robots pending.  Every even team of at least six robots.  `M` is a set of
followers whose places and targets are more than `1/4` below `Ξ`, and at most `D₀` off their rows; the target of one of them is at least `3/4` off its row.  The followers beside `M` are `Tame`,
places and targets, there are three of them, and the state is `Barred` beside `M`.  The leaders are on their base columns with their targets, at any height. -/
theorem over_of_far (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hM : ∀ f ∈ M, Inner w.1.n (plc r α c t f).1)
    (C : Crowd M (plc r α c t)) (hK : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → Tame M w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Ξ i) ∧
      Tame M w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col Ξ i))
    (bar : Barred r α c l l' M Ξ (plc r α c t) t) (hf : f ∈ M) (far : 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col Ξ f|) (hD : ∀ f ∈ M, |(tgt r α c t f).2 - rowOf w.1.col Ξ f| ≤ D₀)
    (low : ∀ f ∈ M, (plc r α c t f).2 < Ξ - 1 / 4 ∧ (tgt r α c t f).2 < Ξ - 1 / 4) (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨hB, hR⟩ := O.rels hH
  have A : Ring r α c e b b' l l' f M (fun f => (tgt r α c t f).2 - rowOf w.1.col Ξ f) (plc r α c t) (H + 4 * (palette w.1.col).card + 5) D₀ N T :=
    ⟨O, hn, hB, hR, by linarith, tm, fun f hf => D.inner 0 (hM f hf), hf, far, hD, C, D.cells t⟩
  have S : Scatter r α c b b' l l' M Ξ (fun f => (tgt r α c t f).2 - rowOf w.1.col Ξ f) (plc r α c t) t :=
    ⟨hK, fun _ _ => .inl rfl, low, rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2, bar⟩
  obtain ⟨u, E, hE⟩ := hE
  have hu : u ≤ T := epochs_le hE
  have tu : t ≤ u := epochs_le (a := 1) ⟨u, E, le_rfl⟩
  refine A.falls_end J u (A.keeps S u tu hu) (fun g hg => ?_) ?_ (epochs_fewer hE (by omega))
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E g
    exact A.lost_keeps (A.keeps S v v1 (by omega)) hg (.inl (by unfold gap; rw [v3])) u v2.le hu
  obtain ⟨g, hgf, hg⟩ := A.one
  have h1 := ((hR u hu).2 g (hg u)).2.1
  have h2 := (abs_le.1 ((A.keeps S u tu hu).tame g hgf (hg u)).1.1).2
  have h3 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
  rw [gap_eq] at h2
  linarith

/-! ## Last steps -/

/-- **An old target is at most `κ + 1/2` below the place** of its follower, at every time of an open run. -/
theorem depth (O : Opn r α c e b b' l l' T) (hg : Inner w.1.n (plc r α c 0 g).1) : ∀ t ≤ T, (plc r α c t g).2 - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t g).2 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro t
  induction t with
  | zero => intro _; rw [O.idle]; linarith
  | succ t ih =>
    intro ht
    have i1 := ih (by omega)
    rcases O.foll_ev (by omega) (O.duo.inner t hg) with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2 | ⟨e2, -⟩⟩
    · rw [e1, e2]
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1), mul_nonneg b0 hκ]
    · rw [e1, e2]; linarith
    · rw [e1]; exact e2

/-- With at least eight robots there are three followers beside `f` and `g`. -/
theorem crowd_eight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (f g : Fin w.1.n) : Crowd {f, g} (plc r α c t) := by
  have pick : ∀ i j, ∃ s, s ∉ ({i, j, f, g, l, l'} : Finset (Fin w.1.n)) := fun i j => by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin w.1.n)) ⊆ {i, j, f, g, l, l'} := fun p _ => hcon p
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_six
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have inn : ∀ s, s ≠ l → s ≠ l' → Inner w.1.n (plc r α c t s).1 := fun s h1 h2 β hβ hw => by
    rcases D.third (t := t) ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h1 h, h2 h]
  obtain ⟨p, hp⟩ := pick f f
  obtain ⟨q, hq⟩ := pick p p
  obtain ⟨s, hs⟩ := pick p q
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq hs
  exact ⟨p, q, s, ⟨by simp [hp], inn p hp.2.2.2.2.1 hp.2.2.2.2.2⟩, ⟨by simp [hq], inn q hq.2.2.2.2.1 hq.2.2.2.2.2⟩, ⟨by simp [hs], inn s hs.2.2.2.2.1 hs.2.2.2.2.2⟩,
    hq.1, hs.1, hs.2.1⟩

/-- **A leader under all followers outside `M`** excludes every service: `Barred` holds, if those followers are `Tame` and three. -/
theorem barred_of_under (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (C : Crowd M (plc r α c t)) (hP : Present r α c l l')
    (hK : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → Tame M w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Ξ i))
    (low : ∃ p, (p = l ∨ p = l') ∧ ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → (plc r α c t p).2 < (plc r α c t i).2 ∧ (tgt r α c t p).2 < (plc r α c t i).2) :
    Barred r α c l l' M Ξ (plc r α c t) t := by
  by_cases two : TwoHues M w.1.col (plc r α c t)
  · exact .inl two
  refine .inr (.inl ⟨hP, ?_⟩)
  obtain ⟨k, hkf, hk, hkN⟩ := C.free tm D.even
  have hk := inner_of tm hk
  have k0 : (plc r α c t k).2 = rowOf w.1.col Ξ k := sub_eq_zero.1 ((hK k hkf hk).free hkN)
  obtain ⟨p, hp, h⟩ := low
  obtain ⟨h1, h2⟩ := h k hkf hk
  rw [k0] at h1 h2
  have row : ∀ j, j ∉ M → Inner w.1.n (plc r α c t j).1 → rowOf w.1.col Ξ j = rowOf w.1.col Ξ k := fun j hj hi => by
    have : w.1.col j = w.1.col k := by_contra fun hne => two ⟨j, k, ⟨hj, hi⟩, ⟨hkf, hk⟩, hne⟩
    unfold rowOf; rw [this]
  have : Sunken r α c p M Ξ (plc r α c t) t := ⟨fun j hj hi => by rw [row j hj hi]; exact h1, fun j hj hi => by rw [row j hj hi]; exact h2⟩
  rcases hp with rfl | rfl
  exacts [.inl this, .inr this]

/-- **A last step after which a follower acts under a foreign colour, with any number of old targets pending.**  `g` looks while all leaders are on their base columns and takes the colour `a`,
which is not its colour, for its own; `X` is its reading.  `M` holds `g` and all followers whose old target is not allowed.  Three followers are not in `M`, and the state is `Barred` beside `M`. -/
theorem over_of_foreignCall {a : Fin w.1.m} {X : ℝ} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 9 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hS : AllSink r α c t) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (hg : g ∈ M) (hM : ∀ f ∈ M, Inner w.1.n (plc r α c t f).1) (C : Crowd M (plc r α c t))
    (bar : Barred r α c l l' M X (plc r α c t) t) (old : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → Tame M w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col X i))
    (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have r0 : ∀ f, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) ∧ (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ (palette w.1.col).card := fun f =>
    ⟨by exact_mod_cast rk_pos (mem_palette w.1.col f), by exact_mod_cast rk_le _ _⟩
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have r2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  obtain ⟨r3, r4⟩ := r0 g
  have e0 := (D.look hl).1
  have e1 : (tgt r α c t g).2 - rowOf w.1.col X g = (plc r α c t g).2 - row X (rk (palette w.1.col) a) + (rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) a) := by
    rw [e0]; unfold rowOf row; ring
  have hlow : (plc r α c t g).2 < X - 1 / 4 := by unfold row at o2; linarith
  refine hO (over_of_far (D₀ := (palette w.1.col).card + 1) (Ξ := X) D hn hF hH hN (by linarith) hb hM C
    (fun i hi hi' => ⟨tame_views V hg hi hi'.foll, old i hi hi'⟩) bar hg ?_ (fun f hf => ?_) (fun f hf => ?_) hE)
  · rw [e1]
    rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col g)) (rk (palette w.1.col) a) with hlt | h | hlt
    · have : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · exact absurd (rk_eq_of_mem V.mem (mem_palette w.1.col g) h.symm) ha
    · have : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
  · by_cases hfg : f = g
    · subst hfg
      rw [e1]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · have k1 := abs_le.1 (V.others f hfg (hM f hf).foll).1
      have k2 := depth O (D.inner 0 (hM f hf)) t (epochs_le hE)
      have k3 := hS f (hM f hf)
      rw [gap_eq] at k1
      unfold rowOf row
      exact abs_le.2 ⟨by linarith [k1.1], by linarith [k1.2, (r0 f).1]⟩
  · by_cases hfg : f = g
    · subst hfg
      exact ⟨hlow, by rw [e0]; exact hlow⟩
    · have k1 := abs_le.1 (V.others f hfg (hM f hf).foll).1
      have k3 := hS f (hM f hf)
      rw [gap_eq] at k1
      constructor <;> linarith [k1.2, (r0 f).1]

/-- What a follower that reads its true colour sees: every follower is on its row, or a true caller, as `SevenHaltSix.Fit` allows. -/
theorem fit_views {X : ℝ} (hg : Foll w.1.n (plc r α c t g).1) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) {i : Fin w.1.n} (hi : Foll w.1.n (plc r α c t i).1) :
    Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := by
  by_cases hig : i = g
  · subst hig
    refine ⟨V.own.1, fun h1 => ?_⟩
    obtain ⟨β, p, hp, hpc, ht, H⟩ := V.own.2 h1
    refine ⟨β, p, hp, ⟨hi, hpc.symm, fun k hk hkc => ?_⟩, ht⟩
    by_cases hki : k = i
    · rw [hki]
    · exact H k hki hk (hkc.trans hpc)
  · obtain ⟨h1, h2⟩ := V.others i hig hi
    refine ⟨h1, fun h3 => ?_⟩
    obtain ⟨β, p, hp, hpc, ht, H, H'⟩ := h2 h3
    refine ⟨β, p, hp, ⟨hi, hpc.symm, fun k hk hkc => ?_⟩, ht⟩
    by_cases hkg : k = g
    · rw [hkg]; exact H' (by rw [← hkg]; exact hkc.trans hpc)
    · exact H k hkg hk (hkc.trans hpc)

/-- A height that `Fit` allows is `Tame`, whatever `M` is. -/
theorem tame_fit {v : ℝ} {i : Fin w.1.n} (h : Fit w.1.col (plc r α c t) i v) : Tame M w.1.col (plc r α c t) i v := ⟨h.1, fun hv => by
  obtain ⟨β, p, hp, hc, -⟩ := h.2 hv
  exact ⟨β, p, hp, hc.2.1.symm, fun k _ hk hkc => hc.2.2 k hk (hkc.trans hc.2.1)⟩⟩

/-- **A last step of a follower that reads its true colour, with any number of old targets pending**, one of them at least `3/4` below its row.  `M` holds all followers whose old target is not
allowed.  Three followers are not in `M`, and the state is `Barred` beside `M`. -/
theorem over_of_trueCall {X : ℝ} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 9 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hS : AllSink r α c t) (hg : Inner w.1.n (plc r α c t g).1)
    (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (hM : ∀ f ∈ M, Inner w.1.n (plc r α c t f).1) (C : Crowd M (plc r α c t))
    (bar : Barred r α c l l' M X (plc r α c t) t) (old : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → Tame M w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col X i))
    (hf : f ∈ M) (far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  have r0 : ∀ f, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := fun f => by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := fun i hi => fit_views hg.foll V hi.foll
  refine hO (over_of_far (D₀ := (palette w.1.col).card + 1) (Ξ := X) D hn hF hH hN (by linarith) hb hM C
    (fun i hi hi' => ⟨tame_fit (near i hi'), old i hi hi'⟩) bar hf (by rw [abs_of_nonpos (by linarith)]; linarith) (fun f hf => ?_) (fun f hf => ?_) hE)
  · have k1 := abs_le.1 (near f (hM f hf)).1
    have k2 := depth O (D.inner 0 (hM f hf)) t (epochs_le hE)
    have k3 := hS f (hM f hf)
    rw [gap_eq] at k1
    unfold rowOf row
    exact abs_le.2 ⟨by linarith [k1.1], by linarith [k1.2, Nat.cast_nonneg (α := ℝ) (palette w.1.col).card]⟩
  · have k1 := abs_le.1 (near f (hM f hf)).1
    have k3 := hS f (hM f hf)
    rw [gap_eq] at k1
    constructor <;> linarith [k1.2, r0 f]

/-- Some leader is, with its target, under every follower other than `f` and `g`. -/
def UnderLeader (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' f g : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ p, (p = l ∨ p = l') ∧ ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t p).2 < (plc r α c t i).2 ∧ (tgt r α c t p).2 < (plc r α c t i).2

/-- The number of epochs that `over_of_onePending` needs. -/
def oneEpochs (J N S : ℕ) : ℕ := SevenHaltSix.haltEpochs J N S + (J + N + 6)

/-- **A last step of a follower `g` while one other follower `f` has an old target**, even `n ≥ 8`.  All leaders are on their base columns, with their targets, which may be old; all followers but
`f` rest, and the target of `f` is not above its place.  For what `g` reads the state is `Barred` beside `f` and `g`; if `g` reads its true colour, this is asked only if the colours of the leaders
are `Present` and the target of `f` is at least `3/4` below its row.  Then the start is over in time. -/
theorem over_of_oneRead (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2)
    (bar : ∀ a X, Views w.1.col (plc r α c t) g a X → (a = w.1.col g → Present r α c l l' ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) →
      Barred r α c l l' {f, g} X (plc r α c t) t)
    (hE : r.EpochsBetween (oneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  have hn : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  unfold oneEpochs at hE
  have hE₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have hE₂ := epochs_fewer hE (Nat.le_add_left _ _)
  have hE₃ : r.EpochsBetween (J + N + 5) t T := epochs_fewer hE₂ (by omega)
  have hb₀ := fun β p hp => (hb β p hp).1
  have tm := team_le D fun β p hp => (by rw [hb₀ β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have hS : AllSink r α c t := fun i hi => by
    by_cases h : i = f
    · rw [h]; exact sink
    · rw [rest i h hi]
  have C := crowd_eight (t := t) D n8 f g
  rcases look_read tm D.even hc.1.foll (D.look hc.2.1).2.2 hb₀ with h | ⟨a, X, V, β, s, -, -, hz, -, hs⟩
  · exact absurd h hc.2.2
  by_cases ha : a = w.1.col g
  swap
  · refine over_of_foreignCall (M := {f, g}) D hn hF hH hN (by linarith) hb hS hc.2.1 V ha (by simp) (fun k hk => ?_) C
      (bar a X V fun h => absurd h ha) (fun k hk hk' => ?_) hE₃
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      exacts [hf, hc.1]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [rest k hk.1 hk']
      exact tame_views V (by simp) (by simp [hk.1, hk.2]) hk'.foll
  subst ha
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  have fit := fun i (hi : Foll w.1.n (plc r α c t i).1) => fit_views hc.1.foll V hi
  have hfr : ∀ k, k ≠ f → Inner w.1.n (plc r α c t k).1 → Fit w.1.col (plc r α c t) k ((tgt r α c t k).2 - rowOf w.1.col X k) := fun k hk hk' => by
    rw [rest k hk hk']; exact fit k hk'.foll
  have f1 := abs_le.1 (fit f hf.foll).1
  have f2 := depth O (D.inner 0 hf) t (epochs_le hE)
  have f3 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  by_cases hP : Present r α c l l'
  swap
  · -- no leader has the colour of a follower, so `g` would stay
    have ab := SevenHaltSix.absent_both D tm hP
    have g0 : gap w.1.col (plc r α c t) X g = 0 := by
      by_contra h1
      obtain ⟨β, p, hp, hq, -⟩ := (fit g hc.1.foll).2 h1
      exact ab β p hp g hc.1.foll hq.2.1
    have s0 : s = 0 := by
      by_contra h1
      obtain ⟨β, p, hp, hq, -⟩ := hs h1
      exact ab β p hp g hc.1.foll hq.symm
    have g1 : (plc r α c t g).2 = row X (rk (palette w.1.col) (w.1.col g)) := sub_eq_zero.1 g0
    have hc' : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    refine hc.2.2 (Prod.ext ?_ (by rw [hz, s0, ← g1]; ring))
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hc.1), Settle.inner_at D.n5 (D.cells t) hc.1]
  by_cases bad : Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)
  swap
  · by_cases far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)
    · refine hO (over_of_trueCall (M := {f, g}) D hn hF hH hN (by linarith) hb hS hc.1 V (fun k hk => ?_) C
        (bar _ X V fun _ => ⟨hP, far⟩) (fun k hk hk' => ?_) (by simp) far hE₃)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        exacts [hf, hc.1]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact tame_fit (hfr k hk.1 hk')
    refine hO (SevenLastPlain.over_of_anyOld (D₀ := (palette w.1.col).card + 1) (Ξ := X) D hn hF hH hN (by linarith) (by linarith) hb hf
      (fun k hk hk' => ⟨fit k hk'.foll, hfr k hk hk'⟩) ⟨by linarith [f1.1], f1.2⟩ ⟨by linarith [f1.1], by linarith [f1.2]⟩
      (fun h => absurd h far) bad hE₂)
  obtain ⟨hB, hR⟩ := O.rels hH
  have hg1 := (abs_le.1 (fit g hc.1.foll).1).2
  have hg2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  rw [gap_eq] at hg1
  refine hO (SevenHaltSix.over_of_fit D hn hF hH hN (Ξ := X) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) hP (fun β p hp => ⟨(hb β p hp).1, (hb β p hp).2, ?_⟩)
    (fun k hk => ⟨fit k hk.foll, ?_⟩) hE₁)
  · have := hR t (epochs_le hE)
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [(this.1 g hc.1).2.1]
    · linarith [(this.2 g hc.1).2.1]
  · by_cases h : k = f
    · rw [h]; exact bad
    · exact hfr k h hk

/-- **The same without what `g` reads**: beside `f` and `g` there are two followers of different colours, or some leader is under all of them and the colours of the leaders are `Present`.  Then
the start is over in time, wherever the target of `f` is, and whatever colour `g` takes for its own. -/
theorem over_of_onePending (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2)
    (two : (∃ i j, (i ≠ f ∧ i ≠ g) ∧ (j ≠ f ∧ j ≠ g) ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col i ≠ w.1.col j) ∨
      (Present r α c l l' ∧ UnderLeader r α c l l' f g t))
    (hE : r.EpochsBetween (oneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  refine over_of_oneRead D n8 hF hH hN hJ hb hc hf rest sink (fun a X V _ => ?_) hE
  rcases two with ⟨i, j, hi, hj, ii, ij, hne⟩ | ⟨hP, p, hp, h⟩
  · exact .inl ⟨i, j, ⟨by simp [hi.1, hi.2], ii⟩, ⟨by simp [hj.1, hj.2], ij⟩, hne⟩
  · refine barred_of_under D tm (crowd_eight D n8 f g) hP (fun k hk hk' => tame_views V (by simp) hk hk'.foll) ⟨p, hp, fun i hi => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact h i hi.1 hi.2

/-- **What is left of a last step with one follower `f` pending** (case D).  `g` takes the colour `a` for its own and reads the level `X`.  All followers beside `f` and `g` have this colour `a`; let
`R` be their row under `X`.  No leader is under all of them, if the colours of the leaders are `Present`.  If `a` is the true colour of `g`, then `f` has another colour, `Present` holds, and the
target of `f` is at least `3/4` below its row.  And the way of `f` crosses a height of a service at the level `R`: it comes to `R`, up to `1/4`, or to the row of `f` under `R`. -/
def Crosses (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' f g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  (∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) ∧ (Present r α c l l' → ¬ UnderLeader r α c l l' f g t) ∧
    (a = w.1.col g → w.1.col f ≠ a ∧ Present r α c l l' ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) ∧
    ((row X (rk (palette w.1.col) a) - 1 / 4 ≤ (plc r α c t f).2 ∧ (tgt r α c t f).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4) ∨
      (rowOf w.1.col (row X (rk (palette w.1.col) a)) f ≤ (plc r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col (row X (rk (palette w.1.col) a)) f))

/-- **If the state is not `Barred` beside `f` and `g`, then `Crosses` holds.** -/
theorem crosses_of (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) {a : Fin w.1.m} {X : ℝ} (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hc : SevenLooseCut.Called r α c t g) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2)
    (V : Views w.1.col (plc r α c t) g a X) (far : a = w.1.col g → Present r α c l l' ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4))
    (bar : ¬ Barred r α c l l' {f, g} X (plc r α c t) t) : Crosses r α c l l' f g a X t := by
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨i, hi, hig, -, hi'⟩ := foll_ne tm (by omega) D.even f g g
  have one : ∀ j, j ≠ f → j ≠ g → Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col i := fun j hj hjg hj' => by_contra fun h =>
    bar (.inl ⟨j, i, ⟨by simp [hj, hjg], hj'⟩, ⟨by simp [hi, hig], inner_of tm hi'⟩, h⟩)
  have ha : a = w.1.col i := by
    by_contra hne
    refine bar (.inr (.inr ⟨g, by simp, fun k hk hk' => ?_⟩))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [(D.look hc.2.1).1]
    exact band_near V.mem (by rw [one k hk.1 hk.2 hk']; exact hne) V.own.1 V.own.1
  have rows : ∀ k, k ∉ ({f, g} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c t k).1 → rowOf w.1.col X k = row X (rk (palette w.1.col) a) := fun k hk hk' => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    unfold rowOf; rw [one k hk.1 hk.2 hk', ha]
  refine ⟨fun j h1 h2 h3 => (one j h1 h2 h3).trans ha.symm, fun hP ⟨p, hp, h⟩ => ?_, fun hag => ⟨fun hfa => ?_, far hag⟩, ?_⟩
  · refine bar (barred_of_under D tm (crowd_eight D n8 f g) hP (fun k hk hk' => tame_views V (by simp) hk hk'.foll) ⟨p, hp, fun k hk => ?_⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h k hk.1 hk.2
  · -- else all robots have one colour
    have all : ∀ j, Foll w.1.n (plc r α c t j).1 → w.1.col j = a := fun j hj => by
      by_cases h1 : j = f
      · rw [h1]; exact hfa
      by_cases h2 : j = g
      · rw [h2]; exact hag.symm
      exact (one j h1 h2 (inner_of tm hj)).trans ha.symm
    have any : ∀ j, w.1.col j = a := fun j => by
      rcases tm.foll_or j with h | ⟨β, h⟩
      · exact all j h
      · obtain ⟨k, hk, hk'⟩ := (far hag).1 j ((D.third h).imp And.right And.right)
        rw [← hk']; exact all k (D.inner t hk).foll
    obtain ⟨j₁, j₂, hj⟩ := tm.two
    exact hj ((any j₁).trans (any j₂).symm)
  · exact cross_of (fun h => bar (.inr (.inr ⟨f, by simp, fun k hk hk' => by rw [rows k hk hk']; exact h⟩))) sink

/-- **What a last step after `LooseOrder` looks like.**  From a state with `LooseOrder`, in time: the start is over, or there is a halt, which `SevenHaltSix.over_after_halt` ends, or there is a first
last step `t`.  `Loose` holds **at `t` itself**: no old target of a follower is above its place, and there is no homecoming.  `k` epochs follow. -/
theorem over_or_first (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : 4 * (palette w.1.col).card + 4 ≤ J * (δ / α))
    (K : SevenLooseInner.LooseOrder r α c b b' l l' s) {k : ℕ}
    (hE : r.EpochsBetween (SevenLooseInner.boundLast w.1.n (palette w.1.col).card (δ / α) H N + (SevenHaltSix.haltEpochs J N (SevenStartEnds.size δ w.1) + (N + 2 + 1) + k)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧ r.EpochsBetween k t T := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  obtain ⟨u, E₁, E₂⟩ := epochs_add _ hE
  have hu := epochs_le E₂
  rcases SevenLooseInner.over_or_last D hn hF hH hN K E₁ with ⟨v, hv, h⟩ | ⟨t, t1, t2, h⟩
  · exact hO ⟨v, hv.trans hu, h⟩
  have E₃ := epochs_earlier t2.le E₂
  rcases h with h | h
  swap
  · exact hO (SevenHaltSix.over_after_halt D hn hF hH hN hJ h (epochs_fewer E₃ (by omega)))
  have hex : ∃ v, s ≤ v ∧ LastStep r α c v := ⟨t, t1, h⟩
  obtain ⟨m1, m2⟩ := Nat.find_spec hex
  have m3 : Nat.find hex ≤ t := Nat.find_min' hex ⟨t1, h⟩
  have E₄ := epochs_earlier m3 E₃
  have first : ∀ v, s ≤ v → v < Nat.find hex → ¬ LastStep r α c v := fun v h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  exact hx ⟨_, m1, m2, first, SevenLooseReturn.loose_on O hB0 hR hN' (epochs_fewer E₄ (by omega)) K.loose (fun v h1 h2 h3 => first v h1 h2 (SevenLooseInner.LastRise.last h3)) _ m1 le_rfl,
    epochs_fewer E₄ (by omega)⟩

/-- **`LooseOrder` holds up to the first last step `t`, and at `t` itself**, if no leader has its target outside at `t`; no leader is outside, or has its target there, in this time.
`SevenLooseInner.kept_through` stops `outEpochs N` epochs before `t`. -/
theorem order_upto (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hO : ∀ u ≤ T, ¬ Over r α c u) (K : SevenLooseInner.LooseOrder r α c b b' l l' s) (st : s ≤ t)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (h1 : offs b (tgt r α c t l).1 ≤ 0) (h2 : offs b' (tgt r α c t l').1 ≤ 0)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) :
    ∀ v, s ≤ v → v ≤ t → SevenLooseInner.Indoors r α c b b' l l' v ∧ SevenLooseInner.LooseOrder r α c b b' l l' v := by
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have L := SevenLooseReturn.loose_on O hB0 hR hN' hE' K.loose fun v h1 h2 h => first v h1 h2 (SevenLooseInner.LastRise.last h)
  have inside : ∀ v, s ≤ v → v ≤ t → offs b (plc r α c v l).1 ≤ 0 ∧ offs b' (plc r α c v l').1 ≤ 0 := fun v h3 h4 => by
    have h5 : ¬ (0 < offs b (plc r α c v l).1 ∨ 0 < offs b' (plc r α c v l').1) := fun h => by
      obtain ⟨u, hu, h⟩ := SevenLooseReturn.over_of_place_out D hF hH hN (L v h3 h4) h (epochs_earlier h4 hE)
      exact hO u hu h
    exact ⟨not_lt.1 fun h => h5 (.inl h), not_lt.1 fun h => h5 (.inr h)⟩
  -- a target outside stays until the next *Look*, which is then outside
  have out : ∀ {β p}, (∀ v, s ≤ v → v ≤ t → offs β (plc r α c v p).1 ≤ 0) → offs β (tgt r α c t p).1 ≤ 0 → ∀ k v, s ≤ v → v + k = t → offs β (tgt r α c v p).1 ≤ 0 := by
    intro β p hp ht k
    induction k with
    | zero => rintro v - rfl; exact ht
    | succ k ih =>
      intro v h3 h4
      have h5 := ih (v + 1) (by omega) (by omega)
      rcases D.one v p with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, -⟩
      · rwa [e2] at h5
      · rw [e0]; exact hp v h3 (by omega)
  have J : ∀ v, s ≤ v → v ≤ t → SevenLooseInner.Indoors r α c b b' l l' v := fun v h3 h4 =>
    ⟨⟨(inside v h3 h4).1, out (fun v h5 h6 => (inside v h5 h6).1) h1 (t - v) v h3 (by omega)⟩,
      (inside v h3 h4).2, out (fun v h5 h6 => (inside v h5 h6).2) h2 (t - v) v h3 (by omega)⟩
  have key : ∀ v, s ≤ v → v ≤ t → SevenLoosePending.HalfKept r α c b l v ∧ SevenLoosePending.HalfKept r α c b' l' v := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => ⟨K.half, K.half'⟩
    | succ v hv ih =>
      intro h
      obtain ⟨i3, i4⟩ := ih (by omega)
      have j1 := J v hv (by omega)
      have j2 := J (v + 1) (by omega) h
      have hl := first v hv (by omega)
      have E := epochs_earlier h hE'
      have S := (L v hv (by omega)).sink
      exact ⟨SevenLooseInner.half_next O.symm hn hB0 (fun t ht => (hR t ht).symm) hN' E j1.symm j2.symm hl S i3, SevenLooseInner.half_next O hn hB0 hR hN' E j1 j2 hl S i4⟩
  exact fun v h3 h4 => ⟨J v h3 h4, L v h3 h4, (key v h3 h4).1, (key v h3 h4).2⟩

/-- **`LooseOrder` holds at the first last step itself**, if no leader has its target outside then. -/
theorem order_at (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hO : ∀ u ≤ T, ¬ Over r α c u) (K : SevenLooseInner.LooseOrder r α c b b' l l' s) (st : s ≤ t)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (h1 : offs b (tgt r α c t l).1 ≤ 0) (h2 : offs b' (tgt r α c t l').1 ≤ 0)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) : SevenLooseInner.LooseOrder r α c b b' l l' t :=
  (order_upto D hn hF hH hN hO K st first h1 h2 hE t st le_rfl).2

/-- **A pending follower `f` of a half that is `HalfKept`, with the leader of this half on its base column**: this leader hangs, place and target more than `3/4` above some
follower; or the call of `f` was for a wrong rank, and the target of `f` is at least `1` above its row under the reading `X` that the others of the half fit. -/
theorem hangs_or_wrong (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (J : SevenLooseInner.Indoors r α c b b' l l' t) (K : SevenLoosePending.HalfKept r α c b' l' t)
    (h1 : (plc r α c t l').1 = b') (hf : f ∈ SevenSeenService.halfOf (plc r α c t) b') (old : tgt r α c t f ≠ plc r α c t f)
    (sink : (tgt r α c t f).2 < (plc r α c t f).2) :
    SevenLoosePending.Hangs r α c l' t ∨ ∃ X, (∀ q ∈ SevenSeenService.halfOf (plc r α c t) b', q ≠ f → (plc r α c t q).2 = X ∨ (plc r α c t q).2 = rowOf w.1.col X q) ∧
      (plc r α c t f).2 ≤ X ∧ rowOf w.1.col X f + 1 ≤ (tgt r α c t f).2 := by
  obtain ⟨ν, a, V, K⟩ := K
  obtain ⟨F, hi, ha, -⟩ := SevenLooseInner.nums_at D hn J V
  have hρ : ∀ g ∈ SevenSeenService.halfOf (plc r α c t) b', (3 / 2 : ℝ) ≤ SevenSeenService.below w.1.col g := F.row
  have e1 : ∀ X q, rowOf w.1.col X q = X - SevenSeenService.below w.1.col q := fun X q => by unfold rowOf row SevenSeenService.below; ring
  have hν := hρ ν V.mem
  rcases K with ⟨K, hw⟩ | ⟨k1, k2, -⟩
  swap
  · exact .inl ⟨ν, hi ν V.mem, by linarith, by linarith⟩
  obtain rfl : f = ν := by_contra fun h => old (hw f hf h)
  rcases K.pend sink with ⟨k1, k2, -⟩ | ⟨X, x1, x2, -, x3 | ⟨-, x3⟩⟩
  · exact .inl ⟨f, hi f hf, by linarith, by linarith⟩
  · exact .inr ⟨X, fun q hq hne => (x1 q hq hne).imp id fun h => by rw [e1]; exact h.1, x2, by rw [e1]; exact x3⟩
  · have a0 : 0 < a := by
      obtain ⟨ν₁, a₁, V₁, q₁, hq₁, hne⟩ := SevenLooseHalves.nearest_ex (team_le D (J.all D)) (D.cells t) hn D.even (D.lead' t).1
      by_cases h : q₁ = f
      · exact (F.pos ν₁ V₁.mem).1.trans (ha ν₁ V₁.mem fun h' => hne (h.trans h'.symm))
      · exact (F.pos q₁ hq₁).1.trans (ha q₁ hq₁ h)
    obtain ⟨e2, -, -, g, hg, hlt⟩ := x3 (by rw [h1, offs_base D.b0', neg_zero]; exact a0)
    exact .inl ⟨g, SevenLooseHalves.mem_folls.1 hg, hlt, by rw [e2]; exact hlt⟩

/-- The number of epochs that `over_or_left` needs. -/
def leftEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ :=
  SevenLooseInner.boundLast n κ ρ H N + (SevenHaltSix.haltEpochs J N S + (N + 2 + 1) +
    (oneEpochs J N S + SevenLooseReturn.outEpochs N + (J + N + 8 + SevenLastMono.sunkEpochs J N S + SevenLastStart.startEpochs n κ ρ H J N S)))

/-- **From `LooseOrder`, what is left**, even `n ≥ 8`: in time the start is over, or there is a first last step `t`, `Loose` holds at `t`, and one of these is true:
(A) no follower is called at `t` with all leaders on their base columns; (B) some leader has an old target that is not on its base column; (C) two followers have old targets; (D) a follower `g`
is called, all leaders are on their base columns with their targets, all followers beside `f` rest, and `Crosses` holds for `f` and for what `g` reads.  In (D) `f` itself has an old target, **or**
all followers rest, `g` takes a colour for its own that it does not have, and some leader has an old target on its base column.  Up to `t`, and at `t`, `LooseOrder` holds and no leader is outside,
unless a leader has its target outside at `t`. -/
theorem over_or_left (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLooseInner.LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) →
        ∀ v, s ≤ v → v ≤ t → SevenLooseInner.Indoors r α c b b' l l' v ∧ SevenLooseInner.LooseOrder r α c b b' l l' v) ∧
      ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧
          (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧ Views w.1.col (plc r α c t) g a X ∧ Crosses r α c l l' f g a X t ∧
          (tgt r α c t f ≠ plc r α c t f ∨ (tgt r α c t f = plc r α c t f ∧ a ≠ w.1.col g ∧ ∃ p, (p = l ∨ p = l') ∧ tgt r α c t p ≠ plc r α c t p)))) := by
  have hn : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 := hH.1
  unfold leftEpochs at hE
  obtain ⟨A, hA⟩ : ∃ A, A = oneEpochs J N (SevenStartEnds.size δ w.1) + SevenLooseReturn.outEpochs N := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = J + N + 8 + SevenLastMono.sunkEpochs J N (SevenStartEnds.size δ w.1) +
    SevenLastStart.startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) := ⟨_, rfl⟩
  rw [← hA, ← hA'] at hE
  rcases over_or_first (k := A + A') D hn hF hH hN (J := J) (by linarith) K hE with h | ⟨t, t1, hL, first, S, E⟩
  · exact .inl h
  have E₁ : r.EpochsBetween (oneEpochs J N (SevenStartEnds.size δ w.1)) t T := epochs_fewer E (by rw [hA]; omega)
  have E₂ := epochs_fewer E (Nat.le_add_left A' A)
  rw [hA'] at E₂
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have tT := epochs_le E
  have LO : (∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) →
      ∀ v, s ≤ v → v ≤ t → SevenLooseInner.Indoors r α c b b' l l' v ∧ SevenLooseInner.LooseOrder r α c b b' l l' v := fun h =>
    order_upto D hn hF hH hN (fun u hu h => hO ⟨u, hu, h⟩) K t1 first (h b l (D.lead t)) (h b' l' (D.lead' t)) (epochs_fewer E (by rw [hA]; omega))
  have hx' := fun h => hx ⟨t, t1, tT, hL, first, S, LO, h⟩
  obtain ⟨x1, x2, x3, x4⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨fun h => hx' (.inl h), fun h => hx' (.inr (.inl h)), fun h => hx' (.inr (.inr (.inl h))), fun h => hx' (.inr (.inr (.inr h)))⟩
  obtain ⟨g, hc, hb₀⟩ := not_not.1 x1
  have hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β := fun β p hp => ⟨hb₀ β p hp, by_contra fun h => x2 ⟨β, p, hp, h⟩⟩
  have tm := team_le D fun β p hp => (by rw [hb₀ β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  by_cases h0 : tgt r α c t = plc r α c t
  · exact hO (SevenLastStart.over_of_restStep D n8 hF hH hN (by linarith) h0 hb₀ hL E₂)
  obtain ⟨f, hf, hfg, rest⟩ : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i := by
    by_cases hp : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ tgt r α c t f ≠ plc r α c t f
    · obtain ⟨f, hf, hft⟩ := hp
      exact ⟨f, hf, fun h => hft (by rw [h]; exact (D.look hc.2.1).1), fun i hi hi' => by_contra fun h => x3 ⟨i, f, hi, hi', hf, h, hft⟩⟩
    · obtain ⟨f, hf, -, -, hf'⟩ := foll_ne tm hn D.even g g g
      exact ⟨f, inner_of tm hf', hf, fun i _ hi' => by_contra fun h => hp ⟨i, hi', h⟩⟩
  -- `f` has an old target, or a leader has one, and then `g` does not read its true colour
  have pending : ∀ {a X}, Views w.1.col (plc r α c t) g a X → (a = w.1.col g → Present r α c l l' ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) →
      tgt r α c t f ≠ plc r α c t f ∨ (tgt r α c t f = plc r α c t f ∧ a ≠ w.1.col g ∧ ∃ p, (p = l ∨ p = l') ∧ tgt r α c t p ≠ plc r α c t p) := fun {a X} V far => by
    refine (em (tgt r α c t f = plc r α c t f)).symm.imp id fun hft => ⟨hft, fun hag => ?_, ?_⟩
    · have h1 := (far hag).2
      have h2 := (abs_le.1 (V.others f hfg hf.foll).1).1
      rw [gap_eq] at h2
      rw [hft] at h1
      unfold rowOf row at h1; linarith
    · by_contra hno
      push Not at hno
      refine h0 (funext fun i => ?_)
      rcases tm.foll_or i with hi | ⟨β, hi⟩
      · by_cases hif : i = f
        · rw [hif]; exact hft
        · exact rest i hif (inner_of tm hi)
      · exact hno i ((D.third hi).imp And.right And.right)
  exact hO (over_of_oneRead D n8 hF hH hN hJ hb hc hf rest (S.sink f hf)
    (fun a X V far => by_contra fun h => x4 ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, crosses_of D n8 hb₀ hc (S.sink f hf) V far h, pending V far⟩) E₁)

/-- **A rest at any time, with no leader outside, is `LooseOrder`.** -/
theorem order_of_rest (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (h0 : tgt r α c s = plc r α c s)
    (W : offs b (plc r α c s l).1 ≤ 0 ∧ offs b' (plc r α c s l').1 ≤ 0) : SevenLooseInner.LooseOrder r α c b b' l l' s := by
  have hin : ∀ β p, Leads (plc r α c s) β p → offs β (plc r α c s p).1 ≤ 0 := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [W.1, W.2]
  refine ⟨⟨fun g _ => by rw [h0], .inl ⟨W.1, fun h => ?_⟩, .inl ⟨W.2, fun h => ?_⟩⟩, SevenLooseInner.half_at_rest D.symm hn hin h0, SevenLooseInner.half_at_rest D hn hin h0⟩
  · rw [h0] at h; exact absurd h (not_lt.2 W.1)
  · rw [h0] at h; exact absurd h (not_lt.2 W.2)

end runs

end SevenLastPending

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
