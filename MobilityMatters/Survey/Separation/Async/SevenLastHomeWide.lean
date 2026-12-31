module

public import MobilityMatters.Survey.Separation.Async.SevenCallerChain
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOld

@[expose] public section

/-!
# Even teams, a last step with both leaders on their base columns: the other order of the ranks, more colours, and targets inside

Hub task 7751, after 7741 (`SevenLastHomeOld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

**Case B, both leaders home**: at the first last step `t` both leaders are exactly on their base columns, and `l'` has its target off its base column.  Task 7741 closed the state `Left`: one follower `v` of another colour, in the
half of `l`, and the rank of the common colour `a` is smaller than the rank of `v`.

## Results

1. **The other order of the ranks is closed** (`over_of_leftWide`), for all even `n ≥ 8` and any scheduler: `LeftWide` is `Left` with "the colour of `v` is not `a`" in place of "the rank of `a` is smaller".  The start is over in time, with the
   same number of epochs, `J + N + 5`.  So there is no admitted run from such a state that is never over.
2. **The target of `l` strictly inside too**: closed by the same theorem if the rank of `v` is smaller than the rank of `a` and `l`, place and target, is less than `Y + 23/12` high.  The other order of the ranks stays open here.
3. **More colours** (`over_of_wide`, `over_of_many`): any number of colours and any even team, from the state `Wide`.  It asks for two followers `g`, `g'` in the half of `l` that rest on their rows and call no leader.  For even `n ≥ 12` they exist
   if all followers of this half beside one `v` rest on their rows (`two_free`), and `Many` does not name them.
4. **When a leader at home has its target strictly inside** (`top_of_step`): at the first last step after a rest no follower is above this leader, for even `n ≥ 6`, or the start is over in time.  So in the state of 1, with the rank of `v` below the
   rank of `a`, **the target of `l'` is never strictly inside** (`no_dive`); only a target outside is left there.  With the other order of the ranks `l'` is then exactly at the height `Y` (`dive_row`, `n ≥ 8`), as in the run of task 7741.

**Case B with both leaders home is not closed**, see below.

## Why

Let `X` be the height under which the followers are near their rows, `F` the lowest row or the row of `l'`, and `M` a height at most `1/2` above each row.
* **A good view is a final one for `X`** (`Sty.view`).  A service would need `g` and `g'` at the same level or on the way down (`Sty.no_service`); a final phase for another height would have both `g` and `g'` as callers.
* **A place of `l'` is lost** (`Gone`) if it is outside, or below `F`, or strictly inside and not above `M`.  Then `l` has no good view (`Sty.blind`).  A lost `l'` stays lost (`Held.gone`): below `F` a good view leads at most to a place below `F`
  (`Sty.sink`); strictly inside no view is good (`Sty.no_final`), and the leader goes straight down, as it is at most `3/4` above the lowest follower (`straight`).
* **`l` does not go inside from its base column** (`Sty.look`).  If it goes there with its old target, it is below `X - 7/12` and has no good view from there either.
* All this lasts (`Held.next`), and `g` does not move.  A leader without a good view ends the start beside a follower that rests (`lone_end`).  Here `SevenLastMono.blind_beside` is not used for a leader strictly inside; `lone_end` treats it.
* **Item 4**: the place of the leader has not changed since its last look, as its target is strictly inside and its place is not.  The view was a good one, as a bad view gives no target strictly inside from the base column.  A final view gives a target on the
  base column.  So it saw a service, and on its base column it is at the height of this service (`top_view`), which no follower exceeds.  From then on followers only sink, before the first last step (`SevenLastOutsideOld.sinks`).

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Bounds* are `hF : IsFrame`, `hH : Low` (in the frame each leader is at most `H` above each robot), `hN` and `hJ`
(lower bounds for `N`, `J`).  *Epochs* are `J + N + 5` epochs from the time of the state.  *Near* is: all followers, places and targets, are at most `1/4` from their rows under `X`.

`LeftWide` at `t`, in full: both leaders exactly on their base columns (`home`, `home'`); the target of `l` not inside, or the rank of `v` below the one of `a` and `l`, place and target, below `Y + 23/12` (`aim`); `l'` not above `Y` and its target below `Y` or
outside, or the rank of `v` below the one of `a`, the target of `l'` strictly inside, and place and target not above `Y + 1/2` (`aim'`); `v` a follower in the half of `l` (`fv`, `ov`); all other followers of one colour `a` (`one`), not the colour of `v` (`ne`);
`l` has the colour of `v` (`cl`), `l'` the colour `a` (`cl'`); the followers of the half of `l` beside `v` at `Y`, places and targets (`half`); Near for the `X` that has `Y` as the row of `a` (`near`).

`Wide` at `t`, in full: `g ≠ g'` followers of the half of `l` (`mg`, `mg'`, `gg`), neither of them `Nearest` for a leader (`free`, `free'`); this half has two colours (`mix`); `F` is the lowest row, or the row of `l'` while both leader colours
occur among the followers (`floor`); `M` is at most `1/2` above each row (`high`); and `Held`: Near, `g` and `g'` rest on their rows (`rest`, `rest'`), `l'` is below `X - 7/12` or outside (`low`), its way to the target, the first point left out, is `Gone`
(`way`), and `l` is on its base column or outside with its target not inside (`Rim`), or `l`, place and target, is below `X - 7/12` and two followers of its half have rows below the row of a third one (`side`).

`Many` at `t`, in full: Near; the followers of the half of `l` beside `v` rest on their rows (`half`); `mix`, `floor`, `high`, `way`, `side` as in `Wide`; `l'` below `X - 7/12` (`low`).

*View* is `C : Sty`, the places of `Wide` at one time with no leader outside, `n` even, `Team`.  *Open* is `O : Opn` (`D`, a frame, not over up to `T`), `K : Crew` (the parts of `Wide` that do not change), `S : Held` and `t ≤ T`.
*Rested* is `RestRooted` at `s`, `s ≤ t`, and no last step from `s` to `t`, `t` not counted.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_leftWide`** | `D`, `8 ≤ n`, Bounds, `K : LeftWide` at `t`, Epochs | PROVED, over time |
| **`over_of_wide`** | `D`, Bounds, `K : Wide` at `t`, Epochs | PROVED, over time |
| **`over_of_many`** | `D`, `12 ≤ n`, Bounds, `z`, `z'` (no leader outside at `t`), `K : Many` at `t`, Epochs | PROVED, over time |
| **`top_of_step`** | `O : Opn`, `6 ≤ n`, `hH`, `hN`, Rested, `N + 3` epochs from `t` to `T`, `hi` (a follower); in the conclusion: the leader on its base column, its target strictly inside | PROVED, over time |
| **`no_dive`** | as `top_of_step` without `hi`; `S : LeftWide` at `t`, `lt` (the rank of `v` below the one of `a`) | PROVED, over time |
| `dive_row` | as `no_dive` with `8 ≤ n`, the other order of the ranks (`lt`), and `h` (the target of `l'` strictly inside) | PROVED, over time |
| `top_of_aim` | `D`, `6 ≤ n`, `s ≤ t`, `h0` (`l'` rests at `s`), `L` (`Loose` from `s` to `t`), `hx` (`l'` on its base column), `hz` (its target strictly inside), `hi` | PROVED, over time |
| `top_view` | `Team`, `Cells`, `6 ≤ n`, `n` even, `hl` (a leader), `hT` (its look), `hS : Snd`, `hin` (no leader outside), `hx` (on its base column), `hz` (new target off it), `hf` (a follower) | PROVED, one look |
| `leftWide_of_left` | `K : SevenLastHomeOld.Left` | PROVED: `Left` is a part of `LeftWide` |
| `Held.ends` | Open at `s` without `t ≤ T`, `hH`, `hN`, `hJ`, Epochs | PROVED, over time: no such open run |
| `Held.next` | Open | PROVED, one step |
| `Held.gone` | Open; `hl` (`l'` looks), `h` (its place is `Gone`), `b0`, `b1` | PROVED, one look |
| `lone_end` | `O : Opn`, `hB0`, `hR` (`Rel` for both leaders up to `T`), `hN`, `hg` (a follower); from `s` to `T`: no `HomeX`, no good view of `l'` when it looks, `g` rests at `y`; the target of `l'` at `s` below a bound; epochs `J + (N + 3) + 1` | PROVED, over time |
| `Held.sty`, `Held.no_home`, `Held.blind` | `S`, `K : Crew`; for `sty`, `blind` also `D`; for `sty` `z`, `z'` (no leader outside); for `blind` `h` (`l'` is `Gone`) | PROVED, one state |
| `Crew.top`, `Crew.low`, `same`, `low_way` | `K : Crew`, for `low` also `h`; `D`; `h1`, `h2`, `b0`, `b1` | PROVED |
| `two_free`, `one_nearest`, `not_nearest` | `Team`, `n` even, the bases; `12 ≤ n` for `two_free`; for the others the followers and their `Nearest`, or a follower of the colour of the leader in the other half | PROVED, one state |
| `Sty.view`, `Sty.blind` | View; for `view` `hp` (a leader), `hS : Snd`; for `blind` `hR : Floor`, `hd` (`l'` off its base column or below `F`) | PROVED, one view |
| `Sty.look`, `Sty.sink`, `Sty.foll` | View; `hT` (the look), `hW` (no `WaitX`); for the first two `hS : Snd`; for `sink` `hR : Floor`, `hlow` (`l'` below `F`); for `foll` `hi` (a follower) | PROVED, one look |
| `Sty.no_service`, `Sty.no_final` | View; `hP` (colours of the palette; only the first), `hκ` (true colours beside `i`); for `no_final` `hp`, `hx`, `hlow` (a leader off its base column, below `X - 7/12`) | PROVED, one view |
| `Sty.home_of_snd` | View; `hp`, `hlow` (a leader below `X - 7/12`), `hq` (a leader), `hS` (it has a good view) | PROVED, one view |
| `straight` | `5 ≤ n`, `hl` (a leader), `hT`, `hH` (no `HomeX`), `hWt` (no `WaitX`), `hS` (no good view), `hW`, `hlo` (`W` is the least height of a follower), `h1`, `h2`, `h3` (where the leader is) | PROVED, one look |
| `no_home` | `hm : Mixed`, `near` (all followers at most `1/4` from their rows) | PROVED, one state |
| `Sty.lead_or`, `Sty.no_call`, `Sty.pick`, `Sty.no_home`, `Sty.level` | View; for `lead_or`, `no_call` `hp`; for `no_call` `h` (not `Nearest`) | PROVED, one state |
| the other lemmas (`Lower.mixed`, `Same.*`, `Floor.*`, `int_zero`, `int_half`, `height`, `desc_at`, `desc_one`, `bases`, `seen_true`, `row_le`) | as stated | PROVED: numbers, unfolding |
| `LeftWide`, `Wide`, `Many`, `Held`, `Crew`, `Gone`, `Sty`, `Mem`, `Mixed`, `Lower`, `Nearest`, `Floor`, `Same` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **The target of `l` strictly inside** if the rank of `a` is smaller than the rank of `v` (then `v` alone is lower than the others, and can obey a signal of `l`), or if `l` or its target is `Y + 23/12` or more high.
* **The colours**: all followers of the half of `l` have one colour (so `v` in the half of `l'` only); with `F` above the lowest row, a leader whose colour no follower has.  In `LeftWide` also: `l'` with the colour of `v`, or `l` with the colour `a`.
* **No two followers in the half of `l` that rest on their rows and call no leader.**  For `n = 8` and `n = 10` their existence is a hypothesis of `over_of_wide`.
* **Followers more than `1/4` from their rows**, or, in `LeftWide` and `Many`, a second follower of the half of `l` that is off its row.
* **`l'` too high**: at `X - 7/12` or more and not outside, or with a way to its target that is not `Gone`: a target strictly inside above `M`, or a target on the base column not below `F`.
* **Which states occur.**  Only item 4 is shown.  It is not shown that a first last step leads to `LeftWide`, `Wide` or `Many`, nor that these states are reached, nor that a target outside occurs.  No run is given that is not over.
* **Two or more old follower targets** and **case A2.1**; **case C**; `n = 6`.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so do odd teams here and the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeWide

open SevenSpan (plc tgt)
open SevenHaltSix (Rim)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy lev)
open SevenSeenOver (lev_gap)
open SevenLastBadInside (Shown)
open SevenLooseBreak (Low Opn Rel)
open SevenLooseHalt (inner_of ne_of)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_end offs_inj)
open SevenLastHomeOld (top shown_seen gap_diff not_out in_of_snd)

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col κ : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ Ξ X F M s : ℝ} {l l' i f f' p q g g' : Fin n} {z : ℝ × ℝ}

/-- `f` is a follower of the half of the base `b`. -/
def Mem (x : Fin n → ℝ × ℝ) (b : ℝ) (f : Fin n) : Prop := Inner n (x f).1 ∧ Own b (x f).1

/-- **The half of `b` has followers of two colours.** -/
def Mixed (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b : ℝ) : Prop := ∃ u u', Mem x b u ∧ Mem x b u' ∧ col u ≠ col u'

/-- **Two followers of the half of `b` have rows below the row of a third one.** -/
def Lower (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b : ℝ) : Prop :=
  ∃ u f f', Mem x b u ∧ Mem x b f ∧ Mem x b f' ∧ f ≠ f' ∧ rk (palette col) (col u) < rk (palette col) (col f) ∧ rk (palette col) (col u) < rk (palette col) (col f')

/-- `g` is the nearest follower of the colour of `p`, seen from `β`: the one that would call the leader `p`. -/
def Nearest (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (β : ℝ) (p g : Fin n) : Prop :=
  col g = col p ∧ ∀ f, Inner n (x f).1 → col f = col p → |(x g).1 - β| ≤ |(x f).1 - β|

/-- **The height `F` under which the leader `p` is lost**: the lowest row; or the row of `p`, if each leader has the colour of some follower. -/
def Floor (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (X F : ℝ) (p q : Fin n) : Prop :=
  F = row X (palette col).card ∨ (F = rowOf col X p ∧ (∃ f, Inner n (x f).1 ∧ col f = col p) ∧ ∃ f, Inner n (x f).1 ∧ col f = col q)

theorem Lower.mixed (h : Lower x col b) : Mixed x col b := by
  obtain ⟨u, f, -, hu, hf, -, -, h1, -⟩ := h
  exact ⟨u, f, hu, hf, fun h => by rw [h] at h1; exact lt_irrefl _ h1⟩

/-- The same followers on the same columns. -/
def Same (x x' : Fin n → ℝ × ℝ) : Prop := ∀ f, Inner n (x f).1 → Inner n (x' f).1 ∧ (x' f).1 = (x f).1

theorem Same.mem (h : Same x x') (hf : Mem x b f) : Mem x' b f := by
  obtain ⟨h1, h2⟩ := h f hf.1
  exact ⟨h1, by rw [h2]; exact hf.2⟩

theorem Same.mixed (h : Same x x') (H : Mixed x col b) : Mixed x' col b := by
  obtain ⟨u, u', h1, h2, h3⟩ := H; exact ⟨u, u', h.mem h1, h.mem h2, h3⟩

theorem Same.lower (h : Same x x') (H : Lower x col b) : Lower x' col b := by
  obtain ⟨u, f, f', h1, h2, h3, h4⟩ := H; exact ⟨u, f, f', h.mem h1, h.mem h2, h.mem h3, h4⟩

theorem Same.floor (h : Same x x') (H : Floor x col X F p q) : Floor x' col X F p q :=
  H.imp_right fun ⟨h1, ⟨f, h2, h3⟩, f', h4, h5⟩ => ⟨h1, ⟨f, (h f h2).1, h3⟩, f', (h f' h4).1, h5⟩

theorem Same.nearest (h : Same x x') (hg : Inner n (x g).1) (H : Nearest x' col β p g) : Nearest x col β p g :=
  ⟨H.1, fun f hf hc => by have := H.2 f (h f hf).1 hc; rwa [(h f hf).2, (h g hg).2] at this⟩

theorem Floor.le_row (h : Floor x col X F p q) : F ≤ rowOf col X p := by
  rcases h with h | ⟨h, -⟩
  · have : (rk (palette col) (col p) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    rw [h]; unfold rowOf row; linarith
  · exact h.le

theorem Floor.le_top (h : Floor x col X F p q) : F ≤ X - 3 / 2 := h.le_row.trans (rowOf_le col X p)

theorem Floor.ge (h : Floor x col X F p q) : row X (palette col).card ≤ F := by
  rcases h with h | ⟨h, -⟩
  · exact h.ge
  · have : (rk (palette col) (col p) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    rw [h]; unfold rowOf row; linarith

theorem int_zero {a b : ℕ} (h : |(a : ℝ) - b| ≤ 1 / 2) : a = b := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_trichotomy a b with h3 | h3 | h3
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h3
    linarith
  · exact h3
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h3
    linarith

theorem int_half {a b k : ℕ} (h : |(a : ℝ) - b - k - 1 / 2| ≤ 1 / 4) : False := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases Nat.lt_or_ge (b + k) a with h3 | h3
  · have : (b : ℝ) + k + 1 ≤ a := by exact_mod_cast h3
    linarith
  · have : (a : ℝ) ≤ b + k := by exact_mod_cast h3
    linarith

theorem height (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (X : ℝ) (j : Fin n) : (x j).2 = X - rk (palette col) (col j) - 1 / 2 + gap col x X j := by
  unfold gap rowOf row; ring

/-- A follower on its way down in a service: its leader is exactly at the signal point. -/
theorem desc_at (tm : Team x col e) (hl : Leads x b l) (hf : Foll n (x f).1) (ho : Own b (x f).1)
    (hD : Descends n (palette col) (Shown x κ s) Ξ (((x f).1, (x f).2 - s), κ f)) :
    ((x l).1, (x l).2 - s) = sig n (palette col).card b Ξ (x f).1 (rk (palette col) (κ f)) := by
  obtain ⟨b₁, hb, og, -, q, hq, hw, h⟩ := hD
  obtain ⟨j, rfl⟩ := Shown.ex hq
  obtain rfl := own_unique hb hl.1 (tm.onCol hf) og ho
  obtain rfl := tm.lead_one ⟨hb, hw⟩ hl
  exact h

/-- In one half at most one follower is on its way down. -/
theorem desc_one (tm : Team x col e) (hl : Leads x b l) (hP : ∀ j, κ j ∈ palette col) (hf : Foll n (x f).1) (ho : Own b (x f).1) (hf' : Foll n (x f').1) (ho' : Own b (x f').1)
    (hD : Descends n (palette col) (Shown x κ s) Ξ (((x f).1, (x f).2 - s), κ f)) (hD' : Descends n (palette col) (Shown x κ s) Ξ (((x f').1, (x f').2 - s), κ f')) : f = f' :=
  tm.foll_inj hf hf' (signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := ((x f).1, 0)) (T' := ((x f').1, 0)) hl.1 (tm.onCol hf) (tm.onCol hf')
    ⟨desc_at tm hl hf ho hD, rk_pos (hP f), rk_le _ _, ho, hf, by simp⟩ ⟨desc_at tm hl hf' ho' hD', rk_pos (hP f'), rk_le _ _, ho', hf', by simp⟩).2.1

/-- **The places**, no leader outside.  All followers are at most `1/4` from their rows under `X`; two followers `g`, `g'` of the half of `l` are exactly on their rows and call nobody; the leader `l'` is more
than `7/12` under `X`; the half of `l` has two colours.  The leader `l` is on its base column, or it is that low too, and then two followers of its half have rows below the row of a third one. -/
structure Sty (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g g' : Fin n) (X : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  ne : b ≠ b'
  inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1
  mg : Mem x b g
  mg' : Mem x b g'
  gg : g ≠ g'
  free : ¬ Nearest x col b l g ∧ ¬ Nearest x col b' l' g
  free' : ¬ Nearest x col b l g' ∧ ¬ Nearest x col b' l' g'
  near : ∀ i, Inner n (x i).1 → |gap col x X i| ≤ 1 / 4
  rest : gap col x X g = 0
  rest' : gap col x X g' = 0
  low : (x l').2 < X - 7 / 12
  mix : Mixed x col b
  apt : (x l).1 = b ∨ (x l).2 < X - 7 / 12 ∧ Lower x col b

theorem bases (ho : ¬ Odd n) (h1 : Base n b) (h2 : Base n b') (ne : b ≠ b') : b' = -b := by
  rcases (base_even ho).1 h1 with h1 | h1 <;> rcases (base_even ho).1 h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) ne
  · rw [h1, h2]
  · rw [h1, h2, neg_neg]
  · exact absurd (h1.trans h2.symm) ne

theorem Sty.lead_or (C : Sty x col e b b' l l' g g' X) (hp : Leads x β p) : (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
  by_cases h : β = b
  · subst h; exact .inl ⟨rfl, C.tm.lead_one hp C.lead⟩
  · have h1 := bases C.even C.lead.1 hp.1 (Ne.symm h)
    have h2 := bases C.even C.lead.1 C.lead'.1 C.ne
    obtain rfl : β = b' := h1.trans h2.symm
    exact .inr ⟨rfl, C.tm.lead_one hp C.lead'⟩

theorem Sty.no_call (C : Sty x col e b b' l l' g g' X) (h : ¬ Nearest x col b l f ∧ ¬ Nearest x col b' l' f) (hp : Leads x β p) : ¬ Caller col x β p f := fun ⟨_, h1, h2⟩ => by
  have : Nearest x col β p f := ⟨h1, fun k hk hc => h2 k hk.foll hc⟩
  rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.1 this
  · exact h.2 this

/-- One of `g`, `g'` is not the robot `i`. -/
theorem Sty.pick (C : Sty x col e b b' l l' g g' X) (i : Fin n) :
    ∃ h, h ≠ i ∧ Mem x b h ∧ gap col x X h = 0 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p h := by
  by_cases h : g = i
  · exact ⟨g', fun h' => C.gg (h.trans h'.symm), C.mg', C.rest', fun β p hp => C.no_call C.free' hp⟩
  · exact ⟨g, h, C.mg, C.rest, fun β p hp => C.no_call C.free hp⟩

/-- **These places are no service**, whatever the colours of the leaders and of one robot `i` are taken to be. -/
theorem Sty.no_service (C : Sty x col e b b' l l' g g' X) (hP : ∀ j, κ j ∈ palette col) (hκ : ∀ j, j ≠ i → Foll n (x j).1 → κ j = col j) :
    ¬ InService n (palette col) (Shown x κ s) Ξ := fun hI => by
  have r0 := height col x X
  have top : Ξ + s < X - 1 / 4 := by
    have h1 := SevenLastMono.service_high (hI.2.2 b' C.lead'.1 _ (Shown.mem l') C.lead'.2)
    have h1 : Ξ - 1 / 3 ≤ (x l').2 - s := h1
    linarith [C.low]
  let D : Fin n → Prop := fun f => Descends n (palette col) (Shown x κ s) Ξ (((x f).1, (x f).2 - s), κ f)
  have good : ∀ f, Mem x b f → ((x f).2 = Ξ + s ∨ (x f).2 = Ξ + s - rk (palette col) (κ f) - 1 / 2) ∨ D f := fun f hf => by
    rcases hI.2.1 _ (Shown.mem f) hf.1.foll with (h1 | h1) | h1
    · have h1 : (x f).2 - s = Ξ := h1
      exact .inl (.inl (by linarith))
    · have h1 : (x f).2 - s = Ξ - ((rk (palette col) (κ f) : ℝ) + 1 / 2) := h1
      exact .inl (.inr (by linarith))
    · exact .inr h1
  have le : ∀ f, Mem x b f → (x f).2 ≤ Ξ + s := fun f hf => by
    have r1 : (0 : ℝ) ≤ rk (palette col) (κ f) := Nat.cast_nonneg _
    rcases good f hf with (h | h) | ⟨-, -, -, ⟨-, h⟩, -⟩
    · exact h.le
    · linarith
    · have h : (x f).2 - s < Ξ := h
      linarith
  have tru : ∀ f, f ≠ i → Mem x b f → ¬ D f → (x f).2 = Ξ + s := fun f fi hf hD => by
    rcases good f hf with (h | h) | h
    · exact h
    · rw [hκ f fi hf.1.foll] at h
      linarith [r0 f, (abs_le.1 (C.near f hf.1)).1]
    · exact absurd h hD
  have one : ∀ f f', Mem x b f → Mem x b f' → D f → D f' → f = f' := fun f f' hf hf' h h' =>
    desc_one C.tm C.lead hP hf.1.foll hf.2 hf'.1.foll hf'.2 h h'
  rcases C.apt with hh | ⟨-, u, f, f', hu, hf, hf', ff, r1, r2⟩
  · have noD : ∀ f, Mem x b f → ¬ D f := fun f hf h =>
      SevenMixed.sig_off C.lead.1 (C.tm.onCol hf.1.foll) hf.2 hf.1.foll (rk_pos (hP f)) (rk_le _ _)
        ((congrArg Prod.fst (desc_at C.tm C.lead hf.1.foll hf.2 h)).symm.trans hh)
    obtain ⟨g₀, gi, mg, g0, -⟩ := C.pick i
    have h0 := tru g₀ gi mg (noD _ mg)
    have same : ∀ f, Mem x b f → col f = col g₀ := fun f hf => by
      have h1 := r0 f
      have h2 := r0 g₀
      rw [g0] at h2
      obtain ⟨h3, h4⟩ := abs_le.1 (C.near f hf.1)
      rcases good f hf with (h | h) | h
      · exact rk_inj (mem_palette col f) (mem_palette col g₀) (int_zero (abs_le.2 ⟨by linarith, by linarith⟩))
      · exact (int_half (a := rk (palette col) (col f)) (b := rk (palette col) (col g₀)) (k := rk (palette col) (κ f)) (abs_le.2 ⟨by linarith, by linarith⟩)).elim
      · exact absurd h (noD f hf)
    obtain ⟨u, u', hu, hu', h⟩ := C.mix
    exact h ((same u hu).trans (same u' hu').symm)
  have core : ∀ f f', Mem x b f → Mem x b f' → f ≠ f' → rk (palette col) (col u) < rk (palette col) (col f) → rk (palette col) (col u) < rk (palette col) (col f') →
      f = i → D f' → False := by
    intro f f' hf hf' ff r1 r2 fi hD
    have ui : u ≠ i := by rintro rfl; rw [fi] at r1; exact lt_irrefl _ r1
    have uf : u ≠ f' := by rintro rfl; exact lt_irrefl _ r2
    have hu0 := tru u ui hu fun h => uf (one _ _ hu hf' h hD)
    have r1' : (rk (palette col) (col u) : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast r1
    have e1 := r0 u
    have e2 := r0 f
    obtain ⟨n1, n2⟩ := abs_le.1 (C.near u hu.1)
    obtain ⟨n3, n4⟩ := abs_le.1 (C.near f hf.1)
    rcases good f hf with (h | h) | h
    · linarith
    · have hz : gap col x X f = 0 ∨ ∃ g₀, g₀ ≠ i ∧ g₀ ≠ f' ∧ Mem x b g₀ ∧ gap col x X g₀ = 0 := by
        by_cases h1 : g = i
        · left; rw [fi, ← h1]; exact C.rest
        by_cases h2 : g = f'
        · by_cases h3 : g' = i
          · left; rw [fi, ← h3]; exact C.rest'
          · exact .inr ⟨g', h3, fun h => C.gg (h2.trans h.symm), C.mg', C.rest'⟩
        · exact .inr ⟨g, h1, h2, C.mg, C.rest⟩
      rcases hz with hz | ⟨g₀, h1, h2, mg, hz⟩
      · exact int_half (a := rk (palette col) (col f)) (b := rk (palette col) (col u)) (k := rk (palette col) (κ f)) (abs_le.2 ⟨by linarith, by linarith⟩)
      · have h3 := tru g₀ h1 mg fun h => h2 (one _ _ mg hf' h hD)
        have h4 := r0 g₀
        exact int_half (a := rk (palette col) (col f)) (b := rk (palette col) (col g₀)) (k := rk (palette col) (κ f)) (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact ff (one _ _ hf hf' h hD)
  have cl : ∀ f, Mem x b f → rk (palette col) (col u) < rk (palette col) (col f) → f = i ∨ D f := fun f hf r1 => by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h3 := tru f h1 hf h2
    have h4 := le u hu
    have r1' : (rk (palette col) (col u) : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast r1
    linarith [r0 u, r0 f, (abs_le.1 (C.near u hu.1)).1, (abs_le.1 (C.near f hf.1)).2]
  rcases cl f hf r1 with h1 | h1 <;> rcases cl f' hf' r2 with h2 | h2
  · exact ff (h1.trans h2.symm)
  · exact core f f' hf hf' ff r1 r2 h1 h2
  · exact core f' f hf' hf ff.symm r2 r1 h2 h1
  · exact ff (one _ _ hf hf' h1 h2)

/-- **With a leader off its base column, and low, they are no final phase.** -/
theorem Sty.no_final (C : Sty x col e b b' l l' g g' X) (hp : Leads x β p) (hx : (x p).1 ≠ β) (hlow : (x p).2 < X - 7 / 12)
    (hκ : ∀ j, j ≠ i → Foll n (x j).1 → κ j = col j) : ¬ InFinal n (palette col) (Shown x κ s) Ξ := fun hF => by
  rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hr, h | ⟨-, h, -⟩⟩
  · exact hx h
  · exact hx (congrArg Prod.fst h)
  · exact hx h
  · obtain ⟨g₀, gi, mg, g0, -⟩ := C.pick i
    have h3 : (x g₀).2 - s = Ξ - ((rk (palette col) (κ g₀) : ℝ) + 1 / 2) := hr _ (Shown.mem g₀) mg.1.foll
    rw [hκ g₀ gi mg.1.foll] at h3
    have h1 : Ξ - 1 / 3 ≤ (x p).2 - s := SevenLastMono.service_high h
    have h2 := height col x X g₀
    linarith
  · exact hx h

theorem seen_true (p : Fin n) (c : Fin m) : ∀ j, j ≠ p → Foll n (x j).1 → (fun j => if j = p then c else col j) j = col j := fun _ hj _ => ite_eq_right hj

/-- **A good view of a leader is a final one for the height `X`.** -/
theorem Sty.view (C : Sty x col e b b' l l' g g' X) (hp : Leads x β p) (hS : Snd col x p) : ∃ c ∈ palette col, InFinal n (palette col) (seenBy col x p c) X := by
  obtain ⟨c, hc, -, Ξ, hI | hF⟩ := hS
  · refine absurd ?_ (C.no_service (κ := fun j => if j = p then c else col j) (i := p) (s := 0) (Ξ := Ξ) (fun j => ?_) (seen_true p c))
    · rw [shown_seen]; exact hI
    · split_ifs
      · exact hc
      · exact mem_palette col j
  refine ⟨c, hc, ?_⟩
  by_cases hX : X = Ξ
  · rw [hX]; exact hF
  exfalso
  have lv : ∀ {f}, gap col x X f = 0 → lev col x f = X := fun {f} h => by
    have := lev_gap (col := col) (x := x) (i := f) (Ξ := X); linarith
  have call : ∀ {f}, Mem x b f → gap col x X f = 0 → ∃ β', Base n β' ∧ ((X < Ξ ∧ β' = b) ∨ (Ξ < X ∧ β' = b')) ∧
      ∀ k, Inner n (x k).1 → col k = col f → |(x f).1 - β'| ≤ |(x k).1 - β'| := fun {f} h2 h3 => by
    obtain ⟨β', q, hq, -, h4, h5⟩ := SevenSeenInside.final_off hF h2.1 (ne_of C.tm h2.1.foll hp) (by rw [lv h3]; exact hX)
    rw [lv h3] at h5
    refine ⟨β', hq.1, ?_, fun k hk hc => h4 k (ne_of C.tm hk.foll hp) hk hc⟩
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact .inl ⟨h5, own_unique hq.1 C.lead.1 (C.tm.onCol h2.1.foll) h6 h2.2⟩
    · refine .inr ⟨h5, ?_⟩
      rcases C.lead_or hq with ⟨rfl, -⟩ | ⟨h, -⟩
      · exact absurd h2.2 h6
      · exact h
  have hc := SevenLooseHalt.one_colour C.tm hp hF C.mg.1.foll C.mg'.1.foll (by rw [lv C.rest]; exact hX) (by rw [lv C.rest']; exact hX)
  obtain ⟨β₁, hβ, h1, h2⟩ := call C.mg C.rest
  obtain ⟨β₂, -, h3, h4⟩ := call C.mg' C.rest'
  obtain rfl : β₁ = β₂ := by
    rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h3 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · rfl
    · linarith
    · linarith
    · rfl
  exact C.gg (C.tm.foll_inj C.mg.1.foll C.mg'.1.foll (dist_one C.even hβ (C.tm.onCol C.mg.1.foll) (C.tm.onCol C.mg'.1.foll) (le_antisymm (h2 g' C.mg'.1 hc) (h4 g C.mg.1 hc.symm))))

/-- There is no homecoming, as two followers have different heights. -/
theorem no_home (hm : Mixed x col b) (near : ∀ i, Inner n (x i).1 → |gap col x X i| ≤ 1 / 4) : ¬ ∃ H, HomeX x H := fun ⟨H, h⟩ => by
  obtain ⟨u, u', hu, hu', hc⟩ := hm
  have h1 := h.1 u hu.1
  have h2 := h.1 u' hu'.1
  rw [height col x X] at h1 h2
  obtain ⟨n1, n2⟩ := abs_le.1 (near u hu.1)
  obtain ⟨n3, n4⟩ := abs_le.1 (near u' hu'.1)
  exact hc (rk_inj (mem_palette col u) (mem_palette col u') (int_zero (abs_le.2 ⟨by linarith, by linarith⟩)))

theorem Sty.no_home (C : Sty x col e b b' l l' g g' X) : ¬ ∃ H, HomeX x H := SevenLastHomeWide.no_home C.mix C.near

theorem Sty.level (C : Sty x col e b b' l l' g g' X) : ∃ f, Foll n (x f).1 ∧ gap col x X f = 0 := ⟨g, C.mg.1.foll, C.rest⟩

/-- A leader with a good view is on its base column. -/
theorem Sty.home_of_snd (C : Sty x col e b b' l l' g g' X) (hp : Leads x β p) (hlow : (x p).2 < X - 7 / 12) (hq : Leads x ρ q) (hS : Snd col x q) : (x p).1 = β := by
  by_contra h
  obtain ⟨c, -, hF⟩ := C.view hq hS
  exact C.no_final (κ := fun j => if j = q then c else col j) (s := 0) hp h hlow (seen_true q c) (by rw [shown_seen]; exact hF)

/-- **A *Look* of `l` with a good view leaves it on its base column.** -/
theorem Sty.look (C : Sty x col e b b' l l' g g' X) (hT : Turn col x l ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) : (x l).1 = b ∧ z.1 = b := by
  have hx : (x l).1 = b := C.apt.elim id fun h => C.home_of_snd C.lead h.1 C.lead hS
  obtain ⟨c, hc, hF⟩ := C.view C.lead hS
  obtain ⟨zt, β, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead hT C.no_home hW C.inn hc hF C.level
  have h1 : zt.1 = b := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  refine ⟨hx, ?_⟩
  rw [ez]; unfold partWay; simp only [h1, hx]; ring

theorem row_le (c : Fin m) : row X (palette col).card ≤ row X (rk (palette col) c) := by
  have : (rk (palette col) c : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  unfold row; linarith

/-- **When `l'` is off its base column, or below `F`, the leader `l` has no good view.** -/
theorem Sty.blind (C : Sty x col e b b' l l' g g' X) (hR : Floor x col X F l' l) (hd : (x l').1 ≠ b' ∨ (x l').2 < F) : ¬ Snd col x l := fun hS => by
  rcases hd with hd | hd
  · exact hd (C.home_of_snd C.lead' C.low C.lead hS)
  obtain ⟨c, -, hF⟩ := C.view C.lead hS
  have ll : l' ≠ l := fun h => C.ne (C.tm.lead_base C.lead (h ▸ C.lead'))
  have m' : (x l', col l') ∈ seenBy col x l c := SevenSeenInside.mem_seenBy ll
  have f1 := hR.le_row
  have f2 := hR.le_top
  rcases hF.2 b' C.lead'.1 _ m' C.lead'.2 with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨-, h | ⟨h, -, h', -⟩⟩
  · have h : (x l').2 = rowOf col X l' := h
    linarith
  · have h : (x l').2 = X := congrArg Prod.snd h
    linarith
  · have h : rowOf col X l' ≤ (x l').2 := h
    linarith
  · have h : X - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
    linarith [C.low]
  · rcases hR with hR | ⟨-, ⟨f, hf, hc⟩, -⟩
    · have h' : row X (palette col).card ≤ (x l').2 := h'
      linarith
    · exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm hf.foll C.lead)) hf.foll hc

/-- **A *Look* of `l'` below `F` with a good view keeps it below `F`.** -/
theorem Sty.sink (C : Sty x col e b b' l l' g g' X) (hR : Floor x col X F l' l) (hlow : (x l').2 < F) (hT : Turn col x l' ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l') : z.2 < F := by
  have hx := C.home_of_snd C.lead' C.low C.lead' hS
  obtain ⟨c, hc, hF⟩ := C.view C.lead' hS
  have f2 := hR.le_top
  have ml : (x l', c) ∈ seenBy col x l' c := Finset.mem_image.2 ⟨l', Finset.mem_univ _, by simp⟩
  have place := hF.2 b' C.lead'.1 _ ml C.lead'.2
  have reach : ¬ Reach n (palette col) (seenBy col x l' c) b' X (x l') := fun h => by
    have h : X - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
    linarith [C.low]
  have notop : (x l').2 ≠ X := fun h => by linarith
  rcases hR with hR | ⟨-, ⟨f₁, i1, c1⟩, f₂, i2, c2⟩
  · exfalso
    have k := row_le (X := X) (col := col) c
    rcases place with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨-, h | ⟨-, -, h, -⟩⟩
    · have h : (x l').2 = row X (rk (palette col) c) := h
      linarith
    · exact notop (congrArg Prod.snd h)
    · have h : row X (rk (palette col) c) ≤ (x l').2 := h
      linarith
    · exact reach h
    · have h : row X (palette col).card ≤ (x l').2 := h
      linarith
  obtain ⟨zt, β, b0, b1, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead' hT C.no_home hW C.inn hc hF C.level
  have h1 : zt.2 < F := by
    rcases h with ⟨h | ⟨β', q, hq, hne, hall⟩, -⟩ | ⟨-, -, ⟨f, hf, hfu, h⟩ | ⟨hno, ⟨h, -⟩ | ⟨-, hk⟩⟩⟩
    · exact absurd hx h
    · rcases C.lead_or hq with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact absurd c2 (hall f₂ i2.foll)
      · exact absurd h hne
    · have hf' := inner_of C.tm hf
      have fl := ne_of C.tm hf C.lead'
      have hg : gap col x X f ≠ 0 := by rcases hfu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
      have elv := lev_gap (col := col) (x := x) (i := f) (Ξ := X)
      obtain ⟨β', q, hq, hcq, -, hdir⟩ := SevenSeenInside.final_off hF hf' fl (fun h => hg (by rw [← elv, h, sub_self]))
      have hq' : β' = b' ∧ q = l' := by
        rcases C.lead_or hq with ⟨rfl, rfl⟩ | h
        · exfalso
          have bb := bases C.even C.lead.1 C.lead'.1 C.ne
          rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfu with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact C.ne (own_unique C.lead.1 C.lead'.1 (C.tm.onCol hf) h2 h3)
          · linarith
          · linarith
          · have h2 : ¬ 0 ≤ (x f).1 * β' := h2
            have h3 : ¬ 0 ≤ (x f).1 * b' := h3
            rw [bb, mul_neg] at h3
            linarith [not_le.1 h2, not_le.1 h3]
        · exact h
      rw [ite_eq_left hq'.2] at hcq
      have ezt : zt.2 = row X (rk (palette col) c) := by rw [h, hcq]; rfl
      rw [ezt]
      rcases place with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨hr, -⟩
      · have h : (x l').2 = row X (rk (palette col) c) := h
        linarith
      · exact absurd (congrArg Prod.snd h) notop
      · have h : row X (rk (palette col) c) ≤ (x l').2 := h
        linarith
      · refine absurd ?_ hg
        have h : (x f).2 = rowOf col X f := hr _ (SevenSeenInside.mem_seenBy fl) hf
        unfold gap; rw [h, sub_self]
    · rw [h]; exact hlow
    · exfalso
      rcases place with ⟨-, -, h⟩ | h | ⟨-, -, -, q, hq, hqf, hqc, hcall, hoff⟩ | ⟨-, h | ⟨h, -⟩⟩
      · exact hk _ (rk_pos hc) (rk_le _ _) h
      · exact notop (congrArg Prod.snd h)
      · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
        have hfl : f ≠ l' := ne_of C.tm hqf C.lead'
        have e1 : (if f = l' then c else col f) = col f := ite_eq_right hfl
        rw [e1] at hqc hoff hcall
        have hoff : |gap col x X f| = 1 / 4 := hoff
        obtain ⟨-, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := hcall
        · have h : gap col x X f < 0 := h
          rw [abs_of_neg h] at hoff
          exact hno ⟨f, hqf, .inl ⟨h', by linarith⟩⟩
        · have h : 0 < gap col x X f := h
          rw [abs_of_pos h] at hoff
          exact hno ⟨f, hqf, .inr ⟨h', hoff⟩⟩
      · exact reach h
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hc
        rcases C.tm.foll_or j with hf | ⟨β', hq⟩
        · exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm hf C.lead')) hf hj
        · rcases C.lead_or hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm i2.foll C.lead')) i2.foll (c2.trans hj)
          · exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm i1.foll C.lead')) i1.foll (c1.trans hj)
  rw [ez]; unfold partWay; dsimp only
  exact SevenLastBadInside.mix_lt b0 b1 hlow h1

/-- **A *Look* of a follower**: `g` and `g'` stay, and each follower stays within `1/4` of its row. -/
theorem Sty.foll (C : Sty x col e b b' l l' g g' X) (hi : Inner n (x i).1) (hT : Turn col x i ρ z) (hW : ¬ ∃ H, WaitX x H) :
    (i = g ∨ i = g' → z.2 = (x i).2) ∧ |gap col x X i + (z.2 - (x i).2)| ≤ 1 / 4 := by
  have hg := C.near i hi
  have stay : z = x i → (i = g ∨ i = g' → z.2 = (x i).2) ∧ |gap col x X i + (z.2 - (x i).2)| ≤ 1 / 4 := fun h => by
    rw [h, sub_self, add_zero]; exact ⟨fun _ => rfl, hg⟩
  have far : ∀ {β p}, Leads x β p → (x p).1 ≠ β → (x p).2 < X - 7 / 12 → z = x i := fun hp hx hlow => by
    rcases SevenLastBadInside.gate C.tm hW C.no_home hi.foll hT with h | ⟨κ, hP, hκ, Ξ, h | h⟩
    · exact h
    · exact absurd h (C.no_service hP hκ)
    · exact absurd h (C.no_final hp hx hlow hκ)
  by_cases hx' : (x l').1 = b'
  swap
  · exact stay (far C.lead' hx' C.low)
  by_cases hx : (x l).1 = b
  swap
  · exact stay (far C.lead hx (C.apt.resolve_left hx).1)
  have home : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
    rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hx, hx']
  obtain ⟨g₀, gi, mg, g0, hno⟩ := C.pick i
  rcases SevenSeenOver.foll_go C.tm C.even hi.foll hT home hg ⟨g₀, gi, mg.1.foll, g0, hno⟩ with h | ⟨β, d, b0, b1, ez, hd⟩
  · exact stay h
  have hd' : |d| ≤ 1 / 4 := by
    rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [abs_le]
  refine ⟨fun hii => ?_, ?_⟩
  · have hii : gap col x X i = 0 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p i := by
      rcases hii with rfl | rfl
      · exact ⟨C.rest, fun β p hp => C.no_call C.free hp⟩
      · exact ⟨C.rest', fun β p hp => C.no_call C.free' hp⟩
    have d0 : d = 0 := by
      rcases hd with ⟨-, ⟨β', p, h, -⟩, -⟩ | ⟨-, ⟨β', p, h⟩, -⟩ | ⟨h, -⟩
      · exact absurd h.2.1 (hii.2 _ _ h.1)
      · exact absurd h.2.1 (hii.2 _ _ h.1)
      · exact h
    rw [ez, hii.1, d0]; ring
  · rw [ez]
    obtain ⟨g1, g2⟩ := abs_le.1 hg
    obtain ⟨d1, d2⟩ := abs_le.1 hd'
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- **A break that begins strictly inside goes straight down**, if the leader is at most `3/4` above the lowest follower, and not `2 κ + 2` below it. -/
theorem straight (hn : 5 ≤ n) (hl : Leads x b i) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) {W : ℝ}
    (hW : ∃ g, Inner n (x g).1 ∧ (x g).2 = W) (hlo : ∀ g, Inner n (x g).1 → W ≤ (x g).2) (h1 : offs b (x i).1 ≠ 2 / 5) (h2 : (x i).2 ≤ W + 3 / 4)
    (h3 : W - 2 * (palette col).card - 2 < (x i).2) : z.1 = (x i).1 := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hWt
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hwW : w + (x i).2 = W := by
    refine le_antisymm ?_ ?_
    · obtain ⟨g, hg, rfl⟩ := hW
      have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
      have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
      change w ≤ (x g).2 - (x i).2 at this
      linarith
    · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
      obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
      have h3 := hlo j h2
      have h4 : (x j).2 - (x i).2 = w := hqw
      linarith
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨-, ⟨⟨-, h6⟩, -⟩ | ⟨-, rfl⟩⟩⟩
  · exact absurd h h1
  · linarith
  · linarith
  · rw [hz]; unfold partWay; simp only; ring

end static

/-! ## 2. Over time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' v i : Fin w.1.n}
  {s t u T N J : ℕ} {B H X F M Y y β : ℝ} {a : Fin w.1.m}

/-- **A lost place of the leader `l'`**: outside; or below `F`; or strictly inside and not above `M`. -/
def Gone (b' F M : ℝ) (q : ℝ × ℝ) : Prop := 0 < offs b' q.1 ∨ q.2 < F ∨ (offs b' q.1 < 0 ∧ q.2 ≤ M)

/-- What is fixed in the run: the columns and the colours. -/
structure Crew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X F M : ℝ) : Prop where
  mg : ∀ t, Mem (plc r α c t) b g
  mg' : ∀ t, Mem (plc r α c t) b g'
  gg : g ≠ g'
  free : ∀ t, ¬ Nearest (plc r α c t) w.1.col b l g ∧ ¬ Nearest (plc r α c t) w.1.col b' l' g
  free' : ∀ t, ¬ Nearest (plc r α c t) w.1.col b l g' ∧ ¬ Nearest (plc r α c t) w.1.col b' l' g'
  mix : ∀ t, Mixed (plc r α c t) w.1.col b
  floor : ∀ t, Floor (plc r α c t) w.1.col X F l' l
  high : ∀ i, Inner w.1.n (plc r α c 0 i).1 → M ≤ rowOf w.1.col X i + 1 / 2

/-- **The state that lasts**: all followers, places and targets, are at most `1/4` from their rows under `X`; `g` and `g'` rest on their rows; the way of `l'` to its target is lost, but for the first point; and
`l` is on its base column or outside with its target, or it is low with its target and two followers of its half have rows below the row of a third one. -/
structure Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X F M : ℝ) (t : ℕ) : Prop where
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4
  rest : gap w.1.col (plc r α c t) X g = 0 ∧ gap w.1.col (tgt r α c t) X g = 0
  rest' : gap w.1.col (plc r α c t) X g' = 0 ∧ gap w.1.col (tgt r α c t) X g' = 0
  low : (plc r α c t l').2 < X - 7 / 12 ∨ 0 < offs b' (plc r α c t l').1
  way : ∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c t l') (tgt r α c t l') β)
  side : Rim r α c b l t ∨ (((plc r α c t l).2 < X - 7 / 12 ∧ (tgt r α c t l).2 < X - 7 / 12) ∧ Lower (plc r α c t) w.1.col b)

theorem same (D : Duo r α c e b b' l l') (t t' : ℕ) : Same (plc r α c t) (plc r α c t') := fun _ hf => ⟨D.inner t' hf, D.column t' hf⟩

theorem Crew.top (K : Crew r α c b b' l l' g g' X F M) : F ≤ X - 3 / 2 ∧ M ≤ X - 1 := by
  refine ⟨(K.floor 0).le_top, ?_⟩
  have h1 := K.high g (K.mg 0).1
  have h2 := rowOf_le w.1.col X g
  linarith

theorem Crew.low (K : Crew r α c b b' l l' g g' X F M) {q : ℝ × ℝ} (h : Gone b' F M q) : q.2 < X - 7 / 12 ∨ 0 < offs b' q.1 := by
  obtain ⟨h1, h2⟩ := K.top
  rcases h with h | h | ⟨-, h⟩
  · exact .inr h
  · exact .inl (by linarith)
  · exact .inl (by linarith)

/-- While no leader is outside the places are those of `Sty`. -/
theorem Held.sty (S : Held r α c b b' l l' g g' X F M t) (D : Duo r α c e b b' l l') (K : Crew r α c b b' l l' g g' X F M) (z : offs b (plc r α c t l).1 ≤ 0)
    (z' : offs b' (plc r α c t l').1 ≤ 0) : Sty (plc r α c t) w.1.col e b b' l l' g g' X := by
  refine ⟨SevenLastMono.team_in D z z', D.even, D.lead t, D.lead' t, D.ne, fun β p hp => ?_, K.mg t, K.mg' t, K.gg, K.free t, K.free' t, fun i hi => (S.near i hi).1, S.rest.1, S.rest'.1,
    S.low.resolve_right (not_lt.2 z'), K.mix t, ?_⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_out D.b0 z
    · exact not_out D.b0' z'
  · rcases S.side with h | ⟨⟨h, -⟩, h'⟩
    · exact .inl (offs_inj D.b0 ((le_antisymm z h.1).trans (offs_base D.b0).symm))
    · exact .inr ⟨h, h'⟩

theorem Held.no_home (S : Held r α c b b' l l' g g' X F M t) (K : Crew r α c b b' l l' g g' X F M) : ¬ ∃ H, HomeX (plc r α c t) H :=
  SevenLastHomeWide.no_home (K.mix t) fun i hi => (S.near i hi).1

/-- **While the place of `l'` is lost, `l` has no good view.** -/
theorem Held.blind (S : Held r α c b b' l l' g g' X F M t) (D : Duo r α c e b b' l l') (K : Crew r α c b b' l l' g g' X F M) (h : Gone b' F M (plc r α c t l')) :
    ¬ Snd w.1.col (plc r α c t) l := fun hS => by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  refine (S.sty D K z z').blind (K.floor t) ?_ hS
  rcases h with h | h | ⟨h, -⟩
  · exact absurd h (not_lt.2 z')
  · exact .inr h
  · exact .inl fun h' => by rw [h', offs_base D.b0'] at h; exact lt_irrefl _ h

theorem low_way {p z : ℝ × ℝ} (h1 : p.2 < F) (h2 : z.2 < F) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Gone b' F M (partWay p z β) :=
  .inr (.inl (SevenLastBadInside.mix_lt b0 b1 h1 h2))

/-- **A *Look* of `l'` from a lost place gives it a way of lost places.** -/
theorem Held.gone (S : Held r α c b b' l l' g g' X F M t) (O : Opn r α c e b b' l l' T) (K : Crew r α c b b' l l' g g' X F M) (ht : t ≤ T) (hl : r.Looks t l')
    (h : Gone b' F M (plc r α c t l')) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Gone b' F M (partWay (plc r α c t l') (tgt r α c (t + 1) l') β) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home K
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    have C := S.sty D K z z'
    have hx := C.home_of_snd C.lead' C.low C.lead' hS
    have h : (plc r α c t l').2 < F := by
      rcases h with h | h | ⟨h, -⟩
      · exact absurd h (not_lt.2 z')
      · exact h
      · rw [hx, offs_base D.b0'] at h; exact absurd h (lt_irrefl _)
    exact low_way h (C.sink (K.floor t) h (D.look hl).2.2 hW hS) b0 b1
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  rcases h with h | h | ⟨h1, h2⟩
  · have h3 : 0 < offs b' (tgt r α c (t + 1) l').1 := (lt_min (by norm_num) h).trans_le m1
    refine .inl ?_
    show 0 < offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']
    rcases b1.eq_or_lt with rfl | b1
    · linarith
    · nlinarith [mul_nonneg b0 h3.le, mul_pos (sub_pos.2 b1) h]
  · exact low_way h (m2.trans_lt h) b0 b1
  obtain ⟨W, ⟨f₀, hf₀, e₀⟩, hlo, -⟩ := O.bad_look ht hl hH hS
  have hi := K.high f₀ (D.inner 0 hf₀)
  obtain ⟨n1, n2⟩ := abs_le.1 (S.near f₀ hf₀).1
  have eg : gap w.1.col (plc r α c t) X f₀ = (plc r α c t f₀).2 - rowOf w.1.col X f₀ := rfl
  by_cases deep : (plc r α c t l').2 ≤ W - 2 * (palette w.1.col).card - 2
  · have h3 := (K.floor t).ge
    have h4 := rowOf_le w.1.col X f₀
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have h5 : (plc r α c t l').2 < F := by unfold row at h3; linarith
    exact low_way h5 (m2.trans_lt h5) b0 b1
  · have h3 := straight D.n5 (D.lead' t) (D.look hl).2.2 hH hW hS ⟨f₀, hf₀, e₀⟩ hlo (by linarith) (by linarith) (not_le.1 deep)
    refine .inr (.inr ⟨?_, ?_⟩)
    · show offs b' (_ + β * (_ - _)) < 0
      rw [h3, sub_self, mul_zero, add_zero]; exact h1
    · show _ + β * (_ - _) ≤ M
      nlinarith

/-- **It lasts**, while the start is open. -/
theorem Held.next (S : Held r α c b b' l l' g g' X F M t) (O : Opn r α c e b b' l l' T) (K : Crew r α c b b' l l' g g' X F M) (ht : t ≤ T) :
    Held r α c b b' l l' g g' X F M (t + 1) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home K
  have foll : ∀ i, Inner w.1.n (plc r α c t i).1 →
      (|gap w.1.col (plc r α c (t + 1)) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c (t + 1)) X i| ≤ 1 / 4) ∧
      (i = g ∨ i = g' → gap w.1.col (plc r α c (t + 1)) X i = 0 ∧ gap w.1.col (tgt r α c (t + 1)) X i = 0) := fun i hi => by
    obtain ⟨n1, n2⟩ := S.near i hi
    have rs : i = g ∨ i = g' → gap w.1.col (plc r α c t) X i = 0 ∧ gap w.1.col (tgt r α c t) X i = 0 := by
      rintro (rfl | rfl)
      exacts [S.rest, S.rest']
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · have e3 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) := by
        have : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
        unfold gap; rw [this]; ring
      have e4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i := by unfold gap; rw [e2]
      rw [e3, e4]
      refine ⟨⟨?_, n2⟩, fun h => ?_⟩
      · obtain ⟨n1, n1'⟩ := abs_le.1 n1
        obtain ⟨n2, n2'⟩ := abs_le.1 n2
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
      · obtain ⟨h1, h2⟩ := rs h
        rw [h1, h2]; exact ⟨by ring, rfl⟩
    · have key : (i = g ∨ i = g' → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) ∧ |gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2)| ≤ 1 / 4 := by
        have still : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → (i = g ∨ i = g' → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) ∧
            |gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2)| ≤ 1 / 4 := fun hp h => by
          rw [SevenLastInsideOld.out_still O ht hi hT hp h, sub_self, add_zero]; exact ⟨fun _ => rfl, n1⟩
        rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
        · exact still (D.lead t) z
        rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
        · exact still (D.lead' t) z'
        exact (S.sty D K z z').foll hi hT hW
      rw [e1, gap_diff (x := plc r α c t) (y := tgt r α c (t + 1))]
      refine ⟨⟨n1, key.2⟩, fun h => ⟨(rs h).1, ?_⟩⟩
      rw [(rs h).1, key.1 h, sub_self, add_zero]
  have f1 := (foll g (K.mg t).1).2 (.inl rfl)
  have f2 := (foll g' (K.mg' t).1).2 (.inr rfl)
  have lead : ((plc r α c (t + 1) l').2 < X - 7 / 12 ∨ 0 < offs b' (plc r α c (t + 1) l').1) ∧
      ∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c (t + 1) l') (tgt r α c (t + 1) l') β) := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      rcases b0.eq_or_lt with rfl | b0
      · have : partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' := by unfold partWay; simp
        rw [this]; exact ⟨S.low, S.way⟩
      refine ⟨K.low (S.way β b0 b1), fun γ g0 g1 => ?_⟩
      have : partWay (partWay (plc r α c t l') (tgt r α c t l') β) (tgt r α c t l') γ = partWay (plc r α c t l') (tgt r α c t l') (β + γ * (1 - β)) := by
        unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
      rw [this]
      exact S.way _ (by nlinarith) (by nlinarith)
    · rw [e1]
      have h := S.way 1 one_pos le_rfl
      rw [e0, SevenLooseRun.part_one] at h
      exact ⟨S.low, fun β b0 b1 => S.gone O K ht hl h b0.le b1⟩
  refine ⟨fun i hi => (foll i (D.inner t hi)).1, f1, f2, lead.1, lead.2, ?_⟩
  by_cases hl : r.Looks t l
  · obtain ⟨-, e1, hT⟩ := D.look hl
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨z, z'⟩ := in_of_snd D hS
      obtain ⟨h0, h1⟩ := (S.sty D K z z').look hT hW hS
      refine .inl ?_
      unfold Rim
      rw [e1, h1, h0, offs_base D.b0]
      exact ⟨le_rfl, le_rfl, fun h => h⟩
    · rcases S.side with h | ⟨⟨h1, h2⟩, h3⟩
      · exact .inl (SevenLastMono.rim_quiet D.symm h ⟨hH, hS⟩)
      · refine .inr ⟨?_, (same D t (t + 1)).lower h3⟩
        rw [e1]; exact ⟨h1, (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans_lt h1⟩
  · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
    swap
    · exact absurd h hl
    rcases S.side with h | ⟨⟨h1, h2⟩, h3⟩
    · exact .inl (SevenLastMono.rim_move D.symm h b0 b1 e1 e2)
    · refine .inr ⟨?_, (same D t (t + 1)).lower h3⟩
      rw [e2, e1]; exact ⟨SevenLastBadInside.mix_lt b0 b1 h1 h2, h2⟩

/-- **A blind leader ends the start, wherever it is**, also strictly inside: from `s` on there is no homecoming, the leader `l'` has only bad *Looks*, and a follower `g` rests at the height `y`.  Each *Look* brings
the leader down or outwards by a least move, so that its height less its distance outside falls. -/
theorem lone_end (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hg : Inner w.1.n (plc r α c 0 g).1) : ∀ (J s : ℕ),
    (∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) → (∀ τ, s ≤ τ → τ ≤ T → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') →
    (∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ g).2 = y ∧ (tgt r α c τ g).2 = y) →
    (tgt r α c s l').2 - offs b' (tgt r α c s l').1 ≤ y - (palette w.1.col).card - 1 + J * (δ / α) → r.EpochsBetween (J + (N + 2 + 1) + 1) s T → False := by
  have D := O.duo
  have hρ := D.step_pos
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro J
  induction J with
  | zero =>
    rintro s Q Q' hy h2 ⟨u, E, hE⟩
    have hu := epochs_le hE
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier v2.le (epochs_fewer hE (by omega : N + 2 ≤ _))
    rcases lt_or_ge 0 (offs b' (tgt r α c s l').1) with h | h
    · exact O.outside_end hB0 hR (s := v) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩ (fun τ m1 m2 => Q τ (by omega) m2) hN E'
    obtain ⟨y1, y2⟩ := hy v v1 (by omega)
    push_cast at h2
    refine O.lost_end hB0 hR hg (s := v) (.inr (SevenLooseBreak.deep_iff.2 ?_)) hN E'
    rw [v3, v4, y1, y2]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  | succ J ih =>
    rintro s Q Q' hy h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, v5⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v + 1 ≤ T := epochs_le E'
    rcases lt_or_ge 0 (offs b' (tgt r α c s l').1) with h | h
    · exact O.outside_end hB0 hR (s := v) ⟨by rw [v4]; exact h, by rw [v5]; exact h⟩ (fun τ m1 m2 => Q τ (by omega) m2) hN
        (epochs_earlier v2.le (epochs_fewer hE (by omega)))
    have hno := Q v v1 (by omega)
    have hS := Q' v v1 (by omega) v3
    have fall : (tgt r α c (v + 1) l').2 - offs b' (tgt r α c (v + 1) l').1 ≤ y - (palette w.1.col).card - 1 + J * (δ / α) := by
      push_cast at h2
      rcases O.break_leg (by omega) ⟨v3, hS, hno, O.no_wait (by omega)⟩ (by rw [v4]; linarith) with hf | ⟨z, h4, W, hW, h3⟩ | ⟨h4, h3, -⟩ | ⟨h3, h4, -⟩
      · exact (O.finished_end hB0 hR v3 hno hS hf hN E').elim
      · have := hW.2 g (D.inner v hg)
        rw [(hy v v1 (by omega)).1] at this
        have : 0 ≤ (J : ℝ) * (δ / α) := mul_nonneg (Nat.cast_nonneg _) hρ.le
        rw [h4, z]; linarith
      · rw [v4] at h3 h4; rw [h4]; linarith
      · rw [v4] at h3 h4; linarith
    refine ih (v + 1) (fun τ h => Q τ (by omega)) (fun τ h => Q' τ (by omega)) (fun τ h => hy τ (by omega)) fall (epochs_earlier (by omega : v + 1 ≤ u) ?_)
    rw [show J + (N + 2 + 1) + 1 = J + 1 + (N + 2 + 1) by ring]; exact hE

/-- **From such a state an open run has less than `J + N + 5` epochs.** -/
theorem Held.ends (S : Held r α c b b' l l' g g' X F M s) (O : Opn r α c e b b' l l' T) (K : Crew r α c b b' l l' g g' X F M) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E l'
  have und : ∀ t, s ≤ t → t ≤ T → Held r α c b b' l l' g g' X F M t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O K (by omega)
  have gone : ∀ t, q ≤ t → t ≤ T → Gone b' F M (plc r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have h := S.way 1 one_pos le_rfl
      rw [SevenLooseRun.part_one] at h
      rw [q3]; exact h
    | succ t ht ih =>
      intro h
      have ih := ih (by omega)
      rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        rcases b0.eq_or_lt with rfl | b0
        · have : partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' := by unfold partWay; simp
          rw [this]; exact ih
        · exact (und t (by omega) (by omega)).way β b0 b1
      · rw [e1]; exact ih
  have hy : ∀ τ, u ≤ τ → τ ≤ T → (plc r α c τ g).2 = rowOf w.1.col X g ∧ (tgt r α c τ g).2 = rowOf w.1.col X g := fun τ m1 m2 => by
    obtain ⟨h1, h2⟩ := (und τ (by omega) m2).rest
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩
  have hrel := ((hR u huT).1 g (K.mg u).1).2.1
  rw [(hy u le_rfl huT).1] at hrel
  have hoff : -(1 / 3) ≤ offs b (tgt r α c u l).1 := by
    obtain ⟨u₁, E₁, -⟩ := hE
    obtain ⟨v, -, -, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l
    rw [← v3]
    by_contra h
    have h := not_le.1 h
    obtain ⟨h1, h2⟩ := abs_lt.1 (SevenSeenOver.inside_abs D.b0 (D.lead v).2 (not_out D.b0 (by linarith)))
    rw [offs_end D.b0] at h
    rcases sign_cases D.b0 with hs | hs <;> rw [hs] at h <;> linarith
  refine lone_end (g := g) (y := rowOf w.1.col X g) O.symm hB (fun t ht => (hR t ht).symm) (N := N) (by linarith) (K.mg 0).1 J u
    (fun τ m1 m2 => (und τ (by omega) m2).no_home K) (fun τ m1 m2 _ => (und τ (by omega) m2).blind D K (gone τ (by omega) m2)) hy ?_ hE
  linarith

/-- **The state `Wide` at `t`**, the hypothesis of the main theorem.  `X` is a height, and the followers are at most `1/4` from their rows under `X` (`held`).  All of it is about the time `t`. -/
structure Wide (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X F M : ℝ) (t : ℕ) : Prop where
  mg : Mem (plc r α c t) b g
  mg' : Mem (plc r α c t) b g'
  gg : g ≠ g'
  free : ¬ Nearest (plc r α c t) w.1.col b l g ∧ ¬ Nearest (plc r α c t) w.1.col b' l' g
  free' : ¬ Nearest (plc r α c t) w.1.col b l g' ∧ ¬ Nearest (plc r α c t) w.1.col b' l' g'
  mix : Mixed (plc r α c t) w.1.col b
  floor : Floor (plc r α c t) w.1.col X F l' l
  high : ∀ i, Inner w.1.n (plc r α c t i).1 → M ≤ rowOf w.1.col X i + 1 / 2
  held : Held r α c b b' l l' g g' X F M t

/-- **From the state `Wide` the start is over in time**, whatever the scheduler does, for every even `n ≥ 5` and any number of colours. -/
theorem over_of_wide (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : Wide r α c b b' l l' g g' X F M t) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hno ⟨u, hu, h⟩⟩
  have sm := fun τ => same D t τ
  have sm' := fun τ => same D τ t
  exact K.held.ends O ⟨fun τ => (sm τ).mem K.mg, fun τ => (sm τ).mem K.mg', K.gg,
    fun τ => ⟨fun h => K.free.1 ((sm τ).nearest K.mg.1 h), fun h => K.free.2 ((sm τ).nearest K.mg.1 h)⟩,
    fun τ => ⟨fun h => K.free'.1 ((sm τ).nearest K.mg'.1 h), fun h => K.free'.2 ((sm τ).nearest K.mg'.1 h)⟩,
    fun τ => (sm τ).mixed K.mix, fun τ => (sm τ).floor K.floor, fun i hi => K.high i (D.inner t hi)⟩ hH hN hJ hE

/-! ## 3. One follower `v` of another colour, both leaders home -/

/-- **The state `Left` of `SevenLastHomeOld`, wider.**  Both leaders are exactly on their base columns.  All followers beside `v` have one colour `a`, which is the colour of `l'`; `v` has the colour of `l`, another
one, and is in the half of `l`; the followers of this half beside `v` rest at `Y`; each follower, place and target, is at most `1/4` from its row under the height for which `Y` is the row of `a`.
New: the rank of `a` may be the greater one (`ne`).  Then the target of `l` may be strictly inside, if `l` is less than `Y + 23/12` high with its target (`aim`), and the target of `l'` may be strictly inside
up to the height `Y + 1/2` (`aim'`). -/
structure LeftWide (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' v : Fin w.1.n) (a : Fin w.1.m) (Y : ℝ) (t : ℕ) : Prop where
  home : (plc r α c t l).1 = b
  home' : (plc r α c t l').1 = b'
  aim : 0 ≤ offs b (tgt r α c t l).1 ∨
    (rk (palette w.1.col) (w.1.col v) < rk (palette w.1.col) a ∧ (plc r α c t l).2 < Y + 23 / 12 ∧ (tgt r α c t l).2 < Y + 23 / 12)
  aim' : ((plc r α c t l').2 ≤ Y ∧ ((tgt r α c t l').2 < Y ∨ 0 < offs b' (tgt r α c t l').1)) ∨
    (rk (palette w.1.col) (w.1.col v) < rk (palette w.1.col) a ∧ (plc r α c t l').2 ≤ Y + 1 / 2 ∧ (tgt r α c t l').2 ≤ Y + 1 / 2 ∧ offs b' (tgt r α c t l').1 < 0)
  fv : Inner w.1.n (plc r α c t v).1
  ov : Own b (plc r α c t v).1
  one : ∀ i, i ≠ v → Inner w.1.n (plc r α c t i).1 → w.1.col i = a
  ne : w.1.col v ≠ a
  cl : w.1.col l = w.1.col v
  cl' : w.1.col l' = a
  half : ∀ i, i ≠ v → Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → (plc r α c t i).2 = Y ∧ (tgt r α c t i).2 = Y
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) (top w.1.col a Y) i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) (top w.1.col a Y) i| ≤ 1 / 4

/-- A follower of one half is not the nearest one of its colour for the other leader, if the other half has a follower of this colour. -/
theorem not_nearest {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' : ℝ} {p g k : Fin n} (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b')
    (hg : Mem x b g) (hk : Mem x b' k) (hc : col k = col p) : ¬ Nearest x col b' p g := fun ⟨_, h2⟩ => by
  have h3 := h2 k hk.1 hc
  obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs (tm.onCol hg.1.foll))
  obtain ⟨u3, u4⟩ := abs_le.1 (onCol_abs (tm.onCol hk.1.foll))
  have key : (x g).1 = (x k).1 := by
    have h0 := SevenRowGroups.half_pos tm.n5
    have og : 0 ≤ (x g).1 * b := hg.2
    have ok : 0 ≤ (x k).1 * b' := hk.2
    have bb := bases ho hb hb' ne
    rcases (base_even ho).1 hb' with h4 | h4
    · rw [h4] at ok h3
      have h5 : b = -half n := by linarith
      rw [h5] at og
      have a1 : 0 ≤ (x k).1 := nonneg_of_mul_nonneg_left ok h0
      have a2 : (x g).1 ≤ 0 := by nlinarith
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h3
      linarith
    · rw [h4] at ok h3
      have h5 : b = half n := by linarith
      rw [h5] at og
      have a1 : 0 ≤ (x g).1 := nonneg_of_mul_nonneg_left og h0
      have a2 : (x k).1 ≤ 0 := by nlinarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h3
      linarith
  exact ne (own_unique hb hb' (tm.onCol hg.1.foll) hg.2 (key ▸ hk.2))

/-- **From the state `LeftWide` the start is over in time**, for every even `n ≥ 8` and both orders of the two ranks. -/
theorem over_of_leftWide (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : LeftWide r α c b b' l l' v a Y t) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) : ∃ u ≤ T, Over r α c u := by
  have z : offs b (plc r α c t l).1 = 0 := by rw [K.home]; exact offs_base D.b0
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [K.home']; exact offs_base D.b0'
  have tm := SevenLastMono.team_in D z.le z'.le
  -- two followers of the half of `l` beside `v`, and one of the other half
  obtain ⟨g, g', ⟨gv, mg⟩, ⟨gv', mg'⟩, gg⟩ : ∃ g g', (g ≠ v ∧ Mem (plc r α c t) b g) ∧ (g' ≠ v ∧ Mem (plc r α c t) b g') ∧ g ≠ g' := by
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have h4 := Finset.pred_card_le_card_erase (s := SevenSeenService.halfOf (plc r α c t) b) (a := v)
    obtain ⟨g, hg, g', hg', gg⟩ := Finset.one_lt_card.1 (by omega : 1 < ((SevenSeenService.halfOf (plc r α c t) b).erase v).card)
    have un : ∀ {g}, g ∈ (SevenSeenService.halfOf (plc r α c t) b).erase v → g ≠ v ∧ Mem (plc r α c t) b g := fun {g} hg => by
      obtain ⟨h5, h6⟩ := Finset.mem_erase.1 hg
      obtain ⟨h7, h8⟩ := SevenSeenService.mem_half.1 h6
      exact ⟨h5, inner_of tm h7, h8⟩
    exact ⟨g, g', un hg, un hg', gg⟩
  obtain ⟨k, kv, mk⟩ : ∃ k, k ≠ v ∧ Mem (plc r α c t) b' k := by
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < (SevenSeenService.halfOf (plc r α c t) b').card)
    obtain ⟨h7, h8⟩ := SevenSeenService.mem_half.1 hk
    exact ⟨k, fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol K.fv.foll) K.ov (h ▸ h8)), inner_of tm h7, h8⟩
  have ca : ∀ {g}, g ≠ v → Mem (plc r α c t) b g → w.1.col g = a := fun {g} h1 h2 => K.one g h1 h2.1
  have free : ∀ {g}, g ≠ v → Mem (plc r α c t) b g → ¬ Nearest (plc r α c t) w.1.col b l g ∧ ¬ Nearest (plc r α c t) w.1.col b' l' g := fun {g} h1 h2 =>
    ⟨fun h => K.ne (K.cl.symm.trans (h.1.symm.trans (ca h1 h2))),
      not_nearest tm D.even (D.lead t).1 (D.lead' t).1 D.ne h2 mk ((K.one k kv mk.1).trans K.cl'.symm)⟩
  have rowa : ∀ {i}, w.1.col i = a → rowOf w.1.col (top w.1.col a Y) i = Y := fun {i} h => by unfold rowOf row top; rw [h]; ring
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos (K.cl' ▸ mem_palette w.1.col l')
  have htop : Y + 3 / 2 ≤ top w.1.col a Y := by unfold top; linarith
  have rest : ∀ {g}, g ≠ v → Mem (plc r α c t) b g → gap w.1.col (plc r α c t) (top w.1.col a Y) g = 0 ∧ gap w.1.col (tgt r α c t) (top w.1.col a Y) g = 0 := fun {g} h1 h2 => by
    obtain ⟨h3, h4⟩ := K.half g h1 h2.1 h2.2
    unfold gap; rw [rowa (ca h1 h2), h3, h4]; exact ⟨sub_self _, sub_self _⟩
  have rowv : rowOf w.1.col (top w.1.col a Y) v = Y + rk (palette w.1.col) a - rk (palette w.1.col) (w.1.col v) := by unfold rowOf row top; ring
  have mix : Mixed (plc r α c t) w.1.col b := ⟨v, g, ⟨K.fv, K.ov⟩, mg, fun h => K.ne (h.trans (ca gv mg))⟩
  have mz : ∀ β, offs b' (partWay (plc r α c t l') (tgt r α c t l') β).1 = β * offs b' (tgt r α c t l').1 := fun β => by
    show offs b' (_ + β * (_ - _)) = _
    rw [offs_mix D.b0', z']; ring
  refine over_of_wide (g := g) (g' := g') (X := top w.1.col a Y) (F := Y) (M := min (Y + 1 / 2) (rowOf w.1.col (top w.1.col a Y) v + 1 / 2)) D hF hH hN hJ
    ⟨mg, mg', gg, free gv mg, free gv' mg', mix, .inr ⟨(rowa K.cl').symm, ⟨g, mg.1, (ca gv mg).trans K.cl'.symm⟩, v, K.fv, K.cl.symm⟩, fun i hi => ?_,
      ⟨K.near, rest gv mg, rest gv' mg', ?_, fun β b0 b1 => ?_, ?_⟩⟩ hE
  · by_cases h : i = v
    · rw [h]; exact min_le_right _ _
    · rw [rowa (K.one i h hi)]; exact min_le_left _ _
  · left
    rcases K.aim' with ⟨h, -⟩ | ⟨-, h, -⟩ <;> linarith
  · rcases K.aim' with ⟨h, h1 | h1⟩ | ⟨h, h1, h2, h3⟩
    · refine .inr (.inl ?_)
      show _ + β * (_ - _) < Y
      nlinarith
    · exact .inl (by rw [mz]; exact mul_pos b0 h1)
    · have h : (rk (palette w.1.col) (w.1.col v) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
      refine .inr (.inr ⟨by rw [mz]; exact mul_neg_of_pos_of_neg b0 h3, ?_⟩)
      rw [min_eq_left (by rw [rowv]; linarith)]
      show _ + β * (_ - _) ≤ _
      nlinarith
  · rcases K.aim with h | ⟨h, h1, h2⟩
    · exact .inl ⟨z.ge, h, fun h => absurd h (not_lt.2 z.le)⟩
    · have h' : (rk (palette w.1.col) (w.1.col v) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
      have rv : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col v) := by exact_mod_cast rk_pos (mem_palette w.1.col v)
      have ht : Y + 5 / 2 ≤ top w.1.col a Y := by unfold top; linarith
      exact .inr ⟨⟨by linarith, by linarith⟩, v, g, g', ⟨K.fv, K.ov⟩, mg, mg', gg, by rw [ca gv mg]; exact h, by rw [ca gv' mg']; exact h⟩

/-- The state `Left` is a part of `LeftWide`. -/
theorem leftWide_of_left (K : SevenLastHomeOld.Left r α c b b' l l' v a Y t) : LeftWide r α c b b' l l' v a Y t :=
  ⟨K.home, K.home', .inl K.aim, .inl ⟨K.low, K.aim'⟩, K.fv, K.ov, K.one, fun h => by have := K.lt; rw [h] at this; exact lt_irrefl _ this, K.cl, K.cl', K.half, K.near⟩

/-! ## 4. Any colours beside `v`, `n ≥ 12` -/

/-- **Each leader has at most one `Nearest` follower in a half**: two of them would have the same distance. -/
theorem one_nearest {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β : ℝ} {p g k : Fin n} (tm : Team x col e) (ho : ¬ Odd n) (hβ : Base n β)
    (hg : Mem x b g) (hk : Mem x b k) (h : Nearest x col β p g) (h' : Nearest x col β p k) : g = k := by
  by_contra ne
  exact ne (tm.foll_inj hg.1.foll hk.1.foll (dist_one ho hβ (tm.onCol hg.1.foll) (tm.onCol hk.1.foll) (le_antisymm (h.2 k hk.1 h'.1) (h'.2 g hg.1 h.1))))

/-- **Two followers beside `v` that call no leader**, in each half, for every even `n ≥ 12` and any colours. -/
theorem two_free {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' : ℝ} {l l' v : Fin n} (tm : Team x col e) (ho : ¬ Odd n) (n12 : 12 ≤ n) (hb : Base n b) (hb' : Base n b') :
    ∃ g g', (g ≠ v ∧ Mem x b g ∧ ¬ Nearest x col b l g ∧ ¬ Nearest x col b' l' g) ∧ (g' ≠ v ∧ Mem x b g' ∧ ¬ Nearest x col b l g' ∧ ¬ Nearest x col b' l' g') ∧ g ≠ g' := by
  have un : ∀ {g}, g ∈ SevenSeenService.halfOf x b → Mem x b g := fun hg => by
    obtain ⟨h7, h8⟩ := SevenSeenService.mem_half.1 hg
    exact ⟨inner_of tm h7, h8⟩
  have h5 := SevenCallerChain.half_five tm ho n12 hb
  generalize hK : SevenSeenService.halfOf x b = K at h5 un
  have c1 : (K.filter fun g => Nearest x col b l g).card ≤ 1 := Finset.card_le_one.2 fun g hg k hk => by
    rw [Finset.mem_filter] at hg hk
    exact one_nearest tm ho hb (un hg.1) (un hk.1) hg.2 hk.2
  have c2 : (K.filter fun g => Nearest x col b' l' g).card ≤ 1 := Finset.card_le_one.2 fun g hg k hk => by
    rw [Finset.mem_filter] at hg hk
    exact one_nearest tm ho hb' (un hg.1) (un hk.1) hg.2 hk.2
  have c3 := Finset.le_card_sdiff ((K.filter fun g => Nearest x col b l g) ∪ (K.filter fun g => Nearest x col b' l' g) ∪ {v}) K
  have c4 := Finset.card_union_le ((K.filter fun g => Nearest x col b l g) ∪ (K.filter fun g => Nearest x col b' l' g)) {v}
  have c5 := Finset.card_union_le (K.filter fun g => Nearest x col b l g) (K.filter fun g => Nearest x col b' l' g)
  rw [Finset.card_singleton] at c4
  obtain ⟨g, hg, g', hg', gg⟩ := Finset.one_lt_card.1 (by omega : 1 < (K \ ((K.filter fun g => Nearest x col b l g) ∪ (K.filter fun g => Nearest x col b' l' g) ∪ {v})).card)
  have fin : ∀ {g}, g ∈ K \ ((K.filter fun g => Nearest x col b l g) ∪ (K.filter fun g => Nearest x col b' l' g) ∪ {v}) →
      g ≠ v ∧ Mem x b g ∧ ¬ Nearest x col b l g ∧ ¬ Nearest x col b' l' g := fun {g} hg => by
    obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 hg
    exact ⟨fun h => k2 (Finset.mem_union_right _ (Finset.mem_singleton.2 h)), un k1,
      fun h => k2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨k1, h⟩))),
      fun h => k2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨k1, h⟩)))⟩
  exact ⟨g, g', fin hg, fin hg', gg⟩

/-- **The state with any colours**: `X` is a height, all followers, places and targets, are at most `1/4` from their rows under `X`, and those of the half of `l` beside `v` rest on their rows. -/
structure Many (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' v : Fin w.1.n) (X F M : ℝ) (t : ℕ) : Prop where
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4
  half : ∀ i, i ≠ v → Mem (plc r α c t) b i → gap w.1.col (plc r α c t) X i = 0 ∧ gap w.1.col (tgt r α c t) X i = 0
  mix : Mixed (plc r α c t) w.1.col b
  floor : Floor (plc r α c t) w.1.col X F l' l
  high : ∀ i, Inner w.1.n (plc r α c t i).1 → M ≤ rowOf w.1.col X i + 1 / 2
  low : (plc r α c t l').2 < X - 7 / 12
  way : ∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c t l') (tgt r α c t l') β)
  side : Rim r α c b l t ∨ (((plc r α c t l).2 < X - 7 / 12 ∧ (tgt r α c t l).2 < X - 7 / 12) ∧ Lower (plc r α c t) w.1.col b)

/-- **From the state `Many` the start is over in time**, for every even `n ≥ 12` and any number of colours, if no leader is outside. -/
theorem over_of_many (D : Duo r α c e b b' l l') (n12 : 12 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0)
    (K : Many r α c b b' l l' v X F M t) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨g, g', ⟨gv, mg, fg⟩, ⟨gv', mg', fg'⟩, gg⟩ := two_free (v := v) (l := l) (l' := l') (SevenLastMono.team_in D z z') D.even n12 (D.lead t).1 (D.lead' t).1
  exact over_of_wide D hF hH hN hJ ⟨mg, mg', gg, fg, fg', K.mix, K.floor, K.high, K.near, K.half g gv mg, K.half g' gv' mg', .inl K.low, K.way, K.side⟩ hE

/-! ## 5. When a leader at home can have its target strictly inside -/

/-- **One look**: a leader exactly on its base column that gets a target off this column in a good view is at least as high as every follower. -/
theorem top_view {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ : ℝ} {l f : Fin n} {z : ℝ × ℝ} (h : Team x col e) (hc : Settle.Cells x e) (hn : 6 ≤ n) (ho : ¬ Odd n)
    (hl : Leads x b l) (hT : Turn col x l ρ z) (hS : Snd col x l) (hin : ∀ β p, Leads x β p → offs β (x p).1 ≤ 0) (hx : (x l).1 = b) (hz : z.1 ≠ b) (hf : Foll n (x f).1) :
    (x f).2 ≤ (x l).2 := by
  have hout : ∀ β p, Leads x β p → ¬ Outside β (x p).1 := fun β p hp => not_out (SevenRowGroups.ne_zero h.n5 ho hp.1) (hin β p hp)
  obtain ⟨a, ha, -, Ξ, hI | hI⟩ := hS
  swap
  · obtain ⟨zt, β, -, -, e1, -, h1⟩ := SevenSeenOver.lead_go h ho hl hT (SevenLooseOver.no_home hin ho h.n5) (SevenLooseOver.no_wait hl hin) hout ha hI (SevenLooseInner.row_ex h hc hn ho hl hI)
    have h2 : zt.1 = b := by rcases h1 with ⟨-, h1⟩ | ⟨-, h1, -⟩; exacts [congrArg Prod.fst h1, h1]
    refine absurd ?_ hz
    rw [e1]; unfold partWay; simp only [hx, h2]; ring
  obtain ⟨g, hg, hog, s, -, s0, s1, -, -, ex, -⟩ := (SevenSeenService.serve_of h hl hI).1.lead b l hl
  have ev : x l = (b, Ξ) := by rw [ex]; exact Service.onWay_col h hl.1 hg hog s0 s1 (by rw [← ex]; exact hx)
  have eΞ : (x l).2 = Ξ := by rw [ev]
  rw [eΞ]
  rcases hI.2.1 _ (SevenSeenInside.mem_seenBy (ne_of h hf hl)) hf with (h1 | h1) | ⟨-, -, -, ⟨-, h1⟩, -⟩
  · exact le_of_eq h1
  · have h1 : (x f).2 = rowOf col Ξ f := h1
    rw [h1]; linarith [rowOf_le col Ξ f]
  · exact h1.le

/-- **A leader at home with its target strictly inside has no follower above it**, if it rested at some `s ≤ t` and `Loose` held from `s` to `t`. -/
theorem top_of_aim (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (st : s ≤ t) (h0 : tgt r α c s l' = plc r α c s l') (L : ∀ v, s ≤ v → v ≤ t → SevenLooseReturn.Loose r α c b b' l l' v)
    (hx : (plc r α c t l').1 = b') (hz : offs b' (tgt r α c t l').1 < 0) (hi : Inner w.1.n (plc r α c t i).1) : (plc r α c t i).2 ≤ (plc r α c t l').2 := by
  have zt : offs b' (plc r α c t l').1 = 0 := by rw [hx]; exact offs_base D.b0'
  rcases SevenLastOutsideOld.leg_or_rest D h0 t st with h | ⟨u, su, ut, hl, e1, way⟩
  · rw [h, zt] at hz; exact absurd hz (lt_irrefl _)
  rw [e1] at hz
  obtain ⟨γ, g0, g1, ep⟩ := way t ut.le le_rfl
  have eo : offs b' (plc r α c u l').1 + γ * (offs b' (tgt r α c (u + 1) l').1 - offs b' (plc r α c u l').1) = 0 := by
    rw [← offs_mix D.b0', ← zt, ep]; rfl
  have hS : Snd w.1.col (plc r α c u) l' := by
    by_contra hS
    have h1 := (D.bad_mono hl ⟨(L u su ut.le).no_home D, hS⟩).1
    rcases min_le_iff.1 h1 with h1 | h1
    · linarith
    · nlinarith
  have hin := SevenLooseHalt.inside_of D hS
  have hp := hin b' l' (D.lead' u)
  have hg : γ = 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos g0 hz.le
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 g1) hp
    exact (mul_eq_zero.1 (le_antisymm h1 (by linarith))).resolve_right hz.ne
  have e2 : plc r α c t l' = plc r α c u l' := by rw [ep, hg]; exact SevenRowGroups.part_zero
  rw [e2]
  have hx' : (plc r α c u l').1 = b' := e2 ▸ hx
  exact (SevenLastOutsideOld.sinks D L (D.inner 0 hi) u t su ut.le le_rfl).trans
    (top_view (SevenLoosePending.team_le D hin) (D.cells u) n6 D.even (D.lead' u) (D.look hl).2.2 hS hin hx' (fun h => by rw [h, offs_base D.b0'] at hz; exact lt_irrefl _ hz) (D.inner u hi).foll)

/-- **At the first last step after a rest**, for both leaders: a leader exactly on its base column with its target strictly inside has no follower above it, or the start is over in time. -/
theorem top_of_step (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ SevenLooseInner.LastStep r α c v) (hE : r.EpochsBetween (N + 2 + 1) t T)
    (hi : Inner w.1.n (plc r α c t i).1) :
    ((plc r α c t l).1 = b → offs b (tgt r α c t l).1 < 0 → (plc r α c t i).2 ≤ (plc r α c t l).2) ∧
      ((plc r α c t l').1 = b' → offs b' (tgt r α c t l').1 < 0 → (plc r α c t i).2 ≤ (plc r α c t l').2) := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have L := SevenLooseReturn.loose_on (N := N) O hB hR (by linarith) hE h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h))
  exact ⟨fun h5 h6 => top_of_aim D.symm n6 h1 (congrFun h3 _) (fun v a1 a2 => (L v a1 a2).symm) h5 h6 hi, fun h5 h6 => top_of_aim D n6 h1 (congrFun h3 _) L h5 h6 hi⟩

/-- **In the state `LeftWide` with the rank of `v` below the rank of `a` the target of `l'` is not strictly inside**, at the first last step after a rest: then `v` is above `l'`. -/
theorem no_dive (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ SevenLooseInner.LastStep r α c v) (hE : r.EpochsBetween (N + 2 + 1) t T)
    (S : LeftWide r α c b b' l l' v a Y t) (lt : rk (palette w.1.col) (w.1.col v) < rk (palette w.1.col) a) : ¬ offs b' (tgt r α c t l').1 < 0 := fun h => by
  have h1 := (top_of_step O n6 hH hN K st first hE S.fv).2 S.home' h
  have h2 := (abs_le.1 (S.near v S.fv).1).1
  have h3 : (rk (palette w.1.col) (w.1.col v) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast lt
  have h4 : gap w.1.col (plc r α c t) (top w.1.col a Y) v = (plc r α c t v).2 - (Y + rk (palette w.1.col) a - rk (palette w.1.col) (w.1.col v)) := by unfold gap rowOf row top; ring
  rcases S.aim' with ⟨h5, -⟩ | ⟨-, h5, -⟩ <;> linarith

/-- **With the other order of the ranks** a target of `l'` strictly inside needs `l'` exactly at the height `Y`, at the first last step after a rest. -/
theorem dive_row (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ SevenLooseInner.LastStep r α c v) (hE : r.EpochsBetween (N + 2 + 1) t T)
    (S : LeftWide r α c b b' l l' v a Y t) (lt : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col v)) (h : offs b' (tgt r α c t l').1 < 0) : (plc r α c t l').2 = Y := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (by rw [S.home, offs_base D.b0]) (by rw [S.home', offs_base D.b0'])
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨g, hg, gv⟩ := Finset.exists_mem_ne (by omega : 1 < (SevenSeenService.halfOf (plc r α c t) b).card) v
  obtain ⟨h7, h8⟩ := SevenSeenService.mem_half.1 hg
  have h1 := (top_of_step O (by omega) hH hN K st first hE (inner_of tm h7)).2 S.home' h
  rw [(S.half g gv (inner_of tm h7) h8).1] at h1
  rcases S.aim' with ⟨h5, -⟩ | ⟨h5, -⟩
  · exact le_antisymm h5 h1
  · exact absurd h5 (not_lt.2 lt.le)

end time

end SevenLastHomeWide
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
