module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallRest

/-!
# Even teams, C1 with three or more colours: a leader strictly inside, and a leader that has left the top

Hub task 7983, after 7942 (`SevenLastManyEightCallRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the residual `CallRestLeft` becomes smaller.  None of the cases 1 to 5 is closed in full, so the join keeps an
alternative.**

## The result, inside `Cast`

At the first departure `v` from the common height `Ξ` a follower `g` with an old target has left downwards.  Let `l` be the leader of its half and `l'` the other one; `O` is the set of the robots with old targets.  Three conditions on the places and
targets at `v` are over within `restEpochs` epochs, girt team or not:

* **`CallLastAlone`**, in 3b and 3c, with `l` strictly inside: every follower but `g` rests at `Ξ`; `l` is not in `O` and its target `z` is not the signal point for `g`; and (far) a follower of the half is nearer than `g`; or (off) `g` is already
  more than `3/4` under `z`; or `CallLastClear`: no signal point for `g`, of any rank, is under `z` on the column of `z`, or under `z`, farther out and more than `3/4` over the target of `g`;
* **`CallLastFallen`**, in 3a, 3b and 3c: every follower but `g` rests at `Ξ` or on its row, one of them at `Ξ`; and `l'` is in `O` and not at `(b', Ξ)`: it has left the top, down its base column or outwards.  **Nothing is asked of `l`**;
* **`CallLastGone`**, in every case: a leader of `O` is, with its target, strictly outside, and the followers cannot come to one height under `Ξ` (`CallRestUneven`; for example one of them rests at `Ξ`).  Nothing else is asked, also with a second old target.

**What is left of 3b and 3c with all other followers at rest** (`callLast_read`): all of them are at `Ξ`; `g` is the nearest follower of its half; `z` is strictly between the ends of the ray to the signal point for `g`; `g` is at most `3/4` under `z`;
and a signal point for `g` of a rank **larger than its own** is under `z`, exactly on the column of `z`, or farther out and more than `3/4` over the target of `g`.  So `l` can only call `g` for a wrong rank, at an exact hit; and if `g` has the last rank,
nothing is left (`callLast_last`).

## Why

* `l` is at `Ξ` or lower and a follower is at `Ξ`, so every service that fits has the level `Ξ` (`callLast_level`).  In it `g` is neither at `Ξ` nor on its row, so `l` would stand on a signal point for `g`; then every nearer follower would be on its row
  (`CallLastPlace.miss`).  No rows fit either.  So no leader has a good view and every follower keeps its target (`callLast_bad`, `callLast_foll`).
* (far) needs no more.  Else `l` breaks from `z` (`callLast_look`): straight down while `g` is at most `3/4` under it; else sideways at its height, and then always sideways, as `g` only sinks.  On these ways it meets no signal point (`CallLastPath.next`).
* If `l'` has left the top it stays under its home line, and stands on no `(b', Y)` with `Y ≥ Ξ`: no service fits (`callLast_under`).
* One dark leader is enough: the start is over by `dark_over` (`callLast_dark`).

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so `False` as a conclusion
says that the start is over up to `T`.  *Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.
*Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Wait* is `W : CallRestWait` (task 7942: `g` waits and does not rise, all others rest at `Ξ` or on their rows), *Top* is `A : CallLastTop`, *Path* is `L : CallLastPath`, *Shut* is
`S : CallLastShut`, *Under* is `M : CallLastUnder`.  *Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Rest* is `rest` (all followers but `g` rest at `Ξ` or on their rows).
For one state: *Team* is `tm`, `ho` (`n` even); *Leads* is `hl` (`l` leads); *Place* is `P : CallLastPlace`; *All* is `all` (all followers but `g` are at `Ξ`); *Pal* is `hc` (the shown colours are in the palette); *Service* is `hI` (a service fits);
*Colours* are `last`, `kin`, `hues` (`a` has the last rank, two followers have it, and there are two other colours).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`CallLastAlone.ends`** | Open, Eight, Low, Sizes, Cast, Off, Down, `A : CallLastAlone` at `v`, `restEpochs` epochs from `v` | PROVED here, over time: `False` |
| **`CallLastFallen.ends`** | Open, Low, Sizes, Cast, Off, Down, `A : CallLastFallen` at `v`, `restEpochs` epochs from `v` | PROVED here, over time: `False` |
| **`CallLastGone.ends`** | Open, Low, Sizes, Off, `M : CallLastGone` at `v`, `restEpochs` epochs from `v` | PROVED here, over time: `False` |
| **`callLast_free`** | Open, Eight, Low, Sizes, Cast, Off, `restEpochs` epochs from `v` | PROVED here, over time: `CallLastFree` |
| **`callLast_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `CallLastLeft` |
| **`callLast_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallLastLeft` are OPEN |
| **`CallLastLeft.old`** | `h` (the new residual) | PROVED here: containment in the one of task 7942 |
| **`callLast_read`** | Duo, Off, Down, Rest, `hl : l ∉ O`, `aim` (the target of `l` is not the signal point for `g`), `h : ¬ CallRestAlone`, `h' : ¬ CallLastAlone` | PROVED here, one state: what is left of 3b, 3c at rest |
| `callLast_last` | Duo, Off, Down, Rest, `hl`, `aim`, `top` (`g` has the last rank) | PROVED here, one state: `CallRestAlone` or `CallLastAlone` |
| `callLast_read_top` | Rest, `at_` (another follower at `Ξ`), `hl' : l' ∈ O`, `h : ¬ CallLastFallen` | PROVED here, one state: `l'` is on top |
| `CallLastAlone.not_over` | Duo, Eight, Cast, Off, Down, `A` | PROVED here, one state: not over at `v` |
| `CallLastFallen.not_over` | Duo, Cast, Off, Down, `A`, `ins` (`l` is not strictly outside) | PROVED here, one state: not over at `v` |
| `CallLastAlone.path` | Duo, Off, Down, `A` | PROVED here, one state: Wait, Top, Path |
| `CallLastFallen.under` | Duo, Off, Down, `A` | PROVED here, one state: Wait, Under |
| `callLast_in` | Duo, Off, `hg : g ∈ O`, `mg` (`g` is in the half of `b`), `hl`, `aim` | PROVED here, one state |
| `callLast_left` | Duo, Off, `hl' : l' ∈ O`, `off` (`l'` is not on top) | PROVED here, one state |
| `CallLastPath.ends` | Open, Eight, Low, Sizes, Cast, Wait, Top, Path, `darkEpochs` epochs from `s` | PROVED here, over time: `False` |
| `CallLastUnder.ends` | Open, Low, Sizes, Cast, Wait, Under, `darkEpochs` epochs from `s` | PROVED here, over time: `False` |
| `callLast_dark` | Open, Low, Sizes, Cast, `run` (Wait and Shut from `s` to `T`), `keep` (the others keep their places), `top` (one leader is at most `1/10` above `Ξ`), `darkEpochs` epochs | PROVED here, over time: `False` |
| `CallLastPath.next` | Open, Now, Eight, Cast, Wait, Top, Path, `keep` (every follower keeps its target at this event) | PROVED here, one event |
| `callLast_foll` | Open, Now, Cast, Wait, Shut, `hi` (a follower) | PROVED here, one event |
| `callLast_bad` | Duo, Cast, Wait, Shut, `hp` (`p` leads) | PROVED here, one state |
| `callLast_closed` | Duo, Cast, Wait, Shut, Team, `gi` (`g ≠ i`), Pal, `cf` (the shown colours of all followers but `i` are right) | PROVED here, one state |
| `callLast_not_over` | Duo, Cast, Wait, Shut, `ins` | PROVED here, one state |
| `CallLastPath.shut` | Duo, Eight, Cast, Wait, Top, Path | PROVED here, one state: Shut |
| `CallLastUnder.shut` | Duo, Under | PROVED here, one state: Shut |
| `CallLastPath.place` | Duo, Wait, Path | PROVED here, one state: Place |
| `CallLastLane.miss` | Duo, Wait, `hz` (`z₀` is in the disc, on no signal point for `g`), `L : CallLastLane` | PROVED here, one state |
| `callLast_level` | Team, Eight, Leads, `low` (`l` is at `Ξ` or lower), All, Pal, Service | PROVED here, one state |
| `CallLastPlace.miss` | Team, Leads, Place, All, `hg` (`g` is a follower of the half), Pal, Service, `lv` (its level is `Ξ`), `h1`, `h2` (a rank) | PROVED here, one state |
| `callLast_shut` | Team, Eight, Leads, Place, All, `hg`, `up`, `lt` (`g` waits), Pal, `cg` (the shown colour of `g` is right) | PROVED here, one state |
| `callLast_under` | Team, Leads, `un` (`l` is under its home line), `at_` (a follower at `Ξ`), Pal | PROVED here, one state |
| `callLast_rows` | `rest`, `at_`, Colours, `h` (all followers but `g` are within `1/4` of rows) | PROVED here, one state: `False` |
| `callLast_look` | `hn : 5 ≤ n`, Leads, `hb : b ≠ 0`, `hT` (a *Look* of the leader), `hH`, `hW`, `hS` (no home line, no complete break, no good view), `lt` (less than `2/5` outside) | PROVED here, one *Look* |
| `callLast_order` | `hn : 5 ≤ n`, `ho`, `hb`, `hu`, `o`, `hf` (the column of a follower of the half of `b`), `h1`, `h`, `h2` (ranks `q ≤ q'`) | PROVED here |
| `CallLastPlace`, `CallLastOff`, `CallLastTop`, `CallLastClear`, `CallLastLane`, `CallLastPath`, `CallLastShut`, `CallLastUnder`, `CallLastAlone`, `CallLastFallen`, `CallLastGone`, `CallLastFree`, `CallLastLeft` | | DEFINED |
| `CallLastLeft` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `CallLastAlone`, `CallLastFallen`, `CallLastGone` or `CallLastLeft` is given in Lean, and none is known to us; no run was searched.  The two theorems `not_over` say that the states of the first two are not over already; for
`CallLastGone` there is none.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`CallLastLeft`.**  At the first departure `v` none of `CallRayAlone`, `CallRestAlone`, `CallLastAlone`, `CallLastFallen` holds for a follower that has left downwards, `CallLastGone` holds for no leader, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds:
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, at most one follower of its half is at `Ξ`, and `CallLastFallen` fails: `l'` is still on top at `v`, or no follower but `g` is at `Ξ`, or another follower is not at rest at `Ξ` or on its row;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or **the exact hit** of `callLast_read`: all others rest at `Ξ`, `g` is the nearest of its half, and `l`, when it breaks from its target, can stop on a signal point for `g` of a rank larger than its own;
     (`callRest_read` of task 7942 lists also `l ∈ O`; `PartedCalls`, a part of case 3, excludes it.)
     In time `g` is called (task 7892); what follows that call is open in all of these;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
  In 1, 2, 4 and 5 only the states with `CallLastGone`, or with one of the other conditions for some follower, are taken out.
* **What the exact hit does** (hand remarks, not theorems).  `g` can read the wrong rank only while `l'` is on top or on a ray of its own half.  Then its target is the row of that rank, under its own row, so it can stop on its own row or pass it, and a service can fit a view
  for that time.  What follows is open.  An exact hit needs a target of `l` exactly over a signal point, or a stop of `l` exactly on one on its way sideways.
* So `callLast_over_or` and `callLast_over_or_never` keep an alternative.  Its cases 3 and 4 speak, as in task 7892, also of a later time up to `T`; what is taken out here are conditions on the state at `v` alone.
* `CallLastLeft` does not repeat the conditions of `OldLoose` on times after `t`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `callLast_over_or_never` says nothing about it.
* **Positions outside `Sinks` or `Sides`**: a follower of another colour that starts above its row or under `H`, or has another target than `H` (but for the one follower `u` of `Late`); a leader strictly inside its base column.
* `LeaderLeft`; starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.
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

namespace SevenLastManyEightCallLast

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix offs_inj)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastPairLost (sig_polar)
open SevenLastBadInside (Shown others_of)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Cast Sides Sinks mix_ge mix_le)
open SevenLastManyEightCalls (UnderLine UnderLine.mix UnderLine.sink callEpochs)
open SevenLastManyEightMove (shown_eq over_or_loose)
open SevenLastManyEightLoose
open SevenLastManyEightParted
open SevenLastManyEightPartedCalls
open SevenLastManyEightAfterCall
open SevenLastManyEightCallRay
open SevenLastManyEightCallRest

/-! ## 1. Places: all followers but `g` are at `Ξ` -/

section places

variable {n m κ : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ Y v X u ρ : ℝ} {l f g i k : Fin n} {c : Fin n → Fin m} {a : Fin m} {z : ℝ × ℝ}

/-- **The place of the leader `l`**: at `Ξ` or lower; and `g` has a nearer follower in its half, or `l` is on no signal point of the level `Ξ` for `g`. -/
def CallLastPlace (x : Fin n → ℝ × ℝ) (κ : ℕ) (b Ξ : ℝ) (l g : Fin n) : Prop :=
  (x l).2 ≤ Ξ ∧ ((∃ k, (Foll n (x k).1 ∧ Own b (x k).1) ∧ |(x k).1 - b| < |(x g).1 - b|) ∨ PartedMiss n κ b Ξ (x g).1 (x l))

/-- **Every service that fits has the level `Ξ`**, wherever the other leader is. -/
theorem callLast_level (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hl : Leads x b l) (low : (x l).2 ≤ Ξ) (all : ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ)
    (hc : ∀ j, c j ∈ palette col) (hI : InService n (palette col) (Shown x c v) X) : X + v = Ξ := by
  have h1 := partedCalls_reach tm ho hl hc hI
  obtain ⟨f, f', ne, fg, fg', hf, hf'⟩ := others_of tm ho n8 hl.1 g
  have k1 : Ξ ≤ X + v := by have := foll_le hf.1 (.inl hI); rw [all f hf.1 fg] at this; linarith
  have k2 : X + v ≤ Ξ + 1 / 3 := by nlinarith [sq_nonneg (offs b (x l).1)]
  have key : ∀ {j}, Foll n (x j).1 ∧ Own b (x j).1 → j ≠ g → X + v = Ξ ∨ x l = sig n (palette col).card b (X + v) (x j).1 (rk (palette col) (c j)) := fun {j} hj jg => by
    rcases svc_any tm hl hj.1 hj.2 hI with h | h | ⟨-, h⟩
    · exact .inl (by rw [← h, all j hj.1 jg])
    · have h2 := row_below (col := col) (X + v) (c j) (hc j)
      rw [← h, all j hj.1 jg] at h2
      linarith
    · exact .inr h
  rcases key hf fg with h2 | h2
  · exact h2
  rcases key hf' fg' with h3 | h3
  · exact h3
  exact (ne (tm.foll_inj hf.1 hf'.1 (one_signal hl.1 (tm.onCol hf.1) (tm.onCol hf'.1) hf.2 hf'.2 hf.1 hf'.1 (rk_pos (hc f)) (rk_le _ _) (rk_pos (hc f')) (rk_le _ _) (h2.symm.trans h3)).2)).elim

/-- **In a service the leader is on no signal point for `g`**: a nearer follower would be on its row, but it is at `Ξ`. -/
theorem CallLastPlace.miss (P : CallLastPlace x (palette col).card b Ξ l g) (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (all : ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ)
    (hg : Foll n (x g).1 ∧ Own b (x g).1) (hc : ∀ j, c j ∈ palette col) (hI : InService n (palette col) (Shown x c v) X) (lv : X + v = Ξ) {q : ℕ} (h1 : 1 ≤ q) (h2 : q ≤ (palette col).card) :
    x l ≠ sig n (palette col).card b Ξ (x g).1 q := fun h => by
  rcases P.2 with ⟨k, hk, near⟩ | P
  · have h3 := near_rows tm ho hc hl hg.1 hg.2 h1 h2 (by rw [lv]; exact h) hk.1 hk.2 near hI
    have h4 := row_below (col := col) (X + v) (c k) (hc k)
    rw [← h3, all k hk.1 fun h => by rw [h] at near; exact lt_irrefl _ near, lv] at h4
    linarith
  · exact P q h1 h2 h

/-- **No service fits**, if the shown colour of `g` is right. -/
theorem callLast_shut (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hl : Leads x b l) (P : CallLastPlace x (palette col).card b Ξ l g) (all : ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ)
    (hg : Foll n (x g).1 ∧ Own b (x g).1) (up : rowOf col Ξ g + 1 / 2 < (x g).2) (lt : (x g).2 < Ξ) (hc : ∀ j, c j ∈ palette col) (cg : c g = col g) :
    ¬ InService n (palette col) (Shown x c v) X := fun hI => by
  have lv := callLast_level tm ho n8 hl P.1 all hc hI
  rcases svc_any tm hl hg.1 hg.2 hI with h | h | ⟨-, h⟩
  · linarith
  · rw [cg, lv] at h
    have : rowOf col Ξ g = row Ξ (rk (palette col) (col g)) := rfl
    linarith
  · rw [lv] at h
    exact P.miss tm ho hl all hg hc hI lv (rk_pos (hc g)) (rk_le _ _) h

/-- **No service fits while the leader `l'` is under its home line** and some follower is at `Ξ`: the level is not under `Ξ`, and `l'` would stand on top of it. -/
theorem callLast_under (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (un : UnderLine b Ξ (x l)) (at_ : ∃ z, Foll n (x z).1 ∧ (x z).2 = Ξ) (hc : ∀ j, c j ∈ palette col) :
    ¬ InService n (palette col) (Shown x c v) X := fun hI => by
  have h := lead_in_service tm ho hl un.1 hc hI
  obtain ⟨z, hz, zΞ⟩ := at_
  have h1 := foll_le hz (.inl hI)
  have h2 := un.2
  rw [h] at h2
  have h2 : X + v < Ξ + min (offs b b) (2 / 5) / 4 := h2
  rw [SevenOver.offs_self, min_eq_left (by norm_num)] at h2
  linarith

/-- **No rows fit** within `1/4` to all followers but `g`, if they are at `Ξ` or on their rows and one of them is at `Ξ`. -/
theorem callLast_rows (rest : ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) (at_ : ∃ z, z ≠ g ∧ Foll n (x z).1 ∧ (x z).2 = Ξ)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Foll n (x h).1 ∧ col h = a) ∧ Foll n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (h : ∀ f, f ≠ g → Foll n (x f).1 → |(x f).2 - (Y - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4) : False := by
  obtain ⟨z, zg, hz, zΞ⟩ := at_
  have hY : Ξ + 5 / 4 ≤ Y := by
    have h1 := (abs_le.1 (h z zg hz)).2
    have h2 : (1 : ℝ) ≤ rk (palette col) (col z) := by exact_mod_cast rk_pos (mem_palette col z)
    rw [zΞ] at h1; linarith
  have all : ∀ f, f ≠ g → Foll n (x f).1 → (x f).2 = Ξ := fun f fg hf => (rest f hf fg).resolve_right fun k => by
    have h1 := (abs_le.1 (h f fg hf)).1
    have h2 : rowOf col Ξ f = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := rfl
    rw [k, h2] at h1; linarith
  obtain ⟨d, dg, hd, da⟩ : ∃ d, d ≠ g ∧ Foll n (x d).1 ∧ col d ≠ a := by
    obtain ⟨f, f', ⟨⟨hf, fa⟩, hf', fa'⟩, nf⟩ := hues
    by_cases q : f = g
    · exact ⟨f', fun q' => nf (by rw [q, q']), hf', fa'⟩
    · exact ⟨f, q, hf, fa⟩
  obtain ⟨p, pg, hp, pa⟩ : ∃ d, d ≠ g ∧ Foll n (x d).1 ∧ col d = a := by
    obtain ⟨f, f', ⟨⟨hf, fa⟩, hf', fa'⟩, nf⟩ := kin
    by_cases q : f = g
    · exact ⟨f', fun q' => nf (by rw [q, q']), hf', fa'⟩
    · exact ⟨f, q, hf, fa⟩
  have h3 := abs_le.1 (h d dg hd)
  have h4 := abs_le.1 (h p pg hp)
  rw [all d dg hd] at h3
  rw [all p pg hp, pa] at h4
  have h5 : (rk (palette col) (col d) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast last d hd da
  linarith [h3.2, h4.1]

/-- **What a leader does that breaks**, less than `2/5` outside: straight down, if no follower is more than `3/4` under it; or sideways and not inwards, if some follower is, or if all followers are more than `2` above it. -/
theorem callLast_look (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hS : ¬ Snd col x i) (lt : offs b (x i).1 < 2 / 5) :
    ((z.1 = (x i).1 ∧ z.2 ≤ (x i).2) ∧ ∀ k, Inner n (x k).1 → (x i).2 ≤ (x k).2 + 3 / 4) ∨
      ((z.2 = (x i).2 ∧ offs b (x i).1 ≤ offs b z.1) ∧ ((∃ k, Inner n (x k).1 ∧ (x k).2 + 3 / 4 < (x i).2) ∨ ∀ k, Inner n (x k).1 → (x i).2 + 2 ≤ (x k).2)) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have flat : ∀ s : ℝ, 2 / 5 ≤ s → t = (b + outward σ b (x i).1 * s, 0) → z.2 = (x i).2 ∧ offs b (x i).1 ≤ offs b z.1 := fun s hs ht => by
    rw [hz, ht]
    refine ⟨by show (x i).2 + β * (0 + (x i).2 - (x i).2) = _; ring, ?_⟩
    show _ ≤ offs b ((x i).1 + β * (b + outward σ b (x i).1 * s - (x i).1))
    rw [offs_mix hb, SevenReturns.offs_out hb]
    exact mix_ge b0 b1 le_rfl (by linarith)
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨d, hdK, hS'⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine absurd ⟨d, hdK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hw : ∀ k, Inner n (x k).1 → w ≤ (x k).2 - (x i).2 := fun k hk => hlow _ (inner_tidy (hQ.mem fun h : k = i => hk b' hb' (h ▸ hw')) hk) hk.foll
  obtain ⟨j, hj, ej⟩ : ∃ j, Inner n (x j).1 ∧ (x j).2 - (x i).2 = w := by
    obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    exact ⟨j, h2, hqw⟩
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, ht⟩ | ⟨h, ⟨⟨-, h'⟩, ht⟩ | ⟨h', ht⟩⟩⟩
  · exact absurd h lt.ne
  · exact .inr ⟨flat (2 / 5) le_rfl ht, .inr fun k hk => by linarith [hw k hk]⟩
  · exact .inr ⟨flat (1 / 2) (by norm_num) (by rw [ht]; refine Prod.ext ?_ rfl; show _ + _ / 2 = _ + _ * (1 / 2); ring), .inl ⟨j, hj, by linarith⟩⟩
  · have h2 : 0 ≤ w + 3 / 4 := not_lt.1 fun h3 => h' ⟨lt, h3⟩
    refine .inl ⟨?_, fun k hk => by linarith [hw k hk]⟩
    rw [hz, ht]
    refine ⟨by show (x i).1 + β * ((x i).1 - (x i).1) = _; ring, ?_⟩
    show (x i).2 + β * (w - 2 * ((palette col).card : ℝ) - 2 + (x i).2 - (x i).2) ≤ _
    push Not at h
    nlinarith

/-- **The signal points for one column go inwards to the base with the rank**: a smaller rank is farther inside. -/
theorem callLast_order (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) {q q' : ℕ} (h1 : 1 ≤ q) (h : q ≤ q') (h2 : q' ≤ κ) :
    offs b (sig n κ b X u q).1 ≤ offs b (sig n κ b X u q').1 := by
  obtain ⟨i, i1, i2, -, H⟩ := sig_polar hn ho hb hu o hf κ
  rw [((H q).2 h1 (h.trans h2) X).1, ((H q').2 (h1.trans h) h2 X).1]
  have h3 : theta n κ i q ≤ theta n κ i q' := by
    unfold theta
    have h4 : (q : ℝ) ≤ q' := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 := Real.cos_le_cos_of_nonneg_of_le_pi (theta_mem i1 i2 h1 (h.trans h2)).1.le (by linarith [(theta_mem i1 i2 (h1.trans h) h2).2, Real.pi_pos]) h3
  linarith

/-- **A leader that breaks from `z` stops on no signal point** of the level `Ξ` for the column `u`: under `z` there is none on its column, and none farther out and more than `3/4` over the height `Y`. -/
def CallLastOff (n κ : ℕ) (b Ξ u : ℝ) (z : ℝ × ℝ) (Y : ℝ) : Prop :=
  ∀ q, 1 ≤ q → q ≤ κ → (sig n κ b Ξ u q).2 < z.2 → offs b (sig n κ b Ξ u q).1 ≠ offs b z.1 ∧ (offs b z.1 < offs b (sig n κ b Ξ u q).1 → (sig n κ b Ξ u q).2 ≤ Y + 3 / 4)

end places

/-! ## 2. The states -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f k p : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v u : ℕ} {O : Finset (Fin w.1.n)} {z₀ : ℝ × ℝ}

/-- **All followers but `g` are at `Ξ`** at the time `t`. -/
def CallLastTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → (plc r α c t f).2 = Ξ

/-- `CallLastOff` for the follower `g` and its target at the time `t`. -/
def CallLastClear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (g : Fin w.1.n) (z₀ : ℝ × ℝ) (t : ℕ) : Prop :=
  CallLastOff w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 z₀ (tgt r α c t g).2

/-- **The way of the leader `l`**, whose target at the departure was `z₀`: (disc) on the way to `z₀`; (down) straight down from `z₀`, and no signal point for `g` can be met; (side) sideways, `g` more than `3/4` under it;
(deep) more than `1/3` under `Ξ`; (out) not strictly inside its base column. -/
def CallLastLane (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (z₀ : ℝ × ℝ) (t : ℕ) : Prop :=
  (PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (plc r α c t l) ∧ tgt r α c t l = z₀) ∨
  (CallLastClear r α c b Ξ g z₀ t ∧ (offs b (plc r α c t l).1 = offs b z₀.1 ∧ offs b (tgt r α c t l).1 = offs b z₀.1) ∧ (plc r α c t l).2 ≤ z₀.2 ∧ (tgt r α c t l).2 ≤ z₀.2) ∨
  (((tgt r α c t l).2 = (plc r α c t l).2 ∧ offs b z₀.1 ≤ offs b (plc r α c t l).1 ∧ offs b (plc r α c t l).1 ≤ offs b (tgt r α c t l).1) ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t l).2 ∧
    ((plc r α c t l).2 = z₀.2 ∨ (plc r α c t l).2 < z₀.2 ∧ CallLastClear r α c b Ξ g z₀ t)) ∨
  ((plc r α c t l).2 < Ξ - 1 / 3 ∧ (tgt r α c t l).2 < Ξ - 1 / 3) ∨
  (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1)

/-- **A state in which `g` is never called**: `l` is at `Ξ` or lower with its target; and `g` has a nearer follower in its half, or `l` is on such a way, from a target `z₀` in the disc on no signal point for `g`. -/
def CallLastPath (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (z₀ : ℝ × ℝ) (t : ℕ) : Prop :=
  ((plc r α c t l).2 ≤ Ξ ∧ (tgt r α c t l).2 ≤ Ξ) ∧
    ((∃ k, Mate r α c b k ∧ |(plc r α c 0 k).1 - b| < |(plc r α c 0 g).1 - b|) ∨
      PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 z₀ ∧ ((plc r α c t g).2 + 3 / 4 < z₀.2 ∨ CallLastClear r α c b Ξ g z₀ t) ∧ CallLastLane r α c b Ξ l g z₀ t)

/-- On such a way the leader is on no signal point for `g`. -/
theorem CallLastLane.miss (D : Duo r α c e b b' l l') (W : CallRestWait r α c b Ξ g t) (hz : PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 z₀) (L : CallLastLane r α c b Ξ l g z₀ t) :
    PartedMiss w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (plc r α c t l) := fun q h1 h2 h => by
  obtain ⟨mg, -, -, fall⟩ := W.wait
  obtain ⟨s1, s2, s3, s4⟩ := sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll h1 h2
  have same : offs b (plc r α c t l).1 = offs b z₀.1 → (plc r α c t l).2 = z₀.2 → False := fun k1 k2 =>
    hz.2 q h1 h2 ((Prod.ext (offs_inj D.b0 k1) k2 : plc r α c t l = z₀).symm.trans h)
  rcases L with ⟨L, -⟩ | ⟨C, ⟨k1, -⟩, k2, -⟩ | ⟨⟨-, k1, -⟩, k2, k3⟩ | ⟨k1, -⟩ | ⟨k1, -⟩
  · exact L.2 q h1 h2 h
  · rcases k2.eq_or_lt with k3 | k3
    · exact same k1 k3
    · exact (C q h1 h2 (by rw [← h]; exact k3)).1 (by rw [← h]; exact k1)
  · rw [← h] at s1 s4
    rcases k3 with k3 | ⟨k3, C⟩
    · refine same (le_antisymm ?_ k1) k3
      have h3 := hz.1
      rw [← k3] at h3
      nlinarith
    · obtain ⟨c1, c2⟩ := C q h1 h2 (by rw [← h]; exact k3)
      rw [← h] at c1 c2
      have := c2 (k1.lt_of_ne c1.symm)
      linarith
  · rw [h] at k1; linarith
  · rw [h] at k1; linarith

theorem CallLastPath.place (D : Duo r α c e b b' l l') (W : CallRestWait r α c b Ξ g t) (L : CallLastPath r α c b Ξ l g z₀ t) : CallLastPlace (plc r α c t) (palette w.1.col).card b Ξ l g := by
  obtain ⟨⟨h1, -⟩, L⟩ := L
  refine ⟨h1, L.imp (fun ⟨k, mk, h⟩ => ⟨k, ⟨(mk.at D t).1.foll, (mk.at D t).2⟩, by rwa [D.column t mk.1, D.column t W.wait.1.1]⟩) fun ⟨hz, _, L⟩ => ?_⟩
  rw [D.column t W.wait.1.1]
  exact L.miss D W hz

/-! ## 3. Nobody has a good view -/

/-- **No view fits a service at the time `t`**: none that shows the colour of `g`, and none in which `l` stands on a signal point for `g`; and a follower other than `g` is at `Ξ`. -/
structure CallLastShut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l g : Fin w.1.n) (t : ℕ) : Prop where
  own : Team (plc r α c t) w.1.col e → ∀ (cc : Fin w.1.n → Fin w.1.m) (V X : ℝ), (∀ j, cc j ∈ palette w.1.col) → cc g = w.1.col g → ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X
  call : Team (plc r α c t) w.1.col e → ∀ (cc : Fin w.1.n → Fin w.1.m) (V X : ℝ), (∀ j, cc j ∈ palette w.1.col) → InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X →
    ∀ (Y : ℝ) (q : ℕ), 1 ≤ q → q ≤ (palette w.1.col).card → (∀ m, Foll w.1.n (plc r α c t m).1 → Own b (plc r α c t m).1 → m ≠ g → (plc r α c t m).2 = Y ∨ (plc r α c t m).2 = rowOf w.1.col Y m) →
      plc r α c t l ≠ sig w.1.n (palette w.1.col).card b Y (plc r α c t g).1 q
  at_ : ∃ z, z ≠ g ∧ Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c t z).2 = Ξ

/-- All other followers at `Ξ`, and `l` at a place as above. -/
theorem CallLastPath.shut (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t) (A : CallLastTop r α c Ξ g t) (L : CallLastPath r α c b Ξ l g z₀ t) :
    CallLastShut r α c b Ξ e l g t := by
  have P := L.place D W
  have hg := W.wait.1.at D t
  have all : Team (plc r α c t) w.1.col e → ∀ f, Foll w.1.n (plc r α c t f).1 → f ≠ g → (plc r α c t f).2 = Ξ := fun tm f hf fg => A f (D.inner 0 (inner_of tm hf)) fg
  refine ⟨fun tm cc V X hc cg => callLast_shut tm D.even n8 (D.lead t) P (all tm) ⟨hg.1.foll, hg.2⟩ W.wait.2.1.1 W.wait.2.1.2 hc cg, fun tm cc V X hc hS Y q k1 k2 h2 h1 => ?_, ?_⟩
  · have sp := sig_point (Ξ := Y) D.n5 D.even (D.lead 0).1 (tm.onCol hg.1.foll) hg.2 hg.1.foll k1 k2
    rw [← h1] at sp
    obtain ⟨m, -, -, mg, -, ⟨hm, om⟩, -⟩ := others_of tm D.even n8 (D.lead 0).1 g
    -- the signal is one of the level `Ξ`
    have eY : Y = Ξ := by
      have h3 := h2 m hm om mg
      rw [all tm m hm mg] at h3
      rcases h3 with h3 | h3
      · exact h3.symm
      · have h4 := row_below (col := w.1.col) Y (w.1.col m) (mem_palette _ _)
        have h5 : rowOf w.1.col Y m = row Y (rk (palette w.1.col) (w.1.col m)) := rfl
        linarith [P.1, sp.2.2.1]
    exact P.miss tm D.even (D.lead t) (all tm) ⟨hg.1.foll, hg.2⟩ hc hS (callLast_level tm D.even n8 (D.lead t) P.1 (all tm) hc hS) k1 k2 (by rw [← eY]; exact h1)
  · obtain ⟨f, f', ⟨h1, h2⟩, ne⟩ := C.kin
    by_cases h : f = g
    · exact ⟨f', fun h' => ne (by rw [h, h']), h2.1, A f' h2.1 fun h' => ne (by rw [h, h'])⟩
    · exact ⟨f, h, h1.1, A f h1.1 h⟩

/-- **No service and no final phase fits a view that shows the colour of `g`.** -/
theorem callLast_closed (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t) (S : CallLastShut r α c b Ξ e l g t)
    (tm : Team (plc r α c t) w.1.col e) {i : Fin w.1.n} (gi : g ≠ i) {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ}
    (hc : ∀ j, cc j ∈ palette w.1.col) (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) :
    ¬ (InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) := by
  have hg := W.wait.1.at D t
  rintro (hS | hF)
  · exact S.own tm cc V X hc (cf g gi hg.1.foll) hS
  · obtain ⟨last, kin, hues⟩ := callRest_cast_foll D C tm
    refine callRest_rows (i := i) (Y := X + V) (fun f hf fg => (W.rest f (D.inner 0 (inner_of tm hf)) fg).2) hg.1.foll W.wait.2.1.1 W.wait.2.1.2 last kin hues gi fun f hf h => ?_
    have h1 : |(plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) h).1
    rw [cf f hf h] at h1
    rwa [show (plc r α c t f).2 - (X + V - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = (plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) by ring]

/-- **No leader has a good view.** -/
theorem callLast_bad (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t) (S : CallLastShut r α c b Ξ e l g t)
    (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := fun hS => by
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  obtain ⟨d, hd, -, X, h⟩ := hS
  rw [← shown_eq] at h
  exact callLast_closed (i := p) D C W S tm (fun h' => (W.wait.1.at D t).1 β hp.1 (h' ▸ hp.2)) (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (fun f hf _ => ite_eq_right hf) h

/-- **Every follower keeps its target**, `g` too. -/
theorem callLast_foll (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t) (S : CallLastShut r α c b Ξ e l g t)
    {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) : tgt r α c (t + 1) i = tgt r α c t i := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact e2
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact SevenLastMono.out_stay Op ht hi' hT hp h
  have tm := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have hW := Op.no_wait ht
  have hH := W.no_home D C
  have hg := W.wait.1.at D t
  have rest : ∀ f, Foll w.1.n (plc r α c t f).1 → f ≠ g → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f := fun f hf fg => (W.rest f (D.inner 0 (inner_of tm hf)) fg).2
  rcases SevenLastBadInside.gate tm hW hH hi'.foll hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact h
  by_cases gi : g = i
  swap
  · exact (callLast_closed D C W S tm gi hc cf hS).elim
  subst gi
  obtain ⟨last, kin, hues⟩ := callRest_cast_foll D C tm
  rcases SevenSeenService.foll_look tm hW hH hi'.foll hT with h | home | ⟨β, p, hp, o, Y, q, k1, k2, h1, h2, -⟩
  · exact h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a', X, V, β, s, -, -, h1, -, h2⟩
    · exact h
    obtain ⟨h3, h4⟩ := callRest_own V (fun β p hp => callRest_lead D C hp) rest hg.1.foll W.wait.2.1.1 last kin hues
    have s0 : s = 0 := by
      by_contra q
      obtain ⟨β', p', hp', h5, -⟩ := h2 q
      exact h4 (h5.symm.trans (callRest_lead D C hp'))
    refine Prod.ext ?_ (by rw [h1, s0, h3]; ring)
    rw [SevenLastManyEightCalls.target_on_column D hi (t + 1), e1]
  exfalso
  obtain rfl := own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) o hg.2
  obtain rfl := tm.lead_one hp (D.lead t)
  rcases hS with hS | hF
  · exact S.call tm cc _ X hc hS Y q k1 k2 h2 h1
  obtain ⟨z, zg, hz, zΞ⟩ := S.at_
  refine callLast_rows (Y := X + (plc r α c t g).2) rest ⟨z, zg, (D.inner t hz).foll, zΞ⟩ last kin hues fun f fg hf => ?_
  have h3 : |(plc r α c t f).2 - (plc r α c t g).2 - (X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) hf).1
  rw [cf f fg hf] at h3
  rwa [show (plc r α c t f).2 - (X + (plc r α c t g).2 - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = (plc r α c t f).2 - (plc r α c t g).2 - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) by ring]

/-- **Such a state is not over**, while `l` is not strictly outside. -/
theorem callLast_not_over (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t) (S : CallLastShut r α c b Ξ e l g t) (ins : offs b (plc r α c t l).1 ≤ 0) :
    ¬ Over r α c t := by
  rintro (h | h | ⟨H', h1, -⟩)
  · have k := h.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
    simp only [zero_mul, add_zero] at k
    refine callLast_bad D C W S (D.lead t) ⟨w.1.col l, mem_palette _ _, ?_⟩
    have e : (fun j => (plc r α c t j, if j = l then w.1.col l else w.1.col j)) = fun j => (plc r α c t j, w.1.col j) := by
      funext j; split_ifs with hj
      · rw [hj]
      · rfl
    rw [e]; exact k
  · have k : offs b (plc r α c t l).1 = 2 / 5 := (h b l (D.lead t)).1.1
    linarith
  · exact W.no_home D C (SevenMixed.home_x.1 ⟨H', h1⟩)

/-- **A state without a service that lasts ends the start in time**; one of the two leaders, `p`, is not too high at the beginning. -/
theorem callLast_dark (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (run : ∀ t, s ≤ t → t ≤ T → CallRestWait r α c b Ξ g t ∧ CallLastShut r α c b Ξ e l g t)
    (keep : ∀ t, s ≤ t → t < T → ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → plc r α c (t + 1) f = plc r α c t f)
    (top : ((plc r α c s l).2 ≤ Ξ + 1 / 10 ∧ (tgt r α c s l).2 ≤ Ξ + 1 / 10) ∨ (plc r α c s l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c s l').2 ≤ Ξ + 1 / 10) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have sT := epochs_le hE
  obtain ⟨k, kg, hk, kΞ⟩ := (run s le_rfl sT).2.at_
  have still : ∀ t, s ≤ t → t ≤ T → (plc r α c t k).2 = Ξ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => kΞ
    | succ t ht ih => exact fun hT => by rw [keep t ht (by omega) k hk kg]; exact ih (by omega)
  have low : ∀ τ, s ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → Ξ - (palette w.1.col).card - 1 / 2 ≤ (plc r α c τ i).2 := fun τ h1 h2 i hi => by
    have W := (run τ h1 h2).1
    have h4 : rowOf w.1.col Ξ i = Ξ - ((rk (palette w.1.col) (w.1.col i) : ℝ) + 1 / 2) := rfl
    have h5 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    by_cases ig : i = g
    · rw [ig] at h4 h5 ⊢; linarith [W.wait.2.1.1]
    · rcases (W.rest i (D.inner 0 hi) ig).2 with h | h
      · linarith
      · linarith
  have rest : ∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ k).2 = Ξ ∧ (tgt r α c τ k).2 = Ξ := fun τ h1 h2 =>
    ⟨still τ h1 h2, by rw [((run τ h1 h2).1.rest k hk kg).1]; exact still τ h1 h2⟩
  rcases top with top | top
  · obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := Ξ) (F := Ξ - (palette w.1.col).card - 1 / 2) D.symm Op.frame hH.symm hN hJ hk
      ⟨fun τ h1 h2 => (run τ h1 h2).1.no_home D C, fun τ h1 h2 => callLast_bad D C (run τ h1 h2).1 (run τ h1 h2).2 (D.lead τ), low, rest⟩
      ⟨by linarith [top.1, hH.1], by linarith [top.2, hH.1]⟩ hE
    exact Op.opn u₀ h1 h2
  · obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := Ξ) (F := Ξ - (palette w.1.col).card - 1 / 2) D Op.frame hH hN hJ hk
      ⟨fun τ h1 h2 => (run τ h1 h2).1.no_home D C, fun τ h1 h2 => callLast_bad D C (run τ h1 h2).1 (run τ h1 h2).2 (D.lead' τ), low, rest⟩
      ⟨by linarith [top.1, hH.1], by linarith [top.2, hH.1]⟩ hE
    exact Op.opn u₀ h1 h2

/-! ## 4. The way of the leader -/

/-- **One event for the leader `l`**, if the followers keep their targets. -/
theorem CallLastPath.next (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t) (A : CallLastTop r α c Ξ g t)
    (L : CallLastPath r α c b Ξ l g z₀ t) (keep : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i) : CallLastPath r α c b Ξ l g z₀ (t + 1) := by
  have D := Op.duo
  have hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l := ⟨W.no_home D C, callLast_bad D C W (L.shut D n8 C W A) (D.lead t)⟩
  have mg := W.wait.1
  have fall : (plc r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
    obtain ⟨γ, c0, c1, h⟩ := callRay_event D t g
    rw [h]
    exact mix_le c0 c1 le_rfl W.wait.2.2.2
  have clear : CallLastClear r α c b Ξ g z₀ t → CallLastClear r α c b Ξ g z₀ (t + 1) := fun h => by unfold CallLastClear; rw [keep mg.1]; exact h
  have D' := D.symm
  obtain ⟨⟨h1, h2⟩, L⟩ := L
  have low : (plc r α c (t + 1) l).2 ≤ Ξ ∧ (tgt r α c (t + 1) l).2 ≤ Ξ := by
    rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨mix_le g0 g1 h1 h2, h2⟩
    · rw [e1]; exact ⟨h1, (D'.bad_mono hl hB).2.trans h1⟩
  refine ⟨low, L.imp id fun ⟨hz, S, L⟩ => ⟨hz, S.imp (fun h => by linarith) clear, ?_⟩⟩
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · -- a move
    have o1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
    have y1 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
    unfold CallLastLane
    rw [e2]
    rcases L with ⟨k1, k2⟩ | ⟨C, ⟨k1, k2⟩, k3, k4⟩ | ⟨⟨k1, k2, k3⟩, k4, k5⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · refine .inl ⟨?_, k2⟩
      rw [e1, k2]
      exact k1.mix D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll hz g0 g1
    · exact .inr (.inl ⟨clear C, ⟨by rw [o1, k1, k2]; ring, k2⟩, by rw [y1]; exact mix_le g0 g1 k3 k4, k4⟩)
    · have y2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 := by rw [y1, k1]; ring
      refine .inr (.inr (.inl ⟨⟨by rw [y2]; exact k1, ?_, ?_⟩, by rw [y2]; linarith, by rw [y2]; exact k5.imp id (And.imp id clear)⟩))
      · rw [o1]; exact mix_ge g0 g1 k2 (k2.trans k3)
      · rw [o1]; exact mix_le g0 g1 k3 le_rfl
    · refine .inr (.inr (.inr (.inl ⟨?_, k2⟩)))
      rw [y1]; exact (mix_le g0 g1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt k1 k2)
    · exact .inr (.inr (.inr (.inr ⟨by rw [o1]; exact mix_ge g0 g1 k1 k2, k2⟩)))
  -- a look
  obtain ⟨m1, m2⟩ := D'.bad_mono hl hB
  unfold CallLastLane
  rw [e1]
  by_cases o : 0 ≤ offs b (plc r α c t l).1
  · exact .inr (.inr (.inr (.inr ⟨o, (le_min (by norm_num) o).trans m1⟩)))
  push Not at o
  have deep : (plc r α c t l).2 < Ξ - 1 / 3 → (plc r α c t l).2 < Ξ - 1 / 3 ∧ (tgt r α c (t + 1) l).2 < Ξ - 1 / 3 := fun h => ⟨h, m2.trans_lt h⟩
  have hg := D.inner t mg.1
  rcases callLast_look D.n5 (D.lead t) D.b0 hT hB.1 (Op.no_wait ht) hB.2 (by linarith) with ⟨⟨d1, d2⟩, d3⟩ | ⟨⟨d1, d2⟩, ⟨k, hk, d3⟩ | d3⟩
  · -- straight down
    have d3 := d3 g hg
    rcases L with ⟨-, k2⟩ | ⟨C, ⟨k1, -⟩, k3, -⟩ | ⟨-, k4, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩
    · have k : plc r α c t l = z₀ := e0.symm.trans k2
      have S := S.resolve_left fun h => by rw [k] at d3; linarith
      exact .inr (.inl ⟨clear S, ⟨by rw [k], by rw [d1, k]⟩, by rw [k], by rw [← k]; exact d2⟩)
    · exact .inr (.inl ⟨clear C, ⟨k1, by rw [d1]; exact k1⟩, k3, d2.trans k3⟩)
    · linarith
    · exact .inr (.inr (.inr (.inl (deep k1))))
    · linarith
  · -- sideways, over `g`
    have kg : k = g := by
      by_contra h
      rw [A k (D.inner 0 hk) h] at d3
      linarith
    rw [kg] at d3
    rcases L with ⟨-, k2⟩ | ⟨C, ⟨k1, -⟩, k3, -⟩ | ⟨⟨-, k2, -⟩, -, k5⟩ | ⟨k1, -⟩ | ⟨k1, -⟩
    · have k : plc r α c t l = z₀ := e0.symm.trans k2
      exact .inr (.inr (.inl ⟨⟨d1, by rw [k], d2⟩, d3, .inl (by rw [k])⟩))
    · exact .inr (.inr (.inl ⟨⟨d1, k1.ge, d2⟩, d3, k3.eq_or_lt.imp id fun h => ⟨h, clear C⟩⟩))
    · exact .inr (.inr (.inl ⟨⟨d1, k2, d2⟩, d3, k5.imp id (And.imp id clear)⟩))
    · exact .inr (.inr (.inr (.inl (deep k1))))
    · linarith
  · -- sideways, far under all followers
    have d3 := d3 g hg
    exact .inr (.inr (.inr (.inl (deep (by linarith [W.wait.2.1.2])))))

/-- **Such a state ends the start in time**, whatever the other leader does. -/
theorem CallLastPath.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g s) (A : CallLastTop r α c Ξ g s) (L : CallLastPath r α c b Ξ l g z₀ s)
    (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := Op.duo
  have run : ∀ t, s ≤ t → t ≤ T → CallRestWait r α c b Ξ g t ∧ CallLastTop r α c Ξ g t ∧ CallLastPath r α c b Ξ l g z₀ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨W, A, L⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have keep : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i := fun hi => callLast_foll Op (by omega) C h1 (h3.shut D n8 C h1 h2) hi
      obtain ⟨h4, h5⟩ := h1.next D keep
      exact ⟨h4, fun f hf fg => by rw [h5 f hf fg]; exact h2 f hf fg, h3.next Op (by omega) n8 C h1 h2 keep⟩
  refine callLast_dark Op hH hN hJ C (fun t h1 h2 => ⟨(run t h1 h2).1, (run t h1 h2).2.2.shut D n8 C (run t h1 h2).1 (run t h1 h2).2.1⟩) (fun t h1 h2 f hf fg => ?_)
    (.inl ⟨by linarith [L.1.1], by linarith [L.1.2]⟩) hE
  obtain ⟨W, A, L⟩ := run t h1 h2.le
  exact (W.next D fun hi => callLast_foll Op h2.le C W (L.shut D n8 C W A) hi).2 f hf fg

/-- **The leader `l'` has left the top and is under its home line for ever**, on its base column or outside; and a follower other than `g` is at `Ξ`. -/
def CallLastUnder (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' g : Fin w.1.n) (t : ℕ) : Prop :=
  (UnderLine b' Ξ (plc r α c t l') ∧ UnderLine b' Ξ (tgt r α c t l')) ∧ ∃ z, z ≠ g ∧ Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c t z).2 = Ξ

theorem CallLastUnder.shut (D : Duo r α c e b b' l l') (M : CallLastUnder r α c b' Ξ l' g t) : CallLastShut r α c b Ξ e l g t := by
  obtain ⟨⟨u1, -⟩, z, zg, hz, zΞ⟩ := M
  exact ⟨fun tm cc V X hc _ => callLast_under tm D.even (D.lead' t) u1 ⟨z, (D.inner t hz).foll, zΞ⟩ hc,
    fun tm cc V X hc hS => (callLast_under tm D.even (D.lead' t) u1 ⟨z, (D.inner t hz).foll, zΞ⟩ hc hS).elim, z, zg, hz, zΞ⟩

/-- **Such a state ends the start in time**, whatever the leader `l` of `g` does: also if it goes to the signal point for `g`. -/
theorem CallLastUnder.ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g s) (M : CallLastUnder r α c b' Ξ l' g s)
    (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := Op.duo
  have run : ∀ t, s ≤ t → t ≤ T → CallRestWait r α c b Ξ g t ∧ CallLastUnder r α c b' Ξ l' g t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨W, M⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h4, h5⟩ := h1.next D fun hi => callLast_foll Op (by omega) C h1 (h2.shut D) hi
      have hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := ⟨h1.no_home D C, callLast_bad D C h1 (h2.shut D) (D.lead' t)⟩
      obtain ⟨⟨u1, u2⟩, z, zg, hz, zΞ⟩ := h2
      refine ⟨h4, ?_, z, zg, hz, by rw [h5 z hz zg]; exact zΞ⟩
      rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · refine ⟨?_, by rw [e2]; exact u2⟩
        rcases g0.eq_or_lt with rfl | g0
        · rw [e1, show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]; exact u1
        · rw [e1]; exact .mix D.b0' u1.weak u2 g0 g1
      · have h := D.bad_mono hl hB
        exact ⟨by rw [e1]; exact u1, u1.sink h.1 h.2⟩
  have hi : ∀ {p : ℝ × ℝ}, UnderLine b' Ξ p → p.2 ≤ Ξ + 1 / 10 := fun {p} h => by linarith [h.2, min_le_right (offs b' p.1) (2 / 5)]
  exact callLast_dark Op hH hN hJ C (fun t h1 h2 => ⟨(run t h1 h2).1, (run t h1 h2).2.shut D⟩)
    (fun t h1 h2 f hf fg => ((run t h1 h2.le).1.next D fun hi => callLast_foll Op h2.le C (run t h1 h2.le).1 ((run t h1 h2.le).2.shut D) hi).2 f hf fg) (.inr ⟨hi M.1.1, hi M.1.2⟩) hE

/-! ## 5. The departures that are over -/

/-- **A leader inside whose target is not the signal point for `g`**, a condition on the state at `v`; `g` has left downwards, `l` leads its half.  All other followers rest at `Ξ`; `l` is not in `O`; and
(far) a follower of the half is nearer than `g`; or (off) `g` is already more than `3/4` under the target of `l`; or a leader that breaks from its target stops on no signal point for `g`. -/
def CallLastAlone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (g : Fin w.1.n) : Prop :=
  (∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ (plc r α c v f).2 = Ξ) ∧ (l ∉ O ∧ tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g) ∧
    ((∃ k, Mate r α c b k ∧ |(plc r α c 0 k).1 - b| < |(plc r α c 0 g).1 - b|) ∨ (plc r α c v g).2 + 3 / 4 < (tgt r α c v l).2 ∨ CallLastClear r α c b Ξ g (tgt r α c v l) v)

/-- **A leader `p` that has gone outwards for ever**, a condition on the state at `v`: it is in `O`, with its target strictly outside its base column, and the followers cannot come to one height under `Ξ`.  Nothing else is asked, in any case of the residual. -/
def CallLastGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  p ∈ O ∧ (0 < offs β (plc r α c v p).1 ∧ 0 < offs β (tgt r α c v p).1) ∧ CallRestUneven (plc r α c v) (tgt r α c v) Ξ

/-- **Place and target of such a leader** are in the disc of the signals, on no signal point for `g`. -/
theorem callLast_in (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (hg : g ∈ O) (mg : Mate r α c b g) (hl : l ∉ O)
    (aim : tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g) :
    (PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (plc r α c v l) ∧ PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (tgt r α c v l)) ∧
      ((plc r α c v l).2 ≤ Ξ ∧ (tgt r α c v l).2 ≤ Ξ) ∧ Ξ - 1 / 3 ≤ (plc r α c v l).2 ∧ offs b (plc r α c v l).1 ≤ 0 := by
  obtain ⟨f, s, s', mf, ⟨⟨s0, s1⟩, s0', s1'⟩, e1, e2, back, -⟩ := (V.symm D).ray D.symm hl
  have eS : signalFor w.1.col (plc r α c v) b Ξ f = AfterCallPoint r α c b Ξ f := by unfold AfterCallPoint signalFor; rw [D.column v mf.1]
  rw [eS] at e1 e2
  have pt := afterCall_point (Ξ := Ξ) D mf
  have y : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → (onWay b Ξ (AfterCallPoint r α c b Ξ f) s).2 ≤ Ξ ∧ Ξ - 1 / 3 ≤ (onWay b Ξ (AfterCallPoint r α c b Ξ f) s).2 := fun {s} s0 s1 => by
    constructor
    · show Ξ + s * (_ - Ξ) ≤ Ξ; nlinarith [pt.2.1]
    · show _ ≤ Ξ + s * (_ - Ξ); nlinarith [pt.2.1, pt.2.2.1]
  have dist : ∀ s, (offs b (onWay b Ξ (AfterCallPoint r α c b Ξ f) s).1) ^ 2 + (Ξ - (onWay b Ξ (AfterCallPoint r α c b Ξ f) s).2) ^ 2 = s ^ 2 / 9 := fun s =>
    afterCall_dist (Ξ := Ξ) (s := s) D.n5 D.even (D.lead 0).1 (parted_on_col D mf.1) mf.2 mf.1.foll (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) _)
  -- a signal point for `g` on this ray is the end of the ray, and `f` is `g`
  have key : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ q, 1 ≤ q → q ≤ (palette w.1.col).card → onWay b Ξ (AfterCallPoint r α c b Ξ f) s = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q → s = 1 ∧ f = g :=
    fun {s} s0 s1 q h1 h2 h3 => by
    have k1 := dist s
    have k2 := (sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll h1 h2).2.2.2
    rw [h3, k2] at k1
    have es : s = 1 := by nlinarith
    refine ⟨es, ?_⟩
    rw [es, onWay_one] at h3
    have k3 := (one_signal (x := plc r α c 0) (D.lead 0).1 (parted_on_col D mf.1) (parted_on_col D mg.1) mf.2 mg.2 mf.1.foll mg.1.foll (rk_pos (mem_palette w.1.col f)) (rk_le _ _) h1 h2 h3).2
    have sf := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mf.1
    have sg := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mg.1
    exact V.row.1.foll_inj (by rw [sf.1]; exact (D.inner v mf.1).foll) (by rw [sg.1]; exact (D.inner v mg.1).foll) (by rw [sf.1, sg.1, D.column v mf.1, D.column v mg.1, k3])
  have no : ¬ (s' = 1 ∧ f = g) := fun ⟨h1, h2⟩ => aim (by rw [e2, h1, onWay_one, h2]; unfold AfterCallPoint signalFor; rw [D.column v mg.1])
  have no' : ¬ (s = 1 ∧ f = g) := fun ⟨h1, h2⟩ => by
    rcases s1'.lt_or_eq with h3 | h3
    · exact back (by rw [h1]; exact h3) (by rw [h2]; exact hg)
    · exact no ⟨h3, h2⟩
  have inn : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ¬ (s = 1 ∧ f = g) → PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (onWay b Ξ (AfterCallPoint r α c b Ξ f) s) := fun {s} s0 s1 h => by
    refine ⟨?_, fun q h1 h2 h3 => h (key s0 s1 q h1 h2 h3)⟩
    rw [dist s]; nlinarith
  rw [e1, e2]
  exact ⟨⟨inn s0 s1 no', inn s0' s1' no⟩, ⟨(y s0 s1).1, (y s0' s1').1⟩, (y s0 s1).2, by rw [parted_offs_ray D.b0]; exact mul_nonpos_of_nonneg_of_nonpos s0 pt.1.le⟩

/-- **From such a departure to the states of this file.** -/
theorem CallLastAlone.path (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : CallLastAlone r α c b Ξ l O v g) :
    CallRestWait r α c b Ξ g v ∧ CallLastTop r α c Ξ g v ∧ CallLastPath r α c b Ξ l g (tgt r α c v l) v := by
  have fall := callRest_fall D V dn
  obtain ⟨hg, ⟨mg, hi, hi'⟩, pl, lt⟩ := dn
  obtain ⟨rest, ⟨hl, aim⟩, h⟩ := A
  obtain ⟨⟨i1, i2⟩, hh, -⟩ := callLast_in D V hg mg hl aim
  exact ⟨⟨fun f hf fg => ⟨(rest f hf fg).1, .inl (rest f hf fg).2⟩, mg, ⟨hi, pl⟩, hi', fall⟩, fun f hf fg => (rest f hf fg).2, hh, h.imp id fun h => ⟨i2, h, .inl ⟨i1, rfl⟩⟩⟩

/-- **These departures are over in time.** -/
theorem CallLastAlone.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallLastAlone r α c b Ξ l O v g) (hE : r.EpochsBetween (restEpochs J N) v T) : False := by
  obtain ⟨W, A', L⟩ := A.path Op.duo V dn
  exact L.ends Op n8 hH hN hJ C W A' (epochs_fewer hE (by unfold restEpochs; omega))

/-- **Such a departure is not over already.** -/
theorem CallLastAlone.not_over (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallLastAlone r α c b Ξ l O v g) : ¬ Over r α c v := by
  obtain ⟨W, A', L⟩ := A.path D V dn
  exact callLast_not_over D C W (L.shut D n8 C W A') (callLast_in D V dn.1 dn.2.1.1 A.2.1.1 A.2.1.2).2.2.2

/-- **A leader `l'` of the set `O` that is not on top any more** is under its home line, with its target. -/
theorem callLast_left (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (hl' : l' ∈ O) (off : plc r α c v l' ≠ (b', Ξ)) :
    UnderLine b' Ξ (plc r α c v l') ∧ UnderLine b' Ξ (tgt r α c v l') := by
  have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  have under := V.lead.2 hl'
  obtain ⟨-, γ, c0, c1, h⟩ := V.way l' hl'
  have ht : PartedTop r α c b b' Ξ l l' v l' = (b', Ξ) := by unfold PartedTop; rw [ite_eq_right ne.symm, ite_eq_left rfl]
  rw [ht] at h
  have c0 : 0 < γ := c0.lt_of_ne fun h' => off (by rw [h, ← h']; unfold partWay; simp)
  refine ⟨?_, under⟩
  rw [h]
  refine .mix D.b0' ?_ under c0 c1
  show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
  rw [SevenOver.offs_self]; norm_num

/-- **The other leader has left the top**, a condition on the state at `v`; `g` has left downwards, `l'` leads the other half.  All other followers rest, at `Ξ` or on their rows, one of them at `Ξ`; `l'` is in `O` and not at `(b', Ξ)`: it is
under it on its base column, or outside.  **Nothing is asked of the leader `l` of `g`**: this is a part of 3a, 3b and 3c. -/
def CallLastFallen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (g : Fin w.1.n) : Prop :=
  (∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f)) ∧
    (∃ z, z ≠ g ∧ Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ) ∧ l' ∈ O ∧ plc r α c v l' ≠ (b', Ξ)

theorem CallLastFallen.under (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : CallLastFallen r α c b' Ξ l' O v g) :
    CallRestWait r α c b Ξ g v ∧ CallLastUnder r α c b' Ξ l' g v := by
  have fall := callRest_fall D V dn
  obtain ⟨-, ⟨mg, hi, hi'⟩, pl, -⟩ := dn
  exact ⟨⟨A.1, mg, ⟨hi, pl⟩, hi', fall⟩, callLast_left D V A.2.2.1 A.2.2.2, A.2.1⟩

/-- **These departures are over in time.** -/
theorem CallLastFallen.ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallLastFallen r α c b' Ξ l' O v g) (hE : r.EpochsBetween (restEpochs J N) v T) : False := by
  obtain ⟨W, M⟩ := A.under Op.duo V dn
  exact M.ends Op hH hN hJ C W (epochs_fewer hE (by unfold restEpochs; omega))

/-- **Such a departure is not over already**, while `l` is not strictly outside. -/
theorem CallLastFallen.not_over (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallLastFallen r α c b' Ξ l' O v g) (ins : offs b (plc r α c v l).1 ≤ 0) : ¬ Over r α c v := by
  obtain ⟨W, M⟩ := A.under D V dn
  exact callLast_not_over D C W (M.shut D) ins

/-- **A leader that has gone outwards ends the start in time**, in every case of the residual. -/
theorem CallLastGone.ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (V : PartedOff r α c b b' H Ξ a e l l' O v) (M : CallLastGone r α c b' Ξ l' O v) (hE : r.EpochsBetween (restEpochs J N) v T) : False := by
  have D := Op.duo
  obtain ⟨hl', out, un⟩ := M
  exact CallRestOut.ends Op hH hN hJ ⟨callLast_left D V hl' fun h => by have h1 := out.1; rw [h, SevenOver.offs_self] at h1; exact lt_irrefl _ h1, out, un⟩ hE

/-! ## 6. The smaller residual -/

/-- **`CallLastAlone` and `CallLastFallen` hold for no follower that has left downwards, and `CallLastGone` for no leader**: a condition on the state at `v`. -/
def CallLastFree (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  ∀ β p, PartedCallsLead b b' l l' β p → ((∀ g, PartedCallsDown r α c Ξ β O v g → ¬ CallLastAlone r α c β Ξ p O v g) ∧ ¬ CallLastGone r α c β Ξ p O v) ∧
    ∀ β' p' g, PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → ¬ CallLastFallen r α c β' Ξ p' O v g

/-- **In a start that stays open `CallLastFree` holds at every departure**, girt team or not. -/
theorem callLast_free (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (restEpochs J N) v T) :
    CallLastFree r α c b b' Ξ l l' O v := by
  rintro β p (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · refine ⟨⟨fun g dn A => A.ends Op n8 hH hN hJ C V dn hE, fun M => M.ends Op.symm hH.symm hN hJ (V.symm Op.duo) hE⟩, ?_⟩
    rintro β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
    · exact ne rfl
    · exact A.ends Op hH hN hJ C V dn hE
  · refine ⟨⟨fun g dn A => A.ends Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn hE, fun M => M.ends Op hH hN hJ V hE⟩, ?_⟩
    rintro β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
    · exact A.ends Op.symm hH.symm hN hJ C.symm (V.symm Op.duo) dn hE
    · exact ne rfl

/-- **What is left of the cases 3b and 3c when all other followers are at rest at `Ξ` or on their rows** and `l` is not in `O`: they all rest at `Ξ`; `g` is the nearest follower of its half; `l` goes to a point `z` strictly between the ends of the ray to the
signal point for `g`; `g` is at most `3/4` under `z`; and a signal point for `g` of a rank **larger than its own** is under `z`, exactly on the column of `z`, or farther out and more than `3/4` over the target of `g`. -/
theorem callLast_read (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f))
    (hl : l ∉ O) (aim : tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g) (h : ¬ CallRestAlone r α c b b' Ξ l l' O v g) (h' : ¬ CallLastAlone r α c b Ξ l O v g) :
    (∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → (plc r α c v f).2 = Ξ) ∧ (∀ k, Mate r α c b k → |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 k).1 - b|) ∧
      (∃ s, (0 < s ∧ s < 1) ∧ tgt r α c v l = onWay b Ξ (AfterCallPoint r α c b Ξ g) s) ∧ (tgt r α c v l).2 ≤ (plc r α c v g).2 + 3 / 4 ∧
      ∃ q, (rk (palette w.1.col) (w.1.col g) < q ∧ q ≤ (palette w.1.col).card) ∧ (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).2 < (tgt r α c v l).2 ∧
        (offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1 = offs b (tgt r α c v l).1 ∨
          offs b (tgt r α c v l).1 < offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1 ∧ (tgt r α c v g).2 + 3 / 4 < (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).2) := by
  have mg := dn.2.1.1
  have all : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → (plc r α c v f).2 = Ξ := fun f hf fg => (rest f hf fg).2.resolve_right fun k => h (.inl ⟨rest, ⟨hl, aim⟩, .inl ⟨f, hf, by
    have h1 := row_below (col := w.1.col) Ξ (w.1.col f) (mem_palette _ _)
    have h2 : rowOf w.1.col Ξ f = row Ξ (rk (palette w.1.col) (w.1.col f)) := rfl
    rw [(rest f hf fg).1]; exact ⟨by linarith, by linarith⟩⟩⟩)
  have no : ¬ ((∃ k, Mate r α c b k ∧ |(plc r α c 0 k).1 - b| < |(plc r α c 0 g).1 - b|) ∨ (plc r α c v g).2 + 3 / 4 < (tgt r α c v l).2 ∨ CallLastClear r α c b Ξ g (tgt r α c v l) v) :=
    fun k => h' ⟨fun f hf fg => ⟨(rest f hf fg).1, all f hf fg⟩, ⟨hl, aim⟩, k⟩
  push Not at no
  obtain ⟨near, high, no⟩ := no
  unfold CallLastClear CallLastOff at no
  push Not at no
  obtain ⟨q, q1, q2, q3, q4⟩ := no
  have sq := sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll q1 q2
  have q5 : offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1 = offs b (tgt r α c v l).1 ∨
      offs b (tgt r α c v l).1 < offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1 ∧ (tgt r α c v g).2 + 3 / 4 < (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).2 := by
    by_cases k : offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1 = offs b (tgt r α c v l).1
    · exact .inl k
    · exact .inr (q4 k)
  have q6 : offs b (tgt r α c v l).1 ≤ offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q).1 := q5.elim (fun k => k.ge) fun k => k.1.le
  -- the ray is the one of `g`
  obtain ⟨f, s, s', mf, ⟨-, s0', s1'⟩, -, e2, -, far⟩ := (V.symm D).ray D.symm hl
  have eS : signalFor w.1.col (plc r α c v) b Ξ f = AfterCallPoint r α c b Ξ f := by unfold AfterCallPoint signalFor; rw [D.column v mf.1]
  rw [eS] at e2
  have e3 : offs b (tgt r α c v l).1 = s' * offs b (AfterCallPoint r α c b Ξ f).1 := by rw [e2, parted_offs_ray D.b0]
  have pos : 0 < s' := s0'.lt_of_ne fun k => by rw [e3, ← k] at q6; linarith [sq.1]
  have fg : f = g := by
    have k := parted_col_of_dist D.even (D.lead 0).1 (parted_on_col D mf.1) (parted_on_col D mg.1) (le_antisymm (far (.inr pos) g dn.1 mg) (near f mf))
    have sf := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mf.1
    have sg := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mg.1
    exact V.row.1.foll_inj (by rw [sf.1]; exact (D.inner v mf.1).foll) (by rw [sg.1]; exact (D.inner v mg.1).foll) (by rw [sf.1, sg.1, D.column v mf.1, D.column v mg.1, k])
  subst fg
  have lt : s' < 1 := s1'.lt_of_ne fun k => aim (by rw [e2, k, onWay_one, eS])
  refine ⟨all, near, ⟨s', ⟨pos, lt⟩, e2⟩, high, q, ⟨?_, q2⟩, q3, q5⟩
  by_contra k
  push Not at k
  have k1 : offs b (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 f).1 q).1 ≤ offs b (AfterCallPoint r α c b Ξ f).1 :=
    callLast_order D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll q1 k (rk_le _ _)
  have k2 := (afterCall_point (Ξ := Ξ) D mf).1
  rw [e3] at q6
  nlinarith

/-- **What is left when the other leader is in `O`**, and all other followers rest at `Ξ` or on their rows, one of them at `Ξ`: `l'` is still on top.  In 3a, 3b and 3c. -/
theorem callLast_read_top (rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f))
    (at_ : ∃ z, z ≠ g ∧ Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ) (hl' : l' ∈ O) (h : ¬ CallLastFallen r α c b' Ξ l' O v g) : plc r α c v l' = (b', Ξ) :=
  not_not.1 fun k => h ⟨rest, at_, hl', k⟩

/-- **So a waiting follower of the last colour is over in this case**: no rank is larger than its own. -/
theorem callLast_last (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f))
    (hl : l ∉ O) (aim : tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g) (top : (palette w.1.col).card ≤ rk (palette w.1.col) (w.1.col g)) :
    CallRestAlone r α c b b' Ξ l l' O v g ∨ CallLastAlone r α c b Ξ l O v g := by
  by_contra h
  push Not at h
  obtain ⟨-, -, -, -, q, ⟨h1, h2⟩, -⟩ := callLast_read D V dn rest hl aim h.1 h.2
  omega

/-- **The residual**: `CallRestLeft` of task 7942, with `CallLastFree` at the departure. -/
def CallLastLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v

/-- **Containment**: the new residual implies the one of task 7942. -/
theorem CallLastLeft.old (h : CallLastLeft r α c b b' H Ξ a e l l' s t T) : CallRestLeft r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls and `CallLastLeft` holds. -/
theorem callLast_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallLastLeft r α c b b' H Ξ a e l l' s t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have Op : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_loose D n8 hF hH hN hJ C S F hk hE).resolve_left hO
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨u', E, hu⟩ := epochs_earlier h2.le hE₀
  have hu : u' ≤ u := hu
  have top := V.move.call.early.top
  obtain ⟨f, hf, of⟩ := V.move.old
  obtain ⟨q, qu, W⟩ := LooseOff.of D C top ⟨f, of⟩ E
  obtain ⟨hl, hl'⟩ := lead_of_loose D V
  have W' := PartedOff.of D C F' top W ⟨f, hf, of⟩ hl hl'
  have hE₂ : r.EpochsBetween (2 + restEpochs J N) q T :=
    epochs_earlier (qu.trans hu) (epochs_fewer hE (by unfold SevenLastManyEightAligned.lateEpochs darkEpochs; omega))
  have hE₃ : r.EpochsBetween (1 + restEpochs J N) q T := epochs_fewer hE₂ (by omega)
  have hE₄ : r.EpochsBetween (restEpochs J N) q T := epochs_fewer hE₃ (by omega)
  have P := parted_state_of_off Op hH hN hJ C W' hE₄
  refine .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V.move, u', q, _, E, ⟨W.after, qu⟩, P, W', ⟨callRay_free Op n8 hH hN hJ C W' hE₃, ?_⟩, callRest_free Op n8 hH hN hJ C W' hE₂, callLast_free Op n8 hH hN hJ C W' hE₄⟩
  by_cases girt : ∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a q
  · exact .inl girt
  push Not at girt
  obtain ⟨θ, hθ, G⟩ := girt
  exact (partedCalls_rest Op hH hN hJ C P W' h3.2 hE₄).imp id (Or.imp id (Or.imp (fun ⟨β, p, g, k1, k2, k3⟩ => ⟨β, p, g, k1, ⟨k2, callRay_single Op hH hN hJ C W' h3.2 hθ G k1 k2.1.2.1 k2.2.1 hE₄⟩, k3⟩) id))

/-- **The join, from a rest**, `n ≥ 8`: as `callRest_over_or_never`, with `CallLastLeft` in place of `CallRestLeft`. -/
theorem callLast_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallLastLeft r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callRest_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callLast_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallLast
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
