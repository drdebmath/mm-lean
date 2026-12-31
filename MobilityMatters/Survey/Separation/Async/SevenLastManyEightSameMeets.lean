module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightHomeSame

/-!
# Even teams, eight robots, C1 with three or more colours: in the first case of `HomeState` the colour `a` is the last one

Hub task 8008, after 7985 (`SevenLastManyEightHomeSame.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); never the printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result for item (1): the first case with both leaders of the colour `a` of `g` is over in time, unless `a` is the last colour
and the followers can come to one height at or under the row of `a` (`SameLast`, a condition on one state).  The states with `SameLast` stay OPEN.  For item (2) only a condition on the ranks is proved; items (2) and (3) stay OPEN.**

`HomeState` is the state at C1 in the class `HomeLed`: each half has a follower of the colour of its own leader, all leaders are on their base columns, and at the last step `t` the follower `g` is called and reads the colour `a` and the level `X`.
In its first case `a` is the colour of `g`, `g` is on its row, one follower `f` of the other half, of the colour of the leader of this half, rests, and all others are on the way down.  `κ` is the number of colours, `Y` the row of `a` for `X`.

## What `HomeState.olds` forces, and what the floor forces

`HomeState.olds` only says that a pending target is under its place.  The residual also contains `Floors` of task 7909, and in the first case this holds for **every** pending follower: its target is at least `X - κ - 17/12`.  Task 7985 did not use this.

## The condition

**`SameLast`** at `t`: `a` is the last colour, and there are `v ≤ 0`, `Z = Y + v`, and a follower `x`, such that
1. `v = 0` if the closest follower of the colour `a` to the other leader (`h`) is not at rest;
2. every other follower but `g`, `h`, `x` can come to the one height `Z` on the way to its target;
3. `x` can do so too, or it has another colour than `a` and its target is from `Z - 1/2` to `Y + 1/4`;
4. every pending target is at least `Y - 11/12`.

**`sameLast_first`**: every even `n ≥ 8`, the first case with `Floors`, leaders of one colour, an open run with `firstEpochs` epochs after `t`: `SameLast` holds at `t`.  **`sameLast_over`**: so if some robot has a colour of higher rank than `a`, the start is over in time.

*Proof.*
1. *The exception has a lower rank* (`sameMeets_ranks`).  In task 7985 all followers but `g`, `h` and one `x` stay on the way that they have at `t`, and `x` has another colour than `a`.  A follower leaves its way only if it reads `a`, not its own colour.  Then it is within `1/4` of the row of `a` and at least `3/4` under its
   own row for the level it reads; so its rank is lower than the one of `a` (`Ranks`, kept by every event).  This gives `SameRank`, which is `SameMeets` with this sharper exception (`sameMeets_first`).
2. *The last colour* (`sameLast_of`).  By `SameRank` a follower `q ≠ x` of rank `ρ` comes to `Z`, and then `ρ` is at most the rank of `a`, or to its row under `Z`, at the height `X - rk a - ρ - 1 + v`.  If `rk a + ρ > κ`, this row is under the floor.  Suppose that `a` is not the last colour.  The leaders and `f` have the colour `a`, so a follower
   `q ≠ g` of rank `κ` has the last colour.  It is not the exception, by 1; it does not come to `Z`; and `rk a + κ > κ`.  So there is no such `q`.
3. *One height.*  Now `rk a = κ`, and the same count says that nobody comes to a row under `Z`.  The floor is `Y - 11/12`.

With three colours or more, what is left has the colours of `Cast` of task 7828 (`SameLast.cast`).  `Sinks` of that task is not proved: the targets need not be at one height.

## The second case

**`sameMeets_second`**: if `NextState` and `Floors` hold and `q ≠ g` is a follower of higher rank than `a`, then `q` is pending, and if `Floors` speaks of `q`, then `rk a + rk q ≤ κ`.  **`sameMeets_second_last`**: if `a` is not the last colour, a follower `q ≠ g` of the last colour is in the half of `g`, and no follower but `g` is nearer to the
base than both `q` and `g`: this is the exception of `Floors`.  Both are consequences of the old residual, for one state; they take nothing out of it.

## The new residual

`SameMeetsLeft` is `HomeSameLeft` of task 7985 with `SameLast` for `SameMeets` in the first case.  `SameMeetsLeft.old` proves the containment.  What is taken out are the states of the first case without `SameLast`, among them all in which `a` is not the last colour; the start is proved to be over *after* such a state, at most `firstEpochs` epochs
later.  That a run reaches such a state is not proved here.  The second case is as in `HomeSameLeft`.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.  *Low* is `hH : Low` (`H` bounds the heights of the leaders over the robots at time `0`).
*Sizes* are `hN : H + 1 + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 1 + 8κ + 10 ≤ Jδ/α`.  *Team* is `Team` at `t`.  *Home* is `home`: the leaders and their targets are on the base columns at `t`.  *Call* is `call`: `g` is called at `t`.  *State* is `S : HomeState`, *Floor* is `F : Floors`.  *Own* is `ag` (`a` is the colour of `g`), *One* is `one` (the
leaders have one colour).  *Pair* is `P : SamePair`, *Kept*, *Keep*, *Trace*, *Sides* are the states of tasks 7947 and 7985.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_sameMeets`** | Duo, `n = 8`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `W : HomeLed`, `homeSameEpochs` epochs from `s` | PROVED here, over time: over, or `LeaderLeft`, or `SameMeetsLeft`; the last two are OPEN |
| **`sameLast_first`** | Open, `n ≥ 8`, Low, Sizes, Home, Call, State, Floor, Own, One, `firstEpochs` epochs from `t` | PROVED here: `SameLast` at `t` |
| **`sameLast_over`** | the same, and `lt` (a robot `i` has a colour of higher rank than `a`) | PROVED here: impossible |
| **`SameMeetsLeft.old`** | the new residual | PROVED here: `HomeSameLeft` |
| `sameMeets_of_same`, `sameMeets_of_first` | Duo, `n ≥ 8`, `hF`, Low, Sizes, `h` (`HomeSameLeft`, or `HomeFirstLeft`, up to `T'`), `firstEpochs` epochs from `T'` | PROVED here: over, or `SameMeetsLeft` |
| `sameMeets_first` | Open, `n ≥ 8`, Low, Sizes, Home, Call, State, Own, One, `firstEpochs` epochs from `t` | PROVED here: `SameRank` at `t` |
| `sameLast_of` | Duo, State, Floor, Own, One, `M : SameRank` | PROVED here, one state: `SameLast` |
| `SameLast.old`, `SameRank.old` | `SameLast`; `SameRank` | PROVED here, one state: `SameMeets` |
| `SameLast.cast` | `M : SameLast`, Duo, `tm : Team` at `0`, `W : HomeLed`, `cl`, `cl'` (both leaders have the colour `a`), `c3` (three colours or more) | PROVED here: `Cast` |
| `sameMeets_second` | Duo, State, Floor, `N : NextState`, `ne` (`a` is not the colour of `g`), `qg`, `hq` (a follower `q ≠ g`), `lt` (`q` has a higher rank than `a`) | PROVED here, one state |
| `sameMeets_second_last` | Duo, State, Floor, `N`, `ne`, `ma` (`a` is a colour of the team), `qg`, `hq`, `lt` (`a` is not the last colour), `top` (`q` has the last colour) | PROVED here, one state |
| `sameMeets_ends` | Pair, Open, `n ≥ 8`, Low, Sizes, Own, `hr` (if `o = none`, `h` rests at `t`), `tm₀ : Team`, `home` (`l'` is on its base column at `t`), `no` (`SameRank` fails at `t`), `sink` (no follower but `g` has its target over its place at `t`), `start` (Kept and Sides at `t`, for every `u` at which all rest, `t ≤ u q`), `firstEpochs` epochs | PROVED here: impossible |
| `sameMeets_run` | Pair, Kept and Sides at `t`, `sink`, Open, `n ≥ 8`, `hu` (place and target of `q` are at one height at `u q`), Own, `hr`, Team, `home`, `no` | PROVED here: Kept, Sides and no `Meet` from `t` to `T` |
| `sameMeets_meets` | Pair, Duo, Team, Keep, Trace, `U : Ranks`, `M : Meet` at `τ`, Own, `hr`, `home` | PROVED here: `SameRank` at `t` |
| `sameMeets_ranks` | Pair, `U : Ranks`, `E` (nobody reads, or one follower reads and has a `Reading` and an `Outcome`) | PROVED here, one event: `Ranks` |
| `sameMeets_places` | Duo, State, `qg`, `hq` (a follower `q ≠ g`) | PROVED here, one state |
| `sameMeets_top` | none | PROVED here |
| `Ranks`, `SameRank`, `SameLast`, `LastState`, `SameMeetsLeft` | | DEFINED |
| The first case of `HomeState`, both leaders of the colour of `g`, with `SameLast` (the rest of item 1) | | OPEN |
| `NextState` in the second case without `NextLevel` (item 2) | | OPEN |
| An admitted run that reaches a state taken out by task 7985, or here (item 3) | | OPEN |

`sameMeets_meets`, `sameMeets_run`, `sameMeets_ends` and `sameMeets_first` repeat proofs of task 7985 with `Ranks` added, since `SameMeets` is fixed in the statements there.  No search and no simulation was made for this file; everything is a proof.

## Not covered here

* **The first case of `HomeState` with both leaders of the colour of `g`, if `SameLast` holds** (the rest of item 1): neither that the start is over in time, nor that such a state cannot occur, nor a run that reaches it.  `NextLevel` of task 7931 in the first case is a part of it.
* **`NextState` in the second case** (item 2), unless `NextLevel` holds: nothing is taken out; only the condition on the ranks is new.
* **An admitted run that reaches a state taken out by task 7985 or here** (item 3): none is given.  So it is not proved that the states taken out are reached.
* In `SameLast` nothing is said about the heights of the leaders, and about `h` only that `v = 0` if it is not at rest, and the floor.
* The floor for the exception of `Floors` (task 7909), and the second case with `a` of lower rank than the colour of `g`: neither excluded nor reached.
* `CallRayLeft` and `HomeRayLeft` and their later forms (other tasks).
* `Bunch` is not reached by any theorem here.
* `LeaderLeft`; two or more wearers outside `HomeLed`; colours that are not `Graded`; starts that are not `RestRooted`.
* An admitted run that is never over: none is given and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.  `over_or_sameMeets` is for `n = 8` only; `sameLast_first` is for one state of any even `n ≥ 8`.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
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

namespace SevenLastManyEightSameMeets

open SevenSeenService (mem_half far)
open SevenLastFalls (Views look_read gap_eq rk_close)
open SevenRowGroups (ne_zero)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenOver (HomeX part_snd offs_self)
open SevenLoosePending (team_le)
open SevenSeenInside (seenBy lev final_off final_near)
open SevenHaltSix (Fit)
open SevenLastManyEightLook (Sides lead_view mix_ge mix_le)
open SevenLastManyEightCast (IsFol)
open SevenLastAloneAfter (dark_over darkEpochs)
open SevenLastManyEightTwoWear (HomeLed HomeState same apart in_half)
open SevenLastManyEightHomeNext (homeNext_side HomeNextWith NextState)
open SevenLastManyEightHomeState (Floors)
open SevenLastManyEightHomeFirst
open SevenLastManyEightHomeSame

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β β' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k f h p p' i j q : Fin w.1.n} {a : Fin w.1.m} {s t τ T N J : ℕ} {H X Y L v : ℝ}

/-! ## 1. Who leaves its way has a colour of lower rank than `a` -/

/-- **Who left its way**: every follower but `g` and `h` is still on the way that it had at `t`, or its colour has a lower rank than the one of `g`. -/
def Ranks (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (g h : Fin w.1.n) (t τ : ℕ) : Prop :=
  ∀ q, IsFol r α c q → q ≠ g → q ≠ h → Way r α c X t q τ ∨ rk (palette w.1.col) (w.1.col q) < rk (palette w.1.col) (w.1.col g)

/-- **One event keeps this.**  A reader of another colour leaves its way only if it reads the colour of the leaders; then it is within `1/4` of the row of this colour and `3/4` or more under its own. -/
theorem sameMeets_ranks {o : Option (Fin w.1.n)} {L' : ℝ} (P : SamePair r α c b b' l l' g h) (U : Ranks r α c X g h t τ)
    (E : (L' = L ∧ ∀ q, IsFol r α c q → SevenLastManyEightHomeFirst.Quiet r α c X q τ) ∨ ∃ i a, IsFol r α c i ∧ (Views w.1.col (plc r α c τ) i a (X + L') ∧ Team (plc r α c τ) w.1.col e) ∧ SevenLastManyEightHomeFirst.Reading r α c X g h o L L' i a τ ∧
        (Outcome r α c X g h L' i a τ ∧ (a ≠ w.1.col l → py r α c X i (τ + 1) = px r α c X i τ)) ∧ ∀ q, IsFol r α c q → q ≠ i → SevenLastManyEightHomeFirst.Quiet r α c X q τ) : Ranks r α c X g h t (τ + 1) := by
  intro q h1 h2 h3
  rcases U q h1 h2 h3 with W | lt
  swap
  · exact .inr lt
  rcases E with ⟨-, Q⟩ | ⟨i, a, hi, -, -, ⟨Z, hold⟩, Q⟩
  · exact .inl (way_next (Q q h1) W)
  by_cases qi : q = i
  swap
  · exact .inl (way_next (Q q h1 qi) W)
  subst qi
  obtain ⟨s1, s2⟩ := Z.still
  by_cases ha : a = w.1.col q
  · obtain ⟨h4, h5⟩ := (Z.own ha).2 h2 h3
    exact .inl ⟨by rw [h5, ← h4, ← s1, W.1], by rw [s2]; exact W.2.1, by rw [s2]; exact W.2.2⟩
  by_cases hl : a = w.1.col l
  swap
  · exact .inl ⟨by rw [hold hl, ← s1, W.1], by rw [s2]; exact W.2.1, by rw [s2]; exact W.2.2⟩
  have h4 := (abs_le.1 Z.near.1).1
  have h5 := (Z.foreign ha).1
  rw [s2] at h5
  rw [hl, ← P.hue.1] at h4
  refine .inr ?_
  have h6 : (rk (palette w.1.col) (w.1.col q) : ℝ) < rk (palette w.1.col) (w.1.col g) := by linarith
  exact_mod_cast h6

/-- **`SameMeets` with a sharper exception**: the one follower `x` that need not come to `Z` or to its row under `Z` has a colour of lower rank than `a`, not only another colour. -/
def SameRank (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  ∃ v : ℝ, v ≤ 0 ∧ ∃ x, ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 →
    (SameClose r α c p' a t q → tgt r α c t q ≠ plc r α c t q → v = 0) ∧
    (¬ SameClose r α c p' a t q →
      (∃ y, ((y = row X (rk (palette w.1.col) a) + v ∧ rk (palette w.1.col) (w.1.col q) ≤ rk (palette w.1.col) a) ∨ y = row X (rk (palette w.1.col) a) + v - ((rk (palette w.1.col) (w.1.col q) : ℝ) + 1 / 2)) ∧
        (tgt r α c t q).2 ≤ y ∧ y ≤ (plc r α c t q).2) ∨
      (q = x ∧ rk (palette w.1.col) (w.1.col q) < rk (palette w.1.col) a ∧ row X (rk (palette w.1.col) a) + v - 1 / 2 ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4))

/-- It implies `SameMeets` of task 7985. -/
theorem SameRank.old (h : SameRank r α c p' g a X t) : SameMeets r α c p' g a X t := by
  obtain ⟨v, v0, x, hx⟩ := h
  exact ⟨v, v0, x, fun q qg hq => ⟨(hx q qg hq).1, fun hc => ((hx q qg hq).2 hc).imp id fun h => ⟨h.1, fun e' => by have := h.2.1; rw [e'] at this; exact lt_irrefl _ this, h.2.2⟩⟩⟩

theorem sameMeets_meets {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (P : SamePair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (K : Keep r α c b' l' g h X u o L τ) (A : Trace r α c X g h t L τ) (U : Ranks r α c X g h t τ) (M : Meet r α c τ)
    (ag : a = w.1.col g) (hr : o = none → tgt r α c t h = plc r α c t h) (home : (plc r α c t l').1 = b') : SameRank r α c l' g a X t := by
  subst ag
  obtain ⟨Z, ⟨k, hk, ek⟩, all⟩ := M
  obtain ⟨⟨t1, t2, -⟩, x, hx⟩ := A
  have cg : w.1.col g = w.1.col l' := P.hue.1.trans P.one
  have hg : L - 1 / 4 ≤ px r α c X g τ ∧ px r α c X g τ ≤ L + 1 / 4 := by
    obtain ⟨M, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := K.hang
    exact ⟨by linarith, by linarith⟩
  have rest : ∀ q, IsFol r α c q → q ≠ g → q ≠ h → px r α c X q τ ≤ L := fun q h1 h2 h3 => by
    rcases K.rest q h1 h2 h3 with h4 | h4
    · exact h4.2.1
    · linarith [h4.1]
  have top : ∀ q, IsFol r α c q → px r α c X q τ ≤ L + 1 / 4 := fun q hq => by
    by_cases q1 : q = g
    · rw [q1]; exact hg.2
    by_cases q2 : q = h
    · rw [q2]
      rcases ho : o with _ | f
      · obtain ⟨M, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := K.both ho
        linarith
      · obtain ⟨-, L0, -, h5⟩ := K.alone f ho
        rcases h5 with h5 | h5 | h5
        · linarith [h5.2.1]
        · linarith [h5.1]
        · linarith [h5.1.2]
    · linarith [rest q hq q1 q2]
  have hk1 := top k hk
  have rk1 := rank_pos k
  have rg := rank_pos g
  rw [px_eq] at hk1
  -- `g` is at the height `Z`
  have eg : Z = row X (rk (palette w.1.col) (w.1.col g)) + px r α c X g τ := by
    have h1 := hg.1
    rw [px_eq] at h1 ⊢
    unfold row
    rcases all g P.fol.1 with h2 | h2
    · linarith
    · linarith
  refine ⟨px r α c X g τ, t2, x, fun q qg hq => ⟨fun hc hold => ?_, fun hc => ?_⟩⟩
  · -- the closest one is pending, so `o` is not `none`
    have hq0 : IsFol r α c q := D.inner 0 hq
    have qh : |(plc r α c 0 q).1 - b'| ≤ |(plc r α c 0 h).1 - b'| := by
      have h1 := hc.2 h (D.inner t P.fol.2) (P.hue.2.trans cg.symm)
      rwa [home, D.column t hq0, D.column t P.fol.2] at h1
    rcases ho : o with _ | f
    · have h2 := hr ho
      have h3 : q = h := P.symm.eq D.symm tm hq0 (hc.1.trans cg) (by rw [D.column t hq0, D.column t P.fol.2]; exact qh)
      exact absurd (by rw [h3]; exact h2) hold
    · obtain ⟨⟨ff, -, cf, -⟩, -, ⟨h2, -⟩, -⟩ := K.alone f ho
      have cf' : w.1.col f = w.1.col g := cf.trans cg.symm
      rw [px_eq, cf'] at h2
      have h3 := all f ff
      rw [eg, cf'] at h3
      unfold row at h3
      rcases h3 with h3 | h3 <;> linarith
  · have hq0 : IsFol r α c q := D.inner 0 hq
    have qh : q ≠ h := fun e1 => hc (by
      rw [e1]
      refine ⟨P.hue.2.trans cg.symm, fun k h1 h2 => ?_⟩
      have h3 : IsFol r α c k := D.inner 0 h1
      rw [home, D.column t P.fol.2, D.column t h3]
      exact P.near' k h3 (h2.trans cg))
    have h1 := rest q hq0 qg qh
    have yes : Way r α c X t q τ → ∃ y, ((y = row X (rk (palette w.1.col) (w.1.col g)) + px r α c X g τ ∧ rk (palette w.1.col) (w.1.col q) ≤ rk (palette w.1.col) (w.1.col g)) ∨
        y = row X (rk (palette w.1.col) (w.1.col g)) + px r α c X g τ - ((rk (palette w.1.col) (w.1.col q) : ℝ) + 1 / 2)) ∧ (tgt r α c t q).2 ≤ y ∧ y ≤ (plc r α c t q).2 := fun W => by
      refine ⟨(plc r α c τ q).2, ?_, ?_, ?_⟩
      · rw [← eg]
        rcases all q hq0 with h2 | h2
        · refine .inl ⟨h2, ?_⟩
          by_contra h3
          have h4 : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col q) := by exact_mod_cast not_le.1 h3
          have h5 := hg.1
          rw [px_eq, h2, eg] at h1
          unfold row at h1
          linarith
        · exact .inr h2
      · have h2 := W.2.1
        rw [px_eq, py_eq] at h2; linarith
      · have h2 := W.2.2
        rw [px_eq, px_eq] at h2; linarith
    rcases hx q hq0 qg qh with W | ⟨qx, W1, ⟨W2, W3⟩, -⟩
    · exact .inl (yes W)
    rcases U q hq0 qg qh with W | lt
    · exact .inl (yes W)
    · refine .inr ⟨qx, lt, ?_, ?_⟩
      · rw [py_eq] at W2
        unfold row; linarith [hg.2]
      · rw [py_eq] at W3
        unfold row; linarith
/-- **The state is kept and the followers never meet**, if `SameRank` does not hold at `t`. -/
theorem sameMeets_run {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (P : SamePair r α c b b' l l' g h) (K : Kept r α c b' l' g h X u o t t ∧ Sides r α c b b' l l' t) (sink : ∀ q, IsFol r α c q → q ≠ g → py r α c X q t ≤ px r α c X q t)
    (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : ∀ q, py r α c X q (u q) = px r α c X q (u q)) (ag : a = w.1.col g) (hr : o = none → tgt r α c t h = plc r α c t h) (tm : Team (plc r α c t) w.1.col e)
    (home : (plc r α c t l').1 = b') (no : ¬ SameRank r α c l' g a X t) :
    ∀ τ, t ≤ τ → τ ≤ T → (Kept r α c b' l' g h X u o t τ ∧ Sides r α c b b' l l' τ) ∧ ¬ Meet r α c τ := by
  have D := O.duo
  have calm : ∀ {τ}, Kept r α c b' l' g h X u o t τ → Ranks r α c X g h t τ → ¬ Meet r α c τ := fun ⟨_, K, _, A⟩ U M => no (sameMeets_meets P D tm K A U M ag hr home)
  suffices key : ∀ τ, t ≤ τ → τ ≤ T → (Kept r α c b' l' g h X u o t τ ∧ Sides r α c b b' l l' τ) ∧ Ranks r α c X g h t τ from fun τ h1 h2 => ⟨(key τ h1 h2).1, calm (key τ h1 h2).1.1 (key τ h1 h2).2⟩
  intro τ h1
  induction τ, h1 using Nat.le_induction with
  | base => exact fun _ => ⟨K, fun q h1 h2 _ => .inl ⟨rfl, sink q h1 h2, le_rfl⟩⟩
  | succ τ h1 ih =>
    intro h2
    obtain ⟨⟨⟨L, K, A, B⟩, S⟩, U⟩ := ih (by omega)
    obtain ⟨L', K', A', E⟩ := P.next K A O n8 (by omega) S hu
    exact ⟨⟨⟨L', K', A', P.trace D B E⟩, P.sides (calm ⟨L, K, A, B⟩ U) O n8 (by omega) S⟩, sameMeets_ranks P U E⟩

/-! ## 2. The first case of `HomeState` -/

/-- **From the state `Kept`**, if `SameRank` does not hold at `t`, the start is over in time. -/
theorem sameMeets_ends {o : Option (Fin w.1.n)} (P : SamePair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (ag : a = w.1.col g) (hr : o = none → tgt r α c t h = plc r α c t h) (tm₀ : Team (plc r α c t) w.1.col e) (home : (plc r α c t l').1 = b') (no : ¬ SameRank r α c l' g a X t) (sink : ∀ q, IsFol r α c q → q ≠ g → py r α c X q t ≤ px r α c X q t)
    (start : ∀ u : Fin w.1.n → ℕ, (∀ q, t ≤ u q ∧ py r α c X q (u q) = px r α c X q (u q)) → Kept r α c b' l' g h X u o t t ∧ Sides r α c b b' l l' t)
    (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := O.duo
  have looks : ∀ {s s'}, r.Epoch s s' → ∀ q, ∃ v, s ≤ v ∧ v < s' ∧ py r α c X q v = px r α c X q v := fun E q => by
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E q
    exact ⟨v, v1, v2, by rw [px_eq, py_eq, v3, v4]⟩
  obtain ⟨m, ⟨m', E₁, m1⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨s, ⟨s', E₂, s1⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨T', hD, hE⟩ := epochs_add _ hE
  have m1 : m' ≤ m := m1
  have s1 : s' ≤ s := s1
  have sT := epochs_le hD
  have TT := epochs_le hE
  choose u u1 u2 u3 using looks E₁
  obtain ⟨v, v1, v2, v3⟩ := looks E₂ g
  obtain ⟨v', v1', v2', v3'⟩ := looks E₂ h
  have hu : ∀ q, t ≤ u q ∧ u q ≤ m := fun q => ⟨u1 q, by have := u2 q; omega⟩
  have tm := (hu g).1.trans (hu g).2
  have both := sameMeets_run P (start u fun q => ⟨u1 q, u3 q⟩) sink O n8 u3 ag hr tm₀ home no
  have run : ∀ τ, t ≤ τ → τ ≤ T → Track r α c b b' l l' g h X u o τ := fun τ a1 a2 => Kept.track (both τ a1 a2).1
  have calm : ∀ τ, t ≤ τ → τ ≤ T → ¬ Meet r α c τ := fun τ a1 a2 => (both τ a1 a2).2
  have O' : Opn r α c e b b' l l' T' := ⟨D, O.frame, fun x hx => O.opn x (hx.trans TT)⟩
  obtain ⟨k, y, k1, k2, k3⟩ := SamePair.low (s := s) (T := T') (fun τ a1 a2 => run τ a1 (a2.trans TT)) P O' n8 (fun q => ⟨(hu q).1, (hu q).2.trans (by omega)⟩) (by omega) sT
  have nohome : ∀ τ, s ≤ τ → τ ≤ T' → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ a1 a2 => calm_home (calm τ (by omega) (by omega)) P D
  have see : ∃ T₁, (s ≤ T₁ ∧ T₁ ≤ T') ∧ Snd w.1.col (plc r α c T₁) l := by
    by_contra hno
    push Not at hno
    exact track_dark O'.symm hH.symm hN hJ nohome (fun τ a1 a2 => hno τ ⟨a1, a2⟩) k1 k2 k3 hD
  have see' : ∃ T₂, (s ≤ T₂ ∧ T₂ ≤ T') ∧ Snd w.1.col (plc r α c T₂) l' := by
    by_contra hno
    push Not at hno
    exact track_dark O' hH hN hJ nohome (fun τ a1 a2 => hno τ ⟨a1, a2⟩) k1 k2 k3 hD
  obtain ⟨T₁, ⟨a1, a2⟩, a3⟩ := see
  obtain ⟨T₂, ⟨b1, b2⟩, b3⟩ := see'
  exact SamePair.both (s := max T₁ T₂) run calm P O n8 hH hN hJ hu ⟨⟨v1, by omega⟩, v3⟩ ⟨⟨v1', by omega⟩, v3'⟩ (le_max_left _ _) (le_max_right _ _) (by omega) a3 b3 (epochs_earlier (max_le a2 b2) hE)

/-- **The first case, leaders of one colour: the start is over in time, or `SameRank` holds at `t`.** -/
theorem sameMeets_first (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (S : HomeState r α c b b' l l' g a X t) (ag : a = w.1.col g) (one : w.1.col l = w.1.col l')
    (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) t T) : SameRank r α c l' g a X t := by
  by_contra no
  have D := O.duo
  have tm := team_le D fun β p hp => by rw [(home β p hp).1, offs_self]
  have fo : ∀ {q}, IsFol r α c q → Foll w.1.n (plc r α c t q).1 := fun hq => (D.inner t hq).foll
  have fi : ∀ {q}, Foll w.1.n (plc r α c t q).1 → IsFol r α c q := fun hq => D.inner 0 (SevenLooseHalt.inner_of tm hq)
  obtain ⟨-, yg, -, f, hf, cf, rf, pend⟩ := S.cases.resolve_right fun h => h.1 ag
  have cg : w.1.col g = w.1.col l := ag.symm.trans S.led
  have hg : IsFol r α c g := fi (mem_half.1 S.half).1
  have ff : IsFol r α c f := fi (mem_half.1 hf).1
  -- the closest follower of the colour of `l'` to `b'`
  obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun q => IsFol r α c q ∧ w.1.col q = w.1.col l') (fun q => |(plc r α c 0 q).1 - b'|) ⟨f, by simp [ff, cf]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh hmin
  have oh : Own b' (plc r α c t h).1 := by
    refine own_of_close D tm ff (mem_half.1 hf).2 ?_
    rw [D.column t hh.1, D.column t ff]; exact hmin f ⟨ff, cf⟩
  have P : SamePair r α c b b' l l' g h := by
    refine ⟨one, apart D tm S.half (mem_half.2 ⟨fo hh.1, oh⟩), ⟨hg, hh.1⟩, ⟨cg, hh.2⟩, ⟨by rw [← D.column t hg]; exact (mem_half.1 S.half).2, ?_⟩, fun k hk ck => ?_, fun k hk ck => hmin k ⟨hk, ck⟩⟩
    · rw [← D.column t hh.1]; exact oh
    · by_cases kg : k = g
      · rw [kg]
      · have := S.closest k kg (fo hk) (ck.trans S.led.symm)
        unfold far at this
        rwa [D.column t hg, D.column t hk] at this
  have hg' : h ≠ g := P.apart.symm
  have xg : px r α c X g t = 0 := by unfold px gap; rw [yg, sub_self]
  have rest : ∀ {q}, tgt r α c t q = plc r α c t q → py r α c X q t = px r α c X q t := fun h => by rw [px_eq, py_eq, h]
  -- the places of the others
  have places : ∀ q, IsFol r α c q → q ≠ g → px r α c X q t = 0 ∨ ((-(1 / 4) ≤ px r α c X q t ∧ px r α c X q t < 0) ∧ q = h) := fun q hq qg => by
    unfold px gap
    rcases in_half D (fo hq) with h1 | h1
    · exact .inl (by rw [S.rows q h1 qg, sub_self])
    · rcases S.rows' q h1 with h2 | ⟨h2, h3, h4⟩
      · exact .inl (by rw [h2, sub_self])
      · exact .inr ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, P.symm.eq D.symm tm hq h3 (h4 h hg' (fo hh.1) hh.2)⟩
  have falls : ∀ {u : Fin w.1.n → ℕ}, (∀ q, t ≤ u q ∧ py r α c X q (u q) = px r α c X q (u q)) → ∀ q, IsFol r α c q → q ≠ g → Falls r α c X u 0 q t := fun {u} hu q hq qg => by
    refine ⟨?_, ?_, fun h1 => ?_⟩
    · by_cases h1 : tgt r α c t q = plc r α c t q
      · exact (rest h1).le
      · have := S.olds q qg (fo hq) h1
        rw [px_eq, py_eq]; linarith
    · rcases places q hq qg with h1 | h1
      · exact h1.le
      · exact h1.1.2.le
    · have := (hu q).2
      rwa [le_antisymm h1 (hu q).1] at this
  have sink : ∀ q, IsFol r α c q → q ≠ g → py r α c X q t ≤ px r α c X q t := fun q hq qg => by
    by_cases h1 : tgt r α c t q = plc r α c t q
    · exact (rest h1).le
    · have := S.olds q qg (fo hq) h1
      rw [px_eq, py_eq]; linarith
  have o1 : offs b (plc r α c t l).1 = 0 ∧ offs b (tgt r α c t l).1 = 0 := by
    rw [(home b l (D.lead t)).1, (home b l (D.lead t)).2]; exact ⟨offs_self b, offs_self b⟩
  have o2 : offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0 := by
    rw [(home b' l' (D.lead' t)).1, (home b' l' (D.lead' t)).2]; exact ⟨offs_self b', offs_self b'⟩
  have hang : Hangs r α c X 0 g t := ⟨0, ⟨le_rfl, by norm_num⟩, by unfold Band; rw [rest (D.look call.2.1).1, xg]; norm_num⟩
  refine sameMeets_ends P (o := if f = h then none else some f) O n8 hH hN hJ ag (fun ho => ?_) tm (home b' l' (D.lead' t)).1 no sink (fun u hu => ⟨⟨0, ⟨hang, fun q h1 h2 _ => .inl (falls hu q h1 h2), fun ho => ?_, fun f' ho => ?_⟩, ⟨fun q h1 h2 h3 h4 => .inl ?_, fun _ => ⟨g, fun q h1 h2 h3 _ h4 => ?_⟩⟩,
    ⟨⟨le_rfl, xg.le, by rw [rest (D.look call.2.1).1, xg]⟩, g, fun q h1 h2 _ => .inl ⟨rfl, (falls hu q h1 h2).1, le_rfl⟩⟩⟩, ⟨o1.1.ge, o1.2.ge⟩, o2.1.ge, o2.2.ge⟩) hE
  · have fh : f = h := by by_contra h1; simp [h1] at ho
    exact fh ▸ rf
  · have fh : f = h := by by_contra h1; simp [h1] at ho
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    unfold Band
    rw [rest (fh ▸ rf)]
    rcases places h hh.1 hg' with h1 | h1
    · rw [h1]; norm_num
    · exact ⟨⟨by linarith [h1.1.1], h1.1.2.le⟩, by linarith [h1.1.1], h1.1.2.le⟩
  · by_cases fh : f = h
    · simp [fh] at ho
    · simp only [fh, ite_false, Option.some.injEq] at ho
      subst ho
      have fg : f ≠ g := fun e' => apart D tm S.half hf e'.symm
      have h1 := (places f ff fg).resolve_right fun h => fh h.2
      exact ⟨⟨ff, fh, cf, by rw [← D.column t ff]; exact (mem_half.1 hf).2⟩, rfl, ⟨h1, (rest rf).trans h1⟩, .inl (falls hu h hh.1 hg')⟩
  all_goals
    have h5 := le_antisymm h4 (hu q).1
    intro s h6 h7
    obtain rfl : s = t := by omega
    exact ⟨rfl, (falls hu q h1 h2).2.2 h4⟩

/-! ## 3. With the floor of the pending targets: `a` is the last colour -/

/-- Some robot has the last colour. -/
theorem sameMeets_top (w : SepWorld) (i : Fin w.1.n) : ∃ q, rk (palette w.1.col) (w.1.col q) = (palette w.1.col).card := by
  have ne : (palette w.1.col).Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 ((palette w.1.col).max'_mem ne)
  refine ⟨q, ?_⟩
  rw [hq]
  unfold rk
  rw [Finset.filter_true_of_mem fun c hc => Finset.le_max' _ c hc]

/-- **What is left of the first case**, a condition on places and targets at one time; `Y` is the row of the colour `a`, `Z = Y + v` for some `v ≤ 0`.  The colour `a` is the **last** one.  Every other follower but `g`, the closest one of the colour `a` to `p'`, and one `x`,
can come to the **one height** `Z` on the way to its target; `x` has another colour, and its target is from `Z - 1/2` to `Y + 1/4`.  No pending target is more than `11/12` under `Y`.  If the closest one of the colour `a` to `p'` is not at rest, `v = 0`. -/
def SameLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  (∀ i, w.1.col i ≠ a → rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a) ∧ ∃ v : ℝ, v ≤ 0 ∧ ∃ x, ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 →
    (SameClose r α c p' a t q → tgt r α c t q ≠ plc r α c t q → v = 0) ∧
    (¬ SameClose r α c p' a t q → ((tgt r α c t q).2 ≤ row X (rk (palette w.1.col) a) + v ∧ row X (rk (palette w.1.col) a) + v ≤ (plc r α c t q).2) ∨
      (q = x ∧ w.1.col q ≠ a ∧ row X (rk (palette w.1.col) a) + v - 1 / 2 ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4)) ∧
    (tgt r α c t q ≠ plc r α c t q → row X (rk (palette w.1.col) a) - 11 / 12 ≤ (tgt r α c t q).2)

/-- **Containment**: `SameLast` implies `SameMeets` of task 7985. -/
theorem SameLast.old (h : SameLast r α c p' g a X t) : SameMeets r α c p' g a X t := by
  obtain ⟨last, v, v0, x, hx⟩ := h
  refine ⟨v, v0, x, fun q qg hq => ⟨(hx q qg hq).1, fun hc => ((hx q qg hq).2.1 hc).imp (fun h => ⟨_, .inl ⟨rfl, ?_⟩, h⟩) id⟩⟩
  by_cases ca : w.1.col q = a
  · rw [ca]
  · exact (last q ca).le

/-- The places at `t` of the followers beside `g`: at most `1/4` under the own row, and not over it. -/
theorem sameMeets_places (D : Duo r α c e b b' l l') (S : HomeState r α c b b' l l' g a X t) (qg : q ≠ g) (hq : Inner w.1.n (plc r α c t q).1) :
    X - ((rk (palette w.1.col) (w.1.col q) : ℝ) + 1 / 2) - 1 / 4 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ X - ((rk (palette w.1.col) (w.1.col q) : ℝ) + 1 / 2) := by
  have e1 : rowOf w.1.col X q = X - ((rk (palette w.1.col) (w.1.col q) : ℝ) + 1 / 2) := rfl
  rw [← e1]
  rcases in_half D hq.foll with h | h
  · rw [S.rows q h qg]; exact ⟨by linarith, le_rfl⟩
  · rcases S.rows' q h with h1 | ⟨⟨h1, h2⟩, -⟩
    · rw [h1]; exact ⟨by linarith, le_rfl⟩
    · exact ⟨h1, h2.le⟩

/-- **One state: `SameRank` with the floor of the pending targets gives `SameLast`.**  A follower of a rank `ρ` with `rk a + ρ > κ` cannot come to its row under `Z`: its target would be under the floor `X - κ - 17/12`. -/
theorem sameLast_of (D : Duo r α c e b b' l l') (S : HomeState r α c b b' l l' g a X t) (F : Floors r α c b b' g a X t) (ag : a = w.1.col g) (one : w.1.col l = w.1.col l') (M : SameRank r α c l' g a X t) :
    SameLast r α c l' g a X t := by
  obtain ⟨v, v0, x, hx⟩ := M
  have ka : (1 : ℝ) ≤ rk (palette w.1.col) a := by rw [ag]; exact rank_pos g
  have floor : ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → tgt r α c t q ≠ plc r α c t q → X - ((palette w.1.col).card + 17 / 12) ≤ (tgt r α c t q).2 := fun q qg hq old => (F q qg hq.foll old (.inr (.inl ag))).1
  -- nobody of a high rank comes to its row under `Z`
  have high : ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → ((palette w.1.col).card : ℝ) + 1 ≤ rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col q) →
      ¬ (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) a) + v - ((rk (palette w.1.col) (w.1.col q) : ℝ) + 1 / 2) := fun q qg hq h1 h2 => by
    unfold row at h2
    by_cases old : tgt r α c t q = plc r α c t q
    · have h3 := (sameMeets_places D S qg hq).1
      rw [old] at h2
      linarith
    · linarith [floor q qg hq old]
  have fol : ∀ q, w.1.col q ≠ a → Inner w.1.n (plc r α c t q).1 := fun q hq β hβ hw => by
    rcases D.third (t := t) ⟨hβ, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hq S.led.symm, hq (one.symm.trans S.led.symm)]
  -- the last colour
  obtain ⟨z, hz⟩ := sameMeets_top w g
  have za : w.1.col z = a := by
    by_contra ca
    have zg : z ≠ g := fun h => ca (by rw [h, ag])
    have lt : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col z) := by
      refine lt_of_le_of_ne (by rw [hz]; exact rk_le _ _) fun h => ca (rk_eq_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ z)) (by rw [ag]; exact Finset.mem_image_of_mem _ (Finset.mem_univ g)) h.symm)
    rcases (hx z zg (fol z ca)).2 fun h => ca h.1 with ⟨y, ⟨-, h1⟩ | h1, h2, -⟩ | ⟨-, h1, -⟩
    · exact absurd h1 (not_le.2 lt)
    · exact high z zg (fol z ca) (by rw [hz]; linarith) (h1 ▸ h2)
    · exact lt_asymm h1 lt
  rw [za] at hz
  have hz' : (rk (palette w.1.col) a : ℝ) = (palette w.1.col).card := by exact_mod_cast hz
  refine ⟨fun i ca => lt_of_le_of_ne (by rw [hz]; exact rk_le _ _) fun h => ca (rk_eq_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (by rw [ag]; exact Finset.mem_image_of_mem _ (Finset.mem_univ g)) h),
    v, v0, x, fun q qg hq => ⟨(hx q qg hq).1, fun hc => ?_, fun old => ?_⟩⟩
  · rcases (hx q qg hq).2 hc with ⟨y, ⟨rfl, -⟩ | h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h2, h3⟩
    · exact absurd (h1 ▸ h2) (high q qg hq (by linarith [rank_pos q]))
    · exact .inr ⟨h1, fun h => by rw [h] at h2; exact lt_irrefl _ h2, h3⟩
  · have := floor q qg hq old
    unfold row; linarith

/-- **The first case, leaders of one colour, with the floor of the pending targets: the start is over in time, or `SameLast` holds at `t`.** -/
theorem sameLast_first (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (S : HomeState r α c b b' l l' g a X t) (F : Floors r α c b b' g a X t) (ag : a = w.1.col g) (one : w.1.col l = w.1.col l')
    (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) t T) : SameLast r α c l' g a X t :=
  sameLast_of O.duo S F ag one (sameMeets_first O n8 hH hN hJ home call S ag one hE)

/-- **The first case is over in time if `a` is not the last colour**: no robot has a colour of higher rank than `a` in an open run. -/
theorem sameLast_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (S : HomeState r α c b b' l l' g a X t) (F : Floors r α c b b' g a X t) (ag : a = w.1.col g) (one : w.1.col l = w.1.col l')
    (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) t T) (lt : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col i)) : False :=
  lt_asymm lt ((sameLast_first O n8 hH hN hJ home call S F ag one hE).1 i fun h => by rw [h] at lt; exact lt_irrefl _ lt)

/-- **What is left of the first case has the colours of `Cast`** (task 7828), if there are three colours or more. -/
theorem SameLast.cast (M : SameLast r α c l' g a X t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c 0) w.1.col e) (W : HomeLed r α c b b' l l') (cl : w.1.col l = a) (cl' : w.1.col l' = a) (c3 : 3 ≤ (palette w.1.col).card) :
    SevenLastManyEightLook.Cast r α c l l' a := by
  have fol : ∀ q, w.1.col q ≠ a → IsFol r α c q := fun q hq β hβ hw => by
    rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hq cl, hq cl']
  refine ⟨⟨cl, cl'⟩, fun q hq => M.1 q hq.2, ?_, ?_⟩
  · obtain ⟨⟨f, h1, h2, h3⟩, f', h1', h2', h3'⟩ := W
    exact ⟨f, f', ⟨⟨h1, h3.trans cl⟩, h1', h3'.trans cl'⟩, apart D tm (mem_half.2 ⟨Inner.foll h1, h2⟩) (mem_half.2 ⟨Inner.foll h1', h2'⟩)⟩
  · have h1 : 1 < ((palette w.1.col).erase a).card := by have := Finset.pred_card_le_card_erase (s := palette w.1.col) (a := a); omega
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 h1
    obtain ⟨xa, hx⟩ := Finset.mem_erase.1 hx
    obtain ⟨ya, hy⟩ := Finset.mem_erase.1 hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨i, j, ⟨⟨fol i xa, xa⟩, fol j ya, ya⟩, xy⟩

/-! ## 4. The second case: followers of a higher rank than `a` -/

/-- **`NextState` with the floor**, one state: a follower `q ≠ g` of a higher rank than `a` is pending, and if `Floors` speaks of it, the ranks of `a` and of `q` have a sum of at most `κ`. -/
theorem sameMeets_second (D : Duo r α c e b b' l l') (S : HomeState r α c b b' l l' g a X t) (F : Floors r α c b b' g a X t) (N : NextState r α c l l' g a X t) (ne : a ≠ w.1.col g) (qg : q ≠ g)
    (hq : Inner w.1.n (plc r α c t q).1) (lt : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col q)) :
    tgt r α c t q ≠ plc r α c t q ∧ ((q ∈ SevenSeenService.halfOf (plc r α c t) b' ∨ ∃ j ∈ SevenSeenService.halfOf (plc r α c t) b, j ≠ g ∧ far (plc r α c t) b j < far (plc r α c t) b q ∧ far (plc r α c t) b j < far (plc r α c t) b g) →
      rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col q) ≤ (palette w.1.col).card) := by
  obtain ⟨-, rest, meets, -⟩ := N ne
  have old : tgt r α c t q ≠ plc r α c t q := fun h => by rw [(rest q qg hq h).1] at lt; exact lt_irrefl _ lt
  refine ⟨old, fun h => ?_⟩
  have h1 := (F q qg hq.foll old (h.imp id .inr)).1
  have h2 := (sameMeets_places D S qg hq).2
  have lt' : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col q) := by exact_mod_cast lt
  obtain ⟨y, h3 | h3, h4, h5⟩ := meets q qg hq
  · unfold row at h3; linarith
  · unfold row at h3
    have h6 : (rk (palette w.1.col) a : ℝ) + rk (palette w.1.col) (w.1.col q) < (palette w.1.col).card + 1 := by linarith
    have h7 : rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col q) < (palette w.1.col).card + 1 := by exact_mod_cast h6
    omega

/-- **The second case, followers of the last colour**: if `a` is not the last colour, a follower `q ≠ g` of the last colour is pending in the half of `g`, and no follower but `g` is nearer to the base than both `q` and `g`. -/
theorem sameMeets_second_last (D : Duo r α c e b b' l l') (S : HomeState r α c b b' l l' g a X t) (F : Floors r α c b b' g a X t) (N : NextState r α c l l' g a X t) (ne : a ≠ w.1.col g) (ma : a ∈ palette w.1.col) (qg : q ≠ g)
    (hq : Inner w.1.n (plc r α c t q).1) (lt : rk (palette w.1.col) a < (palette w.1.col).card) (top : rk (palette w.1.col) (w.1.col q) = (palette w.1.col).card) :
    tgt r α c t q ≠ plc r α c t q ∧ q ∈ SevenSeenService.halfOf (plc r α c t) b ∧
      ∀ j ∈ SevenSeenService.halfOf (plc r α c t) b, j ≠ g → far (plc r α c t) b j < far (plc r α c t) b q → far (plc r α c t) b g ≤ far (plc r α c t) b j := by
  obtain ⟨old, h⟩ := sameMeets_second D S F N ne qg hq (by rw [top]; exact lt)
  have k1 := rk_pos ma
  have no := mt h (by omega)
  exact ⟨old, (in_half D hq.foll).resolve_right fun h' => no (.inl h'), fun j h1 h2 h3 => not_lt.1 fun h4 => no (.inr ⟨j, h1, h2, h3, h4⟩)⟩

/-! ## 5. The new residual -/

/-- **The condition of the new residual**: `NextState` holds, both leaders have the colour `a` that `g` reads, and in the first case `SameLast` holds. -/
def LastState (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p p' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  (NextState r α c p p' g a X t ∧ w.1.col p = a ∧ w.1.col p' = a) ∧ (a = w.1.col g → SameLast r α c p' g a X t)

/-- **What is left of `HomeSameLeft`**: in the first case `SameLast` holds, a condition on the state at `t`. -/
def SameMeetsLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop := HomeNextWith r α c b b' l l' (LastState r α c) s T

/-- **Containment**: the new residual implies the one of task 7985. -/
theorem SameMeetsLeft.old (h : SameMeetsLeft r α c b b' l l' s T) : HomeSameLeft r α c b b' l l' s T := by
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  exact ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, fun ag => (h.2.2.2 ag).old⟩) fun h => ⟨h.1, h.2.1, h.2.2.1, fun ag => (h.2.2.2 ag).old⟩⟩

/-- `HomeFirstLeft` of task 7947 with enough epochs after it: the start is over in time, or the new residual holds. -/
theorem sameMeets_of_first (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) {T' : ℕ}
    (h : HomeFirstLeft r α c b b' l l' s T') (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) T' T) : (∃ u ≤ T, Over r α c u) ∨ SameMeetsLeft r α c b b' l l' s T' := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  have one := h.one_colour
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  have hE := epochs_earlier h2 hE
  refine .inr ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, ?_⟩
  rcases h9 with ⟨S, F, Q⟩ | ⟨S, F, Q⟩
  · exact .inl ⟨S, F, Q, fun ag => sameLast_first O n8 hH hN hJ h5 h6 S F ag one hE⟩
  · exact .inr ⟨S, F, Q, fun ag => sameLast_first O.symm n8 hH.symm hN hJ h5 h6 S F ag one.symm hE⟩

/-- **`HomeSameLeft` of task 7985 with enough epochs after it**: the start is over in time, or the new residual holds. -/
theorem sameMeets_of_same (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) {T' : ℕ}
    (h : HomeSameLeft r α c b b' l l' s T') (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) T' T) : (∃ u ≤ T, Over r α c u) ∨ SameMeetsLeft r α c b b' l l' s T' :=
  sameMeets_of_first D n8 hF hH hN hJ h.old hE

/-- **From a rest, eight robots, the class `HomeLed`**: the start is over in time, or `LeaderLeft`, or `SameMeetsLeft`, in the number of epochs of task 7985. -/
theorem over_or_sameMeets (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (hE : r.EpochsBetween (homeSameEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ SameMeetsLeft r α c b b' l l' s T := by
  obtain ⟨T', h1, h2⟩ := epochs_add _ hE
  have hT := epochs_le h2
  rcases over_or_homeFirst D n8 hF hH hN hJ K W h1 with ⟨u, h3, h4⟩ | ⟨t, h3, h4, h5⟩ | h3
  · exact .inl ⟨u, h3.trans hT, h4⟩
  · exact .inr (.inl ⟨t, h3, h4.trans hT, h5⟩)
  · refine (sameMeets_of_first D n8.ge hF hH hN hJ h3 h2).imp id fun h => .inr ?_
    obtain ⟨t, h3, h4, h5⟩ := h
    exact ⟨t, h3, h4.trans hT, h5⟩

end SevenLastManyEightSameMeets

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
