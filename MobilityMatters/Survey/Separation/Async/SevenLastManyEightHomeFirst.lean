module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightHomeNext

/-!
# Even teams, eight robots, C1 with three or more colours: the first case of `HomeState`, leaders of different colours

Hub task 7947, after 7931 (`SevenLastManyEightHomeNext.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); never the printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result for item (1): the first case of `HomeState` is over in time if the two leaders have different colours.
With the second case, done in task 7931, the whole class `HomeLed` with leaders of different colours is over in time, or in `LeaderLeft`.  The first case with leaders of one colour, item (2) and item (3) stay OPEN.**

`HomeState` is the state at C1 in the class `HomeLed`: each half has a follower of the colour of its own leader, all leaders are on their base columns, and at the last step `t` the follower `g` is called and reads the colour `a` and the level `X`.
In its first case `a` is the colour of `g`, `g` is on its row, one follower `f` of the other half, of the colour of the leader of this half, rests, and all others are on the way down.

## The first case

**`homeFirst_ends`**: every even `n ≥ 8`, leaders of different colours: the start is over at most `firstEpochs` epochs after `t`.

*Proof.*  `l` is the leader of the colour `a`, with the base `b`; `l'` is the other one, with `b'`.  Then `g` is the closest follower of the colour of `l` to `b`; let `h` be that of the colour of `l'` to `b'`.  Both are in the half of their leader, so a leader
can only call them down (`FirstPair`).  Heights are counted from the own row for the level `X` (`px` for the place, `py` for the target).

1. *The state* (`Keep`), `L` the level read last, counted from `X`, `L = 0` at `t`.  `g` is within `1/4` of its row for `L`.  Every follower but `g` and `h` is at most at `L` and goes down or rests, or it is *lost*: `3/4` under `L`.  And `h` is near its row too
   (if `f = h`), or `f` stays on its row and `L = 0` for ever (if `f ≠ h`).
2. *One event* (`Keep.reads`, `Keep.step`, `Keep.next`).  A view of a follower is for a level `z` with `L - 1/4 ≤ z ≤ L`, and some follower beside the reader, `g` and `h` is exactly on its row for `z`.  Who reads its own colour stays in `[z - 1/4, z]`, and exactly
   at `z` if it is not `g` or `h`; who reads another colour is lost, as two ranks differ by `1` at least.  So the state goes on with `z` for `L`.  All others have not moved since they came to rest, or are lost (`Past`); and if `f = h`, at most one of them has moved.
3. *The leaders* (`Keep.final`, `Keep.sides`).  Two followers of different colours are near their rows for one level.  So the followers never are on a home line, nor in a service: a good view of a leader is one of a final phase, its target stays on the base column, and no
   leader goes inside.
4. *A leader without good views* (`track_low`, `track_dark`).  From the second epoch on only one level is read, one follower rests, and no follower goes down by more than `1/2` under its place and target.  By `dark_over` the start is over.
5. *Both leaders with a good view* (`track_seen`).  At such a view nobody but `g` and `h` is lost (`Keep.seen`), so all others have rested since the first epoch.  In the view of `l` at most one of them is off its row, to the side that calls `l`; in the view of `l'`, to the side
   that calls `l'` (`Sight`).  At least four others are there, so both views are for one level; and nobody is on the side of both leaders.  So all others are on their rows, and only this level was read since; `g` and `h` have looked once
   and are, with their targets, at most `1/4` under their rows.  Then a leader whose target is outside ends the start (`outside_end`), and else `over_of_fit` does.

## The new residual

`HomeFirstLeft` is `HomeNextLeft` of task 7931 with one more condition on the state at `t`: **both leaders have the colour `a` that `g` reads**.  In the second case this is a part of `NextState`; in the first case it is new.  `HomeFirstLeft.old` proves the
containment.  What is taken out are the states of the first case with leaders of different colours.  The start is proved to be over *after* such a state, at most `firstEpochs` epochs later; no theorem said so before.  That such a state is reached by a run is not proved here.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.  *Low* is `hH : Low`
(`H` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : H + 1 + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 1 + 8κ + 10 ≤ Jδ/α`, with `κ` colours.  *Team* is `tm : Team` at `τ`.  *Pair* is `P : FirstPair` (leaders of different colours,
`g` and `h` as above).  *Keep*, *Past*, *Sides* are `K : Keep`, `A : Past`, `S : Sides` at `τ`.  *Track* is Keep and Past at some `L`, and Sides.  *Rest* is `hu`: place and target of `q` are at one height at `u q`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_homeFirst`** | Duo, `n = 8`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `W : HomeLed`, `homeFirstEpochs` epochs from `s` | PROVED here, over time: over, or `LeaderLeft`, or `HomeFirstLeft`; the last two are OPEN |
| **`over_or_leader_of_colours`** | the same, and `ne` (leaders of different colours) | PROVED here, over time: over, or `LeaderLeft`; the last one is OPEN |
| **`homeFirst_ends`** | Open, `n ≥ 8`, Low, Sizes, `home` (leaders and their targets on the base columns at `t`), `call` (`g` is called at `t`), `S : HomeState`, `ag` (`a` is the colour of `g`), `ne`, `firstEpochs` epochs from `t` | PROVED here: impossible |
| **`HomeFirstLeft.old`** | the new residual | PROVED here: `HomeNextLeft` |
| `HomeFirstLeft.one_colour` | the new residual | PROVED here: the leaders have one colour |
| `homeFirst_of_next` | Duo, `n ≥ 8`, `hF`, Low, Sizes, `h : HomeNextLeft` up to `T'`, `firstEpochs` epochs from `T'` | PROVED here: over, or `HomeFirstLeft` |
| `track_ends` | Pair, Open, `n ≥ 8`, Low, Sizes, `start` (Track at `t`, for every `u` with Rest and `t ≤ u q`), `firstEpochs` epochs from `t` | PROVED here: impossible |
| `track_seen` | `run` (Track from `t` to `T`), Pair, Open, `n ≥ 8`, Low, Sizes, `hu` (`t ≤ u q ≤ m`), `hv`, `hv'` (`g`, `h` at rest at a time from `m` to `T₁`, `T₂`), `h1`, `h2`, `hs` (`s` is the later one of `T₁`, `T₂`), `S₁`, `S₂` (good views of `l` at `T₁`, of `l'` at `T₂`), `1 + haltEpochs` epochs from `s` | PROVED here: impossible |
| `track_dark` | Open, Low, Sizes, `home` (no home line), `dark` (no good view of `l'`), `hk`, `rest` (the follower `k` rests), `low` (nobody goes down by more than `1/2`), all from `s` to `T`, `darkEpochs` epochs from `s` | PROVED here: impossible |
| `track_low` | `run` (Track from `t` to `T`), Pair, Open, `n ≥ 8`, `hu` (`t ≤ u q ≤ s`), `t ≤ s ≤ T` | PROVED here: `rest` and `low` of `track_dark` |
| `Track.run` | Track at `t`, Pair, Open, `n ≥ 8`, Rest | PROVED here: Track up to `T` |
| `Track.flag`, `Track.near` | Track at `τ`, Pair, Open, `n ≥ 8`, `τ ≤ T`, `hz : Level` (one level can be read at `τ`), `hq` (a follower); `Track.near` also `N : Near` | PROVED here, one event |
| `Keep.next` | Keep, Past, Pair, Open, `n ≥ 8`, `τ ≤ T`, Sides, Rest | PROVED here, one event: Keep and Past |
| `Keep.step` | Keep, Pair, Open, `n ≥ 8`, `τ ≤ T`, Sides | PROVED here, one event |
| `Keep.sides` | Keep, Pair, Open, `n ≥ 8`, `τ ≤ T`, Sides | PROVED here, one event: Sides |
| `side_next` | Pair, Open, `n ≥ 8`, `τ ≤ T`, `hH` (no home line), `S` (`l` is not inside), `F` (a good view of `l` is a final one) | PROVED here, one event |
| `Keep.reads` | Keep, Pair, Duo, `n ≥ 8`, Team, `hi` (a follower), `V : Views` | PROVED here, one view: `Reading` |
| `Keep.final` | Keep, Pair, Duo, Sides, `hp` (a leader), `hS` (a good view) | PROVED here, one view |
| `Keep.seen` | Keep, Pair, Duo, Sides | PROVED here, one view |
| `Keep.no_line` | Keep, Pair, `hk`, `hZ` (the follower `k` is at `Z`), `hl` (all followers are at `Z` or on their rows under it) | PROVED here: impossible |
| `Keep.no_home`, `Keep.mates` | Keep, Pair; `Keep.no_home` also Duo | PROVED here, one state |
| `FirstPair.sight` | Pair, Duo, Team, `F : InFinal` (the view of `l`) | PROVED here, one view: `Sight` |
| `Sight.free` | `V : Sight`, Duo, `n ≥ 8` | PROVED here, one state |
| `FirstPair.eq`, `FirstPair.off`, `FirstPair.fit`, `FirstPair.fit_g` | Pair, Duo, Team; `eq`: `hq`, `cq`, `hc` (a follower of the colour of `l`, as close as `g`); `off`: `hq`, `hp`, `cp`, `tw`, `cl` (a follower that calls a leader of its colour, the closest one but `i`); `fit`: `hq`, `F : Fit`; `fit_g`: `h1`, `h2` (a height in `[-1/4, 0]`) | PROVED here, one state |
| `FirstPair.symm`, `FirstPair.apart`, `FirstPair.sign` | Pair; `sign` also Duo and `tw` (`g` is off to the side of `b`) | PROVED here |
| `Near.ge`, `read_own`, `own_of_close` | `N : Near`; `hm`, `h1`, `h2`, `h3` (a height in `[z - 1/4, z]` that is near the row of `a`); Duo, Team, `hf`, `hw`, `hc` (`h` is as close to `b'` as a follower `f` of its half) | PROVED here, one state |
| `Quiet.band`, `Quiet.hangs`, `Quiet.lost`, `Quiet.same`, `Quiet.falls`, `Fixed.succ` | `Q : Quiet` and the property at `τ`; `falls` also `hu`; `Fixed.succ`: `F` (at `τ`), `hu`, `h` (no move at `τ`) | PROVED here, one event |
| `fol_free` | Duo, `n ≥ 8`, `hM` (at most five robots) | PROVED here |
| `px_eq`, `py_eq`, `gap_px`, `rank_pos` | none | PROVED here |
| `rank_ne` | `hc` (two colours) | PROVED here |
| `FirstPair`, `px`, `py`, `Falls`, `Lost`, `Band`, `Hangs`, `Keep`, `Reading`, `Quiet`, `Outcome`, `Fixed`, `Past`, `Sight`, `Homes`, `Track`, `Level`, `Near`, `firstEpochs`, `HomeFirstLeft`, `homeFirstEpochs` | | DEFINED |
| The first case of `HomeState`, both leaders of the colour of `g` (the rest of item 1) | | OPEN |
| `NextState` in the second case without `NextLevel` (item 2) | | OPEN |
| The floor for the exception of `Floors`, and the second case with `a` of lower rank than the colour of `g` (item 3) | | OPEN |

No search and no simulation was made for this file; everything is a proof.

## Not covered here

* **The first case of `HomeState` with both leaders of the colour of `g`** (the rest of item 1).  There `h` has the colour of `g`, both can stand at one level, and a service or a home line is possible; the argument of this file does not apply.
* **`NextState` in the second case** (item 2), unless `NextLevel` of task 7931 holds: neither that it is over in time, nor that it cannot occur, nor a run that reaches it.
* **The floor for the exception of `Floors`** (item 3), and the second case with `a` of lower rank than the colour of `g`: nothing new.
* A run that reaches the first case with leaders of different colours: none is given.  So it is not proved that the states taken out are reached.
* `CallRayLeft` (another task) and `HomeRayLeft` of task 7931; `NextLevel` is not taken out of the new residual here.
* `Bunch` is not reached by any theorem here.
* `LeaderLeft`; two or more wearers outside `HomeLed`; colours that are not `Graded`; starts that are not `RestRooted`.
* An admitted run that is never over: none is given and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.  `over_or_homeFirst` and `over_or_leader_of_colours` are for `n = 8` only; `homeFirst_ends` is for one state of any even `n ≥ 8`.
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

namespace SevenLastManyEightHomeFirst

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
open SevenLastManyEightTwoWear (HomeLed HomeState same in_half)
open SevenLastManyEightHomeNext (homeNext_side HomeNextLeft HomeNextWith NextState over_or_homeNext homeNextEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β β' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k f h p p' i j q : Fin w.1.n} {a : Fin w.1.m} {s t τ T N J : ℕ} {H X Y L v : ℝ}

/-! ## 1. The two callers -/

/-- **The two callers**: the leaders `l`, `l'` have different colours; `g` is the closest follower of the colour of `l` to `b`, `h` that of the colour of `l'` to `b'`, each in the half of its leader. -/
structure FirstPair (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g h : Fin w.1.n) : Prop where
  ne : w.1.col l ≠ w.1.col l'
  fol : IsFol r α c g ∧ IsFol r α c h
  hue : w.1.col g = w.1.col l ∧ w.1.col h = w.1.col l'
  own : Own b (plc r α c 0 g).1 ∧ Own b' (plc r α c 0 h).1
  near : ∀ k, IsFol r α c k → w.1.col k = w.1.col l → |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 k).1 - b|
  near' : ∀ k, IsFol r α c k → w.1.col k = w.1.col l' → |(plc r α c 0 h).1 - b'| ≤ |(plc r α c 0 k).1 - b'|

theorem FirstPair.symm (P : FirstPair r α c b b' l l' g h) : FirstPair r α c b' b l' l h g :=
  ⟨P.ne.symm, P.fol.symm, P.hue.symm, P.own.symm, P.near', P.near⟩

theorem FirstPair.apart (P : FirstPair r α c b b' l l' g h) : g ≠ h := fun e => P.ne (P.hue.1.symm.trans ((congrArg w.1.col e).trans P.hue.2))

/-- A follower of the colour of `l` that is as close to `b` as `g` is `g`. -/
theorem FirstPair.eq (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (tm : Team (plc r α c τ) w.1.col e) (hq : IsFol r α c q) (cq : w.1.col q = w.1.col l)
    (hc : |(plc r α c τ q).1 - b| ≤ |(plc r α c τ g).1 - b|) : q = g := by
  refine same D tm (D.lead τ).1 (D.inner τ hq).foll (D.inner τ P.fol.1).foll hc ?_
  rw [D.column τ hq, D.column τ P.fol.1]
  exact P.near q hq cq

theorem FirstPair.sign (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (tw : Towards (plc r α c τ) b g v) : v < 0 := by
  rcases tw with h1 | h1
  · exact h1.1
  · exact absurd (by rw [D.column τ P.fol.1]; exact P.own.1) h1.2

/-- **Who can call**, when `i` is left out: a follower of the colour of `l`, and it is `g` unless `g = i`; or one of the colour of `l'`, and it is `h` unless `h = i`. -/
theorem FirstPair.off (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (tm : Team (plc r α c τ) w.1.col e) (hq : IsFol r α c q) (hp : Leads (plc r α c τ) β p)
    (cp : w.1.col p = w.1.col q) (tw : Towards (plc r α c τ) β q v) (cl : ∀ k, k ≠ i → Foll w.1.n (plc r α c τ k).1 → w.1.col k = w.1.col q → |(plc r α c τ q).1 - β| ≤ |(plc r α c τ k).1 - β|) :
    (β = b ∧ w.1.col q = w.1.col l ∧ Towards (plc r α c τ) b q v ∧ (g ≠ i → q = g ∧ v < 0)) ∨ (β = b' ∧ w.1.col q = w.1.col l' ∧ Towards (plc r α c τ) b' q v ∧ (h ≠ i → q = h ∧ v < 0)) := by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine .inl ⟨rfl, cp.symm, tw, fun hi => ?_⟩
    obtain rfl := P.eq D tm hq cp.symm (cl g hi (D.inner τ P.fol.1).foll (P.hue.1.trans cp))
    exact ⟨rfl, P.sign D tw⟩
  · refine .inr ⟨rfl, cp.symm, tw, fun hi => ?_⟩
    obtain rfl := P.symm.eq D.symm tm hq cp.symm (cl h hi (D.inner τ P.fol.2).foll (P.hue.2.trans cp))
    exact ⟨rfl, P.symm.sign D.symm tw⟩

/-- An allowed height of `g` is at most `1/4` under its row; one of a follower beside `g` and `h` is its row. -/
theorem FirstPair.fit (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (tm : Team (plc r α c τ) w.1.col e) (hq : IsFol r α c q) (F : Fit w.1.col (plc r α c τ) q v) :
    (-(1 / 4) ≤ v ∧ v ≤ 0) ∧ (q ≠ g → q ≠ h → v = 0) := by
  obtain ⟨h1, h2⟩ := abs_le.1 F.1
  by_cases h0 : v = 0
  · exact ⟨⟨h1, h0.le⟩, fun _ _ => h0⟩
  obtain ⟨β, p, hp, hC, tw⟩ := F.2 h0
  rcases P.off (i := p) D tm hq hp hC.2.1.symm tw (fun k _ hk hc => hC.2.2 k hk (hc.trans hC.2.1)) with ⟨-, -, -, h3⟩ | ⟨-, -, -, h3⟩
  · obtain ⟨rfl, h4⟩ := h3 fun e' => tm.not_foll hp (e' ▸ (D.inner τ P.fol.1).foll)
    exact ⟨⟨h1, h4.le⟩, fun h => absurd rfl h⟩
  · obtain ⟨rfl, h4⟩ := h3 fun e' => tm.not_foll hp (e' ▸ (D.inner τ P.fol.2).foll)
    exact ⟨⟨h1, h4.le⟩, fun _ h => absurd rfl h⟩

/-- Every height of `g` that is at most `1/4` under its row is allowed. -/
theorem FirstPair.fit_g (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (tm : Team (plc r α c τ) w.1.col e) (h1 : -(1 / 4) ≤ v) (h2 : v ≤ 0) : Fit w.1.col (plc r α c τ) g v := by
  refine ⟨abs_le.2 ⟨h1, by linarith⟩, fun h0 => ⟨b, l, D.lead τ, ⟨(D.inner τ P.fol.1).foll, P.hue.1, fun k hk hc => ?_⟩, .inl ⟨lt_of_le_of_ne h2 h0, ?_⟩⟩⟩
  · have hw : IsFol r α c k := D.inner 0 (SevenLooseHalt.inner_of tm hk)
    rw [D.column τ P.fol.1, D.column τ hw]; exact P.near k hw hc
  · rw [D.column τ P.fol.1]; exact P.own.1

/-! ## 2. The state -/

/-- The height of the place of `i` over its row for the level `X`. -/
def px (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (i : Fin w.1.n) (τ : ℕ) : ℝ := gap w.1.col (plc r α c τ) X i
/-- The height of the target of `i` over its row for the level `X`. -/
def py (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (i : Fin w.1.n) (τ : ℕ) : ℝ := gap w.1.col (tgt r α c τ) X i

theorem px_eq : px r α c X i τ = (plc r α c τ i).2 + rk (palette w.1.col) (w.1.col i) + 1 / 2 - X := gap_eq
theorem py_eq : py r α c X i τ = (tgt r α c τ i).2 + rk (palette w.1.col) (w.1.col i) + 1 / 2 - X := gap_eq
theorem gap_px : gap w.1.col (plc r α c τ) (X + v) i = px r α c X i τ - v := by rw [px_eq, gap_eq]; ring

/-- It goes down, or has come to rest, from at most `L`. -/
def Falls (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (u : Fin w.1.n → ℕ) (L : ℝ) (q : Fin w.1.n) (τ : ℕ) : Prop :=
  py r α c X q τ ≤ px r α c X q τ ∧ px r α c X q τ ≤ L ∧ (u q ≤ τ → py r α c X q τ = px r α c X q τ)

/-- It is lost: `3/4` under `L`, place and target. -/
def Lost (r : SepERun (axesAt δ) program w.1 w.junk) (α c X L : ℝ) (q : Fin w.1.n) (τ : ℕ) : Prop := px r α c X q τ ≤ L - 3 / 4 ∧ py r α c X q τ ≤ L - 3 / 4

/-- Place and target are at most `1/4` under `L`. -/
def Band (r : SepERun (axesAt δ) program w.1 w.junk) (α c X L : ℝ) (q : Fin w.1.n) (τ : ℕ) : Prop :=
  (L - 1 / 4 ≤ px r α c X q τ ∧ px r α c X q τ ≤ L) ∧ L - 1 / 4 ≤ py r α c X q τ ∧ py r α c X q τ ≤ L

/-- It is in the band of a level from `L` to `L + 1/4`. -/
def Hangs (r : SepERun (axesAt δ) program w.1 w.junk) (α c X L : ℝ) (q : Fin w.1.n) (τ : ℕ) : Prop := ∃ M, (L ≤ M ∧ M ≤ L + 1 / 4) ∧ Band r α c X M q τ

/-- **The state from the last step on**, `L` the level read last.  `g` hangs near its row for `L`; every other follower but `h` falls or is lost; `h` hangs too (`o = none`), or `L = 0`, some other follower `f` of the colour of `l'`
rests on its row in the half of `b'`, and `h` may do more (`o = some f`). -/
structure Keep (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' g h : Fin w.1.n) (X : ℝ) (u : Fin w.1.n → ℕ) (o : Option (Fin w.1.n)) (L : ℝ) (τ : ℕ) : Prop where
  hang : Hangs r α c X L g τ
  rest : ∀ q, IsFol r α c q → q ≠ g → q ≠ h → Falls r α c X u L q τ ∨ Lost r α c X L q τ
  both : o = none → Hangs r α c X L h τ
  alone : ∀ f, o = some f → (IsFol r α c f ∧ f ≠ h ∧ w.1.col f = w.1.col l' ∧ Own b' (plc r α c 0 f).1) ∧ L = 0 ∧ (px r α c X f τ = 0 ∧ py r α c X f τ = 0) ∧
    (Falls r α c X u 0 h τ ∨ Lost r α c X 0 h τ ∨ Band r α c X 0 h τ)

theorem rank_ne {x y : Fin w.1.n} (hc : w.1.col x ≠ w.1.col y) : (rk (palette w.1.col) (w.1.col x) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col y) ∨ (rk (palette w.1.col) (w.1.col y) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col x) := by
  by_contra hcon
  push Not at hcon
  have mem : ∀ q, w.1.col q ∈ palette w.1.col := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hne : rk (palette w.1.col) (w.1.col x) ≠ rk (palette w.1.col) (w.1.col y) := fun e1 => hc (rk_close (mem x) (mem y) (by rw [e1]; simp))
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact absurd hcon.1 (not_lt.2 (by exact_mod_cast h1))
  · exact absurd hcon.2 (not_lt.2 (by exact_mod_cast h1))

/-- What a view of the follower `i` at the level `X + z` says in the state `Keep`. -/
structure Reading (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (g h : Fin w.1.n) (o : Option (Fin w.1.n)) (L z : ℝ) (i : Fin w.1.n) (a : Fin w.1.m) (τ : ℕ) : Prop where
  level : L - 1 / 4 ≤ z ∧ z ≤ L
  same : o ≠ none → z = L
  hue : i = g → a = w.1.col i
  hue' : o = none → i = h → a = w.1.col i
  at_g : g ≠ i → z - 1 / 4 ≤ px r α c X g τ ∧ px r α c X g τ ≤ z
  at_h : o = none → h ≠ i → z - 1 / 4 ≤ px r α c X h τ ∧ px r α c X h τ ≤ z
  exact : o = none → ∀ q, IsFol r α c q → q ≠ i → q ≠ g → q ≠ h → px r α c X q τ = z
  free : ∃ j, IsFol r α c j ∧ j ≠ i ∧ (j ≠ g ∧ j ≠ h) ∧ px r α c X j τ = z

theorem Keep.reads {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} {z : ℝ} (K : Keep r α c b' l' g h X u o L τ) (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n)
    (tm : Team (plc r α c τ) w.1.col e) (hi : IsFol r α c i) (V : Views w.1.col (plc r α c τ) i a (X + z)) : Reading r α c X g h o L z i a τ := by
  have fo : ∀ {j}, IsFol r α c j → Foll w.1.n (plc r α c τ j).1 := fun hj => (D.inner τ hj).foll
  -- another follower off its row
  have off : ∀ q, IsFol r α c q → q ≠ i → px r α c X q τ ≠ z → ∃ β p, Leads (plc r α c τ) β p ∧ w.1.col p = w.1.col q ∧ Towards (plc r α c τ) β q (px r α c X q τ - z) ∧
      (∀ k, k ≠ i → Foll w.1.n (plc r α c τ k).1 → w.1.col k = w.1.col q → |(plc r α c τ q).1 - β| ≤ |(plc r α c τ k).1 - β|) ∧ (a = w.1.col q → |(plc r α c τ q).1 - β| ≤ |(plc r α c τ i).1 - β|) := by
    intro q hq qi h0
    obtain ⟨β, p, h1, h2, h3, h4, h5⟩ := (V.others q qi (fo hq)).2 (by rw [gap_px]; exact sub_ne_zero.2 h0)
    rw [gap_px] at h3
    exact ⟨β, p, h1, h2, h3, h4, h5⟩
  have near : ∀ q, IsFol r α c q → q ≠ i → z - 1 / 4 ≤ px r α c X q τ := fun q hq qi => by
    have := (abs_le.1 (V.others q qi (fo hq)).1).1
    rw [gap_px] at this; linarith
  have at_g : g ≠ i → z - 1 / 4 ≤ px r α c X g τ ∧ px r α c X g τ ≤ z := fun gi => by
    refine ⟨near g P.fol.1 gi, ?_⟩
    by_cases h0 : px r α c X g τ = z
    · exact h0.le
    obtain ⟨β, p, h1, h2, h3, h4, -⟩ := off g P.fol.1 gi h0
    rcases P.off D tm P.fol.1 h1 h2 h3 h4 with ⟨-, -, -, h5⟩ | ⟨-, h5, -⟩
    · linarith [(h5 gi).2]
    · exact absurd (P.hue.1.symm.trans h5) P.ne
  have at_h : h ≠ i → z - 1 / 4 ≤ px r α c X h τ ∧ px r α c X h τ ≤ z := fun hn => by
    refine ⟨near h P.fol.2 hn, ?_⟩
    by_cases h0 : px r α c X h τ = z
    · exact h0.le
    obtain ⟨β, p, h1, h2, h3, h4, -⟩ := off h P.fol.2 hn h0
    rcases P.off D tm P.fol.2 h1 h2 h3 h4 with ⟨-, h5, -⟩ | ⟨-, -, -, h5⟩
    · exact absurd (h5.symm.trans P.hue.2) P.ne
    · linarith [(h5 hn).2]
  have free : ∃ j, IsFol r α c j ∧ j ≠ i ∧ (j ≠ g ∧ j ≠ h) ∧ px r α c X j τ = z := by
    obtain ⟨j, jM, hj, jF⟩ := (SevenLastPending.crowd_eight (t := τ) D n8 i g).free tm D.even
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at jM
    have jf : IsFol r α c j := D.inner 0 (SevenLooseHalt.inner_of tm hj)
    refine ⟨j, jf, jM.1, ⟨jM.2, fun e' => jF ⟨b', l', D.lead' τ, e' ▸ P.hue.2.symm, fun k _ hk hc => ?_⟩⟩, ?_⟩
    · have kf : IsFol r α c k := D.inner 0 (SevenLooseHalt.inner_of tm hk)
      rw [e', D.column τ P.fol.2, D.column τ kf]
      exact P.near' k kf (hc.trans (e' ▸ P.hue.2))
    · by_contra h0
      obtain ⟨β, p, h1, h2, -, h4, -⟩ := off j jf jM.1 h0
      exact jF ⟨β, p, h1, h2, fun k hk => h4 k fun h' => hk (by simp [h'])⟩
  have le : z ≤ L := by
    obtain ⟨j, jf, -, ⟨h1, h2⟩, h3⟩ := free
    rcases K.rest j jf h1 h2 with h4 | h4
    · linarith [h4.2.1]
    · linarith [h4.1]
  obtain ⟨M, ⟨M1, M2⟩, ⟨g1, g2⟩, -⟩ := K.hang
  -- the colour that is read, from the height
  have hue : ∀ {M'}, L - 1 / 4 ≤ z → (L ≤ M' ∧ M' ≤ L + 1 / 4) → M' - 1 / 4 ≤ px r α c X i τ → px r α c X i τ ≤ M' → a = w.1.col i := fun h1 h2 h3 h4 => by
    have h5 := abs_le.1 V.own.1
    unfold row at h5
    rw [px_eq] at h3 h4
    exact rk_close V.mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (abs_lt.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩)
  rcases ho : o with _ | f
  · obtain ⟨M', ⟨M1', M2'⟩, ⟨k1, k2⟩, -⟩ := K.both ho
    have ge : L - 1 / 4 ≤ z := by
      by_cases gi : g = i
      · have := (at_h (gi ▸ P.apart.symm)).2; linarith
      · have := (at_g gi).2; linarith
    have cg : i = g → a = w.1.col i := fun e' => hue ge ⟨M1, M2⟩ (e' ▸ g1) (e' ▸ g2)
    have ch : i = h → a = w.1.col i := fun e' => hue ge ⟨M1', M2'⟩ (e' ▸ k1) (e' ▸ k2)
    refine ⟨⟨ge, le⟩, fun h => absurd rfl h, cg, fun _ => ch, at_g, fun _ => at_h, fun _ q hq qi qg qh => ?_, free⟩
    by_contra h0
    obtain ⟨β, p, h1, h2, h3, h4, h5⟩ := off q hq qi h0
    rcases P.off D tm hq h1 h2 h3 h4 with ⟨rfl, c1, -, h6⟩ | ⟨rfl, c1, -, h6⟩
    · by_cases gi : g = i
      · refine qg (P.eq D tm hq c1 ?_)
        have := h5 ((cg gi.symm).trans (by rw [← gi, P.hue.1, c1]))
        rwa [← gi] at this
      · exact qg (h6 gi).1
    · by_cases hn : h = i
      · refine qh (P.symm.eq D.symm tm hq c1 ?_)
        have := h5 ((ch hn.symm).trans (by rw [← hn, P.hue.2, c1]))
        rwa [← hn] at this
      · exact qh (h6 hn).1
  · obtain ⟨⟨ff, fh, cf, owf⟩, rfl, ⟨f0, -⟩, -⟩ := K.alone f ho
    have fg : f ≠ g := fun e' => P.ne (P.hue.1.symm.trans (e' ▸ cf))
    have ow : ∀ {v}, Towards (plc r α c τ) b' f v → v < 0 := fun tw => by
      rcases tw with h1 | h1
      · exact h1.1
      · exact absurd (by rw [D.column τ ff]; exact owf) h1.2
    have z0 : z = 0 := by
      refine le_antisymm le ?_
      by_cases fi : f = i
      · have h1 := (at_g (fun e' => fg (fi.trans e'.symm))).2
        have h2 := hue (M' := 0) (by linarith) ⟨le_rfl, by norm_num⟩ (by rw [← fi, f0]; norm_num) (by rw [← fi, f0])
        have h3 : (plc r α c τ i).2 - row (X + z) (rk (palette w.1.col) a) = 0 - z := by
          rw [← f0, fi, px_eq, h2]; unfold row; ring
        by_contra hz
        obtain ⟨β, p, h4, h5, h6, h7⟩ := V.own.2 (by rw [h3]; intro h; exact hz (by linarith))
        rcases P.off (v := 0 - z) D tm hi h4 (h5.trans h2) (h3 ▸ h6) (fun k k1 k2 k3 => h7 k k1 k2 (k3.trans h2.symm)) with ⟨-, h8, -⟩ | ⟨-, -, -, h8⟩
        · exact P.ne (h8.symm.trans (fi ▸ cf))
        · exact fh (fi.trans (h8 fun e' => fh (fi.trans e'.symm)).1)
      · by_contra hz
        obtain ⟨β, p, h1, h2, h3, h4, -⟩ := off f ff fi (by rw [f0]; intro h; exact hz h.le)
        rcases P.off D tm ff h1 h2 h3 h4 with ⟨-, h5, -⟩ | ⟨-, -, h5, -⟩
        · exact P.ne (h5.symm.trans cf)
        · have := ow h5; rw [f0] at this; linarith
    refine ⟨⟨by rw [z0]; norm_num, le⟩, fun _ => z0, fun e' => hue (by rw [z0]; norm_num) ⟨M1, M2⟩ (e' ▸ g1) (e' ▸ g2), fun h => by simp at h, at_g, fun h => by simp at h, fun h => by simp at h, free⟩

/-! ## 3. One event -/

/-- It goes on, or it stays. -/
def Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (q : Fin w.1.n) (τ : ℕ) : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ px r α c X q (τ + 1) = px r α c X q τ + γ * (py r α c X q τ - px r α c X q τ) ∧ py r α c X q (τ + 1) = py r α c X q τ

theorem Quiet.band (Q : Quiet r α c X q τ) (B : Band r α c X L q τ) : Band r α c X L q (τ + 1) := by
  obtain ⟨γ, g0, g1, e1, e2⟩ := Q
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := B
  unfold Band; rw [e1, e2]
  exact ⟨⟨mix_ge g0 g1 h1 h3, mix_le g0 g1 h2 h4⟩, h3, h4⟩

theorem Quiet.hangs (Q : Quiet r α c X q τ) (B : Hangs r α c X L q τ) : Hangs r α c X L q (τ + 1) := by
  obtain ⟨M, h1, h2⟩ := B
  exact ⟨M, h1, Q.band h2⟩

theorem Quiet.lost (Q : Quiet r α c X q τ) (B : Lost r α c X L q τ) : Lost r α c X L q (τ + 1) := by
  obtain ⟨γ, g0, g1, e1, e2⟩ := Q
  unfold Lost; rw [e1, e2]
  exact ⟨mix_le g0 g1 B.1 B.2, B.2⟩

theorem Quiet.same (Q : Quiet r α c X q τ) (h : py r α c X q τ = px r α c X q τ) : px r α c X q (τ + 1) = px r α c X q τ ∧ py r α c X q (τ + 1) = px r α c X q τ := by
  obtain ⟨γ, g0, g1, e1, e2⟩ := Q
  rw [e1, e2, h]; exact ⟨by ring, rfl⟩

theorem Quiet.falls {u : Fin w.1.n → ℕ} (Q : Quiet r α c X q τ) (hu : py r α c X q (u q) = px r α c X q (u q)) (B : Falls r α c X u L q τ) : Falls r α c X u L q (τ + 1) := by
  obtain ⟨h1, h2, h3⟩ := B
  have h4 : u q ≤ τ + 1 → py r α c X q (τ + 1) = px r α c X q (τ + 1) := fun h => by
    rcases h.eq_or_lt with h | h
    · rw [← h]; exact hu
    · obtain ⟨e1, e2⟩ := Q.same (h3 (by omega)); rw [e1, e2]
  obtain ⟨γ, g0, g1, e1, e2⟩ := Q
  exact ⟨by rw [e1, e2]; exact mix_ge g0 g1 h1 le_rfl, by rw [e1]; exact mix_le g0 g1 h2 (h1.trans h2), h4⟩

/-- What a follower does that reads the colour `a` and the level `X + z`: it keeps its place, and it stays within `1/4` under its row for this level, exactly on it if it is not `g` and not `h`; or `a` is a foreign colour, and it is lost.
In both cases place and target are within `1/4` of the row of `a`. -/
structure Outcome (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (g h : Fin w.1.n) (z : ℝ) (i : Fin w.1.n) (a : Fin w.1.m) (τ : ℕ) : Prop where
  still : py r α c X i τ = px r α c X i τ ∧ px r α c X i (τ + 1) = px r α c X i τ
  own : a = w.1.col i → Band r α c X z i (τ + 1) ∧ (i ≠ g → i ≠ h → px r α c X i τ = z ∧ py r α c X i (τ + 1) = z)
  foreign : a ≠ w.1.col i → Lost r α c X z i (τ + 1)
  near : |px r α c X i τ - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i))| ≤ 1 / 4 ∧
    |py r α c X i (τ + 1) - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i))| ≤ 1 / 4

/-- **One event**: every follower goes on or stays, or one of them reads a level and the others go on or stay. -/
theorem Keep.step {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Keep r α c b' l' g h X u o L τ) (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : τ ≤ T)
    (S : Sides r α c b b' l l' τ) : (∀ q, IsFol r α c q → Quiet r α c X q τ) ∨
      ∃ i a z, IsFol r α c i ∧ (Views w.1.col (plc r α c τ) i a (X + z) ∧ Team (plc r α c τ) w.1.col e) ∧ Reading r α c X g h o L z i a τ ∧ Outcome r α c X g h z i a τ ∧
        ∀ q, IsFol r α c q → q ≠ i → Quiet r α c X q τ := by
  have D := O.duo
  -- one follower
  have one : ∀ i, IsFol r α c i → Quiet r α c X i τ ∨ r.Looks τ i ∧ ∃ a z, (Views w.1.col (plc r α c τ) i a (X + z) ∧ Team (plc r α c τ) w.1.col e) ∧ Reading r α c X g h o L z i a τ ∧ Outcome r α c X g h z i a τ := by
    intro i hf
    have hi := D.inner τ hf
    rcases D.one τ i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · refine .inl ⟨γ, g0, g1, ?_, by rw [py_eq, py_eq, e2]⟩
      rw [px_eq, px_eq, py_eq, e1, part_snd]; ring
    have s0 : py r α c X i τ = px r α c X i τ := by rw [py_eq, px_eq, e0]
    have s1 : px r α c X i (τ + 1) = px r α c X i τ := by rw [px_eq, px_eq, e1]
    have stay : tgt r α c (τ + 1) i = plc r α c τ i → Quiet r α c X i τ := fun h1 =>
      ⟨0, le_rfl, by norm_num, by rw [s1]; ring, by rw [s0, py_eq, h1, px_eq]⟩
    by_cases out : ∃ β p, Leads (plc r α c τ) β p ∧ 0 < offs β (plc r α c τ p).1
    · obtain ⟨β, p, hp, h⟩ := out
      exact .inl (stay (SevenLastMono.out_stay O ht hi hT hp h))
    have hin : ∀ β p, Leads (plc r α c τ) β p → offs β (plc r α c τ p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
    have home : ∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β := by
      intro β p hp
      have h4 := hin β p hp
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SevenHaltSix.base_of_offs D.b0 (le_antisymm h4 S.1.1)
      · exact SevenHaltSix.base_of_offs D.b0' (le_antisymm h4 S.2.1)
    have tm := team_le D hin
    rcases look_read tm D.even hi.foll hT home with h1 | ⟨a, Y, V, γ, s, g0, g1, hz, hs, -⟩
    · exact .inl (stay h1)
    obtain ⟨z, rfl⟩ : ∃ z, Y = X + z := ⟨Y - X, by ring⟩
    have R := K.reads P D n8 tm hf V
    refine .inr ⟨hl, a, z, ⟨V, tm⟩, R, ⟨s0, s1⟩, fun ha => ?_, fun ha => ?_, ?_⟩
    all_goals have h1 := V.own.1
    all_goals have e3 : (plc r α c τ i).2 - row (X + z) (rk (palette w.1.col) a) = px r α c X i τ - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i)) := by
                rw [px_eq]; unfold row; ring
    all_goals rw [e3] at h1
    all_goals have e4 : py r α c X i (τ + 1) - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i)) =
                (px r α c X i τ - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i))) +
                  γ * (s - (px r α c X i τ - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i)))) := by
                rw [← e3, py_eq, hz]; unfold row; ring
    all_goals have h2 : |py r α c X i (τ + 1) - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i))| ≤ 1 / 4 := by
                rw [e4]; exact abs_le.2 ⟨mix_ge g0 g1 (abs_le.1 h1).1 (abs_le.1 hs).1, mix_le g0 g1 (abs_le.1 h1).2 (abs_le.1 hs).2⟩
    · -- its own colour
      have F : Fit w.1.col (plc r α c τ) i (gap w.1.col (plc r α c τ) (X + z) i) := by
        rw [gap_px]
        have e5 : px r α c X i τ - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i)) = px r α c X i τ - z := by rw [ha]; ring
        rw [e5] at h1 e3
        refine ⟨h1, fun h0 => ?_⟩
        obtain ⟨β, p, h3, h4, h5, h6⟩ := V.own.2 (by rw [e3]; exact h0)
        rw [e3] at h5
        refine ⟨β, p, h3, ⟨hi.foll, ha.symm.trans h4.symm, fun k hk hc => ?_⟩, h5⟩
        by_cases ki : k = i
        · rw [ki]
        · exact h6 k ki hk (hc.trans h4)
      obtain ⟨j, jf, ji, ⟨jg, jh⟩, hj⟩ := R.free
      have F' := SevenHaltSix.fit_look tm D.even hi.foll hT home F ⟨j, ji, (D.inner τ jf).foll, by rw [gap_px, hj, sub_self], fun β p hp hC => by
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact jg (P.eq D tm jf hC.2.1 (hC.2.2 g (D.inner τ P.fol.1).foll P.hue.1))
        · exact jh (P.symm.eq D.symm tm jf hC.2.1 (hC.2.2 h (D.inner τ P.fol.2).foll P.hue.2))⟩
      have e6 : (tgt r α c (τ + 1) i).2 - rowOf w.1.col (X + z) i = py r α c X i (τ + 1) - z := by rw [py_eq]; unfold rowOf row; ring
      rw [gap_px] at F; rw [e6] at F'
      obtain ⟨⟨a1, a2⟩, a3⟩ := P.fit D tm hf F
      obtain ⟨⟨b1, b2⟩, b3⟩ := P.fit D tm hf F'
      exact ⟨⟨⟨by rw [s1]; linarith, by rw [s1]; linarith⟩, by linarith, by linarith⟩, fun k1 k2 => ⟨by linarith [a3 k1 k2], by linarith [b3 k1 k2]⟩⟩
    · -- a foreign colour
      have top : px r α c X i τ ≤ z + 1 / 4 := by
        have ig : i ≠ g := fun h => ha (R.hue h)
        by_cases ih : i = h
        · rcases ho : o with _ | f
          · exact absurd (R.hue' ho ih) ha
          · obtain ⟨-, L0, -, h3⟩ := K.alone f ho
            have := R.same (by rw [ho]; simp)
            rw [ih]
            rcases h3 with h3 | h3 | h3
            · linarith [h3.2.1]
            · linarith [h3.1]
            · linarith [h3.1.2]
        · rcases K.rest i hf ig ih with h3 | h3
          · linarith [h3.2.1, R.level.1]
          · linarith [h3.1, R.level.1]
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 V.mem
      have h1 := abs_le.1 h1
      have h2 := abs_le.1 h2
      unfold Lost; rw [s1]
      rcases rank_ne ha with h3 | h3
      · linarith [h1.1]
      · exact ⟨by linarith [h1.2], by linarith [h2.2]⟩
    · exact ⟨h1, h2⟩
  by_cases hq : ∀ q, IsFol r α c q → Quiet r α c X q τ
  · exact .inl hq
  push Not at hq
  obtain ⟨i, hi, hn⟩ := hq
  obtain ⟨hl, a, z, V, R, Z⟩ := (one i hi).resolve_left hn
  refine .inr ⟨i, a, z, hi, V, R, Z, fun q hq qi => (one q hq).resolve_right fun h => qi ?_⟩
  have := h.1.1.symm.trans hl.1
  injection this

/-- It has not moved since `u q`, and it goes nowhere. -/
def Fixed (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (u : Fin w.1.n → ℕ) (q : Fin w.1.n) (τ : ℕ) : Prop := ∀ s, u q ≤ s → s ≤ τ → px r α c X q s = px r α c X q τ ∧ py r α c X q s = px r α c X q τ

theorem Fixed.succ {u : Fin w.1.n → ℕ} (F : u q ≤ τ → Fixed r α c X u q τ) (hu : py r α c X q (u q) = px r α c X q (u q)) (h : u q ≤ τ → px r α c X q (τ + 1) = px r α c X q τ ∧ py r α c X q (τ + 1) = px r α c X q τ) : Fixed r α c X u q (τ + 1) := by
  intro s h1 h2
  rcases (h1.trans h2).eq_or_lt with h3 | h3
  · obtain rfl : s = u q := by omega
    rw [← h3]; exact ⟨rfl, hu⟩
  · have h3 : u q ≤ τ := by omega
    obtain ⟨e1, e2⟩ := h h3
    rcases h2.eq_or_lt with h4 | h4
    · rw [h4]; exact ⟨rfl, e2.trans e1.symm⟩
    · obtain ⟨e3, e4⟩ := F h3 s h1 (by omega)
      rw [e1]; exact ⟨e3, e4⟩

/-- **What the others did since they came to rest**: each has not moved since, or is lost; and if `h` hangs too, all but one have not moved. -/
structure Past (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g h : Fin w.1.n) (X : ℝ) (u : Fin w.1.n → ℕ) (o : Option (Fin w.1.n)) (L : ℝ) (τ : ℕ) : Prop where
  all : ∀ q, IsFol r α c q → q ≠ g → q ≠ h → u q ≤ τ → Fixed r α c X u q τ ∨ Lost r α c X L q τ
  one : o = none → ∃ x, ∀ q, IsFol r α c q → q ≠ g → q ≠ h → q ≠ x → u q ≤ τ → Fixed r α c X u q τ

/-- **The state is kept.** -/
theorem Keep.next {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Keep r α c b' l' g h X u o L τ) (A : Past r α c g h X u o L τ) (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : τ ≤ T)
    (S : Sides r α c b b' l l' τ) (hu : ∀ q, py r α c X q (u q) = px r α c X q (u q)) : ∃ L', Keep r α c b' l' g h X u o L' (τ + 1) ∧ Past r α c g h X u o L' (τ + 1) := by
  have quiet : ∀ {q}, Quiet r α c X q τ → (u q ≤ τ → Fixed r α c X u q τ) → Fixed r α c X u q (τ + 1) := fun Q F =>
    Fixed.succ F (hu _) fun h1 => Q.same (F h1 τ h1 le_rfl).2
  rcases K.step P O n8 ht S with Q | ⟨i, a, z, hi, ⟨V, -⟩, R, Z, Q⟩
  · refine ⟨L, ⟨(Q g P.fol.1).hangs K.hang, fun q h1 h2 h3 => (K.rest q h1 h2 h3).imp ((Q q h1).falls (hu q)) (Q q h1).lost, fun ho => (Q h P.fol.2).hangs (K.both ho), fun f ho => ?_⟩, fun q h1 h2 h3 h4 => ?_, fun ho => ?_⟩
    · obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := K.alone f ho
      obtain ⟨e1, e2⟩ := (Q f h1.1).same (h4.trans h3.symm)
      exact ⟨h1, h2, ⟨e1.trans h3, e2.trans h3⟩, h5.imp ((Q h P.fol.2).falls (hu h)) (Or.imp (Q h P.fol.2).lost (Q h P.fol.2).band)⟩
    · by_cases h5 : u q ≤ τ
      · exact (A.all q h1 h2 h3 h5).imp (fun F => quiet (Q q h1) fun _ => F) (Q q h1).lost
      · exact .inl (quiet (Q q h1) fun h => absurd h h5)
    · obtain ⟨x, hx⟩ := A.one ho
      exact ⟨x, fun q h1 h2 h3 h4 _ => quiet (Q q h1) (hx q h1 h2 h3 h4)⟩
  -- a level is read
  have lost : ∀ {q}, q ≠ i → IsFol r α c q → q ≠ g → q ≠ h → Lost r α c X L q τ → L = z := fun h0 h1 h2 h3 h4 => by
    by_cases ho : o = none
    · have := R.exact ho _ h1 h0 h2 h3; linarith [h4.1, R.level.1]
    · exact (R.same ho).symm
  have reader : ∀ {q}, q = i → q ≠ g → q ≠ h → (Fixed r α c X u q (τ + 1) ∨ Lost r α c X z q (τ + 1)) ∧ (a = w.1.col i → Fixed r α c X u q (τ + 1)) := by
    rintro q rfl h2 h3
    have own : a = w.1.col q → Fixed r α c X u q (τ + 1) := fun ha => by
      obtain ⟨-, h5⟩ := Z.own ha
      obtain ⟨h6, h7⟩ := h5 h2 h3
      refine Fixed.succ (fun h4 => (A.all q hi h2 h3 h4).resolve_right fun h8 => ?_) (hu q) fun _ => ⟨Z.still.2, h7.trans h6.symm⟩
      linarith [h8.1, R.level.1]
    refine ⟨?_, own⟩
    by_cases ha : a = w.1.col q
    · exact .inl (own ha)
    · exact .inr (Z.foreign ha)
  have hang : ∀ {q}, IsFol r α c q → (q = i → a = w.1.col i) → (q ≠ i → px r α c X q τ ≤ z) → Hangs r α c X L q τ → Hangs r α c X z q (τ + 1) := by
    intro q h1 h2 h3 h4
    by_cases qi : q = i
    · exact ⟨z, ⟨le_rfl, by linarith⟩, qi ▸ (Z.own (h2 qi)).1⟩
    · obtain ⟨M, ⟨m1, m2⟩, B⟩ := h4
      exact ⟨M, ⟨R.level.2.trans m1, by linarith [h3 qi, B.1.1]⟩, (Q q h1 qi).band B⟩
  refine ⟨z, ⟨hang P.fol.1 (fun e' => R.hue e'.symm) (fun h1 => (R.at_g h1).2) K.hang, fun q h1 h2 h3 => ?_, fun ho => hang P.fol.2 (fun e' => R.hue' ho e'.symm) (fun h1 => (R.at_h ho h1).2) (K.both ho), fun f ho => ?_⟩, fun q h1 h2 h3 h4 => ?_, fun ho => ?_⟩
  · by_cases qi : q = i
    · subst qi
      by_cases ha : a = w.1.col q
      · obtain ⟨h6, h7⟩ := (Z.own ha).2 h2 h3
        have h8 := Z.still.2.trans h6
        exact .inl ⟨(h7.trans h8.symm).le, h8.le, fun _ => h7.trans h8.symm⟩
      · exact .inr (Z.foreign ha)
    · rcases K.rest q h1 h2 h3 with h4 | h4
      · refine .inl ((Q q h1 qi).falls (hu q) ⟨h4.1, ?_, h4.2.2⟩)
        by_cases ho : o = none
        · exact (R.exact ho q h1 qi h2 h3).le
        · rw [R.same ho]; exact h4.2.1
      · have := (Q q h1 qi).lost h4
        rw [lost qi h1 h2 h3 h4] at this
        exact .inr this
  · obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := K.alone f ho
    have z0 : z = 0 := (R.same (by rw [ho]; simp)).trans h2
    have fg : f ≠ g := fun e' => P.ne (P.hue.1.symm.trans (e' ▸ h1.2.2.1))
    refine ⟨h1, z0, ?_, ?_⟩
    · by_cases fi : f = i
      · subst fi
        have ha : a = w.1.col f := by
          have h6 := abs_le.1 Z.near.1
          rw [h3, z0] at h6
          exact rk_close V.mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (abs_lt.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩)
        exact ⟨Z.still.2.trans h3, ((Z.own ha).2 fg h1.2.1).2.trans z0⟩
      · obtain ⟨e1, e2⟩ := (Q f h1.1 fi).same (h4.trans h3.symm)
        exact ⟨e1.trans h3, e2.trans h3⟩
    · by_cases hi' : h = i
      · by_cases ha : a = w.1.col i
        · exact .inr (.inr (by rw [← z0, hi']; exact (Z.own ha).1))
        · exact .inr (.inl (by rw [← z0, hi']; exact Z.foreign ha))
      · have Q := Q h P.fol.2 hi'
        exact h5.imp (Q.falls (hu h)) (Or.imp Q.lost Q.band)
  · by_cases qi : q = i
    · exact (reader qi h2 h3).1
    by_cases h5 : u q ≤ τ
    · rcases A.all q h1 h2 h3 h5 with F | h6
      · exact .inl (quiet (Q q h1 qi) fun _ => F)
      · have := (Q q h1 qi).lost h6
        rw [lost qi h1 h2 h3 h6] at this
        exact .inr this
    · exact .inl (quiet (Q q h1 qi) fun h => absurd h h5)
  · obtain ⟨x, hx⟩ := A.one ho
    by_cases ha : a = w.1.col i
    · refine ⟨x, fun q h1 h2 h3 h4 h5 => ?_⟩
      by_cases qi : q = i
      · exact (reader qi h2 h3).2 ha
      · exact quiet (Q q h1 qi) (hx q h1 h2 h3 h4)
    · refine ⟨i, fun q h1 h2 h3 qi h5 => quiet (Q q h1 qi) fun h6 => (A.all q h1 h2 h3 h6).resolve_right fun h7 => ?_⟩
      have := R.exact ho q h1 qi h2 h3
      linarith [h7.1, R.level.1]

/-! ## 4. The views of the leaders -/

theorem rank_pos (i : Fin w.1.n) : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast rk_pos (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- There is a follower outside every set of at most five robots. -/
theorem fol_free (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (M : Finset (Fin w.1.n)) (hM : M.card ≤ 5) : ∃ j, IsFol r α c j ∧ j ∉ M := by
  have h1 : (insert l (insert l' M)).card < (Finset.univ : Finset (Fin w.1.n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_insert_le _ _).trans_lt (by have := Finset.card_insert_le l' M; omega)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  simp only [Finset.mem_insert, not_or] at hj
  refine ⟨j, fun β hβ hw => ?_, hj.2.2⟩
  rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [hj.1 rfl, hj.2.1 rfl]

/-- **What the leader `l` sees** in a final view at the level `X + z`: `g` is at most `1/4` under its row, and of the others at most one is off its row, to the side that calls `l`. -/
structure Sight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (g h : Fin w.1.n) (X z : ℝ) (τ : ℕ) : Prop where
  near : ∀ j, IsFol r α c j → z - 1 / 4 ≤ px r α c X j τ ∧ px r α c X j τ ≤ z + 1 / 4
  low : px r α c X g τ ≤ z
  off : ∀ q, IsFol r α c q → q ≠ g → q ≠ h → px r α c X q τ ≠ z → (px r α c X q τ < z ∧ Own b (plc r α c 0 q).1) ∨ (z < px r α c X q τ ∧ ¬ Own b (plc r α c 0 q).1)
  one : ∃ x, ∀ q, IsFol r α c q → q ≠ g → q ≠ h → q ≠ x → px r α c X q τ = z

theorem FirstPair.sight {z : ℝ} (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (tm : Team (plc r α c τ) w.1.col e)
    (F : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c τ) l a) (X + z)) : Sight r α c b g h X z τ := by
  have hl := D.lead τ
  have nl : ∀ {q}, IsFol r α c q → q ≠ l := fun hq => SevenLooseHalt.ne_of tm (D.inner τ hq).foll hl
  have lv : ∀ q, lev w.1.col (plc r α c τ) q = X + px r α c X q τ := fun q => by rw [px_eq]; unfold lev; ring
  have ne : ∀ {q}, px r α c X q τ ≠ z → lev w.1.col (plc r α c τ) q ≠ X + z := fun h h' => h (by rw [lv] at h'; linarith)
  -- who is off its row
  have off : ∀ q, IsFol r α c q → px r α c X q τ ≠ z → (a = w.1.col q ∧ (∀ k, IsFol r α c k → w.1.col k = w.1.col q → |(plc r α c τ q).1 - b| ≤ |(plc r α c τ k).1 - b|) ∧
      ((px r α c X q τ < z ∧ Own b (plc r α c 0 q).1) ∨ (z < px r α c X q τ ∧ ¬ Own b (plc r α c 0 q).1))) ∨ q = h := fun q hq h0 => by
    obtain ⟨β, p, hp, hc, hC, hs⟩ := final_off F (D.inner τ hq) (nl hq) (ne h0)
    have hC' : ∀ k, IsFol r α c k → w.1.col k = w.1.col q → |(plc r α c τ q).1 - β| ≤ |(plc r α c τ k).1 - β| := fun k hk => hC k (nl hk) (D.inner τ hk)
    rw [lv, D.column τ hq, add_lt_add_iff_left, add_lt_add_iff_left] at hs
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_left rfl] at hc
      exact .inl ⟨hc, hC', hs⟩
    · rw [ite_eq_right (fun e' => P.ne (congrArg w.1.col e').symm)] at hc
      exact .inr (P.symm.eq D.symm tm hq hc.symm (hC' h P.fol.2 (P.hue.2.trans hc)))
  refine ⟨fun j hj => ?_, ?_, fun q hq qg qh h0 => ((off q hq h0).resolve_right qh).2.2, ?_⟩
  · have h1 := abs_le.1 (final_near F (D.inner τ hj) (nl hj))
    rw [lv] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · by_cases h0 : px r α c X g τ = z
    · exact h0.le
    · rcases ((off g P.fol.1 h0).resolve_right P.apart).2.2 with h1 | h1
      · exact h1.1.le
      · exact absurd P.own.1 h1.2
  · by_cases hx : ∃ x, IsFol r α c x ∧ x ≠ h ∧ px r α c X x τ ≠ z
    · obtain ⟨x, h1, h2, h3⟩ := hx
      refine ⟨x, fun q hq _ qh qx => ?_⟩
      by_contra h0
      obtain ⟨c1, C1, -⟩ := (off x h1 h3).resolve_right h2
      obtain ⟨c2, C2, -⟩ := (off q hq h0).resolve_right qh
      exact qx (same D tm hl.1 (D.inner τ hq).foll (D.inner τ h1).foll (C2 x h1 (c1.symm.trans c2)) (C1 q hq (c2.symm.trans c1)))
    · push Not at hx
      exact ⟨g, fun q hq _ qh _ => hx q hq qh⟩

/-- Another follower that rests on its row. -/
theorem Sight.free {z : ℝ} (V : Sight r α c b g h X z τ) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ∃ q, (IsFol r α c q ∧ q ≠ g ∧ q ≠ h) ∧ px r α c X q τ = z := by
  obtain ⟨x, hx⟩ := V.one
  obtain ⟨j, h1, h2⟩ := fol_free D n8 {g, h, x} (Finset.card_le_three.trans (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  exact ⟨j, ⟨h1, h2.1, h2.2.1⟩, hx j h1 h2.1 h2.2.1 h2.2.2⟩

/-- `g` and a follower of the colour of `l'` are both near their rows, and nobody is much above its row. -/
theorem Keep.mates {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Keep r α c b' l' g h X u o L τ) (P : FirstPair r α c b b' l l' g h) :
    (L - 1 / 4 ≤ px r α c X g τ ∧ px r α c X g τ ≤ L + 1 / 4) ∧ (∃ k, IsFol r α c k ∧ w.1.col g ≠ w.1.col k ∧ L - 1 / 4 ≤ px r α c X k τ ∧ px r α c X k τ ≤ L + 1 / 4) ∧ ∀ q, IsFol r α c q → px r α c X q τ ≤ L + 1 / 4 := by
  have hg : L - 1 / 4 ≤ px r α c X g τ ∧ px r α c X g τ ≤ L + 1 / 4 := by
    obtain ⟨M, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := K.hang
    exact ⟨by linarith, by linarith⟩
  have ch : w.1.col g ≠ w.1.col h := fun e' => P.ne (P.hue.1.symm.trans (e'.trans P.hue.2))
  have rest : ∀ q, IsFol r α c q → q ≠ g → q ≠ h → px r α c X q τ ≤ L + 1 / 4 := fun q h1 h2 h3 => by
    rcases K.rest q h1 h2 h3 with h4 | h4
    · linarith [h4.2.1]
    · linarith [h4.1]
  rcases ho : o with _ | f
  · obtain ⟨M, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := K.both ho
    refine ⟨hg, ⟨h, P.fol.2, ch, by linarith, by linarith⟩, fun q hq => ?_⟩
    by_cases q1 : q = g
    · rw [q1]; exact hg.2
    by_cases q2 : q = h
    · rw [q2]; linarith
    · exact rest q hq q1 q2
  · obtain ⟨⟨h1, h2, h3, -⟩, L0, ⟨h4, -⟩, h5⟩ := K.alone f ho
    refine ⟨hg, ⟨f, h1, fun e' => ch (e'.trans (h3.trans P.hue.2.symm)), by rw [h4, L0]; norm_num, by rw [h4, L0]; norm_num⟩, fun q hq => ?_⟩
    by_cases q1 : q = g
    · rw [q1]; exact hg.2
    by_cases q2 : q = h
    · rw [q2, L0]
      rcases h5 with h5 | h5 | h5
      · linarith [h5.2.1]
      · linarith [h5.1]
      · linarith [h5.1.2]
    · exact rest q hq q1 q2

/-- **No service and no home line**: the followers are not all at one level or on their rows under it, with one of them at the level. -/
theorem Keep.no_line {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Keep r α c b' l' g h X u o L τ) (P : FirstPair r α c b b' l l' g h) (hk : IsFol r α c k) {Z : ℝ} (hZ : (plc r α c τ k).2 = Z)
    (hl : ∀ j, IsFol r α c j → (plc r α c τ j).2 = Z ∨ (plc r α c τ j).2 = Z - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2)) : False := by
  obtain ⟨⟨g1, g2⟩, ⟨j, jf, hc, j1, j2⟩, top⟩ := K.mates P
  have h1 := top k hk
  have rg := rank_pos g
  have rj := rank_pos j
  have rk' := rank_pos k
  rw [px_eq] at g1 g2 j1 j2 h1
  rcases hl g P.fol.1 with e1 | e1 <;> rcases hl j jf with e2 | e2
  · rcases rank_ne hc with h2 | h2 <;> linarith
  · linarith
  · linarith
  · linarith

theorem Keep.no_home {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Keep r α c b' l' g h X u o L τ) (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c τ) H :=
  fun ⟨_, hH⟩ => K.no_line P P.fol.1 (hH.1 g (D.inner τ P.fol.1)) fun j hj => .inl (hH.1 j (D.inner τ hj))

/-- All leaders are on their base columns. -/
def Homes (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (τ : ℕ) : Prop := ∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β

/-- **A good view of a leader is a final one**, and the leaders are on their base columns. -/
theorem Keep.final {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Keep r α c b' l' g h X u o L τ) (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (S : Sides r α c b b' l l' τ) (hp : Leads (plc r α c τ) β p)
    (hS : Snd w.1.col (plc r α c τ) p) : Team (plc r α c τ) w.1.col e ∧ Homes r α c τ ∧ ∃ a ∈ palette w.1.col, ∃ z, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c τ) p a) (X + z) := by
  have hin := SevenLooseHalt.inside_of D hS
  have tm := team_le D hin
  have side : ∀ β q, Leads (plc r α c τ) β q → 0 ≤ offs β (plc r α c τ q).1 := fun β q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.1.1, S.2.1]
  refine ⟨tm, fun β q hq => SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (hin β q hq) (side β q hq)), ?_⟩
  obtain ⟨a, ha, Z, h1 | ⟨-, ⟨f, h2, h3, h4⟩, h5⟩⟩ := lead_view tm D.even hp side hS
  · exact ⟨a, ha, Z - X, by rwa [add_sub_cancel]⟩
  · exact (K.no_line P (D.inner 0 (SevenLooseHalt.inner_of tm h3)) h4 fun j hj => h5 j (SevenLooseHalt.ne_of tm (D.inner τ hj).foll hp) (D.inner τ hj).foll).elim

/-- One event for the leader `l`: it does not go inside. -/
theorem side_next (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : τ ≤ T) (hH : ¬ ∃ H, HomeX (plc r α c τ) H) (S : 0 ≤ offs b (plc r α c τ l).1 ∧ 0 ≤ offs b (tgt r α c τ l).1)
    (F : Snd w.1.col (plc r α c τ) l → Team (plc r α c τ) w.1.col e ∧ Homes r α c τ ∧ ∃ a ∈ palette w.1.col, ∃ z, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c τ) l a) (X + z)) :
    0 ≤ offs b (plc r α c (τ + 1) l).1 ∧ 0 ≤ offs b (tgt r α c (τ + 1) l).1 := by
  have D := O.duo
  by_cases hS : Snd w.1.col (plc r α c τ) l
  · obtain ⟨tm, home, a, ha, z, hF⟩ := F hS
    rcases D.one τ l with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, S.2⟩
      show 0 ≤ offs b ((plc r α c τ l).1 + γ * ((tgt r α c τ l).1 - (plc r α c τ l).1))
      rw [SevenReturns.offs_mix D.b0]
      exact mix_ge g0 g1 S.1 S.2
    · obtain ⟨q, ⟨h1, -⟩, h2⟩ := (P.sight D tm hF).free D n8
      have h3 := (SevenHaltSix.final_look tm D.even (D.lead τ) home hT (O.no_wait ht) ha hF ⟨q, (D.inner τ h1).foll, by rw [gap_px, h2, sub_self]⟩).1
      rw [e1, h3, offs_self]
      exact ⟨S.1, le_rfl⟩
  · exact homeNext_side D.symm ⟨hH, hS⟩ S

theorem Keep.sides {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Keep r α c b' l' g h X u o L τ) (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : τ ≤ T) (S : Sides r α c b b' l l' τ) :
    Sides r α c b b' l l' (τ + 1) :=
  ⟨side_next (X := X) P O n8 ht (K.no_home P O.duo) S.1 (K.final P O.duo S (O.duo.lead τ)), side_next (X := X) P.symm O.symm n8 ht (K.no_home P O.duo) S.2 (K.final P O.duo S (O.duo.lead' τ))⟩

/-- **At a good view nobody else is lost**: `l` sees all this at its level, `l'` too. -/
theorem Keep.seen {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Keep r α c b' l' g h X u o L τ) (P : FirstPair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (S : Sides r α c b b' l l' τ) :
    (Snd w.1.col (plc r α c τ) l → Homes r α c τ ∧ ∃ z, Sight r α c b g h X z τ ∧ L - 1 / 4 ≤ z) ∧ (Snd w.1.col (plc r α c τ) l' → Homes r α c τ ∧ ∃ z, Sight r α c b' h g X z τ ∧ L - 1 / 4 ≤ z) := by
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · obtain ⟨tm, home, a, -, z, F⟩ := K.final P D S (D.lead τ) hS
    have V := P.sight D tm F
    exact ⟨home, z, V, by linarith [V.low, (K.mates P).1.1]⟩
  · obtain ⟨tm, home, a, -, z, F⟩ := K.final P D S (D.lead' τ) hS
    have V := P.symm.sight D.symm tm F
    refine ⟨home, z, V, ?_⟩
    rcases ho : o with _ | f
    · obtain ⟨M, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := K.both ho
      linarith [V.low]
    · obtain ⟨⟨h1, h2, h3, h4⟩, L0, ⟨h5, -⟩, -⟩ := K.alone f ho
      have fg : f ≠ g := fun e' => P.ne (P.hue.1.symm.trans (e' ▸ h3))
      by_cases h6 : px r α c X f τ = z
      · linarith
      · rcases V.off f h1 h2 fg h6 with h7 | h7
        · linarith [h7.1]
        · exact absurd h4 h7.2

/-! ## 5. The state at all later times -/

/-- The state from the last step on, at some level, with the leaders not inside. -/
def Track (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g h : Fin w.1.n) (X : ℝ) (u : Fin w.1.n → ℕ) (o : Option (Fin w.1.n)) (τ : ℕ) : Prop :=
  (∃ L, Keep r α c b' l' g h X u o L τ ∧ Past r α c g h X u o L τ) ∧ Sides r α c b b' l l' τ

theorem Track.run {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Track r α c b b' l l' g h X u o t) (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (hu : ∀ q, py r α c X q (u q) = px r α c X q (u q)) : ∀ τ, t ≤ τ → τ ≤ T → Track r α c b b' l l' g h X u o τ := by
  intro τ h1
  induction τ, h1 using Nat.le_induction with
  | base => exact fun _ => K
  | succ τ h1 ih =>
    intro h2
    obtain ⟨⟨L, K, A⟩, S⟩ := ih (by omega)
    exact ⟨K.next A P O n8 (by omega) S hu, K.sides P O n8 (by omega) S⟩

/-- Every view of a follower at `τ` is one of the level `X + z`. -/
def Level (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (X z : ℝ) (τ : ℕ) : Prop :=
  ∀ i a y, IsFol r α c i → Views w.1.col (plc r α c τ) i a (X + y) → Team (plc r α c τ) w.1.col e → y = z

theorem read_own {z : ℝ} (hm : a ∈ palette w.1.col) (h1 : z - 1 / 4 ≤ px r α c X i τ) (h2 : px r α c X i τ ≤ z)
    (h3 : |px r α c X i τ - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i))| ≤ 1 / 4) : a = w.1.col i := by
  have h3 := abs_le.1 h3
  exact rk_close hm (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (abs_lt.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩)

/-- One event, if only one level can be read: who is in the band stays there; and who has come to rest once is at rest, in the band, or lost. -/
theorem Track.flag {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} {z : ℝ} (K : Track r α c b b' l l' g h X u o τ) (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : τ ≤ T)
    (hz : Level r α c e X z τ) (hq : IsFol r α c q) : (Band r α c X z q τ → Band r α c X z q (τ + 1)) ∧
      ((py r α c X q τ = px r α c X q τ ∨ Band r α c X z q τ ∨ Lost r α c X z q τ) → py r α c X q (τ + 1) = px r α c X q (τ + 1) ∨ Band r α c X z q (τ + 1) ∨ Lost r α c X z q (τ + 1)) := by
  obtain ⟨⟨L, K, -⟩, S⟩ := K
  have quiet : Quiet r α c X q τ → (Band r α c X z q τ → Band r α c X z q (τ + 1)) ∧
      ((py r α c X q τ = px r α c X q τ ∨ Band r α c X z q τ ∨ Lost r α c X z q τ) → py r α c X q (τ + 1) = px r α c X q (τ + 1) ∨ Band r α c X z q (τ + 1) ∨ Lost r α c X z q (τ + 1)) := fun Q =>
    ⟨Q.band, Or.imp (fun h => (Q.same h).2.trans (Q.same h).1.symm) (Or.imp Q.band Q.lost)⟩
  rcases K.step P O n8 ht S with Q | ⟨i, a, y, hi, ⟨V, tm⟩, R, Z, Q⟩
  · exact quiet (Q q hq)
  obtain rfl := hz i a y hi V tm
  by_cases qi : q = i
  · subst qi
    refine ⟨fun B => (Z.own (read_own V.mem B.1.1 B.1.2 Z.near.1)).1, fun _ => ?_⟩
    by_cases ha : a = w.1.col q
    · exact .inr (.inl (Z.own ha).1)
    · exact .inr (.inr (Z.foreign ha))
  · exact quiet (Q q hq qi)

/-! ## 6. A leader without good views -/

/-- Where a follower can be that was at least at the height `C` with place and target: still there, or near the row of one colour under `X + z`, which is not much lower than `C`. -/
def Near (r : SepERun (axesAt δ) program w.1 w.junk) (α c X z C : ℝ) (i : Fin w.1.n) (τ : ℕ) : Prop :=
  (C ≤ px r α c X i τ ∧ C ≤ py r α c X i τ) ∨ ∃ a ∈ palette w.1.col, |px r α c X i τ - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i))| ≤ 1 / 4 ∧
    |py r α c X i τ - z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i))| ≤ 1 / 4 ∧ C ≤ z - ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col i)) + 1 / 4

theorem Near.ge {z C : ℝ} (N : Near r α c X z C i τ) : C - 1 / 2 ≤ px r α c X i τ := by
  rcases N with h | ⟨a, -, h1, -, h3⟩
  · linarith [h.1]
  · linarith [(abs_le.1 h1).1]

theorem Track.near {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} {z C : ℝ} (K : Track r α c b b' l l' g h X u o τ) (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : τ ≤ T)
    (hz : Level r α c e X z τ) (hq : IsFol r α c q) (N : Near r α c X z C q τ) : Near r α c X z C q (τ + 1) := by
  obtain ⟨⟨L, K, -⟩, S⟩ := K
  have quiet : Quiet r α c X q τ → Near r α c X z C q (τ + 1) := fun ⟨γ, g0, g1, e1, e2⟩ => by
    unfold Near; rw [e1, e2]
    rcases N with h | ⟨a, ha, h1, h2, h3⟩
    · exact .inl ⟨mix_ge g0 g1 h.1 h.2, h.2⟩
    · refine .inr ⟨a, ha, ?_, h2, h3⟩
      have h1 := abs_le.1 h1
      have h2 := abs_le.1 h2
      obtain ⟨d, hd⟩ : ∃ d, d = -z + ((rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) (w.1.col q)) := ⟨_, rfl⟩
      have h4 := mix_ge (y := px r α c X q τ) (t := py r α c X q τ) g0 g1 (show -(1 / 4) - d ≤ _ by linarith [h1.1]) (by linarith [h2.1])
      have h5 := mix_le (y := px r α c X q τ) (t := py r α c X q τ) g0 g1 (show _ ≤ 1 / 4 - d by linarith [h1.2]) (by linarith [h2.2])
      exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases K.step P O n8 ht S with Q | ⟨i, a, y, hi, ⟨V, tm⟩, R, Z, Q⟩
  · exact quiet (Q q hq)
  obtain rfl := hz i a y hi V tm
  by_cases qi : q = i
  · subst qi
    obtain ⟨z1, z2⟩ := Z.near
    refine .inr ⟨a, V.mem, by rw [Z.still.2]; exact z1, z2, ?_⟩
    rcases N with h | ⟨a', ha, h1, h2, h3⟩
    · linarith [h.1, (abs_le.1 z1).2]
    · obtain rfl : a = a' := rk_close V.mem ha (abs_lt.2 ⟨by linarith [(abs_le.1 z1).1, (abs_le.1 h1).2], by linarith [(abs_le.1 z1).2, (abs_le.1 h1).1]⟩)
      exact h3
  · exact quiet (Q q hq qi)

/-- **From the second epoch on only one level is read**, some follower rests, and nobody goes down by more than `1/2` under its place and target. -/
theorem track_low {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (run : ∀ τ, t ≤ τ → τ ≤ T → Track r α c b b' l l' g h X u o τ) (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (hu : ∀ q, t ≤ u q ∧ u q ≤ s) (ts : t ≤ s) (sT : s ≤ T) : ∃ k y, IsFol r α c k ∧ (∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ k).2 = y ∧ (tgt r α c τ k).2 = y) ∧
      ∀ τ, s ≤ τ → τ ≤ T → ∀ i, IsFol r α c i → min (px r α c X i s) (py r α c X i s) - 1 / 2 ≤ px r α c X i τ := by
  have D := O.duo
  have key : (∃ z, ∀ τ, s ≤ τ → τ ≤ T → Level r α c e X z τ) ∧ ∃ k y, IsFol r α c k ∧ ∀ τ, s ≤ τ → τ ≤ T → px r α c X k τ = y ∧ py r α c X k τ = y := by
    rcases ho : o with _ | f
    · obtain ⟨⟨L, -, A⟩, -⟩ := run T (ts.trans sT) le_rfl
      obtain ⟨x, hx⟩ := A.one ho
      refine ⟨?_, ?_⟩
      · by_cases hr : ∃ τ i a z, (s ≤ τ ∧ τ ≤ T) ∧ IsFol r α c i ∧ Views w.1.col (plc r α c τ) i a (X + z) ∧ Team (plc r α c τ) w.1.col e
        · obtain ⟨τ₁, i₁, a₁, z₁, ⟨h1, h2⟩, h3, h4, h5⟩ := hr
          refine ⟨z₁, fun τ h1' h2' i a z h3' h4' h5' => ?_⟩
          obtain ⟨j, j1, j2⟩ := fol_free D n8 {g, h, x, i₁, i} Finset.card_le_five
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at j2
          obtain ⟨j2, j3, j4, j5, j6⟩ := j2
          have F := hx j j1 j2 j3 j4 ((hu j).2.trans sT)
          obtain ⟨⟨L₁, K₁, -⟩, -⟩ := run τ₁ (ts.trans h1) h2
          obtain ⟨⟨L₂, K₂, -⟩, -⟩ := run τ (ts.trans h1') h2'
          have e1 := (K₁.reads P D n8 h5 h3 h4).exact ho j j1 j5 j2 j3
          have e2 := (K₂.reads P D n8 h5' h3' h4').exact ho j j1 j6 j2 j3
          rw [← e1, ← e2, (F τ₁ ((hu j).2.trans h1) h2).1, (F τ ((hu j).2.trans h1') h2').1]
        · exact ⟨0, fun τ h1 h2 i a z h3 h4 h5 => absurd ⟨τ, i, a, z, ⟨h1, h2⟩, h3, h4, h5⟩ hr⟩
      · obtain ⟨j, j1, j2⟩ := fol_free D n8 {g, h, x} (Finset.card_le_three.trans (by norm_num))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at j2
        have F := hx j j1 j2.1 j2.2.1 j2.2.2 ((hu j).2.trans sT)
        exact ⟨j, _, j1, fun τ h1 h2 => F τ ((hu j).2.trans h1) h2⟩
    · refine ⟨⟨0, fun τ h1 h2 i a z h3 h4 h5 => ?_⟩, ?_⟩
      · obtain ⟨⟨L, K, -⟩, -⟩ := run τ (ts.trans h1) h2
        exact ((K.reads P D n8 h5 h3 h4).same (by rw [ho]; simp)).trans (K.alone f ho).2.1
      · obtain ⟨⟨L, K, -⟩, -⟩ := run s ts sT
        refine ⟨f, 0, (K.alone f ho).1.1, fun τ h1 h2 => ?_⟩
        obtain ⟨⟨L, K, -⟩, -⟩ := run τ (ts.trans h1) h2
        exact (K.alone f ho).2.2.1
  obtain ⟨⟨z, hz⟩, k, y, hk, hy⟩ := key
  refine ⟨k, y - rk (palette w.1.col) (w.1.col k) - 1 / 2 + X, hk, fun τ h1 h2 => ?_, fun τ h1 => ?_⟩
  · have h3 := hy τ h1 h2
    rw [px_eq, py_eq] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · have N : τ ≤ T → ∀ i, IsFol r α c i → Near r α c X z (min (px r α c X i s) (py r α c X i s)) i τ := by
      induction τ, h1 using Nat.le_induction with
      | base => exact fun _ i _ => .inl ⟨min_le_left _ _, min_le_right _ _⟩
      | succ τ h1 ih => exact fun h2 i hi => (run τ (ts.trans h1) (by omega)).near P O n8 (by omega) (hz τ h1 (by omega)) hi (ih (by omega) i hi)
    exact fun h2 i hi => (N h2 i hi).ge

/-- **A leader without good views from `s` on: the start is over in time.** -/
theorem track_dark (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : ∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) (dark : ∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l') {y : ℝ} (hk : IsFol r α c k) (rest : ∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ k).2 = y ∧ (tgt r α c τ k).2 = y)
    (low : ∀ τ, s ≤ τ → τ ≤ T → ∀ i, IsFol r α c i → min (px r α c X i s) (py r α c X i s) - 1 / 2 ≤ px r α c X i τ) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := O.duo
  have R := ((O.rels hH).2 s (epochs_le hE)).2
  have hH' : Low r α c (H + 1) l l' := ⟨by linarith [hH.1], fun g => ⟨by linarith [(hH.2 g).1], by linarith [(hH.2 g).2]⟩⟩
  obtain ⟨M, hM⟩ : ∃ M, M = max (plc r α c s l').2 (tgt r α c s l').2 := ⟨_, rfl⟩
  have m1 : (plc r α c s l').2 ≤ M := hM ▸ le_max_left _ _
  have m2 : (tgt r α c s l').2 ≤ M := hM ▸ le_max_right _ _
  obtain ⟨u, h3, h4⟩ := dark_over (k := k) (y := y) (F := M - (H + 1 + 4 * (palette w.1.col).card + 5)) D O.frame hH' hN hJ hk
    ⟨home, dark, fun τ h1 h2 i hi => by
      have hi : IsFol r α c i := D.inner 0 hi
      have h3 := low τ h1 h2 i hi
      obtain ⟨⟨r1, r2⟩, r3, r4⟩ := R i (D.inner s hi)
      have h5 : M - (H + 4 * (palette w.1.col).card + 5) + rk (palette w.1.col) (w.1.col i) + 1 / 2 - X ≤ min (px r α c X i s) (py r α c X i s) := by
        rw [px_eq, py_eq, hM]
        refine le_min ?_ ?_
        · linarith [max_le r1 r3]
        · linarith [max_le r2 r4]
      rw [px_eq (τ := τ)] at h3
      linarith, rest⟩ ⟨by linarith, by linarith⟩ hE
  exact O.opn u h3 h4

/-! ## 7. When both leaders have a good view -/

/-- **Both leaders have a good view after the second epoch: the start is over in time.** -/
theorem track_seen {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} {m T₁ T₂ v v' : ℕ} (run : ∀ τ, t ≤ τ → τ ≤ T → Track r α c b b' l l' g h X u o τ) (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hu : ∀ q, t ≤ u q ∧ u q ≤ m) (hv : (m ≤ v ∧ v ≤ T₁) ∧ py r α c X g v = px r α c X g v) (hv' : (m ≤ v' ∧ v' ≤ T₂) ∧ py r α c X h v' = px r α c X h v')
    (h1 : T₁ ≤ s) (h2 : T₂ ≤ s) (hs : s = T₁ ∨ s = T₂) (S₁ : Snd w.1.col (plc r α c T₁) l) (S₂ : Snd w.1.col (plc r α c T₂) l')
    (hE : r.EpochsBetween (1 + SevenHaltSix.haltEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  have sT := epochs_le hE
  have tm₀ : t ≤ m := (hu g).1.trans (hu g).2
  obtain ⟨⟨⟨v1, v2⟩, v3⟩, ⟨v1', v2'⟩, v3'⟩ := hv, hv'
  obtain ⟨⟨L₁, K₁, -⟩, Sd₁⟩ := run T₁ (by omega) (by omega)
  obtain ⟨⟨L₂, K₂, -⟩, Sd₂⟩ := run T₂ (by omega) (by omega)
  obtain ⟨-, z, V₁, -⟩ := (K₁.seen P D Sd₁).1 S₁
  obtain ⟨-, z', V₂, -⟩ := (K₂.seen P D Sd₂).2 S₂
  have tms := team_le D (SevenLooseHalt.inside_of D S₁)
  -- at the later view: nobody is lost, the leaders are at home
  have last : Homes r α c s ∧ ∀ q, IsFol r α c q → q ≠ g → q ≠ h → Fixed r α c X u q s := by
    obtain ⟨⟨L, K, A⟩, Sd⟩ := run s (by omega) sT
    have lost : ∀ {z}, L - 1 / 4 ≤ z → (∀ j, IsFol r α c j → z - 1 / 4 ≤ px r α c X j s ∧ px r α c X j s ≤ z + 1 / 4) → ∀ q, IsFol r α c q → q ≠ g → q ≠ h → Fixed r α c X u q s := fun h3 h4 q q1 q2 q3 =>
      (A.all q q1 q2 q3 ((hu q).2.trans (by omega))).resolve_right fun h5 => by linarith [h5.1, (h4 q q1).1]
    rcases hs with rfl | rfl
    · obtain ⟨a1, z, V, a2⟩ := (K.seen P D Sd).1 S₁
      exact ⟨a1, lost a2 V.near⟩
    · obtain ⟨a1, z, V, a2⟩ := (K.seen P D Sd).2 S₂
      exact ⟨a1, lost a2 V.near⟩
  obtain ⟨home, fix⟩ := last
  have um : ∀ q, u q ≤ m := fun q => (hu q).2
  -- one level
  obtain rfl : z' = z := by
    obtain ⟨x, hx⟩ := V₁.one
    obtain ⟨x', hx'⟩ := V₂.one
    obtain ⟨j, j1, j2⟩ := fol_free D n8 {g, h, x, x'} (Finset.card_le_four.trans (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at j2
    obtain ⟨j2, j3, j4, j5⟩ := j2
    have F := fix j j1 j2 j3
    rw [← hx j j1 j2 j3 j4, ← hx' j j1 j3 j2 j5, (F T₁ ((um j).trans (by omega)) h1).1, (F T₂ ((um j).trans (by omega)) h2).1]
  -- the others are on their rows
  have rows : ∀ q, IsFol r α c q → q ≠ g → q ≠ h → px r α c X q s = z' := fun q q1 q2 q3 => by
    have F := fix q q1 q2 q3
    by_contra h0
    have a1 := V₁.off q q1 q2 q3 (by rw [(F T₁ ((um q).trans (by omega)) h1).1]; exact h0)
    have a2 := V₂.off q q1 q3 q2 (by rw [(F T₂ ((um q).trans (by omega)) h2).1]; exact h0)
    rw [(F T₁ ((um q).trans (by omega)) h1).1] at a1
    rw [(F T₂ ((um q).trans (by omega)) h2).1] at a2
    rcases a1 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases a2 with ⟨b3, b4⟩ | ⟨b3, b4⟩
    · refine D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ?_ b2 b4)
      rw [← D.column T₁ q1]; exact tms.onCol (D.inner T₁ q1).foll
    · linarith
    · linarith
    · exact D.ne (not_own_one (D.lead 0).1 (D.lead' 0).1 b2 b4)
  have level : ∀ τ, m ≤ τ → τ ≤ s → Level r α c e X z' τ := fun τ a1 a2 i a y b1 b2 b3 => by
    obtain ⟨⟨L, K, -⟩, -⟩ := run τ (by omega) (by omega)
    obtain ⟨j, j1, -, ⟨j2, j3⟩, j4⟩ := (K.reads P D n8 b3 b1 b2).free
    rw [← j4, (fix j j1 j2 j3 τ ((um j).trans a1) a2).1, rows j j1 j2 j3]
  -- the two callers are in the band
  have band : ∀ {q τ₀ τ₁}, IsFol r α c q → m ≤ τ₀ → τ₀ ≤ τ₁ → τ₁ ≤ s → py r α c X q τ₀ = px r α c X q τ₀ → z' - 1 / 4 ≤ px r α c X q τ₁ → px r α c X q τ₁ ≤ z' → Band r α c X z' q s := by
    intro q τ₀ τ₁ hq a1 a2 a3 a4 a5 a6
    have F : ∀ τ, τ₀ ≤ τ → τ ≤ s → py r α c X q τ = px r α c X q τ ∨ Band r α c X z' q τ ∨ Lost r α c X z' q τ := by
      intro τ b1
      induction τ, b1 using Nat.le_induction with
      | base => exact fun _ => .inl a4
      | succ τ b1 ih => exact fun b2 => ((run τ (by omega) (by omega)).flag P O n8 (by omega) (level τ (by omega) (by omega)) hq).2 (ih (by omega))
    have B : Band r α c X z' q τ₁ := by
      rcases F τ₁ a2 a3 with h | h | h
      · exact ⟨⟨a5, a6⟩, by rw [h]; exact a5, by rw [h]; exact a6⟩
      · exact h
      · linarith [h.1]
    have G : ∀ τ, τ₁ ≤ τ → τ ≤ s → Band r α c X z' q τ := by
      intro τ b1
      induction τ, b1 using Nat.le_induction with
      | base => exact fun _ => B
      | succ τ b1 ih => exact fun b2 => ((run τ (by omega) (by omega)).flag P O n8 (by omega) (level τ (by omega) (by omega)) hq).1 (ih (by omega))
    exact G s a3 le_rfl
  have Bg := band P.fol.1 v1 v2 h1 v3 (V₁.near g P.fol.1).1 V₁.low
  have Bh := band P.fol.2 v1' v2' h2 v3' (V₂.near h P.fol.2).1 V₂.low
  -- the leaders
  obtain ⟨-, Sd⟩ := run s (by omega) sT
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have nohome : ∀ τ, t ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ a1 a2 => by
    obtain ⟨⟨L, K, -⟩, -⟩ := run τ a1 a2
    exact K.no_home P D
  obtain ⟨s', ⟨u', E₁, hu'⟩, E₂⟩ := epochs_add 1 hE
  have hu' : u' ≤ s' := hu'
  have few : N + 2 ≤ SevenHaltSix.haltEpochs J N (SevenStartEnds.size δ w.1) := by unfold SevenHaltSix.haltEpochs; omega
  have ms : t ≤ s := by omega
  have out : ¬ 0 < offs b (tgt r α c s l).1 := fun h => by
    obtain ⟨x, x1, x2, -, x3, x4⟩ := SevenLooseCut.next_look D E₁ l
    exact O.symm.outside_end hB0 (fun t ht => (hR t ht).symm) (s := x) ⟨by rw [x3]; exact h, by rw [x4]; exact h⟩ (fun τ a1 a2 => nohome τ (by omega) a2) (by linarith) (epochs_fewer (epochs_earlier (by omega) E₂) few)
  have out' : ¬ 0 < offs b' (tgt r α c s l').1 := fun h => by
    obtain ⟨x, x1, x2, -, x3, x4⟩ := SevenLooseCut.next_look D E₁ l'
    exact O.outside_end hB0 hR (s := x) ⟨by rw [x3]; exact h, by rw [x4]; exact h⟩ (fun τ a1 a2 => nohome τ (by omega) a2) (by linarith) (epochs_fewer (epochs_earlier (by omega) E₂) few)
  obtain ⟨k, ⟨k1, k2, k3⟩, -⟩ := V₁.free D n8
  have hk : (plc r α c s k).2 ≤ X + z' := by
    have := rows k k1 k2 k3
    rw [px_eq] at this
    linarith [rank_pos k]
  have top : ∀ p, SevenLooseBreak.Rel r α c (H + 4 * (palette w.1.col).card + 5) p s → (tgt r α c s p).2 ≤ X + z' + (H + 4 * (palette w.1.col).card + 5) := fun p h => by
    linarith [(h k (D.inner s k1)).2.1]
  have tm : Team (plc r α c s) w.1.col e := team_le D fun β p hp => by rw [home β p hp, offs_self]
  have fit : ∀ q, IsFol r α c q → Fit w.1.col (plc r α c s) q (px r α c X q s - z') ∧ Fit w.1.col (plc r α c s) q (py r α c X q s - z') := fun q hq => by
    by_cases q1 : q = g
    · subst q1
      exact ⟨P.fit_g D tm (by linarith [Bg.1.1]) (by linarith [Bg.1.2]), P.fit_g D tm (by linarith [Bg.2.1]) (by linarith [Bg.2.2])⟩
    by_cases q2 : q = h
    · subst q2
      exact ⟨P.symm.fit_g D.symm tm (by linarith [Bh.1.1]) (by linarith [Bh.1.2]), P.symm.fit_g D.symm tm (by linarith [Bh.2.1]) (by linarith [Bh.2.2])⟩
    · have e1 := rows q hq q1 q2
      have e2 := (fix q hq q1 q2 s ((um q).trans (by omega)) le_rfl).2.trans e1
      rw [e1, e2, sub_self]; exact ⟨.zero, .zero⟩
  suffices hO : ∃ u ≤ T, Over r α c u by
    obtain ⟨x, x1, x2⟩ := hO
    exact O.opn x x1 x2
  refine SevenHaltSix.over_of_fit (Ξ := X + z') (R := H + 4 * (palette w.1.col).card + 5) (t := s) (T := T) (J := J) (N := N) D (by omega) O.frame hH (by linarith) (by linarith) (fun p hp => by
      rcases hp with rfl | rfl
      exacts [⟨g, P.fol.1, P.hue.1⟩, ⟨h, P.fol.2, P.hue.2⟩]) (fun β p hp => ?_) (fun q hq => ?_) (epochs_earlier (by have := E₁.1; omega) E₂)
  · refine ⟨home β p hp, ?_⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨SevenHaltSix.base_of_offs D.b0 (le_antisymm (not_lt.1 out) Sd.1.2), top _ (hR s sT).1⟩
    · exact ⟨SevenHaltSix.base_of_offs D.b0' (le_antisymm (not_lt.1 out') Sd.2.2), top _ (hR s sT).2⟩
  · have hq : IsFol r α c q := D.inner 0 hq
    have e1 : (tgt r α c s q).2 - rowOf w.1.col (X + z') q = py r α c X q s - z' := by rw [py_eq]; unfold rowOf row; ring
    rw [gap_px, e1]
    exact fit q hq

/-! ## 8. The first case of `HomeState` -/

/-- The epochs in which the first case ends. -/
def firstEpochs (J N S : ℕ) : ℕ := 1 + (1 + (darkEpochs J N + (1 + SevenHaltSix.haltEpochs J N S)))

/-- **From the state `Keep` at `L = 0`** the start is over in time. -/
theorem track_ends {o : Option (Fin w.1.n)} (P : FirstPair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (start : ∀ u : Fin w.1.n → ℕ, (∀ q, t ≤ u q ∧ py r α c X q (u q) = px r α c X q (u q)) → Track r α c b b' l l' g h X u o t)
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
  have run := (start u fun q => ⟨u1 q, u3 q⟩).run P O n8 u3
  have O' : Opn r α c e b b' l l' T' := ⟨D, O.frame, fun x hx => O.opn x (hx.trans TT)⟩
  obtain ⟨k, y, k1, k2, k3⟩ := track_low (s := s) (T := T') (fun τ a1 a2 => run τ a1 (a2.trans TT)) P O' n8 (fun q => ⟨(hu q).1, (hu q).2.trans (by omega)⟩) (by omega) sT
  have nohome : ∀ τ, s ≤ τ → τ ≤ T' → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ a1 a2 => by
    obtain ⟨⟨L, K, -⟩, -⟩ := run τ (by omega) (by omega)
    exact K.no_home P D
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
  exact track_seen (s := max T₁ T₂) run P O n8 hH hN hJ hu ⟨⟨v1, by omega⟩, v3⟩ ⟨⟨v1', by omega⟩, v3'⟩ (le_max_left _ _) (le_max_right _ _) (by omega) a3 b3 (epochs_earlier (max_le a2 b2) hE)

/-- A follower that is as close to a base as one of its half is in this half. -/
theorem own_of_close (D : Duo r α c e b b' l l') (tm : Team (plc r α c τ) w.1.col e) (hf : IsFol r α c f) (hw : Own b' (plc r α c τ f).1) (hc : |(plc r α c τ h).1 - b'| ≤ |(plc r α c τ f).1 - b'|) : Own b' (plc r α c τ h).1 := by
  have h1 := onCol_abs (tm.onCol (D.inner τ hf).foll)
  have h2 := SevenRowGroups.half_pos D.n5
  unfold Own at hw ⊢
  rcases (base_even D.even).1 (D.lead' τ).1 with h3 | h3
  · rw [h3] at hw hc ⊢
    have h4 : 0 ≤ (plc r α c τ f).1 := nonneg_of_mul_nonneg_left hw h2
    rw [abs_of_nonpos (by linarith [(abs_le.1 h1).2] : (plc r α c τ f).1 - half w.1.n ≤ 0)] at hc
    exact mul_nonneg (by linarith [(abs_le.1 hc).1]) h2.le
  · rw [h3] at hw hc ⊢
    have h4 : (plc r α c τ f).1 ≤ 0 := by nlinarith
    rw [abs_of_nonneg (by linarith [(abs_le.1 h1).1] : 0 ≤ (plc r α c τ f).1 - -half w.1.n)] at hc
    nlinarith [(abs_le.1 hc).2]

/-- **The first case, leaders of different colours: the start is over in time.** -/
theorem homeFirst_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (S : HomeState r α c b b' l l' g a X t) (ag : a = w.1.col g) (ne : w.1.col l ≠ w.1.col l')
    (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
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
  have P : FirstPair r α c b b' l l' g h := by
    refine ⟨ne, ⟨hg, hh.1⟩, ⟨cg, hh.2⟩, ⟨by rw [← D.column t hg]; exact (mem_half.1 S.half).2, ?_⟩, fun k hk ck => ?_, fun k hk ck => hmin k ⟨hk, ck⟩⟩
    · rw [← D.column t hh.1]
      refine own_of_close D tm ff (mem_half.1 hf).2 ?_
      rw [D.column t hh.1, D.column t ff]; exact hmin f ⟨ff, cf⟩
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
  have o1 : offs b (plc r α c t l).1 = 0 ∧ offs b (tgt r α c t l).1 = 0 := by
    rw [(home b l (D.lead t)).1, (home b l (D.lead t)).2]; exact ⟨offs_self b, offs_self b⟩
  have o2 : offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0 := by
    rw [(home b' l' (D.lead' t)).1, (home b' l' (D.lead' t)).2]; exact ⟨offs_self b', offs_self b'⟩
  have hang : Hangs r α c X 0 g t := ⟨0, ⟨le_rfl, by norm_num⟩, by unfold Band; rw [rest (D.look call.2.1).1, xg]; norm_num⟩
  refine track_ends (o := if f = h then none else some f) P O n8 hH hN hJ (fun u hu => ⟨⟨0, ⟨hang, fun q h1 h2 _ => .inl (falls hu q h1 h2), fun ho => ?_, fun f' ho => ?_⟩, fun q h1 h2 h3 h4 => .inl ?_, fun _ => ⟨g, fun q h1 h2 h3 _ h4 => ?_⟩⟩, ⟨o1.1.ge, o1.2.ge⟩, o2.1.ge, o2.2.ge⟩) hE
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
      have fg : f ≠ g := fun e' => ne (cg.symm.trans (e' ▸ cf))
      have h1 := (places f ff fg).resolve_right fun h => fh h.2
      exact ⟨⟨ff, fh, cf, by rw [← D.column t ff]; exact (mem_half.1 hf).2⟩, rfl, ⟨h1, (rest rf).trans h1⟩, .inl (falls hu h hh.1 hg')⟩
  all_goals
    have h5 := le_antisymm h4 (hu q).1
    intro s h6 h7
    obtain rfl : s = t := by omega
    exact ⟨rfl, (falls hu q h1 h2).2.2 h4⟩

/-! ## 9. The new residual -/

/-- **What is left of `HomeNextLeft`**: both leaders have the colour `a` that `g` reads, in both cases; in the second case `NextState` holds. -/
def HomeFirstLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  HomeNextWith r α c b b' l l' (fun p p' g a X t => NextState r α c p p' g a X t ∧ w.1.col p = a ∧ w.1.col p' = a) s T

/-- **Containment**: the new residual implies the one of task 7931. -/
theorem HomeFirstLeft.old (h : HomeFirstLeft r α c b b' l l' s T) : HomeNextLeft r α c b b' l l' s T := by
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  exact ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- In the new residual the leaders have one colour. -/
theorem HomeFirstLeft.one_colour (h : HomeFirstLeft r α c b b' l l' s T) : w.1.col l = w.1.col l' := by
  obtain ⟨t, -, -, -, -, -, g, a, X, -, -, -, ⟨-, -, -, h1, h2⟩ | ⟨-, -, -, h1, h2⟩⟩ := h
  exacts [h1.trans h2.symm, h2.trans h1.symm]

/-- `HomeNextLeft` with enough epochs after it: the start is over in time, or the new residual holds. -/
theorem homeFirst_of_next (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) {T' : ℕ}
    (h : HomeNextLeft r α c b b' l l' s T') (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) T' T) : (∃ u ≤ T, Over r α c u) ∨ HomeFirstLeft r α c b b' l l' s T' := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  have hE := epochs_earlier h2 hE
  refine .inr ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, ?_⟩
  rcases h9 with ⟨S, F, Q⟩ | ⟨S, F, Q⟩
  · refine .inl ⟨S, F, Q, ?_⟩
    by_cases ag : a = w.1.col g
    · have := not_not.1 fun ne => homeFirst_ends O n8 hH hN hJ h5 h6 S ag ne hE
      exact ⟨S.led.symm, this.symm.trans S.led.symm⟩
    · exact (Q ag).1
  · refine .inr ⟨S, F, Q, ?_⟩
    by_cases ag : a = w.1.col g
    · have := not_not.1 fun ne => homeFirst_ends O.symm n8 hH.symm hN hJ h5 h6 S ag ne hE
      exact ⟨S.led.symm, this.symm.trans S.led.symm⟩
    · exact (Q ag).1

/-- The epochs of `over_or_homeFirst`. -/
def homeFirstEpochs (n κ : ℕ) (ρ H : ℝ) (J N : ℕ) (S : ℕ) : ℕ := homeNextEpochs n κ ρ H J N S + firstEpochs J N S

/-- **From a rest, eight robots, the class `HomeLed`**: the start is over in time, or `LeaderLeft`, or `HomeFirstLeft`. -/
theorem over_or_homeFirst (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (hE : r.EpochsBetween (homeFirstEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ HomeFirstLeft r α c b b' l l' s T := by
  obtain ⟨T', h1, h2⟩ := epochs_add _ hE
  have hT := epochs_le h2
  rcases over_or_homeNext D n8 hF hH hN hJ K W h1 with ⟨u, h3, h4⟩ | ⟨t, h3, h4, h5⟩ | h3
  · exact .inl ⟨u, h3.trans hT, h4⟩
  · exact .inr (.inl ⟨t, h3, h4.trans hT, h5⟩)
  · refine (homeFirst_of_next D n8.ge hF hH hN hJ h3 h2).imp id fun h => .inr ?_
    obtain ⟨t, h3, h4, h5⟩ := h
    exact ⟨t, h3, h4.trans hT, h5⟩

/-- **Leaders of different colours**, from a rest, eight robots, the class `HomeLed`: the start is over in time, or `LeaderLeft`. -/
theorem over_or_leader_of_colours (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (ne : w.1.col l ≠ w.1.col l') (hE : r.EpochsBetween (homeFirstEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T :=
  (over_or_homeFirst D n8 hF hH hN hJ K W hE).imp id fun h => h.resolve_right fun h => ne h.one_colour

end SevenLastManyEightHomeFirst

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
