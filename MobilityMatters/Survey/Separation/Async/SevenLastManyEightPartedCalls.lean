module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightParted

/-!
# Even teams, C1 with three or more colours: the five cases at the first departure, and a waiting follower is called in time

Hub task 7892, after 7878 (`SevenLastManyEightParted.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.  The five cases of task 7878 are a theorem.  Cases 3 (3a, 3b and 3c alike) and, for every follower that waits,
4 come in time to one state, a call of the waiting follower in a service that fits.  None of 3a, 3b, 3c is closed: what follows the call is open, so the join keeps an alternative.**

## The result, inside `Cast`

At `v`, the first departure, robots of a set `O` are on the way from the common height `Ξ` to old targets (`PartedState`, `PartedOff` of task 7878).

* **Five cases** (`partedCalls_five`, item 1).  1: the team is girt at no `θ > H - 1/4`.  2: nobody stays above.  3: a follower `g` has left downwards, one stays above it, and `PartedCalls` holds for its leader.  4: a follower has left
  upwards.  5: the one follower that is not plain has left, with a target at most `1/2` above its row.
* **A waiting follower is called in time** (`PartedCallsWait.called`).  Let `j` be, with its target, more than `1/2` above its row for `Ξ`, with another follower above it, in a team girt at `θ > Ξ - 1/2`.  Then the start is over within `restEpochs`
  epochs, or in this time the leader `l'` of `j` stands on a signal point for `j` while a service fits (`PartedCallsSeen`, a condition on the places at one time).  **Of the place of `l'` only this is assumed: it is, with its target, at most `1/10` above `Ξ`** (at a departure it always is, `PartedOff.low`), so 3a, 3b and 3c are one case.  Up to the
  call all other followers, of both halves, keep their targets.
* **At the call the half of `j` is in service**: all others of the half are on the level `Y` or on their true rows for `Y`, the nearer ones on their rows.  If the team is girt without `j`, the rank read is at least that of `j`; so for the last
  colour `a`, the colour of 3c, it is the true one (`PartedCallsSeen.true_rank`).
* **Two waiting followers in one half** end the start (`PartedCallsWait.skip`), under the same conditions, if one follower is above the farther of the two.  So in 3b and 3c the nearer follower `f` on whose ray the leader is, is not, with its target,
  more than `1/2` above its row (`PartedCallsThree.read`).

## The proof

* A service that fits, with `j` shown in its true colour, does not have `j` on its level (a follower is above it), nor on its row (the level is less than `1/2` above `Ξ`, by the reach of the leader).  So its leader is on its true signal point.
* One point is a signal for one column only.  So no other follower of the half gets a signal then, and all others of the half are on the level or on their rows.
* If a view fits to a robot outside the half, that is a call of `j`.  If it fits to `j` itself, `j` reads a rank `q` at a level `Y ≥ θ` (`partedCalls_level`); for `q` under its own rank it stays more than `1/2` above its row, so it goes on
  waiting.  Its target then changes, so the team must be girt without it.
* Without a call `l'` has no good view, the others rest after one epoch, and `SevenLastAloneAfter.dark_over` ends the start.

**By hand, with no theorem.**  In 3a the call can be there at `v` already, so there the result only describes the state.  After a call of the true rank `j` can go to its row, and the state is in order if the other half is, and all targets fit; a leader
that has dropped from its ray, or an old target in the other half, can prevent this.  After a call of a higher rank `j` goes under its own row.  No run was searched for this file, and no run that reaches `PartedCallsLeft` is known to us.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `O : Opn` or `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what
has it is a step of a proof by contradiction, and `False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are
`hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Wait* is `W : PartedCallsWait`.  *Off* is `V : PartedOff` at `v` with the set `O`, *State* is `P : PartedState` at `v`.
*Girt* is `hθ : H - 1/4 < θ` with `G : LooseGuards` at `v`.  *Team* is `tm : Team`.  *Height* is `hΞ : Ξ ≤ H + 1/4`.  *Fit* is `hS`: a service fits the places for the shown colours `cc`.  *No call* is `no : ¬ PartedCallsHit` at `t`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`partedCalls_five`** | Duo, Cast, State, Off | PROVED here, one state |
| **`PartedCallsWait.called`** | Open, Low, Sizes, Cast, Wait at `s`, `restEpochs` epochs | PROVED here, over time |
| **`PartedCallsWait.skip`** | the same, and `mk`, `nk`, `up` (`k`, nearer in the half, is with its target more than `1/2` above its row) | PROVED here, over time: `False` |
| **`partedCalls_rest`** | Open, Low, Sizes, Cast, State, Off, Height, `restEpochs` epochs from `v` | PROVED here, over time: `PartedCallsRest` |
| **`partedCalls_over_or`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `PartedCallsLeft` |
| **`partedCalls_over_or_never`** | Duo, `8 ≤ n`, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `PartedCallsLeft` are OPEN |
| `PartedCallsThree.read` | Duo, Off, `hp` (`p` leads `β`), `h : PartedCallsThree`, `L : PartedCallsLater` | PROVED here |
| `PartedCallsSeen.true_rank` | Duo, Cast, `S : PartedCallsSeen` for a rank at least that of `j`, `ja` (`j` has the colour `a`) | PROVED here, one state |
| `partedCalls_later`, `partedCalls_later_both` | Open, Low, Sizes, Cast, Off, Height, Girt, `hj` (`PartedCallsHigh`), `ab` (a follower stays above `j`), `restEpochs` epochs from `v`; for the second `hp` | PROVED here, over time |
| `PartedCallsWait.next`, `PartedCallsWait.foll` | Open, `t ≤ T`, Cast, Wait, No call; for the second `hi` (a follower) | PROVED here, one event |
| `PartedCallsWait.blind` | Duo, Cast, Wait, No call | PROVED here, one state |
| `PartedCallsWait.hit` | Duo, Wait, Team, Fit, `hi` (`i` is no follower of the half), `hc`, `cf` (the shown colours are colours of the team, and right for all followers but `i`) | PROVED here, one state |
| `PartedCallsWait.true_call` | Duo, Wait, Team, Fit, `cj` (the shown colour of `j` is right) | PROVED here, one state |
| `partedCalls_reach` | Team, `ho` (even), `hl` (`l'` leads `b'`), `hc`, `hI` (a service fits) | PROVED here, one state |
| `partedCalls_level` | the same, `hj` (`j` in the half), `h1`, `h2`, `hs` (the leader is on a signal point for `j`) | PROVED here, one state |
| `PartedCallsSpare.guards` | `h : PartedCallsSpare` | PROVED here, one state |
| `PartedCallsLeft.parted` | `h : PartedCallsLeft` | PROVED here: it implies `PartedLeft` |
| `PartedCallsSpare`, `PartedCallsWait`, `PartedCallsSeen`, `PartedCallsHit`, `PartedCallsLead`, `PartedCallsOver`, `PartedCallsHigh`, `PartedCallsDown`, `PartedCallsTwo`, `PartedCallsThree`, `PartedCallsFour`, `PartedCallsFive`, `PartedCallsLater`, `PartedCallsRest`, `PartedCallsLeft` | | DEFINED |
| `PartedCallsLeft` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks`, `OldMove`, `PartedCallsLeft` or a `PartedCallsWait` is given in Lean.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`PartedCallsLeft`.**  At the first departure `v` one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it** (3a, 3b, 3c).  In time its leader calls it, in a fitting service; what follows the call is open:
     the target of the leader at the call, the other half, and other old targets; a rank above that of `g`, if `g` has a lower colour; any rank, if the team is not girt without `g` at `v`;
  4. **a follower has left upwards**: if another follower waits at `Ξ` or lower, more than `1/2` above its row, it is called in time as in 3, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
* So `partedCalls_over_or` and `partedCalls_over_or_never` keep an alternative.  Its cases 3 and 4 speak of a time `u` after `v`, up to `T`: `PartedCallsSeen` is a condition on the places at `u` alone, but not on the targets.
* `PartedCallsLeft` does not repeat the conditions of `OldLoose` on times after `t`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `partedCalls_over_or_never` says nothing about it.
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

namespace SevenLastManyEightPartedCalls

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix offs_inj)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point ne_zero)
open SevenLastPairLost (sig_polar)
open SevenLastBadInside (Shown reach_ge)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Foe Kin Cast Sides Sinks mix_ge mix_le)
open SevenLastManyEightAligned (Tops)
open SevenLastManyEightCalls (UnderLine callEpochs)
open SevenLastManyEightMove (GirtX no_rows_near plc_ge cast_last cast_hues shown_eq over_or_loose over_or_never_loose)
open SevenLastManyEightLoose
open SevenLastManyEightParted

/-! ## 1. Fitting services over a waiting follower -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b' v X Y : ℝ} {l' j : Fin n} {c : Fin n → Fin m} {q : ℕ}

/-- **In a service view the leader is at most `1/3` from the point `(b', X)`** of its base column at the level. -/
theorem partedCalls_reach (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hc : ∀ j, c j ∈ palette col) (hI : InService n (palette col) (Shown x c v) X) :
    (offs b' (x l').1) ^ 2 + (X + v - (x l').2) ^ 2 ≤ 1 / 9 := by
  have hb := ne_zero tm.n5 ho hl.1
  rcases hI.2.2 b' hl.1 _ (Shown.mem l') hl.2 with h | ⟨y, hy, hw, oy, ⟨s, s0, s1', e1, e2⟩, -⟩
  · have h1 : (x l').1 = b' := (Prod.ext_iff.1 h).1
    have h2 : (x l').2 - v = X := (Prod.ext_iff.1 h).2
    rw [h1, SevenOver.offs_self, show X + v - (x l').2 = 0 by linarith]; norm_num
  obtain ⟨j, rfl⟩ := Shown.ex hy
  obtain ⟨-, -, -, t4⟩ := sig_point (Ξ := X) tm.n5 ho hl.1 (tm.onCol hw) oy hw (rk_pos (hc j)) (rk_le (palette col) (c j))
  have e1 : (x l').1 - b' = s * ((sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).1 - b') := e1
  have e2 : (x l').2 - v - X = s * ((sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).2 - X) := e2
  have e3 : offs b' (x l').1 = s * offs b' (sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).1 := by
    have h3 : (x l').1 = b' + s * ((sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).1 - b') := by linarith
    rw [h3, offs_mix hb, SevenOver.offs_self]; ring
  have e4 : X + v - (x l').2 = s * (X - (sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).2) := by linarith
  have e5 : (offs b' (x l').1) ^ 2 + (X + v - (x l').2) ^ 2 = s ^ 2 * (1 / 9) := by rw [e3, e4, ← t4]; ring
  rw [e5]; nlinarith

/-- **A leader on a signal point of the level `Y`, seen in a service of the level `X`**: `X ≤ Y`. -/
theorem partedCalls_level (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hc : ∀ j, c j ∈ palette col) (hI : InService n (palette col) (Shown x c v) X)
    (hj : Foll n (x j).1 ∧ Own b' (x j).1) (h1 : 1 ≤ q) (h2 : q ≤ (palette col).card) (hs : x l' = sig n (palette col).card b' Y (x j).1 q) : X + v ≤ Y := by
  have h3 := partedCalls_reach tm ho hl hc hI
  obtain ⟨-, s2, -, s4⟩ := sig_point (Ξ := Y) tm.n5 ho hl.1 (tm.onCol hj.1) hj.2 hj.1 h1 h2
  rw [← hs] at s2 s4
  nlinarith

end places

/-! ## 2. Runs: until its leader calls it, a waiting follower blocks everything -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ A B θ ζ β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g j p : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v u q₀ : ℕ} {O : Finset (Fin w.1.n)}

/-- **The team is girt at `θ` without `j`**: as `LooseGuards`, and none of the two followers is `j`. -/
def PartedCallsSpare (r : SepERun (axesAt δ) program w.1 w.junk) (α c θ : ℝ) (a : Fin w.1.m) (j : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ i, ∃ k k', ((Inner w.1.n (plc r α c 0 k).1 ∧ θ ≤ (plc r α c t k).2 ∧ θ ≤ (tgt r α c t k).2) ∧ Inner w.1.n (plc r α c 0 k').1 ∧ θ ≤ (plc r α c t k').2 ∧ θ ≤ (tgt r α c t k').2) ∧
    (k ≠ i ∧ k' ≠ i) ∧ (k ≠ j ∧ k' ≠ j) ∧ (w.1.col k = a ∨ w.1.col k ≠ w.1.col k')

/-- **The follower `j` waits**, places and targets: it is at most at `A` and more than `1/2` above its row for `Ξ`; another follower, of either half, is at `B > A` or higher; the leader of the half of `j` is at most `1/10` above
`Ξ`; the team is girt at `θ > Ξ - 1/2`, with all followers less than `1/2` above `θ`.  Nothing is said of where the leader is.  The number `q₀` is at most the rank of `j`; if it is more than `1`, the team is girt without `j`. -/
structure PartedCallsWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ A B θ ζ : ℝ) (a : Fin w.1.m) (l' j : Fin w.1.n) (q₀ t : ℕ) : Prop where
  wait : Mate r α c b' j ∧ ((plc r α c t j).2 ≤ A ∧ (tgt r α c t j).2 ≤ A) ∧ rowOf w.1.col Ξ j + 1 / 2 < (plc r α c t j).2 ∧ rowOf w.1.col Ξ j + 1 / 2 < (tgt r α c t j).2
  above : ∃ h, Inner w.1.n (plc r α c 0 h).1 ∧ B ≤ (plc r α c t h).2 ∧ B ≤ (tgt r α c t h).2
  lt : A < B
  low : (plc r α c t l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c t l').2 ≤ Ξ + 1 / 10
  band : ∀ g, Inner w.1.n (plc r α c 0 g).1 → (Ξ - (palette w.1.col).card - 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ ζ) ∧
    Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ ζ
  thin : ζ < θ + 1 / 2
  high : Ξ - 1 / 2 < θ
  guard : LooseGuards r α c θ a t
  rank : q₀ ≤ rk (palette w.1.col) (w.1.col j)
  spare : q₀ ≤ 1 ∨ PartedCallsSpare r α c θ a j t

/-- **The call of `j`**, places at the one time `t`: the leader `l'` is on the signal point for `j` of a level `Y < Ξ + 1/2` and a rank `q ≥ q₀`; every other follower of the half is at `Y` or on its row for `Y`, the nearer ones on
their rows; no follower of the team is above `Y`; and a service fits the whole team, for the true colours of all followers but at most one robot `i`: `i` is `j`, or it is no follower of this half, and then `q` is the rank of `j`. -/
structure PartedCallsSeen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' j : Fin w.1.n) (q₀ t : ℕ) (Y : ℝ) (q : ℕ) : Prop where
  rank : q₀ ≤ q ∧ 1 ≤ q ∧ q ≤ (palette w.1.col).card
  spot : plc r α c t l' = sig w.1.n (palette w.1.col).card b' Y (plc r α c 0 j).1 q
  half : ∀ f, Mate r α c b' f → f ≠ j → (plc r α c t f).2 = Y ∨ (plc r α c t f).2 = rowOf w.1.col Y f
  near : ∀ f, Mate r α c b' f → |(plc r α c 0 f).1 - b'| < |(plc r α c 0 j).1 - b'| → (plc r α c t f).2 = rowOf w.1.col Y f
  top : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 ≤ Y
  low : Y < Ξ + 1 / 2
  fits : ∃ i cc V X, ((∀ f, cc f ∈ palette w.1.col) ∧ ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) ∧ InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∧ X + V ≤ Y ∧
    (i = j ∨ (¬ Mate r α c b' i ∧ Y = X + V ∧ q = rk (palette w.1.col) (w.1.col j)))

/-- The leader `l'` calls `j` at `t`, for some level and some rank `q ≥ q₀`. -/
def PartedCallsHit (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' j : Fin w.1.n) (q₀ t : ℕ) : Prop := ∃ Y q, PartedCallsSeen r α c b' Ξ l' j q₀ t Y q

/-- **For the last colour a call for a rank at least its own is the true call**: `j` is read with its own rank `κ`. -/
theorem PartedCallsSeen.true_rank (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) {Y : ℝ} {q : ℕ} (S : PartedCallsSeen r α c b' Ξ l' j (rk (palette w.1.col) (w.1.col j)) t Y q)
    (ja : w.1.col j = a) : q = rk (palette w.1.col) (w.1.col j) :=
  le_antisymm (by rw [ja, parted_cast_top D C]; exact S.rank.2.2) S.rank.1

theorem PartedCallsSpare.guards (h : PartedCallsSpare r α c θ a j t) : LooseGuards r α c θ a t := fun i => by
  obtain ⟨k, k', h1, h2, -, h3⟩ := h i
  exact ⟨k, k', h1, h2, h3⟩

/-- **A service that fits over a waiting `j`**, `j` shown with its true colour: its level is in the range, and the leader is on the true signal point for `j`. -/
theorem PartedCallsWait.true_call (D : Duo r α c e b b' l l') (W : PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ t) (tm : Team (plc r α c t) w.1.col e)
    {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ} (cj : cc j = w.1.col j) (hS : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) :
    plc r α c t l' = sig w.1.n (palette w.1.col).card b' (X + V) (plc r α c t j).1 (rk (palette w.1.col) (w.1.col j)) := by
  have hj := W.wait.1.at D t
  obtain ⟨h, hh, h1, -⟩ := W.above
  have a1 := foll_le (D.inner t hh).foll (.inl hS)
  have a2 : X - 1 / 3 ≤ (plc r α c t l').2 - V := reach_ge (hS.2.2 b' (D.lead' t).1 _ (Shown.mem l') (D.lead' t).2)
  have a3 := W.low.1
  have a4 := W.wait.2.1.1
  have a5 := W.lt
  rcases svc_any tm (D.lead' t) hj.1.foll hj.2 hS with k | k | ⟨-, k⟩
  · linarith
  · have h4 : (plc r α c t j).2 = X + V - ((rk (palette w.1.col) (cc j) : ℝ) + 1 / 2) := k
    have h5 : Ξ - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2) + 1 / 2 < (plc r α c t j).2 := W.wait.2.2.1
    rw [cj] at h4; linarith
  · rw [cj] at k; exact k

/-- **A fitting service is a call of `j`**, unless the one robot `i` of unknown colour is a follower of the half. -/
theorem PartedCallsWait.hit (D : Duo r α c e b b' l l') (W : PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ t) (tm : Team (plc r α c t) w.1.col e) {i : Fin w.1.n} (hi : ¬ Mate r α c b' i)
    {cc : Fin w.1.n → Fin w.1.m} (hc : ∀ f, cc f ∈ palette w.1.col) (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) {V X : ℝ}
    (hS : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) : PartedCallsHit r α c b' Ξ l' j q₀ t := by
  have ne : ∀ {f}, Mate r α c b' f → f ≠ i := fun hf h => hi (h ▸ hf)
  have mj := W.wait.1
  have hj := mj.at D t
  have cs : ∀ {f}, Mate r α c b' f → cc f = w.1.col f := fun hf => cf _ (ne hf) (hf.at D t).1.foll
  have k := W.true_call D tm (cs mj) hS
  have k1 := rk_pos (mem_palette w.1.col j)
  have k2 := rk_le (palette w.1.col) (w.1.col j)
  have a2 : X - 1 / 3 ≤ (plc r α c t l').2 - V := reach_ge (hS.2.2 b' (D.lead' t).1 _ (Shown.mem l') (D.lead' t).2)
  refine ⟨X + V, _, ⟨W.rank, k1, k2⟩, by rw [← D.column t mj.1]; exact k, fun f hf fj => ?_, fun f hf nf => ?_, fun f hf => by linarith [foll_le (D.inner t hf).foll (.inl hS)], by linarith [W.low.1],
    i, cc, V, X, ⟨hc, cf⟩, hS, le_rfl, .inr ⟨hi, rfl, rfl⟩⟩
  · have hf' := hf.at D t
    rcases svc_any tm (D.lead' t) hf'.1.foll hf'.2 hS with h | h | ⟨-, h⟩
    · exact .inl h
    · rw [cs hf] at h; exact .inr h
    · exact (fj (tm.foll_inj hf'.1.foll hj.1.foll (one_signal (D.lead' t).1 (tm.onCol hf'.1.foll) (tm.onCol hj.1.foll) hf'.2 hj.2 hf'.1.foll hj.1.foll (rk_pos (hc f)) (rk_le _ _) k1 k2 (h.symm.trans k)).2)).elim
  · have hf' := hf.at D t
    have h := near_rows tm D.even hc (D.lead' t) hj.1.foll hj.2 k1 k2 k hf'.1.foll hf'.2 (by rw [D.column t hf.1, D.column t mj.1]; exact nf) hS
    rw [cs hf] at h; exact h

/-- **No call of `j`, then no good view of its leader**, and no homecoming. -/
theorem PartedCallsWait.blind (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ t) (no : ¬ PartedCallsHit r α c b' Ξ l' j q₀ t) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := by
  constructor
  · rintro ⟨H', h1, -⟩
    obtain ⟨h, hh, h2, -⟩ := W.above
    linarith [h1 j (W.wait.1.at D t).1, h1 h (D.inner t hh), W.wait.2.1.1, W.lt]
  intro hS
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  obtain ⟨d, hd, -, X, h⟩ := hS
  rw [← shown_eq] at h
  have hc : ∀ j, (if j = l' then d else w.1.col j) ∈ palette w.1.col := fun j => by split_ifs; exacts [hd, mem_palette _ _]
  have cf : ∀ f, f ≠ l' → Foll w.1.n (plc r α c t f).1 → (if f = l' then d else w.1.col f) = w.1.col f := fun f hf _ => ite_eq_right hf
  rcases h with h | h
  · exact no (W.hit D tm (fun h => (parted_not_lead D h.1).2 rfl) hc cf h)
  · exact final_shut (i := l') (W.guard.at D) (fun f hf => (W.band f (D.inner 0 (inner_of tm hf))).1.2) W.thin (cast_last D tm C) (cast_hues D C t) cf h

/-- **One event for a follower `i`, if `j` is not called**: it keeps its target; or it is `j`, read a rank under `q₀`, and stays more than `1/2` above its row. -/
theorem PartedCallsWait.foll (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (W : PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ t) (no : ¬ PartedCallsHit r α c b' Ξ l' j q₀ t)
    {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) : tgt r α c (t + 1) i = tgt r α c t i ∨
      (i = j ∧ PartedCallsSpare r α c θ a j t ∧ rowOf w.1.col Ξ j + 1 / 2 < (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c t j).2) := by
  have D := O.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact .inl e2
  rw [e0]
  by_cases h : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := h
    exact .inl (SevenLastMono.out_stay O ht hi' hT hp h)
  have ins : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => h ⟨β, p, hp, h1⟩
  have tm := team_le D ins
  have hW := O.no_wait ht
  have hB := W.blind D C no
  have ceil : ∀ f, Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≤ ζ := fun f hf => (W.band f (D.inner 0 (inner_of tm hf))).1.2
  rcases SevenLastBadInside.gate tm hW hB.1 hi'.foll hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact .inl h
  rcases hS with hS | hS
  swap
  · exact (final_shut (i := i) (W.guard.at D) ceil W.thin (cast_last D tm C) (cast_hues D C t) cf hS).elim
  by_cases mi : Mate r α c b' i
  swap
  · exact (no (W.hit D tm mi hc cf hS)).elim
  rcases SevenSeenService.foll_look tm hW hB.1 hi'.foll hT with h | home | ⟨β, p, hp, o, Y, q, k1, k2, e1, h2, h3, h4, h5⟩
  · exact .inl h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a', X', V, -⟩
    · exact .inl h
    · exact (no_rows_near (i := i) (Y := X') (W.guard.at D) ceil W.thin (cast_last D tm C) (cast_hues D C t) fun f hf h => (V.others f hf h).1).elim
  obtain rfl := own_unique hp.1 (D.lead' t).1 (tm.onCol hi'.foll) o (mi.at D t).2
  obtain rfl := tm.lead_one hp (D.lead' t)
  have hj := W.wait.1.at D t
  by_cases ij : i = j
  swap
  · have k := W.true_call D tm (cf j (Ne.symm ij) hj.1.foll) hS
    exact (ij (tm.foll_inj hi'.foll hj.1.foll (one_signal hp.1 (tm.onCol hi'.foll) (tm.onCol hj.1.foll) o hj.2 hi'.foll hj.1.foll k1 k2 (rk_pos (mem_palette w.1.col j)) (rk_le _ _)
      (e1.symm.trans k)).2)).elim
  subst ij
  have XY := partedCalls_level tm D.even hp hc hS ⟨hi'.foll, o⟩ k1 k2 e1
  have low : Y < Ξ + 1 / 2 := by
    have h6 := (sig_point (Ξ := Y) tm.n5 D.even hp.1 (tm.onCol hi'.foll) o hi'.foll k1 k2).2.2.1
    rw [← e1] at h6
    linarith [W.low.1]
  have le : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 ≤ Y := fun f hf => by linarith [foll_le (D.inner t hf).foll (.inl hS)]
  have oth : ∀ f, Mate r α c β f → f ≠ i → (plc r α c t f).2 = Y ∨ (plc r α c t f).2 = rowOf w.1.col Y f := fun f hf fi => h2 f (hf.at D t).1.foll (hf.at D t).2 fi
  rcases le_or_gt q₀ q with hq | hq
  · refine (no ⟨Y, q, ⟨hq, k1, k2⟩, by rw [← D.column t hi]; exact e1, oth, fun f hf nf => ?_, le, low, i, cc, _, X, ⟨hc, cf⟩, hS, XY, .inl rfl⟩).elim
    have fi : f ≠ i := fun h => by rw [h] at nf; exact lt_irrefl _ nf
    refine (oth f hf fi).resolve_left fun h => ?_
    have h6 := foll_le (hf.at D t).1.foll (.inl hS)
    have eY : Y = X + (plc r α c t i).2 := by linarith
    have h7 := near_rows tm D.even hc hp hi'.foll o k1 k2 (by rw [← eY]; exact e1) (hf.at D t).1.foll (hf.at D t).2 (by rw [D.column t hf.1, D.column t hi]; exact nf) hS
    linarith [row_below (col := w.1.col) (X + (plc r α c t i).2) (cc f) (hc f)]
  · right
    have sp := W.spare.resolve_left (by omega)
    refine ⟨rfl, sp, ?_, h5⟩
    obtain ⟨k, -, ⟨⟨ik, kθ, -⟩, -⟩, -⟩ := W.guard i
    have h6 := le k ik
    have h7 : (q : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast (show q + 1 ≤ _ from le_trans hq W.rank)
    have h8 : Y - ((q : ℝ) + 1 / 2) ≤ (tgt r α c (t + 1) i).2 := h4
    show Ξ - ((rk (palette w.1.col) (w.1.col i) : ℝ) + 1 / 2) + 1 / 2 < _
    linarith [W.high]

/-- **One event**: if `j` is not called, it goes on waiting, and every other follower keeps its target. -/
theorem PartedCallsWait.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (W : PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ t) (no : ¬ PartedCallsHit r α c b' Ξ l' j q₀ t) :
    PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ (t + 1) ∧ ∀ i, Inner w.1.n (plc r α c 0 i).1 → i ≠ j → tgt r α c (t + 1) i = tgt r α c t i := by
  have D := O.duo
  have keep : ∀ i, Inner w.1.n (plc r α c 0 i).1 → i ≠ j → tgt r α c (t + 1) i = tgt r α c t i := fun i hi ij => (W.foll O ht C no hi).resolve_right fun h => ij h.1
  refine ⟨?_, keep⟩
  have ge : ∀ {i} {A : ℝ}, A ≤ (plc r α c t i).2 → A ≤ (tgt r α c t i).2 → A ≤ (plc r α c (t + 1) i).2 := fun h1 h2 => plc_ge D h1 h2
  have le : ∀ {i} {A : ℝ}, (plc r α c t i).2 ≤ A → (tgt r α c t i).2 ≤ A → (plc r α c (t + 1) i).2 ≤ A := fun {i A} h1 h2 =>
    plc_mix D (P := (· ≤ A)) (fun x y γ g0 g1 h1 h2 => mix_le g0 g1 h1 h2) h1 h2
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := W.wait
  have own := W.foll O ht C no h1.1
  have tj : (tgt r α c (t + 1) j).2 ≤ A ∧ rowOf w.1.col Ξ j + 1 / 2 < (tgt r α c (t + 1) j).2 := by
    rcases own with h | ⟨-, -, h6, h7⟩
    · rw [h]; exact ⟨h3, h5⟩
    · exact ⟨h7.trans h2, h6⟩
  obtain ⟨h, hh, k1, k2⟩ := W.above
  have hj : h ≠ j := fun h' => by rw [h'] at k1; linarith [W.lt]
  have spare' : PartedCallsSpare r α c θ a j t → PartedCallsSpare r α c θ a j (t + 1) := fun G i => by
    obtain ⟨k, k', ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7, h8, h9⟩ := G i
    exact ⟨k, k', ⟨⟨h1, ge h2 h3, by rw [keep k h1 h8.1]; exact h3⟩, h4, ge h5 h6, by rw [keep k' h4 h8.2]; exact h6⟩, h7, h8, h9⟩
  refine ⟨⟨h1, ⟨le h2 h3, tj.1⟩, (lt_min h4 h5).trans_le (ge (min_le_left _ _) (min_le_right _ _)), tj.2⟩, ⟨h, hh, ge k1 k2, by rw [keep h hh hj]; exact k2⟩, W.lt, ⟨le W.low.1 W.low.2, ?_⟩,
    fun g hg => ?_, W.thin, W.high, ?_, W.rank, W.spare.imp id spare'⟩
  · rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨hl, -, -, -⟩
    · rw [e2]; exact W.low.2
    · exact (D.bad_mono hl (W.blind D C no)).2.trans W.low.1
  · obtain ⟨⟨h1, h2'⟩, h3, h4⟩ := W.band g hg
    refine ⟨⟨ge h1 h3, le h2' h4⟩, ?_⟩
    rcases W.foll O ht C no hg with h | ⟨rfl, -, h6, h7⟩
    · rw [h]; exact ⟨h3, h4⟩
    · have h8 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
      have h6 : Ξ - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) + 1 / 2 < _ := h6
      exact ⟨by linarith, h7.trans h2'⟩
  · rcases own with h | ⟨-, G, -, -⟩
    · have keep' : ∀ i, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i := fun i hi => by
        by_cases ij : i = j
        · rw [ij]; exact h
        · exact keep i hi ij
      intro i
      obtain ⟨k, k', ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7⟩ := W.guard i
      exact ⟨k, k', ⟨⟨h1, ge h2 h3, by rw [keep' k h1]; exact h3⟩, h4, ge h5 h6, by rw [keep' k' h4]; exact h6⟩, h7⟩
    · exact (spare' G).guards

/-- **A waiting follower is called in time, or the start is over.**  From a state in which `j` waits, in a start that stays open for `restEpochs` epochs, its leader calls it at some time `u`; up to `u` it goes on waiting, and every other
follower, of either half, keeps the target it has at `s`. -/
theorem PartedCallsWait.called (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (W : PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ s) (hE : r.EpochsBetween (restEpochs J N) s T) :
    ∃ u, (s ≤ u ∧ u ≤ T) ∧ PartedCallsHit r α c b' Ξ l' j q₀ u ∧ PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ u ∧
      ∀ t, s ≤ t → t ≤ u → ∀ i, Inner w.1.n (plc r α c 0 i).1 → i ≠ j → tgt r α c t i = tgt r α c s i := by
  by_contra none
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ t ∧ ∀ τ, s ≤ τ → τ ≤ t → ∀ i, Inner w.1.n (plc r α c 0 i).1 → i ≠ j → tgt r α c τ i = tgt r α c s i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨W, fun τ h1 h2 _ _ _ => by rw [le_antisymm h2 h1]⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := h1.next O (by omega) C fun h => none ⟨t, ⟨ht, by omega⟩, h, h1, h2⟩
      refine ⟨h3, fun τ k1 k2 i hi ij => ?_⟩
      rcases Nat.le_succ_iff.1 k2 with k2 | rfl
      · exact h2 τ k1 k2 i hi ij
      · exact (h4 i hi ij).trans (h2 t ht le_rfl i hi ij)
  have dark : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := fun t h1 h2 =>
    (run t h1 h2).1.blind D C fun h => none ⟨t, ⟨h1, h2⟩, h, run t h1 h2⟩
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨h, hh, k1, -⟩ := W.above
  have hj : h ≠ j := fun h' => by rw [h'] at k1; linarith [W.lt, W.wait.2.1.1]
  obtain ⟨v, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E h
  have rest : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ h).2 = (plc r α c v h).2 ∧ (tgt r α c τ h).2 = (plc r α c v h).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [(D.look v3).1]⟩
    | succ τ hτ ih =>
      intro hT
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := (run (τ + 1) (by omega) hT).2
      exact ⟨plc_mix D (P := (· = (plc r α c v h).2)) (fun x y γ _ _ hx hy => by show x + γ * (y - x) = _; rw [hx, hy]; ring) h1 h2,
        by rw [h3 (τ + 1) (by omega) le_rfl h hh hj, ← h3 τ (by omega) (by omega) h hh hj]; exact h2⟩
  have L := (run v v1 (by omega)).1.low
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := h) (y := (plc r α c v h).2) (F := Ξ - (palette w.1.col).card - 2) D O.frame hH hN hJ hh
    ⟨fun τ h1 h2 => (dark τ (by omega) h2).1, fun τ h1 h2 => (dark τ (by omega) h2).2, fun τ h1 h2 i hi => ((run τ (by omega) h2).1.band i (D.inner 0 hi)).1.1, rest⟩
    ⟨by linarith [L.1, hH.1], by linarith [L.2, hH.1]⟩ (epochs_earlier (by omega) hE)
  exact O.opn u₀ h1 h2

/-- **Two waiting followers of one half**: if a follower `k` nearer to the leader than `j` is, with its target, more than `1/2` above its row for `Ξ` too, `j` is never called, so the start is over in time. -/
theorem PartedCallsWait.skip (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (W : PartedCallsWait r α c b' Ξ A B θ ζ a l' j q₀ s) {k : Fin w.1.n} (mk : Mate r α c b' k)
    (nk : |(plc r α c 0 k).1 - b'| < |(plc r α c 0 j).1 - b'|) (up : rowOf w.1.col Ξ k + 1 / 2 < (plc r α c s k).2 ∧ rowOf w.1.col Ξ k + 1 / 2 < (tgt r α c s k).2)
    (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have kj : k ≠ j := fun h => by rw [h] at nk; exact lt_irrefl _ nk
  obtain ⟨u, ⟨su, uT⟩, ⟨Y, q, S⟩, -, keep⟩ := W.called O hH hN hJ C hE
  have stay : ∀ t, s ≤ t → t ≤ u → min (plc r α c s k).2 (tgt r α c s k).2 ≤ (plc r α c t k).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => min_le_left _ _
    | succ t ht ih => exact fun h => plc_ge D (ih (by omega)) (by rw [keep t ht (by omega) k mk.1 kj]; exact min_le_right _ _)
  have h1 := S.near k mk nk
  have h2 : rowOf w.1.col Y k = rowOf w.1.col Ξ k + (Y - Ξ) := by unfold rowOf row; ring
  linarith [S.low, (lt_min up.1 up.2).trans_le (stay u su le_rfl)]

/-! ## 3. The five cases at the first departure -/

/-- The leader `p` with its base `β` is one of the two. -/
def PartedCallsLead (b b' : ℝ) (l l' : Fin w.1.n) (β : ℝ) (p : Fin w.1.n) : Prop := (β = b ∧ p = l) ∨ (β = b' ∧ p = l')

/-- The follower `h` stays above `g`, place and target over place and target. -/
def PartedCallsOver (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (v : ℕ) (g h : Fin w.1.n) : Prop :=
  Inner w.1.n (plc r α c 0 h).1 ∧ max (plc r α c v g).2 (tgt r α c v g).2 < (plc r α c v h).2 ∧ max (plc r α c v g).2 (tgt r α c v g).2 < (tgt r α c v h).2

/-- The follower `g` of the half of `β` is, with its target, more than `1/2` above its row for `Ξ`. -/
def PartedCallsHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ β : ℝ) (v : ℕ) (g : Fin w.1.n) : Prop :=
  Mate r α c β g ∧ rowOf w.1.col Ξ g + 1 / 2 < (plc r α c v g).2 ∧ rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c v g).2

/-- The follower `g` of `O` has left `Ξ` downwards; place and target are under `Ξ`, and more than `1/2` above its row. -/
def PartedCallsDown (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ β : ℝ) (O : Finset (Fin w.1.n)) (v : ℕ) (g : Fin w.1.n) : Prop :=
  g ∈ O ∧ PartedCallsHigh r α c Ξ β v g ∧ (plc r α c v g).2 < Ξ ∧ (tgt r α c v g).2 < Ξ

/-- **Case 2, nobody stays above**: a follower has left downwards and no follower is above it with place and target; or only leaders have left, one of them, and no follower rests at `Ξ`. -/
def PartedCallsTwo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  (∃ β p g, PartedCallsLead b b' l l' β p ∧ PartedCallsDown r α c Ξ β O v g ∧ ∀ h, ¬ PartedCallsOver r α c v g h) ∨
    ((∀ f ∈ O, Inner w.1.n (plc r α c 0 f).1 → (plc r α c v f).2 = Ξ) ∧ (∃ p ∈ O, (p = l ∨ p = l') ∧ plc r α c v p ≠ PartedTop r α c b b' Ξ l l' v p) ∧
      ∀ z, Inner w.1.n (plc r α c 0 z).1 → ¬ ((plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ))

/-- **Case 3, a follower `g` has left downwards and one stays above it**: `PartedCalls` for its leader, that is (3a), (3b) or (3c); and if `g` is the only robot of `O`, the leader does not rest on the signal point for `g`. -/
def PartedCallsThree (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (a : Fin w.1.m) (O : Finset (Fin w.1.n)) (v : ℕ) (β : ℝ) (p g : Fin w.1.n) : Prop :=
  PartedCallsDown r α c Ξ β O v g ∧ (∃ h, PartedCallsOver r α c v g h) ∧ PartedCalls r α c β Ξ a p O v g ∧
    ((∀ i ∈ O, i = g) → ¬ (plc r α c v p = signalFor w.1.col (plc r α c v) β Ξ g ∧ tgt r α c v p = plc r α c v p))

/-- **Case 4, a follower `h` has left upwards.** -/
def PartedCallsFour (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (O : Finset (Fin w.1.n)) (v : ℕ) (h : Fin w.1.n) : Prop :=
  h ∈ O ∧ Inner w.1.n (plc r α c 0 h).1 ∧ Ξ < (plc r α c v h).2 ∧ Ξ < (tgt r α c v h).2

/-- **Case 5, the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`. -/
def PartedCallsFive (r : SepERun (axesAt δ) program w.1 w.junk) (α c H Ξ : ℝ) (a : Fin w.1.m) (O : Finset (Fin w.1.n)) (v : ℕ) (g : Fin w.1.n) : Prop :=
  g ∈ O ∧ Inner w.1.n (plc r α c 0 g).1 ∧ (plc r α c v g).2 < Ξ ∧ (tgt r α c v g).2 ≤ rowOf w.1.col Ξ g + 1 / 2 ∧ ¬ PartedPlain r α c H a v g

/-- **The five cases** (item 1 of task 7892): a residual state of task 7878 is in one of them, for every set `O` that shows it to be a departure.  Case 1 is that the team is girt at no `θ > H - 1/4`; the others come with any `θ` at which it is
girt.  In case 4 the leader of each waiting follower, or its target, is out at its edge. -/
theorem partedCalls_five (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (P : PartedState r α c b b' H Ξ a e l l' v) (V : PartedOff r α c b b' H Ξ a e l l' O v) :
    (∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a v) ∨ PartedCallsTwo r α c b b' Ξ l l' O v ∨
      (∃ β p g, PartedCallsLead b b' l l' β p ∧ PartedCallsThree r α c Ξ a O v β p g) ∨
      (∃ h, PartedCallsFour r α c Ξ O v h ∧ ∀ β p j, PartedCallsLead b b' l l' β p → PartedCallsHigh r α c Ξ β v j → (plc r α c v j).2 ≤ Ξ → (tgt r α c v j).2 ≤ Ξ →
        offs β (plc r α c v p).1 ≤ PartedEdge w.1.n (palette w.1.col).card β (plc r α c 0 j).1 ∨ offs β (tgt r α c v p).1 ≤ PartedEdge w.1.n (palette w.1.col).card β (plc r α c 0 j).1) ∨
      ∃ g, PartedCallsFive r α c H Ξ a O v g := by
  by_cases girt : ∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a v
  · exact .inl girt
  push Not at girt
  obtain ⟨θ, hθ, G⟩ := girt
  right
  have R := P.half D C V hθ G
  have R' := (P.symm D).half D.symm C.symm (V.symm D) hθ G
  by_cases hf : ∃ g ∈ O, Inner w.1.n (plc r α c 0 g).1 ∧ (plc r α c v g).2 ≠ Ξ
  · obtain ⟨g, hg, ig, ne⟩ := hf
    have go : plc r α c v g ≠ PartedTop r α c b b' Ξ l l' v g := fun h => ne (by rw [h, parted_top_foll D ig])
    obtain ⟨γ, b0, b1, y, pos⟩ := V.height D hg ig
    have pos := pos go
    rcases lt_trichotomy (tgt r α c v g).2 Ξ with lt | eq | gt
    · have pl : (plc r α c v g).2 < Ξ := by rw [y]; nlinarith
      rcases le_or_gt (tgt r α c v g).2 (rowOf w.1.col Ξ g + 1 / 2) with h | h
      · exact .inr (.inr (.inr ⟨g, hg, ig, pl, h, fun k => by linarith [V.half g hg ig k]⟩))
      have hi : rowOf w.1.col Ξ g + 1 / 2 < (plc r α c v g).2 := by rw [y]; nlinarith
      obtain ⟨β, p, hp, mg⟩ : ∃ β p, PartedCallsLead b b' l l' β p ∧ Mate r α c β g := by
        rcases SevenLastCaseOne.half_own D (plc r α c 0 g).1 with h | h
        · exact ⟨b, l, .inl ⟨rfl, rfl⟩, ig, h⟩
        · exact ⟨b', l', .inr ⟨rfl, rfl⟩, ig, h⟩
      have dn : PartedCallsDown r α c Ξ β O v g := ⟨hg, ⟨mg, hi, h⟩, pl, lt⟩
      by_cases ab : ∃ h, PartedCallsOver r α c v g h
      · refine .inr (.inl ⟨β, p, g, hp, dn, ab, ?_⟩)
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact R'.1 g hg mg h lt (by rw [← PartedTop.symm D]; exact go) ab
        · exact R.1 g hg mg h lt go ab
      · exact .inl (.inl ⟨β, p, g, hp, dn, not_exists.1 ab⟩)
    · exact absurd (by rw [y, eq]; ring) ne
    · refine .inr (.inr (.inl ?_))
      have pl : Ξ < (plc r α c v g).2 := by rw [y]; nlinarith
      refine ⟨g, ⟨hg, ig, pl, gt⟩, fun β p j hp hj h1 h2 => ?_⟩
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact R'.2 ⟨g, ig, pl, gt⟩ j hj.1 ⟨h1, h2⟩ hj.2
      · exact R.2 ⟨g, ig, pl, gt⟩ j hj.1 ⟨h1, h2⟩ hj.2
  · push Not at hf
    obtain ⟨p, hp, go⟩ := V.gone
    have ip : ¬ Inner w.1.n (plc r α c 0 p).1 := fun h => go (by rw [parted_top_foll D h]; exact Prod.ext rfl (hf p hp h))
    have lp : p = l ∨ p = l' := by
      rcases Settle.inner_or D.n5 (D.cells 0) p with h | ⟨β, h⟩
      · exact absurd h ip
      · exact (D.third h).imp (·.2) (·.2)
    have under : ∀ {β}, β ≠ 0 → PartedTop r α c b b' Ξ l l' v p = (β, Ξ) → UnderLine β Ξ (tgt r α c v p) → UnderLine β Ξ (plc r α c v p) ∧ UnderLine β Ξ (tgt r α c v p) := fun {β} h0 ht hu => by
      obtain ⟨-, γ, g0, g1, h⟩ := V.way p hp
      have g0 : 0 < γ := g0.lt_of_ne fun h' => go (by rw [h, ← h']; unfold partWay; simp)
      refine ⟨?_, hu⟩
      rw [h, ht]
      exact .mix h0 ⟨by show 0 ≤ offs β β; rw [SevenOver.offs_self], by show Ξ ≤ Ξ + min (offs β β) (2 / 5) / 4; rw [SevenOver.offs_self]; norm_num⟩ hu g0 g1
    refine .inl (.inr ⟨hf, ⟨p, hp, lp, go⟩, fun z iz hz => ?_⟩)
    have F := (P.free θ hθ G).1 z ⟨iz, hz⟩
    rcases lp with rfl | rfl
    · exact F.2 (.inr (.inr (under D.b0 (by unfold PartedTop; rw [ite_eq_left rfl]) (V.lead.1 hp))))
    · have ne : p ≠ l := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
      exact F.1 (.inr (.inr (under D.b0' (by unfold PartedTop; rw [ite_eq_right ne, ite_eq_left rfl]) (V.lead.2 hp))))

/-! ## 4. Cases 3 and 4 in time, and the join -/

/-- **What comes of a waiting follower** `j` of the half of `β` in a start that stays open: at some `u` from `v` to `T` its leader `p` calls it, for a rank at least its own if the team is girt at `θ` without `j` at `v`, else for any rank;
at `u` it still is more than `1/2` above its row; up to `u` every other follower keeps its target; and no nearer follower of the half was, at `v`, with its target more than `1/2` above its row. -/
def PartedCallsLater (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ θ : ℝ) (a : Fin w.1.m) (v T : ℕ) (β : ℝ) (p j : Fin w.1.n) : Prop :=
  (∃ q₀ u, (1 ≤ q₀ ∧ (PartedCallsSpare r α c θ a j v → q₀ = rk (palette w.1.col) (w.1.col j))) ∧ (v ≤ u ∧ u ≤ T) ∧ PartedCallsHit r α c β Ξ p j q₀ u ∧ PartedCallsHigh r α c Ξ β u j ∧
      ∀ t, v ≤ t → t ≤ u → ∀ i, Inner w.1.n (plc r α c 0 i).1 → i ≠ j → tgt r α c t i = tgt r α c v i) ∧
    ∀ k, PartedCallsHigh r α c Ξ β v k → ¬ |(plc r α c 0 k).1 - β| < |(plc r α c 0 j).1 - β|

/-- **Every follower that waits at a departure, under another one**, is called in time by its leader `l'`. -/
theorem partedCalls_later (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hΞ : Ξ ≤ H + 1 / 4) (hθ : H - 1 / 4 < θ)
    (G : LooseGuards r α c θ a v) (hj : PartedCallsHigh r α c Ξ b' v j) (ab : ∃ h, PartedCallsOver r α c v j h) (hE : r.EpochsBetween (restEpochs J N) v T) :
    PartedCallsLater r α c Ξ θ a v T b' l' j := by
  have D := Op.duo
  obtain ⟨h, ih, h1, h2⟩ := ab
  have k1 := rk_pos (mem_palette w.1.col j)
  have W : ∀ q₀, q₀ ≤ rk (palette w.1.col) (w.1.col j) → (q₀ ≤ 1 ∨ PartedCallsSpare r α c θ a j v) →
      PartedCallsWait r α c b' Ξ (max (plc r α c v j).2 (tgt r α c v j).2) (min (plc r α c v h).2 (tgt r α c v h).2) θ (H + 1 / 4) a l' j q₀ v := fun q₀ h3 h4 =>
    ⟨⟨hj.1, ⟨le_max_left _ _, le_max_right _ _⟩, hj.2⟩, ⟨h, ih, min_le_left _ _, min_le_right _ _⟩, lt_min h1 h2, V.low D, V.band, by linarith, by linarith, G, h3, h4⟩
  refine ⟨?_, fun k hk nk => (W 1 k1 (.inl le_rfl)).skip Op hH hN hJ C hk.1 nk hk.2 hE⟩
  by_cases sp : PartedCallsSpare r α c θ a j v
  · obtain ⟨u, hu, h3, h4, h5⟩ := (W _ le_rfl (.inr sp)).called Op hH hN hJ C hE
    exact ⟨_, u, ⟨k1, fun _ => rfl⟩, hu, h3, ⟨h4.wait.1, h4.wait.2.2⟩, h5⟩
  · obtain ⟨u, hu, h3, h4, h5⟩ := (W 1 k1 (.inl le_rfl)).called Op hH hN hJ C hE
    exact ⟨1, u, ⟨le_rfl, fun h => absurd h sp⟩, hu, h3, ⟨h4.wait.1, h4.wait.2.2⟩, h5⟩

/-- `partedCalls_later` for either leader. -/
theorem partedCalls_later_both (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hΞ : Ξ ≤ H + 1 / 4) (hθ : H - 1 / 4 < θ)
    (G : LooseGuards r α c θ a v) (hp : PartedCallsLead b b' l l' β p) (hj : PartedCallsHigh r α c Ξ β v j) (ab : ∃ h, PartedCallsOver r α c v j h) (hE : r.EpochsBetween (restEpochs J N) v T) :
    PartedCallsLater r α c Ξ θ a v T β p j := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact partedCalls_later Op.symm hH.symm hN hJ C.symm (V.symm Op.duo) hΞ hθ G hj ab hE
  · exact partedCalls_later Op hH hN hJ C V hΞ hθ G hj ab hE

/-- **Case 3, read, when `g` is called later.**  The leader is on its way to the signal point for `g`, or there (3a); or `g` has another colour than `a` and the leader is on the ray to its signal point, stopped short (3b); or the leader is
on the ray of a nearer follower `f`, which is not, with its target, more than `1/2` above its row (what is left of 3c, and of 3b). -/
theorem PartedCallsThree.read (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (hp : PartedCallsLead b b' l l' β p) (h : PartedCallsThree r α c Ξ a O v β p g)
    (L : PartedCallsLater r α c Ξ θ a v T β p g) :
    tgt r α c v p = signalFor w.1.col (plc r α c v) β Ξ g ∨ ∃ f s s', ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧
      (plc r α c v p = onWay β Ξ (signalFor w.1.col (plc r α c v) β Ξ f) s ∧ tgt r α c v p = onWay β Ξ (signalFor w.1.col (plc r α c v) β Ξ f) s') ∧
      ((f = g ∧ w.1.col g ≠ a) ∨ (Mate r α c β f ∧ |(plc r α c 0 f).1 - β| < |(plc r α c 0 g).1 - β| ∧ ¬ PartedCallsHigh r α c Ξ β v f)) := by
  obtain ⟨⟨-, ⟨mg, -⟩, -⟩, -, ⟨-, -, f, s, s', ⟨mf, le⟩, hs, he, ha, -⟩, -⟩ := h
  rcases le.lt_or_eq with lt | eq
  · exact .inr ⟨f, s, s', hs, he, .inr ⟨mf, lt, fun k => L.2 f k lt⟩⟩
  have hb : Base w.1.n β := by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [(D.lead 0).1, (D.lead' 0).1]
  have h1 := parted_col_of_dist D.even hb (parted_on_col D mf.1) (parted_on_col D mg.1) eq
  have sf := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mf.1
  have sg := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mg.1
  have fg : f = g := V.row.1.foll_inj (by rw [sf.1]; exact (D.inner v mf.1).foll) (by rw [sg.1]; exact (D.inner v mg.1).foll) (by rw [sf.1, sg.1, D.column v mf.1, D.column v mg.1, h1])
  by_cases ga : w.1.col g = a
  · exact .inl ((ha ga).resolve_right (by rw [eq]; exact lt_irrefl _))
  · exact .inr ⟨f, s, s', hs, he, .inl ⟨fg, ga⟩⟩

/-- **What is left at a departure `v`**, in a start that stays open to `T`.  (1) The team is girt at no `θ > H - 1/4`; or, for every `θ > H - 1/4` at which it is girt: (2) nobody stays above; (3) `PartedCallsThree`, and the follower `g` that
has left is called later; (4) a follower has left upwards, and every follower that waits at `Ξ` or lower is called later; (5) the one follower that is not plain has left for a low target. -/
def PartedCallsRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  (∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a v) ∨ PartedCallsTwo r α c b b' Ξ l l' O v ∨
    (∃ β p g, PartedCallsLead b b' l l' β p ∧ PartedCallsThree r α c Ξ a O v β p g ∧ ∀ θ, H - 1 / 4 < θ → LooseGuards r α c θ a v → PartedCallsLater r α c Ξ θ a v T β p g) ∨
    (∃ h, PartedCallsFour r α c Ξ O v h ∧ ∀ β p j, PartedCallsLead b b' l l' β p → PartedCallsHigh r α c Ξ β v j → (plc r α c v j).2 ≤ Ξ → (tgt r α c v j).2 ≤ Ξ →
      ∀ θ, H - 1 / 4 < θ → LooseGuards r α c θ a v → PartedCallsLater r α c Ξ θ a v T β p j) ∨
    ∃ g, PartedCallsFive r α c H Ξ a O v g

/-- **A residual state of task 7878, in time.** -/
theorem partedCalls_rest (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : PartedState r α c b b' H Ξ a e l l' v) (V : PartedOff r α c b b' H Ξ a e l l' O v)
    (hΞ : Ξ ≤ H + 1 / 4) (hE : r.EpochsBetween (restEpochs J N) v T) : PartedCallsRest r α c b b' H Ξ a l l' O v T := by
  rcases partedCalls_five Op.duo C P V with h | h | ⟨β, p, g, hp, h⟩ | ⟨h, hh, -⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨β, p, g, hp, h, fun θ hθ G => partedCalls_later_both Op hH hN hJ C V hΞ hθ G hp h.1.2.1 h.2.1 hE⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, hh, fun β p j hp hj h1 h2 θ hθ G => partedCalls_later_both Op hH hN hJ C V hΞ hθ G hp hj
      ⟨h, hh.2.1, (max_le h1 h2).trans_lt hh.2.2.1, (max_le h1 h2).trans_lt hh.2.2.2⟩ hE⟩)))
  · exact .inr (.inr (.inr (.inr h)))

/-- **The residual**: as `PartedLeft` of task 7878 (a leader calls at `t` with an old target of a follower, and within one epoch, at `v`, there is a `PartedState`), and at `v` one of the five cases holds, cases 3 and 4 with their later calls. -/
def PartedCallsLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    PartedCallsRest r α c b b' H Ξ a l l' O v T

theorem PartedCallsLeft.parted (h : PartedCallsLeft r α c b b' H Ξ a e l l' s t T) : PartedLeft r α c b b' H Ξ a e l l' s t := by
  obtain ⟨h1, u, v, O, h2, h3, h4, -⟩ := h
  exact ⟨h1, u, v, h2, h3, h4⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls and `PartedCallsLeft` holds. -/
theorem partedCalls_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ PartedCallsLeft r α c b b' H Ξ a e l l' s t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have Op : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_loose D n8 hF hH hN hJ C S F hk hE).resolve_left hO
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨T', hE₁, hE₂⟩ := epochs_add _ hE
  obtain ⟨u', E, hu⟩ := epochs_earlier h2.le hE₀
  have hu : u' ≤ u := hu
  have top := V.move.call.early.top
  obtain ⟨f, hf, of⟩ := V.move.old
  obtain ⟨q, qu, W⟩ := LooseOff.of D C top ⟨f, of⟩ E
  obtain ⟨hl, hl'⟩ := lead_of_loose D V
  have W' := PartedOff.of D C F' top W ⟨f, hf, of⟩ hl hl'
  have hE₂ := epochs_earlier (by have := epochs_le hE₁; omega : q ≤ T') hE₂
  have P := parted_state_of_off Op hH hN hJ C W' hE₂
  exact .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V.move, u', q, _, E, ⟨W.after, qu⟩, P, W', partedCalls_rest Op hH hN hJ C P W' h3.2 hE₂⟩

/-- **The join, from a rest**, `n ≥ 8`: as `SevenLastManyEightParted.over_or_never_state`, with `PartedCallsLeft` in place of `PartedLeft`. -/
theorem partedCalls_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ PartedCallsLeft r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (over_or_never_state D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (partedCalls_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs

end SevenLastManyEightPartedCalls
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
