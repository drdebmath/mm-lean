module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallMeetsServe

/-!
# Even teams, C1 with three or more colours: the last call from the common height

Hub task 8123, after 8107 (`SevenLastManyEightCallMeetsServe.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the residual `CallMeetsServeNone` of items (1) and (2) of the task is replaced by a smaller condition on one state.  Whether the start is over in time after it is OPEN,
and items (3) and (4) are OPEN.**

## The result, inside `Cast`

`Ξ` is the common height, `l`, `l'` lead the halves of `b`, `b'`, and `g`, the nearest follower of the half of `b`, was called first.  Task 8107 proved: in an open start nobody but `g` rests at `Ξ` at one time (`CallMeetsServeNone`; after the exception `CallMeetsLeftDrop` this, or
`CallMeetsServeReads`).  That condition says nothing of where the other followers are.  Here the **first** such time is taken.  At it (`CallMeetsAloneNone`), with the exception and without it:

* **(last call, `CallMeetsAloneLast`)** a follower `z`, not `g`, is still at `Ξ` and has just been called: its target is lower, and its leader stands on a signal point for it, whose rank need not be the true one.  Every leader is at `(β, Ξ)` or on the ray to a signal point for a follower of its half, the
  nearer ones being on their rows.  Every other follower is **exactly** on its row, or at `Ξ` with a lower target, or between them with its leader on its true signal point.  With the Core conditions all followers but `z` and one other (after the exception: two others) are exactly on their rows;
* **(something old, `CallMeetsAloneOld`)** a follower has a target lower than its row; or a follower that is not on its row has a leader that does not rest on its true signal point; or a leader is, with its target, on no way of the service of the level `Ξ`.  Without this the state would be clean, and the start over.

**Why**: the event before the first such time is a look of the last follower that rested at `Ξ`; it moved, so a service of the level `Ξ` fits its view, and no place changes in a look.

## Which views fit then

The follower at `Ξ` was what forced the level `Ξ` in task 8107.  Without it, for a robot that sees a follower `f` with its colour, `f` being on its row for `Ξ`:

* a service has a level at most `Ξ` (`callMeetsAlone_level`); it is `Ξ`, or the height of `f`, or between them with a leader on the signal point for `f` for that level (`callMeetsAlone_levels`);
* a final phase has a level at most `1/4` from `Ξ`, and exactly `Ξ` if two such followers have different colours (`callMeetsAlone_final`);
* if all followers but two are exactly on their rows, a service has the level `Ξ` or the height of one of them (`callMeetsAlone_seen`); so a leader more than `1/3` under `Ξ` sees a service only of the height of a follower on its row, and is at most `1/3` under that (`callMeetsAlone_deep`);
* while `z` is still at `Ξ`, only the level `Ξ` and no final phase fits (`CallMeetsAloneLast.fit`).

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what is concluded from Open says "or the start is over up to `T`".
*Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F` (in the joins).  *Hues* is `hu` (two followers have different colours).
*Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Exact* is `A : CallHitLeftExact`.  *Base* is `K : CallMeetsLeftBase`; *Ex* is `ex : CallMeetsLeftEx` (another follower than `g` rests at `Ξ`); *None* is `Z : CallMeetsServeNone`; *Last* is `L : CallMeetsAloneLast`.
*Top* is `P : CallMeetsServeTop` for `l`; *Floor* is `F`, the floor `Ξ - 2κ - 1` for all followers.  *Seen* is `hf`, `cf` (`f` is a follower, shown with its colour).  *Right* is `right` (all followers but `z` and `y` are exactly on their rows).  *Team* is `tm : Team`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`callMeetsAlone_core`** | `K : CallMeetsLeftCore`, Ex, Top, Floor at `s`, Open, Eight, Low, Sizes, Cast, `callMeetsServeEpochs` epochs from `s` | PROVED here, over time: `CallMeetsAloneNone` at one time, with `CallMeetsLeftCore` (item 1 up to this state) |
| **`callMeetsAlone_dropCore`** | `K : CallMeetsDropCore`, and the same | PROVED here, over time: the same with `CallMeetsDropCore`, or `CallMeetsServeReads` with `CallMeetsDropFits` (item 2 up to this state) |
| **`callMeetsAlone_step`** | Base and Ex at `t`, Open, `ht : t ≤ T`, Eight, `no` (not Ex at `t + 1`) | PROVED here, one event: Last at `t + 1` for some `z` |
| `callMeetsAlone_last` | Open, Eight, Low, Sizes, Hues, `base`, `step` (`I` gives Base, and an event keeps it under Ex if `g` keeps its target while both leaders are on their base columns), `i0` (`I` at `s`), Ex, Top, Floor at `s`, `callMeetsServeEpochs` epochs from `s` | PROVED here, over time, from `callMeetsServe_last` |
| **`callMeetsAlone_served`** | `A : CallMeetsServed`, `K : CallMeetsKept` at `t` | PROVED here, one state: `CallMeetsServeNone` (so far prose only) |
| **`CallMeetsAloneLast.two`**, **`CallMeetsAloneLast.three`** | Last, None, `K` (`CallMeetsLeftCore`; `CallMeetsDropCore`), Duo | PROVED here, one state: all followers but `z` and one (two) are exactly on their rows |
| `CallMeetsAloneLast.old` | Last, Base, Duo, Hues, `no` (not over at `t`) | PROVED here, one state: `CallMeetsAloneOld` |
| `CallMeetsAloneLast.fit` | Last, Base, Duo, `hc` (colours of the palette), `cg` (`g` is shown with its colour), `h` (a view fits) | PROVED here, one state |
| `CallMeetsAloneLast.right`, `CallMeetsAloneLast.off` | Last; for the first also `hf` (a follower), `fz` (it is not `z`), `h` (it is on its row or lower) | PROVED here, one state |
| `callMeetsAlone_level` | Seen, `low` (`f` is on its row or lower), `hI` (a service) | PROVED here, one view |
| `callMeetsAlone_levels` | Seen, `on` (`f` is on its row), `hI` | PROVED here, one view |
| `callMeetsAlone_final` | Seen, `on`, `hF` (a final phase); the second part for a second follower `f'` seen on its row with another colour | PROVED here, one view |
| **`callMeetsAlone_seen`** | Duo, Eight, Team, Right, `cf` (all followers but the viewer `i` are shown with their colours), `hI` | PROVED here, one view |
| `callMeetsAlone_deep` | the same, `hc` (colours of the palette), `hp` (`p` is a leader), `deep` (it is more than `1/3` under `Ξ`) | PROVED here, one view |
| **`callMeetsAlone_exact`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact at `v`, `callMeetsEpochs` epochs from `v` to `T₀` and `callMeetsServeEpochs` from `T₀` to `T` | PROVED here, over time: `CallMeetsAloneAfter` |
| **`callMeetsAlone_all`** | Open, Eight, Low, Sizes, Cast, Off at `v`, the same epochs | PROVED here, over time: `CallMeetsAloneAll`, for either leader |
| **`callMeetsAlone_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `hE` (`callMeetsServeJoin` epochs from `v`) | PROVED here, over time: over, or `CallMeetsAloneRest` |
| **`callMeetsAlone_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallMeetsAloneRest` are OPEN |
| **`CallMeetsAloneState.old`**, `CallMeetsAloneAfter.old`, `CallMeetsAloneAll.old`, **`CallMeetsAloneRest.old`** | `h` (the new condition) | PROVED here: containment in those of task 8107 |
| `CallMeetsAloneLast`, `CallMeetsAloneOld`, `CallMeetsAloneNone`, `CallMeetsAloneState`, `CallMeetsAloneAfter`, `CallMeetsAloneAll`, `CallMeetsAloneRest` | | DEFINED |
| What follows `CallMeetsAloneNone`, without the exception (item 1) and with it (item 2): over in time, or an admitted run that is never over | | OPEN |
| `CallMeetsServeReads` with `CallMeetsDropFits`: impossible in an open start, over in time, or an admitted run has it (item 3) | | OPEN |
| An admitted run that reaches the exact hit, or that none does (item 4) | | OPEN |
| `CallMeetsAloneRest` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

**In which sense the residual is smaller.**  `CallMeetsAloneNone` is `CallMeetsServeNone` with two more conditions on the same time.  What it takes out, the states `CallMeetsServeNone` in which the other followers are elsewhere or nothing old is left, need no case: an open start has a time at which the smaller condition
holds.  That is not a proof that the start is over from every such state.  No run that reaches one of these states is given in Lean, and none is known to us; so it is **not** proved that the residual is strictly smaller on the states that runs reach.
Every row marked PROVED is a proof; there is no computation in this file, no run was searched and nothing was simulated.

## Not covered here

* **What follows `CallMeetsAloneNone`** (items 1 and 2 of the task).  `z` leaves `Ξ`, and from then on a view may fit another level.  By the list above this asks that a level is the height of a follower on its row, or that a final phase fits within `1/4`; the first can happen if `z`, or the other follower under way, is seen exactly
  on the height of such a row.  Then a follower may be called for a lower level while another robot still has a target for `Ξ`.  No Lean attempt was made on it.  The final phase of the level `Ξ` is also the regular end of the service, so it cannot be left out as a coincidence.
* **`CallMeetsServeReads` with `CallMeetsDropFits`** (item 3), only after the exception: what `g` does then, whether an admitted run has it, and whether an admitted run has the exception `CallMeetsLeftDrop` at the coincidence at all.
* **An admitted run** that reaches the exact hit, or a proof that none does (item 4).
* **`CallMeetsAloneRest`.**  At the first departure `v` none of `CallRayAlone`, `CallRestAlone`, `CallLastAlone`, `CallLastFallen` holds for a follower that has left downwards, `CallLastGone` and `CallHitGoes` hold for no leader, after every exact hit
  `CallMeetsAloneAfter` holds, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds:
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, at most one follower of its half is at `Ξ`, and `CallLastFallen` fails;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or the exact hit with `l'`, not in `O`, on the ray of a follower of its half (`callHit_read` of task 8005), **now only if the coincidence and then `CallMeetsAloneState` comes later**;
     (`callRest_read` of task 7942 lists also `l ∈ O`; `PartedCalls`, a part of case 3, excludes it.)
     In time `g` is called (task 7892); what follows that call is open in all of these but the runs after the exact hit that are settled here and in tasks 8023, 8043, 8065, 8085 and 8107;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
  In 1 to 5 the states with a leader in `O` whose half is `Guarded`, or for which `CallHitOrder` holds, are taken out (task 8005); those with a leader in `O` whose half fails both are left.
* **`CallMeetsAloneAfter` speaks of three times**: the coincidence `u`, a time for the states of task 8085, and a time for `CallMeetsAloneState`; the last two are not ordered.  `CallMeetsAloneNone` itself is a condition on one state.
* `CallMeetsAloneRest` does not repeat the conditions of `OldLoose` on times after `t`.  Cases 3 and 4 of it speak, as in task 7892, also of a later time up to `T`.
* Items (2), (3) and (4) of task 8023: 3b and 3c with another follower moving; 3a with a second old target; an admitted run that reaches `CallHitGoes`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states of task 7812.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callMeetsServeJoin` epochs left before `T`: `callMeetsAlone_over_or_never` says nothing about it.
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

namespace SevenLastManyEightCallMeetsAlone

open SevenSpan (plc tgt)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenSeenService (halfOf)
open SevenLastBadInside (Shown sigOf_eq)
open SevenLastManyEightRest (restEpochs)
open SevenLastManyEightCommon (Mate)
open SevenLastManyEightLook (Cast Sides Sinks)
open SevenLastManyEightLoose
open SevenLastManyEightParted
open SevenLastManyEightPartedCalls
open SevenLastManyEightAfterCall
open SevenLastManyEightCallRay
open SevenLastManyEightCallRest
open SevenLastManyEightCallLast
open SevenLastManyEightCallHit
open SevenLastManyEightCallHitLeft
open SevenLastManyEightCallMeets
open SevenLastManyEightCallMeetsLeft
open SevenLastManyEightCallMeetsDrop
open SevenLastManyEightCallMeetsServe

/-! ## 1. Which views fit when nobody waits at `Ξ` -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ v X : ℝ} {f f' : Fin n} {cc : Fin n → Fin m}

/-- **A service of the level `X + v` in a view that shows the colour of a follower `f`**, which is on its row for `Ξ` or lower: the level is not above `Ξ`, and it is `Ξ` only if `f` is exactly on its row. -/
theorem callMeetsAlone_level (hf : Foll n (x f).1) (low : (x f).2 ≤ rowOf col Ξ f) (cf : cc f = col f) (hI : InService n (palette col) (Shown x cc v) X) : X + v ≤ Ξ ∧ (X + v = Ξ → (x f).2 = rowOf col Ξ f) := by
  have r1 : rowOf col Ξ f = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := rfl
  have kf : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
  have ge : X - ((rk (palette col) (col f) : ℝ) + 1 / 2) ≤ (x f).2 - v := by
    rcases hI.2.1 _ (Shown.mem f) hf with (h | h) | ⟨-, -, -, ⟨h, -⟩, -⟩
    · have h : (x f).2 - v = X := h
      linarith
    · have h : (x f).2 - v = X - ((rk (palette col) (cc f) : ℝ) + 1 / 2) := h
      rw [cf] at h; exact h.ge
    · have h : X - ((rk (palette col) (cc f) : ℝ) + 1 / 2) < (x f).2 - v := h
      rw [cf] at h; exact h.le
  rw [r1] at low ⊢
  exact ⟨by linarith, fun h => le_antisymm low (by linarith)⟩

/-- **The levels of a service, if `f` is exactly on its row for `Ξ`**: `Ξ`; or the height of `f`; or a level between them, for which a leader stands on the signal point for `f`. -/
theorem callMeetsAlone_levels (hf : Foll n (x f).1) (on : (x f).2 = rowOf col Ξ f) (cf : cc f = col f) (hI : InService n (palette col) (Shown x cc v) X) :
    X + v = Ξ ∨ X + v = rowOf col Ξ f ∨ (rowOf col Ξ f < X + v ∧ X + v < Ξ) ∧ ∃ β p, Leads x β p ∧ Own β (x f).1 ∧ x p = signalFor col x β (X + v) f := by
  have r1 : rowOf col Ξ f = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := rfl
  rcases hI.2.1 _ (Shown.mem f) hf with (h | h) | ⟨β, hb, o, ⟨h1, h2⟩, q, hq, wq, e1⟩
  · have h : (x f).2 - v = X := h
    exact .inr (.inl (by linarith))
  · have h : (x f).2 - v = X - ((rk (palette col) (cc f) : ℝ) + 1 / 2) := h
    rw [cf] at h
    exact .inl (by linarith)
  · obtain ⟨p, rfl⟩ := Shown.ex hq
    have h1 : X - ((rk (palette col) (cc f) : ℝ) + 1 / 2) < (x f).2 - v := h1
    have h2 : (x f).2 - v < X := h2
    rw [cf] at h1
    refine .inr (.inr ⟨⟨by linarith, by linarith⟩, β, p, ⟨hb, wq⟩, o, ?_⟩)
    rw [cf] at e1
    exact sigOf_eq (Prod.ext_iff.1 e1).1 (Prod.ext_iff.1 e1).2

/-- **The levels of a final phase, if `f` is exactly on its row for `Ξ`**: at most `1/4` from `Ξ`; and `Ξ` itself if another such follower has another colour. -/
theorem callMeetsAlone_final (hf : Foll n (x f).1) (on : (x f).2 = rowOf col Ξ f) (cf : cc f = col f) (hF : InFinal n (palette col) (Shown x cc v) X) :
    |X + v - Ξ| ≤ 1 / 4 ∧ (Foll n (x f').1 → (x f').2 = rowOf col Ξ f' → cc f' = col f' → col f' ≠ col f → X + v = Ξ) := by
  have key : ∀ {j}, (x j).2 = rowOf col Ξ j → cc j = col j → off (palette col) X (((x j).1, (x j).2 - v), cc j) = Ξ - (X + v) := fun {j} h1 h2 => by
    show (x j).2 - v - (X - ((rk (palette col) (cc j) : ℝ) + 1 / 2)) = _
    rw [h1, h2]
    show Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2) - v - _ = _
    ring
  obtain ⟨h1, h2⟩ := hF.1 _ (Shown.mem f) hf
  rw [key on cf] at h1 h2
  refine ⟨by rw [abs_sub_comm]; exact h1, fun hf' on' cf' ne => ?_⟩
  by_contra h
  have h3 : Ξ - (X + v) ≠ 0 := fun h' => h (by linarith)
  have h4 : cc f' = cc f := (h2 h3).1 _ (Shown.mem f') hf' (by rw [key on' cf']; exact h3)
  rw [cf, cf'] at h4
  exact ne h4

end views

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f z : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v u : ℕ} {O : Finset (Fin w.1.n)}

/-! ## 2. `CallMeetsServed` is a case -/

/-- **`CallMeetsServed` with `CallMeetsKept` is a case of `CallMeetsServeNone`.** -/
theorem callMeetsAlone_served (A : CallMeetsServed r α c Ξ g t) (K : CallMeetsKept r α c Ξ l g t) : CallMeetsServeNone r α c Ξ l g t :=
  ⟨fun ⟨z, ⟨iz, zg⟩, hz⟩ => A.2 z iz zg hz, K.lead, K.floor⟩

/-! ## 3. The last call from `Ξ` -/

/-- **`z` is the last that was called from `Ξ`**, a condition on the places and targets at `t`.  (top) `z`, not `g`, is still at `Ξ`, with a lower target.  (call) The leader of its half stands on a signal point for `z`, of a rank `k`, not always the true one, and the target of `z` is not
lower than the row of the rank `k`.  (lead) Every leader is on top, or on the ray to a signal point for a follower of its half, the true one unless that follower is `z`, and all nearer followers are on their rows.  (others) Every other follower is exactly on its row; or at `Ξ` with a lower
target; or between them, its leader standing on its true signal point. -/
structure CallMeetsAloneLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (g z : Fin w.1.n) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c 0 z).1 ∧ z ≠ g
  top : (plc r α c t z).2 = Ξ ∧ (tgt r α c t z).2 < Ξ
  call : ∃ β p k, (Leads (plc r α c t) β p ∧ Mate r α c β z) ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ plc r α c t p = CallMeetsLeftSig r α c β Ξ z k ∧ row Ξ k ≤ (tgt r α c t z).2
  lead : ∀ β p, Leads (plc r α c t) β p → plc r α c t p = (β, Ξ) ∨ ∃ k q s, (Mate r α c β k ∧ (1 ≤ q ∧ q ≤ (palette w.1.col).card) ∧ (k ≠ z → q = rk (palette w.1.col) (w.1.col k))) ∧ (0 ≤ s ∧ s ≤ 1) ∧
    plc r α c t p = onWay β Ξ (CallMeetsLeftSig r α c β Ξ k q) s ∧ ∀ j, Mate r α c β j → |(plc r α c 0 j).1 - β| < |(plc r α c 0 k).1 - β| → (plc r α c t j).2 = rowOf w.1.col Ξ j
  others : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z → (plc r α c t f).2 = rowOf w.1.col Ξ f ∨ ((plc r α c t f).2 = Ξ ∧ (tgt r α c t f).2 < Ξ) ∨
    ((rowOf w.1.col Ξ f < (plc r α c t f).2 ∧ (plc r α c t f).2 < Ξ) ∧ ∃ β p, (Leads (plc r α c t) β p ∧ Mate r α c β f) ∧ plc r α c t p = CallMeetsServeSig r α c β Ξ f)

/-- **The event after which nobody but `g` rests at `Ξ`** is a call of the last one that rested there. -/
theorem callMeetsAlone_step (K : CallMeetsLeftBase r α c Ξ g t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (ex : CallMeetsLeftEx r α c Ξ g t) (no : ¬ CallMeetsLeftEx r α c Ξ g (t + 1)) :
    ∃ z, CallMeetsAloneLast r α c Ξ g z (t + 1) := by
  have D := Op.duo
  obtain ⟨z, ⟨iz, zg⟩, hz⟩ := id ex
  rcases SevenLastCaseOne.event D t with ⟨i, hl, -, ep, same⟩ | ⟨γ, -, e1, e2⟩
  swap
  · have e1 : plc r α c (t + 1) z = plc r α c t z := by
      have h : plc r α c (t + 1) z = partWay (plc r α c t z) (tgt r α c t z) (γ z) := congrFun e1 z
      rw [h, hz.1, mix_self]
    exact absurd ⟨z, ⟨iz, zg⟩, by rw [e2, e1]; exact hz.1, by rw [e1]; exact hz.2⟩ no
  have zi : z = i := by
    by_contra h
    exact no ⟨z, ⟨iz, zg⟩, by rw [same z h, ep]; exact hz.1, by rw [ep]; exact hz.2⟩
  subst zi
  obtain ⟨-, -, hT⟩ := D.look hl
  have e1 : plc r α c (t + 1) z = plc r α c t z := congrFun ep z
  have moved : tgt r α c (t + 1) z ≠ plc r α c t z := fun h => no ⟨z, ⟨iz, zg⟩, by rw [h, e1], by rw [e1]; exact hz.2⟩
  have hi := D.inner t iz
  have fz := hi.foll
  have fg := (D.inner t K.inn).foll
  have home := K.no_home D ex
  have tm := team_le D fun β p hp => not_lt.1 fun h1 => moved (SevenLastMono.out_stay Op ht hi hT hp h1)
  obtain ⟨cc, hc, cf, X, hX⟩ := (SevenLastBadInside.gate tm (Op.no_wait ht) home fz hT).resolve_left moved
  rcases SevenSeenService.foll_look tm (Op.no_wait ht) home fz hT with h | base | ⟨β, p, hp, o, Y, k, k1, k2, h1, h2, h3, h4, h5⟩
  · exact absurd h moved
  · exact absurd (callMeets_stay tm D.even fz hz.2 fg K.low.1 fz zg hT base) moved
  obtain ⟨hI, lv, -⟩ := callMeets_fit fz hz.2 fg K.low.1 hc (cf g (Ne.symm zg) fg) hX
  rw [hz.2] at h3
  have eY := callMeetsLeft_level tm D.even n8 hI lv hc cf hp fz o k1 k2 h1 h2 h3
  subst eY
  have lt : (tgt r α c (t + 1) z).2 < Y := by
    refine lt_of_le_of_ne (by rw [← hz.2]; exact h5) fun h => moved (Prod.ext ?_ (h.trans hz.2.symm))
    rw [SevenLastInsideOld.tgt_fst D (D.inner (t + 1) iz), e1]
  refine ⟨z, ⟨iz, zg⟩, ⟨by rw [ep]; exact hz.2, lt⟩, ⟨β, p, k, ⟨by rw [ep]; exact hp, iz, by rw [← D.column t iz]; exact o⟩, ⟨k1, k2⟩, by rw [ep, h1]; unfold CallMeetsLeftSig; rw [D.column t iz], h4⟩, ?_, ?_⟩
  · rw [ep]
    intro β p hp
    rcases callHitLeft_reach hp hI lv with h | ⟨j, σ, ⟨hj, oj⟩, hσ, h, near⟩
    · exact .inl h
    have mj : Mate r α c β j := Mate.of D ⟨inner_of tm hj, oj⟩
    refine .inr ⟨j, _, σ, ⟨mj, ⟨rk_pos (hc j), rk_le (palette w.1.col) (cc j)⟩, fun ne => by rw [cf j ne hj]⟩, hσ, by rw [h]; unfold CallMeetsLeftSig; rw [D.column t mj.1], fun i mi ni => ?_⟩
    have h := near i (mi.at D t).1.foll (mi.at D t).2 (by rw [D.column t mi.1, D.column t mj.1]; exact ni)
    by_cases iz' : i = z
    · exfalso
      have k0 : (1 : ℝ) ≤ rk (palette w.1.col) (cc i) := by exact_mod_cast rk_pos (hc i)
      have h : (plc r α c t i).2 = Y - ((rk (palette w.1.col) (cc i) : ℝ) + 1 / 2) := h
      rw [iz', hz.2, ← iz'] at h
      linarith
    · rw [cf i iz' (mi.at D t).1.foll] at h; exact h
  · intro f hf fz'
    have ff := (D.inner t hf).foll
    have ef := cf f fz' ff
    rw [ep, same f fz']
    rcases hI.2.1 _ (Shown.mem f) ff with (h | h) | ⟨β₁, hb₁, o₁, ⟨h6, h7⟩, q, hq, wq, e3⟩
    · have h : (plc r α c t f).2 - (plc r α c t z).2 = X := h
      have h : (plc r α c t f).2 = Y := by linarith
      refine .inr (.inl ⟨h, lt_of_le_of_ne (h ▸ K.falls f hf) fun h' => ?_⟩)
      have fg' : f ≠ g := fun h' => by
        have := K.low.1
        rw [← h', h] at this
        linarith [SevenLastManyEightRest.row_low (w := w) Y f]
      refine no ⟨f, ⟨hf, fg'⟩, ?_, by rw [ep]; exact h⟩
      rw [ep, same f fz']
      exact Prod.ext (SevenLastInsideOld.tgt_fst D (D.inner t hf)) (h'.trans h.symm)
    · have h : (plc r α c t f).2 - (plc r α c t z).2 = X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2) := h
      rw [ef] at h
      exact .inl (by show _ = Y - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2); linarith)
    · obtain ⟨j, rfl⟩ := Shown.ex hq
      have h6 : X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2) < (plc r α c t f).2 - (plc r α c t z).2 := h6
      have h7 : (plc r α c t f).2 - (plc r α c t z).2 < X := h7
      rw [ef] at h6 e3
      have e4 := sigOf_eq (Prod.ext_iff.1 e3).1 (Prod.ext_iff.1 e3).2
      rw [lv] at e4
      refine .inr (.inr ⟨⟨by show Y - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) < _; linarith, by linarith⟩, β₁, j, ⟨⟨hb₁, wq⟩, Mate.of D ⟨D.inner t hf, o₁⟩⟩, ?_⟩)
      rw [e4]; unfold signalFor CallMeetsServeSig CallMeetsLeftSig; rw [D.column t hf]

/-- A follower that is on its row or lower is exactly on it. -/
theorem CallMeetsAloneLast.right (L : CallMeetsAloneLast r α c Ξ g z t) (hf : Inner w.1.n (plc r α c 0 f).1) (fz : f ≠ z) (h : CallMeetsLeftDone r α c Ξ f t) : (plc r α c t f).2 = rowOf w.1.col Ξ f := by
  rcases L.others f hf fz with k | ⟨k, -⟩ | ⟨⟨k, -⟩, -⟩
  · exact k
  · linarith [h.1, SevenLastManyEightRest.row_low (w := w) Ξ f]
  · exact absurd h.1 (not_le.2 k)

/-- **While `z` is still at `Ξ` only a service of the level `Ξ` fits** the view of a robot other than `g`, and `g` is exactly on its row: every other level, and every pattern of the final phase, needs that `z` has left. -/
theorem CallMeetsAloneLast.fit (L : CallMeetsAloneLast r α c Ξ g z t) (K : CallMeetsLeftBase r α c Ξ g t) (D : Duo r α c e b b' l l') {cc : Fin w.1.n → Fin w.1.m} {X V : ℝ} (hc : ∀ j, cc j ∈ palette w.1.col) (cg : cc g = w.1.col g)
    (h : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) :
    InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∧ X + V = Ξ ∧ (plc r α c t g).2 = rowOf w.1.col Ξ g := callMeets_fit (D.inner t L.inn.1).foll L.top.1 (D.inner t K.inn).foll K.low.1 hc cg h

/-- `z` is not on its row. -/
theorem CallMeetsAloneLast.off (L : CallMeetsAloneLast r α c Ξ g z t) : ¬ CallMeetsLeftDone r α c Ξ z t := fun h => by
  linarith [h.1, L.top.1, SevenLastManyEightRest.row_low (w := w) Ξ z]

/-- **Without the exception** all followers but `z` and at most one other are exactly on their rows. -/
theorem CallMeetsAloneLast.two (L : CallMeetsAloneLast r α c Ξ g z t) (Z : CallMeetsServeNone r α c Ξ l g t) (K : CallMeetsLeftCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') :
    ∃ y, ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z → f ≠ y → (plc r α c t f).2 = rowOf w.1.col Ξ f := by
  obtain ⟨y, y', -, h⟩ := Z.two K D
  by_cases zy : z = y
  · exact ⟨y', fun f hf n1 n2 => L.right hf n1 (h f hf (zy ▸ n1) n2)⟩
  by_cases zy' : z = y'
  · exact ⟨y, fun f hf n1 n2 => L.right hf n1 (h f hf n2 (zy' ▸ n1))⟩
  · exact absurd (h z L.inn.1 zy zy') L.off

/-- **After the exception** all but `z` and at most two others. -/
theorem CallMeetsAloneLast.three (L : CallMeetsAloneLast r α c Ξ g z t) (Z : CallMeetsServeNone r α c Ξ l g t) (K : CallMeetsDropCore r α c b b' Ξ l l' g t) (D : Duo r α c e b b' l l') :
    ∃ y y', ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z → f ≠ y → f ≠ y' → (plc r α c t f).2 = rowOf w.1.col Ξ f := by
  obtain ⟨y, y₁, y₂, -, h⟩ := Z.three K D
  by_cases h0 : z = y
  · exact ⟨y₁, y₂, fun f hf n1 n2 n3 => L.right hf n1 (h f hf (h0 ▸ n1) n2 n3)⟩
  by_cases h1 : z = y₁
  · exact ⟨y, y₂, fun f hf n1 n2 n3 => L.right hf n1 (h f hf n2 (h1 ▸ n1) n3)⟩
  by_cases h2 : z = y₂
  · exact ⟨y, y₁, fun f hf n1 n2 n3 => L.right hf n1 (h f hf n2 n3 (h2 ▸ n1))⟩
  · exact absurd (h z L.inn.1 h0 h1 h2) L.off

/-- **Which levels a service can have, seen by any robot `i`**, at a time at which all followers but `z` and `y` are exactly on their rows for `Ξ`: the level is `Ξ`, or it is the height of one of these followers. -/
theorem callMeetsAlone_seen (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) {i y : Fin w.1.n} {cc : Fin w.1.n → Fin w.1.m} {X V : ℝ} (right : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z → f ≠ y → (plc r α c t f).2 = rowOf w.1.col Ξ f)
    (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) (hI : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) :
    X + V = Ξ ∨ ∃ f, (Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ i ∧ f ≠ z ∧ f ≠ y) ∧ X + V = (plc r α c t f).2 := by
  by_contra no
  push Not at no
  obtain ⟨n1, n2⟩ := no
  -- every other follower on its row has its leader on its signal point
  have sg : ∀ f, Foll w.1.n (plc r α c t f).1 → f ≠ i → f ≠ z → f ≠ y → ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t f).1 ∧ plc r α c t p = signalFor w.1.col (plc r α c t) β (X + V) f := fun f hf h1 h2 h3 => by
    have i0 := D.inner 0 (inner_of tm hf)
    have on := right f i0 h2 h3
    rcases callMeetsAlone_levels hf on (cf f h1 hf) hI with h | h | ⟨-, h⟩
    · exact absurd h n1
    · exact absurd (h.trans on.symm) (n2 f ⟨i0, h1, h2, h3⟩)
    · exact h
  -- so each half has at most one of them
  have one : ∀ β, Base w.1.n β → ((halfOf (plc r α c t) β) \ {i, z, y}).card ≤ 1 := fun β hβ => by
    refine Finset.card_le_one.2 fun f hf f' hf' => ?_
    simp only [halfOf, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hf hf'
    obtain ⟨⟨h1, o1⟩, h2, h3, h4⟩ := hf
    obtain ⟨⟨h1', o1'⟩, h2', h3', h4'⟩ := hf'
    obtain ⟨γ, p, hp, o, k⟩ := sg f h1 h2 h3 h4
    obtain ⟨γ', p', hp', o', k'⟩ := sg f' h1' h2' h3' h4'
    obtain rfl := own_unique hβ hp.1 (tm.onCol h1) o1 o
    obtain rfl := own_unique hβ hp'.1 (tm.onCol h1') o1' o'
    obtain rfl := tm.lead_one hp hp'
    exact tm.foll_inj h1 h1' (one_signal (x := plc r α c t) hβ (tm.onCol h1) (tm.onCol h1') o1 o1' h1 h1' (rk_pos (mem_palette _ _)) (rk_le _ _) (rk_pos (mem_palette _ _)) (rk_le _ _) (k.symm.trans k')).2
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  have h3' := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
  have a1 := one b (D.lead t).1
  have a2 := one b' (D.lead' t).1
  have dis : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun f hf hf' => by
    simp only [halfOf, Finset.mem_filter, Finset.mem_univ, true_and] at hf hf'
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf.1) hf.2 hf'.2)
  have a3 := Finset.card_union_of_disjoint dis
  have a4 := Finset.le_card_sdiff ({i, z, y} : Finset (Fin w.1.n)) (halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b')
  have a5 : ({i, z, y} : Finset (Fin w.1.n)).card ≤ 3 := Finset.card_le_three
  rw [Finset.union_sdiff_distrib] at a4
  have a6 := a4.trans (Finset.card_union_le _ _)
  omega

/-- **A leader more than `1/3` under `Ξ` sees a service only of the height of a follower on its row**, and then it is at most `1/3` under that height. -/
theorem callMeetsAlone_deep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) {i y p : Fin w.1.n} {cc : Fin w.1.n → Fin w.1.m} {X V : ℝ} (right : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z → f ≠ y → (plc r α c t f).2 = rowOf w.1.col Ξ f)
    (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) (hc : ∀ j, cc j ∈ palette w.1.col) (hI : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) (hp : Leads (plc r α c t) β p) (deep : (plc r α c t p).2 < Ξ - 1 / 3) :
    ∃ f, (Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ i ∧ f ≠ z ∧ f ≠ y) ∧ X + V = (plc r α c t f).2 ∧ (plc r α c t f).2 - 1 / 3 ≤ (plc r α c t p).2 := by
  have h := callMeetsServe_reach tm D.even hI rfl hc hp
  rcases callMeetsAlone_seen D n8 tm right cf hI with k | ⟨f, hf, k⟩
  · rw [k] at h; exact absurd deep (not_lt.2 h)
  · exact ⟨f, hf, k, by rw [← k]; exact h⟩

/-! ## 4. Something old is left -/

/-- **Something old is left**, a condition on the places and targets at `t`: (1) a follower has a target lower than its row; or (2) a follower that is not on its row is under way, or rests, and its leader does not rest on its true signal point; or (3) a leader is, with its target, on no way of
the service of the level `Ξ`. -/
def CallMeetsAloneOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop :=
  (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ (tgt r α c t f).2 < rowOf w.1.col Ξ f) ∨
    (∃ β p f, (Leads (plc r α c t) β p ∧ Mate r α c β f) ∧ (plc r α c t f).2 ≠ rowOf w.1.col Ξ f ∧ ¬ (plc r α c t p = CallMeetsServeSig r α c β Ξ f ∧ tgt r α c t p = plc r α c t p)) ∨
    ∃ β p, Leads (plc r α c t) β p ∧ ¬ CallMeetsServeRay r α c β Ξ p True 0 t

/-- **If nothing old is left the state is clean**, so in an open start something is. -/
theorem CallMeetsAloneLast.old (L : CallMeetsAloneLast r α c Ξ g z t) (K : CallMeetsLeftBase r α c Ξ g t) (D : Duo r α c e b b' l l') (hu : ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f') (no : ¬ Over r α c t) :
    CallMeetsAloneOld r α c Ξ t := by
  by_contra h
  unfold CallMeetsAloneOld at h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have full : ∀ β p, Leads (plc r α c t) β p → CallMeetsServeFull r α c β Ξ p 0 t := fun β p hp => by
    refine ⟨h3 β p hp, fun f mf => ⟨?_, ?_⟩⟩
    · by_cases fz : f = z
      · rw [fz]; exact L.top.1.le
      rcases L.others f mf.1 fz with k | ⟨k, -⟩ | ⟨⟨-, k⟩, -⟩
      · rw [k]; linarith [SevenLastManyEightRest.row_low (w := w) Ξ f]
      · exact k.le
      · exact k.le
    · by_cases on : (plc r α c t f).2 = rowOf w.1.col Ξ f
      · exact .inl ⟨CallMeetsServeTail.rest h1 D K mf.1 on, fun _ => .inr on⟩
      · exact .inr (h2 β p f ⟨hp, mf⟩ on)
  exact no ((full b' l' (D.lead' t)).over (full b l (D.lead t)) D K h1 hu)

/-! ## 5. Items (1) and (2): the first time at which nobody waits -/

/-- **The service goes on up to the last call**, with whatever `I` is kept by an event while another follower rests at `Ξ`: in an open start, from a time at which one rests there, `CallMeetsServeNone` comes with `CallMeetsAloneLast` and something old, or `g` reads a pattern of the final phase, at a time at which `I` holds. -/
theorem callMeetsAlone_last {I : ℕ → Prop} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hu : ∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f') (base : ∀ t, I t → CallMeetsLeftBase r α c Ξ g t)
    (step : ∀ t, s ≤ t → t < T → I t → CallMeetsLeftEx r α c Ξ g t → ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → tgt r α c (t + 1) g = tgt r α c t g) → I (t + 1)) (i0 : I s) (ex : CallMeetsLeftEx r α c Ξ g s) (P : CallMeetsServeTop r α c Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ I t ∧ ((CallMeetsServeNone r α c Ξ l g t ∧ (∃ z, CallMeetsAloneLast r α c Ξ g z t) ∧ CallMeetsAloneOld r α c Ξ t) ∨ CallMeetsLeftEx r α c Ξ g t ∧ CallMeetsServeReads r α c g t) := by
  obtain ⟨t, h, ⟨i, k⟩, h'⟩ := callMeetsServe_last (I := fun t => I t ∧ (CallMeetsLeftEx r α c Ξ g t ∨ ∃ z, CallMeetsAloneLast r α c Ξ g z t)) Op n8 hH hN hJ hu (fun t i => base t i.1)
    (fun t h1 h2 i ex stay => ⟨step t h1 h2 i.1 ex stay, or_iff_not_imp_left.2 fun no => callMeetsAlone_step (base t i.1) Op h2.le n8 ex no⟩) ⟨i0, .inl ex⟩ P F hE
  refine ⟨t, h, i, h'.imp (fun Z => ?_) id⟩
  obtain ⟨z, L⟩ := k.resolve_left Z.1
  exact ⟨Z, ⟨z, L⟩, L.old (base t i) Op.duo hu (Op.opn t h.2)⟩

/-- **What is left at the last call**, a condition on the places and targets at the one time `t`: `CallMeetsServeNone`, with a follower `z` that was the last to be called, and something old. -/
def CallMeetsAloneNone (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (l g : Fin w.1.n) (t : ℕ) : Prop :=
  CallMeetsServeNone r α c Ξ l g t ∧ (∃ z, CallMeetsAloneLast r α c Ξ g z t) ∧ CallMeetsAloneOld r α c Ξ t

/-- **Item (1), what is settled**: from `CallMeetsLeftCore`, while another follower rests at `Ξ`, the start is over in time, or `CallMeetsAloneNone` holds at one time, and `CallMeetsLeftCore` still. -/
theorem callMeetsAlone_core (K : CallMeetsLeftCore r α c b b' Ξ l l' g s) (ex : CallMeetsLeftEx r α c Ξ g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsAloneNone r α c Ξ l g t := by
  obtain ⟨t, h, I, k | ⟨ex, -, -, d, X, V⟩⟩ := callMeetsAlone_last (I := CallMeetsLeftCore r α c b b' Ξ l l' g) Op n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.toCallMeetsLeftBase) (fun t _ h2 I ex _ => I.next Op h2.le n8 C ex) K ex P F hE
  · exact ⟨t, h, I, k⟩
  · exact absurd V (I.no_views Op.duo C ex)

/-- **Item (2), what is settled**: the same from `CallMeetsDropCore`; or `g` rests and reads a pattern of the final phase, both leaders being exactly on their base columns, with the one pattern of `CallMeetsDropFits`. -/
theorem callMeetsAlone_dropCore (K : CallMeetsDropCore r α c b b' Ξ l l' g s) (ex : CallMeetsLeftEx r α c Ξ g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsAloneNone r α c Ξ l g t ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t) := by
  have D := Op.duo
  obtain ⟨t, h, I, k⟩ := callMeetsAlone_last (I := CallMeetsDropCore r α c b b' Ξ l l' g) Op n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.toCallMeetsLeftBase) (fun t _ h2 I ex stay => I.next Op h2.le n8 stay ex) K ex P F hE
  refine ⟨t, h, I, k.imp id ?_⟩
  rintro ⟨⟨z, ⟨iz, zg⟩, hz⟩, R⟩
  obtain ⟨-, -, d, X, V⟩ := id R
  refine ⟨R, I.fits D C iz zg hz V.mem (fun f fg hf => (V.others f fg (D.inner t hf).foll).1) V.own.1 fun h1 h2 => ?_⟩
  obtain ⟨β, p, hp, e1, -⟩ := (V.others z zg (D.inner t iz).foll).2 (sub_ne_zero.2 h1)
  obtain ⟨β', p', hp', e2, -⟩ := V.own.2 (sub_ne_zero.2 h2)
  rw [← e1, ← e2, C.leads D β p hp, C.leads D β' p' hp']

/-! ## 6. The smaller residual -/

/-- **The states that are left**, conditions on the places and targets at the one time `t` (and the exception at `u`): `CallMeetsServeState` with `CallMeetsAloneNone` in place of `CallMeetsServeNone`. -/
def CallMeetsAloneState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (u t : ℕ) : Prop :=
  (CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsAloneNone r α c Ξ l g t) ∨
    CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsAloneNone r α c Ξ l g t ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t)

/-- **Containment**, one state. -/
theorem CallMeetsAloneState.old (h : CallMeetsAloneState r α c b b' Ξ a l l' g u t) : CallMeetsServeState r α c b b' Ξ a l l' g u t :=
  h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.imp And.left id⟩

/-- **What follows the coincidence**, up to `T`: `CallMeetsServeAfter` of task 8107, with `CallMeetsAloneState` in place of `CallMeetsServeState`. -/
def CallMeetsAloneAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (v T : ℕ) : Prop :=
  ∃ u, v < u ∧ CallHitLeftMeets r α c b b' Ξ l l' g u ∧
    (∃ t, (u ≤ t ∧ t ≤ T) ∧ (CallMeetsLeftState r α c b b' Ξ l l' g t ∨ CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropState r α c b b' Ξ a l l' g t)) ∧ ∃ t, (u ≤ t ∧ t ≤ T) ∧ CallMeetsAloneState r α c b b' Ξ a l l' g u t

/-- **Containment**: it implies the condition of task 8107. -/
theorem CallMeetsAloneAfter.old (h : CallMeetsAloneAfter r α c b b' Ξ a l l' g v T) : CallMeetsServeAfter r α c b b' Ξ a l l' g v T := by
  obtain ⟨u, h1, h2, h3, t, h4, h5⟩ := h
  exact ⟨u, h1, h2, h3, t, h4, h5.old⟩

/-- **The exact hit, any place and target of `l'`**: the start is over in time, or `CallMeetsAloneAfter`. -/
theorem callMeetsAlone_exact {T₀ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀)
    (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T) : CallMeetsAloneAfter r α c b b' Ξ a l l' g v T := by
  have D := Op.duo
  have le := epochs_le hE'
  have Op₀ : Opn r α c e b b' l l' T₀ := ⟨D, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨u, ⟨vu, E⟩, M, Mo, P, fall, lev, neg, near⟩ := callMeetsLeft_meets Op₀ n8 hH hN hJ C V dn A hE
  have E' := epochs_earlier (epochs_le E) hE'
  have top : CallMeetsServeTop r α c Ξ l u := ⟨Mo.high.2.le, by rw [lev.1]; exact Mo.high.2.le⟩
  have ex : CallMeetsLeftEx r α c Ξ g u := by
    obtain ⟨z, ⟨mz, zg⟩, hz⟩ := Mo.ex
    exact ⟨z, ⟨mz.1, zg⟩, hz⟩
  by_cases drop : CallMeetsLeftDrop r α c b' Ξ l' u
  · have tm := team_le D fun β p hp => by
      rcases D.third hp with ⟨k, k'⟩ | ⟨k, k'⟩
      · rw [k, k']; exact neg.le
      · rw [k, k']; exact drop.1.1.le
    have K := callMeetsDrop_start D n8 fall M tm lev drop
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsDrop_state Op₀ n8 hH hN hJ C M.first.1 Mo near K E
    obtain ⟨t', h4, h5⟩ := callMeetsAlone_dropCore K ex Op n8 hH hN hJ C top Mo.floor E'
    exact ⟨u, vu, M, ⟨t, ⟨h1, h2.trans le⟩, .inr ⟨drop, h3⟩⟩, t', h4, .inr ⟨drop, h5⟩⟩
  · have inside : ∀ β p, Leads (plc r α c u) β p → offs β (plc r α c u p).1 ≤ 0 := fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact neg.le
      · obtain ⟨-, -, -, -, -, -, h | ⟨k', s', p', ⟨mk, -⟩, ⟨⟨s0, -⟩, p1, p2⟩, e1, -⟩⟩ := M.rays
        · rw [h]; exact (SevenOver.offs_self _).le
        · have sp := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D mk.1) mk.2 mk.1.foll p1 p2
          rw [e1, parted_offs_ray D.b0']
          nlinarith [sp.1]
    have K := callMeetsLeft_start D n8 fall P M (team_le D inside) lev drop
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsLeft_state Op₀ n8 hH hN hJ C M Mo P fall lev neg near drop E
    obtain ⟨t', h4, h5⟩ := callMeetsAlone_core K ex Op n8 hH hN hJ C top Mo.floor E'
    exact ⟨u, vu, M, ⟨t, ⟨h1, h2.trans le⟩, .inl h3⟩, t', h4, .inl h5⟩

/-- **After every exact hit `CallMeetsAloneAfter` holds**, up to `T`, for either leader. -/
def CallMeetsAloneAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → CallHitLeftExact r α c β Ξ p O v g →
    CallMeetsAloneAfter r α c β β' Ξ a p p' g v T

/-- It contains the condition of task 8107. -/
theorem CallMeetsAloneAll.old (h : CallMeetsAloneAll r α c b b' Ξ a l l' O v T) : CallMeetsServeAll r α c b b' Ξ a l l' O v T := fun β p β' p' g h1 h2 h3 h4 h5 => (h β p β' p' g h1 h2 h3 h4 h5).old

/-- **In a start that stays open `CallMeetsAloneAll` holds at every departure**, girt team or not. -/
theorem callMeetsAlone_all {T₀ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀) (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T) : CallMeetsAloneAll r α c b b' Ξ a l l' O v T := by
  rintro β p β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
  · exact (ne rfl).elim
  · exact callMeetsAlone_exact Op n8 hH hN hJ C V dn A hE hE'
  · exact callMeetsAlone_exact Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn A hE hE'
  · exact (ne rfl).elim

/-- **The residual**: `CallMeetsServeRest` of task 8107, with `CallMeetsAloneAll` after the departure. -/
def CallMeetsAloneRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ CallMeetsAloneAll r α c b b' Ξ a l l' O v T

/-- **Containment**: the new residual implies the one of task 8107. -/
theorem CallMeetsAloneRest.old (h : CallMeetsAloneRest r α c b b' H Ξ a e l l' s t T) : CallMeetsServeRest r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10.old⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callMeetsServeJoin` epochs, or in the first two epochs a leader calls and `CallMeetsAloneRest` holds. -/
theorem callMeetsAlone_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callMeetsServeJoin w.1.n J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsAloneRest r α c b b' H Ξ a e l l' s t T := by
  have hJ' : Hₗ + 8 * (palette w.1.col).card + 10 ≤ ((J + callMeetsServeEpochs w.1.n J N : ℕ) : ℝ) * (δ / α) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (callMeetsServeEpochs w.1.n J N)) D.step_pos.le]
  refine callMeetsLeft_over_or_of D n8 hF hH hN hJ' C S F hk hE fun Op _ _ _ V h => ?_
  obtain ⟨T₀, E, E'⟩ := epochs_add _ (epochs_fewer h (callMeetsServe_more J _ N))
  exact callMeetsAlone_all Op n8 hH hN hJ C V E E'

/-- **The join, from a rest**, `n ≥ 8`: as `callMeetsServe_over_or_never` of task 8107, with `CallMeetsAloneRest` in place of `CallMeetsServeRest`, and the same epochs. -/
theorem callMeetsAlone_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callMeetsServeJoin w.1.n J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsAloneRest r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callMeetsServe_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callMeetsAlone_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallMeetsAlone
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
