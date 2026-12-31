module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchClear

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` with a firm `j` is over in time if `l` is served

Hub task 8072, after 8053 (`SevenLastHomeInPerchClear.lean`); the lemmas about the run (`PerchFirmAt`, `PerchFirmRun`) were made more general in task 8091, which continues this file (`SevenLastHomeInPerchFirmLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: one kind of state of `PerchFirm`.  None of its three colour cases is removed in full, and `Perch` is **not** removed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and the others of this half are its *companions*.  *Row* means the row under `X`; a later colour means a lower row.
8053 left `PerchFirm`: some companion is shallow, `Clear`, `Snug` (a target under its row is at most `1/4` under it, and belongs to the closest follower of the colour of the leader of its own half), and `j` is *firm*: `l'` cannot call it down.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`PerchFirmServed`**, a condition on the state at `t`: `l` has the colour of `j` and rests on the row of this colour (*it is served*); this colour is not after that of `l'`; some follower has the colour of `l'`; and some follower of the half of `l` has a colour after that of `j`, other than that of `l'`.
* **`perchFirm_served_ends`**: `Perch` with `PerchFirm` and `PerchFirmServed`: the start is over within `calmEpochs J N` epochs, the bound of 8009.
* **`PerchFirmLeft`**, `HomePerchFirmLeft`: `PerchFirm` without `PerchFirmServed`.  It is part of the old residual (`PerchFirmLeft.firm`, `HomePerchFirmLeft.firm`), and what is taken out is over in time.
* **`PerchFirmLeft.cases`**: what is left, case by case.  **`PerchFirmLeft.same`**: if `l` and `l'` have the colour of `j`, what is left is only that `l` does not rest on its row.
* **`over_or_homePerchFirmLeft`** puts it into the residual of case B, with `crestEpochs + calmEpochs` epochs, as many as in 8053.

## Why

* **At `t`** the half of `l` rests on its rows (`SevenLastHomeInPerchClose.snug_rest`), and by `Snug` every companion of `j` does so too, but for the caller of `l'`, which may be on its way to a call.
* **What is followed** (`PerchFirmRun`, one event: `PerchFirmRun.next`).  `l` rests for ever; `j` does not rise, and does not go under its row; every other follower rests on its row, or it is the caller of `l'` and its call does not go back; `l'` stays up.
  * *`l`*, in the states that are taken out here: a good look finds a final phase for the level `X`, since `l` is on no ray of a service (`PerchFirmAt.reads`), and then it stays (`PerchFirmAt.stays`).  A blind one cannot take it down, since a follower of its half has its row lower.
  * *The followers*, with `l'` on its base column: only `l'` is off its row, so only its caller moves out, and `j` goes back to its row (`PerchFirmAt.called`).  With `l'` off it, a companion that aims too low would make a leader blind for ever (`perchFirm_low`, by `calm_stout` of 8009 and `SevenLastHomeInStalled.Lost.ends`).
  * *`l'`*: a good look shows a state in order, with the targets, unless its caller is still on its row with a target off it (`PerchFirmAt.order`).  In order the start is over.  So the call is about to begin, and this look does not lower `l'` (`PerchFirmRun.lead_rises`).
* **The end** (`PerchFirmRun.ends`).  `l'` has a good look within `blindEpochs` epochs (`SevenLastHomeAlone.blind_over`).  One epoch later its caller is off its row, and stays off it (`PerchFirmRun.keep`).  From then on `l'` has no good look, so it is blind for `blindEpochs` epochs, and the start is over.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`.  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).
*Team* is `tm : Team` (`tm'` at a second time), *Even* is `ho` (`n` even).  *Places* is `C : PerchFirmAt`.  *Quiet* is `hH`, `hW` (no `HomeX`, no `WaitX` at any height), *In* is `hin` (no leader is outside).  *Look* is `hT : Turn` (what the robot does), *Good* is `hS : Snd` (its view is good), *Looks* is `hl` (the robot looks at `t`).  *Run* is `S : PerchFirmRun` at `t`, *Core'* is `K' : NearCore` at `t + 1`.  *Hue* is `hue` (`l` has the colour of `j`).
*Turn* is `tu`: the colour of `j` is not after that of `l'`, or `j` is on its row.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchFirmLeft`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs + calmEpochs` | PROVED: over in time, or `HomePerchFirmLeft` for one of the two leaders |
| `over_or_firmLeft` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, `h : HomePerchFirm` | PROVED: over in time, or `HomePerchFirmLeft` |
| `over_or_perchFirmLeft` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `h' : PerchFirm` | PROVED: over in time, or `PerchFirmLeft` |
| `HomePerchFirmLeft.firm`, `PerchFirmLeft.firm` | `h` (the state) | PROVED: `HomePerchFirm`, `PerchFirm` |
| `PerchFirmLeft.cases` | Duo, Team, `h : Perch`, `E : Early`, `S : PerchFirmLeft` | PROVED, the state at `t`: the cases that are left |
| `PerchFirmLeft.same` | Duo, Team, `h : Perch`, `E : Early`, `S : PerchFirmLeft`, Hue, `hue'` (`l'` has the colour of `j`) | PROVED, the state at `t`: `l` does not rest on its row |
| `perchFirm_late` | Duo, Team, `h : Perch`, `E : Early`, Hue, `last` (`l'` has not the last colour) | PROVED, the state at `t`: the last condition of `PerchFirmServed` |
| **`perchFirm_served_ends`** | Open, `8 ≤ n`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `P : PerchFirm`, `V : PerchFirmServed` | PROVED: impossible, so the start is over by `T` |
| `perchFirm_core` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Inside, `h : Perch`, Hue, `hk` (`k` is in the half of `l`), `kl` (it has not the colour of `l'`), `hz` (its target is not under its row) | PROVED: `NearCore` at `t` |
| `perchFirm_run` | Open, `8 ≤ n`, Bounds', Rooted, `hE` with `1 + (N + 2)`, Exit (`hE1`), Home, Inside, `h : Perch`, `P : PerchFirm`, Hue, `rest` (`l` rests on the row of `j`), `call` (some follower has the colour of `l'`), `hk`, `kl` (as in `perchFirm_core`) | PROVED: Run at `t` |
| **`PerchFirmRun.ends`** | Open, `8 ≤ n`, Bounds, Run, Turn, `hq` (`q` is at least `tailEpochs`), `stay` (`l` does not dive at an event after which `q` epochs are left), `hE` with `2 * blindEpochs + 1 + q` | PROVED: impossible, so the start is over by `T` |
| `PerchFirmRun.stays` | Open, `8 ≤ n`, Bounds', Run, `kj` (the colour of `k` is after that of `j`), `hE` with `tailEpochs` from `t + 1` | PROVED, one event: `l` does not dive |
| `PerchFirmRun.turn_next` | Duo, Run, Turn | PROVED, one event: Turn again |
| `PerchFirmRun.keep` | Duo, Run, `S'` (Run at `t + 1`), `ip` (`p` is a follower), `pj` (`p` is not `j`) | PROVED, one event: `p` off its row, or its target, stays off it |
| **`PerchFirmRun.next`** | Open, `8 ≤ n`, Bounds, Run, `hs` (`l` stays at this event), `hE` with `tailEpochs` from `t + 1` | PROVED, one event: the state again |
| `PerchFirmRun.mates_next` | Open, `8 ≤ n`, Bounds, Run, Core', `tm'` (Team at `t + 1`), `E1` with `1 + restEpochs J N` from `t + 1` | PROVED, one event: the followers other than `j` |
| `PerchFirmRun.last_next` | Open, `8 ≤ n`, `ht`, Run | PROVED, one event: `j` |
| `PerchFirmRun.lead_rises` | Open, `8 ≤ n`, `ht`, Run, Looks and Look for `l'` | PROVED, one look: `l'` does not aim lower than its place |
| `PerchFirmRun.lead_stays` | Open, `8 ≤ n`, `ht`, Run, Core', `q1` (the target of `l` at `t + 1` is not outside) | PROVED, one event: `l` stays, or it aims under its row on its base column, and then no follower is more than `3/4` under that row |
| `PerchFirmRun.good` | Open, `8 ≤ n`, `ht`, Run, Looks and Good for `l'`, Turn | PROVED: the caller of `l'` is on its row, with its target off it |
| `perchFirm_low` | Open, `8 ≤ n`, Bounds, `K : NearCore`, Team, `F : Firm` for `j`, `hc` (`k` has not the colour of `l`), `hj` (`j` does not rise, nor aim under its row), `gj`, `ig`, `og` (`g` is a companion of `j`), `hy` (`g` is not above its row), `hE` with `1 + restEpochs J N` | PROVED: `g` aims at most `1/4` under its row, and not under it if it is not the caller of `l'` |
| `perchFirm_extra` | Duo, Team, `8 ≤ n` | PROVED: a follower besides four given robots |
| `PerchFirmRun.out` | Run, Duo | PROVED: no leader is outside |
| `perchFirm_step` | `e1`, `e2` (the robot goes a part of its way) | PROVED: its heights over its row |
| `perchFirm_not_caller` | `hl` (`l'` is the leader), `F : Firm`, `oj` (`j` is in its half) | PROVED: `j` is not its caller |
| `perchFirm_caller` | Duo, Team at two times, `h : Caller` | PROVED: a caller is one at all times |
| `PerchFirmAt.called` | Places, Team, Even, `8 ≤ n`, `home` (each leader is on its base column), `hi` (`i` is a follower), Look for `i` | PROVED, one look: where `i` aims |
| `PerchFirmAt.order` | Places, Team, Even, `hy` (targets are in their columns), `hI : InFinal` as `l'` sees it, `hl'` (`l'` rests), Turn, `ha` (`a` is a present colour), `hc` (some follower has the colour of `l'`), `old` (no call of `l'` is about to begin) | PROVED, one state: in order with the targets |
| `PerchFirmAt.stays` | Places, Team, Even, `8 ≤ n`, Quiet, In, `hc` (as above), Look and Good for `l` | PROVED, one look: `l` stays |
| `PerchFirmAt.reads` | Places, Team, Even, `8 ≤ n`, `hp` (`p` is a leader), Good for `p` | PROVED, one view: a final phase for the level `X` |
| `PerchFirmAt.two` | Places, Team, Even, `8 ≤ n` | PROVED: two followers of the half of `l` that do not call `l'` |
| `PerchFirmAt.idle`, `PerchFirmAt.zero` | Places, `hg` (`g` is a follower), `no` (it does not call `l'`), and `og` (it is in the half of `l`) or `gj` (it is not `j`) | PROVED: it calls no leader; it rests on its row |
| `PerchFirmAt.jb`; `PerchFirmAt.kj`, `PerchFirmAt.lrow`, `PerchFirmAt.lrow'` | Places, and Team for the first | PROVED: `j` is not in the half of `l`; `k` is not `j`, `l` is on its row, `l'` is not |
| `PerchFirmAt`, `PerchFirmRun`, `PerchFirmServed`, `PerchFirmLeft`, `InPerchFirmLeft`, `HomePerchFirmLeft` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes).  Repeated here: `perchFirm_core` is the proof of `SevenLastHomeInPerchClear.perchClear_core`, which needs that `j` is not firm, with the colour of `k` in the place of that; `perchFirm_extra` is a step of `SevenLastHomeInStalled.lost_of_perch`.

## Not covered here

* **`PerchFirmLeft`**: not treated in this file; task 8091 (`SevenLastHomeInPerchFirmLeft.lean`) ends the last three cases below, and a part of the second.  By `PerchFirmLeft.cases` (with `Early`) its cases are:
  * *`l` has not the colour of `j`*: it looks at `t`;
  * *`l` has the colour of `j`, but does not rest on its row*: it is at `X`, or between, or it has an old target.  If `l'` has the colour of `j` too, only this case is left (`PerchFirmLeft.same`);
  * *`l` rests on its row, and the colour of `j` is after that of `l'`*;
  * *`l` rests on its row, and no follower has the colour of `l'`*;
  * *`l` rests on its row, `l'` has the last colour, and the half of `l` has no other colour after that of `j`*.
* **Whether an admitted run reaches `PerchFirmLeft`, or a state that is taken out here**: not treated.  It is not proved that a state taken out here is not over at `t`, and strictness of the inclusion in `HomePerchFirm` has no witness in Lean.
* **A foreign colour is read** (`Foreign`), and **the target of `l'` outside** (`OutRest`): kept in `HomePerchFirmLeft` as they are.
* **A leader off its base column at `t`** (with `Drift`); case C; **`n = 6`**; odd teams; case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeInPerchFirm

/-! ## 1. One state -/

section state

open Service (InOrder)
open SevenMixed (Turn Snd)
open SevenOver (HomeX WaitX)
open SevenLastBadInside (Shown)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half)
open SevenLastHomeInFallen (Firm)
open SevenLastHomeInNearCalm (calm_row calm_way_zero calm_seen)

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {a : Fin m} {f g i j k l l' p : Fin n} {b b' β X Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- **Places `x` and targets `y` that are followed.**  `l` rests on its base column on the row of `j`, whose colour it has.  `j`, in the half of `l'`, is firm and does not rise, `0` to `1/4` above its row.
Every other follower rests on its row, or it is the caller of `l'`, on its calling side, its call not going back.  `k`, in the half of `l`, has another colour than `l'` (and than `j`, by `own`). -/
structure PerchFirmAt (x y : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b b' : ℝ) (l l' j k : Fin n) (X : ℝ) : Prop where
  lead : Leads x b l
  lead' : Leads x b' l'
  third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')
  ne : b ≠ b'
  hue : col l = col j
  fj : Foll n (x j).1 ∧ Own b' (x j).1
  firm : ¬ Caller col x b' l' j
  sits : x l = (b, rowOf col X j)
  rest : y l = x l
  mates : ∀ g, Foll n (x g).1 → g ≠ j → ((Own b' (x g).1 ∧ gap col y X g ≤ gap col x X g ∧ gap col x X g ≤ 0 ∧ -(1 / 4) ≤ gap col y X g) ∨
    (Own b (x g).1 ∧ 0 ≤ gap col x X g ∧ gap col x X g ≤ gap col y X g ∧ gap col y X g ≤ 1 / 4)) ∧ (gap col y X g = 0 ∨ Caller col x b' l' g)
  own : ∀ g, Foll n (x g).1 → Own b (x g).1 → col g ≠ col j
  strip : 0 ≤ gap col y X j ∧ gap col y X j ≤ gap col x X j ∧ gap col x X j ≤ 1 / 4
  high : X - 1 / 3 ≤ (x l').2
  fk : Foll n (x k).1 ∧ Own b (x k).1
  late : col k ≠ col l'

/-- A follower but `j` is on its row with its target, or it is the caller of `l'`. -/
theorem PerchFirmAt.zero (C : PerchFirmAt x y col b b' l l' j k X) (hg : Foll n (x g).1) (gj : g ≠ j) (no : ¬ Caller col x b' l' g) : gap col x X g = 0 ∧ gap col y X g = 0 := by
  obtain ⟨h, h'⟩ := C.mates g hg gj
  have h' := h'.resolve_right no
  refine ⟨?_, h'⟩
  rcases h with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ <;> linarith

theorem PerchFirmAt.jb (C : PerchFirmAt x y col b b' l l' j k X) (tm : Team x col e) : ¬ Own b (x j).1 := fun h =>
  C.ne (own_unique C.lead.1 C.lead'.1 (tm.onCol C.fj.1) h C.fj.2)

theorem PerchFirmAt.kj (C : PerchFirmAt x y col b b' l l' j k X) : k ≠ j := fun h => C.own k C.fk.1 C.fk.2 (by rw [h])

theorem PerchFirmAt.lrow (C : PerchFirmAt x y col b b' l l' j k X) : gap col x X l = 0 := by
  unfold gap rowOf; rw [C.sits, C.hue]; unfold rowOf; ring

theorem PerchFirmAt.lrow' (C : PerchFirmAt x y col b b' l l' j k X) : gap col x X l' ≠ 0 := by
  have := calm_row col X l'
  have := C.high
  unfold gap; intro h; linarith

/-- No follower of the half of `l` calls `l`, and `j` does not call `l'`. -/
theorem PerchFirmAt.idle (C : PerchFirmAt x y col b b' l l' j k X) (hg : Foll n (x g).1) (og : Own b (x g).1) (no : ¬ Caller col x b' l' g) : ∀ β p, Leads x β p → ¬ Caller col x β p g := fun β p hp h => by
  rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact C.own g hg og (h.2.1.trans C.hue)
  · exact no h

/-- Two followers of the half of `l` that are the callers of no leader; the first is `k`. -/
theorem PerchFirmAt.two (C : PerchFirmAt x y col b b' l l' j k X) (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) :
    ¬ Caller col x b' l' k ∧ ∃ g, g ≠ k ∧ g ≠ j ∧ Foll n (x g).1 ∧ Own b (x g).1 ∧ ¬ Caller col x b' l' g := by
  have hk : ¬ Caller col x b' l' k := fun h => C.late h.2.1
  refine ⟨hk, ?_⟩
  have h3 := SevenLateSignals.half_three tm ho n8 C.lead.1
  have h2 := Finset.pred_card_le_card_erase (s := halfOf x b) (a := k)
  obtain ⟨g, m1, g', m2, ne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf x b).erase k).card by omega)
  have key : ∀ g ∈ (halfOf x b).erase k, g ≠ k ∧ g ≠ j ∧ Foll n (x g).1 ∧ Own b (x g).1 := fun g hg => by
    obtain ⟨gk, hg⟩ := Finset.mem_erase.1 hg
    obtain ⟨fg, og⟩ := mem_half.1 hg
    exact ⟨gk, fun h => C.jb tm (h ▸ og), fg, og⟩
  by_cases h : Caller col x b' l' g
  · refine ⟨g', (key g' m2).1, (key g' m2).2.1, (key g' m2).2.2.1, (key g' m2).2.2.2, fun h' => ne ?_⟩
    exact SevenLastManyLeader.closest_one tm ho C.lead'.1 h.1 h'.1 (h.2.2 g' h'.1 h'.2.1) (h'.2.2 g h.1 h.2.1)
  · exact ⟨g, (key g m1).1, (key g m1).2.1, (key g m1).2.2.1, (key g m1).2.2.2, h⟩

/-- **A good view of a leader is a final phase for the level `X`**: `l` on the row of `j` is on no ray of a service. -/
theorem PerchFirmAt.reads (C : PerchFirmAt x y col b b' l l' j k X) (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨nk, g, gk, gj, fg, og, ng⟩ := C.two tm ho n8
  obtain ⟨k0, -⟩ := C.zero C.fk.1 C.kj nk
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x p a) Ξ ∨ InFinal n (palette col) (seenBy col x p a) Ξ := hI
  rcases hI with hI | hI
  · exfalso
    obtain ⟨S, -⟩ := SevenSeenService.serve_of tm hp hI
    have hl : (x l).1 = b := by rw [C.sits]
    have top : (x l).2 = Ξ := by
      obtain ⟨f, hf, of, s, -, -, -, -, -, ex, -⟩ := S.lead b l C.lead
      have := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact hl)
      rw [ex, this, onWay_zero]
    have e1 : (x l).2 = rowOf col X j := by rw [C.sits]
    have e2 : (x k).2 = rowOf col X k := by unfold gap at k0; linarith
    have r1 := calm_row col X j
    rcases (S.foll k C.fk.1).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, P, hP, op, h, -⟩
    · have h : (rk (palette col) (col k) : ℝ) = rk (palette col) (col j) := by
        rw [e2, ← top, e1] at h; unfold rowOf row at h; linarith
      have h : rk (palette col) (col k) = rk (palette col) (col j) := by exact_mod_cast h
      exact C.own k C.fk.1 C.fk.2 (rk_inj (mem_palette col k) (mem_palette col j) h)
    · rw [e2, ← top, e1] at h; unfold rowOf row at h r1; linarith
    · obtain rfl := own_unique C.lead.1 hP.1 (tm.onCol C.fk.1) C.fk.2 op
      obtain rfl := tm.lead_one C.lead hP
      rw [← onWay_one b Ξ (signalFor col x b Ξ k)] at h
      rw [h] at hl
      exact one_ne_zero (calm_way_zero tm hP.1 C.fk.1 op hl)
  · obtain rfl := SevenHaltSix.reading_kept tm ho hp hI gk.symm C.fk.1 fg k0 (C.zero fg gj ng).1 (C.idle C.fk.1 C.fk.2 nk) (C.idle fg og ng)
    exact ⟨a, ha, hI⟩

/-- **A good look of `l`: it stays.**  `hc`: some follower has the colour of `l'`. -/
theorem PerchFirmAt.stays (C : PerchFirmAt x y col b b' l l' j k X) (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (hc : ∃ f, Foll n (x f).1 ∧ col f = col l') (hT : Turn col x l ρ z) (hS : Snd col x l) : z = x l := by
  obtain ⟨a, ha, hI⟩ := C.reads tm ho n8 C.lead hS
  have hl : (x l).1 = b := by rw [C.sits]
  have hl2 : (x l).2 = rowOf col X j := by rw [C.sits]
  obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go tm ho C.lead hT hH hW hin ha hI ⟨k, C.fk.1, (C.zero C.fk.1 C.kj (C.two tm ho n8).1).1⟩
  have stay : zt = x l → z = x l := fun h => by rw [ez, h]; unfold partWay; ext <;> simp
  rcases h with ⟨h | ⟨β, P, hP, hb, h⟩, -⟩ | ⟨-, z1, ⟨f, hf, h, z2⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩⟩
  · exact absurd hl h
  · obtain ⟨-, rfl⟩ := (C.third β P hP).resolve_left fun h => hb h.1
    obtain ⟨f, hf, h'⟩ := hc
    exact absurd h' (h f hf)
  · obtain rfl : f = j := by
      by_contra fj
      rcases (C.mates f hf fj).1 with ⟨o, -, h1, -⟩ | ⟨o, h1, -⟩
      · rcases h with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact C.ne (own_unique C.lead.1 C.lead'.1 (tm.onCol hf) h2 o)
        · linarith
      · rcases h with ⟨-, h2⟩ | ⟨h2, -⟩
        · linarith
        · exact h2 o
    exact stay (Prod.ext (z1.trans hl.symm) (z2.trans hl2.symm))
  · exact stay h
  · exact absurd hl2 (h _ (rk_pos (mem_palette col j)) (rk_le _ _))

/-- **A good look of `l'` while no call is about to begin: with the targets the state is in order.** -/
theorem PerchFirmAt.order (C : PerchFirmAt x y col b b' l l' j k X) (tm : Team x col e) (hy : ∀ f, Foll n (x f).1 → (y f).1 = (x f).1) (hI : InFinal n (palette col) (seenBy col x l' a) X) (hl' : y l' = x l') (tu : col j ≤ col l' ∨ gap col x X j = 0)
    (ho : ¬ Odd n) (ha : a ∈ palette col) (hc : ∃ f, Foll n (x f).1 ∧ col f = col l') (old : ∀ g, Foll n (x g).1 → Caller col x b' l' g → gap col x X g = 0 → gap col y X g = 0) : InOrder col x y X := by
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l' := fun hf h => tm.not_foll C.lead' (h ▸ hf)
  have ll : l ≠ l' := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  have cf : ∀ f, Foll n (x f).1 → (fun j => if j = l' then a else col j) f = col f := fun f hf => ite_eq_right (nl hf)
  have hI' := hI
  rw [calm_seen] at hI'
  -- places on the row: so are the targets
  have zero : ∀ f, Foll n (x f).1 → gap col x X f = 0 → gap col y X f = 0 := fun f hf h => by
    by_cases fj : f = j
    · subst fj; linarith [C.strip.1, C.strip.2.1]
    · rcases (C.mates f hf fj).2 with h' | h'
      exacts [h', old f hf h' h]
  have jpos : gap col x X j ≠ 0 → 0 < gap col x X j := fun h => lt_of_le_of_ne (C.strip.1.trans C.strip.2.1) (Ne.symm h)
  -- the caller of `l` can be `j` only
  have call : ∀ f, Foll n (x f).1 → gap col x X f ≠ 0 → (f ≠ j ∧ Caller col x b' l' f ∧ Towards x b' f (gap col x X f)) ∨ (f = j ∧ Caller col x b l j) := fun f hf h => by
    by_cases fj : f = j
    · subst fj
      refine .inr ⟨rfl, ?_⟩
      have h0 : gap col x (X + 0) f = gap col x X f := by rw [add_zero]
      obtain ⟨-, -, ⟨β, P, hP, hc, near, tw⟩, -⟩ := SevenLastHomeInTop.calls_of cf hI' hf (by rw [h0]; exact h)
      rw [h0] at tw
      have no := (tw.resolve_left fun h' => absurd h'.1 (jpos h).not_gt).2
      rcases C.third β P hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hf, C.hue.symm, fun f' hf' hc' => near f' hf' (hc'.trans C.hue)⟩
      · exact absurd C.fj.2 no
    · have h1 := (C.mates f hf fj).2.resolve_left fun h' => h (by rcases (C.mates f hf fj).1 with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ <;> linarith)
      refine .inl ⟨fj, h1, ?_⟩
      rcases (C.mates f hf fj).1 with ⟨o, -, h2, -⟩ | ⟨o, h2, -⟩
      · exact .inl ⟨lt_of_le_of_ne h2 h, o⟩
      · exact .inr ⟨lt_of_le_of_ne h2 (Ne.symm h), fun o' => C.ne (own_unique C.lead.1 C.lead'.1 (tm.onCol hf) o o')⟩
  have one : ∀ f f', Foll n (x f).1 → Foll n (x f').1 → gap col x X f ≠ 0 → gap col x X f' ≠ 0 → col f' = col f := fun f f' hf hf' h h' => by
    have h0 : ∀ f, gap col x (X + 0) f = gap col x X f := fun f => by rw [add_zero]
    exact (SevenLastHomeInTop.calls_of cf hI' hf (by rw [h0]; exact h)).2.1 f' hf' (by rw [h0]; exact h')
  have some : ∀ {f}, Foll n (x f).1 → (gap col x X f ≠ 0 ∨ gap col y X f ≠ 0) → gap col x X f ≠ 0 := fun hf h => h.elim id fun h h' => h (zero _ hf h')
  have dl : LeadDone col x y X b l := ⟨⟨j, C.fj.1, C.hue.symm⟩, by rw [C.sits]; unfold rowOf; rw [C.hue], C.rest⟩
  have rl' := calm_row col X l'
  have hh := C.high
  -- where `l'` is
  have wl' : LeadWaits x y X b' l' ∨ (LeadMoves col x y X b' l' ∧ ∃ f, Caller col x b' l' f ∧ |gap col x X f| = 1 / 4 ∧ gap col y X f = gap col x X f) ∨ (LeadHome col x y X b' l' ∧ ∀ f, Foll n (x f).1 → gap col x X f = 0) := by
    by_cases on : (x l').1 = b'
    · rcases SevenSeenOver.home_place tm (fun f hf => nl hf) hI C.lead' on with ⟨h, -⟩ | h | ⟨-, h2, f, hf, hc, hC, hg⟩ | ⟨h, -, h3⟩
      · exfalso
        rw [ite_eq_left rfl] at h
        have : (0 : ℝ) ≤ rk (palette col) a := Nat.cast_nonneg _
        unfold row at h; linarith
      · exact .inl ⟨Prod.ext on h, hl'⟩
      · rw [ite_eq_right (nl hf)] at hC hg
        have eo : off (palette col) X (x f, col f) = gap col x X f := by unfold off gap rowOf; rfl
        rw [eo] at hg
        have tw := hC.2.2
        rw [eo] at tw
        have g0 : gap col x X f ≠ 0 := fun h => by rw [h] at hg; norm_num at hg
        rcases call f hf g0 with ⟨fj, cl, -⟩ | ⟨rfl, -⟩
        · have eg : gap col y X f = gap col x X f := by
            rcases (C.mates f hf fj).1 with ⟨-, h3, h4, h5⟩ | ⟨-, h3, h4, h5⟩
            · rw [abs_of_nonpos h4] at hg; linarith
            · rw [abs_of_nonneg h3] at hg; linarith
          refine .inr (.inl ⟨⟨on, by rw [hl']; exact on, by rw [hl']; linarith, by rw [hl'], h2, f, cl, Prod.ext (hy f hf) (by unfold gap at eg; linarith), hg, tw⟩, f, cl, hg, eg⟩)
        · exact absurd tw (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [absurd h (jpos g0).not_gt, h C.fj.2])
      · -- the colour that is shown is that of a robot, so of a follower
        exfalso
        obtain ⟨f, hf, hc⟩ : ∃ f, Foll n (x f).1 ∧ col f = a := by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
          rcases tm.foll_or i with h' | ⟨β, h'⟩
          · exact ⟨i, h', rfl⟩
          · rcases C.third β i h' with ⟨-, rfl⟩ | ⟨-, rfl⟩
            exacts [⟨j, C.fj.1, C.hue.symm⟩, hc]
        exact h f hf (by rw [ite_eq_right (nl hf), ite_eq_left rfl]; exact hc)
    · obtain ⟨all, f, hf, of, s, s0, s1, ex⟩ := SevenSeenOver.off_ray hI (fun f hf => nl hf) C.lead' on
      refine .inr (.inr ⟨⟨fun f hf => ?_, .inl ⟨f, hf, of, s, s, s0, le_rfl, s1, ex, hl'.trans ex⟩⟩, all⟩)
      have h1 := all f hf
      have h2 := zero f hf h1
      unfold gap at h1 h2
      exact ⟨by linarith, Prod.ext (hy f hf) (by linarith)⟩
  refine ⟨.inr ⟨fun f hf => ?_, fun f hf h => ?_, fun f hf h => ?_, fun f hf h => ?_, fun β p hp => ?_, fun f hf h => ?_⟩, fun β p hp h => ?_⟩
  · refine ⟨hy f hf, ?_⟩
    by_cases fj : f = j
    · subst fj; obtain ⟨h1, h2, h3⟩ := C.strip
      exact ⟨abs_le.2 ⟨by linarith, h3⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rcases (C.mates f hf fj).1 with ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩ <;> exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rcases call f hf h with ⟨fj, cl, tw⟩ | ⟨rfl, cl⟩
    · refine ⟨b', l', C.lead', cl, tw, fun h' => ?_⟩
      exfalso
      rcases (C.mates f hf fj).1 with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ <;> nlinarith
    · exact ⟨b, l, C.lead, cl, .inr ⟨jpos h, C.jb tm⟩, fun _ => dl⟩
  · have hx := some hf (.inr h)
    rcases call f hf hx with ⟨fj, cl, tw⟩ | ⟨rfl, cl⟩
    · refine ⟨b', l', C.lead', cl, ?_, fun h' => .inr ?_⟩
      · rcases tw with ⟨h1, o⟩ | ⟨h1, o⟩
        · refine .inl ⟨?_, o⟩
          rcases (C.mates f hf fj).1 with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> linarith
        · refine .inr ⟨?_, o⟩
          rcases (C.mates f hf fj).1 with ⟨-, -, h2, -⟩ | ⟨-, -, h2, -⟩ <;> linarith
      · rcases wl' with h1 | ⟨-, f', cl', -, e'⟩ | ⟨-, h1⟩
        · exact h1
        · exfalso
          obtain rfl := SevenLastManyLeader.closest_one tm ho C.lead'.1 cl.1 cl'.1 (cl.2.2 f' cl'.1 cl'.2.1) (cl'.2.2 f cl.1 cl.2.1)
          rw [e'] at h'; nlinarith
        · exact absurd (h1 f hf) hx
    · refine ⟨b, l, C.lead, cl, .inr ⟨lt_of_le_of_ne C.strip.1 (Ne.symm h), C.jb tm⟩, fun h' => ?_⟩
      exfalso
      nlinarith [C.strip.1, C.strip.2.1]
  · intro β p hp op cl
    have hx := some hf (h.imp ne_of_gt ne_of_gt)
    rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact dl
    · exfalso
      by_cases fj : f = j
      · exact C.firm (fj ▸ cl)
      · rcases (C.mates f hf fj).1 with ⟨-, h1, h2, -⟩ | ⟨o, -⟩
        · rcases h with h | h <;> linarith
        · exact C.ne (own_unique C.lead.1 C.lead'.1 (tm.onCol hf) o op)
  · rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl dl
    · exact .inr (wl'.imp id (.imp And.left And.left))
  · have hx := some hf h
    refine ⟨fun f' hf' h' => one f f' hf hf' hx (some hf' h'), fun β p hp => ?_⟩
    rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => dl, fun _ => .inr dl⟩
    · rcases call f hf hx with ⟨-, cl, -⟩ | ⟨rfl, -⟩
      · rw [cl.2.1]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
      · refine ⟨fun h => absurd h (not_lt.2 (tu.resolve_right hx)), fun h => .inl ?_⟩
        rcases wl' with h1 | ⟨-, f', cl', g', -⟩ | ⟨-, h1⟩
        · exact h1
        · exfalso
          have := one f f' hf cl'.1 hx (fun h => by rw [h] at g'; norm_num at g')
          exact h.ne (this.symm.trans cl'.2.1)
        · exact absurd (h1 f hf) hx
  · rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd C.hue.symm (h j C.fj.1)
    · obtain ⟨f, hf, h'⟩ := hc
      exact absurd h' (h f hf)

/-- **One look of a follower `i` that rests, both leaders on their base columns**: `j` does not rise and does not go under its row; any other one stays on its row, or it is the caller of `l'` and its call does not go back. -/
theorem PerchFirmAt.called (C : PerchFirmAt x y col b b' l l' j k X) (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    (i = j → 0 ≤ z.2 - rowOf col X j ∧ z.2 - rowOf col X j ≤ gap col x X j) ∧
      (i ≠ j → ((Own b' (x i).1 ∧ z.2 - rowOf col X i ≤ gap col x X i ∧ gap col x X i ≤ 0 ∧ -(1 / 4) ≤ z.2 - rowOf col X i) ∨
        (Own b (x i).1 ∧ 0 ≤ gap col x X i ∧ gap col x X i ≤ z.2 - rowOf col X i ∧ z.2 - rowOf col X i ≤ 1 / 4)) ∧ (z.2 - rowOf col X i = 0 ∨ Caller col x b' l' i)) := by
  obtain ⟨nk, g, gk, gj, fg, og, ng⟩ := C.two tm ho n8
  have near : |gap col x X i| ≤ 1 / 4 := by
    by_cases ij : i = j
    · subst ij; obtain ⟨h1, h2, h3⟩ := C.strip; exact abs_le.2 ⟨by linarith, h3⟩
    · rcases (C.mates i hi ij).1 with ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : ∃ f, f ≠ i ∧ Foll n (x f).1 ∧ gap col x X f = 0 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p f := by
    by_cases ki : k = i
    · exact ⟨g, fun h => gk (h.trans ki.symm), fg, (C.zero fg gj ng).1, C.idle fg og ng⟩
    · exact ⟨k, ki, C.fk.1, (C.zero C.fk.1 C.kj nk).1, C.idle C.fk.1 C.fk.2 nk⟩
  -- who is called is called by `l'`
  have wants : ∀ {β p}, SevenSeenOver.Wants col x X β p i → β = b' ∧ p = l' := fun {β p} ⟨hp, _, h⟩ => by
    rcases C.third β p hp with ⟨-, rfl⟩ | h'
    exacts [absurd C.lrow h, h']
  have ez : z.2 - rowOf col X i = gap col x X i + (z.2 - (x i).2) := by unfold gap; ring
  have go := SevenSeenOver.foll_go tm ho hi hT home near h3
  refine ⟨fun ij => ?_, fun ij => ?_⟩
  · subst ij
    obtain ⟨h1, h2, h3⟩ := C.strip
    have g0 := h1.trans h2
    rcases go with h | ⟨γ, d, c0, c1, e2, ⟨-, ⟨β, p, hw, -⟩, -⟩ | ⟨-, ⟨β, p, hw⟩, -⟩ | ⟨rfl, -⟩⟩
    · rw [ez, h]; constructor <;> linarith
    · obtain ⟨rfl, rfl⟩ := wants hw; exact absurd hw.2.1 C.firm
    · obtain ⟨rfl, rfl⟩ := wants hw; exact absurd hw.2.1 C.firm
    · rw [ez, e2]; constructor <;> nlinarith [mul_nonneg c0 g0, mul_nonneg (sub_nonneg.2 c1) g0]
  · obtain ⟨sh, or⟩ := C.mates i hi ij
    have cl : gap col x X i ≠ 0 → Caller col x b' l' i := fun h => or.resolve_left fun h' => h (by rcases sh with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ <;> linarith)
    rcases go with h | ⟨γ, d, c0, c1, e2, ⟨rfl, ⟨β, p, hw, o⟩, -⟩ | ⟨rfl, ⟨β, p, hw⟩, no, -⟩ | ⟨rfl, h⟩⟩
    · have e3 : z.2 - rowOf col X i = gap col x X i := by rw [ez, h]; ring
      rw [e3]
      refine ⟨?_, or_iff_not_imp_left.2 cl⟩
      rcases sh with ⟨o, h1, h2, h3⟩ | ⟨o, h1, h2, h3⟩
      · exact .inl ⟨o, le_rfl, h2, by linarith⟩
      · exact .inr ⟨o, h1, le_rfl, by linarith⟩
    · obtain ⟨rfl, rfl⟩ := wants hw
      refine ⟨.inl ⟨o, ?_⟩, .inr hw.2.1⟩
      rcases sh with ⟨-, h1, h2, h3⟩ | ⟨o', -⟩
      · rw [ez, e2]
        have h4 : 0 ≤ gap col x X i + 1 / 4 := by linarith
        exact ⟨by nlinarith [mul_nonneg c0 h4], h2, by nlinarith [mul_nonneg (sub_nonneg.2 c1) h4]⟩
      · exact absurd (own_unique C.lead.1 C.lead'.1 (tm.onCol hi) o' o) C.ne
    · have hq := wants hw
      obtain ⟨rfl, rfl⟩ := hq
      refine ⟨.inr ?_, .inr hw.2.1⟩
      rcases sh with ⟨o, -⟩ | ⟨o, h1, h2, h3⟩
      · exact absurd o (no _ _ hw)
      · rw [ez, e2]
        have h4 : 0 ≤ 1 / 4 - gap col x X i := by linarith
        exact ⟨o, h1, by nlinarith [mul_nonneg c0 h4], by nlinarith [mul_nonneg (sub_nonneg.2 c1) h4]⟩
    · have g0 : gap col x X i = 0 := by
        by_contra h'
        have c2 := cl h'
        rcases h with h | ⟨β, p, hp, h, h4⟩
        · exact h ⟨b', l', C.lead', c2, C.lrow'⟩
        · rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact h4 C.lrow
          · exact h.ne c2.2.1.symm
      have e3 : z.2 - rowOf col X i = 0 := by rw [ez, e2, g0]; ring
      rw [e3, g0]
      refine ⟨?_, .inl rfl⟩
      rcases sh with ⟨o, -⟩ | ⟨o, -⟩
      · exact .inl ⟨o, le_rfl, le_rfl, by norm_num⟩
      · exact .inr ⟨o, le_rfl, le_rfl, by norm_num⟩

end state

/-! ## 2. One event -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastManyEightRest (restEpochs)
open SevenLastHomeInFallen (Firm firm_at firm_other)
open SevenLastHomeInUnmarked (look_called look_beside)
open SevenLastHomeInStalled (in_team Lost)
open SevenLastHomeInPerchUnclear (unclear_home)
open SevenLastHomeInPerchNear (NearCore)
open SevenLastHomeInNearCalm (calm_row calm_over calm_col calm_quiet calm_stout tailEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p : Fin w.1.n} {t t' T N J : ℕ}

/-- **The state that is followed**: `NearCore` for `k`, the places and targets of `PerchFirmAt`, `l'` up and not outside. -/
structure PerchFirmRun (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j k : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  core : NearCore r α c b b' l l' j k False X φ t
  at_ : PerchFirmAt (plc r α c t) (tgt r α c t) w.1.col b b' l l' j k X
  firm : Firm (plc r α c t) w.1.col j
  call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l'
  up : X - 1 / 3 ≤ (tgt r α c t l').2 ∧ φ ≤ (plc r α c t l').2 ∧ φ ≤ (tgt r α c t l').2
  inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0

/-- The caller of a leader is so at all times. -/
theorem perchFirm_caller (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (tm' : Team (plc r α c t') w.1.col e) {β : ℝ} (h : Caller w.1.col (plc r α c t) β p g) :
    Caller w.1.col (plc r α c t') β p g := by
  have ig := inner_of tm h.1
  refine ⟨(D.inner t' ig).foll, h.2.1, fun f hf hc => ?_⟩
  have i' := inner_of tm' hf
  have i1 := D.inner t i'
  rw [D.column t' ig, D.column t' i1]
  exact h.2.2 f i1.foll hc

/-- A firm follower of the half of `l'` is not its caller. -/
theorem perchFirm_not_caller (hl : Leads (plc r α c t) b' l') (F : Firm (plc r α c t) w.1.col j) (oj : Own b' (plc r α c t j).1) : ¬ Caller w.1.col (plc r α c t) b' l' j := fun h => by
  obtain ⟨k, ik, hc, lt⟩ := F b' l' hl h.2.1.symm oj
  exact absurd (h.2.2 k ik.foll (hc.trans h.2.1)) (not_le.2 lt)

theorem PerchFirmRun.out (S : PerchFirmRun r α c b b' l l' j k X φ t) (D : Duo r α c e b b' l l') : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
  rintro ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.at_.sits, offs_base D.b0] at h; exact lt_irrefl _ h
  · exact absurd h (not_lt.2 S.inn.1)

/-- A follower besides four given ones. -/
theorem perchFirm_extra (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (p q g k : Fin w.1.n) :
    ∃ f, Inner w.1.n (plc r α c t f).1 ∧ f ≠ p ∧ f ≠ q ∧ f ≠ g ∧ f ≠ k := by
  obtain ⟨f, hf, hn⟩ : ∃ f ∈ halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b', f ∉ ({p, q, g, k} : Finset (Fin w.1.n)) := by
    by_contra no
    push Not at no
    have h1 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have h2 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
    have h3 : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun f h4 h5 =>
      D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h4).1) (mem_half.1 h4).2 (mem_half.1 h5).2)
    have h4 := Finset.card_union_of_disjoint h3
    have h5 := Finset.card_le_card (s := halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b') (t := {p, q, g, k}) no
    have h6 := Finset.card_le_four (a := p) (b := q) (c := g) (d := k)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨f, inner_of tm (by rcases Finset.mem_union.1 hf with hf | hf <;> exact (mem_half.1 hf).1), hn⟩

/-- **No companion of `j` aims lower than a call of `l'` allows**, if enough epochs are left (`calm_stout`, `Lost.ends`). -/
theorem perchFirm_low (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : NearCore r α c b b' l l' j k False X φ t) (tm : Team (plc r α c t) w.1.col e) (F : Firm (plc r α c t) w.1.col j) (hc : w.1.col k ≠ w.1.col l)
    (hj : rowOf w.1.col X j ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2) (gj : g ≠ j) (ig : Inner w.1.n (plc r α c t g).1) (og : Own b' (plc r α c t g).1)
    (hy : (plc r α c t g).2 ≤ rowOf w.1.col X g) (hE : r.EpochsBetween (1 + restEpochs J N) t T) :
    rowOf w.1.col X g - 1 / 4 ≤ (tgt r α c t g).2 ∧ (Caller w.1.col (plc r α c t) b' l' g ∨ rowOf w.1.col X g ≤ (tgt r α c t g).2) := by
  have D := O.duo
  by_cases cg : w.1.col l' = w.1.col g
  swap
  · have h := calm_stout O n8 hH hN hJ (not_false) K gj ig og cg hy hE
    exact ⟨by linarith, .inr h⟩
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, -⟩ := K.pair
  obtain ⟨-, T', yk⟩ := K.tied.resolve_left fun h => h.1
  have ek : (tgt r α c t k).2 = rowOf w.1.col X k := le_antisymm (T'.aim.2.trans yk.le) T'.aim.1
  have lost : ∀ {k' d}, SevenLastHomeInStalled.Bar (plc r α c t) w.1.col g k' d → ¬ (tgt r α c t g).2 < rowOf w.1.col X g - d := fun {k' d} B lo => by
    obtain ⟨f, hf, f1, f2, f3, f4⟩ := perchFirm_extra D tm n8 j k g k'
    have L : Lost r α c b b' l l' j g k' j k X φ d t := ⟨K.flat, ig, B, ⟨hy, lo⟩, K.held, K.lead'.imp (fun ⟨h1, h2⟩ => ⟨h1, K.high, h2, K.ok, .inr ⟨K.oj, K.depth⟩⟩) id,
      ⟨ij, ⟨hj.1.trans hj.2, sj.2⟩, ⟨hj.1, sj'.2⟩, F⟩, ⟨ik, ⟨yk.ge, by linarith⟩, ⟨ek.ge, by linarith⟩, firm_other D tm ik.foll K.ok hc⟩, hjk, .inl rfl, K.ok⟩
    exact L.ends O n8 hH hN hJ hf f1 f2 f3 f4 hE
  refine ⟨not_lt.1 (lost (k' := g) (.inl rfl)), or_iff_not_imp_left.2 fun no => ?_⟩
  obtain ⟨k', ik', c', lt⟩ : ∃ k', Foll w.1.n (plc r α c t k').1 ∧ w.1.col k' = w.1.col l' ∧ |(plc r α c t k').1 - b'| < |(plc r α c t g).1 - b'| := by
    by_contra h
    push Not at h
    exact no ⟨ig.foll, cg.symm, h⟩
  have := not_lt.1 (lost (k' := k') (.inr ⟨rfl, inner_of tm ik', c'.trans cg, fun β hβ o => by
    obtain rfl := own_unique (D.lead' t).1 hβ (tm.onCol ig.foll) og o
    exact lt⟩))
  linarith

/-- **A good look of `l'` in a run that is not over**: a call of `l'` is about to begin. -/
theorem PerchFirmRun.good (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : PerchFirmRun r α c b b' l l' j k X φ t) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l')
    (tu : w.1.col j ≤ w.1.col l' ∨ gap w.1.col (plc r α c t) X j = 0) : ∃ g, Caller w.1.col (plc r α c t) b' l' g ∧ gap w.1.col (plc r α c t) X g = 0 ∧ gap w.1.col (tgt r α c t) X g ≠ 0 := by
  have D := O.duo
  have tm := in_team D (S.out D)
  obtain ⟨a, ha, hI⟩ := S.at_.reads tm D.even n8 (D.lead' t) hS
  by_contra no
  push Not at no
  obtain ⟨f, hf, hc⟩ := S.call
  exact O.opn t ht (calm_over D ⟨tm, S.at_.order tm (fun f hf => calm_col D (inner_of tm hf)) hI (D.look hl).1 tu D.even ha ⟨f, hf.foll, hc⟩ fun g _ => no g⟩)

/-- **`l` stays at each event, or it dives on its base column**: a good look by `PerchFirmAt.stays`; a blind one dives only if no follower is more than `3/4` under it. -/
theorem PerchFirmRun.lead_stays (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : PerchFirmRun r α c b b' l l' j k X φ t) (K' : NearCore r α c b b' l l' j k False X φ (t + 1)) (q1 : offs b (tgt r α c (t + 1) l).1 ≤ 0) :
    plc r α c (t + 1) l = plc r α c t l ∧ (tgt r α c (t + 1) l = plc r α c t l ∨
      ((tgt r α c (t + 1) l).1 = b ∧ (tgt r α c (t + 1) l).2 < rowOf w.1.col X j ∧ ∀ g, Inner w.1.n (plc r α c t g).1 → rowOf w.1.col X j - 3 / 4 ≤ (plc r α c t g).2)) := by
  have D := O.duo
  have tm := in_team D (S.out D)
  have C := S.at_
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk⟩ := K.pair
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have b0 : (plc r α c t l).1 = b := by rw [C.sits]
  have b2 : (plc r α c t l).2 = rowOf w.1.col X j := by rw [C.sits]
  have h0 : offs b (plc r α c t l).1 = 0 := by rw [b0, offs_base D.b0]
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp h =>
    SevenHaltSix.not_outside (SevenRowGroups.ne_zero D.n5 D.even hp.1) (not_lt.1 fun h' => S.out D ⟨β, p, hp, h'⟩) h
  rcases D.one t l with ⟨γ, -, -, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · rw [e1, e2, C.rest]; refine ⟨?_, .inl rfl⟩; unfold partWay; ext <;> simp
  refine ⟨by rw [e1], ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨f, hf, hc⟩ := S.call
    exact .inl (C.stays tm D.even n8 hHX hW hin ⟨f, hf.foll, hc⟩ hT hS)
  · have base : (tgt r α c (t + 1) l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 K'.held.2)
    obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT (by rw [h0]; norm_num) hHX hW hS
    have wj := hm j ij
    rcases h with h | ⟨h, -⟩ | ⟨-, h1, h⟩
    · linarith [sj.2]
    · exact .inl (Prod.ext (base.trans b0.symm) h)
    · rcases h1.lt_or_eq with h1 | h1
      · exact .inr ⟨base, by rw [← b2]; exact h1, fun g hg => by linarith [hm g hg]⟩
      · exact .inl (Prod.ext (base.trans b0.symm) h1)

/-- **A look of `l'` does not lower it.** -/
theorem PerchFirmRun.lead_rises (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : PerchFirmRun r α c b b' l l' j k X φ t) (hl : r.Looks t l') (hT : SevenMixed.Turn w.1.col (plc r α c t) l' (δ / α) (tgt r α c (t + 1) l')) :
    (plc r α c t l').2 ≤ (tgt r α c (t + 1) l').2 := by
  have D := O.duo
  have tm := in_team D (S.out D)
  have C := S.at_
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk⟩ := K.pair
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp h =>
    SevenHaltSix.not_outside (SevenRowGroups.ne_zero D.n5 D.even hp.1) (not_lt.1 fun h' => S.out D ⟨β, p, hp, h'⟩) h
  have yk : (plc r α c t k).2 = rowOf w.1.col X k := (K.tied.resolve_left fun h => h.1).2.2
  have u1 := C.high
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨a, ha, hI⟩ := C.reads tm D.even n8 (D.lead' t) hS
    obtain ⟨zt, γ, g0, g1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) hT hHX hW hin ha hI ⟨k, ik.foll, by unfold gap; linarith⟩
    have top : (plc r α c t l').2 ≤ X := by
      by_cases on : (plc r α c t l').1 = b'
      · rcases SevenSeenOver.home_place tm (fun f hf (h : f = l') => tm.not_foll (D.lead' t) (h ▸ hf)) hI (D.lead' t) on with ⟨h, -⟩ | h | ⟨-, h, -⟩ | ⟨-, -, h⟩
        · rw [h]; exact Service.row_card_le X _
        · exact h.le
        · exact h
        · exact h
      · obtain ⟨-, f, hf, of, s, s0, s1, ex⟩ := SevenSeenOver.off_ray hI (fun f hf (h : f = l') => tm.not_foll (D.lead' t) (h ▸ hf)) (D.lead' t) on
        rw [ex]; exact (tm.way_facts (D.lead' t).1 hf of s0 s1).2.2.1
    have go : (plc r α c t l').2 ≤ zt.2 → (plc r α c t l').2 ≤ (tgt r α c (t + 1) l').2 := fun h => by
      rw [ez, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h)]
    refine go ?_
    rcases h with ⟨-, h⟩ | ⟨-, -, ⟨f, hf, h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
    · rw [h]; exact top
    · exfalso
      have fj : f ≠ j := by
        rintro rfl
        have := C.strip
        rcases h with ⟨-, h⟩ | ⟨h, -⟩
        · linarith
        · exact h C.fj.2
      have fp : ¬ Caller w.1.col (plc r α c t) b' l' f := fun cf => by
        by_cases tu : w.1.col j ≤ w.1.col l' ∨ gap w.1.col (plc r α c t) X j = 0
        swap
        · -- `j` is off its row, so all callers have its colour
          push Not at tu
          have nl : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ l' := fun hf h => tm.not_foll (D.lead' t) (h ▸ hf)
          have g0 : gap w.1.col (plc r α c t) X f ≠ 0 := by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
          have := ((hI.1 _ (SevenSeenInside.mem_seenBy (nl ij.foll)) ij.foll).2 tu.2).1 _ (SevenSeenInside.mem_seenBy (nl hf)) hf g0
          have : w.1.col f = w.1.col j := this
          exact tu.1.ne (cf.2.1.symm.trans this)
        obtain ⟨p, cp, p0, -⟩ := S.good O n8 ht hl hS tu
        obtain rfl := SevenLastManyLeader.closest_one tm D.even (D.lead' t).1 cf.1 cp.1 (cf.2.2 p cp.1 cp.2.1) (cp.2.2 f cf.1 cf.2.1)
        rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [p0] at h <;> norm_num at h
      have := (C.zero hf fj fp).1
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [this] at h <;> norm_num at h
    · rw [h]
    · rw [h]; exact top
  · obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (lt_of_le_of_lt S.inn.1 (by norm_num)) hHX hW hS
    have wj := hm j ij
    have wk := hm k ik
    have rk := calm_row w.1.col X k
    have rj := calm_row w.1.col X j
    rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
    · linarith [sj.2]
    · exact h.ge
    · linarith

/-- One part of a way, in heights over the rows. -/
theorem perchFirm_step {γ : ℝ} (e1 : plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) γ) (e2 : tgt r α c (t + 1) i = tgt r α c t i) :
    gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + γ * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) ∧ gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i := by
  unfold gap; rw [e1, e2, SevenOver.part_snd]; exact ⟨by ring, rfl⟩

/-- **`j` in one event**: it does not rise, and it does not go under its row. -/
theorem PerchFirmRun.last_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : PerchFirmRun r α c b b' l l' j k X φ t) :
    0 ≤ gap w.1.col (tgt r α c (t + 1)) X j ∧ gap w.1.col (tgt r α c (t + 1)) X j ≤ gap w.1.col (plc r α c (t + 1)) X j ∧ gap w.1.col (plc r α c (t + 1)) X j ≤ 1 / 4 := by
  have D := O.duo
  have tm := in_team D (S.out D)
  have C := S.at_
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk⟩ := K.pair
  have same : plc r α c (t + 1) = plc r α c t → ∀ i, gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := fun e1 i => by rw [e1]
  obtain ⟨-, v1, -⟩ := S.up
  obtain ⟨j1, j2, j3⟩ := C.strip
  rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · obtain ⟨h1, h2⟩ := perchFirm_step (X := X) e1 e2
    rw [h1, h2]
    exact ⟨j1, by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 j2)], by nlinarith [mul_nonneg g0 (sub_nonneg.2 j2)]⟩
  · rw [same e1]
    by_cases h' : (plc r α c t l').1 = b'
    · obtain ⟨h1, h2⟩ := (C.called tm D.even n8 (unclear_home D K.held.1 h' (S.out D)) ij.foll hT).1 rfl
      exact ⟨h1, h2, j3⟩
    · obtain ⟨f, fj, hf, lf⟩ := K.flat.mate D tm n8
      rcases look_called tm D.even hW hHX (D.lead t) (D.lead' t) K.held.1 v1 K.high h' hf fj lf ⟨ij.foll, K.oj⟩ K.depth ⟨ik.foll, K.ok⟩ C.kj sk hT with h | h
      · unfold gap at j1 j2 j3 ⊢; rw [h]; exact ⟨by linarith, le_rfl, j3⟩
      · unfold gap at j3 ⊢; exact ⟨by linarith [h.1], by linarith [h.2], j3⟩

/-- **The other followers in one event**, if enough epochs are left: their rows, or a call of `l'` that does not go back. -/
theorem PerchFirmRun.mates_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmRun r α c b b' l l' j k X φ t) (K' : NearCore r α c b b' l l' j k False X φ (t + 1)) (tm' : Team (plc r α c (t + 1)) w.1.col e)
    (E1 : r.EpochsBetween (1 + restEpochs J N) (t + 1) T) : ∀ g, Foll w.1.n (plc r α c (t + 1) g).1 → g ≠ j → ((Own b' (plc r α c (t + 1) g).1 ∧ gap w.1.col (tgt r α c (t + 1)) X g ≤ gap w.1.col (plc r α c (t + 1)) X g ∧ gap w.1.col (plc r α c (t + 1)) X g ≤ 0 ∧ -(1 / 4) ≤ gap w.1.col (tgt r α c (t + 1)) X g) ∨
      (Own b (plc r α c (t + 1) g).1 ∧ 0 ≤ gap w.1.col (plc r α c (t + 1)) X g ∧ gap w.1.col (plc r α c (t + 1)) X g ≤ gap w.1.col (tgt r α c (t + 1)) X g ∧ gap w.1.col (tgt r α c (t + 1)) X g ≤ 1 / 4)) ∧
      (gap w.1.col (tgt r α c (t + 1)) X g = 0 ∨ Caller w.1.col (plc r α c (t + 1)) b' l' g) := by
  intro g hg' gj
  have ht : t ≤ T := by have := epochs_le E1; omega
  have D := O.duo
  have tm := in_team D (S.out D)
  have C := S.at_
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk⟩ := K.pair
  have same : plc r α c (t + 1) = plc r α c t → ∀ i, gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := fun e1 i => by rw [e1]
  have F' := firm_at D ij S.firm (t + 1)
  have jpart := S.last_next O n8 ht
  have ig' := inner_of tm' hg'
  have ig := D.inner t ig'
  obtain ⟨sh, or⟩ := C.mates g ig.foll gj
  rw [D.column (t + 1) ig]
  rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · obtain ⟨h1, h2⟩ := perchFirm_step (X := X) e1 e2
    rw [h1, h2]
    refine ⟨sh.imp (fun ⟨o, a1, a2, a3⟩ => ⟨o, ?_, ?_, a3⟩) fun ⟨o, a1, a2, a3⟩ => ⟨o, ?_, ?_, a3⟩, or.imp id fun h => perchFirm_caller D tm tm' h⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1)]
    · nlinarith [mul_nonneg g0 (sub_nonneg.2 a1)]
    · nlinarith [mul_nonneg g0 (sub_nonneg.2 a2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a2)]
  · by_cases h' : (plc r α c t l').1 = b'
    · rw [same e1]
      obtain ⟨h1, h2⟩ := (C.called tm D.even n8 (unclear_home D K.held.1 h' (S.out D)) ig.foll hT).2 gj
      exact ⟨h1, h2.imp id fun h => perchFirm_caller D tm tm' h⟩
    have back : gap w.1.col (plc r α c t) X g = 0 ∨ Caller w.1.col (plc r α c (t + 1)) b' l' g := or.imp (fun h => by rcases sh with ⟨-, a1, a2, -⟩ | ⟨-, a1, a2, -⟩ <;> linarith) fun h => perchFirm_caller D tm tm' h
    rcases sh with ⟨o, a1, a2, a3⟩ | ⟨o, a1, a2, a3⟩
    · have down : (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
        rcases SevenSeenService.foll_look tm hW hHX ig.foll hT with h | home | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩
        · rw [h]
        · exact absurd (home b' l' (D.lead' t)) h'
        · exact h
      have jp := jpart
      unfold gap at jp
      obtain ⟨l1, l2⟩ := perchFirm_low O n8 hH hN hJ K' tm' F' (by rw [C.hue]; exact C.own k C.fk.1 C.fk.2) ⟨by linarith [jp.1], by linarith [jp.2.1]⟩ gj ig' (by rw [D.column (t + 1) ig]; exact o) (by rw [e1]; unfold gap at a2; linarith) E1
      rw [same e1]
      have a2' := a2
      unfold gap at a2'
      refine ⟨.inl ⟨o, by unfold gap; linarith, a2, by unfold gap; linarith⟩, ?_⟩
      rcases l2 with h | h
      · exact .inr h
      · exact .inl (by unfold gap; linarith)
    · have h := look_beside tm D.even hW hHX (D.lead t) (D.lead' t) K.held.1 h' ⟨ig.foll, o⟩ hT
      have h2 : gap w.1.col (tgt r α c (t + 1)) X g = gap w.1.col (plc r α c t) X g := by unfold gap; rw [h]
      rw [same e1, h2]
      exact ⟨.inr ⟨o, a1, le_rfl, by linarith⟩, back⟩

/-- **One event of the state** in which `l` stays (`hs`), if enough epochs are left. -/
theorem PerchFirmRun.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmRun r α c b b' l l' j k X φ t) (hs : tgt r α c (t + 1) l = plc r α c t l)
    (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) : PerchFirmRun r α c b b' l l' j k X φ (t + 1) := by
  have D := O.duo
  have tT : t + 1 ≤ T := epochs_le hE
  have ht : t ≤ T := by omega
  have E1 : r.EpochsBetween (1 + restEpochs J N) (t + 1) T := epochs_fewer hE (by unfold tailEpochs; omega)
  have E2 : r.EpochsBetween (1 + (N + 2)) (t + 1) T := epochs_fewer hE (by unfold tailEpochs; omega)
  have E3 : r.EpochsBetween (N + 2) (t + 1) T := epochs_fewer hE (by unfold tailEpochs; omega)
  have tm := in_team D (S.out D)
  have C := S.at_
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk⟩ := K.pair
  have K' : NearCore r α c b b' l l' j k False X φ (t + 1) := (K.next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN E3
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' E2
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have b0 : (plc r α c t l).1 = b := by rw [C.sits]
  have b2 : (plc r α c t l).2 = rowOf w.1.col X j := by rw [C.sits]
  have h0 : offs b (plc r α c t l).1 = 0 := by rw [b0, offs_base D.b0]
  have lpart := And.intro (S.lead_stays O n8 ht K' q1).1 hs
  -- `l'`
  have inn : offs b' (plc r α c (t + 1) l').1 ≤ 0 := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
      nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 S.inn.1), mul_nonneg g0 (neg_nonneg.2 S.inn.2)]
    · rw [e1]; exact S.inn.1
  obtain ⟨u2, v1, v2⟩ := S.up
  have u1 := C.high
  have lead : (X - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) l').2) ∧ φ ≤ (plc r α c (t + 1) l').2 ∧ φ ≤ (tgt r α c (t + 1) l').2 := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · have mix : ∀ {B}, B ≤ (plc r α c t l').2 → B ≤ (tgt r α c t l').2 → B ≤ (plc r α c (t + 1) l').2 := fun h1 h2 => by
        rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
      exact ⟨⟨mix u1 u2, by rw [e2]; exact u2⟩, mix v1 v2, by rw [e2]; exact v2⟩
    have rise := S.lead_rises O n8 ht hl hT
    rw [e1]
    exact ⟨⟨u1, u1.trans rise⟩, v1, v1.trans rise⟩
  have out' : ¬ ∃ β P, Leads (plc r α c (t + 1)) β P ∧ 0 < offs β (plc r α c (t + 1) P).1 := by
    rintro ⟨β, P, hP, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lpart.1, h0] at h; exact lt_irrefl _ h
    · exact absurd h (not_lt.2 inn)
  have tm' := in_team D out'
  have F' := firm_at D ij S.firm (t + 1)
  have oj' : Own b' (plc r α c (t + 1) j).1 := K'.oj
  have jpart := S.last_next O n8 ht
  have mates := S.mates_next O n8 hH hN hJ K' tm' E1
  obtain ⟨f, hf, hc⟩ := S.call
  refine ⟨K', ⟨D.lead _, D.lead' _, fun β p h => D.third h, D.ne, C.hue, ⟨(D.inner _ ij).foll, oj'⟩, perchFirm_not_caller (D.lead' _) F' oj', lpart.1.trans C.sits, lpart.2.trans lpart.1.symm, mates, fun g hg og => ?_, jpart, lead.1.1,
    ⟨(D.inner _ ik).foll, K'.ok⟩, C.late⟩, F', ⟨f, D.inner _ hf, hc⟩, ⟨lead.1.2, lead.2⟩, inn, q2⟩
  have ig := D.inner t (inner_of tm' hg)
  exact C.own g ig.foll (by rw [← D.column (t + 1) ig]; exact og)

end event

/-! ## 3. The run -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastHomeInPerchThree (Up row_deep)
open SevenLastHomeInFallen (Firm firm_other)
open SevenLastHomeInMarks (deep aim_floor)
open SevenLastHomeInShallow (Sits)
open SevenLastHomeInStalled (Flat perch_places in_team)
open SevenLastHomeInPerchClose (snug_rest)
open SevenLastHomeInPerchNear (NearCore)
open SevenLastHomeInNearCalm (calm_quiet tailEpochs blindEpochs calmEpochs)
open SevenLastHomeInPerchClear (PerchFirm InPerchFirm HomePerchFirm over_or_homePerchFirm)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j k p : Fin w.1.n} {s t T N J : ℕ}

/-- **What has left its row does not come back**, target and place, for every follower but `j`. -/
theorem PerchFirmRun.keep (D : Duo r α c e b b' l l') (S : PerchFirmRun r α c b b' l l' j k X φ t) (S' : PerchFirmRun r α c b b' l l' j k X φ (t + 1)) (ip : Inner w.1.n (plc r α c t p).1) (pj : p ≠ j) :
    (gap w.1.col (tgt r α c t) X p ≠ 0 → gap w.1.col (tgt r α c (t + 1)) X p ≠ 0) ∧ (gap w.1.col (plc r α c t) X p ≠ 0 → gap w.1.col (plc r α c (t + 1)) X p ≠ 0) := by
  have sh := (S.at_.mates p ip.foll pj).1
  have sh' := (S'.at_.mates p (D.inner _ ip).foll pj).1
  rcases D.one t p with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, e0, e1, -⟩
  · obtain ⟨h1, h2⟩ := perchFirm_step (X := X) e1 e2
    rw [h1, h2]
    refine ⟨id, fun h h' => h ?_⟩
    rcases sh with ⟨-, a1, a2, -⟩ | ⟨-, a1, a2, -⟩
    · nlinarith [mul_nonneg g0 (sub_nonneg.2 a1)]
    · nlinarith [mul_nonneg g0 (sub_nonneg.2 a2)]
  · have h1 : gap w.1.col (tgt r α c t) X p = gap w.1.col (plc r α c t) X p := by unfold gap; rw [e0]
    rw [e1] at sh' ⊢
    rw [h1]
    refine ⟨fun h h' => h ?_, id⟩
    rcases sh' with ⟨-, a1, a2, -⟩ | ⟨-, a1, a2, -⟩ <;> linarith

/-- `j` on its row stays there. -/
theorem PerchFirmRun.turn_next (D : Duo r α c e b b' l l') (S : PerchFirmRun r α c b b' l l' j k X φ t) (tu : w.1.col j ≤ w.1.col l' ∨ gap w.1.col (plc r α c t) X j = 0) :
    w.1.col j ≤ w.1.col l' ∨ gap w.1.col (plc r α c (t + 1)) X j = 0 := tu.imp id fun h => by
  obtain ⟨h1, h2, -⟩ := S.at_.strip
  rcases D.one t j with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, -⟩
  · rw [(perchFirm_step (X := X) e1 e2).1, h, show gap w.1.col (tgt r α c t) X j = 0 by linarith]; ring
  · rw [e1]; exact h

/-- **`l` does not dive if the row of `k` is lower than its own.** -/
theorem PerchFirmRun.stays (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (S : PerchFirmRun r α c b b' l l' j k X φ t) (kj : w.1.col j < w.1.col k) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) : tgt r α c (t + 1) l = plc r α c t l := by
  have ht := epochs_le hE
  have K' : NearCore r α c b b' l l' j k False X φ (t + 1) := (S.core.next O n8 (by omega)).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN (epochs_fewer hE (by unfold tailEpochs; omega))
  refine (S.lead_stays O n8 (by omega) K' (calm_quiet O n8 hH hN K' (epochs_fewer hE (by unfold tailEpochs; omega))).1).2.resolve_right fun ⟨_, _, hm⟩ => ?_
  have h1 := hm k S.core.pair.1.2.1
  rw [(S.core.tied.resolve_left fun h => h.1).2.2] at h1
  have h2 : rk (palette w.1.col) (w.1.col j) + 1 ≤ rk (palette w.1.col) (w.1.col k) := rk_lt (mem_palette w.1.col k) kj
  have h2 : (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast h2
  unfold rowOf row at h1; linarith

/-- **The state `PerchFirmRun` does not last**, if `l` never dives (`stay`), and the colour of `j` is not after that of `l'` or `j` is on its row (`tu`): `2 * blindEpochs + 1` epochs and `q` more, and the start is over.  A good look of `l'` shows a call that is about to begin; an epoch later the caller is off its row for ever, and then `l'` is blind. -/
theorem PerchFirmRun.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmRun r α c b b' l l' j k X φ t) (tu : w.1.col j ≤ w.1.col l' ∨ gap w.1.col (plc r α c t) X j = 0)
    {q : ℕ} (hq : tailEpochs J N ≤ q) (stay : ∀ τ, t ≤ τ → PerchFirmRun r α c b b' l l' j k X φ τ → r.EpochsBetween q (τ + 1) T → tgt r α c (τ + 1) l = plc r α c τ l)
    (hE : r.EpochsBetween ((blindEpochs J N + (1 + blindEpochs J N)) + q) t T) : False := by
  have D := O.duo
  obtain ⟨T₀, hE, E₃⟩ := epochs_add _ hE
  have t1 := epochs_le hE
  have tT := epochs_le E₃
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → PerchFirmRun r α c b b' l l' j k X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (ih (by omega)).next O n8 hH hN hJ (stay τ hτ (ih (by omega)) (epochs_earlier hT E₃)) (epochs_fewer (epochs_earlier hT E₃) hq)
  have TU : ∀ τ, t ≤ τ → τ ≤ T₀ → w.1.col j ≤ w.1.col l' ∨ gap w.1.col (plc r α c τ) X j = 0 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => tu
    | succ τ hτ ih => exact fun hT => (R τ hτ (by omega)).turn_next D (ih (by omega))
  have tm : ∀ τ, t ≤ τ → τ ≤ T₀ → Team (plc r α c τ) w.1.col e := fun τ h1 h2 => in_team D ((R τ h1 h2).out D)
  have ik := S.core.pair.1.2.1
  have rest : ∀ τ, t ≤ τ → τ ≤ T₀ → (plc r α c τ k).2 = rowOf w.1.col X k ∧ (tgt r α c τ k).2 = rowOf w.1.col X k := fun τ h1 h2 => by
    have C := (R τ h1 h2).at_
    obtain ⟨a1, a2⟩ := C.zero C.fk.1 C.kj fun h => C.late h.2.1
    unfold gap at a1 a2
    constructor <;> linarith
  have calm : ∀ τ, t ≤ τ → τ ≤ T₀ → ¬ ∃ H, SevenOver.HomeX (plc r α c τ) H := fun τ h1 h2 => (R τ h1 h2).core.no_home
  have open_ : ∀ {T'}, T' ≤ T₀ → Opn r α c e b b' l l' T' := fun h => ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩
  obtain ⟨u₁, A₁, hE⟩ := epochs_add _ hE
  obtain ⟨u₂, ⟨u', E, hu⟩, A₂⟩ := epochs_add 1 hE
  have hu : u' ≤ u₂ := hu
  have a1 := epochs_le A₁
  have a2 := epochs_le A₂
  have u12 : u₁ ≤ u₂ := by
    obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E j
    omega
  obtain ⟨τ, h1, h2, hl, hS⟩ : ∃ τ, t ≤ τ ∧ τ ≤ u₁ ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l' := by
    by_contra no
    exact SevenLastHomeAlone.blind_over (g := k) (v := t) (open_ (by omega)) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => calm σ h3 (by omega)) (fun σ h3 h4 hl hS => no ⟨σ, h3, h4, hl, hS⟩)
      (fun σ h3 h4 => rest σ h3 (by omega)) A₁
  obtain ⟨p, cp, -, p1⟩ := (R τ h1 (by omega)).good O n8 (by omega) hl hS (TU τ h1 (by omega))
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E p
  have ip := inner_of (tm τ h1 (by omega)) cp.1
  have pj : p ≠ j := fun h => (R τ h1 (by omega)).at_.firm (h ▸ cp)
  have keep : ∀ σ, t ≤ σ → σ + 1 ≤ T₀ → _ := fun σ h3 h4 => (R σ h3 (by omega)).keep D (R (σ + 1) (by omega) h4) (by have := D.inner 0 ip; exact D.inner σ this) pj
  have aims : ∀ σ, τ ≤ σ → σ ≤ T₀ → gap w.1.col (tgt r α c σ) X p ≠ 0 := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ => p1
    | succ σ hσ ih => exact fun hT => (keep σ (by omega) hT).1 (ih (by omega))
  have off : ∀ σ, v ≤ σ → σ ≤ T₀ → gap w.1.col (plc r α c σ) X p ≠ 0 := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ h => aims u₁ h2 (by omega) (by unfold gap at h ⊢; rw [← v4]; exact h)
    | succ σ hσ ih => exact fun hT => (keep σ (by omega) hT).2 (ih (by omega))
  refine SevenLastHomeAlone.blind_over (g := k) (v := v) (open_ (T' := T₀) (by omega)) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => calm σ (by omega) (by omega)) (fun σ h3 h4 hl hS => ?_)
    (fun σ h3 h4 => rest σ (by omega) (by omega)) (epochs_earlier (by omega) A₂)
  obtain ⟨p', cp', p0, -⟩ := (R σ (by omega) (by omega)).good O n8 (by omega) hl hS (TU σ (by omega) (by omega))
  have cq := perchFirm_caller D (tm τ h1 (by omega)) (tm σ (by omega) (by omega)) cp
  obtain rfl := SevenLastManyLeader.closest_one (tm σ (by omega) (by omega)) D.even (D.lead' σ).1 cp'.1 cq.1 (cp'.2.2 p cq.1 cq.2.1) (cq.2.2 p' cp'.1 cp'.2.1)
  exact off σ h3 (by omega) p0

/-- **The states that are taken out, a condition on the state at `t` only**: `l` has the colour of `j` and rests on its row; this colour is not after that of `l'`, which some follower has; and some follower of the half of `l` has a colour after that of `j`, other than that of `l'`. -/
structure PerchFirmServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  hue : w.1.col l = w.1.col j
  rest : (plc r α c t l).2 = rowOf w.1.col X j ∧ (tgt r α c t l).2 = rowOf w.1.col X j
  turn : w.1.col j ≤ w.1.col l'
  call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l'
  late : ∃ k ∈ halfOf (plc r α c t) b, w.1.col k ≠ w.1.col l' ∧ w.1.col j < w.1.col k

/-- **`Perch`: the state `NearCore` holds at `t` for a follower `k` of the half of `l` that rests on its row and has the colour of no leader** (as `SevenLastHomeInPerchClear.perchClear_core`, which needs that `j` is not firm). -/
theorem perchFirm_core (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (hue : w.1.col l = w.1.col j) (hk : k ∈ halfOf (plc r α c t) b) (kl : w.1.col k ≠ w.1.col l') (hz : rowOf w.1.col X k ≤ (tgt r α c t k).2) :
    NearCore r α c b b' l l' j k False X (X - deep (plc r α c t) w.1.col b' j) t := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE h
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  have ij := inner_of tm fj
  have ik := inner_of tm fk
  obtain ⟨c1, c2⟩ := h.rows k hk
  have yk : (plc r α c t k).2 = rowOf w.1.col X k := by unfold gap at c1; linarith
  have sj := sink j ij
  have rows : ∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → Sits r α c X k t := fun k hk kj => ⟨low k hk kj, (sink k hk).trans (low k hk kj)⟩
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
    have h1 := row_deep (w := w) X k
    by_cases kj : k = j
    · rw [kj] at h1 ⊢; linarith
    · linarith [low k hk kj]
  have jb : ∀ k, Own b (plc r α c t k).1 → k ≠ j := fun k ok hk => by
    rw [hk] at ok; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol fj) ok oj)
  have C : Flat r α c b b' l l' j X t := ⟨fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩, fun k hk ok => .inl (rows k hk (jb k ok)), fun k hk _ kj => .inl (rows k hk kj)⟩
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have G := SevenLastHomeInside.signs_of tm D.even (D.lead' t).1
  have r1 := rk_pos (mem_palette w.1.col j)
  have r2 := rk_le (palette w.1.col) (w.1.col j)
  have d1 : deep (plc r α c t) w.1.col b' j ≤ 1 / 3 := G.third h.mem r1 r2
  have d0 : 0 < deep (plc r α c t) w.1.col b' j := (G.pos j h.mem _ r1 r2).2.1
  have floor := aim_floor O n8 hH hN K st first hE home' inw h.mem h.last
  rw [h.level] at floor
  have up : Up r α c b' (X - deep (plc r α c t) w.1.col b' j + 1 / 3) l' t := ⟨⟨by rw [h.level]; linarith, by linarith⟩, o'.le, .inl inw.le⟩
  refine ⟨C, ⟨o.ge, h.aim⟩, .inl ⟨up, fun h => by linarith⟩, by linarith, le_rfl, oj, ok, ?_⟩
  refine .inr ⟨not_false, ⟨ik, ij, c2, firm_other D tm fk ok (by rw [hue]; exact c2), fun β P hP ho => ?_, by linarith, ⟨hz, sink k ik⟩, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, .inl yk⟩, yk⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd ok ho
  · exact kl.symm

/-- **`Perch` with `PerchFirm`: the state that is followed holds at `t`**, if `l` has the colour of `j` and rests on its row; for every follower `k` of the half of `l` that has not the colour of `l'`. -/
theorem perchFirm_run (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (1 + (N + 2)) t T) (hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (hue : w.1.col l = w.1.col j) (rest : (plc r α c t l).2 = rowOf w.1.col X j ∧ (tgt r α c t l).2 = rowOf w.1.col X j)
    (call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l') (hk : k ∈ halfOf (plc r α c t) b) (kl : w.1.col k ≠ w.1.col l') :
    PerchFirmRun r α c b b' l l' j k X (X - deep (plc r α c t) w.1.col b' j) t := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, -, -⟩ := perch_places O n8 hH hN K st first hE1 h
  have Z := P.1.2.2
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  have half : ∀ g ∈ halfOf (plc r α c t) b, (plc r α c t g).2 = rowOf w.1.col X g ∧ (tgt r α c t g).2 = rowOf w.1.col X g := fun g hg => snug_rest O n8 hH hN K st first hE1 home home' h Z hue hg
  have K₀ := perchFirm_core O n8 hH hN K st first hE1 home home' inw h hue hk kl (half k hk).2.ge
  obtain ⟨q1, -⟩ := calm_quiet O n8 hH hN K₀ hE
  have aim : (tgt r α c t l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 h.aim)
  obtain ⟨Up', -⟩ := K₀.lead'.resolve_right fun H' => absurd H'.2 (not_le.2 inw)
  obtain ⟨u1, u2⟩ := Up'.high
  have hφ := K₀.high
  have mates : ∀ g, Foll w.1.n (plc r α c t g).1 → g ≠ j → ((Own b' (plc r α c t g).1 ∧ gap w.1.col (tgt r α c t) X g ≤ gap w.1.col (plc r α c t) X g ∧ gap w.1.col (plc r α c t) X g ≤ 0 ∧ -(1 / 4) ≤ gap w.1.col (tgt r α c t) X g) ∨
      (Own b (plc r α c t g).1 ∧ 0 ≤ gap w.1.col (plc r α c t) X g ∧ gap w.1.col (plc r α c t) X g ≤ gap w.1.col (tgt r α c t) X g ∧ gap w.1.col (tgt r α c t) X g ≤ 1 / 4)) ∧
      (gap w.1.col (tgt r α c t) X g = 0 ∨ Caller w.1.col (plc r α c t) b' l' g) := fun g fg gj => by
    have ig := inner_of tm fg
    rcases SevenLastCaseOne.half_own D (plc r α c t g).1 with o | o
    · obtain ⟨a1, a2⟩ := half g (mem_half.2 ⟨fg, o⟩)
      unfold gap
      rw [a1, a2, sub_self]
      exact ⟨.inr ⟨o, le_rfl, le_rfl, by norm_num⟩, .inl rfl⟩
    · have a1 := sink g ig
      have a2 := low g ig gj
      obtain ⟨a3, a4⟩ := Z.1 g ig
      unfold gap
      refine ⟨.inl ⟨o, by linarith, by linarith, by linarith⟩, or_iff_not_imp_right.2 fun no => ?_⟩
      have a5 : rowOf w.1.col X g ≤ (tgt r α c t g).2 := by
        by_cases cg : w.1.col l' = w.1.col g
        · obtain ⟨k', fk', c', lt⟩ : ∃ k', Foll w.1.n (plc r α c t k').1 ∧ w.1.col k' = w.1.col l' ∧ |(plc r α c t k').1 - b'| < |(plc r α c t g).1 - b'| := by
            by_contra h
            push Not at h
            exact no ⟨fg, cg.symm, h⟩
          exact a4 k' ⟨inner_of tm fk', c'.trans cg, fun β hβ o' => by
            obtain rfl := own_unique (D.lead' t).1 hβ (tm.onCol fg) o o'
            exact lt⟩
        · exact Z.2 g b' l' ig ⟨D.lead' t, o, cg⟩
      linarith
  exact ⟨K₀, ⟨D.lead t, D.lead' t, fun β p h => D.third h, D.ne, hue, ⟨fj, oj⟩, perchFirm_not_caller (D.lead' t) P.2 oj, Prod.ext home rest.1, Prod.ext (aim.trans home.symm) (rest.2.trans rest.1.symm), mates,
      fun g fg og => (h.rows g (mem_half.2 ⟨fg, og⟩)).2, ⟨h.up.1.le, h.up.2⟩, by linarith, ⟨fk, ok⟩, kl⟩, P.2, call, ⟨by linarith, by linarith, by linarith⟩, ⟨by rw [home', offs_base D.b0'], inw.le⟩⟩

/-- **`Perch` with `PerchFirm` and `PerchFirmServed`: impossible in a run that is not over up to `T`**, every even `n ≥ 8`, any number of colours. -/
theorem perchFirm_served_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (calmEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (V : PerchFirmServed r α c b l l' j X t) : False := by
  obtain ⟨k, hk, kl, kj⟩ := V.late
  have S := perchFirm_run O n8 hH hN K st first (epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs; omega)) (epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)) home home' inw h P V.hue V.rest V.call hk kl
  -- the row of `k` is lower than that of `l`, so `l` never dives
  exact S.ends O n8 hH hN hJ (.inl V.turn) (q := (1 + blindEpochs J N) + tailEpochs J N) (by omega) (fun τ _ S' hq => S'.stays (J := J) O n8 hH hN kj (epochs_fewer hq (by omega))) hE

/-! ## 4. What is left -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: `PerchFirm`, but not `PerchFirmServed`. -/
def PerchFirmLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  PerchFirm r α c b b' j X t ∧ ¬ PerchFirmServed r α c b l l' j X t

/-- **It is part of the residual of 8053.** -/
theorem PerchFirmLeft.firm (h : PerchFirmLeft r α c b b' l l' j X t) : PerchFirm r α c b b' j X t := h.1

/-- **`Early`, and the colour of `l'` is not the last one**: the follower of the half of `l` that `PerchFirmServed` asks for is there, one of the last colour. -/
theorem perchFirm_late (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (h : Perch r α c b b' l l' j X t) (E : Early r α c b b' t) (hue : w.1.col l = w.1.col j)
    (last : rk (palette w.1.col) (w.1.col l') < (palette w.1.col).card) : ∃ k ∈ halfOf (plc r α c t) b, w.1.col k ≠ w.1.col l' ∧ w.1.col j < w.1.col k := by
  have ne : (palette w.1.col).Nonempty := ⟨_, mem_palette w.1.col j⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.max'_mem _ ne)
  have top : rk (palette w.1.col) (w.1.col i) = (palette w.1.col).card := by
    have : (palette w.1.col).filter (· ≤ w.1.col i) = palette w.1.col := Finset.filter_true_of_mem fun a ha => by rw [hi]; exact Finset.le_max' _ a ha
    unfold rk; rw [this]
  have jl := E.half' j h.mem
  have hj : w.1.col i ≠ w.1.col j := fun h => by rw [← h, top] at jl; exact lt_irrefl _ jl
  have hl' : w.1.col i ≠ w.1.col l' := fun h => by rw [← h, top] at last; exact lt_irrefl _ last
  have lt : w.1.col j < w.1.col i := lt_of_le_of_ne (by rw [hi]; exact Finset.le_max' _ _ (mem_palette w.1.col j)) hj.symm
  rcases tm.foll_or i with fi | ⟨β, hp⟩
  · refine ⟨i, mem_half.2 ⟨fi, (SevenLastCaseOne.half_own D (plc r α c t i).1).resolve_right fun o => ?_⟩, hl', lt⟩
    have := E.half' i (mem_half.2 ⟨fi, o⟩)
    rw [top] at this; exact lt_irrefl _ this
  · exfalso
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hj hue, hl' rfl]

/-- **The cases that are left**, with `Early`: `l` has another colour than `j`, and looks at `t`; or it does not rest on the row of `j`; or the colour of `j` is after that of `l'`; or no follower has the colour of `l'`;
or `l'` has the last colour, and the half of `l` has no other colour after that of `j`. -/
theorem PerchFirmLeft.cases (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (h : Perch r α c b b' l l' j X t) (E : Early r α c b b' t) (S : PerchFirmLeft r α c b b' l l' j X t) :
    (w.1.col l ≠ w.1.col j ∧ r.Looks t l) ∨ (w.1.col l = w.1.col j ∧ (¬ ((plc r α c t l).2 = rowOf w.1.col X j ∧ (tgt r α c t l).2 = rowOf w.1.col X j) ∨ w.1.col l' < w.1.col j ∨
      (∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l') ∨
        (rk (palette w.1.col) (w.1.col l') = (palette w.1.col).card ∧ ∀ k ∈ halfOf (plc r α c t) b, w.1.col k = w.1.col l' ∨ w.1.col k < w.1.col j))) := by
  by_cases hue : w.1.col l = w.1.col j
  swap
  · exact .inl ⟨hue, h.hue.resolve_left hue⟩
  refine .inr ⟨hue, ?_⟩
  by_contra no
  push Not at no
  obtain ⟨rest, turn, call, late⟩ := no
  refine S.2 ⟨hue, rest, turn, call, ?_⟩
  rcases (rk_le (palette w.1.col) (w.1.col l')).lt_or_eq with h1 | h1
  · exact perchFirm_late D tm h E hue h1
  · obtain ⟨k, hk, k1, k2⟩ := late h1
    exact ⟨k, hk, k1, lt_of_le_of_ne k2 (h.rows k hk).2.symm⟩

/-- **If both leaders have the colour of `j`, one case is left**, with `Early`: `l` does not rest on its row. -/
theorem PerchFirmLeft.same (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (h : Perch r α c b b' l l' j X t) (E : Early r α c b b' t) (S : PerchFirmLeft r α c b b' l l' j X t)
    (hue : w.1.col l = w.1.col j) (hue' : w.1.col l' = w.1.col j) : ¬ ((plc r α c t l).2 = rowOf w.1.col X j ∧ (tgt r α c t l).2 = rowOf w.1.col X j) := by
  rcases S.cases D tm h E with ⟨h1, -⟩ | ⟨-, h1 | h1 | h1 | ⟨h1, -⟩⟩
  · exact absurd hue h1
  · exact h1
  · exact absurd hue' h1.ne
  · exact absurd hue'.symm (h1 j (inner_of tm (mem_half.1 h.mem).1))
  · have := E.half' j h.mem
    rw [← hue', h1] at this; exact absurd this (lt_irrefl _)

/-- **`PerchFirm` at a first last step: over in time or `PerchFirmLeft`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchFirmLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (h' : PerchFirm r α c b b' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchFirmLeft r α c b b' l l' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  exact .inr ⟨h', fun V => perchFirm_served_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE home home' inw h h' V⟩

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchFirmLeft`. -/
structure InPerchFirmLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchFirmLeft r α c b b' l l' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchFirmLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchFirmLeft r α c b b' l l' X t)

/-- It is part of `HomePerchFirm`. -/
theorem HomePerchFirmLeft.firm (h : HomePerchFirmLeft r α c b b' l l' t) : HomePerchFirm r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.firm⟩⟩⟩]

/-- `HomePerchFirm` at the first last step: over in time or `HomePerchFirmLeft`. -/
theorem over_or_firmLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchFirm r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmLeft r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchFirmLeft D n8 hF hH hN hJ K st first hE home home' h.old.old.old.old.old.old.old.old.old.inw hP h5).imp id fun h6 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h6⟩⟩⟩

/-- **Case B with both leaders home, reduced to `PerchFirmLeft`**: `crestEpochs + calmEpochs` epochs, as many as for `HomePerchFirm`. -/
theorem over_or_homePerchFirmLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + calmEpochs J N) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmLeft r α c b b' l l' t ∨ HomePerchFirmLeft r α c b' b l' l t := by
  have E2 : r.EpochsBetween (calmEpochs J N) t T := epochs_fewer hE (by omega)
  rcases over_or_homePerchFirm D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_firmLeft D n8 hF hH hN hJ K st first E2 home home' h).imp id .inl
  · exact (over_or_firmLeft D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E2 home' home h).imp id .inr

end time

end SevenLastHomeInPerchFirm

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
