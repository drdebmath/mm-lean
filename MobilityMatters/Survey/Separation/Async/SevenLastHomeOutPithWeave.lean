module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutPithSplice
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutLift

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Weave`, several returns

Hub task 8108, after 8086 (`SevenLastHomeOutPithSplice.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.**  With leaders that are `Apart` and two followers of different colours of the half of `l` on their rows, the following is settled:

* **item (1)**: any followers of the half of `l'` may be off their rows, not only the farthest one, so that `l'` can leave its ray by a bad look and come back to another one, again and again.  The returns are bounded, and this is a proof (`woven_ends`), not the hand argument of 8086;
* **item (2), first kind**: an old target at most `1/4` over the own row, or exactly on it, of a follower that is still on `H`;
* **item (2), second kind, in part**: an old target in the half of `l'`, if two followers of this half are on their rows.

Item (3) (leaders not `Apart`) and item (4) (no two such followers of the half of `l`) are not touched.  The new residual `Weft` is contained in `Weave`; its new condition is on one state.

The words of `SevenLastHomeOutPithSplice.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`: a service or a final phase; all other looks of a leader are *bad*), *over in time*, the *row* of a follower under the height `H` (`rowOf`), `Apart` (the leaders have one colour, and no follower has it), the *signal point* for a follower (`point`), the *ray* for it, from the end `(b, H)` to its signal point, *rigged* (`Rigged`), and the *nook* (`Nook`): the points inside or on the base column, not above `H`, that a leader near its end can get to.

A state is **woven** (`Woven`) if `i`, `g`, two followers of the half of `l`, are on their rows, and each of the two halves is as `Side` says for one height `H`:

* the leader is in its nook, and its target is there too or straight outside at the same height;
* each follower is between its row and `H`, with place and target; if it is on its row it rests; if it is under `H` its target is under `H`;
* (`Anchor`) two followers of the half are on their rows; or all but at most one rest on `H` or on their rows, and the leader is at the signal point for this one, or strictly steeper under the end than its ray and at no signal point, with place and target.

All of this is said about one state.  Nothing is asked about how many followers are off their rows, and the leaders need not be at their ends.

## Results

1. **`woven_ends`**: even `n ≥ 8`, leaders `Apart`, `i` and `g` of different colours.  From a `Woven` state: over in time, `wovenEpochs` epochs.
2. **`Woven.next`**: one event keeps the state, or a leader is outside (`Gone`, over in time by `gone_ends`).
3. **`rigged_woven`**, and **`not_rigged_off`**, **`not_rigged_low`**: a rigged state is woven; a state with a follower of the half of `l'` off its row that is not the farthest, or with an old target at most `1/4` over the own row, is not rigged, for either order of the leaders.  By **`ends_woven`** such states can be woven, so `Rigged` left them.
4. **`weave_weft`**: from any `Weave`, over in time, or a **`Weft`** at the same time: `Weave`, and the state is not woven, for either order of the leaders, any height, any `i`, `g`.  **`Weft.why`** says what is left when `l'` has a service from its end; **`Weft.why_pair`** says it beside a pair.  `over_or_homeWeft` puts it into case B with both leaders home.

## Why the returns are bounded

`tilt f x` says how much steeper than the ray for `f` the point `x` is, seen from the end.  Going outwards at one height makes it larger (`tilt_out`), and the rays are in order: the farther out the follower, the steeper (`cross`).

* **A bad look moves a leader straight outwards** by a least move `ρ` at least, or outside (`Side.lead_look`).
* **A good look** (`Good`) moves it along the ray of one follower `f`, and all followers of the half nearer to the base are on their rows then (the order of the service, `Ord`); or the whole half is on the rows, and it goes straight towards the end.  So before and after a good look the leader is not strictly steeper than the ray of any follower *that is off its row* (`Good.flat`).
* **The number of a leader** (`val`): if its target is strictly steeper than such a ray, `fall` (how far inside and how far under `H`, at most `2/3`); if it is on such a ray, `1`; else `1 + fall`.  A good look does not raise it (`Good.val_le`), a bad one lowers it by `ρ` or sends the leader outside (`val_bad`).
* **The number of the state** (`load`) adds `4 + ρ` for each follower off its row.  One that lands on its row stays there, and pays for all changes of `val`.  So the number falls by `ρ` at each bad look and at each landing, and never rises (`Woven.load_next`).
* **Something happens in 28 epochs** (`Span.ends`): with good looks only, nobody landing, and somebody off its row, either all views are services without a final phase and no last signal is obeyed for 25 epochs, and the state gets clean (`Busy.clean`); or a final phase was read, by a leader or a follower, and then only one follower is off its row and strictly under `H`, and in three more epochs the state is a service in order (`Span.late`).
* Once all followers are on their rows, `rowed_ends` of 8086 applies.

There is no return of a kind that this leaves out: the bound is on bad looks and landings together, `((4 + ρ) n + 10/3) / ρ` of them.  It is not the number of followers of the half, which 8086 expected by hand for the returns to steeper rays.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written, and `uT : u ≤ T` where "`uT`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Apart* is `A : Apart r α c l l'`.
*Twain* is `P : Twain` (`i`, `g` are followers of the half of `b` with different colours).  *Trio* is `C : Trio` (three followers of the half).  *Team* is `tm : Team` for the places at `t`.  *Air* is `R : Air` at `t` (no homecoming, every final view is one for `H`, and two followers are on their rows).  `hE`, `E` give the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeWeft`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` up to `T₁`, `hE₂` from `T₁` to `T₂`, `hE₃` from `T₂` to `T₃`, `hE₄` from `T₃` to `T₄`, `hE₅` from `T₄` to `T₅`, `hE₆` from `T₅` to `T` | PROVED: over in time, or `HomeWeft` for one of the two leaders; the epochs of `over_or_homeWeave`, then `wovenEpochs` |
| `HomeWeft.homeWeave`; `OutWeft.outWeave`; `WeftLeft.left`; **`Weft.weave`** (a field) | `h`, the smaller residual | PROVED: the residual of 8086, at the same times |
| `outWeft_of`; `weftLeft_of` | Eight, Open, Low, `h : OutWeave` up to `σ`; `h : WeaveLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutWeft`; `WeftLeft`; `wovenEpochs` |
| **`weave_weft`** | Eight, `h : Weave` from `t` up to `σ`, `σT : σ ≤ T`, Open, Low, `hE` from `t` to `T` | PROVED: `Weft` at the same time; `wovenEpochs` |
| **`Weft.why`** | `h : Weft`, Duo, Apart, `R : Serves` (`l'` looks at its end and has a service), `hz` (`l` rests at its end), Twain, `low` (`i`, `g` are on their rows) | PROVED: an old target is that of a follower not on `H`, or under the own row, or above `H`; or one is in the half of `l'`, where no two followers are on their rows; one state |
| **`Weft.why_pair`** | `h : Weft`, Open, `ht`, Apart, `P : Pair`, `h0`, `z0` (`l` is not inside, place and target), `hi`, `ri`, `hue` (`i` is a follower of the half of `b`, is on its row, and has another colour than `g`) | PROVED: the same, one state |
| **`ends_woven`** | Duo, Twain, `low`, `ends` (both leaders rest at their ends), `fits : Serve` for `H`, `old` (each old target is that of a follower on `H`, not under its row and not above `H`), `far` (two followers of the half of `l'` are on their rows, or it has no old target) | PROVED: `Woven`, one state |
| **`serves_woven`** | Duo, `R : Serves`, `hz`, Twain, `low`, `old`, `far` | PROVED: `Woven`, one state |
| **`rigged_woven`** | `S : Rigged`, Duo, Eight | PROVED: `Woven`, one state |
| **`not_rigged_off`** | Duo, `hl` (`l` is at the height `H`), `hq`, `no` (`q` of the half of `l'` is off its row), `hf`, `lt` (`f` of this half is farther out), `hj`, `nj` (`j` of the half of `l` has an old target) | PROVED: not `Rigged`, for any followers and height and both orders of the leaders, one state |
| **`not_rigged_low`** | `hj`, `nj` (the follower `j` has an old target), `hl` (both leaders are at the height `H`), `lj` (it is at most `1/4` over the row of `j`) | PROVED: the same, one state |
| **`woven_ends`** | Eight, Open, Low, Apart, Twain, `S : Woven` at `s`, `hE` | PROVED: contradiction; `wovenEpochs` |
| **`Woven.chunk`** | `S`, Eight, Open, Low, Apart, Twain, `E` (28 epochs up to `u`), `hE` (`rowedEpochs` after `u`) | PROVED: at some time up to `u`, `Woven`, no target outside, and the number is a least move lower |
| **`Woven.load_next`** | `S` at `t`, `S'` at `t + 1`, Open, `ht`, Eight, Apart, Twain, `K`, `K'` (no target is outside at `t`, `t + 1`) | PROVED: the number does not rise, and falls by a least move after a bad look or a landing; one event |
| `Woven.load_nonneg`; `Woven.load_le` | `S`, Duo, `K` | PROVED: the number is at least `0`, at most `(4 + ρ) n + 10/3`, one state |
| `Woven.lasts`; `Woven.kept` | `S` at `s`, Eight, Open, Low, Apart, Twain, `hE` | PROVED: `Woven` as long as `goneEpochs` are left; no target is outside if `1 + goneEpochs` are left |
| **`Woven.next`** | `S` at `t`, Open, `ht`, Eight, Apart, Twain | PROVED: `Woven`, or `Gone` for one of the leaders, at `t + 1`; one event |
| `Woven.air`; `Woven.team`; `Woven.rowed` | `S`, Duo, and for the first Apart, Twain; for the last `h` (all followers are on their rows) | PROVED: `Air`; `Team`; `Rowed`, one state |
| **`Span.ends`** | `S : Span` from `s` to `u`, Open, `uT`, Eight, Apart, `hf`, `nf` (the follower `f` is off its row at `s`), `E` (28 epochs) | PROVED: contradiction |
| **`Span.late`** | `S`, Open, `uT`, Eight, Apart, `sτ : s ≤ τ`, `hq` (`q` is of the half of `b`), `h` (it is strictly between its row and `H` at `τ`), `oth` (all others are on their rows), `E` (3 epochs from `τ` to `u`) | PROVED: contradiction |
| `Span.team`; `Span.symm` | `S`, Duo, `h1`, `h2` (a time of the stretch); `S` | PROVED: `Team`; the leaders exchanged |
| **`Side.lead_look`** | `S : Side` at `t`, Open, `ht`, Apart, `z'` (the other leader is not outside), Trio for `b`, Air, `hl` (`l` looks) | PROVED: a good view gives `Good`; a bad one a target straight outwards, `1/2` outside or a least move farther out; one event |
| **`Side.foll_look`** | `S`, Open, `ht`, Apart, Team, Trio for `b`, Air, `hq`, `hl` (the follower `q` of the half looks) | PROVED: it keeps its height; or `l` is at its signal point, and it goes down, not under its row; or it is, and stays, under `H` and not under its row, all others are on their rows, and both leaders on their base columns; one event |
| `Side.lead_next`; `Side.foll_next` | the hypotheses of `Side.lead_look`; those of `Side.foll_look` | PROVED: `Side` at `t + 1`, one event |
| `Side.move` | `S`, Duo, `hγ`, `hx`, `hy` (everybody goes a part of its way) | PROVED: `Side`, or `l` is outside (`Off`), one move |
| `Side.idle` | `S`, `hx` (the places stay), `hy` (so do the targets of the half) | PROVED: `Side` at `t + 1` |
| `Side.val_next` | `S` at `t`, Open, `ht`, Apart, `z'`, Trio for `b`, Air, `S'` at `t + 1`, `k'` (the new target is not outside) | PROVED: the number of `l` does not rise, and falls by a least move after a bad look, one event |
| `Side.at_point` | `S`, Duo, Apart, Team, Trio for `b`, Air, `hS` (`l` has a good view), `hq`, `h` (`q` of the half is strictly between its row and `H`) | PROVED: `l` is at the signal point for `q`, one state |
| `Side.serve_level` | `S`, Duo, Team, Trio for `b`, `h : Serve` for `X` | PROVED: `X = H`, one state |
| `Side.other`; `Side.calm_of`; `Side.aimed` | `S`, and Trio for `b`; `hq`, `h` (`q` of the half is on its row); `h` (the target of `l` is not outside) | PROVED: beside any robot some follower of the half is on `H` or on its row; `q` rests; the target is in the nook |
| `Air.other` | Air | PROVED: beside any robot some follower is on its row |
| **`see`** | Open, `ht`, Apart, Team, `hq`, `hH` (no homecoming), `hl` (the follower `q` looks) | PROVED: what it reads, and that both leaders are on their base columns if it reads a final phase, one event |
| `Good.flat`; `Good.stay`; `Good.held`; `Good.nook`; `Good.val_le` | `G : Good`, Duo; and `hq`, `no` (`q` of the half is off its row); for `stay`, `held` also Team, and `h` (the leader is at its signal point; or there or past its ray); for `nook`, `val_le` instead `N : Nook` for the place | PROVED: not steeper than the ray for `q`, before and after; it stays; it stays there or past; the target is in the nook; the number does not rise |
| `val_bad` | Duo, `N`, `N'` (both points are in the nook), `r0 : 0 < ρ`, `h1` (`ρ` farther out), `h2` (at the same height) | PROVED: the number falls by `ρ` |
| `val_mem`; `val_congr` | Duo, `N : Nook`; `h` (the same followers are on their rows) | PROVED: between `0` and `5/3`; the same number |
| **`cross`** | Duo, `hf`, `hg` (`f`, `g` are of the half), `h` (`g` is not nearer to the base) | PROVED: the signal point for `f` is not steeper than the ray for `g` |
| `tilt_mix`; `tilt_way`; `tilt_self`; `tilt_out` | Duo, for the first two; `h` (one height), for the last | PROVED: `tilt` is linear, `0` on the own ray, and grows outwards |
| `Held.mix`; `Held.out`; `lair_rim` | `h1`, `h2`, `L : Lair`, Duo, `g0`, `g1`; `h`, `hf`, Duo, `N : Nook`, `h1`, `h2` (strictly farther out at the same height); `L`, Duo, `hq`, `g0`, `g1`, `h` (a part of the way is a signal point) | PROVED: at the signal point or past the ray, on the way, and after it; the signal point is an end of the way |
| `aim_near` | Duo, `h` (the target of `l` is not outside) | PROVED: it is less than `1/3` from the base column |
| `half_or`; `half_not`; `mem_free`; `calm_congr`; `end_free`; `part_one` | as written | PROVED: each follower is of one half, and not of both; reading off the definitions; the end is no signal point |
| `Half`, `Down`, `tilt`, `Past`, `Held`, `Good`, `val`, `Calm`, `Anchor`, `Side`, `Air`, `Off`, `Woven`, `Span`, `free`, `load`, `Kept`, `wovenEpochs`, `Weft`, `WeftLeft`, `OutWeft`, `HomeWeft` | | DEFINED |

There is no computation behind this file: no program was run for it.

**Not covered here.**

* **`Weft`**, its cases.  Neither a run with it is given, nor a proof that there is none:
  * **(i), an old target strictly between the own row and `H`**, what is left:
    * **item (2), second kind**: an old target of a follower of the half of `l'`, if no two followers of this half are on their rows, unless the state is woven by the second part of `Anchor`; any old target beside one of the kinds below;
    * **item (4) of the task**: no two followers `i`, `g` of one half are on their rows with different colours.  Then nothing is taken out here;
    * **item (3)**: all of this if the leaders are not `Apart`;
  * **a target under the own row**, before the follower has landed, and after it as in 8029; **a target above `H`** as in 8029; **an old target of a follower that is on its row**.  Untouched here.  A target exactly on the own row, of a follower on `H`, is settled only under the conditions of `Woven`;
  * **(i), if the half of `l` has no pair**: only `Woven` states are taken out;
  * **(i) with `l` inside, with its place or its target, and `l` that `Enters`**: taken out only if the state is woven; (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`; (iv) `l` on its base column that `Enters`, the leaders `Apart`: left as in 8029, but for woven states.
* **The condition `Pulp.met` is on a later state**, and is still a part of `Weft`, through `Weave`, `Splice` and `Cord`.  `Cord.free`, `Splice.free`, `Weave.clear` and `Weft.clear` are on the state at `t`.
* **Strictness**: `Weft` is contained in `Weave`, and what is taken out is over in time; that a `Weave` with a woven state occurs in a run is not proved.  `not_rigged_off` and `not_rigged_low` are about states only.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 8086 as they are.  Later files on some of them are not joined here.
* Whether `OutWeft` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeWeft` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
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

namespace SevenLastHomeOutPithWeave

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutHalfway (Lift Apart)
open SevenLastHomeOutHalf (steepMoves rowOf_sub near_final off_one off_lead rest_next)
open SevenLastHomeOutBlot (ripeEpochs)
open SevenLastHomeOutRipe
open SevenLastHomeOutRind
open SevenLastHomeOutCrust
open SevenLastHomeOutCore
open SevenLastHomeOutPith
open SevenLastHomeOutPithMeets
open SevenLastHomeOutPithCord
open SevenLastHomeOutPithSplice
open SevenLastHomeOutPithMeets renaming pt → point, end_stays → stays_home, on_way → strictly_in

/-! ## 1. How steep a point is under the end, against the ray of a follower -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p q z k : Fin w.1.n}
  {s t u v σ T N J τ : ℕ} {H B X β y γ ρ : ℝ} {x x' : ℝ × ℝ}

/-- `f` is a follower of the half of `b`. -/
def Half (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (f : Fin w.1.n) : Prop := Fo r α c f ∧ Own b (plc r α c 0 f).1

/-- The place of `f` is on its row under `H`. -/
def Down (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop := (plc r α c t f).2 = rowOf w.1.col H f

/-- **How much steeper than the ray for `f` the point `x` is**: positive if it is strictly steeper under the end `(b, H)`, `0` on the line of the ray. -/
def tilt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (f : Fin w.1.n) (x : ℝ × ℝ) : ℝ :=
  (H - x.2) * -offs b (point r α c b H f).1 - -offs b x.1 * (H - (point r α c b H f).2)

theorem tilt_mix (D : Duo r α c e b b' l l') : tilt r α c b H f (partWay x x' γ) = tilt r α c b H f x + γ * (tilt r α c b H f x' - tilt r α c b H f x) := by
  have o : offs b (partWay x x' γ).1 = offs b x.1 + γ * (offs b x'.1 - offs b x.1) := offs_mix D.b0 _ _ _
  have v : (partWay x x' γ).2 = x.2 + γ * (x'.2 - x.2) := rfl
  unfold tilt; rw [o, v]; ring

theorem tilt_way (D : Duo r α c e b b' l l') : tilt r α c b H g (onWay b H (point r α c b H f) y) = y * tilt r α c b H g (point r α c b H f) := by
  unfold tilt; rw [way_offs D.b0, way_depth]; ring

theorem tilt_self : tilt r α c b H f (point r α c b H f) = 0 := by unfold tilt; ring

theorem tilt_out (h : x'.2 = x.2) : tilt r α c b H f x' = tilt r α c b H f x + (offs b x'.1 - offs b x.1) * (H - (point r α c b H f).2) := by unfold tilt; rw [h]; ring

/-- **The rays are in order**: the signal point for a follower `f` that is not farther out than `g` is not steeper than the ray for `g` (`pt_cross` for any two followers). -/
theorem cross (D : Duo r α c e b b' l l') (hf : Half r α c b f) (hg : Half r α c b g) (h : |(plc r α c 0 f).1 - b| ≤ |(plc r α c 0 g).1 - b|) : tilt r α c b H g (point r α c b H f) ≤ 0 := by
  have col : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c 0 j).1 := fun {j} hj => ⟨e j, (e j).isLt, Settle.inner_at D.n5 (D.cells 0) hj⟩
  obtain ⟨a, a1, a2, a3, a4⟩ := SevenLastPairLost.sig_polar D.n5 D.even (D.lead 0).1 (col hf.1) hf.2 hf.1.foll (palette w.1.col).card
  obtain ⟨d, d1, d2, d3, d4⟩ := SevenLastPairLost.sig_polar D.n5 D.even (D.lead 0).1 (col hg.1) hg.2 hg.1.foll (palette w.1.col).card
  have kf := rk_pos (mem_palette w.1.col f)
  have kf' := rk_le (palette w.1.col) (w.1.col f)
  have kz := rk_pos (mem_palette w.1.col g)
  have kz' := rk_le (palette w.1.col) (w.1.col g)
  obtain ⟨e1, e2⟩ := (a4 (rk (palette w.1.col) (w.1.col f))).2 kf kf' H
  obtain ⟨e3, e4⟩ := (d4 (rk (palette w.1.col) (w.1.col g))).2 kz kz' H
  obtain ⟨t1, t2⟩ := theta_mem a1 a2 kf kf'
  obtain ⟨t3, t4⟩ := theta_mem d1 d2 kz kz'
  have le : theta w.1.n (palette w.1.col).card a (rk (palette w.1.col) (w.1.col f)) ≤ theta w.1.n (palette w.1.col).card d (rk (palette w.1.col) (w.1.col g)) := by
    rw [a3, d3] at h
    have h : a ≤ d := by exact_mod_cast h
    rcases h.eq_or_lt with rfl | h
    · have : f = g := by
        have h1 := dist_one D.even (D.lead 0).1 (col hf.1) (col hg.1) (a3.trans d3.symm)
        rw [Settle.inner_at D.n5 (D.cells 0) hf.1, Settle.inner_at D.n5 (D.cells 0) hg.1] at h1
        have : ((e f : ℕ) : ℝ) = (e g : ℕ) := by linarith
        exact e.injective (Fin.ext (by exact_mod_cast this))
      rw [this]
    · unfold theta
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h' : (a : ℝ) + 1 ≤ d := by exact_mod_cast h
      have k1 : ((rk (palette w.1.col) (w.1.col f) : ℕ) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast kf'
      have k2 : (0 : ℝ) ≤ (rk (palette w.1.col) (w.1.col g) : ℕ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) (palette w.1.col).card)]
  have s0 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 le) (by linarith)
  rw [Real.sin_sub] at s0
  have e1 : offs b (point r α c b H f).1 = _ := e1
  have e2 : H - (point r α c b H f).2 = _ := e2
  have e3 : offs b (point r α c b H g).1 = _ := e3
  have e4 : H - (point r α c b H g).2 = _ := e4
  unfold tilt
  rw [e1, e2, e3, e4]
  linarith

/-- **Past the ray for `f`**: strictly steeper, and at no signal point of the half. -/
def Past (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (f : Fin w.1.n) (x : ℝ × ℝ) : Prop := 0 < tilt r α c b H f x ∧ ∀ j, Half r α c b j → x ≠ point r α c b H j

/-- At the signal point for `f`, or past its ray. -/
def Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (f : Fin w.1.n) (x : ℝ × ℝ) : Prop := x = point r α c b H f ∨ Past r α c b H f x

/-- A part of the way of a leader that is a signal point of the half is one of the two ends of the way. -/
theorem lair_rim (L : Lair r α c b H x x') (D : Duo r α c e b b' l l') (hq : Half r α c b q) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h : partWay x x' γ = point r α c b H q) :
    x = point r α c b H q ∨ x' = point r α c b H q := by
  obtain ⟨N, N' | ⟨h1, h2⟩⟩ := L
  · exact N.rim N' D hq.1 hq.2 g0 g1 h
  have o : offs b (partWay x x' γ).1 = offs b x.1 + γ * (offs b x'.1 - offs b x.1) := offs_mix D.b0 _ _ _
  have v : (partWay x x' γ).2 = x.2 := by show x.2 + γ * (x'.2 - x.2) = _; rw [h2]; ring
  rcases g0.eq_or_lt with rfl | c0
  · rw [SevenRowGroups.part_zero] at h; exact .inl h
  exfalso
  obtain ⟨p1, -, -, p4⟩ := pt_facts (H := H) D hq.1 hq.2
  rw [← h, v] at p4
  rw [← h] at p1
  have d := N.disc D
  have : offs b x.1 < offs b (partWay x x' γ).1 := by rw [o]; nlinarith [mul_pos c0 (sub_pos.2 (N.1.1.trans_lt h1))]
  nlinarith

theorem part_one : partWay x x' 1 = x' := by unfold partWay; exact Prod.ext (by simp) (by simp)

theorem Held.mix (h1 : Held r α c b H f x) (h2 : Held r α c b H f x') (L : Lair r α c b H x x') (D : Duo r α c e b b' l l') (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : Held r α c b H f (partWay x x' γ) := by
  by_cases hp : partWay x x' γ = point r α c b H f
  · exact .inl hp
  right
  constructor
  · rw [tilt_mix D]
    rcases h1 with h1 | ⟨h1, -⟩
    · rcases h2 with h2 | ⟨h2, -⟩
      · rw [h1, h2, mix_self] at hp; exact absurd rfl hp
      · have c0 : 0 < γ := lt_of_le_of_ne g0 fun k => hp (by rw [← k, SevenRowGroups.part_zero, h1])
        rw [h1, tilt_self]; nlinarith [mul_pos c0 h2]
    · rcases h2 with h2 | ⟨h2, -⟩
      · have c1 : γ < 1 := lt_of_le_of_ne g1 fun k => hp (by rw [k, part_one, h2])
        rw [h2, tilt_self]; nlinarith [mul_pos (sub_pos.2 c1) h1]
      · rcases g0.eq_or_lt with k | c0
        · rw [← k]; linarith
        · nlinarith [mul_pos c0 h2, mul_nonneg (sub_nonneg.2 g1) h1.le]
  · intro j hj k
    rcases lair_rim L D hj g0 g1 k with m | m
    · rcases h1 with h1 | h1
      · exact hp (k.trans (m.symm.trans h1))
      · exact h1.2 j hj m
    · rcases h2 with h2 | h2
      · exact hp (k.trans (m.symm.trans h2))
      · exact h2.2 j hj m

/-- **Straight outwards** from the signal point for `f` or from past its ray: past its ray. -/
theorem Held.out (h : Held r α c b H f x) (hf : Half r α c b f) (D : Duo r α c e b b' l l') (N : Nook r α c b H x) (h1 : offs b x.1 < offs b x'.1) (h2 : x'.2 = x.2) : Held r α c b H f x' := by
  right
  constructor
  · have h0 : 0 ≤ tilt r α c b H f x := by rcases h with h | h; exacts [by rw [h, tilt_self], h.1.le]
    rw [tilt_out h2]
    have := mul_pos (sub_pos.2 h1) (sub_pos.2 (pt_facts (H := H) D hf.1 hf.2).2.1)
    linarith
  · intro j hj k
    obtain ⟨p1, -, -, p4⟩ := pt_facts (H := H) D hj.1 hj.2
    rw [← k] at p1 p4
    have d := N.disc D
    rw [h2] at p4
    nlinarith

/-! ## 2. Good and bad looks of a leader, and its number -/

/-- **What a good look does to a leader** at `x`, with the new target `z`: along the ray of one follower `f`, outwards only if `f` is off its row and inwards only if it is on it, while all followers of the half nearer to the base than `f` are on their rows; or, with the whole half on the rows, straight towards the end. -/
def Good (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (t : ℕ) (x x' : ℝ × ℝ) : Prop :=
  (∃ f, Half r α c b f ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ (x = onWay b H (point r α c b H f) s ∧ x' = onWay b H (point r α c b H f) s') ∧
      ((s < s' → ¬ Down r α c H t f) ∧ (s' < s → Down r α c H t f)) ∧ (0 < s ∨ 0 < s' → ∀ g, Half r α c b g → |(plc r α c 0 g).1 - b| < |(plc r α c 0 f).1 - b| → Down r α c H t g)) ∨
    ((∀ g, Half r α c b g → Down r α c H t g) ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x' = partWay x (b, H) s)

theorem Good.nook (G : Good r α c b H t x x') (D : Duo r α c e b b' l l') (N : Nook r α c b H x) : Nook r α c b H x' := by
  rcases G with ⟨f, hf, s, s', -, ⟨s0, s1⟩, ⟨-, rfl⟩, -⟩ | ⟨-, s, s0, s1, rfl⟩
  · exact ray_nook D hf.1 hf.2 s0 s1
  · exact N.mix (nook_end D) D s0 s1

/-- Before and after a good look a leader is not past the ray of a follower that is off its row. -/
theorem Good.flat (G : Good r α c b H t x x') (D : Duo r α c e b b' l l') (hq : Half r α c b q) (no : ¬ Down r α c H t q) : tilt r α c b H q x ≤ 0 ∧ tilt r α c b H q x' ≤ 0 := by
  rcases G with ⟨f, hf, s, s', ⟨s0, -⟩, ⟨s0', -⟩, ⟨rfl, rfl⟩, -, cl⟩ | ⟨h, -⟩
  · have key : ∀ a : ℝ, 0 ≤ a → (0 < a → 0 < s ∨ 0 < s') → a * tilt r α c b H q (point r α c b H f) ≤ 0 := fun a a0 ha => by
      rcases a0.eq_or_lt with rfl | a0
      · rw [zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos a0.le (cross D hf hq (not_lt.1 fun k => no (cl (ha a0) q hq k)))
    rw [tilt_way D, tilt_way D]
    exact ⟨key s s0 .inl, key s' s0' .inr⟩
  · exact absurd (h q hq) no

/-- **At the signal point of a follower off its row** a good look keeps the leader there. -/
theorem Good.stay (G : Good r α c b H t x x') (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hq : Half r α c b q) (no : ¬ Down r α c H t q) (h : x = point r α c b H q) :
    x' = point r α c b H q := by
  rcases G with ⟨f, hf, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, ⟨e1, e2⟩, ⟨-, c2⟩, -⟩ | ⟨k, -⟩
  · obtain ⟨d1, d2⟩ := tm.signal_inj (Ξ := H) (D.lead t).1 (D.inner t hf.1).foll (by rw [D.column t hf.1]; exact hf.2) (D.inner t hq.1).foll (by rw [D.column t hq.1]; exact hq.2) s0 s1
      (by rw [pt_eq D hf.1 rfl, pt_eq D hq.1 rfl, ← e1, h])
    subst d1 d2
    have : s' = 1 := le_antisymm s1' (not_lt.1 fun k => no (c2 k))
    rw [e2, this, onWay_one]
  · exact absurd (k q hq) no

theorem Good.held (G : Good r α c b H t x x') (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hq : Half r α c b q) (no : ¬ Down r α c H t q) (h : Held r α c b H q x) :
    Held r α c b H q x' := by
  rcases h with h | h
  · exact .inl (G.stay D tm hq no h)
  · exact absurd h.1 (not_lt.2 (G.flat D hq no).1)

/-- **The number of a leader with the target `x`**, for the followers of its half that are off their rows: past the ray of one of them, how far it is inside and under `H` (`fall`); on such a ray, `1`; else `1` and `fall`. -/
def val (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (t : ℕ) (x : ℝ × ℝ) : ℝ :=
  if ∃ f, (Half r α c b f ∧ ¬ Down r α c H t f) ∧ 0 < tilt r α c b H f x then fall b H x
  else if ∃ f, (Half r α c b f ∧ ¬ Down r α c H t f) ∧ tilt r α c b H f x = 0 then 1 else 1 + fall b H x

theorem val_mem (D : Duo r α c e b b' l l') (N : Nook r α c b H x) : 0 ≤ val r α c b H t x ∧ val r α c b H t x ≤ 5 / 3 := by
  have h0 := N.fall_nonneg
  have h1 := N.fall_le D
  unfold val; split_ifs <;> constructor <;> linarith

/-- **A good look does not raise the number.** -/
theorem Good.val_le (G : Good r α c b H t x x') (D : Duo r α c e b b' l l') (N : Nook r α c b H x) : val r α c b H t x' ≤ val r α c b H t x := by
  have h0 := N.fall_nonneg
  have n1 : ¬ ∃ f, (Half r α c b f ∧ ¬ Down r α c H t f) ∧ 0 < tilt r α c b H f x := fun ⟨f, ⟨h1, h2⟩, h3⟩ => absurd h3 (not_lt.2 (G.flat D h1 h2).1)
  have n2 : ¬ ∃ f, (Half r α c b f ∧ ¬ Down r α c H t f) ∧ 0 < tilt r α c b H f x' := fun ⟨f, ⟨h1, h2⟩, h3⟩ => absurd h3 (not_lt.2 (G.flat D h1 h2).2)
  unfold val
  rw [ite_eq_right n1, ite_eq_right n2]
  by_cases on : ∃ f, (Half r α c b f ∧ ¬ Down r α c H t f) ∧ tilt r α c b H f x' = 0
  · rw [ite_eq_left on]; split_ifs <;> linarith
  rw [ite_eq_right on]
  rcases G with ⟨f, hf, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, ⟨rfl, rfl⟩, ⟨c1, c2⟩, -⟩ | ⟨h, s, s0, s1, rfl⟩
  · have df : Down r α c H t f := by
      by_contra k
      exact on ⟨f, ⟨hf, k⟩, by rw [tilt_way D, tilt_self, mul_zero]⟩
    have le : s' ≤ s := not_lt.1 fun k => c1 k df
    have on' : ¬ ∃ g, (Half r α c b g ∧ ¬ Down r α c H t g) ∧ tilt r α c b H g (onWay b H (point r α c b H f) s) = 0 := by
      rintro ⟨g, hg, k⟩
      refine on ⟨g, hg, ?_⟩
      rw [tilt_way D] at k ⊢
      rcases mul_eq_zero.1 k with k | k
      · rw [le_antisymm (le.trans k.le) s0', zero_mul]
      · rw [k, mul_zero]
    rw [ite_eq_right on']
    obtain ⟨p1, p2, -⟩ := pt_facts (H := H) D hf.1 hf.2
    unfold fall
    rw [way_offs D.b0, way_offs D.b0, way_depth, way_depth]
    nlinarith [mul_nonneg (sub_nonneg.2 le) (neg_nonneg.2 p1.le), mul_nonneg (sub_nonneg.2 le) (sub_nonneg.2 p2.le)]
  · have on' : ¬ ∃ g, (Half r α c b g ∧ ¬ Down r α c H t g) ∧ tilt r α c b H g x = 0 := fun ⟨g, hg, _⟩ => hg.2 (h g hg.1)
    rw [ite_eq_right on']
    have o : offs b (partWay x (b, H) s).1 = offs b x.1 + s * (offs b b - offs b x.1) := offs_mix D.b0 _ _ _
    have v : (partWay x (b, H) s).2 = x.2 + s * (H - x.2) := rfl
    unfold fall
    rw [o, v, offs_base D.b0]
    nlinarith [mul_nonneg s0 (neg_nonneg.2 N.1.1), mul_nonneg s0 (sub_nonneg.2 N.1.2)]

/-- **A bad look lowers it by a least move**, if it does not lead outside. -/
theorem val_bad (D : Duo r α c e b b' l l') (N : Nook r α c b H x) (N' : Nook r α c b H x') (r0 : 0 < ρ) (h1 : offs b x.1 + ρ ≤ offs b x'.1) (h2 : x'.2 = x.2) :
    val r α c b H t x' ≤ val r α c b H t x - ρ := by
  have a0 := N'.fall_nonneg
  have a1 := N.fall_le D
  have a2 : fall b H x' ≤ fall b H x - ρ := by unfold fall; rw [h2]; linarith
  have up : ∀ {f}, Half r α c b f → tilt r α c b H f x < tilt r α c b H f x' := fun {f} hf => by
    rw [tilt_out h2]
    have := mul_pos (show 0 < offs b x'.1 - offs b x.1 by linarith) (sub_pos.2 (pt_facts (H := H) D hf.1 hf.2).2.1)
    linarith
  unfold val
  by_cases d : ∃ f, (Half r α c b f ∧ ¬ Down r α c H t f) ∧ 0 < tilt r α c b H f x
  · obtain ⟨f, hf, k⟩ := id d
    rw [ite_eq_left d, ite_eq_left ⟨f, hf, k.trans (up hf.1)⟩]; exact a2
  rw [ite_eq_right d]
  by_cases o : ∃ f, (Half r α c b f ∧ ¬ Down r α c H t f) ∧ tilt r α c b H f x = 0
  · obtain ⟨f, hf, k⟩ := id o
    rw [ite_eq_left o, ite_eq_left ⟨f, hf, k ▸ up hf.1⟩]; linarith
  rw [ite_eq_right o]
  split_ifs <;> linarith

/-! ## 3. One half of the team -/

/-- `q` rests on `H` or on its row. -/
def Calm (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (q : Fin w.1.n) : Prop := At r α c H t q ∨ At r α c (rowOf w.1.col H q) t q

/-- **What fixes the height in a half**: two of its followers are on their rows; or all but at most one rest on `H` or on their rows, and the leader is at the signal point of this one or past its ray, place and target; and a leader at the signal point of a follower off its row stays there or goes past the ray. -/
def Anchor (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (∃ i g, Two r α c b i g ∧ Down r α c H t i ∧ Down r α c H t g) ∨
    ((∀ q z, Half r α c b q → Half r α c b z → q ≠ z → Calm r α c H t q ∨ Calm r α c H t z) ∧
      (∀ q, Half r α c b q → ¬ Calm r α c H t q → Held r α c b H q (plc r α c t l) ∧ Held r α c b H q (tgt r α c t l)) ∧
      ∀ q, Half r α c b q → ¬ Down r α c H t q → plc r α c t l = point r α c b H q → Held r α c b H q (tgt r α c t l))

/-- **One half**: the leader is in its nook, or is sent straight outside from there; every follower is between its row and `H`, place and target, rests if it is on its row, and is not sent up to `H` from below; and the height is fixed. -/
structure Side (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  foll : ∀ q, Half r α c b q → (rowOf w.1.col H q ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H) ∧ (rowOf w.1.col H q ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ H) ∧
    ((plc r α c t q).2 = rowOf w.1.col H q → (tgt r α c t q).2 = rowOf w.1.col H q) ∧ ((plc r α c t q).2 < H → (tgt r α c t q).2 < H)
  anch : Anchor r α c b l H t

theorem Side.calm_of (S : Side r α c b l H t) (hq : Half r α c b q) (h : Down r α c H t q) : Calm r α c H t q := .inr ⟨h, (S.foll q hq).2.2.1 h⟩

/-- Beside any follower there is another one of the half on `H` or on its row. -/
theorem Side.other (S : Side r α c b l H t) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b j₁ j₂ j₃) (q : Fin w.1.n) :
    ∃ j, Half r α c b j ∧ j ≠ q ∧ ((plc r α c t j).2 = H ∨ (plc r α c t j).2 = rowOf w.1.col H j) := by
  rcases S.anch with ⟨i, g, P, h1, h2⟩ | ⟨h, -⟩
  · by_cases k : i = q
    · exact ⟨g, ⟨P.foll.2, P.own.2⟩, fun m => P.ne (k.trans m.symm), .inr h2⟩
    · exact ⟨i, ⟨P.foll.1, P.own.1⟩, k, .inr h1⟩
  have key : ∀ a d, Half r α c b a → Half r α c b d → a ≠ d → a ≠ q → d ≠ q → ∃ j, Half r α c b j ∧ j ≠ q ∧ ((plc r α c t j).2 = H ∨ (plc r α c t j).2 = rowOf w.1.col H j) := fun a d ha hd ad aq dq => by
    rcases h a d ha hd ad with k | k
    · exact ⟨a, ha, aq, k.imp And.left And.left⟩
    · exact ⟨d, hd, dq, k.imp And.left And.left⟩
  obtain ⟨⟨f1, f2, f3⟩, ⟨o1, o2, o3⟩, ⟨n1, n2, n3⟩, -⟩ := C
  by_cases a1 : j₁ = q
  · subst a1; exact key j₂ j₃ ⟨f2, o2⟩ ⟨f3, o3⟩ n3.symm n1.symm n2
  by_cases a2 : j₂ = q
  · subst a2; exact key j₁ j₃ ⟨f1, o1⟩ ⟨f3, o3⟩ n2.symm a1 n3
  · exact key j₁ j₂ ⟨f1, o1⟩ ⟨f2, o2⟩ n1 a1 a2

/-- **What both halves share at one time**: no homecoming; every final view is one for `H`; and two followers rest on their rows. -/
structure Air (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (i g : Fin w.1.n) (t : ℕ) : Prop where
  home : ¬ ∃ X, HomeX (plc r α c t) X
  level : ∀ β p a X, Leads (plc r α c t) β p → InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X → X = H
  foll : (Fo r α c i ∧ Fo r α c g) ∧ i ≠ g
  low : Down r α c H t i ∧ Down r α c H t g

theorem Air.other (R : Air r α c H i g t) (q : Fin w.1.n) : ∃ j, Fo r α c j ∧ j ≠ q ∧ Down r α c H t j := by
  by_cases h : i = q
  · exact ⟨g, R.foll.1.2, fun k => R.foll.2 (h.trans k.symm), R.low.2⟩
  · exact ⟨i, R.foll.1.1, h, R.low.1⟩

/-- **What a follower `q` reads, the leaders `Apart`** (`foll_see`), with the places of the leaders in the last case: both are on their base columns. -/
theorem see (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (hq : Half r α c b q) (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨
    (∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 q).1 k ∧
      ((plc r α c t l).2 < Ξ ∧ Ξ - 1 / 3 ≤ (plc r α c t l).2) ∧
      (∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → f ≠ q → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f) ∧
      row Ξ k ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∨
    (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧
      ∃ X, (∀ f, f ≠ q → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) ∧ |(plc r α c t q).2 - rowOf w.1.col X l| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) q).2 - rowOf w.1.col X l| ≤ 1 / 4 := by
  have D := O.duo
  obtain ⟨hq, oq⟩ := hq
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH (D.inner t hq).foll (D.look hl).2.2 with h | home | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, oth, -, z1, z2⟩
  · exact .inl (by rw [h])
  · rcases foll_see O ht A tm hq oq hH hl with h | ⟨Ξ, k, k1, k2, hs, -⟩ | h
    · exact .inl h
    · have m1 := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) hq⟩ oq hq.foll k1 k2).1
      rw [← hs, home b l (D.lead t), offs_base D.b0] at m1; exact absurd m1 (lt_irrefl _)
    · exact .inr (.inr ⟨home, h⟩)
  · rcases foll_see O ht A tm hq oq hH hl with h | h | ⟨X, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · obtain rfl : β = b := own_unique hp.1 (D.lead t).1 (tm.onCol (D.inner t hq).foll) hoβ (by rw [D.column t hq]; exact oq)
      obtain rfl : p = l := by
        rcases D.third hp with ⟨-, h⟩ | ⟨h, -⟩
        exacts [h, absurd h D.ne]
      obtain ⟨-, m2, m3, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol (D.inner t hq).foll) hoβ (D.inner t hq).foll k1 k2
      exact .inr (.inl ⟨Ξ, k, k1, k2, by rw [← D.column t hq]; exact hs, by rw [hs]; exact ⟨m2, m3⟩,
        fun f hf of hne => oth f (D.inner t hf).foll (by rw [D.column t hf]; exact of) hne, z1, z2⟩)

/-- **One look of a follower `q` of the half**: it stays; or its leader is at its signal point, and it goes down, not under its row; or it reads a final phase: it is strictly between its row and `H`, and stays there, all others are on their rows, and both leaders are on their base columns. -/
theorem Side.foll_look (S : Side r α c b l H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b j₁ j₂ j₃)
    (R : Air r α c H i g t) (hq : Half r α c b q) (hl : r.Looks t q) : (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨
    (plc r α c t l = point r α c b H q ∧ rowOf w.1.col H q ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∨
    ((rowOf w.1.col H q < (plc r α c t q).2 ∧ (plc r α c t q).2 < H) ∧ (rowOf w.1.col H q ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 < H)) ∧
      (∀ f, Fo r α c f → f ≠ q → Down r α c H t f) ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
  have D := O.duo
  rcases see O ht A tm hq R.home hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z1, z2⟩ | ⟨home, X, oth, h1, h2⟩
  · exact .inl h
  · obtain ⟨j, hj, jq, hr⟩ := S.other C q
    have hX : Ξ = H := level_eq hr (oth j hj.1 hj.2 jq) (by linarith [S.lead.1.high D]) (by linarith [S.lead.1.1.2])
    subst hX
    obtain ⟨h, rfl⟩ := S.lead.1.sig D tm hq.1 hq.2 k1 k2 hs
    exact .inr (.inl ⟨h, z1, z2⟩)
  · obtain ⟨j, hj, jq, dj⟩ := R.other q
    have hX : X = H := by
      have h1 := oth j jq hj
      unfold Down at dj
      linarith [rowOf_sub (w := w) H X j]
    subst hX
    refine .inr (.inr ⟨?_, fun f hf fq => oth f fq hf, home⟩)
    have h3 := SevenLastHomeOutHalf.leadRow_far A hq.1 X
    have h4 := (S.foll q hq).1.1
    have h5 := rowOf_le w.1.col X l
    unfold SevenLastHomeOutHalf.leadRow at h3
    unfold rowOf at h1 h2 h3 h4 h5 ⊢
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h2
    rcases le_abs'.1 h3 with h3 | h3
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · linarith

/-- **One look of the leader**: a good one (`Good`); or a bad one, straight outwards, `1/2` outside or at least a least move. -/
theorem Side.lead_look (S : Side r α c b l H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b j₁ j₂ j₃)
    (R : Air r α c H i g t) (hl : r.Looks t l) :
    (Snd w.1.col (plc r α c t) l → Good r α c b H t (plc r α c t l) (tgt r α c (t + 1) l)) ∧
    (¬ Snd w.1.col (plc r α c t) l → (offs b (plc r α c t l).1 < offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 = (plc r α c t l).2) ∧
      (offs b (tgt r α c (t + 1) l).1 = 1 / 2 ∨ offs b (plc r α c t l).1 + δ / α ≤ offs b (tgt r α c (t + 1) l).1)) := by
  have D := O.duo
  have N := S.lead.1
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 z'
  have hT := (D.look hl).2.2
  have fo : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Fo r α c j := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  have ow : ∀ {j}, Fo r α c j → Own b (plc r α c t j).1 → Half r α c b j := fun {j} h o => ⟨h, by rw [← D.column t h]; exact o⟩
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · by_cases fin : ∃ a ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l a) Ξ
    · obtain ⟨a, ha, X, hF⟩ := fin
      obtain rfl := R.level b l a X (D.lead t) hF
      obtain ⟨s, s0, s1, h, -⟩ := SevenLastHomeOutLift.final_rises tm D.even (D.lead t) hT R.home (O.no_wait ht) (fun γ q hq => by
        rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [SevenLastHomeOld.not_out D.b0 N.1.1, SevenLastHomeOld.not_out D.b0' z']) ha hF ⟨i, (D.inner t R.foll.1.1).foll, sub_eq_zero.2 R.low.1⟩ (D.lead' t) D.ne.symm
        (fun f hf => by rw [← A.1]; exact A.2 f (fo hf))
      refine .inr ⟨fun g hg => ?_, s, s0, s1, h⟩
      by_contra k
      obtain ⟨-, -, h | h⟩ := off_lead D A tm (D.lead t) hF hg.1 k
      · exact absurd h.1 (not_lt.2 (S.foll g hg).1.1)
      · exact h.2 (by rw [D.column t hg.1]; exact hg.2)
    · left
      obtain ⟨a, ha, -, X, hI | hF⟩ := hS
      swap
      · exact absurd ⟨a, ha, X, hF⟩ fin
      have hX : X = H := by
        obtain ⟨⟨k1, k2⟩, rd⟩ := half_read D tm (SevenSeenService.serve_of tm (D.lead t) hI).1
        have b1 : H - 1 / 3 ≤ X := (N.high D).trans k1
        have b2 : X ≤ H + 1 / 3 := by linarith [N.1.2]
        obtain ⟨j, hj, -, h1⟩ := S.other C l
        obtain ⟨j', hj', ne, h2⟩ := S.other C j
        rcases or_assoc.2 (rd j hj.1 hj.2) with h | ⟨-, h⟩
        · exact level_eq h1 h b1 b2
        rcases or_assoc.2 (rd j' hj'.1 hj'.2) with h' | ⟨-, h'⟩
        · exact level_eq h2 h' b1 b2
        · exact absurd (one_called D tm hj'.1 hj'.2 hj.1 hj.2 h' h) ne
      subst hX
      obtain ⟨S', O'⟩ := SevenSeenService.lead_look tm (D.lead t) hT hI fin
      obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, e2, c1, c2⟩ := S'.lead b l (D.lead t)
      obtain ⟨o1, o2⟩ := O' b l (D.lead t)
      have ff := ow (fo hf) of
      rw [Function.update_self] at e2 o2
      refine ⟨f, ff, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, ⟨by rw [← pt_eq D ff.1 rfl]; exact e1, by rw [← pt_eq D ff.1 rfl]; exact e2⟩, ⟨c1, c2⟩, fun h g hg lt => ?_⟩
      have cl : Clear w.1.col (plc r α c t) b X f := by
        rcases h with h | h
        exacts [o1 f hf of s h s1 e1, o2 f hf of s' h s1' e2]
      exact cl g (D.inner t hg.1).foll (by rw [D.column t hg.1]; exact hg.2) (by rw [D.column t hg.1, D.column t ff.1]; exact lt)
  · have low : (plc r α c t i).2 + 3 / 4 < (plc r α c t l).2 := by
      have := R.low.1
      unfold Down at this
      rw [this]; linarith [N.high D, rowOf_le w.1.col H i]
    have o : offs b (plc r α c t l).1 < 2 / 5 := by linarith [N.1.1]
    obtain ⟨m1, m2⟩ := bad_level D.n5 (D.lead t) D.b0 hT R.home (O.no_wait ht) hS o (D.inner t R.foll.1.1) low
    have k := bad_gain D.n5 (D.lead t) D.b0 hT R.home (O.no_wait ht) hS o (D.inner t R.foll.1.1) low D.step_pos.le
    refine ⟨⟨?_, m2⟩, k⟩
    rcases k with k | k
    · linarith [N.1.1]
    · linarith [D.step_pos]

/-! ## 4. One event -/

/-- The leader has gone outside, as `Gone` wants it. -/
def Off (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1 ∧ SevenLastHomeOutPithMeets.High b H (plc r α c t l) (tgt r α c t l)

/-- Rest on `H` or on the row is kept if only the followers' second coordinates are. -/
theorem calm_congr (h1 : (plc r α c s q).2 = (plc r α c t q).2) (h2 : (tgt r α c s q).2 = (tgt r α c t q).2) : Calm r α c H s q ↔ Calm r α c H t q := by
  unfold Calm At; rw [h1, h2]

/-- **Everybody goes a part of its way**: the half stays as it is, or its leader is outside. -/
theorem Side.move (S : Side r α c b l H t) (D : Duo r α c e b b' l l') {γ : Fin w.1.n → ℝ} (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1)
    (hx : plc r α c (t + 1) = fun j => partWay (plc r α c t j) (tgt r α c t j) (γ j)) (hy : tgt r α c (t + 1) = tgt r α c t) :
    Side r α c b l H (t + 1) ∨ Off r α c b l H (t + 1) := by
  have hx2 : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [hx]; rfl
  have hx1 : ∀ j, plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) (γ j) := fun j => by rw [hx]
  have rest : ∀ {q}, Half r α c b q → Down r α c H t q → Down r α c H (t + 1) q := fun {q} hq h => by unfold Down; rw [hx2, (S.foll q hq).2.2.1 h, h]; ring
  have calm : ∀ {q}, Calm r α c H t q → Calm r α c H (t + 1) q := fun {q} h => by
    unfold Calm At at h ⊢; rw [hx2, hy]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨by ring, rfl⟩
    · right; rw [h1, h2]; exact ⟨by ring, rfl⟩
  have L := S.lead.mix D (hγ l).1 (hγ l).2
  rw [← hx1] at L
  rcases L with L | L
  swap
  · exact .inr (by unfold Off; rw [hy]; exact L)
  refine .inl ⟨by rw [hy]; exact L, fun q hq => ?_, ?_⟩
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := S.foll q hq
    obtain ⟨g0, g1⟩ := hγ q
    rw [hy, hx2]
    refine ⟨⟨mix_ge g0 g1 a1 a3, by nlinarith⟩, ⟨a3, a4⟩, fun k => ?_, fun k => ?_⟩
    · by_contra ne
      have f2' := lt_of_le_of_ne a3 (Ne.symm ne)
      have f1' := lt_of_le_of_ne a1 fun k => ne (a5 k.symm)
      have := mix_ge g0 g1 (min_le_left (plc r α c t q).2 (tgt r α c t q).2) (min_le_right _ _)
      linarith [lt_min f1' f2']
    · by_contra ne
      have e1 : (tgt r α c t q).2 = H := le_antisymm a4 (not_lt.1 ne)
      have e2 : (plc r α c t q).2 = H := le_antisymm a2 (not_lt.1 fun k => ne (a6 k))
      rw [e1, e2] at k; simp at k
  · rcases S.anch with ⟨i, g, P, h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨i, g, P, rest ⟨P.foll.1, P.own.1⟩ h1, rest ⟨P.foll.2, P.own.2⟩ h2⟩
    right
    refine ⟨fun q z hq hz qz => (h1 q z hq hz qz).imp calm calm, fun q hq h => ?_, fun q hq h k => ?_⟩
    · obtain ⟨k1, k2⟩ := h2 q hq fun k => h (calm k)
      rw [hy, hx1]
      exact ⟨k1.mix k2 S.lead D (hγ l).1 (hγ l).2, k2⟩
    · rw [hy]
      rw [hx1] at k
      rcases lair_rim S.lead D hq (hγ l).1 (hγ l).2 k with k | k
      · exact h3 q hq (fun k => h (rest hq k)) k
      · exact .inl k

/-- A look of a robot that is not of this half does not change the half. -/
theorem Side.idle (S : Side r α c b l H t) (hx : plc r α c (t + 1) = plc r α c t) (hy : ∀ q, q = l ∨ Half r α c b q → tgt r α c (t + 1) q = tgt r α c t q) : Side r α c b l H (t + 1) := by
  have cm : ∀ {q}, Half r α c b q → (Calm r α c H (t + 1) q ↔ Calm r α c H t q) := fun {q} hq => calm_congr (by rw [hx]) (by rw [hy q (.inr hq)])
  have dn : ∀ {q}, Down r α c H (t + 1) q ↔ Down r α c H t q := fun {q} => by unfold Down; rw [hx]
  refine ⟨by rw [hx, hy l (.inl rfl)]; exact S.lead, fun q hq => by rw [hx, hy q (.inr hq)]; exact S.foll q hq, ?_⟩
  rcases S.anch with ⟨i, g, P, h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨i, g, P, dn.2 h1, dn.2 h2⟩
  · refine .inr ⟨fun q z hq hz qz => (h1 q z hq hz qz).imp (cm hq).2 (cm hz).2, fun q hq h => ?_, fun q hq h k => ?_⟩
    · rw [hx, hy l (.inl rfl)]; exact h2 q hq fun k => h ((cm hq).2 k)
    · rw [hy l (.inl rfl)]; exact h3 q hq (fun k => h (dn.2 k)) (by rw [← hx]; exact k)

/-- **The leader of the half looks.** -/
theorem Side.lead_next (S : Side r α c b l H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b j₁ j₂ j₃)
    (R : Air r α c H i g t) (hl : r.Looks t l) : Side r α c b l H (t + 1) := by
  have D := O.duo
  have N := S.lead.1
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 z'
  obtain ⟨-, hx, -⟩ := D.look hl
  obtain ⟨good, bad⟩ := S.lead_look O ht A z' C R hl
  have hy : ∀ q, Half r α c b q → tgt r α c (t + 1) q = tgt r α c t q := fun q hq => by
    have ql : q ≠ l := fun k => hq.1 b (D.lead 0).1 (k ▸ (D.lead 0).2)
    rcases D.one t q with ⟨-, -, -, -, e2⟩ | ⟨hl', -⟩
    · exact e2
    · exact absurd (SevenNoSink.looks_same hl' hl) ql
  have cm : ∀ {q}, Half r α c b q → (Calm r α c H (t + 1) q ↔ Calm r α c H t q) := fun {q} hq => calm_congr (by rw [hx]) (by rw [hy q hq])
  have dn : ∀ {q}, Down r α c H (t + 1) q ↔ Down r α c H t q := fun {q} => by unfold Down; rw [hx]
  have L : Nook r α c b H (tgt r α c (t + 1) l) ∨ (0 < offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 = (plc r α c t l).2) := by
    by_cases hS : Snd w.1.col (plc r α c t) l
    · exact .inl ((good hS).nook D N)
    · obtain ⟨⟨k1, k2⟩, -⟩ := bad hS; exact N.out D k1.le k2
  have hold : ∀ q, Half r α c b q → ¬ Down r α c H t q → Held r α c b H q (plc r α c t l) → Held r α c b H q (tgt r α c (t + 1) l) := fun q hq no h => by
    by_cases hS : Snd w.1.col (plc r α c t) l
    · exact (good hS).held D tm hq no h
    · obtain ⟨⟨k1, k2⟩, -⟩ := bad hS; exact h.out hq D N k1 k2
  refine ⟨by rw [hx]; exact ⟨N, L⟩, fun q hq => by rw [hx, hy q hq]; exact S.foll q hq, ?_⟩
  rcases S.anch with ⟨i, g, P, h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨i, g, P, dn.2 h1, dn.2 h2⟩
  · refine .inr ⟨fun q z hq hz qz => (h1 q z hq hz qz).imp (cm hq).2 (cm hz).2, fun q hq h => ?_, fun q hq h k => ?_⟩
    · have no : ¬ Calm r α c H t q := fun k => h ((cm hq).2 k)
      have k1 := (h2 q hq no).1
      rw [hx]; exact ⟨k1, hold q hq (fun k => no (S.calm_of hq k)) k1⟩
    · exact hold q hq (fun k => h (dn.2 k)) (.inl (by rw [← hx]; exact k))

/-- **A follower of the half looks.** -/
theorem Side.foll_next (S : Side r α c b l H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b j₁ j₂ j₃)
    (R : Air r α c H i g t) (hq : Half r α c b q) (hl : r.Looks t q) : Side r α c b l H (t + 1) := by
  have D := O.duo
  obtain ⟨e0, hx, -⟩ := D.look hl
  have hy : ∀ j, j ≠ q → tgt r α c (t + 1) j = tgt r α c t j := fun j jq => by
    rcases D.one t j with ⟨-, -, -, -, e2⟩ | ⟨hl', -⟩
    · exact e2
    · exact absurd (SevenNoSink.looks_same hl' hl) jq
  have lq : l ≠ q := fun k => hq.1 b (D.lead 0).1 (k ▸ (D.lead 0).2)
  have dn : ∀ {q}, Down r α c H (t + 1) q ↔ Down r α c H t q := fun {q} => by unfold Down; rw [hx]
  have cm : ∀ {j}, j ≠ q → (Calm r α c H (t + 1) j ↔ Calm r α c H t j) := fun {j} jq => calm_congr (by rw [hx]) (by rw [hy j jq])
  have see := S.foll_look O ht A tm C R hq hl
  obtain ⟨⟨a1, a2⟩, -, a5, a6⟩ := S.foll q hq
  refine ⟨by rw [hx, hy l lq]; exact S.lead, fun j hj => ?_, ?_⟩
  · by_cases jq : j = q
    · subst jq
      rw [hx]
      rcases see with h | ⟨-, h1, h2⟩ | ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩
      · rw [h]; exact ⟨⟨a1, a2⟩, ⟨a1, a2⟩, id, id⟩
      · exact ⟨⟨a1, a2⟩, ⟨h1, h2.trans a2⟩, fun k => le_antisymm (h2.trans k.le) h1, fun k => h2.trans_lt k⟩
      · exact ⟨⟨a1, a2⟩, ⟨h3, h4.le⟩, fun k => absurd k h1.ne', fun _ => h4⟩
    · rw [hx, hy j jq]; exact S.foll j hj
  · rcases S.anch with ⟨i, g, P, h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨i, g, P, dn.2 h1, dn.2 h2⟩
    have C3 : ∀ j, Half r α c b j → ¬ Down r α c H (t + 1) j → plc r α c (t + 1) l = point r α c b H j → Held r α c b H j (tgt r α c (t + 1) l) := fun j hj h k => by
      rw [hy l lq]; exact h3 j hj (fun k => h (dn.2 k)) (by rw [← hx]; exact k)
    -- everybody else is calm, or `q` is as it was
    have key : (∀ j, Half r α c b j → j ≠ q → Calm r α c H t j) ∨ (Calm r α c H (t + 1) q ↔ Calm r α c H t q) := by
      rcases see with h | ⟨h, -⟩ | ⟨-, h, -⟩
      · exact .inr (calm_congr (by rw [hx]) (by rw [h, e0]))
      · left; intro j hj jq
        by_contra no
        rcases (h2 j hj no).1 with k | k
        · exact jq (pt_inj D tm hj.1 hj.2 hq.1 hq.2 (k.symm.trans h))
        · exact k.2 q hq h
      · exact .inl fun j hj jq => .inr ⟨h j hj.1 jq, (S.foll j hj).2.2.1 (h j hj.1 jq)⟩
    refine .inr ⟨fun j z hj hz jz => ?_, fun j hj no => ?_, C3⟩
    · rcases key with key | key
      · by_cases jq : j = q
        · exact .inr ((cm fun k => jz (jq.trans k.symm)).2 (key z hz fun k => jz (jq.trans k.symm)))
        · exact .inl ((cm jq).2 (key j hj jq))
      · have cm' : ∀ j, Calm r α c H (t + 1) j ↔ Calm r α c H t j := fun j => by
          by_cases jq : j = q
          exacts [jq ▸ key, cm jq]
        exact (h1 j z hj hz jz).imp (cm' j).2 (cm' z).2
    · rw [hx, hy l lq]
      by_cases jq : j = q
      · subst jq
        by_cases c : Calm r α c H t j
        · rcases see with h | ⟨h, k1, k2⟩ | ⟨⟨⟨k1, k2⟩, -⟩, -⟩
          · exact absurd ((calm_congr (by rw [hx]) (by rw [h, e0])).2 c) no
          · refine ⟨.inl h, h3 j hj (fun d => no (.inr ⟨by rw [hx]; exact d, ?_⟩)) h⟩
            exact le_antisymm (k2.trans (le_of_eq d)) k1
          · rcases c with c | c
            · exact absurd c.1 k2.ne
            · exact absurd c.1 k1.ne'
        · exact h2 j hj c
      · exact h2 j hj fun k => no ((cm jq).2 k)

/-- **The state of this file**: both halves are as `Side` says, for one height `H`, and `i`, `g` of the half of `b` (they have different colours: `Twain`) are on their rows. -/
structure Woven (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i g : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  low : Down r α c H t i ∧ Down r α c H t g
  side : Side r α c b l H t
  side' : Side r α c b' l' H t

theorem Woven.team (S : Woven r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D S.side.lead.1.1.1 S.side'.lead.1.1.1

theorem Woven.air (S : Woven r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : Twain r α c b i g) : Air r α c H i g t :=
  ⟨hue_home D P S.low.1 S.low.2, fun _ _ _ _ hp hF => final_level D A (S.team D) P S.low.1 S.low.2 hp hF, ⟨P.two.foll, P.two.ne⟩, S.low⟩

theorem half_or (D : Duo r α c e b b' l l') (hf : Fo r α c f) : Half r α c b f ∨ Half r α c b' f :=
  (SevenLevels.own_or (D.lead 0).1 D.b0 (D.lead' 0).1 D.ne.symm (plc r α c 0 f).1).imp (fun h => ⟨hf, h⟩) fun h => ⟨hf, h⟩

theorem half_not (D : Duo r α c e b b' l l') (h : Half r α c b f) : ¬ Half r α c b' f := fun h' =>
  D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).isLt, Settle.inner_at D.n5 (D.cells 0) h.1⟩ h.2 h'.2)

/-- **One event keeps the state, or a leader is outside.** -/
theorem Woven.next (S : Woven r α c b b' l l' i g H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (P : Twain r α c b i g) :
    Woven r α c b b' l l' i g H (t + 1) ∨ Gone r α c b b' l l' g H (t + 1) ∨ Gone r α c b' b l' l g H (t + 1) := by
  have D := O.duo
  have tm := S.team D
  have R := S.air D A P
  have A' := SevenLastHomeOutHalf.apart_symm A
  obtain ⟨j₁, j₂, j₃, C⟩ := SevenLastHomeOutCalled.trio_ex D n8
  obtain ⟨k₁, k₂, k₃, C'⟩ := SevenLastHomeOutCalled.trio_ex D.symm n8
  have hi : Half r α c b i := ⟨P.two.foll.1, P.two.own.1⟩
  have hg : Half r α c b g := ⟨P.two.foll.2, P.two.own.2⟩
  rcases SevenLastCaseOne.event D t with ⟨p, hp, -, hx, hoth⟩ | ⟨γ, hγ, hx, hy⟩
  · left
    have low : Down r α c H (t + 1) i ∧ Down r α c H (t + 1) g := by unfold Down; rw [hx]; exact S.low
    have ll := lead_ne D
    have nf : ∀ {β m q}, Leads (plc r α c 0) β m → Fo r α c q → q ≠ m := fun {β m q} hm hq k => hq β hm.1 (k ▸ hm.2)
    by_cases pl : p = l
    · subst pl
      exact ⟨low, S.side.lead_next O ht A S.side'.lead.1.1.1 C' R hp, S.side'.idle hx fun q hq => hoth q (hq.elim (fun h => h ▸ ll.symm) fun h => nf (D.lead 0) h.1)⟩
    by_cases pl' : p = l'
    · subst pl'
      exact ⟨low, S.side.idle hx fun q hq => hoth q (hq.elim (fun h => h ▸ ll) fun h => nf (D.lead' 0) h.1), S.side'.lead_next O.symm ht A' S.side.lead.1.1.1 C R hp⟩
    have fp := foll_of D pl pl'
    rcases half_or D fp with h | h
    · exact ⟨low, S.side.foll_next O ht A tm C' R h hp, S.side'.idle hx fun q hq => hoth q (hq.elim (fun k => k ▸ Ne.symm pl') fun h' k => half_not D h (k ▸ h'))⟩
    · exact ⟨low, S.side.idle hx fun q hq => hoth q (hq.elim (fun k => k ▸ Ne.symm pl) fun h' k => half_not D h' (k ▸ h)), S.side'.foll_next O.symm ht A' tm C R h hp⟩
  · have rest : ∀ {q}, Half r α c b q → Down r α c H t q → At r α c (rowOf w.1.col H q) (t + 1) q := fun {q} hq h => by
      have k := (S.side.foll q hq).2.2.1 h
      refine ⟨?_, by rw [hy]; exact k⟩
      have : (plc r α c (t + 1) q).2 = (plc r α c t q).2 + γ q * ((tgt r α c t q).2 - (plc r α c t q).2) := by rw [hx]; rfl
      rw [this, k, h]; ring
    have rg := rest hg S.low.2
    rcases S.side.move D hγ hx hy with K | ⟨o1, o2, o3⟩
    · rcases S.side'.move D.symm hγ hx hy with K' | ⟨o1, o2, o3⟩
      · exact .inl ⟨⟨(rest hi S.low.1).1, rg.1⟩, K, K'⟩
      · exact .inr (.inl ⟨⟨o1, o2⟩, ⟨K.lead.high D, o3⟩, rg⟩)
    · refine .inr (.inr ⟨⟨o1, o2⟩, ⟨?_, o3⟩, rg⟩)
      rcases S.side'.move D.symm hγ hx hy with K' | ⟨-, -, h⟩
      exacts [K'.lead.high D.symm, h]

/-! ## 5. A final phase, or a last signal, while one follower is off its row -/

/-- The target of a leader is in its cell. -/
theorem aim_near (D : Duo r α c e b b' l l') (h : offs b (tgt r α c t l).1 ≤ 0) : |(tgt r α c t l).1 - b| < 1 / 3 := by
  refine SevenSeenOver.inside_abs D.b0 ?_ (SevenLastHomeOld.not_out D.b0 h)
  rcases ((D.stay t).2 l).2 with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · rcases D.cells t l with ⟨m1, m2⟩ | ⟨m1, -⟩
    · rw [← wide_unique D.n5 m1 (D.lead t).1 m2 (D.lead t).2]; exact k2
    · exact absurd k1 m1
  · rcases D.cells t l with ⟨m1, -⟩ | ⟨-, m2⟩
    · exact absurd m1 k1
    · have : (tgt r α c t l).1 = (plc r α c t l).1 := k2.trans m2.symm
      rw [this]; exact (D.lead t).2

/-- **The height of a service is `H`**, read in one half. -/
theorem Side.serve_level (S : Side r α c b l H t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b j₁ j₂ j₃)
    (h : Serve w.1.col (plc r α c t) (plc r α c t) X) : X = H := by
  have N := S.lead.1
  obtain ⟨⟨k1, k2⟩, rd⟩ := half_read D tm h
  have b1 : H - 1 / 3 ≤ X := (N.high D).trans k1
  have b2 : X ≤ H + 1 / 3 := by linarith [N.1.2]
  obtain ⟨j, hj, -, h1⟩ := S.other C l
  obtain ⟨j', hj', ne, h2⟩ := S.other C j
  rcases or_assoc.2 (rd j hj.1 hj.2) with h | ⟨-, h⟩
  · exact level_eq h1 h b1 b2
  rcases or_assoc.2 (rd j' hj'.1 hj'.2) with h' | ⟨-, h'⟩
  · exact level_eq h2 h' b1 b2
  · exact absurd (one_called D tm hj'.1 hj'.2 hj.1 hj.2 h' h) ne

/-- **A good look of `l` while a follower of its half is strictly between its row and `H`**: `l` is at the signal point for it. -/
theorem Side.at_point (S : Side r α c b l H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b j₁ j₂ j₃)
    (R : Air r α c H i g t) (hS : Snd w.1.col (plc r α c t) l) (hq : Half r α c b q) (h : rowOf w.1.col H q < (plc r α c t q).2 ∧ (plc r α c t q).2 < H) : plc r α c t l = point r α c b H q := by
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · have h' := (SevenSeenService.serve_of tm (D.lead t) hI).1
    obtain rfl := S.serve_level D tm C h'
    rcases (half_read D tm h').2 q hq.1 hq.2 with k | k | ⟨-, k⟩
    · exact absurd k h.2.ne
    · exact absurd k h.1.ne'
    · rw [k]; exact pt_eq D hq.1 rfl
  · obtain rfl := R.level b l a X (D.lead t) hF
    obtain ⟨-, -, k | k⟩ := off_lead D A tm (D.lead t) hF hq.1 h.1.ne'
    · exact absurd k.1 (not_lt.2 h.1.le)
    · exact absurd (by rw [D.column t hq.1]; exact hq.2) k.2

/-- **A stretch of the state in which all looks of the leaders are good and nobody lands on its row**; `b` and `b'` play the same part. -/
structure Span (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i g : Fin w.1.n) (H : ℝ) (s u : ℕ) : Prop where
  side : ∀ t, s ≤ t → t ≤ u → Side r α c b l H t ∧ Side r α c b' l' H t
  aim : ∀ t, s ≤ t → t ≤ u → offs b (tgt r α c t l).1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0
  air : ∀ t, s ≤ t → t ≤ u → Air r α c H i g t
  good : ∀ t, s ≤ t → t < u → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p
  same : ∀ t, s ≤ t → t ≤ u → ∀ f, Fo r α c f → (Down r α c H t f ↔ Down r α c H s f)

theorem Span.symm (S : Span r α c b b' l l' i g H s u) : Span r α c b' b l' l i g H s u :=
  ⟨fun t h1 h2 => (S.side t h1 h2).symm, fun t h1 h2 => (S.aim t h1 h2).symm, S.air, S.good, S.same⟩

theorem Span.team (S : Span r α c b b' l l' i g H s u) (D : Duo r α c e b b' l l') (h1 : s ≤ t) (h2 : t ≤ u) : Team (plc r α c t) w.1.col e :=
  SevenLastMono.team_in D (S.side t h1 h2).1.lead.1.1.1 (S.side t h1 h2).2.lead.1.1.1

/-- **Only `q` is off its row, strictly between it and `H`**: within three epochs the start is over.  First the leader of its half is at the signal point for `q`, and stays; then `q` looks, and is not sent upwards; then the other leader looks, and its good view is a service that the whole state fits. -/
theorem Span.late (S : Span r α c b b' l l' i g H s u) (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (sτ : s ≤ τ) (hq : Half r α c b q)
    (h : rowOf w.1.col H q < (plc r α c τ q).2 ∧ (plc r α c τ q).2 < H) (oth : ∀ f, Fo r α c f → f ≠ q → Down r α c H τ f) (E : r.EpochsBetween 3 τ u) : False := by
  have D := O.duo
  obtain ⟨j₁, j₂, j₃, C⟩ := SevenLastHomeOutCalled.trio_ex D.symm n8
  obtain ⟨u₁, E₁, u₂, E₂, u₃, E₃, hu⟩ := E
  have hu : u₃ ≤ u := hu
  obtain ⟨v₁, v1, v2, L₁, -, -⟩ := SevenLooseCut.next_look D E₁ l
  obtain ⟨v₂, v3, v4, L₂, -, -⟩ := SevenLooseCut.next_look D E₂ q
  obtain ⟨v₃, v5, v6, L₃, -, -⟩ := SevenLooseCut.next_look D E₃ l'
  have τu : τ ≤ u := by omega
  have no : ∀ σ, τ ≤ σ → σ ≤ u → ¬ Down r α c H σ q := fun σ h1 h2 k => h.1.ne' ((S.same τ sτ τu q hq.1).2 ((S.same σ (by omega) h2 q hq.1).1 k))
  have oth' : ∀ σ, τ ≤ σ → σ ≤ u → ∀ f, Fo r α c f → f ≠ q → Down r α c H σ f := fun σ h1 h2 f hf fq => (S.same σ (by omega) h2 f hf).2 ((S.same τ sτ τu f hf).1 (oth f hf fq))
  have mid : ∀ σ, τ ≤ σ → σ ≤ u → rowOf w.1.col H q < (plc r α c σ q).2 ∧ (plc r α c σ q).2 < H := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ => h
    | succ σ hσ ih =>
      intro h2
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨lt_of_le_of_ne ((S.side (σ + 1) (by omega) h2).1.foll q hq).1.1 fun k => no (σ + 1) (by omega) h2 k.symm, ?_⟩
      have k := ((S.side σ (by omega) (by omega)).1.foll q hq).2.2.2 i2
      rcases D.one σ q with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show (plc r α c σ q).2 + γ * ((tgt r α c σ q).2 - (plc r α c σ q).2) < H
        rcases g0.eq_or_lt with rfl | g0
        · linarith
        · nlinarith [mul_lt_mul_of_pos_left k g0, mul_le_mul_of_nonneg_left i2.le (sub_nonneg.2 g1)]
      · rw [e1]; exact i2
  have turn : ∀ σ, τ ≤ σ → σ < u → r.Looks σ l → plc r α c σ l = point r α c b H q → tgt r α c (σ + 1) l = point r α c b H q := fun σ h1 h2 hl hp =>
    (((S.side σ (by omega) h2.le).1.lead_look O (by omega) A (S.side σ (by omega) h2.le).2.lead.1.1.1 C (S.air σ (by omega) h2.le) hl).1 (S.good σ (by omega) h2 b l (D.lead σ) hl)).stay D
      (S.team D (by omega) h2.le) hq (no σ h1 h2.le) hp
  have at₁ : ∀ σ, v₁ + 1 ≤ σ → σ ≤ u → plc r α c σ l = point r α c b H q ∧ tgt r α c σ l = point r α c b H q := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base =>
      intro h2
      have k := (S.side v₁ (by omega) (by omega)).1.at_point D A (S.team D (by omega) (by omega)) C (S.air v₁ (by omega) (by omega)) (S.good v₁ (by omega) (by omega) b l (D.lead v₁) L₁) hq (mid v₁ v1 (by omega))
      exact ⟨by rw [(D.look L₁).2.1]; exact k, turn v₁ v1 (by omega) L₁ k⟩
    | succ σ hσ ih =>
      intro h2
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one σ l with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2, i1, i2, mix_self]; exact ⟨rfl, rfl⟩
      · exact ⟨by rw [e1]; exact i1, turn σ (by omega) (by omega) hl i1⟩
  have ask : ∀ σ, v₁ + 1 ≤ σ → σ < u → r.Looks σ q → (tgt r α c (σ + 1) q).2 ≤ (plc r α c (σ + 1) q).2 := fun σ h1 h2 hl => by
    rw [(D.look hl).2.1]
    rcases (S.side σ (by omega) h2.le).1.foll_look O (by omega) A (S.team D (by omega) h2.le) C (S.air σ (by omega) h2.le) hq hl with k | ⟨-, -, k⟩ | ⟨-, -, k⟩
    · exact k.le
    · exact k
    · have k := k b l (D.lead σ)
      have p1 := (pt_facts (H := H) D hq.1 hq.2).1
      rw [← (at₁ σ h1 h2.le).1, k, offs_base D.b0] at p1
      exact absurd p1 (lt_irrefl _)
  have down : ∀ σ, v₂ + 1 ≤ σ → σ ≤ u → (tgt r α c σ q).2 ≤ (plc r α c σ q).2 := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun h2 => ask v₂ (by omega) (by omega) L₂
    | succ σ hσ ih =>
      intro h2
      have i1 := ih (by omega)
      rcases D.one σ q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2]; exact mix_ge g0 g1 i1 le_rfl
      · exact ask σ (by omega) (by omega) hl
  -- the look of the other leader
  have s3 : s ≤ v₃ := by omega
  have u3 : v₃ ≤ u := by omega
  have tm := S.team D s3 u3
  obtain ⟨a1, a2⟩ := at₁ v₃ (by omega) u3
  have S₃ := (S.side v₃ s3 u3).1
  have m₃ := mid v₃ (by omega) u3
  obtain ⟨a, ha, -, X, hI | hF⟩ := S.good v₃ s3 (by omega) b' l' (D.lead' v₃) L₃
  · obtain ⟨V, W⟩ := SevenSeenService.serve_of tm (D.lead' v₃) hI
    obtain rfl := S₃.serve_level D tm C V
    have ff := (D.inner v₃ hq.1).foll
    have oq : Own b (plc r α c v₃ q).1 := by rw [D.column v₃ hq.1]; exact hq.2
    obtain ⟨V', W'⟩ := obey V W (D.lead v₃) ff oq (fun _ _ hp => (SevenLooseHalt.ne_of tm ff hp).symm) (a1.trans (pt_eq D hq.1 rfl).symm) rfl m₃.2.le (S₃.foll q hq).2.1.1 (down v₃ (by omega) u3)
    have eq : Function.update (plc r α c v₃) q ((plc r α c v₃ q).1, (tgt r α c v₃ q).2) = tgt r α c v₃ := by
      funext j
      by_cases jq : j = q
      · subst jq; rw [Function.update_self]; exact Prod.ext (aim_col D hq.1).symm rfl
      rw [Function.update_of_ne jq]
      by_cases jl : j = l
      · rw [jl, a1, a2]
      by_cases jl' : j = l'
      · rw [jl']; exact (D.look L₃).1.symm
      have fj := foll_of D jl jl'
      have dj := oth' v₃ (by omega) u3 j fj jq
      refine Prod.ext (aim_col D fj).symm ?_
      rcases half_or D fj with k | k
      · exact dj.trans ((S₃.foll j k).2.2.1 dj).symm
      · exact dj.trans (((S.side v₃ s3 u3).2.foll j k).2.2.1 dj).symm
    rw [eq] at V' W'
    exact O.opn v₃ (by omega) (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay v₃).framed, fun β p hp => tm.lead_near hp, X, .inl ⟨V', W'⟩, SevenSeenService.serve_notLow tm V'⟩))
  · obtain rfl := (S.air v₃ s3 u3).level b' l' a X (D.lead' v₃) hF
    rcases final_place D tm (D.lead' v₃) (D.lead v₃) ha hF (S₃.lead.1.high D) with k | ⟨f, hf, -, k⟩ | k
    · rw [a1] at k; exact absurd k (pt_facts D hq.1 hq.2).2.1.ne
    · exact A.2 f hf (k (lead_ne D))
    · exact no v₃ (by omega) u3 (k q hq.1)

/-- **28 epochs with good looks only, in which nobody lands, while somebody is off its row**: impossible before the start is over. -/
theorem Span.ends (S : Span r α c b b' l l' i g H s u) (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hf : Fo r α c f) (nf : ¬ Down r α c H s f) (E : r.EpochsBetween 28 s u) : False := by
  have D := O.duo
  have A' := SevenLastHomeOutHalf.apart_symm A
  obtain ⟨j₁, j₂, j₃, C⟩ := SevenLastHomeOutCalled.trio_ex D.symm n8
  obtain ⟨k₁, k₂, k₃, C'⟩ := SevenLastHomeOutCalled.trio_ex D n8
  obtain ⟨v, E₁, E₂⟩ := epochs_add 25 (b := 3) E
  have sv := epochs_le E₁
  have vu := epochs_le E₂
  have late : ∀ {τ q}, s ≤ τ → τ ≤ v → Fo r α c q → rowOf w.1.col H q < (plc r α c τ q).2 ∧ (plc r α c τ q).2 < H → (∀ f, Fo r α c f → f ≠ q → Down r α c H τ f) → False := fun {τ q} h1 h2 hq h3 h4 => by
    rcases half_or D hq with h | h
    · exact S.late O uT n8 A h1 h h3 h4 (epochs_earlier h2 E₂)
    · exact S.symm.late O.symm uT n8 A' h1 h h3 h4 (epochs_earlier h2 E₂)
  have nofin : ∀ τ, s ≤ τ → τ ≤ v → ∀ β p, Leads (plc r α c τ) β p → ¬ SevenSeenService.SeesFinal r α c τ p := by
    rintro τ h1 h2 β p hp ⟨a, ha, X, hF⟩
    have tm := S.team D h1 (h2.trans vu)
    obtain rfl := (S.air τ h1 (h2.trans vu)).level β p a X hp hF
    have no : ¬ Down r α c X τ f := fun k => nf ((S.same τ h1 (h2.trans vu) f hf).1 k)
    have ge : rowOf w.1.col X f ≤ (plc r α c τ f).2 := by
      rcases half_or D hf with h | h
      exacts [((S.side τ h1 (h2.trans vu)).1.foll f h).1.1, ((S.side τ h1 (h2.trans vu)).2.foll f h).1.1]
    refine late h1 h2 hf ⟨lt_of_le_of_ne ge (Ne.symm no), ?_⟩ fun j hj jf => by_contra fun k => jf (off_one D A tm hp hF hj k hf no)
    linarith [(abs_le.1 (near_final D hp hF hf)).2, rowOf_le w.1.col X f]
  have B : SevenSeenService.Busy r α c e b b' l l' s v := by
    refine ⟨D, by omega, fun t h1 h2 β p hp => ?_, fun t h1 h2 => ⟨O.no_wait (by omega), (S.air t h1 (h2.trans vu)).home⟩, fun t h1 h2 β p hp hl => ?_, fun t h1 h2 q => ?_⟩
    · obtain ⟨k1, k2⟩ := S.side t h1 (h2.trans vu)
      obtain ⟨m1, m2⟩ := S.aim t h1 (h2.trans vu)
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have o := SevenLastHomeOld.not_out D.b0 k1.lead.1.1.1
        exact ⟨⟨SevenSeenOver.inside_abs D.b0 hp.2 o, aim_near D m1⟩, o⟩
      · have o := SevenLastHomeOld.not_out D.b0' k2.lead.1.1.1
        exact ⟨⟨SevenSeenOver.inside_abs D.b0' hp.2 o, aim_near D.symm m2⟩, o⟩
    · have no := nofin t h1 h2.le β p hp
      obtain ⟨a, ha, -, X, hI | hF⟩ := S.good t h1 (by omega) β p hp hl
      · exact ⟨⟨a, X, hI⟩, no⟩
      · exact absurd ⟨a, ha, X, hF⟩ no
    · rintro ⟨fq, ⟨hl, ne⟩, home⟩
      have tm := S.team D h1 (h2.le.trans vu)
      have hq : Fo r α c q := D.inner 0 (SevenLooseHalt.inner_of tm fq)
      have move : (tgt r α c (t + 1) q).2 ≠ (plc r α c t q).2 := fun k => ne (Prod.ext (by rw [aim_col D hq, (D.look hl).2.1]) k)
      have off : ∀ {b l}, b ≠ 0 → Leads (plc r α c t) b l → offs b (point r α c b H q).1 < 0 → plc r α c t l ≠ point r α c b H q := fun {b l} b0 hp p1 k => by
        rw [← k, home b l hp, offs_base b0] at p1; exact lt_irrefl _ p1
      rcases half_or D hq with h | h
      · rcases (S.side t h1 (h2.le.trans vu)).1.foll_look O (by omega) A tm C (S.air t h1 (h2.le.trans vu)) h hl with k | ⟨k, -⟩ | ⟨⟨k, -⟩, k', -⟩
        · exact move k
        · exact off D.b0 (D.lead t) (pt_facts D h.1 h.2).1 k
        · exact late h1 h2.le hq k k'
      · rcases (S.side t h1 (h2.le.trans vu)).2.foll_look O.symm (by omega) A' tm C' (S.air t h1 (h2.le.trans vu)) h hl with k | ⟨k, -⟩ | ⟨⟨k, -⟩, k', -⟩
        · exact move k
        · exact off D.b0' (D.lead' t) (pt_facts D.symm h.1 h.2).1 k
        · exact late h1 h2.le hq k k'
  obtain ⟨t, h1, h2⟩ := B.clean le_rfl E₁
  exact O.opn t (by omega) (.inl h2)

/-! ## 6. The number falls -/

/-- The followers that are off their rows. -/
def free (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Finset (Fin w.1.n) := Finset.univ.filter fun f => Fo r α c f ∧ ¬ Down r α c H t f

theorem mem_free : f ∈ free r α c H t ↔ Fo r α c f ∧ ¬ Down r α c H t f := by unfold free; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- **The number of the state**: `4 + ρ` for each follower off its row, `ρ` the least move, and the numbers of the two leaders. -/
def load (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : ℝ :=
  (4 + δ / α) * (free r α c H t).card + val r α c b H t (tgt r α c t l) + val r α c b' H t (tgt r α c t l')

/-- Both targets of the leaders are not outside. -/
def Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop := offs b (tgt r α c t l).1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0

theorem Side.aimed (S : Side r α c b l H t) (h : offs b (tgt r α c t l).1 ≤ 0) : Nook r α c b H (tgt r α c t l) := S.lead.2.resolve_right fun k => absurd k.1 (not_lt.2 h)

theorem val_congr (h : ∀ f, Fo r α c f → (Down r α c H s f ↔ Down r α c H t f)) (x : ℝ × ℝ) : val r α c b H s x = val r α c b H t x := by
  have k : ∀ P : Fin w.1.n → Prop, (∃ f, (Half r α c b f ∧ ¬ Down r α c H s f) ∧ P f) ↔ ∃ f, (Half r α c b f ∧ ¬ Down r α c H t f) ∧ P f := fun P =>
    exists_congr fun f => and_congr_left fun _ => and_congr_right fun hf => not_congr (h f hf.1)
  unfold val; simp only [k]

theorem Woven.load_nonneg (S : Woven r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') (K : Kept r α c b b' l l' t) : 0 ≤ load r α c b b' l l' H t := by
  have h1 := (val_mem (t := t) D (S.side.aimed K.1)).1
  have h2 := (val_mem (t := t) D.symm (S.side'.aimed K.2)).1
  have h3 : 0 ≤ (4 + δ / α) * ((free r α c H t).card : ℝ) := mul_nonneg (by linarith [D.step_pos]) (Nat.cast_nonneg _)
  unfold load; linarith

theorem Woven.load_le (S : Woven r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') (K : Kept r α c b b' l l' t) : load r α c b b' l l' H t ≤ (4 + δ / α) * w.1.n + 10 / 3 := by
  have h1 := (val_mem (t := t) D (S.side.aimed K.1)).2
  have h2 := (val_mem (t := t) D.symm (S.side'.aimed K.2)).2
  have h3 : ((free r α c H t).card : ℝ) ≤ w.1.n := by
    have := Finset.card_le_univ (free r α c H t)
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 + δ / α by linarith [D.step_pos])
  unfold load; linarith

/-- **One event and the target of one leader**: its number does not rise, and it falls by a least move if the leader has a bad look. -/
theorem Side.val_next (S : Side r α c b l H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b j₁ j₂ j₃)
    (R : Air r α c H i g t) (S' : Side r α c b l H (t + 1)) (k' : offs b (tgt r α c (t + 1) l).1 ≤ 0) :
    val r α c b H t (tgt r α c (t + 1) l) ≤ val r α c b H t (tgt r α c t l) ∧
      (r.Looks t l → ¬ Snd w.1.col (plc r α c t) l → val r α c b H t (tgt r α c (t + 1) l) ≤ val r α c b H t (tgt r α c t l) - δ / α) := by
  have D := O.duo
  have key : r.Looks t l → (Snd w.1.col (plc r α c t) l → val r α c b H t (tgt r α c (t + 1) l) ≤ val r α c b H t (tgt r α c t l)) ∧
      (¬ Snd w.1.col (plc r α c t) l → val r α c b H t (tgt r α c (t + 1) l) ≤ val r α c b H t (tgt r α c t l) - δ / α) := fun hl => by
    obtain ⟨good, bad⟩ := S.lead_look O ht A z' C R hl
    rw [(D.look hl).1]
    refine ⟨fun hS => (good hS).val_le D S.lead.1, fun hS => ?_⟩
    obtain ⟨⟨-, m⟩, h | h⟩ := bad hS
    · rw [h] at k'; norm_num at k'
    · exact val_bad D S.lead.1 (S'.aimed k') D.step_pos h m
  refine ⟨?_, fun hl => (key hl).2⟩
  rcases D.one t l with ⟨-, -, -, -, e2⟩ | ⟨hl, -⟩
  · rw [e2]
  · by_cases hS : Snd w.1.col (plc r α c t) l
    · exact (key hl).1 hS
    · linarith [(key hl).2 hS, D.step_pos]

/-- **One event**: the number does not rise; it falls by at least a least move if a leader has a bad look or a follower lands on its row. -/
theorem Woven.load_next (S : Woven r α c b b' l l' i g H t) (S' : Woven r α c b b' l l' i g H (t + 1)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (P : Twain r α c b i g)
    (K : Kept r α c b b' l l' t) (K' : Kept r α c b b' l l' (t + 1)) :
    load r α c b b' l l' H (t + 1) ≤ load r α c b b' l l' H t ∧
      ((∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ Snd w.1.col (plc r α c t) p) ∨ (∃ f, Fo r α c f ∧ ¬ (Down r α c H (t + 1) f ↔ Down r α c H t f)) →
        load r α c b b' l l' H (t + 1) ≤ load r α c b b' l l' H t - δ / α) := by
  have D := O.duo
  have ρ0 := D.step_pos
  have R := S.air D A P
  obtain ⟨j₁, j₂, j₃, C⟩ := SevenLastHomeOutCalled.trio_ex D n8
  obtain ⟨k₁, k₂, k₃, C'⟩ := SevenLastHomeOutCalled.trio_ex D.symm n8
  have keep : ∀ f, Fo r α c f → Down r α c H t f → Down r α c H (t + 1) f := fun f hf h => by
    have h2 : (tgt r α c t f).2 = rowOf w.1.col H f := by
      rcases half_or D hf with k | k
      exacts [(S.side.foll f k).2.2.1 h, (S.side'.foll f k).2.2.1 h]
    unfold Down at h ⊢
    rcases D.one t f with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1]
      show (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2) = _
      rw [h, h2]; ring
    · rw [e1]; exact h
  have sub : free r α c H (t + 1) ⊆ free r α c H t := fun f hf => by
    rw [mem_free] at hf ⊢; exact ⟨hf.1, fun k => hf.2 (keep f hf.1 k)⟩
  by_cases ch : ∃ f, Fo r α c f ∧ ¬ (Down r α c H (t + 1) f ↔ Down r α c H t f)
  · obtain ⟨f, hf, k⟩ := ch
    have d1 : Down r α c H (t + 1) f := by_contra fun h => k ⟨fun h' => absurd h' h, fun h' => absurd (keep f hf h') h⟩
    have d0 : ¬ Down r α c H t f := fun h => k ⟨fun _ => h, fun _ => d1⟩
    have lt : (free r α c H (t + 1)).card < (free r α c H t).card := Finset.card_lt_card ⟨sub, fun h => (mem_free.1 (h (mem_free.2 ⟨hf, d0⟩))).2 d1⟩
    have lt' : ((free r α c H (t + 1)).card : ℝ) + 1 ≤ (free r α c H t).card := by exact_mod_cast lt
    have h0 := mul_le_mul_of_nonneg_left lt' (show 0 ≤ 4 + δ / α by linarith)
    have h1 := (val_mem (t := t + 1) D (S'.side.aimed K'.1)).2
    have h2 := (val_mem (t := t + 1) D.symm (S'.side'.aimed K'.2)).2
    have h3 := (val_mem (t := t) D (S.side.aimed K.1)).1
    have h4 := (val_mem (t := t) D.symm (S.side'.aimed K.2)).1
    have : load r α c b b' l l' H (t + 1) ≤ load r α c b b' l l' H t - δ / α := by unfold load; linarith
    exact ⟨by linarith, fun _ => this⟩
  have eq : ∀ f, Fo r α c f → (Down r α c H (t + 1) f ↔ Down r α c H t f) := fun f hf => by_contra fun k => ch ⟨f, hf, k⟩
  have ef : free r α c H (t + 1) = free r α c H t := by
    ext f; rw [mem_free, mem_free]; exact and_congr_right fun hf => not_congr (eq f hf)
  obtain ⟨a1, a2⟩ := S.side.val_next O ht A S.side'.lead.1.1.1 C' R S'.side K'.1
  obtain ⟨a3, a4⟩ := S.side'.val_next O.symm ht (SevenLastHomeOutHalf.apart_symm A) S.side.lead.1.1.1 C R S'.side' K'.2
  unfold load
  rw [ef, val_congr eq, val_congr eq]
  refine ⟨by linarith, fun h => ?_⟩
  rcases h with ⟨β, p, hp, hl, hS⟩ | h
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [a2 hl hS]
    · linarith [a4 hl hS]
  · exact absurd h ch

/-! ## 7. The state ends in time -/

/-- The state lasts as long as `goneEpochs` are left. -/
theorem Woven.lasts (S : Woven r α c b b' l l' i g H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (hE : r.EpochsBetween (goneEpochs J N) u T) :
    ∀ t, s ≤ t → t ≤ u → Woven r α c b b' l l' i g H t := by
  have uT := epochs_le hE
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih =>
    intro hu
    rcases (ih (by omega)).next O (by omega) n8 A P with h | G | G
    · exact h
    · exact (gone_ends O hB hN hJ P.two.foll.2 G (epochs_earlier hu hE)).elim
    · exact (gone_ends O.symm hB.symm hN hJ P.two.foll.2 G (epochs_earlier hu hE)).elim

/-- **No leader is sent outside** while `1 + goneEpochs` epochs are left. -/
theorem Woven.kept (S : Woven r α c b b' l l' i g H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : Kept r α c b b' l l' s := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have all := S.lasts n8 O hB hN hJ A P hE
  constructor
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l
    rw [← v3]; exact (all v v1 (by omega)).side.lead.1.1.1
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
    rw [← v3]; exact (all v v1 (by omega)).side'.lead.1.1.1

/-- All followers on their rows: the state is `Rowed`. -/
theorem Woven.rowed (S : Woven r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') (h : ∀ f, Fo r α c f → Down r α c H t f) : SevenLastHomeOutPithSplice.Rowed r α c b b' l l' H t := by
  refine ⟨fun f hf => ⟨h f hf, ?_⟩, S.side.lead, S.side'.lead⟩
  rcases half_or D hf with k | k
  exacts [(S.side.foll f k).2.2.1 (h f hf), (S.side'.foll f k).2.2.1 (h f hf)]

/-- The epochs of `woven_ends`; `S` is `SevenStartEnds.size`, `ρ` the least move, `n` the number of robots. -/
def wovenEpochs (J N S n : ℕ) (ρ : ℝ) : ℕ := ⌈((4 + ρ) * n + 10 / 3) / ρ⌉₊ * 28 + (28 + rowedEpochs J N S ρ)

/-- **28 epochs**: the number has fallen by a least move. -/
theorem Woven.chunk (S : Woven r α c b b' l l' i g H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (E : r.EpochsBetween 28 s u) (hE : r.EpochsBetween (rowedEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) u T) :
    ∃ v ≤ u, Woven r α c b b' l l' i g H v ∧ Kept r α c b b' l l' v ∧ load r α c b b' l l' H v ≤ load r α c b b' l l' H s - δ / α := by
  have D := O.duo
  have uT := epochs_le hE
  have su := epochs_le E
  obtain ⟨j₁, j₂, j₃, C⟩ := SevenLastHomeOutCalled.trio_ex D n8
  have P' : Two r α c b' j₁ j₂ := ⟨⟨C.foll.1, C.foll.2.1⟩, ⟨C.own.1, C.own.2.1⟩, C.ne.1⟩
  have hE₁ : r.EpochsBetween (1 + goneEpochs J N) u T := epochs_fewer hE (by unfold rowedEpochs; omega)
  have all := S.lasts n8 O hB hN hJ A P (epochs_fewer hE₁ (by omega))
  have kept : ∀ t, s ≤ t → t ≤ u → Kept r α c b b' l l' t := fun t h1 h2 => (all t h1 h2).kept n8 O hB hN hJ A P (epochs_earlier h2 hE₁)
  have some : ∃ f, Fo r α c f ∧ ¬ Down r α c H s f := by
    by_contra k
    push Not at k
    exact rowed_ends n8 O hB hN hJ A P P' (S.rowed D k) (epochs_earlier su hE)
  have fall : ∀ t, s ≤ t → t ≤ u → load r α c b b' l l' H t ≤ load r α c b b' l l' H s := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih => exact fun h2 => ((all t ht (by omega)).load_next (all (t + 1) (by omega) h2) O (by omega) n8 A P (kept t ht (by omega)) (kept (t + 1) (by omega) h2)).1.trans (ih (by omega))
  by_cases ev : ∃ t, s ≤ t ∧ t < u ∧ ((∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ Snd w.1.col (plc r α c t) p) ∨ ∃ f, Fo r α c f ∧ ¬ (Down r α c H (t + 1) f ↔ Down r α c H t f))
  · obtain ⟨t, h1, h2, h⟩ := ev
    refine ⟨t + 1, h2, all (t + 1) (by omega) h2, kept (t + 1) (by omega) h2, ?_⟩
    linarith [((all t h1 h2.le).load_next (all (t + 1) (by omega) h2) O (by omega) n8 A P (kept t h1 h2.le) (kept (t + 1) (by omega) h2)).2 h, fall t h1 h2.le]
  exfalso
  obtain ⟨f, hf, nf⟩ := some
  refine Span.ends (i := i) (g := g) (H := H) ⟨fun t h1 h2 => ⟨(all t h1 h2).side, (all t h1 h2).side'⟩, kept, fun t h1 h2 => (all t h1 h2).air D A P,
    fun t h1 h2 β p hp hl => by_contra fun h => ev ⟨t, h1, h2, .inl ⟨β, p, hp, hl, h⟩⟩, ?_⟩ O uT n8 A hf nf E
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ _ _ => Iff.rfl
  | succ t ht ih =>
    intro h2 j hj
    exact (by_contra fun h => ev ⟨t, ht, h2, .inr ⟨j, hj, h⟩⟩ : Down r α c H (t + 1) j ↔ Down r α c H t j).trans (ih (by omega) j hj)

/-- **`Woven` ends in time**: before the start is over, the number cannot fall for ever.  So the followers of both halves that are off their rows, and the returns of the leaders to them, are used up. -/
theorem woven_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (S : Woven r α c b b' l l' i g H s)
    (hE : r.EpochsBetween (wovenEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : False := by
  have D := O.duo
  have ρ0 := D.step_pos
  have count : ∀ (m s : ℕ), Woven r α c b b' l l' i g H s → load r α c b b' l l' H s ≤ m * (δ / α) →
      r.EpochsBetween (m * 28 + (28 + rowedEpochs J N (SevenStartEnds.size δ w.1) (δ / α))) s T → False := by
    intro m
    induction m with
    | zero =>
      intro s S h E
      obtain ⟨u, E1, E2⟩ := epochs_add 28 (by simpa using E)
      obtain ⟨v, -, S', K, h2⟩ := S.chunk n8 O hB hN hJ A P E1 E2
      have := S'.load_nonneg D K
      push_cast at h; linarith
    | succ m ih =>
      intro s S h E
      obtain ⟨u, E1, E2⟩ := epochs_add 28 (b := m * 28 + (28 + rowedEpochs J N (SevenStartEnds.size δ w.1) (δ / α))) (by convert E using 1; ring)
      have E3 : r.EpochsBetween (rowedEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) u T := epochs_fewer E2 (by omega)
      obtain ⟨v, vu, S', -, h2⟩ := S.chunk n8 O hB hN hJ A P E1 E3
      push_cast at h
      exact ih v S' (by linarith) (epochs_earlier vu E2)
  unfold wovenEpochs at hE
  refine count _ s S ((S.load_le D (S.kept n8 O hB hN hJ A P (epochs_fewer hE (by unfold rowedEpochs; omega)))).trans ?_) hE
  exact (div_le_iff₀ ρ0).1 (Nat.le_ceil (((4 + δ / α) * w.1.n + 10 / 3) / (δ / α)))

/-! ## 8. The condition on one state -/

/-- The end is not a signal point, so a leader there is at the signal point for nobody. -/
theorem end_free (D : Duo r α c e b b' l l') (hq : Half r α c b q) : ((b, H) : ℝ × ℝ) ≠ point r α c b H q := end_not_pt D hq.1 hq.2

/-- **Both leaders at rest at their ends, all places as a service on `H` has them**: `Woven`, if `i`, `g` are on their rows; every old target is that of a follower on `H`, not above `H` and not under its own row; and in the half of `l'` two followers are on their rows, or there is no old target. -/
theorem ends_woven (D : Duo r α c e b b' l l') (P : Twain r α c b i g) (low : Down r α c H t i ∧ Down r α c H t g) (ends : (plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) ∧ plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H))
    (fits : Serve w.1.col (plc r α c t) (plc r α c t) H)
    (old : ∀ q, Fo r α c q → tgt r α c t q ≠ plc r α c t q → (plc r α c t q).2 = H ∧ rowOf w.1.col H q ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ H)
    (far : (∃ f k, Two r α c b' f k ∧ Down r α c H t f ∧ Down r α c H t k) ∨ ∀ q, Half r α c b' q → tgt r α c t q = plc r α c t q) : Woven r α c b b' l l' i g H t := by
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := ends
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [e1]; exact (offs_base D.b0).le) (by rw [e3]; exact (offs_base D.b0').le)
  have pl : ∀ {q}, Fo r α c q → (plc r α c t q).2 = H ∨ Down r α c H t q := fun {q} hq => by
    rcases half_or D hq with h | h
    · rcases (half_read D tm fits).2 q h.1 h.2 with k | k | ⟨-, k⟩
      · exact .inl k
      · exact .inr k
      · exact absurd (e1.symm.trans (k.trans (pt_eq D h.1 rfl))) (end_free D h)
    · rcases (half_read D.symm tm fits).2 q h.1 h.2 with k | k | ⟨-, k⟩
      · exact .inl k
      · exact .inr k
      · exact absurd (e3.symm.trans (k.trans (pt_eq D.symm h.1 rfl))) (end_free D.symm h)
  have foll : ∀ q, Fo r α c q → (rowOf w.1.col H q ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H) ∧ (rowOf w.1.col H q ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ H) ∧
      ((plc r α c t q).2 = rowOf w.1.col H q → (tgt r α c t q).2 = rowOf w.1.col H q) ∧ ((plc r α c t q).2 < H → (tgt r α c t q).2 < H) := fun q hq => by
    have gp := rowOf_le w.1.col H q
    have rg : rowOf w.1.col H q ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H := by
      rcases pl hq with k | k
      · rw [k]; exact ⟨by linarith, le_rfl⟩
      · unfold Down at k; rw [k]; exact ⟨le_rfl, by linarith⟩
    by_cases o : tgt r α c t q = plc r α c t q
    · rw [o]; exact ⟨rg, rg, id, id⟩
    · obtain ⟨o1, o2⟩ := old q hq o
      exact ⟨rg, o2, fun k => by linarith, fun k => absurd o1 k.ne⟩
  refine ⟨low, ⟨by rw [e1, e2]; exact ⟨nook_end D, .inl (nook_end D)⟩, fun q hq => foll q hq.1, .inl ⟨i, g, P.two, low⟩⟩, by rw [e3, e4]; exact ⟨nook_end D.symm, .inl (nook_end D.symm)⟩, fun q hq => foll q hq.1, ?_⟩
  rcases far with far | far
  · exact .inl far
  have calm : ∀ q, Half r α c b' q → Calm r α c H t q := fun q hq => by
    unfold Calm At; rw [far q hq]; exact (pl hq.1).imp (fun k => ⟨k, k⟩) fun k => ⟨k, k⟩
  exact .inr ⟨fun q _ hq _ _ => .inl (calm q hq), fun q hq no => absurd (calm q hq) no, fun q hq _ k => absurd (e3.symm.trans k) (end_free D.symm hq)⟩

/-- **A `Rigged` state is `Woven`.** -/
theorem rigged_woven (S : Rigged r α c b b' l l' i g z H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : Woven r α c b b' l l' i g H t := by
  refine ends_woven D S.mates ⟨S.rest.1.1, S.rest.2.1⟩ S.ends S.fits.1 (fun q hq h => ?_) ?_
  · obtain ⟨-, h1, h2, h3⟩ := S.old q hq h
    exact ⟨h1, by linarith, h3.le⟩
  · obtain ⟨j₁, j₂, j₃, ⟨f1, f2, f3⟩, ⟨o1, o2, o3⟩, ⟨n1, n2, n3⟩, -⟩ := SevenLastHomeOutCalled.trio_ex D n8
    left
    by_cases h1 : j₁ = z
    · exact ⟨j₂, j₃, ⟨⟨f2, f3⟩, ⟨o2, o3⟩, n3.symm⟩, S.far j₂ f2 o2 fun k => n1 (h1.trans k.symm), S.far j₃ f3 o3 fun k => n2 (k.trans h1.symm)⟩
    by_cases h2 : j₂ = z
    · exact ⟨j₁, j₃, ⟨⟨f1, f3⟩, ⟨o1, o3⟩, n2.symm⟩, S.far j₁ f1 o1 h1, S.far j₃ f3 o3 fun k => n3 (k.trans h2.symm)⟩
    · exact ⟨j₁, j₂, ⟨⟨f1, f2⟩, ⟨o1, o2⟩, n1⟩, S.far j₁ f1 o1 h1, S.far j₂ f2 o2 h2⟩

/-- **Not `Rigged`**, for either order of the leaders: a follower `q` of the half of `l'` that is not the farthest is off its row, `l` is at the height `H`, and some follower of the half of `l` has an old target.  So `Woven` takes out states that `Rigged` leaves (item (1)). -/
theorem not_rigged_off (D : Duo r α c e b b' l l') (hl : (plc r α c t l).2 = H) (hq : Half r α c b' q) (no : ¬ Down r α c H t q) (hf : Half r α c b' f) (lt : |(plc r α c 0 q).1 - b'| < |(plc r α c 0 f).1 - b'|)
    (hj : Half r α c b j) (nj : tgt r α c t j ≠ plc r α c t j) (i g z : Fin w.1.n) (y : ℝ) : ¬ Rigged r α c b b' l l' i g z y t ∧ ¬ Rigged r α c b' b l' l i g z y t := by
  refine ⟨fun K => ?_, fun K => half_not D hj ⟨hj.1, (K.old j hj.1 nj).1⟩⟩
  have hy : H = y := by rw [← hl, K.ends.1.1]
  subst hy
  refine no (K.far q hq.1 hq.2 fun k => ?_)
  subst k
  exact absurd lt (not_lt.2 (K.last.top f hf.1 hf.2))

/-- **Not `Rigged`** either: some old target is at most `1/4` over the own row of its follower (item (2)). -/
theorem not_rigged_low (hj : Fo r α c j) (nj : tgt r α c t j ≠ plc r α c t j) (hl : (plc r α c t l).2 = H ∧ (plc r α c t l').2 = H) (lj : (tgt r α c t j).2 ≤ rowOf w.1.col H j + 1 / 4) (i g z : Fin w.1.n) (y : ℝ) :
    ¬ Rigged r α c b b' l l' i g z y t ∧ ¬ Rigged r α c b' b l' l i g z y t := by
  refine ⟨fun K => ?_, fun K => ?_⟩
  · have hy : H = y := by rw [← hl.1, K.ends.1.1]
    subst hy; linarith [(K.old j hj nj).2.2.1]
  · have hy : H = y := by rw [← hl.2, K.ends.1.1]
    subst hy; linarith [(K.old j hj nj).2.2.1]

/-- **`l'` reads a service from its end, and `l` rests at its end**: `Woven`, under the conditions of `ends_woven`. -/
theorem serves_woven (D : Duo r α c e b b' l l') (R : Serves r α c b' l' H t) (hz : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (P : Twain r α c b i g) (low : Down r α c H t i ∧ Down r α c H t g)
    (old : ∀ q, Fo r α c q → tgt r α c t q ≠ plc r α c t q → (plc r α c t q).2 = H ∧ rowOf w.1.col H q ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ H)
    (far : (∃ f k, Two r α c b' f k ∧ Down r α c H t f ∧ Down r α c H t k) ∨ ∀ q, Half r α c b' q → tgt r α c t q = plc r α c t q) : Woven r α c b b' l l' i g H t := by
  obtain ⟨⟨hl, hS⟩, e3, nf⟩ := R
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [hz.1]; exact (offs_base D.b0).le) (by rw [e3]; exact (offs_base D.b0').le)
  refine ends_woven D P low ⟨hz, e3, (D.look hl).1.trans e3⟩ ?_ old far
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) (by rw [e3])).1
    rw [e3] at top
    have top : H = X := top
    subst top
    exact (SevenSeenService.serve_of tm (D.lead' t) hI).1
  · exact absurd ⟨a, ha, X, hF⟩ nf

/-! ## 9. The residual -/

/-- **`Weave` without the `Woven` states**, for either order of the leaders, any height and any two followers of different colours: a condition on the state at `t`. -/
structure Weft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  weave : Weave r α c b b' l l' H t T
  clear : Apart r α c l l' → ∀ y i g, (Twain r α c b i g → ¬ Woven r α c b b' l l' i g y t) ∧ (Twain r α c b' i g → ¬ Woven r α c b' b l' l i g y t)

/-- **From `Weave`**: over in time, or `Weft` at the same time. -/
theorem weave_weft (n8 : 8 ≤ w.1.n) (h : Weave r α c b b' l l' H t σ) (σT : σ ≤ T) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (wovenEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) t T) : Weft r α c b b' l l' H t T :=
  ⟨⟨⟨⟨pulp_later h.splice.cord.pulp σT, h.splice.cord.free⟩, h.splice.free⟩, h.clear⟩, fun A _ _ _ =>
    ⟨fun P S => woven_ends n8 O hB hN hJ A P S hE, fun P S => woven_ends n8 O.symm hB.symm hN hJ (SevenLastHomeOutHalf.apart_symm A) P S hE⟩⟩

/-- **What a `Weft` with two followers on their rows is**, the leaders `Apart`, `l'` with a service from its end, `l` at rest at its end: some old target is that of a follower that is not on `H`, or it is under the own row of its follower or above `H`; or some old target is in the half of `l'`, where no two followers are on their rows.
A follower off its row alone, however near to the base, is no longer a reason. -/
theorem Weft.why (h : Weft r α c b b' l l' H t T) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Serves r α c b' l' H t) (hz : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (P : Twain r α c b i g)
    (low : Down r α c H t i ∧ Down r α c H t g) :
    (∃ q, Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q ∧ ((plc r α c t q).2 ≠ H ∨ (tgt r α c t q).2 < rowOf w.1.col H q ∨ H < (tgt r α c t q).2)) ∨
    ((∃ q, Half r α c b' q ∧ tgt r α c t q ≠ plc r α c t q) ∧ ∀ f k, Two r α c b' f k → ¬ (Down r α c H t f ∧ Down r α c H t k)) := by
  by_contra no
  rw [not_or] at no
  refine (h.clear A H i g).1 P (serves_woven D R hz P low (fun q hq hne => ?_) ?_)
  · refine ⟨by_contra fun k => no.1 ⟨q, hq, hne, .inl k⟩, not_lt.1 fun k => no.1 ⟨q, hq, hne, .inr (.inl k)⟩, not_lt.1 fun k => no.1 ⟨q, hq, hne, .inr (.inr k)⟩⟩
  · by_contra k
    rw [not_or] at k
    obtain ⟨k1, k2⟩ := k
    push Not at k2
    exact no.2 ⟨k2, fun f k T d => k1 ⟨f, k, T, d⟩⟩

/-- **The same beside a pair `f`, `g`, `l` not inside**, if a second follower `i` of the half of `l` is on its row with another colour than `g`. -/
theorem Weft.why_pair (h : Weft r α c b b' l l' H t T) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1)
    (hi : Half r α c b i) (ri : Down r α c H t i) (hue : w.1.col i ≠ w.1.col g) :
    (∃ q, Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q ∧ ((plc r α c t q).2 ≠ H ∨ (tgt r α c t q).2 < rowOf w.1.col H q ∨ H < (tgt r α c t q).2)) ∨
    ((∃ q, Half r α c b' q ∧ tgt r α c t q ≠ plc r α c t q) ∧ ∀ f k, Two r α c b' f k → ¬ (Down r α c H t f ∧ Down r α c H t k)) := by
  obtain ⟨hz, R, -⟩ := h.weave.splice.cord.pulp.pith.core.pending O ht P h0 z0
  exact h.why O.duo A R hz ⟨⟨⟨hi.1, P.foll.2⟩, ⟨hi.2, P.own.2⟩, fun k => hue (by rw [k])⟩, hue⟩ ⟨ri, P.rest.2.1⟩

/-- `WeaveLeft` with `Weft` in place of `Weave`. -/
def WeftLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Weft r α c b b' l l' H τ T)

theorem WeftLeft.left (h : WeftLeft r α c b b' l l' H s T) : WeaveLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Weft.weave⟩

theorem weftLeft_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : WeaveLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (wovenEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : WeftLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (weave_weft n8 h3 σT O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutWeave` with `Weft` in place of `Weave`.** -/
structure OutWeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ WeftLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutWeft` is contained in `OutWeave`.** -/
theorem OutWeft.outWeave (h : OutWeft r α c b b' l l' X t T) : OutWeave r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outWeft_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutWeave r α c b b' l l' X t σ) (hE : r.EpochsBetween (wovenEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : OutWeft r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, weftLeft_of n8 O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutWeft`, or `InLess` as it is. -/
def HomeWeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutWeft r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeWeft` is contained in `HomeWeave`.** -/
theorem HomeWeft.homeWeave (h : HomeWeft r α c b b' l l' t T) : HomeWeave r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutWeft.outWeave id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeWeft` for one of the leaders.  Up to `T₄` as in `over_or_homeWeave`, then `wovenEpochs` epochs. -/
theorem over_or_homeWeft {T₁ T₂ T₃ T₄ T₅ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T₁)
    (hE₂ : r.EpochsBetween (1 + goneEpochs J N) T₁ T₂) (hE₃ : r.EpochsBetween (3 + goneEpochs J N) T₂ T₃) (hE₄ : r.EpochsBetween (4 + goneEpochs J N) T₃ T₄)
    (hE₅ : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) T₄ T₅) (hE₆ : r.EpochsBetween (wovenEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₅ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeWeft r α c b b' l l' t T ∨ HomeWeft r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeWeave D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₃ hE₄ hE₅ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₆), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outWeft_of n8 O hB hN hJ h hE₆) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outWeft_of n8 O.symm hB.symm hN hJ h hE₆) id⟩)

end SevenLastHomeOutPithWeave

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
