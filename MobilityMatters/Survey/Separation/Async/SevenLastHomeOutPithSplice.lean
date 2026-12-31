module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutPithCord

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Splice`, the returns of `l'`

Hub task 8086, after 8066 (`SevenLastHomeOutPithCord.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, on item (1) of the task**: a follower of the half of `l'` is off its row after a `Meets`, so `l'` may leave its end to call it down, and come back.  It is settled, with leaders that are `Apart`, if **only the farthest follower `z`** of this half may be off its row, and the half of `l` and the old targets are as in `Hitched` of 8066.
**No item of the task is closed in full.**  The new residual `Weave` is contained in `Splice`; its new condition is on one state.

The words of `SevenLastHomeOutPithCord.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`: a service or a final phase), *over in time*, the *row* of a follower under the height `H` (`rowOf`), *stranded* (`Strand`), *hitched* (`Hitched`), `Apart` (the leaders have one colour, and no follower has it).  The *signal point* for a follower is the place of the leader that calls it down (`point`); the *ray* for a follower goes from the end `(b, H)` to its signal point.

A state is **rigged** (`Rigged`) if both leaders rest at their ends `(b, H)`, `(b', H)`; two followers `i`, `g` of the half of `l` with different colours rest on their rows; the places fit the service on `H`; all followers of the half of `l'` but the farthest one, `z`, are on their rows; and every old target of a follower is that of one in the half of `l` that is still on `H`, and is under `H` and more than `1/4` over its own row.
All of this is said about one state.  A hitched state is one where `z` is on its row too.

## Results

1. **`rigged_ends`**: even `n ≥ 8`, leaders `Apart`.  From a `Rigged` state: over in time, `raftEpochs` epochs.
2. **`rowed_ends`, the number that falls**: all followers rest on their rows, both leaders are less than `1/3` from their ends, or at a signal point, with place and target, or are sent straight outside.  Over in time.  Here a leader may leave the way to its end by a bad look and come back to it many times; the number `fall` of the two targets (how far inside, and how far under `H`) bounds how often.
3. **`fled_ends`**: once `l'` has left the ray for `z` by a bad look, no leader has a good view before all followers are on their rows (`Fled.view`); then 2 applies, or nobody has a good view for ever.  Over in time.
4. **`hitched_rigged`**, **`Rigged.not_hitched`**: a hitched state is rigged; a rigged one with `z` on `H` and some old target is not hitched, for either order of the leaders.  So these states were left by 8066.
5. **`splice_weave`**: from any `Splice`, over in time, or a **`Weave`** at the same time: `Splice`, and the state is not rigged, for either order of the leaders.  **`Weave.why`** says what is left; **`Weave.why_pair`** says it beside a pair.  `over_or_homeWeave` puts it into case B with both leaders home.

## Why

* **While the state, with the old targets put back, is orderly, `l'` moves on the ray for `z` only** (`aim_ray`, `Raft.ray`): all other followers of its half are on their rows.
* **A bad look moves `l'` straight outwards at its height** (`bad_level`), and really: by a least move, or to `1/2` outside (`bad_gain`).  From the end this is outside, and the run is over in time (`Gone`).  From the ray for `z` it is outside, or strictly steeper under the end than this ray (`beyond_ray`).  No follower of the half has a steeper ray (`pt_cross`), and going outwards makes it steeper.  So `l'` is on no ray again, and no service can be read.
* **A final phase** could be read with one follower off its row: a follower of the half of `l`, exactly `1/4` over it, with `l'` on its base column and `l` at its end.  `Keel.mid` excludes this: a follower that comes that near its row was called by `l`, and then `l` is under `H` and stays there.
* **All followers on their rows**: a good view sends a leader towards its end, a bad one lowers `fall` by a least move or sends it outside.

By hand, with no Lean statement: with several followers of the half of `l'` off their rows, a bad look takes `l'` to a steeper place, so it can read a service again only on the ray of a follower farther out, and the number of such returns is at most the number of followers of the half.  The epochs of this are not counted here, and the state of the half of `l` in between is not followed.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Apart* is `A : Apart r α c l l'`.
*Twain* is `P : Twain` (`i`, `g` are followers of the half of `b` with different colours).  *Trio* is `C : Trio` (three followers of the half of `b'`).  *Far* is `F : Farthest` (`z` is the farthest follower of its half).  *Team* is `Team` for the places at `t`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeWeave`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` up to `T₁`, `hE₂` from `T₁` to `T₂`, `hE₃` from `T₂` to `T₃`, `hE₄` from `T₃` to `T₄`, `hE₅` from `T₄` to `T` | PROVED: over in time, or `HomeWeave` for one of the two leaders; the epochs of `over_or_homeSplice`, then `raftEpochs` |
| `HomeWeave.homeSplice`; `OutWeave.outSplice`; `WeaveLeft.left`; **`Weave.splice`** (a field) | `h`, the smaller residual | PROVED: the residual of 8066, at the same times |
| `outWeave_of`; `weaveLeft_of` | Eight, Open, Low, `h : OutSplice` up to `σ`; `h : SpliceLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutWeave`; `WeaveLeft`; `raftEpochs` |
| **`splice_weave`** | Eight, `h : Splice` from `t` up to `σ`, `σT : σ ≤ T`, Open, Low, `hE` from `t` to `T` | PROVED: `Weave` at the same time; `raftEpochs` |
| **`Weave.why`** | `h : Weave`, Duo, Apart, `R : Serves` (`l'` looks at its end and has a service), `hz` (`l` rests at its end), Twain, `rest` (`i`, `g` rest on their rows), Far for `b'` | PROVED: a follower of the half of `l'` other than `z` is off its row, or an old target is not as in `Rigged`, one state |
| **`Weave.why_pair`** | `h : Weave`, Open, `ht`, Apart, `P : Pair`, `h0`, `z0` (`l` is not inside, place and target), `hi`, `oi`, `ri`, `hue` (`i` is a follower of the half of `b`, rests on its row, and has another colour than `g`), Far for `b'` | PROVED: the same, one state |
| **`serves_rigged`** | Duo, `R : Serves`, `hz`, Twain, `rest`, Far for `b'`, `far` (the followers of the half of `l'` but `z` are on their rows), `old` (the old targets are as in `Rigged`) | PROVED: `Rigged`, one state |
| **`rigged_ends`** | Eight, Open, Low, Apart, `S : Rigged` at `s`, `hE` | PROVED: contradiction; `raftEpochs` |
| **`hitched_rigged`** | `S : Hitched`, Duo, Eight | PROVED: `Rigged` for some `z`, one state |
| **`Rigged.not_hitched`** | `S : Rigged`, Duo, `hz` (`z` is on `H`), `hq`, `nq` (the follower `q` has an old target) | PROVED: not `Hitched`, for any followers and height and both orders of the leaders, one state |
| `Rigged.raft`; `farthest_ex` | `S : Rigged`, Duo; Duo, Eight | PROVED: `Raft`, where those with an old target wait; some `z` is the farthest of the half of `b'` |
| **`raft_ends`** | Eight, Open, Low, Apart, Twain, Far for `b'`, `M : Raft` at `s`, `hE` | PROVED: contradiction; `raftEpochs`, which is `4 + fledEpochs` |
| **`Raft.next`** | `M : Raft` at `t`, Open, `ht`, Apart, Twain, Trio, Far for `b'` | PROVED: at `t + 1` `Raft` with the same waiting followers or fewer, where who has left `H` stays off it and `l` stays at its signal point if it is there; or `Gone`; or somebody is stranded; or `Fled`; one event |
| `Raft.look` | `M`, Open, `ht`, Apart, Twain, Trio, Far for `b'`, `hp` (`p` looks), `hoth` (the other targets stay) | PROVED: `Raft` with the same waiting followers, one look |
| `Raft.move` | `M`, Open, Apart, Twain, Far for `b'`, `hβ`, `hx`, `hy` (everybody goes a part of its way) | PROVED: as `Raft.next`, one move |
| `Raft.keel` | `M`, Duo, Apart, Far for `b'` | PROVED: `Keel`, one state |
| **`Raft.dark`** | `M`, Duo, Apart, Twain, Far for `b'`, `hq` (`q` waits), `dr` (it has left `H`), `ne` (`l` is not at its signal point), `hp` (`p` is a leader) | PROVED: `p` has no good view, one state |
| `Raft.stays` | `M`, Open, `ht`, Apart, Twain, Trio, Far for `b'`, `hq`, `dr`, `hp`, `pq` (`p ≠ q` is a follower), `hl` (it looks) | PROVED: it keeps its height; or it is `z`, `l'` is at its signal point, and it goes down, not under its row; one event |
| `Raft.turns` | `M`, Open, `ht`, Apart, Twain, Far for `b'`, `hq`, `dr`, `ne`, `hl` (`q` looks) | PROVED: its new target is under `H` and more than `1/4` over its row, one event |
| `Raft.placed` | `M`, Duo, Far for `b'`, `hq`, `dr`, `ex` (`l` is at the signal point for `q`) | PROVED: the places are orderly, with `q` at rest at its place, one state |
| `Raft.one`; `Raft.rests` | `M`, Duo, Far for `b'`, `hq`, `dr`, `hj`, `dj` (`q`, `j` wait and have left `H`); `M`, Duo, Apart, Far for `b'`, `hj`, `hr` (`j` is a follower on its row) | PROVED: `j = q`; `j` rests, one state |
| `Raft.serve`; `Raft.team`; `Raft.upteam`; `Raft.nook'` | `M`, Duo, Far for `b'`, and for the first `hq` | PROVED: the state put back is a service; `Team` for the places, and for the places put back; `l'` is in its nook, one state |
| `Raft.nl`; `Raft.lows` | `M`, Duo; `M`, `h` (`j` is `i` or `g`) | PROVED: no leader waits; `j` is on its row, one state |
| **`fled_ends`** | Eight, Open, Low, Apart, Twain, Far for `b'`, `R : Fled` at `s`, `hE` | PROVED: contradiction; `fledEpochs`, which is `goneEpochs + rowedEpochs` |
| **`Fled.next`** | `R : Fled` at `t`, Open, `ht`, Apart, Twain, Trio, Far for `b'`, `no` (somebody is off its row) | PROVED: `Fled`, or `Gone` for one of the two leaders, at `t + 1`; one event |
| **`Fled.view`** | `R`, Duo, Apart, Twain, Far for `b'`, `hp`, `hS` (the leader `p` has a good view) | PROVED: all followers are on their rows, one state |
| `Fled.foll_look` | `R`, Open, `ht`, Apart, Twain, Trio, Far for `b'`, `hq`, `hl` (the follower `q` looks) | PROVED: it keeps its height; or `l` is at its signal point, and it goes down, not under its row; or it is, and stays, more than `1/4` over its row; one event |
| `Fled.rowed`; `Fled.team` | `R`, Duo, Far for `b'`, `h` (all followers are on their rows); `R`, Duo | PROVED: `Rowed`; `Team`, one state |
| `Keel.move` | `R : Keel`, Duo, Twain, `hγ`, `hx`, `hy` (everybody goes a part of its way) | PROVED: `g` rests on its row and `l` is high; and `Keel`, or `l` is outside; one move |
| **`rowed_ends`** | Eight, Open, Low, Apart, Twain, `P' : Two` (two followers of the half of `b'`), `R : Rowed` at `s`, `hE` | PROVED: contradiction; `rowedEpochs` |
| `Rowed.count` | the same without `hE`, `R` at `s`, the sum of the two numbers `fall` is at most `m` least moves, the epochs | PROVED: contradiction; `(m + 1) · 43 · size + 1 + goneEpochs` |
| **`Rowed.chunk`** | `R`, Eight, Open, Low, Apart, Twain, `P'`, `h1` (no target is outside), `E` (`43 · size` epochs up to `u`), `hE` (`goneEpochs` after `u`) | PROVED: at some time up to `u`, `Rowed`, and a target is outside, or the sum of the numbers is a least move lower |
| `Rowed.next`; `Rowed.lasts`; `Rowed.out_ends` | `R`, Open, `ht`, Apart, Twain, `P'`; and Low, `hE`, without `ht`; and `h` (a target is outside) | PROVED: `Rowed`, or `Gone` for one of the leaders, one event; `Rowed` as long as `goneEpochs` are left; contradiction, `1 + goneEpochs` |
| **`Rowed.lead_look`** | `R`, Open, `ht`, Apart, `hf` (`f` is a follower), `hH` (no homecoming), `vw` (a good view of `l` is a final phase for `H`), `hl` (`l` looks) | PROVED: a good look keeps `l` in its nook and does not raise its number; a bad one sends it outside or lowers the number by a least move |
| `Rowed.view`; `Rowed.team`; `Rowed.symm` | `R`, Duo, Apart, Twain, `hp`, `hS`; `R`, Duo; `R` | PROVED: the good view is a final phase for `H`; `Team`; the leaders exchanged, one state |
| `final_place` | Duo, Team, `hp`, `hq` (`p`, `q` are leaders), `ha`, `hF` (`p` has a final view for `H`, with the own colour `a`), `hi` (`q` is not `1/3` under `H`) | PROVED: `q` is on `H`; or a follower is exactly `1/4` off its row, with the colour of `q` if `q ≠ p`; or all are on their rows |
| `serve_level`; `final_level` | Duo, Team, Twain, `h1`, `h2` (`i`, `g` are on their rows), and `hi` (`l` is between `H - 1/3` and `H`), `S : Serve`; Duo, Apart, Team, Twain, `h1`, `h2`, `hp`, `hF` | PROVED: the level of the view is `H` |
| `hue_home` | Duo, Twain, `h1`, `h2` | PROVED: there is no homecoming |
| `foll_see` | Open, `ht`, Apart, Team, `hq`, `oq` (`q` is a follower of the half of `b`), `hH`, `hl` | PROVED: what it reads, one event |
| `row_stays` | Open, `ht`, Apart, Team, `N : Nook` for the place of `l`, `hq`, `oq`, `hr` (it is on its row), `hj`, `oj`, `jq`, `rj` (so is another one of its half), `hH`, `hl` | PROVED: it keeps its height, one event |
| `bad_gain` | five columns, a leader off homecoming, wait and good views, less than `2/5` outside and more than `3/4` over some follower, `r0 : 0 ≤ ρ` | PROVED: its new target is `1/2` outside, or `ρ` farther out |
| `graft` | two services on one set of columns with their orders, `three` (there are only two leaders), `half` (each follower is of one of the halves), and `Y` agrees with one on each half | PROVED: the state put together is a service, with its order |
| `obey`; `held_off`; `aim_ray` | a service with its order in which `l` rests at the signal point for `z`; a service in which `l` is at the signal point for a follower off its row; an orderly state, no follower has the colour of a leader, `l` is on the ray for `z`, and all others of its half are on their rows | PROVED: `z` may be sent down to any height not under its row; `l` rests; the target of `l` is on this ray |
| `nook_look` | Duo, `cx` (the columns), an orderly state, no follower has the colour of a leader, `hp`, `N : Nook` for the place of `l` | PROVED: its target is in the nook |
| `pt_cross`; `beyond_ray` | Duo, Far, `hf`, `of` (`f` is a follower of the half); Duo, Far, `y0`, `y1`, `hx` (a point of the ray for `z`), `h1`, `h2` (strictly farther out at the same height) | PROVED: the ray for `f` is not steeper than that for `z`; `Beyond`, or outside |
| `Beyond.under`; `Beyond.nook`; `Beyond.ray`; `Beyond.mix`; `Beyond.out`; `Nook.disc`; `Nook.high`; `nook_end`; `Nook.mix`; `Nook.out`; `Nook.sig`; `Nook.rim`; `Nook.fall_nonneg`; `Nook.fall_le`; `Lair.mix`; `Lair.high`; `ray_nook`; `pt_facts`; `way_offs`; `way_depth` | as written | PROVED: geometry of the disc of radius `1/3` about an end |
| `sig_col`; `aimv_of`; `aimv_at`; `aimv_end` | as written | PROVED: reading off the definitions |
| `Nook`, `Lair`, `Rowed`, `fall`, `Farthest`, `Beyond`, `Keel`, `Fled`, `aimv`, `Raft`, `Rigged`, `Weave`, `WeaveLeft`, `OutWeave`, `HomeWeave`, `rowedEpochs`, `fledEpochs`, `raftEpochs` | | DEFINED |

There is no computation behind this file: no program was run for it.

**Not covered here.**

* **`Weave`**, its cases.  Neither a run with it is given, nor a proof that there is none:
  * **(i), an old target strictly between the own row and `H`**, what is left:
    * **item (1), a follower of the half of `l'` other than the farthest is off its row**, so that `l'` can come back on a steeper ray (only the hand argument above); and item (1) with the farthest one off its row, if the half of `l` or the old targets are not as in `Rigged`;
    * **item (2)**: an old target at most `1/4` over the own row; an old target of a follower not nearer to the base than `f`, or with no such `f` at rest on `H`, if there are not two followers of the half of `l` at rest on their rows with different colours; an old target of a follower of the half of `l'`; one beside an old target of one of the kinds below;
    * **item (3)**: all of this if the leaders are not `Apart`;
  * **item (4)**: a target under the own row, before the follower has landed, and after it as in 8029; a target exactly on the own row; a target above `H` as in 8029.  Untouched here;
  * **(i), if the half of `l` has no pair**: only `Rigged` states are taken out, which ask that `l` rests at its end;
  * **(i) with `l` inside, with its place or its target, and `l` that `Enters`**; (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`; (iv) `l` on its base column that `Enters`, the leaders `Apart`: left as in 8029.
* **The condition `Pulp.met` is on a later state**, and is still a part of `Weave`, through `Splice` and `Cord`.  `Cord.free`, `Splice.free` and `Weave.clear` are on the state at `t`.
* **Strictness**: `Weave` is contained in `Splice`, and what is taken out is over in time; that a `Splice` with a rigged state occurs in a run is not proved.  `Rigged.not_hitched` is about states only.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 8066 as they are.  Later files on some of them are not joined here.
* Whether `OutWeave` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeWeave` is stated for one only.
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

namespace SevenLastHomeOutPithSplice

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
open SevenLastHomeOutPithMeets renaming pt → point, end_stays → stays_home, on_way → strictly_in
/-! ## 1. A bad look, and the places of a leader near its end -/

section look

open SevenMixed (Turn)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i f : Fin n} {b ρ : ℝ} {z : ℝ × ℝ}

/-- **A bad look gains a least move** (`SevenLastHomeOutPith.bad_level` with the length of the move): the new target is `1/2` outside, or at least `ρ` farther out than the place. -/
theorem bad_gain (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (o : offs b (x i).1 < 2 / 5) (hf : Inner n (x f).1) (hi : (x f).2 + 3 / 4 < (x i).2) (r0 : 0 ≤ ρ) : offs b z.1 = 1 / 2 ∨ offs b (x i).1 + ρ ≤ offs b z.1 := by
  obtain ⟨g1, g2⟩ := bad_level hn hl hb hT hH hWt hS o hf hi
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hd with rfl | hd
  swap
  · right
    have e : (offs b z.1 - offs b (x i).1) ^ 2 = Service.sqDist (x i) z := by
      unfold Service.sqDist
      rw [SevenReturns.offs_end hb, SevenReturns.offs_end hb, g2]
      linear_combination (z.1 - (x i).1) ^ 2 * SevenReturns.sign_sq hb
    rw [← e] at hd
    linarith [(pow_le_pow_iff_left₀ r0 (sub_nonneg.2 g1) two_ne_zero).1 hd]
  left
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
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨-, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hfi : f ≠ i := fun h => hf b' hb' (h ▸ hw')
  have hw := hlow _ (inner_tidy (hQ.mem hfi) hf) hf.foll
  change w ≤ (x f).2 - (x i).2 at hw
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have e1 : offs b' z.1 = offs b' (x i).1 + 1 * (offs b' t.1 - offs b' (x i).1) := by
    rw [hz]; unfold partWay; simp only; exact offs_mix hb _ _ _
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h6, -⟩⟩⟩
  · exact absurd h o.ne
  · linarith
  · rw [e1, half]; ring
  · exact absurd ⟨o, by linarith⟩ h6

end look

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p q z i' g' : Fin w.1.n}
  {s t u v σ T N J τ k : ℕ} {H B X β y γ : ℝ} {W : Fin w.1.n → Prop} {x x' : ℝ × ℝ}

/-- What a signal point is like. -/
theorem pt_facts (D : Duo r α c e b b' l l') (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1) : offs b (point r α c b H j).1 < 0 ∧ (point r α c b H j).2 < H ∧
    H - 1 / 3 ≤ (point r α c b H j).2 ∧ offs b (point r α c b H j).1 ^ 2 + (H - (point r α c b H j).2) ^ 2 = 1 / 9 :=
  SevenRowGroups.sig_point (Ξ := H) D.n5 D.even (D.lead 0).1 ⟨e j, (e j).isLt, Settle.inner_at D.n5 (D.cells 0) hj⟩ oj hj.foll (rk_pos (mem_palette w.1.col j)) (rk_le (palette w.1.col) (w.1.col j))

/-- **The nook of the end `(b, H)`**: not outside, not above `H`, less than `1/3` from the end, or exactly at the right signal point for a follower of the half. -/
def Nook (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (x : ℝ × ℝ) : Prop :=
  (offs b x.1 ≤ 0 ∧ x.2 ≤ H) ∧ (offs b x.1 ^ 2 + (H - x.2) ^ 2 < 1 / 9 ∨ ∃ f, Fo r α c f ∧ Own b (plc r α c 0 f).1 ∧ x = point r α c b H f)

theorem Nook.disc (N : Nook r α c b H x) (D : Duo r α c e b b' l l') : offs b x.1 ^ 2 + (H - x.2) ^ 2 ≤ 1 / 9 := by
  obtain ⟨-, h | ⟨f, hf, of, rfl⟩⟩ := N
  exacts [h.le, (pt_facts D hf of).2.2.2.le]

theorem Nook.high (N : Nook r α c b H x) (D : Duo r α c e b b' l l') : H - 1 / 3 ≤ x.2 := by
  nlinarith [N.disc D, sq_nonneg (offs b x.1), N.1.2]

theorem nook_end (D : Duo r α c e b b' l l') : Nook r α c b H (b, H) :=
  ⟨⟨(offs_base D.b0).le, le_rfl⟩, .inl (by rw [offs_base D.b0]; norm_num)⟩

theorem Nook.mix (h1 : Nook r α c b H x) (h2 : Nook r α c b H x') (D : Duo r α c e b b' l l') (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : Nook r α c b H (partWay x x' γ) := by
  have o : offs b (partWay x x' γ).1 = offs b x.1 + γ * (offs b x'.1 - offs b x.1) := offs_mix D.b0 _ _ _
  have v : (partWay x x' γ).2 = x.2 + γ * (x'.2 - x.2) := rfl
  rcases g0.eq_or_lt with rfl | c0
  · rw [SevenRowGroups.part_zero]; exact h1
  rcases g1.eq_or_lt with rfl | c1
  · have : partWay x x' 1 = x' := by unfold partWay; exact Prod.ext (by simp) (by simp)
    rw [this]; exact h2
  have m1 := h1.disc D
  have m2 := h2.disc D
  obtain ⟨⟨a1, a2⟩, -⟩ := id h1
  obtain ⟨⟨d1, d2⟩, -⟩ := id h2
  by_cases hne : offs b x.1 = offs b x'.1 ∧ x.2 = x'.2
  · have : x = x' := Prod.ext (offs_inj D.b0 hne.1) hne.2
    rw [← this, mix_self]; exact h1
  have c1' := sub_pos.2 c1
  refine ⟨⟨by rw [o]; nlinarith, by rw [v]; nlinarith⟩, .inl ?_⟩
  have key : offs b (partWay x x' γ).1 ^ 2 + (H - (partWay x x' γ).2) ^ 2 = (1 - γ) * (offs b x.1 ^ 2 + (H - x.2) ^ 2) + γ * (offs b x'.1 ^ 2 + (H - x'.2) ^ 2) -
      γ * (1 - γ) * ((offs b x'.1 - offs b x.1) ^ 2 + (x'.2 - x.2) ^ 2) := by rw [o, v]; ring
  have pos : 0 < (offs b x'.1 - offs b x.1) ^ 2 + (x'.2 - x.2) ^ 2 := by
    rcases not_and_or.1 hne with h | h
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm h)), sq_nonneg (x'.2 - x.2)]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm h)), sq_nonneg (offs b x'.1 - offs b x.1)]
  rw [key]
  nlinarith [mul_pos (mul_pos c0 c1') pos]

/-- Straight outwards from the nook: in the nook, or outside. -/
theorem Nook.out (N : Nook r α c b H x) (D : Duo r α c e b b' l l') (h1 : offs b x.1 ≤ offs b x'.1) (h2 : x'.2 = x.2) : Nook r α c b H x' ∨ (0 < offs b x'.1 ∧ x'.2 = x.2) := by
  rcases lt_or_ge 0 (offs b x'.1) with o | o
  · exact .inr ⟨o, h2⟩
  left
  rcases h1.eq_or_lt with h | h
  · rw [show x' = x from Prod.ext (offs_inj D.b0 h.symm) h2]; exact N
  · refine ⟨⟨o, by rw [h2]; exact N.1.2⟩, .inl ?_⟩
    rw [h2]; nlinarith [N.disc D]

/-- **A place in the nook that is some signal point for the follower `q`** is the right one. -/
theorem Nook.sig (N : Nook r α c b H x) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hq : Fo r α c q) (oq : Own b (plc r α c 0 q).1) (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card)
    (h : x = sig w.1.n (palette w.1.col).card b H (plc r α c 0 q).1 k) : x = point r α c b H q ∧ k = rk (palette w.1.col) (w.1.col q) := by
  have cc := (SevenRowGroups.sig_point (Ξ := H) D.n5 D.even (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) hq⟩ oq hq.foll k1 k2).2.2.2
  rcases N.2 with n | ⟨f, hf, of, hx⟩
  · rw [h, cc] at n; exact absurd n (lt_irrefl _)
  · obtain ⟨-, d, d'⟩ := tm.way_decode (Ξ := H) (s := 1) (D.lead t).1 (D.inner t hf).foll (by rw [D.column t hf]; exact of) (D.inner t hq).foll (by rw [D.column t hq]; exact oq) zero_le_one le_rfl k1 k2
      (by rw [onWay_one, pt_eq D hf rfl, ← hx, h, D.column t hq])
    subst d
    exact ⟨hx, d'⟩

/-- **A leader in its nook**, place and target; or it is sent straight outside. -/
def Lair (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (x x' : ℝ × ℝ) : Prop := Nook r α c b H x ∧ (Nook r α c b H x' ∨ (0 < offs b x'.1 ∧ x'.2 = x.2))

/-- On the way: in the nook, or outside with place and target, at one height. -/
theorem Lair.mix (L : Lair r α c b H x x') (D : Duo r α c e b b' l l') (g0 : 0 ≤ γ) (g1 : γ ≤ 1) :
    Lair r α c b H (partWay x x' γ) x' ∨ (0 < offs b (partWay x x' γ).1 ∧ 0 < offs b x'.1 ∧ SevenLastHomeOutPithMeets.High b H (partWay x x' γ) x') := by
  obtain ⟨N, h | ⟨h1, h2⟩⟩ := L
  · exact .inl ⟨N.mix h D g0 g1, .inl h⟩
  have o : offs b (partWay x x' γ).1 = offs b x.1 + γ * (offs b x'.1 - offs b x.1) := offs_mix D.b0 _ _ _
  have v : (partWay x x' γ).2 = x.2 := by show x.2 + γ * (x'.2 - x.2) = _; rw [h2]; ring
  have hi := N.high D
  rcases N.out D (x' := partWay x x' γ) (by rw [o]; nlinarith [N.1.1, mul_nonneg g0 (sub_nonneg.2 (N.1.1.trans h1.le))]) v with h | ⟨h, -⟩
  · exact .inl ⟨h, .inr ⟨h1, by rw [v, h2]⟩⟩
  · exact .inr ⟨h, h1, .inl ⟨by rw [v]; exact hi, by rw [h2]; exact hi⟩⟩

theorem Lair.high (L : Lair r α c b H x x') (D : Duo r α c e b b' l l') : SevenLastHomeOutPithMeets.High b H x x' :=
  .inl ⟨L.1.high D, by rcases L.2 with h | ⟨-, h⟩; exacts [h.high D, by rw [h]; exact L.1.high D]⟩

/-- **What a follower `q` reads, the leaders `Apart`** (`foll_read`, with the height of its new target): it stays; or it obeys a signal of its leader `l`; or all other followers are on their rows under some `X`. -/
theorem foll_see (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (hq : Fo r α c q) (oq : Own b (plc r α c 0 q).1) (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨
    (∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 q).1 k ∧
      ((plc r α c t l).2 < Ξ ∧ Ξ - 1 / 3 ≤ (plc r α c t l).2) ∧
      (∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → f ≠ q → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f) ∧
      row Ξ k ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∨
    ∃ X, (∀ f, f ≠ q → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) ∧ |(plc r α c t q).2 - rowOf w.1.col X l| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) q).2 - rowOf w.1.col X l| ≤ 1 / 4 := by
  have D := O.duo
  have hq' := D.inner t hq
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hq'.foll (D.look hl).2.2 with h | home | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, oth, -, z1, z2⟩
  · exact .inl (by rw [h])
  · rcases foll_read O ht A hq oq hH hl with h | ⟨-, -, -, -, -, ⟨m1, -⟩, -⟩ | h
    · exact .inl h
    · rw [home b l (D.lead t), offs_base D.b0] at m1; exact absurd m1 (lt_irrefl _)
    · exact .inr (.inr h)
  · obtain rfl : β = b := own_unique hp.1 (D.lead t).1 (tm.onCol hq'.foll) hoβ (by rw [D.column t hq]; exact oq)
    obtain rfl : p = l := by
      rcases D.third hp with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h D.ne
    obtain ⟨-, m2, m3, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hq'.foll) hoβ hq'.foll k1 k2
    exact .inr (.inl ⟨Ξ, k, k1, k2, by rw [← D.column t hq]; exact hs, by rw [hs]; exact ⟨m2, m3⟩,
      fun f hf of hne => oth f (D.inner t hf).foll (by rw [D.column t hf]; exact of) hne, z1, z2⟩)

/-- **A follower on its row stays**, beside another one of its half on its row, if its leader is in the nook. -/
theorem row_stays (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (hq : Fo r α c q) (oq : Own b (plc r α c 0 q).1)
    (hr : (plc r α c t q).2 = rowOf w.1.col H q) (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1) (jq : j ≠ q) (rj : (plc r α c t j).2 = rowOf w.1.col H j)
    (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hl : r.Looks t q) : (tgt r α c (t + 1) q).2 = (plc r α c t q).2 := by
  have D := O.duo
  rcases foll_see O ht A tm hq oq hH hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z1, z2⟩ | ⟨X, oth, h1, -⟩
  · exact h
  · have hX : Ξ = H := level_eq (.inr rj) (oth j hj oj jq) (by linarith [N.high D]) (by linarith [N.1.2])
    subst hX
    obtain ⟨-, rfl⟩ := N.sig D tm hq oq k1 k2 hs
    exact le_antisymm z2 (by rw [hr]; exact z1)
  · exfalso
    have hX : X = H := by linarith [rowOf_sub (w := w) H X j, oth j jq hj]
    subst hX
    have := SevenLastHomeOutHalf.leadRow_far A hq X
    rw [hr] at h1
    unfold SevenLastHomeOutHalf.leadRow at this
    unfold rowOf at h1 this
    linarith

/-! ## 2. All followers on their rows, both leaders near their ends: a number that falls -/

/-- **All followers rest on their rows under `H`**, and both leaders are in their nooks, or are sent straight outside. -/
structure Rowed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  rows : ∀ f, Fo r α c f → At r α c (rowOf w.1.col H f) t f
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')

theorem Rowed.symm (R : Rowed r α c b b' l l' H t) : Rowed r α c b' b l' l H t := ⟨R.rows, R.lead', R.lead⟩

theorem Rowed.team (R : Rowed r α c b b' l l' H t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D R.lead.1.1.1 R.lead'.1.1.1

/-- Two followers of different colours on their rows: no homecoming. -/
theorem hue_home (D : Duo r α c e b b' l l') (P : Twain r α c b i g) (h1 : (plc r α c t i).2 = rowOf w.1.col H i) (h2 : (plc r α c t g).2 = rowOf w.1.col H g) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, hX⟩
  exact rows_ne P.hue (H := H) (by linarith [hX.1 i (D.inner t P.two.foll.1), hX.1 g (D.inner t P.two.foll.2)])

/-- **The height of a good view is `H`**, if `i`, `g` are on their rows and `l` is in its nook. -/
theorem serve_level (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (P : Twain r α c b i g) (h1 : (plc r α c t i).2 = rowOf w.1.col H i) (h2 : (plc r α c t g).2 = rowOf w.1.col H g)
    (hi : H - 1 / 3 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ H) (S : Serve w.1.col (plc r α c t) (plc r α c t) X) : X = H := by
  obtain ⟨⟨k1, k2⟩, rd⟩ := half_read D tm S
  have b1 : H - 1 / 3 ≤ X := hi.1.trans k1
  have b2 : X ≤ H + 1 / 3 := by linarith [hi.2]
  rcases or_assoc.2 (rd g P.two.foll.2 P.two.own.2) with h | ⟨-, h⟩
  · exact level_eq (.inr h2) h b1 b2
  rcases or_assoc.2 (rd i P.two.foll.1 P.two.own.1) with h' | ⟨-, h'⟩
  · exact level_eq (.inr h1) h' b1 b2
  · exact absurd (one_called D tm P.two.foll.1 P.two.own.1 P.two.foll.2 P.two.own.2 h' h) P.two.ne

theorem final_level {a : Fin w.1.m} (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (P : Twain r α c b i g) (h1 : (plc r α c t i).2 = rowOf w.1.col H i) (h2 : (plc r α c t g).2 = rowOf w.1.col H g)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X) : X = H := by
  by_contra hX
  have k : ∀ {j : Fin w.1.n}, (plc r α c t j).2 = rowOf w.1.col H j → (plc r α c t j).2 ≠ rowOf w.1.col X j := fun {j} k k' => hX (by linarith [rowOf_sub (w := w) H X j])
  exact P.two.ne (off_one D A tm hp hF P.two.foll.1 (k h1) P.two.foll.2 (k h2))

/-- **Every good view of a leader is a final view for `H`.** -/
theorem Rowed.view (R : Rowed r α c b b' l l' H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : Twain r α c b i g) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    ∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) H := by
  have tm := R.team D
  have h1 := (R.rows i P.two.foll.1).1
  have h2 := (R.rows g P.two.foll.2).1
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · obtain rfl := serve_level D tm P h1 h2 ⟨R.lead.1.high D, R.lead.1.1.2⟩ (SevenSeenService.serve_of tm hp hI).1
    have right : ∀ v ∈ SevenSeenInside.seenBy w.1.col (plc r α c t) p a, Foll w.1.n v.1.1 → Right (palette w.1.col) X v := fun v hv hf => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      have hj : Foll w.1.n (plc r α c t j).1 := hf
      have jp : j ≠ p := SevenLooseHalt.ne_of tm hj hp
      show (plc r α c t j).2 = row X (rk (palette w.1.col) (if j = p then a else w.1.col j))
      rw [ite_eq_right jp]; exact (R.rows j (D.inner 0 (SevenLooseHalt.inner_of tm hj))).1
    refine ⟨a, ha, fun v hv hf => ?_, fun β hβ v hv hw => .inr (.inr (.inr ⟨right, .inl (hI.2.2 β hβ v hv hw)⟩))⟩
    have h0 : off (palette w.1.col) X v = 0 := sub_eq_zero.2 (right v hv hf)
    exact ⟨by rw [h0]; norm_num, fun h => absurd h0 h⟩
  · obtain rfl := final_level D A tm P h1 h2 hp hF
    exact ⟨a, ha, hF⟩

/-- **The number that falls**: how far the target of a leader is inside and under `H`. -/
def fall (b H : ℝ) (x : ℝ × ℝ) : ℝ := -offs b x.1 + (H - x.2)

theorem Nook.fall_nonneg (N : Nook r α c b H x) : 0 ≤ fall b H x := by unfold fall; linarith [N.1.1, N.1.2]

theorem Nook.fall_le (N : Nook r α c b H x) (D : Duo r α c e b b' l l') : fall b H x ≤ 2 / 3 := by
  unfold fall; nlinarith [N.disc D, N.1.1, N.1.2, sq_nonneg (offs b x.1 + 1 / 3), sq_nonneg (H - x.2 - 1 / 3)]

/-- **One look of `l`**: a good one keeps it in its nook and does not raise the number; a bad one sends it outside or lowers the number by a least move. -/
theorem Rowed.lead_look (R : Rowed r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hf : Fo r α c f) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (vw : Snd w.1.col (plc r α c t) l → ∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l a) H) (hl : r.Looks t l) :
    (Snd w.1.col (plc r α c t) l → Nook r α c b H (tgt r α c (t + 1) l) ∧ fall b H (tgt r α c (t + 1) l) ≤ fall b H (plc r α c t l)) ∧
    (¬ Snd w.1.col (plc r α c t) l → (0 < offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 = (plc r α c t l).2) ∨
      (Nook r α c b H (tgt r α c (t + 1) l) ∧ fall b H (tgt r α c (t + 1) l) ≤ fall b H (plc r α c t l) - δ / α)) := by
  have D := O.duo
  have tm := R.team D
  have hT := (D.look hl).2.2
  have N := R.lead.1
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · obtain ⟨a, ha, hF⟩ := vw hS
    have rows : ∀ f, Foll w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) H f = 0 := fun f h => sub_eq_zero.2 (R.rows f (D.inner 0 (SevenLooseHalt.inner_of tm h))).1
    obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead t) hT hH (O.no_wait ht) (fun γ q hq => by
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [SevenLastHomeOld.not_out D.b0 R.lead.1.1.1, SevenLastHomeOld.not_out D.b0' R.lead'.1.1.1]) ha hF ⟨f, (D.inner t hf).foll, rows f (D.inner t hf).foll⟩
    have key : zt = (b, H) ∨ zt = plc r α c t l := by
      rcases h with ⟨-, h⟩ | ⟨h0, h1, ⟨f, hf, h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
      · exact .inl h
      · have g0 := rows f hf
        rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [g0] at h <;> norm_num at h
      · exact .inr h
      · exact .inl (Prod.ext h1 h)
    rcases key with rfl | rfl
    · refine ⟨by rw [ez]; exact N.mix (nook_end D) D s0 s1, ?_⟩
      have o : offs b (partWay (plc r α c t l) (b, H) s).1 = offs b (plc r α c t l).1 + s * (offs b b - offs b (plc r α c t l).1) := offs_mix D.b0 _ _ _
      have v : (partWay (plc r α c t l) (b, H) s).2 = (plc r α c t l).2 + s * (H - (plc r α c t l).2) := rfl
      unfold fall
      rw [ez, o, v, offs_base D.b0]
      nlinarith [mul_nonneg s0 (neg_nonneg.2 N.1.1), mul_nonneg s0 (sub_nonneg.2 N.1.2)]
    · rw [ez, mix_self]; exact ⟨N, le_rfl⟩
  · have hfi := D.inner t hf
    have low : (plc r α c t f).2 + 3 / 4 < (plc r α c t l).2 := by rw [(R.rows f hf).1]; linarith [N.high D, rowOf_le w.1.col H f]
    have o : offs b (plc r α c t l).1 < 2 / 5 := by linarith [N.1.1]
    obtain ⟨m1, m2⟩ := bad_level D.n5 (D.lead t) D.b0 hT hH (O.no_wait ht) hS o hfi low
    rcases N.out D m1 m2 with h | h
    · refine .inr ⟨h, ?_⟩
      rcases bad_gain D.n5 (D.lead t) D.b0 hT hH (O.no_wait ht) hS o hfi low D.step_pos.le with k | k
      · linarith [h.1.1]
      · unfold fall; rw [m2]; linarith
    · exact .inl h

/-- **One event**: it lasts, or one of the leaders is outside. -/
theorem Rowed.next (R : Rowed r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) (P' : Two r α c b' i' g') :
    Rowed r α c b b' l l' H (t + 1) ∨ Gone r α c b b' l l' g H (t + 1) ∨ Gone r α c b' b l' l g H (t + 1) := by
  have D := O.duo
  have tm := R.team D
  have hH := hue_home D P (R.rows i P.two.foll.1).1 (R.rows g P.two.foll.2).1
  have rows' : ∀ f, Fo r α c f → At r α c (rowOf w.1.col H f) (t + 1) f := fun f hf => rest_next D (R.rows f hf) fun hl => by
    rcases SevenLevels.own_or (D.lead 0).1 D.b0 (D.lead' 0).1 D.ne.symm (plc r α c 0 f).1 with o | o
    · obtain ⟨j, hj, jf⟩ := P.other f
      exact row_stays O ht A tm R.lead.1 hf o (R.rows f hf).1 (P.foll hj).1 (P.foll hj).2 jf (R.rows j (P.foll hj).1).1 hH hl
    · obtain ⟨j, fj, oj, jf⟩ : ∃ j, Fo r α c j ∧ Own b' (plc r α c 0 j).1 ∧ j ≠ f := by
        by_cases h : i' = f
        · exact ⟨g', P'.foll.2, P'.own.2, fun k => P'.ne (h.trans k.symm)⟩
        · exact ⟨i', P'.foll.1, P'.own.1, h⟩
      exact row_stays O.symm ht (SevenLastHomeOutHalf.apart_symm A) tm R.lead'.1 hf o (R.rows f hf).1 fj oj jf (R.rows j fj).1 hH hl
  have L : Lair r α c b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∨ (0 < offs b (plc r α c (t + 1) l).1 ∧ 0 < offs b (tgt r α c (t + 1) l).1 ∧ SevenLastHomeOutPithMeets.High b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l)) := by
    rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact R.lead.mix D g0 g1
    · obtain ⟨k1, k2⟩ := R.lead_look O ht A P.two.foll.1 hH (R.view D A P (D.lead t)) hl
      rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l
      · exact .inl ⟨R.lead.1, .inl (k1 hS).1⟩
      · exact .inl ⟨R.lead.1, (k2 hS).symm.imp And.left id⟩
  have L' : Lair r α c b' H (plc r α c (t + 1) l') (tgt r α c (t + 1) l') ∨ (0 < offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1 ∧ SevenLastHomeOutPithMeets.High b' H (plc r α c (t + 1) l') (tgt r α c (t + 1) l')) := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact R.lead'.mix D.symm g0 g1
    · obtain ⟨k1, k2⟩ := R.symm.lead_look O.symm ht (SevenLastHomeOutHalf.apart_symm A) P.two.foll.1 hH (R.view D A P (D.lead' t)) hl
      rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · exact .inl ⟨R.lead'.1, .inl (k1 hS).1⟩
      · exact .inl ⟨R.lead'.1, (k2 hS).symm.imp And.left id⟩
  have rg := rows' g P.two.foll.2
  rcases L with L | ⟨o1, o2, o3⟩
  · rcases L' with L' | ⟨o1, o2, o3⟩
    · exact .inl ⟨rows', L, L'⟩
    · exact .inr (.inl ⟨⟨o1, o2⟩, ⟨L.high D, o3⟩, rg⟩)
  · refine .inr (.inr ⟨⟨o1, o2⟩, ⟨?_, o3⟩, rg⟩)
    rcases L' with L' | ⟨-, -, h⟩
    exacts [L'.high D.symm, h]

/-- The state lasts as long as `goneEpochs` are left. -/
theorem Rowed.lasts (R : Rowed r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (P' : Two r α c b' i' g') (hE : r.EpochsBetween (goneEpochs J N) u T) :
    ∀ t, s ≤ t → t ≤ u → Rowed r α c b b' l l' H t := by
  have uT := epochs_le hE
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => R
  | succ t ht ih =>
    intro hu
    rcases (ih (by omega)).next O (by omega) A P P' with h | G | G
    · exact h
    · exact (gone_ends O hB hN hJ P.two.foll.2 G (epochs_earlier hu hE)).elim
    · exact (gone_ends O.symm hB.symm hN hJ P.two.foll.2 G (epochs_earlier hu hE)).elim

/-- **A leader sent outside**: over in time. -/
theorem Rowed.out_ends (R : Rowed r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (P' : Two r α c b' i' g')
    (h : 0 < offs b (tgt r α c s l).1 ∨ 0 < offs b' (tgt r α c s l').1) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have all := R.lasts O hB hN hJ A P P' hE
  rcases h with h | h
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l
    have k := (all v v1 (by omega)).lead.1.1.1
    rw [v3] at k; linarith
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
    have k := (all v v1 (by omega)).lead'.1.1.1
    rw [v3] at k; linarith

/-- The epochs of `rowed_ends`; `S` is `SevenStartEnds.size`, `ρ` is the least move. -/
def rowedEpochs (J N S : ℕ) (ρ : ℝ) : ℕ := ⌈4 / 3 / ρ⌉₊ * (43 * S) + (43 * S + (1 + goneEpochs J N))

/-- **`43 · size` epochs with both targets not outside**: some look is bad, and then a leader is sent outside, or the number has fallen by a least move. -/
theorem Rowed.chunk (R : Rowed r α c b b' l l' H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (P' : Two r α c b' i' g')
    (h1 : ¬ (0 < offs b (tgt r α c s l).1 ∨ 0 < offs b' (tgt r α c s l').1)) (E : r.EpochsBetween (43 * SevenStartEnds.size δ w.1) s u) (hE : r.EpochsBetween (goneEpochs J N) u T) :
    ∃ v, v + 1 ≤ u ∧ Rowed r α c b b' l l' H (v + 1) ∧ ((0 < offs b (tgt r α c (v + 1) l).1 ∨ 0 < offs b' (tgt r α c (v + 1) l').1) ∨
      fall b H (tgt r α c (v + 1) l) + fall b' H (tgt r α c (v + 1) l') ≤ fall b H (tgt r α c s l) + fall b' H (tgt r α c s l') - δ / α) := by
  have D := O.duo
  have A' := SevenLastHomeOutHalf.apart_symm A
  have uT := epochs_le hE
  have all := R.lasts O hB hN hJ A P P' hE
  have ll := lead_ne D
  have calm0 : ∀ {t}, Rowed r α c b b' l l' H t → ¬ ∃ X, HomeX (plc r α c t) X := fun R => hue_home D P (R.rows i P.two.foll.1).1 (R.rows g P.two.foll.2).1
  have other : ∀ {v p q}, r.Looks v p → q ≠ p → tgt r α c (v + 1) q = tgt r α c v q := fun {v p q} hl hq => by
    rcases D.one v q with ⟨-, -, -, -, e2⟩ | ⟨hl', -⟩
    · exact e2
    · exact absurd (SevenNoSink.looks_same hl' hl) hq
  have calm : ∀ v, s ≤ v → v ≤ u → (∀ τ, s ≤ τ → τ < v → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p) →
      (Nook r α c b H (tgt r α c v l) ∧ fall b H (tgt r α c v l) ≤ fall b H (tgt r α c s l)) ∧ Nook r α c b' H (tgt r α c v l') ∧ fall b' H (tgt r α c v l') ≤ fall b' H (tgt r α c s l') := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base =>
      rw [not_or] at h1
      exact fun _ _ => ⟨⟨R.lead.2.resolve_right fun h => h1.1 h.1, le_rfl⟩, R.lead'.2.resolve_right fun h => h1.2 h.1, le_rfl⟩
    | succ v hv iv =>
      intro h2 G
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := iv (by omega) fun τ m1 m2 => G τ m1 (by omega)
      have Rv := all v hv (by omega)
      constructor
      · rcases D.one v l with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, -⟩
        · rw [e2]; exact ⟨a1, a2⟩
        · obtain ⟨k1, k2⟩ := (Rv.lead_look O (by omega) A P.two.foll.1 (calm0 Rv) (Rv.view D A P (D.lead v)) hl).1 (G v hv (by omega) b l (D.lead v) hl)
          rw [← e0] at k2; exact ⟨k1, k2.trans a2⟩
      · rcases D.one v l' with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, -⟩
        · rw [e2]; exact ⟨a3, a4⟩
        · obtain ⟨k1, k2⟩ := (Rv.symm.lead_look O.symm (by omega) A' P.two.foll.1 (calm0 Rv) (Rv.view D A P (D.lead' v)) hl).1 (G v hv (by omega) b' l' (D.lead' v) hl)
          rw [← e0] at k2; exact ⟨k1, k2.trans a4⟩
  by_cases bad : ∃ v, s ≤ v ∧ v < u ∧ ∃ β p, Leads (plc r α c v) β p ∧ r.Looks v p ∧ ¬ Snd w.1.col (plc r α c v) p
  · obtain ⟨v1, v2, β, p, hp, hl, hS⟩ := Nat.find_spec bad
    have mn := fun τ (h : τ < Nat.find bad) => Nat.find_min bad h
    generalize Nat.find bad = v at v1 v2 hp hl hS mn
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := calm v v1 v2.le fun τ m1 m2 β p hp hl => by_contra fun h => mn τ m2 ⟨m1, by omega, β, p, hp, hl, h⟩
    have Rv := all v v1 v2.le
    refine ⟨v, v2, all (v + 1) (by omega) v2, ?_⟩
    have e0 := (D.look hl).1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases (Rv.lead_look O (by omega) A P.two.foll.1 (calm0 Rv) (Rv.view D A P (D.lead v)) hl).2 hS with h | ⟨-, h⟩
      · exact .inl (.inl h.1)
      · right; rw [other hl ll.symm]; rw [← e0] at h; linarith
    · rcases (Rv.symm.lead_look O.symm (by omega) A' P.two.foll.1 (calm0 Rv) (Rv.view D A P (D.lead' v)) hl).2 hS with h | ⟨-, h⟩
      · exact .inl (.inr h.1)
      · right; rw [other hl ll]; rw [← e0] at h; linarith
  · -- good looks only
    exfalso
    have G : ∀ τ, s ≤ τ → τ < u → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p := fun τ m1 m2 β p hp hl => by_contra fun h => bad ⟨τ, m1, m2, β, p, hp, hl, h⟩
    obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame E
      (fun q τ m1 m2 hL => SevenMixed.Duo.sees_iff.2 (.inr (by obtain ⟨hl, ⟨β, hp⟩, -⟩ := hL; exact G τ m1 m2 β q hp hl)))
      (fun τ m1 m2 β p hp => by
        obtain ⟨⟨a1, -⟩, a3, -⟩ := calm τ m1 m2 fun σ k1 k2 => G σ k1 (by omega)
        have Rτ := all τ m1 m2
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨SevenLastHomeOld.not_out D.b0 Rτ.lead.1.1.1, SevenLastHomeOld.not_out D.b0 a1.1.1⟩, ⟨SevenLastHomeOld.not_out D.b0' Rτ.lead'.1.1.1, SevenLastHomeOld.not_out D.b0' a3.1.1⟩])
      (fun τ m1 m2 β p hp hl => by
        obtain ⟨a, ha, h⟩ := (all τ m1 m2.le).view D A P hp (G τ m1 m2 β p hp hl)
        exact ⟨a, ha, H, h⟩)
    exact O.opn x (by omega) hO

theorem Rowed.count (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (P' : Two r α c b' i' g') : ∀ (m s : ℕ), Rowed r α c b b' l l' H s →
    fall b H (tgt r α c s l) + fall b' H (tgt r α c s l') ≤ m * (δ / α) →
    r.EpochsBetween (m * (43 * SevenStartEnds.size δ w.1) + (43 * SevenStartEnds.size δ w.1 + (1 + goneEpochs J N))) s T → False := by
  have ρ0 := O.duo.step_pos
  have step : ∀ (K s : ℕ), Rowed r α c b b' l l' H s → r.EpochsBetween (43 * SevenStartEnds.size δ w.1 + (K + (1 + goneEpochs J N))) s T →
      ∃ v, Rowed r α c b b' l l' H v ∧ r.EpochsBetween (K + (1 + goneEpochs J N)) v T ∧ fall b H (tgt r α c v l) + fall b' H (tgt r α c v l') ≤ fall b H (tgt r α c s l) + fall b' H (tgt r α c s l') - δ / α ∧
        ¬ (0 < offs b (tgt r α c v l).1 ∨ 0 < offs b' (tgt r α c v l').1) := by
    intro K s R E
    obtain ⟨u, E1, E2⟩ := epochs_add _ E
    obtain ⟨v, v1, R', h⟩ := R.chunk n8 O hB hN hJ A P P' (fun h => R.out_ends O hB hN hJ A P P' h (epochs_fewer E (by omega))) E1 (epochs_fewer E2 (by omega))
    have E3 := epochs_earlier v1 E2
    have no := fun h => R'.out_ends O hB hN hJ A P P' h (epochs_fewer E3 (by omega))
    exact ⟨v + 1, R', E3, h.resolve_left no, no⟩
  intro m
  induction m with
  | zero =>
    intro s R h E
    obtain ⟨v, R', -, h2, no⟩ := step 0 s R (by simpa using E)
    rw [not_or] at no
    have k1 := (R'.lead.2.resolve_right fun h => no.1 h.1).fall_nonneg
    have k2 := (R'.lead'.2.resolve_right fun h => no.2 h.1).fall_nonneg
    push_cast at h; linarith
  | succ m ih =>
    intro s R h E
    obtain ⟨v, R', E', h2, -⟩ := step (m * (43 * SevenStartEnds.size δ w.1) + 43 * SevenStartEnds.size δ w.1) s R (by convert E using 1; ring)
    push_cast at h
    exact ih v R' (by linarith) (by convert E' using 1; ring)

/-- **All followers at rest on their rows, both leaders near their ends, `Apart`**: over in time. -/
theorem rowed_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (P' : Two r α c b' i' g') (R : Rowed r α c b b' l l' H s)
    (hE : r.EpochsBetween (rowedEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) s T) : False := by
  have D := O.duo
  have ρ0 := D.step_pos
  unfold rowedEpochs at hE
  by_cases h1 : 0 < offs b (tgt r α c s l).1 ∨ 0 < offs b' (tgt r α c s l').1
  · exact R.out_ends O hB hN hJ A P P' h1 (epochs_fewer hE (by omega))
  rw [not_or] at h1
  have k1 := (R.lead.2.resolve_right fun h => h1.1 h.1).fall_le D
  have k2 := (R.lead'.2.resolve_right fun h => h1.2 h.1).fall_le D.symm
  refine Rowed.count n8 O hB hN hJ A P P' _ s R ?_ hE
  have := (div_le_iff₀ ρ0).1 (Nat.le_ceil (4 / 3 / (δ / α)))
  linarith

/-! ## 3. `l'` has left the ray of the farthest follower -/

theorem way_offs (hb : b ≠ 0) (S : ℝ × ℝ) (y : ℝ) : offs b (onWay b H S y).1 = y * offs b S.1 := by
  unfold onWay
  rw [SevenReturns.offs_end hb, SevenReturns.offs_end hb]; ring

theorem way_depth (S : ℝ × ℝ) (y : ℝ) : H - (onWay b H S y).2 = y * (H - S.2) := by unfold onWay; ring

/-- **`z` is the farthest follower of the half of `b`.** -/
structure Farthest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (z : Fin w.1.n) : Prop where
  foll : Fo r α c z
  own : Own b (plc r α c 0 z).1
  top : ∀ q, Fo r α c q → Own b (plc r α c 0 q).1 → |(plc r α c 0 q).1 - b| ≤ |(plc r α c 0 z).1 - b|

/-- **The rays are in order**: the ray for a follower farther out is not flatter. -/
theorem pt_cross (D : Duo r α c e b b' l l') (F : Farthest r α c b z) (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1) :
    (H - (point r α c b H f).2) * -offs b (point r α c b H z).1 ≤ -offs b (point r α c b H f).1 * (H - (point r α c b H z).2) := by
  have col : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c 0 j).1 := fun {j} hj => ⟨e j, (e j).isLt, Settle.inner_at D.n5 (D.cells 0) hj⟩
  obtain ⟨a, a1, a2, a3, a4⟩ := SevenLastPairLost.sig_polar D.n5 D.even (D.lead 0).1 (col hf) of hf.foll (palette w.1.col).card
  obtain ⟨d, d1, d2, d3, d4⟩ := SevenLastPairLost.sig_polar D.n5 D.even (D.lead 0).1 (col F.foll) F.own F.foll.foll (palette w.1.col).card
  have kf := rk_pos (mem_palette w.1.col f)
  have kf' := rk_le (palette w.1.col) (w.1.col f)
  have kz := rk_pos (mem_palette w.1.col z)
  have kz' := rk_le (palette w.1.col) (w.1.col z)
  obtain ⟨e1, e2⟩ := (a4 (rk (palette w.1.col) (w.1.col f))).2 kf kf' H
  obtain ⟨e3, e4⟩ := (d4 (rk (palette w.1.col) (w.1.col z))).2 kz kz' H
  obtain ⟨t1, t2⟩ := theta_mem a1 a2 kf kf'
  obtain ⟨t3, t4⟩ := theta_mem d1 d2 kz kz'
  have le : theta w.1.n (palette w.1.col).card a (rk (palette w.1.col) (w.1.col f)) ≤ theta w.1.n (palette w.1.col).card d (rk (palette w.1.col) (w.1.col z)) := by
    have h := F.top f hf of
    rw [a3, d3] at h
    have h : a ≤ d := by exact_mod_cast h
    rcases h.eq_or_lt with rfl | h
    · have : f = z := by
        have tm : ∀ j, Fo r α c j → (plc r α c 0 j).1 = (plc r α c 0 j).1 := fun _ _ => rfl
        have h1 := dist_one D.even (D.lead 0).1 (col hf) (col F.foll) (a3.trans d3.symm)
        rw [Settle.inner_at D.n5 (D.cells 0) hf, Settle.inner_at D.n5 (D.cells 0) F.foll] at h1
        have : ((e f : ℕ) : ℝ) = (e z : ℕ) := by linarith
        exact e.injective (Fin.ext (by exact_mod_cast this))
      rw [this]
    · unfold theta
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h' : (a : ℝ) + 1 ≤ d := by exact_mod_cast h
      have k1 : ((rk (palette w.1.col) (w.1.col f) : ℕ) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast kf'
      have k2 : (0 : ℝ) ≤ (rk (palette w.1.col) (w.1.col z) : ℕ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) (palette w.1.col).card)]
  have s0 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 le) (by linarith)
  rw [Real.sin_sub] at s0
  have e1 : offs b (point r α c b H f).1 = _ := e1
  have e2 : H - (point r α c b H f).2 = _ := e2
  have e3 : offs b (point r α c b H z).1 = _ := e3
  have e4 : H - (point r α c b H z).2 = _ := e4
  rw [e1, e2, e3, e4]
  linarith

/-- **Past the ray for `z`**: not outside, less than `1/3` from the end, and strictly steeper under the end than the ray for `z`. -/
def Beyond (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (z : Fin w.1.n) (x : ℝ × ℝ) : Prop :=
  (offs b x.1 ≤ 0 ∧ offs b x.1 ^ 2 + (H - x.2) ^ 2 < 1 / 9) ∧ -offs b x.1 * (H - (point r α c b H z).2) < (H - x.2) * -offs b (point r α c b H z).1

theorem Beyond.under (N : Beyond r α c b H z x) (D : Duo r α c e b b' l l') (F : Farthest r α c b z) : x.2 < H := by
  obtain ⟨h1, h2, -⟩ := pt_facts (H := H) D F.foll F.own
  obtain ⟨⟨a1, -⟩, a3⟩ := N
  by_contra h
  nlinarith [mul_nonneg (neg_nonneg.2 a1) (sub_nonneg.2 h2.le), mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (neg_nonneg.2 h1.le)]

theorem Beyond.nook (N : Beyond r α c b H z x) (D : Duo r α c e b b' l l') (F : Farthest r α c b z) : Nook r α c b H x := ⟨⟨N.1.1, (N.under D F).le⟩, .inl N.1.2⟩

/-- A place past the ray for `z` is on no ray. -/
theorem Beyond.ray (N : Beyond r α c b H z x) (D : Duo r α c e b b' l l') (F : Farthest r α c b z) (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1) (y0 : 0 ≤ y) :
    x ≠ onWay b H (point r α c b H f) y := by
  intro h
  have a3 := N.2
  rw [h, way_offs D.b0, way_depth] at a3
  nlinarith [mul_le_mul_of_nonneg_left (pt_cross (H := H) D F hf of) y0]

theorem Beyond.mix (h1 : Beyond r α c b H z x) (h2 : Beyond r α c b H z x') (D : Duo r α c e b b' l l') (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : Beyond r α c b H z (partWay x x' γ) := by
  have o : offs b (partWay x x' γ).1 = offs b x.1 + γ * (offs b x'.1 - offs b x.1) := offs_mix D.b0 _ _ _
  have v : (partWay x x' γ).2 = x.2 + γ * (x'.2 - x.2) := rfl
  rcases g0.eq_or_lt with rfl | c0
  · rw [SevenRowGroups.part_zero]; exact h1
  have c1 := sub_nonneg.2 g1
  obtain ⟨⟨a1, a2⟩, a3⟩ := h1
  obtain ⟨⟨d1, d2⟩, d3⟩ := h2
  refine ⟨⟨by rw [o]; nlinarith, ?_⟩, ?_⟩
  · have key : offs b (partWay x x' γ).1 ^ 2 + (H - (partWay x x' γ).2) ^ 2 = (1 - γ) * (offs b x.1 ^ 2 + (H - x.2) ^ 2) + γ * (offs b x'.1 ^ 2 + (H - x'.2) ^ 2) -
        γ * (1 - γ) * ((offs b x'.1 - offs b x.1) ^ 2 + (x'.2 - x.2) ^ 2) := by rw [o, v]; ring
    rw [key]
    nlinarith [mul_nonneg (mul_nonneg g0 c1) (add_nonneg (sq_nonneg (offs b x'.1 - offs b x.1)) (sq_nonneg (x'.2 - x.2))), mul_lt_mul_of_pos_left d2 c0, mul_le_mul_of_nonneg_left a2.le c1]
  · rw [o, v]
    nlinarith [mul_lt_mul_of_pos_left d3 c0, mul_le_mul_of_nonneg_left a3.le c1]

/-- Straight outwards: still past the ray, or outside. -/
theorem Beyond.out (N : Beyond r α c b H z x) (D : Duo r α c e b b' l l') (F : Farthest r α c b z) (h1 : offs b x.1 ≤ offs b x'.1) (h2 : x'.2 = x.2) :
    Beyond r α c b H z x' ∨ (0 < offs b x'.1 ∧ x'.2 = x.2) := by
  rcases lt_or_ge 0 (offs b x'.1) with o | o
  · exact .inr ⟨o, h2⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := N
  have k := (pt_facts (H := H) D F.foll F.own).2.1
  refine .inl ⟨⟨o, by rw [h2]; nlinarith⟩, ?_⟩
  rw [h2]; nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 k.le)]

/-- **From the ray for `z` strictly outwards**: past the ray, or outside. -/
theorem beyond_ray (D : Duo r α c e b b' l l') (F : Farthest r α c b z) (y0 : 0 ≤ y) (y1 : y ≤ 1) (hx : x = onWay b H (point r α c b H z) y) (h1 : offs b x.1 < offs b x'.1) (h2 : x'.2 = x.2) :
    Beyond r α c b H z x' ∨ (0 < offs b x'.1 ∧ x'.2 = x.2) := by
  rcases lt_or_ge 0 (offs b x'.1) with o | o
  · exact .inr ⟨o, h2⟩
  obtain ⟨p1, p2, -, p4⟩ := pt_facts (H := H) D F.foll F.own
  have e1 : offs b x.1 = y * offs b (point r α c b H z).1 := by rw [hx]; exact way_offs D.b0 _ _
  have e2 : H - x.2 = y * (H - (point r α c b H z).2) := by rw [hx]; exact way_depth _ _
  have rad : offs b x.1 ^ 2 + (H - x.2) ^ 2 ≤ 1 / 9 := by
    rw [e1, e2]
    have : (y * offs b (point r α c b H z).1) ^ 2 + (y * (H - (point r α c b H z).2)) ^ 2 = y ^ 2 * (1 / 9) := by rw [← p4]; ring
    rw [this]; nlinarith
  refine .inl ⟨⟨o, by rw [h2]; nlinarith⟩, ?_⟩
  rw [h2, e2]
  nlinarith [mul_lt_mul_of_pos_right h1 (sub_pos.2 p2)]

/-- **What does not change while `l'` is away from its end**: `i`, `g` and all followers of the half of `l'` but `z` are on their rows; nobody is or goes under its row, and who is on its row rests; `l` is in its nook, or is sent straight outside.
`mid`: a follower of the half of `l` that is off its row is more than `1/4` over it, place and target; or `l` is under `H`, place and target.  `hold`: if `l` is at the signal point for a follower off its row, it is not sent up to `H`. -/
structure Keel (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l i g z : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  low : (plc r α c t i).2 = rowOf w.1.col H i ∧ (plc r α c t g).2 = rowOf w.1.col H g
  foll : ∀ q, Fo r α c q → rowOf w.1.col H q ≤ (plc r α c t q).2 ∧ rowOf w.1.col H q ≤ (tgt r α c t q).2 ∧ ((plc r α c t q).2 = rowOf w.1.col H q → (tgt r α c t q).2 = rowOf w.1.col H q)
  mid : ∀ q, Fo r α c q → Own b (plc r α c 0 q).1 → (plc r α c t q).2 ≠ rowOf w.1.col H q →
    (rowOf w.1.col H q + 1 / 4 < (plc r α c t q).2 ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2) ∨ ((plc r α c t l).2 < H ∧ (tgt r α c t l).2 < H)
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  hold : ∀ q, Fo r α c q → Own b (plc r α c 0 q).1 → (plc r α c t q).2 ≠ rowOf w.1.col H q → plc r α c t l = point r α c b H q → (tgt r α c t l).2 < H
  far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → q ≠ z → (plc r α c t q).2 = rowOf w.1.col H q

/-- **`l'` has left the ray for `z`**: `Keel`, and `l'` is past this ray, or is sent straight outside from there. -/
structure Fled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i g z : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop extends Keel r α c b b' l i g z H t where
  past : Beyond r α c b' H z (plc r α c t l') ∧ (Beyond r α c b' H z (tgt r α c t l') ∨ (0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = (plc r α c t l').2))

theorem Fled.team (R : Fled r α c b b' l l' i g z H t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D R.lead.1.1.1 R.past.1.1.1

/-- All followers on their rows: the state of the last section. -/
theorem Fled.rowed (R : Fled r α c b b' l l' i g z H t) (D : Duo r α c e b b' l l') (F : Farthest r α c b' z) (h : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col H f) : Rowed r α c b b' l l' H t :=
  ⟨fun f hf => ⟨h f hf, (R.foll f hf).2.2 (h f hf)⟩, R.lead, R.past.1.nook D.symm F, R.past.2.imp (fun k => k.nook D.symm F) id⟩

/-- **Where a leader `q` not lower than `H - 1/3` is in a final view of `p`**: at `H`; or some follower is exactly `1/4` off its row, with the colour of `q` if `q ≠ p`; or all followers are on their rows. -/
theorem final_place {a : Fin w.1.m} (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p) (hq : Leads (plc r α c t) y q) (ha : a ∈ palette w.1.col)
    (hF : InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) H) (hi : H - 1 / 3 ≤ (plc r α c t q).2) :
    (plc r α c t q).2 = H ∨ (∃ f, Fo r α c f ∧ |(plc r α c t f).2 - rowOf w.1.col H f| = 1 / 4 ∧ (q ≠ p → w.1.col f = w.1.col q)) ∨ ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col H f := by
  have fo : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Fo r α c j ∧ j ≠ p := fun h => ⟨D.inner 0 (SevenLooseHalt.inner_of tm h), SevenLooseHalt.ne_of tm h hp⟩
  rcases hF.2 y hq.1 (plc r α c t q, if q = p then a else w.1.col q) (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩) hq.2 with ⟨-, -, h⟩ | h | ⟨-, -, -, v, hv, hf, hc, -, h⟩ | ⟨h, -⟩
  · exfalso
    have h : (plc r α c t q).2 = row H (rk (palette w.1.col) (if q = p then a else w.1.col q)) := h
    have hm : (if q = p then a else w.1.col q) ∈ palette w.1.col := by split_ifs; exacts [ha, mem_palette w.1.col q]
    have : (1 : ℝ) ≤ (rk (palette w.1.col) (if q = p then a else w.1.col q) : ℕ) := by exact_mod_cast rk_pos hm
    unfold row at h; linarith
  · exact .inl (congrArg Prod.snd h)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨fj, jp⟩ := fo hf
    simp only [ite_eq_right jp] at hc h
    exact .inr (.inl ⟨j, fj, h, fun k => by rw [ite_eq_right k] at hc; exact hc⟩)
  · refine .inr (.inr fun f hf => ?_)
    have ff := (D.inner t hf).foll
    exact h _ (SevenSeenInside.mem_seenBy (SevenLooseHalt.ne_of tm ff hp)) ff

/-- **A good view of a leader has all followers on their rows.** -/
theorem Fled.view (R : Fled r α c b b' l l' i g z H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : Twain r α c b i g) (F : Farthest r α c b' z) (hp : Leads (plc r α c t) β p)
    (hS : Snd w.1.col (plc r α c t) p) : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col H f := by
  have tm := R.team D
  have un := R.past.1.under D.symm F
  have hi' := (R.past.1.nook D.symm F).high D.symm
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · exfalso
    have S := (SevenSeenService.serve_of tm hp hI).1
    obtain rfl := serve_level D tm P R.low.1 R.low.2 ⟨R.lead.1.high D, R.lead.1.1.2⟩ S
    obtain ⟨f, hf, of, s, -, s0, -, -, -, ex, -⟩ := S.lead b' l' (D.lead' t)
    have ff : Fo r α c f := D.inner 0 (SevenLooseHalt.inner_of tm hf)
    exact R.past.1.ray D.symm F ff (by rw [← D.column t ff]; exact of) s0 (by rw [ex, pt_eq D.symm ff rfl])
  · obtain rfl := final_level D A tm P R.low.1 R.low.2 hp hF
    by_contra no
    push Not at no
    obtain ⟨f, hf, hne⟩ := no
    have up : ¬ (plc r α c t f).2 < rowOf w.1.col X f := not_lt.2 (R.foll f hf).1
    obtain ⟨-, -, hd⟩ := off_lead D A tm hp hF hf hne
    have hd := (hd.resolve_left fun h => up h.1).2
    rcases final_place D tm hp (D.lead' t) ha hF hi' with h | ⟨j, hj, h1, h2⟩ | h
    · exact un.ne h
    · by_cases pl : l' = p
      swap
      · exact A.2 j hj ((h2 pl).trans (SevenLastHomeOutHalf.lead_col D A (D.lead' t)))
      subst pl
      have jf : j = f := off_one D A tm hp hF hj (fun k => by rw [k, sub_self, abs_zero] at h1; norm_num at h1) hf hne
      subst jf
      obtain rfl : β = b' := wide_unique D.n5 hp.1 (D.lead' t).1 hp.2 (D.lead' t).2
      have oj : Own b (plc r α c 0 j).1 := (SevenLevels.own_or (D.lead 0).1 D.b0 (D.lead' 0).1 D.ne.symm _).resolve_right fun k => hd (by rw [D.column t hj]; exact k)
      rcases R.mid j hj oj hne with ⟨k, -⟩ | ⟨k, -⟩
      · rw [abs_of_pos (by linarith)] at h1; linarith
      rcases final_place D tm hp (D.lead t) ha hF (R.lead.1.high D) with h | ⟨q, hq, -, h2⟩ | h
      · exact k.ne h
      · exact A.2 q hq (h2 (lead_ne D))
      · exact hne (h j hj)
    · exact hne (h f hf)

/-- **One look of a follower**: it stays; or it is of the half of `l`, obeys `l` and stays not under its row; or it reads a final phase and is, and stays, more than `1/4` over its row. -/
theorem Fled.foll_look (R : Fled r α c b b' l l' i g z H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b' j₁ j₂ j₃) (F : Farthest r α c b' z)
    (hq : Fo r α c q) (hl : r.Looks t q) : (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨
    ((Own b (plc r α c 0 q).1 ∧ plc r α c t l = point r α c b H q) ∧ rowOf w.1.col H q ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∨
    (rowOf w.1.col H q + 1 / 4 < (plc r α c t q).2 ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c (t + 1) q).2) := by
  have D := O.duo
  have tm := R.team D
  have hH := hue_home D P R.low.1 R.low.2
  have lows : ∀ {j}, j = i ∨ j = g → (plc r α c t j).2 = rowOf w.1.col H j := by rintro j (rfl | rfl); exacts [R.low.1, R.low.2]
  have fin : ∀ X, (∀ f, f ≠ q → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) → |(plc r α c t q).2 - rowOf w.1.col X l| ≤ 1 / 4 → |(tgt r α c (t + 1) q).2 - rowOf w.1.col X l| ≤ 1 / 4 →
      (rowOf w.1.col H q + 1 / 4 < (plc r α c t q).2 ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c (t + 1) q).2) := fun X oth h1 h2 => by
    obtain ⟨j, hj, jq⟩ := P.other q
    have hX : X = H := by linarith [rowOf_sub (w := w) H X j, oth j jq (P.foll hj).1, lows hj]
    subst hX
    have h3 := SevenLastHomeOutHalf.leadRow_far A hq X
    have h4 := (R.foll q hq).1
    unfold SevenLastHomeOutHalf.leadRow at h3
    unfold rowOf at h1 h2 h3 h4 ⊢
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h2
    rcases le_abs'.1 h3 with h3 | h3
    · exact ⟨by linarith, by linarith⟩
    · linarith
  rcases SevenLevels.own_or (D.lead 0).1 D.b0 (D.lead' 0).1 D.ne.symm (plc r α c 0 q).1 with oq | oq
  · rcases foll_see O ht A tm hq oq hH hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z1, z2⟩ | ⟨X, oth, h1, h2⟩
    · exact .inl h
    · obtain ⟨j, hj, jq⟩ := P.other q
      have hX : Ξ = H := level_eq (.inr (lows hj)) (oth j (P.foll hj).1 (P.foll hj).2 jq) (by linarith [R.lead.1.high D]) (by linarith [R.lead.1.1.2])
      subst hX
      obtain ⟨h, rfl⟩ := R.lead.1.sig D tm hq oq k1 k2 hs
      exact .inr (.inl ⟨⟨oq, h⟩, z1, z2⟩)
    · exact .inr (.inr (fin X oth h1 h2))
  · rcases foll_see O.symm ht (SevenLastHomeOutHalf.apart_symm A) tm hq oq hH hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, -⟩ | ⟨X, oth, h1, h2⟩
    · exact .inl h
    · exfalso
      have N := R.past.1.nook D.symm F
      obtain ⟨j, fj, oj, jq, jz⟩ : ∃ j, Fo r α c j ∧ Own b' (plc r α c 0 j).1 ∧ j ≠ q ∧ j ≠ z := by
        obtain ⟨⟨f1, f2, f3⟩, ⟨o1, o2, o3⟩, ⟨n1, n2, n3⟩, -⟩ := C
        by_cases a1 : j₁ = q ∨ j₁ = z
        · by_cases a2 : j₂ = q ∨ j₂ = z
          · refine ⟨j₃, f3, o3, ?_, ?_⟩ <;> rintro rfl <;> rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> simp_all
          · rw [not_or] at a2; exact ⟨j₂, f2, o2, a2⟩
        · rw [not_or] at a1; exact ⟨j₁, f1, o1, a1⟩
      have hX : Ξ = H := level_eq (.inr (R.far j fj oj jz)) (oth j fj oj jq) (by linarith [N.high D.symm]) (by linarith [N.1.2])
      subst hX
      have cc := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) hq⟩ oq hq.foll k1 k2).2.2.2
      rw [← hs] at cc
      exact R.past.1.1.2.ne cc
    · have k : rowOf w.1.col X l' = rowOf w.1.col X l := by unfold rowOf; rw [← A.1]
      rw [k] at h1 h2
      exact .inr (.inr (fin X oth h1 h2))

/-- A part of the way in the nook that is a full `1/3` from the end is one of its two ends. -/
theorem Nook.rim (h1 : Nook r α c b H x) (h2 : Nook r α c b H x') (D : Duo r α c e b b' l l') (hq : Fo r α c q) (oq : Own b (plc r α c 0 q).1) (g0 : 0 ≤ γ) (g1 : γ ≤ 1)
    (h : partWay x x' γ = point r α c b H q) : x = point r α c b H q ∨ x' = point r α c b H q := by
  have o : offs b (partWay x x' γ).1 = offs b x.1 + γ * (offs b x'.1 - offs b x.1) := offs_mix D.b0 _ _ _
  have v : (partWay x x' γ).2 = x.2 + γ * (x'.2 - x.2) := rfl
  rcases g0.eq_or_lt with rfl | c0
  · rw [SevenRowGroups.part_zero] at h; exact .inl h
  rcases g1.eq_or_lt with rfl | c1
  · have : partWay x x' 1 = x' := by unfold partWay; exact Prod.ext (by simp) (by simp)
    rw [this] at h; exact .inr h
  have cc := (pt_facts (H := H) D hq oq).2.2.2
  rw [← h, o, v] at cc
  have m1 := h1.disc D
  have m2 := h2.disc D
  have m3 := mul_pos c0 (sub_pos.2 c1)
  have n1 := sq_nonneg (offs b x'.1 - offs b x.1)
  have n2 := sq_nonneg (x'.2 - x.2)
  have m4 : γ * (1 - γ) * ((offs b x'.1 - offs b x.1) ^ 2 + (x'.2 - x.2) ^ 2) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left m2 g0, mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 g1)]
  have m5 : (offs b x'.1 - offs b x.1) ^ 2 + (x'.2 - x.2) ^ 2 ≤ 0 := by
    by_contra k; exact absurd m4 (not_le.2 (mul_pos m3 (not_le.1 k)))
  have q1 : offs b x'.1 = offs b x.1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have q2 : x'.2 = x.2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have : x' = x := Prod.ext (offs_inj D.b0 q1) q2
  rw [this, mix_self] at h; exact .inl h

/-- **One move**: `Keel` lasts, if `l` is not outside after it. -/
theorem Keel.move (R : Keel r α c b b' l i g z H t) (D : Duo r α c e b b' l l') (P : Twain r α c b i g) {γ : Fin w.1.n → ℝ} (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1)
    (hx : plc r α c (t + 1) = fun j => partWay (plc r α c t j) (tgt r α c t j) (γ j)) (hy : tgt r α c (t + 1) = tgt r α c t) :
    (At r α c (rowOf w.1.col H g) (t + 1) g ∧ SevenLastHomeOutPithMeets.High b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l)) ∧
      (Keel r α c b b' l i g z H (t + 1) ∨ (0 < offs b (plc r α c (t + 1) l).1 ∧ 0 < offs b (tgt r α c (t + 1) l).1)) := by
  have hx2 : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [hx]; rfl
  have hx1 : ∀ j, plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) (γ j) := fun j => by rw [hx]
  have rest : ∀ {q}, Fo r α c q → (plc r α c t q).2 = rowOf w.1.col H q → (plc r α c (t + 1) q).2 = rowOf w.1.col H q := fun {q} hq h => by rw [hx2, (R.foll q hq).2.2 h, h]; ring
  have was : ∀ {q}, Fo r α c q → (plc r α c (t + 1) q).2 ≠ rowOf w.1.col H q → (plc r α c t q).2 ≠ rowOf w.1.col H q := fun hq h k => h (rest hq k)
  have rg : At r α c (rowOf w.1.col H g) (t + 1) g := ⟨rest P.two.foll.2 R.low.2, by rw [hy]; exact (R.foll g P.two.foll.2).2.2 R.low.2⟩
  have L := R.lead.mix D (hγ l).1 (hγ l).2
  rw [← hx1] at L
  refine ⟨⟨rg, by rw [hy]; rcases L with h | ⟨-, -, h⟩; exacts [h.high D, h]⟩, ?_⟩
  rcases L with L | ⟨o1, o2, -⟩
  swap
  · exact .inr ⟨o1, by rw [hy]; exact o2⟩
  left
  refine ⟨⟨rest P.two.foll.1 R.low.1, rg.1⟩, fun q hq => ?_, fun q hq oq h => ?_, by rw [hy]; exact L, fun q hq oq h k => ?_, fun q hq oq qz => rest hq (R.far q hq oq qz)⟩
  · obtain ⟨f1, f2, f3⟩ := R.foll q hq
    obtain ⟨g0, g1⟩ := hγ q
    rw [hy, hx2]
    refine ⟨mix_ge g0 g1 f1 f2, f2, fun k => ?_⟩
    by_contra ne
    have f2' := lt_of_le_of_ne f2 (Ne.symm ne)
    have f1' := lt_of_le_of_ne f1 fun k => ne (f3 k.symm)
    have := mix_ge g0 g1 (min_le_left (plc r α c t q).2 (tgt r α c t q).2) (min_le_right _ _)
    linarith [lt_min f1' f2']
  · obtain ⟨g0, g1⟩ := hγ q
    obtain ⟨d0, d1⟩ := hγ l
    rw [hy, hx2, hx2]
    rcases R.mid q hq oq (was hq h) with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · refine .inl ⟨?_, k2⟩
      have := mix_ge g0 g1 (min_le_left (plc r α c t q).2 (tgt r α c t q).2) (min_le_right _ _)
      linarith [lt_min k1 k2]
    · refine .inr ⟨?_, k2⟩
      rcases d0.eq_or_lt with d | d
      · rw [← d]; linarith
      · nlinarith [mul_lt_mul_of_pos_left k2 d, mul_le_mul_of_nonneg_left k1.le (sub_nonneg.2 d1)]
  · rw [hy]
    have pt := (pt_facts (H := H) D hq oq).2.1
    rcases R.lead with ⟨h1, h2 | ⟨-, h2⟩⟩
    · rcases h1.rim h2 D hq oq (hγ l).1 (hγ l).2 (by rw [← hx1]; exact k) with k | k
      · exact R.hold q hq oq (was hq h) k
      · rw [k]; exact pt
    · have : (plc r α c (t + 1) l).2 = (plc r α c t l).2 := by rw [hx2, h2]; ring
      rw [h2, ← this, k]; exact pt

/-- **One event, while somebody is off its row**: `l'` stays away from its rays, or a leader is outside. -/
theorem Fled.next (R : Fled r α c b b' l l' i g z H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b' j₁ j₂ j₃)
    (F : Farthest r α c b' z) (no : ¬ ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col H f) :
    Fled r α c b b' l l' i g z H (t + 1) ∨ Gone r α c b b' l l' g H (t + 1) ∨ Gone r α c b' b l' l g H (t + 1) := by
  have D := O.duo
  have tm := R.team D
  have hH := hue_home D P R.low.1 R.low.2
  have ll := lead_ne D
  have N' := R.past.1.nook D.symm F
  have hgi := D.inner t P.two.foll.2
  have lowg := rowOf_le w.1.col H g
  have nl : ∀ {q}, Fo r α c q → q ≠ l := fun {q} h k => h b (D.lead 0).1 (k ▸ (D.lead 0).2)
  have nl' : ∀ {q}, Fo r α c q → q ≠ l' := fun {q} h k => h b' (D.lead' 0).1 (k ▸ (D.lead' 0).2)
  rcases SevenLastCaseOne.event D t with ⟨p, hp, hy, hx, hoth⟩ | ⟨γ, hγ, hx, hy⟩
  · -- one look
    left
    have hT := (D.look hp).2.2
    have dark : ∀ {β}, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := fun hl hS => no (R.view D A P F hl hS)
    by_cases pl : p = l
    · subst pl
      have o : offs b (plc r α c t p).1 < 2 / 5 := by linarith [R.lead.1.1.1]
      obtain ⟨m1, m2⟩ := bad_level D.n5 (D.lead t) D.b0 hT hH (O.no_wait ht) (dark (D.lead t)) o hgi (by rw [R.low.2]; linarith [R.lead.1.high D])
      refine ⟨⟨by rw [hx]; exact R.low, fun q hq => by rw [hx, hoth q (nl hq)]; exact R.foll q hq, fun q hq oq h => ?_, by rw [hx]; exact ⟨R.lead.1, R.lead.1.out D m1 m2⟩,
        fun q hq oq h k => ?_, by rw [hx]; exact R.far⟩, by rw [hx, hoth l' ll.symm]; exact R.past⟩
      · rw [hx] at h ⊢
        rw [hoth q (nl hq), m2]
        exact (R.mid q hq oq h).imp id fun h => ⟨h.1, h.1⟩
      · rw [hx] at k; rw [m2, k]; exact (pt_facts D hq oq).2.1
    have el : tgt r α c (t + 1) l = tgt r α c t l := hoth l (Ne.symm pl)
    by_cases pl' : p = l'
    · subst pl'
      have o : offs b' (plc r α c t p).1 < 2 / 5 := by linarith [N'.1.1]
      obtain ⟨m1, m2⟩ := bad_level D.n5 (D.lead' t) D.b0' hT hH (O.no_wait ht) (dark (D.lead' t)) o hgi (by rw [R.low.2]; linarith [N'.high D.symm])
      exact ⟨⟨by rw [hx]; exact R.low, fun q hq => by rw [hx, hoth q (nl' hq)]; exact R.foll q hq, fun q hq => by rw [hx, el, hoth q (nl' hq)]; exact R.mid q hq, by rw [hx, el]; exact R.lead,
        by rw [hx, el]; exact R.hold, by rw [hx]; exact R.far⟩, by rw [hx]; exact ⟨R.past.1, R.past.1.out D.symm F m1 m2⟩⟩
    have fp := foll_of D pl pl'
    have see := R.foll_look O ht A P C F fp hp
    obtain ⟨f1, f2, f3⟩ := R.foll p fp
    refine ⟨⟨by rw [hx]; exact R.low, fun q hq => ?_, fun q hq oq h => ?_, by rw [hx, el]; exact R.lead, by rw [hx, el]; exact R.hold, by rw [hx]; exact R.far⟩, by rw [hx, hoth l' (Ne.symm pl')]; exact R.past⟩
    · by_cases qp : q = p
      · subst qp
        rw [hx]
        rcases see with h | ⟨-, h1, h2⟩ | ⟨h1, h2⟩
        · rw [h]; exact ⟨f1, f1, id⟩
        · exact ⟨f1, h1, fun k => le_antisymm (h2.trans k.le) h1⟩
        · exact ⟨f1, by linarith, fun k => by linarith⟩
      · rw [hx, hoth q qp]; exact R.foll q hq
    · rw [hx] at h ⊢
      rw [el]
      by_cases qp : q = p
      · subst qp
        rcases see with k | ⟨⟨-, k⟩, -⟩ | k
        · rw [k]; exact (R.mid q hq oq h).imp (fun h => ⟨h.1, h.1⟩) id
        · exact .inr ⟨by rw [k]; exact (pt_facts D hq oq).2.1, R.hold q hq oq h k⟩
        · exact .inl k
      · rw [hoth q qp]; exact R.mid q hq oq h
  · -- everybody goes a part of its way
    have hx2 : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [hx]; rfl
    have hx1 : ∀ j, plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) (γ j) := fun j => by rw [hx]
    obtain ⟨⟨rg, hi⟩, K⟩ := R.toKeel.move D P hγ hx hy
    have L' : (Beyond r α c b' H z (plc r α c (t + 1) l') ∧ (Beyond r α c b' H z (tgt r α c t l') ∨ (0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = (plc r α c (t + 1) l').2))) ∨
        (0 < offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c t l').1) := by
      obtain ⟨g0, g1⟩ := hγ l'
      rcases R.past with ⟨h1, h2 | ⟨h2, h3⟩⟩
      · rw [hx1]; exact .inl ⟨h1.mix h2 D.symm g0 g1, .inl h2⟩
      · have v : (plc r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [hx2, h3]; ring
        have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ l' * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [hx1]; exact offs_mix D.b0' _ _ _
        rcases h1.out D.symm F (x' := plc r α c (t + 1) l') (by rw [o]; nlinarith [h1.1.1]) v with h | ⟨h, -⟩
        · exact .inl ⟨h, .inr ⟨h2, h3.trans v.symm⟩⟩
        · exact .inr ⟨h, h2⟩
    have M' : Lair r α c b' H (plc r α c t l') (tgt r α c t l') := ⟨N', R.past.2.imp (fun k => k.nook D.symm F) id⟩
    have M'' := M'.mix D.symm (hγ l').1 (hγ l').2
    rw [← hx1] at M''
    have hi' : SevenLastHomeOutPithMeets.High b' H (plc r α c (t + 1) l') (tgt r α c (t + 1) l') := by
      rw [hy]; rcases M'' with h | ⟨-, -, h⟩
      exacts [h.high D.symm, h]
    rcases K with K | ⟨o1, o2⟩
    swap
    · exact .inr (.inr ⟨⟨o1, o2⟩, ⟨hi', hi⟩, rg⟩)
    rcases L' with L' | ⟨o1, o2⟩
    · exact .inl ⟨K, by rw [hy]; exact L'⟩
    · exact .inr (.inl ⟨⟨o1, by rw [hy]; exact o2⟩, ⟨hi, hi'⟩, rg⟩)

/-- The epochs of `fled_ends`. -/
def fledEpochs (J N S : ℕ) (ρ : ℝ) : ℕ := goneEpochs J N + rowedEpochs J N S ρ

/-- **Once `l'` has left the ray for the farthest follower, it does not come back before all followers are on their rows**; then the number falls.  Over in time. -/
theorem fled_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (F : Farthest r α c b' z) (R : Fled r α c b b' l l' i g z H s)
    (hE : r.EpochsBetween (fledEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) s T) : False := by
  have D := O.duo
  obtain ⟨j₁, j₂, j₃, C⟩ := SevenLastHomeOutCalled.trio_ex D n8
  have P' : Two r α c b' j₁ j₂ := ⟨⟨C.foll.1, C.foll.2.1⟩, ⟨C.own.1, C.own.2.1⟩, C.ne.1⟩
  obtain ⟨u, E, hE⟩ := epochs_add _ hE
  have uT := epochs_le hE
  have hG : r.EpochsBetween (goneEpochs J N) u T := epochs_fewer hE (by unfold rowedEpochs; omega)
  have all : ∀ τ, s ≤ τ → τ ≤ u → Fled r α c b b' l l' i g z H τ ∧ ¬ ∀ f, Fo r α c f → (plc r α c τ f).2 = rowOf w.1.col H f := by
    have stop : ∀ {τ}, τ ≤ u → Fled r α c b b' l l' i g z H τ → ¬ ∀ f, Fo r α c f → (plc r α c τ f).2 = rowOf w.1.col H f := fun hu R h =>
      rowed_ends n8 O hB hN hJ A P P' (R.rowed D F h) (epochs_earlier hu hE)
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun h => ⟨R, stop h R⟩
    | succ τ hτ ih =>
      intro hu
      obtain ⟨Rτ, no⟩ := ih (by omega)
      rcases Rτ.next O (by omega) A P C F no with h | G | G
      · exact ⟨h, stop hu h⟩
      · exact (gone_ends O hB hN hJ P.two.foll.2 G (epochs_earlier hu hG)).elim
      · exact (gone_ends O.symm hB.symm hN hJ P.two.foll.2 G (epochs_earlier hu hG)).elim
  unfold goneEpochs at E
  exact SevenLastHomeAlone.blind_over (g := g) (y := rowOf w.1.col H g) (O.mono uT) hB hN hJ P.two.foll.2 (fun τ h1 h2 => hue_home D P (all τ h1 h2).1.low.1 (all τ h1 h2).1.low.2)
    (fun τ h1 h2 _ hS => (all τ h1 h2).2 ((all τ h1 h2).1.view D A P F (D.lead' τ) hS)) (fun τ h1 h2 => ⟨(all τ h1 h2).1.low.2, ((all τ h1 h2).1.foll g P.two.foll.2).2.2 (all τ h1 h2).1.low.2⟩) (epochs_fewer E (by omega))

/-! ## 4. Orderly states: rays, and one half put into another state -/

section state

variable {n m : ℕ} {X₁ Y₁ X₂ Y₂ Y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {H b b' y v : ℝ} {l l' z : Fin n}

theorem sig_col (c : ∀ j, (X₂ j).1 = (X₁ j).1) (f : Fin n) : signalFor col X₂ b H f = signalFor col X₁ b H f := by unfold signalFor; rw [c f]

/-- **Two services that agree on the columns, put together**: the half of `b` from the first, the half of `b'` from the second. -/
theorem graft (three : ∀ β p, Leads X₁ β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (tm : Team X₁ col e) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (half : ∀ f, Foll n (X₁ f).1 → Own b (X₁ f).1 ∨ Own b' (X₁ f).1)
    (S₁ : Serve col X₁ Y₁ H) (O₁ : Ord col X₁ Y₁ H) (S₂ : Serve col X₂ Y₂ H) (O₂ : Ord col X₂ Y₂ H) (c : ∀ j, (X₂ j).1 = (X₁ j).1)
    (h1 : ∀ f, Foll n (X₁ f).1 → Own b (X₁ f).1 → Y f = Y₁ f) (hl : Y l = Y₁ l) (h2 : ∀ f, Foll n (X₁ f).1 → Own b' (X₁ f).1 → X₁ f = X₂ f ∧ Y f = Y₂ f) (hl' : X₁ l' = X₂ l' ∧ Y l' = Y₂ l') :
    Serve col X₁ Y H ∧ Ord col X₁ Y H := by
  have L2 : ∀ {β p}, Leads X₂ β p → Leads X₁ β p := fun h => ⟨h.1, by rw [← c]; exact h.2⟩
  have L1 : ∀ {β p}, Leads X₁ β p → Leads X₂ β p := fun h => ⟨h.1, by rw [c]; exact h.2⟩
  have cl : ∀ {f}, Clear col X₂ b' H f → Clear col X₁ b' H f := fun {f} h f' hf' of' lt => by
    rw [(h2 f' hf' of').1]; exact h f' (by rw [c]; exact hf') (by rw [c]; exact of') (by rw [c, c]; exact lt)
  have oa : ∀ {x}, OrdAt col X₂ b' H x → OrdAt col X₁ b' H x := fun h f hf of s s0 s1 e1 => cl (h f (by rw [c]; exact hf) (by rw [c]; exact of) s s0 s1 (by rw [sig_col c]; exact e1))
  refine ⟨⟨S₁.two, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => ?_⟩
  · rcases half f hf with of | of
    · obtain ⟨k1, k2⟩ := S₁.foll f hf
      rw [h1 f hf of]
      refine ⟨k1, k2.imp id ?_⟩
      rintro ⟨a1, a2, a3, β, p, hp, o, e1, e2⟩
      refine ⟨a1, a2, a3, β, p, hp, o, e1, ?_⟩
      obtain rfl := own_unique hp.1 hb (tm.onCol hf) o of
      rcases three _ _ hp with ⟨-, rfl⟩ | ⟨h, -⟩
      · rw [hl, e2]
      · exact absurd h ne
    · obtain ⟨e1, e2⟩ := h2 f hf of
      obtain ⟨k1, k2⟩ := S₂.foll f (by rw [c]; exact hf)
      rw [← e1, ← e2] at k1 k2
      refine ⟨k1, k2.imp id ?_⟩
      rintro ⟨a1, a2, a3, β, p, hp, o, e3, e4⟩
      refine ⟨a1, a2, a3, β, p, L2 hp, o, ?_, ?_⟩ <;> obtain rfl := own_unique hp.1 hb' (tm.onCol hf) o of <;> rcases three _ _ (L2 hp) with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h.symm ne
      · rw [hl'.1, e3, sig_col c]
      · exact absurd h.symm ne
      · rw [hl'.1, hl'.2, e4]
  · rcases three _ _ hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hl]; exact S₁.lead _ _ hp
    · obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, e2, h3, h4⟩ := S₂.lead _ _ (L1 hp)
      rw [c] at hf of
      rw [← (h2 f hf of).1] at h3 h4
      rw [sig_col c] at e1 e2
      exact ⟨f, hf, of, s, s', s0, s1, s0', s1', by rw [hl'.1, e1], by rw [hl'.2, e2], h3, h4⟩
  · rcases three _ _ hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hl]; exact O₁ _ _ hp
    · rw [hl'.1, hl'.2]; exact ⟨oa (O₂ _ _ (L1 hp)).1, oa (O₂ _ _ (L1 hp)).2⟩

/-- **A follower obeys its leader**, which rests at its signal point: still a service. -/
theorem obey (S : Serve col X₁ Y₁ H) (O : Ord col X₁ Y₁ H) (hl : Leads X₁ b l) (hz : Foll n (X₁ z).1) (oz : Own b (X₁ z).1) (nz : ∀ β p, Leads X₁ β p → p ≠ z) (ex : X₁ l = signalFor col X₁ b H z) (ey : Y₁ l = X₁ l)
    (top : (X₁ z).2 ≤ H) (h1 : rowOf col H z ≤ v) (h2 : v ≤ (X₁ z).2) : Serve col X₁ (Function.update Y₁ z ((X₁ z).1, v)) H ∧ Ord col X₁ (Function.update Y₁ z ((X₁ z).1, v)) H := by
  have k : ∀ {β p}, Leads X₁ β p → Function.update Y₁ z ((X₁ z).1, v) p = Y₁ p := fun hp => Function.update_of_ne (nz _ _ hp) _ _
  refine ⟨⟨S.two, fun f hf => ?_, fun β p hp => by rw [k hp]; exact S.lead β p hp⟩, fun β p hp => by rw [k hp]; exact O β p hp⟩
  by_cases fz : f = z
  · subst fz
    rw [Function.update_self]
    exact ⟨rfl, .inr ⟨h1, h2, top, b, l, hl, oz, ex, by rw [k hl, ey]⟩⟩
  · rw [Function.update_of_ne fz]
    obtain ⟨a1, a2⟩ := S.foll f hf
    refine ⟨a1, a2.imp id ?_⟩
    rintro ⟨b1, b2, b3, β, p, hp, o, e1, e2⟩
    exact ⟨b1, b2, b3, β, p, hp, o, e1, by rw [k hp]; exact e2⟩

/-- **The target of a leader on the ray for `z` is on this ray**, if all other followers of its half are on their rows. -/
theorem aim_ray (h : Team X₁ col e) (C : Service.InOrder col X₁ Y₁ H) (A : Hueless col X₁) (hp : Leads X₁ b l) (hz : Foll n (X₁ z).1) (oz : Own b (X₁ z).1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (ex : X₁ l = onWay b H (signalFor col X₁ b H z) y) (rows : ∀ q, Foll n (X₁ q).1 → Own b (X₁ q).1 → q ≠ z → (X₁ q).2 = rowOf col H q) :
    ∃ y', 0 ≤ y' ∧ y' ≤ 1 ∧ Y₁ l = onWay b H (signalFor col X₁ b H z) y' := by
  have same : ∀ {f s}, Foll n (X₁ f).1 → Own b (X₁ f).1 → 0 ≤ s → s ≤ 1 → X₁ l = onWay b H (signalFor col X₁ b H f) s → f ≠ z → s = 0 := by
    intro f s hf of s0 s1 e1 ne
    by_contra k
    exact ne (ray_one h hp.1 hf of hz oz (lt_of_le_of_ne s0 (Ne.symm k)) s1 y0 y1 (e1.symm.trans ex)).2
  have base : Y₁ l = (b, H) → ∃ y', 0 ≤ y' ∧ y' ≤ 1 ∧ Y₁ l = onWay b H (signalFor col X₁ b H z) y' := fun k => ⟨0, le_rfl, zero_le_one, by rw [k, onWay_zero]⟩
  rcases C.1 with ⟨S, -⟩ | F
  · obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey, h1, -⟩ := S.lead b l hp
    by_cases fz : f = z
    · subst fz; exact ⟨s', s0', s1', ey⟩
    · obtain rfl := same hf of s0 s1 e1 fz
      have : s' = 0 := le_antisymm (not_lt.1 fun k => h1 k (rows f hf of fz)) s0'
      exact base (by rw [ey, this, onWay_zero])
  · rcases F.lead b l hp with ⟨⟨f, hf, c⟩, -⟩ | ⟨-, h2⟩ | ⟨-, -, -, -, -, f, hc, -⟩ | ⟨-, ⟨f, hf, of, s, s', s0, s1, s2, e1, ey⟩ | ⟨-, k1, k2, k3, k4⟩⟩
    · exact absurd c (A f hf b l hp)
    · exact ⟨y, y0, y1, by rw [h2, ex]⟩
    · exact absurd hc.2.1 (A f hc.1 b l hp)
    · by_cases fz : f = z
      · subst fz; exact ⟨s', s0, s1.trans s2, ey⟩
      · obtain rfl := same hf of (s0.trans s1) s2 e1 fz
        exact base (by rw [ey, le_antisymm s1 s0, onWay_zero])
    · obtain ⟨-, -, -, -, -, n6, -⟩ := h.way_facts (col := col) (Ξ := H) hp.1 hz oz y0 y1
      have : y = 0 := n6 (by rw [← ex]; exact k1)
      rw [ex, this, onWay_zero] at k3
      exact base (Prod.ext k2 (le_antisymm k4 k3))

end state

/-- A point of the ray to a signal point is in the nook. -/
theorem ray_nook (D : Duo r α c e b b' l l') (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1) (y0 : 0 ≤ y) (y1 : y ≤ 1) : Nook r α c b H (onWay b H (point r α c b H f) y) := by
  obtain ⟨p1, p2, -, p4⟩ := pt_facts (H := H) D hf of
  have h2 := way_depth (b := b) (H := H) (point r α c b H f) y
  refine ⟨⟨by rw [way_offs D.b0]; nlinarith, by nlinarith⟩, ?_⟩
  rcases y1.eq_or_lt with rfl | y1
  · exact .inr ⟨f, hf, of, onWay_one _ _ _⟩
  · left
    rw [way_offs D.b0, h2]
    have : (y * offs b (point r α c b H f).1) ^ 2 + (y * (H - (point r α c b H f).2)) ^ 2 = y ^ 2 * (1 / 9) := by rw [← p4]; ring
    rw [this]; nlinarith

/-- **The new target of a leader in its nook is in the nook**, in an orderly state. -/
theorem nook_look (D : Duo r α c e b b' l l') {X Y : Fin w.1.n → ℝ × ℝ} (cx : ∀ j, Foll w.1.n (X j).1 → Fo r α c j ∧ (X j).1 = (plc r α c 0 j).1) (C : Service.InOrder w.1.col X Y H) (A : Hueless w.1.col X) (hp : Leads X b l)
    (N : Nook r α c b H (X l)) : Nook r α c b H (Y l) := by
  have ray : ∀ {f s}, Foll w.1.n (X f).1 → Own b (X f).1 → 0 ≤ s → s ≤ 1 → Y l = onWay b H (signalFor w.1.col X b H f) s → Nook r α c b H (Y l) := by
    intro f s hf of s0 s1 ey
    obtain ⟨ff, cf⟩ := cx f hf
    rw [ey, pt_eq D ff (by rw [cf, D.column 0 ff])]
    exact ray_nook D ff (by rw [← cf]; exact of) s0 s1
  rcases C.1 with ⟨S, -⟩ | F
  · obtain ⟨f, hf, of, s, s', -, -, s0, s1, -, ey, -⟩ := S.lead b l hp
    exact ray hf of s0 s1 ey
  · rcases F.lead b l hp with ⟨⟨f, hf, c⟩, -⟩ | ⟨h1, h2⟩ | ⟨-, -, -, -, -, f, hc, -⟩ | ⟨-, ⟨f, hf, of, s, s', s0, s1, s2, -, ey⟩ | ⟨-, k1, k2, k3, k4⟩⟩
    · exact absurd c (A f hf b l hp)
    · rw [h2]; exact N
    · exact absurd hc.2.1 (A f hc.1 b l hp)
    · exact ray hf of s0 (s1.trans s2) ey
    · have o := offs_base (b := b) D.b0
      refine ⟨⟨by rw [k2, o], k4⟩, .inl ?_⟩
      rcases N.2 with h | ⟨f, hf, of, h⟩
      · rw [k1, o] at h
        rw [k2, o]; nlinarith
      · have := (pt_facts (H := H) D hf of).1
        rw [← h, k1, o] at this; exact absurd this (lt_irrefl _)

/-! ## 5. `l'` serves the farthest follower while old targets of the other half are left -/

/-- The targets, with the waiting followers `W` at rest on `H`, and `v` as the target of `l'`. -/
def aimv (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (l' : Fin w.1.n) (W : Fin w.1.n → Prop) (v : ℝ × ℝ) (t : ℕ) (i : Fin w.1.n) : ℝ × ℝ :=
  if W i then ((plc r α c t i).1, H) else if i = l' then v else tgt r α c t i

variable {v v' : ℝ × ℝ}

theorem aimv_of (h : ¬ W i) (h' : i ≠ l') : aimv r α c H l' W v t i = tgt r α c t i := by unfold aimv; rw [ite_eq_right h, ite_eq_right h']

theorem aimv_at (h : W i) : aimv r α c H l' W v t i = ((plc r α c t i).1, H) := ite_eq_left h

theorem aimv_end (h : ¬ W l') : aimv r α c H l' W v t l' = v := by unfold aimv; rw [ite_eq_right h, ite_eq_left rfl]

/-- **`l'` is on the ray for `z`**, or at its end, and the state fits the service on `H`, but for the old targets of the followers in `W` and, perhaps, the target of `l'`.
`old`, `low`, `off`: as in `Berth`.  `far`: all followers of the half of `b'` but `z` are on their rows.  `ray`: `l'` and `v` are on the ray for `z`.  `mode`: `l'` is sent to `v`; or `v` is its place, and it is sent straight outwards.  `nook`: `l` is in its nook, place and target. -/
structure Raft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i g z : Fin w.1.n) (H : ℝ) (W : Fin w.1.n → Prop) (v : ℝ × ℝ) (t : ℕ) : Prop where
  ord : Service.InOrder w.1.col (up r α c H W t) (aimv r α c H l' W v t) H
  old : ∀ q, W q → (Fo r α c q ∧ Own b (plc r α c 0 q).1) ∧ (rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) ∧
    (rowOf w.1.col H q + 1 / 4 < (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H) ∧
    ((plc r α c t q).2 < H → tgt r α c t l = point r α c b H q ∧ (plc r α c t l = point r α c b H q → (plc r α c t q).2 < (tgt r α c t q).2))
  low : (plc r α c t i).2 = rowOf w.1.col H i ∧ (plc r α c t g).2 = rowOf w.1.col H g
  off : ∀ q, W q → ∀ j, j = i ∨ j = g → plc r α c t l ≠ point r α c b H j ∧ tgt r α c t l ≠ point r α c b H j
  far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → q ≠ z → (plc r α c t q).2 = rowOf w.1.col H q
  ray : (∃ y, 0 ≤ y ∧ y ≤ 1 ∧ plc r α c t l' = onWay b' H (point r α c b' H z) y) ∧ ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ v = onWay b' H (point r α c b' H z) y
  mode : tgt r α c t l' = v ∨ (v = plc r α c t l' ∧ offs b' (plc r α c t l').1 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = (plc r α c t l').2)
  nook : Nook r α c b H (plc r α c t l) ∧ Nook r α c b H (tgt r α c t l)

theorem Raft.lows (M : Raft r α c b b' l l' i g z H W v t) (h : j = i ∨ j = g) : (plc r α c t j).2 = rowOf w.1.col H j := by
  rcases h with rfl | rfl
  exacts [M.low.1, M.low.2]

theorem Raft.nook' (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') (F : Farthest r α c b' z) : Nook r α c b' H (plc r α c t l') := by
  obtain ⟨⟨y, y0, y1, h⟩, -⟩ := M.ray
  rw [h]; exact ray_nook D.symm F.foll F.own y0 y1

theorem Raft.team (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') (F : Farthest r α c b' z) : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D M.nook.1.1.1 (M.nook' D F).1.1

theorem Raft.upteam (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') (F : Farthest r α c b' z) : Team (up r α c H W t) w.1.col e := up_team D M.nook.1.1.1 (M.nook' D F).1.1

theorem Raft.nl (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') : ¬ W l ∧ ¬ W l' :=
  ⟨lead_not (fun q h => (M.old q h).1.1) (D.lead t) D, lead_not (fun q h => (M.old q h).1.1) (D.lead' t) D⟩

/-- **What a waiting follower gives**: put back, the state is a service. -/
theorem Raft.serve (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') (F : Farthest r α c b' z) (hq : W q) :
    (Team (up r α c H W t) w.1.col e ∧ Serve w.1.col (up r α c H W t) (aimv r α c H l' W v t) H ∧ Ord w.1.col (up r α c H W t) (aimv r α c H l' W v t) H) ∧
    (Leads (up r α c H W t) b l ∧ up r α c H W t l = plc r α c t l ∧ aimv r α c H l' W v t l = tgt r α c t l) ∧ Leads (up r α c H W t) b' l' ∧ up r α c H W t l' = plc r α c t l' ∧ aimv r α c H l' W v t l' = v := by
  obtain ⟨n1, n2⟩ := M.nl D
  exact ⟨⟨M.upteam D F, serve_high M.ord (by rw [up_one]; exact (D.inner t (M.old q hq).1.1).foll) (by rw [up_at hq])⟩,
    ⟨⟨(D.lead t).1, by rw [up_one]; exact (D.lead t).2⟩, up_of n1, aimv_of n1 (lead_ne D)⟩, ⟨(D.lead' t).1, by rw [up_one]; exact (D.lead' t).2⟩, up_of n2, aimv_end n2⟩

/-- **While `l` is on the way to the signal point of a follower that has left `H`, no leader has a good view.** -/
theorem Raft.dark (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : Twain r α c b i g) (F : Farthest r α c b' z) (hq : W q) (dr : (plc r α c t q).2 < H)
    (ne : plc r α c t l ≠ point r α c b H q) (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  have tm := M.team D F
  obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, -⟩ := M.old q hq
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · have S := (SevenSeenService.serve_of tm hp hI).1
    obtain rfl := serve_level D tm P M.low.1 M.low.2 ⟨M.nook.1.high D, M.nook.1.1.2⟩ S
    exact ne (held_between D tm S fq oq (by linarith) dr).1
  · obtain rfl := final_level D A tm P M.low.1 M.low.2 hp hF
    linarith [(abs_le.1 (near_final D hp hF fq)).2]

/-- **While a follower `q` is off `H` and off its row, another follower that looks stays**; or it is `z`, `l'` is at its signal point, and `z` obeys. -/
theorem Raft.stays (M : Raft r α c b b' l l' i g z H W v t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b' j₁ j₂ j₃)
    (F : Farthest r α c b' z) (hq : W q) (dr : (plc r α c t q).2 < H) (hp : Fo r α c p) (pq : p ≠ q) (hl : r.Looks t p) : (tgt r α c (t + 1) p).2 = (plc r α c t p).2 ∨
    ((p = z ∧ plc r α c t l' = point r α c b' H z) ∧ rowOf w.1.col H z ≤ (tgt r α c (t + 1) z).2 ∧ (tgt r α c (t + 1) z).2 ≤ (plc r α c t z).2) := by
  have D := O.duo
  have tm := M.team D F
  have hH := hue_home D P M.low.1 M.low.2
  obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, -⟩ := M.old q hq
  have noX : ∀ X, (∀ f, f ≠ p → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) → False := fun X oth => by
    obtain ⟨j, hj, jp⟩ := P.other p
    have hX : X = H := by linarith [rowOf_sub (w := w) H X j, oth j jp (P.foll hj).1, M.lows hj]
    subst hX
    linarith [oth q pq.symm fq]
  rcases SevenLevels.own_or (D.lead 0).1 D.b0 (D.lead' 0).1 D.ne.symm (plc r α c 0 p).1 with op | op
  · rcases foll_see O ht A tm hp op hH hl with h | ⟨Ξ, k, -, -, -, ⟨m2, m3⟩, oth, -⟩ | ⟨X, oth, -⟩
    · exact .inl h
    · exfalso
      obtain ⟨j, hj, jp⟩ := P.other p
      have hX : Ξ = H := level_eq (.inr (M.lows hj)) (oth j (P.foll hj).1 (P.foll hj).2 jp) (by linarith [M.nook.1.high D]) (by linarith [M.nook.1.1.2])
      subst hX
      rcases oth q fq oq pq.symm with h | h <;> linarith
    · exact (noX X oth).elim
  · have N := M.nook' D F
    rcases foll_see O.symm ht (SevenLastHomeOutHalf.apart_symm A) tm hp op hH hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z1, z2⟩ | ⟨X, oth, -⟩
    · exact .inl h
    · obtain ⟨j, fj, oj, jq, jz⟩ : ∃ j, Fo r α c j ∧ Own b' (plc r α c 0 j).1 ∧ j ≠ p ∧ j ≠ z := by
        obtain ⟨⟨f1, f2, f3⟩, ⟨o1, o2, o3⟩, ⟨n1, n2, n3⟩, -⟩ := C
        by_cases a1 : j₁ = p ∨ j₁ = z
        · by_cases a2 : j₂ = p ∨ j₂ = z
          · refine ⟨j₃, f3, o3, ?_, ?_⟩ <;> rintro rfl <;> rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> simp_all
          · rw [not_or] at a2; exact ⟨j₂, f2, o2, a2⟩
        · rw [not_or] at a1; exact ⟨j₁, f1, o1, a1⟩
      have hX : Ξ = H := level_eq (.inr (M.far j fj oj jz)) (oth j fj oj jq) (by linarith [N.high D.symm]) (by linarith [N.1.2])
      subst hX
      obtain ⟨h, rfl⟩ := N.sig D.symm tm hp op k1 k2 hs
      obtain ⟨y, y0, y1, hy⟩ := M.ray.1
      obtain ⟨-, d⟩ := tm.signal_inj (Ξ := Ξ) (D.lead' t).1 (D.inner t F.foll).foll (by rw [D.column t F.foll]; exact F.own) (D.inner t hp).foll (by rw [D.column t hp]; exact op) y0 y1
        (by rw [pt_eq D.symm F.foll rfl, pt_eq D.symm hp rfl, ← hy, h])
      subst d
      exact .inr ⟨⟨rfl, h⟩, z1, z2⟩
    · exact (noX X oth).elim

/-- **A follower `q` off `H` that looks while `l` is on the way to it**: its new target is more than `1/4` over its row and under `H` again. -/
theorem Raft.turns (M : Raft r α c b b' l l' i g z H W v t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) (F : Farthest r α c b' z) (hq : W q) (dr : (plc r α c t q).2 < H)
    (ne : plc r α c t l ≠ point r α c b H q) (hl : r.Looks t q) : rowOf w.1.col H q + 1 / 4 < (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 < H := by
  have D := O.duo
  have tm := M.team D F
  obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, -⟩ := M.old q hq
  obtain ⟨j, hj, jq⟩ := P.other q
  rcases foll_see O ht A tm fq oq (hue_home D P M.low.1 M.low.2) hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, -⟩ | ⟨X, oth, h1, h2⟩
  · rw [h]; exact ⟨a2, dr⟩
  · have hX : Ξ = H := level_eq (.inr (M.lows hj)) (oth j (P.foll hj).1 (P.foll hj).2 jq) (by linarith [M.nook.1.high D]) (by linarith [M.nook.1.1.2])
    subst hX
    exact absurd (M.nook.1.sig D tm fq oq k1 k2 hs).1 ne
  · have hX : X = H := by linarith [rowOf_sub (w := w) H X j, oth j jq (P.foll hj).1, M.lows hj]
    subst hX
    have h3 := SevenLastHomeOutHalf.leadRow_far A fq X
    have lo := rowOf_le w.1.col X l
    unfold SevenLastHomeOutHalf.leadRow at h3
    unfold rowOf at *
    obtain ⟨b1, b2⟩ := abs_le.1 h1
    obtain ⟨b3, b4⟩ := abs_le.1 h2
    rcases le_abs'.1 h3 with h3 | h3
    · exact ⟨by linarith, by linarith⟩
    · linarith

/-- A follower on its row rests. -/
theorem Raft.rests (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (F : Farthest r α c b' z) (hj : Fo r α c j) (hr : (plc r α c t j).2 = rowOf w.1.col H j) :
    tgt r α c t j = plc r α c t j := by
  have nj : ¬ W j := fun h => by linarith [(M.old j h).2.2.1.1]
  have h := row_rests M.ord (hueless D A (M.team D F) fun _ => up_one) (q := j) (by rw [up_one]; exact (D.inner t hj).foll) (by rw [up_of nj]; exact hr)
  rwa [up_of nj, aimv_of nj fun k => hj b' (D.lead' 0).1 (k ▸ (D.lead' 0).2)] at h

/-- Two waiting followers that have left `H` are the same. -/
theorem Raft.one (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') (F : Farthest r α c b' z) (hq : W q) (dr : (plc r α c t q).2 < H) (hj : W j) (dj : (plc r α c t j).2 < H) : j = q :=
  pt_inj D (M.team D F) (M.old j hj).1.1 (M.old j hj).1.2 (M.old q hq).1.1 (M.old q hq).1.2 (((M.old j hj).2.2.2 dj).1.symm.trans ((M.old q hq).2.2.2 dr).1)

/-- **`l` is at the signal point of `q`, and `q` is off `H`**: the places are orderly. -/
theorem Raft.placed (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') (F : Farthest r α c b' z) (hq : W q) (dr : (plc r α c t q).2 < H) (ex : plc r α c t l = point r α c b H q) :
    Service.InOrder w.1.col (plc r α c t) (Function.update (aimv r α c H l' W v t) q (plc r α c t q)) H := by
  obtain ⟨⟨tm', S, Od⟩, ⟨hl', ul, -⟩, -⟩ := M.serve D F hq
  obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, -⟩ := M.old q hq
  have h := release (v := (plc r α c t q).2) (z := (plc r α c t q).2) tm' S Od hl' (by rw [up_one]; exact (D.inner t fq).foll) (by rw [up_one, D.column t fq]; exact oq) (by rw [up_at hq])
    (by rw [ul, pt_eq D fq up_one]; exact ex) (by linarith) dr.le (by linarith) le_rfl
  have ux : Function.update (up r α c H W t) q ((up r α c H W t q).1, (plc r α c t q).2) = plc r α c t := funext fun j => by
    by_cases hj : j = q
    · subst hj; rw [Function.update_self, up_one]
    · rw [Function.update_of_ne hj]
      by_cases k : W j
      · rw [up_at k]
        exact Prod.ext rfl (le_antisymm (not_lt.1 fun d => hj (M.one D F hq dr k d)) (M.old j k).2.2.1.2)
      · exact up_of k
  rw [ux, up_one] at h
  exact h

/-- **A leader at the signal point of a follower off its row rests**, in a service. -/
theorem held_off {n m : ℕ} {X Y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l q : Fin n} (h : Team X col e) (S : Serve col X Y H) (hl : Leads X b l) (hq : Foll n (X q).1) (oq : Own b (X q).1)
    (ex : X l = signalFor col X b H q) (ne : (X q).2 ≠ rowOf col H q) : Y l = X l := by
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey, -, h2⟩ := S.lead b l hl
  obtain ⟨d1, d2⟩ := h.signal_inj hl.1 hf of hq oq s0 s1 (e1.symm.trans ex)
  subst d1 d2
  have : s' = 1 := le_antisymm s1' (not_lt.1 fun k => ne (h2 k))
  rw [ey, this, e1]

/-- **One look.**  The same followers wait, and `l'` is on the ray for `z`, sent along it or straight outwards. -/
theorem Raft.look (M : Raft r α c b b' l l' i g z H W v t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b' j₁ j₂ j₃)
    (F : Farthest r α c b' z) (hp : r.Looks t p) (hoth : ∀ j, j ≠ p → tgt r α c (t + 1) j = tgt r α c t j) : ∃ v', Raft r α c b b' l l' i g z H W v' (t + 1) := by
  have D := O.duo
  have tm := M.team D F
  obtain ⟨hy, hx, hT⟩ := D.look hp
  have hW := fun q h => (M.old q h).1.1
  obtain ⟨nl, nl'⟩ := M.nl D
  have ll := lead_ne D
  have hH := hue_home D P M.low.1 M.low.2
  have hh := hueless D A tm (x := plc r α c t) fun _ => rfl
  have ux : up r α c H W (t + 1) = up r α c H W t := funext fun j => by unfold up; rw [hx]
  have wd : W p → (plc r α c t p).2 < H := fun h => by rw [← hy]; exact (M.old p h).2.1.2
  -- at a look of `l'` it is at rest at `v`
  have atv : p = l' → v = plc r α c t l' := fun k => by
    subst k
    rcases M.mode with h | ⟨h, -⟩
    · rw [← h, hy]
    · exact h
  -- the new target of `l'` in an orderly state is on the ray
  have aim' : p = l' → ∀ Y, Service.InOrder w.1.col (plc r α c t) (Function.update Y l' (tgt r α c (t + 1) l')) H → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ tgt r α c (t + 1) l' = onWay b' H (point r α c b' H z) y := fun _ Y Cn => by
    obtain ⟨y, y0, y1, h⟩ := M.ray.1
    have k := aim_ray tm Cn hh (D.lead' t) (D.inner t F.foll).foll (by rw [D.column t F.foll]; exact F.own) y0 y1 (by rw [pt_eq D.symm F.foll rfl]; exact h) (fun q hq oq qz => by
      have fq : Fo r α c q := D.inner 0 (SevenLooseHalt.inner_of tm hq)
      exact M.far q fq (by rw [← D.column t fq]; exact oq) qz)
    rwa [Function.update_self, pt_eq D.symm F.foll rfl] at k
  -- the state after a look of a robot that is not `l` and does not wait
  have keep : ∀ v', p ≠ l → ¬ W p → Service.InOrder w.1.col (up r α c H W t) (aimv r α c H l' W v' (t + 1)) H → (∃ y, 0 ≤ y ∧ y ≤ 1 ∧ v' = onWay b' H (point r α c b' H z) y) →
      (tgt r α c (t + 1) l' = v' ∨ (v' = plc r α c t l' ∧ offs b' (plc r α c t l').1 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 = (plc r α c t l').2)) →
      ∃ v', Raft r α c b b' l l' i g z H W v' (t + 1) := fun v' pl np ord' ray' mode' => by
    have el := hoth l (Ne.symm pl)
    exact ⟨v', by rw [ux]; exact ord', fun q hq => by rw [hx, el, hoth q (by rintro rfl; exact np hq)]; exact M.old q hq, by rw [hx]; exact M.low, by rw [hx, el]; exact M.off, by rw [hx]; exact M.far,
      by rw [hx]; exact ⟨M.ray.1, ray'⟩, by rw [hx]; exact mode', by rw [hx, el]; exact M.nook⟩
  have same : tgt r α c (t + 1) p = plc r α c t p → Raft r α c b b' l l' i g z H W v (t + 1) := fun k => by
    have ey : tgt r α c (t + 1) = tgt r α c t := funext fun j => by
      by_cases hj : j = p
      · rw [hj, k, hy]
      · exact hoth j hj
    have uy : aimv r α c H l' W v (t + 1) = aimv r α c H l' W v t := funext fun j => by unfold aimv; rw [hx, ey]
    exact ⟨by rw [ux, uy]; exact M.ord, by rw [hx, ey]; exact M.old, by rw [hx]; exact M.low, by rw [hx, ey]; exact M.off, by rw [hx]; exact M.far, by rw [hx]; exact M.ray, by rw [hx, ey]; exact M.mode, by rw [hx, ey]; exact M.nook⟩
  by_cases dr : ∃ q, W q ∧ (plc r α c t q).2 < H
  · obtain ⟨q, hq, dr⟩ := dr
    obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, a3⟩ := M.old q hq
    obtain ⟨⟨t1, S1, O1⟩, ⟨hl1, ul, al⟩, hl2, ul', al'⟩ := M.serve D F hq
    have lowT := SevenSeenService.serve_notLow t1 S1
    by_cases pl' : p = l'
    · subst pl'
      have ev := atv rfl
      by_cases ex : plc r α c t l = point r α c b H q
      · -- the places are orderly
        have Cx := M.placed D F hq dr ex
        have hu : Function.update (aimv r α c H p W v t) q (plc r α c t q) p = plc r α c t p := by
          rw [Function.update_of_ne (by rintro rfl; exact nl' hq), aimv_end nl', ev]
        have Cn := SevenLastHeld.order_look tm Cx hT hu
        have ray' := aim' rfl _ Cn
        obtain ⟨S2, O2⟩ := serve_gap Cn (D.inner t fq).foll a2
        have oth : ∀ {f}, Fo r α c f → Own b' (plc r α c 0 f).1 → ¬ W f ∧ f ≠ p ∧ f ≠ q := fun {f} hf of => by
          have k : ¬ Own b (plc r α c 0 f).1 := fun k => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).isLt, Settle.inner_at D.n5 (D.cells 0) hf⟩ k of)
          exact ⟨fun h => k (M.old f h).1.2, fun h => hf b' (D.lead' 0).1 (h ▸ (D.lead' 0).2), fun h => k (h ▸ oq)⟩
        have fo : ∀ {f}, Foll w.1.n (up r α c H W t f).1 → Fo r α c f := fun h => D.inner 0 (SevenLooseHalt.inner_of tm (by rw [← up_one]; exact h))
        have G := graft (Y := aimv r α c H p W (tgt r α c (t + 1) p) (t + 1)) (fun β p hp => D.third (t := t) ⟨hp.1, by rw [← up_one]; exact hp.2⟩) t1 (D.lead t).1 (D.lead' t).1 D.ne
          (fun f _ => SevenLevels.own_or (D.lead 0).1 D.b0 (D.lead' 0).1 D.ne.symm _) S1 O1 S2 O2 (fun j => up_one.symm)
          (fun f hf of => by
            have fp : f ≠ p := fun h => fo hf b' (D.lead' 0).1 (h ▸ (D.lead' 0).2)
            unfold aimv; rw [hx, hoth f fp, ite_eq_right fp, ite_eq_right fp])
          (by rw [aimv_of nl ll, aimv_of nl ll, hoth l ll])
          (fun f hf of => by
            obtain ⟨k1, k2, k3⟩ := oth (fo hf) (by rw [← D.column t (fo hf), ← up_one]; exact of)
            exact ⟨up_of k1, by rw [aimv_of k1 k2, hoth f k2, Function.update_of_ne k2, Function.update_of_ne k3, aimv_of k1 k2]⟩)
          ⟨up_of nl', by rw [aimv_end nl', Function.update_self]⟩
        exact keep _ ll.symm nl' ⟨.inl G, lowT⟩ ray' (.inl rfl)
      · -- `l'` has no good view
        have N := M.nook' D F
        have o : offs b' (plc r α c t p).1 < 2 / 5 := by linarith [N.1.1]
        have hgi := D.inner t P.two.foll.2
        have gl : (plc r α c t g).2 + 3 / 4 < (plc r α c t p).2 := by rw [M.low.2]; linarith [N.high D.symm, rowOf_le w.1.col H g]
        have dk := M.dark D A P F hq dr ex (D.lead' t)
        obtain ⟨-, m2⟩ := bad_level D.n5 (D.lead' t) D.b0' hT hH (O.no_wait ht) dk o hgi gl
        have m3 := bad_gain D.n5 (D.lead' t) D.b0' hT hH (O.no_wait ht) dk o hgi gl D.step_pos.le
        have m4 : offs b' (plc r α c t p).1 < offs b' (tgt r α c (t + 1) p).1 := by
          rcases m3 with h | h
          · rw [h]; linarith
          · linarith [D.step_pos]
        have uy : aimv r α c H p W v (t + 1) = aimv r α c H p W v t := funext fun j => by
          by_cases hj : j = p
          · subst hj; rw [aimv_end nl', aimv_end nl']
          · unfold aimv; rw [hx, hoth j hj]
        exact keep v ll.symm nl' (by rw [uy]; exact M.ord) M.ray.2 (.inr ⟨ev, m4, m2⟩)
    by_cases pl : p = l
    · subst pl
      by_cases ex : plc r α c t p = point r α c b H q
      · have pq : p ≠ q := fun k => nl (k ▸ hq)
        have hu : Function.update (aimv r α c H l' W v t) q (plc r α c t q) p = plc r α c t p := by rw [Function.update_of_ne pq, aimv_of nl ll, hy]
        have S := (serve_gap (SevenLastHeld.order_look tm (M.placed D F hq dr ex) hT hu) (D.inner t fq).foll a2).1
        have k := (held_between D tm S fq oq (by linarith) dr).2
        rw [Function.update_self] at k
        exact ⟨v, same k⟩
      · exact absurd (hy.symm.trans (a3 dr).1) ex
    have fp := foll_of D pl pl'
    have el' := hoth l' (Ne.symm pl')
    by_cases pq : p = q
    · subst pq
      by_cases ex : plc r α c t l = point r α c b H p
      · have h := (a3 dr).2 ex
        rw [hy] at h; exact absurd h (lt_irrefl _)
      have k := M.turns O ht A P F hq dr ex hp
      have uy : aimv r α c H l' W v (t + 1) = aimv r α c H l' W v t := funext fun j => by
        by_cases h : W j
        · rw [aimv_at h, aimv_at h, hx]
        · unfold aimv; rw [hx, hoth j fun h' => h (h' ▸ hq)]
      have e1 := hoth l (Ne.symm pl)
      refine ⟨v, by rw [ux, uy]; exact M.ord, fun j hj => ?_, by rw [hx]; exact M.low, by rw [hx, e1]; exact M.off, by rw [hx]; exact M.far, by rw [hx]; exact M.ray, by rw [hx, el']; exact M.mode, by rw [hx, e1]; exact M.nook⟩
      by_cases jp : j = p
      · subst jp
        rw [hx, e1]
        exact ⟨⟨fq, oq⟩, k, (M.old j hq).2.2.1, fun d => ⟨(a3 d).1, fun k => absurd k ex⟩⟩
      · rw [hx, e1, hoth j jp]; exact M.old j hj
    have np : ¬ W p := fun h => pq (M.one D F hq dr h (wd h))
    rcases M.stays O ht A P C F hq dr fp pq hp with k | ⟨⟨rfl, k⟩, k1, k2⟩
    · exact ⟨v, same (Prod.ext (by rw [aim_col D fp, hx]) k)⟩
    · -- `z` obeys `l'`
      by_cases rz : (plc r α c t p).2 = rowOf w.1.col H p
      · exact ⟨v, same (Prod.ext (by rw [aim_col D fp, hx]) (le_antisymm k2 (rz.le.trans k1)))⟩
      have hz := obey (z := p) (v := (tgt r α c (t + 1) p).2) S1 O1 hl2 (by rw [up_one]; exact (D.inner t fp).foll) (by rw [up_one, D.column t fp]; exact F.own)
        (fun β u hu h => by subst h; exact D.inner t fp β hu.1 (by rw [← up_one]; exact hu.2)) (by rw [ul', pt_eq D.symm fp up_one]; exact k) (held_off t1 S1 hl2 (by rw [up_one]; exact (D.inner t fp).foll) (by rw [up_one, D.column t fp]; exact F.own) (by rw [ul', pt_eq D.symm fp up_one]; exact k) (by rw [up_of np]; exact rz)) (by
          rw [up_of np]
          obtain ⟨-, ⟨-, h | h⟩ | ⟨-, -, h, -⟩⟩ := S1.foll p (by rw [up_one]; exact (D.inner t fp).foll) <;> rw [up_of np] at h
          · exact h.le
          · rw [h]; linarith [rowOf_le w.1.col H p]
          · exact h) k1 (by rw [up_of np]; exact k2)
      refine keep v pl np ⟨.inl ?_, lowT⟩ M.ray.2 (by rw [el']; exact M.mode)
      have : aimv r α c H l' W v (t + 1) = Function.update (aimv r α c H l' W v t) p ((up r α c H W t p).1, (tgt r α c (t + 1) p).2) := funext fun j => by
        by_cases hj : j = p
        · subst hj; rw [Function.update_self, aimv_of np pl', up_one]; exact Prod.ext (by rw [aim_col D fp, hx]) rfl
        · rw [Function.update_of_ne hj]; unfold aimv; rw [hx, hoth j hj]
      rw [this]; exact hz
  -- all who wait are still on `H`
  push Not at dr
  have ex : up r α c H W t = plc r α c t := funext fun j => by
    by_cases hj : W j
    · rw [up_at hj]; exact Prod.ext rfl (le_antisymm (dr j hj) (M.old j hj).2.2.1.2)
    · exact up_of hj
  have np : ¬ W p := fun h => absurd (wd h) (not_lt.2 (dr p h))
  have hu : aimv r α c H l' W v t p = plc r α c t p := by
    by_cases k : p = l'
    · rw [k, aimv_end nl', atv k]
    · rw [aimv_of np k, hy]
  have Cx := M.ord
  rw [ex] at Cx
  have Cn := SevenLastHeld.order_look tm Cx hT hu
  by_cases pl' : p = l'
  · subst pl'
    have uy : aimv r α c H p W (tgt r α c (t + 1) p) (t + 1) = Function.update (aimv r α c H p W v t) p (tgt r α c (t + 1) p) := funext fun j => by
      by_cases hj : j = p
      · subst hj; rw [Function.update_self, aimv_end np]
      · rw [Function.update_of_ne hj]; unfold aimv; rw [hx, hoth j hj, ite_eq_right hj, ite_eq_right hj]
    exact keep _ ll.symm np (by rw [ex, uy]; exact Cn) (aim' rfl _ Cn) (.inl rfl)
  have uy : aimv r α c H l' W v (t + 1) = Function.update (aimv r α c H l' W v t) p (tgt r α c (t + 1) p) := funext fun j => by
    by_cases hj : j = p
    · subst hj; rw [Function.update_self, aimv_of np pl']
    · rw [Function.update_of_ne hj]; unfold aimv; rw [hx, hoth j hj]
  have ord' : Service.InOrder w.1.col (up r α c H W t) (aimv r α c H l' W v (t + 1)) H := by rw [ex, uy]; exact Cn
  have el' := hoth l' (Ne.symm pl')
  by_cases pl : p = l
  · subst pl
    have k := nook_look D (fun j hj => by
      have fj : Fo r α c j := D.inner 0 (SevenLooseHalt.inner_of tm hj)
      exact ⟨fj, D.column t fj⟩) Cn hh (D.lead t) M.nook.1
    rw [Function.update_self] at k
    refine ⟨v, by rw [ux]; exact ord', fun q hq => ?_, by rw [hx]; exact M.low, fun q hq j hj => ?_, by rw [hx]; exact M.far, by rw [hx]; exact M.ray, by rw [hx, el']; exact M.mode, by rw [hx]; exact ⟨M.nook.1, k⟩⟩
    · obtain ⟨a1, a2, a3, -⟩ := M.old q hq
      rw [hx, hoth q fun k => np (k ▸ hq)]
      exact ⟨a1, a2, a3, fun k => absurd k (not_lt.2 (dr q hq))⟩
    · obtain ⟨n1, -⟩ := M.off q hq j hj
      have S := (serve_high Cn (D.inner t (hW q hq)).foll ((M.old q hq).2.2.1.2.antisymm (dr q hq))).1
      obtain ⟨fj, oj⟩ := P.foll hj
      have k3 := not_sent tm S (D.lead t) (D.inner t fj).foll (by rw [D.column t fj]; exact oj) (M.lows hj) (by rw [pt_eq D fj rfl]; exact n1)
      rw [Function.update_self, pt_eq D fj rfl] at k3
      rw [hx]; exact ⟨n1, k3⟩
  · exact keep v pl np ord' M.ray.2 (by rw [el']; exact M.mode)

/-- **Before `l'` leaves the ray for good**: `Keel`. -/
theorem Raft.keel (M : Raft r α c b b' l l' i g z H W v t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (F : Farthest r α c b' z) : Keel r α c b b' l i g z H t := by
  have tm := M.team D F
  have tu := M.upteam D F
  obtain ⟨nl, nl'⟩ := M.nl D
  have ul : up r α c H W t l = plc r α c t l := up_of nl
  have al : aimv r α c H l' W v t l = tgt r α c t l := aimv_of nl (lead_ne D)
  have hl : Leads (up r α c H W t) b l := ⟨(D.lead t).1, by rw [up_one]; exact (D.lead t).2⟩
  have ff : ∀ {q}, Fo r α c q → Foll w.1.n (up r α c H W t q).1 := fun {q} h => by rw [up_one]; exact (D.inner t h).foll
  have fl' : ∀ {q}, Fo r α c q → q ≠ l' := fun {q} h k => h b' (D.lead' 0).1 (k ▸ (D.lead' 0).2)
  -- a service, or all followers rest on their rows
  have two : (Serve w.1.col (up r α c H W t) (aimv r α c H l' W v t) H) ∨ ∀ q, Fo r α c q → (plc r α c t q).2 = rowOf w.1.col H q ∧ (tgt r α c t q).2 = rowOf w.1.col H q := by
    rcases M.ord.1 with ⟨S, -⟩ | Fi
    · exact .inl S
    by_cases w0 : ∃ q, W q
    · obtain ⟨q, hq⟩ := w0; exact .inl (M.serve D F hq).1.2.1
    push Not at w0
    have hh : Hueless w.1.col (up r α c H W t) := hueless D A tm fun _ => up_one
    refine .inr fun q hq => ⟨?_, ?_⟩
    · by_contra k
      obtain ⟨β, p, hp, hc, -⟩ := Fi.back q (ff hq) (by unfold gap; rw [up_of (w0 q)]; exact sub_ne_zero.2 k)
      exact hh q (ff hq) β p hp hc.2.1
    · by_contra k
      obtain ⟨β, p, hp, hc, -⟩ := Fi.out q (ff hq) (by unfold gap; rw [aimv_of (w0 q) (fl' hq)]; exact sub_ne_zero.2 k)
      exact hh q (ff hq) β p hp hc.2.1
  have get : ∀ {q}, Fo r α c q → ¬ W q → (plc r α c t q).2 ≠ rowOf w.1.col H q → ((plc r α c t q).2 = H ∧ (tgt r α c t q).2 = H) ∨
      (rowOf w.1.col H q ≤ (tgt r α c t q).2 ∧ rowOf w.1.col H q ≤ (plc r α c t q).2 ∧ (Own b (plc r α c 0 q).1 → plc r α c t l = point r α c b H q ∧ tgt r α c t l = point r α c b H q)) := fun {q} hq nq ne => by
    rcases two with S | h
    swap
    · exact absurd (h q hq).1 ne
    have k := (S.foll q (ff hq)).2
    rw [up_of nq, aimv_of nq (fl' hq)] at k
    rcases k with ⟨k1, k2 | k2⟩ | ⟨k1, k2, -, β, p, hp, o, e1, e2⟩
    · exact .inl ⟨k2, by rw [k1, k2]⟩
    · exact absurd k2 ne
    · refine .inr ⟨k1, k1.trans k2, fun oq => ?_⟩
      rw [D.column t hq] at o
      obtain rfl : β = b := own_unique hp.1 (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) hq⟩ o oq
      obtain rfl : p = l := by
        rcases D.third (t := t) ⟨hp.1, by rw [← up_one]; exact hp.2⟩ with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h D.ne
      rw [pt_eq D hq up_one] at e1
      exact ⟨ul.symm.trans e1, by rw [← al, e2, e1]⟩
  have rowle := fun q => rowOf_le w.1.col H q
  refine ⟨M.low, fun q hq => ?_, fun q hq oq ne => ?_, ⟨M.nook.1, .inl M.nook.2⟩, fun q hq oq ne k => ?_, M.far⟩
  · by_cases hW : W q
    · obtain ⟨-, ⟨a1, -⟩, ⟨a2, -⟩, -⟩ := M.old q hW
      exact ⟨by linarith, by linarith, fun h => by linarith⟩
    by_cases hr : (plc r α c t q).2 = rowOf w.1.col H q
    · have h := M.rests D A F hq hr
      exact ⟨hr.ge, by rw [h, hr], fun _ => by rw [h, hr]⟩
    · rcases get hq hW hr with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · exact ⟨by linarith [rowle q], by linarith [rowle q], fun h => absurd h hr⟩
      · exact ⟨h2, h1, fun h => absurd h hr⟩
  · by_cases hW : W q
    · obtain ⟨-, ⟨a1, -⟩, ⟨a2, -⟩, -⟩ := M.old q hW
      exact .inl ⟨a2, a1⟩
    rcases get hq hW ne with ⟨h1, h2⟩ | ⟨-, -, h⟩
    · exact .inl ⟨by linarith [rowle q], by linarith [rowle q]⟩
    · obtain ⟨h1, h2⟩ := h oq
      have := (pt_facts (H := H) D hq oq).2.1
      exact .inr ⟨by rw [h1]; exact this, by rw [h2]; exact this⟩
  · rcases two with S | h
    swap
    · exact absurd (h q hq).1 ne
    have h := held_off tu S hl (ff hq) (by rw [up_one, D.column t hq]; exact oq) (by rw [ul, pt_eq D hq up_one]; exact k) (by
      by_cases hW : W q
      · rw [up_at hW]; exact (by linarith [rowle q] : rowOf w.1.col H q < H).ne'
      · rw [up_of hW]; exact ne)
    rw [al, ul, k] at h
    rw [h]; exact (pt_facts (H := H) D hq oq).2.1

/-- **One move.**  The same followers wait, or one fewer; or `l'` is outside; or somebody is stranded; or `l'` has left the ray for good. -/
theorem Raft.move (M : Raft r α c b b' l l' i g z H W v t) (O : Opn r α c e b b' l l' T) (A : Apart r α c l l') (P : Twain r α c b i g) (F : Farthest r α c b' z) {β : Fin w.1.n → ℝ} (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 1)
    (hx : plc r α c (t + 1) = fun j => partWay (plc r α c t j) (tgt r α c t j) (β j)) (hy : tgt r α c (t + 1) = tgt r α c t) :
    (∃ (W' : Fin w.1.n → Prop) (v' : ℝ × ℝ), Raft r α c b b' l l' i g z H W' v' (t + 1) ∧ ∀ q, W' q → W q ∧
      ((plc r α c t q).2 < H → (plc r α c (t + 1) q).2 < H ∧ (plc r α c t l = point r α c b H q → plc r α c (t + 1) l = point r α c b H q))) ∨
      Gone r α c b b' l l' g H (t + 1) ∨ (∃ q, Strand r α c b H l i g q (t + 1)) ∨ Fled r α c b b' l l' i g z H (t + 1) := by
  have D := O.duo
  have tm := M.team D F
  have hW := fun q h => (M.old q h).1.1
  obtain ⟨nl, nl'⟩ := M.nl D
  have ll := lead_ne D
  have hx1 : ∀ j, (plc r α c (t + 1) j).1 = (plc r α c t j).1 + β j * ((tgt r α c t j).1 - (plc r α c t j).1) := fun j => by rw [hx]; rfl
  have hx2 : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [hx]; rfl
  have stay : ∀ {j}, tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j := fun {j} h =>
    Prod.ext (by rw [hx1, h]; ring) (by rw [hx2, h]; ring)
  have rj : ∀ {j}, j = i ∨ j = g → tgt r α c t j = plc r α c t j := fun h => M.rests D A F (P.foll h).1 (M.lows h)
  have lj : ∀ {j}, j = i ∨ j = g → At r α c (rowOf w.1.col H j) (t + 1) j := fun {j} h => ⟨by rw [stay (rj h)]; exact M.lows h, by rw [hy, rj h]; exact M.lows h⟩
  have low' : (plc r α c (t + 1) i).2 = rowOf w.1.col H i ∧ (plc r α c (t + 1) g).2 = rowOf w.1.col H g := ⟨(lj (.inl rfl)).1, (lj (.inr rfl)).1⟩
  have nook' : Nook r α c b H (plc r α c (t + 1) l) ∧ Nook r α c b H (tgt r α c (t + 1) l) := by
    rw [hy, hx]; exact ⟨M.nook.1.mix M.nook.2 D (hβ l).1 (hβ l).2, M.nook.2⟩
  by_cases h' : tgt r α c t l' = v ∨ plc r α c (t + 1) l' = plc r α c t l'
  swap
  · -- `l'` leaves the ray, outwards
    rw [not_or] at h'
    obtain ⟨-, e2, e3⟩ := M.mode.resolve_left h'.1
    have pos : 0 < β l' := lt_of_le_of_ne (hβ l').1 fun k => h'.2 (Prod.ext (by rw [hx1, ← k]; ring) (by rw [hx2, ← k]; ring))
    have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β l' * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [hx1]; exact offs_mix D.b0' _ _ _
    have v2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [hx2, e3]; ring
    obtain ⟨⟨rg, hi⟩, K⟩ := (M.keel D A F).move D P hβ hx hy
    have K := K.resolve_right fun h => absurd h.1 (not_lt.2 nook'.1.1.1)
    obtain ⟨y, y0, y1, ey⟩ := M.ray.1
    have N := (M.nook' D F).high D.symm
    have p1 := beyond_ray D.symm F y0 y1 ey (x' := plc r α c (t + 1) l') (by rw [o]; nlinarith [mul_pos pos (sub_pos.2 e2)]) v2
    have p2 := beyond_ray D.symm F y0 y1 ey (x' := tgt r α c t l') e2 e3
    have le : offs b' (plc r α c (t + 1) l').1 ≤ offs b' (tgt r α c t l').1 := by rw [o]; nlinarith [mul_nonneg (sub_nonneg.2 (hβ l').2) (sub_nonneg.2 e2.le)]
    rcases p1 with p1 | ⟨p1, -⟩
    · exact .inr (.inr (.inr ⟨K, p1, by rw [hy]; exact p2.imp id fun h => ⟨h.1, e3.trans v2.symm⟩⟩))
    · exact .inr (.inl ⟨⟨p1, by rw [hy]; linarith⟩, ⟨hi, .inl ⟨by rw [v2]; exact N, by rw [hy, e3]; exact N⟩⟩, rg⟩)
  -- `l'` is on the ray
  have goes : plc r α c (t + 1) l' = partWay (plc r α c t l') v (β l') := by
    rcases h' with h | h
    · rw [hx]; show partWay _ (tgt r α c t l') _ = _; rw [h]
    · rcases M.mode with k | ⟨k, -⟩
      · rw [hx]; show partWay _ (tgt r α c t l') _ = _; rw [k]
      · rw [h, k, mix_self]
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = v := ⟨v, rfl⟩
  have ray₁ : (∃ y, 0 ≤ y ∧ y ≤ 1 ∧ plc r α c (t + 1) l' = onWay b' H (point r α c b' H z) y) ∧ ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ v₁ = onWay b' H (point r α c b' H z) y := by
    rw [hv₁]
    refine ⟨?_, M.ray.2⟩
    obtain ⟨⟨y, y0, y1, e1⟩, y', y0', y1', e2⟩ := M.ray
    obtain ⟨g0, g1⟩ := hβ l'
    exact ⟨y + β l' * (y' - y), by nlinarith [mul_nonneg (sub_nonneg.2 g1) y0, mul_nonneg g0 y0'], by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 y1), mul_nonneg g0 (sub_nonneg.2 y1')],
      by rw [goes, e1, e2]; unfold partWay onWay; exact Prod.ext (by ring) (by ring)⟩
  have mode₁ : tgt r α c (t + 1) l' = v₁ ∨ (v₁ = plc r α c (t + 1) l' ∧ offs b' (plc r α c (t + 1) l').1 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2) := by
    rw [hy, hv₁]
    rcases M.mode with k | k
    · exact .inl k
    · rcases h' with h | h
      · exact .inl h
      · rw [h]; exact .inr k
  have col : ∀ {j}, Fo r α c j → (plc r α c (t + 1) j).1 = (plc r α c t j).1 := fun {j} h => (D.column (t + 1) h).trans (D.column t h).symm
  have ux : up r α c H W (t + 1) = fun j => partWay (up r α c H W t j) (aimv r α c H l' W v t j) (β j) := funext fun j => by
    by_cases hj : W j
    · rw [up_at hj, up_at hj, aimv_at hj, col (hW j hj)]
      exact Prod.ext (by unfold partWay; simp) (by unfold partWay; simp)
    · rw [up_of hj, up_of hj]
      by_cases k : j = l'
      · subst k
        rw [aimv_end hj, goes]
      · rw [aimv_of hj k, hx]
  have uy : aimv r α c H l' W v₁ (t + 1) = aimv r α c H l' W v t := funext fun j => by
    rw [hv₁]
    by_cases hj : W j
    · rw [aimv_at hj, aimv_at hj, col (hW j hj)]
    · by_cases k : j = l'
      · subst k; rw [aimv_end hj, aimv_end hj]
      · rw [aimv_of hj k, aimv_of hj k, hy]
  obtain ⟨tn, ord'⟩ : Team (up r α c H W (t + 1)) w.1.col e ∧ Service.InOrder w.1.col (up r α c H W (t + 1)) (aimv r α c H l' W v₁ (t + 1)) H := by
    rw [ux, uy]
    exact Service.inOrder_stop (M.upteam D F) M.ord hβ
  have far' : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → q ≠ z → (plc r α c (t + 1) q).2 = rowOf w.1.col H q := fun q hq oq qz => by
    rw [stay (M.rests D A F hq (M.far q hq oq qz))]; exact M.far q hq oq qz
  have old' : ∀ q, W q → (Fo r α c q ∧ Own b (plc r α c 0 q).1) ∧ (rowOf w.1.col H q + 1 / 4 < (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 < H) ∧
      (rowOf w.1.col H q + 1 / 4 < (plc r α c (t + 1) q).2 ∧ (plc r α c (t + 1) q).2 ≤ H) := fun q hq => by
    obtain ⟨a1, a2, a3, -⟩ := M.old q hq
    rw [hy, hx2]
    exact ⟨a1, a2, (band_mix (hβ q).1 (hβ q).2 a3 a2).1⟩
  have keep : ∀ q, W q → (plc r α c t q).2 < H → (plc r α c (t + 1) q).2 < H ∧ (plc r α c t l = point r α c b H q → plc r α c (t + 1) l = point r α c b H q) := fun q hq dr => by
    obtain ⟨-, a2, a3, a4⟩ := M.old q hq
    refine ⟨by rw [hx2]; exact (band_mix (hβ q).1 (hβ q).2 a3 a2).2 dr, fun k => ?_⟩
    rw [stay ((a4 dr).1.trans k.symm)]; exact k
  have C : ∀ {s i}, Fo r α c i → (up r α c H W s i).1 = (plc r α c 0 i).1 := fun h => up_one.trans (D.column _ h)
  have Fl : ∀ {s i}, Fo r α c i → Foll w.1.n (up r α c H W s i).1 := fun {s i} h => by rw [up_one]; exact (D.inner s h).foll
  have L : Leads (up r α c H W (t + 1)) b l := ⟨(D.lead t).1, by rw [up_one]; exact (D.lead (t + 1)).2⟩
  have ul : up r α c H W (t + 1) l = plc r α c (t + 1) l := up_of nl
  have al : aimv r α c H l' W v₁ (t + 1) l = tgt r α c t l := by rw [aimv_of nl ll, hy]
  have off' : ∀ q, W q → ∀ j, j = i ∨ j = g → plc r α c (t + 1) l ≠ point r α c b H j ∧ tgt r α c (t + 1) l ≠ point r α c b H j := fun q hq j hj => by
    obtain ⟨⟨t1, S, -⟩, ⟨hl, u1, a1⟩, -⟩ := M.serve D F hq
    obtain ⟨n1, n2⟩ := M.off q hq j hj
    obtain ⟨fj, oj⟩ := P.foll hj
    have h := not_met t1 S hl (Fl fj) (by rw [C fj]; exact oj) (by rw [u1, pt_eq D fj up_one]; exact n1) (by rw [a1, pt_eq D fj up_one]; exact n2) (hβ l).1 (hβ l).2
    rw [u1, a1, pt_eq D fj up_one] at h
    exact ⟨by rw [hx]; exact h, by rw [hy]; exact n2⟩
  by_cases str : ∃ q, W q ∧ (plc r α c (t + 1) q).2 < H ∧ tgt r α c t l ≠ point r α c b H q
  · -- a follower leaves `H` that `l` is not sent to
    obtain ⟨q, hq, dr, ne⟩ := str
    refine .inr (.inr (.inl ?_))
    obtain ⟨⟨fq, oq⟩, ⟨a1, a2⟩, a3, -⟩ := old' q hq
    obtain ⟨⟨t1, S1, -⟩, ⟨hl1, u1, w1⟩, -⟩ := M.serve D F hq
    obtain ⟨S, -⟩ := serve_high ord' (Fl fq) (by rw [up_at hq])
    have nq : plc r α c (t + 1) l ≠ point r α c b H q := by
      have n1 : up r α c H W t l ≠ signalFor w.1.col (up r α c H W t) b H q := fun k => by
        have h := held t1 S1 hl1 (Fl fq) (by rw [C fq]; exact oq) (by rw [up_at hq]) k
        rw [k, w1, pt_eq D fq up_one] at h
        exact ne h
      have h := not_met t1 S1 hl1 (Fl fq) (by rw [C fq]; exact oq) n1 (by rw [w1, pt_eq D fq up_one]; exact ne) (hβ l).1 (hβ l).2
      rw [u1, w1, pt_eq D fq up_one] at h
      rw [hx]; exact h
    have disc : ∀ z, (z = up r α c H W (t + 1) l ∨ z = aimv r α c H l' W v₁ (t + 1) l) → z ≠ point r α c b H i → z ≠ point r α c b H g → z ≠ point r α c b H q →
        Disc w.1.n (palette w.1.col).card b H (Barred r α c i g q) z := by
      intro z hz ni ng nq'
      obtain ⟨d1, d2, d3⟩ := in_disc tn S L D.b0 hz
      have key : ∀ {u}, Fo r α c u → Own b (plc r α c 0 u).1 → z ≠ point r α c b H u → ∀ k, 1 ≤ k → k ≤ (palette w.1.col).card → z ≠ sig w.1.n (palette w.1.col).card b H (plc r α c 0 u).1 k :=
        fun {u} hu ou nu k k1 k2 he => nu ((sig_right tn S L (Fl hu) (by rw [C hu]; exact ou) k1 k2 hz (by rw [C hu]; exact he)).trans (pt_eq D hu ((C hu).trans (D.column (t + 1) hu).symm)))
      refine ⟨d1, d2, d3, ?_⟩
      rintro u (rfl | rfl | rfl)
      exacts [key P.two.foll.1 P.two.own.1 ni, key P.two.foll.2 P.two.own.2 ng, key fq oq nq']
    have qi : q ≠ i := fun k => by rw [k, low'.1] at a3; linarith
    have qg : q ≠ g := fun k => by rw [k, low'.2] at a3; linarith
    have oi := off' q hq i (.inl rfl)
    have og := off' q hq g (.inr rfl)
    exact ⟨q, ⟨⟨P.two.foll.1, P.two.foll.2, fq⟩, ⟨P.two.own.1, P.two.own.2, oq⟩, ⟨qi, qg⟩, P.two.ne⟩, lj (.inr rfl), .inr ⟨lj (.inl rfl), P.hue⟩, ⟨⟨by linarith, dr⟩, by linarith, a2⟩,
      .inr ⟨disc _ (.inl ul.symm) oi.1 og.1 nq, .inl (disc _ (.inr (by rw [al, hy])) oi.2 og.2 (by rw [hy]; exact ne))⟩⟩
  push Not at str
  left
  by_cases rel : ∃ q, W q ∧ (plc r α c (t + 1) q).2 < H ∧ plc r α c (t + 1) l = point r α c b H q ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c (t + 1) q).2
  · -- `l` is at the signal point for `q`, and `q` does not go up: it waits no more
    obtain ⟨q, hq, dr, ar, dn⟩ := rel
    obtain ⟨⟨fq, oq⟩, ⟨a1, a2⟩, a3, a4⟩ := old' q hq
    obtain ⟨S, Od⟩ := serve_high ord' (Fl fq) (by rw [up_at hq])
    have h := release tn S Od L (Fl fq) (by rw [C fq]; exact oq) (by rw [up_at hq]) (by rw [ul, pt_eq D fq ((C fq).trans (D.column (t + 1) fq).symm)]; exact ar) (by linarith) a4 (by linarith) dn
    have ql' : q ≠ l' := fun k => nl' (k ▸ hq)
    have vx : up r α c H (fun j => W j ∧ j ≠ q) (t + 1) = Function.update (up r α c H W (t + 1)) q ((up r α c H W (t + 1) q).1, (plc r α c (t + 1) q).2) := funext fun j => by
      by_cases hj : j = q
      · subst hj; rw [Function.update_self, up_of (fun k => k.2 rfl), up_one]
      · rw [Function.update_of_ne hj]
        by_cases k : W j
        · rw [up_at ⟨k, hj⟩, up_at k]
        · rw [up_of (fun h => k h.1), up_of k]
    have vy : aimv r α c H l' (fun j => W j ∧ j ≠ q) v₁ (t + 1) = Function.update (aimv r α c H l' W v₁ (t + 1)) q ((up r α c H W (t + 1) q).1, (tgt r α c (t + 1) q).2) := funext fun j => by
      by_cases hj : j = q
      · subst hj; rw [Function.update_self, aimv_of (fun k => k.2 rfl) ql', up_one, ← aim_col D fq]
      · rw [Function.update_of_ne hj]
        by_cases k : W j
        · rw [aimv_at ⟨k, hj⟩, aimv_at k]
        · by_cases k' : j = l'
          · subst k'; rw [aimv_end (fun h => k h.1), aimv_end k]
          · rw [aimv_of (fun h => k h.1) k', aimv_of k k']
    refine ⟨fun j => W j ∧ j ≠ q, v₁, ⟨by rw [vx, vy]; exact h, fun j hj => ⟨(old' j hj.1).1, (old' j hj.1).2.1, (old' j hj.1).2.2, fun dj => ?_⟩, low', fun j hj => off' j hj.1, far', ray₁, mode₁, nook'⟩, fun j hj => ⟨hj.1, keep j hj.1⟩⟩
    exact absurd (pt_inj D tm (old' j hj.1).1.1 (old' j hj.1).1.2 fq oq ((str j hj.1 dj).symm.trans (str q hq dr))) hj.2
  push Not at rel
  exact ⟨W, v₁, ⟨ord', fun q hq => ⟨(old' q hq).1, (old' q hq).2.1, (old' q hq).2.2, fun d => ⟨by rw [hy]; exact str q hq d, rel q hq d⟩⟩, low', off', far', ray₁, mode₁, nook'⟩, fun q hq => ⟨hq, keep q hq⟩⟩

/-- **One event.** -/
theorem Raft.next (M : Raft r α c b b' l l' i g z H W v t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) {j₁ j₂ j₃ : Fin w.1.n} (C : SevenLastHomeOutCalled.Trio r α c b' j₁ j₂ j₃)
    (F : Farthest r α c b' z) : (∃ (W' : Fin w.1.n → Prop) (v' : ℝ × ℝ), Raft r α c b b' l l' i g z H W' v' (t + 1) ∧ ∀ q, W' q → W q ∧
      ((plc r α c t q).2 < H → (plc r α c (t + 1) q).2 < H ∧ (plc r α c t l = point r α c b H q → plc r α c (t + 1) l = point r α c b H q))) ∨
      Gone r α c b b' l l' g H (t + 1) ∨ (∃ q, Strand r α c b H l i g q (t + 1)) ∨ Fled r α c b b' l l' i g z H (t + 1) := by
  rcases SevenLastCaseOne.event O.duo t with ⟨p, hp, -, hx, hoth⟩ | ⟨β, hβ, hx, hy⟩
  · obtain ⟨v', M'⟩ := M.look O ht A P C F hp hoth
    exact .inl ⟨W, v', M', fun q hq => ⟨hq, fun h => by rw [hx]; exact ⟨h, id⟩⟩⟩
  · exact M.move O A P F hβ hx hy

/-- The epochs of `raft_ends`; `S` is `SevenStartEnds.size`, `ρ` is the least move. -/
def raftEpochs (J N S : ℕ) (ρ : ℝ) : ℕ := 4 + fledEpochs J N S ρ

/-- **`Raft` is over in time.** -/
theorem raft_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (F : Farthest r α c b' z) (M : Raft r α c b b' l l' i g z H W v s)
    (hE : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) s T) : False := by
  have D := O.duo
  obtain ⟨j₁, j₂, j₃, C⟩ := SevenLastHomeOutCalled.trio_ex D n8
  obtain ⟨v₄, E, hE⟩ := epochs_add 4 hE
  have hG : r.EpochsBetween (goneEpochs J N) v₄ T := epochs_fewer hE (by unfold fledEpochs; omega)
  obtain ⟨v₁, E₁, E⟩ := epochs_add 1 (b := 3) E
  obtain ⟨v₂, E₂, E⟩ := epochs_add 1 (b := 2) E
  obtain ⟨v₃, E₃, E₄⟩ := epochs_add 1 (b := 1) E
  obtain ⟨u₁, E₁, k₁⟩ := E₁
  obtain ⟨u₂, E₂, k₂⟩ := E₂
  obtain ⟨u₃, E₃, k₃⟩ := E₃
  obtain ⟨u₄, E₄, k₄⟩ := E₄
  have k₁ : u₁ ≤ v₁ := k₁
  have k₂ : u₂ ≤ v₂ := k₂
  have k₃ : u₃ ≤ v₃ := k₃
  have k₄ : u₄ ≤ v₄ := k₄
  have s1 := E₁.1.trans k₁
  have s2 := E₂.1.trans k₂
  have s3 := E₃.1.trans k₃
  have s4 := E₄.1.trans k₄
  have vT := epochs_le hE
  have all : ∀ τ, s ≤ τ → τ ≤ v₄ → ∃ (W' : Fin w.1.n → Prop) (v' : ℝ × ℝ), Raft r α c b b' l l' i g z H W' v' τ ∧ (∀ q, W' q → ∀ a, s ≤ a → a < τ → r.Looks a q → (plc r α c τ q).2 < H) ∧
      (∀ a, v₁ ≤ a → a < τ → r.Looks a l → ∀ q, W' q → (plc r α c τ q).2 < H ∧ plc r α c τ l = point r α c b H q) ∧ ∀ q, W' q → ∀ a, v₂ ≤ a → a < τ → ¬ r.Looks a q := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨W, v, M, fun _ _ a h1 h2 => absurd h2 (not_lt.2 h1), fun a h1 h2 => absurd h2 (not_lt.2 (s1.trans h1)), fun _ _ a h1 h2 => absurd h2 (not_lt.2 (s1.trans (s2.trans h1)))⟩
    | succ τ h1 ih =>
      intro hv
      obtain ⟨V, x, K, d1, d2, d3⟩ := ih (by omega)
      rcases K.next O (by omega) A P C F with ⟨V', x', K', h⟩ | G | ⟨q, S⟩ | R
      · refine ⟨V', x', K', fun q hq a a1 a2 ha => ((h q hq).2 ?_).1, fun a a1 a2 ha q hq => ?_, fun q hq a a1 a2 ha => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a2 | rfl
          · exact d1 q (h q hq).1 a a1 a2 ha
          · rw [← (D.look ha).1]; exact (K.old q (h q hq).1).2.1.2
        · have k : (plc r α c τ q).2 < H ∧ plc r α c τ l = point r α c b H q := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a2 | rfl
            · exact d2 a a1 a2 ha q (h q hq).1
            · obtain ⟨v, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₁ q
              have dq := d1 q (h q hq).1 v x1 (by omega) x3
              exact ⟨dq, (D.look ha).1.symm.trans ((K.old q (h q hq).1).2.2.2 dq).1⟩
          obtain ⟨h1, h2⟩ := (h q hq).2 k.1
          exact ⟨h1, h2 k.2⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a2 | rfl
          · exact d3 q (h q hq).1 a a1 a2 ha
          · obtain ⟨v, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₂ l
            obtain ⟨dq, k⟩ := d2 v x1 (by omega) x3 q (h q hq).1
            have h := ((K.old q (h q hq).1).2.2.2 dq).2 k
            rw [(D.look ha).1] at h
            exact lt_irrefl _ h
      · exact (gone_ends O hB hN hJ P.two.foll.2 G (epochs_earlier hv hG)).elim
      · exact (strand_ends O hB hN hJ A S (epochs_earlier hv hG)).elim
      · exact (fled_ends n8 O hB hN hJ A P F R (epochs_earlier hv hE)).elim
  obtain ⟨v₀, y1, y2, y3, -⟩ := SevenLooseCut.next_look D E₄ l'
  obtain ⟨V, x, K, -, -, d3⟩ := all v₀ (by omega) (y2.le.trans k₄)
  have no : ∀ q, ¬ V q := fun q hq => by
    obtain ⟨u, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₃ q
    exact d3 q hq u x1 (by omega) x3
  have ex : up r α c H V v₀ = plc r α c v₀ := funext fun j => up_of (no j)
  have ey : aimv r α c H l' V x v₀ = tgt r α c v₀ := funext fun j => by
    by_cases h : j = l'
    · subst h
      rw [aimv_end (no _)]
      rcases K.mode with h | ⟨h, -⟩
      · exact h.symm
      · rw [h, (D.look y3).1]
    · exact aimv_of (no j) h
  have h := K.ord
  rw [ex, ey] at h
  exact O.opn v₀ (by omega) (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay v₀).framed, fun _ _ hp => (K.team D F).lead_near hp, H, h⟩))

/-! ## 6. The condition on one state -/

/-- **Rigged**: as `Hitched`, but the follower `z` of the half of `l'` that is farthest from the base may be off its row; the places fit the service on `H`, so it is on `H` then, and `l'` is about to leave its end for it.
Both leaders rest at their ends at the height `H`; `i`, `g` are followers of the half of `l` with different colours that rest on their rows; all other followers of the half of `l'` are on their rows; and every old target is that of a follower of the half of `l` that is still on `H`, and is under `H` and more than `1/4` over its own row. -/
structure Rigged (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i g z : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  mates : Twain r α c b i g
  rest : At r α c (rowOf w.1.col H i) t i ∧ At r α c (rowOf w.1.col H g) t g
  ends : (plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) ∧ plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)
  fits : Serve w.1.col (plc r α c t) (plc r α c t) H ∧ Ord w.1.col (plc r α c t) (plc r α c t) H
  last : Farthest r α c b' z
  far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → q ≠ z → (plc r α c t q).2 = rowOf w.1.col H q
  old : ∀ q, Fo r α c q → tgt r α c t q ≠ plc r α c t q → Own b (plc r α c 0 q).1 ∧ (plc r α c t q).2 = H ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H

theorem Rigged.raft (S : Rigged r α c b b' l l' i g z H t) (D : Duo r α c e b b' l l') : Raft r α c b b' l l' i g z H (fun q => Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q) (b', H) t := by
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := S.ends
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [e1]; exact (offs_base D.b0).le) (by rw [e3]; exact (offs_base D.b0').le)
  have ex : up r α c H (fun q => Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q) t = plc r α c t := funext fun j => by
    by_cases h : Fo r α c j ∧ tgt r α c t j ≠ plc r α c t j
    · rw [up_at h]; exact Prod.ext rfl (S.old j h.1 h.2).2.1.symm
    · exact up_of h
  have ey : aimv r α c H l' (fun q => Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q) (b', H) t = plc r α c t := funext fun j => by
    by_cases h : Fo r α c j ∧ tgt r α c t j ≠ plc r α c t j
    · rw [aimv_at h]; exact Prod.ext rfl (S.old j h.1 h.2).2.1.symm
    · by_cases k : j = l'
      · subst k; rw [aimv_end h, e3]
      · rw [aimv_of h k]
        by_cases k' : j = l
        · rw [k', e1, e2]
        · by_contra no
          exact h ⟨foll_of D k' k, no⟩
  have zero : ((b', H) : ℝ × ℝ) = onWay b' H (point r α c b' H z) 0 := (onWay_zero _ _ _).symm
  refine ⟨by rw [ex, ey]; exact ⟨.inl S.fits, SevenSeenService.serve_notLow tm S.fits.1⟩, fun q hq => ?_, ⟨S.rest.1.1, S.rest.2.1⟩, fun _ _ j hj => ?_, S.far,
    ⟨⟨0, le_rfl, zero_le_one, e3.trans zero⟩, 0, le_rfl, zero_le_one, zero⟩, .inl e4, by rw [e1, e2]; exact ⟨nook_end D, nook_end D⟩⟩
  · obtain ⟨o, x, y1, y2⟩ := S.old q hq.1 hq.2
    exact ⟨⟨hq.1, o⟩, ⟨y1, y2⟩, ⟨by linarith, x.le⟩, fun h => absurd x h.ne⟩
  · have ng := end_not_pt (H := H) D (S.mates.foll hj).1 (S.mates.foll hj).2
    rw [e1, e2]; exact ⟨ng, ng⟩

/-- **A `Rigged` state is over in time**: `raftEpochs`, even `n ≥ 8`, the leaders `Apart`. -/
theorem rigged_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Rigged r α c b b' l l' i g z H s) (hE : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) s T) : False :=
  raft_ends n8 O hB hN hJ A S.mates S.last (S.raft O.duo) hE

/-- Each half has a farthest follower. -/
theorem farthest_ex (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ∃ z, Farthest r α c b' z := by
  obtain ⟨j₁, j₂, j₃, C⟩ := SevenLastHomeOutCalled.trio_ex D n8
  obtain ⟨z, hz, h⟩ := (Finset.univ.filter fun q => Fo r α c q ∧ Own b' (plc r α c 0 q).1).exists_max_image (fun q => |(plc r α c 0 q).1 - b'|) ⟨j₁, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨C.foll.1, C.own.1⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz h
  exact ⟨z, hz.1, hz.2, fun q hq oq => h q ⟨hq, oq⟩⟩

/-- **A `Hitched` state is `Rigged`.** -/
theorem hitched_rigged (S : Hitched r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ∃ z, Rigged r α c b b' l l' i g z H t := by
  obtain ⟨z, F⟩ := farthest_ex D n8
  exact ⟨z, S.mates, S.rest, S.ends, S.fits, F, fun q hq oq _ => S.far q hq oq, S.old⟩

/-- **A `Rigged` state with `z` on `H` and some old target is not `Hitched`, for either order of the leaders**: so `Rigged` takes out states that 8066 leaves. -/
theorem Rigged.not_hitched (S : Rigged r α c b b' l l' i g z H t) (D : Duo r α c e b b' l l') (hz : (plc r α c t z).2 = H) (hq : Fo r α c q) (nq : tgt r α c t q ≠ plc r α c t q) (f k : Fin w.1.n) (y : ℝ) :
    ¬ Hitched r α c b b' l l' f k y t ∧ ¬ Hitched r α c b' b l' l f k y t := by
  refine ⟨fun K => ?_, fun K => ?_⟩
  · have hy : H = y := congrArg Prod.snd (S.ends.1.1.symm.trans K.ends.1.1)
    subst hy
    linarith [K.far z S.last.foll S.last.own, rowOf_le w.1.col H z]
  · exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) hq⟩ (S.old q hq nq).1 (K.old q hq nq).1)

/-- **`l'` reads a service from its end, and `l` rests at its end**: `Rigged`, if two followers of the half of `l` rest on their rows with different colours, those of the half of `l'` but the farthest are on their rows, and the old targets are as `Rigged` says. -/
theorem serves_rigged (D : Duo r α c e b b' l l') (R : Serves r α c b' l' H t) (hz : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (P : Twain r α c b i g)
    (rest : At r α c (rowOf w.1.col H i) t i ∧ At r α c (rowOf w.1.col H g) t g) (F : Farthest r α c b' z) (far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → q ≠ z → (plc r α c t q).2 = rowOf w.1.col H q)
    (old : ∀ q, Fo r α c q → tgt r α c t q ≠ plc r α c t q → Own b (plc r α c 0 q).1 ∧ (plc r α c t q).2 = H ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) :
    Rigged r α c b b' l l' i g z H t := by
  obtain ⟨⟨hl, hS⟩, e3, nf⟩ := R
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [hz.1]; exact (offs_base D.b0).le) (by rw [e3]; exact (offs_base D.b0').le)
  refine ⟨P, rest, ⟨hz, e3, (D.look hl).1.trans e3⟩, ?_, F, far, old⟩
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) (by rw [e3])).1
    rw [e3] at top
    have top : H = X := top
    subst top
    exact SevenSeenService.serve_of tm (D.lead' t) hI
  · exact absurd ⟨a, ha, X, hF⟩ nf

/-! ## 7. The residual -/

/-- **`Splice` without `Rigged` states**: the new part `clear` is a condition on the state at `t` alone. -/
structure Weave (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  splice : Splice r α c b b' l l' H t T
  clear : Apart r α c l l' → ∀ y i g z, ¬ Rigged r α c b b' l l' i g z y t ∧ ¬ Rigged r α c b' b l' l i g z y t

/-- **From `Splice`**: over in time, or `Weave` at the same time. -/
theorem splice_weave (n8 : 8 ≤ w.1.n) (h : Splice r α c b b' l l' H t σ) (σT : σ ≤ T) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) t T) : Weave r α c b b' l l' H t T :=
  ⟨⟨⟨pulp_later h.cord.pulp σT, h.cord.free⟩, h.free⟩, fun A _ _ _ _ => ⟨fun S => rigged_ends n8 O hB hN hJ A S hE, fun S => rigged_ends n8 O.symm hB.symm hN hJ (SevenLastHomeOutHalf.apart_symm A) S hE⟩⟩

/-- **What a `Weave` with two followers on their rows is**, the leaders `Apart`, `l'` with a service from its end, `l` at rest at its end, pair or no pair: some follower of the half of `l'` other than the farthest one, `z`, is off its row, or some old target is not one of a
follower of the half of `l` that waits on `H`, with the target under `H` and more than `1/4` over its row. -/
theorem Weave.why (h : Weave r α c b b' l l' H t T) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Serves r α c b' l' H t) (hz : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (P : Twain r α c b i g)
    (rest : At r α c (rowOf w.1.col H i) t i ∧ At r α c (rowOf w.1.col H g) t g) (F : Farthest r α c b' z) :
    (∃ q, (Fo r α c q ∧ Own b' (plc r α c 0 q).1) ∧ q ≠ z ∧ (plc r α c t q).2 ≠ rowOf w.1.col H q) ∨
    ∃ q, Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q ∧ ¬ (Own b (plc r α c 0 q).1 ∧ (plc r α c t q).2 = H ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) := by
  by_contra no
  rw [not_or] at no
  refine (h.clear A H i g z).1 (serves_rigged D R hz P rest F (fun q hq oq qz => ?_) fun q hq hne => ?_)
  · by_contra k; exact no.1 ⟨q, ⟨hq, oq⟩, qz, k⟩
  · by_contra k; exact no.2 ⟨q, hq, hne, k⟩

/-- **The same beside a pair `f`, `g`, `l` not inside**, if a second follower `i` of the half of `l` rests on its row with another colour than `g`. -/
theorem Weave.why_pair (h : Weave r α c b b' l l' H t T) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1)
    (hi : Fo r α c i) (oi : Own b (plc r α c 0 i).1) (ri : At r α c (rowOf w.1.col H i) t i) (hue : w.1.col i ≠ w.1.col g) (F : Farthest r α c b' z) :
    (∃ q, (Fo r α c q ∧ Own b' (plc r α c 0 q).1) ∧ q ≠ z ∧ (plc r α c t q).2 ≠ rowOf w.1.col H q) ∨
    ∃ q, Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q ∧ ¬ (Own b (plc r α c 0 q).1 ∧ (plc r α c t q).2 = H ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) := by
  obtain ⟨hz, R, -⟩ := h.splice.cord.pulp.pith.core.pending O ht P h0 z0
  exact h.why O.duo A R hz ⟨⟨⟨hi, P.foll.2⟩, ⟨oi, P.own.2⟩, fun k => hue (by rw [k])⟩, hue⟩ ⟨ri, P.rest.2⟩ F

/-- `SpliceLeft` with `Weave` in place of `Splice`. -/
def WeaveLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Weave r α c b b' l l' H τ T)

theorem WeaveLeft.left (h : WeaveLeft r α c b b' l l' H s T) : SpliceLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Weave.splice⟩

theorem weaveLeft_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SpliceLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) σ T) : WeaveLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (splice_weave n8 h3 σT O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutSplice` with `Weave` in place of `Splice`.** -/
structure OutWeave (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ WeaveLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutWeave` is contained in `OutSplice`.** -/
theorem OutWeave.outSplice (h : OutWeave r α c b b' l l' X t T) : OutSplice r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outWeave_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutSplice r α c b b' l l' X t σ) (hE : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) σ T) : OutWeave r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, weaveLeft_of n8 O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutWeave`, or `InLess` as it is. -/
def HomeWeave (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutWeave r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeWeave` is contained in `HomeSplice`.** -/
theorem HomeWeave.homeSplice (h : HomeWeave r α c b b' l l' t T) : HomeSplice r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutWeave.outSplice id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeWeave` for one of the leaders.  Up to `T₃` as in `over_or_homeSplice`, then `raftEpochs` epochs. -/
theorem over_or_homeWeave {T₁ T₂ T₃ T₄ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T₁)
    (hE₂ : r.EpochsBetween (1 + goneEpochs J N) T₁ T₂) (hE₃ : r.EpochsBetween (3 + goneEpochs J N) T₂ T₃) (hE₄ : r.EpochsBetween (4 + goneEpochs J N) T₃ T₄)
    (hE₅ : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) T₄ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeWeave r α c b b' l l' t T ∨ HomeWeave r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeSplice D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₃ hE₄ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₅), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outWeave_of n8 O hB hN hJ h hE₅) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outWeave_of n8 O.symm hB.symm hN hJ h hE₅) id⟩)

end SevenLastHomeOutPithSplice

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
