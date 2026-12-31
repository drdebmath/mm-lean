module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutPithWeft

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Selvage`, one follower at rest on its row and the old target of another

Hub task 8139, after 8124 (`SevenLastHomeOutPithWeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: a part of item (1) of the task and a part of item (3), and no item in full.**

The leaders are `Apart` and in their nooks, for example at rest at their ends.  `i`, `f`, `j` are three followers of one half, and **only `i` has to rest on its row**.  Two kinds of states are over in time:

* **`GradeDips`, the old target is under the row**: `j` is not above its row and its target is under it; place and target of `f` are not under its row.
* **`GradeHung`, the old target is on the row or above it**: place and target of `j` are not under its row; `f` is not above `H`, and it is on its way down but not under its row, or `3/4` above its row at least, place and target (`GradeSet`); and *some* follower `k` but `i`, of either half, has place and target less than `3/4` above its row (`k` may be `f` or `j`).

Nothing is asked about the other followers.  So, for item (1), beside a pair `f` at rest at `H`, `g` at rest on its row, `l` not inside, and a third follower `j` of this half on its row: an old target of `j` **under** its row, or less than `3/4` above it, is settled; and an old target `3/4` above it or more, if any follower but `g`, of either half, on its row has its target less than `3/4` above its row (`Grain.why_pair`).  For item (3) (no two followers of one half on their rows): `j` and `f` need not be on their rows, so for example `j` may be under its row, place and target, or less than `3/4` above it.  The new residual `Grain` is contained in `Selvage`; its new condition is on one state.

The words of `SevenLastHomeOutPithWeft.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`: a service or a final phase; all other looks of a leader are *bad*), *over in time*, the *row* of a follower under the height `H` (`rowOf`), `Apart` (the leaders have one colour, and no follower has it), the *signal point* for a follower (`point`), the *ray* for it, the *nook* (`Nook`) of an end, `Lair` (the leader is in its nook, and its target is there too or straight outside at the same height), the *grade* of a follower and the *number of the state* (`weight`).

## Results

1. **`rail_ends`**: even `n ≥ 8`, leaders `Apart`, `i`, `f`, `j` three followers of one half.  From `GradeHung` or `GradeDips`: over in time, `railEpochs` epochs.
2. **`grade_sunk_ends`**: the state after a wrong call of `i` (`GradeSunk`) is over in time, `sinkEpochs` epochs.
3. **`GradeOut.ends`**: a leader outside, place and target, both leaders high, and one follower not above its row, place and target: over in time, `1 + goneEpochs` epochs.  (`gone_ends` of 8060 asks for a follower at rest on its row.)
4. **`selvage_grain`**: from any `Selvage`, over in time, or a **`Grain`** at the same time: `Selvage`, and the state is not `GradeRail` (`GradeHung` or `GradeDips`), for either order of the leaders, any height, any three followers of one half.  **`Grain.why`** and **`Grain.why_pair`** say what is left.  **`not_pegged`**: a condition on a state under which it is not `Pegged` for any height and any two followers.  `over_or_homeGrain` puts `Grain` into case B with both leaders home.

## Why one follower on its row is enough here

* **`i` and `f` fix the height** (`GradeSky`, `rest_sky`).  A service that `i` fits is one for `H`: if `i` is called, the place of the leader is `1/3` from its end, and in the nook under `H` no point is so for a lower end (`grade_disc_high`).  A final view for `X > H` needs the other leader at the height `X` (`final_top`); one for `X < H` has `i` and `f` both off their rows, and only one follower can be (`off_one`).
* **So the leaders do what they did in 8124** (`grade_lead_look`), and a follower beside `i` is not sent upwards, or reads a final phase and stays `3/4` on its side of its row (`any_ask`, `half_ask`).
* **`i` itself can be sent wrongly**: if every other follower of the half is exactly the same `η ≤ 1/3` over its row, `i` reads a signal for `H + η`.  Then `f` is within `1/3` of its row and `i` goes under its own: `GradeSunk`.  (That this is possible is by hand, with no Lean statement.)  In `GradeDips` it cannot be, as `j` is not above its row.
* **A follower under its row makes the leader of the other half dark** (`dark_of_sunk`): it has no good view, so each look takes it outwards by a least move, and it gets outside (`dark_out`, `sink_ends`).
* **`GradeHung` without such an event** (`hung_still`): if `f` or `j` is on its row after one epoch, it rests there, and the state is `Pegged` (8124).  Else both are above their rows, so nobody reads a final phase, and 25 epochs of services make the state clean (`Busy.clean`).  Each bad look of a leader lowers the number of the state by a least move (`GradeHung.weight_next`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written, and `uT : u ≤ T` where "`uT`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Apart* is `A : Apart r α c l l'`.
*Crew* is `P : GradeCrew` (`i`, `f`, `j` are three followers of the half of `b`).  *Team* is `tm : Team` for the places at `t`.  *Sky* is `R : GradeSky` at `t`.  *Inside'* is `z'` (the place of the other leader is not outside).  *Kept* is `K` (no target of a leader is outside).  *Nook*, *Nook'* are `N`, `N'` (the places of `l`, `l'` are in their nooks under `H`).  `hE`, `E` give the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeGrain`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` up to `T₁`, `hE₂` from `T₁` to `T₂`, `hE₃` from `T₂` to `T₃`, `hE₄` from `T₃` to `T₄`, `hE₅` from `T₄` to `T₅`, `hE₆` from `T₅` to `T₆`, `hE₇` from `T₆` to `T₇`, `hE₈` from `T₇` to `T` | PROVED: over in time, or `HomeGrain` for one of the two leaders; the epochs of `over_or_homeSelvage`, then `railEpochs` |
| `HomeGrain.homeSelvage`; `OutGrain.outSelvage`; `GrainLeft.left`; **`Grain.selvage`** (a field) | `h`, the smaller residual | PROVED: the residual of 8124, at the same times |
| `outGrain_of`; `grainLeft_of` | Eight, Open, Low, `h : OutSelvage` up to `σ`; `h : SelvageLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutGrain`; `GrainLeft`; `railEpochs` |
| **`selvage_grain`** | Eight, `h : Selvage` from `t` up to `σ`, `σT : σ ≤ T`, Open, Low, `hE` from `t` to `T` | PROVED: `Grain` at the same time; `railEpochs` |
| **`Grain.why`** | `h : Grain`, Duo, Apart, `R : Serves` (`l'` looks at its end and has a service), `hz` (`l` rests at its end), `P` (`i`, `f`, `j` are three followers of the half of `b`, or of the half of `b'`), `hi` (`i` rests on its row) | PROVED: if place and target of `f` are not under its row, `j` is above its row or its target is not under it; if `f` is `GradeSet` and not above `H`, and `j` not under its row, every follower but `i` has its place or its target `3/4` above its row at least; one state |
| **`Grain.why_pair`** | `h : Grain`, Open, `ht`, Apart, `P : Pair` (`f` rests at `H`, `g` on its row), `h0`, `z0` (`l` is not inside, place and target), `hj`, `jn`, `dj` (`j` is a third follower of the half of `l`, on its row) | PROVED: every follower on its row but `g`, of either half, has its target `3/4` above its row at least; one state |
| **`not_pegged`** | Duo, `hl` (both leaders are at the height `H`), `h` (no two different followers have each its target at its place, from its row up to `1/3` above it) | PROVED: not `Pegged`, for any two followers and any height, both orders of the leaders, one state |
| **`rail_ends`** | Eight, Open, Low, Apart, Crew, `S` (`GradeHung` or `GradeDips` at `s`), `hE` | PROVED: contradiction; `railEpochs` |
| **`hung_ends`** | Eight, Open, Low, Apart, Crew, `S : GradeHung` at `s`, `hE` | PROVED: contradiction; `railEpochs` |
| **`dips_ends`**; **`grade_sunk_ends`** | Open, Low, Apart, Crew, `S : GradeDips`, or `S : GradeSunk`, at `s`, `hE` | PROVED: contradiction; `sinkEpochs` |
| `GradeHung.chunk` | `S`, Eight, Open, Low, Apart, Crew, `E` (26 epochs up to `u`), `hE` (`1 + gradeTail` after `u`) | PROVED: at some time up to `u`, `GradeHung`, no target outside, and the number is a least move lower |
| `GradeHung.lasts`; `GradeHung.kept` | `S` at `s`, Eight, Open, Low, Apart, Crew, `hE` | PROVED: `GradeHung`, and not `Pegged` for `i` and another one at the height `H`, as long as `gradeTail` epochs are left; no target is outside if `1 + gradeTail` are left |
| **`hung_still`** | Eight, Open, `uT`, Apart, Crew, `S` (`GradeHung` from `s` to `u`), `K` (Kept all the time), `good` (all looks of the leaders are good), `free` (never `Pegged` for `i` and another one), `E` (26 epochs) | PROVED: contradiction |
| `GradeHung.weight_next`; `GradeHung.grade_next` | `S` at `t`, `S'` at `t + 1`, Open, `ht`, Apart, Crew, and for the first Kept at `t` and `t + 1` (`K`, `K'`), for the second `hq` (`q` is a follower) | PROVED: the number does not rise, and falls by a least move after a bad look or a change of a grade; no grade rises; one event |
| `GradeHung.weight_nonneg`; `GradeHung.weight_le` | `S`, Duo, Kept | PROVED: the number is at least `0`, at most `(4 + ρ) · 4n + 10/3`, one state |
| **`GradeHung.next`** | `S` at `t`, Open, `ht`, Apart, Crew | PROVED: `GradeHung`, `GradeSunk`, or `GradeOut` for one of the leaders, at `t + 1`; one event |
| **`GradeDips.next`**; **`GradeSunk.next`** | `S` at `t`, Open, `ht`, Apart, Crew | PROVED: the same state, or `GradeOut` for one of the leaders, at `t + 1`; one event |
| `GradeHung.sky`; `GradeDips.sky`; `GradeSunk.sky`; `GradeHung.team` | `S`, Duo, and but for the last Apart, Crew | PROVED: `GradeSky`; `Team`, one state |
| `GradeHung.no_read` | `S`, Apart, Crew, `oth` (all followers but `i` are on their rows for `X`), `h1`, `h2` (the place of `i` and `y` are within `1/4` of the row of the leaders' colour for `X`) | PROVED: impossible, one state |
| **`sink_ends`** | Open, Low, Apart, `hh` (`h` is of the half of `b`), `nx` (`Q` lasts for one event, or `GradeOut` for one of the leaders), `vw` (`Q` gives `Lair` for both leaders, `GradeSky`, `h` not above its row and its target under it), `S : Q s`, `hE` | PROVED: contradiction; `sinkEpochs` |
| `dark_of_sunk` | Duo, Apart, Team, Sky, `hh`, `k` (`h`, of the half of `b`, is under its row) | PROVED: `l'` has no good view, one state |
| `dark_out` | Open, `uT`, `hi` (`i` is a follower); up to `u` the place of `l` is in its nook, more than `3/4` above `i`, with no homecoming and no good view of `l`; its target is at most `m` least moves inside; `m + 2` epochs up to `u` | PROVED: contradiction |
| **`GradeOut.ends`** | `G : GradeOut` at `s`, Open, Low, `hi`, `hE` | PROVED: contradiction; `1 + goneEpochs` |
| `GradeOut.next`; `GradeOut.no_home` | `G` at `t`, Open, `ht`, `hi` | PROVED: `GradeOut` at `t + 1`, one event; no homecoming, one state |
| `lairs_next` | Open, `ht`, Apart, `L`, `L'` (`Lair` for both leaders at `t`), Sky, `low` (`i` is not above its row at `t + 1`, place and target) | PROVED: `Lair` for both, or `GradeOut` for one, at `t + 1`; one event |
| **`grade_lead_look`** | Nook, Open, `ht`, Apart, Inside', Sky, `hl` (`l` looks) | PROVED: a good view gives `PegFair`; a bad one a target straight outwards, `1/2` outside or a least move farther out; one event |
| `grade_lair_next`; `grade_num_next` | `L : Lair` at `t`, Open, `ht`, Apart, Inside', Sky, and for the second `N'` (the new target is in the nook) | PROVED: `Lair`, or `l` is outside (`Off`), at `t + 1`; the number of `l` does not rise, and falls by a least move after a bad look; one event |
| **`half_ask`** | Open, `ht`, Apart, Team, Nook, `hq`, `hl` (`q`, of the half of `b`, looks), `hH` (no homecoming), `sg` (the others of the half fit no signal for a height in `(H, H + 1/3]`), `fn` (the others fit a final phase only for `H`) | PROVED: `q` keeps its height; or goes down, not under its row; or stays `3/4` under its row; or `3/4` above it, under `H`; one event |
| `rest_ask`; `set_look` | the same without `sg`, `fn`; `hi`, `iq`, `ri` (another follower `i` of the half is on its row); for the second also `h` (`q` is not under its row) | PROVED: the same; and place and new target are `GradeSet`, the target not above `H` if the place is not; one event |
| `any_ask` | Open, `ht`, Apart, Team, `hq`, `hl` (the follower `q` looks), `hH`, `hi`, `iq`, `ri` (another follower `i` is on its row) | PROVED: `q` is not sent upwards, or stays `3/4` under its row, or `3/4` above it; one event |
| `rest_sky` | Duo, Apart, Nook, Nook', `hi`, `hf`, `fi` (`i ≠ f` of the half of `b`), `ri` (`i` is on its row), `uf` (`f` is not under its row) | PROVED: `GradeSky`, one state |
| `final_fix` | Duo, Apart, Team, Nook, Nook', `hi`, `li` (`i` is a follower, not above its row), `hf`, `fi`, `uf` (`f ≠ i` too, not under its row), `hg` (for `X < H` a follower but `f` is off its row for `X`), `hp`, `hF` (the leader `p` has a final view for `X`) | PROVED: `X = H`, and a follower is on its row, one state |
| `final_top` | Duo, Team, `hp`, `hq`, `qp` (`p`, `q` are the two leaders), `hF` (`p` has a final view for `X`), `hi` (`q` is above `X - 3/2`) | PROVED: `q` is at the height `X`, or a follower has its colour, or all followers are on their rows for `X`; one state |
| `grade_serve_low`; `no_home_low` | Duo, Nook, `hi`, `li` (`i` is not above its row), and for the first Team, `i` of the half of `b`, `V : Serve` for `X` | PROVED: `H - 1/3 ≤ X ≤ H`, and `i` is on its row for `X` or `H ≤ X`; no homecoming; one state |
| `grade_disc_high` | Nook, Duo, `h1` (the point is `1/3` from the end `(b, X)`), `h2` (it is not above `X`) | PROVED: `H ≤ X` |
| `grade_lead_band` | Apart, `hq` (`q` is a follower), `h1`, `h2` (`x`, `y` are within `1/4` of the row of the leaders' colour for `X`) | PROVED: both are `3/4` under the row of `q`, or `3/4` above it and at most `X - 5/4` |
| `grade_ge_next`; `grade_le_next`; `grade_set_next` | Duo, `h` (at `t`), `k` (after a look) | PROVED: a lower bound, an upper bound, `GradeSet`, for place and target, at `t + 1`; one event |
| `GradeSet.ge`; `GradeSet.rest` | `h : GradeSet`, and for the second `k` (the place is on the row) | PROVED: place and target are not under the row; the target is on the row |
| `GradeSky`, `GradeOut`, `sinkEpochs`, `GradeSet`, `GradeHung`, `GradeDips`, `GradeSunk`, `GradeCrew`, `gradeTail`, `railEpochs`, `GradeRail`, `Grain`, `GrainLeft`, `OutGrain`, `HomeGrain` | | DEFINED |

`grade_lead_look`, `grade_lair_next`, `grade_num_next` and the `weight` lemmas follow the proofs of 8124, with `GradeSky` in place of `Sky`.  There is no computation behind this file: no program was run for it.

**Not covered here.**

* **`Grain`**, its cases.  Neither a run with it is given, nor a proof that there is none (item (5) of the task):
  * **the rest of item (1)**, the leaders `Apart`, a follower `i` at rest on its row:
    * the old target is `3/4` above the row or more, and every follower but `i`, of either half, has its place or its target `3/4` above its row at least;
    * there is no third follower `f` of the half as asked: for `GradeDips` one with place and target not under its row, for `GradeHung` one that is not above `H` and `GradeSet`;
    * the old target takes `j` through its row or up to it from below: the place is above the row and the target under it, or the place is under the row and the target is not;
  * two followers of one half on their rows, both with old targets, nobody of the pair at rest;
  * **item (2)**: `l` inside or entering beside a pair, with a final view of `l'` or a final phase read by a follower, but for the states above and the pegged ones: left as in 8029;
  * **the rest of item (3)**: no two followers of one half are on their rows, and the state is not one of those above; for example, no follower at all rests on its row;
  * **item (4)**: the leaders are not `Apart`.  Untouched here.
* **The condition `Pulp.met` is on a later state**, and is still a part of `Grain`, through `Selvage`, `Weft`, `Weave`, `Splice` and `Cord`.  `Cord.free`, `Splice.free`, `Weave.clear`, `Weft.clear`, `Selvage.clear` and `Grain.clear` are on the state at `t`.
* **Strictness**: `Grain` is contained in `Selvage`, and what is taken out is over in time; that a `Selvage` with a `GradeRail` state occurs in a run is not proved.  `not_pegged` is about states only.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 8124 as they are.  Later files on some of them are not joined here.
* Whether `OutGrain` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeGrain` is stated for one only.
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

namespace SevenLastHomeOutPithGrade

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutHalfway (Lift Apart)
open SevenLastHomeOutHalf (steepMoves rowOf_sub near_final off_one off_lead rest_next apart_symm)
open SevenLastHomeOutBlot (ripeEpochs)
open SevenLastHomeOld (in_of_snd)
open SevenLastInside (mix_le)
open SevenLastHomeOutRipe
open SevenLastHomeOutRind
open SevenLastHomeOutCrust
open SevenLastHomeOutCore
open SevenLastHomeOutPith
open SevenLastHomeOutPithMeets
open SevenLastHomeOutPithCord
open SevenLastHomeOutPithSplice
open SevenLastHomeOutPithWeave
open SevenLastHomeOutPithWeave renaming Down → OnRow
open SevenLastHomeOutPithMeets renaming pt → point, end_stays → stays_home, on_way → strictly_in
open SevenLastHomeOutPithWeft

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f h i j p q z k : Fin w.1.n}
  {s t u v σ T N J τ m : ℕ} {H B X β y γ ρ : ℝ} {x x' : ℝ × ℝ} {U : Fin w.1.n → Prop}

/-! ## 1. Heights that a leader in its nook can stand for -/

/-- **A place in the nook under `H` that is `1/3` from the end `(b, X)`**, not above `X`: `X` is not under `H`. -/
theorem grade_disc_high (N : Nook r α c b H x) (D : Duo r α c e b b' l l') (h1 : offs b x.1 ^ 2 + (X - x.2) ^ 2 = 1 / 9) (h2 : x.2 ≤ X) : H ≤ X := by
  by_contra k
  have k := not_le.1 k
  nlinarith [N.disc D, N.1.2, mul_nonneg (sub_pos.2 k).le (sub_nonneg.2 h2), mul_pos (sub_pos.2 k) (sub_pos.2 k)]

/-- **The final reading of a follower `q`** that takes the colour of the leaders for its own: place and target are both `3/4` under its row at least, or both `3/4` above it at least and under `X`. -/
theorem grade_lead_band {x y : ℝ} (A : Apart r α c l l') (hq : Fo r α c q) (h1 : |x - rowOf w.1.col X l| ≤ 1 / 4) (h2 : |y - rowOf w.1.col X l| ≤ 1 / 4) :
    (x ≤ rowOf w.1.col X q - 3 / 4 ∧ y ≤ rowOf w.1.col X q - 3 / 4) ∨
      ((rowOf w.1.col X q + 3 / 4 ≤ x ∧ rowOf w.1.col X q + 3 / 4 ≤ y) ∧ x ≤ X - 5 / 4 ∧ y ≤ X - 5 / 4) := by
  have h3 : 1 ≤ |rowOf w.1.col X q - rowOf w.1.col X l| := SevenLastHomeOutHalf.leadRow_far A hq X
  have h5 := rowOf_le w.1.col X l
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  rcases le_abs'.1 h3 with h3 | h3
  · exact .inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact .inl ⟨by linarith, by linarith⟩

/-- **Where the other leader `q` is in a final view of `p`**, if it is not `3/2` under `X`: at the height `X`; or a follower has its colour; or all followers are on their rows. -/
theorem final_top {a : Fin w.1.m} (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p) (hq : Leads (plc r α c t) y q) (qp : q ≠ p)
    (hF : InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X) (hi : X - 3 / 2 < (plc r α c t q).2) :
    (plc r α c t q).2 = X ∨ (∃ f, Fo r α c f ∧ w.1.col f = w.1.col q) ∨ ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f := by
  rcases hF.2 y hq.1 (plc r α c t q, if q = p then a else w.1.col q) (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩) hq.2 with ⟨-, -, h⟩ | h | ⟨-, -, -, v, hv, hf, hc, -, -⟩ | ⟨h, -⟩
  · exfalso
    have h : (plc r α c t q).2 = row X (rk (palette w.1.col) (if q = p then a else w.1.col q)) := h
    rw [ite_eq_right qp] at h
    have := rowOf_le w.1.col X q
    unfold rowOf at this
    linarith
  · exact .inl (congrArg Prod.snd h)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    have jp := SevenLooseHalt.ne_of tm hf hp
    simp only [ite_eq_right jp, ite_eq_right qp] at hc
    exact .inr (.inl ⟨j, D.inner 0 (SevenLooseHalt.inner_of tm hf), hc⟩)
  · refine .inr (.inr fun f hf => ?_)
    have ff := (D.inner t hf).foll
    exact h _ (SevenSeenInside.mem_seenBy (SevenLooseHalt.ne_of tm ff hp)) ff

/-! ## 2. What one follower on its row, or under it, fixes -/

/-- **What holds at one time**, for both halves alike: no homecoming; every final view of a leader is one for `H`, with somebody on its row; every service is one for `H`; and `i` is not above its row. (`Sky` of 8124 with one follower in place of two.) -/
structure GradeSky (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop where
  home : ¬ ∃ X, HomeX (plc r α c t) X
  final : ∀ β p a X, Leads (plc r α c t) β p → InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X → X = H ∧ ∃ f, Fo r α c f ∧ OnRow r α c H t f
  serve : ∀ X, Serve w.1.col (plc r α c t) (plc r α c t) X → X = H
  foll : Fo r α c i
  low : (plc r α c t i).2 ≤ rowOf w.1.col H i

theorem no_home_low (D : Duo r α c e b b' l l') (N : Nook r α c b H (plc r α c t l)) (hi : Fo r α c i) (li : (plc r α c t i).2 ≤ rowOf w.1.col H i) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, a1, a2, -⟩
  have a3 := a1 i (D.inner t hi)
  have a4 := (a2 b l (D.lead t)).2
  linarith [N.high D, N.1.1, rowOf_le w.1.col H i]

/-- **Final views are for `H`**: `i` is not above its row, `f` not under it, and for `X` under `H` some third follower `g` is off its row for `X`. -/
theorem final_fix {a : Fin w.1.m} (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (N' : Nook r α c b' H (plc r α c t l'))
    (hi : Fo r α c i) (li : (plc r α c t i).2 ≤ rowOf w.1.col H i) (hf : Fo r α c f) (fi : f ≠ i) (uf : rowOf w.1.col H f ≤ (plc r α c t f).2)
    (hg : ∀ X, X < H → ∃ g, Fo r α c g ∧ g ≠ f ∧ (plc r α c t g).2 ≠ rowOf w.1.col X g)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X) : X = H ∧ ∃ f, Fo r α c f ∧ OnRow r α c H t f := by
  have k1 := (abs_le.1 (near_final D hp hF hi)).1
  have k2 := rowOf_sub (w := w) X H i
  have le : X ≤ H := by
    by_contra no
    have no := not_le.1 no
    obtain ⟨y, q, hq, qp, q1, q2, qc⟩ : ∃ y q, Leads (plc r α c t) y q ∧ q ≠ p ∧ H - 1 / 3 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H ∧ w.1.col q = w.1.col l := by
      rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨b', l', D.lead' t, (lead_ne D).symm, N'.high D.symm, N'.1.2, A.1.symm⟩
      · exact ⟨b, l, D.lead t, lead_ne D, N.high D, N.1.2, rfl⟩
    rcases final_top D tm hp hq qp hF (by linarith) with h | ⟨f, hf, h⟩ | h
    · linarith
    · exact A.2 f hf (h.trans qc)
    · linarith [h i hi]
  have ge : H ≤ X := by
    by_contra no
    have no := not_le.1 no
    obtain ⟨g, hg, gf, g1⟩ := hg X no
    exact gf (off_one D A tm hp hF hg g1 hf fun k => by linarith [rowOf_sub (w := w) X H f])
  obtain rfl := le_antisymm le ge
  refine ⟨rfl, ?_⟩
  by_cases hr : OnRow r α c X t i
  · exact ⟨i, hi, hr⟩
  · exact ⟨f, hf, by_contra fun k => fi (off_one D A tm hp hF hf k hi hr)⟩

/-- **A service with `i` not above its row under `H`** is one for `X ≤ H`; and `i` is exactly on its row for `X`, or `X` is not under `H`. -/
theorem grade_serve_low (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (hi : Half r α c b i) (li : (plc r α c t i).2 ≤ rowOf w.1.col H i)
    (V : Serve w.1.col (plc r α c t) (plc r α c t) X) : (H - 1 / 3 ≤ X ∧ X ≤ H) ∧ ((plc r α c t i).2 = rowOf w.1.col X i ∨ H ≤ X) := by
  obtain ⟨⟨k1, -⟩, rd⟩ := half_read D tm V
  have b1 : H - 1 / 3 ≤ X := (N.high D).trans k1
  have k2 := rowOf_sub (w := w) X H i
  have k3 := rowOf_le w.1.col H i
  rcases rd i hi.1 hi.2 with h | h | ⟨⟨h, -⟩, h'⟩
  · linarith
  · exact ⟨⟨b1, by linarith⟩, .inl h⟩
  · refine ⟨⟨b1, by linarith⟩, .inr ?_⟩
    have pf := pt_facts (H := X) D hi.1 hi.2
    rw [pt_eq D hi.1 rfl] at h'
    exact grade_disc_high N D (by rw [h']; exact pf.2.2.2) (by rw [h']; exact pf.2.1.le)

/-- **One look of a leader** in its nook under `GradeSky`: a good one (`PegFair`); or a bad one, straight outwards, `1/2` outside or at least a least move. (`peg_lead_look` of 8124.) -/
theorem grade_lead_look (N : Nook r α c b H (plc r α c t l)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) (R : GradeSky r α c H i t) (hl : r.Looks t l) :
    (Snd w.1.col (plc r α c t) l → PegFair r α c b H (PegUp r α c H t) (plc r α c t l) (tgt r α c (t + 1) l)) ∧
    (¬ Snd w.1.col (plc r α c t) l → (offs b (plc r α c t l).1 < offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 = (plc r α c t l).2) ∧
      (offs b (tgt r α c (t + 1) l).1 = 1 / 2 ∨ offs b (plc r α c t l).1 + δ / α ≤ offs b (tgt r α c (t + 1) l).1)) := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 z'
  have hT := (D.look hl).2.2
  have fo : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Fo r α c j := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  have ow : ∀ {j}, Fo r α c j → Own b (plc r α c t j).1 → Half r α c b j := fun {j} h o => ⟨h, by rw [← D.column t h]; exact o⟩
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · by_cases fin : ∃ a ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l a) Ξ
    · obtain ⟨a, ha, X, hF⟩ := fin
      obtain ⟨rfl, j, hj, dj⟩ := R.final b l a X (D.lead t) hF
      obtain ⟨s, s0, s1, h, -⟩ := SevenLastHomeOutLift.final_rises tm D.even (D.lead t) hT R.home (O.no_wait ht) (fun γ q hq => by
        rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [SevenLastHomeOld.not_out D.b0 N.1.1, SevenLastHomeOld.not_out D.b0' z']) ha hF ⟨j, (D.inner t hj).foll, sub_eq_zero.2 dj⟩ (D.lead' t) D.ne.symm
        (fun f hf => by rw [← A.1]; exact A.2 f (fo hf))
      refine .inr ⟨fun g hg k => ?_, s, s0, s1, h⟩
      have k : rowOf w.1.col X g < (plc r α c t g).2 := k
      obtain ⟨-, -, h | h⟩ := off_lead D A tm (D.lead t) hF hg.1 k.ne'
      · exact absurd h.1 (not_lt.2 k.le)
      · exact h.2 (by rw [D.column t hg.1]; exact hg.2)
    · left
      obtain ⟨a, ha, -, X, hI | hF⟩ := hS
      swap
      · exact absurd ⟨a, ha, X, hF⟩ fin
      have V := (SevenSeenService.serve_of tm (D.lead t) hI).1
      obtain rfl := R.serve X V
      obtain ⟨S', O'⟩ := SevenSeenService.lead_look tm (D.lead t) hT hI fin
      obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, e2, c1, c2⟩ := S'.lead b l (D.lead t)
      obtain ⟨o1, o2⟩ := O' b l (D.lead t)
      have ff := ow (fo hf) of
      rw [Function.update_self] at e2 o2
      refine ⟨f, ff, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, ⟨by rw [← pt_eq D ff.1 rfl]; exact e1, by rw [← pt_eq D ff.1 rfl]; exact e2⟩,
        ⟨fun h => lt_of_le_of_ne (peg_serve_ge D tm V ff.1) (Ne.symm (c1 h)), fun h => not_lt.2 (le_of_eq (c2 h))⟩, fun h g hg lt => ?_⟩
      have cl : Clear w.1.col (plc r α c t) b X f := by
        rcases h with h | h
        exacts [o1 f hf of s h s1 e1, o2 f hf of s' h s1' e2]
      exact not_lt.2 (le_of_eq (cl g (D.inner t hg.1).foll (by rw [D.column t hg.1]; exact hg.2) (by rw [D.column t hg.1, D.column t ff.1]; exact lt)))
  · have low : (plc r α c t i).2 + 3 / 4 < (plc r α c t l).2 := by linarith [R.low, N.high D, rowOf_le w.1.col H i]
    have o : offs b (plc r α c t l).1 < 2 / 5 := by linarith [N.1.1]
    obtain ⟨m1, m2⟩ := bad_level D.n5 (D.lead t) D.b0 hT R.home (O.no_wait ht) hS o (D.inner t R.foll) low
    have k := bad_gain D.n5 (D.lead t) D.b0 hT R.home (O.no_wait ht) hS o (D.inner t R.foll) low D.step_pos.le
    refine ⟨⟨?_, m2⟩, k⟩
    rcases k with k | k
    · linarith [N.1.1]
    · linarith [D.step_pos]

/-- One event for a leader in its nook, or sent outside from there: the same, or it is outside. -/
theorem grade_lair_next (L : Lair r α c b H (plc r α c t l) (tgt r α c t l)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) (R : GradeSky r α c H i t) :
    Lair r α c b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∨ SevenLastHomeOutPithWeave.Off r α c b l H (t + 1) := by
  have D := O.duo
  unfold SevenLastHomeOutPithWeave.Off
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact L.mix D g0 g1
  · obtain ⟨k1, k2⟩ := grade_lead_look L.1 O ht A z' R hl
    rw [e1]
    by_cases hS : Snd w.1.col (plc r α c t) l
    · exact .inl ⟨L.1, .inl ((k1 hS).nook D L.1)⟩
    · exact .inl ⟨L.1, L.1.out D (k2 hS).1.1.le (k2 hS).1.2⟩

/-- **One look of a follower `q` of the half of `b`**, if the other followers fix the height of the signal and of the final phase that it can read: it stays; or it goes down, not under its row; or it reads a final phase, and stays `3/4` under its row, or `3/4` above it and under `H`. -/
theorem half_ask (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (hq : Half r α c b q) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (sg : ∀ Ξ, H ≤ Ξ → Ξ ≤ H + 1 / 3 → (∀ f, Half r α c b f → f ≠ q → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f) → Ξ = H)
    (fn : ∀ X, (∀ f, f ≠ q → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) → X = H) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨ (rowOf w.1.col H q ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∨
      ((plc r α c t q).2 ≤ rowOf w.1.col H q - 3 / 4 ∧ (tgt r α c (t + 1) q).2 ≤ rowOf w.1.col H q - 3 / 4) ∨
      ((rowOf w.1.col H q + 3 / 4 ≤ (plc r α c t q).2 ∧ rowOf w.1.col H q + 3 / 4 ≤ (tgt r α c (t + 1) q).2) ∧ (plc r α c t q).2 ≤ H - 5 / 4 ∧ (tgt r α c (t + 1) q).2 ≤ H - 5 / 4) := by
  have D := O.duo
  rcases see O ht A tm hq hH hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z1, z2⟩ | ⟨-, X, oth, h1, h2⟩
  · exact .inl h
  · have cc := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) hq.1⟩ hq.2 hq.1.foll k1 k2).2.2.2
    rw [← hs] at cc
    obtain rfl := sg Ξ (grade_disc_high N D cc m2.le) (by linarith [N.1.2]) fun f hf fq => oth f hf.1 hf.2 fq
    obtain ⟨-, rfl⟩ := N.sig D tm hq.1 hq.2 k1 k2 hs
    exact .inr (.inl ⟨z1, z2⟩)
  · obtain rfl := fn X oth
    exact .inr (.inr (grade_lead_band A hq.1 h1 h2))

/-- **One look of any follower `q` beside `i` on its row**: it is not sent upwards; or it reads a final phase and stays `3/4` under its row, or `3/4` above it. -/
theorem any_ask (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (hq : Fo r α c q) (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hi : Fo r α c i) (iq : i ≠ q) (ri : OnRow r α c H t i)
    (hl : r.Looks t q) : (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 ∨
      ((plc r α c t q).2 ≤ rowOf w.1.col H q - 3 / 4 ∧ (tgt r α c (t + 1) q).2 ≤ rowOf w.1.col H q - 3 / 4) ∨ (rowOf w.1.col H q + 3 / 4 ≤ (plc r α c t q).2 ∧ rowOf w.1.col H q + 3 / 4 ≤ (tgt r α c (t + 1) q).2) := by
  have fin : ∀ {l l' : Fin w.1.n}, Apart r α c l l' → (∃ X, (∀ f, f ≠ q → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) ∧ |(plc r α c t q).2 - rowOf w.1.col X l| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) q).2 - rowOf w.1.col X l| ≤ 1 / 4) →
      ((plc r α c t q).2 ≤ rowOf w.1.col H q - 3 / 4 ∧ (tgt r α c (t + 1) q).2 ≤ rowOf w.1.col H q - 3 / 4) ∨ (rowOf w.1.col H q + 3 / 4 ≤ (plc r α c t q).2 ∧ rowOf w.1.col H q + 3 / 4 ≤ (tgt r α c (t + 1) q).2) := fun A ⟨X, oth, h1, h2⟩ => by
    have hX : X = H := by
      have k := oth i iq hi
      unfold OnRow at ri
      linarith [rowOf_sub (w := w) H X i]
    subst hX
    exact (grade_lead_band A hq h1 h2).imp id And.left
  rcases half_or O.duo hq with h | h
  · rcases see O ht A tm h hH hl with k | ⟨Ξ, k, -, -, -, -, -, -, z2⟩ | ⟨-, k⟩
    exacts [.inl k.le, .inl z2, .inr (fin A k)]
  · rcases see O.symm ht (apart_symm A) tm h hH hl with k | ⟨Ξ, k, -, -, -, -, -, -, z2⟩ | ⟨-, k⟩
    exacts [.inl k.le, .inl z2, .inr (fin (apart_symm A) k)]

/-! ## 3. A leader outside, and a dark leader -/

/-- **`l'` is outside**, place and target, both leaders are high, and `i` is not above its row, place and target. (`Gone` of 8060 without the rest of the follower.) -/
structure GradeOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  high : SevenLastHomeOutPithMeets.High b H (plc r α c t l) (tgt r α c t l) ∧ SevenLastHomeOutPithMeets.High b' H (plc r α c t l') (tgt r α c t l')
  low : (plc r α c t i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c t i).2 ≤ rowOf w.1.col H i

theorem GradeOut.no_home (G : GradeOut r α c b b' l l' i H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Fo r α c i) : ¬ ∃ X, HomeX (plc r α c t) X := by
  have D := O.duo
  rintro ⟨X, h1, h2, -⟩
  have hX := h1 i (D.inner t hi)
  have hl := G.low.1
  rw [hX] at hl
  have low := rowOf_le w.1.col H i
  have key : ∀ {β p}, Leads (plc r α c t) β p → SevenLastHomeOutPithMeets.High β H (plc r α c t p) (tgt r α c t p) → offs β (plc r α c t p).1 = 2 / 5 ∧ (plc r α c t p).2 = X + 1 / 10 := by
    intro β p hp K
    obtain ⟨⟨-, a2⟩, a3⟩ := h2 β p hp
    rcases K with ⟨k, -⟩ | ⟨k, -⟩
    · linarith
    · have := le_antisymm a2 k
      exact ⟨this, by rw [a3, this]; norm_num⟩
  refine O.no_wait ht ⟨X + 1 / 10, fun β p hp => ?_, fun f hf => by rw [h1 f hf]; linarith⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [key hp G.high.1, key hp G.high.2]

theorem GradeOut.next (G : GradeOut r α c b b' l l' i H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Fo r α c i) : GradeOut r α c b b' l l' i H (t + 1) := by
  have D := O.duo
  have nh := G.no_home O ht hi
  have dark : ∀ {p}, ¬ Snd w.1.col (plc r α c t) p := fun h => absurd G.out.1 (not_lt.2 (in_of_snd D h).2)
  have gl : (plc r α c t i).2 ≤ H - 3 / 2 := G.low.1.trans (rowOf_le _ _ _)
  refine ⟨?_, ⟨G.high.1.next O ht nh dark hi gl, G.high.2.next O.symm ht nh dark hi gl⟩, ?_⟩
  · obtain ⟨o1, o2⟩ := G.out
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨?_, o2⟩
      show 0 < offs b' ((plc r α c t l').1 + γ * ((tgt r α c t l').1 - (plc r α c t l').1))
      rw [offs_mix D.b0']
      have m := SevenLastHomeOutPithMeets.mix_ge g0 g1 (min_le_left (offs b' (plc r α c t l').1) (offs b' (tgt r α c t l').1)) (min_le_right _ _)
      exact (lt_min o1 o2).trans_le m
    · rw [e1]; exact ⟨o1, (lt_min (by norm_num) o1).trans_le (D.bad_mono hl ⟨nh, dark⟩).1⟩
  · obtain ⟨o1, o2⟩ := G.low
    rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨mix_le g0 g1 o1 o2, o2⟩
    · rw [e1, SevenLastInsideOld.out_still O ht (D.inner t hi) (D.look hl).2.2 (D.lead' t) G.out.1]; exact ⟨o1, o1⟩

/-- **From a time with `l'` outside**: over in time. After the next look of `i` it rests, on its row under some `H' ≤ H`. -/
theorem GradeOut.ends (G : GradeOut r α c b b' l l' i H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hi : Fo r α c i) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  have all : ∀ τ, s ≤ τ → τ ≤ T → GradeOut r α c b b' l l' i H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ _ ih => exact fun a => (ih (by omega)).next O (by omega) hi
  obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E i
  have G' := all v v1 (by omega)
  have G₁ := all (v + 1) (by omega) (by omega)
  have still := SevenLastInsideOld.out_still O (by omega) (D.inner v hi) (D.look L).2.2 (D.lead' v) G'.out.1
  have same := congrFun (D.look L).2.1 i
  obtain ⟨H', h1, h2⟩ : ∃ H', H' ≤ H ∧ (plc r α c v i).2 = rowOf w.1.col H' i :=
    ⟨(plc r α c v i).2 + (H - rowOf w.1.col H i), by linarith [G'.low.1], by linarith [rowOf_sub (w := w) ((plc r α c v i).2 + (H - rowOf w.1.col H i)) H i]⟩
  have hm : ∀ {β : ℝ} {x x' : ℝ × ℝ}, SevenLastHomeOutPithMeets.High β H x x' → SevenLastHomeOutPithMeets.High β H' x x' := fun k => k.imp (fun k => ⟨by linarith [k.1], by linarith [k.2]⟩) id
  exact gone_ends O hB hN hJ hi ⟨G₁.out, ⟨hm G₁.high.1, hm G₁.high.2⟩, by rw [same]; exact h2, by rw [still]; exact h2⟩ (epochs_earlier (by omega) hE)

/-- **A leader in its nook with bad views only** gets outside: impossible for `m + 2` epochs, if its target is at most `m` least moves inside. -/
theorem dark_out (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (hi : Fo r α c i) : ∀ (m s : ℕ),
    (∀ t, s ≤ t → t ≤ u → Nook r α c b H (plc r α c t l) ∧ (plc r α c t i).2 + 3 / 4 < (plc r α c t l).2 ∧ (¬ ∃ X, HomeX (plc r α c t) X) ∧ ¬ Snd w.1.col (plc r α c t) l) →
    -offs b (tgt r α c s l).1 ≤ m * (δ / α) → r.EpochsBetween (m + 2) s u → False := by
  have D := O.duo
  have ρ0 := D.step_pos
  -- a target outside is reached
  have out : ∀ {s}, (∀ t, s ≤ t → t ≤ u → Nook r α c b H (plc r α c t l)) → 0 < offs b (tgt r α c s l).1 → r.EpochsBetween 1 s u → False := fun {s} h o E => by
    obtain ⟨u', E, hu⟩ := E
    have hu : u' ≤ u := hu
    obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l
    have := (h v v1 (by omega)).1.1
    rw [v3] at this
    exact absurd o (not_lt.2 this)
  have one : ∀ {s u₁}, (∀ t, s ≤ t → t ≤ u → Nook r α c b H (plc r α c t l) ∧ (plc r α c t i).2 + 3 / 4 < (plc r α c t l).2 ∧ (¬ ∃ X, HomeX (plc r α c t) X) ∧ ¬ Snd w.1.col (plc r α c t) l) → u₁ ≤ u →
      r.EpochsBetween 1 s u₁ → ∃ v, s ≤ v ∧ v + 1 ≤ u₁ ∧ (0 < offs b (tgt r α c (v + 1) l).1 ∨ offs b (tgt r α c s l).1 + δ / α ≤ offs b (tgt r α c (v + 1) l).1) := fun {s u₁} h uu E => by
    obtain ⟨u', E, hu⟩ := E
    have hu : u' ≤ u₁ := hu
    obtain ⟨v, v1, v2, L, v3, -⟩ := SevenLooseCut.next_look D E l
    obtain ⟨n1, n2, n3, n4⟩ := h v v1 (by omega)
    refine ⟨v, v1, by omega, ?_⟩
    rcases bad_gain D.n5 (D.lead v) D.b0 (D.look L).2.2 n3 (O.no_wait (by omega)) n4 (by linarith [n1.1.1]) (D.inner v hi) n2 ρ0.le with k | k
    · exact .inl (by rw [k]; norm_num)
    · rw [v3] at k; exact .inr k
  intro m
  induction m with
  | zero =>
    intro s h h0 E
    obtain ⟨u₁, E1, E2⟩ := epochs_add 1 (b := 1) E
    obtain ⟨v, v1, v2, k⟩ := one h (epochs_le E2) E1
    push_cast at h0
    exact out (fun t a1 a2 => (h t (by omega) a2).1) (by rcases k with k | k; exacts [k, by linarith]) (epochs_earlier v2 E2)
  | succ m ih =>
    intro s h h0 E
    obtain ⟨u₁, E1, E2⟩ := epochs_add 1 (b := m + 2) (by convert E using 1; ring)
    obtain ⟨v, v1, v2, k⟩ := one h (epochs_le E2) E1
    push_cast at h0
    rcases k with k | k
    · exact out (fun t a1 a2 => (h t (by omega) a2).1) k (epochs_earlier v2 (epochs_fewer E2 (by omega)))
    · exact ih (v + 1) (fun t a1 a2 => h t (by omega) a2) (by linarith) (epochs_earlier v2 E2)

/-- **A follower `h` of the half of `b` strictly under its row**: `l'` has no good view. -/
theorem dark_of_sunk (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (R : GradeSky r α c H i t) (hh : Half r α c b h) (k : (plc r α c t h).2 < rowOf w.1.col H h) :
    ¬ Snd w.1.col (plc r α c t) l' := by
  rintro ⟨a, -, -, X, hI | hF⟩
  · have V := (SevenSeenService.serve_of tm (D.lead' t) hI).1
    obtain rfl := R.serve X V
    exact absurd k (not_lt.2 (peg_serve_ge D tm V hh.1))
  · obtain ⟨rfl, -⟩ := R.final b' l' a X (D.lead' t) hF
    obtain ⟨-, -, h' | h'⟩ := off_lead D A tm (D.lead' t) hF hh.1 k.ne
    · exact half_not D hh ⟨hh.1, by rw [← D.column t hh.1]; exact h'.2⟩
    · exact absurd h'.1 (not_lt.2 k.le)

/-- The epochs of `sink_ends`; `ρ` is the least move. -/
def sinkEpochs (J N : ℕ) (ρ : ℝ) : ℕ := 1 + ((⌈1 / 3 / ρ⌉₊ + 2) + (1 + goneEpochs J N))

/-- **A state `Q` that lasts until a leader is outside, with a follower `h` of the half of `b` that is going under its row**: over in time. -/
theorem sink_ends (Q : ℕ → Prop) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hh : Half r α c b h)
    (nx : ∀ t ≤ T, Q t → Q (t + 1) ∨ GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1))
    (vw : ∀ t, Q t → (Lair r α c b H (plc r α c t l) (tgt r α c t l) ∧ Lair r α c b' H (plc r α c t l') (tgt r α c t l')) ∧ GradeSky r α c H i t ∧ (plc r α c t h).2 ≤ rowOf w.1.col H h ∧ (tgt r α c t h).2 < rowOf w.1.col H h)
    (S : Q s) (hE : r.EpochsBetween (sinkEpochs J N (δ / α)) s T) : False := by
  have D := O.duo
  unfold sinkEpochs at hE
  obtain ⟨u₀, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u₀ := hu
  obtain ⟨u, E1, E2⟩ := epochs_add (⌈1 / 3 / (δ / α)⌉₊ + 2) hE
  have uu := epochs_le E1
  have uT := epochs_le E2
  have hi := (vw s S).2.1.foll
  have all : ∀ t, s ≤ t → t ≤ u → Q t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih =>
      intro a
      rcases nx t (by omega) (ih (by omega)) with k | G | G
      · exact k
      · exact (G.ends O hB hN hJ hi (epochs_earlier a E2)).elim
      · exact (G.ends O.symm hB.symm hN hJ hi (epochs_earlier a E2)).elim
  obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E h
  have under : ∀ t, v ≤ t → t ≤ u → (plc r α c t h).2 < rowOf w.1.col H h := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro a
      have := (vw v (all v v1 a)).2.2.2
      rwa [(D.look L).1] at this
    | succ t ht ih =>
      intro a
      have k := ih (by omega)
      rcases D.one t h with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact SevenLooseHalves.mix_lt g0 g1 k (vw t (all t (by omega) (by omega))).2.2.2
      · rw [e1]; exact k
  have a1 : -offs b' (tgt r α c u₀ l').1 ≤ (⌈1 / 3 / (δ / α)⌉₊ : ℕ) * (δ / α) := by
    refine le_trans ?_ ((div_le_iff₀ D.step_pos).1 (Nat.le_ceil (1 / 3 / (δ / α))))
    rcases (vw u₀ (all u₀ (by omega) uu)).1.2.2 with k | ⟨k, -⟩
    · nlinarith [k.disc D.symm, sq_nonneg (H - (tgt r α c u₀ l').2), k.1.1]
    · linarith
  refine dark_out (H := H) O.symm uT hi _ u₀ (fun t b1 b2 => ?_) a1 E1
  obtain ⟨⟨L1, L2⟩, R, -⟩ := vw t (all t (by omega) b2)
  exact ⟨L2.1, by linarith [R.low, L2.1.high D.symm, rowOf_le w.1.col H i], R.home, dark_of_sunk D A (SevenLastMono.team_in D L1.1.1.1 L2.1.1.1) R hh (under t (by omega) b2)⟩

/-! ## 4. Three followers of one half: the states -/

theorem grade_ge_next {a : ℝ} (D : Duo r α c e b b' l l') (h : a ≤ (plc r α c t q).2 ∧ a ≤ (tgt r α c t q).2) (k : r.Looks t q → a ≤ (tgt r α c (t + 1) q).2) : a ≤ (plc r α c (t + 1) q).2 ∧ a ≤ (tgt r α c (t + 1) q).2 := by
  rcases D.one t q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨SevenLastHomeOutPithMeets.mix_ge g0 g1 h.1 h.2, h.2⟩
  · rw [e1]; exact ⟨h.1, k hl⟩

theorem grade_le_next {a : ℝ} (D : Duo r α c e b b' l l') (h : (plc r α c t q).2 ≤ a ∧ (tgt r α c t q).2 ≤ a) (k : r.Looks t q → (tgt r α c (t + 1) q).2 ≤ a) : (plc r α c (t + 1) q).2 ≤ a ∧ (tgt r α c (t + 1) q).2 ≤ a := by
  rcases D.one t q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨mix_le g0 g1 h.1 h.2, h.2⟩
  · rw [e1]; exact ⟨h.1, k hl⟩

/-- **A follower with the row `a`, the place `x` and the target `y`** (heights) is on its way down, not under its row; or it is `3/4` above its row at least, place and target. -/
def GradeSet (a x y : ℝ) : Prop := (a ≤ y ∧ y ≤ x) ∨ (a + 3 / 4 ≤ x ∧ a + 3 / 4 ≤ y)

theorem GradeSet.ge {a x y : ℝ} (h : GradeSet a x y) : a ≤ x ∧ a ≤ y := by
  rcases h with h | h
  exacts [⟨h.1.trans h.2, h.1⟩, ⟨by linarith [h.1], by linarith [h.2]⟩]

/-- On its row it rests. -/
theorem GradeSet.rest {a x y : ℝ} (h : GradeSet a x y) (k : x = a) : y = a := by
  rcases h with h | h
  · exact le_antisymm (h.2.trans k.le) h.1
  · linarith [h.1]

theorem grade_set_next {a : ℝ} (D : Duo r α c e b b' l l') (h : GradeSet a (plc r α c t q).2 (tgt r α c t q).2) (k : r.Looks t q → GradeSet a (plc r α c t q).2 (tgt r α c (t + 1) q).2) :
    GradeSet a (plc r α c (t + 1) q).2 (tgt r α c (t + 1) q).2 := by
  rcases D.one t q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    exact h.imp (fun h => ⟨h.1, SevenLastHomeOutPithMeets.mix_ge g0 g1 h.2 le_rfl⟩) fun h => ⟨SevenLastHomeOutPithMeets.mix_ge g0 g1 h.1 h.2, h.2⟩
  · rw [e1]; exact k hl

/-- **`i` on its row, a follower `f` of its half not under its own**: `GradeSky`. -/
theorem rest_sky (D : Duo r α c e b b' l l') (A : Apart r α c l l') (N : Nook r α c b H (plc r α c t l)) (N' : Nook r α c b' H (plc r α c t l')) (hi : Half r α c b i) (hf : Half r α c b f) (fi : f ≠ i)
    (ri : OnRow r α c H t i) (uf : rowOf w.1.col H f ≤ (plc r α c t f).2) : GradeSky r α c H i t := by
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 N'.1.1
  have ri' : (plc r α c t i).2 = rowOf w.1.col H i := ri
  refine ⟨no_home_low D N hi.1 ri'.le, fun β p a X hp hF => final_fix D A tm N N' hi.1 ri'.le hf.1 fi uf (fun X hX => ⟨i, hi.1, fi.symm, fun k => ?_⟩) hp hF, fun X V => ?_, hi.1, ri'.le⟩
  · linarith [rowOf_sub (w := w) H X i]
  · obtain ⟨⟨-, k1⟩, k2⟩ := grade_serve_low D tm N hi ri'.le V
    refine le_antisymm k1 ?_
    rcases k2 with k2 | k2
    · linarith [rowOf_sub (w := w) H X i]
    · exact k2

/-- **One look of a follower of the half of `b` beside `i` on its row** (`half_ask`). -/
theorem rest_ask (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (hq : Half r α c b q) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (hi : Half r α c b i) (iq : i ≠ q) (ri : OnRow r α c H t i) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨ (rowOf w.1.col H q ≤ (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∨
      ((plc r α c t q).2 ≤ rowOf w.1.col H q - 3 / 4 ∧ (tgt r α c (t + 1) q).2 ≤ rowOf w.1.col H q - 3 / 4) ∨
      ((rowOf w.1.col H q + 3 / 4 ≤ (plc r α c t q).2 ∧ rowOf w.1.col H q + 3 / 4 ≤ (tgt r α c (t + 1) q).2) ∧ (plc r α c t q).2 ≤ H - 5 / 4 ∧ (tgt r α c (t + 1) q).2 ≤ H - 5 / 4) := by
  have ri' : (plc r α c t i).2 = rowOf w.1.col H i := ri
  refine half_ask O ht A tm N hq hH (fun Ξ a1 a2 h => ?_) (fun X h => ?_) hl
  · rcases h i hi iq with k | k
    · linarith [rowOf_le w.1.col H i]
    · linarith [rowOf_sub (w := w) H Ξ i]
  · linarith [h i iq hi.1, rowOf_sub (w := w) H X i]

/-- After a look of a follower that is not under its row, beside `i` on its row: `GradeSet`. -/
theorem set_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (hq : Half r α c b q) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (hi : Half r α c b i) (iq : i ≠ q) (ri : OnRow r α c H t i) (hl : r.Looks t q) (h : rowOf w.1.col H q ≤ (plc r α c t q).2) :
    GradeSet (rowOf w.1.col H q) (plc r α c t q).2 (tgt r α c (t + 1) q).2 ∧ ((plc r α c t q).2 ≤ H → (tgt r α c (t + 1) q).2 ≤ H) := by
  rcases rest_ask O ht A tm N hq hH hi iq ri hl with k | k | k | k
  · exact ⟨.inl ⟨by rw [k]; exact h, k.le⟩, fun a => k.le.trans a⟩
  · exact ⟨.inl k, fun a => k.2.trans a⟩
  · linarith [k.1]
  · exact ⟨.inr k.1, fun _ => by linarith [k.2.2]⟩

/-- **The state with the old target above**: `i` rests on its row under `H`; both leaders are in their nooks, or are sent straight outside; `f` is not above `H`, and `GradeSet`; `j` has place and target not under its row; and some follower but `i`, of either half, has place and target less than `3/4` above its row. -/
structure GradeHung (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i f j : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  low : At r α c (rowOf w.1.col H i) t i
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  mid : GradeSet (rowOf w.1.col H f) (plc r α c t f).2 (tgt r α c t f).2 ∧ (plc r α c t f).2 ≤ H ∧ (tgt r α c t f).2 ≤ H
  up : rowOf w.1.col H j ≤ (plc r α c t j).2 ∧ rowOf w.1.col H j ≤ (tgt r α c t j).2
  near : ∃ k, k ≠ i ∧ Fo r α c k ∧ (plc r α c t k).2 < rowOf w.1.col H k + 3 / 4 ∧ (tgt r α c t k).2 < rowOf w.1.col H k + 3 / 4

/-- **The state with the old target under its row**: `i` rests on its row; `f` has place and target not under its row; `j` is not above its row, and its target is under it. -/
structure GradeDips (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i f j : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  low : At r α c (rowOf w.1.col H i) t i
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  up : rowOf w.1.col H f ≤ (plc r α c t f).2 ∧ rowOf w.1.col H f ≤ (tgt r α c t f).2
  down : (plc r α c t j).2 ≤ rowOf w.1.col H j ∧ (tgt r α c t j).2 < rowOf w.1.col H j

/-- **The state after a wrong call of `i`**: `i` is on its way under its row; `f` is at most `1/3` above its row, place and target, and not under it; `j` has place and target not under its row. -/
structure GradeSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i f j : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  low : (plc r α c t i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c t i).2 < rowOf w.1.col H i
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  mid : rowOf w.1.col H f ≤ (plc r α c t f).2 ∧ rowOf w.1.col H f ≤ (tgt r α c t f).2
  mid' : (plc r α c t f).2 ≤ rowOf w.1.col H f + 1 / 3 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f + 1 / 3
  up : rowOf w.1.col H j ≤ (plc r α c t j).2 ∧ rowOf w.1.col H j ≤ (tgt r α c t j).2

/-- **`i`, `f`, `j` are three followers of the half of `b`.** -/
structure GradeCrew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (i f j : Fin w.1.n) : Prop where
  hi : Half r α c b i
  hf : Half r α c b f
  hj : Half r α c b j
  ne : f ≠ i ∧ j ≠ i ∧ j ≠ f

/-- One event for the two leaders: both stay in their nooks, or one is outside. -/
theorem lairs_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (L : Lair r α c b H (plc r α c t l) (tgt r α c t l)) (L' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')) (R : GradeSky r α c H i t)
    (low : (plc r α c (t + 1) i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c (t + 1) i).2 ≤ rowOf w.1.col H i) :
    (Lair r α c b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∧ Lair r α c b' H (plc r α c (t + 1) l') (tgt r α c (t + 1) l')) ∨
      GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have k' := grade_lair_next L' O.symm ht (apart_symm A) L.1.1.1 R
  rcases grade_lair_next L O ht A L'.1.1.1 R with k | ⟨o1, o2, o3⟩
  · rcases k' with k' | ⟨o1, o2, o3⟩
    · exact .inl ⟨k, k'⟩
    · exact .inr (.inl ⟨⟨o1, o2⟩, ⟨k.high D, o3⟩, low⟩)
  · refine .inr (.inr ⟨⟨o1, o2⟩, ⟨?_, o3⟩, low⟩)
    rcases k' with k' | ⟨-, -, h⟩
    exacts [k'.high D.symm, h]

/-! ## 5. After a wrong call, and with the old target under its row -/

theorem GradeSunk.sky (S : GradeSunk r α c b b' l l' i f j H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : GradeCrew r α c b i f j) : GradeSky r α c H i t := by
  have N := S.lead.1
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 S.lead'.1.1.1
  refine ⟨no_home_low D N P.hi.1 S.low.1, fun β p a X hp hF => final_fix D A tm N S.lead'.1 P.hi.1 S.low.1 P.hf.1 P.ne.1 S.mid.1 (fun X hX => ⟨j, P.hj.1, P.ne.2.2, fun k => ?_⟩) hp hF, fun X V => ?_, P.hi.1, S.low.1⟩
  · linarith [rowOf_sub (w := w) H X j, S.up.1]
  · obtain ⟨⟨k0, k1⟩, -⟩ := grade_serve_low D tm N P.hi S.low.1 V
    refine le_antisymm k1 ?_
    obtain ⟨-, rd⟩ := half_read D tm V
    rcases rd f P.hf.1 P.hf.2 with h | h | ⟨-, h⟩
    · linarith [S.mid'.1, rowOf_le w.1.col H f]
    · linarith [S.mid.1, rowOf_sub (w := w) H X f]
    · have pf := pt_facts (H := X) D P.hf.1 P.hf.2
      rw [pt_eq D P.hf.1 rfl] at h
      exact grade_disc_high N D (by rw [h]; exact pf.2.2.2) (by rw [h]; exact pf.2.1.le)

theorem GradeSunk.next (S : GradeSunk r α c b b' l l' i f j H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) :
    GradeSunk r α c b b' l l' i f j H (t + 1) ∨ GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have R := S.sky D A P
  have N := S.lead.1
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 S.lead'.1.1.1
  have sg : ∀ {q}, i ≠ q → ∀ Ξ, H ≤ Ξ → Ξ ≤ H + 1 / 3 → (∀ f, Half r α c b f → f ≠ q → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f) → Ξ = H := fun iq Ξ a1 a2 h => by
    rcases h i P.hi iq with k | k
    · linarith [rowOf_le w.1.col H i, S.low.1]
    · linarith [rowOf_sub (w := w) H Ξ i, S.low.1]
  have li : (plc r α c (t + 1) i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c (t + 1) i).2 < rowOf w.1.col H i := by
    rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨mix_le g0 g1 S.low.1 S.low.2.le, S.low.2⟩
    · have lt : (plc r α c t i).2 < rowOf w.1.col H i := by have := S.low.2; rwa [(D.look hl).1] at this
      rw [e1]
      refine ⟨S.low.1, ?_⟩
      rcases see O ht A tm P.hi R.home hl with h | ⟨Ξ, k, -, -, -, -, -, -, z2⟩ | ⟨-, X, oth, h1, h2⟩
      · rw [h]; exact lt
      · exact z2.trans_lt lt
      · have k1 := oth f P.ne.1 P.hf.1
        have k2 := rowOf_sub (w := w) H X f
        have k3 := rowOf_sub (w := w) H X i
        rcases grade_lead_band A P.hi.1 h1 h2 with k | k
        · linarith [k.2, S.mid'.1]
        · linarith [k.1.1, S.mid.1]
  have aj : r.Looks t j → rowOf w.1.col H j ≤ (tgt r α c (t + 1) j).2 := fun hl => by
    rcases half_ask O ht A tm N P.hj R.home (sg P.ne.2.1.symm) (fun X h => le_antisymm (by linarith [h i P.ne.2.1.symm P.hi.1, rowOf_sub (w := w) H X i, S.low.1]) (by linarith [h f P.ne.2.2.symm P.hf.1, rowOf_sub (w := w) H X f, S.mid.1])) hl with k | k | k | k
    · rw [k]; exact S.up.1
    · exact k.1
    · linarith [k.1, S.up.1]
    · linarith [k.1.2]
  have af : r.Looks t f → rowOf w.1.col H f ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ rowOf w.1.col H f + 1 / 3 := fun hl => by
    rcases half_ask O ht A tm N P.hf R.home (sg P.ne.1.symm) (fun X h => le_antisymm (by linarith [h i P.ne.1.symm P.hi.1, rowOf_sub (w := w) H X i, S.low.1]) (by linarith [h j P.ne.2.2 P.hj.1, rowOf_sub (w := w) H X j, S.up.1])) hl with k | k | k | k
    · rw [k]; exact ⟨S.mid.1, S.mid'.1⟩
    · exact ⟨k.1, k.2.trans S.mid'.1⟩
    · linarith [k.1, S.mid.1]
    · linarith [k.1.1, S.mid'.1]
  rcases lairs_next O ht A S.lead S.lead' R ⟨li.1, li.2.le⟩ with ⟨k, k'⟩ | G
  · exact .inl ⟨li, k, k', grade_ge_next D S.mid fun hl => (af hl).1, grade_le_next D S.mid' fun hl => (af hl).2, grade_ge_next D S.up aj⟩
  · exact .inr G

/-- **`GradeSunk` ends in time**: `l'` has no good view any more, and gets outside. -/
theorem grade_sunk_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) (S : GradeSunk r α c b b' l l' i f j H s) (hE : r.EpochsBetween (sinkEpochs J N (δ / α)) s T) : False :=
  sink_ends (GradeSunk r α c b b' l l' i f j H) O hB hN hJ A P.hi (fun _ ht S => S.next O ht A P) (fun _ S => ⟨⟨S.lead, S.lead'⟩, S.sky O.duo A P, S.low⟩) S hE

theorem GradeDips.sky (S : GradeDips r α c b b' l l' i f j H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : GradeCrew r α c b i f j) : GradeSky r α c H i t :=
  rest_sky D A S.lead.1 S.lead'.1 P.hi P.hf P.ne.1 S.low.1 S.up.1

theorem GradeDips.next (S : GradeDips r α c b b' l l' i f j H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) :
    GradeDips r α c b b' l l' i f j H (t + 1) ∨ GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have R := S.sky D A P
  have N := S.lead.1
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 S.lead'.1.1.1
  have li : At r α c (rowOf w.1.col H i) (t + 1) i := rest_next D S.low fun hl => by
    have e0 : (plc r α c t i).2 = rowOf w.1.col H i := S.low.1
    rcases half_ask O ht A tm N P.hi R.home (fun Ξ a1 a2 h => by
        rcases h j P.hj P.ne.2.1 with k | k
        · linarith [rowOf_le w.1.col H j, S.down.1]
        · linarith [rowOf_sub (w := w) H Ξ j, S.down.1])
      (fun X h => le_antisymm (by linarith [h j P.ne.2.1 P.hj.1, rowOf_sub (w := w) H X j, S.down.1]) (by linarith [h f P.ne.1 P.hf.1, rowOf_sub (w := w) H X f, S.up.1])) hl with k | k | k | k
    · exact k
    · exact le_antisymm k.2 (by rw [e0]; exact k.1)
    · linarith [k.1]
    · linarith [k.1.1]
  have dj : (plc r α c (t + 1) j).2 ≤ rowOf w.1.col H j ∧ (tgt r α c (t + 1) j).2 < rowOf w.1.col H j := by
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨mix_le g0 g1 S.down.1 S.down.2.le, S.down.2⟩
    · have lt : (plc r α c t j).2 < rowOf w.1.col H j := by have := S.down.2; rwa [(D.look hl).1] at this
      rw [e1]
      refine ⟨S.down.1, ?_⟩
      rcases rest_ask O ht A tm N P.hj R.home P.hi P.ne.2.1.symm S.low.1 hl with k | k | k | k
      · rw [k]; exact lt
      · exact k.2.trans_lt lt
      · linarith [k.2]
      · linarith [k.1.1]
  rcases lairs_next O ht A S.lead S.lead' R ⟨li.1.le, li.2.le⟩ with ⟨k, k'⟩ | G
  · exact .inl ⟨li, k, k', grade_ge_next D S.up fun hl => (set_look O ht A tm N P.hf R.home P.hi P.ne.1.symm S.low.1 hl S.up.1).1.ge.2, dj⟩
  · exact .inr G

/-- **`GradeDips` ends in time.** -/
theorem dips_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) (S : GradeDips r α c b b' l l' i f j H s) (hE : r.EpochsBetween (sinkEpochs J N (δ / α)) s T) : False :=
  sink_ends (GradeDips r α c b b' l l' i f j H) O hB hN hJ A P.hj (fun _ ht S => S.next O ht A P) (fun _ S => ⟨⟨S.lead, S.lead'⟩, S.sky O.duo A P, S.down⟩) S hE

/-! ## 6. With the old target above -/

theorem GradeHung.team (S : GradeHung r α c b b' l l' i f j H t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D S.lead.1.1.1 S.lead'.1.1.1

theorem GradeHung.sky (S : GradeHung r α c b b' l l' i f j H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : GradeCrew r α c b i f j) : GradeSky r α c H i t :=
  rest_sky D A S.lead.1 S.lead'.1 P.hi P.hf P.ne.1 S.low.1 S.mid.1.ge.1

/-- **`i` reads no final phase** in `GradeHung`: `f` fixes `X ≥ H` and `near` `X < H + 3/4`, and the row of the leaders' colour is a whole step away at least. -/
theorem GradeHung.no_read (S : GradeHung r α c b b' l l' i f j H t) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) {y : ℝ} (oth : ∀ g, g ≠ i → Fo r α c g → (plc r α c t g).2 = rowOf w.1.col X g)
    (h1 : |(plc r α c t i).2 - rowOf w.1.col X l| ≤ 1 / 4) (h2 : |y - rowOf w.1.col X l| ≤ 1 / 4) : False := by
  obtain ⟨k, ki, hk, k1, -⟩ := S.near
  have e0 : (plc r α c t i).2 = rowOf w.1.col H i := S.low.1
  have a1 := oth k ki hk
  have a2 := oth f P.ne.1 P.hf.1
  have a3 := S.mid.1.ge.1
  have a4 := rowOf_sub (w := w) H X k
  have a5 := rowOf_sub (w := w) H X f
  have a6 := rowOf_sub (w := w) H X i
  rcases grade_lead_band A P.hi.1 h1 h2 with h | h
  · linarith [h.1]
  · linarith [h.1.1]

/-- **One event**: `GradeHung` again; or `i` had a wrong call (`GradeSunk`); or a leader is outside. -/
theorem GradeHung.next (S : GradeHung r α c b b' l l' i f j H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) :
    GradeHung r α c b b' l l' i f j H (t + 1) ∨ GradeSunk r α c b b' l l' i f j H (t + 1) ∨ GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have R := S.sky D A P
  have N := S.lead.1
  have tm := S.team D
  have e0 : (plc r α c t i).2 = rowOf w.1.col H i := S.low.1
  have lf : r.Looks t f → _ := fun hl => set_look O ht A tm N P.hf R.home P.hi P.ne.1.symm S.low.1 hl S.mid.1.ge.1
  have mf := grade_set_next D S.mid.1 fun hl => (lf hl).1
  have mf' := grade_le_next D S.mid.2 fun hl => (lf hl).2 S.mid.2.1
  have mj := grade_ge_next D S.up fun hl => (set_look O ht A tm N P.hj R.home P.hi P.ne.2.1.symm S.low.1 hl S.up.1).1.ge.2
  have nr : ∃ k, k ≠ i ∧ Fo r α c k ∧ (plc r α c (t + 1) k).2 < rowOf w.1.col H k + 3 / 4 ∧ (tgt r α c (t + 1) k).2 < rowOf w.1.col H k + 3 / 4 := by
    obtain ⟨k, ki, hk, k1, k2⟩ := S.near
    refine ⟨k, ki, hk, ?_⟩
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨SevenLooseHalves.mix_lt g0 g1 k1 k2, k2⟩
    · rw [e1]
      refine ⟨k1, ?_⟩
      rcases any_ask O ht A tm hk R.home P.hi.1 ki.symm S.low.1 hl with a | a | a
      · exact a.trans_lt k1
      · linarith [a.2]
      · linarith [a.1]
  -- the look of `i`
  have li : At r α c (rowOf w.1.col H i) (t + 1) i ∨ (((plc r α c (t + 1) i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c (t + 1) i).2 < rowOf w.1.col H i) ∧ (plc r α c t f).2 ≤ rowOf w.1.col H f + 1 / 3) := by
    rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine .inl (rest_next D S.low fun hl => ?_)
      have := (D.look hl).2.1
      rcases see O ht A tm P.hi R.home hl with h | h
      · exact h
      · rw [e2]; exact S.low.2.trans e0.symm
    · rcases see O ht A tm P.hi R.home hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z1, z2⟩ | ⟨-, X, oth, h1, h2⟩
      · exact .inl (rest_next D S.low fun _ => h)
      · by_cases eq : (tgt r α c (t + 1) i).2 = (plc r α c t i).2
        · exact .inl (rest_next D S.low fun _ => eq)
        have cc := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 ⟨e i, (e i).isLt, Settle.inner_at D.n5 (D.cells 0) P.hi.1⟩ P.hi.2 P.hi.1.foll k1 k2).2.2.2
        rw [← hs] at cc
        have ge := grade_disc_high N D cc m2.le
        have ne : Ξ ≠ H := by
          rintro rfl
          obtain ⟨-, rfl⟩ := N.sig D tm P.hi.1 P.hi.2 k1 k2 hs
          exact eq (le_antisymm z2 (by rw [e0]; exact z1))
        have gt := lt_of_le_of_ne ge ne.symm
        refine .inr ⟨⟨by rw [e1]; exact e0.le, (lt_of_le_of_ne z2 eq).trans_eq e0⟩, ?_⟩
        rcases oth f P.hf.1 P.hf.2 P.ne.1 with a | a
        · linarith [S.mid.2.1]
        · linarith [rowOf_sub (w := w) H Ξ f, N.1.2]
      · exact (S.no_read A P oth h1 h2).elim
  rcases li with li | ⟨li, k3⟩
  · rcases lairs_next O ht A S.lead S.lead' R ⟨li.1.le, li.2.le⟩ with ⟨k, k'⟩ | G
    · exact .inl ⟨li, k, k', ⟨mf, mf'⟩, mj, nr⟩
    · exact .inr (.inr G)
  · rcases lairs_next O ht A S.lead S.lead' R ⟨li.1, li.2.le⟩ with ⟨k, k'⟩ | G
    · have t3 : (tgt r α c t f).2 ≤ rowOf w.1.col H f + 1 / 3 := by
        rcases S.mid.1 with a | a
        · exact a.2.trans k3
        · linarith [a.1]
      refine .inr (.inl ⟨li, k, k', mf.ge, grade_le_next D ⟨k3, t3⟩ fun hl => ?_, mj⟩)
      rcases (lf hl).1 with a | a
      · exact a.2.trans k3
      · linarith [a.1]
    · exact .inr (.inr G)

/-! ## 7. The number of the state falls -/

/-- **One event and the target of one leader**, under `GradeSky`: `num_next` of 8124. -/
theorem grade_num_next (L : Lair r α c b H (plc r α c t l) (tgt r α c t l)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) (R : GradeSky r α c H i t)
    (N' : Nook r α c b H (tgt r α c (t + 1) l)) :
    pegNum r α c b H (PegUp r α c H t) (tgt r α c (t + 1) l) ≤ pegNum r α c b H (PegUp r α c H t) (tgt r α c t l) ∧
      (r.Looks t l → ¬ Snd w.1.col (plc r α c t) l → pegNum r α c b H (PegUp r α c H t) (tgt r α c (t + 1) l) ≤ pegNum r α c b H (PegUp r α c H t) (tgt r α c t l) - δ / α) := by
  have D := O.duo
  have bad : r.Looks t l → ¬ Snd w.1.col (plc r α c t) l → pegNum r α c b H (PegUp r α c H t) (tgt r α c (t + 1) l) ≤ pegNum r α c b H (PegUp r α c H t) (tgt r α c t l) - δ / α := fun hl hS => by
    obtain ⟨⟨-, m⟩, h | h⟩ := (grade_lead_look L.1 O ht A z' R hl).2 hS
    · linarith [N'.1.1]
    · rw [(D.look hl).1]; exact num_bad D L.1 N' D.step_pos h m
  refine ⟨?_, bad⟩
  rcases D.one t l with ⟨-, -, -, -, e2⟩ | ⟨hl, -⟩
  · rw [e2]
  · by_cases hS : Snd w.1.col (plc r α c t) l
    · rw [(D.look hl).1]; exact ((grade_lead_look L.1 O ht A z' R hl).1 hS).num_le D L.1
    · linarith [bad hl hS, D.step_pos]

theorem GradeHung.weight_nonneg (S : GradeHung r α c b b' l l' i f j H t) (D : Duo r α c e b b' l l') (K : Kept r α c b b' l l' t) : 0 ≤ weight r α c b b' l l' H t := by
  have h1 := (num_mem (U := PegUp r α c H t) D (lair_aim S.lead K.1)).1
  have h2 := (num_mem (U := PegUp r α c H t) D.symm (lair_aim S.lead' K.2)).1
  have h3 := mul_nonneg (show 0 ≤ 4 + δ / α by linarith [D.step_pos]) (Nat.cast_nonneg (α := ℝ) (∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f))
  unfold weight; linarith

theorem GradeHung.weight_le (S : GradeHung r α c b b' l l' i f j H t) (D : Duo r α c e b b' l l') (K : Kept r α c b b' l l' t) : weight r α c b b' l l' H t ≤ (4 + δ / α) * (4 * w.1.n) + 10 / 3 := by
  have h1 := (num_mem (U := PegUp r α c H t) D (lair_aim S.lead K.1)).2
  have h2 := (num_mem (U := PegUp r α c H t) D.symm (lair_aim S.lead' K.2)).2
  have h3 : ∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f ≤ 4 * w.1.n := by
    refine (Finset.sum_le_card_nsmul _ _ 4 fun f _ => grade_le).trans ?_
    have := Finset.card_le_univ (Finset.univ.filter (Fo r α c))
    rw [Fintype.card_fin] at this
    rw [smul_eq_mul]; omega
  have h3' : ((∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f : ℕ) : ℝ) ≤ 4 * w.1.n := by exact_mod_cast h3
  have h4 := mul_le_mul_of_nonneg_left h3' (show 0 ≤ 4 + δ / α by linarith [D.step_pos])
  unfold weight; linarith

/-- **One event**: no grade rises. For `i` it is the same, since `i` rests; for all others `i` is the companion on its row. -/
theorem GradeHung.grade_next (S : GradeHung r α c b b' l l' i f j H t) (S' : GradeHung r α c b b' l l' i f j H (t + 1)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) (hq : Fo r α c q) :
    gradeAt r α c H (t + 1) q ≤ gradeAt r α c H t q := by
  have D := O.duo
  by_cases qi : q = i
  · subst qi
    unfold gradeAt; rw [S.low.1, S.low.2, S'.low.1, S'.low.2]
  rcases D.one t q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
  · unfold gradeAt; rw [e1, e2]; exact grade_move g0 g1
  · unfold gradeAt
    rw [(D.look hl).2.1]
    refine (grade_look ?_).1
    rcases any_ask O ht A (S.team D) hq (S.sky D A P).home P.hi.1 (Ne.symm qi) S.low.1 hl with k | k | k
    · exact .inl k
    · exact .inr (.inl ⟨by linarith [k.1], by linarith [k.2]⟩)
    · exact .inr (.inr (by linarith [k.1]))

/-- **One event**: the number does not rise; it falls by at least a least move if a leader has a bad look or a grade changes. -/
theorem GradeHung.weight_next (S : GradeHung r α c b b' l l' i f j H t) (S' : GradeHung r α c b b' l l' i f j H (t + 1)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : GradeCrew r α c b i f j)
    (K : Kept r α c b b' l l' t) (K' : Kept r α c b b' l l' (t + 1)) :
    weight r α c b b' l l' H (t + 1) ≤ weight r α c b b' l l' H t ∧
      ((∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ Snd w.1.col (plc r α c t) p) ∨ (∃ f, Fo r α c f ∧ gradeAt r α c H (t + 1) f ≠ gradeAt r α c H t f) →
        weight r α c b b' l l' H (t + 1) ≤ weight r α c b b' l l' H t - δ / α) := by
  have D := O.duo
  have ρ0 := D.step_pos
  have R := S.sky D A P
  have le : ∀ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H (t + 1) f ≤ gradeAt r α c H t f := fun f hf => S.grade_next S' O ht A P (Finset.mem_filter.1 hf).2
  by_cases ch : ∃ f, Fo r α c f ∧ gradeAt r α c H (t + 1) f ≠ gradeAt r α c H t f
  · obtain ⟨f, hf, k⟩ := ch
    have hm : f ∈ Finset.univ.filter (Fo r α c) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩
    have lt : ∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H (t + 1) f < ∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f := Finset.sum_lt_sum le ⟨f, hm, lt_of_le_of_ne (le f hm) k⟩
    have lt' : ((∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H (t + 1) f : ℕ) : ℝ) + 1 ≤ (∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f : ℕ) := by exact_mod_cast lt
    have h0 := mul_le_mul_of_nonneg_left lt' (show 0 ≤ 4 + δ / α by linarith)
    have h1 := (num_mem (U := PegUp r α c H (t + 1)) D (lair_aim S'.lead K'.1)).2
    have h2 := (num_mem (U := PegUp r α c H (t + 1)) D.symm (lair_aim S'.lead' K'.2)).2
    have h3 := (num_mem (U := PegUp r α c H t) D (lair_aim S.lead K.1)).1
    have h4 := (num_mem (U := PegUp r α c H t) D.symm (lair_aim S.lead' K.2)).1
    have : weight r α c b b' l l' H (t + 1) ≤ weight r α c b b' l l' H t - δ / α := by unfold weight; linarith
    exact ⟨by linarith, fun _ => this⟩
  have eq : ∀ f, Fo r α c f → gradeAt r α c H (t + 1) f = gradeAt r α c H t f := fun f hf => by_contra fun k => ch ⟨f, hf, k⟩
  have up : ∀ f, Fo r α c f → (PegUp r α c H (t + 1) f ↔ PegUp r α c H t f) := fun f hf => by
    have := eq f hf
    unfold gradeAt at this
    unfold PegUp; rw [← grade_two (y := (tgt r α c (t + 1) f).2), ← grade_two (y := (tgt r α c t f).2), this]
  have cg : ∀ (β : ℝ) x, pegNum r α c β H (PegUp r α c H (t + 1)) x = pegNum r α c β H (PegUp r α c H t) x := fun β x => by
    have k : ∀ Q : Fin w.1.n → Prop, (∃ f, (Half r α c β f ∧ PegUp r α c H (t + 1) f) ∧ Q f) ↔ ∃ f, (Half r α c β f ∧ PegUp r α c H t f) ∧ Q f := fun Q =>
      exists_congr fun f => and_congr_left fun _ => and_congr_right fun hf => up f hf.1
    unfold pegNum; simp only [k]
  obtain ⟨a1, a2⟩ := grade_num_next S.lead O ht A S.lead'.1.1.1 R (lair_aim S'.lead K'.1)
  obtain ⟨a3, a4⟩ := grade_num_next S.lead' O.symm ht (apart_symm A) S.lead.1.1.1 R (lair_aim S'.lead' K'.2)
  unfold weight
  rw [Finset.sum_congr rfl fun f hf => eq f (Finset.mem_filter.1 hf).2, cg, cg]
  refine ⟨by linarith, fun h => ?_⟩
  rcases h with ⟨β, p, hp, hl, hS⟩ | h
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [a2 hl hS]
    · linarith [a4 hl hS]
  · exact absurd h ch

/-! ## 8. Good looks only -/

/-- **26 epochs of `GradeHung` with good looks of the leaders only, in which `i` never has a companion resting on its row**: impossible before the start is over. After one epoch `f` and `j` are both strictly above their rows; so nobody reads a final phase, and `SevenSeenService.Busy` ends the start. -/
theorem hung_still (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) (S : ∀ t, s ≤ t → t ≤ u → GradeHung r α c b b' l l' i f j H t) (K : ∀ t, s ≤ t → t ≤ u → Kept r α c b b' l l' t)
    (good : ∀ t, s ≤ t → t < u → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p)
    (free : ∀ t, s ≤ t → t ≤ u → ∀ g, Two r α c b i g → ¬ Pegged r α c b b' l l' i g H t) (E : r.EpochsBetween 26 s u) : False := by
  have D := O.duo
  obtain ⟨m, ⟨m', E₁, hm⟩, E₂⟩ := epochs_add 1 (b := 25) E
  have hm : m' ≤ m := hm
  have mu := epochs_le E₂
  have sm : s ≤ m := E₁.1.trans hm
  -- after its first look `j` is as `f`
  have sj : ∀ t, m ≤ t → t ≤ u → GradeSet (rowOf w.1.col H j) (plc r α c t j).2 (tgt r α c t j).2 := by
    obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E₁ j
    have look : ∀ t, s ≤ t → t ≤ u → r.Looks t j → GradeSet (rowOf w.1.col H j) (plc r α c t j).2 (tgt r α c (t + 1) j).2 := fun t h1 h2 hl => by
      have S := S t h1 h2
      exact (set_look O (by omega) A (S.team D) S.lead.1 P.hj (S.sky D A P).home P.hi P.ne.2.1.symm S.low.1 hl S.up.1).1
    have all : ∀ t, v + 1 ≤ t → t ≤ u → GradeSet (rowOf w.1.col H j) (plc r α c t j).2 (tgt r α c t j).2 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun h => by rw [(D.look L).2.1]; exact look v v1 (by omega) L
      | succ t ht ih => exact fun h => grade_set_next D (ih (by omega)) (look t (by omega) (by omega))
    exact fun t h1 h2 => all t (by omega) h2
  have offf : ∀ t, m ≤ t → t ≤ u → ¬ OnRow r α c H t f := fun t h1 h2 k => by
    have S := S t (by omega) h2
    exact free t (by omega) h2 f ⟨⟨P.hi.1, P.hf.1⟩, ⟨P.hi.2, P.hf.2⟩, P.ne.1.symm⟩ ⟨⟨S.low, k, S.mid.1.rest k⟩, S.lead, S.lead'⟩
  have offj : ∀ t, m ≤ t → t ≤ u → ¬ OnRow r α c H t j := fun t h1 h2 k => by
    have S := S t (by omega) h2
    exact free t (by omega) h2 j ⟨⟨P.hi.1, P.hj.1⟩, ⟨P.hi.2, P.hj.2⟩, P.ne.2.1.symm⟩ ⟨⟨S.low, k, (sj t h1 h2).rest k⟩, S.lead, S.lead'⟩
  have nofin : ∀ t, m ≤ t → t ≤ u → ∀ β p, Leads (plc r α c t) β p → ¬ SevenSeenService.SeesFinal r α c t p := by
    rintro t h1 h2 β p hp ⟨a, ha, X, hF⟩
    have S := S t (by omega) h2
    obtain ⟨rfl, -⟩ := (S.sky D A P).final β p a X hp hF
    exact P.ne.2.2 (off_one D A (S.team D) hp hF P.hj.1 (offj t h1 h2) P.hf.1 (offf t h1 h2))
  have B : SevenSeenService.Busy r α c e b b' l l' m u := by
    refine ⟨D, by omega, fun t h1 h2 β p hp => ?_, fun t h1 h2 => ⟨O.no_wait (by omega), ((S t (by omega) (by omega)).sky D A P).home⟩, fun t h1 h2 β p hp hl => ?_, fun t h1 h2 q => ?_⟩
    · have S := S t (by omega) (by omega)
      obtain ⟨m1, m2⟩ := K t (by omega) (by omega)
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have o := SevenLastHomeOld.not_out D.b0 S.lead.1.1.1
        exact ⟨⟨SevenSeenOver.inside_abs D.b0 hp.2 o, aim_near D m1⟩, o⟩
      · have o := SevenLastHomeOld.not_out D.b0' S.lead'.1.1.1
        exact ⟨⟨SevenSeenOver.inside_abs D.b0' hp.2 o, aim_near D.symm m2⟩, o⟩
    · have no := nofin t h1 h2.le β p hp
      obtain ⟨a, ha, -, X, hI | hF⟩ := good t (by omega) (by omega) β p hp hl
      · exact ⟨⟨a, X, hI⟩, no⟩
      · exact absurd ⟨a, ha, X, hF⟩ no
    · rintro ⟨fq, ⟨hl, ne⟩, home⟩
      have S := S t (by omega) h2.le
      have tm := S.team D
      have R := S.sky D A P
      have hq : Fo r α c q := D.inner 0 (SevenLooseHalt.inner_of tm fq)
      have move : (tgt r α c (t + 1) q).2 ≠ (plc r α c t q).2 := fun k => ne (Prod.ext (by rw [aim_col D hq, (D.look hl).2.1]) k)
      have read : ∀ X, (∀ f, f ≠ q → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) → q ≠ i → False := fun X oth qi => by
        have k0 : (plc r α c t i).2 = rowOf w.1.col H i := S.low.1
        have hX : X = H := by linarith [oth i (Ne.symm qi) P.hi.1, rowOf_sub (w := w) H X i]
        subst hX
        by_cases qf : q = f
        · exact offj t h1 h2.le (oth j (by rw [qf]; exact P.ne.2.2) P.hj.1)
        · exact offf t h1 h2.le (oth f (Ne.symm qf) P.hf.1)
      have key : ∀ {b b' l l'}, Opn r α c e b b' l l' T → Apart r α c l l' → Half r α c b q → (∀ X y, q = i → (∀ g, g ≠ i → Fo r α c g → (plc r α c t g).2 = rowOf w.1.col X g) → |(plc r α c t i).2 - rowOf w.1.col X l| ≤ 1 / 4 → |y - rowOf w.1.col X l| ≤ 1 / 4 → False) → False := fun {b b' l l'} O A h ri => by
        have D := O.duo
        rcases see O (by omega) A tm h R.home hl with k | ⟨Ξ, k, k1, k2, hs, -⟩ | ⟨-, X, oth, h1, h2⟩
        · exact move k
        · have o := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) h.1⟩ h.2 h.1.foll k1 k2).1
          rw [← hs, home b l (D.lead t), offs_base D.b0] at o
          exact lt_irrefl _ o
        · by_cases qi : q = i
          · subst qi; exact ri X _ rfl oth h1 h2
          · exact read X oth qi
      rcases half_or D hq with h | h
      · exact key O A h fun X y _ oth h1 h2 => S.no_read A P oth h1 h2
      · refine key O.symm (apart_symm A) h fun X y qi _ _ _ => ?_
        subst qi; exact half_not D P.hi h
  obtain ⟨t, h1, h2⟩ := B.clean le_rfl E₂
  exact O.opn t (by omega) (.inl h2)

/-! ## 9. The state ends in time -/

/-- The epochs that are left after the last stretch: enough for `pegged_ends` and for `sink_ends`. -/
def gradeTail (J N S n : ℕ) (ρ : ℝ) : ℕ := peggedEpochs J N S n ρ + sinkEpochs J N ρ

/-- The state lasts, and `i` never has a companion resting on its row, as long as `gradeTail` epochs are left. -/
theorem GradeHung.lasts (S : GradeHung r α c b b' l l' i f j H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) (hE : r.EpochsBetween (gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) u T) :
    ∀ t, s ≤ t → t ≤ u → GradeHung r α c b b' l l' i f j H t ∧ ∀ g, Two r α c b i g → ¬ Pegged r α c b b' l l' i g H t := by
  have uT := epochs_le hE
  unfold gradeTail at hE
  have free : ∀ t ≤ u, ∀ g, Two r α c b i g → ¬ Pegged r α c b b' l l' i g H t := fun t h g Q G => pegged_ends n8 O hB hN hJ A Q G (epochs_earlier h (epochs_fewer hE (by omega)))
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun h => ⟨S, free _ h⟩
  | succ t ht ih =>
    intro hu
    refine ⟨?_, free _ hu⟩
    have E := epochs_earlier hu hE
    rcases (ih (by omega)).1.next O (by omega) A P with h | G | G | G
    · exact h
    · exact (grade_sunk_ends O hB hN hJ A P G (epochs_fewer E (by omega))).elim
    · exact (G.ends O hB hN hJ P.hi.1 (epochs_fewer E (by unfold sinkEpochs; omega))).elim
    · exact (G.ends O.symm hB.symm hN hJ P.hi.1 (epochs_fewer E (by unfold sinkEpochs; omega))).elim

/-- **No leader is sent outside** while `1 + gradeTail` epochs are left. -/
theorem GradeHung.kept (S : GradeHung r α c b b' l l' i f j H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) (hE : r.EpochsBetween (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : Kept r α c b b' l l' s := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have all := S.lasts n8 O hB hN hJ A P hE
  constructor
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l
    rw [← v3]; exact (all v v1 (by omega)).1.lead.1.1.1
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
    rw [← v3]; exact (all v v1 (by omega)).1.lead'.1.1.1

/-- The epochs of `rail_ends`; `S` is `SevenStartEnds.size`, `ρ` the least move, `n` the number of robots. -/
def railEpochs (J N S n : ℕ) (ρ : ℝ) : ℕ := ⌈((4 + ρ) * (4 * n) + 10 / 3) / ρ⌉₊ * 26 + (26 + (1 + gradeTail J N S n ρ))

/-- **26 epochs**: the number has fallen by a least move. -/
theorem GradeHung.chunk (S : GradeHung r α c b b' l l' i f j H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) (E : r.EpochsBetween 26 s u) (hE : r.EpochsBetween (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) u T) :
    ∃ v ≤ u, GradeHung r α c b b' l l' i f j H v ∧ Kept r α c b b' l l' v ∧ weight r α c b b' l l' H v ≤ weight r α c b b' l l' H s - δ / α := by
  have uT := epochs_le hE
  have all' := S.lasts n8 O hB hN hJ A P (epochs_fewer hE (by omega))
  have all : ∀ t, s ≤ t → t ≤ u → GradeHung r α c b b' l l' i f j H t := fun t h1 h2 => (all' t h1 h2).1
  have kept : ∀ t, s ≤ t → t ≤ u → Kept r α c b b' l l' t := fun t h1 h2 => (all t h1 h2).kept n8 O hB hN hJ A P (epochs_earlier h2 hE)
  have fall : ∀ t, s ≤ t → t ≤ u → weight r α c b b' l l' H t ≤ weight r α c b b' l l' H s := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih => exact fun h2 => ((all t ht (by omega)).weight_next (all (t + 1) (by omega) h2) O (by omega) A P (kept t ht (by omega)) (kept (t + 1) (by omega) h2)).1.trans (ih (by omega))
  by_cases ev : ∃ t, s ≤ t ∧ t < u ∧ ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ Snd w.1.col (plc r α c t) p
  · obtain ⟨t, h1, h2, h⟩ := ev
    refine ⟨t + 1, h2, all (t + 1) (by omega) h2, kept (t + 1) (by omega) h2, ?_⟩
    linarith [((all t h1 h2.le).weight_next (all (t + 1) (by omega) h2) O (by omega) A P (kept t h1 h2.le) (kept (t + 1) (by omega) h2)).2 (.inl h), fall t h1 h2.le]
  · exact (hung_still n8 O uT A P all kept (fun t h1 h2 β p hp hl => by_contra fun h => ev ⟨t, h1, h2, β, p, hp, hl, h⟩) (fun t h1 h2 => (all' t h1 h2).2) E).elim

/-- **`GradeHung` ends in time.** -/
theorem hung_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) (S : GradeHung r α c b b' l l' i f j H s)
    (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : False := by
  have D := O.duo
  have ρ0 := D.step_pos
  have count : ∀ (m s : ℕ), GradeHung r α c b b' l l' i f j H s → weight r α c b b' l l' H s ≤ m * (δ / α) →
      r.EpochsBetween (m * 26 + (26 + (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)))) s T → False := by
    intro m
    induction m with
    | zero =>
      intro s S h E
      obtain ⟨u, E1, E2⟩ := epochs_add 26 (epochs_fewer (a' := 26 + (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α))) E (by omega))
      obtain ⟨v, -, S', K, h2⟩ := S.chunk n8 O hB hN hJ A P E1 E2
      have := S'.weight_nonneg D K
      push_cast at h; linarith
    | succ m ih =>
      intro s S h E
      obtain ⟨u, E1, E2⟩ := epochs_add 26 (b := m * 26 + (26 + (1 + gradeTail J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)))) (by convert E using 1; ring)
      obtain ⟨v, vu, S', -, h2⟩ := S.chunk n8 O hB hN hJ A P E1 (epochs_fewer E2 (by omega))
      push_cast at h
      exact ih v S' (by linarith) (epochs_earlier vu E2)
  unfold railEpochs at hE
  refine count _ s S ((S.weight_le D (S.kept n8 O hB hN hJ A P (epochs_fewer hE (by omega)))).trans ?_) hE
  exact (div_le_iff₀ ρ0).1 (Nat.le_ceil (((4 + δ / α) * (4 * w.1.n) + 10 / 3) / (δ / α)))

/-- **`rail_ends`: the states of this file end in time**, leaders `Apart`, even `n ≥ 8`. `i`, `f`, `j` are three followers of one half; `i` rests on its row; and the old target of `j` is above its row (`GradeHung`) or under it (`GradeDips`). -/
theorem rail_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : GradeCrew r α c b i f j) (S : GradeHung r α c b b' l l' i f j H s ∨ GradeDips r α c b b' l l' i f j H s)
    (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : False := by
  rcases S with S | S
  · exact hung_ends n8 O hB hN hJ A P S hE
  · exact dips_ends O hB hN hJ A P S (epochs_fewer hE (by unfold railEpochs gradeTail; omega))

/-! ## 10. The condition on one state -/

/-- **The states that are settled here**: `GradeHung` or `GradeDips`, for three followers of the half of `b`. A condition on the state at `t`. -/
def GradeRail (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) (i f j : Fin w.1.n) : Prop :=
  GradeCrew r α c b i f j ∧ (GradeHung r α c b b' l l' i f j H t ∨ GradeDips r α c b b' l l' i f j H t)

/-- **`Pegged` for no height and no two followers**, in either order of the leaders, if both leaders are at the height `H` and at most one follower has its target at its place and is from its row under `H` up to `1/3` above it. So `GradeRail` takes out states that are not `Pegged`: only `i` need be such a follower. -/
theorem not_pegged (D : Duo r α c e b b' l l') (hl : (plc r α c t l).2 = H ∧ (plc r α c t l').2 = H)
    (h : ∀ i g, Fo r α c i → Fo r α c g → i ≠ g → ((tgt r α c t i).2 = (plc r α c t i).2 ∧ rowOf w.1.col H i ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ rowOf w.1.col H i + 1 / 3) →
      ¬ ((tgt r α c t g).2 = (plc r α c t g).2 ∧ rowOf w.1.col H g ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ rowOf w.1.col H g + 1 / 3)) (i g : Fin w.1.n) (y : ℝ) :
    (Two r α c b i g → ¬ Pegged r α c b b' l l' i g y t) ∧ (Two r α c b' i g → ¬ Pegged r α c b' b l' l i g y t) := by
  have key : ∀ {b b' l l'}, Duo r α c e b b' l l' → (plc r α c t l).2 = H → Two r α c b i g → Pegged r α c b b' l l' i g y t → False := fun {b b' l l'} D hl P S => by
    have k1 := S.lead.1.high D
    have k2 := S.lead.1.1.2
    have near : ∀ {q}, At r α c (rowOf w.1.col y q) t q → (tgt r α c t q).2 = (plc r α c t q).2 ∧ rowOf w.1.col H q ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ rowOf w.1.col H q + 1 / 3 := fun {q} a => by
      have k3 := rowOf_sub (w := w) H y q
      exact ⟨a.2.trans a.1.symm, by linarith [a.1], by linarith [a.1]⟩
    exact h i g P.foll.1 P.foll.2 P.ne (near S.rest.1) (near S.rest.2)
  exact ⟨fun P S => key D hl.1 P S, fun P S => key D.symm hl.2 P S⟩

/-! ## 11. The residual -/

/-- **`Selvage` without the states of this file**, for either order of the leaders, any height and any three followers of one half: a condition on the state at `t`. -/
structure Grain (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  selvage : Selvage r α c b b' l l' H t T
  clear : Apart r α c l l' → ∀ y i f j, ¬ GradeRail r α c b b' l l' y t i f j ∧ ¬ GradeRail r α c b' b l' l y t i f j

/-- **From `Selvage`**: over in time, or `Grain` at the same time. -/
theorem selvage_grain (n8 : 8 ≤ w.1.n) (h : Selvage r α c b b' l l' H t σ) (σT : σ ≤ T) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) t T) : Grain r α c b b' l l' H t T :=
  ⟨⟨⟨⟨⟨⟨pulp_later h.weft.weave.splice.cord.pulp σT, h.weft.weave.splice.cord.free⟩, h.weft.weave.splice.free⟩, h.weft.weave.clear⟩, h.weft.clear⟩, h.clear⟩, fun A _ _ _ _ =>
    ⟨fun S => rail_ends n8 O hB hN hJ A S.1 S.2 hE, fun S => rail_ends n8 O.symm hB.symm hN hJ (apart_symm A) S.1 S.2 hE⟩⟩

/-- **What a `Grain` is**, the leaders `Apart`, `l'` with a service from its end, `l` at rest at its end, `i` at rest on its row, `f` and `j` two more followers of the half of `i`. With `f` not under its row, `j` has no target under its row from a place not above it. And with `f` `GradeSet` and not above `H`, and `j` not under its row, every follower but `i`, of either half, has its place or its target `3/4` above its row at least. -/
theorem Grain.why (h : Grain r α c b b' l l' H t T) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Serves r α c b' l' H t) (hz : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (P : GradeCrew r α c b i f j ∨ GradeCrew r α c b' i f j)
    (hi : At r α c (rowOf w.1.col H i) t i) :
    ((rowOf w.1.col H f ≤ (plc r α c t f).2 ∧ rowOf w.1.col H f ≤ (tgt r α c t f).2) → ¬ ((plc r α c t j).2 ≤ rowOf w.1.col H j ∧ (tgt r α c t j).2 < rowOf w.1.col H j)) ∧
      ((GradeSet (rowOf w.1.col H f) (plc r α c t f).2 (tgt r α c t f).2 ∧ (plc r α c t f).2 ≤ H ∧ (tgt r α c t f).2 ≤ H) → (rowOf w.1.col H j ≤ (plc r α c t j).2 ∧ rowOf w.1.col H j ≤ (tgt r α c t j).2) →
        ∀ k, k ≠ i → Fo r α c k → rowOf w.1.col H k + 3 / 4 ≤ (plc r α c t k).2 ∨ rowOf w.1.col H k + 3 / 4 ≤ (tgt r α c t k).2) := by
  obtain ⟨⟨hl, -⟩, e3, -⟩ := R
  have e4 := (D.look hl).1.trans e3
  have L : Lair r α c b H (plc r α c t l) (tgt r α c t l) := by rw [hz.1, hz.2]; exact ⟨nook_end D, .inl (nook_end D)⟩
  have L' : Lair r α c b' H (plc r α c t l') (tgt r α c t l') := by rw [e3, e4]; exact ⟨nook_end D.symm, .inl (nook_end D.symm)⟩
  rcases P with P | P
  · refine ⟨fun a d => (h.clear A H i f j).1 ⟨P, .inr ⟨hi, L, L', a, d⟩⟩, fun a d k ki hk => ?_⟩
    by_contra no
    push Not at no
    exact (h.clear A H i f j).1 ⟨P, .inl ⟨hi, L, L', a, d, k, ki, hk, no⟩⟩
  · refine ⟨fun a d => (h.clear A H i f j).2 ⟨P, .inr ⟨hi, L', L, a, d⟩⟩, fun a d k ki hk => ?_⟩
    by_contra no
    push Not at no
    exact (h.clear A H i f j).2 ⟨P, .inl ⟨hi, L', L, a, d, k, ki, hk, no⟩⟩

/-- **The same beside a pair `f`, `g`, `l` not inside**, for a third follower `j` of the half of `l` on its row: its target is `3/4` above its row at least; and so is the target of every follower on its row, of either half, but `g`. -/
theorem Grain.why_pair (h : Grain r α c b b' l l' H t T) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1)
    (hj : Half r α c b j) (jn : j ≠ f ∧ j ≠ g) (dj : OnRow r α c H t j) : ∀ k, k ≠ g → Fo r α c k → OnRow r α c H t k → rowOf w.1.col H k + 3 / 4 ≤ (tgt r α c t k).2 := by
  obtain ⟨hz, R, -⟩ := h.selvage.weft.weave.splice.cord.pulp.pith.core.pending O ht P h0 z0
  have dj' : (plc r α c t j).2 = rowOf w.1.col H j := dj
  have r1 := rowOf_le w.1.col H f
  obtain ⟨a1, a2⟩ := P.rest.1
  obtain ⟨k1, k2⟩ := h.why O.duo A R hz (.inl ⟨⟨P.foll.2, P.own.2⟩, ⟨P.foll.1, P.own.1⟩, hj, P.ne, jn.2, jn.1⟩) P.rest.2
  have k3 : rowOf w.1.col H j ≤ (tgt r α c t j).2 := not_lt.1 fun k => k1 ⟨by linarith, by linarith⟩ ⟨dj'.le, k⟩
  intro k kg hk dk
  have dk' : (plc r α c t k).2 = rowOf w.1.col H k := dk
  rcases k2 ⟨.inr ⟨by linarith, by linarith⟩, a1.le, a2.le⟩ ⟨dj'.ge, k3⟩ k kg hk with a | a
  · linarith
  · exact a

/-- `SelvageLeft` with `Grain` in place of `Selvage`. -/
def GrainLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Grain r α c b b' l l' H τ T)

theorem GrainLeft.left (h : GrainLeft r α c b b' l l' H s T) : SelvageLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Grain.selvage⟩

theorem grainLeft_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SelvageLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : GrainLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (selvage_grain n8 h3 σT O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutSelvage` with `Grain` in place of `Selvage`.** -/
structure OutGrain (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ GrainLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutGrain` is contained in `OutSelvage`.** -/
theorem OutGrain.outSelvage (h : OutGrain r α c b b' l l' X t T) : OutSelvage r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outGrain_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutSelvage r α c b b' l l' X t σ) (hE : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : OutGrain r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, grainLeft_of n8 O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutGrain`, or `InLess` as it is. -/
def HomeGrain (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutGrain r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeGrain` is contained in `HomeSelvage`.** -/
theorem HomeGrain.homeSelvage (h : HomeGrain r α c b b' l l' t T) : HomeSelvage r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutGrain.outSelvage id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeGrain` for one of the leaders. Up to `T₇` as in `over_or_homeSelvage`, then `railEpochs` epochs. -/
theorem over_or_homeGrain {T₁ T₂ T₃ T₄ T₅ T₆ T₇ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T₁)
    (hE₂ : r.EpochsBetween (1 + goneEpochs J N) T₁ T₂) (hE₃ : r.EpochsBetween (3 + goneEpochs J N) T₂ T₃) (hE₄ : r.EpochsBetween (4 + goneEpochs J N) T₃ T₄)
    (hE₅ : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) T₄ T₅) (hE₆ : r.EpochsBetween (wovenEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₅ T₆)
    (hE₇ : r.EpochsBetween (peggedEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₆ T₇) (hE₈ : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₇ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeGrain r α c b b' l l' t T ∨ HomeGrain r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeSelvage D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₃ hE₄ hE₅ hE₆ hE₇ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₈), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outGrain_of n8 O hB hN hJ h hE₈) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outGrain_of n8 O.symm hB.symm hN hJ h hE₈) id⟩)

end SevenLastHomeOutPithGrade

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
