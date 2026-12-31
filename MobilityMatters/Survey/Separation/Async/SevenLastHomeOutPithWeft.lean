module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutPithWeave

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Weft`, two followers on their rows are enough

Hub task 8124, after 8108 (`SevenLastHomeOutPithWeave.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.**  With leaders that are `Apart`, and **two different followers of one half at rest on their rows**, all the rest of the followers may have any places and any old targets.  The leaders are in their nooks, for example at rest at their ends, as in `Weft.why`.  So, for such leaders that are `Apart`:

* **item (1) of the task**, in full: an old target of a follower of the half of `l'` when no two followers of this half are on their rows, beside a `Twain` pair at rest on its rows in the half of `l`;
* **item (4)**, its three kinds, beside such a pair at rest: a target under the own row before the follower has landed, a target above `H`, an old target of a follower that is on its row (not one of the pair itself);
* **item (2)**, a part: the two followers may have the same colour.

Item (3) (leaders not `Apart`), the rest of item (2) (in neither half do two followers rest on their rows) and item (5) (whether a run reaches the residual) are not settled.  The new residual `Selvage` is contained in `Weft`; its new condition is on one state.

The words of `SevenLastHomeOutPithWeave.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`: a service or a final phase; all other looks of a leader are *bad*), *over in time*, the *row* of a follower under the height `H` (`rowOf`), `Apart` (the leaders have one colour, and no follower has it), the *signal point* for a follower (`point`), the *ray* for it, from the end `(b, H)` to its signal point, the *nook* (`Nook`) of an end, and `Lair`: the leader is in its nook, and its target is there too or straight outside at the same height.  `Down` of 8108 is opened here as `OnRow`: the place is on the own row.

A state is **pegged** (`Pegged`) if `i`, `g` rest on their rows under `H`, and both leaders are as `Lair` says.  This is said about one state, and **nothing is asked about the other followers**.

## Results

1. **`pegged_ends`**: even `n ≥ 8`, leaders `Apart`, `i ≠ g` followers of one half.  From a `Pegged` state: over in time, `peggedEpochs` epochs.
2. **`Pegged.next`**: one event keeps the state, or a leader is outside (`Gone`, over in time by `gone_ends`).
3. **`woven_pegged`**: a `Woven` state is pegged.  **`not_woven`**: a state with a target under the own row, or more than `1/3` above `H`, is not woven; by **`ends_pegged`** it can be pegged, so `Woven` left such states.
4. **`weft_selvage`**: from any `Weft`, over in time, or a **`Selvage`** at the same time: `Weft`, and the state is not pegged, for either order of the leaders, any height, any two followers of one half.  **`Selvage.why`**: if `l'` has a service from its end and `l` rests at its end, in neither half do two followers rest on their rows.  **`Selvage.why_pair`** says it beside a pair.  `over_or_homeSelvage` puts it into case B with both leaders home.

## Why the other followers do not matter

* **The pair stays.**  `i` sees `g` on its row, so a signal that it reads is one for `H`, from the right signal point, and it is on its row already (`row_stays` of 8086); and the same for `g`.
* **The pair fixes the height** (`Pegged.sky`): every service and every final view of a leader is one for `H`; there is no homecoming, as a leader in its nook is too high for it.  Different colours are not needed.
* **So the leaders do what they did in 8108** (`peg_lead_look`): a good look moves a leader on a ray for `H` or towards its end, a bad one straight outwards by a least move, or outside.
* **The other followers can be sent wrongly**: if all others of the half are exactly the same `η ≤ 1/3` over their rows, a signal for `H + η` can be read, and a follower can be sent under its own row.  `Side` of 8108 is then lost.  This is by hand, with no Lean statement; it is why the followers are counted here in another way.
* **The grade of a follower** (`grade`): `2` above its row, `1` on it, `0` under it; `3` on it with a target above, `4` under it with a target that is not.  It never rises (`grade_next`): a signal does not send a follower upwards, and a follower that reads a final phase stays on its side of its row, as the row of the leaders' colour is at least `1` away (`ask`).
* **The number of the state** (`weight`): `4 + ρ` for each step of each grade, `ρ` the least move, and for each leader the number of 8108, taken for the rays of the followers *above* their rows (`pegNum`).  It falls by `ρ` at each bad look and each change of a grade, and never rises (`Pegged.weight_next`).
* **Something happens in `pegStillEpochs` epochs** (`PegStill.ends`), with good looks only and no change of a grade otherwise: if somebody is under its row, the leader of the other half has no good view (`PegStill.sunk`); if all are on their rows, all good views are final views, and the start is over; else 25 epochs of services make the state clean (`Busy.clean`), or a final phase is read, and then one follower only is off its row, under `H`, and four epochs are enough (`PegStill.one`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written, and `uT : u ≤ T` where "`uT`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Apart* is `A : Apart r α c l l'`.
*Two* is `P : Two` (`i`, `g` are different followers of the half of `b`).  *Team* is `tm : Team` for the places at `t`.  *Sky* is `R : Sky` at `t` (no homecoming, every final view and every service is one for `H`, two followers are on their rows).  *Inside'* is `z'` (the place of the other leader is not outside).  *Kept* is `K` (no target of a leader is outside).  `hE`, `E` give the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeSelvage`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` up to `T₁`, `hE₂` from `T₁` to `T₂`, `hE₃` from `T₂` to `T₃`, `hE₄` from `T₃` to `T₄`, `hE₅` from `T₄` to `T₅`, `hE₆` from `T₅` to `T₆`, `hE₇` from `T₆` to `T` | PROVED: over in time, or `HomeSelvage` for one of the two leaders; the epochs of `over_or_homeWeft`, then `peggedEpochs` |
| `HomeSelvage.homeWeft`; `OutSelvage.outWeft`; `SelvageLeft.left`; **`Selvage.weft`** (a field) | `h`, the smaller residual | PROVED: the residual of 8108, at the same times |
| `outSelvage_of`; `selvageLeft_of` | Eight, Open, Low, `h : OutWeft` up to `σ`; `h : WeftLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutSelvage`; `SelvageLeft`; `peggedEpochs` |
| **`weft_selvage`** | Eight, `h : Weft` from `t` up to `σ`, `σT : σ ≤ T`, Open, Low, `hE` from `t` to `T` | PROVED: `Selvage` at the same time; `peggedEpochs` |
| **`Selvage.why`** | `h : Selvage`, Duo, Apart, `R : Serves` (`l'` looks at its end and has a service), `hz` (`l` rests at its end), `P` (`i`, `g` are different followers of the half of `b`, or of the half of `b'`) | PROVED: `i`, `g` do not both rest on their rows, one state |
| **`Selvage.why_pair`** | `h : Selvage`, Open, `ht`, Apart, `P : Pair`, `h0`, `z0` (`l` is not inside, place and target) | PROVED: no follower of the half of `l` but `g` rests on its row, and no two of the half of `l'` do, one state |
| **`ends_pegged`** | Duo, `ends` (both leaders rest at their ends), `rest` (`i`, `g` rest on their rows) | PROVED: `Pegged`, one state |
| **`woven_pegged`** | `S : Woven`, Two | PROVED: `Pegged`, one state |
| **`not_woven`** | Duo, `hl` (both leaders are at the height `H`), `hj`, `h` (the target of the follower `j` is under its own row, or more than `1/3` above `H`) | PROVED: not `Woven`, for any followers and height and both orders of the leaders, one state |
| **`pegged_ends`** | Eight, Open, Low, Apart, Two, `S : Pegged` at `s`, `hE` | PROVED: contradiction; `peggedEpochs` |
| **`Pegged.chunk`** | `S`, Eight, Open, Low, Apart, Two, `E` (`pegStillEpochs` up to `u`), `hE` (`1 + goneEpochs` after `u`) | PROVED: at some time up to `u`, `Pegged`, no target outside, and the number is a least move lower |
| `Pegged.lasts`; `Pegged.kept` | `S` at `s`, Open, Low, Apart, Two, `hE` | PROVED: `Pegged` as long as `goneEpochs` are left; no target is outside if `1 + goneEpochs` are left |
| **`Pegged.weight_next`** | `S` at `t`, `S'` at `t + 1`, Open, `ht`, Apart, Two, Kept at `t` and `t + 1` (`K`, `K'`) | PROVED: the number does not rise, and falls by a least move after a bad look or a change of a grade; one event |
| `Pegged.weight_nonneg`; `Pegged.weight_le` | `S`, Duo, Kept | PROVED: the number is at least `0`, at most `(4 + ρ) · 4n + 10/3`, one state |
| **`Pegged.next`** | `S` at `t`, Open, `ht`, Apart, Two | PROVED: `Pegged`, or `Gone` for one of the leaders, at `t + 1`; one event |
| **`Pegged.sky`**; `Pegged.team` | `S`, Duo, and for the first Apart, Two | PROVED: `Sky`; `Team`, one state |
| **`PegStill.ends`** | `S : PegStill` from `s` to `u`, Open, `uT`, Eight, Apart, `E` (`pegStillEpochs`) | PROVED: contradiction |
| **`PegStill.one`** | `S`, Open, `uT`, Eight, Apart, `sτ : s ≤ τ`, `hq` (`q` is of the half of `b`), `up` (it is above its row all the time), `h` (it is under `H` at `τ`), `cool` (from `τ` on its target is under `H` if its place is), `oth` (all others are on their rows all the time), `E` (4 epochs from `τ` to `u`) | PROVED: contradiction |
| **`PegStill.sunk`** | `S`, Duo, Apart, `E` (one epoch), `hf` (`f` is of the half of `b`), `h` (it is under its row all the time) | PROVED: contradiction |
| `PegStill.rested` | `S`, Open, `uT`, Apart, `E` (one epoch from `τ` to `m`), `sτ`, `hq`, `hj`, `jq` (`q ≠ j` are of the half of `b`), `dq`, `dj` (both are on their rows all the time) | PROVED: `q` rests on its row from `m` on |
| `PegStill.cool` | `S`, Open, `uT`, Apart, `E` (one epoch from `s` to `m`), `hq` (`q` is a follower) | PROVED: from `m` on its target is under `H` if its place is |
| `PegStill.down`; `PegStill.up` | `S`, `h1`, `h2` (a time of the stretch), `hf` (`f` is a follower), and for the first Open, `uT`, Apart, `E` (one epoch) | PROVED: `f` is on its row, or above it, at this time just if it is at `s` |
| `PegStill.team`; `PegStill.symm` | `S`, Duo, `h1`, `h2`; `S` | PROVED: `Team`; the leaders exchanged |
| **`peg_lead_look`** | `N : Nook` for the place of `l`, Open, `ht`, Apart, Inside', Sky, `hl` (`l` looks) | PROVED: a good view gives `PegFair`; a bad one a target straight outwards, `1/2` outside or a least move farther out; one event |
| **`ask`** | Open, `ht`, Apart, Team, Sky, `hq`, `hl` (the follower `q` of the half of `b` looks) | PROVED: it keeps its height; or `l` is strictly inside, and `q` is not sent upwards, and not under its row if another one of the half is on its row and `l` is in its nook; or all others are on their rows, both leaders on their base columns, and `q` stays under `H` and on its side of its row; one event |
| **`grade_next`**; `look_grade` | Open, `ht`, Apart, Team, Sky, `hq` (`q` is a follower), and for the second `hl` (it looks) | PROVED: its grade does not rise; and after a look it is at most `2`; one event |
| `lair_next` | `L : Lair` at `t`, Open, `ht`, Apart, Inside', Sky | PROVED: `Lair`, or `l` is outside (`Off`), at `t + 1`, one event |
| `num_next` | `L`, Open, `ht`, Apart, Inside', Sky, `N'` (the new target is in the nook) | PROVED: the number of `l` does not rise, and falls by a least move after a bad look, one event |
| `rows_final` | Sky, Duo, Team, `h` (all followers are on their rows), `hp`, `hS` (the leader `p` has a good view) | PROVED: it has a final view, one state |
| `peg_serve_ge` | Duo, Team, `V : Serve` for `H`, `hf` (`f` is a follower) | PROVED: `f` is not under its row, one state |
| `Sky.other`; `third_ex`; `lair_aim` | Sky; Duo, Eight; `L : Lair`, `h` (the target of `l` is not outside) | PROVED: beside any robot some follower is on its row; beside any two robots there is a third follower in the half of `b'`; the target is in the nook |
| `PegFair.flat`; `PegFair.stay`; `PegFair.nook`; `PegFair.num_le` | `G : PegFair`, Duo; and `hq`, `no` (`q` of the half is in `U`); for `stay` also Team and `h` (the leader is at its signal point); for `nook`, `num_le` instead `N : Nook` for the place | PROVED: not steeper than the ray for `q`, before and after; it stays; the target is in the nook; the number does not rise |
| `num_bad`; `num_mem` | Duo, `N` (the place is in the nook), and for the first `N'` (so is the target), `r0 : 0 < ρ`, `h1` (`ρ` farther out), `h2` (at the same height) | PROVED: the number falls by `ρ`; it is between `0` and `5/3` |
| `grade_move`; `grade_look`; `grade_one` | `g0`, `g1` (a part of the way); `h` (the new target is not above the place, or both are under the row, or the place is above the row); `h` (the grade is at most `2`) | PROVED: the grade does not rise; the same, and it is at most `2`; it is `1` just on the row |
| `grade_two`; `grade_le` | none | PROVED: the grade is `2` just above the row; it is at most `4` |
| `grade`, `gradeAt`, `PegUp`, `PegFair`, `pegNum`, `Sky`, `Pegged`, `weight`, `PegStill`, `pegStillEpochs`, `peggedEpochs`, `Selvage`, `SelvageLeft`, `OutSelvage`, `HomeSelvage` | | DEFINED |

`PegFair` and `pegNum` are `Good` and `val` of 8108 for any set `U` of followers in place of those off their rows; the proofs of their lemmas follow the ones there.  There is no computation behind this file: no program was run for it.

**Not covered here.**

* **`Selvage`**, its cases.  Neither a run with it is given, nor a proof that there is none (item (5) of the task):
  * **(i), an old target**, any kind (strictly between the own row and `H`, on or under the own row, above `H`, or of a follower that is on its row), what is left:
    * **the rest of item (2)**: in neither half do two followers rest on their rows.  This includes a follower on its row that has an old target itself, if without it no two of its half rest on their rows; and two followers on their rows that are of different halves;
    * **item (3)**: all of this if the leaders are not `Apart`.  Untouched here;
  * **(i) with `l` inside, with its place or its target, and `l` that `Enters`**; (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`; (iv) `l` on its base column that `Enters`, the leaders `Apart`: left as in 8029, but for pegged states.
* **The condition `Pulp.met` is on a later state**, and is still a part of `Selvage`, through `Weft`, `Weave`, `Splice` and `Cord`.  `Cord.free`, `Splice.free`, `Weave.clear`, `Weft.clear` and `Selvage.clear` are on the state at `t`.
* **Strictness**: `Selvage` is contained in `Weft`, and what is taken out is over in time; that a `Weft` with a pegged state occurs in a run is not proved.  `not_woven` and `ends_pegged` are about states only.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 8108 as they are.  Later files on some of them are not joined here.
* Whether `OutSelvage` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeSelvage` is stated for one only.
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

namespace SevenLastHomeOutPithWeft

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

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p q z k : Fin w.1.n}
  {s t u v σ T N J τ m : ℕ} {H B X β y γ ρ : ℝ} {x x' : ℝ × ℝ} {U : Fin w.1.n → Prop}

/-! ## 1. The grade of a follower -/

/-- **The grade of a follower** with the row `a`, the place `x` and the target `y` (heights): `2` above its row, `1` on it, `0` under it; but `3` if it is on its row and its target is above, and `4` if it is under its row and its target is not. -/
def grade (a x y : ℝ) : ℕ := if a < x then 2 else if x = a then (if a < y then 3 else 1) else if a ≤ y then 4 else 0

/-- **On the way** the grade does not rise. -/
theorem grade_move {a x y γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : grade a (x + γ * (y - x)) y ≤ grade a x y := by
  have k0 : a ≤ x → a ≤ y → a ≤ x + γ * (y - x) := fun h1 h2 => mix_ge g0 g1 h1 h2
  have k1 : a < x → a < y → a < x + γ * (y - x) := fun h1 h2 => by
    have := mix_ge g0 g1 (min_le_left x y) (min_le_right x y)
    exact (lt_min h1 h2).trans_le this
  have k3 : x ≤ a → y ≤ a → x + γ * (y - x) ≤ a := fun h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1), mul_nonneg g0 (sub_nonneg.2 h2)]
  have k4 : x < a → y < a → x + γ * (y - x) < a := fun h1 h2 => by
    have hm := max_lt h1 h2
    have := mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 (le_max_left x y))
    have := mul_nonneg g0 (sub_nonneg.2 (le_max_right x y))
    nlinarith
  generalize x + γ * (y - x) = p at *
  unfold grade
  rcases lt_trichotomy a x with h | h | h <;> rcases lt_trichotomy a y with h' | h' | h' <;> split_ifs <;> first | omega | (exfalso; grind)

/-- **A look**: the new target `y'` is not above the place, or the follower is above its row, or it is under its row with the new target. The grade does not rise, and is at most `2`. -/
theorem grade_look {a x y y' : ℝ} (h : y' ≤ x ∨ (x < a ∧ y' < a) ∨ a < x) : grade a x y' ≤ grade a x y ∧ grade a x y' ≤ 2 := by
  unfold grade
  rcases lt_trichotomy a x with h1 | h1 | h1 <;> split_ifs <;> first | omega | (exfalso; grind)

theorem grade_le {a x y : ℝ} : grade a x y ≤ 4 := by unfold grade; split_ifs <;> omega

theorem grade_two {a x y : ℝ} : grade a x y = 2 ↔ a < x := by unfold grade; split_ifs <;> simp_all

theorem grade_one {a x y : ℝ} (h : grade a x y ≤ 2) : grade a x y = 1 ↔ x = a := by
  unfold grade at h ⊢; split_ifs at h ⊢ <;> simp_all; all_goals first | omega | (rintro rfl; simp_all)

/-- The follower `f` is above its row under `H`. -/
def PegUp (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop := rowOf w.1.col H f < (plc r α c t f).2

/-- The grade of `f` at the time `t`, for the height `H`. -/
def gradeAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (f : Fin w.1.n) : ℕ := grade (rowOf w.1.col H f) (plc r α c t f).2 (tgt r α c t f).2

/-! ## 2. Good looks of a leader, and its number, for the followers above their rows -/

/-- **What a good look does to a leader** at `x`, with the new target `x'`; `U` are the followers above their rows. Along the ray of one follower `f`, outwards only if `f` is in `U` and inwards only if it is not, and no follower of the half nearer to the base than `f` is in `U`; or, with nobody of the half in `U`, straight towards the end. (`Good` of 8108 with `U` in place of the followers off their rows.) -/
def PegFair (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (U : Fin w.1.n → Prop) (x x' : ℝ × ℝ) : Prop :=
  (∃ f, Half r α c b f ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ (x = onWay b H (point r α c b H f) s ∧ x' = onWay b H (point r α c b H f) s') ∧
      ((s < s' → U f) ∧ (s' < s → ¬ U f)) ∧ (0 < s ∨ 0 < s' → ∀ g, Half r α c b g → |(plc r α c 0 g).1 - b| < |(plc r α c 0 f).1 - b| → ¬ U g)) ∨
    ((∀ g, Half r α c b g → ¬ U g) ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x' = partWay x (b, H) s)

theorem PegFair.nook (G : PegFair r α c b H U x x') (D : Duo r α c e b b' l l') (N : Nook r α c b H x) : Nook r α c b H x' := by
  rcases G with ⟨f, hf, s, s', -, ⟨s0, s1⟩, ⟨-, rfl⟩, -⟩ | ⟨-, s, s0, s1, rfl⟩
  · exact ray_nook D hf.1 hf.2 s0 s1
  · exact N.mix (nook_end D) D s0 s1

/-- Before and after a good look a leader is not steeper than the ray of a follower above its row. -/
theorem PegFair.flat (G : PegFair r α c b H U x x') (D : Duo r α c e b b' l l') (hq : Half r α c b q) (no : U q) : tilt r α c b H q x ≤ 0 ∧ tilt r α c b H q x' ≤ 0 := by
  rcases G with ⟨f, hf, s, s', ⟨s0, -⟩, ⟨s0', -⟩, ⟨rfl, rfl⟩, -, cl⟩ | ⟨h, -⟩
  · have key : ∀ a : ℝ, 0 ≤ a → (0 < a → 0 < s ∨ 0 < s') → a * tilt r α c b H q (point r α c b H f) ≤ 0 := fun a a0 ha => by
      rcases a0.eq_or_lt with rfl | a0
      · rw [zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos a0.le (cross D hf hq (not_lt.1 fun k => cl (ha a0) q hq k no))
    rw [tilt_way D, tilt_way D]
    exact ⟨key s s0 .inl, key s' s0' .inr⟩
  · exact absurd no (h q hq)

/-- **At the signal point of a follower above its row** a good look keeps the leader there. -/
theorem PegFair.stay (G : PegFair r α c b H U x x') (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hq : Half r α c b q) (no : U q) (h : x = point r α c b H q) :
    x' = point r α c b H q := by
  rcases G with ⟨f, hf, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, ⟨e1, e2⟩, ⟨-, c2⟩, -⟩ | ⟨k, -⟩
  · obtain ⟨d1, d2⟩ := tm.signal_inj (Ξ := H) (D.lead t).1 (D.inner t hf.1).foll (by rw [D.column t hf.1]; exact hf.2) (D.inner t hq.1).foll (by rw [D.column t hq.1]; exact hq.2) s0 s1
      (by rw [pt_eq D hf.1 rfl, pt_eq D hq.1 rfl, ← e1, h])
    subst d1 d2
    have : s' = 1 := le_antisymm s1' (not_lt.1 fun k => c2 k no)
    rw [e2, this, onWay_one]
  · exact absurd no (k q hq)

/-- **The number of a leader with the target `x`**: strictly steeper than the ray of a follower of its half in `U`, how far it is inside and under `H` (`fall`); on such a ray, `1`; else `1` and `fall`. -/
def pegNum (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (U : Fin w.1.n → Prop) (x : ℝ × ℝ) : ℝ :=
  if ∃ f, (Half r α c b f ∧ U f) ∧ 0 < tilt r α c b H f x then fall b H x
  else if ∃ f, (Half r α c b f ∧ U f) ∧ tilt r α c b H f x = 0 then 1 else 1 + fall b H x

theorem num_mem (D : Duo r α c e b b' l l') (N : Nook r α c b H x) : 0 ≤ pegNum r α c b H U x ∧ pegNum r α c b H U x ≤ 5 / 3 := by
  have h0 := N.fall_nonneg
  have h1 := N.fall_le D
  unfold pegNum; split_ifs <;> constructor <;> linarith

/-- **A good look does not raise the number.** -/
theorem PegFair.num_le (G : PegFair r α c b H U x x') (D : Duo r α c e b b' l l') (N : Nook r α c b H x) : pegNum r α c b H U x' ≤ pegNum r α c b H U x := by
  have h0 := N.fall_nonneg
  have n1 : ¬ ∃ f, (Half r α c b f ∧ U f) ∧ 0 < tilt r α c b H f x := fun ⟨f, ⟨h1, h2⟩, h3⟩ => absurd h3 (not_lt.2 (G.flat D h1 h2).1)
  have n2 : ¬ ∃ f, (Half r α c b f ∧ U f) ∧ 0 < tilt r α c b H f x' := fun ⟨f, ⟨h1, h2⟩, h3⟩ => absurd h3 (not_lt.2 (G.flat D h1 h2).2)
  unfold pegNum
  rw [ite_eq_right n1, ite_eq_right n2]
  by_cases on : ∃ f, (Half r α c b f ∧ U f) ∧ tilt r α c b H f x' = 0
  · rw [ite_eq_left on]; split_ifs <;> linarith
  rw [ite_eq_right on]
  rcases G with ⟨f, hf, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, ⟨rfl, rfl⟩, ⟨c1, c2⟩, -⟩ | ⟨h, s, s0, s1, rfl⟩
  · have df : ¬ U f := fun k => on ⟨f, ⟨hf, k⟩, by rw [tilt_way D, tilt_self, mul_zero]⟩
    have le : s' ≤ s := not_lt.1 fun k => df (c1 k)
    have on' : ¬ ∃ g, (Half r α c b g ∧ U g) ∧ tilt r α c b H g (onWay b H (point r α c b H f) s) = 0 := by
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
  · have on' : ¬ ∃ g, (Half r α c b g ∧ U g) ∧ tilt r α c b H g x = 0 := fun ⟨g, hg, _⟩ => h g hg.1 hg.2
    rw [ite_eq_right on']
    have o : offs b (partWay x (b, H) s).1 = offs b x.1 + s * (offs b b - offs b x.1) := offs_mix D.b0 _ _ _
    have v : (partWay x (b, H) s).2 = x.2 + s * (H - x.2) := rfl
    unfold fall
    rw [o, v, offs_base D.b0]
    nlinarith [mul_nonneg s0 (neg_nonneg.2 N.1.1), mul_nonneg s0 (sub_nonneg.2 N.1.2)]

/-- **A bad look lowers it by a least move**, if it does not lead outside. -/
theorem num_bad (D : Duo r α c e b b' l l') (N : Nook r α c b H x) (N' : Nook r α c b H x') (r0 : 0 < ρ) (h1 : offs b x.1 + ρ ≤ offs b x'.1) (h2 : x'.2 = x.2) :
    pegNum r α c b H U x' ≤ pegNum r α c b H U x - ρ := by
  have a0 := N'.fall_nonneg
  have a1 := N.fall_le D
  have a2 : fall b H x' ≤ fall b H x - ρ := by unfold fall; rw [h2]; linarith
  have up : ∀ {f}, Half r α c b f → tilt r α c b H f x < tilt r α c b H f x' := fun {f} hf => by
    rw [tilt_out h2]
    have := mul_pos (show 0 < offs b x'.1 - offs b x.1 by linarith) (sub_pos.2 (pt_facts (H := H) D hf.1 hf.2).2.1)
    linarith
  unfold pegNum
  by_cases d : ∃ f, (Half r α c b f ∧ U f) ∧ 0 < tilt r α c b H f x
  · obtain ⟨f, hf, k⟩ := id d
    rw [ite_eq_left d, ite_eq_left ⟨f, hf, k.trans (up hf.1)⟩]; exact a2
  rw [ite_eq_right d]
  by_cases o : ∃ f, (Half r α c b f ∧ U f) ∧ tilt r α c b H f x = 0
  · obtain ⟨f, hf, k⟩ := id o
    rw [ite_eq_left o, ite_eq_left ⟨f, hf, k ▸ up hf.1⟩]; linarith
  rw [ite_eq_right o]
  split_ifs <;> linarith

/-! ## 3. What two followers on their rows fix, and one look -/

/-- **What holds at one time beside the pair**, for both halves alike: no homecoming; every final view and every service is one for `H`; and `i`, `g` are on their rows. -/
structure Sky (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (i g : Fin w.1.n) (t : ℕ) : Prop where
  home : ¬ ∃ X, HomeX (plc r α c t) X
  final : ∀ β p a X, Leads (plc r α c t) β p → InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X → X = H
  serve : ∀ X, Serve w.1.col (plc r α c t) (plc r α c t) X → X = H
  foll : (Fo r α c i ∧ Fo r α c g) ∧ i ≠ g
  low : OnRow r α c H t i ∧ OnRow r α c H t g

theorem Sky.other (R : Sky r α c H i g t) (q : Fin w.1.n) : ∃ j, Fo r α c j ∧ j ≠ q ∧ OnRow r α c H t j := by
  by_cases h : i = q
  · exact ⟨g, R.foll.1.2, fun k => R.foll.2 (h.trans k.symm), R.low.2⟩
  · exact ⟨i, R.foll.1.1, h, R.low.1⟩

/-- **The state of this file**: `i`, `g` rest on their rows under `H`, and each leader is in its nook, or is sent straight outside from there. Nothing is said about the other followers. -/
structure Pegged (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i g : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  rest : At r α c (rowOf w.1.col H i) t i ∧ At r α c (rowOf w.1.col H g) t g
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')

theorem Pegged.team (S : Pegged r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D S.lead.1.1.1 S.lead'.1.1.1

/-- **Two followers of one half on their rows fix the height**, whatever their colours. -/
theorem Pegged.sky (S : Pegged r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : Two r α c b i g) : Sky r α c H i g t := by
  have h1 := S.rest.1.1
  have h2 := S.rest.2.1
  have tm := S.team D
  have N := S.lead.1
  refine ⟨?_, fun β p a X hp hF => ?_, fun X V => ?_, ⟨P.foll, P.ne⟩, h1, h2⟩
  · rintro ⟨X, a1, a2, -⟩
    have a3 := a1 i (D.inner t P.foll.1)
    have a4 := (a2 b l (D.lead t)).2
    linarith [N.high D, N.1.1, rowOf_le w.1.col H i]
  · by_contra hX
    have k : ∀ {j : Fin w.1.n}, (plc r α c t j).2 = rowOf w.1.col H j → (plc r α c t j).2 ≠ rowOf w.1.col X j := fun {j} k k' => hX (by linarith [rowOf_sub (w := w) H X j])
    exact P.ne (off_one D A tm hp hF P.foll.1 (k h1) P.foll.2 (k h2))
  · obtain ⟨⟨k1, k2⟩, rd⟩ := half_read D tm V
    have b1 : H - 1 / 3 ≤ X := (N.high D).trans k1
    have b2 : X ≤ H + 1 / 3 := by linarith [N.1.2]
    rcases or_assoc.2 (rd g P.foll.2 P.own.2) with h | ⟨-, h⟩
    · exact level_eq (.inr h2) h b1 b2
    rcases or_assoc.2 (rd i P.foll.1 P.own.1) with h' | ⟨-, h'⟩
    · exact level_eq (.inr h1) h' b1 b2
    · exact absurd (one_called D tm P.foll.1 P.own.1 P.foll.2 P.own.2 h' h) P.ne

/-- In a service for `H` nobody is under its row. -/
theorem peg_serve_ge (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (V : Serve w.1.col (plc r α c t) (plc r α c t) H) (hf : Fo r α c f) : rowOf w.1.col H f ≤ (plc r α c t f).2 := by
  have k := rowOf_le w.1.col H f
  rcases half_or D hf with h | h
  · rcases (half_read D tm V).2 f h.1 h.2 with h | h | ⟨⟨h, -⟩, -⟩ <;> linarith
  · rcases (half_read D.symm tm V).2 f h.1 h.2 with h | h | ⟨⟨h, -⟩, -⟩ <;> linarith

/-- **One look of a leader** in its nook: a good one (`PegFair`); or a bad one, straight outwards, `1/2` outside or at least a least move. -/
theorem peg_lead_look (N : Nook r α c b H (plc r α c t l)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) (R : Sky r α c H i g t) (hl : r.Looks t l) :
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
      obtain rfl := R.final b l a X (D.lead t) hF
      obtain ⟨s, s0, s1, h, -⟩ := SevenLastHomeOutLift.final_rises tm D.even (D.lead t) hT R.home (O.no_wait ht) (fun γ q hq => by
        rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [SevenLastHomeOld.not_out D.b0 N.1.1, SevenLastHomeOld.not_out D.b0' z']) ha hF ⟨i, (D.inner t R.foll.1.1).foll, sub_eq_zero.2 R.low.1⟩ (D.lead' t) D.ne.symm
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
  · have low : (plc r α c t i).2 + 3 / 4 < (plc r α c t l).2 := by
      have := R.low.1
      unfold OnRow at this
      rw [this]; linarith [N.high D, rowOf_le w.1.col H i]
    have o : offs b (plc r α c t l).1 < 2 / 5 := by linarith [N.1.1]
    obtain ⟨m1, m2⟩ := bad_level D.n5 (D.lead t) D.b0 hT R.home (O.no_wait ht) hS o (D.inner t R.foll.1.1) low
    have k := bad_gain D.n5 (D.lead t) D.b0 hT R.home (O.no_wait ht) hS o (D.inner t R.foll.1.1) low D.step_pos.le
    refine ⟨⟨?_, m2⟩, k⟩
    rcases k with k | k
    · linarith [N.1.1]
    · linarith [D.step_pos]

/-- **One look of any follower `q` of the half of `b`**: it keeps its height; or `l` is strictly inside, and `q` is not sent upwards, and not under its row if `l` is in its nook and another follower of the half is on its row; or it reads a final phase: all others are on their rows, both leaders are on their base columns, and `q` stays under `H` and on its side of its row. -/
theorem ask (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (R : Sky r α c H i g t) (hq : Half r α c b q) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨
    (offs b (plc r α c t l).1 < 0 ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 ∧
      ∀ j, Half r α c b j → j ≠ q → OnRow r α c H t j → Nook r α c b H (plc r α c t l) → rowOf w.1.col H q ≤ (tgt r α c (t + 1) q).2) ∨
    ((∀ f, Fo r α c f → f ≠ q → OnRow r α c H t f) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ ((plc r α c t q).2 < H ∧ (tgt r α c (t + 1) q).2 < H) ∧
      (((plc r α c t q).2 < rowOf w.1.col H q ∧ (tgt r α c (t + 1) q).2 < rowOf w.1.col H q) ∨ (rowOf w.1.col H q < (plc r α c t q).2 ∧ rowOf w.1.col H q < (tgt r α c (t + 1) q).2))) := by
  have D := O.duo
  rcases see O ht A tm hq R.home hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z1, z2⟩ | ⟨home, X, oth, h1, h2⟩
  · exact .inl h
  · refine .inr (.inl ⟨?_, z2, fun j hj jq dj N => ?_⟩)
    · rw [hs]
      exact (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) hq.1⟩ hq.2 hq.1.foll k1 k2).1
    · have hX : Ξ = H := level_eq (.inr dj) (oth j hj.1 hj.2 jq) (by linarith [N.high D]) (by linarith [N.1.2])
      subst hX
      obtain ⟨-, rfl⟩ := N.sig D tm hq.1 hq.2 k1 k2 hs
      exact z1
  · obtain ⟨j, hj, jq, dj⟩ := R.other q
    have hX : X = H := by
      have h1 := oth j jq hj
      unfold OnRow at dj
      linarith [rowOf_sub (w := w) H X j]
    subst hX
    have h3 := SevenLastHomeOutHalf.leadRow_far A hq.1 X
    have h5 := rowOf_le w.1.col X l
    unfold SevenLastHomeOutHalf.leadRow at h3
    refine .inr (.inr ⟨fun f hf fq => oth f fq hf, home, ?_⟩)
    unfold rowOf at h1 h2 h3 h5 ⊢
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h2
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases le_abs'.1 h3 with h3 | h3
    · exact .inr ⟨by linarith, by linarith⟩
    · exact .inl ⟨by linarith, by linarith⟩

/-- **The grade after a look** is not higher, and at most `2`. -/
theorem look_grade (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (R : Sky r α c H i g t) (hq : Fo r α c q) (hl : r.Looks t q) :
    gradeAt r α c H (t + 1) q ≤ gradeAt r α c H t q ∧ gradeAt r α c H (t + 1) q ≤ 2 := by
  have D := O.duo
  have key : (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 ∨ ((plc r α c t q).2 < rowOf w.1.col H q ∧ (tgt r α c (t + 1) q).2 < rowOf w.1.col H q) ∨ rowOf w.1.col H q < (plc r α c t q).2 := by
    rcases half_or D hq with h | h
    · rcases ask O ht A tm R h hl with k | ⟨-, k, -⟩ | ⟨-, -, -, k⟩
      exacts [.inl k.le, .inl k, .inr (k.imp id And.left)]
    · rcases ask O.symm ht (apart_symm A) tm R h hl with k | ⟨-, k, -⟩ | ⟨-, -, -, k⟩
      exacts [.inl k.le, .inl k, .inr (k.imp id And.left)]
  unfold gradeAt
  rw [(D.look hl).2.1]
  exact grade_look key

/-- **One event**: no grade rises. -/
theorem grade_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (R : Sky r α c H i g t) (hq : Fo r α c q) :
    gradeAt r α c H (t + 1) q ≤ gradeAt r α c H t q := by
  rcases O.duo.one t q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
  · unfold gradeAt; rw [e1, e2]; exact grade_move g0 g1
  · exact (look_grade O ht A tm R hq hl).1

/-- One event for a leader in its nook, or sent outside from there: the same, or it is outside. -/
theorem lair_next (L : Lair r α c b H (plc r α c t l) (tgt r α c t l)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) (R : Sky r α c H i g t) :
    Lair r α c b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∨ SevenLastHomeOutPithWeave.Off r α c b l H (t + 1) := by
  have D := O.duo
  unfold SevenLastHomeOutPithWeave.Off
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact L.mix D g0 g1
  · obtain ⟨k1, k2⟩ := peg_lead_look L.1 O ht A z' R hl
    rw [e1]
    by_cases hS : Snd w.1.col (plc r α c t) l
    · exact .inl ⟨L.1, .inl ((k1 hS).nook D L.1)⟩
    · exact .inl ⟨L.1, L.1.out D (k2 hS).1.1.le (k2 hS).1.2⟩

/-- **One event keeps the state, or a leader is outside.** -/
theorem Pegged.next (S : Pegged r α c b b' l l' i g H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Two r α c b i g) :
    Pegged r α c b b' l l' i g H (t + 1) ∨ Gone r α c b b' l l' g H (t + 1) ∨ Gone r α c b' b l' l g H (t + 1) := by
  have D := O.duo
  have tm := S.team D
  have R := S.sky D A P
  have ri := rest_next D S.rest.1 fun hl => row_stays O ht A tm S.lead.1 P.foll.1 P.own.1 S.rest.1.1 P.foll.2 P.own.2 P.ne.symm S.rest.2.1 R.home hl
  have rg := rest_next D S.rest.2 fun hl => row_stays O ht A tm S.lead.1 P.foll.2 P.own.2 S.rest.2.1 P.foll.1 P.own.1 P.ne S.rest.1.1 R.home hl
  have L' := lair_next S.lead' O.symm ht (apart_symm A) S.lead.1.1.1 R
  rcases lair_next S.lead O ht A S.lead'.1.1.1 R with L | ⟨o1, o2, o3⟩
  · rcases L' with L' | ⟨o1, o2, o3⟩
    · exact .inl ⟨⟨ri, rg⟩, L, L'⟩
    · exact .inr (.inl ⟨⟨o1, o2⟩, ⟨L.high D, o3⟩, rg⟩)
  · refine .inr (.inr ⟨⟨o1, o2⟩, ⟨?_, o3⟩, rg⟩)
    rcases L' with L' | ⟨-, -, h⟩
    exacts [L'.high D.symm, h]

/-! ## 4. The number of the state -/

/-- **The number of the state**: `4 + ρ` for each step of each grade, `ρ` the least move, and the numbers of the two leaders. -/
def weight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : ℝ :=
  (4 + δ / α) * ((∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f : ℕ) : ℝ) + pegNum r α c b H (PegUp r α c H t) (tgt r α c t l) + pegNum r α c b' H (PegUp r α c H t) (tgt r α c t l')

theorem lair_aim (L : Lair r α c b H (plc r α c t l) (tgt r α c t l)) (h : offs b (tgt r α c t l).1 ≤ 0) : Nook r α c b H (tgt r α c t l) := L.2.resolve_right fun k => absurd k.1 (not_lt.2 h)

theorem Pegged.weight_nonneg (S : Pegged r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') (K : Kept r α c b b' l l' t) : 0 ≤ weight r α c b b' l l' H t := by
  have h1 := (num_mem (U := PegUp r α c H t) D (lair_aim S.lead K.1)).1
  have h2 := (num_mem (U := PegUp r α c H t) D.symm (lair_aim S.lead' K.2)).1
  have h3 := mul_nonneg (show 0 ≤ 4 + δ / α by linarith [D.step_pos]) (Nat.cast_nonneg (α := ℝ) (∑ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H t f))
  unfold weight; linarith

theorem Pegged.weight_le (S : Pegged r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') (K : Kept r α c b b' l l' t) : weight r α c b b' l l' H t ≤ (4 + δ / α) * (4 * w.1.n) + 10 / 3 := by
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

/-- **One event and the target of one leader**: its number does not rise, and it falls by a least move if the leader has a bad look. -/
theorem num_next (L : Lair r α c b H (plc r α c t l) (tgt r α c t l)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (z' : offs b' (plc r α c t l').1 ≤ 0) (R : Sky r α c H i g t)
    (N' : Nook r α c b H (tgt r α c (t + 1) l)) :
    pegNum r α c b H (PegUp r α c H t) (tgt r α c (t + 1) l) ≤ pegNum r α c b H (PegUp r α c H t) (tgt r α c t l) ∧
      (r.Looks t l → ¬ Snd w.1.col (plc r α c t) l → pegNum r α c b H (PegUp r α c H t) (tgt r α c (t + 1) l) ≤ pegNum r α c b H (PegUp r α c H t) (tgt r α c t l) - δ / α) := by
  have D := O.duo
  have bad : r.Looks t l → ¬ Snd w.1.col (plc r α c t) l → pegNum r α c b H (PegUp r α c H t) (tgt r α c (t + 1) l) ≤ pegNum r α c b H (PegUp r α c H t) (tgt r α c t l) - δ / α := fun hl hS => by
    obtain ⟨⟨-, m⟩, h | h⟩ := (peg_lead_look L.1 O ht A z' R hl).2 hS
    · linarith [N'.1.1]
    · rw [(D.look hl).1]; exact num_bad D L.1 N' D.step_pos h m
  refine ⟨?_, bad⟩
  rcases D.one t l with ⟨-, -, -, -, e2⟩ | ⟨hl, -⟩
  · rw [e2]
  · by_cases hS : Snd w.1.col (plc r α c t) l
    · rw [(D.look hl).1]; exact ((peg_lead_look L.1 O ht A z' R hl).1 hS).num_le D L.1
    · linarith [bad hl hS, D.step_pos]

/-- **One event**: the number does not rise; it falls by at least a least move if a leader has a bad look or a grade changes. -/
theorem Pegged.weight_next (S : Pegged r α c b b' l l' i g H t) (S' : Pegged r α c b b' l l' i g H (t + 1)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Two r α c b i g)
    (K : Kept r α c b b' l l' t) (K' : Kept r α c b b' l l' (t + 1)) :
    weight r α c b b' l l' H (t + 1) ≤ weight r α c b b' l l' H t ∧
      ((∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ Snd w.1.col (plc r α c t) p) ∨ (∃ f, Fo r α c f ∧ gradeAt r α c H (t + 1) f ≠ gradeAt r α c H t f) →
        weight r α c b b' l l' H (t + 1) ≤ weight r α c b b' l l' H t - δ / α) := by
  have D := O.duo
  have ρ0 := D.step_pos
  have R := S.sky D A P
  have tm := S.team D
  have le : ∀ f ∈ Finset.univ.filter (Fo r α c), gradeAt r α c H (t + 1) f ≤ gradeAt r α c H t f := fun f hf => grade_next O ht A tm R (Finset.mem_filter.1 hf).2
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
  obtain ⟨a1, a2⟩ := num_next S.lead O ht A S.lead'.1.1.1 R (lair_aim S'.lead K'.1)
  obtain ⟨a3, a4⟩ := num_next S.lead' O.symm ht (apart_symm A) S.lead.1.1.1 R (lair_aim S'.lead' K'.2)
  unfold weight
  rw [Finset.sum_congr rfl fun f hf => eq f (Finset.mem_filter.1 hf).2, cg, cg]
  refine ⟨by linarith, fun h => ?_⟩
  rcases h with ⟨β, p, hp, hl, hS⟩ | h
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [a2 hl hS]
    · linarith [a4 hl hS]
  · exact absurd h ch

/-! ## 5. Good looks only, and no grade changes -/

/-- **A stretch of the state in which all looks of the leaders are good and no grade changes**; `b` and `b'` play the same part. -/
structure PegStill (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i g : Fin w.1.n) (H : ℝ) (s u : ℕ) : Prop where
  lead : ∀ t, s ≤ t → t ≤ u → Lair r α c b H (plc r α c t l) (tgt r α c t l) ∧ Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  aim : ∀ t, s ≤ t → t ≤ u → Kept r α c b b' l l' t
  sky : ∀ t, s ≤ t → t ≤ u → Sky r α c H i g t
  good : ∀ t, s ≤ t → t < u → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p
  same : ∀ t, s ≤ t → t ≤ u → ∀ f, Fo r α c f → gradeAt r α c H t f = gradeAt r α c H s f

theorem PegStill.symm (S : PegStill r α c b b' l l' i g H s u) : PegStill r α c b' b l' l i g H s u :=
  ⟨fun t h1 h2 => (S.lead t h1 h2).symm, fun t h1 h2 => (S.aim t h1 h2).symm, S.sky, S.good, S.same⟩

theorem PegStill.team (S : PegStill r α c b b' l l' i g H s u) (D : Duo r α c e b b' l l') (h1 : s ≤ t) (h2 : t ≤ u) : Team (plc r α c t) w.1.col e :=
  SevenLastMono.team_in D (S.lead t h1 h2).1.1.1.1 (S.lead t h1 h2).2.1.1.1

theorem PegStill.up (S : PegStill r α c b b' l l' i g H s u) (h1 : s ≤ t) (h2 : t ≤ u) (hf : Fo r α c f) : PegUp r α c H t f ↔ PegUp r α c H s f := by
  have := S.same t h1 h2 f hf
  unfold gradeAt at this
  unfold PegUp; rw [← grade_two (y := (tgt r α c t f).2), ← grade_two (y := (tgt r α c s f).2), this]

/-- After one epoch all grades are known to be at most `2`, so who is on its row is on it all the time. -/
theorem PegStill.down (S : PegStill r α c b b' l l' i g H s u) (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (A : Apart r α c l l') (E : r.EpochsBetween 1 s u) (h1 : s ≤ t) (h2 : t ≤ u) (hf : Fo r α c f) :
    OnRow r α c H t f ↔ OnRow r α c H s f := by
  have D := O.duo
  obtain ⟨u', E, hu⟩ := E
  have hu : u' ≤ u := hu
  obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E f
  have k := (look_grade O (by omega) A (S.team D v1 (by omega)) (S.sky v v1 (by omega)) hf L).2
  rw [S.same (v + 1) (by omega) (by omega) f hf] at k
  have e1 := S.same t h1 h2 f hf
  have k' := k
  rw [← e1] at k'
  unfold gradeAt at k k' e1
  unfold OnRow; rw [← grade_one k, ← grade_one k', e1]

/-- **Somebody of the half of `b` is under its row**: `l'` has no good view, so the stretch is not an epoch long. -/
theorem PegStill.sunk (S : PegStill r α c b b' l l' i g H s u) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (E : r.EpochsBetween 1 s u) (hf : Half r α c b f)
    (h : ∀ t, s ≤ t → t ≤ u → (plc r α c t f).2 < rowOf w.1.col H f) : False := by
  obtain ⟨u', E, hu⟩ := E
  have hu : u' ≤ u := hu
  obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E l'
  have v3 : v ≤ u := by omega
  have tm := S.team D v1 v3
  have R := S.sky v v1 v3
  have k := h v v1 v3
  obtain ⟨a, ha, -, X, hI | hF⟩ := S.good v v1 (by omega) b' l' (D.lead' v) L
  · have V := (SevenSeenService.serve_of tm (D.lead' v) hI).1
    obtain rfl := R.serve X V
    exact absurd k (not_lt.2 (peg_serve_ge D tm V hf.1))
  · obtain rfl := R.final b' l' a X (D.lead' v) hF
    obtain ⟨-, -, h | h⟩ := off_lead D A tm (D.lead' v) hF hf.1 k.ne
    · exact half_not D hf ⟨hf.1, by rw [← D.column v hf.1]; exact h.2⟩
    · exact absurd h.1 (not_lt.2 k.le)

/-- **Who is on its row rests there** after one epoch, if another follower of its half is on its row. -/
theorem PegStill.rested (S : PegStill r α c b b' l l' i g H s u) (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (A : Apart r α c l l') (E : r.EpochsBetween 1 τ m) (sτ : s ≤ τ) (hq : Half r α c b q) (hj : Half r α c b j) (jq : j ≠ q)
    (dq : ∀ t, s ≤ t → t ≤ u → OnRow r α c H t q) (dj : ∀ t, s ≤ t → t ≤ u → OnRow r α c H t j) : ∀ t, m ≤ t → t ≤ u → At r α c (rowOf w.1.col H q) t q := by
  have D := O.duo
  obtain ⟨m', E, hu⟩ := E
  have hu : m' ≤ m := hu
  obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E q
  have stay : ∀ t, s ≤ t → t ≤ u → r.Looks t q → (tgt r α c (t + 1) q).2 = (plc r α c t q).2 := fun t h1 h2 hl =>
    row_stays O (by omega) A (S.team D h1 h2) (S.lead t h1 h2).1.1 hq.1 hq.2 (dq t h1 h2) hj.1 hj.2 jq (dj t h1 h2) (S.sky t h1 h2).home hl
  have all : ∀ t, v + 1 ≤ t → t ≤ u → At r α c (rowOf w.1.col H q) t q := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun h => ⟨dq _ (by omega) h, (stay v (by omega) (by omega) L).trans (dq v (by omega) (by omega))⟩
    | succ t ht ih => exact fun h => rest_next D (ih (by omega)) (stay t (by omega) (by omega))
  exact fun t h1 h2 => all t (by omega) h2

/-- **Under `H` nobody is sent to `H`** after its first look. -/
theorem PegStill.cool (S : PegStill r α c b b' l l' i g H s u) (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (A : Apart r α c l l') (E : r.EpochsBetween 1 s m) (hq : Fo r α c q) :
    ∀ t, m ≤ t → t ≤ u → (plc r α c t q).2 < H → (tgt r α c t q).2 < H := by
  have D := O.duo
  obtain ⟨m', E, hu⟩ := E
  have hu : m' ≤ m := hu
  obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E q
  have look : ∀ t, s ≤ t → t ≤ u → r.Looks t q → (plc r α c (t + 1) q).2 < H → (tgt r α c (t + 1) q).2 < H := fun t h1 h2 hl h => by
    rw [(D.look hl).2.1] at h
    rcases half_or D hq with k | k
    · rcases ask O (by omega) A (S.team D h1 h2) (S.sky t h1 h2) k hl with h' | ⟨-, h', -⟩ | ⟨-, -, h', -⟩
      exacts [h'.le.trans_lt h, h'.trans_lt h, h'.2]
    · rcases ask O.symm (by omega) (apart_symm A) (S.team D h1 h2) (S.sky t h1 h2) k hl with h' | ⟨-, h', -⟩ | ⟨-, -, h', -⟩
      exacts [h'.le.trans_lt h, h'.trans_lt h, h'.2]
  have all : ∀ t, v + 1 ≤ t → t ≤ u → (plc r α c t q).2 < H → (tgt r α c t q).2 < H := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun h => look v v1 (by omega) L
    | succ t ht ih =>
      intro h
      rcases D.one t q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
      · intro k
        by_contra no
        rw [e2] at no
        have no := not_lt.1 no
        have h0 : H ≤ (plc r α c t q).2 := not_lt.1 fun a => absurd (ih (by omega) a) (not_lt.2 no)
        rw [e1] at k
        exact absurd k (not_lt.2 (mix_ge g0 g1 h0 no))
      · exact look t (by omega) (by omega) hl
  exact fun t h1 h2 => all t (by omega) h2

/-- Beside any two robots there is a third follower in the half of `b'`. -/
theorem third_ex (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (x y : Fin w.1.n) : ∃ k, Half r α c b' k ∧ k ≠ x ∧ k ≠ y := by
  obtain ⟨j₁, j₂, j₃, ⟨f1, f2, f3⟩, ⟨o1, o2, o3⟩, ⟨n1, n2, n3⟩, -⟩ := SevenLastHomeOutCalled.trio_ex D n8
  by_contra no
  push Not at no
  have a1 := no j₁ ⟨f1, o1⟩
  have a2 := no j₂ ⟨f2, o2⟩
  have a3 := no j₃ ⟨f3, o3⟩
  by_cases h1 : j₁ = x
  · have h2 := a2 fun h => n1 (h1.trans h.symm)
    have h3 := a3 fun h => n2 (h.trans h1.symm)
    exact n3 (h3.trans h2.symm)
  · have h1' := a1 h1
    by_cases h2 : j₂ = x
    · exact n2 ((a3 fun h => n3 (h.trans h2.symm)).trans h1'.symm)
    · exact n1 (h1'.trans (a2 h2).symm)

/-- **Only `q` is off its row, strictly between it and `H`**: within four epochs the start is over. First all others rest; then the leader of its half is at the signal point for `q`, and stays; then `q` looks, and is sent down, not under its row; then the other leader looks, and its good view is a service that the whole state fits. -/
theorem PegStill.one (S : PegStill r α c b b' l l' i g H s u) (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (sτ : s ≤ τ) (hq : Half r α c b q)
    (up : ∀ t, s ≤ t → t ≤ u → PegUp r α c H t q) (h : (plc r α c τ q).2 < H) (cool : ∀ t, τ ≤ t → t ≤ u → (plc r α c t q).2 < H → (tgt r α c t q).2 < H)
    (oth : ∀ t, s ≤ t → t ≤ u → ∀ f, Fo r α c f → f ≠ q → OnRow r α c H t f) (E : r.EpochsBetween 4 τ u) : False := by
  have D := O.duo
  obtain ⟨u₀, E₀, u₁, E₁, u₂, E₂, u₃, E₃, hu⟩ := E
  have hu : u₃ ≤ u := hu
  obtain ⟨v₁, v1, v2, L₁, -, -⟩ := SevenLooseCut.next_look D E₁ l
  obtain ⟨v₂, v3, v4, L₂, -, -⟩ := SevenLooseCut.next_look D E₂ q
  obtain ⟨v₃, v5, v6, L₃, -, -⟩ := SevenLooseCut.next_look D E₃ l'
  have τ0 : τ ≤ u₀ := E₀.1
  have rest : ∀ j, Fo r α c j → j ≠ q → ∀ t, u₀ ≤ t → t ≤ u → At r α c (rowOf w.1.col H j) t j := fun j hj jq => by
    have E1 : r.EpochsBetween 1 τ u₀ := ⟨u₀, E₀, le_refl u₀⟩
    rcases half_or D hj with k | k
    · obtain ⟨a, ha, a1, a2⟩ := third_ex D.symm n8 j q
      exact S.rested O uT A E1 sτ k ha a1 (fun t h1 h2 => oth t h1 h2 j hj jq) fun t h1 h2 => oth t h1 h2 a ha.1 a2
    · obtain ⟨a, ha, a1, a2⟩ := third_ex D n8 j q
      exact S.symm.rested O.symm uT (apart_symm A) E1 sτ k ha a1 (fun t h1 h2 => oth t h1 h2 j hj jq) fun t h1 h2 => oth t h1 h2 a ha.1 a2
  have mid : ∀ σ, τ ≤ σ → σ ≤ u → (plc r α c σ q).2 < H := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ => h
    | succ σ hσ ih =>
      intro h2
      have i2 := ih (by omega)
      have k := cool σ hσ (by omega) i2
      rcases D.one σ q with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show (plc r α c σ q).2 + γ * ((tgt r α c σ q).2 - (plc r α c σ q).2) < H
        rcases g0.eq_or_lt with rfl | g0
        · linarith
        · nlinarith [mul_lt_mul_of_pos_left k g0, mul_le_mul_of_nonneg_left i2.le (sub_nonneg.2 g1)]
      · rw [e1]; exact i2
  have turn : ∀ σ, τ ≤ σ → σ < u → r.Looks σ l → plc r α c σ l = point r α c b H q → tgt r α c (σ + 1) l = point r α c b H q := fun σ h1 h2 hl hp =>
    ((peg_lead_look (S.lead σ (by omega) h2.le).1.1 O (by omega) A (S.lead σ (by omega) h2.le).2.1.1.1 (S.sky σ (by omega) h2.le) hl).1 (S.good σ (by omega) h2 b l (D.lead σ) hl)).stay D
      (S.team D (by omega) h2.le) hq (up σ (by omega) h2.le) hp
  have point₁ : plc r α c v₁ l = point r α c b H q := by
    have a1 : s ≤ v₁ := by omega
    have a2 : v₁ ≤ u := by omega
    have tm := S.team D a1 a2
    have R := S.sky v₁ a1 a2
    have k1 : rowOf w.1.col H q < (plc r α c v₁ q).2 := up v₁ a1 a2
    have k2 := mid v₁ (by omega) a2
    obtain ⟨a, ha, -, X, hI | hF⟩ := S.good v₁ a1 (by omega) b l (D.lead v₁) L₁
    · have V := (SevenSeenService.serve_of tm (D.lead v₁) hI).1
      obtain rfl := R.serve X V
      rcases (half_read D tm V).2 q hq.1 hq.2 with k | k | ⟨-, k⟩
      · exact absurd k k2.ne
      · exact absurd k k1.ne'
      · rw [k]; exact pt_eq D hq.1 rfl
    · obtain rfl := R.final b l a X (D.lead v₁) hF
      obtain ⟨-, -, k | k⟩ := off_lead D A tm (D.lead v₁) hF hq.1 k1.ne'
      · exact absurd k.1 (not_lt.2 k1.le)
      · exact absurd (by rw [D.column v₁ hq.1]; exact hq.2) k.2
  have at₁ : ∀ σ, v₁ + 1 ≤ σ → σ ≤ u → plc r α c σ l = point r α c b H q ∧ tgt r α c σ l = point r α c b H q := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base =>
      intro h2
      exact ⟨by rw [(D.look L₁).2.1]; exact point₁, turn v₁ (by omega) (by omega) L₁ point₁⟩
    | succ σ hσ ih =>
      intro h2
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one σ l with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2, i1, i2, mix_self]; exact ⟨rfl, rfl⟩
      · exact ⟨by rw [e1]; exact i1, turn σ (by omega) (by omega) hl i1⟩
  obtain ⟨a, ha, aq, -⟩ := third_ex D.symm n8 q q
  have asks : ∀ σ, v₁ + 1 ≤ σ → σ < u → r.Looks σ q → rowOf w.1.col H q ≤ (tgt r α c (σ + 1) q).2 ∧ (tgt r α c (σ + 1) q).2 ≤ (plc r α c (σ + 1) q).2 := fun σ h1 h2 hl => by
    rw [(D.look hl).2.1]
    have a1 : s ≤ σ := by omega
    have k1 : rowOf w.1.col H q < (plc r α c σ q).2 := up σ a1 h2.le
    rcases ask O (by omega) A (S.team D a1 h2.le) (S.sky σ a1 h2.le) hq hl with k | ⟨-, k, k'⟩ | ⟨-, k, -⟩
    · exact ⟨by rw [k]; exact k1.le, k.le⟩
    · exact ⟨k' a ha aq (oth σ a1 h2.le a ha.1 aq) (S.lead σ a1 h2.le).1.1, k⟩
    · have k := k b l (D.lead σ)
      have p1 := (pt_facts (H := H) D hq.1 hq.2).1
      rw [← (at₁ σ h1 h2.le).1, k, offs_base D.b0] at p1
      exact absurd p1 (lt_irrefl _)
  have down : ∀ σ, v₂ + 1 ≤ σ → σ ≤ u → rowOf w.1.col H q ≤ (tgt r α c σ q).2 ∧ (tgt r α c σ q).2 ≤ (plc r α c σ q).2 := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun h2 => asks v₂ (by omega) (by omega) L₂
    | succ σ hσ ih =>
      intro h2
      obtain ⟨i0, i1⟩ := ih (by omega)
      rcases D.one σ q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2]; exact ⟨i0, mix_ge g0 g1 i1 le_rfl⟩
      · exact asks σ (by omega) (by omega) hl
  -- the look of the other leader
  have s3 : s ≤ v₃ := by omega
  have u3 : v₃ ≤ u := by omega
  have tm := S.team D s3 u3
  have R := S.sky v₃ s3 u3
  obtain ⟨a1, a2⟩ := at₁ v₃ (by omega) u3
  have m₁ : rowOf w.1.col H q < (plc r α c v₃ q).2 := up v₃ s3 u3
  have m₂ := mid v₃ (by omega) u3
  obtain ⟨d1, d2⟩ := down v₃ (by omega) u3
  obtain ⟨a, ha, -, X, hI | hF⟩ := S.good v₃ s3 (by omega) b' l' (D.lead' v₃) L₃
  · obtain ⟨V, W⟩ := SevenSeenService.serve_of tm (D.lead' v₃) hI
    obtain rfl := R.serve X V
    have ff := (D.inner v₃ hq.1).foll
    have oq : Own b (plc r α c v₃ q).1 := by rw [D.column v₃ hq.1]; exact hq.2
    obtain ⟨V', W'⟩ := obey V W (D.lead v₃) ff oq (fun _ _ hp => (SevenLooseHalt.ne_of tm ff hp).symm) (a1.trans (pt_eq D hq.1 rfl).symm) rfl m₂.le d1 d2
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
      obtain ⟨k1, k2⟩ := rest j fj jq v₃ (by omega) u3
      exact Prod.ext (aim_col D fj).symm (k1.trans k2.symm)
    rw [eq] at V' W'
    exact O.opn v₃ (by omega) (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay v₃).framed, fun β p hp => tm.lead_near hp, X, .inl ⟨V', W'⟩, SevenSeenService.serve_notLow tm V'⟩))
  · obtain rfl := R.final b' l' a X (D.lead' v₃) hF
    rcases final_place D tm (D.lead' v₃) (D.lead v₃) ha hF ((S.lead v₃ s3 u3).1.1.high D) with k | ⟨f, hf, -, k⟩ | k
    · rw [a1] at k; exact absurd k (pt_facts D hq.1 hq.2).2.1.ne
    · exact A.2 f hf (k (lead_ne D))
    · exact m₁.ne' (k q hq.1)

/-- **All followers on their rows**: a good view of a leader is a final view for `H`. -/
theorem rows_final (R : Sky r α c H i g t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (h : ∀ f, Fo r α c f → OnRow r α c H t f) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    SevenSeenService.SeesFinal r α c t p := by
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · obtain rfl := R.serve X (SevenSeenService.serve_of tm hp hI).1
    have right : ∀ v ∈ SevenSeenInside.seenBy w.1.col (plc r α c t) p a, Foll w.1.n v.1.1 → Right (palette w.1.col) X v := fun v hv hf => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      have hj : Foll w.1.n (plc r α c t j).1 := hf
      have jp : j ≠ p := SevenLooseHalt.ne_of tm hj hp
      show (plc r α c t j).2 = row X (rk (palette w.1.col) (if j = p then a else w.1.col j))
      rw [ite_eq_right jp]; exact h j (D.inner 0 (SevenLooseHalt.inner_of tm hj))
    refine ⟨a, ha, X, fun v hv hf => ?_, fun β hβ v hv hw => .inr (.inr (.inr ⟨right, .inl (hI.2.2 β hβ v hv hw)⟩))⟩
    have h0 : off (palette w.1.col) X v = 0 := sub_eq_zero.2 (right v hv hf)
    exact ⟨by rw [h0]; norm_num, fun h => absurd h0 h⟩
  · exact ⟨a, ha, X, hF⟩

/-- The epochs of `PegStill.ends`; `S` is `SevenStartEnds.size`. -/
def pegStillEpochs (S : ℕ) : ℕ := 1 + (25 + (4 + 43 * S))

/-- **`pegStillEpochs` epochs with good looks only, in which no grade changes**: impossible before the start is over. -/
theorem PegStill.ends (S : PegStill r α c b b' l l' i g H s u) (O : Opn r α c e b b' l l' T) (uT : u ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (E : r.EpochsBetween (pegStillEpochs (SevenStartEnds.size δ w.1)) s u) : False := by
  have D := O.duo
  have A' := apart_symm A
  unfold pegStillEpochs at E
  have E₁ := epochs_fewer (a' := 1) E (by omega)
  have dn : ∀ {t f}, s ≤ t → t ≤ u → Fo r α c f → (OnRow r α c H t f ↔ OnRow r α c H s f) := fun h1 h2 hf => S.down O uT A E₁ h1 h2 hf
  have su := epochs_le E
  -- nobody is under its row
  have ge : ∀ f, Fo r α c f → rowOf w.1.col H f ≤ (plc r α c s f).2 := fun f hf => by
    by_contra k
    have k := not_le.1 k
    have all : ∀ t, s ≤ t → t ≤ u → (plc r α c t f).2 < rowOf w.1.col H f := fun t h1 h2 =>
      lt_of_le_of_ne (not_lt.1 fun a => absurd ((S.up h1 h2 hf).1 a) (not_lt.2 k.le)) fun a => absurd ((dn h1 h2 hf).1 a) k.ne
    rcases half_or D hf with h | h
    exacts [S.sunk D A E₁ h all, S.symm.sunk D.symm A' E₁ h all]
  obtain ⟨m, E₂, E₃⟩ := epochs_add 1 E
  have sm := epochs_le E₂
  have mu := epochs_le E₃
  by_cases rows : ∀ f, Fo r α c f → OnRow r α c H s f
  · -- all are on their rows
    obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame (epochs_fewer E₃ (by omega))
      (fun q τ m1 m2 hL => SevenMixed.Duo.sees_iff.2 (.inr (by obtain ⟨hl, ⟨β, hp⟩, -⟩ := hL; exact S.good τ (by omega) m2 β q hp hl)))
      (fun τ m1 m2 β p hp => by
        obtain ⟨a1, a2⟩ := S.lead τ (by omega) m2
        obtain ⟨a3, a4⟩ := S.aim τ (by omega) m2
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨SevenLastHomeOld.not_out D.b0 a1.1.1.1, SevenLastHomeOld.not_out D.b0 a3⟩, ⟨SevenLastHomeOld.not_out D.b0' a2.1.1.1, SevenLastHomeOld.not_out D.b0' a4⟩])
      (fun τ m1 m2 β p hp hl => rows_final (S.sky τ (by omega) m2.le) D (S.team D (by omega) m2.le) (fun f hf => (dn (by omega) m2.le hf).2 (rows f hf)) hp (S.good τ (by omega) m2 β p hp hl))
    exact O.opn x (by omega) hO
  push Not at rows
  obtain ⟨f, hf, nf⟩ := rows
  have upf : PegUp r α c H s f := lt_of_le_of_ne (ge f hf) (Ne.symm nf)
  obtain ⟨v, E₄, E₅⟩ := epochs_add 25 E₃
  have mv := epochs_le E₄
  have vu := epochs_le E₅
  have late : ∀ {τ q}, m ≤ τ → τ ≤ v → Fo r α c q → PegUp r α c H τ q → (plc r α c τ q).2 < H → (∀ f, Fo r α c f → f ≠ q → OnRow r α c H τ f) → False := fun {τ q} h1 h2 hq h3 h4 h5 => by
    have up : ∀ t, s ≤ t → t ≤ u → PegUp r α c H t q := fun t a1 a2 => (S.up a1 a2 hq).2 ((S.up (by omega) (by omega) hq).1 h3)
    have oth : ∀ t, s ≤ t → t ≤ u → ∀ f, Fo r α c f → f ≠ q → OnRow r α c H t f := fun t a1 a2 f hf fq => (dn a1 a2 hf).2 ((dn (by omega) (by omega) hf).1 (h5 f hf fq))
    have cool := S.cool O uT A E₂ hq
    have E₆ := epochs_earlier h2 (epochs_fewer (a' := 4) E₅ (by omega))
    rcases half_or D hq with h | h
    · exact S.one O uT n8 A (by omega) h up h4 (fun t a1 a2 => cool t (by omega) a2) oth E₆
    · exact S.symm.one O.symm uT n8 A' (by omega) h up h4 (fun t a1 a2 => cool t (by omega) a2) oth E₆
  have nofin : ∀ τ, m ≤ τ → τ ≤ v → ∀ β p, Leads (plc r α c τ) β p → ¬ SevenSeenService.SeesFinal r α c τ p := by
    rintro τ h1 h2 β p hp ⟨a, ha, X, hF⟩
    have a1 : s ≤ τ := by omega
    have a2 : τ ≤ u := by omega
    have tm := S.team D a1 a2
    obtain rfl := (S.sky τ a1 a2).final β p a X hp hF
    have k1 : rowOf w.1.col X f < (plc r α c τ f).2 := (S.up a1 a2 hf).2 upf
    refine late h1 h2 hf k1 ?_ fun j hj jf => by_contra fun k => jf (off_one D A tm hp hF hj k hf k1.ne')
    linarith [(abs_le.1 (near_final D hp hF hf)).2, rowOf_le w.1.col X f]
  have B : SevenSeenService.Busy r α c e b b' l l' m v := by
    refine ⟨D, by omega, fun t h1 h2 β p hp => ?_, fun t h1 h2 => ⟨O.no_wait (by omega), (S.sky t (by omega) (by omega)).home⟩, fun t h1 h2 β p hp hl => ?_, fun t h1 h2 q => ?_⟩
    · obtain ⟨k1, k2⟩ := S.lead t (by omega) (by omega)
      obtain ⟨m1, m2⟩ := S.aim t (by omega) (by omega)
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have o := SevenLastHomeOld.not_out D.b0 k1.1.1.1
        exact ⟨⟨SevenSeenOver.inside_abs D.b0 hp.2 o, aim_near D m1⟩, o⟩
      · have o := SevenLastHomeOld.not_out D.b0' k2.1.1.1
        exact ⟨⟨SevenSeenOver.inside_abs D.b0' hp.2 o, aim_near D.symm m2⟩, o⟩
    · have no := nofin t h1 h2.le β p hp
      obtain ⟨a, ha, -, X, hI | hF⟩ := S.good t (by omega) (by omega) β p hp hl
      · exact ⟨⟨a, X, hI⟩, no⟩
      · exact absurd ⟨a, ha, X, hF⟩ no
    · rintro ⟨fq, ⟨hl, ne⟩, home⟩
      have a1 : s ≤ t := by omega
      have a2 : t ≤ u := by omega
      have tm := S.team D a1 a2
      have hq : Fo r α c q := D.inner 0 (SevenLooseHalt.inner_of tm fq)
      have move : (tgt r α c (t + 1) q).2 ≠ (plc r α c t q).2 := fun k => ne (Prod.ext (by rw [aim_col D hq, (D.look hl).2.1]) k)
      have off : ∀ {b l}, b ≠ 0 → Leads (plc r α c t) b l → ¬ offs b (plc r α c t l).1 < 0 := fun {b l} b0 hp k => by
        rw [home b l hp, offs_base b0] at k; exact lt_irrefl _ k
      have last : (∀ f, Fo r α c f → f ≠ q → OnRow r α c H t f) → (plc r α c t q).2 < H → (plc r α c t q).2 ≠ rowOf w.1.col H q → False := fun h3 h4 h5 => by
        refine late h1 h2.le hq (by_contra fun k => ?_) h4 h3
        have k1 : ¬ PegUp r α c H s q := fun h => k ((S.up a1 a2 hq).2 h)
        exact h5 ((dn a1 a2 hq).2 (le_antisymm (not_lt.1 k1) (ge q hq)))
      rcases half_or D hq with h | h
      · rcases ask O (by omega) A tm (S.sky t a1 a2) h hl with k | ⟨k, -⟩ | ⟨k, -, k', k''⟩
        · exact move k
        · exact off D.b0 (D.lead t) k
        · exact last k k'.1 (by rcases k'' with k | k; exacts [k.1.ne, k.1.ne'])
      · rcases ask O.symm (by omega) A' tm (S.sky t a1 a2) h hl with k | ⟨k, -⟩ | ⟨k, -, k', k''⟩
        · exact move k
        · exact off D.b0' (D.lead' t) k
        · exact last k k'.1 (by rcases k'' with k | k; exacts [k.1.ne, k.1.ne'])
  obtain ⟨t, h1, h2⟩ := B.clean le_rfl E₄
  exact O.opn t (by omega) (.inl h2)

/-! ## 6. The state ends in time -/

/-- The state lasts as long as `goneEpochs` are left. -/
theorem Pegged.lasts (S : Pegged r α c b b' l l' i g H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Two r α c b i g) (hE : r.EpochsBetween (goneEpochs J N) u T) :
    ∀ t, s ≤ t → t ≤ u → Pegged r α c b b' l l' i g H t := by
  have uT := epochs_le hE
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih =>
    intro hu
    rcases (ih (by omega)).next O (by omega) A P with h | G | G
    · exact h
    · exact (gone_ends O hB hN hJ P.foll.2 G (epochs_earlier hu hE)).elim
    · exact (gone_ends O.symm hB.symm hN hJ P.foll.2 G (epochs_earlier hu hE)).elim

/-- **No leader is sent outside** while `1 + goneEpochs` epochs are left. -/
theorem Pegged.kept (S : Pegged r α c b b' l l' i g H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Two r α c b i g) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : Kept r α c b b' l l' s := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have all := S.lasts O hB hN hJ A P hE
  constructor
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l
    rw [← v3]; exact (all v v1 (by omega)).lead.1.1.1
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
    rw [← v3]; exact (all v v1 (by omega)).lead'.1.1.1

/-- The epochs of `pegged_ends`; `S` is `SevenStartEnds.size`, `ρ` the least move, `n` the number of robots. -/
def peggedEpochs (J N S n : ℕ) (ρ : ℝ) : ℕ := ⌈((4 + ρ) * (4 * n) + 10 / 3) / ρ⌉₊ * pegStillEpochs S + (pegStillEpochs S + (1 + goneEpochs J N))

/-- **`pegStillEpochs` epochs**: the number has fallen by a least move. -/
theorem Pegged.chunk (S : Pegged r α c b b' l l' i g H s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Two r α c b i g) (E : r.EpochsBetween (pegStillEpochs (SevenStartEnds.size δ w.1)) s u) (hE : r.EpochsBetween (1 + goneEpochs J N) u T) :
    ∃ v ≤ u, Pegged r α c b b' l l' i g H v ∧ Kept r α c b b' l l' v ∧ weight r α c b b' l l' H v ≤ weight r α c b b' l l' H s - δ / α := by
  have D := O.duo
  have uT := epochs_le hE
  have all := S.lasts O hB hN hJ A P (epochs_fewer hE (by omega))
  have kept : ∀ t, s ≤ t → t ≤ u → Kept r α c b b' l l' t := fun t h1 h2 => (all t h1 h2).kept O hB hN hJ A P (epochs_earlier h2 hE)
  have fall : ∀ t, s ≤ t → t ≤ u → weight r α c b b' l l' H t ≤ weight r α c b b' l l' H s := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih => exact fun h2 => ((all t ht (by omega)).weight_next (all (t + 1) (by omega) h2) O (by omega) A P (kept t ht (by omega)) (kept (t + 1) (by omega) h2)).1.trans (ih (by omega))
  by_cases ev : ∃ t, s ≤ t ∧ t < u ∧ ((∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ Snd w.1.col (plc r α c t) p) ∨ ∃ f, Fo r α c f ∧ gradeAt r α c H (t + 1) f ≠ gradeAt r α c H t f)
  · obtain ⟨t, h1, h2, h⟩ := ev
    refine ⟨t + 1, h2, all (t + 1) (by omega) h2, kept (t + 1) (by omega) h2, ?_⟩
    linarith [((all t h1 h2.le).weight_next (all (t + 1) (by omega) h2) O (by omega) A P (kept t h1 h2.le) (kept (t + 1) (by omega) h2)).2 h, fall t h1 h2.le]
  exfalso
  refine PegStill.ends (i := i) (g := g) (H := H) ⟨fun t h1 h2 => ⟨(all t h1 h2).lead, (all t h1 h2).lead'⟩, kept, fun t h1 h2 => (all t h1 h2).sky D A P,
    fun t h1 h2 β p hp hl => by_contra fun h => ev ⟨t, h1, h2, .inl ⟨β, p, hp, hl, h⟩⟩, ?_⟩ O uT n8 A E
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ _ _ => rfl
  | succ t ht ih =>
    intro h2 j hj
    exact (by_contra fun h => ev ⟨t, ht, h2, .inr ⟨j, hj, h⟩⟩ : gradeAt r α c H (t + 1) j = gradeAt r α c H t j).trans (ih (by omega) j hj)

/-- **`Pegged` ends in time**, leaders `Apart`, even `n ≥ 8`: two different followers of one half rest on their rows, of any colours; both leaders are in their nooks, or are sent straight outside; and all other followers have any places and any targets. -/
theorem pegged_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Two r α c b i g) (S : Pegged r α c b b' l l' i g H s)
    (hE : r.EpochsBetween (peggedEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : False := by
  have D := O.duo
  have ρ0 := D.step_pos
  have count : ∀ (m s : ℕ), Pegged r α c b b' l l' i g H s → weight r α c b b' l l' H s ≤ m * (δ / α) →
      r.EpochsBetween (m * pegStillEpochs (SevenStartEnds.size δ w.1) + (pegStillEpochs (SevenStartEnds.size δ w.1) + (1 + goneEpochs J N))) s T → False := by
    intro m
    induction m with
    | zero =>
      intro s S h E
      obtain ⟨u, E1, E2⟩ := epochs_add _ (epochs_fewer (a' := pegStillEpochs (SevenStartEnds.size δ w.1) + (1 + goneEpochs J N)) E (by omega))
      obtain ⟨v, -, S', K, h2⟩ := S.chunk n8 O hB hN hJ A P E1 E2
      have := S'.weight_nonneg D K
      push_cast at h; linarith
    | succ m ih =>
      intro s S h E
      obtain ⟨u, E1, E2⟩ := epochs_add (pegStillEpochs (SevenStartEnds.size δ w.1)) (b := m * pegStillEpochs (SevenStartEnds.size δ w.1) + (pegStillEpochs (SevenStartEnds.size δ w.1) + (1 + goneEpochs J N)))
        (by convert E using 1; ring)
      obtain ⟨v, vu, S', -, h2⟩ := S.chunk n8 O hB hN hJ A P E1 (epochs_fewer E2 (by omega))
      push_cast at h
      exact ih v S' (by linarith) (epochs_earlier vu E2)
  unfold peggedEpochs at hE
  refine count _ s S ((S.weight_le D (S.kept O hB hN hJ A P (epochs_fewer hE (by omega)))).trans ?_) hE
  exact (div_le_iff₀ ρ0).1 (Nat.le_ceil (((4 + δ / α) * (4 * w.1.n) + 10 / 3) / (δ / α)))

/-! ## 7. The condition on one state -/

/-- **Both leaders at rest at their ends, two followers at rest on their rows**: `Pegged`, whatever the other followers do. -/
theorem ends_pegged (D : Duo r α c e b b' l l') (ends : (plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) ∧ plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H))
    (rest : At r α c (rowOf w.1.col H i) t i ∧ At r α c (rowOf w.1.col H g) t g) : Pegged r α c b b' l l' i g H t := by
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := ends
  exact ⟨rest, by rw [e1, e2]; exact ⟨nook_end D, .inl (nook_end D)⟩, by rw [e3, e4]; exact ⟨nook_end D.symm, .inl (nook_end D.symm)⟩⟩

/-- **A `Woven` state is `Pegged`.** -/
theorem woven_pegged (S : Woven r α c b b' l l' i g H t) (P : Two r α c b i g) : Pegged r α c b b' l l' i g H t :=
  ⟨⟨⟨S.low.1, (S.side.foll i ⟨P.foll.1, P.own.1⟩).2.2.1 S.low.1⟩, S.low.2, (S.side.foll g ⟨P.foll.2, P.own.2⟩).2.2.1 S.low.2⟩, S.side.lead, S.side'.lead⟩

/-- **Not `Woven`**, for any followers and height and either order of the leaders: both leaders are at the height `H`, and some follower has a target under its own row or more than `1/3` above `H`. So `Pegged` takes out states that `Woven` leaves. -/
theorem not_woven (D : Duo r α c e b b' l l') (hl : (plc r α c t l).2 = H ∧ (plc r α c t l').2 = H) (hj : Fo r α c j) (h : (tgt r α c t j).2 < rowOf w.1.col H j ∨ H + 1 / 3 < (tgt r α c t j).2) (i g : Fin w.1.n) (y : ℝ) :
    ¬ Woven r α c b b' l l' i g y t ∧ ¬ Woven r α c b' b l' l i g y t := by
  have key : ∀ {b b' l l'}, Duo r α c e b b' l l' → (plc r α c t l).2 = H → Side r α c b l y t → Half r α c b j → False := fun {b b' l l'} D hl S hj => by
    have k1 := S.lead.1.high D
    have k2 := S.lead.1.1.2
    obtain ⟨-, ⟨k3, k4⟩, -⟩ := S.foll j hj
    have k5 := rowOf_sub (w := w) H y j
    rcases h with h | h <;> linarith
  rcases half_or D hj with k | k
  · exact ⟨fun S => key D hl.1 S.side k, fun S => key D hl.1 S.side' k⟩
  · exact ⟨fun S => key D.symm hl.2 S.side' k, fun S => key D.symm hl.2 S.side k⟩

/-! ## 8. The residual -/

/-- **`Weft` without the `Pegged` states**, for either order of the leaders, any height and any two followers of one half: a condition on the state at `t`. -/
structure Selvage (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  weft : Weft r α c b b' l l' H t T
  clear : Apart r α c l l' → ∀ y i g, (Two r α c b i g → ¬ Pegged r α c b b' l l' i g y t) ∧ (Two r α c b' i g → ¬ Pegged r α c b' b l' l i g y t)

/-- **From `Weft`**: over in time, or `Selvage` at the same time. -/
theorem weft_selvage (n8 : 8 ≤ w.1.n) (h : Weft r α c b b' l l' H t σ) (σT : σ ≤ T) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (peggedEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) t T) : Selvage r α c b b' l l' H t T :=
  ⟨⟨⟨⟨⟨pulp_later h.weave.splice.cord.pulp σT, h.weave.splice.cord.free⟩, h.weave.splice.free⟩, h.weave.clear⟩, h.clear⟩, fun A _ _ _ =>
    ⟨fun P S => pegged_ends n8 O hB hN hJ A P S hE, fun P S => pegged_ends n8 O.symm hB.symm hN hJ (apart_symm A) P S hE⟩⟩

/-- **What a `Selvage` is**, the leaders `Apart`, `l'` with a service from its end, `l` at rest at its end: in neither half do two followers rest on their rows. The old targets are no longer a reason. -/
theorem Selvage.why (h : Selvage r α c b b' l l' H t T) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Serves r α c b' l' H t) (hz : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (P : Two r α c b i g ∨ Two r α c b' i g) :
    ¬ (At r α c (rowOf w.1.col H i) t i ∧ At r α c (rowOf w.1.col H g) t g) := fun rest => by
  obtain ⟨⟨hl, -⟩, e3, -⟩ := R
  have e4 := (D.look hl).1.trans e3
  rcases P with P | P
  · exact (h.clear A H i g).1 P (ends_pegged D ⟨hz, e3, e4⟩ rest)
  · exact (h.clear A H i g).2 P (ends_pegged D.symm ⟨⟨e3, e4⟩, hz⟩ rest)

/-- **The same beside a pair `f`, `g`, `l` not inside**: no follower of the half of `l` but `g` rests on its row, and no two of the half of `l'` do. -/
theorem Selvage.why_pair (h : Selvage r α c b b' l l' H t T) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1) :
    (∀ j, Half r α c b j → j ≠ g → ¬ At r α c (rowOf w.1.col H j) t j) ∧ ∀ j k, Two r α c b' j k → ¬ (At r α c (rowOf w.1.col H j) t j ∧ At r α c (rowOf w.1.col H k) t k) := by
  obtain ⟨hz, R, -⟩ := h.weft.weave.splice.cord.pulp.pith.core.pending O ht P h0 z0
  exact ⟨fun j hj jg a => h.why O.duo A R hz (.inl ⟨⟨hj.1, P.foll.2⟩, ⟨hj.2, P.own.2⟩, jg⟩) ⟨a, P.rest.2⟩, fun j k Q => h.why O.duo A R hz (.inr Q)⟩

/-- `WeftLeft` with `Selvage` in place of `Weft`. -/
def SelvageLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Selvage r α c b b' l l' H τ T)

theorem SelvageLeft.left (h : SelvageLeft r α c b b' l l' H s T) : WeftLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Selvage.weft⟩

theorem selvageLeft_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : WeftLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (peggedEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : SelvageLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (weft_selvage n8 h3 σT O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutWeft` with `Selvage` in place of `Weft`.** -/
structure OutSelvage (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ SelvageLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutSelvage` is contained in `OutWeft`.** -/
theorem OutSelvage.outWeft (h : OutSelvage r α c b b' l l' X t T) : OutWeft r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outSelvage_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutWeft r α c b b' l l' X t σ) (hE : r.EpochsBetween (peggedEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : OutSelvage r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, selvageLeft_of n8 O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutSelvage`, or `InLess` as it is. -/
def HomeSelvage (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutSelvage r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeSelvage` is contained in `HomeWeft`.** -/
theorem HomeSelvage.homeWeft (h : HomeSelvage r α c b b' l l' t T) : HomeWeft r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutSelvage.outWeft id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeSelvage` for one of the leaders. Up to `T₆` as in `over_or_homeWeft`, then `peggedEpochs` epochs. -/
theorem over_or_homeSelvage {T₁ T₂ T₃ T₄ T₅ T₆ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T₁)
    (hE₂ : r.EpochsBetween (1 + goneEpochs J N) T₁ T₂) (hE₃ : r.EpochsBetween (3 + goneEpochs J N) T₂ T₃) (hE₄ : r.EpochsBetween (4 + goneEpochs J N) T₃ T₄)
    (hE₅ : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) T₄ T₅) (hE₆ : r.EpochsBetween (wovenEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₅ T₆)
    (hE₇ : r.EpochsBetween (peggedEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₆ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeSelvage r α c b b' l l' t T ∨ HomeSelvage r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeWeft D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₃ hE₄ hE₅ hE₆ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₇), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outSelvage_of n8 O hB hN hJ h hE₇) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outSelvage_of n8 O.symm hB.symm hN hJ h hE₇) id⟩)

end SevenLastHomeOutPithWeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
