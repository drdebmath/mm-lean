module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsHue

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `CutsHue` is cut to `CutsHueTwo`

Hub task 8064, after 8051 (`SevenLastHomeOutCutsHue.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says
that the paper is right or wrong, and no survey row is booked.  **Partial result**: items (1) and (2) of the task are cut, not closed; items (3) and (4) are open.  `CutsHueTwo` is not shown to end, nor shown to be impossible, also with exactly two colours.

## Results

In 1 to 4, `l'` is exactly at its end `(b', H)`, and its old target is outside, level with `H`, by `o > 0`.  A follower is *shielded* from `l` if another follower with the colour of `l` is nearer to its base (`CutsRestShield`).  No follower of the half of `l'` has the colour of `l'` (field
`hue` of `CutsBare`).  The *line* is the height `H - min(2/5, o)/4` of the homecoming that `l'` can read at its target; in the residual `o ≤ 2/5`, so it is `H - o/4`.

1. **`cutsHueTwo_row_ends`** (item (2)): two followers `f`, `g` of the half of `l'` are shielded from `l`; the rank of `f` is **below** and the rank of `g` **above** the one of `l'`; one of them is on its row, and the other on `H` or on its row: over in time.  The hypothesis of the theorem is the relation `CutsHueTwoRow` of their places and targets, with `l` not going in (`Outward`); that it holds in the states named here is shown inside the proof of `cutsHueTwo_of`.  The file before had only two
   ranks on one side.
2. **`cutsHueTwo_line_ends`**: two followers `f`, `g` of the half of `l'` are shielded from `l`; the rank of `g` is above the one of `l'`, `g` is not above `H` and does not go up; `f` has not the colour of `l'`, is not above `H`, and is above the line, with its place and its target: over in time.  Nothing is asked of the target of `g`; the file
   before asked that it is above the line too.
3. **`CutsHueTwo`**, a condition on one state (and the fixed columns and colours): `CutsHue` (a field, so the containment holds by definition), and `sink`: **each** follower of the half of `l'` that is shielded from `l`, beside another such follower, is on `H`, and its target is on the line or
   lower.  `cutsHueTwo_of`: `CutsHue` is over in time, or it is `CutsHueTwo` at the same time.
4. **Who sinks**: with exactly two colours all followers of the half of `l'` that are shielded from `l` (`CutsHueTwo.all_sink`); with any colours all followers of the half of `l'`, if a follower of the half of `l` has the colour of `l` (`CutsHueTwo.half_sinks`).
5. **`cutsHueTwo_rising`, `cutsHueTwo_rising_two`**: from `Rising`, over in time, or a `Reunion` or `CutsHueTwo`; with exactly two colours only `CutsHueTwo`.
6. **The residual** (`cutsHueTwo_over_or_home`): `cutsHue_over_or_home` with `CutsHueTwo` in place of `CutsHue`.  It is contained in the old one (`CutsHueTwoHome.older`).

**What is smaller.**  In `CutsHue` a follower of the half of `l'` could be on its row beside one with a rank on the other side of the rank of `l'`; and one of two followers could go to a target between the line and `H`, also with two colours.  Both are taken out now.  The states taken out are over in
time.  In an open run no state is over, so these are not states that are over already.  No run that reaches one of them is given, and it is not shown that one exists.

## Why

* **Two followers that read each other.**  While `l'` is at its end its half gets no call.  In a final view `f` reads the height `g + p`, where `p` is the rank of `g` less the one of `l'`, and `g` reads `f + q` in the same way.  A look changes the height of `f` only if `f - g` is within `1/4` of
  `p`; the new target is then at most `1/4` below `g + p`, and not above both `f` and `g + p` (`cutsHueTwo_look`).  So `f` looks to effect only if `f - g` is near `p`, and `g` only if it is near `-q`.
* **On the row** (`CutsHueTwoRow`), `q ≤ -1` and `1 ≤ p`.  If `p + q ≤ 0`, the bounds `f ≤ H` and `g ≤ H - p` last.  If `p + q ≥ 1`, the two bands are `1/2` or more apart: after `f` has read `g` once, `g` can go up once more at most, and then neither can lift the other.  At all times one of the two is `1`
  or more below `H`, so `l'` goes out when it has left (`CutsWayOut`).
* **Above the line** (`CutsHueTwoHigh`, `CutsHueTwoSunk`).  As long as `f` has not read `g`, it stays above the line, and `l'` reads no homecoming at its target.  When `f` reads `g`, then `g` is at `H + 1/4 - p` or lower, so `3/4` or more below `H`, and stays there.  If it is more than `3/4` below `H`, `l'` goes
  out; if it is exactly there, `f` is higher, and the two stay apart (`CutsDownSplit`), since no follower gets a new target while `l'` is outside.
* **`l` does not go in**: a look that changes a height has both leaders on their base columns, and no homecoming.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where it is named.  *Eight* is `n8 : 8 ≤ n`.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* is `hE`, the number of epochs that is named in the last column.  *End* is `pl` (`l'` is at `(b', H)`).  *Out* is `P0` (the target of `l'` is outside, at the height
`H`).  *Off* is `p`, `o` (`l'` is at `(b', H)`, and its target is outside).  *Pair* is `hf`, `hg`, `h1`, `h2`, `fg` (`f`, `g` are two followers of the half of `l'`, both shielded from `l`).  *Left* is `h`, `m` (`l'` is outside at the height `H`, with the target `P`).
All rows are of our own revision of the program of pp. 186-189.

| Lean | hypotheses | status |
|---|---|---|
| **`cutsHueTwo_over_or_home`** | Duo, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs | PROVED: over in time, or `CutsHueTwoHome` for one of the two leaders; `cutsHueTwoHomeEpochs` |
| `CutsHueTwoHome.older`, `CutsHueTwoBack.older`, `CutsHueTwoLeaves.older` | `h`, the new residual | PROVED: contained in `CutsHueHome`, `CutsHueBack`, `CutsHueLeaves` |
| `cutsHueTwoBack_of`, `cutsHueTwoLeaves_of` | `h : CutsHueBack` (`CutsHueLeaves`) up to `T₁`, Open (no `ht`), Eight, Low, Epochs from `T₁` | PROVED: `CutsHueTwoBack` (`CutsHueTwoLeaves`); `1 + (1 + goneEpochs)` |
| **`cutsHueTwo_rising_two`** | Open (no `ht`), Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, Epochs | PROVED: `CutsHueTwo` at some `u`; `cutsHueTwoRisingEpochs` |
| **`cutsHueTwo_rising`** | Open (no `ht`), Eight, Low, `h : Rising` at `s`, Epochs | PROVED: `Reunion` or `CutsHueTwo` at some `u`; `cutsHueTwoRisingEpochs` |
| **`CutsHueTwo.half_sinks`** | `h : CutsHueTwo` at `t`, Duo, Eight, Off, `hj`, `cj` (a follower `j` of the half of `l` has the colour of `l`), `hf` (`f` is in the half of `l'`) | PROVED, one state |
| **`CutsHueTwo.all_sink`** | `h : CutsHueTwo` at `t`, Duo, Eight, `h2` (exactly two colours), Off, `hf`, `h1` (`f` is in the half of `l'` and shielded from `l`) | PROVED, one state |
| **`cutsHueTwo_of`** | `h : CutsHue` at `t`, Open (no `ht`), Eight, Low, Epochs | PROVED: `CutsHueTwo` at `t`; `1 + (1 + goneEpochs)` |
| **`cutsHueTwo_line_ends`** | Open (no `ht`), End at `s`, Out, Pair, `cf` (`f` has not the colour of `l'`), `rg` (the rank of `g` is above the one of `l'`), `fH` (`f` is not above `H`, and above the line, with its target), `gH` (`g` is not above `H`, and its target not above it), Low, Epochs | PROVED: contradiction, so over in time; `1 + (1 + goneEpochs)` |
| **`cutsHueTwo_row_ends`** | Open (no `ht`), End at `s`, Out, Pair, `rf`, `rg` (the rank of `f` is below and the rank of `g` above the one of `l'`), `S : CutsHueTwoRow` at `s`, `out : Outward` (`l` does not go in), Low, Epochs | PROVED: contradiction, so over in time; `1 + (1 + goneEpochs)` |
| `cutsHueTwo_no_home` | Duo, End, `hf`, `h` (a follower of the half of `l'` is not on `H`) | PROVED, one state |
| **`cutsHueTwo_wait_ends`** | Open (no `ht`), End at `s`, `m` (`P` is the target of `l'`), Out for `P`, `S0`, `next`, `leave` (a state `S` holds at `s`, lasts while `l'` is at its end, and gives `CutsHueTwoGone` when `l'` has left), Low, Epochs | PROVED: contradiction, so over in time; `1 + (1 + goneEpochs)` |
| `CutsHueTwoGone.ends` | `S : CutsHueTwoGone` at `s`, Open (no `ht`), Out for `P`, Left at `s`, Low, Epochs | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `cutsHueTwo_line_out` | Open (no `ht`), `hf` (a follower), Out for `P`, Left at `s`, `fH` (`f` is above the line with its target), Low, Epochs | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `cutsHueTwo_out` | Open, `hg` (a follower), Out for `P`, Left at `t`, `low` (`g` is more than `3/4` below `H` with its target), `out : Outward` | PROVED: `CutsWayOut` |
| **`cutsHueTwo_step`** | Open, End, Pair, `cf`, `cg` (neither has the colour of `l'`), `mF`, `mG`, `lF`, `lG` (a relation `Lv` of four heights lasts when one of the two moves or looks), `h` (`Lv` holds at `t`) | PROVED, one event |
| **`cutsHueTwo_look`** | Open, End, `hi`, `h1`, `hj`, `h2`, `ji` (`i`, `j` are two followers of the half of `l'`, shielded from `l`), `cj` (`j` has not the colour of `l'`), `hl` (`i` looks) | PROVED, one look |
| `cutsHueTwo_sum` | none | PROVED: the sum of the two differences of ranks is at most `0`, or at least `1` |
| `CutsHueTwoRow.moveF`, `.moveG`, `CutsHueTwoHigh.moveF`, `.moveG`, `CutsHueTwoSunk.moveF`, `.moveG` | `hm` (the new place is on the way), `h` (the relation) | PROVED: numbers |
| `CutsHueTwoRow.lookF`; `.lookG` | `hp : 1 ≤ p`, `hs` (`p + q ≤ 0` or `1 ≤ p + q`), `u` (the target of `g` is at most `1/2` above it), `hx` (what the look gives), `h`; `hq : q ≤ -1`, `u` (the same for `f`), `hx`, `h` | PROVED: numbers |
| `CutsHueTwoHigh.lookF`; `.lookG` | `hp`, `hs`, `hv` (the lower bound for `f` is less than `1/2` below `H`), `hx`, `h`; `hq` (`q ≤ -1` or `1 ≤ q`), `hv`, `hx`, `h` | PROVED: numbers; after `lookF` it is `CutsHueTwoHigh` or `CutsHueTwoSunk` |
| `CutsHueTwoSunk.lookF`, `.lookG` | `hp`, `hx`, `h` | PROVED: numbers |
| `CutsHueTwoSunk.apart`; `CutsHueTwoRow.low` | `hp`, `h`; `h` | PROVED: numbers |
| `cutsHueTwo_mid` | `b0`, `b1` (the part of the way is between `0` and `1`) | PROVED: numbers |
| `CutsHueTwoLook`, `CutsHueTwoMid`, `CutsHueTwoRow`, `CutsHueTwoHigh`, `CutsHueTwoSunk`, `CutsHueTwoGone`, `CutsHueTwo`, `CutsHueTwoLeaves`, `CutsHueTwoBack`, `CutsHueTwoHome`, `cutsHueTwoRisingEpochs`, `cutsHueTwoHomeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  `cutsHueTwo_look` follows `cutsHue_look` and gives a lower bound too; `cutsHueTwo_line_out` follows `CutsHueWait.next` and `cutsHue_line_ends` for the time after `l'` has left; `cutsHueTwo_wait_ends` follows `cutsBare_wait_ends`, which fixes the followers before the run; section 6
follows section 6 of `SevenLastHomeOutCutsHue.lean` with the new state.  The files before this one are accepted and were not changed.

**Not covered here.**

* **`CutsHueTwo`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  In `CutsHueTwo` there are left:
  - `l'` at its end with an old target `o` outside, `0 < o ≤ 2/5`, an old target of a follower that does not fit, and no follower of the half of `l'` with the colour of `l'` (the rest of items (1) and (2)).  All followers of the half of `l'` that are shielded from `l`, if there are two or more, are then under
    way from `H` to `H - o/4` or lower.  What blocks: all followers may pass the height `H - o/4` at the moment when `l'` looks at its target, and `l'` then reads a homecoming to this height;
  - the same with three or more colours, if fewer than two followers of the half of `l'` are shielded from `l`: nothing new is proved then.  This needs that no follower of the half of `l` has the colour of `l`;
  - `l'` at its end with an old target inside, or straight down, while its half does not hold `H` (item (4));
  - `l'` at rest at its end, and an old target of a follower that does not fit;
  - `l'` strictly inside, with any target at most `2/5` outside, or not outside.

  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H` (`Sunk`); it is closed only together with the cases of 1 and 2.
* **A run that reaches `CutsBare`, `CutsHue` or `CutsHueTwo`** (item (3)), or a proof that none does: neither is given.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task.
* **`Inside`**: taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `CutsHueTwoBack` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `CutsHueTwoHome` is stated for one only.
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

namespace SevenLastHomeOutCutsHueTwo

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutArrived (Rising Inside)
open SevenLastHomeOutHalf (Reunion)
open SevenLastHomeOutCutsEnd (Outward course_level row_under)
open SevenLastHomeOutCutsRest
open SevenLastHomeOutCutsWay
open SevenLastHomeOutCutsDown
open SevenLastHomeOutCutsBare
open SevenLastHomeOutCutsHue

/-! ## 1. Numbers: two followers with the place `y`, `z` and the target `a`, `d` -/

section level

variable {H p q y a z d x v : ℝ} {o : Prop}

/-- **What one look gives**: the robot at `y` keeps its height; or it is within `1/4` of the height `z + p` that it reads, its new target `x` is at most `1/4` below this height, and not above both this height and `y`; and `o` holds. -/
def CutsHueTwoLook (p : ℝ) (o : Prop) (y z x : ℝ) : Prop := x = y ∨ ((|y - (z + p)| ≤ 1 / 4 ∧ z + p - 1 / 4 ≤ x ∧ (x ≤ y ∨ x ≤ z + p)) ∧ o)

/-- `x` is on the way from `y` to `a`. -/
def CutsHueTwoMid (x y a : ℝ) : Prop := (y ≤ x ∧ x ≤ a) ∨ (a ≤ x ∧ x ≤ y)

theorem cutsHueTwo_mid {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (y a : ℝ) : CutsHueTwoMid (y + β * (a - y)) y a := by
  rcases le_total y a with h | h
  · exact .inl ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]⟩
  · exact .inr ⟨by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)], by nlinarith [mul_nonneg b0 (sub_nonneg.2 h)]⟩

/-- **The level of a pair with one follower on its row**; `f` is at `y` with the target `a`, `g` at `z` with the target `d`; `f` reads `z + p` and `g` reads `y + q`.  Either `f` is `1` or more below `H`; or `g` is, `f` is not above `H`, and one of four relations holds, in which `f` and `g`
cannot lift each other. -/
def CutsHueTwoRow (H p q y a z d : ℝ) : Prop :=
  (y ≤ H - 1 ∧ a ≤ H - 1) ∨ (((y ≤ H ∧ a ≤ H) ∧ z ≤ H - 1 ∧ d ≤ H - 1) ∧
    ((p + q ≤ 0 ∧ z ≤ H - p ∧ d ≤ H - p) ∨ (1 ≤ p + q ∧ z ≤ H - p - 1 ∧ d ≤ H - p - 1) ∨
      (1 ≤ p + q ∧ a ≤ y + 1 / 4 ∧ (z ≤ H - p ∧ d ≤ H - p) ∧ (p - 3 / 4 ≤ y - z ∧ p - 3 / 4 ≤ y - d) ∧ p - 3 / 4 ≤ a - z ∧ p - 3 / 4 ≤ a - d) ∨
      (1 ≤ p + q ∧ a ≤ y + 1 / 4 ∧ (y - z ≤ p - 1 / 2 ∧ y - d ≤ p - 1 / 2) ∧ a - z ≤ p - 1 / 2 ∧ a - d ≤ p - 1 / 2)))

theorem CutsHueTwoRow.low (h : CutsHueTwoRow H p q y a z d) : (y ≤ H - 1 ∧ a ≤ H - 1) ∨ (z ≤ H - 1 ∧ d ≤ H - 1) := h.imp id fun h => h.1.2

/-- `f` moves on its way. -/
theorem CutsHueTwoRow.moveF (hm : CutsHueTwoMid x y a) (h : CutsHueTwoRow H p q y a z d) : CutsHueTwoRow H p q x a z d := by
  rcases h with ⟨k1, k2⟩ | ⟨⟨⟨k1, k2⟩, k⟩, h | h | ⟨s, u, k', ⟨m1, m2⟩, m3, m4⟩ | ⟨s, u, ⟨m1, m2⟩, m3, m4⟩⟩ <;> rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩
  · exact .inl ⟨by linarith, k2⟩
  · exact .inl ⟨by linarith, k2⟩
  · exact .inr ⟨⟨⟨by linarith, k2⟩, k⟩, .inl h⟩
  · exact .inr ⟨⟨⟨by linarith, k2⟩, k⟩, .inl h⟩
  · exact .inr ⟨⟨⟨by linarith, k2⟩, k⟩, .inr (.inl h)⟩
  · exact .inr ⟨⟨⟨by linarith, k2⟩, k⟩, .inr (.inl h)⟩
  · exact .inr ⟨⟨⟨by linarith, k2⟩, k⟩, .inr (.inr (.inl ⟨s, by linarith, k', ⟨by linarith, by linarith⟩, m3, m4⟩))⟩
  · exact .inr ⟨⟨⟨by linarith, k2⟩, k⟩, .inr (.inr (.inl ⟨s, by linarith, k', ⟨by linarith, by linarith⟩, m3, m4⟩))⟩
  · exact .inr ⟨⟨⟨by linarith, k2⟩, k⟩, .inr (.inr (.inr ⟨s, by linarith, ⟨by linarith, by linarith⟩, m3, m4⟩))⟩
  · exact .inr ⟨⟨⟨by linarith, k2⟩, k⟩, .inr (.inr (.inr ⟨s, by linarith, ⟨by linarith, by linarith⟩, m3, m4⟩))⟩

/-- `g` moves on its way. -/
theorem CutsHueTwoRow.moveG (hm : CutsHueTwoMid x z d) (h : CutsHueTwoRow H p q y a z d) : CutsHueTwoRow H p q y a x d := by
  rcases h with h | ⟨⟨k, k1, k2⟩, ⟨s, n1, n2⟩ | ⟨s, n1, n2⟩ | ⟨s, u, ⟨n1, n2⟩, ⟨m1, m2⟩, m3, m4⟩ | ⟨s, u, ⟨m1, m2⟩, m3, m4⟩⟩
  · exact .inl h
  all_goals have k3 : x ≤ H - 1 := by rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
  · exact .inr ⟨⟨k, k3, k2⟩, .inl ⟨s, by rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith, n2⟩⟩
  · exact .inr ⟨⟨k, k3, k2⟩, .inr (.inl ⟨s, by rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith, n2⟩)⟩
  · refine .inr ⟨⟨k, k3, k2⟩, .inr (.inr (.inl ⟨s, u, ⟨?_, n2⟩, ⟨?_, m2⟩, ?_, m4⟩))⟩ <;> rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
  · refine .inr ⟨⟨k, k3, k2⟩, .inr (.inr (.inr ⟨s, u, ⟨?_, m2⟩, ?_, m4⟩))⟩ <;> rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith

/-- `f` looks. -/
theorem CutsHueTwoRow.lookF (hp : 1 ≤ p) (hs : p + q ≤ 0 ∨ 1 ≤ p + q) (u : d ≤ z + 1 / 2) (hx : CutsHueTwoLook p o y z x) (h : CutsHueTwoRow H p q y a z d) : CutsHueTwoRow H p q y x z d := by
  rcases hx with rfl | ⟨⟨w, x1, x2⟩, -⟩
  · rcases h with ⟨k1, k2⟩ | ⟨⟨⟨k1, k2⟩, k⟩, h | h | ⟨s, -, k', m, -⟩ | ⟨s, -, m, -⟩⟩
    · exact .inl ⟨k1, k1⟩
    · exact .inr ⟨⟨⟨k1, k1⟩, k⟩, .inl h⟩
    · exact .inr ⟨⟨⟨k1, k1⟩, k⟩, .inr (.inl h)⟩
    · exact .inr ⟨⟨⟨k1, k1⟩, k⟩, .inr (.inr (.inl ⟨s, by linarith, k', m, m⟩))⟩
    · exact .inr ⟨⟨⟨k1, k1⟩, k⟩, .inr (.inr (.inr ⟨s, by linarith, m, m⟩))⟩
  obtain ⟨w1, w2⟩ := abs_le.1 w
  rcases h with ⟨k1, k2⟩ | ⟨⟨⟨k1, k2⟩, k3, k4⟩, ⟨s, n1, n2⟩ | ⟨s, n1, n2⟩ | ⟨s, -, ⟨n1, n2⟩, ⟨m1, m2⟩, -⟩ | ⟨s, -, ⟨m1, m2⟩, -⟩⟩
  · have xH : x ≤ H := by rcases x2 with x2 | x2 <;> linarith
    refine .inr ⟨⟨⟨by linarith, xH⟩, by linarith, by linarith⟩, ?_⟩
    rcases hs with s | s
    · exact .inl ⟨s, by linarith, by linarith⟩
    · refine .inr (.inr (.inl ⟨s, ?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩))
      rcases x2 with x2 | x2 <;> linarith
  · exact .inr ⟨⟨⟨k1, by rcases x2 with x2 | x2 <;> linarith⟩, k3, k4⟩, .inl ⟨s, n1, n2⟩⟩
  · exact .inr ⟨⟨⟨k1, by rcases x2 with x2 | x2 <;> linarith⟩, k3, k4⟩, .inr (.inl ⟨s, n1, n2⟩)⟩
  · refine .inr ⟨⟨⟨k1, by rcases x2 with x2 | x2 <;> linarith⟩, k3, k4⟩, .inr (.inr (.inl ⟨s, ?_, ⟨n1, n2⟩, ⟨m1, m2⟩, by linarith, by linarith⟩))⟩
    rcases x2 with x2 | x2 <;> linarith
  · exfalso; linarith

/-- `g` looks. -/
theorem CutsHueTwoRow.lookG (hq : q ≤ -1) (u : a ≤ y + 1 / 2) (hx : CutsHueTwoLook q o z y x) (h : CutsHueTwoRow H p q y a z d) : CutsHueTwoRow H p q y a z x := by
  rcases hx with rfl | ⟨⟨w, x1, x2⟩, -⟩
  · rcases h with h | ⟨⟨k, k3, k4⟩, ⟨s, n1, n2⟩ | ⟨s, n1, n2⟩ | ⟨s, u', ⟨n1, n2⟩, ⟨m1, m2⟩, m3, m4⟩ | ⟨s, u', ⟨m1, m2⟩, m3, m4⟩⟩
    · exact .inl h
    · exact .inr ⟨⟨k, k3, k3⟩, .inl ⟨s, n1, n1⟩⟩
    · exact .inr ⟨⟨k, k3, k3⟩, .inr (.inl ⟨s, n1, n1⟩)⟩
    · exact .inr ⟨⟨k, k3, k3⟩, .inr (.inr (.inl ⟨s, u', ⟨n1, n1⟩, ⟨m1, m1⟩, m3, m3⟩))⟩
    · exact .inr ⟨⟨k, k3, k3⟩, .inr (.inr (.inr ⟨s, u', ⟨m1, m1⟩, m3, m3⟩))⟩
  obtain ⟨w1, w2⟩ := abs_le.1 w
  rcases h with h | ⟨⟨⟨k1, k2⟩, k3, k4⟩, ⟨s, n1, n2⟩ | ⟨s, n1, n2⟩ | ⟨s, u', -, -⟩ | ⟨s, u', -, -⟩⟩
  · exact .inl h
  · exact .inr ⟨⟨⟨k1, k2⟩, k3, by rcases x2 with x2 | x2 <;> linarith⟩, .inl ⟨s, n1, by rcases x2 with x2 | x2 <;> linarith⟩⟩
  · exact .inl ⟨by linarith, by linarith⟩
  all_goals exact .inr ⟨⟨⟨k1, k2⟩, k3, by rcases x2 with x2 | x2 <;> linarith⟩, .inr (.inr (.inr ⟨s, u', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩))⟩

/-- **First state of a pair that starts on `H`**: `f` has not read a height of `g` yet, and is between `v` and `H` with its target. -/
def CutsHueTwoHigh (H v q y a z d : ℝ) : Prop :=
  ((v ≤ y ∧ v ≤ a) ∧ y ≤ H ∧ a ≤ H) ∧ (z ≤ H ∧ d ≤ z + 1 / 4) ∧ (d ≤ z ∨ (q ≤ -1 ∧ d ≤ H + q))

/-- **Second state**: `g` is `3/4` or more below `H` with its target; and it does not come up again. -/
def CutsHueTwoSunk (H p q y a z d : ℝ) : Prop :=
  ((z ≤ H - 3 / 4 ∧ d ≤ H - 3 / 4) ∧ d ≤ z + 1 / 4) ∧
    ((p + q ≤ 0 ∧ ((y ≤ H + 1 / 4 ∧ a ≤ H + 1 / 4) ∧ y ≤ a + 1 / 2) ∧ (z ≤ H + 1 / 4 - p ∧ d ≤ H + 1 / 4 - p) ∧ (y ≤ H - 3 / 4 ∨ a ≤ H - 3 / 4 → z < H - 3 / 4 ∧ d < H - 3 / 4)) ∨
      (1 ≤ p + q ∧ (p - 1 / 2 ≤ y - z ∧ p - 1 / 2 ≤ y - d) ∧ p - 1 / 2 ≤ a - z ∧ p - 1 / 2 ≤ a - d))

/-- In the second state `g` is more than `3/4` below `H`, or `f` is not so low. -/
theorem CutsHueTwoSunk.apart (hp : 1 ≤ p) (h : CutsHueTwoSunk H p q y a z d) : (z < H - 3 / 4 ∧ d < H - 3 / 4) ∨ (H - 3 / 4 < y ∧ H - 3 / 4 < a) := by
  by_cases k : y ≤ H - 3 / 4 ∨ a ≤ H - 3 / 4
  · rcases h.2 with ⟨-, -, -, h⟩ | ⟨-, ⟨m1, m2⟩, m3, m4⟩
    · exact .inl (h k)
    · exact .inl ⟨by rcases k with k | k <;> linarith, by rcases k with k | k <;> linarith⟩
  · push Not at k
    exact .inr k

theorem CutsHueTwoHigh.moveF (hm : CutsHueTwoMid x y a) (h : CutsHueTwoHigh H v q y a z d) : CutsHueTwoHigh H v q x a z d := by
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, k⟩ := h
  exact ⟨⟨⟨by rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith, k2⟩, by rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith, k4⟩, k⟩

theorem CutsHueTwoHigh.moveG (hm : CutsHueTwoMid x z d) (h : CutsHueTwoHigh H v q y a z d) : CutsHueTwoHigh H v q y a x d := by
  obtain ⟨k, ⟨k1, k2⟩, k3⟩ := h
  rcases k3 with k3 | ⟨k3, k4⟩
  · refine ⟨k, ⟨?_, ?_⟩, .inl ?_⟩ <;> rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
  · refine ⟨k, ⟨?_, ?_⟩, .inr ⟨k3, k4⟩⟩ <;> rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith

/-- `f` looks in the first state: it stays there, or the second state begins. -/
theorem CutsHueTwoHigh.lookF (hp : 1 ≤ p) (hs : p + q ≤ 0 ∨ 1 ≤ p + q) (hv : H - 1 / 2 < v) (hx : CutsHueTwoLook p o y z x) (h : CutsHueTwoHigh H v q y a z d) :
    CutsHueTwoHigh H v q y x z d ∨ (CutsHueTwoSunk H p q y x z d ∧ o) := by
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, ⟨n1, n2⟩, n3⟩ := h
  rcases hx with rfl | ⟨⟨w, x1, x2⟩, ho⟩
  · exact .inl ⟨⟨⟨k1, k1⟩, k3, k3⟩, ⟨n1, n2⟩, n3⟩
  obtain ⟨w1, w2⟩ := abs_le.1 w
  refine .inr ⟨⟨⟨⟨by linarith, ?_⟩, n2⟩, ?_⟩, ho⟩
  · rcases n3 with n3 | ⟨n3, n4⟩ <;> linarith
  · rcases hs with s | s
    · refine .inl ⟨s, ⟨⟨by linarith, by rcases x2 with x2 | x2 <;> linarith⟩, by linarith⟩, ⟨by linarith, by rcases n3 with n3 | ⟨n3, n4⟩ <;> linarith⟩, fun k => ?_⟩
      rcases k with k | k
      · exfalso; linarith
      · constructor <;> linarith
    · exact .inr ⟨s, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem CutsHueTwoHigh.lookG (hq : q ≤ -1 ∨ 1 ≤ q) (hv : H - 1 / 2 < v) (hx : CutsHueTwoLook q o z y x) (h : CutsHueTwoHigh H v q y a z d) : CutsHueTwoHigh H v q y a z x := by
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, ⟨n1, n2⟩, n3⟩ := h
  rcases hx with rfl | ⟨⟨w, x1, x2⟩, -⟩
  · exact ⟨⟨⟨k1, k2⟩, k3, k4⟩, ⟨n1, by linarith⟩, .inl le_rfl⟩
  obtain ⟨w1, w2⟩ := abs_le.1 w
  rcases hq with hq | hq
  · refine ⟨⟨⟨k1, k2⟩, k3, k4⟩, ⟨n1, by rcases x2 with x2 | x2 <;> linarith⟩, ?_⟩
    rcases x2 with x2 | x2
    · exact .inl x2
    · exact .inr ⟨hq, by linarith⟩
  · exfalso; linarith

theorem CutsHueTwoSunk.moveF (hm : CutsHueTwoMid x y a) (h : CutsHueTwoSunk H p q y a z d) : CutsHueTwoSunk H p q x a z d := by
  obtain ⟨k, ⟨s, ⟨⟨k1, k2⟩, k3⟩, k4, k5⟩ | ⟨s, ⟨m1, m2⟩, m3, m4⟩⟩ := h
  · refine ⟨k, .inl ⟨s, ⟨⟨?_, k2⟩, ?_⟩, k4, fun h => k5 ?_⟩⟩
    · rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
    · rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
    · rcases h with h | h
      · rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩
        · exact .inl (x1.trans h)
        · exact .inr (x1.trans h)
      · exact .inr h
  · refine ⟨k, .inr ⟨s, ⟨?_, ?_⟩, m3, m4⟩⟩ <;> rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith

theorem CutsHueTwoSunk.moveG (hm : CutsHueTwoMid x z d) (h : CutsHueTwoSunk H p q y a z d) : CutsHueTwoSunk H p q y a x d := by
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, h⟩ := h
  have n1' : x ≤ H - 3 / 4 := by rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
  have n3' : d ≤ x + 1 / 4 := by rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
  rcases h with ⟨s, k, ⟨k4, k4'⟩, k5⟩ | ⟨s, ⟨m1, m2⟩, m3, m4⟩
  · refine ⟨⟨⟨n1', n2⟩, n3'⟩, .inl ⟨s, k, ⟨?_, k4'⟩, fun h => ⟨?_, (k5 h).2⟩⟩⟩
    · rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
    · obtain ⟨h1, h2⟩ := k5 h
      rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
  · refine ⟨⟨⟨n1', n2⟩, n3'⟩, .inr ⟨s, ⟨?_, m2⟩, ?_, m4⟩⟩ <;> rcases hm with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith

theorem CutsHueTwoSunk.lookF (hp : 1 ≤ p) (hx : CutsHueTwoLook p o y z x) (h : CutsHueTwoSunk H p q y a z d) : CutsHueTwoSunk H p q y x z d := by
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, h⟩ := h
  rcases hx with rfl | ⟨⟨w, x1, x2⟩, -⟩
  · rcases h with ⟨s, ⟨⟨k1, k2⟩, k3⟩, k4, k5⟩ | ⟨s, m, -⟩
    · exact ⟨⟨⟨n1, n2⟩, n3⟩, .inl ⟨s, ⟨⟨k1, k1⟩, by linarith⟩, k4, fun h => k5 (h.elim .inl .inl)⟩⟩
    · exact ⟨⟨⟨n1, n2⟩, n3⟩, .inr ⟨s, m, m⟩⟩
  obtain ⟨w1, w2⟩ := abs_le.1 w
  rcases h with ⟨s, ⟨⟨k1, k2⟩, k3⟩, ⟨k4, k4'⟩, k5⟩ | ⟨s, m, -⟩
  · refine ⟨⟨⟨n1, n2⟩, n3⟩, .inl ⟨s, ⟨⟨k1, by rcases x2 with x2 | x2 <;> linarith⟩, by linarith⟩, ⟨k4, k4'⟩, fun h => ?_⟩⟩
    rcases h with h | h
    · exact k5 (.inl h)
    · constructor <;> linarith
  · exact ⟨⟨⟨n1, n2⟩, n3⟩, .inr ⟨s, m, by linarith, by linarith⟩⟩

theorem CutsHueTwoSunk.lookG (hp : 1 ≤ p) (hx : CutsHueTwoLook q o z y x) (h : CutsHueTwoSunk H p q y a z d) : CutsHueTwoSunk H p q y a z x := by
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, h⟩ := h
  rcases hx with rfl | ⟨⟨w, x1, x2⟩, -⟩
  · rcases h with ⟨s, k, ⟨k4, k4'⟩, k5⟩ | ⟨s, ⟨m1, m2⟩, m3, m4⟩
    · exact ⟨⟨⟨n1, n1⟩, by linarith⟩, .inl ⟨s, k, ⟨k4, k4⟩, fun h => ⟨(k5 h).1, (k5 h).1⟩⟩⟩
    · exact ⟨⟨⟨n1, n1⟩, by linarith⟩, .inr ⟨s, ⟨m1, m1⟩, m3, m3⟩⟩
  obtain ⟨w1, w2⟩ := abs_le.1 w
  rcases h with ⟨s, ⟨⟨k1, k2⟩, k3⟩, ⟨k4, k4'⟩, k5⟩ | ⟨s, ⟨m1, m2⟩, m3, m4⟩
  · refine ⟨⟨⟨n1, by rcases x2 with x2 | x2 <;> linarith⟩, by rcases x2 with x2 | x2 <;> linarith⟩, .inl ⟨s, ⟨⟨k1, k2⟩, k3⟩, ⟨k4, by rcases x2 with x2 | x2 <;> linarith⟩, fun h => ⟨(k5 h).1, ?_⟩⟩⟩
    have h1 := (k5 h).1
    rcases x2 with x2 | x2
    · linarith
    · rcases h with h | h <;> linarith
  · exfalso; linarith

end level

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B X a v y : ℝ} {P : ℝ × ℝ}

/-! ## 2. One event, for a pair of followers of the half of `l'` while `l'` waits at its end -/

/-- The sum of the two differences of ranks is an integer. -/
theorem cutsHueTwo_sum (w : SepWorld) (f g l' : Fin w.1.n) :
    (cutsBareRank w g - cutsBareRank w l') + (cutsBareRank w f - cutsBareRank w l') ≤ 0 ∨ 1 ≤ (cutsBareRank w g - cutsBareRank w l') + (cutsBareRank w f - cutsBareRank w l') := by
  unfold cutsBareRank
  rcases le_or_gt (rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col f)) (2 * rk (palette w.1.col) (w.1.col l')) with h | h
  · have h' : ((rk (palette w.1.col) (w.1.col g) : ℕ) : ℝ) + (rk (palette w.1.col) (w.1.col f) : ℕ) ≤ 2 * (rk (palette w.1.col) (w.1.col l') : ℕ) := by exact_mod_cast h
    exact .inl (by linarith)
  · have h' : 2 * ((rk (palette w.1.col) (w.1.col l') : ℕ) : ℝ) + 1 ≤ (rk (palette w.1.col) (w.1.col g) : ℕ) + (rk (palette w.1.col) (w.1.col f) : ℕ) := by exact_mod_cast h
    exact .inr (by linarith)

/-- **One look of a follower `i` of the half of `l'`**, while `l'` is at its end, beside another follower `j` of this half with another colour than `l'`, both shielded from `l`; if `i` does not keep its height, then `l` is on its base column, so it does not go in after this event. -/
theorem cutsHueTwo_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hi : InHalf r α c b' i) (h1 : CutsRestShield r α c b l i) (hj : InHalf r α c b' j)
    (h2 : CutsRestShield r α c b l j) (ji : j ≠ i) (cj : w.1.col j ≠ w.1.col l') (hl : r.Looks t i) :
    CutsHueTwoLook (cutsBareRank w j - cutsBareRank w l') (Outward r α c b l (t + 1)) (plc r α c t i).2 (plc r α c t j).2 (tgt r α c (t + 1) i).2 := by
  have D := O.duo
  rcases cutsRest_look O ht pl hi hl with h | ⟨tm, home⟩
  · exact .inl (by rw [h])
  rcases cutsBare_own D.symm tm home hi h1 hl with h | ⟨R, -, own, others, β, s, b0, b1, ez, s0, s1⟩
  · exact .inl h
  have eR := others j hj h2 ji
  have eR' : R = (plc r α c t j).2 + (cutsBareRank w j - cutsBareRank w l') := by linarith
  obtain ⟨w1, w2⟩ := abs_le.1 own
  refine .inr ⟨⟨eR' ▸ own, ?_, ?_⟩, cutsRest_outward (fun h0 => ?_) D fun ⟨X, hX⟩ => ?_⟩
  · rw [ez, ← eR']
    nlinarith [mul_nonneg b0 (by linarith : 0 ≤ R + s - (R - 1 / 4)), mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ (plc r α c t i).2 - (R - 1 / 4))]
  · rw [ez, ← eR']
    rcases le_or_gt (plc r α c t i).2 R with k | k
    · exact .inr (cutsBare_mix b0 b1 k (by linarith))
    · exact .inl (cutsBare_mix b0 b1 le_rfl (by linarith))
  · rw [home b l (D.lead t), offs_base D.b0] at h0
    exact absurd h0 (lt_irrefl _)
  · have a1 := hX.1 i (D.inner t hi.1)
    have a2 := hX.1 j (D.inner t hj.1)
    rcases cutsBare_rank w j l' with k | k | k
    · exact cj k
    · linarith
    · linarith

/-- **One event**: a relation `Lv` between the places and the targets of `f` and `g` lasts, if it lasts when one of the two moves or looks. -/
theorem cutsHueTwo_step {Lv : ℝ → ℝ → ℝ → ℝ → Prop} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hf : InHalf r α c b' f) (hg : InHalf r α c b' g)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b l g) (fg : f ≠ g) (cf : w.1.col f ≠ w.1.col l') (cg : w.1.col g ≠ w.1.col l')
    (mF : ∀ y a z d x, CutsHueTwoMid x y a → Lv y a z d → Lv x a z d) (mG : ∀ y a z d x, CutsHueTwoMid x z d → Lv y a z d → Lv y a x d)
    (lF : ∀ y a z d x, d ≤ z + 1 / 2 → CutsHueTwoLook (cutsBareRank w g - cutsBareRank w l') (Outward r α c b l (t + 1)) y z x → Lv y a z d → Lv y x z d)
    (lG : ∀ y a z d x, a ≤ y + 1 / 2 → CutsHueTwoLook (cutsBareRank w f - cutsBareRank w l') (Outward r α c b l (t + 1)) z y x → Lv y a z d → Lv y a z x)
    (h : Lv (plc r α c t f).2 (tgt r α c t f).2 (plc r α c t g).2 (tgt r α c t g).2) : Lv (plc r α c (t + 1) f).2 (tgt r α c (t + 1) f).2 (plc r α c (t + 1) g).2 (tgt r α c (t + 1) g).2 := by
  have D := O.duo
  have stepF : ∀ {d}, d ≤ (plc r α c t g).2 + 1 / 2 → Lv (plc r α c t f).2 (tgt r α c t f).2 (plc r α c t g).2 d → Lv (plc r α c (t + 1) f).2 (tgt r α c (t + 1) f).2 (plc r α c t g).2 d := fun u h => by
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
      rw [e2, k]; exact mF _ _ _ _ _ (cutsHueTwo_mid b0 b1 _ _) h
    · rw [e1]; exact lF _ _ _ _ _ u (cutsHueTwo_look O ht pl hf h1 hg h2 fg.symm cg hl) h
  rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    rw [e2, k]; exact mG _ _ _ _ _ (cutsHueTwo_mid b0 b1 _ _) (stepF (cutsWay_span O hg.1 t ht).1 h)
  · have := stepF (cutsWay_look O ht hg.1 hl).1 (lG _ _ _ _ _ (cutsWay_span O hf.1 t ht).1 (cutsHueTwo_look O ht pl hg h2 hf h1 fg cf hl) h)
    rwa [show plc r α c (t + 1) g = plc r α c t g by rw [e1]]

/-! ## 3. After `l'` has left its end -/

/-- **`l'` is outside at the height `H`, on its way to `P`, and it will read no homecoming**: a follower is so low that `l'` goes out (`CutsWayOut`); or two followers are apart (`CutsDownSplit`); or one is above the height of the homecoming that `l'` can read at `P`, with its target. -/
def CutsHueTwoGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H : ℝ) (l l' : Fin w.1.n) (P : ℝ × ℝ) (t : ℕ) : Prop :=
  (∃ g, Fo r α c g ∧ ∃ a y, CutsWayOut r α c b b' a y l l' g t) ∨ (∃ g i, (Fo r α c g ∧ Fo r α c i) ∧ ∃ y, CutsDownSplit r α c b' y l' g i t) ∨
    ∃ f, Fo r α c f ∧ H - min (2 / 5) (offs b' P.1) / 4 < (plc r α c t f).2 ∧ H - min (2 / 5) (offs b' P.1) / 4 < (tgt r α c t f).2

/-- A follower that is more than `3/4` below `H` with its target, when `l'` has left at the height `H` and `l` does not go in. -/
theorem cutsHueTwo_out (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) (P0 : 0 < offs b' P.1 ∧ P.2 = H) (h : 0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H) (m : tgt r α c t l' = P)
    (low : (plc r α c t g).2 < H - 3 / 4 ∧ (tgt r α c t g).2 < H - 3 / 4) (out : Outward r α c b l t) : ∃ a y, CutsWayOut r α c b b' a y l l' g t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨k1, k2⟩ := cutsWay_span O hg t ht
  have k := max_lt low.1 low.2
  refine ⟨min (plc r α c t g).2 (tgt r α c t g).2, max (plc r α c t g).2 (tgt r α c t g).2, ⟨h.1, by rw [m]; exact P0.1⟩, ⟨min_le_left _ _, min_le_right _ _⟩, ?_,
    .inl ⟨⟨⟨le_max_left _ _, le_max_right _ _⟩, out⟩, ?_, ?_⟩⟩
  · rcases min_choice (plc r α c t g).2 (tgt r α c t g).2 with h | h <;> rw [h] <;> constructor <;> linarith
  · rw [h.2]; linarith
  · rw [m, P0.2]; linarith

/-- **`l'` is outside at the height `H`, on its way to `P`, and a follower is above the height of the homecoming that `l'` can read at `P`, with its target**: over in time.  While `l'` is outside, all followers keep their targets. -/
theorem cutsHueTwo_line_out (O : Opn r α c e b b' l l' T) (hf : Fo r α c f) (P0 : 0 < offs b' P.1 ∧ P.2 = H) (h : 0 < offs b' (plc r α c s l').1 ∧ (plc r α c s l').2 = H) (m : tgt r α c s l' = P)
    (fH : H - min (2 / 5) (offs b' P.1) / 4 < (plc r α c s f).2 ∧ H - min (2 / 5) (offs b' P.1) / 4 < (tgt r α c s f).2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨a, La, a1, a2⟩ : ∃ a, H - min (2 / 5) (offs b' P.1) / 4 < a ∧ a ≤ (plc r α c s f).2 ∧ a ≤ (tgt r α c s f).2 := ⟨_, lt_min fH.1 fH.2, min_le_left _ _, min_le_right _ _⟩
  have all : ∀ t, s ≤ t → t ≤ T → (((0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H) ∧ tgt r α c t l' = P) ∧ a ≤ (plc r α c t f).2 ∧ a ≤ (tgt r α c t f).2) ∨
      ∃ τ ≤ t, plc r α c τ l' = P ∧ tgt r α c τ l' = P ∧ a ≤ (plc r α c τ f).2 ∧ a ≤ (tgt r α c τ f).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨⟨h, m⟩, a1, a2⟩
    | succ t ht ih =>
      intro ht'
      rcases ih (by omega) with ⟨⟨⟨p, p'⟩, m⟩, l1, l2⟩ | ⟨τ, k1, k2⟩
      swap
      · exact .inr ⟨τ, by omega, k2⟩
      obtain ⟨γ, ⟨g0, g1⟩, ef, ef'⟩ := cutsWay_frozen O (by omega) hf p
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
      · refine .inl ⟨⟨?_, e2.trans m⟩, ?_, ?_⟩
        · rw [e1, m]
          refine ⟨?_, ?_⟩
          · show 0 < offs b' (_ + β * (_ - _))
            rw [offs_mix D.b0']; exact SevenGoodForever.lt_mix b0 b1 p P0.1
          · show (plc r α c t l').2 + β * (P.2 - (plc r α c t l').2) = H
            rw [p', P0.2]; ring
        · rw [ef]; exact SevenLastBadInside.mix_ge g0 g1 l1 l2
        · rw [ef']; exact l2
      · exact .inr ⟨t, by omega, e0.symm.trans m, m, l1, l2⟩
  obtain ⟨τ, h3, h4, h5, h6⟩ : ∃ τ ≤ u, plc r α c τ l' = P ∧ tgt r α c τ l' = P ∧ a ≤ (plc r α c τ f).2 ∧ a ≤ (tgt r α c τ f).2 := by
    rcases all x x1 (by omega) with ⟨⟨-, m'⟩, h⟩ | ⟨τ, k1, k2⟩
    · exact ⟨x, by omega, x3.trans m, m', h⟩
    · exact ⟨τ, by omega, k2⟩
  have K : CutsWayLine r α c b' a l' f τ := by
    refine ⟨by rw [h4, h5]; exact ⟨P0.1, P0.1⟩, h6, ?_⟩
    rw [h4, h5, P0.2]
    constructor <;> linarith
  exact K.ends O hf hB hN hJ (epochs_earlier h3 hE)

/-- `CutsHueTwoGone` is over in time. -/
theorem CutsHueTwoGone.ends (S : CutsHueTwoGone r α c b b' H l l' P s) (O : Opn r α c e b b' l l' T) (P0 : 0 < offs b' P.1 ∧ P.2 = H) (h : 0 < offs b' (plc r α c s l').1 ∧ (plc r α c s l').2 = H)
    (m : tgt r α c s l' = P) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  rcases S with ⟨g, hg, a, y, S⟩ | ⟨g, i, ⟨hg, hi⟩, y, S⟩ | ⟨f, hf, S⟩
  · exact S.ends O hg hB hN hJ (epochs_fewer hE (by omega))
  · exact S.ends O hg hi hB hN hJ (epochs_fewer hE (by omega))
  · exact cutsHueTwo_line_out O hf P0 h m S hB hN hJ hE

/-- **`l'` waits at its end with its target `P` outside, level with `H`, and a state `S` lasts until it leaves**; when it leaves, `S` gives `CutsHueTwoGone`: over in time. -/
theorem cutsHueTwo_wait_ends {S : ℕ → Prop} (O : Opn r α c e b b' l l' T) (pl : plc r α c s l' = (b', H)) (m : tgt r α c s l' = P) (P0 : 0 < offs b' P.1 ∧ P.2 = H) (S0 : S s)
    (next : ∀ t ≤ T, plc r α c t l' = (b', H) → S t → S (t + 1))
    (leave : ∀ t ≤ T, (0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H) → tgt r α c t l' = P → S t → CutsHueTwoGone r α c b b' H l l' P t) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → t ≤ T → ((plc r α c t l' = (b', H) ∧ tgt r α c t l' = P) ∧ S t) ∨
      ∃ τ ≤ t, ((0 < offs b' (plc r α c τ l').1 ∧ (plc r α c τ l').2 = H) ∧ tgt r α c τ l' = P) ∧ CutsHueTwoGone r α c b b' H l l' P τ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨⟨pl, m⟩, S0⟩
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with ⟨⟨p, m⟩, S⟩ | ⟨τ, k1, k2⟩
      swap
      · exact .inr ⟨τ, by omega, k2⟩
      have S' := next t (by omega) p S
      obtain ⟨m1, m2 | ⟨m2, m3, m4⟩⟩ := cutsRest_leave D p m ⟨P0.1, P0.2.le⟩
      · exact .inl ⟨⟨m2, m1⟩, S'⟩
      · have q : 0 < offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 = H := ⟨m2, le_antisymm m4 (P0.2 ▸ m3)⟩
        exact .inr ⟨t + 1, le_rfl, ⟨q, m1⟩, leave (t + 1) h q m1 S'⟩
  rcases all x x1 (by omega) with ⟨⟨p, -⟩, -⟩ | ⟨τ, h1, ⟨h2, h3⟩, h4⟩
  · have h0 := P0.1
    rw [← m, ← x3, p, offs_base D.b0'] at h0
    exact lt_irrefl _ h0
  · exact h4.ends O P0 h2 h3 hB hN hJ (epochs_earlier (by omega : τ ≤ u) hE)

/-! ## 4. The two ends -/

/-- While `l'` is at its end and a follower is not on `H`, there is no homecoming. -/
theorem cutsHueTwo_no_home (D : Duo r α c e b b' l l') (pl : plc r α c t l' = (b', H)) (hf : InHalf r α c b' f) (h : (plc r α c t f).2 ≠ H) : ¬ ∃ X, HomeX (plc r α c t) X := fun ⟨X, hX⟩ => by
  have a1 := hX.1 f (D.inner t hf.1)
  have a2 := (hX.2.1 b' l' (D.lead' t)).2
  rw [pl] at a2
  simp only [offs_base D.b0'] at a2
  exact h (by linarith)

/-- **`l'` exactly at its end with an old target outside, level with `H`; two followers `f`, `g` of its half are shielded from `l`, the rank of `f` is below and the rank of `g` above the one of `l'`, and they are in the level `CutsHueTwoRow`** (so one of them is `1` or more below `H` with its
target); `l` does not go in: over in time.  Nothing is asked of the other followers. -/
theorem cutsHueTwo_row_ends (O : Opn r α c e b b' l l' T) (pl : plc r α c s l' = (b', H)) (P0 : 0 < offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 = H) (hf : InHalf r α c b' f) (hg : InHalf r α c b' g)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b l g) (fg : f ≠ g) (rf : cutsBareRank w f + 1 ≤ cutsBareRank w l') (rg : cutsBareRank w l' + 1 ≤ cutsBareRank w g)
    (S : CutsHueTwoRow H (cutsBareRank w g - cutsBareRank w l') (cutsBareRank w f - cutsBareRank w l') (plc r α c s f).2 (tgt r α c s f).2 (plc r α c s g).2 (tgt r α c s g).2) (out : Outward r α c b l s)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  have cf : w.1.col f ≠ w.1.col l' := fun h => by linarith [cutsBare_same h]
  have cg : w.1.col g ≠ w.1.col l' := fun h => by linarith [cutsBare_same h]
  refine cutsHueTwo_wait_ends (S := fun t => CutsHueTwoRow H (cutsBareRank w g - cutsBareRank w l') (cutsBareRank w f - cutsBareRank w l') (plc r α c t f).2 (tgt r α c t f).2 (plc r α c t g).2 (tgt r α c t g).2 ∧
    Outward r α c b l t) O pl rfl P0 ⟨S, out⟩ (fun t ht p ⟨S, out⟩ => ⟨?_, ?_⟩) (fun t ht h m ⟨S, out⟩ => .inl ?_) hB hN hJ hE
  · exact cutsHueTwo_step O ht p hf hg h1 h2 fg cf cg (fun _ _ _ _ _ hm h => h.moveF hm) (fun _ _ _ _ _ hm h => h.moveG hm)
      (fun _ _ _ _ _ u hx h => h.lookF (by linarith) (cutsHueTwo_sum w f g l') u hx) (fun _ _ _ _ _ u hx h => h.lookG (by linarith) u hx) S
  · refine cutsRest_outward out O.duo ?_
    rcases S.low with ⟨k, -⟩ | ⟨k, -⟩
    · exact cutsHueTwo_no_home O.duo p hf (by linarith)
    · exact cutsHueTwo_no_home O.duo p hg (by linarith)
  · rcases S.low with ⟨k, k'⟩ | ⟨k, k'⟩
    · exact ⟨f, hf.1, cutsHueTwo_out O ht hf.1 P0 h m ⟨by linarith, by linarith⟩ out⟩
    · exact ⟨g, hg.1, cutsHueTwo_out O ht hg.1 P0 h m ⟨by linarith, by linarith⟩ out⟩

/-- **`l'` exactly at its end with an old target outside, level with `H`; two followers `f`, `g` of its half are shielded from `l`; the rank of `g` is above the one of `l'`, and `f` has another colour than `l'`; `f` is above the height of the homecoming that `l'` can read at its target, with its
place and its target, and `g` is not above `H` and does not go up**: over in time.  Nothing is asked of the other followers, nor of `l`. -/
theorem cutsHueTwo_line_ends (O : Opn r α c e b b' l l' T) (pl : plc r α c s l' = (b', H)) (P0 : 0 < offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 = H) (hf : InHalf r α c b' f) (hg : InHalf r α c b' g)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b l g) (fg : f ≠ g) (cf : w.1.col f ≠ w.1.col l') (rg : cutsBareRank w l' + 1 ≤ cutsBareRank w g)
    (fH : ((plc r α c s f).2 ≤ H ∧ (tgt r α c s f).2 ≤ H) ∧ H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < (plc r α c s f).2 ∧ H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < (tgt r α c s f).2)
    (gH : (plc r α c s g).2 ≤ H ∧ (tgt r α c s g).2 ≤ (plc r α c s g).2)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  have cg : w.1.col g ≠ w.1.col l' := fun h => by linarith [cutsBare_same h]
  obtain ⟨v, Lv, v1, v2⟩ : ∃ v, H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < v ∧ v ≤ (plc r α c s f).2 ∧ v ≤ (tgt r α c s f).2 := ⟨_, lt_min fH.2.1 fH.2.2, min_le_left _ _, min_le_right _ _⟩
  have vH : H - 1 / 2 < v := by linarith [min_le_left (2 / 5) (offs b' (tgt r α c s l').1)]
  have hp : 1 ≤ cutsBareRank w g - cutsBareRank w l' := by linarith
  have hq : cutsBareRank w f - cutsBareRank w l' ≤ -1 ∨ 1 ≤ cutsBareRank w f - cutsBareRank w l' := by
    rcases cutsBare_rank w f l' with k | k | k
    · exact absurd k cf
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  refine cutsHueTwo_wait_ends (S := fun t => CutsHueTwoHigh H v (cutsBareRank w f - cutsBareRank w l') (plc r α c t f).2 (tgt r α c t f).2 (plc r α c t g).2 (tgt r α c t g).2 ∨
    (CutsHueTwoSunk H (cutsBareRank w g - cutsBareRank w l') (cutsBareRank w f - cutsBareRank w l') (plc r α c t f).2 (tgt r α c t f).2 (plc r α c t g).2 (tgt r α c t g).2 ∧ Outward r α c b l t))
    O pl rfl P0 (.inl ⟨⟨⟨v1, v2⟩, fH.1⟩, ⟨gH.1, by linarith [gH.2]⟩, .inl gH.2⟩) (fun t ht p S => ?_) (fun t ht h m S => ?_) hB hN hJ hE
  · have S' : CutsHueTwoHigh H v (cutsBareRank w f - cutsBareRank w l') (plc r α c t f).2 (tgt r α c t f).2 (plc r α c t g).2 (tgt r α c t g).2 ∨
        (CutsHueTwoSunk H (cutsBareRank w g - cutsBareRank w l') (cutsBareRank w f - cutsBareRank w l') (plc r α c t f).2 (tgt r α c t f).2 (plc r α c t g).2 (tgt r α c t g).2 ∧ Outward r α c b l (t + 1)) :=
      S.imp id fun ⟨S, out⟩ => ⟨S, cutsRest_outward out O.duo (cutsHueTwo_no_home O.duo p hg (by linarith [S.1.1.1]))⟩
    exact cutsHueTwo_step (Lv := fun y a z d => CutsHueTwoHigh H v (cutsBareRank w f - cutsBareRank w l') y a z d ∨
        (CutsHueTwoSunk H (cutsBareRank w g - cutsBareRank w l') (cutsBareRank w f - cutsBareRank w l') y a z d ∧ Outward r α c b l (t + 1))) O ht p hf hg h1 h2 fg cf cg
      (fun _ _ _ _ _ hm h => h.imp (fun h => h.moveF hm) fun h => ⟨h.1.moveF hm, h.2⟩) (fun _ _ _ _ _ hm h => h.imp (fun h => h.moveG hm) fun h => ⟨h.1.moveG hm, h.2⟩)
      (fun _ _ _ _ _ _ hx h => h.elim (fun h => h.lookF hp (cutsHueTwo_sum w f g l') vH hx) fun h => .inr ⟨h.1.lookF hp hx, h.2⟩)
      (fun _ _ _ _ _ _ hx h => h.imp (fun h => h.lookG hq vH hx) fun h => ⟨h.1.lookG hp hx, h.2⟩) S'
  · rcases S with S | ⟨S, out⟩
    · exact .inr (.inr ⟨f, hf.1, lt_of_lt_of_le Lv S.1.1.1, lt_of_lt_of_le Lv S.1.1.2⟩)
    · rcases S.apart hp with k | k
      · exact .inl ⟨g, hg.1, cutsHueTwo_out O ht hg.1 P0 h m k out⟩
      · exact .inr (.inl ⟨g, f, ⟨hg.1, hf.1⟩, H - 3 / 4, ⟨h.1, by rw [m]; exact P0.1⟩, S.1.1, k⟩)

/-! ## 5. The cut of `CutsHue` -/

/-- **The residual of `CutsHue`, a condition on one state** (and on the columns and colours, which never change): `CutsHue`; and if `l'` is exactly at its end with its target outside, then each follower of its half that is shielded from `l`, beside another such follower, is on `H`, and its target is
at the height of the homecoming that `l'` can read at its target, or lower. -/
structure CutsHueTwo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  old : CutsHue r α c b b' l l' H t
  sink : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ∀ f g, InHalf r α c b' f → InHalf r α c b' g → f ≠ g → CutsRestShield r α c b l f → CutsRestShield r α c b l g →
    (plc r α c t f).2 = H ∧ (tgt r α c t f).2 ≤ H - offs b' (tgt r α c t l').1 / 4

/-- **`CutsHue` is over in time, or it is `CutsHueTwo`** at the same time. -/
theorem cutsHueTwo_of (h : CutsHue r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) t T) :
    CutsHueTwo r α c b b' l l' H t := by
  have D := O.duo
  have hT := epochs_le hE
  have R := h.bare.down.way.rest
  refine ⟨h, fun p o => ?_⟩
  have q := course_level R.last.ends.cuts.course D p o
  have out : Outward r α c b l t := fun h0 => by
    rw [R.last.ends.cuts.spoilt.rest.1, offs_base D.b0] at h0
    exact absurd h0 (lt_irrefl _)
  have one := cutsHue_one w l'
  -- a follower on its row, and one on `H`
  have onRow : ∀ {i}, InHalf r α c b' i → (plc r α c t i).2 = rowOf w.1.col H i → (plc r α c t i).2 = H - (cutsBareRank w i + 1 / 2) ∧ (tgt r α c t i).2 ≤ H - cutsBareRank w i := fun {i} hi k => by
    have k' : rowOf w.1.col H i = H - (cutsBareRank w i + 1 / 2) := rfl
    have := (cutsWay_span O hi.1 t hT).1
    exact ⟨k.trans k', by linarith⟩
  have top : ∀ {i}, InHalf r α c b' i → CutsRestShield r α c b l i → (plc r α c t i).2 ≤ H ∧ (tgt r α c t i).2 ≤ H := fun {i} hi hs => by
    have i1 := cutsHue_one w i
    rcases cutsRest_place R.last D n8 p hi with k | k
    · exact ⟨k.le, (R.high p o i hi hs k).le⟩
    · obtain ⟨k1, k2⟩ := onRow hi k
      constructor <;> linarith
  -- nobody is on its row
  have onH : ∀ {f g}, InHalf r α c b' f → InHalf r α c b' g → f ≠ g → CutsRestShield r α c b l f → CutsRestShield r α c b l g → (plc r α c t f).2 = H := fun {f g} hf hg fg h1 h2 => by
    refine (cutsRest_place R.last D n8 p hf).resolve_right fun k => ?_
    obtain ⟨k1, k2⟩ := onRow hf k
    have f1 := cutsHue_one w f
    have g1 := cutsHue_one w g
    have same := (h.pair p o f g hf hg fg h1 h2).1
    rcases cutsBare_rank w f l' with cf | rf | rf
    · exact h.bare.hue p o f hf cf
    · rcases cutsBare_rank w g l' with cg | rg | rg
      · exact h.bare.hue p o g hg cg
      · linarith [same (.inl ⟨rf, rg⟩)]
      · exact cutsHueTwo_row_ends O p ⟨o, q⟩ hf hg h1 h2 fg rf rg (.inl ⟨by linarith, by linarith⟩) out hB hN hJ hE
    · rcases cutsBare_rank w g l' with cg | rg | rg
      · exact h.bare.hue p o g hg cg
      · refine cutsHueTwo_row_ends O p ⟨o, q⟩ hg hf h2 h1 fg.symm rg rf (.inr ⟨⟨top hg h2, by linarith, by linarith⟩, ?_⟩) out hB hN hJ hE
        rcases cutsHueTwo_sum w g f l' with s | s
        · exact .inl ⟨s, by linarith, by linarith⟩
        · exact .inr (.inl ⟨s, by linarith, by linarith⟩)
      · linarith [same (.inr ⟨rf, rg⟩)]
  intro f g hf hg fg h1 h2
  have fH := onH hf hg fg h1 h2
  have gH := onH hg hf fg.symm h2 h1
  refine ⟨fH, ?_⟩
  by_contra k
  have k := not_le.1 k
  rcases cutsBare_rank w g l' with cg | rg | rg
  · exact h.bare.hue p o g hg cg
  · exact absurd ((h.pair p o f g hf hg fg h1 h2).2 (.inl rg)) (not_le.2 k)
  · refine cutsHueTwo_line_ends O p ⟨o, q⟩ hf hg h1 h2 fg (h.bare.hue p o f hf) rg ⟨top hf h1, ?_, ?_⟩ ⟨gH.le, ?_⟩ hB hN hJ hE
    · rw [min_eq_right h.bare.down.way.aim, fH]; linarith
    · rw [min_eq_right h.bare.down.way.aim]; exact k
    · rw [gH]; exact (R.high p o g hg h2 gH).le

/-- **With exactly two colours, in `CutsHueTwo` with `l'` at its end and its target outside, each follower of the half of `l'` that is shielded from `l` goes from `H` to the height of the homecoming that `l'` can read at its target, or lower.** -/
theorem CutsHueTwo.all_sink (h : CutsHueTwo r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (p : plc r α c t l' = (b', H))
    (o : 0 < offs b' (tgt r α c t l').1) (hf : InHalf r α c b' f) (h1 : CutsRestShield r α c b l f) : (plc r α c t f).2 = H ∧ (tgt r α c t f).2 ≤ H - offs b' (tgt r α c t l').1 / 4 := by
  obtain ⟨g, hg, fg, h3⟩ := cutsHue_partner h.old.bare D n8 h2 p o f
  exact h.sink p o f g hf hg fg h1 h3

/-- **With any colours, if a follower of the half of `l` has the colour of `l`**, all followers of the half of `l'` do so. -/
theorem CutsHueTwo.half_sinks (h : CutsHueTwo r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1)
    (hj : InHalf r α c b j) (cj : w.1.col j = w.1.col l) (hf : InHalf r α c b' f) : (plc r α c t f).2 = H ∧ (tgt r α c t f).2 ≤ H - offs b' (tgt r α c t l').1 / 4 := by
  obtain ⟨tm, -⟩ := cutsBare_ready h.old.bare.down.way D n8 p o
  obtain ⟨u, v, -, ⟨hu, hv, -⟩, a1, -⟩ := cutsDown_three D.symm n8 tm
  by_cases fu : f = u
  · exact h.sink p o f v hf hv (by rw [fu]; exact cutsBare_ne a1) (cutsRest_shield D hj cj hf) (cutsRest_shield D hj cj hv)
  · exact h.sink p o f u hf hu fu (cutsRest_shield D hj cj hf) (cutsRest_shield D hj cj hu)

/-- The epochs of `cutsHueTwo_rising`. -/
@[irreducible] def cutsHueTwoRisingEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsHueRisingEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **From `Rising`: over in time, or a `Reunion`, or `CutsHueTwo`.** -/
theorem cutsHueTwo_rising (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsHueTwoRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ CutsHueTwo r α c b b' l l' H u) := by
  unfold cutsHueTwoRisingEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, h1, h2, h3⟩ := cutsHue_rising (O.mono h0) n8 hB hN hJ h hE₁
  exact ⟨u, h1, h2.trans h0, h3.imp id fun h3 => cutsHueTwo_of h3 O n8 hB hN hJ (epochs_earlier h2 hE₂)⟩

/-- **With exactly two colours only `CutsHueTwo` is left.** -/
theorem cutsHueTwo_rising_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsHueTwoRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ CutsHueTwo r α c b b' l l' H u := by
  obtain ⟨u, h1, h3, ⟨X, h4⟩ | h4⟩ := cutsHueTwo_rising O n8 hB hN hJ h hE
  · have := h4.apart.three h.hues
    omega
  · exact ⟨u, h1, h3, h4⟩

/-! ## 6. The residual of case B with both leaders home -/

/-- **`CutsHueLeaves` with `CutsHueTwo` in place of `CutsHue`.** -/
def CutsHueTwoLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ CutsHueTwo r α c b b' l l' H τ)))

/-- `CutsHueTwoLeaves` is contained in `CutsHueLeaves`. -/
theorem CutsHueTwoLeaves.older (h : CutsHueTwoLeaves r α c b b' l l' H s T) : CutsHueLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => k.old⟩⟩

/-- `CutsHueLeaves` up to `T₁`, and `1 + (1 + goneEpochs)` more: `CutsHueTwoLeaves`. -/
theorem cutsHueTwoLeaves_of (h : CutsHueLeaves r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsHueTwoLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · exact .inr ⟨τ, a1, a2.trans h0, a3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => cutsHueTwo_of k O n8 hB hN hJ (epochs_earlier a2 hE)⟩⟩

/-- **`CutsHueBack` with `CutsHueTwoLeaves` in place of `CutsHueLeaves`.** -/
structure CutsHueTwoBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutsHueTwoLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `CutsHueTwoBack` is contained in `CutsHueBack`. -/
theorem CutsHueTwoBack.older (h : CutsHueTwoBack r α c b b' l l' X t T) : CutsHueBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.older⟩⟩, k'⟩) id⟩

/-- `CutsHueBack` up to `T₁`, and `1 + (1 + goneEpochs)` more: `CutsHueTwoBack`. -/
theorem cutsHueTwoBack_of (h : CutsHueBack r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsHueTwoBack r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, k⟩, k'⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, k2⟩
  · exact .inl ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutsHueTwoLeaves_of a3 O n8 hB hN hJ hE⟩⟩, k'⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `CutsHueTwoBack`, or `InLess` as it is. -/
def CutsHueTwoHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (CutsHueTwoBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`CutsHueTwoHome` is contained in `CutsHueHome`**, the residual of task 8051. -/
theorem CutsHueTwoHome.older (h : CutsHueTwoHome r α c b b' l l' t T) : CutsHueHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsHueTwoBack.older id⟩

/-- The epochs of `cutsHueTwo_over_or_home`. -/
def cutsHueTwoHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsHueHomeEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `CutsHueTwoHome` for one of the leaders.  This is `cutsHue_over_or_home` with `CutsHueTwo` in place of `CutsHue`. -/
theorem cutsHueTwo_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (cutsHueTwoHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ CutsHueTwoHome r α c b b' l l' t T ∨ CutsHueTwoHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold cutsHueTwoHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases cutsHue_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => cutsHueTwoBack_of h O n8 hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => cutsHueTwoBack_of h O.symm n8 hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsHueTwo
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
