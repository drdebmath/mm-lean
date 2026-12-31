module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsBare

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `CutsBare` is cut to `CutsHue`

Hub task 8051, after 8028 (`SevenLastHomeOutCutsBare.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task (`CutsBare` with two colours) is cut, not closed; items (2) and (3) are open.  `CutsHue` is not shown to end, nor shown to be
impossible, also with exactly two colours.

## Results

In 1 to 3, `l'` is exactly at its end `(b', H)`, and its old target is outside, level with `H`, by `o > 0`.  A follower is *shielded* from a leader if another follower with the colour of that leader is nearer to its base (`CutsRestShield`).  No follower of the half of `l'` has
the colour of `l'` (field `hue` of `CutsBare`).

1. **`cutsHue_low_ends`**: two followers `f`, `g` of the half of `l'` are shielded from `l`, and the ranks of their colours are both below, or both above, the rank of `l'`; `f` is on its row, and `g` on `H` or on its row: over in time.  Nothing is asked of the half of `l`.
2. **`cutsHue_line_ends`**: two followers `f`, `g` of the half of `l'` are shielded from `l`; `f` is above `H - min(2/5, o)/4` with its place and its target, and so is `g`, or the rank of `g` is below the one of `l'`: over in time.
3. **`CutsHue`**, a condition on one state (and the fixed columns and colours): `CutsBare` (a field, so the containment holds by definition), and `pair`: neither 1 nor 2 applies to any two followers of the half of `l'`.  `cutsHue_of`: `CutsBare` is over in time, or it is `CutsHue` at the
   same time.
4. **Exactly two colours** (`CutsHue.goes_down`, `CutsHue.two_go_down`): in `CutsHue` with `l'` at its end and its target outside, **each** follower of the half of `l'` that is shielded from `l` is on `H` with its target below; and if its rank is below the one of `l'`, its target
   is at `H - o/4` or lower.  There are at least two such followers, and at most one of the two goes to a target above `H - o/4`.
5. **`cutsHue_rising`, `cutsHue_rising_two`**: from `Rising`, over in time, or a `Reunion` or `CutsHue`; with exactly two colours only `CutsHue`.
6. **The residual** (`cutsHue_over_or_home`): `cutsBare_over_or_home` with `CutsHue` in place of `CutsBare`.  It is contained in the old one (`CutsHueHome.bare`).

**What is smaller.**  In `CutsBare` with `l'` at its end and its target outside, a follower of the half of `l'` could be on its row, at rest or under way, and the followers on `H` could go to any lower targets.  With two colours no shielded follower is on its row now.  The states taken
out are over in time.  In an open run no state is over, so these are not states that are over already.  No run that reaches one of them is given, and it is not shown that one exists.

## Why

* **The followers of the half of `l'` obey only each other.**  While `l'` is at its end its half gets no call.  In a final view a follower `f` that is shielded from `l` keeps its height, or it takes the colour of `l'` for its own; then it is within `1/4` of the height `g + p` that it
  reads from `g`, and goes to this height at most, where `p` is the rank of `g` less the one of `l'` (`cutsHue_look`; it is `cutsBare_own` with the two leaders exchanged).  In the same way `g` reads `f + q`.  Neither `p` nor `q` is `0`.
* **On the row** (`CutsHueLevel`).  If `p, q ≤ -1`, then `f` stays `1` or more below `H`, since `g` is never above `H`.  If `p, q ≥ 1`, then `f ≤ H - 1 - q` and `g ≤ H`, or `f ≤ H - 1` and `g ≤ H - 1 - p`.  A look leads only from one to the other, since a target is at most `1/2` above
  the place (`cutsWay_span`).  So `f` is `1` or more below `H` when `l'` leaves: `CutsWayOut`.
* **Above the line** (`CutsHueWait`).  `f` is within `1/10` below `H`, so it would have to read `g` about `1` or more away from `H`.  That is above `H`, or excluded by the condition on `g`.  So `f` keeps its target until `l'` is at its own: `CutsWayLine`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where it is named.  *Eight* is `n8 : 8 ≤ n`.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* is `hE`, the number of epochs that is named in the last column.  *End* is `pl` (`l'` is at `(b', H)`).  *Out* is `P0` (the target of `l'` is outside, at the height
`H`).  *Off* is `p`, `o` (`l'` is at its end with its target outside).  *Pair* is `hf`, `hg`, `h1`, `h2`, `fg` (`f` and `g` are two followers of the half of `l'`, both shielded from `l`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`cutsHue_over_or_home`** | Duo, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs | PROVED: over in time, or `CutsHueHome` for one of the two leaders; `cutsHueHomeEpochs` |
| `CutsHueHome.bare`, `CutsHueBack.bare`, `CutsHueLeaves.bare` | `h`, the new residual | PROVED: contained in `CutsBareHome`, `CutsBareBack`, `CutsBareLeaves` |
| `cutsHueBack_of`, `cutsHueLeaves_of` | `h : CutsBareBack` (`CutsBareLeaves`) up to `T₁`, Open (no `ht`), Eight, Low, Epochs from `T₁` | PROVED: `CutsHueBack` (`CutsHueLeaves`); `1 + (1 + goneEpochs)` |
| **`cutsHue_rising_two`** | Open (no `ht`), Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, Epochs | PROVED: `CutsHue` at some `u`; `cutsHueRisingEpochs` |
| **`cutsHue_rising`** | Open (no `ht`), Eight, Low, `h : Rising` at `s`, Epochs | PROVED: `Reunion` or `CutsHue` at some `u`; `cutsHueRisingEpochs` |
| **`CutsHue.two_go_down`** | `h : CutsHue` at `t`, Duo, Eight, `h2` (exactly two colours), Off | PROVED, one state |
| **`CutsHue.goes_down`** | `h : CutsHue` at `t`, Duo, Eight, `h2` (exactly two colours), Off, `hf`, `h1` (`f` is in the half of `l'` and shielded from `l`) | PROVED, one state |
| `cutsHue_partner` | `h : CutsBare` at `t`, Duo, Eight, `h2`, Off, `f` | PROVED: another follower of the half of `l'` is shielded from `l` |
| `cutsHue_near` | `h : CutsBare` at `t`, Duo, Eight, `h2`, Off, `hg`, `hk`, `gk` (`g`, `k` are in the half of `l'`, and `g` is nearer to `b'`) | PROVED: `g` is shielded from `l` |
| `cutsHue_third`; `cutsHue_half` | `h2`, three robots with three colours; Duo, a follower | PROVED: contradiction; it is in one of the halves |
| **`cutsHue_of`** | `h : CutsBare` at `t`, Open (no `ht`), Eight, Low, Epochs | PROVED: `CutsHue` at `t`; `1 + (1 + goneEpochs)` |
| **`cutsHue_line_ends`** | Open (no `ht`), End at `s`, Out, Pair, `cf`, `cg` (neither has the colour of `l'`), `fH` (`f` is not above `H`, and above `H - min(2/5, o)/4`, with its target), `gH` (`g` and its target are not above `H`), `gs` (the rank of `g` is below the one of `l'`, or `g` is above `H - min(2/5, o)/4` with its target), Low, Epochs | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `CutsHueWait.next` | `S : CutsHueWait`, Open, Out, `aH` (the lower bound for `f` is less than `1/2` below `H`), Pair, `cf`, `cg` | PROVED, one event |
| **`cutsHue_low_ends`** | Open (no `ht`), End at `s`, Out, Pair, `S : CutsHueLevel` at `s`, `out : Outward` (`l` does not go in), Low, Epochs | PROVED: contradiction, so over in time; `1 + (1 + goneEpochs)` |
| `CutsHueLow.leaves` | `S : CutsHueLow`, Open, `hf`, Out, `h`, `m` (`l'` is outside at the height `H` with the target `P`) | PROVED: `CutsWayOut` |
| **`CutsHueLow.next`** | `S : CutsHueLow`, Open, End, Pair | PROVED, one event |
| **`cutsHue_look`**, `cutsHue_aim` | Open, End, `hi`, `h1`, `hj`, `h2`, `ji` (`i`, `j` are two followers of the half of `l'`, shielded from `l`), `hl` (`i` looks) | PROVED, one look |
| `cutsHue_one` | none | PROVED: a rank is `1` or more |
| `CutsHueLevel.moveF`, `CutsHueLevel.moveG` | `h : CutsHueLevel`, `b0`, `b1` (the part of the way is between `0` and `1`) | PROVED: numbers |
| `CutsHueLevel.lookF`, `CutsHueLevel.lookG` | `h : CutsHueLevel`, `u` (the target of the other one is at most `1/2` above it), `hx` (what `cutsHue_aim` gives) | PROVED: numbers |
| `CutsHueLevel.low` | `h : CutsHueLevel` | PROVED: numbers |
| `CutsHueLevel`, `CutsHueLow`, `CutsHueWait`, `CutsHue`, `CutsHueLeaves`, `CutsHueBack`, `CutsHueHome`, `cutsHueRisingEpochs`, `cutsHueHomeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  `CutsHueLow.next` and `CutsHueLow.leaves` follow `CutsBareLow.next` and `CutsBareLow.leaves`; `CutsHueWait.next` and `cutsHue_line_ends` follow `CutsWayWait.next`, `CutsWayWait.arrives` and `cutsWay_line_ends`, which ask for a follower that is shielded from
both leaders; section 6 follows section 6 of `SevenLastHomeOutCutsBare.lean` with the new state.  The files before this one are accepted and were not changed.

**Not covered here.**

* **`CutsHue`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  In `CutsHue` there are left:
  - `l'` at its end with an old target `o` outside, `0 < o ≤ 2/5`, an old target of a follower that does not fit, and no follower of the half of `l'` with the colour of `l'` (the rest of item (1)).  With exactly two colours all followers of the half of `l'` that are shielded from `l` are
    then under way down from `H`.  What blocks: they may be at one height below `H` at some moment; then a follower of the half of `l` that was called may read a final phase of a lower height and go up again, for `l` or for `l'`, so its level is not bounded; and after `l'` has left, all
    followers may be at one height when `l'` looks, and `l'` then reads a homecoming.  With three or more colours nothing is proved for two followers with a rank below and a rank above the one of `l'` (but 2 above), nor if fewer than two followers of the half of `l'` are shielded from `l`;
  - `l'` at its end with an old target inside, or straight down, while its half does not hold `H` (item (3));
  - `l'` at rest at its end, and an old target of a follower that does not fit;
  - `l'` strictly inside, with any target at most `2/5` outside, or not outside.

  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H` (`Sunk`); it is closed only together with the cases of 1 and 2.
* **A run that reaches `CutsBare` or `CutsHue`** (item (2)), or a proof that none does: neither is given.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task.
* **`Inside`**: taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `CutsHueBack` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `CutsHueHome` is stated for one only.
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

namespace SevenLastHomeOutCutsHue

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

/-! ## 1. Numbers: two followers that read the height of each other -/

section level

variable {H p q y a z d x β : ℝ}

/-- **The level of a pair in the half of `l'`**: `f` is at `y` with the target `a`, `g` at `z` with the target `d`.  In a final view `f` reads the height `z + p`, and `g` reads `y + q`; `p` and `q` have one sign.  In each case `f` is `1` or more below `H` with its target. -/
def CutsHueLevel (H p q y a z d : ℝ) : Prop :=
  ((p ≤ -1 ∧ q ≤ -1) ∧ (y ≤ H - 1 ∧ a ≤ H - 1) ∧ z ≤ H ∧ d ≤ H) ∨
    ((1 ≤ p ∧ 1 ≤ q) ∧ (((y ≤ H - 1 - q ∧ a ≤ H - 1 - q) ∧ z ≤ H ∧ d ≤ H) ∨ ((y ≤ H - 1 ∧ a ≤ H - 1) ∧ z ≤ H - 1 - p ∧ d ≤ H - 1 - p)))

theorem CutsHueLevel.low (h : CutsHueLevel H p q y a z d) : y ≤ H - 1 ∧ a ≤ H - 1 := by
  rcases h with ⟨-, h, -⟩ | ⟨⟨-, s2⟩, ⟨⟨k1, k2⟩, -⟩ | ⟨h, -⟩⟩
  · exact h
  · constructor <;> linarith
  · exact h

/-- `f` moves on its way. -/
theorem CutsHueLevel.moveF (h : CutsHueLevel H p q y a z d) (b0 : 0 ≤ β) (b1 : β ≤ 1) : CutsHueLevel H p q (y + β * (a - y)) a z d := by
  rcases h with ⟨s, ⟨k1, k2⟩, k⟩ | ⟨s, ⟨⟨k1, k2⟩, k⟩ | ⟨⟨k1, k2⟩, k⟩⟩
  · exact .inl ⟨s, ⟨cutsBare_mix b0 b1 k1 k2, k2⟩, k⟩
  · exact .inr ⟨s, .inl ⟨⟨cutsBare_mix b0 b1 k1 k2, k2⟩, k⟩⟩
  · exact .inr ⟨s, .inr ⟨⟨cutsBare_mix b0 b1 k1 k2, k2⟩, k⟩⟩

/-- `g` moves on its way. -/
theorem CutsHueLevel.moveG (h : CutsHueLevel H p q y a z d) (b0 : 0 ≤ β) (b1 : β ≤ 1) : CutsHueLevel H p q y a (z + β * (d - z)) d := by
  rcases h with ⟨s, k, k1, k2⟩ | ⟨s, ⟨k, k1, k2⟩ | ⟨k, k1, k2⟩⟩
  · exact .inl ⟨s, k, cutsBare_mix b0 b1 k1 k2, k2⟩
  · exact .inr ⟨s, .inl ⟨k, cutsBare_mix b0 b1 k1 k2, k2⟩⟩
  · exact .inr ⟨s, .inr ⟨k, cutsBare_mix b0 b1 k1 k2, k2⟩⟩

/-- `f` looks: it does not go up, or it is within `1/4` of the height that it reads, and goes no higher than this height. -/
theorem CutsHueLevel.lookF (h : CutsHueLevel H p q y a z d) (u : d ≤ z + 1 / 2) (hx : x ≤ y ∨ (|y - (z + p)| ≤ 1 / 4 ∧ x ≤ z + p)) : CutsHueLevel H p q y x z d := by
  rcases hx with hx | ⟨w, hx⟩
  · rcases h with ⟨s, ⟨k1, k2⟩, k⟩ | ⟨s, ⟨⟨k1, k2⟩, k⟩ | ⟨⟨k1, k2⟩, k⟩⟩
    · exact .inl ⟨s, ⟨k1, hx.trans k1⟩, k⟩
    · exact .inr ⟨s, .inl ⟨⟨k1, hx.trans k1⟩, k⟩⟩
    · exact .inr ⟨s, .inr ⟨⟨k1, hx.trans k1⟩, k⟩⟩
  obtain ⟨w1, w2⟩ := abs_le.1 w
  rcases h with ⟨s, ⟨k1, k2⟩, k3, k4⟩ | ⟨s, ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨⟨k1, k2⟩, k3, k4⟩⟩ <;> obtain ⟨s1, s2⟩ := id s
  · exact .inl ⟨s, ⟨k1, by linarith⟩, k3, k4⟩
  · exact .inr ⟨s, .inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  · exact .inr ⟨s, .inr ⟨⟨k1, by linarith⟩, k3, k4⟩⟩

/-- `g` looks, in the same way. -/
theorem CutsHueLevel.lookG (h : CutsHueLevel H p q y a z d) (u : a ≤ y + 1 / 2) (hx : x ≤ z ∨ (|z - (y + q)| ≤ 1 / 4 ∧ x ≤ y + q)) : CutsHueLevel H p q y a z x := by
  rcases hx with hx | ⟨w, hx⟩
  · rcases h with ⟨s, k, k1, k2⟩ | ⟨s, ⟨k, k1, k2⟩ | ⟨k, k1, k2⟩⟩
    · exact .inl ⟨s, k, k1, hx.trans k1⟩
    · exact .inr ⟨s, .inl ⟨k, k1, hx.trans k1⟩⟩
    · exact .inr ⟨s, .inr ⟨k, k1, hx.trans k1⟩⟩
  obtain ⟨w1, w2⟩ := abs_le.1 w
  rcases h with ⟨s, ⟨k1, k2⟩, k3, k4⟩ | ⟨s, ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨⟨k1, k2⟩, k3, k4⟩⟩ <;> obtain ⟨s1, s2⟩ := id s
  · exact .inl ⟨s, ⟨k1, k2⟩, k3, by linarith⟩
  · exact .inr ⟨s, .inl ⟨⟨k1, k2⟩, k3, by linarith⟩⟩
  · exact .inr ⟨s, .inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

end level

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B X a : ℝ} {P : ℝ × ℝ}

/-! ## 2. Looks of the half of `l'`, while `l'` waits at its end -/

theorem cutsHue_one (w : SepWorld) (i : Fin w.1.n) : 1 ≤ cutsBareRank w i := by
  unfold cutsBareRank
  exact_mod_cast rk_pos (mem_palette w.1.col i)

/-- **One look of a follower `i` of the half of `l'`**, while `l'` is at its end, beside another follower `j` of this half, both shielded from `l`: it keeps its height; or it is within `1/4` of the height that it reads from `j` with the colour of `l'` as its own, and it does not go up, or
no higher than this height.  Nothing is asked of the half of `l`. -/
theorem cutsHue_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hi : InHalf r α c b' i) (h1 : CutsRestShield r α c b l i) (hj : InHalf r α c b' j)
    (h2 : CutsRestShield r α c b l j) (ji : j ≠ i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (|(plc r α c t i).2 - ((plc r α c t j).2 + (cutsBareRank w j - cutsBareRank w l'))| ≤ 1 / 4 ∧
      ((tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨ (tgt r α c (t + 1) i).2 ≤ (plc r α c t j).2 + (cutsBareRank w j - cutsBareRank w l'))) := by
  rcases cutsRest_look O ht pl hi hl with h | ⟨tm, home⟩
  · exact .inl (by rw [h])
  rcases cutsBare_own O.duo.symm tm home hi h1 hl with h | ⟨R, -, own, others, β, s, b0, b1, ez, -, s1⟩
  · exact .inl h
  have eR := others j hj h2 ji
  have eR' : R = (plc r α c t j).2 + (cutsBareRank w j - cutsBareRank w l') := by linarith
  rw [← eR']
  refine .inr ⟨own, ?_⟩
  rw [ez]
  rcases le_or_gt (plc r α c t i).2 R with k | k
  · exact .inr (cutsBare_mix b0 b1 k (by linarith))
  · exact .inl (cutsBare_mix b0 b1 le_rfl (by linarith))

/-- The same look, as a bound from above. -/
theorem cutsHue_aim (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hi : InHalf r α c b' i) (h1 : CutsRestShield r α c b l i) (hj : InHalf r α c b' j)
    (h2 : CutsRestShield r α c b l j) (ji : j ≠ i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨ (|(plc r α c t i).2 - ((plc r α c t j).2 + (cutsBareRank w j - cutsBareRank w l'))| ≤ 1 / 4 ∧
      (tgt r α c (t + 1) i).2 ≤ (plc r α c t j).2 + (cutsBareRank w j - cutsBareRank w l')) := by
  rcases cutsHue_look O ht pl hi h1 hj h2 ji hl with h | ⟨h, h' | h'⟩
  · exact .inl h.le
  · exact .inl h'
  · exact .inr ⟨h, h'⟩

/-! ## 3. A follower of the half of `l'` that is on its row -/

/-- **The low state in the half of `l'`**: the level of the pair `f`, `g`, so `f` is `1` or more below `H` with its target; and `l` does not go in. -/
structure CutsHueLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l l' f g : Fin w.1.n) (t : ℕ) : Prop where
  level : CutsHueLevel H (cutsBareRank w g - cutsBareRank w l') (cutsBareRank w f - cutsBareRank w l') (plc r α c t f).2 (tgt r α c t f).2 (plc r α c t g).2 (tgt r α c t g).2
  out : Outward r α c b l t

/-- **One event in the low state**, while `l'` is at its end. -/
theorem CutsHueLow.next (S : CutsHueLow r α c b H l l' f g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hf : InHalf r α c b' f) (hg : InHalf r α c b' g)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b l g) (fg : f ≠ g) : CutsHueLow r α c b H l l' f g (t + 1) := by
  have D := O.duo
  have nh : ¬ ∃ X, HomeX (plc r α c t) X := fun ⟨X, hX⟩ => by
    have a1 := hX.1 f (D.inner t hf.1)
    have a2 := (hX.2.1 b' l' (D.lead' t)).2
    rw [pl] at a2
    simp only [offs_base D.b0'] at a2
    linarith [S.level.low.1]
  refine ⟨?_, cutsRest_outward S.out D nh⟩
  -- first `f`, for any target of `g` that is at most `1/2` above its place
  have stepF : ∀ {y}, y ≤ (plc r α c t g).2 + 1 / 2 → CutsHueLevel H (cutsBareRank w g - cutsBareRank w l') (cutsBareRank w f - cutsBareRank w l') (plc r α c t f).2 (tgt r α c t f).2 (plc r α c t g).2 y →
      CutsHueLevel H (cutsBareRank w g - cutsBareRank w l') (cutsBareRank w f - cutsBareRank w l') (plc r α c (t + 1) f).2 (tgt r α c (t + 1) f).2 (plc r α c t g).2 y := fun u h => by
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
      rw [e2, k]; exact h.moveF b0 b1
    · rw [e1]; exact h.lookF u (cutsHue_aim O ht pl hf h1 hg h2 fg.symm hl)
  rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    rw [e2, k]; exact (stepF (cutsWay_span O hg.1 t ht).1 S.level).moveG b0 b1
  · have := stepF (cutsWay_look O ht hg.1 hl).1 (S.level.lookG (cutsWay_span O hf.1 t ht).1 (cutsHue_aim O ht pl hg h2 hf h1 fg hl))
    rwa [show plc r α c (t + 1) g = plc r α c t g by rw [e1]]

/-- In the low state with `l'` outside at the height `H` no homecoming can come. -/
theorem CutsHueLow.leaves (S : CutsHueLow r α c b H l l' f g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : InHalf r α c b' f) (P0 : 0 < offs b' P.1 ∧ P.2 = H)
    (h : 0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H) (m : tgt r α c t l' = P) : ∃ a, CutsWayOut r α c b b' a (H - 1) l l' f t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨k1, k2⟩ := cutsWay_span O hf.1 t ht
  refine ⟨min (plc r α c t f).2 (tgt r α c t f).2, ⟨h.1, by rw [m]; exact P0.1⟩, ⟨min_le_left _ _, min_le_right _ _⟩, ?_, .inl ⟨⟨S.level.low, S.out⟩, ?_, ?_⟩⟩
  · rcases min_choice (plc r α c t f).2 (tgt r α c t f).2 with h | h <;> rw [h] <;> constructor <;> linarith
  · rw [h.2]; linarith
  · rw [m, P0.2]; linarith

/-- **`l'` exactly at its end with an old target outside, level with `H`; two followers of its half are shielded from `l` and in the level `CutsHueLevel`** (so one of them is `1` or more below `H`, at rest or under way); `l` does not go in: over in time.  Nothing is asked of the other
followers. -/
theorem cutsHue_low_ends (O : Opn r α c e b b' l l' T) (pl : plc r α c s l' = (b', H)) (P0 : 0 < offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 = H) (hf : InHalf r α c b' f) (hg : InHalf r α c b' g)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b l g) (fg : f ≠ g)
    (S : CutsHueLevel H (cutsBareRank w g - cutsBareRank w l') (cutsBareRank w f - cutsBareRank w l') (plc r α c s f).2 (tgt r α c s f).2 (plc r α c s g).2 (tgt r α c s g).2) (out : Outward r α c b l s) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False :=
  cutsBare_wait_ends (g := f) (v := f) (i := f) (S := fun t => CutsHueLow r α c b H l l' f g t) O hf.1 hf.1 hf.1 ⟨pl, rfl, by rw [P0.2, pl]⟩ P0 ⟨S, out⟩
    (fun _ ht W S => S.next O ht W.place hf hg h1 h2 fg) (fun _ ht h m S => .inr (.inl (S.leaves O ht hf P0 h m))) hB hN hJ hE

/-! ## 4. A follower of the half of `l'` that stays above the home line -/

/-- **Until `l'` looks**: it has the target `P`, and is at its end `(b', H)`, or outside at the height `H`; `f` is between `a` and `H` with its target; `g` is not above `H` with its target, and its rank is below the one of `l'`, or it is not below `a` with its target. -/
structure CutsHueWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H a : ℝ) (l' f g : Fin w.1.n) (P : ℝ × ℝ) (t : ℕ) : Prop where
  aim : tgt r α c t l' = P
  place : plc r α c t l' = (b', H) ∨ (0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H)
  low : a ≤ (plc r α c t f).2 ∧ a ≤ (tgt r α c t f).2
  top : (plc r α c t f).2 ≤ H ∧ (tgt r α c t f).2 ≤ H
  other : (plc r α c t g).2 ≤ H ∧ (tgt r α c t g).2 ≤ H
  side : cutsBareRank w g + 1 ≤ cutsBareRank w l' ∨ (a ≤ (plc r α c t g).2 ∧ a ≤ (tgt r α c t g).2)

/-- **One event**: the state lasts, or `l'` is at `P`. -/
theorem CutsHueWait.next (S : CutsHueWait r α c b' H a l' f g P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (P0 : 0 < offs b' P.1 ∧ P.2 = H) (aH : H - 1 / 2 < a) (hf : InHalf r α c b' f)
    (hg : InHalf r α c b' g) (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b l g) (fg : f ≠ g) (cf : w.1.col f ≠ w.1.col l') (cg : w.1.col g ≠ w.1.col l') :
    plc r α c t l' = P ∨ CutsHueWait r α c b' H a l' f g P (t + 1) := by
  have D := O.duo
  obtain ⟨l1, l2⟩ := S.low
  obtain ⟨t1, t2⟩ := S.top
  obtain ⟨o1, o2⟩ := S.other
  -- the target of `f` stays
  obtain ⟨γ, ⟨g0, g1⟩, ef, ef'⟩ : ∃ β, (0 ≤ β ∧ β ≤ 1) ∧ (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) ∧ (tgt r α c (t + 1) f).2 = (tgt r α c t f).2 := by
    rcases S.place with p | ⟨p, -⟩
    · rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · exact ⟨β, ⟨b0, b1⟩, by rw [e1]; rfl, by rw [e2]⟩
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [e1]; ring, ?_⟩
        rcases cutsHue_look O ht p hf h1 hg h2 fg.symm hl with h | ⟨h, -⟩
        · rw [h, e0]
        exfalso
        obtain ⟨w1, w2⟩ := abs_le.1 h
        rcases cutsBare_rank w g l' with k | k | k
        · exact cg k
        · linarith
        · rcases S.side with k' | ⟨k', -⟩ <;> linarith
    · exact cutsWay_frozen O ht hf.1 p
  -- `g` keeps its target too, or it has a new one that is not above `H`, and its rank is below the one of `l'`
  have hg' : ((plc r α c (t + 1) g).2 ≤ H ∧ (tgt r α c (t + 1) g).2 ≤ H) ∧ (cutsBareRank w g + 1 ≤ cutsBareRank w l' ∨ (a ≤ (plc r α c (t + 1) g).2 ∧ a ≤ (tgt r α c (t + 1) g).2)) := by
    have keep : (∃ β, (0 ≤ β ∧ β ≤ 1) ∧ (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) ∧ (tgt r α c (t + 1) g).2 = (tgt r α c t g).2) →
        ((plc r α c (t + 1) g).2 ≤ H ∧ (tgt r α c (t + 1) g).2 ≤ H) ∧ (cutsBareRank w g + 1 ≤ cutsBareRank w l' ∨ (a ≤ (plc r α c (t + 1) g).2 ∧ a ≤ (tgt r α c (t + 1) g).2)) := by
      rintro ⟨β, ⟨b0, b1⟩, e1, e2⟩
      rw [e1, e2]
      exact ⟨⟨cutsBare_mix b0 b1 o1 o2, o2⟩, S.side.imp id fun ⟨k1, k2⟩ => ⟨SevenLastBadInside.mix_ge b0 b1 k1 k2, k2⟩⟩
    rcases S.place with p | ⟨p, -⟩
    · rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · exact keep ⟨β, ⟨b0, b1⟩, by rw [e1]; rfl, by rw [e2]⟩
      · rcases cutsHue_look O ht p hg h2 hf h1 fg hl with h | ⟨h, h'⟩
        · exact keep ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [e1]; ring, by rw [h, e0]⟩
        obtain ⟨w1, w2⟩ := abs_le.1 h
        rcases cutsBare_rank w f l' with k | k | k
        · exact absurd k cf
        · rcases S.side with k' | ⟨k', -⟩
          · rw [e1]
            exact ⟨⟨o1, by rcases h' with h' | h' <;> linarith⟩, .inl k'⟩
          · exfalso; linarith
        · exfalso; linarith
    · exact keep (cutsWay_frozen O ht hg.1 p)
  have move : plc r α c t l' = P ∨ (tgt r α c (t + 1) l' = P ∧ (plc r α c (t + 1) l' = (b', H) ∨ (0 < offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 = H))) := by
    rcases S.place with p | ⟨p, p'⟩
    · obtain ⟨m1, m2 | ⟨m2, m3, m4⟩⟩ := cutsRest_leave D p S.aim ⟨P0.1, P0.2.le⟩
      · exact .inr ⟨m1, .inl m2⟩
      · exact .inr ⟨m1, .inr ⟨m2, le_antisymm m4 (P0.2 ▸ m3)⟩⟩
    · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
      · refine .inr ⟨e2.trans S.aim, .inr ?_⟩
        rw [e1, S.aim]
        refine ⟨?_, ?_⟩
        · show 0 < offs b' (_ + β * (_ - _))
          rw [offs_mix D.b0']; exact SevenGoodForever.lt_mix b0 b1 p P0.1
        · show (plc r α c t l').2 + β * (P.2 - (plc r α c t l').2) = H
          rw [p', P0.2]; ring
      · exact .inl (e0.symm.trans S.aim)
  rcases move with h | ⟨m1, m2⟩
  · exact .inl h
  refine .inr ⟨m1, m2, ?_, ?_, hg'.1, hg'.2⟩
  · rw [ef, ef']; exact ⟨SevenLastBadInside.mix_ge g0 g1 l1 l2, l2⟩
  · rw [ef, ef']; exact ⟨cutsBare_mix g0 g1 t1 t2, t2⟩

/-- **`l'` exactly at its end with an old target outside, level with `H`; two followers `f`, `g` of its half are shielded from `l` and do not have the colour of `l'`; `f` is above the height of the homecoming that `l'` can read at its target, with its place and its target; and so is `g`, or its
rank is below the one of `l'`**: over in time. -/
theorem cutsHue_line_ends (O : Opn r α c e b b' l l' T) (pl : plc r α c s l' = (b', H)) (P0 : 0 < offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 = H) (hf : InHalf r α c b' f) (hg : InHalf r α c b' g)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b l g) (fg : f ≠ g) (cf : w.1.col f ≠ w.1.col l') (cg : w.1.col g ≠ w.1.col l')
    (fH : ((plc r α c s f).2 ≤ H ∧ (tgt r α c s f).2 ≤ H) ∧ H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < (plc r α c s f).2 ∧ H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < (tgt r α c s f).2)
    (gH : (plc r α c s g).2 ≤ H ∧ (tgt r α c s g).2 ≤ H)
    (gs : cutsBareRank w g + 1 ≤ cutsBareRank w l' ∨ (H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < (plc r α c s g).2 ∧ H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < (tgt r α c s g).2))
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨a, La, a1, a2⟩ : ∃ a, H - min (2 / 5) (offs b' (tgt r α c s l').1) / 4 < a ∧ (a ≤ (plc r α c s f).2 ∧ a ≤ (tgt r α c s f).2) ∧
      (cutsBareRank w g + 1 ≤ cutsBareRank w l' ∨ (a ≤ (plc r α c s g).2 ∧ a ≤ (tgt r α c s g).2)) := by
    rcases gs with k | ⟨k1, k2⟩
    · exact ⟨_, lt_min fH.2.1 fH.2.2, ⟨min_le_left _ _, min_le_right _ _⟩, .inl k⟩
    · exact ⟨_, lt_min (lt_min fH.2.1 fH.2.2) (lt_min k1 k2), ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩,
        .inr ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩⟩
  have aH : H - 1 / 2 < a := by linarith [min_le_left (2 / 5) (offs b' (tgt r α c s l').1)]
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → t ≤ T → CutsHueWait r α c b' H a l' f g (tgt r α c s l') t ∨ ∃ τ ≤ t, plc r α c τ l' = tgt r α c s l' ∧ CutsHueWait r α c b' H a l' f g (tgt r α c s l') τ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨rfl, .inl pl, a1, fH.1, gH, a2⟩
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with k | ⟨τ, k1, k2⟩
      · rcases k.next O (by omega) P0 aH hf hg h1 h2 fg cf cg with k' | k'
        · exact .inr ⟨t, by omega, k', k⟩
        · exact .inl k'
      · exact .inr ⟨τ, by omega, k2⟩
  obtain ⟨τ, h3, h4, S⟩ : ∃ τ ≤ u, plc r α c τ l' = tgt r α c s l' ∧ CutsHueWait r α c b' H a l' f g (tgt r α c s l') τ := by
    rcases all x x1 (by omega) with h | ⟨τ, k1, k2⟩
    · exact ⟨x, by omega, x3, h⟩
    · exact ⟨τ, by omega, k2⟩
  have K : CutsWayLine r α c b' a l' f τ := by
    refine ⟨by rw [h4, S.aim]; exact ⟨P0.1, P0.1⟩, S.low, ?_⟩
    rw [h4, S.aim, P0.2]
    constructor <;> linarith
  exact K.ends O hf.1 hB hN hJ (epochs_earlier h3 hE)

/-! ## 5. The cut of `CutsBare` -/

/-- **The residual of `CutsBare`, a condition on one state** (and on the columns and colours, which never change): `CutsBare`; and if `l'` is exactly at its end with its target outside, then for any two followers `f`, `g` of its half that are shielded from `l`:
* if both ranks are below the one of `l'`, or both above it, then `f` is on `H` (and not on its row);
* if the rank of `g` is below the one of `l'`, or the target of `g` is above the height of the homecoming that `l'` can read at its target, then the target of `f` is not above this height. -/
structure CutsHue (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  bare : CutsBare r α c b b' l l' H t
  pair : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ∀ f g, InHalf r α c b' f → InHalf r α c b' g → f ≠ g → CutsRestShield r α c b l f → CutsRestShield r α c b l g →
    (((cutsBareRank w f + 1 ≤ cutsBareRank w l' ∧ cutsBareRank w g + 1 ≤ cutsBareRank w l') ∨ (cutsBareRank w l' + 1 ≤ cutsBareRank w f ∧ cutsBareRank w l' + 1 ≤ cutsBareRank w g)) → (plc r α c t f).2 = H) ∧
    ((cutsBareRank w g + 1 ≤ cutsBareRank w l' ∨ H - offs b' (tgt r α c t l').1 / 4 < (tgt r α c t g).2) → (tgt r α c t f).2 ≤ H - offs b' (tgt r α c t l').1 / 4)

/-- **`CutsBare` is over in time, or it is `CutsHue`** at the same time. -/
theorem cutsHue_of (h : CutsBare r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) t T) :
    CutsHue r α c b b' l l' H t := by
  have D := O.duo
  have hT := epochs_le hE
  have R := h.down.way.rest
  refine ⟨h, fun p o f g hf hg fg h1 h2 => ?_⟩
  have q := course_level R.last.ends.cuts.course D p o
  have out : Outward r α c b l t := fun h0 => by
    rw [R.last.ends.cuts.spoilt.rest.1, offs_base D.b0] at h0
    exact absurd h0 (lt_irrefl _)
  have aim := h.down.way.aim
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
  have one := cutsHue_one w l'
  have f1 := cutsHue_one w f
  have g1 := cutsHue_one w g
  constructor
  · intro side
    refine (cutsRest_place R.last D n8 p hf).resolve_right fun k => ?_
    obtain ⟨k1, k2⟩ := onRow hf k
    refine cutsHue_low_ends O p ⟨o, q⟩ hf hg h1 h2 fg ?_ out hB hN hJ hE
    rcases side with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · exact .inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, top hg h2⟩
    · exact .inr ⟨⟨by linarith, by linarith⟩, .inl ⟨⟨by linarith, by linarith⟩, top hg h2⟩⟩
  · intro side
    by_contra k
    have k := not_le.1 k
    -- a follower with such a target is on `H`
    have high : ∀ {i}, InHalf r α c b' i → H - offs b' (tgt r α c t l').1 / 4 < (tgt r α c t i).2 → (plc r α c t i).2 = H := fun {i} hi k => by
      refine (cutsRest_place R.last D n8 p hi).resolve_right fun k' => ?_
      have := cutsHue_one w i
      linarith [(onRow hi k').2]
    refine cutsHue_line_ends O p ⟨o, q⟩ hf hg h1 h2 fg (h.hue p o f hf) (h.hue p o g hg) ⟨top hf h1, ?_, ?_⟩ (top hg h2) (side.imp id fun k' => ⟨?_, ?_⟩) hB hN hJ (epochs_fewer hE (by omega))
    all_goals rw [min_eq_right aim]
    · rw [high hf k]; linarith
    · exact k
    · rw [high hg k']; linarith
    · exact k'

/-- With exactly two colours no three robots have three colours. -/
theorem cutsHue_third (h2 : (palette w.1.col).card = 2) (ij : w.1.col i ≠ w.1.col j) (ik : w.1.col i ≠ w.1.col k) (jk : w.1.col j ≠ w.1.col k) : False := by
  have := Finset.two_lt_card.2 ⟨_, mem_palette w.1.col i, _, mem_palette w.1.col j, _, mem_palette w.1.col k, ij, ik, jk⟩
  omega

/-- Each follower is in one of the two halves. -/
theorem cutsHue_half (D : Duo r α c e b b' l l') (hf : Fo r α c f) : InHalf r α c b f ∨ InHalf r α c b' f := by
  have e' : b' = -b := by
    rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2 <;> first | exact absurd (h1.trans h2.symm) D.ne | linarith
  have : Own b (plc r α c 0 f).1 ∨ Own b' (plc r α c 0 f).1 := by
    unfold Own
    rw [e']
    rcases le_total 0 ((plc r α c 0 f).1 * b) with h | h
    · exact .inl h
    · exact .inr (by linarith)
  exact this.imp (fun h => ⟨hf, h⟩) fun h => ⟨hf, h⟩

/-- **With exactly two colours, a follower `g` of the half of `l'` that is not the farthest one is shielded from `l`**, in `CutsBare` with `l'` at its end and its target outside. -/
theorem cutsHue_near (h : CutsBare r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1)
    (hg : InHalf r α c b' g) (hk : InHalf r α c b' k) (gk : |(plc r α c 0 g).1 - b'| < |(plc r α c 0 k).1 - b'|) : CutsRestShield r α c b l g := by
  by_cases hc : w.1.col k = w.1.col l
  · exact ⟨k, (cutsBare_ne gk).symm, hk.1, hc, cutsBare_turn D.symm hg.1 hk.1 gk⟩
  have ck := h.hue p o k hk
  have cl : w.1.col l' = w.1.col l := by_contra fun h => cutsHue_third h2 ck hc h
  obtain ⟨-, -, ⟨u, v, hu, hv, ne⟩, -, -⟩ := cutsBare_ready h.down.way D n8 p o
  obtain ⟨j, hj, cj⟩ : ∃ j, Fo r α c j ∧ w.1.col j = w.1.col l := by
    by_cases cu : w.1.col u = w.1.col l
    · exact ⟨u, hu, cu⟩
    · exact ⟨v, hv, by_contra fun cv => cutsHue_third h2 ne cu cv⟩
  exact cutsRest_shield D ((cutsHue_half D hj).resolve_right fun h' => h.hue p o j h' (cj.trans cl.symm)) cj hg

/-- **With exactly two colours, beside each robot there is another follower of the half of `l'` that is shielded from `l`**, in the same case. -/
theorem cutsHue_partner (h : CutsBare r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1)
    (f : Fin w.1.n) : ∃ g, InHalf r α c b' g ∧ f ≠ g ∧ CutsRestShield r α c b l g := by
  obtain ⟨tm, -⟩ := cutsBare_ready h.down.way D n8 p o
  obtain ⟨u, v, k, ⟨hu, hv, hk⟩, a1, a2⟩ := cutsDown_three D.symm n8 tm
  by_cases fu : f = u
  · exact ⟨v, hv, by rw [fu]; exact cutsBare_ne a1, cutsHue_near h D n8 h2 p o hv hk a2⟩
  · exact ⟨u, hu, fu, cutsHue_near h D n8 h2 p o hu hv a1⟩

/-- **With exactly two colours, in `CutsHue` with `l'` at its end and its target outside, each follower of the half of `l'` that is shielded from `l` goes down from `H`**; and if its rank is below the one of `l'`, it goes to the height of the homecoming that `l'` can read at its target, or
lower. -/
theorem CutsHue.goes_down (h : CutsHue r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (p : plc r α c t l' = (b', H))
    (o : 0 < offs b' (tgt r α c t l').1) (hf : InHalf r α c b' f) (h1 : CutsRestShield r α c b l f) :
    ((plc r α c t f).2 = H ∧ (tgt r α c t f).2 < H) ∧ (cutsBareRank w f + 1 ≤ cutsBareRank w l' → (tgt r α c t f).2 ≤ H - offs b' (tgt r α c t l').1 / 4) := by
  obtain ⟨g, hg, fg, h3⟩ := cutsHue_partner h.bare D n8 h2 p o f
  obtain ⟨k1, k2⟩ := h.pair p o f g hf hg fg h1 h3
  have e' := cutsBare_same (h.bare.one_hue h2 p o hf hg).1
  rw [← e'] at k1 k2
  have fH := k1 (by
    rcases cutsBare_rank w f l' with k | k | k
    · exact absurd k (h.bare.hue p o f hf)
    · exact .inl ⟨k, k⟩
    · exact .inr ⟨k, k⟩)
  exact ⟨⟨fH, h.bare.down.way.rest.high p o f hf h1 fH⟩, fun k => k2 (.inl k)⟩

/-- **There are at least two such followers**, and one of them goes to the height of the homecoming that `l'` can read at its target, or lower. -/
theorem CutsHue.two_go_down (h : CutsHue r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (p : plc r α c t l' = (b', H))
    (o : 0 < offs b' (tgt r α c t l').1) : ∃ f g, (InHalf r α c b' f ∧ InHalf r α c b' g ∧ f ≠ g) ∧ ((plc r α c t f).2 = H ∧ (tgt r α c t f).2 ≤ H - offs b' (tgt r α c t l').1 / 4) ∧
      (plc r α c t g).2 = H ∧ (tgt r α c t g).2 < H := by
  obtain ⟨f, hf, -, h1⟩ := cutsHue_partner h.bare D n8 h2 p o l
  obtain ⟨g, hg, fg, h3⟩ := cutsHue_partner h.bare D n8 h2 p o f
  obtain ⟨⟨f1, f2⟩, -⟩ := h.goes_down D n8 h2 p o hf h1
  obtain ⟨⟨g1, g2⟩, -⟩ := h.goes_down D n8 h2 p o hg h3
  rcases le_or_gt (tgt r α c t g).2 (H - offs b' (tgt r α c t l').1 / 4) with k | k
  · exact ⟨g, f, ⟨hg, hf, fg.symm⟩, ⟨g1, k⟩, f1, f2⟩
  · exact ⟨f, g, ⟨hf, hg, fg⟩, ⟨f1, (h.pair p o f g hf hg fg h1 h3).2 (.inr k)⟩, g1, g2⟩

/-- The epochs of `cutsHue_rising`. -/
@[irreducible] def cutsHueRisingEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsBareRisingEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **From `Rising`: over in time, or a `Reunion`, or `CutsHue`.** -/
theorem cutsHue_rising (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsHueRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ CutsHue r α c b b' l l' H u) := by
  unfold cutsHueRisingEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, h1, h2, h3⟩ := cutsBare_rising (O.mono h0) n8 hB hN hJ h hE₁
  exact ⟨u, h1, h2.trans h0, h3.imp id fun h3 => cutsHue_of h3 O n8 hB hN hJ (epochs_earlier h2 hE₂)⟩

/-- **With exactly two colours only `CutsHue` is left.** -/
theorem cutsHue_rising_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsHueRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ CutsHue r α c b b' l l' H u := by
  obtain ⟨u, h1, h3, ⟨X, h4⟩ | h4⟩ := cutsHue_rising O n8 hB hN hJ h hE
  · have := h4.apart.three h.hues
    omega
  · exact ⟨u, h1, h3, h4⟩

/-! ## 6. The residual of case B with both leaders home -/

/-- **`CutsBareLeaves` with `CutsHue` in place of `CutsBare`.** -/
def CutsHueLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ CutsHue r α c b b' l l' H τ)))

/-- `CutsHueLeaves` is contained in `CutsBareLeaves`. -/
theorem CutsHueLeaves.bare (h : CutsHueLeaves r α c b b' l l' H s T) : CutsBareLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => k.bare⟩⟩

/-- `CutsBareLeaves` up to `T₁`, and `1 + (1 + goneEpochs)` more: `CutsHueLeaves`. -/
theorem cutsHueLeaves_of (h : CutsBareLeaves r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsHueLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · exact .inr ⟨τ, a1, a2.trans h0, a3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => cutsHue_of k O n8 hB hN hJ (epochs_earlier a2 hE)⟩⟩

/-- **`CutsBareBack` with `CutsHueLeaves` in place of `CutsBareLeaves`.** -/
structure CutsHueBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutsHueLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `CutsHueBack` is contained in `CutsBareBack`. -/
theorem CutsHueBack.bare (h : CutsHueBack r α c b b' l l' X t T) : CutsBareBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.bare⟩⟩, k'⟩) id⟩

/-- `CutsBareBack` up to `T₁`, and `1 + (1 + goneEpochs)` more: `CutsHueBack`. -/
theorem cutsHueBack_of (h : CutsBareBack r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsHueBack r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, k⟩, k'⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, k2⟩
  · exact .inl ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutsHueLeaves_of a3 O n8 hB hN hJ hE⟩⟩, k'⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `CutsHueBack`, or `InLess` as it is. -/
def CutsHueHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (CutsHueBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`CutsHueHome` is contained in `CutsBareHome`**, the residual of task 8028. -/
theorem CutsHueHome.bare (h : CutsHueHome r α c b b' l l' t T) : CutsBareHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsHueBack.bare id⟩

/-- The epochs of `cutsHue_over_or_home`. -/
def cutsHueHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsBareHomeEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `CutsHueHome` for one of the leaders.  This is `cutsBare_over_or_home` with `CutsHue` in place of `CutsBare`. -/
theorem cutsHue_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (cutsHueHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ CutsHueHome r α c b b' l l' t T ∨ CutsHueHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold cutsHueHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases cutsBare_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => cutsHueBack_of h O n8 hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => cutsHueBack_of h O.symm n8 hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsHue
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
