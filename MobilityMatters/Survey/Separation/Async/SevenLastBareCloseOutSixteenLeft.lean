module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareCloseOutSixteen

@[expose] public section

/-!
# Even teams: `BareCloseOutSixteenRest`, where the other leader is

Hub task 8104, after 8087 (`SevenLastBareCloseOutSixteen.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (2), the case that is left for `n ≥ 16`, gets a smaller residual that says where `l` or its target is; it is not closed, and no run that is never over is
given.  Item (1), `n = 8..14` without twins on their row, and item (3), whether a run reaches the case, are open.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns `b` (of `l`) and `b'` (of `l'`), the target of `l'` is outside, and `X` is a level that is read at `t`.  *Twins* at `h` are two free followers of the half of `l'`, of one
colour, that rest at `h`.  In `BareCloseOutSixteenRest` twins on their row have the colour of `l'`, `l` has a smaller one, and `l'` is more than `1/2` and at most `3/4` above them.

## Results

1. **`l` high above the twins** (`BareCloseOutSixteenLeftHigh`): place and target of `l` are more than `3/4` above them, wherever they are; and the follower with the colour of the twins that is closest to `b` is in the half of `l`, or it is a twin.  With side conditions
   that hold in `BareCloseOutSixteenRest` when the twins are on their row and no target of a follower is above its place.
2. **From such a state the start is over in time** (`over_of_bareCloseOutSixteenLeftHeld`), two colours, every even `n ≥ 8`, from the state at `t` only.  The leaders never both come to the home line of the twins.
3. **So `BareCloseOutSixteenRest` is over in time or it is `BareCloseOutSixteenLeftRest`** (`over_or_bareCloseOutSixteenLeftRest`), a condition on one state.  In it, for twins on their row (`BareCloseOutSixteenLeftRest.lead`): `l` is at most `3/4` above them, or its target
   is, or a follower that is not in the half of `l`, and no twin, is the closest one to `b` with their colour.
4. **Two colours, `n ≥ 16`** (`BareCloseOutSixteenLeftRest.sixteen`).  `l` is at `X - 5/2` or higher.  It is exactly there, or at `X - 3/2` or higher, or a follower of the half of `l'` is at `X - 9/4`.  And for all twins of the second colour at `X - 5/2`: `l` or its target
   is at `X - 7/4` or lower, or there is a follower as at the end of 3.  Such twins exist, by `BareCloseOutSixteenRest.sixteen`, which holds here too.
5. **`BareClose` is over in time or `BareCloseOutSixteenLeftClose`** (`over_or_bareCloseOutSixteenLeftClose`), two colours, even `n ≥ 8`.

**What is smaller.**  `BareCloseOutSixteenLeftRest` is contained in `BareCloseOutSixteenRest` (`BareCloseOutSixteenLeftRest.old`), and `BareCloseOutSixteenLeftClose` in `BareCloseOutSixteenClose` (`BareCloseOutSixteenLeftClose.old`); what they take out is over in time, by 3
and 5.  It is not shown that a run reaches a state that is taken out.

## Why

* **No homecoming at `h`.**  A homecoming has all followers at one height, so at `h`, and both leaders inside on their home lines for `h`.  As long as `l` is above `h + 3/4` there is none.
* **A good look of `l`** (`BareCloseOutSixteenLeftHigh.good`).  It sees a final phase, not a service, as `l'` is less than `1` above the twins; and the twins fix the level at `h + 5/2`.  `l` aims at the level, at its own height, or at the row of a follower that calls it.  Only a
  caller with the colour of the twins would lead it down to `h`.  Such a caller is the closest one to `b` with this colour.  In the half of `l` it would be under the twins, and there is none; in the other half it is `1/4` above its row, and then it is no twin.
* **A bad look of `l`** (`BareCloseOutSixteenLeftHigh.lead`).  `l` keeps its height, or it goes down more than `2/5` outside, or it drops to the height of `l'`.  The last needs `l'` waiting at the offset `2/5` at most `1/10` above the least follower
  (`BareCloseOutSixteenLeftAim.drop`), and `l'` is not there.
* **Gone** (`BareCloseOutSixteenLeftGone.next`).  A leader more than `2/5` outside, or outside and under its home line for `h`, stays so: in a bad look it never aims higher, and it aims nearer only if it is far under the followers.
* **`l'`** (`BareCloseOutSixteenLeftHigh.lead'`).  It goes on level above `h + 1/10`, or straight down, or it is gone, or it leaves level at a lower height; then a follower is more than `1/4` under the twins (`BareCloseOutSixteenLeftLow`), and it stays under them, as no
  follower turns while `l'` is outside.
* So `SevenLastHomeOutBack.over_or_called` ends the start.

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`), with *Now* `ht : t ≤ T`.  *Eight* is `n8 : 8 ≤ n`.  *Two* is `card`
(exactly two colours).  *Frame* is `hF`.  *Low* is `hH : Low` and `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `κ` the number of colours; *Bounds* is *Low* and `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Read* is
`R : Reads r α c t X`.  *Past* is `P : Past` (from the last rest to `t`).  *Side* is `o` (`l'` is not inside at `t`), *Out* is `o'` or `out'` (the target of `l'` is outside at `t`).  *Twins* is `W : BareCloseOutTwins` at `t`.  *NoHome* is `hH : ¬ ∃ H, HomeX` (no homecoming
at `t`).  *High* is `S : BareCloseOutSixteenLeftHigh`.  `hE` is a number of epochs, named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`bareCloseOutSixteenLeft_break`** | `hn : 5 ≤ n`, `hl` (`i` leads at `b`), `hb : b ≠ 0`, `hT` (a turn of `i`), `hH`, `hWt`, `hS` (no homecoming, no waiting row, no good view), `hW`, `hlo` (`W` is the least height of a follower) | PROVED, one view, any colours |
| `bareCloseOutSixteenLeft_mix` | `s0`, `s1` (`0 ≤ s ≤ 1`), `h1`, `h2` (both ends are over `μ`) | PROVED, arithmetic |
| `bareCloseOutSixteenLeft_floor` | *Two* (`card`), `hG` (a service or a final phase is shown), `hf`, `cf`, `rf`, `fh` (`f` is a follower, shown with its colour, of rank 2, at `X - 5/2`), `hp` (`p` leads) | PROVED, one view |
| `bareCloseOutSixteenLeft_bad` | *Open*, *Now*, `hl` (`l'` looks), *NoHome*, `hS` (no good view) | PROVED, one look, any colours |
| `BareCloseOutSixteenLeftGone.out` | `G : BareCloseOutSixteenLeftGone` | PROVED, one state |
| `BareCloseOutSixteenLeftGone.no_home` | `G : BareCloseOutSixteenLeftGone`, *Duo* | PROVED, one state |
| **`BareCloseOutSixteenLeftGone.next`** | `G : BareCloseOutSixteenLeftGone`, *Open*, *Now*, `hf`, `fh` (a follower is at `h`), *NoHome* | PROVED, one event, any colours |
| `BareCloseOutSixteenLeftLow.next` | `S : BareCloseOutSixteenLeftLow`, *Open*, *Now*, *Out* | PROVED, one event, any colours |
| `bareCloseOutSixteenLeft_level` | *Twins*, *Duo*, `tm : Team`, `hF` (`l` sees a final phase) | PROVED, one view, any colours |
| **`BareCloseOutSixteenLeftHigh.good`** | *High*, *Twins*, *Open*, *Two*, *Now*, *Side*, `hl` (`l` looks), *NoHome*, `hS` (a good view) | PROVED, one look |
| `BareCloseOutSixteenLeftHigh.no_home` | *High*, *Duo* | PROVED, one state |
| **`BareCloseOutSixteenLeftHigh.lead`** | *High*, *Twins*, *Open*, *Two*, *Now*, *Side*, *NoHome* | PROVED, one event |
| **`BareCloseOutSixteenLeftHigh.lead'`** | *High*, *Twins*, *Open*, *Now*, *Out*, *NoHome* | PROVED, one event |
| `BareCloseOutSixteenLeftHigh.rises` | *High*, *Twins*, *Open*, *Eight*, *Two*, *Now*, *Side*, `hj`, `low` (`j` is a follower more than `1/4` under `h` at `t + 1`) | PROVED, one event |
| `BareCloseOutSixteenLeftHigh.fars` | *High*, *Twins*, *Open*, *Now*, *Side* | PROVED, one event |
| `BareCloseOutSixteenLeftHeld.no_home` | `S : BareCloseOutSixteenLeftHeld`, *Duo* | PROVED, one state |
| `BareCloseOutSixteenLeftHeld.next` | `S : BareCloseOutSixteenLeftHeld`, *Open*, *Eight*, *Two*, `ht : t + 1 ≤ T`, *Side*, *Out* | PROVED, one event |
| `BareCloseOutSixteenLeftHeld.lasts` | `S : BareCloseOutSixteenLeftHeld`, *Open*, *Eight*, *Two*, *Side*, *Out*; for each `σ` from `t` to `T` | PROVED, over time |
| **`over_of_bareCloseOutSixteenLeftHeld`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Home*, *Out*, `S : BareCloseOutSixteenLeftHeld`, `hE` | PROVED: over in time; `SevenLastHomeOutBack.outEpochs` |
| `BareCloseOutSixteenLeftRest.old` | `h : BareCloseOutSixteenLeftRest` | PROVED: `BareCloseOutSixteenRest` |
| **`over_or_bareCloseOutSixteenLeftRest`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Home*, `L : BareCloseOutSixteenRest`, `hE` | PROVED: over in time or `BareCloseOutSixteenLeftRest`; `SevenLastHomeOutBack.outEpochs`; `BareCloseOutSixteenLeftRest` is OPEN |
| **`BareCloseOutSixteenLeftRest.lead`** | `L : BareCloseOutSixteenLeftRest`, `sink` (at `t` no target of a follower is above its place), *Twins*, `hX` (they are on their row under `X`) | PROVED, one state |
| **`BareCloseOutSixteenLeftRest.sixteen`** | `L : BareCloseOutSixteenLeftRest`, *Past*, *Open*, `n16 : 16 ≤ n`, *Low*, `hE`, *Two*, *Home*, *Read* | PROVED, the state at `t`; `SevenLooseReturn.outEpochs` |
| `BareCloseOutSixteenLeftClose.old` | `h : BareCloseOutSixteenLeftClose` | PROVED: `BareCloseOutSixteenClose` |
| **`over_or_bareCloseOutSixteenLeftClose`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `h : BareClose` up to `T₁`, `hE` from `T₁` to `T` | PROVED: over in time or `BareCloseOutSixteenLeftClose`; `bareCloseOutEpochs`; `BareCloseOutSixteenLeftClose` is OPEN |
| `BareCloseOutSixteenLeftAim`, `BareCloseOutSixteenLeftBelow`, `BareCloseOutSixteenLeftGone`, `BareCloseOutSixteenLeftLow`, `BareCloseOutSixteenLeftHigh`, `BareCloseOutSixteenLeftHeld`, `BareCloseOutSixteenLeftRest`, `BareCloseOutSixteenLeftClose` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **The case that is left for `n ≥ 16`**, two colours, with the places of result 4: `l` or its target at most `3/4` above the twins, or the closest follower to `b` with the second colour in the half of `l'` and no twin.  There it is not excluded that both leaders come to the
  home line of the twins.  It is not shown to end, nor to be impossible, and no run with it is given.
* **`n` from 8 to 14 without twins on their row**: `BareCloseOutLeft` for these is not treated.  This is item (1).  Where there are twins, results 2, 3 and 5 hold for these `n` too.
* **Whether an admitted run reaches the case**, item (3), and whether one reaches a state that is taken out here.
* **The statement from a start** is not composed here, as the task says.
* **Three or more colours**: results 1 to 5 are for two colours.
* **Starts** that are not `RestRooted`, or with a leader outside.
* **The number of epochs** is not sharp.
* **`n = 4` and `n = 6`, odd teams, what comes after `Over`, and the headline row.**

## Source

[Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, Theorem 2 and its program, pp. 186-189: the bases p. 187; the rows, the signals and the last signals p. 188.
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

namespace SevenLastBareCloseOutSixteenLeft

open SevenSpan (plc tgt)
open SevenSeenInside (seenBy mem_seenBy lev)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (ne_of)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj offs_half offs_out)
open SevenLastHomeStrip (Reads)
open SevenLastHomeInRest (Past)
open SevenLastJoined (Stop Astray)
open SevenLastBareAstray (BareClose)
open SevenLastBareCloseJoin (bareCloseJoin_near)
open SevenLastBadInside (Shown reach_ge)
open SevenLastManyLeader (closest_one)
open SevenLastBareCloseOut
open SevenLastBareCloseOutLeft
open SevenLastBareCloseOutSixteen

/-! ## 1. One look of a breaking leader, with the drop to a waiting leader kept -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β ρ W o₁ h₁ v X Ξ : ℝ} {i j f p : Fin n} {z : ℝ × ℝ}

/-- **The destinations of the break** of the leader `i` with base `b`, as offset `o₁` and height `h₁`, for followers of least height `W` and `κ` colours.  `drop` to the other leader keeps that this one waits at exactly `2/5` at the height `h₁`, which
`SevenCalledBack.Aim` forgets; `out` keeps the limit `3/4`, and `down` its negation. -/
inductive BareCloseOutSixteenLeftAim (κ : ℕ) (x : Fin n → ℝ × ℝ) (b : ℝ) (i : Fin n) (W o₁ h₁ : ℝ) : Prop
  | drop (β : ℝ) (p : Fin n) (at_ : offs b (x i).1 = 2 / 5) (hp : Leads x β p) (ne : β ≠ b) (wait : offs β (x p).1 = 2 / 5) (eq : (x p).2 = h₁) (lt : h₁ < (x i).2) (low : h₁ ≤ W + 1 / 10) (ho : o₁ = 2 / 5)
  | stay (at_ : offs b (x i).1 = 2 / 5) (ho : o₁ = 2 / 5) (hh : h₁ = (x i).2)
  | leave (at_ : offs b (x i).1 = 2 / 5) (ho : o₁ = 1 / 2) (hh : h₁ = (x i).2)
  | side (off : offs b (x i).1 ≠ 2 / 5) (deep : (x i).2 ≤ W - 2 * κ - 2) (ho : o₁ = 2 / 5) (hh : h₁ = (x i).2)
  | out (lt : offs b (x i).1 < 2 / 5) (low : W + 3 / 4 < (x i).2) (ho : o₁ = 1 / 2) (hh : h₁ = (x i).2)
  | down (off : offs b (x i).1 ≠ 2 / 5) (no : ¬ (offs b (x i).1 < 2 / 5 ∧ W + 3 / 4 < (x i).2)) (ho : o₁ = offs b (x i).1) (hh : h₁ ≤ (x i).2)

/-- **One look of a leader in a view that is not good**, with all conditions of the rule; as `SevenCalledBack.rule_break`, which loses where the waiting leader is. -/
theorem bareCloseOutSixteenLeft_break (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (hW : ∃ g, Inner n (x g).1 ∧ (x g).2 = W) (hlo : ∀ g, Inner n (x g).1 → W ≤ (x g).2) :
    ∃ o₁ h₁ β, 0 ≤ β ∧ β ≤ 1 ∧ BareCloseOutSixteenLeftAim (palette col).card x b i W o₁ h₁ ∧ offs b z.1 = offs b (x i).1 + β * (o₁ - offs b (x i).1) ∧ z.2 = (x i).2 + β * (h₁ - (x i).2) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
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
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hwW : w + (x i).2 = W := by
    refine le_antisymm ?_ ?_
    · obtain ⟨g, hg, rfl⟩ := hW
      have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
      have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
      change w ≤ (x g).2 - (x i).2 at this
      linarith
    · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
      obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
      have h3 := hlo j h2
      have h4 : (x j).2 - (x i).2 = w := hqw
      linarith
  have e1 : offs b' z.1 = offs b' (x i).1 + β * (offs b' t.1 - offs b' (x i).1) := by
    rw [hz]; unfold partWay; simp only; exact offs_mix hb _ _ _
  refine ⟨offs b' t.1, t.2 + (x i).2, β, b0, b1, ?_, e1, by rw [hz]; rfl⟩
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := offs_half hb
  rcases hB with ⟨h, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3, h4⟩, rfl⟩ | ⟨-, ⟨h5, rfl⟩ | ⟨h5, rfl⟩⟩⟩ | ⟨h, ⟨h5, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ l).1 hlQ
    have h3 : (x j).2 - (x i).2 < 0 := h3
    have h4 : (x j).2 - (x i).2 ≤ w + 1 / 10 := h4
    refine .drop b'' j h ⟨hb'', hw''⟩ hne ho ?_ ?_ ?_ h
    · show (x j).2 = (x j).2 - (x i).2 + (x i).2; ring
    · show (x j).2 - (x i).2 + (x i).2 < _; linarith
    · show (x j).2 - (x i).2 + (x i).2 ≤ _; linarith
  · exact .stay h h (zero_add _)
  · exact .leave h half (zero_add _)
  · exact .side h (by linarith) (offs_out hb _) (zero_add _)
  · exact .out h6.1 (by linarith [h6.2]) half (zero_add _)
  · refine .down h (fun h7 => h6 ⟨h7.1, by linarith [h7.2]⟩) rfl ?_
    show w - 2 * _ - 2 + (x i).2 ≤ _
    linarith [not_le.1 h5]

/-- A point between two heights over `μ` is over `μ`. -/
theorem bareCloseOutSixteenLeft_mix {y q μ s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (h1 : μ < y) (h2 : μ < q) : μ < y + s * (q - y) := by
  have := bareCloseOut_mix s0 s1 (neg_lt_neg h1) (neg_lt_neg h2)
  linarith

/-- **No leader is far under the followers in a service or a final phase**, two colours: if a follower `f` that is shown with its colour, of rank 2, is at `X - 5/2`, every leader is above `X - 7/2`. -/
theorem bareCloseOutSixteenLeft_floor (card : (palette col).card = 2) (hG : InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) (hf : Foll n (x f).1) (cf : c f = col f)
    (rf : rk (palette col) (col f) = 2) (fh : (x f).2 = X - 5 / 2) (hp : Leads x β p) : X - 7 / 2 < (x p).2 := by
  rcases hG with hI | hF
  · have h1 : Ξ - 1 / 3 ≤ (x p).2 - v := reach_ge (hI.2.2 β hp.1 _ (Shown.mem p) hp.2)
    have h2 := SevenLastManyEightRest.foll_le hf (.inl hI)
    linarith
  · have h2 : |(x f).2 - v - (Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) hf).1
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    rw [cf, rf] at h3 h4
    push_cast at h3 h4
    have r2 : (rk (palette col) (c p) : ℝ) ≤ 2 := by exact_mod_cast (rk_le (palette col) (c p)).trans card.le
    have k : Ξ - 5 / 2 ≤ (x p).2 - v := by
      rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with ⟨-, -, h1⟩ | h1 | ⟨-, h1, -, -⟩ | ⟨-, h1 | ⟨-, -, h1, -⟩⟩
      · have h1 : (x p).2 - v = Ξ - ((rk (palette col) (c p) : ℝ) + 1 / 2) := h1
        linarith
      · have h1 : (x p).2 - v = Ξ := congrArg Prod.snd h1
        linarith
      · have h1 : Ξ - ((rk (palette col) (c p) : ℝ) + 1 / 2) ≤ (x p).2 - v := h1
        linarith
      · have h1 : Ξ - 1 / 3 ≤ (x p).2 - v := reach_ge h1
        linarith
      · have h1 : Ξ - (((palette col).card : ℝ) + 1 / 2) ≤ (x p).2 - v := h1
        rw [card] at h1; push_cast at h1; linarith
    linarith

end view

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {s s₀ t σ T T₁ N J : ℕ} {H X h : ℝ}

/-- The same in a run, for `l'`, with the least height `W` of a follower. -/
theorem bareCloseOutSixteenLeft_bad (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') :
    ∃ W, (∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = W) ∧ (∀ g, Inner w.1.n (plc r α c t g).1 → W ≤ (plc r α c t g).2) ∧ ∃ o₁ h₁ β, 0 ≤ β ∧ β ≤ 1 ∧
      BareCloseOutSixteenLeftAim (palette w.1.col).card (plc r α c t) b' l' W o₁ h₁ ∧ offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (o₁ - offs b' (plc r α c t l').1) ∧
      (tgt r α c (t + 1) l').2 = (plc r α c t l').2 + β * (h₁ - (plc r α c t l').2) := by
  obtain ⟨W, h1, h2, -⟩ := O.bad_look ht hl hH hS
  exact ⟨W, h1, h2, bareCloseOutSixteenLeft_break O.duo.n5 (O.duo.lead' t) O.duo.b0' (O.duo.look hl).2.2 hH (O.no_wait ht) hS h1 h2⟩

/-! ## 2. A leader that has left the home line for good -/

/-- Outside the base `b`, and under the home line for `h`, also under its prolongation. -/
def BareCloseOutSixteenLeftBelow (b h : ℝ) (z : ℝ × ℝ) : Prop := 0 < offs b z.1 ∧ z.2 < h + offs b z.1 / 4

/-- **`l'` is off its home line for `h` for good**: place and target are more than `2/5` outside, or both are under the line. -/
def BareCloseOutSixteenLeftGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop :=
  (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
    (BareCloseOutSixteenLeftBelow b' h (plc r α c t l') ∧ BareCloseOutSixteenLeftBelow b' h (tgt r α c t l'))

theorem BareCloseOutSixteenLeftGone.out (G : BareCloseOutSixteenLeftGone r α c b' l' h t) : 0 < offs b' (plc r α c t l').1 := by
  rcases G with ⟨h1, -⟩ | ⟨h1, -⟩
  · linarith
  · exact h1.1

/-- At a homecoming on `h` no leader is gone. -/
theorem BareCloseOutSixteenLeftGone.no_home (G : BareCloseOutSixteenLeftGone r α c b' l' h t) (D : Duo r α c e b b' l l') : ¬ HomeX (plc r α c t) h := fun hH => by
  obtain ⟨⟨-, h1⟩, h2⟩ := hH.2.1 b' l' (D.lead' t)
  rcases G with ⟨h3, -⟩ | ⟨h3, -⟩
  · exact absurd h3 (not_lt.2 h1)
  · exact absurd h2 h3.2.ne

/-- **One event: a leader that is gone stays gone**, any number of colours, as long as there is no homecoming and some follower is at `h`. -/
theorem BareCloseOutSixteenLeftGone.next (G : BareCloseOutSixteenLeftGone r α c b' l' h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Inner w.1.n (plc r α c t f).1) (fh : (plc r α c t f).2 = h) (hH : ¬ ∃ H, HomeX (plc r α c t) H) :
    BareCloseOutSixteenLeftGone r α c b' l' h (t + 1) := by
  have D := O.duo
  have out := G.out
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have e4 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    unfold BareCloseOutSixteenLeftGone BareCloseOutSixteenLeftBelow
    rw [e2, e3, e4]
    rcases G with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨bareCloseOutSixteenLeft_mix b0 b1 h1 h2, h2⟩
    · refine .inr ⟨⟨bareCloseOutSixteenLeft_mix b0 b1 h1.1 h2.1, ?_⟩, h2⟩
      have := bareCloseOut_mix (y := (plc r α c t l').2 - offs b' (plc r α c t l').1 / 4) (q := (tgt r α c t l').2 - offs b' (tgt r α c t l').1 / 4) (μ := h) b0 b1 (by linarith [h1.2]) (by linarith [h2.2])
      linarith
  · obtain ⟨W, -, lo, o₁, h₁, β, b0, b1, A, e3, e4⟩ := bareCloseOutSixteenLeft_bad O ht hl hH (SevenMixed.out_not_snd (D.lead' t) out D.b0' l')
    have Wh : W ≤ h := (lo f hf).trans fh.le
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    unfold BareCloseOutSixteenLeftGone BareCloseOutSixteenLeftBelow
    rw [e3, e4, e1]
    -- a level move, or a move down, from under the line
    have key : 0 < o₁ → offs b' (plc r α c t l').1 ≤ o₁ → h₁ ≤ (plc r α c t l').2 → BareCloseOutSixteenLeftBelow b' h (plc r α c t l') →
        0 < offs b' (plc r α c t l').1 + β * (o₁ - offs b' (plc r α c t l').1) ∧ (plc r α c t l').2 + β * (h₁ - (plc r α c t l').2) < h + (offs b' (plc r α c t l').1 + β * (o₁ - offs b' (plc r α c t l').1)) / 4 := fun k1 k2 k3 k4 =>
      ⟨bareCloseOutSixteenLeft_mix b0 b1 out k1, by linarith [k4.2, mul_nonneg b0 (sub_nonneg.2 k2), mul_nonneg b0 (sub_nonneg.2 k3)]⟩
    have old : BareCloseOutSixteenLeftBelow b' h (plc r α c t l') ∨ 2 / 5 < offs b' (plc r α c t l').1 := G.symm.imp (fun h => h.1) fun h => h.1
    have at5 : offs b' (plc r α c t l').1 = 2 / 5 → BareCloseOutSixteenLeftBelow b' h (plc r α c t l') := fun h1 => old.resolve_right (by rw [h1]; exact lt_irrefl _)
    rcases A with ⟨-, -, h1, -, -, -, -, h2, -, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact .inr ⟨at5 h1, key (by rw [h3]; norm_num) (by rw [h1, h3]) h2.le (at5 h1)⟩
    · exact .inr ⟨at5 h1, key (by rw [h2]; norm_num) (by rw [h1, h2]) h3.le (at5 h1)⟩
    · exact .inr ⟨at5 h1, key (by rw [h2]; norm_num) (by rw [h1, h2]; norm_num) h3.le (at5 h1)⟩
    · have lt : (plc r α c t l').2 < h := by linarith
      have k1 := bareCloseOutSixteenLeft_mix b0 b1 out (show (0 : ℝ) < o₁ by rw [h3]; norm_num)
      refine .inr ⟨⟨out, by linarith⟩, k1, ?_⟩
      rw [h4, sub_self, mul_zero, add_zero]
      linarith
    · have o := old.resolve_right (not_lt.2 h1.le)
      exact .inr ⟨o, key (by rw [h3]; norm_num) (by rw [h3]; linarith) h4.le o⟩
    · rcases old with o | o
      · exact .inr ⟨o, key (by rw [h3]; exact out) h3.ge h4 o⟩
      · refine .inl ⟨o, ?_⟩
        rw [h3, sub_self, mul_zero, add_zero]; exact o

/-! ## 3. A follower under `h` while `l'` is outside -/

/-- **`l'` is outside, and some follower has place and target under `h`.** -/
def BareCloseOutSixteenLeftLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop :=
  0 < offs b' (plc r α c t l').1 ∧ ∃ j, Inner w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 < h ∧ (tgt r α c t j).2 < h

theorem BareCloseOutSixteenLeftLow.next (S : BareCloseOutSixteenLeftLow r α c b' l' h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o' : 0 < offs b' (tgt r α c t l').1) : BareCloseOutSixteenLeftLow r α c b' l' h (t + 1) := by
  have D := O.duo
  obtain ⟨out, j, hj, h1, h2⟩ := S
  refine ⟨?_, j, D.inner (t + 1) hj, ?_⟩
  · rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1]
      show 0 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      exact bareCloseOutSixteenLeft_mix b0 b1 out o'
    · rw [e1]; exact out
  · rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · rw [e1, e2]; exact ⟨bareCloseOut_mix b0 b1 h1 h2, h2⟩
    · rw [e1, SevenLastInsideOld.out_still O ht hj hT (D.lead' t) out]; exact ⟨h1, h1⟩

/-! ## 4. `l` high above the twins -/

/-- **The leader `l` is high above twins `f`, `g` at `h`**, a condition on places and targets at one time.  `up`, `aim`: its place and its target are more than `3/4` above them, wherever they are.  `first`, `second`: `l'` has the colour of the twins and
`l` a smaller one.  `rise`: no follower more than `1/4` under the twins has its target above its place.  `far`: no follower that is farther from the base of `l'` than `f` is under them.  `call`: the closest follower to the base of `l` with the colour of the twins is in the
half of `l`, or it is a twin.  `seat`, `way`: `l'` is on its base column between `h + 1/2` and `h + 1`, or outside; and it moves level above `h + 1/10`, or straight up or down, not at the offset `2/5`. -/
structure BareCloseOutSixteenLeftHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop where
  first : w.1.col l < w.1.col f
  second : w.1.col l' = w.1.col f
  up : h + 3 / 4 < (plc r α c t l).2
  aim : h + 3 / 4 < (tgt r α c t l).2
  rise : ∀ j, Inner w.1.n (plc r α c t j).1 → (plc r α c t j).2 < h - 1 / 4 → (tgt r α c t j).2 ≤ (plc r α c t j).2
  far : ∀ j, Inner w.1.n (plc r α c t j).1 → |(plc r α c t f).1 - b'| < |(plc r α c t j).1 - b'| → h ≤ (plc r α c t j).2
  call : ∀ q, Inner w.1.n (plc r α c t q).1 → w.1.col q = w.1.col f → (∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t q).1 - b| ≤ |(plc r α c t k).1 - b|) → Own b (plc r α c t q).1 ∨ q = f ∨ q = g
  seat : BareCloseOutSixteenSeat r α c b' l' h t
  way : ((tgt r α c t l').2 = (plc r α c t l').2 ∧ h + 1 / 10 < (plc r α c t l').2) ∨ (offs b' (tgt r α c t l').1 = offs b' (plc r α c t l').1 ∧ offs b' (plc r α c t l').1 ≠ 2 / 5)

/-- **In a final view of `l` the twins fix the level**, any number of colours. -/
theorem bareCloseOutSixteenLeft_level {a : Fin w.1.m} {Ξ : ℝ} (W : BareCloseOutTwins r α c b b' l l' f g h t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ) : h = Ξ - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := by
  have nf := ne_of tm W.free.1.foll (D.lead t)
  have ng := ne_of tm W.free'.1.foll (D.lead t)
  have eq : lev w.1.col (plc r α c t) g = lev w.1.col (plc r α c t) f := by unfold lev; rw [W.rest.1, W.rest'.1, W.hue]
  have ef : lev w.1.col (plc r α c t) f = h + rk (palette w.1.col) (w.1.col f) + 1 / 2 := by unfold lev; rw [W.rest.1]
  by_contra h0
  have h0 : lev w.1.col (plc r α c t) f ≠ Ξ := fun h1 => h0 (by linarith)
  obtain ⟨β₁, q₁, a1, -, a2, a3⟩ := SevenSeenInside.final_off hF W.free.1 nf h0
  obtain ⟨β₂, q₂, c1, -, c2, c3⟩ := SevenSeenInside.final_off hF W.free'.1 ng (by rw [eq]; exact h0)
  rw [eq] at c3
  have same : β₁ = β₂ := by
    have hb : ∀ {β q}, Leads (plc r α c t) β q → β ≠ b' → β = b := fun hq ne => by
      rcases D.third hq with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [h1, absurd h1 ne]
    rcases a3 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases c3 with ⟨t1, t2⟩ | ⟨t1, t2⟩
    · exact (own_unique a1.1 (D.lead' t).1 (tm.onCol W.free.1.foll) s2 W.own).trans (own_unique c1.1 (D.lead' t).1 (tm.onCol W.free'.1.foll) t2 W.own').symm
    · exact absurd s1 t1.not_gt
    · exact absurd s1 t1.not_gt
    · exact (hb a1 fun h => s2 (by rw [h]; exact W.own)).trans (hb c1 fun h => t2 (by rw [h]; exact W.own')).symm
  rw [← same] at c2
  exact W.ne (closest_one tm D.even a1.1 W.free.1.foll W.free'.1.foll (a2 g ng W.free'.1 W.hue.symm) (c2 f nf W.free.1 W.hue))

/-- **One look of `l` in a good view**, two colours: it sees a final phase, and its new target is more than `3/4` above the twins too.  Only a caller of the twins' row could lead it lower. -/
theorem BareCloseOutSixteenLeftHigh.good (S : BareCloseOutSixteenLeftHigh r α c b b' l l' f g h t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (card : (palette w.1.col).card = 2) (ht : t ≤ T)
    (o : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t l) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : Snd w.1.col (plc r α c t) l) : h + 3 / 4 < (tgt r α c (t + 1) l).2 := by
  have D := O.duo
  have z' : offs b' (plc r α c t l').1 ≤ 0 := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l hS
  have z : offs b (plc r α c t l).1 ≤ 0 := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l hS
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o).trans (offs_base D.b0').symm)
  obtain ⟨y1, y2⟩ := S.seat.resolve_left (not_lt.2 z')
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have rf : rk (palette w.1.col) (w.1.col f) = 2 := by
    have h1 := rk_lt (mem_palette w.1.col f) S.first
    have h2 := rk_pos (mem_palette w.1.col l)
    have h3 := rk_le (palette w.1.col) (w.1.col f)
    have h4 := rk_le (palette w.1.col) (w.1.col l)
    omega
  obtain ⟨-, -, hT⟩ := D.look hl
  obtain ⟨a, ha, hN, Ξ, hI⟩ := id hS
  have hin : ∀ b p, Leads (plc r α c t) b p → ¬ Outside b (plc r α c t p).1 := fun b p hp => (hN b hp.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hp.2).2
  have hI' : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ ∨ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ := hI
  rcases hI' with hI | hF
  · exfalso
    have e1 : (plc r α c t l').2 = Ξ := congrArg Prod.snd (SevenLastMono.service_home tm (D.lead t) hI (D.lead' t) hb')
    rcases SevenLastMono.service_good tm (D.lead t) hI W.free.1.foll (fun β q hq oq => by
      obtain rfl := own_unique hq.1 (D.lead' t).1 (tm.onCol W.free.1.foll) oq W.own
      obtain rfl := tm.lead_one hq (D.lead' t)
      exact hb') with h1 | h1
    · rw [W.rest.1] at h1; linarith
    · unfold gap rowOf row at h1; rw [W.rest.1] at h1; linarith
  have eX := bareCloseOutSixteenLeft_level W D tm hF
  rw [rf] at eX
  push_cast at eX
  have f0 : gap w.1.col (plc r α c t) Ξ f = 0 := by unfold gap rowOf row; rw [W.rest.1, rf]; push_cast; linarith
  obtain ⟨zt, γ, g0, g1, ez, -, hz⟩ := SevenSeenOver.lead_go tm D.even (D.lead t) hT hH (O.no_wait ht) hin ha hF ⟨f, W.free.1.foll, f0⟩
  suffices h1 : h + 3 / 4 < zt.2 by
    rw [ez]; exact bareCloseOutSixteenLeft_mix g0 g1 S.up h1
  rcases hz with ⟨-, h1⟩ | ⟨-, -, ⟨q, hq, hfull, h1⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩
  · rw [h1]; show h + 3 / 4 < Ξ; linarith
  · rw [h1]
    unfold rowOf row
    have rq := rk_le (palette w.1.col) (w.1.col q)
    rcases Nat.lt_or_ge (rk (palette w.1.col) (w.1.col q)) 2 with h2 | h2
    · have h2 : (rk (palette w.1.col) (w.1.col q) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ h2
      linarith
    exfalso
    have r2 : rk (palette w.1.col) (w.1.col q) = 2 := by omega
    have cq : w.1.col q = w.1.col f := SevenLastFalls.rk_close (mem_palette _ _) (mem_palette _ _) (by rw [r2, rf]; simp)
    have iq := SevenLooseHalt.inner_of tm hq
    have q0 : gap w.1.col (plc r α c t) Ξ q ≠ 0 := by rcases hfull with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rw [h3] <;> norm_num
    have eg : gap w.1.col (plc r α c t) Ξ q = (plc r α c t q).2 - h := by unfold gap rowOf row; rw [r2]; push_cast; linarith
    have el : lev w.1.col (plc r α c t) q = (plc r α c t q).2 + 5 / 2 := by unfold lev; rw [r2]; push_cast; ring
    obtain ⟨β, p, hp, -, cl, sg⟩ := SevenSeenInside.final_off hF iq (ne_of tm hq (D.lead t)) (SevenHaltSix.lev_ne q0)
    unfold SevenSeenOver.Full at hfull
    rw [eg] at hfull
    rw [el] at sg
    have eb : β = b := by
      rcases hfull with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases sg with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exact own_unique hp.1 (D.lead t).1 (tm.onCol hq) h6 h3
      · linarith
      · linarith
      · rcases D.third hp with ⟨h7, -⟩ | ⟨h7, -⟩
        · exact h7
        · exact absurd ((SevenLastCaseOne.half_own D (plc r α c t q).1).resolve_left h3) (by rw [← h7]; exact h6)
    rw [eb] at cl
    have cl : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t q).1 - b| ≤ |(plc r α c t k).1 - b| := fun k hk ck => cl k (ne_of tm hk.foll (D.lead t)) hk (ck.trans cq.symm)
    rcases hfull with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have no : ¬ Own b' (plc r α c t q).1 := fun h5 => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hq) h3 h5)
      linarith [S.far q iq (bareCloseJoin_near D.even (D.lead' t).1 (tm.onCol W.free.1.foll) W.own no)]
    · rcases S.call q iq cq cl with h5 | rfl | rfl
      · exact h3 h5
      · linarith [W.rest.1]
      · linarith [W.rest'.1]
  · rw [h1]; exact S.up
  · rw [h1]; linarith

theorem BareCloseOutSixteenLeftHigh.no_home (S : BareCloseOutSixteenLeftHigh r α c b b' l l' f g h t) (D : Duo r α c e b b' l l') : ¬ HomeX (plc r α c t) h := fun hH => by
  obtain ⟨⟨-, h1⟩, h2⟩ := hH.2.1 b l (D.lead t)
  linarith [S.up]

/-- **One event for `l`**: it stays more than `3/4` above the twins, or it is gone. -/
theorem BareCloseOutSixteenLeftHigh.lead (S : BareCloseOutSixteenLeftHigh r α c b b' l l' f g h t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (card : (palette w.1.col).card = 2) (ht : t ≤ T)
    (o : 0 ≤ offs b' (plc r α c t l').1) (hH : ¬ ∃ H, HomeX (plc r α c t) H) :
    (h + 3 / 4 < (plc r α c (t + 1) l).2 ∧ h + 3 / 4 < (tgt r α c (t + 1) l).2) ∨ BareCloseOutSixteenLeftGone r α c b l h (t + 1) := by
  have D := O.duo
  have up := S.up
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · rw [e1, e2]; exact .inl ⟨bareCloseOutSixteenLeft_mix b0 b1 up S.aim, S.aim⟩
  by_cases hS : Snd w.1.col (plc r α c t) l
  · rw [e1]; exact .inl ⟨up, S.good W O card ht o hl hH hS⟩
  obtain ⟨V, -, lo, o₁, h₁, β, b0, b1, A, e3, e4⟩ := bareCloseOutSixteenLeft_bad O.symm ht hl hH hS
  have Vh : V ≤ h := (lo f W.free.1).trans W.rest.1.le
  have level : h₁ = (plc r α c t l).2 → (h + 3 / 4 < (plc r α c (t + 1) l).2 ∧ h + 3 / 4 < (tgt r α c (t + 1) l).2) := fun h1 => by
    rw [e4, e1, h1, sub_self, mul_zero, add_zero]; exact ⟨up, up⟩
  rcases A with ⟨γ, p, h1, hp, ne, wt, eq, -, low, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, -, h3⟩ | ⟨-, -, -, h3⟩ | ⟨h1, h2, h3, h4⟩
  · exfalso
    rcases D.third hp with ⟨h5, -⟩ | ⟨rfl, rfl⟩
    · exact ne h5
    rcases S.way with ⟨-, h6⟩ | ⟨-, h6⟩
    · linarith
    · exact h6 wt
  · exact .inl (level h3)
  · exact .inl (level h3)
  · exact .inl (level h3)
  · exact .inl (level h3)
  · have h5 : 2 / 5 < offs b (plc r α c t l).1 := lt_of_le_of_ne (not_lt.1 fun h5 => h2 ⟨h5, by linarith⟩) h1.symm
    refine .inr (.inl ⟨by rw [e1]; exact h5, ?_⟩)
    rw [e3, h3, sub_self, mul_zero, add_zero]; exact h5

/-- **One event for `l'`**: it goes on as before, or it is gone, or some follower is under the twins while `l'` is outside. -/
theorem BareCloseOutSixteenLeftHigh.lead' (S : BareCloseOutSixteenLeftHigh r α c b b' l l' f g h t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T)
    (o' : 0 < offs b' (tgt r α c t l').1) (hH : ¬ ∃ H, HomeX (plc r α c t) H) :
    (((tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2 ∧ h + 1 / 10 < (plc r α c (t + 1) l').2) ∨ (offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c (t + 1) l').1 ∧ offs b' (plc r α c (t + 1) l').1 ≠ 2 / 5)) ∨
      BareCloseOutSixteenLeftGone r α c b' l' h (t + 1) ∨ BareCloseOutSixteenLeftLow r α c b' l' h (t + 1) := by
  have D := O.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have e4 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    left
    rw [e2, e3, e4]
    rcases S.way with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, sub_self, mul_zero, add_zero]; exact .inl ⟨rfl, h2⟩
    · rw [h1, sub_self, mul_zero, add_zero]; exact .inr ⟨rfl, h2⟩
  have out : 0 < offs b' (plc r α c t l').1 := by rw [← e0]; exact o'
  obtain ⟨V, ⟨g₀, ig, eg⟩, lo, o₁, h₁, β, b0, b1, A, e3, e4⟩ := bareCloseOutSixteenLeft_bad O ht hl hH (SevenMixed.out_not_snd (D.lead' t) out D.b0' l')
  have Vh : V ≤ h := (lo f W.free.1).trans W.rest.1.le
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have flat : h₁ = (plc r α c t l').2 → (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := fun h1 => by rw [e4, h1, sub_self, mul_zero, add_zero]
  have high : offs b' (plc r α c t l').1 = 2 / 5 → h + 1 / 10 < (plc r α c t l').2 := fun h1 => (S.way.resolve_right fun h2 => h2.2 h1).2
  rw [e1]
  rcases A with ⟨γ, p, h1, hp, ne, wt, eq, -, low, -⟩ | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ | ⟨-, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, -, h3, -⟩
  · exfalso
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨h5, -⟩
    · linarith [S.up]
    · exact ne h5
  · exact .inl (.inl ⟨flat h3, high h1⟩)
  · exact .inl (.inl ⟨flat h3, high h1⟩)
  · refine .inr (.inl (.inr ⟨?_, ?_⟩))
    · rw [e1]; exact ⟨out, by linarith⟩
    · refine ⟨by rw [e3]; exact bareCloseOutSixteenLeft_mix b0 b1 out (by rw [h3]; norm_num), ?_⟩
      have := bareCloseOutSixteenLeft_mix b0 b1 out (show (0 : ℝ) < o₁ by rw [h3]; norm_num)
      rw [flat h4, e3]; linarith
  · rcases lt_or_ge (h + 1 / 10) (plc r α c t l').2 with h5 | h5
    · exact .inl (.inl ⟨flat h4, h5⟩)
    · have lg : (plc r α c t g₀).2 < h - 1 / 4 := by linarith
      refine .inr (.inr ⟨by rw [e1]; exact out, g₀, D.inner (t + 1) ig, by rw [e1]; linarith, ?_⟩)
      rcases D.one t g₀ with ⟨-, -, -, -, e5⟩ | ⟨-, -, -, hT⟩
      · rw [e5]; linarith [S.rise g₀ ig lg]
      · rw [SevenLastInsideOld.out_still O ht ig hT (D.lead' t) out]; linarith
  · refine .inl (.inr ⟨?_, h1⟩)
    rw [e3, h3, sub_self, mul_zero, add_zero]

/-- **One event for the followers under the twins**: none that is more than `1/4` under them gets a target above its place. -/
theorem BareCloseOutSixteenLeftHigh.rises (S : BareCloseOutSixteenLeftHigh r α c b b' l l' f g h t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (ht : t ≤ T)
    (o : 0 ≤ offs b' (plc r α c t l').1) (hj : Inner w.1.n (plc r α c (t + 1) j).1) (low : (plc r α c (t + 1) j).2 < h - 1 / 4) : (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 := by
  have D := O.duo
  have hj := D.inner t hj
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e4 : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
    have key : (tgt r α c t j).2 ≤ (plc r α c t j).2 := by
      rcases lt_or_ge (plc r α c t j).2 (h - 1 / 4) with h1 | h1
      · exact S.rise j hj h1
      · by_contra h2
        have := mul_nonneg b0 (sub_nonneg.2 (not_le.1 h2).le)
        linarith
    rw [e2, e4]
    linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 key)]
  rw [e1] at low ⊢
  rcases bareCloseOut_look O ht o hj hl with h1 | ⟨tm, a, X, V, β, s, b0, b1, hz, hs, -⟩ | ⟨-, h1⟩
  · rw [h1]
  swap
  · exact h1
  exfalso
  have eh := W.seen D n8 tm V (fun h1 => by rw [← h1, W.rest.1] at low; linarith) (fun h1 => by rw [← h1, W.rest'.1] at low; linarith)
  obtain ⟨h1, h2⟩ := abs_le.1 V.own.1
  unfold row at h1 h2
  have k1 : (rk (palette w.1.col) a : ℝ) ≤ 2 := by exact_mod_cast (rk_le (palette w.1.col) a).trans card.le
  have k2 : (2 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by
    have h3 := rk_lt (mem_palette w.1.col f) S.first
    have h4 := rk_pos (mem_palette w.1.col l)
    have h5 := rk_le (palette w.1.col) (w.1.col l)
    exact_mod_cast (show 2 ≤ rk (palette w.1.col) (w.1.col f) by omega)
  linarith

/-- **One event for the followers farther from the base of `l'` than the twin `f`**: none is under the twins, or one is `BareCloseOutSixteenBehind`. -/
theorem BareCloseOutSixteenLeftHigh.fars (S : BareCloseOutSixteenLeftHigh r α c b b' l l' f g h t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) :
    (∀ j, Inner w.1.n (plc r α c (t + 1) j).1 → |(plc r α c (t + 1) f).1 - b'| < |(plc r α c (t + 1) j).1 - b'| → h ≤ (plc r α c (t + 1) j).2) ∨ BareCloseOutSixteenStuck r α c b b' l l' (t + 1) := by
  have D := O.duo
  by_contra hno
  obtain ⟨h1, h2⟩ := not_or.1 hno
  push Not at h1
  obtain ⟨j, hj, nr, low⟩ := h1
  have W' := W.next O ht o
  have hj₀ := D.inner t hj
  have h3 : h ≤ (plc r α c t j).2 := S.far j hj₀ (by rw [← D.column (t + 1) hj₀, ← D.column (t + 1) W.free.1]; exact nr)
  refine h2 ⟨f, g, h, j, W', hj, .inr ⟨low, ?_, S.first.ne, f, W'.free.1, rfl, nr⟩⟩
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
  · rw [e2]
    by_contra h4
    have e4 : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
    linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3), mul_nonneg b0 (sub_nonneg.2 (not_lt.1 h4))]
  · rw [e1] at low; exact absurd low (not_lt.2 h3)

/-! ## 5. No homecoming any more -/

/-- **What holds as long as the run is open**: twins at `h`, and `l` is high, or one of the leaders is gone, or a follower is under the twins while `l'` is outside; or `BareCloseOutSixteenStuck`.  A condition on one state. -/
def BareCloseOutSixteenLeftHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ f g h, BareCloseOutTwins r α c b b' l l' f g h t ∧
    (BareCloseOutSixteenLeftHigh r α c b b' l l' f g h t ∨ BareCloseOutSixteenLeftGone r α c b l h t ∨ BareCloseOutSixteenLeftGone r α c b' l' h t ∨ BareCloseOutSixteenLeftLow r α c b' l' h t)) ∨
    BareCloseOutSixteenStuck r α c b b' l l' t

theorem BareCloseOutSixteenLeftHeld.no_home (S : BareCloseOutSixteenLeftHeld r α c b b' l l' t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rcases S with ⟨f, g, h, W, S⟩ | S
  swap
  · exact S.no_home
  rintro ⟨H, hH⟩
  obtain rfl : h = H := W.rest.1.symm.trans (hH.1 f W.free.1)
  rcases S with S | S | S | ⟨-, j, hj, h1, -⟩
  · exact S.no_home D hH
  · exact S.no_home D.symm hH
  · exact S.no_home D hH
  · exact absurd (hH.1 j hj) h1.ne

/-- **One event**, two colours. -/
theorem BareCloseOutSixteenLeftHeld.next (S : BareCloseOutSixteenLeftHeld r α c b b' l l' t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (ht : t + 1 ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1)
    (o' : 0 < offs b' (tgt r α c t l').1) : BareCloseOutSixteenLeftHeld r α c b b' l l' (t + 1) := by
  have D := O.duo
  have nh := S.no_home D
  have tT : t ≤ T := by omega
  rcases S with ⟨f, g, h, W, S⟩ | S
  swap
  · exact .inr (S.lasts O n8 card o o' (t + 1) (Nat.le_succ t) ht).1
  have W' := W.next O tT o
  rcases S with S | S | S | S
  · rcases S.fars W O tT o with fa | h1
    swap
    · exact .inr h1
    refine .inl ⟨f, g, h, W', ?_⟩
    rcases S.lead W O card tT o nh with ⟨u1, u2⟩ | h1
    swap
    · exact .inr (.inl h1)
    rcases S.lead' W O tT o' nh with wy | h1
    swap
    · exact .inr (.inr h1)
    refine .inl ⟨S.first, S.second, u1, u2, fun j hj h1 => S.rises W O n8 card tT o hj h1, fa, fun q hq cq cl => ?_, S.seat.next D o o', wy⟩
    have hq := D.inner t hq
    rw [D.column (t + 1) hq]
    refine S.call q hq cq fun k hk ck => ?_
    have := cl k (D.inner (t + 1) hk) ck
    rwa [D.column (t + 1) hq, D.column (t + 1) hk] at this
  · exact .inl ⟨f, g, h, W', .inr (.inl (S.next O.symm tT W.free.1 W.rest.1 nh))⟩
  · exact .inl ⟨f, g, h, W', .inr (.inr (.inl (S.next O tT W.free.1 W.rest.1 nh)))⟩
  · exact .inl ⟨f, g, h, W', .inr (.inr (.inr (S.next O tT o')))⟩

/-- **It lasts as long as the run is open**, two colours. -/
theorem BareCloseOutSixteenLeftHeld.lasts (S : BareCloseOutSixteenLeftHeld r α c b b' l l' t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (o : 0 ≤ offs b' (plc r α c t l').1)
    (o' : 0 < offs b' (tgt r α c t l').1) : ∀ σ, t ≤ σ → σ ≤ T → BareCloseOutSixteenLeftHeld r α c b b' l l' σ ∧ 0 ≤ offs b' (plc r α c σ l').1 ∧ 0 < offs b' (tgt r α c σ l').1 := by
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base => exact fun _ => ⟨S, o, o'⟩
  | succ σ hσ ih =>
    intro h1
    obtain ⟨S, h3, h4⟩ := ih (by omega)
    exact ⟨S.next O n8 card h1 h3 h4, bareCloseOut_lead O h3 h4 fun _ => S.no_home O.duo⟩

/-- **The target of `l'` outside, both leaders home, and `BareCloseOutSixteenLeftHeld`: over in time**, two colours, even `n ≥ 8`, from the state at `t` only. -/
theorem over_of_bareCloseOutSixteenLeftHeld (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out' : 0 < offs b' (tgt r α c t l').1) (S : BareCloseOutSixteenLeftHeld r α c b b' l l' t)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases SevenLastHomeOutBack.over_or_called D n8 hF hH hN hJ home home' out' hE with h | ⟨σ, s1, s2, h⟩
  · exact hO h
  · refine (S.lasts O n8 card (by rw [home', offs_base D.b0']) out' σ s1 s2).1.no_home D ?_
    rcases h with ⟨⟨H, h⟩, -⟩ | ⟨H, h, -⟩
    exacts [⟨H, h.home⟩, ⟨H, h.1⟩]

/-! ## 6. The residual -/

/-- **The residual of this file, a condition on the state at `t` alone**: `BareCloseOutSixteenRest`, and for no twins `l` is `BareCloseOutSixteenLeftHigh`. -/
def BareCloseOutSixteenLeftRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  BareCloseOutSixteenRest r α c b b' l l' X t ∧ ¬ ∃ f g h, BareCloseOutTwins r α c b b' l l' f g h t ∧ BareCloseOutSixteenLeftHigh r α c b b' l l' f g h t

/-- It is contained in `BareCloseOutSixteenRest`. -/
theorem BareCloseOutSixteenLeftRest.old (h : BareCloseOutSixteenLeftRest r α c b b' l l' X t) : BareCloseOutSixteenRest r α c b b' l l' X t := h.1

/-- **`BareCloseOutSixteenRest` leads in time to the end of the start, or it is `BareCloseOutSixteenLeftRest`**, two colours, even `n ≥ 8`. -/
theorem over_or_bareCloseOutSixteenLeftRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (L : BareCloseOutSixteenRest r α c b b' l l' X t)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutSixteenLeftRest r α c b b' l l' X t := by
  by_cases S : ∃ f g h, BareCloseOutTwins r α c b b' l l' f g h t ∧ BareCloseOutSixteenLeftHigh r α c b b' l l' f g h t
  · obtain ⟨f, g, h, W, S⟩ := S
    exact .inl (over_of_bareCloseOutSixteenLeftHeld D n8 hF hH hN hJ card home home' L.1.1.1.1.old.old.out (.inl ⟨f, g, h, W, .inl S⟩) hE)
  · exact .inr ⟨L, S⟩

/-- **Where `l` or its target is in the residual**, with twins on their row under `X`: `l` or its target is at most `3/4` above them; or a follower of the half of `l'`, no twin, is the closest one to the base of `l` with their colour. -/
theorem BareCloseOutSixteenLeftRest.lead (L : BareCloseOutSixteenLeftRest r α c b b' l l' X t) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (W : BareCloseOutTwins r α c b b' l l' f g h t) (hX : h = row X (rk (palette w.1.col) (w.1.col f))) :
    (plc r α c t l).2 ≤ h + 3 / 4 ∨ (tgt r α c t l).2 ≤ h + 3 / 4 ∨ ∃ q, Inner w.1.n (plc r α c t q).1 ∧ w.1.col q = w.1.col f ∧ ¬ Own b (plc r α c t q).1 ∧ q ≠ f ∧ q ≠ g ∧
      ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t q).1 - b| ≤ |(plc r α c t k).1 - b| := by
  have B := L.1.1.2 f g h W hX
  by_contra hno
  obtain ⟨h1, hno⟩ := not_or.1 hno
  obtain ⟨h2, h3⟩ := not_or.1 hno
  refine L.2 ⟨f, g, h, W, B.first, B.second, not_le.1 h1, not_le.1 h2, fun j hj _ => sink j hj, fun j hj nr => not_lt.1 fun low => ?_, fun q hq cq cl => ?_, .inr ⟨B.high.1, by linarith [B.high.2]⟩,
    .inl ⟨L.1.1.1.1.1.old.old.level, by linarith [B.high.1]⟩⟩
  · exact absurd ((L.1.others sink W hX hj).2 low f W.free.1 rfl) (not_le.2 nr)
  · by_contra h4
    obtain ⟨h5, h4⟩ := not_or.1 h4
    obtain ⟨h6, h7⟩ := not_or.1 h4
    exact h3 ⟨q, hq, cq, h5, h6, h7, cl⟩

/-- **With sixteen robots or more, where `l` is**, two colours, in the residual at the first last step, besides `BareCloseOutSixteenRest.sixteen`.  `l` is at `X - 5/2` or higher; it is exactly there, or at `X - 3/2` or higher, or a follower of the half of `l'` is at
`X - 9/4`.  And for any twins of the second colour at `X - 5/2`: `l` or its target is at `X - 7/4` or lower; or a follower of the half of `l'`, no twin, is the closest one to the base of `l` with the second colour. -/
theorem BareCloseOutSixteenLeftRest.sixteen (L : BareCloseOutSixteenLeftRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n16 : 16 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) :
    X - 5 / 2 ≤ (plc r α c t l).2 ∧ ((plc r α c t l).2 = X - 5 / 2 ∨ X - 3 / 2 ≤ (plc r α c t l).2 ∨ ∃ q, Inner w.1.n (plc r α c t q).1 ∧ Own b' (plc r α c t q).1 ∧ (plc r α c t q).2 = X - 9 / 4) ∧
      ∀ f g, BareCloseOutTwins r α c b b' l l' f g (X - 5 / 2) t → rk (palette w.1.col) (w.1.col f) = 2 → (plc r α c t l).2 ≤ X - 7 / 4 ∨ (tgt r α c t l).2 ≤ X - 7 / 4 ∨
        ∃ q, Inner w.1.n (plc r α c t q).1 ∧ w.1.col q = w.1.col f ∧ ¬ Own b (plc r α c t q).1 ∧ q ≠ f ∧ q ≠ g ∧ ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t q).1 - b| ≤ |(plc r α c t k).1 - b| := by
  have D := O.duo
  have tT := epochs_le hE
  have hm := SevenLastHomeStrip.homes D home home'
  have tm := SevenLastMono.team_in D (by rw [home, offs_base D.b0] : offs b (plc r α c t l).1 ≤ 0) (by rw [home', offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  obtain ⟨-, -, ⟨f, g, W, rf⟩, oth, k, hk, -, pk, -, -⟩ := L.1.sixteen P O n16 hH hN hE card home home' R
  have sink := (P.loose t P.le le_rfl).sink
  -- `l` is not far under the followers
  have floor : X - 7 / 2 < (plc r α c t l).2 := by
    rcases R with ⟨i, a, ⟨hi, hl, ne⟩, V⟩ | ⟨β, p, a, hp, hl, ha, hF⟩
    · have nh : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨_, _, _, β, p, hp, hne⟩ => hne (hm β p hp)
      rcases SevenLastBadInside.gate tm (O.no_wait tT) nh hi.foll (D.look hl).2.2 with h | ⟨κ, h1, h2, X₀, h3⟩
      · exact absurd h ne
      by_cases fi : f = i
      · have gi : g ≠ i := fun h => W.ne (fi.trans h.symm)
        exact bareCloseOutSixteenLeft_floor card h3 W.free'.1.foll (h2 g gi W.free'.1.foll) (by rw [← W.hue]; exact rf) W.rest'.1 (D.lead t)
      · exact bareCloseOutSixteenLeft_floor card h3 W.free.1.foll (h2 f fi W.free.1.foll) rf W.rest.1 (D.lead t)
    · have eS : seenBy w.1.col (plc r α c t) p a = Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0 := by
        unfold Shown
        refine Finset.image_congr fun j _ => ?_
        simp only [sub_zero]
      rw [eS] at hF
      exact bareCloseOutSixteenLeft_floor card (.inr hF) W.free.1.foll (ite_eq_right (ne_of tm W.free.1.foll hp)) rf W.rest.1 (D.lead t)
  have place : (plc r α c t l).2 = X - 5 / 2 ∨ X - 3 / 2 ≤ (plc r α c t l).2 ∨ ∃ q, X - 5 / 2 ≤ (plc r α c t l).2 ∧ Inner w.1.n (plc r α c t q).1 ∧ Own b' (plc r α c t q).1 ∧ (plc r α c t q).2 = X - 9 / 4 := by
    obtain ⟨i, -, κ, -, h2, h3⟩ := bareCloseOutLeft_seat O.symm (by omega) tT home' home R
    rcases h3 with h3 | ⟨d, h3⟩ | h3 | ⟨q, hq, q1, q2, -, q4⟩
    · right; left; linarith
    · unfold row at h3
      have d3 : d < 3 := by
        have : (d : ℝ) < 3 := by linarith
        exact_mod_cast this
      rcases Nat.lt_or_ge d 2 with hd | hd
      · have : (d : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hd
        right; left; linarith
      · obtain rfl : d = 2 := by omega
        left; rw [h3]; push_cast; ring
    · exfalso
      have h4 := h3 k hk.foll
      unfold row at h4
      have h5 : (4 : ℝ) * rk (palette w.1.col) (κ k) = 9 := by linarith
      have h5 : 4 * rk (palette w.1.col) (κ k) = 9 := by exact_mod_cast h5
      omega
    · have iq := SevenLooseHalt.inner_of tm hq
      have rq := (rk_le (palette w.1.col) (κ q)).trans card.le
      rcases Nat.lt_or_ge (rk (palette w.1.col) (κ q)) 2 with hd | hd
      · have : (rk (palette w.1.col) (κ q) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hd
        unfold row at q4
        right; left; linarith
      · have r2 : rk (palette w.1.col) (κ q) = 2 := by omega
        unfold row at q1 q2 q4
        rw [r2] at q1 q2 q4
        push_cast at q1 q2 q4
        by_cases ow : Own b (plc r α c t q).1
        · have no : ¬ Own b' (plc r α c t q).1 := fun h5 => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hq) ow h5)
          linarith [q1 ow, (oth q iq).2 no]
        · exact .inr (.inr ⟨q, by linarith, iq, (SevenLastCaseOne.half_own D _).resolve_left ow, by linarith [q2 ow]⟩)
  refine ⟨?_, place.imp id (Or.imp id fun ⟨q, _, h⟩ => ⟨q, h⟩), fun f g W rf => ?_⟩
  · rcases place with h | h | ⟨-, h, -⟩ <;> linarith
  · rcases L.lead sink W (by rw [rf]; unfold row; push_cast; ring) with h | h | h
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr h)

/-! ## 7. What is left of `BareClose` -/

/-- **The residual of `BareClose`**: `BareCloseOutSixteenLeftRest` for one of the leaders at the first last step `t`. -/
def BareCloseOutSixteenLeftClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T₁ : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T₁ ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ ∃ X, Reads r α c t X ∧ (BareCloseOutSixteenLeftRest r α c b b' l l' X t ∨ BareCloseOutSixteenLeftRest r α c b' b l' l X t)

/-- It is contained in `BareCloseOutSixteenClose`. -/
theorem BareCloseOutSixteenLeftClose.old (h : BareCloseOutSixteenLeftClose r α c b b' l l' s T₁) : BareCloseOutSixteenClose r α c b b' l l' s T₁ := by
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := h
  exact ⟨s₀, t, tT, S, A, X, R, h.imp (fun h => h.1) fun h => h.1⟩

/-- **`BareClose` leads in time to the end of the start, or it is `BareCloseOutSixteenLeftClose`**, two colours, even `n ≥ 8`; the epochs are those of `over_or_bareCloseOutSixteenClose`. -/
theorem over_or_bareCloseOutSixteenLeftClose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareClose r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseOutEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutSixteenLeftClose r α c b b' l l' s T₁ := by
  rcases over_or_bareCloseOutSixteenClose D n8 hF hH hN hJ card h hE with hO | ⟨s₀, t, tT, S, A, X, R, h⟩
  · exact .inl hO
  unfold bareCloseOutEpochs at hE
  have E := epochs_earlier tT (epochs_fewer hE (Nat.le_add_left _ _))
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  rcases h with h | h
  · exact (over_or_bareCloseOutSixteenLeftRest D n8 hF hH hN hJ card home home' h E).imp id fun h => ⟨s₀, t, tT, S, A, X, R, .inl h⟩
  · exact (over_or_bareCloseOutSixteenLeftRest D.symm n8 hF hH.symm hN hJ card home' home h E).imp id fun h => ⟨s₀, t, tT, S, A, X, R, .inr h⟩

end SevenLastBareCloseOutSixteenLeft
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
