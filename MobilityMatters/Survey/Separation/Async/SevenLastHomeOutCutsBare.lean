module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsDown

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `CutsDown` is cut to `CutsBare`

Hub task 8028, after 7999 (`SevenLastHomeOutCutsDown.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task (`l'` at its end with an old target outside, no follower of its half shielded from both leaders) is cut, not closed, also for two
colours: it is over in time if some follower of the half of `l'` has the colour of `l'`.  Items (2) to (4) are open.  `CutsBare` is not shown to end, nor shown to be impossible.

## Results

In 1 to 4, `l'` is exactly at its end `(b', H)`, and its old target is outside, level with `H`.  A follower is *shielded* from a leader if another follower with the colour of that leader is nearer to its base (`CutsRestShield`).

1. **`cutsBare_ends`**: in `CutsWay`, if some follower of the half of `l'` has the colour of `l'`, the start is over in time (`2 + goneEpochs` epochs), for any colours.  No follower need be shielded from both leaders.  This contains `cutsDown_ends`: a follower of this half that is
   shielded from `l'` gives such a follower.
2. **`cutsBare_rest_ends`**: in `CutsWay`, if a follower of the half of `l` rests on `H` and is shielded from both leaders, the start is over in time (`2 + goneEpochs` epochs).
3. **`cutsBare_own`**: in a final view that moves a follower `i` of the half of `l` that is shielded from `l'`, each other such follower of this half is exactly on its row.
4. **`CutsBareLow.next`**: from the first call of a follower of the half of `l` that is not the nearest one, a nearer follower `g` stays `1` or more below `H`.  Nothing is asked of the half of `l'`.
5. **`CutsBare`**, a condition on one state (and the fixed columns and colours): `CutsDown` (a field, so the containment holds by definition); and if `l'` is at its end with its target outside: `hue`, no follower of its half has its colour; `free`, no follower of the half of `l`
   that rests on `H` is shielded from both leaders.  `cutsBare_of`: `CutsDown` is over in time, or it is `CutsBare` at the same time.  With exactly two colours the half of `l'` then has one colour, the one that `l'` does not have (`CutsBare.one_hue`).
6. **`cutsBare_rising`, `cutsBare_rising_two`**: from `Rising`, over in time, or a `Reunion` or `CutsBare`; with exactly two colours only `CutsBare`.
7. **The residual** (`cutsBare_over_or_home`): `cutsDown_over_or_home` with `CutsBare` in place of `CutsDown`.  It is contained in the old one (`CutsBareHome.down`).

**What is smaller.**  In `CutsDown` with `l'` at its end and its target outside, a follower of its half could have the colour of `l'` (for example the farthest one, `CutsDown.last_one`), and a follower of the half of `l` could rest on `H` shielded from both leaders.  Both are taken
out now, and these states are over in time.  In an open run no state is over, so these are not states that are over already.  No run that reaches one of them is given, and it is not shown that one exists.

## Why

* **The half of `l` obeys only `l`.**  If a follower of the half of `l'` has the colour of `l'`, it shields the whole half of `l` from `l'`.  So a final view moves a follower of this half only as the closest one with the colour of `l`; then all others of this half are exactly on
  their rows, and a last signal does not go up.
* **Until the first call of a follower that is not the nearest** the states of task 7999 are used (`CutsDownHigh`, `CutsDownPair`, `CutsDownPart`): a follower `v` rests on `H`; or `g` is `3/4` or more below `H` and another follower at most `1/4` below it.
* **At this call** `g` is exactly on its row, `3/2` or more below `H` (`cutsDown_call`).  In task 7999 a shielded follower of the half of `l'` kept `g` from coming up again.  Here the pair `g`, `v` does (`CutsBareLevel`).  Let `p` and `q` be the ranks of `v` and `g` less the rank of
  `l`.  In a final view `g` goes to `v + p` at most and must be within `1/4` of it; `v` goes to `g + q` at most and must be within `1/4` of it.
  - If `p + q ≤ 0`, the greater one of `g` and `v + p` never rises.
  - If `p + q ≥ 1`, the two conditions are at least `1/2` apart.  Final views do not lead from one to the other, only calls do, and a call goes down.
* **When `l'` leaves**, it is more than `3/4` above `g` (`CutsWayOut`), or `v` is on `H` (`CutsRestAbove`), or two followers are apart (`CutsDownSplit`); each of them ends.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where it is named.  *Eight* is `n8 : 8 ≤ n`.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* is `hE`, the number of epochs that is named in the last column.  *Hues* is `hu` (two followers have different colours).  *End* is `pl` (`l'` is at `(b', H)`).
*Wait* is `W : CutsDownWait` with `l'` in the place of the follower (`l'` is at `(b', H)` with the target `P`, not above `H`); *Out* is `P0` (`P` is outside, at the height `H`).  *Off* is `p`, `o` (`l'` is at its end with its target outside).  *Base* is `C : CutsBareBase` (`g`, `v` are
in the half of `l`, `g` is nearer to `b`, and both are shielded from `l'`).  *Home* is `home` (both leaders are on their base columns), with `tm : Team`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`cutsBare_over_or_home`** | Duo, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs | PROVED: over in time, or `CutsBareHome` for one of the two leaders; `cutsBareHomeEpochs` |
| `CutsBareHome.down`, `CutsBareBack.down`, `CutsBareLeaves.down` | `h`, the new residual | PROVED: contained in `CutsDownHome`, `CutsDownBack`, `CutsDownLeaves` |
| `cutsBareBack_of`, `cutsBareLeaves_of` | `h : CutsDownBack` (`CutsDownLeaves`) up to `T₁`, Open (no `ht`), Eight, Low, Epochs from `T₁` | PROVED: `CutsBareBack` (`CutsBareLeaves`); `1 + (1 + goneEpochs)` |
| **`cutsBare_rising_two`** | Open (no `ht`), Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, Epochs | PROVED: `CutsBare` at some `u`; `cutsBareRisingEpochs` |
| **`cutsBare_rising`** | Open (no `ht`), Eight, Low, `h : Rising` at `s`, Epochs | PROVED: `Reunion` or `CutsBare` at some `u`; `cutsBareRisingEpochs` |
| `CutsBare.one_hue` | `h : CutsBare` at `t`, `h2` (exactly two colours), Off, `hi`, `hj` (`i`, `j` are in the half of `l'`) | PROVED: `i` and `j` have one colour, not the one of `l'` |
| **`cutsBare_of`** | `h : CutsDown` at `t`, Open (no `ht`), Eight, Low, Epochs | PROVED: `CutsBare` at `t`; `1 + (1 + goneEpochs)` |
| **`cutsBare_ends`** | `h : CutsWay` at `t`, Open (no `ht`), Eight, Off, `hj`, `cj` (`j` is in the half of `l'` and has the colour of `l'`), Low, Epochs | PROVED: contradiction, so over in time; `1 + (1 + goneEpochs)` |
| **`cutsBare_rest_ends`** | `h : CutsWay` at `t`, Open (no `ht`), Eight, Off, `hv` (`v` is in the half of `l`), `rv` (its target is at `H`), `h1`, `h2` (it is shielded from `l` and from `l'`), Low, Epochs | PROVED: contradiction, so over in time; `1 + (1 + goneEpochs)` |
| `cutsBare_ready` | `h : CutsWay` at `t`, Duo, Eight, Off | PROVED, one state |
| `cutsBare_cast` | `h : CutsWay` at `t`, Duo, Eight, `tm : Team`, `sh` (the whole half of `l` is shielded from `l'`) | PROVED: followers for `CutsBareCast` or `CutsBareOdd` exist |
| **`cutsBare_cast_ends`** | Open (no `ht`), Hues, `C : CutsBareCast`, Wait and `S : CutsDownHigh` at `s`, Out, Low, Epochs | PROVED: contradiction; `1 + (1 + goneEpochs)` |
| **`cutsBare_odd_ends`** | Open (no `ht`), Hues, `C : CutsBareOdd`, Wait and `S : CutsDownPair` at `s`, Out, Low, Epochs | PROVED: contradiction; `1 + (1 + goneEpochs)` |
| `cutsBare_wait_ends` | Open (no `ht`), `hg`, `hv`, `hi` (`g`, `v`, `i` are followers), Wait at `s`, Out, `S0`, `next`, `leave` (a condition that lasts during the wait and gives `CutsDownGone` after it), Low, Epochs | PROVED: contradiction; `1 + (1 + goneEpochs)` |
| `CutsBareLow.leaves` | `S : CutsBareLow`, Open, `hg` (`g` is in the half of `l`), Out, `h`, `m` (`l'` is outside at the height `H` with the target `P`) | PROVED: `CutsWayOut` |
| `cutsBare_pair`, `cutsBare_part` | `S : CutsDownPair` (`CutsDownPart`), Wait, Open, Hues, `C : CutsBareOdd` | PROVED, one event |
| `cutsBare_high` | `S : CutsDownHigh`, Open, Hues, End, `C : CutsBareCast` | PROVED, one event |
| `CutsBareOdd.shown`, `CutsBareOdd.sees` | `C : CutsBareOdd`, Duo, Home, `hl` (the follower looks); for `shown` also `hj`, `sj`, `jv` (`j` is in the half of `l`, shielded from `l'`, and is not `v`) | PROVED, one look |
| `cutsBare_near` | Open, End, Base, `h` (the target of `g` is at most `1/4` above it) | PROVED, one event |
| `cutsBare_falls` | `u` (as `h` of `cutsBare_near`), `h` (`g` is on its row under `H`), `z` (`l` is inside), `calm` (`v` does not go up; or `g` and `v` have one rank, above the one of `l`, and `v` is at most `1/2` below `H`) | PROVED: `CutsBareLow` |
| **`CutsBareLow.next`** | `S : CutsBareLow`, Open, End, Base | PROVED, one event |
| **`cutsBare_aim`** | Open, End, `hi`, `h2`, `hj`, `h3`, `ji` (`i` and `j` are two followers of the half of `l`, shielded from `l'`), `hl` (`i` looks) | PROVED, one look |
| **`cutsBare_own`** | Duo, Home, `hi`, `h2` (`i` is in the half of `l` and shielded from `l'`), `hl` (`i` looks) | PROVED, one look |
| `cutsBare_shield`, `cutsBare_turn` | Duo, two followers, the first one nearer to `b`; for `shield` also `sh` (the second one is shielded from `l'`) | PROVED |
| `cutsBare_ne`; `cutsBare_same`; `cutsBare_rank` | `h` (`i` is nearer to `b` than `j`); `h` (`i` and `j` have one colour); none | PROVED: numbers |
| `CutsBareLevel.moveG`, `CutsBareLevel.moveV` | `h : CutsBareLevel`, `b0`, `b1` (the part of the way is between `0` and `1`) | PROVED: numbers |
| `CutsBareLevel.lookG`, `CutsBareLevel.lookV` | `h : CutsBareLevel`, `e` (the follower is at its target), `hz` (what `cutsBare_aim` gives); for `lookV` also `whole` (`p + q ≤ 0` or `1 ≤ p + q`) | PROVED: numbers |
| `cutsBare_mix` | `b0`, `b1`, `h1`, `h2` (both ends are at most `y`) | PROVED: numbers |
| `CutsBareLevel`, `cutsBareRank`, `CutsBareBase`, `CutsBareCast`, `CutsBareOdd`, `CutsBareLow`, `CutsBare`, `CutsBareLeaves`, `CutsBareBack`, `CutsBareHome`, `cutsBareRisingEpochs`, `cutsBareHomeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  `cutsBare_own`, `cutsBare_high`, `cutsBare_pair`, `cutsBare_part`, `cutsBare_wait_ends`, `cutsBare_cast` and the two theorems that end the kinds of colours follow `cutsDown_own`, `CutsDownHigh.next`, `CutsDownPair.next`, `CutsDownPart.next`,
`cutsDown_wait_ends`, `cutsDown_cast`, `cutsDown_cast_ends` and `cutsDown_odd_ends` of `SevenLastHomeOutCutsDown.lean`, which ask for the shielded follower that is missing here; section 6 follows its section 6 with the new state.  The files before this one are accepted and were not
changed.

**Not covered here.**

* **`CutsBare`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  In `CutsBare` there are left:
  - `l'` at its end with an old target `o` outside, `0 < o ≤ 2/5`, an old target of a follower that does not fit, no follower of the half of `l'` with the colour of `l'`, and no follower of the half of `l` that rests on `H` and is shielded from both leaders (the rest of item (1)).
    With exactly two colours the half of `l'` then has one colour, and this case is open too.  What blocks: a follower of the half of `l` may now move for `l'` as well, and a last signal for the leader of the other half goes up to `1/4` above the row, so the bound for the level fails;
  - `l'` at its end with an old target inside, or straight down, while its half does not hold `H` (item (2));
  - `l'` at rest at its end, and an old target of a follower that does not fit (item (3));
  - `l'` strictly inside, with any target at most `2/5` outside, or not outside (item (3)).

  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H` (`Sunk`); it is closed only together with the cases of 1 and 2.
* **A run that reaches `CutsWay`, `CutsDown` or `CutsBare`** (item (4)): none is given.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task.
* **`Inside`**: taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `CutsBareBack` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `CutsBareHome` is stated for one only.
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

namespace SevenLastHomeOutCutsBare

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOld (in_of_snd)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutArrived (Rising Inside breaks_at)
open SevenLastHomeOutHalf (Reunion)
open SevenLastHomeOutRegained (no_signal_home)
open SevenLastHomeOutCuts
open SevenLastHomeOutCutsEnd (Outward high_ends course_level row_under)
open SevenLastHomeOutCutsLast (CutsLast)
open SevenLastHomeOutCutsRest
open SevenLastHomeOutCutsWay
open SevenLastHomeOutCutsDown
open SevenLastHomeOutSpoiled (Spoils Stays)
open SevenLastHomeOutHalfway (Crew Middle)

/-! ## 1. Numbers: two followers that read the height of each other -/

section level

variable {H p q gp gt vp vt z β : ℝ}

theorem cutsBare_mix {x y : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : x ≤ y) (h2 : z ≤ y) : x + β * (z - x) ≤ y := by
  nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]

/-- **The level of a pair**: `g` is at `gp` with the target `gt`, `v` at `vp` with the target `vt`.  In a final view `g` reads the height `vp + p`, and `v` reads `gp + q`.  `g` is `1` or more below `H`; and it is `5/4` or more below `H`, and `v` does not go up, or not far, or `g`
is far below what `v` reads; or what `g` reads is `1` or more below `H` too. -/
def CutsBareLevel (H p q gp gt vp vt : ℝ) : Prop :=
  (gp ≤ H - 1 ∧ gt ≤ H - 1) ∧ gt ≤ gp + 1 / 4 ∧
    (((gp ≤ H - 5 / 4 ∧ gt ≤ H - 5 / 4) ∧ (vt ≤ vp ∨ vt + p ≤ H - 1 ∨ (1 ≤ p + q ∧ gp + q ≤ vp + 1 / 2 ∧ gt + q ≤ vp + 1 / 2))) ∨ (vp + p ≤ H - 1 ∧ vt + p ≤ H - 1))

/-- `g` moves on its way. -/
theorem CutsBareLevel.moveG (h : CutsBareLevel H p q gp gt vp vt) (b0 : 0 ≤ β) (b1 : β ≤ 1) : CutsBareLevel H p q (gp + β * (gt - gp)) gt vp vt := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨cutsBare_mix b0 b1 h1 h2, h2⟩, by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3)], h4.imp (fun ⟨⟨k1, k2⟩, k3⟩ => ⟨⟨cutsBare_mix b0 b1 k1 k2, k2⟩, ?_⟩) id⟩
  refine k3.imp id (Or.imp id fun ⟨m1, m2, m3⟩ => ⟨m1, ?_, m3⟩)
  have := cutsBare_mix (y := vp + 1 / 2 - q) b0 b1 (by linarith : gp ≤ _) (by linarith : gt ≤ _)
  linarith

/-- `v` moves on its way. -/
theorem CutsBareLevel.moveV (h : CutsBareLevel H p q gp gt vp vt) (b0 : 0 ≤ β) (b1 : β ≤ 1) : CutsBareLevel H p q gp gt (vp + β * (vt - vp)) vt := by
  obtain ⟨h1, h3, h4⟩ := h
  refine ⟨h1, h3, h4.imp (fun ⟨k1, k3⟩ => ⟨k1, ?_⟩) fun ⟨k1, k2⟩ => ⟨?_, k2⟩⟩
  · rcases le_or_gt vt vp with k | k
    · exact .inl (by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k)])
    · have := mul_nonneg b0 (sub_nonneg.2 k.le)
      exact .inr ((k3.resolve_left (not_le.2 k)).imp id fun ⟨m1, m2, m3⟩ => ⟨m1, by linarith, by linarith⟩)
  · have := cutsBare_mix (y := H - 1 - p) b0 b1 (by linarith : vp ≤ _) (by linarith : vt ≤ _)
    linarith

/-- `g` looks: it does not go up, or it is within `1/4` of the height that it reads, and goes no higher than this height. -/
theorem CutsBareLevel.lookG (h : CutsBareLevel H p q gp gt vp vt) (e : gt = gp) (hz : z ≤ gp ∨ (|gp - (vp + p)| ≤ 1 / 4 ∧ z ≤ vp + p)) : CutsBareLevel H p q gp z vp vt := by
  subst e
  obtain ⟨⟨h1, -⟩, -, h4⟩ := h
  rcases le_or_gt z gt with k | k
  · exact ⟨⟨h1, k.trans h1⟩, by linarith, h4.imp (fun ⟨⟨k1, _⟩, k3⟩ => ⟨⟨k1, k.trans k1⟩, k3.imp id (Or.imp id fun ⟨m1, m2, _⟩ => ⟨m1, m2, by linarith⟩)⟩) id⟩
  obtain ⟨a1, a2⟩ := hz.resolve_left (not_le.2 k)
  obtain ⟨a3, a4⟩ := abs_le.1 a1
  rcases h4 with ⟨⟨k1, -⟩, k3⟩ | ⟨k1, k2⟩
  · refine ⟨⟨h1, by linarith⟩, by linarith, .inr ⟨by linarith, ?_⟩⟩
    rcases k3 with k3 | k3 | ⟨m1, m2, -⟩ <;> linarith
  · exact ⟨⟨h1, by linarith⟩, by linarith, .inr ⟨k1, k2⟩⟩

/-- `v` looks, in the same way.  Here it is used that `p + q` is a whole number. -/
theorem CutsBareLevel.lookV (h : CutsBareLevel H p q gp gt vp vt) (e : vt = vp) (whole : p + q ≤ 0 ∨ 1 ≤ p + q) (hz : z ≤ vp ∨ (|vp - (gp + q)| ≤ 1 / 4 ∧ z ≤ gp + q)) :
    CutsBareLevel H p q gp gt vp z := by
  subst e
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rcases le_or_gt z vt with k | k
  · exact ⟨⟨h1, h2⟩, h3, h4.imp (fun ⟨k1, _⟩ => ⟨k1, .inl k⟩) fun ⟨k1, _⟩ => ⟨k1, by linarith⟩⟩
  obtain ⟨a1, a2⟩ := hz.resolve_left (not_le.2 k)
  obtain ⟨a3, a4⟩ := abs_le.1 a1
  refine ⟨⟨h1, h2⟩, h3, ?_⟩
  rcases h4 with ⟨k1, -⟩ | ⟨k1, -⟩ <;> rcases whole with m | m
  · exact .inl ⟨k1, .inr (.inl (by linarith))⟩
  · exact .inl ⟨k1, .inr (.inr ⟨m, by linarith, by linarith⟩)⟩
  · exact .inr ⟨k1, by linarith⟩
  · exact .inl ⟨⟨by linarith, by linarith⟩, .inr (.inr ⟨m, by linarith, by linarith⟩)⟩

end level

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j v q : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B X : ℝ} {P : ℝ × ℝ}

/-! ## 2. Looks of the half of `l`, while `l'` waits at its end -/

/-- The rank of the colour of a robot, as a real number. -/
def cutsBareRank (w : SepWorld) (i : Fin w.1.n) : ℝ := (rk (palette w.1.col) (w.1.col i) : ℝ)

/-- Two robots have one colour, or their ranks differ by `1` or more. -/
theorem cutsBare_rank (w : SepWorld) (i j : Fin w.1.n) : w.1.col i = w.1.col j ∨ cutsBareRank w i + 1 ≤ cutsBareRank w j ∨ cutsBareRank w j + 1 ≤ cutsBareRank w i := by
  rcases lt_trichotomy (rk (palette w.1.col) (w.1.col i)) (rk (palette w.1.col) (w.1.col j)) with h | h | h
  · exact .inr (.inl (by unfold cutsBareRank; exact_mod_cast h))
  · exact .inl (rk_inj (mem_palette _ _) (mem_palette _ _) h)
  · exact .inr (.inr (by unfold cutsBareRank; exact_mod_cast h))

theorem cutsBare_same (h : w.1.col i = w.1.col j) : cutsBareRank w i = cutsBareRank w j := by unfold cutsBareRank; rw [h]

/-- Of two followers of the half of `l` the one that is nearer to `b` is farther from `b'`. -/
theorem cutsBare_turn (D : Duo r α c e b b' l l') (hi : Fo r α c i) (hj : Fo r α c j) (h : |(plc r α c 0 i).1 - b| < |(plc r α c 0 j).1 - b|) :
    |(plc r α c 0 j).1 - b'| < |(plc r α c 0 i).1 - b'| := by
  have on : ∀ {g}, Fo r α c g → |(plc r α c 0 g).1| ≤ half w.1.n := fun hg => onCol_abs ⟨e _, (e _).2, Settle.inner_at D.n5 (D.cells 0) hg⟩
  have a := abs_le.1 (on hi)
  have a' := abs_le.1 (on hj)
  have ne := D.ne
  rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2
  · exact absurd (h1.trans h2.symm) ne
  · rw [h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
    rw [h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [h1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
    rw [h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · exact absurd (h1.trans h2.symm) ne

/-- If `v` is shielded from `l'`, so is each follower that is nearer to `b`. -/
theorem cutsBare_shield (D : Duo r α c e b b' l l') (hg : Fo r α c g) (hv : Fo r α c v) (h : |(plc r α c 0 g).1 - b| < |(plc r α c 0 v).1 - b|) (sh : CutsRestShield r α c b' l' v) :
    CutsRestShield r α c b' l' g := by
  obtain ⟨j, -, j2, j3, j4⟩ := sh
  have k := j4.trans (cutsBare_turn D hg hv h)
  exact ⟨j, fun h => by rw [h] at k; exact lt_irrefl _ k, j2, j3, k⟩

/-- **A final view of a follower `i` of the half of `l` that is shielded from `l'`**: `i` keeps its height; or it is the closest one with the colour of `l`, it is within `1/4` of the height `R` that it reads, and goes towards it or up to `1/4` below it; and `R` is read from each other
follower `j` of this half that is shielded from `l'`: `j` is exactly on its row.  Nothing is asked of the half of `l'`. -/
theorem cutsBare_own (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hi : InHalf r α c b i)
    (h2 : CutsRestShield r α c b' l' i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ ∃ R, (∀ k, k ≠ i → Fo r α c k → w.1.col k = w.1.col l → |(plc r α c 0 i).1 - b| ≤ |(plc r α c 0 k).1 - b|) ∧ |(plc r α c t i).2 - R| ≤ 1 / 4 ∧
      (∀ j, InHalf r α c b j → CutsRestShield r α c b' l' j → j ≠ i → R = (plc r α c t j).2 + cutsBareRank w j - cutsBareRank w l) ∧
      ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + β * (R + s - (plc r α c t i).2) ∧ -(1 / 4) ≤ s ∧ s ≤ 0 := by
  have fo : ∀ {j}, Fo r α c j → Foll w.1.n (plc r α c t j).1 := fun hj => (D.inner t hj).foll
  have col0 : ∀ {j}, Fo r α c j → (plc r α c t j).1 = (plc r α c 0 j).1 := fun hj => D.column t hj
  have base : ∀ {β}, Leads (plc r α c t) β l → β = b := fun h => tm.lead_base h (D.lead t)
  rcases cutsDown_final (l := l) tm D.even (fo hi.1) (D.look hl).2.2 home (fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨by rw [col0 hi.1]; exact hi.2, rfl⟩
    · exact .inl (h2.shade D hi.1 t)) with h | ⟨X, V, ⟨β, hβ, K⟩, m⟩
  · exact .inl h
  obtain rfl := base hβ
  have K : ∀ k, k ≠ i → Fo r α c k → w.1.col k = w.1.col l → |(plc r α c 0 i).1 - β| ≤ |(plc r α c 0 k).1 - β| := fun k k1 k2 k3 => by
    have := K k k1 (fo k2) k3
    rwa [col0 hi.1, col0 k2] at this
  refine .inr ⟨rowOf w.1.col X l, K, V.own.1, fun j hj sj ji => ?_, m⟩
  have on : (plc r α c t j).2 = rowOf w.1.col X j := by
    by_contra h0
    obtain ⟨γ, p, hp, pc, -, C, C'⟩ := (V.others j ji (fo hj.1)).2 (sub_ne_zero.2 h0)
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have a1 := C' pc
      rw [col0 hj.1, col0 hi.1] at a1
      have a2 := K j ji hj.1 pc.symm
      rcases cutsDown_dist D tm hi hj ji.symm with a | a <;> linarith
    · obtain ⟨k, -, k2, k3, k4⟩ := sj
      by_cases ki : k = i
      · subst ki
        obtain ⟨u, u1, u2, u3, u4⟩ := h2
        have := C u u1 (fo u2) (u3.trans pc)
        rw [col0 hj.1, col0 u2] at this
        linarith
      · have := C k ki (fo k2) (k3.trans pc)
        rw [col0 hj.1, col0 k2] at this
        linarith
  rw [on]; unfold cutsBareRank rowOf row; ring

/-- **One look of a follower `i` of the half of `l`**, while `l'` is at its end, beside another follower `j` of this half, both shielded from `l'`: it does not go up, or it is within `1/4` of the height that it reads from `j`, and goes no higher than this height. -/
theorem cutsBare_aim (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hi : InHalf r α c b i) (h2 : CutsRestShield r α c b' l' i) (hj : InHalf r α c b j)
    (h3 : CutsRestShield r α c b' l' j) (ji : j ≠ i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨ (|(plc r α c t i).2 - ((plc r α c t j).2 + (cutsBareRank w j - cutsBareRank w l))| ≤ 1 / 4 ∧
      (tgt r α c (t + 1) i).2 ≤ (plc r α c t j).2 + (cutsBareRank w j - cutsBareRank w l)) := by
  rcases cutsDown_look O ht pl hi hl with h | ⟨tm, home⟩ | ⟨h, -⟩
  · exact .inl h.le
  · rcases cutsBare_own O.duo tm home hi h2 hl with h | ⟨R, -, own, others, β, s, b0, b1, ez, -, s1⟩
    · exact .inl h.le
    have eR := others j hj h3 ji
    have eR' : R = (plc r α c t j).2 + (cutsBareRank w j - cutsBareRank w l) := by linarith
    rw [← eR']
    rcases le_or_gt (plc r α c t i).2 R with k | k
    · refine .inr ⟨own, ?_⟩
      rw [ez]
      exact cutsBare_mix b0 b1 k (by linarith)
    · left
      rw [ez]
      exact cutsBare_mix b0 b1 le_rfl (by linarith)
  · exact .inl h

/-! ## 3. The state while `l'` waits at its end -/

/-- **What is fixed in the run**: `g` and `v` are in the half of `l`, `g` is nearer to `b`, and both are shielded from `l'`. -/
structure CutsBareBase (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l' g v : Fin w.1.n) : Prop where
  near : InHalf r α c b g
  mem : InHalf r α c b v
  sh : CutsRestShield r α c b' l' g
  sh' : CutsRestShield r α c b' l' v
  lt : |(plc r α c 0 g).1 - b| < |(plc r α c 0 v).1 - b|

/-- **First kind of colours**: `v` is shielded from `l` too, or there is a witness `q`: another follower of this half, farther than `g`, shielded from `l'`, whose colour is not the one of `l`. -/
structure CutsBareCast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g v q : Fin w.1.n) : Prop extends CutsBareBase r α c b b' l' g v where
  kind : CutsRestShield r α c b l v ∨ ((InHalf r α c b q ∧ CutsRestShield r α c b' l' q ∧ q ≠ v) ∧ |(plc r α c 0 g).1 - b| < |(plc r α c 0 q).1 - b| ∧ w.1.col q ≠ w.1.col l)

/-- **Second kind of colours**: `g`, `v`, `i` from the base outwards; `g` and `v` have one colour, which is not the one of `l`; and `i` has the colour of `l`. -/
structure CutsBareOdd (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g v i : Fin w.1.n) : Prop extends CutsBareBase r α c b b' l' g v where
  mem' : InHalf r α c b i
  shi : CutsRestShield r α c b' l' i
  lt' : |(plc r α c 0 v).1 - b| < |(plc r α c 0 i).1 - b|
  same : w.1.col g = w.1.col v
  ne : w.1.col v ≠ w.1.col l
  own : w.1.col i = w.1.col l

theorem cutsBare_ne (h : |(plc r α c 0 i).1 - b| < |(plc r α c 0 j).1 - b|) : i ≠ j := fun h' => by rw [h'] at h; exact lt_irrefl _ h

/-- **The low state**: `g` is `1` or more below `H` with its target, and stays so, by the level of the pair `g`, `v`; and `l` does not go in. -/
structure CutsBareLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l g v : Fin w.1.n) (t : ℕ) : Prop where
  level : CutsBareLevel H (cutsBareRank w v - cutsBareRank w l) (cutsBareRank w g - cutsBareRank w l) (plc r α c t g).2 (tgt r α c t g).2 (plc r α c t v).2 (tgt r α c t v).2
  out : Outward r α c b l t

/-- **One event in the low state.** -/
theorem CutsBareLow.next (S : CutsBareLow r α c b H l g v t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (C : CutsBareBase r α c b b' l' g v) :
    CutsBareLow r α c b H l g v (t + 1) := by
  have D := O.duo
  have gv := cutsBare_ne C.lt
  have nh : ¬ ∃ X, HomeX (plc r α c t) X := fun ⟨X, hX⟩ => by
    have a1 := hX.1 g (D.inner t C.near.1)
    have a2 := (hX.2.1 b' l' (D.lead' t)).2
    rw [pl] at a2
    simp only [offs_base D.b0'] at a2
    linarith [S.level.1.1]
  refine ⟨?_, cutsRest_outward S.out D nh⟩
  have whole : cutsBareRank w v - cutsBareRank w l + (cutsBareRank w g - cutsBareRank w l) ≤ 0 ∨ 1 ≤ cutsBareRank w v - cutsBareRank w l + (cutsBareRank w g - cutsBareRank w l) := by
    unfold cutsBareRank
    rcases Nat.lt_or_ge (2 * rk (palette w.1.col) (w.1.col l)) (rk (palette w.1.col) (w.1.col v) + rk (palette w.1.col) (w.1.col g)) with h | h
    · have h : (2 : ℝ) * rk (palette w.1.col) (w.1.col l) + 1 ≤ rk (palette w.1.col) (w.1.col v) + rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h
      exact .inr (by linarith)
    · have h : (rk (palette w.1.col) (w.1.col v) : ℝ) + rk (palette w.1.col) (w.1.col g) ≤ 2 * rk (palette w.1.col) (w.1.col l) := by exact_mod_cast h
      exact .inl (by linarith)
  -- first `g`, for any target of `v`
  have stepG : ∀ {y}, CutsBareLevel H (cutsBareRank w v - cutsBareRank w l) (cutsBareRank w g - cutsBareRank w l) (plc r α c t g).2 (tgt r α c t g).2 (plc r α c t v).2 y →
      CutsBareLevel H (cutsBareRank w v - cutsBareRank w l) (cutsBareRank w g - cutsBareRank w l) (plc r α c (t + 1) g).2 (tgt r α c (t + 1) g).2 (plc r α c t v).2 y := fun h => by
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have k : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
      rw [e2, k]; exact h.moveG b0 b1
    · rw [e1]; exact h.lookG (by rw [e0]) (cutsBare_aim O ht pl C.near C.sh C.mem C.sh' gv.symm hl)
  rcases D.one t v with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have k : (plc r α c (t + 1) v).2 = (plc r α c t v).2 + β * ((tgt r α c t v).2 - (plc r α c t v).2) := by rw [e1]; rfl
    rw [e2, k]; exact (stepG S.level).moveV b0 b1
  · have := stepG (S.level.lookV (by rw [e0]) whole (cutsBare_aim O ht pl C.mem C.sh' C.near C.sh gv hl))
    rwa [show plc r α c (t + 1) v = plc r α c t v by rw [e1]]

/-- **The low state starts** when `g` is on its row under `H` and `l` is inside: if `v` does not go up; or if `g` and `v` have one rank, above the one of `l`, and `v` is at most `1/2` below `H`. -/
theorem cutsBare_falls (u : (tgt r α c t g).2 ≤ (plc r α c t g).2 + 1 / 4) (h : (plc r α c t g).2 = rowOf w.1.col H g) (z : offs b (plc r α c t l).1 < 0)
    (calm : (tgt r α c t v).2 ≤ (plc r α c t v).2 ∨ (cutsBareRank w l + 1 ≤ cutsBareRank w v ∧ cutsBareRank w g = cutsBareRank w v ∧ H - 1 / 2 ≤ (plc r α c t v).2)) : CutsBareLow r α c b H l g v t := by
  have k := row_under (w := w) H g
  have k' : rowOf w.1.col H g = H - (cutsBareRank w g + 1 / 2) := rfl
  have l0 : 0 ≤ cutsBareRank w l := Nat.cast_nonneg _
  refine ⟨⟨⟨by linarith, by linarith⟩, u, .inl ⟨⟨by linarith, by linarith⟩, calm.imp id fun ⟨c1, c2, c3⟩ => .inr ⟨?_, ?_, ?_⟩⟩⟩, fun h => absurd h z.le.not_gt⟩ <;> linarith

/-- **One event for the target of `g`**: it stays at most `1/4` above `g`. -/
theorem cutsBare_near (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (C : CutsBareBase r α c b b' l' g v) (h : (tgt r α c t g).2 ≤ (plc r α c t g).2 + 1 / 4) :
    (tgt r α c (t + 1) g).2 ≤ (plc r α c (t + 1) g).2 + 1 / 4 := by
  rcases O.duo.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    rw [e2, k]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]
  rw [e1]
  rcases cutsBare_aim O ht pl C.near C.sh C.mem C.sh' (cutsBare_ne C.lt).symm hl with h | ⟨h1, h2⟩
  · linarith
  · linarith [(abs_le.1 h1).1]

/-- **One event in the high state** (`CutsDownHigh`) for the first kind of colours: it lasts, but for the place of `l'`, or the low state holds already. -/
theorem cutsBare_high (S : CutsDownHigh r α c b H l g v q t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hu : Hues r α c) (pl : plc r α c t l' = (b', H)) (C : CutsBareCast r α c b b' l l' g v q) :
    CutsDownHigh r α c b H l g v q (t + 1) ∨ CutsBareLow r α c b H l g v t := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := S.rest
  have vH : H - 1 / 2 ≤ (plc r α c t v).2 := by linarith
  have low : (plc r α c t g).2 = rowOf w.1.col H g → offs b (plc r α c t l).1 < 0 → CutsBareLow r α c b H l g v t := fun h z => cutsBare_falls S.up h z (.inl (by rw [h1, h2]))
  -- the follower `v`
  have hv : ((plc r α c (t + 1) v).2 = H ∧ (tgt r α c (t + 1) v).2 = H) ∨ CutsBareLow r α c b H l g v t := by
    rcases D.one t v with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k : (plc r α c (t + 1) v).2 = (plc r α c t v).2 + β * ((tgt r α c t v).2 - (plc r α c t v).2) := by rw [e1]; rfl
      rw [e2, k, h1, h2]; exact .inl ⟨by ring, rfl⟩
    rw [e1]
    rcases cutsDown_look O ht pl C.mem hl with h | ⟨tm, home⟩ | ⟨-, z, h⟩
    · exact .inl ⟨h1, h.trans h1⟩
    · left
      refine ⟨h1, ?_⟩
      rcases cutsBare_own D tm home C.mem C.sh' hl with h | ⟨R, K, own, others, -⟩
      · exact h.trans h1
      exfalso
      rcases C.kind with ⟨j, j1, j2, j3, j4⟩ | ⟨⟨k1, k2, k3⟩, -, k4⟩
      · exact absurd (K j j1 j2 j3) (not_le.2 j4)
      rcases S.band with ⟨j, j1, j2, j3, j4⟩ | ⟨m1, -⟩
      · exact absurd (K j j1 j2 j3) (not_le.2 j4)
      have eR := others q k1 k2 k3
      rw [h1] at own
      obtain ⟨a1, a2⟩ := abs_le.1 own
      obtain ⟨a3, a4⟩ := abs_le.1 m1
      rcases cutsBare_rank w q l with h | h | h
      · exact k4 h
      · linarith
      · linarith
    · exact .inr (low (h v C.mem.1 vH (S.lead (.inl z)).1 g C.near C.lt) z)
  rcases hv with hv | hv
  swap
  · exact .inr hv
  -- the witness
  have hq : (CutsRestShield r α c b l v ∨ (|(plc r α c (t + 1) q).2 - H| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) q).2 - H| ≤ 1 / 4)) ∨ CutsBareLow r α c b H l g v t := by
    rcases C.kind with h | ⟨⟨k1, k2, k3⟩, k4, -⟩
    · exact .inl (.inl h)
    rcases S.band with h | ⟨m1, m2⟩
    · exact .inl (.inl h)
    obtain ⟨a1, a2⟩ := abs_le.1 m1
    obtain ⟨a3, a4⟩ := abs_le.1 m2
    rcases D.one t q with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k : (plc r α c (t + 1) q).2 = (plc r α c t q).2 + β * ((tgt r α c t q).2 - (plc r α c t q).2) := by rw [e1]; rfl
      have b1' := sub_nonneg.2 b1
      refine .inl (.inr ⟨?_, by rw [e2]; exact m2⟩)
      rw [k]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [e1]
    rcases cutsDown_look O ht pl k1 hl with h | ⟨tm, home⟩ | ⟨-, z, h⟩
    · exact .inl (.inr ⟨m1, by rw [h]; exact m1⟩)
    · refine .inl (.inr ⟨m1, ?_⟩)
      rcases cutsBare_own D tm home k1 k2 hl with h | ⟨R, -, own, others, β, s, b0, b1, ez, s0, s1⟩
      · rw [h]; exact m1
      have eR := others v C.mem C.sh' k3.symm
      rw [h1] at eR
      obtain ⟨a5, a6⟩ := abs_le.1 own
      have e : cutsBareRank w v = cutsBareRank w l := by
        rcases cutsBare_rank w v l with h | h | h
        · exact cutsBare_same h
        · linarith
        · linarith
      have eR : R = H := by linarith
      have b1' := sub_nonneg.2 b1
      rw [ez, eR]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · exact .inr (low (h v C.mem.1 vH (S.lead (.inl z)).1 g C.near k4) z)
  rcases hq with hq | hq
  · exact .inl ⟨hv, hq, cutsBare_near O ht pl C.toCutsBareBase S.up, S.lead.next O ht hu pl C.mem.1 vH⟩
  · exact .inr hq

/-- **What `v` shows to `g` and to `i`** for the second kind of colours. -/
theorem CutsBareOdd.shown (C : CutsBareOdd r α c b b' l l' g v i) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hj : InHalf r α c b j) (sj : CutsRestShield r α c b' l' j) (jv : v ≠ j) (hl : r.Looks t j) :
    (tgt r α c (t + 1) j).2 = (plc r α c t j).2 ∨ ∃ A, A = (plc r α c t v).2 + rk (palette w.1.col) (w.1.col v) - rk (palette w.1.col) (w.1.col l) ∧ |(plc r α c t j).2 - A| ≤ 1 / 4 ∧
      ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) j).2 = (plc r α c t j).2 + β * (A + s - (plc r α c t j).2) ∧ -(1 / 4) ≤ s ∧ s ≤ 0 :=
  (cutsBare_own D tm home hj sj hl).imp id fun ⟨R, _, own, others, m⟩ => ⟨R, others v C.mem C.sh' jv, own, m⟩

/-- **What `g` and `i` show to `v`** for the second kind of colours. -/
theorem CutsBareOdd.sees (C : CutsBareOdd r α c b b' l l' g v i) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hl : r.Looks t v) :
    (tgt r α c (t + 1) v).2 = (plc r α c t v).2 ∨ ((plc r α c t i).2 = (plc r α c t g).2 + rk (palette w.1.col) (w.1.col v) - rk (palette w.1.col) (w.1.col l) ∧ |(plc r α c t v).2 - (plc r α c t i).2| ≤ 1 / 4 ∧
      ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) v).2 = (plc r α c t v).2 + β * ((plc r α c t i).2 + s - (plc r α c t v).2) ∧ -(1 / 4) ≤ s ∧ s ≤ 0) := by
  rcases cutsBare_own D tm home C.mem C.sh' hl with h | ⟨R, -, own, others, m⟩
  · exact .inl h
  have h1 := others i C.mem' C.shi (cutsBare_ne C.lt').symm
  have h2 := others g C.near C.sh (cutsBare_ne C.lt)
  have h3 := cutsBare_same C.own
  have h4 := cutsBare_same C.same
  obtain rfl : R = (plc r α c t i).2 := by linarith
  refine .inr ⟨?_, own, m⟩
  rw [h4] at h2
  exact h2

/-- **One event in the first state**: it lasts, or the state `CutsDownPart` or `CutsBareLow` holds already. -/
theorem cutsBare_pair (S : CutsDownPair r α c b H l g v i t) (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hu : Hues r α c) (C : CutsBareOdd r α c b b' l l' g v i) :
    CutsDownPair r α c b H l g v i (t + 1) ∨ CutsDownPart r α c b H l g v i t ∨ CutsBareLow r α c b H l g v t := by
  have D := O.duo
  have ne : ∀ {i j}, |(plc r α c 0 i).1 - b| < |(plc r α c 0 j).1 - b| → i ≠ j := fun h e' => by rw [e'] at h; exact lt_irrefl _ h
  obtain ⟨h1, h2⟩ := S.rest
  have vH : H - 1 / 2 ≤ (plc r α c t v).2 := by linarith
  -- the ranks
  have dn : rk (palette w.1.col) (w.1.col v) ≠ rk (palette w.1.col) (w.1.col l) := fun h => C.ne (rk_inj (mem_palette _ _) (mem_palette _ _) h)
  have rank : ∀ {A y : ℝ}, A = y + rk (palette w.1.col) (w.1.col v) - rk (palette w.1.col) (w.1.col l) →
      (rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col v) ∧ y + 1 ≤ A) ∨ (¬ rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col v) ∧ A ≤ y - 1) := fun {A y} h => by
    rcases lt_or_gt_of_ne dn with k | k
    · have : (rk (palette w.1.col) (w.1.col v) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast k
      exact .inr ⟨k.le.not_gt, by linarith⟩
    · have : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col v) := by exact_mod_cast k
      exact .inl ⟨k, by linarith⟩
  have part : ((plc r α c t i).2 = (plc r α c t g).2 + rk (palette w.1.col) (w.1.col v) - rk (palette w.1.col) (w.1.col l) ∧ |(plc r α c t v).2 - (plc r α c t i).2| ≤ 1 / 4) → CutsDownPart r α c b H l g v i t := fun ⟨k1, k2⟩ => by
    rw [h1] at k2
    obtain ⟨k3, k4⟩ := abs_le.1 k2
    rcases rank k1 with ⟨k5, k6⟩ | ⟨-, k6⟩
    · have := S.sink k5
      exact ⟨k5, ⟨by linarith, by linarith⟩, ⟨vH, by linarith⟩, S.high, S.up, S.lead⟩
    · linarith [S.top.1]
  -- the follower `v`
  have hv : ((plc r α c (t + 1) v).2 = H ∧ (tgt r α c (t + 1) v).2 = H) ∨ CutsDownPart r α c b H l g v i t ∨ CutsBareLow r α c b H l g v t := by
    rcases D.one t v with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k : (plc r α c (t + 1) v).2 = (plc r α c t v).2 + β * ((tgt r α c t v).2 - (plc r α c t v).2) := by rw [e1]; rfl
      rw [e2, k, h1, h2]; exact .inl ⟨by ring, rfl⟩
    rw [e1]
    rcases cutsDown_look O ht W.place C.mem hl with h | ⟨tm, home⟩ | ⟨-, z, h⟩
    · exact .inl ⟨h1, h.trans h1⟩
    · rcases C.sees D tm home hl with h | ⟨k1, k2, -⟩
      · exact .inl ⟨h1, h.trans h1⟩
      · exact .inr (.inl (part ⟨k1, k2⟩))
    · exact .inr (.inr (cutsBare_falls S.up (h v C.mem.1 vH (S.lead (.inl z)).1 g C.near C.lt) z (.inl (by rw [h1, h2]))))
  rcases hv with hv | hv
  swap
  · exact .inr hv
  -- the follower `i`
  rcases W.above O ht S.lead C.mem.1 vH C.near C.mem' (C.lt.trans C.lt') S.high (fun hl tm home => by
    rcases C.shown D tm home C.mem' C.shi (ne C.lt') hl with h | ⟨A, eA, k2, β, s, b0, b1, ez, s0, -⟩
    · rw [h]; exact S.high.1
    · rw [h1] at eA
      have k3 := (abs_le.1 k2).2
      have k4 := S.high.1
      rcases rank eA with ⟨-, k6⟩ | ⟨-, k6⟩
      · rw [ez]
        nlinarith [mul_nonneg b0 (by linarith : 0 ≤ A + s - (H - 1 / 4)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k4)]
      · linarith) with hi | ⟨h, z⟩
  swap
  · exact .inr (.inr (cutsBare_falls S.up h z (.inl (by rw [h1, h2]))))
  -- the follower `g`
  have hg := W.below O ht C.near S.top fun hl tm home => by
    rcases C.shown D tm home C.near C.sh (ne C.lt).symm hl with h | ⟨A, eA, k2, β, s, b0, b1, ez, -, s1⟩
    · rw [h]; exact S.top.1
    · rw [h1] at eA
      have k3 := (abs_le.1 k2).1
      have k4 := S.top.1
      rcases rank eA with ⟨-, k6⟩ | ⟨-, k6⟩
      · linarith
      · rw [ez]
        nlinarith [mul_nonneg b0 (by linarith : 0 ≤ H - (A + s)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k4)]
  refine .inl ⟨hv, hg, hi, cutsBare_near O ht W.place C.toCutsBareBase S.up, fun k => ?_, S.lead.next O ht hu W.place C.mem.1 vH⟩
  have sk := S.sink k
  rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    rw [e2, k]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 sk)]
  rw [e1]
  rcases cutsDown_look O ht W.place C.near hl with h | ⟨tm, home⟩ | ⟨h, -⟩
  · exact h.le
  · rcases C.shown D tm home C.near C.sh (ne C.lt).symm hl with h | ⟨A, eA, k2, -⟩
    · exact h.le
    · rw [h1] at eA
      have k3 := (abs_le.1 k2).1
      have k4 := S.top.1
      rcases rank eA with ⟨-, k6⟩ | ⟨k5, -⟩
      · linarith
      · exact absurd k k5
  · exact h

/-- **One event in the second state**: it lasts, or `CutsBareLow` holds already. -/
theorem cutsBare_part (S : CutsDownPart r α c b H l g v i t) (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hu : Hues r α c) (C : CutsBareOdd r α c b b' l l' g v i) :
    CutsDownPart r α c b H l g v i (t + 1) ∨ CutsBareLow r α c b H l g v t := by
  have D := O.duo
  have ne : ∀ {i j}, |(plc r α c 0 i).1 - b| < |(plc r α c 0 j).1 - b| → i ≠ j := fun h e' => by rw [e'] at h; exact lt_irrefl _ h
  have d1 : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col v) := by exact_mod_cast S.rank
  have v1 := S.mid.1
  have i1 := S.high.1
  have g1 := S.low.1
  rcases W.above O ht S.lead C.mem.1 v1 C.near C.mem C.lt S.mid (fun hl tm home => by
    rcases C.sees D tm home hl with h | ⟨-, -, β, s, b0, b1, ez, s0, -⟩
    · rw [h]; exact v1
    · rw [ez]
      nlinarith [mul_nonneg b0 (by linarith : 0 ≤ (plc r α c t i).2 + s - (H - 1 / 2)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 v1)]) with hv | ⟨h, z⟩
  swap
  · exact .inr (cutsBare_falls S.up h z (.inr ⟨d1, cutsBare_same C.same, v1⟩))
  rcases W.above O ht S.lead C.mem.1 v1 C.near C.mem' (C.lt.trans C.lt') S.high (fun hl tm home => by
    rcases C.shown D tm home C.mem' C.shi (ne C.lt') hl with h | ⟨A, eA, -, β, s, b0, b1, ez, s0, -⟩
    · rw [h]; exact i1
    · rw [ez]
      nlinarith [mul_nonneg b0 (by linarith : 0 ≤ A + s - (H - 1 / 4)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)]) with hi | ⟨h, z⟩
  swap
  · exact .inr (cutsBare_falls S.up h z (.inr ⟨d1, cutsBare_same C.same, v1⟩))
  refine .inl ⟨S.rank, W.below O ht C.near S.low fun hl tm home => ?_, hv, hi, cutsBare_near O ht W.place C.toCutsBareBase S.up, S.lead.next O ht hu W.place C.mem.1 v1⟩
  rcases C.shown D tm home C.near C.sh (ne C.lt).symm hl with h | ⟨A, eA, k2, -⟩
  · rw [h]; exact g1
  · linarith [(abs_le.1 k2).1]

/-! ## 4. `l'` leaves its end -/

/-- **The frame of the wait.**  `l'` is at its end with an old target outside, level with `H`.  If a condition `S` lasts while `l'` waits, and gives `CutsDownGone` when `l'` has left, then the start is over in time. -/
theorem cutsBare_wait_ends {S : ℕ → Prop} (O : Opn r α c e b b' l l' T) (hg : Fo r α c g) (hv : Fo r α c v) (hi : Fo r α c i) (W : CutsDownWait r α c b' H l' l' P s) (P0 : 0 < offs b' P.1 ∧ P.2 = H) (S0 : S s)
    (next : ∀ t ≤ T, CutsDownWait r α c b' H l' l' P t → S t → S (t + 1))
    (leave : ∀ t ≤ T, (0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H) → tgt r α c t l' = P → S t → CutsDownGone r α c b b' H l l' g v i t) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → t ≤ T → (CutsDownWait r α c b' H l' l' P t ∧ S t) ∨ ∃ τ, τ ≤ t ∧ CutsDownGone r α c b b' H l l' g v i τ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨W, S0⟩
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with ⟨W, S⟩ | ⟨τ, k1, k2⟩
      swap
      · exact .inr ⟨τ, by omega, k2⟩
      have S' := next t (by omega) W S
      obtain ⟨m1, m2 | ⟨m2, m3, m4⟩⟩ := cutsRest_leave D W.place W.aim ⟨P0.1, P0.2.le⟩
      · exact .inl ⟨⟨m2, m1, by rw [m1, m2]; exact P0.2.le⟩, S'⟩
      · exact .inr ⟨t + 1, le_rfl, leave (t + 1) h ⟨m2, le_antisymm m4 (P0.2 ▸ m3)⟩ m1 S'⟩
  rcases all x x1 (by omega) with ⟨W', -⟩ | ⟨τ, h1, h2 | ⟨a, h2⟩ | h2⟩
  · have q := W'.place
    rw [x3, W.aim] at q
    have h0 := P0.1
    rw [q, offs_base D.b0'] at h0
    exact lt_irrefl _ h0
  · exact h2.ends O hv hB hN hJ (epochs_earlier (by omega : τ ≤ u) hE)
  · exact h2.ends O hg hB hN hJ (epochs_fewer (epochs_earlier (by omega : τ ≤ u) hE) (by omega))
  · exact h2.ends O hg hi hB hN hJ (epochs_fewer (epochs_earlier (by omega : τ ≤ u) hE) (by omega))

/-- In the state `CutsBareLow` with `l'` outside at the height `H` no homecoming can come. -/
theorem CutsBareLow.leaves (S : CutsBareLow r α c b H l g v t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : InHalf r α c b g) (P0 : 0 < offs b' P.1 ∧ P.2 = H)
    (h : 0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H) (m : tgt r α c t l' = P) : ∃ a, CutsWayOut r α c b b' a (H - 1) l l' g t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨k1, k2⟩ := cutsWay_span O hg.1 t ht
  refine ⟨min (plc r α c t g).2 (tgt r α c t g).2, ⟨h.1, by rw [m]; exact P0.1⟩, ⟨min_le_left _ _, min_le_right _ _⟩, ?_, .inl ⟨⟨S.level.1, S.out⟩, ?_, ?_⟩⟩
  · rcases min_choice (plc r α c t g).2 (tgt r α c t g).2 with h | h <;> rw [h] <;> constructor <;> linarith
  · rw [h.2]; linarith
  · rw [m, P0.2]; linarith

/-- **`l'` at its end with an old target outside, level with `H`, and the first kind of colours**: over in time. -/
theorem cutsBare_cast_ends (O : Opn r α c e b b' l l' T) (hu : Hues r α c) (C : CutsBareCast r α c b b' l l' g v q) (W : CutsDownWait r α c b' H l' l' P s) (P0 : 0 < offs b' P.1 ∧ P.2 = H)
    (S : CutsDownHigh r α c b H l g v q s) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  refine cutsBare_wait_ends (i := v) (S := fun t => CutsDownHigh r α c b H l g v q t ∨ CutsBareLow r α c b H l g v t) O C.near.1 C.mem.1 C.mem.1 W P0 (.inl S)
    (fun t ht W S => ?_) (fun t ht h m S => ?_) hB hN hJ hE
  · rcases S with S | S
    · exact (cutsBare_high S O ht hu W.place C).imp id fun S => S.next O ht W.place C.toCutsBareBase
    · exact .inr (S.next O ht W.place C.toCutsBareBase)
  · rcases S with S | S
    · exact .inl ⟨⟨h.1, h.2.le⟩, by rw [m]; exact ⟨P0.1, P0.2.le⟩, S.rest.1.ge, S.rest.2.ge⟩
    · exact .inr (.inl (S.leaves O ht C.near P0 h m))

/-- **`l'` at its end with an old target outside, level with `H`, and the second kind of colours**: over in time. -/
theorem cutsBare_odd_ends (O : Opn r α c e b b' l l' T) (hu : Hues r α c) (C : CutsBareOdd r α c b b' l l' g v i) (W : CutsDownWait r α c b' H l' l' P s) (P0 : 0 < offs b' P.1 ∧ P.2 = H)
    (S : CutsDownPair r α c b H l g v i s) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  refine cutsBare_wait_ends (S := fun t => CutsDownPair r α c b H l g v i t ∨ CutsDownPart r α c b H l g v i t ∨ CutsBareLow r α c b H l g v t) O C.near.1 C.mem.1 C.mem'.1 W P0 (.inl S)
    (fun t ht W S => ?_) (fun t ht h m S => ?_) hB hN hJ hE
  · have late : CutsDownPart r α c b H l g v i t ∨ CutsBareLow r α c b H l g v t → CutsDownPart r α c b H l g v i (t + 1) ∨ CutsBareLow r α c b H l g v (t + 1) := fun S => by
      rcases S with S | S
      · exact (cutsBare_part S W O ht hu C).imp id fun S => S.next O ht W.place C.toCutsBareBase
      · exact .inr (S.next O ht W.place C.toCutsBareBase)
    rcases S with S | S
    · exact (cutsBare_pair S W O ht hu C).imp id late
    · exact .inr (late S)
  · rcases S with S | S | S
    · exact .inl ⟨⟨h.1, h.2.le⟩, by rw [m]; exact ⟨P0.1, P0.2.le⟩, S.rest.1.ge, S.rest.2.ge⟩
    · exact .inr (.inr ⟨⟨h.1, by rw [m]; exact P0.1⟩, S.low, by linarith [S.high.1], by linarith [S.high.2]⟩)
    · exact .inr (.inl (S.leaves O ht C.near P0 h m))

/-! ## 5. The choice of the followers, and the cut of `CutsDown` -/

/-- **The choice**: in `CutsWay`, if the whole half of `l` is shielded from `l'`, there are followers of the first or of the second kind of colours, and `v` rests on `H`; for the second kind `g` rests on `H` too. -/
theorem cutsBare_cast (h : CutsWay r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (sh : ∀ {i}, InHalf r α c b i → CutsRestShield r α c b' l' i) :
    (∃ g v q, CutsBareCast r α c b b' l l' g v q ∧ ((plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H) ∧ InHalf r α c b q) ∨
      ∃ g v i, CutsBareOdd r α c b b' l l' g v i ∧ ((plc r α c t g).2 = H ∧ (tgt r α c t g).2 = H) ∧ (plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H := by
  have K := h.rest.last.ends.cuts
  have mk : ∀ {g v}, InHalf r α c b g → InHalf r α c b v → |(plc r α c 0 g).1 - b| < |(plc r α c 0 v).1 - b| → CutsBareBase r α c b b' l' g v := fun hg hv a => ⟨hg, hv, sh hg, sh hv, a⟩
  have shield : ∀ {g v}, InHalf r α c b g → InHalf r α c b v → |(plc r α c 0 g).1 - b| < |(plc r α c 0 v).1 - b| → w.1.col g = w.1.col l → ((plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H) →
      ∃ g v q, CutsBareCast r α c b b' l l' g v q ∧ ((plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H) ∧ InHalf r α c b q := fun {g v} hg hv a cg rv =>
    ⟨g, v, v, ⟨mk hg hv a, .inl ⟨g, cutsBare_ne a, hg.1, cg, a⟩⟩, rv, hv⟩
  by_cases hM : Mixed r α c b
  · -- the whole half rests on `H`
    left
    have S := K.mixed hM
    have rest : ∀ {j}, InHalf r α c b j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H := fun {j} hj => by
      rcases S.kept.1 j hj.1 with k | k
      · obtain ⟨p, p', a1, a2, a3, a4, a5⟩ := hM j
        exact k.2 (.inl ⟨p, p', a1, a2, a3.1, a4.1, a5⟩)
      · exact absurd rfl (cutsDown_ne D hj ⟨hj.1, k.1⟩)
    obtain ⟨p, q, k, ⟨hp, hq, hk⟩, a1, a2⟩ := cutsDown_three D n8 tm
    by_cases hc : w.1.col q = w.1.col l
    · exact shield hq hk a2 hc (rest hk)
    · exact ⟨p, k, q, ⟨mk hp hk (a1.trans a2), .inr ⟨⟨hq, sh hq, cutsBare_ne a2⟩, a1, hc⟩⟩, rest hk, hq⟩
  obtain ⟨g, g', C, S⟩ := K.state hM
  rcases C.kind with ⟨-, p, k, ⟨hp, cp⟩, ⟨hk, ck⟩, a1, a2⟩ | ⟨gg, cc, i, hi, ci⟩
  · left
    by_cases hc : w.1.col g = w.1.col l
    · exact shield hp C.mg a1 (cp.trans hc) (S.rest g (.inl rfl))
    · exact ⟨p, g, k, ⟨mk hp C.mg a1, .inr ⟨⟨hk, sh hk, (cutsBare_ne a2).symm⟩, a1.trans a2, fun h => hc (ck.symm.trans h)⟩⟩, S.rest g (.inl rfl), hk⟩
  obtain ⟨u, v, hu, hv, uv, cu, ru, rv, ciu⟩ : ∃ u v, InHalf r α c b u ∧ InHalf r α c b v ∧ |(plc r α c 0 u).1 - b| < |(plc r α c 0 v).1 - b| ∧ w.1.col u = w.1.col v ∧
      ((plc r α c t u).2 = H ∧ (tgt r α c t u).2 = H) ∧ ((plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H) ∧ w.1.col i ≠ w.1.col v := by
    rcases cutsDown_dist D tm C.mg C.mg' gg with a | a
    · exact ⟨g, g', C.mg, C.mg', a, cc.symm, S.rest g (.inl rfl), S.rest g' (.inr rfl), fun h => ci (h.trans cc)⟩
    · exact ⟨g', g, C.mg', C.mg, a, cc, S.rest g' (.inr rfl), S.rest g (.inl rfl), ci⟩
  by_cases hc : w.1.col v = w.1.col l
  · exact .inl (shield hu hv uv (cu.trans hc) rv)
  by_cases a1 : ∃ x, InHalf r α c b x ∧ |(plc r α c 0 x).1 - b| < |(plc r α c 0 u).1 - b|
  · obtain ⟨x, hx, a1⟩ := a1
    exact .inl ⟨x, v, u, ⟨mk hx hv (a1.trans uv), .inr ⟨⟨hu, sh hu, cutsBare_ne uv⟩, a1, fun h => hc (cu.symm.trans h)⟩⟩, rv, hu⟩
  push Not at a1
  by_cases a2 : ∃ x, InHalf r α c b x ∧ x ≠ u ∧ x ≠ v ∧ w.1.col x ≠ w.1.col l
  · obtain ⟨x, hx, xu, xv, cx⟩ := a2
    have a3 := (cutsDown_dist D tm hu hx xu.symm).resolve_right (not_lt.2 (a1 x hx))
    exact .inl ⟨u, v, x, ⟨mk hu hv uv, .inr ⟨⟨hx, sh hx, xv⟩, a3, cx⟩⟩, rv, hx⟩
  push Not at a2
  have iu : i ≠ u := fun h => ciu (by rw [h, cu])
  have iv : i ≠ v := fun h => ciu (by rw [h])
  have cl := a2 i hi iu iv
  rcases cutsDown_dist D tm hi hv iv with a3 | a3
  · exact .inl (shield hi hv a3 cl rv)
  · exact .inr ⟨u, v, i, ⟨mk hu hv uv, hi, sh hi, a3, cu, hc, cl⟩, ru, rv⟩

/-- **The state at the start**: `CutsWay`, `l'` at its end with its target outside: the target is level with `H`, the followers have two colours, and the half of `l` is on `H`, each target at most `1/4` above. -/
theorem cutsBare_ready (h : CutsWay r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) :
    Team (plc r α c t) w.1.col e ∧ (tgt r α c t l').2 = H ∧ Hues r α c ∧ (∀ j, InHalf r α c b j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2 + 1 / 4) ∧ CutsDownLead r α c b H l t := by
  have S := h.rest.last.ends.cuts.spoilt.toSpoils
  have tm := SevenLastMono.team_in D (by rw [S.rest.1, offs_base D.b0]) (by rw [p, offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  have q := course_level h.rest.last.ends.cuts.course D p o
  have Sv : Serve w.1.col (plc r α c t) (plc r α c t) H := by
    refine (S.serv.1.resolve_right fun F => ?_).1
    obtain ⟨j, -, -, ⟨hj, -⟩, -⟩ := cutsDown_three D n8 tm
    have h1 := (abs_le.1 (F.foll j (D.inner t hj.1).foll).2.1).2
    have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
    have h3 := (abs_le.1 (S.half j hj).1).1
    unfold gap rowOf row at h1
    linarith
  have half : ∀ {j}, InHalf r α c b j → (plc r α c t j).2 = H := fun {j} hj => by
    have ff := (D.inner t hj.1).foll
    have k1 := row_under (w := w) H j
    have k2 := (abs_le.1 (S.half j hj).1).1
    rcases (Sv.foll j ff).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, p, hp, ho, hs, -⟩
    · exact h
    · linarith
    · exfalso
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no_signal_home tm D.even hp.1 S.rest.1 ff ho hs
      · exact cutsDown_ne D hj ⟨hj.1, by rw [← D.column t hj.1]; exact ho⟩ rfl
  have hu : Hues r α c := by
    obtain ⟨p, p', f1, f2, ne⟩ := Sv.two
    exact ⟨p, p', D.inner 0 (inner_of tm f1), D.inner 0 (inner_of tm f2), ne⟩
  refine ⟨tm, q, hu, fun j hj => ⟨half hj, ?_⟩, fun _ => by rw [S.rest.1, S.rest.2]; exact ⟨le_rfl, le_rfl⟩⟩
  have := (abs_le.1 (S.half _ hj).2).2
  rw [half hj]; linarith

/-- **`l'` at its end with an old target outside, in `CutsWay`; some follower of its half has its colour**: over in time, for every even `n ≥ 8` and any colours.  This contains `cutsDown_ends`. -/
theorem cutsBare_ends (h : CutsWay r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) (hj : InHalf r α c b' j)
    (cj : w.1.col j = w.1.col l') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) t T) : False := by
  have D := O.duo
  obtain ⟨tm, q, hu, half, L⟩ := cutsBare_ready h D n8 p o
  have S := h.rest.last.ends.cuts.spoilt.toSpoils
  have W : CutsDownWait r α c b' H l' l' (tgt r α c t l') t := ⟨p, rfl, by rw [q, p]⟩
  rcases cutsBare_cast h D n8 tm (fun hi => cutsRest_shield D.symm hj cj hi) with ⟨g, v, q', C, rv, hq⟩ | ⟨g, v, i, C, rg, rv⟩
  · exact cutsBare_cast_ends O hu C W ⟨o, q⟩ ⟨rv, .inr (S.half q' hq), (half g C.near).2, L⟩ hB hN hJ hE
  · have hi := (abs_le.1 (S.half i C.mem').2).1
    exact cutsBare_odd_ends O hu C W ⟨o, q⟩ ⟨rv, ⟨rg.1.le, rg.2.le⟩, ⟨by rw [(half i C.mem').1]; linarith, by linarith⟩, (half g C.near).2, fun _ => by rw [rg.1, rg.2], L⟩ hB hN hJ hE

/-- **`l'` at its end with an old target outside, in `CutsWay`; some follower of the half of `l` rests on `H` and is shielded from both leaders**: over in time. -/
theorem cutsBare_rest_ends (h : CutsWay r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) (hv : InHalf r α c b v)
    (rv : (tgt r α c t v).2 = H) (h1 : CutsRestShield r α c b l v) (h2 : CutsRestShield r α c b' l' v) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) t T) : False := by
  have D := O.duo
  obtain ⟨-, q, hu, half, L⟩ := cutsBare_ready h D n8 p o
  obtain ⟨g, -, g2, -, g4⟩ := id h1
  have on : OnCol w.1.n (plc r α c 0 v).1 := ⟨e v, (e v).2, Settle.inner_at D.n5 (D.cells 0) hv.1⟩
  have hg : InHalf r α c b g := ⟨g2, by_contra fun h => lt_asymm g4 (own_closer (D.lead 0).1 on hv.2 h)⟩
  have C : CutsBareCast r α c b b' l l' g v v := ⟨⟨hg, hv, cutsBare_shield D g2 hv.1 g4 h2, h2, g4⟩, .inl h1⟩
  exact cutsBare_cast_ends O hu C ⟨p, rfl, by rw [q, p]⟩ ⟨o, q⟩ ⟨⟨(half v hv).1, rv⟩, .inl h1, (half g hg).2, L⟩ hB hN hJ hE

/-- **The residual of `CutsDown`, a condition on one state** (and on the columns and colours, which never change): `CutsDown`; and if `l'` is exactly at its end with its target outside, then no follower of its half has its colour, and no follower of the half of `l` that rests on `H` is
shielded from both leaders. -/
structure CutsBare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  down : CutsDown r α c b b' l l' H t
  hue : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ∀ j, InHalf r α c b' j → w.1.col j ≠ w.1.col l'
  free : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ∀ v, InHalf r α c b v → (tgt r α c t v).2 = H → CutsRestShield r α c b l v → ¬ CutsRestShield r α c b' l' v

/-- **`CutsDown` is over in time, or it is `CutsBare`** at the same time. -/
theorem cutsBare_of (h : CutsDown r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) t T) :
    CutsBare r α c b b' l l' H t :=
  ⟨h, fun p o _ hj cj => cutsBare_ends h.way O n8 p o hj cj hB hN hJ hE, fun p o _ hv rv h1 h2 => cutsBare_rest_ends h.way O n8 p o hv rv h1 h2 hB hN hJ hE⟩

/-- **With exactly two colours, in `CutsBare` with `l'` at its end and its target outside, the half of `l'` has one colour**, the one that `l'` does not have. -/
theorem CutsBare.one_hue (h : CutsBare r α c b b' l l' H t) (h2 : (palette w.1.col).card = 2) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) (hi : InHalf r α c b' i)
    (hj : InHalf r α c b' j) : w.1.col i = w.1.col j ∧ w.1.col i ≠ w.1.col l' := by
  have ci := h.hue p o i hi
  have cj := h.hue p o j hj
  refine ⟨by_contra fun k => ?_, ci⟩
  have := Finset.two_lt_card.2 ⟨_, mem_palette w.1.col i, _, mem_palette w.1.col j, _, mem_palette w.1.col l', k, ci, cj⟩
  omega

/-- The epochs of `cutsBare_rising`. -/
@[irreducible] def cutsBareRisingEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsDownRisingEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **From `Rising`: over in time, or a `Reunion`, or `CutsBare`.** -/
theorem cutsBare_rising (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsBareRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ CutsBare r α c b b' l l' H u) := by
  unfold cutsBareRisingEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, h1, h2, h3⟩ := cutsDown_rising (O.mono h0) n8 hB hN hJ h hE₁
  exact ⟨u, h1, h2.trans h0, h3.imp id fun h3 => cutsBare_of h3 O n8 hB hN hJ (epochs_earlier h2 hE₂)⟩

/-- **With exactly two colours only `CutsBare` is left.** -/
theorem cutsBare_rising_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsBareRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ CutsBare r α c b b' l l' H u := by
  obtain ⟨u, h1, h3, ⟨X, h4⟩ | h4⟩ := cutsBare_rising O n8 hB hN hJ h hE
  · have := h4.apart.three h.hues
    omega
  · exact ⟨u, h1, h3, h4⟩

/-! ## 6. The residual of case B with both leaders home -/

/-- **`CutsDownLeaves` with `CutsBare` in place of `CutsDown`.** -/
def CutsBareLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ CutsBare r α c b b' l l' H τ)))

/-- `CutsBareLeaves` is contained in `CutsDownLeaves`. -/
theorem CutsBareLeaves.down (h : CutsBareLeaves r α c b b' l l' H s T) : CutsDownLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => k.down⟩⟩

/-- `CutsDownLeaves` up to `T₁`, and `1 + (1 + goneEpochs)` more: `CutsBareLeaves`. -/
theorem cutsBareLeaves_of (h : CutsDownLeaves r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsBareLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · exact .inr ⟨τ, a1, a2.trans h0, a3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => cutsBare_of k O n8 hB hN hJ (epochs_earlier a2 hE)⟩⟩

/-- **`CutsDownBack` with `CutsBareLeaves` in place of `CutsDownLeaves`.** -/
structure CutsBareBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutsBareLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `CutsBareBack` is contained in `CutsDownBack`. -/
theorem CutsBareBack.down (h : CutsBareBack r α c b b' l l' X t T) : CutsDownBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.down⟩⟩, k'⟩) id⟩

/-- `CutsDownBack` up to `T₁`, and `1 + (1 + goneEpochs)` more: `CutsBareBack`. -/
theorem cutsBareBack_of (h : CutsDownBack r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsBareBack r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, k⟩, k'⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, k2⟩
  · exact .inl ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutsBareLeaves_of a3 O n8 hB hN hJ hE⟩⟩, k'⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `CutsBareBack`, or `InLess` as it is. -/
def CutsBareHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (CutsBareBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`CutsBareHome` is contained in `CutsDownHome`**, the residual of task 7999. -/
theorem CutsBareHome.down (h : CutsBareHome r α c b b' l l' t T) : CutsDownHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsBareBack.down id⟩

/-- The epochs of `cutsBare_over_or_home`. -/
def cutsBareHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsDownHomeEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `CutsBareHome` for one of the leaders.  This is `cutsDown_over_or_home` with `CutsBare` in place of `CutsDown`. -/
theorem cutsBare_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (cutsBareHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ CutsBareHome r α c b b' l l' t T ∨ CutsBareHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold cutsBareHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases cutsDown_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => cutsBareBack_of h O n8 hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => cutsBareBack_of h O.symm n8 hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsBare
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
