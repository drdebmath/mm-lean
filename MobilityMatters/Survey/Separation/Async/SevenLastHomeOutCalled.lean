module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutBack
public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightAligned

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Called` by an old target of `l`

Hub task 7844, after 7838 (`SevenLastHomeOutBack.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on item (1) of the task, the part of `Called` with all followers at rest and an old target of `l`: it is reduced to a false start or
to a condition on one later state, `Arrived`.  Items (2) and (3), an old target of a follower, are left as they are.

A **homecoming** (`HomeX`) on `H` is a state with all followers on `H` and each leader on its *home line*, from its *end* `(b, H)` on the base column to `2/5` outside with the slope `1/4`, not both at their ends.  A leader is *outside* if it is off its
base column on the side away from the followers, *inside* if it is off on the other side.  An *old target* is one from a look before the present state.  `Past` the home line is outside and below it, or more than `2/5` outside and at most `1/10` above `H`.

## Results

1. **`rest_ends`**: at *any* homecoming on `H` with `l'` outside at which all followers rest, whatever the old target of `l` is, the start is over in time, or one of two things happens in time:
   * a *false start* (`SomeFalse`): a leader begins a service while the other one still has an old target straight below; or
   * **`Arrived`**: all followers rest on `H`, `l'` rests exactly at its end `(b', H)`, `l` is not outside, and `l` is inside with its place or its target; or it is on its base column above `H`, and its target is outside or the followers have two colours;
     or place and target are on this column, the target above `H`, and the followers have two colours.
   `still_ends` is the same for any homecoming with all followers at rest, without the hypothesis on `l'`; then the leaders may have changed roles.
2. **`past_ends`**, an old target of `l` outside, in full: all followers rest on `H`, a leader is on or below its home line and not inside, and its target is `Past` the line.  Then the start is over in time, whatever the other leader does.
3. **The residual** (`over_or_outOld`, and `over_or_homeOld` for case B with both leaders home): over in time, or `OutOld`: as `OutCalled`, but `Called` is now `OldFoll` (an old target of a follower, as before) or `OldLead` (an old target of `l`, and after
   it a false start or `Arrived`).  `OutOld` is contained in `OutCalled` (`OutOld.outCalled`).

## Why

* **Three followers of one half** (`Trio`, `Holds.next`): for `n ≥ 8` the half of `l'` has three followers `g`, `k`, `q`, such that `q` has neither the colour of `g` nor that of `k`, or all have one colour and `g` is in the middle.  If they rest on `H`, then
  `g` rests as long as `l'` is not inside.  No signal of `l'` calls one of them, since a signal is inside; the signals of `l` are for the other half; and while a leader is outside nobody moves.  What is left is the final phase, with both leaders on their
  base columns, in which only the closest follower to a base may be up to `1/4` off its row.  With two colours, two robots of different colours within `1/4` of one height are not both by their rows; with one colour the one in the middle is not the closest.
* **An old target outside**: `g` rests until `l` has got there; then `SevenLastHomeOutBack.gone_ends` applies.
* **While a leader is outside** (`look_tame`): all followers rest, no view is good, and a leader that looks goes along its home line, or straight down, or level (`Tame`).  So a leader that is outside comes back only along its home line, exactly to its end
  (`Tame.back`).  If a leader is outside for ever, there is a homecoming after `l` has looked, and `meet` ends the start or gives a false start; or there is none, and `SevenLastHomeAlone.blind_over` ends the start.
* **The first time that nobody is outside**, one leader has just come home and rests at its end.  If it is `l`, then `l'` is on or below its line, and `meet` applies.  If it is `l'`, then `meet` applies too, unless `l` is as in `Arrived` (`arrives`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Low* is `hB : Low`
(at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Eight* is `n8 : 8 ≤ n`.  *Rest* is `F : AllAt` (all followers on `H` with their targets).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeOld`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeOld` for one of the two leaders; `oldEpochs` |
| **`over_or_outOld`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutOld`; `oldEpochs` |
| `outOld_of` | Open (no `ht`), Eight, Low, `h : OutCalled` up to `σ`, `hE` from `σ` on | PROVED: `OutOld`; `homeEpochs` |
| `OutOld.outCalled` | `h : OutOld` | PROVED: `OutCalled` |
| **`called_cases`** | Open (no `ht`), Eight, Low, `h : Called` at `s`, `hE` | PROVED: `OldFoll` or `OldLead`; `homeEpochs` |
| **`rest_ends`** | Open (no `ht`), Eight, Low, `hH : HomeX` at `s`, `rest` (all targets of followers are on `H`), `out` (`l'` is outside), `hE` | PROVED: `SomeFalse`, or `Arrived` at some `τ`; `homeEpochs` |
| `still_ends` | as `rest_ends`, without `out` | PROVED: the same, for one of the two orders of the leaders; `homeEpochs` |
| `arrives` | Open (no `ht`), Eight, Low, Rest, `home` (`l'` rests at its end), `o` (`l` is not outside), `h` (`Tame` or `Unmoved`, for `l`), `hE` | PROVED: `SomeFalse` or `Arrived`; `dropEpochs` |
| `meet` | Open (no `ht`), Eight, Low, Rest, `p`, `p'` (both leaders `Beneath`), `h`, `h'` (each is `Along`, or its target is `Past`, or it `Sinks`), `some` (not both sink), `hE` | PROVED: `SomeFalse`; `dropEpochs` |
| `sinks_ends` | Open (no `ht`), Eight, Low, Rest, `h : Sinks` for `l`, `h' : Along` for `l'`, `hE` | PROVED: a false start; `dropEpochs` |
| `quiet_ends` | Open (no `ht`), Eight, Low, Rest, `h1 : ¬ Hues` (one colour), `p`, `z`, `p'`, `z'` (places and targets of the leaders on their base columns), `hE` | PROVED: contradiction; `dropEpochs` |
| **`past_ends`** | Open (no `ht`), Eight, Low, Rest, `hp : Beneath`, `hz : Past` (place and target of `l'`), `hE` | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| **`Holds.next`** | Open, `h : Holds`, `C : Trio`, `h0` (`l'` is not inside) | PROVED, one event |
| `look_half` | Open, `h0`, `hi`, `ho` (a follower of the half of `l'`), `hl` (it looks) | PROVED, one look |
| `trio_ex` | Duo, Eight | PROVED: each half has a `Trio` |
| `look_tame` | Open, `hl` (`l'` looks), Rest, `out` (a leader is outside) | PROVED, one look |
| `AllAt.next` | Open, Rest, `out` (a leader is outside) | PROVED, one event |
| `AllAt.home` | Duo, Rest, `hH` (a homecoming) | PROVED, one state |
| `ends_of`; `between`; `farther`, `apart` | Duo; also `hf` (a follower); also `hg` (another one), and `h` (nearer to a base) or `ne`, `hβ` (two robots, a base) | PROVED, places at time `0` |
| `Tame.back` | `hb : b ≠ 0`, `h : Tame`, `h0` (the place is outside), `b0`, `b1`, `h1` (a point of the way is not) | PROVED: numbers |
| `Tame.cases`, `Tame.mix`, `Unmoved.mix`, `Along.mix`, `Beneath.mix`, `Beneath.of_line`, `Beneath.of_past`, `along_base`, `At.by` | as stated | PROVED: numbers, or one state |
| `Beneath`, `Along`, `Sinks`, `Tame`, `Unmoved`, `At`, `By`, `AllAt`, `Trio`, `Holds`, `SomeFalse`, `Arrived`, `OldFoll`, `OldLead`, `OutOld`, `HomeOld`, `homeEpochs`, `oldEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **`Arrived`**: nothing is proved from it on.  Neither a run with it is given, nor a proof that there is none.  In it `l` is strictly inside (place or target), any colours; or on its base column above `H`, or with its target straight above, with two colours;
  or on its base column above `H` with a target outside, any colours.
* **A false start** (`SomeFalse`), of either leader, always after a homecoming with all followers at rest; and `Falsely`, taken over from `SevenLastHomeOutBack.lean`.  Nothing is proved from it on.
* **`OldFoll`, an old target of a follower**, items (2) and (3), taken over as it is, always with `l'` outside at its look:
  * some follower rests on `H` and `l` is at `(b, H)`, with any target that `kinds_home` allows;
  * some follower rests on `H` and `l` is `Homeward`, but the old target is not `Lone`;
  * all followers have a target off `H`, whatever `l` does.
* Whether `OutOld` occurs at a first last step.  That it is strictly smaller than `OutCalled` is not proved, only that it is contained in it.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeOld` is stated for one only.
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

namespace SevenLastHomeOutCalled

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues FalseStart Falls one_hue)
open SevenLastHomeOutBack (Past Homeward Falsely gone_ends goneEpochs dropEpochs look_out look_home kinds_home)
open SevenHaltSix (rim_base)

/-! ## 1. Place and target of a leader -/

/-- **Not inside, and not above the home line** of the base `b` for the height `H`; from `2/5` outside on the line is taken level. -/
def Beneath (b H : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ offs b p.1 ∧ p.2 ≤ H + min (2 / 5) (offs b p.1) / 4

/-- Place `p` and target `z` are on the home line, the target not farther out. -/
def Along (b H : ℝ) (p z : ℝ × ℝ) : Prop := SevenMixed.Line b H p ∧ SevenMixed.Line b H z ∧ offs b z.1 ≤ offs b p.1

/-- Place `p` and target `z` are on the base column, the place not above `H`, the target below. -/
def Sinks (b H : ℝ) (p z : ℝ × ℝ) : Prop := (offs b p.1 = 0 ∧ offs b z.1 = 0) ∧ p.2 ≤ H ∧ z.2 < H

/-- **The way of a leader that has looked beside followers at rest on `H`** without a good view: along its home line; or straight down; or level, outwards or, far below, to `2/5` or more; or to a target `Past` the line. -/
def Tame (b H : ℝ) (p z : ℝ × ℝ) : Prop :=
  Along b H p z ∨ (offs b z.1 = offs b p.1 ∧ z.2 ≤ p.2) ∨ (z.2 = p.2 ∧ (offs b p.1 ≤ offs b z.1 ∨ (2 / 5 ≤ offs b z.1 ∧ p.2 < H))) ∨ (Beneath b H p ∧ Past b H z)

/-- **The way of a leader with an old target from the end of its home line**: strictly inside, or straight up from `H` or more. -/
def Unmoved (b H : ℝ) (p z : ℝ × ℝ) : Prop :=
  (offs b p.1 ≤ 0 ∧ offs b z.1 < 0) ∨ ((offs b p.1 = 0 ∧ offs b z.1 = 0) ∧ H ≤ p.2 ∧ p.2 ≤ z.2)

section numbers

variable {b H β : ℝ} {p z : ℝ × ℝ}

theorem Beneath.of_line (h : SevenMixed.Line b H p) : Beneath b H p := ⟨h.1.1, by rw [min_eq_right h.1.2]; exact h.2.le⟩

theorem Beneath.of_past (h : Past b H z) : Beneath b H z := ⟨h.1.le, h.edge.2⟩

/-- The region of `Beneath` is convex. -/
theorem Beneath.mix (hb : b ≠ 0) (h : Beneath b H p) (h' : Beneath b H z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Beneath b H (partWay p z β) := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨h2, h3⟩ := h'
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  have c1 := sub_nonneg.2 b1
  have k1 : min (2 / 5) (offs b p.1) + β * (min (2 / 5) (offs b z.1) - min (2 / 5) (offs b p.1)) ≤ min (2 / 5) (offs b (partWay p z β).1) := by
    refine le_min ?_ ?_
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 (min_le_left (2 / 5) (offs b z.1))), mul_nonneg c1 (sub_nonneg.2 (min_le_left (2 / 5) (offs b p.1)))]
    · rw [e1]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 (min_le_right (2 / 5) (offs b z.1))), mul_nonneg c1 (sub_nonneg.2 (min_le_right (2 / 5) (offs b p.1)))]
  refine ⟨by rw [e1]; nlinarith [mul_nonneg b0 h2, mul_nonneg c1 h0], ?_⟩
  rw [e2]
  nlinarith [mul_nonneg b0 (sub_nonneg.2 h3), mul_nonneg c1 (sub_nonneg.2 h1)]

theorem Along.mix (hb : b ≠ 0) (h : Along b H p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Along b H (partWay p z β) z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.mix hb h2 b0 b1, h2, ?_⟩
  show _ ≤ offs b (_ + β * (_ - _))
  rw [offs_mix hb]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3)]

/-- `Tame` lasts on the way. -/
theorem Tame.mix (hb : b ≠ 0) (h : Tame b H p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Tame b H (partWay p z β) z := by
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  have c1 := sub_nonneg.2 b1
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (h.mix hb b0 b1)
  · exact .inr (.inl ⟨by rw [e1, h1]; ring, by rw [e2]; nlinarith [mul_nonneg c1 (sub_nonneg.2 h2)]⟩)
  · have e3 : (partWay p z β).2 = p.2 := by rw [e2, h1]; ring
    refine .inr (.inr (.inl ⟨h1.trans e3.symm, ?_⟩))
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact .inl (by rw [e1]; nlinarith [mul_nonneg c1 (sub_nonneg.2 h2)])
    · exact .inr ⟨h2, e3 ▸ h3⟩
  · exact .inr (.inr (.inr ⟨h1.mix hb (.of_past h2) b0 b1, h2⟩))

/-- `Unmoved` lasts on the way. -/
theorem Unmoved.mix (hb : b ≠ 0) (h : Unmoved b H p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Unmoved b H (partWay p z β) z := by
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  have c1 := sub_nonneg.2 b1
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
  · exact .inl ⟨by rw [e1]; nlinarith [mul_nonneg b0 (neg_nonneg.2 h2.le), mul_nonneg c1 (neg_nonneg.2 h1)], h2⟩
  · exact .inr ⟨⟨by rw [e1, h1, h2]; ring, h2⟩, by rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h4)], by rw [e2]; nlinarith [mul_nonneg c1 (sub_nonneg.2 h4)]⟩

/-- **The three ways from a place `Beneath` the line.** -/
theorem Tame.cases (hb : b ≠ 0) (h : Tame b H p z) (hp : Beneath b H p) : Along b H p z ∨ Past b H z ∨ Sinks b H p z := by
  obtain ⟨p0, p1⟩ := hp
  have down : offs b z.1 = offs b p.1 → z.2 ≤ p.2 → Along b H p z ∨ Past b H z ∨ Sinks b H p z := fun h1 h2 => by
    have h3 := h2.trans p1
    rcases h3.lt_or_eq with h4 | h4
    · rcases p0.eq_or_lt with h5 | h5
      · rw [← h5] at p1 h4 h1
        norm_num at p1 h4
        exact .inr (.inr ⟨⟨h5.symm, h1⟩, p1, h4⟩)
      · exact .inr (.inl ⟨h1 ▸ h5, .inl (by rw [h1]; exact h4)⟩)
    · have e : z = p := Prod.ext (offs_inj hb h1) (by linarith)
      rcases le_or_gt (offs b p.1) (2 / 5) with h5 | h5
      · have hL : SevenMixed.Line b H p := ⟨⟨p0, h5⟩, by rw [min_eq_right h5] at h4; rw [← e]; rw [h4, e]⟩
        exact .inl ⟨hL, e ▸ hL, e ▸ le_rfl⟩
      · refine .inr (.inl ⟨by rw [h1]; linarith, .inr ⟨h1 ▸ h5, ?_⟩⟩)
        rw [min_eq_left h5.le] at h4; linarith
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, h⟩
  · exact .inl h
  · exact down h1 h2
  · rcases h2 with h2 | ⟨h2, h3⟩
    · rcases h2.eq_or_lt with h2 | h2
      · exact down h2.symm h1.le
      refine .inr (.inl ⟨p0.trans_lt h2, ?_⟩)
      rcases lt_or_ge (offs b p.1) (2 / 5) with h4 | h4
      · left
        rw [min_eq_right h4.le] at p1
        have := lt_min h4 h2
        linarith
      · right
        rw [min_eq_left h4] at p1
        exact ⟨h4.trans_lt h2, by linarith⟩
    · refine .inr (.inl ⟨by linarith, .inl ?_⟩)
      rw [min_eq_left h2]; linarith
  · exact .inr (.inl h)

/-- **Only along its home line does a leader come back** from outside. -/
theorem Tame.back (hb : b ≠ 0) (h : Tame b H p z) (h0 : 0 < offs b p.1) (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : offs b (partWay p z β).1 ≤ 0) :
    partWay p z β = (b, H) ∧ z = (b, H) := by
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have no : ¬ 0 < offs b z.1 := fun h2 => by
    have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 h0) (neg_lt_zero.2 h2)
    linarith
  rcases h with h | ⟨h2, -⟩ | ⟨-, h2 | ⟨h2, -⟩⟩ | ⟨-, h2⟩
  · obtain ⟨a1, a2, a3⟩ := h.mix hb b0 b1
    have k1 := le_antisymm h1 a1.1.1
    have k2 := le_antisymm (a3.trans h1) a2.1.1
    exact ⟨Prod.ext (offs_inj hb (k1.trans (offs_base hb).symm)) (by rw [a1.2, k1]; ring), Prod.ext (offs_inj hb (k2.trans (offs_base hb).symm)) (by rw [a2.2, k2]; ring)⟩
  · exact absurd (h2 ▸ h0) no
  · exact absurd (h0.trans_le h2) no
  · exact absurd (by linarith) no
  · exact absurd h2.1 no

theorem along_base (b H : ℝ) : Along b H (b, H) (b, H) := ⟨SevenMixed.Line.base b H, SevenMixed.Line.base b H, le_rfl⟩

end numbers

/-! ## 2. Three followers of one half -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q i f : Fin w.1.n}
  {s t σ T N J τ : ℕ} {H B X : ℝ}

/-- Place and target of the robot `j` are at the height `H`. -/
def At (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (j : Fin w.1.n) : Prop := (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H

/-- Place and target of the robot `j` are within `1/4` of the height `H`. -/
def By (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (j : Fin w.1.n) : Prop := |(plc r α c t j).2 - H| ≤ 1 / 4 ∧ |(tgt r α c t j).2 - H| ≤ 1 / 4

theorem At.by (h : At r α c H t i) : By r α c H t i := by
  unfold By; rw [h.1, h.2]; norm_num

/-- **Three followers `g`, `k`, `q` of the half of the base `b'`**: `q` has neither the colour of `g` nor that of `k`; or all three have one colour, and `g` is between `k` and `q`. -/
structure Trio (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (g k q : Fin w.1.n) : Prop where
  foll : Fo r α c g ∧ Fo r α c k ∧ Fo r α c q
  own : Own b' (plc r α c 0 g).1 ∧ Own b' (plc r α c 0 k).1 ∧ Own b' (plc r α c 0 q).1
  ne : g ≠ k ∧ q ≠ g ∧ q ≠ k
  kind : (w.1.col q ≠ w.1.col g ∧ w.1.col q ≠ w.1.col k) ∨
    ((w.1.col k = w.1.col g ∧ w.1.col q = w.1.col g) ∧ |(plc r α c 0 k).1 - b'| < |(plc r α c 0 g).1 - b'| ∧ |(plc r α c 0 g).1 - b'| < |(plc r α c 0 q).1 - b'|)

/-- `g` rests on `H`, `k` and `q` are by it; if `q` has its own colour among the three, `k` rests on `H` too. -/
def Holds (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (g k q : Fin w.1.n) (t : ℕ) : Prop :=
  At r α c H t g ∧ By r α c H t k ∧ By r α c H t q ∧ (w.1.col q ≠ w.1.col g → At r α c H t k)

/-- The bases are the two ends, and a follower is between them. -/
theorem ends_of (D : Duo r α c e b b' l l') : (b = half w.1.n ∧ b' = -half w.1.n) ∨ (b = -half w.1.n ∧ b' = half w.1.n) := by
  have h1 := (base_even D.even).1 (D.lead 0).1
  have h2 := (base_even D.even).1 (D.lead' 0).1
  have h3 := D.ne
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) h3
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) h3

theorem between (D : Duo r α c e b b' l l') (hf : Fo r α c f) : -half w.1.n ≤ (plc r α c 0 f).1 ∧ (plc r α c 0 f).1 ≤ half w.1.n := by
  have h1 := Settle.inner_at D.n5 (D.cells 0) hf
  have h2 : ((e f : ℕ) : ℝ) + 1 ≤ w.1.n := by exact_mod_cast (e f).2
  have h3 : (0 : ℝ) ≤ ((e f : ℕ) : ℝ) := Nat.cast_nonneg _
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  rw [h1]
  constructor <;> linarith

/-- Nearer to one base is farther from the other. -/
theorem farther (D : Duo r α c e b b' l l') (hf : Fo r α c f) (hg : Fo r α c g) (h : |(plc r α c 0 f).1 - b'| < |(plc r α c 0 g).1 - b'|) :
    |(plc r α c 0 g).1 - b| < |(plc r α c 0 f).1 - b| := by
  obtain ⟨f1, f2⟩ := between D hf
  obtain ⟨g1, g2⟩ := between D hg
  rcases ends_of D with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at h <;> rw [h1]
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Two followers do not have the same distance to a base. -/
theorem apart (D : Duo r α c e b b' l l') (hf : Fo r α c f) (hg : Fo r α c g) (ne : f ≠ g) {β : ℝ} (hβ : β = b ∨ β = b') : |(plc r α c 0 f).1 - β| ≠ |(plc r α c 0 g).1 - β| := by
  intro h
  obtain ⟨f1, f2⟩ := between D hf
  obtain ⟨g1, g2⟩ := between D hg
  have key : (plc r α c 0 f).1 = (plc r α c 0 g).1 := by
    have h3 : β = half w.1.n ∨ β = -half w.1.n := by
      rcases ends_of D with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hβ with rfl | rfl <;> first
        | exact .inl h1
        | exact .inr h1
        | exact .inl h2
        | exact .inr h2
    rcases h3 with rfl | rfl
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h; linarith
  rw [Settle.inner_at D.n5 (D.cells 0) hf, Settle.inner_at D.n5 (D.cells 0) hg] at key
  have h4 : ((e f : ℕ) : ℝ) = (e g : ℕ) := by linarith
  exact ne (e.injective (Fin.ext (by exact_mod_cast h4)))

/-- **`n ≥ 8`: each half has a trio.** -/
theorem trio_ex (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ∃ g k q, Trio r α c b' g k q := by
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have hr : (8 : ℝ) ≤ w.1.n := by exact_mod_cast n8
  -- the follower at the distance `d` from the base
  have pick : ∀ d : ℕ, 1 ≤ d → d ≤ 3 → ∃ f, Fo r α c f ∧ Own b' (plc r α c 0 f).1 ∧ |(plc r α c 0 f).1 - b'| = d := by
    intro d d1 d3
    have d1' : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have d3' : (d : ℝ) ≤ 3 := by exact_mod_cast d3
    have main : ∀ i : ℕ, ∀ hi : i < w.1.n, ((i : ℝ) - half w.1.n = b' + d ∧ b' = -half w.1.n ∨ (i : ℝ) - half w.1.n = b' - d ∧ b' = half w.1.n) →
        ∃ f, Fo r α c f ∧ Own b' (plc r α c 0 f).1 ∧ |(plc r α c 0 f).1 - b'| = d := by
      intro i hi h
      have he : ((e (e.symm ⟨i, hi⟩) : ℕ) : ℝ) = i := by rw [Equiv.apply_symm_apply]
      have hf : Fo r α c (e.symm ⟨i, hi⟩) := by
        refine (Settle.inner_iff D.n5 (D.cells 0)).2 ?_
        rw [he, base_even D.even]
        rintro (h1 | h1) <;> rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> linarith
      have hx := Settle.inner_at D.n5 (D.cells 0) hf
      rw [he] at hx
      refine ⟨_, hf, ?_, ?_⟩
      · unfold Own
        rw [hx]
        rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2]; nlinarith
        · rw [h2]; nlinarith
      · rw [hx]
        rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, add_sub_cancel_left, abs_of_nonneg (by linarith)]
        · rw [h2, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by linarith)]
    rcases ends_of D with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact main d (by omega) (.inl ⟨by rw [h2]; ring, h2⟩)
    · refine main (w.1.n - 1 - d) (by omega) (.inr ⟨?_, h2⟩)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), h2, hh]; push_cast; ring
  obtain ⟨f₁, a1, a2, a3⟩ := pick 1 le_rfl (by omega)
  obtain ⟨f₂, b1, b2, b3⟩ := pick 2 (by omega) (by omega)
  obtain ⟨f₃, c1, c2, c3⟩ := pick 3 (by omega) le_rfl
  have n12 : f₁ ≠ f₂ := by rintro rfl; rw [a3] at b3; norm_num at b3
  have n13 : f₁ ≠ f₃ := by rintro rfl; rw [a3] at c3; norm_num at c3
  have n23 : f₂ ≠ f₃ := by rintro rfl; rw [b3] at c3; norm_num at c3
  by_cases h12 : w.1.col f₁ = w.1.col f₂
  · by_cases h13 : w.1.col f₃ = w.1.col f₁
    · exact ⟨f₂, f₁, f₃, ⟨b1, a1, c1⟩, ⟨b2, a2, c2⟩, ⟨n12.symm, n23.symm, n13.symm⟩, .inr ⟨⟨h12, h13.trans h12⟩, by rw [a3, b3]; norm_num, by rw [b3, c3]; norm_num⟩⟩
    · exact ⟨f₂, f₁, f₃, ⟨b1, a1, c1⟩, ⟨b2, a2, c2⟩, ⟨n12.symm, n23.symm, n13.symm⟩, .inl ⟨fun h => h13 (h.trans h12.symm), h13⟩⟩
  · by_cases h13 : w.1.col f₁ = w.1.col f₃
    · exact ⟨f₁, f₃, f₂, ⟨a1, c1, b1⟩, ⟨a2, c2, b2⟩, ⟨n13, n12.symm, n23⟩, .inl ⟨fun h => h12 h.symm, fun h => h12 (h13.trans h.symm)⟩⟩
    · exact ⟨f₂, f₃, f₁, ⟨b1, c1, a1⟩, ⟨b2, c2, a2⟩, ⟨n23, n12, n13⟩, .inl ⟨h12, h13⟩⟩

/-- **A look of a follower of the half of `l'`**, while `l'` is not inside: it stays, or both leaders are exactly on their base columns and it has read a final phase. -/
theorem look_half (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h0 : 0 ≤ offs b' (plc r α c t l').1) (hi : Fo r α c i) (ho : Own b' (plc r α c 0 i).1) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ ∃ a X, Views w.1.col (plc r α c t) i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c t i).2) ∧ |s| ≤ 1 / 4 ∧
      (s ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β|) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
    · exact hne hb'
  have views := fun home => SevenLastFalls.look_read tm D.even hi'.foll hT home
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, -⟩
  · exact .inl h
  · exact views h
  · exfalso
    have hβ : β = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol hi'.foll) hoβ (by rw [D.column t hi]; exact ho)
    subst hβ
    rcases D.third hp with ⟨h, -⟩ | ⟨-, rfl⟩
    · exact D.ne h.symm
    · exact SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) hoβ hi'.foll k1 k2 ((congrArg Prod.fst hs).symm.trans hb')

/-- **One event: the trio holds**, as long as `l'` is not inside.  Nothing is asked of `l` or of the other half. -/
theorem Holds.next (h : Holds r α c H g k q t) (C : Trio r α c b' g k q) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h0 : 0 ≤ offs b' (plc r α c t l').1) :
    Holds r α c H g k q (t + 1) := by
  have D := O.duo
  obtain ⟨⟨fg, fk, fq⟩, ⟨og, ok, oq⟩, ⟨gk, qg, qk⟩, kind⟩ := C
  obtain ⟨hg, hk, hq, hk'⟩ := h
  have X : ∀ {i}, Fo r α c i → (plc r α c t i).1 = (plc r α c 0 i).1 := fun hi => D.column t hi
  have Fl : ∀ {i}, Fo r α c i → Foll w.1.n (plc r α c t i).1 := fun hi => (D.inner t hi).foll
  -- moves, and looks that stay
  have mAt : ∀ {i}, At r α c H t i → (tgt r α c (t + 1) i = plc r α c t i ∨ (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i) ∨
      (tgt r α c (t + 1) i).2 = H) → At r α c H (t + 1) i := fun {i} h hh => by
    have pl : (plc r α c (t + 1) i).2 = H := by
      rcases D.one t i with ⟨β, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; show (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) = H; rw [h.1, h.2]; ring
      · rw [e1]; exact h.1
    rcases hh with hh | ⟨β, -, -, -, e2⟩ | hh
    · exact ⟨pl, by rw [hh]; exact h.1⟩
    · exact ⟨pl, by rw [e2]; exact h.2⟩
    · exact ⟨pl, hh⟩
  have mBy : ∀ {i}, By r α c H t i → (tgt r α c (t + 1) i = plc r α c t i ∨ (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i) ∨
      |(tgt r α c (t + 1) i).2 - H| ≤ 1 / 4) → By r α c H (t + 1) i := fun {i} h hh => by
    have pl : |(plc r α c (t + 1) i).2 - H| ≤ 1 / 4 := by
      rcases D.one t i with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; show |(plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) - H| ≤ 1 / 4
        obtain ⟨a1, a2⟩ := abs_le.1 h.1
        obtain ⟨a3, a4⟩ := abs_le.1 h.2
        rw [show (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) - H = ((plc r α c t i).2 - H) + β * (((tgt r α c t i).2 - H) - ((plc r α c t i).2 - H)) by ring]
        exact abs_le.2 (hull a1 a2 a3 a4 b0 b1)
      · rw [e1]; exact h.1
    rcases hh with hh | ⟨β, -, -, -, e2⟩ | hh
    · exact ⟨pl, by rw [hh]; exact h.1⟩
    · exact ⟨pl, by rw [e2]; exact h.2⟩
    · exact ⟨pl, hh⟩
  have two : ∀ {β p}, Leads (plc r α c t) β p → β = b ∨ β = b' := fun hp => (D.third hp).imp And.left And.left
  -- a reader by `H` whose own row is that of a robot on its row at `H`
  have near : ∀ {i a Z β s}, By r α c H t i → 0 ≤ β → β ≤ 1 → |s| ≤ 1 / 4 → row Z (rk (palette w.1.col) a) = H →
      (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + β * (row Z (rk (palette w.1.col) a) + s - (plc r α c t i).2) → |(tgt r α c (t + 1) i).2 - H| ≤ 1 / 4 := fun {i a Z β s} h b0 b1 hs hr ez => by
    obtain ⟨a1, a2⟩ := abs_le.1 h.1
    obtain ⟨a3, a4⟩ := abs_le.1 hs
    rw [ez, hr, show (plc r α c t i).2 + β * (H + s - (plc r α c t i).2) - H = ((plc r α c t i).2 - H) + β * (s - ((plc r α c t i).2 - H)) by ring]
    exact abs_le.2 (hull a1 a2 a3 a4 b0 b1)
  have same_row : ∀ {i j a Z}, By r α c H t i → Views w.1.col (plc r α c t) i a Z → (plc r α c t j).2 = H → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 → a = w.1.col j := fun {i j a Z} h V hj gj => by
    obtain ⟨a1, a2⟩ := abs_le.1 h.1
    obtain ⟨a3, a4⟩ := abs_le.1 V.own.1
    obtain ⟨a5, a6⟩ := abs_le.1 gj
    unfold gap rowOf at a5 a6
    unfold row at a3 a4 a5 a6
    exact rk_close V.mem (mem_palette w.1.col j) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have row_of : ∀ {j Z}, (plc r α c t j).2 = H → gap w.1.col (plc r α c t) Z j = 0 → row Z (rk (palette w.1.col) (w.1.col j)) = H := fun {j Z} hj gj => by
    unfold gap rowOf at gj; linarith
  have one := fun i => D.one t i
  rcases kind with ⟨c1, c2⟩ | ⟨⟨c1, c2⟩, d1, d2⟩
  · -- `q` has a colour of its own
    have hk1 := hk' c1
    have dist : ∀ {j}, At r α c H t j → |(plc r α c t j).2 - (plc r α c t q).2| ≤ 1 / 4 := fun h => by rw [h.1, abs_sub_comm]; exact hq.1
    have g' : At r α c H (t + 1) g := mAt hg (by
      rcases one g with h | ⟨hl, -, -, -⟩
      · exact .inr (.inl h)
      rcases look_half O ht h0 fg og hl with h | ⟨a, Z, V, -⟩
      · exact .inl h
      · exact absurd (one_hue (V.others k gk.symm (Fl fk)).1 (V.others q qg (Fl fq)).1 (dist hk1)).symm c2)
    have k' : At r α c H (t + 1) k := mAt hk1 (by
      rcases one k with h | ⟨hl, -, -, -⟩
      · exact .inr (.inl h)
      rcases look_half O ht h0 fk ok hl with h | ⟨a, Z, V, -⟩
      · exact .inl h
      · exact absurd (one_hue (V.others g gk (Fl fg)).1 (V.others q qk (Fl fq)).1 (dist hg)).symm c1)
    refine ⟨g', k'.by, mBy hq ?_, fun _ => k'⟩
    rcases one q with h | ⟨hl, -, -, -⟩
    · exact .inr (.inl h)
    rcases look_half O ht h0 fq oq hl with h | ⟨a, Z, V, β, u, b0, b1, ez, hs, -⟩
    · exact .inl h
    right; right
    obtain ⟨v1, v2⟩ := V.others g qg.symm (Fl fg)
    obtain ⟨v3, v4⟩ := V.others k qk.symm (Fl fk)
    have hc : w.1.col g = w.1.col k := one_hue v1 v3 (by rw [hg.1, hk1.1]; norm_num)
    have eg : gap w.1.col (plc r α c t) Z k = gap w.1.col (plc r α c t) Z g := by unfold gap rowOf; rw [hg.1, hk1.1, hc]
    have g0 : gap w.1.col (plc r α c t) Z g = 0 := by
      by_contra hne
      obtain ⟨β₁, p₁, a1, -, a3, a4, -⟩ := v2 hne
      obtain ⟨β₂, p₂, a5, -, a7, a8, -⟩ := v4 (eg ▸ hne)
      have hβ : β₁ = β₂ := by
        have uniq : ∀ {β p i}, Leads (plc r α c t) β p → Fo r α c i → Own b' (plc r α c 0 i).1 → Own β (plc r α c t i).1 → β = b' := fun {β p i} hp hi ho ho' => by
          by_contra hne
          have hx := Settle.inner_at D.n5 (D.cells t) (D.inner t hi)
          exact hne (own_unique hp.1 (D.lead' t).1 ⟨e i, (e i).2, hx⟩ ho' (by rw [X hi]; exact ho))
        have own' : ∀ {i}, Fo r α c i → Own b' (plc r α c 0 i).1 → Own b' (plc r α c t i).1 := fun hi ho => by rw [X hi]; exact ho
        rcases a3 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases a7 with ⟨s3, s4⟩ | ⟨s3, s4⟩
        · rw [uniq a1 fg og s2, uniq a5 fk ok s4]
        · rw [eg] at s3; linarith
        · rw [eg] at s3; linarith
        · rw [(two a1).resolve_right fun h => s2 (h ▸ own' fg og), (two a5).resolve_right fun h => s4 (h ▸ own' fk ok)]
      subst hβ
      have b1 := a4 k qk.symm (Fl fk) hc.symm
      have b2 := a8 g qg.symm (Fl fg) hc
      rw [X fg, X fk] at b1 b2
      exact apart D fg fk gk (two a1) (le_antisymm b1 b2)
    have ha := same_row hq V hg.1 v1
    exact near hq b0 b1 hs (by rw [ha]; exact row_of hg.1 g0) ez
  · -- one colour, `g` in the middle
    have e1 := farther D fk fg d1
    have e2 := farther D fg fq d2
    -- `g` is the closest one to no base
    have mid : ∀ {β p}, Leads (plc r α c t) β p → ¬ (|(plc r α c t g).1 - β| ≤ |(plc r α c t k).1 - β| ∧ |(plc r α c t g).1 - β| ≤ |(plc r α c t q).1 - β|) := fun {β p} hp ⟨h1, h2⟩ => by
      rw [X fg, X fk] at h1
      rw [X fg, X fq] at h2
      rcases two hp with rfl | rfl <;> linarith
    have side : ∀ {i}, (i = k ∨ i = q) → Fo r α c i → By r α c H t i → Own b' (plc r α c 0 i).1 → By r α c H (t + 1) i := fun {i} hi fi h oi => mBy h (by
      rcases one i with h | ⟨hl, -, -, -⟩
      · exact .inr (.inl h)
      rcases look_half O ht h0 fi oi hl with h | ⟨a, Z, V, β, u, b0, b1, ez, hs, -⟩
      · exact .inl h
      right; right
      have gi : g ≠ i := by rcases hi with rfl | rfl; exacts [gk, qg.symm]
      obtain ⟨v1, v2⟩ := V.others g gi (Fl fg)
      have ha := same_row h V hg.1 v1
      have g0 : gap w.1.col (plc r α c t) Z g = 0 := by
        by_contra hne
        obtain ⟨β₁, p₁, a1, -, -, a4, a5⟩ := v2 hne
        have a5 := a5 ha
        rcases hi with rfl | rfl
        · exact mid a1 ⟨a5, a4 q qk (Fl fq) c2⟩
        · exact mid a1 ⟨a4 k qk.symm (Fl fk) c1, a5⟩
      exact near h b0 b1 hs (by rw [ha]; exact row_of hg.1 g0) ez)
    refine ⟨mAt hg ?_, side (.inl rfl) fk hk ok, side (.inr rfl) fq hq oq, fun h => absurd c2 h⟩
    rcases one g with h | ⟨hl, -, -, -⟩
    · exact .inr (.inl h)
    rcases look_half O ht h0 fg og hl with h | ⟨a, Z, V, β, u, b0, b1, ez, hs, hs'⟩
    · exact .inl h
    right; right
    obtain ⟨v1, -⟩ := V.others k gk.symm (Fl fk)
    have ha : a = w.1.col g := by
      obtain ⟨a1, a2⟩ := abs_le.1 hk.1
      obtain ⟨a3, a4⟩ := abs_le.1 V.own.1
      obtain ⟨a5, a6⟩ := abs_le.1 v1
      unfold gap rowOf at a5 a6
      rw [hg.1] at a3 a4
      unfold row at a3 a4 a5 a6
      rw [← c1]
      exact rk_close V.mem (mem_palette w.1.col k) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have r0 : (plc r α c t g).2 - row Z (rk (palette w.1.col) a) = 0 := by
      by_contra hne
      obtain ⟨β₁, p₁, a1, -, -, a4⟩ := V.own.2 hne
      exact mid a1 ⟨a4 k gk.symm (Fl fk) (c1.trans ha.symm), a4 q qg (Fl fq) (c2.trans ha.symm)⟩
    have u0 : u = 0 := by
      by_contra hne
      obtain ⟨β₁, p₁, a1, -, a4⟩ := hs' hne
      exact mid a1 ⟨a4 k gk.symm (Fl fk) (c1.trans ha.symm), a4 q qg (Fl fq) (c2.trans ha.symm)⟩
    rw [ez, u0]
    rw [show row Z (rk (palette w.1.col) a) + 0 - (plc r α c t g).2 = 0 by linarith, mul_zero, add_zero]
    exact hg.1

/-- All followers rest on `H`. -/
def AllAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Prop := ∀ j, Fo r α c j → At r α c H t j

/-- **An old target outside ends the start**: all followers rest on `H`, `l'` is not inside and not above its home line, and its target is `Past` this line.  Nothing is asked of `l`. -/
theorem past_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (hp : Beneath b' H (plc r α c s l')) (hz : Past b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → (Beneath b' H (plc r α c τ l') ∧ Past b' H (tgt r α c τ l')) ∧ Holds r α c H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨hp, hz⟩, F g C.foll.1, (F k C.foll.2.1).by, (F q C.foll.2.2).by, fun _ => F k C.foll.2.1⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      refine ⟨?_, i3.next C O (by omega) i1.1⟩
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · rw [e1, e2]; exact ⟨i1.mix D.b0' (.of_past i2) b0 b1, i2⟩
      · rw [e0] at i2
        rw [e1]
        refine ⟨i1, ?_⟩
        rcases look_out O (by omega) hl (i2.no_home D C.foll.1 i3.1.1) (SevenMixed.out_not_snd (D.lead' τ) i2.1 D.b0' l') C.foll.1 i3.1.1 i1.1 i1.2 with k | ⟨-, -, k⟩
        · exact k
        · rw [k i2.1]; exact i2
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  exact gone_ends (s := v) O hB hN hJ (by rw [v3]; exact hz.edge) (by rw [v4]; exact hz) C.foll.1 (run v v1 (by omega)).2.1 (epochs_earlier (by omega) hE)

/-! ## 3. Someone is outside -/

/-- While a leader is outside, all followers stay at rest. -/
theorem AllAt.next (F : AllAt r α c H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (out : 0 < offs b (plc r α c t l).1 ∨ 0 < offs b' (plc r α c t l').1) : AllAt r α c H (t + 1) := by
  have D := O.duo
  intro j hj
  obtain ⟨h1, h2⟩ := F j hj
  rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · exact ⟨by rw [e1]; show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [h1, h2]; ring, by rw [e2]; exact h2⟩
  · have : tgt r α c (t + 1) j = plc r α c t j := by
      rcases out with z | z
      · exact SevenLastInsideOld.out_still O ht (D.inner t hj) hT (D.lead t) z
      · exact SevenLastInsideOld.out_still O ht (D.inner t hj) hT (D.lead' t) z
    exact ⟨by rw [e1]; exact h1, by rw [this]; exact h1⟩

/-- A homecoming with a follower on `H` is one on `H`. -/
theorem AllAt.home (F : AllAt r α c H t) (D : Duo r α c e b b' l l') (hH : ∃ H, HomeX (plc r α c t) H) : HomeX (plc r α c t) H := by
  obtain ⟨H', h⟩ := hH
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  obtain rfl : H' = H := (h.1 g (D.inner t hg)).symm.trans (F g hg).1
  exact h

/-- **A look of the leader `l'` while a leader is outside** is `Tame`; and from a place `Beneath` the home line the target is `Beneath` it. -/
theorem look_tame (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (F : AllAt r α c H t) (out : 0 < offs b (plc r α c t l).1 ∨ 0 < offs b' (plc r α c t l').1) :
    Tame b' H (plc r α c t l') (tgt r α c (t + 1) l') ∧ (Beneath b' H (plc r α c t l') → Beneath b' H (tgt r α c (t + 1) l')) := by
  have D := O.duo
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · have h := F.home D hH
    obtain ⟨h1, h2⟩ := look_home D hl h
    exact ⟨.inl ⟨h.2.1 b' l' (D.lead' t), h1, h2⟩, fun _ => .of_line h1⟩
  have hS : ¬ Snd w.1.col (plc r α c t) l' := by
    rcases out with z | z
    · exact SevenMixed.out_not_snd (D.lead t) z D.b0 l'
    · exact SevenMixed.out_not_snd (D.lead' t) z D.b0' l'
  constructor
  · obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e1, e2, -⟩ := O.bad_look ht hl hH hS
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    have WH : W ≤ H := (hW g (D.inner t hg)).trans_eq (F g hg).1
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    rcases hA with ⟨-, k2, k3, -⟩ | ⟨k1, -, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨-, k2, k3, k4⟩
    · exact .inr (.inl ⟨by rw [e1, k2]; ring, by rw [e2]; nlinarith⟩)
    · exact .inr (.inr (.inl ⟨by rw [e2, k3]; ring, .inl (by rw [e1, k2]; nlinarith)⟩))
    · refine .inr (.inr (.inl ⟨by rw [e2, k3]; ring, ?_⟩))
      rcases le_total (offs b' (plc r α c t l').1) (2 / 5) with h | h
      · exact .inl (by rw [e1, k2]; nlinarith)
      · exact .inr ⟨by rw [e1, k2]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)], by linarith⟩
    · exact .inr (.inl ⟨by rw [e1, k3]; ring, by rw [e2, k4]; nlinarith⟩)
  · rintro ⟨h0, h1⟩
    obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
    have m3 := le_min (min_le_left _ _) m1
    exact ⟨(le_min (by norm_num) h0).trans m1, by linarith⟩

/-! ## 4. Both leaders known -/

/-- **One colour and both leaders on their base columns**, places and targets, at any heights: over in time. -/
theorem quiet_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (p : (plc r α c s l).1 = b) (z : (tgt r α c s l).1 = b) (p' : (plc r α c s l').1 = b')
    (z' : (tgt r α c s l').1 = b') (hE : r.EpochsBetween (dropEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have o : ∀ {β u : ℝ}, β ≠ 0 → u = β → offs β u = 0 := fun hβ h => by rw [h]; exact offs_base hβ
  have S : SevenLastHomeOutBack.Flat r α c b b' l l' H s := ⟨F, ⟨(o D.b0 p).ge, (o D.b0 z).ge⟩, ⟨(o D.b0' p').ge, (o D.b0' z').ge⟩⟩
  obtain ⟨X, hX⟩ := S.gaps D h1
  have g0 := hX s fun j hj => (F j hj).1
  have Q : SevenLastAlone.Quiet r α c b b' l l' X s := by
    refine ⟨fun f hf => ⟨?_, g0 f hf⟩, ⟨fun f hf => ?_, .inl ⟨(o D.b0 p).le, fun h => absurd h (not_lt.2 (o D.b0 z).le)⟩, .inl ⟨(o D.b0' p').le, fun h => absurd h (not_lt.2 (o D.b0' z').le)⟩⟩,
      rim_base D.b0 p z, rim_base D.b0' p' z'⟩
    · obtain ⟨k1, k2⟩ := F f (D.inner 0 hf)
      have hc' : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
      refine Prod.ext ?_ (k2.trans k1.symm)
      rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells s) hc' hf), Settle.inner_at D.n5 (D.cells s) hf]
    · obtain ⟨k1, k2⟩ := F f (D.inner 0 hf)
      exact (k2.trans k1.symm).le
  obtain ⟨u, hu, h⟩ := SevenLastAloneRest.over_of_quietRows D (by omega) O.frame hB hN (by linarith) (SevenLastHomeOutBack.absent_of D h1) Q (epochs_fewer hE (by unfold dropEpochs; omega))
  exact O.opn u hu h

/-- **`l` goes down on its base column while `l'` goes home**: over in time, or a false start. -/
theorem sinks_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (h : Sinks b H (plc r α c s l) (tgt r α c s l)) (h' : Along b' H (plc r α c s l') (tgt r α c s l'))
    (hE : r.EpochsBetween (dropEpochs J N) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ FalseStart r α c b b' l l' H τ := by
  have D := O.duo
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨k1, k2, k3⟩ := h'
  by_cases hu : Hues r α c
  · have S : Falls r α c b b' l l' H s := by
      refine ⟨fun j hj => ⟨(F j hj).by, fun _ => F j hj⟩, h1.ge, ?_, ⟨h2.ge, ?_⟩, ⟨k1.1.1, k2.1.1⟩, .inl hu⟩
      · rw [h1]; norm_num; exact h3
      · rw [h2]; norm_num; exact h4
    exact (S.ends O n8 hB hN hJ (offs_inj D.b0 (h1.trans h2.symm)) (epochs_fewer hE (by unfold dropEpochs goneEpochs; omega))).2
  · exact (SevenLastHomeOutBack.Flat.drop_ends ⟨F, ⟨h1.ge, h2.ge⟩, k1.1.1, k2.1.1⟩ O n8 hu hB hN hJ k1 ⟨k2, k3⟩ h1 h2 h3 h4 hE).elim

/-- A false start of one of the two leaders between `s` and `T`. -/
def SomeFalse (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (FalseStart r α c b b' l l' H τ ∨ FalseStart r α c b' b l' l H τ)

/-- **Both leaders `Beneath` their home lines and `Tame`, one of them outside or along its line**, all followers at rest: over in time, or a false start. -/
theorem meet (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (p : Beneath b H (plc r α c s l)) (p' : Beneath b' H (plc r α c s l'))
    (h : Along b H (plc r α c s l) (tgt r α c s l) ∨ Past b H (tgt r α c s l) ∨ Sinks b H (plc r α c s l) (tgt r α c s l))
    (h' : Along b' H (plc r α c s l') (tgt r α c s l') ∨ Past b' H (tgt r α c s l') ∨ Sinks b' H (plc r α c s l') (tgt r α c s l'))
    (some : ¬ (Sinks b H (plc r α c s l) (tgt r α c s l) ∧ Sinks b' H (plc r α c s l') (tgt r α c s l'))) (hE : r.EpochsBetween (dropEpochs J N) s T) :
    SomeFalse r α c b b' l l' H s T := by
  have D := O.duo
  have hE' : r.EpochsBetween (1 + goneEpochs J N) s T := epochs_fewer hE (by unfold dropEpochs; omega)
  rcases h with h | h | h
  · rcases h' with h' | h' | h'
    · refine (O.opn s (epochs_le hE) ?_).elim
      exact SevenLastManyEightAligned.over_of_homeward (Ξ := H) D (fun f hf => (F f (D.inner 0 hf)).1) (fun f hf => (F f (D.inner 0 hf)).2) h.1 h'.1 ⟨⟨h.2.1.1.1, h.2.2⟩, h.2.1.2⟩
        ⟨⟨h'.2.1.1.1, h'.2.2⟩, h'.2.1.2⟩
    · exact (past_ends O n8 hB hN hJ F p' h' hE').elim
    · obtain ⟨τ, t1, t2, t3⟩ := sinks_ends O.symm n8 hB.symm hN hJ F h' h hE
      exact ⟨τ, t1, t2, .inr t3⟩
  · exact (past_ends O.symm n8 hB.symm hN hJ F p h hE').elim
  · rcases h' with h' | h' | h'
    · obtain ⟨τ, t1, t2, t3⟩ := sinks_ends O n8 hB hN hJ F h h' hE
      exact ⟨τ, t1, t2, .inl t3⟩
    · exact (past_ends O n8 hB hN hJ F p' h' hE').elim
    · exact absurd ⟨h, h'⟩ some

/-! ## 5. From a homecoming at rest to the arrival of `l'` -/

/-- **`l'` has come home and `l` is not ready**, a condition on the state at `t` only: all followers rest on `H`, `l'` rests exactly at the end `(b', H)`, and `l` is not outside, and

* its place or its target is strictly inside; or
* it is on its base column above `H`, and its target is outside or the followers have two colours; or
* place and target are on its base column, the target above `H`, and the followers have two colours. -/
structure Arrived (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  foll : AllAt r α c H t
  home : plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)
  not_out : offs b (plc r α c t l).1 ≤ 0
  why : (offs b (plc r α c t l).1 < 0 ∨ offs b (tgt r α c t l).1 < 0) ∨ (plc r α c t l).1 = b ∧
    ((H < (plc r α c t l).2 ∧ (Hues r α c ∨ 0 < offs b (tgt r α c t l).1)) ∨ (Hues r α c ∧ (tgt r α c t l).1 = b ∧ H < (tgt r α c t l).2))

/-- The epochs of `rest_ends`. -/
def homeEpochs (J N : ℕ) : ℕ := 1 + ((J + (N + 2 + 1) + 1) + dropEpochs J N)

/-- **`l'` rests at its end, `l` is not outside**: over in time, a false start, or `Arrived`. -/
theorem arrives (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (home : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (o : offs b (plc r α c s l).1 ≤ 0)
    (h : Tame b H (plc r α c s l) (tgt r α c s l) ∨ Unmoved b H (plc r α c s l) (tgt r α c s l)) (hE : r.EpochsBetween (dropEpochs J N) s T) :
    SomeFalse r α c b b' l l' H s T ∨ Arrived r α c b b' l l' H s := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨no1, no2⟩ := no
  have nw := fun h => no2 ⟨F, home, o, h⟩
  have nw1 := fun h => nw (.inl h)
  have p0 : offs b (plc r α c s l).1 = 0 := le_antisymm o (not_lt.1 fun h => nw1 (.inl h))
  have z0 : 0 ≤ offs b (tgt r α c s l).1 := not_lt.1 fun h => nw1 (.inr h)
  have pb : (plc r α c s l).1 = b := offs_inj D.b0 (p0.trans (offs_base D.b0).symm)
  have nw2 := fun h => nw (.inr ⟨pb, h⟩)
  -- one colour and all on the base columns is over
  have hues : (tgt r α c s l).1 = b → Hues r α c := fun h => by
    by_contra hu
    exact quiet_ends O n8 hu hB hN hJ F pb h (by rw [home.1]) (by rw [home.2]) hE
  have p1 : (plc r α c s l).2 ≤ H := not_lt.1 fun h => nw2 (.inl ⟨h, by
    rcases z0.eq_or_lt with h' | h'
    · exact .inl (hues (offs_inj D.b0 (h'.symm.trans (offs_base D.b0).symm)))
    · exact .inr h'⟩)
  have p : Beneath b H (plc r α c s l) := ⟨p0.ge, by rw [p0]; norm_num; exact p1⟩
  have k' : Along b' H (plc r α c s l') (tgt r α c s l') := by rw [home.1, home.2]; exact along_base b' H
  have q : Along b H (plc r α c s l) (tgt r α c s l) ∨ Past b H (tgt r α c s l) ∨ Sinks b H (plc r α c s l) (tgt r α c s l) := by
    rcases h with h | ⟨-, h⟩ | ⟨⟨-, h1⟩, h2, h3⟩
    · exact h.cases D.b0 p
    · exact absurd h (not_lt.2 z0)
    · have zb : (tgt r α c s l).1 = b := offs_inj D.b0 (h1.trans (offs_base D.b0).symm)
      have z1 : (tgt r α c s l).2 ≤ H := not_lt.1 fun h => nw2 (.inr ⟨hues zb, zb, h⟩)
      have a1 : plc r α c s l = (b, H) := Prod.ext pb (le_antisymm p1 h2)
      have a2 : tgt r α c s l = (b, H) := Prod.ext zb (le_antisymm z1 (h2.trans h3))
      left; rw [a1, a2]; exact along_base b H
  refine no1 (meet O n8 hB hN hJ F p (.of_line k'.1) q (.inl k') (fun h => ?_) hE)
  have := h.2.2.2
  rw [home.2] at this
  exact lt_irrefl _ this

/-- **Any homecoming on `H` with all followers at rest, `l'` outside**: over in time; or a false start; or `l'` comes home and `l` is not ready, `Arrived`.  Nothing is asked of `l`: it may have any old target. -/
theorem rest_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = H)
    (out : 0 < offs b' (plc r α c s l').1) (hE : r.EpochsBetween (homeEpochs J N) s T) :
    SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Arrived r α c b b' l l' H τ := by
  have D := O.duo
  unfold homeEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (J + (N + 2 + 1) + 1) hE
  have uT := epochs_le hE₁
  have T1T := epochs_le hE₂
  have sT := epochs_le hE₂
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l
  have F₀ : AllAt r α c H s := fun j hj => ⟨hH.1 j (D.inner s hj), rest j hj⟩
  let Out : ℕ → Prop := fun τ => 0 < offs b (plc r α c τ l).1 ∨ 0 < offs b' (plc r α c τ l').1
  -- the two leaders at `s`
  have P := hH.2.1 b l (D.lead s)
  have P' := hH.2.1 b' l' (D.lead' s)
  have L₀ : Tame b H (plc r α c s l) (tgt r α c s l) ∨ Unmoved b H (plc r α c s l) (tgt r α c s l) := by
    rcases kinds_home O.symm (by omega) hH with ⟨k1, k2⟩ | ⟨-, k⟩ | ⟨k, k2⟩
    · exact .inl (.inl ⟨P, k1, k2⟩)
    · exact .inl (.inr (.inr (.inr ⟨.of_line P, k⟩)))
    · have o : offs b (plc r α c s l).1 = 0 := by rw [k]; exact offs_base D.b0
      have h2 : (plc r α c s l).2 = H := by rw [k]
      rcases lt_trichotomy (offs b (tgt r α c s l).1) 0 with z | z | z
      · exact .inr (.inl ⟨o.le, z⟩)
      · rcases le_total (tgt r α c s l).2 (plc r α c s l).2 with h | h
        · exact .inl (.inr (.inl ⟨z.trans o.symm, h⟩))
        · exact .inr (.inr ⟨⟨o, z⟩, h2.ge, h⟩)
      · exact .inl (.inr (.inr (.inr ⟨.of_line P, k2 z⟩)))
  have L₀' : Tame b' H (plc r α c s l') (tgt r α c s l') ∧ Beneath b' H (tgt r α c s l') := by
    rcases kinds_home O (by omega) hH with ⟨k1, k2⟩ | ⟨-, k⟩ | ⟨k, -⟩
    · exact ⟨.inl ⟨P', k1, k2⟩, .of_line k1⟩
    · exact ⟨.inr (.inr (.inr ⟨.of_line P', k⟩)), .of_past k⟩
    · rw [k] at out; simp only [offs_base D.b0', lt_self_iff_false] at out
  -- as long as a leader is outside
  have run : ∀ τ, s ≤ τ → τ ≤ T → (∀ x, s ≤ x → x < τ → Out x) → AllAt r α c H τ ∧
      ((Tame b H (plc r α c τ l) (tgt r α c τ l) ∨ Unmoved b H (plc r α c τ l) (tgt r α c τ l)) ∧ (v < τ → Tame b H (plc r α c τ l) (tgt r α c τ l))) ∧
      Tame b' H (plc r α c τ l') (tgt r α c τ l') ∧ Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ _ => ⟨F₀, ⟨L₀, fun h => absurd h (by omega)⟩, L₀'.1, .of_line P', L₀'.2⟩
    | succ τ hτ ih =>
      intro h hx
      obtain ⟨i1, ⟨i2, i3⟩, i4, i5, i6⟩ := ih (by omega) fun x a1 a2 => hx x a1 (by omega)
      have ho : Out τ := hx τ hτ (by omega)
      refine ⟨i1.next O (by omega) ho, ?_, ?_⟩
      · rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]
          refine ⟨i2.imp (fun h => h.mix D.b0 b0 b1) fun h => h.mix D.b0 b0 b1, fun hv => ?_⟩
          rcases (show v ≤ τ by omega).lt_or_eq with h' | rfl
          · exact (i3 h').mix D.b0 b0 b1
          · have hv := (look_tame O.symm (by omega) vl i1 ho.symm).1
            rw [e2] at hv
            rwa [← e1, show plc r α c (v + 1) l = plc r α c v l from congrFun (D.look vl).2.1 l]
        · have h' := (look_tame O.symm (by omega) hl i1 ho.symm).1
          rw [e1]
          exact ⟨.inl h', fun _ => h'⟩
      · rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]
          exact ⟨i4.mix D.b0' b0 b1, i5.mix D.b0' i6 b0 b1, i6⟩
        · obtain ⟨h1, h2⟩ := look_tame O (by omega) hl i1 ho
          rw [e1]
          exact ⟨h1, i5, h2 i5⟩
  by_cases hx : ∃ τ, s ≤ τ ∧ τ ≤ T₁ ∧ ¬ Out τ
  · -- the first time that nobody is outside
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.find hx := ⟨_, rfl⟩
    obtain ⟨s1, s2, s3⟩ : s ≤ τ ∧ τ ≤ T₁ ∧ ¬ Out τ := hτ ▸ Nat.find_spec hx
    have before : ∀ x, s ≤ x → x < τ → Out x := fun x a1 a2 => by
      by_contra h
      exact Nat.find_min hx (hτ ▸ a2) ⟨a1, by omega, h⟩
    have sτ : s ≠ τ := by rintro rfl; exact s3 (.inr out)
    obtain ⟨m, rfl⟩ : ∃ m, τ = m + 1 := ⟨τ - 1, by omega⟩
    obtain ⟨i1, ⟨i2, -⟩, i4, i5, i6⟩ := run m (by omega) (by omega) fun x a1 a2 => before x a1 (by omega)
    obtain ⟨j1, ⟨j2, -⟩, j4, j5, j6⟩ := run (m + 1) (by omega) (by omega) before
    have s4 : ¬ 0 < offs b (plc r α c (m + 1) l).1 := fun h => s3 (.inl h)
    have s5 : ¬ 0 < offs b' (plc r α c (m + 1) l').1 := fun h => s3 (.inr h)
    have hE₃ := epochs_earlier s2 hE₂
    rcases before m (by omega) (by omega) with ho | ho
    · -- `l` comes home
      have back : plc r α c (m + 1) l = (b, H) ∧ tgt r α c (m + 1) l = (b, H) := by
        have h1 : Tame b H (plc r α c m l) (tgt r α c m l) := i2.resolve_right fun h => by
          rcases h with ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> linarith
        rcases D.one m l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
        · rw [e1, e2]; rw [e1] at s4; exact h1.back D.b0 ho b0 b1 (not_lt.1 s4)
        · rw [e1] at s4; exact absurd ho s4
      have k : Along b H (plc r α c (m + 1) l) (tgt r α c (m + 1) l) := by rw [back.1, back.2]; exact along_base b H
      left
      obtain ⟨x, x1, x2, x3⟩ := meet O n8 hB hN hJ j1 (.of_line k.1) j5 (.inl k) (j4.cases D.b0' j5) (fun h => by
        have := h.1.2.2
        rw [back.2] at this
        exact lt_irrefl _ this) hE₃
      exact ⟨x, by omega, x2, x3⟩
    · -- `l'` comes home
      have back : plc r α c (m + 1) l' = (b', H) ∧ tgt r α c (m + 1) l' = (b', H) := by
        rcases D.one m l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
        · rw [e1, e2]; rw [e1] at s5; exact i4.back D.b0' ho b0 b1 (not_lt.1 s5)
        · rw [e1] at s5; exact absurd ho s5
      rcases arrives O n8 hB hN hJ j1 back (not_lt.1 s4) j2 hE₃ with ⟨x, x1, x2, x3⟩ | h
      · exact .inl ⟨x, by omega, x2, x3⟩
      · exact .inr ⟨m + 1, s1, by omega, h⟩
  -- a leader is outside up to `T₁`
  push Not at hx
  have all := fun τ (a1 : s ≤ τ) (a2 : τ ≤ T₁) => run τ a1 (by omega) fun x a3 a4 => hx x a3 (by omega)
  by_cases hh : ∃ σ, u ≤ σ ∧ σ ≤ T₁ ∧ ∃ H, HomeX (plc r α c σ) H
  · -- a homecoming after `l` has looked
    obtain ⟨σ, s1, s2, h⟩ := hh
    obtain ⟨j1, ⟨-, j2⟩, j4, j5, -⟩ := all σ (by omega) s2
    have h := j1.home D h
    have p : Beneath b H (plc r α c σ l) := .of_line (h.2.1 b l (D.lead σ))
    left
    obtain ⟨x, x1, x2, x3⟩ := meet O n8 hB hN hJ j1 p j5 ((j2 (by omega)).cases D.b0 p) (j4.cases D.b0' j5) (fun ⟨h1, h2⟩ => by
      rcases hx σ (by omega) s2 with h | h
      · exact h.ne' h1.1.1
      · exact h.ne' h2.1.1) (epochs_earlier s2 hE₂)
    exact ⟨x, by omega, x2, x3⟩
  · -- no homecoming any more
    exfalso
    push Not at hh
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := u) (T := T₁) ⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩ hB hN hJ hg (fun τ a1 a2 ⟨H', h⟩ => hh τ a1 a2 H' h)
      (fun τ a1 a2 _ => by
        rcases hx τ (by omega) a2 with h | h
        · exact SevenMixed.out_not_snd (D.lead τ) h D.b0 l'
        · exact SevenMixed.out_not_snd (D.lead' τ) h D.b0' l') (fun τ a1 a2 => (all τ (by omega) a2).1 g hg) hE₁

/-- **Any homecoming with all followers at rest**: over in time, or a false start, or one of the leaders has come home and the other one is not ready. -/
theorem still_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = H) (hE : r.EpochsBetween (homeEpochs J N) s T) :
    SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Arrived r α c b b' l l' H τ ∨ Arrived r α c b' b l' l H τ) := by
  have D := O.duo
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  have h0 := (hH.2.1 β p hp).1.1
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have out := lt_of_le_of_ne h0 fun h => hne (offs_inj D.b0 (h.symm.trans (offs_base D.b0).symm))
    rcases rest_ends O.symm n8 hB.symm hN hJ hH rest out hE with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3⟩
    · exact .inl ⟨τ, h1, h2, h3.symm⟩
    · exact .inr ⟨τ, h1, h2, .inr h3⟩
  · have out := lt_of_le_of_ne h0 fun h => hne (offs_inj D.b0' (h.symm.trans (offs_base D.b0').symm))
    rcases rest_ends O n8 hB hN hJ hH rest out hE with h | ⟨τ, h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨τ, h1, h2, .inl h3⟩

/-! ## 6. The residual -/

/-- **`Called` by an old target of a follower**: the first of its two parts. -/
def OldFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  SevenLastHomeOutBack.Called r α c b b' l l' H t ∧ (∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ H) ∧
    ((∀ f, Fo r α c f → (tgt r α c t f).2 ≠ H) ∨ (Homeward r α c b l H t ∧ ∀ g, ¬ SevenLastHomeOutBack.Lone r α c H t g) ∨ plc r α c t l = (b, H))

/-- **`Called` by an old target of `l`, and what is left of it**: all followers rest, and between `s` and `T` there is a false start, or `l'` comes home and `l` is not ready. -/
def OldLead (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SevenLastHomeOutBack.Called r α c b b' l l' H s ∧ AllAt r α c H s ∧ (SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Arrived r α c b b' l l' H τ)

/-- **`Called`: over in time, or `OldFoll`, or `OldLead`.** -/
theorem called_cases (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutBack.Called r α c b b' l l' H s) (hE : r.EpochsBetween (homeEpochs J N) s T) :
    OldFoll r α c b b' l l' H s ∨ OldLead r α c b b' l l' H s T := by
  rcases h.why with h1 | ⟨h1, -⟩
  · exact .inl ⟨h, h1⟩
  · exact .inr ⟨h, fun j hj => ⟨h.home.1 j (O.duo.inner s hj), h1 j hj⟩, rest_ends O n8 hB hN hJ h.home h1 h.out hE⟩

/-- **What is left of `OutCalled`**: `OutLess` at `t`; a last signal lifts a follower at some `u`; after it `l'` looks at a homecoming at `σ`, its first since `t`, and it is `OldFoll` or `OldLead`; or `Falsely`. -/
structure OutOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutOld` is contained in `OutCalled`.** -/
theorem OutOld.outCalled (h : OutOld r α c b b' l l' X t T) : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  refine ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, ?_⟩, h4⟩) id⟩
  rcases h3 with h3 | h3 <;> exact h3.1

/-- `OutCalled` up to `T₁`, and `homeEpochs` more: over in time, or `OutOld`. -/
theorem outOld_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t σ) (hE : r.EpochsBetween (homeEpochs J N) σ T) :
    OutOld r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, called_cases O n8 hB hN hJ h5 (epochs_earlier h3 hE)⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- The epochs of `over_or_outOld`. -/
def oldEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + homeEpochs J N

/-- **`OutLeft` at the first last step: over in time or `OutOld`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outOld (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (oldEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutOld r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold oldEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (outOld_of O n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutOld`, or `InLess` as it is. -/
def HomeOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutOld r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeOld` for one of the leaders. -/
theorem over_or_homeOld (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (oldEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeOld r α c b b' l l' t T ∨ HomeOld r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold oldEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outOld_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outOld_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutCalled
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
