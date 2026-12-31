module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCore

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Pith`, a follower between its row and `H`

Hub task 8029, after 8004 (`SevenLastHomeOutCore.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, on item (1) of the task**: old targets of a follower strictly between its own row and `H`, with leaders that are `Apart`.  If the follower has left `H`, the run is over in time.  If it is still on `H`, the run is over in time, or the leader of its half is sent exactly to it while the old target is pending.
**No item of the task is closed in full.**  The new residual `Pulp` is contained in `Pith`; one of its two new conditions is on the same state, the other one is on a *later* state.

The words of `SevenLastHomeOutCore.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`: a service or a final phase), *final view* (`SeesFinal`), *over in time*, the *row* of a follower under the height `y` (`rowOf`), a *pair* of a half (`Pair`: `f` rests on `H`, `g` on its row under `H`).  `Apart`: the leaders have one colour, and no follower has it.  The *signal point* for a follower is the place of the leader that calls it down.
Three different followers `i`, `g`, `j` of the half of `l` are a `Crew`.  The leader `l` is **astray** (`Astray`) from them if its place and target are in the disc of radius `1/3` under its end `(b, H)`, not outside, and not at a signal point for one of the three; or its target is outside, and its place is outside too, or in this disc at the height of the target.

* `j` is **stranded** (`Strand`): `g` rests on its row under `H`; `i` rests on `H`, or on its row with another colour than `g`; `j` is strictly between its own row and `H`, with place and target; `l` is astray.
* `j` is **loose** (`Loose`): `j` is still on `H`, with a target strictly between its own row and `H`; `g` as before; `i` rests on its row with another colour than `g`, or on `H` and farther from the base than `j`; `l` is astray.
* `l` is **sent to `j`** (`Meets`): `j` is loose, and `l` looks, has a good view, and its new target is exactly the signal point for `j`.

## Results

1. **`strand_ends`**: `n ≥ 5` even, leaders `Apart`.  From a `Strand` state: over in time.  Nothing is asked of `l'`, nor of the other followers.
2. **`loose_meets`**: `n ≥ 5` even, leaders `Apart`.  From a `Loose` state: over in time, or there is a later `Meets` with the same `i`, `g`, `j` and `H`.  `Meets.fit` says what `l` has read there: the places fit the service on `H`, and all followers of its half nearer to the base than `j` are on their rows.
3. **`core_strand`**, **`core_loose`**: beside a pair, `l` not inside, the third follower `j` of item (1) is stranded if it has left `H`, and loose if it is still on `H` and `f` is farther from the base than `j`.
4. **`pith_pulp`**: from any `Pith`, over in time, or a **`Pulp`** at the same time: `Pith`, nobody is stranded, and every loose follower is met later.  `Pulp.between` and `Pulp.sent` say what this means beside a pair.  `over_or_homePulp` puts it into case B with both leaders home.

## Why

* **`l` is blind beside a stranded `j`.**  A service it reads is within `1/3` of `H`, and `i` and `g` cannot both be called, so its level is `H`; `j` is then neither on `H` nor on its row, so `l` would hold the signal point for `j`, which is excluded.  In a final phase two followers would be off their rows, which leaders that are `Apart` exclude, or `j` alone would be off its row and above it, in the half of `l`, which is the wrong side.
* **`i` and `g` stay when they look**: a signal would be for the level `H`, on which `j` does not fit.  **`j` stays strictly between**: in a final phase it goes to the row of the leaders, whose rank is smaller than its own.
* **`l` stays astray**: with a bad view it goes straight outwards (`bad_level`), and the signal points are on the inner side of the circle of radius `1/3`, so it does not meet one.  On the way to an old target it does not meet one either, since the disc is strictly convex.
* So `l` is blind for ever beside `g` at rest, there is no homecoming, and `SevenLastHomeAlone.blind_over` ends the run.
* **While `j` is loose**, a good view of `l` is a service on `H`.  Its new target is on the ray of a follower that is called, and it is a signal point for one of the three only if this is `j`: for one on its row `l` would hold that point already, and `i` on `H` is farther than `j`, which is not on its row.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds
for `N`, `J`).  *Apart* is `A : Apart r α c l l'`.  *Team* is `tm : Team` for the places at `t`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePulp`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` up to `T₁`, `hE₂` from `T₁` to `T` | PROVED: over in time, or `HomePulp` for one of the two leaders; the epochs of `over_or_homePith`, then `1 + goneEpochs` |
| `HomePulp.homePith`; `OutPulp.outPith`; `PulpLeft.left`; **`Pulp.pith`** (a field) | `h`, the smaller residual | PROVED: the residual of 8004, at the same times |
| `outPulp_of`; `pulpLeft_of` | Open, Low, `h : OutPith` up to `σ`; `h : PithLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutPulp`; `PulpLeft`; `1 + goneEpochs` |
| **`pith_pulp`** | `h : Pith`, Open, Low, `hE` | PROVED: `Pulp` at the same time; `1 + goneEpochs` |
| **`Pulp.between`** | `h : Pulp`, Open, `ht`, Apart, `P : Pair`, `h0`, `z0` (`l` is not inside, place and target), `hj`, `oj` (`j` is a follower of the half of `b`) | PROVED: `j` is not strictly between its row and `H` with place and target, one state |
| **`Pulp.sent`** | the same, and `far` (`f` is farther from the base than `j`), `wait` (`j` is on `H`, its target strictly between its row and `H`) | PROVED: a later `Meets` up to `T` |
| **`core_strand`** | `h : Core`, Open, `ht`, `P : Pair`, `h0`, `z0`, `hj`, `oj`, `mid` (`j` strictly between, place and target) | PROVED: `Strand`, one state |
| **`core_loose`** | `h : Core`, Open, `ht`, `P : Pair`, `h0`, `z0`, `hj`, `oj`, `far`, `wait` | PROVED: `Loose`, one state |
| **`strand_ends`** | Open, Low, Apart, `S : Strand` at `s`, `hE` | PROVED: contradiction; `goneEpochs` |
| **`Strand.next`**; `Strand.look` | `S : Strand`, Open, `ht`, Apart; and also `hq` (`q` is one of the three), `hl` (it looks) | PROVED: `Strand` at `t + 1`; `q` stays, or it is `j` and its new target is strictly between again; one event |
| **`Strand.dark`** | `S : Strand`, Duo, Apart | PROVED: `l` has no good view, one state |
| `Strand.no_home`; `Loose.no_home` | `S`, Duo | PROVED: no homecoming, one state |
| `Strand.sides`; `Strand.off` | `S : Strand` | PROVED: `i` is on `H` or on its row; `j` is on neither, one state |
| **`loose_meets`** | Open, Low, Apart, `S : Loose` at `s`, `hE` | PROVED: a `Meets` from `s` up to `T`; `1 + goneEpochs` |
| **`Loose.next`** | `S : Loose`, Open, `ht`, Apart, `no : ¬ Meets` at `t` | PROVED: `Loose` or `Strand` at `t + 1`, one event |
| `Loose.stays` | `S : Loose`, Open, `ht`, Apart, `hq` (`q` is `i` or `g`), `hl` (it looks) | PROVED: its new target has the height of its place, one event |
| `Loose.view` | `S : Loose`, Duo, `hS` (`l` has a good view) | PROVED: `l` reads the service on `H`, and no final phase, one state |
| **`Loose.good`** | `S : Loose`, Duo, `hl`, `hS` (`l` looks, with a good view) | PROVED: its new target is the signal point for `j`, or in the disc and at no signal point for the three, one event |
| **`Meets.fit`** | `M : Meets`, Duo | PROVED: the places fit the service on `H` (`Serve`, `Ord`), and the nearer followers are on their rows, one state |
| `Astray.next` | `S : Astray`, `C : Crew`, Open, `ht`, `hH` (no homecoming), `hS` (if `l` looks, it is outside or has no good view), `gl` (`g` is `3/2` or more under `H`) | PROVED: `Astray` at `t + 1`, one event |
| `astray_end`; `pair_crew`; `Crew.rim` | `C : Crew`, Duo, `hp`, `hz` (`l` rests at `(b, H)`); `P : Pair`, `hj`, `oj`, `jf`, `jg` (`j` is not in the pair); `C`, Duo | PROVED: `Astray`; `Crew`; the signal points for the three are on the circle |
| `foll_read` | Open, `ht`, Apart, `hq`, `oq` (`q` is a follower of the half of `b`), `hH`, `hl` (it looks) | PROVED: what a follower reads: it stays, or obeys a signal, or is in a final phase, one event |
| `half_read`; `one_called` | Duo, Team, `S : Serve`; Duo, Team, `hq`, `oq`, `hf`, `of` (followers of the half), and that `l` is at the signal points of both | PROVED: what a service says about the half of `l`; the two are the same follower, one state |
| `bad_level` | `hn : 5 ≤ n`, `hl : Leads`, `hb : b ≠ 0`, `hT : Turn`, `hH`, `hWt`, `hS` (no homecoming, no waiting, no good view), `o` (less than `2/5` outside), `hf`, `hi` (a follower is more than `3/4` lower) | PROVED: a bad look goes straight outwards, one look |
| `Disc.high`; `Disc.out`; `Disc.mix`; `Stray.mix` | `h` (and `h2`), `hb : b ≠ 0`, `R : OnRim`, and `h1`, `h2` (outwards at one height), or `b0`, `b1` (a part of the way) | PROVED: geometry of the disc |
| `half_off`; `between`; `rows_ne`; `level_eq` | as written | PROVED: arithmetic of the rows |
| `Disc`, `Stray`, `OnRim`, `Crew`, `Barred`, `Astray`, `Strand`, `Loose`, `Meets`, `Pulp`, `PulpLeft`, `OutPulp`, `HomePulp` | | DEFINED |

There is no computation behind this file: no program was run for it.

**Not covered here.**

* **`Pulp`**, its cases.  Neither a run with it is given, nor a proof that there is none; that case (i) comes again and again is **not excluded**, and there is no number that falls:
  * **(i), an old target strictly between the own row and `H` (item (1) of the task)**: what follows after a `Meets`; a follower on `H` with such a target if no follower of its half rests on its row under `H`, or if the second one that is needed (on its row with another colour, or on `H` and farther from the base) is missing; one that has left `H`, if two such companions are missing; and all of this if the leaders are not `Apart`;
  * **(i), a target under the own row (item (2))**: before the follower has landed; and after it, if there is no follower at rest on `H` in its half or no other one on its row or under it.  Untouched here, as are a target exactly on the own row, and a target above `H` if fewer than two other followers are on their rows or under them, or none of them is in the same half;
  * **(i) with `l` not inside and its target not `(b, H)`, if its half has no pair (item (3))**: left as in 8004, but for `Strand` states and `Loose` states that are not met;
  * **(i) with `l` inside, with its place or its target, and `l` that `Enters` (item (4))**: only `Perched` and `Strand` states, and `Loose` states that are not met, are taken out; these ask that `l` is in the disc under `(b, H)`, or as `Astray` says;
  * (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`; and (iv) `l` on its base column that `Enters`, the leaders `Apart`: left as in 8004.
* **The condition `Pulp.met` is on a later state**, not on the state of the `Pith`.  Only `Pulp.clear` is on that state.
* **Strictness**: `Pulp` is contained in `Pith`, and what is taken out is over in time; that a `Pith` that is not a `Pulp` occurs in a run is not proved.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 8004 as they are.
* Whether `OutPulp` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomePulp` is stated for one only.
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

namespace SevenLastHomeOutPith

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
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
open SevenLastHomeOutHalf (steepMoves rowOf_sub near_final rest_next off_one off_lead lead_col)
open SevenLastHomeOutBlot (ripeEpochs)
open SevenLastHomeOutRipe
open SevenLastHomeOutRind
open SevenLastHomeOutCrust
open SevenLastHomeOutCore

/-! ## 1. The disc of the signal points under an end -/

section disc

variable {n κ k : ℕ} {b H β u : ℝ} {U : ℝ → Prop} {p z : ℝ × ℝ}

/-- **In the disc** of radius `1/3` about the end `(b, H)`, not outside and not above `H`, and not at a signal point for a column in `U`, of any rank. -/
def Disc (n κ : ℕ) (b H : ℝ) (U : ℝ → Prop) (z : ℝ × ℝ) : Prop :=
  offs b z.1 ≤ 0 ∧ z.2 ≤ H ∧ offs b z.1 ^ 2 + (H - z.2) ^ 2 ≤ 1 / 9 ∧ ∀ u, U u → ∀ k, 1 ≤ k → k ≤ κ → z ≠ sig n κ b H u k

/-- **The place `p` and the target `z` of a leader that is astray**: both outside; or the place is in the disc, and the target is in the disc too or straight outwards from the place. -/
def Stray (n κ : ℕ) (b H : ℝ) (U : ℝ → Prop) (p z : ℝ × ℝ) : Prop :=
  (0 < offs b p.1 ∧ 0 < offs b z.1) ∨ (Disc n κ b H U p ∧ (Disc n κ b H U z ∨ (0 < offs b z.1 ∧ z.2 = p.2)))

/-- The signal points for the columns in `U` are on the circle. -/
def OnRim (n κ : ℕ) (b H : ℝ) (U : ℝ → Prop) : Prop :=
  ∀ u, U u → ∀ k, 1 ≤ k → k ≤ κ → offs b (sig n κ b H u k).1 ^ 2 + (H - (sig n κ b H u k).2) ^ 2 = 1 / 9

theorem Disc.high (h : Disc n κ b H U z) : H - 1 / 3 ≤ z.2 := by
  obtain ⟨-, h2, h3, -⟩ := h
  nlinarith [sq_nonneg (offs b z.1)]

/-- Straight outwards from a place of the disc: in the disc, or outside. -/
theorem Disc.out (h : Disc n κ b H U p) (hb : b ≠ 0) (R : OnRim n κ b H U) (h1 : offs b p.1 ≤ offs b z.1) (h2 : z.2 = p.2) :
    Disc n κ b H U z ∨ (0 < offs b z.1 ∧ z.2 = p.2) := by
  rcases lt_or_ge 0 (offs b z.1) with o | o
  · exact .inr ⟨o, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := h
  have k1 : offs b z.1 ^ 2 ≤ offs b p.1 ^ 2 := by nlinarith
  refine .inl ⟨o, by rw [h2]; exact a2, by rw [h2]; linarith, fun u hu k k0 k2 e => ?_⟩
  have r := R u hu k k0 k2
  rw [← e, h2] at r
  have k3 : offs b z.1 ^ 2 = offs b p.1 ^ 2 := by linarith
  have k4 : offs b z.1 = offs b p.1 := by nlinarith
  exact a4 u hu k k0 k2 ((Prod.ext (offs_inj hb k4) h2 : z = p) ▸ e)

theorem Disc.mix (h1 : Disc n κ b H U p) (h2 : Disc n κ b H U z) (hb : b ≠ 0) (R : OnRim n κ b H U) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Disc n κ b H U (partWay p z β) := by
  have o : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have v : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨c1, c2, c3, c4⟩ := h2
  have key : offs b (partWay p z β).1 ^ 2 + (H - (partWay p z β).2) ^ 2 = (1 - β) * (offs b p.1 ^ 2 + (H - p.2) ^ 2) + β * (offs b z.1 ^ 2 + (H - z.2) ^ 2) -
      β * (1 - β) * ((offs b z.1 - offs b p.1) ^ 2 + (z.2 - p.2) ^ 2) := by rw [o, v]; ring
  have m := mul_nonneg b0 (sub_nonneg.2 b1)
  have m1 := mul_le_mul_of_nonneg_left a3 (sub_nonneg.2 b1)
  have m2 := mul_le_mul_of_nonneg_left c3 b0
  have m3 := mul_nonneg m (add_nonneg (sq_nonneg (offs b z.1 - offs b p.1)) (sq_nonneg (z.2 - p.2)))
  refine ⟨?_, ?_, by rw [key]; linarith, fun u hu k k0 k2 e => ?_⟩
  · rw [o]; linarith [mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 a1), mul_nonneg b0 (neg_nonneg.2 c1)]
  · rw [v]; linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a2), mul_nonneg b0 (sub_nonneg.2 c2)]
  have r := R u hu k k0 k2
  rw [← e, key] at r
  have m4 : β * (1 - β) * ((offs b z.1 - offs b p.1) ^ 2 + (z.2 - p.2) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.1 m4 with m5 | m5
  · rcases mul_eq_zero.1 m5 with m6 | m6
    · have : partWay p z β = p := by rw [m6]; unfold partWay; exact Prod.ext (by ring) (by ring)
      exact a4 u hu k k0 k2 (this.symm.trans e)
    · have h1 : β = 1 := by linarith
      have : partWay p z β = z := by rw [h1]; unfold partWay; exact Prod.ext (by ring) (by ring)
      exact c4 u hu k k0 k2 (this.symm.trans e)
  · have q1 := sq_nonneg (offs b z.1 - offs b p.1)
    have q2 := sq_nonneg (z.2 - p.2)
    have m6 : offs b z.1 = offs b p.1 := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
    have m7 : z.2 = p.2 := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
    have m8 : z = p := Prod.ext (offs_inj hb m6) m7
    rw [m8, mix_self] at e
    exact a4 u hu k k0 k2 e

/-- **On the way**: a leader astray stays astray. -/
theorem Stray.mix (h : Stray n κ b H U p z) (hb : b ≠ 0) (R : OnRim n κ b H U) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Stray n κ b H U (partWay p z β) z := by
  have o : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have v : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · refine .inl ⟨?_, h2⟩
    rw [o]
    rcases b1.eq_or_lt with rfl | b1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 b1) h1, mul_nonneg b0 h2.le]
  · exact .inr ⟨h1.mix h2 hb R b0 b1, .inl h2⟩
  · have k1 := h1.1
    have h4 : (partWay p z β).2 = p.2 := by rw [v, h3]; ring
    rcases h1.out hb R (z := partWay p z β) (by rw [o]; linarith [mul_nonneg b0 (sub_nonneg.2 (k1.trans h2.le))]) h4 with h | ⟨h, -⟩
    · exact .inr ⟨h, .inr ⟨h2, h3.trans h4.symm⟩⟩
    · exact .inl ⟨h, h2⟩

theorem half_off (a b c : ℕ) (h : |(a : ℝ) - b - c - 1 / 2| ≤ 1 / 4) : False := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have k1 : ((b + c : ℕ) : ℝ) < (a : ℕ) := by push_cast; linarith
  have k2 : ((a : ℕ) : ℝ) < (b + c + 1 : ℕ) := by push_cast; linarith
  have k1 := Nat.cast_lt.1 k1
  have k2 := Nat.cast_lt.1 k2
  omega

end disc

section look

open SevenMixed (Turn)
open SevenOver (homeAt_iff waitAt_iff)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i f : Fin n} {b ρ : ℝ} {z : ℝ × ℝ}

/-- **One bad look of a leader that is less than `2/5` outside and more than `3/4` above some follower**: it goes straight outwards.  (`SevenLastHomeOutRipe.high_out` is the case of the base column.) -/
theorem bad_level (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (o : offs b (x i).1 < 2 / 5) (hf : Inner n (x f).1) (hi : (x f).2 + 3 / 4 < (x i).2) : offs b (x i).1 ≤ offs b z.1 ∧ z.2 = (x i).2 := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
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
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨-, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hfi : f ≠ i := fun h => hf b' hb' (h ▸ hw')
  have hw := hlow _ (inner_tidy (hQ.mem hfi) hf) hf.foll
  change w ≤ (x f).2 - (x i).2 at hw
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have e1 : offs b' z.1 = offs b' (x i).1 + β * (offs b' t.1 - offs b' (x i).1) := by
    rw [hz]; unfold partWay; simp only; exact offs_mix hb _ _ _
  have e2 : z.2 = (x i).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h6, -⟩⟩⟩
  · exact absurd h o.ne
  · linarith
  · rw [e1, e2, half]
    exact ⟨by linarith [mul_nonneg b0 (by linarith : (0 : ℝ) ≤ 1 / 2 - offs b' (x i).1)], by ring⟩
  · exact absurd ⟨o, by linarith⟩ h6

end look

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p q : Fin w.1.n}
  {s t u v σ T N J τ : ℕ} {H B X β : ℝ} {U : ℝ → Prop}

/-! ## 2. What a follower and a leader read, the leaders `Apart` -/

/-- **One look of a follower `q`, the leaders `Apart`**: it stays at its height; or its leader `l` is exactly at a signal point for it, for a level `Ξ` that all others of its half fit, and it goes down; or all other followers are exactly on their rows under some `X`, and `q` goes within `1/4` of the row of the leaders. -/
theorem foll_read (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hq : Fo r α c q) (oq : Own b (plc r α c 0 q).1) (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨
    (∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 q).1 k ∧
      (offs b (plc r α c t l).1 < 0 ∧ (plc r α c t l).2 < Ξ ∧ Ξ - 1 / 3 ≤ (plc r α c t l).2) ∧
      ∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → f ≠ q → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f) ∨
    ∃ X, (∀ f, f ≠ q → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) ∧ |(plc r α c t q).2 - rowOf w.1.col X l| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) q).2 - rowOf w.1.col X l| ≤ 1 / 4 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hq' := D.inner t hq
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hq' hT (D.lead t) z])
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hq' hT (D.lead' t) z'])
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hq'.foll hT with h | home | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, oth, -⟩
  · exact .inl (by rw [h])
  · rcases SevenLastFalls.look_read tm D.even hq'.foll hT home with h | ⟨a, X, V, γ, s, g0, g1, ez, hs, hs0⟩
    · exact .inl (by rw [h])
    by_cases ha : a = w.1.col l
    · subst ha
      refine .inr (.inr ⟨X, fun f hf hF => ?_, V.own.1, ?_⟩)
      · by_contra hne
        obtain ⟨β, p, hp, hc, -⟩ := (V.others f hf (D.inner t hF).foll).2 (sub_ne_zero.2 hne)
        exact A.2 f hF (hc.symm.trans (lead_col D A hp))
      · have h1 := V.own.1
        unfold rowOf
        generalize row X (rk (palette w.1.col) (w.1.col l)) = R at h1 ez ⊢
        obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨a3, a4⟩ := abs_le.1 hs
        rw [ez, show (plc r α c t q).2 + γ * (R + s - (plc r α c t q).2) - R = ((plc r α c t q).2 - R) + γ * (s - ((plc r α c t q).2 - R)) by ring]
        exact abs_le.2 (SevenLastHomeFew.hull a1 a2 a3 a4 g0 g1)
    · left
      have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
      have h0 : s = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := hs0 h
        exact no β p hp hc
      have h1 : (plc r α c t q).2 - row X (rk (palette w.1.col) a) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
        exact no β p hp hc
      rw [ez, h0]
      linear_combination -γ * h1
  · have oq' : Own b (plc r α c t q).1 := by rw [D.column t hq]; exact oq
    have hβ : β = b := own_unique hp.1 (D.lead t).1 (tm.onCol hq'.foll) hoβ oq'
    subst hβ
    obtain rfl : p = l := by
      rcases D.third hp with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h D.ne
    obtain ⟨m1, m2, m3, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hq'.foll) hoβ hq'.foll k1 k2
    refine .inr (.inl ⟨Ξ, k, k1, k2, by rw [← D.column t hq]; exact hs, by rw [hs]; exact ⟨m1, m2, m3⟩, fun f hf of hne => oth f (D.inner t hf).foll (by rw [D.column t hf]; exact of) hne⟩)

/-- **A service that a leader reads, for the half of `l`**: `l` is not above its level and less than `1/3` below, and a follower of the half is on the level, or on its row, or `l` is exactly at its signal point. -/
theorem half_read (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (S : Serve w.1.col (plc r α c t) (plc r α c t) X) :
    ((plc r α c t l).2 ≤ X ∧ X - 1 / 3 < (plc r α c t l).2) ∧ ∀ q, Fo r α c q → Own b (plc r α c 0 q).1 →
      (plc r α c t q).2 = X ∨ (plc r α c t q).2 = rowOf w.1.col X q ∨
      ((rowOf w.1.col X q ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ X) ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b X q) := by
  have hb := (D.lead t).1
  refine ⟨?_, fun q hq oq => ?_⟩
  · obtain ⟨f, hf, of, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l (D.lead t)
    obtain ⟨-, -, h1, h2, -⟩ := tm.way_facts (col := w.1.col) (Ξ := X) hb hf of s0 s1
    rw [ex]; exact ⟨h1, h2⟩
  · have hq' := (D.inner t hq).foll
    rcases (S.foll q hq').2 with ⟨-, h | h⟩ | ⟨h1, -, h2, β, p, hp, o, hs, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have hβ : β = b := own_unique hp.1 hb (tm.onCol hq') o (by rw [D.column t hq]; exact oq)
      subst hβ
      obtain rfl : p = l := by
        rcases D.third hp with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h D.ne
      exact .inr (.inr ⟨⟨h1, h2⟩, hs⟩)

/-- `l` is not at the signal points of two followers at the same time. -/
theorem one_called (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hq : Fo r α c q) (oq : Own b (plc r α c 0 q).1) (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1)
    (h1 : plc r α c t l = signalFor w.1.col (plc r α c t) b X q) (h2 : plc r α c t l = signalFor w.1.col (plc r α c t) b X f) : q = f :=
  (tm.signal_inj (Ξ := X) (D.lead t).1 (D.inner t hq).foll (by rw [D.column t hq]; exact oq) (D.inner t hf).foll (by rw [D.column t hf]; exact of) zero_le_one le_rfl
    (by rw [onWay_one, ← h1, h2])).2

/-! ## 3. A follower between its row and `H`, and a leader astray -/

/-- **Three followers of the half of `b`**: all different. -/
structure Crew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (i g j : Fin w.1.n) : Prop where
  foll : Fo r α c i ∧ Fo r α c g ∧ Fo r α c j
  own : Own b (plc r α c 0 i).1 ∧ Own b (plc r α c 0 g).1 ∧ Own b (plc r α c 0 j).1
  ne : j ≠ i ∧ j ≠ g
  two : i ≠ g

/-- The columns of the three. -/
def Barred (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i g j : Fin w.1.n) (u : ℝ) : Prop :=
  u = (plc r α c 0 i).1 ∨ u = (plc r α c 0 g).1 ∨ u = (plc r α c 0 j).1

/-- **The leader `l` is astray from the three**, place and target: in the disc under its end `(b, H)`, not at a signal point for one of them; or it goes, or is, outside. -/
def Astray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l i g j : Fin w.1.n) (t : ℕ) : Prop :=
  Stray w.1.n (palette w.1.col).card b H (Barred r α c i g j) (plc r α c t l) (tgt r α c t l)

/-- **`j` is stranded**: `g` rests on its row under `H`, `i` rests on `H`, or on its row with another colour than `g`, `j` is strictly between its own row and `H`, place and target, and `l` is astray. -/
structure Strand (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l i g j : Fin w.1.n) (t : ℕ) : Prop where
  crew : Crew r α c b i g j
  low : At r α c (rowOf w.1.col H g) t g
  side : At r α c H t i ∨ (At r α c (rowOf w.1.col H i) t i ∧ w.1.col i ≠ w.1.col g)
  mid : (rowOf w.1.col H j < (plc r α c t j).2 ∧ (plc r α c t j).2 < H) ∧ (rowOf w.1.col H j < (tgt r α c t j).2 ∧ (tgt r α c t j).2 < H)
  lead : Astray r α c b H l i g j t

theorem Crew.rim (C : Crew r α c b i g j) (D : Duo r α c e b b' l l') : OnRim w.1.n (palette w.1.col).card b H (Barred r α c i g j) := by
  have pt : ∀ q, Fo r α c q → Own b (plc r α c 0 q).1 → ∀ k, 1 ≤ k → k ≤ (palette w.1.col).card →
      offs b (sig w.1.n (palette w.1.col).card b H (plc r α c 0 q).1 k).1 ^ 2 + (H - (sig w.1.n (palette w.1.col).card b H (plc r α c 0 q).1 k).2) ^ 2 = 1 / 9 := fun q hq oq k k1 k2 =>
    (SevenRowGroups.sig_point D.n5 D.even (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) hq⟩ oq hq.foll k1 k2).2.2.2
  rintro u (rfl | rfl | rfl) k k1 k2
  exacts [pt i C.foll.1 C.own.1 k k1 k2, pt g C.foll.2.1 C.own.2.1 k k1 k2, pt j C.foll.2.2 C.own.2.2 k k1 k2]

theorem rows_ne (h : w.1.col i ≠ w.1.col g) : rowOf w.1.col H i ≠ rowOf w.1.col H g := fun k => by
  unfold rowOf row at k
  have k : (rk (palette w.1.col) (w.1.col i) : ℝ) = rk (palette w.1.col) (w.1.col g) := by linarith
  exact h (rk_inj (mem_palette _ i) (mem_palette _ g) (by exact_mod_cast k))

/-- Who is on `H` or on its row under `H`, and also on `X` or on its row under `X`, with `X` at most `1/3` away from `H`: `X` is `H`. -/
theorem level_eq {y : ℝ} (h : y = H ∨ y = rowOf w.1.col H q) (h' : y = X ∨ y = rowOf w.1.col X q) (h1 : H - 1 / 3 ≤ X) (h2 : X ≤ H + 1 / 3) : X = H := by
  have k1 := rowOf_le w.1.col H q
  have k2 := rowOf_le w.1.col X q
  have k3 := rowOf_sub (w := w) H X q
  rcases h with h | h <;> rcases h' with h' | h' <;> linarith

theorem Strand.sides (S : Strand r α c b H l i g j t) : (plc r α c t i).2 = H ∨ (plc r α c t i).2 = rowOf w.1.col H i := S.side.imp And.left fun h => h.1.1

/-- There is no homecoming: `i` and `g` have different heights. -/
theorem Strand.no_home (S : Strand r α c b H l i g j t) (D : Duo r α c e b b' l l') : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, hX⟩
  have h1 := hX.1 i (D.inner t S.crew.foll.1)
  have h2 := hX.1 g (D.inner t S.crew.foll.2.1)
  have h3 := S.low.1
  have h4 := rowOf_le w.1.col H g
  rcases S.side with ⟨h, -⟩ | ⟨⟨h, -⟩, hue⟩
  · linarith
  · exact rows_ne hue (H := H) (by linarith)

/-- `j` is neither on `H` nor on its row. -/
theorem Strand.off (S : Strand r α c b H l i g j t) : ¬ ((plc r α c t j).2 = H ∨ (plc r α c t j).2 = rowOf w.1.col H j) := by
  rintro (h | h) <;> linarith [S.mid.1.1, S.mid.1.2]

/-- **The leader `l` has no good view**: a service would be on `H` with `l` at the signal point for `j`; a final view would have `j` alone off its row, and above it, in the half of `l`. -/
theorem Strand.dark (S : Strand r α c b H l i g j t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') : ¬ Snd w.1.col (plc r α c t) l := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨⟨fi, fg, fj⟩, ⟨oi, og, oj⟩, ⟨ji, jg⟩, ig⟩ := id S.crew
  have K : Disc w.1.n (palette w.1.col).card b H (Barred r α c i g j) (plc r α c t l) := by
    rcases S.lead with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 z)
    · exact h
  have hi := K.high
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm (D.lead t) hI
    obtain ⟨⟨h1, h2⟩, rd⟩ := half_read D tm Sv
    have b1 : H - 1 / 3 ≤ X := hi.trans h1
    have b2 : X ≤ H + 1 / 3 := by linarith [K.2.1]
    have hX : X = H := by
      rcases or_assoc.2 (rd g fg og) with h | ⟨-, h⟩
      · exact level_eq (.inr S.low.1) h b1 b2
      rcases or_assoc.2 (rd i fi oi) with h' | ⟨-, h'⟩
      · exact level_eq S.sides h' b1 b2
      · exact absurd (one_called D tm fi oi fg og h' h) ig
    subst hX
    rcases or_assoc.2 (rd j fj oj) with h | ⟨-, h⟩
    · exact S.off h
    · refine K.2.2.2 _ (.inr (.inr rfl)) (rk (palette w.1.col) (w.1.col j)) (rk_pos (mem_palette _ j)) (rk_le _ _) ?_
      rw [h]; unfold signalFor; rw [D.column t fj]
  · have ng := near_final D (D.lead t) hF fg
    have ni := near_final D (D.lead t) hF fi
    rw [S.low.1] at ng
    rcases S.sides with h | h
    · rw [h] at ni; exact pair_clash ni ng
    by_cases hX : X = H
    · subst hX
      obtain ⟨-, -, ⟨k, -⟩ | ⟨-, k⟩⟩ := off_lead D A tm (D.lead t) hF fj fun k => S.off (.inr k)
      · linarith [S.mid.1.1]
      · exact k (by rw [D.column t fj]; exact oj)
    · have ne : ∀ {q : Fin w.1.n}, (plc r α c t q).2 = rowOf w.1.col H q → (plc r α c t q).2 ≠ rowOf w.1.col X q := fun {q} k k' => hX (by linarith [rowOf_sub (w := w) H X q])
      exact ig (off_one D A tm (D.lead t) hF fi (ne h) fg (ne S.low.1))

/-- **One look of a follower beside a stranded `j`**: `i` and `g` stay, and the new target of `j` is strictly between its row and `H` again. -/
theorem Strand.look (S : Strand r α c b H l i g j t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hq : q = i ∨ q = g ∨ q = j) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨ (q = j ∧ rowOf w.1.col H j < (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 < H) := by
  have D := O.duo
  obtain ⟨⟨fi, fg, fj⟩, ⟨oi, og, oj⟩, ⟨ji, jg⟩, ig⟩ := id S.crew
  have fq : Fo r α c q := by rcases hq with rfl | rfl | rfl; exacts [fi, fg, fj]
  have oq : Own b (plc r α c 0 q).1 := by rcases hq with rfl | rfl | rfl; exacts [oi, og, oj]
  rcases foll_read O ht A fq oq (S.no_home D) hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m1, m2, m3⟩, oth⟩ | ⟨X, oth, h1, h2⟩
  · exact .inl h
  · -- a signal: its level is `H`, and `j` does not fit, or `l` is at a signal point for `j`
    exfalso
    have K : Disc w.1.n (palette w.1.col).card b H (Barred r α c i g j) (plc r α c t l) := by
      rcases S.lead with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (not_lt.2 m1.le)
      · exact h
    have b1 : H - 1 / 3 ≤ Ξ := K.high.trans m2.le
    have b2 : Ξ ≤ H + 1 / 3 := by linarith [K.2.1]
    have hX : Ξ = H := by
      by_cases h : q = g
      · exact level_eq S.sides (oth i fi oi (by rw [h]; exact ig)) b1 b2
      · exact level_eq (.inr S.low.1) (oth g fg og (Ne.symm h)) b1 b2
    subst hX
    by_cases h : q = j
    · subst h; exact K.2.2.2 _ (.inr (.inr rfl)) k k1 k2 hs
    · exact S.off (oth j fj oj (Ne.symm h))
  · -- all others are exactly on their rows under `X`
    have lg := S.low.1
    have onH : ∀ {f}, (plc r α c t f).2 = rowOf w.1.col H f → (plc r α c t f).2 = rowOf w.1.col X f → X = H := fun {f} a1 a2 => by linarith [rowOf_sub (w := w) H X f]
    rcases hq with rfl | rfl | rfl
    · have hX := onH lg (oth g ig.symm fg)
      subst hX
      exact absurd (.inr (oth j ji fj)) S.off
    · rcases S.sides with h | h
      · exfalso
        have h3 := oth i ig fi
        rw [lg] at h1
        rw [h] at h3
        unfold rowOf row at h1 h3
        refine half_off (rk (palette w.1.col) (w.1.col l)) (rk (palette w.1.col) (w.1.col q)) (rk (palette w.1.col) (w.1.col i)) ?_
        rw [show (rk (palette w.1.col) (w.1.col l) : ℝ) - rk (palette w.1.col) (w.1.col q) - rk (palette w.1.col) (w.1.col i) - 1 / 2 =
          H - (rk (palette w.1.col) (w.1.col q) + 1 / 2) - (X - (rk (palette w.1.col) (w.1.col l) + 1 / 2)) by linarith]
        exact h1
      · have hX := onH h (oth i ig fi)
        subst hX
        exact absurd (.inr (oth j jg fj)) S.off
    · have hX := onH lg (oth g jg.symm fg)
      subst hX
      refine .inr ⟨rfl, ?_, ?_⟩
      · have ne := A.2 q fj
        have h3 := S.mid.1.1
        have a1 := (abs_le.1 h1).2
        have a2 := (abs_le.1 h2).1
        unfold rowOf row at *
        have h4 : (rk (palette w.1.col) (w.1.col l) : ℝ) < (rk (palette w.1.col) (w.1.col q) + 1 : ℕ) := by push_cast; linarith
        have h4 := Nat.cast_lt.1 h4
        have h5 : rk (palette w.1.col) (w.1.col l) ≠ rk (palette w.1.col) (w.1.col q) := fun h => ne (rk_inj (mem_palette _ q) (mem_palette _ l) h.symm)
        have h6 : ((rk (palette w.1.col) (w.1.col l) + 1 : ℕ) : ℝ) ≤ rk (palette w.1.col) (w.1.col q) := Nat.cast_le.2 (by omega)
        push_cast at h6
        linarith
      · linarith [(abs_le.1 h2).2, rowOf_le w.1.col X l]

/-- **One event of a leader that has no good view**, beside a follower that is `3/2` or more under `H`: it stays astray. -/
theorem Astray.next (S : Astray r α c b H l i g j t) (C : Crew r α c b i g j) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ¬ ∃ X, HomeX (plc r α c t) X)
    (hS : r.Looks t l → 0 < offs b (plc r α c t l).1 ∨ ¬ Snd w.1.col (plc r α c t) l) (gl : (plc r α c t g).2 ≤ H - 3 / 2) : Astray r α c b H l i g j (t + 1) := by
  have D := O.duo
  unfold Astray at S ⊢
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · rw [e1, e2]; exact S.mix D.b0 (C.rim D) b0 b1
  have hS : ¬ Snd w.1.col (plc r α c t) l := (hS hl).elim (fun h k => absurd h (not_lt.2 (in_of_snd D k).1)) id
  rw [e1]
  rcases S with ⟨h, -⟩ | ⟨h, -⟩
  · exact .inl ⟨h, (lt_min (by norm_num) h).trans_le (D.symm.bad_mono hl ⟨hH, hS⟩).1⟩
  · obtain ⟨k1, k2⟩ := bad_level D.n5 (D.lead t) D.b0 hT hH (O.no_wait ht) hS (h.1.trans_lt (by norm_num)) (D.inner t C.foll.2.1) (by linarith [h.high])
    exact .inr ⟨h, h.out D.b0 (C.rim D) k1 k2⟩

/-- A part of the way between two heights that are both strictly between `A` and `B`. -/
theorem between {A B x y γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : A < x ∧ x < B) (h2 : A < y ∧ y < B) : A < x + γ * (y - x) ∧ x + γ * (y - x) < B := by
  rcases g1.eq_or_lt with rfl | g1
  · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · exact ⟨by nlinarith [mul_pos (sub_pos.2 g1) (sub_pos.2 h1.1), mul_nonneg g0 (sub_pos.2 h2.1).le], by nlinarith [mul_pos (sub_pos.2 g1) (sub_pos.2 h1.2), mul_nonneg g0 (sub_pos.2 h2.2).le]⟩

/-- **One event: `j` stays stranded.** -/
theorem Strand.next (S : Strand r α c b H l i g j t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') : Strand r α c b H l i g j (t + 1) := by
  have D := O.duo
  have hg : r.Looks t g → (tgt r α c (t + 1) g).2 = (plc r α c t g).2 := fun hl => (S.look O ht A (.inr (.inl rfl)) hl).resolve_right fun h => S.crew.ne.2 h.1.symm
  have hi : r.Looks t i → (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := fun hl => (S.look O ht A (.inl rfl) hl).resolve_right fun h => S.crew.ne.1 h.1.symm
  refine ⟨S.crew, rest_next D S.low hg, S.side.imp (fun h => rest_next D h hi) fun h => ⟨rest_next D h.1 hi, h.2⟩, ?_,
    S.lead.next S.crew O ht (S.no_home D) (fun _ => .inr (S.dark D A)) (by rw [S.low.1]; exact rowOf_le _ _ _)⟩
  rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨between g0 g1 S.mid.1 S.mid.2, S.mid.2⟩
  · rw [e1]
    refine ⟨S.mid.1, ?_⟩
    rcases S.look O ht A (.inr (.inr rfl)) hl with h | ⟨-, h⟩
    · rw [h]; exact S.mid.1
    · exact h

/-- **A stranded follower ends the start**, wherever the other leader is: over in time. -/
theorem strand_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Strand r α c b H l i g j s) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  have all : ∀ τ, s ≤ τ → τ ≤ T → Strand r α c b H l i g j τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ _ ih => exact fun a => (ih (by omega)).next O (by omega) A
  unfold goneEpochs at hE
  exact SevenLastHomeAlone.blind_over (g := g) (y := rowOf w.1.col H g) O.symm hB.symm hN hJ S.crew.foll.2.1 (fun τ h1 h2 => (all τ h1 h2).no_home D)
    (fun τ h1 h2 _ => (all τ h1 h2).dark D A) (fun τ h1 h2 => (all τ h1 h2).low) (epochs_fewer hE (by omega))

/-! ## 4. An old target between the own row and `H`, before the follower has left `H` -/

/-- **`j` is loose**: it is still on `H`, and its old target is strictly between its own row and `H`; `g` rests on its row under `H`; `i` rests on its row too, with another colour than `g`, or on `H` and farther from the base than `j`; and `l` is astray. -/
structure Loose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l i g j : Fin w.1.n) (t : ℕ) : Prop where
  crew : Crew r α c b i g j
  low : At r α c (rowOf w.1.col H g) t g
  side : (At r α c H t i ∧ |(plc r α c 0 j).1 - b| < |(plc r α c 0 i).1 - b|) ∨ (At r α c (rowOf w.1.col H i) t i ∧ w.1.col i ≠ w.1.col g)
  wait : (plc r α c t j).2 = H ∧ rowOf w.1.col H j < (tgt r α c t j).2 ∧ (tgt r α c t j).2 < H
  lead : Astray r α c b H l i g j t

/-- **`l` is sent to `j`**: `j` is loose, and `l` looks, has a good view, and its new target is exactly the signal point for `j`. -/
structure Meets (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l i g j : Fin w.1.n) (t : ℕ) : Prop where
  loose : Loose r α c b H l i g j t
  look : r.Looks t l ∧ Snd w.1.col (plc r α c t) l
  aim : tgt r α c (t + 1) l = signalFor w.1.col (plc r α c t) b H j

theorem Loose.no_home (S : Loose r α c b H l i g j t) (D : Duo r α c e b b' l l') : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, hX⟩
  linarith [hX.1 j (D.inner t S.crew.foll.2.2), hX.1 g (D.inner t S.crew.foll.2.1), S.low.1, S.wait.1, rowOf_le w.1.col H g]

/-- **`i` and `g` stay when they look**: a signal would be on `H`, but `l` is at no signal point for them; and `j` on `H` fits no final phase beside a follower on its row under `H`. -/
theorem Loose.stays (S : Loose r α c b H l i g j t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hq : q = i ∨ q = g) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 = (plc r α c t q).2 := by
  have D := O.duo
  obtain ⟨⟨fi, fg, fj⟩, ⟨oi, og, oj⟩, ⟨ji, jg⟩, ig⟩ := id S.crew
  have fq : Fo r α c q := by rcases hq with rfl | rfl; exacts [fi, fg]
  have oq : Own b (plc r α c 0 q).1 := by rcases hq with rfl | rfl; exacts [oi, og]
  have jq : j ≠ q := by rcases hq with rfl | rfl; exacts [ji, jg]
  have hj := S.wait.1
  rcases foll_read O ht A fq oq (S.no_home D) hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m1, m2, m3⟩, oth⟩ | ⟨X, oth, h1, -⟩
  · exact h
  · exfalso
    have K : Disc w.1.n (palette w.1.col).card b H (Barred r α c i g j) (plc r α c t l) := by
      rcases S.lead with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (not_lt.2 m1.le)
      · exact h
    have hX : Ξ = H := level_eq (.inl hj) (oth j fj oj jq) (K.high.trans m2.le) (by linarith [K.2.1])
    subst hX
    exact K.2.2.2 _ (by rcases hq with rfl | rfl; exacts [.inl rfl, .inr (.inl rfl)]) k k1 k2 hs
  · exfalso
    have h3 := oth j jq fj
    rw [hj] at h3
    by_cases h : q = g
    · subst h
      rw [S.low.1] at h1
      unfold rowOf row at h1 h3
      refine half_off (rk (palette w.1.col) (w.1.col l)) (rk (palette w.1.col) (w.1.col q)) (rk (palette w.1.col) (w.1.col j)) ?_
      rw [show (rk (palette w.1.col) (w.1.col l) : ℝ) - rk (palette w.1.col) (w.1.col q) - rk (palette w.1.col) (w.1.col j) - 1 / 2 =
        H - (rk (palette w.1.col) (w.1.col q) + 1 / 2) - (X - (rk (palette w.1.col) (w.1.col l) + 1 / 2)) by linarith]
      exact h1
    · have h4 := oth g (Ne.symm h) fg
      rw [S.low.1] at h4
      linarith [rowOf_sub (w := w) H X g, rowOf_le w.1.col X j]

/-- **A good view of `l`, while `j` is loose, is the view of a service on `H`.** -/
theorem Loose.view (S : Loose r α c b H l i g j t) (D : Duo r α c e b b' l l') (hS : Snd w.1.col (plc r α c t) l) :
    ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) H ∧ ¬ SeesFinal r α c t l := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨⟨fi, fg, fj⟩, ⟨oi, og, oj⟩, ⟨ji, jg⟩, ig⟩ := id S.crew
  have K : Disc w.1.n (palette w.1.col).card b H (Barred r α c i g j) (plc r α c t l) := by
    rcases S.lead with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 z)
    · exact h
  have nf : ¬ SeesFinal r α c t l := by
    rintro ⟨a, -, X, hF⟩
    have h1 := near_final D (D.lead t) hF fj
    have h2 := near_final D (D.lead t) hF fg
    rw [S.wait.1] at h1
    rw [S.low.1] at h2
    exact pair_clash h1 h2
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  swap
  · exact absurd ⟨a, ha, X, hF⟩ nf
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm (D.lead t) hI
  obtain ⟨⟨h1, h2⟩, rd⟩ := half_read D tm Sv
  have hX : X = H := by
    have b1 := K.high.trans h1
    have b2 : X ≤ H + 1 / 3 := by linarith [K.2.1]
    rcases or_assoc.2 (rd g fg og) with h | ⟨-, h⟩
    · exact level_eq (.inr S.low.1) h b1 b2
    rcases or_assoc.2 (rd j fj oj) with h' | ⟨-, h'⟩
    · exact level_eq (.inl S.wait.1) h' b1 b2
    · exact absurd (one_called D tm fj oj fg og h' h) jg
  subst hX
  exact ⟨a, ha, hI, nf⟩

/-- **A good look of `l` while `j` is loose**: its new target is the signal point for `j`, or it is in the disc and at no signal point for one of the three. -/
theorem Loose.good (S : Loose r α c b H l i g j t) (D : Duo r α c e b b' l l') (hl : r.Looks t l) (hS : Snd w.1.col (plc r α c t) l) :
    tgt r α c (t + 1) l = signalFor w.1.col (plc r α c t) b H j ∨ Disc w.1.n (palette w.1.col).card b H (Barred r α c i g j) (tgt r α c (t + 1) l) := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨⟨fi, fg, fj⟩, ⟨oi, og, oj⟩, ⟨ji, jg⟩, ig⟩ := id S.crew
  have hb := (D.lead t).1
  have K : Disc w.1.n (palette w.1.col).card b H (Barred r α c i g j) (plc r α c t l) := by
    rcases S.lead with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 z)
    · exact h
  obtain ⟨a, ha, hI, nf⟩ := S.view D hS
  obtain ⟨Sv, Od⟩ := SevenSeenService.lead_look tm (D.lead t) (D.look hl).2.2 hI nf
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', ex, ey, h1, -⟩ := Sv.lead b l (D.lead t)
  have od := (Od b l (D.lead t)).2
  rw [Function.update_self] at ey od
  by_cases hj : tgt r α c (t + 1) l = signalFor w.1.col (plc r α c t) b H j
  · exact .inl hj
  obtain ⟨-, n2, n3, -, n4, -⟩ := tm.way_facts (col := w.1.col) (Ξ := H) hb hf of s0' s1'
  rw [← ey] at n2 n3 n4
  refine .inr ⟨not_lt.1 fun h => n2 (SevenSeen.out_offs.2 (.inr ⟨D.b0, h⟩)), n3, ?_, ?_⟩
  · have h2 : offs b (tgt r α c (t + 1) l).1 ^ 2 = |(tgt r α c (t + 1) l).1 - b| ^ 2 := by rw [← SevenOver.offs_abs, sq_abs]
    rw [h2]; nlinarith
  -- at a signal point for one of the three
  have dec : ∀ q, Fo r α c q → Own b (plc r α c 0 q).1 → ∀ k, 1 ≤ k → k ≤ (palette w.1.col).card → tgt r α c (t + 1) l = sig w.1.n (palette w.1.col).card b H (plc r α c 0 q).1 k →
      s' = 1 ∧ f = q ∧ tgt r α c (t + 1) l = signalFor w.1.col (plc r α c t) b H q := fun q hq oq k k1 k2 he => by
    rw [← D.column t hq] at he oq
    obtain ⟨d1, d2, d3⟩ := tm.way_decode hb hf of (D.inner t hq).foll oq s0' s1' k1 k2 (ey.symm.trans he)
    subst d2
    exact ⟨d1, rfl, by rw [he, d3]; rfl⟩
  -- whose follower is on its row: then `l` is at this point already
  have row_no : ∀ q, Barred r α c i g j (plc r α c 0 q).1 → Fo r α c q → (plc r α c t q).2 = rowOf w.1.col H q → s' = 1 → f = q → False := fun q hB hq hr d1 d2 => by
    subst d2 d1
    have : s = 1 := le_antisymm s1 (not_lt.1 fun h => h1 h hr)
    subst this
    rw [onWay_one] at ex
    exact K.2.2.2 _ hB _ (rk_pos (mem_palette _ f)) (rk_le _ _) (by rw [ex]; unfold signalFor; rw [D.column t hq])
  rintro u (rfl | rfl | rfl) k k1 k2 he
  · obtain ⟨d1, d2, d3⟩ := dec i fi oi k k1 k2 he
    rcases S.side with ⟨-, h⟩ | ⟨h, -⟩
    · have oi' : Own b (plc r α c t i).1 := by rw [D.column t fi]; exact oi
      have cl := od i (D.inner t fi).foll oi' 1 one_pos le_rfl (by rw [onWay_one]; exact d3) j (D.inner t fj).foll (by rw [D.column t fj]; exact oj) (by rw [D.column t fi, D.column t fj]; exact h)
      linarith [S.wait.1, rowOf_le w.1.col H j]
    · exact row_no i (.inl rfl) fi h.1 d1 d2
  · obtain ⟨d1, d2, -⟩ := dec g fg og k k1 k2 he
    exact row_no g (.inr (.inl rfl)) fg S.low.1 d1 d2
  · exact hj (dec j fj oj k k1 k2 he).2.2

/-- **One event while `j` is loose**: `l` is sent to `j`, or `j` is still loose, or it is stranded. -/
theorem Loose.next (S : Loose r α c b H l i g j t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (no : ¬ Meets r α c b H l i g j t) :
    Loose r α c b H l i g j (t + 1) ∨ Strand r α c b H l i g j (t + 1) := by
  have D := O.duo
  have low := rest_next D S.low fun hl => S.stays O ht A (.inr rfl) hl
  have side : (At r α c H (t + 1) i ∧ |(plc r α c 0 j).1 - b| < |(plc r α c 0 i).1 - b|) ∨ (At r α c (rowOf w.1.col H i) (t + 1) i ∧ w.1.col i ≠ w.1.col g) :=
    S.side.imp (fun h => ⟨rest_next D h.1 fun hl => S.stays O ht A (.inl rfl) hl, h.2⟩) fun h => ⟨rest_next D h.1 fun hl => S.stays O ht A (.inl rfl) hl, h.2⟩
  have lead : Astray r α c b H l i g j (t + 1) := by
    by_cases h : r.Looks t l ∧ Snd w.1.col (plc r α c t) l
    · obtain ⟨hl, hS⟩ := h
      have K : Disc w.1.n (palette w.1.col).card b H (Barred r α c i g j) (plc r α c t l) := by
        rcases S.lead with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h (not_lt.2 (in_of_snd D hS).1)
        · exact h
      refine .inr ⟨by rw [(D.look hl).2.1]; exact K, .inl ((S.good D hl hS).resolve_left fun h => no ⟨S, ⟨hl, hS⟩, h⟩)⟩
    · exact S.lead.next S.crew O ht (S.no_home D) (fun hl => .inr fun hS => h ⟨hl, hS⟩) (by rw [S.low.1]; exact rowOf_le _ _ _)
  obtain ⟨w1, w2, w3⟩ := S.wait
  rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, e0, -⟩
  swap
  · rw [e0, w1] at w3; exact absurd w3 (lt_irrefl _)
  have e3 : (plc r α c (t + 1) j).2 = H + γ * ((tgt r α c t j).2 - H) := by rw [e1, ← w1]; rfl
  rcases g0.eq_or_lt with h | h
  · exact .inl ⟨S.crew, low, side, ⟨by rw [e3, ← h]; ring, by rw [e2]; exact ⟨w2, w3⟩⟩, lead⟩
  · refine .inr ⟨S.crew, low, side.imp And.left id, ⟨?_, by rw [e2]; exact ⟨w2, w3⟩⟩, lead⟩
    rw [e3]
    have k := mul_pos h (sub_pos.2 w3)
    exact ⟨by linarith [mul_nonneg (sub_nonneg.2 g1) (sub_pos.2 w3).le], by linarith⟩

/-- **From a loose follower**: over in time, or `l` is sent to `j` while the old target of `j` is pending.  Nothing is asked of `l'`, nor of the other followers. -/
theorem loose_meets (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Loose r α c b H l i g j s) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Meets r α c b H l i g j τ := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨x, E, hE⟩ := epochs_add 1 hE
  have xT := epochs_le hE
  obtain ⟨x', E, hx⟩ := E
  have hx : x' ≤ x := hx
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E j
  have all : ∀ τ, s ≤ τ → τ ≤ v → Loose r α c b H l i g j τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ h1 ih =>
      intro a
      exact ((ih (by omega)).next O (by omega) A (no τ h1 (by omega))).resolve_right fun S' => strand_ends O hB hN hJ A S' (epochs_earlier (by omega) hE)
  have h := (all v v1 le_rfl).wait
  rw [(D.look v3).1] at h
  linarith [h.1, h.2.2]

/-- **What `l` has read when it is sent to `j`**: the places fit the service on `H`, and all followers of its half that are nearer to its base than `j` are on their rows. -/
theorem Meets.fit (M : Meets r α c b H l i g j t) (D : Duo r α c e b b' l l') : (Serve w.1.col (plc r α c t) (plc r α c t) H ∧ Ord w.1.col (plc r α c t) (plc r α c t) H) ∧
    ∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → |(plc r α c 0 f).1 - b| < |(plc r α c 0 j).1 - b| → (plc r α c t f).2 = rowOf w.1.col H f := by
  obtain ⟨S, ⟨hl, hS⟩, aim⟩ := M
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, hI, nf⟩ := S.view D hS
  refine ⟨SevenSeenService.serve_of tm (D.lead t) hI, fun f hf of lt => ?_⟩
  have od := ((SevenSeenService.lead_look tm (D.lead t) (D.look hl).2.2 hI nf).2 b l (D.lead t)).2
  rw [Function.update_self] at od
  have fj := S.crew.foll.2.2
  exact od j (D.inner t fj).foll (by rw [D.column t fj]; exact S.crew.own.2.2) 1 one_pos le_rfl (by rw [onWay_one]; exact aim) f (D.inner t hf).foll
    (by rw [D.column t hf]; exact of) (by rw [D.column t hf, D.column t fj]; exact lt)

/-! ## 5. The residual -/

/-- A leader that rests exactly at its end is astray. -/
theorem astray_end (C : Crew r α c b i g j) (D : Duo r α c e b b' l l') (hp : plc r α c t l = (b, H)) (hz : tgt r α c t l = (b, H)) : Astray r α c b H l i g j t := by
  have K : Disc w.1.n (palette w.1.col).card b H (Barred r α c i g j) (b, H) := by
    refine ⟨(offs_base D.b0).le, le_rfl, by simp only [offs_base D.b0]; norm_num, fun u hu k k1 k2 he => ?_⟩
    have h := C.rim D (H := H) u hu k k1 k2
    rw [← he] at h
    simp only [offs_base D.b0] at h
    norm_num at h
  unfold Astray
  rw [hp, hz]; exact .inr ⟨K, .inl K⟩

/-- Beside a pair with `f` on `H` and `g` on its row, a third follower `j` of the half makes a `Crew`. -/
theorem pair_crew (P : Pair r α c b H t f g) (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1) (jf : j ≠ f) (jg : j ≠ g) : Crew r α c b f g j :=
  ⟨⟨P.foll.1, P.foll.2, hj⟩, ⟨P.own.1, P.own.2, oj⟩, ⟨jf, jg⟩, P.ne⟩

/-- **Beside a pair, `l` not inside, a third follower that has left `H` for an old target strictly between its row and `H` is stranded**, in a `Core`. -/
theorem core_strand (h : Core r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1)
    (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1)
    (mid : (rowOf w.1.col H j < (plc r α c t j).2 ∧ (plc r α c t j).2 < H) ∧ (rowOf w.1.col H j < (tgt r α c t j).2 ∧ (tgt r α c t j).2 < H)) : Strand r α c b H l f g j t := by
  obtain ⟨⟨p, z⟩, -⟩ := h.pending O ht P h0 z0
  have C := pair_crew P hj oj (fun k => by have h1 := mid.1.2; rw [k, P.rest.1.1] at h1; exact lt_irrefl _ h1) fun k => by have h1 := mid.1.1; rw [k, P.rest.2.1] at h1; exact lt_irrefl _ h1
  exact ⟨C, P.rest.2, .inl P.rest.1, mid, astray_end C O.duo p z⟩

/-- **Beside a pair, `l` not inside, a third follower `j` still on `H` with such a target is loose**, in a `Core`, if `f` is farther from the base than `j`. -/
theorem core_loose (h : Core r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1)
    (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1) (far : |(plc r α c 0 j).1 - b| < |(plc r α c 0 f).1 - b|)
    (wait : (plc r α c t j).2 = H ∧ rowOf w.1.col H j < (tgt r α c t j).2 ∧ (tgt r α c t j).2 < H) : Loose r α c b H l f g j t := by
  obtain ⟨⟨p, z⟩, -⟩ := h.pending O ht P h0 z0
  have C := pair_crew P hj oj (fun k => by rw [k] at far; exact lt_irrefl _ far) fun k => by
    have h1 := wait.1
    rw [k, P.rest.2.1] at h1
    linarith [rowOf_le w.1.col H g]
  exact ⟨C, P.rest.2, .inl ⟨P.rest.1, far⟩, wait, astray_end C O.duo p z⟩

/-- **The residual**: `Pith`, and if the leaders are `Apart`, two conditions, for both leaders and any height `y`.  `clear`, on one state: no follower is stranded.  `met`, on a later state: for every loose follower `j` there is a time up to `T` at which its leader is sent to `j` while the old target of `j` is still pending. -/
structure Pulp (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  pith : Pith r α c b b' l l' H t
  clear : Apart r α c l l' → ∀ y i g j, ¬ Strand r α c b y l i g j t ∧ ¬ Strand r α c b' y l' i g j t
  met : Apart r α c l l' → ∀ y i g j, (Loose r α c b y l i g j t → ∃ τ, t ≤ τ ∧ τ ≤ T ∧ Meets r α c b y l i g j τ) ∧
    (Loose r α c b' y l' i g j t → ∃ τ, t ≤ τ ∧ τ ≤ T ∧ Meets r α c b' y l' i g j τ)

/-- **From `Pith`**: over in time, or `Pulp` at the same time. -/
theorem pith_pulp (h : Pith r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) t T) : Pulp r α c b b' l l' H t T := by
  have E := epochs_fewer hE (Nat.le_add_left (goneEpochs J N) 1)
  exact ⟨h, fun A _ _ _ _ => ⟨fun S => strand_ends O hB hN hJ A S E, fun S => strand_ends O.symm hB.symm hN hJ (SevenLastHomeOutHalf.apart_symm A) S E⟩,
    fun A _ _ _ _ => ⟨fun S => loose_meets O hB hN hJ A S hE, fun S => loose_meets O.symm hB.symm hN hJ (SevenLastHomeOutHalf.apart_symm A) S hE⟩⟩

/-- **In a `Pulp` with a pair, leaders `Apart`, `l` not inside**: no third follower of the half is strictly between its row and `H` with place and target. -/
theorem Pulp.between (h : Pulp r α c b b' l l' H t T) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1)
    (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1) :
    ¬ ((rowOf w.1.col H j < (plc r α c t j).2 ∧ (plc r α c t j).2 < H) ∧ (rowOf w.1.col H j < (tgt r α c t j).2 ∧ (tgt r α c t j).2 < H)) := fun mid =>
  (h.clear A H f g j).1 (core_strand h.pith.core O ht P h0 z0 hj oj mid)

/-- **In a `Pulp` with a pair, leaders `Apart`, `l` not inside**: if a third follower `j` of the half waits on `H` with an old target strictly between its row and `H`, and `f` is farther from the base than `j`, then `l` is sent to `j` while this target is pending. -/
theorem Pulp.sent (h : Pulp r α c b b' l l' H t T) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1)
    (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1) (far : |(plc r α c 0 j).1 - b| < |(plc r α c 0 f).1 - b|)
    (wait : (plc r α c t j).2 = H ∧ rowOf w.1.col H j < (tgt r α c t j).2 ∧ (tgt r α c t j).2 < H) : ∃ τ, t ≤ τ ∧ τ ≤ T ∧ Meets r α c b H l f g j τ :=
  (h.met A H f g j).1 (core_loose h.pith.core O ht P h0 z0 hj oj far wait)

/-- `PithLeft` with `Pulp` in place of `Pith`. -/
def PulpLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Pulp r α c b b' l l' H τ T)

theorem PulpLeft.left (h : PulpLeft r α c b b' l l' H s T) : PithLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Pulp.pith⟩

theorem pulpLeft_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : PithLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (1 + goneEpochs J N) σ T) : PulpLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (pith_pulp h3 O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutPith` with `Pulp` in place of `Pith`.** -/
structure OutPulp (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ PulpLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutPulp` is contained in `OutPith`.** -/
theorem OutPulp.outPith (h : OutPulp r α c b b' l l' X t T) : OutPith r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outPulp_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutPith r α c b b' l l' X t σ) (hE : r.EpochsBetween (1 + goneEpochs J N) σ T) : OutPulp r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, pulpLeft_of O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutPulp`, or `InLess` as it is. -/
def HomePulp (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutPulp r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomePulp` is contained in `HomePith`.** -/
theorem HomePulp.homePith (h : HomePulp r α c b b' l l' t T) : HomePith r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutPulp.outPith id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomePulp` for one of the leaders.  Up to `T₁` as in `over_or_homePith`, then `1 + goneEpochs` epochs. -/
theorem over_or_homePulp {T₁ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T₁)
    (hE₂ : r.EpochsBetween (1 + goneEpochs J N) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomePulp r α c b b' l l' t T ∨ HomePulp r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homePith D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outPulp_of O hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outPulp_of O.symm hB.symm hN hJ h hE₂) id⟩)

end SevenLastHomeOutPith

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
