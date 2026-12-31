module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutLess

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `OutBack`

Hub task 7838, after 7823 (`SevenLastHomeOutLess.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `OutBack`: `Late` with one colour is closed in full, and `Early` is reduced to a condition on one state, `Called`.
`Late` with a false start is left as it is.

A **homecoming** (`HomeX`) on `H` is a state with all followers on `H` and each leader on its *home line*, from its *end* `(b, H)` on the base column to `2/5` outside with the slope `1/4`, not both at their ends.  A leader is *outside* if it is off its
base column on the side away from the followers.  An *old target* is one from a look before the present state.

## Results

1. **`drop_ends`**, item (2) of the task in full: at a homecoming on `H` all followers rest and have one colour, and `l`, at `(b, H)`, has a target straight below (`Drop`).  Then the start is over in time.  So `Late` leaves only the false start, and only
   with two colours or more among the followers (`Falsely`).
2. **`kinds_home`**: at *any* homecoming of an open run, whenever a leader looked last, it goes in along its home line (`Homeward`); or it is outside with a target `Past` the line; or it is exactly at the end of the line, with a target that is `Past` the
   line if it is outside.
3. **`called_or_ends`**, for item (1): if `l'` looks at a homecoming from outside, the start is over in time, or the state is `Called`:
   * *an old target of a follower*: some follower has a target off `H`; and all followers have one, or `l` is `Homeward`, or `l` is at `(b, H)`; and in the second case the old target is not `Lone`; or
   * *an old target of `l`*: all followers rest on `H`, and `l` is at `(b, H)` with another target; and if the followers have one colour, this target is inside or straight above.
4. **`lone_ends`**: one old target ends the start if both leaders are `Homeward` and it is `Lone`: at most `1/4` off `H`, of the follower next to a base, all other followers of one other colour.
5. **The residual** (`over_or_outCalled`, and `over_or_homeCalled` for case B with both leaders home): over in time, or `OutCalled`: `OutLess`, a last signal that lifts a follower at some `u ≥ t`, and after it either `Called` at `σ`, which is the first look
   of `l'` at a homecoming since `t` and comes before three epochs are over, or `Falsely`.  `OutCalled` is contained in `OutBack` (`OutCalled.outBack`).

## Why

* **A leader outside with a target `Past` the home line, and one follower that rests on `H`** (`gone_ends`): the leader stays on or below the line, and below it or more than `2/5` outside from its next look on.  So there is no homecoming any more, no
  view is good, and `SevenLastHomeAlone.blind_over` ends the start.
* **One colour**: every colour has two robots and the team two colours, so no follower has the colour of a leader (`absent_of`), and nobody is ever called to a signal.  All followers rest on `H` for ever (`Flat.on`), and no leader goes inside.
* **`Late` with one colour** (`Flat.drop_ends`): `l'` goes in along its home line while `l` goes down on its column.  If `l'` comes to its base column, both leaders are there with their targets, and `SevenLastAloneRest.over_of_quietRows` ends the start.  If
  not, it is outside for ever, `l` is below `H` after one epoch, so there is no homecoming, and `SevenLastHomeAlone.blind_over` ends it.
* **`Called`**: once `l'` has looked at the homecoming it is `Homeward`.  If `l` is too and all followers rest, the start is over (`SevenLastHomeOutLess.homing`); if `l` is outside with a target `Past` the line, `gone_ends` applies to `l`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Low* is `hB : Low`
(at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Eight* is `n8 : 8 ≤ n`.  *One colour* is `h1 : ¬ Hues` (no two followers have different colours).  *Flat* is `S : Flat`: all followers are on `H` with
their targets, and no leader is inside with its place or target.  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeCalled`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeCalled` for one of the two leaders; `lateEpochs` |
| **`over_or_outCalled`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutCalled`; `lateEpochs` |
| `less_or_called` | Duo, Eight, Bounds, Rooted, `hE`, Home, `h : OutLess` | PROVED: over in time, or `OutCalled`; `lessEpochs` |
| **`over_or_called`** | Duo, Eight, Bounds, Home, `out'` (the target of `l'` is outside at `t`), `hE` | PROVED: over in time, or `Called` or `Falsely` at some `σ`; `outEpochs` |
| `OutCalled.outBack`, `Falsely.late` | `h : OutCalled`; `h : Falsely` | PROVED: `OutBack`; `Late` |
| **`called_or_ends`** | Open (no `ht`), Eight, Low, Home (at a time `t`, any), `hH : HomeX` at `s`, `hl` (`l'` looks at `s`), `out` (it is outside), `hE` | PROVED: `Called` at `s`, as the run is open; `callEpochs` |
| **`drop_ends`** (item 2) | Open (no `ht`), Eight, One colour, Low, `hD : Drop` at `s`, `hE` | PROVED: contradiction, so over in time; `dropEpochs` |
| `lone_ends` | Open (no `ht`), Eight, Low, Home (at a time `t`, any), `hH : HomeX` at `s`, `L : Lone`, `hg` (the target of `g` is off `H`), `k`, `k'` (both leaders `Homeward`), `hE` | PROVED: contradiction; `loneEpochs` |
| `Flat.drop_ends` | Flat, Open (no `ht`), Eight, One colour, Low, `hP` (`l'` on its home line), `hZ` (`Homeward`), `p0`, `z0` (place and target of `l` on its base column), `p1`, `z1` (the place not above `H`, the target below), `hE` | PROVED: contradiction; `dropEpochs` |
| `Flat.out_ends` | Flat, Open (no `ht`), Eight, One colour, Low, `hz` (the target of `l'` is `Past`), `hE` | PROVED: contradiction; `1 + goneEpochs` |
| `gone_ends` | Open (no `ht`), Low, `hp : Edge`, `hz : Past` (place and target of `l'`), `hg`, `gH` (a follower on `H` with its target), `hE` | PROVED: contradiction; `goneEpochs` |
| `Flat.on`; `Flat.next`, `Flat.lead` | Flat, Open, Eight, One colour; for `Flat.on` also `s ≤ t` | PROVED: Flat at `t`; one event |
| **`kinds_home`** | Open, `hH : HomeX` | PROVED, one state of an open run |
| `came` | Open | PROVED, over time |
| `look_out` | Open, `hl` (`l'` looks), `hH`, `hS` (no homecoming, no good view), `hg`, `gH` (a follower on `H`), `h0`, `h1` (`l'` is not inside, and not above the home line) | PROVED, one look |
| `look_home` | Duo, `hl`, `hH : HomeX` | PROVED, one look |
| `absent_of` | Duo, One colour | PROVED: no follower has the colour of a leader |
| `Flat.gaps` | Flat, Duo, One colour | PROVED: one reading for all followers |
| `homes_of` | Duo, `z`, `z'` (both leaders on their base columns) | PROVED, one state |
| `Past.no_home` | Duo, `h : Past` (the place of `l'`), `hg`, `gH` (a follower on `H`) | PROVED, one state |
| `Past.edge`, `edge_of_line`, `past_mix`, `Flat.symm` | as stated | PROVED: numbers, or one state |
| `Past`, `Edge`, `Came`, `Homeward`, `Flat`, `Lone`, `Called`, `Falsely`, `OutCalled`, `HomeCalled`, `goneEpochs`, `dropEpochs`, `loneEpochs`, `callEpochs`, `outEpochs`, `lessEpochs`, `lateEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  The bounds of `lone_ends` come from `SevenLastHeld.begins_of_onRow` and `SevenLastStart.begins_ends`.

**Not covered here.**

* **`Falsely`: `Late` with two colours or more**, item (3): `Drop`, and then a `FalseStart`: `l'` begins a service while `l` still has its old target below.  Nothing is proved about it beyond the two colours.
* **`Called`, an old target of a follower**, always with `l'` outside at its look:
  * all followers have a target off `H`, whatever `l` does;
  * some follower rests on `H` and `l` is `Homeward`, but the old target is not `Lone`: two or more old targets, or one that is more than `1/4` off, or not next to a base, or the other followers have two colours or the colour of this one;
  * some follower rests on `H` and `l` is at `(b, H)`, with any target that `kinds_home` allows.
* **`Called`, an old target of `l`**: all followers rest and `l` is at `(b, H)` with a target off it: with two colours or more any target that `kinds_home` allows; with one colour a target inside or straight above.
* Whether `OutCalled` occurs at a first last step: neither a state nor a run with it is given, nor a proof that there is none.  That it is strictly smaller than `OutBack` is not proved, only that it is contained in it.  How the four cases of `OutLess`
  restrict it is not worked out.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeCalled` is stated for one only.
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

namespace SevenLastHomeOutBack

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base ne_zero)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Drop FalseStart third_one)
open SevenHaltSix (final_of_good final_look fit_look free_ex rim_base)

/-! ## 1. Past the home line -/

/-- **Outside, and below the home line** of the base `b` for the height `H`, or more than `2/5` outside and not above the end of this line. -/
def Past (b H : ℝ) (z : ℝ × ℝ) : Prop :=
  0 < offs b z.1 ∧ (z.2 < H + min (2 / 5) (offs b z.1) / 4 ∨ (2 / 5 < offs b z.1 ∧ z.2 ≤ H + 1 / 10))

/-- Outside, and on or below the home line. -/
def Edge (b H : ℝ) (z : ℝ × ℝ) : Prop := 0 < offs b z.1 ∧ z.2 ≤ H + min (2 / 5) (offs b z.1) / 4

theorem Past.edge {b H : ℝ} {z : ℝ × ℝ} (h : Past b H z) : Edge b H z := by
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := h
  · exact ⟨h1, h2.le⟩
  · exact ⟨h1, by rw [min_eq_left h2.le]; linarith⟩

theorem edge_of_line {b H : ℝ} {z : ℝ × ℝ} (h : SevenMixed.Line b H z) (h0 : 0 < offs b z.1) : Edge b H z :=
  ⟨h0, by rw [min_eq_right h.1.2]; exact h.2.le⟩

/-- The way from a place on or below the home line to a target `Past` it. -/
theorem past_mix {b H β : ℝ} {p q : ℝ × ℝ} (hb : b ≠ 0) (hp : Edge b H p) (hq : Past b H q) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Edge b H (partWay p q β) ∧ (Past b H p → Past b H (partWay p q β)) := by
  have hq' := hq.edge
  have e1 : offs b (partWay p q β).1 = offs b p.1 + β * (offs b q.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p q β).2 = p.2 + β * (q.2 - p.2) := rfl
  have c1 := sub_nonneg.2 b1
  have pos : 0 < offs b (partWay p q β).1 := by
    rw [e1]
    have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 hp.1) (neg_lt_zero.2 hq.1)
    linarith
  have k1 : min (2 / 5) (offs b p.1) + β * (min (2 / 5) (offs b q.1) - min (2 / 5) (offs b p.1)) ≤ min (2 / 5) (offs b (partWay p q β).1) := by
    refine le_min ?_ ?_
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 (min_le_left (2 / 5) (offs b q.1))), mul_nonneg c1 (sub_nonneg.2 (min_le_left (2 / 5) (offs b p.1)))]
    · rw [e1]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 (min_le_right (2 / 5) (offs b q.1))), mul_nonneg c1 (sub_nonneg.2 (min_le_right (2 / 5) (offs b p.1)))]
  refine ⟨⟨pos, ?_⟩, fun h => ?_⟩
  · rw [e2]
    nlinarith [mul_nonneg b0 (sub_nonneg.2 hq'.2), mul_nonneg c1 (sub_nonneg.2 hp.2)]
  rcases b0.eq_or_lt with rfl | b0'
  · rwa [SevenRowGroups.part_zero]
  rcases b1.eq_or_lt with rfl | b1'
  · have : partWay p q 1 = q := by unfold partWay; exact Prod.ext (by simp) (by simp)
    rwa [this]
  refine ⟨pos, ?_⟩
  have d1 := sub_pos.2 b1'
  rcases h.2 with h2 | ⟨h2, h3⟩ <;> rcases hq.2 with h4 | ⟨h4, h5⟩
  · left; rw [e2]; nlinarith [mul_pos b0' (sub_pos.2 h4), mul_pos d1 (sub_pos.2 h2)]
  · left; rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 hq'.2), mul_pos d1 (sub_pos.2 h2)]
  · left; rw [e2]; nlinarith [mul_pos b0' (sub_pos.2 h4), mul_nonneg c1 (sub_nonneg.2 hp.2)]
  · right
    refine ⟨?_, ?_⟩
    · rw [e1]; nlinarith [mul_pos b0' (sub_pos.2 h4), mul_pos d1 (sub_pos.2 h2)]
    · rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h5), mul_nonneg c1 (sub_nonneg.2 h3)]

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f : Fin w.1.n}
  {s t σ T N J τ : ℕ} {H B X : ℝ}

/-- `Past` the home line, with a follower on `H`, it is no homecoming. -/
theorem Past.no_home (D : Duo r α c e b b' l l') (h : Past b' H (plc r α c t l')) (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  have h1 := hH.1 g (D.inner t hg)
  obtain ⟨⟨h2, h3⟩, h4⟩ := hH.2.1 b' l' (D.lead' t)
  obtain rfl : H = H' := gH.symm.trans h1
  rcases h.2 with h5 | ⟨h5, -⟩
  · rw [min_eq_right h3] at h5; linarith
  · linarith

/-- **A bad look from a place on or below the home line**, at the base column or outside, with a follower on `H`: the target is `Past` the line; or it is the place; or, from the base column, it is on this column and not
higher. -/
theorem look_out (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (h0 : 0 ≤ offs b' (plc r α c t l').1) (h1 : (plc r α c t l').2 ≤ H + min (2 / 5) (offs b' (plc r α c t l').1) / 4) :
    Past b' H (tgt r α c (t + 1) l') ∨ (offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 ∧
      (0 < offs b' (plc r α c t l').1 → tgt r α c (t + 1) l' = plc r α c t l')) := by
  have D := O.duo
  obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e1, e2, -⟩ := O.bad_look ht hl hH hS
  have WH : W ≤ H := (hW g (D.inner t hg)).trans_eq gH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have same : offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 → (tgt r α c (t + 1) l').2 = (plc r α c t l').2 → tgt r α c (t + 1) l' = plc r α c t l' :=
    fun h2 h3 => Prod.ext (offs_inj D.b0' h2) h3
  unfold Past
  obtain ⟨o, ho⟩ : ∃ o, o = offs b' (plc r α c t l').1 := ⟨_, rfl⟩
  obtain ⟨o', ho'⟩ : ∃ o, o = offs b' (tgt r α c (t + 1) l').1 := ⟨_, rfl⟩
  rw [← ho] at h0 h1 hA e1 same ⊢
  rw [← ho'] at e1 same ⊢
  rcases b0.eq_or_lt with rfl | b0'
  · rw [zero_mul, add_zero] at e1 e2
    exact .inr ⟨e1, e2.le, fun _ => same e1 e2⟩
  rcases hA with ⟨k1, k2, k3, -⟩ | ⟨k1, -, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3, k4⟩
  · have e1' : o' = o := by rw [e1, k2]; ring
    have h2 : (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by rw [e2]; nlinarith
    rcases h2.lt_or_eq with h2 | h2
    · left; rw [e1']; exact ⟨by rw [k1]; norm_num, .inl (h2.trans_le h1)⟩
    · exact .inr ⟨e1', h2.le, fun _ => same e1' h2⟩
  · have e2' : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [e2, k3]; ring
    have lt : o < o' := by rw [e1, k2]; nlinarith
    left
    refine ⟨h0.trans_lt lt, ?_⟩
    rw [min_eq_right k1] at h1
    rcases k1.lt_or_eq with k | k
    · left; have := lt_min k lt; rw [e2']; linarith
    · right; exact ⟨k ▸ lt, by rw [e2']; linarith⟩
  · have e2' : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [e2, k3]; ring
    have pos : 0 < o' := by rw [e1, k2]; nlinarith [mul_nonneg (sub_nonneg.2 b1) h0]
    left
    refine ⟨pos, .inl ?_⟩
    have := (lt_min (by norm_num) pos : (0 : ℝ) < min (2 / 5) o')
    rw [e2']; linarith
  · have e1' : o' = o := by rw [e1, k3]; ring
    have h2 : (tgt r α c (t + 1) l').2 < (plc r α c t l').2 := by rw [e2, k4]; nlinarith
    rcases h0.eq_or_lt with h3 | h3
    · exact .inr ⟨e1', h2.le, fun h => absurd h3 h.ne⟩
    · left; rw [e1']; exact ⟨h3, .inl (h2.trans_le h1)⟩

/-- **A leader outside with its target `Past` the home line ends the start**, beside one follower that rests on `H`. -/
theorem gone_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hp : Edge b' H (plc r α c s l')) (hz : Past b' H (tgt r α c s l')) (hg : Fo r α c g)
    (gH : (plc r α c s g).2 = H ∧ (tgt r α c s g).2 = H) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → (Edge b' H (plc r α c τ l') ∧ Past b' H (tgt r α c τ l')) ∧ (plc r α c τ g).2 = H ∧ (tgt r α c τ g).2 = H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨hp, hz⟩, gH⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
        · rw [e1, e2]; exact ⟨(past_mix D.b0' i1 i2 b0 b1).1, i2⟩
        · rw [e0] at i2
          rw [e1]
          refine ⟨i1, ?_⟩
          rcases look_out O (by omega) hl (i2.no_home D hg i3) (SevenMixed.out_not_snd (D.lead' τ) i1.1 D.b0' l') hg i3 i1.1.le i1.2 with k | ⟨-, -, k⟩
          · exact k
          · rw [k i1.1]; exact i2
      · rcases D.one τ g with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
        · rw [e1, e2]
          exact ⟨by show (plc r α c τ g).2 + β * ((tgt r α c τ g).2 - (plc r α c τ g).2) = H; rw [i3, i4]; ring, i4⟩
        · rw [e1, SevenLastInsideOld.out_still O (by omega) (D.inner τ hg) hT (D.lead' τ) i1.1]; exact ⟨i3, i3⟩
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T → Past b' H (plc r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact hz
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, -⟩ := run τ (by omega) (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact (past_mix D.b0' i1 i2 b0 b1).2 (ih (by omega))
      · rw [e1]; exact ih (by omega)
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) O hB hN hJ hg (fun τ a1 a2 => (low τ a1 a2).no_home D hg (run τ (by omega) a2).2.1)
    (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (low τ a1 a2).1 D.b0' l') (fun τ a1 a2 => (run τ (by omega) a2).2) (epochs_earlier (by omega) hE)

/-! ## 2. The leaders at a homecoming -/

/-- **Where the leader `l'` comes from**: its place is on the way from `x`, the place of its last look or of the start, to its target; and this look was bad, or good, or at a homecoming. -/
def Came (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ x γ, (0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c t l' = partWay x (tgt r α c t l') γ) ∧
    ((min (2 / 5) (offs b' x.1) ≤ offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 ≤ x.2) ∨ (offs b' x.1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0) ∨
      ∃ H, SevenMixed.Line b' H x ∧ SevenMixed.Line b' H (tgt r α c t l') ∧ offs b' (tgt r α c t l').1 ≤ offs b' x.1)

/-- A look of a leader at a homecoming: it goes in along its home line. -/
theorem look_home (D : Duo r α c e b b' l l') (hl : r.Looks t l') (hH : HomeX (plc r α c t) H) :
    SevenMixed.Line b' H (tgt r α c (t + 1) l') ∧ offs b' (tgt r α c (t + 1) l').1 ≤ offs b' (plc r α c t l').1 := by
  obtain ⟨-, -, hT⟩ := D.look hl
  obtain ⟨H', hH', β, b0, b1, hz⟩ := SevenLastMono.home_look D.n5 (D.lead' t) hH hT
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells t)
  obtain rfl : H' = H := (hH'.1 g hg).symm.trans (hH.1 g hg)
  have hQ : SevenMixed.Line b' H' (plc r α c t l') := hH'.2.1 b' l' (D.lead' t)
  have k1 : offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (0 - offs b' (plc r α c t l').1) := by
    rw [hz]; show offs b' (_ + β * (b' - _)) = _; rw [offs_mix D.b0', offs_base D.b0']
  refine ⟨by rw [hz]; exact hQ.mix D.b0' (SevenMixed.Line.base b' H') b0 b1, ?_⟩
  rw [k1]; nlinarith [mul_nonneg b0 hQ.1.1]

/-- `Came` holds in every open run. -/
theorem came (O : Opn r α c e b b' l l' T) : ∀ t ≤ T, Came r α c b' l' t := by
  have D := O.duo
  intro t
  induction t with
  | zero =>
    intro _
    rw [Came, O.idle]
    exact ⟨plc r α c 0 l', 0, ⟨le_rfl, zero_le_one, (SevenRowGroups.part_zero ..).symm⟩, .inl ⟨min_le_right _ _, le_rfl⟩⟩
  | succ t ih =>
    intro h
    obtain ⟨x, γ, ⟨g0, g1, h1⟩, h2⟩ := ih (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · refine ⟨x, γ + β * (1 - γ), ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 g1)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 g1)], ?_⟩, by rw [e2]; exact h2⟩
      rw [e1, e2, h1]
      unfold partWay
      exact Prod.ext (by simp only; ring) (by simp only; ring)
    refine ⟨plc r α c t l', 0, ⟨le_rfl, zero_le_one, by rw [SevenRowGroups.part_zero, e1]⟩, ?_⟩
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · obtain ⟨H, hH⟩ := hH
      exact .inr (.inr ⟨H, hH.2.1 b' l' (D.lead' t), look_home D hl hH⟩)
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · right; left
      obtain ⟨Q, σ, β, z, k1, k2, k3, k4, k5, k6, -⟩ := hT
      rcases SevenSeen.good_look D.n5 (D.cells t) (D.lead' t) ⟨Q, σ, β, z, k1, k2, k3, k4, k5, k6⟩ (.inr (.inr hS)) with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨a1, a2⟩
      · exact absurd ⟨H, h⟩ hH
      · exact absurd h (O.no_wait (by omega))
      · exact ⟨not_lt.1 fun h => a1 _ _ (D.lead' t) (SevenStretch.outside_of_offs D.b0' h), not_lt.1 fun h => a2 (SevenStretch.outside_of_offs D.b0' h)⟩
    · exact .inl (D.bad_mono hl ⟨hH, hS⟩)

/-- The target is on the home line for `H`, and not farther out than the place. -/
def Homeward (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  SevenMixed.Line b' H (tgt r α c t l') ∧ offs b' (tgt r α c t l').1 ≤ offs b' (plc r α c t l').1

/-- **The three kinds of a leader at any homecoming of an open run**, whenever it looked last: it goes in along its home line, or rests on it; or it is outside and its target is `Past` this line; or it is exactly at the end
`(b', H)` of the line, and its target is `Past` the line if it is outside. -/
theorem kinds_home (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : HomeX (plc r α c t) H) :
    Homeward r α c b' l' H t ∨ (0 < offs b' (plc r α c t l').1 ∧ Past b' H (tgt r α c t l')) ∨
      (plc r α c t l' = (b', H) ∧ (0 < offs b' (tgt r α c t l').1 → Past b' H (tgt r α c t l'))) := by
  have D := O.duo
  obtain ⟨x, γ, ⟨g0, g1, h1⟩, h2⟩ := came O t ht
  have hP : SevenMixed.Line b' H (plc r α c t l') := hH.2.1 b' l' (D.lead' t)
  have o1 : offs b' (plc r α c t l').1 = offs b' x.1 + γ * (offs b' (tgt r α c t l').1 - offs b' x.1) := by
    conv_lhs => rw [h1]
    exact offs_mix D.b0' _ _ _
  have o2 : (plc r α c t l').2 = x.2 + γ * ((tgt r α c t l').2 - x.2) := congrArg Prod.snd h1
  have c1 := sub_nonneg.2 g1
  have atb : offs b' (plc r α c t l').1 = 0 → plc r α c t l' = (b', H) := fun h => Prod.ext (offs_inj D.b0' (h.trans (offs_base D.b0').symm)) (by rw [hP.2, h]; ring)
  rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨H', h2, h3, h4⟩
  · -- a bad look
    have low : (tgt r α c t l').2 ≤ (plc r α c t l').2 := by rw [o2]; nlinarith [mul_nonneg c1 (sub_nonneg.2 h3)]
    have far : offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1 := by
      by_contra h
      have h := not_le.1 h
      have h5 := hP.1.2
      have h6 : offs b' x.1 ≤ offs b' (tgt r α c t l').1 := by
        rcases min_le_iff.1 h2 with k | k
        · linarith
        · exact k
      nlinarith [mul_nonneg c1 (sub_nonneg.2 h6)]
    have key : 0 < offs b' (tgt r α c t l').1 → Past b' H (tgt r α c t l') ∨ tgt r α c t l' = plc r α c t l' := fun h0 => by
      have h5 := le_min hP.1.2 far
      have h6 := hP.2
      rcases low.lt_or_eq with k | k
      · exact .inl ⟨h0, .inl (by linarith)⟩
      rcases far.lt_or_eq with k' | k'
      swap
      · exact .inr (Prod.ext (offs_inj D.b0' k'.symm) k)
      left
      rcases hP.1.2.lt_or_eq with k2 | k2
      · have := lt_min k2 k'
        exact ⟨h0, .inl (by linarith)⟩
      · exact ⟨h0, .inr ⟨k2 ▸ k', by rw [k, h6, k2]; norm_num⟩⟩
    have stay : tgt r α c t l' = plc r α c t l' → Homeward r α c b' l' H t := fun h => by unfold Homeward; rw [h]; exact ⟨hP, le_rfl⟩
    rcases hP.1.1.eq_or_lt with z | z
    · by_cases h0 : tgt r α c t l' = plc r α c t l'
      · exact .inl (stay h0)
      · exact .inr (.inr ⟨atb z.symm, fun h => (key h).resolve_right h0⟩)
    · rcases key (z.trans_le far) with k | k
      · exact .inr (.inl ⟨z, k⟩)
      · exact .inl (stay k)
  · have : offs b' (plc r α c t l').1 ≤ 0 := by rw [o1]; nlinarith [mul_nonneg g0 (neg_nonneg.2 h3), mul_nonneg c1 (neg_nonneg.2 h2)]
    exact .inr (.inr ⟨atb (le_antisymm this hP.1.1), fun h => absurd h (not_lt.2 h3)⟩)
  · have hQ : SevenMixed.Line b' H' (plc r α c t l') := by rw [h1]; exact h2.mix D.b0' h3 g0 g1
    obtain rfl : H' = H := by have := hQ.2; have := hP.2; linarith
    exact .inl ⟨h3, by rw [o1]; nlinarith [mul_nonneg c1 (sub_nonneg.2 h4)]⟩

/-! ## 3. All followers of one colour -/

/-- All followers rest on `H`, and no leader is inside, place and target. -/
structure Flat (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H
  side : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  side' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1

theorem Flat.symm (S : Flat r α c b b' l l' H t) : Flat r α c b' b l' l H t := ⟨S.foll, S.side', S.side⟩

/-- If all followers have one colour, no follower has the colour of a leader: every colour has two robots, and the team has two colours. -/
theorem absent_of (D : Duo r α c e b b' l l') (h1 : ¬ Hues r α c) : SevenLastAlone.Absent r α c l l' := by
  intro f hf p hp hc
  have one : ∀ j, Fo r α c j → w.1.col j = w.1.col f := fun j hj => by
    by_contra h
    exact h1 ⟨j, f, hj, hf, h⟩
  have two : ∀ q, q = l ∨ q = l' → q ≠ p → w.1.col q = w.1.col f := fun q hq hqp => by
    obtain ⟨j, j1, j2⟩ := w.2.2.2 q
    rw [← j2]
    rcases SevenLastLeft.foll_or_lead D 0 j with h | h
    · exact one j h
    · have : j = p := by
        rcases hq with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases h with rfl | rfl <;> first
          | rfl
          | exact absurd rfl j1
          | exact absurd rfl hqp
      rw [this, hc]
  have all : ∀ i, w.1.col i = w.1.col f := fun i => by
    rcases SevenLastLeft.foll_or_lead D 0 i with h | h
    · exact one i h
    · by_cases hip : i = p
      · rw [hip, hc]
      · exact two i h hip
  obtain ⟨i, j, hij⟩ := D.two
  exact hij ((all i).trans (all j).symm)

/-- With one colour all followers are on their rows under one reading. -/
theorem Flat.gaps (_ : Flat r α c b b' l l' H t) (D : Duo r α c e b b' l l') (h1 : ¬ Hues r α c) : ∃ X, ∀ τ, (∀ j, Fo r α c j → (plc r α c τ j).2 = H) →
    ∀ j, Inner w.1.n (plc r α c τ j).1 → gap w.1.col (plc r α c τ) X j = 0 := by
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  refine ⟨H + (rk (palette w.1.col) (w.1.col g) + 1 / 2), fun τ h j hj => ?_⟩
  have hj0 : Fo r α c j := D.inner 0 hj
  have hc : w.1.col j = w.1.col g := by
    by_contra h2
    exact h1 ⟨j, g, hj0, hg, h2⟩
  unfold gap rowOf row
  rw [h j hj0, hc]; ring

/-- Both leaders on their base columns. -/
theorem homes_of (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 = 0) (z' : offs b' (plc r α c t l').1 = 0) : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact offs_inj D.b0 (z.trans (offs_base D.b0).symm)
  · exact offs_inj D.b0' (z'.trans (offs_base D.b0').symm)

/-- One event for the leader `l'`. -/
theorem Flat.lead (S : Flat r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (h1 : ¬ Hues r α c) :
    0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  obtain ⟨o1, o2⟩ := S.side'
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · rw [e1, e2]
    refine ⟨?_, o2⟩
    show 0 ≤ offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']
    nlinarith [mul_nonneg b0 o2, mul_nonneg (sub_nonneg.2 b1) o1]
  rw [e1]
  refine ⟨o1, ?_⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', hH⟩ := hH
    exact (look_home D hl hH).1.1.1
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · have z : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 l' hS) S.side.1
    have z' : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) o1
    have home := homes_of D z z'
    have tm := SevenLastMono.team_in D z.le z'.le
    obtain ⟨X, hX⟩ := S.gaps D h1
    have g0 := hX t fun j hj => (S.foll j hj).1
    obtain ⟨a, ha, X', hI⟩ := final_of_good (Ξ := X) tm home (fun f hf => by rw [g0 f (SevenLooseHalt.inner_of tm hf)]; norm_num) (D.lead' t) hS
    have h3 := (final_look tm D.even (D.lead' t) home hT (O.no_wait ht) ha hI (SevenLooseInner.row_ex tm (D.cells t) (by omega) D.even (D.lead' t) hI)).1
    rw [h3, offs_base D.b0']
  · exact (le_min (by norm_num) o1).trans (D.bad_mono hl ⟨hH, hS⟩).1

/-- **`Flat` lasts, with one colour**: nobody is called. -/
theorem Flat.next (S : Flat r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (h1 : ¬ Hues r α c) : Flat r α c b b' l l' H (t + 1) := by
  have D := O.duo
  refine ⟨fun j hj => ?_, S.symm.lead O.symm n8 ht h1, S.lead O n8 ht h1⟩
  obtain ⟨i1, i2⟩ := S.foll j hj
  rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · rw [e1, e2]
    exact ⟨by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [i1, i2]; ring, i2⟩
  rw [e1]
  refine ⟨i1, ?_⟩
  have hj' := D.inner t hj
  rcases S.side.1.eq_or_lt with z | z
  swap
  · rw [SevenLastInsideOld.out_still O ht hj' hT (D.lead t) z]; exact i1
  rcases S.side'.1.eq_or_lt with z' | z'
  swap
  · rw [SevenLastInsideOld.out_still O ht hj' hT (D.lead' t) z']; exact i1
  have home := homes_of D z.symm z'.symm
  have tm := SevenLastMono.team_in D z.ge z'.ge
  have ab := absent_of D h1
  obtain ⟨X, hX⟩ := S.gaps D h1
  have g0 := hX t fun j hj => (S.foll j hj).1
  have none : ∀ k, Foll w.1.n (plc r α c t k).1 → ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p k := fun k hk β p hp hq =>
    ab k (D.inner 0 (SevenLooseHalt.inner_of tm hk)) p ((D.third hp).imp And.right And.right) hq.2.1
  obtain ⟨k, k1, k2, k3⟩ := free_ex tm (by omega) D.even j
  have k4 := (fit_look tm D.even hj'.foll hT home (by rw [g0 j hj']; exact .zero) ⟨k, k1, k2, g0 k (SevenLooseHalt.inner_of tm k2), k3⟩).free (none j hj'.foll)
  have k5 := g0 j hj'
  unfold gap at k5
  linarith

theorem Flat.on (S : Flat r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) : ∀ t, s ≤ t → t ≤ T → Flat r α c b b' l l' H t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => (ih (by omega)).next O n8 (by omega) h1

/-- The epochs of `gone_ends`. -/
def goneEpochs (J N : ℕ) : ℕ := 1 + (J + (N + 2 + 1) + 1)

/-- **One colour, a leader with its target `Past` the home line**, its place anywhere: over in time. -/
theorem Flat.out_ends (S : Flat r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hz : Past b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  exact gone_ends (s := v) O hB hN hJ (by rw [v3]; exact hz.edge) (by rw [v4]; exact hz) hg ((S.on O n8 h1 v v1 (by omega)).foll g hg) (epochs_earlier (by omega) hE)

/-- The epochs of `Flat.drop_ends`. -/
def dropEpochs (J N : ℕ) : ℕ := goneEpochs J N + (1 + goneEpochs J N + (1 + SevenLastAlone.absentEpochs J N))

/-- **One colour, a leader that goes down on its base column while the other one is called home**: over in time.  If `l'` gets to its base column, both leaders are on their base columns with their targets, and
`SevenLastAloneRest.over_of_quietRows` ends the start; if not, `l'` is outside for ever and there is no homecoming once `l` has left `H`. -/
theorem Flat.drop_ends (S : Flat r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hP : SevenMixed.Line b' H (plc r α c s l')) (hZ : Homeward r α c b' l' H s) (p0 : offs b (plc r α c s l).1 = 0) (z0 : offs b (tgt r α c s l).1 = 0)
    (p1 : (plc r α c s l).2 ≤ H) (z1 : (tgt r α c s l).2 < H) (hE : r.EpochsBetween (dropEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (goneEpochs J N) hE
  have T1T := epochs_le hE₂
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have F := S.on O n8 h1
  -- up to `T₁` the leader `l'` is outside
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → (∀ v, s ≤ v → v < τ → 0 < offs b' (plc r α c v l').1) →
      (SevenMixed.Line b' H (plc r α c τ l') ∧ Homeward r α c b' l' H τ) ∧ (offs b (plc r α c τ l).1 = 0 ∧ offs b (tgt r α c τ l).1 = 0) ∧ (plc r α c τ l).2 ≤ H ∧ (tgt r α c τ l).2 < H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ _ => ⟨⟨hP, hZ⟩, ⟨p0, z0⟩, p1, z1⟩
    | succ τ hτ ih =>
      intro h hout
      obtain ⟨⟨i1, i2, i3⟩, ⟨i4, i5⟩, i6, i7⟩ := ih (by omega) fun v a1 a2 => hout v a1 (by omega)
      have o := hout τ hτ (by omega)
      have Fτ := F τ hτ (by omega)
      have E' := epochs_earlier (by omega : τ + 1 ≤ T₁) hE₂
      refine ⟨?_, ?_⟩
      · rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
        · unfold Homeward
          rw [e1, e2]
          refine ⟨i1.mix D.b0' i2 b0 b1, i2, ?_⟩
          show _ ≤ offs b' (_ + β * (_ - _))
          rw [offs_mix D.b0']; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i3)]
        · unfold Homeward
          rw [e1]
          refine ⟨i1, ?_⟩
          by_cases hH : ∃ H, HomeX (plc r α c τ) H
          · obtain ⟨H', hH⟩ := hH
            obtain rfl : H' = H := (hH.1 g (D.inner τ hg)).symm.trans (Fτ.foll g hg).1
            exact look_home D hl hH
          rcases look_out O (by omega) hl hH (SevenMixed.out_not_snd (D.lead' τ) o D.b0' l') hg (Fτ.foll g hg).1 o.le (edge_of_line i1 o).2 with k | ⟨-, -, k⟩
          · exact ((F (τ + 1) (by omega) (by omega)).out_ends O n8 h1 hB hN hJ k (epochs_fewer E' (by omega))).elim
          · rw [k o]; exact ⟨i1, le_rfl⟩
      · rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
        · rw [e1, e2]
          refine ⟨⟨?_, i5⟩, ?_, i7⟩
          · show offs b (_ + β * (_ - _)) = 0
            rw [offs_mix D.b0, i4, i5]; ring
          · show (plc r α c τ l).2 + β * ((tgt r α c τ l).2 - (plc r α c τ l).2) ≤ H
            nlinarith [mul_nonneg b0 (sub_nonneg.2 i7.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i6)]
        · rw [e0] at i7
          have hH : ¬ ∃ H, HomeX (plc r α c τ) H := by
            rintro ⟨H', hH⟩
            obtain rfl : H' = H := (hH.1 g (D.inner τ hg)).symm.trans (Fτ.foll g hg).1
            have := (hH.2.1 b l (D.lead τ)).2
            rw [i4] at this; linarith
          rw [e1]
          rcases look_out O.symm (by omega) hl hH (SevenMixed.out_not_snd (D.lead' τ) o D.b0' l) hg (Fτ.foll g hg).1 i4.ge (by rw [i4]; norm_num; exact i6) with k | ⟨k1, k2, -⟩
          · exact ((F (τ + 1) (by omega) (by omega)).symm.out_ends O.symm n8 h1 hB.symm hN hJ k (epochs_fewer E' (by omega))).elim
          · exact ⟨⟨i4, k1.trans i4⟩, i6, k2.trans_lt i7⟩
  by_cases hx : ∃ τ, s ≤ τ ∧ τ ≤ T₁ ∧ ¬ 0 < offs b' (plc r α c τ l').1
  · -- `l'` gets home
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.find hx := ⟨_, rfl⟩
    obtain ⟨s1, s2, s3⟩ : s ≤ τ ∧ τ ≤ T₁ ∧ ¬ 0 < offs b' (plc r α c τ l').1 := hτ ▸ Nat.find_spec hx
    obtain ⟨⟨i1, i2, i3⟩, ⟨i4, i5⟩, -, -⟩ := run τ s1 s2 fun v a1 a2 => by
      by_contra h
      exact Nat.find_min hx (hτ ▸ a2) ⟨a1, by omega, h⟩
    have Fτ := F τ s1 (by omega)
    have o1 : offs b' (plc r α c τ l').1 = 0 := le_antisymm (not_lt.1 s3) i1.1.1
    have o2 : offs b' (tgt r α c τ l').1 = 0 := le_antisymm (i3.trans o1.le) i2.1.1
    obtain ⟨X, hX⟩ := Fτ.gaps D h1
    have g0 := hX τ fun j hj => (Fτ.foll j hj).1
    have at0 : ∀ {β u : ℝ}, β ≠ 0 → offs β u = 0 → u = β := fun hβ h => offs_inj hβ (h.trans (offs_base hβ).symm)
    have Q : SevenLastAlone.Quiet r α c b b' l l' X τ := by
      refine ⟨fun f hf => ⟨?_, g0 f hf⟩, ⟨fun f hf => ?_, .inl ⟨i4.le, fun h => absurd h (not_lt.2 i5.le)⟩, .inl ⟨o1.le, fun h => absurd h (not_lt.2 o2.le)⟩⟩,
        rim_base D.b0 (at0 D.b0 i4) (at0 D.b0 i5), rim_base D.b0' (at0 D.b0' o1) (at0 D.b0' o2)⟩
      · obtain ⟨k1, k2⟩ := Fτ.foll f (D.inner 0 hf)
        have hc' : Settle.Cells (tgt r α c τ) e := fun j => ((D.stay τ).2 j).2
        refine Prod.ext ?_ (k2.trans k1.symm)
        rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells τ) hc' hf), Settle.inner_at D.n5 (D.cells τ) hf]
      · obtain ⟨k1, k2⟩ := Fτ.foll f (D.inner 0 hf)
        exact (k2.trans k1.symm).le
    obtain ⟨u, hu, h⟩ := SevenLastAloneRest.over_of_quietRows D (by omega) O.frame hB hN (by linarith) (absent_of D h1) Q (epochs_earlier s2 (epochs_fewer hE₂ (by omega)))
    exact O.opn u hu h
  · -- `l'` is outside up to `T₁`
    push Not at hx
    have run' := fun τ (a1 : s ≤ τ) (a2 : τ ≤ T₁) => run τ a1 a2 fun v a3 a4 => hx v a3 (by omega)
    obtain ⟨u, ⟨u', E, hu⟩, hE₁⟩ := epochs_add 1 hE₁
    have hu : u' ≤ u := hu
    have uT := epochs_le hE₁
    obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l
    have low : ∀ τ, v ≤ τ → τ ≤ T₁ → (plc r α c τ l).2 < H := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro _; rw [v3]; exact z1
      | succ τ hτ ih =>
        intro h
        have i := ih (by omega)
        have i' := (run' τ (by omega) (by omega)).2.2.2
        rcases D.one τ l with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1]
          have := SevenLastBadInside.mix_lt b0 b1 i i'
          exact this
        · rw [e1]; exact i
    exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) (T := T₁) ⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩ hB hN hJ hg
      (fun τ a1 a2 ⟨H', hH⟩ => by
        obtain rfl : H' = H := (hH.1 g (D.inner τ hg)).symm.trans ((F τ (by omega) (by omega)).foll g hg).1
        have h3 := hH.2.1 b l (D.lead τ)
        linarith [low τ a1 a2, h3.1.1, h3.2])
      (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (hx τ (by omega) a2) D.b0' l') (fun τ a1 a2 => (F τ (by omega) (by omega)).foll g hg) (epochs_earlier (by omega) hE₁)

/-- **Item (2): `Late` with one colour is over in time.** -/
theorem drop_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hD : Drop r α c b l H s) (hE : r.EpochsBetween (dropEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨hH, rest, hl, h2, h3⟩ := hD
  have hs := epochs_le hE
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have hf : ∀ j, Fo r α c j → (plc r α c s j).2 = H ∧ (tgt r α c s j).2 = H := fun j hj => ⟨hH.1 j (D.inner s hj), rest j (D.inner s hj)⟩
  have hP := hH.2.1 b' l' (D.lead' s)
  rcases kinds_home O hs hH with k | ⟨k1, k2⟩ | ⟨k, -⟩
  · have z : offs b (tgt r α c s l).1 = 0 := by rw [h2]; exact offs_base D.b0
    have p : offs b (plc r α c s l).1 = 0 := by rw [hl]; exact offs_base D.b0
    exact Flat.drop_ends ⟨hf, ⟨p.ge, z.ge⟩, hP.1.1, k.1.1.1⟩ O n8 h1 hB hN hJ hP k p z (by rw [hl]) h3 hE
  · exact gone_ends O hB hN hJ (edge_of_line hP k1) k2 hg (hf g hg) (epochs_fewer hE (by unfold dropEpochs goneEpochs; omega))
  · obtain ⟨β, p, hp, hne⟩ := hH.2.2
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (by rw [hl])
    · exact hne (by rw [k])

/-! ## 4. One old target -/

/-- **One old target at a homecoming**: only the follower `g` has a target off `H`, at most `1/4` away; it is the closest follower to a base; the other followers have one colour, which is not that of `g`. -/
def Lone (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (g : Fin w.1.n) : Prop :=
  Fo r α c g ∧ (∀ i, i ≠ g → Fo r α c i → (tgt r α c t i).2 = H) ∧ |(tgt r α c t g).2 - H| ≤ 1 / 4 ∧ SevenLastHeld.NextToBase (plc r α c 0) g ∧
    ∃ a, a ≠ w.1.col g ∧ ∀ i, i ≠ g → Fo r α c i → w.1.col i = a

/-- The epochs of `lone_ends`. -/
@[irreducible] def loneEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := 3 + SevenLastMono.sunkEpochs J N S + SevenLastStart.startEpochs n κ ρ B J N S

/-- **One old target and both leaders on their way home: over in time**, from `SevenLastHeld.begins_of_onRow` and `SevenLastStart.begins_ends`. -/
theorem lone_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hH : HomeX (plc r α c s) H)
    (L : Lone r α c H s g) (hg : (tgt r α c s g).2 ≠ H) (k : Homeward r α c b l H s) (k' : Homeward r α c b' l' H s)
    (hE : r.EpochsBetween (loneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  unfold loneEpochs at hE
  obtain ⟨hg0, rest, near, close, a, ne, one⟩ := L
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have col : ∀ {i}, Fo r α c i → (plc r α c t i).1 = (plc r α c 0 i).1 := fun hi => D.column t hi
  have hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p := by
    intro p hp
    obtain ⟨j, j1, j2⟩ := w.2.2.2 p
    rcases SevenLastLeft.foll_or_lead D 0 j with hj | hj
    · exact ⟨j, hj, j2⟩
    obtain ⟨q, q1, q2⟩ := w.2.2.2 g
    have hq : q = l ∨ q = l' := (SevenLastLeft.foll_or_lead D 0 q).resolve_left fun h => ne ((one q q1 h).symm.trans q2)
    refine ⟨g, hg0, q2.symm.trans ?_⟩
    have : q = p ∨ q = j := by
      rcases hp with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hq with rfl | rfl <;> first
        | exact .inl rfl
        | exact .inr rfl
        | exact absurd rfl j1
    rcases this with rfl | rfl
    · rfl
    · exact j2
  obtain ⟨i, hi, ig, -⟩ := third_one D n8 g g g
  have K : SevenLastHeld.Base8 r α c e b b' l l' g a B N J (plc r α c t) T :=
    ⟨O, n8, hB, hN, by linarith, hP, tm, D.cells t, hg0, one i ig hi ▸ mem_palette w.1.col i, ne, one⟩
  have S : SevenLastHeld.OnRow r α c b b' l l' g H s := by
    refine ⟨fun i ig hi => ?_, by rw [hH.1 g (D.inner s hg0), sub_self, abs_zero]; norm_num, near, hH.2.1 b l (D.lead s), k.1, k.2, hH.2.1 b' l' (D.lead' s), k'.1, k'.2⟩
    have h1 := hH.1 i hi
    have hc' : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
    refine ⟨h1, Prod.ext ?_ ((rest i ig (D.inner 0 hi)).trans h1.symm)⟩
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells s) hc' hi), Settle.inner_at D.n5 (D.cells s) hi]
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1T := epochs_le hE₂
  have O₁ : Opn r α c e b b' l l' T₁ := ⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩
  have K₁ : SevenLastHeld.Base8 r α c e b b' l l' g a B N J (plc r α c t) T₁ := ⟨O₁, n8, hB, hN, by linarith, hP, tm, D.cells t, hg0, K.mem, ne, one⟩
  obtain ⟨τ, -, h2, h3, -⟩ := SevenLastHeld.begins_of_onRow K₁ S hg hE₁
  refine SevenLastStart.begins_ends K ?_ h3 (epochs_earlier h2 hE₂)
  obtain ⟨β, hβ, hc⟩ := close
  exact ⟨β, hβ, fun k kg hk => by rw [col hg0, col (D.inner 0 hk)]; exact hc k kg (D.inner 0 hk)⟩

/-! ## 5. The first look of `l'` at a homecoming -/

/-- **`l'` is called home at `t`, and something is left**, a condition on the state at `t` only: it is a homecoming on `H`, `l'` is strictly outside and looks, and

* `old`: some follower has an old target off `H`; and unless all followers have one, `l` goes in along its home line, or is exactly at `(b, H)`; and if `l` goes in along its home line, the old target is not `Lone`; or
* `lead`: all followers rest on `H`, `l` is exactly at `(b, H)` with another target; and if all followers have one colour, this target is inside, or straight above. -/
structure Called (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  home : HomeX (plc r α c t) H
  look : r.Looks t l'
  out : 0 < offs b' (plc r α c t l').1
  why : ((∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ H) ∧ ((∀ f, Fo r α c f → (tgt r α c t f).2 ≠ H) ∨ (Homeward r α c b l H t ∧ ∀ g, ¬ Lone r α c H t g) ∨ plc r α c t l = (b, H))) ∨
    ((∀ f, Fo r α c f → (tgt r α c t f).2 = H) ∧ plc r α c t l = (b, H) ∧ tgt r α c t l ≠ (b, H) ∧
      (Hues r α c ∨ offs b (tgt r α c t l).1 < 0 ∨ ((tgt r α c t l).1 = b ∧ H < (tgt r α c t l).2)))

/-- The epochs of `called_or_ends`. -/
@[irreducible] def callEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := 1 + (dropEpochs J N + loneEpochs n κ ρ B J N S)

/-- **`l'` looks at a homecoming from outside: over in time, or `Called`.** -/
theorem called_or_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hH : HomeX (plc r α c s) H) (hl : r.Looks s l')
    (out : 0 < offs b' (plc r α c s l').1) (hE : r.EpochsBetween (callEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    Called r α c b b' l l' H s := by
  have D := O.duo
  unfold callEpochs at hE
  obtain ⟨S, hS⟩ : ∃ S, S = loneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) := ⟨_, rfl⟩
  rw [← hS] at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hsu : s < u' := by obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E l; omega
  have uT := epochs_le hE
  have hE := epochs_earlier (by omega : s + 1 ≤ u) hE
  have hE₀ := epochs_earlier (Nat.le_succ s) hE
  obtain ⟨e0', e1, -⟩ := D.look hl
  have hP := hH.2.1 b l (D.lead s)
  have hH' : HomeX (plc r α c (s + 1)) H := by rw [e1]; exact hH
  -- nobody else gets a new target off `H` in this event
  have ft : ∀ f, Fo r α c f → (tgt r α c (s + 1) f).2 = (tgt r α c s f).2 := fun f hf => by
    rcases D.one s f with ⟨β, -, -, -, e2⟩ | ⟨-, e2, -, hT⟩
    · rw [e2]
    · rw [e2, SevenLastInsideOld.out_still O (by omega) (D.inner s hf) hT (D.lead' s) out]
  have k' : Homeward r α c b' l' H (s + 1) := by unfold Homeward; rw [e1]; exact look_home D hl hH
  have lk : Homeward r α c b l H s → Homeward r α c b l H (s + 1) := fun h => by
    rcases D.one s l with ⟨β, -, -, -, e2⟩ | ⟨h2, -, -, -⟩
    · unfold Homeward; rw [e2, e1]; exact h
    · unfold Homeward; rw [e1]; exact look_home D.symm h2 hH
  have place : ∀ f, Fo r α c f → (plc r α c s f).2 = H := fun f hf => hH.1 f (D.inner s hf)
  refine ⟨hH, hl, out, ?_⟩
  have kl := kinds_home O.symm (by omega) hH
  by_cases old : ∃ f, Fo r α c f ∧ (tgt r α c s f).2 ≠ H
  · refine .inl ⟨old, ?_⟩
    by_cases all : ∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H
    · exact .inl all
    push Not at all
    obtain ⟨g, hg, gH⟩ := all
    right
    rcases kl with k | ⟨k1, k2⟩ | ⟨k, -⟩
    · refine .inl ⟨k, fun g ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
      obtain ⟨f, hf, hne⟩ := old
      obtain rfl : f = g := by
        by_contra h
        exact hne (h2 f h hf)
      exact lone_ends (g := f) O n8 hB hN hJ home home' hH' ⟨h1, fun i hi hi' => (ft i hi').trans (h2 i hi hi'), by rw [ft f hf]; exact h3, h4, h5⟩ (by rw [ft f hf]; exact hne) (lk k) k'
        (hS ▸ epochs_fewer hE (Nat.le_add_left S _))
    · exact (gone_ends O.symm hB.symm hN hJ (edge_of_line hP k1) k2 hg ⟨place g hg, gH⟩ (epochs_fewer hE₀ (by unfold dropEpochs goneEpochs; omega))).elim
    · exact .inr k
  right
  push Not at old
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have over_in : Homeward r α c b l H s → False := fun k =>
    O.opn (s + 1) (by omega) (SevenLastHomeOutLess.homing D hH' (fun f hf => (ft f (D.inner 0 hf)).trans (old f (D.inner 0 hf))) (lk k) k')
  rcases kl with k | ⟨k1, k2⟩ | ⟨k, k2⟩
  · exact (over_in k).elim
  · exact (gone_ends O.symm hB.symm hN hJ (edge_of_line hP k1) k2 hg ⟨place g hg, old g hg⟩ (epochs_fewer hE₀ (by unfold dropEpochs goneEpochs; omega))).elim
  have ne : tgt r α c s l ≠ (b, H) := fun h => over_in (by
    unfold Homeward; rw [h, k]; exact ⟨SevenMixed.Line.base b H, le_rfl⟩)
  refine ⟨old, k, ne, ?_⟩
  by_cases hu : Hues r α c
  · exact .inl hu
  right
  rcases lt_trichotomy (offs b (tgt r α c s l).1) 0 with z | z | z
  · exact .inl z
  · right
    have hb : (tgt r α c s l).1 = b := offs_inj D.b0 (z.trans (offs_base D.b0).symm)
    refine ⟨hb, ?_⟩
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · exact drop_ends O n8 hu hB hN hJ ⟨hH, fun f hf => old f (D.inner 0 hf), k, hb, h⟩ (epochs_fewer hE₀ (by omega))
    · exact ne (Prod.ext hb h)
  · exfalso
    have F : Flat r α c b b' l l' H (s + 1) := by
      refine ⟨fun f hf => ⟨by rw [e1]; exact place f hf, (ft f hf).trans (old f hf)⟩, ?_, by rw [e1]; exact ⟨out.le, by have := k'.1.1.1; exact this⟩⟩
      rw [e1]
      refine ⟨hP.1.1, ?_⟩
      rcases D.one s l with ⟨β, -, -, -, e2⟩ | ⟨h2, -, -, -⟩
      · rw [e2]; exact z.le
      · exact (look_home D.symm h2 hH).1.1.1
    rcases D.one s l with ⟨β, -, -, -, e2⟩ | ⟨-, e2, -, -⟩
    · exact F.symm.out_ends O.symm n8 hu hB.symm hN hJ (by rw [e2]; exact k2 z) (epochs_fewer hE (by unfold dropEpochs; omega))
    · rw [e2, k] at z
      simp only [offs_base D.b0, lt_self_iff_false] at z

/-! ## 6. The residual -/

/-- **`l'` begins a service while `l` still has its old target below**: `Late` with two colours or more. -/
def Falsely (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (σ T : ℕ) : Prop :=
  ∃ H, Drop r α c b l H σ ∧ Hues r α c ∧ ∃ τ, σ ≤ τ ∧ τ ≤ T ∧ FalseStart r α c b b' l l' H τ

/-- The epochs of `over_or_called`. -/
@[irreducible] def outEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutLess.awayEpochs J N + callEpochs n κ ρ B J N S

/-- **The target of `l'` outside, both leaders home: over in time**, or `Called` at the first look of `l'` at a homecoming, or `Falsely`. -/
theorem over_or_called (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b)
    (home' : (plc r α c t l').1 = b') (out' : 0 < offs b' (tgt r α c t l').1)
    (hE : r.EpochsBetween (outEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ ∃ σ, t ≤ σ ∧ σ ≤ T ∧ ((∃ H, Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨ Falsely r α c b b' l l' σ T) := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  right
  unfold outEpochs at hE
  obtain ⟨S, hS⟩ : ∃ S, S = callEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) := ⟨_, rfl⟩
  have hd : dropEpochs J N ≤ S := by rw [hS]; unfold callEpochs; exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ 1)
  rw [← hS] at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (SevenLastHomeOutLess.awayEpochs J N) hE
  have T1T := epochs_le hE₂
  rcases SevenLastHomeOutLess.over_or_late D n8 hF hB hN hJ out' hE₁ with ⟨v, hv, h⟩ | ⟨σ, s1, s2, h | ⟨H, h, h'⟩⟩
  · exact absurd ⟨v, hv.trans T1T, h⟩ hO
  · have hx : ∃ v, t ≤ v ∧ r.Looks v l' ∧ ∃ H, HomeX (plc r α c v) H := ⟨σ, s1, h.1, h.2.1⟩
    obtain ⟨v, hv⟩ : ∃ v, v = Nat.find hx := ⟨_, rfl⟩
    obtain ⟨v1, v2, H, v3⟩ : t ≤ v ∧ r.Looks v l' ∧ ∃ H, HomeX (plc r α c v) H := hv ▸ Nat.find_spec hx
    have vσ : v ≤ σ := hv ▸ Nat.find_min' hx ⟨s1, h.1, h.2.1⟩
    have calm : ∀ τ, t ≤ τ → τ < v → r.Looks τ l' → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ a1 a2 a3 a4 => Nat.find_min hx (hv ▸ a2) ⟨a1, a3, a4⟩
    have go : ∀ τ, t ≤ τ → τ ≤ v → 0 < offs b' (tgt r α c τ l').1 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => out'
      | succ τ hτ ih =>
        intro a
        have i := ih (by omega)
        rcases D.one τ l' with ⟨β, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
        · rw [e2]; exact i
        · rw [e0] at i
          exact (lt_min (by norm_num) i).trans_le (D.bad_mono hl ⟨calm τ hτ (by omega) hl, SevenMixed.out_not_snd (D.lead' τ) i D.b0' l'⟩).1
    have o := go v v1 le_rfl
    rw [(D.look v2).1] at o
    exact ⟨v, v1, by omega, .inl ⟨⟨H, called_or_ends O n8 hB hN hJ home home' v3 v2 o (hS ▸ epochs_earlier (by omega) hE₂)⟩, calm, fun h3 => h.2.2 (epochs_later h3 vσ)⟩⟩
  · rcases h' with h' | ⟨τ, a1, a2, a3⟩
    · exact (drop_ends O n8 h' hB hN hJ h (epochs_earlier s2 (epochs_fewer hE₂ hd))).elim
    · refine ⟨σ, s1, by omega, .inr ⟨H, h, ?_, τ, a1, by omega, a3⟩⟩
      by_contra hu
      exact drop_ends O n8 hu hB hN hJ h (epochs_earlier s2 (epochs_fewer hE₂ hd))

/-- **What is left of `OutBack`**: `OutLess` at `t`; a last signal lifts a follower at some `u`, and after it `l'` is `Called` at `σ`, its first look at a homecoming since `t`; or `Falsely`. -/
structure OutCalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨ Falsely r α c b b' l l' σ T)

/-- The epochs of `less_or_called`. -/
@[irreducible] def lessEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := outEpochs n κ ρ B J N S + (N + 2 + 1)

/-- The epochs of `over_or_outCalled`. -/
def lateEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeRest.restEpochs J N S + lessEpochs n κ ρ B J N S

/-- **All four cases of `OutLess`: over in time or `OutCalled`.** -/
theorem less_or_called (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (lessEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : OutLess r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutCalled r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold lessEpochs at hE
  have hE₃ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (Nat.le_add_left _ _)
  have L := SevenLastHomeOutLess.loose_at O hB hN K st first hE₃
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (outEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) hE
  have h1 := epochs_le hE₂
  rcases over_or_called D n8 hF hB hN hJ home home' h.old.old.out hE₁ with ⟨v, hv, h⟩ | ⟨σ, s1, s2, hσ⟩
  · exact .inl ⟨v, hv.trans h1, h⟩
  have hH : ∃ H, HomeX (plc r α c σ) H := by
    rcases hσ with ⟨⟨H, h⟩, -⟩ | ⟨H, h, -⟩
    · exact ⟨H, h.home⟩
    · exact ⟨H, h.1⟩
  obtain ⟨u, u1, u2, hu⟩ := SevenLastHomeOutLess.rise_before O hB hN L s1 (epochs_earlier s2 hE₂) hH
  refine .inr ⟨h, u, σ, ⟨u1, u2, s2.trans h1⟩, hu, ?_⟩
  rcases hσ with h2 | ⟨H, h2, h3, τ, h4, h5, h6⟩
  · exact .inl h2
  · exact .inr ⟨H, h2, h3, τ, h4, h5.trans h1, h6⟩

/-- **`OutLeft` at the first last step: over in time or `OutCalled`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outCalled (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (lateEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutCalled r α c b b' l l' X t T := by
  unfold lateEpochs at hE
  rcases SevenLastHomeOutFar.over_or_outLess D n8 hF hB hN hJ K st first (epochs_fewer hE (Nat.le_add_right _ _)) home home' R h with h | h
  · exact .inl h
  · exact less_or_called D n8 hF hB hN hJ K st first (epochs_fewer hE (Nat.le_add_left _ _)) home home' h

/-- `Falsely` is `Late` with a false start: this part of `OutCalled` is contained in `OutBack`. -/
theorem Falsely.late (h : Falsely r α c b b' l l' σ T) : SevenLastHomeOutLess.Late r α c b b' l l' σ T := by
  obtain ⟨H, h1, -, h2⟩ := h
  exact ⟨H, h1, .inr h2⟩

/-- **`OutCalled` is contained in `OutBack`**, the residual of `SevenLastHomeOutLess`. -/
theorem OutCalled.outBack (h : OutCalled r α c b b' l l' X t T) : SevenLastHomeOutLess.OutBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  refine ⟨h.old, u, σ, h1, h2, ?_⟩
  rcases h3 with ⟨⟨H, h3⟩, -, h4⟩ | h3
  · exact .inl ⟨h3.look, ⟨H, h3.home⟩, h4⟩
  · exact .inr h3.late

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutCalled`, or `InLess` as it is. -/
def HomeCalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutCalled r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeCalled` for one of the leaders. -/
theorem over_or_homeCalled (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (lateEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCalled r α c b b' l l' t T ∨ HomeCalled r α c b' b l' l t T := by
  unfold lateEpochs at hE
  have hE' : r.EpochsBetween (lessEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T := epochs_fewer hE (Nat.le_add_left _ _)
  rcases SevenLastHomeOutFar.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off (epochs_fewer hE (Nat.le_add_right _ _)) with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact (less_or_called D n8 hF hB hN hJ K st first hE' home home' h).imp id fun h => .inl ⟨X, R, .inl h⟩
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact (less_or_called D.symm n8 hF hB.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE' home' home h).imp id fun h => .inr ⟨X, R, .inl h⟩
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end time
end SevenLastHomeOutBack
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
