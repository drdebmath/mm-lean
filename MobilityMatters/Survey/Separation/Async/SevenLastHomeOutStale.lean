module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRegained

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: case (C) of `Stale` is over in time

Hub task 7907, after 7891 (`SevenLastHomeOutRegained.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of the three cases (F), (I), (C) of `Stale`, case (C) is over in time.  Cases (F) and (I) stay open.

**`Stale`**: `l` rests exactly at `(b, H)` and sees a service on `H`, but no final phase; its followers rest on `H`; `l'` is not outside; the places are those of a service on `H`.  An *old target* is one from a look before the present state.
A leader is *outside* if it is off its base column on the side away from the followers, *inside* if it is off on the other side.  **Case (C)**: `l'` is exactly at `(b', H)` with an old target on its base column, below `H`, or above `H` by at most
`κ + 1/2` (`κ` colours), and each follower of its half rests on `H` or on its own row under `H`.

## Results

1. **Case (C) ends the start** (`column_ends`), item (1) of the task: a `Stale` state of case (C) is followed by the end of the start within `columnEpochs` epochs.  Target above and target below are both covered.  `held_ends` says the same without the bound `κ + 1/2`.
2. **The residual** `Skewed`, a condition on one state: `Stale`, and
   * (F) a follower of the half of `l'` has an old target that does not fit the service; or
   * (I) `l'` has an old target, and its place or this target is inside.

   It implies `Stale` (`Skewed.stale`).  No state of case (C) is `Skewed` (`Column.not_skewed`), and in none of them is the start over already (`column_not_over`).
3. **Case B with both leaders home** (`over_or_homeSkewed`): over in time, or `HomeSkewed`, which is `HomeStale` with `Skewed` in place of `Stale`, on the same times (`HomeSkewed.homeStale`).

Items (2) and (3) of the task, cases (F) and (I), are not reached.

## Why

* **While `l'` has not left**, the run goes on as from a clean state in which `l'` rests at `(b', H)`, as in 7891 (`Held`).
* **When `l'` leaves**, all followers rest on `H` or on their rows, but for one follower `f₁` of the half of `l`, the last one called, which is between `H` and its row.  The leader `l` is not inside, or in the disc of radius `1/3` about `(b, H)`, on
  the circle only at the true signal point of `f₁`.  This is `Beside`.  It lasts: the disc is strictly convex, so no stop of `l` on its way is the signal point of another follower, and nobody but `f₁` is called.
* **A good view is a final view for `H`** (`good_view`), as long as `l'` is not at the height `H`: a service would have its level at the height of `l'`, but one of any two followers of the half of `l` is on `H` or on its row, and a follower `m` of another colour is
  on a row at least `1` lower; these heights fit no other level.
* **`l'` above `H`**: in a final phase for `H` no leader is above `H`.  So `l'` is blind for ever, and `SevenLastHomeAlone.blind_over` ends the start.
* **`l'` below `H`**: if `l` never has a good view, it is blind for ever and the start is over.  Else, at its first good view, all followers are on their rows, and this lasts.  Then `l'` looks again, or is blind for ever.  With places and targets of both leaders where
  a final phase has them, `SevenSeenService.over_of_final` ends the start (`calm_ends`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s`
on before `t`).  *Home* is `home`, `home'` (both leaders on their base columns at `t`), *Read* is `R : Reads` at `t`.  *Stand* is `K : Stand` (what is fixed since the `Halfway`: the leaders share a colour no follower has, the half of `l` has one colour, that of
`g`, and at least three followers).  *Other* is `hm`, `cm` (the follower `m` has another colour than `g`).  *Beside* is `S : Beside`.  *Column* is `C : Column`, case (C).  `hE` is the number of epochs, given in the last column.  "Contradiction" means: over in
time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeSkewed`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeSkewed` for one of the two leaders; `allSkewedEpochs` |
| **`over_or_outSkewed`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutSkewed`; `allSkewedEpochs` |
| `OutSkewed.outStale`; `HomeSkewed.homeStale` | `h`, the smaller residual | PROVED: the residual of 7891 |
| `skewed_of_stale` | Open (no `ht`), Eight, Low, `h : OutStale` up to `T₁`, `hE` from `T₁` | PROVED: `OutSkewed`; `columnEpochs` |
| **`stale_skewed`** | `S : Stale` at `s`, Open (no `ht`), Eight, Low, `hE` | PROVED: `Skewed` at `s`; `columnEpochs` |
| **`column_ends`** (item 1) | `S : Stale` at `s`, Column at `s`, Open (no `ht`), Eight, Low, `hE` | PROVED: contradiction; `columnEpochs` |
| **`column_not_over`** | `S : Stale`, Column, Duo | PROVED: not over at `t`, one state |
| **`Column.not_skewed`** | Column, `hb : b' ≠ 0` | PROVED, one state |
| `held_of_column` | `S : Stale`, Column, Duo | PROVED: `Stand`, a follower `m` of another colour, and `Held` with the target of `l'` as the old target; one state |
| **`held_ends`** | `S : Held` at `s`, Open (no `ht`), Eight, Stand, Other, `P1`, `P2` (the old target `P` of `l'` is on its base column, not at the height `H`), Low, `hE` | PROVED: contradiction; `columnEpochs` |
| `held_leaves` | `S : Held`, Open, Stand, Other, `P1`, `P2` | PROVED: `Held`, or `Beside` with `l'` on its way to `P`; one event |
| `beside_of_held` | `S : Held`, Duo, Stand, `P0` (`P` is not inside) | PROVED: `Beside`, one state |
| **`Beside.above_ends`** | Beside at `s`, Open (no `ht`), Stand, Other, `A : Above` at `s`, Low, `hE` | PROVED: contradiction; `J + (N + 2 + 1) + 1` |
| **`Beside.under_ends`** | Beside at `s`, Open (no `ht`), Eight, Stand, Other, `U : Under` at `s`, Low, `hE` | PROVED: contradiction; `underEpochs` |
| `Beside.calm_ends` | Beside at `s`, Open (no `ht`), Eight, Stand, Other, `F : Firm`, `R : Way` (`l`), `R'` (`l'` in its `Range`, place and target), `hE` | PROVED: contradiction; `43 * size` |
| **`Beside.next`** | Beside, Open, Stand, Other, `q` (at a good look `l'` is not at the height `H`, or `Firm`) | PROVED: `Beside`, one event |
| `Beside.above_next`; `Beside.under_next` | Beside, Open, Stand, Other; `A : Above`, or `U : Under` | PROVED, one event |
| `Beside.firm_next` | Beside, Duo, `F : Firm` | PROVED, one event |
| `Beside.foll_look` | Beside, Open, Stand, Other, `hi` (`i` is a follower), `hl` (it looks) | PROVED: it stays, or it is `f₁` and stays between `H` and its row; one look |
| **`Beside.good_view`** | Beside, Duo, Stand, Other, `q` (`l'` is not at the height `H`, or `Firm`), `hp` (a leader `p`), `hS` (its view is good) | PROVED: `Firm`, and both leaders in place for a final phase on `H`; one state |
| `Beside.above_blind` | Beside, Duo, Stand, Other, `A : Above`, `hp` | PROVED: no good view, one state |
| `Beside.no_home` | Beside, Duo, Stand, Other | PROVED: no homecoming, one state |
| `Beside.high`; `Beside.rest_m` | Beside, Stand; `hj`, `h` (`j ≠ f₁` is in the half of `l`), or Other | PROVED, one state |
| `firm_sees` | `F : Firm`, Duo, `A : Apart`, `R : Spot` (`l`), `R' : Range` (`l'`), `hp` | PROVED: the view of the leader is good and final for `H`, one state |
| `firm_go` | `F : Firm`, Open, `A : Apart`, `R : Spot`, `R' : Range`, `hm` (a follower), `hH` (no homecoming), `hp`, `hl` (the leader looks) | PROVED: it goes towards its point on `H`, one look |
| `reach_ray` | `h : Team`, `hp`, `rows` (all followers on their rows), `hf`, `own` (a follower of the half), `s0`, `s1`, `hq` (the robot `q` is on the way of the service for `f`) | PROVED, one state |
| `Disc.mix`, `Lane.mix`; `disc_centre`; `Lane.disc` | `hb : b ≠ 0`; for `mix` also `h`, `k` (for `Lane` only `h`), `b0`, `b1` (`0 ≤ β ≤ 1`); for `Lane.disc` `h` and `k` (the place is inside), no `hb` | PROVED, geometry |
| `Way.mix`; `Way.left`, `Way.right`; `Spot.home` | `h`; for `mix` and `home` also `b0`, `b1` | PROVED, geometry |
| `Spot.inside`; `Under.good`; `range_top` | `R : Spot`, Duo; `U : Under`; none | PROVED, one state |
| `tgt_line`, `half_or`, `own_at`, `sig_eq`, `sig_facts` | Duo, `hf` (a follower; in a half for `own_at`, `sig_facts`) | PROVED, one state |
| `foll_of`; `low_row`; `half_row`; `other`; `rk_one` | Duo, `h1`, `h2` (no leader); Stand, Other; Stand, `hj` (in the half of `l`); Stand; none | PROVED, one state |
| `Disc`, `Lane`, `Beside`, `Spot`, `Way`, `Above`, `Under`, `Column`, `Skewed`, `OutSkewed`, `HomeSkewed`, `underEpochs`, `columnEpochs`, `allSkewedEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  A part of the proof of `held_leaves` repeats that of `Held.next` of 7891, whose conclusion does not carry `Beside`; the
proofs of `skewed_of_stale` and of the two `over_or_` theorems follow those of 7891.  That accepted file is not changed.

**Not covered here.**

* **Case (F) of `Stale`**, an old target of a follower of the half of `l'` that does not fit the service, wherever `l'` is, also with `l'` at `(b', H)` and an old target of its own; and **case (I)**, `l'` with an old target, its place or this target inside.  What follows
  them, and whether they occur, is open.
* Whether case (C), or `Stale` at all, occurs in a run: neither a state nor a run with one is given, nor a proof that there is none.  So `column_ends` and `column_not_over` are not shown to speak of a state that occurs, and it is not proved that
  `OutSkewed` or `HomeSkewed` is strictly smaller than the old residual, only that it implies it.
* Whether `Lift` or `Halfway` occurs in a run is not settled.
* **`Called`**, with an old target of a follower or of `l`: taken over from `SevenLastHomeOutBack.lean` as it is; it is its own task.
* **The target of `l'` strictly inside at the first last step**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeSkewed` is stated for one only.
* **A leader off its base column at `t`**, and case C of the reduction (both targets on the base columns), which is not case (C) of `Stale`.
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

namespace SevenLastHomeOutStale

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy mem_seenBy)
open SevenSeenService (SeesFinal)
open SevenNoSink (looks_same)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Two FalseStart)
open SevenLastHomeOutBack (OutCalled)
open SevenLastHomeOutFalse (Halfway Mixed)
open SevenLastHomeOutHalfway
open SevenLastHomeOutLift
open SevenLastHomeOutRegained

/-! ## 1. The way of a leader near its base -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β γ H s : ℝ} {f p q : Fin n} {a : Fin m} {sg y z : ℝ × ℝ}

/-- The place `y` is within `1/3` of `(b, H)`, and exactly `1/3` away only at `sg`. -/
def Disc (b H : ℝ) (sg y : ℝ × ℝ) : Prop := offs b y.1 ^ 2 + (H - y.2) ^ 2 ≤ 1 / 9 ∧ (offs b y.1 ^ 2 + (H - y.2) ^ 2 = 1 / 9 → y = sg)

/-- **The way of a leader from `y` to `z`**: it is not inside; or both ends are in the disc about `(b, H)`; or it starts in the disc and goes level and outwards. -/
def Lane (b H : ℝ) (sg y z : ℝ × ℝ) : Prop :=
  (0 ≤ offs b y.1 ∧ 0 ≤ offs b z.1) ∨ (Disc b H sg y ∧ Disc b H sg z) ∨ (Disc b H sg y ∧ z.2 = y.2 ∧ offs b y.1 ≤ offs b z.1)

/-- The disc is strictly convex. -/
theorem Disc.mix (hb : b ≠ 0) (h : Disc b H sg y) (k : Disc b H sg z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Disc b H sg (partWay y z β) := by
  have e1 : offs b (partWay y z β).1 = offs b y.1 + β * (offs b z.1 - offs b y.1) := offs_mix hb _ _ _
  have e2 : (partWay y z β).2 = y.2 + β * (z.2 - y.2) := rfl
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2⟩ := k
  have key : offs b (partWay y z β).1 ^ 2 + (H - (partWay y z β).2) ^ 2 = (1 - β) * (offs b y.1 ^ 2 + (H - y.2) ^ 2) + β * (offs b z.1 ^ 2 + (H - z.2) ^ 2) -
      β * (1 - β) * ((offs b y.1 - offs b z.1) ^ 2 + (y.2 - z.2) ^ 2) := by rw [e1, e2]; ring
  have a0 : 0 ≤ β * (1 - β) * ((offs b y.1 - offs b z.1) ^ 2 + (y.2 - z.2) ^ 2) := mul_nonneg (mul_nonneg b0 (sub_nonneg.2 b1)) (by positivity)
  have a1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 b1)
  have a2 := mul_le_mul_of_nonneg_left k1 b0
  refine ⟨by rw [key]; linarith, fun h => ?_⟩
  rw [key] at h
  have z0 : β * (1 - β) * ((offs b y.1 - offs b z.1) ^ 2 + (y.2 - z.2) ^ 2) = 0 := by linarith
  rw [z0] at h
  rcases mul_eq_zero.1 z0 with z1 | z1
  · rcases mul_eq_zero.1 z1 with z1 | z1
    · rw [z1] at h ⊢
      rw [show partWay y z 0 = y by unfold partWay; simp]
      exact h2 (by linarith)
    · obtain rfl : β = 1 := by linarith
      rw [show partWay y z 1 = z by unfold partWay; simp]
      exact k2 (by linarith)
  · have d1 : offs b y.1 - offs b z.1 = 0 := by nlinarith [sq_nonneg (offs b y.1 - offs b z.1), sq_nonneg (y.2 - z.2)]
    have d2 : y.2 - z.2 = 0 := by nlinarith [sq_nonneg (offs b y.1 - offs b z.1), sq_nonneg (y.2 - z.2)]
    obtain rfl : z = y := Prod.ext (offs_inj hb (sub_eq_zero.1 d1).symm) (sub_eq_zero.1 d2).symm
    rw [mix_self]
    exact h2 (by linarith)

theorem Lane.mix (hb : b ≠ 0) (h : Lane b H sg y z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Lane b H sg (partWay y z β) z := by
  have e1 : offs b (partWay y z β).1 = offs b y.1 + β * (offs b z.1 - offs b y.1) := offs_mix hb _ _ _
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨by rw [e1]; nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) h1], h2⟩
  · exact .inr (.inl ⟨h1.mix hb h2 b0 b1, h2⟩)
  · have e2 : (partWay y z β).2 = y.2 := by show y.2 + β * (z.2 - y.2) = y.2; rw [h2]; ring
    have m1 : offs b y.1 ≤ offs b (partWay y z β).1 := by rw [e1]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h3)]
    have m2 : offs b (partWay y z β).1 ≤ offs b z.1 := by rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3)]
    rcases le_or_gt 0 (offs b (partWay y z β).1) with k | k
    · exact .inl ⟨k, k.trans m2⟩
    · obtain ⟨d1, d2⟩ := h1
      have sq : offs b (partWay y z β).1 ^ 2 ≤ offs b y.1 ^ 2 := by nlinarith
      refine .inr (.inr ⟨⟨by rw [e2]; linarith, fun h => ?_⟩, h2.trans e2.symm, m2⟩)
      rw [e2] at h
      have : offs b (partWay y z β).1 = offs b y.1 := by nlinarith
      have ey : partWay y z β = y := Prod.ext (offs_inj hb this) e2
      rw [ey]
      exact d2 (by linarith)

/-- An inside place on a `Lane` is in the disc. -/
theorem Lane.disc (h : Lane b H sg y z) (k : offs b y.1 < 0) : Disc b H sg y := by
  rcases h with h | h | h
  exacts [absurd h.1 (not_le.2 k), h.1, h.1]

theorem disc_centre (hb : b ≠ 0) : Disc b H sg (b, H) := by
  have : offs b (b, H).1 ^ 2 + (H - (b, H).2) ^ 2 = 0 := by simp only; rw [offs_base hb]; ring
  exact ⟨by rw [this]; norm_num, fun h => by rw [this] at h; norm_num at h⟩

/-- A leader on a way of the service is where a final phase allows it, if all followers are on their rows. -/
theorem reach_ray (h : Team x col e) (hp : Leads x β p) (rows : ∀ f, Foll n (x f).1 → gap col x H f = 0) (hf : Foll n (x f).1) (own : Own b (x f).1) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hq : x q = onWay b H (signalFor col x b H f) s) : Reach n (palette col) (seenBy col x p a) b H (x q) := by
  refine .inr ⟨(x f, col f), mem_seenBy (ne_of h hf hp), hf, own, ⟨s, s0, s1, ?_, ?_⟩, fun v hv hf' _ _ => ?_⟩
  · rw [hq]; unfold onWay signalFor sigOf; simp only; ring
  · rw [hq]; unfold onWay signalFor sigOf; simp only; ring
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    have h1 := rows j hf'
    show (x j).2 = row H (rk (palette col) (if j = p then a else col j))
    rw [ite_eq_right (ne_of h hf' hp)]
    exact sub_eq_zero.1 h1

end static

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g h i j p m f₁ f : Fin w.1.n}
  {s t σ τ u v T T₁ N J : ℕ} {H B X Z β : ℝ} {P : ℝ × ℝ}

/-! ## 2. What is fixed -/

theorem tgt_line (D : Duo r α c e b b' l l') (hf : Fo r α c f) : (tgt r α c t f).1 = (plc r α c t f).1 := by
  have cells := fun j => ((D.stay t).2 j).2
  rw [Settle.inner_at D.n5 cells (Settle.same_inner D.n5 (D.cells t) cells (D.inner t hf)), Settle.inner_at D.n5 (D.cells t) (D.inner t hf)]

theorem half_or (D : Duo r α c e b b' l l') (hf : Fo r α c f) : InHalf r α c b f ∨ InHalf r α c b' f := by
  by_cases ho : Own b (plc r α c 0 f).1
  · exact .inl ⟨hf, ho⟩
  · exact .inr ⟨hf, by_contra fun h => D.ne (not_own_one (D.lead 0).1 (D.lead' 0).1 ho h)⟩

theorem own_at (D : Duo r α c e b b' l l') (hf : InHalf r α c β f) : Own β (plc r α c t f).1 := by rw [D.column t hf.1]; exact hf.2

theorem sig_eq (D : Duo r α c e b b' l l') (hf : Fo r α c f) : signalFor w.1.col (plc r α c t) β H f = signalFor w.1.col (plc r α c 0) β H f := by
  unfold signalFor; rw [D.column t hf]

theorem sig_facts (D : Duo r α c e b b' l l') (hf : InHalf r α c b f) : offs b (signalFor w.1.col (plc r α c 0) b H f).1 < 0 ∧ (signalFor w.1.col (plc r α c 0) b H f).2 < H ∧
    H - 1 / 3 ≤ (signalFor w.1.col (plc r α c 0) b H f).2 ∧ offs b (signalFor w.1.col (plc r α c 0) b H f).1 ^ 2 + (H - (signalFor w.1.col (plc r α c 0) b H f).2) ^ 2 = 1 / 9 :=
  SevenRowGroups.sig_point D.n5 D.even (D.lead 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf.1⟩ hf.2 (Inner.foll hf.1) (rk_pos (mem_palette w.1.col f)) (rk_le _ _)

/-- Who is no leader is a follower. -/
theorem foll_of (D : Duo r α c e b b' l l') (h1 : i ≠ l) (h2 : i ≠ l') : Fo r α c i := by
  intro β hβ hw
  rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, k⟩ | ⟨-, k⟩
  exacts [h1 k, h2 k]

theorem rk_one (f : Fin w.1.n) : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)

/-- The row of a follower of another colour is at least `1` below that of `g`, under any level. -/
theorem low_row (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g) : rowOf w.1.col H m + 1 ≤ rowOf w.1.col H g := by
  have h1 := K.below hm cm
  have h2 := K.lev
  unfold rowOf row at *; linarith

theorem half_row (K : Stand r α c b l l' g H Z) (hj : InHalf r α c b j) : rowOf w.1.col H j = rowOf w.1.col H g := by unfold rowOf; rw [K.half j hj]

/-- In the half of `l` there is a follower besides any two robots. -/
theorem other (K : Stand r α c b l l' g H Z) (i j : Fin w.1.n) : ∃ G, InHalf r α c b G ∧ G ≠ i ∧ G ≠ j := by
  obtain ⟨h, h', ⟨m1, -⟩, ⟨m2, -⟩, d1, d2⟩ := K.mid
  have a1 : g ≠ h := fun k => by rw [k] at d1; exact lt_irrefl _ d1
  have a2 : g ≠ h' := fun k => by rw [k] at d2; exact lt_irrefl _ d2
  have a3 : h ≠ h' := fun k => by rw [k] at d1; exact lt_asymm d1 d2
  by_contra no
  have k : ∀ G, InHalf r α c b G → G = i ∨ G = j := fun G hG => by
    by_contra h
    exact no ⟨G, hG, fun k => h (.inl k), fun k => h (.inr k)⟩
  rcases k g K.mg with h1 | h1 <;> rcases k h m1 with h2 | h2 <;> rcases k h' m2 with h3 | h3 <;> first
    | exact a1 (h1.trans h2.symm)
    | exact a2 (h1.trans h3.symm)
    | exact a3 (h2.trans h3.symm)

/-! ## 3. The state beside a leader that has left its place -/

/-- **What is kept when `l'` leaves `(b', H)` on its base column**: `l'` is not inside; all followers rest, each on `H` or on its own row under `H`, but for one follower `f₁` of the half of `l`, the last one that was called, which is between `H`
and its row; `l` is on a `Lane` whose only point on the circle is the signal point for `f₁`; as long as `f₁` is under way, `l` is below `H`; and `m` is on its row under `H`. -/
structure Beside (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' m f₁ : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  lead : Lane b H (signalFor w.1.col (plc r α c 0) b H f₁) (plc r α c t l) (tgt r α c t l)
  side : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  rest : ∀ f, Fo r α c f → f ≠ f₁ → tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)
  half : InHalf r α c b f₁
  stray : (rowOf w.1.col H f₁ ≤ (plc r α c t f₁).2 ∧ (plc r α c t f₁).2 ≤ H) ∧ (rowOf w.1.col H f₁ ≤ (tgt r α c t f₁).2 ∧ (tgt r α c t f₁).2 ≤ H) ∧
    ((plc r α c t f₁).2 = rowOf w.1.col H f₁ → (tgt r α c t f₁).2 = rowOf w.1.col H f₁)
  link : (plc r α c t f₁).2 = rowOf w.1.col H f₁ ∨ ((((plc r α c t f₁).2 = H ∧ (tgt r α c t f₁).2 = H) ∨ (plc r α c t l).2 < H) ∧ ((plc r α c t l).2 < H → (tgt r α c t l).2 < H))
  low : (plc r α c t m).2 = rowOf w.1.col H m

theorem Beside.high (S : Beside r α c b b' l l' m f₁ H t) (K : Stand r α c b l l' g H Z) (hj : InHalf r α c b j) (h : j ≠ f₁) : rowOf w.1.col H g ≤ (plc r α c t j).2 := by
  rcases (S.rest j hj.1 h).2 with k | k <;> rw [k]
  · linarith [rowOf_le w.1.col H g]
  · exact (half_row K hj).ge

theorem Beside.no_home (S : Beside r α c b b' l l' m f₁ H t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g) :
    ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain ⟨G, mG, G1, -⟩ := other K f₁ f₁
  have h1 := hH.1 G (D.inner t mG.1)
  have h2 := hH.1 m (D.inner t hm)
  linarith [S.high K mG G1, S.low, low_row K hm cm]

/-- **One look of a follower**: it stays; or it is `f₁`, and it stays between `H` and its row. -/
theorem Beside.foll_look (S : Beside r α c b b' l l' m f₁ H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g)
    (hi : Fo r α c i) (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i ∨ (i = f₁ ∧ rowOf w.1.col H f₁ ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ H ∧
      ((plc r α c t i).2 = rowOf w.1.col H f₁ → (tgt r α c (t + 1) i).2 = rowOf w.1.col H f₁) ∧ (plc r α c t l).2 < H) := by
  have D := O.duo
  obtain ⟨-, e1, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have mk : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 → tgt r α c (t + 1) i = plc r α c t i := fun h => Prod.ext (by rw [tgt_line D hi, e1]) h
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (S.no_home D K hm cm) hi'.foll hT with k | k | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, good, top, h1, h2⟩
  · exact .inl k
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT k with k | ⟨a, X, V, γ, s, g0, g1, ez, hs, hs0⟩
    · exact .inl k
    have ex : ∀ {f}, f ≠ i → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f := fun {f} fi hf => by
      by_contra hn
      obtain ⟨β, p, hp, hpc, -⟩ := (V.others f fi (fo hf)).2 (sub_ne_zero.2 hn)
      exact K.apart.2 f hf (hpc.symm.trans (lead_col D K.apart hp))
    have ow : a ≠ w.1.col l → (plc r α c t i).2 = row X (rk (palette w.1.col) a) := fun al => by
      by_contra h2
      obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 (sub_ne_zero.2 h2)
      exact al (hpc.symm.trans (lead_col D K.apart hp))
    have own1 := V.own.1
    have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
    have XH : X = H := by
      by_cases im : i = m
      · obtain ⟨G, mG, G1, G2⟩ := other K f₁ i
        have h1 := ex G2 mG.1
        rcases (S.rest G mG.1 G1).2 with h2 | h2
        · exfalso
          rw [im, S.low] at own1
          obtain ⟨h4, h5⟩ := abs_le.1 own1
          unfold rowOf row at h1 h4 h5
          have h6 : rk (palette w.1.col) (w.1.col G) + rk (palette w.1.col) (w.1.col m) < rk (palette w.1.col) a := by
            have : ((rk (palette w.1.col) (w.1.col G) : ℝ) + rk (palette w.1.col) (w.1.col m)) < rk (palette w.1.col) a := by linarith
            exact_mod_cast this
          have h7 : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col G) + rk (palette w.1.col) (w.1.col m) + 1 := by
            have : (rk (palette w.1.col) a : ℝ) < (rk (palette w.1.col) (w.1.col G) : ℝ) + rk (palette w.1.col) (w.1.col m) + 1 := by linarith
            exact_mod_cast this
          omega
        · rw [h2] at h1; unfold rowOf row at h1; linarith
      · have h1 := ex (Ne.symm im) hm
        rw [S.low] at h1; unfold rowOf row at h1; linarith
    rw [XH] at ow ez own1
    obtain ⟨o1, o2⟩ := abs_le.1 own1
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    by_cases al : a = w.1.col l
    · -- it takes the colour of the leaders for its own
      have rn := rank_ne (K.apart.2 i hi)
      rw [← al] at rn
      by_cases i1 : i = f₁
      · right
        obtain ⟨⟨t1, t2⟩, -, -⟩ := S.stray
        rw [← i1] at t1 t2
        have hr : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := rn.resolve_left fun h => by unfold rowOf row at t1; unfold row at o2; linarith
        have z1 : row H (rk (palette w.1.col) a) - 1 / 4 ≤ (tgt r α c (t + 1) i).2 := by rw [ez]; exact Settle.le_mix g0 g1 (by linarith) (by linarith)
        have z2 : (tgt r α c (t + 1) i).2 ≤ row H (rk (palette w.1.col) a) + 1 / 4 := by rw [ez]; exact Settle.mix_le g0 g1 (by linarith) (by linarith)
        have n1 : (plc r α c t i).2 ≠ rowOf w.1.col H i := fun h => by unfold rowOf at h; unfold row at h o1; linarith
        have n2 : (plc r α c t i).2 ≠ H := fun h => by unfold row at o2; linarith
        have lk := S.link
        rw [← i1] at lk ⊢
        refine ⟨rfl, ?_, ?_, fun h => absurd h n1, ((lk.resolve_left n1).1).resolve_left fun h => n2 h.1⟩
        · unfold rowOf; unfold row at z1 ⊢; linarith
        · unfold row at z2; linarith
      · exfalso
        rcases (S.rest i hi i1).2 with h | h
        · unfold row at o2; linarith
        · unfold rowOf at h; unfold row at h o1 o2; rcases rn with k | k <;> linarith
    · left
      have s0 : s = 0 := by
        by_contra hn
        obtain ⟨β, p, hp, hpc, -⟩ := hs0 hn
        exact al (hpc.symm.trans (lead_col D K.apart hp))
      exact mk (by rw [ez, s0, ← ow al]; ring)
  · have sg := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2
    rw [← hs] at sg
    rcases D.third hp with ⟨eb, ep⟩ | ⟨eb, ep⟩ <;> rw [eb, ep] at sg
    swap
    · exact absurd S.side.1 (not_le.2 sg.1)
    rw [eb] at own good
    rw [eb, ep] at hs
    have disc := S.lead.disc sg.1
    have XH : Ξ = H := by
      obtain ⟨G, mG, G1, G2⟩ := other K f₁ i
      have h3 := disc.1
      have h4 : -(1 / 3) ≤ H - (plc r α c t l).2 ∧ H - (plc r α c t l).2 ≤ 1 / 3 := by constructor <;> nlinarith [sq_nonneg (offs b (plc r α c t l).1)]
      have h5 := rk_one G
      rcases good G (fo mG.1) (own_at D mG) G2 with k | k <;> rcases (S.rest G mG.1 G1).2 with k' | k' <;> rw [k'] at k
      · exact k.symm
      · exfalso; unfold rowOf row at k; linarith [sg.2.1, sg.2.2.1]
      · exfalso; unfold rowOf row at k; linarith [sg.2.1, sg.2.2.1]
      · unfold rowOf row at k; linarith
    rw [XH] at sg hs h1
    have c' := disc.2 sg.2.2.2
    rw [← sig_eq (t := t) D S.half.1] at c'
    obtain ⟨-, e2, e3⟩ := tm.way_decode (D.lead t).1 (fo S.half.1) (own_at D S.half) hi'.foll own zero_le_one le_rfl k1 k2 (by rw [onWay_one, ← c']; exact hs)
    rw [e3] at h1
    refine .inr ⟨e2.symm, h1, ?_, fun h => ?_, sg.2.1⟩
    · rw [← e2] at h2 ⊢; exact h2.trans S.stray.1.2
    · exact le_antisymm (h2.trans h.le) h1

/-! ## 4. The good views of the leaders -/

/-- `y` is a place of `l` in a final phase for `H` with all followers on their rows: on its base column, or on a way of the service. -/
def Spot (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (y : ℝ × ℝ) : Prop :=
  Range w b H y ∨ ∃ f, InHalf r α c b f ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y = onWay b H (signalFor w.1.col (plc r α c 0) b H f) s

theorem Spot.inside {y : ℝ × ℝ} (R : Spot r α c b H y) (D : Duo r α c e b b' l l') : offs b y.1 ≤ 0 := by
  rcases R with R | ⟨f, hf, s, s0, s1, rfl⟩
  · rw [R.1, offs_base D.b0]
  · show offs b (b + s * (_ - b)) ≤ 0
    rw [offs_mix D.b0, offs_base D.b0]
    have := (sig_facts (H := H) D hf).1
    nlinarith

/-- **With all followers on their rows under `H` and both leaders in place the view of each leader is final for `H`**, and good. -/
theorem firm_sees (F : Firm r α c H t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Spot r α c b H (plc r α c t l)) (R' : Range w b' H (plc r α c t l')) (hp : Leads (plc r α c t) β p) :
    InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p (w.1.col l)) H ∧ Snd w.1.col (plc r α c t) p := by
  have z := R.inside D
  have z' : offs b' (plc r α c t l').1 ≤ 0 := by rw [R'.1, offs_base D.b0']
  have tm := SevenLastMono.team_in D z z'
  have rows : ∀ f, Foll w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) H f = 0 := fun f hf => F f (D.inner 0 (inner_of tm hf))
  have hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p (w.1.col l)) H := by
    have base : ∀ {β' q}, Leads (plc r α c t) β' q → Range w β' H (plc r α c t q) → (∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ if q = p then w.1.col l else w.1.col q) ∧ (plc r α c t q).1 = β' ∧
        row H (palette w.1.col).card ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H := fun {β' q} hq hR => by
      refine ⟨fun f hf => ?_, hR⟩
      have h1 := A.2 f (D.inner 0 (inner_of tm hf))
      have h2 : (if q = p then w.1.col l else w.1.col q) = w.1.col l := by
        split_ifs
        exacts [rfl, lead_col D A hq]
      rwa [h2]
    refine final_of_rows tm hp rows fun β' q hq => ?_
    rcases D.third hq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hq ⊢
    · rcases R with R | ⟨f, hf, s, s0, s1, ey⟩
      · exact .inr (base hq R)
      · exact .inl (reach_ray tm hp rows (D.inner t hf.1).foll (own_at D hf) s0 s1 (by rw [sig_eq (t := t) D hf.1]; exact ey))
    · exact .inr (base hq R')
  refine ⟨hF, _, mem_palette _ l, ⟨fun β' hβ v hv hw => ?_, H, .inr hF⟩⟩
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
  refine ⟨tm.lead_near ⟨hβ, hw⟩, ?_⟩
  rcases D.third (t := t) ⟨hβ, hw⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [not_out D.b0 z, not_out D.b0' z']

/-- **What a leader does in such a view**: it goes towards `(β, H)`. -/
theorem firm_go (F : Firm r α c H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (R : Spot r α c b H (plc r α c t l)) (R' : Range w b' H (plc r α c t l')) (hm : Fo r α c m)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ tgt r α c (t + 1) p = partWay (plc r α c t p) (β, H) s := by
  have D := O.duo
  have z := R.inside D
  have z' : offs b' (plc r α c t l').1 ≤ 0 := by rw [R'.1, offs_base D.b0']
  have tm := SevenLastMono.team_in D z z'
  have go : ∀ {β' q}, Leads (plc r α c t) β' q → β' ≠ β → ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ tgt r α c (t + 1) p = partWay (plc r α c t p) (β, H) s := fun {β' q} hq hne => by
    obtain ⟨s, s0, s1, h, -⟩ := final_rises tm D.even hp (D.look hl).2.2 hH (O.no_wait ht) (fun γ k hk => by
      rcases D.third hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [not_out D.b0 z, not_out D.b0' z']) (mem_palette _ l) (firm_sees F D A R R' hp).1 ⟨m, (D.inner t hm).foll, F m hm⟩ hq hne fun f hf => by
        rw [lead_col D A hq]; exact A.2 f (D.inner 0 (inner_of tm hf))
    exact ⟨s, s0, s1, h⟩
  rcases D.third hp with ⟨e1, -⟩ | ⟨e1, -⟩
  · exact go (D.lead' t) (by rw [e1]; exact D.ne.symm)
  · exact go (D.lead t) (by rw [e1]; exact D.ne)

/-- **A good view of a leader is final for `H`**: all followers are on their rows under `H`, and both leaders are in place.  A service would have its level at the height of `l'`. -/
theorem Beside.good_view (S : Beside r α c b b' l l' m f₁ H t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g)
    (q : (plc r α c t l').2 ≠ H ∨ Firm r α c H t) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Firm r α c H t ∧ Spot r α c b H (plc r α c t l) ∧ Range w b' H (plc r α c t l') := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have hx' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.side.1).trans (offs_base D.b0').symm)
  have hmg := low_row (H := H) K hm cm
  have om : InHalf r α c b' m := (half_or D hm).resolve_left fun h => cm (K.half m h)
  obtain ⟨G, mG, G1, -⟩ := other K f₁ f₁
  have hG := S.high K mG G1
  have rG := rk_one G
  have low := S.low
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    have y' := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) hx').1
    have XH : X = H := by
      rcases (Sv.foll m (fo hm)).2 with ⟨-, h | h⟩ | ⟨-, -, -, b₁, l₁, h1, h2, h3, -⟩
      · exfalso
        have : (plc r α c t G).2 ≤ X := by
          have := rowOf_le w.1.col X G
          rcases (Sv.foll G (fo mG.1)).2 with ⟨-, k | k⟩ | ⟨-, -, k, -⟩ <;> linarith
        linarith
      · rw [low] at h; unfold rowOf row at h; linarith
      · exfalso
        rcases D.third h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 h2 h3
        · exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (fo hm)) h2 (own_at D om))
        · rw [e2] at h3
          exact SevenMixed.sig_off (D.lead' t).1 (tm.onCol (fo hm)) h2 (fo hm) (rk_pos (mem_palette w.1.col m)) (rk_le _ _) ((congrArg Prod.fst h3).symm.trans hx')
    rw [XH] at y' Sv
    refine ⟨q.resolve_left (not_not.2 y'), ?_, hx', ?_, y'.le⟩
    · obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := Sv.lead b l (D.lead t)
      have hf' : Fo r α c f := D.inner 0 (inner_of tm hf)
      exact .inr ⟨f, ⟨hf', by rw [← D.column t hf']; exact ho⟩, s, s0, s1, by rw [ex, sig_eq D hf']⟩
    · rw [y']; unfold row; linarith [(Nat.cast_nonneg (palette w.1.col).card : (0 : ℝ) ≤ _)]
  · have pf : ∀ {f}, Fo r α c f → f ≠ p := fun hf => ne_of tm (fo hf) hp
    have view : ∀ {f}, Fo r α c f → _ := fun {f} hf => hF.1 _ (mem_seenBy (a := a) (col := w.1.col) (x := plc r α c t) (pf hf)) (fo hf)
    have og : ∀ {f}, off (palette w.1.col) X (plc r α c t f, w.1.col f) = gap w.1.col (plc r α c t) X f := rfl
    have XH : X = H := by
      by_cases m0 : gap w.1.col (plc r α c t) X m = 0
      · unfold gap at m0; rw [low] at m0; unfold rowOf row at m0; linarith
      have g0 : gap w.1.col (plc r α c t) X G = 0 := by
        by_contra hn
        have := ((view hm).2 m0).1 _ (mem_seenBy (pf mG.1)) (fo mG.1) hn
        exact cm (this.symm.trans (K.half G mG))
      have m1 := (view hm).1
      rw [og] at m1
      unfold gap at g0 m1
      rw [low] at m1
      rcases (S.rest G mG.1 G1).2 with h | h <;> rw [h] at g0 <;> unfold rowOf row at g0 m1
      · obtain ⟨m2, m3⟩ := abs_le.1 m1; linarith
      · linarith
    rw [XH] at hF view og
    have mem : ∀ j, (plc r α c t j, if j = p then a else w.1.col j) ∈ seenBy w.1.col (plc r α c t) p a := fun j => Finset.mem_image_of_mem (fun i => (plc r α c t i, if i = p then a else w.1.col i)) (Finset.mem_univ j)
    have F : Firm r α c H t := fun f hf => by
      by_cases f1 : f = f₁
      swap
      · have m1 := (view hf).1
        rw [og] at m1
        unfold gap at m1 ⊢
        rcases (S.rest f hf f1).2 with h | h
        · rw [h] at m1
          have := rk_one f
          unfold rowOf row at m1
          linarith [(abs_le.1 m1).2]
        · rw [h, sub_self]
      by_contra hne
      have m1 := (view hf).1
      obtain ⟨-, -, turn⟩ := (view hf).2 hne
      rw [og] at m1
      have pos : 0 ≤ gap w.1.col (plc r α c t) H f := by rw [f1]; exact sub_nonneg.2 S.stray.1.1
      obtain ⟨β', q', hq, hc, -, ⟨h, -⟩ | ⟨-, ho⟩⟩ := SevenSeenInside.final_off hF (D.inner t hf) (pf hf) fun h => hne (by rw [← SevenSeenOver.lev_gap, h, sub_self])
      · have := SevenSeenOver.lev_gap (col := w.1.col) (x := plc r α c t) (i := f) (Ξ := H)
        linarith
      rcases D.third hq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at ho <;> rw [e2] at hc
      · exact ho (by rw [f1]; exact own_at D S.half)
      by_cases lp : l' = p
      swap
      · rw [ite_eq_right lp] at hc
        exact K.apart.2 f hf (hc.symm.trans K.apart.1.symm)
      have ll : l ≠ p := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (by rw [h, ← lp]; exact (D.lead' t).2))
      have k0 := mem l
      rw [ite_eq_right ll] at k0
      obtain ⟨-, k1, k2⟩ := turn b (D.lead t).1 _ k0 (D.lead t).2
      have np : ¬ Placed w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) b H (plc r α c t l, w.1.col l) := by
        rintro ⟨⟨v, hv, hvf, hvc⟩, -⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
        have jp : j ≠ p := ne_of tm hvf hp
        simp only [ite_eq_right jp] at hvc
        exact K.apart.2 j (D.inner 0 (inner_of tm hvf)) hvc
      rcases lt_trichotomy (w.1.col l) (w.1.col f) with k | k | k
      · exact np (k1 k)
      · exact K.apart.2 f hf k.symm
      · have at' := congrArg Prod.snd ((k2 k).resolve_left np)
        simp only at at'
        rcases S.link with h | ⟨⟨h, -⟩ | h, -⟩
        · exact hne (by unfold gap; rw [f1, h, sub_self])
        · rw [f1] at m1
          unfold gap at m1
          rw [h] at m1
          have := rk_one f₁
          unfold rowOf row at m1
          linarith [(abs_le.1 m1).2]
        · linarith
    refine ⟨F, ?_, hx', final_range tm hp hF (D.lead' t) hx'⟩
    by_cases hx : (plc r α c t l).1 = b
    · exact .inl ⟨hx, final_range tm hp hF (D.lead t) hx⟩
    rcases hF.2 b (D.lead t).1 _ (mem l) (D.lead t).2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, (h | ⟨v, hv, hvf, ho, ⟨s, s0, s1, e1, e2⟩, -⟩) | ⟨-, h, -⟩⟩
    · exact absurd h hx
    · exact absurd (congrArg Prod.fst h) hx
    · exact absurd h hx
    · exact absurd (congrArg Prod.fst h) hx
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      have hj : Fo r α c j := D.inner 0 (inner_of tm hvf)
      simp only [ite_eq_right (pf hj)] at e1 e2
      refine .inr ⟨j, ⟨hj, by rw [← D.column t hj]; exact ho⟩, s, s0, s1, ?_⟩
      rw [← sig_eq (t := t) D hj]
      exact Prod.ext (by show _ = b + s * (_ - b); unfold signalFor; unfold sigOf at e1; linarith) (by show _ = H + s * (_ - H); unfold signalFor; unfold sigOf at e2; linarith)
    · exact absurd h hx

/-! ## 5. One event -/

/-- **`Beside` lasts.**  `q`: at a good look `l'` is not at the height `H`, or all followers are on their rows. -/
theorem Beside.next (S : Beside r α c b b' l l' m f₁ H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g)
    (q : ∀ p, r.Looks t p → Snd w.1.col (plc r α c t) p → (plc r α c t l').2 ≠ H ∨ Firm r α c H t) : Beside r α c b b' l l' m f₁ H (t + 1) := by
  have D := O.duo
  have hH := S.no_home D K hm cm
  have mf : m ≠ f₁ := fun h => cm (by rw [h]; exact K.half f₁ S.half)
  have fl : ∀ {f}, Fo r α c f → f ≠ l ∧ f ≠ l' := fun {f} hf => ⟨fun h => hf b (D.lead 0).1 (h ▸ (D.lead 0).2), fun h => hf b' (D.lead' 0).1 (h ▸ (D.lead' 0).2)⟩
  by_cases hk : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hk
    obtain ⟨e0, e1, hT⟩ := D.look hi
    have keep : ∀ k, k ≠ i → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
      rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd (looks_same h'.1 hi) hk
    by_cases il : i = l
    · rw [il] at hi hT e0 keep
      have lr : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (by rw [h]; exact (D.lead' t).2))
      have key : Lane b H (signalFor w.1.col (plc r α c 0) b H f₁) (plc r α c t l) (tgt r α c (t + 1) l) ∧
          ((plc r α c t f₁).2 = rowOf w.1.col H f₁ ∨ ((plc r α c t l).2 < H → (tgt r α c (t + 1) l).2 < H)) := by
        by_cases hS : Snd w.1.col (plc r α c t) l
        · obtain ⟨F, R, R'⟩ := S.good_view D K hm cm (q l hi hS) (D.lead t) hS
          obtain ⟨s, s0, s1, ez⟩ := firm_go F O ht K.apart R R' hm hH (D.lead t) hi
          refine ⟨?_, .inl (sub_eq_zero.1 (F f₁ S.half.1))⟩
          rcases lt_or_ge (offs b (plc r α c t l).1) 0 with k | k
          · exact .inr (.inl ⟨S.lead.disc k, by rw [ez]; exact (S.lead.disc k).mix D.b0 (disc_centre D.b0) s0 s1⟩)
          · refine .inl ⟨k, ?_⟩
            rw [ez]; show 0 ≤ offs b (_ + s * (b - _))
            rw [offs_mix D.b0, offs_base D.b0]; nlinarith
        · obtain ⟨m1, m2⟩ := D.symm.bad_mono hi ⟨hH, hS⟩
          refine ⟨?_, .inr m2.trans_lt⟩
          rcases lt_or_ge (offs b (plc r α c t l).1) 0 with k | k
          · have dk := S.lead.disc k
            obtain ⟨W, ⟨-, hW⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT (by linarith) hH (O.no_wait ht) hS
            have h1 := hW m (D.inner t hm)
            have h2 := low_row (H := H) K hm cm
            have h3 := rowOf_le w.1.col H g
            have h4 := S.low
            have h5 : H - 1 / 3 ≤ (plc r α c t l).2 := by nlinarith [dk.1, sq_nonneg (offs b (plc r α c t l).1)]
            have h6 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
            rcases h with h | ⟨h, h', -⟩ | ⟨-, -, h⟩
            · linarith
            · exact .inr (.inr ⟨dk, h, h'⟩)
            · linarith
          · exact .inl ⟨k, (le_min (by norm_num) k).trans m1⟩
      refine ⟨by rw [e1]; exact key.1, by rw [e1, keep l' lr.symm]; exact S.side, fun f hf h => ?_, S.half, ?_, ?_, by rw [e1]; exact S.low⟩
      · rw [e1, keep f (fl hf).1]; exact S.rest f hf h
      · rw [e1, keep f₁ (fl S.half.1).1]; exact S.stray
      · rw [e1, keep f₁ (fl S.half.1).1]
        rcases S.link with h | ⟨h, -⟩
        · exact .inl h
        · exact key.2.imp_right fun k => ⟨h, k⟩
    have kl := keep l (Ne.symm il)
    by_cases il' : i = l'
    · rw [il'] at hi hT e0 keep
      refine ⟨by rw [e1, kl]; exact S.lead, ⟨by rw [e1]; exact S.side.1, ?_⟩, fun f hf h => ?_, S.half, ?_, ?_, by rw [e1]; exact S.low⟩
      · by_cases hS : Snd w.1.col (plc r α c t) l'
        · obtain ⟨F, R, R'⟩ := S.good_view D K hm cm (q l' hi hS) (D.lead' t) hS
          obtain ⟨s, s0, s1, ez⟩ := firm_go F O ht K.apart R R' hm hH (D.lead' t) hi
          rw [ez]; show 0 ≤ offs b' (_ + s * (b' - _))
          rw [offs_mix D.b0', offs_base D.b0']; nlinarith [S.side.1]
        · exact (le_min (by norm_num) S.side.1).trans (D.bad_mono hi ⟨hH, hS⟩).1
      · rw [e1, keep f (fl hf).2]; exact S.rest f hf h
      · rw [e1, keep f₁ (fl S.half.1).2]; exact S.stray
      · rw [e1, keep f₁ (fl S.half.1).2, kl]; exact S.link
    have kl' := keep l' (Ne.symm il')
    have look := S.foll_look O ht K hm cm (foll_of D il il') hi
    refine ⟨by rw [e1, kl]; exact S.lead, by rw [e1, kl']; exact S.side, fun f hf h => ?_, S.half, ?_, ?_, by rw [e1]; exact S.low⟩
    · by_cases fi : f = i
      · rw [fi] at h ⊢
        rw [e1, look.resolve_right fun k => h k.1]
        exact ⟨rfl, (S.rest i (foll_of D il il') h).2⟩
      · rw [e1, keep f fi]; exact S.rest f hf h
    · by_cases fi : f₁ = i
      · rcases look with k | ⟨-, k1, k2, k3, -⟩
        · rw [← fi] at k
          rw [e1, k]; exact ⟨S.stray.1, S.stray.1, id⟩
        · rw [← fi] at k1 k2 k3
          rw [e1]; exact ⟨S.stray.1, ⟨k1, k2⟩, k3⟩
      · rw [e1, keep f₁ fi]; exact S.stray
    · rw [kl, e1]
      by_cases fi : f₁ = i
      · refine S.link.imp_right fun ⟨h1, h2⟩ => ⟨?_, h2⟩
        rcases look with k | ⟨-, -, -, -, k⟩
        · rw [← fi] at k
          rw [k]; exact h1.imp_left fun h => ⟨h.1, h.1⟩
        · exact .inr k
      · rw [keep f₁ fi]; exact S.link
  · push Not at hk
    have mv : ∀ k, ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) k = partWay (plc r α c t k) (tgt r α c t k) s ∧ tgt r α c (t + 1) k = tgt r α c t k := fun k =>
      (D.one t k).resolve_right fun h => hk k h.1
    choose a a0 a1 ep et using mv
    have e2 : ∀ k, (plc r α c (t + 1) k).2 = (plc r α c t k).2 + a k * ((tgt r α c t k).2 - (plc r α c t k).2) := fun k => by rw [ep k]; rfl
    have rest : ∀ {k}, tgt r α c t k = plc r α c t k → plc r α c (t + 1) k = plc r α c t k ∧ tgt r α c (t + 1) k = plc r α c t k := fun {k} hk => by
      rw [ep k, et k, hk]; exact ⟨mix_self _ _, rfl⟩
    refine ⟨by rw [ep l, et l]; exact S.lead.mix D.b0 (a0 l) (a1 l), ⟨?_, by rw [et l']; exact S.side.2⟩, fun f hf h => ?_, S.half, ?_, ?_, ?_⟩
    · rw [ep l']; show 0 ≤ offs b' (_ + a l' * (_ - _))
      rw [offs_mix D.b0']; exact Settle.le_mix (a0 l') (a1 l') S.side.1 S.side.2
    · obtain ⟨h1, h2⟩ := S.rest f hf h
      obtain ⟨h3, h4⟩ := rest h1
      rw [h3, h4]; exact ⟨rfl, h2⟩
    · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := S.stray
      rw [et f₁, e2 f₁]
      refine ⟨⟨Settle.le_mix (a0 _) (a1 _) h1 h3, Settle.mix_le (a0 _) (a1 _) h2 h4⟩, ⟨h3, h4⟩, fun k => ?_⟩
      rcases h1.eq_or_lt with h | h
      · exact h5 h.symm
      by_contra h6
      exact (SevenGoodForever.lt_mix (a0 f₁) (a1 f₁) h (lt_of_le_of_ne h3 (Ne.symm h6))).ne' k
    · rcases S.link with h | ⟨h1, h2⟩
      · left; rw [e2 f₁, h, S.stray.2.2 h]; ring
      right
      rw [et f₁, et l]
      refine ⟨?_, fun h => ?_⟩
      · rcases h1 with ⟨h3, h4⟩ | h3
        · left; exact ⟨by rw [e2 f₁, h3, h4]; ring, h4⟩
        · right; rw [e2 l]; exact SevenLastBadInside.mix_lt (a0 l) (a1 l) h3 (h2 h3)
      · by_contra h3
        have h3 := not_lt.1 h3
        have h4 : H ≤ (plc r α c t l).2 := not_lt.1 fun h => absurd (h2 h) (not_lt.2 h3)
        rw [e2 l] at h
        exact absurd h (not_lt.2 (Settle.le_mix (a0 l) (a1 l) h4 h3))
    · rw [(rest (S.rest m hm mf).1).1]; exact S.low

/-- All followers on their rows: this lasts. -/
theorem Beside.firm_next (S : Beside r α c b b' l l' m f₁ H t) (D : Duo r α c e b b' l l') (F : Firm r α c H t) : Firm r α c H (t + 1) := fun f hf => by
  have h0 : (plc r α c t f).2 = rowOf w.1.col H f := sub_eq_zero.1 (F f hf)
  have h1 : (tgt r α c t f).2 = rowOf w.1.col H f := by
    by_cases k : f = f₁
    · rw [k] at h0 ⊢; exact S.stray.2.2 h0
    · rw [(S.rest f hf k).1]; exact h0
  refine sub_eq_zero.2 ?_
  rcases D.one t f with ⟨β, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1]; show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) = _
    rw [h0, h1]; ring
  · rw [e1]; exact h0

/-! ## 6. `l'` leaves `(b', H)` on its base column -/

/-- **`Held` gives `Beside`**, if the old target of `l'` is not inside. -/
theorem beside_of_held (S : Held r α c b' H e l' m P t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (P0 : 0 ≤ offs b' P.1) : ∃ f₁, Beside r α c b b' l l' m f₁ H t := by
  have tm := S.team
  have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (by rw [h]; exact (D.lead' t).2))
  have back : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fo r α c f := fun hf => D.inner 0 (inner_of tm hf)
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have nl : ∀ {f}, Fo r α c f → f ≠ l' := fun hf => ne_of tm (fo hf) (D.lead' t)
  have ne : ∀ β p, Leads (plc r α c t) β p → ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col p := fun β p hp f hf => by
    rw [lead_col D K.apart hp]; exact K.apart.2 f (back hf)
  have side : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1 := ⟨by rw [S.place, offs_base D.b0'], by rw [S.aim]; exact P0⟩
  have ray : ∀ {f s}, InHalf r α c b f → 0 ≤ s → s ≤ 1 → Disc b H (signalFor w.1.col (plc r α c 0) b H f) (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s) := fun {f s} hf s0 s1 => by
    have k := (sig_facts (H := H) D hf).2.2.2
    have e1 : offs b (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s).1 = s * offs b (signalFor w.1.col (plc r α c 0) b H f).1 := by
      show offs b (b + s * (_ - b)) = _
      rw [offs_mix D.b0, offs_base D.b0]; ring
    have e2 : H - (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s).2 = s * (H - (signalFor w.1.col (plc r α c 0) b H f).2) := by
      show H - (H + s * (_ - H)) = _; ring
    have e3 : offs b (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s).1 ^ 2 + (H - (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s).2) ^ 2 = s ^ 2 / 9 := by
      rw [e1, e2]; linear_combination s ^ 2 * k
    refine ⟨by rw [e3]; nlinarith, fun h => ?_⟩
    rw [e3] at h
    obtain rfl : s = 1 := by nlinarith
    exact onWay_one _ _ _
  rcases S.order.1 with ⟨Sv, -⟩ | F
  · obtain ⟨f₁, hf, ho, s, s', s0, s1, s0', s1', ex, ey, -, down⟩ := Sv.lead b l (D.lead t)
    have hf' : InHalf r α c b f₁ := ⟨back hf, by rw [← D.column t (back hf)]; exact ho⟩
    rw [Function.update_of_ne ll] at ey
    have sf := sig_facts (H := H) D hf'
    have still : ∀ {f}, Fo r α c f → (tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)) ∨ (f₁ = f ∧ plc r α c t l = signalFor w.1.col (plc r α c 0) b H f₁) := fun {f} hg => by
      rcases rest_or_called S.order ne (fo hg) with h | ⟨β, p, hp, og, hs⟩
      · rw [Function.update_of_ne (nl hg)] at h; exact .inl h
      rcases D.third hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at og hs hp <;> rw [e2] at hs
      · obtain ⟨-, k⟩ := tm.signal_inj (D.lead t).1 hf ho (fo hg) og s0 s1 (by rw [← ex]; exact hs)
        exact .inr ⟨k, by rw [hs, ← k, sig_eq D hf'.1]⟩
      · exact absurd hs (no_signal_home tm D.even hp.1 S.place (fo hg) og)
    rw [sig_eq D hf'.1] at ex ey
    have rl := rowOf_le w.1.col H f₁
    have below : ∀ {u : ℝ}, 0 ≤ u → ((onWay b H (signalFor w.1.col (plc r α c 0) b H f₁) u).2 < H ↔ 0 < u) := fun {u} hu => by
      show H + u * (_ - H) < H ↔ _
      constructor
      · intro h
        refine lt_of_le_of_ne hu fun h0 => ?_
        rw [← h0] at h; simp at h
      · intro h; nlinarith [sf.2.1]
    refine ⟨f₁, .inr (.inl ⟨by rw [ex]; exact ray hf' s0 s1, by rw [ey]; exact ray hf' s0' s1'⟩), side, fun f h1 h2 => (still h1).resolve_right fun h => h2 h.1.symm, hf', ?_, ?_, S.level⟩
    · have h1 := (Sv.foll f₁ hf).2
      rw [Function.update_of_ne (nl hf'.1)] at h1
      rcases h1 with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3, -⟩
      · rw [h1, h2]; exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩, id⟩
      · rw [h1, h2]; exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, id⟩
      · exact ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩, fun h => le_antisymm (h2.trans h.le) h1⟩
    · by_cases h0 : (plc r α c t f₁).2 = rowOf w.1.col H f₁
      · exact .inl h0
      right
      have ss : s ≤ s' := not_lt.1 fun h => h0 (down h)
      refine ⟨?_, fun h => ?_⟩
      · rcases still hf'.1 with ⟨h1, h2⟩ | ⟨-, h1⟩
        · left; have h2 := h2.resolve_right h0; exact ⟨h2, by rw [h1]; exact h2⟩
        · right; rw [h1]; exact sf.2.1
      · rw [ex, below s0] at h
        rw [ey, below s0']; exact h.trans_le ss
  · have rows : ∀ {f}, Fo r α c f → tgt r α c t f = plc r α c t f ∧ (plc r α c t f).2 = rowOf w.1.col H f := fun {f} hf => by
      have x0 : gap w.1.col (plc r α c t) H f = 0 := by
        by_contra hn
        obtain ⟨β, q, hq, hc, -⟩ := F.back f (fo hf) hn
        exact ne β q hq f (fo hf) hc.2.1
      have y0 : gap w.1.col (Function.update (tgt r α c t) l' (b', H)) H f = 0 := by
        by_contra hn
        obtain ⟨β, q, hq, hc, -⟩ := F.out f (fo hf) hn
        exact ne β q hq f (fo hf) hc.2.1
      unfold gap at x0 y0
      rw [Function.update_of_ne (nl hf)] at y0
      exact ⟨Prod.ext (tgt_line D hf) (by linarith), by linarith⟩
    have mk : ∀ {f₁}, InHalf r α c b f₁ → Lane b H (signalFor w.1.col (plc r α c 0) b H f₁) (plc r α c t l) (tgt r α c t l) → Beside r α c b b' l l' m f₁ H t := fun {f₁} hf₁ hL => by
      obtain ⟨h1, h2⟩ := rows hf₁.1
      have rl := rowOf_le w.1.col H f₁
      refine ⟨hL, side, fun f hf _ => ⟨(rows hf).1, .inr (rows hf).2⟩, hf₁, ?_, .inl h2, S.level⟩
      rw [h1, h2]; exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, id⟩
    have lead := F.lead b l (D.lead t)
    unfold LeadDone LeadWaits LeadMoves LeadHome at lead
    rw [Function.update_of_ne ll] at lead
    rcases lead with ⟨⟨f, hf, hc⟩, -⟩ | ⟨h1, h2⟩ | ⟨-, -, -, -, -, f, hc, -⟩ | ⟨-, ⟨f, hf, ho, s, s', s0', ss, s1, ex, ey⟩ | ⟨-, h1, h2, -⟩⟩
    · exact absurd hc (ne b l (D.lead t) f hf)
    · exact ⟨g, mk K.mg (.inl (by rw [h2, h1, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩))⟩
    · exact absurd hc.2.1 (ne b l (D.lead t) f hc.1)
    · have hf' : InHalf r α c b f := ⟨back hf, by rw [← D.column t (back hf)]; exact ho⟩
      rw [sig_eq D hf'.1] at ex ey
      exact ⟨f, mk hf' (.inr (.inl ⟨by rw [ex]; exact ray hf' (s0'.trans ss) s1, by rw [ey]; exact ray hf' s0' (ss.trans s1)⟩))⟩
    · exact ⟨g, mk K.mg (.inl (by rw [h1, h2, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩))⟩

/-- **One event**: `l'` stays at `(b', H)` and the rest stays in order, or `l'` is on its way to `P`, and the state is `Beside`. -/
theorem held_leaves (S : Held r α c b' H e l' m P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g) (P1 : P.1 = b') (P2 : P.2 ≠ H) :
    Held r α c b' H e l' m P (t + 1) ∨ ∃ f₁, Beside r α c b b' l l' m f₁ H (t + 1) ∧ ∃ a, 0 < a ∧ a ≤ 1 ∧ (plc r α c (t + 1) l').2 = H + a * (P.2 - H) ∧ tgt r α c (t + 1) l' = P := by
  have D := O.duo
  have tm := S.team
  have ml : m ≠ l' := ne_of tm (D.inner t hm).foll (D.lead' t)
  have om : InHalf r α c b' m := (half_or D hm).resolve_left fun h => cm (K.half m h)
  have tj := (S.rests D K.apart).1 m hm om.2
  by_cases hk : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hk
    obtain ⟨e0, e1, hT⟩ := D.look hi
    have il : i ≠ l' := by
      rintro rfl
      rw [S.aim, S.place] at e0
      exact P2 (congrArg Prod.snd e0)
    have keep : ∀ k, k ≠ i → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
      rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd (looks_same h'.1 hi) hk
    refine .inl ⟨by rw [e1]; exact S.place, by rw [keep l' il.symm]; exact S.aim, by rw [e1]; exact tm, ?_, by rw [e1]; exact S.level⟩
    have := look_order tm S.order hT (by rw [Function.update_of_ne il]; exact e0)
    rw [e1]
    convert this using 1
    funext k
    by_cases k1 : k = l'
    · subst k1; rw [Function.update_self, Function.update_of_ne il.symm, Function.update_self]
    · rw [Function.update_of_ne k1]
      by_cases k2 : k = i
      · subst k2; rw [Function.update_self]
      · rw [Function.update_of_ne k2, Function.update_of_ne k1, keep k k2]
  · push Not at hk
    have mv : ∀ k, ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) k = partWay (plc r α c t k) (tgt r α c t k) s ∧ tgt r α c (t + 1) k = tgt r α c t k := fun k =>
      (D.one t k).resolve_right fun h => hk k h.1
    choose a a0 a1 ep et using mv
    by_cases h0 : a l' = 0
    · left
      obtain ⟨st, so⟩ := Service.inOrder_stop tm S.order (s := a) fun k => ⟨a0 k, a1 k⟩
      have pl : plc r α c (t + 1) l' = (b', H) := by
        rw [ep l', h0, S.place]
        exact Prod.ext (by show b' + 0 * (_ - b') = b'; ring) (by show H + 0 * (_ - H) = H; ring)
      have eX : (fun k => partWay (plc r α c t k) (Function.update (tgt r α c t) l' (b', H) k) (a k)) = plc r α c (t + 1) := by
        funext k
        by_cases k1 : k = l'
        · subst k1; rw [Function.update_self, S.place, mix_self, pl]
        · rw [Function.update_of_ne k1, ← ep k]
      rw [eX] at st so
      exact ⟨pl, by rw [et l']; exact S.aim, st, by rw [show tgt r α c (t + 1) = tgt r α c t from funext et]; exact so, by rw [ep m, tj, mix_self]; exact S.level⟩
    · right
      obtain ⟨f₁, Q⟩ := beside_of_held S D K (by rw [P1, offs_base D.b0'])
      exact ⟨f₁, Q.next O ht K hm cm fun p hp => absurd hp (hk p), a l', lt_of_le_of_ne (a0 l') (Ne.symm h0), a1 l', by rw [ep l', S.aim, S.place]; rfl, by rw [et l']; exact S.aim⟩

/-! ## 7. `l'` above `H` -/

/-- `l'` is outside, or above `H`, with its place and its target. -/
def Above (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∨ (H < (plc r α c t l').2 ∧ H < (tgt r α c t l').2)

/-- No leader has a good view while `l'` is outside or above `H`. -/
theorem Beside.above_blind (S : Beside r α c b b' l l' m f₁ H t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g) (A : Above r α c b' H l' t)
    (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := fun hS => by
  rcases A with h | h
  · exact absurd h.1 (not_lt.2 (in_of_snd D hS).2)
  · exact absurd (S.good_view D K hm cm (.inl h.1.ne') hp hS).2.2.2.2 (not_le.2 h.1)

theorem Beside.above_next (S : Beside r α c b b' l l' m f₁ H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g)
    (A : Above r α c b' H l' t) : Above r α c b' H l' (t + 1) := by
  have D := O.duo
  have hH := S.no_home D K hm cm
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · unfold Above
    rw [e2, e1]
    refine A.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨SevenGoodForever.lt_mix b0 b1 h.1 h.2, h.2⟩
    show 0 < offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']; exact SevenGoodForever.lt_mix b0 b1 h.1 h.2
  · have hS := S.above_blind D K hm cm A (D.lead' t)
    unfold Above
    rw [e1]
    rcases S.side.1.lt_or_eq with k | k
    · exact .inl ⟨k, (lt_min (by norm_num) k).trans_le (D.bad_mono hl ⟨hH, hS⟩).1⟩
    · have hx := (A.resolve_left fun h => h.1.ne k).1
      obtain ⟨W, ⟨-, hW⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by rw [← k]; norm_num) hH (O.no_wait ht) hS
      have h1 := hW m (D.inner t hm)
      have h2 := rowOf_le w.1.col H m
      have h4 := S.low
      have h6 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      rcases h with h | ⟨h, -, -⟩ | ⟨-, -, h⟩
      · linarith
      · exact .inr ⟨hx, by rw [h]; exact hx⟩
      · linarith

theorem Beside.rest_m (S : Beside r α c b b' l l' m f₁ H t) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g) :
    (plc r α c t m).2 = rowOf w.1.col H m ∧ (tgt r α c t m).2 = rowOf w.1.col H m := by
  rw [(S.rest m hm fun h => cm (by rw [h]; exact K.half f₁ S.half)).1]; exact ⟨S.low, S.low⟩

/-- **`l'` above `H`: the start is over in time**, since no leader has a good view again. -/
theorem Beside.above_ends (S : Beside r α c b b' l l' m f₁ H s) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g) (A : Above r α c b' H l' s)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := O.duo
  have run : ∀ t, s ≤ t → t ≤ T → Beside r α c b b' l l' m f₁ H t ∧ Above r α c b' H l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨S, A⟩
    | succ t ht ih =>
      intro h
      obtain ⟨S, A⟩ := ih (by omega)
      refine ⟨S.next O (by omega) K hm cm fun p hp hS => ?_, S.above_next O (by omega) K hm cm A⟩
      rcases A with h | h
      · exact absurd h.1 (not_lt.2 (in_of_snd D hS).2)
      · exact .inl h.1.ne'
  exact SevenLastHomeAlone.blind_over (g := m) (y := rowOf w.1.col H m) (v := s) O hB hN hJ hm (fun τ a1 a2 => (run τ a1 a2).1.no_home D K hm cm)
    (fun τ a1 a2 _ => (run τ a1 a2).1.above_blind D K hm cm (run τ a1 a2).2 (D.lead' τ)) (fun τ a1 a2 => (run τ a1 a2).1.rest_m K hm cm) hE

/-! ## 8. `l'` below `H` -/

/-- `l'` is not above `H`; and it is below `H`, place and target, or all followers are on their rows. -/
def Under (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H) ∧ (((plc r α c t l').2 < H ∧ (tgt r α c t l').2 < H) ∨ Firm r α c H t)

theorem Under.good (U : Under r α c H l' t) : (plc r α c t l').2 ≠ H ∨ Firm r α c H t := U.2.imp_left fun h => h.1.ne

theorem Beside.under_next (S : Beside r α c b b' l l' m f₁ H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g)
    (U : Under r α c H l' t) : Under r α c H l' (t + 1) := by
  have D := O.duo
  have hH := S.no_home D K hm cm
  obtain ⟨⟨u1, u2⟩, u3⟩ := id U
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine ⟨?_, u3.imp (fun h => ?_) (S.firm_next D)⟩ <;> rw [e2, e1]
    · exact ⟨Settle.mix_le b0 b1 u1 u2, u2⟩
    · exact ⟨SevenLastBadInside.mix_lt b0 b1 h.1 h.2, h.2⟩
  · by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨F, R, R'⟩ := S.good_view D K hm cm U.good (D.lead' t) hS
      obtain ⟨s, s0, s1, ez⟩ := firm_go F O ht K.apart R R' hm hH (D.lead' t) hl
      refine ⟨?_, .inr (S.firm_next D F)⟩
      rw [e1, ez]; exact ⟨u1, Settle.mix_le s0 s1 u1 le_rfl⟩
    · have k := (D.bad_mono hl ⟨hH, hS⟩).2
      refine ⟨?_, u3.imp (fun h => ?_) (S.firm_next D)⟩ <;> rw [e1]
      · exact ⟨u1, k.trans u1⟩
      · exact ⟨h.1, k.trans_lt h.1⟩

/-- A way of `l` in a final phase: on its base column, or on one way of the service. -/
def Way (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (y z : ℝ × ℝ) : Prop :=
  (Range w b H y ∧ Range w b H z) ∨ ∃ f, InHalf r α c b f ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ y = onWay b H (signalFor w.1.col (plc r α c 0) b H f) s ∧
    z = onWay b H (signalFor w.1.col (plc r α c 0) b H f) s'

theorem Way.left {y z : ℝ × ℝ} (h : Way r α c b H y z) : Spot r α c b H y :=
  h.imp And.left fun ⟨f, hf, s, _, h1, _, h2, _⟩ => ⟨f, hf, s, h1.1, h1.2, h2⟩

theorem Way.right {y z : ℝ × ℝ} (h : Way r α c b H y z) : Spot r α c b H z :=
  h.imp And.right fun ⟨f, hf, _, s, _, h1, _, h2⟩ => ⟨f, hf, s, h1.1, h1.2, h2⟩

theorem Way.mix {y z : ℝ × ℝ} (h : Way r α c b H y z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Way r α c b H (partWay y z β) z := by
  rcases h with ⟨h1, h2⟩ | ⟨f, hf, s, s', ⟨s0, s1⟩, ⟨s2, s3⟩, rfl, rfl⟩
  · exact .inl ⟨h1.mix h2 b0 b1, h2⟩
  · exact .inr ⟨f, hf, _, s', ⟨Settle.le_mix b0 b1 s0 s2, Settle.mix_le b0 b1 s1 s3⟩, ⟨s2, s3⟩, mix_onWay _ _ _ _ _ _, rfl⟩

theorem range_top (w : SepWorld) (β H : ℝ) : Range w β H (β, H) :=
  ⟨rfl, by show row H _ ≤ H; unfold row; linarith [(Nat.cast_nonneg (palette w.1.col).card : (0 : ℝ) ≤ _)], le_rfl⟩

theorem Spot.home {y : ℝ × ℝ} (h : Spot r α c b H y) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Way r α c b H y (partWay y (b, H) β) := by
  rcases h with h | ⟨f, hf, s, s0, s1, rfl⟩
  · exact .inl ⟨h, h.mix (range_top w b H) b0 b1⟩
  · refine .inr ⟨f, hf, s, s + β * (0 - s), ⟨s0, s1⟩, ⟨Settle.le_mix b0 b1 s0 le_rfl, Settle.mix_le b0 b1 s1 zero_le_one⟩, rfl, ?_⟩
    rw [← mix_onWay, onWay_zero]

/-- **All followers on their rows, `l` on a way of the final phase, `l'` in its range**, places and targets: the start is over in time. -/
theorem Beside.calm_ends (S : Beside r α c b b' l l' m f₁ H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g) (F : Firm r α c H s)
    (R : Way r α c b H (plc r α c s l) (tgt r α c s l)) (R' : Range w b' H (plc r α c s l') ∧ Range w b' H (tgt r α c s l')) (hE : r.EpochsBetween (43 * SevenStartEnds.size δ w.1) s T) : False := by
  have D := O.duo
  have all : ∀ t, s ≤ t → t ≤ T → (Beside r α c b b' l l' m f₁ H t ∧ Firm r α c H t) ∧ Way r α c b H (plc r α c t l) (tgt r α c t l) ∧ Range w b' H (plc r α c t l') ∧ Range w b' H (tgt r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨⟨S, F⟩, R, R'⟩
    | succ t ht ih =>
      intro h
      obtain ⟨⟨S, F⟩, h1, h3, h4⟩ := ih (by omega)
      have hH := S.no_home D K hm cm
      refine ⟨⟨S.next O (by omega) K hm cm fun _ _ _ => .inr F, S.firm_next D F⟩, ?_, ?_⟩
      · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]; exact h1.mix b0 b1
        · obtain ⟨u, u0, u1, ez⟩ := firm_go F O (by omega) K.apart h1.left h3 hm hH (D.lead t) hl
          rw [e1, ez]; exact h1.left.home u0 u1
      · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]; exact ⟨h3.mix h4 b0 b1, h4⟩
        · obtain ⟨u, u0, u1, ez⟩ := firm_go F O (by omega) K.apart h1.left h3 hm hH (D.lead' t) hl
          rw [e1, ez]; exact ⟨h3, h3.mix (range_top w b' H) u0 u1⟩
  obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame hE
    (fun q τ m1 m2 hL => SevenMixed.Duo.sees_iff.2 (.inr (by
      obtain ⟨hl, ⟨β, hp⟩, -⟩ := hL
      obtain ⟨⟨-, F⟩, h1, h3, -⟩ := all τ m1 m2.le
      exact (firm_sees F D K.apart h1.left h3 hp).2)))
    (fun τ m1 m2 β p hp => by
      obtain ⟨-, h1, h3, h4⟩ := all τ m1 m2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨not_out D.b0 (h1.left.inside D), not_out D.b0 (h1.right.inside D)⟩
      · exact ⟨not_out D.b0' (by rw [h3.1, offs_base D.b0']), not_out D.b0' (by rw [h4.1, offs_base D.b0'])⟩)
    (fun τ m1 m2 β p hp hl => by
      obtain ⟨⟨-, F⟩, h1, h3, -⟩ := all τ m1 m2.le
      exact ⟨_, mem_palette _ l, H, (firm_sees F D K.apart h1.left h3 hp).1⟩)
  exact O.opn x hx hO

/-- The epochs of `Beside.under_ends`; `S` is `SevenStartEnds.size`. -/
def underEpochs (J N S : ℕ) : ℕ := (J + (N + 2 + 1) + 1) + ((1 + (J + (N + 2 + 1) + 1)) + 43 * S)

/-- **`l'` below `H`: the start is over in time.** -/
theorem Beside.under_ends (S : Beside r α c b b' l l' m f₁ H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g)
    (U : Under r α c H l' s) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (underEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  have run : ∀ t, s ≤ t → t ≤ T → Beside r α c b b' l l' m f₁ H t ∧ Under r α c H l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨S, U⟩
    | succ t ht ih =>
      intro h
      obtain ⟨S, U⟩ := ih (by omega)
      exact ⟨S.next O (by omega) K hm cm fun _ _ _ => U.good, S.under_next O (by omega) K hm cm U⟩
  unfold underEpochs at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have T₁T := epochs_le E₂
  -- `l` has a good view
  obtain ⟨v, v1, v2, hl, hS⟩ : ∃ v, s ≤ v ∧ v ≤ T₁ ∧ r.Looks v l ∧ Snd w.1.col (plc r α c v) l := by
    by_contra hn
    push Not at hn
    exact SevenLastHomeAlone.blind_over (g := m) (y := rowOf w.1.col H m) (v := s) (O.mono T₁T).symm hB.symm hN hJ hm (fun τ a1 a2 => (run τ a1 (by omega)).1.no_home D K hm cm) hn
      (fun τ a1 a2 => (run τ a1 (by omega)).1.rest_m K hm cm) E₁
  obtain ⟨Sv, Uv⟩ := run v v1 (by omega)
  obtain ⟨F, R, R'⟩ := Sv.good_view D K hm cm Uv.good (D.lead v) hS
  have E₂ := epochs_earlier v2 E₂
  by_cases Rt : Range w b' H (tgt r α c v l')
  · refine Sv.calm_ends O n8 K hm cm F ?_ ⟨R', Rt⟩ (epochs_fewer E₂ (by omega))
    have := R.home (β := 0) le_rfl zero_le_one
    rw [show partWay (plc r α c v l) (b, H) 0 = plc r α c v l by unfold partWay; simp] at this
    rw [(D.look hl).1]; exact this
  -- the target of `l'` is out of range
  obtain ⟨u, ⟨u', E, hu⟩, E₂⟩ := epochs_add 1 (epochs_fewer E₂ (show 1 + (J + (N + 2 + 1) + 1) ≤ _ by omega))
  have hu : u' ≤ u := hu
  have huT := epochs_le E₂
  obtain ⟨x, x1, x2, -, x3, x4⟩ := SevenLooseCut.next_look D E l'
  have key : ∀ t, x ≤ t → t ≤ T → (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∨
      ((plc r α c t l').2 < row H (palette w.1.col).card ∧ (tgt r α c t l').2 < row H (palette w.1.col).card) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      rw [x3, x4]
      by_contra h
      simp only [and_self, not_or, not_lt] at h
      exact Rt ⟨offs_inj D.b0' ((le_antisymm h.1 Sv.side.2).trans (offs_base D.b0').symm), h.2, Uv.1.2⟩
    | succ t ht ih =>
      intro h
      have h1 := ih (by omega)
      obtain ⟨St, Ut⟩ := run t (by omega) (by omega)
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2, e1]
        refine h1.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨SevenLastBadInside.mix_lt b0 b1 h.1 h.2, h.2⟩
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']; exact SevenGoodForever.lt_mix b0 b1 h.1 h.2
      · rw [e1]
        have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
          have R := (St.good_view D K hm cm Ut.good (D.lead' t) hS).2.2
          rcases h1 with h | h
          · exact absurd h.1 (not_lt.2 (by rw [R.1, offs_base D.b0']))
          · exact absurd h.1 (not_lt.2 R.2.1)
        obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨St.no_home D K hm cm, hS⟩
        exact h1.imp (fun h => ⟨h.1, (lt_min (by norm_num) h.1).trans_le m1⟩) fun h => ⟨h.1, m2.trans_lt h.1⟩
  refine SevenLastHomeAlone.blind_over (g := m) (y := rowOf w.1.col H m) (v := x) O hB hN hJ hm (fun τ a1 a2 => (run τ (by omega) a2).1.no_home D K hm cm) (fun τ a1 a2 _ hS => ?_)
    (fun τ a1 a2 => (run τ (by omega) a2).1.rest_m K hm cm) (epochs_earlier (by omega) E₂)
  obtain ⟨St, Ut⟩ := run τ (by omega) a2
  have R := (St.good_view D K hm cm Ut.good (D.lead' τ) hS).2.2
  rcases key τ a1 a2 with h | h
  · exact absurd h.1 (not_lt.2 (by rw [R.1, offs_base D.b0']))
  · exact absurd h.1 (not_lt.2 R.2.1)

/-- The epochs of `held_ends`. -/
def columnEpochs (J N S : ℕ) : ℕ := 1 + underEpochs J N S

/-- **`l'` at `(b', H)` with an old target straight above or below**, everything else in order: the start is over in time. -/
theorem held_ends (S : Held r α c b' H e l' m P s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (hm : Fo r α c m) (cm : w.1.col m ≠ w.1.col g) (P1 : P.1 = b') (P2 : P.2 ≠ H)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (columnEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  unfold columnEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → t ≤ T → Held r α c b' H e l' m P t ∨ ∃ τ f₁, s ≤ τ ∧ τ ≤ t ∧ Beside r α c b b' l l' m f₁ H τ ∧ ∃ a, 0 < a ∧ a ≤ 1 ∧ (plc r α c τ l').2 = H + a * (P.2 - H) ∧ tgt r α c τ l' = P := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with h1 | ⟨τ, f₁, h1, h2, h3⟩
      · exact (held_leaves h1 O (by omega) K hm cm P1 P2).imp_right fun ⟨f₁, h⟩ => ⟨t + 1, f₁, by omega, le_rfl, h⟩
      · exact .inr ⟨τ, f₁, h1, by omega, h3⟩
  rcases all x x1 (by omega) with h | ⟨τ, f₁, h1, h2, Q, a, a0, a1, h3, h4⟩
  · have := h.place
    rw [x3, S.aim] at this
    exact P2 (congrArg Prod.snd this)
  have hE := epochs_earlier (show τ ≤ u by omega) hE
  rcases lt_or_gt_of_ne P2 with k | k
  · have h5 : (plc r α c τ l').2 < H := by rw [h3]; nlinarith
    have h6 : (tgt r α c τ l').2 < H := by rw [h4]; exact k
    exact Q.under_ends O n8 K hm cm ⟨⟨h5.le, h6.le⟩, .inl ⟨h5, h6⟩⟩ hB hN hJ hE
  · exact Q.above_ends O K hm cm (.inr ⟨by rw [h3]; nlinarith, by rw [h4]; exact k⟩) hB hN hJ (epochs_fewer hE (by unfold underEpochs; omega))

/-! ## 9. Case (C) of `Stale` -/

/-- **Case (C) of `Stale`**, as it stands there: `l'` is exactly at `(b', H)` with an old target straight below, or straight above by at most `κ + 1/2` (`κ` colours), while each follower of its half rests on `H` or on its own row under `H`. -/
def Column (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t l' = (b', H) ∧ (tgt r α c t l').1 = b' ∧ ((tgt r α c t l').2 < H ∨ (H < (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ H + (palette w.1.col).card + 1 / 2))) ∧
    ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)

/-- **What is left of `Stale`, a condition on one state**: (F) a follower of the half of `l'` has an old target that does not fit the service; or (I) `l'` has an old target, and its place or this target is inside. -/
structure Skewed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stale : Stale r α c b b' l l' H t
  why : (∃ f, Fo r α c f ∧ Own b' (plc r α c 0 f).1 ∧ ¬ Fits r α c b' H l' t f) ∨
    (tgt r α c t l' ≠ plc r α c t l' ∧ (offs b' (plc r α c t l').1 < 0 ∨ offs b' (tgt r α c t l').1 < 0))

/-- **A state of case (C) is not `Skewed`**: these states are taken out. -/
theorem Column.not_skewed (C : Column r α c b' H l' t) (hb : b' ≠ 0) : ¬ Skewed r α c b b' l l' H t := by
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := C
  rintro ⟨-, ⟨f, hf, ho, h⟩ | ⟨-, h | h⟩⟩
  · exact h (.inl (h3 f hf ho).1)
  · rw [h1, offs_base hb] at h; exact lt_irrefl _ h
  · rw [h2, offs_base hb] at h; exact lt_irrefl _ h

/-- **At `Stale` of case (C) all but the target of `l'` is in order.** -/
theorem held_of_column (S : Stale r α c b b' l l' H t) (C : Column r α c b' H l' t) (D : Duo r α c e b b' l l') : ∃ g Z m, Stand r α c b l l' g H Z ∧ Fo r α c m ∧ w.1.col m ≠ w.1.col g ∧
    Held r α c b' H e l' m (tgt r α c t l') t := by
  obtain ⟨⟨g, Z, K, A⟩, -, ⟨p1, p2⟩, -⟩ := id S.again
  obtain ⟨m, hm, cm⟩ := K.low
  obtain ⟨⟨pl', -, -⟩, rest⟩ := C
  have tm := SevenLastMono.team_in D (by rw [p1, offs_base D.b0]) S.lead
  refine ⟨g, Z, m, K, hm, cm, pl', rfl, tm, ?_, ?_⟩
  · have ey : Function.update (tgt r α c t) l' (b', H) = plc r α c t := by
      funext k
      by_cases k1 : k = l'
      · rw [k1, Function.update_self, pl']
      rw [Function.update_of_ne k1]
      by_cases k2 : k = l
      · rw [k2, p1, p2]
      have hk := foll_of D k2 k1
      rcases half_or D hk with h | h
      · obtain ⟨h1, h2⟩ := A.rest k h
        exact Prod.ext (tgt_line D hk) (h2.trans h1.symm)
      · exact (rest k hk h.2).1
    rw [ey]
    exact ⟨.inl S.serve, SevenSeenService.serve_notLow tm S.serve.1⟩
  · have om := (half_or D hm).resolve_left fun h => cm (K.half m h)
    exact (rest m hm om.2).2.resolve_left fun h => by linarith [(A.down m hm).1, K.below hm cm]

/-- **Case (C) of `Stale` ends the start**, target above or below. -/
theorem column_ends (S : Stale r α c b b' l l' H s) (C : Column r α c b' H l' s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (columnEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  obtain ⟨g, Z, m, K, hm, cm, Q⟩ := held_of_column S C O.duo
  exact held_ends Q O n8 K hm cm C.1.2.1 (C.1.2.2.elim ne_of_lt fun h => h.1.ne') hB hN hJ hE

/-- **At `Stale` of case (C) the start is not over yet**: `column_ends` takes out states that no earlier theorem ends at once. -/
theorem column_not_over (S : Stale r α c b b' l l' H t) (C : Column r α c b' H l' t) (D : Duo r α c e b b' l l') : ¬ Over r α c t := by
  obtain ⟨g, Z, m, K, hm, cm, Q⟩ := held_of_column S C D
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    obtain ⟨g, Z, K, A⟩ := S.again.state
    exact A.no_home D K
  have tm := Q.team
  have p1 := S.again.place.1
  obtain ⟨⟨pl', t1, t2⟩, -⟩ := C
  have t2 : (tgt r α c t l').2 ≠ H := t2.elim ne_of_lt fun h => h.1.ne'
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  rintro (h | h | ⟨H', h, -⟩)
  · obtain ⟨-, -, Ξ, ⟨Sv, -⟩ | F, -⟩ := (Service.clean_iff D.n5 D.two w.2.2.2).1 h
    · obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, -⟩ := Sv.lead b' l' (D.lead' t)
      change plc r α c t l' = onWay b' Ξ (signalFor w.1.col (plc r α c t) b' Ξ f) s at ex
      change tgt r α c t l' = onWay b' Ξ (signalFor w.1.col (plc r α c t) b' Ξ f) s' at ey
      have z := (tm.way_facts (col := w.1.col) (Ξ := Ξ) (D.lead' t).1 hf ho s0 s1).2.2.2.2.2.1 (by rw [← ex, pl'])
      have z' := (tm.way_facts (col := w.1.col) (Ξ := Ξ) (D.lead' t).1 hf ho s0' s1').2.2.2.2.2.1 (by rw [← ey, t1])
      rw [z, onWay_zero, pl'] at ex
      rw [z', onWay_zero] at ey
      exact t2 (by rw [ey]; exact (congrArg Prod.snd ex).symm)
    · have rows : ∀ {f}, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col Ξ f := fun {f} hf => by
        by_contra hn
        obtain ⟨β, q, hq, hc, -⟩ := F.back f (fo hf) (sub_ne_zero.2 hn)
        exact K.apart.2 f hf (hc.2.1.trans (lead_col D K.apart hq))
      have h1 := rows hm
      rw [Q.level] at h1
      obtain ⟨g', Z', K', A'⟩ := S.again.state
      have h2 := rows K'.mg.1
      rw [(A'.rest g' K'.mg).1] at h2
      have := rk_one g'
      unfold rowOf row at h1 h2
      linarith
  · have := (h b l (D.lead t)).1.1
    change offs b (plc r α c t l).1 = 2 / 5 at this
    rw [p1, offs_base D.b0] at this; norm_num at this
  · exact hH (SevenMixed.home_x.1 ⟨H', h⟩)

/-- **`Stale` is over in time, or it is `Skewed`, at the same time.** -/
theorem stale_skewed (S : Stale r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (columnEpochs J N (SevenStartEnds.size δ w.1)) s T) : Skewed r α c b b' l l' H s := by
  rcases S.why with h | h | h
  · exact ⟨S, .inl h⟩
  · exact ⟨S, .inr h⟩
  · exact (column_ends S h O n8 hB hN hJ hE).elim

/-! ## 10. The residual of case B -/

/-- **What is left of `OutStale`**: the same with `Skewed` in place of `Stale`. -/
structure OutSkewed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  called : OutCalled r α c b b' l l' X t T
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, SevenLastHomeOutBack.Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      ¬ Mixed r α c b ∧ ∃ H τ x v, (u < τ ∧ τ ≤ x ∧ x ≤ v ∧ v ≤ σ) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H x ∧ Lift r α c b b' l l' H v ∧ Skewed r α c b b' l l' H σ)

/-- **`OutSkewed` implies `OutStale`**, at the same times. -/
theorem OutSkewed.outStale (h : OutSkewed r α c b b' l l' X t T) : OutStale r α c b b' l l' X t T := by
  obtain ⟨h0, u, σ, hh, hu, h4 | ⟨hM, H, τ, x, v, hv, F, S, L, R⟩⟩ := h
  · exact ⟨h0, u, σ, hh, hu, .inl h4⟩
  · exact ⟨h0, u, σ, hh, hu, .inr ⟨hM, H, τ, x, v, hv, F, S, L, R.stale⟩⟩

/-- `OutStale` up to `T₁`, and some more epochs: over in time or `OutSkewed`. -/
theorem skewed_of_stale (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : OutStale r α c b b' l l' X t T₁) (hE : r.EpochsBetween (columnEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : OutSkewed r α c b b' l l' X t T := by
  have TT := epochs_le hE
  have called : OutCalled r α c b b' l l' X t T := by
    obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, h4 | ⟨H₀, a1, a2, τ₀, a3, a4, a5⟩⟩ := h.called.back
    · exact ⟨h.called.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩
    · exact ⟨h.called.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inr ⟨H₀, a1, a2, τ₀, a3, a4.trans TT, a5⟩⟩
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, h4 | ⟨hM, H, τ, x, v, hv, F, S, L, R⟩⟩ := h.back
  · exact ⟨called, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩
  · exact ⟨called, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inr ⟨hM, H, τ, x, v, hv, F, S, L, stale_skewed R O n8 hB hN hJ (epochs_earlier h3 hE)⟩⟩

/-- The epochs of `over_or_outSkewed`. -/
def allSkewedEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := allStaleEpochs n κ ρ B J N S + columnEpochs J N S

/-- **`OutLeft` at the first last step is over in time or `OutSkewed`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outSkewed (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (allSkewedEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutSkewed r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  unfold allSkewedEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_outStale D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (skewed_of_stale ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutSkewed`, or `InLess` as it is. -/
def HomeSkewed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutSkewed r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- `HomeSkewed` implies `HomeStale`, the residual of `SevenLastHomeOutRegained.lean`. -/
theorem HomeSkewed.homeStale (h : HomeSkewed r α c b b' l l' t T) : HomeStale r α c b b' l l' t T :=
  let ⟨X, R, h⟩ := h
  ⟨X, R, h.imp_left OutSkewed.outStale⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeSkewed` for one of the leaders. -/
theorem over_or_homeSkewed (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (allSkewedEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeSkewed r α c b b' l l' t T ∨ HomeSkewed r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold allSkewedEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeStale D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, .inl (skewed_of_stale O n8 hB hN hJ h hE₂)⟩)
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact .inr (.inr ⟨X, R, .inl (skewed_of_stale O.symm n8 hB.symm hN hJ h hE₂)⟩)
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end time
end SevenLastHomeOutStale
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
