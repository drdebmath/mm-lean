module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCrossing

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Spoilt`

Hub task 7883, after 7874 (`SevenLastHomeOutCrossing.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: case (iii) of `Spoilt`, the homecoming, is closed as a case; the cases (i) and (iv) get smaller, and (ii) a little.  What is left is
`Stain`, a condition on one state that is contained in `Spoilt` (`Stain.spoilt`).

A **homecoming** (`HomeX`) on `H` is a state with all followers on `H` and each leader on its *home line*, which goes from its *end* `(b, H)` on the base column up to `2/5` outside with the slope `1/4`, not both at their ends.  A leader is *outside* if it is off
its base column on the side away from the followers.  An *old target* is one from a look before the present state.  A *good view* (`Snd`) is a view of a service or of a final phase.  *Mostly*: every follower rests on `H` (`Near`; the only follower of its colour
may be up to `1/4` off), or it is in the half of `l` and was called down (`Sent`).  `Spoilt`: *Mostly*, and one of
(i) `l'` rests at its end, looks, and has the good view of a service on `H`, while another robot has an old target; (ii) `l'` rests at its end, and a robot reads a final phase while a follower is not `Near` `H`; (iii) `l'` rests at its end, and there is a
homecoming on `H` while a follower has a target off `H`; (iv) `l'` goes down (`Sinking`), `l` is above `H` or has a target above `H`, and a follower gets a new target or does not rest on `H`.

## Results

1. **Case (iii) is closed** (`homecoming_stain`): from a homecoming on `H` with `l'` at rest at its end and *Mostly*, the start is over in time, or `Lift` with the leaders exchanged (known from `SevenLastHomeOutHalfway.lean`), or a later `Stain`; and `Stain` has
   no homecoming among its cases.  It is not proved that the start is over from (iii) without `Lift` and `Stain`.
2. **Case (iv) gets smaller** (`sinking_off`, `sinking_stain`): if `l'` goes down, the start is over in time, whatever `l` does, unless a final phase is read beside a follower that is not `Near` `H`.  Then `l'` is on its base column and `l` is not outside.  If `l`, place
   and target, is not above `H` at this time, the start is over in time or `Lift` comes.  So of (iv) only this reading with `l` above `H` is left; a call by a signal alone, or a follower off `H` alone, is not enough.
3. **Case (i) gets smaller** (`rest_view`, `fit_over`): if the places and the targets fit the service on `H` (`Serve` and `Ord`), the state is clean and the start is over.  Left is the case that they do not fit.  Whether that occurs is open.
   The gain is small: `rest_view` gives `Stain` at the same time, so while the start is not over every state of (i) with two colours is a state of `Stain`; only states that are already over are taken out.
4. **Case (ii)**: `l` is not outside (`Off`; `final_off`, `mostly_step`); and if the half of `l'` has followers of two colours, the reader is a follower of this half, not a leader (`reading_of`).  The same holds for the reading in 2.
5. **`rest_stain`**: `l'` rests at its end and *Mostly*, nothing is asked of `l`: over in time, or `Lift`, or `Stain`.  So it is from `Spoilt` (`spoilt_stain`) and from `Inside` (`inside_stain`).
6. **The residual** (`over_or_homeStain`, for case B with both leaders home): over in time, or `HomeStain`: `HomeSpoilt` with `Stain` in place of `Spoilt`.  `HomeStain` is contained in `HomeSpoilt` (`HomeStain.homeSpoilt`).

## Why

* **At a homecoming with `l'` at its end `l` is outside**, on its home line, and its target is `Past` this line, or further in on the line (`SevenLastHomeOutBack.kinds_home`).  In the first case `gone_ends` ends the start.
* **While `l` is outside** no follower is called and no view is good.  A bad look of `l` from its line has a target `Past` the line, or `l` stays (`look_out`).  A bad look of `l'` from its end sends it out, and the start ends (`past_out`), or down, which is case (iv).
  So `l` stays on its line, and `l'` at its end (`homing_stain`).  If this lasts for two epochs, all followers rest after the first one, and at the look of `l'` in the second one there is a homecoming with all targets on `H`: `home_ends` ends the start.
* **Else `l` comes exactly to its end** `(b, H)`.  From then on `l` is not above `H`, place and target (`Under.next`), and so there is no homecoming on `H` any more: `l` would have to be outside, where the home line is above `H` (`Under.no_home`).  Hence only a good
  view of `l'`, a final reading, or a bad look of `l'` can end the epoch (`under_stain`).
* **If `l'` goes down**, it is below `H` after one epoch.  Then a service is not seen, since `l'` would have to be at its height, which is not under the followers on `H` (`low_view`); there is no homecoming; and three followers of the half of `l'` hold `H`.  So `l'` is
  blind and `SevenLastHomeAlone.blind_over` ends the start, unless a final phase is read.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is `n8 : 8 ≤ n`.
*Two colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Mostly* is `F : Mostly`.  *Home'* is `hr`
(`l'` rests at `(b', H)`).  *Not inside* is `h0` (`l'` is not inside).  `hE` gives the number of epochs in the last column.  "`Lift` or `Stain`" stands for: at some `τ` between the time of the hypotheses and `T`; since the run is open up to `T`, this means over in time, or one
of the two.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeStain`** | Duo, Eight, Bounds, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeStain` for one of the two leaders; `allEpochs` |
| `HomeStain.homeSpoilt`; `OutStain.outSpoilt`; `StainLeft.left`; **`Stain.spoilt`** | `h`, the smaller residual | PROVED: the residual of 7874, at the same times |
| `outStain_of`; `stainLeft_of` | Open (no `ht`), Eight, Low, `h : OutSpoilt` up to `σ`; `h : SevenLastHomeOutCrossing.Left` up to `σ`; `hE` from `σ` on | PROVED: `OutStain`; `StainLeft`; `stainEpochs` |
| **`spoilt_stain`** | `h : Spoilt`, Open (no `ht`), Eight, Low, `hE` | PROVED: `Lift` or `Stain`; `stainEpochs` |
| `inside_stain` | `h : Inside`, Open (no `ht`), Eight, Low, `hE` | PROVED: `Lift` or `Stain`; `keepEpochs + stainEpochs` |
| **`rest_stain`** | Mostly, Home', Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Lift` or `Stain`; `stainEpochs` |
| **`homecoming_stain`** (case (iii)) | `hH : HomeX`, Mostly, Home', Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Lift` or `Stain`; `homingEpochs` |
| `homing_stain` | `A : Along` (`l` is on its home line for `H`, with its target further in on it or at its place), Mostly, Home', Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Lift` or `Stain`; `homingEpochs` |
| `under_stain` | `U : Under` (`l` is not above `H`, place and target), Mostly, Home', Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Lift` or `Stain`; `1 + badEpochs` |
| `Under.next`; `Under.no_home` | `U : Under`, Mostly, Home', Open (no `ht`), Eight, Two colours, `no : ¬ Off`; `U`, Duo, `hp` (`l'` is at its end) | PROVED, one event; one state |
| **`sinking_stain`** (case (iv)) | `S : Sinking`, Mostly, Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Lift` or `Stain`; `goneEpochs + (servedEpochs + keptEpochs)` |
| **`sinking_off`** | `S : Sinking`, Mostly, Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Off` at some `τ`, with Mostly, `Sinking` and `l'` on its base column; `goneEpochs` |
| `rest_or_home` | `K0`, `next` (a condition `K` that lasts), Mostly, Home', Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Lift` or `Stain`, or a homecoming on `H` with Mostly, Home' and `K`; `1 + badEpochs` |
| `rest_bad` | Mostly at `t` (`F`) and at `t + 1` (`F'`), Home', Open (no `ht`), Eight, Two colours, `hl`, `hH`, `hS` (`l'` looks, no homecoming, no good view), Low, `hE` from `t + 1` on | PROVED: `Lift` or `Stain`; `badEpochs` |
| **`rest_view`** (case (i)) | Mostly, Home', Open, Eight, Two colours, `hl`, `hS` (`l'` looks and has a good view) | PROVED: `Stain` at `t`, one state |
| `fit_over` | Duo, `tm : Team`, `S : Serve`, `Od : Ord` (places and targets fit a service) | PROVED: over, one state |
| `low_view` | Mostly, Duo, Eight, Two colours, Not inside, `low` (`l'` is below `H`), `hp`, `hl`, `hS` (a leader looks and has a good view) | PROVED: `Off`, and `l'` is on its base column, one state |
| `sinking_step` | `S : Sinking`, Duo, `hg`, `gH` (a follower on `H`), `no` (`l'` has no good view below `H`) | PROVED, one event |
| `mostly_step` | Mostly, Open, Eight, Two colours, Not inside, `no` (not `Off`, if `l'` is on its base column) | PROVED, one event |
| `final_off` | Duo, Eight, Two colours, `hp`, `hl`, `hS`, `ha`, `hF` (a leader looks, has a good view, and it is final) | PROVED: `Off`, one state |
| `reading_of`; `no_two` | Mostly, Duo, Eight, Two colours; `R : Reads`; for `no_two` `h2 : TwoIn` and `h` (the followers of the half of `l'` are within `1/4` of their rows) | PROVED: `Reading`; contradiction; one state |
| `Reading.reads` | `h : Reading` | PROVED |
| `Off`, `Reading`, `Stain`, `Under`, `StainLeft`, `OutStain`, `HomeStain`, `badEpochs`, `homingEpochs`, `stainEpochs`, `allEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `mostly_step` and `sinking_step` follow the proofs of `Mostly.next` and `Sinking.next` of
`SevenLastHomeOutCrossing.lean` under weaker hypotheses; that accepted file is not changed.

**Not covered here.**

* **`Stain`**, its three cases, two colours or more.  Nothing is proved from it on; neither a run with it is given, nor a proof that there is none:
  * (i) `l'` looks from its end with the good view of a service on `H`, and the places and targets do not fit this service;
  * (ii) `l'` rests at its end, and a final phase is read beside a follower that is not `Near` `H`;
  * (iv) `l'` goes down, `l` is above `H` with its place or its target, and a final phase is read beside a follower that is not `Near` `H`.
  So items (1) and (3) of the task are not closed.  `Stain` is contained in `Spoilt`; that it is strictly smaller is not proved as a statement.  `Stain` comes at the time of `Spoilt` or later.
* **`Lift`** with the leaders exchanged, only if the leaders share a colour that no follower has.  It is taken over from `SevenLastHomeOutHalfway.lean`; the later result on it (`SevenLastHomeOutLift.lean`) is not joined here.
* **`Rising`**, and **a false start** (`SomeFalse`, `Falsely`), in `StainLeft` and `OutStain` only: taken over from `SevenLastHomeOutArrived.lean` and `SevenLastHomeOutBack.lean` as they are; the later results on them are not joined here.
* **`OldFoll`, an old target of a follower**, taken over from `SevenLastHomeOutCalled.lean` as it is.
* Whether `OutStain` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is.  If the targets of both leaders are off their base columns, `HomeStain` is stated for one only.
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

namespace SevenLastHomeOutSpoilt

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo Line)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues one_hue)
open SevenLastHomeOutBack (Past Falsely edge_of_line gone_ends goneEpochs kinds_home look_home look_out)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt Trio trio_ex Along)
open SevenLastHomeOutArrived (Inside Rising)
open SevenLastHomeOutInside (keepEpochs inside_one)
open SevenLastHomeOutFalse (Sent servedEpochs)
open SevenLastHomeOutHalfway (Lift keptEpochs)
open SevenLastHomeOutMeets (TwoIn)
open SevenLastHomeOutFoll (Out rests_after)
open SevenLastHomeOutCrossing (Mostly Sinking Spoilt spoiltEpochs look_mostly mostly_of past_out bad_end served_lift home_ends OutSpoilt HomeSpoilt)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j p : Fin w.1.n}
  {s t u σ T N J τ : ℕ} {H B X Z β : ℝ}

/-! ## 1. A final phase is read beside a follower off `H` -/

/-- **A robot reads a final phase while `l` is not outside and a follower is not `Near` `H`.** -/
def Off (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  offs b (plc r α c t l).1 ≤ 0 ∧ (∃ Z, Reads r α c t Z) ∧ ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f

/-- **Who reads a final phase**: a follower that gets a new target, and it is in the half of `l'` if this half has two colours; or a leader, and then the half of `l'` has one colour only. -/
def Reading (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (t : ℕ) : Prop :=
  ∃ Z, (∃ i a, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a Z ∧ (TwoIn r α c b' → Own b' (plc r α c 0 i).1)) ∨
    (¬ TwoIn r α c b' ∧ ∃ β p a, Leads (plc r α c t) β p ∧ r.Looks t p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z)

theorem Reading.reads (h : Reading r α c b' t) : ∃ Z, Reads r α c t Z := by
  obtain ⟨Z, ⟨i, a, h1, h2, -⟩ | ⟨-, h⟩⟩ := h
  exacts [⟨Z, .inl ⟨i, a, h1, h2⟩⟩, ⟨Z, .inr h⟩]

/-- Two colours in the half of `l'` cannot be within `1/4` of their rows, as three followers of this half hold `H`. -/
theorem no_two (F : Mostly r α c b H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (h2 : TwoIn r α c b')
    (h : ∀ j, Fo r α c j → Own b' (plc r α c 0 j).1 → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4) : False := by
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have gH := (F.holds D hu C).1.1
  have one : ∀ j, Fo r α c j → Own b' (plc r α c 0 j).1 → w.1.col j = w.1.col g := fun j hj ho =>
    one_hue (h j hj ho) (h g C.foll.1 C.own.1) (by rw [gH]; exact (F.near D hj ho).1.1)
  obtain ⟨f, f', ⟨h1, h3⟩, ⟨h4, h5⟩, ne⟩ := h2
  exact ne ((one f h1 h3).trans (one f' h4 h5).symm)

theorem reading_of (F : Mostly r α c b H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (R : Reads r α c t Z) : Reading r α c b' t := by
  refine ⟨Z, ?_⟩
  rcases R with ⟨i, a, hc, V⟩ | ⟨β, p, a, hp, hl, ha, hF⟩
  · refine .inl ⟨i, a, hc, V, fun h2 => by_contra fun ho => no_two (Z := Z) F D n8 hu h2 fun j hj oj => ?_⟩
    exact (V.others j (fun h => ho (h ▸ oj)) (D.inner t hj).foll).1
  · exact .inr ⟨fun h2 => no_two (Z := Z) F D n8 hu h2 fun j hj _ => SevenLastHomeOutFalse.gap_final D hp hF hj, β, p, a, hp, hl, ha, hF⟩

/-- A final view of a leader, with a good view, is beside a follower that is not `Near` `H`. -/
theorem final_off {a : Fin w.1.m} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p)
    (ha : a ∈ palette w.1.col) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : Off r α c b l H t := by
  refine ⟨(SevenLastHomeOld.in_of_snd D hS).1, ⟨Z, .inr ⟨β, p, a, hp, hl, ha, hF⟩⟩, ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨f, f', hf, hf', hc⟩ := id hu
  exact hc (one_hue (SevenLastHomeOutFalse.gap_final D hp hF hf) (SevenLastHomeOutFalse.gap_final D hp hF hf') (SevenLastHomeOutLess.Near.close D n8 hn hf hf' hc))

/-! ## 2. One event -/

/-- **One event keeps `Mostly` while `l'` is not inside**, unless a final phase is read beside a follower off `H`. -/
theorem mostly_step (F : Mostly r α c b H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (h0 : 0 ≤ offs b' (plc r α c t l').1)
    (no : (plc r α c t l').1 = b' → ¬ Off r α c b l H t) : Mostly r α c b H (t + 1) := by
  have D := O.duo
  intro j hj
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e1' : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
    unfold SevenLastHomeOutLess.Near Sent
    rw [e2, e1']
    rcases F j hj with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3, h4⟩
    · left
      refine ⟨⟨?_, h2⟩, fun h => ?_⟩
      · obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨a3, a4⟩ := abs_le.1 h2
        have := hull a1 a2 a3 a4 b0 b1
        rw [show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - H = ((plc r α c t j).2 - H) + β * (((tgt r α c t j).2 - H) - ((plc r α c t j).2 - H)) by ring]
        exact abs_le.2 this
      · obtain ⟨h4, h5⟩ := h3 h
        rw [h4, h5]; exact ⟨by ring, rfl⟩
    · right
      have k1 := mul_nonneg b0 (sub_nonneg.2 h2)
      have k2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)
      exact ⟨h1, by linarith, by linarith, fun h => by linarith [h4 h]⟩
  · by_cases out : Out r α c b b' l l' t
    · have h := out.still O ht hj hl
      unfold SevenLastHomeOutLess.Near Sent
      rw [e1, h]
      exact (F j hj).imp (fun k => ⟨⟨k.1.1, k.1.1⟩, fun k' => ⟨(k.2 k').1, (k.2 k').1⟩⟩) fun k => ⟨k.1, le_rfl, k.2.2⟩
    · unfold SevenLastHomeOutFoll.Out at out
      push Not at out
      have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm out.2 h0).trans (offs_base D.b0').symm)
      exact (look_mostly F O ht n8 hu home' hj hl).resolve_right fun h => no home' ⟨out.1, h⟩

/-- **A good view while `l'` is below `H`** is a final view beside a follower off `H`. -/
theorem low_view (F : Mostly r α c b H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (h0 : 0 ≤ offs b' (plc r α c t l').1) (low : (plc r α c t l').2 < H)
    (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p) : (plc r α c t l').1 = b' ∧ Off r α c b l H t := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  refine ⟨home', ?_⟩
  obtain ⟨a, ha, -, Y, hI | hF⟩ := id hS
  · exfalso
    have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    obtain ⟨g, k, q, C⟩ := trio_ex D n8
    have gH := (F.holds D hu C).1.1
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have hrow : rowOf w.1.col Y g ≤ Y := by unfold rowOf row; linarith
    have le : H ≤ Y := by rcases (Sv.foll g (D.inner t C.foll.1).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
    linarith
  · exact final_off D n8 hu hp hl hS ha hF

/-- **One event keeps `Sinking`**, if there is a follower on `H` and `l'` has no good view below `H`; and once `l'` is below `H`, it stays below. -/
theorem sinking_step (S : Sinking r α c b' l' H t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H)
    (no : r.Looks t l' → (plc r α c t l').2 < H → ¬ Snd w.1.col (plc r α c t) l') :
    Sinking r α c b' l' H (t + 1) ∧ ((plc r α c t l').2 < H → (plc r α c (t + 1) l').2 < H) := by
  obtain ⟨⟨p1, p2⟩, a1, a2⟩ := S
  unfold SevenLastHomeOutCrossing.Sinking
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have k1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    refine ⟨⟨⟨?_, ?_⟩, by rw [e2]; exact ⟨a1, a2⟩⟩, fun h => ?_⟩
    · rw [k1]; nlinarith [mul_nonneg b0 a1, mul_nonneg (sub_nonneg.2 b1) p1]
    · rw [k2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 a2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p2)]
    · rw [k2]; exact SevenLastBadInside.mix_lt b0 b1 h a2
  · rw [e0] at a2
    have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
      rintro ⟨H', hH⟩
      obtain rfl : H' = H := (hH.1 g (D.inner t hg)).symm.trans gH
      obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b' l' (D.lead' t)
      linarith
    obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, no hl a2⟩
    rw [e1]
    exact ⟨⟨⟨p1, p2⟩, (le_min (by norm_num) p1).trans m1, m2.trans_lt a2⟩, id⟩

/-! ## 3. Case (iv): `l'` goes down -/

/-- **`l'` goes down**: over in time, or a final phase is read beside a follower off `H`, with `l'` on its base column and `l` not outside.  Nothing is asked of `l`. -/
theorem sinking_off (S : Sinking r α c b' l' H s) (F : Mostly r α c b H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ Sinking r α c b' l' H τ ∧ (plc r α c τ l').1 = b' ∧ Off r α c b l H τ := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have fg := C.foll.1
  unfold SevenLastHomeOutBack.goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have step : ∀ {τ}, s ≤ τ → τ ≤ T → Mostly r α c b H τ → Sinking r α c b' l' H τ →
      Mostly r α c b H (τ + 1) ∧ Sinking r α c b' l' H (τ + 1) ∧ ((plc r α c τ l').2 < H → (plc r α c (τ + 1) l').2 < H) := fun {τ} h1 h2 F S =>
    ⟨mostly_step F O h2 n8 hu S.1.1 (no τ h1 h2 F S), sinking_step S D fg (F.holds D hu C).1.1 fun hl low hS => by
      obtain ⟨a1, a2⟩ := low_view F D n8 hu S.1.1 low (D.lead' τ) hl hS
      exact no τ h1 h2 F S a1 a2⟩
  have run : ∀ τ, s ≤ τ → τ ≤ T → Mostly r α c b H τ ∧ Sinking r α c b' l' H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨F, S⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨F, S⟩ := ih (by omega)
      exact ⟨(step hτ (by omega) F S).1, (step hτ (by omega) F S).2.1⟩
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ l').2 < H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact S.2.2
    | succ τ hτ ih =>
      intro a
      obtain ⟨F, S⟩ := run τ (by omega) (by omega)
      exact (step (by omega) (by omega) F S).2.2 (ih (by omega))
  refine SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) O hB hN hJ fg ?_ ?_ (fun τ a1 a2 => ((run τ (by omega) a2).1.holds D hu C).1) (epochs_earlier (by omega) hE)
  · rintro τ a1 a2 ⟨H', hH⟩
    obtain rfl : H' = H := (hH.1 g (D.inner τ fg)).symm.trans ((run τ (by omega) a2).1.holds D hu C).1.1
    obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b' l' (D.lead' τ)
    linarith [low τ a1 a2]
  · intro τ a1 a2 hl hS
    obtain ⟨F, S⟩ := run τ (by omega) a2
    obtain ⟨h1, h2⟩ := low_view F D n8 hu S.1.1 (low τ a1 a2) (D.lead' τ) hl hS
    exact no τ (by omega) a2 F S h1 h2

/-- **What is left of `Spoilt`, a condition on the state and the event at `t`**: every follower rests on `H` or was sent (`Mostly`), `l'` is on its base column and not above `H`, `l` is not outside.  Either `l'` rests exactly at its end, and
(i) it looks and has the good view of a service on `H`, and the old targets do not fit this service; or (ii) a robot reads a final phase (`Reading`) while a follower is not `Near` `H`.  Or (iv) `l'` goes down, `l` is above `H` with its place
or its target, and a robot reads a final phase (`Reading`) while a follower is not `Near` `H`. -/
structure Stain (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  hues : Hues r α c
  foll : Mostly r α c b H t
  base : (plc r α c t l').1 = b' ∧ (plc r α c t l').2 ≤ H
  lead : offs b (plc r α c t l).1 ≤ 0
  why : ((plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) ∧
      ((r.Looks t l' ∧ Snd w.1.col (plc r α c t) l' ∧ (Serve w.1.col (plc r α c t) (plc r α c t) H ∧ Ord w.1.col (plc r α c t) (plc r α c t) H) ∧
          ¬ (Serve w.1.col (plc r α c t) (tgt r α c t) H ∧ Ord w.1.col (plc r α c t) (tgt r α c t) H)) ∨
        (Reading r α c b' t ∧ ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f))) ∨
    (Sinking r α c b' l' H t ∧ (H < (plc r α c t l).2 ∨ H < (tgt r α c t l).2) ∧ Reading r α c b' t ∧ ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f)

/-- **`Stain` is contained in `Spoilt`**, at the same time. -/
theorem Stain.spoilt (h : Stain r α c b b' l l' H t) : Spoilt r α c b b' l l' H t := by
  refine ⟨h.hues, h.foll, h.base, ?_⟩
  rcases h.why with ⟨hr, ⟨h1, h2, ⟨h3, h4⟩, h5⟩ | ⟨h1, h2⟩⟩ | ⟨S, hi, -, f, hf, hn⟩
  · refine .inl ⟨hr, .inl ⟨h1, h2, h3, ?_⟩⟩
    by_contra st
    push Not at st
    have hy : tgt r α c t = plc r α c t := funext fun j => by
      by_cases hj : j = l'
      · rw [hj]; exact hr.2.trans hr.1.symm
      · exact st j hj
    exact h5 (by rw [hy]; exact ⟨h3, h4⟩)
  · exact .inl ⟨hr, .inr (.inl ⟨h1.reads, h2⟩)⟩
  · refine .inr ⟨S, hi, .inr ⟨f, hf, fun ⟨a1, a2⟩ => hn ⟨?_, fun _ => ⟨a1, a2⟩⟩⟩⟩
    rw [a1, a2, sub_self, abs_zero]; norm_num

/-- **Case (iv)**: over in time, or `Lift`, or a `Stain` of the kind (iv). -/
theorem sinking_stain (S : Sinking r α c b' l' H s) (F : Mostly r α c b H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (goneEpochs J N + (servedEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1))) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ) := by
  have D := O.duo
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h2 := epochs_le hE₂
  obtain ⟨τ, a1, a2, F, S, home', o, ⟨Z, R⟩, hn⟩ := sinking_off S F (O.mono (t := T₁) h2) n8 hu hB hN hJ hE₁
  by_cases h : (plc r α c τ l).2 ≤ H ∧ (tgt r α c τ l).2 ≤ H
  · obtain ⟨u, c1, c2, h⟩ := served_lift ⟨F, S.1, S.2, h⟩ O n8 hu hB hN hJ C (epochs_earlier a2 hE₂)
    exact ⟨u, a1.trans c1, c2, .inl h⟩
  · have hi : H < (plc r α c τ l).2 ∨ H < (tgt r α c τ l).2 := by
      rcases not_and_or.1 h with h | h
      exacts [.inl (not_le.1 h), .inr (not_le.1 h)]
    exact ⟨τ, a1, a2.trans h2, .inr ⟨hu, F, ⟨home', S.1.2⟩, o, .inr ⟨S, hi, reading_of F D n8 hu R, hn⟩⟩⟩

/-! ## 4. `l'` rests at its end and looks -/

/-- A service whose places and targets fit is a clean state: the start is over. -/
theorem fit_over (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (S : Serve w.1.col (plc r α c t) (tgt r α c t) X) (Od : Ord w.1.col (plc r α c t) (tgt r α c t) X) : Over r α c t :=
  .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun _ _ hp => tm.lead_near hp, X, .inl ⟨S, Od⟩, SevenSeenService.serve_notLow tm S⟩)

/-- **Case (i)**: a good view of `l'` from its end is a `Stain`. -/
theorem rest_view (F : Mostly r α c b H t) (hr : plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') : Stain r α c b b' l l' H t := by
  have D := O.duo
  have base : (plc r α c t l').1 = b' ∧ (plc r α c t l').2 ≤ H := by rw [hr.1]; exact ⟨rfl, le_rfl⟩
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  refine ⟨hu, F, base, z, .inl ⟨hr, ?_⟩⟩
  obtain ⟨a, ha, -, Y, hI | hF⟩ := id hS
  · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) base.1).1
    rw [hr.1] at top
    have top : H = Y := top
    subst top
    exact .inl ⟨hl, hS, SevenSeenService.serve_of tm (D.lead' t) hI, fun h => O.opn t ht (fit_over D tm h.1 h.2)⟩
  · obtain ⟨-, ⟨Z, R⟩, hn⟩ := final_off (H := H) D n8 hu (D.lead' t) hl hS ha hF
    exact .inr ⟨reading_of F D n8 hu R, hn⟩

/-- The epochs of `rest_bad`. -/
def badEpochs (J N S : ℕ) : ℕ := (1 + goneEpochs J N) + (servedEpochs J N + keptEpochs J N S)

/-- **A bad look of `l'` from its end**: over in time, or `Lift`, or `Stain`. -/
theorem rest_bad (F : Mostly r α c b H t) (F' : Mostly r α c b H (t + 1)) (hr : plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (badEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : ∃ τ, t ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ) := by
  have D := O.duo
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have tT := epochs_le hE
  unfold badEpochs at hE
  obtain ⟨p', h | h⟩ := bad_end O (by omega) hl hH hS C.foll.1 (F.holds D hu C).1.1 hr.1
  · exact (past_out C (F'.holds D hu C) p' h O hB hN hJ (epochs_fewer hE (by omega))).elim
  · obtain ⟨x, x1, x2, h⟩ := sinking_stain h F' O n8 hu hB hN hJ (epochs_fewer hE (by omega))
    exact ⟨x, by omega, x2, h⟩

/-- **`l'` rests at its end for one epoch**: over in time, or `Lift`, or `Stain`, or `l'` looks at a homecoming on `H`.  `K` is any condition that lasts until then. -/
theorem rest_or_home (K : ℕ → Prop) (F : Mostly r α c b H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (K0 : K s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (next : ∀ τ, s ≤ τ → τ ≤ T → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → ¬ Off r α c b l H τ → K τ → K (τ + 1)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + badEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ)) ∨
      ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∧ HomeX (plc r α c τ) H ∧ K τ := by
  have D := O.duo
  by_contra no
  rw [not_or] at no
  obtain ⟨no, nh⟩ := no
  push Not at no
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have off : ∀ {τ}, s ≤ τ → τ ≤ T → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → ¬ Off r α c b l H τ := fun {τ} h1 h2 F hr ⟨o, ⟨Z, R⟩, hn⟩ =>
    (no τ h1 h2).2 ⟨hu, F, by rw [hr.1]; exact ⟨rfl, le_rfl⟩, o, .inl ⟨hr, .inr ⟨reading_of F D n8 hu R, hn⟩⟩⟩
  have still : ∀ {τ}, s ≤ τ → τ ≤ T → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → Mostly r α c b H (τ + 1) := fun {τ} h1 h2 F hr =>
    mostly_step F O h2 n8 hu (by rw [hr.1]; exact (offs_base D.b0').ge) fun _ => off h1 h2 F hr
  have quiet : ∀ {τ}, s ≤ τ → τ < u → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → K τ → ¬ r.Looks τ l' := fun {τ} h1 h2 F hr k hl => by
    have hH : ¬ ∃ H, HomeX (plc r α c τ) H := by
      rintro ⟨H', hH⟩
      obtain rfl : H' = H := (hH.1 g (D.inner τ C.foll.1)).symm.trans (F.holds D hu C).1.1
      exact nh ⟨τ, h1, by omega, F, hr, hH, k⟩
    have hS : ¬ Snd w.1.col (plc r α c τ) l' := fun hS => (no τ h1 (by omega)).2 (rest_view F hr O (by omega) n8 hu hl hS)
    obtain ⟨x, x1, x2, h⟩ := rest_bad F (still h1 (by omega) F hr) hr O n8 hu hl hH hS hB hN hJ (epochs_earlier (by omega) hE)
    exact h.elim (no x (by omega) x2).1 (no x (by omega) x2).2
  have run : ∀ τ, s ≤ τ → τ ≤ u → Mostly r α c b H τ ∧ (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∧ K τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨F, hr, K0⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨F, hr, k⟩ := ih (by omega)
      refine ⟨still hτ (by omega) F hr, ?_, next τ hτ (by omega) F hr (off hτ (by omega) F hr) k⟩
      rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2, hr.1, hr.2]
        exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
      · exact absurd hl (quiet hτ (by omega) F hr k)
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨F', hr', k'⟩ := run v v1 (by omega)
  exact quiet v1 (by omega) F' hr' k' vl

/-! ## 5. Case (iii): a homecoming on `H` while a follower has a target off `H` -/

/-- `l` is not above `H`, place and target. -/
def Under (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop := (plc r α c t l).2 ≤ H ∧ (tgt r α c t l).2 ≤ H

/-- **With `l` not above `H` and `l'` at its end there is no homecoming on `H`**: `l` would be outside on its home line, and so above `H`. -/
theorem Under.no_home (U : Under r α c l H t) (D : Duo r α c e b b' l l') (hp : plc r α c t l' = (b', H)) : ¬ HomeX (plc r α c t) H := fun hH => by
  obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b l (D.lead t)
  obtain ⟨β, p, hp', ne⟩ := hH.2.2
  rcases D.third hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne (offs_inj D.b0 ((le_antisymm (by linarith [U.1]) h1).trans (offs_base D.b0).symm))
  · exact ne (by rw [hp])

/-- **One event keeps `Under`** while `l'` rests at its end. -/
theorem Under.next (U : Under r α c l H t) (F : Mostly r α c b H t) (hr : plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (no : ¬ Off r α c b l H t) : Under r α c l H (t + 1) := by
  have D := O.duo
  obtain ⟨p1, p2⟩ := id U
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have k2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
    refine ⟨?_, by rw [e2]; exact p2⟩
    rw [k2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)]
  · refine ⟨by rw [e1]; exact p1, ?_⟩
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
      have tm := SevenLastMono.team_in D z z'
      obtain ⟨a, ha, -, Y, hI | hF⟩ := id hS
      · have top := (SevenLastHomeOutRest.serve_top tm (D.lead t) hI (D.lead' t) (by rw [hr.1])).1
        rw [hr.1] at top
        have top : H = Y := top
        rw [top]
        exact (SevenLastMono.service_target tm D.even (D.lead t) hT hI fun ⟨a, ha, X, hX⟩ => no (final_off D n8 hu (D.lead t) hl hS ha hX)).2
      · exact absurd (final_off D n8 hu (D.lead t) hl hS ha hF) no
    · obtain ⟨g, k, q, C⟩ := trio_ex D n8
      have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
        rintro ⟨H', hH⟩
        obtain rfl : H' = H := (hH.1 g (D.inner t C.foll.1)).symm.trans (F.holds D hu C).1.1
        exact U.no_home D hr.1 hH
      exact (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans p1

/-- **`l'` rests at its end and `l` is not above `H`**: over in time, or `Lift`, or `Stain`. -/
theorem under_stain (U : Under r α c l H s) (F : Mostly r α c b H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + badEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ) := by
  rcases rest_or_home (Under r α c l H) F hr U O n8 hu (fun τ _ _ F hr no U => U.next F hr O n8 hu no) hB hN hJ hE with h | ⟨τ, -, -, -, hr, hH, U⟩
  · exact h
  · exact absurd hH (U.no_home O.duo hr.1)

/-- The epochs of `homing_stain`. -/
def homingEpochs (J N S : ℕ) : ℕ := 1 + (1 + (1 + badEpochs J N S))

/-- **`l'` rests at its end and `l` is on its home line for `H` with its target**, on the way in: over in time, or `Lift`, or `Stain`.  The followers may have any targets that `Mostly` allows. -/
theorem homing_stain (A : Along b H (plc r α c s l) (tgt r α c s l)) (F : Mostly r α c b H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (O : Opn r α c e b b' l l' T)
    (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (homingEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ) := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have fg := C.foll.1
  unfold homingEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  obtain ⟨v, ⟨v', E₂, hv'⟩, hE⟩ := epochs_add 1 hE
  have hv' : v' ≤ v := hv'
  have vT := epochs_le hE
  have uv : u ≤ v' := by
    obtain ⟨x, x1, x2, -⟩ := SevenLooseCut.next_look D E₂ l'
    omega
  have su : s ≤ u' := by
    obtain ⟨x, x1, x2, -⟩ := SevenLooseCut.next_look D E l'
    omega
  -- as long as `l` is on its home line, it is outside
  have pos : ∀ {τ}, s ≤ τ → τ ≤ v → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → Along b H (plc r α c τ l) (tgt r α c τ l) → 0 < offs b (plc r α c τ l).1 :=
      fun {τ} h1 h2 F hr A => by
    by_contra h
    obtain ⟨⟨⟨a1, -⟩, a2⟩, ⟨⟨a3, -⟩, a4⟩, a5⟩ := A
    obtain ⟨x, x1, x2, h⟩ := under_stain ⟨by linarith, by linarith⟩ F hr O n8 hu hB hN hJ (epochs_earlier h2 hE)
    exact h.elim (no x (by omega) x2).1 (no x (by omega) x2).2
  have step : ∀ {τ}, s ≤ τ → τ < v → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → Along b H (plc r α c τ l) (tgt r α c τ l) →
      Mostly r α c b H (τ + 1) ∧ (plc r α c (τ + 1) l' = (b', H) ∧ tgt r α c (τ + 1) l' = (b', H)) ∧ Along b H (plc r α c (τ + 1) l) (tgt r α c (τ + 1) l) ∧
        (r.Looks τ l' → HomeX (plc r α c τ) H) := fun {τ} h1 h2 F hr A => by
    have o := pos h1 h2.le F hr A
    have out : Out r α c b b' l l' τ := .inl o
    have gH := (F.holds D hu C).1.1
    have F' : Mostly r α c b H (τ + 1) := mostly_step F O (by omega) n8 hu (by rw [hr.1]; exact (offs_base D.b0').ge) fun _ h => absurd h.1 (not_le.2 o)
    have same : ∀ {H'}, HomeX (plc r α c τ) H' → H' = H := fun hH => (hH.1 g (D.inner τ fg)).symm.trans gH
    have looks : r.Looks τ l' → HomeX (plc r α c τ) H := fun hl => by
      by_contra hn
      have hH : ¬ ∃ H, HomeX (plc r α c τ) H := fun ⟨H', hH⟩ => hn (same hH ▸ hH)
      obtain ⟨x, x1, x2, h⟩ := rest_bad F F' hr O n8 hu hl hH (out.blind D l') hB hN hJ (epochs_fewer (epochs_earlier (by omega) hE) (Nat.le_add_left _ _))
      exact h.elim (no x (by omega) x2).1 (no x (by omega) x2).2
    refine ⟨F', ?_, ?_, looks⟩
    · rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2, hr.1, hr.2]
        exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
      · obtain ⟨⟨⟨a1, -⟩, a2⟩, a3⟩ := look_home D hl (looks hl)
        rw [hr.1] at a3
        have a4 := le_antisymm (a3.trans (offs_base D.b0').le) a1
        exact ⟨by rw [e1]; exact hr.1, Prod.ext (offs_inj D.b0' (a4.trans (offs_base D.b0').symm)) (by rw [a2, a4]; ring)⟩
    · obtain ⟨A1, A2, A3⟩ := A
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        refine ⟨A1.mix D.b0 A2 b0 b1, A2, ?_⟩
        have e3 : offs b (partWay (plc r α c τ l) (tgt r α c τ l) β).1 = offs b (plc r α c τ l).1 + β * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := offs_mix D.b0 _ _ _
        rw [e3]
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 A3)]
      · by_cases hH : HomeX (plc r α c τ) H
        · obtain ⟨a1, a2⟩ := look_home D.symm hl hH
          rw [e1]; exact ⟨A1, a1, a2⟩
        · have ed := edge_of_line A1 o
          rcases look_out O.symm (by omega) hl (fun ⟨H', h⟩ => hH (same h ▸ h)) (out.blind D l) fg gH o.le ed.2 with h | ⟨-, -, h⟩
          · exact (gone_ends O.symm hB.symm hN hJ (by rw [e1]; exact ed) h fg (F'.holds D hu C).1 (epochs_fewer (epochs_earlier (by omega) hE) (by unfold badEpochs SevenLastHomeOutBack.goneEpochs; omega))).elim
          · rw [e1, h o]; exact ⟨A1, A1, le_rfl⟩
  have run : ∀ τ, s ≤ τ → τ ≤ v → Mostly r α c b H τ ∧ (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∧ Along b H (plc r α c τ l) (tgt r α c τ l) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨F, hr, A⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨F, hr, A⟩ := ih (by omega)
      obtain ⟨h1, h2, h3, -⟩ := step hτ (by omega) F hr A
      exact ⟨h1, h2, h3⟩
  have out : ∀ τ, s ≤ τ → τ ≤ v → Out r α c b b' l l' τ := fun τ h1 h2 => by
    obtain ⟨F, hr, A⟩ := run τ h1 h2
    exact .inl (pos h1 h2 F hr A)
  -- in the second epoch all followers rest, and `l'` looks
  obtain ⟨x, x1, x2, xl, -, -⟩ := SevenLooseCut.next_look D E₂ l'
  obtain ⟨F, hr, A⟩ := run x (by omega) (by omega)
  have hH := (step (by omega) (by omega) F hr A).2.2.2 xl
  refine home_ends O hB hN hJ hH (fun f hf => ?_) hr fg (epochs_fewer (epochs_earlier (by omega) hE) (by unfold badEpochs; omega))
  have h1 := rests_after O E (by omega) (fun y a1 a2 => out y a1 (by omega)) hf
  have h2 := (SevenLastHomeOutFoll.onWay O hf (s := u') x (by omega) (by omega) fun y a1 a2 => out y (by omega) (by omega)).rest h1
  exact (h2.2.trans h2.1.symm).trans (hH.1 f (D.inner x hf))

/-- **Case (iii)**: a homecoming on `H` with `l'` at rest at its end, every follower on `H` with any target that `Mostly` allows: over in time, or `Lift`, or `Stain`, which has no homecoming. -/
theorem homecoming_stain (hH : HomeX (plc r α c s) H) (F : Mostly r α c b H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (O : Opn r α c e b b' l l' T)
    (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (homingEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ) := by
  have D := O.duo
  have L := hH.2.1 b l (D.lead s)
  rcases kinds_home O.symm (epochs_le hE) hH with ⟨h1, h2⟩ | ⟨o, h⟩ | ⟨h, -⟩
  · exact homing_stain ⟨L, h1, h2⟩ F hr O n8 hu hB hN hJ hE
  · obtain ⟨g, k, q, C⟩ := trio_ex D n8
    exact (gone_ends O.symm hB.symm hN hJ (edge_of_line L o) h C.foll.1 (F.holds D hu C).1 (epochs_fewer hE (by unfold homingEpochs badEpochs SevenLastHomeOutBack.goneEpochs; omega))).elim
  · obtain ⟨β, p, hp, ne⟩ := hH.2.2
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (by rw [h]) ne
    · exact absurd (by rw [hr.1]) ne

/-! ## 6. The residual -/

/-- The epochs of `rest_stain`. -/
def stainEpochs (J N S : ℕ) : ℕ := (1 + badEpochs J N S) + homingEpochs J N S

/-- **`l'` rests at its end, every follower rests on `H` or was sent**, two colours or more: over in time, or `Lift`, or `Stain`.  Nothing is asked of `l`, nor of its target. -/
theorem rest_stain (F : Mostly r α c b H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (stainEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ) := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h2 := epochs_le hE₂
  rcases rest_or_home (fun _ => True) F hr trivial (O.mono (t := T₁) h2) n8 hu (fun _ _ _ _ _ _ _ => trivial) hB hN hJ hE₁ with ⟨τ, a1, a2, h⟩ | ⟨τ, a1, a2, F, hr, hH, -⟩
  · exact ⟨τ, a1, a2.trans h2, h⟩
  · obtain ⟨x, x1, x2, h⟩ := homecoming_stain hH F hr O n8 hu hB hN hJ (epochs_earlier a2 hE₂)
    exact ⟨x, a1.trans x1, x2, h⟩

/-- **From `Spoilt` on**: over in time, or `Lift`, or `Stain`. -/
theorem spoilt_stain (h : Spoilt r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (stainEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ) := by
  rcases h.why with ⟨hr, -⟩ | ⟨S, -⟩
  · exact rest_stain h.foll hr O n8 h.hues hB hN hJ hE
  · exact sinking_stain S h.foll O n8 h.hues hB hN hJ (epochs_fewer hE (by unfold stainEpochs homingEpochs badEpochs; omega))

/-- **From `Inside` on, any colours**: over in time, or `Lift`, or `Stain`. -/
theorem inside_stain (h : Inside r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (keepEpochs J N + stainEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ) := by
  by_cases hu : Hues r α c
  · exact rest_stain (mostly_of h.foll) h.home O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_left _ _))
  · exact (inside_one h O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_right _ _))).elim

/-- **What is left after a homecoming with all followers at rest**: `SevenLastHomeOutCrossing.Left` with `Stain` in place of `Spoilt`. -/
def StainLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Stain r α c b b' l l' H τ)

theorem StainLeft.left (h : StainLeft r α c b b' l l' H s T) : SevenLastHomeOutCrossing.Left r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Stain.spoilt⟩

theorem stainLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutCrossing.Left r α c b b' l l' H s σ)
    (hE : r.EpochsBetween (stainEpochs J N (SevenStartEnds.size δ w.1)) σ T) : StainLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · obtain ⟨x, x1, x2, x3⟩ := spoilt_stain h3 O n8 hB hN hJ (epochs_earlier h2 hE)
    exact .inr ⟨x, h1.trans x1, x2, .inr x3⟩

/-- **`OutSpoilt` with `Stain` in place of `Spoilt`.** -/
structure OutStain (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ StainLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutStain` is contained in `OutSpoilt`.** -/
theorem OutStain.outSpoilt (h : OutStain r α c b b' l l' X t T) : OutSpoilt r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

/-- `OutSpoilt` up to `σ`, and `stainEpochs` more. -/
theorem outStain_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutSpoilt r α c b b' l l' X t σ) (hE : r.EpochsBetween (stainEpochs J N (SevenStartEnds.size δ w.1)) σ T) :
    OutStain r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, stainLeft_of O n8 hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- The epochs of `over_or_homeStain`. -/
def allEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutCrossing.lastEpochs n κ ρ B J N S + stainEpochs J N S

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutStain`, or `InLess` as it is. -/
def HomeStain (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutStain r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeStain` is contained in `HomeSpoilt`.** -/
theorem HomeStain.homeSpoilt (h : HomeStain r α c b b' l l' t T) : HomeSpoilt r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutStain.outSpoilt id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeStain` for one of the leaders. -/
theorem over_or_homeStain (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeStain r α c b b' l l' t T ∨ HomeStain r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold allEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutCrossing.over_or_homeSpoilt D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outStain_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outStain_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time

end SevenLastHomeOutSpoilt

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
