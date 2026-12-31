module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutPithGrain

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `GrainHull`, all other followers of the half under way

Hub task 8169, after 8156 (`SevenLastHomeOutPithGrain.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: a part of item (1) of the task, a small part of item (3), and a smaller residual; items (2), (4), (5) are open.**

The leaders are `Apart` and in their nooks (targets there or straight outside).

* **Item (1)**, `i` at rest on its row, all other followers of its half under way.  The state is over in time unless there is **one height `X > H` for all of them**: each still has on its way a height at which it fits a wrong call of `i` for this `X`, and is not `GrainMate` from there on (`HullCalm`, `hull_bed_ends`).
  * *One follower that comes up from under its row, with its target under `H - 1/3`, is enough* (`hull_calm_up`), whatever the others do.  This settles the first of the four kinds of ways of `GrainHull.why`, but for targets at `H - 1/3` or higher.
  * No other kind is settled in full.  A follower that goes down **through** its row starts above it, and so may still meet such an `X`.
* **Item (3)**, no follower at rest on its row: settled if `i` comes up from under its row to exactly its row, and one other follower of its half is not under its row, with place and target both more than `1/3` under `H` or both above `H` (`hull_rise_ends`).

The new residual `HullHusk` is contained in `GrainHull`; its new condition is on one state.

The words of `SevenLastHomeOutPithGrain.lean` are used: *over in time*, the *row* of a follower under a height (`rowOf`), `Apart` (the leaders have one colour, and no follower has it), the *nook* (`Nook`), `Lair` (the leader is in its nook, and its target is there too or straight outside at the same height), `GrainMate`, `GrainSettled`, `GradeOut` (a leader is outside).

## Why

* **One epoch decides** (`hull_bed_ends`).  Within one epoch another follower of the half looks.  At that moment it is at rest, and if `i` still rests on its row, `grain_at_rest` of 8156 ends the start.  So only a wrong call of `i` before that can do harm.
* **A wrong call needs all others of the half at one height `X > H`** (`hull_call`).  By a signal: `H < X ≤ H + 1/3`, and each of the others is on `X` or on its row for `X`; a signal for `H` itself leaves `i` on its row.  By a final phase: each is on its row for `X`, and `i` is within `1/4` of the row of the leaders' colour for `X`.  The ranks are integers and `X` is not under `l`, so `X ≥ H + 3/4` (`hull_fit_height`).
* **A follower under its row fits no such `X`** (`HullFit.above`).
* **The leaders** need nothing of the others (`hull_final`, `hull_serve`): with `i` on its row, a service is one for `H`, and a final view is for some `X` from more than `H - 1/3` up to `H`, with somebody on its row for `X`; so `grain_lair_next` of 8156 applies.
* **`i` on its way up** (`HullRise`): a service for a height under `H` would need `f` to fit it, and `f` stays away from the heights from `H - 1/3` up to `H`.  When `i` looks, it is on its row, and `f` is `GrainMate`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Apart* is `A : Apart r α c l l'`.  *Duet* is `P : GrainDuet` (`i`, `f` are two followers of one half).
*Team* is `tm : Team` for the places at `t`.  *Nook*, *Nook'* are `N`, `N'` (the places of `l`, `l'` are in their nooks under `H`); *Lairs* are `L`, `L'` (`Lair` for both leaders).  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_hullHuskHome`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` to `hE₉` (the epochs of `over_or_grainHullHome`, from `t` over `T₁`, …, `T₈` to `T₉`), `hE₁₀` from `T₉` to `T` | PROVED: over in time, or `HullHuskHome` for one of the two leaders; the epochs of `over_or_grainHullHome`, then `1 + railEpochs` |
| `HullHuskHome.grainHullHome`; `HullHuskOut.grainHullOut`; `HullHuskLeft.left`; **`HullHusk.hull`** (a field) | `h`, the smaller residual | PROVED: the residual of 8156, at the same times |
| `hullHuskOut_of`; `hullHuskLeft_of` | Eight, Open, Low, `h : GrainHullOut` up to `σ`; `h : GrainHullLeft` up to `σ`; `hE` from `σ` on | PROVED: `HullHuskOut`; `HullHuskLeft`; `1 + railEpochs` |
| **`hull_husk`** | Eight, `h : GrainHull` from `t` up to `σ`, `σT : σ ≤ T`, Open, Low, `hE` from `t` to `T` | PROVED: `HullHusk` at the same time; `1 + railEpochs` |
| **`HullHusk.why`** | `h : HullHusk`, Duo, Apart, `R : Serves` (`l'` looks at its end and has a service), `hz` (`l` rests at its end), `hi` (`i` rests on its row), `hy`, `hh` (`i` is of the half of `b` or of `b'`) | PROVED: there is one `X > H` such that every other follower of the half of `i` has a height `z` on the rest of its way with `HullFit` for `X`, above its row, and its target is under its row, or `z > H` and the target is not above `H`, or `z ≤ H`, `z` is under the target, and the target is not under `H - 1/3`; one state |
| **`HullHusk.up`** | `h : HullHusk`, Duo, Apart, `R`, `hz`, `hi` as above, `hy`, Duet (of the half of `b` or of `b'`), `hf` (`f` is under its row) | PROVED: the target of `f` is not under `H - 1/3`; one state |
| **`hull_settled_ends`** | Eight, Open, Low, Apart, `S : HullSettled` at `s`, `hE` | PROVED: contradiction; `1 + railEpochs` |
| **`hull_bed_ends`** | Eight, Open, Low, Apart, `S : HullBed` at `s`, `hE` | PROVED: contradiction; `1 + railEpochs` |
| **`hull_rise_ends`** | Eight, Open, Low, Apart, `S : HullRise` at `s`, `hE` | PROVED: contradiction; `1 + railEpochs` |
| **`hull_of_settled`** | `S : GrainSettled` | PROVED: `HullBed`, so the states settled in 8156 are among these; one state |
| **`hull_calm_up`** | Duet, `h1` (`f` is under its row), `h2` (its target is under `H - 1/3`) | PROVED: `HullCalm`; one state |
| `hull_not_calm` | `h` (not `HullCalm`) | PROVED: the common `X` of `HullHusk.why`; one state |
| `hull_fit_height` | Apart, `hi` (`i` is a follower), `hX : H < X`, `h : HullFit` | PROVED: `X ≤ H + 1/3` with `z` on `X` or on the row for `X`, or `X ≥ H + 3/4` with `z` on the row for `X`; numbers |
| `HullFit.above` | `h : HullFit`, `hX : H < X` | PROVED: the height is above the row of `f` for `H`; numbers |
| **`hull_call`** | Open, `ht`, Apart, Team, Nook, `hi` (`i` is of the half of `b`), `ri` (it is on its row), `hl`, `ne` (it looks and changes its height) | PROVED: one `X > H` that every other follower of the half fits; one event |
| `HullWay.next` | `S : HullWay` from `s` at `t`, Eight, Open, `ht`, Apart, `hi` (`i` is of the half of `b`), `C : HullCalm` at `s`, `no` (no `GrainSettled` at `t` with `i`) | PROVED: `HullWay`, or `GradeOut` for one of the leaders, at `t + 1`; one event |
| `HullRise.next` | `S : HullRise` at `t`, Open, `ht`, Apart, `no` (`i` does not look at `t`) | PROVED: `HullRise`, or `GradeOut` for one of the leaders, at `t + 1`; one event |
| `HullRise.serve` | `S : HullRise`, Duo, Team, `V` (a service for `X`) | PROVED: `X = H`; one state |
| `hull_serve` | Duo, Team, Nook, `hi` (`i` is of the half of `b`), `ri` (on its row), `V` (a service for `X`) | PROVED: `X = H`; one state |
| **`hull_final`** | Duo, Apart, Team, Nook, Nook', `hi`, `ri` (`i`, of the half of `b`, is on its row), `hf`, `fi` (`f ≠ i` is a follower), `hp`, `hF` (the leader `p` has a final view for `X`) | PROVED: `H - 1/3 < X ≤ H`, and somebody is on its row for `X`; one state |
| `hull_lairs_next` | Open, `ht`, Apart, Lairs, `hi`, `li` (the follower `i` is not above its row), `serve` (every service is for `H`), `fin` (every final view is as in `hull_final`), `low` (`i` is not above its row at `t + 1`, place and target) | PROVED: `Lair` for both leaders, or `GradeOut` for one, at `t + 1`; one event |
| `HullFit`, `HullCalm`, `HullBed`, `HullWay`, `HullRise`, `HullSettled`, `HullHusk`, `HullHuskLeft`, `HullHuskOut`, `HullHuskHome` | | DEFINED |

`hull_final` and `hull_lairs_next` follow the proofs of `grain_final` and `grain_lairs_next`.  There is no computation behind this file: no program was run for it.

**Not covered here.**

* **`HullHusk`**, its cases.  Neither a run with it is given, nor a proof that there is none (item (5) of the task):
  * **the rest of item (1)**, the leaders `Apart` and in their nooks, `i` at rest on its row, all other followers of its half under way, with one common `X > H` ahead of them as in `HullHusk.why`.  Open are: ways down through the row; ways from above `H` to `H` or lower; ways up to `H - 1/3` or higher, from under the row or not; and what follows a wrong call of `i` then.  The common `X` says that a wrong call is not excluded by the heights of the half; it does not say that one occurs;
  * **item (2)**, two followers of one half on their rows, both with old targets, nobody at rest: untouched here;
  * **the rest of item (3)**, no follower on its row, or none at rest there: all states but `HullRise`, among them those in which `i` comes *down* to its row, and those in which no target is a row;
  * **`l` inside or entering beside a pair**, with a final view of `l'` or a final phase read by a follower, if a leader is not in its nook (place, and target there or straight outside): left as in 8029;
  * **item (4)**: the leaders are not `Apart`.  Untouched here.
* **The condition `Pulp.met` is on a later state**, and is still a part of `HullHusk`, through `GrainHull` and the residuals before it.  `HullHusk.clear`, like the other `clear` and `free` conditions there, is on the state at `t`.
* **Strictness**: `HullHusk` is contained in `GrainHull`, and what is taken out is over in time; that a `GrainHull` with a `HullSettled` state occurs in a run is not proved.  Nor is it proved that a wrong call of `i` occurs in a run.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 8156 as they are.  Later files on some of them are not joined here.
* Whether `HullHuskOut` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HullHuskHome` is stated for one only.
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

namespace SevenLastHomeOutPithHull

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
open SevenLastHomeOld (in_of_snd)
open SevenLastInside (mix_le)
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
open SevenLastHomeOutPithWeft
open SevenLastHomeOutPithGrade
open SevenLastHomeOutPithGrain

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f h i j p q z k : Fin w.1.n}
  {s t u v σ T N J τ m : ℕ} {H B X β y γ ρ : ℝ} {x x' : ℝ × ℝ} {U : Fin w.1.n → Prop}

/-! ## 1. The heights for which `i` can be called wrongly -/

/-- **`f` at the height `z` fits a wrong call of `i` for `X`**: a signal for `X` up to `H + 1/3`, with `f` on `X` or on its row for `X`; or a final phase for `X`, with `i` within `1/4` of the row of the leaders' colour, and `f` on its row for `X`. -/
def HullFit (w : SepWorld) (H X : ℝ) (l i f : Fin w.1.n) (z : ℝ) : Prop :=
  (X ≤ H + 1 / 3 ∧ (z = X ∨ z = rowOf w.1.col X f)) ∨ (|rowOf w.1.col H i - rowOf w.1.col X l| ≤ 1 / 4 ∧ z = rowOf w.1.col X f)

/-- **No height `X` above `H` is still ahead of all other followers of the half**: for each `X > H` there is one, `f`, that meets no height on the rest of its way at which it fits `X`, unless it is `GrainMate` from there on. A condition on places and targets at `t`. -/
def HullCalm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l i : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  ∀ X, H < X → ∃ f, GrainDuet r α c b i f ∧ ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → HullFit w H X l i f ((plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2)) →
    GrainMate (rowOf w.1.col H f) H ((plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2)) (tgt r α c t f).2

/-- A follower that fits a height above `H` is above its row. -/
theorem HullFit.above {z : ℝ} (h : HullFit w H X l i f z) (hX : H < X) : rowOf w.1.col H f < z := by
  have k1 := rowOf_sub (w := w) X H f
  have k2 := rowOf_le w.1.col H f
  rcases h with ⟨-, h | h⟩ | ⟨-, h⟩ <;> linarith

/-- **`i` at rest on its row**, both leaders in their nooks (target there or straight outside), and `HullCalm`. Nothing is said about how the others move. -/
structure HullBed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  half : Half r α c b i
  low : At r α c (rowOf w.1.col H i) t i
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  calm : HullCalm r α c b l i H t

/-- **The states of 8156 are among these.** -/
theorem hull_of_settled (S : GrainSettled r α c b b' l l' H t i f) : HullBed r α c b b' l l' i H t := by
  obtain ⟨P, S | S⟩ := S
  · exact ⟨P.hi, S.low, S.lead, S.lead', fun X _ => ⟨f, P, fun γ g0 g1 _ => S.mate.move g0 g1⟩⟩
  · exact ⟨P.hi, S.low, S.lead, S.lead', fun X hX => ⟨f, P, fun γ g0 g1 h => absurd (h.above hX) (not_lt.2 (grain_le g0 g1 S.down.1 S.down.2.le))⟩⟩

/-- **One follower that comes up from under its row, to a target under `H - 1/3`**, is enough for `HullCalm`: under its row it fits no height above `H`, and from its row on it is `GrainMate`. -/
theorem hull_calm_up (P : GrainDuet r α c b i f) (h1 : (plc r α c t f).2 < rowOf w.1.col H f) (h2 : (tgt r α c t f).2 < H - 1 / 3) : HullCalm r α c b l i H t := fun X hX =>
  ⟨f, P, fun γ g0 g1 h => by
    have k := h.above hX
    have k0 := rowOf_le w.1.col H f
    have k1 : 0 < γ * ((tgt r α c t f).2 - (plc r α c t f).2) := by linarith
    have k2 : 0 < (tgt r α c t f).2 - (plc r α c t f).2 := pos_of_mul_pos_right k1 g0
    have k3 : rowOf w.1.col H f ≤ (tgt r α c t f).2 := by nlinarith
    exact ⟨⟨k.le, k3⟩, .inr (.inl ⟨grain_lt g0 g1 (by linarith) h2, h2⟩)⟩⟩

/-! ## 2. The leaders -/

/-- **A final view of a leader** with `i` on its row under `H`, whatever the others do: it is for some `X` from more than `H - 1/3` up to `H`, and somebody is on its row for `X`. (`grain_final` without a condition on `f`.) -/
theorem hull_final {a : Fin w.1.m} (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (N' : Nook r α c b' H (plc r α c t l'))
    (hi : Half r α c b i) (ri : (plc r α c t i).2 = rowOf w.1.col H i) (hf : Fo r α c f) (fi : f ≠ i)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X) :
    (H - 1 / 3 < X ∧ X ≤ H) ∧ ∃ g, Fo r α c g ∧ (plc r α c t g).2 = rowOf w.1.col X g := by
  have k1 := abs_le.1 (near_final D hp hF hi.1)
  have k2 := rowOf_sub (w := w) X H i
  obtain ⟨y, q, hq, qp, q1, q2, qc⟩ : ∃ y q, Leads (plc r α c t) y q ∧ q ≠ p ∧ H - 1 / 3 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H ∧ w.1.col q = w.1.col l := by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨b', l', D.lead' t, (lead_ne D).symm, N'.high D.symm, N'.1.2, A.1.symm⟩
    · exact ⟨b, l, D.lead t, lead_ne D, N.high D, N.1.2, rfl⟩
  refine ⟨⟨by linarith [k1.1], not_lt.1 fun no => ?_⟩, ?_⟩
  · rcases final_top D tm hp hq qp hF (by linarith [k1.1]) with h | ⟨g, hg, h⟩ | h
    · linarith
    · exact A.2 g hg (h.trans qc)
    · linarith [h i hi.1]
  · by_cases hr : (plc r α c t i).2 = rowOf w.1.col X i
    · exact ⟨i, hi.1, hr⟩
    · exact ⟨f, hf, by_contra fun k => fi (off_one D A tm hp hF hf k hi.1 hr)⟩

/-- **One event for both leaders in their nooks**, if every service is for `H` and every final view for some `X` as in `hull_final`: both stay, or one is outside. -/
theorem hull_lairs_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (L : Lair r α c b H (plc r α c t l) (tgt r α c t l)) (L' : Lair r α c b' H (plc r α c t l') (tgt r α c t l'))
    (hi : Fo r α c i) (li : (plc r α c t i).2 ≤ rowOf w.1.col H i) (serve : ∀ X, Serve w.1.col (plc r α c t) (plc r α c t) X → X = H)
    (fin : ∀ β p a X, Leads (plc r α c t) β p → InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) X → (H - 1 / 3 < X ∧ X ≤ H) ∧ ∃ g, Fo r α c g ∧ (plc r α c t g).2 = rowOf w.1.col X g)
    (low : (plc r α c (t + 1) i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c (t + 1) i).2 ≤ rowOf w.1.col H i) :
    (Lair r α c b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∧ Lair r α c b' H (plc r α c (t + 1) l') (tgt r α c (t + 1) l')) ∨
      GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have home := no_home_low D L.1 hi li
  have k' := grain_lair_next L' O.symm ht (apart_symm A) L.1.1.1 home serve hi li fun a X => fin b' l' a X (D.lead' t)
  rcases grain_lair_next L O ht A L'.1.1.1 home serve hi li fun a X => fin b l a X (D.lead t) with k | ⟨o1, o2, o3⟩
  · rcases k' with k' | ⟨o1, o2, o3⟩
    · exact .inl ⟨k, k'⟩
    · exact .inr (.inl ⟨⟨o1, o2⟩, ⟨k.high D, o3⟩, low⟩)
  · refine .inr (.inr ⟨⟨o1, o2⟩, ⟨?_, o3⟩, low⟩)
    rcases k' with k' | ⟨-, -, h⟩
    exacts [k'.high D.symm, h]

/-- A service is one for `H`, with `i` on its row, whatever the others do. -/
theorem hull_serve (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (hi : Half r α c b i) (ri : (plc r α c t i).2 = rowOf w.1.col H i)
    (V : Serve w.1.col (plc r α c t) (plc r α c t) X) : X = H := by
  obtain ⟨⟨-, k1⟩, k2⟩ := grade_serve_low D tm N hi ri.le V
  refine le_antisymm k1 ?_
  rcases k2 with k2 | k2
  · linarith [rowOf_sub (w := w) H X i]
  · exact k2

/-! ## 3. `i` at rest on its row: one epoch decides -/

/-- **What a call of `i` on its row needs**: `i` looks and changes its height, so there is one `X > H` that every other follower of the half fits. -/
theorem hull_call (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (N : Nook r α c b H (plc r α c t l)) (hi : Half r α c b i)
    (ri : (plc r α c t i).2 = rowOf w.1.col H i) (hl : r.Looks t i) (ne : (tgt r α c (t + 1) i).2 ≠ (plc r α c t i).2) :
    ∃ X, H < X ∧ ∀ f, GrainDuet r α c b i f → HullFit w H X l i f (plc r α c t f).2 := by
  have D := O.duo
  have hH := no_home_low D N hi.1 ri.le
  rcases grain_see O ht A tm N hi hH (.inl (by linarith [rowOf_le w.1.col H i])) hl with h | ⟨Ξ, k, k1, k2, hs, ⟨m2, m3⟩, oth, z0, z1, z2⟩ | ⟨X, oth, h1, h2, h3, h4⟩
  · exact absurd h ne
  · obtain ⟨a1, a2⟩ := grain_disc N D hi k1 k2 hs m2 m3
    refine ⟨Ξ, lt_of_le_of_ne a1 ?_, fun f P => .inl ⟨a2, oth f P.hf P.ne⟩⟩
    rintro rfl
    obtain ⟨-, rfl⟩ := N.sig D tm hi.1 hi.2 k1 k2 hs
    exact ne (le_antisymm z2 (by rw [ri]; exact z1))
  · refine ⟨X, ?_, fun f P => .inr ⟨by rw [← ri]; exact h1, oth f P.ne P.hf.1⟩⟩
    have k := rowOf_sub (w := w) X H i
    have hh := N.high D
    rcases grade_lead_band A hi.1 h1 h1 with b | b
    · linarith [b.1]
    · linarith [b.1.1]

/-- **The state on the way**: `i` still at rest, the leaders in their nooks, and every other follower of the half still on the way that it had at `s`. -/
structure HullWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (H : ℝ) (s t : ℕ) : Prop where
  low : At r α c (rowOf w.1.col H i) t i
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  way : ∀ f, GrainDuet r α c b i f → ∃ γ : ℝ, (0 ≤ γ ∧ γ ≤ 1) ∧ (plc r α c t f).2 = (plc r α c s f).2 + γ * ((tgt r α c s f).2 - (plc r α c s f).2) ∧ (tgt r α c t f).2 = (tgt r α c s f).2

/-- **One event**, while no follower is as in 8156: the same state, or a leader is outside. -/
theorem HullWay.next (S : HullWay r α c b b' l l' i H s t) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hi : Half r α c b i) (C : HullCalm r α c b l i H s)
    (no : ∀ f, ¬ GrainSettled r α c b b' l l' H t i f) :
    HullWay r α c b b' l l' i H s (t + 1) ∨ GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have N := S.lead.1
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 S.lead'.1.1.1
  have ri : (plc r α c t i).2 = rowOf w.1.col H i := S.low.1
  have li := rest_next D S.low fun hl => by
    by_contra ne
    obtain ⟨X, hX, fit⟩ := hull_call O ht A tm N hi ri hl ne
    obtain ⟨f, P, h⟩ := C X hX
    obtain ⟨γ, ⟨g0, g1⟩, e1, e2⟩ := S.way f P
    have m := h γ g0 g1 (by rw [← e1]; exact fit f P)
    rw [← e1, ← e2] at m
    exact no f ⟨P, .inl ⟨S.low, S.lead, S.lead', m⟩⟩
  obtain ⟨g, hg, gi, -⟩ := third_ex D.symm n8 i i
  rcases hull_lairs_next O ht A S.lead S.lead' hi.1 ri.le (fun X V => hull_serve D tm N hi ri V) (fun β p a X hp hF => hull_final D A tm N S.lead'.1 hi ri hg.1 gi hp hF) ⟨li.1.le, li.2.le⟩ with ⟨k, k'⟩ | G
  · refine .inl ⟨li, k, k', fun f P => ?_⟩
    refine grain_step D (Q := fun x y => ∃ γ : ℝ, (0 ≤ γ ∧ γ ≤ 1) ∧ x = (plc r α c s f).2 + γ * ((tgt r α c s f).2 - (plc r α c s f).2) ∧ y = (tgt r α c s f).2) (S.way f P) ?_ fun _ e0 => ?_
    · rintro x y ρ g0 g1 ⟨γ, ⟨h0, h1⟩, rfl, rfl⟩
      exact ⟨γ + ρ * (1 - γ), ⟨by nlinarith, by nlinarith⟩, by ring, rfl⟩
    · exact absurd (grain_at_rest P S.low S.lead S.lead' e0) (no f)
  · exact .inr G

/-- **`HullBed` ends in time**: `1 + railEpochs` epochs. Within one epoch some other follower of the half looks; then it is at rest, and `i` still is. -/
theorem hull_bed_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : HullBed r α c b b' l l' i H s) (hE : r.EpochsBetween (1 + railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  have no : ∀ t ≤ u, ∀ f, ¬ GrainSettled r α c b b' l l' H t i f := fun t h f G => grain_settled_ends n8 O hB hN hJ A G (epochs_earlier h hE)
  have all : ∀ t, s ≤ t → t ≤ u → HullWay r α c b b' l l' i H s t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨S.low, S.lead, S.lead', fun f _ => ⟨0, ⟨le_rfl, zero_le_one⟩, by ring, rfl⟩⟩
    | succ t ht ih =>
      intro h
      have E := epochs_fewer (a' := 1 + goneEpochs J N) (epochs_earlier h hE) (by unfold railEpochs gradeTail sinkEpochs; omega)
      rcases (ih (by omega)).next n8 O (by omega) A S.half S.calm (no t (by omega)) with k | G | G
      · exact k
      · exact (G.ends O hB hN hJ S.half.1 E).elim
      · exact (G.ends O.symm hB.symm hN hJ S.half.1 E).elim
  obtain ⟨f, hf, fi, -⟩ := third_ex D.symm n8 i i
  obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E f
  have W := all v v1 (by omega)
  exact no v (by omega) f (grain_at_rest ⟨S.half, hf, fi⟩ W.low W.lead W.lead' (congrArg Prod.snd (D.look L).1))

/-! ## 4. `i` on its way up to its row -/

/-- **Nobody need be at rest**: `i` comes up from under its row to exactly its row (or rests there); and one other follower `f` of the half is not under its row, with place and target both more than `1/3` under `H`, or both above `H`. Nothing is said about a third follower. -/
structure HullRise (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i f : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  duet : GrainDuet r α c b i f
  low : (plc r α c t i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c t i).2 = rowOf w.1.col H i
  lead : Lair r α c b H (plc r α c t l) (tgt r α c t l)
  lead' : Lair r α c b' H (plc r α c t l') (tgt r α c t l')
  mid : rowOf w.1.col H f ≤ (plc r α c t f).2 ∧ rowOf w.1.col H f ≤ (tgt r α c t f).2
  far : ((plc r α c t f).2 < H - 1 / 3 ∧ (tgt r α c t f).2 < H - 1 / 3) ∨ (H < (plc r α c t f).2 ∧ H < (tgt r α c t f).2)

/-- A service is one for `H`: `f` fits no height from `H - 1/3` up to `H`. -/
theorem HullRise.serve (S : HullRise r α c b b' l l' i f H t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (V : Serve w.1.col (plc r α c t) (plc r α c t) X) : X = H := by
  have N := S.lead.1
  have P := S.duet
  obtain ⟨⟨k0, k1⟩, -⟩ := grade_serve_low D tm N P.hi S.low.1 V
  by_contra ne
  have lt := lt_of_le_of_ne k1 ne
  obtain ⟨-, rd⟩ := half_read D tm V
  rcases rd f P.hf.1 P.hf.2 with h | h | ⟨-, h⟩
  · rcases S.far with d | d <;> linarith [d.1]
  · linarith [S.mid.1, rowOf_sub (w := w) H X f]
  · have pf := pt_facts (H := X) D P.hf.1 P.hf.2
    rw [pt_eq D P.hf.1 rfl] at h
    exact absurd (grade_disc_high N D (by rw [h]; exact pf.2.2.2) (by rw [h]; exact pf.2.1.le)) (not_le.2 lt)

/-- **One event**, while `i` is not at rest on its row: the same state, or a leader is outside. -/
theorem HullRise.next (S : HullRise r α c b b' l l' i f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (no : ¬ r.Looks t i) :
    HullRise r α c b b' l l' i f H (t + 1) ∨ GradeOut r α c b b' l l' i H (t + 1) ∨ GradeOut r α c b' b l' l i H (t + 1) := by
  have D := O.duo
  have N := S.lead.1
  have P := S.duet
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D N.1.1 S.lead'.1.1.1
  have li : (plc r α c (t + 1) i).2 ≤ rowOf w.1.col H i ∧ (tgt r α c (t + 1) i).2 = rowOf w.1.col H i :=
    grain_step D (Q := fun x y => x ≤ rowOf w.1.col H i ∧ y = rowOf w.1.col H i) S.low (fun x y γ g0 g1 h => ⟨grain_le g0 g1 h.1 h.2.le, h.2⟩) fun hl _ => absurd hl no
  obtain ⟨m1, m2⟩ := grain_step D (Q := fun x y => (rowOf w.1.col H f ≤ x ∧ rowOf w.1.col H f ≤ y) ∧ ((x < H - 1 / 3 ∧ y < H - 1 / 3) ∨ (H < x ∧ H < y))) ⟨S.mid, S.far⟩
    (fun x y γ g0 g1 h => ⟨⟨grain_ge g0 g1 h.1.1 h.1.2, h.1.2⟩, h.2.imp (fun k => ⟨grain_lt g0 g1 k.1 k.2, k.2⟩) fun k => ⟨grain_gt g0 g1 k.1 k.2, k.2⟩⟩) fun hl e0 => by
      obtain ⟨k1, k2⟩ := grain_half O ht A tm N P.hf (no_home_low D N P.hi.1 S.low.1) (grain_sg P.hi P.ne.symm S.low.1) P.hi.1 P.ne.symm S.low.1 hl
      refine ⟨⟨S.mid.1, ?_⟩, ?_⟩
      · rcases k2 with k2 | k2
        exacts [by rw [k2]; exact S.mid.1, k2.2 S.mid.1]
      · rcases S.far with d | d
        · exact .inl ⟨d.1, k1.trans_lt d.1⟩
        · rcases k2 with k2 | k2
          exacts [.inr ⟨d.1, by rw [k2]; exact d.1⟩, absurd d.1 (not_lt.2 k2.1)]
  rcases hull_lairs_next O ht A S.lead S.lead' P.hi.1 S.low.1 (fun X V => S.serve D tm V)
    (fun β p a X hp hF => have k := grain_final D A tm N S.lead'.1 P.hi S.low.1 P.hf P.ne S.mid.1 hp hF; ⟨k.1, k.2.1⟩) ⟨li.1, li.2.le⟩ with ⟨k, k'⟩ | G
  · exact .inl ⟨P, li, k, k', m1, m2⟩
  · exact .inr G

/-- **`HullRise` ends in time**, whatever a third follower does: when `i` looks it is on its row, and `f` is `GrainMate`. -/
theorem hull_rise_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : HullRise r α c b b' l l' i f H s) (hE : r.EpochsBetween (1 + railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  have no : ∀ t ≤ u, HullRise r α c b b' l l' i f H t → ¬ r.Looks t i := fun t h S L => by
    have e0 := congrArg Prod.snd (D.look L).1
    exact grain_settled_ends n8 O hB hN hJ A ⟨S.duet, .inl ⟨⟨e0.symm.trans S.low.2, S.low.2⟩, S.lead, S.lead', S.mid, .inr S.far⟩⟩ (epochs_earlier h hE)
  have all : ∀ t, s ≤ t → t ≤ u → HullRise r α c b b' l l' i f H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih =>
      intro h
      have E := epochs_fewer (a' := 1 + goneEpochs J N) (epochs_earlier h hE) (by unfold railEpochs gradeTail sinkEpochs; omega)
      have K := ih (by omega)
      rcases K.next O (by omega) A (no t (by omega) K) with k | G | G
      · exact k
      · exact (G.ends O hB hN hJ S.duet.hi.1 E).elim
      · exact (G.ends O.symm hB.symm hN hJ S.duet.hi.1 E).elim
  obtain ⟨v, v1, v2, L, -, -⟩ := SevenLooseCut.next_look D E i
  exact no v (by omega) (all v v1 (by omega)) L

/-! ## 5. The condition on one state, and the residual -/

/-- **The states that are settled here**, for a follower `i` of the half of `b`: a condition on the state at `t`. -/
def HullSettled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) (i : Fin w.1.n) : Prop :=
  HullBed r α c b b' l l' i H t ∨ ∃ f, HullRise r α c b b' l l' i f H t

/-- **`hull_settled_ends`: over in time**, leaders `Apart`, even `n ≥ 8`. -/
theorem hull_settled_ends (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : HullSettled r α c b b' l l' H s i) (hE : r.EpochsBetween (1 + railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) s T) : False := by
  rcases S with S | ⟨f, S⟩
  · exact hull_bed_ends n8 O hB hN hJ A S hE
  · exact hull_rise_ends n8 O hB hN hJ A S hE

/-- **`GrainHull` without the states of this file**, for either order of the leaders, any height and any follower: a condition on the state at `t`. -/
structure HullHusk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  hull : GrainHull r α c b b' l l' H t T
  clear : Apart r α c l l' → ∀ y i, ¬ HullSettled r α c b b' l l' y t i ∧ ¬ HullSettled r α c b' b l' l y t i

/-- **From `GrainHull`**: over in time, or `HullHusk` at the same time. -/
theorem hull_husk (n8 : 8 ≤ w.1.n) (h : GrainHull r α c b b' l l' H t σ) (σT : σ ≤ T) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) t T) : HullHusk r α c b b' l l' H t T :=
  ⟨⟨⟨⟨⟨⟨⟨⟨pulp_later h.grain.selvage.weft.weave.splice.cord.pulp σT, h.grain.selvage.weft.weave.splice.cord.free⟩, h.grain.selvage.weft.weave.splice.free⟩, h.grain.selvage.weft.weave.clear⟩, h.grain.selvage.weft.clear⟩, h.grain.selvage.clear⟩, h.grain.clear⟩, h.clear⟩,
    fun A _ _ => ⟨fun S => hull_settled_ends n8 O hB hN hJ A S hE, fun S => hull_settled_ends n8 O.symm hB.symm hN hJ (apart_symm A) S hE⟩⟩

/-- What is left of `HullCalm` when it fails: one `X` for all other followers of the half. -/
theorem hull_not_calm (h : ¬ HullCalm r α c b l i H t) : ∃ X, H < X ∧ ∀ f, GrainDuet r α c b i f → ∃ z γ : ℝ, (0 ≤ γ ∧ γ ≤ 1 ∧ z = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2)) ∧ HullFit w H X l i f z ∧ rowOf w.1.col H f < z ∧
    ((tgt r α c t f).2 < rowOf w.1.col H f ∨ (H < z ∧ (tgt r α c t f).2 ≤ H) ∨ (z ≤ H ∧ z < (tgt r α c t f).2 ∧ H - 1 / 3 ≤ (tgt r α c t f).2)) := by
  unfold HullCalm at h
  push Not at h
  obtain ⟨X, hX, h⟩ := h
  refine ⟨X, hX, fun f P => ?_⟩
  obtain ⟨γ, g0, g1, k1, k2⟩ := h f P
  refine ⟨_, γ, ⟨g0, g1, rfl⟩, k1, k1.above hX, ?_⟩
  rcases grain_not_mate.1 k2 with (k | k) | k | k
  · exact absurd k (not_lt.2 (k1.above hX).le)
  · exact .inl k
  · exact .inr (.inl k)
  · exact .inr (.inr k)

/-- **What a `HullHusk` is**, the leaders `Apart`, `l'` with a service from its end, `l` at rest at its end, and `i` at rest on its row, in either half: there is **one height `X` above `H` for all other followers of the half of `i`**. Each of them still has a height `z` on its way where it fits a wrong call of `i` for `X` (`HullFit`), above its row; and from `z` it goes down through its row, or from above `H` to `H` or lower, or up to `H - 1/3` or higher. -/
theorem HullHusk.why (h : HullHusk r α c b b' l l' H t T) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Serves r α c b' l' H t) (hz : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H))
    (hi : At r α c (rowOf w.1.col H i) t i) {y : ℝ} (hy : y = b ∨ y = b') (hh : Half r α c y i) :
    ∃ X, H < X ∧ ∀ f, GrainDuet r α c y i f → ∃ z γ : ℝ, (0 ≤ γ ∧ γ ≤ 1 ∧ z = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2)) ∧ HullFit w H X l i f z ∧ rowOf w.1.col H f < z ∧
      ((tgt r α c t f).2 < rowOf w.1.col H f ∨ (H < z ∧ (tgt r α c t f).2 ≤ H) ∨ (z ≤ H ∧ z < (tgt r α c t f).2 ∧ H - 1 / 3 ≤ (tgt r α c t f).2)) := by
  obtain ⟨⟨hl, -⟩, e3, -⟩ := R
  have e4 := (D.look hl).1.trans e3
  have L : Lair r α c b H (plc r α c t l) (tgt r α c t l) := by rw [hz.1, hz.2]; exact ⟨nook_end D, .inl (nook_end D)⟩
  have L' : Lair r α c b' H (plc r α c t l') (tgt r α c t l') := by rw [e3, e4]; exact ⟨nook_end D.symm, .inl (nook_end D.symm)⟩
  rcases hy with rfl | rfl
  · exact hull_not_calm fun C => (h.clear A H i).1 (.inl ⟨hh, hi, L, L', C⟩)
  · obtain ⟨X, hX, k⟩ := hull_not_calm (l := l') fun C => (h.clear A H i).2 (.inl ⟨hh, hi, L', L, C⟩)
    refine ⟨X, hX, fun f P => ?_⟩
    obtain ⟨z, γ, k1, k2, k3⟩ := k f P
    refine ⟨z, γ, k1, ?_, k3⟩
    unfold HullFit rowOf at k2 ⊢
    rwa [← A.1] at k2

/-- **Of the first kind of way only the high ones are left**: in a `HullHusk` as in `HullHusk.why`, a follower of the half of `i` that is under its row has its target at `H - 1/3` or higher. -/
theorem HullHusk.up (h : HullHusk r α c b b' l l' H t T) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Serves r α c b' l' H t) (hz : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H))
    (hi : At r α c (rowOf w.1.col H i) t i) {y : ℝ} (hy : y = b ∨ y = b') (P : GrainDuet r α c y i f) (hf : (plc r α c t f).2 < rowOf w.1.col H f) : H - 1 / 3 ≤ (tgt r α c t f).2 := by
  by_contra k
  obtain ⟨⟨hl, -⟩, e3, -⟩ := R
  have e4 := (D.look hl).1.trans e3
  have L : Lair r α c b H (plc r α c t l) (tgt r α c t l) := by rw [hz.1, hz.2]; exact ⟨nook_end D, .inl (nook_end D)⟩
  have L' : Lair r α c b' H (plc r α c t l') (tgt r α c t l') := by rw [e3, e4]; exact ⟨nook_end D.symm, .inl (nook_end D.symm)⟩
  rcases hy with rfl | rfl
  · exact (h.clear A H i).1 (.inl ⟨P.hi, hi, L, L', hull_calm_up P hf (not_le.1 k)⟩)
  · exact (h.clear A H i).2 (.inl ⟨P.hi, hi, L', L, hull_calm_up P hf (not_le.1 k)⟩)

/-- **`X` is one of two sorts**: at most `1/3` above `H`, or at least `3/4` above it (a final phase). -/
theorem hull_fit_height (A : Apart r α c l l') (hi : Fo r α c i) (hX : H < X) {z : ℝ} (h : HullFit w H X l i f z) : (X ≤ H + 1 / 3 ∧ (z = X ∨ z = rowOf w.1.col X f)) ∨ (H + 3 / 4 ≤ X ∧ z = rowOf w.1.col X f) := by
  refine h.imp id fun ⟨h1, h2⟩ => ⟨?_, h2⟩
  have k := rowOf_sub (w := w) X H i
  rcases grade_lead_band A hi h1 h1 with b | b
  · linarith [b.1]
  · linarith [b.1.1]

/-- `GrainHullLeft` with `HullHusk` in place of `GrainHull`. -/
def HullHuskLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ HullHusk r α c b b' l l' H τ T)

theorem HullHuskLeft.left (h : HullHuskLeft r α c b b' l l' H s T) : GrainHullLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id HullHusk.hull⟩

theorem hullHuskLeft_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : GrainHullLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (1 + railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : HullHuskLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (hull_husk n8 h3 σT O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`GrainHullOut` with `HullHusk` in place of `GrainHull`.** -/
structure HullHuskOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ HullHuskLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`HullHuskOut` is contained in `GrainHullOut`.** -/
theorem HullHuskOut.grainHullOut (h : HullHuskOut r α c b b' l l' X t T) : GrainHullOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem hullHuskOut_of (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : GrainHullOut r α c b b' l l' X t σ) (hE : r.EpochsBetween (1 + railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) σ T) : HullHuskOut r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, hullHuskLeft_of n8 O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `HullHuskOut`, or `InLess` as it is. -/
def HullHuskHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (HullHuskOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HullHuskHome` is contained in `GrainHullHome`.** -/
theorem HullHuskHome.grainHullHome (h : HullHuskHome r α c b b' l l' t T) : GrainHullHome r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp HullHuskOut.grainHullOut id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HullHuskHome` for one of the leaders. Up to `T₉` as in `over_or_grainHullHome`, then `1 + railEpochs` epochs. -/
theorem over_or_hullHuskHome {T₁ T₂ T₃ T₄ T₅ T₆ T₇ T₈ T₉ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T₁)
    (hE₂ : r.EpochsBetween (1 + goneEpochs J N) T₁ T₂) (hE₃ : r.EpochsBetween (3 + goneEpochs J N) T₂ T₃) (hE₄ : r.EpochsBetween (4 + goneEpochs J N) T₃ T₄)
    (hE₅ : r.EpochsBetween (raftEpochs J N (SevenStartEnds.size δ w.1) (δ / α)) T₄ T₅) (hE₆ : r.EpochsBetween (wovenEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₅ T₆)
    (hE₇ : r.EpochsBetween (peggedEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₆ T₇) (hE₈ : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₇ T₈)
    (hE₉ : r.EpochsBetween (railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₈ T₉) (hE₁₀ : r.EpochsBetween (1 + railEpochs J N (SevenStartEnds.size δ w.1) w.1.n (δ / α)) T₉ T) :
    (∃ v ≤ T, Over r α c v) ∨ HullHuskHome r α c b b' l l' t T ∨ HullHuskHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_grainHullHome D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₃ hE₄ hE₅ hE₆ hE₇ hE₈ hE₉ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₁₀), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => hullHuskOut_of n8 O hB hN hJ h hE₁₀) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => hullHuskOut_of n8 O.symm hB.symm hN hJ h hE₁₀) id⟩)


end SevenLastHomeOutPithHull

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
