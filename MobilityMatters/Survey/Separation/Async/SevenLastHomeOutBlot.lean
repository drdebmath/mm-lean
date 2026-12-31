module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutStain

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Blot`

Hub task 7913, after 7897 (`SevenLastHomeOutStain.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: no case of `Blot` is closed in full.  Its cases (ii) and (iv) become smaller, case (i) is left as it is.  The new residual `Ripe` is a condition on
one state and its event, and is contained in `Blot`.

The words of `SevenLastHomeOutStain.lean` are used.  A *homecoming* (`HomeX`) on `H`: all followers on `H`, each leader on its *home line* from its *end* `(b, H)` outwards, not both at their ends.  A *good view* (`Snd`) is a view of a service or of a final phase; a *final view*
(`SeesFinal`) reads a final phase.  *Mostly*: every follower rests on `H` (`Near`), or it is in the half of `l` and was called down (`Sent`).  *Sinking*: `l'` is not inside and not above `H`, and its target is not inside and below `H`.  The leaders are `Apart` if they share a colour that no
follower has.  No leader is inside, with place and target: `Free`.
`Blot` has three cases: (i) `l'` looks from its end with the good view of a service on `H` that the targets do not fit; (ii) `l'` rests at its end and a final phase is read beside a follower that is not `Near` `H`; (iv) *Sinking* with `l` above `H`, and `Late`.

## Results

1. **`blot_ripe`**: from `Blot`, over in time, or `Lift` with the leaders exchanged, or a **`Ripe`** at the same time or later.  `Ripe` is a `Blot` in which *`l'` itself* looks and has a good view, or `l'` is exactly at its end and a *follower* reads a final phase.  So **a final phase that only `l` reads is
   no longer a case**, neither in (ii) nor in (iv); and in (iv) with `l'` strictly below `H` only a final view of `l'` itself is left.
2. **`settled_over`** (`Ripe.old`): the leaders are `Apart`, no leader is inside, and all followers rest within `1/4` of their rows under one height, as they are in a final view of a leader: over in time.  So if `l'` has a final view in a `Ripe` state with such leaders, some follower has an old target.
3. **Smaller at the level of states** (`only_open`): a `Blot` with `l'` exactly at its end, its target below `H`, in which `l` is the robot that looks, is not `Ripe`, and it is not over.  That such a state occurs in a run is NOT proved.
4. `over_or_homeRipe` puts 1 into case B with both leaders home.

## Why

* **A leader that reads moves no follower.**  `Mostly` is lost only by a follower that reads a final phase (`mostly_tell`), and `l'` is turned back only by a good view of its own.  Without both, `l'` gets below `H`, is blind for ever, and `SevenLastHomeAlone.blind_over` ends the start (`sink_tell`).
* **Case (ii)**, a final phase read by `l`: with two colours some follower is more than `1/4` below `H` (`deep_ex`), and it stays there as long as `Mostly` lasts (`FarUnder.next`).  So no homecoming on `H` comes again, wherever `l` goes.  At its next look `l'` has a good view, or goes outside or down (`rest_tell`).
* **Case (iv), a follower reads while `l'` is strictly below `H`**: over in time by `sinking_late` of 7897, so `l'` is exactly at its end if a follower reads (`tell_ripe`).
* **`settled_over`**: a follower that reads would take the colour of the leaders for its own; its height is within `1/4` of its own row and of the row of that colour, but these rows are at least `1` apart.  So nobody moves.  Two colours exclude a homecoming.  In a view of a service with both leaders at their ends all
  followers would be on their rows, so it is a final view.  Hence `SevenLastHomeOutHalf.apart_ends` applies.
* **Case (i)**: no new idea.  The new target of `l'` is on a ray to a signal point, so `l'` goes inside, and three followers of its half need not hold `H` any more; see the notes of 7897.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.
*Two colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Mostly* is `F : Mostly`.  *At rest* is `hr` (`l'` rests at `(b', H)`, place and target).
`hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRipe`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeRipe` for one of the two leaders; the epochs of `over_or_homeBlot`, `+ ripeEpochs` |
| `HomeRipe.homeBlot`; `OutRipe.outBlot`; `RipeLeft.left`; **`Ripe.blot`** (a field) | `h`, the smaller residual | PROVED: the residual of 7897, at the same times |
| `outRipe_of`; `ripeLeft_of` | Open, Eight, Low, `h : OutBlot` up to `σ`; `h : BlotLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutRipe`; `RipeLeft`; `ripeEpochs` |
| **`blot_ripe`** | `h : Blot`, Open, Eight, Low, `hE` | PROVED: `Lift` with the leaders exchanged, or `Ripe`, at some time from `s` on; `ripeEpochs` |
| `tell_ripe` | Mostly, `P` (At rest, or Sinking), `K : Tell`, Open, Eight, Two colours, Low, `hE` | PROVED: the same; `ripeTailEpochs` |
| **`only_open`** | `h : Blot`, Duo, Eight, `hp` (`l'` is at `(b', H)`), `lt` (its target is below `H`), `hl` (`l` looks) | PROVED: not `Ripe` and not over, one state |
| **`settled_over`** | Open, Eight, Two colours, Low, `A : Apart`, `F : Free`, `near` (every follower is within `1/4` of its row under `Z`), `rest` (every follower has its target at its place), `hE` | PROVED: contradiction; `apartEpochs` |
| `sink_tell` | `S : Sinking`, Mostly, Open, Eight, Two colours, Low, `hE` | PROVED: a `Tell` comes, still Mostly and Sinking; `goneEpochs` |
| `rest_tell` | Mostly, At rest, `hf` (`f` is a follower), `L : FarUnder`, Open, Eight, Two colours, Low, `hE` | PROVED: a `Tell` comes, still Mostly, and At rest or Sinking; `tellEpochs` |
| `mostly_tell` | Mostly, Open, `ht`, Eight, Two colours, `h0` (`l'` is not inside), `no : ¬ Tell` | PROVED, one event |
| `deep_ex` | Mostly, Duo, Eight, Two colours, `hp : Leads`, `hF : InFinal` (the leader `p` reads a final phase) | PROVED: a follower is `FarUnder`, one state |
| `FarUnder.next` | `h : FarUnder`, Duo, `hf`, `F : Mostly` at `t + 1` | PROVED, one event |
| `Tell`, `FarUnder`, `Ripe`, `RipeLeft`, `OutRipe`, `HomeRipe`, `tellEpochs`, `ripeTailEpochs`, `ripeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.
`sink_tell`, `rest_tell` and `mostly_tell` follow the proofs of `sinking_off`, `rest_or_home` and `mostly_step` in `SevenLastHomeOutSpoilt.lean` under weaker conditions, and the first part of `only_open` that of `SevenLastHomeOutStain.two_open`; those files are not changed.

**Not covered here.**

* **`Ripe`**, its cases.  Nothing is proved from it on; neither a run with it is given, nor a proof that there is none:
  * (i) `l'` looks from its end with the good view of a service on `H`, and the places and targets do not fit this service: **no progress**, any colours;
  * (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`: any colours; if the leaders are `Apart` and neither is inside, a final view of `l'` leaves only states with an old target of a follower;
  * (iv) with `Late` (the leaders are `Apart`): `l'` has a final view itself, strictly below `H`, with an old target of a follower or a leader inside; or a follower reads a final phase while `l'` is still exactly at its end, with its target below `H`.
  So none of the three items of the task is closed.  That a `Blot` that is not a `Ripe` occurs in a run is not proved.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 7897 as they are; later results on them are not joined here.
* **`Reunion`** (`SevenLastHomeOutHalf.apart_reunion`) for leaders that are `Apart`, neither inside: used nowhere as a residual, and not joined here.
* Whether `OutRipe` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeRipe` is stated for one only.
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

namespace SevenLastHomeOutBlot

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeFew (hull)
open SevenLastHomeOutLess (Fo Hues one_hue)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt Trio trio_ex)
open SevenLastHomeOutFalse (Sent gap_final servedEpochs)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutHalfway (Lift Apart keptEpochs)
open SevenLastHomeOutCrossing (Mostly Sinking past_out bad_end look_mostly served_lift)
open SevenLastHomeOutHalf (Free Dark leadRow leadRow_far leadRow_sub rowOf_sub view_exact look_apart rest_next reunion_of rows_good apart_ends apartEpochs steepMoves)
open SevenLastHomeOutSpoilt (Off Stain reading_of low_view sinking_step rest_view)
open SevenLastHomeOutStain (Late Blot BlotLeft OutBlot HomeBlot lateEpochs stain_blot)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j p : Fin w.1.n}
  {s t u σ T T₁ N J τ : ℕ} {H B X Z β : ℝ}

/-! ## 1. A final view beside followers at rest, the leaders `Apart` -/

/-- **All followers rest within `1/4` of their rows under `Z`, the leaders are `Apart`, no leader is inside**: over in time.  No follower ever moves again, and there is neither a homecoming nor a view of a service only. -/
theorem settled_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s) (near : ∀ f, Fo r α c f → |gap w.1.col (plc r α c s) Z f| ≤ 1 / 4)
    (rest : ∀ f, Fo r α c f → tgt r α c s f = plc r α c s f) (hE : r.EpochsBetween (apartEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  obtain ⟨f₁, f₂, h1, h2, hc⟩ := id hu
  have near' : ∀ {t}, (∀ f, Fo r α c f → At r α c (plc r α c s f).2 t f) → ∀ f, Fo r α c f → |gap w.1.col (plc r α c t) Z f| ≤ 1 / 4 := fun {t} R f hf => by
    have := near f hf
    unfold gap at this ⊢
    rwa [(R f hf).1]
  have same : ∀ {t X}, (∀ f, Fo r α c f → At r α c (plc r α c s f).2 t f) → ¬ ∀ f, Fo r α c f → (plc r α c t f).2 = X := fun {t X} R h =>
    hc (one_hue (near' R f₁ h1) (near' R f₂ h2) (by rw [h f₁ h1, h f₂ h2, sub_self, abs_zero]; norm_num))
  have dark : ∀ {t}, t ≤ T → Free r α c b b' l l' t → (∀ f, Fo r α c f → At r α c (plc r α c s f).2 t f) → Dark r α c t t := fun {t} ht Fr R => by
    refine ⟨fun τ a1 a2 hH => ?_, fun τ a1 a2 β p hp hl hS => ?_⟩ <;> obtain rfl := le_antisymm a2 a1
    · obtain ⟨X, hX⟩ := hH
      exact same R fun f hf => hX.1 f (D.inner _ hf)
    by_contra hF
    obtain ⟨X, hX⟩ := reunion_of O ht A Fr hp hl hS hF
    rcases hX.view with h | ⟨⟨p1, p2⟩, on, ⟨β', p', -, -, -, no⟩, -⟩
    · exact same R fun f hf => h.1 f (D.inner _ hf)
    -- somebody is on its row, so everybody is
    have ex : ∃ f, Fo r α c f ∧ (plc r α c τ f).2 = rowOf w.1.col X f := by
      by_contra h
      push Not at h
      exact same R fun f hf => (on f hf).resolve_right (h f hf)
    obtain ⟨f, hf, ef⟩ := ex
    have all : ∀ j, Fo r α c j → (plc r α c τ j).2 = rowOf w.1.col X j := fun j hj => (on j hj).resolve_left fun ej => by
      have n1 := near' R f hf
      have n2 := near' R j hj
      have kj : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
      unfold gap at n1 n2
      rw [ef, rowOf_sub] at n1
      rw [ej] at n2
      unfold rowOf row at n2
      obtain ⟨a1, a2⟩ := abs_le.1 n1
      obtain ⟨a3, a4⟩ := abs_le.1 n2
      linarith
    have low : SevenLastHomeOutHalf.floor w X ≤ X := by
      have : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      unfold SevenLastHomeOutHalf.floor row; linarith
    exact no (rows_good D A all (fun γ m hm => by
      rcases D.third hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [p1]; exact ⟨rfl, low, le_rfl⟩
      · rw [p2]; exact ⟨rfl, low, le_rfl⟩) p').2
  have run : ∀ t, s ≤ t → t ≤ T → Free r α c b b' l l' t ∧ ∀ f, Fo r α c f → At r α c (plc r α c s f).2 t f := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨F, fun f hf => ⟨rfl, by rw [rest f hf]⟩⟩
    | succ t ht ih =>
      intro h
      obtain ⟨Fr, R⟩ := ih (by omega)
      refine ⟨Fr.next O (by omega) n8 A (dark (by omega) Fr R), fun f hf => rest_next D (R f hf) fun hl => (look_apart O (by omega) A Fr hf hl).resolve_right ?_⟩
      rintro ⟨X, ⟨-, -, V⟩, own, -⟩
      obtain ⟨j, hj, jf, -⟩ := SevenLastHomeOutHalf.third_foll D n8 f f
      have n1 := near' R f hf
      have n2 := near' R j hj
      have far := leadRow_far A hf X
      unfold gap at n1 n2
      rw [view_exact D A V hj jf, rowOf_sub] at n2
      have e1 := rowOf_sub (w := w) X Z f
      obtain ⟨a1, a2⟩ := abs_le.1 n1
      obtain ⟨a3, a4⟩ := abs_le.1 n2
      obtain ⟨a5, a6⟩ := abs_le.1 own
      exact absurd far (not_le.2 (abs_lt.2 ⟨by linarith, by linarith⟩))
  refine apart_ends O n8 hB hN hJ A F ⟨fun τ a1 a2 => ?_, fun τ a1 a2 => ?_⟩ hE
  · obtain ⟨Fr, R⟩ := run τ a1 a2
    exact (dark a2 Fr R).home τ le_rfl le_rfl
  · obtain ⟨Fr, R⟩ := run τ a1 a2
    exact (dark a2 Fr R).view τ le_rfl le_rfl

/-! ## 2. Only a look of `l'` or of a follower matters -/

/-- **`l'` looks and has a good view; or a follower reads a final phase and gets a new target**, with `l'` on its base column, `l` not outside, and a follower that is not `Near` `H`. -/
def Tell (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (r.Looks t l' ∧ Snd w.1.col (plc r α c t) l') ∨
    ((plc r α c t l').1 = b' ∧ Off r α c b l H t ∧ ∃ i a Z, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a Z)

/-- **One event keeps `Mostly` while `l'` is not inside**, unless a follower reads a final phase.  A leader that reads one does no harm. -/
theorem mostly_tell (F : Mostly r α c b H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (h0 : 0 ≤ offs b' (plc r α c t l').1)
    (no : ¬ Tell r α c b b' l l' H t) : Mostly r α c b H (t + 1) := by
  have D := O.duo
  by_cases h : (plc r α c t l').1 = b' → ¬ Off r α c b l H t
  · exact SevenLastHomeOutSpoilt.mostly_step F O ht n8 hu h0 h
  push Not at h
  obtain ⟨home', o⟩ := h
  intro j hj
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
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
  · refine (look_mostly F O ht n8 hu home' hj hl).resolve_right ?_
    rintro ⟨⟨Z, ⟨i, a, hc, V⟩ | ⟨β, p, a, hp, hl', -⟩⟩, -⟩
    · exact no (.inr ⟨home', o, i, a, Z, hc, V⟩)
    · obtain rfl := SevenNoSink.looks_same hl hl'
      exact D.inner t hj β hp.1 hp.2

/-- **`l'` goes down**: over in time, or `Tell`.  Nothing is asked of `l`, which may read final phases. -/
theorem sink_tell (S : Sinking r α c b' l' H s) (F : Mostly r α c b H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ Sinking r α c b' l' H τ ∧ Tell r α c b b' l l' H τ := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have fg := C.foll.1
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have step : ∀ {τ}, s ≤ τ → τ ≤ T → Mostly r α c b H τ → Sinking r α c b' l' H τ →
      Mostly r α c b H (τ + 1) ∧ Sinking r α c b' l' H (τ + 1) ∧ ((plc r α c τ l').2 < H → (plc r α c (τ + 1) l').2 < H) := fun {τ} h1 h2 F S =>
    ⟨mostly_tell F O h2 n8 hu S.1.1 (no τ h1 h2 F S), sinking_step S D fg (F.holds D hu C).1.1 fun hl _ hS => no τ h1 h2 F S (.inl ⟨hl, hS⟩)⟩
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
    exact no τ (by omega) a2 F S (.inl ⟨hl, hS⟩)

/-! ## 3. `l'` rests at its end, and a follower is far below `H` -/

/-- The follower `f` is more than `1/4` below `H`, place and target. -/
def FarUnder (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t f).2 < H - 1 / 4 ∧ (tgt r α c t f).2 < H - 1 / 4

/-- `FarUnder` lasts as long as `Mostly` does. -/
theorem FarUnder.next (h : FarUnder r α c H f t) (D : Duo r α c e b b' l l') (hf : Fo r α c f) (F : Mostly r α c b H (t + 1)) : FarUnder r α c H f (t + 1) := by
  obtain ⟨h1, h2⟩ := h
  unfold FarUnder
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
  · rw [e1, e2]
    exact ⟨SevenLastBadInside.mix_lt b0 b1 h1 h2, h2⟩
  · have p1 : (plc r α c (t + 1) f).2 < H - 1 / 4 := by rw [e1]; exact h1
    refine ⟨p1, ?_⟩
    rcases F f hf with h | h
    · linarith [(abs_le.1 h.1.1).1]
    · exact h.2.1.trans_lt p1

/-- **A leader reads a final phase while three followers of the half of `l'` hold `H`**: with two colours some follower is `FarUnder`. -/
theorem deep_ex {a : Fin w.1.m} (F : Mostly r α c b H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : ∃ f, Fo r α c f ∧ FarUnder r α c H f t := by
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have gH := (F.holds D hu C).1.1
  obtain ⟨f, hf, ne⟩ : ∃ f, Fo r α c f ∧ w.1.col f ≠ w.1.col g := by
    obtain ⟨f, f', hf, hf', hc⟩ := hu
    by_cases h : w.1.col f = w.1.col g
    · exact ⟨f', hf', fun h' => hc (h.trans h'.symm)⟩
    · exact ⟨f, hf, h⟩
  have far : ¬ |(plc r α c t f).2 - H| ≤ 1 / 4 := fun h => ne (one_hue (gap_final D hp hF hf) (gap_final D hp hF C.foll.1) (by rw [gH]; exact h))
  have S := (F f hf).resolve_left fun h => far h.1.1
  have low : (plc r α c t f).2 < H - 1 / 4 := by
    by_contra h
    exact far (abs_le.2 ⟨by linarith, by linarith [S.2.2.1]⟩)
  exact ⟨f, hf, low, S.2.1.trans_lt low⟩

/-- The epochs of `rest_tell`. -/
def tellEpochs (J N : ℕ) : ℕ := 1 + (1 + goneEpochs J N)

/-- **`l'` rests at its end, and a follower is `FarUnder`**, so that no homecoming on `H` comes: over in time, or `Tell`, with `l'` at rest at its end or going down.  Nothing is asked of `l`. -/
theorem rest_tell (F : Mostly r α c b H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (hf : Fo r α c f) (L : FarUnder r α c H f s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (tellEpochs J N) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ ((plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∨ Sinking r α c b' l' H τ) ∧ Tell r α c b b' l l' H τ := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  unfold tellEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have still : ∀ {τ}, s ≤ τ → τ ≤ T → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → Mostly r α c b H (τ + 1) := fun {τ} h1 h2 F hr =>
    mostly_tell F O h2 n8 hu (by rw [hr.1]; exact (offs_base D.b0').ge) (no τ h1 h2 F (.inl hr))
  have quiet : ∀ {τ}, s ≤ τ → τ < u → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → FarUnder r α c H f τ → ¬ r.Looks τ l' := fun {τ} h1 h2 F hr L hl => by
    have gH := (F.holds D hu C).1.1
    have hH : ¬ ∃ H, HomeX (plc r α c τ) H := by
      rintro ⟨H', hH⟩
      have e1 := (hH.1 g (D.inner τ C.foll.1)).symm.trans gH
      have e2 := hH.1 f (D.inner τ hf)
      linarith [L.1]
    have hS : ¬ Snd w.1.col (plc r α c τ) l' := fun hS => no τ h1 (by omega) F (.inl hr) (.inl ⟨hl, hS⟩)
    have F' := still h1 (by omega) F hr
    have hE := epochs_earlier (show τ + 1 ≤ u by omega) hE
    obtain ⟨p', h | h⟩ := bad_end O (by omega) hl hH hS C.foll.1 gH hr.1
    · exact past_out C (F'.holds D hu C) p' h O hB hN hJ hE
    · obtain ⟨x, x1, x2, x3, x4, x5⟩ := sink_tell h F' O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_left _ _))
      exact no x (by omega) x2 x3 (.inr x4) x5
  have run : ∀ τ, s ≤ τ → τ ≤ u → Mostly r α c b H τ ∧ (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∧ FarUnder r α c H f τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨F, hr, L⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨F, hr, L⟩ := ih (by omega)
      have F' := still hτ (by omega) F hr
      refine ⟨F', ?_, L.next D hf F'⟩
      rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2, hr.1, hr.2]
        exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
      · exact absurd hl (quiet hτ (by omega) F hr L)
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨F', hr', L'⟩ := run v v1 (by omega)
  exact quiet v1 (by omega) F' hr' L' vl

/-! ## 4. The residual -/

/-- **The residual, a condition on one state and its event**: `Blot`, and *`l'` itself* looks and has a good view, or `l'` is exactly at its end and a *follower* reads a final phase.  And if the leaders are `Apart`, no leader is inside, and `l'` reads a final phase, then
some follower has an old target. -/
structure Ripe (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  blot : Blot r α c b b' l l' H t
  who : (r.Looks t l' ∧ Snd w.1.col (plc r α c t) l') ∨ (plc r α c t l' = (b', H) ∧ ∃ i a Z, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a Z)
  old : Apart r α c l l' → Free r α c b b' l l' t → r.Looks t l' → SeesFinal r α c t l' → ∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f

/-- The epochs of `tell_ripe`; `S` is `SevenStartEnds.size`, `m` is `steepMoves`. -/
def ripeTailEpochs (J N S m : ℕ) : ℕ := (servedEpochs J N + keptEpochs J N S) + (lateEpochs J N S m + apartEpochs J N S)

/-- **From `Tell`**, with `l'` at rest at its end or going down: over in time, or `Lift`, or `Ripe`. -/
theorem tell_ripe (F : Mostly r α c b H t) (P : (plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) ∨ Sinking r α c b' l' H t) (K : Tell r α c b b' l l' H t) (O : Opn r α c e b b' l l' T)
    (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (ripeTailEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) t T) :
    ∃ τ, t ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Ripe r α c b b' l l' H τ) := by
  have D := O.duo
  have tT := epochs_le hE
  unfold ripeTailEpochs at hE
  have h1 := epochs_fewer hE (Nat.le_add_right _ _)
  have h2 := epochs_fewer (epochs_fewer hE (Nat.le_add_left _ _)) (Nat.le_add_right _ _)
  have h3 := epochs_fewer (epochs_fewer hE (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
  have old : Apart r α c l l' → Free r α c b b' l l' t → r.Looks t l' → SeesFinal r α c t l' → ∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f := by
    rintro A Fr - ⟨a, -, Z, hF⟩
    by_contra h
    push Not at h
    exact settled_over (Z := Z) O n8 hu hB hN hJ A Fr (fun f hf => gap_final D (D.lead' t) hF hf) h h3
  rcases P with hr | S
  · have St : Stain r α c b b' l l' H t := by
      rcases K with ⟨hl, hS⟩ | ⟨-, ⟨o, ⟨Z, R⟩, hn⟩, -⟩
      · exact rest_view F hr O tT n8 hu hl hS
      · exact ⟨hu, F, by rw [hr.1]; exact ⟨rfl, le_rfl⟩, o, .inl ⟨hr, .inr ⟨reading_of F D n8 hu R, hn⟩⟩⟩
    exact ⟨t, le_rfl, tT, .inr ⟨stain_blot St O n8 hB hN hJ h2, K.imp id fun h => ⟨hr.1, h.2.2⟩, old⟩⟩
  obtain ⟨home', o, ⟨Z, R⟩, hn⟩ : (plc r α c t l').1 = b' ∧ Off r α c b l H t := by
    rcases K with ⟨hl, hS⟩ | ⟨h, o, -⟩
    · have low := S.2.2
      rw [(D.look hl).1] at low
      exact low_view F D n8 hu S.1.1 low (D.lead' t) hl hS
    · exact ⟨h, o⟩
  by_cases h : (plc r α c t l).2 ≤ H ∧ (tgt r α c t l).2 ≤ H
  · obtain ⟨g, k, q, C⟩ := trio_ex D n8
    obtain ⟨u, c1, c2, h⟩ := served_lift ⟨F, S.1, S.2, h⟩ O n8 hu hB hN hJ C h1
    exact ⟨u, c1, c2, .inl h⟩
  have hi : H < (plc r α c t l).2 ∨ H < (tgt r α c t l).2 := by
    rcases not_and_or.1 h with h | h
    exacts [.inl (not_le.1 h), .inr (not_le.1 h)]
  have Bl := stain_blot ⟨hu, F, ⟨home', S.1.2⟩, o, .inr ⟨S, hi, reading_of F D n8 hu R, hn⟩⟩ O n8 hB hN hJ h2
  refine ⟨t, le_rfl, tT, .inr ⟨Bl, K.imp id fun ⟨_, _, i, a, Z, hc, V⟩ => ⟨?_, i, a, Z, hc, V⟩, old⟩⟩
  rcases (Bl.sunk S.2.2).view with ⟨Z', β, p, a', hp, hl, -⟩ | ⟨h, -⟩
  · obtain rfl := SevenNoSink.looks_same hc.2.1 hl
    exact absurd hp.2 (hc.1 β hp.1)
  · exact h

/-- The epochs of `blot_ripe`. -/
def ripeEpochs (J N S m : ℕ) : ℕ := tellEpochs J N + ripeTailEpochs J N S m

/-- **From `Blot`**: over in time, or `Lift`, or `Ripe`, at the same time or later. -/
theorem blot_ripe (h : Blot r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Ripe r α c b b' l l' H τ) := by
  have D := O.duo
  have hu := h.stain.hues
  have F := h.stain.foll
  have base := h.stain.base.1
  unfold ripeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1 := epochs_le hE₁
  have T2 := epochs_le hE₂
  have fin : ∀ {τ}, s ≤ τ → τ ≤ T₁ → Mostly r α c b H τ → ((plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∨ Sinking r α c b' l' H τ) → Tell r α c b b' l l' H τ →
      ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Ripe r α c b b' l l' H τ) := fun {τ} a1 a2 F P K => by
    obtain ⟨x, x1, x2, x3⟩ := tell_ripe F P K O n8 hu hB hN hJ (epochs_earlier a2 hE₂)
    exact ⟨x, a1.trans x1, x2, x3⟩
  rcases h.stain.why with ⟨hr, ⟨h1, h2, -⟩ | ⟨⟨Z, R⟩, hn⟩⟩ | ⟨S, -⟩
  · exact fin le_rfl T1 F (.inl hr) (.inl ⟨h1, h2⟩)
  · rcases R with ⟨i, a, hc, V, -⟩ | ⟨-, β, p, a, hp, hl, ha, hF⟩
    · exact fin le_rfl T1 F (.inl hr) (.inr ⟨base, ⟨h.stain.lead, ⟨Z, .inl ⟨i, a, hc, V⟩⟩, hn⟩, i, a, Z, hc, V⟩)
    · obtain ⟨f, hf, L⟩ := deep_ex F D n8 hu hp hF
      obtain ⟨τ, a1, a2, a3, a4, a5⟩ := rest_tell F hr hf L (O.mono (t := T₁) T2) n8 hu hB hN hJ hE₁
      exact fin a1 a2 a3 a4 a5
  · obtain ⟨τ, a1, a2, a3, a4, a5⟩ := sink_tell S F (O.mono (t := T₁) T2) n8 hu hB hN hJ (epochs_fewer hE₁ (by unfold tellEpochs; omega))
    exact fin a1 a2 a3 (.inr a4) a5

/-- **`Ripe` is strictly smaller than `Blot` at the level of states**: a `Blot` in which `l'` is still exactly at its end with its target below `H`, and `l` is the robot that looks, is not `Ripe`, and it is not over.
That such a `Blot` occurs in a run is not proved. -/
theorem only_open (h : Blot r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hp : plc r α c t l' = (b', H)) (lt : (tgt r α c t l').2 < H) (hl : r.Looks t l) :
    ¬ Ripe r α c b b' l l' H t ∧ ¬ Over r α c t := by
  have L := h.sunk lt
  have S : Sinking r α c b' l' H t := by
    rcases h.stain.why with ⟨hr, -⟩ | ⟨S, -⟩
    · rw [hr.2] at lt; exact absurd lt (lt_irrefl _)
    · exact S
  have F := h.stain.foll
  have A := L.apart
  constructor
  · intro R
    rcases R.who with ⟨hl', -⟩ | ⟨-, i, a, Z, hc, -⟩
    · rw [(D.look hl').1, hp] at lt; exact lt_irrefl _ lt
    · obtain rfl := SevenNoSink.looks_same hl hc.2.1
      exact absurd (D.lead t).2 (hc.1 b (D.lead t).1)
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have gH := (F.holds D h.stain.hues C).1.1
  have fg := D.inner t C.foll.1
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [hp]; exact offs_base D.b0'
  have no : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Team (plc r α c t) w.1.col e → w.1.col f ≠ w.1.col l' := fun {f} hf tm h' =>
    A.2 f (D.inner 0 (SevenLooseHalt.inner_of tm hf)) (h'.trans A.1.symm)
  rintro (h | h | ⟨H', hH, -, h⟩)
  · obtain ⟨hFr, hN, Ξ, hO, -⟩ := (Service.clean_iff D.n5 D.two w.2.2.2).1 h
    have tm : Team (plc r α c t) w.1.col e := team_of D.n5 D.two w.2.2.2 (D.cells t) hN
    -- on a ray with the target not inside, `l'` rests at its end
    have ray : ∀ {f s s'}, Foll w.1.n (plc r α c t f).1 → Own b' (plc r α c t f).1 → 0 ≤ s' → plc r α c t l' = onWay b' Ξ (signalFor w.1.col (plc r α c t) b' Ξ f) s →
        tgt r α c t l' = onWay b' Ξ (signalFor w.1.col (plc r α c t) b' Ξ f) s' → False := fun {f s s'} hf ho s0' ex ey => by
      have sg : offs b' (signalFor w.1.col (plc r α c t) b' Ξ f).1 < 0 :=
        (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' t).1 (tm.onCol hf) ho hf (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) (w.1.col f))).1
      have mix : ∀ v : ℝ, offs b' (onWay b' Ξ (signalFor w.1.col (plc r α c t) b' Ξ f) v).1 = v * offs b' (signalFor w.1.col (plc r α c t) b' Ξ f).1 := fun v => by
        show offs b' (b' + v * ((signalFor w.1.col (plc r α c t) b' Ξ f).1 - b')) = _
        rw [offs_mix D.b0', offs_base D.b0']; ring
      have hs : s = 0 := by
        have h1 := mix s
        rw [← ex, o'] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_right sg.ne
      have hs' : s' = 0 := by
        have h1 := mix s'
        have h2 := S.2.1
        rw [← ey] at h1
        rw [h1] at h2
        exact le_antisymm (by by_contra h; exact absurd h2 (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 h) sg))) s0'
      rw [ey, hs', ← hs, ← ex, hp] at lt
      exact lt_irrefl _ lt
    rcases hO with ⟨Sv, -⟩ | Fi
    · obtain ⟨f, hf, ho, s, s', -, -, s0', -, ex, ey, -⟩ := Sv.lead b' l' (D.lead' t)
      exact ray hf ho s0' ex ey
    · rcases Fi.lead b' l' (D.lead' t) with ⟨⟨f, hf, hc⟩, -⟩ | ⟨-, h2⟩ | ⟨-, -, -, -, -, f, ⟨hf, hc, -⟩, -⟩ | ⟨-, ⟨f, hf, ho, s, s', s0', -, -, ex, ey⟩ | ⟨-, -, -, h2, -⟩⟩
      · exact no hf tm hc
      · have h2 : tgt r α c t l' = plc r α c t l' := h2
        rw [h2, hp] at lt; exact lt_irrefl _ lt
      · exact no hf tm hc
      · exact ray hf ho s0' ex ey
      · have h2 : (plc r α c t l').2 ≤ (tgt r α c t l').2 := h2
        rw [hp] at h2; exact absurd lt (not_lt.2 h2)
  · have h1 : offs b' (plc r α c t l').1 = 2 / 5 := (h b' l' (D.lead' t)).1.1
    rw [o'] at h1; norm_num at h1
  · have e1 : (plc r α c t g).2 = H' := hH.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)) fg
    obtain ⟨⟨h1, h2⟩, h3⟩ := h b' l' (D.lead' t)
    have h1 : 0 ≤ offs b' (tgt r α c t l').1 := h1
    have h3 : (tgt r α c t l').2 = H' + offs b' (tgt r α c t l').1 / 4 := h3
    linarith

/-! ## 5. Case B with both leaders home -/

/-- `BlotLeft` with `Ripe` in place of `Blot`. -/
def RipeLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Ripe r α c b b' l l' H τ)

theorem RipeLeft.left (h : RipeLeft r α c b b' l l' H s T) : BlotLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Ripe.blot⟩

theorem ripeLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : BlotLeft r α c b b' l l' H s σ)
    (hE : r.EpochsBetween (ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) σ T) : RipeLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · obtain ⟨x, x1, x2, x3⟩ := blot_ripe h3 O n8 hB hN hJ (epochs_earlier h2 hE)
    exact .inr ⟨x, h1.trans x1, x2, .inr x3⟩

/-- **`OutBlot` with `Ripe` in place of `Blot`.** -/
structure OutRipe (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ RipeLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutRipe` is contained in `OutBlot`.** -/
theorem OutRipe.outBlot (h : OutRipe r α c b b' l l' X t T) : OutBlot r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outRipe_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutBlot r α c b b' l l' X t σ)
    (hE : r.EpochsBetween (ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) σ T) : OutRipe r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, ripeLeft_of O n8 hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutRipe`, or `InLess` as it is. -/
def HomeRipe (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRipe r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeRipe` is contained in `HomeBlot`.** -/
theorem HomeRipe.homeBlot (h : HomeRipe r α c b b' l l' t T) : HomeBlot r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutRipe.outBlot id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRipe` for one of the leaders. -/
theorem over_or_homeRipe (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween ((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRipe r α c b b' l l' t T ∨ HomeRipe r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutStain.over_or_homeBlot D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outRipe_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outRipe_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time

end SevenLastHomeOutBlot

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
