module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutInside
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfway
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeets

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Crossing`

Hub task 7874, after 7860 (`SevenLastHomeOutInside.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: from `Inside` the start is over in time, or a later state is `Lift` with the leaders exchanged (known from
`SevenLastHomeOutHalfway.lean`; the leaders share a colour that no follower has), or `Spoilt`, a condition on one state.

In **`Inside`** all followers rest on `H` with their targets, `l'` rests exactly at its end `(b', H)`, `l` is not outside, and the place or the target of `l` is strictly inside.  A leader is *outside* if it is off its base column on the side away from the
followers, *inside* if it is off on the other side.  An *old target* is one from a look before the present state.  A *good view* (`Snd`) is a view of a service or a final view.  A follower is *sent* (`Sent`) if it is in the half of `l` and was called down.

## Results

1. **`inside_cross`**, item (1): from `Inside` the start is over in time, or `Cross`: `Crossing` without its alternative (c), and with (a) only for `l'`.  A false start, `Rising` and the summand `hueEpochs` of `inside_ends` are not needed.
   **`rest_cross`** has weaker hypotheses: two colours, all followers and `l'` at rest; nothing is asked of `l` or of its target.  So the remark of the review of 7860 is right, and `SomeFalse` can go too.
2. **Alternative (a), a good view of a service on `H`**, item (2), in part.  If `l` looks while `l'` rests, the start is over at once (`view_over`).  If `l` looks while `l'` has its target straight below, this is covered by 3.  If `l'` looks and all other robots
   rest, the start is over at once (`rest_over`).  What is left is a look of `l'` while another robot has an old target.
3. **Alternative (b), a call of a follower**, item (3), in part.  `mostly_spoilt`: `l'` rests at its end, every follower rests on `H` or was sent.  Then the start is over in time, or `Lift`, or `Spoilt`.  `sinking_spoilt`: the same from a state in which `l'`
   goes down.  `cross_spoilt`: so it is from `Cross`; `inside_spoilt`: so it is from `Inside`.
4. **`Spoilt`**, what is left, a condition on the state and the event at one time: `Mostly` (every follower rests on `H` or was sent, up to `1/4` for the only follower of a colour), `l'` on its base column and not above `H`, and one of
   (i) `l'` rests at its end, looks, and has the good view of a service on `H`, while another robot has an old target;
   (ii) `l'` rests at its end, and a robot reads a final phase while a follower is off `H` (not `Near`);
   (iii) `l'` rests at its end, and there is a homecoming on `H` while a follower has a target off `H`;
   (iv) `l'` goes down (`Sinking`), `l` is above `H` or has an old target above `H`, and a follower gets a new target or does not rest on `H`.
5. **`rest_split`**: if the half of `l'` has followers of two colours, only (i) and (iii) are left, at the next look of `l'`; no `Lift`.  `no_lift`: `Lift` is excluded if some follower has the colour of `l`.
6. **The residual** (`over_or_homeSpoilt`, for case B with both leaders home): over in time, or `OutSpoilt`, which has `Lift` or `Spoilt` where `OutLast` has `Inside`; or `InLess`, as it is.  `OutSpoilt` is contained in `OutCalled`.

## Why

* **While `l'` is not inside its half keeps `H`**, whatever `l` does: a signal point is strictly inside, so only `l` calls, and only its own half (`look_mostly`).  A final phase cannot be read while all followers are `Near` `H` with two colours, but for the
  only follower of a colour, which stays within `1/4` of `H`.
* **Within one epoch `l'` looks** from its end.  A bad look sends it out, at the height of its end, if a follower is more than `3/4` lower, and else straight down (`bad_end`).  Out: as soon as it has moved, `SevenLastHomeOutBack.gone_ends` ends the start
  (`past_out`).  Down: if `l`, place and target, is not above `H`, the state is `SevenLastHomeOutFalse.Served` with the leaders exchanged, and that file and `SevenLastHomeOutHalfway.lean` end it or give `Lift` (`served_lift`).
* **If `l'` goes down and nobody is called**, `l'` is below `H` after one epoch and stays there; then it has no good view, there is no homecoming, and `SevenLastHomeAlone.blind_over` ends the start (`sinking_calls`).  Nothing is asked of `l`.
* **A good view of `l'` from its end** is one of a service on `H`, or a final view beside a follower off `H`.  In a service with all robots at rest the state is clean (`rest_over`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Low* is `hB : Low`
(at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Eight* is `n8 : 8 ≤ n`.  *Two colours* is `hu : Hues` (two followers have different colours).  *Rest* is `F : AllAt` (all
followers on `H` with their targets).  *Home'* is `hr` (`l'` rests at `(b', H)`).  *Mostly* is `F : Mostly`.  *Trio* is `C : Trio` (three followers of the half of `l'`).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeSpoilt`** | Duo, Eight, Bounds, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeSpoilt` for one of the two leaders; `lastEpochs` |
| `outSpoilt_of`; `left_of` | Open (no `ht`), Eight, Low, `h : OutLast` up to `σ`; `h : SevenLastHomeOutArrived.Left` up to `σ`; `hE` from `σ` on | PROVED: `OutSpoilt`; `Left`; `leftEpochs` |
| `OutSpoilt.outCalled` | `h : OutSpoilt` | PROVED: `OutCalled` |
| **`inside_spoilt`** | Open (no `ht`), Eight, Low, `h : Inside`, `hE` | PROVED: `Lift` or `Spoilt` at some `τ`; `keepEpochs + spoiltEpochs` |
| **`cross_spoilt`** | Open (no `ht`), Eight, Low, `h : Cross`, `hE` | PROVED: `Lift` or `Spoilt` at some `τ`; `spoiltEpochs` |
| **`mostly_spoilt`** | Mostly, Home', Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Lift` or `Spoilt` at some `τ`; `spoiltEpochs` |
| `sinking_spoilt` | `S : Sinking`, `home'` (`l'` is on its base column), Mostly, Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Lift` or `Spoilt` at some `τ`; the epochs stand in `hE` |
| **`rest_split`** | Rest, Home', `h2 : TwoIn` (the half of `l'` has two colours), Open (no `ht`), Eight, Low, `hE` | PROVED: `HalfServed` at some `σ`, with (i) or (iii); `(1 + goneEpochs) + goneEpochs` |
| `served_lift` | `S : Served` with the leaders exchanged, Open (no `ht`), Eight, Two colours, Low, Trio, `hE` | PROVED: `Lift` at some `u`; `servedEpochs + keptEpochs` |
| `no_lift` | `hue` (some follower has the colour of `l`) | PROVED, one state |
| **`inside_cross`** (item 1) | Open (no `ht`), Eight, Low, `h : Inside`, `hE` | PROVED: `Cross` at some `τ`; `keepEpochs + restEpochs` |
| **`rest_cross`** | Rest, Home', Open (no `ht`), Eight, Two colours, Low, `hE` | PROVED: `Cross` at some `τ`; `restEpochs` |
| `Cross.crossing` | `h : Cross` | PROVED: `Crossing` |
| `sinking_calls` | `S : Sinking`, Rest, Open (no `ht`), Two colours, Low, `hE` | PROVED: a call of a follower at some `τ`, Rest and `Sinking` until then; `goneEpochs` |
| `Sinking.next` | `S : Sinking`, Rest, Duo, Two colours | PROVED, one event |
| `past_out` | Trio, `h : Holds`, `hp` (`l'` is at its end), `hz` (its target is `Past` the home line), Open (no `ht`), Low, `hE` | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `bad_end` | Open, `hl`, `hH`, `hS` (`l'` looks, no homecoming, no good view), `hg`, `gH` (a follower on `H`), `hp` | PROVED, one look |
| `Mostly.next`; `look_mostly` | Mostly, Open, Eight, Two colours, `home'` (`l'` is on its base column); for the first `no` (no final phase is read beside a follower off `H`); for the second `hi`, `hl` (a follower looks) | PROVED, one event; one look |
| `Mostly.near`; `Mostly.holds` | Mostly, Duo; for the first `hj`, `ho` (a follower of the half of `l'`); for the second Two colours, Trio | PROVED, one state |
| `home_ends` | Open (no `ht`), Low, `hH` (a homecoming), `rest` (all targets of followers are on `H`), Home', `hg` (a follower), `hE` | PROVED: contradiction, so over in time; `goneEpochs` |
| **`view_over`** | Rest, Home', Open, Two colours, `hl`, `hS` (`l` looks and has a good view) | PROVED: contradiction, so over |
| **`rest_over`** | Duo, `tm : Team`, `hp`, `hI` (a leader sees a service), `st` (every robot has its target at its place) | PROVED: over, one state |
| `called_in` | Open, `h` (a follower gets a new target), `hp` (a leader) | PROVED, one state |
| `foll_rest`; `mostly_of`; `trio_two` | Duo, one follower at rest; Rest; Trio, Two colours | PROVED, one state |
| `Mostly`, `Sinking`, `Cross`, `Spoilt`, `Left`, `OutSpoilt`, `HomeSpoilt`, `restEpochs`, `spoiltEpochs`, `leftEpochs`, `lastEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **`Spoilt`**, all four cases (i) to (iv), two colours or more.  Nothing is proved from it on; neither a run with it is given, nor a proof that there is none.  So items (2) and (3) of the task are not closed in full.  In (iii) and (iv), and in (i) and (ii) after a
  call, a follower can be off `H` or have a target off `H`, which `Crossing` does not allow at its time; so `Spoilt` is not a part of `Crossing`, and that it is strictly smaller is not proved.
* **`Lift`** with the leaders exchanged, only if the leaders share a colour that no follower has; taken over from `SevenLastHomeOutHalfway.lean`.  Nothing is proved from it on.
* **`Rising`**, and **a false start** (`SomeFalse`, `Falsely`), in `Left` and `OutSpoilt` only: taken over from `SevenLastHomeOutArrived.lean` and `SevenLastHomeOutBack.lean` as they are.  They do not come from `Inside`.  The later results on them
  (`SevenLastHomeOutRising.lean`, `SevenLastHomeOutHalfway.lean`) are not joined here.
* **`OldFoll`, an old target of a follower**, taken over from `SevenLastHomeOutCalled.lean` as it is.
* Whether `OutSpoilt` occurs at a first last step.  Only its containment in `OutCalled` is proved.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is.  If the targets of both leaders are off their base columns, `HomeSpoilt` is stated for one only.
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

namespace SevenLastHomeOutCrossing

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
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
open SevenLastHomeOutLess (Fo Hues Two one_hue)
open SevenLastHomeOutBack (Past Falsely edge_of_line gone_ends goneEpochs)
open SevenLastHomeOutCalled (AllAt At Beneath SomeFalse OldFoll Trio Holds trio_ex)
open SevenLastHomeOutArrived (Inside Rising)
open SevenLastHomeOutInside (Crossing service_view all_next keepEpochs inside_one)
open SevenLastHomeOutFalse (Sent Served servedEpochs)
open SevenLastHomeOutHalfway (Lift Apart keptEpochs halfway_or_lift)
open SevenLastHomeOutMeets (Below TwoIn HalfServed look_end split_of half_serves mark_of beneath_end)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j p : Fin w.1.n}
  {s t u σ T N J τ : ℕ} {H B X β : ℝ}

/-! ## 1. States at rest -/

/-- A follower that is on `H` with its target has its target at its place. -/
theorem foll_rest (D : Duo r α c e b b' l l') (hj : Fo r α c j) (h : At r α c H t j) : tgt r α c t j = plc r α c t j := by
  have hi := D.inner t hj
  have hc : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  refine Prod.ext ?_ (h.2.trans h.1.symm)
  rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]

/-- **All robots at rest on the places of a service**, as a leader sees it: the start is over. -/
theorem rest_over (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {a : Fin w.1.m} (hp : Leads (plc r α c t) β p)
    (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (st : ∀ j, tgt r α c t j = plc r α c t j) : Over r α c t := by
  obtain ⟨S, Od⟩ := SevenSeenService.serve_of tm hp hI
  have hy : tgt r α c t = plc r α c t := funext st
  have S' : Serve w.1.col (plc r α c t) (tgt r α c t) X := by rw [hy]; exact S
  have O' : Ord w.1.col (plc r α c t) (tgt r α c t) X := by rw [hy]; exact Od
  exact .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => tm.lead_near hp, X, .inl ⟨S', O'⟩, SevenSeenService.serve_notLow tm S'⟩)

/-- **Alternative (a) for a leader `l` that looks while `l'` rests at its end**: a good view ends the start. -/
theorem view_over (F : AllAt r α c H t) (hr : plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hu : Hues r α c) (hl : r.Looks t l)
    (hS : Snd w.1.col (plc r α c t) l) : False := by
  have D := O.duo
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, -, -, Y, hI | hF⟩ := id hS
  · refine O.opn t ht (rest_over D tm (D.lead t) hI fun j => ?_)
    by_cases hj : Fo r α c j
    · exact foll_rest D hj (F j hj)
    · have hj' : ¬ Inner w.1.n (plc r α c t j).1 := fun h => hj (D.inner 0 h)
      unfold Inner at hj'
      push Not at hj'
      obtain ⟨β, hb, hw⟩ := hj'
      rcases D.third ⟨hb, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (D.look hl).1
      · exact hr.2.trans hr.1.symm
  · obtain ⟨f, f', hf, hf', hc⟩ := hu
    exact hc (one_hue (SevenLastHomeOutFalse.gap_final D (D.lead t) hF hf) (SevenLastHomeOutFalse.gap_final D (D.lead t) hF hf') (by rw [(F f hf).1, (F f' hf').1, sub_self, abs_zero]; norm_num))

/-- **No homecoming on `H` with all targets of followers on `H` and `l'` at rest at its end**, whatever the target of `l` is: else the start is over in time. -/
theorem home_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c t) H) (rest : ∀ f, Fo r α c f → (tgt r α c t f).2 = H) (hr : plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H))
    (hg : Fo r α c g) (hE : r.EpochsBetween (goneEpochs J N) t T) : False := by
  have D := O.duo
  have P := hH.2.1 b l (D.lead t)
  have off : (plc r α c t l).1 ≠ b := fun z => by
    obtain ⟨β, p, hp, ne⟩ := hH.2.2
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ne z
    · exact ne (by rw [hr.1])
  rcases SevenLastHomeOutBack.kinds_home O.symm (epochs_le hE) hH with k | ⟨o, k⟩ | ⟨k, -⟩
  · refine O.opn t (epochs_le hE) (SevenLastHomeOutLess.homing D hH (fun j hj => rest j (D.inner 0 hj)) k ?_)
    rw [hr.1, hr.2]; exact ⟨SevenMixed.Line.base b' H, le_rfl⟩
  · exact gone_ends O.symm hB.symm hN hJ (edge_of_line P o) k hg ⟨hH.1 g (D.inner t hg), rest g hg⟩ hE
  · exact off (by rw [k])

/-! ## 2. The followers while `l'` is not inside -/

/-- **Every follower rests on `H`, or was sent down in the half of `l`** (`Near`, `Sent`; the only one of its colour may be up to `1/4` off `H`). -/
def Mostly (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (t : ℕ) : Prop := ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H t j ∨ Sent r α c b H t j

theorem mostly_of (F : AllAt r α c H t) : Mostly r α c b H t := fun j hj => .inl ⟨(F j hj).by, fun _ => F j hj⟩

theorem trio_two (C : Trio r α c b' g k q) (hu : Hues r α c) : Two r α c g ∧ (w.1.col q ≠ w.1.col g → Two r α c k) := by
  obtain ⟨⟨fg, fk, fq⟩, -, ⟨gk, qg, qk⟩, kind⟩ := C
  constructor
  · rcases kind with ⟨-, h⟩ | ⟨⟨h1, -⟩, -⟩
    · exact ⟨q, k, qg, gk.symm, fq, fk, h⟩
    · obtain ⟨i, hi, ne⟩ : ∃ i, Fo r α c i ∧ w.1.col i ≠ w.1.col g := by
        obtain ⟨f, f', hf, hf', hc⟩ := hu
        by_cases h : w.1.col f = w.1.col g
        · exact ⟨f', hf', fun h' => hc (h.trans h'.symm)⟩
        · exact ⟨f, hf, h⟩
      exact ⟨i, k, fun h => ne (by rw [h]), gk.symm, hi, fk, fun h => ne (h.trans h1)⟩
  · exact fun h => ⟨q, g, qk, gk, fq, fg, h⟩

/-- Nobody in the half of `l'` was sent. -/
theorem Mostly.near (F : Mostly r α c b H t) (D : Duo r α c e b b' l l') (hj : Fo r α c j) (ho : Own b' (plc r α c 0 j).1) : SevenLastHomeOutLess.Near r α c H t j :=
  (F j hj).resolve_right fun h => by
    have hu : OnCol w.1.n (plc r α c 0 j).1 := ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj⟩
    exact absurd (own_unique (D.lead 0).1 (D.lead' 0).1 hu h.1 ho) D.ne

theorem Mostly.holds (F : Mostly r α c b H t) (D : Duo r α c e b b' l l') (hu : Hues r α c) (C : Trio r α c b' g k q) : Holds r α c H g k q t := by
  obtain ⟨t1, t2⟩ := trio_two C hu
  exact ⟨(F.near D C.foll.1 C.own.1).2 (.inl t1), (F.near D C.foll.2.1 C.own.2.1).1, (F.near D C.foll.2.2 C.own.2.2).1, fun h => (F.near D C.foll.2.1 C.own.2.1).2 (.inl (t2 h))⟩

/-- **One look of a follower while `l'` is on its base column**, wherever `l` is: the follower is `Near` or `Sent` again, or it has read a height while another one is off `H`. -/
theorem look_mostly (F : Mostly r α c b H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (home' : (plc r α c t l').1 = b') (hi : Fo r α c i) (hl : r.Looks t i) :
    (SevenLastHomeOutLess.Near r α c H (t + 1) i ∨ Sent r α c b H (t + 1) i) ∨ (∃ Z, Reads r α c t Z) ∧ ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f := by
  have D := O.duo
  obtain ⟨-, e1, hT⟩ := D.look hl
  have hi' := D.inner t hi
  have stay : tgt r α c (t + 1) i = plc r α c t i → SevenLastHomeOutLess.Near r α c H (t + 1) i ∨ Sent r α c b H (t + 1) i := fun h => by
    unfold SevenLastHomeOutLess.Near Sent
    rw [e1, h]
    exact (F i hi).imp (fun k => ⟨⟨k.1.1, k.1.1⟩, fun k' => ⟨(k.2 k').1, (k.2 k').1⟩⟩) fun k => ⟨k.1, le_rfl, k.2.2⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', hH⟩ := hH
    obtain ⟨β, p, hp, ne⟩ := hH.2.2
    have β0 : β ≠ 0 := by
      rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [D.b0, D.b0']
    have o : 0 < offs β (plc r α c t p).1 := lt_of_le_of_ne (hH.2.1 β p hp).1.1 fun h => ne (offs_inj β0 (h.symm.trans (offs_base β0).symm))
    exact .inl (stay (SevenLastInsideOld.out_still O ht hi' hT hp o))
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z))
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home']; exact offs_base D.b0'
  have tm := SevenLastMono.team_in D z o'.le
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, -, -, -, low⟩
  · exact .inl (stay h)
  · by_cases hz : tgt r α c (t + 1) i = plc r α c t i
    · exact .inl (stay hz)
    by_cases hn : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H t j
    · obtain ⟨h1, h2⟩ := SevenLastHomeOutLess.look_near D n8 hu hn (h b l (D.lead t)) home' hi hl
      refine .inl (.inl ⟨⟨by rw [e1]; exact (hn i hi).1.1, h1⟩, fun k => ?_⟩)
      have k := k.resolve_right fun h => h hu
      exact ⟨by rw [e1]; exact ((hn i hi).2 (.inl k)).1, h2 k⟩
    · push Not at hn
      rcases SevenLastFalls.look_read tm D.even hi'.foll hT h with h | ⟨a, Z, V, -⟩
      · exact absurd h hz
      · exact .inr ⟨⟨Z, .inl ⟨i, a, ⟨hi', hl, hz⟩, V⟩⟩, hn⟩
  · have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    swap
    · exact absurd o'.ge (not_le.2 sg)
    refine .inl (.inr ?_)
    unfold Sent
    rw [e1]
    rw [D.column t hi] at own
    rcases F i hi with h | h
    · exact ⟨own, low, by linarith [(abs_le.1 h.1.1).2], fun h' => (h.2 (.inl h')).1.le⟩
    · exact ⟨own, low, h.2.2⟩

/-- **One event while `l'` is on its base column**, wherever `l` is. -/
theorem Mostly.next (F : Mostly r α c b H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (home' : (plc r α c t l').1 = b')
    (no : ¬ ((∃ Z, Reads r α c t Z) ∧ ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f)) : Mostly r α c b H (t + 1) := by
  intro j hj
  rcases O.duo.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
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
  · exact (look_mostly F O ht n8 hu home' hj hl).resolve_right no

/-! ## 3. `l'` leaves its end -/

/-- **`l'` is at its end with its target `Past` the home line**: over in time, whatever `l` does, beside a trio of its half that holds `H`. -/
theorem past_out (C : Trio r α c b' g k q) (h : Holds r α c H g k q t) (hp : plc r α c t l' = (b', H)) (hz : Past b' H (tgt r α c t l')) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have ne : tgt r α c t l' ≠ (b', H) := fun h => by
    have := hz.1; rw [h, offs_base D.b0'] at this; exact lt_irrefl _ this
  have run : ∀ τ, t ≤ τ → τ ≤ u → Holds r α c H g k q τ ∧ plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = tgt r α c t l' := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨h, hp, rfl⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨h, p, z⟩ := ih (by omega)
      have p0 : offs b' (plc r α c τ l').1 = 0 := by rw [p]; exact offs_base D.b0'
      have h' := h.next C O (by omega) p0.ge
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
      · rcases b0.eq_or_lt with rfl | b0
        · exact ⟨h', by rw [e1, SevenRowGroups.part_zero]; exact p, e2.trans z⟩
        · exfalso
          have o : offs b' (plc r α c (τ + 1) l').1 = offs b' (plc r α c τ l').1 + β * (offs b' (tgt r α c τ l').1 - offs b' (plc r α c τ l').1) := by
            rw [e1]; exact offs_mix D.b0' _ _ _
          have hz' : Past b' H (tgt r α c τ l') := by rw [z]; exact hz
          have pos : 0 < offs b' (plc r α c (τ + 1) l').1 := by rw [o, p0]; have := mul_pos b0 hz'.1; linarith
          have be : Beneath b' H (plc r α c (τ + 1) l') := by
            rw [e1]; exact Beneath.mix D.b0' (by rw [p]; exact beneath_end b' H D.b0') (Beneath.of_past hz') b0.le b1
          exact gone_ends O hB hN hJ ⟨pos, be.2⟩ (by rw [e2]; exact hz') C.foll.1 h'.1 (epochs_earlier (by omega) hE)
      · exact absurd (z.symm.trans (e0.trans p)) ne
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  exact ne (v3.symm.trans (run v v1 (by omega)).2.1)

/-- **`l'` goes down on its base column, or is below `H`**, place and target. -/
def Sinking (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (0 ≤ offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ H) ∧ 0 ≤ offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 < H

/-- One event, with all followers at rest on `H`; and once `l'` is below `H`, it stays below. -/
theorem Sinking.next (S : Sinking r α c b' l' H t) (F : AllAt r α c H t) (D : Duo r α c e b b' l l') (hu : Hues r α c) :
    Sinking r α c b' l' H (t + 1) ∧ ((plc r α c t l').2 < H → (plc r α c (t + 1) l').2 < H) := by
  obtain ⟨⟨p1, p2⟩, a1, a2⟩ := S
  unfold Sinking
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have k1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    refine ⟨⟨⟨?_, ?_⟩, by rw [e2]; exact ⟨a1, a2⟩⟩, fun h => ?_⟩
    · rw [k1]; nlinarith [mul_nonneg b0 a1, mul_nonneg (sub_nonneg.2 b1) p1]
    · rw [k2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 a2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p2)]
    · rw [k2]; exact SevenLastBadInside.mix_lt b0 b1 h a2
  · rw [e0] at a2
    have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
      have h := (service_view F D hu p1 (fun _ => p2) (D.lead' t) hS).2.1
      rw [h] at a2; exact lt_irrefl _ a2
    have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
      rintro ⟨H', hH⟩
      obtain ⟨f, -, hf, -⟩ := hu
      obtain rfl : H' = H := (hH.1 f (D.inner t hf)).symm.trans (F f hf).1
      obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b' l' (D.lead' t)
      linarith
    obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
    rw [e1]
    exact ⟨⟨⟨p1, p2⟩, (le_min (by norm_num) p1).trans m1, m2.trans_lt a2⟩, id⟩

/-- **From `Sinking` with all followers at rest a follower gets a new target**, or the start is over in time.  Nothing is asked of `l`. -/
theorem sinking_calls (S : Sinking r α c b' l' H s) (F : AllAt r α c H s) (O : Opn r α c e b b' l l' T) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ AllAt r α c H τ ∧ Sinking r α c b' l' H τ ∧ ∃ i, SevenLooseCut.Called r α c τ i := by
  have D := O.duo
  by_contra no
  push Not at no
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → AllAt r α c H τ ∧ Sinking r α c b' l' H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨F, S⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨F, S⟩ := ih (by omega)
      exact ⟨all_next F D fun i hi hl => by_contra fun ne => no τ hτ (by omega) F S i ⟨D.inner τ hi, hl, ne⟩, (S.next F D hu).1⟩
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ l').2 < H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact S.2.2
    | succ τ hτ ih =>
      intro a
      obtain ⟨F, S⟩ := run τ (by omega) (by omega)
      exact (S.next F D hu).2 (ih (by omega))
  obtain ⟨f, -, hf, -⟩ := id hu
  refine SevenLastHomeAlone.blind_over (g := f) (y := H) (v := v) O hB hN hJ hf ?_ ?_ (fun τ a1 a2 => (run τ (by omega) a2).1 f hf) (epochs_earlier (by omega) hE)
  · rintro τ a1 a2 ⟨H', hH⟩
    obtain rfl : H' = H := (hH.1 f (D.inner τ hf)).symm.trans ((run τ (by omega) a2).1 f hf).1
    obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b' l' (D.lead' τ)
    linarith [low τ a1 a2]
  · intro τ a1 a2 _ hS
    obtain ⟨F, S⟩ := run τ (by omega) a2
    have h := (service_view F D hu S.1.1 (fun _ => S.1.2) (D.lead' τ) hS).2.1
    have := low τ a1 a2
    rw [h] at this; exact lt_irrefl _ this

/-- A bad look of `l'` from its end: its target is `Past` the home line, or `l'` is `Sinking`, straight down. -/
theorem bad_end (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') (hg : Fo r α c g)
    (gH : (plc r α c t g).2 = H) (hp : plc r α c t l' = (b', H)) :
    plc r α c (t + 1) l' = (b', H) ∧ (Past b' H (tgt r α c (t + 1) l') ∨ Sinking r α c b' l' H (t + 1)) := by
  have D := O.duo
  have B := look_end O ht hl hH hS hg gH hp
  have p' : plc r α c (t + 1) l' = (b', H) := by rw [(D.look hl).2.1]; exact hp
  refine ⟨p', ?_⟩
  rcases B.1.eq_or_lt with z | z
  · refine .inr ⟨by rw [p']; exact ⟨(offs_base D.b0').ge, le_rfl⟩, z.le, B.lt z.symm⟩
  · exact .inl ⟨z, B.2⟩

/-! ## 4. Item (1): `Crossing` without its third alternative, and without `Rising` -/

/-- **`Crossing` with two alternatives**: all followers rest on `H`; and (a) `l'` rests exactly at its end, looks, and has the good view of a service on `H`; or (b) a follower gets a new target, while `l'` rests at its end or is
`Sinking`. -/
structure Cross (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  hues : Hues r α c
  foll : AllAt r α c H t
  base : (plc r α c t l').1 = b' ∧ (plc r α c t l').2 ≤ H
  lead : offs b (plc r α c t l).1 ≤ 0
  why : ((plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) ∧ Serve w.1.col (plc r α c t) (plc r α c t) H ∧ r.Looks t l' ∧ Snd w.1.col (plc r α c t) l') ∨
    ((∃ i, SevenLooseCut.Called r α c t i) ∧ ((plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) ∨ Sinking r α c b' l' H t))

theorem Cross.crossing (h : Cross r α c b b' l l' H t) : Crossing r α c b b' l l' H t :=
  ⟨h.hues, h.foll, h.base, h.lead, h.why.imp (fun h => ⟨h.1.1, h.2.1, l', .inr rfl, h.2.2⟩) fun h => .inl h.1⟩

/-- While a follower gets a new target no leader is outside. -/
theorem called_in (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : SevenLooseCut.Called r α c t i) (hp : Leads (plc r α c t) β p) : offs β (plc r α c t p).1 ≤ 0 :=
  not_lt.1 fun o => h.2.2 (SevenLastInsideOld.out_still O ht h.1 (O.duo.look h.2.1).2.2 hp o)

/-- The epochs of `rest_cross`. -/
def restEpochs (J N : ℕ) : ℕ := 1 + (1 + goneEpochs J N)

/-- **All followers and `l'` at rest, two colours or more: over in time, or `Cross`.**  Nothing is asked of `l`, nor of its target. -/
theorem rest_cross (F : AllAt r α c H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (restEpochs J N) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Cross r α c b b' l l' H τ := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have still : ∀ {τ}, s ≤ τ → τ ≤ T → AllAt r α c H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → AllAt r α c H (τ + 1) := fun {τ} h1 h2 F hr =>
    all_next F D fun i hi hl => by_contra fun ne => by
      have hc : SevenLooseCut.Called r α c τ i := ⟨D.inner τ hi, hl, ne⟩
      exact no τ h1 h2 ⟨hu, F, by rw [hr.1]; exact ⟨rfl, le_rfl⟩, called_in O h2 hc (D.lead τ), .inr ⟨⟨i, hc⟩, .inl hr⟩⟩
  -- `l'` does not look
  have quiet : ∀ {τ}, s ≤ τ → τ < u → AllAt r α c H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → ¬ r.Looks τ l' := fun {τ} h1 h2 F hr hl => by
    have o : offs b' (plc r α c τ l').1 = 0 := by rw [hr.1]; exact offs_base D.b0'
    have hH : ¬ ∃ H, HomeX (plc r α c τ) H := by
      rintro ⟨H', hH⟩
      obtain rfl : H' = H := (hH.1 g (D.inner τ C.foll.1)).symm.trans (F g C.foll.1).1
      exact home_ends O hB hN hJ hH (fun f hf => (F f hf).2) hr C.foll.1 (epochs_fewer (epochs_earlier h2.le hE) (Nat.le_add_left _ _))
    have hS : ¬ Snd w.1.col (plc r α c τ) l' := fun hS => by
      obtain ⟨k1, -, k3⟩ := service_view F D hu o.ge (fun _ => by rw [hr.1]) (D.lead' τ) hS
      exact no τ h1 (by omega) ⟨hu, F, by rw [hr.1]; exact ⟨rfl, le_rfl⟩, k1, .inl ⟨hr, k3, hl, hS⟩⟩
    have F' := still h1 (by omega) F hr
    obtain ⟨p', h | h⟩ := bad_end O (by omega) hl hH hS C.foll.1 (F g C.foll.1).1 hr.1
    · exact past_out C ((mostly_of F').holds D hu C) p' h O hB hN hJ (epochs_earlier (by omega) hE)
    · obtain ⟨x, x1, x2, Fx, Sx, i, hc⟩ := sinking_calls h F' O hu hB hN hJ (epochs_fewer (epochs_earlier (by omega) hE) (Nat.le_add_left _ _))
      have ho := le_antisymm (called_in O x2 hc (D.lead' x)) Sx.1.1
      exact no x (by omega) x2 ⟨hu, Fx, ⟨offs_inj D.b0' (ho.trans (offs_base D.b0').symm), Sx.1.2⟩, called_in O x2 hc (D.lead x), .inr ⟨⟨i, hc⟩, .inr Sx⟩⟩
  have run : ∀ τ, s ≤ τ → τ ≤ u → AllAt r α c H τ ∧ plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨F, hr⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨F, hr⟩ := ih (by omega)
      refine ⟨still hτ (by omega) F hr, ?_⟩
      rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2, hr.1, hr.2]
        exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
      · exact absurd hl (quiet hτ (by omega) F hr)
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨F', hr'⟩ := run v v1 (by omega)
  exact quiet v1 (by omega) F' hr' vl

/-- **Item (1): `Inside` with any colours is over in time, or `Cross`**: no false start, no `Rising`, no third alternative, no `hueEpochs`. -/
theorem inside_cross (h : Inside r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (keepEpochs J N + restEpochs J N) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Cross r α c b b' l l' H τ := by
  by_cases hu : Hues r α c
  · exact rest_cross h.foll h.home O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_left _ _))
  · exact (inside_one h O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_right _ _))).elim

/-! ## 5. The smaller residual -/

/-- **What is left of `Crossing`, a condition on the state and the event at `t`**: every follower rests on `H` or was sent down in the half of `l` (`Mostly`), and `l'` is on its base column.  Either `l'` rests exactly at its end, and
(i) it looks and has the good view of a service on `H` while another robot has an old target; or (ii) a robot reads a final phase while a follower is not `Near` `H`; or (iii) there is a homecoming on `H` and a follower has a target off `H`.
Or (iv) `l'` goes down, `l` is above `H` with its place or its target, and a follower gets a new target or is not at rest on `H`. -/
structure Spoilt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  hues : Hues r α c
  foll : Mostly r α c b H t
  base : (plc r α c t l').1 = b' ∧ (plc r α c t l').2 ≤ H
  why : ((plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) ∧
      ((r.Looks t l' ∧ Snd w.1.col (plc r α c t) l' ∧ Serve w.1.col (plc r α c t) (plc r α c t) H ∧ ∃ j, j ≠ l' ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ((∃ Z, Reads r α c t Z) ∧ ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f) ∨
        (HomeX (plc r α c t) H ∧ ∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ H))) ∨
    (Sinking r α c b' l' H t ∧ (H < (plc r α c t l).2 ∨ H < (tgt r α c t l).2) ∧ ((∃ i, SevenLooseCut.Called r α c t i) ∨ ∃ f, Fo r α c f ∧ ¬ At r α c H t f))

/-- **`Served` with the leaders exchanged**: over in time, or `Lift`. -/
theorem served_lift (S : Served r α c b' b l' l H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Trio r α c b' g k q)
    (hE : r.EpochsBetween (servedEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u, t ≤ u ∧ u ≤ T ∧ Lift r α c b' b l' l H u := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  obtain ⟨u, a1, a2, h⟩ := S.ends (O.mono (t := T₁) (epochs_le hE₂)).symm n8 hu hB.symm hN hJ C.foll.1 C.own.1 (trio_two C hu).1 hE₁
  obtain ⟨v, b1, b2, h'⟩ := halfway_or_lift h O.symm n8 hu hB.symm hN hJ (epochs_earlier a2 hE₂)
  exact ⟨v, a1.trans b1, b2, h'⟩

/-- **`l'` goes down from its end or is below `H`**, the followers `Mostly` at rest: over in time, or `Lift`, or `Spoilt`, case (iv). -/
theorem sinking_spoilt (S : Sinking r α c b' l' H s) (home' : (plc r α c s l').1 = b') (F : Mostly r α c b H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (goneEpochs J N + (servedEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1))) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Spoilt r α c b b' l l' H τ) := by
  have D := O.duo
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have low : ∀ {τ}, s ≤ τ → Sinking r α c b' l' H τ → Mostly r α c b H τ → (plc r α c τ l).2 ≤ H ∧ (tgt r α c τ l).2 ≤ H →
      r.EpochsBetween (servedEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1)) τ T → ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Spoilt r α c b b' l l' H τ) := fun h1 S F h2 hE => by
    obtain ⟨u, a1, a2, h⟩ := served_lift ⟨F, S.1, S.2, h2⟩ O n8 hu hB hN hJ C hE
    exact ⟨u, h1.trans a1, a2, .inl h⟩
  have high : ∀ {τ}, ¬ ((plc r α c τ l).2 ≤ H ∧ (tgt r α c τ l).2 ≤ H) → H < (plc r α c τ l).2 ∨ H < (tgt r α c τ l).2 := fun h => by
    rcases not_and_or.1 h with h | h
    exacts [.inl (not_le.1 h), .inr (not_le.1 h)]
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h1 := epochs_le hE₁
  have h2 := epochs_le hE₂
  by_cases A : AllAt r α c H s
  · obtain ⟨τ, a1, a2, A', S', i, hc⟩ := sinking_calls S A (O.mono (t := T₁) h2) hu hB hN hJ hE₁
    by_cases h : (plc r α c τ l).2 ≤ H ∧ (tgt r α c τ l).2 ≤ H
    · exact low a1 S' (mostly_of A') h (epochs_earlier a2 hE₂)
    · have ho := le_antisymm (called_in O (a2.trans h2) hc (D.lead' τ)) S'.1.1
      exact ⟨τ, a1, a2.trans h2, .inr ⟨hu, mostly_of A', ⟨offs_inj D.b0' (ho.trans (offs_base D.b0').symm), S'.1.2⟩, .inr ⟨S', high h, .inl ⟨i, hc⟩⟩⟩⟩
  · by_cases h : (plc r α c s l).2 ≤ H ∧ (tgt r α c s l).2 ≤ H
    · exact low le_rfl S F h (epochs_earlier h1 hE₂)
    · unfold SevenLastHomeOutCalled.AllAt at A
      push Not at A
      exact ⟨s, le_rfl, h1.trans h2, .inr ⟨hu, F, ⟨home', S.1.2⟩, .inr ⟨S, high h, .inr A⟩⟩⟩

/-- The epochs of `mostly_spoilt`. -/
def spoiltEpochs (J N S : ℕ) : ℕ := 1 + ((1 + goneEpochs J N) + (servedEpochs J N + keptEpochs J N S))

/-- **`l'` rests at its end, every follower rests on `H` or was sent down in the half of `l`**, two colours or more: over in time, or `Lift`, or `Spoilt`.  Nothing is asked of `l`, nor of its target. -/
theorem mostly_spoilt (F : Mostly r α c b H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (spoiltEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Spoilt r α c b b' l l' H τ) := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have still : ∀ {τ}, s ≤ τ → τ ≤ T → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → Mostly r α c b H (τ + 1) := fun {τ} h1 h2 F hr =>
    F.next O h2 n8 hu (by rw [hr.1]) fun h => (no τ h1 h2).2 ⟨hu, F, by rw [hr.1]; exact ⟨rfl, le_rfl⟩, .inl ⟨hr, .inr (.inl h)⟩⟩
  -- `l'` does not look
  have quiet : ∀ {τ}, s ≤ τ → τ < u → Mostly r α c b H τ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) → ¬ r.Looks τ l' := fun {τ} h1 h2 F hr hl => by
    have base : (plc r α c τ l').1 = b' ∧ (plc r α c τ l').2 ≤ H := by rw [hr.1]; exact ⟨rfl, le_rfl⟩
    have gH := (F.holds D hu C).1.1
    have left := (no τ h1 (by omega)).2
    have hH : ¬ ∃ H, HomeX (plc r α c τ) H := by
      rintro ⟨H', hH⟩
      obtain rfl : H' = H := (hH.1 g (D.inner τ C.foll.1)).symm.trans gH
      by_cases rest : ∀ f, Fo r α c f → (tgt r α c τ f).2 = H'
      · exact home_ends O hB hN hJ hH rest hr C.foll.1 (epochs_fewer (epochs_earlier h2.le hE) (by omega))
      · push Not at rest
        exact left ⟨hu, F, base, .inl ⟨hr, .inr (.inr ⟨hH, rest⟩)⟩⟩
    have hS : ¬ Snd w.1.col (plc r α c τ) l' := fun hS => by
      obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
      have tm := SevenLastMono.team_in D z z'
      obtain ⟨a, ha, -, Y, hI | hF⟩ := id hS
      · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' τ) hI (D.lead' τ) base.1).1
        rw [hr.1] at top
        have top : H = Y := top
        subst top
        refine left ⟨hu, F, base, .inl ⟨hr, .inl ⟨hl, hS, (SevenSeenService.serve_of tm (D.lead' τ) hI).1, ?_⟩⟩⟩
        by_contra st
        push Not at st
        refine O.opn τ (by omega) (rest_over D tm (D.lead' τ) hI fun j => ?_)
        by_cases hj : j = l'
        · rw [hj]; exact hr.2.trans hr.1.symm
        · exact st j hj
      · by_cases hn : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H τ j
        · obtain ⟨f, f', hf, hf', hc⟩ := id hu
          exact hc (one_hue (SevenLastHomeOutFalse.gap_final D (D.lead' τ) hF hf) (SevenLastHomeOutFalse.gap_final D (D.lead' τ) hF hf') (SevenLastHomeOutLess.Near.close D n8 hn hf hf' hc))
        · push Not at hn
          exact left ⟨hu, F, base, .inl ⟨hr, .inr (.inl ⟨⟨Y, .inr ⟨b', l', a, D.lead' τ, hl, ha, hF⟩⟩, hn⟩)⟩⟩
    have F' := still h1 (by omega) F hr
    have E' := epochs_earlier (show τ + 1 ≤ u by omega) hE
    obtain ⟨p', h | h⟩ := bad_end O (by omega) hl hH hS C.foll.1 gH hr.1
    · exact past_out C (F'.holds D hu C) p' h O hB hN hJ (epochs_fewer E' (by omega))
    · obtain ⟨x, x1, x2, h⟩ := sinking_spoilt h (by rw [p']) F' O n8 hu hB hN hJ (epochs_fewer E' (by omega))
      exact h.elim (no x (by omega) x2).1 (no x (by omega) x2).2
  have run : ∀ τ, s ≤ τ → τ ≤ u → Mostly r α c b H τ ∧ plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨F, hr⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨F, hr⟩ := ih (by omega)
      refine ⟨still hτ (by omega) F hr, ?_⟩
      rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2, hr.1, hr.2]
        exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
      · exact absurd hl (quiet hτ (by omega) F hr)
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨F', hr'⟩ := run v v1 (by omega)
  exact quiet v1 (by omega) F' hr' vl

/-- **From `Cross` on: over in time, or `Lift`, or `Spoilt`.** -/
theorem cross_spoilt (h : Cross r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (spoiltEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Spoilt r α c b b' l l' H τ) := by
  have go := fun hr => mostly_spoilt (mostly_of h.foll) hr O n8 h.hues hB hN hJ hE
  rcases h.why with ⟨hr, -⟩ | ⟨-, hr | S⟩
  · exact go hr
  · exact go hr
  · exact sinking_spoilt S h.base.1 (mostly_of h.foll) O n8 h.hues hB hN hJ (epochs_fewer hE (by unfold spoiltEpochs; omega))

/-- **`Inside` with any colours: over in time, or `Lift`, or `Spoilt`.** -/
theorem inside_spoilt (h : Inside r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (keepEpochs J N + spoiltEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Lift r α c b' b l' l H τ ∨ Spoilt r α c b b' l l' H τ) := by
  by_cases hu : Hues r α c
  · exact mostly_spoilt (mostly_of h.foll) h.home O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_left _ _))
  · exact (inside_one h O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_right _ _))).elim

/-- **`Lift` needs leaders of one colour that no follower has**: so it is excluded if some follower has the colour of `l`. -/
theorem no_lift (hue : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l) : ¬ Lift r α c b' b l' l H t := fun h => by
  obtain ⟨f, hf, hc⟩ := hue
  exact h.apart.2 f hf (hc.trans h.apart.1.symm)

/-! ## 6. Two colours in the half of `l'` -/

/-- **All followers and `l'` at rest, two colours in the half of `l'`**: over in time, or at the next look of `l'` it rests at its end (`HalfServed`), and there is a homecoming on `H` with a target of a follower off `H`, or a service on `H`
with an old target of another robot. -/
theorem rest_split (F : AllAt r α c H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (h2 : TwoIn r α c b') (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween ((1 + goneEpochs J N) + goneEpochs J N) s T) :
    ∃ σ ≤ T, HalfServed r α c b' l' H s σ ∧ ((HomeX (plc r α c σ) H ∧ ∃ f, Fo r α c f ∧ (tgt r α c σ f).2 ≠ H) ∨
      (Serve w.1.col (plc r α c σ) (plc r α c σ) H ∧ Snd w.1.col (plc r α c σ) l' ∧ ∃ j, j ≠ l' ∧ tgt r α c σ j ≠ plc r α c σ j)) := by
  have D := O.duo
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1 := epochs_le hE₂
  have S := split_of D n8 h2 fun f hf _ => F f hf
  obtain ⟨σ, hσ, W⟩ := half_serves (O.mono (t := T₁) T1) hB hN hJ S hr hE₁
  refine ⟨σ, hσ.trans T1, W, ?_⟩
  have hr' : plc r α c σ l' = (b', H) ∧ tgt r α c σ l' = (b', H) := W.home
  -- the followers of the half of `l'` are on `H`
  have on : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → (plc r α c σ f).2 = H := fun f hf ho => by
    rcases W.way f hf ho with ⟨⟨β, -, -, h3⟩, -⟩ | ⟨-, h, -⟩
    · rw [h3, (F f hf).1, (F f hf).2]; ring
    · refine (W.rows f hf ho).resolve_right fun k => ?_
      have k1 := rowOf_le w.1.col H f
      have k2 := (abs_le.1 h).1
      rw [k] at k2
      linarith
  obtain ⟨f, f', ⟨hf, of⟩, ⟨hf', of'⟩, hc⟩ := id h2
  by_cases hH : ∃ H, HomeX (plc r α c σ) H
  · obtain ⟨H', hH⟩ := hH
    obtain rfl : H' = H := (hH.1 f (D.inner σ hf)).symm.trans (on f hf of)
    refine .inl ⟨hH, ?_⟩
    by_contra rest
    push Not at rest
    exact home_ends O hB hN hJ hH rest hr' hf (epochs_earlier hσ hE₂)
  · have hS := W.view.resolve_left hH
    obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
    have tm := SevenLastMono.team_in D z z'
    obtain ⟨a, ha, -, Y, hI | hF⟩ := id hS
    · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' σ) hI (D.lead' σ) (by rw [hr'.1])).1
      rw [hr'.1] at top
      have top : H = Y := top
      subst top
      refine .inr ⟨(SevenSeenService.serve_of tm (D.lead' σ) hI).1, hS, ?_⟩
      by_contra st
      push Not at st
      refine O.opn σ (hσ.trans T1) (rest_over D tm (D.lead' σ) hI fun j => ?_)
      by_cases hj : j = l'
      · rw [hj]; exact hr'.2.trans hr'.1.symm
      · exact st j hj
    · exact absurd (one_hue (SevenLastHomeOutFalse.gap_final D (D.lead' σ) hF hf) (SevenLastHomeOutFalse.gap_final D (D.lead' σ) hF hf')
        (by rw [on f hf of, on f' hf' of', sub_self, abs_zero]; norm_num)) hc

/-! ## 7. The residual of case B -/

/-- **What is left after a homecoming with all followers at rest**: between `s` and `T` a false start, or `Rising`, or `Lift` with the leaders exchanged, or `Spoilt`. -/
def Left (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Spoilt r α c b b' l l' H τ)

/-- The epochs of `left_of`. -/
def leftEpochs (J N S : ℕ) : ℕ := keepEpochs J N + spoiltEpochs J N S

/-- `SevenLastHomeOutArrived.Left` up to `σ`, and `leftEpochs` more: `Inside` is replaced by `Lift` or `Spoilt`. -/
theorem left_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutArrived.Left r α c b b' l l' H s σ)
    (hE : r.EpochsBetween (leftEpochs J N (SevenStartEnds.size δ w.1)) σ T) : Left r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · obtain ⟨x, x1, x2, x3⟩ := inside_spoilt h3 O n8 hB hN hJ (epochs_earlier h2 hE)
    exact .inr ⟨x, h1.trans x1, x2, .inr x3⟩

/-- **`OutLast` with `Lift` or `Spoilt` in place of `Inside`.** -/
structure OutSpoilt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ Left r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- `OutLast` up to `σ`, and `leftEpochs` more. -/
theorem outSpoilt_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutArrived.OutLast r α c b b' l l' X t σ)
    (hE : r.EpochsBetween (leftEpochs J N (SevenStartEnds.size δ w.1)) σ T) : OutSpoilt r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, left_of O n8 hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **`OutSpoilt` is contained in `OutCalled`.** -/
theorem OutSpoilt.outCalled (h : OutSpoilt r α c b b' l l' X t T) : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  refine ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, ?_⟩, h4⟩) id⟩
  rcases h3 with h3 | h3 <;> exact h3.1

/-- The epochs of `over_or_homeSpoilt`. -/
def lastEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutArrived.lastEpochs n κ ρ B J N S + leftEpochs J N S

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutSpoilt`, or `InLess` as it is. -/
def HomeSpoilt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutSpoilt r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeSpoilt` for one of the leaders. -/
theorem over_or_homeSpoilt (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (lastEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeSpoilt r α c b b' l l' t T ∨ HomeSpoilt r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold lastEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutArrived.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outSpoilt_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outSpoilt_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time

end SevenLastHomeOutCrossing

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
