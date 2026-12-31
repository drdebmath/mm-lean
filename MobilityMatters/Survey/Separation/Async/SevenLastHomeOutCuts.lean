module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSpoiled
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalf
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRegained

@[expose] public section


/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Spoilt` is cut to `Cuts`, `Lifts` to `Plunge` or a `Reunion`

Hub task 7901, after 7875 (`SevenLastHomeOutSpoiled.lean`), with the tools of 7890 (`SevenLastHomeOutHalf.lean`) and 7891 (`SevenLastHomeOutRegained.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: from `Rising` the start is
over in time, or the run comes to a `Reunion`, a `Plunge` or `Cuts`.  None of the three is shown to end here, nor shown to be impossible.  With exactly two colours only `Cuts` is left.

`SevenLastHomeOutSpoiled.lean` left `Lifts` (leaders `Apart`, both home, one of them has a final view for a height above `H`) and `Spoilt` (`l` rests at `(b, H)` and a leader looks at a service on `H` that the pending targets do not fit).

## Results

1. **`rising_cuts`**: from `Rising`, over in time, or some later state is a `Reunion`, a `Plunge` or `Cuts`.
2. **`Cuts`**, a condition on one state.  It is `Spoilt` (a field, so the containment holds by definition) and six more conditions, which are proved for the first `Spoils` after `Rising`:
   `course` (`l'` is on one ray with its target, or its target is straight below or level and further out); `inside` (if the leaders are `Apart`, `l'` is inside with its place or its target); `low` (the half of `l'` does not hold `H`, with any number of colours, while
   `l'` is on or below its home line with its target below it); `fit` (if no follower is the only one that differs in colour, an old target outside of `l'` at its end is not the only misfit); `mixed` (if the half of `l` is `Mixed`, the state is `Spoiled`);
   `state` (if not, it is `Stays` for a `Crew`).
3. **`Plunge`**, a condition on one state, with `Lifts` as a field: only `l` looks, `l'` is exactly at `(b', H)` with an old target inside, on the ray to a signal point, and all followers are exactly on their rows under one height above `H`.
   The other states of `Lifts` on the course of `l'` lead to a `Reunion` in time (`lifts_out`).
4. **`rising_hue_cuts`, `rising_two_cuts`**: if some follower has the colour of `l`, or with exactly two colours, only `Cuts` is left.
5. **`leaving_ends`**: if `l'` is exactly at its end with an old target outside, not above `H`, and everything else is in order for `H`, the start is over in time, if no follower is the only one that differs in colour from the others.
6. **`Cuts.place`**: in `Cuts` `l'` is exactly at `(b', H)`, or strictly inside and strictly below `H`, by at most `1/3`.
7. **The residual** (`over_or_homeCuts`): `over_or_homeLeaves` with `Reunion` or `Plunge` in place of `Lifts`, and `Cuts` in place of `Spoilt`.

**What is smaller.**  `Cuts` is contained in `Spoilt`, and `Plunge` in `Lifts`.  In a run that is not over (*Open* below) no state is over, so the states taken out are not states that are over already; they are states from which the start is over in time, or a `Reunion`
comes.  No run that reaches one of them is given.  A `Reunion` is **not** contained in `Lifts`: it is the residual of `SevenLastHomeOutHalf.lean`, at a later time, and hub task 7905.  So the new residual as a whole is not contained in the old one
(`CutLeaves.leaves` says exactly this).

## Why

* **The first state** `u` after `Rising` that is `Lifts` or `Spoils` is taken (for a `Mixed` half of `l`: the first `Spoiled`).  Before `u` every good view of `l` is a final view that keeps it on its base column, so `l` never gets a target inside (`aim_next`); and every good
  view of `l'` is a service on `H`, or a final view that sends it down or keeps it.
* **The course of `l'`** (`course_look`, `course_next`).  A service gives `l'` a target on the ray that it is on.  A bad look or a homecoming gives a target level or straight down.  So `l'` stays on its course, or it comes outside with its target outside,
  not above `H`, beside a follower that rests on `H`; this ends (`out_ends`).
* **If no leader is inside** and the leaders are `Apart`, `apart_reunion` applies.  This gives `inside`, and it leaves of `Lifts` only `l'` on a ray with its target inside.  Then `l'` does not look, and the final view of `l` has `l'` below the height of the view, where no
  follower has its colour; so by the rule for the other leader all followers are exactly on their rows.
* **`fit`**: `l'` stays at its end until it moves; then it is outside, and a follower rests on `H`, or one rests and another is above or below it (`Leaving.uneven`).  Both end, by `gone_ends` and by `Gone.ends`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before
`t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Rests* is `hg`, `gH` (the follower `g` is on `H`).  *Pairs* is `tw : ∀ j, Fo j → Two j` (no follower is the only one that differs in colour).  `hE` gives the number of epochs that is
named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeCuts`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeCuts` for one of the two leaders; `homeCutsEpochs` |
| `outCuts_of` | Open (no `ht`), Eight, Low, `h : OutLast` up to `T₁`, `hE` from `T₁` | PROVED: `OutCuts`; `leaveCutsEpochs` |
| `cutLeaves_of_left` | Open (no `ht`), Eight, Low, `h : Left` up to `T₁`, `hE` from `T₁` | PROVED: `CutLeaves`; `leaveCutsEpochs` |
| `CutLeaves.two` | `h : CutLeaves`, `h2` (exactly two colours) | PROVED: a false start, `Inside` or `Cuts` |
| `CutLeaves.leaves` | `h : CutLeaves` | PROVED: `Leaves`, or a `Reunion` |
| **`rising_two_cuts`** | Open (no `ht`), Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, `hE` | PROVED: `Cuts` at some `u`; `risingCutsEpochs` |
| **`rising_hue_cuts`** | Open (no `ht`), Eight, `hue` (some follower has the colour of `l`), Low, `h : Rising` at `s`, `hE` | PROVED: `Cuts` at some `u`; `risingCutsEpochs` |
| **`rising_cuts`** | Open (no `ht`), Eight, Low, `h : Rising` at `s`, `hE` | PROVED: `Reunion`, `Plunge` or `Cuts` at some `u`; `risingCutsEpochs` |
| `Cuts.place` | `h : Cuts`, Duo, Eight | PROVED, one state |
| **`cuts_of`** | `S : Spoils` at `t`, `k : Course`, `mixed` (`Spoiled` if the half of `l` is `Mixed`), `state` (`Stays` for a `Crew` if not), Open (no `ht`), Eight, Low, `hE` | PROVED: a `Reunion` in time, or `Cuts` at `t`; `cutEpochs` |
| **`lifts_out`** | `L : Lifts` at `t`, `st` (`Stays` for a `Crew`), `a` (the target of `l` is not inside), `k : Course`, Open (no `ht`), Eight, Low, `hE` | PROVED: a `Reunion` in time, or `Plunge` at `t`; `apartEpochs` |
| `kept_run` | Open (no `ht`), Eight, `hu : Hues`, `hM : Mixed`, `hg`, `og`, `tg` (`g` is a follower of the half of `l`, not the only one that differs in colour), Low, at `s`: `K₀ : Kept`, `o₀`, `a₀` (`l` is not inside with its place and its target), `c₀ : Course`; `no` (no `Spoiled` before `u`), `hE` from `u` | PROVED: the same up to `u`; `goneEpochs` |
| `stays_run` | Open (no `ht`), `C : Crew`, Low, at `s`: `K₀ : Stays`, `a₀` (the target of `l` is not inside), `c₀ : Course`; `no` (no `Lifts` or `Spoils` before `u`), `hE` from `u` | PROVED: the same up to `u`; `goneEpochs` |
| **`leaving_ends`** | `S : Leaving` at `s`, Open (no `ht`), Pairs, `P0` (the old target is outside and not above `H`), Low, `hE` | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `Leaving.next` | `S : Leaving`, Duo, Pairs, `P0` | PROVED, one event |
| `Leaving.uneven` | `S : Leaving`, Duo, Pairs | PROVED, one state |
| `fit_over` | Open, `tm : Team`, `h` (the targets fit a service on `H`) | PROVED: contradiction, so over |
| `aim_next` | Duo, `o`, `a` (`l` is not inside with its place and its target), `good` (after a good view the target of `l` is on its base column) | PROVED, one event |
| `out_ends` | Open (no `ht`), Low, `p`, `z` (`l'` is outside and not above `H`, with its place and its target), Rests (also the target of `g` is on `H`), `hE` | PROVED: contradiction, so over in time; `goneEpochs` |
| **`course_next`** | Open, Rests, `h : Course`, `good` (a good view of `l'` is a service on `H`, or `l'` stays on its base column and does not go up) | PROVED, one event |
| `course_look` | Open, `hl` (`l'` looks), Rests, `h : Course`, `good` as above | PROVED, one look |
| `ray_look` | Duo, `hl` (`l'` looks), `tm : Team`, Rests, `V` (the places are a service on `H`) | PROVED, one look |
| `Course.place` | `h : Course`, Duo | PROVED, one state |
| `ray_in` | Duo, `hf` (`f` is in the half of `l'`), `x0 : 0 ≤ x` | PROVED: numbers |
| `point_in` | Duo, `hf` (`f` is in the half of `l'`) | PROVED: numbers |
| `point_at` | Duo, `hf` (`f` is a follower) | PROVED: the signal point does not change in time |
| `point`, `Ray`, `Bend`, `Course`, `Leaving`, `Uneven`, `Plunge`, `Cuts`, `CutLeaves`, `OutCuts`, `HomeCuts`, `cutEpochs`, `risingCutsEpochs`, `leaveCutsEpochs`, `homeCutsEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  The files before this one are accepted and were not changed.  `Leaving.next` repeats the proof of `Held.next` of `SevenLastHomeOutRegained.lean` under weaker conditions (no follower on its row is asked for); `rising_cuts` repeats the setup
of `rising_spoils`; section 7 is section 8 of `SevenLastHomeOutSpoiled.lean` with the new states.

**Not covered here.**

* **`Cuts`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  So items (1) and (2) of the task are cut, not closed, also with exactly two colours.  In `Cuts` there are left: `l'` inside, or at its
  end with an old target inside; an old target of a follower that does not fit; `l'` at its end with only its own old target outside, if one follower is the only one that differs in colour; `l'` with its target straight down, while its half does not hold `H`.
  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H`.
* **`Plunge`**: what follows it, and whether it occurs; only with a follower of the colour of `l`, so also with exactly two colours, it is excluded.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task.  So item (3) of the task is not closed.
* **`Inside`**: `Arrived` with the place or the target of `l` strictly inside, taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `OutCuts` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `HomeCuts` is stated for one only.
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

namespace SevenLastHomeOutCuts

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenNoSink (looks_same)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues Two)
open SevenLastHomeOutBack (Past Edge Falsely gone_ends goneEpochs loneEpochs look_home)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll Beneath)
open SevenLastHomeOutFoll (HalfHolds)
open SevenLastHomeOutFalse (Mixed half_two)
open SevenLastHomeOutHalfway (InHalf Crew Apart crew_of)
open SevenLastHomeOutArrived (Rising Inside Left lastEpochs breaks_at)
open SevenLastHomeOutRising (Sunk Spoiled at_end)
open SevenLastHomeOutMeets (Below)
open SevenLastHomeOutHalf (Free Reunion apart_reunion apart_symm apartEpochs low_apart lowEpochs steepMoves)
open SevenLastHomeOutLift (rank_ne)
open SevenLastHomeOutRegained (Gone look_order no_signal_home signal_one)
open SevenLastHomeOutSpoiled

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' f i j p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X Z β : ℝ} {P : ℝ × ℝ}

/-! ## 1. The course of `l'` -/

/-- The signal point under `H` of the leader with base `b'` for the follower `f`, for the true colour of `f`. -/
def point (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (f : Fin w.1.n) : ℝ × ℝ := signalFor w.1.col (plc r α c 0) b' H f

/-- **`l'` is on a ray, with its target**: both are on the way from `(b', H)` to the signal point for one follower of its half. -/
def Ray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  ∃ f, InHalf r α c b' f ∧ ∃ x y : ℝ, (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) ∧ plc r α c t l' = onWay b' H (point r α c b' H f) x ∧ tgt r α c t l' = onWay b' H (point r α c b' H f) y

/-- **`l'` leaves its ray**: it is not outside and not above `H`, and its target is straight below, or level and further out, or its place. -/
structure Bend (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  inn : offs b' (plc r α c t l').1 ≤ 0
  top : (plc r α c t l').2 ≤ H
  out : offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1
  down : (tgt r α c t l').2 ≤ (plc r α c t l').2
  one : (tgt r α c t l').1 = (plc r α c t l').1 ∨ (tgt r α c t l').2 = (plc r α c t l').2

/-- **The course of `l'`**, a condition on one state. -/
def Course (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop := Ray r α c b' l' H t ∨ Bend r α c b' l' H t

theorem point_at (D : Duo r α c e b b' l l') (hf : Fo r α c f) (t : ℕ) : signalFor w.1.col (plc r α c t) b' H f = point r α c b' H f := by
  unfold point signalFor; rw [D.column t hf]

theorem point_in (D : Duo r α c e b b' l l') (hf : InHalf r α c b' f) : offs b' (point r α c b' H f).1 < 0 ∧ (point r α c b' H f).2 < H := by
  have h := SevenRowGroups.sig_point (Ξ := H) D.n5 D.even (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf.1⟩ hf.2 (D.inner 0 hf.1).foll (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
  exact ⟨h.1, h.2.1⟩

/-- A point of a ray is not outside and not above `H`; on the base column it is the end. -/
theorem ray_in (D : Duo r α c e b b' l l') (hf : InHalf r α c b' f) {x : ℝ} (x0 : 0 ≤ x) : offs b' (onWay b' H (point r α c b' H f) x).1 ≤ 0 ∧ (onWay b' H (point r α c b' H f) x).2 ≤ H ∧
    (0 ≤ offs b' (onWay b' H (point r α c b' H f) x).1 → x = 0) := by
  obtain ⟨h1, h2⟩ := point_in (H := H) D hf
  have e1 : offs b' (onWay b' H (point r α c b' H f) x).1 = x * offs b' (point r α c b' H f).1 := by
    show offs b' (b' + x * (_ - b')) = _
    rw [offs_mix D.b0', offs_base D.b0']; ring
  have e2 : (onWay b' H (point r α c b' H f) x).2 = H + x * ((point r α c b' H f).2 - H) := rfl
  rw [e1, e2]
  exact ⟨by nlinarith, by nlinarith, fun h => by by_contra h0; nlinarith [x0.lt_of_ne (Ne.symm h0)]⟩

theorem Course.place (h : Course r α c b' l' H t) (D : Duo r α c e b b' l l') : offs b' (plc r α c t l').1 ≤ 0 ∧ (plc r α c t l').2 ≤ H := by
  rcases h with ⟨f, hf, x, y, hx, -, ex, -⟩ | h
  · rw [ex]; exact ⟨(ray_in D hf hx.1).1, (ray_in D hf hx.1).2.1⟩
  · exact ⟨h.inn, h.top⟩

/-- **A look of `l'` at a service on `H`** gives it a target on the ray that it is on. -/
theorem ray_look (D : Duo r α c e b b' l l') (hl : r.Looks t l') (tm : Team (plc r α c t) w.1.col e) (hg : Fo r α c g) (gH : (plc r α c t g).2 = H)
    (V : Service.InOrder w.1.col (plc r α c t) (plc r α c t) H) : Ray r α c b' l' H (t + 1) := by
  obtain ⟨-, e1, hT⟩ := D.look hl
  rcases (look_order tm V hT rfl).1 with ⟨S, -⟩ | F
  · obtain ⟨f, hf, ho, x, y, x0, x1, y0, y1, ex, ey, -⟩ := S.lead b' l' (D.lead' t)
    rw [Function.update_self] at ey
    have fo : Fo r α c f := D.inner 0 (inner_of tm hf)
    rw [point_at D fo] at ex ey
    exact ⟨f, ⟨fo, by rw [← D.column t fo]; exact ho⟩, x, y, ⟨x0, x1⟩, ⟨y0, y1⟩, by rw [e1]; exact ex, ey⟩
  · exfalso
    have h1 := (abs_le.1 (F.foll g (D.inner t hg).foll).2.1).2
    have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    unfold gap rowOf row at h1
    linarith

/-- **One look of `l'`** on its course.  `good` says what a good view is: a service on `H`, or it stays on its base column and does not go up. -/
theorem course_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (h : Course r α c b' l' H t)
    (good : Snd w.1.col (plc r α c t) l' → Service.InOrder w.1.col (plc r α c t) (plc r α c t) H ∨
      ((plc r α c t l').1 = b' ∧ (tgt r α c (t + 1) l').1 = b' ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2)) : Course r α c b' l' H (t + 1) := by
  have D := O.duo
  obtain ⟨p1, p2⟩ := h.place D
  have e1 := (D.look hl).2.1
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨X, hX⟩ := hH
    obtain rfl : H = X := gH.symm.trans (hX.1 g (D.inner t hg))
    have L := hX.2.1 b' l' (D.lead' t)
    obtain ⟨L', h2⟩ := look_home D hl hX
    have z : offs b' (plc r α c t l').1 = 0 := le_antisymm p1 L.1.1
    have z' : offs b' (tgt r α c (t + 1) l').1 = 0 := le_antisymm (h2.trans p1) L'.1.1
    have q : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [L'.2, L.2, z, z']
    exact .inr ⟨by rw [e1]; exact p1, by rw [e1]; exact p2, by rw [e1, z, z'], by rw [e1]; exact q.le, .inr (by rw [e1]; exact q)⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    rcases good hS with V | ⟨h1, h2, h3⟩
    · exact .inl (ray_look D hl (SevenLastMono.team_in D z z') hg gH V)
    · exact .inr ⟨by rw [e1]; exact p1, by rw [e1]; exact p2, by rw [e1, h1, h2], by rw [e1]; exact h3, .inl (by rw [e1, h1, h2])⟩
  obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O ht hl hH hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  right
  have level : offs b' (plc r α c t l').1 ≤ o₁ → h₁ = (plc r α c t l').2 → Bend r α c b' l' H (t + 1) := fun k1 k2 => by
    have k3 := mul_nonneg b0 (sub_nonneg.2 k1)
    have k4 : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [q2, k2]; ring
    exact ⟨by rw [e1]; exact p1, by rw [e1]; exact p2, by rw [e1, q1]; linarith, by rw [e1]; exact k4.le, .inr (by rw [e1]; exact k4)⟩
  rcases hA with ⟨⟨k, -⟩, -⟩ | ⟨k, -⟩ | ⟨-, k2, k3⟩ | ⟨-, k2, k3⟩ | ⟨-, k1, k2, k3⟩
  · linarith
  · linarith
  · exact level (by rw [k2]; linarith) k3
  · exact level (by rw [k2]; linarith) k3
  · have k4 : offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 := by rw [q1, k2]; ring
    exact ⟨by rw [e1]; exact p1, by rw [e1]; exact p2, by rw [e1, k4], by rw [e1, q2, k3]; nlinarith [mul_nonneg b0 (sub_nonneg.2 k1.le)], .inl (by rw [e1]; exact offs_inj D.b0' k4)⟩

/-- **One event for `l'`**: it stays on its course, or it is outside with its target outside, and neither is above `H`. -/
theorem course_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (h : Course r α c b' l' H t)
    (good : r.Looks t l' → Snd w.1.col (plc r α c t) l' → Service.InOrder w.1.col (plc r α c t) (plc r α c t) H ∨
      ((plc r α c t l').1 = b' ∧ (tgt r α c (t + 1) l').1 = b' ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2)) :
    Course r α c b' l' H (t + 1) ∨ ((0 < offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 ≤ H) ∧ 0 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ H) := by
  have D := O.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
  swap
  · exact .inl (course_look O ht hl hg gH h (good hl))
  rcases h with ⟨f, hf, x, y, ⟨x0, x1⟩, ⟨y0, y1⟩, ex, ey⟩ | h
  · refine .inl (.inl ⟨f, hf, x + β * (y - x), y, ⟨?_, ?_⟩, ⟨y0, y1⟩, by rw [e1, ex, ey]; exact mix_onWay _ _ _ _ _ _, by rw [e2]; exact ey⟩)
    · nlinarith [mul_nonneg b0 y0, mul_nonneg (sub_nonneg.2 b1) x0]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 y1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 x1)]
  have k1 : (plc r α c (t + 1) l').1 = (plc r α c t l').1 + β * ((tgt r α c t l').1 - (plc r α c t l').1) := by rw [e1]; rfl
  have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
  have k3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [k1]; exact offs_mix D.b0' _ _ _
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have m1 := mul_nonneg b0 (sub_nonneg.2 h3)
  have m2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3)
  have m3 := mul_nonneg b0 (sub_nonneg.2 h4)
  have m4 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h4)
  have top : (plc r α c (t + 1) l').2 ≤ H := by rw [k2]; linarith
  have out : offs b' (plc r α c (t + 1) l').1 ≤ offs b' (tgt r α c (t + 1) l').1 := by rw [e2, k3]; linarith
  rcases le_or_gt (offs b' (plc r α c (t + 1) l').1) 0 with z | z
  · refine .inl (.inr ⟨z, top, out, by rw [e2, k2]; linarith, h5.imp (fun h => ?_) fun h => ?_⟩)
    · rw [e2, k1, h]; ring
    · rw [e2, k2, h]; ring
  · exact .inr ⟨⟨z, top⟩, z.trans_le out, by rw [e2]; linarith⟩

/-- **`l'` outside and not above `H`, with its target**, beside a follower that rests on `H`: over in time. -/
theorem out_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (p : 0 < offs b' (plc r α c s l').1 ∧ (plc r α c s l').2 ≤ H) (z : 0 < offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 ≤ H)
    (hg : Fo r α c g) (gH : (plc r α c s g).2 = H ∧ (tgt r α c s g).2 = H) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have m : ∀ {o : ℝ}, 0 < o → 0 < min (2 / 5) o := fun h => lt_min (by norm_num) h
  exact gone_ends O hB hN hJ ⟨p.1, by linarith [m p.1, p.2]⟩ ⟨z.1, .inl (by linarith [m z.1, z.2])⟩ hg gH hE

/-- **One event for `l`**, not inside with its place and its target: it stays so, if after a good view it stays on its base column. -/
theorem aim_next (D : Duo r α c e b b' l l') (o : 0 ≤ offs b (plc r α c t l).1) (a : 0 ≤ offs b (tgt r α c t l).1)
    (good : r.Looks t l → Snd w.1.col (plc r α c t) l → (tgt r α c (t + 1) l).1 = b) : 0 ≤ offs b (plc r α c (t + 1) l).1 ∧ 0 ≤ offs b (tgt r α c (t + 1) l).1 := by
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine ⟨?_, a⟩
    show 0 ≤ offs b (_ + β * (_ - _))
    rw [offs_mix D.b0]
    nlinarith [mul_nonneg b0 a, mul_nonneg (sub_nonneg.2 b1) o]
  rw [e1]
  refine ⟨o, ?_⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨X, hX⟩ := hH
    exact (look_home D.symm hl hX).1.1.1
  by_cases hS : Snd w.1.col (plc r α c t) l
  · rw [good hl hS, offs_base D.b0]
  · exact (le_min (by norm_num) o).trans (D.symm.bad_mono hl ⟨hH, hS⟩).1

/-- If all targets fit a service on `H`, the start is over. -/
theorem fit_over (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (tm : Team (plc r α c t) w.1.col e) (h : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) H) : False :=
  O.opn t ht (.inl ((Service.clean_iff O.duo.n5 O.duo.two w.2.2.2).2 ⟨(O.duo.stay t).framed, fun _ _ hp => tm.lead_near hp, H, h⟩))

/-! ## 2. `l'` at its end with its target outside, everything else in order -/

/-- **All but the target of `l'` is in order**: `l'` is at `(b', H)` with the target `P`; with the target `(b', H)` instead the state would be in order for `H`.  (`SevenLastHomeOutRegained.Held` without the follower on its row.) -/
structure Leaving (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (P : ℝ × ℝ) (t : ℕ) : Prop where
  place : plc r α c t l' = (b', H)
  aim : tgt r α c t l' = P
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', H)) H

/-- A follower rests on `H`, or a follower rests and another one is above it, or below it, with its place and its target. -/
def Uneven (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Prop :=
  (∃ g, Fo r α c g ∧ (plc r α c t g).2 = H ∧ (tgt r α c t g).2 = H) ∨ ∃ i j, Fo r α c i ∧ Fo r α c j ∧ (tgt r α c t j).2 = (plc r α c t j).2 ∧
    (((plc r α c t i).2 < (plc r α c t j).2 ∧ (tgt r α c t i).2 < (plc r α c t j).2) ∨ ((plc r α c t j).2 < (plc r α c t i).2 ∧ (plc r α c t j).2 < (tgt r α c t i).2))

/-- **In such a state the followers are `Uneven`**, if no follower is the only one that differs in colour from the others. -/
theorem Leaving.uneven (S : Leaving r α c b' H e l' P t) (D : Duo r α c e b b' l l') (tw : ∀ j, Fo r α c j → Two r α c j) : Uneven r α c H t := by
  have tm := S.team
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have nl : ∀ {f}, Fo r α c f → f ≠ l' := fun hf => ne_of tm (fo hf) (D.lead' t)
  rcases S.order.1 with ⟨Sv, -⟩ | F
  · -- a service: at most one follower is under way
    have key : ∀ {f}, Fo r α c f → (tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)) ∨
        (Own b (plc r α c t f).1 ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b H f) := fun {f} hf => by
      rcases (Sv.foll f (fo hf)).2 with h | ⟨-, -, -, β, p, hp, ho, hs, -⟩
      · rw [Function.update_of_ne (nl hf)] at h; exact .inl h
      · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨ho, hs⟩
        · exact absurd hs (no_signal_home tm D.even hp.1 S.place (fo hf) ho)
    obtain ⟨f, f', hf, hf', hc, h, h'⟩ : ∃ f f', Fo r α c f ∧ Fo r α c f' ∧ w.1.col f ≠ w.1.col f' ∧ (tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)) ∧
        (tgt r α c t f' = plc r α c t f' ∧ ((plc r α c t f').2 = H ∨ (plc r α c t f').2 = rowOf w.1.col H f')) := by
      by_cases h : ∃ k, Fo r α c k ∧ Own b (plc r α c t k).1 ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b H k
      · obtain ⟨k, hk, ok, sk⟩ := h
        obtain ⟨f, f', n1, n2, hf, hf', hc⟩ := tw k hk
        exact ⟨f, f', hf, hf', hc, (key hf).resolve_right fun h => n1 (signal_one tm (D.lead t).1 (fo hf) h.1 (fo hk) ok h.2 sk),
          (key hf').resolve_right fun h => n2 (signal_one tm (D.lead t).1 (fo hf') h.1 (fo hk) ok h.2 sk)⟩
      · push Not at h
        obtain ⟨k, hk⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
        obtain ⟨f, f', -, -, hf, hf', hc⟩ := tw k hk
        exact ⟨f, f', hf, hf', hc, (key hf).resolve_right fun k => h f hf k.1 k.2, (key hf').resolve_right fun k => h f' hf' k.1 k.2⟩
    rcases h.2 with h2 | h2
    · exact .inl ⟨f, hf, h2, by rw [h.1]; exact h2⟩
    rcases h'.2 with h3 | h3
    · exact .inl ⟨f', hf', h3, by rw [h'.1]; exact h3⟩
    refine .inr ⟨f, f', hf, hf', by rw [h'.1], ?_⟩
    rw [h.1, h2, h3]
    unfold rowOf row
    rcases rank_ne hc with k | k
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  · -- a final phase: the followers off their rows have one colour
    have ups : ∀ {f}, Fo r α c f → Function.update (tgt r α c t) l' (b', H) f = tgt r α c t f := fun hf => Function.update_of_ne (nl hf) _ _
    have eg : ∀ {f}, Fo r α c f → gap w.1.col (Function.update (tgt r α c t) l' (b', H)) H f = (tgt r α c t f).2 - rowOf w.1.col H f := fun hf => by unfold gap; rw [ups hf]
    obtain ⟨k, hk⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    obtain ⟨f, f', -, -, hf, hf', hc⟩ := tw k hk
    have main : ∀ {i j}, Fo r α c i → Fo r α c j → w.1.col i ≠ w.1.col j → gap w.1.col (plc r α c t) H j = 0 → gap w.1.col (Function.update (tgt r α c t) l' (b', H)) H j = 0 →
        Uneven r α c H t := fun {i j} hi hj hc h1 h2 => by
      rw [eg hj] at h2
      unfold gap at h1
      obtain ⟨-, h3, h4⟩ := F.foll i (fo hi)
      rw [eg hi] at h4
      unfold gap at h3
      obtain ⟨h3, h3'⟩ := abs_le.1 h3
      obtain ⟨h4, h4'⟩ := abs_le.1 h4
      refine .inr ⟨i, j, hi, hj, by linarith, ?_⟩
      unfold rowOf row at *
      rcases rank_ne hc with k | k
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    by_cases h : gap w.1.col (plc r α c t) H f ≠ 0 ∨ gap w.1.col (Function.update (tgt r α c t) l' (b', H)) H f ≠ 0
    · have h' : ¬ (gap w.1.col (plc r α c t) H f' ≠ 0 ∨ gap w.1.col (Function.update (tgt r α c t) l' (b', H)) H f' ≠ 0) := fun h' => hc ((F.order f (fo hf) h).1 f' (fo hf') h').symm
      push Not at h'
      exact main hf hf' hc h'.1 h'.2
    · push Not at h
      exact main hf' hf (Ne.symm hc) h.1 h.2

/-- **One event**: `l'` stays at its end and the rest stays in order, or `l'` is outside and the followers are `Uneven`. -/
theorem Leaving.next (S : Leaving r α c b' H e l' P t) (D : Duo r α c e b b' l l') (tw : ∀ j, Fo r α c j → Two r α c j) (P0 : 0 < offs b' P.1 ∧ P.2 ≤ H) :
    Leaving r α c b' H e l' P (t + 1) ∨ ((0 < offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 ≤ H) ∧ tgt r α c (t + 1) l' = P ∧ Uneven r α c H (t + 1)) := by
  have tm := S.team
  by_cases hk : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hk
    obtain ⟨e0, e1, hT⟩ := D.look hi
    have il : i ≠ l' := by
      rintro rfl
      rw [S.aim, S.place] at e0
      have := P0.1
      rw [e0, offs_base D.b0'] at this
      exact lt_irrefl _ this
    have keep : ∀ k, k ≠ i → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
      rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd (looks_same h'.1 hi) hk
    refine .inl ⟨by rw [e1]; exact S.place, by rw [keep l' il.symm]; exact S.aim, by rw [e1]; exact tm, ?_⟩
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
    have ey : ∀ k, (plc r α c (t + 1) k).2 = (plc r α c t k).2 + a k * ((tgt r α c t k).2 - (plc r α c t k).2) := fun k => by rw [ep k]; rfl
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
      exact ⟨pl, by rw [et l']; exact S.aim, st, by rw [show tgt r α c (t + 1) = tgt r α c t from funext et]; exact so⟩
    · right
      have ap := lt_of_le_of_ne (a0 l') (Ne.symm h0)
      refine ⟨⟨?_, ?_⟩, by rw [et l', S.aim], ?_⟩
      · rw [ep l', S.aim, S.place]
        show 0 < offs b' (b' + a l' * (P.1 - b'))
        rw [offs_mix D.b0', offs_base D.b0', zero_add, sub_zero]
        exact mul_pos ap P0.1
      · rw [ey l', S.aim, S.place]
        show H + a l' * (P.2 - H) ≤ H
        nlinarith [P0.2]
      · rcases S.uneven D tw with ⟨g, hg, h1, h2⟩ | ⟨i, j, hi, hj, h1, h2⟩
        · exact .inl ⟨g, hg, by rw [ey g, h1, h2]; ring, by rw [et g]; exact h2⟩
        · have q : (plc r α c (t + 1) j).2 = (plc r α c t j).2 := by rw [ey j, h1]; ring
          refine .inr ⟨i, j, hi, hj, by rw [et j, h1, q], ?_⟩
          rw [q, ey i, et i]
          exact h2.imp (fun h => ⟨SevenLastBadInside.mix_lt (a0 i) (a1 i) h.1 h.2, h.2⟩) fun h => ⟨SevenGoodForever.lt_mix (a0 i) (a1 i) h.1 h.2, h.2⟩

/-- **`l'` exactly at its end with an old target outside, everything else in order for `H`**: over in time, if no follower is the only one that differs in colour from the others. -/
theorem leaving_ends (S : Leaving r α c b' H e l' P s) (O : Opn r α c e b b' l l' T) (tw : ∀ j, Fo r α c j → Two r α c j) (P0 : 0 < offs b' P.1 ∧ P.2 ≤ H) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → Leaving r α c b' H e l' P t ∨ ∃ τ, τ ≤ t ∧ ((0 < offs b' (plc r α c τ l').1 ∧ (plc r α c τ l').2 ≤ H) ∧ tgt r α c τ l' = P ∧ Uneven r α c H τ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact .inl S
    | succ t ht ih =>
      rcases ih with h1 | ⟨τ, h1, h2⟩
      · exact (h1.next D tw P0).imp id fun h => ⟨t + 1, le_rfl, h⟩
      · exact .inr ⟨τ, by omega, h2⟩
  rcases all x x1 with h | ⟨τ, h1, h2, h3, h4⟩
  · have := h.place
    rw [x3, S.aim] at this
    have h0 := P0.1
    rw [this, offs_base D.b0'] at h0
    exact lt_irrefl _ h0
  · have E' := epochs_earlier (by omega : τ ≤ u) hE
    rcases h4 with ⟨g, hg, h4⟩ | ⟨i, j, hi, hj, h4, h5⟩
    · exact out_ends O hB hN hJ h2 (by rw [h3]; exact P0) hg h4 E'
    · exact Gone.ends (y := (plc r α c τ j).2) ⟨⟨h2.1, by rw [h3]; exact P0.1⟩, ⟨rfl, h4⟩, h5⟩ O hi hj hB hN hJ (epochs_fewer E' (by unfold goneEpochs; omega))

/-! ## 3. Up to the first `Lifts` or `Spoils` -/

/-- **While neither `Lifts` nor `Spoils` holds**: `Stays` lasts, the target of `l` is not inside, and `l'` keeps its course. -/
theorem stays_run (O : Opn r α c e b b' l l' T) (C : Crew r α c b g g') (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K₀ : Stays r α c b b' l l' g g' H s) (a₀ : 0 ≤ offs b (tgt r α c s l).1) (c₀ : Course r α c b' l' H s)
    (no : ∀ τ, s ≤ τ → τ < u → ¬ (Lifts r α c b b' l l' H τ ∨ Spoils r α c b b' l l' H τ)) (hE : r.EpochsBetween (goneEpochs J N) u T) :
    ∀ τ, s ≤ τ → τ ≤ u → Stays r α c b b' l l' g g' H τ ∧ 0 ≤ offs b (tgt r α c τ l).1 ∧ Course r α c b' l' H τ := by
  have D := O.duo
  have uT := epochs_le hE
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => ⟨K₀, a₀, c₀⟩
  | succ τ hτ ih =>
    intro h
    obtain ⟨K, a, k⟩ := ih (by omega)
    obtain ⟨n1, n2⟩ := not_or.1 (no τ hτ (by omega))
    obtain ⟨o', a'⟩ := aim_next D K.side a fun hl hS => by
      rcases K.good O (by omega) C n1 (D.lead τ) hl hS with ⟨p1, V, -, -⟩ | ⟨-, -, h, -⟩
      · exfalso
        obtain ⟨z, z'⟩ := in_of_snd D hS
        by_cases hC : Service.InOrder w.1.col (plc r α c τ) (tgt r α c τ) H
        · exact fit_over O (by omega) (SevenLastMono.team_in D z z') hC
        · exact n2 ⟨K.half, K.low, K.other, .inl ⟨hl, hS⟩, ⟨p1, (D.look hl).1.trans p1⟩, V, hC⟩
      · exact h
    have K' := K.next O (by omega) C n1 o'
    rcases course_next O (by omega) C.mg.1 (K.rest g (.inl rfl)).1 k (fun hl hS => by
      rcases K.good O (by omega) C n1 (D.lead' τ) hl hS with ⟨-, V, -, -⟩ | ⟨-, h⟩
      exacts [.inl V, .inr h]) with k' | ⟨h1, h2⟩
    · exact ⟨K', a', k'⟩
    · exact (out_ends O hB hN hJ h1 h2 C.mg.1 (K'.rest g (.inl rfl)) (epochs_earlier h hE)).elim

/-- **The same for a `Mixed` half of `l`**, up to the first `Spoiled`, with `Kept` of `SevenLastHomeOutRising.lean`. -/
theorem kept_run (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hM : Mixed r α c b) (hg : Fo r α c g) (og : Own b (plc r α c 0 g).1) (tg : Two r α c g) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K₀ : SevenLastHomeOutRising.Kept r α c b' l' H s) (o₀ : 0 ≤ offs b (plc r α c s l).1) (a₀ : 0 ≤ offs b (tgt r α c s l).1) (c₀ : Course r α c b' l' H s)
    (no : ∀ τ, s ≤ τ → τ < u → ¬ Spoiled r α c b b' l l' H τ) (hE : r.EpochsBetween (goneEpochs J N) u T) :
    ∀ τ, s ≤ τ → τ ≤ u → SevenLastHomeOutRising.Kept r α c b' l' H τ ∧ (0 ≤ offs b (plc r α c τ l).1 ∧ 0 ≤ offs b (tgt r α c τ l).1) ∧ Course r α c b' l' H τ := by
  have D := O.duo
  have uT := epochs_le hE
  have ns : ∀ τ, ¬ SevenLastHomeOutRising.Stalled r α c b b' l l' H τ := fun τ h => h.not_mixed D n8 hM
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => ⟨K₀, ⟨o₀, a₀⟩, c₀⟩
  | succ τ hτ ih =>
    intro h
    obtain ⟨K, ⟨o, a⟩, k⟩ := ih (by omega)
    have oa := aim_next D o a fun hl hS => by
      exfalso
      obtain ⟨p1, V, -, -⟩ := K.good D n8 hu (ns τ) o (D.lead τ) hl hS
      obtain ⟨z, z'⟩ := in_of_snd D hS
      by_cases hC : Service.InOrder w.1.col (plc r α c τ) (tgt r α c τ) H
      · exact fit_over O (by omega) (SevenLastMono.team_in D z z') hC
      · exact no τ hτ (by omega) ⟨K, ⟨hl, hS⟩, ⟨p1, (D.look hl).1.trans p1⟩, V, hC⟩
    have K' := K.next O (by omega) n8 hu (ns τ) o hg og tg
    rcases course_next O (by omega) hg (K.rest D hg og tg).1 k (fun hl hS => .inl (K.good D n8 hu (ns τ) o (D.lead' τ) hl hS).2.1) with k' | ⟨h1, h2⟩
    · exact ⟨K', oa, k'⟩
    · exact (out_ends O hB hN hJ h1 h2 hg (K'.rest D hg og tg) (epochs_earlier h hE)).elim

/-! ## 4. `Lifts` -/

/-- **What is left of `Lifts` beside a `Reunion`, a condition on one state**: `Lifts`, and it is `l` that looks; `l'` is still exactly at `(b', H)`, with an old target inside, on the ray to the signal point for a follower of its half; and all followers are
exactly on their rows under one height above `H`. -/
structure Plunge (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  lifts : Lifts r α c b b' l l' H t
  state : ∃ g g', Crew r α c b g g' ∧ Stays r α c b b' l l' g g' H t
  look : r.Looks t l
  aim : 0 ≤ offs b (tgt r α c t l).1
  place : plc r α c t l' = (b', H)
  dive : ∃ f, InHalf r α c b' f ∧ ∃ y : ℝ, (0 < y ∧ y ≤ 1) ∧ tgt r α c t l' = onWay b' H (point r α c b' H f) y
  rows : ∃ Z, H < Z ∧ ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col Z f

/-- **`Lifts` on the course of `l'`**: over in time, or a `Reunion` comes, or it is a `Plunge`. -/
theorem lifts_out (L : Lifts r α c b b' l l' H t) (st : ∃ g g', Crew r α c b g g' ∧ Stays r α c b b' l l' g g' H t) (a : 0 ≤ offs b (tgt r α c t l).1) (k : Course r α c b' l' H t)
    (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (apartEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ X v, t ≤ v ∧ v ≤ T ∧ Reunion r α c b b' l l' X v) ∨ Plunge r α c b b' l l' H t := by
  have D := O.duo
  have z : offs b (plc r α c t l).1 = 0 := by rw [L.home, offs_base D.b0]
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [L.home', offs_base D.b0']
  by_cases a' : 0 ≤ offs b' (tgt r α c t l').1
  · exact .inl (apart_reunion O n8 hB hN hJ L.apart ⟨⟨z.ge, a⟩, z'.ge, a'⟩ hE)
  right
  rcases k with ⟨f, hf, x, y, ⟨x0, -⟩, ⟨y0, y1⟩, ex, ey⟩ | k
  swap
  · exact absurd (z'.ge.trans k.out) a'
  have hx : x = 0 := (ray_in D hf x0).2.2 (by rw [← ex, z'])
  have pl : plc r α c t l' = (b', H) := by rw [ex, hx]; unfold onWay; exact Prod.ext (by simp) (by simp)
  have yp : 0 < y := y0.lt_of_ne fun h => a' (by rw [ey, ← h]; unfold onWay; simp only [zero_mul, add_zero]; rw [offs_base D.b0'])
  obtain ⟨β, p, q, Z, ⟨hp, hl⟩, ⟨-, hF⟩, HZ⟩ := L.view
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · exact absurd (by rw [(D.look hl).1, z']) a'
  have ne : l' ≠ p := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (by rw [← h]; exact (D.lead' t).2))
  have tm := SevenLastMono.team_in D z.le z'.le
  -- no follower has the colour of `l'`
  have none : ∀ q' ∈ seenBy w.1.col (plc r α c t) p q, Foll w.1.n q'.1.1 → q'.2 ≠ (if l' = p then q else w.1.col l') := fun q' hq hf' hc => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have hf' : Foll w.1.n (plc r α c t j).1 := hf'
    have hc : (if j = p then q else w.1.col j) = (if l' = p then q else w.1.col l') := hc
    rw [ite_eq_right (ne_of tm hf' hp), ite_eq_right ne] at hc
    exact L.apart.2 j (D.inner 0 (inner_of tm hf')) (hc.trans L.apart.1.symm)
  refine ⟨L, st, hl, a, pl, ⟨f, hf, y, ⟨yp, y1⟩, ey⟩, Z, HZ, fun j hj => ?_⟩
  rcases hF.2 b' (D.lead' t).1 (plc r α c t l', if l' = p then q else w.1.col l') (Finset.mem_image.2 ⟨l', Finset.mem_univ _, rfl⟩) (D.lead' t).2 with
    ⟨⟨q', h1, h2, h3⟩, -⟩ | h | ⟨-, -, -, q', h1, h2, h3, -⟩ | ⟨h, -⟩
  · exact absurd h3 (none q' h1 h2)
  · exfalso
    have h : (plc r α c t l').2 = Z := congrArg Prod.snd h
    rw [pl] at h; simp only at h; linarith
  · exact absurd h3 (none q' h1 h2)
  · have hj' := (D.inner t hj).foll
    have h := h (plc r α c t j, if j = p then q else w.1.col j) (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩) hj'
    rw [ite_eq_right (ne_of tm hj' hp)] at h
    exact h

/-! ## 5. The cuts of `Spoilt` -/

/-- **The residual of `Spoilt`, a condition on one state**: `Spoilt`, and
* `course`: `l'` is on its course: with its target on one ray, or its target is straight below or level and further out;
* `inside`: if the leaders are `Apart`, `l'` is inside with its place or its target;
* `low`: not both: the half of `l'` holds `H` (one colour or more), and `l'` is on or below its home line with its target below it;
* `fit`: if no follower is the only one that differs in colour from the others, and `l'` is exactly at its end with its target outside, then something else does not fit the service either;
* `mixed`: if the half of `l` is `Mixed`, the state is `Spoiled`, so `l` looks and each follower is `Near` `H` or `Sent`;
* `state`: if not, it is `Stays`, for a `Crew` of two followers that rest on `H`. -/
structure Cuts (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  spoilt : Spoilt r α c b b' l l' H t
  course : Course r α c b' l' H t
  inside : Apart r α c l l' → offs b' (plc r α c t l').1 < 0 ∨ offs b' (tgt r α c t l').1 < 0
  low : ¬ (HalfHolds r α c b' H t ∧ Beneath b' H (plc r α c t l') ∧ Below b' H (tgt r α c t l'))
  fit : (∀ j, Fo r α c j → Two r α c j) → plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ¬ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', H)) H
  mixed : Mixed r α c b → Spoiled r α c b b' l l' H t
  state : ¬ Mixed r α c b → ∃ g g', Crew r α c b g g' ∧ Stays r α c b b' l l' g g' H t

/-- The epochs of `cuts_of`. -/
@[irreducible] def cutEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ :=
  (goneEpochs J N + loneEpochs n κ ρ B J N S) + (goneEpochs J N + lowEpochs J N S (steepMoves n κ ρ)) + (1 + goneEpochs J N) + apartEpochs J N S

/-- **The cuts**: `Spoils` on the course of `l'` is over in time, or a `Reunion` comes, or it is `Cuts`. -/
theorem cuts_of (S : Spoils r α c b b' l l' H t) (k : Course r α c b' l' H t) (mixed : Mixed r α c b → Spoiled r α c b b' l l' H t)
    (state : ¬ Mixed r α c b → ∃ g g', Crew r α c b g g' ∧ Stays r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (cutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ X v, t ≤ v ∧ v ≤ T ∧ Reunion r α c b b' l l' X v) ∨ Cuts r α c b b' l l' H t := by
  have D := O.duo
  unfold cutEpochs at hE
  have z : offs b (plc r α c t l).1 = 0 := by rw [S.rest.1, offs_base D.b0]
  have a : offs b (tgt r α c t l).1 = 0 := by rw [S.rest.2, offs_base D.b0]
  by_cases A : Apart r α c l l' ∧ 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  · exact .inl (apart_reunion O n8 hB hN hJ A.1 ⟨⟨z.ge, a.ge⟩, A.2⟩ (epochs_fewer hE (by omega)))
  refine .inr ⟨S.cut O n8 hB hN hJ (epochs_fewer hE (by omega)), k, fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_, fun tw p o V => ?_, mixed, state⟩
  · by_contra h'
    push Not at h'
    exact A ⟨h, h'⟩
  · exact A ⟨apart_symm (low_apart O.symm n8 hB.symm hN hJ h1 h2 h3 (epochs_fewer hE (by omega))), h2.1, h3.1⟩
  · exact leaving_ends ⟨p, rfl, SevenLastMono.team_in D z.le (k.place D).1, V⟩ O tw ⟨o, S.other.2⟩ hB hN hJ (epochs_fewer hE (by omega))

/-- Where `l'` is in `Cuts`: exactly at `(b', H)`, or strictly inside and strictly below `H`, by at most `1/3`. -/
theorem Cuts.place (h : Cuts r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) :
    plc r α c t l' = (b', H) ∨ (offs b' (plc r α c t l').1 < 0 ∧ H - 1 / 3 ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 < H) := by
  have S := h.spoilt.toSpoils
  obtain ⟨k1, k2⟩ := h.course.place D
  have tm := SevenLastMono.team_in D (by rw [S.rest.1, offs_base D.b0]) k1
  have on : ∀ {f x}, Foll w.1.n (plc r α c t f).1 → Own b' (plc r α c t f).1 → 0 ≤ x → x ≤ 1 → plc r α c t l' = onWay b' H (signalFor w.1.col (plc r α c t) b' H f) x →
      plc r α c t l' = (b', H) ∨ (offs b' (plc r α c t l').1 < 0 ∧ H - 1 / 3 ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 < H) := fun {f x} hf ho x0 x1 ex => by
    have fo : Fo r α c f := D.inner 0 (inner_of tm hf)
    have q := (SevenRowGroups.sig_point (Ξ := H) D.n5 D.even (D.lead' t).1 (tm.onCol hf) ho hf (rk_pos (mem_palette w.1.col f)) (rk_le _ _)).2.2.1
    have q : H - 1 / 3 ≤ (signalFor w.1.col (plc r α c t) b' H f).2 := q
    have e2 : (plc r α c t l').2 = H + x * ((signalFor w.1.col (plc r α c t) b' H f).2 - H) := congrArg Prod.snd ex
    rcases x0.eq_or_lt with x0 | x0
    · left; rw [ex, ← x0]; unfold onWay; exact Prod.ext (by simp) (by simp)
    · right
      rw [point_at D fo] at ex q e2
      have hf' : InHalf r α c b' f := ⟨fo, by rw [← D.column t fo]; exact ho⟩
      refine ⟨not_le.1 fun h => x0.ne' ((ray_in D hf' x0.le).2.2 (by rw [← ex]; exact h)), ?_, ?_⟩
      · rw [e2]; nlinarith
      · rw [e2]; nlinarith [(point_in (H := H) D hf').2]
  rcases S.serv.1 with ⟨Sv, -⟩ | F
  · obtain ⟨f, hf, ho, x, -, x0, x1, -, -, ex, -⟩ := Sv.lead b' l' (D.lead' t)
    exact on hf ho x0 x1 ex
  · exfalso
    obtain ⟨f, _, _, C⟩ := SevenLastHomeOutCalled.trio_ex D.symm n8
    have hf := C.foll.1
    have hx := (S.half f ⟨hf, C.own.1⟩).1
    have h1 := (abs_le.1 (F.foll f (D.inner t hf).foll).2.1).2
    have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
    have h3 := (abs_le.1 hx).1
    unfold gap rowOf row at h1
    linarith

/-! ## 6. From `Rising` -/

/-- The epochs of `rising_cuts`. -/
@[irreducible] def risingCutsEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := (SevenLastHomeOutRising.risingEpochs J N + (1 + staysEpochs J N S)) + cutEpochs n κ ρ B J N S

/-- **From `Rising`: over in time, or a `Reunion`, or `Plunge`, or `Cuts`.** -/
theorem rising_cuts (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (risingCutsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ Plunge r α c b b' l l' H u ∨ Cuts r α c b b' l l' H u) := by
  have D := O.duo
  unfold risingCutsEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have O₁ := O.mono (epochs_le hE₂)
  obtain ⟨p, p'⟩ := h.ends
  have z : offs b (plc r α c s l).1 = 0 := by rw [p, offs_base D.b0]
  have z' : offs b' (plc r α c s l').1 = 0 := by rw [p', offs_base D.b0']
  have a : offs b (tgt r α c s l).1 = 0 := by rw [h.up.1, offs_base D.b0]
  have e0 := (D.look h.look.1).1
  have k : Course r α c b' l' H s := .inr ⟨z'.le, by rw [p'], by rw [e0], by rw [e0], .inl (by rw [e0])⟩
  have tm := SevenLastMono.team_in D z.le z'.le
  have reu : ∀ {u}, s ≤ u → (∃ X v, u ≤ v ∧ v ≤ T ∧ Reunion r α c b b' l l' X v) →
      ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ Plunge r α c b b' l l' H u ∨ Cuts r α c b b' l l' H u) := fun h1 ⟨X, v, h2, h3, h4⟩ => ⟨v, h1.trans h2, h3, .inl ⟨X, h4⟩⟩
  have Eg : ∀ {u}, u ≤ T₁ → r.EpochsBetween (goneEpochs J N) u T := fun h => epochs_fewer (epochs_earlier h hE₂) (by unfold cutEpochs; omega)
  by_cases hM : Mixed r α c b
  · obtain ⟨u₀, h1, h2, h3⟩ := SevenLastHomeOutRising.rising_mixed O₁ n8 hM hB hN hJ h (epochs_fewer hE₁ (Nat.le_add_right _ _))
    have ex : ∃ u, s ≤ u ∧ Spoiled r α c b b' l l' H u := ⟨u₀, h1, h3⟩
    have uT : Nat.find ex ≤ T₁ := (Nat.find_min' ex ⟨h1, h3⟩).trans h2
    obtain ⟨u1, L⟩ := Nat.find_spec ex
    have mn : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ Spoiled r α c b b' l l' H τ := fun τ h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
    generalize Nat.find ex = u at uT u1 L mn
    obtain ⟨g, -, hg, og, tg⟩ := half_two D n8 h.hues tm l
    obtain ⟨-, -, k'⟩ := kept_run O n8 h.hues hM hg og tg hB hN hJ (SevenLastHomeOutRising.kept_of_rising h D) z.ge a.ge k mn (Eg uT) u u1 le_rfl
    rcases cuts_of (spoils_of_spoiled L D) k' (fun _ => L) (fun n => absurd hM n) O n8 hB hN hJ (epochs_earlier uT hE₂) with R | R
    · exact reu u1 R
    · exact ⟨u, u1, uT.trans (epochs_le hE₂), .inr (.inr R)⟩
  obtain ⟨g, g', C⟩ := crew_of D n8 tm (by
    unfold Mixed at hM
    push Not at hM
    exact hM.imp fun i hi f f' h1 h2 h3 h4 h5 h6 => hi f f' h1 h2 ⟨h3, h5⟩ ⟨h4, h6⟩)
  have K := stays_of_kept (SevenLastHomeOutRising.kept_of_rising h D) D h.hues C z.ge (by rw [z']; exact fun h => absurd h (lt_irrefl _))
  obtain ⟨u₀, h1, h2, h3⟩ := rising_spoils O₁ n8 hB hN hJ h hE₁
  have ex : ∃ u, s ≤ u ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := ⟨u₀, h1, h3⟩
  have uT : Nat.find ex ≤ T₁ := (Nat.find_min' ex ⟨h1, h3⟩).trans h2
  obtain ⟨u1, L⟩ := Nat.find_spec ex
  have mn : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ (Lifts r α c b b' l l' H τ ∨ Spoils r α c b b' l l' H τ) := fun τ h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = u at uT u1 L mn
  obtain ⟨K', a', k'⟩ := stays_run O C hB hN hJ K a.ge k mn (Eg uT) u u1 le_rfl
  have E₂ := epochs_earlier uT hE₂
  rcases L with L | L
  · rcases lifts_out L ⟨g, g', C, K'⟩ a' k' O n8 hB hN hJ (epochs_fewer E₂ (by unfold cutEpochs; omega)) with R | R
    · exact reu u1 R
    · exact ⟨u, u1, uT.trans (epochs_le hE₂), .inr (.inl R)⟩
  · rcases cuts_of L k' (fun h => absurd h hM) (fun _ => ⟨g, g', C, K'⟩) O n8 hB hN hJ E₂ with R | R
    · exact reu u1 R
    · exact ⟨u, u1, uT.trans (epochs_le hE₂), .inr (.inr R)⟩

/-- **If some follower has the colour of `l`, only `Cuts` is left.** -/
theorem rising_hue_cuts (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hue : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (risingCutsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Cuts r α c b b' l l' H u := by
  obtain ⟨u, h1, h2, h3⟩ := rising_cuts O n8 hB hN hJ h hE
  obtain ⟨f, hf, hc⟩ := hue
  rcases h3 with ⟨X, h3⟩ | h3 | h3
  · exact absurd hc (h3.apart.2 f hf)
  · exact absurd hc (h3.lifts.apart.2 f hf)
  · exact ⟨u, h1, h2, h3⟩

/-- **With exactly two colours only `Cuts` is left.** -/
theorem rising_two_cuts (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (risingCutsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Cuts r α c b b' l l' H u :=
  rising_hue_cuts O n8 (SevenLastHomeOutHalfway.all_of_two h2 h.hues _ (mem_palette _ l)) hB hN hJ h hE

/-! ## 7. The residual of case B with both leaders home -/

/-- **`Leaves` with `Reunion` or `Plunge` in place of `Lifts`, and `Cuts` in place of `Spoilt`.** -/
def CutLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ Plunge r α c b b' l l' H τ ∨ Cuts r α c b b' l l' H τ)))

/-- `CutLeaves` is `Leaves`, or a `Reunion` comes. -/
theorem CutLeaves.leaves (h : CutLeaves r α c b b' l l' H s T) : Leaves r α c b b' l l' H s T ∨ ∃ X τ, s ≤ τ ∧ τ ≤ T ∧ Reunion r α c b b' l l' X τ := by
  rcases h with h | ⟨τ, h1, h2, h | ⟨hu, ⟨X, h⟩ | h | h⟩⟩
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨τ, h1, h2, .inl h⟩)
  · exact .inr ⟨X, τ, h1, h2, h⟩
  · exact .inl (.inr ⟨τ, h1, h2, .inr ⟨hu, .inl h.lifts⟩⟩)
  · exact .inl (.inr ⟨τ, h1, h2, .inr ⟨hu, .inr h.spoilt⟩⟩)

/-- With exactly two colours `CutLeaves` is a false start, or `Inside`, or `Cuts`. -/
theorem CutLeaves.two (h : CutLeaves r α c b b' l l' H s T) (h2 : (palette w.1.col).card = 2) :
    SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Inside r α c b b' l l' H τ ∨ Cuts r α c b b' l l' H τ) := by
  refine h.imp id fun ⟨τ, a1, a2, a3⟩ => ⟨τ, a1, a2, a3.imp id fun ⟨hu, k⟩ => ?_⟩
  have no : ¬ Apart r α c l l' := fun A => by have := A.three hu; omega
  rcases k with ⟨X, k⟩ | k | k
  exacts [absurd k.apart no, absurd k.lifts.apart no, k]

/-- The epochs that `cutLeaves_of_left` and `outCuts_of` need after the old bound. -/
@[irreducible] def leaveCutsEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := risingCutsEpochs n κ ρ B J N S + SevenLastHomeOutHalfway.dropEpochs J N S

/-- `Left` up to `T₁`, and `leaveCutsEpochs` more: `CutLeaves`. -/
theorem cutLeaves_of_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Left r α c b b' l l' H s T₁)
    (hE : r.EpochsBetween (leaveCutsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : CutLeaves r α c b b' l l' H s T := by
  have h1 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3 | a3⟩
  · exact .inl ⟨τ, a1, a2.trans h1, a3⟩
  · obtain ⟨u, v1, v2, v3⟩ := rising_cuts O n8 hB hN hJ a3 (epochs_earlier a2 (epochs_fewer hE (by unfold leaveCutsEpochs; omega)))
    exact .inr ⟨u, a1.trans v1, v2, .inr ⟨a3.hues, v3⟩⟩
  · exact .inr ⟨τ, a1, a2.trans h1, .inl a3⟩

/-- **`OutLeaves` with `CutLeaves` in place of `Leaves`.** -/
structure OutCuts (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `OutLast` up to `T₁`, and `leaveCutsEpochs` more: over in time, or `OutCuts`. -/
theorem outCuts_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutArrived.OutLast r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (leaveCutsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : OutCuts r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | h5
  · exact .inl ⟨⟨H, h5.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutLeaves_of_left O n8 hB hN hJ a3 hE⟩⟩, h6⟩
  · obtain ⟨k1, _, _, _, _, _, _, _, k2⟩ := SevenLastHomeOutHalfway.falsely_or_lift O n8 hB hN hJ h5 (epochs_earlier h3 (epochs_fewer hE (by unfold leaveCutsEpochs; omega)))
    obtain ⟨H, h5, h6, τ, h7, h8, h9⟩ := h5
    exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2.apart, k1⟩

/-- The epochs of `over_or_homeCuts`. -/
def homeCutsEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := lastEpochs n κ ρ B J N S + leaveCutsEpochs n κ ρ B J N S

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutCuts`, or `InLess` as it is. -/
def HomeCuts (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutCuts r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeCuts` for one of the leaders.  This is `over_or_homeLeaves` with `Reunion` or `Plunge` in place of `Lifts`, and `Cuts` in place of `Spoilt`. -/
theorem over_or_homeCuts (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (homeCutsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCuts r α c b b' l l' t T ∨ HomeCuts r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeCutsEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutArrived.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outCuts_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outCuts_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutCuts
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
