module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRising
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfway
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeets

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Stalled` is removed, `Spoiled` is cut

Hub task 7875, after 7861 (`SevenLastHomeOutRising.lean`) and with the tools of 7864 (`SevenLastHomeOutHalfway.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without
memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: from `Rising` the start is over in time, or the run comes to one of two states,
`Lifts` or `Spoilt`.  Neither is shown to end, nor shown to be impossible.  `Lifts` needs three colours or more, with both leaders of one colour that no follower has; so with exactly two colours only `Spoilt` is left.

`SevenLastHomeOutRising.lean` left `Stalled` (the places can be read as a final phase while some follower was sent down) and `Spoiled` (`l` looks at a service on `H` that the pending targets do not fit).

## Results

1. **`rising_spoils`**: from `Rising`, over in time, or some later state is `Lifts` or `Spoils`.  `Stalled` does not occur in the conclusion.
2. **`Lifts`**, a condition on one state: the leaders are `Apart` (one colour, which no follower has), both are on their base columns, and one of them looks and has a final view for a height above `H`.  It contains `Lift` of
   `SevenLastHomeOutHalfway.lean` (`lifts_of_lift`), which is another task.
3. **`Spoils`**, a condition on one state: `l` rests exactly at `(b, H)`; the places are those of a service on `H`, but the pending targets do not fit it; and `l` looks and has a good view, or `l'` does and some follower is more than `1/4` below `H`.  It
   contains `Spoiled` (`spoils_of_spoiled`), and it is wider in two ways: the look may be one of `l'`, and less is asked of the followers.
4. **`Spoilt`** (`Spoils.cut`, `rising_spoilt`): `Spoils` without two cases that end in time: `l'` and its target below its home line beside a half that holds `H` with two colours (`low_ends`); and `l'` at rest at its end with one `Lone` old target
   (`lone_rest`).  In `Spoils` `l'` or a follower has a pending target (`Spoils.who`).
5. **`rising_hue`, `rising_two`**: if some follower has the colour of `l`, or with exactly two colours, only `Spoilt` is left.
6. **`stalled_ends`**, item (2) of the task under two more conditions: from `Stalled`, if `l` is on a `Way` or `Done`, and `l'` has its target below `H` or some follower is more than `1/4` below `H`: over in time, or `Lifts`, or `Spoils`.
7. **The residual** (`over_or_homeLeaves`, item (3) up to these states): `over_or_homeRests` with `Lifts` or `Spoilt` in place of `Stalled` or `Spoiled`, and with `Falsely` only if the leaders are `Apart` and the half of `l` is not `Mixed`.

## Why

* **The state that lasts** (`Stays`, `Stays.next`).  Two robots `g`, `g'` of a `Crew` rest on `H` for ever; the half of `l` is within `1/4` of `H`; no follower is more than `1/4` above `H`; a follower more than `1/4` below `H` has its target there too; `l'` and
  its target are not above `H`.  A final view is allowed: it is a view with `g` exactly on its row (`Core.final`), so the followers that read it keep these conditions, and a leader that has it goes straight down or stays, unless the state is `Lifts`
  (`Core.good`).  That is why `Stalled` is not needed.
* **The ways of `l`** are those of `SevenLastHomeOutRising.lean` (`way_look`, `way_next`), with one more look: a final view above the home line sends `l` down.
* **If no way of `l` ends** (`Stays.ends`): after two epochs there is no homecoming any more, and `l` is off `(b, H)`, so every good view is final.  The bad looks of the leaders are counted by their potentials (`tally`), and a long stretch without one is over
  by `SevenSeenService.over_of_final`.
* **If `l` comes to rest exactly at `(b, H)`** (`stand_ends`): its next look is bad and sends it down or out, which ends (`stays_low`, `stays_leave`); or it is a service, which is `Over` or `Spoils`; or it is final and `l` stays.  In the last case the followers have
  two colours, so one of them is more than `1/4` below `H` (`Core.final_sunk`), and from then on `tally` applies, unless a leader sees a service, which is `Over` or `Spoils` again.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is
`K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Core* and *Stays* are these conditions at `t` for `g`, `g'`; *Crew* is `C : Crew` for them.
*None* is `no : ¬ Lifts` at `t`.  `hE` gives the number of epochs that is named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeLeaves`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeLeaves` for one of the two leaders; `homeLeavesEpochs` |
| `outLeaves_of` | Open (no `ht`), Eight, Low, `h : OutLast` up to `T₁`, `hE` from `T₁` | PROVED: `OutLeaves`; `leaveEpochs` |
| `leaves_of_left` | Open (no `ht`), Eight, Low, `h : Left` up to `T₁`, `hE` from `T₁` | PROVED: `Leaves`; `leaveEpochs` |
| `Leaves.two` | `h : Leaves`, `h2` (exactly two colours) | PROVED: no `Lifts` |
| **`rising_two`** | Open (no `ht`), Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, `hE` | PROVED: `Spoilt` at some `u`; `spoiltEpochs` |
| **`rising_hue`** | Open (no `ht`), Eight, `hue` (some follower has the colour of `l`), Low, `h : Rising` at `s`, `hE` | PROVED: `Spoilt` at some `u`; `spoiltEpochs` |
| **`rising_spoilt`** | Open (no `ht`), Eight, Low, `h : Rising` at `s`, `hE` | PROVED: `Lifts` or `Spoilt` at some `u`; `spoiltEpochs` |
| `Spoils.who` | `h : Spoils`, Duo | PROVED, one state |
| **`Spoils.cut`** | `h : Spoils` at `t`, Open (no `ht`), Eight, Low, `hE` | PROVED: `Spoilt` at `t`; `goneEpochs + loneEpochs` |
| **`rising_spoils`** | Open (no `ht`), Eight, Low, `h : Rising` at `s`, `hE` | PROVED: `Lifts` or `Spoils` at some `u`; `risingEpochs + (1 + staysEpochs)` |
| **`stalled_ends`** | `S : Stalled` at `s`, `h` (`l` is on a `Way` or `Done`), `aim₀` (`Sunk`, or the target of `l'` is below `H`), Open (no `ht`), Eight, Colours, Low, `hE` | PROVED: `Lifts` or `Spoils` at some `u`; `staysEpochs` |
| `stays_of_kept` | `K : SevenLastHomeOutRising.Kept`, Duo, Colours, Crew, `o` (`l` is not inside), `out` (if `l'` is outside, so is its target) | PROVED, one state |
| **`Stays.ends`** | Stays at `s`, `h : Way`, `aim₀` as above, Open (no `ht`), Eight, Colours, Crew, Low, `hE` | PROVED: `Lifts` or `Spoils` at some `u`; `staysEpochs` |
| `done_ends` | `h : Done` at `t`, `out` (if `l` is outside, so is its target), Stays, Open (no `ht`), Eight, Colours, Crew, Low, `hE` | PROVED: `Lifts` or `Spoils` at some `u`; `standEpochs` |
| `stand_ends` | Stays, Open (no `ht`), Eight, Colours, Crew, Low, `h` (`l` rests at `(b, H)`), `hE` | PROVED: `Lifts` or `Spoils` at some `u`; `standEpochs` |
| `stays_low` | Stays, Open (no `ht`), Eight, Crew, Low, `h1` (`l` is not above `H`), `h2` (its target is not inside and below `H`), `out` as in `done_ends`, `hE` | PROVED: `Lifts` at some `u`; `keptEpochs` |
| `stays_leave` | Stays, Open (no `ht`), Crew, Low, `no` (never `Lifts` from `t` to `T`), `h1` (`l` is at `(b, H)`), `h2 : Past` (its target), `hE` | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `tally` | Eight, Open (no `ht`), `hg` (`g` is a follower), `hB0`, `hR`, `hN` (the bound `B` for the leaders over the other robots), and from `v₀` to `T`: `calm` (no homecoming), `still` (`g` rests on `H`), `out` (a leader outside has its target outside), `good` (each good view of a leader is final, and it stays on its base column and does not rise); then `v₀ ≤ s`, a bound on the two potentials at `s`, and the epochs | PROVED: contradiction, so over in time; `tallyEpochs k N` |
| `aim_in` | Duo | PROVED, one state |
| `way_next` | `h : Way`, Core, Open, Crew, None | PROVED, one event |
| `way_look` | `h : Way`, Core, Open, Crew, None, `hl` (`l` looks) | PROVED, one look |
| `Stays.sunk_next` | Stays, Duo, `h : Sunk` | PROVED, one event |
| **`Stays.next`** | Stays, Open, Crew, None, `o` (`l` is not inside after the event) | PROVED, one event |
| `out_next` | Duo, `hH` (no homecoming), `h` (`l'` looks, or its target is outside if it is) | PROVED, one event |
| `Stays.look_foll` | Stays, Open, Crew, `hi`, `hl` (a follower looks) | PROVED, one look |
| **`Core.good`** | Core, Open, Crew, None, `hp`, `hl`, `hS` (a leader looks and has a good view) | PROVED, one look |
| `Core.final_sunk` | Core, Duo, Crew, Colours, `z` (`l` is not outside), `tm : Team`, `hp`, `hF` (a final view of a leader) | PROVED, one state |
| `Core.no_home` | Core, Duo, Crew, `home` (`l` is on its base column) | PROVED, one state |
| `Core.home_at` | Core, Duo, Crew, `h` (a homecoming) | PROVED, one state |
| `Core.final` | Core, Duo, Crew, `z` (`l` is not outside), `tm : Team`, `hp`, `hF` (a final view of a leader) | PROVED, one state |
| `Core.read` | Core, Duo, Crew, `tm : Team`, `V` (the view of a follower that reads a final phase) | PROVED, one state |
| `spoils_of_spoiled` | `h : Spoiled`, Duo | PROVED: `Spoils` |
| `lifts_of_lift` | `h : Lift` | PROVED: `Lifts` |
| `way_out`, `way_aim`, `way_still`, `done_side` | as stated | PROVED: numbers |
| `Core`, `Stays`, `Lifts`, `Spoils`, `Spoilt`, `Leaves`, `OutLeaves`, `HomeLeaves`, `tallyEpochs`, `standEpochs`, `staysEpochs`, `spoiltEpochs`, `leaveEpochs`, `homeLeavesEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  The files before this one are accepted and were not changed, so these lemmas repeat proofs from there under weaker conditions: `Core.read`, `Core.final`, the final part of `Core.good`, `tally` and `aim_in` from
`SevenLastHomeOutHalfway.lean` (`Kept.read`, `Kept.final`, `Kept.good`, `Kept.count`, `Kept.ends`); `Core.home_at`, the service part of `Core.good`, `way_look`, `way_next`, `stays_leave` and parts of `Stays.ends` from `SevenLastHomeOutRising.lean` (`Kept.home_at`,
`Kept.good`, `Way.look`, `Way.next`, `leave_ends`, `rising_ends`).  Section 8 is section 7 of that file with the new states.

**Not covered here.**

* **`Spoilt`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  So item (1) of the task is not done: `Spoiled` is cut, not closed.  `Spoilt` is not a part of `Spoiled`: it has the two
  cuts, but it allows a look of `l'` and asks less of the followers.  That it is rarer than `Spoiled` is not proved.
* **`Lifts`**: what follows it, and whether it occurs after `Rising`; only with a follower of the colour of `l`, so also with exactly two colours, it is excluded.  It contains `Lift`, which is open too and is its own task.
* **`Stalled` by itself**: `stalled_ends` asks for the way of `l` and for `aim₀`; from `Rising` they are not needed, as `rising_spoils` does not go through `Stalled`.
* **`Inside`**: `Arrived` with the place or the target of `l` strictly inside, taken over as it is; it is its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; it is its own task.
* Whether `OutLeaves` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeLeaves` is stated for one only.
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

namespace SevenLastHomeOutSpoiled

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenOver (lev_gap)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj offs_end)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeWide (height)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Reads pot pot_drop pot_end)
open SevenLastBadInside (mix_lt)
open SevenLastHomeOutLess (Fo Hues Two)
open SevenLastHomeOutBack (Past Edge Falsely Lone gone_ends goneEpochs loneEpochs look_home look_out)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll Beneath)
open SevenLastHomeOutFalse (Sent Mixed gap_final)
open SevenLastHomeOutHalfway (InHalf Middle Crew Apart Lift all_or_apart final_descend crew_of keptEpochs out_mix dist_sum)
open SevenLastHomeOutArrived (Rising Inside Left lastEpochs breaks_at)
open SevenLastHomeOutRising (Way Done Away Sunk Spoiled Stalled at_end home_stay serve_first min_nonneg)
open SevenLastHomeOutMeets (Below Split)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' f i j p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X Z β : ℝ} {a : Fin w.1.m} {q z : ℝ × ℝ}

/-! ## 1. The state -/

/-- **The places and targets that one look needs**: the half of `l` is within `1/4` of `H`, no follower is more than `1/4` above `H`, `g` and `g'` rest on `H`; `l` is not strictly inside; `l'` and its target are not above `H`.
This is `SevenLastHomeOutHalfway.Kept` without its conditions on the height and the target of `l`. -/
structure Core (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  half : ∀ j, InHalf r α c b j → |(plc r α c t j).2 - H| ≤ 1 / 4 ∧ |(tgt r α c t j).2 - H| ≤ 1 / 4
  low : ∀ j, Fo r α c j → (plc r α c t j).2 ≤ H + 1 / 4 ∧ (tgt r α c t j).2 ≤ H + 1 / 4
  rest : ∀ j, j = g ∨ j = g' → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H
  side : 0 ≤ offs b (plc r α c t l).1
  other : (plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H

/-- **The state that lasts**: `Core`; a follower more than `1/4` below `H` has its target there too; and `l'` has its target outside whenever it is outside. -/
structure Stays (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop extends Core r α c b b' l l' g g' H t where
  sunk : ∀ j, Fo r α c j → (plc r α c t j).2 < H - 1 / 4 → (tgt r α c t j).2 < H - 1 / 4
  out' : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1

/-- **A final view while the leaders are `Apart`, a condition on one state**: the leaders have one colour, which no follower has; the state is `Core`; both leaders are on their base columns; and a leader looks and has a final view for a height `Z` above `H`.
`SevenLastHomeOutHalfway.Lift` is the case that `l` is not above `H` and its target is below `H` (`lifts_of_lift`). -/
structure Lifts (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  apart : Apart r α c l l'
  core : ∃ g g', Crew r α c b g g' ∧ Core r α c b b' l l' g g' H t
  home : (plc r α c t l).1 = b
  home' : (plc r α c t l').1 = b'
  view : ∃ β p a Z, (Leads (plc r α c t) β p ∧ r.Looks t p) ∧ (a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) ∧ H < Z

theorem lifts_of_lift (h : Lift r α c b b' l l' H t) : Lifts r α c b b' l l' H t := by
  obtain ⟨h1, ⟨g, g', C, K⟩, h2, h3, β, p, a, Z, h4, h5, h6, -⟩ := h
  exact ⟨h1, ⟨g, g', C, K.half, K.low, K.rest, K.place.1, K.other⟩, h2, h3, β, p, a, Z, h4, h5, h6⟩

/-- **The residual of `Spoiled`, a condition on one state**: `l` rests exactly at `(b, H)`; the places are those of a service on `H`, but the pending targets do not fit it; and `l` looks and has a good view, or `l'` does so while some
follower is more than `1/4` below `H`. -/
structure Spoils (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  half : ∀ j, InHalf r α c b j → |(plc r α c t j).2 - H| ≤ 1 / 4 ∧ |(tgt r α c t j).2 - H| ≤ 1 / 4
  low : ∀ j, Fo r α c j → (plc r α c t j).2 ≤ H + 1 / 4 ∧ (tgt r α c t j).2 ≤ H + 1 / 4
  other : (plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H
  look : (r.Looks t l ∧ Snd w.1.col (plc r α c t) l) ∨ (r.Looks t l' ∧ Snd w.1.col (plc r α c t) l' ∧ Sunk r α c H t)
  rest : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)
  serv : Service.InOrder w.1.col (plc r α c t) (plc r α c t) H
  old : ¬ Service.InOrder w.1.col (plc r α c t) (tgt r α c t) H

theorem spoils_of_spoiled (h : Spoiled r α c b b' l l' H t) (D : Duo r α c e b b' l l') : Spoils r α c b b' l l' H t := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, h.kept.2, .inl h.look, h.rest, h.serv, h.old⟩
  · rcases h.kept.1 j hj.1 with k | k
    · exact k.1
    · exact absurd (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj.1⟩ hj.2 k.1) D.ne
  · rcases h.kept.1 j hj with ⟨⟨h1, h2⟩, -⟩ | ⟨-, h1, h2, -⟩
    · exact ⟨by linarith [(abs_le.1 h1).2], by linarith [(abs_le.1 h2).2]⟩
    · exact ⟨h2, h1.trans h2⟩

/-! ## 2. One look -/

/-- **A follower that looks and reads a final phase** beside `Core`.  The proof is that of `SevenLastHomeOutHalfway.Kept.read`, which does not use the height of `l`. -/
theorem Core.read (S : Core r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (K : Crew r α c b g g') (tm : Team (plc r α c t) w.1.col e) (V : Views w.1.col (plc r α c t) i a Z) :
    rowOf w.1.col Z g = H ∧ (InHalf r α c b i → a = w.1.col g) ∧
      (i = g ∨ i = g' → ∀ β p, Leads (plc r α c t) β p → ¬ ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β|) := by
  have hgt := height w.1.col (plc r α c t) Z
  have fo : ∀ {j}, Fo r α c j → Foll w.1.n (plc r α c t j).1 := fun hj => (D.inner t hj).foll
  have own := V.own.1
  unfold row at own
  obtain ⟨o1, o2⟩ := abs_le.1 own
  have gH := (S.rest g (.inl rfl)).1
  -- a robot at most `1/4` from another one takes its colour
  have same : ∀ {j}, Fo r α c j → j ≠ i → |(plc r α c t i).2 - (plc r α c t j).2| ≤ 1 / 4 → a = w.1.col j := fun {j} hj ji h => by
    obtain ⟨h1, h2⟩ := abs_le.1 (V.others j ji (fo hj)).1
    obtain ⟨h3, h4⟩ := abs_le.1 h
    exact rk_close V.mem (mem_palette w.1.col j) (abs_lt.2 ⟨by linarith [hgt j], by linarith [hgt j]⟩)
  have row0 : gap w.1.col (plc r α c t) Z g = 0 → rowOf w.1.col Z g = H := fun h => by unfold gap at h; linarith
  rcases K.kind with ⟨rfl, M⟩ | ⟨gg, cg, i₀, m0, c0⟩
  · by_cases ig : i = g'
    · subst ig
      have ha : a = w.1.col i := by
        obtain ⟨h, -, ⟨m, hc⟩, -, d, -⟩ := M
        have hi : h ≠ i := fun h' => by rw [h'] at d; exact lt_irrefl _ d
        rw [← hc]
        refine same m.1 hi ?_
        rw [gH, abs_sub_comm]; exact (S.half h m).1
      have no : ∀ β p, Leads (plc r α c t) β p → ¬ ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β| := fun β p hp hk => by
        obtain ⟨h, m, hc, d⟩ := M.closer D tm K.mg hp
        exact absurd (hk h (fun h' => by rw [h'] at d; exact lt_irrefl _ d) (fo m.1) (hc.trans ha.symm)) (not_le.2 d)
      refine ⟨row0 ?_, fun _ => ha, fun _ => no⟩
      by_contra hne
      have hne : (plc r α c t i).2 - row Z (rk (palette w.1.col) a) ≠ 0 := by rw [ha]; exact hne
      obtain ⟨β, p, hp, -, -, hk⟩ := V.own.2 hne
      exact no β p hp hk
    · have hh : InHalf r α c b i → a = w.1.col g' := fun hi => same K.mg.1 (Ne.symm ig) (by rw [gH]; exact (S.half i hi).1)
      refine ⟨row0 ?_, hh, fun h => (ig (or_self_iff.1 h)).elim⟩
      by_contra hne
      obtain ⟨β, p, hp, -, -, hk, hk'⟩ := (V.others g' (Ne.symm ig) (fo K.mg.1)).2 hne
      obtain ⟨h, m, hc, d⟩ := M.closer D tm K.mg hp
      by_cases hi : h = i
      · subst hi; exact absurd (hk' (hh m)) (not_le.2 d)
      · exact absurd (hk h hi (fo m.1) hc) (not_le.2 d)
  · by_cases h0 : i = i₀
    · subst h0
      have n1 : g ≠ i := fun h => c0 (by rw [h])
      have n2 : g' ≠ i := fun h => c0 (by rw [← h, cg])
      refine ⟨row0 ?_, fun hi => same K.mg.1 n1 (by rw [gH]; exact (S.half i hi).1), fun h => (h.elim (fun h => n1 h.symm) fun h => n2 h.symm).elim⟩
      by_contra hne
      have eg : gap w.1.col (plc r α c t) Z g' = gap w.1.col (plc r α c t) Z g := by
        unfold gap rowOf; rw [cg, gH, (S.rest g' (.inr rfl)).1]
      obtain ⟨β, p, hp, -, d1, hk, -⟩ := (V.others g n1 (fo K.mg.1)).2 hne
      obtain ⟨β', p', hp', -, d2, hk', -⟩ := (V.others g' n2 (fo K.mg'.1)).2 (by rw [eg]; exact hne)
      rw [eg] at d2
      have og : ∀ {j}, InHalf r α c b j → Own b (plc r α c t j).1 := fun hj => by rw [D.column t hj.1]; exact hj.2
      have base : ∀ {j γ q}, InHalf r α c b j → Leads (plc r α c t) γ q → Own γ (plc r α c t j).1 → γ = b := fun hj hq h => own_unique hq.1 (D.lead t).1 (tm.onCol (fo hj.1)) h (og hj)
      have base' : ∀ {j γ q}, InHalf r α c b j → Leads (plc r α c t) γ q → ¬ Own γ (plc r α c t j).1 → γ = b' := fun hj hq h => by
        rcases D.third hq with ⟨rfl, -⟩ | ⟨h', -⟩
        exacts [absurd (og hj) h, h']
      have bb : β = β' := by
        rcases d1 with ⟨v1, d1⟩ | ⟨v1, d1⟩ <;> rcases d2 with ⟨v2, d2⟩ | ⟨v2, d2⟩
        · exact (base K.mg hp d1).trans (base K.mg' hp' d2).symm
        · exact (lt_asymm v1 v2).elim
        · exact (lt_asymm v1 v2).elim
        · exact (base' K.mg hp d1).trans (base' K.mg' hp' d2).symm
      subst bb
      exact gg (tm.foll_inj (fo K.mg.1) (fo K.mg'.1) (dist_one D.even hp.1 (tm.onCol (fo K.mg.1)) (tm.onCol (fo K.mg'.1)) (le_antisymm (hk g' n2 (fo K.mg'.1) cg) (hk' g n1 (fo K.mg.1) cg.symm))))
    · exfalso
      obtain ⟨u, hu, ui, cu⟩ : ∃ u, (u = g ∨ u = g') ∧ u ≠ i ∧ w.1.col u = w.1.col g := by
        by_cases h : g = i
        · exact ⟨g', .inr rfl, fun h' => gg (h.trans h'.symm), cg⟩
        · exact ⟨g, .inl rfl, h, rfl⟩
      have mu : InHalf r α c b u := by rcases hu with rfl | rfl; exacts [K.mg, K.mg']
      have uH := (S.rest u hu).1
      obtain ⟨h1, h2⟩ := abs_le.1 (V.others u ui (fo mu.1)).1
      obtain ⟨h3, h4⟩ := abs_le.1 (V.others i₀ (Ne.symm h0) (fo m0.1)).1
      obtain ⟨h5, h6⟩ := abs_le.1 (S.half i₀ m0).1
      exact c0 ((rk_close (mem_palette w.1.col i₀) (mem_palette w.1.col u) (abs_lt.2 ⟨by linarith [hgt u, hgt i₀], by linarith [hgt u, hgt i₀]⟩)).trans cu)

/-- **In a final view of a leader `g` is exactly on its row**, and both leaders are on their base columns.  (The proof of `SevenLastHomeOutHalfway.Kept.final`.) -/
theorem Core.final (S : Core r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (K : Crew r α c b g g') (z : offs b (plc r α c t l).1 ≤ 0) (tm : Team (plc r α c t) w.1.col e)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) :
    gap w.1.col (plc r α c t) Z g = 0 ∧ (plc r α c t l).1 = b ∧ (plc r α c t l').1 = b' := by
  have hgt := height w.1.col (plc r α c t) Z
  have fo : ∀ {j}, Fo r α c j → Foll w.1.n (plc r α c t j).1 := fun hj => (D.inner t hj).foll
  have gH := (S.rest g (.inl rfl)).1
  have g0 : gap w.1.col (plc r α c t) Z g = 0 := by
    rcases K.kind with ⟨-, M⟩ | ⟨-, -, i₀, m0, c0⟩
    · by_contra hne
      obtain ⟨β', q, hq, -, hcl, -⟩ := SevenSeenInside.final_off hF (D.inner t K.mg.1) (ne_of tm (fo K.mg.1) hp) fun h => hne (by rw [← lev_gap, h, sub_self])
      obtain ⟨h, m, hc, d⟩ := M.closer D tm K.mg hq
      exact absurd (hcl h (ne_of tm (fo m.1) hp) (D.inner t m.1) hc) (not_le.2 d)
    · exfalso
      obtain ⟨h1, h2⟩ := abs_le.1 (gap_final D hp hF K.mg.1)
      obtain ⟨h3, h4⟩ := abs_le.1 (gap_final D hp hF m0.1)
      obtain ⟨h5, h6⟩ := abs_le.1 (S.half i₀ m0).1
      exact c0 (rk_close (mem_palette w.1.col i₀) (mem_palette w.1.col g) (abs_lt.2 ⟨by linarith [hgt g, hgt i₀], by linarith [hgt g, hgt i₀]⟩))
  refine ⟨g0, offs_inj D.b0 ((le_antisymm z S.side).trans (offs_base D.b0).symm), ?_⟩
  rcases hF.2 b' (D.lead' t).1 (plc r α c t l', if l' = p then a else w.1.col l') (Finset.mem_image.2 ⟨l', Finset.mem_univ _, rfl⟩) (D.lead' t).2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
  · exact h
  · exact congrArg Prod.fst h
  · exact h
  · exfalso
    have h1 : Z - 1 / 3 ≤ (plc r α c t l').2 := SevenLastMono.service_high h
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    linarith [hgt g, S.other.1]
  · exact h

/-- **A homecoming beside `Core`** is one on `H`, all followers are on `H`, `l'` is exactly at `(b', H)`, and `l` is outside on its home line. -/
theorem Core.home_at (S : Core r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (C : Crew r α c b g g') (h : HomeX (plc r α c t) X) :
    X = H ∧ (∀ j, Fo r α c j → (plc r α c t j).2 = H) ∧ plc r α c t l' = (b', H) ∧ SevenMixed.Line b H (plc r α c t l) ∧ 0 < offs b (plc r α c t l).1 := by
  obtain rfl : H = X := (S.rest g (.inl rfl)).1.symm.trans (h.1 g (D.inner t C.mg.1))
  have L := h.2.1 b l (D.lead t)
  have L' := h.2.1 b' l' (D.lead' t)
  have h' := S.other.1
  have z' : offs b' (plc r α c t l').1 = 0 := le_antisymm (by linarith [L'.2]) L'.1.1
  have a' : plc r α c t l' = (b', H) := at_end D.b0' z' (by rw [L'.2, z']; ring)
  refine ⟨rfl, fun j hj => h.1 j (D.inner t hj), a', L, L.1.1.lt_of_ne fun z => ?_⟩
  obtain ⟨β, p, hp, hne⟩ := h.2.2
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (offs_inj D.b0 (z.symm.trans (offs_base D.b0).symm))
  · exact hne (by rw [a'])

theorem Core.no_home (S : Core r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (C : Crew r α c b g g') (home : (plc r α c t l).1 = b) : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨X, hX⟩ => by
  have := (S.home_at D C hX).2.2.2.2
  rw [home, offs_base D.b0] at this; exact lt_irrefl _ this

/-- A final view of a leader beside followers of two colours: some follower is more than `1/4` below `H`. -/
theorem Core.final_sunk (S : Core r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (C : Crew r α c b g g') (hu : Hues r α c) (z : offs b (plc r α c t l).1 ≤ 0) (tm : Team (plc r α c t) w.1.col e)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : Sunk r α c H t := by
  have g0 := (S.final D C z tm hp hF).1
  have gH := (S.rest g (.inl rfl)).1
  obtain ⟨j, hj, hc⟩ : ∃ j, Fo r α c j ∧ w.1.col j ≠ w.1.col g := by
    obtain ⟨f, f', h1, h2, h3⟩ := hu
    by_cases h : w.1.col f = w.1.col g
    · exact ⟨f', h2, fun h' => h3 (h.trans h'.symm)⟩
    · exact ⟨f, h1, h⟩
  have k1 := height w.1.col (plc r α c t) Z g
  have k2 := height w.1.col (plc r α c t) Z j
  obtain ⟨k3, k4⟩ := abs_le.1 (gap_final D hp hF hj)
  have k5 := (S.low j hj).1
  rw [g0] at k1
  exact ⟨j, hj, not_le.1 fun h' => hc (rk_close (mem_palette w.1.col j) (mem_palette w.1.col g) (abs_lt.2 ⟨by linarith, by linarith⟩))⟩

/-- **A good view of a leader beside `Core`**, if the state is not `Lifts`: a service on `H` with `l` exactly at `(b, H)`, and the new target is not above `H`, and it is below `H` or some follower is far below; or a final view, and the leader stays on its
base column and does not go up. -/
theorem Core.good (S : Core r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Crew r α c b g g') (no : ¬ Lifts r α c b b' l l' H t)
    (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p) :
    (plc r α c t l = (b, H) ∧ Service.InOrder w.1.col (plc r α c t) (plc r α c t) H ∧ (tgt r α c (t + 1) p).2 ≤ H ∧ ((tgt r α c (t + 1) p).2 < H ∨ Sunk r α c H t)) ∨
      (SeesFinal r α c t p ∧ (plc r α c t p).1 = β ∧ (tgt r α c (t + 1) p).1 = β ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2) := by
  have D := O.duo
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have hT := (D.look hl).2.2
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.side).trans (offs_base D.b0).symm)
  have hgf := (D.inner t C.mg.1).foll
  have gH := (S.rest g (.inl rfl)).1
  by_cases hf : SeesFinal r α c t p
  · obtain ⟨a, ha, Z, hF⟩ := id hf
    obtain ⟨g0, -, home'⟩ := S.final D C z tm hp hF
    have hP : ∀ a ∈ palette w.1.col, ∃ f, Fo r α c f ∧ w.1.col f = a := (all_or_apart D).resolve_right fun A => no ⟨A, ⟨g, g', C, S⟩, home, home', β, p, a, Z, ⟨hp, hl⟩, ⟨ha, hF⟩, by
      have h1 := rowOf_le w.1.col Z g
      unfold gap at g0; linarith⟩
    have hx : (plc r α c t p).1 = β := by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [home, home']
    refine .inr ⟨hf, hx, final_descend tm D.even (fun a ha => (hP a ha).imp fun f h => ⟨D.inner t h.1, h.2⟩) hp hT (S.no_home D C home) (O.no_wait ht) (fun γ q hq => ?_) ha hF
      ⟨g, hgf, g0⟩ hx⟩
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']
  left
  obtain ⟨q, hq, -, Ξ, hI | hF⟩ := hS
  swap
  · exact absurd ⟨q, hq, Ξ, hF⟩ hf
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) home).1
  obtain ⟨Sv, Od⟩ := SevenSeenService.serve_of tm hp hI
  have rows : ∀ j, rowOf w.1.col Ξ j ≤ Ξ - 3 / 2 := fun j => by
    have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
    unfold rowOf row; linarith
  have lo : Ξ - 1 / 3 ≤ (plc r α c t l').2 := by
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := Sv.lead b' l' (D.lead' t)
    have h1 := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' t).1 (tm.onCol hf) ho hf (rk_pos (mem_palette w.1.col f)) (rk_le _ _)).2.2.1
    have h2 : (plc r α c t l').2 = Ξ + s * ((signalFor w.1.col (plc r α c t) b' Ξ f).2 - Ξ) := congrArg Prod.snd ex
    have h1 : Ξ - 1 / 3 ≤ (signalFor w.1.col (plc r α c t) b' Ξ f).2 := h1
    rw [h2]
    nlinarith [mul_nonneg s0 (sub_nonneg.2 h1)]
  have eΞ : Ξ = H := by
    have h3 := S.other.1
    rcases (Sv.foll g hgf).2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, ρ, q, hq, hoq, h, -⟩
    · exact h1.symm.trans gH
    · have := rows g; linarith
    · exfalso
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SevenMixed.sig_off hq.1 (tm.onCol hgf) hoq hgf (rk_pos (mem_palette _ g)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans home)
      · have og := C.mg.2
        rw [← D.column 0 (D.inner t C.mg.1)] at hoq
        exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e g, (e g).2, Settle.inner_at D.n5 (D.cells 0) C.mg.1⟩ og hoq)
  subst eΞ
  have le := SevenLastMono.service_target tm D.even hp hT hI hf
  refine ⟨Prod.ext home top, ⟨.inl ⟨Sv, Od⟩, SevenSeenService.serve_notLow tm Sv⟩, le.2, ?_⟩
  refine (serve_first tm D.even hp Sv Od hT D.step_pos (g := g) ⟨hgf, ?_⟩ le.1).imp id fun ⟨q, hq, e'⟩ => ⟨q, D.inner 0 (inner_of tm hq), ?_⟩
  · have := rows g; rw [gH]; intro h; linarith
  · have := rows q; rw [e']; linarith

/-- **One look of a follower beside `Stays`.** -/
theorem Stays.look_foll (S : Stays r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Crew r α c b g g') (hi : Fo r α c i) (hl : r.Looks t i) :
    (InHalf r α c b i → |(tgt r α c (t + 1) i).2 - H| ≤ 1 / 4) ∧ (tgt r α c (t + 1) i).2 ≤ H + 1 / 4 ∧ (i = g ∨ i = g' → (tgt r α c (t + 1) i).2 = H) ∧
      ((plc r α c t i).2 < H - 1 / 4 → (tgt r α c (t + 1) i).2 < H - 1 / 4) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  have stay : tgt r α c (t + 1) i = plc r α c t i → (InHalf r α c b i → |(tgt r α c (t + 1) i).2 - H| ≤ 1 / 4) ∧ (tgt r α c (t + 1) i).2 ≤ H + 1 / 4 ∧
      (i = g ∨ i = g' → (tgt r α c (t + 1) i).2 = H) ∧ ((plc r α c t i).2 < H - 1 / 4 → (tgt r α c (t + 1) i).2 < H - 1 / 4) := fun h => by
    rw [h]; exact ⟨fun h => (S.half i h).1, (S.low i hi).1, fun h => (S.rest i h).1, id⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact stay (home_stay hi' hT hH.choose_spec)
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, -, -, -, low⟩
  · exact stay h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT h with h | ⟨a, Z, V, γ, s, g0, g1, ez, hs, hs0⟩
    · exact stay h
    obtain ⟨hr, ha, hn⟩ := S.toCore.read D C tm V
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    have hr' : H = Z - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := hr.symm
    have own := V.own.1
    unfold row at own ez
    obtain ⟨o1, o2⟩ := abs_le.1 own
    refine ⟨fun h => ?_, ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 (S.half i h).1
      have e2 : (tgt r α c (t + 1) i).2 - H = ((plc r α c t i).2 - H) + γ * (s - ((plc r α c t i).2 - H)) := by rw [ez, ha h, hr']; ring
      rw [e2]
      exact abs_le.2 (hull h1 h2 s1 s2 g0 g1)
    · have h1 := (S.low i hi).1
      have h2 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ rk (palette w.1.col) a := by
        by_contra h
        have h : rk (palette w.1.col) a + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast not_le.1 h
        have h : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h
        linarith
      rw [ez]
      nlinarith [mul_nonneg g0 (by linarith : 0 ≤ H + 1 / 4 - (Z - (rk (palette w.1.col) a + 1 / 2) + s)), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
    · have mi : InHalf r α c b i := by rcases h with rfl | rfl; exacts [C.mg, C.mg']
      have h0 : s = 0 := by
        by_contra h0
        obtain ⟨β, p, hp, -, hk⟩ := hs0 h0
        exact hn h β p hp hk
      rw [ez, ha mi, h0, (S.rest i h).1, hr']; ring
    · have h2 : (rk (palette w.1.col) (w.1.col g) : ℝ) < rk (palette w.1.col) a := by linarith
      have h2 : rk (palette w.1.col) (w.1.col g) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h2
      have h2 : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h2
      have h3 := mix_lt g0 g1 h (by linarith : Z - (rk (palette w.1.col) a + 1 / 2) + s < H - 1 / 4)
      rw [ez]; linarith
  · have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd S.side (not_le.2 sg)
    have no : ¬ InHalf r α c b i := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hi'.foll) (by rw [D.column t hi]; exact h.2) own)
    refine ⟨fun h => absurd h no, low.trans (S.low i hi).1, fun h => absurd ?_ no, fun h => low.trans_lt h⟩
    rcases h with rfl | rfl
    exacts [C.mg, C.mg']

/-! ## 3. One event -/

/-- After a look, or if its target was outside whenever it was, a leader has its target outside whenever it is outside, if there is no homecoming. -/
theorem out_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (h : r.Looks t l' ∨ (0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1)) :
    0 < offs b' (plc r α c (t + 1) l').1 → 0 < offs b' (tgt r α c (t + 1) l').1 := by
  by_cases hl : r.Looks t l'
  · rw [(D.look hl).2.1]
    intro h1
    have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => absurd h1 (not_lt.2 (in_of_snd D hS).2)
    exact (lt_min (by norm_num) h1).trans_le (D.bad_mono hl ⟨hH, hS⟩).1
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl', -⟩
    · rw [e2, e1]
      exact out_mix D.b0' b0 b1 (h.resolve_left hl)
    · exact absurd hl' hl

/-- **`Stays` lasts**, while the start is open and `l` does not get inside, unless the state is `Lifts`. -/
theorem Stays.next (S : Stays r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Crew r α c b g g') (no : ¬ Lifts r α c b b' l l' H t)
    (o : 0 ≤ offs b (plc r α c (t + 1) l).1) : Stays r α c b b' l l' g g' H (t + 1) := by
  have D := O.duo
  have mv : ∀ {j β}, plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) β → (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := fun h => by rw [h]; rfl
  have foll : ∀ j, Fo r α c j → (InHalf r α c b j → |(plc r α c (t + 1) j).2 - H| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) j).2 - H| ≤ 1 / 4) ∧
      ((plc r α c (t + 1) j).2 ≤ H + 1 / 4 ∧ (tgt r α c (t + 1) j).2 ≤ H + 1 / 4) ∧ (j = g ∨ j = g' → (plc r α c (t + 1) j).2 = H ∧ (tgt r α c (t + 1) j).2 = H) ∧
      ((plc r α c (t + 1) j).2 < H - 1 / 4 → (tgt r α c (t + 1) j).2 < H - 1 / 4) := fun j hj => by
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1]
      refine ⟨fun h => ?_, ⟨?_, (S.low j hj).2⟩, fun h => ?_, fun h => ?_⟩
      · obtain ⟨h1, h2⟩ := S.half j h
        obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨a3, a4⟩ := abs_le.1 h2
        have := hull a1 a2 a3 a4 b0 b1
        rw [show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - H = ((plc r α c t j).2 - H) + β * (((tgt r α c t j).2 - H) - ((plc r α c t j).2 - H)) by ring]
        exact ⟨abs_le.2 this, h2⟩
      · obtain ⟨h1, h2⟩ := S.low j hj
        nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
      · obtain ⟨h1, h2⟩ := S.rest j h
        rw [h1, h2]; exact ⟨by ring, rfl⟩
      · by_contra h2
        have h2 := not_lt.1 h2
        have h1 : H - 1 / 4 ≤ (plc r α c t j).2 := not_lt.1 fun h1 => absurd (S.sunk j hj h1) (not_lt.2 h2)
        nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · obtain ⟨h1, h2, h3, h4⟩ := S.look_foll O ht C hj hl
      rw [e1]
      exact ⟨fun h => ⟨(S.half j h).1, h1 h⟩, ⟨(S.low j hj).1, h2⟩, fun h => ⟨(S.rest j h).1, h3 h⟩, h4⟩
  have other : (plc r α c (t + 1) l').2 ≤ H ∧ (tgt r α c (t + 1) l').2 ≤ H := by
    obtain ⟨p1, p2⟩ := S.other
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)], p2⟩
    · rw [e1]
      refine ⟨p1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · rcases S.good O ht C no (D.lead' t) hl hS with ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩
        exacts [h, h.trans p1]
      by_cases hH : ∃ H, HomeX (plc r α c t) H
      · obtain ⟨X, hX⟩ := hH
        obtain ⟨rfl, -, h1, -⟩ := S.home_at D C hX
        obtain ⟨L, h2⟩ := look_home D hl hX
        rw [h1, offs_base D.b0'] at h2
        rw [L.2]; linarith
      · exact (D.bad_mono hl ⟨hH, hS⟩).2.trans p1
  have out' : 0 < offs b' (plc r α c (t + 1) l').1 → 0 < offs b' (tgt r α c (t + 1) l').1 := by
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · obtain ⟨X, hX⟩ := hH
      have h1 := (S.home_at D C hX).2.2.1
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
      · rw [e2, e1]; exact out_mix D.b0' b0 b1 S.out'
      · rw [e1, h1, offs_base D.b0']; exact fun h => absurd h (lt_irrefl _)
    · exact out_next D hH (.inr S.out')
  exact ⟨⟨fun j hj => (foll j hj.1).1 hj, fun j hj => (foll j hj).2.1, fun j hj => (foll j (by rcases hj with rfl | rfl; exacts [C.mg.1, C.mg'.1])).2.2.1 hj, o, other⟩, fun j hj => (foll j hj).2.2.2, out'⟩

theorem Stays.sunk_next (S : Stays r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (h : Sunk r α c H t) : Sunk r α c H (t + 1) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, ?_⟩
  rcases D.one t q with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1]; exact mix_lt b0 b1 h (S.sunk q hq h)
  · rw [e1]; exact h

/-- **A look of `l` on its way** beside `Core`: a new way of the same kinds, or it is outside with its target `Past` the home line.  (The proof of `SevenLastHomeOutRising.Way.look`; a final view sends `l` straight down.) -/
theorem way_look (h : Way b H (plc r α c t l) (tgt r α c t l)) (K : Core r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Crew r α c b g g')
    (no : ¬ Lifts r α c b b' l l' H t) (hl : r.Looks t l) :
    Way b H (plc r α c t l) (tgt r α c (t + 1) l) ∨ (Edge b H (plc r α c t l) ∧ Past b H (tgt r α c (t + 1) l)) := by
  have D := O.duo
  have hg := C.mg.1
  have gH := (K.rest g (.inl rfl)).1
  have o := h.side
  have mn := min_nonneg o
  obtain ⟨e0, -, -⟩ := D.look hl
  rw [e0] at h
  have good : Snd w.1.col (plc r α c t) l → plc r α c t l = (b, H) ∨ (offs b (tgt r α c (t + 1) l).1 = offs b (plc r α c t l).1 ∧ (tgt r α c (t + 1) l).2 ≤ (plc r α c t l).2) := fun hS =>
    (K.good O ht C no (D.lead t) hl hS).imp (fun h => h.1) fun ⟨_, h1, h2, h3⟩ => ⟨by rw [h1, h2], h3⟩
  by_cases ab : H + min (2 / 5) (offs b (plc r α c t l).1) / 4 < (plc r α c t l).2
  · -- from above the home line
    have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨X, hX⟩ => by
      obtain ⟨-, -, -, L, -⟩ := K.home_at D C hX
      rw [min_eq_right L.1.2, L.2] at ab; exact lt_irrefl _ ab
    by_cases hS : Snd w.1.col (plc r α c t) l
    · rcases good hS with h' | ⟨h1, h2⟩
      · rw [h'] at ab mn; linarith
      · exact .inl (.inr (.inl ⟨⟨o, h1⟩, h2, ab⟩))
    obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O.symm ht hl hH hS
    have WH : W ≤ H := (hW g (D.inner t hg)).trans_eq gH
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have c1 := sub_nonneg.2 b1
    left
    have down : o₁ = offs b (plc r α c t l).1 → h₁ ≤ (plc r α c t l).2 → Way b H (plc r α c t l) (tgt r α c (t + 1) l) := fun k1 k2 =>
      .inr (.inl ⟨⟨o, by rw [q1, k1]; ring⟩, by rw [q2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 k2)], ab⟩)
    have level : offs b (plc r α c t l).1 ≤ o₁ → h₁ = (plc r α c t l).2 → Way b H (plc r α c t l) (tgt r α c (t + 1) l) := fun k1 k2 => by
      have k3 := mul_nonneg b0 (sub_nonneg.2 k1)
      have k4 : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 := by rw [q2, k2]; ring
      have k5 : offs b (plc r α c t l).1 ≤ offs b (tgt r α c (t + 1) l).1 := by rw [q1]; linarith
      rcases (o.trans k5).eq_or_lt with k6 | k6
      · exact .inr (.inl ⟨⟨o, by linarith⟩, k4.le, ab⟩)
      · exact .inr (.inr (.inl ⟨⟨o, k5, k6⟩, k4, by linarith⟩))
    rcases hA with ⟨⟨-, k1⟩, k2⟩ | ⟨k1, k2, k3⟩ | ⟨k1, -⟩ | ⟨⟨k1, -⟩, k2, k3⟩ | ⟨-, k1, k2, k3⟩
    · refine down k1 ?_
      rcases k2 with k2 | ⟨β, q, -, -, -, -, k2⟩
      · exact k2.le
      · exact k2
    · exact level (by rw [k1, k2]; norm_num) k3
    · linarith
    · exact level (by rw [k2]; linarith) k3
    · exact down k2 (by rw [k3]; exact k1.le)
  -- outside, on the home line or below
  have ab := not_lt.1 ab
  have o1 : 0 < offs b (plc r α c t l).1 := by
    rcases h with ⟨⟨h1, -⟩, -, h3⟩ | ⟨-, -, h3⟩ | ⟨⟨-, -, h3⟩, -⟩ | ⟨-, -, h3⟩
    · rw [h1, min_eq_right (by norm_num)] at ab; linarith
    · linarith
    · exact h3
    · exact h3
  have E : Edge b H (plc r α c t l) := ⟨o1, ab⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨X, hX⟩ := hH
    obtain ⟨rfl, -, -, L, -⟩ := K.home_at D C hX
    obtain ⟨L', h2⟩ := look_home D.symm hl hX
    exact .inl (.inr (.inr (.inr ⟨⟨L, L'⟩, h2, o1⟩)))
  have hS : ¬ Snd w.1.col (plc r α c t) l := fun hS => absurd o1 (not_lt.2 (in_of_snd D hS).1)
  rcases look_out O.symm ht hl hH hS hg gH o ab with k | ⟨-, -, k⟩
  · exact .inr (⟨E, k⟩)
  rw [k o1]
  rcases ab.lt_or_eq with q | q
  · exact .inr (⟨E, o1, .inl q⟩)
  rcases lt_or_ge (2 / 5) (offs b (plc r α c t l).1) with q' | q'
  · exact .inr (⟨E, o1, .inr ⟨q', by rw [q, min_eq_left q'.le]; linarith⟩⟩)
  · rw [min_eq_right q'] at q
    exact .inl (.inr (.inr (.inr ⟨⟨⟨⟨o, q'⟩, q⟩, ⟨o, q'⟩, q⟩, le_rfl, o1⟩)))

/-- If a way is `Done` after a move and `l` is outside, so is its target. -/
theorem way_out (hb : b ≠ 0) (h : Way b H q z) (h' : Done b H (partWay q z β) z) (o : 0 < offs b (partWay q z β).1) : 0 < offs b z.1 := by
  rcases h' with ⟨-, -, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩
  · rcases h with ⟨-, -, h⟩ | ⟨⟨-, h⟩, -⟩ | ⟨⟨-, -, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩
    · linarith
    · have e1 : offs b (partWay q z β).1 = offs b q.1 + β * (offs b z.1 - offs b q.1) := offs_mix hb _ _ _
      rw [e1, h] at o; rw [h]; linarith
    · exact h
    · have := h.1.1; rw [h.2] at h'; linarith
  · exact h'.1
  · rw [h', offs_base hb] at o; exact absurd o (lt_irrefl _)

/-- **One event for `l`.** -/
theorem way_next (h : Way b H (plc r α c t l) (tgt r α c t l)) (K : Core r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Crew r α c b g g')
    (no : ¬ Lifts r α c b b' l l' H t) :
    (Way b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∧ (Away b H (plc r α c t l) → Away b H (plc r α c (t + 1) l))) ∨
      (Done b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∧ (0 < offs b (plc r α c (t + 1) l).1 → 0 < offs b (tgt r α c (t + 1) l).1)) := by
  have D := O.duo
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    exact (h.mix D.b0 b0 b1).imp (fun k => ⟨k, fun a => h.away a b0 b1 k⟩) fun k => ⟨k, way_out D.b0 h k⟩
  · rw [e1]
    exact (way_look h K O ht C no hl).imp (fun k => ⟨k, id⟩) fun k => ⟨.inr (.inl k), fun _ => k.2.1⟩

theorem done_side (h : Done b H q z) (hb : b ≠ 0) : 0 ≤ offs b q.1 := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h.1
  · exact h.1.le
  · rw [h, offs_base hb]

/-! ## 4. The count of the bad looks -/

/-- The target of `l'` is at most `1/3` inside. -/
theorem aim_in (D : Duo r α c e b b' l l') (v : ℕ) : -(1 / 3) ≤ offs b' (tgt r α c v l').1 := by
  by_contra h
  have h := not_le.1 h
  have hp : Leads (tgt r α c v) b' l' := Settle.same_lead D.n5 (D.cells v) (fun j => ((D.stay v).2 j).2) (D.lead' v)
  obtain ⟨h1, h2⟩ := abs_lt.1 (SevenSeenOver.inside_abs D.b0' hp.2 (not_out D.b0' (by linarith)))
  rw [offs_end D.b0'] at h
  rcases sign_cases D.b0' with hs | hs <;> rw [hs] at h <;> linarith

/-- The epochs of `tally`; `S` is `SevenStartEnds.size`. -/
def tallyEpochs (J N S : ℕ) : ℕ := J * (43 * S) + (N + 2 + 1 + 1)

/-- **The count**: if from `v₀` on a follower rests on `H`, there is no homecoming, a leader outside has its target outside, and every good view of a leader is final and does not raise it, then an open run has fewer than `43 k · size + N + 4` epochs more, where the
potentials of the two leaders are together at most `k` least moves above twice the height `κ + 1` below `H`.  (The argument of `SevenLastHomeOutHalfway.Kept.count`, with what it uses of the run as hypotheses.) -/
theorem tally (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) {v₀ : ℕ} (hg : Fo r α c g)
    (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l t ∧ SevenLooseBreak.Rel r α c B l' t) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (calm : ∀ τ, v₀ ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) (still : ∀ τ, v₀ ≤ τ → τ ≤ T → (plc r α c τ g).2 = H ∧ (tgt r α c τ g).2 = H)
    (out : ∀ τ, v₀ ≤ τ → τ ≤ T → (0 < offs b (plc r α c τ l).1 → 0 < offs b (tgt r α c τ l).1) ∧ (0 < offs b' (plc r α c τ l').1 → 0 < offs b' (tgt r α c τ l').1))
    (good : ∀ τ, v₀ ≤ τ → τ ≤ T → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p →
      SeesFinal r α c τ p ∧ (plc r α c τ p).1 = β ∧ (tgt r α c (τ + 1) p).1 = β ∧ (tgt r α c (τ + 1) p).2 ≤ (plc r α c τ p).2) : ∀ (k s : ℕ), v₀ ≤ s →
    pot r α c b l s + pot r α c b' l' s ≤ 2 * (H - (palette w.1.col).card - 1) + k * (δ / α) → r.EpochsBetween (tallyEpochs k N (SevenStartEnds.size δ w.1)) s T → False := by
  have D := O.duo
  have hR' : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l' t ∧ SevenLooseBreak.Rel r α c B l t := fun t ht => (hR t ht).symm
  have stop : ∀ {s}, v₀ ≤ s → r.EpochsBetween (N + 2 + 1) s T →
      ((0 < offs b (tgt r α c s l).1 ∨ pot r α c b l s ≤ H - (palette w.1.col).card - 1) ∨ (0 < offs b' (tgt r α c s l').1 ∨ pot r α c b' l' s ≤ H - (palette w.1.col).card - 1)) → False := fun {s} vs E h => by
    have c2 : ∀ τ, s ≤ τ → τ ≤ T → H ≤ (plc r α c τ g).2 ∧ H ≤ (tgt r α c τ g).2 := fun τ m1 m2 => by
      obtain ⟨h1, h2⟩ := still τ (vs.trans m1) m2
      exact ⟨h1.ge, h2.ge⟩
    rcases h with h | h
    · exact pot_end O.symm hB0 hR' hN hg (fun τ m1 m2 => calm τ (vs.trans m1) m2) c2 h E
    · exact pot_end O hB0 hR hN hg (fun τ m1 m2 => calm τ (vs.trans m1) m2) c2 h E
  -- one event without a bad look of `p`
  have keep : ∀ {v β p}, v₀ ≤ v → v ≤ T → β ≠ 0 → Leads (plc r α c v) β p → offs β (tgt r α c v p).1 ≤ 0 → (r.Looks v p → Snd w.1.col (plc r α c v) p) →
      offs β (tgt r α c (v + 1) p).1 ≤ 0 ∧ pot r α c β p (v + 1) ≤ pot r α c β p v := fun {v β p} h1 h2 b0 hp h G => by
    unfold pot
    rcases D.one v p with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
    · rw [e2]; exact ⟨h, le_rfl⟩
    · obtain ⟨-, k1, k2, k3⟩ := good v h1 h2 β p hp hl (G hl)
      rw [e0, k1, k2, offs_base b0]
      exact ⟨le_rfl, by linarith⟩
  intro k
  induction k with
  | zero =>
    intro s vs h E
    refine stop vs (epochs_fewer E (by unfold tallyEpochs; omega)) ?_
    by_contra hn
    simp only [not_or, not_lt, not_le] at hn
    push_cast at h
    linarith [hn.1.2, hn.2.2]
  | succ k ih =>
    intro s vs h E
    by_cases h1 : 0 < offs b (tgt r α c s l).1
    · exact stop vs (epochs_fewer E (by unfold tallyEpochs; omega)) (.inl (.inl h1))
    by_cases h1' : 0 < offs b' (tgt r α c s l').1
    · exact stop vs (epochs_fewer E (by unfold tallyEpochs; omega)) (.inr (.inl h1'))
    rw [show tallyEpochs (k + 1) N (SevenStartEnds.size δ w.1) = 43 * SevenStartEnds.size δ w.1 + tallyEpochs k N (SevenStartEnds.size δ w.1) by unfold tallyEpochs; ring] at E
    obtain ⟨u, E1, E2⟩ := epochs_add _ E
    have hsu := epochs_le E1
    have huT := epochs_le E2
    -- while all looks of the leaders are good
    have quiet : ∀ v, s ≤ v → v ≤ u → (∀ τ, s ≤ τ → τ < v → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p) →
        (offs b (tgt r α c v l).1 ≤ 0 ∧ pot r α c b l v ≤ pot r α c b l s) ∧ (offs b' (tgt r α c v l').1 ≤ 0 ∧ pot r α c b' l' v ≤ pot r α c b' l' s) := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ _ => ⟨⟨not_lt.1 h1, le_rfl⟩, not_lt.1 h1', le_rfl⟩
      | succ v hv iv =>
        intro h2 G
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := iv (by omega) fun τ m1 m2 => G τ m1 (by omega)
        obtain ⟨c1, c2⟩ := keep (by omega) (by omega) D.b0 (D.lead v) a1 (G v hv (by omega) b l (D.lead v))
        obtain ⟨c3, c4⟩ := keep (by omega) (by omega) D.b0' (D.lead' v) a3 (G v hv (by omega) b' l' (D.lead' v))
        exact ⟨⟨c1, c2.trans a2⟩, c3, c4.trans a4⟩
    by_cases bad : ∃ v, s ≤ v ∧ v < u ∧ ∃ β p, Leads (plc r α c v) β p ∧ r.Looks v p ∧ ¬ Snd w.1.col (plc r α c v) p
    · obtain ⟨v1, v2, β, p, hp, hl, hS⟩ := Nat.find_spec bad
      have mn := fun τ (h : τ < Nat.find bad) => Nat.find_min bad h
      generalize Nat.find bad = v at v1 v2 hp hl hS mn
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := quiet v v1 v2.le fun τ m1 m2 β p hp hl => by_contra fun h => mn τ m2 ⟨m1, by omega, β, p, hp, hl, h⟩
      have hH := calm v (by omega) (by omega)
      have hy : (plc r α c v g).2 ≤ H + 1 := by linarith [(still v (by omega) (by omega)).1]
      have E3 := epochs_earlier (by omega : v + 1 ≤ u) E2
      have E4 : r.EpochsBetween (N + 2 + 1) (v + 1) T := epochs_fewer E3 (by unfold tallyEpochs; omega)
      have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead v).1 (D.lead' v).1 (D.lead v).2 (h ▸ (D.lead' v).2))
      have same : ∀ q, q ≠ p → tgt r α c (v + 1) q = tgt r α c v q := fun q hq => by
        rcases D.one v q with ⟨-, -, -, -, e2⟩ | ⟨hl', -⟩
        · exact e2
        · exact absurd (SevenNoSink.looks_same hl' hl) hq
      push_cast at h
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases pot_drop (g := g) O.symm hB0 hR' hN hl hH hS (D.inner v hg) hy a1 E4 with h2 | h2
        · refine ih (v + 1) (by omega) ?_ E3
          have : pot r α c b' l' (v + 1) = pot r α c b' l' v := by unfold pot; rw [same l' ll.symm]
          linarith
        · exact stop (by omega) E4 (.inl (.inr h2))
      · rcases pot_drop (g := g) O hB0 hR hN hl hH hS (D.inner v hg) hy a3 E4 with h2 | h2
        · refine ih (v + 1) (by omega) ?_ E3
          have : pot r α c b l (v + 1) = pot r α c b l v := by unfold pot; rw [same l ll]
          linarith
        · exact stop (by omega) E4 (.inr (.inr h2))
    · -- a long stretch with good looks only
      have G : ∀ τ, s ≤ τ → τ < u → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p := fun τ m1 m2 β p hp hl => by_contra fun h => bad ⟨τ, m1, m2, β, p, hp, hl, h⟩
      have ins : ∀ τ, s ≤ τ → τ ≤ u → (offs b (tgt r α c τ l).1 ≤ 0 ∧ offs b' (tgt r α c τ l').1 ≤ 0) ∧ offs b (plc r α c τ l).1 ≤ 0 ∧ offs b' (plc r α c τ l').1 ≤ 0 := fun τ m1 m2 => by
        obtain ⟨⟨a1, -⟩, a3, -⟩ := quiet τ m1 m2 fun σ k1 k2 => G σ k1 (by omega)
        obtain ⟨o1, o2⟩ := out τ (by omega) (by omega)
        exact ⟨⟨a1, a3⟩, not_lt.1 fun h => absurd (o1 h) (not_lt.2 a1), not_lt.1 fun h => absurd (o2 h) (not_lt.2 a3)⟩
      obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame E1
        (fun q τ m1 m2 hL => SevenMixed.Duo.sees_iff.2 (.inr (by obtain ⟨hl, ⟨β, hp⟩, -⟩ := hL; exact G τ m1 m2 β q hp hl)))
        (fun τ m1 m2 β p hp => by
          obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ins τ m1 m2
          rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨not_out D.b0 a3, not_out D.b0 a1⟩, ⟨not_out D.b0' a4, not_out D.b0' a2⟩])
        (fun τ m1 m2 β p hp hl => (good τ (by omega) (by omega) β p hp hl (G τ m1 m2 β p hp hl)).1)
      exact O.opn x (by omega) hO

/-! ## 5. How the ways end -/

/-- `l` at `(b, H)` with a target `Past` its home line ends the start, beside `Stays`.  (The argument of `SevenLastHomeOutRising.leave_ends`.) -/
theorem stays_leave (K : Stays r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (C : Crew r α c b g g') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (no : ∀ u, t ≤ u → u ≤ T → ¬ Lifts r α c b b' l l' H u) (h1 : plc r α c t l = (b, H)) (h2 : Past b H (tgt r α c t l)) (hE : r.EpochsBetween (1 + goneEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have run : ∀ τ, t ≤ τ → τ ≤ u → Stays r α c b b' l l' g g' H τ ∧ plc r α c τ l = (b, H) ∧ tgt r α c τ l = tgt r α c t l := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨K, h1, rfl⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨K₁, p1, p2⟩ := ih (by omega)
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
      · have hz := e2.trans p2
        have k1 : offs b (plc r α c (τ + 1) l).1 = β * offs b (tgt r α c t l).1 := by
          rw [e1, p1, p2]; show offs b (b + β * (_ - b)) = _; rw [offs_mix D.b0, offs_base D.b0]; ring
        have K₂ := K₁.next O (by omega) C (no τ hτ (by omega)) (by rw [k1]; exact mul_nonneg b0 h2.1.le)
        refine ⟨K₂, ?_, hz⟩
        rcases b0.eq_or_lt with b0 | b0
        · rw [e1, ← b0, SevenRowGroups.part_zero, p1]
        exfalso
        have k2 := mul_pos b0 h2.1
        have h3 := h2.edge.2
        refine gone_ends O.symm hB.symm hN hJ ⟨by rw [k1]; exact k2, ?_⟩ (by rw [hz]; exact h2) C.mg.1 (K₂.rest g (.inl rfl)) (epochs_earlier a hE)
        have k4 : (plc r α c (τ + 1) l).2 = H + β * ((tgt r α c t l).2 - H) := by rw [e1, p1, p2]; rfl
        rw [k4, k1]
        have m0 : β * min (2 / 5) (offs b (tgt r α c t l).1) ≤ min (2 / 5) (β * offs b (tgt r α c t l).1) := by
          refine le_min ?_ (mul_le_mul_of_nonneg_left (min_le_right _ _) b0.le)
          nlinarith [min_le_left (2 / 5 : ℝ) (offs b (tgt r α c t l).1), min_nonneg h2.1.le]
        nlinarith [mul_le_mul_of_nonneg_left h3 b0.le]
      · exfalso
        rw [p2, p1] at e0
        have := h2.1
        rw [e0, offs_base D.b0] at this; exact lt_irrefl _ this
  obtain ⟨v, v1, v2, vl, -⟩ := SevenLooseCut.next_look D E l
  obtain ⟨-, p1, p2⟩ := run v v1 (by omega)
  have e0 := (D.look vl).1
  rw [p2, p1] at e0
  have := h2.1
  rw [e0, offs_base D.b0] at this; exact lt_irrefl _ this

/-- **`l` not above `H` with its target below `H`**: over in time, or `Lifts`.  This is `SevenLastHomeOutHalfway.Kept.ends`. -/
theorem stays_low (K : Stays r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : Crew r α c b g g') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h1 : (plc r α c t l).2 ≤ H) (h2 : 0 ≤ offs b (tgt r α c t l).1 ∧ (tgt r α c t l).2 < H) (out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1)
    (hE : r.EpochsBetween (keptEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u, t ≤ u ∧ u ≤ T ∧ Lifts r α c b b' l l' H u := by
  have K' : SevenLastHomeOutHalfway.Kept r α c b b' l l' g g' H t := ⟨K.half, K.low, K.rest, ⟨K.side, h1⟩, h2, K.other, out, K.out'⟩
  obtain ⟨u, a1, a2, a3⟩ := K'.ends O n8 C hB hN hJ hE
  exact ⟨u, a1, a2, lifts_of_lift a3⟩

/-- The epochs of `stand_ends`. -/
def standEpochs (J N S : ℕ) : ℕ := 1 + (tallyEpochs J N S + (keptEpochs J N S + (1 + goneEpochs J N)))

/-- **`l` at rest exactly at `(b, H)`**: over in time, or `Lifts`, or `Spoils`. -/
theorem stand_ends (K : Stays r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (C : Crew r α c b g g') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (hE : r.EpochsBetween (standEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    ∃ u, t ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
  have D := O.duo
  by_contra no
  push Not at no
  have no1 := fun u h1 h2 => (no u h1 h2).1
  have no2 := fun u h1 h2 => (no u h1 h2).2
  unfold standEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨T₁, hE, hX⟩ := epochs_add _ hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have T1 := epochs_le hX
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have z : offs b b = 0 := offs_base D.b0
  -- a service seen by a leader
  have mism : ∀ {τ}, t ≤ τ → τ ≤ T → Stays r α c b b' l l' g g' H τ → plc r α c τ l = (b, H) ∧ tgt r α c τ l = (b, H) → offs b' (plc r α c τ l').1 ≤ 0 →
      Service.InOrder w.1.col (plc r α c τ) (plc r α c τ) H →
      ((r.Looks τ l ∧ Snd w.1.col (plc r α c τ) l) ∨ (r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l' ∧ Sunk r α c H τ)) → False := fun {τ} a1 a2 K p z' V h => by
    by_cases hC : Service.InOrder w.1.col (plc r α c τ) (tgt r α c τ) H
    · have tm := SevenLastMono.team_in D (by rw [p.1, z]) z'
      exact O.opn τ a2 (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay τ).framed, fun β p hp => tm.lead_near hp, H, hC⟩))
    · exact no2 τ a1 a2 ⟨K.half, K.low, K.other, h, p, V, hC⟩
  have step : ∀ {τ}, t ≤ τ → τ + 1 ≤ T₁ → Stays r α c b b' l l' g g' H τ → plc r α c τ l = (b, H) ∧ tgt r α c τ l = (b, H) →
      Stays r α c b b' l l' g g' H (τ + 1) ∧ (plc r α c (τ + 1) l = (b, H) ∧ tgt r α c (τ + 1) l = (b, H)) ∧ (r.Looks τ l → Sunk r α c H (τ + 1)) := by
    intro τ a1 a2 K p
    by_cases hl : r.Looks τ l
    swap
    · rcases D.one τ l with ⟨β, -, -, e1, e2⟩ | ⟨hl', -⟩
      · have p1 : plc r α c (τ + 1) l = (b, H) := by rw [e1, p.1, p.2]; unfold partWay; exact Prod.ext (by simp) (by simp)
        exact ⟨K.next O (by omega) C (no1 τ a1 (by omega)) (by rw [p1, z]), ⟨p1, e2.trans p.2⟩, fun h => absurd h hl⟩
      · exact absurd hl' hl
    have e1 := (D.look hl).2.1
    have p1 : plc r α c (τ + 1) l = (b, H) := by rw [e1, p.1]
    have K' := K.next O (by omega) C (no1 τ a1 (by omega)) (by rw [p1, z])
    have hX' := epochs_earlier a2 hX
    have low : 0 ≤ offs b (tgt r α c (τ + 1) l).1 → (tgt r α c (τ + 1) l).2 < H → False := fun h1 h2 => by
      obtain ⟨v, v1, v2, v3⟩ := stays_low K' O n8 C hB hN hJ (by rw [p1]) ⟨h1, h2⟩ (by rw [p1, z]; exact fun h => absurd h (lt_irrefl _)) (epochs_fewer hX' (Nat.le_add_right _ _))
      exact no1 v (by omega) v2 v3
    have hH := K.no_home D C (by rw [p.1])
    by_cases hS : Snd w.1.col (plc r α c τ) l
    · obtain ⟨z1, z2⟩ := in_of_snd D hS
      rcases K.good O (by omega) C (no1 τ a1 (by omega)) (D.lead τ) hl hS with ⟨-, V, -, -⟩ | ⟨⟨a, -, Z, hF⟩, -, k1, k2⟩
      · exact (mism a1 (by omega) K p z2 V (.inl ⟨hl, hS⟩)).elim
      · rw [p.1] at k2
        rcases k2.lt_or_eq with k2 | k2
        · exact (low (by rw [k1, z]) k2).elim
        · exact ⟨K', ⟨p1, Prod.ext k1 k2⟩, fun _ => K.sunk_next D (K.final_sunk D C hu z1 (SevenLastMono.team_in D z1 z2) (D.lead τ) hF)⟩
    exfalso
    obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, q1, q2, q3⟩ := breaks_at O.symm (by omega) hl hH hS
    have WH : W ≤ H := (hW g (D.inner τ C.mg.1)).trans_eq (K.rest g (.inl rfl)).1
    have ne : tgt r α c (τ + 1) l ≠ (b, H) := fun h => by
      rcases q3 with q3 | q3
      · rw [h, p.1, q3] at q1 q2
        simp only at q1 q2
        rw [z] at q1
        rw [p.1] at hA
        simp only at hA
        rw [z] at hA
        rcases hA with ⟨⟨k, -⟩, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, k, -⟩ | ⟨-, k, -, k'⟩
        · norm_num at k
        · norm_num at k
        · linarith
        · rw [k] at q1; norm_num at q1
        · linarith
      · rw [h, p.1] at q3
        have : Service.sqDist (b, H) (b, H) = 0 := by unfold Service.sqDist; ring
        rw [this] at q3
        exact absurd (pow_pos D.step_pos 2) (not_lt.2 q3)
    have βp : 0 < β := b0.lt_of_ne fun h0 => ne (at_end D.b0 (by rw [q1, p.1, ← h0]; simp only; rw [z]; ring) (by rw [q2, p.1, ← h0]; ring))
    rw [p.1] at hA q1 q2
    simp only at hA q1 q2
    rw [z] at hA q1
    rcases hA with ⟨⟨k, -⟩, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, k, k'⟩ | ⟨-, k, k1, k2⟩
    · norm_num at k
    · norm_num at k
    · linarith
    · refine stays_leave K' O C hB hN hJ (fun u h1 h2 => no1 u (by omega) h2) p1 ?_ (epochs_fewer hX' (Nat.le_add_left _ _))
      have a : 0 < offs b (tgt r α c (τ + 1) l).1 := by rw [q1, k]; linarith
      refine ⟨a, .inl ?_⟩
      rw [q2, k']
      have := lt_min (by norm_num : (0 : ℝ) < 2 / 5) a
      linarith
    · refine low (by rw [q1, k1]; simp) ?_
      rw [q2, k2]
      nlinarith
  have run : ∀ τ, t ≤ τ → τ ≤ T₁ → Stays r α c b b' l l' g g' H τ ∧ plc r α c τ l = (b, H) ∧ tgt r α c τ l = (b, H) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨K, h⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨K₁, p⟩ := ih (by omega)
      obtain ⟨h1, h2, -⟩ := step hτ a K₁ p
      exact ⟨h1, h2⟩
  obtain ⟨v, v1, v2, vl, -⟩ := SevenLooseCut.next_look D E l
  have sunk : ∀ τ, v + 1 ≤ τ → τ ≤ T₁ → Sunk r α c H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro a
      obtain ⟨K₁, p⟩ := run v v1 (by omega)
      exact (step v1 a K₁ p).2.2 vl
    | succ τ hτ ih => exact fun a => (run τ (by omega) (by omega)).1.sunk_next D (ih (by omega))
  obtain ⟨hB0, hR⟩ := O.rels hB
  obtain ⟨K₁, p1, p2⟩ := run (v + 1) (by omega) (by omega)
  refine tally (v₀ := v + 1) n8 (O.mono T1) C.mg.1 hB0 (fun τ h => hR τ (h.trans T1)) (by linarith) (fun τ d1 d2 => ?_) (fun τ d1 d2 => (run τ (by omega) d2).1.rest g (.inl rfl))
    (fun τ d1 d2 => ?_) (fun τ d1 d2 β p hp hl hS => ?_) J (v + 1) le_rfl ?_ (epochs_earlier (by omega) hE)
  · obtain ⟨K, p, -⟩ := run τ (by omega) d2
    exact K.no_home D C (by rw [p])
  · obtain ⟨K, p, -⟩ := run τ (by omega) d2
    exact ⟨by rw [p, z]; exact fun h => absurd h (lt_irrefl _), K.out'⟩
  · obtain ⟨K, q⟩ := run τ (by omega) d2
    obtain ⟨-, z2⟩ := in_of_snd D hS
    rcases K.good O (by omega) C (no1 τ (by omega) (by omega)) hp hl hS with ⟨-, V, -, -⟩ | h
    · refine (mism (by omega) (by omega) K q z2 V ?_).elim
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨hl, hS⟩, .inr ⟨hl, hS, sunk τ d1 d2⟩]
    · exact h
  · unfold pot
    rw [p2]
    simp only
    rw [z]
    linarith [aim_in D (v + 1), K₁.other.2, hB.1]

/-- **A way that is `Done`**, beside `Stays`: over in time, or `Lifts`, or `Spoils`. -/
theorem done_ends (h : Done b H (plc r α c t l) (tgt r α c t l)) (out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) (K : Stays r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T)
    (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (C : Crew r α c b g g') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (standEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u, t ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · obtain ⟨u, a1, a2, a3⟩ := stays_low K O n8 C hB hN hJ h1.2 h2 out (epochs_fewer hE (by unfold standEpochs; omega))
    exact ⟨u, a1, a2, .inl a3⟩
  · exact (gone_ends O.symm hB.symm hN hJ h1 h2 C.mg.1 (K.rest g (.inl rfl)) (epochs_fewer hE (by unfold standEpochs goneEpochs; omega))).elim
  · exact stand_ends K O n8 hu C hB hN hJ h hE

/-! ## 6. From a way of `l` to the end -/

theorem way_aim (h : Way b H q z) : 0 ≤ offs b z.1 := by
  rcases h with h | h | h | h
  · exact h.1.2.ge
  · rw [h.1.2]; exact h.1.1
  · exact h.1.2.2.le
  · exact h.1.2.1.1

/-- A way that starts at its own target is `Away`. -/
theorem way_still (h : Way b H z z) : Away b H z := by
  rcases h with ⟨-, -, h⟩ | ⟨⟨h1, -⟩, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact .inl h
  · exact .inl (by linarith [min_nonneg h1])
  · exact .inl h
  · exact .inr h

/-- The epochs of `Stays.ends`. -/
def staysEpochs (J N S : ℕ) : ℕ := 1 + (1 + (1 + (tallyEpochs J N S + standEpochs J N S)))

/-- **From `Stays` with `l` on a `Way`**, if `l'` has its target below `H` or some follower is more than `1/4` below `H`: over in time, or `Lifts`, or `Spoils`. -/
theorem Stays.ends (S : Stays r α c b b' l l' g g' H s) (h : Way b H (plc r α c s l) (tgt r α c s l)) (aim₀ : Sunk r α c H s ∨ (tgt r α c s l').2 < H) (O : Opn r α c e b b' l l' T)
    (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (C : Crew r α c b g g') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (staysEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
  have D := O.duo
  by_contra no
  push Not at no
  have no1 := fun u h1 h2 => (no u h1 h2).1
  unfold staysEpochs at hE
  obtain ⟨u₁, ⟨u₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₂, ⟨u₂', E₂, h2⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₃, ⟨u₃', E₃, h3⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨T₁, hb, hd⟩ := epochs_add _ hE
  have h1 : u₁' ≤ u₁ := h1
  have h2 : u₂' ≤ u₂ := h2
  have h3 : u₃' ≤ u₃ := h3
  have h4 := epochs_le hb
  have h5 := epochs_le hd
  have hκ : (1 : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast lt_of_lt_of_le (rk_pos (mem_palette w.1.col l)) (rk_le _ _)
  have step : ∀ {τ}, s ≤ τ → τ + 1 ≤ T₁ → Stays r α c b b' l l' g g' H τ → Way b H (plc r α c τ l) (tgt r α c τ l) →
      (Stays r α c b b' l l' g g' H (τ + 1) ∧ Way b H (plc r α c (τ + 1) l) (tgt r α c (τ + 1) l)) ∧ (Away b H (plc r α c τ l) → Away b H (plc r α c (τ + 1) l)) := fun {τ} a1 a2 K W => by
    rcases way_next W K.toCore O (by omega) C (no1 τ a1 (by omega)) with ⟨k1, k2⟩ | ⟨k, k'⟩
    · exact ⟨⟨K.next O (by omega) C (no1 τ a1 (by omega)) k1.side, k1⟩, k2⟩
    · exfalso
      obtain ⟨u, v1, v2, v3⟩ := done_ends k k' (K.next O (by omega) C (no1 τ a1 (by omega)) (done_side k D.b0)) O n8 hu C hB hN hJ (epochs_earlier a2 hd)
      rcases v3 with v3 | v3
      · exact (no u (by omega) v2).1 v3
      · exact (no u (by omega) v2).2 v3
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → Stays r α c b b' l l' g g' H τ ∧ Way b H (plc r α c τ l) (tgt r α c τ l) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, h⟩
    | succ τ hτ ih => exact fun a => (step hτ a (ih (by omega)).1 (ih (by omega)).2).1
  -- `l` has left `(b, H)`
  obtain ⟨v₁, a1, a2, a3, -⟩ := SevenLooseCut.next_look D E₁ l
  have away : ∀ τ, v₁ ≤ τ → τ ≤ T₁ → Away b H (plc r α c τ l) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro a
      have W := (run v₁ a1 a).2
      rw [(D.look a3).1] at W
      exact way_still W
    | succ τ hτ ih =>
      intro a
      obtain ⟨K, W⟩ := run τ (by omega) (by omega)
      exact (step (by omega) a K W).2 (ih (by omega))
  -- a look of `l'` from below `H`
  have dip : ∀ {τ}, s ≤ τ → τ ≤ T₁ → r.Looks τ l' → (plc r α c τ l').2 < H → Sunk r α c H (τ + 1) ∨ (tgt r α c (τ + 1) l').2 < H := fun {τ} d1 d2 hl hlow => by
    obtain ⟨K, -⟩ := run τ d1 d2
    by_cases hS : Snd w.1.col (plc r α c τ) l'
    · rcases K.good O (by omega) C (no1 τ d1 (by omega)) (D.lead' τ) hl hS with ⟨-, -, -, k | k⟩ | ⟨-, -, -, k⟩
      · exact .inr k
      · exact .inl (K.sunk_next D k)
      · exact .inr (k.trans_lt hlow)
    by_cases hH : ∃ H, HomeX (plc r α c τ) H
    · obtain ⟨X, hX⟩ := hH
      rw [(K.home_at D C hX).2.2.1] at hlow
      exact absurd hlow (lt_irrefl _)
    · exact .inr ((D.bad_mono hl ⟨hH, hS⟩).2.trans_lt hlow)
  have aim : ∀ τ, s ≤ τ → τ ≤ T₁ → Sunk r α c H τ ∨ (tgt r α c τ l').2 < H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => aim₀
    | succ τ hτ ih =>
      intro a
      rcases ih (by omega) with k | k
      · exact .inl ((run τ hτ (by omega)).1.sunk_next D k)
      rcases D.one τ l' with ⟨β, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
      · exact .inr (by rw [e2]; exact k)
      · exact dip hτ (by omega) hl (e0 ▸ k)
  obtain ⟨v₂, c1, c2, c3, -⟩ := SevenLooseCut.next_look D E₂ l'
  have low : ∀ τ, v₂ ≤ τ → τ ≤ T₁ → Sunk r α c H τ ∨ ((plc r α c τ l').2 < H ∧ (tgt r α c τ l').2 < H) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro a
      refine (aim v₂ (by omega) a).imp id fun k => ⟨?_, k⟩
      rw [← (D.look c3).1]; exact k
    | succ τ hτ ih =>
      intro a
      rcases ih (by omega) with k | ⟨k, k'⟩
      · exact .inl ((run τ (by omega) (by omega)).1.sunk_next D k)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · refine .inr ⟨?_, by rw [e2]; exact k'⟩
        rw [e1]; exact mix_lt b0 b1 k k'
      · exact (dip (by omega) (by omega) hl k).imp id fun k2 => ⟨by rw [e1]; exact k, k2⟩
  have calm : ∀ τ, v₂ ≤ τ → τ ≤ T₁ → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ d1 d2 ⟨X, hX⟩ => by
    obtain ⟨-, k1, k2, -⟩ := (run τ (by omega) d2).1.home_at D C hX
    rcases low τ d1 d2 with ⟨q, hq, k⟩ | ⟨k, -⟩
    · rw [k1 q hq] at k; linarith
    · rw [k2] at k; exact lt_irrefl _ k
  obtain ⟨v₃, d1, d2, d3, -⟩ := SevenLooseCut.next_look D E₃ l
  have out : ∀ τ, v₃ + 1 ≤ τ → τ ≤ T₁ → 0 < offs b (plc r α c τ l).1 → 0 < offs b (tgt r α c τ l).1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun a => out_next D.symm (calm v₃ (by omega) (by omega)) (.inl d3)
    | succ τ hτ ih => exact fun a => out_next D.symm (calm τ (by omega) (by omega)) (.inr (ih (by omega)))
  obtain ⟨hB0, hR⟩ := O.rels hB
  obtain ⟨K₃, W₃⟩ := run (v₃ + 1) (by omega) (by omega)
  refine tally (v₀ := v₃ + 1) n8 (O.mono h5) C.mg.1 hB0 (fun τ h => hR τ (h.trans h5)) (by linarith) (fun τ f1 f2 => calm τ (by omega) f2) (fun τ f1 f2 => (run τ (by omega) f2).1.rest g (.inl rfl))
    (fun τ f1 f2 => ⟨out τ f1 f2, (run τ (by omega) f2).1.out'⟩) (fun τ f1 f2 β p hp hl hS => ?_) J (v₃ + 1) le_rfl ?_ (epochs_earlier (by omega) hb)
  · obtain ⟨K, -⟩ := run τ (by omega) f2
    rcases K.good O (by omega) C (no1 τ (by omega) (by omega)) hp hl hS with ⟨k, -⟩ | k
    · exact absurd k ((away τ (by omega) f2).ne D.b0)
    · exact k
  · have k1 := ((hR (v₃ + 1) (by omega)).1 g (D.inner _ C.mg.1)).2.2
    rw [(K₃.rest g (.inl rfl)).2] at k1
    unfold pot
    linarith [aim_in D (v₃ + 1), K₃.other.2, way_aim W₃, hB.1]

/-- The followers of `SevenLastHomeOutRising.Kept` are those of `Stays`, beside a `Crew`. -/
theorem stays_of_kept (K : SevenLastHomeOutRising.Kept r α c b' l' H t) (D : Duo r α c e b b' l l') (hu : Hues r α c) (C : Crew r α c b g g') (o : 0 ≤ offs b (plc r α c t l).1)
    (out : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1) : Stays r α c b b' l l' g g' H t := by
  have two : ∀ {j k}, k ≠ j → Fo r α c k → w.1.col k = w.1.col j → Two r α c j := fun {j k} h1 h2 h3 => by
    obtain ⟨f, f', hf, hf', hne⟩ := hu
    by_cases e1 : f = j
    · subst e1
      exact ⟨k, f', h1, fun h => hne (by rw [h]), h2, hf', by rw [h3]; exact hne⟩
    · by_cases e2 : f' = j
      · subst e2
        exact ⟨f, k, e1, h1, hf, h2, by rw [h3]; exact hne⟩
      · exact ⟨f, f', e1, e2, hf, hf', hne⟩
  have tw : Two r α c g ∧ Two r α c g' := by
    rcases C.kind with ⟨rfl, h, -, ⟨h1, h2⟩, -, h3, -⟩ | ⟨h1, h2, -⟩
    · have := two (j := g') (k := h) (fun h => by rw [h] at h3; exact lt_irrefl _ h3) h1.1 h2
      exact ⟨this, this⟩
    · exact ⟨two h1.symm C.mg'.1 h2, two h1 C.mg.1 h2.symm⟩
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_, ?_, o, K.2⟩, fun j hj h => ?_, out⟩
  · rcases K.1 j hj.1 with k | k
    · exact k.1
    · exact absurd (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj.1⟩ hj.2 k.1) D.ne
  · rcases K.1 j hj with ⟨⟨h1, h2⟩, -⟩ | ⟨-, h1, h2, -⟩
    · exact ⟨by linarith [(abs_le.1 h1).2], by linarith [(abs_le.1 h2).2]⟩
    · exact ⟨h2, h1.trans h2⟩
  · rintro j (rfl | rfl)
    exacts [K.rest D C.mg.1 C.mg.2 tw.1, K.rest D C.mg'.1 C.mg'.2 tw.2]
  · rcases K.1 j hj with ⟨⟨h1, -⟩, -⟩ | ⟨-, h1, -⟩
    · linarith [(abs_le.1 h1).1]
    · exact h1.trans_lt h

/-- **`Stalled` of `SevenLastHomeOutRising.lean`**, if `l` is on a `Way` or at the end of one, as it is after `Rising`, and `l'` has its target below `H` or some follower is more than `1/4` below `H`: over in time, or `Lifts`, or `Spoils`. -/
theorem stalled_ends (S : Stalled r α c b b' l l' H s) (h : Way b H (plc r α c s l) (tgt r α c s l) ∨ Done b H (plc r α c s l) (tgt r α c s l))
    (aim₀ : Sunk r α c H s ∨ (tgt r α c s l').2 < H) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (staysEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
  have D := O.duo
  have z : offs b (plc r α c s l).1 = 0 := by rw [S.home, offs_base D.b0]
  have z' : offs b' (plc r α c s l').1 = 0 := by rw [S.home', offs_base D.b0']
  obtain ⟨g, g', C⟩ := crew_of D n8 (SevenLastMono.team_in D z.le z'.le) (S.one D n8)
  have K := stays_of_kept S.kept D hu C z.ge (by rw [z']; exact fun h => absurd h (lt_irrefl _))
  rcases h with h | h
  · exact K.ends h aim₀ O n8 hu C hB hN hJ hE
  · exact done_ends h (by rw [z]; exact fun h => absurd h (lt_irrefl _)) K O n8 hu C hB hN hJ (epochs_fewer hE (by unfold staysEpochs; omega))

/-- **From `Rising`: over in time, or `Lifts`, or `Spoils`.**  `Stalled` is gone. -/
theorem rising_spoils (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (SevenLastHomeOutRising.risingEpochs J N + (1 + staysEpochs J N (SevenStartEnds.size δ w.1))) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
  have D := O.duo
  by_cases hM : Mixed r α c b
  · obtain ⟨u, h1, h2, h3⟩ := SevenLastHomeOutRising.rising_mixed O n8 hM hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _))
    exact ⟨u, h1, h2, .inr (spoils_of_spoiled h3 D)⟩
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 (epochs_fewer hE (Nat.le_add_left _ _))
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E l
  have hE := epochs_earlier (by omega : s + 1 ≤ u) hE
  obtain ⟨p, p'⟩ := h.ends
  have z : offs b (plc r α c s l).1 = 0 := by rw [p, offs_base D.b0]
  have z' : offs b' (plc r α c s l').1 = 0 := by rw [p', offs_base D.b0']
  have tm := SevenLastMono.team_in D z.le z'.le
  obtain ⟨g, g', C⟩ := crew_of D n8 tm (by
    unfold Mixed at hM
    push Not at hM
    exact hM.imp fun i hi f f' h1 h2 h3 h4 h5 h6 => hi f f' h1 h2 ⟨h3, h5⟩ ⟨h4, h6⟩)
  have K := stays_of_kept (SevenLastHomeOutRising.kept_of_rising h D) D h.hues C z.ge (by rw [z']; exact fun h => absurd h (lt_irrefl _))
  by_cases no : Lifts r α c b b' l l' H s
  · exact ⟨s, le_rfl, by omega, .inl no⟩
  have noS : ¬ Sunk r α c H s := fun ⟨q, hq, k⟩ => by rw [(h.foll q hq).1] at k; linarith
  have aim : (tgt r α c (s + 1) l').2 < H := by
    rcases K.good O (by omega) C no (D.lead' s) h.look.1 h.look.2 with ⟨-, -, -, k⟩ | ⟨⟨a, -, Z, hF⟩, -⟩
    · exact k.resolve_right noS
    · exact absurd (K.final_sunk D C h.hues z.le tm (D.lead' s) hF) noS
  have W : Way b H (plc r α c s l) (tgt r α c s l) := .inl ⟨⟨z, by rw [h.up.1, offs_base D.b0]⟩, by rw [p], h.up.2⟩
  have fin : ∃ u, s + 1 ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
    rcases way_next W K.toCore O (by omega) C no with ⟨k, -⟩ | ⟨k, k'⟩
    · exact (K.next O (by omega) C no k.side).ends k (.inr aim) O n8 h.hues C hB hN hJ hE
    · exact done_ends k k' (K.next O (by omega) C no (done_side k D.b0)) O n8 h.hues C hB hN hJ (epochs_fewer hE (by unfold staysEpochs; omega))
  obtain ⟨u, h1, h2, h3⟩ := fin
  exact ⟨u, by omega, h2, h3⟩

/-! ## 7. Two cuts of `Spoils` -/

/-- **`Spoils` without two cases that end**, still a condition on one state: `l'` below its home line with its target, beside a half of its own that holds `H` with two colours; and `l'` at rest at its end, with one old target, which is `Lone`. -/
structure Spoilt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop extends Spoils r α c b b' l l' H t where
  high : ¬ (Split r α c b' H t ∧ Beneath b' H (plc r α c t l') ∧ Below b' H (tgt r α c t l'))
  more : ¬ (SevenLastHomeOutFoll.AtEnd r α c b' l' H t ∧ ∃ g, SevenLastHomeOutBack.Lone r α c H t g ∧ (tgt r α c t g).2 ≠ H ∧ (∀ i, i ≠ g → Fo r α c i → (plc r α c t i).2 = H) ∧ |(plc r α c t g).2 - H| ≤ 1 / 4)

/-- **The cuts**: `low_ends` and `lone_rest` of `SevenLastHomeOutMeets.lean`. -/
theorem Spoils.cut (h : Spoils r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (goneEpochs J N + loneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) : Spoilt r α c b b' l l' H t :=
  ⟨h, fun ⟨h1, h2, h3⟩ => SevenLastHomeOutMeets.low_ends O hB hN hJ h1 h2 h3 (epochs_fewer hE (Nat.le_add_right _ _)),
    fun ⟨h1, _, h2, h3, h4, h5⟩ => SevenLastHomeOutMeets.lone_rest O n8 hB hN hJ h.rest h1 h2 h3 h4 h5 (epochs_fewer hE (Nat.le_add_left _ _))⟩

/-- **Who is pending in `Spoils`**: `l'` or a follower. -/
theorem Spoils.who (h : Spoils r α c b b' l l' H t) (D : Duo r α c e b b' l l') : ∃ j, tgt r α c t j ≠ plc r α c t j ∧ (j = l' ∨ Fo r α c j) := by
  by_contra hc
  push Not at hc
  have : tgt r α c t = plc r α c t := funext fun j => by
    by_contra hj
    obtain ⟨h1, h2⟩ := hc j hj
    refine h2 fun β hβ hw => ?_
    rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hj (h.rest.2.trans h.rest.1.symm)
    · exact h1 rfl
  exact h.old (this ▸ h.serv)

/-- The epochs of `rising_spoilt`. -/
@[irreducible] def spoiltEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := (SevenLastHomeOutRising.risingEpochs J N + (1 + staysEpochs J N S)) + (goneEpochs J N + loneEpochs n κ ρ B J N S)

/-- **From `Rising`: over in time, or `Lifts`, or `Spoilt`.** -/
theorem rising_spoilt (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (spoiltEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoilt r α c b b' l l' H u) := by
  unfold spoiltEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  obtain ⟨u, h1, h2, h3⟩ := rising_spoils (O.mono (epochs_le hE₂)) n8 hB hN hJ h hE₁
  exact ⟨u, h1, h2.trans (epochs_le hE₂), h3.imp id fun h => h.cut O n8 hB hN hJ (epochs_earlier h2 hE₂)⟩

/-- **If some follower has the colour of `l`, only `Spoilt` is left.** -/
theorem rising_hue (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hue : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (spoiltEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Spoilt r α c b b' l l' H u := by
  obtain ⟨u, h1, h2, h3⟩ := rising_spoilt O n8 hB hN hJ h hE
  obtain ⟨f, hf, hc⟩ := hue
  exact ⟨u, h1, h2, h3.resolve_left fun h => h.apart.2 f hf hc⟩

/-- **With exactly two colours only `Spoilt` is left.** -/
theorem rising_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (spoiltEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Spoilt r α c b b' l l' H u :=
  rising_hue O n8 (SevenLastHomeOutHalfway.all_of_two h2 h.hues _ (mem_palette _ l)) hB hN hJ h hE

/-! ## 8. The residual of case B with both leaders home -/

/-- **What is left after a homecoming with all followers at rest**: between `s` and `T` a false start, or `Inside`, or followers of two colours and `Lifts` or `Spoilt`.  `Rising` and `Stalled` are gone; `Spoiled` is replaced by `Spoilt`, so a `Spoiled` state that survives the two cuts is still here. -/
def Leaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ (Lifts r α c b b' l l' H τ ∨ Spoilt r α c b b' l l' H τ)))

/-- With exactly two colours `Leaves` is a false start, or `Inside`, or `Spoilt`. -/
theorem Leaves.two (h : Leaves r α c b b' l l' H s T) (h2 : (palette w.1.col).card = 2) :
    SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Inside r α c b b' l l' H τ ∨ Spoilt r α c b b' l l' H τ) := by
  refine h.imp id fun ⟨τ, a1, a2, a3⟩ => ⟨τ, a1, a2, a3.imp id fun ⟨hu, k⟩ => k.resolve_left fun k => ?_⟩
  have := k.apart.three hu
  omega

/-- The epochs that `leaves_of_left` and `outLeaves_of` need after the old bound. -/
@[irreducible] def leaveEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := spoiltEpochs n κ ρ B J N S + SevenLastHomeOutHalfway.dropEpochs J N S

/-- `Left` up to `T₁`, and `leaveEpochs` more: `Leaves`. -/
theorem leaves_of_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Left r α c b b' l l' H s T₁)
    (hE : r.EpochsBetween (leaveEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : Leaves r α c b b' l l' H s T := by
  have h1 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3 | a3⟩
  · exact .inl ⟨τ, a1, a2.trans h1, a3⟩
  · obtain ⟨u, v1, v2, v3⟩ := rising_spoilt O n8 hB hN hJ a3 (epochs_earlier a2 (epochs_fewer hE (by unfold leaveEpochs; omega)))
    exact .inr ⟨u, a1.trans v1, v2, .inr ⟨a3.hues, v3⟩⟩
  · exact .inr ⟨τ, a1, a2.trans h1, .inl a3⟩

/-- **`OutLast` with `Leaves` in place of `Left`**, and with `Falsely` only if the leaders are `Apart` and the half of `l` is not `Mixed`. -/
structure OutLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ Leaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `OutLast` up to `T₁`, and `leaveEpochs` more: over in time, or `OutLeaves`. -/
theorem outLeaves_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutArrived.OutLast r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (leaveEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : OutLeaves r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | h5
  · exact .inl ⟨⟨H, h5.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, leaves_of_left O n8 hB hN hJ a3 hE⟩⟩, h6⟩
  · obtain ⟨k1, _, _, _, _, _, _, _, k2⟩ := SevenLastHomeOutHalfway.falsely_or_lift O n8 hB hN hJ h5 (epochs_earlier h3 (epochs_fewer hE (by unfold leaveEpochs; omega)))
    obtain ⟨H, h5, h6, τ, h7, h8, h9⟩ := h5
    exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2.apart, k1⟩

/-- The epochs of `over_or_homeLeaves`. -/
def homeLeavesEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := lastEpochs n κ ρ B J N S + leaveEpochs n κ ρ B J N S

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutLeaves`, or `InLess` as it is. -/
def HomeLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutLeaves r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeLeaves` for one of the leaders.  This is `over_or_homeRests` without `Stalled`, with `Lifts` or `Spoilt` in place of `Spoiled`. -/
theorem over_or_homeLeaves (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (homeLeavesEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeLeaves r α c b b' l l' t T ∨ HomeLeaves r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeLeavesEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutArrived.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outLeaves_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outLeaves_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutSpoiled
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
