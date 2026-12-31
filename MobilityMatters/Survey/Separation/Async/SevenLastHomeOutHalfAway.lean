module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfServed
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutStuck

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `HalfAway` occurs, and is reduced to a wrong old target

Hub task 7923, after 7906 (`SevenLastHomeOutHalfServed.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (3) of the task, an admitted run that reaches `HalfAway`; and for items (1) and (2) a residual `HalfWrong`, a condition on one state that is contained in
`HalfAway`.  Whether the start is over in time from there is open, for two colours and for more.

`HalfAway` (7906): `l'` looks at `t` from its end `(b', H)`, where its target is too, and has a good view; its half holds `H` with two colours (`Split`); the places are those of a service on `H`; `l` is strictly inside, or at its end on its way inside or straight up; and a
robot other than `l'` has an *old target*, that is a target that is not its place.

## 1. Which old targets are right

Under `H` an old target is right in two cases only.

* **`RightCall`**, a follower: it is on its way down to its own row, and the leader of its half rests at the signal point that calls it there.  At `HalfAway` this leader is `l`, strictly inside (`RightCall.caller`).  So every old target of a follower in the half of `l'` is wrong, and so is
  every old target of a follower on its own row (`row_wrong`).
* **`RightLead`**, the leader `l`: place and target are on the ray of one follower of its half, outwards only if this follower is not on its row, inwards only if it is, and the target keeps the order of the service.  A target above `H` is wrong (`up_wrong`).

If all old targets are right, the state is clean, so the start is over (`right_over`).  Hence in an open run `HalfAway` is **`HalfWrong`**: `HalfAway` with a wrong old target.  What this takes out are states in which the start is over at once; that a state is taken out from which it is over only
later is not claimed.

## 2. The run

Eight robots `0, …, 7` from left to right with the colours `1 0 0 1 1 0 0 1` (rank `1` for colour `0`, rank `2` for colour `1`), `H = 0`, rows `-3/2` and `-5/2`; the start and the first four events are those of `SevenLastHomeOutStuck.lean` (7914).  All robots are idle at the start, and the right
leader `7` is at the signal point that sends `6` to the row of rank `2`; the rank of `6` is `1`.  Here `l = 7` and `l' = 0`.

1. `6` looks, obeys the wrong signal (target `-5/2`), and moves to `-3/2`, its own row, where it is not activated again up to `σ`.
2. `7` looks, has no good view, and breaks level outwards; the move stops on the ray of follower `4`, strictly inside.
3. At `σ` the left leader `0` looks.  It is at its end, its half is on `0` with two colours, and the places are a service on `0`: `HalfAway`.  Both leaders rest; the only old target is that of `6`, and it is wrong.

## 3. Why the argument stops here (by hand, no Lean statement)

As long as the follower with the wrong target sleeps, which can last one epoch, the service of both halves goes on rightly, and all other followers can reach their rows before it moves.  Then no follower on `H` is left as a mark for the height `H`, which `Holds.next` and `blind_over` need.  After that
one has to exclude views of a final phase, or of a service on another height, with one follower off its row; if it is at most `1/4` below its row, it can be read as one that obeys a last signal.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low`, `hN`, `hJ` (lower bounds
for `N`, `J`).  *Away* is `h : HalfAway` at `t`.  *Step* is `hδ : 0 < δ` and `hδ' : δ ≤ 1/50`.  *Met* is `h : AwayMet r σ`: what the run has at `σ`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`away_reached`**, item (3) | Step | PROVED: an admitted run from idle robots in a frame, `RestRooted` at `0`, and a time `σ` with `HalfAway` and `HalfWrong`, not over up to `σ`; `l` strictly inside, both leaders at rest, exactly one old target, that of follower `6`; `n = 8`, two colours |
| **`not_neverAway`**, "`HalfAway` cannot occur" | none | PROVED: `NeverAway` is false |
| **`right_over`** | Away, Duo, `hf` (every old target of a follower is a `RightCall`), `hl : RightLead` for `l` | PROVED: the start is over at `t` |
| **`wrong_of`** | Open, `ht`, Away | PROVED: `HalfWrong` at `t` |
| `HalfWrong.away` (a field), `HalfWrong.halfServed` | `h : HalfWrong`, for the second Duo | PROVED: containment in `HalfAway`, in `HalfServed` |
| `row_wrong` | Duo, `hf` (`f` is a follower), `hr` (it is on its own row), `old` (it has an old target) | PROVED: no `RightCall` |
| `RightCall.caller` | `R : RightCall`, Away, Duo, `hf` | PROVED: `f` is in the half of `l`, and `l` rests at the signal point for `f`, strictly inside |
| `up_wrong` | Away, Duo, `up` (the target of `l` is above `H`) | PROVED: no `RightLead` |
| `served_wrong_on` | Open, Eight, Low, `h : HalfServed` from `s` to `σ`, `S : Split` at `σ`, `hE` (`servedOnEpochs` from `σ` to `T`) | PROVED: `HalfWrong` at `σ`, or `SoonOld` from `σ` and `HalfStuck` at some `ρ ≤ T`; as the run is open this means "or over in time" |
| **`over_or_homeHalfWrong`** | Duo, Eight, `hF` (a frame at the start), Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'`, `off` (the target of a leader is off its base column), `hE₁`, `hE₂` (epochs) | PROVED: over in time, or `HomeHalfWrong` for one of the leaders |
| `WrongStep.halfStep`; `wrongStep_of` | `h : WrongStep`; Open, `h : HalfStep` | PROVED: containment; the same in an open run |
| `away_ord` | Away, Duo | PROVED: a team, and the places keep the order of the service |
| `halts`; `awayMet_ex` | Step | PROVED: the run |
| `met_ends`, `met_cells`, `met_post`, `met_snd` | none | PROVED: the last places are a service on `0`, and `0` has a good view |
| `AwayMet.away`, `AwayMet.split`, `AwayMet.only`, `AwayMet.inside`, `AwayMet.foll` | Met | PROVED: `HalfAway`; `Split`; the only old target; `7` is strictly inside; the followers are `1` to `6` |
| `RightCall`, `RightLead`, `HalfWrong`, `WrongStep`, `HomeHalfWrong`, `halted`, `met`, `met'`, `AwayMet` | | DEFINED |
| `NeverAway` | | DEFINED, and refuted |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  `halts`, `awayMet_ex`, `AwayMet.split` and `AwayMet.only` follow `arrives`, `caught_reached`, `Caught.split` and `Caught.only` of `SevenLastHomeOutStuck.lean`, which are stated for a later state and
the look of the other leader.

**Not covered here.**

* **Whether the start is over in time from `HalfWrong`**, with two colours or more: neither proved nor refuted, also not for the run above.  Open are: a follower in the half of `l'` with any old target; a follower in the half of `l` with an old target that is no `RightCall`; the leader `l`, strictly inside or at its
  end, with a target that is no `RightLead`, for example straight up from its end.
* **Which of these cases occur.**  The run shows one: a follower on its own row in the half of `l` with its target below, `l` strictly inside and at rest.  For the others neither a run is given nor a proof that there is none.
* **Whether `HalfAway` occurs where the reduction needs it**, that is after a first last step of case B with both leaders home and the target of `l'` outside.  The run starts from rest, and nothing is stated about last steps in it.
* **That the residual is strictly smaller in open runs**: it is not; in an open run `HalfAway` and `HalfWrong` are the same.
* The run has `n = 8`, two colours in the order above and `δ ≤ 1/50`.
* **`HalfStuck`**, a part of `StuckOld`: taken over.
* Everything else that `SevenLastHomeOutHalfServed.lean` lists as not covered: the rest of `StuckOld` and `SoonOld`; `Reunion`; `Apart` leaders with one of them inside; `Dip`; `Meets` in the cases named there; `Back`; `Ended`; `OldLead`; `Falsely`; `InLess`; a leader off its base column at the last step; case C; `n = 6`, odd
  teams, case A2.1.  So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutHalfAway

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run vis look_ext fair_run even_run part_one)
open SevenNotRich (points framed_points team)
open SevenLastHomeOld (five8 odd8 cell_r fol8 offs_l r1 r2 Ends s₁ c₁ nums)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base fol_iff)
open SevenReturns (offs_inj)
open SevenLastManyRoot (hue two_hues twice sideL sideR offs_pt st upd st_ends st_foll cells_st lead_or BL BR ends_B ends_BR post_mk served_far cell_6 full full' wh' wf Post dest_ex endR in_c)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (HomeStuck fullEpochs)
open SevenLastHomeOutHalf (halfEpochs SunkHalf steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutStuck (wrong halt₁ halt_nums halt_eq halt_end origin_cells served_flat goes_6 goes_out Phase phase_open Arrives)

/-! ## 1. Which old targets are right -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f p : Fin w.1.n}
  {s t σ T T₁ N J : ℕ} {H B β : ℝ}

/-- **The old target of the follower `f` is right under `H`**: it is on the way down from its place to its own row, and the leader of its half rests at the signal point that calls `f` to this row. -/
def RightCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop :=
  rowOf w.1.col H f ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ H ∧
    ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t f).1 ∧ plc r α c t p = signalFor w.1.col (plc r α c t) β H f ∧ tgt r α c t p = plc r α c t p

/-- **The way of the leader `l` is right under `H`**: place and target are on the ray from its end to the signal point of one follower of its half, outwards only if this follower is not on its row, inwards only if it is; and if the target is on the ray of a
follower, the closer ones are on their rows. -/
def RightLead (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (∃ f, Foll w.1.n (plc r α c t f).1 ∧ Own b (plc r α c t f).1 ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧
    plc r α c t l = onWay b H (signalFor w.1.col (plc r α c t) b H f) s ∧ tgt r α c t l = onWay b H (signalFor w.1.col (plc r α c t) b H f) s' ∧
      (s < s' → (plc r α c t f).2 ≠ rowOf w.1.col H f) ∧ (s' < s → (plc r α c t f).2 = rowOf w.1.col H f)) ∧
  OrdAt w.1.col (plc r α c t) b H (tgt r α c t l)

/-- **`HalfAway` with a wrong old target**, a condition on one state (and that `l'` looks): some follower has an old target that is no `RightCall`, or the way of `l` is no `RightLead`. -/
structure HalfWrong (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  away : HalfAway r α c b b' l l' H t
  wrong : (∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f ∧ ¬ RightCall r α c H t f) ∨ ¬ RightLead r α c b l H t

/-- At `HalfAway` the robots are a team, and the places keep the order of a service on `H`. -/
theorem away_ord (h : HalfAway r α c b b' l l' H t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e ∧ Ord w.1.col (plc r α c t) (plc r α c t) H := by
  obtain ⟨g, k, q, C, F, ne⟩ := h.split
  have M := mark_of C F ne
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D h.view
  have tm := SevenLastMono.team_in D z z'
  refine ⟨tm, ?_⟩
  obtain ⟨a, ha, -, Z, hI | hF⟩ := h.view
  · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) (by rw [h.home.1])).1
    rw [h.home.1] at top
    obtain rfl : H = Z := top
    exact (SevenSeenService.serve_of tm (D.lead' t) hI).2
  · exact absurd (SevenLastHomeOutLess.one_hue (SevenLastHomeOutFalse.gap_final D (D.lead' t) hF M.1) (SevenLastHomeOutFalse.gap_final D (D.lead' t) hF M.2.1) M.2.2.2) M.2.2.1

/-- **At `HalfAway` with right old targets only the start is over**: the state is clean. -/
theorem right_over (h : HalfAway r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hf : ∀ f, Fo r α c f → tgt r α c t f ≠ plc r α c t f → RightCall r α c H t f)
    (hl : RightLead r α c b l H t) : Over r α c t := by
  obtain ⟨tm, od⟩ := away_ord h D
  have fo : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fo r α c f := fun {f} hf => by
    rcases SevenLastLeft.foll_or_lead D 0 f with k | rfl | rfl
    · exact k
    · exact absurd hf (tm.not_foll (D.lead t))
    · exact absurd hf (tm.not_foll (D.lead' t))
  have col : ∀ {f}, Fo r α c f → (tgt r α c t f).1 = (plc r α c t f).1 := fun {f} hf => by
    have h1 : Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
    exact (Settle.inner_at D.n5 h1 (Settle.same_inner D.n5 (D.cells 0) h1 hf)).trans (Settle.inner_at D.n5 (D.cells t) (D.inner t hf)).symm
  have rest' : tgt r α c t l' = plc r α c t l' := h.home.2.trans h.home.1.symm
  have S : Serve w.1.col (plc r α c t) (tgt r α c t) H := by
    refine ⟨h.serve.two, fun f k => ⟨col (fo k), ?_⟩, fun β p hp => ?_⟩
    · by_cases e1 : tgt r α c t f = plc r α c t f
      · by_cases row : (plc r α c t f).2 = rowOf w.1.col H f
        · exact .inl ⟨e1, .inr row⟩
        rcases (h.serve.foll f k).2 with ⟨-, k2⟩ | ⟨k1, k2, k3, β, p, k4, k5, k6, -⟩
        · exact .inl ⟨e1, k2⟩
        · refine .inr ⟨by rw [e1]; exact k1, by rw [e1], k3, β, p, k4, k5, k6, ?_⟩
          rcases D.third k4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨g, g1, g2, s, s', s0, s1, s0', s1', x1, y1, -, i1⟩ := hl.1
            obtain ⟨rfl, rfl⟩ := ray_one tm k4.1 k k5 g1 g2 one_pos le_rfl s0 s1 (by rw [onWay_one]; exact k6.symm.trans x1)
            rcases s1'.lt_or_eq with i | rfl
            · exact absurd (i1 i) row
            · exact y1.trans x1.symm
          · exact rest'
      · exact .inr (hf f (fo k) e1)
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl.1
      · rw [rest']; exact h.serve.lead _ _ hp
  have R : Ord w.1.col (plc r α c t) (tgt r α c t) H := fun β p hp => by
    refine ⟨(od β p hp).1, ?_⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hl.2
    · rw [rest']; exact (od _ _ hp).1
  exact .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => tm.lead_near hp, H, .inl ⟨S, R⟩, SevenSeenService.serve_notLow tm S⟩)

/-- **From `HalfAway` in an open run: some old target is wrong.** -/
theorem wrong_of (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : HalfAway r α c b b' l l' H t) : HalfWrong r α c b b' l l' H t := by
  refine ⟨h, ?_⟩
  by_contra k
  push Not at k
  exact O.opn t ht (right_over h O.duo k.1 k.2)

/-- **`HalfWrong` is contained in `HalfServed`** too. -/
theorem HalfWrong.halfServed (h : HalfWrong r α c b b' l l' H σ) (D : Duo r α c e b b' l l') : HalfServed r α c b' l' H σ σ := h.away.halfServed D

/-- **An old target of a follower on its own row is wrong.** -/
theorem row_wrong (D : Duo r α c e b b' l l') (hf : Fo r α c f) (hr : (plc r α c t f).2 = rowOf w.1.col H f) (old : tgt r α c t f ≠ plc r α c t f) : ¬ RightCall r α c H t f := by
  rintro ⟨h1, h2, -⟩
  have h3 : Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  exact old (Prod.ext ((Settle.inner_at D.n5 h3 (Settle.same_inner D.n5 (D.cells 0) h3 hf)).trans (Settle.inner_at D.n5 (D.cells t) (D.inner t hf)).symm)
    (le_antisymm h2 (hr.trans_le h1)))

/-- **The only right old target of a follower at `HalfAway`** is that of a follower on `H` or above its row in the half of `l`, while `l` rests strictly inside, at the signal point for it.  So every old target in the half of `l'` is wrong. -/
theorem RightCall.caller (R : RightCall r α c H t f) (h : HalfAway r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hf : Fo r α c f) :
    Own b (plc r α c t f).1 ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b H f ∧ tgt r α c t l = plc r α c t l ∧ offs b (plc r α c t l).1 < 0 := by
  obtain ⟨tm, -⟩ := away_ord h D
  obtain ⟨-, -, -, β, p, k4, k5, k6, k7⟩ := R
  have fact := tm.way_facts (col := w.1.col) (Ξ := H) k4.1 (D.inner t hf).foll k5 zero_le_one le_rfl
  rw [onWay_one, ← k6] at fact
  have ne : (plc r α c t p).1 ≠ β := fun e1 => one_ne_zero (fact.2.2.2.2.2.1 e1)
  rcases D.third k4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨k5, k6, k7, (SevenLastHomeOld.in_of_snd D h.view).1.lt_of_ne fun e1 => ne (offs_inj D.b0 (e1.trans (offs_base D.b0).symm))⟩
  · exact absurd (congrArg Prod.fst h.home.1) ne

/-- **A leader with a target above `H` has a wrong one**: so a leader `l` on its way straight up from its end. -/
theorem up_wrong (h : HalfAway r α c b b' l l' H t) (D : Duo r α c e b b' l l') (up : H < (tgt r α c t l).2) : ¬ RightLead r α c b l H t := by
  obtain ⟨tm, -⟩ := away_ord h D
  rintro ⟨⟨f, f1, f2, s, s', -, -, s0, s1, -, y1, -⟩, -⟩
  have := (tm.way_facts (col := w.1.col) (Ξ := H) (D.lead t).1 f1 f2 s0 s1).2.2.1
  rw [← y1] at this
  linarith

/-! ## 2. The residual -/

/-- **`HalfServed` beside `Split`**: over in time, or `HalfWrong` at once, or `HalfStuck` later. -/
theorem served_wrong_on (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : HalfServed r α c b' l' H s σ) (S : Split r α c b' H σ)
    (hE : r.EpochsBetween (servedOnEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) :
    HalfWrong r α c b b' l l' H σ ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ :=
  (served_on O n8 hB hN hJ h S hE).imp (wrong_of O (epochs_le hE)) id

/-- `HalfStep` of `SevenLastHomeOutHalfServed.lean` with `HalfWrong` in place of `HalfAway`. -/
def WrongStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (HalfWrong r α c b b' l l' H σ ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

/-- **`WrongStep` is contained in `HalfStep`.** -/
theorem WrongStep.halfStep (h : WrongStep r α c b b' l l' s T) : HalfStep r α c b b' l l' s T := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp HalfWrong.away id⟩

/-- In an open run `HalfStep` is `WrongStep`. -/
theorem wrongStep_of (O : Opn r α c e b b' l l' T) (h : HalfStep r α c b b' l l' s T) : WrongStep r α c b b' l l' s T := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (wrong_of O h1) id⟩

/-- **The residual of case B with both leaders home**: `HomeHalfServed`, with `WrongStep` for both leaders at every state up to `T₁`. -/
structure HomeHalfWrong (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  served : HomeHalfServed r α c b b' l l' t T₁ T
  wrong : ∀ s ≤ T₁, WrongStep r α c b b' l l' s T ∧ WrongStep r α c b' b l' l s T

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeHalfWrong` for one of the leaders. -/
theorem over_or_homeHalfWrong (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeHalfWrong r α c b b' l l' t T₁ T ∨ HomeHalfWrong r α c b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr (((over_or_homeHalfServed D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂).resolve_left hO).imp (fun h => ?_) fun h => ?_)
  · exact ⟨h, fun s hs => ⟨wrongStep_of O (h.half s hs).1, wrongStep_of O.symm (h.half s hs).2⟩⟩
  · exact ⟨h, fun s hs => ⟨wrongStep_of O.symm (h.half s hs).1, wrongStep_of O (h.half s hs).2⟩⟩

end time

/-! ## 3. A run that reaches `HalfAway` -/

section states

variable {δ : ℝ}

/-- The right leader where it halts, on the ray of follower `4`, strictly inside. -/
abbrev halted : ℝ × ℝ := SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)
/-- **The places of `HalfAway`**, and the targets: only follower `6` has a target that is not its place. -/
abbrev met : Fin 8 → ℝ × ℝ := st BL halted 0 0 0 0 (-(3 / 2)) (-(3 / 2))
@[inherit_doc met] abbrev met' : Fin 8 → ℝ × ℝ := st BL halted 0 0 0 0 (-(3 / 2)) (-(5 / 2))

theorem met_ends : Ends BL halted := ⟨ends_B.1, halt_end⟩
theorem met_cells : Cells met (Equiv.refl _) := cells_st met_ends

/-- The places are those of a service on `0` for the true colours. -/
theorem met_post : Post (Equiv.refl _) hue hue 0 met := by
  obtain ⟨-, q0, q1⟩ := halt_nums
  exact post_mk met_cells ⟨3, 5, by decide, by decide, by decide⟩ (served_flat sideL rfl rfl rfl rfl) (served_far sideR (by decide) (by decide) (by decide) q0.le q1 halt_eq rfl rfl (.inl rfl))

/-- The left leader has a good view there. -/
theorem met_snd : Snd hue met 0 :=
  ⟨hue 0, mem_palette hue 0, met_post.sound five8 odd8 (fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, rfl, fun _ => by by_cases h : j = 0 <;> simp [h]⟩)
    fun j => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), fun _ => by by_cases h : j = 0 <;> simp [h]⟩⟩

/-- **The run up to there**: the first four events of the run of `SevenLastHomeOutStuck.arrives`.  Follower `6` obeys the wrong signal and stops on its own row, its target pending; the right leader breaks and halts on the ray of `4`. -/
theorem halts (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Arrives δ met met' := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨⟨h0, h1⟩, -⟩ := halt_nums
  have eW : Ends BL wrong := ⟨ends_B.1, endR in_c.1⟩
  have a1 : Arrives δ SevenLastHomeOutStuck.origin (st BL wrong 0 0 0 0 (-(3 / 2)) (-(5 / 2))) :=
    (Arrives.zero δ).look 6 st_foll.2.2.2 st_foll.2.2.2 goes_6 (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_st eW) .one
  have a2 : Arrives δ (st BL wrong 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st BL wrong 0 0 0 0 (-(3 / 2)) (-(5 / 2))) :=
    a1.move 6 st_foll.2.2.2 st_foll.2.2.2 (wf _) (upd (0, 0) _).2.2.2.2 (cells_st eW) (.inn ⟨by linarith, c1⟩ (by linarith) (.inr rfl))
  have a3 : Arrives δ (st BL wrong 0 0 0 0 (-(3 / 2)) (-(3 / 2))) met' :=
    a2.look 7 st_ends.2 st_ends.2 goes_out (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st met_ends)
      (.inn ⟨by linarith, c1⟩ (by linarith) (.inr rfl))
  exact a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st met_ends) (.inn ⟨h0, by linarith⟩ (by linarith) (.inr rfl))

/-- **What the run has at `σ`**: it is admitted, from idle robots in a frame, `RestRooted` at `0`; the start is not over up to `σ`; the left leader looks at `σ` at the places `met` with the targets `met'`.  Here `l` is the right leader and `l'` the left one. -/
structure AwayMet (r : Run five8 twice δ SevenLastHomeOutStuck.origin origin_cells) (σ : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (team five8 hue twice SevenLastHomeOutStuck.origin origin_cells).1 r
  duo : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0
  frame : IsFrame 8 1 0 (Finset.univ.image (points SevenLastHomeOutStuck.origin))
  idle : plc r 1 0 0 = SevenLastHomeOutStuck.origin ∧ tgt r 1 0 0 = SevenLastHomeOutStuck.origin
  root : RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0
  opn : ∀ s ≤ σ, ¬ Over r 1 0 s
  places : plc r 1 0 σ = met
  targets : tgt r 1 0 σ = met'
  looks : r.Looks σ 0

theorem awayMet_ex (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ SevenLastHomeOutStuck.origin origin_cells) (σ : ℕ), AwayMet r σ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₁, N₁, g₁, ok, m⟩ := halts hδ hδ'
  obtain ⟨d, hd, hcd, -⟩ := dest_ex met_cells 0
  obtain ⟨r₀, N, g, X, -, t, t1, htN, hl, vt, -, hall⟩ := look_ext (O := fun _ => True) (i := 0) (d := d) odd8 two_hues g₁ m (st_ends.1.trans st_ends.1.symm) hd hcd zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) rfl (fun j => by
      by_cases h : j = 0
      · subst h; rw [Function.update_self]; exact hcd
      · rw [Function.update_of_ne h]; exact cells_st met_ends j) trivial trivial
  have hO : ∀ s ≤ t, Phase (vis (r₀.state s)) := fun s hs => by
    rcases le_total s N₁ with h | h
    · rw [X.old s h]; exact ok s h
    · rw [hall s h hs, ← m.vis five8]; exact ok N₁ le_rfl
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 two_hues hδ hr
  have hF := (framed_points five8 origin_cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 0 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have xt : plc r 1 0 t = met := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = met' := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads met_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or met_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => phase_open (by rw [V s (by omega)]; exact hO s h)
  have e0 : plc r 1 0 0 = SevenLastHomeOutStuck.origin := e0
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = SevenLastHomeOutStuck.origin := O.idle.trans e0
  have W : offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 ∧ offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show SevenLastHomeOutStuck.origin 7 = _ from st_ends.2, offs_pt sideR]; linarith, by rw [show SevenLastHomeOutStuck.origin 0 = _ from st_ends.1, show BL.1 = -(7 / 2) from rfl, offs_l]; norm_num⟩
  exact ⟨r, t, hr, D, hF, ⟨e0, f0⟩, SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W, no, xt, yt, L⟩

variable {r : Run five8 twice δ SevenLastHomeOutStuck.origin origin_cells} {σ : ℕ}

theorem AwayMet.foll (h : AwayMet r σ) {j : Fin 8} : Fo r 1 0 j ↔ j ≠ 0 ∧ j ≠ 7 := by
  show Inner 8 (plc r 1 0 0 j).1 ↔ _
  rw [h.idle.1]; exact (fol_iff five8 origin_cells).symm.trans fol8

/-- The left half holds `0` with two colours. -/
theorem AwayMet.split (h : AwayMet r σ) : Split r 1 0 (-(7 / 2)) 0 σ := by
  have a : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 3 → At r 1 0 0 σ j := fun j hj => by
    unfold At; rw [h.places, h.targets]
    rcases hj with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have o : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 3 → Own (-(7 / 2)) (plc r 1 0 0 j).1 := fun j hj => by
    rw [h.idle.1]; unfold Own
    rcases hj with rfl | rfl | rfl
    · show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
    · show (0 : ℝ) ≤ -(3 / 2) * -(7 / 2); norm_num
    · show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num
  exact ⟨(1 : Fin 8), (2 : Fin 8), (3 : Fin 8),
    ⟨⟨h.foll.2 (by decide), h.foll.2 (by decide), h.foll.2 (by decide)⟩, ⟨o 1 (by decide), o 2 (by decide), o 3 (by decide)⟩, by decide,
      .inl ⟨show hue 3 ≠ hue 1 by decide, show hue 3 ≠ hue 2 by decide⟩⟩,
    ⟨a 1 (by decide), (a 2 (by decide)).by, (a 3 (by decide)).by, fun _ => a 2 (by decide)⟩, show hue 3 ≠ hue 1 by decide⟩

/-- The right leader is strictly inside. -/
theorem AwayMet.inside (h : AwayMet r σ) : offs (7 / 2) (plc r 1 0 σ 7).1 < 0 := by
  rw [h.places, show met 7 = _ from st_ends.2, offs_pt sideR]
  linarith [halt_nums.1.1]

/-- **`HalfAway` holds at `σ`.** -/
theorem AwayMet.away (h : AwayMet r σ) : HalfAway r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ := by
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 σ := ⟨h.duo, h.frame, h.opn⟩
  refine (service_away O le_rfl h.looks ⟨by rw [h.places]; rfl, by rw [h.targets]; rfl⟩ h.split (by rw [h.places]; exact met_snd)).resolve_left fun k => ?_
  have := h.inside
  rw [k.1, offs_base O.duo.b0] at this
  exact lt_irrefl _ this

/-- The only old target is that of follower `6`: both leaders and the five other followers rest. -/
theorem AwayMet.only (h : AwayMet r σ) (j : Fin 8) : tgt r 1 0 σ j ≠ plc r 1 0 σ j ↔ j = 6 := by
  rw [h.places, h.targets]
  constructor
  · intro hne
    by_contra hj
    have key : ∀ j : Fin 8, j ≠ 6 → j = 0 ∨ j = 7 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    rcases key j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne (st_ends.1.trans st_ends.1.symm)
    · exact hne (st_ends.2.trans st_ends.2.symm)
    · exact hne (st_foll.1.1.trans st_foll.1.1.symm)
    · exact hne (st_foll.1.2.1.trans st_foll.1.2.1.symm)
    · exact hne (st_foll.1.2.2.trans st_foll.1.2.2.symm)
    · exact hne (st_foll.2.1.trans st_foll.2.1.symm)
    · exact hne (st_foll.2.2.1.trans st_foll.2.2.1.symm)
  · rintro rfl e
    have e : (-(5 / 2) : ℝ) = -(3 / 2) := congrArg Prod.snd e
    norm_num at e

/-- **`HalfAway` is reached from rest**: eight robots, two colours, every least move `0 < δ ≤ 1/50`.  There are an admitted run from idle robots in a frame, `RestRooted` at time `0`, and a time `σ` with: the start is not over up to `σ`; at `σ` both `HalfAway` and
`HalfWrong` hold; `l` is strictly inside; both leaders rest; and exactly one robot has an old target, follower `6` of the half of `l`, which is on its own row `3/2` under `H = 0` and has its target `1` below this row. -/
theorem away_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ SevenLastHomeOutStuck.origin origin_cells) (σ : ℕ),
    (EAdmitted (axesAt δ) (team five8 hue twice SevenLastHomeOutStuck.origin origin_cells).1 r ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ IsFrame 8 1 0 (Finset.univ.image (points SevenLastHomeOutStuck.origin)) ∧
      (plc r 1 0 0 = SevenLastHomeOutStuck.origin ∧ tgt r 1 0 0 = SevenLastHomeOutStuck.origin) ∧ RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0) ∧
    (∀ s ≤ σ, ¬ Over r 1 0 s) ∧ (HalfAway r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ ∧ HalfWrong r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ) ∧
    offs (7 / 2) (plc r 1 0 σ 7).1 < 0 ∧ (∀ j : Fin 8, tgt r 1 0 σ j ≠ plc r 1 0 σ j ↔ j = 6) ∧
    Fo r 1 0 6 ∧ plc r 1 0 σ 6 = (5 / 2, rowOf hue 0 6) ∧ tgt r 1 0 σ 6 = (5 / 2, rowOf hue 0 6 - 1) := by
  obtain ⟨r, σ, h⟩ := awayMet_ex hδ hδ'
  refine ⟨r, σ, ⟨h.adm, h.duo, h.frame, h.idle, h.root⟩, h.opn, ⟨h.away, wrong_of ⟨h.duo, h.frame, h.opn⟩ le_rfl h.away⟩, h.inside, h.only, h.foll.2 (by decide), ?_, ?_⟩
  · rw [h.places, (SevenLastManyRoot.rowOf₀ sideR).1]; rfl
  · rw [h.targets, (SevenLastManyRoot.rowOf₀ sideR).1]; exact Prod.ext rfl (by show (-(5 / 2) : ℝ) = _; norm_num)

/-- "`HalfAway` cannot occur", for all admitted runs from idle robots in a frame that are not over yet.  REFUTED: `not_neverAway`. -/
def NeverAway : Prop :=
  ∀ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (σ : ℕ),
    Duo r α c e b b' l l' → IsFrame w.1.n α c (Finset.univ.image w.1.start) → RestRooted r α c b b' l l' 0 → tgt r α c 0 = plc r α c 0 → (∀ s ≤ σ, ¬ Over r α c s) →
      ¬ HalfAway r α c b b' l l' H σ

/-- **`HalfAway` cannot be excluded.** -/
theorem not_neverAway : ¬ NeverAway := fun hall => by
  obtain ⟨r, σ, ⟨-, D, hF, ⟨h1, h2⟩, K⟩, no, ⟨h, -⟩, -⟩ := away_reached (δ := 1 / 50) (by norm_num) le_rfl
  exact hall _ _ r 1 0 _ _ _ _ _ 0 σ D hF K (h2.trans h1.symm) no h

end states

end SevenLastHomeOutHalfAway

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
