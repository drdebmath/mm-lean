module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFoll
public import MobilityMatters.Survey.Separation.Async.SevenLastStepLeft

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Meets`, old targets of followers beside one that rests on `H`

Hub task 7862, after 7853 (`SevenLastHomeOutFoll.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `Meets`: item (1) of the task is closed, items (2) and (3) are closed in part, and the rest is a smaller residual, `MeetsLeft`.

A **homecoming** (`HomeX`) on `H` is a state with all followers on `H` and each leader on its *home line*, from its *end* `(b, H)` on the base column to `2/5` outside with the slope `1/4`, not both at their ends.  A leader is *outside* if it is off its
base column on the side away from the followers, *inside* if it is off on the other side.  An *old target* is one from a look before the present state.  In `Meets`, at a time `τ`, no leader is outside, one leader rests exactly at its end, a follower rests
on `H`, and another one is off `H` or has its old target off `H`.  *Beneath* the home line is: not inside and not above the line; *Below* is: `Beneath`, and strictly under the line or more than `2/5` outside.

## Results

1. **`lone_rest`**, item (1) in full: both leaders rest at their ends and the only old target is `Lone`.  Then the start is over in time, whether the follower has left `H` or not.
2. **`low_ends`**: a leader is `Beneath` its home line and its target is `Below`, and its own half holds `H` with two colours (`Split`: three followers of this half hold `H`, one of them with a colour of its own).  Then the start is over in time, whatever the
   other leader does, also inside or in a service, and whatever old targets the other followers have.  This is a part of item (3): the leader that goes down on its base column.
3. **`drop_split`**, a corollary: `Drop` (all followers rest on `H`, `l` is at `(b, H)` with its target straight below) is over in time if the half of `l` has two colours, for every even `n ≥ 8`.  So in `Falsely` the followers of this half have one colour.
4. **`pair_ends`**, a part of items (2) and (3): all followers have one colour, no leader is inside with its place or target, a follower that is next to no base rests on `H` with another one within `1/4` (`Pair`), and some target of a follower is off `H`.
   Then the start is over in time, whatever the heights of the leaders are.
5. **`firm_serves`** and **`astray_ends`**, a part of item (2): both leaders are `Beneath`, with their targets (for example at rest at their ends), and the followers at rest on `H` are `Firm`: one half is `Split`; or both halves hold `H`, with different colours;
   or whichever follower is left out, two others of different colours rest on `H`.  Then the start is over in time, or **`ServedOld`**: a service on `H` or a homecoming begins while every follower is on `H` or on its own row under `H`.  So one follower whose
   old way meets neither `H` nor this row (`Astray`) ends the start.
6. **`half_serves`** and **`astray_half`**, a part of item (3): `l'` rests at its end and its half is `Split`; nothing is asked of `l`.  Then the start is over in time, or **`HalfServed`**: at its next look `l'` reads a service on `H` or a homecoming.  So a
   follower of this half that is `Astray` ends the start.
7. **The residual** (`meets_left`, `over_or_outMeets`, and `over_or_homeMeets` for case B with both leaders home): `MeetsLeft` is `Meets` without the parts closed in 1, 2 and 4, and with `HalfServed` or `ServedOld` where 5 and 6 apply.  `OutMeets` is
   contained in `OutFoll` (`OutMeets.outFoll`).

## Why

* **Two followers of different colours within `1/4` of one height** (`Mark`) exclude every view of a final phase, whoever looks: the rows of two colours differ by an integer, and in a final view everybody is within `1/4` of its row.  So no follower reads a
  height (`Mark.no_views`), and a good view of a leader is one of a service.  Its level is the height of each leader on its base column, and it is not under a follower; so it is `H`, and these leaders are exactly at their ends (`Mark.level`).
* **A leader `Below` its home line** is at no end; so it has no good view and there is no homecoming, its bad looks keep it `Below`, and it is never inside.  So its half keeps `H` (`SevenLastHomeOutCalled.Holds.next`), and
  `SevenLastHomeAlone.blind_over` ends the start.
* **Both leaders `Beneath`**: as long as nobody has a good view and there is no homecoming, both stay `Beneath`, no follower is called, and every follower keeps its old way (`keeps_serves`).  This goes on until `ServedOld`, or for ever, and then
  `blind_over` ends the start.
* **One colour**: `SevenLastStepLeft.Lasts.ends`, which was made for a last step of a leader, needs no more than `Pair` and an old target off `H`.
* **`Lone`**: `SevenLastHeld.begins_of_onRow` asks for leaders on their home lines, not for a homecoming, and lets the follower be up to `1/4` off `H`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Low* is `hB : Low`
(at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Eight* is `n8 : 8 ≤ n`.  *One colour* is `h1 : ¬ Hues`.  *Mark* is `M : Mark` at `t`.  *Anchor* is `hg`, `gH` (a follower on `H`).  *Under both* is `p`, `z`,
`p'`, `z'` (places and targets of both leaders are `Beneath`).  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeMeets`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeMeets` for one of the two leaders; `meetsEpochs` |
| **`over_or_outMeets`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutMeets`; `meetsEpochs` |
| `outMeets_of`; `follMeets_of` | Open (no `ht`), Eight, Low, `h : OutFoll`, or `h : FollLeft`, up to `T₁`, `hE` from `T₁` on | PROVED: `OutMeets`; `FollMeets`; `meetEpochs` |
| `OutMeets.outFoll`; `FollMeets.follLeft` | `h : OutMeets`; `h : FollMeets` | PROVED: `OutFoll`; `FollLeft` |
| **`meets_left`** | Open (no `ht`), Eight, Low, `hH : HomeX` at `s`, `h : Meets`, `hE` from `τ` on | PROVED: `MeetsLeft`; `meetEpochs` |
| `end_left` | Open (no `ht`), Eight, Low, `pl` (all followers on `H` at `s`), `way` (each is `OnWay`), `old` (a follower with an old target off `H`, not at rest on `H` at `τ`), `h : AtEnd` for `l'`, `h' : Other` for `l`, `hE` | PROVED: `EndLeft`; `meetEpochs` |
| **`lone_rest`** (item 1) | Open (no `ht`), Eight, Low, `h`, `h'` (both leaders `AtEnd`), `L : Lone`, `hg` (the target of `g` is off `H`), `pl` (the other followers are on `H`), `gp` (`g` is within `1/4` of `H`), `hE` | PROVED: contradiction; `loneEpochs` |
| **`low_ends`** | Open (no `ht`), Low, `S : Split` for the half of `l'`, `hp : Beneath`, `hz : Below` (place and target of `l'`), `hE` | PROVED: contradiction; `goneEpochs` |
| **`drop_split`** | Open (no `ht`), Eight, Low, `h2 : TwoIn` for the half of `l`, `hD : Drop`, `hE` | PROVED: contradiction; `goneEpochs` |
| **`half_serves`** | Open (no `ht`), Low, `S : Split` for the half of `l'`, `h : AtEnd` for `l'`, `hE` | PROVED: `HalfServed` at some `σ`; `1 + goneEpochs` |
| **`astray_half`** | as `half_serves`, `hf`, `ho` (a follower of the half of `l'`), `A : Astray` | PROVED: contradiction; `1 + goneEpochs` |
| **`firm_serves`** | Open (no `ht`), Low, `F : Firm`, Under both, `hE` | PROVED: `ServedOld` at some `σ`; `goneEpochs` |
| **`astray_ends`** | as `firm_serves`, `hf` (a follower), `A : Astray` | PROVED: contradiction; `goneEpochs` |
| `keeps_serves` | Open (no `ht`), Low, Under both, `K`, `K0`, `next` (a condition on one state, true at `s`, kept while no leader is inside), `hg`, `rest` (with it `g` rests on `H`), `mark` (there is a `Mark`), `who` (each follower is within `1/4` of `H`, or sees a `Mark`), `hE` | PROVED: `ServedOld` at some `σ`; `goneEpochs` |
| **`pair_ends`** | Open (no `ht`), Eight, Low, One colour, `P : Pair`, `hf`, `hne` (a follower with its target off `H`), `p`, `p'` (no leader is inside, place and target), `hE` | PROVED: contradiction; `1 + darkEpochs` |
| `pair_of` | Duo, One colour, `h : HalfHolds` | PROVED: `Pair`, one state |
| `split_of` | Duo, Eight, `h2 : TwoIn`, `h` (all followers of the half rest on `H`) | PROVED: `Split`, one state |
| `Astray.off` | `h : Astray` at `s`, `hw` (the clause `way` at `σ`), `hr` (the clause `rows` at `σ`) | PROVED: contradiction |
| `beneath_next` | Open, `hp`, `hz` (place and target of `l'` are `Beneath`), `hH` (no homecoming), `hS` (no good look), Anchor | PROVED, one event |
| `look_end` | Open, `hl` (`l'` looks), `hH`, `hS` (no homecoming, no good view), Anchor, `hp` (`l'` is at its end) | PROVED, one look |
| `look_free` | Open, `z`, `z'` (no leader is inside), `hi`, `hl` (a follower looks) | PROVED, one look |
| `way_next`; `way_zero` | Duo, `h : OnWay`, `hs` (the follower stays if it looks); none | PROVED, one event; one state |
| `Mark.level` | Mark, Duo, `hp`, `hS` (a leader has a good view), Anchor, `P : Beneath` (the place of `l'`) | PROVED, one view |
| `Mark.no_views` | Mark, Duo, `hx`, `hy` (the follower that looks is not one of the two) | PROVED, one view |
| `Below.blind`; `Below.no_home` | `h : Below` (the place of `l'`), Duo, Anchor; `Below.blind` also Mark and `hp` (a leader) | PROVED, one view |
| `mark_of` | `C : Trio`, `h : Holds`, `ne` (a colour of its own) | PROVED: `Mark`, one state |
| `Below.of_past`, `Below.beneath`, `Below.lt`, `Below.mix`, `beneath_le`, `beneath_end` | as stated | PROVED: numbers |
| `Below`, `Mark`, `Split`, `TwoIn`, `HalfServed`, `ServedOld`, `Firm`, `Astray`, `Pair`, `EndLeft`, `MeetsLeft`, `FollMeets`, `OutMeets`, `HomeMeets`, `meetEpochs`, `meetsEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `lone_rest` has the proof of `SevenLastHomeOutBack.lone_ends` under a weaker hypothesis on the places,
`way_next` is a step inside the proof of `SevenLastHomeOutFoll.onWay`, and `Below.mix` has the proof of `SevenLastHomeOutBack.past_mix`; those accepted files are not changed.

**Not covered here.**

* **`HalfServed` and `ServedOld`**: a service on `H` or a homecoming begins while old targets of followers may be pending; every follower (in `HalfServed`: of the half of `l'`) is on `H` or on its own row under `H`.  Nothing is proved from there on.
* **`Meets` with too few followers at rest on `H`**, both leaders at rest at their ends or not:
  * two colours or more among the followers, and neither `Split` for the half of `l'` nor `Firm` holds.  This includes halves that hold `H` with one colour each, the same one, and the case that only one or two followers rest on `H`;
  * one colour, and there is no `Pair`: only one follower is by `H`, or those that rest on `H` are each next to a base.
* **`Meets` with the other leader `l` inside, with its place or its target, or above `H` on its base column, or with a target above `H`**: if the half of `l'` is `Split`, only `HalfServed` is reached; if it is not, nothing is proved, but for one colour with a
  `Pair` and `l` not inside (`pair_ends`).
* **`Meets` with `l` going down on its base column** or outside, if its half is not `Split`, neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`.  (A target `Past` the line beside three followers of this half that hold `H` is closed
  in `SevenLastHomeOutFoll.lean`.)
* **`Back`** with no follower at rest on `H`, case (c) of `OldFoll`; **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; each is its own task.
* **`OldLead`** is taken over from `SevenLastHomeOutCalled.lean` as it is.  **`Falsely`** stays open if all followers of the half of `l` have one colour.
* Whether `MeetsLeft` occurs at a first last step: neither a run with it is given, nor a proof that there is none.  What the last signal before `s` says about the old targets is not used.  `OutMeets` is contained in `OutFoll`; that it is strictly smaller is
  not proved.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeMeets` is stated for one only.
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

namespace SevenLastHomeOutMeets

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Drop one_hue third_one)
open SevenLastHomeOutBack (Past Falsely goneEpochs loneEpochs look_out)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll

section numbers

variable {b H β : ℝ} {p z : ℝ × ℝ}

/-- **Not inside, and below the home line** of the base `b` for the height `H`, also on the base column; or more than `2/5` outside and not above the end of this line. -/
def Below (b H : ℝ) (z : ℝ × ℝ) : Prop := 0 ≤ offs b z.1 ∧ (z.2 < H + min (2 / 5) (offs b z.1) / 4 ∨ (2 / 5 < offs b z.1 ∧ z.2 ≤ H + 1 / 10))

theorem Below.of_past (h : Past b H z) : Below b H z := ⟨h.1.le, h.2⟩

theorem Below.beneath (h : Below b H z) : Beneath b H z := by
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := h
  · exact ⟨h1, h2.le⟩
  · exact ⟨h1, by rw [min_eq_left h2.le]; linarith⟩

/-- On the base column `Below` means strictly below `H`. -/
theorem Below.lt (h : Below b H z) (h0 : offs b z.1 = 0) : z.2 < H := by
  rcases h.2 with h2 | ⟨h2, -⟩
  · rw [h0, min_eq_right (by norm_num)] at h2; linarith
  · rw [h0] at h2; norm_num at h2

theorem beneath_le (h : Beneath b H z) (h0 : offs b z.1 = 0) : z.2 ≤ H := by
  have h2 := h.2
  rw [h0, min_eq_right (by norm_num)] at h2; linarith

/-- The region of `Below` is convex. -/
theorem Below.mix (hb : b ≠ 0) (hp : Below b H p) (hq : Below b H z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Below b H (partWay p z β) := by
  have pp := hp.beneath
  have qq := hq.beneath
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  have c1 := sub_nonneg.2 b1
  have k1 : min (2 / 5) (offs b p.1) + β * (min (2 / 5) (offs b z.1) - min (2 / 5) (offs b p.1)) ≤ min (2 / 5) (offs b (partWay p z β).1) := by
    refine le_min ?_ ?_
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 (min_le_left (2 / 5) (offs b z.1))), mul_nonneg c1 (sub_nonneg.2 (min_le_left (2 / 5) (offs b p.1)))]
    · rw [e1]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 (min_le_right (2 / 5) (offs b z.1))), mul_nonneg c1 (sub_nonneg.2 (min_le_right (2 / 5) (offs b p.1)))]
  refine ⟨(pp.mix hb qq b0 b1).1, ?_⟩
  rcases b0.eq_or_lt with rfl | b0'
  · rw [SevenRowGroups.part_zero]; exact hp.2
  rcases b1.eq_or_lt with rfl | b1'
  · have : partWay p z 1 = z := by unfold partWay; exact Prod.ext (by simp) (by simp)
    rw [this]; exact hq.2
  have d1 := sub_pos.2 b1'
  rcases hp.2 with h2 | ⟨h2, h3⟩ <;> rcases hq.2 with h4 | ⟨h4, h5⟩
  · left; rw [e2]; nlinarith [mul_pos b0' (sub_pos.2 h4), mul_pos d1 (sub_pos.2 h2)]
  · left; rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 qq.2), mul_pos d1 (sub_pos.2 h2)]
  · left; rw [e2]; nlinarith [mul_pos b0' (sub_pos.2 h4), mul_nonneg c1 (sub_nonneg.2 pp.2)]
  · right
    refine ⟨?_, ?_⟩
    · rw [e1]; nlinarith [mul_pos b0' (sub_pos.2 h4), mul_pos d1 (sub_pos.2 h2)]
    · rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h5), mul_nonneg c1 (sub_nonneg.2 h3)]

theorem beneath_end (b H : ℝ) (hb : b ≠ 0) : Beneath b H (b, H) := by
  have h : offs b (b, H).1 = 0 := offs_base hb
  exact ⟨h.ge, by rw [h, min_eq_right (by norm_num)]; show H ≤ _; linarith⟩

end numbers

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j x y p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X β : ℝ}

/-! ## 1. What two followers of different colours by `H` exclude -/

/-- **Two followers of different colours within `1/4` of one height.** -/
def Mark (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (x y : Fin w.1.n) : Prop :=
  Fo r α c x ∧ Fo r α c y ∧ w.1.col x ≠ w.1.col y ∧ |(plc r α c t x).2 - (plc r α c t y).2| ≤ 1 / 4

/-- A follower that sees them reads no height. -/
theorem Mark.no_views {a : Fin w.1.m} (M : Mark r α c t x y) (D : Duo r α c e b b' l l') (hx : x ≠ i) (hy : y ≠ i) : ¬ Views w.1.col (plc r α c t) i a X := fun V =>
  M.2.2.1 (one_hue (V.others x hx (D.inner t M.1).foll).1 (V.others y hy (D.inner t M.2.1).foll).1 M.2.2.2)

/-- **A good view of a leader beside them** is a view of a service on `H`, if a follower is on `H` and `l'` is `Beneath` its home line: `l'` is exactly at its end, and each follower of its half is on `H` or on its own row under `H`. -/
theorem Mark.level (M : Mark r α c t x y) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) (hg : Fo r α c g) (gH : (plc r α c t g).2 = H)
    (P : Beneath b' H (plc r α c t l')) :
    plc r α c t l' = (b', H) ∧ ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → (plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have o := le_antisymm z' P.1
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (o.trans (offs_base D.b0').symm)
  obtain ⟨a, ha, -, Z, hI | hF⟩ := hS
  swap
  · exfalso
    have near : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 := fun {j} hj => by
      have h1 := SevenSeenInside.final_near hF (D.inner t hj) fun h' => D.inner t hj β hp.1 (h' ▸ hp.2)
      rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Z = gap w.1.col (plc r α c t) Z j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1
    exact M.2.2.1 (one_hue (near M.1) (near M.2.1) M.2.2.2)
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have hrow : rowOf w.1.col Z g ≤ Z := by unfold rowOf row; linarith
  have le : H ≤ Z := by rcases (Sv.foll g (D.inner t hg).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
  obtain rfl : Z = H := le_antisymm (top ▸ beneath_le P o) le
  refine ⟨Prod.ext home' top, fun f hf ho => ?_⟩
  refine (SevenLastMono.service_good tm hp hI (D.inner t hf).foll fun β₁ q₁ h1 h2 => ?_).imp id fun h => by unfold gap at h; linarith
  rcases D.third h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine absurd (own_unique h1.1 (D.lead' t).1 (tm.onCol (D.inner t hf).foll) h2 (by rw [D.column t hf]; exact ho)) D.ne
  · exact home'

/-- `Below` its home line, with a follower on `H`, it is no homecoming. -/
theorem Below.no_home (D : Duo r α c e b b' l l') (h : Below b' H (plc r α c t l')) (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  have h1 := hH.1 g (D.inner t hg)
  obtain ⟨⟨h2, h3⟩, h4⟩ := hH.2.1 b' l' (D.lead' t)
  obtain rfl : H = H' := gH.symm.trans h1
  rcases h.2 with h5 | ⟨h5, -⟩
  · rw [min_eq_right h3] at h5; linarith
  · linarith

/-- **A leader `Below` its home line has no good view** beside them. -/
theorem Below.blind (h : Below b' H (plc r α c t l')) (D : Duo r α c e b b' l l') (M : Mark r α c t x y) (hp : Leads (plc r α c t) β p) (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) :
    ¬ Snd w.1.col (plc r α c t) p := fun hS => by
  have h1 := (M.level D hp hS hg gH h.beneath).1
  have h2 := h.lt (by rw [h1]; exact offs_base D.b0')
  rw [h1] at h2
  exact lt_irrefl _ h2

/-- A look of a follower while no leader is inside: it stays, or it has read a height. -/
theorem look_free (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (z : 0 ≤ offs b (plc r α c t l).1) (z' : 0 ≤ offs b' (plc r α c t l').1) (hi : Fo r α c i) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ ∃ a X, Views w.1.col (plc r α c t) i a X := by
  rcases SevenLastCaseOne.half_own O.duo (plc r α c 0 i).1 with h | h
  · exact (look_half O.symm ht z hi h hl).imp id fun ⟨a, X, V, _⟩ => ⟨a, X, V⟩
  · exact (look_half O ht z' hi h hl).imp id fun ⟨a, X, V, _⟩ => ⟨a, X, V⟩

/-- One event on the old way of a follower, if it stays when it looks. -/
theorem way_next (D : Duo r α c e b b' l l') (h : OnWay r α c s t f) (hs : r.Looks t f → tgt r α c (t + 1) f = plc r α c t f) : OnWay r α c s (t + 1) f := by
  obtain ⟨⟨β, b0, b1, h1⟩, h2⟩ := h
  rcases D.one t f with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e3 : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
    rcases h2 with h2 | h2
    · exact ⟨⟨β + γ * (1 - β), by nlinarith [mul_nonneg c0 (sub_nonneg.2 b1)], by nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 b1)], by rw [e3, h2, h1]; ring⟩,
        .inl (by rw [e2, h2])⟩
    · have e4 : (plc r α c (t + 1) f).2 = (plc r α c t f).2 := by rw [e3, h2]; ring
      exact ⟨⟨β, b0, b1, e4.trans h1⟩, .inr (by rw [e2, h2, e4])⟩
  · exact ⟨⟨β, b0, b1, by rw [e1]; exact h1⟩, .inr (by rw [hs hl, e1])⟩

theorem way_zero (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s : ℕ) (f : Fin w.1.n) : OnWay r α c s s f := ⟨⟨0, le_rfl, zero_le_one, by ring⟩, .inl rfl⟩

/-! ## 2. A leader below its home line, beside a half with two colours -/

/-- **The half of the base `b'` holds `H` with two colours**: three of its followers hold `H`, and one of them has a colour of its own. -/
def Split (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (t : ℕ) : Prop := ∃ g k q, Trio r α c b' g k q ∧ Holds r α c H g k q t ∧ w.1.col q ≠ w.1.col g

theorem mark_of (C : Trio r α c b' g k q) (h : Holds r α c H g k q t) (ne : w.1.col q ≠ w.1.col g) : Mark r α c t q g :=
  ⟨C.foll.2.2, C.foll.1, ne, by rw [h.1.1]; exact h.2.2.1.1⟩

/-- **A leader with its target below its home line ends the start**, beside a half of its own that holds `H` with two colours.  Nothing is asked of the other leader, which may be inside or in a service, nor of the other followers. -/
theorem low_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Split r α c b' H s) (hp : Beneath b' H (plc r α c s l')) (hz : Below b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨g, k, q, C, F, ne⟩ := S
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → (Beneath b' H (plc r α c τ l') ∧ Below b' H (tgt r α c τ l')) ∧ Holds r α c H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨hp, hz⟩, F⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      refine ⟨?_, i3.next C O (by omega) i1.1⟩
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · rw [e1, e2]; exact ⟨i1.mix D.b0' i2.beneath b0 b1, i2⟩
      · rw [e0] at i2
        rw [e1]
        refine ⟨i1, ?_⟩
        rcases look_out O (by omega) hl (i2.no_home D C.foll.1 i3.1.1) (i2.blind D (mark_of C i3 ne) (D.lead' τ) C.foll.1 i3.1.1) C.foll.1 i3.1.1 i1.1 i1.2 with k | ⟨k1, k2, k3⟩
        · exact .of_past k
        · rcases i1.1.eq_or_lt with z | z
          · have := i2.lt z.symm
            refine ⟨by rw [k1]; exact i1.1, .inl ?_⟩
            rw [k1, ← z, min_eq_right (by norm_num)]; linarith
          · rw [k3 z]; exact i2
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T → Below b' H (plc r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact hz
    | succ τ hτ ih =>
      intro h
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact (ih (by omega)).mix D.b0' (run τ (by omega) (by omega)).1.2 b0 b1
      · rw [e1]; exact ih (by omega)
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) O hB hN hJ C.foll.1 (fun τ a1 a2 => (low τ a1 a2).no_home D C.foll.1 (run τ (by omega) a2).2.1.1)
    (fun τ a1 a2 _ => (low τ a1 a2).blind D (mark_of C (run τ (by omega) a2).2 ne) (D.lead' τ) C.foll.1 (run τ (by omega) a2).2.1.1) (fun τ a1 a2 => (run τ (by omega) a2).2.1)
    (epochs_earlier (by omega) hE)

/-- Two followers of the half of `b'` have different colours. -/
def TwoIn (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) : Prop :=
  ∃ f f', (Fo r α c f ∧ Own b' (plc r α c 0 f).1) ∧ (Fo r α c f' ∧ Own b' (plc r α c 0 f').1) ∧ w.1.col f ≠ w.1.col f'

/-- If all followers of a half with two colours rest on `H`, it holds `H` with two colours; for `n ≥ 8`. -/
theorem split_of (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h2 : TwoIn r α c b') (h : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → At r α c H t f) : Split r α c b' H t := by
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have hg := h g C.foll.1 C.own.1
  have hk := h k C.foll.2.1 C.own.2.1
  rcases C.kind with ⟨c1, -⟩ | ⟨⟨c1, c2⟩, -⟩
  · exact ⟨g, k, q, C, ⟨hg, hk.by, (h q C.foll.2.2 C.own.2.2).by, fun _ => hk⟩, c1⟩
  obtain ⟨m, hm, om, ne⟩ : ∃ m, Fo r α c m ∧ Own b' (plc r α c 0 m).1 ∧ w.1.col m ≠ w.1.col g := by
    obtain ⟨f, f', ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h2
    by_cases hf : w.1.col f = w.1.col g
    · exact ⟨f', h3, h4, fun h => h5 (hf.trans h.symm)⟩
    · exact ⟨f, h1, h2, hf⟩
  have nk : w.1.col m ≠ w.1.col k := c1 ▸ ne
  exact ⟨g, k, m, ⟨⟨C.foll.1, C.foll.2.1, hm⟩, ⟨C.own.1, C.own.2.1, om⟩, ⟨C.ne.1, fun h => ne (h ▸ rfl), fun h => nk (h ▸ rfl)⟩, .inl ⟨ne, nk⟩⟩, ⟨hg, hk.by, (h m hm om).by, fun _ => hk⟩, ne⟩

/-- **`Drop` with two colours in the half of `l`** is over in time, for every even `n ≥ 8`: all followers rest on `H`, `l` is at `(b, H)` and its target is straight below. -/
theorem drop_split (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h2 : TwoIn r α c b) (hD : Drop r α c b l H s) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨hH, rest, hp, hb, hz⟩ := hD
  have o : offs b (tgt r α c s l).1 = 0 := by rw [hb]; exact offs_base D.b0
  refine low_ends O.symm hB.symm hN hJ (split_of D.symm n8 h2 fun f hf _ => ⟨hH.1 f (D.inner s hf), rest f (D.inner s hf)⟩) (by rw [hp]; exact beneath_end b H D.b0) ⟨o.ge, .inl ?_⟩ hE
  rw [o, min_eq_right (by norm_num)]; linarith

/-! ## 3. The first look of a leader that rests at its end -/

/-- **A bad look from the end of the home line**, with a follower on `H`: the new target is `Below` the line. -/
theorem look_end (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') (hg : Fo r α c g)
    (gH : (plc r α c t g).2 = H) (hp : plc r α c t l' = (b', H)) : Below b' H (tgt r α c (t + 1) l') := by
  have D := O.duo
  have o : offs b' (plc r α c t l').1 = 0 := by rw [hp]; exact offs_base D.b0'
  have h2 : (plc r α c t l').2 = H := by rw [hp]
  have ben : Beneath b' H (plc r α c t l') := by rw [hp]; exact beneath_end b' H D.b0'
  rcases look_out O ht hl hH hS hg gH ben.1 ben.2 with k | ⟨k1, k2, -⟩
  · exact .of_past k
  have k1 := k1.trans o
  refine ⟨k1.ge, .inl ?_⟩
  rw [k1, min_eq_right (by norm_num)]
  rcases (k2.trans_eq h2).lt_or_eq with k | k
  · linarith
  exfalso
  obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e1, e2, e3⟩ := O.bad_look ht hl hH hS
  have WH : W ≤ H := (hW g (D.inner t hg)).trans_eq gH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hρ := D.step_pos
  obtain rfl : β = 1 := e3.resolve_right fun h => by
    rw [k1, o, k, h2] at h
    have := pow_pos hρ 2
    linarith
  rw [k1, o] at e1
  rw [k, h2] at e2
  rw [o, h2] at hA
  rcases hA with ⟨a1, -⟩ | ⟨-, -, a1, -⟩ | ⟨-, a1, -⟩ | ⟨-, -, -, a1⟩ <;> linarith

/-- **`l'` looks at `σ` from its end, exactly at `(b', H)`, and reads a service on `H` or a homecoming** while old targets may be pending: each follower of its half is on `H` or on its own row under `H`, and it is on the way that it had
at `s`, or it was and is within `1/4` of `H`; less than one epoch has passed. -/
structure HalfServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (s σ : ℕ) : Prop where
  soon : s ≤ σ ∧ ¬ r.EpochsBetween 1 s σ
  look : r.Looks σ l'
  home : AtEnd r α c b' l' H σ
  view : (∃ H, HomeX (plc r α c σ) H) ∨ Snd w.1.col (plc r α c σ) l'
  rows : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → (plc r α c σ f).2 = H ∨ (plc r α c σ f).2 = rowOf w.1.col H f
  way : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → OnWay r α c s σ f ∨ (By r α c H s f ∧ By r α c H σ f)

/-- **`l'` rests at its end, and its half holds `H` with two colours**: over in time, or `HalfServed` at its next look.  Nothing is asked of `l` nor of the old targets of the other followers. -/
theorem half_serves (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Split r α c b' H s) (h : AtEnd r α c b' l' H s) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) :
    ∃ σ ≤ T, HalfServed r α c b' l' H s σ := by
  have D := O.duo
  obtain ⟨g, k, q, C, F, ne⟩ := S
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E l'
  have hx : ∃ v, s ≤ v ∧ r.Looks v l' := ⟨v, v1, v3⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Nat.find hx := ⟨_, rfl⟩
  obtain ⟨s1, s2⟩ : s ≤ σ ∧ r.Looks σ l' := hσ ▸ Nat.find_spec hx
  have before : ∀ x, s ≤ x → x < σ → ¬ r.Looks x l' := fun x a1 a2 a3 => Nat.find_min hx (hσ ▸ a2) ⟨a1, a3⟩
  have σv : σ ≤ v := hσ ▸ Nat.find_min' hx ⟨v1, v3⟩
  have run : ∀ τ, s ≤ τ → τ ≤ σ → AtEnd r α c b' l' H τ ∧ Holds r α c H g k q τ ∧
      ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → OnWay r α c s τ f ∨ (f = g ∨ f = k ∨ f = q) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨h, F, fun f _ _ => .inl (way_zero r α c s f)⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      have o : 0 ≤ offs b' (plc r α c τ l').1 := by rw [i1]; exact (offs_base D.b0').ge
      refine ⟨?_, i3.next C O (by omega) o, fun f hf ho => ?_⟩
      · rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
        · unfold AtEnd
          rw [e1, e2, i1, i2]
          exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
        · exact absurd hl (before τ hτ (by omega))
      · by_cases hm : f = g ∨ f = k ∨ f = q
        · exact .inr hm
        push Not at hm
        refine .inl (way_next D ((i4 f hf ho).resolve_right fun h => h.elim hm.1 fun h => h.elim hm.2.1 hm.2.2) fun hl => ?_)
        exact (look_half O (by omega) o hf ho hl).resolve_right fun ⟨a, X, V, _⟩ => (mark_of C i3 ne).no_views D hm.2.2.symm hm.1.symm V
  obtain ⟨r1, r2, r3⟩ := run σ s1 le_rfl
  have M := mark_of C r2 ne
  have ben : Beneath b' H (plc r α c σ l') := by rw [r1.1]; exact beneath_end b' H D.b0'
  have way : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → OnWay r α c s σ f ∨ (By r α c H s f ∧ By r α c H σ f) := fun f hf ho => (r3 f hf ho).imp id fun h => by
    rcases h with rfl | rfl | rfl
    exacts [⟨F.1.by, r2.1.by⟩, ⟨F.2.1, r2.2.1⟩, ⟨F.2.2.1, r2.2.2.1⟩]
  have soon : s ≤ σ ∧ ¬ r.EpochsBetween 1 s σ := ⟨s1, fun ⟨x, E', hx⟩ => by
    have hx : x ≤ σ := hx
    obtain ⟨y, y1, y2, y3, -⟩ := SevenLooseCut.next_look D E' l'
    exact before y y1 (by omega) y3⟩
  refine ⟨σ, by omega, ?_⟩
  by_cases hH : ∃ H, HomeX (plc r α c σ) H
  · obtain ⟨H', hh⟩ := hH
    obtain rfl : H = H' := r2.1.1.symm.trans (hh.1 g (D.inner σ C.foll.1))
    exact ⟨soon, s2, r1, .inl ⟨H, hh⟩, fun f hf _ => .inl (hh.1 f (D.inner σ hf)), way⟩
  by_cases hS : Snd w.1.col (plc r α c σ) l'
  · exact ⟨soon, s2, r1, .inr hS, (M.level D (D.lead' σ) hS C.foll.1 r2.1.1 ben).2, way⟩
  exact (low_ends (s := σ + 1) O hB hN hJ ⟨g, k, q, C, r2.next C O (by omega) ben.1, ne⟩ (by rw [(D.look s2).2.1]; exact ben)
    (look_end O (by omega) s2 hH hS C.foll.1 r2.1.1 r1.1) (epochs_earlier (by omega) hE)).elim

/-! ## 4. Both leaders `Beneath` their home lines -/

/-- One event of a leader `Beneath` its home line that has no good view. -/
theorem beneath_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : Beneath b' H (plc r α c t l')) (hz : Beneath b' H (tgt r α c t l')) (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (hS : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) :
    Beneath b' H (plc r α c (t + 1) l') ∧ Beneath b' H (tgt r α c (t + 1) l') := by
  have D := O.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨hp.mix D.b0' hz b0 b1, hz⟩
  rw [e1]
  refine ⟨hp, ?_⟩
  rcases look_out O ht hl hH (hS hl) hg gH hp.1 hp.2 with k | ⟨k1, k2, -⟩
  · exact .of_past k
  · exact ⟨by rw [k1]; exact hp.1, by rw [k1]; exact k2.trans hp.2⟩

/-- **A service on `H` or a homecoming begins at `σ`, both leaders `Beneath` their home lines**, while old targets may be pending: every follower is on `H` or on its own row under `H`, and it is on the way that it had at `s`, or it was
and is within `1/4` of `H`. -/
structure ServedOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s σ : ℕ) : Prop where
  late : s ≤ σ
  place : Beneath b H (plc r α c σ l) ∧ Beneath b' H (plc r α c σ l')
  aim : Beneath b H (tgt r α c σ l) ∧ Beneath b' H (tgt r α c σ l')
  view : (∃ H, HomeX (plc r α c σ) H) ∨ ((plc r α c σ l = (b, H) ∧ plc r α c σ l' = (b', H)) ∧ ∃ β p, Leads (plc r α c σ) β p ∧ r.Looks σ p ∧ Snd w.1.col (plc r α c σ) p)
  rows : ∀ f, Fo r α c f → (plc r α c σ f).2 = H ∨ (plc r α c σ f).2 = rowOf w.1.col H f
  way : ∀ f, Fo r α c f → OnWay r α c s σ f ∨ (By r α c H s f ∧ By r α c H σ f)

/-- **The general step.**  `K` is a condition on one state that every event keeps as long as no leader is inside.  With it `g` rests on `H`, there is a `Mark`, and each follower is always within `1/4` of `H` or sees a `Mark`.  Then the start
is over in time, or `ServedOld`. -/
theorem keeps_serves (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : ℕ → Prop) (K0 : K s)
    (next : ∀ t, t ≤ T → K t → 0 ≤ offs b (plc r α c t l).1 → 0 ≤ offs b' (plc r α c t l').1 → K (t + 1)) (hg : Fo r α c g) (rest : ∀ t, K t → At r α c H t g)
    (mark : ∀ t, K t → ∃ x y, Mark r α c t x y) (who : ∀ i, Fo r α c i → (∀ t, K t → By r α c H t i) ∨ ∀ t, K t → ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y)
    (p : Beneath b H (plc r α c s l)) (z : Beneath b H (tgt r α c s l)) (p' : Beneath b' H (plc r α c s l')) (z' : Beneath b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (goneEpochs J N) s T) : ∃ σ ≤ T, ServedOld r α c b b' l l' H s σ := by
  have D := O.duo
  by_contra no
  push Not at no
  -- at a time with the invariant there is neither a homecoming nor a good look
  have calm : ∀ τ, s ≤ τ → τ ≤ T → K τ → (Beneath b H (plc r α c τ l) ∧ Beneath b H (tgt r α c τ l)) → (Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l')) →
      (∀ f, Fo r α c f → OnWay r α c s τ f ∨ ∀ t, K t → By r α c H t f) →
      (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → ¬ Snd w.1.col (plc r α c τ) p := by
    intro τ a1 a2 a3 a4 a5 a6
    have way : ∀ f, Fo r α c f → OnWay r α c s τ f ∨ (By r α c H s f ∧ By r α c H τ f) := fun f hf => (a6 f hf).imp id fun h => ⟨h s K0, h τ a3⟩
    refine ⟨fun ⟨H', hh⟩ => ?_, fun β p hp hl hS => ?_⟩
    · obtain rfl : H = H' := (rest τ a3).1.symm.trans (hh.1 g (D.inner τ hg))
      exact no τ a2 ⟨a1, ⟨a4.1, a5.1⟩, ⟨a4.2, a5.2⟩, .inl ⟨H, hh⟩, fun f hf => .inl (hh.1 f (D.inner τ hf)), way⟩
    · obtain ⟨x, y, M⟩ := mark τ a3
      obtain ⟨m1, m2⟩ := M.level D.symm hp hS hg (rest τ a3).1 a4.1
      obtain ⟨m3, m4⟩ := M.level D hp hS hg (rest τ a3).1 a5.1
      exact no τ a2 ⟨a1, ⟨a4.1, a5.1⟩, ⟨a4.2, a5.2⟩, .inr ⟨⟨m1, m3⟩, β, p, hp, hl, hS⟩,
        fun f hf => (SevenLastCaseOne.half_own D (plc r α c 0 f).1).elim (m2 f hf) (m4 f hf), way⟩
  have run : ∀ τ, s ≤ τ → τ ≤ T → K τ ∧ (Beneath b H (plc r α c τ l) ∧ Beneath b H (tgt r α c τ l)) ∧ (Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l')) ∧
      ∀ f, Fo r α c f → OnWay r α c s τ f ∨ ∀ t, K t → By r α c H t f := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨K0, ⟨p, z⟩, ⟨p', z'⟩, fun f _ => .inl (way_zero r α c s f)⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      obtain ⟨c1, c2⟩ := calm τ hτ (by omega) i1 i2 i3 i4
      have gH := (rest τ i1).1
      refine ⟨next τ (by omega) i1 i2.1.1 i3.1.1, beneath_next O.symm (by omega) i2.1 i2.2 c1 (c2 b l (D.lead τ)) hg gH,
        beneath_next O (by omega) i3.1 i3.2 c1 (c2 b' l' (D.lead' τ)) hg gH, fun f hf => ?_⟩
      rcases who f hf with h1 | h1
      · exact .inr h1
      refine (i4 f hf).imp (fun h2 => way_next D h2 fun hl => ?_) id
      obtain ⟨x, y, hx, hy, M⟩ := h1 τ i1
      exact (look_free O (by omega) i2.1.1 i3.1.1 hf hl).resolve_right fun ⟨a, X, V⟩ => M.no_views D hx hy V
  have quiet := fun τ a1 a2 => calm τ a1 a2 (run τ a1 a2).1 (run τ a1 a2).2.1 (run τ a1 a2).2.2.1 (run τ a1 a2).2.2.2
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := s) O hB hN hJ hg (fun τ a1 a2 => (quiet τ a1 a2).1) (fun τ a1 a2 hl => (quiet τ a1 a2).2 b' l' (D.lead' τ) hl)
    (fun τ a1 a2 => rest τ (run τ a1 a2).1) (epochs_fewer hE (by unfold goneEpochs; omega))

/-- **The followers that rest on `H` read no height**, whoever looks: one half holds `H` with two colours; or both halves hold `H`, with different colours; or whichever follower is left out, two others with different colours rest on `H`. -/
def Firm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H : ℝ) (t : ℕ) : Prop :=
  (Split r α c b H t ∨ Split r α c b' H t) ∨
  (∃ g k q g' k' q', (Trio r α c b g k q ∧ Holds r α c H g k q t) ∧ (Trio r α c b' g' k' q' ∧ Holds r α c H g' k' q' t) ∧ w.1.col g ≠ w.1.col g') ∨
  ∀ i, ∃ x y, x ≠ i ∧ y ≠ i ∧ (Fo r α c x ∧ At r α c H t x) ∧ (Fo r α c y ∧ At r α c H t y) ∧ w.1.col x ≠ w.1.col y

/-- **Both leaders `Beneath` their home lines, and `Firm`**: over in time, or `ServedOld`, whatever the old targets of the other followers are. -/
theorem firm_serves (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : Firm r α c b b' H s)
    (p : Beneath b H (plc r α c s l)) (z : Beneath b H (tgt r α c s l)) (p' : Beneath b' H (plc r α c s l')) (z' : Beneath b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (goneEpochs J N) s T) : ∃ σ ≤ T, ServedOld r α c b b' l l' H s σ := by
  have D := O.duo
  have split : ∀ {γ g k q}, Trio r α c γ g k q → w.1.col q ≠ w.1.col g → ∀ i, Fo r α c i → (∀ t, Holds r α c H g k q t → By r α c H t i) ∨
      ∀ t, Holds r α c H g k q t → ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y := fun {γ g k q} C ne i _ => by
    by_cases h1 : i = g
    · exact .inl fun t h => h1 ▸ h.1.by
    by_cases h2 : i = q
    · exact .inl fun t h => h2 ▸ h.2.2.1
    exact .inr fun t h => ⟨q, g, Ne.symm h2, Ne.symm h1, mark_of C h ne⟩
  rcases F with (⟨g, k, q, C, h, ne⟩ | ⟨g, k, q, C, h, ne⟩) | ⟨g, k, q, g', k', q', ⟨C, h⟩, ⟨C', h'⟩, ne⟩ | all
  · exact keeps_serves O hB hN hJ (Holds r α c H g k q) h (fun t ht h o _ => h.next C O.symm ht o) C.foll.1 (fun t h => h.1) (fun t h => ⟨q, g, mark_of C h ne⟩) (split C ne) p z p' z' hE
  · exact keeps_serves O hB hN hJ (Holds r α c H g k q) h (fun t ht h _ o => h.next C O ht o) C.foll.1 (fun t h => h.1) (fun t h => ⟨q, g, mark_of C h ne⟩) (split C ne) p z p' z' hE
  · have M : ∀ t, Holds r α c H g k q t ∧ Holds r α c H g' k' q' t → Mark r α c t g g' := fun t h => ⟨C.foll.1, C'.foll.1, ne, by rw [h.1.1.1, h.2.1.1]; norm_num⟩
    refine keeps_serves O hB hN hJ (fun t => Holds r α c H g k q t ∧ Holds r α c H g' k' q' t) ⟨h, h'⟩ (fun t ht h o o' => ⟨h.1.next C O.symm ht o, h.2.next C' O ht o'⟩) C.foll.1
      (fun t h => h.1.1) (fun t h => ⟨g, g', M t h⟩) (fun i _ => ?_) p z p' z' hE
    by_cases h1 : i = g
    · exact .inl fun t h => h1 ▸ h.1.1.by
    by_cases h2 : i = g'
    · exact .inl fun t h => h2 ▸ h.2.1.by
    exact .inr fun t h => ⟨g, g', Ne.symm h1, Ne.symm h2, M t h⟩
  · obtain ⟨g, -, -, -, hg, -⟩ := all l
    have M : ∀ t, (∀ j, Fo r α c j → At r α c H s j → At r α c H t j) → ∀ i, ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y := fun t h i => by
      obtain ⟨x, y, hx, hy, ⟨x1, x2⟩, ⟨y1, y2⟩, ne⟩ := all i
      exact ⟨x, y, hx, hy, x1, y1, ne, by rw [(h x x1 x2).1, (h y y1 y2).1]; norm_num⟩
    refine keeps_serves O hB hN hJ (fun t => ∀ j, Fo r α c j → At r α c H s j → At r α c H t j) (fun _ _ h => h) (fun t ht h o o' j hj h0 => ?_) hg.1 (fun t h => h g hg.1 hg.2)
      (fun t h => by obtain ⟨x, y, -, -, m⟩ := M t h l; exact ⟨x, y, m⟩) (fun i _ => .inr fun t h => M t h i) p z p' z' hE
    obtain ⟨j1, j2⟩ := h j hj h0
    rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · unfold At
      rw [e1, e2]
      exact ⟨by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [j1, j2]; ring, j2⟩
    · obtain ⟨x, y, hx, hy, m⟩ := M t h j
      have := (look_free O ht o o' hj hl).resolve_right fun ⟨a, X, V⟩ => m.no_views D hx hy V
      unfold At
      rw [this, e1]; exact ⟨j1, j1⟩

/-- **The follower `f` is astray**: it is not within `1/4` of `H` with place and target, and its whole way from place to target meets neither `H` nor its own row under `H`. -/
def Astray (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop :=
  ¬ By r α c H t f ∧ ∀ β, 0 ≤ β → β ≤ 1 → (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) ≠ H ∧
    (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) ≠ rowOf w.1.col H f

theorem Astray.off (h : Astray r α c H s f) (hw : OnWay r α c s σ f ∨ (By r α c H s f ∧ By r α c H σ f)) (hr : (plc r α c σ f).2 = H ∨ (plc r α c σ f).2 = rowOf w.1.col H f) : False := by
  rcases hw with ⟨⟨β, b0, b1, h1⟩, -⟩ | ⟨h1, -⟩
  · rw [h1] at hr
    exact hr.elim (h.2 β b0 b1).1 (h.2 β b0 b1).2
  · exact h.1 h1

/-- **One follower astray ends the start**, if both leaders are `Beneath` their home lines and `Firm` holds. -/
theorem astray_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : Firm r α c b b' H s)
    (p : Beneath b H (plc r α c s l)) (z : Beneath b H (tgt r α c s l)) (p' : Beneath b' H (plc r α c s l')) (z' : Beneath b' H (tgt r α c s l')) (hf : Fo r α c f) (A : Astray r α c H s f)
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  obtain ⟨σ, -, S⟩ := firm_serves O hB hN hJ F p z p' z' hE
  exact A.off (S.way f hf) (S.rows f hf)

/-- **One follower astray in the half of `l'` ends the start**, if `l'` rests at its end and this half holds `H` with two colours, whatever `l` does. -/
theorem astray_half (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Split r α c b' H s) (h : AtEnd r α c b' l' H s) (hf : Fo r α c f) (ho : Own b' (plc r α c 0 f).1) (A : Astray r α c H s f)
    (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  obtain ⟨σ, -, S⟩ := half_serves O hB hN hJ S h hE
  exact A.off (S.way f hf ho) (S.rows f hf ho)

/-! ## 5. All followers of one colour -/

/-- **A follower `k` rests on `H`, it is the closest one to no base, and another follower is within `1/4` of `H`**, place and target. -/
def Pair (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Prop :=
  ∃ k j, (Fo r α c k ∧ At r α c H t k) ∧ (Fo r α c j ∧ By r α c H t j) ∧ j ≠ k ∧ ∀ β, Base w.1.n β → ∃ g, Fo r α c g ∧ |(plc r α c 0 g).1 - β| < |(plc r α c 0 k).1 - β|

/-- With one colour a half that holds `H` has a `Pair`. -/
theorem pair_of (D : Duo r α c e b b' l l') (h1 : ¬ Hues r α c) (h : HalfHolds r α c b' H t) : Pair r α c H t := by
  obtain ⟨g, k, q, C, h⟩ := h
  rcases C.kind with ⟨c1, -⟩ | ⟨-, d1, d2⟩
  · exact absurd ⟨q, g, C.foll.2.2, C.foll.1, c1⟩ h1
  refine ⟨g, k, ⟨C.foll.1, h.1⟩, ⟨C.foll.2.1, h.2.1⟩, C.ne.1.symm, fun β hβ => ?_⟩
  have e2 := farther D C.foll.1 C.foll.2.2 d2
  rcases (base_even D.even).1 hβ with h1 | h1 <;> rcases ends_of D with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> first
    | exact ⟨k, C.foll.2.1, by rw [h1, ← h3]; exact d1⟩
    | exact ⟨q, C.foll.2.2, by rw [h1, ← h2]; exact e2⟩

/-- **One colour among the followers, and no leader inside with its place or its target**: if there is a `Pair` on `H` and some follower has its target off `H`, the start is over in time.  Nothing is asked of the heights of the leaders. -/
theorem pair_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h1 : ¬ Hues r α c) (P : Pair r α c H s) (hf : Fo r α c f) (hne : (tgt r α c s f).2 ≠ H)
    (p : 0 ≤ offs b (plc r α c s l).1 ∧ 0 ≤ offs b (tgt r α c s l).1) (p' : 0 ≤ offs b' (plc r α c s l').1 ∧ 0 ≤ offs b' (tgt r α c s l').1)
    (hE : r.EpochsBetween (1 + SevenLastAloneAfter.darkEpochs J N) s T) : False := by
  obtain ⟨k, j, ⟨hk, kH⟩, ⟨hj, jH⟩, jk, sec⟩ := P
  -- the half of `k` is that of `l`, or the leaders change their names
  have main : ∀ {b b' l l'}, Opn r α c e b b' l l' T → Low r α c B l l' → Own b (plc r α c 0 k).1 → (0 ≤ offs b (plc r α c s l).1 ∧ 0 ≤ offs b (tgt r α c s l).1) →
      (0 ≤ offs b' (plc r α c s l').1 ∧ 0 ≤ offs b' (tgt r α c s l').1) → False := fun {b b' l l'} O hB ho p p' => by
    have D := O.duo
    have ab := SevenLastHomeOutBack.absent_of D h1
    have pl : SevenLastStepLeft.Plain r α c e b b' l l' k j f (w.1.col k) T :=
      ⟨O, n8, fun i hi => by_contra fun h => h1 ⟨i, k, hi, hk, h⟩, ⟨(ab k hk l (.inl rfl)).symm, (ab k hk l' (.inr rfl)).symm⟩,
        fun t _ => ⟨(D.inner t hk).foll, fun β hβ => by
          obtain ⟨g, hg, h⟩ := sec β hβ
          exact ⟨g, (D.inner t hg).foll, by rw [D.column t hg, D.column t hk]; exact h⟩⟩,
        hk, hj, hf, jk, fun t => by rw [D.column t hk]; exact ho⟩
    have hy : H = row (H + (rk (palette w.1.col) (w.1.col k) + 1 / 2)) (rk (palette w.1.col) (w.1.col k)) := by unfold row; ring
    exact SevenLastStepLeft.Lasts.ends pl hy ⟨kH, jH, hne, p, .inl p'⟩ hB hN hJ hE
  rcases SevenLastCaseOne.half_own O.duo (plc r α c 0 k).1 with h | h
  · exact main O hB h p p'
  · exact main O.symm hB.symm h p' p

/-! ## 6. One old target, both leaders at rest at their ends -/

/-- **`Lone` with both leaders at rest at their ends: over in time**, whether the follower with the old target is on `H` or already off it.  (`SevenLastHomeOutBack.lone_ends` asks for a homecoming.) -/
theorem lone_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : AtEnd r α c b l H s) (h' : AtEnd r α c b' l' H s) (L : SevenLastHomeOutBack.Lone r α c H s g) (hg : (tgt r α c s g).2 ≠ H)
    (pl : ∀ i, i ≠ g → Fo r α c i → (plc r α c s i).2 = H) (gp : |(plc r α c s g).2 - H| ≤ 1 / 4)
    (hE : r.EpochsBetween (loneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  unfold loneEpochs at hE
  obtain ⟨hg0, rest, near, close, a, ne, one⟩ := L
  have tm := SevenLastMono.team_in D (t := s) (by rw [h.1]; exact (offs_base D.b0).le) (by rw [h'.1]; exact (offs_base D.b0').le)
  have col : ∀ {i}, Fo r α c i → (plc r α c s i).1 = (plc r α c 0 i).1 := fun hi => D.column s hi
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
  have base : ∀ {T'}, Opn r α c e b b' l l' T' → SevenLastHeld.Base8 r α c e b b' l l' g a B N J (plc r α c s) T' := fun O' =>
    ⟨O', n8, hB, hN, by linarith, hP, tm, D.cells s, D.inner 0 (D.inner s hg0), one i ig hi ▸ mem_palette w.1.col i, ne, one⟩
  have ln : ∀ γ : ℝ, SevenMixed.Line γ H (γ, H) := fun γ => SevenMixed.Line.base γ H
  have S : SevenLastHeld.OnRow r α c b b' l l' g H s := by
    refine ⟨fun i ig hi => ?_, gp, near, by rw [h.1]; exact ln b, by rw [h.2]; exact ln b, by rw [h.1, h.2], by rw [h'.1]; exact ln b', by rw [h'.2]; exact ln b', by rw [h'.1, h'.2]⟩
    have h1 := pl i ig (D.inner 0 hi)
    have hc' : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
    refine ⟨h1, Prod.ext ?_ ((rest i ig (D.inner 0 hi)).trans h1.symm)⟩
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells s) hc' hi), Settle.inner_at D.n5 (D.cells s) hi]
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1T := epochs_le hE₂
  obtain ⟨τ, -, h2, h3, -⟩ := SevenLastHeld.begins_of_onRow (base (T' := T₁) ⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩) S hg hE₁
  refine SevenLastStart.begins_ends (base O) ?_ h3 (epochs_earlier h2 hE₂)
  obtain ⟨β, hβ, hc⟩ := close
  exact ⟨β, hβ, fun k kg hk => by rw [col hg0, col (D.inner 0 hk)]; exact hc k kg (D.inner 0 hk)⟩

/-! ## 7. What is left of `Meets` -/

/-- **What is left when `l'` rests at its end at `τ`**, up to `T`:

* `other`: `l` is as in `Other`;
* `lone`: if `l` rests at its end too, the old target is not `Lone`;
* `one`: with one colour, if `l` is not inside with its place or target, there is no `Pair` on `H`;
* `fall`: if `l` is `Beneath` its home line and its target `Below`, its half does not hold `H` with two colours;
* `half`: if the half of `l'` holds `H` with two colours, `HalfServed` within one epoch;
* `both`: if `l` is `Beneath` its home line, place and target, and `Firm` holds, `ServedOld`. -/
structure EndLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop where
  home : AtEnd r α c b' l' H τ
  other : SevenLastHomeOutFoll.Other r α c b l H τ
  lone : AtEnd r α c b l H τ → ∀ g, ¬ SevenLastHomeOutBack.Lone r α c H τ g
  one : ¬ Hues r α c → 0 ≤ offs b (plc r α c τ l).1 → 0 ≤ offs b (tgt r α c τ l).1 → ¬ Pair r α c H τ
  fall : Beneath b H (plc r α c τ l) → Below b H (tgt r α c τ l) → ¬ Split r α c b H τ
  half : Split r α c b' H τ → ∃ σ ≤ T, HalfServed r α c b' l' H τ σ
  both : Beneath b H (plc r α c τ l) → Beneath b H (tgt r α c τ l) → Firm r α c b b' H τ → ∃ σ ≤ T, ServedOld r α c b b' l l' H τ σ

/-- **What is left of `Meets`**: `Meets`, and `EndLeft` for the leader that rests at its end. -/
structure MeetsLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s τ T : ℕ) : Prop where
  meets : Meets r α c b b' l l' H s τ
  ends : EndLeft r α c b b' l l' H τ T ∨ EndLeft r α c b' b l' l H τ T

/-- The epochs of `meets_left`. -/
@[irreducible] def meetEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := loneEpochs n κ ρ B J N S + ((1 + SevenLastAloneAfter.darkEpochs J N) + (1 + goneEpochs J N))

/-- One half of `meets_left`. -/
theorem end_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (pl : ∀ f, Fo r α c f → (plc r α c s f).2 = H) (way : ∀ f, Fo r α c f → OnWay r α c s τ f)
    (old : ∃ f, Fo r α c f ∧ (tgt r α c s f).2 ≠ H ∧ ¬ At r α c H τ f) (h : AtEnd r α c b' l' H τ) (h' : SevenLastHomeOutFoll.Other r α c b l H τ)
    (hE : r.EpochsBetween (meetEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) τ T) : EndLeft r α c b b' l l' H τ T := by
  have D := O.duo
  unfold meetEpochs at hE
  have hE₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have hE₂ : r.EpochsBetween (1 + SevenLastAloneAfter.darkEpochs J N) τ T := epochs_fewer hE ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  have hE₃ : r.EpochsBetween (1 + goneEpochs J N) τ T := epochs_fewer hE ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  have hE₄ : r.EpochsBetween (goneEpochs J N) τ T := epochs_fewer hE₃ (Nat.le_add_left _ _)
  -- a follower with its target on `H` is on `H`
  have on : ∀ f, Fo r α c f → (tgt r α c τ f).2 = H → (plc r α c τ f).2 = H := fun f hf h => by
    obtain ⟨⟨β, -, -, h1⟩, h2 | h2⟩ := way f hf
    · rw [h1, pl f hf, ← h2, h]; ring
    · exact h2.symm.trans h
  obtain ⟨f, hf, -, off⟩ := old
  have hne : (tgt r α c τ f).2 ≠ H := fun h => off ⟨on f hf h, h⟩
  have o' : offs b' (b', H).1 = 0 := offs_base D.b0'
  have P' : Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l') := by rw [h.1, h.2]; exact ⟨beneath_end b' H D.b0', beneath_end b' H D.b0'⟩
  refine ⟨h, h', fun h0 g L => ?_, fun h1 z1 z2 P => ?_, fun p z S => ?_, fun S => ?_, fun p z F => ?_⟩
  · obtain rfl : f = g := by
      by_contra hh
      exact hne (L.2.1 f hh hf)
    refine lone_rest O n8 hB hN hJ h0 h L hne (fun i hi hi' => on i hi' (L.2.1 i hi hi')) ?_ hE₁
    have near := L.2.2.1
    obtain ⟨⟨β, b0, b1, h1⟩, h2 | h2⟩ := way f hf
    · rw [h1, pl f hf, ← h2, show H + β * ((tgt r α c τ f).2 - H) - H = β * ((tgt r α c τ f).2 - H) by ring, abs_mul, abs_of_nonneg b0]
      nlinarith [abs_nonneg ((tgt r α c τ f).2 - H)]
    · rw [← h2]; exact near
  · exact pair_ends O n8 hB hN hJ h1 P hf hne ⟨z1, z2⟩ ⟨P'.1.1, P'.2.1⟩ hE₂
  · exact low_ends O.symm hB.symm hN hJ S p z hE₄
  · exact half_serves O hB hN hJ S h hE₃
  · exact firm_serves O hB hN hJ F p z P'.1 P'.2 hE₄

/-- **`Meets`: over in time, or `MeetsLeft`.** -/
theorem meets_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (h : Meets r α c b b' l l' H s τ)
    (hE : r.EpochsBetween (meetEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) τ T) : MeetsLeft r α c b b' l l' H s τ T := by
  have D := O.duo
  have pl : ∀ f, Fo r α c f → (plc r α c s f).2 = H := fun f hf => hH.1 f (D.inner s hf)
  exact ⟨h, h.ends.imp (fun k => end_left O n8 hB hN hJ pl h.back.foll h.old k.1 k.2 hE) fun k => end_left O.symm n8 hB.symm hN hJ pl h.back.foll h.old k.1 k.2 hE⟩

/-! ## 8. The residual of case B with both leaders home -/

/-- **What is left of `OldFoll` at `s`**: as `FollLeft`, with `MeetsLeft` in place of `Meets`. -/
structure FollMeets (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H s
  aim : Past b H (tgt r α c s l) → ¬ HalfHolds r α c b H s
  why : Ended r α c b b' l l' s T ∨ ∃ τ ≤ T, ((∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H) ∧ MeetsLeft r α c b b' l l' H s τ T) ∨
    ((∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H) ∧ Back r α c b b' l l' s τ)

/-- **`FollMeets` is contained in `FollLeft`.** -/
theorem FollMeets.follLeft (h : FollMeets r α c b b' l l' H s T) : FollLeft r α c b b' l l' H s T :=
  ⟨h.old, h.aim, h.why.imp id fun ⟨τ, h1, h2⟩ => ⟨τ, h1, h2.imp (fun h => ⟨h.1, h.2.meets⟩) id⟩⟩

/-- `FollLeft` up to `T₁`, and `meetEpochs` more: over in time, or `FollMeets`. -/
theorem follMeets_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : FollLeft r α c b b' l l' H s T₁)
    (hE : r.EpochsBetween (meetEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : FollMeets r α c b b' l l' H s T := by
  have h1 := epochs_le hE
  refine ⟨h.old, h.aim, h.why.imp (fun h => h.mono le_rfl h1) fun ⟨τ, a1, a2⟩ => ⟨τ, a1.trans h1, a2.imp (fun a => ⟨a.1, ?_⟩) id⟩⟩
  exact meets_left O n8 hB hN hJ h.old.1.home a.2 (epochs_earlier a1 hE)

/-- **What is left of `OutFoll`**: as `OutFoll`, with `FollMeets` in place of `FollLeft`; an old target of `l` (`OldLead`) is as before, and in `Falsely` all followers of the half of `l` have one colour. -/
structure OutMeets (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, FollMeets r α c b b' l l' H σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`OutMeets` is contained in `OutFoll`.** -/
theorem OutMeets.outFoll (h : OutMeets r α c b b' l l' X t T) : OutFoll r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.follLeft) id⟩, h4⟩) fun h => h.1⟩

/-- `OutFoll` up to `T₁`, and `meetEpochs` more: over in time, or `OutMeets`. -/
theorem outMeets_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutFoll r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (meetEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : OutMeets r α c b b' l l' X t T := by
  have hT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans hT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp (fun h => follMeets_of O n8 hB hN hJ h hE) fun h => oldLead_mono h hT⟩, h6⟩
  · refine .inr ⟨⟨H, h5, h6, τ, h7, h8.trans hT, h9⟩, fun h2 => drop_split O n8 hB hN hJ h2 h5 (epochs_earlier h3 (epochs_fewer hE ?_))⟩
    unfold meetEpochs; omega

/-- The epochs of `over_or_outMeets`. -/
def meetsEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := follEpochs n κ ρ B J N S + meetEpochs n κ ρ B J N S

/-- **`OutLeft` at the first last step: over in time or `OutMeets`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outMeets (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (meetsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutMeets r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold meetsEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_outFoll D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (outMeets_of O n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutMeets`, or `InLess` as it is. -/
def HomeMeets (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutMeets r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeMeets` for one of the leaders. -/
theorem over_or_homeMeets (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (meetsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeMeets r α c b b' l l' t T ∨ HomeMeets r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold meetsEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeFoll D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outMeets_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outMeets_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutMeets
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
