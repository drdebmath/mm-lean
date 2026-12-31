module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInLess
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFar
public import MobilityMatters.Survey.Separation.Async.SevenLastManyRoot

@[expose] public section

/-!
# Eight robots, both leaders home at a first last step: two residual states that a run reaches

Hub task 7827, item (3) of task 7817, after `SevenLastHomeInLess.lean` and `SevenLastHomeOutFar.lean`.  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189,
for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: two residuals of case B with both
leaders home are not empty.  `InCrest` (with `Flat`, `FarAims` and `Lean`) and `OutLess` (with `FarAims` and `Level`) are each reached from rest at a first last step.  No residual is closed here, and no residual is shown to
be empty.**

## Results (proofs)

Eight robots, two colours (`shade`: robots `0` and `1`, the left leader and the follower next to it, have the second colour, the six others the first), every least move `0 < δ ≤ 1/4`, both runs from the same idle start `first`.

1. **`crest_reached`**: an admitted run whose first last step, at `t`, has `InCrest` under the height `3/2`; so `HomeCrest` holds at `t`.  The target of the right leader is the signal point `inward` of follower `6`.
2. **`less_reached`**: an admitted run whose first last step has `OutLess` under `3/2`; so `HomeLast` holds.  The target of the right leader is `away`, `1/2` outside.

In both, `Reached` holds: the run is admitted, starts from rest in a frame (`RestRooted` at `0`), no state up to `t` is `Over`, there is no last step before `t` and one at `t`.  **What the run does at this step** (`Reached.next`):
the left leader gets the target `-1`, its true row under `3/2`; nobody moves.  All later events are only some fair continuation.

**The run.**  All followers are at `0`, the right leader is on its base point, the left leader is strictly inside, `1/2` above.  (1) The left leader looks, sees no sound places and dives; it stops at `-2/5` (as target).
(2) On its way it is on the true signal point of follower `1` for the height `0`.  (3) Follower `1` looks and gets the target `-5/2`; in the first run the right leader looks here too, sees a service under `0`, and starts to call
follower `6`.  (4) The left leader arrives at `-2/5`, and follower `1` is on its way at `-5/4`.  (5) In the second run the right leader looks here, sees no sound places, and leaves level outwards.  (6) The left leader looks,
sees no sound places, goes level outwards and is stopped on its base column, at `-2/5`.  (7) It looks again.  Now follower `1` is exactly `1/4` below its row under `3/2` and seems to give a last signal: a final phase under `3/2` is
read, though follower `1` is still moving.  This is the first last step.

## Search (computation, not a proof)

Random runs from idle starts with no leader outside, up to the first last step, `n = 8`, two and three colours; coordinates as integer vectors over a cyclotomic basis, so equality is exact (order by long double; no unequal pair
closer than `10⁻⁶` was met).  About 6.7 million runs, about 12.5 CPU-minutes, seeds 1, 11-13, 21, 22, 31, 32, 41-43; about a third from guided starts (one dive to a signal point, or the script of
`SevenLastManyRoot.root_reached`).  Drivers in the scratch folder of the task.

| State at a first last step | Found by the search | In Lean |
|---|---|---|
| `InCrest` with `FarAims`, `Flat`, `Lean` | once | reached: `crest_reached` |
| `OutLess` with `FarAims`, `Level` | once | reached: `less_reached` |
| `StepLeft`, second kind (a leader steps with both home) | often, after the script | not treated |
| `StepLeft`, first kind (a leader strictly inside) | never; only with at most one old target | OPEN |
| `Foreign` in a residual | never; it was met with `OutLeft`, not with `OutLess` | OPEN |
| `Pinned` | never | OPEN |
| `Crest` | never | OPEN |
| `OutLess` with at most one `Snug` follower | never | OPEN |

*What the search does not cover*: it is a random sample, not exhaustive; the hits of `InCrest` and `OutLess` are single ones, so "never" says little; moves stop only at special points (rows, `1/4` beside rows, signal points,
rays); few start heights; a run is given up when a leader leaves outwards.

*After the last step*: 72526 random continuations of the first state and 94384 of the second one, 24 s: all came to a state with both leaders waiting at `2/5`, in at most 10 and 8 epochs.  This is evidence only.

## Status

| Statement | Hypotheses | Status |
|---|---|---|
| **`crest_reached`**, **`less_reached`** | `hδ : 0 < δ`, `hδ' : δ ≤ 1/4` (`δ` is the least move); eight robots, the colours `shade`, the start `first` | PROVED here: a run is given |
| `reached` | `hδ`; `hE`, `cE` (the target `E` of the right leader is off its base column, in its cell); `a : Comes` (a run comes to `late` with the targets `aims E` through states of `Now`) | PROVED here |
| `comes_inward`, `comes_away`, `to_ready` | `hδ`, `hδ'` | PROVED here |
| `to_deep`, `to_late` | `a : Comes` (the state before is reached); `hR`, `cR` (the target of the right leader is `BR` or `E`, in its cell); `to_late`: `hδ`, `hδ'`, `cE` | PROVED here |
| `Comes.zero`, `Comes.move`, `Comes.look` | `Comes.zero`: none; `a : Comes`; places and targets of the robot (`hp`, `hg` or `hy`), the new ones (`hx'` or `hy'`, `hc`), `h` (a point on its way, for a look also far enough), `h1 : Now`; `Comes.look` also `hd : Dest`, `hcd` (in its cell) | PROVED here |
| `Reached.inCrest`, `Reached.outLess` | `h : Reached` with `E = inward`, or `E = away` | PROVED here, one state |
| `Reached.reads`, `.no_foreign`, `.far`, `.sturdy`, `.onRow`, `.flat`, `.top` | `h : Reached`; `.sturdy`, `.onRow`, `.top` also that the follower is `Sturdy`, `OnRow`, a follower | PROVED here, one state |
| `look_start`, `look_one`, `look_inward`, `look_out`, `look_away`, `look_last` | none; the looks of the run | PROVED here, one view |
| `look_break` | `S : Side`, `hc : Cells`, `near` (leaders near their bases), `inside` (the left leader strictly inside), `on` (the looking leader not outside), `blind` (no sound view); and the heights of the followers | PROVED here, one view |
| `deep_break` | `S`, `on`, `hl` (the leader is above `-1/2`); the places `deep` | PROVED here, one view |
| `blind_in`, `blind_late` | `hc`, the place of the left leader (`h`, `hy`), the heights of the followers `1`, `2` (`h1`, `h2`), `hV` (a view of a leader, `hj`) | PROVED here, one view |
| `now_open`, `no_last` | `h : Now`; `no_last` also `h' : Now` at `t + 1`, `hE`, and `hr` (a look moves nobody and is made by an idle robot) | PROVED here, one state |
| `late_final`, `late_snd`, `late_gaps`, `late_team`, `ready_post`, `lead_abs`, `not_clean`, `dest_ex` and the other lemmas | places and numbers of the run, as in the statements | PROVED here |
| `shade`, `corner`, `late`, `aims`, `Now`, `Dest`, `ready`, `deep`, `inward`, `away`, `first`, `Comes`, `Reached` | | DEFINED |

**Not covered here.**

* `Foreign`, `Pinned`, `Crest`, `OutLess` with at most one `Snug` follower, and `StepLeft` of the first kind: neither a run nor a proof that they do not occur.  Item (3) of the task, a proof for a case never met, is not done.
* `StepLeft` of the second kind: met by the computation only.
* **That the start is over after `t`**, in time or at all: not proved, for these runs or for any other.  A residual that is reached is not a run that is never over; no such run is given and none is excluded.
* The other alternatives inside `InCrest` and `OutLess`, for example `InCrest` without `Lean` or without `FarAims`.
* Other teams: `n ≥ 10`, three or more colours in Lean, other colourings or starts, `δ > 1/4`.
* The correctness of the whole program and the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastReach

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff at_col on_col shows_lead)
open SevenRowsNear (foll_of shown)
open SevenPoor (In view_half desc_sig called_step)
open SevenNotRich (points framed_points team)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Good Norm vis Ext init look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 half8 base8 baseL baseR in_l in_r s₁ c₁ nums cell_l cell_r fol8 offs_l offs_r r1 r2 Ends)
open SevenLastManyRoot (Side sideL sideR offs_pt c₀ s₀ c₃ s₃ q₀ more sg₁ sg₂ st upd st_ends st_foll cells_st lead_or BR ends_BR pt_L pt_R endL endR cell_1 part_zero way_v way_f full full' frac wv
  wv' wh' in_c Post Served post_mk served_1 near_L near_pt near_BR in_of at_f no_fol0 InL inL_pt)
open SevenLastFalls (Views)
open SevenLastHomeWide (Mixed)
open SevenLastHomeStrip (Free Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims Blocked OutLeft InLeft)
open SevenLastHomeRest (Sturdy Lean OutRest Crest Flat InRest)
open SevenLastHomeOutRest (OutFar)
open SevenLastHomeInRest (InLess)
open SevenLastHomeOutFar (Beyond Snug OutLess HomeLast)
open SevenLastHomeInLess (InCrest HomeCrest)

/-! ## 1. The colours -/

section colours

/-- The colours, from the left base to the right one: the left leader and the follower next to it have colour `1`, the six others colour `0`. -/
def shade : Fin 8 → Fin 2 := ![1, 1, 0, 0, 0, 0, 0, 0]

theorem two_shades : ∃ i j : Fin 8, shade i ≠ shade j := by decide
theorem shade_twice : ∀ i : Fin 8, ∃ j, j ≠ i ∧ shade j = shade i := by decide
theorem shade_pal : palette shade = Finset.univ := by unfold palette; decide
theorem shade_card : (palette shade).card = 2 := by rw [shade_pal]; rfl
theorem shade_rk0 : rk (palette shade) 0 = 1 := by rw [shade_pal]; unfold rk; decide
theorem shade_rk1 : rk (palette shade) 1 = 2 := by rw [shade_pal]; unfold rk; decide
theorem shade_mem (a : Fin 2) : a ∈ palette shade := by rw [shade_pal]; exact Finset.mem_univ a
theorem shade_foll : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → j ≠ 1 → shade j = 0 := by decide

theorem shade_row (X : ℝ) (j : Fin 8) : (shade j = 0 → rowOf shade X j = X - 3 / 2) ∧ (shade j = 1 → rowOf shade X j = X - 5 / 2) := by
  constructor <;> intro h
  · show row X (rk (palette shade) (shade j)) = _; rw [h, shade_rk0, r1]
  · show row X (rk (palette shade) (shade j)) = _; rw [h, shade_rk1, r2]

end colours

section eight

variable {b v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

/-! ## 2. The places that are not sound -/

/-- **The left leader at the distance `c₁`, at the height `1/2` or `-2/5`, with follower `2` at `0`**: not sound. -/
theorem blind_in (hc : Cells x (Equiv.refl _)) (h : x 0 = SevenLastManyRoot.pt (-(7 / 2)) c₁ y) (hy : y = 1 / 2 ∨ y = -(2 / 5)) (h2 : (x 2).2 = 0) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {S : GridView 2} (hV : Shows shade x j v S) : ¬ Sound 8 (palette shade) S := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨-, ⟨m4, -⟩, -⟩ := more
  have hl := sideL.leads hc
  have i2 : In (Equiv.refl (Fin 8)) (-(7 / 2)) 2 := sideL.mem.2 (.inr (.inl rfl))
  have mm := shown five8 hc hV i2.1 (by rcases hj with rfl | rfl <;> decide)
  rintro ⟨-, Y, hX⟩
  have neg : offs (-(7 / 2)) (x 0).1 < 0 := by rw [h, offs_pt sideL]; linarith
  obtain ⟨h1, h3⟩ := view_half sideL.sign.1 hl neg hV hX
  have yy : (x 0).2 = y := by rw [h]; rfl
  rw [yy, abs_le] at h1
  rcases h3 _ mm (foll_of five8 hc i2.1) with (h4 | h4) | h4
  · have h4 : (x 2).2 - v = Y := h4
    rw [h2] at h4
    rcases hy with rfl | rfl <;> linarith [h1.1, h1.2]
  · have h4 : (x 2).2 - v = row Y (rk (palette shade) (shade 2)) := h4
    rw [show shade 2 = 0 by decide, shade_rk0, r1, h2] at h4
    rcases hy with rfl | rfl <;> linarith [h1.1, h1.2]
  · have h5 := desc_sig five8 hc hl i2 hV rfl h4
    have h5 : ((x 0).1, (x 0).2 - v) = sig 8 (palette shade).card (-(7 / 2)) Y (colOf (Equiv.refl _) 2) (rk (palette shade) (shade 2)) := h5
    rw [show shade 2 = 0 by decide, shade_rk0, shade_card, (sg₂ sideL).1] at h5
    have h6 := congrArg Prod.fst h5
    have h6 : (x 0).1 = (SevenLastManyRoot.pt (-(7 / 2)) c₃ (Y - s₃)).1 := h6
    have h7 := offs_pt (u := c₃) (v := Y - s₃) sideL
    rw [← h6, h, offs_pt sideL] at h7
    linarith

/-- In a service the leader is at most `1/3` from the height. -/
theorem lead_abs {Y : ℝ} {j : Fin 8} {S : GridView 2} (hl : Leads x b l) (hV : Shows shade x j v S) (hX : InService 8 (palette shade) S Y) : |(x l).2 - v - Y| ≤ 1 / 3 := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  rcases hX.2.2 b hl.1 _ hcS hl.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
  · have h : (x l).2 - v = Y := congrArg Prod.snd h
    rw [h, sub_self, abs_zero]; norm_num
  · have e2 : (x l).2 - v - Y = s * ((sigOf 8 (palette shade) b Y q).2 - Y) := e2
    have e3 : (sigOf 8 (palette shade) b Y q).2 - Y = -(Real.sin (ang 8 (palette shade).card b q.1.1 (rk (palette shade) q.2)) / 3) := by unfold sigOf sig; ring
    rw [e2, e3, abs_mul, abs_of_nonneg s0, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.abs_sin_le_one (ang 8 (palette shade).card b q.1.1 (rk (palette shade) q.2))
    have h2 := abs_nonneg (Real.sin (ang 8 (palette shade).card b q.1.1 (rk (palette shade) q.2)))
    nlinarith

/-- **The left leader at the height `-2/5`, follower `1` at its target `-5/2` and follower `2` at `0`**: not sound. -/
theorem blind_late (hc : Cells x (Equiv.refl _)) (h : (x 0).2 = -(2 / 5)) (h1 : (x 1).2 = -(5 / 2)) (h2 : (x 2).2 = 0) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {S : GridView 2} (hV : Shows shade x j v S) : ¬ Sound 8 (palette shade) S := by
  have hl := sideL.leads hc
  have i1 : In (Equiv.refl (Fin 8)) (-(7 / 2)) 1 := sideL.mem.2 (.inl rfl)
  have i2 : In (Equiv.refl (Fin 8)) (-(7 / 2)) 2 := sideL.mem.2 (.inr (.inl rfl))
  have m1 := shown five8 hc hV i1.1 (by rcases hj with rfl | rfl <;> decide)
  have m2 := shown five8 hc hV i2.1 (by rcases hj with rfl | rfl <;> decide)
  have e1 : rk (palette shade) (shade 1) = 2 := by rw [show shade 1 = 1 by decide, shade_rk1]
  have e2 : rk (palette shade) (shade 2) = 1 := by rw [show shade 2 = 0 by decide, shade_rk0]
  rintro ⟨-, Y, hX | hX⟩
  · have h3 := abs_le.1 (lead_abs hl hV hX)
    rw [h] at h3
    rcases hX.2.1 _ m2 (foll_of five8 hc i2.1) with (h4 | h4) | ⟨-, -, -, ⟨-, h4⟩, -⟩
    · have h4 : (x 2).2 - v = Y := h4; rw [h2] at h4; linarith [h3.1, h3.2]
    · have h4 : (x 2).2 - v = row Y (rk (palette shade) (shade 2)) := h4
      rw [e2, r1, h2] at h4; linarith [h3.1, h3.2]
    · have h4 : (x 2).2 - v < Y := h4
      rw [h2] at h4; linarith [h3.1, h3.2]
  · have h3 : |(x 1).2 - v - row Y (rk (palette shade) (shade 1))| ≤ 1 / 4 := (hX.1 _ m1 (foll_of five8 hc i1.1)).1
    have h4 : |(x 2).2 - v - row Y (rk (palette shade) (shade 2))| ≤ 1 / 4 := (hX.1 _ m2 (foll_of five8 hc i2.1)).1
    rw [e1, r2, h1, abs_le] at h3
    rw [e2, r1, h2, abs_le] at h4
    linarith [h3.1, h3.2, h4.1, h4.2]

/-! ## 3. The states of the run -/

/-- The place of the left leader at the last step: on its base column, at the height `-2/5`. -/
abbrev corner : ℝ × ℝ := SevenLastManyRoot.pt (-(7 / 2)) 0 (-(2 / 5))

theorem corner_1 : corner.1 = -(7 / 2) := by unfold corner; rw [pt_L]; simp

/-- **The places of the last step**: the leaders on their base columns, follower `1` at `-5/4`, the five others at `0`. -/
abbrev late : Fin 8 → ℝ × ℝ := st corner BR (-(5 / 4)) 0 0 0 0 0
/-- **The targets before the last step**: `E` for the right leader and `-5/2` for follower `1`; the others rest. -/
abbrev aims (E : ℝ × ℝ) : Fin 8 → ℝ × ℝ := st corner E (-(5 / 2)) 0 0 0 0 0

theorem ends_corner : Ends corner BR := ⟨endL ⟨by norm_num, by norm_num⟩, ends_BR⟩
theorem late_cells : Cells late (Equiv.refl _) := cells_st ends_corner

/-- **The states up to the last step**; `E` is the target of the right leader after its look.  First the left leader is strictly inside, and its place or its target is at the distance `c₁` and at `1/2` or `-2/5`; then the state of
the last step. -/
inductive Now (E : ℝ × ℝ) : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop
  | inn {L L' R' : ℝ × ℝ} {y h₁ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ} (hL : InL L) (hp : L = SevenLastManyRoot.pt (-(7 / 2)) c₁ y ∨ L' = SevenLastManyRoot.pt (-(7 / 2)) c₁ y) (hy : y = 1 / 2 ∨ y = -(2 / 5))
      (hR : R' = BR ∨ R' = E) : Now E (st L BR h₁ 0 h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' h₆')
  | last : Now E (late, aims E)

variable {E : ℝ × ℝ} {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)}

theorem ends_in {L : ℝ × ℝ} (h : InL L) : Ends L BR := ⟨⟨by linarith [h.1], h.2⟩, ends_BR⟩

theorem now_side (h : Now E q) : Cells q.1 (Equiv.refl _) ∧ (offs (-(7 / 2)) (q.1 0).1 < 0 ∨ q = (late, aims E)) := by
  rcases h with ⟨hL, -, -, -⟩ | _
  · exact ⟨cells_st (ends_in hL), .inl (by rw [offs_l]; exact neg_lt_zero.2 (neg_lt_iff_pos_add.1 hL.1))⟩
  · exact ⟨late_cells, .inr rfl⟩

theorem now_quiet (h : Now E q) : ((q.1 0).1 = -(7 / 2) → q = (late, aims E)) ∧ (q.2 7 = q.1 7 ∨ q.2 7 = E) := by
  rcases h with ⟨hL, -, -, hR⟩ | _
  · exact ⟨fun h => absurd h hL.1.ne', hR⟩
  · exact ⟨fun _ => rfl, .inr rfl⟩

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 shade_twice δ x₀ h₀} {t : ℕ}

/-- A clean state is sound at every mixture of places and targets. -/
theorem not_clean {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 2), Shows shade z 0 0 S → ¬ Sound 8 (palette shade) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) shade := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨shade j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

/-- One robot at its target, the others at their places. -/
theorem mix_one {x y : Fin 8 → ℝ × ℝ} (k i : Fin 8) : partWay (x i) (y i) (if i = k then 1 else 0) = Function.update x k (y k) i := by
  by_cases h : i = k
  · subst h; rw [ite_eq_left rfl, Function.update_self, part_one]
  · rw [ite_eq_right h, Function.update_of_ne h, part_zero]

theorem one_unit (k i : Fin 8) : (0 : ℝ) ≤ (if i = k then 1 else 0) ∧ (if i = k then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num

/-- **No state of the run is over.** -/
theorem now_open (h : Now E (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨hc, hs⟩ := now_side h
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := hc
  have l0 := sideL.leads hc
  have o0 : offs (-(7 / 2)) (plc r 1 0 t 0).1 ≤ 0 := by
    rcases hs with h | h
    · exact h.le
    · have : plc r 1 0 t = late := congrArg Prod.fst h
      rw [this]; show offs _ corner.1 ≤ 0; rw [offs_pt sideL, neg_zero]
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with @⟨L, L', R', y, h₁, h₃, h₄, h₅, h₆, h₁', h₂', h₃', h₄', h₅', h₆', hL, hp, hy, hR⟩ | _
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      rcases hp with hp | hp
      · exact not_clean ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _)
          (fun S hV => blind_in (cells_st (ends_in hL)) hp hy rfl (.inl rfl) hV) hC
      · refine not_clean ex ey (fun i => if i = 0 then 1 else 0) (one_unit 0) (mix_one 0) (fun S hV => ?_) hC
        have hV : Shows shade (Function.update (st L BR h₁ 0 h₃ h₄ h₅ h₆) 0 L') 0 0 S := hV
        rw [(upd _ 0).1.1] at hV
        exact blind_in (cells_st ⟨by rw [hp]; exact endL in_c.1, ends_BR⟩) hp hy rfl (.inl rfl) hV
    · refine not_clean (congrArg Prod.fst e) (congrArg Prod.snd e) (fun i => if i = 1 then 1 else 0) (one_unit 1) (mix_one 1) (fun S hV => ?_) hC
      have hV : Shows shade (Function.update late 1 (-(5 / 2), -(5 / 2))) 0 0 S := hV
      rw [(upd (0, 0) _).2.1.1] at hV
      exact blind_late (cells_st ends_corner) rfl rfl rfl (.inl rfl) hV
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    linarith
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases hs with h1 | h
    · exact absurd (hA.2.1 _ _ l0).1.1 (not_le.2 h1)
    · have ex : plc r 1 0 t = late := congrArg Prod.fst h
      obtain ⟨b, l, hl, hne⟩ := hA.2.2
      rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ex] at hne
      · exact hne rfl
      · exact hne corner_1

/-- **There is no last step in these states.** -/
theorem no_last (hE : E.1 ≠ 7 / 2) (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (h : Now E (plc r 1 0 t, tgt r 1 0 t))
    (h' : Now E (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := (now_side h).1
  have home : ∀ i, r.Looks t i → (plc r 1 0 t 0).1 = -(7 / 2) → tgt r 1 0 (t + 1) i = plc r 1 0 t i := fun i hl h0 => by
    obtain ⟨a1, a2⟩ := hr i hl
    have e1 : tgt r 1 0 t = aims E := congrArg Prod.snd ((now_quiet h).1 h0)
    have e2 : tgt r 1 0 (t + 1) = aims E := congrArg Prod.snd ((now_quiet h').1 (by rw [← h0]; exact congrArg (fun z => (z 0).1) a1))
    rw [e2, ← e1]; exact a2
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · exact hne (home g hl (hall _ _ (sideL.leads hc)))
  · rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have k := (now_quiet h').2
      simp only at k
      rw [(hr 7 hl).1] at k
      rcases k with k | k
      · exact hne k
      · rw [k] at ht; exact hE ht
    · exact hne (home 0 hl hb)

end run

/-! ## 4. The looks of the run -/

/-- The destination of the look of `i` at the places `x` is `d`. -/
def Dest (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) shade i Q → GridStep 1 8 (palette shade) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- There is a unique destination, in the cell of the robot. -/
theorem dest_ex (hc : Cells x (Equiv.refl _)) (i : Fin 8) : ∃ d : ℝ × ℝ, Dest x i d ∧ FCol 8 (i : ℕ) d.1 ∧ Turn shade x i 1 d := by
  have hQ : Sight (lower (x i).2 x) shade i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, shade j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  have hd : FCol 8 (i : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF (hc i) h₀
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, hd, ⟨_, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, (part_one _ _).symm, .inl rfl⟩⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-- **A leader whose view is not sound breaks**, while the left leader is strictly inside: down if all followers are at `0`, level outwards if one is more than `3/4` below. -/
theorem look_break (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (near : ∀ b j, Leads x b j → Near (x j).1 b) (inside : offs (-(7 / 2)) (x 0).1 < 0)
    (on : offs b (x l).1 ≤ 0) (blind : ∀ (v : ℝ) (W : GridView 2), Shows shade x l v W → ¬ Sound 8 (palette shade) W) :
    ((∀ j, Fol (Equiv.refl _) j → (x j).2 = 0) → -1 < (x l).2 ∧ (x l).2 ≤ 3 / 4 → Dest x l ((x l).1, -6)) ∧
      ((∃ j, Fol (Equiv.refl _) j ∧ (x j).2 + 3 / 4 < (x l).2) → Dest x l (SevenLastManyRoot.pt b (-(1 / 2)) (x l).2)) := by
  have hl := S.leads hc
  have nl := no_fol0 S.ne.2
  have κ2 : (((palette shade).card : ℕ) : ℝ) = 2 := by rw [shade_card]; norm_num
  have key : ∀ Q s, Sight (lower (x l).2 x) shade l Q → GridStep 1 8 (palette shade) Q (x l).1 s →
      ∃ w, (∃ j, Fol (Equiv.refl _) j ∧ w = (x j).2 - (x l).2) ∧ (∀ j, Fol (Equiv.refl _) j → w ≤ (x j).2 - (x l).2) ∧ BreakAt 1 8 (palette shade).card Q b (x l).1 w s := fun Q s hQ hs => by
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · exact absurd (((homeAt_iff hv).1 h).2.1 _ _ (sideL.leads hc)).1.1 (not_le.2 inside)
    · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
      linarith
    · exact absurd hl.2 (h' _ hl.1)
    obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
    · exact absurd hS (blind _ _ (shows_lead hQ k))
    have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact near b' j ⟨hb', hw⟩
    rw [hT] at hq hw
    refine ⟨w, ?_, fun j hj => ?_, hB⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      have hqw : (x j).2 - (x l).2 = w := hqw
      exact ⟨j, fun hb => hqf _ hb (near _ j ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩)), hqw.symm⟩
    · exact hw _ (hQ.mem (j := j) fun e => nl (e ▸ hj)) (foll_of five8 hc hj)
  constructor
  · rintro flat ⟨hy0, hy⟩ Q s hQ hs
    obtain ⟨w, ⟨j, hj, e⟩, -, hB⟩ := key Q s hQ hs
    rw [flat j hj, zero_sub] at e
    unfold BreakAt at hB
    rw [κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨-, h2⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · rw [e] at h2; linarith
    · exfalso; rw [e] at h2; linarith
    · refine Prod.ext rfl ?_
      show w - 2 * 2 - 2 + (x l).2 = -6
      rw [e]; ring
  · rintro ⟨j, hj, e0⟩ Q s hQ hs
    obtain ⟨w, -, hw, hB⟩ := key Q s hQ hs
    have hw := hw j hj
    unfold BreakAt at hB
    rw [κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
    · linarith
    · linarith
    · unfold outward
      rw [ite_eq_right S.sign.1]
      exact Prod.ext (by show b + Real.sign b / 2 = b - Real.sign b * -(1 / 2); ring) (zero_add _)
    · exact absurd ⟨by linarith, by linarith⟩ h2

/-- The left leader on the signal point of follower `1` for its true colour, all followers at `0`. -/
abbrev ready : Fin 8 → ℝ × ℝ := st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 0 0 0

theorem ready_cells : Cells ready (Equiv.refl _) := cells_st ⟨endL in_c.1, ends_BR⟩

/-- **These are places of a service** under `0`, for the true colours. -/
theorem ready_post : Post (Equiv.refl _) shade shade 0 ready := by
  have T : Post (Equiv.refl _) SevenLastManyRoot.hue shade 0 ready := post_mk ready_cells ⟨1, 2, by decide, by decide, by decide⟩ (served_1 sideL (by decide) rfl rfl rfl rfl)
    ⟨6, 0, le_rfl, zero_le_one, .inl rfl, by unfold onWay; exact Prod.ext (by show (7 / 2 : ℝ) = _; simp) (by show (0 : ℝ) = _; simp), fun h => absurd rfl h, fun h => absurd h (by decide), .inl rfl, .inl rfl, .inl rfl⟩
  have e : palette SevenLastManyRoot.hue = palette shade := by rw [shade_pal, SevenLastManyRoot.pal]
  obtain ⟨a1, a2, a3, a4⟩ := T
  rw [e] at a2 a4
  exact ⟨a1, a2, a3, a4⟩

theorem ready_team : Team ready shade (Equiv.refl _) := ready_post.team five8 odd8 two_shades shade_twice

/-- **Follower `1` obeys**: it goes to its true row `-5/2`. -/
theorem look_one : Dest ready 1 (-(5 / 2), -(5 / 2)) := fun Q s hQ hG => by
  have hc := ready_cells
  have T := ready_post
  have H : SevenPoor.Called (Equiv.refl _) shade ready (-(7 / 2)) 1 0 2 := by
    refine ⟨baseL, sideL.mem.2 (.inl rfl), by norm_num, by rw [shade_card], ⟨0, sideL.leads hc, ?_⟩, fun g _ hb => ?_⟩
    · rw [shade_card, (sg₁ sideL).2, zero_sub]; rfl
    · obtain ⟨-, -, -, -, -, -, -, -, -, h5⟩ := T.lead _ baseL
      exact h5 g hb
  rw [called_step five8 odd8 hc H (by rw [r2]; show (0 : ℝ) - 5 / 2 ≤ 0; norm_num) (by show (0 : ℝ) ≤ 0; exact le_rfl) hQ (T.gate five8 odd8 (fun _ _ => rfl) hQ) hG, r2]
  exact Prod.ext rfl (by show (0 : ℝ) - 5 / 2 - 0 + 0 = _; norm_num)

/-- The signal point of follower `6` under `0`: the target of the right leader in the first run. -/
abbrev inward : ℝ × ℝ := SevenLastManyRoot.pt (7 / 2) c₀ (-s₀)
/-- The waiting distance outside, at the height `0`: the target of the right leader in the second run. -/
abbrev away : ℝ × ℝ := SevenLastManyRoot.pt (7 / 2) (-(1 / 2)) 0

/-- **The right leader, at its base on the height `0`, starts to call follower `6`**, the nearest one of its half. -/
theorem look_inward : Dest ready 7 inward := fun Q s hQ hG => by
  obtain ⟨-, c0, c1⟩ := nums
  have hc := ready_cells
  have T := ready_post
  have tm := ready_team
  have hl := sideR.leads hc
  have hv := view_pts hQ
  have o0 : offs (-(7 / 2)) (ready 0).1 < 0 := by show offs _ (SevenLastManyRoot.pt _ _ _).1 < 0; rw [offs_pt sideL]; linarith
  have o7 : offs (7 / 2) (ready 7).1 = 0 := by rw [offs_r]; show (7 / 2 : ℝ) - 7 / 2 = 0; norm_num
  have hu : Service.UnitDest shade ready 7 (s.1, s.2 + (ready 7).2) := by
    refine ⟨Q, 1, s, .inl rfl, hQ, ?_, rfl⟩
    rcases hG with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · exact absurd (((homeAt_iff hv).1 h).2.1 _ _ (sideL.leads hc)).1.1 (not_le.2 o0)
    · have := (((waitAt_iff hv).1 h).1 _ _ hl).1; linarith
    · exact absurd hl.2 (h' _ hl.1)
    · rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
      · exact .inr ⟨fun hu => hu _ hl.1 hl.2, b₁, hb₁, hw₁, ht⟩
      · exact absurd ⟨shade 7, mem_palette shade 7, T.lead_sound five8 odd8 hl hQ _⟩ hno
  have i6 : In (Equiv.refl (Fin 8)) (7 / 2) 6 := sideR.mem.2 (.inl rfl)
  have e6 : rowOf shade 0 6 = -(3 / 2) := by rw [(shade_row 0 6).1 (by decide)]; norm_num
  have o6 : Service.OffRow shade ready 0 6 := ⟨(at_f hc i6).1, by rw [e6]; show (0 : ℝ) ≠ _; norm_num⟩
  have sg : ∀ k : Fin 8, In (Equiv.refl (Fin 8)) (7 / 2) k → signalFor shade ready (7 / 2) 0 k = sig 8 2 (7 / 2) 0 (colOf (Equiv.refl _) k) 1 := fun k hk => by
    unfold signalFor
    rw [at_col five8 hc hk.1, shade_card, shade_foll (fol8.1 hk.1) (by rintro rfl; have := sideR.mem.1 hk; revert this; decide), shade_rk0]
  have half : ∀ {k : Fin 8}, Foll 8 (ready k).1 → Own (7 / 2) (ready k).1 → In (Equiv.refl (Fin 8)) (7 / 2) k := fun hf ho => in_of sideR hc hl near_BR hf ho
  have ang0 : ∀ k : Fin 8, In (Equiv.refl (Fin 8)) (7 / 2) k → (signalFor shade ready (7 / 2) 0 k).1 ≠ 7 / 2 := fun k hk h => by
    have h1 := (SevenRowGroups.sig_point (Ξ := 0) (κ := 2) (k := 1) five8 odd8 baseR (on_col k) hk.2 (SevenRowGroups.foll_far hk.1 baseR) le_rfl (by norm_num)).1
    rw [← sg k hk, h, offs_base (by norm_num)] at h1
    exact lt_irrefl _ h1
  rcases Service.serve_dest_lead tm (T.serve five8 odd8 tm) ⟨6, o6⟩ hl hu with ⟨-, ⟨g, hg⟩ | hno⟩ | ⟨f, hf, ho, s', s0, s1, ex, ⟨ht, hof, hmin⟩ | ⟨-, h0, -⟩⟩
  · exact absurd (congrArg Prod.fst hg.2.2.2.2).symm (ang0 g (half hg.1 hg.2.1))
  · exact absurd (at_f hc i6).2 (hno 6 o6)
  · have hfi := half hf ho
    have es : s' = 0 := by
      have h1 : (7 / 2 : ℝ) = 7 / 2 + s' * ((signalFor shade ready (7 / 2) 0 f).1 - 7 / 2) := congrArg Prod.fst ex
      exact (mul_eq_zero.1 (by linarith : s' * ((signalFor shade ready (7 / 2) 0 f).1 - 7 / 2) = 0)).resolve_right (sub_ne_zero.2 (ang0 f hfi))
    have h6 := hmin es 6 o6 (at_f hc i6).2
    have : f = 6 := by
      rcases sideR.mem.1 hfi with rfl | rfl | rfl
      · rfl
      · have h6 : |(3 / 2 : ℝ) - 7 / 2| ≤ |(5 / 2 : ℝ) - 7 / 2| := h6
        rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)] at h6; norm_num at h6
      · have h6 : |(1 / 2 : ℝ) - 7 / 2| ≤ |(5 / 2 : ℝ) - 7 / 2| := h6
        rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)] at h6; norm_num at h6
    subst this
    rw [ht, sg 6 i6, (sg₁ sideR).1, zero_sub]
  · have hfi := half hf ho
    have h1 : (7 / 2 : ℝ) = 7 / 2 + s' * ((signalFor shade ready (7 / 2) 0 f).1 - 7 / 2) := congrArg Prod.fst ex
    exact absurd ((mul_eq_zero.1 (by linarith : s' * ((signalFor shade ready (7 / 2) 0 f).1 - 7 / 2) = 0)).resolve_right (sub_ne_zero.2 (ang0 f hfi))) h0.ne'

theorem near_st {L : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ : ℝ} (hL : Near L.1 (-(7 / 2))) (hc : Cells (st L BR h₁ h₂ h₃ h₄ h₅ h₆) (Equiv.refl _)) :
    ∀ b j, Leads (st L BR h₁ h₂ h₃ h₄ h₅ h₆) b j → Near (st L BR h₁ h₂ h₃ h₄ h₅ h₆ j).1 b := fun b j hl => by
  rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [near_BR, hL]

/-- The left leader breaks at the start: it goes down. -/
theorem look_start : Dest (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (1 / 2)) BR 0 0 0 0 0 0) 0 (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-6)) := by
  obtain ⟨-, c0, c1⟩ := nums
  have hc : Cells (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (1 / 2)) BR 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, ends_BR⟩
  have on : offs (-(7 / 2)) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (1 / 2)) BR 0 0 0 0 0 0 0).1 < 0 := by show offs _ (SevenLastManyRoot.pt _ _ _).1 < 0; rw [offs_pt sideL]; linarith
  refine (look_break sideL hc (near_st (near_L ⟨by linarith, c1⟩) hc) on on.le fun v W hV => blind_in hc rfl (.inl rfl) rfl (.inl rfl) hV).1 (fun j hj => ?_) ⟨?_, ?_⟩
  · have := fol8.1 hj
    fin_cases j <;> first | rfl | exact absurd rfl this.1
  · show (-1 : ℝ) < 1 / 2; norm_num
  · show (1 / 2 : ℝ) ≤ 3 / 4; norm_num

/-- The places at which follower `1` is on its way and the left leader is inside, at `-2/5`. -/
abbrev deep : Fin 8 → ℝ × ℝ := st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR (-(5 / 4)) 0 0 0 0 0

theorem deep_break (S : Side b l f₁ f₂ f₃) (on : offs b (deep l).1 ≤ 0) (hl : -(1 / 2) < (deep l).2) : Dest deep l (SevenLastManyRoot.pt b (-(1 / 2)) (deep l).2) := by
  obtain ⟨-, c0, c1⟩ := nums
  have hc : Cells deep (Equiv.refl _) := cells_st ⟨endL in_c.1, ends_BR⟩
  refine (look_break S hc (near_st (near_L ⟨by linarith, c1⟩) hc) (by show offs _ (SevenLastManyRoot.pt _ _ _).1 < 0; rw [offs_pt sideL]; linarith) on
    fun v W hV => blind_in hc rfl (.inr rfl) rfl S.ne.2 hV).2 ⟨1, fol8.2 (by decide), ?_⟩
  show (-(5 / 4) : ℝ) + 3 / 4 < _
  linarith

/-- The left leader goes level outwards. -/
theorem look_out : Dest deep 0 (SevenLastManyRoot.pt (-(7 / 2)) (-(1 / 2)) (-(2 / 5))) := by
  obtain ⟨-, c0, c1⟩ := nums
  exact deep_break sideL (by show offs _ (SevenLastManyRoot.pt _ _ _).1 ≤ 0; rw [offs_pt sideL]; linarith) (by show (-(1 / 2) : ℝ) < -(2 / 5); norm_num)

/-- The right leader goes level outwards. -/
theorem look_away : Dest deep 7 away :=
  deep_break sideR (by rw [offs_r]; show (7 / 2 : ℝ) - 7 / 2 ≤ 0; norm_num) (by show (-(1 / 2) : ℝ) < 0; norm_num)

end eight

section eight

variable {E : ℝ × ℝ}

/-! ## 5. The state of the last step -/

theorem late_near : ∀ b j, Leads late b j → Near (late j).1 b :=
  near_st (by rw [corner_1]; unfold Near; norm_num) late_cells

theorem late_team : Team late shade (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, two_shades, shade_twice⟩
  rcases late_cells j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, late_near _ j ⟨hb, hw⟩⟩
  · exact .inr h

theorem late_foll {j : Fin 8} (h : Foll 8 (late j).1) : j ≠ 0 ∧ j ≠ 7 := fol8.1 fun hb => late_team.not_foll ((Settle.lead_iff five8 late_cells).2 ⟨hb, rfl⟩) h
theorem late_inner {j : Fin 8} : Inner 8 (late j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 late_cells).symm.trans fol8

theorem late_home {β : ℝ} {p : Fin 8} (hp : Leads late β p) : (late p).1 = β := by
  rcases lead_or late_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, corner_1]

/-- **The followers at the last step**, under the height `3/2`: follower `1` is `1/4` below its row and its target `3/2` below; the others have colour `0` and rest on their rows, at `0`. -/
theorem late_gaps (E : ℝ × ℝ) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : (j = 1 ∧ gap shade late (3 / 2) j = -(1 / 4) ∧ gap shade (aims E) (3 / 2) j = -(3 / 2)) ∨
    (j ≠ 1 ∧ shade j = 0 ∧ gap shade late (3 / 2) j = 0 ∧ gap shade (aims E) (3 / 2) j = 0 ∧ rowOf shade (3 / 2) j = 0 ∧ (late j).2 = 0 ∧ (aims E j).2 = 0) := by
  by_cases h : j = 1
  · subst h
    have e := (shade_row (3 / 2) 1).2 (by decide)
    refine .inl ⟨rfl, ?_, ?_⟩ <;> unfold gap <;> rw [e]
    · show (-(5 / 4) : ℝ) - _ = _; norm_num
    · show (-(5 / 2) : ℝ) - _ = _; norm_num
  · have h0 := shade_foll hj h
    have e : rowOf shade (3 / 2) j = 0 := by rw [(shade_row (3 / 2) j).1 h0]; norm_num
    have e1 : (late j).2 = 0 ∧ (aims E j).2 = 0 := by
      fin_cases j <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hj.1 | exact absurd rfl hj.2 | exact absurd rfl h
    exact .inr ⟨h, h0, by unfold gap; rw [e, e1.1, sub_zero], by unfold gap; rw [e, e1.2, sub_zero], e, e1⟩

/-- **The height `3/2` is read at the last step** in the final phase: follower `1` calls the left leader, which is on the way down to its row. -/
theorem late_final : InFinal 8 (palette shade) (seenBy shade late 0 1) (3 / 2) := by
  have hB : ∀ q ∈ seenBy shade late 0 1, ∃ j, q = (late j, shade j) := fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨j, Prod.ext rfl ?_⟩
    show (if j = 0 then (1 : Fin 2) else shade j) = shade j
    split_ifs with h
    · rw [h]; decide
    · rfl
  have hA : ∀ j, (late j, shade j) ∈ seenBy shade late 0 1 := fun j => by
    refine Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext rfl ?_⟩
    show (if j = 0 then (1 : Fin 2) else shade j) = shade j
    split_ifs with h
    · rw [h]; decide
    · rfl
  have ho : ∀ j, off (palette shade) (3 / 2) (late j, shade j) = gap shade late (3 / 2) j := fun _ => rfl
  have f1 : Foll 8 (late 1).1 := foll_of five8 late_cells (fol8.2 (by decide))
  have f2 : Foll 8 (late 2).1 := foll_of five8 late_cells (fol8.2 (by decide))
  have g1 : gap shade late (3 / 2) 1 = -(1 / 4) := by
    rcases late_gaps BR (j := 1) (by decide) with h | h
    exacts [h.2.1, absurd rfl h.1]
  have own1 : Own (-(7 / 2)) (late 1).1 := by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
  have call : Calls 8 (palette shade) (seenBy shade late 0 1) (3 / 2) (late 1, shade 1) (-(7 / 2)) := by
    refine ⟨baseL, fun q hq hf hcol => ?_, .inl ⟨by rw [ho, g1]; norm_num, own1⟩⟩
    obtain ⟨j, rfl⟩ := hB q hq
    have hcol : shade j = shade 1 := hcol
    rcases late_gaps BR (late_foll hf) with h | h
    · rw [h.1]
    · rw [h.2.1] at hcol; exact absurd hcol (by decide)
  have pl7 : Placed 8 (palette shade) (seenBy shade late 0 1) (7 / 2) (3 / 2) (late 7, shade 7) := by
    refine ⟨⟨_, hA 2, f2, by decide⟩, rfl, ?_⟩
    show (0 : ℝ) = row (3 / 2) (rk (palette shade) (shade 7))
    rw [show shade 7 = 0 by decide, shade_rk0, r1]; norm_num
  have lead : ∀ {b j}, Base 8 b → Wide (late j).1 b → (b = 7 / 2 ∧ j = 7) ∨ (b = -(7 / 2) ∧ j = 0) := fun hb hw => lead_or late_cells ⟨hb, hw⟩
  refine ⟨fun q hq hf => ?_, fun b hb l hl hw => ?_⟩
  · obtain ⟨j, rfl⟩ := hB q hq
    rw [ho]
    rcases late_gaps BR (late_foll hf) with ⟨rfl, h, -⟩ | h
    · refine ⟨by rw [h, abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨fun q' hq' hf' hne => ?_, ⟨_, _, hA 0, (sideL.leads late_cells).2, by decide, call⟩, fun b hb l hl hw => ?_⟩⟩
      · obtain ⟨k, rfl⟩ := hB q' hq'
        rw [ho] at hne
        rcases late_gaps BR (late_foll hf') with ⟨rfl, -⟩ | h'
        · rfl
        · exact absurd h'.2.2.1 hne
      · obtain ⟨k, rfl⟩ := hB l hl
        rcases lead hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h' => by rw [ho, h] at h'; norm_num at h', fun _ => pl7, fun h' => absurd h' (by show ¬ shade 1 < shade 7; decide)⟩
        · exact ⟨fun h' => by rw [ho, h] at h'; norm_num at h', fun h' => absurd h' (by show ¬ shade 0 < shade 1; decide), fun h' => absurd h' (by show ¬ shade 1 < shade 0; decide)⟩
    · rw [h.2.2.1, abs_zero]; exact ⟨by norm_num, fun h' => absurd rfl h'⟩
  · obtain ⟨k, rfl⟩ := hB l hl
    rcases lead hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl pl7
    · refine .inr (.inr (.inl ⟨corner_1, ?_, ?_, _, hA 1, f1, by decide, call, by rw [ho, g1, abs_neg, abs_of_pos (by norm_num)]⟩))
      · show row (3 / 2) (rk (palette shade) (shade 0)) ≤ -(2 / 5)
        rw [show shade 0 = 1 by decide, shade_rk1, r2]; norm_num
      · show (-(2 / 5) : ℝ) ≤ 3 / 2; norm_num

/-- The left leader has a sound view at the last step. -/
theorem late_snd : Snd shade late 0 := by
  refine ⟨1, shade_mem 1, fun b hb q hq hw => ?_, 3 / 2, .inr late_final⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  have hl : Leads late b j := ⟨hb, hw⟩
  refine ⟨late_near b j hl, ?_⟩
  show ¬ Outside b (late j).1
  have h0 := ne_zero five8 odd8 hb
  rw [late_home hl]
  unfold Outside
  rw [ite_eq_right h0, sub_self, mul_zero]
  exact lt_irrefl _

/-- **The look of the last step**: the left leader goes down to its row `-1`. -/
theorem look_last : Dest late 0 (-(7 / 2), -1) := by
  have hc := late_cells
  have hl := sideL.leads hc
  obtain ⟨d, h1, -, hT⟩ := dest_ex hc 0
  have o0 : offs (-(7 / 2)) (late 0).1 = 0 := by show offs _ (SevenLastManyRoot.pt _ _ _).1 = 0; rw [offs_pt sideL, neg_zero]
  have hW : ¬ ∃ H, WaitX late H := fun ⟨H, h⟩ => by have := (h.1 _ _ hl).1; rw [o0] at this; norm_num at this
  have hH : ¬ ∃ H, HomeX late H := fun ⟨H, h⟩ => by obtain ⟨b, j, hj, hne⟩ := h.2.2; exact hne (late_home hj)
  have full1 : SevenSeenOver.Full shade late (-(7 / 2)) (3 / 2) 1 := .inl ⟨by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num, by
    rcases late_gaps BR (j := 1) (by decide) with h | h
    exacts [h.2.1, absurd rfl h.1]⟩
  have f1 : Foll 8 (late 1).1 := foll_of five8 hc (fol8.2 (by decide))
  have f2 : Foll 8 (late 2).1 := foll_of five8 hc (fol8.2 (by decide))
  have g2 : gap shade late (3 / 2) 2 = 0 := by
    rcases late_gaps BR (j := 2) (by decide) with h | h
    exacts [absurd h.1 (by decide), h.2.2.1]
  obtain ⟨zt, β, b0, b1, ez, hd, hzt⟩ := SevenSeenOver.lead_go late_team odd8 hl hT hH hW (fun b j hj => by
    rw [late_home hj]; unfold Outside; rw [ite_eq_right (ne_zero five8 odd8 hj.1), sub_self, mul_zero]; exact lt_irrefl _) (shade_mem 1) late_final ⟨2, f2, g2⟩
  have e : zt = (-(7 / 2), -1) := by
    rcases hzt with ⟨h | ⟨b', l', hl', hb', h⟩, -⟩ | ⟨-, h1, ⟨f, hf, hF, h⟩ | ⟨h, -⟩⟩
    · exact absurd corner_1 h
    · rcases lead_or hc hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (by decide : shade 2 = shade 7) (h 2 f2)
      · exact absurd rfl hb'
    · have : f = 1 := by
        rcases late_gaps BR (late_foll hf) with h' | h'
        · exact h'.1
        · rcases hF with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h'.2.2.1] at h2 <;> norm_num at h2
      subst this
      refine Prod.ext h1 ?_
      rw [h, (shade_row (3 / 2) 1).2 (by decide)]; norm_num
    · exact absurd ⟨1, f1, full1⟩ h
  have eβ : β = 1 := by
    refine hd.resolve_right fun h' => ?_
    rw [ez, e] at h'
    have e0 : late 0 = (-(7 / 2), -(2 / 5)) := Prod.ext corner_1 rfl
    rw [e0] at h'
    unfold Service.sqDist partWay at h'
    simp only at h'
    have : β ^ 2 ≤ 1 := pow_le_one₀ b0 b1
    nlinarith
  rw [ez, eβ, part_one, e] at h1
  exact h1

end eight

section eight

variable {E : ℝ × ℝ} {δ : ℝ} {x x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

/-! ## 6. The run -/

/-- The start: all robots idle, the left leader strictly inside, `1/2` above the followers; the right leader on its base point. -/
abbrev first : Fin 8 → ℝ × ℝ := st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (1 / 2)) BR 0 0 0 0 0 0

theorem first_cells : Cells first (Equiv.refl _) := cells_st ⟨endL in_c.1, ends_BR⟩

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `Now`. -/
def Comes (E : ℝ × ℝ) (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 shade_twice δ first first_cells) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Now E (vis (r.state s))) ∧ Norm shade (r.state N) x y

theorem Comes.move {p g : ℝ × ℝ} (a : Comes E δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (hc : Cells x' (Equiv.refl _)) (h1 : Now E (x', y)) : Comes E δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : Now E (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', X, m'⟩ := move_ext (O := Now E) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [X.old s h]; exact ok s h) fun h => X.ok s h hs, m'⟩

theorem Comes.look {p : ℝ × ℝ} (a : Comes E δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Dest x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Now E (x, y')) : Comes E δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : Now E (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', X, m', -⟩ := look_ext (O := Now E) odd8 two_shades g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [X.old s h]; exact ok s h) fun h => X.ok s h hs, m'⟩

theorem inside (v : ℝ) : InL (SevenLastManyRoot.pt (-(7 / 2)) c₁ v) := inL_pt (by linarith [nums.2.1]) nums.2.2

theorem Comes.zero (E : ℝ × ℝ) (δ : ℝ) : Comes E δ first first := by
  obtain ⟨r, g, m⟩ := init five8 shade_twice δ first first_cells
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact .inn (inside _) (.inl rfl) (.inl rfl) (.inl rfl), m⟩

theorem cells_in {v h₁ : ℝ} {R : ℝ × ℝ} (hR : 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4) : Cells (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ v) R h₁ 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, hR⟩

/-- The left leader dives and comes to the signal point of follower `1`. -/
theorem to_ready (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : Comes E δ ready (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR 0 0 0 0 0 0) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have a1 : Comes E δ first (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR 0 0 0 0 0 0) :=
    (Comes.zero E δ).look 0 st_ends.1 st_ends.1 look_start (cell_l (endL in_c.1)) (wv' hδ (by norm_num) (by linarith) (by norm_num)) (upd _ 0).1.1 (cells_in ends_BR)
      (.inn (inside _) (.inl rfl) (.inl rfl) (.inl rfl))
  exact a1.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 ready_cells (.inn (inside _) (.inr rfl) (.inr rfl) (.inl rfl))

/-- Follower `1` is called, and both go on; the right leader has the target `R`. -/
theorem to_deep {R : ℝ × ℝ} (hR : R = BR ∨ R = E) (cR : 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4) (a : Comes E δ ready (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) R 0 0 0 0 0 0)) :
    Comes E δ deep (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) R (-(5 / 2)) 0 0 0 0 0) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have a1 : Comes E δ ready (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) R (-(5 / 2)) 0 0 0 0 0) :=
    a.look 1 st_foll.1.1 st_foll.1.1 look_one (cell_1 _) (full' δ _ _) (upd (0, 0) _).2.1.1 (cells_in cR) (.inn (inside _) (.inr rfl) (.inr rfl) hR)
  have a2 : Comes E δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR 0 0 0 0 0 0) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) R (-(5 / 2)) 0 0 0 0 0) :=
    a1.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_in ends_BR) (.inn (inside _) (.inr rfl) (.inr rfl) hR)
  refine a2.move 1 (z := (-(5 / 2), -(5 / 4))) st_foll.1.1 st_foll.1.1 ?_ (upd (0, 0) _).2.1.1 (cells_in ends_BR) (.inn (inside _) (.inr rfl) (.inr rfl) hR)
  obtain ⟨β, b0, b1, e⟩ := frac (v := 0) (v' := -(5 / 4)) (w := -(5 / 2)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨β, b0, b1, by rw [way_f, e]⟩

/-- The left leader goes level to its base column. -/
theorem to_late (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (cE : 7 / 2 - 1 / 3 < E.1 ∧ E.1 ≤ 4) (a : Comes E δ deep (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) E (-(5 / 2)) 0 0 0 0 0)) :
    Comes E δ late (aims E) := by
  obtain ⟨-, c0, c1⟩ := nums
  have a1 : Comes E δ deep (aims E) :=
    a.look 0 st_ends.1 st_ends.1 look_out (cell_l (endL ⟨le_rfl, by norm_num⟩)) (wh' sideL hδ (by norm_num) (by linarith) (by linarith)) (upd _ 0).1.1
      (cells_st ⟨ends_corner.1, cE⟩) (.inn (inside _) (.inl rfl) (.inr rfl) (.inr rfl))
  exact a1.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 late_cells .last

theorem cell_inward : 7 / 2 - 1 / 3 < inward.1 ∧ inward.1 ≤ 4 := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3⟩, -, -, n0, -⟩ := more
  have : c₀ < 1 / 3 := by nlinarith
  exact endR ⟨by linarith, this⟩

theorem cell_away : 7 / 2 - 1 / 3 < away.1 ∧ away.1 ≤ 4 := endR ⟨le_rfl, by norm_num⟩

theorem comes_inward (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : Comes inward δ late (aims inward) :=
  to_late hδ hδ' cell_inward <| to_deep (.inr rfl) cell_inward <|
    (to_ready hδ hδ').look 7 st_ends.2 st_ends.2 look_inward (cell_r cell_inward) (full' δ _ _) (upd _ 0).1.2 (cells_in cell_inward) (.inn (inside _) (.inr rfl) (.inr rfl) (.inr rfl))

theorem comes_away (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : Comes away δ late (aims away) :=
  to_late hδ hδ' cell_away <|
    (to_deep (.inl rfl) ends_BR (to_ready hδ hδ')).look 7 st_ends.2 st_ends.2 look_away (cell_r cell_away) (full' δ _ _) (upd _ 0).1.2 (cells_in cell_away)
      (.inn (inside _) (.inl rfl) (.inr rfl) (.inr rfl))

/-- **The first last step** `t` of a run from the start, with the target `E` of the right leader. -/
structure Reached (E : ℝ × ℝ) (r : Run five8 shade_twice δ first first_cells) (t : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (team five8 shade shade_twice first first_cells).1 r
  duo : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7
  frame : IsFrame 8 1 0 (Finset.univ.image (points first))
  start : plc r 1 0 0 = first ∧ tgt r 1 0 0 = first
  root : SevenLastOutsideOld.RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0
  opn : ∀ s ≤ t, ¬ Over r 1 0 s
  none : ∀ s < t, ¬ LastStep r 1 0 s
  last : LastStep r 1 0 t
  places : plc r 1 0 t = late
  targets : tgt r 1 0 t = aims E
  looks : r.Looks t 0
  next : plc r 1 0 (t + 1) = late ∧ tgt r 1 0 (t + 1) = st (-(7 / 2), -1) E (-(5 / 2)) 0 0 0 0 0

theorem reached (hδ : 0 < δ) (hE : E.1 ≠ 7 / 2) (cE : 7 / 2 - 1 / 3 < E.1 ∧ E.1 ≤ 4) (a : Comes E δ late (aims E)) :
    ∃ (r : Run five8 shade_twice δ first first_cells) (t : ℕ), Reached E r t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₁, N₁, g₁, ok, m⟩ := a
  obtain ⟨r₀, N, g, X, -, t, t1, htN, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 0) (d := (-(7 / 2), -1)) odd8 two_shades g₁ m (st_ends.1.trans st_ends.1.symm) look_last
    (cell_l ⟨by norm_num, by norm_num⟩) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd _ 0).1.1 (cells_st ⟨⟨by norm_num, by norm_num⟩, cE⟩) trivial trivial
  have hO : ∀ s ≤ t, Now E (vis (r₀.state s)) := fun s hs => by
    rcases le_total s N₁ with h | h
    · rw [X.old s h]; exact ok s h
    · rw [hall s h hs]; exact .last
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 two_shades hδ hr
  have hF := (framed_points five8 first_cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 0 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, Now E (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = late := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = aims E := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have xt' : plc r 1 0 (t + 1) = late := (congrArg Prod.fst (V (t + 1) htN)).trans (congrArg Prod.fst vt')
  have yt' : tgt r 1 0 (t + 1) = st (-(7 / 2), -1) E (-(5 / 2)) 0 0 0 0 0 := (congrArg Prod.snd (V (t + 1) htN)).trans (congrArg Prod.snd vt')
  have D : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := 7 / 2) (l' := 7) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideR.leads late_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or late_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl D₂.ne
    · exact D₂
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => now_open (nw s h)
  have e0 : plc r 1 0 0 = first := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = first := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => no_last hE (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W : offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 ∧ offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show first 0 = _ from st_ends.1, offs_pt sideL]; linarith, by rw [show first 7 = _ from st_ends.2, offs_r, show BR.1 = 7 / 2 from rfl, sub_self]⟩
  have K := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W
  refine ⟨r, t, hr, D, hF, ⟨e0, f0⟩, K, no, nl, .inr ⟨-(7 / 2), 0, by rw [xt]; exact sideL.leads late_cells, by rw [xt]; exact corner_1, L, by rw [xt]; exact late_snd, ?_, by rw [yt', st_ends.1]⟩, xt, yt, L, xt', yt'⟩
  rw [yt', xt, st_ends.1]
  intro h
  have h : (-1 : ℝ) = -(2 / 5) := congrArg Prod.snd h
  norm_num at h

end eight

section residual

variable {E : ℝ × ℝ} {δ : ℝ} {r : Run five8 shade_twice δ first first_cells} {t : ℕ}

/-! ## 7. The residuals hold at this step -/

/-- The height `3/2` is read, by the left leader. -/
theorem Reached.reads (h : Reached E r t) : Reads r 1 0 t (3 / 2) :=
  .inr ⟨-(7 / 2), 0, 1, by rw [h.places]; exact sideL.leads late_cells, h.looks, shade_mem 1, by rw [h.places]; exact late_final⟩

/-- No follower is called at this step. -/
theorem Reached.no_foreign (h : Reached E r t) : ¬ Foreign r 1 0 (3 / 2) t := by
  rintro ⟨i, a, ⟨hi, hl, -⟩, -⟩
  rw [h.places] at hi
  have e := hl.1.symm.trans h.looks.1
  injection e with e
  exact (late_inner.1 hi).1 e

/-- Follower `1` has its target `3/2` below its row. -/
theorem Reached.far (h : Reached E r t) : FarAims r 1 0 (3 / 2) t := by
  refine .inl ⟨(1 : Fin 8), by rw [h.places]; exact late_inner.2 (by decide), ?_⟩
  rw [h.targets]
  show gap shade (aims E) (3 / 2) 1 < _
  rcases late_gaps E (j := 1) (by decide) with h' | h'
  · rw [h'.2.2]; norm_num
  · exact absurd rfl h'.1

/-- A sturdy follower is not follower `1`: it has colour `0` and rests at `0`. -/
theorem Reached.sturdy (h : Reached E r t) {u : Fin 8} (hu : Sturdy r 1 0 (3 / 2) t u) : shade u = 0 ∧ (plc r 1 0 t u).2 = 0 := by
  obtain ⟨hi, -, hg⟩ := hu
  rw [h.targets] at hg
  have hg : |gap shade (aims E) (3 / 2) u| ≤ 1 / 4 := hg
  rw [h.places] at hi ⊢
  rcases late_gaps E (late_inner.1 hi) with h' | h'
  · rw [h'.2.2, abs_neg, abs_of_pos (by norm_num)] at hg; norm_num at hg
  · exact ⟨h'.2.1, h'.2.2.2.2.2.1⟩

/-- A free follower on its row rests at `0`, which is its row. -/
theorem Reached.onRow (h : Reached E r t) {j : Fin 8} (hj : OnRow r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t j) :
    shade j = 0 ∧ rowOf shade (3 / 2) j = 0 ∧ (late j).2 = 0 ∧ (aims E j).2 = 0 := by
  obtain ⟨⟨hi, -⟩, hg⟩ := hj
  rw [h.places] at hi hg
  have hg : gap shade late (3 / 2) j = 0 := hg
  rcases late_gaps E (late_inner.1 hi) with h' | h'
  · rw [h'.2.1] at hg; norm_num at hg
  · exact ⟨h'.2.1, h'.2.2.2.2⟩

theorem half_late {b : ℝ} {l f₁ f₂ f₃ g : Fin 8} (S : Side b l f₁ f₂ f₃) (hg : g ∈ halfOf late b) : g = f₁ ∨ g = f₂ ∨ g = f₃ := by
  obtain ⟨hf, ho⟩ := mem_half.1 hg
  exact S.mem.1 (in_of S late_cells (S.leads late_cells) (late_near _ _ (S.leads late_cells)) hf ho)

/-- The half of the right leader rests at its height and has the colour `0`. -/
theorem Reached.flat (h : Reached E r t) : Flat r 1 0 (7 / 2) 7 0 t := fun g hg => by
  rw [h.places] at hg
  rw [h.places, h.targets]
  have c : ∀ k : Fin 8, k = 6 ∨ k = 5 ∨ k = 4 → shade k = 0 := by decide
  have h0 := c g (half_late sideR hg)
  rcases half_late sideR hg with rfl | rfl | rfl <;> exact ⟨h0, rfl, rfl⟩

theorem Reached.top (h : Reached E r t) {j : Fin 8} (hj : Inner 8 (plc r 1 0 t j).1) : (plc r 1 0 t j).2 ≤ 0 := by
  rw [h.places] at hj ⊢
  rcases late_gaps E (late_inner.1 hj) with h' | h'
  · rw [h'.1]; show (-(5 / 4) : ℝ) ≤ 0; norm_num
  · exact h'.2.2.2.2.2.1.le

/-- **`InCrest` holds** in the first run, with `Flat`, far old targets and `Lean`. -/
theorem Reached.inCrest (h : Reached inward r t) : InCrest r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t ∧ Lean r 1 0 (3 / 2) t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3⟩, -⟩ := more
  have x7 : plc r 1 0 t 7 = BR := by rw [h.places]; rfl
  have y7 : tgt r 1 0 t 7 = inward := by rw [h.targets]; rfl
  have y0 : offs (-(7 / 2)) (tgt r 1 0 t 0).1 = 0 := by rw [h.targets]; show offs _ (SevenLastManyRoot.pt _ _ _).1 = 0; rw [offs_pt sideL, neg_zero]
  have lean : Lean r 1 0 (3 / 2) t := ⟨(1 : Fin 8), fun v v' _ _ hv hv' => (h.sturdy hv).1.trans (h.sturdy hv').1.symm⟩
  have fl : ∃ a, Flat r 1 0 (7 / 2) 7 a t := ⟨0, h.flat⟩
  have A : InLeft r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t := by
    refine ⟨?_, y0.le, ?_, fun j hj => ?_, .inl (.inr (.inl h.far))⟩
    · show offs (7 / 2) (tgt r 1 0 t 7).1 < 0
      rw [y7, offs_pt sideR]; linarith
    · show (tgt r 1 0 t 7).2 < (plc r 1 0 t 7).2
      rw [y7, x7]; show -s₀ < 0; linarith
    · show (plc r 1 0 t j).2 ≤ (plc r 1 0 t 7).2
      rw [x7]; exact h.top hj
  have B : InRest r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t := ⟨A, .inr (.inl h.far)⟩
  have no : ¬ offs (-(7 / 2)) (tgt r 1 0 t 0).1 < 0 := fun h' => by rw [y0] at h'; exact lt_irrefl _ h'
  have C : InLess r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t := by
    refine ⟨B, .inl (.inr fl), .inr ⟨h.no_foreign, .inl h.far⟩, fun h' => absurd h' no, fun _ h' => absurd h' no, fun _ a _ => ?_, fun _ h' => absurd h' (by show ¬ 10 ≤ 8; norm_num)⟩
    refine (Finset.card_le_card (t := ({1, 2, 3} : Finset (Fin 8))) fun g hg => ?_).trans (by decide)
    have hg := (Finset.mem_filter.1 hg).1
    rw [h.places] at hg
    simpa using half_late sideL hg
  exact ⟨⟨C, .inr (.inr ⟨h.no_foreign, fl, y0.ge, .inl ⟨h.far, .inl lean⟩⟩)⟩, lean⟩

/-- **`OutLess` holds** in the second run, with far old targets and `Level`. -/
theorem Reached.outLess (h : Reached away r t) : OutLess r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t ∧ SevenLastHomeOutFar.Level r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t := by
  have x7 : plc r 1 0 t 7 = BR := by rw [h.places]; rfl
  have x72 : (plc r 1 0 t 7).2 = 0 := by rw [x7]; rfl
  have y7 : tgt r 1 0 t 7 = away := by rw [h.targets]; rfl
  have x1 : plc r 1 0 t 1 = (-(5 / 2), -(5 / 4)) := by rw [h.places]; rfl
  have i1 : Inner 8 (plc r 1 0 t 1).1 := by rw [h.places]; exact late_inner.2 (by decide)
  have y0 : offs (-(7 / 2)) (tgt r 1 0 t 0).1 = 0 := by rw [h.targets]; show offs _ (SevenLastManyRoot.pt _ _ _).1 = 0; rw [offs_pt sideL, neg_zero]
  have A : OutLeft r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t := by
    refine ⟨?_, ?_, ?_, ⟨(1 : Fin 8), i1, ?_⟩, ?_, .inl (.inr (.inl h.far))⟩
    · show 0 < offs (7 / 2) (tgt r 1 0 t 7).1
      rw [y7, offs_pt sideR]; norm_num
    · show (tgt r 1 0 t 7).2 = (plc r 1 0 t 7).2
      rw [y7, x7]; rfl
    · show (plc r 1 0 t 7).2 ≤ _
      rw [x72]; norm_num
    · show (plc r 1 0 t 1).2 + 3 / 4 < (plc r 1 0 t 7).2
      rw [x1, x72]; norm_num
    · rintro ⟨k, k', -, hk⟩
      obtain ⟨h1, h2⟩ := hk k (.inl rfl)
      have h3 := (h.onRow h1).2.1
      rcases h2 with h2 | h2
      · have h2 : rowOf shade (3 / 2) k ≤ (plc r 1 0 t 1).2 := h2 (1 : Fin 8) i1
        rw [h3, x1] at h2; norm_num at h2
      · have h2 : rowOf shade (3 / 2) k + 3 / 4 < (plc r 1 0 t 7).2 := h2
        rw [h3, x72] at h2; norm_num at h2
  have B : OutFar r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t := by
    refine ⟨A, .inr h.far, .inl (.inr ⟨fun u u' hu hu' => (h.sturdy hu).1.trans (h.sturdy hu').1.symm, fun f hf _ => ?_⟩)⟩
    show (plc r 1 0 t 7).2 - 3 / 4 ≤ (plc r 1 0 t f).2
    rw [(h.sturdy hf).2, x72]; norm_num
  have C : SevenLastHomeOutFar.Level r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t := fun k hk => by
    obtain ⟨-, h1, h2, h3⟩ := h.onRow hk.1
    refine ⟨⟨?_, ?_⟩, fun v hv B => ?_⟩
    · show (tgt r 1 0 t k).2 ≤ (plc r 1 0 t 7).2
      rw [x72, h.targets]; exact h3.le
    · show (plc r 1 0 t 7).2 ≤ (plc r 1 0 t k).2
      rw [x72, h.places]; exact h2.ge
    · have B : Beyond (rowOf shade (3 / 2) k) (plc r 1 0 t v).2 (tgt r 1 0 t v).2 := B
      show (tgt r 1 0 t v).2 ≤ rowOf shade (plc r 1 0 t 7).2 v ∧ rowOf shade (plc r 1 0 t 7).2 v ≤ (plc r 1 0 t v).2
      rw [x72]
      rw [h1, h.places, h.targets] at B
      rw [h.places] at hv ⊢
      rw [h.targets]
      rcases late_gaps away (late_inner.1 hv) with h' | h'
      · rw [h'.1, (shade_row 0 1).2 (by decide)]
        show (-(5 / 2) : ℝ) ≤ 0 - 5 / 2 ∧ (0 : ℝ) - 5 / 2 ≤ -(5 / 4)
        norm_num
      · rw [h'.2.2.2.2.2.1, h'.2.2.2.2.2.2] at B
        rcases B with ⟨B, -⟩ | ⟨B, -⟩ <;> norm_num at B
  exact ⟨⟨B, .inr (.inl ⟨y0.ge, fun g g' hg hg' => (h.onRow hg.1).1.trans (h.onRow hg'.1).1.symm, .inr C⟩)⟩, C⟩

end residual

section results

variable {δ : ℝ}

/-! ## 8. The results -/

/-- **`InCrest` is reached from rest.** -/
theorem crest_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (r : Run five8 shade_twice δ first first_cells) (t : ℕ), Reached inward r t ∧ Reads r 1 0 t (3 / 2) ∧
    InCrest r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t ∧ (FarAims r 1 0 (3 / 2) t ∧ Flat r 1 0 (7 / 2) 7 0 t ∧ Lean r 1 0 (3 / 2) t ∧ ¬ Foreign r 1 0 (3 / 2) t) ∧
    HomeCrest r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := by
  obtain ⟨-, c0, c1⟩ := nums
  have m1 := more.1.1
  obtain ⟨r, t, h⟩ := reached hδ (by unfold inward; rw [pt_R]; show 7 / 2 - c₀ ≠ 7 / 2; intro h; linarith) cell_inward (comes_inward hδ hδ')
  exact ⟨r, t, h, h.reads, h.inCrest.1, ⟨h.far, h.flat, h.inCrest.2, h.no_foreign⟩, 3 / 2, h.reads, .inr h.inCrest.1⟩

/-- **`OutLess` is reached from rest.** -/
theorem less_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (r : Run five8 shade_twice δ first first_cells) (t : ℕ), Reached away r t ∧ Reads r 1 0 t (3 / 2) ∧
    OutLess r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t ∧ (FarAims r 1 0 (3 / 2) t ∧ SevenLastHomeOutFar.Level r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t ∧ ¬ Foreign r 1 0 (3 / 2) t) ∧
    HomeLast r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := by
  obtain ⟨r, t, h⟩ := reached hδ (by unfold away; rw [pt_R]; norm_num) cell_away (comes_away hδ hδ')
  exact ⟨r, t, h, h.reads, h.outLess.1, ⟨h.far, h.outLess.2, h.no_foreign⟩, 3 / 2, h.reads, .inl h.outLess.1⟩

end results

end SevenLastReach

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
