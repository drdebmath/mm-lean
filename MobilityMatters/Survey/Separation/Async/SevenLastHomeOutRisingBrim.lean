module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRisingHue
public import MobilityMatters.Survey.Separation.Async.SevenLastReach

@[expose] public section

/-!
# Eight robots, both leaders home, the target of `l'` outside: the boundary event `RisingHueBrim` occurs at a first last step

Hub task 8134, after 8119 (`SevenLastHomeOutRisingHue.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, item (1) of the task**: `RisingHueBrim` is not impossible.  An admitted run has it, and the event is itself the first last step.  This run is *not* in the residual `RisingHueBack`: its start is over later.
No residual is closed or made smaller here, and `risingHue_over_or_home` stays as it is.

## Results (proofs)

Eight robots, two colours (`SevenLastReach.shade`: the left leader `0` and the follower `1` next to it have the second colour, the six others the first), every least move `0 < δ ≤ 1/4`, the idle start `SevenLastReach.first`.  Here `l = 7` is the right leader and `l' = 0` the left one.

1. **`risingBrim_reached`**: an admitted run from rest in a frame, and a time `t`, such that no state up to `t` is over, there is no last step before `t`, and there is one at `t`.  At `t` both leaders are on their base columns, the height `3/2` is read, `OutLeft` holds, and the look of follower `1` is a `RisingHueBrim`, of the
   second kind: `l'` is `3/5` above the row `-1`, to which follower `1` is lifted from `-5/4`.  (These places are in the fields of `RisingBrimAt` and the proof of `RisingBrimAt.brim`; the statement of `risingBrim_reached` does not name them.)
2. **The other followers at the event** (in the same theorem): they rest at `0`.  So their old targets are on one height, but it is not the height `3/2` that is read.  A statement "at a `RisingHueBrim` all other followers hold old targets on the height `H` of the homecoming" can hold only with a homecoming on `H` after the event in the hypotheses;
   the event alone does not give it.
3. **The run leaves the residual** (`RisingBrimAt.no_outLess`, `RisingBrimAt.over`): at `t` no foreign colour is read and no old target is far, so `OutLess` fails, and by the accepted `SevenLastHomeOutFar.over_or_outLess` the start is over at some time after `t`, whatever the scheduler does after `t`.

**The run.**  All followers are at `0`, the right leader is on its base point `(7/2, 0)`, the left leader is strictly inside, `1/2` above.  (1) The left leader looks, sees no sound places and dives; its move will end at `-2/5`.  (2) On its way it is on the true signal point of follower `1` for the height `0`; follower `1` looks and is called down to `-5/2`,
but its move will end at `-5/4`.  (3) The left leader arrives at `-2/5`.  (4) The right leader looks while all followers are still at `0`: it sees no sound places and dives *on its base column*; its move ends at `-1`.  (5) Follower `1` arrives at `-5/4`.  (6) The left leader looks: no sound places, and follower `1` is more than `3/4` under it, so it goes
level outwards, with the target `1/2` outside.  (7) On its way it is on its base column, at `-2/5`.  Now follower `1` looks.

**Why follower `1` is lifted.**  It reads `3/2`: the five others are on their row `0`, and it is `1/4` below its own row `-1`, as for a last signal to the left leader.  The right leader has the smaller colour and is at `-1`, not on its row `0` (`LowerOff`).  So the rule sends follower `1` exactly to its row, and not `1/4` below it.  This part of the rule does not
ask that the leaders are at the height read or on rows (`Settled`); so the left leader may be between the rows.  The gate is open because it holds for *some* colours of the leaders: with the second colour for the right leader, that leader is on its row.

## Status

Hypotheses with a name.  *Step*: `h : RisingBrimAt r t`, all that is known of the run at `t`.  *Now*: `h : RisingBrimNow`, the state is one of those of the run up to `t`.  *Comes*: `a : RisingBrimComes δ x y`, some run from the start comes to the places `x` with the targets `y` through such states.

| Statement | Hypotheses | Status |
|---|---|---|
| **`risingBrim_reached`** | `hδ : 0 < δ`, `hδ' : δ ≤ 1/4` (`δ` is the least move); eight robots, the colours `shade`, the start `first` | PROVED here: a run is given |
| `risingBrim_comes` | `hδ`, `hδ'` | PROVED here |
| `risingBrim_at` | `hδ`, Comes with the state of the last step | PROVED here |
| `RisingBrimComes.move`, `.look` | Comes; `hp`, `hg` or `hy` (place and target of the robot), `h` (a point on its way, for a look also far enough), `hx'` or `hy'` and `hc` (the new state, in the cells), `h1` (Now for it); `.look` also `hd : Dest`, `hcd` (the destination, in its cell) | PROVED here |
| **`RisingBrimAt.brim`**, `.outLeft`, `.reads`, `.no_foreign`, `.no_far`, `.no_outLess` | Step | PROVED here, one state |
| `RisingBrimAt.onRow`, `.others` | Step; `hj : OnRow`; or `hf`, `h1` (a follower other than `1`) | PROVED here, one state |
| **`RisingBrimAt.over`** | Step, `hδ` | PROVED here, over time, from `over_or_outLess` |
| **`risingBrim_step`**, `risingBrim_look` | `hQ` (what follower `1` sees at the places of the last step); `risingBrim_look`: none | PROVED here, one look |
| `risingBrim_dive`, `risingBrim_leave` | none; the looks of the right and of the left leader | PROVED here, one look |
| `risingBrim_open` | Now | PROVED here, one state |
| `risingBrim_none` | Now at `t` and at `t + 1` (`h`, `h'`), `hr` (a look moves nobody and is made by an idle robot) | PROVED here, one event |
| `risingBrim_side`, `risingBrim_quiet` | Now | PROVED here, one state |
| `risingBrim_outside` | `hc : Cells`, `h` (the left leader outside), `hV` (a view of these places) | PROVED here, one view |
| `risingBrim_views` | none; what follower `1` reads | PROVED here, one view |
| `risingBrim_home`, `_near`, `_foll`, `_inner`, `_others`, `_gaps`, `_team`, `_cells`, `_ends`, `_low_ends`, `_own` | the places of the last step, and the robot that the statement names | PROVED here: numbers |
| `risingBrim_right`, `risingBrim_in`, `risingBrim_in_near`, `risingBrim_in_offs` | `hR` (the right leader on its base column); `risingBrim_in_offs`: none | PROVED here: numbers |
| `risingBrimLow`, `risingBrimOut`, `risingBrimPlaces`, `risingBrimAims`, `risingBrimTint`, `RisingBrimNow`, `RisingBrimComes`, `RisingBrimAt` | | DEFINED |

## Not covered

* **Item (1) inside the residual**: a `RisingHueBrim` between `t` and a homecoming `σ` of `RisingHueBack`, that is with `OutLess` at the first last step.  Neither a run nor a proof is given, and whether all other followers then hold old targets on the height of the homecoming is not proved.  So the branch `CutsOccurLeaves` of `risingHue_over_or_home` is not removed.
* **The first kind of `RisingHueBrim`** (the target exactly `3/4` under `l'`): no run and no proof.
* **Item (2) of the task**: whether `Rising` or `Inside` follows a `RisingHueBrim`.
* **Item (3) of the task**: `SomeFalse`, a false start.
* The other parts of the residual: `OldFoll`, `Falsely` (with `Apart`, and the half of `l` not `Mixed`), and `InLess`.
* The event for other teams: `n ≥ 10`, three or more colours, other colourings or starts, and `δ > 1/4`.
* `n = 6`, odd teams, and starts without a frame.
* The correctness of the whole program and the headline row.

No search was made: everything here is a proof.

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

namespace SevenLastHomeOutRisingBrim

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (ne_zero offs_base Fol Shows fol_iff sig_point)
open SevenRowsNear (foll_of)
open SevenNotRich (points framed_points team)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Good Norm vis Ext init look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 base8 baseR baseL s₁ c₁ nums cell_l cell_r fol8 offs_l offs_r r1 r2 Ends)
open SevenLastManyRoot (Side sideL sideR offs_pt st upd st_ends st_foll cells_st lead_or BR ends_BR pt_L endL cell_1 part_zero way_f frac wv wv' wh' in_c near_L InL inL_pt)
open SevenLastFalls (Views)
open SevenLastHomeWide (Mixed)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims Blocked OutLeft)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutRisingHue (RisingHueBrim)
open SevenLastReach (shade two_shades shade_twice shade_card shade_rk0 shade_rk1 shade_mem shade_foll shade_row blind_in look_break ready ready_cells look_one look_start Dest dest_ex first first_cells
  not_clean mix_one one_unit corner corner_1 inside)

/-! ## 1. The state of the last step -/

/-- The place of the right leader at the last step: on its base column, on the row of the second colour under `3/2`. -/
abbrev risingBrimLow : ℝ × ℝ := (7 / 2, -1)
/-- The target of the left leader: `1/2` outside, on its height `-2/5`. -/
abbrev risingBrimOut : ℝ × ℝ := SevenLastManyRoot.pt (-(7 / 2)) (-(1 / 2)) (-(2 / 5))
/-- **The places of the last step**: both leaders on their base columns, the left one at `-2/5` and the right one at `-1`; follower `1` at `-5/4`, the five others at `0`. -/
abbrev risingBrimPlaces : Fin 8 → ℝ × ℝ := st corner risingBrimLow (-(5 / 4)) 0 0 0 0 0
/-- **The targets before it**: the left leader is about to leave outwards, all others are at their targets. -/
abbrev risingBrimAims : Fin 8 → ℝ × ℝ := st risingBrimOut risingBrimLow (-(5 / 4)) 0 0 0 0 0
/-- The colours with which the gate of follower `1` is open: the right leader is painted with the colour `1`. -/
def risingBrimTint : Fin 8 → Fin 2 := ![1, 1, 0, 0, 0, 0, 0, 1]

theorem risingBrim_low_ends : 7 / 2 - 1 / 3 < risingBrimLow.1 ∧ risingBrimLow.1 ≤ 4 := by constructor <;> norm_num
theorem risingBrim_ends : Ends corner risingBrimLow := ⟨endL ⟨by norm_num, by norm_num⟩, risingBrim_low_ends⟩
theorem risingBrim_cells : Cells risingBrimPlaces (Equiv.refl _) := cells_st risingBrim_ends

theorem risingBrim_home {β : ℝ} {p : Fin 8} (hp : Leads risingBrimPlaces β p) : (risingBrimPlaces p).1 = β := by
  rcases lead_or risingBrim_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, corner_1]

theorem risingBrim_near : ∀ b j, Leads risingBrimPlaces b j → Near (risingBrimPlaces j).1 b := fun b j h => by
  rw [risingBrim_home h]; unfold Near; rw [sub_self, abs_zero]; norm_num

theorem risingBrim_team : Team risingBrimPlaces shade (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, two_shades, shade_twice⟩
  rcases risingBrim_cells j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, risingBrim_near _ j ⟨hb, hw⟩⟩
  · exact .inr h

theorem risingBrim_foll {j : Fin 8} (h : Foll 8 (risingBrimPlaces j).1) : j ≠ 0 ∧ j ≠ 7 :=
  fol8.1 fun hb => risingBrim_team.not_foll ((Settle.lead_iff five8 risingBrim_cells).2 ⟨hb, rfl⟩) h
theorem risingBrim_inner {j : Fin 8} : Inner 8 (risingBrimPlaces j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 risingBrim_cells).symm.trans fol8

/-- The followers other than `1` rest at `0` and have the colour `0`, in the true colours and in the painted ones. -/
theorem risingBrim_others {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (h : j ≠ 1) :
    shade j = 0 ∧ risingBrimTint j = 0 ∧ (risingBrimPlaces j).2 = 0 ∧ (risingBrimAims j).2 = 0 := by
  refine ⟨shade_foll hj h, by revert j; decide, ?_⟩
  fin_cases j <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hj.1 | exact absurd rfl hj.2 | exact absurd rfl h

/-- **The followers under the height `3/2`**, places and targets: follower `1` is `1/4` below its row; the others are on their rows, at `0`. -/
theorem risingBrim_gaps {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) :
    (j = 1 ∧ gap shade risingBrimPlaces (3 / 2) j = -(1 / 4) ∧ gap shade risingBrimAims (3 / 2) j = -(1 / 4)) ∨
      (j ≠ 1 ∧ gap shade risingBrimPlaces (3 / 2) j = 0 ∧ gap shade risingBrimAims (3 / 2) j = 0 ∧ rowOf shade (3 / 2) j = 0) := by
  by_cases h : j = 1
  · subst h
    have e := (shade_row (3 / 2) 1).2 (by decide)
    refine .inl ⟨rfl, ?_, ?_⟩ <;> unfold gap <;> rw [e] <;> show (-(5 / 4) : ℝ) - _ = _ <;> norm_num
  · obtain ⟨h0, -, h1, h2⟩ := risingBrim_others hj h
    have e : rowOf shade (3 / 2) j = 0 := by rw [(shade_row (3 / 2) j).1 h0]; norm_num
    exact .inr ⟨h, by unfold gap; rw [e, h1, sub_zero], by unfold gap; rw [e, h2, sub_zero], e⟩

/-! ## 2. The look of the last step -/

theorem risingBrim_own : Own (-(7 / 2)) (risingBrimPlaces 1).1 := by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num

/-- **Follower `1` goes exactly to its row**, `1/4` above it: it reads the height `11/4` above itself.  The right leader has the smaller colour and is not on its row, so follower `1` gives no last signal. -/
theorem risingBrim_step {Q : GridView 2} (hQ : Sight (lower (risingBrimPlaces 1).2 risingBrimPlaces) shade 1 Q) :
    GridStep 1 8 (palette shade) Q (risingBrimPlaces 1).1 ((risingBrimPlaces 1).1, 1 / 4) := by
  have hc := risingBrim_cells
  have tm := risingBrim_team
  have F1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have hf1 : Foll 8 (risingBrimPlaces 1).1 := foll_of five8 hc F1
  have hf2 : Foll 8 (risingBrimPlaces 2).1 := foll_of five8 hc (fol8.2 (by decide))
  have hf3 : Foll 8 (risingBrimPlaces 3).1 := foll_of five8 hc (fol8.2 (by decide))
  have h1 : (risingBrimPlaces 1).2 = -(5 / 4) := rfl
  have hv := view_pts hQ
  have c1 : ¬ ∃ H, HomeAt 8 (pts Q (risingBrimPlaces 1).1) H := fun ⟨H, h⟩ => by
    obtain ⟨b, l, hl, hne⟩ := ((homeAt_iff hv).1 h).2.2
    exact hne (risingBrim_home hl)
  have c2 : ¬ ∃ h, WaitAt 8 (pts Q (risingBrimPlaces 1).1) h := fun ⟨H, h⟩ => by
    have := (((waitAt_iff hv).1 h).1 _ _ (sideR.leads hc)).1
    rw [risingBrim_home (sideR.leads hc), offs_base (ne_zero five8 odd8 baseR)] at this; norm_num at this
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact risingBrim_near b' j ⟨hb', hw⟩
  obtain ⟨W, hW⟩ : ∃ W, W = insert (((risingBrimPlaces 1).1, (0 : ℝ)), (1 : Fin 2)) Q := ⟨_, rfl⟩
  have hI : ∀ q, q ∈ W ↔ ∃ j, q = (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), shade j) := fun q => by
    rw [hW, Finset.mem_insert, hQ q]
    have own : (((risingBrimPlaces 1).1, (0 : ℝ)), (1 : Fin 2)) = (((risingBrimPlaces 1).1, (risingBrimPlaces 1).2 - (-(5 / 4))), shade 1) :=
      Prod.ext (Prod.ext rfl (by rw [h1, sub_self])) (show shade 1 = 1 by decide).symm
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨1, own⟩
      · exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 1
      · subst hj; exact .inl own.symm
      · exact .inr ⟨j, hj, rfl⟩
  -- a view with the colours `κ`, which are the true ones on the followers
  have view : ∀ (κ : Fin 8 → Fin 2) (V : GridView 2), κ 1 = 1 → (∀ j, (j ≠ 0 ∧ j ≠ 7) → j ≠ 1 → κ j = 0) → κ 0 = 1 →
      (∀ q, q ∈ V ↔ ∃ j, q = (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), κ j)) →
      (∀ j, Foll 8 (risingBrimPlaces j).1 → (j = 1 ∧ off (palette shade) (11 / 4) (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), κ j) = -(1 / 4)) ∨
        (j ≠ 1 ∧ off (palette shade) (11 / 4) (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), κ j) = 0)) ∧
      Calls 8 (palette shade) V (11 / 4) (((risingBrimPlaces 1).1, (risingBrimPlaces 1).2 - (-(5 / 4))), κ 1) (-(7 / 2)) := by
    intro κ V k1 k0 kl hV
    have ho : ∀ j, Foll 8 (risingBrimPlaces j).1 → (j = 1 ∧ off (palette shade) (11 / 4) (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), κ j) = -(1 / 4)) ∨
        (j ≠ 1 ∧ off (palette shade) (11 / 4) (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), κ j) = 0) := fun j hf => by
      by_cases h : j = 1
      · subst h
        refine .inl ⟨rfl, ?_⟩
        unfold off; simp only
        rw [k1, shade_rk1, r2, h1]; norm_num
      · refine .inr ⟨h, ?_⟩
        unfold off; simp only
        rw [k0 j (risingBrim_foll hf) h, shade_rk0, r1, (risingBrim_others (risingBrim_foll hf) h).2.2.1]; norm_num
    refine ⟨ho, baseL, fun q hq hf hcol => ?_, .inl ⟨?_, risingBrim_own⟩⟩
    · obtain ⟨j, rfl⟩ := (hV q).1 hq
      by_cases h : j = 1
      · subst h; exact le_rfl
      · have hcol : κ j = κ 1 := hcol
        rw [k0 j (risingBrim_foll hf) h, k1] at hcol
        exact absurd hcol (by decide)
    · rcases ho 1 hf1 with h | h
      · rw [h.2]; norm_num
      · exact absurd rfl h.1
  obtain ⟨ho, calls⟩ := view shade W (by decide) (fun j h h' => shade_foll h h') (by decide) hI
  have m : ∀ j, (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), shade j) ∈ W := fun j => (hI _).2 ⟨j, rfl⟩
  have only_off : ∀ {j}, Foll 8 (risingBrimPlaces j).1 → off (palette shade) (11 / 4) (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), shade j) ≠ 0 → j = 1 :=
    fun {j} hf h => ((ho j hf).resolve_right fun h' => h h'.2).1
  have only_calls : ∀ {j b}, Foll 8 (risingBrimPlaces j).1 → Calls 8 (palette shade) W (11 / 4) (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), shade j) b → j = 1 ∧ b = -(7 / 2) := by
    intro j b hf hcl
    obtain rfl := only_off hf (SevenTrueBreaks.calls_off hcl)
    refine ⟨rfl, ?_⟩
    have o1 := ((ho 1 hf).resolve_right fun h => h.1 rfl).2
    rcases hcl.2.2 with ⟨-, h⟩ | ⟨h, -⟩
    · rcases (base8 b).1 hcl.1 with rfl | rfl
      · have h : (0 : ℝ) ≤ -(5 / 2) * (7 / 2) := h
        norm_num at h
      · rfl
    · rw [o1] at h; norm_num at h
  have lead : ∀ {b j}, Base 8 b → Wide (risingBrimPlaces j).1 b → (b = 7 / 2 ∧ j = 7) ∨ (b = -(7 / 2) ∧ j = 0) := fun hb hw => lead_or hc ⟨hb, hw⟩
  -- the gate is open: the right leader is on the row of the colour with which it is painted
  have gate : Gate 8 (palette shade) Q (risingBrimPlaces 1).1 := by
    refine ⟨1, shade_mem 1, fun _ => 1, fun _ => shade_mem 1, ?_⟩
    rw [← hW]
    have hP : ∀ q, q ∈ Paint 8 (fun _ => 1) W ↔ ∃ j, q = (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), risingBrimTint j) := fun q => by
      have col : ∀ j : Fin 8, (if Inner 8 (risingBrimPlaces j).1 then shade j else (1 : Fin 2)) = risingBrimTint j := fun j => by
        by_cases h : j ≠ 0 ∧ j ≠ 7
        · rw [ite_eq_left (risingBrim_inner.2 h)]; revert j; decide
        · rw [ite_eq_right fun h' => h (risingBrim_inner.1 h')]; revert j; decide
      unfold Paint
      rw [Finset.mem_image]
      constructor
      · rintro ⟨q', hq', rfl⟩
        obtain ⟨j, rfl⟩ := (hI q').1 hq'
        exact ⟨j, Prod.ext rfl (col j)⟩
      · rintro ⟨j, rfl⟩
        exact ⟨_, m j, Prod.ext rfl (col j)⟩
    generalize Paint 8 (fun _ => (1 : Fin 2)) W = V at hP
    obtain ⟨ho', calls'⟩ := view risingBrimTint V (by decide) (by decide) (by decide) hP
    have m' : ∀ j, (((risingBrimPlaces j).1, (risingBrimPlaces j).2 - (-(5 / 4))), risingBrimTint j) ∈ V := fun j => (hP _).2 ⟨j, rfl⟩
    have o1 := ((ho' 1 hf1).resolve_right fun h => h.1 rfl).2
    refine ⟨fun b hb l hl hw => ?_, 11 / 4, .inr ⟨fun q hq hf => ?_, fun b hb l hl hw => ?_⟩⟩
    · obtain ⟨j, rfl⟩ := (hP l).1 hl
      have hj : Leads risingBrimPlaces b j := ⟨hb, hw⟩
      refine ⟨risingBrim_near b j hj, ?_⟩
      show ¬ Outside b (risingBrimPlaces j).1
      rw [risingBrim_home hj]
      unfold Outside
      rw [ite_eq_right (ne_zero five8 odd8 hb), sub_self, mul_zero]
      exact lt_irrefl _
    · obtain ⟨j, rfl⟩ := (hP q).1 hq
      rcases ho' j hf with ⟨rfl, h⟩ | ⟨-, h⟩
      · refine ⟨by rw [h, abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨fun q' hq' hf' hne => ?_, ⟨_, _, m' 0, (sideL.leads hc).2, by decide, calls'⟩, fun b hb l hl hw => ?_⟩⟩
        · obtain ⟨k, rfl⟩ := (hP q').1 hq'
          rcases ho' k hf' with ⟨rfl, -⟩ | ⟨-, h'⟩
          · rfl
          · exact absurd h' hne
        · obtain ⟨k, rfl⟩ := (hP l).1 hl
          have hk : risingBrimTint k = 1 := by rcases lead hb hw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
          have h1' : risingBrimTint 1 = 1 := by decide
          exact ⟨fun h' => by rw [h] at h'; norm_num at h', fun h' => absurd h' (by simp only; rw [hk, h1']; exact lt_irrefl _),
            fun h' => absurd h' (by simp only; rw [hk, h1']; exact lt_irrefl _)⟩
      · rw [h, abs_zero]; exact ⟨by norm_num, fun h' => absurd rfl h'⟩
    · obtain ⟨k, rfl⟩ := (hP l).1 hl
      rcases lead hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine .inl ⟨⟨_, m' 1, hf1, by decide⟩, rfl, ?_⟩
        show (-1 : ℝ) - -(5 / 4) = row (11 / 4) (rk (palette shade) (risingBrimTint 7))
        rw [show risingBrimTint 7 = 1 by decide, shade_rk1, r2]; norm_num
      · refine .inr (.inr (.inl ⟨corner_1, ?_, ?_, _, m' 1, hf1, by decide, calls', by rw [o1, abs_neg, abs_of_pos (by norm_num)]⟩))
        · show row (11 / 4) (rk (palette shade) (risingBrimTint 0)) ≤ -(2 / 5) - -(5 / 4)
          rw [show risingBrimTint 0 = 1 by decide, shade_rk1, r2]; norm_num
        · show (-(2 / 5) : ℝ) - -(5 / 4) ≤ 11 / 4; norm_num
  -- the reading, in the true colours
  have legit : Legit 8 (palette shade) W (11 / 4) := fun q hq hf b hcl l hl hn => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    obtain ⟨k, rfl⟩ := (hI l).1 hl
    obtain ⟨rfl, rfl⟩ := only_calls hf hcl
    rcases lead baseL (wide_of_near hn) with ⟨h, -⟩ | ⟨-, rfl⟩
    · norm_num at h
    · decide
  have R : Reading 8 (palette shade) W (11 / 4) := by
    refine ⟨⟨⟨⟨_, m 2, hf2, sub_eq_zero.1 ((ho 2 hf2).resolve_left fun h => absurd h.1 (by decide)).2⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' b h h' => ?_⟩,
      fun q hq q' hq' hf hf' h h' => ?_⟩, .inl legit, ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      rcases ho j hf with ⟨rfl, h⟩ | ⟨-, h⟩
      · exact ⟨by rw [h, abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨_, calls⟩⟩
      · rw [h, abs_zero]; exact ⟨by norm_num, fun h' => absurd rfl h'⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain ⟨j', rfl⟩ := (hI q').1 hq'
      obtain ⟨rfl, -⟩ := only_calls hf h
      obtain ⟨rfl, -⟩ := only_calls hf' h'
      rfl
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain ⟨j', rfl⟩ := (hI q').1 hq'
      obtain rfl := only_off hf h
      obtain rfl := only_off hf' h'
      rfl
    · -- under a higher level follower `1` is more than `1/4` below its row
      rintro Ξ' ⟨⟨-, near, -⟩, -⟩ -
      have h := (abs_le.1 (near _ (m 1) hf1).1).1
      unfold off at h
      simp only at h
      rw [show shade 1 = 1 by decide, shade_rk1, r2, h1] at h
      linarith
  have rep : Reply 8 (palette shade) W (risingBrimPlaces 1).1 1 (11 / 4) ((risingBrimPlaces 1).1, 1 / 4) := by
    refine .inr ⟨fun h => h.2 legit, .inr ⟨fun h => h.2 ⟨7 / 2, baseR, _, m 7, risingBrim_near _ _ (sideR.leads hc), by decide, ?_⟩, ?_⟩⟩
    · show (-1 : ℝ) - -(5 / 4) ≠ row (11 / 4) (rk (palette shade) (shade 7))
      rw [show shade 7 = 0 by decide, shade_rk0, r1]; norm_num
    · rw [shade_rk1, r2]; exact Prod.ext rfl (by norm_num)
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨(fol_iff five8 hc).1 F1, .inl ⟨gate, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hT]
    rintro ⟨t', b, hb, l, hl, hn, Ξ', k, ⟨hs, k1, k2, ho, -⟩, -⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    have h1 := (sig_point (Ξ := Ξ') five8 odd8 hb (tm.onCol hf1) ho hf1 k1 k2).1
    have h2 : (risingBrimPlaces j).1 = (sig 8 (palette shade).card b Ξ' (risingBrimPlaces 1).1 k).1 := by
      have hs : lower (risingBrimPlaces 1).2 risingBrimPlaces j = sig 8 (palette shade).card b Ξ' (risingBrimPlaces 1).1 k := hs
      have h0 := congrArg Prod.fst hs
      exact h0
    rw [← h2, risingBrim_home ⟨hb, wide_of_near hn⟩, offs_base (ne_zero five8 odd8 hb)] at h1
    exact lt_irrefl _ h1
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    exact hne (risingBrim_home ⟨hb, hw⟩)
  · rw [hT]; exact ⟨1, shade_mem 1, _, hW ▸ R⟩
  · rw [hT]; exact ⟨1, shade_mem 1, 11 / 4, hW ▸ R, hW ▸ rep⟩

/-- **The look of the last step**: follower `1` goes to its row `-1`, which is `3/5` under the left leader. -/
theorem risingBrim_look : Dest risingBrimPlaces 1 (-(5 / 2), -1) := by
  obtain ⟨d, h1, -, ⟨Q, -, -, -, -, hQ, -⟩⟩ := dest_ex risingBrim_cells 1
  have h2 := h1 Q _ hQ (risingBrim_step hQ)
  have h3 : ((risingBrimPlaces 1).1, 1 / 4 + (risingBrimPlaces 1).2) = ((-(5 / 2) : ℝ), (-1 : ℝ)) := Prod.ext rfl (by show (1 / 4 : ℝ) + -(5 / 4) = -1; norm_num)
  rw [← h2, h3] at h1
  exact h1

/-! ## 3. The states of the run -/

/-- **The states up to the last step.**  First the left leader is strictly inside, and its place or its target is at the distance `c₁` and at `1/2` or `-2/5`, follower `2` is at `0`, and the right leader and its target are on its base
column; it has another target than its place only while the left leader is at `-2/5`.  Then the state of the last step. -/
inductive RisingBrimNow : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop
  | inn {L L' R R' : ℝ × ℝ} {y h₁ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ} (hL : InL L) (hp : L = SevenLastManyRoot.pt (-(7 / 2)) c₁ y ∨ L' = SevenLastManyRoot.pt (-(7 / 2)) c₁ y)
      (hy : y = 1 / 2 ∨ y = -(2 / 5)) (hR : R.1 = 7 / 2) (hR' : R' = R ∨ L = SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) :
      RisingBrimNow (st L R h₁ 0 h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' h₆')
  | last : RisingBrimNow (risingBrimPlaces, risingBrimAims)

variable {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)}

theorem risingBrim_right {R : ℝ × ℝ} (h : R.1 = 7 / 2) : 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4 := by rw [h]; constructor <;> norm_num

theorem risingBrim_side (h : RisingBrimNow q) : Cells q.1 (Equiv.refl _) ∧ (offs (-(7 / 2)) (q.1 0).1 < 0 ∨ q = (risingBrimPlaces, risingBrimAims)) := by
  rcases h with ⟨hL, -, -, hR, -⟩ | _
  · exact ⟨cells_st ⟨⟨by linarith [hL.1], hL.2⟩, risingBrim_right hR⟩, .inl (by rw [offs_l]; exact neg_lt_zero.2 (neg_lt_iff_pos_add.1 hL.1))⟩
  · exact ⟨risingBrim_cells, .inr rfl⟩

/-- The left leader on its base column: the last state.  The right leader with another target than its place: the last state, or no view of it is sound. -/
theorem risingBrim_quiet (h : RisingBrimNow q) : ((q.1 0).1 = -(7 / 2) → q = (risingBrimPlaces, risingBrimAims)) ∧ (q.2 7 ≠ q.1 7 → ¬ Snd shade q.1 7) := by
  rcases h with @⟨L, L', R, R', y, h₁, h₃, h₄, h₅, h₆, h₁', h₂', h₃', h₄', h₅', h₆', hL, hp, hy, hR, hR'⟩ | _
  · refine ⟨fun h => absurd h hL.1.ne', fun hne ⟨a, _, hS⟩ => ?_⟩
    have e := hR'.resolve_left hne
    have hc : Cells (st L R h₁ 0 h₃ h₄ h₅ h₆) (Equiv.refl _) := cells_st ⟨⟨by linarith [hL.1], hL.2⟩, risingBrim_right hR⟩
    refine blind_in (v := 0) hc e (.inr rfl) rfl (.inr rfl) ⟨fun q hq => ?_, fun j => ?_⟩ hS
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, Prod.ext rfl (sub_zero _).symm, fun _ h => ite_eq_right h⟩
    · exact ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (Prod.ext rfl (sub_zero _).symm) rfl⟩, fun _ h => ite_eq_right h⟩
  · exact ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- Places with the left leader outside are not sound. -/
theorem risingBrim_outside {x : Fin 8 → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) (h : 0 < offs (-(7 / 2)) (x 0).1) {j : Fin 8} {v : ℝ} {S : GridView 2} (hV : Shows shade x j v S) :
    ¬ Sound 8 (palette shade) S := fun hS => by
  obtain ⟨c, hcS, -⟩ := hV.all 0
  have h1 := (hS.1 _ baseL _ hcS (sideL.leads hc).2).2
  refine h1 ?_
  show Outside (-(7 / 2)) (x 0).1
  rw [offs_l] at h
  unfold Outside
  rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]
  linarith

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 shade_twice δ x₀ h₀} {t : ℕ}

/-- **No state of the run is over.** -/
theorem risingBrim_open (h : RisingBrimNow (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨hc, hs⟩ := risingBrim_side h
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := hc
  have l0 := sideL.leads hc
  have o0 : offs (-(7 / 2)) (plc r 1 0 t 0).1 ≤ 0 := by
    rcases hs with h | h
    · exact h.le
    · have : plc r 1 0 t = risingBrimPlaces := congrArg Prod.fst h
      rw [this]; show offs _ corner.1 ≤ 0; rw [offs_pt sideL, neg_zero]
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with @⟨L, L', R, R', y, h₁, h₃, h₄, h₅, h₆, h₁', h₂', h₃', h₄', h₅', h₆', hL, hp, hy, hR, hR'⟩ | _
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      rcases hp with hp | hp
      · exact not_clean ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _)
          (fun S hV => blind_in (cells_st ⟨⟨by linarith [hL.1], hL.2⟩, risingBrim_right hR⟩) hp hy rfl (.inl rfl) hV) hC
      · refine not_clean ex ey (fun i => if i = 0 then 1 else 0) (one_unit 0) (mix_one 0) (fun S hV => ?_) hC
        have hV : Shows shade (Function.update (st L R h₁ 0 h₃ h₄ h₅ h₆) 0 L') 0 0 S := hV
        rw [(upd _ 0).1.1] at hV
        exact blind_in (cells_st ⟨by rw [hp]; exact endL in_c.1, risingBrim_right hR⟩) hp hy rfl (.inl rfl) hV
    · refine not_clean (congrArg Prod.fst e) (congrArg Prod.snd e) (fun i => if i = 0 then 1 else 0) (one_unit 0) (mix_one 0) (fun S hV => ?_) hC
      have hV : Shows shade (Function.update risingBrimPlaces 0 risingBrimOut) 0 0 S := hV
      rw [(upd _ 0).1.1] at hV
      exact risingBrim_outside (cells_st ⟨endL ⟨le_rfl, by norm_num⟩, risingBrim_low_ends⟩) (by show 0 < offs _ risingBrimOut.1; rw [offs_pt sideL]; norm_num) hV
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    linarith
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases hs with h1 | h
    · exact absurd (hA.2.1 _ _ l0).1.1 (not_le.2 h1)
    · have ex : plc r 1 0 t = risingBrimPlaces := congrArg Prod.fst h
      obtain ⟨b, l, hl, hne⟩ := hA.2.2
      rw [ex] at hl hne
      exact hne (risingBrim_home hl)

/-- **There is no last step before the end of these states.** -/
theorem risingBrim_none (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (h : RisingBrimNow (plc r 1 0 t, tgt r 1 0 t))
    (h' : RisingBrimNow (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := (risingBrim_side h).1
  have home : ∀ i, r.Looks t i → (plc r 1 0 t 0).1 = -(7 / 2) → tgt r 1 0 (t + 1) i = plc r 1 0 t i := fun i hl h0 => by
    obtain ⟨a1, a2⟩ := hr i hl
    have e1 : tgt r 1 0 t = risingBrimAims := congrArg Prod.snd ((risingBrim_quiet h).1 h0)
    have e2 : tgt r 1 0 (t + 1) = risingBrimAims := congrArg Prod.snd ((risingBrim_quiet h').1 (by rw [← h0]; exact congrArg (fun z => (z 0).1) a1))
    rw [e2, ← e1]; exact a2
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, hS, hne, ht⟩)
  · exact hne (home g hl (hall _ _ (sideL.leads hc)))
  · rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have k := (risingBrim_quiet h').2
      simp only at k
      rw [(hr 7 hl).1] at k
      exact k hne hS
    · exact hne (home 0 hl hb)

end run

/-! ## 4. The run -/

section steps

variable {δ : ℝ} {x x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `RisingBrimNow`. -/
def RisingBrimComes (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 shade_twice δ first first_cells) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, RisingBrimNow (vis (r.state s))) ∧ Norm shade (r.state N) x y

theorem RisingBrimComes.move {p g : ℝ × ℝ} (a : RisingBrimComes δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z)
    (hx' : Function.update x i z = x') (hc : Cells x' (Equiv.refl _)) (h1 : RisingBrimNow (x', y)) : RisingBrimComes δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : RisingBrimNow (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', X, m'⟩ := move_ext (O := RisingBrimNow) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [X.old s h]; exact ok s h) fun h => X.ok s h hs, m'⟩

theorem RisingBrimComes.look {p : ℝ × ℝ} (a : RisingBrimComes δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Dest x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : RisingBrimNow (x, y')) : RisingBrimComes δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : RisingBrimNow (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', X, m', -⟩ := look_ext (O := RisingBrimNow) odd8 two_shades g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [X.old s h]; exact ok s h) fun h => X.ok s h hs, m'⟩

/-- The left leader at the distance `c₁` inside, the right one on its base column. -/
theorem risingBrim_in {v h₁ : ℝ} {R : ℝ × ℝ} (hR : R.1 = 7 / 2) : Cells (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ v) R h₁ 0 0 0 0 0) (Equiv.refl _) :=
  cells_st ⟨endL in_c.1, risingBrim_right hR⟩

theorem risingBrim_in_near {v h₁ : ℝ} {R : ℝ × ℝ} (hR : R.1 = 7 / 2) : ∀ b j, Leads (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ v) R h₁ 0 0 0 0 0) b j →
    Near (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ v) R h₁ 0 0 0 0 0 j).1 b := fun b j hl => by
  rcases lead_or (risingBrim_in hR) hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show |R.1 - 7 / 2| < 1 / 3; rw [hR, sub_self, abs_zero]; norm_num
  · exact near_L ⟨by linarith [nums.2.1], nums.2.2⟩

theorem risingBrim_in_offs (v : ℝ) : offs (-(7 / 2)) (SevenLastManyRoot.pt (-(7 / 2)) c₁ v).1 < 0 := by rw [offs_pt sideL]; linarith [nums.2.1]

/-- **The right leader dives on its base column**: no view of it is sound, and all followers are at `0`. -/
theorem risingBrim_dive : Dest (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR 0 0 0 0 0 0) 7 (7 / 2, -6) := by
  refine (look_break sideR (risingBrim_in (R := BR) rfl) (risingBrim_in_near (R := BR) rfl) (risingBrim_in_offs _) (by rw [offs_r]; show (7 / 2 : ℝ) - 7 / 2 ≤ 0; norm_num)
    fun v W hV => blind_in (risingBrim_in (R := BR) rfl) rfl (.inr rfl) rfl (.inr rfl) hV).1 (fun j hj => ?_) ⟨?_, ?_⟩
  · have := fol8.1 hj
    fin_cases j <;> first | rfl | exact absurd rfl this.1
  · show (-1 : ℝ) < 0; norm_num
  · show (0 : ℝ) ≤ 3 / 4; norm_num

/-- **The left leader goes level outwards**: no view of it is sound, and follower `1` is more than `3/4` under it. -/
theorem risingBrim_leave : Dest (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) risingBrimLow (-(5 / 4)) 0 0 0 0 0) 0 risingBrimOut := by
  refine (look_break sideL (risingBrim_in (R := risingBrimLow) rfl) (risingBrim_in_near (R := risingBrimLow) rfl) (risingBrim_in_offs _) (risingBrim_in_offs _).le
    fun v W hV => blind_in (risingBrim_in (R := risingBrimLow) rfl) rfl (.inr rfl) rfl (.inl rfl) hV).2 ⟨1, fol8.2 (by decide), ?_⟩
  show (-(5 / 4) : ℝ) + 3 / 4 < -(2 / 5); norm_num

/-- **Some run comes to the state of the last step.** -/
theorem risingBrim_comes (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : RisingBrimComes δ risingBrimPlaces risingBrimAims := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have a0 : RisingBrimComes δ first first := by
    obtain ⟨r, g, m⟩ := init five8 shade_twice δ first first_cells
    exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact .inn (inside _) (.inl rfl) (.inl rfl) rfl (.inl rfl), m⟩
  -- the left leader dives and passes the signal point of follower `1`
  have a1 : RisingBrimComes δ first (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR 0 0 0 0 0 0) :=
    a0.look 0 st_ends.1 st_ends.1 look_start (cell_l (endL in_c.1)) (wv' hδ (by norm_num) (by linarith) (by norm_num)) (upd _ 0).1.1 (risingBrim_in rfl)
      (.inn (inside _) (.inl rfl) (.inl rfl) rfl (.inl rfl))
  have a2 : RisingBrimComes δ ready (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR 0 0 0 0 0 0) :=
    a1.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 ready_cells (.inn (inside _) (.inr rfl) (.inr rfl) rfl (.inl rfl))
  -- follower `1` is called, and will be stopped at `-5/4`
  have a3 : RisingBrimComes δ ready (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR (-(5 / 4)) 0 0 0 0 0) := by
    refine a2.look 1 (z := (-(5 / 2), -(5 / 4))) st_foll.1.1 st_foll.1.1 look_one (cell_1 0) ?_ (upd (0, 0) _).2.1.1 (risingBrim_in rfl) (.inn (inside _) (.inr rfl) (.inr rfl) rfl (.inl rfl))
    obtain ⟨β, b0, b1, e⟩ := frac (v := 0) (v' := -(5 / 4)) (w := -(5 / 2)) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨β, b0, b1, by rw [way_f, e], .inr ?_⟩
    unfold Service.sqDist
    simp only
    nlinarith
  have a4 : RisingBrimComes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR 0 0 0 0 0 0) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR (-(5 / 4)) 0 0 0 0 0) :=
    a3.move 0 st_ends.1 st_ends.1 (SevenLastManyRoot.full _ _) (upd _ 0).1.1 (risingBrim_in rfl) (.inn (inside _) (.inr rfl) (.inr rfl) rfl (.inl rfl))
  -- the right leader dives, and is stopped at `-1`
  have a5 : RisingBrimComes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) BR 0 0 0 0 0 0) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) risingBrimLow (-(5 / 4)) 0 0 0 0 0) := by
    refine a4.look 7 (z := risingBrimLow) (p := (7 / 2, 0)) st_ends.2 st_ends.2 risingBrim_dive (cell_r (by constructor <;> norm_num)) ?_ (upd _ 0).1.2 (risingBrim_in rfl)
      (.inn (inside _) (.inl rfl) (.inr rfl) rfl (.inr rfl))
    obtain ⟨β, b0, b1, e⟩ := frac (v := 0) (v' := -1) (w := -6) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨β, b0, b1, by rw [way_f, e], .inr ?_⟩
    unfold Service.sqDist
    simp only
    nlinarith
  have a6 : RisingBrimComes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) risingBrimLow 0 0 0 0 0 0) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) risingBrimLow (-(5 / 4)) 0 0 0 0 0) :=
    a5.move 7 st_ends.2 st_ends.2 (SevenLastManyRoot.full _ _) (upd _ 0).1.2 (risingBrim_in rfl) (.inn (inside _) (.inl rfl) (.inr rfl) rfl (.inl rfl))
  have a7 : RisingBrimComes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) risingBrimLow (-(5 / 4)) 0 0 0 0 0)
      (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) risingBrimLow (-(5 / 4)) 0 0 0 0 0) :=
    a6.move 1 st_foll.1.1 st_foll.1.1 (SevenLastManyRoot.full _ _) (upd (0, 0) _).2.1.1 (risingBrim_in rfl) (.inn (inside _) (.inl rfl) (.inr rfl) rfl (.inl rfl))
  -- the left leader goes outwards, and is on its base column on the way
  have a8 : RisingBrimComes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) risingBrimLow (-(5 / 4)) 0 0 0 0 0) risingBrimAims :=
    a7.look 0 st_ends.1 st_ends.1 risingBrim_leave (cell_l (endL ⟨le_rfl, by norm_num⟩)) (SevenLastManyRoot.full' δ _ _) (upd _ 0).1.1
      (cells_st ⟨endL ⟨le_rfl, by norm_num⟩, risingBrim_low_ends⟩) (.inn (inside _) (.inl rfl) (.inr rfl) rfl (.inl rfl))
  exact a8.move 0 st_ends.1 st_ends.1 (SevenLastManyRoot.wh (by norm_num) (by linarith) (by linarith)) (upd _ 0).1.1 risingBrim_cells .last

/-- **The first last step** `t` of a run from the start `first`, with the places and targets named above; `l = 7` and `l' = 0`. -/
structure RisingBrimAt (r : Run five8 shade_twice δ first first_cells) (t : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (team five8 shade shade_twice first first_cells).1 r
  duo : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0
  frame : IsFrame 8 1 0 (Finset.univ.image (points first))
  start : plc r 1 0 0 = first ∧ tgt r 1 0 0 = first
  root : SevenLastOutsideOld.RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0
  opn : ∀ s ≤ t, ¬ Over r 1 0 s
  none : ∀ s < t, ¬ LastStep r 1 0 s
  last : LastStep r 1 0 t
  places : plc r 1 0 t = risingBrimPlaces
  targets : tgt r 1 0 t = risingBrimAims
  looks : r.Looks t 1
  next : plc r 1 0 (t + 1) = risingBrimPlaces ∧ tgt r 1 0 (t + 1) = st risingBrimOut risingBrimLow (-1) 0 0 0 0 0

theorem risingBrim_at (hδ : 0 < δ) (a : RisingBrimComes δ risingBrimPlaces risingBrimAims) : ∃ (r : Run five8 shade_twice δ first first_cells) (t : ℕ), RisingBrimAt r t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₁, N₁, g₁, ok, m⟩ := a
  obtain ⟨r₀, N, g, X, -, t, t1, htN, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 1) (d := (-(5 / 2), -1)) odd8 two_shades g₁ m (st_foll.1.1.trans st_foll.1.1.symm) risingBrim_look
    (cell_1 0) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd (0, 0) _).2.1.1 (cells_st ⟨endL ⟨le_rfl, by norm_num⟩, risingBrim_low_ends⟩) trivial trivial
  have hO : ∀ s ≤ t, RisingBrimNow (vis (r₀.state s)) := fun s hs => by
    rcases le_total s N₁ with h | h
    · rw [X.old s h]; exact ok s h
    · rw [hall s h hs]; exact .last
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 two_shades hδ hr
  have hF := (framed_points five8 first_cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 1 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, RisingBrimNow (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = risingBrimPlaces := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = risingBrimAims := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have xt' : plc r 1 0 (t + 1) = risingBrimPlaces := (congrArg Prod.fst (V (t + 1) htN)).trans (congrArg Prod.fst vt')
  have yt' : tgt r 1 0 (t + 1) = st risingBrimOut risingBrimLow (-1) 0 0 0 0 0 := (congrArg Prod.snd (V (t + 1) htN)).trans (congrArg Prod.snd vt')
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads risingBrim_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or risingBrim_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => risingBrim_open (nw s h)
  have e0 : plc r 1 0 0 = first := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = first := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => risingBrim_none (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W : offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 ∧ offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show first 7 = _ from st_ends.2, offs_r, show BR.1 = 7 / 2 from rfl, sub_self], by rw [show first 0 = _ from st_ends.1, offs_pt sideL]; linarith⟩
  have K := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W
  refine ⟨r, t, hr, D, hF, ⟨e0, f0⟩, K, no, nl, .inl ⟨1, ⟨by rw [xt]; exact risingBrim_inner.2 (by decide), L, ?_⟩, fun β p hp => by rw [xt] at hp ⊢; exact risingBrim_home hp⟩, xt, yt, L, xt', yt'⟩
  rw [yt', xt]
  intro h
  have h : (-1 : ℝ) = -(5 / 4) := congrArg Prod.snd h
  norm_num at h

end steps

/-! ## 5. The boundary event at this step -/

section event

variable {δ : ℝ} {r : Run five8 shade_twice δ first first_cells} {t : ℕ}

/-- What follower `1` reads: its own colour and the height `3/2`. -/
theorem risingBrim_views : Views shade risingBrimPlaces 1 1 (3 / 2) := by
  have e : (risingBrimPlaces 1).2 - row (3 / 2) (rk (palette shade) 1) = -(1 / 4) := by rw [shade_rk1, r2]; show (-(5 / 4) : ℝ) - _ = _; norm_num
  refine ⟨shade_mem 1, fun f hf h => ?_, ?_⟩
  · rcases risingBrim_gaps (risingBrim_foll h) with h' | h'
    · exact absurd h'.1 hf
    · rw [h'.2.1, abs_zero]; exact ⟨by norm_num, fun k => absurd rfl k⟩
  · rw [e]
    refine ⟨by rw [abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨-(7 / 2), 0, sideL.leads risingBrim_cells, by decide, .inl ⟨by norm_num, risingBrim_own⟩, fun k hk hf hck => ?_⟩⟩
    rw [shade_foll (risingBrim_foll hf) hk] at hck
    exact absurd hck (by decide)

/-- **`3/2` is the height read at this step.** -/
theorem RisingBrimAt.reads (h : RisingBrimAt r t) : Reads r 1 0 t (3 / 2) := by
  refine .inl ⟨1, 1, ⟨by rw [h.places]; exact risingBrim_inner.2 (by decide), h.looks, ?_⟩, by rw [h.places]; exact risingBrim_views⟩
  rw [h.next.2, h.places]
  intro k
  have k : (-1 : ℝ) = -(5 / 4) := congrArg Prod.snd k
  norm_num at k

/-- **The boundary event**, of the second kind: the left leader is `3/5` above the row `-1`, to which follower `1` is lifted from `-5/4`. -/
theorem RisingBrimAt.brim (h : RisingBrimAt r t) : RisingHueBrim r 1 0 (7 / 2) (-(7 / 2)) 7 0 1 1 (3 / 2) t := by
  have e : row (3 / 2) (rk (palette shade) 1) = -1 := by rw [shade_rk1, r2]; norm_num
  refine ⟨⟨?_, h.looks⟩, ⟨by rw [h.places]; rfl, by rw [h.places]; exact corner_1⟩, ⟨?_, by rw [h.targets, h.places]; rfl⟩, by rw [h.places]; exact risingBrim_views, .inr (by decide), ?_, .inr ?_⟩
  · show Inner 8 (plc r 1 0 0 1).1
    rw [h.start.1]
    exact (fol_iff five8 first_cells).1 (fol8.2 (by decide))
  · rw [h.targets]; show 0 < offs _ risingBrimOut.1; rw [offs_pt sideL]; norm_num
  · rw [h.places]; show (-(5 / 4) : ℝ) + 3 / 4 < -(2 / 5); norm_num
  · rw [h.places, h.next.2]
    show row (3 / 2) (rk (palette shade) 1) + 1 / 2 < -(2 / 5) ∧ -(2 / 5) ≤ row (3 / 2) (rk (palette shade) 1) + 3 / 4 ∧ (-(2 / 5) : ℝ) ≤ -1 + 3 / 4 ∧ (-1 : ℝ) ≤ row (3 / 2) (rk (palette shade) 1)
    rw [e]; norm_num

/-- A follower on its row is not follower `1`, and its row is `0`. -/
theorem RisingBrimAt.onRow (h : RisingBrimAt r t) {j : Fin 8} (hj : OnRow r 1 0 (7 / 2) (-(7 / 2)) 7 0 (3 / 2) t j) : j ≠ 1 ∧ rowOf shade (3 / 2) j = 0 := by
  obtain ⟨⟨hi, -⟩, hg⟩ := hj
  rw [h.places] at hi hg
  have hg : gap shade risingBrimPlaces (3 / 2) j = 0 := hg
  rcases risingBrim_gaps (risingBrim_inner.1 hi) with h' | h'
  · rw [h'.2.1] at hg; norm_num at hg
  · exact ⟨h'.1, h'.2.2.2⟩

/-- **`OutLeft` holds at this step**, for `l' = 0`: the half of the right leader has one colour. -/
theorem RisingBrimAt.outLeft (h : RisingBrimAt r t) : OutLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 (3 / 2) t := by
  refine ⟨h.brim.out.1, h.brim.out.2, by rw [h.places]; show (-(2 / 5) : ℝ) ≤ _; norm_num, ⟨(1 : Fin 8), by rw [h.places]; exact risingBrim_inner.2 (by decide), h.brim.low⟩, ?_, .inl (.inr (.inr (.inl ?_)))⟩
  · rintro ⟨k, _, -, hk⟩
    obtain ⟨hr, h1 | h1⟩ := hk k (.inl rfl)
    · have := h1 (1 : Fin 8) (by rw [h.places]; exact risingBrim_inner.2 (by decide))
      rw [h.places] at this
      have this : rowOf shade (3 / 2) k ≤ -(5 / 4) := this
      rw [(h.onRow hr).2] at this; norm_num at this
    · rw [h.places] at h1
      have h1 : rowOf shade (3 / 2) k + 3 / 4 < -(2 / 5) := h1
      rw [(h.onRow hr).2] at h1; norm_num at h1
  · rintro ⟨u, u', hu, hu', hne⟩
    rw [h.places] at hu hu'
    have c : ∀ {v : Fin 8}, SevenLastHomeWide.Mem risingBrimPlaces (7 / 2) v → shade v = 0 := fun {v} hv => by
      refine shade_foll (risingBrim_inner.1 hv.1) ?_
      rintro rfl
      have h2 : (0 : ℝ) ≤ -(5 / 2) * (7 / 2) := hv.2
      norm_num at h2
    exact hne ((c hu).trans (c hu').symm)

/-- **All other followers rest at `0`**, which is their row under `3/2`: their old targets are on one height, but not on the one that is read. -/
theorem RisingBrimAt.others (h : RisingBrimAt r t) {f : Fin 8} (hf : f ≠ 0 ∧ f ≠ 7) (h1 : f ≠ 1) : (plc r 1 0 t f).2 = 0 ∧ (tgt r 1 0 t f).2 = 0 := by
  rw [h.places, h.targets]; exact (risingBrim_others hf h1).2.2

/-- No foreign colour is read. -/
theorem RisingBrimAt.no_foreign (h : RisingBrimAt r t) : ¬ Foreign r 1 0 (3 / 2) t := by
  rintro ⟨i, a, ⟨hi, hl, -⟩, -, -, hg⟩
  have e := hl.1.symm.trans h.looks.1
  injection e with e
  subst e
  rw [h.places] at hg
  have hg : 1 / 2 < |gap shade risingBrimPlaces (3 / 2) 1| := hg
  rcases risingBrim_gaps (j := 1) (by decide) with h' | h'
  · rw [h'.2.1, abs_neg, abs_of_pos (by norm_num)] at hg; norm_num at hg
  · exact h'.1 rfl

/-- No old target is far. -/
theorem RisingBrimAt.no_far (h : RisingBrimAt r t) : ¬ FarAims r 1 0 (3 / 2) t := by
  rintro (⟨i, hi, hg⟩ | hn)
  · rw [h.places] at hi
    rw [h.targets] at hg
    have hg : gap shade risingBrimAims (3 / 2) i < -(1 / 4) := hg
    rcases risingBrim_gaps (risingBrim_inner.1 hi) with h' | h'
    · rw [h'.2.2] at hg; exact lt_irrefl _ hg
    · rw [h'.2.2.1] at hg; norm_num at hg
  · rw [h.places, h.targets] at hn
    have hn : 8 ≤ (Finset.univ.filter fun i : Fin 8 => Inner 8 (risingBrimPlaces i).1 ∧ gap shade risingBrimAims (3 / 2) i = -(1 / 4)).card + 6 := hn
    have : (Finset.univ.filter fun i : Fin 8 => Inner 8 (risingBrimPlaces i).1 ∧ gap shade risingBrimAims (3 / 2) i = -(1 / 4)) ⊆ {1} := fun i hi => by
      obtain ⟨-, hi, hg⟩ := Finset.mem_filter.1 hi
      rcases risingBrim_gaps (risingBrim_inner.1 hi) with h' | h'
      · exact Finset.mem_singleton.2 h'.1
      · rw [h'.2.2.1] at hg; norm_num at hg
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    omega

/-- **This step is not in the residual** `OutLess`, hence not in `RisingHueBack`. -/
theorem RisingBrimAt.no_outLess (h : RisingBrimAt r t) : ¬ SevenLastHomeOutFar.OutLess r 1 0 (7 / 2) (-(7 / 2)) 7 0 (3 / 2) t := fun k => k.old.far.elim h.no_foreign h.no_far

/-- **The start is over at some later time**, whatever the scheduler does after `t`. -/
theorem RisingBrimAt.over (hδ : 0 < δ) (h : RisingBrimAt r t) : ∃ u, t < u ∧ Over r 1 0 u := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((22 + 2 * δ) / δ)
  obtain ⟨J, hJ⟩ := exists_nat_ge (27 / δ)
  have hN := (div_le_iff₀ hδ).1 hN
  have hJ := (div_le_iff₀ hδ).1 hJ
  obtain ⟨T, hE⟩ := epochs_exist h.adm.2.1 (SevenLastHomeRest.restEpochs J N (SevenStartEnds.size δ (team five8 shade shade_twice first first_cells).1)) t
  have low : SevenLooseBreak.Low r 1 0 1 7 0 := by
    refine ⟨zero_le_one, fun g => ?_⟩
    rw [h.start.1]
    have e7 : (first 7).2 = 0 := rfl
    have e0 : (first 0).2 = 1 / 2 := rfl
    have : 0 ≤ (first g).2 := by
      fin_cases g <;> first | exact le_rfl | (show (0 : ℝ) ≤ 1 / 2; norm_num)
    rw [e7, e0]
    constructor <;> linarith
  have κ : (((palette shade).card : ℕ) : ℝ) = 2 := by rw [shade_card]; norm_num
  rcases SevenLastHomeOutFar.over_or_outLess h.duo (by show 8 ≤ 8; exact le_rfl) h.frame low
      (by show 1 + 6 * (((palette shade).card : ℕ) : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1); rw [κ, div_one]; linarith)
      (by show 1 + 8 * (((palette shade).card : ℕ) : ℝ) + 10 ≤ J * (δ / 1); rw [κ, div_one]; linarith)
      h.root (Nat.zero_le t) (fun v _ hv => h.none v hv) hE h.brim.home.1 h.brim.home.2 h.reads h.outLeft with ⟨u, -, hu⟩ | k
  · exact ⟨u, not_le.1 fun hut => h.opn u hut hu, hu⟩
  · exact absurd k h.no_outLess

end event

/-- **The boundary event occurs at a first last step** (eight robots, two colours, any least move `0 < δ ≤ 1/4`): an admitted run from rest in a frame, with no state over and no last step before `t`; at `t` both leaders are on their
base columns, the height `3/2` is read, `OutLeft` holds with `l = 7` and `l' = 0`, and the look of follower `1` is a `RisingHueBrim`.  All other followers have old targets on one height, `0`, which is not the height that is read.  The step
is not in `OutLess`, and the start is over later. -/
theorem risingBrim_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (r : Run five8 shade_twice δ first first_cells) (t : ℕ),
    EAdmitted (axesAt δ) (team five8 shade shade_twice first first_cells).1 r ∧ IsFrame 8 1 0 (Finset.univ.image (points first)) ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧
    SevenLastOutsideOld.RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧
    Reads r 1 0 t (3 / 2) ∧ OutLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 (3 / 2) t ∧ RisingHueBrim r 1 0 (7 / 2) (-(7 / 2)) 7 0 1 1 (3 / 2) t ∧
    (∀ f : Fin 8, f ≠ 0 ∧ f ≠ 7 → f ≠ 1 → (plc r 1 0 t f).2 = 0 ∧ (tgt r 1 0 t f).2 = 0) ∧
    ¬ SevenLastHomeOutFar.OutLess r 1 0 (7 / 2) (-(7 / 2)) 7 0 (3 / 2) t ∧ ∃ u, t < u ∧ Over r 1 0 u := by
  obtain ⟨r, t, h⟩ := risingBrim_at hδ (risingBrim_comes hδ hδ')
  exact ⟨r, t, h.adm, h.frame, h.duo, h.root, h.opn, h.none, h.last, h.reads, h.outLeft, h.brim, fun f h1 h2 => h.others h1 h2, h.no_outLess, h.over hδ⟩

end SevenLastHomeOutRisingBrim
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
