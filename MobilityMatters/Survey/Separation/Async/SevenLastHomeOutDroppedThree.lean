module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutDropped
public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightWearers

@[expose] public section

/-!
# Even teams, case B with both leaders home: `Dropped` is reached with three colours, `n = 8`

Hub task 7989, after 7963 (`SevenLastHomeOutDroppedReach.lean`) and 7941 (`SevenLastHomeOutDropped.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task, for the state alone.  An admitted run from idle robots reaches `Dropped`.  Item (2) is open.

`Dropped` (7924) is a condition on one state: the leader `l` rests exactly at `(b, H)`, looks and reads a service on `H`; its followers rest on `H` and have one colour; the leaders share a colour that no follower has; and a follower `f` of the other half is exactly on its own
row under `H` with an old target strictly below this row.  An *old target* is one from a look before the present state.  7963 proved that this needs three colours.

## The run

Eight robots `0, …, 7` from left to right with the colours `2 0 0 0 1 1 0 2`; `0` and `7` are the leaders, `l = 0`, `l' = 7`; `H = 0`; the ranks `1`, `2`, `3` have the rows `-3/2`, `-5/2`, `-7/2`.  At the start (`originₜ`) all robots are idle: `0` is at its end
`(-7/2, 0)`, `1`, `2`, `3`, `6` are on `0`, `4` and `5` are on their rows `-5/2`, and `7` is exactly at the signal point that sends `6` to the row of rank `3`.  The rank of `6` is `1`, so this signal is wrong.

1. `6` looks.  It does not see its own colour; with the colour `2` the places are a service, and it obeys: its target is `-7/2`.  It moves to `-3/2`, which is its own row, and is not activated again up to `σ`.
2. `7` looks.  With the true colours it is on no ray, the view is not good, and it breaks level outwards.  The move stops on the ray of follower `4`, strictly inside.
3. Now `4`, `5`, `6` are on their rows and `7` is on a ray: the places are a service on `0`.  At `σ` the leader `0` looks.  This state is `Dropped`, with `f = 6` and only this one old target.

**Not over up to `σ`** (`phase_openₜ`): at the start `7` is on no ray, so the places are not sound; once `6` has the target `-7/2`, the places are not sound with `6` at `-3` on its way, so the state is not clean.  `0` does not wait, and there is no homecoming, since `7` is
strictly inside.

## Status

`δ` is the least move.  *Step* is `hδ : 0 < δ` and `hδ' : δ ≤ 1/50`.  *Caught* is `h : Caughtₜ r σ`: what the run has at `σ` (admitted, idle start in a frame, `RestRooted` at `0`, not over up to `σ`, the places and the targets at `σ`, and that `0` looks).  *Cells* is `hc` (the
robots are in their cells), *View* is `hV` (`W` is a view of the places `x`), with `hj` where the looking robot is a leader.

| Statement | Hypotheses | Status |
|---|---|---|
| **`dropped_reached`**, item (1) | Step | PROVED: an admitted run and a time `σ` with `Dropped`; exactly three colours; `n = 8`; not over up to `σ`; exactly one old target, that of `6`, `2` below its own row; `7` strictly inside |
| **`not_neverDropped`**, item (1), "it cannot occur" | none | PROVED: `NeverDropped` is false |
| `caught_reachedₜ` | Step | PROVED: a run and a time with `Caughtₜ` |
| `Caughtₜ.dropped`; `Caughtₜ.regained`, `.aloft`, `.stand`, `.low`, `.only`, `.left`, `.foll` | Caught | PROVED, one state |
| `arrivesₜ` | Step | PROVED: the run up to the last places |
| `Arrivesₜ.zero` | none | PROVED: the run of no events |
| `Arrivesₜ.move` | `a` (a run so far), `hp`, `hg` (place and target), `h` (a part of the way), `hx'`, `hc`, `h1` (the new state is in `Phaseₜ`) | PROVED: one more move |
| `Arrivesₜ.look` | `a`, `hp`, `hy` (the robot rests), `hd`, `hcd` (its destination, in its cell), `h` (full way, or at least `δ`), `hy'`, `hc`, `h1` | PROVED: one more look |
| `phase_openₜ` | `h : Phaseₜ` | PROVED: not over, one state |
| `not_cleanₜ` | `ex`, `ey` (places and targets), `s`, `hs`, `hz` (`z` are places on the ways), `hB` (`z` is not sound) | PROVED, one state |
| `Phaseₜ.inn` | `hu` (`7` is strictly inside, near), `h6` (`6` is on `0` or on its row) | PROVED |
| `goes_6ₜ`, `goes_outₜ` | none | PROVED: the two looks |
| `end_postₜ`, `end_teamₜ`; `end_viewₜ` | none; `hp` (`p` is a leader) | PROVED: the last places are a service on `0` |
| `blind_wrongₜ` | Cells, View, `h0`, `h1`, `h5` (heights of `0`, `1`, `5`), `h` (`7` is at the wrong signal point) | PROVED: not sound |
| `blind_lowₜ` | Cells, View, `h0`, `h1`, `h6` (heights of `0`, `1`, `6`) | PROVED: not sound |
| `levelₜ` | Cells, View (any looking robot), `h0`, `hX` (a service on `Y`) | PROVED: the height is at most `1/3` from `0` |
| `flatₜ`, `haltₜ_nums`, `moreₜ`, `ends_wrongₜ`, `ends_stopₜ`, `near_BLₜ`, `sixₜ`, `threeₜ`, `twiceₜ`, `palₜ`, `cardₜ`, `rank0ₜ`, `rank1ₜ`, `memₜ` | none | PROVED: numbers and colours |
| `sg₂ₜ`, `sg₃ₜ` | `S` (a half) | PROVED: two signal points |
| `rowOf0ₜ`, `rowOf1ₜ` | `h` (the colour of `j`) | PROVED: the rows |
| `post_ofₜ` | `T` (places of a service for `hue₃` of `SevenLastManyEightWearers.lean`) | PROVED: the same for `tintₜ` |
| `NeverDropped`, `Caughtₜ`, `Arrivesₜ`, `Phaseₜ`, `Destₜ`, `tintₜ`, `originₜ`, `endₜ`, `endₜ'`, `wrongₜ`, `stopₜ`, `haltₜ`, `C₅ₜ`, `S₅ₜ` | | DEFINED |

No theorem is only stated.  The run was found by hand, from the run of `SevenLastHomeOutStuck.lean`; no search and no simulation was run.  Everything in the table is a proof.

## What this says about 7941

`dropped_ends` of 7941 is about states that do occur, before the start is over.  So `Dropped` cannot be removed from the residuals by an exclusion for all admitted runs from rest.

**Not covered here**, neither proved nor refuted:

* **`Dropped` with the history of case B**: a first last step `t` with both leaders home and the target of `l'` strictly outside, and after it, in this order, a last signal that lifts a follower, a false start, `Halfway`, `Lift` and `Dropped`, as `OutDropped` of 7924 asks.
  The run here starts with a wrong signal and is not shown to have any of this.
* **Item (2), strictness of `HomeMet` in `HomeDropped`** with three colours or more: it needs such a history, and also that the run is not `HomeMet`.
* **`Dropped` with `l'` at its end `(b', H)`** (the second case of its definition): in the run here `l'` rests strictly inside, on a ray.
* **Four colours or more, and `n ≥ 10`**: no run is given.  Two colours are excluded by 7963.
* **`δ > 1/50`**: no run is given.
* **Whether `HomeMet` itself occurs**; `Called` and `InLess` are their own tasks.  `Halfway` and `Lift` at or after a first last step: nothing is said.
* Everything else that 7941 lists as open is taken over: a leader off its base column at `t`, case C, `n = 6`, odd teams, case A2.1.  So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutDroppedThree

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (homeAt_iff waitAt_iff view_pts)
open SevenMixed (Duo)
open SevenRowGroups (offs_base Fol colOf Shows fol_iff at_col shows_lead)
open SevenRowsNear (foll_of shown)
open SevenPoor (In desc_sig called_step)
open SevenNotRich (points framed_points team)
open SevenSeenInside (seenBy)
open SevenLooseRun (Run Norm vis look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 baseR s₁ c₁ nums cell_r fol8 offs_l r1 r2 Ends)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyRoot (Post Side sideR sideL offs_pt cols st upd st_ends st_foll cells_st lead_or pt_R part_zero no_fol0 way_f BL ends_B endR near_st near_R in_c cell_6 full full' wh' in_of near_pt)
open SevenLastManyEightWearers (c₂ s₂ c₆ more₃ sig_at₃ sg₁₃ pt_inj row_3 way_at Served₃ post_mk₃ pal₃ rank0 rank1 rank2 card₃)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutHalfway (InHalf)
open SevenLastHomeOutLift (Stand Aloft Regained)
open SevenLastHomeOutRegained (Stale Fits not_final)
open SevenLastHomeOutStale (Skewed)
open SevenLastHomeOutSkewed (Dropped)

/-! ## 1. The colours and the signal points -/

/-- **The colours**, from left to right: the leaders have colour `2`, which no follower has; the followers of the left half have colour `0`; those of the right half have the colours `1 1 0`. -/
def tintₜ : Fin 8 → Fin 3 := ![2, 0, 0, 0, 1, 1, 0, 2]

theorem threeₜ : ∃ i j : Fin 8, tintₜ i ≠ tintₜ j := by decide
theorem twiceₜ : ∀ i : Fin 8, ∃ j, j ≠ i ∧ tintₜ j = tintₜ i := by decide
theorem palₜ : palette tintₜ = Finset.univ := by unfold palette; decide
theorem cardₜ : (palette tintₜ).card = 3 := by rw [palₜ]; rfl
theorem rank0ₜ : rk (palette tintₜ) 0 = 1 := by rw [palₜ]; unfold rk; decide
theorem rank1ₜ : rk (palette tintₜ) 1 = 2 := by rw [palₜ]; unfold rk; decide
theorem memₜ (a : Fin 3) : a ∈ palette tintₜ := by rw [palₜ]; exact Finset.mem_univ a

theorem rowOf0ₜ (X : ℝ) {j : Fin 8} (h : tintₜ j = 0) : rowOf tintₜ X j = X - 3 / 2 := by show row X (rk (palette tintₜ) (tintₜ j)) = _; rw [h, rank0ₜ, r1]
theorem rowOf1ₜ (X : ℝ) {j : Fin 8} (h : tintₜ j = 1) : rowOf tintₜ X j = X - 5 / 2 := by show row X (rk (palette tintₜ) (tintₜ j)) = _; rw [h, rank1ₜ, r2]

/-- Places of a service depend on the palette only, not on who has which colour. -/
theorem post_ofₜ {κ : Fin 8 → Fin 3} {X : ℝ} {x : Fin 8 → ℝ × ℝ} (T : Post (Equiv.refl _) SevenLastManyEightWearers.hue₃ κ X x) : Post (Equiv.refl _) tintₜ κ X x := by
  obtain ⟨h1, h2, h3, h4⟩ := T
  have e : palette tintₜ = palette SevenLastManyEightWearers.hue₃ := palₜ.trans pal₃.symm
  exact ⟨h1, by rw [e]; exact h2, h3, by rw [e]; exact h4⟩

/-- `cos (5π/24) / 3` and `sin (5π/24) / 3`. -/
def C₅ₜ : ℝ := Real.cos (5 * (Real.pi / 24)) / 3
@[inherit_doc C₅ₜ] def S₅ₜ : ℝ := Real.sin (5 * (Real.pi / 24)) / 3

theorem moreₜ : C₅ₜ < c₁ ∧ 0 < S₅ₜ ∧ C₅ₜ ^ 2 + S₅ₜ ^ 2 = 1 / 9 := by
  have p := Real.pi_pos
  have a1 : Real.cos (5 * (Real.pi / 24)) < Real.cos (Real.pi / 8) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a3 : 0 < Real.sin (5 * (Real.pi / 24)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have e0 := Real.sin_sq_add_cos_sq (5 * (Real.pi / 24))
  unfold C₅ₜ S₅ₜ c₁
  exact ⟨by linarith, by linarith, by linear_combination e0 / 9⟩

variable {b X Y u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

/-- The signal point of the second follower for the rank `2`. -/
theorem sg₂ₜ (S : Side b l f₁ f₂ f₃) : sig 8 3 b X (colOf (Equiv.refl _) f₂) 2 = SevenLastManyRoot.pt b C₅ₜ (X - S₅ₜ) := by
  have h1 := sig_at₃ (X := X) S 1 2
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by push_cast; ring] at h1
  rw [show (3 * ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / 24) = 5 * (Real.pi / 24) by push_cast; ring] at h1
  rw [(cols S).2.1]
  exact h1

/-- The signal point of the third follower for the rank `2`. -/
theorem sg₃ₜ (S : Side b l f₁ f₂ f₃) : sig 8 3 b X (colOf (Equiv.refl _) f₃) 2 = SevenLastManyRoot.pt b (1 / 6) (X - c₆) := by
  have h2 := sig_at₃ (X := X) S 2 2
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by push_cast; ring,
    show (3 * ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / 24) = Real.pi / 2 - Real.pi / 6 by push_cast; ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_pi_div_six,
    show (1 / 2 / 3 : ℝ) = 1 / 6 by norm_num] at h2
  rw [(cols S).2.2]
  exact h2

/-! ## 2. The places that are not sound -/

/-- With the left leader at its end a service has its height at most `1/3` from it. -/
theorem levelₜ {j : Fin 8} {S : GridView 3} (hc : Cells x (Equiv.refl _)) (h0 : (x 0).2 = 0) (hV : Shows tintₜ x j v S) (hX : InService 8 (palette tintₜ) S Y) : |0 - v - Y| ≤ 1 / 3 := by
  have hl := sideL.leads hc
  obtain ⟨c, hcS, -⟩ := hV.all 0
  rcases hX.2.2 _ hl.1 _ hcS hl.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
  · have h : (x 0).2 - v = Y := congrArg Prod.snd h
    rw [← h, h0, sub_self, abs_zero]; norm_num
  · have e2 : (x 0).2 - v - Y = s * ((sigOf 8 (palette tintₜ) (-(7 / 2)) Y q).2 - Y) := e2
    have e3 : (sigOf 8 (palette tintₜ) (-(7 / 2)) Y q).2 - Y = -(Real.sin (ang 8 (palette tintₜ).card (-(7 / 2)) q.1.1 (rk (palette tintₜ) q.2)) / 3) := by unfold sigOf sig; ring
    rw [h0] at e2
    rw [e2, e3, abs_mul, abs_of_nonneg s0, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.abs_sin_le_one (ang 8 (palette tintₜ).card (-(7 / 2)) q.1.1 (rk (palette tintₜ) q.2))
    have h2 := abs_nonneg (Real.sin (ang 8 (palette tintₜ).card (-(7 / 2)) q.1.1 (rk (palette tintₜ) q.2)))
    nlinarith

/-- **Follower `6` at `-3`**, with the left leader and follower `1` on `0`: not sound, wherever the right leader is. -/
theorem blind_lowₜ (hc : Cells x (Equiv.refl _)) (h0 : (x 0).2 = 0) (h1 : (x 1).2 = 0) (h6 : (x 6).2 = -3) {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows tintₜ x j v W) :
    ¬ Sound 8 (palette tintₜ) W := by
  have i1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have i6 : Fol (Equiv.refl (Fin 8)) 6 := fol8.2 (by decide)
  have m1 := shown five8 hc hV i1 (by rcases hj with rfl | rfl <;> decide)
  have m6 := shown five8 hc hV i6 (by rcases hj with rfl | rfl <;> decide)
  have t1 : tintₜ 1 = 0 := by decide
  have t6 : tintₜ 6 = 0 := by decide
  rintro ⟨-, Y, hX | hX⟩
  · have h3 := abs_le.1 (levelₜ hc h0 hV hX)
    rcases hX.2.1 _ m6 (foll_of five8 hc i6) with (h4 | h4) | ⟨-, -, -, ⟨h4, -⟩, -⟩
    · have h4 : (x 6).2 - v = Y := h4; rw [h6] at h4; linarith [h3.1, h3.2]
    · have h4 : (x 6).2 - v = row Y (rk (palette tintₜ) (tintₜ 6)) := h4
      rw [t6, rank0ₜ, r1, h6] at h4; linarith [h3.1, h3.2]
    · have h4 : row Y (rk (palette tintₜ) (tintₜ 6)) < (x 6).2 - v := h4
      rw [t6, rank0ₜ, r1, h6] at h4; linarith [h3.1, h3.2]
  · have h3 : |(x 1).2 - v - row Y (rk (palette tintₜ) (tintₜ 1))| ≤ 1 / 4 := (hX.1 _ m1 (foll_of five8 hc i1)).1
    have h5 : |(x 6).2 - v - row Y (rk (palette tintₜ) (tintₜ 6))| ≤ 1 / 4 := (hX.1 _ m6 (foll_of five8 hc i6)).1
    rw [t1, rank0ₜ, r1, h1, abs_le] at h3
    rw [t6, rank0ₜ, r1, h6, abs_le] at h5
    linarith [h3.1, h3.2, h5.1, h5.2]

/-- **The right leader at the signal point of follower `6` for the wrong rank `3`**, with the left leader and `1` on `0` and `5` on its row: it is on no ray of the true colours, and the places are not sound. -/
theorem blind_wrongₜ (hc : Cells x (Equiv.refl _)) (h0 : (x 0).2 = 0) (h1 : (x 1).2 = 0) (h5 : (x 5).2 = -(5 / 2)) (h : x 7 = SevenLastManyRoot.pt (7 / 2) c₁ (-s₁)) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {W : GridView 3} (hV : Shows tintₜ x j v W) : ¬ Sound 8 (palette tintₜ) W := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6⟩, p7, n2, n6⟩ := more₃
  obtain ⟨q1, q2, q3⟩ := moreₜ
  have hl := sideR.leads hc
  have i1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have i5 : In (Equiv.refl (Fin 8)) (7 / 2) 5 := sideR.mem.2 (by decide)
  have m1 := shown five8 hc hV i1 (by rcases hj with rfl | rfl <;> decide)
  have m5 := shown five8 hc hV i5.1 (by rcases hj with rfl | rfl <;> decide)
  have t1 : tintₜ 1 = 0 := by decide
  have t5 : tintₜ 5 = 1 := by decide
  rintro ⟨-, Y, hX | hX⟩
  · have h3 := abs_le.1 (levelₜ hc h0 hV hX)
    have eY : 0 - v = Y := by
      rcases hX.2.1 _ m5 (foll_of five8 hc i5.1) with (h4 | h4) | h4
      · have h4 : (x 5).2 - v = Y := h4; rw [h5] at h4; linarith [h3.1, h3.2]
      · have h4 : (x 5).2 - v = row Y (rk (palette tintₜ) (tintₜ 5)) := h4
        rw [t5, rank1ₜ, r2, h5] at h4; linarith
      · have h5 := desc_sig five8 hc hl i5 hV rfl h4
        have h5 : ((x 7).1, (x 7).2 - v) = sig 8 (palette tintₜ).card (7 / 2) Y (colOf (Equiv.refl _) 5) (rk (palette tintₜ) (tintₜ 5)) := h5
        rw [t5, rank1ₜ, cardₜ, sg₂ₜ sideR, h] at h5
        have h6 : SevenLastManyRoot.pt (7 / 2) c₁ (-s₁ - v) = SevenLastManyRoot.pt (7 / 2) C₅ₜ (Y - S₅ₜ) := h5
        linarith [(pt_inj sideR h6).1]
    have ab : (x 7).1 = 7 / 2 - c₁ := by rw [h, pt_R]
    have yy : (x 7).2 = -s₁ := by rw [h]; rfl
    obtain ⟨c, hcS, -⟩ := hV.all 7
    rcases hX.2.2 _ hl.1 _ hcS hl.2 with h4 | ⟨p, hp, hf, ho, ⟨t, t0, t1', h4, h5⟩, -⟩
    · have h4 : (x 7).1 = 7 / 2 := congrArg Prod.fst h4
      linarith
    obtain ⟨k, hk, hkc⟩ := hV.back p hp
    have hpi : p.1.1 = (x k).1 := by rw [hk]
    rw [hpi] at hf ho
    have hkf := in_of sideR hc hl (by rw [h]; exact near_pt sideR (by linarith) c1) hf ho
    have nj : k ≠ j := fun e => by
      have := fol8.1 hkf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
    have hp2 : p.2 = tintₜ k := hkc ((fol_iff five8 hc).1 hkf.1) nj
    have h4 : (x 7).1 - 7 / 2 = t * ((sigOf 8 (palette tintₜ) (7 / 2) Y p).1 - 7 / 2) := h4
    have h5 : (x 7).2 - v - Y = t * ((sigOf 8 (palette tintₜ) (7 / 2) Y p).2 - Y) := h5
    have so : sigOf 8 (palette tintₜ) (7 / 2) Y p = sig 8 3 (7 / 2) Y (colOf (Equiv.refl _) k) (rk (palette tintₜ) (tintₜ k)) := by
      unfold sigOf; rw [hpi, hp2, at_col five8 hc hkf.1, cardₜ]
    have key : ∀ C D : ℝ, sigOf 8 (palette tintₜ) (7 / 2) Y p = SevenLastManyRoot.pt (7 / 2) C (Y - D) → 0 < D → C ^ 2 + D ^ 2 = 1 / 9 → C ≠ c₁ → False := fun C D e hD hCD hC => by
      rw [e, pt_R] at h4 h5
      have h4 : (x 7).1 - 7 / 2 = t * (7 / 2 - C - 7 / 2) := h4
      have h5 : (x 7).2 - v - Y = t * (Y - D - Y) := h5
      rw [ab] at h4; rw [yy] at h5
      exact SevenLastManyRoot.no_ray (y := -s₁) t0 t1' hD hCD hC (by linear_combination -h4) (by linear_combination eY - h5) (.inr (.inl rfl))
    rcases sideR.mem.1 hkf with rfl | rfl | rfl
    · rw [show tintₜ 6 = 0 by decide, rank0ₜ, (sg₁₃ sideR).1] at so; exact key _ _ so p3 n2 p1.ne'
    · rw [t5, rank1ₜ, sg₂ₜ sideR] at so; exact key _ _ so q2 q3 q1.ne
    · rw [show tintₜ 4 = 1 by decide, rank1ₜ, sg₃ₜ sideR] at so; exact key _ _ so (by linarith) (by linarith) (by linarith)
  · have h3 : |(x 1).2 - v - row Y (rk (palette tintₜ) (tintₜ 1))| ≤ 1 / 4 := (hX.1 _ m1 (foll_of five8 hc i1)).1
    have h4 : |(x 5).2 - v - row Y (rk (palette tintₜ) (tintₜ 5))| ≤ 1 / 4 := (hX.1 _ m5 (foll_of five8 hc i5.1)).1
    rw [t1, rank0ₜ, r1, h1, abs_le] at h3
    rw [t5, rank1ₜ, r2, h5, abs_le] at h4
    linarith [h3.1, h3.2, h4.1, h4.2]

/-! ## 3. The two looks -/

/-- The destination of the look of `i` at the places `x` is `d`. -/
def Destₜ (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) tintₜ i Q → GridStep 1 8 (palette tintₜ) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- The right leader at the signal point that sends follower `6` to the row of rank `3`. -/
abbrev wrongₜ : ℝ × ℝ := SevenLastManyRoot.pt (7 / 2) c₁ (-s₁)
/-- The distance from the base at which the right leader stops, on the ray of follower `4`. -/
def haltₜ : ℝ := s₁ / c₆ * (1 / 6)
/-- The stop of the right leader. -/
abbrev stopₜ : ℝ × ℝ := SevenLastManyRoot.pt (7 / 2) haltₜ (-s₁)

theorem haltₜ_nums : (0 < haltₜ ∧ haltₜ ≤ 2 / 15) ∧ (0 < s₁ / c₆ ∧ s₁ / c₆ ≤ 1) := by
  obtain ⟨⟨s0, s1⟩, -⟩ := nums
  obtain ⟨-, ⟨p5, -⟩, -⟩ := more₃
  have p : 0 < c₆ := by linarith
  have q : s₁ / c₆ ≤ 4 / 5 := (div_le_iff₀ p).2 (by linarith)
  have q0 : 0 < s₁ / c₆ := div_pos s0 p
  unfold haltₜ
  exact ⟨⟨by linarith, by linarith⟩, q0, by linarith⟩

/-- **The start**: `4` and `5` on their rows, the other followers on `0`, the left leader at its end, the right one at `wrongₜ`. -/
abbrev originₜ : Fin 8 → ℝ × ℝ := st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) 0
/-- **The places at the end**, and the targets: only `6` has a target that is not its place. -/
abbrev endₜ : Fin 8 → ℝ × ℝ := st BL stopₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(3 / 2))
@[inherit_doc endₜ] abbrev endₜ' : Fin 8 → ℝ × ℝ := st BL stopₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(7 / 2))

theorem ends_wrongₜ : Ends BL wrongₜ := ⟨ends_B.1, endR in_c.1⟩
theorem ends_stopₜ : Ends BL stopₜ := by
  obtain ⟨⟨h0, h1⟩, -⟩ := haltₜ_nums
  exact ⟨ends_B.1, endR ⟨by linarith, by linarith⟩⟩
theorem near_BLₜ : Near BL.1 (-(7 / 2)) := by unfold Near BL; norm_num

/-- The left half of all places of the run: the leader at its end, the followers on `0`. -/
theorem flatₜ {κ : Fin 8 → Fin 3} {R : ℝ × ℝ} {h₄ h₅ h₆ : ℝ} : Served₃ κ 0 (st BL R 0 0 0 h₄ h₅ h₆) (-(7 / 2)) 0 1 2 3 := by
  refine ⟨1, 0, le_rfl, zero_le_one, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h (by decide), .inl rfl, .inl rfl, .inl rfl⟩
  rw [st_ends.1]; unfold onWay BL; exact Prod.ext (by simp) (by simp)

/-- **Follower `6` obeys the signal for the wrong rank `3`**: with the colour `2` for its own it reads a service. -/
theorem goes_6ₜ : Destₜ originₜ 6 (5 / 2, -(7 / 2)) := fun Q s hQ hG => by
  have hc : Cells originₜ (Equiv.refl _) := cells_st ends_wrongₜ
  have k6 : Function.update tintₜ 6 2 6 = 2 := by decide
  have k5 : Function.update tintₜ 6 2 5 = 1 := by decide
  have k4 : Function.update tintₜ 6 2 4 = 1 := by decide
  have hκ : ∀ j, j ≠ 6 → Function.update tintₜ 6 2 j = tintₜ j := fun j hj => Function.update_of_ne hj _ _
  have e : wrongₜ = SevenLastManyRoot.pt (7 / 2) c₁ (0 - s₁) := by rw [zero_sub]
  have T : Post (Equiv.refl _) tintₜ (Function.update tintₜ 6 2) 0 originₜ := post_ofₜ (post_mk₃ hc ⟨3, 5, by decide, by decide, by decide⟩ flatₜ (by
    refine ⟨6, 1, zero_le_one, le_rfl, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h (by decide), .inl rfl, .inr ?_, .inr ?_⟩
    · rw [k6, rank2, (sg₁₃ sideR).2, way_at, one_mul, one_mul, ← e]; rfl
    · rw [k5, rank1, r2]; show -(5 / 2 : ℝ) = _; norm_num
    · rw [k4, rank1, r2]; show -(5 / 2 : ℝ) = _; norm_num))
  have H : SevenPoor.Called (Equiv.refl _) tintₜ originₜ (7 / 2) 6 0 3 := by
    refine ⟨baseR, sideR.mem.2 (by decide), by norm_num, by rw [cardₜ], ⟨7, sideR.leads hc, ?_⟩, fun g hg hb => ?_⟩
    · rw [cardₜ, (sg₁₃ sideR).2, ← e]; rfl
    · obtain ⟨-, -, -, -, -, -, -, -, -, h5⟩ := T.lead _ baseR
      have := h5 g hb
      rw [hκ g hg] at this
      exact this
  have h6 : (originₜ 6).2 = 0 := rfl
  rw [called_step five8 odd8 hc H (by rw [row_3, h6]; norm_num) h6.le hQ (T.gate five8 odd8 hκ hQ) hG, row_3]
  exact Prod.ext rfl (by simp only; ring)

/-- **The right leader reads no service and breaks level outwards**: `4` and `5` are far below it. -/
theorem goes_outₜ : Destₜ (st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(3 / 2))) 7 (SevenLastManyRoot.pt (7 / 2) (-(1 / 2)) (-s₁)) := fun Q s hQ hs => by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have hc : Cells (st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ends_wrongₜ
  have near := near_st near_BLₜ (near_R (v := -s₁) ⟨by linarith, c1⟩) hc
  have h : st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) 7 = SevenLastManyRoot.pt (7 / 2) c₁ (-s₁) := rfl
  have h4 : (st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) 4).2 = -(5 / 2) := rfl
  have blind : ∀ (v : ℝ) (W : GridView 3), Shows tintₜ (st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(3 / 2))) 7 v W → ¬ Sound 8 (palette tintₜ) W :=
    fun v W hV => blind_wrongₜ hc rfl rfl rfl rfl (.inr rfl) hV
  generalize st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) = x at *
  have hl := sideR.leads hc
  have on : offs (7 / 2) (x 7).1 = -c₁ := by rw [h, offs_pt sideR]
  have yy : (x 7).2 = -s₁ := by rw [h]; rfl
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · have := (((homeAt_iff hv).1 h).2.1 _ _ hl).1.1
    rw [on] at this; linarith
  · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
    rw [on] at this; linarith
  · exact absurd hl.2 (h' _ hl.1)
  obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
  rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  · exact absurd hS (blind _ _ (shows_lead hQ k))
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact near b' j ⟨hb', hw⟩
  rw [hT] at hw
  have hw := hw _ (hQ.mem (j := 4) (by decide)) (foll_of five8 hc (fol8.2 (by decide)))
  have hw : w ≤ (x 4).2 - (x 7).2 := hw
  rw [h4, yy] at hw
  unfold BreakAt at hB
  rw [on, cardₜ] at hB
  push_cast at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
  · linarith
  · linarith
  · unfold outward
    rw [ite_eq_right sideR.sign.1, yy]
    exact Prod.ext (by show (7 / 2 : ℝ) + Real.sign (7 / 2) / 2 = 7 / 2 - Real.sign (7 / 2) * -(1 / 2); ring) (zero_add _)
  · exact absurd ⟨by linarith, by linarith⟩ h2

/-- **The last places are those of a service on `0`** for the true colours: the right leader is on the ray of `4`. -/
theorem end_postₜ : Post (Equiv.refl _) tintₜ tintₜ 0 endₜ := by
  obtain ⟨-, q0, q1⟩ := haltₜ_nums
  obtain ⟨-, ⟨p5, -⟩, -⟩ := more₃
  have e6 : (-(3 / 2) : ℝ) = row 0 (rk (palette SevenLastManyEightWearers.hue₃) (tintₜ 6)) := by rw [show tintₜ 6 = 0 by decide, rank0, r1]; norm_num
  have e5 : (-(5 / 2) : ℝ) = row 0 (rk (palette SevenLastManyEightWearers.hue₃) (tintₜ 5)) := by rw [show tintₜ 5 = 1 by decide, rank1, r2]; norm_num
  have e4 : (-(5 / 2) : ℝ) = row 0 (rk (palette SevenLastManyEightWearers.hue₃) (tintₜ 4)) := by rw [show tintₜ 4 = 1 by decide, rank1, r2]; norm_num
  refine post_ofₜ (post_mk₃ (cells_st ends_stopₜ) ⟨3, 5, by decide, by decide, by decide⟩ flatₜ ⟨4, s₁ / c₆, q0.le, q1, .inr (.inr rfl), ?_, fun _ => e6, fun _ => e5, .inr e6, .inr e5, .inr e4⟩)
  rw [show tintₜ 4 = 1 by decide, rank1, sg₃ₜ sideR, way_at, div_mul_cancel₀ _ (by linarith : (0 : ℝ) < c₆).ne', zero_sub]
  rfl

theorem end_teamₜ : Team endₜ tintₜ (Equiv.refl _) := end_postₜ.team five8 odd8 threeₜ twiceₜ

/-- A leader reads a service on `0` at the last places. -/
theorem end_viewₜ {p : Fin 8} (hp : p = 0 ∨ p = 7) : InService 8 (palette tintₜ) (seenBy tintₜ endₜ p 0) 0 := by
  have nl := no_fol0 hp
  exact end_postₜ.service five8 odd8 (fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, rfl, fun hj => ite_eq_right fun e : j = p => nl (e ▸ hj)⟩)
    fun j => ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩, fun hj => ite_eq_right fun e : j = p => nl (e ▸ hj)⟩

/-! ## 4. The states of the run, and why the start is not over -/

section states

variable {δ : ℝ} {t : ℕ}

/-- **The states of the run**: (one) the places of the start; (two) follower `6` has the target `-7/2`, and the right leader is strictly inside. -/
inductive Phaseₜ : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop
  | one {y : Fin 8 → ℝ × ℝ} : Phaseₜ (originₜ, y)
  | two {R R' : ℝ × ℝ} {h₆ : ℝ} (hR : 7 / 2 - 1 / 3 < R.1 ∧ R.1 < 7 / 2) (h6 : h₆ = 0 ∨ h₆ = -(3 / 2)) :
      Phaseₜ (st BL R 0 0 0 (-(5 / 2)) (-(5 / 2)) h₆, st BL R' 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(7 / 2)))

theorem Phaseₜ.inn {h₆ : ℝ} {R' : ℝ × ℝ} (hu : 0 < u ∧ u < 1 / 3) (h6 : h₆ = 0 ∨ h₆ = -(3 / 2)) :
    Phaseₜ (st BL (SevenLastManyRoot.pt (7 / 2) u v) 0 0 0 (-(5 / 2)) (-(5 / 2)) h₆, st BL R' 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(7 / 2))) :=
  .two (by rw [pt_R]; exact ⟨by show _ < 7 / 2 - u; linarith [hu.2], by show 7 / 2 - u < _; linarith [hu.1]⟩) h6

/-- If the robots can come to places `z` that are not sound, the state is not clean. -/
theorem not_cleanₜ {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 twiceₜ δ x₀ h₀} {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y)
    (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 3), Shows tintₜ z 0 0 S → ¬ Sound 8 (palette tintₜ) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) tintₜ := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨tintₜ j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

/-- **The start is not over in these states.** -/
theorem phase_openₜ {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 twiceₜ δ x₀ h₀} (h : Phaseₜ (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨-, c0, c1⟩ := nums
  have P : ∃ R h₆, plc r 1 0 t = st BL R 0 0 0 (-(5 / 2)) (-(5 / 2)) h₆ ∧ 7 / 2 - 1 / 3 < R.1 ∧ R.1 < 7 / 2 := by
    generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with _ | ⟨hR, -⟩
    · refine ⟨_, _, congrArg Prod.fst e, (endR in_c.1).1, ?_⟩
      show (SevenLastManyRoot.pt (7 / 2) c₁ (-s₁)).1 < 7 / 2
      rw [pt_R]; show 7 / 2 - c₁ < 7 / 2; linarith
    · exact ⟨_, _, congrArg Prod.fst e, hR⟩
  obtain ⟨R, h₆, ex, hR⟩ := P
  have hE : Ends BL R := ⟨ends_B.1, hR.1, by linarith [hR.2]⟩
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := by rw [ex]; exact cells_st hE
  have l0 := sideL.leads hc
  have l7 := sideR.leads hc
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with _ | ⟨hR, h6⟩
    · exact not_cleanₜ (congrArg Prod.fst e) (congrArg Prod.snd e) (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _)
        (fun S hV => blind_wrongₜ (cells_st ends_wrongₜ) rfl rfl rfl rfl (.inl rfl) hV) hC
    · rename_i R₁ R' h₆
      have hE : Ends BL R₁ := ⟨ends_B.1, hR.1, by linarith [hR.2]⟩
      refine not_cleanₜ (z := st BL R₁ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-3)) (congrArg Prod.fst e) (congrArg Prod.snd e) (fun i => if i = 6 then (if h₆ = 0 then 6 / 7 else 3 / 4) else 0)
        (fun i => by split_ifs <;> norm_num) (fun i => ?_) (fun S hV => blind_lowₜ (cells_st hE) rfl rfl rfl (.inl rfl) hV) hC
      by_cases hi : i = 6
      · subst hi
        rw [ite_eq_left rfl]
        show partWay (5 / 2, h₆) (5 / 2, -(7 / 2)) _ = (5 / 2, -3)
        rw [way_f]
        rcases h6 with rfl | rfl
        · rw [ite_eq_left rfl]; exact Prod.ext rfl (by norm_num)
        · rw [ite_eq_right (by norm_num)]; exact Prod.ext rfl (by norm_num)
      · rw [ite_eq_right hi, part_zero, ← (upd (L := BL) (R := R₁) (h₁ := 0) (h₂ := 0) (h₃ := 0) (h₄ := -(5 / 2)) (h₅ := -(5 / 2)) (h₆ := h₆) (0, 0) (-3)).2.2.2.2, Function.update_of_ne hi]
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    rw [ex, st_ends.1, show BL.1 = -(7 / 2) from rfl, offs_l] at h
    norm_num at h
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    have h := (hA.2.1 _ _ l7).1.1
    rw [ex, st_ends.2, SevenLastHomeOld.offs_r] at h
    linarith [hR.2]

/-! ## 5. The run -/

/-- Some run from `originₜ` comes to the places `x` with the targets `y`, through states of `Phaseₜ`. -/
def Arrivesₜ (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 twiceₜ δ originₜ (cells_st ends_wrongₜ)) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Phaseₜ (vis (r.state s))) ∧ Norm tintₜ (r.state N) x y

variable {x' y₀ y' : Fin 8 → ℝ × ℝ} {z d p g : ℝ × ℝ}

theorem Arrivesₜ.zero (δ : ℝ) : Arrivesₜ δ originₜ originₜ := by
  obtain ⟨r, g, m⟩ := SevenLooseRun.init five8 twiceₜ δ originₜ (cells_st ends_wrongₜ)
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact .one, m⟩

theorem Arrivesₜ.move (a : Arrivesₜ δ x y₀) (i : Fin 8) (hp : x i = p) (hg : y₀ i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (hc : Cells x' (Equiv.refl _)) (h1 : Phaseₜ (x', y₀)) : Arrivesₜ δ x' y₀ := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : Phaseₜ (x, y₀) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := Phaseₜ) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Arrivesₜ.look (a : Arrivesₜ δ x y₀) (i : Fin 8) (hp : x i = p) (hy : y₀ i = p) (hd : Destₜ x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y₀ i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Phaseₜ (x, y')) : Arrivesₜ δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : Phaseₜ (x, y₀) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := Phaseₜ) odd8 threeₜ g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

/-- **The run**: `6` obeys the wrong signal and stops on its own row, its target pending; the right leader breaks level outwards and stops on the ray of `4`. -/
theorem arrivesₜ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Arrivesₜ δ endₜ endₜ' := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨⟨h0, h1⟩, -⟩ := haltₜ_nums
  have a1 : Arrivesₜ δ originₜ (st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(7 / 2))) :=
    (Arrivesₜ.zero δ).look 6 st_foll.2.2.2 st_foll.2.2.2 goes_6ₜ (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_st ends_wrongₜ) .one
  have a2 : Arrivesₜ δ (st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(3 / 2))) (st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(7 / 2))) :=
    a1.move 6 st_foll.2.2.2 st_foll.2.2.2 ⟨3 / 7, by norm_num, by norm_num, by rw [way_f]; exact Prod.ext rfl (by norm_num)⟩ (upd (0, 0) _).2.2.2.2 (cells_st ends_wrongₜ) (.inn ⟨by linarith, c1⟩ (.inr rfl))
  have a3 : Arrivesₜ δ (st BL wrongₜ 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(3 / 2))) endₜ' :=
    a2.look 7 st_ends.2 st_ends.2 goes_outₜ (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ends_stopₜ) (.inn ⟨by linarith, c1⟩ (.inr rfl))
  exact a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ends_stopₜ) (.inn ⟨h0, by linarith⟩ (.inr rfl))

/-! ## 6. `Dropped` is reached -/

/-- **What the run has at `σ`**: it is admitted, from idle robots in a frame, `RestRooted` at `0`; the start is not over up to `σ`; the left leader looks at `σ` at the places `endₜ` with the targets `endₜ'`. -/
structure Caughtₜ (r : Run five8 twiceₜ δ originₜ (cells_st ends_wrongₜ)) (σ : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (team five8 tintₜ twiceₜ originₜ (cells_st ends_wrongₜ)).1 r
  duo : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7
  frame : IsFrame 8 1 0 (Finset.univ.image (points originₜ))
  idle : plc r 1 0 0 = originₜ ∧ tgt r 1 0 0 = originₜ
  root : RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0
  opn : ∀ s ≤ σ, ¬ Over r 1 0 s
  places : plc r 1 0 σ = endₜ
  targets : tgt r 1 0 σ = endₜ'
  looks : r.Looks σ 0

theorem caught_reachedₜ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twiceₜ δ originₜ (cells_st ends_wrongₜ)) (σ : ℕ), Caughtₜ r σ := by
  obtain ⟨-, c0, c1⟩ := nums
  have hcE : Cells endₜ (Equiv.refl _) := cells_st ends_stopₜ
  obtain ⟨r₁, N₁, g₁, ok, m⟩ := arrivesₜ hδ hδ'
  have hQ : Sight (lower (endₜ 0).2 endₜ) tintₜ 0 ((Finset.univ.erase 0).image fun j => (lower (endₜ 0).2 endₜ j, tintₜ j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (endₜ 0).2 endₜ) five8 hcE hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  have hcd : FCol 8 ((0 : Fin 8) : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF (hcE 0) h₀
  have hd : Destₜ endₜ 0 (s₀.1, s₀.2 + (endₜ 0).2) := fun Q s hQ' hs => by
    obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
    rw [hu s hs]
  obtain ⟨r₀, N, g, E, -, t, t1, htN, hl, vt, -, hall⟩ := look_ext (O := fun _ => True) (i := 0) odd8 threeₜ g₁ m (st_ends.1.trans st_ends.1.symm) hd hcd zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) rfl (fun j => by
      by_cases h : j = 0
      · subst h; rw [Function.update_self]; exact hcd
      · rw [Function.update_of_ne h]; exact (cells_st ends_stopₜ : Cells endₜ' (Equiv.refl _)) j) trivial trivial
  have hO : ∀ s ≤ t, Phaseₜ (vis (r₀.state s)) := fun s hs => by
    rcases le_total s N₁ with h | h
    · rw [E.old s h]; exact ok s h
    · rw [hall s h hs, ← m.vis five8]; exact ok N₁ le_rfl
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 threeₜ hδ hr
  have hF := (framed_points five8 (cells_st ends_wrongₜ : Cells originₜ (Equiv.refl _))).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 0 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have xt : plc r 1 0 t = endₜ := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = endₜ' := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have D : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := 7 / 2) (l' := 7) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideR.leads hcE)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or hcE h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl D₂.ne
    · exact D₂
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => phase_openₜ (by rw [V s (by omega)]; exact hO s h)
  have e0 : plc r 1 0 0 = originₜ := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = originₜ := O.idle.trans e0
  have W : offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 ∧ offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show originₜ 0 = _ from st_ends.1, show BL.1 = -(7 / 2) from rfl, offs_l]; norm_num, by rw [show originₜ 7 = _ from st_ends.2, offs_pt sideR]; linarith⟩
  exact ⟨r, t, hr, D, hF, ⟨e0, f0⟩, SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W, no, xt, yt, L⟩

variable {r : Run five8 twiceₜ δ originₜ (cells_st ends_wrongₜ)} {σ : ℕ}

theorem Caughtₜ.foll (h : Caughtₜ r σ) {j : Fin 8} : Fo r 1 0 j ↔ j ≠ 0 ∧ j ≠ 7 := by
  show Inner 8 (plc r 1 0 0 j).1 ↔ _
  rw [h.idle.1]; exact (fol_iff five8 (cells_st ends_wrongₜ)).symm.trans fol8

theorem sixₜ : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide

/-- The followers of the left half are `1`, `2`, `3`. -/
theorem Caughtₜ.left (h : Caughtₜ r σ) {j : Fin 8} : InHalf r 1 0 (-(7 / 2)) j ↔ j = 1 ∨ j = 2 ∨ j = 3 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [h.idle.1] at h2
    rcases sixₜ j (h.foll.1 h1) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · have h2 : (0 : ℝ) ≤ 1 / 2 * -(7 / 2) := h2; norm_num at h2
    · have h2 : (0 : ℝ) ≤ 3 / 2 * -(7 / 2) := h2; norm_num at h2
    · have h2 : (0 : ℝ) ≤ 5 / 2 * -(7 / 2) := h2; norm_num at h2
  · intro hj
    refine ⟨h.foll.2 (by rcases hj with rfl | rfl | rfl <;> decide), ?_⟩
    rw [h.idle.1]
    rcases hj with rfl | rfl | rfl
    · show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
    · show (0 : ℝ) ≤ -(3 / 2) * -(7 / 2); norm_num
    · show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num

/-- What is fixed: `g` is follower `2`, and its row under `Z = 3/2` is `0`. -/
theorem Caughtₜ.stand (h : Caughtₜ r σ) : Stand r 1 0 (-(7 / 2)) (0 : Fin 8) (7 : Fin 8) (2 : Fin 8) 0 (3 / 2) := by
  have t0 : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 3 → tintₜ j = 0 := by decide
  refine ⟨⟨show tintₜ 0 = tintₜ 7 by decide, fun f hf => ?_⟩, h.left.2 (by decide), ⟨(1 : Fin 8), (3 : Fin 8), ⟨h.left.2 (by decide), show tintₜ 1 = tintₜ 2 by decide⟩,
    ⟨h.left.2 (by decide), show tintₜ 3 = tintₜ 2 by decide⟩, ?_, ?_⟩, ?_, fun j hj => ?_, fun j hj => ?_, ⟨(5 : Fin 8), h.foll.2 (by decide), show tintₜ 5 ≠ tintₜ 2 by decide⟩⟩
  · have key : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → tintₜ j ≠ tintₜ 0 := by decide
    exact key f (h.foll.1 hf)
  · rw [h.idle.1]; show |(-(5 / 2) : ℝ) - -(7 / 2)| < |(-(3 / 2) : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
  · rw [h.idle.1]; show |(-(3 / 2) : ℝ) - -(7 / 2)| < |(-(1 / 2) : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
  · show rowOf tintₜ (3 / 2) 2 = 0; rw [rowOf0ₜ _ (by decide)]; norm_num
  · show rowOf tintₜ (3 / 2) j ≤ 0
    have key : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → tintₜ j = 0 ∨ tintₜ j = 1 := by decide
    rcases key j (h.foll.1 hj) with k | k
    · rw [rowOf0ₜ _ k]; norm_num
    · rw [rowOf1ₜ _ k]; norm_num
  · exact (t0 j (h.left.1 hj)).trans (t0 2 (by decide)).symm

/-- The places and the targets are `Aloft`. -/
theorem Caughtₜ.aloft (h : Caughtₜ r σ) : Aloft r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) 0 (3 / 2) σ := by
  obtain ⟨⟨s0, s1⟩, -⟩ := nums
  have r0 : ∀ {j : Fin 8}, tintₜ j = 0 → rowOf tintₜ (3 / 2) j = 0 := fun k => by rw [rowOf0ₜ _ k]; norm_num
  have r1 : ∀ {j : Fin 8}, tintₜ j = 1 → rowOf tintₜ (3 / 2) j = -1 := fun k => by rw [rowOf1ₜ _ k]; norm_num
  have o0 : offs (-(7 / 2)) (-(7 / 2)) = 0 := offs_base (by norm_num)
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, .inl ?_, ?_⟩ <;> rw [h.places, h.targets]
  · rcases h.left.1 hj with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · show (endₜ j).2 ≤ rowOf tintₜ (3 / 2) j ∧ (endₜ' j).2 ≤ rowOf tintₜ (3 / 2) j ∧ ((endₜ j).2 < rowOf tintₜ (3 / 2) j → (endₜ' j).2 < rowOf tintₜ (3 / 2) j)
    rcases sixₜ j (h.foll.1 hj) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r0 (by decide)]; exact ⟨le_rfl, le_rfl, id⟩
    · rw [r0 (by decide)]; exact ⟨le_rfl, le_rfl, id⟩
    · rw [r0 (by decide)]; exact ⟨le_rfl, le_rfl, id⟩
    · rw [r1 (by decide)]; show (-(5 / 2) : ℝ) ≤ -1 ∧ (-(5 / 2) : ℝ) ≤ -1 ∧ ((-(5 / 2) : ℝ) < -1 → (-(5 / 2) : ℝ) < -1); norm_num
    · rw [r1 (by decide)]; show (-(5 / 2) : ℝ) ≤ -1 ∧ (-(5 / 2) : ℝ) ≤ -1 ∧ ((-(5 / 2) : ℝ) < -1 → (-(5 / 2) : ℝ) < -1); norm_num
    · rw [r0 (by decide)]; show (-(3 / 2) : ℝ) ≤ 0 ∧ (-(7 / 2) : ℝ) ≤ 0 ∧ ((-(3 / 2) : ℝ) < 0 → (-(7 / 2) : ℝ) < 0); norm_num
  · exact ⟨o0.ge, o0.ge⟩
  · show (0 : ℝ) ≤ 3 / 2 ∧ (0 : ℝ) ≤ 3 / 2; norm_num
  · show -s₁ ≤ 0 ∧ -s₁ ≤ 0; exact ⟨by linarith, by linarith⟩
  · show -s₁ ≤ 3 / 2 ∧ -s₁ ≤ 3 / 2; exact ⟨by linarith, by linarith⟩

theorem Caughtₜ.regained (h : Caughtₜ r σ) : Regained r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) 0 σ :=
  ⟨⟨(2 : Fin 8), 3 / 2, h.stand, h.aloft⟩, h.looks, by rw [h.places, h.targets]; exact ⟨rfl, rfl⟩, (0 : Fin 3), memₜ 0, by rw [h.places]; exact end_viewₜ (.inl rfl)⟩

/-- Follower `6` is in the right half; it is on its row under `0`, and its target is `2` below. -/
theorem Caughtₜ.low (h : Caughtₜ r σ) : InHalf r 1 0 (7 / 2) (6 : Fin 8) ∧ (plc r 1 0 σ 6).2 = rowOf tintₜ 0 6 ∧ (tgt r 1 0 σ 6).2 = rowOf tintₜ 0 6 - 2 := by
  refine ⟨⟨h.foll.2 (by decide), ?_⟩, ?_, ?_⟩
  · rw [h.idle.1]; show (0 : ℝ) ≤ 5 / 2 * (7 / 2); norm_num
  · rw [h.places, rowOf0ₜ _ (by decide)]; show (-(3 / 2) : ℝ) = _; norm_num
  · rw [h.targets, rowOf0ₜ _ (by decide)]; show (-(7 / 2) : ℝ) = _; norm_num

/-- **The places and targets of the end are `Dropped`.** -/
theorem Caughtₜ.dropped (h : Caughtₜ r σ) : Dropped r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) 0 σ := by
  obtain ⟨⟨s0, s1⟩, -⟩ := nums
  obtain ⟨⟨k0, k1⟩, -⟩ := haltₜ_nums
  obtain ⟨g1, g2, g3⟩ := h.low
  have z' : offs (7 / 2) (plc r 1 0 σ 7).1 ≤ 0 := by
    rw [h.places]; show offs (7 / 2) (stopₜ).1 ≤ 0
    rw [offs_pt sideR]; linarith
  have sv : Serve tintₜ endₜ endₜ 0 ∧ Ord tintₜ endₜ endₜ 0 := SevenSeenService.serve_of end_teamₜ (sideL.leads (cells_st ends_stopₜ)) (end_viewₜ (.inl rfl))
  have nf : ¬ Fits r 1 0 (7 / 2) 0 (7 : Fin 8) σ (6 : Fin 8) := by
    have g2 : (plc r 1 0 σ 6).2 = rowOf tintₜ 0 6 := g2
    rintro (k | ⟨k, -⟩)
    · have k := congrArg Prod.snd k
      have k : (tgt r 1 0 σ 6).2 = (plc r 1 0 σ 6).2 := k
      linarith
    · have k : rowOf tintₜ 0 6 ≤ (tgt r 1 0 σ 6).2 := k
      linarith
  have S : Stale r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) 0 σ :=
    ⟨h.regained, not_final h.regained h.duo z', z', by rw [h.places]; exact sv, .inl ⟨(6 : Fin 8), g1.1, g1.2, nf⟩⟩
  refine ⟨⟨S, .inl ⟨(6 : Fin 8), g1.1, g1.2, nf⟩⟩, (6 : Fin 8), g1, g2, ?_, _, .inl rfl, ?_⟩
  · have g3 : (tgt r 1 0 σ 6).2 = rowOf tintₜ 0 6 - 2 := g3
    show (tgt r 1 0 σ 6).2 < rowOf tintₜ 0 6
    linarith
  · rw [Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6)]), h.places, h.targets, show Function.update endₜ' (6 : Fin 8) (endₜ 6) = endₜ from (upd (0, 0) _).2.2.2.2]
    refine ⟨.inl sv, fun b l hl _ _ => ?_⟩
    show row 0 (palette tintₜ).card ≤ (endₜ l).2
    rw [cardₜ, row_3]
    rcases lead_or (cells_st ends_stopₜ) hl with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · show (0 : ℝ) - 7 / 2 ≤ -s₁; linarith
    · show (0 : ℝ) - 7 / 2 ≤ 0; norm_num

/-- **The only old target is that of follower `6`.** -/
theorem Caughtₜ.only (h : Caughtₜ r σ) (j : Fin 8) : tgt r 1 0 σ j ≠ plc r 1 0 σ j ↔ j = 6 := by
  rw [h.places, h.targets]
  constructor
  · intro hne
    by_contra hj
    refine hne ?_
    rw [← show Function.update endₜ (6 : Fin 8) (5 / 2, -(7 / 2)) = endₜ' from (upd (0, 0) _).2.2.2.2, Function.update_of_ne hj]
  · rintro rfl e
    have e : (-(7 / 2) : ℝ) = -(3 / 2) := congrArg Prod.snd e
    norm_num at e

/-- **`Dropped` is reached with three colours, `n = 8`**, for every least move `0 < δ ≤ 1/50`.  There are an admitted run from idle robots in a frame, `RestRooted` at time `0`, and a time `σ` with: the start is not over up to `σ`; the palette has exactly three
colours; at `σ` the state is `Dropped` on the height `0`; the only old target is that of follower `6`, which is on its own row `3/2` under `0` and has its target `2` below this row; and the right leader rests strictly inside, off its base column. -/
theorem dropped_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twiceₜ δ originₜ (cells_st ends_wrongₜ)) (σ : ℕ),
    (EAdmitted (axesAt δ) (team five8 tintₜ twiceₜ originₜ (cells_st ends_wrongₜ)).1 r ∧ Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 ∧ IsFrame 8 1 0 (Finset.univ.image (points originₜ)) ∧
      (plc r 1 0 0 = originₜ ∧ tgt r 1 0 0 = originₜ) ∧ RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0) ∧
    (palette tintₜ).card = 3 ∧ (∀ s ≤ σ, ¬ Over r 1 0 s) ∧ Dropped r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) 0 σ ∧
    (∀ j : Fin 8, tgt r 1 0 σ j ≠ plc r 1 0 σ j ↔ j = 6) ∧ ((plc r 1 0 σ 6).2 = rowOf tintₜ 0 6 ∧ (tgt r 1 0 σ 6).2 = rowOf tintₜ 0 6 - 2) ∧
    offs (7 / 2) (plc r 1 0 σ 7).1 < 0 := by
  obtain ⟨r, σ, h⟩ := caught_reachedₜ hδ hδ'
  obtain ⟨⟨k0, k1⟩, -⟩ := haltₜ_nums
  refine ⟨r, σ, ⟨h.adm, h.duo, h.frame, h.idle, h.root⟩, cardₜ, h.opn, h.dropped, h.only, h.low.2, ?_⟩
  rw [h.places]; show offs (7 / 2) (stopₜ).1 < 0
  rw [offs_pt sideR]; linarith

end states

/-- "With exactly three colours and eight robots no admitted run from idle robots in a frame is `Dropped` before its start is over."  REFUTED: `not_neverDropped`. -/
def NeverDropped : Prop :=
  ∀ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (σ : ℕ),
    w.1.n = 8 → (palette w.1.col).card = 3 → Duo r α c e b b' l l' → IsFrame w.1.n α c (Finset.univ.image w.1.start) → RestRooted r α c b b' l l' 0 → tgt r α c 0 = plc r α c 0 →
      (∀ s ≤ σ, ¬ Over r α c s) → ¬ Dropped r α c b b' l l' H σ

/-- **`Dropped` cannot be excluded for three colours.** -/
theorem not_neverDropped : ¬ NeverDropped := fun hall => by
  obtain ⟨r, σ, ⟨-, D, hF, ⟨h1, h2⟩, K⟩, h3, no, hD, -⟩ := dropped_reached (δ := 1 / 50) (by norm_num) le_rfl
  exact hall _ _ r 1 0 _ _ _ _ _ 0 σ rfl h3 D hF K (h2.trans h1.symm) no hD

end SevenLastHomeOutDroppedThree

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
