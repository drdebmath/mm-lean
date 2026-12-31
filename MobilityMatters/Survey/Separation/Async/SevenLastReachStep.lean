module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadLeft
public import MobilityMatters.Survey.Separation.Async.SevenLastManyRoot

@[expose] public section

/-!
# Eight robots, both leaders home at a first last step: a leader steps beside old targets, and `LeadBad` is reached

Hub task 7837, after `SevenLastLeadLeft.lean` and `SevenLastReach.lean`.  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the residual `LeadBad` is not empty.  It is not closed here, and
"the start is over" is proved for one run only.**

## Results (proofs)

Eight robots, two colours (`SevenLastManyRoot.hue`: robots `0`, `3`, `4`, `7` have colour `1`, robots `1`, `2`, `5`, `6` colour `0`; `0` and `7` are the leaders), every least move `0 < δ ≤ 1/50`, the idle start
`SevenLastManyRoot.first`.  **`step_reached`** gives one admitted run and times `t < T`:

1. **The step.**  `Reached`: the run starts from rest in a frame, no state up to `t` is `Over`, there is no last step before `t` and one at `t`.  This last step is `StepLeft` of the second kind: both leaders and their targets are
   home, and the left leader steps (`LeadStep`) while the followers `1`, `2`, `5`, `6` have old targets (`Reached.old`).
2. **Which case of `LeadLeft`.**  A target is forbidden, under every height that some leader reads with some own colour.  So the first case (all targets allowed, a place forbidden) does not hold (`no_place`).  `LeadBad` holds
   (`Reached.leadBad`), so `StepBad` holds too: `SevenLastLeadLeft.over_or_stepBad` does not decide this run.  Under the height `0` both alternatives of `LeadBad` hold (`sunk_both`).
3. **What the run does then.**  The start is over at `T`: both leaders wait at `2/5` on the height `-17/2`.

**The run.**  Up to `late` it is the run of `SevenLastManyRoot.half_two`: both leaders at home at the height `0`, the followers on their rows under `0`, and the followers `1`, `2`, `5`, `6` with the old target `-5/2`, `1` below their
row `-3/2`.  (1) Follower `1` moves on by `1/4`, to `-7/4`, and may pause there.  (2) The left leader looks.  Its own colour is `1`, but it cannot see that; with the colour `0` for its own, follower `1` seems to call it, and a final
phase under `0` is read.  It gets the target `-3/2`, the row of the wrong colour.  This is the first last step.  (3) It goes there, and the old moves end: all followers are at `-5/2`, and no view of a leader is sound.  (4) Both leaders go
level outwards to `1/2`, down to `-17/2`, and back to `2/5`.

## Search (computation, not a proof)

The search of task 7827 with the cases of `LeadLeft` added: random runs from idle starts, `n = 8`, up to the first last step; 40 CPU-seconds for each palette.  The table counts first last steps where a leader steps, both leaders
are home and two or more targets are old.

| Case at the step | two colours, 430757 runs, seed 101 | three colours, 201467 runs, seed 102 |
|---|---|---|
| all targets allowed, a place forbidden (first case of `LeadLeft`) | 0 | 0 |
| a target forbidden, only the first alternative of `LeadBad` | 1511 | 993 |
| a target forbidden, both alternatives | 314 | 59 |
| a target forbidden, only the second alternative | 1098 | 820 |
| a target forbidden, closed by `SevenLastLeadLeft` | 989 | 1897 |

*After the step*: 134603 random continuations of the state of this file, 20 s: each came to a state with both leaders waiting at `2/5`, in at most 8 epochs.  All computations of this task took about 100 CPU-seconds.  *What
they do not cover*: they are random samples, not exhaustive; moves stop only at special points; few start heights.  So "0" is evidence only.

## Status

| Statement | Hypotheses | Status |
|---|---|---|
| **`step_reached`** | `hδ : 0 < δ`, `hδ' : δ ≤ 1/50` (`δ` is the least move); eight robots, the colours `hue`, the start `first` | PROVED here: a run is given |
| `after_step`, `after_flat`, `after_wait` | `hδ`, `hδ'` | PROVED here |
| `reached` | `hδ`; `a : After` (a run with the last look comes to the places `x` with the targets `y₀`) | PROVED here |
| `After.move` | `a : After`; `hg` (the target), `hx'` (the new places), `hc` (they are in their cells) | PROVED here |
| `After.look` | `a : After`; `hp`, `hy` (the robot is at its target), `hd : Dest`, `hcd` (the new target is in its cell), `hy'` (the new targets), `hc` (they are in their cells) | PROVED here |
| `Reached.leadBad`, `.stepBad`, `.stepLeft`, `.leadStep`, `.home`, `.two`, `.no_call`, `.present`, `.not_mono` | `h : Reached` | PROVED here, one state |
| `Reached.old`, `Reached.first_inner` | `h : Reached`; `hj` (the robot is a follower) | PROVED here, one state |
| `no_place`, `sunk_both`, `off_iff` | `ex`, `ey` (the places are `sunk`, the targets `late'`) | PROVED here, one state |
| `rest_of` | `ex`, `ey`; `hj` (a follower), `h` (outside `offRows`) | PROVED here, one state |
| `sunk_forbids` | `hp` (a leader), `hI` (it reads the height `X` with the own colour `a`) | PROVED here, one state |
| `upto_quiet`, `upto_open` | `h : Upto` | PROVED here |
| `upto_no_last` | `h : Upto` at `t`, `h' : Upto` at `t + 1`, `hr` (a look moves nobody and is made by an idle robot) | PROVED here |
| `homeX_of` | `hA : HomeAt` | PROVED here |
| `wait_over` | `ex`, `ey` (places and targets are those at the end) | PROVED here, one state |
| `look_last`, `sunk_final`, `sunk_snd`, `sunk_cells`, `sunk_team`, `sunk_near`, `sunk_fst`, `sunk_tgt`, `sunk_inner`, `flat_ends` | none | PROVED here, one view or state |
| `sunk_home`, `sunk_in` | `hp` or `hl` (a leader) | PROVED here, one state |
| `sunk_foll`, `sunk_gaps`, `guess_foll`, `flat_foll` | the robot is a follower | PROVED here, one state |
| `dest_far` | `hc : Cells` | PROVED here |
| `blind_out` | `hp` (a leader), `out` (it is outside), `hV` (a view) | PROVED here |
| `blind_apart` | `hc : Cells`, `flat` (all followers at `-5/2`), `h0`, `h7` (the leaders at `-3/2` and `0`), `hj`, `hV` (a view of a leader) | PROVED here |
| `look_flat` | `S : Side`, `hc : Cells`, `flat`, `h`, `hy`, `hu` (the place of the leader: height `-3/2`, `0` or `-17/2`, on its base column or `1/2` outside), `blind` (no view is sound) | PROVED here, one view |
| `cL`, `cells_flat` | `h`, `h'` (the leaders are `0`, `1/2` or `2/5` outside) | PROVED here |
| `sunk`, `guess`, `Upto`, `flat`, `After`, `PL`, `PR`, `Reached` | | DEFINED |

**Not covered here.**

* Closing `LeadBad`: that the start is over after **every** run that reaches it.  Even for the state of this file only one continuation is proved; the others are computed (a random sample).
* A bound in epochs for `T`; and `T` is not said to be the first time at which the start is over.
* `SevenLastJoined.Stop` for this run (its `Loose` and the order of the calls).  Only `StepLeft` and `StepBad` are proved, so nothing is said about the residuals that ask for `Stop` too.
* The first case of `LeadLeft`: no run is given, and it is excluded for the state of this file only.
* Runs in Lean where only one alternative of `LeadBad` holds; they are met by the computation only.
* `StepLeft` of the first kind (a leader strictly inside).
* Other teams: `n ≥ 10`, three or more colours in Lean, other colourings or starts, `δ > 1/50`.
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

namespace SevenLastReachStep

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Snd Duo)
open SevenRowGroups (ne_zero offs_base Fol Shows fol_iff shows_lead)
open SevenRowsNear (foll_of shown)
open SevenNotRich (points framed_points team)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Norm vis look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 baseL nums cell_l cell_r fol8 r1 r2)
open SevenLastManyRoot (hue two_hues twice mem8 Side sideL sideR offs_pt lead_abs st upd st_ends st_foll cells_st lead_or BL BR ends_B late late' now_side now_quiet now_open two_clean Dest dest_ex no_fol0 pt_L pt_R endL endR near_BR row_hue late_two late_first first first_cells half_two)
open SevenHaltSix (Fit)
open SevenLastPending (Present TwoHues)
open SevenLastTwoOld (offRows mem_off)
open SevenLastJoined (TwoPending LeadStep)
open SevenLastBareJoin (StepLeft)
open SevenLastStepLeft (Mono LeadLeft)
open SevenLastLeadLeft (LeadBad StepBad)

section eight

variable {b v u y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

/-! ## 1. The state of the last step -/

/-- **The places of the last step**: both leaders on their base points at the height `0`; follower `1` has gone on to `-7/4`, `1/4` below its row; the others are on their rows under `0`.  The targets are `late'`. -/
abbrev sunk : Fin 8 → ℝ × ℝ := st BL BR (-(7 / 4)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))

/-- At the last step four robots are at their targets, among them both leaders. -/
theorem sunk_tgt : (late' 0 = sunk 0 ∧ late' 7 = sunk 7) ∧ late' 3 = sunk 3 ∧ late' 4 = sunk 4 := by
  unfold late' sunk
  rw [st_ends.1, st_ends.1, st_ends.2, st_ends.2, st_foll.1.2.2, st_foll.1.2.2, st_foll.2.1, st_foll.2.1]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem sunk_cells : Cells sunk (Equiv.refl _) := cells_st ends_B

theorem sunk_fst (j : Fin 8) : (sunk j).1 = (late j).1 := by fin_cases j <;> rfl

theorem sunk_near : ∀ b j, Leads sunk b j → Near (sunk j).1 b := fun b j hl => by
  rcases lead_or sunk_cells hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact near_BR
  · show |(-(7 / 2) : ℝ) - -(7 / 2)| < 1 / 3; norm_num

theorem sunk_team : Team sunk hue (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, two_hues, twice⟩
  rcases sunk_cells j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, sunk_near _ j ⟨hb, hw⟩⟩
  · exact .inr h

theorem sunk_foll {j : Fin 8} (h : Foll 8 (sunk j).1) : j ≠ 0 ∧ j ≠ 7 := fol8.1 fun hb => sunk_team.not_foll ((Settle.lead_iff five8 sunk_cells).2 ⟨hb, rfl⟩) h
theorem sunk_inner {j : Fin 8} : Inner 8 (sunk j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 sunk_cells).symm.trans fol8

theorem sunk_home {β : ℝ} {p : Fin 8} (hp : Leads sunk β p) : sunk p = (β, 0) ∧ late' p = (β, 0) := by
  rcases lead_or sunk_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **The followers at the last step**, under the height `0`: follower `1` is `1/4` below its row, the others are on their rows. -/
theorem sunk_gaps {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : (j = 1 ∧ gap hue sunk 0 j = -(1 / 4)) ∨ (j ≠ 1 ∧ gap hue sunk 0 j = 0) := by
  by_cases h : j = 1
  · subst h
    refine .inl ⟨rfl, ?_⟩
    unfold gap; rw [(row_hue 1).1 (by decide)]
    show (-(7 / 4) : ℝ) - _ = _; norm_num
  · refine .inr ⟨h, ?_⟩
    have e : (hue j = 0 ∧ (sunk j).2 = -(3 / 2)) ∨ (hue j = 1 ∧ (sunk j).2 = -(5 / 2)) := by
      fin_cases j <;> first | exact absurd rfl hj.1 | exact absurd rfl hj.2 | exact absurd rfl h | exact .inl ⟨by decide, rfl⟩ | exact .inr ⟨by decide, rfl⟩
    unfold gap
    rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(row_hue j).1 h1, h2, sub_self]
    · rw [(row_hue j).2 h1, h2, sub_self]

/-- The colours, with the wrong colour `0` for the left leader. -/
def guess : Fin 8 → Fin 2 := ![0, 0, 0, 1, 1, 0, 0, 1]

theorem guess_foll : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → guess j = hue j := by decide

/-- **The height `0` is read at the last step** in a final phase by the left leader, if it takes the colour `0` for its own: follower `1` then seems to call it. -/
theorem sunk_final : InFinal 8 (palette hue) (seenBy hue sunk 0 0) 0 := by
  have hg : ∀ j : Fin 8, (if j = 0 then (0 : Fin 2) else hue j) = guess j := by decide
  have hB : ∀ q ∈ seenBy hue sunk 0 0, ∃ j, q = (sunk j, guess j) := fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨j, Prod.ext rfl ?_⟩
    rw [← hg j]
  have hA : ∀ j, (sunk j, guess j) ∈ seenBy hue sunk 0 0 := fun j => by
    refine Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext rfl ?_⟩
    rw [← hg j]
  have ho : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → off (palette hue) 0 (sunk j, guess j) = gap hue sunk 0 j := fun {j} hj => by rw [guess_foll hj]; rfl
  have n1 : (1 : Fin 8) ≠ 0 ∧ (1 : Fin 8) ≠ 7 := by decide
  have f1 : Foll 8 (sunk 1).1 := foll_of five8 sunk_cells (fol8.2 n1)
  have g1 : gap hue sunk 0 1 = -(1 / 4) := by
    rcases sunk_gaps n1 with h | h
    exacts [h.2, absurd rfl h.1]
  have own1 : Own (-(7 / 2)) (sunk 1).1 := by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
  have call : Calls 8 (palette hue) (seenBy hue sunk 0 0) 0 (sunk 1, guess 1) (-(7 / 2)) := by
    refine ⟨baseL, fun q hq hf _ => ?_, .inl ⟨by rw [ho n1, g1]; norm_num, own1⟩⟩
    obtain ⟨j, rfl⟩ := hB q hq
    have hj := sunk_foll hf
    show |(-(5 / 2) : ℝ) - -(7 / 2)| ≤ |(sunk j).1 - -(7 / 2)|
    fin_cases j
    · exact absurd rfl hj.1
    · exact le_rfl
    · show _ ≤ |(-(3 / 2) : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · show _ ≤ |(-(1 / 2) : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · show _ ≤ |(1 / 2 : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · show _ ≤ |(3 / 2 : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · show _ ≤ |(5 / 2 : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · exact absurd rfl hj.2
  have lead : ∀ {b j}, Base 8 b → Wide (sunk j).1 b → (b = 7 / 2 ∧ j = 7) ∨ (b = -(7 / 2) ∧ j = 0) := fun hb hw => lead_or sunk_cells ⟨hb, hw⟩
  refine ⟨fun q hq hf => ?_, fun b hb l hl hw => ?_⟩
  · obtain ⟨j, rfl⟩ := hB q hq
    rw [ho (sunk_foll hf)]
    rcases sunk_gaps (sunk_foll hf) with ⟨rfl, h⟩ | h
    · refine ⟨by rw [h, abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨fun q' hq' hf' hne => ?_, ⟨_, _, hA 0, (sideL.leads sunk_cells).2, by decide, call⟩, fun b hb l hl hw => ?_⟩⟩
      · obtain ⟨k, rfl⟩ := hB q' hq'
        rw [ho (sunk_foll hf')] at hne
        rcases sunk_gaps (sunk_foll hf') with ⟨rfl, -⟩ | h'
        · rfl
        · exact absurd h'.2 hne
      · obtain ⟨k, rfl⟩ := hB l hl
        rcases lead hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h' => by rw [ho n1, h] at h'; norm_num at h', fun h' => absurd h' (by show ¬ guess 7 < guess 1; decide), fun _ => .inr rfl⟩
        · exact ⟨fun h' => by rw [ho n1, h] at h'; norm_num at h', fun h' => absurd h' (by show ¬ guess 0 < guess 1; decide), fun h' => absurd h' (by show ¬ guess 1 < guess 0; decide)⟩
    · rw [h.2, abs_zero]; exact ⟨by norm_num, fun h' => absurd rfl h'⟩
  · obtain ⟨k, rfl⟩ := hB l hl
    rcases lead hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inr (.inl rfl)

/-- No leader is outside. -/
theorem sunk_in {b : ℝ} {j : Fin 8} (hl : Leads sunk b j) : ¬ Outside b (sunk j).1 := by
  rw [(sunk_home hl).1]
  unfold Outside
  rw [ite_eq_right (ne_zero five8 odd8 hl.1), sub_self, mul_zero]
  exact lt_irrefl _

/-- The left leader has a sound view at the last step. -/
theorem sunk_snd : Snd hue sunk 0 := by
  refine ⟨0, mem8 0, fun b hb q hq hw => ?_, 0, .inr sunk_final⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  exact ⟨sunk_near b j ⟨hb, hw⟩, sunk_in ⟨hb, hw⟩⟩

/-- The destination, for every least move `ρ`. -/
theorem dest_far (hc : Cells x (Equiv.refl _)) (i : Fin 8) (ρ : ℝ) : ∃ d : ℝ × ℝ, Dest x i d ∧ SevenMixed.Turn hue x i ρ d := by
  obtain ⟨d, h1, -, Q, σ, β, s, hσ, hQ, hs, -⟩ := dest_ex hc i
  obtain rfl | h := eq_or_ne σ 1
  · exact ⟨d, h1, Q, 1, 1, s, hσ, hQ, hs, zero_le_one, le_rfl, by rw [← h1 Q s hQ hs, part_one], .inl rfl⟩
  · have hQ' := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
    obtain ⟨s₀, h₀, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hQ'
    exact ⟨d, h1, Q, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, by rw [← h1 Q s₀ hQ h₀, part_one], .inl rfl⟩

/-- **The look of the last step**: the left leader, of colour `1`, goes down to `-3/2`, the row of colour `0`. -/
theorem look_last : Dest sunk 0 (-(7 / 2), -(3 / 2)) := by
  have hc := sunk_cells
  have hl := sideL.leads hc
  obtain ⟨d, h1, hT⟩ := dest_far hc 0 2
  have e0 : sunk 0 = (-(7 / 2), 0) := rfl
  have hW : ¬ ∃ H, WaitX sunk H := fun ⟨H, h⟩ => by have := (h.1 _ _ hl).1; rw [e0, offs_base (ne_zero five8 odd8 baseL)] at this; norm_num at this
  have hH : ¬ ∃ H, HomeX sunk H := fun ⟨H, h⟩ => by obtain ⟨b, j, hj, hne⟩ := h.2.2; exact hne (congrArg Prod.fst (sunk_home hj).1)
  have full1 : SevenSeenOver.Full hue sunk (-(7 / 2)) 0 1 := .inl ⟨by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num, by
    rcases sunk_gaps (j := 1) (by decide) with h | h
    exacts [h.2, absurd rfl h.1]⟩
  have f1 : Foll 8 (sunk 1).1 := foll_of five8 hc (fol8.2 (by decide))
  have f2 : Foll 8 (sunk 2).1 := foll_of five8 hc (fol8.2 (by decide))
  have f3 : Foll 8 (sunk 3).1 := foll_of five8 hc (fol8.2 (by decide))
  have g2 : gap hue sunk 0 2 = 0 := by
    rcases sunk_gaps (j := 2) (by decide) with h | h
    exacts [absurd h.1 (by decide), h.2]
  obtain ⟨zt, β, b0, b1, ez, hd, hzt⟩ := SevenSeenOver.lead_go sunk_team odd8 hl hT hH hW (fun b j hj => sunk_in hj) (mem8 0) sunk_final ⟨2, f2, g2⟩
  have e : zt = (-(7 / 2), -(3 / 2)) := by
    rcases hzt with ⟨h | ⟨b', l', hl', hb', h⟩, -⟩ | ⟨-, h1, ⟨f, hf, hF, h⟩ | ⟨h, -⟩⟩
    · exact absurd rfl h
    · rcases lead_or hc hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (by decide : hue 3 = hue 7) (h 3 f3)
      · exact absurd rfl hb'
    · have : f = 1 := by
        rcases sunk_gaps (sunk_foll hf) with h' | h'
        · exact h'.1
        · rcases hF with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h'.2] at h2 <;> norm_num at h2
      subst this
      refine Prod.ext h1 ?_
      rw [h, (row_hue 1).1 (by decide)]
    · exact absurd ⟨1, f1, full1⟩ h
  have eβ : β = 1 := by
    refine hd.resolve_right fun h' => ?_
    rw [ez, e, e0] at h'
    unfold Service.sqDist partWay at h'
    simp only at h'
    have : β ^ 2 ≤ 1 := pow_le_one₀ b0 b1
    nlinarith
  rw [ez, eβ, part_one, e] at h1
  exact h1

/-! ## 2. The states before the last step -/

/-- The states of the run up to the last step: those of `SevenLastManyRoot`, and `sunk`. -/
def Upto (q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)) : Prop := SevenLastManyRoot.Now q ∨ q = (sunk, late')

theorem upto_quiet {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : Upto q) : Cells q.1 (Equiv.refl _) ∧ ((q.1 0).1 = -(7 / 2) → q.2 = late') ∧
    ((q.1 0).1 = -(7 / 2) → q.2 0 = q.1 0) ∧ ((q.1 7).1 = 7 / 2 → q.2 7 = q.1 7) := by
  rcases h with h | rfl
  · exact ⟨(now_side h).1, fun h0 => congrArg Prod.snd ((now_quiet h).1 h0), (now_quiet h).2⟩
  · exact ⟨sunk_cells, fun _ => rfl, fun _ => sunk_tgt.1.1, fun _ => sunk_tgt.1.2⟩

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 twice δ x₀ h₀} {t : ℕ}

theorem homeX_of {H : ℝ} (hA : HomeAt 8 (Finset.univ.image (plc r 1 0 t)) H) : HomeX (plc r 1 0 t) (H + 0) :=
  (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
    exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA

/-- **No state up to the last step is over.** -/
theorem upto_open (h : Upto (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  rcases h with h | h
  · exact now_open h
  have ex : plc r 1 0 t = sunk := congrArg Prod.fst h
  have ey : tgt r 1 0 t = late' := congrArg Prod.snd h
  rintro (hC | hS | hH)
  · exact two_clean ends_B (by unfold BR; norm_num) (.inr rfl) (.inr rfl) ex ey hC
  · have h1 : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 (by show Leads (plc r 1 0 t) _ _; rw [ex]; exact sideL.leads sunk_cells)).1.1
    rw [ex, show sunk 0 = (-(7 / 2), 0) from rfl, offs_base (ne_zero five8 odd8 baseL)] at h1
    norm_num at h1
  · obtain ⟨H, hA, -, -⟩ := hH
    obtain ⟨b, l, hl, hne⟩ := (homeX_of hA).2.2
    rw [ex] at hl hne
    exact hne (congrArg Prod.fst (sunk_home hl).1)

/-- **There is no last step before.** -/
theorem upto_no_last (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (h : Upto (plc r 1 0 t, tgt r 1 0 t))
    (h' : Upto (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  obtain ⟨hc, k, -⟩ := upto_quiet h
  obtain ⟨-, k', k2⟩ := upto_quiet h'
  simp only at hc k k' k2
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have h0 : (plc r 1 0 t 0).1 = -(7 / 2) := hall _ _ (sideL.leads hc)
    exact hne (by rw [k' (by rw [a1]; exact h0), ← k h0]; exact a2)
  · rw [(hr p hl).1] at k2
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (k2.2 hb)
    · exact hne (k2.1 hb)

/-! ## 3. Which case of `LeadLeft` holds at the last step -/

theorem off_iff (ex : plc r 1 0 t = sunk) (ey : tgt r 1 0 t = late') (j : Fin 8) : j ∈ offRows r 1 0 0 t ↔ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 := by
  have h : j ∈ offRows r 1 0 0 t ↔ Inner 8 (plc r 1 0 t j).1 ∧ 1 / 4 < |(tgt r 1 0 t j).2 - rowOf hue 0 j| := mem_off
  rw [h, ex, ey, sunk_inner]
  constructor
  · rintro ⟨hj, h⟩
    rcases late_two hj with ⟨-, -, h1⟩ | ⟨-, h1, -⟩
    · rw [h1, abs_zero] at h; norm_num at h
    · exact h1
  · intro h
    have hj := (SevenLastManyRoot.pend_ne h).1
    refine ⟨hj, ?_⟩
    rcases late_two hj with ⟨-, h1, -⟩ | ⟨-, -, h1⟩
    · exact absurd h1 (SevenLastManyRoot.pend_ne h).2
    · rw [h1, abs_neg, abs_one]; norm_num

theorem rest_of (ex : plc r 1 0 t = sunk) (ey : tgt r 1 0 t = late') {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (h : j ∉ offRows r 1 0 0 t) : j = 3 ∨ j = 4 := by
  rw [off_iff ex ey] at h
  revert hj h; revert j; decide

/-- **At the last step a leader reads only heights under which some target is forbidden**, whatever colour it takes for its own.  So the first case of `LeadLeft` (all targets allowed, a place forbidden) does not hold. -/
theorem sunk_forbids {β X : ℝ} {p : Fin 8} {a : Fin 2} (hp : Leads sunk β p) (hI : InFinal 8 (palette hue) (seenBy hue sunk p a) X) :
    Inner 8 (sunk 2).1 ∧ ¬ Fit hue sunk 2 ((late' 2).2 - rowOf hue X 2) := by
  have n2 : (2 : Fin 8) ≠ 0 ∧ (2 : Fin 8) ≠ 7 := by decide
  refine ⟨sunk_inner.2 n2, fun hF => ?_⟩
  have ne : (2 : Fin 8) ≠ p := by rcases lead_or sunk_cells hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have m2 : (sunk 2, hue 2) ∈ seenBy hue sunk p a := Finset.mem_image.2 ⟨2, Finset.mem_univ _, Prod.ext rfl (by
    show (if (2 : Fin 8) = p then a else hue 2) = hue 2
    exact ite_eq_right ne)⟩
  have e : rowOf hue X 2 = X - 3 / 2 := by show row X (rk (palette hue) (hue 2)) = _; rw [show hue 2 = 0 by decide, SevenLastManyRoot.rk0, r1]
  have h1 : |(sunk 2).2 - rowOf hue X 2| ≤ 1 / 4 := (hI.1 _ m2 (foll_of five8 sunk_cells (fol8.2 n2))).1
  have h2 := hF.1
  rw [e, show (sunk 2).2 = -(3 / 2) from rfl, abs_le] at h1
  rw [e, show (late' 2).2 = -(5 / 2) from rfl, abs_le] at h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The first case of `LeadLeft` does not hold**, for any height that is read. -/
theorem no_place (ex : plc r 1 0 t = sunk) (ey : tgt r 1 0 t = late') : ¬ ∃ X, (∃ β, ∃ p : Fin 8, ∃ a, Leads (plc r 1 0 t) β p ∧ a ∈ palette hue ∧ InFinal 8 (palette hue) (seenBy hue (plc r 1 0 t) p a) X) ∧
    ∀ f : Fin 8, Inner 8 (plc r 1 0 t f).1 → Fit hue (plc r 1 0 t) f ((tgt r 1 0 t f).2 - rowOf hue X f) := by
  rintro ⟨X, ⟨β, p, a, hp, -, hI⟩, h⟩
  rw [ex, ey] at h
  rw [ex] at hp hI
  obtain ⟨h1, h2⟩ := sunk_forbids hp hI
  exact h2 (h 2 h1)

/-- **Both alternatives of `LeadBad` hold under the height `0`**: the followers `3` and `4`, which are left beside `offRows`, are `First`; they have one colour, and four targets are `1` below their rows. -/
theorem sunk_both (ex : plc r 1 0 t = sunk) (ey : tgt r 1 0 t = late') :
    (∀ k : Fin 8, k ∉ offRows r 1 0 0 t → Inner 8 (plc r 1 0 t k).1 → tgt r 1 0 t k = plc r 1 0 t k → gap hue (plc r 1 0 t) 0 k = 0 → SevenLastPending.First (offRows r 1 0 0 t) hue (plc r 1 0 t) k) ∧
      ¬ TwoHues (offRows r 1 0 0 t) hue (plc r 1 0 t) ∧ ∃ f : Fin 8, Inner 8 (plc r 1 0 t f).1 ∧ (tgt r 1 0 t f).2 - rowOf hue 0 f ≤ -(3 / 4) := by
  have inn : ∀ {j : Fin 8}, Inner 8 (plc r 1 0 t j).1 → j ≠ 0 ∧ j ≠ 7 := fun h => by rw [ex] at h; exact sunk_inner.1 h
  refine ⟨fun k hk hi _ _ => ?_, ?_, 1, by rw [ex]; exact sunk_inner.2 (by decide), ?_⟩
  · obtain ⟨β, p, hp, hc, h⟩ := late_first (M := offRows r 1 0 0 t) (fun j hj h => rest_of ex ey hj h) (rest_of ex ey (inn hi) hk)
    rw [ex]
    refine ⟨β, p, ⟨hp.1, by rw [sunk_fst]; exact hp.2⟩, hc, fun j hj hf hjc => ?_⟩
    rw [sunk_fst] at hf ⊢
    rw [sunk_fst]
    exact h j hj hf hjc
  · rintro ⟨i, j, ⟨i1, i2⟩, ⟨j1, j2⟩, ne⟩
    refine ne ?_
    rcases rest_of ex ey (inn i2) i1 with rfl | rfl <;> rcases rest_of ex ey (inn j2) j1 with rfl | rfl <;> decide
  · rw [ey]
    rcases late_two (j := 1) (by decide) with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd h (by decide)
    · rw [h]; norm_num

end run

/-! ## 4. The looks after the last step -/

/-- The followers on one height, `-5/2`. -/
abbrev flat (L R : ℝ × ℝ) : Fin 8 → ℝ × ℝ := st L R (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))

theorem flat_ends (L R : ℝ × ℝ) : flat L R 0 = L ∧ flat L R 7 = R := st_ends

theorem flat_foll (L R : ℝ × ℝ) {j : Fin 8} (hj : Fol (Equiv.refl _) j) : (flat L R j).2 = -(5 / 2) := by
  have := fol8.1 hj
  fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2

/-- **A leader outside its base makes every view unsound.** -/
theorem blind_out {p j : Fin 8} {S : GridView 2} (hp : Leads x b p) (out : 0 < offs b (x p).1) (hV : Shows hue x j v S) : ¬ Sound 8 (palette hue) S := fun hS => by
  obtain ⟨c, hcS, -⟩ := hV.all p
  refine (hS.1 b hp.1 _ hcS hp.2).2 ?_
  have h0 := ne_zero five8 odd8 hp.1
  show Outside b (x p).1
  unfold Outside
  rw [ite_eq_right h0]
  unfold offs at out
  rwa [ite_eq_right h0] at out

/-- **All followers on one height, and the leaders more than `2/3` apart in height**: not sound. -/
theorem blind_apart (hc : Cells x (Equiv.refl _)) (flat : ∀ j, Fol (Equiv.refl _) j → (x j).2 = -(5 / 2)) (h0 : (x 0).2 = -(3 / 2)) (h7 : (x 7).2 = 0) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {S : GridView 2} (hV : Shows hue x j v S) : ¬ Sound 8 (palette hue) S := by
  have i2 : Fol (Equiv.refl (Fin 8)) 2 := fol8.2 (by decide)
  have i3 : Fol (Equiv.refl (Fin 8)) 3 := fol8.2 (by decide)
  have m2 := shown five8 hc hV i2 (by rcases hj with rfl | rfl <;> decide)
  have m3 := shown five8 hc hV i3 (by rcases hj with rfl | rfl <;> decide)
  rintro ⟨-, Y, hX | hX⟩
  · have a0 := abs_le.1 (lead_abs (sideL.leads hc) hV hX)
    have a7 := abs_le.1 (lead_abs (sideR.leads hc) hV hX)
    rw [h0] at a0; rw [h7] at a7
    linarith [a0.1, a7.2]
  · have h3 : |(x 2).2 - v - row Y (rk (palette hue) (hue 2))| ≤ 1 / 4 := (hX.1 _ m2 (foll_of five8 hc i2)).1
    have h4 : |(x 3).2 - v - row Y (rk (palette hue) (hue 3))| ≤ 1 / 4 := (hX.1 _ m3 (foll_of five8 hc i3)).1
    rw [show hue 2 = 0 by decide, SevenLastManyRoot.rk0, r1, flat 2 i2, abs_le] at h3
    rw [show hue 3 = 1 by decide, SevenLastManyRoot.rk1, r2, flat 3 i3, abs_le] at h4
    linarith [h3.1, h3.2, h4.1, h4.2]

/-- **The break of a leader whose view is not sound**, all followers at `-5/2`: from its base column level outwards to `1/2`; there down to `-17/2`; and from this height back to `2/5`. -/
theorem look_flat (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (flat : ∀ j, Fol (Equiv.refl _) j → (x j).2 = -(5 / 2)) (h : x l = SevenLastManyRoot.pt b u y) (hy : y = -(3 / 2) ∨ y = 0 ∨ y = -(17 / 2))
    (hu : u = 0 ∨ u = -(1 / 2)) (blind : ∀ (v : ℝ) (W : GridView 2), Shows hue x l v W → ¬ Sound 8 (palette hue) W) :
    (u = 0 → y ≠ -(17 / 2) → Dest x l (SevenLastManyRoot.pt b (-(1 / 2)) y)) ∧ (u = -(1 / 2) → y ≠ -(17 / 2) → Dest x l (SevenLastManyRoot.pt b u (-(17 / 2)))) ∧ (u = -(1 / 2) → y = -(17 / 2) → Dest x l (SevenLastManyRoot.pt b (-(2 / 5)) y)) := by
  have hl := S.leads hc
  have on : offs b (x l).1 = -u := by rw [h, offs_pt S]
  have yy : (x l).2 = y := by rw [h]; rfl
  have nl := no_fol0 S.ne.2
  have κ2 : (((palette hue).card : ℕ) : ℝ) = 2 := by rw [SevenLastManyRoot.card8]; norm_num
  have i1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have key : ∀ Q s, Sight (lower (x l).2 x) hue l Q → GridStep 1 8 (palette hue) Q (x l).1 s → BreakAt 1 8 (palette hue).card Q b (x l).1 (-(5 / 2) - y) s := fun Q s hQ hs => by
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · have hX := (homeAt_iff hv).1 h
      have a1 := hX.1 1 ((fol_iff five8 hc).1 i1)
      have a2 := (hX.2.1 _ _ hl).2
      rw [flat 1 i1] at a1
      rw [on, ← a1, yy] at a2
      rcases hy with rfl | rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num at a2
    · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
      rw [on] at this
      rcases hu with rfl | rfl <;> norm_num at this
    · exact absurd hl.2 (h' _ hl.1)
    obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, -⟩, hB⟩
    · exact absurd hS (blind _ _ (shows_lead hQ k))
    obtain ⟨q1, q2⟩ := tidy_inner five8 hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 q1
    have hqw : (x j).2 - (x l).2 = w := hqw
    rw [flat j ((fol_iff five8 hc).2 q2), yy] at hqw
    rw [hqw]; exact hB
  have out : ∀ c : ℝ, b + outward 1 b (x l).1 * c = b - Real.sign b * -c := fun c => by unfold outward; rw [ite_eq_right S.sign.1]; ring
  refine ⟨fun u0 y1 Q s hQ hs => ?_, fun u1 y1 Q s hQ hs => ?_, fun u1 y1 Q s hQ hs => ?_⟩ <;> have hB := key Q s hQ hs <;> unfold BreakAt at hB <;> rw [on, κ2] at hB
  · subst u0
    have y2 : y = -(3 / 2) ∨ y = 0 := by rcases hy with h | h | h; exacts [.inl h, .inr h, absurd h y1]
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
    · norm_num at h25
    · rcases y2 with rfl | rfl <;> norm_num at h2
    · rw [yy]
      exact Prod.ext (by show b + outward 1 b (x l).1 / 2 = b - Real.sign b * -(1 / 2); rw [← out]; ring) (zero_add _)
    · exact absurd ⟨by norm_num, by rcases y2 with rfl | rfl <;> norm_num⟩ h2
  · have y2 : y = -(3 / 2) ∨ y = 0 := by rcases hy with h | h | h; exacts [.inl h, .inr h, absurd h y1]
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨h2, -⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · rw [u1] at h25; norm_num at h25
    · rcases y2 with rfl | rfl <;> norm_num at h2
    · rw [u1] at h2; norm_num at h2
    · rw [yy, h]
      refine Prod.ext rfl ?_
      show -(5 / 2) - y - 2 * 2 - 2 + y = -(17 / 2)
      ring
  · rcases hB with ⟨h25, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩
    · rw [u1] at h25; norm_num at h25
    · rw [yy]
      exact Prod.ext (by show b + outward 1 b (x l).1 * (2 / 5) = b - Real.sign b * -(2 / 5); rw [← out]) (zero_add _)
    · exact absurd (by rw [y1]; norm_num) h2

/-! ## 5. The run -/

variable {δ : ℝ} {x' y₀ y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

/-- **Some run from `SevenLastManyRoot.first` makes its last look at some `t` in the state `sunk`**, all states up to `t` are `Upto`, and it comes later to the places `x` with the targets `y`. -/
def After (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 twice δ first first_cells) (N t : ℕ), SevenLooseRun.Good r ∧ t < N ∧ (∀ s ≤ t, Upto (vis (r.state s))) ∧ r.Looks t 0 ∧ vis (r.state t) = (sunk, late') ∧
    vis (r.state (t + 1)) = (sunk, flat (-(7 / 2), -(3 / 2)) BR) ∧ Norm hue (r.state N) x y

/-- **The run up to the last step**: the run of `half_two`, then follower `1` goes on to `-7/4`, and the left leader looks. -/
theorem after_step (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : After δ sunk (flat (-(7 / 2), -(3 / 2)) BR) := by
  obtain ⟨r₁, N₁, g₁, ok, m₁⟩ := half_two hδ hδ'
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := move_ext (O := Upto) (i := 1) (β := 1 / 4) (x' := sunk) odd8 g₁ m₁ (by norm_num) (by norm_num) (.inl .last) (by
    have e : partWay (late 1) (late' 1) (1 / 4) = (-(5 / 2), -(7 / 4)) := by
      show partWay (-(5 / 2), -(3 / 2)) (-(5 / 2), -(5 / 2)) (1 / 4) = _
      unfold partWay; refine Prod.ext ?_ ?_ <;> norm_num
    rw [e]; exact (upd (0, 0) _).2.1.1) sunk_cells (.inr rfl)
  obtain ⟨r, N, g, E, m, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 0) (d := (-(7 / 2), -(3 / 2))) (β := 1) odd8 two_hues g₂ m₂ sunk_tgt.1.1 look_last
    (cell_l ⟨by norm_num, by norm_num⟩) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd _ 0).1.1 (cells_st ⟨⟨by norm_num, by norm_num⟩, ends_B.2⟩) trivial trivial
  refine ⟨r, N, t, g, t2, fun s hs => ?_, hl, vt, vt', m⟩
  rcases le_total s N₂ with h | h
  · rw [E.old s h]
    rcases le_total s N₁ with h' | h'
    · rw [E₂.old s h']; exact .inl (ok s h')
    · exact E₂.ok s h' h
  · rw [hall s h hs]; exact .inr rfl

theorem After.move {g : ℝ × ℝ} (a : After δ x y₀) (i : Fin 8) (hg : y₀ i = g) (hx' : Function.update x i g = x') (hc : Cells x' (Equiv.refl _)) : After δ x' y₀ := by
  obtain ⟨r, N, t, gd, tN, ok, hl, vt, vt', m⟩ := a
  obtain ⟨r', N', gd', E, m'⟩ := move_ext (O := fun _ => True) (i := i) (β := 1) (x' := x') odd8 gd m zero_le_one le_rfl trivial (by rw [part_one, hg]; exact hx') hc trivial
  exact ⟨r', N', t, gd', tN.trans_le E.le, fun s hs => by rw [E.old s (hs.trans tN.le)]; exact ok s hs, ⟨(E.evs t tN).trans hl.1, by rw [E.old t tN.le]; exact hl.2⟩, by rw [E.old t tN.le]; exact vt,
    by rw [E.old (t + 1) tN]; exact vt', m'⟩

theorem After.look {p : ℝ × ℝ} (a : After δ x y₀) (i : Fin 8) (hp : x i = p) (hy : y₀ i = p) (hd : Dest x i d) (hcd : FCol 8 (i : ℕ) d.1) (hy' : Function.update y₀ i d = y')
    (hc : Cells y' (Equiv.refl _)) : After δ x y' := by
  obtain ⟨r, N, t, gd, tN, ok, hl, vt, vt', m⟩ := a
  obtain ⟨r', N', gd', E, m', -⟩ := look_ext (O := fun _ => True) (i := i) (β := 1) odd8 two_hues gd m (hy.trans hp.symm) hd hcd zero_le_one le_rfl (part_one _ _).symm (.inl rfl) hy' hc trivial trivial
  exact ⟨r', N', t, gd', tN.trans_le E.le, fun s hs => by rw [E.old s (hs.trans tN.le)]; exact ok s hs, ⟨(E.evs t tN).trans hl.1, by rw [E.old t tN.le]; exact hl.2⟩, by rw [E.old t tN.le]; exact vt,
    by rw [E.old (t + 1) tN]; exact vt', m'⟩

/-- The place of the left leader, or of the right one, `u` inside its base. -/
abbrev PL (u v : ℝ) : ℝ × ℝ := SevenLastManyRoot.pt (-(7 / 2)) u v
@[inherit_doc PL] abbrev PR (u v : ℝ) : ℝ × ℝ := SevenLastManyRoot.pt (7 / 2) u v

theorem cL (h : u = 0 ∨ u = -(1 / 2) ∨ u = -(2 / 5)) : -(1 / 2) ≤ u ∧ u < 1 / 3 := by rcases h with rfl | rfl | rfl <;> norm_num

theorem cells_flat {u' v' : ℝ} (h : u = 0 ∨ u = -(1 / 2) ∨ u = -(2 / 5)) (h' : u' = 0 ∨ u' = -(1 / 2) ∨ u' = -(2 / 5)) : Cells (flat (PL u v) (PR u' v')) (Equiv.refl _) :=
  cells_st ⟨endL (cL h), endR (cL h')⟩

/-- **After the last step all robots come to rest, the followers on one height.** -/
theorem after_flat (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : After δ (flat (PL 0 (-(3 / 2))) (PR 0 0)) (flat (PL 0 (-(3 / 2))) (PR 0 0)) := by
  have eL : PL 0 (-(3 / 2)) = (-(7 / 2), -(3 / 2)) := by unfold PL; rw [pt_L, add_zero]
  have eR : PR 0 0 = BR := by unfold PR BR; rw [pt_R, sub_zero]
  have eE : SevenLastHomeOld.Ends (-(7 / 2), -(3 / 2)) BR := ⟨⟨by norm_num, by norm_num⟩, ends_B.2⟩
  rw [eL, eR]
  have a0 := after_step hδ hδ'
  have a1 := a0.move 0 st_ends.1 (upd _ 0).1.1 (cells_st eE)
  have a2 := a1.move 1 st_foll.1.1 (upd (0, 0) _).2.1.1 (cells_st eE)
  have a3 := a2.move 2 st_foll.1.2.1 (upd (0, 0) _).2.1.2.1 (cells_st eE)
  have a4 := a3.move 5 st_foll.2.2.1 (upd (0, 0) _).2.2.2.1 (cells_st eE)
  exact a4.move 6 st_foll.2.2.2 (upd (0, 0) _).2.2.2.2 (cells_st eE)

/-- **Then both leaders go out, down, and back to `2/5`**: they wait there on one height, `-17/2`. -/
theorem after_wait (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : After δ (flat (PL (-(2 / 5)) (-(17 / 2))) (PR (-(2 / 5)) (-(17 / 2)))) (flat (PL (-(2 / 5)) (-(17 / 2))) (PR (-(2 / 5)) (-(17 / 2)))) := by
  have k0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = -(1 / 2) ∨ (0 : ℝ) = -(2 / 5) := .inl rfl
  have k1 : (-(1 / 2) : ℝ) = 0 ∨ (-(1 / 2) : ℝ) = -(1 / 2) ∨ (-(1 / 2) : ℝ) = -(2 / 5) := .inr (.inl rfl)
  have k2 : (-(2 / 5) : ℝ) = 0 ∨ (-(2 / 5) : ℝ) = -(1 / 2) ∨ (-(2 / 5) : ℝ) = -(2 / 5) := .inr (.inr rfl)
  -- a leader outside blinds both
  have oL : ∀ {u v : ℝ} {R : ℝ × ℝ} {j : Fin 8}, u < 0 → Cells (flat (PL u v) R) (Equiv.refl _) → ∀ (w : ℝ) (W : GridView 2), Shows hue (flat (PL u v) R) j w W → ¬ Sound 8 (palette hue) W :=
    fun hu hc w W hV => blind_out (sideL.leads hc) (by show 0 < offs _ (SevenLastManyRoot.pt _ _ _).1; rw [offs_pt sideL]; linarith) hV
  have oR : ∀ {u v : ℝ} {L : ℝ × ℝ} {j : Fin 8}, u < 0 → Cells (flat L (PR u v)) (Equiv.refl _) → ∀ (w : ℝ) (W : GridView 2), Shows hue (flat L (PR u v)) j w W → ¬ Sound 8 (palette hue) W :=
    fun hu hc w W hV => blind_out (sideR.leads hc) (by show 0 < offs _ (SevenLastManyRoot.pt _ _ _).1; rw [offs_pt sideR]; linarith) hV
  have fl : ∀ L R : ℝ × ℝ, ∀ j, Fol (Equiv.refl (Fin 8)) j → (flat L R j).2 = -(5 / 2) := fun L R j hj => flat_foll L R hj
  have h1 : (-(1 / 2) : ℝ) < 0 := by norm_num
  have n1 : (-(3 / 2) : ℝ) ≠ -(17 / 2) := by norm_num
  have n2 : (0 : ℝ) ≠ -(17 / 2) := by norm_num
  have a0 := after_flat hδ hδ'
  -- the right leader goes out
  have a1 : After δ _ (flat (PL 0 (-(3 / 2))) (PR (-(1 / 2)) 0)) := a0.look 7 rfl rfl
    ((look_flat sideR (cells_flat k0 k0) (fl _ _) rfl (.inr (.inl rfl)) (.inl rfl) fun v W hV => blind_apart (cells_flat k0 k0) (fl _ _) rfl rfl (.inr rfl) hV).1 rfl n2)
    (cell_r (endR (cL k1))) (upd _ 0).1.2 (cells_flat k0 k1)
  have a2 := a1.move 7 st_ends.2 (upd _ 0).1.2 (cells_flat k0 k1)
  -- the left leader goes out
  have a3 : After δ _ (flat (PL (-(1 / 2)) (-(3 / 2))) (PR (-(1 / 2)) 0)) := a2.look 0 rfl rfl
    ((look_flat sideL (cells_flat k0 k1) (fl _ _) rfl (.inl rfl) (.inl rfl) (oR h1 (cells_flat k0 k1))).1 rfl n1) (cell_l (endL (cL k1))) (upd _ 0).1.1 (cells_flat k1 k1)
  have a4 := a3.move 0 st_ends.1 (upd _ 0).1.1 (cells_flat k1 k1)
  -- both go down
  have a5 : After δ _ (flat (PL (-(1 / 2)) (-(17 / 2))) (PR (-(1 / 2)) 0)) := a4.look 0 rfl rfl
    ((look_flat sideL (cells_flat k1 k1) (fl _ _) rfl (.inl rfl) (.inr rfl) (oR h1 (cells_flat k1 k1))).2.1 rfl n1) (cell_l (endL (cL k1))) (upd _ 0).1.1 (cells_flat k1 k1)
  have a6 := a5.move 0 st_ends.1 (upd _ 0).1.1 (cells_flat k1 k1)
  have a7 : After δ _ (flat (PL (-(1 / 2)) (-(17 / 2))) (PR (-(1 / 2)) (-(17 / 2)))) := a6.look 7 rfl rfl
    ((look_flat sideR (cells_flat k1 k1) (fl _ _) rfl (.inr (.inl rfl)) (.inr rfl) (oR h1 (cells_flat k1 k1))).2.1 rfl n2) (cell_r (endR (cL k1))) (upd _ 0).1.2 (cells_flat k1 k1)
  have a8 := a7.move 7 st_ends.2 (upd _ 0).1.2 (cells_flat k1 k1)
  -- both go back to `2/5`
  have a9 : After δ _ (flat (PL (-(2 / 5)) (-(17 / 2))) (PR (-(1 / 2)) (-(17 / 2)))) := a8.look 0 rfl rfl
    ((look_flat sideL (cells_flat k1 k1) (fl _ _) rfl (.inr (.inr rfl)) (.inr rfl) (oR h1 (cells_flat k1 k1))).2.2 rfl rfl) (cell_l (endL (cL k2))) (upd _ 0).1.1 (cells_flat k2 k1)
  have a10 := a9.move 0 st_ends.1 (upd _ 0).1.1 (cells_flat k2 k1)
  have a11 : After δ _ (flat (PL (-(2 / 5)) (-(17 / 2))) (PR (-(2 / 5)) (-(17 / 2)))) := a10.look 7 rfl rfl
    ((look_flat sideR (cells_flat k2 k1) (fl _ _) rfl (.inr (.inr rfl)) (.inr rfl) (oR h1 (cells_flat k2 k1))).2.2 rfl rfl) (cell_r (endR (cL k2))) (upd _ 0).1.2 (cells_flat k2 k2)
  exact a11.move 7 st_ends.2 (upd _ 0).1.2 (cells_flat k2 k2)

/-! ## 6. The result -/

/-- **The first last step** `t` of a run from rest, in the state `sunk`; the left leader looks and gets the target `-3/2`. -/
structure Reached (r : Run five8 twice δ first first_cells) (t : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (team five8 hue twice first first_cells).1 r
  duo : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7
  frame : IsFrame 8 1 0 (Finset.univ.image (points first))
  start : plc r 1 0 0 = first ∧ tgt r 1 0 0 = first
  root : SevenLastOutsideOld.RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0
  opn : ∀ s ≤ t, ¬ Over r 1 0 s
  none : ∀ s < t, ¬ LastStep r 1 0 s
  last : LastStep r 1 0 t
  places : plc r 1 0 t = sunk
  targets : tgt r 1 0 t = late'
  looks : r.Looks t 0
  next : plc r 1 0 (t + 1) = sunk ∧ tgt r 1 0 (t + 1) = flat (-(7 / 2), -(3 / 2)) BR

/-- A run that comes to the places `x` with the targets `y` after its last step. -/
theorem reached (hδ : 0 < δ) (a : After δ x y₀) : ∃ (r : Run five8 twice δ first first_cells) (t T : ℕ), Reached r t ∧ t < T ∧ plc r 1 0 T = x ∧ tgt r 1 0 T = y₀ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₀, N, t, g, htN, hO, hl, vt, vt', m⟩ := a
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 two_hues hδ hr
  have hF := (framed_points five8 first_cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 0 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, Upto (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = sunk := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = late' := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have xt' : plc r 1 0 (t + 1) = sunk := (congrArg Prod.fst (V (t + 1) htN)).trans (congrArg Prod.fst vt')
  have yt' : tgt r 1 0 (t + 1) = flat (-(7 / 2), -(3 / 2)) BR := (congrArg Prod.snd (V (t + 1) htN)).trans (congrArg Prod.snd vt')
  have vN := (V N le_rfl).trans (m.vis five8)
  have D : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := 7 / 2) (l' := 7) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideR.leads sunk_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or sunk_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl D₂.ne
    · exact D₂
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => upto_open (nw s h)
  have e0 : plc r 1 0 0 = first := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = first := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => upto_no_last (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W : offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 ∧ offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show first 0 = _ from st_ends.1, offs_pt sideL]; linarith, by rw [show first 7 = _ from st_ends.2, offs_pt sideR]; linarith⟩
  have K := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W
  refine ⟨r, t, N, ⟨hr, D, hF, ⟨e0, f0⟩, K, no, nl, .inr ⟨-(7 / 2), 0, by rw [xt]; exact sideL.leads sunk_cells, by rw [xt]; rfl, L, by rw [xt]; exact sunk_snd, ?_, by rw [yt', (flat_ends _ _).1]⟩, xt, yt, L, xt', yt'⟩,
    htN, congrArg Prod.fst vN, congrArg Prod.snd vN⟩
  rw [yt', xt, (flat_ends _ _).1, show sunk 0 = BL from st_ends.1]
  intro h
  have h : (-(3 / 2) : ℝ) = 0 := congrArg Prod.snd h
  norm_num at h

section state

variable {r : Run five8 twice δ first first_cells} {t : ℕ}

theorem Reached.home (h : Reached r t) : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β := fun β p hp => by
  rw [h.places] at hp ⊢
  rw [h.targets, (sunk_home hp).1, (sunk_home hp).2]
  exact ⟨rfl, rfl⟩

theorem Reached.no_call (h : Reached r t) (g : Fin 8) : ¬ SevenLooseCut.Called r 1 0 t g := by
  rintro ⟨hi, hl, -⟩
  rw [h.places] at hi
  have e := hl.1.symm.trans h.looks.1
  injection e with e
  exact (sunk_inner.1 hi).1 e

/-- **Four old targets**: exactly the followers `1`, `2`, `5`, `6` are not at their targets. -/
theorem Reached.old (h : Reached r t) (j : Fin 8) (hj : j ≠ 0 ∧ j ≠ 7) : tgt r 1 0 t j ≠ plc r 1 0 t j ↔ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 := by
  rw [h.places, h.targets]
  have ne : ∀ {p q : ℝ × ℝ} {a v w : ℝ}, p = (a, v) → q = (a, w) → v ≠ w → p ≠ q := fun h1 h2 h h' => h (congrArg Prod.snd (h1.symm.trans (h'.trans h2)))
  have six : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by revert hj; revert j; decide
  rcases six with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (ne st_foll.1.1 st_foll.1.1 (by norm_num)) (by decide)
  · exact iff_of_true (ne st_foll.1.2.1 st_foll.1.2.1 (by norm_num)) (by decide)
  · exact iff_of_false (fun h => h sunk_tgt.2.1) (by decide)
  · exact iff_of_false (fun h => h sunk_tgt.2.2) (by decide)
  · exact iff_of_true (ne st_foll.2.2.1 st_foll.2.2.1 (by norm_num)) (by decide)
  · exact iff_of_true (ne st_foll.2.2.2 st_foll.2.2.2 (by norm_num)) (by decide)

theorem Reached.leadStep (h : Reached r t) : LeadStep r 1 0 t := by
  refine ⟨-(7 / 2), (0 : Fin 8), (0 : Fin 2), 0, by rw [h.places]; exact sideL.leads sunk_cells, by rw [h.places]; rfl, h.looks, by rw [h.places, h.targets]; exact sunk_tgt.1.1, mem8 0,
    by rw [h.places]; exact sunk_final, ?_, by rw [h.next.2, (flat_ends _ _).1]⟩
  rw [h.next.2, h.places, (flat_ends _ _).1, show sunk 0 = BL from st_ends.1]
  intro h
  have h : (-(3 / 2) : ℝ) = 0 := congrArg Prod.snd h
  norm_num at h

theorem Reached.two (h : Reached r t) : TwoPending r 1 0 t :=
  ⟨(1 : Fin 8), (2 : Fin 8), by decide, by rw [h.places]; exact sunk_inner.2 (by decide), by rw [h.places]; exact sunk_inner.2 (by decide), (h.old 1 (by decide)).2 (by decide), (h.old 2 (by decide)).2 (by decide)⟩

/-- **`StepLeft`, second kind**: no leader is inside, both are home, and a leader steps beside old targets. -/
theorem Reached.stepLeft (h : Reached r t) : StepLeft r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 t := ⟨h.two, h.no_call, .inr ⟨h.home, h.leadStep⟩⟩

theorem Reached.first_inner (h : Reached r t) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : Inner 8 (plc r 1 0 0 j).1 := by
  rw [h.start.1]; exact (fol_iff five8 first_cells).1 (fol8.2 hj)

theorem Reached.present (h : Reached r t) : Present r 1 0 0 7 := fun p hp =>
  ⟨(3 : Fin 8), h.first_inner (by decide), by
    show hue 3 = hue p
    rcases hp with rfl | rfl
    exacts [(by decide : hue 3 = hue 0), (by decide : hue 3 = hue 7)]⟩

theorem Reached.not_mono (h : Reached r t) : ¬ Mono r 1 0 0 7 := by
  rintro ⟨a, ha, -, -⟩
  have h2 : hue 2 = a := ha (2 : Fin 8) (h.first_inner (by decide))
  have h3 : hue 3 = a := ha (3 : Fin 8) (h.first_inner (by decide))
  exact absurd (h2.trans h3.symm) (by decide)

/-- **`LeadBad` holds at this step**, and under the same height `0` with each of its two alternatives. -/
theorem Reached.leadBad (h : Reached r t) : LeadBad r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := by
  have ho := off_iff h.places h.targets
  have half : ∀ {b : ℝ} {k : Fin 8}, k = 3 ∨ k = 4 → Own b (sunk k).1 → ∃ k ∈ halfOf (plc r 1 0 t) b, k ∉ offRows r 1 0 0 t := fun {b k} hk ho' =>
    ⟨k, mem_half.2 (by rw [h.places]; exact ⟨foll_of five8 sunk_cells (fol8.2 (by rcases hk with rfl | rfl <;> decide)), ho'⟩), fun h' => by
      have := (ho k).1 h'; revert this; rcases hk with rfl | rfl <;> decide⟩
  have reads := sideL.leads sunk_cells
  refine ⟨h.not_mono, 0, ⟨-(7 / 2), (0 : Fin 8), (0 : Fin 2), by rw [h.places]; exact reads, mem8 0, by rw [h.places]; exact sunk_final⟩, ⟨(2 : Fin 8), ?_⟩,
    half (.inl rfl) (by show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num), half (.inr rfl) (by show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num), .inr (sunk_both h.places h.targets).2⟩
  rw [h.places, h.targets]
  exact sunk_forbids reads sunk_final

/-- What is left of `StepLeft` after `SevenLastLeadLeft.over_or_stepBad` holds too. -/
theorem Reached.stepBad (h : Reached r t) : StepBad r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 t := ⟨h.two, h.no_call, .inr ⟨h.home, h.leadStep, h.leadBad⟩⟩

end state

/-- Two leaders that wait on one height: the start is over. -/
theorem wait_over {r : Run five8 twice δ first first_cells} {T : ℕ} (ex : plc r 1 0 T = flat (PL (-(2 / 5)) (-(17 / 2))) (PR (-(2 / 5)) (-(17 / 2))))
    (ey : tgt r 1 0 T = flat (PL (-(2 / 5)) (-(17 / 2))) (PR (-(2 / 5)) (-(17 / 2)))) : Over r 1 0 T := by
  have hc : Cells (flat (PL (-(2 / 5)) (-(17 / 2))) (PR (-(2 / 5)) (-(17 / 2)))) (Equiv.refl _) := cells_flat (.inr (.inr rfl)) (.inr (.inr rfl))
  refine .inr (.inl fun b l hl => ?_)
  have hl : Leads (plc r 1 0 T) b l := hl
  show ((offs b (plc r 1 0 T l).1 = 2 / 5 ∧ offs b (tgt r 1 0 T l).1 = 2 / 5) ∧ ∀ f : Fin 8, Inner 8 (plc r 1 0 T f).1 → (plc r 1 0 T l).2 - 1 / 10 ≤ (plc r 1 0 T f).2 ∧ (plc r 1 0 T l).2 - 1 / 10 ≤ (tgt r 1 0 T f).2)
  rw [ex] at hl ⊢
  rw [ey]
  have hf : ∀ f : Fin 8, Inner 8 (flat (PL (-(2 / 5)) (-(17 / 2))) (PR (-(2 / 5)) (-(17 / 2))) f).1 → (flat (PL (-(2 / 5)) (-(17 / 2))) (PR (-(2 / 5)) (-(17 / 2))) f).2 = -(5 / 2) :=
    fun f h => flat_foll _ _ ((fol_iff five8 hc).2 h)
  rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : offs (7 / 2) (SevenLastManyRoot.pt (7 / 2) (-(2 / 5)) (-(17 / 2))).1 = 2 / 5 := by rw [offs_pt sideR, neg_neg]
    exact ⟨⟨e, e⟩, fun f h => by rw [hf f h]; show (-(17 / 2) : ℝ) - 1 / 10 ≤ _ ∧ (-(17 / 2) : ℝ) - 1 / 10 ≤ _; norm_num⟩
  · have e : offs (-(7 / 2)) (SevenLastManyRoot.pt (-(7 / 2)) (-(2 / 5)) (-(17 / 2))).1 = 2 / 5 := by rw [offs_pt sideL, neg_neg]
    exact ⟨⟨e, e⟩, fun f h => by rw [hf f h]; show (-(17 / 2) : ℝ) - 1 / 10 ≤ _ ∧ (-(17 / 2) : ℝ) - 1 / 10 ≤ _; norm_num⟩

/-- **`StepLeft` of the second kind, with `LeadBad`, is reached from rest**: eight robots, two colours, every least move `0 < δ ≤ 1/50`.  There are an admitted run from idle robots in a frame and a time `t`
(`Reached`): the start is not over up to `t`, and the first last step is at `t`.  At `t` both leaders are home with their targets, four followers have old targets and the left leader steps (`StepLeft`).  `LeadBad`
holds; the first case of `LeadLeft`, a forbidden place with all targets allowed, holds for no height that is read.  **The start of this run is over at some later time `T`**, with both leaders waiting. -/
theorem step_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ first first_cells) (t T : ℕ), Reached r t ∧
    (StepLeft r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 t ∧ (∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β) ∧ LeadStep r 1 0 t) ∧
    (LeadBad r 1 0 (-(7 / 2)) (7 / 2) 0 7 t ∧ StepBad r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 t ∧
      ¬ ∃ X, (∃ β, ∃ p : Fin 8, ∃ a, Leads (plc r 1 0 t) β p ∧ a ∈ palette hue ∧ InFinal 8 (palette hue) (seenBy hue (plc r 1 0 t) p a) X) ∧
        ∀ f : Fin 8, Inner 8 (plc r 1 0 t f).1 → Fit hue (plc r 1 0 t) f ((tgt r 1 0 t f).2 - rowOf hue X f)) ∧
    t < T ∧ Over r 1 0 T := by
  obtain ⟨r, t, T, h, tT, ex, ey⟩ := reached hδ (after_wait hδ hδ')
  exact ⟨r, t, T, h, ⟨h.stepLeft, h.home, h.leadStep⟩, ⟨h.leadBad, h.stepBad, no_place h.places h.targets⟩, tT, wait_over ex ey⟩

end eight

end SevenLastReachStep

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
