module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightReach

@[expose] public section

/-!
# Even teams, C1 with three colours: `FarLeft` occurs

Hub task 7879, after 7866 (`SevenLastManyEightReach.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, item 3 of the task: the open pattern `FarLeft` of task 7866
cannot be excluded.  A run from rest reaches it, with three colours and no follower in a colour of a leader.  `EightLeft` with two or more such followers (items 1 and 2) stays OPEN.**

## Result

`far_reached`: eight robots, three colours, every least move `0 < δ ≤ 1/50`: an admitted run from idle robots, `RestRooted` at time `0`, and a time `t` such that the start is not over up to `t`, the first last step is at
`t`, and there C1, `Farthest` and all of `RemainsMany` hold.  So `FarLeft` holds from `0` to every `T ≥ t`.  The colours are `OneWears`, with no wearer at all, and not `NearLed`.

* So in `SevenLastManyEightReach.over_or_left_one` the alternative `FarLeft` cannot be dropped by a proof that it does not occur.
* `no_c1_of_near` also asks that the start is not over for some epochs after `t`.  This is not proved for the run, so the run does not refute that theorem with `OneWears` in place of `NearLed`.
* This does not say that the start is never over: what follows `t` is not studied.

## The run

Robots `0` to `7` from left to right, bases `-7/2` and `7/2`, colours `1 0 0 2 2 0 0 1`, so the ranks are `2 1 1 3 3 1 1 2`.  Under the level `X` the rows are `X - 3/2`, `X - 5/2`, `X - 7/2`.  `c₁ = cos (π/8) / 3` is the depth of the
signal point of rank `3` for the farthest follower of a half.

1. As in `SevenLastManyRoot.root_reached`, each leader dives and then goes level, and so shows rank `3` to the two nearer followers of its half.  They take the target `-7/2` and are on their rows `-3/2` when the leader calls the
   farthest one truly (`leg_one`, `leg_two`).  The two farthest followers stop their moves at the depth `c₁` and at `c₁ + 5/2`; both have not moved yet.
2. All sink: `1`, `2`, `5`, `6` to `-c₁ - 3/2`, and `3` and `4` to `-c₁`, where both leaders are.  Now no view is sound, and the leaders go level to their base columns.  **The level has dropped from `0` to `X = -c₁`** (`leg_three`).
3. The right leader calls `4` truly under `X` and comes home.  Follower `3` ends its move at `X - 5/2`, the row of the colour of the leaders (`leg_four`).
4. `3` looks, takes the colour of the leaders for its own, reads `X`, and gives a last signal: the first last step (`look_last₃`).  `1` and `2` are pending, and only `4` has its target near its row.

**Why the count of task 7866 leaves this case.**  The level may drop by `c₁ > 1/4` between the last call of `g` and the first last step, by a break of both leaders, and then the leaders are on the level again without a leader's
rise that would be a last step.

## Evidence that is no proof

The run was found by hand and checked, before it was written in Lean, by one scripted run of the exact simulator of task 7805 (vectors over a cyclotomic field, the literal rules), less than one CPU second; every look was as
said here.  No search was run.  All statements of this file are proofs and do not use it.

## Status

*Side* is `S : Side` (one half: base, leader, followers from the base inwards).  *Cells* is `hc` (each robot is in its cell).  *Leads* is `hl`.  *Seen* is `hj` (the robot that looks is a leader) and `hV : Shows` (`W` is what is seen from the
height `v`, true colours on the followers).  *Post* is `T : Post`: the places are those of a service under `X`.  *Run* is a run `r` of the team with the colours `hue₃`.  *State* is `ex`, `ey`: at `t` the places are `late₃ (-c₁)`, the targets
`late₃' (-c₁)`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`far_reached`** | `0 < δ ≤ 1/50`; eight robots, the colours `hue₃`, the start `first₃` | PROVED here: a run is given |
| `to_last₃`, `leg_one`, `leg_two`, `leg_three`, `leg_four` | the same: the run up to the last look, and its four parts | PROVED here |
| `Comes₃.zero`, `Comes₃.move`, `Comes₃.look` | the state before is reached (`a`), the places before and after (`hp`, `hg` or `hy`, `hx'` or `hy'`, `hc`), the states are `Now₃` (`h1`); `move`: `h`, a point on the way of `i`; `look`: `hd : Dest₃`, `hcd` (the new target is in its cell), `h` (the place where `i` stops is the target or at least `δ` away) | PROVED here |
| `e1`, `e3`, ..., `e41` | none; one look of the run each | PROVED here |
| `look_call₃` | Side, Post for the colours `κ`, `hκ` (`κ` is true but for `i`), `hi` (`i` in the half), `hs` (the leader is at its signal point of rank `3`), `h0` (`i` is at `X`) | PROVED here, one view |
| `look_ray`, `look_return`, `look_leave` | Side, Post for `hue₃`, `h` (the place of the leader), `h1`, `h2`, `h3` (the heights of its half); `look_ray` also `s0`; `look_return` also `todo` (some follower is off its row) | PROVED here, one view |
| `look_break₃` | Side, Cells, `near` (leaders near their bases), `u0`, `h` (the leader is strictly inside), `blind` (its view is not sound); then all followers at `0` and `-1 < y ≤ 3/4`, or one more than `3/4` lower | PROVED here, one view |
| `late_step₃`, `look_last₃`, `late_views₃` | none (the state `late₃ X`, any `X`; `late_step₃`: `hQ : Sight`) | PROVED here, one view |
| `blind_far` | Side, Cells, Leads, Seen, `h`, `hy` (the leader at the distance `c₁` and one of three heights), `h3` (the third follower at `0`) | PROVED here, one view |
| `blind_drop` | Side, Cells, Leads, Seen, `h` (the leader at `(s₁, X)`), `h1`, `h3` (the first follower at `X - 3/2`, the third at `X`) | PROVED here, one view |
| `blind_low` | Side, Cells, Leads, Seen, `h1`, `h2`, `h` (the first follower at `-3`, the second not under `-2`, the leader not under `-2/3`) | PROVED here, one view |
| `ray_point`, `seen_of`, `lead_third` | Leads, `hV`, and that the view is a service or final (`hR`, `hX`); the first two also Side, Cells, `h`, `u0`; `ray_point` also `u1`, `nj`; `seen_of` also `hj` | PROVED here, one view |
| `now_open₃`, `no_last₃` | Run, `h : Now₃` at `t`; `no_last₃` also `h' : Now₃` at `t + 1`, `hc'` (targets in their cells) and `hr` (a look moves nobody and is made by an idle robot) | PROVED here, one state |
| `now_kind`, `now_two`, `now_out`, `now_home`, `now_goes`, `not_clean₃`, `low_clean` | states of the run and bounds for their places | PROVED here |
| `late_C1₃`, `late_farthest`, `late_remains₃`, `late_out` | Run, State; `late_remains₃` also `inn` (the followers at time `0` are `1` to `6`); `late_out` also `hj`, `h` (a follower outside `offRows`) | PROVED here, one state |
| `fit_*`, `parked`, `left_home`, `post_mk₃`, `Served₃.lead` | the places of the leader and the followers of one half | PROVED here, one state |
| `sig_at₃`, `sg₁₃`, `sg₂₃`, `sg₃₃`, `more₃` and the other lemmas | places, colours and numbers for eight robots | PROVED here |
| `hue₃`, `hueₐ`, `late₃`, `late₃'`, `first₃`, `dropped`, `Now₃`, `Served₃`, `Dest₃`, `Comes₃`, `P₂`, `c₂`, `s₂`, `c₆`, `dep₂` | | DEFINED |
| `EightLeft` with two or more wearers of colours of leaders | | OPEN |
| From `FarLeft` the start is over in time | | OPEN |

Many lemmas are those of `SevenLastManyRoot.lean` for three colours; what does not depend on the colours is used from there.

## Not covered here

* **`EightLeft` with two or more followers that wear colours of leaders**: neither a state with its own target for each follower that it reaches in time (item 1), nor that such a state leads to a `Bunch`, or to `Cast` with `Sides` and
  `Sinks` (item 2).
* **What follows `FarLeft`**, in this run or in any other: whether the start is over in time from it.  The run after `t` is only some fair continuation.
* `EightLeft`, and so `EightFar` and `ReachLeft`, are not stated for this run: the order of the calls within a half, the last clause of `EightLeft`, is not proved for it.
* `LeaderLeft`; `OldCall`, `OldMove`, `OldLoose` and `LooseParted` (other tasks); colours that are not `Graded`.
* Starts that are not `RestRooted`.
* The run for other teams: `n ≥ 10`, other colourings or starts, more than three colours, one wearer, `δ > 1/50`.
* An admitted run that is never over: none is given and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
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

namespace SevenLastManyEightWearers

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff at_col on_col shows_lead foll_far sig_point sig_shift)
open SevenRowsNear (foll_of shown)
open SevenPoor (In view_half desc_sig called_step)
open SevenNotRich (points framed_points team)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Good Norm vis Ext init look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 half8 base8 baseL baseR col8 in_l in_r s₁ c₁ nums cell_l cell_r fol8 offs_l offs_r r1 r2 Ends)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half far)
open SevenLastManyPlaces (C1)
open SevenLastManyEightReach (OneWears NearLed Farthest FarLeft)
open SevenLastManyEightState (Wears)
open SevenLastManyRoot (Post serve_go Side sideR sideL offs_pt cols q₀ in_of near_pt st upd st_ends st_foll cells_st lead_or InL InR ends_of pt_R pt_L inL_pt inR_pt part_zero dists no_fol0 at_f way_v way_h
  way_f endL endR sq_v sq_h cell_1 cell_2 cell_3 cell_4 cell_5 cell_6 near_st o₁ stops frac wv wh wv' wh' full full' near_L near_R in_c more)

export SevenLastManyRoot (pt)

/-! ## 1. The colours and the signal points -/

/-- The colours, from the left base to the right one: the leaders have colour `1`, the followers farthest from them colour `2`, the four others colour `0`. -/
def hue₃ : Fin 8 → Fin 3 := ![1, 0, 0, 2, 2, 0, 0, 1]

theorem hues_three : ∃ i j : Fin 8, hue₃ i ≠ hue₃ j := by decide
theorem each_twice : ∀ i : Fin 8, ∃ j, j ≠ i ∧ hue₃ j = hue₃ i := by decide
theorem pal₃ : palette hue₃ = Finset.univ := by unfold palette; decide
theorem card₃ : (palette hue₃).card = 3 := by rw [pal₃]; rfl
theorem rank0 : rk (palette hue₃) 0 = 1 := by rw [pal₃]; unfold rk; decide
theorem rank1 : rk (palette hue₃) 1 = 2 := by rw [pal₃]; unfold rk; decide
theorem rank2 : rk (palette hue₃) 2 = 3 := by rw [pal₃]; unfold rk; decide
theorem mem₃ (a : Fin 3) : a ∈ palette hue₃ := by rw [pal₃]; exact Finset.mem_univ a
theorem row_3 (X : ℝ) : row X 3 = X - 7 / 2 := by unfold row; norm_num

variable {b X Y u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

theorem side_hues (S : Side b l f₁ f₂ f₃) : hue₃ l = 1 ∧ hue₃ f₁ = 0 ∧ hue₃ f₂ = 0 ∧ hue₃ f₃ = 2 := by
  rcases S with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl⟩ <;> decide

/-- The signal points of the follower at the distance `i + 1` from the base. -/
theorem sig_at₃ (S : Side b l f₁ f₂ f₃) (i k : ℕ) : sig 8 3 b X (b - Real.sign b * ((i : ℝ) + 1)) k =
    pt b (Real.cos ((3 * i + k) * (Real.pi / 24)) / 3) (X - Real.sin ((3 * i + k) * (Real.pi / 24)) / 3) := by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h1 : |b - Real.sign b * ((i : ℝ) + 1) - b| = (i : ℝ) + 1 ∧ Real.sign (b - Real.sign b * ((i : ℝ) + 1) - b) = -Real.sign b := by
    rcases S with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 7 / 2)]
      rw [show (7 / 2 - 1 * ((i : ℝ) + 1) - 7 / 2 : ℝ) = -((i : ℝ) + 1) by ring, abs_neg, abs_of_pos hi, Real.sign_of_neg (by linarith)]
      exact ⟨rfl, rfl⟩
    · rw [Real.sign_of_neg (by norm_num : (-(7 / 2) : ℝ) < 0)]
      rw [show (-(7 / 2) - -1 * ((i : ℝ) + 1) - -(7 / 2) : ℝ) = (i : ℝ) + 1 by ring, abs_of_pos hi, Real.sign_of_pos hi]
      exact ⟨rfl, by norm_num⟩
  have h2 : ang 8 3 b (b - Real.sign b * ((i : ℝ) + 1)) k = (3 * i + k) * (Real.pi / 24) := by
    unfold ang; rw [h1.1]; push_cast; ring
  unfold sig pt; rw [h2, h1.2]
  exact Prod.ext (by simp only; ring) rfl

/-- `cos (π/24) / 3` and `sin (π/24) / 3`. -/
def c₂ : ℝ := Real.cos (Real.pi / 24) / 3
@[inherit_doc c₂] def s₂ : ℝ := Real.sin (Real.pi / 24) / 3
/-- `cos (π/6) / 3`. -/
def c₆ : ℝ := Real.cos (Real.pi / 6) / 3

theorem more₃ : (c₁ < c₂ ∧ c₂ ≤ 1 / 3 ∧ 0 < s₂ ∧ s₂ < s₁) ∧ (1 / 4 < c₆ ∧ c₆ < c₁) ∧ 1 / 9 < s₁ ∧ c₂ ^ 2 + s₂ ^ 2 = 1 / 9 ∧ c₆ ^ 2 + (1 / 6) ^ 2 = 1 / 9 := by
  have p := Real.pi_pos
  have a1 : Real.cos (Real.pi / 8) < Real.cos (Real.pi / 24) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a2 : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 8) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a3 : 0 < Real.sin (Real.pi / 24) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have a4 : Real.sin (Real.pi / 24) < Real.sin (Real.pi / 8) := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have e0 := Real.sin_sq_add_cos_sq (Real.pi / 24)
  have e6 := Real.sin_sq_add_cos_sq (Real.pi / 6)
  rw [Real.sin_pi_div_six] at e6
  have b1 := Real.cos_le_one (Real.pi / 24)
  have b6 : 0 < Real.cos (Real.pi / 6) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e4 : Real.sin (Real.pi / 4) = 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by rw [← Real.sin_two_mul]; congr 1; ring
  rw [Real.sin_pi_div_four] at e4
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨-, -, m8, -⟩, -⟩ := more
  unfold q₀ at m8
  unfold c₂ s₂ c₆
  unfold s₁ at s0 s1 ⊢
  unfold c₁ at c0 c1 ⊢
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨by nlinarith, by linarith⟩, by nlinarith, ?_, ?_⟩ <;> nlinarith

theorem sg₁₃ (S : Side b l f₁ f₂ f₃) : sig 8 3 b X (colOf (Equiv.refl _) f₁) 1 = pt b c₂ (X - s₂) ∧ sig 8 3 b X (colOf (Equiv.refl _) f₁) 3 = pt b c₁ (X - s₁) := by
  have h1 := sig_at₃ (X := X) S 0 1
  have h2 := sig_at₃ (X := X) S 0 3
  rw [show ((0 : ℕ) : ℝ) + 1 = 1 by push_cast; ring] at h1 h2
  rw [show (3 * ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (Real.pi / 24) = Real.pi / 24 by push_cast; ring] at h1
  rw [show (3 * ((0 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) * (Real.pi / 24) = Real.pi / 8 by push_cast; ring] at h2
  rw [(cols S).1]
  exact ⟨h1, h2⟩

theorem sg₂₃ (S : Side b l f₁ f₂ f₃) : sig 8 3 b X (colOf (Equiv.refl _) f₂) 1 = pt b c₆ (X - 1 / 6) ∧ sig 8 3 b X (colOf (Equiv.refl _) f₂) 3 = pt b q₀ (X - q₀) := by
  have h1 := sig_at₃ (X := X) S 1 1
  have h2 := sig_at₃ (X := X) S 1 3
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by push_cast; ring] at h1 h2
  rw [show (3 * ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (Real.pi / 24) = Real.pi / 6 by push_cast; ring, Real.sin_pi_div_six, show (1 / 2 / 3 : ℝ) = 1 / 6 by norm_num] at h1
  rw [show (3 * ((1 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) * (Real.pi / 24) = Real.pi / 4 by push_cast; ring, Real.cos_pi_div_four, Real.sin_pi_div_four,
    show √2 / 2 / 3 = q₀ by unfold q₀; ring] at h2
  rw [(cols S).2.1]
  exact ⟨h1, h2⟩

theorem sg₃₃ (S : Side b l f₁ f₂ f₃) : sig 8 3 b X (colOf (Equiv.refl _) f₃) 3 = pt b s₁ (X - c₁) := by
  have h2 := sig_at₃ (X := X) S 2 3
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by push_cast; ring,
    show (3 * ((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) * (Real.pi / 24) = Real.pi / 2 - Real.pi / 8 by push_cast; ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at h2
  rw [(cols S).2.2]
  exact h2

/-! ## 2. The places that are not sound -/

/-- In a service the leader is at most `1/3` from the height. -/
theorem lead_third {Y : ℝ} {j : Fin 8} {S : GridView 3} (hl : Leads x b l) (hV : Shows hue₃ x j v S) (hX : InService 8 (palette hue₃) S Y) : |(x l).2 - v - Y| ≤ 1 / 3 := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  rcases hX.2.2 b hl.1 _ hcS hl.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
  · have h : (x l).2 - v = Y := congrArg Prod.snd h
    rw [h, sub_self, abs_zero]; norm_num
  · have e2 : (x l).2 - v - Y = s * ((sigOf 8 (palette hue₃) b Y q).2 - Y) := e2
    have e3 : (sigOf 8 (palette hue₃) b Y q).2 - Y = -(Real.sin (ang 8 (palette hue₃).card b q.1.1 (rk (palette hue₃) q.2)) / 3) := by unfold sigOf sig; ring
    rw [e2, e3, abs_mul, abs_of_nonneg s0, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.abs_sin_le_one (ang 8 (palette hue₃).card b q.1.1 (rk (palette hue₃) q.2))
    have h2 := abs_nonneg (Real.sin (ang 8 (palette hue₃).card b q.1.1 (rk (palette hue₃) q.2)))
    nlinarith

/-- **On a ray, not at the base**: in a service a leader strictly inside at `(u, y)` is a point of the segment to the signal point of a follower of its half. -/
theorem ray_point (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b u y) (u0 : 0 < u) (u1 : u < 1 / 3)
    {j : Fin 8} (nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j) {W : GridView 3} (hV : Shows hue₃ x j v W) (hR : Reach 8 (palette hue₃) W b Y ((x l).1, (x l).2 - v)) :
    ∃ C D t : ℝ, ((C = c₂ ∧ D = s₂) ∨ (C = c₆ ∧ D = 1 / 6) ∨ (C = s₁ ∧ D = c₁)) ∧ 0 ≤ t ∧ t ≤ 1 ∧ u = t * C ∧ Y + v - y = t * D := by
  obtain ⟨-, u2, u3, u4⟩ := side_hues S
  have ab : (x l).1 = b - Real.sign b * u := by rw [h]; rfl
  have yy : (x l).2 = y := by rw [h]; rfl
  rcases hR with h4 | ⟨p, hp, hf, ho, ⟨t, t0, t1, h4, h5⟩, -⟩
  · have h4 : (x l).1 = b := congrArg Prod.fst h4
    rw [ab] at h4
    have : Real.sign b * u = 0 := by linarith
    have : u = 0 := by linear_combination Real.sign b * this - u * S.sign.2
    linarith
  obtain ⟨k, hk, hkc⟩ := hV.back p hp
  have hpi : p.1.1 = (x k).1 := by rw [hk]
  rw [hpi] at hf ho
  have hkf := in_of S hc hl (by rw [h]; exact near_pt S u0.le u1) hf ho
  have hp2 : p.2 = hue₃ k := hkc ((fol_iff five8 hc).1 hkf.1) (nj k hkf)
  have h4 : (x l).1 - b = t * ((sigOf 8 (palette hue₃) b Y p).1 - b) := h4
  have h5 : (x l).2 - v - Y = t * ((sigOf 8 (palette hue₃) b Y p).2 - Y) := h5
  have so : sigOf 8 (palette hue₃) b Y p = sig 8 3 b Y (colOf (Equiv.refl _) k) (rk (palette hue₃) (hue₃ k)) := by
    unfold sigOf; rw [hpi, hp2, at_col five8 hc hkf.1, card₃]
  have key : ∀ C D : ℝ, sigOf 8 (palette hue₃) b Y p = pt b C (Y - D) → u = t * C ∧ Y + v - y = t * D := fun C D e => by
    rw [e] at h4 h5
    have h4 : (x l).1 - b = t * (b - Real.sign b * C - b) := h4
    have h5 : (x l).2 - v - Y = t * (Y - D - Y) := h5
    rw [ab] at h4; rw [yy] at h5
    exact ⟨by linear_combination (-Real.sign b) * h4 - (u - t * C) * S.sign.2, by linear_combination -h5⟩
  rcases S.mem.1 hkf with rfl | rfl | rfl
  · rw [u2, rank0, (sg₁₃ S).1] at so; exact ⟨_, _, t, .inl ⟨rfl, rfl⟩, t0, t1, key _ _ so⟩
  · rw [u3, rank0, (sg₂₃ S).1] at so; exact ⟨_, _, t, .inr (.inl ⟨rfl, rfl⟩), t0, t1, key _ _ so⟩
  · rw [u4, rank2, sg₃₃ S] at so; exact ⟨_, _, t, .inr (.inr ⟨rfl, rfl⟩), t0, t1, key _ _ so⟩

/-- What a sound view says of a follower `f` of the half of a leader strictly inside: it is at the level, or on its row, or the leader is at its signal point; or, in the final phase, it is on its row. -/
theorem seen_of (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b u y) (u0 : 0 < u) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {W : GridView 3} (hV : Shows hue₃ x j v W) (hX : InService 8 (palette hue₃) W Y ∨ InFinal 8 (palette hue₃) W Y) :
    |y - v - Y| ≤ 1 / 3 ∧ ∀ f, In (Equiv.refl (Fin 8)) b f → ((x f).2 - v = Y ∨ (x f).2 - v = row Y (rk (palette hue₃) (hue₃ f)) ∨
      pt b u (y - v) = sig 8 3 b Y (colOf (Equiv.refl _) f) (rk (palette hue₃) (hue₃ f))) ∧
      (InFinal 8 (palette hue₃) W Y → (x f).2 - v = row Y (rk (palette hue₃) (hue₃ f))) := by
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  obtain ⟨h1, h2⟩ := view_half S.sign.1 hl neg hV hX
  have yy : (x l).2 = y := by rw [h]; rfl
  rw [yy] at h1
  refine ⟨h1, fun f hf => ⟨?_, fun hF => ?_⟩⟩
  · have mm := shown five8 hc hV hf.1 (nj _ hf)
    rcases h2 _ mm (foll_of five8 hc hf.1) with (h4 | h4) | h4
    · exact .inl h4
    · exact .inr (.inl h4)
    · have h5 := desc_sig five8 hc hl hf hV rfl h4
      rw [card₃, h] at h5
      exact .inr (.inr h5)
  · exact SevenRowsNear.sig_right S.sign.1 hV hF hl neg _ (shown five8 hc hV hf.1 (nj _ hf)) (foll_of five8 hc hf.1)

/-- Two points `pt` that are the same. -/
theorem pt_inj (S : Side b l f₁ f₂ f₃) {u' v' : ℝ} (h : pt b u v = pt b u' v') : u = u' ∧ v = v' := by
  have h1 := offs_pt (u := u) (v := v) S
  rw [h, offs_pt S] at h1
  exact ⟨by linarith, congrArg Prod.snd h⟩

/-- **A leader inside at the distance `c₁`**, not on the ray of its nearest follower, while the third follower of its half is at height `0`: not sound for the true colours. -/
theorem blind_far (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b c₁ y) (hy : y = 1 / 2 ∨ y = -s₁ ∨ y = -q₀) (h3 : (x f₃).2 = 0)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows hue₃ x j v W) : ¬ Sound 8 (palette hue₃) W := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -, n1, -⟩ := more
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6⟩, p7, n2, n6⟩ := more₃
  obtain ⟨-, -, -, u4⟩ := side_hues S
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  have by1 : -(1 / 3) < y ∧ y ≤ 1 / 2 := by rcases hy with rfl | rfl | rfl <;> constructor <;> linarith
  rintro ⟨-, Y, hX⟩
  obtain ⟨h1, h2⟩ := seen_of S hc hl h (by linarith) hj hV hX
  obtain ⟨h2, h2'⟩ := h2 f₃ (S.mem.2 (.inr (.inr rfl)))
  rw [abs_le] at h1
  rw [u4, rank2, row_3, h3] at h2 h2'
  have eY : 0 - v = Y := by
    rcases h2 with h4 | h4 | h4
    · exact h4
    · linarith [h1.1, h1.2]
    · rw [sg₃₃ S] at h4
      linarith [(pt_inj S h4).1]
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all l
    obtain ⟨C, D, t, hCD, t0, t1, e1, e2⟩ := ray_point S hc hl h (by linarith) c1 nj hV (hX.2.2 b hl.1 _ hcS hl.2)
    have hD : 0 < D ∧ C ^ 2 + D ^ 2 = 1 / 9 ∧ C ≠ c₁ := by
      rcases hCD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p3, n2, p1.ne'⟩
      · exact ⟨by norm_num, n6, p6.ne⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
    exact SevenLastManyRoot.no_ray t0 t1 hD.1 hD.2.1 hD.2.2 e1 (by linear_combination e2 + eY) hy
  · linarith [h2' hX]

/-- **A leader at the last signal point, on the level of the third follower**, whose nearest follower is on its row under this level: not sound.  This is the state in which the level has dropped. -/
theorem blind_drop (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b s₁ X) (h1 : (x f₁).2 = X - 3 / 2) (h3 : (x f₃).2 = X)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows hue₃ x j v W) : ¬ Sound 8 (palette hue₃) W := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6⟩, p7, n2, n6⟩ := more₃
  obtain ⟨-, u2, -, u4⟩ := side_hues S
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  rintro ⟨-, Y, hX⟩
  obtain ⟨g1, g2⟩ := seen_of S hc hl h s0 hj hV hX
  obtain ⟨g3, g3'⟩ := g2 f₃ (S.mem.2 (.inr (.inr rfl)))
  obtain ⟨g4, g4'⟩ := g2 f₁ (S.mem.2 (.inl rfl))
  rw [abs_le] at g1
  rw [u4, rank2, row_3, h3] at g3 g3'
  rw [u2, rank0, r1, h1] at g4 g4'
  rcases hX with hX | hX
  · rcases g3 with g | g | g
    · obtain ⟨c, hcS, -⟩ := hV.all l
      obtain ⟨C, D, t, hCD, t0, t1, e1, e2⟩ := ray_point S hc hl h s0 (by linarith) nj hV (hX.2.2 b hl.1 _ hcS hl.2)
      have e2 : t * D = 0 := by linarith
      have hD : 0 < D := by rcases hCD with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith
      rcases mul_eq_zero.1 e2 with e | e
      · rw [e, zero_mul] at e1; linarith
      · linarith
    · linarith [g1.1, g1.2]
    · rw [sg₃₃ S] at g
      have g := (pt_inj S g).2
      rcases g4 with g' | g' | g'
      · linarith
      · linarith
      · rw [(sg₁₃ S).1] at g'
        linarith [(pt_inj S g').1]
  · linarith [g3' hX, g4' hX]

/-- **A nearest follower at `-3`**, with the next one at `-2` or higher and their leader at `-2/3` or higher: not sound. -/
theorem blind_low (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h1 : (x f₁).2 = -3) (h2 : -2 ≤ (x f₂).2) (h : -(2 / 3) ≤ (x l).2)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows hue₃ x j v W) : ¬ Sound 8 (palette hue₃) W := by
  obtain ⟨u1, u2, u3, u4⟩ := side_hues S
  have i1 : In (Equiv.refl (Fin 8)) b f₁ := S.mem.2 (.inl rfl)
  have i2 : In (Equiv.refl (Fin 8)) b f₂ := S.mem.2 (.inr (.inl rfl))
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  have m1 := shown five8 hc hV i1.1 (nj _ i1)
  have m2 := shown five8 hc hV i2.1 (nj _ i2)
  rintro ⟨-, Y, hX | hX⟩
  · have h3 := abs_le.1 (lead_third hl hV hX)
    rcases hX.2.1 _ m1 (foll_of five8 hc i1.1) with (h4 | h4) | ⟨-, -, -, ⟨h4, -⟩, -⟩
    · have h4 : (x f₁).2 - v = Y := h4; rw [h1] at h4; linarith [h3.1, h3.2]
    · have h4 : (x f₁).2 - v = row Y (rk (palette hue₃) (hue₃ f₁)) := h4
      rw [u2, rank0, r1, h1] at h4; linarith [h3.1, h3.2]
    · have h4 : row Y (rk (palette hue₃) (hue₃ f₁)) < (x f₁).2 - v := h4
      rw [u2, rank0, r1, h1] at h4; linarith [h3.1, h3.2]
  · have h3 := (hX.1 _ m1 (foll_of five8 hc i1.1)).1
    have h4 := (hX.1 _ m2 (foll_of five8 hc i2.1)).1
    have h3 : |(x f₁).2 - v - row Y (rk (palette hue₃) (hue₃ f₁))| ≤ 1 / 4 := h3
    have h4 : |(x f₂).2 - v - row Y (rk (palette hue₃) (hue₃ f₂))| ≤ 1 / 4 := h4
    rw [u2, rank0, r1, h1, abs_le] at h3
    rw [u3, rank0, r1, abs_le] at h4
    linarith [h3.1, h3.2, h4.1, h4.2]

/-! ## 3. The states of the run -/

variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-- **The places of the first last step** under the level `X`, and the targets before it: follower `3` is `1` above its row, on the row of the colour of the leaders. -/
abbrev late₃ (X : ℝ) : Fin 8 → ℝ × ℝ := st (-(7 / 2), X) (7 / 2, X) (X - 3 / 2) (X - 3 / 2) (X - 5 / 2) (X - 7 / 2) (X - 3 / 2) (X - 3 / 2)
@[inherit_doc late₃] abbrev late₃' (X : ℝ) : Fin 8 → ℝ × ℝ := st (-(7 / 2), X) (7 / 2, X) (-(7 / 2)) (-(7 / 2)) (X - 5 / 2) (X - 7 / 2) (-(7 / 2)) (-(7 / 2))

/-- **The states up to the last step**: (one) the right leader inside at the distance `c₁`, before the first call; (two) follower `6` has the target `-7/2`, and both leaders are strictly inside; (three) the left leader
is at home with its target, and all followers but `4` have their last targets. -/
inductive Now₃ : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop
  | one {L L' R' : ℝ × ℝ} {y h₁ h₂ h₃ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ} (hL : InL L) (hy : y = 1 / 2 ∨ y = -s₁) :
      Now₃ (st L (pt (7 / 2) c₁ y) h₁ h₂ h₃ 0 h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' h₆')
  | two {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' : ℝ} (hL : InL L) (hR : InR R) (hb : R.1 ≠ 7 / 2) (hr : -(2 / 3) ≤ R.2) (h5 : -2 ≤ h₅) (h6 : -2 ≤ h₆) :
      Now₃ (st L R h₁ h₂ h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' (-(7 / 2)))
  | three {R R' : ℝ × ℝ} {X h₁ h₂ h₃ h₄ h₅ h₆ h₄' : ℝ} (hR : InR R) (hr : -(2 / 3) ≤ R.2) (h5 : -2 ≤ h₅) (h6 : -2 ≤ h₆) (hb : R.1 = 7 / 2 → h₄' = h₄ ∧ (R'.1 = 7 / 2 → R' = R)) :
      Now₃ (st (-(7 / 2), X) R h₁ h₂ h₃ h₄ h₅ h₆, st (-(7 / 2), X) R' (-(7 / 2)) (-(7 / 2)) (X - 5 / 2) h₄' (-(7 / 2)) (-(7 / 2)))

theorem ends_home (hR : InR R) : Ends (-(7 / 2), X) R := ⟨⟨by show (-4 : ℝ) ≤ -(7 / 2); norm_num, by show (-(7 / 2) : ℝ) < -(7 / 2) + 1 / 3; norm_num⟩, hR.1, by linarith [hR.2]⟩

/-- Every state is a frame, no leader is outside, and either both are strictly inside or the left one is at home, with its target. -/
theorem now_kind {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : Now₃ q) : Cells q.1 (Equiv.refl _) ∧ ((-(7 / 2) < (q.1 0).1 ∧ (q.1 7).1 < 7 / 2) ∨
    (((q.1 0).1 = -(7 / 2) ∧ (q.1 7).1 ≤ 7 / 2) ∧ q.2 0 = q.1 0 ∧ ((q.1 7).1 = 7 / 2 → (q.2 4 = q.1 4 ∧ ((q.2 7).1 = 7 / 2 → q.2 7 = q.1 7))) ∧
      ((q.2 1).2 = -(7 / 2) ∧ (q.2 2).2 = -(7 / 2) ∧ (q.2 3).2 = (q.1 0).2 - 5 / 2 ∧ (q.2 5).2 = -(7 / 2) ∧ (q.2 6).2 = -(7 / 2)))) := by
  obtain ⟨-, c0, c1⟩ := nums
  rcases h with ⟨hL, hy⟩ | ⟨hL, hR, hb, -, -, -⟩ | ⟨hR, -, -, -, hb⟩
  · refine ⟨cells_st (ends_of hL (inR_pt (by linarith) c1)), .inl ⟨hL.1, ?_⟩⟩
    show (pt (7 / 2) c₁ _).1 < 7 / 2
    rw [pt_R]; show 7 / 2 - c₁ < 7 / 2; linarith
  · exact ⟨cells_st (ends_of hL hR), .inl ⟨hL.1, lt_of_le_of_ne hR.2 hb⟩⟩
  · refine ⟨cells_st (ends_home hR), .inr ⟨⟨rfl, hR.2⟩, rfl, fun h => ⟨?_, (hb h).2⟩, rfl, rfl, rfl, rfl, rfl⟩⟩
    exact congrArg (Prod.mk _) (hb h).1

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twice δ x₀ h₀} {t : ℕ}

/-- A clean state is sound at every mixture of places and targets. -/
theorem not_clean₃ {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 3), Shows hue₃ z 0 0 S → ¬ Sound 8 (palette hue₃) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) hue₃ := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨hue₃ j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

/-- With follower `6` on its way to `-7/2` the state is not clean. -/
theorem low_clean (hE : Ends L R) (hr : -(2 / 3) ≤ R.2) (h5 : -2 ≤ h₅) (h6 : -2 ≤ h₆)
    (ex : plc r 1 0 t = st L R h₁ h₂ h₃ h₄ h₅ h₆) (ey : tgt r 1 0 t = st L' R' h₁' h₂' h₃' h₄' h₅' (-(7 / 2))) : ¬ Clean 1 0 (r.posAt t) (aimAt r t) hue₃ := by
  have hc : Cells (st L R h₁ h₂ h₃ h₄ h₅ (-3)) (Equiv.refl _) := cells_st hE
  have p : 0 < h₆ + 7 / 2 := by linarith
  refine not_clean₃ (z := st L R h₁ h₂ h₃ h₄ h₅ (-3)) ex ey (fun i => if i = 6 then (h₆ + 3) / (h₆ + 7 / 2) else 0) (fun i => ?_) (fun i => ?_)
    (fun S hV => blind_low sideR hc (sideR.leads hc) rfl h5 hr (.inl rfl) hV)
  · split_ifs
    · exact ⟨div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  by_cases hi : i = 6
  · subst hi
    rw [ite_eq_left rfl]
    show partWay (5 / 2, h₆) (5 / 2, -(7 / 2)) _ = (5 / 2, -3)
    rw [way_f]
    refine Prod.ext rfl ?_
    show h₆ + (h₆ + 3) / (h₆ + 7 / 2) * (-(7 / 2) - h₆) = -3
    have := div_mul_cancel₀ (h₆ + 3) p.ne'
    linear_combination -this
  · rw [ite_eq_right hi, part_zero, ← (upd (L := L) (R := R) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h₆ := h₆) (0, 0) (-3)).2.2.2.2, Function.update_of_ne hi]

theorem now_open₃ (h : Now₃ (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨hc, hs⟩ := now_kind h
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := hc
  simp only at hs
  have l0 := sideL.leads hc
  have l7 := sideR.leads hc
  have o0 : -(7 / 2) ≤ (plc r 1 0 t 0).1 := hs.elim (fun h => h.1.le) fun h => h.1.1.ge
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with ⟨hL, hy⟩ | ⟨hL, hR, hb, hr, h5, h6⟩ | ⟨hR, hr, h5, h6, hb⟩
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      rw [show plc r 1 0 t = _ from ex] at hc l7
      exact not_clean₃ ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _)
        (fun S hV => blind_far sideR hc l7 rfl (hy.imp_right .inl) rfl (.inl rfl) hV) hC
    · exact low_clean (ends_of hL hR) hr h5 h6 (congrArg Prod.fst e) (congrArg Prod.snd e) hC
    · exact low_clean (ends_home hR) hr h5 h6 (congrArg Prod.fst e) (congrArg Prod.snd e) hC
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    rw [offs_l] at h
    linarith
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    have a0 := (hA.2.1 _ _ l0).1.1
    have a7 := (hA.2.1 _ _ l7).1.1
    rw [offs_l] at a0
    rw [offs_r] at a7
    obtain ⟨b, l, hl, hne⟩ := hA.2.2
    rcases hs with ⟨h1, -⟩ | ⟨⟨h1, h2⟩, -⟩
    · linarith
    · rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (le_antisymm h2 (by linarith))
      · exact hne h1

/-- **There is no last step in these states.** -/
theorem no_last₃ (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (hc' : Cells (tgt r 1 0 (t + 1)) (Equiv.refl _)) (h : Now₃ (plc r 1 0 t, tgt r 1 0 t))
    (h' : Now₃ (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  obtain ⟨hc, k⟩ := now_kind h
  obtain ⟨-, k'⟩ := now_kind h'
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := hc
  simp only at k k'
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have h0 : (plc r 1 0 t 0).1 = -(7 / 2) := hall _ _ (sideL.leads hc)
    have h7 : (plc r 1 0 t 7).1 = 7 / 2 := hall _ _ (sideR.leads hc)
    rw [a1] at k'
    obtain ⟨-, -, e4, e1, e2, e3, e5, e6⟩ := k.resolve_left fun h => by linarith [h.1]
    obtain ⟨-, -, e4', e1', e2', e3', e5', e6'⟩ := k'.resolve_left fun h => by linarith [h.1]
    have hgf := fol8.1 ((fol_iff five8 hc).2 hg)
    have hcol : (tgt r 1 0 (t + 1) g).1 = (plc r 1 0 t g).1 := by
      rw [at_col five8 hc' ((fol_iff five8 hc).2 hg), at_col five8 hc ((fol_iff five8 hc).2 hg)]
    refine hne (Prod.ext hcol ?_)
    rw [← a2]
    fin_cases g
    · exact absurd rfl hgf.1
    · exact e1'.trans e1.symm
    · exact e2'.trans e2.symm
    · exact e3'.trans e3.symm
    · exact congrArg Prod.snd ((e4' h7).1.trans (e4 h7).1.symm)
    · exact e5'.trans e5.symm
    · exact e6'.trans e6.symm
    · exact absurd rfl hgf.2
  · obtain ⟨a1, -⟩ := hr p hl
    rw [a1] at k'
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, -, e4, -⟩ := k'.resolve_left fun h => by linarith [h.2]
      exact hne ((e4 hb).2 ht)
    · obtain ⟨-, e, -⟩ := k'.resolve_left fun h => by linarith [h.1]
      exact hne e

end run

/-! ## 4. The looks of the run -/

/-- **One half of a service** under `X` for the colours `κ`: its leader is on the ray of `u`. -/
def Served₃ (κ : Fin 8 → Fin 3) (X : ℝ) (x : Fin 8 → ℝ × ℝ) (b : ℝ) (l f₁ f₂ f₃ : Fin 8) : Prop :=
  ∃ u s, 0 ≤ s ∧ s ≤ 1 ∧ (u = f₁ ∨ u = f₂ ∨ u = f₃) ∧ x l = onWay b X (sig 8 3 b X (colOf (Equiv.refl _) u) (rk (palette hue₃) (κ u))) s ∧
    (u ≠ f₁ → (x f₁).2 = row X (rk (palette hue₃) (κ f₁))) ∧ (u = f₃ → (x f₂).2 = row X (rk (palette hue₃) (κ f₂))) ∧
    ((x f₁).2 = X ∨ (x f₁).2 = row X (rk (palette hue₃) (κ f₁))) ∧ ((x f₂).2 = X ∨ (x f₂).2 = row X (rk (palette hue₃) (κ f₂))) ∧
    ((x f₃).2 = X ∨ (x f₃).2 = row X (rk (palette hue₃) (κ f₃)))

theorem Served₃.lead {κ : Fin 8 → Fin 3} (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (H : Served₃ κ X x b l f₁ f₂ f₃) : ∃ l u s, Leads x b l ∧ In (Equiv.refl _) b u ∧ 0 ≤ s ∧ s ≤ 1 ∧
    x l = onWay b X (sig 8 (palette hue₃).card b X (colOf (Equiv.refl _) u) (rk (palette hue₃) (κ u))) s ∧
    (∀ f, In (Equiv.refl _) b f → |colOf (Equiv.refl _) f - b| < |colOf (Equiv.refl _) u - b| → (x f).2 = row X (rk (palette hue₃) (κ f))) ∧
    ∀ f, In (Equiv.refl _) b f → (x f).2 = X ∨ (x f).2 = row X (rk (palette hue₃) (κ f)) := by
  obtain ⟨u, s, s0, s1, hu, h, n1, n2, g1, g2, g3⟩ := H
  obtain ⟨d1, d2, d3⟩ := dists S
  obtain ⟨⟨e1, e2, e3⟩, -⟩ := S.ne
  refine ⟨l, u, s, S.leads hc, S.mem.2 hu, s0, s1, by rw [card₃]; exact h, fun f hf hlt => ?_, fun f hf => ?_⟩
  · rcases S.mem.1 hf with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> simp only [d1, d2, d3] at hlt <;>
      first
        | exact n1 e1.symm
        | exact n1 e2.symm
        | exact n2 rfl
        | exact absurd hlt (by norm_num)
  · rcases S.mem.1 hf with rfl | rfl | rfl
    exacts [g1, g2, g3]

theorem post_mk₃ {κ : Fin 8 → Fin 3} (hc : Cells x (Equiv.refl _)) (two : ∃ f g : Fin 8, (f ≠ 0 ∧ f ≠ 7) ∧ (g ≠ 0 ∧ g ≠ 7) ∧ κ f ≠ κ g)
    (HL : Served₃ κ X x (-(7 / 2)) 0 1 2 3) (HR : Served₃ κ X x (7 / 2) 7 6 5 4) : Post (Equiv.refl _) hue₃ κ X x := by
  refine ⟨hc, fun j => mem₃ _, ?_, fun b hb => ?_⟩
  · obtain ⟨f, g, hf, hg, h⟩ := two
    exact ⟨f, g, fol8.2 hf, fol8.2 hg, h⟩
  · rcases (base8 b).1 hb with rfl | rfl
    exacts [HR.lead sideR hc, HL.lead sideL hc]

theorem way_at {C D s : ℝ} : onWay b X (pt b C (X - D)) s = pt b (s * C) (X - s * D) := by
  unfold onWay pt; exact Prod.ext (by simp only; ring) (by simp only; ring)

section served

variable {κ : Fin 8 → Fin 3} (S : Side b l f₁ f₂ f₃)
include S

/-- The leader waits on the ray of its nearest follower. -/
theorem fit_ray (k1 : κ f₁ = 0) (h : x l = pt b c₁ (X - c₁ / c₂ * s₂)) (h1 : (x f₁).2 = X) (h2 : (x f₂).2 = X) (h3 : (x f₃).2 = X) : Served₃ κ X x b l f₁ f₂ f₃ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3, -⟩, -⟩ := more₃
  have p : 0 < c₂ := by linarith
  refine ⟨f₁, c₁ / c₂, by positivity, (div_le_one p).2 m1.le, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inl h2, .inl h3⟩
  rw [k1, rank0, (sg₁₃ S).1, way_at, h, div_mul_cancel₀ _ p.ne']

/-- The leader shows rank `3` to its nearest follower. -/
theorem fit_1 (k1 : κ f₁ = 2) (h : x l = pt b c₁ (X - s₁)) (h1 : (x f₁).2 = X) (h2 : (x f₂).2 = X) (h3 : (x f₃).2 = X) : Served₃ κ X x b l f₁ f₂ f₃ := by
  refine ⟨f₁, 1, zero_le_one, le_rfl, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inl h2, .inl h3⟩
  rw [k1, rank2, (sg₁₃ S).2, way_at, h, one_mul, one_mul]

/-- The leader shows rank `3` to the second follower. -/
theorem fit_2 (k1 : κ f₁ = 0) (k2 : κ f₂ = 2) (h : x l = pt b q₀ (X - q₀)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X) (h3 : (x f₃).2 = X) : Served₃ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette hue₃) (κ f₁)) := by rw [k1, rank0, r1, h1]
  refine ⟨f₂, 1, zero_le_one, le_rfl, .inr (.inl rfl), ?_, fun _ => e1, fun h => absurd h S.ne.1.2.2, .inr e1, .inl h2, .inl h3⟩
  rw [k2, rank2, (sg₂₃ S).2, way_at, h, one_mul]

/-- The leader is on the ray of the third follower. -/
theorem fit_far {s : ℝ} (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (k3 : κ f₃ = 2) (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : x l = pt b (s * s₁) (X - s * c₁)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2)
    (h3 : (x f₃).2 = X ∨ (x f₃).2 = X - 7 / 2) : Served₃ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette hue₃) (κ f₁)) := by rw [k1, rank0, r1, h1]
  have e2 : (x f₂).2 = row X (rk (palette hue₃) (κ f₂)) := by rw [k2, rank0, r1, h2]
  refine ⟨f₃, s, s0, s1, .inr (.inr rfl), ?_, fun _ => e1, fun _ => e2, .inr e1, .inr e2, h3.imp_right fun h3 => ?_⟩
  · rw [k3, rank2, sg₃₃ S, way_at, h]
  · rw [k3, rank2, row_3, h3]

omit S in
/-- The leader is at home. -/
theorem fit_home (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (h : x l = (b, X)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2)
    (h3 : (x f₃).2 = X ∨ (x f₃).2 = row X (rk (palette hue₃) (κ f₃))) : Served₃ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette hue₃) (κ f₁)) := by rw [k1, rank0, r1, h1]
  have e2 : (x f₂).2 = row X (rk (palette hue₃) (κ f₂)) := by rw [k2, rank0, r1, h2]
  refine ⟨f₁, 0, le_rfl, zero_le_one, .inl rfl, ?_, fun _ => e1, fun _ => e2, .inr e1, .inr e2, h3⟩
  rw [h]; unfold onWay; exact Prod.ext (by simp) (by simp)

/-- The leader waits on the ray of the third follower, at the height of the call of the second. -/
theorem fit_wait (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (k3 : κ f₃ = 2) (h : x l = pt b o₁ (X - q₀)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2)
    (h3 : (x f₃).2 = X) : Served₃ κ X x b l f₁ f₂ f₃ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  exact fit_far (s := q₀ / c₁) S k1 k2 k3 (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 m7.le) (by rw [h, div_mul_cancel₀ _ (by linarith : c₁ ≠ 0)]; rfl) h1 h2 (.inl h3)

/-- The leader is at the signal point of the third follower. -/
theorem fit_3 (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (k3 : κ f₃ = 2) (h : x l = pt b s₁ (X - c₁)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2)
    (h3 : (x f₃).2 = X ∨ (x f₃).2 = X - 7 / 2) : Served₃ κ X x b l f₁ f₂ f₃ :=
  fit_far (s := 1) S k1 k2 k3 zero_le_one le_rfl (by rw [h, one_mul, one_mul]) h1 h2 h3

end served

/-- The destination of the look of `i` at the places `x` is `d`. -/
def Dest₃ (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) hue₃ i Q → GridStep 1 8 (palette hue₃) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- **A follower to whom rank `3` is shown obeys**, whatever its own colour is: `i` takes the colour `κ i` for its own. -/
theorem look_call₃ (S : Side b l f₁ f₂ f₃) {κ : Fin 8 → Fin 3} (T : Post (Equiv.refl _) hue₃ κ X x) {i : Fin 8} (hκ : ∀ j, j ≠ i → κ j = hue₃ j)
    (hi : In (Equiv.refl _) b i) (hs : x l = sig 8 3 b X (colOf (Equiv.refl _) i) 3) (h0 : (x i).2 = X) : Dest₃ x i ((x i).1, X - 7 / 2) := fun Q s hQ hG => by
  have hc := T.cells
  have H : SevenPoor.Called (Equiv.refl _) hue₃ x b i X 3 := by
    refine ⟨S.base, hi, by norm_num, by rw [card₃], ⟨l, S.leads hc, by rw [card₃]; exact hs⟩, fun g hg hb => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, h5⟩ := T.lead b S.base
    have := h5 g hb
    rw [hκ g hg] at this
    exact this
  rw [called_step five8 odd8 hc H (by rw [row_3, h0]; linarith) h0.le hQ (T.gate five8 odd8 hκ hQ) hG, row_3]
  exact Prod.ext rfl (by simp only; ring)

/-- A follower off its row in the half of `b`. -/
theorem off_in₃ (T : Post (Equiv.refl _) hue₃ hue₃ X x) (S : Side b l f₁ f₂ f₃) {g : Fin 8} (hg : Service.OffRow hue₃ x X g) (ho : Own b (x g).1) : g = f₁ ∨ g = f₂ ∨ g = f₃ :=
  S.mem.1 (in_of S T.cells (S.leads T.cells) (T.near five8 odd8 (S.leads T.cells)).1 hg.1 ho)

theorem sig_of₃ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) : signalFor hue₃ x b X f₃ = pt b s₁ (X - c₁) := by
  unfold signalFor
  rw [at_col five8 hc (S.mem.2 (.inr (.inr rfl))).1, card₃, (side_hues S).2.2.2, rank2, sg₃₃ S]

theorem rows₃ (S : Side b l f₁ f₂ f₃) : rowOf hue₃ X f₁ = X - 3 / 2 ∧ rowOf hue₃ X f₂ = X - 3 / 2 ∧ rowOf hue₃ X f₃ = X - 7 / 2 := by
  obtain ⟨-, u2, u3, u4⟩ := side_hues S
  refine ⟨?_, ?_, ?_⟩
  · show row X (rk (palette hue₃) (hue₃ f₁)) = _; rw [u2, rank0, r1]
  · show row X (rk (palette hue₃) (hue₃ f₂)) = _; rw [u3, rank0, r1]
  · show row X (rk (palette hue₃) (hue₃ f₃)) = _; rw [u4, rank2, row_3]

/-- **The leader on the ray of the third follower goes to its signal point**, if the two others of its half are on their rows. -/
theorem look_ray (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) hue₃ hue₃ X x) {s : ℝ} (s0 : 0 < s) (h : x l = pt b (s * s₁) (X - s * c₁)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2)
    (h3 : (x f₃).2 = X) : Dest₃ x l (pt b s₁ (X - c₁)) := fun Q s' hQ hG => by
  obtain ⟨⟨p0, -⟩, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 hues_three each_twice
  obtain ⟨a1, a2, a3⟩ := rows₃ (X := X) S
  have i3 := S.mem.2 (.inr (.inr rfl) : f₃ = f₁ ∨ f₃ = f₂ ∨ f₃ = f₃)
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith [mul_pos s0 p0]
  have o3 : Service.OffRow hue₃ x X f₃ := ⟨(at_f hc i3).1, by rw [a3, h3]; linarith⟩
  refine ((serve_go tm (T.serve five8 odd8 tm) ⟨f₃, o3⟩ hl (fun e => ?_) (T.unit five8 odd8 hl neg hQ hG)).2 f₃ s o3 (at_f hc i3).2 s0 ?_ fun g hg ho => ?_).trans (sig_of₃ S hc)
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rw [sig_of₃ S hc, way_at, h]
  · rcases off_in₃ T S hg ho with rfl | rfl | rfl
    · exact absurd (h1.trans a1.symm) hg.2
    · exact absurd (h2.trans a2.symm) hg.2
    · rfl

/-- **The leader goes home** when its half is on its rows and the other one is not. -/
theorem look_return (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) hue₃ hue₃ X x) (h : x l = pt b s₁ (X - c₁)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2)
    (h3 : (x f₃).2 = X - 7 / 2) (todo : ∃ f, Service.OffRow hue₃ x X f) : Dest₃ x l (b, X) := fun Q s' hQ hG => by
  obtain ⟨⟨p0, -⟩, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 hues_three each_twice
  obtain ⟨a1, a2, a3⟩ := rows₃ (X := X) S
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  refine (serve_go tm (T.serve five8 odd8 tm) todo hl (fun e => ?_) (T.unit five8 odd8 hl neg hQ hG)).1 fun g hg ho => ?_
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rcases off_in₃ T S hg ho with rfl | rfl | rfl
    · exact hg.2 (h1.trans a1.symm)
    · exact hg.2 (h2.trans a2.symm)
    · exact hg.2 (h3.trans a3.symm)

/-- **The leader at home goes out to the signal point of the third follower**, if only this one of its half is off its row. -/
theorem look_leave (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) hue₃ hue₃ X x) (h : x l = (b, X)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2)
    (h3 : (x f₃).2 = X) : Dest₃ x l (pt b s₁ (X - c₁)) := fun Q s hQ hG => by
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 hues_three each_twice
  obtain ⟨a1, a2, a3⟩ := rows₃ (X := X) S
  have i1 := S.mem.2 (.inl rfl : f₁ = f₁ ∨ f₁ = f₂ ∨ f₁ = f₃)
  have i3 := S.mem.2 (.inr (.inr rfl) : f₃ = f₁ ∨ f₃ = f₂ ∨ f₃ = f₃)
  have o3 : Service.OffRow hue₃ x X f₃ := ⟨(at_f hc i3).1, by rw [a3, h3]; linarith⟩
  have only : ∀ g, Service.OffRow hue₃ x X g → Own b (x g).1 → g = f₃ := fun g hg ho => by
    rcases off_in₃ T S hg ho with rfl | rfl | rfl
    · exact absurd (h1.trans a1.symm) hg.2
    · exact absurd (h2.trans a2.symm) hg.2
    · rfl
  have e1 : (x l).1 = b := by rw [h]
  have e2 : (x l).2 = X := by rw [h]
  have hv := view_pts hQ
  have nin : ¬ Inner 8 (x l).1 := fun hu => hu b hl.1 hl.2
  have inn : ∀ {f}, In (Equiv.refl _) b f → Inner 8 (x f).1 := fun hf => (fol_iff five8 hc).1 hf.1
  -- the view is sound, so the rule is the one of the third revision
  have hT := Service.team_shift tm (x l).2
  have hs : Three.LeaderStep 1 8 (palette hue₃) Q b (x l).1 s := by
    rcases hG with ⟨⟨H, h'⟩, -⟩ | ⟨-, ⟨⟨H, h'⟩, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · have h' := ((homeAt_iff hv).1 h').1
      have := (h' f₁ (inn i1)).trans (h' f₃ (inn i3)).symm
      rw [h1, h3] at this; linarith
    · have := (((waitAt_iff hv).1 h').1 _ _ hl).1
      rw [e1, offs_base S.sign.1] at this; norm_num at this
    · exact absurd h' nin
    · obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
      rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
      · exact ht
      · exact absurd ⟨hue₃ l, mem_palette hue₃ l, T.lead_sound five8 odd8 hl hQ _⟩ hno
  have back : ∀ {z : ℝ × ℝ}, s = (z.1, z.2 - (x l).2) → ((s.1, s.2 + (x l).2) : ℝ × ℝ) = z := by
    rintro z rfl; exact Prod.ext rfl (by simp)
  have out : ∀ g, x l ≠ signalFor hue₃ x b X g ∨ ¬ (Foll 8 (x g).1 ∧ Own b (x g).1) := fun g => by
    by_contra hh
    push Not at hh
    obtain ⟨e, hf, ho⟩ := hh
    have := (sig_point (Ξ := X) five8 odd8 hl.1 (tm.onCol hf) ho hf (rk_pos (mem_palette hue₃ g)) (rk_le _ _)).2.1
    have e := congrArg Prod.snd e
    rw [e2] at e
    exact absurd e this.ne'
  rcases Service.leader_go hT (serve_shift (x l).2 (T.serve five8 odd8 tm)) hQ (sub_self _) ⟨f₃, (Service.offRow_shift _ f₃).2 o3⟩ hl hs with ⟨-, g, hg⟩ | hs
  · have hg := (Service.obeys_shift _).1 hg
    exact ((out g).resolve_right fun h => h ⟨hg.1, hg.2.1⟩).elim hg.2.2.2.2
  · rcases hs with ⟨-, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨hno, -⟩⟩ | ⟨h', -⟩
    · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      obtain rfl := only g ((Service.offRow_shift _ g).1 ⟨hqt.1, hqt.2.2⟩) hqt.2.1
      exact (back (Service.signal_shift _ g)).trans (sig_of₃ S hc)
    · have ne : f₃ ≠ l := fun e => tm.not_foll hl (e ▸ o3.1)
      exact absurd ⟨_, hQ.mem ne, o3.1, (at_f hc i3).2, ((Service.offRow_shift _ f₃).2 o3).2⟩ hno
    · exact absurd ⟨e1, by rw [e2, sub_self]⟩ h'

/-- **A leader strictly inside whose view is not sound breaks**: straight down if all followers are at `0`, level outwards if one is more than `3/4` lower. -/
theorem look_break₃ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (near : ∀ b j, Leads x b j → Near (x j).1 b) (u0 : 0 < u) (h : x l = pt b u y)
    (blind : ∀ (v : ℝ) (W : GridView 3), Shows hue₃ x l v W → ¬ Sound 8 (palette hue₃) W) :
    ((∀ j, Fol (Equiv.refl _) j → (x j).2 = 0) → -1 < y ∧ y ≤ 3 / 4 → Dest₃ x l (pt b u (-8))) ∧
      ((∃ j, Fol (Equiv.refl _) j ∧ (x j).2 + 3 / 4 < y) → Dest₃ x l (pt b (-(1 / 2)) y)) := by
  have hl := S.leads hc
  have on : offs b (x l).1 = -u := by rw [h, offs_pt S]
  have yy : (x l).2 = y := by rw [h]; rfl
  have nl := no_fol0 S.ne.2
  have κ2 : (((palette hue₃).card : ℕ) : ℝ) = 3 := by rw [card₃]; norm_num
  have key : ∀ Q s, Sight (lower (x l).2 x) hue₃ l Q → GridStep 1 8 (palette hue₃) Q (x l).1 s →
      ∃ w, (∃ j, Fol (Equiv.refl _) j ∧ w = (x j).2 - y) ∧ (∀ j, Fol (Equiv.refl _) j → w ≤ (x j).2 - y) ∧ BreakAt 1 8 (palette hue₃).card Q b (x l).1 w s := fun Q s hQ hs => by
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · have := (((homeAt_iff hv).1 h).2.1 _ _ hl).1.1
      rw [on] at this; linarith
    · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
      rw [on] at this; linarith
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
      refine ⟨j, fun hb => hqf _ hb (near _ j ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩)), by rw [← hqw, yy]⟩
    · have := hw _ (hQ.mem (j := j) fun e => nl (e ▸ hj)) (foll_of five8 hc hj)
      have this : w ≤ (x j).2 - (x l).2 := this
      rwa [yy] at this
  constructor
  · rintro flat ⟨hy0, hy⟩ Q s hQ hs
    obtain ⟨w, ⟨j, hj, e⟩, -, hB⟩ := key Q s hQ hs
    rw [flat j hj, zero_sub] at e
    unfold BreakAt at hB
    rw [on, κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨-, h2⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · rw [e] at h2; linarith
    · exfalso; rw [e] at h2; linarith
    · rw [yy, h]
      refine Prod.ext rfl ?_
      show w - 2 * 3 - 2 + y = -8
      rw [e]; ring
  · rintro ⟨j, hj, e0⟩ Q s hQ hs
    obtain ⟨w, -, hw, hB⟩ := key Q s hQ hs
    have hw := hw j hj
    unfold BreakAt at hB
    rw [on, κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
    · linarith
    · linarith
    · unfold outward
      rw [ite_eq_right S.sign.1, yy]
      exact Prod.ext (by show b + Real.sign b / 2 = b - Real.sign b * -(1 / 2); ring) (zero_add _)
    · exact absurd ⟨by linarith, by linarith⟩ h2

theorem dest_ex₃ (hc : Cells x (Equiv.refl _)) (i : Fin 8) : ∃ d : ℝ × ℝ, Dest₃ x i d := by
  have hQ : Sight (lower (x i).2 x) hue₃ i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, hue₃ j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-! ## 5. The look of the first last step -/

/-- The colours, with the colour of the leaders on follower `3`: this is what it takes for its own colour. -/
def hueₐ : Fin 8 → Fin 3 := Function.update hue₃ 3 1

theorem hueₐ_ne {j : Fin 8} (h : j ≠ 3) : hueₐ j = hue₃ j := Function.update_of_ne h _ _

theorem hueₐ_at : (hueₐ 0 = 1 ∧ hueₐ 3 = 1) ∧ hueₐ 4 = 2 := by decide

theorem late_cells₃ (X : ℝ) : Cells (late₃ X) (Equiv.refl _) := cells_st (ends_home (by unfold InR; constructor <;> norm_num))

theorem late_post₃ (X : ℝ) : Post (Equiv.refl _) hue₃ hueₐ X (late₃ X) :=
  post_mk₃ (late_cells₃ X) ⟨1, 3, by decide, by decide, by decide⟩
    (fit_home (by decide) (by decide) rfl rfl rfl (.inr (by rw [hueₐ_at.1.2, rank1, r2]; rfl)))
    (fit_home (by decide) (by decide) rfl rfl rfl (.inr (by rw [hueₐ_at.2, rank2, row_3]; rfl)))

theorem late_lead {β : ℝ} {p : Fin 8} (hp : Leads (late₃ X) β p) : late₃ X p = (β, X) ∧ hue₃ p = 1 := by
  rcases lead_or (late_cells₃ X) hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, by decide⟩

theorem late_team₃ (X : ℝ) : Team (late₃ X) hue₃ (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, hues_three, each_twice⟩
  rcases late_cells₃ X j with ⟨hb, hw⟩ | h
  · refine .inl ⟨hb, ?_⟩
    have h := (late_lead (X := X) (show Leads (late₃ X) _ j from ⟨hb, hw⟩)).1
    rw [h]; unfold Near; rw [sub_self, abs_zero]; norm_num
  · exact .inr h

theorem late_foll₃ {j : Fin 8} : Foll 8 (late₃ X j).1 → j ≠ 0 ∧ j ≠ 7 := fun hf =>
  fol8.1 fun hb => (late_team₃ X).not_foll ((Settle.lead_iff five8 (late_cells₃ X)).2 ⟨hb, rfl⟩) hf

theorem late_inner₃ {j : Fin 8} : Inner 8 (late₃ X j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 (late_cells₃ X)).symm.trans fol8

/-- With the colour that `3` takes for its own, all followers are on their rows. -/
theorem late_rows₃ (j : Fin 8) (hj : j ≠ 0 ∧ j ≠ 7) : (late₃ X j).2 = row X (rk (palette hue₃) (hueₐ j)) := by
  have a0 : row X (rk (palette hue₃) 0) = X - 3 / 2 := by rw [rank0, r1]
  have a1 : row X (rk (palette hue₃) 1) = X - 5 / 2 := by rw [rank1, r2]
  have a2 : row X (rk (palette hue₃) 2) = X - 7 / 2 := by rw [rank2, row_3]
  fin_cases j
  · exact absurd rfl hj.1
  · exact a0.symm
  · exact a0.symm
  · exact a1.symm
  · exact a2.symm
  · exact a0.symm
  · exact a0.symm
  · exact absurd rfl hj.2

theorem only_three : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → hueₐ j = 1 → j = 3 := by decide

/-- **What follower `3` reads at the first last step**: the colour of the leaders, not its own, and the level `X`. -/
theorem late_views₃ (X : ℝ) : Views hue₃ (late₃ X) 3 1 X := by
  have g : ∀ f, f ≠ 3 → Foll 8 (late₃ X f).1 → gap hue₃ (late₃ X) X f = 0 := fun f h3 hf => by
    unfold gap rowOf; rw [late_rows₃ f (late_foll₃ hf), hueₐ_ne h3, sub_self]
  have o : (late₃ X 3).2 - row X (rk (palette hue₃) 1) = 0 := by rw [late_rows₃ 3 (by decide), hueₐ_at.1.2, sub_self]
  refine ⟨mem₃ 1, fun f h3 hf => ?_, ?_⟩
  · rw [g f h3 hf, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
  · rw [o, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩

/-- If all followers are on their rows, that height is read, and it is legitimate.  This is `SevenLastManyRoot.read_of` for three colours. -/
theorem read_of₃ {W : GridView 3} {Ξ : ℝ} (hr : ∀ q ∈ W, Foll 8 q.1.1 → off (palette hue₃) Ξ q = 0) (hne : ∃ q ∈ W, Foll 8 q.1.1) :
    Reading 8 (palette hue₃) W Ξ ∧ Legit 8 (palette hue₃) W Ξ := by
  have nc : ∀ q ∈ W, Foll 8 q.1.1 → ∀ b, ¬ Calls 8 (palette hue₃) W Ξ q b := fun q hq hf b hc => by
    rcases hc.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hr q hq hf] at h <;> exact lt_irrefl _ h
  have leg : Legit 8 (palette hue₃) W Ξ := fun q hq hf b hc => absurd hc (nc q hq hf b)
  obtain ⟨q0, hq0, hf0⟩ := hne
  refine ⟨⟨⟨⟨⟨q0, hq0, hf0, sub_eq_zero.1 (hr q0 hq0 hf0)⟩, fun q hq hf => ⟨by rw [hr q hq hf, abs_zero]; norm_num, fun h => absurd (hr q hq hf) h⟩,
    fun q hq q' _ hf _ b hc => absurd hc (nc q hq hf b)⟩, fun q hq q' _ hf _ h => absurd (hr q hq hf) h⟩, .inl leg, ?_⟩, leg⟩
  rintro Ξ' ⟨⟨⟨q, hq, hf, e⟩, -⟩, -⟩ -
  have e1 := hr q hq hf
  have e2 : off (palette hue₃) Ξ' q = 0 := sub_eq_zero.2 e
  unfold off row at e1 e2
  linarith

/-- **The last signal of follower `3`**: `1/4` below the row of the colour of the leaders, by the rules. -/
theorem late_step₃ (X : ℝ) {Q : GridView 3} (hQ : Sight (lower (late₃ X 3).2 (late₃ X)) hue₃ 3 Q) : GridStep 1 8 (palette hue₃) Q (late₃ X 3).1 ((late₃ X 3).1, -(1 / 4)) := by
  have hc := late_cells₃ X
  have tm := late_team₃ X
  have h3 : (late₃ X 3).2 = X - 5 / 2 := rfl
  have F3 : Fol (Equiv.refl (Fin 8)) 3 := fol8.2 (by decide)
  have hf3 : Foll 8 (late₃ X 3).1 := foll_of five8 hc F3
  have hv := view_pts hQ
  have o0 : ∀ {b j}, Leads (late₃ X) b j → offs b (late₃ X j).1 = 0 := fun hl => by rw [(late_lead hl).1, offs_base (ne_zero five8 odd8 hl.1)]
  have c1 : ¬ ∃ H, HomeAt 8 (pts Q (late₃ X 3).1) H := fun ⟨H, h⟩ => by
    obtain ⟨b, l, hl, hne⟩ := ((homeAt_iff hv).1 h).2.2
    exact hne (by rw [(late_lead hl).1])
  have c2 : ¬ ∃ h, WaitAt 8 (pts Q (late₃ X 3).1) h := fun ⟨H, h⟩ => by
    have := (((waitAt_iff hv).1 h).1 _ _ (sideR.leads hc)).1
    rw [o0 (sideR.leads hc)] at this; norm_num at this
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact tm.lead_near (show Leads (late₃ X) b' j from ⟨hb', hw⟩)
  obtain ⟨W, hW⟩ : ∃ W, W = insert (((late₃ X 3).1, (0 : ℝ)), (1 : Fin 3)) Q := ⟨_, rfl⟩
  have hI : ∀ q, q ∈ W ↔ ∃ j, q = (((late₃ X j).1, (late₃ X j).2 - (X - 5 / 2)), hueₐ j) := fun q => by
    rw [hW, Finset.mem_insert, hQ q]
    have own : (((late₃ X 3).1, (0 : ℝ)), (1 : Fin 3)) = (((late₃ X 3).1, (late₃ X 3).2 - (X - 5 / 2)), hueₐ 3) := Prod.ext (Prod.ext rfl (by rw [h3, sub_self])) hueₐ_at.1.2.symm
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨3, own⟩
      · exact ⟨j, by rw [hueₐ_ne hj]; rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 3
      · subst hj; exact .inl own.symm
      · exact .inr ⟨j, hj, by rw [hueₐ_ne hj]; rfl⟩
  have m : ∀ j, (((late₃ X j).1, (late₃ X j).2 - (X - 5 / 2)), hueₐ j) ∈ W := fun j => (hI _).2 ⟨j, rfl⟩
  have hr : ∀ q ∈ W, Foll 8 q.1.1 → off (palette hue₃) (5 / 2) q = 0 := fun q hq hf => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    have h := late_rows₃ (X := X) j (late_foll₃ (X := X) hf)
    unfold row at h
    unfold off row
    simp only
    rw [h]; ring
  have R := read_of₃ hr ⟨_, m 3, hf3⟩
  have leads : ∀ {b l}, Base 8 b → l ∈ W → Near l.1.1 b → l.1 = (b, 5 / 2) ∧ l.2 = 1 := by
    intro b l hb hl hn
    obtain ⟨j, rfl⟩ := (hI l).1 hl
    have hl : Leads (late₃ X) b j := ⟨hb, wide_of_near hn⟩
    have h2 := late_lead hl
    have j3 : j ≠ 3 := by rcases lead_or hc hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    exact ⟨by rw [h2.1]; exact Prod.ext rfl (by show X - (X - 5 / 2) = 5 / 2; ring), by show hueₐ j = 1; rw [hueₐ_ne j3]; exact h2.2⟩
  have need : Needs 8 (palette hue₃) W (5 / 2) (late₃ X 3).1 1 (-(7 / 2)) := by
    refine ⟨baseL, fun q hq hf hcol => ?_, _, m 0, rfl, hueₐ_at.1.1, ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain rfl := only_three (late_foll₃ hf) hcol
      exact le_rfl
    · rw [rank1, r2]; show X - (X - 5 / 2) ≠ (5 / 2 - 5 / 2 : ℝ); intro h; linarith
  have own : Own (-(7 / 2)) (late₃ X 3).1 := by show (0 : ℝ) ≤ -(1 / 2) * (-(7 / 2)); norm_num
  have rep : Reply 8 (palette hue₃) W (late₃ X 3).1 1 (5 / 2) ((late₃ X 3).1, -(1 / 4)) := by
    refine .inr ⟨fun h => h.2 R.2, .inl ⟨⟨⟨_, need⟩, ?_⟩, .inl ⟨⟨fun b hb l hl hn => ?_, fun q hq hf _ => sub_eq_zero.1 (hr q hq hf)⟩,
      .inl ⟨⟨_, need, own⟩, ?_⟩⟩⟩⟩
    · rintro ⟨b, hb, l, hl, hn, hlt, -⟩
      rw [(leads hb hl hn).2] at hlt
      exact lt_irrefl _ hlt
    · rw [(leads hb hl hn).1]; exact ⟨rfl, .inl rfl⟩
    · rw [rank1, r2]; norm_num
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨(fol_iff five8 hc).1 F3, .inl ⟨(late_post₃ X).gate five8 odd8 (fun _ h => hueₐ_ne h) hQ, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hT]
    rintro ⟨t', b, hb, l, hl, hn, Ξ, k, ⟨hs, k1, k2, ho, -⟩, -⟩
    rw [(leads hb (by rw [hW]; exact Finset.mem_insert_of_mem hl) hn).1] at hs
    have h1 := (sig_point (Ξ := Ξ) five8 odd8 hb (tm.onCol hf3) ho hf3 k1 k2).1
    have h2 := congrArg Prod.fst hs
    have h2 : b = (sig 8 (palette hue₃).card b Ξ (late₃ X 3).1 k).1 := h2
    rw [← h2, offs_base (ne_zero five8 odd8 hb)] at h1
    exact lt_irrefl _ h1
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    exact hne (congrArg Prod.fst (late_lead (show Leads (late₃ X) b j from ⟨hb, hw⟩)).1)
  · rw [hT]; exact ⟨1, mem₃ 1, _, hW ▸ R.1⟩
  · rw [hT]; exact ⟨1, mem₃ 1, 5 / 2, hW ▸ R.1, hW ▸ rep⟩

/-- **The look of the first last step**: follower `3` gives a last signal with a colour that is not its own. -/
theorem look_last₃ (X : ℝ) : Dest₃ (late₃ X) 3 (-(1 / 2), X - 11 / 4) := by
  obtain ⟨d, h1⟩ := dest_ex₃ (late_cells₃ X) 3
  have hQ : Sight (lower (late₃ X 3).2 (late₃ X)) hue₃ 3 ((Finset.univ.erase 3).image fun j => (lower (late₃ X 3).2 (late₃ X) j, hue₃ j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have h2 := h1 _ _ hQ (late_step₃ X hQ)
  have h3 : ((late₃ X 3).1, -(1 / 4) + (late₃ X 3).2) = ((-(1 / 2) : ℝ), X - 11 / 4) := by
    show ((-(1 / 2) : ℝ), -(1 / 4) + (X - 5 / 2)) = _
    exact Prod.ext rfl (by simp only; ring)
  rw [← h2, h3] at h1
  exact h1

section looks

/-! ## 6. The looks of the run, one by one (the number is the event) -/

/-- The depth of the parking place of the left leader, on the ray of follower `1`. -/
def dep₂ : ℝ := c₁ / c₂ * s₂

theorem dep₂_lt : 0 < dep₂ ∧ dep₂ < s₁ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3, m4⟩, -⟩ := more₃
  have p0 : 0 < c₂ := by linarith
  have p1 : 0 < c₁ := by linarith
  have a1 : c₁ / c₂ < 1 := (div_lt_one p0).2 m1
  unfold dep₂
  exact ⟨by positivity, by nlinarith [mul_pos (sub_pos.2 a1) m3]⟩

/-- The parking place of the left leader. -/
abbrev P₂ : ℝ × ℝ := pt (-(7 / 2)) c₁ (-dep₂)

theorem from0 {b u v : ℝ} : pt b u (-v) = pt b u (0 - v) := by rw [zero_sub]
theorem low0 : (-(3 / 2) : ℝ) = 0 - 3 / 2 := by norm_num
theorem pt_zero {b v : ℝ} : pt b 0 v = (b, v) := by unfold pt; exact Prod.ext (by simp) rfl

theorem homeL (X : ℝ) : -4 ≤ ((-(7 / 2), X) : ℝ × ℝ).1 ∧ ((-(7 / 2), X) : ℝ × ℝ).1 < -(7 / 2) + 1 / 3 := by constructor <;> norm_num
theorem homeR (X : ℝ) : 7 / 2 - 1 / 3 < ((7 / 2, X) : ℝ × ℝ).1 ∧ ((7 / 2, X) : ℝ × ℝ).1 ≤ 4 := by constructor <;> norm_num
theorem near_homeL (X : ℝ) : Near ((-(7 / 2), X) : ℝ × ℝ).1 (-(7 / 2)) := by unfold Near; norm_num

/-- The numbers of the places where the leaders stop. -/
theorem near_c : (0 ≤ c₁ ∧ c₁ < 1 / 3) ∧ (0 ≤ s₁ ∧ s₁ < 1 / 3) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  exact ⟨⟨by linarith, c1⟩, by linarith, by linarith⟩

theorem fol_lt {j : Fin 8} (h : Fol (Equiv.refl (Fin 8)) j) : j ≠ 0 ∧ j ≠ 7 := fol8.1 h

/-- With `κ` for the colours of the called follower, the parked left leader. -/
theorem parked {R : ℝ × ℝ} {h₄ h₅ h₆ : ℝ} {κ : Fin 8 → Fin 3} (k : κ 1 = 0) : Served₃ κ 0 (st P₂ R 0 0 0 h₄ h₅ h₆) (-(7 / 2)) 0 1 2 3 := fit_ray sideL k from0 rfl rfl rfl

theorem e1 : Dest₃ (st P₂ (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) 7 (pt (7 / 2) c₁ (-8)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st P₂ (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  exact (look_break₃ sideR hc (near_st (near_L near_c.1) (near_R near_c.1) hc) (by linarith) rfl fun v W hV => blind_far sideR hc (sideR.leads hc) rfl (.inl rfl) rfl (.inr rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by norm_num, by norm_num⟩

theorem e3 : Dest₃ (st P₂ (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) 6 (5 / 2, -(7 / 2)) := by
  have hc : Cells (st P₂ (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  have T := post_mk₃ (κ := Function.update hue₃ 6 2) hc ⟨3, 5, by decide, by decide, by decide⟩ (parked (by decide)) (fit_1 sideR (by decide) from0 rfl rfl rfl)
  have h := look_call₃ sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) (from0.trans (sg₁₃ sideR).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem e5 : Dest₃ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) 0 (pt (-(7 / 2)) c₁ (-8)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  exact (look_break₃ sideL hc (near_st (near_L near_c.1) (near_R near_c.1) hc) (by linarith) rfl fun v W hV => blind_far sideR hc (sideR.leads hc) rfl (.inr (.inr rfl)) rfl (.inl rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by linarith [dep₂_lt.2], by linarith [dep₂_lt.1]⟩

theorem e7 : Dest₃ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) 7 (pt (7 / 2) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  exact (look_break₃ sideR hc (near_st (near_L near_c.1) (near_R near_c.1) hc) (by linarith) rfl fun v W hV => blind_far sideR hc (sideR.leads hc) rfl (.inr (.inr rfl)) rfl (.inr rfl) hV).2 ⟨6, fol8.2 (by decide), by show -(3 / 2) + 3 / 4 < -q₀; linarith⟩

theorem e9 : Dest₃ (st P₂ (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) 5 (3 / 2, -(7 / 2)) := by
  have hc : Cells (st P₂ (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.1⟩
  have T := post_mk₃ (κ := Function.update hue₃ 5 2) hc ⟨3, 6, by decide, by decide, by decide⟩ (parked (by decide)) (fit_2 sideR (by decide) (by decide) from0 low0 rfl rfl)
  have h := look_call₃ sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) (from0.trans (sg₂₃ sideR).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem e12 : Dest₃ (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) 7 (pt (7 / 2) s₁ (-c₁)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩
  have T := post_mk₃ (κ := hue₃) hc ⟨3, 5, by decide, by decide, by decide⟩ (parked (by decide)) (fit_wait sideR (by decide) (by decide) (by decide) from0 low0 low0 rfl)
  have h := look_ray sideR T (s := q₀ / c₁) (div_pos (by linarith) (by linarith)) (by rw [div_mul_cancel₀ _ (by linarith : c₁ ≠ 0)]; exact from0) low0 low0 rfl
  rw [zero_sub] at h
  exact h

theorem e14 : Dest₃ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) 4 (1 / 2, -(7 / 2)) := by
  have hc : Cells (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩
  have T := post_mk₃ (κ := hue₃) hc ⟨3, 5, by decide, by decide, by decide⟩ (parked (by decide)) (fit_3 sideR (by decide) (by decide) (by decide) from0 low0 low0 (.inl rfl))
  have h := look_call₃ sideR T (fun _ _ => rfl) (sideR.mem.2 (by decide)) (from0.trans (sg₃₃ sideR).symm) rfl
  rw [zero_sub] at h
  exact h

theorem e16 : Dest₃ (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) 1 (-(5 / 2), -(7 / 2)) := by
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩
  have T := post_mk₃ (κ := Function.update hue₃ 1 2) hc ⟨3, 5, by decide, by decide, by decide⟩ (fit_1 sideL (by decide) from0 rfl rfl rfl) (fit_3 sideR (by decide) (by decide) (by decide) from0 low0 low0 (.inl rfl))
  have h := look_call₃ sideL T (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) (from0.trans (sg₁₃ sideL).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem e19 : Dest₃ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) 0 0 0 (-(3 / 2)) (-(3 / 2))) 0 (pt (-(7 / 2)) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩
  exact (look_break₃ sideL hc (near_st (near_L near_c.1) (near_R near_c.2) hc) (by linarith) rfl fun v W hV => blind_far sideL hc (sideL.leads hc) rfl (.inr (.inr rfl)) rfl (.inl rfl) hV).2 ⟨1, fol8.2 (by decide), by show -(3 / 2) + 3 / 4 < -q₀; linarith⟩

theorem e21 : Dest₃ (st (pt (-(7 / 2)) q₀ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) 0 0 0 (-(3 / 2)) (-(3 / 2))) 2 (-(3 / 2), -(7 / 2)) := by
  have hc : Cells (st (pt (-(7 / 2)) q₀ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.1, endR in_c.2.2.1⟩
  have T := post_mk₃ (κ := Function.update hue₃ 2 2) hc ⟨3, 5, by decide, by decide, by decide⟩ (fit_2 sideL (by decide) (by decide) from0 low0 rfl rfl) (fit_3 sideR (by decide) (by decide) (by decide) from0 low0 low0 (.inl rfl))
  have h := look_call₃ sideL T (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) (from0.trans (sg₂₃ sideL).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem e24 : Dest₃ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2))) 0 (pt (-(7 / 2)) s₁ (-c₁)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.2.2, endR in_c.2.2.1⟩
  have T := post_mk₃ (κ := hue₃) hc ⟨3, 5, by decide, by decide, by decide⟩ (fit_wait sideL (by decide) (by decide) (by decide) from0 low0 low0 rfl) (fit_3 sideR (by decide) (by decide) (by decide) from0 low0 low0 (.inl rfl))
  have h := look_ray sideL T (s := q₀ / c₁) (div_pos (by linarith) (by linarith)) (by rw [div_mul_cancel₀ _ (by linarith : c₁ ≠ 0)]; exact from0) low0 low0 rfl
  rw [zero_sub] at h
  exact h

theorem e26 : Dest₃ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2))) 3 (-(1 / 2), -(7 / 2)) := by
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩
  have T := post_mk₃ (κ := hue₃) hc ⟨3, 5, by decide, by decide, by decide⟩ (fit_3 sideL (by decide) (by decide) (by decide) from0 low0 low0 (.inl rfl)) (fit_3 sideR (by decide) (by decide) (by decide) from0 low0 low0 (.inl rfl))
  have h := look_call₃ sideL T (fun _ _ => rfl) (sideL.mem.2 (by decide)) (from0.trans (sg₃₃ sideL).symm) rfl
  rw [zero_sub] at h
  exact h

/-- The heights when the level has dropped to `X`: the farthest followers are at `X`, the others on their rows. -/
abbrev dropped (X : ℝ) (L R : ℝ × ℝ) (z : ℝ) : Fin 8 → ℝ × ℝ := st L R (X - 3 / 2) (X - 3 / 2) X z (X - 3 / 2) (X - 3 / 2)

theorem e33 (X : ℝ) : Dest₃ (dropped X (pt (-(7 / 2)) s₁ X) (pt (7 / 2) s₁ X) X) 0 (pt (-(7 / 2)) (-(1 / 2)) X) := by
  have hc : Cells (dropped X (pt (-(7 / 2)) s₁ X) (pt (7 / 2) s₁ X) X) (Equiv.refl _) := cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩
  exact (look_break₃ sideL hc (near_st (near_L near_c.2) (near_R near_c.2) hc) nums.1.1 rfl fun v W hV => blind_drop sideL hc (sideL.leads hc) rfl rfl rfl (.inl rfl) hV).2
    ⟨1, fol8.2 (by decide), by show X - 3 / 2 + 3 / 4 < X; linarith⟩

theorem e35 (X : ℝ) : Dest₃ (dropped X (-(7 / 2), X) (pt (7 / 2) s₁ X) X) 7 (pt (7 / 2) (-(1 / 2)) X) := by
  have hc : Cells (dropped X (-(7 / 2), X) (pt (7 / 2) s₁ X) X) (Equiv.refl _) := cells_st ⟨homeL _, endR in_c.2.2.1⟩
  exact (look_break₃ sideR hc (near_st (near_homeL X) (near_R near_c.2) hc) nums.1.1 rfl fun v W hV => blind_drop sideR hc (sideR.leads hc) rfl rfl rfl (.inr rfl) hV).2
    ⟨6, fol8.2 (by decide), by show X - 3 / 2 + 3 / 4 < X; linarith⟩

/-- The left half with its leader at home. -/
theorem left_home (X : ℝ) (R : ℝ × ℝ) (z : ℝ) : Served₃ hue₃ X (dropped X (-(7 / 2), X) R z) (-(7 / 2)) 0 1 2 3 := fit_home (by decide) (by decide) rfl rfl rfl (.inl rfl)

theorem e37 (X : ℝ) : Dest₃ (dropped X (-(7 / 2), X) (7 / 2, X) X) 7 (pt (7 / 2) s₁ (X - c₁)) := by
  have hc : Cells (dropped X (-(7 / 2), X) (7 / 2, X) X) (Equiv.refl _) := cells_st ⟨homeL _, homeR _⟩
  exact look_leave sideR (post_mk₃ (κ := hue₃) hc ⟨3, 5, by decide, by decide, by decide⟩ (left_home X _ _) (fit_home (by decide) (by decide) rfl rfl rfl (.inl rfl))) rfl rfl rfl rfl

theorem e39 (X : ℝ) : Dest₃ (dropped X (-(7 / 2), X) (pt (7 / 2) s₁ (X - c₁)) X) 4 (1 / 2, X - 7 / 2) := by
  have hc : Cells (dropped X (-(7 / 2), X) (pt (7 / 2) s₁ (X - c₁)) X) (Equiv.refl _) := cells_st ⟨homeL _, endR in_c.2.2.1⟩
  exact look_call₃ sideR (post_mk₃ (κ := hue₃) hc ⟨3, 5, by decide, by decide, by decide⟩ (left_home X _ _) (fit_3 sideR (by decide) (by decide) (by decide) rfl rfl rfl (.inl rfl)))
    (fun _ _ => rfl) (sideR.mem.2 (by decide)) (sg₃₃ sideR).symm rfl

theorem e41 (X : ℝ) : Dest₃ (dropped X (-(7 / 2), X) (pt (7 / 2) s₁ (X - c₁)) (X - 7 / 2)) 7 (7 / 2, X) := by
  have hc : Cells (dropped X (-(7 / 2), X) (pt (7 / 2) s₁ (X - c₁)) (X - 7 / 2)) (Equiv.refl _) := cells_st ⟨homeL _, endR in_c.2.2.1⟩
  refine look_return sideR (post_mk₃ (κ := hue₃) hc ⟨3, 5, by decide, by decide, by decide⟩ (left_home X _ _) (fit_3 sideR (by decide) (by decide) (by decide) rfl rfl rfl (.inr rfl)))
    rfl rfl rfl rfl ⟨3, foll_of five8 hc (fol8.2 (by decide)), ?_⟩
  rw [(rows₃ sideL).2.2]
  show X ≠ X - 7 / 2
  intro h; linarith

end looks

section run

variable {δ : ℝ} {x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

/-! ## 7. The run -/

/-- The start: all robots idle, the right leader above the followers. -/
abbrev first₃ : Fin 8 → ℝ × ℝ := st P₂ (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0

theorem first_cells₃ : Cells first₃ (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `Now₃`. -/
def Comes₃ (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 each_twice δ first₃ first_cells₃) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Now₃ (vis (r.state s))) ∧ Norm hue₃ (r.state N) x y

variable {δ : ℝ} {x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

theorem Comes₃.move {y : Fin 8 → ℝ × ℝ} {p g : ℝ × ℝ} (a : Comes₃ δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (hc : Cells x' (Equiv.refl _)) (h1 : Now₃ (x', y)) : Comes₃ δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : Now₃ (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := Now₃) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Comes₃.look {y y' : Fin 8 → ℝ × ℝ} {p : ℝ × ℝ} (a : Comes₃ δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Dest₃ x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Now₃ (x, y')) : Comes₃ δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : Now₃ (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := Now₃) odd8 hues_three g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Comes₃.zero (δ : ℝ) : Comes₃ δ first₃ first₃ := by
  obtain ⟨r, g, m⟩ := init five8 each_twice δ first₃ first_cells₃
  obtain ⟨-, c0, c1⟩ := nums
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact .one (inL_pt (by linarith) c1) (.inl rfl), m⟩

/-- A follower on its way down. -/
theorem way_down (a : ℝ) {v v' w : ℝ} (h1 : w ≤ v') (h2 : v' ≤ v) (h3 : w < v) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (a, v) (a, w) β = (a, v') := by
  obtain ⟨β, b0, b1, e⟩ := frac h1 h2 h3
  exact ⟨β, b0, b1, by rw [way_f, e]⟩

theorem way_down' (a : ℝ) {v v' w : ℝ} (hδ : 0 < δ) (h1 : w ≤ v') (h2 : δ ≤ v - v') (h3 : w < v) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (a, v) (a, w) β = (a, v') ∧
    (β = 1 ∨ δ ^ 2 ≤ Service.sqDist (a, v) (a, v')) := by
  obtain ⟨β, b0, b1, e⟩ := way_down a h1 (by linarith) h3
  exact ⟨β, b0, b1, e, .inr (by unfold Service.sqDist; simp only; nlinarith)⟩

/-- A leader on its way outwards stops on its base column. -/
theorem way_base (S : Side b l f₁ f₂ f₃) (hδ : 0 < δ) (h : δ ≤ u) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (pt b u v) (pt b (-(1 / 2)) v) β = (b, v) ∧
    (β = 1 ∨ δ ^ 2 ≤ Service.sqDist (pt b u v) (b, v)) := by
  rw [← pt_zero (b := b) (v := v)]
  exact wh' S hδ (by norm_num) (by linarith) (by linarith)

theorem now_two {u' v' : ℝ} (hu : 0 < u ∧ u < 1 / 3) (hu' : 0 < u' ∧ u' < 1 / 3) (hv : -(2 / 3) ≤ v') (h5 : -2 ≤ h₅) (h6 : -2 ≤ h₆) :
    Now₃ (st (pt (-(7 / 2)) u v) (pt (7 / 2) u' v') h₁ h₂ h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' (-(7 / 2))) :=
  .two (inL_pt hu.1 hu.2) (inR_pt hu'.1.le hu'.2) (fun h => by rw [pt_R] at h; simp only at h; linarith [hu'.1]) hv h5 h6

theorem now_out (hu : 0 < u ∧ u < 1 / 3) (hv : -(2 / 3) ≤ v) (h5 : -2 ≤ h₅) (h6 : -2 ≤ h₆) :
    Now₃ (st (-(7 / 2), X) (pt (7 / 2) u v) h₁ h₂ h₃ h₄ h₅ h₆, st (-(7 / 2), X) R' (-(7 / 2)) (-(7 / 2)) (X - 5 / 2) h₄' (-(7 / 2)) (-(7 / 2))) :=
  .three (inR_pt hu.1.le hu.2) hv h5 h6 fun h => by rw [pt_R] at h; simp only at h; linarith [hu.1]

theorem now_home (hv : -(2 / 3) ≤ X) (h5 : -2 ≤ h₅) (h6 : -2 ≤ h₆) (h : R'.1 = 7 / 2 → R' = (7 / 2, X)) :
    Now₃ (st (-(7 / 2), X) (7 / 2, X) h₁ h₂ h₃ h₄ h₅ h₆, st (-(7 / 2), X) R' (-(7 / 2)) (-(7 / 2)) (X - 5 / 2) h₄ (-(7 / 2)) (-(7 / 2))) :=
  .three (by unfold InR; constructor <;> norm_num) hv h5 h6 fun _ => ⟨rfl, h⟩

theorem now_goes (hv : -(2 / 3) ≤ X) (h5 : -2 ≤ h₅) (h6 : -2 ≤ h₆) (hu : 0 < u) :
    Now₃ (st (-(7 / 2), X) (7 / 2, X) h₁ h₂ h₃ h₄ h₅ h₆, st (-(7 / 2), X) (pt (7 / 2) u v) (-(7 / 2)) (-(7 / 2)) (X - 5 / 2) h₄ (-(7 / 2)) (-(7 / 2))) :=
  now_home hv h5 h6 fun h => by rw [pt_R] at h; simp only at h; linarith

/-- **The right half at the level `0`**: the right leader calls `6` and `5` wrongly on its way, then `4` truly, which takes a target at the depth `c₁`. -/
theorem leg_one (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comes₃ δ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2)))
    (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-c₁) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t1⟩ := dep₂_lt
  have s9 := more₃.2.2.1
  have a0 := Comes₃.zero δ
  have a1 : Comes₃ δ (st P₂ (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0)
      (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a0.look 7 st_ends.2 st_ends.2 e1 (cell_r (endR in_c.1)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (.one (inL_pt (by linarith) (by linarith)) (.inl rfl))
  have a2 : Comes₃ δ (st P₂ (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a1.move 7 st_ends.2 st_ends.2 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (.one (inL_pt (by linarith) (by linarith)) (.inr rfl))
  have a3 : Comes₃ δ (st P₂ (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a2.look 6 st_foll.2.2.2 st_foll.2.2.2 e3 (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a4 : Comes₃ δ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a5 : Comes₃ δ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 e5 (cell_l (endL in_c.1)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a6 : Comes₃ δ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a5.move 6 st_foll.2.2.2 st_foll.2.2.2 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a7 : Comes₃ δ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a6.look 7 st_ends.2 st_ends.2 e7 (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a8 : Comes₃ δ (st P₂ (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a7.move 7 st_ends.2 st_ends.2 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a9 : Comes₃ δ (st P₂ (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a8.look 5 st_foll.2.2.1 st_foll.2.2.1 e9 (cell_5 _) (full' δ _ _) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a10 : Comes₃ δ (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a9.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a11 : Comes₃ δ (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a10.move 5 st_foll.2.2.1 st_foll.2.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a12 : Comes₃ δ (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a11.look 7 st_ends.2 st_ends.2 e12 (cell_r (endR in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a13 : Comes₃ δ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a12.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a14 : Comes₃ δ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a13.look 4 st_foll.2.1 st_foll.2.1 e14 (cell_4 _) (way_down' _ hδ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  exact a14

/-- **The left half at the level `0`**, in the same way; the target of `3` is `5/2` under the depth `c₁`. -/
theorem leg_two (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
    (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t1⟩ := dep₂_lt
  have s9 := more₃.2.2.1
  have a0 := leg_one hδ hδ'
  have a1 : Comes₃ δ (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a0.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a2 : Comes₃ δ (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) 0 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a1.look 1 st_foll.1.1 st_foll.1.1 e16 (cell_1 _) (full' δ _ _) (upd (0, 0) _).2.1.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a3 : Comes₃ δ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) 0 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a2.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a4 : Comes₃ δ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) 0 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a3.move 1 st_foll.1.1 st_foll.1.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a5 : Comes₃ δ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) 0 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 e19 (cell_l (endL ⟨le_rfl, by norm_num⟩)) (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a6 : Comes₃ δ (st (pt (-(7 / 2)) q₀ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) 0 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a5.move 0 st_ends.1 st_ends.1 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a7 : Comes₃ δ (st (pt (-(7 / 2)) q₀ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a6.look 2 st_foll.1.2.1 st_foll.1.2.1 e21 (cell_2 _) (full' δ _ _) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a8 : Comes₃ δ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) 0 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a7.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a9 : Comes₃ δ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a8.move 2 st_foll.1.2.1 st_foll.1.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a10 : Comes₃ δ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a9.look 0 st_ends.1 st_ends.1 e24 (cell_l (endL in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a11 : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) 0 (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a10.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a12 : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a11.look 3 st_foll.1.2.2 st_foll.1.2.2 e26 (cell_3 _) (way_down' _ hδ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  exact a12

/-- **All sink, and the level drops to `-c₁`**: the farthest followers are at the height of the leaders, and the leaders go level to their base columns. -/
theorem leg_three (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comes₃ δ (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
    (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t1⟩ := dep₂_lt
  have s9 := more₃.2.2.1
  have a0 := leg_two hδ hδ'
  have a1 : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) (-c₁) 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a0.move 3 st_foll.1.2.2 st_foll.1.2.2 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a2 : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(3 / 2)) (-(3 / 2)) (-c₁) (-c₁) (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a1.move 4 st_foll.2.1 st_foll.2.1 (full _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a3 : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-c₁ - 3 / 2) (-(3 / 2)) (-c₁) (-c₁) (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a2.move 1 st_foll.1.1 st_foll.1.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.1 (cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a4 : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a3.move 2 st_foll.1.2.1 st_foll.1.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a5 : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a4.move 5 st_foll.2.2.1 st_foll.2.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a6 : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a5.move 6 st_foll.2.2.2 st_foll.2.2.2 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL in_c.2.2.1, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a7 : Comes₃ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) s₁ (-c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a6.look 0 st_ends.1 st_ends.1 (e33 _) (cell_l (endL ⟨le_rfl, by norm_num⟩)) (way_base sideL hδ (by linarith)) (upd _ 0).1.1 (cells_st ⟨homeL _, endR in_c.2.2.1⟩) (now_two ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a8 : Comes₃ δ (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a7.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨homeL _, endR in_c.2.2.1⟩) (now_out ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a9 : Comes₃ δ (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a8.look 7 st_ends.2 st_ends.2 (e35 _) (cell_r (endR ⟨le_rfl, by norm_num⟩)) (way_base sideR hδ (by linarith)) (upd _ 0).1.2 (cells_st ⟨homeL _, homeR _⟩) (now_out ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a10 : Comes₃ δ (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a9.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨homeL _, homeR _⟩) (now_home (by linarith) (by linarith) (by linarith) fun _ => rfl)
  exact a10

/-- **The right leader calls `4` truly at the new level and comes home; then `3` goes down to the row of the colour of the leaders.** -/
theorem leg_four (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comes₃ δ (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁ - 5 / 2) (-c₁ - 7 / 2) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
    (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁ - 7 / 2) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t1⟩ := dep₂_lt
  have s9 := more₃.2.2.1
  have a0 := leg_three hδ hδ'
  have a1 : Comes₃ δ (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁ - c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a0.look 7 st_ends.2 st_ends.2 (e37 _) (cell_r (endR in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨homeL _, endR in_c.2.2.1⟩) (now_goes (by linarith) (by linarith) (by linarith) (by linarith))
  have a2 : Comes₃ δ (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁ - c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁ - c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁) (-(7 / 2)) (-(7 / 2))) :=
    a1.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨homeL _, endR in_c.2.2.1⟩) (now_out ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a3 : Comes₃ δ (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁ - c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁ - c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁ - 7 / 2) (-(7 / 2)) (-(7 / 2))) :=
    a2.look 4 st_foll.2.1 st_foll.2.1 (e39 _) (cell_4 _) (full' δ _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨homeL _, endR in_c.2.2.1⟩) (now_out ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a4 : Comes₃ δ (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁ - c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁ - 7 / 2) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁ - c₁)) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁ - 7 / 2) (-(7 / 2)) (-(7 / 2))) :=
    a3.move 4 st_foll.2.1 st_foll.2.1 (full _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨homeL _, endR in_c.2.2.1⟩) (now_out ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a5 : Comes₃ δ (st (-(7 / 2), -c₁) (pt (7 / 2) s₁ (-c₁ - c₁)) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁ - 7 / 2) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁ - 7 / 2) (-(7 / 2)) (-(7 / 2))) :=
    a4.look 7 st_ends.2 st_ends.2 (e41 _) (cell_r (homeR _)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨homeL _, homeR _⟩) (now_out ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a6 : Comes₃ δ (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁) (-c₁ - 7 / 2) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁ - 7 / 2) (-(7 / 2)) (-(7 / 2))) :=
    a5.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨homeL _, homeR _⟩) (now_home (by linarith) (by linarith) (by linarith) fun _ => rfl)
  have a7 : Comes₃ δ (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-c₁ - 3 / 2) (-c₁ - 3 / 2) (-c₁ - 5 / 2) (-c₁ - 7 / 2) (-c₁ - 3 / 2) (-c₁ - 3 / 2))
      (st (-(7 / 2), -c₁) (7 / 2, -c₁) (-(7 / 2)) (-(7 / 2)) (-c₁ - 5 / 2) (-c₁ - 7 / 2) (-(7 / 2)) (-(7 / 2))) :=
    a6.move 3 st_foll.1.2.2 st_foll.1.2.2 (full _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨homeL _, homeR _⟩) (now_home (by linarith) (by linarith) (by linarith) fun _ => rfl)
  exact a7

end run

section reached

/-! ## 8. The state of the first last step -/

/-- At the drop `c₁` only follower `4` has its target within `1/4` of its row. -/
theorem late_only {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (h : |(late₃' (-c₁) j).2 - rowOf hue₃ (-c₁) j| ≤ 1 / 4) : j = 4 := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨a1, a2, a3⟩ := rows₃ (X := -c₁) sideL
  obtain ⟨-, b2, b3⟩ := rows₃ (X := -c₁) sideR
  obtain ⟨b1, -, -⟩ := rows₃ (X := -c₁) sideR
  rw [abs_le] at h
  fin_cases j
  · exact absurd rfl hj.1
  · have h : _ ≤ -(7 / 2) - rowOf hue₃ (-c₁) 1 ∧ _ := h
    rw [a1] at h; linarith [h.1]
  · have h : _ ≤ -(7 / 2) - rowOf hue₃ (-c₁) 2 ∧ _ := h
    rw [a2] at h; linarith [h.1]
  · have h : _ ∧ -c₁ - 5 / 2 - rowOf hue₃ (-c₁) 3 ≤ _ := h
    rw [a3] at h; linarith [h.2]
  · rfl
  · have h : _ ≤ -(7 / 2) - rowOf hue₃ (-c₁) 5 ∧ _ := h
    rw [b2] at h; linarith [h.1]
  · have h : _ ≤ -(7 / 2) - rowOf hue₃ (-c₁) 6 ∧ _ := h
    rw [b1] at h; linarith [h.1]
  · exact absurd rfl hj.2

theorem no_wearer : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → hue₃ j ≠ 1 := by decide

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twice δ x₀ h₀} {t : ℕ}

/-- Outside `offRows` there is at most follower `4`. -/
theorem late_out (ex : plc r 1 0 t = late₃ (-c₁)) (ey : tgt r 1 0 t = late₃' (-c₁)) {j : Fin 8} (hj : Inner 8 (plc r 1 0 t j).1) (h : j ∉ SevenLastTwoOld.offRows r 1 0 (-c₁) t) : j = 4 := by
  have h1 : ¬ (Inner 8 (plc r 1 0 t j).1 ∧ 1 / 4 < |(tgt r 1 0 t j).2 - rowOf hue₃ (-c₁) j|) := fun h2 => h (SevenLastTwoOld.mem_off.2 h2)
  have h2 := not_lt.1 fun h2 => h1 ⟨hj, h2⟩
  rw [ey] at h2
  rw [ex] at hj
  exact late_only (late_inner₃.1 hj) h2

/-- **C1**: only follower `4` has its target near its row, so there are no two such followers. -/
theorem late_C1₃ (ex : plc r 1 0 t = late₃ (-c₁)) (ey : tgt r 1 0 t = late₃' (-c₁)) : C1 r 1 0 (-c₁) t := by
  rintro ⟨k, j, h1, h2, -, -, h3, h4, h5⟩
  exact h5 ((late_out ex ey h4 h3).trans (late_out ex ey h2 h1).symm)

/-- **`Farthest`**: `3` is the farthest follower of the left half and reads a colour of lower rank; `1` and `2` are pending. -/
theorem late_farthest (ex : plc r 1 0 t = late₃ (-c₁)) (ey : tgt r 1 0 t = late₃' (-c₁)) : Farthest r 1 0 (-(7 / 2)) 3 1 t := by
  obtain ⟨-, c0, c1⟩ := nums
  have hc := late_cells₃ (-c₁)
  have hl := sideL.leads hc
  have nearl : Near (late₃ (-c₁) 0).1 (-(7 / 2)) := near_homeL _
  have m3 : (3 : Fin 8) ∈ halfOf (plc r 1 0 t) (-(7 / 2)) := by
    rw [ex]; exact mem_half.2 (at_f hc (sideL.mem.2 (by decide)))
  refine ⟨m3, ?_, fun j hj hne => ?_⟩
  · show rk (palette hue₃) 1 < rk (palette hue₃) (hue₃ 3)
    rw [show hue₃ 3 = 2 from rfl, rank1, rank2]; norm_num
  · rw [ex] at hj
    obtain ⟨h1, h2⟩ := mem_half.1 hj
    rw [ex, ey]
    unfold far
    rcases sideL.mem.1 (in_of sideL hc hl nearl h1 h2) with rfl | rfl | rfl
    · refine ⟨?_, fun h => ?_⟩
      · show |(-(5 / 2) : ℝ) - -(7 / 2)| < |(-(1 / 2) : ℝ) - -(7 / 2)|
        rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
      · have h : (-(7 / 2) : ℝ) = -c₁ - 3 / 2 := congrArg Prod.snd h
        linarith
    · refine ⟨?_, fun h => ?_⟩
      · show |(-(3 / 2) : ℝ) - -(7 / 2)| < |(-(1 / 2) : ℝ) - -(7 / 2)|
        rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
      · have h : (-(7 / 2) : ℝ) = -c₁ - 3 / 2 := congrArg Prod.snd h
        linarith
    · exact absurd rfl hne

/-- **All of `RemainsMany` holds**: no earlier theorem on case C ends this start. -/
theorem late_remains₃ (ex : plc r 1 0 t = late₃ (-c₁)) (ey : tgt r 1 0 t = late₃' (-c₁)) (inn : ∀ f : Fin 8, Inner 8 (plc r 1 0 0 f).1 → f ≠ 0 ∧ f ≠ 7) :
    SevenLastTwoOld.RemainsMany r 1 0 7 0 3 1 (-c₁) t := by
  have np : ¬ SevenLastPending.Present r 1 0 7 0 := fun h => by
    obtain ⟨f, h1, h2⟩ := h 7 (.inl rfl)
    exact no_wearer (inn f h1) h2
  refine ⟨fun h => absurd h (by decide : (1 : Fin 3) ≠ hue₃ 3), .inl (late_C1₃ ex ey), fun M _ C old _ _ _ => ?_, fun h => absurd h np⟩
  obtain ⟨p, q, s, ⟨p1, p2⟩, ⟨q1, q2⟩, -, qp, -⟩ := C
  have bad : ∀ j : Fin 8, j ∉ M → Inner 8 (plc r 1 0 t j).1 → j = 4 := fun j h1 h2 => by
    have h := (old j h1 h2).1
    rw [ey] at h
    rw [ex] at h2
    exact late_only (late_inner₃.1 h2) h
  exact qp ((bad q q1 q2).trans (bad p p1 p2).symm)

/-! ## 9. The state is reached from rest -/

/-- The run up to the last look. -/
theorem to_last₃ {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twice δ first₃ first_cells₃) (N t : ℕ), SevenLooseRun.Good r ∧ t < N ∧ (∀ s ≤ t, Now₃ (vis (r.state s))) ∧
    r.Looks t 3 ∧ vis (r.state t) = (late₃ (-c₁), late₃' (-c₁)) ∧ (vis (r.state (t + 1))).2 3 = (-(1 / 2), -c₁ - 11 / 4) := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r, N, g, ok, m⟩ := leg_four hδ hδ'
  obtain ⟨r', N', g', E, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 3) (d := (-(1 / 2), -c₁ - 11 / 4)) odd8 hues_three g m rfl (look_last₃ (-c₁))
    (cell_3 _) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd (0, 0) _).2.1.2.2 (cells_st ⟨homeL _, homeR _⟩) trivial trivial
  refine ⟨r', N', t, g', t2, fun s hs => ?_, hl, vt, by rw [vt']; rfl⟩
  rcases le_total s N with h | h
  · rw [E.old s h]; exact ok s h
  · rw [hall s h hs]; exact now_home (by linarith) (by linarith) (by linarith) fun _ => rfl

/-- **`FarLeft` occurs**: eight robots, three colours, every least move `0 < δ ≤ 1/50`.  There is an admitted run from idle robots in a frame, `RestRooted` at time `0`, and a time `t` with: the start is not over up
to `t`; the first last step is at `t`; no follower wears the colour of a leader; at `t` follower `3` is called and reads the colour of the leaders and the level `-c₁`; C1, `Farthest` and all of `RemainsMany` hold.
So `FarLeft` holds from `0` to every `T ≥ t`, and the colours are `OneWears` but not `NearLed`. -/
theorem far_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twice δ first₃ first_cells₃) (t : ℕ),
    (EAdmitted (axesAt δ) (SevenNotRich.team five8 hue₃ each_twice first₃ first_cells₃).1 r ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ IsFrame 8 1 0 (Finset.univ.image (points first₃)) ∧
      (plc r 1 0 0 = first₃ ∧ tgt r 1 0 0 = first₃) ∧ SevenLastOutsideOld.RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0) ∧
    ((∀ s ≤ t, ¬ Over r 1 0 s) ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t) ∧
    ((palette hue₃).card = 3 ∧ (∀ f : Fin 8, Inner 8 (plc r 1 0 0 f).1 → ¬ Wears (SevenNotRich.team five8 hue₃ each_twice first₃ first_cells₃) 7 0 f) ∧ OneWears r 1 0 7 0 ∧ ¬ NearLed r 1 0 7 0) ∧
    (plc r 1 0 t = late₃ (-c₁) ∧ tgt r 1 0 t = late₃' (-c₁)) ∧
    (SevenLooseCut.Called r 1 0 t 3 ∧ tgt r 1 0 (t + 1) 3 = (-(1 / 2), -c₁ - 11 / 4) ∧ Views hue₃ (plc r 1 0 t) 3 1 (-c₁)) ∧
    (C1 r 1 0 (-c₁) t ∧ Farthest r 1 0 (-(7 / 2)) 3 1 t ∧ SevenLastTwoOld.RemainsMany r 1 0 7 0 3 1 (-c₁) t) ∧
    ∀ T, t ≤ T → FarLeft r 1 0 7 0 0 T := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₀, N, t, g, htN, hO, hl, vt, vt'⟩ := to_last₃ hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 hues_three hδ hr
  have hF := (framed_points five8 first_cells₃).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 3 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, Now₃ (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = late₃ (-c₁) := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = late₃' (-c₁) := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) 3 = (-(1 / 2), -c₁ - 11 / 4) := (congrArg (fun q => q.2 3) (V (t + 1) htN)).trans vt'
  have lc := late_cells₃ (-c₁)
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads lc)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or lc h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => now_open₃ (nw s h)
  have e0 : plc r 1 0 0 = first₃ := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = first₃ := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h =>
    no_last₃ (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (fun j => ((D.stay (s + 1)).2 j).2) (nw s h.le) (nw (s + 1) h)
  have W : offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 ∧ offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show first₃ 7 = _ from st_ends.2, offs_pt sideR]; linarith, by rw [show first₃ 0 = _ from st_ends.1, offs_pt sideL]; linarith⟩
  have K := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W
  have home : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β := fun β p hp => by
    rw [xt] at hp ⊢
    rw [yt]
    rcases lead_or lc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have C : SevenLooseCut.Called r 1 0 t 3 := by
    refine ⟨by rw [xt]; exact late_inner₃.2 (by decide), L, fun h => ?_⟩
    rw [zt, xt] at h
    have h : -c₁ - 11 / 4 = -c₁ - 5 / 2 := congrArg Prod.snd h
    linarith
  have hL : LastStep r 1 0 t := .inl ⟨3, C, fun β p hp => (home β p hp).1⟩
  have inn : ∀ f : Fin 8, Inner 8 (plc r 1 0 0 f).1 → f ≠ 0 ∧ f ≠ 7 := fun f hf => by
    rw [e0] at hf; exact fol8.1 ((fol_iff five8 first_cells₃).2 hf)
  have bare : ∀ f : Fin 8, Inner 8 (plc r 1 0 0 f).1 → ¬ Wears (SevenNotRich.team five8 hue₃ each_twice first₃ first_cells₃) 7 0 f := fun f hf h => by
    rcases h with h | h
    · exact no_wearer (inn f hf) h
    · exact no_wearer (inn f hf) h
  have one : OneWears r 1 0 7 0 := fun f _ hf _ h _ => absurd h (bare f hf)
  have vw : Views hue₃ (plc r 1 0 t) 3 1 (-c₁) := by rw [xt]; exact late_views₃ _
  have far := late_farthest xt yt
  have tm : Team (plc r 1 0 t) hue₃ (Equiv.refl _) := by rw [xt]; exact late_team₃ _
  have out : ¬ NearLed r 1 0 7 0 := fun h => h.not_farthest D tm C.1 baseL (.inl rfl) far
  exact ⟨r, t, ⟨hr, D, hF, ⟨e0, f0⟩, K⟩, ⟨no, nl, hL⟩, ⟨card₃, bare, one, out⟩, ⟨xt, yt⟩, ⟨C, zt, vw⟩, ⟨late_C1₃ xt yt, far, late_remains₃ xt yt inn⟩,
    fun T hT => ⟨t, Nat.zero_le t, hT, hL, fun v _ h => nl v h, home, -(7 / 2), 3, 1, -c₁, baseL, C, vw, late_C1₃ xt yt, far, .inl rfl, out⟩⟩

end reached

end SevenLastManyEightWearers

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
