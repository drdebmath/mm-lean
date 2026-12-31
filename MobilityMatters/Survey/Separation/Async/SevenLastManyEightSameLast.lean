module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightSameMeets

/-!
# Even teams, eight robots, C1 with three or more colours: a run that reaches `SameLast`, and a run that reaches a state taken out before

Hub task 8030, after 8008 (`SevenLastManyEightSameMeets.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
never the printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Item (1) by its second alternative: the residual `SameLast` is reached by an admitted run from rest, so it cannot be excluded.  Item (3): an
admitted run reaches a state that task 7985 took out of the residual.  Items (2) and (4) stay OPEN, and the residual does not become smaller.**

`HomeState` is the state at C1 in the class `HomeLed`: each half has a follower of the colour of its own leader, all leaders are on their base columns, and at the last step `t` the follower `g` is called and reads the colour `a` and the level `X`.  In its first case `a` is the
colour of `g`, `g` is on its row, one follower `f` of the other half rests, and all others are on the way down.  `SameMeets` (7985) and `SameLast` (8008) are conditions on this state, for leaders of the colour `a`.

## The two runs

Colours `2 0 1 2 | 2 1 0 2` from the left base to the right one (robots `0` to `7`, leaders `0` and `7`), ranks `3 1 2 3 | 3 2 1 3`, every least move `0 < δ ≤ 1/50`.  All robots start idle in a frame, the followers at the height `0`.  This is the run of task 7909 with one stop
and one signal changed.
1. The right leader calls `6` and `5` for rank `3` on its way, which is wrong for both; they stop on their rows `-3/2` and `-5/2`, with the target `-7/2`.  Then it calls `4` for rank `3`, which is right, and goes home.
2. The left leader starts inside, at the distance `C` from its base on the ray of follower `1`.  It goes down and passes the signal point of `1` for a colour `a₁`, which is not the colour of `1`; so `1` gets the target `d`, the row of `a₁`, and it stops on its own row.
   Then it calls `2` wrongly for rank `3` and `3` rightly, and goes home.  In task 7909 follower `2` went on to `-7/2`; here the scheduler stops it on its row `-5/2`.
3. Now all followers are on the rows of their own colours, and `3` is the closest one of the colour `2` to the left base.  Its look gives a last signal: this is the first last step `t`.  C1 and `HomeState` hold in the first case, with `g = 3`, `f = 4`, `a = 2` (the last colour), `X = 0`.

**`sameLast_reached`** (`C = cos (π/8) / 3`, rank `3` shown to `1`): `d = -7/2`.  All pending targets are on the row of the last colour, so `SameLast` holds with `v = 0`, and the residual `SameMeetsLeft` of task 8008 holds from `0` to every `T ≥ t`.
In this state `NextLevel` of task 7931 holds too, so `homeNext_level` of that task sends it to `HomeRayLeft`, or the start is over in time.  Whether the start of this run is ever over is not proved here.

**`sameLast_taken`** (`C = cos (π/12) / 3`, rank `2` shown to `1`): `d = -5/2`.  This is over the row `-7/2` of the last colour by `1`, so follower `1` can come neither to a height `Z ≤ -7/2` nor to its row under `Z`, and it is no exception of `SameMeets`.  So `SameMeets` fails for every `v` and every
exception.  `HomeFirstLeft` of task 7947 holds from `0` to every `T ≥ t`, but `HomeSameLeft` of task 7985 and `SameMeetsLeft` hold for no `T`: the first last step, `g`, `a` and `X` are unique (`SameLastRun.unique`).  By task 7985 the start is over at a later time.

## Status

*Side* is `S : Side`, one half of the leader `l`.  *Cells* is `hc` (each robot in its cell).  *Call* is `K : SameLastCall C D a d`: `C`, `D` are the distance and the depth of the signal point of follower `1` for the colour `a`, with `1/4 < C < cos (π/24) / 3` and
`sin (π/24) / 3 < D ≤ sin (π/8) / 3`, and `d ≤ -5/2` is the row of `a`.  *Small* is `0 < δ ≤ 1/50`.  *At* is `ex`, `ey`: at `t` the places are `sameLastPlace` and the targets are `sameLastTarget d`.  *Now* is `h : SameLastNow d` at `t`.  *Run* is `Z : SameLastRun r d t`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`sameLast_reached`** | Small | PROVED here: one run and one time `t` with `SameLastRun`, `SameLast`, `NextLevel`, and `SameMeetsLeft` from `0` to every `T ≥ t` |
| **`sameLast_taken`** | Small | PROVED here: one run and one time `t` with `SameLastRun`, not `SameMeets`; `HomeFirstLeft` from `0` to every `T ≥ t`, `HomeSameLeft` and `SameMeetsLeft` for no `T`; `Over` at a time after `t` |
| **`sameLast_run`** | Call, `d0 : -7/2 ≤ d`, Small | PROVED here: a run and a time `t` with `SameLastRun` |
| `SameLastRun.unique` | Run, `h` (`HomeNextWith` with any condition `Q`, from `0` to `T`) | PROVED here: `Q` holds at `t` for `g = 3`, `a = 2`, `X = 0` |
| `SameLastRun.left` | Run, `hT : t ≤ T` | PROVED here: `HomeFirstLeft` from `0` to `T` |
| `SameLastRun.next` | Run | PROVED here: `NextState` (which says nothing in the first case), and both leaders have the colour `2` |
| `sameLast_to_last` | Call, Small | PROVED here: the run up to the last look, finite |
| `sameLast_holds` | At with `d = -7/2` | PROVED here, one state: `SameLast` |
| `sameLast_fails` | At with `d = -5/2` | PROVED here, one state: not `SameMeets` |
| `sameLast_state`, `sameLast_C1` | At, `hd : d ≤ -5/2` | PROVED here, one state: `HomeState`; C1 |
| `sameLast_floors` | At, `hd : -7/2 ≤ d ≤ -5/2` | PROVED here, one state: `Floors` |
| `sameLast_off`, `sameLast_firsts` | At, `hd : d ≤ -5/2`; `sameLast_off` also `hj`, `h` (a follower `j` outside `offRows`); `sameLast_firsts` also `hk` (`k = 3` or `k = 4`) | PROVED here, one state |
| `sameLast_targets` | `hd : d < -3/2`, `hj`, `h` (a follower other than `3`, `4`) | PROVED here |
| `sameLast_look`, `sameLast_step` | none; `sameLast_step` has `hQ` (the view of `3`) | PROVED here, one look |
| `sameLast_half`, `sameLast_home` | Call, Small | PROVED here, a finite run |
| `SameLastComes.zero`, `SameLastComes.move`, `SameLastComes.look` | `zero`: Call; the others: the state before is reached (`a`), the places or the target after the event (`hp`, `hg` or `hy`, `h`, `hx'` or `hy'`, `hc`), `look` also `hd`, `hcd` (the destination), and the state after is `SameLastNow` (`h1`) | PROVED here, one event |
| `sameLast_g1` to `sameLast_g22` | Call | PROVED here, one look each |
| `sameLast_parked` | Call, `k` (follower `1` is taken for its own colour) | PROVED here, one state |
| `sameLast_blind` | Side, Cells, `hl`, `h` (the leader is at the distance `u` and the depth `√2/6`), `u0`, `u1` (`1/4 < u < 1/3`), `h3` (the third follower is at `0`), `hj`, `hV` (the view of a leader) | PROVED here, one view: not sound |
| `sameLast_open`, `sameLast_no_last` | Now; `sameLast_no_last` also `h'` (Now at `t + 1`) and `hr` (a look moves nobody and is made by an idle robot) | PROVED here, one state |
| `sameLast_side`, `sameLast_quiet` | `h : SameLastNow d q` | PROVED here, one state |
| `sameLast_one`, `sameLast_in`, `sameLast_on` | `hL` (the left leader is strictly inside) and the bounds that are named | PROVED here, one state |
| `sameLast_three`, `sameLast_two` | none | PROVED here: Call for rank `3`; for rank `2` |
| `SameLastCall.pos`, `.near`, `.cell`, `.nums'`, `.depth`, `.cells` | Call | PROVED here |
| `sameLast_cells`, `_post`, `_team`, `_lead`, `_foll`, `_inner`, `_rows`, `_hue`, `_dist`, `_closest`, `_views`, `_still`, `_halfL`, `_halfR`, `_mem` | the robots and halves that are named | PROVED here, about `sameLastPlace` and `sameLastTarget` |
| `SameLastCall`, `SameLastNow`, `SameLastComes`, `SameLastRun`, `sameLast_dep`, `sameLast_park`, `sameLast_c`, `sameLast_s`, `sameLastPlace`, `sameLastTarget`, `sameLastFirst` | | DEFINED |
| From a state with `SameLast` the start is over in time (the first alternative of item 1) | | OPEN |
| `NextState` in the second case without `NextLevel` (item 2) | | OPEN |
| `LeaderLeft` (item 4) | | OPEN |

The chain of states repeats the one of `SevenLastManyEightHomeState.lean` with `C`, `D`, `d` as parameters, since the start is fixed there; both runs here use the same chain.  No search and no simulation was made for this file; everything is a proof.

## Not covered here

* **What follows a state with `SameLast`** (item 1): neither that the start is over from it in time, in the run of `sameLast_reached` or in any other, nor an admitted run that is never over.  No new residual is defined, and `SameMeetsLeft` of task 8008 stays as it is.
* **A state with `SameLast` but without `NextLevel`**: none is reached here.  The same for `v < 0`, for a follower that is the exception `x`, and for a follower `h` that is not at rest.
* **A state taken out by task 8008 alone**, that is with `SameMeets` and without `SameLast`: none is reached here.  The state of `sameLast_taken` is taken out by task 7985 already.  So nothing is said on whether the first case occurs when `a` is not the last colour.
* **`NextState` in the second case** (item 2), unless `NextLevel` holds.
* **`LeaderLeft`** (item 4).
* `HomeRayLeft`, `CallRayLeft` and their later forms (other tasks); `Bunch`.
* The floor for the exception of `Floors` (task 7909), and the second case with `a` of lower rank than the colour of `g`.
* The runs for other teams: `n ≥ 10`, other colourings or starts, more than three colours, `δ > 1/50`.
* Two or more wearers outside `HomeLed`; colours that are not `Graded`; starts that are not `RestRooted`.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
-/

@[expose] public section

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

namespace SevenLastManyEightSameLast

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff sig_point)
open SevenRowsNear (foll_of)
open SevenPoor (In called_step)
open SevenNotRich (points framed_points)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Norm vis init look_ext move_ext fair_run even_run part_one)
open SevenLooseBreak (Opn Low)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOld (five8 odd8 base8 baseL s₁ c₁ nums cell_l cell_r fol8 offs_l offs_r r1 r2 Ends)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half far)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyPlaces (C1)
open SevenLastManyEightTwoWear (HomeLed HomeState)
open SevenLastManyRoot (Post Side sideR sideL offs_pt cols q₀ in_of st upd st_ends st_foll cells_st lead_or InL InR inL_pt inR_pt part_zero at_f
  endL endR cell_1 cell_2 cell_3 cell_4 cell_5 cell_6 near_st o₁ stops wv wh wv' wh' full full' near_L near_R near_BR in_c more BL BR ends_B ends_BR)
open SevenLastManyEightWearers (c₂ s₂ more₃ sig_at₃ sg₁₃ sg₂₃ sg₃₃ pt_inj row_3 way_at way_down from0 low0 near_c)
open SevenLastManyEightHomeState
open SevenLastManyEightHomeNext (HomeNextWith NextState NextLevel homeNext_low)
open SevenLastManyEightHomeFirst (HomeFirstLeft firstEpochs)
open SevenLastManyEightHomeSame
open SevenLastManyEightSameMeets

export SevenLastManyRoot (pt)

variable {b X Y u v y C D d : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ} {a : Fin 3}

/-! ## 1. The signal for follower `1`, a parameter of the run -/

/-- **What the left leader shows to follower `1`**: the colour `a`, at the distance `C` inside of the base and the depth `D`; `d` is the row of `a` for the level `0`. -/
structure SameLastCall (C D : ℝ) (a : Fin 3) (d : ℝ) : Prop where
  col : 1 / 4 < C ∧ C < c₂
  dep : s₂ < D ∧ D ≤ s₁
  low : d ≤ -(5 / 2)
  row : row 0 (rk (palette hueₕ) a) = d
  rank : 1 ≤ rk (palette hueₕ) a ∧ rk (palette hueₕ) a ≤ 3
  sig : sig 8 3 (-(7 / 2)) 0 (colOf (Equiv.refl _) (1 : Fin 8)) (rk (palette hueₕ) a) = pt (-(7 / 2)) C (0 - D)

/-- The depth of the ray of follower `1` at the distance `C`. -/
def sameLast_dep (C : ℝ) : ℝ := C / c₂ * s₂

/-- The place of the left leader at the start: on the ray of follower `1`, at the distance `C` from the base. -/
abbrev sameLast_park (C : ℝ) : ℝ × ℝ := pt (-(7 / 2)) C (-sameLast_dep C)

theorem SameLastCall.pos (K : SameLastCall C D a d) : 0 < C := by linarith [K.col.1]

theorem SameLastCall.near (K : SameLastCall C D a d) : 0 ≤ C ∧ C < 1 / 3 := ⟨K.pos.le, by linarith [K.col.2, more₃.1.2.1]⟩

theorem SameLastCall.cell (K : SameLastCall C D a d) : -(1 / 2) ≤ C ∧ C < 1 / 3 := ⟨by linarith [K.pos], K.near.2⟩

theorem SameLastCall.nums' (K : SameLastCall C D a d) : (1 / 4 < C ∧ C < c₂) ∧ s₂ < D ∧ D ≤ s₁ := ⟨K.col, K.dep⟩

theorem SameLastCall.depth (K : SameLastCall C D a d) : 0 < sameLast_dep C ∧ sameLast_dep C < D ∧ sameLast_dep C < s₁ := by
  obtain ⟨⟨-, -, m3, -⟩, -⟩ := more₃
  have p0 : 0 < c₂ := K.pos.trans K.col.2
  have a1 : C / c₂ < 1 := (div_lt_one p0).2 K.col.2
  have a2 : 0 < C / c₂ := div_pos K.pos p0
  have a3 : sameLast_dep C < s₂ := by unfold sameLast_dep; nlinarith [mul_pos (sub_pos.2 a1) m3]
  exact ⟨mul_pos a2 m3, by linarith [K.dep.1], by linarith [K.dep.1, K.dep.2]⟩

/-- **The wrong call for rank `3`**, as in task 7909. -/
theorem sameLast_three : SameLastCall c₁ s₁ 2 (-(7 / 2)) := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3, m4⟩, -⟩ := more₃
  exact ⟨⟨c0, m1⟩, ⟨m4, le_rfl⟩, by norm_num, by rw [rank2ₕ, row_3]; norm_num, by rw [rank2ₕ]; norm_num, by rw [rank2ₕ]; exact (sg₁₃ sideL).2⟩

/-- `cos (π/12) / 3` and `sin (π/12) / 3`. -/
def sameLast_c : ℝ := Real.cos (Real.pi / 12) / 3
@[inherit_doc sameLast_c] def sameLast_s : ℝ := Real.sin (Real.pi / 12) / 3

/-- **The wrong call for rank `2`**. -/
theorem sameLast_two : SameLastCall sameLast_c sameLast_s 1 (-(5 / 2)) := by
  have p := Real.pi_pos
  obtain ⟨-, c0, c1⟩ := nums
  have a1 : Real.cos (Real.pi / 8) < Real.cos (Real.pi / 12) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a2 : Real.cos (Real.pi / 12) < Real.cos (Real.pi / 24) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a3 : Real.sin (Real.pi / 24) < Real.sin (Real.pi / 12) := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have a4 : Real.sin (Real.pi / 12) < Real.sin (Real.pi / 8) := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, le_rfl, by rw [rank1ₕ, r2]; norm_num, by rw [rank1ₕ]; norm_num, ?_⟩
  · unfold c₁ at c0; unfold sameLast_c; linarith
  · unfold sameLast_c c₂; linarith
  · unfold sameLast_s s₂; linarith
  · unfold sameLast_s s₁; linarith
  · have h1 := sig_at₃ (X := 0) sideL 0 2
    rw [show ((0 : ℕ) : ℝ) + 1 = 1 by push_cast; ring, show (3 * ((0 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / 24) = Real.pi / 12 by push_cast; ring] at h1
    rw [rank1ₕ, (cols sideL).1]
    exact h1

/-! ## 2. The state of the last step, and the states before it -/

/-- **The places of the last step**: the leaders at home, all followers on the rows of their own colours for the level `0`. -/
abbrev sameLastPlace : Fin 8 → ℝ × ℝ := st BL BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))
/-- The targets before the last step: `d` for follower `1`, and the row of the last colour for the others. -/
abbrev sameLastTarget (d : ℝ) : Fin 8 → ℝ × ℝ := st BL BR d (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))

/-- **The states up to the last step**: those of task 7909 with the left leader strictly inside, and the state of the last step. -/
def SameLastNow (d : ℝ) (q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)) : Prop := (Nowₕ q ∧ InL (q.1 0)) ∨ q = (sameLastPlace, sameLastTarget d)

theorem sameLast_side {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : SameLastNow d q) :
    Cells q.1 (Equiv.refl _) ∧ ((offs (-(7 / 2)) (q.1 0).1 < 0 ∧ offs (7 / 2) (q.1 7).1 ≤ 0) ∨ q = (sameLastPlace, sameLastTarget d)) := by
  rcases h with ⟨h, hL⟩ | rfl
  · refine ⟨(now_sideₕ h).1, .inl ((now_sideₕ h).2.resolve_right fun e => ?_)⟩
    rw [e] at hL
    exact lt_irrefl _ hL.1
  · exact ⟨cells_st ends_B, .inr rfl⟩

theorem sameLast_quiet {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : SameLastNow d q) : ((q.1 0).1 = -(7 / 2) → q = (sameLastPlace, sameLastTarget d)) ∧
    ((q.1 0).1 = -(7 / 2) → q.2 0 = q.1 0) ∧ ((q.1 7).1 = 7 / 2 → q.2 7 = q.1 7) := by
  rcases h with ⟨h, hL⟩ | rfl
  · exact ⟨fun e => absurd e hL.1.ne', fun e => absurd e hL.1.ne', (now_quietₕ h).2.2⟩
  · exact ⟨fun _ => rfl, fun _ => by show sameLastTarget d 0 = sameLastPlace 0; unfold sameLastTarget sameLastPlace; rw [st_ends.1, st_ends.1],
      fun _ => by show sameLastTarget d 7 = sameLastPlace 7; unfold sameLastTarget sameLastPlace; rw [st_ends.2, st_ends.2]⟩

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t : ℕ}

/-- The start is not over in these states. -/
theorem sameLast_open (h : SameLastNow d (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  rcases h with ⟨h, -⟩ | h
  · exact now_openₕ h
  have ex : plc r 1 0 t = sameLastPlace := congrArg Prod.fst h
  have ey : tgt r 1 0 t = sameLastTarget d := congrArg Prod.snd h
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := by rw [ex]; exact cells_st ends_B
  have l0 := sideL.leads hc
  rintro (hC | hS | hH)
  · exact low_cleanₕ ends_B (by unfold BR; norm_num) (by norm_num) (by norm_num) ex ey hC
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    rw [ex, offs_l] at h
    have h : -((-(7 / 2) : ℝ) + 7 / 2) = 2 / 5 := h
    norm_num at h
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    obtain ⟨b, l, hl, hne⟩ := hA.2.2
    rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ex] at hne <;> exact hne rfl

/-- There is no last step in these states before the last one. -/
theorem sameLast_no_last (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (h : SameLastNow d (plc r 1 0 t, tgt r 1 0 t))
    (h' : SameLastNow d (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := (sameLast_side h).1
  have k := sameLast_quiet h
  have k' := sameLast_quiet h'
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have h0 : (plc r 1 0 t 0).1 = -(7 / 2) := hall _ _ (sideL.leads hc)
    have e1 : tgt r 1 0 t = sameLastTarget d := congrArg Prod.snd (k.1 h0)
    have e2 : tgt r 1 0 (t + 1) = sameLastTarget d := congrArg Prod.snd (k'.1 (by rw [← h0]; exact congrArg (fun z => (z 0).1) a1))
    exact hne (by rw [e2, ← e1]; exact a2)
  · obtain ⟨a1, -⟩ := hr p hl
    have k2 := k'.2
    simp only at k2
    rw [a1] at k2
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (k2.2 hb)
    · exact hne (k2.1 hb)

end run

/-! ## 3. The looks of the run -/

/-- **A leader inside, far from its base and as deep as `q₀`**, while the third follower of its half is at height `0`: not sound for the true colours.  This is `blind_farₕ` for any distance over `1/4`. -/
theorem sameLast_blind (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b u (-q₀)) (u0 : 1 / 4 < u) (u1 : u < 1 / 3) (h3 : (x f₃).2 = 0)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows hueₕ x j v W) : ¬ Sound 8 (palette hueₕ) W := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -, n1, -⟩ := more
  obtain ⟨-, -, -, n2, -⟩ := more₃
  obtain ⟨-, -, q4⟩ := moreₕ
  obtain ⟨-, -, -, u4⟩ := side_huesₕ S
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  rintro ⟨-, Y, hX⟩
  obtain ⟨h1, h2⟩ := seen_ofₕ S hc hl h (by linarith) hj hV hX
  obtain ⟨h2, h2'⟩ := h2 f₃ (S.mem.2 (.inr (.inr rfl)))
  rw [abs_le] at h1
  rw [u4, rank2ₕ, row_3, h3] at h2 h2'
  have eY : 0 - v = Y := by
    rcases h2 with h4 | h4 | h4
    · exact h4
    · linarith [h1.1, h1.2]
    · rw [sg₃₃ S] at h4
      linarith [(pt_inj S h4).1]
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all l
    obtain ⟨C, D, t, hCD, t0, t1, e1, e2⟩ := ray_pointₕ S hc hl h (by linarith) u1 nj hV (hX.2.2 b hl.1 _ hcS hl.2)
    have hD : C ^ 2 + D ^ 2 = 1 / 9 := by
      rcases hCD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [n2, q4, by linarith]
    have e3 : q₀ = t * D := by linear_combination e2 + eY
    have e4 : q₀ ^ 2 = 1 / 18 := by unfold q₀; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have e5 : u ^ 2 + q₀ ^ 2 = t ^ 2 * (1 / 9) := by rw [← hD, e1]; nth_rewrite 1 [e3]; ring
    nlinarith
  · linarith [h2' hX]

theorem sameLast_parked (K : SameLastCall C D a d) {R : ℝ × ℝ} {h₄ h₅ h₆ : ℝ} {κ : Fin 8 → Fin 3} (k : κ 1 = 0) : Servedₕ κ 0 (st (sameLast_park C) R 0 0 0 h₄ h₅ h₆) (-(7 / 2)) 0 1 2 3 := by
  have p0 : 0 < c₂ := K.pos.trans K.col.2
  refine ⟨1, C / c₂, (div_pos K.pos p0).le, (div_le_one p0).2 K.col.2.le, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h (by decide), .inl rfl, .inl rfl, .inl rfl⟩
  rw [k, rank0ₕ, (sg₁₃ sideL).1, way_at, div_mul_cancel₀ _ p0.ne', zero_sub]
  rfl

theorem sameLast_g1 (K : SameLastCall C D a d) : Destₕ (st (sameLast_park C) (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) 7 (pt (7 / 2) c₁ (-8)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (sameLast_park C) (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL K.cell, endR in_c.1⟩
  exact (look_breakₕ sideR hc (near_st (near_L K.near) (near_R near_c.1) hc) (by linarith) rfl fun v W hV => blind_farₕ sideR hc (sideR.leads hc) rfl (.inl rfl) rfl (.inr rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by norm_num, by norm_num⟩

theorem sameLast_g3 (K : SameLastCall C D a d) : Destₕ (st (sameLast_park C) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) 6 (5 / 2, -(7 / 2)) := by
  have hc : Cells (st (sameLast_park C) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL K.cell, endR in_c.1⟩
  have T := post_mkₕ (κ := Function.update hueₕ 6 2) hc ⟨1, 3, by decide, by decide, by decide⟩ (sameLast_parked K (by decide)) (fit_1ₕ sideR (by decide) from0 rfl rfl rfl)
  have h := look_callₕ sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) (from0.trans (sg₁₃ sideR).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem sameLast_g5 (K : SameLastCall C D a d) : Destₕ (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) 0 (pt (-(7 / 2)) C (-8)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL K.cell, endR in_c.1⟩
  exact (look_breakₕ sideL hc (near_st (near_L K.near) (near_R near_c.1) hc) K.pos rfl fun v W hV => blind_farₕ sideR hc (sideR.leads hc) rfl (.inr (.inr rfl)) rfl (.inl rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by linarith [K.depth.2.2], by linarith [K.depth.1]⟩

theorem sameLast_g7 (K : SameLastCall C D a d) : Destₕ (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) 7 (pt (7 / 2) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL K.cell, endR in_c.1⟩
  exact (look_breakₕ sideR hc (near_st (near_L K.near) (near_R near_c.1) hc) (by linarith) rfl fun v W hV => blind_farₕ sideR hc (sideR.leads hc) rfl (.inr (.inr rfl)) rfl (.inr rfl) hV).2 ⟨6, fol8.2 (by decide), by show -(3 / 2) + 3 / 4 < -q₀; linarith⟩

theorem sameLast_g9 (K : SameLastCall C D a d) : Destₕ (st (sameLast_park C) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) 5 (3 / 2, -(7 / 2)) := by
  have hc : Cells (st (sameLast_park C) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL K.cell, endR in_c.2.1⟩
  have T := post_mkₕ (κ := Function.update hueₕ 5 2) hc ⟨1, 3, by decide, by decide, by decide⟩ (sameLast_parked K (by decide)) (fit_2ₕ sideR (by decide) (by decide) from0 low0 rfl rfl)
  have h := look_callₕ sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) (from0.trans (sg₂₃ sideR).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem sameLast_g12 (K : SameLastCall C D a d) : Destₕ (st (sameLast_park C) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2))) 7 (pt (7 / 2) s₁ (-c₁)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (sameLast_park C) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL K.cell, endR in_c.2.2.2⟩
  have T := post_mkₕ (κ := hueₕ) hc ⟨1, 3, by decide, by decide, by decide⟩ (sameLast_parked K (by decide)) (fit_waitₕ sideR (by decide) (by decide) (by decide) from0 low0 low1 rfl)
  have h := look_rayₕ sideR T (s := q₀ / c₁) (div_pos (by linarith) (by linarith)) (by rw [div_mul_cancel₀ _ (by linarith : c₁ ≠ 0)]; exact from0) low0 low1 rfl
  rw [zero_sub] at h
  exact h

theorem sameLast_g14 (K : SameLastCall C D a d) : Destₕ (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2))) 4 (1 / 2, -(7 / 2)) := by
  have hc : Cells (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL K.cell, endR in_c.2.2.1⟩
  have T := post_mkₕ (κ := hueₕ) hc ⟨1, 3, by decide, by decide, by decide⟩ (sameLast_parked K (by decide)) (fit_3ₕ sideR (by decide) (by decide) (by decide) from0 low0 low1 (.inl rfl))
  have h := look_callₕ sideR T (fun _ _ => rfl) (sideR.mem.2 (by decide)) (from0.trans (sg₃₃ sideR).symm) rfl
  rw [zero_sub] at h
  exact h

theorem sameLast_g16 (K : SameLastCall C D a d) : Destₕ (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 7 BR := by
  have hc : Cells (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL K.cell, endR in_c.2.2.1⟩
  have T := post_mkₕ (κ := hueₕ) hc ⟨1, 3, by decide, by decide, by decide⟩ (sameLast_parked K (by decide)) (fit_3ₕ sideR (by decide) (by decide) (by decide) from0 low0 low1 (.inr low2))
  refine look_returnₕ sideR T from0 low0 low1 low2 ⟨1, foll_of five8 hc (fol8.2 (by decide)), ?_⟩
  rw [(rowsₕ sideL).1]; show (0 : ℝ) ≠ _; norm_num

/-- **The call of follower `1`**: it takes the colour `a` for its own and gets the target `d`. -/
theorem sameLast_g19 (K : SameLastCall C D a d) : Destₕ (st (pt (-(7 / 2)) C (-D)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 1 (-(5 / 2), d) := fun Q s hQ hG => by
  have hc : Cells (st (pt (-(7 / 2)) C (-D)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL K.cell, ends_BR⟩
  have hκ : ∀ j, j ≠ 1 → Function.update hueₕ 1 a j = hueₕ j := fun j hj => Function.update_of_ne hj _ _
  have T := post_mkₕ (κ := Function.update hueₕ 1 a) (X := 0) hc ⟨3, 5, by decide, by decide, by rw [hκ 3 (by decide), hκ 5 (by decide)]; decide⟩
    ⟨1, 1, zero_le_one, le_rfl, .inl rfl, by rw [Function.update_self, K.sig, way_at, one_mul, one_mul, zero_sub]; rfl, fun h => absurd rfl h, fun h => absurd h (by decide), .inl rfl, .inl rfl, .inl rfl⟩
    (doneₕ (by rw [hκ 6 (by decide)]; decide) (by rw [hκ 5 (by decide)]; decide) (by rw [hκ 4 (by decide)]; decide))
  have H : SevenPoor.Called (Equiv.refl _) hueₕ (st (pt (-(7 / 2)) C (-D)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (-(7 / 2)) 1 0 (rk (palette hueₕ) a) := by
    refine ⟨sideL.base, sideL.mem.2 (.inl rfl), K.rank.1, by rw [cardₕ]; exact K.rank.2, ⟨0, sideL.leads hc, by rw [cardₕ, K.sig, zero_sub]; rfl⟩, fun g hg hb => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, h5⟩ := T.lead (-(7 / 2)) sideL.base
    have := h5 g hb
    rw [hκ g hg] at this
    exact this
  have e0 : (st (pt (-(7 / 2)) C (-D)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)) 1).2 = 0 := rfl
  rw [called_step five8 odd8 hc H (by rw [K.row, e0]; linarith [K.low]) e0.le hQ (T.gate five8 odd8 hκ hQ) hG, K.row, e0]
  exact Prod.ext rfl (by simp only; ring)

theorem sameLast_g22 (K : SameLastCall C D a d) : Destₕ (st (pt (-(7 / 2)) C (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 0 (pt (-(7 / 2)) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (pt (-(7 / 2)) C (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL K.cell, ends_BR⟩
  exact (look_breakₕ sideL hc (near_st (near_L K.near) near_BR hc) K.pos rfl fun v W hV => sameLast_blind sideL hc (sideL.leads hc) rfl K.col.1 K.near.2 rfl (.inl rfl) hV).2 ⟨1, fol8.2 (by decide), by show -(3 / 2) + 3 / 4 < -q₀; linarith⟩

/-! ## 4. The run up to the last step -/

/-- The start: all robots idle, the left leader on the ray of follower `1`, the right one above the followers. -/
abbrev sameLastFirst (C : ℝ) : Fin 8 → ℝ × ℝ := st (sameLast_park C) (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0

theorem SameLastCall.cells (K : SameLastCall C D a d) : Cells (sameLastFirst C) (Equiv.refl _) := cells_st ⟨endL K.cell, endR in_c.1⟩

section chain

variable {δ : ℝ} {y' x' : Fin 8 → ℝ × ℝ} {z g : ℝ × ℝ} {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ} {h₀ : Cells (sameLastFirst C) (Equiv.refl _)}

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `SameLastNow`. -/
def SameLastComes (h₀ : Cells (sameLastFirst C) (Equiv.refl _)) (δ d : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst C) h₀) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, SameLastNow d (vis (r.state s))) ∧ Norm hueₕ (r.state N) x y

theorem SameLastComes.move {y : Fin 8 → ℝ × ℝ} {p g : ℝ × ℝ} (a : SameLastComes h₀ δ d x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z)
    (hx' : Function.update x i z = x') (hc : Cells x' (Equiv.refl _)) (h1 : SameLastNow d (x', y)) : SameLastComes h₀ δ d x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : SameLastNow d (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := SameLastNow d) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem SameLastComes.look {y y' : Fin 8 → ℝ × ℝ} {p : ℝ × ℝ} (a : SameLastComes h₀ δ d x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Destₕ x i g) (hcd : FCol 8 (i : ℕ) g.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : SameLastNow d (x, y')) : SameLastComes h₀ δ d x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : SameLastNow d (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := SameLastNow d) odd8 hues_threeₕ g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem sameLast_one (hL : InL L) (hy : y = 1 / 2 ∨ y = -s₁) : SameLastNow d (st L (pt (7 / 2) c₁ y) h₁ h₂ h₃ 0 h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' h₆') := .inl ⟨.one hL hy, hL⟩

theorem sameLast_in (hL : InL L) (hu : 0 < u ∧ u < 1 / 3) (hv : -(2 / 3) ≤ v) (h5 : -3 ≤ h₅) (h6 : -2 ≤ h₆) :
    SameLastNow d (st L (pt (7 / 2) u v) h₁ h₂ h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' (-(7 / 2))) := .inl ⟨now_inₕ hL hu hv h5 h6, hL⟩

theorem sameLast_on (hL : InL L) (h5 : -3 ≤ h₅) (h6 : -2 ≤ h₆) : SameLastNow d (st L BR h₁ h₂ h₃ h₄ h₅ h₆, st L' BR h₁' h₂' h₃' h₄' h₅' (-(7 / 2))) := .inl ⟨now_onₕ hL h5 h6, hL⟩

theorem SameLastComes.zero (K : SameLastCall C D a d) (h₀ : Cells (sameLastFirst C) (Equiv.refl _)) (δ : ℝ) : SameLastComes h₀ δ d (sameLastFirst C) (sameLastFirst C) := by
  obtain ⟨r, g, m⟩ := init five8 each_twiceₕ δ (sameLastFirst C) h₀
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact sameLast_one (inL_pt K.pos K.near.2) (.inl rfl), m⟩

/-- **The right half**, as in task 7909: the right leader calls `6` and `5` wrongly for rank `3` on its way, then `4` truly, and goes home. -/
theorem sameLast_half (K : SameLastCall C D a d) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : SameLastComes h₀ δ d (st (sameLast_park C) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
    (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := K.low
  have a0 := SameLastComes.zero K h₀ δ
  have a1 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0)
      (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a0.look 7 st_ends.2 st_ends.2 (sameLast_g1 K) (cell_r (endR in_c.1)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_one (inL_pt (by linarith) (by linarith)) (.inl rfl))
  have a2 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a1.move 7 st_ends.2 st_ends.2 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_one (inL_pt (by linarith) (by linarith)) (.inr rfl))
  have a3 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a2.look 6 st_foll.2.2.2 st_foll.2.2.2 (sameLast_g3 K) (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a4 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a5 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 (sameLast_g5 K) (cell_l (endL K.cell)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a6 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a5.move 6 st_foll.2.2.2 st_foll.2.2.2 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a7 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a6.look 7 st_ends.2 st_ends.2 (sameLast_g7 K) (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a8 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a7.move 7 st_ends.2 st_ends.2 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a9 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a8.look 5 st_foll.2.2.1 st_foll.2.2.1 (sameLast_g9 K) (cell_5 _) (full' δ _ _) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a10 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a9.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a11 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a10.move 5 st_foll.2.2.1 st_foll.2.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a12 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a11.look 7 st_ends.2 st_ends.2 (sameLast_g12 K) (cell_r (endR in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a13 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a12.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a14 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a13.look 4 st_foll.2.1 st_foll.2.1 (sameLast_g14 K) (cell_4 _) (full' δ _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a15 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a14.move 4 st_foll.2.1 st_foll.2.1 (full _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a16 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a15.look 7 st_ends.2 st_ends.2 (sameLast_g16 K) (cell_r (ends_B.2)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a17 : SameLastComes h₀ δ d (st (sameLast_park C) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a16.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  exact a17

/-- **The left half**: the left leader calls `1` for the colour `a`, `2` wrongly for rank `3`, then `3` truly, and goes home.  Followers `1` and `2` stop on their rows. -/
theorem sameLast_home (K : SameLastCall C D a d) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : SameLastComes h₀ δ d sameLastPlace (sameLastTarget d) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := K.low
  have a0 := sameLast_half (h₀ := h₀) K hδ hδ'
  have a1 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-D)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a0.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a2 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-D)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a1.look 1 st_foll.1.1 st_foll.1.1 (sameLast_g19 K) (cell_1 _) (full' δ _ _) (upd (0, 0) _).2.1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a3 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a2.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a4 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a3.move 1 st_foll.1.1 st_foll.1.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a5 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 (sameLast_g22 K) (cell_l (endL ⟨le_rfl, by norm_num⟩)) (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a6 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a5.move 0 st_ends.1 st_ends.1 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a7 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a6.look 2 st_foll.1.2.1 st_foll.1.2.1 g24 (cell_2 _) (full' δ _ _) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a8 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a7.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a9 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a8.move 2 st_foll.1.2.1 st_foll.1.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a10 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a9.look 0 st_ends.1 st_ends.1 g27 (cell_l (endL in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a11 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a10.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a12 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR d (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a11.look 3 st_foll.1.2.2 st_foll.1.2.2 g29 (cell_3 _) (full' δ _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a13 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR d (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a12.move 3 st_foll.1.2.2 st_foll.1.2.2 (full _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a14 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st BL BR d (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a13.look 0 st_ends.1 st_ends.1 g31 (cell_l (ends_B.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  exact a14.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) (.inr rfl)

end chain

/-! ## 5. The look of the last step -/

theorem sameLast_cells : Cells sameLastPlace (Equiv.refl _) := cells_st ends_B

theorem sameLast_post : Post (Equiv.refl _) hueₕ hueₕ 0 sameLastPlace :=
  post_mkₕ sameLast_cells ⟨1, 3, by decide, by decide, by decide⟩
    (late_half (by decide) rfl rfl (by rw [show hueₕ 2 = 1 by decide, rank1ₕ, r2]; show (-(5 / 2) : ℝ) = _; norm_num) (by rw [show hueₕ 3 = 2 by decide, rank2ₕ, row_3]; show (-(7 / 2) : ℝ) = _; norm_num))
    (late_half (by decide) rfl rfl (by rw [show hueₕ 5 = 1 by decide, rank1ₕ, r2]; show (-(5 / 2) : ℝ) = _; norm_num) (by rw [show hueₕ 4 = 2 by decide, rank2ₕ, row_3]; show (-(7 / 2) : ℝ) = _; norm_num))

theorem sameLast_team : Team sameLastPlace hueₕ (Equiv.refl _) := sameLast_post.team five8 odd8 hues_threeₕ each_twiceₕ

theorem sameLast_lead {β : ℝ} {p : Fin 8} (hp : Leads sameLastPlace β p) : sameLastPlace p = (β, 0) ∧ hueₕ p = 2 := by
  rcases lead_or sameLast_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, by decide⟩

theorem sameLast_foll {j : Fin 8} : Foll 8 (sameLastPlace j).1 → j ≠ 0 ∧ j ≠ 7 := fun hf =>
  fol8.1 fun hb => sameLast_team.not_foll ((Settle.lead_iff five8 sameLast_cells).2 ⟨hb, rfl⟩) hf

theorem sameLast_inner {j : Fin 8} : Inner 8 (sameLastPlace j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 sameLast_cells).symm.trans fol8

/-- All followers are on the rows of their own colours. -/
theorem sameLast_rows (j : Fin 8) (hj : j ≠ 0 ∧ j ≠ 7) : (sameLastPlace j).2 = row 0 (rk (palette hueₕ) (hueₕ j)) := by
  have a0 : row 0 (rk (palette hueₕ) 0) = -(3 / 2) := by rw [rank0ₕ, r1]; norm_num
  have a1 : row 0 (rk (palette hueₕ) 1) = -(5 / 2) := by rw [rank1ₕ, r2]; norm_num
  have a2 : row 0 (rk (palette hueₕ) 2) = -(7 / 2) := by rw [rank2ₕ, row_3]; norm_num
  fin_cases j
  · exact absurd rfl hj.1
  · exact a0.symm
  · exact a1.symm
  · exact a2.symm
  · exact a2.symm
  · exact a1.symm
  · exact a0.symm
  · exact absurd rfl hj.2

theorem sameLast_hue : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → hueₕ j = 2 → j = 3 ∨ j = 4 := by decide

theorem sameLast_dist : (|(sameLastPlace 3).1 - -(7 / 2)| = 3 ∧ |(sameLastPlace 4).1 - -(7 / 2)| = 4) ∧ |(sameLastPlace 3).1 - 7 / 2| = 4 ∧ |(sameLastPlace 4).1 - 7 / 2| = 3 := by
  show (|(-(1 / 2) : ℝ) - -(7 / 2)| = 3 ∧ |(1 / 2 : ℝ) - -(7 / 2)| = 4) ∧ |(-(1 / 2) : ℝ) - 7 / 2| = 4 ∧ |(1 / 2 : ℝ) - 7 / 2| = 3
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [abs_of_pos (by norm_num)]; norm_num
  · rw [abs_of_pos (by norm_num)]; norm_num
  · rw [abs_of_neg (by norm_num)]; norm_num
  · rw [abs_of_neg (by norm_num)]; norm_num

/-- Follower `3` is the closest one of the colour `2` to the left base. -/
theorem sameLast_closest {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (h : hueₕ j = 2) : |(sameLastPlace 3).1 - -(7 / 2)| ≤ |(sameLastPlace j).1 - -(7 / 2)| := by
  rcases sameLast_hue hj h with rfl | rfl
  · exact le_rfl
  · rw [sameLast_dist.1.1, sameLast_dist.1.2]; norm_num

/-- **What follower `3` reads at the last step**: its own colour and the level `0`. -/
theorem sameLast_views : Views hueₕ sameLastPlace 3 2 0 := by
  have g : ∀ f, Foll 8 (sameLastPlace f).1 → gap hueₕ sameLastPlace 0 f = 0 := fun f hf => by
    unfold gap rowOf; rw [sameLast_rows f (sameLast_foll hf), sub_self]
  have o : (sameLastPlace 3).2 - row 0 (rk (palette hueₕ) 2) = 0 := by rw [sameLast_rows 3 (by decide), show hueₕ 3 = 2 by decide, sub_self]
  refine ⟨memₕ 2, fun f _ hf => ?_, ?_⟩
  · rw [g f hf, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
  · rw [o, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩

/-- **The last signal of follower `3`**: `1/4` below its row, by the rules. -/
theorem sameLast_step {Q : GridView 3} (hQ : Sight (lower (sameLastPlace 3).2 sameLastPlace) hueₕ 3 Q) : GridStep 1 8 (palette hueₕ) Q (sameLastPlace 3).1 ((sameLastPlace 3).1, -(1 / 4)) := by
  have hc := sameLast_cells
  have tm := sameLast_team
  have h3 : (sameLastPlace 3).2 = -(7 / 2) := rfl
  have F3 : Fol (Equiv.refl (Fin 8)) 3 := fol8.2 (by decide)
  have hf3 : Foll 8 (sameLastPlace 3).1 := foll_of five8 hc F3
  have hv := view_pts hQ
  have o0 : ∀ {b j}, Leads sameLastPlace b j → offs b (sameLastPlace j).1 = 0 := fun hl => by rw [(sameLast_lead hl).1, offs_base (ne_zero five8 odd8 hl.1)]
  have c1 : ¬ ∃ H, HomeAt 8 (pts Q (sameLastPlace 3).1) H := fun ⟨H, h⟩ => by
    obtain ⟨b, l, hl, hne⟩ := ((homeAt_iff hv).1 h).2.2
    exact hne (by rw [(sameLast_lead hl).1])
  have c2 : ¬ ∃ h, WaitAt 8 (pts Q (sameLastPlace 3).1) h := fun ⟨H, h⟩ => by
    have := (((waitAt_iff hv).1 h).1 _ _ (sideR.leads hc)).1
    rw [o0 (sideR.leads hc)] at this; norm_num at this
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact tm.lead_near (show Leads sameLastPlace b' j from ⟨hb', hw⟩)
  obtain ⟨W, hW⟩ : ∃ W, W = insert (((sameLastPlace 3).1, (0 : ℝ)), (2 : Fin 3)) Q := ⟨_, rfl⟩
  have hI : ∀ q, q ∈ W ↔ ∃ j, q = (((sameLastPlace j).1, (sameLastPlace j).2 - (-(7 / 2))), hueₕ j) := fun q => by
    rw [hW, Finset.mem_insert, hQ q]
    have own : (((sameLastPlace 3).1, (0 : ℝ)), (2 : Fin 3)) = (((sameLastPlace 3).1, (sameLastPlace 3).2 - (-(7 / 2))), hueₕ 3) := Prod.ext (Prod.ext rfl (by rw [h3, sub_self])) (show hueₕ 3 = 2 by decide).symm
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      exacts [⟨3, own⟩, ⟨j, rfl⟩]
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 3
      · subst hj; exact .inl own.symm
      · exact .inr ⟨j, hj, rfl⟩
  have m : ∀ j, (((sameLastPlace j).1, (sameLastPlace j).2 - (-(7 / 2))), hueₕ j) ∈ W := fun j => (hI _).2 ⟨j, rfl⟩
  have hr : ∀ q ∈ W, Foll 8 q.1.1 → off (palette hueₕ) (7 / 2) q = 0 := fun q hq hf => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    have h := sameLast_rows j (sameLast_foll hf)
    unfold row at h
    unfold off row
    simp only
    rw [h]; ring
  have R := read_ofₕ hr ⟨_, m 3, hf3⟩
  have leads : ∀ {b l}, Base 8 b → l ∈ W → Near l.1.1 b → l.1 = (b, 7 / 2) ∧ l.2 = 2 := by
    intro b l hb hl hn
    obtain ⟨j, rfl⟩ := (hI l).1 hl
    have hl : Leads sameLastPlace b j := ⟨hb, wide_of_near hn⟩
    have h2 := sameLast_lead hl
    exact ⟨by rw [h2.1]; exact Prod.ext rfl (by show (0 : ℝ) - -(7 / 2) = 7 / 2; ring), h2.2⟩
  have need : Needs 8 (palette hueₕ) W (7 / 2) (sameLastPlace 3).1 2 (-(7 / 2)) := by
    refine ⟨baseL, fun q hq hf hcol => ?_, _, m 0, rfl, (show hueₕ 0 = 2 by decide), ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      exact sameLast_closest (sameLast_foll hf) hcol
    · rw [rank2ₕ, row_3]; show (0 : ℝ) - -(7 / 2) ≠ (7 / 2 - 7 / 2 : ℝ); intro h; linarith
  have own : Own (-(7 / 2)) (sameLastPlace 3).1 := by show (0 : ℝ) ≤ -(1 / 2) * (-(7 / 2)); norm_num
  have rep : Reply 8 (palette hueₕ) W (sameLastPlace 3).1 2 (7 / 2) ((sameLastPlace 3).1, -(1 / 4)) := by
    refine .inr ⟨fun h => h.2 R.2, .inl ⟨⟨⟨_, need⟩, ?_⟩, .inl ⟨⟨fun b hb l hl hn => ?_, fun q hq hf _ => sub_eq_zero.1 (hr q hq hf)⟩,
      .inl ⟨⟨_, need, own⟩, ?_⟩⟩⟩⟩
    · rintro ⟨b, hb, l, hl, hn, hlt, -⟩
      rw [(leads hb hl hn).2] at hlt
      exact lt_irrefl _ hlt
    · rw [(leads hb hl hn).1]; exact ⟨rfl, .inl rfl⟩
    · rw [rank2ₕ, row_3]; norm_num
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨(fol_iff five8 hc).1 F3, .inl ⟨sameLast_post.gate five8 odd8 (fun _ _ => rfl) hQ, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hT]
    rintro ⟨t', b, hb, l, hl, hn, Ξ, k, ⟨hs, k1, k2, ho, -⟩, -⟩
    rw [(leads hb (by rw [hW]; exact Finset.mem_insert_of_mem hl) hn).1] at hs
    have h1 := (sig_point (Ξ := Ξ) five8 odd8 hb (tm.onCol hf3) ho hf3 k1 k2).1
    have h2 := congrArg Prod.fst hs
    have h2 : b = (sig 8 (palette hueₕ).card b Ξ (sameLastPlace 3).1 k).1 := h2
    rw [← h2, offs_base (ne_zero five8 odd8 hb)] at h1
    exact lt_irrefl _ h1
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    exact hne (congrArg Prod.fst (sameLast_lead (show Leads sameLastPlace b j from ⟨hb, hw⟩)).1)
  · rw [hT]; exact ⟨2, memₕ 2, _, hW ▸ R.1⟩
  · rw [hT]; exact ⟨2, memₕ 2, 7 / 2, hW ▸ R.1, hW ▸ rep⟩

/-- **The look of the last step.** -/
theorem sameLast_look : Destₕ sameLastPlace 3 (-(1 / 2), -(15 / 4)) := by
  obtain ⟨d, h1, ⟨Q, -, -, -, -, hQ, -⟩⟩ := dest_turnₕ sameLast_cells 3
  have h2 := h1 Q _ hQ (sameLast_step hQ)
  have h3 : ((sameLastPlace 3).1, -(1 / 4) + (sameLastPlace 3).2) = ((-(1 / 2) : ℝ), (-(15 / 4) : ℝ)) := by
    show ((-(1 / 2) : ℝ), -(1 / 4) + (-(7 / 2) : ℝ)) = _
    norm_num
  rw [← h2, h3] at h1
  exact h1

/-! ## 6. The state of the last step is the first case -/

theorem sameLast_targets (hd : d < -(3 / 2)) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (h : j ≠ 3 ∧ j ≠ 4) :
    (sameLastTarget d j).2 < (sameLastPlace j).2 ∧ (sameLastTarget d j).2 = (if j = 1 then d else -(7 / 2)) := by
  fin_cases j
  · exact absurd rfl hj.1
  · exact ⟨hd, rfl⟩
  · exact ⟨by show (-(7 / 2) : ℝ) < -(5 / 2); norm_num, rfl⟩
  · exact absurd rfl h.1
  · exact absurd rfl h.2
  · exact ⟨by show (-(7 / 2) : ℝ) < -(5 / 2); norm_num, rfl⟩
  · exact ⟨by show (-(7 / 2) : ℝ) < -(3 / 2); norm_num, rfl⟩
  · exact absurd rfl hj.2

theorem sameLast_still : sameLastTarget d 3 = sameLastPlace 3 ∧ sameLastTarget d 4 = sameLastPlace 4 := by
  unfold sameLastTarget sameLastPlace
  exact ⟨by rw [st_foll.1.2.2, st_foll.1.2.2], by rw [st_foll.2.1, st_foll.2.1]⟩

theorem sameLast_halfL {j : Fin 8} (h : j ∈ halfOf sameLastPlace (-(7 / 2))) : j = 1 ∨ j = 2 ∨ j = 3 := by
  obtain ⟨h1, h2⟩ := mem_half.1 h
  exact sideL.mem.1 (in_of sideL sameLast_cells (sideL.leads sameLast_cells) (by show Near (-(7 / 2) : ℝ) _; unfold Near; norm_num) h1 h2)

theorem sameLast_halfR {j : Fin 8} (h : j ∈ halfOf sameLastPlace (7 / 2)) : j = 6 ∨ j = 5 ∨ j = 4 := by
  obtain ⟨h1, h2⟩ := mem_half.1 h
  exact sideR.mem.1 (in_of sideR sameLast_cells (sideR.leads sameLast_cells) (by show Near (7 / 2 : ℝ) _; unfold Near; norm_num) h1 h2)

theorem sameLast_mem (S : Side b l f₁ f₂ f₃) {j : Fin 8} (h : j = f₁ ∨ j = f₂ ∨ j = f₃) : j ∈ halfOf sameLastPlace b := mem_half.2 (at_f sameLast_cells (S.mem.2 h))

section state

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t : ℕ}

/-- Only `3` and `4` have their targets near their rows. -/
theorem sameLast_off (hd : d ≤ -(5 / 2)) (ex : plc r 1 0 t = sameLastPlace) (ey : tgt r 1 0 t = sameLastTarget d) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (h : j ∉ offRows r 1 0 0 t) : j = 3 ∨ j = 4 := by
  by_contra hh
  push Not at hh
  refine h ((mem_off (w := (SevenNotRich.team five8 hueₕ each_twiceₕ x₀ h₀)) (i := j)).2 ⟨by rw [ex]; exact sameLast_inner.2 hj, ?_⟩)
  show 1 / 4 < |(tgt r 1 0 t j).2 - rowOf hueₕ 0 j|
  rw [ey, show rowOf hueₕ 0 j = (sameLastPlace j).2 from (sameLast_rows j hj).symm, lt_abs]
  right
  fin_cases j
  · exact absurd rfl hj.1
  · show (1 / 4 : ℝ) < -(d - -(3 / 2)); linarith
  · show (1 / 4 : ℝ) < -(-(7 / 2) - -(5 / 2)); norm_num
  · exact absurd rfl hh.1
  · exact absurd rfl hh.2
  · show (1 / 4 : ℝ) < -(-(7 / 2) - -(5 / 2)); norm_num
  · show (1 / 4 : ℝ) < -(-(7 / 2) - -(3 / 2)); norm_num
  · exact absurd rfl hj.2

theorem sameLast_firsts (hd : d ≤ -(5 / 2)) (ex : plc r 1 0 t = sameLastPlace) (ey : tgt r 1 0 t = sameLastTarget d) {k : Fin 8} (hk : k = 3 ∨ k = 4) :
    SevenLastPending.First (offRows r 1 0 0 t) hueₕ (plc r 1 0 t) k := by
  rw [ex]
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := sameLast_dist
  rcases hk with rfl | rfl
  · refine ⟨-(7 / 2), 0, sideL.leads sameLast_cells, (by decide : hueₕ 0 = hueₕ 3), fun j hj hf _ => ?_⟩
    rcases sameLast_off hd ex ey (sameLast_foll hf) hj with rfl | rfl
    · exact le_rfl
    · rw [d1, d2]; norm_num
  · refine ⟨7 / 2, 7, sideR.leads sameLast_cells, (by decide : hueₕ 7 = hueₕ 4), fun j hj hf _ => ?_⟩
    rcases sameLast_off hd ex ey (sameLast_foll hf) hj with rfl | rfl
    · rw [d3, d4]; norm_num
    · exact le_rfl

theorem sameLast_C1 (hd : d ≤ -(5 / 2)) (ex : plc r 1 0 t = sameLastPlace) (ey : tgt r 1 0 t = sameLastTarget d) : C1 r 1 0 0 t := by
  rintro ⟨k, j, h1, h2, -, h3, -⟩
  have h2 : Inner 8 (plc r 1 0 t k).1 := h2
  rw [ex] at h2
  exact h3 (sameLast_firsts hd ex ey (sameLast_off hd ex ey (sameLast_inner.1 h2) h1))

/-- **The state is `HomeState`, in its first case**, with `g = 3` and `f = 4`. -/
theorem sameLast_state (hd : d ≤ -(5 / 2)) (ex : plc r 1 0 t = sameLastPlace) (ey : tgt r 1 0 t = sameLastTarget d) :
    HomeState r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t := by
  have hF : ∀ {j : Fin 8}, Foll 8 (plc r 1 0 t j).1 → j ≠ 0 ∧ j ≠ 7 := fun h => sameLast_foll (by rw [← ex]; exact h)
  have rows : ∀ {k : Fin 8}, k ≠ 0 ∧ k ≠ 7 → (plc r 1 0 t k).2 = rowOf hueₕ 0 k := fun {k} hk => by rw [ex]; exact sameLast_rows k hk
  have old : ∀ {k : Fin 8}, k ≠ 0 ∧ k ≠ 7 → k ≠ 3 → k ≠ 4 → (tgt r 1 0 t k).2 < (plc r 1 0 t k).2 := fun h1 h2 h3 => by
    rw [ex, ey]; exact (sameLast_targets (by linarith) h1 ⟨h2, h3⟩).1
  have near : far sameLastPlace (-(7 / 2)) 1 < far sameLastPlace (-(7 / 2)) 3 ∧ far sameLastPlace (7 / 2) 6 < far sameLastPlace (7 / 2) 4 := by
    show |(-(5 / 2) : ℝ) - -(7 / 2)| < |(-(1 / 2) : ℝ) - -(7 / 2)| ∧ |(5 / 2 : ℝ) - 7 / 2| < |(1 / 2 : ℝ) - 7 / 2|
    constructor
    · rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
    · rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
  have r3 := rows (k := 3) ⟨(by decide : (3 : Fin 8) ≠ 0), (by decide : (3 : Fin 8) ≠ 7)⟩
  have still4 : tgt r 1 0 t (4 : Fin 8) = plc r 1 0 t (4 : Fin 8) := by rw [ex, ey]; exact sameLast_still.2
  refine ⟨by rw [ex]; exact sameLast_mem sideL (.inr (.inr rfl)), by show (2 : Fin 3) = hueₕ 0; decide, fun k _ hf hc => by rw [ex]; exact sameLast_closest (hF hf) hc, ?_, fun k hk _ => rows (hF (mem_half.1 hk).1),
    fun k hk => .inl (rows (hF (mem_half.1 hk).1)), fun k k3 hf h => ?_, fun k k3 hf h => ?_, ⟨(4 : Fin 8), by rw [ex]; exact sameLast_mem sideR (.inr (.inr rfl)), still4, (6 : Fin 8), by rw [ex]; exact sameLast_mem sideR (.inl rfl), by rw [ex]; exact near.2⟩,
    .inl ⟨by show (2 : Fin 3) = hueₕ 3; decide, r3, ⟨(1 : Fin 8), by rw [ex]; exact sameLast_mem sideL (.inl rfl), by rw [ex]; exact near.1⟩, (4 : Fin 8), by rw [ex]; exact sameLast_mem sideR (.inr (.inr rfl)), by show hueₕ 4 = hueₕ 7; decide, still4, fun k k3 k4 hf h => ?_⟩⟩
  · have r3 : (plc r 1 0 t 3).2 = row 0 (rk (palette hueₕ) 2) := r3
    show -(1 / 4) ≤ (plc r 1 0 t 3).2 - row 0 (rk (palette hueₕ) 2) ∧ (plc r 1 0 t 3).2 ≤ row 0 (rk (palette hueₕ) 2)
    rw [r3, sub_self]; norm_num
  · refine sameLast_firsts hd ex ey (.inr ?_)
    by_contra k4
    exact (old (hF hf) k3 k4).ne (congrArg Prod.snd h)
  · exact old (hF hf) k3 fun k4 => h (by rw [k4]; exact still4)
  · exact (old (hF hf) k3 k4).ne (congrArg Prod.snd h)

theorem sameLast_floors (hd : -(7 / 2) ≤ d ∧ d ≤ -(5 / 2)) (ex : plc r 1 0 t = sameLastPlace) (ey : tgt r 1 0 t = sameLastTarget d) : Floors r 1 0 (-(7 / 2)) (7 / 2) (3 : Fin 8) (2 : Fin 3) 0 t := by
  intro q q3 hf old _
  have hq : (q : Fin 8) ≠ 0 ∧ (q : Fin 8) ≠ 7 := sameLast_foll (by rw [← ex]; exact hf)
  have q4 : (q : Fin 8) ≠ 4 := fun e => old (by subst e; rw [ex, ey]; exact sameLast_still.2)
  obtain ⟨h1, h2⟩ := sameLast_targets (d := d) (by linarith [hd.2]) hq ⟨q3, q4⟩
  show 0 - ((((palette hueₕ).card : ℕ) : ℝ) + 17 / 12) ≤ (tgt r 1 0 t q).2 ∧ (tgt r 1 0 t q).2 < (plc r 1 0 t q).2
  rw [ex, ey, cardₕ]
  refine ⟨?_, h1⟩
  rw [h2]
  split_ifs <;> push_cast <;> linarith [hd.1]

/-- **`SameLast` holds**, with `v = 0`, if follower `1` has the target `-7/2` too. -/
theorem sameLast_holds (ex : plc r 1 0 t = sameLastPlace) (ey : tgt r 1 0 t = sameLastTarget (-(7 / 2))) : SameLast r 1 0 (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t := by
  have e1 : row 0 (rk (palette hueₕ) 2) = -(7 / 2) := by rw [rank2ₕ, row_3]; norm_num
  refine ⟨?_, 0, le_rfl, (0 : Fin 8), fun q _ hq => ?_⟩
  · show ∀ i : Fin 8, hueₕ i ≠ 2 → rk (palette hueₕ) (hueₕ i) < rk (palette hueₕ) 2
    intro i hi
    obtain h | h : hueₕ i = 0 ∨ hueₕ i = 1 := by revert i; decide
    · rw [h, rank0ₕ, rank2ₕ]; norm_num
    · rw [h, rank1ₕ, rank2ₕ]; norm_num
  have hq : (q : Fin 8) ≠ 0 ∧ (q : Fin 8) ≠ 7 := sameLast_inner.1 (by rw [← ex]; exact hq)
  have h1 : (tgt r 1 0 t q).2 = -(7 / 2) ∧ -(7 / 2) ≤ (plc r 1 0 t q).2 := by
    rw [ex, ey]
    show (sameLastTarget (-(7 / 2)) (q : Fin 8)).2 = -(7 / 2) ∧ -(7 / 2) ≤ (sameLastPlace (q : Fin 8)).2
    generalize (q : Fin 8) = j at hq
    fin_cases j
    · exact absurd rfl hq.1
    · exact ⟨rfl, by show (-(7 / 2) : ℝ) ≤ -(3 / 2); norm_num⟩
    · exact ⟨rfl, by show (-(7 / 2) : ℝ) ≤ -(5 / 2); norm_num⟩
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨rfl, by show (-(7 / 2) : ℝ) ≤ -(5 / 2); norm_num⟩
    · exact ⟨rfl, by show (-(7 / 2) : ℝ) ≤ -(3 / 2); norm_num⟩
    · exact absurd rfl hq.2
  refine ⟨fun _ _ => rfl, fun _ => .inl ?_, fun _ => ?_⟩
  · show (tgt r 1 0 t q).2 ≤ row 0 (rk (palette hueₕ) 2) + 0 ∧ row 0 (rk (palette hueₕ) 2) + 0 ≤ (plc r 1 0 t q).2
    rw [e1, add_zero]; exact ⟨h1.1.le, h1.2⟩
  · show row 0 (rk (palette hueₕ) 2) - 11 / 12 ≤ (tgt r 1 0 t q).2
    rw [e1, h1.1]; norm_num

/-- **`SameMeets` of task 7985 fails**, for every `v` and every exception, if follower `1` has the target `-5/2`: this is over the row of the last colour. -/
theorem sameLast_fails (ex : plc r 1 0 t = sameLastPlace) (ey : tgt r 1 0 t = sameLastTarget (-(5 / 2))) : ¬ SameMeets r 1 0 (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t := by
  rintro ⟨v, v0, x, hx⟩
  have e1 : row 0 (rk (palette hueₕ) 2) = -(7 / 2) := by rw [rank2ₕ, row_3]; norm_num
  have h1 : (tgt r 1 0 t (1 : Fin 8)).2 = -(5 / 2) := by rw [ey]; rfl
  have h2 := (hx (1 : Fin 8) (by show (1 : Fin 8) ≠ 3; decide) (by rw [ex]; exact sameLast_inner.2 (by decide))).2 fun h => absurd (show hueₕ 1 = 2 from h.1) (by decide)
  rcases h2 with ⟨y, h3, h4, -⟩ | ⟨-, -, -, h4⟩
  · have h4 : (tgt r 1 0 t (1 : Fin 8)).2 ≤ y := h4
    have h3 : (y = row 0 (rk (palette hueₕ) 2) + v ∧ _) ∨ y = row 0 (rk (palette hueₕ) 2) + v - ((rk (palette hueₕ) (hueₕ 1) : ℝ) + 1 / 2) := h3
    rw [show hueₕ 1 = 0 by decide, rank0ₕ, e1] at h3
    rw [h1] at h4
    rcases h3 with ⟨h3, -⟩ | h3
    · linarith
    · push_cast at h3; linarith
  · have h4 : (tgt r 1 0 t (1 : Fin 8)).2 ≤ row 0 (rk (palette hueₕ) 2) + 1 / 4 := h4
    rw [h1, e1] at h4; norm_num at h4

end state

/-! ## 7. The runs -/

/-- **What both runs have**: an admitted run from idle robots in a frame, `RestRooted` at time `0`, in the class `HomeLed`, with three colours; the start is not over up to `t`, and the first last step is at `t`;
there the leaders are on their base columns with their targets, follower `3` is called, reads its own colour and the level `0`, C1 holds, and `HomeState` holds in its first case, with the floor; `d` is the target of follower `1`. -/
structure SameLastRun {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} (r : Run five8 each_twiceₕ δ x₀ h₀) (d : ℝ) (t : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (SevenNotRich.team five8 hueₕ each_twiceₕ x₀ h₀).1 r
  duo : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0
  frame : IsFrame 8 1 0 (Finset.univ.image (points x₀))
  idle : plc r 1 0 0 = x₀ ∧ tgt r 1 0 0 = x₀
  rest : RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0
  led : HomeLed r 1 0 (7 / 2) (-(7 / 2)) 7 0
  hues : (palette hueₕ).card = 3
  notOver : ∀ s ≤ t, ¬ Over r 1 0 s
  first : (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t
  at_t : plc r 1 0 t = sameLastPlace ∧ tgt r 1 0 t = sameLastTarget d
  home : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β
  call : SevenLooseCut.Called r 1 0 t (3 : Fin 8) ∧ tgt r 1 0 (t + 1) (3 : Fin 8) = (-(1 / 2), -(15 / 4)) ∧ Views hueₕ (plc r 1 0 t) 3 2 0
  state : C1 r 1 0 0 t ∧ HomeState r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t ∧ Floors r 1 0 (-(7 / 2)) (7 / 2) (3 : Fin 8) (2 : Fin 3) 0 t
  own : (2 : Fin 3) = hueₕ 3

/-- The run up to the last look. -/
theorem sameLast_to_last (K : SameLastCall C D a d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst C) K.cells) (N t : ℕ), SevenLooseRun.Good r ∧ t < N ∧ (∀ s ≤ t, SameLastNow d (vis (r.state s))) ∧
    r.Looks t 3 ∧ vis (r.state t) = (sameLastPlace, sameLastTarget d) ∧ (vis (r.state (t + 1))).2 3 = (-(1 / 2), -(15 / 4)) := by
  obtain ⟨r, N, g, ok, m⟩ := sameLast_home (h₀ := K.cells) K hδ hδ'
  obtain ⟨r', N', g', E, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 3) (d := (-(1 / 2), -(15 / 4))) odd8 hues_threeₕ g m sameLast_still.1 sameLast_look
    (cell_3 _) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd (0, 0) _).2.1.2.2 (cells_st ends_B) trivial trivial
  refine ⟨r', N', t, g', t2, fun s hs => ?_, hl, vt, by
    rw [vt']
    exact (st_foll (L := BL) (R := BR) (h₁ := d) (h₂ := -(7 / 2)) (h₃ := -(15 / 4)) (h₄ := -(7 / 2)) (h₅ := -(7 / 2)) (h₆ := -(7 / 2))).1.2.2⟩
  rcases le_total s N with h | h
  · rw [E.old s h]; exact ok s h
  · rw [hall s h hs]; exact .inr rfl

/-- **A run for every call of follower `1`.** -/
theorem sameLast_run (K : SameLastCall C D a d) (d0 : -(7 / 2) ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst C) K.cells) (t : ℕ), SameLastRun r d t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₀, N, t, g, htN, hO, hl, vt, vt'⟩ := sameLast_to_last K hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 hues_threeₕ hδ hr
  have hF := (framed_points five8 K.cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 3 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, SameLastNow d (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = sameLastPlace := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = sameLastTarget d := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) 3 = (-(1 / 2), -(15 / 4)) := (congrArg (fun q => q.2 3) (V (t + 1) htN)).trans vt'
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads sameLast_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or sameLast_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => sameLast_open (nw s h)
  have e0 : plc r 1 0 0 = sameLastFirst C := e0
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = sameLastFirst C := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => sameLast_no_last (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W : offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 ∧ offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show sameLastFirst C 7 = _ from st_ends.2, offs_pt sideR]; linarith, by rw [show sameLastFirst C 0 = _ from st_ends.1, offs_pt sideL]; linarith [K.pos]⟩
  have R := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W
  have home : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β := fun β p hp => by
    rw [xt] at hp ⊢
    rw [yt]
    rcases lead_or sameLast_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have C' : SevenLooseCut.Called r 1 0 t 3 := by
    refine ⟨by rw [xt]; exact sameLast_inner.2 (by decide : (3 : Fin 8) ≠ 0 ∧ (3 : Fin 8) ≠ 7), L, fun h => ?_⟩
    rw [zt, xt] at h
    have h : (-(15 / 4) : ℝ) = -(7 / 2) := congrArg Prod.snd h
    norm_num at h
  have hL : LastStep r 1 0 t := .inl ⟨3, C', fun β p hp => (home β p hp).1⟩
  have inn : ∀ {f : Fin 8}, f ≠ 0 ∧ f ≠ 7 → SevenLastManyEightCast.IsFol r 1 0 f := fun {f} hf => by
    show Inner 8 (plc r 1 0 0 f).1
    rw [e0]; exact (fol_iff five8 K.cells).1 (fol8.2 hf)
  have led : HomeLed r 1 0 (7 / 2) (-(7 / 2)) 7 0 := by
    refine ⟨⟨(4 : Fin 8), inn (by decide), ?_, by show hueₕ 4 = hueₕ 7; decide⟩, (3 : Fin 8), inn (by decide), ?_, by show hueₕ 3 = hueₕ 0; decide⟩
    · rw [e0]; show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num
    · rw [e0]; show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num
  exact ⟨r, t, hr, D, hF, ⟨e0, f0⟩, R, led, cardₕ, no, ⟨nl, hL⟩, ⟨xt, yt⟩, home, ⟨C', zt, by rw [xt]; exact sameLast_views⟩,
    ⟨sameLast_C1 K.low xt yt, sameLast_state K.low xt yt, sameLast_floors ⟨d0, K.low⟩ xt yt⟩, by decide⟩

section final

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t T : ℕ}

/-- In the first case `NextState` says nothing. -/
theorem SameLastRun.next (Z : SameLastRun r d t) : NextState r 1 0 (0 : Fin 8) (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t ∧ (hueₕ 0 = 2 ∧ hueₕ 7 = 2) :=
  ⟨fun h => absurd Z.own h, by decide⟩

/-- The run is in the residual `HomeFirstLeft` of task 7947 from the start to every `T ≥ t`. -/
theorem SameLastRun.left (Z : SameLastRun r d t) (hT : t ≤ T) : HomeFirstLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 T :=
  ⟨t, Nat.zero_le t, hT, Z.first.2, fun v _ h => Z.first.1 v h, Z.home, 3, 2, 0, Z.call.1, Z.call.2.2, Z.state.1, .inr ⟨Z.state.2.1, Z.state.2.2, Z.next.1, Z.next.2⟩⟩

/-- **`g`, `a` and `X` are unique**: the state of any residual of this kind is the one at `t`, with `g = 3`, `a = 2`, `X = 0`. -/
theorem SameLastRun.unique {Q : Fin 8 → Fin 8 → Fin 8 → Fin 3 → ℝ → ℕ → Prop} (Z : SameLastRun r d t) (h : HomeNextWith r 1 0 (7 / 2) (-(7 / 2)) 7 0 Q 0 T) : Q 0 7 3 2 0 t := by
  obtain ⟨t', -, -, h3, h4, -, g, a, X, h6, -, -, h9⟩ := h
  obtain rfl : t' = t := by
    rcases lt_trichotomy t' t with h | h | h
    exacts [absurd h3 (Z.first.1 t' h), h, absurd Z.first.2 (h4 t (Nat.zero_le t) h)]
  obtain rfl : g = (3 : Fin 8) := by
    have := h6.2.1.1.symm.trans Z.call.1.2.1.1
    injection this
  rcases h9 with ⟨S, -⟩ | ⟨S, -, hQ⟩
  · have h := S.half
    rw [Z.at_t.1] at h
    exact absurd (sameLast_halfR h) (by decide)
  · obtain rfl : a = (2 : Fin 3) := S.led.trans (show hueₕ 0 = 2 by decide)
    have h1 : (plc r 1 0 t' (1 : Fin 8)).2 = rowOf hueₕ X 1 := S.rows (1 : Fin 8) (by rw [Z.at_t.1]; exact sameLast_mem sideL (.inl rfl)) (by show (1 : Fin 8) ≠ 3; decide)
    rw [Z.at_t.1, show rowOf hueₕ X 1 = X - 3 / 2 from (rowsₕ sideL).1] at h1
    have h1 : (-(3 / 2) : ℝ) = X - 3 / 2 := h1
    obtain rfl : X = 0 := by linarith
    exact hQ

end final

/-- **An admitted run that reaches `SameLast`** (item 1). -/
theorem sameLast_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst c₁) sameLast_three.cells) (t : ℕ), SameLastRun r (-(7 / 2)) t ∧
    SameLast r 1 0 (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t ∧ NextLevel r 1 0 (0 : Fin 8) (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t ∧ ∀ T, t ≤ T → SameMeetsLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 T := by
  obtain ⟨r, t, Z⟩ := sameLast_run sameLast_three le_rfl hδ hδ'
  have M := sameLast_holds Z.at_t.1 Z.at_t.2
  have e1 : row 0 (rk (palette hueₕ) 2) = -(7 / 2) := by rw [rank2ₕ, row_3]; norm_num
  refine ⟨r, t, Z, M, ⟨Z.hues.ge, Z.next.2, fun q hq => ?_⟩, fun T hT =>
    ⟨t, Nat.zero_le t, hT, Z.first.2, fun v _ h => Z.first.1 v h, Z.home, 3, 2, 0, Z.call.1, Z.call.2.2, Z.state.1, .inr ⟨Z.state.2.1, Z.state.2.2, Z.next, fun _ => M⟩⟩⟩
  have hq : (q : Fin 8) ≠ 0 ∧ (q : Fin 8) ≠ 7 := sameLast_inner.1 (by rw [← Z.at_t.1]; exact hq)
  have h1 : (tgt r 1 0 t q).2 = row 0 (rk (palette hueₕ) 2) := by
    rw [Z.at_t.2, e1]
    show (sameLastTarget (-(7 / 2)) (q : Fin 8)).2 = -(7 / 2)
    generalize (q : Fin 8) = j at hq
    fin_cases j <;> first | rfl | exact absurd rfl hq.1 | exact absurd rfl hq.2
  exact ⟨fun ca => ⟨M.1 q ca, fun _ => h1⟩, fun _ _ => by show row 0 (rk (palette hueₕ) 2) - 1 / 4 ≤ (tgt r 1 0 t q).2; rw [h1]; linarith⟩

/-- **An admitted run that reaches a state taken out by task 7985** (item 3), and in this run the start is over at a later time. -/
theorem sameLast_taken {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst sameLast_c) sameLast_two.cells) (t : ℕ), SameLastRun r (-(5 / 2)) t ∧
    ¬ SameMeets r 1 0 (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t ∧ (∀ T, t ≤ T → HomeFirstLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 T) ∧
    (∀ T, ¬ HomeSameLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 T ∧ ¬ SameMeetsLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 T) ∧ ∃ u, t < u ∧ Over r 1 0 u := by
  obtain ⟨r, t, Z⟩ := sameLast_run sameLast_two (by norm_num) hδ hδ'
  have M := sameLast_fails Z.at_t.1 Z.at_t.2
  have no : ∀ T, ¬ HomeSameLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 T := fun T h => M ((Z.unique h).2 Z.own)
  refine ⟨r, t, Z, M, fun T hT => Z.left hT, fun T => ⟨no T, fun h => no T h.old⟩, ?_⟩
  obtain ⟨H, hH⟩ := homeNext_low r 1 0 7 0
  obtain ⟨N, hN⟩ := exists_nat_ge ((H + 1 + 6 * (palette hueₕ).card + 9 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨J, hJ⟩ := exists_nat_ge ((H + 1 + 8 * (palette hueₕ).card + 10) / (δ / 1))
  have h1 : 0 < δ / 1 := by simpa using hδ
  rw [div_le_iff₀ h1] at hN hJ
  obtain ⟨T, hE⟩ := epochs_exist Z.adm.2.1 (firstEpochs J N (SevenStartEnds.size δ (SevenNotRich.team five8 hueₕ each_twiceₕ (sameLastFirst sameLast_c) sameLast_two.cells).1)) t
  obtain ⟨u, -, h2⟩ := (homeSame_of_first Z.duo (by show 8 ≤ 8; norm_num) Z.frame hH hN hJ (Z.left le_rfl) hE).resolve_right (no t)
  exact ⟨u, not_le.1 fun h => Z.notOver u h h2, h2⟩

end SevenLastManyEightSameLast

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
