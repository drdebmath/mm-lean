module

public import MobilityMatters.Survey.Separation.Async.SevenLastOutsideOld

@[expose] public section

/-!
# Even teams, a last step with both leaders on their base columns: the state is reached, and a part of it is over in time

Hub task 7741, after 7736 (`SevenLastOutsideOld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

**Case B, both leaders home**: at the first last step `t` both leaders are exactly on their base columns, and one of them, `l'`, has its target off its base column.  Task 7736 left this case open and did not know whether
it occurs.

## Results

1. **The state is reached** (`inside_reached`), for `n = 8`, two colours and every least move `δ ≤ 1/4`: an admitted run from idle robots in a frame, no leader outside, not over up to `t`, the first last step at `t`, both
   leaders exactly on their base columns at `t`, the target of the left one strictly inside, and all followers at rest.  So this part of case B cannot be excluded.
2. **It is no counterexample** (`reached_over`): the start of this run is over at most `J + N + 5` epochs after `t`.
3. **A part of the case is over in time** (`over_of_left`), for all even `n ≥ 8` and any scheduler, with exactly two colours in the team (`Left` forces this): from the state `Left` the start is over in time.  `Left` allows a target of `l'` strictly inside
   (below the row `Y` of the followers) and a target outside.  It is a condition on one time `t`, and nothing is assumed about the run after `t`.

**Case B with both leaders home is not closed**: `Left` is a special configuration, see below.

## The run of item 1

Followers at `±1/2, ±3/2, ±5/2` at height `0`, bases `±7/2`.  The right leader and follower `6` (at `5/2`) have the colour of rank `2`, all others rank `1`.  `c₁ = cos(π/8)/3`, `s₁ = sin(π/8)/3`.
At the start all robots are idle, the right leader is at `(7/2 - c₁, 1/8)` and the left one at `(-7/2, 0)`.
1. The right leader looks.  The places are not sound (`blind_I`), and it breaks straight down (`look_7`); it will be stopped at the height `-1/5`.
2. On its way it is seen at the height `-s₁`, exactly on the signal point that calls follower `6` under `0`.  The left leader looks, sees a service, and gets a target strictly inside (`look_0`).  It does not move yet.
3. Follower `6` looks and obeys (`look_6`); it is stopped at `-5/4`.
4. The right leader stops at `-1/5`, looks, and goes level outwards, as follower `6` is more than `3/4` below it (`look_7`).  It is stopped exactly on its base column.
5. There it looks at `t`.  The places are those of a final phase under `3/2` (`late_final`): the followers of rank `1` and the left leader are on their row `0`, and follower `6` is `1/4` below its row and calls the right leader.
   It goes down its base column to `-1` (`look_last`).  This is the first last step.
Before `t` the start is not over, as at each time some mixture of places and targets is not sound (`blind_I`, `blind_E`, `now_open`).

## Why `Left` is over in time

Let `X` be the height for which `Y` is the row of the common colour `a`.  `v` is the only follower of another colour.
* **No view is that of a service** (`Row.no_service`): two robots of the half of `l` give the level `Y` or `X`; for `Y` the follower `v` is at no allowed height, and for `X` the leader `l'` is too low.
* **With `l'` strictly inside, there is no final view either** (`Row.no_final`), so no follower moves.  With both leaders home the followers stay within `1/4` of their rows, and those of the half of `l` beside `v` do not move at
  all, as they are the callers of no leader (`Row.no_caller`, `Row.foll`).
* **`l` does not go inside** (`Row.look`), and **`l'` does not come back to `Y`** (`Row.look'`): a good view of `l'` below `Y` is one with a wrong own colour, and leads at most to the row of `v`.
* These facts last (`Under.next`).  After one epoch `l'` is below `Y` or outside for ever, and then `l` has no good view (`Row.blind`).  `SevenLastMono.blind_beside` ends such a start (`Under.ends`).

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Bounds* are `hF : IsFrame`, `hH : Low` (in the frame each leader is at most `H` above each robot), `hN` and `hJ`
(lower bounds for `N`, `J`).  `Left` at `t`, in full: both leaders exactly on their base columns (`home`, `home'`); the target of `l` not inside (`aim`); `l'` not above `Y` (`low`), its target below `Y` or outside (`aim'`);
`v` a follower in the half of `l` (`fv`, `ov`); all other followers of one colour `a` (`one`), of smaller rank than the colour of `v` (`lt`); `l` has the colour of `v` (`cl`), `l'` the colour `a` (`cl'`); the followers of the half of
`l` beside `v` at `Y`, places and targets (`half`); all followers, places and targets, at most `1/4` from their rows under `X` (`near`).

*Eight* is the team above (`hue`, `Fin 8`).  *View* is `C : Row` (the places at one time: `Left` without targets, `l` home, no leader outside, `Team`, `n` even, `n ≥ 8`).
*Open* is `O : Opn` (`D`, a frame, not over up to `T`), `F : Hues` (`n ≥ 8`, the columns and colours of `Left`, a follower `g` beside `v` in the half of `l`) and `t ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`inside_reached`** | `0 < δ`, `δ ≤ 1/4`; Eight | PROVED: there is such a run |
| **`reached_over`** | `0 < δ`, `δ ≤ 1/4`; Eight; in the conclusion `22 + 2 δ ≤ N δ`, `27 ≤ J δ` and `J + N + 5` epochs from `t` | PROVED, over time |
| **`over_of_left`** | `D`, `8 ≤ n`, Bounds, `K : Left` at `t`, Epochs: `J + N + 5` from `t` | PROVED, over time |
| `Under.ends` | Open, `U : Under` at `s`, `hH`, `hN`, `hJ`, Epochs: `J + N + 5` from `s` | PROVED, over time |
| `Under.next`, `Under.sink` | Open, `U : Under` at `t`; for `sink` also `hl` (`l'` looks), `h` (it is below `Y`) | PROVED, one step |
| `Under.out` | `D`, `F : Hues`, `U : Under`, `hl` (`l'` looks), `h` (it is outside) | PROVED, one step |
| `Under.row`, `Under.no_home`, `in_of_snd` | `D`, `F : Hues`, `U : Under`, `z`, `z'` (no leader outside); `U`, `F`; `D`, `hS : Snd` | PROVED, one state |
| `Row.foll` | View, `hi` (a follower), `hT` (its look), `hW` (no `WaitX`), `hg` (at most `1/4` from its row) | PROVED, one look |
| `Row.look`, `Row.look'` | View, `hT`, `hW`, `hS : Snd`; for `look'` also `hlow` (`l'` below `Y`) | PROVED, one look |
| `Row.blind`, `Row.view` | View; `hlow`; for `view` `hp` (a leader), `hS : Snd` | PROVED, one view |
| `Row.no_service`, `Row.no_final` | View; `hP`, `hκ` (colours of the palette, true ones for all followers beside `i`); for `no_final` `hin` (`l'` off its base column) | PROVED, one view |
| `Row.no_caller`, `Row.beside`, `Row.other`, `Row.lead_or`, `Row.no_home`, `Row.level_gap` | View; for `no_caller` `hg`, `gv`, `og` (a follower beside `v` in the half of `l`), `hp` | PROVED, one view |
| `chain` | `0 < δ`, `δ ≤ 1/4`; Eight | PROVED: a finite part of a run |
| `look_0`, `look_6`, `look_7`, `look_last` | Eight; for `look_6`, `look_7` `hQ`, `hs` (the view and the rule), for `look_7` `hy` (one of the two heights) | PROVED, one look |
| `late_final`, `late_snd`, `late_in`, `early_sound`, `call_6` | Eight; for `early_sound` `hB`, `hA` (the view shows these places) | PROVED, one view |
| `blind_I`, `blind_E`, `not_down` | Eight; `hV : Shows`, `hj` (a leader looks), `hy`, for `blind_E` `hL`; for `not_down` `hc`, `hl`, `h0`, `hi`, `hV`, `hq` | PROVED, one view |
| `now_open`, `now_quiet`, `no_last`, `not_clean` | Eight; `hD : Inside`, `h : Now`; for `no_last` `hr` (a look moves nobody); for `not_clean` `ex`, `ey`, `hs`, `hz`, `hB` | PROVED, one state |
| the other lemmas (`nums`, `sig_6`, `st_foll`, `cells8`, `dest_ex`, `team_of`, `gap_top`, `not_out`, ...) | as stated | PROVED: numbers and places of Eight, unfolding |
| `Left`, `Under`, `Hues`, `Row`, `top`, `Now`, `Inside`, `st`, `hue`, `W`, `I`, `E`, `early`, `late`, `first` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  The run was found by hand.

**Not covered here.**

* **The state in which both leaders have inside targets.**  `Left.aim` requires that the target of `l` is not inside (`0 ≤ offs b (tgt l).1`), so the states in which the targets of both leaders are strictly inside are not covered by `Left`, and the reduction does not treat them: they stay OPEN.
* **`Left.half` and `Left.near` restrict the followers' targets as well as their places**: the followers beside `v` in the half of `l` have place and target at `Y`, and every follower has place and target at most `1/4` from its row.  A state with a follower whose target is off its row is not covered.
* **Case B with both leaders home, outside of `Left`.**  It stays OPEN if: the team has three or more colours; two or more followers beside `v` have different colours, or `v` has the colour of all others; `l'` has the colour of `v`, or `l` the colour `a`; the rank
  of `a` is greater than the one of `v`; `v` is in the half of `l'`; a follower of the half of `l` beside `v` is off the row `Y`; some follower is more than `1/4` from its row; `l'` is above `Y`; or the target of
  `l'` is strictly inside and not below `Y`.  It is not shown that a first last step with a target strictly inside leads to `Left`, and no run outside of `Left` is given that is not over.
* **A target outside**: only as far as `Left` goes.  It is not shown here that this state is reached with a target outside.
* **Reachability** for `n > 8`, for more than two colours, and for `δ > 1/4`.  `n = 6` is not treated.
* **Two or more old follower targets** and **case A2.1** (hub task 7735); **case C**.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so do odd teams here and the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOld

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenHaltSix (Rim)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo)
open SevenCalls (Even)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff at_col on_col shows_lead foll_far)
open SevenRowsNear (foll_of shown)
open SevenPoor (In in_left in_right view_half desc_sig called_step)
open SevenNotRich (points framed_points team)
open SevenSeenInside (seenBy lev)
open SevenSeenOver (lev_gap)
open SevenLastBadInside (Shown)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Good Norm vis Ext init look_ext move_ext fair_run even_run part_one)

/-! ## 1. Eight robots -/

section eight

/-- The colours, from the left base to the right one: the leader on the right and its neighbour have colour `1`, all others colour `0`. -/
def hue : Fin 8 → Fin 2 := ![0, 0, 0, 0, 0, 0, 1, 1]

theorem five8 : 5 ≤ 8 := by norm_num
theorem odd8 : ¬ Odd 8 := by decide
theorem half8 : half 8 = 7 / 2 := by unfold half; norm_num
theorem two_hues : ∃ i j : Fin 8, hue i ≠ hue j := by decide
theorem twice : ∀ i : Fin 8, ∃ j, j ≠ i ∧ hue j = hue i := by decide
theorem pal : palette hue = Finset.univ := by unfold palette; decide
theorem card8 : (palette hue).card = 2 := by rw [pal]; rfl
theorem rk0 : rk (palette hue) 0 = 1 := by rw [pal]; unfold rk; decide
theorem rk1 : rk (palette hue) 1 = 2 := by rw [pal]; unfold rk; decide
theorem mem8 (a : Fin 2) : a ∈ palette hue := by rw [pal]; exact Finset.mem_univ a
theorem base8 (b : ℝ) : Base 8 b ↔ b = 7 / 2 ∨ b = -(7 / 2) := by rw [base_even odd8, half8]
theorem baseL : Base 8 (-(7 / 2)) := (base8 _).2 (.inr rfl)
theorem baseR : Base 8 (7 / 2) := (base8 _).2 (.inl rfl)
theorem col8 (j : Fin 8) : colOf (Equiv.refl _) j = ((j : ℕ) : ℝ) - 7 / 2 := by show ((j : ℕ) : ℝ) - half 8 = _; rw [half8]
theorem in_l {f : Fin 8} : In (Equiv.refl _) (-(7 / 2)) f ↔ f = 1 ∨ f = 2 ∨ f = 3 := by
  rw [← half8, in_left five8 odd8]; revert f; decide
theorem in_r {f : Fin 8} : In (Equiv.refl _) (7 / 2) f ↔ f = 4 ∨ f = 5 ∨ f = 6 := by
  rw [← half8, in_right five8 odd8]; revert f; decide

/-- `sin (π/8) / 3`. -/
def s₁ : ℝ := Real.sin (Real.pi / 8) / 3
/-- `cos (π/8) / 3`. -/
def c₁ : ℝ := Real.cos (Real.pi / 8) / 3

theorem nums : (0 < s₁ ∧ s₁ < 1 / 5) ∧ (1 / 4 < c₁ ∧ c₁ < 1 / 3) := by
  have p := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi / 8) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have q1 : 14 / 10 < √2 := by nlinarith
  have e1 := Real.cos_sq (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at e1
  have e2 := Real.sin_sq_add_cos_sq (Real.pi / 8)
  have a1 : Real.sin (Real.pi / 8) < 3 / 5 := by nlinarith
  have a2 : 3 / 4 < Real.cos (Real.pi / 8) := by nlinarith
  have a3 : Real.cos (Real.pi / 8) < 1 := by nlinarith
  unfold s₁ c₁
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem sig_6 (X : ℝ) : sig 8 2 (7 / 2) X (5 / 2) 2 = (7 / 2 - c₁, X - s₁) := by
  have h : ang 8 2 (7 / 2) (5 / 2) 2 = Real.pi / 8 := by
    unfold ang; rw [show (5 / 2 - 7 / 2 : ℝ) = -1 by norm_num, abs_neg, abs_one]; push_cast; ring
  unfold sig; rw [h, show (5 / 2 - 7 / 2 : ℝ) = -1 by norm_num, Real.sign_neg, Real.sign_one]
  refine Prod.ext ?_ rfl
  show 7 / 2 + -1 * (Real.cos (Real.pi / 8) / 3) = 7 / 2 - Real.cos (Real.pi / 8) / 3
  ring

/-- Places (or targets): the leaders at `L` and `R`, follower `6` at the height `a`, the other followers at height `0`. -/
def st (L R : ℝ × ℝ) (a : ℝ) : Fin 8 → ℝ × ℝ := ![L, (-(5 / 2), 0), (-(3 / 2), 0), (-(1 / 2), 0), (1 / 2, 0), (3 / 2, 0), (5 / 2, a), R]

variable {L R L' R' D : ℝ × ℝ} {a a' : ℝ}

/-- The leaders are at their bases. -/
def Ends (L R : ℝ × ℝ) : Prop := (-4 ≤ L.1 ∧ L.1 < -(7 / 2) + 1 / 3) ∧ 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4

theorem upd (v : ℝ × ℝ) (z : ℝ) : Function.update (st L R a) 0 v = st v R a ∧ Function.update (st L R a) 7 v = st L v a ∧
    Function.update (st L R a) 6 (5 / 2, z) = st L R z := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

theorem st_0 : st L R a 0 = L := rfl
theorem st_6 : st L R a 6 = (5 / 2, a) := rfl
theorem st_7 : st L R a 7 = R := rfl
/-- The followers do not depend on the left leader. -/
theorem st_foll {j : Fin 8} (h : j ≠ 0) : st L' R a j = st L R a j := by
  rw [← (upd (L := L) (R := R) (a := a) L' 0).1, Function.update_of_ne h]

theorem fol8 {j : Fin 8} : Fol (Equiv.refl _) j ↔ j ≠ 0 ∧ j ≠ 7 := by
  constructor
  · intro h
    refine ⟨fun h0 => h ?_, fun h0 => h ?_⟩ <;> rw [h0, col8]
    · show Base 8 (((0 : ℕ) : ℝ) - 7 / 2)
      convert baseL using 1; norm_num
    · show Base 8 (((7 : ℕ) : ℝ) - 7 / 2)
      convert baseR using 1; norm_num
  · intro h
    obtain h | h : (j = 1 ∨ j = 2 ∨ j = 3) ∨ (j = 4 ∨ j = 5 ∨ j = 6) := by revert h; revert j; decide
    · exact (in_l.2 h).1
    · exact (in_r.2 h).1

theorem col_st {j : Fin 8} (h : j ≠ 0 ∧ j ≠ 7) : (st L R a j).1 = colOf (Equiv.refl _) j := by
  rw [col8]
  fin_cases j
  · exact absurd rfl h.1
  · show (-(5 / 2) : ℝ) = ((1 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (-(3 / 2) : ℝ) = ((2 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (-(1 / 2) : ℝ) = ((3 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (1 / 2 : ℝ) = ((4 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (3 / 2 : ℝ) = ((5 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (5 / 2 : ℝ) = ((6 : ℕ) : ℝ) - 7 / 2; norm_num
  · exact absurd rfl h.2

theorem c_6 : colOf (Equiv.refl (Fin 8)) 6 = 5 / 2 := by rw [col8]; show ((6 : ℕ) : ℝ) - 7 / 2 = _; norm_num

theorem cell_l {u : ℝ} (h : -4 ≤ u ∧ u < -(7 / 2) + 1 / 3) : FCol 8 ((0 : Fin 8) : ℕ) u := by
  have e : (((0 : Fin 8) : ℕ) : ℝ) - half 8 = -(7 / 2) := by rw [half8]; show ((0 : ℕ) : ℝ) - 7 / 2 = _; norm_num
  unfold FCol; rw [e]
  exact .inl ⟨baseL, (wide_neg_half (by norm_num)).2 ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem cell_r {u : ℝ} (h : 7 / 2 - 1 / 3 < u ∧ u ≤ 4) : FCol 8 ((7 : Fin 8) : ℕ) u := by
  have e : (((7 : Fin 8) : ℕ) : ℝ) - half 8 = 7 / 2 := by rw [half8]; show ((7 : ℕ) : ℝ) - 7 / 2 = _; norm_num
  unfold FCol; rw [e]
  exact .inl ⟨baseR, (wide_half (by norm_num)).2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem cells8 (h : Ends L R) : Cells (st L R a) (Equiv.refl _) := fun j => by
  by_cases h0 : j = 0
  · subst h0; exact cell_l h.1
  by_cases h7 : j = 7
  · subst h7; exact cell_r h.2
  exact .inr ⟨fol8.2 ⟨h0, h7⟩, col_st ⟨h0, h7⟩⟩

theorem leads0 (h : Ends L R) : Leads (st L R a) (-(7 / 2)) 0 := by
  refine (Settle.lead_iff five8 (cells8 h)).2 ⟨baseL, ?_⟩
  rw [half8]; show _ = ((0 : ℕ) : ℝ) - 7 / 2; norm_num

theorem leads7 (h : Ends L R) : Leads (st L R a) (7 / 2) 7 := by
  refine (Settle.lead_iff five8 (cells8 h)).2 ⟨baseR, ?_⟩
  rw [half8]; show _ = ((7 : ℕ) : ℝ) - 7 / 2; norm_num

theorem lead_or (h : Ends L R) {β : ℝ} {p : Fin 8} (hp : Leads (st L R a) β p) : (β = 7 / 2 ∧ p = 7) ∨ (β = -(7 / 2) ∧ p = 0) := by
  rcases (base8 β).1 hp.1 with rfl | rfl
  · exact .inl ⟨rfl, Settle.lead_one five8 (cells8 h) hp (leads7 h)⟩
  · exact .inr ⟨rfl, Settle.lead_one five8 (cells8 h) hp (leads0 h)⟩

theorem offs_l {u : ℝ} : offs (-(7 / 2)) u = -(u + 7 / 2) := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]; ring

theorem offs_r {u : ℝ} : offs (7 / 2) u = u - 7 / 2 := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]; ring

theorem r1 (X : ℝ) : row X 1 = X - 3 / 2 := by unfold row; norm_num
theorem r2 (X : ℝ) : row X 2 = X - 5 / 2 := by unfold row; norm_num
theorem rO0 (X : ℝ) {j : Fin 8} (h : hue j = 0) : rowOf hue X j = X - 3 / 2 := by show row X (rk (palette hue) (hue j)) = _; rw [h, rk0, r1]
theorem rO1 (X : ℝ) {j : Fin 8} (h : hue j = 1) : rowOf hue X j = X - 5 / 2 := by show row X (rk (palette hue) (hue j)) = _; rw [h, rk1, r2]

/-- The left leader exactly on its base column, on the row of the followers. -/
def W : ℝ × ℝ := (-(7 / 2), 0)
/-- The right leader at the height `y`, on the abscissa of the signal point that calls follower `6` to rank `2`. -/
def I (y : ℝ) : ℝ × ℝ := (7 / 2 - c₁, y)
/-- The right leader at the last step, exactly on its base column. -/
def E : ℝ × ℝ := (7 / 2, -(1 / 5))

theorem ends_W (h : 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4) : Ends W R := ⟨by unfold W; constructor <;> norm_num, h⟩
theorem side_I {y : ℝ} : 7 / 2 - 1 / 3 < (I y).1 ∧ (I y).1 ≤ 4 := by
  obtain ⟨-, h1, h2⟩ := nums
  show 7 / 2 - 1 / 3 < 7 / 2 - c₁ ∧ 7 / 2 - c₁ ≤ 4; constructor <;> linarith
theorem side_E : 7 / 2 - 1 / 3 < E.1 ∧ E.1 ≤ 4 := by unfold E; constructor <;> norm_num

/-! ## 2. The places that are not sound -/

/-- A follower whose leader is exactly on its base column is not on its way down. -/
theorem not_down {x : Fin 8 → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) {b v Y : ℝ} {l i j : Fin 8} {S : GridView 2} (hl : Leads x b l) (h0 : (x l).1 = b)
    (hi : In (Equiv.refl _) b i) (hV : Shows hue x j v S) {q : (ℝ × ℝ) × Fin 2} (hq : q.1 = ((x i).1, (x i).2 - v)) :
    ¬ Descends 8 (palette hue) S Y q := fun hD => by
  have h := desc_sig five8 hc hl hi hV hq hD
  obtain ⟨a1, -⟩ := SevenRowGroups.sig_point (Ξ := Y) five8 odd8 hl.1 (on_col i) hi.2 (foll_far hi.1 hl.1) (rk_pos (mem8 q.2)) (rk_le _ _)
  rw [← h] at a1
  have a1 : offs b (x l).1 < 0 := a1
  rw [h0, offs_base (ne_zero five8 odd8 hl.1)] at a1
  exact lt_irrefl _ a1

/-- **With the right leader inside on that abscissa, away from the signal point, the places are not sound.** -/
theorem blind_I {y : ℝ} (hy : (y = 1 / 8 ∧ a = 0) ∨ (y = -(1 / 5) ∧ (a = 0 ∨ a = -(5 / 4)))) {j : Fin 8} (hj : j = 0 ∨ j = 7) {v : ℝ} {S : GridView 2}
    (hV : Shows hue (st W (I y) a) j v S) : ¬ Sound 8 (palette hue) S := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have hE : Ends W (I y) := ends_W side_I
  have hc : Cells (st W (I y) a) (Equiv.refl _) := cells8 hE
  have nj : ∀ f : Fin 8, f ≠ 0 ∧ f ≠ 7 → f ≠ j := fun f hf h => by rcases hj with rfl | rfl; exacts [hf.1 h, hf.2 h]
  have hb0 : (7 / 2 : ℝ) ≠ 0 := by norm_num
  have l7 := leads7 (a := a) hE
  have neg : offs (7 / 2) (st W (I y) a 7).1 < 0 := by rw [offs_r]; show 7 / 2 - c₁ - 7 / 2 < 0; linarith
  rintro ⟨-, Y, hX⟩
  obtain ⟨h1, h2⟩ := view_half hb0 l7 neg hV hX
  have h1 : |y - v - Y| ≤ 1 / 3 := h1
  rw [abs_le] at h1
  have F1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have m1 := shown five8 hc hV F1 (nj 1 (by decide))
  have eY : 0 - v = Y := by
    rcases (h2 _ m1 (foll_of five8 hc F1)).resolve_right (not_down hc (leads0 hE) rfl (in_l.2 (.inl rfl)) hV rfl) with h | h
    · exact h
    · have h : (0 : ℝ) - v = row Y (rk (palette hue) (hue 1)) := h
      rw [show hue 1 = 0 by decide, rk0, r1] at h
      rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith [h1.1, h1.2]
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all 7
    rcases hX.2.2 (7 / 2) baseR _ hcS l7.2 with h | ⟨q, hq, hf, ho, ⟨t, t0, t1, h3, h4⟩, hnear⟩
    · have := congrArg Prod.fst h
      have this : (7 / 2 - c₁ : ℝ) = 7 / 2 := this
      linarith
    · obtain ⟨k, hk, hkc⟩ := hV.back q hq
      have hin : Inner 8 (st W (I y) a k).1 := by
        refine (Settle.inner_or five8 hc k).resolve_right ?_
        rintro ⟨b, hb⟩
        rcases lead_or hE hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hk] at hf
          refine hf _ baseR ?_
          show |(7 / 2 - c₁ : ℝ) - 7 / 2| < 1 / 3
          rw [abs_of_neg (by linarith)]; linarith
        · rw [hk] at ho
          have ho : 0 ≤ (-(7 / 2) : ℝ) * (7 / 2) := ho
          norm_num at ho
      have hkf := (fol_iff five8 hc).2 hin
      rw [hk] at ho
      have ho : Own (7 / 2) (st W (I y) a k).1 := ho
      rw [at_col five8 hc hkf] at ho
      have hq2 := hkc hin (nj k (fol8.1 hkf))
      have F6 : Fol (Equiv.refl (Fin 8)) 6 := fol8.2 (by decide)
      have far : |(5 / 2 - 7 / 2 : ℝ)| < |(st W (I y) a k).1 - 7 / 2| → False := fun hlt => by
        have h5 := hnear _ (shown five8 hc hV F6 (nj 6 (by decide))) (foll_of five8 hc F6)
          (by show (0 : ℝ) ≤ 5 / 2 * (7 / 2); norm_num) (by rw [hk]; exact hlt)
        have h5 : a - v = row Y (rk (palette hue) (hue 6)) := h5
        rw [show hue 6 = 1 by decide, rk1, r2] at h5
        rcases hy with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ <;> linarith
      rcases in_r.1 ⟨hkf, ho⟩ with rfl | rfl | rfl
      · refine far ?_
        show |(5 / 2 - 7 / 2 : ℝ)| < |(1 / 2 - 7 / 2 : ℝ)|
        rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
      · refine far ?_
        show |(5 / 2 - 7 / 2 : ℝ)| < |(3 / 2 - 7 / 2 : ℝ)|
        rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
      · have es : sigOf 8 (palette hue) (7 / 2) Y q = (7 / 2 - c₁, Y - s₁) := by
          unfold sigOf; rw [hk, hq2, show hue 6 = 1 by decide, rk1, card8]; exact sig_6 Y
        rw [es] at h3 h4
        have h3 : (7 / 2 - c₁ : ℝ) - 7 / 2 = t * (7 / 2 - c₁ - 7 / 2) := h3
        have h4 : y - v - Y = t * (Y - s₁ - Y) := h4
        have : t = 1 := by
          have : (t - 1) * c₁ = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h <;> linarith
        rw [this] at h4
        rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  · have h := SevenRowsNear.sig_right hb0 hV hX l7 neg _ m1 (foll_of five8 hc F1)
    have h : (0 : ℝ) - v = row Y (rk (palette hue) (hue 1)) := h
    rw [show hue 1 = 0 by decide, rk0, r1] at h
    linarith

/-- **With the left leader inside, near the row of the followers, the places of the last step are not sound.** -/
theorem blind_E (hL : -(7 / 2) < L.1 ∧ L.1 < -(7 / 2) + 1 / 3) (hy : -(1 / 3) ≤ L.2 ∧ L.2 ≤ 0) {j : Fin 8} (hj : j = 0 ∨ j = 7) {v : ℝ} {S : GridView 2}
    (hV : Shows hue (st L E (-(5 / 4))) j v S) : ¬ Sound 8 (palette hue) S := by
  have hE : Ends L E := ⟨⟨by linarith [hL.1], hL.2⟩, side_E⟩
  have hc : Cells (st L E (-(5 / 4))) (Equiv.refl _) := cells8 hE
  rintro ⟨-, Y, hX⟩
  obtain ⟨h1, h2⟩ := view_half (by norm_num) (leads0 (a := -(5 / 4)) hE) (by rw [offs_l]; show -(L.1 + 7 / 2) < 0; linarith [hL.1]) hV hX
  have h1 : |L.2 - v - Y| ≤ 1 / 3 := h1
  rw [abs_le] at h1
  have F6 : Fol (Equiv.refl (Fin 8)) 6 := fol8.2 (by decide)
  have m6 := shown five8 hc hV F6 (by rcases hj with rfl | rfl <;> decide)
  rcases (h2 _ m6 (foll_of five8 hc F6)).resolve_right (not_down hc (leads7 hE) rfl (in_r.2 (.inr (.inr rfl))) hV rfl) with h | h
  · have h : (-(5 / 4) : ℝ) - v = Y := h
    linarith [h1.1, h1.2, hy.1, hy.2]
  · have h : (-(5 / 4) : ℝ) - v = row Y (rk (palette hue) (hue 6)) := h
    rw [show hue 6 = 1 by decide, rk1, r2] at h
    linarith [h1.1, h1.2, hy.1, hy.2]

/-! ## 3. The states of the run are not over -/

/-- The states of the run up to the last step; `D` is the target of the left leader after its look. -/
def Now (D : ℝ × ℝ) (q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)) : Prop :=
  ∃ (L' R R' : ℝ × ℝ) (a a' : ℝ), q = (st W R a, st L' R' a') ∧ (L' = W ∨ L' = D) ∧
    ((∃ y, R = I y ∧ ((y = 1 / 8 ∧ a = 0) ∨ (y = -(1 / 5) ∧ (a = 0 ∨ a = -(5 / 4))) ∨ (y = -s₁ ∧ a = 0 ∧ R' = I (-(1 / 5))))) ∨
      (L' = D ∧ R = E ∧ R' = E ∧ a = -(5 / 4) ∧ a' = -(5 / 4)))

/-- What is used of the target `D`: strictly inside, near its base, below the row of the followers, by at most `1/3`. -/
def Inside (D : ℝ × ℝ) : Prop := (-(7 / 2) < D.1 ∧ D.1 < -(7 / 2) + 1 / 3) ∧ -(1 / 3) ≤ D.2 ∧ D.2 < 0

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 twice δ x₀ h₀} {t : ℕ}

/-- A clean state is sound at every mixture of places and targets. -/
theorem not_clean {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 2), Shows hue z 0 0 S → ¬ Sound 8 (palette hue) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) hue := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨hue j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

theorem now_open (hD : Inside D) (h : Now D (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨L', R, R', a, a', h, hL', hR⟩ := h
  have ex : plc r 1 0 t = st W R a := congrArg Prod.fst h
  have ey : tgt r 1 0 t = st L' R' a' := congrArg Prod.snd h
  have sR : 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4 := by
    rcases hR with ⟨y, rfl, -⟩ | ⟨-, rfl, -⟩
    exacts [side_I, side_E]
  have l0 : Leads (plc r 1 0 t) (-(7 / 2)) 0 := by rw [ex]; exact leads0 (ends_W sR)
  have l7 : Leads (plc r 1 0 t) (7 / 2) 7 := by rw [ex]; exact leads7 (ends_W sR)
  have o0 : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 0 := by rw [ex, offs_l]; show -((-(7 / 2) : ℝ) + 7 / 2) = 0; norm_num
  rintro (hC | hS | hH)
  · have part0 : ∀ p z : ℝ × ℝ, partWay p z 0 = p := fun p z => by unfold partWay; exact Prod.ext (by simp) (by simp)
    rcases hR with ⟨y, rfl, h1 | h1 | ⟨rfl, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact not_clean ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part0 _ _) (fun S hV => blind_I (.inl h1) (.inl rfl) hV) hC
    · exact not_clean ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part0 _ _) (fun S hV => blind_I (.inr h1) (.inl rfl) hV) hC
    · refine not_clean (z := st W (I (-(1 / 5))) 0) ex ey (fun i => if i = 7 then 1 else 0) (fun i => by split_ifs <;> norm_num) (fun i => ?_)
        (fun S hV => blind_I (.inr ⟨rfl, .inl rfl⟩) (.inl rfl) hV) hC
      by_cases hi : i = 7
      · subst hi; rw [ite_eq_left rfl, part_one, st_7, st_7]
      · rw [ite_eq_right hi, part0, ← (upd (L := W) (R := I (-s₁)) (a := 0) (I (-(1 / 5))) 0).2.1, Function.update_of_ne hi]
    · refine not_clean (z := st L' E (-(5 / 4))) ex ey (fun i => if i = 0 then 1 else 0) (fun i => by split_ifs <;> norm_num) (fun i => ?_)
        (fun S hV => blind_E hD.1 ⟨hD.2.1, hD.2.2.le⟩ (.inl rfl) hV) hC
      by_cases hi : i = 0
      · subst hi; rw [ite_eq_left rfl, part_one, st_0]
      · rw [ite_eq_right hi, part0, ← (upd (L := W) (R := E) (a := -(5 / 4)) L' 0).1, Function.update_of_ne hi]
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    rw [o0] at h; norm_num at h
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases hR with ⟨y, rfl, -⟩ | ⟨-, rfl, -⟩
    · have := (hA.2.1 _ _ l7).1.1
      rw [ex, offs_r] at this
      have : 0 ≤ (7 / 2 - c₁ : ℝ) - 7 / 2 := this
      linarith
    · obtain ⟨b, l, hl, hne⟩ := hA.2.2
      rw [ex] at hl hne
      rcases lead_or (ends_W sR) hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hne rfl

/-- What a last step says of places `x` and new targets `y`. -/
theorem now_quiet (hD : Inside D) {x y : Fin 8 → ℝ × ℝ} (h : Now D (x, y)) :
    (∀ g, Inner 8 (x g).1 → y g ≠ x g → ¬ ∀ β p, Leads x β p → (x p).1 = β) ∧
      ∀ β p, Leads x β p → (x p).1 = β → y p ≠ x p → (y p).1 ≠ β := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨L', R, R', a, a', h, hL', hR⟩ := h
  obtain rfl : x = st W R a := congrArg Prod.fst h
  obtain rfl : y = st L' R' a' := congrArg Prod.snd h
  have sR : 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4 := by
    rcases hR with ⟨y, rfl, -⟩ | ⟨-, rfl, -⟩
    exacts [side_I, side_E]
  have hE := ends_W sR
  refine ⟨fun g hg hne hall => ?_, fun β p hp hb hne ht => ?_⟩
  · rcases hR with ⟨y, rfl, -⟩ | ⟨-, rfl, rfl, rfl, rfl⟩
    · have := hall _ _ (leads7 hE)
      rw [st_7] at this; unfold I at this; dsimp only at this
      linarith
    · exact hne (st_foll (fol8.1 ((fol_iff five8 (cells8 hE)).2 hg)).1)
  · rcases lead_or hE hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hR with ⟨y, rfl, -⟩ | ⟨-, rfl, rfl, rfl, rfl⟩
      · rw [st_7] at hb; unfold I at hb; dsimp only at hb
        linarith
      · exact hne (by rw [st_7, st_7])
    · rw [st_0] at ht
      rcases hL' with rfl | rfl
      · exact hne (by rw [st_0, st_0])
      · linarith [hD.1.1]

/-- **There is no last step in these states.** -/
theorem no_last (hD : Inside D) (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t) (h : Now D (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) :
    ¬ LastStep r 1 0 t := by
  obtain ⟨q1, q2⟩ := now_quiet hD h
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · rw [hr g hl] at q1; exact q1 g hg hne hall
  · rw [hr p hl] at q2; exact q2 β p hp hb hne ht

/-! ## 4. The looks -/

/-- The places while follower `6` is called: the right leader is on its signal point. -/
abbrev early : Fin 8 → ℝ × ℝ := st W (I (-s₁)) 0

theorem ends_I {y : ℝ} : Ends W (I y) := ends_W side_I

theorem call_6 : SevenPoor.Called (Equiv.refl _) hue early (7 / 2) 6 0 2 := by
  refine ⟨baseR, in_r.2 (.inr (.inr rfl)), by norm_num, by rw [card8], ⟨7, leads7 ends_I, ?_⟩, fun f hf h => .inl ?_⟩
  · rw [card8, c_6, sig_6, zero_sub]; rfl
  · rcases in_r.1 h with rfl | rfl | rfl
    · rfl
    · rfl
    · exact absurd rfl hf

/-- **These places are those of a service under `0`**, seen from any height.  The colours seen on the leaders do not matter. -/
theorem early_sound {v : ℝ} {S : GridView 2} (hB : ∀ q ∈ S, ∃ j, q.1 = lower v early j ∧ (Fol (Equiv.refl _) j → q.2 = hue j))
    (hA : ∀ j, ∃ a, (lower v early j, a) ∈ S ∧ (Fol (Equiv.refl _) j → a = hue j)) : Sound 8 (palette hue) S := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have hc : Cells early (Equiv.refl _) := cells8 ends_I
  have hc' : Cells (lower v early) (Equiv.refl _) := hc
  have lead : ∀ b l, Leads (lower v early) b l → (b = 7 / 2 ∧ l = 7) ∨ (b = -(7 / 2) ∧ l = 0) := fun b l hl => lead_or ends_I (show Leads early b l from hl)
  have near : ∀ b l, Leads (lower v early) b l → Near (lower v early l).1 b ∧ ¬ Outside b (lower v early l).1 := fun b l hl => by
    rcases lead b l hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show Near (7 / 2 - c₁) (7 / 2) ∧ ¬ Outside (7 / 2) (7 / 2 - c₁)
      unfold Near Outside
      rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]
      exact ⟨by rw [show 7 / 2 - c₁ - 7 / 2 = -c₁ by ring, abs_neg, abs_of_pos (by linarith)]; exact c1, by linarith⟩
    · show Near (-(7 / 2)) (-(7 / 2)) ∧ ¬ Outside (-(7 / 2)) (-(7 / 2))
      unfold Near Outside; norm_num
  have fol : ∀ {j}, Foll 8 (lower v early j).1 → Fol (Equiv.refl _) j := fun {j} hf => (fol_iff five8 hc').2 <|
    (Settle.inner_or five8 hc' j).resolve_right fun ⟨b, hl⟩ => hf _ hl.1 (near b j hl).1
  have mem : ∀ {j}, Fol (Equiv.refl _) j → (lower v early j, hue j) ∈ S := fun {j} hj => by
    obtain ⟨a, h1, h2⟩ := hA j
    rwa [h2 hj] at h1
  have F1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have F6 : Fol (Equiv.refl (Fin 8)) 6 := fol8.2 (by decide)
  have h6 : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → (early j).2 = 0 := fun {j} h => by
    fin_cases j <;> first | rfl | exact absurd rfl h.1 | exact absurd rfl h.2
  refine ⟨fun b hb q hq hw => ?_, 0 - v, .inl ⟨?_, fun q hq hf => ?_, fun b hb q hq hw => ?_⟩⟩
  · obtain ⟨l, hl, -⟩ := hB q hq
    rw [hl] at hw ⊢
    exact near b l ⟨hb, hw⟩
  · exact ⟨_, mem F1, _, mem F6, foll_of five8 hc' F1, foll_of five8 hc' F6, (by decide : hue 1 ≠ hue 6)⟩
  · obtain ⟨j, hj, hjc⟩ := hB q hq
    rw [hj] at hf
    refine .inl (.inl ?_)
    rw [hj]
    show (early j).2 - v = 0 - v
    rw [h6 (fol8.1 (fol hf))]
  · obtain ⟨l, hl, -⟩ := hB q hq
    rw [hl] at hw ⊢
    rcases lead b l ⟨hb, hw⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have es : sigOf 8 (palette hue) (7 / 2) (0 - v) (lower v early 6, hue 6) = (7 / 2 - c₁, 0 - v - s₁) := by
        unfold sigOf; rw [show hue 6 = 1 by decide, rk1, card8]; exact sig_6 _
      refine .inr ⟨_, mem F6, foll_of five8 hc' F6, ?_, ⟨1, zero_le_one, le_rfl, ?_, ?_⟩, fun q' hq' hf ho hlt => ?_⟩
      · show (0 : ℝ) ≤ 5 / 2 * (7 / 2); norm_num
      · rw [one_mul, es]; rfl
      · rw [one_mul, es]
        show -s₁ - v - (0 - v) = 0 - v - s₁ - (0 - v); ring
      · exfalso
        obtain ⟨j, hj, -⟩ := hB q' hq'
        rw [hj] at hf ho hlt
        have hjf := fol hf
        have ho : Own (7 / 2) (early j).1 := ho
        have hlt : |(early j).1 - 7 / 2| < |(5 / 2 : ℝ) - 7 / 2| := hlt
        rw [at_col five8 hc hjf] at ho
        rcases in_r.1 ⟨hjf, ho⟩ with rfl | rfl | rfl
        · have hlt : |(1 / 2 : ℝ) - 7 / 2| < |(5 / 2 : ℝ) - 7 / 2| := hlt
          norm_num [abs_of_neg] at hlt
        · have hlt : |(3 / 2 : ℝ) - 7 / 2| < |(5 / 2 : ℝ) - 7 / 2| := hlt
          norm_num [abs_of_neg] at hlt
        · exact absurd hlt (lt_irrefl _)
    · exact .inl rfl

/-- **Follower `6` obeys**: it goes to its row under `0`. -/
theorem look_6 {Q : GridView 2} {s : ℝ × ℝ} (hQ : Sight (lower (early 6).2 early) hue 6 Q) (hs : GridStep 1 8 (palette hue) Q (early 6).1 s) :
    (s.1, s.2 + (early 6).2) = (5 / 2, -(5 / 2)) := by
  have hc : Cells early (Equiv.refl _) := cells8 ends_I
  have hin : ∀ j, Fol (Equiv.refl _) j → Inner 8 (early j).1 := fun j hj => (fol_iff five8 hc).1 hj
  have hG : Gate 8 (palette hue) Q (early 6).1 := by
    refine ⟨hue 6, mem8 _, fun _ => hue 6, fun _ => mem8 _, early_sound (v := (early 6).2) (fun q hq => ?_) fun j => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨6, Prod.ext rfl (sub_self _).symm, fun hf => ite_eq_left (hin 6 hf)⟩
      · obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
        exact ⟨j, rfl, fun hf => ite_eq_left (hin j hf)⟩
    · by_cases hj : j = 6
      · subst hj
        exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, Prod.ext (Prod.ext rfl (sub_self _).symm) rfl⟩, fun hf => ite_eq_left (hin 6 hf)⟩
      · exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), Prod.ext rfl rfl⟩, fun hf => ite_eq_left (hin j hf)⟩
  rw [called_step five8 odd8 hc call_6 (by rw [r2]; show (0 : ℝ) - 5 / 2 ≤ 0; norm_num) (le_refl (0 : ℝ)) hQ hG hs, r2]
  refine Prod.ext rfl ?_
  show 0 - 5 / 2 - (0 : ℝ) + 0 = _; norm_num

/-- **A leader that is not sound breaks**, from the abscissa of the signal point: straight down, or level outwards if follower `6` is `3/4` below it. -/
theorem look_7 {y : ℝ} (hy : (y = 1 / 8 ∧ a = 0) ∨ (y = -(1 / 5) ∧ a = -(5 / 4))) {Q : GridView 2} {s : ℝ × ℝ}
    (hQ : Sight (lower y (st W (I y) a)) hue 7 Q) (hs : GridStep 1 8 (palette hue) Q (7 / 2 - c₁) s) :
    (s.1, s.2 + y) = if a = 0 then I (-6) else (4, -(1 / 5)) := by
  obtain ⟨-, c0, c1⟩ := nums
  have hc : Cells (st W (I y) a) (Equiv.refl _) := cells8 ends_I
  have hv := view_pts (x := st W (I y) a) (i := 7) hQ
  have l7 := leads7 (a := a) (ends_I (y := y))
  have on : offs (7 / 2) (st W (I y) a 7).1 = -c₁ := by rw [offs_r]; show 7 / 2 - c₁ - 7 / 2 = _; ring
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · have := (((homeAt_iff hv).1 h).2.1 _ _ l7).1.1
    rw [on] at this; linarith
  · have := (((waitAt_iff hv).1 hW).1 _ _ l7).1
    rw [on] at this; linarith
  · exact absurd l7.2 (h' _ l7.1)
  obtain rfl := wide_unique five8 hb₁ l7.1 hw₁ l7.2
  rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
  · exact absurd hS (blind_I (hy.imp_right fun h => ⟨h.1, .inr h.2⟩) (.inr rfl) (shows_lead (x := st W (I y) a) (i := 7) hQ k))
  have near : ∀ b' j, Leads (st W (I y) a) b' j → Near (st W (I y) a j).1 b' := fun b' j hj => by
    rcases lead_or ends_I hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show |(7 / 2 - c₁ : ℝ) - 7 / 2| < 1 / 3
      rw [abs_of_neg (by linarith)]; linarith
    · show |(-(7 / 2) : ℝ) - -(7 / 2)| < 1 / 3
      norm_num
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact near b' j ⟨hb', hw⟩
  rw [hT] at hq hw
  have F6 : Fol (Equiv.refl (Fin 8)) 6 := fol8.2 (by decide)
  have hw6 : w ≤ a - y := hw _ (hQ.mem (j := 6) (by decide)) (foll_of five8 hc F6)
  have on' : offs (7 / 2) (7 / 2 - c₁) = -c₁ := on
  have κ2 : (((palette hue).card : ℕ) : ℝ) = 2 := by rw [card8]; norm_num
  unfold BreakAt at hB
  rw [on', κ2] at hB
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ew : w = -(1 / 8) := by
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      have hjf : Fol (Equiv.refl _) j := (fol_iff five8 hc).2 <| (Settle.inner_or five8 hc j).resolve_right fun ⟨b, hl⟩ => hqf _ hl.1 (near b j hl)
      have hj := fol8.1 hjf
      have h0 : (st W (I (1 / 8)) 0 j).2 = 0 := by fin_cases j <;> first | rfl | exact absurd rfl hj.1 | exact absurd rfl hj.2
      have hqw : (st W (I (1 / 8)) 0 j).2 - 1 / 8 = w := hqw
      rw [h0] at hqw; linarith
    rw [ite_eq_left rfl]
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨⟨-, h⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · linarith
    · linarith
    · refine Prod.ext rfl ?_
      show w - 2 * 2 - 2 + 1 / 8 = -6
      rw [ew]; norm_num
  · rw [ite_eq_right (by norm_num)]
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
    · linarith
    · linarith
    · unfold outward
      rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]
      refine Prod.ext ?_ (zero_add _)
      show (7 / 2 + 1 / 2 : ℝ) = 4; norm_num
    · exact absurd ⟨by linarith, by linarith⟩ h

/-- The places of the last step. -/
abbrev late : Fin 8 → ℝ × ℝ := st W E (-(5 / 4))

theorem ends_E : Ends W E := ends_W side_E

theorem team_of (hR : 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4) (hN : Near R.1 (7 / 2)) : Team (st W R a) hue (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, two_hues, twice⟩
  rcases cells8 (a := a) (ends_W hR) j with ⟨hb, hw⟩ | h
  · refine .inl ⟨hb, ?_⟩
    rcases lead_or (ends_W hR) (show Leads (st W R a) _ j from ⟨hb, hw⟩) with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [h]; exact hN
    · rw [h]; show |(-(7 / 2) : ℝ) - -(7 / 2)| < 1 / 3; norm_num
  · exact .inr h

theorem hue_0 : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → j ≠ 6 → hue j = 0 := by decide
theorem hue_6 : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → hue j = hue 6 → j = 6 := by decide

theorem flat {j : Fin 8} (h : j ≠ 0 ∧ j ≠ 7) (h6 : j ≠ 6 ∨ a = 0) : (st L R a j).2 = 0 := by
  fin_cases j
  · exact absurd rfl h.1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h6.resolve_left fun h => h rfl
  · exact absurd rfl h.2

/-- There is a unique destination, in the cell of the robot. -/
theorem dest_ex {x : Fin 8 → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) (i : Fin 8) : ∃ d : ℝ × ℝ,
    (∀ Q s, Sight (lower (x i).2 x) hue i Q → GridStep 1 8 (palette hue) Q (x i).1 s → (s.1, s.2 + (x i).2) = d) ∧ FCol 8 (i : ℕ) d.1 ∧ Turn hue x i 1 d := by
  have hQ : Sight (lower (x i).2 x) hue i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, hue j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  have hd : FCol 8 (i : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF (hc i) h₀
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, hd, ⟨_, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, (part_one _ _).symm, .inl rfl⟩⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-- **The left leader sees the service under `0` and goes inside**, on the ray of a signal. -/
theorem look_0 : ∃ d : ℝ × ℝ, (∀ Q s, Sight (lower (early 0).2 early) hue 0 Q → GridStep 1 8 (palette hue) Q (early 0).1 s → (s.1, s.2 + (early 0).2) = d) ∧
    FCol 8 ((0 : Fin 8) : ℕ) d.1 ∧ Inside d := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have hc : Cells early (Equiv.refl _) := cells8 ends_I
  have l7 : Leads early (7 / 2) 7 := leads7 ends_I
  have l0 : Leads early (-(7 / 2)) 0 := leads0 ends_I
  have T : Team early hue (Equiv.refl _) := team_of side_I (by show |(7 / 2 - c₁ : ℝ) - 7 / 2| < 1 / 3; rw [abs_of_neg (by linarith)]; linarith)
  have neg : offs (7 / 2) (early 7).1 = -c₁ := by rw [offs_r]; show 7 / 2 - c₁ - 7 / 2 = _; ring
  have fl : ∀ f, Foll 8 (early f).1 → (early f).2 = 0 := fun f hf => flat (fol8.1 fun hb => T.not_foll ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩) hf) (.inr rfl)
  have F : ∀ f : Fin 8, f ≠ 0 ∧ f ≠ 7 → Foll 8 (early f).1 := fun f hf => foll_of five8 hc (fol8.2 hf)
  have o6 : Own (7 / 2) (early 6).1 := by show (0 : ℝ) ≤ 5 / 2 * (7 / 2); norm_num
  have o1 : Own (-(7 / 2)) (early 1).1 := by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
  have e7 : early 7 = signalFor hue early (7 / 2) 0 6 := by
    unfold signalFor; rw [show hue 6 = 1 by decide, rk1, card8]
    exact (Prod.ext rfl (zero_sub s₁).symm : I (-s₁) = (7 / 2 - c₁, 0 - s₁)).trans (sig_6 0).symm
  have hW : ¬ ∃ H, WaitX early H := fun ⟨H, h⟩ => by have := (h.1 _ _ l7).1; rw [neg] at this; linarith
  have hH : ¬ ∃ H, HomeX early H := fun ⟨H, h⟩ => by have := (h.2.1 _ _ l7).1.1; rw [neg] at this; linarith
  obtain ⟨d, h1, h2, hT⟩ := dest_ex hc 0
  refine ⟨d, h1, h2, ?_⟩
  obtain ⟨f, hf, ho, s, s', -, -, p0, p1, -, ez⟩ := SevenServiceFirst.goes_out (Ξ := 0) T one_pos l0 hT hW hH
    ⟨⟨1, 6, F 1 (by decide), F 6 (by decide), by decide⟩, fun f hf => ⟨rfl, .inl ⟨rfl, .inl (fl f hf)⟩⟩, fun b l hl => by
      rcases lead_or ends_I hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨6, F 6 (by decide), o6, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by rw [onWay_one]; exact e7, by rw [onWay_one]; exact e7,
          fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
      · exact ⟨1, F 1 (by decide), o1, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; rfl, by rw [onWay_zero]; rfl,
          fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩⟩
    (fun b l hl => by
      refine (and_self_iff).2 fun f hf ho s h0 h1 hz => ?_
      rcases lead_or ends_I hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨-, rfl, -⟩ := T.way_decode (Ξ := 0) baseR hf ho (F 6 (by decide)) o6 h0.le h1 (rk_pos (mem8 (hue 6))) (rk_le _ _) (hz.symm.trans e7)
        intro f' hf' ho' hlt
        exfalso
        have hfF : Fol (Equiv.refl _) f' := (fol_iff five8 hc).2 (SevenLooseHalt.inner_of T hf')
        have ho2 : Own (7 / 2) (colOf (Equiv.refl _) f') := by rw [← at_col five8 hc hfF]; exact ho'
        rcases in_r.1 ⟨hfF, ho2⟩ with rfl | rfl | rfl
        · have hlt : |(1 / 2 : ℝ) - 7 / 2| < |(5 / 2 : ℝ) - 7 / 2| := hlt
          norm_num [abs_of_neg] at hlt
        · have hlt : |(3 / 2 : ℝ) - 7 / 2| < |(5 / 2 : ℝ) - 7 / 2| := hlt
          norm_num [abs_of_neg] at hlt
        · exact absurd hlt (lt_irrefl _)
      · exfalso
        obtain ⟨a1, -⟩ := SevenRowGroups.sig_point (Ξ := 0) five8 odd8 baseL (T.onCol hf) ho hf (rk_pos (mem8 (hue f))) (rk_le _ _)
        have h2 : (-(7 / 2) : ℝ) = -(7 / 2) + s * ((signalFor hue early (-(7 / 2)) 0 f).1 - -(7 / 2)) := congrArg Prod.fst hz
        rw [offs_l] at a1
        have a1 : -((signalFor hue early (-(7 / 2)) 0 f).1 + 7 / 2) < 0 := a1
        nlinarith)
    (fun f hf h => by
      rw [fl f hf] at h
      have h : (0 : ℝ) = 0 - ((rk (palette hue) (hue f) : ℝ) + 1 / 2) := h
      have : (0 : ℝ) ≤ rk (palette hue) (hue f) := Nat.cast_nonneg _
      linarith)
  obtain ⟨a1, a2, a3, a4⟩ := SevenRowGroups.sig_point (Ξ := 0) five8 odd8 baseL (T.onCol hf) ho hf (rk_pos (mem8 (hue f))) (rk_le _ _)
  change offs _ (signalFor hue early (-(7 / 2)) 0 f).1 < 0 at a1
  change (signalFor hue early (-(7 / 2)) 0 f).2 < 0 at a2
  change 0 - 1 / 3 ≤ (signalFor hue early (-(7 / 2)) 0 f).2 at a3
  change (offs _ (signalFor hue early (-(7 / 2)) 0 f).1) ^ 2 + (0 - (signalFor hue early (-(7 / 2)) 0 f).2) ^ 2 = 1 / 9 at a4
  generalize signalFor hue early (-(7 / 2)) 0 f = g at ez a1 a2 a3 a4
  rw [offs_l] at a1 a4
  have b1 : g.1 + 7 / 2 < 1 / 3 := by nlinarith
  rw [ez]
  unfold Inside onWay
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [mul_pos p0 (sub_pos.2 a2)]

/-- **The places of the last step are those of a final phase under `3/2`.** -/
theorem late_final : InFinal 8 (palette hue) (seenBy hue late 7 1) (3 / 2) := by
  have hc : Cells late (Equiv.refl _) := cells8 ends_E
  have T : Team late hue (Equiv.refl _) := team_of side_E (by show |(7 / 2 : ℝ) - 7 / 2| < 1 / 3; norm_num)
  have fo : ∀ {j}, Foll 8 (late j).1 → Fol (Equiv.refl _) j := fun {j} hf hb => T.not_foll ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩) hf
  have F6 : Foll 8 (late 6).1 := foll_of five8 hc (fol8.2 (by decide))
  have F1 : Foll 8 (late 1).1 := foll_of five8 hc (fol8.2 (by decide))
  have h7 : ∀ j : Fin 8, (if j = 7 then (1 : Fin 2) else hue j) = hue j := by decide
  have mem : ∀ j, (late j, hue j) ∈ seenBy hue late 7 1 := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ j, by rw [h7]⟩
  have back : ∀ q ∈ seenBy hue late 7 1, ∃ j, q = (late j, hue j) := fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, by rw [h7]⟩
  have of6 : off (palette hue) (3 / 2) (late 6, hue 6) = -(1 / 4) := by
    unfold off; rw [show hue 6 = 1 by decide, rk1, r2]; show (-(5 / 4) : ℝ) - (3 / 2 - 5 / 2) = _; norm_num
  have ofj : ∀ {j}, Foll 8 (late j).1 → j ≠ 6 → off (palette hue) (3 / 2) (late j, hue j) = 0 := fun {j} hf h => by
    have hj := fol8.1 (fo hf)
    have h0 : hue j = 0 := hue_0 hj h
    unfold off; rw [h0, rk0, r1]
    show (late j).2 - _ = _
    rw [flat hj (.inl h)]; norm_num
  have P0 : Placed 8 (palette hue) (seenBy hue late 7 1) (-(7 / 2)) (3 / 2) (late 0, hue 0) := by
    refine ⟨⟨_, mem 1, F1, by decide⟩, rfl, ?_⟩
    show (0 : ℝ) = row (3 / 2) (rk (palette hue) (hue 0))
    rw [show hue 0 = 0 by decide, rk0, r1]; norm_num
  have C6 : Calls 8 (palette hue) (seenBy hue late 7 1) (3 / 2) (late 6, hue 6) (7 / 2) := by
    refine ⟨baseR, fun q hq hf hcol => ?_, .inl ⟨by rw [of6]; norm_num, by show (0 : ℝ) ≤ 5 / 2 * (7 / 2); norm_num⟩⟩
    obtain ⟨j, rfl⟩ := back q hq
    have hj := fol8.1 (fo hf)
    have hcol : hue j = hue 6 := hcol
    obtain rfl : j = 6 := hue_6 hj hcol
    exact le_rfl
  refine ⟨fun q hq hf => ?_, fun b hb q hq hw => ?_⟩
  · obtain ⟨j, rfl⟩ := back q hq
    by_cases h6 : j = 6
    · subst h6
      rw [of6]
      refine ⟨by rw [abs_neg, abs_of_pos]; norm_num, fun _ => ⟨fun q' hq' hf' hne => ?_, ⟨7 / 2, _, mem 7, (leads7 (a := -(5 / 4)) ends_E).2, by decide, C6⟩, fun b hb q' hq' hw' => ?_⟩⟩
      · obtain ⟨k, rfl⟩ := back q' hq'
        by_cases hk : k = 6
        · rw [hk]
        · exact absurd (ofj hf' hk) hne
      · obtain ⟨k, rfl⟩ := back q' hq'
        rw [of6]
        refine ⟨fun h => by norm_num at h, ?_⟩
        rcases lead_or (a := -(5 / 4)) ends_E (show Leads late b k from ⟨hb, hw'⟩) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        · exact ⟨fun _ => P0, fun h => absurd h (by decide)⟩
    · rw [ofj hf h6]
      exact ⟨by norm_num, fun h => absurd rfl h⟩
  · obtain ⟨k, rfl⟩ := back q hq
    rcases lead_or (a := -(5 / 4)) ends_E (show Leads late b k from ⟨hb, hw⟩) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inr (.inr (.inl ⟨rfl, ?_, ?_, _, mem 6, F6, by decide, C6, ?_⟩))
      · show row (3 / 2) (rk (palette hue) (hue 7)) ≤ -(1 / 5)
        rw [show hue 7 = 1 by decide, rk1, r2]; norm_num
      · show (-(1 / 5) : ℝ) ≤ 3 / 2; norm_num
      · rw [of6, abs_neg, abs_of_pos]; norm_num
    · exact .inl P0

theorem late_in : ∀ b l, Leads late b l → ¬ Outside b (late l).1 := fun b l hl => by
  rcases lead_or ends_E hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show ¬ Outside (7 / 2) (7 / 2); unfold Outside; norm_num
  · show ¬ Outside (-(7 / 2)) (-(7 / 2)); unfold Outside; norm_num

/-- **The right leader has a good view there.** -/
theorem late_snd : Snd hue late 7 := by
  have T : Team late hue (Equiv.refl _) := team_of side_E (by show |(7 / 2 : ℝ) - 7 / 2| < 1 / 3; norm_num)
  refine ⟨1, mem8 1, fun b hb q hq hw => ?_, 3 / 2, .inr late_final⟩
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
  exact ⟨T.lead_near ⟨hb, hw⟩, late_in b l ⟨hb, hw⟩⟩

/-- **And it goes down its base column**, to the row of its colour under `3/2`. -/
theorem look_last : ∃ d : ℝ × ℝ, (∀ Q s, Sight (lower (late 7).2 late) hue 7 Q → GridStep 1 8 (palette hue) Q (late 7).1 s → (s.1, s.2 + (late 7).2) = d) ∧
    d = (7 / 2, -1) := by
  have hc : Cells late (Equiv.refl _) := cells8 ends_E
  have T : Team late hue (Equiv.refl _) := team_of side_E (by show |(7 / 2 : ℝ) - 7 / 2| < 1 / 3; norm_num)
  have l7 : Leads late (7 / 2) 7 := leads7 ends_E
  have o7 : offs (7 / 2) (late 7).1 = 0 := by rw [offs_r]; show (7 / 2 : ℝ) - 7 / 2 = 0; norm_num
  have F6 : Foll 8 (late 6).1 := foll_of five8 hc (fol8.2 (by decide))
  have F1 : Foll 8 (late 1).1 := foll_of five8 hc (fol8.2 (by decide))
  have g6 : gap hue late (3 / 2) 6 = -(1 / 4) := by
    unfold gap; rw [rO1 _ (by decide)]; show (-(5 / 4) : ℝ) - (3 / 2 - 5 / 2) = _; norm_num
  have g1 : gap hue late (3 / 2) 1 = 0 := by
    unfold gap; rw [rO0 _ (by decide)]; show (0 : ℝ) - (3 / 2 - 3 / 2) = _; norm_num
  obtain ⟨d, h1, -, hT⟩ := dest_ex hc 7
  refine ⟨d, h1, ?_⟩
  have hW : ¬ ∃ H, WaitX late H := fun ⟨H, h⟩ => by have := (h.1 _ _ l7).1; rw [o7] at this; norm_num at this
  have hH : ¬ ∃ H, HomeX late H := fun ⟨H, h⟩ => by
    obtain ⟨b, l, hl, hne⟩ := h.2.2
    rcases lead_or ends_E hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
  obtain ⟨zt, β, b0, b1, ez, hd, hzt⟩ := SevenSeenOver.lead_go T odd8 l7 hT hH hW late_in (mem8 1) late_final ⟨1, F1, g1⟩
  have full : SevenSeenOver.Full hue late (7 / 2) (3 / 2) 6 := .inl ⟨by show (0 : ℝ) ≤ 5 / 2 * (7 / 2); norm_num, g6⟩
  have e : zt = (7 / 2, -1) := by
    rcases hzt with ⟨h | ⟨b', l', hl', hne, hall⟩, -⟩ | ⟨-, e1, ⟨f, hf, hfu, e2⟩ | ⟨hno, -⟩⟩
    · exact absurd rfl h
    · rcases lead_or ends_E hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact absurd (by decide) (hall 1 F1)
    · have hj := fol8.1 fun hb => T.not_foll ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩) hf
      obtain rfl : f = 6 := by
        by_contra h
        have h0 : hue f = 0 := hue_0 hj h
        have g0 : gap hue late (3 / 2) f = 0 := by
          unfold gap; rw [rO0 _ h0, flat hj (.inl h)]; norm_num
        rcases hfu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [g0] at h <;> norm_num at h
      refine Prod.ext e1 (e2.trans ?_)
      rw [rO1 _ (by decide)]; norm_num
    · exact absurd ⟨6, F6, full⟩ hno
  have eβ : β = 1 := by
    refine hd.resolve_right fun h => ?_
    rw [ez, e] at h
    have h : (1 : ℝ) ^ 2 ≤ (7 / 2 + β * (7 / 2 - 7 / 2) - 7 / 2) ^ 2 + (-(1 / 5) + β * (-1 - -(1 / 5)) - -(1 / 5)) ^ 2 := by
      unfold Service.sqDist partWay at h
      exact h
    nlinarith
  rw [ez, eβ, part_one, e]

/-! ## 5. The run -/

/-- **The start**, all robots idle: both leaders at their bases, none outside, all followers at height `0`. -/
abbrev first : Fin 8 → ℝ × ℝ := st W (I (1 / 8)) 0

/-- **The five Looks**: the right leader breaks down and is stopped; on its way it calls follower `6`; the left leader looks and does not move yet; follower `6` obeys; the right leader
goes level to its base column, is stopped on it, and looks there. -/
theorem chain (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (D : ℝ × ℝ) (r : Run five8 twice δ first (cells8 ends_I)) (N t : ℕ), Inside D ∧ SevenLooseRun.Good r ∧ t < N ∧
    (∀ s ≤ t, Now D (vis (r.state s))) ∧ r.Looks t 7 ∧ vis (r.state t) = (late, st D E (-(5 / 4))) ∧ (vis (r.state (t + 1))).2 = st D (7 / 2, -1) (-(5 / 4)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨D, hD, hDc, hDi⟩ := look_0
  obtain ⟨d, hd, rfl⟩ := look_last
  have eD : ∀ {R : ℝ × ℝ}, 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4 → Ends D R := fun h => ⟨⟨by linarith [hDi.1.1], hDi.1.2⟩, h⟩
  let O : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop := Now D
  have O₁ : ∀ {L' R' a'}, (L' = W ∨ L' = D) → O (st W (I (1 / 8)) 0, st L' R' a') := fun h => ⟨_, _, _, _, _, rfl, h, .inl ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩⟩
  have O₂ : ∀ {L' a'}, (L' = W ∨ L' = D) → O (st W (I (-s₁)) 0, st L' (I (-(1 / 5))) a') := fun h => ⟨_, _, _, _, _, rfl, h, .inl ⟨_, rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩⟩
  have O₃ : ∀ {L' R' a a'}, (L' = W ∨ L' = D) → (a = 0 ∨ a = -(5 / 4)) → O (st W (I (-(1 / 5))) a, st L' R' a') :=
    fun h h' => ⟨_, _, _, _, _, rfl, h, .inl ⟨_, rfl, .inr (.inl ⟨rfl, h'⟩)⟩⟩
  have O₄ : O (st W E (-(5 / 4)), st D E (-(5 / 4))) := ⟨_, _, _, _, _, rfl, .inr rfl, .inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have c7 : ∀ y, FCol 8 ((7 : Fin 8) : ℕ) (I y).1 := fun y => cell_r side_I
  obtain ⟨r₀, g₀, m₀⟩ := init five8 twice δ first (cells8 ends_I)
  -- the right leader breaks down
  obtain ⟨r₁, N₁, g₁, E₁, m₁, -⟩ := look_ext (O := O) (i := 7) (d := I (-6)) (z := I (-(1 / 5))) (β := 13 / 245) odd8 two_hues g₀ m₀ rfl
    (fun Q s hQ hs => (look_7 (.inl ⟨rfl, rfl⟩) hQ hs).trans (ite_eq_left rfl)) (c7 _) (by norm_num) (by norm_num)
    (by show I _ = partWay (I (1 / 8)) (I (-6)) _; unfold I partWay; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring)
    (.inr (by show δ ^ 2 ≤ Six.Service.sqDist (I (1 / 8)) (I (-(1 / 5))); unfold Six.Service.sqDist I; dsimp only; nlinarith))
    (upd _ 0).2.1 (cells8 ends_I) (O₁ (.inl rfl)) (O₁ (.inl rfl))
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := move_ext (O := O) (i := 7) (β := (1 / 8 + s₁) / (13 / 40)) (x' := early) odd8 g₁ m₁ (by positivity)
    ((div_le_one (by norm_num)).2 (by linarith)) (O₁ (.inl rfl))
    (by
      show Function.update first 7 (partWay (I (1 / 8)) (I (-(1 / 5))) _) = _
      rw [show partWay (I (1 / 8)) (I (-(1 / 5))) ((1 / 8 + s₁) / (13 / 40)) = I (-s₁) by unfold I partWay; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring]
      exact (upd _ 0).2.1) (cells8 ends_I) (O₂ (.inl rfl))
  -- the left leader looks
  obtain ⟨r₃, N₃, g₃, E₃, m₃, -⟩ := look_ext (O := O) (i := 0) (d := D) odd8 two_hues g₂ m₂ (st_0.trans st_0.symm) hD hDc zero_le_one le_rfl (part_one _ _).symm (.inl rfl)
    (upd _ 0).1 (cells8 (eD side_I)) (O₂ (.inl rfl)) (O₂ (.inr rfl))
  -- follower `6` obeys
  obtain ⟨r₄, N₄, g₄, E₄, m₄, -⟩ := look_ext (O := O) (i := 6) (d := (5 / 2, -(5 / 2))) (z := (5 / 2, -(5 / 4))) (β := 1 / 2) odd8 two_hues g₃ m₃ (st_6.trans st_6.symm)
    (fun Q s => look_6) (.inr ⟨fol8.2 (by decide), c_6.symm⟩) (by norm_num) (by norm_num)
    (by show _ = partWay ((5 / 2, 0) : ℝ × ℝ) _ _; unfold partWay; refine Prod.ext ?_ ?_ <;> norm_num)
    (.inr (by show δ ^ 2 ≤ Six.Service.sqDist ((5 / 2, 0) : ℝ × ℝ) _; unfold Six.Service.sqDist; dsimp only; nlinarith))
    (upd (0, 0) _).2.2 (cells8 (eD side_I)) (O₂ (.inr rfl)) (O₂ (.inr rfl))
  -- both arrive
  obtain ⟨r₅, N₅, g₅, E₅, m₅⟩ := move_ext (O := O) (i := 7) (β := 1) (x' := st W (I (-(1 / 5))) 0) odd8 g₄ m₄ zero_le_one le_rfl (O₂ (.inr rfl))
    (by rw [part_one]; exact (upd _ 0).2.1) (cells8 ends_I) (O₃ (.inr rfl) (.inl rfl))
  obtain ⟨r₆, N₆, g₆, E₆, m₆⟩ := move_ext (O := O) (i := 6) (β := 1) (x' := st W (I (-(1 / 5))) (-(5 / 4))) odd8 g₅ m₅ zero_le_one le_rfl (O₃ (.inr rfl) (.inl rfl))
    (by rw [part_one]; exact (upd (0, 0) _).2.2) (cells8 ends_I) (O₃ (.inr rfl) (.inr rfl))
  -- the right leader goes level to its base column
  obtain ⟨r₇, N₇, g₇, E₇, m₇, -⟩ := look_ext (O := O) (i := 7) (d := (4, -(1 / 5))) (z := E) (β := c₁ / (c₁ + 1 / 2)) odd8 two_hues g₆ m₆ (st_7.trans st_7.symm)
    (fun Q s hQ hs => (look_7 (.inr ⟨rfl, rfl⟩) hQ hs).trans (ite_eq_right (by norm_num))) (cell_r ⟨by norm_num, le_rfl⟩) (by positivity)
    ((div_le_one (by linarith)).2 (by linarith))
    (by
      have h0 : c₁ + 1 / 2 ≠ 0 := by positivity
      show E = partWay (I (-(1 / 5))) (4, -(1 / 5)) _; unfold E I partWay; refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp <;> ring)
    (.inr (by show δ ^ 2 ≤ Six.Service.sqDist (I (-(1 / 5))) E; unfold Six.Service.sqDist I E; dsimp only; nlinarith))
    (upd _ 0).2.1 (cells8 (eD side_E)) (O₃ (.inr rfl) (.inr rfl)) (O₃ (.inr rfl) (.inr rfl))
  obtain ⟨r₈, N₈, g₈, E₈, m₈⟩ := move_ext (O := O) (i := 7) (β := 1) (x' := late) odd8 g₇ m₇ zero_le_one le_rfl (O₃ (.inr rfl) (.inr rfl))
    (by rw [part_one]; exact (upd _ 0).2.1) (cells8 ends_E) O₄
  -- its look there
  have sd : 7 / 2 - 1 / 3 < ((7 / 2, -1) : ℝ × ℝ).1 ∧ ((7 / 2, -1) : ℝ × ℝ).1 ≤ 4 := by constructor <;> norm_num
  obtain ⟨r₉, N₉, g₉, E₉, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 7) (d := (7 / 2, -1)) odd8 two_hues g₈ m₈ (st_7.trans st_7.symm) hd (cell_r sd) zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) (upd _ 0).2.1 (cells8 (eD sd)) trivial trivial
  have F := ((((((E₁.trans E₂).trans E₃).trans E₄).trans E₅).trans E₆).trans E₇).trans E₈
  refine ⟨D, r₉, N₉, t, hDi, g₉, t2, fun s hs => ?_, hl, vt, by rw [vt']⟩
  rcases le_total s N₈ with h | h
  · rw [E₉.old s h]; exact F.ok s (Nat.zero_le s) h
  · rw [hall s h hs]; exact O₄

/-- **The state of item 1 is reached**: eight robots, two colours, every least move `δ ≤ 1/4`.  There is an admitted run from idle robots in a frame, no leader outside, and a time `t` with:
the start is not over up to `t`; the first last step is at `t`; both leaders are exactly on their base columns at `t`; the left one has its target strictly inside; all followers are at rest;
and the right one goes at `t` from `(7/2, -1/5)` to `(7/2, -1)`. -/
theorem inside_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (r : Run five8 twice δ first (cells8 ends_I)) (t : ℕ) (D : ℝ × ℝ),
    Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ IsFrame 8 1 0 (Finset.univ.image (points first)) ∧ (plc r 1 0 0 = first ∧ tgt r 1 0 0 = first) ∧
      (∀ β p, Leads (plc r 1 0 0) β p → offs β (plc r 1 0 0 p).1 ≤ 0) ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧
      Inside D ∧ plc r 1 0 t = st W E (-(5 / 4)) ∧ tgt r 1 0 t = st D E (-(5 / 4)) ∧ tgt r 1 0 (t + 1) = st D (7 / 2, -1) (-(5 / 4)) := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨D, r₀, N, t, hD, g, htN, hO, hl, vt, vt'⟩ := chain hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 two_hues hδ hr
  have hF := (framed_points five8 (cells8 (a := 0) (ends_I (y := 1 / 8)))).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 7 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, Now D (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = late := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = st D E (-(5 / 4)) := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) = st D (7 / 2, -1) (-(5 / 4)) := (congrArg Prod.snd (V (t + 1) htN)).trans vt'
  have D' : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact leads0 ends_E)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or ends_E h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => now_open hD (nw s h)
  have e0 : plc r 1 0 0 = first := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 := ⟨D', hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  refine ⟨r, t, D, D', hF, ⟨e0, O.idle.trans e0⟩, fun β p hp => ?_, no, fun s h => no_last hD (fun i hi => (D'.look hi).2.1) (nw (s + 1) h), ?_, hD, xt, yt, zt⟩
  · rw [e0] at hp ⊢
    rcases lead_or ends_I hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [offs_r]; show 7 / 2 - c₁ - 7 / 2 ≤ 0; linarith
    · rw [offs_l]; show -((-(7 / 2) : ℝ) + 7 / 2) ≤ 0; norm_num
  · refine .inr ⟨7 / 2, 7, D'.lead t, by rw [xt]; rfl, L, by rw [xt]; exact late_snd, fun h => ?_, by rw [zt]; rfl⟩
    rw [zt, xt] at h
    have h : (-1 : ℝ) = -(1 / 5) := congrArg Prod.snd h
    norm_num at h

end eight

/-! ## 6. One view, when the others of a half rest on one row -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col κ : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ Ξ X Y s : ℝ} {l l' v i p g : Fin n} {a c : Fin m} {z : ℝ × ℝ}

/-- **The places**: both leaders are not outside, `l` is exactly on its base column.  Beside `v`, which is in the half of `l`, all followers have the colour `a`, of a smaller rank than the one of `v`.  In the half
of `l` they are at the height `Y`.  `v` is at most `1/4` from its row under the height for which `Y` is the row of `a`.  The leader `l'` has the colour `a`, `l` the one of `v`, and `l'` is not above `Y`. -/
structure Row (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' v : Fin n) (a : Fin m) (Y : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  n8 : 8 ≤ n
  lead : Leads x b l
  lead' : Leads x b' l'
  ne : b ≠ b'
  home : (x l).1 = b
  inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1
  fv : Foll n (x v).1
  ov : Own b (x v).1
  one : ∀ i, i ≠ v → Foll n (x i).1 → col i = a
  lt : rk (palette col) a < rk (palette col) (col v)
  cl : col l = col v
  cl' : col l' = a
  lvl : ∀ i, i ≠ v → Foll n (x i).1 → Own b (x i).1 → (x i).2 = Y
  vb : |(x v).2 - (Y + rk (palette col) a - rk (palette col) (col v))| ≤ 1 / 4
  low : (x l').2 ≤ Y

/-- The height for which `Y` is the row of `a`. -/
def top (col : Fin n → Fin m) (a : Fin m) (Y : ℝ) : ℝ := Y + rk (palette col) a + 1 / 2

theorem Row.lead_or (C : Row x col e b b' l l' v a Y) (hp : Leads x β p) : (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
  have h1 := (base_even C.even).1 hp.1
  have h2 := (base_even C.even).1 C.lead.1
  have h3 := (base_even C.even).1 C.lead'.1
  have h4 := C.ne
  have : β = b ∨ β = b' := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first
      | exact .inl (h1.trans h2.symm)
      | exact .inr (h1.trans h3.symm)
      | exact absurd (h2.trans h3.symm) h4
  rcases this with rfl | rfl
  · exact .inl ⟨rfl, C.tm.lead_one hp C.lead⟩
  · exact .inr ⟨rfl, C.tm.lead_one hp C.lead'⟩

/-- In the half of `l` there is a follower beside `v` and `i`. -/
theorem Row.beside (C : Row x col e b b' l l' v a Y) (i : Fin n) : ∃ g, g ≠ v ∧ g ≠ i ∧ Foll n (x g).1 ∧ Own b (x g).1 := by
  have h3 := SevenLateSignals.half_three C.tm C.even C.n8 C.lead.1
  have h2 : 0 < (((SevenSeenService.halfOf x b).erase v).erase i).card := by
    have h4 := Finset.pred_card_le_card_erase (s := SevenSeenService.halfOf x b) (a := v)
    have h5 := Finset.pred_card_le_card_erase (s := (SevenSeenService.halfOf x b).erase v) (a := i)
    omega
  obtain ⟨g, hg⟩ := Finset.card_pos.1 h2
  obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hg
  obtain ⟨h6, h7⟩ := Finset.mem_erase.1 h5
  exact ⟨g, h6, h4, SevenSeenService.mem_half.1 h7⟩

/-- **These places are no service**, whatever the colours of the leaders and of one robot `i` are taken to be. -/
theorem Row.no_service (C : Row x col e b b' l l' v a Y) (hP : ∀ j, κ j ∈ palette col) (hκ : ∀ j, j ≠ i → Foll n (x j).1 → κ j = col j) :
    ¬ InService n (palette col) (Shown x κ s) Ξ := fun hI => by
  have good : ∀ f, Foll n (x f).1 → Own b (x f).1 → (x f).2 - s = Ξ ∨ (x f).2 - s = Ξ - ((rk (palette col) (κ f) : ℝ) + 1 / 2) := fun f hf ho => by
    rcases hI.2.1 _ (Shown.mem f) hf with (h1 | h1) | ⟨β', hβ, hog, -, q₁, hq₁, hw, h1⟩
    · exact .inl h1
    · exact .inr h1
    · exfalso
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq₁
      obtain rfl := own_unique hβ C.lead.1 (C.tm.onCol hf) hog ho
      obtain rfl := C.tm.lead_one ⟨hβ, hw⟩ C.lead
      exact SevenMixed.sig_off hβ (C.tm.onCol hf) hog hf (rk_pos (hP f)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans C.home)
  have h1 := SevenLastMono.service_high (hI.2.2 b' C.lead'.1 _ (Shown.mem l') C.lead'.2)
  have h1 : Ξ - 1 / 3 ≤ (x l').2 - s := h1
  have h2 := C.low
  obtain ⟨g, gv, gi, hg, og⟩ := C.beside i
  have h3 := good g hg og
  rw [hκ g gi hg, C.one g gv hg, C.lvl g gv hg og] at h3
  have r0 : (0 : ℝ) ≤ rk (palette col) a := Nat.cast_nonneg _
  have r1 : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col v) := by exact_mod_cast C.lt
  obtain ⟨v1, v2⟩ := abs_le.1 C.vb
  rcases h3 with h3 | h3
  swap
  · linarith
  rcases good v C.fv C.ov with h4 | h4
  · linarith
  · rcases Nat.lt_or_ge (rk (palette col) (κ v) + rk (palette col) a) (rk (palette col) (col v)) with h5 | h5
    · have h5 : (rk (palette col) (κ v) : ℝ) + rk (palette col) a + 1 ≤ rk (palette col) (col v) := by exact_mod_cast h5
      linarith
    · have h5 : (rk (palette col) (col v) : ℝ) ≤ rk (palette col) (κ v) + rk (palette col) a := by exact_mod_cast h5
      linarith

/-- **With `l'` strictly inside they are no final phase either.** -/
theorem Row.no_final (C : Row x col e b b' l l' v a Y) (hin : (x l').1 ≠ b') :
    ¬ InFinal n (palette col) (Shown x κ s) Ξ := fun hF => by
  rcases hF.2 b' C.lead'.1 _ (Shown.mem l') C.lead'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hr, h | ⟨-, h, -⟩⟩
  · exact hin h
  · exact hin (congrArg Prod.fst h)
  · exact hin h
  · obtain ⟨g, gv, -, hg, og⟩ := C.beside v
    have h3 : (x g).2 - s = Ξ - ((rk (palette col) (κ g) : ℝ) + 1 / 2) := hr _ (Shown.mem g) hg
    rw [C.lvl g gv hg og] at h3
    have h1 : Ξ - 1 / 3 ≤ (x l').2 - s := SevenLastMono.service_high h
    have r0 : (0 : ℝ) ≤ rk (palette col) (κ g) := Nat.cast_nonneg _
    have h2 := C.low
    linarith
  · exact hin h

theorem shown_seen (p : Fin n) (c : Fin m) : Shown x (fun j => if j = p then c else col j) 0 = seenBy col x p c := by
  unfold Shown
  exact Finset.image_congr fun j _ => by simp only [sub_zero]

/-- **A good view of a leader is a final one for the height `top`.** -/
theorem Row.view (C : Row x col e b b' l l' v a Y) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ c ∈ palette col, InFinal n (palette col) (seenBy col x p c) (top col a Y) := by
  obtain ⟨c, hc, -, Ξ, hI | hF⟩ := hS
  · refine absurd ?_ (C.no_service (κ := fun j => if j = p then c else col j) (i := p) (s := 0) (Ξ := Ξ) (fun j => ?_) fun j hj _ => ite_eq_right hj)
    · rw [shown_seen]; exact hI
    · split_ifs
      · exact hc
      · exact mem_palette col j
  refine ⟨c, hc, ?_⟩
  obtain ⟨g, gv, -, hg, og⟩ := C.beside v
  obtain ⟨g', gv', gg, hg', og'⟩ := C.beside g
  have lev_g : ∀ {g}, g ≠ v → Foll n (x g).1 → Own b (x g).1 → lev col x g = top col a Y := fun {g} h1 h2 h3 => by
    unfold lev top; rw [C.one g h1 h2, C.lvl g h1 h2 h3]
  by_cases hX : top col a Y = Ξ
  · rw [hX]; exact hF
  exfalso
  have call : ∀ {g}, g ≠ v → Foll n (x g).1 → Own b (x g).1 → ∃ β', Base n β' ∧ ((top col a Y < Ξ ∧ β' = b) ∨ (Ξ < top col a Y ∧ β' = b')) ∧
      ∀ k, k ≠ v → Foll n (x k).1 → |(x g).1 - β'| ≤ |(x k).1 - β'| := fun {g} h1 h2 h3 => by
    obtain ⟨β', q, hq, -, h4, h5⟩ := SevenSeenInside.final_off hF (inner_of C.tm h2) (ne_of C.tm h2 hp) (by rw [lev_g h1 h2 h3]; exact hX)
    rw [lev_g h1 h2 h3] at h5
    refine ⟨β', hq.1, ?_, fun k hk hf => h4 k (ne_of C.tm hf hp) (inner_of C.tm hf) ((C.one k hk hf).trans (C.one g h1 h2).symm)⟩
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact .inl ⟨h5, own_unique hq.1 C.lead.1 (C.tm.onCol h2) h6 h3⟩
    · refine .inr ⟨h5, ?_⟩
      rcases C.lead_or hq with ⟨rfl, -⟩ | ⟨h, -⟩
      · exact absurd h3 h6
      · exact h
  obtain ⟨β₁, hβ, h1, h2⟩ := call gv hg og
  obtain ⟨β₂, -, h3, h4⟩ := call gv' hg' og'
  obtain rfl : β₁ = β₂ := by
    rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h3 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · rfl
    · linarith
    · linarith
    · rfl
  exact gg (C.tm.foll_inj hg' hg (dist_one C.even hβ (C.tm.onCol hg') (C.tm.onCol hg) (le_antisymm (h4 g gv hg) (h2 g' gv' hg'))))

theorem gap_top (h : col i = a) : gap col x (top col a Y) i = (x i).2 - Y := by
  unfold gap rowOf row top; rw [h]; ring

theorem gap_v : gap col x (top col a Y) v = (x v).2 - (Y + rk (palette col) a - rk (palette col) (col v)) := by
  unfold gap rowOf row top; ring

/-- **When `l'` is below `Y`, the leader `l` has no good view.** -/
theorem Row.blind (C : Row x col e b b' l l' v a Y) (hlow : (x l').2 < Y) : ¬ Snd col x l := fun hS => by
  obtain ⟨c, -, hF⟩ := C.view C.lead hS
  have ll : l' ≠ l := fun h => C.ne (C.tm.lead_base C.lead (h ▸ C.lead'))
  have m' : (x l', a) ∈ seenBy col x l c := by have := SevenSeenInside.mem_seenBy (col := col) (x := x) (a := c) ll; rwa [C.cl'] at this
  have r0 : (0 : ℝ) ≤ rk (palette col) a := Nat.cast_nonneg _
  have t1 : row (top col a Y) (rk (palette col) a) = Y := by unfold row top; ring
  rcases hF.2 b' C.lead'.1 _ m' C.lead'.2 with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨-, h | ⟨h, -⟩⟩
  · have h : (x l').2 = row (top col a Y) (rk (palette col) a) := h
    rw [t1] at h; exact hlow.ne h
  · have h : (x l').2 = top col a Y := congrArg Prod.snd h
    unfold top at h; linarith
  · have h : row (top col a Y) (rk (palette col) a) ≤ (x l').2 := h
    rw [t1] at h; exact hlow.not_ge h
  · have h : top col a Y - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
    unfold top at h; linarith
  · obtain ⟨g, gv, -, hg, -⟩ := C.beside v
    exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm hg C.lead)) hg (C.one g gv hg)

/-- A follower in the half of `l'`. -/
theorem Row.other (C : Row x col e b b' l l' v a Y) : ∃ g, g ≠ v ∧ Foll n (x g).1 ∧ Own b' (x g).1 := by
  have h3 := SevenLateSignals.half_three C.tm C.even C.n8 C.lead'.1
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (by omega : 0 < (SevenSeenService.halfOf x b').card)
  obtain ⟨h1, h2⟩ := SevenSeenService.mem_half.1 hg
  exact ⟨g, fun h => C.ne (own_unique C.lead.1 C.lead'.1 (C.tm.onCol C.fv) C.ov (h ▸ h2)), h1, h2⟩

/-- A follower of the half of `l`, not `v`, is the caller of no leader. -/
theorem Row.no_caller (C : Row x col e b b' l l' v a Y) (hg : Foll n (x g).1) (gv : g ≠ v) (og : Own b (x g).1) (hp : Leads x β p) : ¬ Caller col x β p g := fun ⟨_, h1, h2⟩ => by
  rw [C.one g gv hg] at h1
  rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [C.cl] at h1
    have := C.lt
    rw [h1] at this; exact lt_irrefl _ this
  obtain ⟨g', gv', hg', og'⟩ := C.other
  have h3 := h2 g' hg' ((C.one g' gv' hg').trans C.cl'.symm)
  have hu := abs_le.1 (onCol_abs (C.tm.onCol hg))
  have hu' := abs_le.1 (onCol_abs (C.tm.onCol hg'))
  have key : (x g).1 = (x g').1 := by
    have h4 := (base_even C.even).1 C.lead.1
    have h5 := (base_even C.even).1 C.lead'.1
    have h6 := C.ne
    have h0 := SevenRowGroups.half_pos C.tm.n5
    have og : 0 ≤ (x g).1 * b := og
    have og' : 0 ≤ (x g').1 * β := og'
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
    · exact absurd (h4.trans h5.symm) h6
    · rw [h4] at og; rw [h5] at og' h3
      have a1 : 0 ≤ (x g).1 := nonneg_of_mul_nonneg_left og h0
      have a2 : (x g').1 ≤ 0 := by nlinarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h3
      linarith
    · rw [h4] at og; rw [h5] at og' h3
      have a1 : (x g).1 ≤ 0 := by nlinarith
      have a2 : 0 ≤ (x g').1 := nonneg_of_mul_nonneg_left og' h0
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h3
      linarith
    · exact absurd (h4.trans h5.symm) h6
  exact C.ne (own_unique C.lead.1 C.lead'.1 (C.tm.onCol hg) og (key ▸ og'))

/-- There is no homecoming, as `v` is not at the height of the others. -/
theorem Row.no_home (C : Row x col e b b' l l' v a Y) : ¬ ∃ H, HomeX x H := fun ⟨H, h⟩ => by
  obtain ⟨g, gv, -, hg, og⟩ := C.beside v
  have h1 := h.1 g (inner_of C.tm hg)
  have h2 := h.1 v (inner_of C.tm C.fv)
  have r1 : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col v) := by exact_mod_cast C.lt
  have h3 := (abs_le.1 C.vb).2
  have h4 := (abs_le.1 C.vb).1
  rw [C.lvl g gv hg og] at h1
  linarith

theorem Row.level_gap (C : Row x col e b b' l l' v a Y) : ∃ f, Foll n (x f).1 ∧ gap col x (top col a Y) f = 0 := by
  obtain ⟨g, gv, -, hg, og⟩ := C.beside v
  exact ⟨g, hg, by rw [gap_top (C.one g gv hg), C.lvl g gv hg og, sub_self]⟩

/-- **A *Look* of `l` with a good view keeps it on its base column.** -/
theorem Row.look (C : Row x col e b b' l l' v a Y) (hT : Turn col x l ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) : z.1 = b := by
  obtain ⟨c, hc, hF⟩ := C.view C.lead hS
  obtain ⟨zt, β, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead hT C.no_home hW C.inn hc hF C.level_gap
  have h1 : zt.1 = b := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, C.home]; ring

/-- **A *Look* of `l'` below `Y` with a good view keeps it below `Y`.** -/
theorem Row.look' (C : Row x col e b b' l l' v a Y) (hlow : (x l').2 < Y) (hT : Turn col x l' ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l') : z.2 < Y := by
  obtain ⟨c, hc, hF⟩ := C.view C.lead' hS
  have r0 : (0 : ℝ) ≤ rk (palette col) a := Nat.cast_nonneg _
  have r1 : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col v) := by exact_mod_cast C.lt
  have t1 : row (top col a Y) (rk (palette col) a) = Y := by unfold row top; ring
  have ll : l ≠ l' := fun h => C.ne (C.tm.lead_base (h ▸ C.lead) C.lead')
  have hx : (x l').1 = b' := by
    by_contra h
    exact C.no_final (κ := fun j => if j = l' then c else col j) (s := 0) h (by rw [shown_seen]; exact hF)
  have mv := SevenSeenInside.mem_seenBy (col := col) (x := x) (a := c) (ne_of C.tm C.fv C.lead')
  have ml : (x l', c) ∈ seenBy col x l' c := Finset.mem_image.2 ⟨l', Finset.mem_univ _, by simp⟩
  have place := hF.2 b' C.lead'.1 _ ml C.lead'.2
  have reach : ¬ Reach n (palette col) (seenBy col x l' c) b' (top col a Y) (x l') := fun h => by
    have h : top col a Y - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
    unfold top at h; linarith
  have notop : (x l').2 ≠ top col a Y := fun h => by unfold top at h; linarith
  obtain ⟨g, gv, -, hg, og⟩ := C.beside v
  have mg := SevenSeenInside.mem_seenBy (col := col) (x := x) (a := c) (ne_of C.tm hg C.lead')
  have ca : c ≠ a := by
    rintro rfl
    rcases place with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨-, h | ⟨h, -⟩⟩
    · have h : (x l').2 = row (top col c Y) (rk (palette col) c) := h
      rw [t1] at h; exact hlow.ne h
    · exact notop (congrArg Prod.snd h)
    · have h : row (top col c Y) (rk (palette col) c) ≤ (x l').2 := h
      rw [t1] at h; exact hlow.not_ge h
    · exact reach h
    · exact h _ mg hg (C.one g gv hg)
  -- only `v` can be off its row
  have flat : ∀ f, f ≠ v → Foll n (x f).1 → gap col x (top col a Y) f = 0 := fun f fv hf => by
    by_contra h
    obtain ⟨β', q, hq, h1, -⟩ := SevenSeenInside.final_off hF (inner_of C.tm hf) (ne_of C.tm hf C.lead') (by rw [← sub_ne_zero, lev_gap]; exact h)
    rw [C.one f fv hf] at h1
    rcases C.lead_or hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [ite_eq_right ll, C.cl] at h1
      have := C.lt
      rw [h1] at this; exact lt_irrefl _ this
    · rw [ite_eq_left rfl] at h1; exact ca h1
  obtain ⟨zt, β, b0, b1, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead' hT C.no_home hW C.inn hc hF C.level_gap
  have h1 : zt.2 < Y := by
    rcases h with ⟨h | ⟨β', q, hq, hne, hall⟩, -⟩ | ⟨-, -, ⟨f, hf, hfu, h⟩ | ⟨hno, ⟨h, -⟩ | ⟨-, hk⟩⟩⟩
    · exact absurd hx h
    · rcases C.lead_or hq with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact absurd C.cl.symm (hall v C.fv)
      · exact absurd h hne
    · obtain rfl : f = v := by
        by_contra hfv
        have h0 := flat f hfv hf
        rcases hfu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h0] at h <;> norm_num at h
      rw [h]
      have : rowOf col (top col a Y) f = Y + rk (palette col) a - rk (palette col) (col f) := by unfold rowOf row top; ring
      rw [this]; linarith
    · rw [h]; exact hlow
    · exfalso
      rcases place with ⟨-, -, h⟩ | h | ⟨-, -, -, q, hq, hqf, hqc, hcall, hoff⟩ | ⟨-, h | ⟨h, -⟩⟩
      · exact hk _ (rk_pos hc) (rk_le _ _) h
      · exact notop (congrArg Prod.snd h)
      · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
        have hfl : f ≠ l' := ne_of C.tm hqf C.lead'
        have e1 : (if f = l' then c else col f) = col f := ite_eq_right hfl
        rw [e1] at hqc hoff hcall
        have hoff : |gap col x (top col a Y) f| = 1 / 4 := hoff
        obtain rfl : f = v := by
          by_contra hfv
          rw [flat f hfv hqf] at hoff; norm_num at hoff
        obtain ⟨-, -, ⟨-, h⟩ | ⟨h, h'⟩⟩ := hcall
        · exact C.ne (own_unique C.lead.1 C.lead'.1 (C.tm.onCol C.fv) C.ov h)
        · have h : 0 < gap col x (top col a Y) f := h
          rw [abs_of_pos h] at hoff
          exact hno ⟨f, C.fv, .inr ⟨h', hoff⟩⟩
      · exact reach h
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hc
        rcases C.tm.foll_or j with hf | ⟨β', hq⟩
        · exact h _ (SevenSeenInside.mem_seenBy (ne_of C.tm hf C.lead')) hf hj
        · rcases C.lead_or hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact h _ mv C.fv (C.cl.symm.trans hj)
          · exact ca (hj.symm.trans C.cl')
  rw [ez]; unfold partWay; dsimp only
  nlinarith [mul_nonneg b0 (sub_nonneg.2 h1.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hlow.le)]

/-- **A *Look* of a follower**: a follower of the half of `l` beside `v` stays, and each other one stays within `1/4` of its row. -/
theorem Row.foll (C : Row x col e b b' l l' v a Y) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (hW : ¬ ∃ H, WaitX x H) (hg : |gap col x (top col a Y) i| ≤ 1 / 4) :
    (i ≠ v → Own b (x i).1 → z.2 = (x i).2) ∧ |gap col x (top col a Y) i + (z.2 - (x i).2)| ≤ 1 / 4 := by
  have stay : z = x i → (i ≠ v → Own b (x i).1 → z.2 = (x i).2) ∧ |gap col x (top col a Y) i + (z.2 - (x i).2)| ≤ 1 / 4 := fun h => by
    rw [h, sub_self, add_zero]; exact ⟨fun _ _ => rfl, hg⟩
  by_cases hx : (x l').1 = b'
  swap
  · rcases SevenLastBadInside.gate C.tm hW C.no_home hi hT with h | ⟨κ, hP, hκ, Ξ, h | h⟩
    · exact stay h
    · exact absurd h (C.no_service hP hκ)
    · exact absurd h (C.no_final hx)
  have home : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
    rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.home, hx]
  obtain ⟨g, gv, gi, hgf, og⟩ := C.beside i
  rcases SevenSeenOver.foll_go C.tm C.even hi hT home hg
    ⟨g, gi, hgf, by rw [gap_top (C.one g gv hgf), C.lvl g gv hgf og, sub_self], fun β p hp => C.no_caller hgf gv og hp⟩ with h | ⟨β, d, b0, b1, ez, hd⟩
  · exact stay h
  have hd' : |d| ≤ 1 / 4 := by
    rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [abs_le]
  refine ⟨fun iv oi => ?_, ?_⟩
  · have g0 : gap col x (top col a Y) i = 0 := by rw [gap_top (C.one i iv hi), C.lvl i iv hi oi, sub_self]
    have d0 : d = 0 := by
      rcases hd with ⟨-, ⟨β', p, h, -⟩, -⟩ | ⟨-, ⟨β', p, h⟩, -⟩ | ⟨h, -⟩
      · exact absurd h.2.1 (C.no_caller hi iv oi h.1)
      · exact absurd h.2.1 (C.no_caller hi iv oi h.1)
      · exact h
    rw [ez, g0, d0]; ring
  · rw [ez]
    obtain ⟨g1, g2⟩ := abs_le.1 hg
    obtain ⟨d1, d2⟩ := abs_le.1 hd'
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end static

/-! ## 7. Over time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' v g i : Fin w.1.n}
  {s t T N J : ℕ} {H Y : ℝ} {a : Fin w.1.m}

/-- What is fixed in the run: the columns and the colours. -/
structure Hues (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' v g : Fin w.1.n) (a : Fin w.1.m) : Prop where
  n8 : 8 ≤ w.1.n
  fv : ∀ t, Inner w.1.n (plc r α c t v).1 ∧ Own b (plc r α c t v).1
  fg : ∀ t, Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1
  gv : g ≠ v
  one : ∀ t i, i ≠ v → Inner w.1.n (plc r α c t i).1 → w.1.col i = a
  lt : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col v)
  cl : w.1.col l = w.1.col v
  cl' : w.1.col l' = a

/-- **The state that lasts**: `l` is on its base column or outside; beside `v` the followers of its half rest at `Y`; all followers, places and targets, are at most `1/4` from their rows; and `l'` is not above `Y`
with a target below `Y`, or it has its target outside. -/
structure Under (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' v : Fin w.1.n) (a : Fin w.1.m) (Y : ℝ) (t : ℕ) : Prop where
  rim : Rim r α c b l t
  half : ∀ i, i ≠ v → Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → (plc r α c t i).2 = Y ∧ (tgt r α c t i).2 = Y
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) (top w.1.col a Y) i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) (top w.1.col a Y) i| ≤ 1 / 4
  way : ((plc r α c t l').2 ≤ Y ∧ (tgt r α c t l').2 < Y) ∨
    (0 ≤ offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1 ∧ ((plc r α c t l').2 ≤ Y ∨ 0 < offs b' (plc r α c t l').1))

theorem gap_diff {n m : ℕ} {col : Fin n → Fin m} {x y : Fin n → ℝ × ℝ} {Ξ : ℝ} {i : Fin n} : gap col y Ξ i = gap col x Ξ i + ((y i).2 - (x i).2) := by
  unfold gap; ring

theorem not_out {β u : ℝ} (hβ : β ≠ 0) (h : offs β u ≤ 0) : ¬ Outside β u := by
  unfold Outside
  rw [ite_eq_right hβ, ← SevenReturns.offs_end hβ]; exact not_lt.2 h

/-- While no leader is outside the places are those of `Row`. -/
theorem Under.row (U : Under r α c b b' l l' v a Y t) (D : Duo r α c e b b' l l') (F : Hues r α c b l l' v g a) (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    Row (plc r α c t) w.1.col e b b' l l' v a Y := by
  have tm := SevenLastMono.team_in D z z'
  refine ⟨tm, D.even, F.n8, D.lead t, D.lead' t, D.ne, ?_, fun β p hp => ?_, (F.fv t).1.foll, (F.fv t).2, fun i iv hi => F.one t i iv (inner_of tm hi), F.lt, F.cl, F.cl',
    fun i iv hi ho => (U.half i iv (inner_of tm hi) ho).1, ?_, ?_⟩
  · exact SevenLastOutsideOld.offs_inj D.b0 ((le_antisymm z U.rim.1).trans (offs_base D.b0).symm)
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_out D.b0 z
    · exact not_out D.b0' z'
  · rw [← gap_v]; exact (U.near v (F.fv t).1).1
  · rcases U.way with h | ⟨-, -, h | h⟩
    · exact h.1
    · exact h
    · exact absurd h (not_lt.2 z')

theorem Under.no_home (U : Under r α c b b' l l' v a Y t) (F : Hues r α c b l l' v g a) : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, h⟩ => by
  have h1 := h.1 g (F.fg t).1
  have h2 := h.1 v (F.fv t).1
  have r1 : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col v) := by exact_mod_cast F.lt
  have h3 := (U.near v (F.fv t).1).1
  rw [gap_v] at h3
  obtain ⟨h3, h4⟩ := abs_le.1 h3
  rw [(U.half g F.gv (F.fg t).1 (F.fg t).2).1] at h1
  linarith

/-- A good view: no leader is outside. -/
theorem in_of_snd (D : Duo r α c e b b' l l') {p : Fin w.1.n} (hS : Snd w.1.col (plc r α c t) p) : offs b (plc r α c t l).1 ≤ 0 ∧ offs b' (plc r α c t l').1 ≤ 0 :=
  ⟨not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 p hS, not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' p hS⟩

/-- A *Look* of `l'` below `Y` has its new target below `Y`. -/
theorem Under.sink (U : Under r α c b b' l l' v a Y t) (O : Opn r α c e b b' l l' T) (F : Hues r α c b l l' v g a) (ht : t ≤ T) (hl : r.Looks t l') (h : (plc r α c t l').2 < Y) :
    (tgt r α c (t + 1) l').2 < Y := by
  have D := O.duo
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    exact (U.row D F z z').look' h (D.look hl).2.2 (O.no_wait ht) hS
  · exact (D.bad_mono hl ⟨U.no_home F, hS⟩).2.trans_lt h

/-- A *Look* of `l'` outside has its new target outside. -/
theorem Under.out (U : Under r α c b b' l l' v a Y t) (D : Duo r α c e b b' l l') (F : Hues r α c b l l' v g a) (hl : r.Looks t l') (h : 0 < offs b' (plc r α c t l').1) :
    0 < offs b' (tgt r α c (t + 1) l').1 :=
  (lt_min (by norm_num) h).trans_le (D.bad_mono hl ⟨U.no_home F, SevenMixed.out_not_snd (D.lead' t) h D.b0' l'⟩).1

/-- **It lasts**, while the start is open. -/
theorem Under.next (U : Under r α c b b' l l' v a Y t) (O : Opn r α c e b b' l l' T) (F : Hues r α c b l l' v g a) (ht : t ≤ T) : Under r α c b b' l l' v a Y (t + 1) := by
  have D := O.duo
  have hW := O.no_wait ht
  have foll : ∀ i, Inner w.1.n (plc r α c t i).1 →
      ((i ≠ v → Own b (plc r α c t i).1 → (plc r α c (t + 1) i).2 = Y ∧ (tgt r α c (t + 1) i).2 = Y) ∧
        |gap w.1.col (plc r α c (t + 1)) (top w.1.col a Y) i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c (t + 1)) (top w.1.col a Y) i| ≤ 1 / 4) := fun i hi => by
    obtain ⟨n1, n2⟩ := U.near i hi
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · have e1' : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
      refine ⟨fun iv oi => ?_, ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := U.half i iv hi oi
        rw [e1', e2, h1, h2]; exact ⟨by ring, rfl⟩
      · rw [gap_diff (x := plc r α c t), e1']
        rw [gap_diff (x := plc r α c t)] at n2
        obtain ⟨n1, n1'⟩ := abs_le.1 n1
        obtain ⟨n2, n2'⟩ := abs_le.1 n2
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
      · rw [gap_diff (x := tgt r α c t), e2, sub_self, add_zero]; exact n2
    · have key : (i ≠ v → Own b (plc r α c t i).1 → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) ∧
          |gap w.1.col (plc r α c t) (top w.1.col a Y) i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2)| ≤ 1 / 4 := by
        have still : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → (i ≠ v → Own b (plc r α c t i).1 → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) ∧
            |gap w.1.col (plc r α c t) (top w.1.col a Y) i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2)| ≤ 1 / 4 := fun hp h => by
          rw [SevenLastInsideOld.out_still O ht hi hT hp h, sub_self, add_zero]; exact ⟨fun _ _ => rfl, n1⟩
        rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
        · exact still (D.lead t) z
        rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
        · exact still (D.lead' t) z'
        exact (U.row D F z z').foll hi.foll hT hW n1
      rw [e1]
      refine ⟨fun iv oi => ?_, n1, by rw [gap_diff (x := plc r α c t)]; exact key.2⟩
      have h1 := (U.half i iv hi oi).1
      exact ⟨h1, (key.1 iv oi).trans h1⟩
  refine ⟨?_, fun i iv hi ho => ?_, fun i hi => (foll i (D.inner t hi)).2, ?_⟩
  · by_cases hS : r.Looks t l ∧ Snd w.1.col (plc r α c t) l
    · obtain ⟨hl, hS⟩ := hS
      obtain ⟨z, z'⟩ := in_of_snd D hS
      obtain ⟨-, e1, hT⟩ := D.look hl
      have h1 := (U.row D F z z').look hT hW hS
      unfold Rim
      rw [e1, h1, offs_base D.b0]
      exact ⟨U.rim.1, le_rfl, fun h => absurd h (not_lt.2 z)⟩
    · by_cases hl : r.Looks t l
      · exact SevenLastMono.rim_quiet D.symm U.rim ⟨U.no_home F, fun h => hS ⟨hl, h⟩⟩
      · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
        · exact SevenLastMono.rim_move D.symm U.rim b0 b1 e1 e2
        · exact absurd h hl
  · have hi' := D.inner t hi
    rw [← D.column (t := t + 1) t hi] at ho
    exact (foll i hi').1 iv ho
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have e1' : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
      have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
        rw [e1]; exact SevenReturns.offs_mix D.b0' _ _ _
      rw [e2, e1', e3]
      rcases U.way with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨by nlinarith, h2⟩
      · refine .inr ⟨by nlinarith, h2, ?_⟩
        rcases b0.eq_or_lt with rfl | b0
        · rw [zero_mul, add_zero, zero_mul, add_zero]; exact h3
        · exact .inr (by nlinarith [mul_pos b0 h2, mul_nonneg (sub_nonneg.2 b1) h1])
    · rw [e1]
      rcases U.way with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · rw [e0] at h2
        exact .inl ⟨h1, U.sink O F ht hl h2⟩
      · rw [e0] at h2
        exact .inr ⟨h1, U.out D F hl h2, h3⟩

/-- **From such a state an open run has less than `J + N + 5` epochs.**  In one epoch `l'` leaves the height `Y` or comes outside, and from then on `l` has no good view. -/
theorem Under.ends (U : Under r α c b b' l l' v a Y s) (O : Opn r α c e b b' l l' T) (F : Hues r α c b l l' v g a) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E l'
  have und : ∀ t, s ≤ t → t ≤ T → Under r α c b b' l l' v a Y t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => U
    | succ t ht ih => exact fun h => (ih (by omega)).next O F (by omega)
  have gone : ∀ t, q ≤ t → t ≤ T → ((plc r α c t l').2 < Y ∧ (tgt r α c t l').2 < Y) ∨ (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      rw [q3, q4]
      exact U.way.imp (fun h => ⟨h.2, h.2⟩) fun h => ⟨h.2.1, h.2.1⟩
    | succ t ht ih =>
      intro h
      have ih := ih (by omega)
      have V := und t (by omega) (by omega)
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · have e1' : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
        have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
          rw [e1]; exact SevenReturns.offs_mix D.b0' _ _ _
        rw [e2, e1', e3]
        have mix : ∀ {p z : ℝ}, 0 < p → 0 < z → 0 < p + β * (z - p) := fun {p z} h1 h2 => by
          rcases b1.eq_or_lt with rfl | b1
          · linarith
          · nlinarith [mul_nonneg b0 h2.le, mul_pos (sub_pos.2 b1) h1]
        rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨by have := mix (sub_pos.2 h1) (sub_pos.2 h2); linarith, h2⟩
        · exact .inr ⟨mix h1 h2, h2⟩
      · rw [e1]
        rcases ih with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact .inl ⟨h1, V.sink O F (by omega) hl h1⟩
        · exact .inr ⟨h1, V.out D F hl h1⟩
  refine SevenLastMono.blind_beside (g := g) (y := Y) O.symm hB (fun t ht => (hR t ht).symm) (N := N) (by linarith) (F.fg 0).1 J u (und u (by omega) (by omega)).rim
    (fun τ m1 m2 => (und τ (by omega) m2).no_home F) (fun τ m1 m2 _ hS => ?_) (fun τ m1 m2 => (und τ (by omega) m2).half g F.gv (F.fg τ).1 (F.fg τ).2) ?_ hE
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    rcases gone τ (by omega) m2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact ((und τ (by omega) m2).row D F z z').blind h hS
    · exact absurd h (not_lt.2 z')
  · have h1 := ((hR u huT).1 g (F.fg u).1).2.1
    rw [((und u (by omega) huT).half g F.gv (F.fg u).1 (F.fg u).2).1] at h1
    linarith

/-- **The state `Left` at `t`**, the hypothesis of the main theorem: both leaders are exactly on their base columns.  All followers beside `v` have one colour `a`, which is the colour of `l'`; `v` has the colour of `l`,
of a greater rank, and is in the half of `l`.  The followers of this half beside `v` rest at `Y`; each follower, place and target, is at most `1/4` from its row under the height for which `Y` is the row of `a`.
The leader `l'` is not above `Y`, and its target is below `Y` (as each target strictly inside on a ray under `Y`), or outside.  The target of `l` is not inside. -/
structure Left (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' v : Fin w.1.n) (a : Fin w.1.m) (Y : ℝ) (t : ℕ) : Prop where
  home : (plc r α c t l).1 = b
  home' : (plc r α c t l').1 = b'
  aim : 0 ≤ offs b (tgt r α c t l).1
  low : (plc r α c t l').2 ≤ Y
  aim' : (tgt r α c t l').2 < Y ∨ 0 < offs b' (tgt r α c t l').1
  fv : Inner w.1.n (plc r α c t v).1
  ov : Own b (plc r α c t v).1
  one : ∀ i, i ≠ v → Inner w.1.n (plc r α c t i).1 → w.1.col i = a
  lt : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col v)
  cl : w.1.col l = w.1.col v
  cl' : w.1.col l' = a
  half : ∀ i, i ≠ v → Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → (plc r α c t i).2 = Y ∧ (tgt r α c t i).2 = Y
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) (top w.1.col a Y) i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) (top w.1.col a Y) i| ≤ 1 / 4

/-- **From the state `Left` the start is over in time**, whatever the scheduler does. -/
theorem over_of_left (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : Left r α c b b' l l' v a Y t) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hno ⟨u, hu, h⟩⟩
  have z : offs b (plc r α c t l).1 = 0 := by rw [K.home]; exact offs_base D.b0
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [K.home']; exact offs_base D.b0'
  have tm := SevenLastMono.team_in D z.le z'.le
  obtain ⟨g, gv, hg, og⟩ : ∃ g, g ≠ v ∧ Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 := by
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have h4 := Finset.pred_card_le_card_erase (s := SevenSeenService.halfOf (plc r α c t) b) (a := v)
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (by omega : 0 < ((SevenSeenService.halfOf (plc r α c t) b).erase v).card)
    obtain ⟨h5, h6⟩ := Finset.mem_erase.1 hg
    obtain ⟨h7, h8⟩ := SevenSeenService.mem_half.1 h6
    exact ⟨g, h5, inner_of tm h7, h8⟩
  have F : Hues r α c b l l' v g a := ⟨n8, fun u => ⟨D.inner u K.fv, by rw [D.column u K.fv]; exact K.ov⟩, fun u => ⟨D.inner u hg, by rw [D.column u hg]; exact og⟩, gv,
    fun u i iv hi => K.one i iv (D.inner t hi), K.lt, K.cl, K.cl'⟩
  have U : Under r α c b b' l l' v a Y t := ⟨⟨z.ge, K.aim, fun h => absurd h (not_lt.2 z.le)⟩, K.half, K.near, K.aim'.imp (fun h => ⟨K.low, h⟩) fun h => ⟨z'.ge, h, .inl K.low⟩⟩
  exact U.ends O F hH hN hJ hE

end time

/-! ## 8. The run of item 1 is over in time -/

section both

variable {δ : ℝ}

/-- **The state of item 1 is reached, and it does not refute the revision**: a run and a time `t` as in `inside_reached`, and the start is over after `J + N + 5` epochs from `t` at the latest.  It leaves out of `inside_reached` the frame (`IsFrame`), the equalities `plc r 1 0 0 = first`, `tgt r 1 0 0 = first`, the bound `offs β (plc r 1 0 0 p).1 ≤ 0` on the leaders at the start, and `tgt r 1 0 (t + 1) = st D (7 / 2, -1) (-(5 / 4))`; it adds the bounds `22 + 2 δ ≤ N δ`, `27 ≤ J δ` and the epochs. -/
theorem reached_over (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (r : Run five8 twice δ first (cells8 ends_I)) (t : ℕ) (D : ℝ × ℝ),
    Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧
      Inside D ∧ plc r 1 0 t = st W E (-(5 / 4)) ∧ tgt r 1 0 t = st D E (-(5 / 4)) ∧
      ∀ N J T : ℕ, 22 + 2 * δ ≤ N * δ → 27 ≤ J * δ → r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T → ∃ u ≤ T, Over r 1 0 u := by
  obtain ⟨r, t, D, hD, hF, ⟨h0, -⟩, -, h1, h2, h3, h4, h5, h6, -⟩ := inside_reached hδ hδ'
  refine ⟨r, t, D, hD, h1, h2, h3, h4, h5, h6, fun N J T hN hJ hE => ?_⟩
  have κ2 : (((palette hue).card : ℕ) : ℝ) = 2 := by rw [card8]; norm_num
  have hc : Cells (st W E (-(5 / 4))) (Equiv.refl _) := cells8 ends_E
  have top0 : top hue 0 0 = 3 / 2 := by unfold top; rw [rk0]; norm_num
  have fo : ∀ {i : Fin 8}, Inner 8 (st W E (-(5 / 4)) i).1 → i ≠ 0 ∧ i ≠ 7 := fun {i} hi => fol8.1 ((fol_iff five8 hc).2 hi)
  have near : ∀ (L R : ℝ × ℝ) (i : Fin 8), i ≠ 0 ∧ i ≠ 7 → |gap hue (st L R (-(5 / 4))) (top hue 0 0) i| ≤ 1 / 4 := fun L R i hi => by
    rw [top0]; unfold gap
    by_cases h : i = 6
    · subst h; rw [rO1 _ (by decide), show (st L R (-(5 / 4)) 6).2 = -(5 / 4) from rfl]; norm_num [abs_le]
    · rw [rO0 _ (hue_0 hi h), flat hi (.inl h)]; norm_num
  refine over_of_left (H := 1 / 8) (N := N) (J := J) (Y := 0) (a := (0 : Fin 2)) (v := (6 : Fin 8)) hD (le_refl 8) hF ⟨by norm_num, fun g => ?_⟩ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hE
  · rw [h0]
    have : 0 ≤ (first g).2 := by
      by_cases g0 : g = 0
      · subst g0; exact le_rfl
      by_cases g7 : g = 7
      · subst g7; show (0 : ℝ) ≤ 1 / 8; norm_num
      · rw [flat ⟨g0, g7⟩ (.inr rfl)]
    constructor
    · show (1 / 8 : ℝ) ≤ _; linarith
    · show (0 : ℝ) ≤ _; linarith
  · show 1 / 8 + 6 * (((palette hue).card : ℕ) : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1)
    rw [κ2, div_one]; linarith
  · show 1 / 8 + 8 * (((palette hue).card : ℕ) : ℝ) + 10 ≤ J * (δ / 1)
    rw [κ2, div_one]; linarith
  · rw [h5]; rfl
  · rw [h5]; rfl
  · rw [h6, st_7, offs_r]; show (0 : ℝ) ≤ 7 / 2 - 7 / 2; norm_num
  · rw [h5]; exact le_rfl
  · rw [h6, st_0]; exact .inl h4.2.2
  · rw [h5]; exact (fol_iff five8 hc).1 (fol8.2 (by decide))
  · rw [h5]; show (0 : ℝ) ≤ 5 / 2 * (7 / 2); norm_num
  · rw [h5]; exact fun i h6 hi => hue_0 (fo hi) h6
  · show rk (palette hue) 0 < rk (palette hue) (hue 6)
    rw [show hue 6 = 1 by decide, rk0, rk1]; norm_num
  · show hue 7 = hue 6; decide
  · show hue 0 = 0; decide
  · rw [h5, h6]; exact fun i h6 hi _ => ⟨flat (fo hi) (.inl h6), flat (fo hi) (.inl h6)⟩
  · rw [h5, h6]; exact fun i hi => ⟨near _ _ i (fo hi), near _ _ i (fo hi)⟩

end both

end SevenLastHomeOld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
