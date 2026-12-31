module

public import MobilityMatters.Survey.Separation.Async.SevenOddLeft
public import MobilityMatters.Survey.Separation.Async.SevenOddLoose

/-!
# Seventh revision, odd teams, two colours: after an entry two followers can have old targets that are too low

Task 7519 asks for an invariant that uses the `Entry`: *after an `Entry` there are never two followers of the first rank with old targets that are both wrong calls, or, if
there are, the run ends within a constant times `epochs`*.  **The first half is false.**  This file proves the counterexample, for seven robots.  The second half is open.

**Result** (`two_wrong_calls`).  Seven robots, two colours, spacing `1`, `δ ≤ 1/100`; the leader and the followers in the columns `-3, -2, 3` have rank `2`, the followers in the
columns `-1, 1, 2` have rank `1`.  There is an admitted run from idle robots with an `Entry` at a time `s`, a state `SevenOddEnter.Held` at a time `t₁`, no crowd before `t₁`,
and a time `t ≥ t₁` at which

* the followers in the columns `-1` and `1` are both pending, and both targets are below their right rows under every level `V ≥ W - 1/2`;
* the four other followers are on the level `W`, not served;
* the leader is on the signal point of column `1` for the wrong rank `2` under `W`;
* the state is not `SevenOddLeft.Closed`.  This is shown at the time `t` only, not for the times before or after it.

**What this does not say.**  Nothing is claimed about the length of such a run.  `SevenOddLeft.LooseTwo` is **not** refuted and not proved.  The two followers are not on
their rows with the leader at home, so this is not the start of `SevenOddLast.endless`, and it is not shown that this start is reached.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals.  The program is our seventh revision
(`RevisedSeven`), not the program of the paper.  The run, the numbers and the states are ours and are not in the paper.

## The run

Write `D k = sin (kπ/14) / 3` and `C k = cos (kπ/14) / 3`, `Z = D 1 - D 2` (about `-0.07`) and `W = Z - 1/100`.  Rule W allows `1/10`.  Call `a` the follower in column `-1`
(robot `2`), `c` the one in column `1` (robot `4`).

1. The leader (robot `3`) is on its way from `-3/5` to the middle and passes `-2/5`.  All followers but `a` look and get targets by rule W: `c` is stopped at `Z`, the others at `W`.
2. The leader is stopped at the abscissa `-C 2`, looks, goes straight down and is stopped at the signal point of `a` for the **wrong** rank `2` under `0`.  `a` obeys: target `-5/2`.
3. `a` passes its row under `Z`.  The leader sees no level, goes sideways and is stopped at the signal point of `a` for its right rank under `Z`.  The others come to `Z`.
4. The view is sound (this is the good *Look* of `Held`).  The leader goes home to `(0, Z)`, and then calls `c` with the **right** rank; `c` rests on its row under `Z`.
5. The leader goes home, and then towards the signal point of column `2`.  It is stopped at the height `W - D 2`.
6. The others come to `W`, and `a` passes its row under `W`.  Only `c` rests on a row of `Z`, so the leader sees no level and goes sideways, at the same height.
7. It is stopped at the signal point of `c` for the **wrong** rank `2` under `W`.  All others are right for `W`, so the gate of `c` is open: `c`, which was served, obeys again, and
   gets the target `W - 5/2`.

The step that a proof of the first half would have to exclude is 7: **a follower that is served and rests on its row is called again**, after a fall of the level by any small amount.
The whole run costs `D 2 - D 1 + 1/100` of the height of rule W, less than `1/10`.

## What is missing for `LooseTwo`

* The second half of (1): from two old targets that are too low, the end of the run within a constant times `epochs`.
* (2), a bound on the number of epochs until the leader is at a place of a service or the state is `Closed`.
* By hand, not proved: for `n ≥ 7` the other followers have no old target after one epoch, they rest and fix the level, so the round of `endless` (`n = 5`) should not go on.

## Status

| statement | status | hypotheses |
|---|---|---|
| `goes_first`: from home the leader goes to the nearest follower off its row, and of two equally near ones to that on the side `σ = 1` | PROVED | odd `n`, `Team` (so `n ≥ 5`), a frame, `l` leads and is on `(0, Ξ)`, `Serve` and `InOrder` at rest |
| `two_low`: the steps 2-7 as a chain of literal events | PROVED | `n = 7`, the colours above, `0 ≤ q ≤ 1/100` (`q` is the least distance before an early stop) |
| `not_closed`: the last state is not `Closed` | PROVED | the places and targets of that state |
| `two_wrong_calls`: the same in an admitted run after an `Entry` | PROVED | `n = 7`, the colours above, spacing `1`, `0 < δ ≤ 1/100` |
| (1), first half, "never two" | REFUTED by `two_wrong_calls` | |
| (1), second half, "or the run ends in time" | OPEN | |
| (2) and `LooseTwo` | OPEN, not attempted in Lean | |
| the same run, with `1/200` in place of `1/100`, for `n = 5, 7, 9, 11, 13` | checked by a program only | long double, tolerance `1e-11` |

## Search

Evidence, not a proof.  Random runs from an entry with a C++ port of the rules did not meet such a state: about `7.6` million runs for `n = 5, 7`, and later about `1.3` million for
`n = 9, 11, 13`.  In the runs for `n = 9, 11, 13` no low target was pending at a place of a service, so they said nothing.  The run above was found by hand and then
checked with the same port, every step, for `n = 5, 7, 9, 11, 13` (with the second fall `1/200`).  For `n = 5` it costs `0.098`, just less than `1/10`; so five robots are not an exception,
but the theorem here is for seven.

Import closure: 142 library modules.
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

namespace SevenOddEntry

open Settle (Cells lead_one)
open SevenOver (HomeX WaitX)
open SevenSideEnds (foll_of onCol_of own_zero team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View)
open SevenColumnFirst (sight_ex obeys_any)
open SevenLossRun (Act leads_of toward_down goes_down goes_wide serve_order goes_home dest_unit way_one)
open SevenIdleLoss (look_act)
open SevenOddLoose (Go Dip third_unsound)
open Six.Service (InOrder)

section first

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l p : Fin n} {col : Fin n → Fin m} {Ξ : ℝ} {Q : GridView m} {s : ℝ × ℝ}

/-- **From home the leader goes to the first follower off its row**: the nearest one, and of two equally near ones that on the side `σ = 1`. -/
theorem goes_first (ho : Odd n) (hT : Team x col e) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ)) (hS : Serve col x x Ξ)
    (hO : InOrder col x x Ξ) (hp : p ≠ l) (hpr : (x p).2 ≠ rowOf col Ξ p)
    (hf : ∀ f, f ≠ l → f ≠ p → (x f).2 ≠ rowOf col Ξ f → |(x p).1| < |(x f).1| ∨ |(x p).1| = |(x f).1| ∧ (x f).1 < (x p).1)
    (hQ : Sight (lower (x l).2 x) col l Q) (hs : GridStep 1 n (palette col) Q (x l).1 s) :
    s = ((signalFor col x 0 Ξ p).1, (signalFor col x 0 Ξ p).2 - (x l).2) := by
  have hn := hT.n5
  have fo : ∀ f, f ≠ l → Foll n (x f).1 := fun f h => foll_of ((inner_ne ho hn hc hl).2 h)
  have hT' := Six.Service.team_shift hT (x l).2
  have hO' := Six.Service.inOrder_shift (x l).2 hO
  have h0 : (lower (x l).2 x l).2 = 0 := sub_self _
  have h3 := (Six.Service.look_same hT' hO' hQ h0).1 ((look_six (σ := 1) hT' hO' hQ h0).1 hs)
  have todo : ∃ f, Six.Service.OffRow col x Ξ f := ⟨p, fo p hp, hpr⟩
  rcases h3 with ⟨hin, -⟩ | ⟨-, b', hb', hw', h3⟩
  · exact absurd hl.2 (hin 0 hl.1)
  obtain rfl := (base_odd ho).1 hb'
  have x0 : (x l).1 = 0 := by rw [hx]
  have xl2 : (x l).2 = Ξ := by rw [hx]
  rcases Six.Service.leader_go hT' (serve_shift (x l).2 hS) hQ h0 (todo.imp fun f hf => (Six.Service.offRow_shift _ f).2 hf)
    (show Leads (lower (x l).2 x) 0 l from hl) h3 with ⟨-, g, hg⟩ | ⟨-, ⟨-, q, hq, hqt, hfirst, rfl⟩ | ⟨hno, -⟩⟩ | ⟨hnb, -⟩
  · exfalso
    have hg := (Six.Service.obeys_shift _).1 hg
    obtain ⟨g1, -, -, -, g2⟩ := hg
    have gl : g ≠ l := fun h => g1 0 hl.1 (by rw [h]; unfold Near; rw [x0, sub_zero, abs_zero]; norm_num)
    have gi := (inner_ne ho hn hc hl).2 gl
    exact (SevenRow.sig_circle ho (onCol_of hn hc gi) (foll_of gi) (rk_pos (mem_palette col g)) (rk_le _ _) Ξ).2.2 (by
      have := congrArg Prod.fst g2; rw [x0] at this; exact this.symm)
  · obtain ⟨g, hg, rfl⟩ := (hQ q).1 hq
    have hgo : (x g).2 ≠ rowOf col Ξ g := ((Six.Service.offRow_shift (x l).2 g).1 ⟨hqt.1, hqt.2.2⟩).2
    have hpo := (Six.Service.offRow_shift (col := col) (x := x) (Ξ := Ξ) (x l).2 p).2 ⟨fo p hp, hpr⟩
    have hb := hfirst _ (hQ.mem hp) ⟨hpo.1, own_zero _, hpo.2⟩
    obtain rfl : g = p := by
      by_contra hgp
      have hb : |(x g).1 - 0| < |(x p).1 - 0| ∨ (|(x g).1 - 0| = |(x p).1 - 0| ∧ 1 * (x p).1 ≤ 1 * (x g).1) := hb
      rw [sub_zero, sub_zero, one_mul, one_mul] at hb
      rcases hf g hg hgp hgo with h | ⟨h, h'⟩ <;> rcases hb with k | ⟨k, k'⟩ <;> linarith
    have := Six.Service.signal_shift (col := col) (x := x) (Ξ := Ξ) (b := 0) (x l).2 g
    exact this
  · have hpo := (Six.Service.offRow_shift (col := col) (x := x) (Ξ := Ξ) (x l).2 p).2 ⟨fo p hp, hpr⟩
    exact absurd ⟨_, hQ.mem hp, hpo.1, own_zero _, hpo.2⟩ hno
  · exact absurd ⟨x0, by rw [xl2, sub_self]⟩ hnb

end first

/-! ## Seven robots -/

theorem odd7 : Odd 7 := by decide

theorem seven : 5 ≤ 7 := by norm_num

/-- The colours: the leader is robot `3`, of rank `2`; the robots `2`, `4`, `5` have rank `1`, the others rank `2`. -/
def hue : Fin 7 → Fin 2 := ![1, 1, 0, 1, 0, 0, 1]

theorem twice : ∀ i : Fin 7, ∃ j, j ≠ i ∧ hue j = hue i := by decide

theorem two_hues : ∃ i j : Fin 7, hue i ≠ hue j := ⟨0, 2, by decide⟩

theorem card_hue : (palette hue).card = 2 := by decide

theorem rk_hue (j : Fin 7) : rk (palette hue) (hue j) = (hue j : ℕ) + 1 := by
  have : palette hue = Finset.univ := by unfold palette; decide
  rw [this]; unfold rk; revert j; decide

theorem row_hue (Ξ : ℝ) (j : Fin 7) : rowOf hue Ξ j = Ξ - (((hue j : ℕ) : ℝ) + 3 / 2) := by
  show Ξ - (((rk (palette hue) (hue j) : ℕ) : ℝ) + 1 / 2) = _
  rw [rk_hue]; push_cast; ring

/-- The columns `-3, ..., 3`. -/
def seat (j : Fin 7) : ℝ := ((j : ℕ) : ℝ) - 3

/-- The leader at `L`, the followers in their columns at the heights `h`. -/
def st (L : ℝ × ℝ) (h : Fin 7 → ℝ) : Fin 7 → ℝ × ℝ := fun j => if j = 3 then L else (seat j, h j)

/-- Heights: `a` for robot `2`, `c` for robot `4`, `g` for the others. -/
def hts (a c g : ℝ) : Fin 7 → ℝ := ![g, g, a, g, c, g, g]

theorem st_l {L : ℝ × ℝ} {h : Fin 7 → ℝ} : st L h 3 = L := rfl

theorem st_f {L : ℝ × ℝ} {h : Fin 7 → ℝ} {j : Fin 7} (hj : j ≠ 3) : st L h j = (seat j, h j) := ite_eq_right hj

theorem half_seven : half 7 = 3 := by unfold half; norm_num

theorem st_cells {L : ℝ × ℝ} {h : Fin 7 → ℝ} (hL : |L.1| ≤ 1 / 2) : Cells (st L h) (Equiv.refl _) := fun j => by
  unfold FCol
  rw [half_seven]
  by_cases hj : j = 3
  · subst hj
    have e0 : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) - 3 = 0 := by norm_num
    refine .inl ⟨(base_odd odd7).2 e0, ?_⟩
    rw [e0, st_l]; unfold Wide; rw [ite_eq_left rfl]
    exact hL
  · refine .inr ⟨fun h => hj ?_, by rw [st_f hj]; rfl⟩
    have h := (base_odd odd7).1 h
    have h : ((j : ℕ) : ℝ) = (3 : ℕ) := by push_cast; exact sub_eq_zero.1 h
    exact Fin.ext (by exact_mod_cast h)

theorem st_leads {L : ℝ × ℝ} {h : Fin 7 → ℝ} (hL : |L.1| ≤ 1 / 2) : Leads (st L h) 0 3 := leads_of odd7 hL

theorem st_team {L : ℝ × ℝ} {h : Fin 7 → ℝ} (hL : |L.1| < 1 / 3) : Team (st L h) hue (Equiv.refl _) :=
  team_near seven odd7 (st_cells (by linarith)) two_hues twice (st_leads (by linarith)) (by
    rw [st_l]; unfold Near; rw [sub_zero]; exact hL)

/-- The angle of the first signal point. -/
def tau : ℝ := Real.pi / 14

def C (k : ℕ) : ℝ := Real.cos (k * tau) / 3

def D (k : ℕ) : ℝ := Real.sin (k * tau) / 3

/-- The level after the first drop. -/
def Z : ℝ := D 1 - D 2

/-- The level after the second drop. -/
def W : ℝ := Z - 1 / 100

/-- The part of the way to the signal point of robot `5` after which the leader is stopped. -/
def part : ℝ := (1 / 100 + D 2) / D 3

theorem between {a b c d x y : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ x) (h2 : x ≤ b) (h3 : 0 ≤ c) (h4 : c ≤ y) (h5 : y ≤ d) : a * c ≤ x * y ∧ x * y ≤ b * d :=
  ⟨mul_le_mul h1 h4 h3 (h0.trans h1), mul_le_mul h2 h5 (h3.trans h4) (h0.trans (h1.trans h2))⟩

/-- Bounds for the signal points. -/
theorem bounds : (0.32 ≤ C 1 ∧ C 1 ≤ 0.3255) ∧ (0.299 ≤ C 2 ∧ C 2 ≤ 0.301) ∧ (0.258 ≤ C 3 ∧ C 3 ≤ 0.262) ∧ (0.074 ≤ D 1 ∧ D 1 ≤ 0.075) ∧
    (0.144 ≤ D 2 ∧ D 2 ≤ 0.1465) ∧ (0.206 ≤ D 3 ∧ D 3 ≤ 0.211) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have t1 : 0.224 ≤ tau := by unfold tau; linarith
  have t2 : tau ≤ 0.225 := by unfold tau; linarith
  have s1 : 0.222 ≤ Real.sin tau := by
    have h := Real.sin_gt_sub_cube (x := tau) (by linarith)
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ tau) t2 3
    norm_num at this h ⊢
    linarith
  have s2 : Real.sin tau ≤ 0.225 := (Real.sin_lt (by linarith)).le.trans t2
  have c0 : 0 < Real.cos tau := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h3 := Real.sin_sq_add_cos_sq tau
  have a1 : C 1 = Real.cos tau / 3 := by unfold C; push_cast; rw [one_mul]
  have a2 : C 2 = Real.cos (2 * tau) / 3 := by unfold C; push_cast; rfl
  have a3 : C 3 = Real.cos (3 * tau) / 3 := by unfold C; push_cast; rfl
  have b1 : D 1 = Real.sin tau / 3 := by unfold D; push_cast; rw [one_mul]
  have b2 : D 2 = Real.sin (2 * tau) / 3 := by unfold D; push_cast; rfl
  have b3 : D 3 = Real.sin (3 * tau) / 3 := by unfold D; push_cast; rfl
  rw [Real.sin_two_mul] at b2; rw [Real.cos_two_mul] at a2; rw [Real.sin_three_mul] at b3; rw [Real.cos_three_mul] at a3
  generalize Real.sin tau = s at *
  generalize Real.cos tau = c at *
  obtain ⟨u1, u2⟩ := between (by norm_num) s1 s2 (by norm_num) s1 s2
  have c1 : 0.974 ≤ c := by
    by_contra h; push Not at h; nlinarith
  have c2 : c ≤ 0.976 := by
    by_contra h; push Not at h; nlinarith
  obtain ⟨v1, v2⟩ := between (by norm_num) s1 s2 (by norm_num) c1 c2
  have e3 : D 3 = s * (3 - 4 * (s * s)) / 3 := by rw [b3]; ring
  have f3 : C 3 = c * (1 - 4 * (s * s)) / 3 := by rw [a3]; linear_combination 4 / 3 * c * h3
  have f2 : C 2 = (1 - 2 * (s * s)) / 3 := by rw [a2]; linear_combination 2 / 3 * h3
  have e2 : D 2 = 2 * (s * c) / 3 := by rw [b2]; ring
  norm_num at u1 u2 v1 v2
  obtain ⟨w1, w2⟩ := between (a := 0.222) (b := 0.225) (c := 2.797) (d := 2.803) (y := 3 - 4 * (s * s)) (by norm_num) s1 s2 (by norm_num) (by linarith) (by linarith)
  obtain ⟨z1, z2⟩ := between (a := 0.974) (b := 0.976) (c := 0.797) (d := 0.803) (y := 1 - 4 * (s * s)) (by norm_num) c1 c2 (by norm_num) (by linarith) (by linarith)
  norm_num at w1 w2 z1 z2
  rw [a1, f2, f3, b1, e2, e3]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem numbers : 1 / 4 < C 2 ∧ C 2 + 1 / 100 ≤ C 1 ∧ C 1 < 1 / 3 ∧ 0 < D 1 ∧ 7 / 50 < D 2 ∧ D 2 < 1 / 6 ∧ -(1 / 10) ≤ W ∧ Z ≤ -(3 / 50) ∧
    0 < part ∧ part < 1 ∧ part * D 3 = 1 / 100 + D 2 ∧ 1 / 100 < part * C 3 ∧ part * C 3 + 1 / 100 ≤ C 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, f1, f2⟩ := bounds
  have hp : part * D 3 = 1 / 100 + D 2 := div_mul_cancel₀ _ (by linarith)
  have p0 : 0.5 ≤ part := (le_div_iff₀ (by linarith)).2 (by linarith)
  have p1 : part ≤ 0.8 := (div_le_iff₀ (by linarith)).2 (by linarith)
  obtain ⟨q1, q2⟩ := between (by norm_num) p0 p1 (by norm_num) c1 c2
  norm_num at q1 q2
  have hz : Z = D 1 - D 2 := rfl
  have hw : W = Z - 1 / 100 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp, ?_, ?_⟩ <;> linarith

theorem sig_at (Ξ : ℝ) (j : Fin 7) (k : ℕ) (d : ℕ) (σ : ℝ) (hσ : Real.sign (seat j) = σ) (hd : |seat j| = d + 1) :
    sig 7 (palette hue).card 0 Ξ (seat j) k = (σ * C (d * 2 + k), Ξ - D (d * 2 + k)) := by
  have ea : ang 7 2 0 (seat j) k = ((d * 2 + k : ℕ) : ℝ) * tau := by unfold ang tau; rw [sub_zero, hd]; push_cast; ring
  unfold sig
  rw [card_hue, ea, sub_zero, hσ, zero_add]
  unfold C D
  exact Prod.ext (by simp only) rfl

theorem seat_two : seat 2 = -1 := by unfold seat; show ((2 : ℕ) : ℝ) - 3 = -1; norm_num

theorem seat_four : seat 4 = 1 := by unfold seat; show ((4 : ℕ) : ℝ) - 3 = 1; norm_num

theorem seat_five : seat 5 = 2 := by unfold seat; show ((5 : ℕ) : ℝ) - 3 = 2; norm_num

theorem sig_two (Ξ : ℝ) (k : ℕ) : sig 7 (palette hue).card 0 Ξ (seat 2) k = (-C k, Ξ - D k) := by
  have := sig_at Ξ 2 k 0 (-1) (by rw [seat_two]; exact Real.sign_of_neg (by norm_num)) (by rw [seat_two]; norm_num)
  rwa [zero_mul, zero_add, neg_one_mul] at this

theorem sig_four (Ξ : ℝ) (k : ℕ) : sig 7 (palette hue).card 0 Ξ (seat 4) k = (C k, Ξ - D k) := by
  have := sig_at Ξ 4 k 0 1 (by rw [seat_four]; exact Real.sign_one) (by rw [seat_four]; norm_num)
  rwa [zero_mul, zero_add, one_mul] at this

theorem sig_five (Ξ : ℝ) : sig 7 (palette hue).card 0 Ξ (seat 5) 1 = (C 3, Ξ - D 3) := by
  have := sig_at Ξ 5 1 1 1 (by rw [seat_five]; exact Real.sign_of_pos (by norm_num)) (by rw [seat_five]; norm_num)
  rwa [one_mul] at this

theorem far : ∀ j : Fin 7, j ≠ 2 → j ≠ 3 → j ≠ 4 → 2 ≤ |seat j| := by
  intro j h2 h3 h4
  unfold seat
  fin_cases j
  · show 2 ≤ |((0 : ℕ) : ℝ) - 3|; norm_num
  · show 2 ≤ |((1 : ℕ) : ℝ) - 3|; norm_num
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · show 2 ≤ |((5 : ℕ) : ℝ) - 3|; norm_num
  · show 2 ≤ |((6 : ℕ) : ℝ) - 3|; norm_num

theorem hts_g {a c g : ℝ} : ∀ j : Fin 7, j ≠ 2 → j ≠ 3 → j ≠ 4 → hts a c g j = g := by
  intro j h2 h3 h4
  fin_cases j <;> first | rfl | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4

/-! ## Events -/

section chain

variable {q : ℝ} {L M z d : ℝ × ℝ} {h h' k k' : Fin 7 → ℝ} {a c g a' c' g' ka kc kg Ξ : ℝ}

/-- What every state of the chain has: the leader is nearer than `2/5` to the middle, the followers but robot `2` have targets below the row `0`, and
some follower is not at its target. -/
def Mid (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop := |(p.1 3).1| < 2 / 5 ∧ Dip 3 2 p

/-- A chain of literal events through such states. -/
abbrev Ch (q : ℝ) := Relation.ReflTransGen (Go hue q Mid)

theorem mid_of {f : Fin 7} (hL : |L.1| < 2 / 5) (neg : ∀ j, j ≠ 3 → j ≠ 2 → k j < 0) (hf : f ≠ 3) (pend : k f < h f) : Mid (st L h, st M k) := by
  refine ⟨hL, fun j h1 h2 => ?_, f, hf, fun e' => ?_⟩
  · show (st M k j).2 < 0
    rw [st_f h1]; exact neg j h1 h2
  · have e' : st M k f = st L h f := e'
    rw [st_f hf, st_f hf] at e'
    exact pend.ne (congrArg Prod.snd e')

theorem upd_st {i : Fin 7} (hi : i ≠ 3) {t : ℝ} (e1 : h' i = t) (e2 : ∀ j, j ≠ i → j ≠ 3 → h' j = h j) :
    Function.update (st L h) i (seat i, t) = st L h' := funext fun j => by
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, st_f hi, e1]
  · rw [Function.update_of_ne hj]
    by_cases h3 : j = 3
    · subst h3; rfl
    · rw [st_f h3, st_f h3, e2 j hj h3]

theorem upd_lead : Function.update (st L h) 3 z = st z h := funext fun j => by
  by_cases hj : j = 3
  · subst hj; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne hj, st_f hj, st_f hj]

/-- Followers go down on their columns, not further than their targets; robot `2` stays above its target. -/
theorem falls (h1 : ∀ j, j ≠ 3 → k j ≤ h' j) (h2 : ∀ j, j ≠ 3 → h' j ≤ h j) (hL : |L.1| < 2 / 5) (neg : ∀ j, j ≠ 3 → j ≠ 2 → k j < 0)
    (pend : k 2 < h' 2) : Ch q (st L h, st M k) (st L h', st M k) := by
  have key : ∀ S : Finset (Fin 7), Ch q (st L h, st M k) (st L (fun j => if j ∈ S then h' j else h j), st M k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]; exact .refl
    | insert i S hi ih =>
      by_cases h3 : i = 3
      · have : st L (fun j => if j ∈ insert i S then h' j else h j) = st L (fun j => if j ∈ S then h' j else h j) := funext fun j => by
          by_cases hj : j = 3
          · rw [hj]; rfl
          · rw [st_f hj, st_f hj]
            simp only [Finset.mem_insert, show j ≠ i from fun e' => hj (e'.trans h3), false_or]
        rw [this]; exact ih
      refine ih.tail ⟨?_, mid_of (f := 2) hL neg (by decide) ?_⟩
      · obtain ⟨β, b0, b1, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ h i + β * (k i - h i) = h' i := by
          rcases ((h1 i h3).trans (h2 i h3)).eq_or_lt with e' | hlt
          · exact ⟨0, le_rfl, zero_le_one, by linarith [h1 i h3, h2 i h3]⟩
          · have hD : 0 < h i - k i := sub_pos.2 hlt
            refine ⟨(h i - h' i) / (h i - k i), div_nonneg (by linarith [h2 i h3]) hD.le, (div_le_one hD).2 (by linarith [h1 i h3]), ?_⟩
            have := div_mul_cancel₀ (h i - h' i) hD.ne'
            linear_combination -this
        have := Act.move (col := hue) (q := q) (st L (fun j => if j ∈ S then h' j else h j)) (st M k) i β b0 b1
        rw [st_f h3, st_f h3, show partWay (seat i, (if i ∈ S then h' i else h i)) (seat i, k i) β = (seat i, h' i) from by
          rw [ite_eq_right hi, ← hβ]; unfold partWay; exact Prod.ext (by simp) rfl] at this
        rwa [upd_st h3 (h' := fun j => if j ∈ insert i S then h' j else h j) (by simp) fun j hj _ => by simp [hj]] at this
      · by_cases h2S : 2 ∈ insert i S
        · simp only [h2S, ite_true]; exact pend
        · simp only [h2S, ite_false]; exact pend.trans_le (h2 2 (by decide))
  have := key Finset.univ
  simpa only [Finset.mem_univ, ite_true] using this

/-- The leader looks and goes to its target, or is stopped on the way. -/
theorem lead_goes (hs : ∀ Q, Sight (lower (st L h 3).2 (st L h)) hue 3 Q → GridStep 1 7 (palette hue) Q (st L h 3).1 d)
    (hT : SevenOver.Toward q L z d) (h1 : Mid (st L h, st z k)) (h2 : Mid (st z h, st z k)) : Ch q (st L h, st L k) (st z h, st z k) := by
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) hue 3 (st L h 3).2
  refine (Relation.ReflTransGen.single ⟨look_act (z := z) rfl hQ (hs Q hQ) upd_lead.symm hT, h1⟩).tail ⟨?_, h2⟩
  have := Act.move (col := hue) (q := q) (st L h) (st z k) 3 1 zero_le_one le_rfl
  rwa [show partWay (st L h 3) (st z k 3) 1 = z from by rw [st_l, st_l]; unfold partWay; exact Prod.ext (by simp) (by simp), upd_lead] at this

/-- A follower looks and gets its full target. -/
theorem foll_looks {i : Fin 7} (hi : i ≠ 3) {t : ℝ} (hy : k i = h i) (e1 : k' i = t) (e2 : ∀ j, j ≠ i → j ≠ 3 → k' j = k j)
    (hs : ∀ Q, Sight (lower (st L h i).2 (st L h)) hue i Q → GridStep 1 7 (palette hue) Q (st L h i).1 ((st L h i).1, t - (st L h i).2))
    (hm : Mid (st L h, st M k')) : Ch q (st L h, st M k) (st L h, st M k') := by
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) hue i (st L h i).2
  refine .single ⟨?_, hm⟩
  have := SevenLossRun.look_full (q := q) (y := st M k) (by rw [st_f hi, st_f hi, hy]) hQ (hs Q hQ)
  rwa [show (((st L h i).1, t - (st L h i).2).1, ((st L h i).1, t - (st L h i).2).2 + (st L h i).2) = (seat i, t) from by
    rw [st_f hi]; exact Prod.ext rfl (by simp), upd_st hi e1 e2] at this

/-- The leader arrives exactly. -/
theorem arrives {p : ℝ × ℝ} (e1 : z.1 = d.1) (e2 : z.2 = d.2 + p.2) : SevenOver.Toward q p z d :=
  ⟨1, zero_le_one, le_rfl, by unfold partWay; exact Prod.ext (by simp only; rw [e1]; ring) (by simp only; rw [e2]; ring), .inl rfl⟩

/-- **The places of a service** in such a state. -/
theorem serves {f : Fin 7} (hf : f ≠ 3) (hL : |L.1| < 1 / 3) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : L = onWay 0 Ξ (signalFor hue (st L h) 0 Ξ f) s)
    (good : ∀ j, j ≠ 3 → h j = Ξ ∨ h j = rowOf hue Ξ j) (hcl : 0 < s → ∀ j, j ≠ 3 → |seat j| < |seat f| → h j = rowOf hue Ξ j) :
    Serve hue (st L h) (st L h) Ξ ∧ InOrder hue (st L h) (st L h) Ξ := by
  refine serve_order odd7 (st_team hL) (st_cells (by linarith)) (st_leads (by linarith)) (by rw [st_l]; unfold Near; rw [sub_zero]; exact hL) hf h0 h1 hx
    (fun j hj => by rw [st_f hj]; exact good j hj) (fun hs j hj hlt => ?_) ⟨0, 2, by decide, by decide, by decide⟩
  rw [st_f hj, st_f hf] at hlt
  rw [st_f hj]; exact hcl hs j hj hlt

/-- **Home from the signal point** of a follower that is on its row, while another one is off its row: the view is sound, and the leader goes to
`(0, Ξ)`. -/
theorem home_look {f o : Fin 7} (hf : f ≠ 3) (ho : o ≠ 3) (hL : |L.1| < 1 / 3) (hx : L = signalFor hue (st L h) 0 Ξ f)
    (good : ∀ j, j ≠ 3 → h j = Ξ ∨ h j = rowOf hue Ξ j) (hcl : ∀ j, j ≠ 3 → |seat j| < |seat f| → h j = rowOf hue Ξ j) (hr : h f = rowOf hue Ξ f)
    (hne : h o ≠ rowOf hue Ξ o) (hlow : L.2 < Ξ) (hfo : h f ≠ h o) :
    (∀ Q, Sight (lower (st L h 3).2 (st L h)) hue 3 Q → GridStep 1 7 (palette hue) Q (st L h 3).1 (0, Ξ - L.2)) ∧ SevenMixed.Snd hue (st L h) 3 := by
  obtain ⟨hS, hO⟩ := serves hf hL zero_le_one le_rfl (by rw [way_one]; exact hx) good fun _ => hcl
  have hc := st_cells (L := L) (h := h) (by linarith)
  have hl := st_leads (L := L) (h := h) (by linarith)
  have step : ∀ Q, Sight (lower (st L h 3).2 (st L h)) hue 3 Q → GridStep 1 7 (palette hue) Q (st L h 3).1 (0, Ξ - L.2) := fun Q hQ => by
    obtain ⟨s, hs, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (SevenHeightFinal.facts_of seven hc hQ)
    have hu := dest_unit (.inl rfl) (st_team hL) hO hQ hs
    have := goes_home odd7 (st_team hL) hc hl (by rw [st_l]; unfold Near; rw [sub_zero]; exact hL) hf hx
      (by rw [st_f hf]; exact hr) hS ⟨o, ho, by rw [st_f ho]; exact hne⟩ hu
    have e1 : s.1 = 0 := congrArg Prod.fst this
    have e2 : s.2 + L.2 = Ξ := congrArg Prod.snd this
    rwa [show s = (0, Ξ - L.2) from Prod.ext e1 (by linarith)] at hs
  refine ⟨step, ?_⟩
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) hue 3 (st L h 3).2
  have hW : ¬ ∃ h', WaitAt 7 (Finset.univ.image (st L h)) h' := fun h' =>
    SevenLossRun.no_wait (l := 3) odd7 (by rw [st_l]; linarith) (SevenMixed.wait_x.1 h')
  rcases SevenOddHeld.lead_see (z := (0, Ξ)) (ρ := 1) odd7 seven hc hl hW
    ⟨Q, 1, 1, _, .inl rfl, hQ, step Q hQ, zero_le_one, le_rfl, by rw [st_l]; unfold partWay; exact Prod.ext (by simp) (by simp), .inl rfl⟩ with
    ⟨-, V, h1, -⟩ | h1 | h1
  · have a1 := h1 f hf
    have a2 := h1 o ho
    rw [st_f hf] at a1; rw [st_f ho] at a2
    exact absurd (Eq.trans a1 a2.symm) hfo
  · exact absurd h1.le (not_le.2 hlow)
  · exact h1.1

theorem home {f o : Fin 7} (hf : f ≠ 3) (ho : o ≠ 3) (hL : |L.1| < 1 / 3) (hx : L = signalFor hue (st L h) 0 Ξ f)
    (good : ∀ j, j ≠ 3 → h j = Ξ ∨ h j = rowOf hue Ξ j) (hcl : ∀ j, j ≠ 3 → |seat j| < |seat f| → h j = rowOf hue Ξ j) (hr : h f = rowOf hue Ξ f)
    (hne : h o ≠ rowOf hue Ξ o) (hlow : L.2 < Ξ) (hfo : h f ≠ h o) (neg : ∀ j, j ≠ 3 → j ≠ 2 → k j < 0) (pend : k 2 < h 2) :
    Ch q (st L h, st L k) (st (0, Ξ) h, st (0, Ξ) k) :=
  lead_goes (home_look hf ho hL hx good hcl hr hne hlow hfo).1 (arrives rfl (by show Ξ = Ξ - L.2 + L.2; ring))
    (mid_of (f := 2) (by linarith) neg (by decide) pend)
    (mid_of (f := 2) (by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num) neg (by decide) pend)

/-- **From home towards the signal point** of the first follower off its row, or stopped on the way. -/
theorem out {f : Fin 7} (hf : f ≠ 3) {s : ℝ} (good : ∀ j, j ≠ 3 → h j = Ξ ∨ h j = rowOf hue Ξ j) (hne : h f ≠ rowOf hue Ξ f)
    (hfirst : ∀ j, j ≠ 3 → j ≠ f → h j ≠ rowOf hue Ξ j → |seat f| < |seat j| ∨ |seat f| = |seat j| ∧ seat j < seat f)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (hz : z = onWay 0 Ξ (sig 7 (palette hue).card 0 Ξ (seat f) (rk (palette hue) (hue f))) s) (hz1 : |z.1| < 2 / 5)
    (hq : s = 1 ∨ q ^ 2 ≤ z.1 ^ 2 + (z.2 - Ξ) ^ 2)
    (neg : ∀ j, j ≠ 3 → j ≠ 2 → k j < 0) (pend : k 2 < h 2) : Ch q (st (0, Ξ) h, st (0, Ξ) k) (st z h, st z k) := by
  have z0 : |((0, Ξ) : ℝ × ℝ).1| < 1 / 3 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  obtain ⟨hS, hO⟩ := serves (L := (0, Ξ)) (Ξ := Ξ) hf z0 le_rfl zero_le_one (by unfold onWay; exact Prod.ext (by simp) (by simp)) good
    fun h => absurd h (lt_irrefl _)
  have hc := st_cells (L := (0, Ξ)) (h := h) (by linarith)
  have esig : signalFor hue (st (0, Ξ) h) 0 Ξ f = sig 7 (palette hue).card 0 Ξ (seat f) (rk (palette hue) (hue f)) := by unfold signalFor; rw [st_f hf]
  refine lead_goes (fun Q hQ => ?_) ?_ (mid_of (f := 2) (by linarith) neg (by decide) pend) (mid_of (f := 2) hz1 neg (by decide) pend)
    (d := ((signalFor hue (st (0, Ξ) h) 0 Ξ f).1, (signalFor hue (st (0, Ξ) h) 0 Ξ f).2 - Ξ))
  · obtain ⟨t, ht, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (SevenHeightFinal.facts_of seven hc hQ)
    have := goes_first odd7 (st_team z0) hc (st_leads (by linarith)) rfl hS hO hf (by rw [st_f hf]; exact hne) (fun j hj hjf hr => by
      rw [st_f hj] at hr ⊢; rw [st_f hf]; exact hfirst j hj hjf hr) hQ ht
    rw [this] at ht; exact ht
  · rw [esig]
    refine ⟨s, s0, s1, ?_, hq.imp id fun h => ?_⟩
    · rw [hz]; unfold partWay onWay; exact Prod.ext (by simp only) (by simp only; ring)
    · unfold Six.Service.sqDist; simp only; rw [sub_zero]; exact h

/-- **A call is obeyed**, the right one or a wrong one. -/
theorem obeys {i : Fin 7} (hi : i ≠ 3) {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) (hL : |L.1| ≤ 1 / 2) (hx : L = sig 7 (palette hue).card 0 Ξ (seat i) r)
    (h1 : row Ξ r < h i ∧ h i ≤ Ξ) (hg : ∀ j, j ≠ 3 → j ≠ i → h j = rowOf hue Ξ j ∨ h j = Ξ ∧ ¬ |seat j| < |seat i|)
    (h2 : ∃ j, j ≠ 3 ∧ j ≠ i ∧ rk (palette hue) (hue j) ≠ r) (hy : k i = h i) (e1 : k' i = row Ξ r) (e2 : ∀ j, j ≠ i → j ≠ 3 → k' j = k j)
    (hm : Mid (st L h, st M k')) : Ch q (st L h, st M k) (st L h, st M k') := by
  refine foll_looks hi hy e1 e2 (fun Q hQ => ?_) hm
  exact obeys_any odd7 seven (st_cells hL) (st_leads hL) hi ⟨hr.1, by rw [card_hue]; exact hr.2⟩ (by rw [st_f hi]; exact hx) (by rw [st_f hi]; exact h1)
    (fun j hj hji => by rw [st_f hj, st_f hi]; exact hg j hj hji) h2 hQ

/-- **The leader breaks sideways** and is stopped at the abscissa `σ * t`. -/
theorem side {σ s t v H : ℝ} (hσ : σ = 1 ∨ σ = -1) (hL : L = (σ * s, v)) (s0 : 0 < s) (st1 : s + q ≤ t) (t1 : t < 2 / 5) (q0 : 0 ≤ q)
    {i j b f : Fin 7} (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j) (hb : b ≠ 3) (hf : f ≠ 3) (h1 : h i = H) (h2 : h j = H) (hv : v ≤ H) (b1 : h b ≠ H)
    (b2 : h b ≠ rowOf hue H b) (b3 : L ≠ sig 7 (palette hue).card 0 H (seat b) (rk (palette hue) (hue b))) (hlow : h f + 3 / 4 < v)
    (neg : ∀ j, j ≠ 3 → j ≠ 2 → k j < 0) (pend : k 2 < h 2) : Ch q (st L h, st L k) (st (σ * t, v) h, st (σ * t, v) k) := by
  have ab : ∀ {w : ℝ}, 0 < w → |σ * w| = w := fun hw => by
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul, abs_of_pos hw]
    · rw [neg_one_mul, abs_neg, abs_of_pos hw]
  have t0 : 0 < t := by linarith
  have aL : |L.1| = s := by rw [hL]; exact ab s0
  have L0 : L.1 ≠ 0 := fun h => by rw [h, abs_zero] at aL; exact s0.ne aL
  have L2 : L.2 = v := by rw [hL]
  have hc := st_cells (L := L) (h := h) (by linarith)
  have hl := st_leads (L := L) (h := h) (by linarith)
  have sg : Real.sign L.1 = σ := by
    rw [hL]; show Real.sign (σ * s) = σ
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul]; exact Real.sign_of_pos s0
    · rw [neg_one_mul]; exact Real.sign_of_neg (by linarith)
  refine lead_goes (d := (Real.sign L.1 / 2, 0)) (fun Q hQ => goes_wide odd7 seven hc hl (by rw [st_l]; linarith) (by rw [st_l]; exact L0) hf
      (by rw [st_f hf, st_l, L2]; exact hlow) ?_ (fun S hV => third_unsound (H := H) odd7 seven hc hl (by rw [st_l]; exact L0) hi hj hij hb
        (by rw [st_f hi]; exact h1) (by rw [st_f hj]; exact h2) (by rw [st_l, L2]; exact hv) (by rw [st_f hb]; exact b1) (by rw [st_f hb]; exact b2)
        (by unfold signalFor; rw [st_f hb]; exact b3) hV) hQ) ?_ (mid_of (f := 2) (by linarith) neg (by decide) pend)
    (mid_of (f := 2) (by show |σ * t| < _; rw [ab t0]; exact t1) neg (by decide) pend)
  · rintro ⟨V, e1, -⟩
    have a1 := e1 i ((inner_ne odd7 seven hc hl).2 hi)
    have a2 := e1 b ((inner_ne odd7 seven hc hl).2 hb)
    rw [st_f hi] at a1; rw [st_f hb] at a2
    exact b1 (by linarith [show h i = V from a1, show h b = V from a2])
  · have den : 0 < 1 / 2 - s := by linarith
    have s2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    refine ⟨(t - s) / (1 / 2 - s), div_nonneg (by linarith) den.le, (div_le_one den).2 (by linarith), ?_, .inr ?_⟩
    · have := div_mul_cancel₀ (t - s) den.ne'
      rw [sg, hL]; unfold partWay
      refine Prod.ext ?_ (by simp)
      simp only
      linear_combination -σ * this
    · rw [hL]; unfold Six.Service.sqDist; simp only
      have : (σ * t - σ * s) ^ 2 + (v - v) ^ 2 = (t - s) ^ 2 := by linear_combination (t - s) ^ 2 * s2
      rw [this]; exact pow_le_pow_left₀ q0 (by linarith) 2

end chain

/-! ## The run -/

section run

variable {q : ℝ} {a c g Ξ : ℝ}

theorem row_low {j : Fin 7} (h : j = 2 ∨ j = 4 ∨ j = 5) (Ξ : ℝ) : rowOf hue Ξ j = Ξ - 3 / 2 := by
  rw [row_hue]; rcases h with rfl | rfl | rfl <;> (show Ξ - (((0 : ℕ) : ℝ) + 3 / 2) = _; push_cast; ring)

theorem row_far (Ξ : ℝ) (j : Fin 7) : rowOf hue Ξ j ≤ Ξ - 3 / 2 := by
  rw [row_hue]; have := Nat.cast_nonneg (α := ℝ) (hue j : ℕ); linarith

theorem rk_low {j : Fin 7} (h : j = 2 ∨ j = 4 ∨ j = 5) : rk (palette hue) (hue j) = 1 := by
  rw [rk_hue]; rcases h with rfl | rfl | rfl <;> rfl

/-- What holds for the three groups holds for all followers. -/
theorem all {P : Fin 7 → ℝ → Prop} (h2 : P 2 a) (h4 : P 4 c) (hg : ∀ j, j ≠ 2 → j ≠ 3 → j ≠ 4 → P j g) : ∀ j, j ≠ 3 → P j (hts a c g j) := by
  intro j hj
  by_cases j2 : j = 2
  · subst j2; exact h2
  by_cases j4 : j = 4
  · subst j4; exact h4
  rw [hts_g j j2 hj j4]; exact hg j j2 hj j4

theorem near_two (j : Fin 7) (hj : j ≠ 3) : ¬ |seat j| < 1 := by
  by_cases j2 : j = 2
  · subst j2; rw [seat_two]; norm_num
  by_cases j4 : j = 4
  · subst j4; rw [seat_four]; norm_num
  have := far j j2 hj j4; linarith

/-- The first part: robot `2` gets the wrong call and passes its right row under `Z`; the leader comes to the signal point for this row. -/
theorem part_one (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) : Ch q (st (-C 2, 0) (hts 0 0 0), st (-C 2, 0) (hts 0 Z W))
    (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, p0, p1, p2, p3, p4⟩ := numbers
  have hZ : Z = D 1 - D 2 := rfl
  have hW : W = Z - 1 / 100 := rfl
  have aN : ∀ {t : ℝ}, 0 < t → |-t| = t := fun h => by rw [abs_neg, abs_of_pos h]
  have r1 : ∀ Ξ, row Ξ 1 = Ξ - 3 / 2 := fun Ξ => by unfold row; push_cast; ring
  have r2 : ∀ Ξ, row Ξ 2 = Ξ - 5 / 2 := fun Ξ => by unfold row; push_cast; ring
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c1 : |((-C 1, 0 - D 2) : ℝ × ℝ).1| = C 1 := aN (by linarith)
  have z0 : ∀ Ξ : ℝ, |((0, Ξ) : ℝ × ℝ).1| < 2 / 5 := fun Ξ => by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have neg : ∀ {a c}, c < 0 → ∀ j, j ≠ 3 → j ≠ 2 → hts a c W j < 0 := fun {a c} hc j h3 h2 =>
    all (a := a) (c := c) (g := W) (P := fun j t => j ≠ 2 → t < 0) (fun h => absurd rfl h) (fun _ => hc) (fun _ _ _ _ _ => by linarith) j h3 h2
  -- the leader goes down to the wrong signal point of robot 2
  have E1 : Ch q (st (-C 2, 0) (hts 0 0 0), st (-C 2, 0) (hts 0 Z W)) (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts 0 Z W)) := by
    refine lead_goes (d := (-C 2, 0 - 2 * ((palette hue).card : ℝ) - 2)) (fun Q hQ => ?_) ?_
      (mid_of (f := 0) (by rw [a2]; linarith) (neg (by linarith)) (by decide) (by show W < 0; linarith))
      (mid_of (f := 0) (by rw [c2]; linarith) (neg (by linarith)) (by decide) (by show W < 0; linarith))
    · exact goes_down (f := 0) (g := 1) odd7 seven (st_cells (by rw [a2]; linarith)) (st_leads (by rw [a2]; linarith)) (by rw [st_l, a2]; linarith)
        (by rw [st_l]; show -C 2 ≠ 0; linarith) (by decide) (by decide) (by decide)
        (fun j hj => by rw [st_f hj, st_l]; exact all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj) hQ
    · have := toward_down (q := q) (p := (-C 2, (0 : ℝ))) (D := 0 - 2 * ((palette hue).card : ℝ) - 2) (w := 0 - D 2) (by rw [card_hue]; norm_num)
        (by rw [card_hue]; push_cast; linarith) (by linarith) q0 (by linarith)
      rwa [show ((-C 2, (0 : ℝ)).1, (-C 2, (0 : ℝ)).2 + (0 - D 2)) = (-C 2, 0 - D 2) from Prod.ext rfl (by simp)] at this
  -- the first wrong call
  have E2 : Ch q (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts 0 Z W))
      (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W)) := by
    refine obeys (i := 2) (r := 2) (Ξ := 0) (by decide) ⟨by norm_num, le_rfl⟩ (by rw [c2]; linarith) (sig_two 0 2).symm (by rw [r2]; exact ⟨by show _ < (0 : ℝ); norm_num, le_rfl⟩)
      (fun j hj hji => .inr ⟨all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj, by rw [seat_two, abs_neg, abs_one]; exact near_two j hj⟩)
      ⟨4, by decide, by decide, by rw [rk_low (.inr (.inl rfl))]; norm_num⟩ rfl (by rw [r2]; rfl) (fun j h2 h3 => ?_)
      (mid_of (f := 0) (by rw [c2]; linarith) (neg (by linarith)) (by decide) (by show W < 0; linarith))
    by_cases h4 : j = 4
    · subst h4; rfl
    · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  -- robot 2 passes its row under `Z`
  have E3 : Ch q (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W))
      (st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W)) :=
    falls (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | (show W ≤ (0 : ℝ); linarith) | (show Z ≤ (0 : ℝ); linarith) | (show (0 : ℝ) - 5 / 2 ≤ Z - 3 / 2; linarith))
      (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl (0 : ℝ) | (show Z - 3 / 2 ≤ (0 : ℝ); linarith))
      (by rw [c2]; linarith) (neg (by linarith)) (by show (0 : ℝ) - 5 / 2 < Z - 3 / 2; linarith)
  -- the leader goes sideways to the right signal point of robot 2 under `Z`
  have E4 : Ch q (st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W))
      (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W)) := by
    have := side (q := q) (L := (-C 2, 0 - D 2)) (σ := -1) (s := C 2) (t := C 1) (v := 0 - D 2) (H := 0) (h := hts (Z - 3 / 2) 0 0) (k := hts (0 - 5 / 2) Z W) (.inr rfl)
      (by rw [neg_one_mul]) (by linarith) (by linarith) (by linarith) q0 (i := 0) (j := 1) (b := 2) (f := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by linarith) (by show Z - 3 / 2 ≠ 0; intro h; linarith) (by rw [row_low (.inl rfl)]; show Z - 3 / 2 ≠ 0 - 3 / 2; intro h; linarith)
      (by rw [rk_low (.inl rfl), sig_two]; intro h; have := congrArg Prod.fst h; simp only at this; linarith) (by show Z - 3 / 2 + 3 / 4 < 0 - D 2; linarith) (neg (by linarith))
      (by show (0 : ℝ) - 5 / 2 < Z - 3 / 2; linarith)
    rwa [neg_one_mul] at this
  -- the others come to `Z`
  have E5 : Ch q (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W))
      (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W)) :=
    falls (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl Z | (show W ≤ Z; linarith) | (show (0 : ℝ) - 5 / 2 ≤ Z - 3 / 2; linarith))
      (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl (Z - 3 / 2) | (show Z ≤ (0 : ℝ); linarith))
      (by rw [c1]; linarith) (neg (by linarith)) (by show (0 : ℝ) - 5 / 2 < Z - 3 / 2; linarith)
  exact E1.trans (E2.trans (E3.trans (E4.trans E5)))

/-- **The first sound view**: the leader sees the places of a service under `Z` and goes home to `(0, Z)`. -/
theorem part_home : (∀ Q, Sight (lower (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z) 3).2 (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z))) hue 3 Q →
      GridStep 1 7 (palette hue) Q (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z) 3).1 (0, Z - (0 - D 2))) ∧
    SevenMixed.Snd hue (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z)) 3 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, p0, p1, p2, p3, p4⟩ := numbers
  have hZ : Z = D 1 - D 2 := rfl
  have hW : W = Z - 1 / 100 := rfl
  have aN : ∀ {t : ℝ}, 0 < t → |-t| = t := fun h => by rw [abs_neg, abs_of_pos h]
  have r1 : ∀ Ξ, row Ξ 1 = Ξ - 3 / 2 := fun Ξ => by unfold row; push_cast; ring
  have r2 : ∀ Ξ, row Ξ 2 = Ξ - 5 / 2 := fun Ξ => by unfold row; push_cast; ring
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c1 : |((-C 1, 0 - D 2) : ℝ × ℝ).1| = C 1 := aN (by linarith)
  have z0 : ∀ Ξ : ℝ, |((0, Ξ) : ℝ × ℝ).1| < 2 / 5 := fun Ξ => by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have neg : ∀ {a c}, c < 0 → ∀ j, j ≠ 3 → j ≠ 2 → hts a c W j < 0 := fun {a c} hc j h3 h2 =>
    all (a := a) (c := c) (g := W) (P := fun j t => j ≠ 2 → t < 0) (fun h => absurd rfl h) (fun _ => hc) (fun _ _ _ _ _ => by linarith) j h3 h2
  have go : ∀ {c}, (c = Z ∨ c = Z - 3 / 2) → ∀ j, j ≠ 3 → hts (Z - 3 / 2) c Z j = Z ∨ hts (Z - 3 / 2) c Z j = rowOf hue Z j := fun hc =>
    all (P := fun j t => t = Z ∨ t = rowOf hue Z j) (.inr (row_low (.inl rfl) Z).symm) (hc.imp id fun h => h.trans (row_low (.inr (.inl rfl)) Z).symm) fun _ _ _ _ => .inl rfl
  have n0 : ∀ j, Z ≠ rowOf hue Z j := fun j h => by have := row_far Z j; linarith
  have pen : (0 : ℝ) - 5 / 2 < Z - 3 / 2 := by linarith
  exact home_look (f := 2) (o := 0) (by decide) (by decide) (by rw [c1]; exact n3) (by
        unfold signalFor; rw [st_f (by decide), rk_low (.inl rfl), sig_two]; exact Prod.ext rfl (by simp only; linarith)) (go (.inl rfl))
      (fun j hj hlt => absurd (by rwa [seat_two, abs_neg, abs_one] at hlt) (near_two j hj)) (row_low (.inl rfl) Z).symm (n0 0)
      (by show 0 - D 2 < Z; linarith) (by show Z - 3 / 2 ≠ Z; intro h; linarith)

theorem mid_home : Mid (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z), st (0, Z) (hts (0 - 5 / 2) Z W)) ∧
    Mid (st (0, Z) (hts (Z - 3 / 2) Z Z), st (0, Z) (hts (0 - 5 / 2) Z W)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, p0, p1, p2, p3, p4⟩ := numbers
  have hZ : Z = D 1 - D 2 := rfl
  have hW : W = Z - 1 / 100 := rfl
  have aN : ∀ {t : ℝ}, 0 < t → |-t| = t := fun h => by rw [abs_neg, abs_of_pos h]
  have r1 : ∀ Ξ, row Ξ 1 = Ξ - 3 / 2 := fun Ξ => by unfold row; push_cast; ring
  have r2 : ∀ Ξ, row Ξ 2 = Ξ - 5 / 2 := fun Ξ => by unfold row; push_cast; ring
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c1 : |((-C 1, 0 - D 2) : ℝ × ℝ).1| = C 1 := aN (by linarith)
  have z0 : ∀ Ξ : ℝ, |((0, Ξ) : ℝ × ℝ).1| < 2 / 5 := fun Ξ => by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have neg : ∀ {a c}, c < 0 → ∀ j, j ≠ 3 → j ≠ 2 → hts a c W j < 0 := fun {a c} hc j h3 h2 =>
    all (a := a) (c := c) (g := W) (P := fun j t => j ≠ 2 → t < 0) (fun h => absurd rfl h) (fun _ => hc) (fun _ _ _ _ _ => by linarith) j h3 h2
  have go : ∀ {c}, (c = Z ∨ c = Z - 3 / 2) → ∀ j, j ≠ 3 → hts (Z - 3 / 2) c Z j = Z ∨ hts (Z - 3 / 2) c Z j = rowOf hue Z j := fun hc =>
    all (P := fun j t => t = Z ∨ t = rowOf hue Z j) (.inr (row_low (.inl rfl) Z).symm) (hc.imp id fun h => h.trans (row_low (.inr (.inl rfl)) Z).symm) fun _ _ _ _ => .inl rfl
  have n0 : ∀ j, Z ≠ rowOf hue Z j := fun j h => by have := row_far Z j; linarith
  have pen : (0 : ℝ) - 5 / 2 < Z - 3 / 2 := by linarith
  exact ⟨mid_of (f := 2) (by rw [c1]; linarith) (neg (by linarith)) (by decide) pen, mid_of (f := 2) (z0 Z) (neg (by linarith)) (by decide) pen⟩

/-- The second part: robot `4` gets its right call and rests on its row under `Z`; robot `2` is still pending. -/
theorem part_two : Ch q (st (0, Z) (hts (Z - 3 / 2) Z Z), st (0, Z) (hts (0 - 5 / 2) Z W))
    (st (0, Z) (hts (Z - 3 / 2) (Z - 3 / 2) Z), st (0, Z) (hts (0 - 5 / 2) (Z - 3 / 2) W)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, p0, p1, p2, p3, p4⟩ := numbers
  have hZ : Z = D 1 - D 2 := rfl
  have hW : W = Z - 1 / 100 := rfl
  have aN : ∀ {t : ℝ}, 0 < t → |-t| = t := fun h => by rw [abs_neg, abs_of_pos h]
  have r1 : ∀ Ξ, row Ξ 1 = Ξ - 3 / 2 := fun Ξ => by unfold row; push_cast; ring
  have r2 : ∀ Ξ, row Ξ 2 = Ξ - 5 / 2 := fun Ξ => by unfold row; push_cast; ring
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c1 : |((-C 1, 0 - D 2) : ℝ × ℝ).1| = C 1 := aN (by linarith)
  have z0 : ∀ Ξ : ℝ, |((0, Ξ) : ℝ × ℝ).1| < 2 / 5 := fun Ξ => by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have neg : ∀ {a c}, c < 0 → ∀ j, j ≠ 3 → j ≠ 2 → hts a c W j < 0 := fun {a c} hc j h3 h2 =>
    all (a := a) (c := c) (g := W) (P := fun j t => j ≠ 2 → t < 0) (fun h => absurd rfl h) (fun _ => hc) (fun _ _ _ _ _ => by linarith) j h3 h2
  have go : ∀ {c}, (c = Z ∨ c = Z - 3 / 2) → ∀ j, j ≠ 3 → hts (Z - 3 / 2) c Z j = Z ∨ hts (Z - 3 / 2) c Z j = rowOf hue Z j := fun hc =>
    all (P := fun j t => t = Z ∨ t = rowOf hue Z j) (.inr (row_low (.inl rfl) Z).symm) (hc.imp id fun h => h.trans (row_low (.inr (.inl rfl)) Z).symm) fun _ _ _ _ => .inl rfl
  have n0 : ∀ j, Z ≠ rowOf hue Z j := fun j h => by have := row_far Z j; linarith
  have pen : (0 : ℝ) - 5 / 2 < Z - 3 / 2 := by linarith
  -- robot 4 gets its right call
  have E7 : Ch q (st (0, Z) (hts (Z - 3 / 2) Z Z), st (0, Z) (hts (0 - 5 / 2) Z W))
      (st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z), st (C 1, Z - D 1) (hts (0 - 5 / 2) Z W)) :=
    out (f := 4) (s := 1) (by decide) (go (.inl rfl)) (n0 4) (fun j hj hj4 hr => .inl (by
        have h2 : j ≠ 2 := fun h => hr (by rw [h]; exact (row_low (.inl rfl) Z).symm)
        have := far j h2 hj hj4; rw [seat_four, abs_one]; linarith)) zero_le_one le_rfl
      (by rw [rk_low (.inr (.inl rfl)), sig_four, way_one]) (by show |C 1| < _; rw [abs_of_pos (by linarith)]; linarith) (.inl rfl) (neg (by linarith)) pen
  have a1 : |((C 1, Z - D 1) : ℝ × ℝ).1| = C 1 := abs_of_pos (by linarith)
  have E8 : Ch q (st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z), st (C 1, Z - D 1) (hts (0 - 5 / 2) Z W))
      (st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z), st (C 1, Z - D 1) (hts (0 - 5 / 2) (Z - 3 / 2) W)) := by
    refine obeys (i := 4) (r := 1) (Ξ := Z) (by decide) ⟨le_rfl, by norm_num⟩ (by rw [a1]; linarith) (sig_four Z 1).symm (by rw [r1]; exact ⟨by show Z - 3 / 2 < Z; linarith, le_refl Z⟩)
      (fun j hj hji => (go (.inl rfl) j hj).symm.imp id fun h => ⟨h, by rw [seat_four, abs_one]; exact near_two j hj⟩)
      ⟨0, by decide, by decide, by rw [rk_hue]; decide⟩ rfl (by rw [r1]; rfl) (fun j h4 h3 => ?_) (mid_of (f := 2) (by rw [a1]; linarith) (neg (by linarith)) (by decide) pen)
    by_cases h2 : j = 2
    · subst h2; rfl
    · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  have E9 : Ch q (st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z), st (C 1, Z - D 1) (hts (0 - 5 / 2) (Z - 3 / 2) W))
      (st (C 1, Z - D 1) (hts (Z - 3 / 2) (Z - 3 / 2) Z), st (C 1, Z - D 1) (hts (0 - 5 / 2) (Z - 3 / 2) W)) :=
    falls (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl (Z - 3 / 2) | (show W ≤ Z; linarith) | (show (0 : ℝ) - 5 / 2 ≤ Z - 3 / 2; linarith))
      (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl Z | exact le_refl (Z - 3 / 2) | (show Z - 3 / 2 ≤ Z; linarith))
      (by rw [a1]; linarith) (neg (by linarith)) pen
  have E10 : Ch q (st (C 1, Z - D 1) (hts (Z - 3 / 2) (Z - 3 / 2) Z), st (C 1, Z - D 1) (hts (0 - 5 / 2) (Z - 3 / 2) W))
      (st (0, Z) (hts (Z - 3 / 2) (Z - 3 / 2) Z), st (0, Z) (hts (0 - 5 / 2) (Z - 3 / 2) W)) :=
    home (f := 4) (o := 0) (by decide) (by decide) (by rw [a1]; exact n3) (by
        unfold signalFor; rw [st_f (by decide), rk_low (.inr (.inl rfl)), sig_four]) (go (.inr rfl))
      (fun j hj hlt => absurd (by rwa [seat_four, abs_one] at hlt) (near_two j hj)) (row_low (.inr (.inl rfl)) Z).symm (n0 0)
      (by show Z - D 1 < Z; linarith) (by show Z - 3 / 2 ≠ Z; intro h; linarith) (neg (by linarith)) pen
  exact E7.trans (E8.trans (E9.trans E10))

/-- The third part: the leader is stopped on its way to robot `5`, the level falls to `W`, and robot `4` is called again, for the wrong rank. -/
theorem part_three (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) : Ch q (st (0, Z) (hts (Z - 3 / 2) (Z - 3 / 2) Z), st (0, Z) (hts (0 - 5 / 2) (Z - 3 / 2) W))
    (st (C 2, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W), st (C 2, W - D 2) (hts (0 - 5 / 2) (W - 5 / 2) W)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, p0, p1, p2, p3, p4⟩ := numbers
  have hZ : Z = D 1 - D 2 := rfl
  have hW : W = Z - 1 / 100 := rfl
  have aN : ∀ {t : ℝ}, 0 < t → |-t| = t := fun h => by rw [abs_neg, abs_of_pos h]
  have r1 : ∀ Ξ, row Ξ 1 = Ξ - 3 / 2 := fun Ξ => by unfold row; push_cast; ring
  have r2 : ∀ Ξ, row Ξ 2 = Ξ - 5 / 2 := fun Ξ => by unfold row; push_cast; ring
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c1 : |((-C 1, 0 - D 2) : ℝ × ℝ).1| = C 1 := aN (by linarith)
  have z0 : ∀ Ξ : ℝ, |((0, Ξ) : ℝ × ℝ).1| < 2 / 5 := fun Ξ => by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have neg : ∀ {a c}, c < 0 → ∀ j, j ≠ 3 → j ≠ 2 → hts a c W j < 0 := fun {a c} hc j h3 h2 =>
    all (a := a) (c := c) (g := W) (P := fun j t => j ≠ 2 → t < 0) (fun h => absurd rfl h) (fun _ => hc) (fun _ _ _ _ _ => by linarith) j h3 h2
  have go : ∀ {c}, (c = Z ∨ c = Z - 3 / 2) → ∀ j, j ≠ 3 → hts (Z - 3 / 2) c Z j = Z ∨ hts (Z - 3 / 2) c Z j = rowOf hue Z j := fun hc =>
    all (P := fun j t => t = Z ∨ t = rowOf hue Z j) (.inr (row_low (.inl rfl) Z).symm) (hc.imp id fun h => h.trans (row_low (.inr (.inl rfl)) Z).symm) fun _ _ _ _ => .inl rfl
  have n0 : ∀ j, Z ≠ rowOf hue Z j := fun j h => by have := row_far Z j; linarith
  have pen : (0 : ℝ) - 5 / 2 < Z - 3 / 2 := by linarith
  -- the leader is on its way to robot 5 and is stopped
  have b1 : |((part * C 3, W - D 2) : ℝ × ℝ).1| = part * C 3 := abs_of_pos (by linarith)
  have E11 : Ch q (st (0, Z) (hts (Z - 3 / 2) (Z - 3 / 2) Z), st (0, Z) (hts (0 - 5 / 2) (Z - 3 / 2) W))
      (st (part * C 3, W - D 2) (hts (Z - 3 / 2) (Z - 3 / 2) Z), st (part * C 3, W - D 2) (hts (0 - 5 / 2) (Z - 3 / 2) W)) :=
    out (f := 5) (s := part) (by decide) (go (.inr rfl)) (n0 5) (fun j hj hj5 hr => by
        have h2 : j ≠ 2 := fun h => hr (by rw [h]; exact (row_low (.inl rfl) Z).symm)
        have h4 : j ≠ 4 := fun h => hr (by rw [h]; exact (row_low (.inr (.inl rfl)) Z).symm)
        rw [seat_five]
        have e2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
        rw [e2]
        rcases (far j h2 hj h4).lt_or_eq with h | h
        · exact .inl h
        · refine .inr ⟨h, ?_⟩
          have hj' : seat j ≠ 2 := fun h' => hj5 (by
            unfold seat at h'
            have : ((j : ℕ) : ℝ) = (5 : ℕ) := by push_cast; linarith
            exact Fin.ext (by exact_mod_cast this))
          exact lt_of_le_of_ne (h ▸ le_abs_self _) hj') p0.le p1.le
      (by rw [rk_low (.inr (.inr rfl)), sig_five]; unfold onWay; exact Prod.ext (by simp) (by simp only; linear_combination hW + p2))
      (by rw [b1]; linarith) (.inr (by simp only; nlinarith [sq_nonneg (W - D 2 - Z)])) (neg (by linarith)) pen
  -- the others pass `W`, robot 2 its row under `W`
  have pen' : (0 : ℝ) - 5 / 2 < W - 3 / 2 := by linarith
  have E12 : Ch q (st (part * C 3, W - D 2) (hts (Z - 3 / 2) (Z - 3 / 2) Z), st (part * C 3, W - D 2) (hts (0 - 5 / 2) (Z - 3 / 2) W))
      (st (part * C 3, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W), st (part * C 3, W - D 2) (hts (0 - 5 / 2) (Z - 3 / 2) W)) :=
    falls (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl (Z - 3 / 2) | exact le_refl W | (show (0 : ℝ) - 5 / 2 ≤ W - 3 / 2; linarith))
      (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl (Z - 3 / 2) | (show W ≤ Z; linarith) | (show W - 3 / 2 ≤ Z - 3 / 2; linarith))
      (by rw [b1]; linarith) (neg (by linarith)) pen'
  -- the leader goes sideways to the wrong signal point of robot 4 under `W`
  have E13 : Ch q (st (part * C 3, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W), st (part * C 3, W - D 2) (hts (0 - 5 / 2) (Z - 3 / 2) W))
      (st (C 2, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W), st (C 2, W - D 2) (hts (0 - 5 / 2) (Z - 3 / 2) W)) := by
    have := side (q := q) (L := (part * C 3, W - D 2)) (σ := 1) (s := part * C 3) (t := C 2) (v := W - D 2) (H := W) (h := hts (W - 3 / 2) (Z - 3 / 2) W)
      (k := hts (0 - 5 / 2) (Z - 3 / 2) W) (.inl rfl)
      (by rw [one_mul]) (by linarith) (by linarith) (by linarith) q0 (i := 0) (j := 1) (b := 4) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by linarith) (by show Z - 3 / 2 ≠ W; intro h; linarith) (by rw [row_low (.inr (.inl rfl))]; show Z - 3 / 2 ≠ W - 3 / 2; intro h; linarith)
      (by rw [rk_low (.inr (.inl rfl)), sig_four]; intro h; have := congrArg Prod.fst h; simp only at this; linarith) (by show Z - 3 / 2 + 3 / 4 < W - D 2; linarith) (neg (by linarith)) pen'
    rwa [one_mul] at this
  -- the second wrong call
  have d2 : |((C 2, W - D 2) : ℝ × ℝ).1| = C 2 := abs_of_pos (by linarith)
  have E14 : Ch q (st (C 2, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W), st (C 2, W - D 2) (hts (0 - 5 / 2) (Z - 3 / 2) W))
      (st (C 2, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W), st (C 2, W - D 2) (hts (0 - 5 / 2) (W - 5 / 2) W)) := by
    refine obeys (i := 4) (r := 2) (Ξ := W) (by decide) ⟨by norm_num, le_rfl⟩ (by rw [d2]; linarith) (sig_four W 2).symm
      (by rw [r2]; exact ⟨by show W - 5 / 2 < Z - 3 / 2; linarith, by show Z - 3 / 2 ≤ W; linarith⟩)
      (fun j hj hji => ?_) ⟨2, by decide, by decide, by rw [rk_low (.inl rfl)]; norm_num⟩ rfl (by rw [r2]; rfl) (fun j h4 h3 => ?_)
      (mid_of (f := 2) (by rw [d2]; linarith) (neg (by linarith)) (by decide) pen')
    · by_cases h2 : j = 2
      · subst h2; exact .inl (row_low (.inl rfl) W).symm
      · exact .inr ⟨hts_g j h2 hj hji, by rw [seat_four, abs_one]; exact near_two j hj⟩
    · by_cases h2 : j = 2
      · subst h2; rfl
      · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  exact E11.trans (E12.trans (E13.trans E14))

/-- **Two followers of the first rank get old targets that are too low.**  The start is the row `0` after rule W: the leader rests at the abscissa of
the signal point of robot `2` for the wrong rank `2`; robot `2` rests on the row with no other target; robot `4` has the target `Z` and the
others have the target `W`, all of them less than `1/10` below the row.  At the end the robots `2` and `4`, both of rank `1`, are pending, their targets are the rows of
rank `2` under `0` and under `W`; the leader is on the signal point of robot `4` for the wrong rank, and the others are on `W`, not served. -/
theorem two_low (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) : Ch q (st (-C 2, 0) (hts 0 0 0), st (-C 2, 0) (hts 0 Z W))
    (st (C 2, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W), st (C 2, W - D 2) (hts (0 - 5 / 2) (W - 5 / 2) W)) :=
  (part_one q0 q1).trans ((lead_goes (z := (0, Z)) part_home.1 (arrives rfl (by show Z = Z - (0 - D 2) + (0 - D 2); ring)) mid_home.1 mid_home.2).trans
    (part_two.trans (part_three q0 q1)))

end run

/-! ## The start and the entry -/

section start

open SevenOver (homeAt_iff waitAt_iff view_pts)
open SevenRow (offs_mid)
open SevenRowRest (Dropped OldWait)
open SevenOddLoose (plane shape_plane plane_shape World Run Norm Ext vis Fr fr_of init look_ext move_ext chain_ext dest_grid fair_run isFrame_of)
open SevenOddEnter (Entry)

/-- A level row on `0`, the leader at the abscissa `D`. -/
def level (d : ℝ) : Fin 7 → ℝ × ℝ := st (d, 0) fun _ => 0

/-- **The start**: the leader is outside the middle, at `-3/5`. -/
def first : Fin 7 → ℝ × ℝ := level (-(3 / 5))

/-- The targets after the looks of rule W of the robots in `S`; the leader is on its way to `(-C 2, 0)`. -/
def olds (S : Finset (Fin 7)) : Fin 7 → ℝ × ℝ := st (-C 2, 0) fun j => if j ∈ S then hts 0 Z W j else 0

theorem level_f (d : ℝ) {j : Fin 7} (h : j ≠ 3) : level d j = (seat j, 0) := st_f h

theorem olds_none : olds ∅ = level (-C 2) := by unfold olds level; simp only [Finset.notMem_empty, ite_false]

theorem olds_all : olds Finset.univ = st (-C 2, 0) (hts 0 Z W) := by unfold olds; simp only [Finset.mem_univ, ite_true]

theorem level_hts (d : ℝ) : level d = st (d, 0) (hts 0 0 0) := by
  unfold level; congr 1; funext j; fin_cases j <;> rfl

theorem passing : |(-(2 / 5) : ℝ)| = 2 / 5 := by rw [abs_neg, abs_of_pos (by norm_num)]

theorem level_cells {d : ℝ} (hd : |d| ≤ 1 / 2) : Cells (level d) (Equiv.refl _) := st_cells hd

theorem level_leads {d : ℝ} (hd : |d| ≤ 1 / 2) : Leads (level d) 0 3 := st_leads hd

theorem first_lt {i j : Fin 7} (h : i < j) : (first i).1 < (first j).1 := by
  have key : ∀ a b : Fin 7, a < b → ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := fun a b h => by exact_mod_cast h
  have h3 : (((3 : Fin 7) : ℕ) : ℝ) = 3 := by norm_num
  have hk := key _ _ h
  unfold first
  by_cases hi : i = 3
  · subst hi
    rw [level_f _ h.ne']
    show -(3 / 5 : ℝ) < ((j : ℕ) : ℝ) - 3
    linarith
  · by_cases hj : j = 3
    · subst hj
      rw [level_f _ hi]
      show ((i : ℕ) : ℝ) - 3 < -(3 / 5 : ℝ)
      linarith
    · rw [level_f _ hi, level_f _ hj]
      show ((i : ℕ) : ℝ) - 3 < ((j : ℕ) : ℝ) - 3
      linarith

theorem first_lt_iff {i j : Fin 7} : (first i).1 < (first j).1 ↔ i < j :=
  ⟨fun h => by
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.1 hn) with h' | h'
    · exact lt_asymm h (first_lt h')
    · rw [h'] at h; exact lt_irrefl _ h, first_lt⟩

theorem first_inj : Function.Injective (plane first) := fun i j h => by
  have h0 : (first i).1 = (first j).1 := by simpa [plane] using congrArg (fun p : P => p 0) h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h0 (first_lt h').ne
  · exact h'
  · exact absurd h0 (first_lt h').ne'

theorem seat_far : ∀ j : Fin 7, j ≠ 3 → 1 ≤ |seat j| := fun j hj => not_lt.1 (near_two j hj)

/-- **The start is in no frame.** -/
theorem first_no_frame {α c : ℝ} : ¬ IsFrame 7 α c (Finset.univ.image (plane first)) := by
  rintro ⟨hα, h⟩
  have h' : ∀ i : Fin 7, ∃ j : Fin 7, FCol 7 i (((first j).1 - c) / α) := fun i => by
    obtain ⟨p, hp, hf⟩ := h i i.isLt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    rw [fold_odd odd7] at hf
    unfold plane at hf; rw [pt_zero] at hf
    exact ⟨j, hf⟩
  choose f hf using h'
  have mono : ∀ i j : Fin 7, i < j → (f i : ℕ) < (f j : ℕ) := fun i j hij => by
    have h1 := (hf i).lt (by norm_num) (hf j) hij
    have h2 : (first (f i)).1 < (first (f j)).1 := by
      have := (div_lt_div_iff_of_pos_right hα).1 h1
      linarith
    exact first_lt_iff.1 h2
  have a0 := mono 0 1 (by decide)
  have a1 := mono 1 2 (by decide)
  have a2 := mono 2 3 (by decide)
  have a3 := mono 3 4 (by decide)
  have a4 := mono 4 5 (by decide)
  have a5 := mono 5 6 (by decide)
  have a6 := (f 6).isLt
  have f0 : f 0 = 0 := Fin.ext (by show (f 0 : ℕ) = 0; omega)
  have f3 : f 3 = 3 := Fin.ext (by show (f 3 : ℕ) = 3; omega)
  have f6 : f 6 = 6 := Fin.ext (by show (f 6 : ℕ) = 6; omega)
  have h0 := hf 0
  have h6 := hf 6
  have h3 := (hf 3).abs
  have e3 : first 3 = (-(3 / 5), 0) := rfl
  rw [f0, show first 0 = (seat 0, 0) from level_f _ (by decide)] at h0
  rw [f6, show first 6 = (seat 6, 0) from level_f _ (by decide)] at h6
  rw [f3, e3, half_seven] at h3
  have k0 : (((0 : Fin 7) : ℕ) : ℝ) = 0 := by norm_num
  have k3 : (((3 : Fin 7) : ℕ) : ℝ) = 3 := by norm_num
  have k6 : (((6 : Fin 7) : ℕ) : ℝ) = 6 := by norm_num
  have e0 : (-3 - c) / α = -3 := by
    rcases h0 with ⟨hb, -⟩ | ⟨-, h0⟩
    · have := (base_odd odd7).1 hb
      rw [half_seven, k0] at this; norm_num at this
    · have h0 : ((((0 : Fin 7) : ℕ) : ℝ) - 3 - c) / α = _ := h0
      rw [half_seven, k0] at h0
      rw [show (-3 - c : ℝ) = 0 - 3 - c by ring, h0]; norm_num
  have e6 : (3 - c) / α = 3 := by
    rcases h6 with ⟨hb, -⟩ | ⟨-, h6⟩
    · have := (base_odd odd7).1 hb
      rw [half_seven, k6] at this; norm_num at this
    · have h6 : ((((6 : Fin 7) : ℕ) : ℝ) - 3 - c) / α = _ := h6
      rw [half_seven, k6] at h6
      rw [show (3 - c : ℝ) = 6 - 3 - c by ring, h6]; norm_num
  rw [div_eq_iff hα.ne'] at e0 e6
  have c0 : c = 0 := by linarith
  have α1 : α = 1 := by linarith
  rw [k3, c0, α1] at h3
  have h3 : |(-(3 / 5 : ℝ) - 0) / 1 - (3 - 3)| ≤ 1 / 2 := h3
  rw [show (-(3 / 5 : ℝ) - 0) / 1 - (3 - 3) = -(3 / 5) by norm_num, abs_neg, abs_of_pos (by norm_num)] at h3
  norm_num at h3

theorem first_left : leftOf (Finset.univ.image (plane first)) (plane first 3 0) = 3 := by
  unfold leftOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ first_inj]
  have e : (Finset.univ.filter fun j : Fin 7 => plane first j 0 < plane first 3 0) = {0, 1, 2} := by
    ext j
    rw [Finset.mem_filter]
    have : plane first j 0 < plane first 3 0 ↔ j < 3 := by unfold plane; rw [pt_zero, pt_zero]; exact first_lt_iff
    rw [this]; clear this
    revert j; decide
  rw [e]; rfl

theorem first_right : rightOf (Finset.univ.image (plane first)) (plane first 3 0) = 3 := by
  unfold rightOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ first_inj]
  have e : (Finset.univ.filter fun j : Fin 7 => plane first 3 0 < plane first j 0) = {4, 5, 6} := by
    ext j
    rw [Finset.mem_filter]
    have : plane first 3 0 < plane first j 0 ↔ 3 < j := by unfold plane; rw [pt_zero, pt_zero]; exact first_lt_iff
    rw [this]; clear this
    revert j; decide
  rw [e]; rfl

/-- **Rule C at the start**: the leader has three robots on each side, so its place is the middle. -/
theorem first_dest : worldDest 1 (plane first 3) (othersOf (fun j => (plane first j, hue j)) 3) = pt 0 0 := by
  have hv := Two.viewOf (c := hue) first_inj twice 3
  have hsc := scene_of_world (World seven twice first_inj).2 (p := plane first) first_inj (3 : Fin 7)
  refine step_unique (.inl rfl) hsc (worldDest_spec (.inl rfl) hsc) ?_
  change Step 1 (plane first 3) (othersOf (fun j => (plane first j, hue j)) 3) (pt 0 0)
  set O := othersOf (fun j => (plane first j, hue j)) 3
  have hO : O.card + 1 = 7 := hv.card
  have mO : ∀ j : Fin 7, j ≠ 3 → (plane first j, hue j) ∈ O := fun j hj => (hv.mem _).2 ⟨j, hj, rfl⟩
  have hK : 1 < (pal O).card := Finset.one_lt_card.2
    ⟨hue 0, Finset.mem_image.2 ⟨_, mO 0 (by decide), rfl⟩, hue 2, Finset.mem_image.2 ⟨_, mO 2 (by decide), rfl⟩, by decide⟩
  have hS : pos (plane first 3) O = Finset.univ.image (plane first) := hv.pos_eq
  have p0 : ∀ j, plane first j 0 = (first j).1 := fun j => pt_zero _ _
  have ff : ∀ {j : Fin 7}, j ≠ 3 → first j = (seat j, 0) := fun h => level_f _ h
  have fl : first 3 = (-(3 / 5), 0) := rfl
  have p1 : ∀ j, plane first j 1 = 0 := fun j => by
    unfold plane; rw [pt_one]
    by_cases hj : j = 3
    · rw [hj, fl]
    · rw [ff hj]
  have f0 : (first 0).1 = -3 := by rw [ff (by decide)]; show (((0 : Fin 7) : ℕ) : ℝ) - 3 = -3; norm_num
  have f6 : (first 6).1 = 3 := by rw [ff (by decide)]; show (((6 : Fin 7) : ℕ) : ℝ) - 3 = 3; norm_num
  have mS : ∀ j, plane first j ∈ pos (plane first 3) O := fun j => by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine .inr ⟨fun h => absurd h.1 (by omega), .inr ⟨?_, .inr ⟨by omega, .inr ⟨by omega, .inl ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
  · rintro ⟨p, hp, q, hq, hne, h⟩
    rw [hS] at hp hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rw [p0, p0] at h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (first_lt h').ne h
    · exact hne (by rw [h'])
    · exact (first_lt h').ne' h
  · intro q hq
    obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
    exact (p1 j).trans (p1 3).symm
  · rintro ⟨α, c, h⟩
    rw [hO, hS] at h
    exact first_no_frame h
  · refine ⟨by rw [pt_one, p1], plane first 0, mS 0, plane first 6, mS 6, fun z hz => ?_, 0, ?_, .inr ⟨?_, pt_zero _ _⟩⟩
    · rw [hS] at hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [p0, p0, p0]
      constructor
      · rcases eq_or_ne j 0 with rfl | h
        · exact le_rfl
        · exact (first_lt (Fin.pos_of_ne_zero h)).le
      · rcases eq_or_ne j 6 with rfl | h
        · exact le_rfl
        · exact (first_lt (by
            have h1 := j.isLt
            have h2 : (j : ℕ) ≠ 6 := fun k => h (Fin.ext k)
            show (j : ℕ) < 6; omega)).le
    · unfold IsSpot
      rw [hS, first_left, first_right, p0, p0, f0, f6]; norm_num
    · rintro ⟨q, hq, h⟩
      obtain ⟨j, hj, rfl⟩ := (hv.mem q).1 hq
      have h : (plane first j 0 - plane first 3 0) * (plane first j 0 - 0) ≤ 0 := h
      rw [p0, p0, ff hj, fl] at h
      have h : (seat j - -(3 / 5)) * (seat j - 0) ≤ 0 := h
      have hs := seat_far j hj
      rcases le_abs.1 hs with h1 | h1 <;> nlinarith

/-- The heights of the targets of rule W. -/
theorem old_bounds {j : Fin 7} (h2 : j ≠ 2) (h3 : j ≠ 3) : -(1 / 10) ≤ hts 0 Z W j ∧ hts 0 Z W j ≤ -(3 / 50) := by
  obtain ⟨-, -, -, -, -, -, n7, n8, -⟩ := numbers
  have hW : W = Z - 1 / 100 := rfl
  by_cases h4 : j = 4
  · subst h4; exact ⟨by show -(1 / 10) ≤ Z; linarith, n8⟩
  · rw [hts_g j h2 h3 h4]; exact ⟨n7, by linarith⟩

/-- **Rule W for one follower**, while the leader passes `(-2/5, 0)`: it gets the destination `-1/10` and is stopped before it. -/
theorem wait_look {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) {i : Fin 7} (h3 : i ≠ 3) (h2 : i ≠ 2) {S : Finset (Fin 7)} (hS : i ∉ S) :
    Act hue q (level (-(2 / 5)), olds S) (level (-(2 / 5)), olds (insert i S)) := by
  obtain ⟨b1, b2⟩ := old_bounds h2 h3
  have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
  have hc := level_cells p25
  have hl := level_leads p25
  have xi := level_f (-(2 / 5)) h3
  have xl : level (-(2 / 5)) 3 = (-(2 / 5), 0) := rfl
  have inn : ∀ {f}, Inner 7 (level (-(2 / 5)) f).1 ↔ f ≠ 3 := inner_ne odd7 seven hc hl
  obtain ⟨Q, hQ⟩ := sight_ex (level (-(2 / 5))) hue i (level (-(2 / 5)) i).2
  have hv := view_pts hQ
  have hwt : WaitX (level (-(2 / 5))) (0 + (level (-(2 / 5)) i).2) := by
    rw [xi]
    refine ⟨fun b l h => ?_, fun f hf => ?_⟩
    · obtain rfl := (base_odd odd7).1 h.1
      obtain rfl := lead_one seven hc h hl
      rw [xl, offs_mid]
      exact ⟨passing, by norm_num⟩
    · rw [level_f _ (inn.1 hf)]; norm_num
  have hwt := (waitAt_iff hv).2 hwt
  have hs : GridStep 1 7 (palette hue) Q (level (-(2 / 5)) i).1 ((level (-(2 / 5)) i).1, 0 - 1 / 10) := by
    refine .inr ⟨?_, .inl ⟨⟨0, hwt⟩, 0, hwt, .inl ⟨inn.2 h3, rfl⟩⟩⟩
    rintro ⟨H, h⟩
    obtain ⟨h1, h2, -⟩ := (homeAt_iff hv).1 h
    have a1 := h1 0 (inn.2 (by decide))
    have a2 := (h2 0 3 hl).2
    rw [level_f _ (by decide)] at a1
    rw [xl, offs_mid] at a2
    have a1 : (0 : ℝ) = _ := a1
    have a2 : (0 : ℝ) = _ + |(-(2 / 5) : ℝ)| / 4 := a2
    rw [passing] at a2
    linarith
  have hy : olds S i = level (-(2 / 5)) i := by
    rw [xi]; unfold olds; rw [st_f h3]; simp only [hS, ite_false]
  refine look_act (z := (seat i, hts 0 Z W i)) hy hQ hs (upd_st h3 (by simp) fun j hj _ => by simp [hj]).symm ?_
  rw [xi]
  have := toward_down (p := (seat i, (0 : ℝ))) (D := 0 - 1 / 10) (w := hts 0 Z W i) (by norm_num) (by linarith) (by linarith) hq.1 (by linarith [hq.2])
  rwa [show ((seat i, (0 : ℝ)).1, (seat i, (0 : ℝ)).2 + hts 0 Z W i) = (seat i, hts 0 Z W i) from by rw [zero_add]] at this

theorem wait_looks {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) (S : Finset (Fin 7)) :
    Relation.ReflTransGen (Go hue q fun p => p.1 = level (-(2 / 5)) ∧ p.2 3 = (-C 2, 0)) (level (-(2 / 5)), level (-C 2)) (level (-(2 / 5)), olds S) := by
  induction S using Finset.induction_on with
  | empty => rw [olds_none]
  | insert i S hi ih =>
    by_cases h : i = 3 ∨ i = 2
    · have e1 : olds (insert i S) = olds S := funext fun j => by
        by_cases h3 : j = 3
        · rw [h3]; rfl
        unfold olds; rw [st_f h3, st_f h3]
        by_cases hj : j = i
        · have h2 : j = 2 := by rcases h with h | h; exacts [absurd (hj.trans h) h3, hj.trans h]
          have h0 : hts 0 Z W j = 0 := by rw [h2]; rfl
          simp only [h0, ite_self]
        · simp only [Finset.mem_insert, hj, false_or]
      rw [e1]; exact ih
    · exact ih.tail ⟨wait_look hq (fun k => h (.inl k)) (fun k => h (.inr k)) hi, rfl, rfl⟩

variable {δ : ℝ}

/-- The event runs from the start `first`. -/
abbrev Runs (δ : ℝ) := Run seven twice first_inj δ

/-- **The first part of the runs**: the leader goes from `-3/5` to `(-C 2, 0)`; it is at `-2/5` from the time `N₂` to the time `N₃`, and then the
followers have the targets of `olds`; it is at `(-C 2, 0)` at the time `N₄`. -/
structure Opened (r : Runs δ) (N₂ N₃ N₄ : ℕ) : Prop where
  le₁ : N₂ ≤ N₃
  le₂ : N₃ ≤ N₄
  one : ∀ k ≤ N₂, (vis (r.state k)).1 = first ∨ vis (r.state k) = (level (-(2 / 5)), level (-C 2))
  two : ∀ k, N₂ ≤ k → k ≤ N₃ → (vis (r.state k)).1 = level (-(2 / 5)) ∧ (vis (r.state k)).2 3 = (-C 2, 0)
  start : vis (r.state N₂) = (level (-(2 / 5)), level (-C 2))
  aims : vis (r.state N₃) = (level (-(2 / 5)), olds Finset.univ)
  three : ∀ k, N₃ ≤ k → k ≤ N₄ → vis (r.state k) = (level (-(2 / 5)), olds Finset.univ) ∨ vis (r.state k) = (level (-C 2), olds Finset.univ)
  stop : vis (r.state N₄) = (level (-C 2), olds Finset.univ)

theorem Opened.congr {r r' : Runs δ} {N₂ N₃ N₄ : ℕ} (h : Opened r N₂ N₃ N₄) (e : ∀ k ≤ N₄, r'.state k = r.state k) : Opened r' N₂ N₃ N₄ := by
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨a, b, fun k hk => ?_, fun k k1 k2 => ?_, ?_, ?_, fun k k1 k2 => ?_, ?_⟩
  · rw [e k (by omega)]; exact h1 k hk
  · rw [e k (by omega)]; exact h2 k k1 k2
  · rw [e _ (by omega)]; exact h3
  · rw [e _ b]; exact h4
  · rw [e k k2]; exact h5 k k1 k2
  · rw [e _ le_rfl]; exact h6

theorem opened_ex (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ (r : Runs δ) (N₂ N₃ N₄ : ℕ), SevenOddLoose.Good r ∧ Opened r N₂ N₃ N₄ ∧ Norm hue (r.state N₄) (level (-C 2)) (olds Finset.univ) ∧ Fr (r.state N₂) := by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  obtain ⟨r₀, g₀, m₀⟩ := init (x₀ := first) seven twice δ first_inj
  have fl : first 3 = (-(3 / 5), 0) := rfl
  have den : 0 < 3 / 5 - C 2 := by linarith
  have ez : ((-C 2, (0 : ℝ)) : ℝ × ℝ) = partWay (first 3) (0, 0) (1 - 5 / 3 * C 2) := by
    rw [fl]; unfold partWay
    exact Prod.ext (by simp only; ring) (by simp)
  obtain ⟨r₁, N₁, g₁, E₁, m₁, -⟩ := look_ext (O := fun p => p.1 = first ∨ p = (level (-(2 / 5)), level (-C 2))) odd7 g₀ m₀ (i := 3) (d := (0, 0)) rfl
    first_dest (β := 1 - 5 / 3 * C 2) (by linarith) (by linarith) ez (.inr (by
      rw [fl]; unfold Six.Service.sqDist
      show δ ^ 2 ≤ (-C 2 - -(3 / 5)) ^ 2 + (0 - 0) ^ 2
      nlinarith)) (y' := level (-C 2)) upd_lead (.inl rfl) (.inl rfl)
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := move_ext (O := fun p => p.1 = first ∨ p = (level (-(2 / 5)), level (-C 2))) (i := 3) (β := 1 / 5 / (3 / 5 - C 2)) odd7 g₁ m₁
    (by positivity) ((div_le_one den).2 (by linarith)) (.inl rfl) (x' := level (-(2 / 5))) (by
      have := div_mul_cancel₀ (1 / 5 : ℝ) den.ne'
      have e : partWay (first 3) (level (-C 2) 3) (1 / 5 / (3 / 5 - C 2)) = (-(2 / 5), 0) := by
        rw [fl]; show partWay _ (-C 2, 0) _ = _
        unfold partWay
        refine Prod.ext ?_ (by simp)
        simp only
        linear_combination this
      rw [e]; exact upd_lead) (.inr rfl)
  have aC : |-C 2| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
  have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
  have F₂ : Fr (r₂.state N₂) := fr_of (m₂.vis odd7) (level_cells p25) (level_cells aC)
  obtain ⟨r₃, N₃, g₃, E₃, m₃, -⟩ := chain_ext odd7 two_hues h0 (wait_looks ⟨h0.le, h1⟩ Finset.univ) ⟨rfl, rfl⟩ g₂ le_rfl F₂ m₂
  obtain ⟨r₄, N₄, g₄, E₄, m₄⟩ := move_ext (O := fun p => p = (level (-(2 / 5)), olds Finset.univ) ∨ p = (level (-C 2), olds Finset.univ)) (i := 3) (β := 1) odd7 g₃ m₃
    zero_le_one le_rfl (.inl rfl) (x' := level (-C 2)) (by
      have e : partWay (level (-(2 / 5)) 3) (olds Finset.univ 3) 1 = (-C 2, 0) := by
        show partWay (-(2 / 5), 0) (-C 2, 0) 1 = _; unfold partWay; exact Prod.ext (by simp) (by simp)
      rw [e]; exact upd_lead) (.inr rfl)
  have E := E₁.trans E₂
  have i3 := E₃.le
  have i4 := E₄.le
  have s₃ : ∀ k ≤ N₃, r₄.state k = r₃.state k := E₄.old
  have s₂ : ∀ k ≤ N₂, r₄.state k = r₂.state k := fun k hk => (s₃ k (hk.trans i3)).trans (E₃.old k hk)
  refine ⟨r₄, N₂, N₃, N₄, g₄, ⟨i3, i4, fun k hk => ?_, fun k k1 k2 => ?_, ?_, ?_, E₄.ok, m₄.vis odd7⟩, m₄, by rw [s₂ _ le_rfl]; exact F₂⟩
  · rw [s₂ k hk]; exact E.ok k (Nat.zero_le k) hk
  · rw [s₃ k k2]; exact E₃.ok k k1 k2
  · rw [s₂ _ le_rfl]; exact m₂.vis odd7
  · rw [s₃ _ le_rfl]; exact m₃.vis odd7

/-- **What the first part gives**: a time `s` with `Entry`, the row at the height `0`; the crossing of `2/5` with an old target; the first
`Dropped` row is the one with the leader at `(-C 2, 0)`. -/
theorem Opened.entry {r : Runs δ} {N₂ N₃ N₄ : ℕ} (h : Opened r N₂ N₃ N₄) (h0 : 0 < δ) (hr : EAdmitted (axesAt δ) (World seven twice first_inj).1 r) :
    ∃ s ≤ N₂, Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ Leads (placesAt r 1 0 s) 0 (3 : Fin 7) ∧ (∃ t, OldWait r 1 0 s (3 : Fin 7) t) ∧
      Dropped r 1 0 0 N₄ ∧ ∀ t, s ≤ t → t ≤ N₄ → Dropped r 1 0 0 t → vis (r.state t) = (level (-C 2), olds Finset.univ) := by
  obtain ⟨i3, i4, H1, H2, H3, H4, H5, H6⟩ := h
  obtain ⟨n1, n2, n3, -⟩ := numbers
  have a2 : |-C 2| = C 2 := by rw [abs_neg, abs_of_pos (by linarith)]
  have aC : |-C 2| ≤ 1 / 2 := by rw [a2]; linarith
  have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
  have isF : ∀ t, vis (r.state t) = (level (-(2 / 5)), level (-C 2)) → IsFrame 7 1 0 (Finset.univ.image (r.posAt t)) := fun t ht =>
    isFrame_of (e := Equiv.refl _) (by
      have : shape 7 1 0 (r.posAt t) = level (-(2 / 5)) := congrArg Prod.fst ht
      rw [this]; exact level_cells p25)
  have noF : ∀ t, (vis (r.state t)).1 = first → ∀ α c, ¬ IsFrame 7 α c (Finset.univ.image (r.posAt t)) := fun t ht α c => by
    have e : r.posAt t = plane first := (plane_shape odd7 (r.posAt t)).symm.trans (congrArg plane ht)
    rw [e]; exact first_no_frame
  obtain ⟨s, sN, ⟨α, c, hs⟩, hmin⟩ := first_frame (r := r) ⟨1, 0, isF N₂ H3⟩
  have Vs : vis (r.state s) = (level (-(2 / 5)), level (-C 2)) := (H1 s sN).resolve_left fun h => noF s h α c hs
  have s0 : s ≠ 0 := by
    rintro rfl
    have h1 : (vis (r.state 0)).1 = first := by
      have e : r.posAt 0 = plane first := start_at hr
      show shape 7 1 0 (r.posAt 0) = first
      rw [e]; exact shape_plane odd7 first
    exact noF 0 h1 α c hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero s0
  have hF := isF _ Vs
  have hE : Entry r 1 0 (d + 1) := ⟨hmin, p2_enter δ h0 _ r hr seven two_hues 1 0 _ hF,
    enterRow δ h0 _ r hr seven two_hues 1 0 d (fun u hu => hmin u (by omega)) hF, spacing δ h0 _ r hr seven two_hues 1 0 _ hmin hF⟩
  have all : ∀ t, d + 1 ≤ t → t ≤ N₂ → vis (r.state t) = (level (-(2 / 5)), level (-C 2)) := fun t h1 h2 => (H1 t h2).resolve_left fun h =>
    noF t h 1 0 (p2_frame δ h0 _ r hr seven two_hues 1 0 _ hE.framed t h1).isFrame
  have pass : ∀ t, d + 1 ≤ t → t ≤ N₃ → (vis (r.state t)).1 = level (-(2 / 5)) ∧ (vis (r.state t)).2 3 = (-C 2, 0) := fun t h1 h2 => by
    rcases Nat.lt_or_ge N₂ t with h | h
    · exact H2 t h.le h2
    · rw [all t h1 h]; exact ⟨rfl, rfl⟩
  have l25 := level_leads p25
  have lD := level_leads aC
  have l3 : ∀ d, level d 3 = (d, 0) := fun _ => rfl
  have o3 : olds Finset.univ 3 = (-C 2, 0) := rfl
  refine ⟨d + 1, sN, hE, fun i => ?_, ?_, ?_, ?_, fun t h1 h2 hd => ?_⟩
  · have e : (r.posAt (d + 1) i 1 - 0) / 1 = (level (-(2 / 5)) i).2 := congrArg Prod.snd (congrFun (congrArg Prod.fst Vs) i)
    have : (level (-(2 / 5)) i).2 = 0 := by
      by_cases hi : i = 3
      · rw [hi]; rfl
      · rw [level_f _ hi]
    rw [this, sub_zero] at e; exact e
  · show Leads (vis (r.state (d + 1))).1 0 3
    rw [Vs]; exact l25
  · -- the first change of the target of robot `0`
    by_contra hno
    have key : ∀ t, N₂ ≤ t → t ≤ N₃ → (vis (r.state t)).2 0 = (seat 0, 0) := fun t ht => by
      induction t, ht using Nat.le_induction with
      | base => intro _; rw [H3]; exact level_f (-C 2) (j := 0) (by decide)
      | succ t ht ih =>
        intro h2
        by_contra hne
        refine hno ⟨t, by omega, fun t' h3 h4 h => ?_, ?_, (0 : Fin 7), by decide, fun h => hne (Eq.trans h (ih (by omega)))⟩
        · obtain ⟨e1, e2⟩ := pass t' h3 (by omega)
          have h : (vis (r.state t')).2 3 = (vis (r.state t')).1 3 := h
          rw [e1, e2, l3] at h
          have := congrArg Prod.fst h
          simp only at this; linarith
        · show |((vis (r.state t)).1 3).1| = 2 / 5
          rw [(pass t (by omega) (by omega)).1, l3]; exact passing
    have h1 := key N₃ i3 le_rfl
    rw [H4] at h1
    have h1 : olds Finset.univ 0 = (seat 0, 0) := h1
    rw [olds_all, st_f (by decide)] at h1
    have := congrArg Prod.snd h1
    have b := (old_bounds (j := 0) (by decide) (by decide)).2
    simp only at this; linarith
  · have hd : SevenRowRest.Drop (level (-C 2)) (olds Finset.univ) 0 := by
      refine ⟨fun l h => ?_, fun f hf => ?_⟩
      · obtain rfl := lead_one seven (level_cells aC) h lD
        rw [l3, o3]; exact ⟨rfl, rfl⟩
      · have hne : f ≠ 3 := (inner_ne odd7 seven (level_cells aC) lD).1 hf
        rw [level_f _ hne, olds_all, st_f hne]
        by_cases h2 : f = 2
        · subst h2; show (0 : ℝ) - 1 / 10 ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0; norm_num
        · obtain ⟨b1, b2⟩ := old_bounds h2 hne
          exact ⟨by simp only; linarith, by simp only; linarith, le_rfl⟩
    show SevenRowRest.Drop (vis (r.state N₄)).1 (vis (r.state N₄)).2 0 ∧ ∀ l, Leads (vis (r.state N₄)).1 0 l →
      (vis (r.state N₄)).2 l = (vis (r.state N₄)).1 l ∧ |((vis (r.state N₄)).1 l).1| < 2 / 5
    rw [H6]
    refine ⟨hd, fun l h => ?_⟩
    obtain rfl := lead_one seven (level_cells aC) h lD
    show olds Finset.univ 3 = level (-C 2) 3 ∧ |(level (-C 2) 3).1| < 2 / 5
    rw [o3, l3]; exact ⟨rfl, by show |-C 2| < _; rw [a2]; linarith⟩
  · have no : (vis (r.state t)).1 ≠ level (-(2 / 5)) := fun e => by
      have h := (hd.2 (3 : Fin 7) (by show Leads (vis (r.state t)).1 0 3; rw [e]; exact l25)).2
      have h : |((vis (r.state t)).1 3).1| < 2 / 5 := h
      rw [e, l3] at h
      have h : |(-(2 / 5) : ℝ)| < 2 / 5 := h
      rw [passing] at h; exact lt_irrefl _ h
    rcases Nat.lt_or_ge N₃ t with h | h
    · exact (H5 t h.le h2).resolve_left fun e => no (by rw [e])
    · exact absurd (pass t h1 h).1 no

/-- **The state with two wrong calls is not `Closed`** (`SevenOddLeft.Closed`): two followers are pending, the leader has the last rank, and it is beside
the middle column, on the side of robot `4`. -/
theorem not_closed {r : Runs δ} {t : ℕ} (hx : SevenSpan.plc r 1 0 t = st (C 2, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W))
    (hy : SevenSpan.tgt r 1 0 t = st (C 2, W - D 2) (hts (0 - 5 / 2) (W - 5 / 2) W)) : ¬ SevenOddLeft.Closed r 1 0 (3 : Fin 7) t := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have hW : W = Z - 1 / 100 := rfl
  have rl : SevenSpanMid.rr hue 3 = 2 := by unfold SevenSpanMid.rr; rw [rk_hue]; rfl
  have p2 : st (C 2, W - D 2) (hts (0 - 5 / 2) (W - 5 / 2) W) 2 ≠ st (C 2, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W) 2 := fun h => by
    have : (0 : ℝ) - 5 / 2 = W - 3 / 2 := congrArg Prod.snd h
    linarith
  have p4 : st (C 2, W - D 2) (hts (0 - 5 / 2) (W - 5 / 2) W) 4 ≠ st (C 2, W - D 2) (hts (W - 3 / 2) (Z - 3 / 2) W) 4 := fun h => by
    have : W - 5 / 2 = Z - 3 / 2 := congrArg Prod.snd h
    linarith
  have c0 : C 2 ≠ 0 := by linarith
  rintro (⟨v, a, -, -, h, -⟩ | ⟨v, A, -, hI⟩ | ⟨v, hM⟩ | ⟨v, a, hC⟩)
  · rw [hx, hy] at h
    by_cases ha : a = 2
    · exact p4 (h 4 (by rw [ha]; decide))
    · exact p2 (h 2 fun h' => ha h'.symm)
  · have hI : SevenOddHeld.In hue (SevenSpan.plc r 1 0 t) (SevenSpan.tgt r 1 0 t) 3 v A := hI
    rw [hx, hy] at hI
    have hv : W - D 2 ≤ v := hI.ba.xl.2
    rcases hI.st 2 (by decide) with h | h | h
    · have h : v - 1 / 10 ≤ 0 - 5 / 2 := h
      linarith
    · exact p2 h.1
    · obtain ⟨-, k, k1, k2, h, -⟩ := h
      have h : ((C 2, W - D 2) : ℝ × ℝ) = sig 7 (palette hue).card 0 v (seat 2) k := h
      rw [sig_two] at h
      have h := congrArg Prod.fst h
      have kk : k = 1 ∨ k = 2 := by rw [card_hue] at k2; omega
      rcases kk with rfl | rfl <;> simp only at h <;> linarith
  · have := hM.rl.symm.trans rl
    exact absurd this (by norm_num)
  · have hC : SevenOddLeft.CallSignals hue (SevenSpan.plc r 1 0 t) (SevenSpan.tgt r 1 0 t) 3 v a := hC
    rw [hx, hy] at hC
    rcases hC.ld with ⟨h, -⟩ | ⟨h, -⟩
    · exact c0 (congrArg Prod.fst h)
    · exact c0 h

/-- **REFUTATION of "never two followers with old targets from wrong calls after an entry"**, for `n = 7`, two colours, a leader of the last rank.
There is an admitted run from idle robots with an `Entry` at the time `s` and a state `Held` at the time `t₁`, without a crowd, and a time `t ≥ t₁` at which the
robots `2` and `4`, both of rank `1`, are pending, and both targets are below their right rows under **every** level `V ≥ W - 1/2`.  The other followers are
on the level `W` and not served; the leader is on the signal point of robot `4` for the wrong rank `2`; and the state at
the time `t` is not `Closed` (nothing is said of other times). -/
theorem two_wrong_calls (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven twice first_inj).1 r ∧ ∃ s t₁ t, s ≤ t₁ ∧ t₁ ≤ t ∧
      Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ SevenOddEnter.Held r 1 0 0 s t₁ (3 : Fin 7) ∧
      (∀ t', s ≤ t' → t' ≤ t₁ → Dropped r 1 0 0 t' → ¬ SevenOddHeld.Crowd r 1 0 0 t') ∧
      (rk (palette hue) (hue 2) = 1 ∧ rk (palette hue) (hue 4) = 1 ∧ rk (palette hue) (hue 3) = 2 ∧ (palette hue).card = 2) ∧
      (∀ i : Fin 7, i = 2 ∨ i = 4 → aimsAt r 1 0 t i ≠ placesAt r 1 0 t i ∧
        ∀ V, W - 1 / 2 ≤ V → (aimsAt r 1 0 t i).2 < rowOf hue V i) ∧
      (∀ j : Fin 7, j ≠ 2 → j ≠ 3 → j ≠ 4 → placesAt r 1 0 t j = (seat j, W)) ∧
      placesAt r 1 0 t (3 : Fin 7) = sig 7 (palette hue).card 0 W (seat 4) 2 ∧ ¬ SevenOddLeft.Closed r 1 0 (3 : Fin 7) t := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have hZ : Z = D 1 - D 2 := rfl
  have hW : W = Z - 1 / 100 := rfl
  have aN : ∀ {t : ℝ}, 0 < t → |-t| = t := fun h => by rw [abs_neg, abs_of_pos h]
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, m₁, F₁⟩ := opened_ex h0 h1
  have iN := O₁.le₁.trans O₁.le₂
  have eo := olds_all
  have el := level_hts (-C 2)
  have d0 : Mid (level (-C 2), olds Finset.univ) := by
    refine ⟨by show |-C 2| < _; rw [aN (by linarith)]; linarith, fun j h3 h2 => ?_, 0, by decide, fun h => ?_⟩
    · show (olds Finset.univ j).2 < 0
      rw [eo, st_f h3]; have := (old_bounds h2 h3).2; simp only; linarith
    · have h : olds Finset.univ 0 = level (-C 2) 0 := h
      rw [eo, st_f (by decide), level_f _ (by decide)] at h
      have := congrArg Prod.snd h
      have b := (old_bounds (j := 0) (by decide) (by decide)).2
      simp only at this; linarith
  have c1 := part_one h0.le h1
  rw [← el, ← eo] at c1
  obtain ⟨r₂, N₅, g₂, E₂, m₂, d2⟩ := chain_ext odd7 two_hues h0 c1 d0 g₁ iN F₁ m₁
  have F₂ : Fr (r₂.state N₂) := by rw [E₂.old _ iN]; exact F₁
  set xc := st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z) with hxc
  set yc := st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W) with hyc
  obtain ⟨step, snd⟩ := part_home
  have hcc : Cells xc (Equiv.refl _) := st_cells (by show |-C 1| ≤ _; rw [aN (by linarith)]; linarith)
  obtain ⟨Q, hQ⟩ := sight_ex xc hue 3 (xc 3).2
  have go2 := dest_grid odd7 seven two_hues twice hcc hQ (step Q hQ)
  have e02 : Z - (0 - D 2) + (xc 3).2 = Z := by show Z - (0 - D 2) + (0 - D 2) = Z; ring
  simp only at go2
  rw [e02] at go2
  obtain ⟨r₃, N₆, g₃, E₃, m₃, k, k1, k2, kL, kv, kv', kb, ka⟩ := look_ext (O := Mid) (i := 3) (z := (0, Z)) (d := (0, Z))
    (β := 1) odd7 g₂ m₂ rfl go2 zero_le_one le_rfl
    (by unfold partWay; exact Prod.ext (by simp) (by simp)) (.inl rfl) upd_lead d2 mid_home.1
  have i₅ : N₂ ≤ N₅ := iN.trans E₂.le
  have F₃ : Fr (r₃.state N₂) := by rw [E₃.old _ i₅]; exact F₂
  have c3 : Ch δ (xc, st (0, Z) (hts (0 - 5 / 2) Z W)) _ :=
    (Relation.ReflTransGen.single ⟨by
      have := Act.move (col := hue) (q := δ) xc (st (0, Z) (hts (0 - 5 / 2) Z W)) 3 1 zero_le_one le_rfl
      rwa [show partWay (xc 3) (st (0, Z) (hts (0 - 5 / 2) Z W) 3) 1 = (0, Z) from by
        show partWay (-C 1, 0 - D 2) (0, Z) 1 = _; unfold partWay; exact Prod.ext (by simp) (by simp), upd_lead] at this, mid_home.2⟩).trans
      (part_two.trans (part_three h0.le h1))
  obtain ⟨r₄, N₇, g₄, E₄, m₄, -⟩ := chain_ext odd7 two_hues h0 c3 mid_home.1 g₃ (i₅.trans E₃.le) F₃ m₃
  obtain ⟨r, hr, sr, ev⟩ := fair_run g₄ N₇
  have j4 := E₂.le
  have j5 := E₃.le
  have j6 := E₄.le
  have s3 : ∀ t ≤ N₆, r.state t = r₃.state t := fun t h => (sr t (h.trans j6)).trans (E₄.old t h)
  have s2 : ∀ t ≤ N₅, r.state t = r₂.state t := fun t h => (s3 t (h.trans j5)).trans (E₃.old t h)
  have s1 : ∀ t ≤ N₄, r.state t = r₁.state t := fun t h => (s2 t (h.trans j4)).trans (E₂.old t h)
  have O := O₁.congr s1
  obtain ⟨s, sN, hE, hρ, hl, hw, hD, hd⟩ := O.entry h0 hr
  have i1 : s ≤ N₄ := sN.trans iN
  have looks : r.Looks k (3 : Fin 7) :=
    ⟨(ev k (by omega)).trans ((E₄.evs k k2).trans kL.1), by rw [s3 k k2.le]; exact kL.2⟩
  have Vk : vis (r.state k) = (xc, yc) := by rw [s3 k k2.le]; exact kv
  have good : SevenRowRest.Good r 1 0 k (3 : Fin 7) := ⟨.inl looks, .inr (by
    show SevenMixed.Snd hue (vis (r.state k)).1 3
    rw [Vk]; exact snd)⟩
  have hx : ∃ t, N₄ ≤ t ∧ SevenRowRest.Good r 1 0 t (3 : Fin 7) := ⟨k, by omega, good⟩
  obtain ⟨p1, p2⟩ := Nat.find_spec hx
  have p3 : Nat.find hx ≤ k := Nat.find_min' hx ⟨by omega, good⟩
  have p4 : ∀ t, N₄ ≤ t → t < Nat.find hx → ¬ SevenRowRest.Good r 1 0 t (3 : Fin 7) := fun t h h' hG => Nat.find_min hx h' ⟨h, hG⟩
  generalize Nat.find hx = t₁ at p1 p2 p3 p4
  have dips : ∀ t, N₄ ≤ t → t ≤ k → Mid (vis (r.state t)) := fun t h h' => by
    rcases Nat.lt_or_ge N₅ t with h2 | h2
    · rw [s3 t (h'.trans k2.le), kb t h2.le h']; exact d2
    · rw [s2 t h2]; exact E₂.ok t h h2
  have noC : ∀ t, Mid (vis (r.state t)) → ¬ SevenOddHeld.Crowd r 1 0 0 t := by
    rintro t ⟨-, hdip, -⟩ ⟨A, ⟨a, b, d, ha, hb, hd', ab, ad, bd⟩, -, hA⟩
    have only : ∀ j : Fin 7, A j → j = 3 ∨ j = 2 := fun j hj => by
      obtain ⟨-, q2, q3⟩ := hA j hj
      by_contra h
      have q4 : ((vis (r.state t)).2 j).2 = 0 := (congrArg Prod.snd q2).trans q3
      exact (hdip j (fun k => h (.inl k)) (fun k => h (.inr k))).ne q4
    rcases only a ha with h1 | h1 <;> rcases only b hb with h2 | h2 <;> rcases only d hd' with h3 | h3 <;>
      first | exact ab (h1.trans h2.symm) | exact ad (h1.trans h3.symm) | exact bd (h2.trans h3.symm)
  have S4 : vis (r.state N₄) = (level (-C 2), olds Finset.univ) := O.stop
  have V7 := m₄.vis odd7
  rw [← sr _ le_rfl] at V7
  refine ⟨r, hr, s, t₁, N₇, i1.trans p1, by omega, hE, hρ, ⟨hl, hw, ⟨N₄, i1, p1, hD, .inr ⟨?_, p2, p4⟩⟩, ?_⟩, fun t h h' hdt => ?_,
    ⟨rk_low (.inl rfl), rk_low (.inr (.inl rfl)), by rw [rk_hue]; rfl, card_hue⟩, fun i hi => ?_, fun j j2 j3 j4 => ?_, ?_, not_closed (congrArg Prod.fst V7) (congrArg Prod.snd V7)⟩
  · show ((vis (r.state N₄)).1 3).1 ≠ 0
    rw [S4]; show -C 2 ≠ 0; linarith
  · exact (dips t₁ p1 p3).2.2
  · rcases Nat.lt_or_ge N₄ t with h2 | h2
    · exact noC t (dips t h2.le (h'.trans p3))
    · refine noC t ?_
      rw [hd t h h2 hdt]; exact d0
  · show (vis (r.state N₇)).2 i ≠ (vis (r.state N₇)).1 i ∧ ∀ V, W - 1 / 2 ≤ V → ((vis (r.state N₇)).2 i).2 < rowOf hue V i
    rw [V7]
    rcases hi with rfl | rfl
    · refine ⟨fun h => ?_, fun V hV => ?_⟩
      · have : (0 : ℝ) - 5 / 2 = W - 3 / 2 := congrArg Prod.snd h
        linarith
      · rw [row_low (.inl rfl)]; show (0 : ℝ) - 5 / 2 < V - 3 / 2; linarith
    · refine ⟨fun h => ?_, fun V hV => ?_⟩
      · have : W - 5 / 2 = Z - 3 / 2 := congrArg Prod.snd h
        linarith
      · rw [row_low (.inr (.inl rfl))]; show W - 5 / 2 < V - 3 / 2; linarith
  · show (vis (r.state N₇)).1 j = _
    rw [V7]; show st _ (hts _ _ W) j = _
    rw [st_f j3, hts_g j j2 j3 j4]
  · show (vis (r.state N₇)).1 3 = _
    rw [V7, sig_four]; rfl

end start

end SevenOddEntry

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
