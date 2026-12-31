module

public import MobilityMatters.Survey.Separation.Async.SevenOddPrice

/-!
# Seventh revision, seven robots, two colours: after an entry a follower with a partner of its colour stays calm

`SevenOddPrice.entry_three` and `entry_few` bound the followers that get targets that are too low (`Low`) while a follower `f` waits.  They assume that `f` is calm, that is, never in the state `Raised` (a last signal for a row above it).
This file derives that for every `f` with another follower of its colour.  **The epoch bound is not proved, and `SevenOddLeft.LooseTwo` stays open.**

**Results** (`n = 7`, exactly two colours, after an `Entry` at the time `s`, as long as `f` is at most `1/10` lower than at the entry).

* `no_last`, `calm`: if `f` is not `Alone` (the only follower of its colour), it reads **no last signal at all**, so it is never `Raised`.  `falls`: it never rises.  `calm_foll`: every team has such an `f`.
* `calm_three`, `calm_few`: `entry_three` and `entry_few` without the hypothesis that `f` is calm.
* `first_low`: the first *Look* that gives `f` a target more than `1/10` under the height of the entry is a *Look* under rule W with the leader `2/5` out and lower than at the entry, or at a signal for `f` under a level `L` for which all
  other followers are good.  So it is not excluded here that `f` becomes lower by rule W without being served: that it is at most `1/10` lower until it is served is **not** proved.
* `no_low`, `uncalled`: a new target of `g` that is not `Low` and not by rule W is not below the row of `g` for the height of `f`, **with last signals on the middle column included**, which `Low` leaves out.  So the two followers
  that `entry_few` finds stay at or above these rows, places and targets, as long as they do not *Look* under rule W with a leader lower than at the entry.

**Why.**  Let `R` be the height of the entry.  A last signal that `f` reads, or that is shown while `f` is near `R`, needs a level at least `9/10` above `R`; so nobody is on a row yet, and all other followers of rank `2` are at least `1/2`
under `R`, or all other followers have one colour.  A follower of rank `2` becomes so low by rule W or by a signal.  By `near_called` a signal calls only a follower next to the middle column as long as nobody is on its row, because a
follower obeys only in sound places.  Both put the leader at a place (`Bad`) from which it cannot come back to the middle column before some follower is as low as a row (`Bad.out`, `Inv`), and after that no last signal can be read.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper.  The
statements, the states and the numbers here are ours and are not in the paper.

## Status

`Run` is: `0 < δ`, admitted run, `n = 7`, two colours or more, `palette` of size `2`, an `Entry` at `s`, `l` leads the middle column at `s`, `f ≠ l`.  `Near f` is: at all times from `s` to the end of the stretch `f` is at most `1/10` lower
than at `s`.  `Fix` is the hypothesis on places of `SevenOddHeld`.

| statement | status | hypotheses |
|---|---|---|
| `Course`, `Bad`, `Alone`, `Unserved`, `Inv` (the states of this file; `Rel` is `SevenOddTwo.Rel`: on the same side, not higher, and not further in while less than `2/5` out) | DEFINED | |
| `tau_sin`, `deep`, `wide`, `home` | PROVED | numbers for the angle `π / 14`; for the last three a bound on the multiple `N` of this angle |
| `abs_col`, `seat_ex`, `near_one`, `one_near`, `sig_seven` | PROVED | `Fix`, `n = 7` (not for `one_near`); for `sig_seven` also two colours and a signal point of a follower for the rank `1` or `2` |
| `Bad.same`, `line_at`, `ray_out`, `rel_self`, `rel_move` | PROVED | `Bad` and `Fix` at two times; a home line; `Fix` and a way outwards on a ray, off the middle column; a place off this column; `Rel` and a move on a way outwards that does not go up |
| `flat` | PROVED | a level at most `1/3` above the leader for which all followers are good; `f` at most `1/10` under `R`; no follower above `R` or as low as `R - 3/2`; the leader at most `1/10` above `R` |
| `no_wait` | PROVED | `Fix`, the leader on the middle column |
| `Bad.no_line`, `Bad.no_ray`, `Bad.out`, `Course.move`, `lead_course`, `lead_top` | PROVED | places at one time or one event: `Fix`, `n = 7`, two colours where a signal point is used, and the bounds on heights in the statement; for `Bad.no_line`, `Bad.no_ray`, `Bad.out`: `Bad` at an earlier place and `Rel` from there, for `Bad.out` also `Course`; for `lead_top`: no pattern of all followers while the leader is on the middle column |
| `near_called` | PROVED | `Fix`, `n = 7`; the leader is on a signal point of `i`; all other followers are on the level; the places that `i` sees are sound |
| `wait_look` | PROVED | `Fix`, a complete break, a *Look* of a follower |
| `gate_look` | PROVED | `Fix`, no complete break, the leader beside the middle column, a *Look* of a follower |
| `Unserved.high` | PROVED | `Unserved`, the leader on the middle column, a follower of rank `2` other than `f` |
| `Inv.level`, `Inv.no_pat`, `Inv.rise`, `Inv.stay` | PROVED | `Inv`, two colours, `f` at most `1/10` under `R`; a last signal for a follower, for `no_pat` instead the leader on the middle column; `Fix` for `no_pat` and `rise`; for `rise` also `n = 7` and the leader on the middle column; for `stay` the follower is not `f` and is at most `1/2` under `R` |
| `Inv.called` | PROVED | `Inv`, `Unserved`, `Fix`, `n = 7`, two colours, `f` at most `1/10` under `R`; a *Look* that takes a follower of rank `2` other than `f` from at most `1/2` under `R` to a target further down |
| `Inv.foll` | PROVED | `Inv`, `Fix`, `n = 7`, two colours, `f` at most `1/10` under `R`, a *Look* of a follower |
| `Inv.move`, `Inv.look` | PROVED | `Fix`, `n = 7`, two colours, `Inv`; for `Inv.look` also `f` at most `1/10` under `R` |
| `Inv.read` | PROVED | `Fix`, two colours, `Inv`, `f` at most `1/10` under `R`, leader on the middle column, a last signal for `f` |
| `calm_ex` | PROVED | `Fix`, `n = 7`, two colours |
| `entry_inv` | PROVED | odd `n ≥ 5`, an `Entry`, `l` leads |
| `inv_run` | PROVED | `Run`, `Near f` (also if `f` is `Alone`) |
| `no_last`, `calm`, `falls` | PROVED | `Run`, `Near f`, `f` not `Alone` |
| `calm_three`, `calm_few` | PROVED | the same; for `calm_three` also three different followers with `Low` |
| `calm_foll` | PROVED | admitted run, `n = 7`, two colours, `Entry`, `l` leads |
| `first_low` | PROVED | `Run`, `Near f` up to the *Look*, `f` not `Alone`, the new target more than `1/10` under the height of the entry |
| `no_low` | PROVED | `Run`, `Near f`, `g` is not `l` or `f`, no rule W, not `Low` |
| `uncalled` | PROVED | `Run`, `Near f`, `f` not `Alone`, `g` is not `l` or `f`, `g` has no `Low`, and no *Look* of `g` under rule W with a leader lower than the height of the entry |
| the epoch bound from `calm_few` | OPEN, not stated | |
| `SevenOddLeft.LooseTwo` | OPEN | |

**That `Alone` is a real exception for one *Look* is not proved in Lean; it was checked by a program.**  `f` is next to the middle column, the only follower of its colour; at the entry the row is at `0` and the leader comes in at height `0`.  With the leader
`2/5` out `f` *Looks* and goes to `-1/10` by rule W; the leader arrives at `(0, 0)`; `f` *Looks* and gets the target `0`.  Both *Looks* were computed with a program for the rules.  That the two states follow each other in an admitted run
was seen by hand only.  In the same two states with `f` at column `3` it does not rise; whether an `Alone` follower off the columns `±1` can rise is not known.

## Open

1. `f` at most `1/10` lower until it is served.  Left to exclude or to pay: the first case of `first_low`, rule W with a leader that is lower than at the entry.
2. The epoch bound: from the two followers of `calm_few` to the end of the run (`Closed`, over, or at rest) within a constant times `epochs`, with several old low targets.  `rest_out` needs three followers at rest.
3. `f` `Alone`.  By `calm_foll` another `f` can be chosen; `Alone` matters only if one wants every follower.
4. `n = 5`, and three colours or more.

Import closure: 131 files of `MobilityMatters`, this one included (`SevenOddPrice` has 130).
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

namespace SevenOddCalm

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv foll_iff same_col sig_dec offs_mid)
open SevenSpanMid (rr row_eq rr_one Gd Mv LastSig Pat)
open SevenMixed (Turn Snd)
open SevenOddHeld (Fix Brk lead_see event rad)
open SevenReturns (Stay)
open SevenOddTwo (Rel Hom Back look_out)
open SevenOddFresh (two_or)
open SevenOddPrice (Free Ray Raised Low Call lead_kind foll_low way_mix way_mid way_end gd_le ray_rad)

/-! ## Numbers for seven robots -/

/-- The angle `π / 14` of the first signal. -/
def tau : ℝ := Real.pi / 14

theorem tau_sin : 0 < tau ∧ 7 * tau = Real.pi / 2 ∧ 0.2214 ≤ Real.sin tau ∧ Real.sin tau ≤ 0.225 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d2
  have t1 : 0.22439 ≤ tau := by unfold tau; linarith
  have t2 : tau ≤ 0.225 := by unfold tau; linarith
  refine ⟨by linarith, by unfold tau; ring, ?_, (Real.sin_lt (by linarith)).le.trans t2⟩
  have h := Real.sin_gt_sub_cube (x := tau) (by linarith)
  have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ tau) t2 3
  norm_num at this h t1 ⊢
  linarith

/-- From the third angle on the signal points are much deeper than the first one. -/
theorem deep {N : ℕ} (h : 3 ≤ N) (h' : N * tau < Real.pi / 2) : Real.sin tau + 3 / 10 < Real.sin (N * tau) := by
  obtain ⟨t0, -, s1, s2⟩ := tau_sin
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast h
  have h1 : Real.sin (3 * tau) ≤ Real.sin (N * tau) := Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) h'.le (by nlinarith)
  rw [Real.sin_three_mul] at h1
  have h2 : Real.sin tau ^ 3 ≤ 0.225 ^ 3 := pow_le_pow_left₀ (by linarith) s2 3
  norm_num at h2 s1
  linarith

theorem wide {N : ℕ} (h : N ≤ 2) : Real.cos (2 * tau) ≤ Real.cos (N * tau) := by
  obtain ⟨t0, t7, -⟩ := tau_sin
  have hN : (N : ℝ) ≤ 2 := by exact_mod_cast h
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)

/-- The height of a signal point under the level and a quarter of its distance from the middle column together are more than `1/10`. -/
theorem home {N : ℕ} (h : 1 ≤ N) (h' : N * tau < Real.pi / 2) : 3 / 10 < Real.sin (N * tau) + Real.cos (N * tau) / 4 := by
  obtain ⟨t0, -, s1, -⟩ := tau_sin
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast h
  have h1 : Real.sin tau ≤ Real.sin (N * tau) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h'.le (by nlinarith)
  have h2 : 0 < Real.cos (N * tau) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], h'⟩
  have h3 := Real.sin_sq_add_cos_sq (N * tau)
  norm_num at s1
  by_contra hc
  push Not at hc
  nlinarith

section grid

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l a b f g i j q : Fin n} {p z : ℝ × ℝ} {L Ξ V R ρ β t t' M : ℝ}

/-! ## The columns -/

theorem abs_col (C : Fix col x y e l) (h7 : n = 7) (hj : j ≠ l) : |(x j).1| = 1 ∨ |(x j).1| = 2 ∨ |(x j).1| = 3 := by
  subst h7
  have h1 := SevenSpanOdd.col_at C.hc (C.inn hj)
  have h2 := SevenSpanMid.foll_ne C.ho C.hn C.hc C.hl hj
  have h3 := (e j).isLt
  have hh : half 7 = 3 := by unfold half; norm_num
  rw [hh] at h1
  generalize ((e j : Fin 7) : ℕ) = c at h1 h3
  rw [h1] at h2 ⊢
  interval_cases c <;> first | (exfalso; norm_num [abs_of_nonneg, abs_of_nonpos] at h2; done) | norm_num [abs_of_nonneg, abs_of_nonpos]

theorem seat_ex (C : Fix col x y e l) (h7 : n = 7) {c : ℕ} (hc : c < 7) (h3 : c ≠ 3) : ∃ j, j ≠ l ∧ (x j).1 = (c : ℝ) - 3 := by
  subst h7
  have hh : half 7 = 3 := by unfold half; norm_num
  have h1 := C.hc (e.symm ⟨c, hc⟩)
  rw [Equiv.apply_symm_apply] at h1
  have hne : (c : ℝ) - 3 ≠ 0 := fun h => h3 (by exact_mod_cast (by linarith : (c : ℝ) = 3))
  have h2 : (x (e.symm ⟨c, hc⟩)).1 = (c : ℝ) - 3 := by
    rcases h1 with ⟨hb, -⟩ | ⟨-, h1⟩
    · rw [hh] at hb
      exact absurd ((base_odd C.ho).1 hb) hne
    · rw [hh] at h1; exact h1
  refine ⟨_, fun hj => ?_, h2⟩
  rw [hj] at h2
  have h4 := C.hl.2
  unfold Wide at h4
  rw [ite_eq_left rfl, h2] at h4
  interval_cases c <;> first | exact h3 rfl | (norm_num [abs_of_nonneg, abs_of_nonpos] at h4)

/-- **The follower next to the middle column on the side of `j`.** -/
theorem near_one (C : Fix col x y e l) (h7 : n = 7) (hj : j ≠ l) : ∃ q, q ≠ l ∧ |(x q).1| = 1 ∧ 0 < (x q).1 * (x j).1 ∧ (q = j ∨ 2 ≤ |(x j).1|) := by
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 < s * (x j).1 → ∃ q, q ≠ l ∧ (x q).1 = s := fun s hs _ => by
    rcases hs with rfl | rfl
    · obtain ⟨q, h1, h2⟩ := seat_ex C h7 (c := 4) (by norm_num) (by norm_num)
      exact ⟨q, h1, by rw [h2]; norm_num⟩
    · obtain ⟨q, h1, h2⟩ := seat_ex C h7 (c := 2) (by norm_num) (by norm_num)
      exact ⟨q, h1, by rw [h2]; norm_num⟩
  obtain ⟨s, hs, h0⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (x j).1 := by
    rcases lt_or_gt_of_ne (SevenSpanMid.foll_zero C.ho C.hn C.hc C.hl hj) with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  obtain ⟨q, h1, h2⟩ := key s hs h0
  have hq : |(x q).1| = 1 := by rw [h2]; rcases hs with rfl | rfl <;> simp
  refine ⟨q, h1, hq, by rw [h2]; exact h0, ?_⟩
  rcases abs_col C h7 hj with h | h | h
  · left
    refine same_col C.hc (C.inn h1) (C.inn hj) ?_
    rw [h2]
    rcases hs with rfl | rfl <;> rcases (abs_eq zero_le_one).1 h with h | h <;> rw [h] at h0 ⊢ <;> norm_num at h0
  · exact .inr h.ge
  · exact .inr (by rw [h]; norm_num)

/-- There is only one such follower on a side. -/
theorem one_near (C : Fix col x y e l) (hq : q ≠ l) (hg : g ≠ l) (h1 : |(x q).1| = 1) (h2 : |(x g).1| = 1) {c : ℝ} (h3 : 0 < c * (x q).1) (h4 : 0 < c * (x g).1) : q = g := by
  refine same_col C.hc (C.inn hq) (C.inn hg) ?_
  rcases (abs_eq zero_le_one).1 h1 with h | h <;> rcases (abs_eq zero_le_one).1 h2 with h' | h' <;> rw [h] at h3 ⊢ <;> rw [h'] at h4 ⊢ <;> linarith

/-- **A signal point for seven robots and two colours.** -/
theorem sig_seven (C : Fix col x y e l) (h7 : n = 7) (hκ : (palette col).card = 2) (hj : j ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (hp : p = sig n (palette col).card 0 L (x j).1 k) : ∃ N : ℕ, 1 ≤ N ∧ N * tau < Real.pi / 2 ∧ (N : ℝ) = (|(x j).1| - 1) * 2 + k ∧
      |p.1| = Real.cos (N * tau) / 3 ∧ p.2 = L - Real.sin (N * tau) / 3 ∧ 0 < p.1 * (x j).1 := by
  obtain ⟨t0, -⟩ := tau_sin
  obtain ⟨N, s, N1, hs, hN, hlt, hsig⟩ := SevenOddTwo.sig_form (κ := (palette col).card) C.ho (C.onc hj) (C.fol hj) k1 (by rw [hκ]; exact k2)
  have eU : Real.pi / (n * (palette col).card) = tau := by rw [hκ, show (n : ℝ) = 7 by rw [h7]; norm_num]; unfold tau; norm_num
  rw [eU] at hN hlt hsig
  refine ⟨N, N1, hlt, ?_, ?_, by rw [hp, hsig], by rw [hp]; exact SevenSpanMid.sig_side C.ho (C.onc hj) (C.fol hj) k1 (by rw [hκ]; exact k2) L⟩
  · unfold ang at hN
    rw [eU, hκ, sub_zero] at hN
    push_cast at hN
    exact (mul_right_cancel₀ t0.ne' hN).symm
  · have : 0 < Real.cos (N * tau) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) t0.le], hlt⟩
    rw [hp, hsig, abs_mul, abs_of_pos (by linarith : 0 < Real.cos (N * tau) / 3)]
    rcases hs with rfl | rfl <;> simp

/-! ## The way of the leader while no follower has come to its row -/

/-- **The course of the leader**: free; or on the height `R` (from the entry); or on a home line above a level `V` within `1/10` of `R`; or outwards on a ray; or home on a ray to the signal point of a follower next to the
middle column, and then it has not been at this point. -/
def Course (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (z : ℝ × ℝ) (R : ℝ) : Prop :=
  Free x l z ∨ ((x l).2 = R ∧ z.2 = R) ∨ (∃ V, R - 1 / 10 ≤ V ∧ SevenOddPrice.Line x l z V) ∨ (∃ Ξ q t t', Ray col x l z Ξ q t t' ∧ t ≤ t') ∨
    ∃ Ξ q t t', R - 1 / 10 ≤ Ξ ∧ |(x q).1| = 1 ∧ Ray col x l z Ξ q t t' ∧ t' ≤ t ∧ t < 1

/-- **A place from which the leader cannot come back** to a home line or to a home ray of a level within `1/10` of `R`: it is at least `2/5` out and under `R`; or it is a signal point that is too deep. -/
structure Bad (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (R : ℝ) (p : ℝ × ℝ) : Prop where
  lt : p.2 < R
  far : 2 / 5 ≤ |p.1| ∨ (p.2 - |p.1| / 4 < R - 1 / 10 ∧ ∃ q, q ≠ l ∧ |(x q).1| = 1 ∧ 0 < p.1 * (x q).1 ∧
    ((rr col q = 1 ∧ p.2 + Real.sin tau / 3 < R - 1 / 10) ∨ (rr col q = 2 ∧ Real.cos (2 * tau) / 3 ≤ |p.1|)))

theorem Bad.same (h : Bad col x l R p) (C : Fix col x y e l) (C' : Fix col x' y' e l) : Bad col x' l R p :=
  ⟨h.lt, h.far.imp id fun ⟨h1, q, hq, h2⟩ => ⟨h1, q, hq, by rwa [C.same C' hq]⟩⟩

theorem line_at (h : SevenOddPrice.Line x l z V) : (x l).2 = V + |(x l).1| / 4 ∧ |(x l).1| ≤ 2 / 5 ∧ z.2 ≤ V + 1 / 10 := by
  obtain ⟨d, σ, τ, hd, s0, s1, t0, t1, hx, hz⟩ := h
  have := abs_nonneg d
  refine ⟨by rw [hx]; simp only; rw [abs_mul, abs_of_nonneg s0], ?_, by rw [hz]; simp only; nlinarith⟩
  rw [hx]; simp only; rw [abs_mul, abs_of_nonneg s0]; nlinarith

theorem Bad.no_line (h : Bad col x l R p) (hR : Rel p (x l)) (hV : R - 1 / 10 ≤ V) (hL : SevenOddPrice.Line x l z V) : False := by
  obtain ⟨h1, h2, -⟩ := line_at hL
  obtain ⟨-, r2, r3⟩ := hR
  have := h.lt
  rcases h2.lt_or_eq with h3 | h3
  · have r3 := r3 h3
    rcases h.far with h4 | ⟨h4, -⟩ <;> linarith
  · rw [h3] at h1; linarith

theorem Bad.no_ray (h : Bad col x l R p) (hR : Rel p (x l)) (C : Fix col x y e l) (h7 : n = 7) (hκ : (palette col).card = 2) (hΞ : R - 1 / 10 ≤ Ξ)
    (hq : |(x q).1| = 1) (hr : Ray col x l z Ξ q t t') (ht : t < 1) : False := by
  obtain ⟨r1, r2, r3⟩ := hR
  have c := C.ray hr.ql hr.t0 hr.t1 hr.at_x
  have r3 := r3 (by linarith [c.2.2.2])
  rcases h.far with h4 | ⟨-, g, hg, g1, g2, h5⟩
  · linarith [c.2.2.2]
  have rk1 : 1 ≤ rr col q := rk_pos (mem_palette col q)
  have rk2 : rr col q ≤ 2 := by rw [← hκ]; exact rk_le _ _
  obtain ⟨N, -, -, hN, a1, a2, a3⟩ := sig_seven (p := signalFor col x 0 Ξ q) C h7 hκ hr.ql rk1 rk2 rfl
  have hN : (N : ℝ) = rr col q := by rw [hN, hq]; ring
  have t0 := hr.t0
  have e1 : (x l).1 = t * (signalFor col x 0 Ξ q).1 := by rw [hr.at_x]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ + t * ((signalFor col x 0 Ξ q).2 - Ξ) := by rw [hr.at_x]; rfl
  have tp : 0 < t := by
    rcases t0.eq_or_lt with h | h
    · rw [e1, ← h] at r1; norm_num at r1
    · exact h
  have s1 : 0 < p.1 * (x q).1 := by
    have h6 : 0 < p.1 * (signalFor col x 0 Ξ q).1 := by
      rw [e1] at r1
      have : 0 < t * (p.1 * (signalFor col x 0 Ξ q).1) := by linarith
      exact (mul_pos_iff_of_pos_left tp).1 this
    have h7 : 0 < (p.1 * (signalFor col x 0 Ξ q).1) * ((signalFor col x 0 Ξ q).1 * (x q).1) := mul_pos h6 a3
    have h8 : 0 < ((signalFor col x 0 Ξ q).1) ^ 2 := by
      have : (signalFor col x 0 Ξ q).1 ≠ 0 := fun h => by rw [h] at h6; simp at h6
      positivity
    have h9 : 0 < (signalFor col x 0 Ξ q).1 ^ 2 * (p.1 * (x q).1) := by linarith
    exact (mul_pos_iff_of_pos_left h8).1 h9
  obtain rfl := one_near C hr.ql hg hq g1 s1 g2
  obtain ⟨-, -, sn, -⟩ := tau_sin
  rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · rw [h5, Nat.cast_one] at hN
    rw [hN, one_mul] at a2
    rw [a2] at e2
    norm_num at sn
    nlinarith
  · rw [h5, Nat.cast_ofNat] at hN
    rw [hN] at a1
    rw [e1, abs_mul, abs_of_pos tp, a1] at r3
    have := abs_nonneg p.1
    have hc : 0 < Real.cos (2 * tau) := Real.cos_pos_of_mem_Ioo ⟨by linarith [tau_sin.1, Real.pi_pos], by linarith [tau_sin.1, tau_sin.2.1]⟩
    nlinarith

/-- A way outwards on a ray, off the middle column. -/
theorem ray_out (C : Fix col x y e l) (h : Ray col x l z Ξ q t t') (hle : t ≤ t') (h0 : (x l).1 ≠ 0) : Out (x l) z (fun _ : Fin n => False) x ∧ z.2 ≤ (x l).2 := by
  obtain ⟨-, c2, -, c4, -⟩ := C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) h.ql (rk_pos (mem_palette col q)) (rk_le _ _) rfl
  have t0 := h.t0
  have e1 : (x l).1 = t * (signalFor col x 0 Ξ q).1 := by rw [h.at_x]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ + t * ((signalFor col x 0 Ξ q).2 - Ξ) := by rw [h.at_x]; rfl
  have z1 : z.1 = t' * (signalFor col x 0 Ξ q).1 := by rw [h.at_z]; unfold onWay; simp only; ring
  have z2 : z.2 = Ξ + t' * ((signalFor col x 0 Ξ q).2 - Ξ) := by rw [h.at_z]; rfl
  have tp : 0 < t := by
    rcases t0.eq_or_lt with h | h
    · rw [e1, ← h, zero_mul] at h0; exact absurd rfl h0
    · exact h
  have hd : z.2 ≤ (x l).2 := by rw [e2, z2]; nlinarith
  have ha : |(x l).1| ≤ |z.1| := by
    rw [e1, z1, abs_mul, abs_mul, abs_of_pos tp, abs_of_pos (tp.trans_le hle)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  refine ⟨⟨?_, fun _ => ⟨ha, hd, fun _ _ h => h.elim⟩, fun h => h.trans ha⟩, hd⟩
  have := sq_pos_of_ne_zero c4
  have h3 := mul_pos tp (tp.trans_le hle)
  rw [e1, z1]; nlinarith

/-- **After a bad place the leader is only on ways outwards.** -/
theorem Bad.out (h : Bad col x l R p) (hR : Rel p (x l)) (C : Fix col x y e l) (h7 : n = 7) (hκ : (palette col).card = 2) (hw : Course col x l z R) :
    Out (x l) z (fun _ : Fin n => False) x ∧ z.2 ≤ (x l).2 := by
  have h0 : (x l).1 ≠ 0 := fun h' => by have := hR.1; rw [h', mul_zero] at this; exact lt_irrefl _ this
  rcases hw with hw | ⟨hw, -⟩ | ⟨V, hV, hw⟩ | ⟨Ξ, q, t, t', hw, hle⟩ | ⟨Ξ, q, t, t', h1, h2, hw, -, h3⟩
  · exact hw.out h0
  · linarith [hR.2.1, h.lt]
  · exact (h.no_line hR hV hw).elim
  · exact ray_out C hw hle h0
  · exact (h.no_ray hR C h7 hκ h1 h2 hw h3).elim

theorem rel_self (h : p.1 ≠ 0) : Rel p p := ⟨by have := sq_pos_of_ne_zero h; nlinarith, le_rfl, fun _ => le_rfl⟩

theorem rel_move (h : Rel p (x l)) (hO : Out (x l) z (fun _ : Fin n => False) x) (hd : z.2 ≤ (x l).2) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hm : x' l = partWay (x l) z β) :
    Rel p (x' l) := by
  obtain ⟨g1, g2, g3⟩ := h
  have e2 : (x' l).2 = (x l).2 + β * (z.2 - (x l).2) := by rw [hm]; rfl
  have w1 := hO.way b0 b1
  have q1 := (hO.move b0 b1).side
  have q2 := hO.side
  rw [← hm] at w1 q1
  refine ⟨?_, by nlinarith, fun h => (g3 (w1.1 h).1).trans (w1.1 h).2.1⟩
  rcases mul_pos_iff.1 q2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact mul_pos ((pos_iff_pos_of_mul_pos g1).2 a1) ((pos_iff_pos_of_mul_pos q1).2 a2)
  · exact mul_pos_of_neg_of_neg ((neg_iff_neg_of_mul_pos g1).2 a1) ((neg_iff_neg_of_mul_pos q1).2 a2)

theorem Course.move (h : Course col x l z R) (C : Fix col x y e l) (C' : Fix col x' y' e l) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hm : x' l = partWay (x l) z β) :
    Course col x' l z R := by
  rcases h with h | ⟨h, h'⟩ | ⟨V, hV, d, σ, τ, hd, s0, s1, t0, t1, hx, hz⟩ | ⟨Ξ, q, t, t', h, hle⟩ | ⟨Ξ, q, t, t', h1, h2, h, h3, h4⟩
  · exact .inl (h.move b0 b1 hm)
  · exact .inr (.inl ⟨by rw [hm]; unfold partWay; simp only; rw [h, h']; ring, h'⟩)
  · refine .inr (.inr (.inl ⟨V, hV, d, σ + β * (τ - σ), τ, hd, by nlinarith, by nlinarith, t0, t1, ?_, hz⟩))
    rw [hm, hx, hz]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · exact .inr (.inr (.inr (.inl ⟨Ξ, q, _, t', h.move C C' b0 b1 hm, by nlinarith⟩)))
  · exact .inr (.inr (.inr (.inr ⟨Ξ, q, _, t', h1, by rw [C.same C' h.ql]; exact h2, h.move C C' b0 b1 hm, by nlinarith, by nlinarith⟩)))

/-- **A level near the leader, for which all followers are good**: they are all on it, if none is as low as a row. -/
theorem flat (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2) (top : ∀ j, j ≠ l → (x j).2 ≤ R) (up : ∀ j, j ≠ l → R - 3 / 2 < (x j).2) (hl : (x l).2 ≤ R + 1 / 10)
    (hg : ∀ j, j ≠ l → Gd col x Ξ j) (hd : Ξ - 1 / 3 ≤ (x l).2) : R - 1 / 10 ≤ Ξ ∧ Ξ ≤ R ∧ ∀ j, j ≠ l → (x j).2 = Ξ := by
  have r := rr_one col f
  have h1 : (x f).2 = Ξ := (hg f hf).resolve_right fun h => by rw [row_eq] at h; linarith
  have h2 := top f hf
  refine ⟨by linarith, by linarith, fun j hj => (hg j hj).resolve_right fun h => ?_⟩
  rw [row_eq] at h; linarith [rr_one col j, up j hj]

/-- **Every *Look* of the leader starts such a course.** -/
theorem lead_course (C : Fix col x y e l) (h7 : n = 7) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2) (top : ∀ j, j ≠ l → (x j).2 ≤ R)
    (up : ∀ j, j ≠ l → R - 3 / 2 < (x j).2) (hl : (x l).2 ≤ R + 1 / 10) (hT : Turn col x l ρ z) : Course col x l z R := by
  rcases lead_kind C hT with h | ⟨Ξ, hg, h | ⟨q, t, t', h, hm⟩⟩
  · exact .inl h
  · exact .inr (.inr (.inl ⟨Ξ, (flat hf h0 top up hl hg (by linarith [h.high.1])).1, h⟩))
  have c := C.ray h.ql h.t0 h.t1 h.at_x
  obtain ⟨f1, f2, f3⟩ := flat hf h0 top up hl hg c.2.1
  rcases hm with hm | ⟨hm, hrow⟩
  · exact .inr (.inr (.inr (.inl ⟨Ξ, q, t, t', h, hm⟩)))
  have no : ∀ j, j ≠ l → (x j).2 ≠ rowOf col Ξ j := fun j hj h => by rw [f3 j hj, row_eq] at h; linarith [rr_one col j]
  obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) h.ql (rk_pos (mem_palette col q)) (rk_le _ _) rfl
  have e1 : (x l).1 = t * (signalFor col x 0 Ξ q).1 := by rw [h.at_x]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ + t * ((signalFor col x 0 Ξ q).2 - Ξ) := by rw [h.at_x]; rfl
  by_cases x0 : (x l).1 = 0
  · have t0 : t = 0 := by rw [x0] at e1; exact (mul_eq_zero.1 e1.symm).resolve_right c4
    exact .inr (.inr (.inr (.inl ⟨Ξ, q, t, t', h, by rw [t0]; exact h.s0⟩)))
  by_cases hS : ∃ Ξ₀, Srv col x l Ξ₀
  · obtain ⟨Ξ₀, hS⟩ := hS
    obtain ⟨a, b, -, hal, -, hbl, -, hab⟩ : ∃ a b : Fin n, True ∧ a ≠ l ∧ True ∧ b ≠ l ∧ True ∧ a ≠ b := by
      obtain ⟨a, b, h1, h2, h3⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
      exact ⟨a, b, trivial, h1, trivial, h2, trivial, fun h => h3 (by rw [h])⟩
    obtain rfl := (C.srv_lev hal hbl hab (.inl (f3 a hal)) (.inl (f3 b hbl)) hS c.2.2.1 fun h => (h.elim (no a hal) (no b hbl)).elim).1
    obtain ⟨g, hg', ⟨u, u0, u1, hu⟩, hn, -⟩ := hS
    have g1 : |(x g).1| = 1 := by
      obtain ⟨o, o1, o2, -, o3⟩ := near_one C h7 hg'
      rcases o3 with rfl | o3
      · exact o2
      · exact absurd (hn o o1 (by linarith)) (no o o1)
    have u2 : u < 1 := u1.lt_of_ne fun h1 => no g hg' (hrow g hg' (by rw [hu, h1, way_end]))
    have t0 : 0 < t := h.t0.lt_of_ne fun h1 => x0 (by rw [e1, ← h1, zero_mul])
    have r0 : 0 ≤ t' / t := div_nonneg h.s0 t0.le
    have r1 : t' / t ≤ 1 := (div_le_one t0).2 hm
    have hr : t' / t * t = t' := div_mul_cancel₀ _ t0.ne'
    have u3 : u * (t' / t) ≤ u := mul_le_of_le_one_right u0 r1
    refine .inr (.inr (.inr (.inr ⟨Ξ₀, g, u, u * (t' / t), f1, g1, ⟨hg', u0, u1, mul_nonneg u0 r0, u3.trans u1, hu, ?_⟩, u3, u2⟩)))
    have a1 : (x l).1 = u * (signalFor col x 0 Ξ₀ g).1 := by rw [hu]; unfold onWay; simp only; ring
    have a2 : (x l).2 = Ξ₀ + u * ((signalFor col x 0 Ξ₀ g).2 - Ξ₀) := by rw [hu]; rfl
    rw [h.at_z]; unfold onWay
    refine Prod.ext ?_ ?_ <;> simp only
    · linear_combination (t' / t) * (a1 - e1) - (signalFor col x 0 Ξ₀ q).1 * hr
    · linear_combination (t' / t) * (a2 - e2) - ((signalFor col x 0 Ξ₀ q).2 - Ξ₀) * hr
  by_cases hH : ∃ V, Hom x l V
  · exfalso
    obtain ⟨V, h1, -, h3⟩ := hH
    have h4 := h1 f hf
    rw [f3 f hf] at h4
    have := abs_pos.2 x0
    linarith [c.2.2.1]
  · exact .inl (.inr (look_out C x0 (fun V hV => hH ⟨V, hV⟩) (fun Ξ h => hS ⟨Ξ, h⟩) hT))

theorem no_wait (C : Fix col x y e l) (h0 : (x l).1 = 0) : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := fun ⟨h, hW⟩ => by
  have := (((SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW).1 0 l C.hl).1
  rw [offs_mid, h0, abs_zero] at this; norm_num at this

/-- **The leader does not go more than `1/10` above `R`.** -/
theorem lead_top (C : Fix col x y e l) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2) (top : ∀ j, j ≠ l → (x j).2 ≤ R) (hl : (x l).2 ≤ R + 1 / 10)
    (hP : (x l).1 = 0 → ∀ M, ¬ Pat col x (fun j => j ≠ l) M) (hT : Turn col x l ρ z) : z.2 ≤ R + 1 / 10 := by
  have r := rr_one col f
  have tf := top f hf
  by_cases x0 : (x l).1 = 0
  · rcases lead_see C.ho C.hn C.hc C.hl (no_wait C x0) hT with ⟨h, -⟩ | h | ⟨-, h⟩
    · exact absurd x0 h
    · exact h.le.trans hl
    rcases h with h | ⟨-, ⟨M, h, -⟩ | ⟨Ξ, hg, β, b0, b1, ⟨-, hx, q, hq, h⟩ | ⟨h, -⟩ | ⟨-, h⟩⟩⟩
    · rw [h]; exact hl
    · exact absurd h (hP x0 M)
    · have := (C.ray hq b0 b1 h).2.2.1
      linarith
    · exact absurd x0 h
    · have e2 : z.2 = (x l).2 + β * (Ξ - (x l).2) := by rw [h]; rfl
      rcases hg f hf with h1 | h1
      · rw [e2]; nlinarith
      · exfalso
        rw [row_eq] at h1
        have rows : ∀ j, j ≠ l → (x j).2 = Ξ - 1 / 2 - rr col j := fun j hj => by
          rcases hg j hj with h | h
          · linarith [top j hj]
          · rw [h, row_eq]; ring
        exact hP x0 (Ξ - 1 / 2) ⟨fun j hj => by rw [rows j hj]; constructor <;> linarith, fun j g hj _ h => absurd (rows j hj) h⟩
  · rcases lead_kind C hT with h | ⟨Ξ, hg, h | ⟨q, t, t', h, -⟩⟩
    · exact (h.out x0).2.trans hl
    · have h1 := (line_at h).2.2
      have h2 := h.high.1
      rcases hg f hf with h3 | h3
      · linarith
      · rw [row_eq] at h3; linarith
    · have h1 := (C.ray h.ql h.s0 h.s1 h.at_z).2.2.1
      have h2 := (C.ray h.ql h.t0 h.t1 h.at_x).2.1
      rcases hg f hf with h3 | h3
      · linarith
      · rw [row_eq] at h3; linarith

/-! ## The state before a follower comes to its row -/

/-- **No follower is as low as a row.**  The leader is on a course, and for every follower of rank `2` but `f` that is or will be more than `1/2` under `R` the leader has been at a place from which it does not come back. -/
structure Unserved (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f : Fin n) (R : ℝ) : Prop where
  up : ∀ j, j ≠ l → R - 3 / 2 < (x j).2
  way : Course col x l (y l) R
  key : ∀ j, j ≠ l → j ≠ f → rr col j = 2 → (R - 1 / 2 ≤ (x j).2 ∧ R - 1 / 2 ≤ (y j).2) ∨ ∃ p, Bad col x l R p ∧ Rel p (x l)

/-- **The invariant**: nobody is above `R` (the leader at most by `1/10`); some follower is as low as a row, or `Unserved`. -/
structure Inv (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f : Fin n) (R : ℝ) : Prop where
  top : ∀ j, j ≠ l → (x j).2 ≤ R ∧ (y j).2 ≤ R
  lead : (x l).2 ≤ R + 1 / 10 ∧ (y l).2 ≤ R + 1 / 10
  st : (∃ g, g ≠ l ∧ (x g).2 ≤ R - 3 / 2 ∧ (y g).2 ≤ R - 3 / 2) ∨ Unserved col x y l f R

/-- **While the leader is on the middle column no follower of rank `2` but `f` is low.** -/
theorem Unserved.high (U : Unserved col x y l f R) (x0 : (x l).1 = 0) (hb : b ≠ l) (hbf : b ≠ f) (rb : rr col b = 2) : R - 1 / 2 ≤ (x b).2 := by
  rcases U.key b hb hbf rb with h | ⟨p, -, h⟩
  · exact h.1
  · have := h.1; rw [x0, mul_zero] at this; exact absurd this (lt_irrefl _)

/-- A pattern that `f` is in, or that `f` reads for itself: its level is at least `R + 9/10`, so nobody is as low as a row. -/
theorem Inv.level (I : Inv col x y l f R) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2) (hi : i ≠ l) (S : LastSig col x l i z M k) :
    R + 9 / 10 ≤ M ∧ Unserved col x y l f R := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast S.k1
  have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ S.k2
  have hM : R + 9 / 10 ≤ M := by
    by_cases hif : f = i
    · subst hif; linarith [S.own.2]
    · linarith [(S.pat.1 f ⟨hf, hif⟩).2, rr_one col f]
  refine ⟨hM, I.st.resolve_left ?_⟩
  rintro ⟨g, hg, h1, -⟩
  by_cases hgi : g = i
  · subst hgi; linarith [S.own.1]
  · have : (rr col g : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ rk_le (palette col) (col g)
    linarith [(S.pat.1 g ⟨hg, hgi⟩).1]

/-- **There is no pattern of all followers.** -/
theorem Inv.no_pat (I : Inv col x y l f R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (x0 : (x l).1 = 0) (M : ℝ) : ¬ Pat col x (fun j => j ≠ l) M := by
  intro P
  have rk : ∀ j, (rr col j : ℝ) ≤ 2 := fun j => by exact_mod_cast hκ ▸ rk_le (palette col) (col j)
  have hM : R + 9 / 10 ≤ M := by linarith [(P.1 f hf).2, rr_one col f]
  have U := I.st.resolve_left fun ⟨g, hg, h1, _⟩ => by linarith [(P.1 g hg).1, rk g]
  obtain ⟨a, b, ha, hb, ra, rb⟩ : ∃ a b, a ≠ l ∧ b ≠ l ∧ rr col a = 1 ∧ rr col b = 2 := by
    obtain ⟨p, q, hp, hq, hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
    rcases two_or hκ p with h | h <;> rcases two_or hκ q with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · exact ⟨p, q, hp, hq, h, h'⟩
    · exact ⟨q, p, hq, hp, h', h⟩
    · exact absurd (h.trans h'.symm) hne
  have a1 := (P.1 a ha).1
  have b1 := (P.1 b hb).2
  rw [ra] at a1; rw [rb] at b1
  push_cast at a1 b1
  have a2 := (I.top a ha).1
  linarith [U.high x0 hb (fun h => by rw [h] at b1; linarith) rb]

/-- **A last signal raises nobody above `R`.** -/
theorem Inv.rise (I : Inv col x y l f R) (C : Fix col x y e l) (h7 : n = 7) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (x0 : (x l).1 = 0) (hi : i ≠ l) (S : LastSig col x l i z M k) : z.2 ≤ R := by
  obtain ⟨hM, U⟩ := I.level hκ hf h0 hi S
  refine S.new.2.trans ?_
  by_contra hc
  push Not at hc
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast S.k1
  have ti := (I.top i hi).1
  have hne : (x i).2 ≠ M - k := by linarith
  have o1 := S.own.1
  -- every follower that is not as far out as `i` is on its row, of rank `2`, and is low
  have ex : ∀ b, b ≠ l → b ≠ i → |(x b).1| ≠ |(x i).1| → rr col b = 2 ∧ (x b).2 < R - 1 / 2 := fun b b1 b2 b3 => by
    have b4 : (x b).2 = M - rr col b := by_contra fun h => b3 (S.pair hne b b1 b2 h)
    have b5 := (I.top b b1).1
    have : (k : ℝ) < rr col b := by linarith
    rcases two_or hκ b with h | h
    · rw [h] at this; push_cast at this; linarith
    · have hk : k < 2 := by rw [h] at this; exact_mod_cast this
      have hk : k = 1 := by have := S.k1; omega
      rw [h] at b4; rw [hk] at o1
      push_cast at b4 o1
      exact ⟨h, by linarith⟩
  obtain ⟨b, h1, h2, h3⟩ : ∃ b, b ≠ l ∧ b ≠ i ∧ |(x b).1| ≠ |(x i).1| := by
    by_cases h : |(x i).1| = 1
    · obtain ⟨b, h1, h2⟩ := seat_ex C h7 (c := 5) (by norm_num) (by norm_num)
      have h3 : |(x b).1| ≠ |(x i).1| := by rw [h2, h]; norm_num
      exact ⟨b, h1, fun h' => h3 (by rw [h']), h3⟩
    · obtain ⟨b, h1, h2⟩ := seat_ex C h7 (c := 4) (by norm_num) (by norm_num)
      have h3 : |(x b).1| = 1 := by rw [h2]; norm_num
      exact ⟨b, h1, fun h' => h (by rw [← h']; exact h3), fun h' => h (h' ▸ h3)⟩
  obtain ⟨c1, c2⟩ := ex b h1 h2 h3
  linarith [U.high x0 h1 (fun h => by rw [h] at c2; linarith) c1]

/-- **A last signal does not call a follower.** -/
theorem Inv.stay (I : Inv col x y l f R) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2) (hi : i ≠ l) (hif : i ≠ f)
    (S : LastSig col x l i z M k) (h : R - 1 / 2 ≤ (x i).2) : R - 1 / 2 ≤ z.2 := by
  obtain ⟨hM, -⟩ := I.level hκ hf h0 hi S
  obtain ⟨n1, -⟩ := S.new
  have o2 := S.own.2
  obtain ⟨p1, p2⟩ := S.pat.1 f ⟨hf, hif.symm⟩
  have tf := (I.top f hf).1
  have hk : k = 1 ∨ k = 2 := by have := S.k1; have := hκ ▸ S.k2; omega
  rcases hk with rfl | rfl <;> rcases two_or hκ f with h' | h' <;> rw [h'] at p1 p2 <;> push_cast at * <;> linarith

/-- `f` is the only follower of its colour. -/
def Alone (col : Fin n → Fin m) (l f : Fin n) : Prop := ∀ j, j ≠ l → j ≠ f → col j ≠ col f

/-- **Only a follower `Alone` reads a last signal.** -/
theorem Inv.read (I : Inv col x y l f R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (x0 : (x l).1 = 0) (S : LastSig col x l f z M k) : Alone col l f := by
  obtain ⟨hM, U⟩ := I.level hκ hf h0 hf S
  obtain ⟨o1, o2⟩ := S.own
  have tf := (I.top f hf).1
  -- if all other followers have one rank, `f` has the other one
  have one : ∀ c, (∀ j, j ≠ l → j ≠ f → rr col j = c) → Alone col l f := fun c hc j hj hjf he => by
    obtain ⟨p, q, hp, hq, hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
    have hr : rr col f = c := by rw [← hc j hj hjf]; unfold rr; rw [he]
    have all : ∀ j, j ≠ l → rr col j = c := fun j hj => by
      by_cases h : j = f
      · rw [h]; exact hr
      · exact hc j hj h
    exact hne ((all p hp).trans (all q hq).symm)
  have hk : k = 1 ∨ k = 2 := by have := S.k1; have := hκ ▸ S.k2; omega
  rcases hk with rfl | rfl
  · push_cast at o1 o2
    refine one 1 fun b b1 b2 => (two_or hκ b).resolve_right fun b3 => ?_
    have h1 := (S.pat.1 b ⟨b1, b2⟩).2
    rw [b3] at h1; push_cast at h1
    linarith [U.high x0 b1 b2 b3]
  · push_cast at o1 o2
    refine one 2 fun j j1 j2 => (two_or hκ j).resolve_left fun h => ?_
    have h1 := (S.pat.1 j ⟨j1, j2⟩).1
    rw [h] at h1; push_cast at h1
    linarith [(I.top j j1).1]

/-! ## The events -/

/-- **One *Look* of a follower under rule W**: the leader is `2/5` out, no follower is more than `1/10` below it, and the new target is not either. -/
theorem wait_look (C : Fix col x y e l) (hw : ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hL : Look col x i z) :
    |(x l).1| = 2 / 5 ∧ (∀ j, j ≠ l → (x l).2 - 1 / 10 ≤ (x j).2) ∧ (x l).2 - 1 / 10 ≤ z.2 := by
  obtain ⟨h, hw⟩ := hw
  have hw' := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hw
  obtain ⟨w1, w2⟩ := hw'.1 0 l C.hl
  rw [offs_mid] at w1
  have w3 : ∀ j, j ≠ l → (x l).2 - 1 / 10 ≤ (x j).2 := fun j hj => by linarith [hw'.2 j (C.inn hj)]
  refine ⟨w1, w3, ?_⟩
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x i).1, 0) → (x l).2 - 1 / 10 ≤ (partWay (x i) (t.1, t.2 + (x i).2) β).2 := fun h => by
    rw [h, show partWay (x i) (((x i).1, (0 : ℝ)).1, ((x i).1, (0 : ℝ)).2 + (x i).2) β = x i from SevenSpan.way_self (x i) β]
    exact w3 i hi
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨-, h', hW', ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨hno, -⟩⟩
  · exact stay ht
  · exact absurd (C.inn hi) hu
  · have h2 := (((SevenSpan.wait_iff hA).1 hW').1 0 l C.hl).2
    have e2 : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * (h' - 1 / 10) := by unfold partWay; rw [ht]; simp only; ring
    have h4 := w3 i hi
    rw [e2, ← h2]
    nlinarith
  · exact absurd (C.inn hi) hu
  · exact absurd ⟨h - (x i).2, (SevenSpan.wait_iff hA).2 ⟨fun b j hj => ⟨(hw'.1 b j hj).1, by linarith [(hw'.1 b j hj).2]⟩,
      fun j hj => by linarith [hw'.2 j hj]⟩⟩ hno

/-- **Only a follower next to the middle column is called while all other followers are on the level.**  A follower obeys a signal only if the places that it sees are sound; then all followers that are nearer to the middle column
than the one on whose ray the leader is are on their rows. -/
theorem near_called (C : Fix col x y e l) (h7 : n = 7) (hi : i ≠ l) (x0 : (x l).1 ≠ 0) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k) (hh : ∀ j, j ≠ l → j ≠ i → (x j).2 = Ξ) {S : GridView m}
    (hS : SevenRowGroups.Shows col x i (x i).2 S) (hd : Sound n (palette col) S) : |(x i).1| = 1 := by
  by_contra h1
  have hb0 : Base n 0 := C.hl.1
  obtain ⟨hN, Ξ', hd⟩ := hd
  obtain ⟨c, hc, -⟩ := hS.all l
  have near : Near (x l).1 0 := (hN 0 hb0 _ hc C.hl.2).1
  obtain ⟨f1, f2, -, -, -⟩ := SevenSpanOdd.sig_facts C.ho (C.onc hi) (C.fol hi) k1 k2 Ξ
  rw [← hs] at f1 f2
  have hin : ∀ {j}, j ≠ l → j ≠ i → (((x j).1, (x j).2 - (x i).2), col j) ∈ S := fun {j} hj hji => by
    obtain ⟨c', h, h'⟩ := hS.all j
    rw [← h' (C.inn hj) hji]; exact h
  obtain ⟨a, a1, a2⟩ := seat_ex C h7 (c := 4) (by norm_num) (by norm_num)
  obtain ⟨b, b1, b2⟩ := seat_ex C h7 (c := 2) (by norm_num) (by norm_num)
  norm_num at a2 b2
  have ai : a ≠ i := fun h => h1 (by rw [← h, a2]; norm_num)
  have bi : b ≠ i := fun h => h1 (by rw [← h, b2]; norm_num)
  -- the ray of the leader
  have key : Reach n (palette col) S 0 Ξ' ((x l).1, (x l).2 - (x i).2) → (∀ j, j ≠ l → j ≠ i → Right (palette col) Ξ' (((x j).1, (x j).2 - (x i).2), col j) → False) ∧
      (Ξ' + (x i).2 = Ξ → False) := by
    intro hR
    rcases hR with h | ⟨q₀, hq₀, hf₀, -, ⟨t, t0, t1, e1, e2⟩, hcl⟩
    · exact absurd (congrArg Prod.fst h) x0
    obtain ⟨q, hq, hq'⟩ := hS.back q₀ hq₀
    have ql : q ≠ l := by
      rintro rfl
      exact hf₀ 0 hb0 (by rw [hq]; exact near)
    have e1 : (x l).1 - 0 = t * ((sig n (palette col).card 0 Ξ' q₀.1.1 (rk (palette col) q₀.2)).1 - 0) := e1
    have e2 : (x l).2 - (x i).2 - Ξ' = t * ((sig n (palette col).card 0 Ξ' q₀.1.1 (rk (palette col) q₀.2)).2 - Ξ') := e2
    have hq1 : q₀.1.1 = (x q).1 := by rw [hq]
    rw [hq1] at e1 e2
    -- a follower on its row is too low for the leader
    have R1 : ∀ j, j ≠ l → j ≠ i → Right (palette col) Ξ' (((x j).1, (x j).2 - (x i).2), col j) → Ξ + 3 / 2 ≤ Ξ' + (x i).2 := fun j j1 j2 h => by
      have h : (x j).2 - (x i).2 = Ξ' - ((rr col j : ℝ) + 1 / 2) := h
      rw [hh j j1 j2] at h
      linarith [rr_one col j]
    have rad : (x l).2 - (x i).2 - Ξ' ≥ -(1 / 3) := by
      by_cases hr : 1 ≤ rk (palette col) q₀.2
      · obtain ⟨-, g2, g3, -, -⟩ := SevenSpanOdd.sig_facts C.ho (C.onc ql) (C.fol ql) hr (rk_le _ _) Ξ'
        rw [e2]; nlinarith
      · have hr : rk (palette col) q₀.2 = 0 := by omega
        rw [e2]
        have : Ξ' - 1 / 3 ≤ (sig n (palette col).card 0 Ξ' (x q).1 (rk (palette col) q₀.2)).2 := by
          unfold sig; simp only; linarith [Real.sin_le_one (ang n (palette col).card 0 (x q).1 (rk (palette col) q₀.2))]
        nlinarith
    have no : ∀ j, j ≠ l → j ≠ i → Right (palette col) Ξ' (((x j).1, (x j).2 - (x i).2), col j) → False := fun j j1 j2 h => by linarith [R1 j j1 j2 h]
    refine ⟨no, fun hE => ?_⟩
    have q1 : |(x q).1| ≤ 1 := by
      by_contra h
      refine no a a1 ai (hcl _ (hin a1 ai) (C.fol a1) (SevenSpanOdd.own_mid _) ?_)
      rw [hq]
      show |(x a).1 - 0| < |(x q).1 - 0|
      rw [sub_zero, sub_zero, a2]; norm_num; exact not_le.1 h
    have qi : q ≠ i := by
      rintro rfl
      rcases abs_col C h7 hi with h | h | h
      · exact h1 h
      · linarith
      · linarith
    have hc := hq' (C.inn ql) qi
    rw [hc] at e1 e2
    have r1 : 1 ≤ rk (palette col) (col q) := rk_pos (mem_palette col q)
    obtain ⟨g1, g2, -, -, -⟩ := SevenSpanOdd.sig_facts C.ho (C.onc ql) (C.fol ql) r1 (rk_le _ _) Ξ'
    have tt : t = 1 := by
      have h3 : (x l).2 - Ξ = t * ((sig n (palette col).card 0 Ξ' (x q).1 (rk (palette col) (col q))).2 - Ξ') := by linarith
      have h4 : (x l).1 = t * (sig n (palette col).card 0 Ξ' (x q).1 (rk (palette col) (col q))).1 := by linarith
      rw [h3, h4] at f1
      have : t ^ 2 = 1 := by linear_combination 9 * f1 - 9 * t ^ 2 * g1
      nlinarith
    rw [tt] at e1 e2
    have h5 : sig n (palette col).card 0 Ξ (x i).1 k = sig n (palette col).card 0 Ξ (x q).1 (rk (palette col) (col q)) := by
      rw [← hs, ← hE, SevenSpanOdd.sig_up]
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)
    have h6 := (sig_dec C.ho (C.onc hi) (C.fol hi) (C.onc ql) (C.fol ql) k1 k2 r1 (rk_le _ _) h5).1
    rcases abs_col C h7 hi with h | h | h
    · exact h1 h
    · rw [h6] at h; linarith
    · rw [h6] at h; linarith
  rcases hd with ⟨-, hg, hr⟩ | ⟨-, hr⟩
  · obtain ⟨no, ne⟩ := key (hr 0 hb0 _ hc C.hl.2)
    have dn : ∀ j, j ≠ l → j ≠ i → x l = ((sig n (palette col).card 0 Ξ' (x j).1 (rk (palette col) (col j))).1, (sig n (palette col).card 0 Ξ' (x j).1 (rk (palette col) (col j))).2 + (x i).2) := fun j j1 j2 => by
      rcases hg _ (hin j1 j2) (C.fol j1) with (h | h) | ⟨b', hb', -, -, l', hl', hw', e'⟩
      · have h : (x j).2 - (x i).2 = Ξ' := h
        rw [hh j j1 j2] at h
        exact (ne (by linarith)).elim
      · exact (no j j1 j2 h).elim
      · obtain rfl := (base_odd C.ho).1 hb'
        obtain ⟨g, g1, -⟩ := hS.back l' hl'
        have gl : g = l := by
          by_contra h
          rw [g1] at hw'
          exact C.inn h 0 hb0 hw'
        subst gl
        have e' : l'.1 = sig n (palette col).card 0 Ξ' (x j).1 (rk (palette col) (col j)) := e'
        rw [← e', g1]
        exact Prod.ext rfl (by simp only; ring)
    have h5 := (dn a a1 ai).symm.trans (dn b b1 bi)
    rw [← SevenSpanOdd.sig_up, ← SevenSpanOdd.sig_up] at h5
    have := (sig_dec C.ho (C.onc a1) (C.fol a1) (C.onc b1) (C.fol b1) (rk_pos (mem_palette col a)) (rk_le _ _) (rk_pos (mem_palette col b)) (rk_le _ _) h5).1
    rw [a2, b2] at this; norm_num at this
  · rcases hr 0 hb0 _ hc C.hl.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨ha, h | ⟨-, h, -⟩⟩
    · exact x0 h
    · exact x0 (congrArg Prod.fst h)
    · exact x0 h
    · exact (key h).1 a a1 ai (ha _ (hin a1 ai) (C.fol a1))
    · exact x0 h

/-- A follower that gets a new target while the leader is beside the middle column, not by rule W, sees sound places. -/
theorem gate_look (C : Fix col x y e l) (hi : i ≠ l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hL : Look col x i z) :
    z = x i ∨ ∃ S, SevenRowGroups.Shows col x i (x i).2 S ∧ Sound n (palette col) S := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x i).1, 0) → partWay (x i) (t.1, t.2 + (x i).2) β = x i := fun h => by
    rw [h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu, -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd (C.inn hi) hu
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  · rcases hs with ⟨hG, -⟩ | ⟨-, ht⟩
    · exact .inr (SevenRowGroups.shows_gate hQ hG)
    · exact .inl (stay ht)
  · exact absurd (C.inn hi) hu

/-- **A call of a follower of rank `2`, or rule W, puts the leader at a bad place.** -/
theorem Inv.called (I : Inv col x y l f R) (U : Unserved col x y l f R) (C : Fix col x y e l) (h7 : n = 7) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (hi : i ≠ l) (hif : i ≠ f) (hK : rr col i = 2) (hL : Look col x i z) (h1 : R - 1 / 2 ≤ (x i).2) (hz : z.2 < R - 1 / 2) : Bad col x l R (x l) ∧ (x l).1 ≠ 0 := by
  by_cases hw : ∃ h, WaitAt n (Finset.univ.image x) h
  · obtain ⟨w1, -, w3⟩ := wait_look C hw hi hL
    exact ⟨⟨by linarith, .inl w1.ge⟩, fun h => by rw [h, abs_zero] at w1; norm_num at w1⟩
  by_cases x0 : (x l).1 = 0
  · exfalso
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl x0 hi hw hL with h | ⟨M, k, S⟩
    · rw [h] at hz; linarith
    · linarith [I.stay hκ hf h0 hi hif S h1]
  have hG := gate_look C hi hw hL
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl x0 hi hw hL with h | ⟨L, k, k1, k2, h2, h3, -, -, -, -, -⟩
  · rw [h] at hz; linarith
  obtain ⟨-, c2, c3, -, -⟩ := C.facts hi k1 k2 h2
  have hL : L ≤ R := by
    rcases h3 f hf hif.symm with h | h
    · rw [← h]; exact (I.top f hf).1
    · rw [row_eq] at h; linarith [rr_one col f, I.lead.1]
  have one : |(x i).1| = 1 := by
    obtain ⟨S, hS, hd⟩ := hG.resolve_left fun h => by rw [h] at hz; linarith
    refine near_called C h7 hi x0 k1 k2 h2 (fun j j1 j2 => (h3 j j1 j2).resolve_right fun h => ?_) hS hd
    rw [row_eq] at h; linarith [rr_one col j, U.up j j1]
  rw [hκ] at k2
  obtain ⟨N, N1, hlt, hN, a1, a2, a3⟩ := sig_seven C h7 hκ hi k1 k2 h2
  refine ⟨⟨by linarith, .inr ⟨?_, i, hi, one, a3, .inr ⟨hK, ?_⟩⟩⟩, x0⟩
  · rw [a1, a2]; linarith [home N1 hlt]
  · rw [one, sub_self, zero_mul, zero_add] at hN
    have hN : N = k := by exact_mod_cast hN
    rw [a1]
    linarith [wide (N := N) (by omega)]

/-- **A move keeps the invariant.** -/
theorem Inv.move (I : Inv col x y l f R) (C : Fix col x y e l) (C' : Fix col x' y e l) (h7 : n = 7) (hκ : (palette col).card = 2) (hm : Mv x y x') :
    Inv col x' y l f R := by
  refine ⟨fun j hj => ⟨hm.le (I.top j hj).1 (I.top j hj).2, (I.top j hj).2⟩, ⟨hm.le I.lead.1 I.lead.2, I.lead.2⟩, ?_⟩
  rcases I.st with ⟨g, hg, h1, h2⟩ | U
  · exact .inl ⟨g, hg, hm.le h1 h2, h2⟩
  by_cases hup : ∀ j, j ≠ l → R - 3 / 2 < (x' j).2
  swap
  · push Not at hup
    obtain ⟨g, hg, h1⟩ := hup
    refine .inl ⟨g, hg, h1, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨β, b0, b1, hx⟩ := hm g
    have e2 : (x' g).2 = (x g).2 + β * ((y g).2 - (x g).2) := by rw [hx]; rfl
    have h3 := U.up g hg
    rcases b0.eq_or_lt with hb | hb
    · rw [e2, ← hb] at h1; linarith
    · nlinarith [mul_pos hb (sub_pos.2 h), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h3).le]
  obtain ⟨β, b0, b1, hx⟩ := hm l
  refine .inr ⟨hup, U.way.move C C' b0 b1 hx, fun j hj hjf hK => ?_⟩
  rcases U.key j hj hjf hK with ⟨h1, h2⟩ | ⟨p, hB, hR⟩
  · exact .inl ⟨hm.ge h1 h2, h2⟩
  · obtain ⟨o1, o2⟩ := hB.out hR C h7 hκ U.way
    exact .inr ⟨p, hB.same C C', rel_move hR o1 o2 b0 b1 hx⟩

/-- **A *Look* of a follower raises nobody above `R`.** -/
theorem Inv.foll (I : Inv col x y l f R) (C : Fix col x y e l) (h7 : n = 7) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (hi : i ≠ l) (hL : Look col x i z) : z.2 ≤ R := by
  by_cases x0 : (x l).1 = 0
  · rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl x0 hi (no_wait C x0) hL with h | ⟨M, k, S⟩
    · rw [h]; exact (I.top i hi).1
    · exact I.rise C h7 hκ hf h0 x0 hi S
  · exact (foll_low C hi (fun h => x0 h.1) hL).trans (I.top i hi).1

/-- **A *Look* keeps the invariant.** -/
theorem Inv.look (I : Inv col x y l f R) (C : Fix col x y e l) (h7 : n = 7) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i ρ (y' i)) : Inv col x y' l f R := by
  by_cases hi : i = l
  · subst hi
    have yf : ∀ j, j ≠ i → y' j = y j := hy
    refine ⟨fun j hj => by rw [yf j hj]; exact I.top j hj, ⟨I.lead.1, lead_top C hf h0 (fun j hj => (I.top j hj).1) I.lead.1 (I.no_pat C hκ hf h0) hT⟩, ?_⟩
    rcases I.st with ⟨g, hg, h1, h2⟩ | U
    · exact .inl ⟨g, hg, h1, by rw [yf g hg]; exact h2⟩
    · exact .inr ⟨U.up, lead_course C h7 hf h0 (fun j hj => (I.top j hj).1) U.up I.lead.1 hT, fun j hj hjf hK => by rw [yf j hj]; exact U.key j hj hjf hK⟩
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have yl : y' l = y l := hy l fun h => hi h.symm
  refine ⟨fun j hj => ⟨(I.top j hj).1, ?_⟩, by rw [yl]; exact I.lead, ?_⟩
  · by_cases hj' : j = i
    · subst hj'; exact I.foll C h7 hκ hf h0 hj hL
    · rw [hy j hj']; exact (I.top j hj).2
  rcases I.st with ⟨g, hg, h1, h2⟩ | U
  · refine .inl ⟨g, hg, h1, ?_⟩
    by_cases hgi : g = i
    · subst hgi
      refine (foll_low C hg ?_ hL).trans h1
      rintro ⟨-, z, M, k, S, -⟩
      exact absurd ((I.level hκ hf h0 hg S).2.up g hg) (not_lt.2 h1)
    · rw [hy g hgi]; exact h2
  refine .inr ⟨U.up, by rw [yl]; exact U.way, fun j hj hjf hK => ?_⟩
  rcases U.key j hj hjf hK with ⟨h1, h2⟩ | h
  swap
  · exact .inr h
  by_cases hj' : j = i
  · subst hj'
    by_cases hz : (y' j).2 < R - 1 / 2
    · obtain ⟨hB, h3⟩ := I.called U C h7 hκ hf h0 hj hjf hK hL h1 hz
      exact .inr ⟨_, hB, rel_self h3⟩
    · exact .inl ⟨h1, not_lt.1 hz⟩
  · rw [hy j hj']; exact .inl ⟨h1, h2⟩

/-! ## A calm follower in every team -/

/-- **Every team has a follower that is not `Alone`.** -/
theorem calm_ex (C : Fix col x y e l) (h7 : n = 7) (hκ : (palette col).card = 2) : ∃ f, f ≠ l ∧ ¬ Alone col l f := by
  obtain ⟨a, a1, a2⟩ := seat_ex C h7 (c := 0) (by norm_num) (by norm_num)
  obtain ⟨b, b1, b2⟩ := seat_ex C h7 (c := 1) (by norm_num) (by norm_num)
  obtain ⟨d, d1, d2⟩ := seat_ex C h7 (c := 5) (by norm_num) (by norm_num)
  norm_num at a2 b2 d2
  have hab : a ≠ b := fun h => by rw [h, b2] at a2; norm_num at a2
  have had : a ≠ d := fun h => by rw [h, d2] at a2; norm_num at a2
  have hbd : b ≠ d := fun h => by rw [h, d2] at b2; norm_num at b2
  have two : ∀ {p q : Fin n}, p ≠ l → q ≠ l → p ≠ q → rr col p = rr col q → ∃ f, f ≠ l ∧ ¬ Alone col l f :=
    fun {p q} hp hq hpq h => ⟨p, hp, fun h' => h' q hq hpq.symm (SevenSpanMid.rr_col h.symm)⟩
  rcases two_or hκ a with ra | ra <;> rcases two_or hκ b with rb | rb <;> rcases two_or hκ d with rd | rd <;>
    first | exact two a1 b1 hab (ra.trans rb.symm) | exact two a1 d1 had (ra.trans rd.symm) | exact two b1 d1 hbd (rb.trans rd.symm)

end grid

/-! ## In a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {l f : Fin w.1.n} {s t v T k : ℕ} {M : ℝ} {z : ℝ × ℝ}

open SevenOddEnter (Entry entry_shape)
open SevenOddPrice (entry_fix entry_three entry_few)

/-- The invariant holds at an entry. -/
theorem entry_inv (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) :
    Inv w.1.col (plc r α c s) (tgt r α c s) l f (plc r α c s f).2 := by
  obtain ⟨h1, h3, h4, -⟩ := entry_shape ho hn hE.framed hE.row hl
  have e1 : ∀ i j, (plc r α c s i).2 = (plc r α c s j).2 := fun i j => by
    show (r.posAt s i 1 - 0) / α = (r.posAt s j 1 - 0) / α
    rw [h1 i j]
  have e2 : ∀ j, j ≠ l → tgt r α c s j = plc r α c s j := fun j hj => by unfold tgt plc shape; rw [(h3 j hj).1]
  have e3 : (tgt r α c s l).2 = (plc r α c s l).2 := by
    show (aimAt r s l 1 - 0) / α = (r.posAt s l 1 - 0) / α
    rw [h4]
  refine ⟨fun j hj => ?_, ?_, .inr ⟨fun j _ => ?_, .inr (.inl ⟨e1 l f, e3.trans (e1 l f)⟩), fun j hj _ _ => .inl ?_⟩⟩
  · rw [e2 j hj, e1 j f]; exact ⟨le_rfl, le_rfl⟩
  · rw [e3, e1 l f]; constructor <;> linarith
  · rw [e1 j f]; linarith
  · rw [e2 j hj, e1 j f]; constructor <;> linarith

/-- **The invariant along the run**, as long as `f` is at most `1/10` lower than at the entry. -/
theorem inv_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (st : s ≤ t) :
    (∀ v, s ≤ v → v < t → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) → Inv w.1.col (plc r α c t) (tgt r α c t) l f (plc r α c s f).2 := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  induction t, st using Nat.le_induction with
  | base => exact fun _ => entry_inv ho hn hE hl
  | succ t st ih =>
    intro hB
    have I := ih fun v v1 v2 => hB v v1 (by omega)
    have h0 := hB t st (by omega)
    obtain ⟨hS, F⟩ := C t st
    rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, -, h3, h4, hT⟩
    · have F' := (C (t + 1) (by omega)).2
      rw [e1] at F' ⊢
      exact I.move F F' h7 hκ hm
    · rw [h3]
      exact I.look F h7 hκ hf (by linarith) h4 hT

/-- **A follower that is not `Alone` reads no last signal** after an entry, as long as it is at most `1/10` lower than at the entry. -/
theorem no_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ v, s ≤ v → v ≤ t → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) (x0 : (plc r α c t l).1 = 0) : ¬ LastSig w.1.col (plc r α c t) l f z M k := by
  intro S
  obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
  have I := inv_run hδ hr h7 h2 hκ hE hl hf st fun v v1 v2 => hB v v1 (by omega)
  have F := (C t st).2
  exact ha (I.read F hκ hf (by linarith [hB t st le_rfl]) x0 S)

/-- **CALM along the run**: such a follower is never in the state `Raised`. -/
theorem calm (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f)
    (hB : ∀ v, s ≤ v → v < T → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) : ∀ v, s ≤ v → v < T → ¬ Raised w.1.col (plc r α c v) l f :=
  fun v v1 v2 ⟨x0, _, _, _, S, _⟩ => no_last hδ hr h7 h2 hκ hE hl hf ha v1 (fun u u1 u2 => hB u u1 (by omega)) x0 S

/-- **`f` never rises** in this time, and its target is not above it. -/
theorem falls (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ v, s ≤ v → v < t → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) :
    (∀ u, s ≤ u → u ≤ t → (plc r α c t f).2 ≤ (plc r α c u f).2) ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2 := by
  obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
  have h1 := (SevenOddPrice.entry_way (by rw [h7]; decide) (by omega) hE hl hf).1
  have h3 := SevenOddPrice.stays_low hδ hr (by omega) h2 C hf (by rw [h1]) st fun v v1 v2 _ => calm hδ hr h7 h2 hκ hE hl hf ha hB v v1 v2
  exact ⟨fun u u1 u2 => (h3 u u1 u2).1, (h3 t st le_rfl).2⟩

/-- **`entry_three` without the hypothesis that `f` is calm.** -/
theorem calm_three (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f)
    (hB : ∀ v, s ≤ v → v ≤ T → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) {a₁ a₂ a₃ : Fin w.1.n} {u₁ u₂ u₃ : ℕ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (s1 : s ≤ u₁) (s2 : u₁ ≤ u₂) (s3 : u₂ ≤ u₃) (s4 : u₃ ≤ T) (H₁ : Low r α c l f a₁ u₁) (H₂ : Low r α c l f a₂ u₂) (H₃ : Low r α c l f a₃ u₃) :
    (∀ t, u₃ ≤ t → t ≤ T → r.Looks t l → ¬ Back w.1.col (plc r α c t) l) ∧ ∀ a t, u₃ ≤ t → t ≤ T → Low r α c l f a t → a = a₃ :=
  entry_three hδ hr h7 h2 hκ hE hl hf (fun v v1 v2 _ => calm hδ hr h7 h2 hκ hE hl hf ha (fun u u1 u2 => hB u u1 u2.le) v v1 v2) (hB T (by omega) le_rfl)
    h12 h13 h23 s1 s2 s3 s4 H₁ H₂ H₃

/-- **`entry_few` without the hypothesis that `f` is calm.** -/
theorem calm_few (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (sT : s ≤ T)
    (hB : ∀ v, s ≤ v → v ≤ T → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) :
    (Finset.univ.filter fun a => ∃ t, s ≤ t ∧ t ≤ T ∧ Low r α c l f a t).card ≤ 3 ∧
      ∃ g h, g ≠ h ∧ g ≠ l ∧ h ≠ l ∧ g ≠ f ∧ h ≠ f ∧ ∀ t, s ≤ t → t ≤ T → ¬ Low r α c l f g t ∧ ¬ Low r α c l f h t :=
  entry_few hδ hr h7 h2 hκ hE hl hf (fun v v1 v2 _ => calm hδ hr h7 h2 hκ hE hl hf ha (fun u u1 u2 => hB u u1 u2.le) v v1 v2) (hB T sT le_rfl)

/-- **There is such a follower in every team.** -/
theorem calm_foll (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) : ∃ f, f ≠ l ∧ ¬ Alone w.1.col l f := by
  obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
  exact calm_ex (C s le_rfl).2 h7 hκ

/-- **The first *Look* at which `f` gets a target more than `1/10` under the height of the entry**: rule W, with the leader `2/5` out and lower than at the entry; or a signal, with the leader on a signal point of `f` under a
level `L` for which all other followers are good. -/
theorem first_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (sv : s ≤ v)
    (hB : ∀ u, s ≤ u → u ≤ v → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hL : r.Looks v f)
    (hz : (tgt r α c (v + 1) f).2 < (plc r α c s f).2 - 1 / 10) :
    (|(plc r α c v l).1| = 2 / 5 ∧ (plc r α c v l).2 < (plc r α c s f).2 ∧ ∀ j, j ≠ l → (plc r α c v l).2 - 1 / 10 ≤ (plc r α c v j).2) ∨
      ∃ L k, 1 ≤ k ∧ k ≤ 2 ∧ plc r α c v l = sig w.1.n (palette w.1.col).card 0 L (plc r α c v f).1 k ∧
        (∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c v) L j) ∧ row L k ≤ (tgt r α c (v + 1) f).2 ∧ (plc r α c v f).2 ≤ L := by
  obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
  obtain ⟨hS, F⟩ := C v sv
  have h0 := hB v sv le_rfl
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz', -⟩ := (SevenOddHeld.look_turn hδ hr (by omega) h2 hS hL).2
  have hL' : Look w.1.col (plc r α c v) f (tgt r α c (v + 1) f) := ⟨Q, σ, β, t, hQ, hs, b0, b1, hz'⟩
  have hne : tgt r α c (v + 1) f ≠ plc r α c v f := fun h => by rw [h] at hz; linarith
  by_cases hw : ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c v)) h
  · obtain ⟨w1, w2, w3⟩ := wait_look F hw hf hL'
    exact .inl ⟨w1, by linarith, w2⟩
  by_cases x0 : (plc r α c v l).1 = 0
  · exfalso
    rcases SevenSpanMid.last_look F.ho F.hn F.hc F.hl x0 hf hw hL' with h | ⟨M, k, S⟩
    · exact hne h
    · exact no_last hδ hr h7 h2 hκ hE hl hf ha sv hB x0 S
  · rcases SevenSpanMid.call_look F.ho F.hn F.hc F.hl x0 hf hw hL' with h | ⟨L, k, k1, k2, h1, h3, -, h4, -, h5, -⟩
    · exact absurd h hne
    · exact .inr ⟨L, k, k1, hκ ▸ k2, h1, h3, h5, h4⟩

/-- **What a *Look* gives a follower `g` that gets no target too low** (`Low`): outside rule W the new target is not below the row of `g` for the height of `f`.  Here last signals on the middle column are **included**, which
`Low` leaves out, and nothing is assumed on the height of the leader. -/
theorem no_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (sv : s ≤ v) (hB : ∀ u, s ≤ u → u ≤ v → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10)
    {g : Fin w.1.n} (hg : g ≠ l) (hgf : g ≠ f) (hL : r.Looks v g) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c v)) h) (hno : ¬ Low r α c l f g v) :
    tgt r α c (v + 1) g = plc r α c v g ∨ rowOf w.1.col (plc r α c v f).2 g ≤ (tgt r α c (v + 1) g).2 := by
  obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
  obtain ⟨hS, F⟩ := C v sv
  have h0 := hB v sv le_rfl
  have I := inv_run hδ hr h7 h2 hκ hE hl hf sv fun u u1 u2 => hB u u1 u2.le
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz', -⟩ := (SevenOddHeld.look_turn hδ hr (by omega) h2 hS hL).2
  have hL' : Look w.1.col (plc r α c v) g (tgt r α c (v + 1) g) := ⟨Q, σ, β, t, hQ, hs, b0, b1, hz'⟩
  by_cases hne : tgt r α c (v + 1) g = plc r α c v g
  · exact .inl hne
  right
  by_cases x0 : (plc r α c v l).1 = 0
  · rcases SevenSpanMid.last_look F.ho F.hn F.hc F.hl x0 hg hW hL' with h | ⟨M, k, S⟩
    · exact absurd h hne
    · have hM := (I.level hκ hf (by linarith) hg S).1
      have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ S.k2
      rw [row_eq]
      linarith [S.new.1, rr_one w.1.col g, (I.top f hf).1]
  · by_contra h
    exact hno ⟨hg, hgf.symm, hne, hL, not_le.1 h, x0, by linarith [I.lead.1], hW⟩

/-- **A follower without `Low` stays at or above its row for the height of `f`**, places and targets, as long as it does not *Look* under rule W with a leader lower than at the entry. -/
theorem uncalled (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f)
    (hB : ∀ v, s ≤ v → v ≤ T → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) {g : Fin w.1.n} (hg : g ≠ l) (hgf : g ≠ f)
    (hno : ∀ t, s ≤ t → t ≤ T → ¬ Low r α c l f g t)
    (hW : ∀ v, s ≤ v → v < T → r.Looks v g → (∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c v)) h) → (plc r α c s f).2 ≤ (plc r α c v l).2) (st : s ≤ t) :
    t ≤ T → rowOf w.1.col (plc r α c t f).2 g ≤ (plc r α c t g).2 ∧ rowOf w.1.col (plc r α c t f).2 g ≤ (tgt r α c t g).2 := by
  obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
  induction t, st using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨h1, h3, -, -⟩ := entry_shape (by rw [h7]; decide) (by omega) hE.framed hE.row hl
    have e1 : (plc r α c s g).2 = (plc r α c s f).2 := by
      show (r.posAt s g 1 - 0) / α = (r.posAt s f 1 - 0) / α
      rw [h1 g f]
    have e2 : tgt r α c s g = plc r α c s g := by unfold tgt plc shape; rw [(h3 g hg).1]
    rw [e2, e1, row_eq]
    constructor <;> linarith [rr_one w.1.col g]
  | succ t st ih =>
    intro hT
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨hS, F⟩ := C t st
    have hle := (falls hδ hr h7 h2 hκ hE hl hf ha (t := t + 1) (by omega) fun v v1 v2 => hB v v1 (by omega)).1 t st (by omega)
    have I := inv_run hδ hr h7 h2 hκ hE hl hf st fun u u1 u2 => hB u u1 (by omega)
    have tf := (I.top f hf).1
    rw [row_eq] at i1 i2 ⊢
    rcases event hδ hr (by omega) h2 hS with ⟨e1, hm⟩ | ⟨i, -, h3, h4, hTn⟩
    · rw [e1]
      exact ⟨(by linarith : _ ≤ _).trans (hm.ge i1 i2), by linarith⟩
    rw [h3]
    refine ⟨i1, ?_⟩
    by_cases h : tgt r α c (t + 1) g = tgt r α c t g
    · rw [h]; exact i2
    have hi : g = i := by by_contra hi; exact h (h4 g hi)
    subst hi
    have hL : r.Looks t g := SevenMixed.looks_of_change hr fun h' => h (by unfold tgt shape; rw [h'])
    by_cases hw : ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h
    · obtain ⟨Q, σ, β, u, -, hQ, hs, b0, b1, hz, -⟩ := hTn
      have h5 := (wait_look F hw hg ⟨Q, σ, β, u, hQ, hs, b0, b1, hz⟩).2.2
      linarith [hW t st (by omega) hL hw, rr_one w.1.col g]
    · rcases no_low hδ hr h7 h2 hκ hE hl hf st (fun u u1 u2 => hB u u1 (by omega)) hg hgf hL hw (hno t st (by omega)) with h5 | h5
      · rw [h5]; exact i1
      · rw [row_eq] at h5; exact h5

end runs



end SevenOddCalm

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
