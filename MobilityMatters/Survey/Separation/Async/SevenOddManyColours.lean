module

public import MobilityMatters.Survey.Separation.Async.SevenOddFinal

/-!
# Seventh revision, odd teams, five colours or more: what the calls really cost, and an unpaid follower besides any two

Hub task 7618, opened from task 7614.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**The question.**  The account of `SevenOddCount` charges a paid follower the *least price* `SevenOddSink.wt`, the price of the last rank in its column.  For eleven robots and five colours this is not enough: eight of the ten followers can have least
prices of together about `.0968 < 1/10` (floating point, not in Lean).  Can so many followers have paid that no unpaid one is left to fix the level?

**The answer for `n = 11` and five colours: no, until the run is over or in the first `LastPhase`**, because the calls cost more than the least prices (`pins_eleven`, `teams_run`).  `SevenOddFiveStay.five_persist` proves that, for five colours or more and odd `n ≥ 11`, no robot reads another level from the first `LastPhase` until the run is over (at most four followers off their rows for the same `Z`).  Item (1) is proved by a finer lower bound; so there is no compiled counterexample to the least-price lemma, and item (2)
was not needed for these teams and is not attempted for the others.

## Results

* **The finer charge.**  A follower `q` of rank `r` is called for the rank `k`.  The next event under a lower level is (a) a call of another follower, or a service for it: then the level is lower by the price of rank `1` or more (`owes_other`); (b) a
  service for `q` itself, possible only for `k > r`: lower by the price of rank `r + 1` or more (`owes_own` with `k' = r`; `home_owes` for a homecoming); (c) a new call of `q`: nothing is charged, `q` stays the called one.  So `q` pays at least its **toll**: the price of rank `r + 1`, and of
  rank `1` if `r` is the last rank (`toll`).  Only a follower of the last rank but one can pay as little as the least price, and by the sizes of the colours few followers have this rank.
* **The ledger**, for any number of colours (`Ledger`, `ledger_run`, `signal_level`, `view_level`): the account with tolls holds along every admitted run after an `Entry`, from `Dropped` until the run is over or in the final phase, for every team with the
  **pin property** `Pins`: if the followers of a nested set have tolls of together at most `1/10`, then besides any two followers one is not in the set.
* **The teams with the pin property** (`pins_of`): five colours and *every* odd `n` (then `n ≥ 11`); three or four colours, `n ≥ 9`; six colours, `n ≥ 31`.  For `n = 11` with five colours by numbers (`parts11`), else by one inequality (`pins_all`).
  With `teams_run`, `teams_held`, `teams_signal`, `teams_view` the level statements hold for these teams with no hypothesis on the state other than `Entry`, the leader and `Dropped` (or `Held`).
* **Many colours: this kind of account cannot work.**  With seven colours or more the least prices of *all* followers together are at most `1/10`, for every `n` (`least_fails`).  With eight colours or more this is so for the tolls too, and then the pin
  property is false (`not_pins`, given a state with `Fix`; without one `Pins` would hold trivially).  These are statements about prices.  They do **not** give a run that loses its level.  Before the run is over or in the first `LastPhase`, no run loses its level for every odd `n ≥ 7` and two colours or more, by `SevenOddLevelLost` (`level`, `signal`, `view`, `held`; #7619, Lean 2f49f87d0), which does not use the pin property.  Later times: the level persists by `SevenOddFiveStay.five_persist` for five colours or more and odd `n ≥ 11`, which covers every feasible team with six or seven colours.

## Status

Definitions: `toll`, `Pins`, `Brake`, `Ledger`, `away`, `part`, `extra`, `Teams`.

`Fix`: as in `SevenOddHeld` (the facts on columns, colours and the leader that hold at each time of a run after an `Entry`).  `Run`: `0 < δ`, an admitted run, odd `n`, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with `Dropped` for the row
`ρ`.  `Before`: `t ≥ t₀`, and not `Ended` (over, or in `LastPhase`) between `t₀` and `t`.  `Twice`: every colour is used by at least two robots (a part of the problem).

| statement | status | hypotheses |
|---|---|---|
| `ang_add`, `cost_cos`, `cost_at`, `sin_mul`, `side_sum`, `away_abs`, `tau_h` | PROVED | none; for `cost_at` the distance of the column; for `sin_mul` a sine that is not negative; `n = 2 h + 1` and a colour for `tau_h` |
| `cost_anti` | PROVED | `Fix`, a follower, two ranks in order |
| `fled` | PROVED | `Fix`, two followers, the ranks and the state that its statement names |
| `owes_other`, `owes_own`, `home_owes` | PROVED | `Fix`, a follower called for `k`, and the next signal, service or homecoming that the statement names |
| `toll_eq`, `toll_rank`, `toll_pos`, `toll_first`, `wt_toll` | PROVED | `Fix` and a follower; none for `toll_rank` |
| `Ledger.top`, `Ledger.sides`, `Ledger.settled`, `Ledger.move`, `Ledger.pin`, `Ledger.level`, `Ledger.nest_pay`, `Ledger.sum_pay`, `Ledger.paid`, `Ledger.of_call`, `Ledger.of_view`, `Ledger.foll_look`, `Ledger.good_step`, `Ledger.lead_step` | PROVED | `Ledger`, `Fix`, `Pins` where it is used, and the event that the statement names; for a *Look* no complete break |
| `Ledger.start` | PROVED | the leader rests on the row nearer than `2/5`, followers at most `1/10` below the row, a colour |
| `ledger_run` | PROVED | `Run`, `n ≥ 5`, three colours or more, **`Pins`** for all orders and leaders; the conclusion at each `t ≥ t₀` is `Ended` or `Ledger` |
| `signal_level` | PROVED | as `ledger_run`, `Before`, the leader at a signal point of `i` under `Ξ`, all other followers on `Ξ` or on their rows |
| `view_level` | PROVED | as `ledger_run`, `Before`, the leader at a place of a service under `Ξ` (`Srv`), all followers on `Ξ` or on their rows |
| `away_of`, `sum_away` | PROVED | `Fix`, `n = 2 h + 1`; a follower for `away_of` |
| `pins_sum` | PROVED | `n = 2 h + 1`, a lower bound of the tolls by a part of the column and a part of the robot, and the inequality `S` |
| `pins_all` | PROVED | odd `n ≥ 5`, a colour, the inequality `S` in `n` and the number of colours |
| `two_each`, `size_of` | PROVED | `Twice`; for `two_each` a function that is not negative |
| `step11`, `price11`, `near11`, `far11`, `parts11` | PROVED | numbers for `n = 11`, five colours; the bounds that the statements name |
| `pins_eleven` (item (1)) | PROVED | `Twice`, `n = 11`, five colours |
| `pins_of` (item (3)) | PROVED | `Twice`, odd `n`, one of the teams: five colours; three or four and `n ≥ 9`; six and `n ≥ 31` |
| `Teams.three`, `Teams.five_le` | PROVED | `Teams` |
| `teams_run` (items (1), (3)) | PROVED | `Run`, `Teams` |
| `teams_held` (items (1), (3)) | PROVED | `0 < δ`, an admitted run, odd `n`, `Teams`, an `Entry` at `s`, `Held` from `s` to `t₁` |
| `teams_signal`, `teams_view` (items (1), (3)) | PROVED | `Run`, `Teams`, `Before`, and the state of `signal_level` or `view_level` |
| `all_rank` | PROVED | `Fix`, seven colours or more, a rank, a bound for the first column |
| `least_fails` | PROVED | `Fix`, seven colours or more |
| `not_pins` | PROVED | `Fix`, eight colours or more |
| six colours, `n = 29`: tolls enough (`.1001`); six colours, `n ≤ 27`: not enough | COMPUTED, not proved | floating point, all sizes of the colours |
| seven colours: all tolls together less than `1/10` (at most `.0937`) | COMPUTED for `n ≤ 81`, not proved | floating point |
| the end of the run from the first `LastPhase` on, five colours or more | PROVED in `SevenOddFiveEnds`: `five_ends`, `five_solved` | `SevenOddReach` uses three unpaid followers besides any one; prices do not give it (`.0963` for seven paid of ten, computed) |
| the number of epochs until `Ended` | PROVED in `SevenOddFiveEnds`: `five_ends` (bound `7 + SevenOddRank.time n (δ / α)`) and `five_per_size` (constant depending on `n` and `k`) | `SevenOddReach.run_last` is for three colours |
| six colours below `n = 31`, seven colours or more: can a run lose its level? | PROVED: no, before the run is over or in the first `LastPhase`, for every odd `n ≥ 7` and two colours or more (`SevenOddLevelLost.level`, `signal`, `view`, `held`; #7619, Lean 2f49f87d0), and from the first `LastPhase` until the run is over for five colours or more and odd `n ≥ 11` (`SevenOddFiveStay.five_persist`, which covers every feasible six- and seven-colour team) | |

## Limits

`Ended` is a possible conclusion of `ledger_run` at each time: nothing here says that a run comes to its end, nor when.  `not_pins` rejects a method, not a program.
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

namespace SevenOddManyColours

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff mix_abs same_col col_at)
open SevenSpanMid (rr row_eq rr_one Mv Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Brk Sd Dn rad lead_see way_ray event)
open SevenOddShort (goal)
open SevenOddSink (wt wt_eq cost_last serve)
open SevenOddTwo (cost cost_pos)
open SevenOddEnter (Entry)
open SevenOddWrongCalls (nearer home_turn Fl Free Pend LastPhase on_ring same_side Ended)
open SevenOddCount (sum_sides lead_col)
open SevenOddFinal (Nest dist at_col)
open SevenRowRest (Dropped)

/-! ## What a call has cost, any number of colours -/

section calls

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {p : ℝ × ℝ} {V Ξ t u : ℝ} {k k' κ : ℕ}

/-- `r` ranks more are `r` steps `π / (n κ)` more. -/
theorem ang_add (n κ : ℕ) (u : ℝ) (k r : ℕ) : ang n κ 0 u (k + r) = ang n κ 0 u k + r * (Real.pi / (n * κ)) := by
  unfold ang; push_cast; ring

/-- A price, with the angle in the middle of its step. -/
theorem cost_cos (n κ : ℕ) (u : ℝ) (k : ℕ) : cost n κ u k = 2 / 3 * (Real.sin (Real.pi / (n * κ) / 2) * Real.cos (ang n κ 0 u k - Real.pi / (n * κ) / 2)) := by
  unfold cost
  generalize ang n κ 0 u k = a
  generalize Real.pi / ((n : ℝ) * κ) = t
  rw [Real.sin_sub_sin, show (a - (a - t)) / 2 = t / 2 by ring, show (a + (a - t)) / 2 = a - t / 2 by ring]
  ring

/-- **A higher rank has a lower price.** -/
theorem cost_anti (C : Fix col x y e l) (hq : q ≠ l) (k1 : 1 ≤ k) (h : k ≤ k') (k2 : k' ≤ (palette col).card) : cost n (palette col).card (x q).1 k' ≤ cost n (palette col).card (x q).1 k := by
  obtain ⟨N, s, N1, -, hN, hlt, -⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 (h.trans k2)
  obtain ⟨M, s', M1, -, hM, hlt', -⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) (k1.trans h) k2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have ha := ang_add n (palette col).card (x q).1 k r
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  have U0 : 0 < Real.pi / (n * (palette col).card) := by positivity
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [cost_cos, cost_cos]
  rw [← hN] at hlt; rw [← hM] at hlt'
  have a1 : Real.pi / (n * (palette col).card) ≤ ang n (palette col).card 0 (x q).1 k := by rw [hN]; nlinarith
  generalize Real.pi / ((n : ℝ) * (palette col).card) = U at *
  have h1 : 0 ≤ Real.sin (U / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (x := ang n (palette col).card 0 (x q).1 k - U / 2) (y := ang n (palette col).card 0 (x q).1 (k + r) - U / 2)
    (by linarith) (by linarith [Real.pi_pos]) (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left h2 h1]

/-- **The next ray after a call.**  `q` was called for the rank `k` under `V` and the leader has fled from this signal point; now it is on the ray to the signal point of `i` for `k'` under `Ξ`.  Then this ray is not steeper, on the same side, and the level is
lower by the difference of the sines. -/
theorem fled (C : Fix col x y e l) (hq : q ≠ l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card)
    (hp : p = sig n (palette col).card 0 V (x q).1 k) (hF : Fl p (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k') t) :
    ∃ (N M : ℕ) (s : ℝ), M ≤ N ∧ (M = N → t = 1) ∧ ang n (palette col).card 0 (x q).1 k = N * (Real.pi / (n * (palette col).card)) ∧
      ang n (palette col).card 0 (x i).1 k' = M * (Real.pi / (n * (palette col).card)) ∧ N * (Real.pi / (n * (palette col).card)) < Real.pi / 2 ∧
      (∀ Ξ, sig n (palette col).card 0 Ξ (x q).1 k = (s * (Real.cos (N * (Real.pi / (n * (palette col).card))) / 3), Ξ - Real.sin (N * (Real.pi / (n * (palette col).card))) / 3)) ∧
      (∀ Ξ, sig n (palette col).card 0 Ξ (x i).1 k' = (s * (Real.cos (M * (Real.pi / (n * (palette col).card))) / 3), Ξ - Real.sin (M * (Real.pi / (n * (palette col).card))) / 3)) ∧
      Ξ + (Real.sin (N * (Real.pi / (n * (palette col).card))) - Real.sin (M * (Real.pi / (n * (palette col).card)))) / 3 ≤ V := by
  obtain ⟨N, s, N1, hs, hN, hlt, hsig⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 k2
  obtain ⟨M, s', M1, hs', hM, hlt', hsig'⟩ := SevenOddTwo.sig_form C.ho (C.onc hi) (C.fol hi) k1' k2'
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  have U0 : 0 < Real.pi / (n * (palette col).card) := by positivity
  have ps : ∀ {K : ℕ}, 0 ≤ (K : ℝ) * (Real.pi / (n * (palette col).card)) := fun {K} => by positivity
  have cA : 0 < Real.cos (N * (Real.pi / (n * (palette col).card))) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ps (K := N)], hlt⟩
  have cB : 0 < Real.cos (M * (Real.pi / (n * (palette col).card))) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ps (K := M)], hlt'⟩
  have cB1 := Real.cos_le_one (M * (Real.pi / (n * (palette col).card)))
  have as : ∀ {s : ℝ}, s = 1 ∨ s = -1 → |s| = 1 := fun h => by rcases h with rfl | rfl <;> simp
  rw [hsig' Ξ] at ht
  rw [hsig V] at hp
  have e1 : (x l).1 = t * (s' * (Real.cos (M * (Real.pi / (n * (palette col).card))) / 3)) := by rw [ht]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ - t * (Real.sin (M * (Real.pi / (n * (palette col).card))) / 3) := by rw [ht]; unfold onWay; simp only; ring
  have e3 : |(x l).1| = t * (Real.cos (M * (Real.pi / (n * (palette col).card))) / 3) := by
    rw [e1, abs_mul, abs_mul, as hs', abs_of_nonneg t0, abs_of_pos (by linarith)]; ring
  have e4 : |p.1| = Real.cos (N * (Real.pi / (n * (palette col).card))) / 3 := by rw [hp]; simp only; rw [abs_mul, as hs, abs_of_pos (by linarith)]; ring
  have tc : t * Real.cos (M * (Real.pi / (n * (palette col).card))) ≤ Real.cos (M * (Real.pi / (n * (palette col).card))) := mul_le_of_le_one_left cB.le t1
  have hss : s' = s := by
    have h := hF.1
    rw [e1, hp] at h
    simp only at h
    have h2 := mul_nonneg t0 (mul_pos cA cB).le
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; linarith)
  obtain ⟨h1, h2⟩ := hF.2 (by rw [e3]; linarith)
  rw [e3, e4] at h1
  rw [hp, e2] at h2
  simp only at h2
  have hMN : M ≤ N := by
    by_contra h
    have : (N : ℝ) < M := by exact_mod_cast not_le.1 h
    exact absurd (by linarith : Real.cos (N * (Real.pi / (n * (palette col).card))) ≤ Real.cos (M * (Real.pi / (n * (palette col).card))))
      (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi ps (by linarith [Real.pi_pos]) (mul_lt_mul_of_pos_right this U0)))
  have sB : 0 ≤ Real.sin (M * (Real.pi / (n * (palette col).card))) := Real.sin_nonneg_of_nonneg_of_le_pi ps (by linarith [Real.pi_pos])
  have h10 := mul_le_of_le_one_left sB t1
  refine ⟨N, M, s, hMN, fun h => ?_, hN, hM, hlt, hsig, by rw [← hss]; exact hsig', by linarith⟩
  subst h
  by_contra hne
  have := mul_lt_of_lt_one_left cB (lt_of_le_of_ne t1 hne)
  linarith

/-- **A call has cost the price of the first rank**, whatever its rank, when the leader is on a ray for another follower. -/
theorem owes_other (C : Fix col x y e l) (hq : q ≠ l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card)
    (hp : p = sig n (palette col).card 0 V (x q).1 k) (hF : Fl p (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k') t) (hne : i ≠ q) :
    Ξ + cost n (palette col).card (x q).1 1 ≤ V := by
  obtain ⟨N, M, s, hMN, -, hN, hM, hlt, hsig, hsig', hc⟩ := fled C hq hi k1 k2 k1' k2' hp hF t0 t1 ht
  obtain ⟨A, sA, A1, -, hA, -, -⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) (k := 1) le_rfl (k1.trans k2)
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  have U0 : 0 < Real.pi / (n * (palette col).card) := by positivity
  have num : ∀ r, ang n (palette col).card 0 (x q).1 (1 + r) = ((A + r : ℕ) : ℝ) * (Real.pi / (n * (palette col).card)) := fun r => by rw [ang_add, hA]; push_cast; ring
  have hNA : N = A + (k - 1) := by
    have h := num (k - 1)
    rw [show 1 + (k - 1) = k by omega, hN] at h
    exact_mod_cast mul_right_cancel₀ U0.ne' h
  have hMA : M + 1 ≤ A := by
    by_contra h
    obtain ⟨r, r2⟩ : ∃ r, M = A + r := ⟨M - A, by omega⟩
    have hr := num r
    rw [← r2, ← hM] at hr
    -- the signal point of `q` for the rank `1 + r` is that of `i`
    have e : sig n (palette col).card 0 Ξ (x i).1 k' = sig n (palette col).card 0 Ξ (x q).1 (1 + r) := by
      have h1 := hsig Ξ
      have h2 := hsig' Ξ
      have c1 : 0 < Real.cos (N * (Real.pi / (n * (palette col).card))) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (by positivity : 0 ≤ (N : ℝ) * (Real.pi / (n * (palette col).card)))], hlt⟩
      unfold sig at h1 h2 ⊢
      rw [hN] at h1
      rw [hr]
      have g1 := (Prod.ext_iff.1 h1).1
      have g2 := (Prod.ext_iff.1 h2).1
      simp only [zero_add] at g1 g2
      have gs : Real.sign ((x q).1 - 0) = s := by
        have : (Real.sign ((x q).1 - 0) - s) * (Real.cos (N * (Real.pi / (n * (palette col).card))) / 3) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
      refine Prod.ext ?_ rfl
      simp only [zero_add]
      rw [g2, gs, ← hM]
    have r3 : 1 + r ≤ (palette col).card := by omega
    exact hne (C.dec hi hq k1' k2' (Nat.le_add_right 1 r) r3 rfl e).1
  have nn : ∀ {K : ℕ}, 0 ≤ (K : ℝ) * (Real.pi / (n * (palette col).card)) := fun {K} => by positivity
  have h1 : (A : ℝ) * (Real.pi / (n * (palette col).card)) ≤ N * (Real.pi / (n * (palette col).card)) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : A ≤ N)) U0.le
  have h2 : (M : ℝ) * (Real.pi / (n * (palette col).card)) + Real.pi / (n * (palette col).card) ≤ A * (Real.pi / (n * (palette col).card)) := by
    have : (M : ℝ) + 1 ≤ A := by exact_mod_cast hMA
    nlinarith
  have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, nn (K := A)]) hlt.le h1
  have h4 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := M * (Real.pi / (n * (palette col).card))) (y := A * (Real.pi / (n * (palette col).card)) - Real.pi / (n * (palette col).card))
    (by linarith [Real.pi_pos, nn (K := M)]) (by linarith) (by linarith)
  unfold cost
  rw [hA]
  linarith

/-- **When the leader is on a ray for the called follower itself**, its rank there is not higher than that of the call.  If it is lower, the call has cost the price of the next rank; if not, the leader is on a signal point. -/
theorem owes_own (C : Fix col x y e l) (hq : q ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card)
    (hp : p = sig n (palette col).card 0 V (x q).1 k) (hF : Fl p (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x q).1 k') t) :
    (k' < k ∧ Ξ + cost n (palette col).card (x q).1 (k' + 1) ≤ V) ∨ (k' = k ∧ t = 1) := by
  obtain ⟨N, M, s, hMN, ht1, hN, hM, hlt, -, -, hc⟩ := fled C hq hq k1 k2 k1' k2' hp hF t0 t1 ht
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  have U0 : 0 < Real.pi / (n * (palette col).card) := by positivity
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have e1 : ((k : ℝ) - k') = N - M := by
    have h1 := hN
    have h2 := hM
    unfold ang at h1 h2
    have h3 := mul_right_cancel₀ U0.ne' h1
    have h4 := mul_right_cancel₀ U0.ne' h2
    linarith
  rcases hMN.lt_or_eq with h | h
  · left
    have hk : k' < k := by
      have : (M : ℝ) < N := by exact_mod_cast h
      exact_mod_cast (by linarith : (k' : ℝ) < k)
    refine ⟨hk, ?_⟩
    have a1 := ang_add n (palette col).card (x q).1 k' 1
    rw [Nat.cast_one, one_mul, hM] at a1
    have a2 : (M : ℝ) * (Real.pi / (n * (palette col).card)) + Real.pi / (n * (palette col).card) ≤ N * (Real.pi / (n * (palette col).card)) := by
      have : (M : ℝ) + 1 ≤ N := by exact_mod_cast h
      nlinarith
    have a3 : 0 ≤ (M : ℝ) * (Real.pi / (n * (palette col).card)) := by positivity
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hlt.le a2
    unfold cost
    rw [a1, add_sub_cancel_right]
    linarith
  · right
    refine ⟨?_, ht1 h⟩
    rw [h, sub_self] at e1
    exact_mod_cast (by linarith : (k' : ℝ) = k)

/-- **The signal point is lower than the level by more than the price of the first rank.** -/
theorem home_owes (C : Fix col x y e l) (hq : q ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hp : p = sig n (palette col).card 0 V (x q).1 k) :
    p.2 + cost n (palette col).card (x q).1 1 ≤ V := by
  obtain ⟨N, s, N1, -, hN, hlt, hsig⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 k2
  obtain ⟨A, sA, A1, -, hA, -, -⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) (k := 1) le_rfl (k1.trans k2)
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  have U0 : 0 < Real.pi / (n * (palette col).card) := by positivity
  have a1 := ang_add n (palette col).card (x q).1 1 (k - 1)
  rw [show 1 + (k - 1) = k by omega] at a1
  have a2 : 0 ≤ ((k - 1 : ℕ) : ℝ) * (Real.pi / (n * (palette col).card)) := by positivity
  have A1' : (1 : ℝ) ≤ A := by exact_mod_cast A1
  have a3 : Real.pi / (n * (palette col).card) ≤ ang n (palette col).card 0 (x q).1 1 := by rw [hA]; nlinarith
  have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := ang n (palette col).card 0 (x q).1 1) (y := ang n (palette col).card 0 (x q).1 k) (by linarith [Real.pi_pos]) (by rw [hN]; exact hlt.le) (by linarith)
  have h2 : 0 ≤ Real.sin (ang n (palette col).card 0 (x q).1 1 - Real.pi / (n * (palette col).card)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rw [← hN] at hlt; linarith [Real.pi_pos])
  have h3 : p.2 = V - Real.sin (ang n (palette col).card 0 (x q).1 k) / 3 := by rw [hp, hsig V, hN]
  unfold cost
  rw [h3]; linarith

/-! ## The toll of a paid follower -/

/-- **The toll** of the follower `j`: the price of the rank after its own; for the last rank, that of the first one. -/
def toll (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (j : Fin n) : ℝ :=
  cost n (palette col).card (((e j : ℕ) : ℝ) - half n) (if rr col j < (palette col).card then rr col j + 1 else 1)

theorem toll_eq (C : Fix col x y e l) (hj : j ≠ l) : toll col e j = cost n (palette col).card (x j).1 (if rr col j < (palette col).card then rr col j + 1 else 1) := by
  unfold toll; rw [col_at C.hc (C.inn hj)]

theorem toll_rank (col : Fin n → Fin m) (j : Fin n) : 1 ≤ (if rr col j < (palette col).card then rr col j + 1 else 1) ∧ (if rr col j < (palette col).card then rr col j + 1 else 1) ≤ (palette col).card := by
  have h1 := rk_pos (mem_palette col j)
  have h2 := rk_le (palette col) (col j)
  split_ifs <;> omega

theorem toll_pos (C : Fix col x y e l) (hj : j ≠ l) : 0 < toll col e j := by
  rw [toll_eq C hj]; exact cost_pos C.ho (C.onc hj) (C.fol hj) (toll_rank col j).1 (toll_rank col j).2

theorem toll_first (C : Fix col x y e l) (hj : j ≠ l) : toll col e j ≤ cost n (palette col).card (x j).1 1 := by
  rw [toll_eq C hj]; exact cost_anti C hj le_rfl (toll_rank col j).1 (toll_rank col j).2

theorem wt_toll (C : Fix col x y e l) (hj : j ≠ l) : wt n (palette col).card e j ≤ toll col e j := by
  rw [toll_eq C hj, wt_eq C hj]; exact cost_last C.ho (C.onc hj) (C.fol hj) (toll_rank col j).1 (toll_rank col j).2

/-- **The pin property** of a team: if the paid followers are nested and their tolls are together at most `1/10`, then besides any two followers one is not paid. -/
def Pins (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (l : Fin n) : Prop :=
  ∀ x y, Fix col x y e l → ∀ P : Finset (Fin n), l ∉ P → Nest x l P → ∑ j ∈ P, toll col e j ≤ 1 / 10 → ∀ i q, ∃ j, j ≠ l ∧ j ≠ i ∧ j ≠ q ∧ j ∉ P

end calls

/-! ## The ledger -/

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {p z : ℝ × ℝ} {ρ V Ξ t δ : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- What makes a complete break settled, for any number of colours (`SevenOddWrongCalls.Bk` has the number `7` of three colours). -/
def Brake {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop := |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨
  ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 1 / 10) ∨ (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ ρ - 2 * (palette col).card - 2)

/-- **The ledger**, for any number of colours.  `ρ` is the height of the row, `V` the level, `P` the followers that have paid their toll, `q` the follower that is called now, for the rank `k`, or the leader if there is none.  As
`SevenOddCount.Acct`, but a paid follower has paid its `toll` and not only the least price, the paid followers are nested, and a follower that is called again pays nothing before the leader goes on. -/
structure Ledger {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) (q : Fin n) (k : ℕ) : Prop where
  lv : ρ - 1 / 10 ≤ V
  pay : V + ∑ j ∈ P, toll col e j ≤ ρ
  nl : l ∉ P
  ne : Nest x l P
  fo : ∀ j, j ≠ l → V - (palette col).card - 1 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ V
  gd : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y V j
  xl : (x l).2 ≤ ρ ∧ (y l).2 ≤ ρ
  hh : |(x l).1| < 2 / 5 → (V - 1 / 3 ≤ (x l).2 ∧ V - 1 / 3 ≤ (y l).2) ∨ ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2
  bk : Brake col x y l ρ
  ld : (q = l ∧ Free col x y l ρ V P) ∨ (q ≠ l ∧ Pend col x y l V P q k)

namespace Ledger

variable (I : Ledger col x y e l ρ V P q k) (C : Fix col x y e l) (H : Pins col e l)
include I C

theorem top : V ≤ ρ := by
  have := Finset.sum_nonneg fun j (hj : j ∈ P) => (toll_pos C (fun h => I.nl (h ▸ hj) : j ≠ l)).le
  linarith [I.pay]

/-- **A new paid follower keeps the nesting** (as `SevenOddCount.Acct.nest`): nobody but `i` has a low target without being paid. -/
theorem nest_pay (hq : q ≠ l) (high : ∀ j, j ≠ l → j ≠ i → j ∉ insert q P → ρ - 1 / 10 ≤ (y j).2) : Nest x l (insert q P) := by
  intro c hc j j' j1 j2 hne h1 h2
  rcases Finset.mem_insert.1 hc with rfl | hc
  · obtain ⟨-, -, -, -, -, -, hn⟩ := I.ld.resolve_left fun h => hq h.1
    have key : ∀ j, j ≠ l → |(x j).1| < |(x c).1| → j ∉ insert c P → j = i := fun j j1 h1 j3 => by
      by_contra hji
      obtain ⟨d1, d2⟩ := (hn j j1 h1).resolve_left fun h => j3 (Finset.mem_insert_of_mem h)
      have := high j j1 hji j3
      rw [d1, d2, row_eq] at this
      linarith [rr_one col j, I.top C]
    by_contra hc
    push Not at hc
    exact hne ((key j j1 h1 hc.1).trans (key j' j2 h2 hc.2).symm)
  · exact (I.ne c hc j j' j1 j2 hne h1 h2).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem

/-- The sum of the tolls with a new paid follower. -/
theorem sum_pay (hq : q ≠ l) (hc : Ξ + toll col e q ≤ V) : Ξ + ∑ j ∈ insert q P, toll col e j ≤ ρ := by
  have hp := I.pay
  by_cases hP : q ∈ P
  · rw [Finset.insert_eq_of_mem hP]; linarith [toll_pos C hq]
  · rw [Finset.sum_insert hP]; linarith

include H

/-- **A pin**: besides any follower and the called one there is one that rests or has an old target. -/
theorem pin (i : Fin n) : ∃ j, j ≠ l ∧ j ≠ i ∧ j ≠ q ∧ j ∉ P := H x y C P I.nl I.ne (by linarith [I.pay, I.lv]) i q

/-- **The level of a call or of a good view** is between `ρ - 1/10` and the present level, and it is the present one if some follower rests on its row for this. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (h3 : |(x l).1| < 2 / 5) :
    ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V ∧ ∀ j, j ≠ l → j ≠ i → Dn col x y V j → Ξ = V := by
  obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C H i
  have hr := rr_one col j
  have hv := I.top C
  have hx := I.xl.1
  have hl := I.lv
  have key : ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V := by
    obtain ⟨-, f2, f3⟩ := I.fo j j1
    rcases I.gd j j1 j3 j4 with h | ⟨h, h'⟩
    · rcases hG j j1 j2 with g | g
      · exact ⟨by linarith, by linarith⟩
      · rw [row_eq] at g; linarith
    · have hh := (I.hh h3).resolve_right fun h5 => by have := h5 j j1 j3 j4; rw [h, h', row_eq] at this; linarith
      rcases hG j j1 j2 with g | g
      · rw [h', row_eq] at g; linarith [hh.1]
      · rw [h', row_eq, row_eq] at g; exact ⟨by linarith, by linarith⟩
  refine ⟨key.1, key.2, fun j j1 j2 ⟨_, h'⟩ => ?_⟩
  have hr := rr_one col j
  rcases hG j j1 j2 with g | g
  · rw [h', row_eq] at g; linarith [key.1]
  · rw [h', row_eq, row_eq] at g; linarith

/-- **A call is paid.**  `q` was called, and the next call (of `i`) or the next good view has a level lower by the toll of `q`: `q` goes to the paid followers. -/
theorem paid (hq : q ≠ l) (hc : Ξ + toll col e q ≤ V) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (h3 : |(x l).1| < 2 / 5) :
    Ξ + ∑ j ∈ insert q P, toll col e j ≤ ρ ∧ Nest x l (insert q P) ∧ ∀ j, j ≠ l → j ≠ i → j ∉ insert q P → ρ - 1 / 10 ≤ (y j).2 := by
  obtain ⟨-, -, hd⟩ := I.level C H hG h1 h2 h3
  have hlt : Ξ < V := by linarith [toll_pos C hq]
  have high : ∀ j, j ≠ l → j ≠ i → j ∉ insert q P → ρ - 1 / 10 ≤ (y j).2 := fun j j1 j2 j3 => by
    have hj := fun h => j3 (Finset.mem_insert.2 h)
    exact (I.gd j j1 (fun h => hj (.inl h)) fun h => hj (.inr h)).resolve_right fun h => hlt.ne (hd j j1 j2 h)
  exact ⟨I.sum_pay C hq hc, I.nest_pay C hq high, high⟩

omit H

theorem sides : 0 ≤ (x l).1 * (y l).1 ∧ (2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|) := by
  rcases I.ld with ⟨-, ⟨-, h⟩ | ⟨g, hg, t, t', t0, t1, t0', -, h1, h2, -⟩ | ⟨h, -⟩ | ⟨h1, h2, -⟩⟩ | ⟨-, -, -, -, h, -⟩
  · exact ⟨h.side.le, h.far⟩
  · refine ⟨?_, fun h => by linarith [(C.ray hg t0 t1 h1).2.2.2]⟩
    have e1 : (x l).1 = t * (signalFor col x 0 V g).1 := by rw [h1]; unfold onWay; simp only; ring
    have e2 : (y l).1 = t' * (signalFor col x 0 V g).1 := by rw [h2]; unfold onWay; simp only; ring
    rw [e1, e2]; have := mul_nonneg (mul_nonneg t0 t0') (sq_nonneg (signalFor col x 0 V g).1); nlinarith
  · exact ⟨by rw [h, zero_mul], fun h' => by rw [h, abs_zero] at h'; norm_num at h'⟩
  · exact ⟨h2, fun h => absurd h (not_le.2 h1)⟩
  · exact ⟨h.side.le, h.far⟩

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have hy := (I.sides C).2 h1.ge
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ ρ - 2 * (palette col).card - 2 := by
    rcases I.bk (.inl h1.le) with h' | ⟨-, j, hj, h'⟩ | ⟨h', -, h''⟩
    · exact absurd hy (not_le.2 h')
    · have := h3 j (C.inn hj); linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have κ0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have := (I.fo f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1
  linarith [key.2, I.lv]

/-- **A move keeps the account.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Ledger col x' y e l ρ V P q k := by
  have dn : ∀ {j}, Dn col x y V j → Dn col x' y V j := fun {j} ⟨h1, h3⟩ => by
    have hx := h.fix h1
    exact ⟨by rw [hx]; exact h1, by rw [hx]; exact h3⟩
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  obtain ⟨sd, fa⟩ := I.sides C
  have lt : |(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 := fun hx => by
    by_contra hc
    have hc := not_lt.1 hc
    have hy := fa hc
    have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hc; norm_num at hc
    have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hy; norm_num at hy
    rw [e1, (mix_abs (lt_of_le_of_ne sd (mul_ne_zero p1 p2).symm) b0 b1).1] at hx
    nlinarith [mul_nonneg b0 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hc)]
  refine ⟨I.lv, I.pay, I.nl, Nest.move I.ne C C' I.nl, fun j hj => ?_, fun j j1 j2 j3 => (I.gd j j1 j2 j3).imp_right dn, ⟨h.le I.xl.1 I.xl.2, I.xl.2⟩,
    fun hx => (I.hh (lt hx)).imp_left fun h' => ⟨h.ge h'.1 h'.2, h'.2⟩, fun hx => ?_, ?_⟩
  · obtain ⟨f1, f2, f3⟩ := I.fo j hj
    exact ⟨f1, h.ge f2 le_rfl, h.le f3 (f2.trans f3)⟩
  · have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n1; linarith
      have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n2; linarith
      rw [e1, (mix_abs (lt_of_le_of_ne sd (mul_ne_zero p1 p2).symm) b0 b1).1] at hx
      rcases b0.eq_or_lt with h' | h'
      · rw [← h'] at hx; linarith
      · nlinarith
    have heq : (y l).2 = (x l).2 → (y l).2 = (x' l).2 := fun h' => by rw [e2, h']; ring
    rcases I.bk hx' with h1 | ⟨h1, j, hj, h3⟩ | ⟨h1, h3, h4⟩
    · exact .inl h1
    · refine .inr (.inl ⟨heq h1, j, hj, ?_⟩)
      rw [← heq h1, h1]
      exact lt_of_le_of_lt (h.le le_rfl (I.fo j hj).2.1) h3
    · exact .inr (.inr ⟨h1, heq h3, by rw [← heq h3, h3]; exact h4⟩)
  have out : (x l).1 ≠ 0 → Out (x l) (y l) (fun _ : Fin n => False) x → (x' l).1 ≠ 0 ∧ Out (x' l) (y l) (fun _ : Fin n => False) x' := fun h0 h1 => by
    have hm := h1.move b0 b1
    rw [← hβ] at hm
    exact ⟨fun h' => by have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim⟩
  have hs : ∀ {g}, g ≠ l → signalFor col x' 0 V g = signalFor col x 0 V g := fun {g} hg => by unfold signalFor; rw [C.same C' hg]
  rcases I.ld with ⟨hq, h1⟩ | ⟨hq, k1, k2, ⟨p, hp, hF⟩, ho, hy, hn⟩
  · refine .inl ⟨hq, ?_⟩
    rcases h1 with ⟨h0, h1⟩ | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h0, h1, h3⟩ | ⟨h1, h3, h4, h5, h6⟩
    · exact .inl (out h0 h1)
    · refine .inr (.inl ⟨g, hg, t + β * (t' - t), t', ?_, ?_, t0', t1', ?_, ?_, fun ht => ?_⟩)
      · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
      · rw [hs hg, hβ, ← way_ray, ← h1, ← h3]
      · rw [hs hg]; exact h3
      · rcases t1.lt_or_eq with ht1 | ht1
        · left
          rcases b1.lt_or_eq with hb | hb
          · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
          · rw [hb] at ht; linarith
        · exact (h4 ht1).imp_right fun h5 => h.le h5 ((I.fo g hg).2.1.trans h5)
    · by_cases h0' : (x' l).1 = 0
      · refine .inr (.inr (.inl ⟨h0', by rw [e2]; nlinarith, h3.imp_right fun h3 => ?_⟩))
        rw [e2, h3]; ring
      · have h3 : (y l).2 = (x l).2 := h3.resolve_left fun h3 => h0' (by rw [e1, h0, h3]; ring)
        exact .inl ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 h3 (by rw [← hβ]; exact h0')⟩
    · have a1 : (x' l).1 * (y l).1 = (1 - β) * ((x l).1 * (y l).1) + β * (y l).1 ^ 2 := by rw [e1]; ring
      have a2 : |(y l).1| ≤ |(x' l).1| ∧ |(x' l).1| ≤ |(x l).1| := by
        by_cases hy0 : (y l).1 = 0
        · refine ⟨by rw [hy0, abs_zero]; exact abs_nonneg _, ?_⟩
          rw [e1, hy0, show (x l).1 + β * (0 - (x l).1) = (1 - β) * (x l).1 from by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
          nlinarith [abs_nonneg (x l).1]
        · have hx0 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at h4; exact hy0 (abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _)))
          rw [e1, (mix_abs (lt_of_le_of_ne sd (mul_ne_zero hx0 hy0).symm) b0 b1).1]
          constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h4)]
      refine .inr (.inr (.inr ⟨a2.2.trans_lt h1, by rw [a1]; exact add_nonneg (mul_nonneg (sub_nonneg.2 b1) h3) (mul_nonneg b0 (sq_nonneg _)), a2.1, fun j hj => ?_, h6⟩))
      obtain ⟨g1, g2⟩ := h5 j hj
      have := h.le le_rfl (I.fo j hj).2.1
      exact ⟨this.trans (h.ge g1 g2), this.trans g2⟩
  · refine .inr ⟨hq, k1, k2, ⟨p, by rw [C.same C' hq]; exact hp, ?_⟩, ?_, hy, fun j j1 j2 => (hn j j1 (by rwa [C.same C' j1, C.same C' hq] at j2)).imp_right dn⟩
    · have hw := SevenOddHeld.out_step (x := x) ho b0 b1
      rw [← hβ] at hw
      refine ⟨?_, fun hx => ?_⟩
      · have a1 := hF.1
        have a2 := hw.side
        exact same_side a1 a2
      · obtain ⟨w1, w2, -⟩ := hw.near (lt hx)
        obtain ⟨f1, f2⟩ := hF.2 (lt hx)
        exact ⟨f1.trans w1, w2.trans f2⟩
    · exact (out (fun h' => by have := ho.side; rw [h', zero_mul] at this; exact lt_irrefl _ this) ho).2

/-- **The account with a new call.** -/
theorem of_call {P' : Finset (Fin n)} {k' : ℕ} (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card) (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k')
    (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hN : ∀ j, j ≠ l → |(x j).1| < |(x i).1| → (x j).2 = rowOf col Ξ j) (r1 : (x i).2 ≤ Ξ) (r2 : row Ξ k' ≤ (y' i).2) (r3 : (y' i).2 ≤ (x i).2)
    (hv : ρ - 1 / 10 ≤ Ξ) (hV : Ξ ≤ V) (hp : Ξ + ∑ j ∈ P', toll col e j ≤ ρ) (hl : l ∉ P') (hN' : Nest x l P')
    (ho : ∀ j, j ≠ l → j ≠ i → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) (hh : Ξ - 1 / 3 ≤ (y l).2 ∨ ∀ j, j ≠ l → j ≠ i → j ∉ P' → ρ - 1 / 10 ≤ (y j).2)
    (hO : Out (x l) (y l) (fun _ : Fin n => False) x) : Ledger col x y' e l ρ Ξ P' i k' := by
  have hyl : y' l = y l := hy l hi.symm
  have hr := rr_one col
  have hk : (k' : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have hG' : ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ Ξ := fun j j1 j2 => by
    rcases hG j j1 j2 with h | h
    · exact h.le
    · rw [h, row_eq]; linarith [hr j]
  have dn : ∀ {j}, j ≠ i → Dn col x y Ξ j → Dn col x y' Ξ j := fun {j} j1 h => by unfold Dn at h ⊢; rw [hy j j1]; exact h
  have hρ : Ξ ≤ ρ := by linarith [I.top C]
  obtain ⟨-, -, h3, h4, -⟩ := C.facts hi k1 k2 hs
  unfold row at r2
  refine ⟨hv, hp, hl, hN', fun j hj => ?_, fun j j1 j2 j3 => ?_, by rw [hyl]; exact I.xl, fun _ => ?_, by unfold Brake; rw [hyl]; exact I.bk,
    .inr ⟨hi, k1, k2, ⟨_, hs, Fl.self h4⟩, by rw [hyl]; exact hO, by linarith, fun j j1 j2 => ?_⟩⟩
  · by_cases hj' : j = i
    · rw [hj']; exact ⟨by linarith, r3, r1⟩
    · rw [hy j hj']
      exact ⟨by linarith [(I.fo j hj).1], (I.fo j hj).2.1, hG' j hj hj'⟩
  · rw [hy j j2]; exact (ho j j1 j2 j3).imp_right fun h => by have := dn j2 h; exact this
  · rcases hh with h | h
    · exact .inl ⟨h3.le, by rw [hyl]; exact h⟩
    · exact .inr fun j j1 j2 j3 => by rw [hy j j2]; exact h j j1 j2 j3
  · have hj : j ≠ i := fun h => by rw [h] at j2; exact lt_irrefl _ j2
    by_contra hc
    push Not at hc
    rcases ho j j1 hj hc.1 with h | h
    · have a1 := hN j j1 j2
      rw [row_eq] at a1
      linarith [hr j, (I.fo j j1).2.1]
    · exact hc.2 (dn hj h)

include H

/-- **A follower looks**: the final phase, or the ledger goes on. -/
theorem foll_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) :
    LastPhase col x l ∨ ∃ V' P' q' k', Ledger col x y' e l ρ V' P' q' k' := by
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    exact .inr ⟨V, P, q, k, by rw [this]; exact I⟩
  by_cases h0 : (x l).1 = 0
  · rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h0, i, M, h⟩
    · exact absurd h0 h
  refine .inr ?_
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨Ξ, k', k1, k2, hs, hG, hN, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hi hL hz
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, v3⟩ := I.level C H hG f3.le f2.le hlt
  have hdn : ∀ {j}, Ξ = V → Dn col x y V j → Dn col x y Ξ j := fun {j} h h' => by rw [h]; exact h'
  -- the call at the present level, or with a new level, without a payment
  have same : (∀ j, j ≠ l → j ≠ i → j ≠ q) → Out (x l) (y l) (fun _ : Fin n => False) x → ∃ V' P' q' k', Ledger col x y' e l ρ V' P' q' k' := fun hq hO => by
    refine ⟨Ξ, P, i, k', I.of_call C hi hy k1 k2 hs hG hN r2 z2 z3 v1 v2 (by linarith [I.pay]) I.nl I.ne (fun j j1 j2 j3 => ?_) ?_ hO⟩
    · exact (I.gd j j1 (hq j j1 j2) j3).imp_right fun h => hdn (v3 j j1 j2 h) h
    · rcases I.hh hlt with h | h
      · exact .inl (by linarith [h.2])
      · exact .inr fun j j1 j2 j3 => h j j1 (hq j j1 j2) j3
  rcases I.ld with ⟨rfl, L⟩ | ⟨hq, L⟩
  · refine same (fun j j1 _ => j1) ?_
    rcases L with ⟨-, h⟩ | ⟨g, hg, t, t', t0, t1, -, -, h1, h3, h4⟩ | ⟨h, -⟩ | ⟨-, -, -, h5, h6⟩
    · exact h
    · obtain ⟨g1, -, g3, -⟩ := C.ray hg t0 t1 h1
      obtain ⟨ht, hV⟩ := on_ring t0 t1 g1 f1 f2 v2
      rw [ht, onWay_one] at h1
      obtain ⟨rfl, hk⟩ := C.dec hi hg k1 k2 (rk_pos (mem_palette col g)) (rk_le _ _) hs h1
      rcases h4 ht with h4 | h4
      · rw [h4, onWay_one, ← h1] at h3
        rw [h3]; exact Out.self h0
      · exfalso
        have hr : (x i).2 ≤ row Ξ k' := by rw [hk, hV]; exact h4
        have : (y' i).2 = (x i).2 := le_antisymm z3 (hr.trans z2)
        exact hz (Prod.ext z1 this)
    · exact absurd h h0
    · exfalso
      obtain ⟨j, j1, j2, -, j4⟩ := I.pin C H i
      have hr := rr_one col j
      rcases hG j j1 j2 with g | g
      · linarith [(h5 j j1).1]
      · rw [row_eq] at g
        linarith [h6 j j1 j4, (I.fo j j1).2.1, I.top C]
  · obtain ⟨m1, m2, ⟨p, hp, hF⟩, hO, -, -⟩ := L
    by_cases hiq : i = q
    · -- the called follower is called again: nothing is paid
      exact same (fun j _ j2 h => j2 (h.trans hiq.symm)) hO
    have hc := owes_other C hq hi m1 m2 k1 k2 hp hF zero_le_one le_rfl (by rw [onWay_one]; exact hs) hiq
    obtain ⟨w2, w3, w5⟩ := I.paid C H hq (by linarith [toll_first C hq]) hG f3.le f2.le hlt
    refine ⟨Ξ, insert q P, i, k', I.of_call C hi hy k1 k2 hs hG hN r2 z2 z3 v1 v2 w2 (fun h => ?_) w3 (fun j j1 j2 j3 => .inl (w5 j j1 j2 j3)) (.inr w5) hO⟩
    rcases Finset.mem_insert.1 h with h | h
    · exact hq h.symm
    · exact I.nl h

omit H in
/-- **The account with a good view.** -/
theorem of_view {P' : Finset (Fin n)} {g : Fin n} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t') (h3 : t = 1 → (x g).2 = rowOf col Ξ g)
    (hv : ρ - 1 / 10 ≤ Ξ) (hV : Ξ ≤ V) (hp : Ξ + ∑ j ∈ P', toll col e j ≤ ρ) (hl : l ∉ P') (hN' : Nest x l P')
    (ho : ∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) : Ledger col x y' e l ρ Ξ P' l 0 := by
  have hr := rr_one col
  have hρ := I.top C
  obtain ⟨-, a1, a2, -⟩ := C.ray hg t0 t1 h1
  obtain ⟨-, b1, b2, b3⟩ := C.ray hg t0' t1' h2
  refine ⟨hv, hp, hl, hN', fun j hj => ?_, fun j j1 _ j3 => ?_, ⟨by linarith, by linarith⟩, fun _ => .inl ⟨a1, b1⟩, fun _ => .inl (by linarith),
    .inl ⟨rfl, .inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, fun h => .inr (h3 h).le⟩)⟩⟩
  · rw [hy j hj]
    refine ⟨by linarith [(I.fo j hj).1], (I.fo j hj).2.1, ?_⟩
    rcases hG j hj with h | h
    · exact h.le
    · rw [h, row_eq]; linarith [hr j]
  · have := ho j j1 j3
    unfold Dn at this ⊢; rw [hy j j1]; exact this

/-- **A good view under `Ξ`**: no call is pending under the new level, and the call before is paid if it was not the right one. -/
theorem good_step {g : Fin n} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t') (h3 : t = 1 → (x g).2 = rowOf col Ξ g) :
    ∃ P', Ledger col x y' e l ρ Ξ P' l 0 := by
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg t0 t1 h1
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hG j h
  obtain ⟨v1, v2, v3⟩ := I.level C H hG' a1 a2 hlt
  have hdn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y Ξ j := fun {j} j1 h' => by rw [v3 j j1 j1 h']; exact h'
  have same : (∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) → ∃ P', Ledger col x y' e l ρ Ξ P' l 0 := fun h =>
     ⟨P, I.of_view C hy hg hG t0 t1 t0' t1' h1 h2 h3 v1 v2 (by linarith [I.pay]) I.nl I.ne h⟩
  rcases I.ld with ⟨rfl, -⟩ | ⟨hq, L⟩
  · exact same fun j j1 j3 => (I.gd j j1 j1 j3).imp_right (hdn j1)
  obtain ⟨m1, m2, ⟨p, hp, hF⟩, -, hyq, -⟩ := L
  have pay : Ξ + toll col e q ≤ V → ∃ P', Ledger col x y' e l ρ Ξ P' l 0 := fun hc => by
    obtain ⟨w2, w3, w5⟩ := I.paid C H hq hc hG' a1 a2 hlt
    refine ⟨insert q P, I.of_view C hy hg hG t0 t1 t0' t1' h1 h2 h3 v1 v2 w2 (fun h => ?_) w3 fun j j1 j3 => .inl (w5 j j1 j1 j3)⟩
    rcases Finset.mem_insert.1 h with h | h
    · exact hq h.symm
    · exact I.nl h
  have r1 := rk_pos (mem_palette col g)
  have r2 := rk_le (palette col) (col g)
  by_cases hgq : g = q
  · subst hgq
    rcases owes_own C hq m1 m2 r1 r2 hp hF t0 t1 h1 with ⟨hk, hc⟩ | ⟨hk, ht⟩
    · refine pay ?_
      rw [toll_eq C hq, ite_eq_left (show rr col g < (palette col).card from hk.trans_le m2)]
      exact hc
    · have xg := h3 ht
      have hk : (k : ℝ) = rr col g := by exact_mod_cast hk.symm
      have hf := I.fo g hq
      have hV : Ξ = V := le_antisymm v2 (by rw [xg, row_eq] at hf; linarith [hf.2.1])
      refine same fun j j1 j3 => ?_
      by_cases hj : j = g
      · right
        subst hj
        refine ⟨Prod.ext (C.yx j1) (le_antisymm hf.2.1 ?_), xg⟩
        rw [xg, row_eq]; linarith
      · exact (I.gd j j1 hj j3).imp_right (hdn j1)
  · exact pay (by linarith [owes_other C hq hg m1 m2 r1 r2 hp hF t0 t1 h1 hgq, toll_first C hq])

/-- **The leader looks**: the final phase, or the ledger goes on.  A homecoming with a pending call pays for this call. -/
theorem lead_step (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) :
    LastPhase col x l ∨ ∃ V' P' q' k', Ledger col x y' e l ρ V' P' q' k' := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    exact .inr ⟨V, P, q, k, by rw [this]; exact I⟩
  have hr := rr_one col
  have hρ := I.top C
  have hlv := I.lv
  have dn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y' V j := fun {j} j1 h => by unfold Dn at h ⊢; rw [hy j j1]; exact h
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H₀, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · -- a homecoming
    have hlt : |(x l).1| < 2 / 5 := by
      refine lt_of_le_of_ne h2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact h, rfl⟩
      · rw [h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), h3, h]; linarith
    have old : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2 := fun j j1 j2 j3 => (I.gd j j1 j2 j3).resolve_right fun ⟨g1, g2⟩ => by
      have a1 := h1 j j1
      rw [g2, row_eq] at a1
      rcases I.hh hlt with h | h
      · linarith [h.1, hr j]
      · have := h j j1 j2 j3
        rw [g1, g2, row_eq] at this; linarith [hr j]
    obtain ⟨j, j1, -, j3, j4⟩ := I.pin C H l
    have hH : ρ - 1 / 10 ≤ H₀ := by rw [← h1 j j1]; exact (old j j1 j3 j4).trans (I.fo j j1).2.1
    refine .inr ?_
    rcases I.ld with ⟨rfl, -⟩ | ⟨hq, m1, m2, ⟨p, hp, hF⟩, -⟩
    · obtain ⟨β, b0, b1, hβ⟩ := home_turn C hT h0 h1 h2 h3
      have e1 : (y' q).1 = (1 - β) * (x q).1 := by rw [hβ]; unfold partWay; simp only; ring
      have e2 : (y' q).2 = H₀ + (1 - β) * (|(x q).1| / 4) := by rw [hβ]; unfold partWay; simp only; rw [h3]; ring
      have a0 := abs_nonneg (x q).1
      have e3 : |(y' q).1| ≤ |(x q).1| := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]; exact mul_le_of_le_one_left a0 (by linarith)
      have e4 : 0 ≤ (1 - β) * (|(x q).1| / 4) := mul_nonneg (sub_nonneg.2 b1) (by linarith)
      have e6 : (1 - β) * (|(x q).1| / 4) ≤ |(x q).1| / 4 := mul_le_of_le_one_left (by linarith) (by linarith)
      have e5 : (y' q).2 ≤ (x q).2 := by rw [e2, h3]; linarith
      have old' : ∀ j, j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y' j).2 := fun j j1 j3 => by rw [hy j j1]; exact old j j1 j1 j3
      refine ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.ne, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 _ j3 => .inl (old' j j1 j3),
        ⟨I.xl.1, e5.trans I.xl.1⟩, fun _ => .inr fun j j1 _ j3 => old' j j1 j3, fun _ => .inl (e3.trans_lt hlt),
        .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩⟩⟩
      · rw [e1, show (x q).1 * ((1 - β) * (x q).1) = (1 - β) * (x q).1 ^ 2 from by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
      · rw [h1 j hj, e2, h3]; constructor <;> linarith
    · -- the homecoming pays for the pending call
      obtain ⟨f1, f2⟩ := hF.2 hlt
      have hc : H₀ + toll col e q ≤ V := by linarith [home_owes C hq m1 m2 hp, toll_first C hq, abs_nonneg (x l).1]
      have w0 := toll_pos C hq
      obtain ⟨β, b0, b1, hβ⟩ := home_turn C hT h0 h1 h2 h3
      have e1 : (y' l).1 = (1 - β) * (x l).1 := by rw [hβ]; unfold partWay; simp only; ring
      have e2 : (y' l).2 = H₀ + (1 - β) * (|(x l).1| / 4) := by rw [hβ]; unfold partWay; simp only; rw [h3]; ring
      have a0 := abs_nonneg (x l).1
      have e3 : |(y' l).1| ≤ |(x l).1| := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]; exact mul_le_of_le_one_left a0 (by linarith)
      have e4 : 0 ≤ (1 - β) * (|(x l).1| / 4) := mul_nonneg (sub_nonneg.2 b1) (by linarith)
      have e6 : (1 - β) * (|(x l).1| / 4) ≤ |(x l).1| / 4 := mul_le_of_le_one_left (by linarith) (by linarith)
      have e5 : (y' l).2 ≤ (x l).2 := by rw [e2, h3]; linarith
      have old' : ∀ j, j ≠ l → j ∉ insert q P → ρ - 1 / 10 ≤ (y' j).2 := fun j j1 j3 => by
        rw [hy j j1]; exact old j j1 (fun h => j3 (Finset.mem_insert.2 (.inl h))) fun h => j3 (Finset.mem_insert_of_mem h)
      have high : ∀ j, j ≠ l → j ≠ l → j ∉ insert q P → ρ - 1 / 10 ≤ (y j).2 := fun j j1 _ j3 => by rw [← hy j j1]; exact old' j j1 j3
      refine ⟨H₀, insert q P, l, 0, ⟨hH, I.sum_pay C hq hc, fun h => ?_, I.nest_pay C hq high, fun j hj => ?_, fun j j1 _ j3 => .inl (old' j j1 j3),
        ⟨I.xl.1, e5.trans I.xl.1⟩, fun _ => .inr fun j j1 _ j3 => old' j j1 j3, fun _ => .inl (e3.trans_lt hlt),
        .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩⟩⟩
      · rcases Finset.mem_insert.1 h with h | h
        · exact hq h.symm
        · exact I.nl h
      · obtain ⟨g1, g2, -⟩ := I.fo j hj
        rw [hy j hj]
        exact ⟨by linarith, g2, (h1 j hj).le⟩
      · rw [e1, show (x l).1 * ((1 - β) * (x l).1) = (1 - β) * (x l).1 ^ 2 from by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
      · rw [h1 j hj, e2, h3]; constructor <;> linarith
  · -- a break
    refine .inr ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.ne, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 j2 j3 => ?_, ⟨I.xl.1, K.le.trans I.xl.1⟩, fun hx => ?_,
      fun hx => ?_, ?_⟩⟩
    · have := I.gd j j1 j2 j3
      unfold Dn at this ⊢; rw [hy j j1]; exact this
    · by_cases hc : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2
      · exact .inr fun j j1 j2 j3 => by rw [hy j j1]; exact hc j j1 j2 j3
      · left
        obtain ⟨h, -⟩ := (I.hh hx).resolve_right hc
        push Not at hc
        obtain ⟨j, j1, j2, j3, j4⟩ := hc
        have hd := ((I.gd j j1 j2 j3).resolve_left (not_le.2 j4)).2
        rw [row_eq] at hd
        have : (y' l).2 = (x l).2 := le_antisymm K.le (not_lt.1 fun h' => by linarith [K.dn hx h' j j1, hr j])
        exact ⟨h, by rw [this]; exact h⟩
    · rcases K.bk hx with h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨j, j1, -⟩ := I.pin C H l
        have h3 := h3 j j1
        exact .inr (.inr ⟨h1, h2, by linarith [(I.fo j j1).2.2]⟩)
    · have out : (x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x := fun h0 => (K.out h0).mono fun j hj => hj.elim
      rcases I.ld with ⟨hq, -⟩ | ⟨hq, m1, m2, ⟨p, hp, hF⟩, -, hyq, hn⟩
      · refine .inl ⟨hq, ?_⟩
        by_cases h0 : (x l).1 = 0
        · exact .inr (.inr (.inl ⟨h0, K.le, K.mid h0⟩))
        · exact .inl ⟨h0, out h0⟩
      · exact .inr ⟨hq, m1, m2, ⟨p, hp, hF⟩, out fun h => (by have := hF.1; rw [h, mul_zero] at this; exact lt_irrefl _ this), by rw [hy q hq]; exact hyq,
          fun j j1 j2 => (hn j j1 j2).imp_right (dn j1)⟩
  -- a good view
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, g, hg, hG, t, t', t0, t1, t0', t1', b1, b2, b3⟩ := serve C h0 hS hSd hz
    obtain ⟨P', h⟩ := I.good_step C H hy hg hG t0 t1 t0' t1' b1 b2 b3
    exact .inr ⟨Ξ, P', l, 0, h⟩
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨-, hSd'⟩ := hSd.resolve_left hz
  rcases hSd' with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hx : x l = onWay 0 (x l).2 (signalFor col x 0 (x l).2 f) 0 := by rw [onWay_zero]; exact Prod.ext h0 rfl
    obtain ⟨P', h⟩ := I.good_step C H hy hf hG le_rfl zero_le_one b0 b1 hx h3 fun h => absurd h zero_ne_one
    exact .inr ⟨_, P', l, 0, h⟩
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

end Ledger

/-- **The start of the ledger**: the leader rests on the row, nearer than `2/5` to the middle, and the followers have their old targets. -/
theorem Ledger.start (hyl : y l = x l) (h1 : |(x l).1| < 2 / 5) (h2 : (x l).2 = ρ) (df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ ρ)
    (κ1 : 1 ≤ (palette col).card) : Ledger col x y e l ρ ρ ∅ l 0 := by
  have κ1 : (1 : ℝ) ≤ (palette col).card := by exact_mod_cast κ1
  refine ⟨by linarith, by simp, by simp, fun c hc => absurd hc (Finset.notMem_empty _), fun j hj => ⟨by linarith [df j hj], (df j hj).2⟩, fun j hj _ _ => .inl (df j hj).1,
    by rw [hyl, h2]; exact ⟨le_rfl, le_rfl⟩, fun _ => .inl (by rw [hyl, h2]; constructor <;> linarith), fun _ => .inl (by rw [hyl]; exact h1), .inl ⟨rfl, ?_⟩⟩
  by_cases h0 : (x l).1 = 0
  · exact .inr (.inr (.inl ⟨h0, by rw [hyl], .inr (by rw [hyl])⟩))
  · exact .inl ⟨h0, by rw [hyl]; exact Out.self h0⟩

end state

/-! ## Every run after an `Entry` -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Ξ : ℝ} {l : Fin w.1.n} {s t₀ t : ℕ}

/-- **The ledger holds along every run after an `Entry`**, for every team with the pin property, from the time `t₀` of `Dropped` until the run is over or in the final phase. -/
theorem ledger_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (c3 : 3 ≤ (palette w.1.col).card) (H : ∀ e l, Pins w.1.col e l) (hEn : Entry r α c s)
    (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧
      (Ended r α c l t₀ t ∨ ∃ V P q k, Ledger w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k) := by
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three c3
  obtain ⟨hα, e, he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have fx : ∀ t ≥ s, Fix col (plc r α c t) (tgt r α c t) e l := fun t t1 =>
    ⟨ho, hn, h2, hw.2.2, fun j => ((sy t t1).2 j).1, fun j => ((sy t t1).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (sy t t1) hl⟩
  refine ⟨e, fun t ht => ⟨fx t (hs.trans ht), ?_⟩⟩
  induction t, ht using Nat.le_induction with
  | base =>
    right
    have C := fx t₀ hs
    obtain ⟨D, hx⟩ := hD
    obtain ⟨hx1, hx2⟩ := hx l C.hl
    have d1 : (plc r α c t₀ l).2 = ρ := (D.lead l C.hl).1
    exact ⟨ρ, ∅, l, 0, .start hx1 hx2 d1 (fun j hj => D.foll j (C.inn hj)) (le_trans (by norm_num) c3)⟩
  | succ t ht ih =>
    rcases ih with ⟨u, u1, u2, h⟩ | ⟨V, P, q, k, I⟩
    · exact .inl ⟨u, u1, by omega, h⟩
    have C := fx t (hs.trans ht)
    have C' := fx (t + 1) (by omega)
    by_cases hW : ∃ h, WaitAt n (Finset.univ.image (plc r α c t)) h
    · exact .inl ⟨t, ht, by omega, .inl (.inr (.inl (I.settled C hW)))⟩
    have fin : LastPhase col (plc r α c t) l → Ended r α c l t₀ (t + 1) := fun h => ⟨t, ht, by omega, .inr h⟩
    rcases event hδ hr hn h2 (sy t (hs.trans ht)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
    · right
      rw [h1] at C' ⊢
      exact ⟨V, P, q, k, I.move C h3 C'⟩
    · rw [h3]
      by_cases hi : i = l
      · subst hi
        exact (I.lead_step C (H e i) hW h1 h4 hT).imp_left fin
      · exact (I.foll_look C (H e l) hW hi h1 h4 hT).imp_left fin

section corollaries

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (c3 : 3 ≤ (palette w.1.col).card) (H : ∀ e l, Pins w.1.col e l) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
  (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hE : ¬ Ended r α c l t₀ t)
include hδ hr ho hn c3 H hEn hl hs hD ht hE

/-- **The level of a signal, and a follower that fixes it.**  After `Dropped`, before the run is over or in the final phase: if the leader is at the signal point of `i` for the rank `k` under `Ξ` and all other followers are on `Ξ` or on their
rows, then `Ξ` is at most `1/10` below the row of the entry, and a follower other than `i` has an old target, at `ρ - 1/10` or higher, or rests on its row for `Ξ`. -/
theorem signal_level {i : Fin w.1.n} {k : ℕ} (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card) (hsg : plc r α c t l = sig w.1.n (palette w.1.col).card 0 Ξ (plc r α c t i).1 k)
    (hG : ∀ j, j ≠ l → j ≠ i → Gd w.1.col (plc r α c t) Ξ j) :
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) := by
  obtain ⟨e, R⟩ := ledger_run hδ hr ho hn c3 H hEn hl hs hD
  obtain ⟨C, hA⟩ := R t ht
  obtain ⟨V, P, q, k', I⟩ := hA.resolve_left hE
  obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hsg
  obtain ⟨v1, v2, v3⟩ := I.level C (H e l) hG f3.le f2.le (by linarith)
  obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C (H e l) i
  exact ⟨⟨v1, v2.trans (I.top C)⟩, j, j1, j2, (I.gd j j1 j3 j4).imp_right fun h => by rw [v3 j j1 j2 h]; exact h⟩

/-- **The level of a good view**, with a follower that fixes it besides any one follower `i`. -/
theorem view_level (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) :
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∀ i, ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) := by
  obtain ⟨e, R⟩ := ledger_run hδ hr ho hn c3 H hEn hl hs hD
  obtain ⟨C, hA⟩ := R t ht
  obtain ⟨V, P, q, k', I⟩ := hA.resolve_left hE
  obtain ⟨g, hg, ⟨u, u0, u1, hu⟩, -, -⟩ := hSr
  obtain ⟨-, b1, b2, b3⟩ := C.ray hg u0 u1 hu
  obtain ⟨v1, v2, v3⟩ := I.level C (H e l) (i := l) (fun j h _ => hG j h) b1 b2 (by linarith)
  refine ⟨⟨v1, v2.trans (I.top C)⟩, fun i => ?_⟩
  obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C (H e l) i
  exact ⟨j, j1, j2, (I.gd j j1 j3 j4).imp_right fun h => by rw [v3 j j1 j1 h]; exact h⟩

end corollaries

end run

/-! ## Which teams have the pin property -/

section pins

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {h κ : ℕ}

/-- The distance of a column from the middle one, as a number of columns. -/
def away (h c : ℕ) : ℕ := if c < h then h - c else c - h

theorem away_abs (h c : ℕ) : |((c : ℕ) : ℝ) - h| = away h c := by
  unfold away
  split_ifs with hc
  · rw [Nat.cast_sub hc.le, abs_sub_comm, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hc.le])]
  · have hc := not_lt.1 hc
    rw [Nat.cast_sub hc, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 hc])]

theorem away_of (C : Fix col x y e l) (hn : n = 2 * h + 1) (hj : j ≠ l) : |((e j : ℕ) : ℝ) - half n| = away h (e j) ∧ |(x j).1| = away h (e j) ∧ 1 ≤ away h (e j) ∧ away h (e j) ≤ h := by
  have hh : half n = h := by rw [hn]; unfold half; push_cast; ring
  have a1 : |((e j : ℕ) : ℝ) - half n| = away h (e j) := by rw [hh]; exact away_abs h _
  obtain ⟨d, d1, d2, d3, d4⟩ := dist C hj
  have : (d : ℝ) = away h (e j) := d3.symm.trans a1
  have : d = away h (e j) := by exact_mod_cast this
  exact ⟨a1, by rw [d4, this], by omega, by omega⟩

/-- A sum over all followers of a function of the distance. -/
theorem sum_away (C : Fix col x y e l) (hn : n = 2 * h + 1) (β : ℕ → ℝ) : ∑ j ∈ Finset.univ.erase l, β (away h (e j)) = 2 * ∑ d ∈ Finset.range h, β (d + 1) := by
  subst hn
  have hh : half (2 * h + 1) = h := by unfold half; push_cast; ring
  have hel : (e l : ℕ) = h := by have := lead_col C; rw [hh] at this; exact_mod_cast this
  rw [← sum_sides, ← Fin.sum_univ_eq_sum_range (fun c => if c = h then 0 else β (if c < h then h - c else c - h)), ← Equiv.sum_comp e, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), ite_eq_left hel, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.ne_of_mem_erase hj
  rw [ite_eq_right fun h' => hj (e.injective (Fin.ext (Eq.trans h' hel.symm)))]
  rfl

/-- **The pin property from a bound for the tolls** by a part `β` for the column and a part `A` for the robot.  Two followers that are not paid are not both inside the outermost columns, because the paid ones are nested. -/
theorem pins_sum (hn : n = 2 * h + 1) {β : ℕ → ℝ} {A : Fin n → ℝ} {a : ℝ} (A0 : ∀ j, 0 ≤ A j) (A1 : ∀ j, A j ≤ a) (b0 : ∀ d, 1 ≤ d → d ≤ h → 0 ≤ β d ∧ β d ≤ β 1)
    (w0 : ∀ {x y}, Fix col x y e l → ∀ j, j ≠ l → β (away h (e j)) + A j ≤ toll col e j) (S : 1 / 10 < 2 * ∑ d ∈ Finset.range h, β (d + 1) - β 1 - β h + ∑ j, A j - 3 * a) : Pins col e l := by
  intro x y C P hl N hp i q
  by_contra hno
  push Not at hno
  have h1 : 1 ≤ h := by have := C.hn; omega
  have bh := b0 h h1 le_rfl
  have a0 : 0 ≤ a := (A0 l).trans (A1 l)
  obtain ⟨f, hf⟩ : ∃ f : Fin n → ℝ, f = fun j => β (away h (e j)) + A j := ⟨_, rfl⟩
  have far : ∀ j, j ≠ l → 0 ≤ β (away h (e j)) ∧ β (away h (e j)) ≤ β 1 := fun j hj => b0 _ (away_of C hn hj).2.2.1 (away_of C hn hj).2.2.2
  have f0 : ∀ j, j ≠ l → 0 ≤ f j := fun j hj => by rw [hf]; linarith [(far j hj).1, A0 j]
  have f1 : ∀ j, j ≠ l → f j ≤ β 1 + a := fun j hj => by rw [hf]; linarith [(far j hj).2, A1 j]
  have sub : P ⊆ Finset.univ.erase l := fun j hj => Finset.mem_erase.2 ⟨fun h' => hl (h' ▸ hj), Finset.mem_univ _⟩
  have s1 := Finset.sum_sdiff (f := f) sub
  have s2 : ∑ j ∈ P, f j ≤ ∑ j ∈ P, toll col e j := Finset.sum_le_sum fun j hj => by rw [hf]; exact w0 C j (Finset.ne_of_mem_erase (sub hj))
  have s3 : ∑ j ∈ Finset.univ.erase l, f j = 2 * ∑ d ∈ Finset.range h, β (d + 1) + ∑ j ∈ Finset.univ.erase l, A j := by rw [hf, Finset.sum_add_distrib, sum_away C hn]
  have s4 := Finset.add_sum_erase Finset.univ A (Finset.mem_univ l)
  have out : ∀ j ∈ Finset.univ.erase l \ P, j ≠ l ∧ (j = i ∨ j = q) ∧ j ∉ P := fun j hj => by
    obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hj
    have h2 := Finset.ne_of_mem_erase h2
    refine ⟨h2, ?_, h3⟩
    by_contra h'
    push Not at h'
    exact h3 (hno j h2 h'.1 h'.2)
  have s5 : ∑ j ∈ Finset.univ.erase l \ P, f j ≤ β 1 + β h + 2 * a := by
    by_cases hb : (i ≠ l ∧ i ∉ P) ∧ (q ≠ l ∧ q ∉ P) ∧ i ≠ q
    · obtain ⟨⟨i1, i2⟩, ⟨q1, q2⟩, hiq⟩ := hb
      have hs : ∑ j ∈ Finset.univ.erase l \ P, f j ≤ ∑ j ∈ ({i, q} : Finset (Fin n)), f j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_
        · simpa using (out j hj).2.1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact f0 _ i1
          · exact f0 _ q1
      rw [Finset.sum_pair hiq] at hs
      -- one of the two is in an outermost column
      have edge : away h (e i) = h ∨ away h (e q) = h := by
        by_contra hc
        push Not at hc
        obtain ⟨-, c1, -, c2⟩ := away_of C hn i1
        obtain ⟨-, d1, -, d2⟩ := away_of C hn q1
        obtain ⟨u, -, hu, -, -, eu, -⟩ := at_col C h1 hn.ge
        have lt : ∀ j, |(x j).1| = away h (e j) → away h (e j) ≤ h → away h (e j) ≠ h → |(x j).1| < |(x u).1| := fun j g1 g2 g3 => by
          rw [g1, eu]; exact_mod_cast lt_of_le_of_ne g2 g3
        have l1 := lt i c1 c2 hc.1
        have l2 := lt q d1 d2 hc.2
        have uP := hno u hu (fun h' => by rw [h'] at l1; exact lt_irrefl _ l1) fun h' => by rw [h'] at l2; exact lt_irrefl _ l2
        exact (N u uP i q i1 q1 hiq l1 l2).elim i2 q2
      rcases edge with h' | h'
      · have : f i ≤ β h + a := by rw [hf]; simp only [h']; linarith [A1 i]
        linarith [f1 q q1]
      · have : f q ≤ β h + a := by rw [hf]; simp only [h']; linarith [A1 q]
        linarith [f1 i i1]
    · have hc : (Finset.univ.erase l \ P).card ≤ 1 := Finset.card_le_one.2 fun j hj j' hj' => by
        obtain ⟨a1, a2, a3⟩ := out j hj
        obtain ⟨b1, b2, b3⟩ := out j' hj'
        by_contra hne
        apply hb
        rcases a2 with rfl | rfl <;> rcases b2 with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨⟨a1, a3⟩, ⟨b1, b3⟩, hne⟩
        · exact ⟨⟨b1, b3⟩, ⟨a1, a3⟩, fun h' => hne h'.symm⟩
        · exact absurd rfl hne
      have hs := Finset.sum_le_card_nsmul _ f (β 1 + a) fun j hj => f1 j (out j hj).1
      rw [nsmul_eq_mul] at hs
      have : (((Finset.univ.erase l \ P).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hc
      nlinarith [bh.1, bh.2]
  linarith [A1 l]

/-- The price of the rank `k` in a column at the distance `d`. -/
theorem cost_at {u : ℝ} {d : ℕ} (hu : |u| = d) (n κ k : ℕ) :
    cost n κ u k = 2 / 3 * (Real.sin (Real.pi / (n * κ) / 2) * Real.cos ((κ * ((d : ℝ) - 1) + k - 1 / 2) * (Real.pi / (n * κ)))) := by
  rw [cost_cos]
  unfold ang
  rw [sub_zero, hu]
  congr 3; ring

/-- `sin (k x) ≤ k sin x`. -/
theorem sin_mul (k : ℕ) {z : ℝ} (z0 : 0 ≤ Real.sin z) : |Real.sin (k * z)| ≤ k * Real.sin z := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    have h1 := abs_add_le (Real.sin (k * z) * Real.cos z) (Real.cos (k * z) * Real.sin z)
    rw [abs_mul, abs_mul, abs_of_nonneg z0] at h1
    have h2 := mul_le_of_le_one_right (abs_nonneg (Real.sin (k * z))) (Real.abs_cos_le_one z)
    have h3 := mul_le_of_le_one_left z0 (Real.abs_cos_le_one (k * z))
    linarith

/-- **The sum of the prices of one rank over one side**, exactly: `c` is the rank less `1/2`. -/
theorem side_sum (κ h : ℕ) (c z : ℝ) :
    2 * Real.sin (κ * z / 2) * ∑ d ∈ Finset.range h, Real.cos ((κ * (((d + 1 : ℕ) : ℝ) - 1) + c) * z) = Real.sin ((κ * h + c - κ / 2) * z) - Real.sin ((c - κ / 2) * z) := by
  have := Finset.sum_range_sub (fun d : ℕ => Real.sin ((κ * d + c - κ / 2) * z)) h
  simp only [Nat.cast_zero, mul_zero, zero_add] at this
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Real.sin_sub_sin]
  push_cast
  congr 2 <;> ring_nf

/-- The angle of the outermost column: `κ h τ = π / 2 - κ τ / 2`. -/
theorem tau_h (hn : n = 2 * h + 1) (hκ : 0 < κ) : 0 < Real.pi / ((n : ℝ) * κ) ∧ (κ : ℝ) * h * (Real.pi / (n * κ)) = Real.pi / 2 - κ / 2 * (Real.pi / (n * κ)) := by
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hn' : (n : ℝ) = 2 * h + 1 := by rw [hn]; push_cast; ring
  have n0 : (0 : ℝ) < n := by rw [hn']; positivity
  refine ⟨by positivity, ?_⟩
  have : (κ : ℝ) * n * (Real.pi / (n * κ)) = Real.pi := by field_simp
  rw [hn'] at this ⊢
  linarith

/-- **Three to six colours and enough robots**: here already the least prices give the pin property.  `τ = π / (n κ)`. -/
theorem pins_all (ho : Odd n) (hn : 5 ≤ n) (hκ : 0 < (palette col).card)
    (S : 1 / 10 < 2 / (3 * ((palette col).card : ℝ)) * (1 - (Real.pi / (n * (palette col).card)) ^ 2 / 8 - ((palette col).card - 1) * (Real.pi / (n * (palette col).card)) / 2) -
      Real.pi / (n * (palette col).card) / 3 - ((palette col).card + 1) * (Real.pi / (n * (palette col).card)) ^ 2 / 6) : Pins col e l := by
  obtain ⟨h, hh⟩ := ho
  obtain ⟨t0, ht⟩ := tau_h hh hκ
  have κ1 : (1 : ℝ) ≤ (palette col).card := by exact_mod_cast hκ
  have w1 : ∀ {x y}, Fix col x y e l → ∀ j, j ≠ l → 2 / 3 * (Real.sin (Real.pi / (n * (palette col).card) / 2) *
      Real.cos (((palette col).card * ((away h (e j) : ℝ) - 1) + ((palette col).card - 1 / 2)) * (Real.pi / (n * (palette col).card)))) + (0 : ℝ) ≤ toll col e j := fun {x y} C j hj => by
    have h1 := wt_toll C hj
    unfold wt at h1
    rw [cost_at (away_of C hh hj).1, add_sub_assoc] at h1
    rw [add_zero]; exact h1
  have g1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  generalize hκ' : (palette col).card = κ at *
  generalize Real.pi / ((n : ℝ) * κ) = t at *
  have t1 : (κ : ℝ) * t ≤ Real.pi / 3 := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ κ) (sub_nonneg.2 g1)) t0.le]
  have t2 : t ≤ Real.pi / 3 := by nlinarith
  have s0 : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have s1 : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
  have cp : ∀ d, 1 ≤ d → d ≤ h → 0 ≤ (κ * ((d : ℝ) - 1) + (κ - 1 / 2)) * t ∧ (κ * ((d : ℝ) - 1) + (κ - 1 / 2)) * t ≤ Real.pi / 2 := fun d d1 d2 => by
    have e1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have e2 : (d : ℝ) ≤ h := by exact_mod_cast d2
    have e3 : (κ : ℝ) * d * t ≤ κ * h * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by linarith)) t0.le
    have e4 : 0 ≤ (κ : ℝ) * ((d : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    exact ⟨mul_nonneg (by linarith) t0.le, by nlinarith⟩
  refine pins_sum (A := fun _ => 0) (a := 0) (β := fun d => 2 / 3 * (Real.sin (t / 2) * Real.cos ((κ * ((d : ℝ) - 1) + (κ - 1 / 2)) * t))) hh (fun _ => le_rfl) (fun _ => le_rfl) (fun d d1 d2 => ?_) w1 ?_
  · obtain ⟨a1, a2⟩ := cp d d1 d2
    refine ⟨mul_nonneg (by norm_num) (mul_nonneg s0.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) a2)), ?_⟩
    have e1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := (κ * (((1 : ℕ) : ℝ) - 1) + (κ - 1 / 2)) * t) (cp 1 le_rfl (d1.trans d2)).1 (a2.trans (by linarith [Real.pi_pos]))
      (mul_le_mul_of_nonneg_right (by push_cast; nlinarith) t0.le)
    linarith [mul_le_mul_of_nonneg_left this s0.le]
  · have hs := side_sum κ h (κ - 1 / 2) t
    rw [show ((κ : ℝ) * h + (κ - 1 / 2) - κ / 2) * t = Real.pi / 2 - t / 2 by linarith, Real.sin_pi_div_two_sub, show ((κ : ℝ) - 1 / 2 - κ / 2) * t = (κ - 1) * t / 2 by ring] at hs
    have k1 := sin_mul κ s0.le
    rw [show (κ : ℝ) * (t / 2) = κ * t / 2 by ring] at k1
    have k2 := (le_abs_self _).trans k1
    have b1 := Real.one_sub_sq_div_two_le_cos (x := t / 2)
    have b2 := Real.sin_le (x := (κ - 1) * t / 2) (by have := mul_nonneg (sub_nonneg.2 κ1) t0.le; linarith)
    have pos : 0 ≤ ∑ d ∈ Finset.range h, Real.cos ((κ * (((d + 1 : ℕ) : ℝ) - 1) + (κ - 1 / 2)) * t) := Finset.sum_nonneg fun d hd => by
      have := cp (d + 1) (by omega) (by have := Finset.mem_range.1 hd; omega)
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) this.2
    have k3 := mul_le_mul_of_nonneg_right k2 pos
    have eS : ∑ d ∈ Finset.range h, 2 / 3 * (Real.sin (t / 2) * Real.cos ((κ * (((d + 1 : ℕ) : ℝ) - 1) + (κ - 1 / 2)) * t)) =
        2 / 3 * (Real.sin (t / 2) * ∑ d ∈ Finset.range h, Real.cos ((κ * (((d + 1 : ℕ) : ℝ) - 1) + (κ - 1 / 2)) * t)) := by rw [Finset.mul_sum, Finset.mul_sum]
    rw [eS]
    generalize ∑ d ∈ Finset.range h, Real.cos ((κ * (((d + 1 : ℕ) : ℝ) - 1) + (κ - 1 / 2)) * t) = Z at *
    have k4 : 2 / (3 * (κ : ℝ)) * (1 - t ^ 2 / 8 - (κ - 1) * t / 2) ≤ 2 * (2 / 3 * (Real.sin (t / 2) * Z)) := by
      have k5 : 1 - t ^ 2 / 8 - (κ - 1) * t / 2 ≤ 2 * (κ * (Real.sin (t / 2) * Z)) := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
    have k6 : Real.cos ((κ * ((h : ℝ) - 1) + (κ - 1 / 2)) * t) ≤ (κ + 1) * t / 2 := by
      rw [show (κ * ((h : ℝ) - 1) + (κ - 1 / 2)) * t = Real.pi / 2 - (κ + 1) * t / 2 by linarith, Real.cos_pi_div_two_sub]
      exact Real.sin_le (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ κ + 1) t0.le; linarith)
    have k7 : 0 ≤ Real.cos ((κ * ((h : ℝ) - 1) + (κ - 1 / 2)) * t) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, (cp h (by omega) le_rfl).1]) (cp h (by omega) le_rfl).2
    have k8 : Real.sin (t / 2) * Real.cos ((κ * ((h : ℝ) - 1) + (κ - 1 / 2)) * t) ≤ t / 2 * ((κ + 1) * t / 2) := mul_le_mul s1 k6 k7 (by linarith)
    have k9 : Real.sin (t / 2) * Real.cos ((κ * (((1 : ℕ) : ℝ) - 1) + (κ - 1 / 2)) * t) ≤ t / 2 := (mul_le_of_le_one_right s0.le (Real.cos_le_one _)).trans s1
    simp only [Finset.sum_const_zero]
    linarith

end pins

/-! ## Five colours, eleven robots, and which other teams -/

section teams

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l : Fin n} {h : ℕ}

/-- **Every colour is used at least twice**, so a sum over the robots of a function of the rank is at least twice the sum over the ranks. -/
theorem two_each (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {g : ℕ → ℝ} (g0 : ∀ r, 0 ≤ g r) : 2 * ∑ r ∈ Finset.Icc 1 (palette col).card, g r ≤ ∑ j, g (rr col j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 (palette col).card) (g := fun j => rr col j) (fun j _ => Finset.mem_Icc.2 ⟨rk_pos (mem_palette col j), rk_le _ _⟩), Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  obtain ⟨r1, r2⟩ := Finset.mem_Icc.1 hr
  obtain ⟨c, hc, hk⟩ := SevenManyLooks.rk_onto (palette col) r1 r2
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨j, hj, hj'⟩ := tw i
  have hi : rr col i = r := hk
  have hjr : rr col j = r := by unfold rr; rw [hj']; exact hk
  rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const, nsmul_eq_mul]
  have : 2 ≤ (Finset.univ.filter fun j => rr col j = r).card := Finset.one_lt_card.2 ⟨i, by simp [hi], j, by simp [hjr], hj.symm⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (g0 r)

theorem size_of (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : 2 * (palette col).card ≤ n := by
  have := two_each tw (g := fun _ => 1) fun _ => zero_le_one
  simp only [Finset.sum_const, Nat.card_Icc, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.add_sub_cancel] at this
  exact_mod_cast this

/-- The part of the column in the toll, eleven robots and five colours. -/
def part (d : ℕ) : ℝ := if d = 1 then 0.01726 else if d = 2 then 0.0159 else if d = 3 then 0.01277 else if d = 4 then 0.00838 else 0.00324

/-- The part of the rank in the toll, eleven robots and five colours. -/
def extra (r : ℕ) : ℝ := if r = 1 then 0.0017 else if r = 2 then 0.00138 else if r = 3 then 0.00076 else if r = 4 then 0 else 0.0017

theorem step11 : 0.0571198 ≤ Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ)) ∧ Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ)) ≤ 0.05712 := by
  constructor
  · rw [le_div_iff₀ (by norm_num)]; push_cast; linarith [Real.pi_gt_d6]
  · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith [Real.pi_lt_d6]

/-- A lower bound for a price from one for the cosine. -/
theorem price11 {a b c : ℝ} (hc : c ≤ Real.cos (a * (Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ))))) (c0 : 0 ≤ c) (hb : b ≤ 2 / 3 * (0.0285559 * c)) :
    b ≤ 2 / 3 * (Real.sin (Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ)) / 2) * Real.cos (a * (Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ))))) := by
  obtain ⟨t0, t1⟩ := step11
  generalize Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ)) = t at *
  have s := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
  have q : (t / 2) ^ 3 ≤ 0.02856 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have s0 : 0.0285559 ≤ Real.sin (t / 2) := by norm_num at q; linarith
  linarith [mul_le_mul s0 hc c0 (by linarith)]

theorem near11 {a b : ℝ} (a0 : 0 ≤ a) (c0 : 0 ≤ 1 - (a * 0.05712) ^ 2 / 2) (hb : b ≤ 2 / 3 * (0.0285559 * (1 - (a * 0.05712) ^ 2 / 2))) :
    b ≤ 2 / 3 * (Real.sin (Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ)) / 2) * Real.cos (a * (Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ))))) := by
  refine price11 ?_ c0 hb
  obtain ⟨t0, t1⟩ := step11
  have := Real.one_sub_sq_div_two_le_cos (x := a * (Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ))))
  have q := pow_le_pow_left₀ (mul_nonneg a0 (by linarith)) (mul_le_mul_of_nonneg_left t1 a0) 2
  linarith

theorem far11 {a b : ℝ} (a0 : 0 ≤ 55 / 2 - a) (a1 : (55 / 2 - a) * 0.0571198 ≤ 1) (a2 : 0 ≤ a)
    (c0 : 0 ≤ (55 / 2 - a) * 0.0571198 - ((55 / 2 - a) * 0.0571198) ^ 3 / 6 - ((55 / 2 - a) * 0.0571198) ^ 5 / 100)
    (hb : b ≤ 2 / 3 * (0.0285559 * ((55 / 2 - a) * 0.0571198 - ((55 / 2 - a) * 0.0571198) ^ 3 / 6 - ((55 / 2 - a) * 0.0571198) ^ 5 / 100))) :
    b ≤ 2 / 3 * (Real.sin (Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ)) / 2) * Real.cos (a * (Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ))))) := by
  refine price11 ?_ c0 hb
  obtain ⟨t0, t1⟩ := step11
  have ht : 55 * (Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ))) = Real.pi := by push_cast; ring
  generalize Real.pi / (((11 : ℕ) : ℝ) * (5 : ℕ)) = t at *
  have z0 : 0 ≤ (55 / 2 - a) * 0.0571198 := mul_nonneg a0 (by norm_num)
  have h1 := (abs_le.1 (Real.sin_bound (x := (55 / 2 - a) * 0.0571198) (by rw [abs_of_nonneg z0]; exact a1))).1
  rw [abs_of_nonneg z0] at h1
  have h2 : (55 / 2 - a) * 0.0571198 ≤ (55 / 2 - a) * t := mul_le_mul_of_nonneg_left t0 a0
  have h3 : 0 ≤ a * t := mul_nonneg a2 (by linarith)
  have h4 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h2
  rw [show a * t = Real.pi / 2 - (55 / 2 - a) * t by linarith, Real.cos_pi_div_two_sub]
  linarith

/-- **The toll of every follower is at least its two parts**, eleven robots and five colours. -/
theorem parts11 {d r : ℕ} {u : ℝ} (hu : |u| = d) (d1 : 1 ≤ d) (d2 : d ≤ 5) (r1 : 1 ≤ r) (r2 : r ≤ 5) : part d + extra r ≤ cost 11 5 u (if r < 5 then r + 1 else 1) := by
  rw [cost_at hu]
  unfold part extra
  interval_cases d <;> interval_cases r <;> first
    | (refine near11 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine far11 ?_ ?_ ?_ ?_ ?_ <;> norm_num)

/-- **Eleven robots, five colours: besides any two followers one is not paid.**  The least prices do not give this (`.0968` for eight followers, floating point); the tolls of eight followers are more than `1/10`. -/
theorem pins_eleven (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hn : n = 11) (c5 : (palette col).card = 5) : Pins col e l := by
  subst hn
  have e0 : ∀ r, 0 ≤ extra r := fun r => by unfold extra; split_ifs <;> norm_num
  have e1 : ∀ r, extra r ≤ 0.0017 := fun r => by unfold extra; split_ifs <;> norm_num
  refine pins_sum (h := 5) (β := part) (A := fun j => extra (rr col j)) (a := 0.0017) rfl (fun j => e0 _) (fun j => e1 _) (fun d d1 d2 => ?_) (fun {x y} C j hj => ?_) ?_
  · unfold part; constructor <;> split_ifs <;> norm_num at *
  · obtain ⟨a1, -, a3, a4⟩ := away_of C (h := 5) rfl hj
    have := parts11 a1 a3 a4 (rk_pos (mem_palette col j)) ((rk_le _ _).trans c5.le)
    unfold toll
    rw [c5]; exact this
  · have := two_each tw e0
    rw [c5] at this
    have s : ∑ r ∈ Finset.Icc 1 5, extra r = 0.00554 := by
      rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
      unfold extra
      norm_num
    rw [s] at this
    have s' : ∑ d ∈ Finset.range 5, part (d + 1) = 0.05755 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      unfold part
      norm_num
    rw [s', show part 1 = 0.01726 by unfold part; norm_num, show part 5 = 0.00324 by unfold part; norm_num]
    linarith

/-- **The teams with the pin property** that are proved here: five colours and every odd number of robots (there are at least eleven); three or four colours from nine robots on; six colours from thirty-one on. -/
theorem pins_of (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (ho : Odd n)
    (hT : (palette col).card = 5 ∨ (9 ≤ n ∧ ((palette col).card = 3 ∨ (palette col).card = 4)) ∨ (31 ≤ n ∧ (palette col).card = 6)) : Pins col e l := by
  have hs := size_of tw
  have hn : 9 ≤ n := by obtain ⟨h, hh⟩ := ho; omega
  by_cases h11 : n = 11 ∧ (palette col).card = 5
  · exact pins_eleven tw h11.1 h11.2
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have small : ∀ {N κ : ℕ} {t : ℝ}, 0 < κ → 0 ≤ t → N ≤ n → 3.1416 ≤ t * (N * κ) → Real.pi / ((n : ℝ) * κ) ≤ t := fun {N κ t} k0 t0 hN h => by
    have k0 : (0 : ℝ) < κ := by exact_mod_cast k0
    rw [div_le_iff₀ (by positivity)]
    have : t * (N * κ) ≤ t * (n * κ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) k0.le) t0
    linarith [Real.pi_lt_d4]
  refine pins_all ho (by omega) (by omega) ?_
  have t0 : 0 ≤ Real.pi / ((n : ℝ) * (palette col).card) := by positivity
  rcases hT with c | ⟨-, c | c⟩ | ⟨h31, c⟩ <;> rw [c] at t0 ⊢
  · have h13 : 13 ≤ n := by obtain ⟨h, hh⟩ := ho; have : n ≠ 11 := fun h' => h11 ⟨h', c⟩; omega
    have := small (N := 13) (κ := 5) (t := 0.04834) (by norm_num) (by norm_num) h13 (by norm_num)
    generalize Real.pi / ((n : ℝ) * (5 : ℕ)) = t at *
    push_cast; nlinarith [mul_nonneg t0 (sub_nonneg.2 this)]
  · have := small (N := 9) (κ := 3) (t := 0.1164) (by norm_num) (by norm_num) hn (by norm_num)
    generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t at *
    push_cast; nlinarith [mul_nonneg t0 (sub_nonneg.2 this)]
  · have := small (N := 9) (κ := 4) (t := 0.08727) (by norm_num) (by norm_num) hn (by norm_num)
    generalize Real.pi / ((n : ℝ) * (4 : ℕ)) = t at *
    push_cast; nlinarith [mul_nonneg t0 (sub_nonneg.2 this)]
  · have := small (N := 31) (κ := 6) (t := 0.0169) (by norm_num) (by norm_num) h31 (by norm_num)
    generalize Real.pi / ((n : ℝ) * (6 : ℕ)) = t at *
    push_cast; nlinarith [mul_nonneg t0 (sub_nonneg.2 this)]

/-- All followers together at the price of one rank `k`: if `b` bounds what the first column adds, this is less than `(2/21) (1 + b) / .9979`. -/
theorem all_rank (C : Fix col x y e l) (c7 : 7 ≤ (palette col).card) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) {b : ℝ}
    (hb : -Real.sin (((k : ℝ) - 1 / 2 - (palette col).card / 2) * (Real.pi / (n * (palette col).card))) ≤ b) (b0 : 0 ≤ b) :
    ((palette col).card : ℝ) * ∑ j ∈ Finset.univ.erase l, cost n (palette col).card (((e j : ℕ) : ℝ) - half n) k ≤ 0.66807 * (1 + b) := by
  have hs := size_of C.tw
  obtain ⟨h, hh⟩ := C.ho
  obtain ⟨t0, ht⟩ := tau_h hh (by omega : 0 < (palette col).card)
  have e1 := sum_away C hh (β := fun d : ℕ => 2 / 3 * (Real.sin (Real.pi / (n * (palette col).card) / 2) * Real.cos (((palette col).card * ((d : ℝ) - 1) + (k - 1 / 2)) * (Real.pi / (n * (palette col).card)))))
  rw [Finset.sum_congr rfl fun j hj => show cost n (palette col).card (((e j : ℕ) : ℝ) - half n) k = _ by
    rw [cost_at (away_of C hh (Finset.ne_of_mem_erase hj)).1, add_sub_assoc], e1]
  have S := side_sum (palette col).card h ((k : ℝ) - 1 / 2) (Real.pi / (n * (palette col).card))
  have κ7 : (7 : ℝ) ≤ (palette col).card := by exact_mod_cast c7
  have big : ((palette col).card : ℝ) * (Real.pi / (n * (palette col).card)) ≤ 0.2244 := by
    have n14 : (14 : ℝ) ≤ n := by exact_mod_cast (by omega : 14 ≤ n)
    rw [show ((palette col).card : ℝ) * (Real.pi / (n * (palette col).card)) = Real.pi / n by field_simp, div_le_iff₀ (by linarith)]
    linarith [Real.pi_lt_d4]
  have pos : 0 ≤ ∑ d ∈ Finset.range h, Real.cos (((palette col).card * (((d + 1 : ℕ) : ℝ) - 1) + (k - 1 / 2)) * (Real.pi / (n * (palette col).card))) := Finset.sum_nonneg fun d hd => by
    have d2 : (d : ℝ) + 1 ≤ h := by exact_mod_cast Finset.mem_range.1 hd
    have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
    have k2' : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    have a1 : (palette col).card * (((d + 1 : ℕ) : ℝ) - 1) + ((k : ℝ) - 1 / 2) ≤ (palette col).card * h := by push_cast; nlinarith
    have a2 : 0 ≤ (palette col).card * (((d + 1 : ℕ) : ℝ) - 1) + ((k : ℝ) - 1 / 2) := by push_cast; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (palette col).card) (Nat.cast_nonneg (α := ℝ) d)]
    have a3 := mul_le_mul_of_nonneg_right a1 t0.le
    have a4 := mul_nonneg a2 t0.le
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by nlinarith)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  generalize ∑ d ∈ Finset.range h, Real.cos (((palette col).card * (((d + 1 : ℕ) : ℝ) - 1) + (k - 1 / 2)) * (Real.pi / (n * (palette col).card))) = Z at *
  generalize Real.pi / ((n : ℝ) * (palette col).card) = t at *
  generalize ((palette col).card : ℝ) = κ at *
  have s1 : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
  have X0 : 0 < κ * t / 2 := by have := mul_pos (by linarith : 0 < κ) t0; linarith
  have s2 : 0.9979 * (κ * t / 2) ≤ Real.sin (κ * t / 2) := by
    have := Real.sin_gt_sub_cube X0
    have q : (κ * t / 2) ^ 2 ≤ 0.1122 ^ 2 := pow_le_pow_left₀ X0.le (by linarith) 2
    have := mul_le_mul_of_nonneg_left q X0.le
    norm_num at this
    linarith [show (κ * t / 2) ^ 3 = κ * t / 2 * (κ * t / 2) ^ 2 by ring]
  have s3 := mul_le_mul_of_nonneg_right s1 pos
  have s4 := mul_le_mul_of_nonneg_right s2 pos
  have s5 := Real.sin_le_one ((κ * h + ((k : ℝ) - 1 / 2) - κ / 2) * t)
  have s6 : 0.9979 * (κ * (t * Z)) ≤ 1 + b := by nlinarith
  have s7 : κ * (Real.sin (t / 2) * Z) ≤ κ * (t / 2 * Z) := mul_le_mul_of_nonneg_left s3 (by linarith)
  nlinarith

/-- **Seven colours or more: the least prices of all followers together are at most `1/10`**, for every number of robots.  So for these teams the least prices never show that some follower is not paid. -/
theorem least_fails (C : Fix col x y e l) (c7 : 7 ≤ (palette col).card) : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ 1 / 10 := by
  have κ7 : (7 : ℝ) ≤ (palette col).card := by exact_mod_cast c7
  have hs := size_of C.tw
  obtain ⟨h, hh⟩ := C.ho
  obtain ⟨t0, ht⟩ := tau_h hh (by omega : 0 < (palette col).card)
  have hκ : (palette col).card * (Real.pi / (n * (palette col).card)) ≤ Real.pi := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (palette col).card) (sub_nonneg.2 this)) t0.le, Real.pi_pos]
  have := all_rank C c7 (k := (palette col).card) (b := 0) (by omega) le_rfl (by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ((palette col).card - 1 / 2 - (palette col).card / 2 : ℝ) * (Real.pi / (n * (palette col).card))) (mul_nonneg (by linarith) t0.le) (by nlinarith)
    linarith) le_rfl
  change ((palette col).card : ℝ) * ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ _ at this
  have p : 0 ≤ ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j := Finset.sum_nonneg fun j hj => (SevenOddSink.wt_pos C (Finset.ne_of_mem_erase hj)).le
  nlinarith

/-- **Eight colours or more: no team has the pin property**, also with the finer charge: all followers together can be paid.  This is a statement about the ledger; it does not give a run. -/
theorem not_pins (C : Fix col x y e l) (c8 : 8 ≤ (palette col).card) : ¬ Pins col e l := fun H => by
  have κ8 : (8 : ℝ) ≤ (palette col).card := by exact_mod_cast c8
  have hs := size_of C.tw
  have t0 : 0 ≤ Real.pi / ((n : ℝ) * (palette col).card) := by positivity
  have big : ((palette col).card : ℝ) * (Real.pi / (n * (palette col).card)) ≤ 0.19635 := by
    have n16 : (16 : ℝ) ≤ n := by exact_mod_cast (by omega : 16 ≤ n)
    rw [show ((palette col).card : ℝ) * (Real.pi / (n * (palette col).card)) = Real.pi / n by field_simp, div_le_iff₀ (by linarith)]
    linarith [Real.pi_lt_d4]
  have := all_rank C (by omega) (k := 1) (b := 0.0982) le_rfl (by omega) (by
    rw [← Real.sin_neg]
    refine (Real.sin_le ?_).trans ?_
    · have := mul_nonneg (by linarith : (0 : ℝ) ≤ (palette col).card / 2 - 1 / 2) t0
      push_cast; linarith
    · push_cast; linarith) (by norm_num)
  have p : ∑ j ∈ Finset.univ.erase l, toll col e j ≤ ∑ j ∈ Finset.univ.erase l, cost n (palette col).card (((e j : ℕ) : ℝ) - half n) 1 := Finset.sum_le_sum fun j hj => by
    have hj := Finset.ne_of_mem_erase hj
    have := toll_first C hj
    rwa [col_at C.hc (C.inn hj)] at this
  have p0 : 0 ≤ ∑ j ∈ Finset.univ.erase l, toll col e j := Finset.sum_nonneg fun j hj => (toll_pos C (Finset.ne_of_mem_erase hj)).le
  obtain ⟨j, j1, -, -, j4⟩ := H x y C (Finset.univ.erase l) (by simp) (fun c _ j _ j1 _ _ _ _ => .inl (Finset.mem_erase.2 ⟨j1, Finset.mem_univ _⟩)) (by nlinarith) l l
  exact j4 (Finset.mem_erase.2 ⟨j1, Finset.mem_univ _⟩)

end teams

/-! ## The teams, along runs -/

section teamruns

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Ξ : ℝ} {l : Fin w.1.n} {s t₀ t : ℕ}

/-- The teams of this file: five colours with any number of robots, three or four colours from nine robots on, six colours from thirty-one robots on. -/
def Teams {n m : ℕ} (col : Fin n → Fin m) : Prop := (palette col).card = 5 ∨ (9 ≤ n ∧ ((palette col).card = 3 ∨ (palette col).card = 4)) ∨ (31 ≤ n ∧ (palette col).card = 6)

theorem Teams.three {n m : ℕ} {col : Fin n → Fin m} (h : Teams col) : 3 ≤ (palette col).card := by unfold Teams at h; omega

theorem Teams.five_le (h : Teams w.1.col) : 5 ≤ w.1.n := by
  have := size_of w.2.2.2
  unfold Teams at h; omega

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hT : Teams w.1.col) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀)
include hδ hr ho hT hEn hl hs hD

/-- **The ledger for the teams of this file.** -/
theorem teams_run : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧
    (Ended r α c l t₀ t ∨ ∃ V P q k, Ledger w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k) :=
  ledger_run hδ hr ho (hT.five_le) hT.three (fun _ _ => pins_of w.2.2.2 ho hT) hEn hl hs hD

omit hl hs hD in
/-- **From an `Entry` and `Held`**: there is a time `t₀` from which on the ledger holds until the run is over or in the final phase. -/
theorem teams_held {t₁ : ℕ} (hH : SevenOddEnter.Held r α c ρ s t₁ l) : ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ Dropped r α c ρ t₀ ∧ ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧
    (Ended r α c l t₀ t ∨ ∃ V P q k, Ledger w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k) := by
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  exact ⟨t₀, h1, h2, hD, teams_run hδ hr ho hT hEn hH.lead h1 hD⟩

variable (ht : t₀ ≤ t) (hE : ¬ Ended r α c l t₀ t)
include ht hE

/-- **The level of a signal, for the teams of this file**: at most `1/10` below the row of the entry, and a follower that is not `i` fixes it. -/
theorem teams_signal {i : Fin w.1.n} {k : ℕ} (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card) (hsg : plc r α c t l = sig w.1.n (palette w.1.col).card 0 Ξ (plc r α c t i).1 k)
    (hG : ∀ j, j ≠ l → j ≠ i → Gd w.1.col (plc r α c t) Ξ j) :
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) :=
  signal_level hδ hr ho (hT.five_le) hT.three (fun _ _ => pins_of w.2.2.2 ho hT) hEn hl hs hD ht hE hi k1 k2 hsg hG

/-- **The level of a good view, for the teams of this file.** -/
theorem teams_view (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) :
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∀ i, ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) :=
  view_level hδ hr ho (hT.five_le) hT.three (fun _ _ => pins_of w.2.2.2 ho hT) hEn hl hs hD ht hE hSr hG

end teamruns

end SevenOddManyColours

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
