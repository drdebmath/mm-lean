module

public import MobilityMatters.Survey.Separation.Async.SevenOddTwo
public import MobilityMatters.Survey.Separation.Async.SevenOddDrain

/-!
# Seventh revision, odd teams, three colours or more: the drained band with fewer than three followers at rest

`SevenOddDrain.rested` ends a run with one old target far below its row if at least three other followers rest.  Here **no follower has to rest**.  The hypothesis is a bound `η` on how far the old targets of the
other followers are below the level, against the price of the calls.  **This is a part of item (1), not all of it**: see the rows marked OPEN.

**Results.**

* `sunk`: odd `n ≥ 5`, three colours or more, one far old target (of `a`), **any number of other followers at rest, also none**.  Within `time n (δ / α)` epochs the start is over or all robots rest near `v`, if
  any `n - 4` followers together cost more than `η` and, for a leader of the last rank, every single follower costs more than `η`.
* `sunk_seven`: this for `n = 7`, `η = 3 / 50`, a leader **not of the last rank**.  The condition on the price is proved, not assumed.
* `sunk_seven_last`: the same for a leader of any rank, but only with `η = 29 / 2000`.

`time n ρ = 4 + 2 (N + 1) + 3 + 8 (2 N + 1)`, `N = n · cap ρ`, `ρ = δ / α`, `cap` as in `SevenOddShort`.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the
program of the paper.  The states, the bound by the price and the numbers of epochs are ours and are not in the paper.

## Why

*The level can sink, but each step has a price.*  `V` is the present level, at first `v`.  After a call of `q` the leader is on a signal point under `V`.  If it later serves a lower level `V'`, then `V - V'` is at least
the price `cost` of that point (`price`, for right and wrong calls).  The price is least for the last rank (`cost_last`); this is `wt`, which depends only on the column of `q`.  The state `Sk` keeps the set `P` of
the followers whose calls were paid: the sum of their prices is at most `v - V`.

*The level stays within `η` of `v`.*  Every follower other than `a` that was not called is good (`Fit`): place and target at most `η` below `v`, or at rest on its row for `V`.  If any `n - 4` followers cost more than `η`,
then `P` has fewer than `n - 4` members, and besides `l`, `a`, the last called one and the robot that looks there is still a good follower (`Sk.pick`).  It tells every robot that the level is in `[v - η, V]`.

*The end.*  Within one epoch `a` lands more than `η` below its row.  Then only `a` is called (`Sk.quiet`).  Either the final phase can begin (`Fin4`), and `fs_soon` or `bt_soon` ends the run; or the leader goes
outwards for ever (`Sk.exit`), a good follower comes to rest and fixes one level, and `SevenOddShort.count` bounds the calls of `a` (`no_end`).

*Why the leader of the last rank needs more.*  `SevenOddBottom.Bt` allows only one follower off its row.  A paid call can leave a second one, so `P = ∅` is needed there (`Sk.fin_bt`).

## Status

`Fix`: odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads.  `Run`: `0 < δ`, admitted run, a frame at `s`, `l` leads at `s`.  `Going`: as in `SevenOddHeld`.  `D`: any `n - 4` followers
together cost more than `η` (`Dear … η 4`).  The lemmas on one state, `step`, `no_end` and `sk_soon` need this only for sets that contain the paid followers (`FewPaid`; `Dear.few`).
`Start η`: the leader is at a place of a service under `v` (`Srv`), and it rests or goes outwards at its height; `a ≠ l` is not above its right row and its target is **more than `η` below it**; no target of a follower is
above its place or below the lowest row; every other follower has its target at most `η` below `v`, or rests on its right row, or is being served and has its target not below its right row.

| statement | status | hypotheses |
|---|---|---|
| `Rl`, `wt`, `Dear`, `FewPaid`, `Rd`, `Af`, `Fit`, `Sk`, `Fin4`, `Sk.Go1`, `SkAt`, `Low`, `time` | DEFINED | |
| `Rl.self`, `inside` | PROVED | a place off the middle column; a point at distance `1/3` from `(0, Ξ)` and lower than `Ξ`, `Ξ < V` |
| `cost_last` | PROVED | odd `n`, a follower column, ranks `1 ≤ k ≤ κ` |
| `price`, `stays` | PROVED | `Fix`; the leader was on a signal point and is now on a ray under a lower level, or under the same level |
| `wt_eq`, `wt_pos`, `wt_le` | PROVED | `Fix`, a follower; for `wt_le` a rank `1 ≤ k ≤ κ` |
| `Dear.few`, `FewPaid.mono` | PROVED | `Dear … η 4`; `FewPaid` for a smaller set |
| `bd_put`, `bd_led`, `bd_brk` | PROVED | `SevenOddSeveral.Bd`; one new target, of a follower or of the leader, within the bounds of `Bd`; for `bd_brk` instead `Fix`, no complete break, and a break (`Brk`) of a leader at rest |
| `three_far` | PROVED | `Fix`, three different followers |
| `Sk.yaa` | PROVED | `Sk` |
| `Sk.pat_fin`, `Sk.no_home` | PROVED | `Sk`, `Fix`, `D`; a pattern of all followers and the leader on the middle column; for `no_home` instead no complete break |
| `Sk.keep` | PROVED | `Sk`, `Fix`; one new target not below the lowest row: of `a`, still more than `η` below its row for `v`; or of a paid follower that is and stays above its row for `V`, at most at `v - 1`, with the leader on the middle column |
| `Sk.bill` | PROVED | `Sk`, `Fix`, `Af` for `q ≠ l`; the leader is now on a ray under a level lower than `V` |
| `Sk.called` | PROVED | `Sk`, `Fix`; a call of a follower at rest under a level `Ξ` from `v - η` to `V`, all others good for `Ξ`; what `Sk.call` gives; the leader keeps its height; a paid set for `Ξ` that covers the called ones; `Rd` or `Af` for `Ξ` |
| `serve` | PROVED | `Fix`; a good view of the leader beside the middle column, and it does not stay |
| `Sk.served` | PROVED | `Sk`, `Fix`, `D`; all followers good for `Ξ`; the leader goes on a ray under `Ξ`, and leaves its signal point only if the follower of this point is on its row |
| `Sk.fin_lead`, `Sk.fin_y` | PROVED | `Sk`; for `fin_lead` `Fix` and the leader on the middle column; for `fin_y` `Fin4` and a follower |
| `Sk.pick`, `Sk.tells`, `Sk.level`, `Sk.call`, `Sk.last` | PROVED | `Sk`, `Fix`, `D`; a visible good follower for `tells` and `level`; a *Look* for `call` and `last` |
| `Sk.move`, `Sk.foll`, `Sk.lead` | PROVED | `Sk`, `Fix`; `D`, no complete break and a *Look* for the last two (`0 < ρ` for followers) |
| `Sk.quiet`, `Sk.exit` | PROVED | the same, and `a` has a place more than `η` below its row; the leader beside the middle column for `quiet`; not `Fin4` for `exit` |
| `Sk.fin_dp` | PROVED | `Sk`, `Fix`, three colours or more, `Fin4`, the leader does not have the last rank |
| `Sk.fin_bt` | PROVED | `Sk`, `Fix`, three colours or more, `Fin4`, the leader has the last rank, **`P = ∅`** |
| `step` | PROVED | `Going`, `D`, `Sk` at `t`; no complete break and not `Fin4` at `t` |
| `no_end` | PROVED | `Going`, `D`, `Sk` at `s`; never `Fin4`, never at rest, no complete break; `4 + 2 (N + 1)` epochs |
| `sk_soon` | PROVED | `Going`, three colours or more, `D`, `Sk` at `s`; the leader does not have the last rank or every follower costs more than `η`; `time n (δ / α)` epochs |
| `sk_of` | PROVED | `Fix`, `0 ≤ η ≤ 1/8`, `Start η` |
| `sunk` (item 1, part) | PROVED | `Run`, odd `n ≥ 5`, three colours or more, `0 ≤ η ≤ 1/8`, `Start η`; **`D`, and the leader does not have the last rank or every follower costs more than `η`**; `time n (δ / α)` epochs |
| `numbers`; `two_of_three` | PROVED | none; three colours or more |
| `wt_seven`, `dear_seven`, `dear_one` | PROVED | `Fix`, `n = 7`, three colours |
| `sunk_seven` (items 1 and 2, part) | PROVED | `Run`, `n = 7`, three colours, `Start (3/50)`, **the leader does not have the last rank**; `time 7 (δ / α)` epochs |
| `sunk_seven_last` | PROVED | `Run`, `n = 7`, three colours, `Start (29/2000)`, any rank of the leader; `time 7 (δ / α)` epochs |
| a leader of the last rank, fewer than three others at rest, old targets more than `29/2000` below `v` | OPEN | a final phase with two followers off their rows is needed, see above |
| old targets of other followers between `3/50` and `1/10` below `v`, also for `n = 7` | OPEN | rule W allows them |
| `D` for other `n` | NOT PROVED, and false for many colours, see below | |
| item (2): a second follower with a far target that is not being served | OPEN | |
| item (3), a bound for the states with no far target or no place of a service | OPEN, no attempt | |
| that a run after an `Entry` comes to `Start` | NOT PROVED | |
| `SevenOddDrain.LooseDrain`, `SevenOddFresh.LooseMany`, `LooseLeft` | OPEN | |

For item (2): `sunk_seven` takes every target of `a` more than `3/50` below its row, so also those between `1/10` and `1/4`, under its other hypotheses.

## How much this covers (evidence, not a proof)

*The recorded states.*  The 67 states that #7521 recorded after an entry (`n = 7`, three colours, floating point, printed with three digits) were compared with the hypotheses of `sunk_seven`; no new search.  All 67 satisfy
`Start (3/50)`.  In 41 the leader does not have the last rank, and `sunk_seven` applies: 16 with no other follower at rest, 16 with one, 8 with two, 1 with three.  In the **other 26 the leader has the last rank**; there the
old targets are about `.051` or `.054` below `v`, so `sunk_seven_last` does not apply.  `SevenOddDrain.rested` covers one of the 26, and 25 stay open.

*The price.*  For seven robots and three colours the prices are about `.0147`, `.0339` and `.0464`, each for two columns, and the least sum of three is about `.0633`.  So the price is enough for `η = .06` but **not for
`1/10`**, the most that rule W allows.  For other teams the condition `D` was only computed, for odd `n < 200` and `n ≥ 2 κ + 1`.  With `η = .06` it holds for `κ = 3, …, 6` colours, fails for some `n` for `κ = 7, …, 10`,
and fails for nearly all `n` from `κ = 11` on.  With `η = 1/10` it fails for `n = 7, 9` at `κ = 3` and for nearly all `n` from `κ = 7` on.  A failure of `D` is not a counterexample: there this argument says nothing.

Limits.  "All robots rest" is said of one moment.  Two colours and even teams are not treated.  Import closure: 134 library modules.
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

namespace SevenOddSink

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff mix_abs same_col col_at pt_eq)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd LastSig)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Brk Sd Dn rad lead_see way_ray gd_two)
open SevenOddExact (Go Hm)
open SevenOddShort (goal cap)
open SevenOddMany (Fs Dp Sl Ex dg dg_lt dg_le has_low)
open SevenOddBottom (Bt)
open SevenOddFresh (tilt tilt_ne tilt_self)
open SevenOddSeveral (Bd)
open SevenOddTwo (cost)

/-! ## The price of a call -/

section price

variable {n m k k' : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {p z : ℝ × ℝ} {V Ξ t u : ℝ}

/-- The leader has been at `p` and is at `z`: on the same side, and at the same height and not further in as long as it is less than `2/5` out. -/
def Rl (p z : ℝ × ℝ) : Prop := 0 < p.1 * z.1 ∧ (|z.1| < 2 / 5 → |p.1| ≤ |z.1| ∧ z.2 = p.2)

theorem Rl.self (h : p.1 ≠ 0) : Rl p p := ⟨by have := sq_pos_of_ne_zero h; nlinarith, fun _ => ⟨le_rfl, rfl⟩⟩

/-- The price is least for the last rank. -/
theorem cost_last {κ : ℕ} (ho : Odd n) (hu : OnCol n u) (hf : Foll n u) (k1 : 1 ≤ k) (k2 : k ≤ κ) : cost n κ u κ ≤ cost n κ u k := by
  obtain ⟨N, s, N1, -, hN, hlt, -⟩ := SevenOddTwo.sig_form ho hu hf k1 k2
  obtain ⟨M, s', M1, -, hM, hlt', -⟩ := SevenOddTwo.sig_form ho hu hf (k1.trans k2) le_rfl
  have n1 : (0 : ℝ) < n := by obtain ⟨j, rfl⟩ := ho; positivity
  have κ1 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hle : ang n κ 0 u k ≤ ang n κ 0 u κ := by
    unfold ang
    have : (k : ℝ) ≤ κ := by exact_mod_cast k2
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨U, hU⟩ : ∃ U, U = Real.pi / (n * κ) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  unfold cost
  rw [← hU] at hN hM hlt hlt' ⊢
  have a1 : U ≤ ang n κ 0 u k := by rw [hN]; nlinarith
  have a2 : ang n κ 0 u κ < Real.pi / 2 := by rw [hM]; exact hlt'
  rw [Real.sin_sub_sin, Real.sin_sub_sin]
  have e1 : ∀ A : ℝ, (A - (A - U)) / 2 = U / 2 := fun A => by ring
  have e2 : ∀ A : ℝ, (A + (A - U)) / 2 = A - U / 2 := fun A => by ring
  rw [e1, e1, e2, e2]
  have h1 : 0 ≤ Real.sin (U / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h2 : Real.cos (ang n κ 0 u κ - U / 2) ≤ Real.cos (ang n κ 0 u k - U / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]

/-- **The price of a lower level**, for right and wrong calls: the leader was on a signal point of `q` under `V`, and is now on a ray under a lower level `Ξ`. -/
theorem price (C : Fix col x y e l) (hq : q ≠ l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card)
    (hp : p = sig n (palette col).card 0 V (x q).1 k) (hR : Rl p (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k') t) (hlow : Ξ < V) : Ξ + cost n (palette col).card (x q).1 k ≤ V := by
  obtain ⟨N, s, N1, hs, hN, hlt, hsig⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 k2
  obtain ⟨M, s', M1, hs', -, hlt', hsig'⟩ := SevenOddTwo.sig_form C.ho (C.onc hi) (C.fol hi) k1' k2'
  rw [hsig' Ξ] at ht
  rw [hsig V] at hp
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  unfold cost
  rw [hN]
  obtain ⟨U, hU⟩ : ∃ U, U = Real.pi / (n * (palette col).card) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  rw [← hU] at hlt hlt' hp ht ⊢
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have M1' : (1 : ℝ) ≤ M := by exact_mod_cast M1
  have cA : 0 < Real.cos (N * U) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hlt⟩
  have cB : 0 < Real.cos (M * U) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hlt'⟩
  have cB1 := Real.cos_le_one (M * U)
  have sB : 0 < Real.sin (M * U) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by linarith [Real.pi_pos])
  have as : ∀ {s : ℝ}, s = 1 ∨ s = -1 → |s| = 1 := fun h => by rcases h with rfl | rfl <;> simp
  have e1 : (x l).1 = t * (s' * (Real.cos (M * U) / 3)) := by rw [ht]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ - t * (Real.sin (M * U) / 3) := by rw [ht]; unfold onWay; simp only; ring
  have e3 : |(x l).1| = t * (Real.cos (M * U) / 3) := by
    rw [e1, abs_mul, abs_mul, as hs', abs_of_nonneg t0, abs_of_pos (by linarith)]; ring
  have e4 : |p.1| = Real.cos (N * U) / 3 := by rw [hp]; simp only; rw [abs_mul, as hs, abs_of_pos (by linarith)]; ring
  obtain ⟨h1, h2⟩ := hR.2 (by rw [e3]; nlinarith)
  rw [e3, e4] at h1
  have hle : Real.cos (N * U) ≤ t * Real.cos (M * U) := by linarith
  have hle' : Real.cos (N * U) ≤ Real.cos (M * U) := by nlinarith
  rw [hp, e2] at h2
  simp only at h2
  have hMN : M ≤ N := by
    by_contra h
    push Not at h
    have : (N : ℝ) < M := by exact_mod_cast h
    exact absurd hle' (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by nlinarith)))
  have hne : M ≠ N := fun h => by
    subst h
    have : 1 ≤ t := by by_contra h; nlinarith [not_le.1 h]
    have : t = 1 := le_antisymm t1 this
    rw [this] at h2; linarith
  have h8 : (M : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : M + 1 ≤ N)
  have h9 : Real.sin (M * U) ≤ Real.sin (N * U - U) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) (by linarith) (by nlinarith)
  nlinarith

/-- **At the same level the leader has not left the signal point.** -/
theorem stays (C : Fix col x y e l) (hq : q ≠ l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card)
    (hp : p = sig n (palette col).card 0 V (x q).1 k) (hR : Rl p (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ht : x l = onWay 0 V (sig n (palette col).card 0 V (x i).1 k') t) : t = 1 ∧ i = q ∧ k' = k ∧ x l = p := by
  obtain ⟨c1, c2, -, -, c5⟩ := C.facts hq k1 k2 hp
  obtain ⟨d1, d2, -, -, d5⟩ := C.facts (p := sig n (palette col).card 0 V (x i).1 k') hi k1' k2' rfl
  have e1 : (x l).1 = t * (sig n (palette col).card 0 V (x i).1 k').1 := by rw [ht]; unfold onWay; simp only; ring
  have e2 : (x l).2 = V + t * ((sig n (palette col).card 0 V (x i).1 k').2 - V) := by rw [ht]; rfl
  have r : rad V (x l) = t ^ 2 / 9 := by
    unfold rad at d1 ⊢; rw [e1, e2]; linear_combination t ^ 2 * d1
  have hlt : |(x l).1| < 2 / 5 := by
    rw [e1, abs_mul, abs_of_nonneg t0]; nlinarith [abs_nonneg (sig n (palette col).card 0 V (x i).1 k').1]
  obtain ⟨h1, h2⟩ := hR.2 hlt
  have hx : x l = p := pt_eq c1 (by have : (x l).1 ^ 2 + ((x l).2 - V) ^ 2 = t ^ 2 / 9 := r
                                    rw [this]; nlinarith) c2 h2.le h1 hR.1
  have ht1 : t = 1 := by rw [hx, c1] at r; nlinarith
  rw [ht1, onWay_one] at ht
  obtain ⟨h3, h4⟩ := C.dec hi hq k1' k2' k1 k2 ht (hx.trans hp)
  exact ⟨ht1, h3, h4, hx⟩

/-- A signal point under a lower level is not inside the circle of the signals. -/
theorem inside {P : ℝ × ℝ} (h1 : rad Ξ P = 1 / 9) (h2 : P.2 < Ξ) (h3 : Ξ < V) : 1 / 9 < rad V P := by
  unfold rad at h1 ⊢; nlinarith

/-- The price of the follower `j` at the last rank; it depends only on its column. -/
def wt (n κ : ℕ) (e : Fin n ≃ Fin n) (j : Fin n) : ℝ := cost n κ (((e j : ℕ) : ℝ) - half n) κ

theorem wt_eq (C : Fix col x y e l) (hj : j ≠ l) : wt n (palette col).card e j = cost n (palette col).card (x j).1 (palette col).card := by
  unfold wt; rw [col_at C.hc (C.inn hj)]

theorem wt_pos (C : Fix col x y e l) (hj : j ≠ l) : 0 < wt n (palette col).card e j := by
  rw [wt_eq C hj]
  exact SevenOddTwo.cost_pos C.ho (C.onc hj) (C.fol hj) ((rk_pos (mem_palette col j)).trans (rk_le _ _)) le_rfl

theorem wt_le (C : Fix col x y e l) (hj : j ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) : wt n (palette col).card e j ≤ cost n (palette col).card (x j).1 k := by
  rw [wt_eq C hj]; exact cost_last C.ho (C.onc hj) (C.fol hj) k1 k2

/-- **Any `n - d` followers together cost more than `η`.** -/
def Dear (n κ : ℕ) (e : Fin n ≃ Fin n) (l : Fin n) (η : ℝ) (d : ℕ) : Prop := ∀ Q : Finset (Fin n), (∀ j ∈ Q, j ≠ l) → n ≤ Q.card + d → η < ∑ j ∈ Q, wt n κ e j

/-- **Any `n - 4` followers together cost more than `η`, if the followers in `P` are among them.**  This is what the lemmas on `Sk` need, with `P` the followers whose calls are paid. -/
def FewPaid (n κ : ℕ) (e : Fin n ≃ Fin n) (l : Fin n) (η : ℝ) (P : Finset (Fin n)) : Prop :=
  ∀ Q : Finset (Fin n), P ⊆ Q → (∀ j ∈ Q, j ≠ l) → n ≤ Q.card + 4 → η < ∑ j ∈ Q, wt n κ e j

theorem Dear.few {κ : ℕ} {η : ℝ} (D : Dear n κ e l η 4) (P : Finset (Fin n)) : FewPaid n κ e l η P := fun Q _ => D Q

theorem FewPaid.mono {κ : ℕ} {η : ℝ} {P P' : Finset (Fin n)} (D : FewPaid n κ e l η P) (h : P ⊆ P') : FewPaid n κ e l η P' := fun Q hQ => D Q (h.trans hQ)

end price

/-! ## The state -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a q g : Fin n} {z : ℝ × ℝ} {v η V ρ Ξ M u : ℝ} {P : Finset (Fin n)} {k : ℕ}

/-- **The ways of the leader** when no call is unpaid: outwards; on the ray to a signal point under `V`, home only if the follower of this point is not above its row; or on the middle column, not up. -/
def Rd (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) : Prop :=
  ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧ (|(x l).1| < 2 / 5 → (y l).2 = (x l).2)) ∨
    (∃ p, p ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 V (signalFor col x 0 V p) t ∧ y l = onWay 0 V (signalFor col x 0 V p) t' ∧
      (t = 1 → t' = 1 ∨ (y p).2 ≤ V - rr col p - 1 / 2)) ∨
    ((x l).1 = 0 ∧ (y l).2 ≤ (x l).2 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2))

/-- **After the last call, of `q`**: the leader rests or goes outwards from the signal point. -/
def Af (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (q : Fin n) : Prop :=
  ∃ k p, 1 ≤ k ∧ k ≤ (palette col).card ∧ p = sig n (palette col).card 0 V (x q).1 k ∧ Rl p (x l) ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧
    (|(x l).1| < 2 / 5 → (y l).2 = (x l).2) ∧ (k = rr col q → V - rr col q - 1 / 2 ≤ (y q).2)

/-- The follower `j` is **good**: place and target are at most `η` below `v`, or it rests on its row for the level `V`. -/
def Fit (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (v η V : ℝ) (j : Fin n) : Prop := (v - η ≤ (x j).2 ∧ v - η ≤ (y j).2) ∨ Dn col x y V j

/-- **The state.**  `V` is the present level, `P` are the followers whose calls are paid, `q` is the follower of the last call (`q = l`: none), and `a` has the far old target.  Every other follower is good. -/
structure Sk (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (v η V : ℝ) (a : Fin n) (P : Finset (Fin n)) (q : Fin n) : Prop where
  e0 : 0 ≤ η
  e1 : η ≤ 1 / 8
  bd : Bd col x y l (v - η) a
  lv : v - η ≤ V ∧ V ≤ v
  fo : ∀ j, j ≠ l → (V - (palette col).card - 1 / 2 ≤ (x j).2 ∧ (x j).2 ≤ V) ∧ V - (palette col).card - 1 / 2 ≤ (y j).2 ∧ (y j).2 ≤ V
  xl : (x l).2 ≤ V ∧ (y l).2 ≤ V
  hh : |(x l).1| < 2 / 5 → V - 1 / 3 ≤ (x l).2 ∧ V - 1 / 3 ≤ (y l).2
  xa : (x a).2 ≤ V - rr col a - 1 / 2
  mv : ∀ j, j ≠ l → j ≠ a → (y j).2 ≤ (x j).2 ∨ (V - rr col j - 1 / 2 < (x j).2 ∧ V - rr col j - 1 / 2 < (y j).2 ∧ (y j).2 ≤ v - 1)
  gd : ∀ j, j ≠ l → j ≠ a → j ≠ q → j ∉ P → Fit col x y v η V j
  pl : ∀ j ∈ P, j ≠ l
  pay : ∑ j ∈ P, wt n (palette col).card e j ≤ v - V
  ld : (q = l ∧ Rd col x y l V) ∨ ((q ≠ l ∧ q ≠ a) ∧ Af col x y l V q)

/-- **The final phase can begin**: the leader is on the middle column, no follower is above its row, and `a` is at most `1/4` below or the leader has the last rank. -/
def Fin4 (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l a : Fin n) (V : ℝ) : Prop :=
  (x l).1 = 0 ∧ (∀ j, j ≠ l → (x j).2 ≤ V - rr col j - 1 / 2) ∧ (V - rr col a - 3 / 4 ≤ (x a).2 ∨ rr col l = (palette col).card)

/-- A new target of one follower keeps `Bd`. -/
theorem bd_put (I : Bd col x y l u a) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h1 : u - (palette col).card - 1 / 2 ≤ (y' i).2 ∧ (y' i).2 ≤ u + 1 / 2)
    (h2 : i = a → (y' i).2 < u - rr col a - 1 / 2) : Bd col x y' l u a := by
  refine ⟨I.al, I.ax, ?_, I.fx, fun j hj => ?_, I.xl, by rw [hy l hi.symm]; exact I.yl, by rw [hy l hi.symm]; exact I.sd, by rw [hy l hi.symm]; exact I.hh⟩
  · by_cases h : a = i
    · rw [h] at h2 ⊢; exact h2 rfl
    · rw [hy a h]; exact I.ay
  · by_cases h : j = i
    · rw [h]; exact h1
    · rw [hy j h]; exact I.fy j hj

theorem bd_led (I : Bd col x y l u a) (hy : ∀ j, j ≠ l → y' j = y j) (h1 : u - 3 * (palette col).card - 5 / 2 ≤ (y' l).2 ∧ (y' l).2 ≤ u + 1 / 2) (h2 : 0 ≤ (x l).1 * (y' l).1)
    (h3 : |(x l).1| ≤ 2 / 5 ∨ |(y' l).1| ≤ 2 / 5 → (u - 1 / 2 ≤ (x l).2 ∧ u - 1 / 2 ≤ (y' l).2) ∨
      ((y' l).2 = (x l).2 ∧ (x l).2 ≤ u - (palette col).card - 1 / 2 ∧ 2 / 5 ≤ |(y' l).1| ∧ |(y' l).1| ≤ |(x l).1|)) : Bd col x y' l u a :=
  ⟨I.al, I.ax, by rw [hy a I.al]; exact I.ay, I.fx, fun j hj => by rw [hy j hj]; exact I.fy j hj, I.xl, h1, h2, h3⟩

/-- A break of the leader keeps `Bd` (the case of a break in `SevenOddSeveral.Bd.lead`, without two robots in the band). -/
theorem bd_brk (I : Bd col x y l u a) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l ρ (y' l)) (K : Brk col x l (y' l)) : Bd col x y' l u a := by
  have k1 := I.k1
  have high : |(x l).1| ≤ 2 / 5 → u - 1 / 2 ≤ (x l).2 := fun hx => by
    rcases I.hh (.inl hx) with ⟨p, -⟩ | ⟨-, p2, p3, -⟩
    · exact p
    exfalso
    rw [hyl] at p3
    refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun g hg => ?_⟩)
    · obtain ⟨rfl, rfl⟩ := C.ld hb
      exact ⟨by rw [offs_mid]; exact le_antisymm hx p3, rfl⟩
    · linarith [(I.fx g ((foll_iff C.ho C.hn C.hc C.hl).1 hg)).1]
  have near : (x l).1 ≠ 0 → Snd col x l → |(x l).1| ≤ 1 / 3 := fun h0 h => by
    obtain ⟨-, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
    exact (C.ray hq t0 t1 ht).2.2.2
  refine bd_led I hy ⟨?_, K.le.trans I.xl.2⟩ ?_ fun hp => ?_
  · have := K.ge (u - (palette col).card - 1 / 2) (fun j hj => (I.fx j hj).1) (by linarith [I.xl.1])
    linarith
  · by_cases h0 : (x l).1 = 0
    · rw [h0, zero_mul]
    · exact (K.out h0).side.le
  by_cases hx : |(x l).1| ≤ 2 / 5
  · left
    have p := high hx
    refine ⟨p, ?_⟩
    rcases hx.lt_or_eq with hlt | heq
    · by_contra hlt'
      have := K.dn hlt (by linarith [not_le.1 hlt']) a I.al
      linarith [I.ax]
    · have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at heq; norm_num at heq
      rcases K.bk (.inl hx) with h | ⟨h, -⟩ | ⟨-, h, -⟩
      · exact absurd ((K.out h0).far heq.ge) (not_le.2 h)
      · rw [h]; exact p
      · rw [h]; exact p
  · rw [not_le] at hx
    have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at hx; norm_num at hx
    have hz := hp.resolve_left (not_le.2 hx)
    have hfa := (K.out h0).far hx.le
    obtain ⟨β, s, w, t, -, -, hw, ⟨e1, e2⟩, -, hB⟩ := SevenOddExact.breaks_home C (fun h => by linarith [near h0 h]) hW
      (fun H h => by have := (h.2.1 0 l C.hl).1.2; rw [offs_mid] at this; linarith) hT
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, ht⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ht⟩⟩⟩
    · exact absurd h hx.ne'
    · exact .inr ⟨by rw [e2, ht]; ring, by linarith [hw a I.al, I.ax], hfa, hz.trans hx.le⟩
    · exact absurd h.1 (not_lt.2 hx.le)
    · rw [e1, ht] at hz; simp only [sub_self, mul_zero, add_zero] at hz; linarith

/-- Three followers are not equally far out. -/
theorem three_far (C : Fix col x y e l) {b c d : Fin n} (hb : b ≠ l) (hc : c ≠ l) (hd : d ≠ l) (h1 : b ≠ c) (h2 : b ≠ d) (h3 : c ≠ d)
    (e1 : |(x b).1| = |(x c).1|) (e2 : |(x b).1| = |(x d).1|) : False := by
  have key : ∀ {f g}, f ≠ l → g ≠ l → (x f).1 = (x g).1 → f = g := fun hf hg h => same_col C.hc (C.inn hf) (C.inn hg) h
  rcases abs_eq_abs.1 e1 with h | h
  · exact h1 (key hb hc h)
  rcases abs_eq_abs.1 e2 with h' | h'
  · exact h2 (key hb hd h')
  · exact h3 (key hc hd (by linarith))

namespace Sk

variable (I : Sk col x y e l v η V a P q) (C : Fix col x y e l) (D : FewPaid n (palette col).card e l η P)
include I

theorem yaa : (y a).2 < v - η - rr col a - 1 / 2 := I.bd.ay

include D in
/-- **A good follower other than `i`.** -/
theorem pick (i : Fin n) : ∃ g, g ≠ i ∧ (g ≠ l ∧ g ≠ a) ∧ (g ≠ q ∧ g ∉ P) ∧ Fit col x y v η V g := by
  have hc : P.card + 4 < n := by
    by_contra h
    have := D P Finset.Subset.rfl I.pl (not_lt.1 h)
    linarith [I.pay, I.lv.1]
  obtain ⟨g, hg⟩ : ∃ g, g ∉ insert i (insert l (insert a (insert q P))) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (fun g _ => h g : (Finset.univ : Finset (Fin n)) ⊆ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_insert_le i (insert l (insert a (insert q P)))
    have h3 := Finset.card_insert_le l (insert a (insert q P))
    have h4 := Finset.card_insert_le a (insert q P)
    have h5 := Finset.card_insert_le q P
    omega
  simp only [Finset.mem_insert, not_or] at hg
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  exact ⟨g, g1, ⟨g2, g3⟩, ⟨g4, g5⟩, I.gd g g2 g3 g4 g5⟩

/-- What a good follower says about a level that is good for it, with the leader at most `1/3` below. -/
theorem tells (hF : Fit col x y v η V g) (hg : Gd col x Ξ g) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (hlt : |(x l).1| < 2 / 5) :
    ((v - η ≤ (x g).2 ∧ v - η ≤ (y g).2) ∧ (x g).2 = Ξ) ∨ (Dn col x y V g ∧ Ξ = V) := by
  have r := rr_one col g
  have e1 := I.e1
  have hl := (I.hh hlt).1
  have h3 := I.xl.1
  have h4 := I.lv
  simp only [Gd, row_eq] at hg
  rcases hF with h | h
  · left
    refine ⟨h, hg.resolve_right fun h' => by linarith [h.1]⟩
  · right
    refine ⟨h, ?_⟩
    have h5 := h.2
    rw [row_eq] at h5
    rcases hg with hg | hg <;> linarith

include D

/-- **The level**: between `v - η` and `V`, and every good follower that is seen is on it or fixes it. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (hlt : |(x l).1| < 2 / 5) :
    (v - η ≤ Ξ ∧ Ξ ≤ V) ∧ (∀ g, g ≠ l → g ≠ i → Fit col x y v η V g → ((v - η ≤ (x g).2 ∧ v - η ≤ (y g).2) ∧ (x g).2 = Ξ) ∨ (Dn col x y V g ∧ Ξ = V)) ∧
      (i ≠ a → (x a).2 = Ξ - rr col a - 1 / 2) := by
  have key : ∀ g, g ≠ l → g ≠ i → Fit col x y v η V g → _ := fun g g1 g2 g3 => I.tells g3 (hG g g1 g2) h1 h2 hlt
  have hr : v - η ≤ Ξ ∧ Ξ ≤ V := by
    obtain ⟨g, g1, ⟨g2, g3⟩, -, g5⟩ := I.pick D i
    rcases key g g2 g1 g5 with ⟨⟨h, -⟩, h'⟩ | ⟨-, h⟩
    · rw [← h']; exact ⟨h, (I.fo g g2).1.2⟩
    · rw [h]; exact ⟨I.lv.1, le_rfl⟩
  refine ⟨hr, key, fun hia => ?_⟩
  have h := hG a I.bd.al (Ne.symm hia)
  have r := rr_one col a
  simp only [Gd, row_eq] at h
  exact h.resolve_left fun h => by linarith [I.bd.ax]

include C

/-- **A call**: the level is between `v - η` and `V`. -/
theorem call (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (hρ : 0 < ρ) (hT : Turn col x i ρ z) (hz : z ≠ x i) :
    ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k ∧ (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) ∧ (x i).2 ≤ Ξ ∧
      Ξ - k - 1 / 2 ≤ z.2 ∧ z.2 < (x i).2 ∧ (z.2 = Ξ - k - 1 / 2 ∨ ρ ≤ (x i).2 - z.2) ∧ (v - η ≤ Ξ ∧ Ξ ≤ V) ∧
      (∀ g, g ≠ l → g ≠ i → Fit col x y v η V g → ((v - η ≤ (x g).2 ∧ v - η ≤ (y g).2) ∧ (x g).2 = Ξ) ∨ (Dn col x y V g ∧ Ξ = V)) ∧
      (i ≠ a → (x a).2 = Ξ - rr col a - 1 / 2) := by
  have hL : Look col x i z := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  rcases goal C hi hW hT hz with ⟨h, -⟩ | ⟨-, Ξ, k, k1, k2, hs, hd⟩
  · exact absurd h h0
  obtain ⟨Ξ', k', p1, p2, p3, hG, -, z0, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
  obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
  subst ek
  have eΞ : Ξ = Ξ' := by
    have := congrArg Prod.snd (hs.symm.trans p3)
    unfold sig at this; simp only at this; linarith
  subst eΞ
  obtain ⟨-, c2, c3, -, c5⟩ := C.facts hi k1 k2 hs
  obtain ⟨l1, l2, l3⟩ := I.level D hG (by linarith) c2.le (by linarith)
  unfold row at z2 hd
  have hlt : z.2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
  refine ⟨Ξ, k, k1, k2, hs, hG, z0, by linarith, hlt, hd.imp (fun h => by linarith) fun h => ?_, l1, l2, l3⟩
  have : ρ ≤ |z.2 - (x i).2| := (sq_le_sq₀ hρ.le (abs_nonneg _)).1 (by rwa [sq_abs])
  rwa [abs_of_neg (by linarith), neg_sub] at this

/-- **A last signal** while the leader is on the middle column: the final phase can begin, or `a` stays far below, or a called follower moves above its row. -/
theorem last (h0 : (x l).1 = 0) (hi : i ≠ l) (hyi : y i = x i) (hz : z ≠ x i) (hL : LastSig col x l i z M k) :
    Fin4 col x l a V ∨ (V - (palette col).card - 1 / 2 ≤ z.2 ∧ ((i = a ∧ z.2 < v - η - rr col a - 1 / 2) ∨
      ((i ≠ a ∧ i ∈ P) ∧ V - rr col i - 1 / 2 < (x i).2 ∧ V - rr col i - 1 / 2 < z.2 ∧ z.2 ≤ v - 1))) := by
  have e1 := I.e1
  have e0 := I.e0
  have hv := I.lv
  have ra := rr_one col a
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hL.k1
  have k2 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast hL.k2
  obtain ⟨o1, o2⟩ := hL.own
  obtain ⟨n1, n2⟩ := hL.new
  have xa := I.xa
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, _, _, -, -, -, hR, -⟩
    · exact h
    · have := hR.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  -- nobody is off its row together with two others that are
  have off : ∀ {b c}, b ≠ c → (b ≠ l ∧ b ≠ i) → (c ≠ l ∧ c ≠ i) → (x b).2 ≠ M - rr col b → (x c).2 ≠ M - rr col c → False := fun {b c} hbc hb hc h1 h2 => by
    by_cases hx : (x i).2 = M - k
    · have hd := hL.down (by
        rw [hx]; exact lt_of_le_of_ne n2 fun h => hz (Prod.ext hL.side (by rw [h, hx])))
      exact three_far C hi hb.1 hc.1 hb.2.symm hc.2.symm hbc (hd.2.2.1 b hb.1 hb.2 h1).symm (hd.2.2.1 c hc.1 hc.2 h2).symm
    · exact three_far C hi hb.1 hc.1 hb.2.symm hc.2.symm hbc (hL.pair hx b hb.1 hb.2 h1).symm (hL.pair hx c hc.1 hc.2 h2).symm
  obtain ⟨g, g1, ⟨g2, g3⟩, -, g5⟩ := I.pick D i
  have rg := rr_one col g
  obtain ⟨p1, p2⟩ := hL.pat.1 g ⟨g2, g1⟩
  by_cases hia : i = a
  · subst hia
    have ha := I.yaa
    rw [hyi] at ha
    rcases g5 with ⟨h, -⟩ | ⟨-, h⟩
    · right
      have h3 := (I.fo g g2).1.2
      have k3 : rr col g + rr col i < k := by
        have : ((rr col g : ℕ) : ℝ) + (rr col i : ℕ) < k := by linarith
        exact_mod_cast this
      have k3 : ((rr col g : ℕ) : ℝ) + (rr col i : ℕ) + 1 ≤ k := by exact_mod_cast k3
      exact ⟨by linarith, .inl ⟨rfl, by linarith⟩⟩
    rw [row_eq] at h
    have k3 : rr col i ≤ k := by
      have : ((rr col i : ℕ) : ℝ) < k + 1 := by linarith
      have : rr col i < k + 1 := by exact_mod_cast this
      omega
    obtain ⟨g', g1', ⟨g2', g3'⟩, -, g5'⟩ := I.pick D g
    obtain ⟨p1', p2'⟩ := hL.pat.1 g' ⟨g2', g3'⟩
    have rg' := rr_one col g'
    rcases g5' with ⟨h', -⟩ | ⟨-, h'⟩
    · linarith
    rw [row_eq] at h'
    have hM : M = V - 1 / 2 := by
      by_contra hM
      exact off g1'.symm ⟨g2, g1⟩ ⟨g2', g3'⟩ (fun h1 => hM (by linarith)) fun h1 => hM (by linarith)
    rcases k3.eq_or_lt with h4 | h4
    · left
      have h4 : ((rr col i : ℕ) : ℝ) = k := by exact_mod_cast h4
      refine ⟨h0, fun j hj => ?_, .inl (by linarith)⟩
      by_cases hji : j = i
      · rw [hji]; linarith
      · linarith [(hL.pat.1 j ⟨hj, hji⟩).2]
    · have h4 : ((rr col i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h4
      by_cases h5 : V - (palette col).card - 1 / 2 ≤ z.2
      · exact .inr ⟨h5, .inl ⟨rfl, by linarith⟩⟩
      · left
        have := (I.fo i hi).1.1
        have hd := hL.down (by linarith [not_le.1 h5])
        have h6 : (palette col).card < k + 1 := by
          have : (((palette col).card : ℕ) : ℝ) < k + 1 := by linarith [not_le.1 h5]
          exact_mod_cast this
        refine ⟨h0, fun j hj => ?_, .inr (by rw [← hd.1]; have := hL.k2; omega)⟩
        by_cases hji : j = i
        · rw [hji]; exact xa
        · linarith [(hL.pat.1 j ⟨hj, hji⟩).2]
  · obtain ⟨q1, q2⟩ := hL.pat.1 a ⟨I.bd.al, Ne.symm hia⟩
    rcases g5 with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    rw [row_eq] at h
    have hM : M = V - 1 / 2 := by
      by_contra hM
      exact off g3 ⟨g2, g1⟩ ⟨I.bd.al, Ne.symm hia⟩ (fun h1 => hM (by linarith)) fun h1 => hM (le_antisymm (by linarith) (by linarith))
    by_cases h4 : rr col i ≤ k
    · left
      have h4 : ((rr col i : ℕ) : ℝ) ≤ k := by exact_mod_cast h4
      refine ⟨h0, fun j hj => ?_, .inl (by linarith)⟩
      by_cases hji : j = i
      · rw [hji]; linarith
      · linarith [(hL.pat.1 j ⟨hj, hji⟩).2]
    · right
      have h4 : (k : ℝ) + 1 ≤ rr col i := by exact_mod_cast (not_le.1 h4)
      have r2 : ((rr col i : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
      refine ⟨by linarith, .inr ⟨⟨hia, by_contra fun hP => ?_⟩, by linarith, by linarith, by linarith⟩⟩
      rcases I.gd i hi hia (by rw [ql]; exact hi) hP with ⟨h5, -⟩ | ⟨-, h5⟩
      · linarith
      · rw [row_eq] at h5; linarith

/-- **A pattern of all followers**: the final phase can begin. -/
theorem pat_fin (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l) M) : Fin4 col x l a V := by
  have e1 := I.e1
  have hv := I.lv
  have xa := I.xa
  have ra := rr_one col a
  obtain ⟨q1, q2⟩ := hP.1 a I.bd.al
  obtain ⟨g, g1, ⟨g2, g3⟩, -, g5⟩ := I.pick D l
  obtain ⟨g', g1', ⟨g2', g3'⟩, -, g5'⟩ := I.pick D g
  have rg := rr_one col g
  have rg' := rr_one col g'
  obtain ⟨p1, p2⟩ := hP.1 g g2
  obtain ⟨p1', p2'⟩ := hP.1 g' g2'
  rcases g5 with ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  rcases g5' with ⟨h', -⟩ | ⟨-, h'⟩
  · linarith
  rw [row_eq] at h h'
  have hM : M = V - 1 / 2 := by
    by_contra hM
    have o1 : (x a).2 ≠ M - rr col a := fun h1 => hM (le_antisymm (by linarith) (by linarith))
    have o2 : (x g).2 ≠ M - rr col g := fun h1 => hM (by linarith)
    have o3 : (x g').2 ≠ M - rr col g' := fun h1 => hM (by linarith)
    exact three_far C I.bd.al g2 g2' (Ne.symm g3) (Ne.symm g3') (Ne.symm g1') (hP.2 a g I.bd.al g2 o1 o2) (hP.2 a g' I.bd.al g2' o1 o3)
  exact ⟨h0, fun j hj => by linarith [(hP.1 j hj).2], .inl (by linarith)⟩

omit D in
/-- **No homecoming.** -/
theorem no_home (D : FewPaid n (palette col).card e l η P) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) {H : ℝ} (h1 : ∀ j, j ≠ l → (x j).2 = H)
    (h2 : |(x l).1| ≤ 2 / 5) (h3 : (x l).2 = H + |(x l).1| / 4) : False := by
  have hx := I.xa
  have ra := rr_one col a
  have hH := h1 a I.bd.al
  rcases h2.lt_or_eq with h | h
  · have := (I.hh h).1
    linarith
  · refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
    · obtain ⟨rfl, rfl⟩ := C.ld hb
      exact ⟨by rw [offs_mid]; exact h, rfl⟩
    · rw [h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), h3, h]; linarith

omit D C in
/-- The level is the same, and `a` or a called follower has a new target. -/
theorem keep (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (C : Fix col x y e l) (h1 : V - (palette col).card - 1 / 2 ≤ (y' i).2)
    (h2 : (i = a ∧ (y' i).2 < v - η - rr col a - 1 / 2) ∨
      ((i ≠ a ∧ i ∈ P) ∧ V - rr col i - 1 / 2 < (x i).2 ∧ V - rr col i - 1 / 2 < (y' i).2 ∧ (y' i).2 ≤ v - 1 ∧ (x l).1 = 0)) : Sk col x y' e l v η V a P q := by
  have e1 := I.e1
  have e0 := I.e0
  have hv := I.lv
  have ra := rr_one col a
  have hyl := hy l hi.symm
  have up : (y' i).2 ≤ v - 1 := by
    rcases h2 with ⟨-, h⟩ | ⟨-, -, -, h, -⟩
    · linarith
    · exact h
  have ne : ∀ {j}, j ≠ a → j ∉ P → j ≠ i := fun ha hP h => by
    rcases h2 with ⟨h', -⟩ | ⟨⟨-, h'⟩, -⟩
    · exact ha (h.trans h')
    · exact hP (h ▸ h')
  refine ⟨I.e0, I.e1, bd_put I.bd hi hy ⟨by linarith, by linarith⟩ fun h => ?_, I.lv, fun j hj => ⟨(I.fo j hj).1, ?_⟩, by rw [hyl]; exact I.xl, by rw [hyl]; exact I.hh, I.xa,
    fun j j1 j2 => ?_, fun j j1 j2 j3 j4 => ?_, I.pl, I.pay, ?_⟩
  · rcases h2 with ⟨-, h⟩ | ⟨⟨h', -⟩, -⟩
    · exact h
    · exact absurd h h'
  · by_cases h : j = i
    · rw [h]; exact ⟨h1, by linarith⟩
    · rw [hy j h]; exact (I.fo j hj).2
  · by_cases h : j = i
    · rcases h2 with ⟨h', -⟩ | ⟨-, a1, a2, a3, -⟩
      · exact absurd (h.trans h') j2
      · rw [h]; exact .inr ⟨a1, a2, a3⟩
    · rw [hy j h]; exact I.mv j j1 j2
  · have := I.gd j j1 j2 j3 j4
    unfold Fit Dn at this ⊢
    rw [hy j (ne j2 j4)]; exact this
  · rcases I.ld with ⟨h, h'⟩ | ⟨⟨h, h'⟩, k, p, k1, k2, hp, hR, hO, hz, hq⟩
    · left
      refine ⟨h, ?_⟩
      unfold Rd at h' ⊢
      rw [hyl]
      refine h'.imp_right (Or.imp_left ?_)
      rintro ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2, b3⟩
      refine ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2, fun ht => ?_⟩
      by_cases hpi : p = i
      · right
        rcases h2 with ⟨h', h3⟩ | ⟨-, -, -, -, h3⟩
        · rw [hpi, h']; rw [h'] at h3; linarith
        · exfalso
          rw [b1, ht, onWay_one] at h3
          exact (C.facts (p := signalFor col x 0 V p) (Ξ := V) hp (rk_pos (mem_palette col p)) (rk_le _ _) rfl).2.2.2.1 h3
      · rw [hy p hpi]; exact b3 ht
    · right
      have hqi : q ≠ i := fun hqi => by
        rcases h2 with ⟨h3, -⟩ | ⟨-, -, -, -, h3⟩
        · exact h' (hqi.trans h3)
        · have := hR.1; rw [h3, mul_zero] at this; exact lt_irrefl _ this
      exact ⟨⟨h, h'⟩, k, p, k1, k2, hp, hR, by rw [hyl]; exact hO, by rw [hyl]; exact hz, by rw [hy q hqi]; exact hq⟩

omit D in
/-- **The bill** when the level has gone down after a call of `q`. -/
theorem bill (hq : q ≠ l) (hA : Af col x y l V q) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k) t) (hlt : Ξ < V) :
    (∀ j ∈ insert q P, j ≠ l) ∧ ∑ j ∈ insert q P, wt n (palette col).card e j ≤ v - Ξ := by
  obtain ⟨k', p, k1', k2', hp, hR, -⟩ := hA
  have h1 := price C hq hi k1' k2' k1 k2 hp hR t0 t1 ht hlt
  have h2 := wt_le C hq k1' k2'
  have h3 := I.pay
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hj with h | h
    · rw [h]; exact hq
    · exact I.pl j h
  · by_cases h : q ∈ P
    · rw [Finset.insert_eq_of_mem h]; linarith
    · rw [Finset.sum_insert h]; linarith

omit D in
/-- **The state after a call** under the level `Ξ`, of `a` or of another follower. -/
theorem called {Q : Finset (Fin n)} {g : Fin n} (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hxi : (x i).2 ≤ Ξ)
    (z1 : Ξ - k - 1 / 2 ≤ (y' i).2) (z2 : (y' i).2 < (x i).2) (hr : v - η ≤ Ξ ∧ Ξ ≤ V)
    (hin : ∀ g, g ≠ l → g ≠ i → Fit col x y v η V g → ((v - η ≤ (x g).2 ∧ v - η ≤ (y g).2) ∧ (x g).2 = Ξ) ∨ (Dn col x y V g ∧ Ξ = V))
    (han : i ≠ a → (x a).2 = Ξ - rr col a - 1 / 2) (hyl : (y l).2 = (x l).2) (hpl : ∀ j ∈ Q, j ≠ l) (hpay : ∑ j ∈ Q, wt n (palette col).card e j ≤ v - Ξ)
    (hcov : ∀ j, j ≠ l → j ≠ a → j ≠ g → j ∉ Q → j ≠ i ∧ j ≠ q ∧ j ∉ P)
    (hld : (g = l ∧ Rd col x y' l Ξ) ∨ ((g ≠ l ∧ g ≠ a) ∧ Af col x y' l Ξ g)) : Sk col x y' e l v η Ξ a Q g := by
  have e1 := I.e1
  have e0 := I.e0
  have hv := I.lv
  have hylq := hy l hi.symm
  have k2' : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨-, c2, c3, -, c5⟩ := C.facts hi k1 k2 hs
  have ha := I.yaa
  have ra := rr_one col a
  have hle : ∀ j, j ≠ l → (x j).2 ≤ Ξ := fun j hj => by
    by_cases h : j = i
    · rw [h]; exact hxi
    · have := hG j hj h
      have := rr_one col j
      simp only [Gd, row_eq] at *
      rcases ‹_ ∨ _› with h | h <;> linarith
  refine ⟨I.e0, I.e1, bd_put I.bd hi hy ⟨by linarith, by linarith⟩ fun h => ?_, ⟨hr.1, hr.2.trans hv.2⟩, fun j hj => ⟨⟨by linarith [(I.fo j hj).1.1], hle j hj⟩, ?_⟩,
    by rw [hylq, hyl]; exact ⟨c2.le, c2.le⟩, fun _ => by rw [hylq, hyl]; exact ⟨c3.le, c3.le⟩, ?_, fun j j1 j2 => ?_, fun j j1 j2 j3 j4 => ?_, hpl, hpay, hld⟩
  · rw [← h, hyi] at ha; rw [← h]; linarith
  · by_cases h : j = i
    · rw [h]; exact ⟨by linarith, by linarith⟩
    · rw [hy j h]
      refine ⟨by linarith [(I.fo j hj).2.1], ?_⟩
      by_cases h' : j = a
      · rw [h']; linarith
      · rcases I.mv j hj h' with h | ⟨-, -, h⟩
        · exact h.trans (hle j hj)
        · linarith
  · by_cases h : i = a
    · rw [← h, hyi] at ha; rw [← h]; linarith
    · exact (han h).le
  · by_cases h : j = i
    · rw [h]; exact .inl z2.le
    · rw [hy j h]; exact (I.mv j j1 j2).imp_right fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hcov j j1 j2 j3 j4
    unfold Fit Dn
    rw [hy j h1]
    rcases hin j j1 h1 (I.gd j j1 j2 h2 h3) with ⟨h, -⟩ | ⟨h, h'⟩
    · exact .inl h
    · rw [h']; exact .inr h

/-- What one *Look* gives: the final phase can begin, or the state stays, for some level.  After `a` has landed no good follower is called. -/
def Go1 (col : Fin n → Fin m) (x y' : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (v η V : ℝ) (a : Fin n) (P : Finset (Fin n)) (q : Fin n) : Prop :=
  Fin4 col x l a V ∨ ∃ V' P' q', Sk col x y' e l v η V' a P' q' ∧ P ⊆ P' ∧ ((x a).2 < v - η - rr col a - 1 / 2 → ∀ g, g ≠ l → g ≠ q → g ∉ P → g ≠ q' ∧ g ∉ P')

/-- **A follower looks.** -/
theorem foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x i ρ (y' i)) : Go1 col x y' e l v η V a P q := by
  have hyl := hy l hi.symm
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, I, Finset.Subset.rfl, fun _ g _ h1 h2 => ⟨h1, h2⟩⟩
  by_cases h0 : (x l).1 = 0
  · have hL : Look col x i (y' i) := by
      obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
    obtain ⟨M, k, hL⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    rcases I.last C D h0 hi hyi hz hL with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨V, P, q, I.keep hi hy C h1 (h2.imp_right fun ⟨b1, b2, b3, b4⟩ => ⟨b1, b2, b3, b4, h0⟩), Finset.Subset.rfl, fun _ g _ h1 h2 => ⟨h1, h2⟩⟩
  obtain ⟨Ξ, k, k1, k2, hs, hG, hxi, z1, z2, -, hr, hin, han⟩ := I.call C D hW h0 hi hρ hT hz
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts hi k1 k2 hs
  have ra := rr_one col a
  have hs1 : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k) 1 := by rw [onWay_one]; exact hs
  have hlt5 : |(x l).1| < 2 / 5 := by linarith
  right
  -- the leader is on its way outwards
  have hO : (Out (x l) (y l) (fun _ : Fin n => False) x ∧ (y l).2 = (x l).2) := by
    rcases I.ld with ⟨-, ⟨-, h1, h2⟩ | ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2, b3⟩ | ⟨h, -⟩⟩ | ⟨-, _, _, -, -, -, -, h1, h2, -⟩
    · exact ⟨h1, h2 hlt5⟩
    · have r0 := (C.ray hp t0 t1 b1).1
      have hΞ : Ξ = V := by
        by_contra h
        have := inside c1 c2 (lt_of_le_of_ne hr.2 h)
        rw [r0] at this; nlinarith
      rw [hΞ] at c1 hs z1
      rw [c1] at r0
      have ht : t = 1 := by nlinarith
      have hx : x l = signalFor col x 0 V p := by rw [b1, ht, onWay_one]
      obtain ⟨rfl, rfl⟩ := C.dec hi hp k1 k2 (rk_pos (mem_palette col p)) (rk_le _ _) hs hx
      rcases b3 ht with h | h
      · have : y l = x l := by rw [b1, b2, h, ht]
        rw [this]; exact ⟨Out.self c4, rfl⟩
      · rw [hyi] at h
        change V - ((rr col i : ℕ) : ℝ) - 1 / 2 ≤ _ at z1
        linarith
    · exact absurd h c4
    · exact ⟨h1, h2 hlt5⟩
  have hAf : i ≠ a → Af col x y' l Ξ i := fun hia => ⟨k, x l, k1, k2, hs, Rl.self c4, by rw [hyl]; exact hO.1, fun _ => by rw [hyl]; exact hO.2, fun h => by rw [← h]; exact z1⟩
  have hRd : Rd col x y' l Ξ := .inl ⟨c4, by rw [hyl]; exact hO.1, fun _ => by rw [hyl]; exact hO.2⟩
  have low : i ≠ a → ¬ (x a).2 < v - η - rr col a - 1 / 2 := fun h h' => by rw [han h] at h'; linarith [hr.1]
  rcases I.ld with ⟨hql, -⟩ | ⟨⟨hql, hqa⟩, hA⟩
  · have hpay : ∑ j ∈ P, wt n (palette col).card e j ≤ v - Ξ := by linarith [I.pay, hr.2]
    by_cases hia : i = a
    · exact ⟨Ξ, P, l, I.called C hi hyi hy k1 k2 hs hG hxi z1 z2 hr hin han hO.2 I.pl hpay (fun j j1 j2 _ j4 => ⟨fun h => j2 (h.trans hia), by rw [hql]; exact j1, j4⟩) (.inl ⟨rfl, hRd⟩),
        Finset.Subset.rfl, fun _ g g1 _ g3 => ⟨g1, g3⟩⟩
    · exact ⟨Ξ, P, i, I.called C hi hyi hy k1 k2 hs hG hxi z1 z2 hr hin han hO.2 I.pl hpay (fun j j1 _ j3 j4 => ⟨j3, by rw [hql]; exact j1, j4⟩) (.inr ⟨⟨hi, hia⟩, hAf hia⟩),
        Finset.Subset.rfl, fun h => absurd h (low hia)⟩
  · rcases hr.2.lt_or_eq with hlt | heq
    · obtain ⟨b1, b2⟩ := I.bill C hql hA hi k1 k2 zero_le_one le_rfl hs1 hlt
      by_cases hia : i = a
      · refine ⟨Ξ, insert q P, l, I.called C hi hyi hy k1 k2 hs hG hxi z1 z2 hr hin han hO.2 b1 b2 (fun j j1 j2 _ j4 => ?_) (.inl ⟨rfl, hRd⟩), Finset.subset_insert _ _, fun _ g g1 g2 g3 => ⟨g1, ?_⟩⟩
        · rw [Finset.mem_insert, not_or] at j4
          exact ⟨fun h => j2 (h.trans hia), j4⟩
        · rw [Finset.mem_insert, not_or]; exact ⟨g2, g3⟩
      · refine ⟨Ξ, insert q P, i, I.called C hi hyi hy k1 k2 hs hG hxi z1 z2 hr hin han hO.2 b1 b2 (fun j _ _ j3 j4 => ?_) (.inr ⟨⟨hi, hia⟩, hAf hia⟩), Finset.subset_insert _ _, fun h => absurd h (low hia)⟩
        rw [Finset.mem_insert, not_or] at j4
        exact ⟨j3, j4⟩
    · obtain ⟨k', p, k1', k2', hp, hR, -⟩ := hA
      rw [heq] at hs1
      obtain ⟨-, hiq, -, -⟩ := stays C hql hi k1' k2' k1 k2 hp hR zero_le_one le_rfl hs1
      have hia : i ≠ a := by rw [hiq]; exact hqa
      exact ⟨Ξ, P, i, I.called C hi hyi hy k1 k2 hs hG hxi z1 z2 hr hin han hO.2 I.pl (by rw [heq]; exact I.pay) (fun j _ _ j3 j4 => ⟨j3, by rw [← hiq]; exact j3, j4⟩)
        (.inr ⟨⟨hi, hia⟩, hAf hia⟩), Finset.Subset.rfl, fun h => absurd h (low hia)⟩

/-- **When `a` has landed and the leader is beside the middle column, no other follower gets a new target.** -/
theorem quiet (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (hx : (x a).2 < v - η - rr col a - 1 / 2) (hi : i ≠ l) (hia : i ≠ a) (hρ : 0 < ρ)
    (hT : Turn col x i ρ z) : z = x i := by
  by_contra hz
  obtain ⟨Ξ, k, -, -, -, -, -, -, -, -, hr, -, han⟩ := I.call C D hW h0 hi hρ hT hz
  rw [han hia] at hx; linarith [hr.1]

end Sk

/-- **What the leader does in a good view beside the middle column**: it is on a ray under the level of this view, and leaves a signal point only if its follower is on its row. -/
theorem serve (C : Fix col x y e l) (h0 : (x l).1 ≠ 0) (hS : Snd col x l) (hSd : Sd col x l z) (hz : z ≠ x l) :
    ∃ Ξ q, q ≠ l ∧ (∀ j, j ≠ l → Gd col x Ξ j) ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t ∧ z = onWay 0 Ξ (signalFor col x 0 Ξ q) t' ∧
      (t = 1 → (x q).2 = rowOf col Ξ q) := by
  obtain ⟨hgd, hSd⟩ := hSd.resolve_left hz
  obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
  have hg := hgd Ξ h0 hSr
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := hSr
  have r0 := (C.ray hq t0 t1 ht).1
  have home : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → z = partWay (x l) (0, Ξ) β → ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ z = onWay 0 Ξ (signalFor col x 0 Ξ q) t' := fun {β} b0 b1 h =>
    ⟨t + β * (0 - t), by nlinarith, by nlinarith, by rw [h, ← way_ray, ← ht, onWay_zero]⟩
  rcases hSd with ⟨M, hP, h⟩ | ⟨Ξ', hG, β, b0, b1, h⟩
  · obtain ⟨β, b0, b1, h⟩ := h h0
    obtain ⟨e1, e2⟩ := SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hg
    rw [← e1] at h
    obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h
    exact ⟨Ξ, q, hq, hg, t, t', t0, t1, c1, c2, ht, c3, fun _ => e2 q hq⟩
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := gd_two (hg p hp) (hg p' hp') (hG p hp) (hG p' hp') hne
  rcases h with ⟨h1, -⟩ | ⟨-, f, hf, s, s0, h1, h3⟩ | ⟨h1, h3⟩
  · exact absurd h1 h0
  · have s1 : s ≤ 1 := by
      have c1 := (C.facts (p := signalFor col x 0 Ξ' f) (Ξ := Ξ') hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl).1
      have c2 : rad Ξ' (x l) = s ^ 2 * rad Ξ' (signalFor col x 0 Ξ' f) := by
        rw [h1]; unfold rad onWay; simp only; ring
      rw [r0, c1] at c2
      nlinarith
    have e : z = onWay 0 Ξ' (signalFor col x 0 Ξ' f) (s + β * (1 - s)) := by rw [h3, ← way_ray, ← h1, onWay_one]
    refine ⟨Ξ', f, hf, hg, s, s + β * (1 - s), s0.le, s1, by nlinarith, by nlinarith, h1, e, fun hs => absurd ?_ hz⟩
    rw [e, h1, hs]; congr 1; ring
  · obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h3
    exact ⟨Ξ', q, hq, hg, t, t', t0, t1, c1, c2, ht, c3, fun h => h1 q hq h0 (by rw [ht, h, onWay_one])⟩

namespace Sk

variable (I : Sk col x y e l v η V a P q) (C : Fix col x y e l) (D : FewPaid n (palette col).card e l η P)
include I C D

/-- **The leader serves** under the level `Ξ`: after an unpaid call the level is lower and the call is paid, or the called follower is on its row. -/
theorem served {p : Fin n} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (hp : p ≠ l) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (b1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ p) t) (b2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ p) t') (b3 : t = 1 → (x p).2 = rowOf col Ξ p) :
    (∃ Q, Sk col x y' e l v η Ξ a Q l ∧ P ⊆ Q) ∧ ¬ (x a).2 < v - η - rr col a - 1 / 2 := by
  obtain ⟨-, r1, r2, r3⟩ := C.ray hp t0 t1 b1
  obtain ⟨-, r1', r2', r3'⟩ := C.ray hp t0' t1' b2
  obtain ⟨hr, hin, han⟩ := I.level (i := l) D (fun j hj _ => hG j hj) (by linarith) r2 (by linarith)
  have han := han I.bd.al.symm
  have e1 := I.e1
  have e0 := I.e0
  have hv := I.lv
  have ha := I.yaa
  have ra := rr_one col a
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  refine ⟨?_, fun h => by rw [han] at h; linarith [hr.1]⟩
  have hle : ∀ j, j ≠ l → (x j).2 ≤ Ξ := fun j hj => by
    have := hG j hj
    have := rr_one col j
    simp only [Gd, row_eq] at *
    rcases ‹_ ∨ _› with h | h <;> linarith
  -- the followers that are paid
  obtain ⟨Q, hsub, hpl, hpay, hcov⟩ : ∃ Q : Finset (Fin n), P ⊆ Q ∧ (∀ j ∈ Q, j ≠ l) ∧ ∑ j ∈ Q, wt n (palette col).card e j ≤ v - Ξ ∧ ∀ j, j ≠ l → j ≠ a → j ∉ Q → Fit col x y v η V j := by
    rcases I.ld with ⟨hql, -⟩ | ⟨⟨hql, hqa⟩, hA⟩
    · exact ⟨P, Finset.Subset.rfl, I.pl, by linarith [I.pay, hr.2], fun j j1 j2 j3 => I.gd j j1 j2 (by rw [hql]; exact j1) j3⟩
    rcases hr.2.lt_or_eq with hlt | heq
    · obtain ⟨c1, c2⟩ := I.bill C hql hA hp (rk_pos (mem_palette col p)) (rk_le _ _) t0 t1 b1 hlt
      refine ⟨insert q P, Finset.subset_insert _ _, c1, c2, fun j j1 j2 j3 => ?_⟩
      rw [Finset.mem_insert, not_or] at j3
      exact I.gd j j1 j2 j3.1 j3.2
    · refine ⟨P, Finset.Subset.rfl, I.pl, by rw [heq]; exact I.pay, fun j j1 j2 j3 => ?_⟩
      by_cases hjq : j = q
      swap
      · exact I.gd j j1 j2 hjq j3
      right
      obtain ⟨k', p', k1', k2', hp', hR, -, -, hk⟩ := hA
      rw [heq] at b1 b3
      obtain ⟨ht, hpq, hkk, -⟩ := stays C hql hp k1' k2' (rk_pos (mem_palette col p)) (rk_le _ _) hp' hR t0 t1 b1
      have h1 := b3 ht
      rw [hpq] at h1 hkk
      have h2 := hk hkk.symm
      have h3 := h1
      rw [row_eq] at h3
      rw [hjq]
      refine ⟨Prod.ext (C.yx hql) (le_antisymm ?_ (by linarith)), h1⟩
      rcases I.mv q hql hqa with h | ⟨h, -⟩
      · exact h
      · linarith
  have hside : 0 ≤ (x l).1 * (y' l).1 := by
    rw [b1, b2]; unfold onWay; simp only
    have : (0 + t * ((signalFor col x 0 Ξ p).1 - 0)) * (0 + t' * ((signalFor col x 0 Ξ p).1 - 0)) = t * t' * (signalFor col x 0 Ξ p).1 ^ 2 := by ring
    rw [this]; positivity
  refine ⟨Q, ⟨I.e0, I.e1, bd_led I.bd hy ⟨by linarith, by linarith⟩ hside fun _ => .inl ⟨by linarith, by linarith⟩, ⟨hr.1, hr.2.trans hv.2⟩,
    fun j hj => ⟨⟨by linarith [(I.fo j hj).1.1], hle j hj⟩, ?_⟩, ⟨r2, r2'⟩, fun _ => ⟨r1, r1'⟩, han.le,
    fun j j1 j2 => ?_, fun j j1 j2 _ j4 => ?_, hpl, hpay, .inl ⟨rfl, .inr (.inl ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2, fun ht => .inr ?_⟩)⟩⟩, hsub⟩
  · rw [hy j hj]
    refine ⟨by linarith [(I.fo j hj).2.1], ?_⟩
    by_cases h' : j = a
    · rw [h']; linarith
    · rcases I.mv j hj h' with h | ⟨-, -, h⟩
      · exact h.trans (hle j hj)
      · linarith
  · rw [hy j j1]; exact (I.mv j j1 j2).imp_right fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, h3⟩
  · unfold Fit Dn
    rw [hy j j1]
    rcases hin j j1 j1 (hcov j j1 j2 j4) with ⟨h, -⟩ | ⟨h, h'⟩
    · exact .inl h
    · rw [h']; exact .inr h
  · rw [hy p hp]
    by_cases hpa : p = a
    · rw [hpa]; linarith
    have h1 := b3 ht
    rw [row_eq] at h1
    rcases I.mv p hp hpa with h | ⟨h, -⟩ <;> linarith

/-- **The leader looks.** -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    Go1 col x y' e l v η V a P q := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, I, Finset.Subset.rfl, fun _ g _ h1 h2 => ⟨h1, h2⟩⟩
  have hv := I.lv
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · exact (I.no_home C D hW h1 h2 h3).elim
  · have lev : |(x l).1| < 2 / 5 → (y' l).2 = (x l).2 := fun hx => by
      refine le_antisymm K.le (not_lt.1 fun h => ?_)
      linarith [K.dn hx h a I.bd.al, I.xa, rr_one col a, (I.hh hx).1]
    refine .inr ⟨V, P, q, ⟨I.e0, I.e1, bd_brk I.bd C hW hyl hy hT K, I.lv, fun j hj => by rw [hy j hj]; exact I.fo j hj, ⟨I.xl.1, K.le.trans I.xl.1⟩,
      fun hx => by rw [lev hx]; exact ⟨(I.hh hx).1, (I.hh hx).1⟩, I.xa, fun j j1 j2 => by rw [hy j j1]; exact I.mv j j1 j2, fun j j1 j2 j3 j4 => ?_, I.pl, I.pay, ?_⟩,
      Finset.Subset.rfl, fun _ g _ h1 h2 => ⟨h1, h2⟩⟩
    · have := I.gd j j1 j2 j3 j4
      unfold Fit Dn at this ⊢
      rw [hy j j1]; exact this
    · rcases I.ld with ⟨h, -⟩ | ⟨h, k, p, k1, k2, hp, hR, -, -, hq⟩
      · refine .inl ⟨h, ?_⟩
        by_cases h0 : (x l).1 = 0
        · exact .inr (.inr ⟨h0, K.le, K.mid h0⟩)
        · exact .inl ⟨h0, (K.out h0).mono fun j hj => hj.elim, lev⟩
      · have h0 : (x l).1 ≠ 0 := fun h => by have := hR.1; rw [h, mul_zero] at this; exact lt_irrefl _ this
        exact .inr ⟨h, k, p, k1, k2, hp, hR, (K.out h0).mono fun j hj => hj.elim, lev, by rw [hy q h.1]; exact hq⟩
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, p, hp, hG, t, t', t0, t1, t0', t1', b1, b2, b3⟩ := serve C h0 hS hSd hz
    obtain ⟨⟨Q, h, hs⟩, h'⟩ := I.served C D hy hG hp t0 t1 t0' t1' b1 b2 b3
    exact .inr ⟨Ξ, Q, l, h, hs, fun h => absurd h h'⟩
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
  · exact .inl (I.pat_fin C D h0 hP)
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl (I.pat_fin C D h0 hP)
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hx : x l = onWay 0 (x l).2 (signalFor col x 0 (x l).2 f) 0 := by rw [onWay_zero]; exact Prod.ext h0 rfl
    obtain ⟨⟨Q, h, hs⟩, h'⟩ := I.served C D hy hG hf le_rfl zero_le_one b0 b1 hx h3 fun h => absurd h zero_ne_one
    exact .inr ⟨_, Q, l, h, hs, fun h => absurd h h'⟩
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

/-- **When `a` has landed the leader leaves the middle column**, for ever. -/
theorem exit (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hx : (x a).2 < v - η - rr col a - 1 / 2) (hF : ¬ Fin4 col x l a V) (hρ : 0 < ρ) (hT : Turn col x l ρ (y' l)) :
    Ex x y' l := by
  have hv := I.lv
  have ra := rr_one col a
  by_cases h0 : (x l).1 = 0
  · have hh := (I.hh (by rw [h0, abs_zero]; norm_num)).1
    set y₁ : Fin n → ℝ × ℝ := fun j => ((x j).1, (x j).2 + 1) with hy₁
    have hne : y₁ ≠ x := fun h => by
      have := congrArg Prod.snd (congrFun h l)
      simp only [hy₁] at this; linarith
    have K : SevenSpanMid.Ctx col x y₁ e l := ⟨C.ho, C.hn, C.h2, C.tw, C.hc, C.hl, hW, fun h => absurd h hne, fun h => absurd h hne⟩
    rcases SevenOddPattern.lead_look K h0 hρ hT with ⟨-, ⟨h1, h2⟩ | ⟨-, -, h⟩⟩ | ⟨hS, -⟩
    · exact .inr ⟨h0, h1, h2.le⟩
    · linarith [h a I.bd.al, I.xa]
    · exfalso
      rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
      · exact hF (I.pat_fin C D h0 hP)
      · obtain ⟨hr, -, han⟩ := I.level (i := l) D (fun j hj _ => hG j hj) (by linarith) le_rfl (by rw [h0, abs_zero]; norm_num)
        rw [han I.bd.al.symm] at hx; linarith [hr.1]
  · refine .inl ⟨h0, ?_⟩
    by_cases hz : y' l = x l
    · rw [hz]; exact Out.self h0
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
    · exact (I.no_home C D hW h1 h2 h3).elim
    · exact (K.out h0).mono fun j hj => hj.elim
    · exfalso
      obtain ⟨Ξ, p, hp, hG, t, t', t0, t1, -, -, b1, -, -⟩ := serve C h0 hS hSd hz
      obtain ⟨-, r1, r2, r3⟩ := C.ray hp t0 t1 b1
      obtain ⟨hr, -, han⟩ := I.level (i := l) D (fun j hj _ => hG j hj) (by linarith) r2 (by linarith)
      rw [han I.bd.al.symm] at hx; linarith [hr.1]

omit D in
/-- **A move.** -/
theorem move (C' : Fix col x' y e l) (H : Mv x y x') : Sk col x' y e l v η V a P q := by
  have e1 := I.e1
  have hv := I.lv
  have ra := rr_one col a
  have ha := I.yaa
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have f1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have f2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have hs : ∀ {q}, q ≠ l → signalFor col x' 0 V q = signalFor col x 0 V q := fun {q} hq => by unfold signalFor; rw [C.same C' hq]
  -- near the middle column the leader was near before
  have back : |(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 ∨ |(y l).1| < 2 / 5 := fun h => by
    by_contra hno
    push Not at hno
    obtain ⟨n1, n2⟩ := hno
    have s : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne I.bd.sd fun h => by
      rcases mul_eq_zero.1 h.symm with h | h
      · rw [h, abs_zero] at n1; linarith
      · rw [h, abs_zero] at n2; linarith
    rw [f1, (mix_abs s b0 b1).1] at h
    nlinarith [mul_nonneg b0 (sub_nonneg.2 n2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1)]
  -- on the way outwards
  have out : Out (x l) (y l) (fun _ : Fin n => False) x → (|(x l).1| < 2 / 5 → (y l).2 = (x l).2) →
      (x' l).1 ≠ 0 ∧ Out (x' l) (y l) (fun _ : Fin n => False) x' ∧ (|(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 ∧ |(x l).1| ≤ |(x' l).1| ∧ (x' l).2 = (x l).2) := fun h1 h2 => by
    have hm := h1.move b0 b1
    have hw := (h1.way b0 b1).1
    rw [← hβ] at hm hw
    refine ⟨fun h' => ?_, hm.mono fun j hj => hj.elim, fun h => ⟨(hw h).1, (hw h).2.1, by rw [f2, h2 (hw h).1]; ring⟩⟩
    have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  have hhn : |(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 := fun h => by
    rcases I.ld with ⟨-, ⟨-, h1, h2⟩ | ⟨p, hp, t, t', t0, t1, -, -, c1, -⟩ | ⟨h0, -⟩⟩ | ⟨-, _, _, -, -, -, -, h1, h2, -⟩
    · exact ((out h1 h2).2.2 h).1
    · linarith [(C.ray hp t0 t1 c1).2.2.2]
    · rw [h0, abs_zero]; norm_num
    · exact ((out h1 h2).2.2 h).1
  refine ⟨I.e0, I.e1, I.bd.move H, I.lv, fun j hj => ⟨⟨H.ge (I.fo j hj).1.1 (I.fo j hj).2.1, H.le (I.fo j hj).1.2 (I.fo j hj).2.2⟩, (I.fo j hj).2⟩, ⟨H.le I.xl.1 I.xl.2, I.xl.2⟩,
    fun h => ⟨H.ge (I.hh (hhn h)).1 (I.hh (hhn h)).2, (I.hh (hhn h)).2⟩, H.le I.xa (by linarith), fun j j1 j2 => ?_, fun j j1 j2 j3 j4 => ?_, I.pl, I.pay, ?_⟩
  · rcases I.mv j j1 j2 with h | ⟨h1, h2, h3⟩
    · exact .inl (H.ge h le_rfl)
    · refine .inr ⟨?_, h2, h3⟩
      obtain ⟨γ, c0, c1, hγ⟩ := H j
      have : (x' j).2 = (x j).2 + γ * ((y j).2 - (x j).2) := by rw [hγ]; rfl
      rw [this]
      rcases c1.lt_or_eq with hc | hc
      · nlinarith [mul_nonneg c0 (sub_pos.2 h2).le, mul_pos (sub_pos.2 hc) (sub_pos.2 h1)]
      · rw [hc]; linarith
  · rcases I.gd j j1 j2 j3 j4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨H.ge h1 h2, h2⟩
    · have hx := H.fix h1
      exact .inr ⟨by rw [hx]; exact h1, by rw [hx]; exact h2⟩
  rcases I.ld with ⟨hql, ⟨h0, h1, h2⟩ | ⟨p, hp, t, t', t0, t1, t0', t1', c1, c2, c3⟩ | ⟨h0, h1, h2⟩⟩ | ⟨h, k, p, k1, k2, hp, hR, h1, h2, hq⟩
  · obtain ⟨o1, o2, o3⟩ := out h1 h2
    exact .inl ⟨hql, .inl ⟨o1, o2, fun h => by rw [(o3 h).2.2]; exact h2 (o3 h).1⟩⟩
  · refine .inl ⟨hql, .inr (.inl ⟨p, hp, t + β * (t' - t), t', ?_, ?_, t0', t1', ?_, ?_, fun ht => ?_⟩)⟩
    · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
    · rw [hs hp, hβ, ← way_ray, ← c1, ← c2]
    · rw [hs hp]; exact c2
    · rcases t1.lt_or_eq with ht1 | ht1
      · left
        rcases b1.lt_or_eq with hb | hb
        · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
        · rw [hb] at ht; linarith
      · exact c3 ht1
  · refine .inl ⟨hql, ?_⟩
    by_cases h0' : (x' l).1 = 0
    · refine .inr (.inr ⟨h0', H.ge h1 le_rfl, h2.imp_right fun h2 => ?_⟩)
      rw [f2, h2]; ring
    · have h1 : (y l).2 = (x l).2 := h2.resolve_left fun h1 => h0' (by rw [f1, h0, h1]; ring)
      exact .inl ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 h1 (by rw [← hβ]; exact h0'), fun _ => by rw [f2, h1]; ring⟩
  · obtain ⟨o1, o2, o3⟩ := out h1 h2
    refine .inr ⟨h, k, p, k1, k2, by rw [C.same C' h.1]; exact hp, ⟨?_, fun h' => ?_⟩, o2, fun h => by rw [(o3 h).2.2]; exact h2 (o3 h).1, hq⟩
    · have q1 := o2.side
      have q2 := h1.side
      have g1 := hR.1
      rcases mul_pos_iff.1 q2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact mul_pos ((pos_iff_pos_of_mul_pos g1).2 a1) ((pos_iff_pos_of_mul_pos q1).2 a2)
      · exact mul_pos_of_neg_of_neg ((neg_iff_neg_of_mul_pos g1).2 a1) ((neg_iff_neg_of_mul_pos q1).2 a2)
    · obtain ⟨g1, g2, g3⟩ := o3 h'
      obtain ⟨g4, g5⟩ := hR.2 g1
      exact ⟨g4.trans g2, g3.trans g5⟩

omit D C in
/-- The leader when the final phase begins. -/
theorem fin_lead (C : Fix col x y e l) (h0 : (x l).1 = 0) : (y l).2 ≤ (x l).2 ∧ (|(y l).1| < 2 / 5 ∨ (y l).2 = (x l).2) := by
  rcases I.ld with ⟨-, ⟨h, -⟩ | ⟨p, hp, t, t', t0, t1, t0', t1', c1, c2, -⟩ | ⟨-, h1, h2⟩⟩ | ⟨-, _, _, -, -, -, hR, -⟩
  · exact absurd h0 h
  · obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 V p) (Ξ := V) hp (rk_pos (mem_palette col p)) (rk_le _ _) rfl
    obtain ⟨-, -, r2, r3⟩ := C.ray hp t0' t1' c2
    have e1 : (x l).1 = t * (signalFor col x 0 V p).1 := by rw [c1]; unfold onWay; simp only; ring
    have ht : t = 0 := by
      rw [h0] at e1
      exact (mul_eq_zero.1 e1.symm).resolve_right c4
    have : (x l).2 = V := by rw [c1, ht, onWay_zero]
    exact ⟨by rw [this]; exact r2, .inl (by linarith)⟩
  · exact ⟨h1, h2.imp_left fun h => by rw [h, abs_zero]; norm_num⟩
  · have := hR.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)

omit D C in
/-- When no follower is above its row, no target is, and the followers of the last rank rest on the lowest row. -/
theorem fin_y (hF : Fin4 col x l a V) (hj : j ≠ l) : (y j).2 ≤ V - rr col j - 1 / 2 := by
  by_cases h : j = a
  · rw [h]; linarith [I.yaa, I.lv.1]
  · rcases I.mv j hj h with h | ⟨h, -⟩
    · exact h.trans (hF.2.1 j hj)
    · linarith [hF.2.1 j hj]

omit D C in
/-- **The final phase, a leader that does not have the last rank**: the state is `Dp` or `Sl`. -/
theorem fin_dp (C : Fix col x y e l) (k3 : 3 ≤ (palette col).card) (hF : Fin4 col x l a V) (hl : rr col l < (palette col).card) {b : Fin n} (hb : b ≠ l)
    (rb : rr col b + 1 = (palette col).card) : (∃ c, Dp col x y l V b c) ∨ Sl col x y l V b := by
  have rb' : ((rr col b : ℕ) : ℝ) + 1 = (palette col).card := by exact_mod_cast rb
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast k3
  have tl : tilt y b (V - (palette col).card + 2) l = y l := tilt_ne hb.symm
  obtain ⟨h1, h3⟩ := I.hh (by rw [hF.1, abs_zero]; norm_num)
  obtain ⟨m1, -⟩ := I.fin_lead C hF.1
  have ha := I.yaa
  have hv := I.lv
  have F : Fs col x y l V b := by
    refine ⟨⟨hb, rb, hl, fun j j1 j2 => ?_, fun j hj => ⟨by linarith [(I.fo j hj).1.1], hF.2.1 j hj⟩, fun j hj => ?_, ?_, ⟨by linarith, I.xl.1⟩, by rw [tl]; exact ⟨by linarith, I.xl.2⟩,
      fun _ => .inl ?_, ?_⟩, ⟨by linarith [(I.fo b hb).2.1], I.fin_y hF hb⟩⟩
    · have j3 : ((rr col j : ℕ) : ℝ) = (palette col).card := by exact_mod_cast j2
      have hja : j ≠ a := fun h => by have := (I.fo j j1).2.1; rw [h] at this j3; linarith
      have hjb : j ≠ b := fun h => by rw [h] at j2; omega
      have h4 := hF.2.1 j j1
      have h5 := I.fin_y hF j1
      obtain ⟨⟨h6, -⟩, h7, -⟩ := I.fo j j1
      rw [tilt_ne hjb]
      exact ⟨Prod.ext (C.yx j1) (by linarith), by linarith⟩
    · by_cases h : j = b
      · rw [h, tilt_self]; simp only; constructor <;> linarith
      · rw [tilt_ne h]; exact ⟨by linarith [(I.fo j hj).2.1], I.fin_y hF hj⟩
    · rw [tilt_self]; simp only; linarith
    · rw [tl]; constructor <;> linarith
    · unfold Go
      rw [tl]; exact .inl (.inr ⟨hF.1, .inr m1⟩)
  by_cases hc : ∃ c, c ≠ l ∧ (y c).2 < V - rr col c - 3 / 4
  · obtain ⟨c, c1, c2⟩ := hc
    exact .inl ⟨c, F, c1, c2⟩
  · push Not at hc
    refine .inr ⟨F, fun j hj => ⟨?_, hc j hj⟩, fun _ => .inl m1⟩
    by_cases h : j = a
    · rw [h]; exact hF.2.2.resolve_right (ne_of_lt hl)
    · rcases I.mv j hj h with h | ⟨h, -⟩
      · exact (hc j hj).trans h
      · linarith

omit D C in
/-- **The final phase, a leader of the last rank, no paid call**: the state is `Bt`. -/
theorem fin_bt (C : Fix col x y e l) (k3 : 3 ≤ (palette col).card) (hF : Fin4 col x l a V) (hl : rr col l = (palette col).card) (hP : P = ∅) : Bt col x y l V a a := by
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast k3
  obtain ⟨h1, h3⟩ := I.hh (by rw [hF.1, abs_zero]; norm_num)
  obtain ⟨m1, m2⟩ := I.fin_lead C hF.1
  have ha := I.yaa
  have hv := I.lv
  have e1 := I.e1
  have ra : rr col a < (palette col).card := by
    have : ((rr col a : ℕ) : ℝ) < (palette col).card := by linarith [(I.fo a I.bd.al).2.1]
    exact_mod_cast this
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, _, _, -, -, -, hR, -⟩
    · exact h
    · have := hR.1; rw [hF.1, mul_zero] at this; exact absurd this (lt_irrefl _)
  refine ⟨k3, hl, I.bd.al, ra, I.bd.al, ra, fun j j1 j2 _ _ => ?_, fun j hj => ⟨by linarith [(I.fo j hj).1.1], hF.2.1 j hj⟩, fun j hj => ⟨by linarith [(I.fo j hj).2.1], I.fin_y hF hj⟩,
    ⟨by linarith, I.xl.1⟩, ⟨by linarith, I.xl.2⟩, fun _ => m2.imp_right fun h => .inl ⟨h, by linarith⟩, fun _ => .inr (.inr (.inl h3)), fun _ => .inr h1, .inl (.inr ⟨hF.1, .inr m1⟩)⟩
  rcases I.gd j j1 j2 (by rw [ql]; exact j1) (by rw [hP]; exact Finset.notMem_empty _) with ⟨h, -⟩ | ⟨h4, h5⟩
  · linarith [hF.2.1 j j1, rr_one col j]
  · exact ⟨h4, by rw [h5, row_eq]⟩

end Sk

end states

/-! ## Runs -/

section runs

open SevenQuiet (looks_in)
open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon NearRow near_of_close rests_of_units)
open SevenOddShort (count)
open SevenOddMany (fs_soon)
open SevenOddBottom (bt_soon)
open SevenOddSeveral (going_of)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c v η V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i j a q : Fin w.1.n} {s T t : ℕ}
  {P : Finset (Fin w.1.n)}

/-- The state at time `t` is `Sk`. -/
abbrev SkAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (v η V : ℝ) (a : Fin w.1.n) (P : Finset (Fin w.1.n)) (q : Fin w.1.n)
    (t : ℕ) : Prop := Sk w.1.col (plc r α c t) (tgt r α c t) e l v η V a P q

/-- The follower `a` has landed, or is on its way below its row. -/
def Low (r : SepERun (axesAt δ) program w.1 w.junk) (α c v η : ℝ) (a : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t a).2 < v - η - rr w.1.col a - 1 / 2

/-- **One event.** -/
theorem step (G : Going r α c v e l (fun j => j ≠ l) s T) (D : FewPaid w.1.n (palette w.1.col).card e l η P) (ht : s ≤ t)
    (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) (I : SkAt r α c e l v η V a P q t) (hF : ¬ Fin4 w.1.col (plc r α c t) l a V) :
    (∃ V' P' q', SkAt r α c e l v η V' a P' q' (t + 1) ∧ P ⊆ P' ∧ (Low r α c v η a t → ∀ g, g ≠ l → g ≠ q → g ∉ P → g ≠ q' ∧ g ∉ P')) ∧
      (Low r α c v η a t → Low r α c v η a (t + 1)) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold SkAt
    rw [h1] at C' ⊢
    exact ⟨⟨V, P, q, I.move C C' h3, Finset.Subset.rfl, fun _ g _ h1 h2 => ⟨h1, h2⟩⟩, fun hx => SevenOddServed.mv_lt h3 hx I.yaa⟩
  have key : Sk.Go1 w.1.col (plc r α c t) (tgt r α c (t + 1)) e l v η V a P q := by
    by_cases hi : i = l
    · subst hi; exact I.lead C D hW h1 h4 hT
    · exact I.foll C D hW hi h1 h4 hρ hT
  unfold SkAt Low
  rw [h3]
  exact ⟨key.resolve_left hF, id⟩

/-- **The run without a final phase** ends within `4 + 2 (n cap + 1)` epochs. -/
theorem no_end (G : Going r α c v e l (fun j => j ≠ l) s T) (D : FewPaid w.1.n (palette w.1.col).card e l η P) (I : SkAt r α c e l v η V a P q s)
    (H : ∀ {t V P q}, s ≤ t → t ≤ T → SkAt r α c e l v η V a P q t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (hF : ∀ {t V P' q}, s ≤ t → t ≤ T → P ⊆ P' → SkAt r α c e l v η V a P' q t → ¬ Fin4 w.1.col (plc r α c t) l a V)
    (hE : r.EpochsBetween (4 + 2 * (w.1.n * cap (δ / α) + 1)) s T) : False := by
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have st := fun {t : ℕ} {V : ℝ} {P' : Finset (Fin w.1.n)} {q : Fin w.1.n} (h1 : s ≤ t) (h3 : t ≤ T) (hs : P ⊆ P') (J : SkAt r α c e l v η V a P' q t) =>
    step G (D.mono hs) h1 (H h1 h3 J).2 J (hF h1 h3 hs J)
  have at_ : ∀ {t}, s ≤ t → t ≤ T → ∃ V P' q, SkAt r α c e l v η V a P' q t ∧ P ⊆ P' := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨V, P, q, I, Finset.Subset.rfl⟩
    | succ t h1 ih =>
      intro h3
      obtain ⟨V, P₁, q, J, hs⟩ := ih (by omega)
      obtain ⟨⟨V', P', q', J', hs', -⟩, -⟩ := st h1 (by omega) hs J
      exact ⟨V', P', q', J', hs.trans hs'⟩
  obtain ⟨u1, e1, e'⟩ := epochs_add 1 (b := 1 + (1 + (1 + 2 * (w.1.n * cap (δ / α) + 1)))) (epochs_fewer hE (by omega))
  obtain ⟨u2, e2, e₂⟩ := epochs_add 1 e'
  obtain ⟨u3, e3, e₃⟩ := epochs_add 1 e₂
  obtain ⟨u4, e4, e5⟩ := epochs_add 1 e₃
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  -- first epoch: `a` has landed
  obtain ⟨p, p1, p2, p3⟩ := looks_in e1 a
  have low : ∀ {t}, p ≤ t → t ≤ T → Low r α c v η a t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨V, P₁, q, J, hs⟩ := at_ p1 (by omega)
      unfold Low
      rw [← (look_turn G.pos G.adm G.n5 G.two (G.stay p p1) p3).1]
      exact J.yaa
    | succ t h1 ih =>
      intro h3
      obtain ⟨V, P₁, q, J, hs⟩ := at_ (t := t) (by omega) (by omega)
      exact (st (by omega) (by omega) hs J).2 (ih (by omega))
  -- a *Look* of the leader after this
  have ext : ∀ {t}, p ≤ t → t ≤ T → r.Looks t l → Ex (plc r α c t) (tgt r α c (t + 1)) l := fun {t} h1 h3 h => by
    obtain ⟨V, P₁, q, J, hs⟩ := at_ (t := t) (by omega) h3
    exact J.exit (G.fix (by omega)) (D.mono hs) (H (by omega) h3 J).2 (low h1 h3) (hF (by omega) h3 hs J) hρ (look_turn G.pos G.adm G.n5 G.two (G.stay t (by omega)) h).2
  -- second epoch: the leader has looked
  obtain ⟨p', p1', p2', p3'⟩ := looks_in e2 l
  have exs : ∀ {t}, p' + 1 ≤ t → t ≤ T → Ex (plc r α c t) (tgt r α c t) l ∧ ((plc r α c t l).1 ≠ 0 → t + 1 ≤ T → (plc r α c (t + 1) l).1 ≠ 0) := fun {t} h1 h3 => by
    have one : Ex (plc r α c t) (tgt r α c t) l := by
      revert h3
      induction t, h1 using Nat.le_induction with
      | base =>
        intro h3
        have h := ext (t := p') (by omega) (by omega) p3'
        rcases event G.pos G.adm G.n5 G.two (G.stay p' (by omega)) with ⟨h4, h5⟩ | ⟨i, -, h5, -⟩
        · have hl := (look_turn G.pos G.adm G.n5 G.two (G.stay p' (by omega)) p3').1
          have hx := h5.fix hl
          have hy := congrFun h4 l
          unfold Ex at h ⊢
          rw [hx]
          exact h.imp (fun h => ⟨h.1, h.2.mono fun j hj => hj.elim⟩) id
        · rw [h5]; exact h
      | succ t h1 ih =>
        intro h3
        have h := ih (by omega)
        rcases event G.pos G.adm G.n5 G.two (G.stay t (by omega)) with ⟨h4, h5⟩ | ⟨i, -, h5, h6, -⟩
        · rw [h4]; exact (h.move h5).1
        · by_cases hy : tgt r α c (t + 1) l = tgt r α c t l
          · unfold Ex at h ⊢; rw [h5, hy]; exact h
          · rw [h5]
            exact ext (by omega) (by omega) (SevenMixed.looks_of_change G.adm fun h' => hy (by unfold tgt shape; rw [h']))
    refine ⟨one, fun h0 h4 => ?_⟩
    rcases event G.pos G.adm G.n5 G.two (G.stay t (by omega)) with ⟨-, h5⟩ | ⟨i, -, h5, -⟩
    · exact (one.move h5).2 h0
    · rw [h5]; exact h0
  -- third epoch: it is beside the middle column, for ever
  obtain ⟨p'', p1'', p2'', p3''⟩ := looks_in e3 l
  have off : ∀ {t}, p'' ≤ t → t ≤ T → (plc r α c t l).1 ≠ 0 := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base =>
      intro h3
      have hl := (look_turn G.pos G.adm G.n5 G.two (G.stay p'' (by omega)) p3'').1
      rcases (exs (t := p'') (by omega) h3).1 with ⟨h, -⟩ | ⟨h, h', -⟩
      · exact h
      · rw [hl] at h'; exact absurd h h'
    | succ t h1 ih => exact fun h3 => (exs (t := t) (by omega) (by omega)).2 (ih (by omega)) h3
  have still : ∀ {t}, p'' ≤ t → t < T → ∀ i, i ≠ l → i ≠ a → tgt r α c (t + 1) i = tgt r α c t i := fun {t} h1 h3 i hi hia => by
    by_contra hy
    obtain ⟨V, P₁, q, J, hs⟩ := at_ (t := t) (by omega) h3.le
    obtain ⟨h4, h5⟩ := look_turn G.pos G.adm G.n5 G.two (G.stay t (by omega)) (SevenMixed.looks_of_change G.adm fun h' => hy (by unfold tgt shape; rw [h']))
    exact hy ((J.quiet (G.fix (by omega)) (D.mono hs) (H (by omega) h3.le J).2 (off h1 h3.le) (low (by omega) h3.le) hi hia hρ h5).trans h4.symm)
  -- a good follower `g`, that stays good
  obtain ⟨V₀, P₀, q₀, J₀, hs₀⟩ := at_ (t := p'') (by omega) (by omega)
  obtain ⟨g, -, ⟨g2, g3⟩, ⟨g4, g5⟩, -⟩ := J₀.pick (D.mono hs₀) l
  have good : ∀ {t}, p'' ≤ t → t ≤ T → ∃ V P' q, SkAt r α c e l v η V a P' q t ∧ P ⊆ P' ∧ g ≠ q ∧ g ∉ P' := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨V₀, P₀, q₀, J₀, hs₀, g4, g5⟩
    | succ t h1 ih =>
      intro h3
      obtain ⟨V, P₁, q, J, hs, k1, k2⟩ := ih (by omega)
      obtain ⟨⟨V', P', q', J', hs', hg⟩, -⟩ := st (by omega) (by omega) hs J
      exact ⟨V', P', q', J', hs.trans hs', hg (low (by omega) (by omega)) g g2 k1 k2⟩
  -- fourth epoch: `g` rests for ever, and fixes the level
  obtain ⟨b, b1, b2, b3⟩ := looks_in e4 g
  have rest : ∀ {t}, b ≤ t → t ≤ T → tgt r α c t g = plc r α c t g ∧ plc r α c t g = plc r α c b g := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨(look_turn G.pos G.adm G.n5 G.two (G.stay b (by omega)) b3).1, rfl⟩
    | succ t h1 ih =>
      intro h3
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hy := still (t := t) (by omega) (by omega) g g2 g3
      have hx : plc r α c (t + 1) g = plc r α c t g := by
        rcases event G.pos G.adm G.n5 G.two (G.stay t (by omega)) with ⟨-, h⟩ | ⟨-, -, h, -⟩
        · exact h.fix i1
        · rw [h]
      exact ⟨by rw [hy, hx, i1], hx.trans i2⟩
  have rg := rr_one w.1.col g
  have ra := rr_one w.1.col a
  have hη := I.e1
  obtain ⟨X, hX, fix⟩ : ∃ X, v - η ≤ X ∧ ∀ {t V}, b ≤ t → t ≤ T → V ≤ v → ∀ Ξ, v - η ≤ Ξ →
      (((v - η ≤ (plc r α c t g).2 ∧ v - η ≤ (tgt r α c t g).2) ∧ (plc r α c t g).2 = Ξ) ∨ (Dn w.1.col (plc r α c t) (tgt r α c t) V g ∧ Ξ = V)) → Ξ = X := by
    by_cases h : v - η ≤ (plc r α c b g).2
    · refine ⟨_, h, fun {t V} h1 h3 hV Ξ _ h4 => ?_⟩
      rcases h4 with ⟨-, h4⟩ | ⟨⟨-, h4⟩, h5⟩
      · rw [← h4, (rest h1 h3).2]
      · rw [(rest h1 h3).2, row_eq] at h4; linarith
    · by_cases h' : v - η ≤ (plc r α c b g).2 + rr w.1.col g + 1 / 2
      · refine ⟨_, h', fun {t V} h1 h3 hV Ξ _ h4 => ?_⟩
        rcases h4 with ⟨⟨h4, -⟩, -⟩ | ⟨⟨-, h4⟩, h5⟩
        · rw [(rest h1 h3).2] at h4; exact absurd h4 h
        · rw [(rest h1 h3).2, row_eq] at h4; linarith
      · refine ⟨v - η, le_rfl, fun {t V} h1 h3 hV Ξ h6 h4 => ?_⟩
        rcases h4 with ⟨⟨h4, -⟩, -⟩ | ⟨⟨-, h4⟩, h5⟩
        · rw [(rest h1 h3).2] at h4; exact absurd h4 h
        · rw [(rest h1 h3).2, row_eq] at h4; exact absurd (by linarith) h'
  have G' : Going r α c v e l (fun j => j ≠ l) u4 T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun t ht => G.stay t (by omega), (G.fix (by omega)).hl, G.crew, fun t t1 t2 B => G.goes t (by omega) t2 B⟩
  have hal := I.bd.al
  refine count G' (fun t t1 t2 => ?_) (fun i => if i = a then dg (δ / α) X (palette w.1.col).card else fun _ => 0) (fun t t1 t2 i hi => ?_) (w.1.n * cap (δ / α)) u4 le_rfl ?_ e5
  · obtain ⟨V, P₁, q, J, hs⟩ := at_ (t := t) (by omega) t2
    exact (H (by omega) t2 J).1
  · by_cases hia : i = a
    swap
    · exact .inl (still (by omega) t2 i hi hia)
    subst hia
    by_cases hy : tgt r α c (t + 1) i = tgt r α c t i
    · exact .inl hy
    right
    obtain ⟨V, P₁, q, J, hs, k3, k4⟩ := good (t := t) (by omega) t2.le
    obtain ⟨h4, h5⟩ := look_turn G.pos G.adm G.n5 G.two (G.stay t (by omega)) (SevenMixed.looks_of_change G.adm fun h' => hy (by unfold tgt shape; rw [h']))
    obtain ⟨Ξ, k, -, k2, -, -, -, z1, z2, z3, hr, hin, -⟩ := J.call (G.fix (by omega)) (D.mono hs) (H (by omega) t2.le J).2 (off (by omega) t2.le) hi hρ h5 (fun h => hy (h.trans h4.symm))
    have hΞ := fix (t := t) (V := V) (by omega) t2.le J.lv.2 Ξ hr.1 (hin g g2 g3 (J.gd g g2 g3 k3 k4))
    rw [hΞ] at z1 z3
    simp only [ite_true]
    rw [h4]
    exact dg_lt hρ k2 z1 z2 z3
  · rw [Finset.sum_eq_single a]
    · rw [ite_eq_right hal, ite_eq_left rfl]
      obtain ⟨V, P₁, q, J, hs⟩ := at_ (t := u4) (by omega) l5
      have := J.yaa
      exact dg_le hρ (two_colours_le w) ((rk_pos (mem_palette w.1.col a)).trans (rk_le _ _)) (by linarith)
    · intro i _ hi
      by_cases hl : i = l
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl, ite_eq_right hi]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The number of epochs. -/
def time (n : ℕ) (ρ : ℝ) : ℕ := 4 + 2 * (n * cap ρ + 1) + (3 + 8 * (2 * (n * cap ρ) + 1))

/-- **From the state `Sk`** the start is over or all robots rest within `time n (δ / α)` epochs. -/
theorem sk_soon (hno : ¬ Soon r α c (v * α) s T) (G : Going r α c v e l (fun j => j ≠ l) s T) (k3 : 3 ≤ (palette w.1.col).card) (D : FewPaid w.1.n (palette w.1.col).card e l η P)
    (hL : rr w.1.col l < (palette w.1.col).card ∨ Dear w.1.n (palette w.1.col).card e l η (w.1.n - 1)) (I : SkAt r α c e l v η V a P q s)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : False := by
  have hα := (G.stay s le_rfl).1
  obtain ⟨u, e1, e2⟩ := epochs_add _ hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have hη := I.e1
  have h0 := I.e0
  have H : ∀ {t V P q}, s ≤ t → t ≤ T → SkAt r α c e l v η V a P q t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun h1 h3 J => SevenOddSeveral.goes_of (G.fix h1) hα ⟨by linarith, by linarith⟩ hno h1 h3 J.bd
  by_cases hF : ∃ t V P q, s ≤ t ∧ t ≤ u ∧ SkAt r α c e l v η V a P q t ∧ Fin4 w.1.col (plc r α c t) l a V
  swap
  · have G' : Going r α c v e l (fun j => j ≠ l) s u := ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact no_end G' D I (fun h1 h3 J => H h1 (by omega) J) (fun {t V P q} h1 h3 _ J h => hF ⟨t, V, P, q, h1, h3, J, h⟩) e1
  obtain ⟨t, V, P, q, t1, t2, J, hF⟩ := hF
  have C := G.fix t1
  have hv := J.lv
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have G' : Going r α c V e l (fun j => j ≠ l) t T := by
    refine ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun p hp => G.stay p (by omega), C.hl, G.crew, fun p p1 p2 B => ?_⟩
    have hN : NearRow r α (v * α) p := near_of_close (c := c) hα fun i => by
      change |(plc r α c p i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c p i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
      by_cases hi : i = l
      · rw [hi]
        exact ⟨abs_le.2 ⟨by linarith [B.xl.1], by linarith [B.xl.2]⟩, abs_le.2 ⟨by linarith [B.yl.1], by linarith [B.yl.2]⟩⟩
      · obtain ⟨b1, b2, b3⟩ := B.fo i hi
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    exact ⟨fun h => hno ⟨p, by omega, p2, .inr (rests_of_units (c := c) G.odd hα h), hN⟩,
      fun h => hno ⟨p, by omega, p2, .inl (.inr (.inl (B.settled (G.fix (by omega)) h))), hN⟩⟩
  have hρ : V ≤ v ∧ v ≤ V + 1 / 4 := ⟨hv.2, by linarith⟩
  have e3 := epochs_earlier t2 e2
  have key : Soon r α c (v * α) t T := by
    by_cases hl : rr w.1.col l < (palette w.1.col).card
    · obtain ⟨b, hb, rb⟩ := has_low C
      exact fs_soon G' hρ (J.fin_dp C k3 hF hl hb rb) (epochs_fewer e3 (by omega))
    · have D' := hL.resolve_left hl
      have hP : P = ∅ := by
        by_contra h
        have h1 := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h)
        have := D' P J.pl (by omega)
        linarith [J.pay]
      exact bt_soon (q := a) G' hρ (.inl (J.fin_bt C k3 hF (le_antisymm (rk_le _ _) (not_lt.1 hl)) hP)) (epochs_fewer e3 (by omega))
  obtain ⟨p, p1, p2, h⟩ := key
  exact hno ⟨p, by omega, p2, h⟩

/-- **From the places of a service to the state `Sk`**, at the level `v` and with no paid call. -/
theorem sk_of (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 8) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - η)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - η ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2)) : ∃ q, SkAt r α c e l v η v a ∅ q s := by
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩ := hSr
  obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  obtain ⟨y2, y1, y3⟩ := hyl
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have ra := rr_one w.1.col a
  rw [row_eq] at hx hya
  have hfo : ∀ j, j ≠ l → v - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2 ∧ (plc r α c s j).2 ≤ v := fun j hj => by
    refine ⟨by have := (hlo j hj).1; unfold row at this; linarith, (hlo j hj).2, ?_⟩
    have := rr_one w.1.col j
    rcases hall j hj with h | h | ⟨-, h, -⟩
    · exact h.le
    · rw [h, row_eq]; linarith
    · exact h.le
  have ou : (plc r α c s l).1 ≠ 0 → Out (plc r α c s l) (tgt r α c s l) (fun _ : Fin w.1.n => False) (plc r α c s) := fun h0 => by
    have h1 : (tgt r α c s l).1 ≠ 0 := fun h => by rw [h, abs_zero] at y3; exact h0 (abs_eq_zero.1 (le_antisymm y3 (abs_nonneg _)))
    exact ⟨lt_of_le_of_ne y1 (mul_ne_zero h0 h1).symm, fun _ => ⟨y3, y2.le, fun h => absurd y2 (ne_of_lt h)⟩, fun h => h.trans y3⟩
  have co : ∀ q, (∀ j, j ≠ l → j ≠ a → j ≠ q → v - η ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j) →
      ((q = l ∧ Rd w.1.col (plc r α c s) (tgt r α c s) l v) ∨ ((q ≠ l ∧ q ≠ a) ∧ Af w.1.col (plc r α c s) (tgt r α c s) l v q)) → SkAt r α c e l v η v a ∅ q s := fun q hf hld =>
    ⟨h0, h1, ⟨hal, by linarith, by linarith, fun j hj => ⟨by linarith [hfo j hj], by linarith [hfo j hj]⟩, fun j hj => ⟨by linarith [hfo j hj], by linarith [hfo j hj]⟩,
        ⟨by linarith, by linarith⟩, by rw [y2]; constructor <;> linarith, y1, fun _ => .inl (by rw [y2]; constructor <;> linarith)⟩, ⟨by linarith, le_rfl⟩,
      fun j hj => ⟨⟨by linarith [hfo j hj], (hfo j hj).2.2⟩, (hfo j hj).1, (hfo j hj).2.1.trans (hfo j hj).2.2⟩, ⟨r2, by rw [y2]; exact r2⟩, fun _ => by rw [y2]; exact ⟨r1, r1⟩, hx,
      fun j hj _ => .inl (hfo j hj).2.1, fun j j1 j2 j3 _ => (hf j j1 j2 j3).imp_left fun h => ⟨h.trans (hfo j j1).2.1, h⟩, fun j hj => absurd hj (Finset.notMem_empty _),
      by rw [Finset.sum_empty]; linarith, hld⟩
  by_cases hc : ∃ j, (j ≠ l ∧ j ≠ a) ∧ plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2
  · obtain ⟨g, ⟨g1, g2⟩, g3, g4⟩ := hc
    obtain ⟨c1, -, -, c4, -⟩ := C.facts (Ξ := v) g1 (rk_pos (mem_palette w.1.col g)) (rk_le _ _) g3
    rw [row_eq] at g4
    refine ⟨g, co g (fun j j1 j2 j3 => ?_) (.inr ⟨⟨g1, g2⟩, _, _, rk_pos (mem_palette w.1.col g), rk_le _ _, g3, Rl.self c4, ou c4, fun _ => y2, fun _ => g4⟩)⟩
    rcases hot j j1 j2 with h | h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (C.dec j1 g1 (rk_pos (mem_palette w.1.col j)) (rk_le _ _) (rk_pos (mem_palette w.1.col g)) (rk_le _ _) h g3).1 j3
  · refine ⟨l, co l (fun j j1 j2 _ => (hot j j1 j2).imp_right fun h => h.resolve_right fun h => hc ⟨j, ⟨j1, j2⟩, h⟩) (.inl ⟨rfl, ?_⟩)⟩
    by_cases h0 : (plc r α c s l).1 = 0
    · exact .inr (.inr ⟨h0, y2.le, .inr y2⟩)
    · exact .inl ⟨h0, ou h0, fun _ => y2⟩

/-- **One far old target, any number of other followers at rest, also none.**  Odd `n ≥ 5`, three colours or more.  The leader is at a place of a service under `v`; it rests or goes outwards at its
height.  `a` is not above its right row and its target is more than `η` below it.  Every other follower has its target at most `η` below `v`, or rests on its right row, or is being served.  No target is
above its place or below the lowest row.  **Any `n - 4` followers together cost more than `η`** (`hD`), and the leader does not have the last rank or every single follower costs more than `η` (`hL`).
Then within `time n (δ / α)` epochs the start is over or all robots rest, near the level. -/
theorem sunk (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (k3 : 3 ≤ (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 8)
    (hD : ∀ e, Fix w.1.col (plc r α c s) (tgt r α c s) e l → Dear w.1.n (palette w.1.col).card e l η 4 ∧
      (rr w.1.col l < (palette w.1.col).card ∨ Dear w.1.n (palette w.1.col).card e l η (w.1.n - 1)))
    (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - η)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - η ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2))
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (v * α) s T := by
  by_contra hno
  obtain ⟨e, G⟩ := going_of hδ hr ho hn h2 hFr hl hno
  have C := G.fix le_rfl
  obtain ⟨D, L⟩ := hD e C
  obtain ⟨q, I⟩ := sk_of C h0 h1 hSr hyl hal hx hya hlo hot
  exact sk_soon hno G k3 (D.few _) L I hE

/-! ## Seven robots, three colours -/

section seven

open Real in
/-- The two numbers that are needed, with `τ = π / 42`. -/
theorem numbers : 0.01455 ≤ 2 * sin (π / 42) * sin (4 * (π / 42)) / 3 ∧ 0.0319 ≤ 2 * sin (π / 42) * sin (10 * (π / 42)) / 3 ∧ 0.0319 ≤ 2 * sin (π / 42) * sin (16 * (π / 42)) / 3 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = π / 42 := ⟨_, rfl⟩
  rw [← hτ]
  have t1 : 0.07479 ≤ τ := by rw [hτ]; norm_num at *; linarith
  have t2 : τ ≤ 0.075 := by rw [hτ]; norm_num at *; linarith
  have q3 : τ ^ 3 ≤ 0.075 ^ 3 := pow_le_pow_left₀ (by norm_num at *; linarith) t2 3
  have b1 := sin_gt_sub_cube (x := τ) (by norm_num at *; linarith)
  have b4 := sin_gt_sub_cube (x := 4 * τ) (by norm_num at *; linarith)
  have b10 := sin_gt_sub_cube (x := 10 * τ) (by norm_num at *; linarith)
  have b16 : sin (10 * τ) ≤ sin (16 * τ) := sin_le_sin_of_le_of_le_pi_div_two (by norm_num at *; linarith) (by rw [hτ]; linarith) (by norm_num at *; linarith)
  have s1 : 0.07468 ≤ sin τ := by norm_num at *; linarith
  have s4 : 0.2924 ≤ sin (4 * τ) := by
    have : (4 * τ) ^ 3 = 64 * τ ^ 3 := by ring
    rw [this] at b4; norm_num at *; linarith
  have s10 : 0.6424 ≤ sin (10 * τ) := by
    have : (10 * τ) ^ 3 = 1000 * τ ^ 3 := by ring
    rw [this] at b10; norm_num at *; linarith
  have m4 := mul_le_mul s1 s4 (by norm_num) (by norm_num at *; linarith)
  have m10 := mul_le_mul s1 s10 (by norm_num) (by norm_num at *; linarith)
  have m16 := mul_le_mul s1 (s10.trans b16) (by norm_num) (by norm_num at *; linarith)
  norm_num at *
  refine ⟨by linarith, by linarith, by linarith⟩

variable {n κ m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l j : Fin n}

/-- **The prices for seven robots and three colours**: at least `.01455`, and at least `.0319` outside the outermost columns. -/
theorem wt_seven (h7 : n = 7) (hκ : κ = 3) (C : Fix col x y e l) (hj : j ≠ l) :
    0.01455 ≤ wt n κ e j ∧ (((e j : ℕ) = 0 ∨ (e j : ℕ) = 6) ∨ 0.0319 ≤ wt n κ e j) := by
  obtain ⟨n1, n2, n3⟩ := numbers
  obtain ⟨i, s, hi, hin, hs, e1⟩ := col_offset ((base_odd C.ho).2 rfl) (C.onc hj) (SevenSpanOdd.own_mid _) (C.fol hj)
  rw [zero_add, col_at C.hc (C.inn hj)] at e1
  have ea : |((e j : ℕ) : ℝ) - half n - 0| = i := by rw [sub_zero, e1]; rcases hs with rfl | rfl <;> simp
  have hc : wt n κ e j = 2 * Real.sin (Real.pi / 42) * Real.sin ((22 - 6 * i) * (Real.pi / 42)) / 3 := by
    unfold wt cost ang
    rw [ea, h7, hκ, Real.sin_sub_sin, ← Real.sin_pi_div_two_sub]
    push_cast
    congr 1
    congr 1
    · congr 2; ring
    · congr 1; ring
  rw [hc]
  have hi3 : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi3 with rfl | rfl | rfl
  · rw [show (22 - 6 * ((1 : ℕ) : ℝ)) = 16 by norm_num]
    exact ⟨le_trans (by norm_num) n3, .inr n3⟩
  · rw [show (22 - 6 * ((2 : ℕ) : ℝ)) = 10 by norm_num]
    exact ⟨le_trans (by norm_num) n2, .inr n2⟩
  · rw [show (22 - 6 * ((3 : ℕ) : ℝ)) = 4 by norm_num]
    refine ⟨n1, .inl ?_⟩
    have hh : half n = 3 := by unfold half; rw [h7]; norm_num
    rw [hh] at e1
    rcases hs with rfl | rfl
    · right
      have : ((e j : ℕ) : ℝ) = 6 := by push_cast at e1; linarith
      exact_mod_cast this
    · left
      have : ((e j : ℕ) : ℝ) = 0 := by push_cast at e1; linarith
      exact_mod_cast this

/-- **Three followers of seven cost more than `.06`.** -/
theorem dear_seven (h7 : n = 7) (hκ : κ = 3) (C : Fix col x y e l) : Dear n κ e l (3 / 50) 4 := fun Q hQ hc => by
  have c3 : 3 ≤ Q.card := by omega
  obtain ⟨g, g1, g2⟩ : ∃ g ∈ Q, ¬ ((e g : ℕ) = 0 ∨ (e g : ℕ) = 6) := by
    by_contra h
    push Not at h
    have hs : Q ⊆ {e.symm ⟨0, by omega⟩, e.symm ⟨6, by omega⟩} := fun g hg => by
      rw [Finset.mem_insert, Finset.mem_singleton, Equiv.eq_symm_apply, Equiv.eq_symm_apply]
      by_cases h' : (e g : ℕ) = 0
      · exact .inl (Fin.ext h')
      · exact .inr (Fin.ext ((h g hg).resolve_left h'))
    have := (Finset.card_le_card hs).trans Finset.card_le_two
    omega
  have h1 := (wt_seven h7 hκ C (hQ g g1)).2.resolve_left g2
  have h2 := Finset.card_nsmul_le_sum (Q.erase g) (wt n κ e) 0.01455 fun j hj => (wt_seven h7 hκ C (hQ j (Finset.mem_of_mem_erase hj))).1
  rw [Finset.card_erase_of_mem g1, nsmul_eq_mul] at h2
  have h3 : (2 : ℝ) ≤ ((Q.card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ Q.card - 1)
  rw [← Finset.add_sum_erase Q _ g1]
  norm_num at h1 h2 ⊢
  linarith

/-- Each follower of seven costs more than `.0145`. -/
theorem dear_one (h7 : n = 7) (hκ : κ = 3) (C : Fix col x y e l) : Dear n κ e l (29 / 2000) (n - 1) := fun Q hQ hc => by
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (by omega : 0 < Q.card)
  have h1 := (wt_seven h7 hκ C (hQ g hg)).1
  have h2 : wt n κ e g ≤ ∑ j ∈ Q, wt n κ e j := Finset.single_le_sum (f := wt n κ e) (fun j hj => le_trans (by norm_num) (wt_seven h7 hκ C (hQ j hj)).1) hg
  norm_num at h1 ⊢
  linarith

end seven

/-- Three colours or more: two robots have different colours. -/
theorem two_of_three (k3 : 3 ≤ (palette w.1.col).card) : ∃ i j, w.1.col i ≠ w.1.col j := by
  obtain ⟨c, hc, d, hd, h⟩ := Finset.one_lt_card.1 (by omega : 1 < (palette w.1.col).card)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
  exact ⟨i, j, h⟩

/-- **Item (1) for seven robots: none, one, two or more followers at rest.**  Three colours or more, the leader does not have the last rank.  The target of `a` is more than `.06` below its right row, and
every other follower has its target at most `.06` below `v`, or rests on its right row, or is being served. -/
theorem sunk_seven (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card) (hL : rr w.1.col l < (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - 3 / 50)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - 3 / 50 ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2))
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (v * α) s T := by
  have hκ : (palette w.1.col).card = 3 := by have := two_colours_le w; omega
  exact sunk hδ hr (by rw [h7]; decide) (by omega) (two_of_three k3) k3 hFr hl (by norm_num) (by norm_num) (fun e C => ⟨dear_seven h7 hκ C, .inl hL⟩) hSr hyl hal hx hya hlo hot hE

/-- **The same for a leader of any rank**, if the other followers have their targets at most `.0145` below `v`. -/
theorem sunk_seven_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - 29 / 2000)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - 29 / 2000 ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2))
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (v * α) s T := by
  have hκ : (palette w.1.col).card = 3 := by have := two_colours_le w; omega
  exact sunk hδ hr (by rw [h7]; decide) (by omega) (two_of_three k3) k3 hFr hl (by norm_num) (by norm_num)
    (fun e C => ⟨fun Q h1 h2 => lt_trans (by norm_num) (dear_seven h7 hκ C Q h1 h2), .inr (dear_one h7 hκ C)⟩) hSr hyl hal hx hya hlo hot hE

end runs

end SevenOddSink
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
