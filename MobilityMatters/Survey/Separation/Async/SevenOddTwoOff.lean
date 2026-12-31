module

public import MobilityMatters.Survey.Separation.Async.SevenOddFinal

/-!
# Seventh revision, nine robots, three colours: the run ends from `TwoOff`, and `LooseDrain` for `n = 9`

Hub task 7600, after task 7596 (`SevenOddFinal.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last
signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.  The ledger, the prices and the numbers of epochs are
ours and are not in the paper.

**Since task 7614 all but the numbers of nine robots is for three or four colours** (`κ`; it was for three).  The ledger `Fee` has the number of colours as a last argument (`3` if it is not said).  It charges a follower of the first rank whose target is at `V - k + 1/2` or lower the prices of the ranks `2`, ..., `k` together; `call_steps`
shows this for every number of colours, and replaces `two_real` and `two_steps`.  In the text below, which was written for three colours, read `V - κ - 1/2` (the last row) for `V - 7/2`, `V - κ + 1/2` for `V - 5/2`, "a rank below `κ - 1`" for "the first rank" in (b), (b'), and "the rank `κ - 1`" for "the second rank" in the third case of
`two_ends_or`.  `low_rank`, `book_run`, `two_ends_low` and `two_ends_of` have their old three-colour statements and follow from `low_rank_last`, `book_run34`, `two_ends_low34` and `two_ends_of34`.  `spare`, `high`, `nine_ends` and `drain_nine` are for exactly three colours; for four see `SevenOddFourColours.lean`.

**Since task 7629 `two_ends_or` and `two_ends_low34` follow from `site_two_or` and `site_two_low`**, which are for three colours or more and have the rows of the state (`SevenOddFinal.Site`, `SevenOddFinal.Cheap`) for the account `Last`.  `SevenOddFiveEnds.lean` uses them for five colours or more.

`SevenOddFinal.last_ends` leads a run from its first `LastPhase` to its end, or to `TwoOff`: the leader has the last rank and at least two followers are off their rows, one of them with a target below its row.

* **Item (1), `n = 9`, in full** (`nine_ends`): from the first `LastPhase` after `Dropped`, also from `TwoOff`, the run is over or all robots rest within `7 + SevenOddRank.time n (δ / α)` epochs, for a leader of any rank.
  `TwoOff` itself is **not** excluded: the prices allow it, and whether a run after an `Entry` comes to it is not known.
* **Item (3), `n = 9`, in full** (`drain_nine`): the statement of `SevenOddDrain.LooseDrain` for nine robots and three colours, **a leader of any rank**.  The constant is `1492`.
* **Item (2), odd `n ≥ 11`: only under facts on the state** (`two_ends`, and `two_ends_of` with weaker ones, task 7603).  Here they are proved for `n = 9`; those of `two_ends_of` are proved for `n = 11` in `SevenOddEleven.lean`.

## Why

*The level cannot sink any more* (`tight`).  Let `V` be the level at the first `LastPhase`, and `P'` the followers besides `a` that neither rest on their rows nor are still at the level.  Take the state `SevenOddSink.Sk` for `v = V + (the prices of P')`.
There every lower level has to be paid from `v`, and `P'` has used up all of it.  So `V` stays the level.  Then a wrong call cannot be followed by a service or by a call of another follower (`SevenOddSink.stays`), and the leader does not come
back to the middle column.  When it is there and all followers are on their rows or lower, only those that were low at the start have targets below their rows.  `Kt.up` says this with a lower bound `β j` for the target of each follower: the least of its target at the start and its row.
`a` can be called too (`Kt.aw`): a last signal before the final phase leaves it above `V - 9/4` or on the last row (`a_signal`), and after a wrong call of `a` the leader does not come back to the middle column.  This replaces `SevenOddMates.Km`, whose proofs need `n = 7`; nothing about outermost columns or
signal points is used, and `n` is arbitrary (`used_up`).

*What `two_ends` asks for.*  (a) Besides any robot, two followers before the last rank are not low.  (b) Besides any low follower, one of the first rank has its target above `V - 5/2`.

*What `two_ends_of` asks for* (from the field `hr` of `SevenOddRank.Fv`).  (b') Some follower of the first rank has its target above `V - 5/2`; and (a), or (a'): besides any robot two others never leave their rows (`SevenOddRank.Px`), and besides any robot a follower before the
last rank has its target above `V - 7/2`.

*What `two_ends_low` asks for* (task 7606).  (b') or: besides any robot there is a follower of the last rank, so the colour of the leader has three robots or more.  The rest is as in `two_ends_of`.

*Both hold for nine robots* (`spare`, `high`).  The account knows only the least price of each paid follower, and this is not enough: three low followers may cost `.0993 < 1/10` (floating point).  The ledger `Fee` keeps what each call has really cost.  A
follower of the first rank costs the price of the second rank at least, and **if it was called to the last row, the prices of the last two ranks together** (`call_steps`): the next signal point has a number that is lower by two, because the number between
them is that of the same follower.  With `Nest`, a paid follower is at most two columns from the middle (`near`).  Then three low followers with one of the first rank among them cost more than `1/10`; so do two low ones of the first rank, one of them with a
target at `V - 5/2` or lower.  A follower of the last rank is never low (`low_rank`).

*Prices of nine robots* (floating point; `d` columns from the middle):

| `d` | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| the last rank, least price | .0371 | .0311 | .0213 | .0089 |
| the second rank | .0382 | .0336 | .0249 | .0133 |

*Why (a) is not used for `n ≥ 11`* (one floating-point example for `n = 11`, three colours; nothing is proved here, and other `n` were not computed).  For the rank classes 2, 2, 6 the three followers nearest to the middle can be low for about `.086`, also with one of the first rank among them.  Then only one follower before the last rank is on its row, so
the prices alone do not give (a).  `two_ends_of` does not need it.

## Status

`Fix`: as in `SevenOddHeld` (odd `n ≥ 5`, two colours, each used twice, the leader and the columns).  `Run`: `0 < δ`, an admitted run, odd `n ≥ 9`, three or four colours, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with `Dropped` for
the row `ρ`.  `First`: `t ≥ t₀`, `LastPhase` at `t`, and the run neither over nor in `LastPhase` between `t₀` and `t`.  `Look`: no complete break, the robot is at its target, all other targets stay, and one `Turn`.  *Low*: the target is below the row.

| statement | status | hypotheses |
|---|---|---|
| `ang_step`, `cost_sum` | PROVED | none |
| `one_side`, `ray_mid` | PROVED | `Fix`, a follower; two ranks / a place on its ray |
| `call_steps` | PROVED | `Fix`, any number of colours, a call of `q` for a rank `k` under `V` from which the leader has fled (`Fl`), the leader then on a ray for another follower or for the first rank |
| `pr_eq`, `prs_eq`, `prs_mono` | PROVED | `Fix`, a follower; for `prs_mono` `k' ≤ k ≤ κ`; any number of colours |
| `Fee.lo3` | PROVED | `Fee` for three colours, a low follower that is not called now |
| `Fee.keep`, `Fee.charge` | PROVED | `Fee`, a level that is not higher; for `charge` also `Fix`, what the call has cost; any number of colours |
| `drop_q` | PROVED | `Acct` with a pending call of `q`, `Fix`, the leader is not paid, `Nest` |
| `home_step` | PROVED | `Acct`, `Fix`, a homecoming, a nested set of paid followers that contains the called one |
| `book_foll`, `book_lead` | PROVED | `Acct`, `Home`, `Nest`, `Fee`, `Fix` (for `book_foll` also after the *Look*), three or four colours, `n ≥ 9`, a *Look*; the conclusion is `LastPhase` or `Book` |
| `pr_mid`, `prices` | PROVED | the distance of the column; for `prices` `n = 9` |
| `three_le`, `near` | PROVED | `Fee`; for `near` also `Fix`, `n = 9`, `Nest`, `ρ - 1/10 ≤ V` |
| `low_paid`; `low_rank_last`, `low_rank` | PROVED | `Last`; `Fix` / any number of colours, for `low_rank` three |
| `spare`, `high` | PROVED | `Last`, `Fix`, three colours, `n = 9`, `Nest`, `Fee`, a leader of the last rank; for `high` a low follower |
| `tight` | PROVED | `Sk`, `Fix`, paid followers whose prices are together `η` |
| `af_move`, `af_mid` | PROVED | `Af` (a wrong call of the follower is pending, the leader goes outwards); `Fix`; a move / the leader on the middle column |
| `a_signal` | PROVED | `Sk`, `Fix`, `FewPaid`, `v - η = V`, a leader of the last rank, a last signal for `a`, `β a` as in `used_up` |
| `a_under` (task 7609) | PROVED | `Sk`, `Fix`, `FewPaid`, `v - η = V`, a last signal for `a` that is not its place, `a` at `V - κ + 1/2` or lower; any number of colours |
| `kt_move`, `kt_foll`, `kt_lead` | PROVED | `Sk`, `Kt`, `Fix`; for a *Look* also `FewPaid`, `v - η = V`, `β` not above the rows; for `kt_foll` also a leader of the last rank, `β a` as in `used_up`, `κ ≥ 3` colours, no `WaitAt`, `i ≠ l`, `y i = x i`, the other targets unchanged, `0 < ρ` and a `Turn`; any `n`, and any number of colours but for `kt_foll` |
| `kt_fv` | PROVED | `Sk`, `Kt`, `Fix`, `κ ≥ 3` colours, a leader of the last rank, `Fin4`, `β` not below the rows outside `B`, `B` of followers before the last rank, `β p > V - 7/2` for one before the last rank, and it has the first rank and `β p > V - 5/2`, or there is a follower of the last rank besides any robot, or (task 7609) `p` has the second rank; (a) or (a') for `B` and `β` |
| `book_run34`, `book_run` (three colours) | PROVED | `Run`; the conclusion at each `t ≥ t₀` is `Sides` and `Book`, or the run was over or in `LastPhase` before `t` |
| `used_up` | PROVED | `κ ≥ 3` colours, `¬ Soon`, `Going`, `FewPaid`, `v - η = V`, the prices of `P` together `η`, a leader of the last rank, `β` not above the rows (`β j ≤ V - rr col j - 1/2`), `β a` at most the last row or between it and `V - 9/4`, `SkAt`, `Kt`, **`fin`: the state is `Fv` when the final phase can begin**, `time n (δ / α)` epochs.  The conclusion (task 7609) is a time with `SevenOddRank.McAt`, a call under `V - 5/2` |
| `two_ends_or` (task 7609) | PROVED (CONDITIONAL: **(a) or (a') at the time `t`, and a follower `p` before the last rank with its target above `V - 7/2` that has the first rank and its target above `V - 5/2`, or the second rank, or there is a follower of the last rank besides any robot**) | as for `two_ends_low`; the conclusion is the end, or a time with `SevenOddRank.McAt` |
| `site_two_or` (task 7629) | PROVED (CONDITIONAL: **as `two_ends_or`**) | as `two_ends_or`, but odd `n`, three colours or more, and `Site`, `Cheap`, `ρ - 1/10 ≤ V ≤ ρ` for `Last` |
| `site_two_low` (task 7629) | PROVED (CONDITIONAL: **as `two_ends_low34`**; both conditions hold at the first `LastPhase` for five colours or more, `SevenOddFiveEnds.rows_ends`) | as `two_ends_low34`, but odd `n`, three colours or more, and `Site`, `Cheap`, `ρ - 1/10 ≤ V ≤ ρ` for `Last` |
| `two_ends_low34`, `two_ends_low` (three colours) | PROVED (CONDITIONAL: **((b') or a follower of the last rank besides any robot) and ((a) or (a')) at the time `t`**) | an admitted run, odd `n ≥ 9`, three or four colours, an `Entry` at `s ≤ t`, `Fix`, `Last` and `TwoOff` at `t` |
| `two_ends_of34`, `two_ends_of` (three colours) | PROVED (CONDITIONAL: **(b') and ((a) or (a')) at the time `t`**) | an admitted run, odd `n ≥ 9`, three or four colours, an `Entry` at `s ≤ t`, `Fix`, `Last` and `TwoOff` at `t` |
| `two_ends` (item (2), in part) | PROVED (CONDITIONAL: **(a) and (b) at the time `t`**) | an admitted run, odd `n ≥ 9`, three or four colours, an `Entry` at `s ≤ t`, `Fix`, `Last` and `TwoOff` at `t` |
| `nine_ends` (item (1)) | PROVED | `Run` with exactly three colours, `First`, `n = 9` |
| `drain_nine` (item (3), `n = 9`) | PROVED | `0 < δ`, an admitted run, `n = 9`, three colours, an `Entry`, `Held` |
| that `TwoOff` occurs, or does not, after an `Entry` | OPEN | |
| items (2) and (3) for `n = 11` | PROVED in `SevenOddEleven.lean` | |
| items (2) and (3) for odd `n ≥ 13` and a leader of the last rank | `n = 13`: `SevenOddThirteen.lean`; odd `n ≥ 15`: `SevenOddFifteen.lean` (`odd_ends`, `drain_all`); (a) cannot follow from the prices (a floating-point computation for `n = 11`, not proved) | |

## Limits

* Three or four colours, but for `site_two_or` and `site_two_low` (three or more); the end for nine robots is here for exactly three.  Two colours and even teams are not treated.
* "All robots rest" is said of one moment, as in `Soon`.  No search was run.
* `home_step` proves again one case of `SevenOddCount.Acct.lead_step`, which does not say what the new level is.
* Import closure: 163 modules of this library with this file (limit 185).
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

namespace SevenOddTwoOff

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out same_col col_at)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Dn Brk lead_see way_ray gd_two event)
open SevenOddSink (Sk Fin4 Rd Af Rl wt wt_pos FewPaid Fit bd_brk serve stays)
open SevenOddTwo (cost)
open SevenOddEnter (Entry Soon Held)
open SevenOddWrongCalls (LastPhase Pend Free Fl home_turn pays)
open SevenOddCount (Acct Paid lead_col homecoming_pays)
open SevenOddLarge (Sides)
open SevenRowRest (Dropped)
open SevenOddFinal (Nest Home Last Site Cheap TwoOff dist at_col)
open SevenOddRank (Cm Fp)
open SevenOddBottom (two_of)

/-! ## What a call has really cost -/

section ledger

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a g : Fin n} {p : ℝ × ℝ} {ρ V Ξ t δ : ℝ} {k k' : ℕ} {P P' : Finset (Fin n)} {F : Fin n → ℝ}

/-- The signal points of one follower are on one side. -/
theorem one_side (C : Fix col x y e l) (hq : q ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card) :
    0 < (sig n (palette col).card 0 V (x q).1 k).1 * (sig n (palette col).card 0 Ξ (x q).1 k').1 := by
  have c := (C.facts (Ξ := V) hq k1 k2 rfl).2.2.2.1
  obtain ⟨N, s, -, -, hN, hlt, -⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 k2
  obtain ⟨M, s', -, -, hM, hlt', -⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1' k2'
  have nn : ∀ K : ℕ, 0 ≤ (K : ℝ) * (Real.pi / (n * (palette col).card)) := fun K => by positivity
  have h1 : 0 < Real.cos (ang n (palette col).card 0 (x q).1 k) := by rw [hN]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, nn N], hlt⟩
  have h2 : 0 < Real.cos (ang n (palette col).card 0 (x q).1 k') := by rw [hM]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, nn M], hlt'⟩
  unfold sig at c ⊢
  simp only [zero_add] at c ⊢
  have h3 : Real.sign ((x q).1 - 0) ≠ 0 := left_ne_zero_of_mul c
  have h4 := sq_pos_of_ne_zero h3
  have h5 := mul_pos h4 (mul_pos h1 h2)
  linarith

/-- One rank more is one step `π / (n κ)` more. -/
theorem ang_step (n κ : ℕ) (u : ℝ) (k : ℕ) : ang n κ 0 u (k + 1) = ang n κ 0 u k + Real.pi / (n * κ) := by
  unfold ang; push_cast; ring

/-- The prices of the ranks `2`, ..., `k + 1` of one follower together. -/
theorem cost_sum (n κ : ℕ) (u : ℝ) (k : ℕ) : ∑ i ∈ Finset.range k, cost n κ u (i + 2) = (Real.sin (ang n κ 0 u (k + 1)) - Real.sin (ang n κ 0 u 1)) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold cost
    rw [show k + 2 = (k + 1) + 1 by ring, ang_step n κ u (k + 1), add_sub_cancel_right]
    ring

/-- **A call for the rank `k` costs the prices of all ranks from `2` to `k`** (any number of colours and any rank): `q` was called for the rank `k` under `V`, and the leader is now on a ray for another follower, or for the
first rank of `q`, under `Ξ`. -/
theorem call_steps (C : Fix col x y e l) (hq : q ≠ l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card)
    (hp : p = sig n (palette col).card 0 V (x q).1 k) (hF : Fl p (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k') t) (hne : i ≠ q ∨ k' = 1) :
    Ξ + ∑ r ∈ Finset.range (k - 1), cost n (palette col).card (x q).1 (r + 2) ≤ V := by
  rw [cost_sum, Nat.sub_add_cancel k1]
  obtain ⟨N, s, N1, hs, hN, hlt, hsig⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 k2
  obtain ⟨A, sA, A1, -, hA, -, -⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) (k := 1) le_rfl (k1.trans k2)
  obtain ⟨M, s', M1, hs', -, hlt', hsig'⟩ := SevenOddTwo.sig_form C.ho (C.onc hi) (C.fol hi) k1' k2'
  have n1 : (0 : ℝ) < n := by exact_mod_cast (by have := C.hn; omega : 0 < n)
  have κ1 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  have U0 : 0 < Real.pi / (n * (palette col).card) := by positivity
  have num : ∀ r, ang n (palette col).card 0 (x q).1 (r + 1) = ((A + r : ℕ) : ℝ) * (Real.pi / (n * (palette col).card)) := fun r => by
    induction r with
    | zero => simpa using hA
    | succ r ih => rw [ang_step, ih]; push_cast; ring
  have hNA : N = A + (k - 1) := by
    have h := num (k - 1)
    rw [Nat.sub_add_cancel k1, hN] at h
    exact_mod_cast mul_right_cancel₀ U0.ne' h
  have ps : ∀ {K : ℕ}, 0 ≤ (K : ℝ) * (Real.pi / (n * (palette col).card)) := fun {K} => by positivity
  have cA : 0 < Real.cos (N * (Real.pi / (n * (palette col).card))) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ps (K := N)], hlt⟩
  have cB : 0 < Real.cos (M * (Real.pi / (n * (palette col).card))) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ps (K := M)], hlt'⟩
  have as : ∀ {s : ℝ}, s = 1 ∨ s = -1 → |s| = 1 := fun h => by rcases h with rfl | rfl <;> simp
  have cB1 := Real.cos_le_one (M * (Real.pi / (n * (palette col).card)))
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
  have hMN : M ≤ N := by
    by_contra h
    have : (N : ℝ) < M := by exact_mod_cast not_le.1 h
    exact absurd (by linarith : Real.cos (N * (Real.pi / (n * (palette col).card))) ≤ Real.cos (M * (Real.pi / (n * (palette col).card))))
      (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi ps (by linarith [Real.pi_pos]) (mul_lt_mul_of_pos_right this U0)))
  -- the numbers between are those of `q` itself
  have hMA : M ≤ A := by
    by_contra h
    obtain ⟨r, r1, r2⟩ : ∃ r, 1 ≤ r ∧ M = A + r := ⟨M - A, by omega, by omega⟩
    have rk : r + 1 ≤ (palette col).card := by omega
    obtain ⟨M', s₂, -, hs₂, hM', hlt₂, hsig₂⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) (k := r + 1) (by omega) rk
    have hMM : M' = M := by
      rw [num, ← r2] at hM'
      exact_mod_cast (mul_right_cancel₀ U0.ne' hM').symm
    subst hMM
    have side := one_side (V := V) (Ξ := V) C hq (k := k) (k' := r + 1) k1 k2 (by omega) rk
    rw [hsig, hsig₂] at side
    have s2 : s₂ = s := by
      have h1 := mul_pos cA cB
      simp only at side
      rcases hs with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> first | rfl | (exfalso; linarith)
    obtain ⟨g1, g2⟩ := C.dec hi hq k1' k2' (by omega) rk rfl (Ξ := Ξ) (Ξ' := Ξ) (by rw [hsig' Ξ, hsig₂ Ξ, hss, s2])
    rcases hne with h' | h'
    · exact h' g1
    · omega
  have sB : 0 ≤ Real.sin (M * (Real.pi / (n * (palette col).card))) := Real.sin_nonneg_of_nonneg_of_le_pi ps (by linarith [Real.pi_pos])
  have hAN : (A : ℝ) * (Real.pi / (n * (palette col).card)) ≤ N * (Real.pi / (n * (palette col).card)) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : A ≤ N)) U0.le
  have h9 : Real.sin (M * (Real.pi / (n * (palette col).card))) ≤ Real.sin (A * (Real.pi / (n * (palette col).card))) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, ps (K := M)]) (by linarith) (mul_le_mul_of_nonneg_right (by exact_mod_cast hMA) U0.le)
  have h10 := mul_le_of_le_one_left sB t1
  rw [hN, hA]
  linarith

/-- The price of the follower `j` for a call to the rank `k`, for `κ` colours; it depends only on the column. -/
def pr (n : ℕ) (e : Fin n ≃ Fin n) (j : Fin n) (k : ℕ) (κ : ℕ := 3) : ℝ := cost n κ (((e j : ℕ) : ℝ) - half n) k

/-- The prices of the ranks `2`, ..., `k` together. -/
def prs (n : ℕ) (e : Fin n ≃ Fin n) (j : Fin n) (k κ : ℕ) : ℝ := ∑ r ∈ Finset.range (k - 1), pr n e j (r + 2) κ

theorem pr_eq (C : Fix col x y e l) (hj : j ≠ l) (k : ℕ) : cost n (palette col).card (x j).1 k = pr n e j k (palette col).card := by
  unfold pr; rw [col_at C.hc (C.inn hj)]

theorem prs_eq (C : Fix col x y e l) (hj : j ≠ l) (k : ℕ) : ∑ r ∈ Finset.range (k - 1), cost n (palette col).card (x j).1 (r + 2) = prs n e j k (palette col).card :=
  Finset.sum_congr rfl fun r _ => pr_eq C hj (r + 2)

theorem prs_mono (C : Fix col x y e l) (hj : j ≠ l) (h : k' ≤ k) (k2 : k ≤ (palette col).card) : prs n e j k' (palette col).card ≤ prs n e j k (palette col).card :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun r hr _ => by
    have := Finset.mem_range.1 hr
    rw [← pr_eq C hj]
    exact (SevenOddTwo.cost_pos C.ho (C.onc hj) (C.fol hj) (by omega) (by omega)).le

/-- **The ledger**, for `κ` colours: `F j` is at most what the calls of `j` have cost.  A follower that was paid, or that has a target below its row, has cost the least price; one of the first rank with its target at `V - k + 1/2` or lower has cost the
prices of the ranks `2`, ..., `k` together.  Of the follower `q` that is called now nothing is said.
`st` (task 7606): a follower before the last rank has its target strictly above the last row, because the level has gone down since its wrong call. -/
structure Fee {n m : ℕ} (col : Fin n → Fin m) (y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) (q : Fin n) (F : Fin n → ℝ) (κ : ℕ := 3) : Prop where
  f0 : ∀ j, 0 ≤ F j
  pay : V + ∑ j, F j ≤ ρ
  inP : ∀ j ∈ P, pr n e j κ κ ≤ F j
  lo : ∀ j, j ≠ l → j ≠ q → (y j).2 < rowOf col V j → pr n e j κ κ ≤ F j ∧ (rr col j = 1 → ∀ k : ℕ, k ≤ κ → (y j).2 ≤ V - k + 1 / 2 → prs n e j k κ ≤ F j)
  st : ∀ j, j ≠ l → j ≠ q → rr col j < κ → V - κ - 1 / 2 < (y j).2

/-- What a low follower has cost, three colours: a follower of the first rank has cost the price of the second rank, and if its target is not above `V - 5/2`, the prices of the last two ranks. -/
theorem Fee.lo3 (H : Fee col y e l ρ V P q F) (j1 : j ≠ l) (j2 : j ≠ q) (h : (y j).2 < rowOf col V j) :
    pr n e j 3 ≤ F j ∧ (rr col j = 1 → pr n e j 2 ≤ F j ∧ ((y j).2 ≤ V - 5 / 2 → pr n e j 3 + pr n e j 2 ≤ F j)) := by
  obtain ⟨h1, h2⟩ := H.lo j j1 j2 h
  refine ⟨h1, fun hr => ⟨?_, fun h' => ?_⟩⟩
  · rw [row_eq, hr] at h
    have := h2 hr 2 (by norm_num) (by push_cast at h ⊢; linarith)
    simpa [prs] using this
  · have := h2 hr 3 le_rfl (by push_cast; linarith)
    simp only [prs, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show 3 - 1 = 2 from rfl] at this
    linarith

/-- **The same ledger under a level that is not higher.** -/
theorem Fee.keep {κ : ℕ} (H : Fee col y e l ρ V P q F κ) (hV : Ξ ≤ V) (hy : ∀ j, j ≠ l → j ≠ i → y' j = y j) (hq : q ≠ l → q ≠ i → rowOf col Ξ q ≤ (y q).2) : Fee col y' e l ρ Ξ P i F κ := by
  refine ⟨H.f0, by linarith [H.pay], H.inP, fun j j1 j2 h => ?_, fun j j1 j2 h => ?_⟩ <;> rw [hy j j1 j2] at *
  swap
  · by_cases hj : j = q
    · subst hj
      have h1 := hq j1 j2
      have h3 : ((rr col j : ℕ) : ℝ) + 1 ≤ κ := by exact_mod_cast h
      rw [row_eq] at h1; linarith
    · linarith [H.st j j1 hj h]
  by_cases hj : j = q
  · subst hj; exact absurd h (not_lt.2 (hq j1 j2))
  · rw [row_eq] at h
    obtain ⟨h1, h2⟩ := H.lo j j1 hj (by rw [row_eq]; linarith)
    exact ⟨h1, fun hr k hk h' => h2 hr k hk (by linarith)⟩

/-- **The call of `q` is charged.** -/
theorem Fee.charge (H : Fee col y e l ρ V P q F (palette col).card) (C : Fix col x y e l) (hq : q ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hyq : V - k - 1 / 2 ≤ (y q).2)
    (hc : Ξ + pr n e q k (palette col).card ≤ V) (h2 : rr col q = 1 → Ξ + prs n e q k (palette col).card ≤ V) (hy : ∀ j, j ≠ l → j ≠ i → y' j = y j) (hP : P' = P ∨ P' = insert q P) :
    ∃ F', Fee col y' e l ρ Ξ P' i F' (palette col).card := by
  have w : pr n e q (palette col).card (palette col).card ≤ pr n e q k (palette col).card := by
    have := SevenOddSink.wt_le C hq k1 k2
    rwa [pr_eq C hq] at this
  have w0 : 0 < pr n e q (palette col).card (palette col).card := wt_pos C hq
  have hd : 0 < V - Ξ := by linarith
  have le : ∀ j, F j ≤ F j + if j = q then V - Ξ else 0 := fun j => by split_ifs <;> linarith
  have at_q : V - Ξ ≤ F q + if q = q then V - Ξ else 0 := by rw [ite_eq_left rfl]; linarith [H.f0 q]
  refine ⟨fun j => F j + if j = q then V - Ξ else 0, fun j => (H.f0 j).trans (le j), ?_, fun j hj => ?_, fun j j1 j2 h => ?_, fun j j1 j2 h => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ q, ite_eq_left (Finset.mem_univ _)]; linarith [H.pay]
  · have : j = q ∨ j ∈ P := by
      rcases hP with rfl | rfl
      · exact .inr hj
      · exact Finset.mem_insert.1 hj
    rcases this with rfl | h
    · exact le_trans (by linarith) at_q
    · exact (H.inP j h).trans (le j)
  · rw [hy j j1 j2, row_eq] at h
    rw [hy j j1 j2]
    by_cases hj : j = q
    · subst hj
      refine ⟨le_trans (by linarith) at_q, fun hr r r2 h' => ?_⟩
      have hr' : (r : ℝ) < k + 1 := by linarith
      have hr' : r < k + 1 := by exact_mod_cast hr'
      exact le_trans (by linarith [h2 hr, prs_mono C hq (Nat.lt_succ_iff.1 hr') k2]) at_q
    · obtain ⟨h1, h3⟩ := H.lo j j1 hj (by rw [row_eq]; linarith)
      exact ⟨h1.trans (le j), fun hr r r2 h' => (h3 hr r r2 (by linarith)).trans (le j)⟩
  · rw [hy j j1 j2]
    by_cases hj : j = q
    · subst hj
      have : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
      linarith
    · linarith [H.st j j1 hj h]

/-- **The account without the payment of the follower that is called again.** -/
theorem drop_q (J : Acct col x y e l ρ V (insert q P) q k fun _ => False) (C : Fix col x y e l) (hq : q ≠ l) (hl : l ∉ P) (N : Nest x l P) : Acct col x y e l ρ V P q k fun _ => False := by
  have ne : ∀ {j}, j ≠ q → j ∉ P → j ∉ insert q P := fun h1 h2 h => (Finset.mem_insert.1 h).elim h1 h2
  refine ⟨J.lv, ?_, hl, J.fo, fun j j1 j2 j3 => J.gd j j1 j2 (ne j2 j3), fun _ h => h.elim, J.xl, fun h => (J.hh h).imp_right fun h j j1 j2 j3 => h j j1 j2 (ne j2 j3), J.bk, ?_, N⟩
  · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert q P) fun j (hj : j ∈ insert q P) _ => (J.pos C hj).le
    linarith [J.pay]
  · rcases J.ld with ⟨h, -⟩ | ⟨-, h1, h2, h3, h4, h5, h6⟩
    · exact absurd h hq
    · refine .inr ⟨hq, h1, h2, h3, h4, h5, fun j j1 j2 => (h6 j j1 j2).imp_left fun h => (Finset.mem_insert.1 h).resolve_left fun h => ?_⟩
      rw [h] at j2; exact lt_irrefl _ j2

/-! ## One event -/

/-- On a ray that is on the middle column the height is the level. -/
theorem ray_mid (C : Fix col x y e l) (hg : g ≠ l) (h : p = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h0 : p.1 = 0) : p.2 = Ξ := by
  have c4 := (C.facts (p := signalFor col x 0 Ξ g) (Ξ := Ξ) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl).2.2.2.1
  have e1 : p.1 = t * (signalFor col x 0 Ξ g).1 := by rw [h]; unfold onWay; simp only; ring
  rw [e1] at h0
  rw [h, (mul_eq_zero.1 h0).resolve_right c4, onWay_zero]

/-- **A homecoming** gives the account for the height of the followers, with no call pending.  As in `Acct.lead_step`, which does not name the new level. -/
theorem home_step (I : Acct col x y e l ρ V P q k fun _ => False) (C : Fix col x y e l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) (h0 : (x l).1 ≠ 0) (hlt : |(x l).1| < 2 / 5) {H : ℝ}
    (hH : ρ - 1 / 10 ≤ H) (h1 : ∀ j, j ≠ l → (x j).2 = H) (h3 : (x l).2 = H + |(x l).1| / 4) (hP : P ⊆ P') (hq : q ≠ l → q ∈ P') (hl : l ∉ P') (N' : (∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y j).2) → Nest x l P') (hp : H + ∑ j ∈ P', wt n (palette col).card e j ≤ ρ) (hV : H ≤ V) :
    Acct col x y' e l ρ H P' l 0 (fun _ => False) ∧ ∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 := by
  have hr := rr_one col
  have old : ∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 := fun j j1 j3 => by
    have j2 : j ≠ q := fun h => j3 (h ▸ hq (h ▸ j1))
    refine (I.gd j j1 j2 fun h => j3 (hP h)).resolve_right fun ⟨g1, g2⟩ => ?_
    have a1 := h1 j j1
    rw [g2, row_eq] at a1
    linarith [hr j, I.top C]
  obtain ⟨β, b0, b1, hβ⟩ := home_turn C hT h0 h1 hlt.le h3
  have e1 : (y' l).1 = (1 - β) * (x l).1 := by rw [hβ]; unfold partWay; simp only; ring
  have e2 : (y' l).2 = H + (1 - β) * (|(x l).1| / 4) := by rw [hβ]; unfold partWay; simp only; rw [h3]; ring
  have a0 := abs_nonneg (x l).1
  have e3 : |(y' l).1| ≤ |(x l).1| := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]; exact mul_le_of_le_one_left a0 (by linarith)
  have e4 : 0 ≤ (1 - β) * (|(x l).1| / 4) := mul_nonneg (sub_nonneg.2 b1) (by linarith)
  have e6 : (1 - β) * (|(x l).1| / 4) ≤ |(x l).1| / 4 := mul_le_of_le_one_left (by linarith) (by linarith)
  have e5 : (y' l).2 ≤ (x l).2 := by rw [e2, h3]; linarith
  have old' : ∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y' j).2 := fun j j1 j3 => by rw [hy j j1]; exact old j j1 j3
  refine ⟨⟨hH, hp, hl, fun j hj => ?_, fun j j1 _ j3 => .inl (old' j j1 j3), fun _ h => h.elim, ⟨I.xl.1, e5.trans I.xl.1⟩, fun _ => .inr fun j j1 _ j3 => old' j j1 j3, fun _ => .inl (e3.trans_lt hlt),
    .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩, N' old⟩, old⟩
  · obtain ⟨g1, g2, -⟩ := I.fo j hj
    rw [hy j hj]
    exact ⟨by linarith, g2, (h1 j hj).le⟩
  · rw [e1, show (x l).1 * ((1 - β) * (x l).1) = (1 - β) * (x l).1 ^ 2 from by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
  · rw [h1 j hj, e2, h3]; constructor <;> linarith

/-- The account, `Home`, `Nest` and the ledger, for one level. -/
def Book {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ : ℝ) : Prop :=
  ∃ V P q k F, Acct col x y e l ρ V P q k (fun _ => False) ∧ Home x y l ρ V P ∧ Nest x l P ∧ Fee col y e l ρ V P q F (palette col).card

/-- **A follower looks.** -/
theorem book_foll (I : Acct col x y e l ρ V P q k fun _ => False) (D : Home x y l ρ V P) (N : Nest x l P) (E : Fee col y e l ρ V P q F (palette col).card) (C : Fix col x y e l) (C' : Fix col x y' e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) : LastPhase col x l ∨ Book col x y' e l ρ := by
  rcases I.foll_step C c3 h9 hW hi hyi hy hT (B' := fun _ => False) (fun _ h => h.elim) with h | ⟨h, J⟩ | ⟨Ξ, P', k', ⟨k1, k2, hs⟩, h0, hV, -, -, J, H⟩
  · exact .inl h
  · exact .inr ⟨V, P, q, k, F, J, by rw [h]; exact D, N, by rw [h]; exact E⟩
  right
  have hy' : ∀ j, j ≠ l → j ≠ i → y' j = y j := fun j _ h => hy j h
  have HM : ∀ P, Home x y' l ρ Ξ P := fun _ h => absurd h h0
  have N' := I.nest C H
  have hPP : P' = P ∨ (q ≠ l ∧ P' = insert q P) := H.imp_right fun h => ⟨h.1, h.2.1⟩
  rcases I.ld with ⟨hq, -⟩ | ⟨hq, m1, m2, ⟨p, hp, hF⟩, -, hyq, -⟩
  · obtain rfl := hPP.resolve_right fun h => h.1 hq
    exact ⟨Ξ, P', i, k', F, J, HM _, N', E.keep hV hy' fun h => absurd hq h⟩
  have h1 : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k') 1 := by rw [onWay_one]; exact hs
  by_cases hc : Ξ + cost n (palette col).card (x q).1 k ≤ V
  · by_cases hiq : i = q
    · -- called again: nothing is said of it, but it stays paid
      subst hiq
      have w := SevenOddSink.wt_le C hq m1 m2
      rcases hPP with rfl | ⟨-, rfl⟩
      · exact ⟨Ξ, P', i, k', F, J, HM _, N', E.keep hV hy' fun _ h => absurd rfl h⟩
      · exact ⟨Ξ, P, i, k', F, drop_q J C' hq I.nl N, HM _, N, E.keep hV hy' fun _ h => absurd rfl h⟩
    obtain ⟨F', E'⟩ := E.charge (Ξ := Ξ) (i := i) (y' := y') C hq m1 m2 hyq (by rw [← pr_eq C hq]; exact hc) (fun _ => by
      rw [← prs_eq C hq]
      exact call_steps C hq hi m1 m2 k1 k2 hp hF zero_le_one le_rfl h1 (.inl hiq)) hy' (hPP.imp_right And.right)
    exact ⟨Ξ, P', i, k', F', J, HM _, N', E'⟩
  · obtain ⟨-, -, hiq, -⟩ := (pays C hq hi m1 m2 k1 k2 hp hF zero_le_one le_rfl h1).resolve_left hc
    subst hiq
    rcases hPP with rfl | ⟨-, rfl⟩
    · exact ⟨Ξ, P', i, k', F, J, HM _, N', E.keep hV hy' fun _ h => absurd rfl h⟩
    · exact ⟨Ξ, P, i, k', F, drop_q J C' hq I.nl N, HM _, N, E.keep hV hy' fun _ h => absurd rfl h⟩

/-- **The leader looks.** -/
theorem book_lead (I : Acct col x y e l ρ V P q k fun _ => False) (D : Home x y l ρ V P) (N : Nest x l P) (E : Fee col y e l ρ V P q F (palette col).card) (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) : LastPhase col x l ∨ Book col x y' e l ρ := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, k, F, I, D, N, E⟩
  have hy' : ∀ {i} j, j ≠ l → j ≠ i → y' j = y j := fun j h _ => hy j h
  have eq_l : ∀ {Ξ}, q = l → (q ≠ l → q ≠ l → rowOf col Ξ q ≤ (y q).2) := fun h h' => absurd h h'
  rcases I.lead_step C c3 h9 hW hyl hy hT (B' := fun _ => False) (fun _ h => h) with h | ⟨J, h⟩ | ⟨h0, hlt, ⟨H, hH, h1, h3⟩, -⟩ | ⟨Ξ, P', hV, J, H, -, hS, hSd, g, t, t', hg, b1, b2⟩
  · exact .inl h
  · refine .inr ⟨V, P, q, k, F, J, ?_, N, ⟨E.f0, E.pay, E.inP, fun j j1 j2 => by rw [hy j j1]; exact E.lo j j1 j2, fun j j1 j2 => by rw [hy j j1]; exact E.st j j1 j2⟩⟩
    rcases h with h | K
    · rw [h]; exact D
    · exact D.brk I hy K
  · right
    have HM : ∀ P, Home x y' l ρ H P := fun _ h => absurd h h0
    have hHV : H ≤ V := by
      obtain ⟨j, j1, -⟩ := I.pin C c3 h9 l
      rw [← h1 j j1]; exact (I.fo j j1).2.2
    rcases I.ld with ⟨hq, -⟩ | ⟨hq, m1, m2, ⟨p, hp, hF⟩, -, hyq, -⟩
    · obtain ⟨J, old⟩ := home_step I C hy hT h0 hlt hH h1 h3 (Finset.Subset.refl P) (fun h => absurd hq h) I.nl (fun _ => N) (by linarith [I.pay]) hHV
      exact ⟨H, P, l, 0, F, J, HM _, N, E.keep hHV hy' (eq_l hq)⟩
    · obtain ⟨f1, f2⟩ := hF.2 hlt
      have hpay := homecoming_pays C hq m1 m2 hp
      have hc : H + cost n (palette col).card (x q).1 k ≤ V := by linarith
      have w0 := wt_pos C hq
      have w1 := SevenOddSink.wt_le C hq m1 m2
      have hl : l ∉ insert q P := fun h => (Finset.mem_insert.1 h).elim (fun h => hq h.symm) I.nl
      have N' : (∀ j, j ≠ l → j ∉ insert q P → ρ - 1 / 10 ≤ (y j).2) → Nest x l (insert q P) := fun old => I.nest (i := l) C (.inr ⟨hq, rfl, fun j j1 _ j3 => old j j1 j3⟩)
      obtain ⟨J, old⟩ := home_step I C hy hT h0 hlt hH h1 h3 (Finset.subset_insert q P) (fun _ => Finset.mem_insert_self _ _) hl N' (by
        have hp := I.pay
        by_cases hP : q ∈ P
        · rw [Finset.insert_eq_of_mem hP]; linarith
        · rw [Finset.sum_insert hP]; linarith) hHV
      obtain ⟨F', E'⟩ := E.charge (Ξ := H) (i := l) (y' := y') C hq m1 m2 hyq (by rw [← pr_eq C hq]; exact hc) (fun _ => by
        rw [← prs_eq C hq, cost_sum, Nat.sub_add_cancel m1]
        obtain ⟨M, s, M1, hs, hM, hlt', -⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) (k := 1) le_rfl (m1.trans m2)
        have h5 : p.2 = V - Real.sin (ang n (palette col).card 0 (x q).1 k) / 3 := by rw [hp]; rfl
        have h6 : 0 ≤ Real.sin (ang n (palette col).card 0 (x q).1 1) := Real.sin_nonneg_of_nonneg_of_le_pi (by rw [hM]; positivity) (by rw [hM]; linarith [Real.pi_pos])
        linarith [abs_nonneg (x l).1]) hy' (.inr rfl)
      exact ⟨H, insert q P, l, 0, F', J, HM _, N' old, E'⟩
  right
  by_cases hq : q = l
  · obtain rfl : P' = P := H.resolve_right fun h => h.1 hq
    exact ⟨Ξ, P', l, 0, F, J, fun h0 => .inl ⟨ray_mid C hg b1 h0, ray_mid C hg b2⟩, N, E.keep hV hy' (eq_l hq)⟩
  have h0 : (x l).1 ≠ 0 := fun h => hq (SevenOddFinal.none_called I h)
  clear J H b1 b2 hg hV
  obtain ⟨Ξ, g, hg, hG, t, t', t0, t1, t0', t1', b1, b2, b3⟩ := serve C h0 hS hSd hz
  obtain ⟨m1, m2, ⟨p, hp, hF⟩, -, hyq, -⟩ := (I.ld.resolve_left fun h => hq h.1).2
  have HM : ∀ P, Home x y' l ρ Ξ P := fun _ h => absurd h h0
  have hr1 := rk_pos (mem_palette col g)
  by_cases hc : Ξ + cost n (palette col).card (x q).1 k ≤ V
  · obtain ⟨-, P', J, H⟩ := I.good_step C c3 h9 (B' := fun _ => False) hy (fun _ h => h) hg hG t0 t1 t0' t1' b1 b2 b3
    obtain ⟨F', E'⟩ := E.charge (Ξ := Ξ) (i := l) (y' := y') C hq m1 m2 hyq (by rw [← pr_eq C hq]; exact hc) (fun hr => by
      rw [← prs_eq C hq]
      refine call_steps C hq hg m1 m2 hr1 (rk_le _ _) hp hF t0 t1 b1 ?_
      by_cases h : g = q
      · right; rw [h]; exact hr
      · exact .inl h) hy' (H.imp_right fun h => h.2.1)
    exact ⟨Ξ, P', l, 0, F', J, HM _, I.nest C H, E'⟩
  · obtain ⟨hV, ht, hgq, hk⟩ := (pays C hq hg m1 m2 hr1 (rk_le _ _) hp hF t0 t1 b1).resolve_left hc
    subst hgq
    have hk : ((k : ℕ) : ℝ) = rr col g := by exact_mod_cast hk.symm
    have xg := b3 ht
    obtain ⟨-, a1, a2, a3⟩ := C.ray hg t0 t1 b1
    obtain ⟨v1, -, v3⟩ := I.level C c3 h9 (i := l) (fun j h _ => hG j h) a1 a2 (by linarith)
    have yg : rowOf col Ξ g ≤ (y g).2 := by rw [row_eq]; linarith
    refine ⟨Ξ, P, l, 0, F, I.of_view C hy hg hG t0 t1 t0' t1' b1 b2 b3 v1 hV (by linarith [I.pay]) I.nl N (fun j j1 j3 => ?_) fun _ h => h.elim, HM _, N, E.keep hV hy' fun _ _ => yg⟩
    by_cases hj : j = g
    · subst hj
      exact .inr ⟨Prod.ext (C.yx j1) (le_antisymm (I.fo j j1).2.1 (by rw [xg]; exact yg)), xg⟩
    · exact (I.gd j j1 hj j3).imp_right fun h => by rw [v3 j j1 j1 h]; exact h

end ledger

/-! ## The numbers of nine robots -/

section nine

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b c g : Fin n} {ρ V : ℝ} {k : ℕ} {P : Finset (Fin n)} {F : Fin n → ℝ}

/-- A price with the angle in the middle of its step. -/
theorem pr_mid {d : ℕ} (hd : |((e j : ℕ) : ℝ) - half n| = d) (k : ℕ) :
    pr n e j k = 2 / 3 * (Real.sin (Real.pi / ((n : ℝ) * (3 : ℕ)) / 2) * Real.cos ((3 * d - 3 + k - 1 / 2) * (Real.pi / ((n : ℝ) * (3 : ℕ))))) := by
  unfold pr cost ang
  rw [sub_zero, hd, Real.sin_sub_sin]
  generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t
  push_cast
  rw [show ((((d : ℝ) - 1) * 3 + k) * t - (((d - 1) * 3 + k) * t - t)) / 2 = t / 2 by ring, show ((((d : ℝ) - 1) * 3 + k) * t + (((d - 1) * 3 + k) * t - t)) / 2 = (3 * d - 3 + k - 1 / 2) * t by ring]
  ring

/-- **The prices of nine robots**, in the first three columns from the middle. -/
theorem prices (h9 : n = 9) {d : ℕ} (hd : |((e j : ℕ) : ℝ) - half n| = d) :
    (d = 1 → 0.037 ≤ pr n e j 3 ∧ 0.0381 ≤ pr n e j 2) ∧ (d = 2 → 0.031 ≤ pr n e j 3 ∧ 0.0335 ≤ pr n e j 2) ∧ (d = 3 → 0.02 ≤ pr n e j 3) := by
  have hn : (n : ℝ) = 9 := by exact_mod_cast h9
  have t1 : Real.pi / ((n : ℝ) * (3 : ℕ)) ≤ 0.11636 := by rw [hn, div_le_iff₀ (by positivity)]; push_cast; linarith [Real.pi_lt_d4]
  have t2 : 0.11635 ≤ Real.pi / ((n : ℝ) * (3 : ℕ)) := by rw [hn, le_div_iff₀ (by positivity)]; push_cast; linarith [Real.pi_gt_d4]
  have hm := fun k => pr_mid (e := e) hd k
  generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t at *
  have s1 : 0.05812 ≤ Real.sin (t / 2) := by
    have b := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
    have : (t / 2) ^ 3 ≤ 0.05818 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    norm_num at this ⊢; linarith
  -- the cosine by twice the half of the angle
  have cb : ∀ z u c : ℝ, 0 ≤ z → z ≤ 2 * u → u ≤ 1 → 0 ≤ c → c ≤ 2 * (1 - u ^ 2 / 2) ^ 2 - 1 → c ≤ Real.cos z := fun z u c z0 z1 u1 c0 h => by
    have a1 := Real.one_sub_sq_div_two_le_cos (x := z / 2)
    have a2 : (z / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a3 : u ^ 2 ≤ 1 := pow_le_one₀ (by linarith) u1
    have a4 : 1 - u ^ 2 / 2 ≤ Real.cos (z / 2) := by linarith
    have a5 := pow_le_pow_left₀ (by linarith) a4 2
    have a6 := Real.cos_two_mul (z / 2)
    rw [show 2 * (z / 2) = z by ring] at a6
    linarith
  have fin : ∀ z u c b : ℝ, 0 ≤ z → z ≤ 2 * u → u ≤ 1 → 0 ≤ c → c ≤ 2 * (1 - u ^ 2 / 2) ^ 2 - 1 → b ≤ 2 / 3 * (0.05812 * c) → b ≤ 2 / 3 * (Real.sin (t / 2) * Real.cos z) := fun z u c b z0 z1 u1 c0 h hb => by
    have h1 := cb z u c z0 z1 u1 c0 h
    have := mul_le_mul s1 h1 c0 (by linarith)
    linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h
  · rw [hm, hm]; push_cast
    exact ⟨fin _ 0.14546 0.957 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fin _ 0.08728 0.9845 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [hm, hm]; push_cast
    exact ⟨fin _ 0.32 0.8002 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fin _ 0.26182 0.865 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [hm]; push_cast
    exact fin _ 0.49454 0.53 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Three different entries of the ledger. -/
theorem three_le (E : Fee col y e l ρ V P l F) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : V + (F a + F b + F c) ≤ ρ := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b, c} : Finset (Fin n))) fun j _ _ => E.f0 j
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3] at h
  linarith [E.pay]

/-- **A paid follower of nine robots is at most two columns from the middle.** -/
theorem near (C : Fix col x y e l) (h9 : n = 9) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (hv : ρ - 1 / 10 ≤ V) (hl : l ∉ P) (ha : a ∈ P) :
    ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ |((e a : ℕ) : ℝ) - half n| = d ∧ |(x a).1| = d := by
  have ex : ∀ {j}, |(x j).1| = (1 : ℕ) → j ≠ l → j ∈ P → 0.037 ≤ F j := fun {j} h hj hP => by
    obtain ⟨d, -, -, d3, d4⟩ := dist C hj
    have : d = 1 := by exact_mod_cast d4.symm.trans h
    exact ((prices h9 d3).1 this).1.trans (E.inP j hP)
  have ex2 : ∀ {j}, |(x j).1| = (2 : ℕ) → j ≠ l → j ∈ P → 0.031 ≤ F j := fun {j} h hj hP => by
    obtain ⟨d, -, -, d3, d4⟩ := dist C hj
    have : d = 2 := by exact_mod_cast d4.symm.trans h
    exact ((prices h9 d3).2.1 this).1.trans (E.inP j hP)
  obtain ⟨u, u', u1, u2, u3, u4, u5⟩ := at_col C (d := 1) (by norm_num) (by omega)
  obtain ⟨v, v', v1, v2, v3, v4, v5⟩ := at_col C (d := 2) (by norm_num) (by omega)
  have ne : ∀ {f g} {d d' : ℕ}, |(x f).1| = d → |(x g).1| = d' → d ≠ d' → f ≠ g := fun h1 h2 h h' => h (by rw [h', h2] at h1; exact_mod_cast h1.symm)
  -- nobody three columns out
  have far : ∀ {b}, b ∈ P → |(x b).1| = (3 : ℕ) → False := fun {b} hb h3 => by
    have bl : b ≠ l := fun h => hl (h ▸ hb)
    have Fb : 0.02 ≤ F b := by
      obtain ⟨d, -, -, d3, d4⟩ := dist C bl
      have : d = 3 := by exact_mod_cast d4.symm.trans h3
      exact ((prices h9 d3).2.2 this).trans (E.inP b hb)
    have lt1 : ∀ {f}, |(x f).1| = (1 : ℕ) → |(x f).1| < |(x b).1| := fun h => by rw [h, h3]; norm_num
    have lt2 : ∀ {f}, |(x f).1| = (2 : ℕ) → |(x f).1| < |(x b).1| := fun h => by rw [h, h3]; norm_num
    have key : ∀ {f g g'}, f ∈ P → g ∈ P → g' ∈ P → f ≠ g → f ≠ g' → g ≠ g' → f ≠ b → g ≠ b → g' ≠ b → 0.1 < F f + F g + F g' + F b → False := fun {f g g'} _ _ _ a1 a2 a3 a4 a5 a6 h => by
      have h' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({f, g, g', b} : Finset (Fin n))) fun j _ _ => E.f0 j
      rw [Finset.sum_insert (by simp [a1, a2, a4]), Finset.sum_insert (by simp [a3, a5]), Finset.sum_pair a6] at h'
      norm_num at h; linarith [E.pay]
    have one : ∀ {f g}, f ≠ l → g ≠ l → f ≠ g → |(x f).1| < |(x b).1| → |(x g).1| < |(x b).1| → f ∈ P ∨ g ∈ P := fun h1 h2 h h3 h4 => N b hb _ _ h1 h2 h h3 h4
    have uv := ne u4 v4 (by norm_num)
    have uv' := ne u4 v5 (by norm_num)
    have u'v := ne u5 v4 (by norm_num)
    have u'v' := ne u5 v5 (by norm_num)
    have ub := ne u4 h3 (by norm_num)
    have u'b := ne u5 h3 (by norm_num)
    have vb := ne v4 h3 (by norm_num)
    have v'b := ne v5 h3 (by norm_num)
    by_cases hu : u ∈ P
    · have Fu := ex u4 u1 hu
      by_cases hu' : u' ∈ P
      · have Fu' := ex u5 u2 hu'
        rcases one v1 v2 v3 (lt2 v4) (lt2 v5) with h | h
        · have := ex2 v4 v1 h
          exact key hu hu' h u3 uv u'v ub u'b vb (by norm_num at *; linarith)
        · have := ex2 v5 v2 h
          exact key hu hu' h u3 uv' u'v' ub u'b v'b (by norm_num at *; linarith)
      · have h := (one u2 v1 u'v (lt1 u5) (lt2 v4)).resolve_left hu'
        have h' := (one u2 v2 u'v' (lt1 u5) (lt2 v5)).resolve_left hu'
        have := ex2 v4 v1 h
        have := ex2 v5 v2 h'
        exact key hu h h' uv uv' v3 ub vb v'b (by norm_num at *; linarith)
    · have h0 := (one u1 u2 u3 (lt1 u4) (lt1 u5)).resolve_left hu
      have h := (one u1 v1 uv (lt1 u4) (lt2 v4)).resolve_left hu
      have h' := (one u1 v2 uv' (lt1 u4) (lt2 v5)).resolve_left hu
      have := ex u5 u2 h0
      have := ex2 v4 v1 h
      have := ex2 v5 v2 h'
      exact key h0 h h' u'v u'v' v3 u'b vb v'b (by norm_num at *; linarith)
  have al : a ≠ l := fun h => hl (h ▸ ha)
  obtain ⟨d, d1, d2, d3, d4⟩ := dist C al
  have hd : (d = 1 ∨ d = 2) ∨ d = 3 ∨ d = 4 := by omega
  rcases hd with h | rfl | rfl
  · exact ⟨d, h, d3, d4⟩
  · exact (far ha d4).elim
  · obtain ⟨w, w', w1, w2, w3, w4, w5⟩ := at_col C (d := 3) (by norm_num) (by omega)
    rcases N a ha w w' w1 w2 w3 (by rw [w4, d4]; norm_num) (by rw [w5, d4]; norm_num) with h | h
    · exact (far h w4).elim
    · exact (far h w5).elim

/-- A follower with a target below its row has been paid. -/
theorem low_paid (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (hj : j ≠ l) (h : (y j).2 < rowOf col V j) : j ∈ P := by
  by_contra hP
  have h1 := S.ac.top C
  have h2 := S.ac.lv
  have := rr_one col j
  rcases S.ac.gd j hj hj hP with h' | ⟨h3, h4⟩
  · rw [row_eq] at h; linarith
  · rw [h3, h4] at h; exact lt_irrefl _ h

/-- A follower of the last rank has no target below its row. -/
theorem low_rank_last (S : Last col x y e l i ρ V P k) (hj : j ≠ l) (h : (y j).2 < rowOf col V j) : rr col j < (palette col).card := by
  refine lt_of_le_of_ne (rk_le _ _) fun h3 => ?_
  have h3 : ((rr col j : ℕ) : ℝ) = (palette col).card := by exact_mod_cast h3
  rw [row_eq] at h
  linarith [(S.ac.fo j hj).1]

/-- `low_rank_last` for exactly three colours, in the form that the files on three colours use. -/
theorem low_rank (S : Last col x y e l i ρ V P k) (c3 : (palette col).card = 3) (hj : j ≠ l) (h : (y j).2 < rowOf col V j) : rr col j < 3 :=
  (low_rank_last S hj h).trans_eq c3

/-- **Two of the followers before the last rank are not low**, for nine robots and a leader of the last rank: besides any one there is another. -/
theorem spare (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (c3 : (palette col).card = 3) (h9 : n = 9) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (rl : rr col l = 3) (u : Fin n) :
    ∃ f, f ≠ l ∧ f ≠ u ∧ rr col f < 3 ∧ rowOf col V f ≤ (y f).2 := by
  have hv := S.ac.lv
  -- three low ones, one of the first rank, cost too much
  have key : ∀ {a b c}, a ≠ l → b ≠ l → c ≠ l → a ≠ b → a ≠ c → b ≠ c → rr col a = 1 → (y a).2 < rowOf col V a → (y b).2 < rowOf col V b → (y c).2 < rowOf col V c → False :=
    fun {a b c} a1 b1 c1 h1 h2 h3 ra la lb lc => by
    obtain ⟨d, d1, d2, d3⟩ := near C h9 N E hv S.ac.nl (low_paid S C a1 la)
    obtain ⟨d', d1', d2', d3'⟩ := near C h9 N E hv S.ac.nl (low_paid S C b1 lb)
    obtain ⟨d'', d1'', d2'', d3''⟩ := near C h9 N E hv S.ac.nl (low_paid S C c1 lc)
    have fa := ((E.lo3 a1 a1 la).2 ra).1
    have fb := (E.lo3 b1 b1 lb).1
    have fc := (E.lo3 c1 c1 lc).1
    have h := three_le E h1 h2 h3
    have pa := prices h9 d2
    have pb := prices h9 d2'
    have pc := prices h9 d2''
    have no : ¬ (d = 2 ∧ d' = 2 ∧ d'' = 2) := fun ⟨g1, g2, g3⟩ =>
      SevenOddSink.three_far C a1 b1 c1 h1 h2 h3 (by rw [d3, d3', g1, g2]) (by rw [d3, d3'', g1, g3])
    rcases d1 with g1 | g1 <;> rcases d1' with g2 | g2 <;> rcases d1'' with g3 | g3 <;>
    first
      | exact no ⟨g1, g2, g3⟩
      | (first | have qa := (pa.1 g1).2 | have qa := (pa.2.1 g1).2
         first | have qb := (pb.1 g2).1 | have qb := (pb.2.1 g2).1
         first | have qc := (pc.1 g3).1 | have qc := (pc.2.1 g3).1
         norm_num at qa qb qc; linarith)
  by_contra hno
  push Not at hno
  have rlc : rr col l = (palette col).card := rl.trans c3.symm
  obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := two_of C rlc (k := 1) le_rfl (by omega)
  obtain ⟨h₁, h₂, e3, ⟨e4, e5⟩, e6, e7⟩ := two_of C rlc (k := 2) (by norm_num) (by omega)
  have ne : ∀ {f g : Fin n}, rr col f = 1 → rr col g = 2 → f ≠ g := fun h1 h2 h => by rw [h, h2] at h1; omega
  have lo : ∀ {f}, f ≠ l → f ≠ u → rr col f < 3 → (y f).2 < rowOf col V f := fun h1 h2 h3 => hno _ h1 h2 h3
  by_cases a1 : g₁ = u
  · subst a1
    exact key g6 e4 e6 (ne g7 e5) (ne g7 e7) e3 g7 (lo g6 g3.symm (by omega)) (lo e4 (ne g5 e5).symm (by omega)) (lo e6 (ne g5 e7).symm (by omega))
  by_cases a2 : g₂ = u
  · subst a2
    exact key g4 e4 e6 (ne g5 e5) (ne g5 e7) e3 g5 (lo g4 a1 (by omega)) (lo e4 (ne g7 e5).symm (by omega)) (lo e6 (ne g7 e7).symm (by omega))
  by_cases a3 : h₁ = u
  · subst a3
    exact key g4 g6 e6 g3 (ne g5 e7) (ne g7 e7) g5 (lo g4 a1 (by omega)) (lo g6 a2 (by omega)) (lo e6 e3.symm (by omega))
  · exact key g4 g6 e4 g3 (ne g5 e5) (ne g7 e5) g5 (lo g4 a1 (by omega)) (lo g6 a2 (by omega)) (lo e4 a3 (by omega))

/-- **Besides any low follower one of the first rank has its target above `V - 5/2`**, for nine robots and a leader of the last rank. -/
theorem high (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (c3 : (palette col).card = 3) (h9 : n = 9) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (rl : rr col l = 3) (ha : a ≠ l)
    (la : (y a).2 < rowOf col V a) : ∃ p, p ≠ l ∧ p ≠ a ∧ rr col p = 1 ∧ V - 5 / 2 < (y p).2 := by
  have hv := S.ac.lv
  by_contra hno
  push Not at hno
  have lw : ∀ {f}, rr col f = 1 → (y f).2 ≤ V - 5 / 2 → (y f).2 < rowOf col V f := fun h1 h2 => by rw [row_eq, h1]; push_cast; linarith
  -- `f` and `g` low, `g` with a target at `V - 5/2` or lower
  have key : ∀ {f g}, f ≠ l → g ≠ l → f ≠ g → rr col f = 1 → rr col g = 1 → (y f).2 < rowOf col V f → (y g).2 ≤ V - 5 / 2 → False := fun {f g} f1 g1 hne rf rg lf hg => by
    have lg := lw rg hg
    have fP := low_paid S C f1 lf
    obtain ⟨d, d1, d2, d3⟩ := near C h9 N E hv S.ac.nl fP
    obtain ⟨d', d1', d2', d3'⟩ := near C h9 N E hv S.ac.nl (low_paid S C g1 lg)
    have ff := ((E.lo3 f1 f1 lf).2 rf).1
    have fg := ((E.lo3 g1 g1 lg).2 rg).2 hg
    have pf := prices h9 d2
    have pg := prices h9 d2'
    have two : F f + F g + V ≤ ρ := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({f, g} : Finset (Fin n))) fun j _ _ => E.f0 j
      rw [Finset.sum_pair hne] at h
      linarith [E.pay]
    rcases d1 with g1' | g1' <;> rcases d1' with g2 | g2
    · have := (pf.1 g1').2; have := pg.1 g2; norm_num at *; linarith
    · have := (pf.1 g1').2; have := pg.2.1 g2; norm_num at *; linarith
    · have := (pf.2.1 g1').2; have := pg.1 g2; norm_num at *; linarith
    · obtain ⟨u, u', u1, u2, u3, u4, u5⟩ := at_col C (d := 1) (by norm_num) (by omega)
      have un : ∀ {u}, u ≠ l → |(x u).1| = (1 : ℕ) → u ∈ P → False := fun {u} h1 h2 h3 => by
        obtain ⟨d₁, -, -, a3, a4⟩ := dist C h1
        have hd : d₁ = 1 := by exact_mod_cast a4.symm.trans h2
        have pu := ((prices h9 a3).1 hd).1.trans (E.inP u h3)
        have uf : u ≠ f := fun h => by rw [h, d3, g1'] at h2; norm_num at h2
        have ug : u ≠ g := fun h => by rw [h, d3', g2] at h2; norm_num at h2
        have h := three_le E uf ug hne
        have := (pf.2.1 g1').2; have := pg.2.1 g2; norm_num at *; linarith
      rcases N f fP u u' u1 u2 u3 (by rw [u4, d3, g1']; norm_num) (by rw [u5, d3, g1']; norm_num) with h | h
      · exact un u1 u4 h
      · exact un u2 u5 h
  obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := two_of C (rl.trans c3.symm) (k := 1) le_rfl (by omega)
  by_cases a1 : g₁ = a
  · subst a1; exact key g4 g6 g3 g5 g7 la (hno g₂ g6 g3.symm g7)
  by_cases a2 : g₂ = a
  · subst a2; exact key g6 g4 g3.symm g7 g5 la (hno g₁ g4 a1 g5)
  · exact key g4 g6 g3 g5 g7 (lw g5 (hno g₁ g4 a1 g5)) (hno g₂ g6 a2 g7)

end nine

/-! ## The prices are used up: the level stays -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a q p : Fin n} {v η V V' ρ : ℝ} {P P' L : Finset (Fin n)}

/-- **What is kept beside `SevenOddSink.Sk`** while the level is `V`: on the middle column the leader is at the level (`md`); every follower but the one that is called now keeps its target above its bound `β` (`up`), and so does `a`, or its last call was
wrong and the leader has gone outwards since (`aw`).  `bu` (task 7609): with `a` at `V - κ + 1/2` or lower its target is not higher than `V - κ + 1/2`. -/
structure Kt {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (a : Fin n) (β : Fin n → ℝ) (q : Fin n) : Prop where
  md : (x l).1 = 0 → (x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)
  up : ∀ j, j ≠ l → j ≠ a → j ≠ q → β j ≤ (y j).2
  aw : (β a ≤ (x a).2 ∧ β a ≤ (y a).2) ∨ Af col x y l V a
  bu : (x a).2 ≤ V - (palette col).card + 1 / 2 → (y a).2 ≤ V - (palette col).card + 1 / 2

/-- **A move keeps what follows a call.** -/
theorem af_move (h : Af col x y l V j) (hj : j ≠ l) (C : Fix col x y e l) (C' : Fix col x' y e l) (H : Mv x y x') : Af col x' y l V j := by
  obtain ⟨k, p, k1, k2, hp, hR, hO, hl, hq⟩ := h
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have f2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have hm := hO.move b0 b1
  have hw := (hO.way b0 b1).1
  have hs := (SevenOddHeld.out_step (x := x) hO b0 b1).side
  rw [← hβ] at hm hw hs
  refine ⟨k, p, k1, k2, by rw [C.same C' hj]; exact hp, ⟨?_, fun h => ?_⟩, hm.mono fun j hj => hj.elim, fun h => ?_, hq⟩
  · have h1 := mul_pos hR.1 hs
    by_contra h
    nlinarith [mul_nonneg (sq_nonneg (x l).1) (neg_nonneg.2 (not_lt.1 h))]
  · obtain ⟨h1, h2, -⟩ := hw h
    obtain ⟨g1, g2⟩ := hR.2 h1
    exact ⟨g1.trans h2, by rw [f2, hl h1, sub_self, mul_zero, add_zero]; exact g2⟩
  · rw [f2, hl (hw h).1]; ring

/-- On the middle column no call is pending. -/
theorem af_mid (h : Af col x y l V j) (h0 : (x l).1 = 0) : False := by
  obtain ⟨_, _, -, -, -, hR, -⟩ := h
  have := hR.1; rw [h0, mul_zero] at this; exact lt_irrefl _ this

/-- **The level cannot sink**: the paid followers have used up all that the state allows. -/
theorem tight (J : Sk col x y e l v η V' a P' q) (C : Fix col x y e l) (hs : P ⊆ P') (hP : ∑ j ∈ P, wt n (palette col).card e j = η) : V' = v - η := by
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hs fun j (hj : j ∈ P') _ => (wt_pos C (J.pl j hj)).le
  linarith [J.pay, J.lv.1]

variable {β : Fin n → ℝ} (I : Sk col x y e l v η V a P q) (K : Kt col x y l V a β q) (C : Fix col x y e l) (D : FewPaid n (palette col).card e l η P) (hv : v - η = V)
include I K C

/-- **A move.** -/
theorem kt_move (C' : Fix col x' y e l) (H : Mv x y x') : Kt col x' y l V a β q := by
  refine ⟨fun h0' => ?_, K.up, K.aw.imp (fun h => ⟨H.ge h.1 h.2, h.2⟩) fun h => af_move h I.bd.al C C' H, fun h => by_contra fun h' =>
    absurd h (not_le.2 (SevenOddRank.gt_mv H (not_le.1 fun h'' => h' (K.bu h'')) (not_le.1 h')))⟩
  obtain ⟨γ, b0, b1, hγ⟩ := id H l
  have f1 : (x' l).1 = (x l).1 + γ * ((y l).1 - (x l).1) := by rw [hγ]; rfl
  have f2 : (x' l).2 = (x l).2 + γ * ((y l).2 - (x l).2) := by rw [hγ]; rfl
  have out : ¬ Out (x l) (y l) (fun _ : Fin n => False) x := fun ho => by
    have := (ho.move b0 b1).side
    rw [← hγ, h0', zero_mul] at this; exact lt_irrefl _ this
  rcases I.ld with ⟨-, ⟨-, h1, -⟩ | ⟨g, hg, t, t', -, -, -, -, c1, c2, -⟩ | ⟨h0, -, h2⟩⟩ | ⟨-, _, _, -, -, -, -, h1, -⟩
  · exact absurd h1 out
  · have sg : signalFor col x' 0 V g = signalFor col x 0 V g := by unfold signalFor; rw [C.same C' hg]
    have c3 : x' l = onWay 0 V (signalFor col x' 0 V g) (t + γ * (t' - t)) := by rw [sg, hγ, ← way_ray, ← c1, ← c2]
    exact ⟨ray_mid C' hg c3 h0', ray_mid C hg c2⟩
  · obtain ⟨m1, m2⟩ := K.md h0
    refine ⟨?_, m2⟩
    by_cases h3 : (y l).1 = 0
    · rw [f2, m1, m2 h3]; ring
    · rw [f2, h2.resolve_left h3, m1]; ring
  · exact absurd h1 out

include D hv

omit K in
/-- **A last signal for `a` before the final phase** does not bring it below its bound. -/
theorem a_signal (rl : rr col l = (palette col).card) (ba : β a ≤ V - (palette col).card - 1 / 2 ∨ (V - (palette col).card - 1 / 2 < β a ∧ β a ≤ V - (palette col).card + 3 / 4)) {z : ℝ × ℝ} {M : ℝ} {k : ℕ}
    (hx : β a ≤ (x a).2) (hz : V - (palette col).card - 1 / 2 ≤ z.2) (hL : SevenSpanMid.LastSig col x l a z M k) : β a ≤ z.2 := by
  rcases ba with ba | ⟨b1, b2⟩
  · exact ba.trans hz
  by_contra hlt
  have hd := hL.down (by linarith)
  have hk : ((k : ℕ) : ℝ) = (palette col).card := by exact_mod_cast hd.1.trans rl
  have o := hL.own
  have n1 := hL.new.1
  rw [hk] at o n1
  have key : ∀ g, g ≠ l → g ≠ a → Fit col x y v η V g → (x g).2 ≠ M - rr col g := fun g g1 g2 h h' => by
    have := rr_one col g
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · rw [row_eq] at h; linarith
  obtain ⟨g, g1, ⟨g2, g3⟩, -, g5⟩ := I.pick D a
  obtain ⟨g', g1', ⟨g2', g3'⟩, -, g5'⟩ := I.pick D g
  exact SevenOddSink.three_far C I.bd.al g2 g2' g3.symm g3'.symm g1'.symm (hd.2.2.1 g g2 g3 (key g g2 g3 g5)).symm (hd.2.2.1 g' g2' g3' (key g' g2' g3' g5')).symm

omit K in
/-- **A last signal for `a` at `V - κ + 1/2` or lower** is not higher than `V - κ + 1/2`, `κ` colours: the pattern is that of `V`, or `a` is higher. -/
theorem a_under {z : ℝ × ℝ} {M : ℝ} {k : ℕ} (hz : z ≠ x a) (hx : (x a).2 ≤ V - (palette col).card + 1 / 2) (hL : SevenSpanMid.LastSig col x l a z M k) : z.2 ≤ V - (palette col).card + 1 / 2 := by
  have k2 : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast hL.k2
  obtain ⟨o1, o2⟩ := hL.own
  obtain ⟨n1, n2⟩ := hL.new
  -- a good follower is on its row, and `M ≤ V - 1/4`
  have key : ∀ g, g ≠ l → g ≠ a → Fit col x y v η V g → (x g).2 = V - rr col g - 1 / 2 := fun g g1 g2 h => by
    have := rr_one col g
    obtain ⟨p1, p2⟩ := hL.pat.1 g ⟨g1, g2⟩
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · rw [h, row_eq]
  obtain ⟨g, g1, ⟨g2, g3⟩, -, g5⟩ := I.pick D a
  obtain ⟨g', g1', ⟨g2', g3'⟩, -, g5'⟩ := I.pick D g
  have e := key g g2 g3 g5
  have e' := key g' g2' g3' g5'
  have p1 := (hL.pat.1 g ⟨g2, g3⟩).1
  have hM : M = V - 1 / 2 := by
    by_contra hM
    have off : (x g).2 ≠ M - rr col g := fun h => hM (by linarith)
    have off' : (x g').2 ≠ M - rr col g' := fun h => hM (by linarith)
    have col2 : |(x g).1| = |(x a).1| ∧ |(x g').1| = |(x a).1| := by
      by_cases h : (x a).2 = M - k
      · have hd := (hL.down (lt_of_le_of_ne (n2.trans h.ge) fun h' => hz (Prod.ext hL.side h'))).2.2.1
        exact ⟨hd g g2 g3 off, hd g' g2' g3' off'⟩
      · exact ⟨hL.pair h g g2 g3 off, hL.pair h g' g2' g3' off'⟩
    exact SevenOddSink.three_far C I.bd.al g2 g2' g3.symm g3'.symm g1'.symm col2.1.symm col2.2.symm
  have k1 : ((palette col).card : ℝ) < k + 2 := by linarith
  have k1 : ((palette col).card : ℝ) + 1 ≤ k + 2 := by exact_mod_cast (by exact_mod_cast k1 : (palette col).card < k + 2)
  linarith

/-- **A follower looks.** -/
theorem kt_foll (_c3 : 3 ≤ (palette col).card) (rl : rr col l = (palette col).card) (hβ : ∀ j, j ≠ l → β j ≤ V - rr col j - 1 / 2)
    (ba : β a ≤ V - (palette col).card - 1 / 2 ∨ (V - (palette col).card - 1 / 2 < β a ∧ β a ≤ V - (palette col).card + 3 / 4)) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x i ρ (y' i)) : Fin4 col x l a V ∨ ∃ q', Sk col x y' e l v η V a P q' ∧ Kt col x y' l V a β q' := by
  have hyl := hy l hi.symm
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]; exact .inr ⟨q, I, K⟩
  by_cases h0 : (x l).1 = 0
  · have hL : Look col x i (y' i) := by
      obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
    obtain ⟨M, k, hL⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    rcases I.last C D h0 hi hyi hz hL with h | ⟨h1, h2⟩
    · exact .inl h
    refine .inr ⟨q, I.keep hi hy C h1 (h2.imp_right fun ⟨b1, b2, b3, b4⟩ => ⟨b1, b2, b3, b4, h0⟩), ⟨by rw [hyl]; exact K.md, fun j j1 j2 j3 => ?_, .inl ?_, fun hx => ?_⟩⟩
    · by_cases hji : j = i
      swap
      · rw [hy j hji]; exact K.up j j1 j2 j3
      rcases h2 with ⟨h, -⟩ | ⟨-, -, h, -⟩
      · exact absurd (hji.trans h) j2
      · rw [hji]; exact (hβ i hi).trans h.le
    · obtain ⟨a1, a2⟩ := K.aw.resolve_right fun h => af_mid h h0
      refine ⟨a1, ?_⟩
      by_cases hia : i = a
      · subst hia; exact a_signal I C D hv rl ba a1 h1 hL
      · rw [hy a (Ne.symm hia)]; exact a2
    · by_cases hia : i = a
      · subst hia; exact a_under I C D hv hz hx hL
      · rw [hy a (Ne.symm hia)]; exact K.bu hx
  obtain ⟨Ξ, k, k1, k2, hs, hG, hxi, z1, z2, -, hr, hin, han⟩ := I.call C D hW h0 hi hρ hT hz
  have hΞ : V = Ξ := le_antisymm (by linarith [hr.1]) hr.2
  subst hΞ
  obtain ⟨c1, c2, c3', c4, c5⟩ := C.facts hi k1 k2 hs
  have hs1 : x l = onWay 0 V (sig n (palette col).card 0 V (x i).1 k) 1 := by rw [onWay_one]; exact hs
  have hlt5 : |(x l).1| < 2 / 5 := by linarith
  -- the call before was for the same follower
  have hq : q = l ∨ i = q := by
    rcases I.ld with ⟨h, -⟩ | ⟨⟨hql, -⟩, k', p', k1', k2', hp', hR, -⟩
    · exact .inl h
    · exact .inr (stays C hql hi k1' k2' k1 k2 hp' hR zero_le_one le_rfl hs1).2.1
  have hO : Out (x l) (y l) (fun _ : Fin n => False) x ∧ (y l).2 = (x l).2 := by
    rcases I.ld with ⟨-, ⟨-, h1, h2⟩ | ⟨p', hp', t, t', t0, t1, t0', t1', b1, b2, b3⟩ | ⟨h, -⟩⟩ | ⟨-, _, _, -, -, -, -, h1, h2, -⟩
    · exact ⟨h1, h2 hlt5⟩
    · have r0 := (C.ray hp' t0 t1 b1).1
      rw [c1] at r0
      have ht : t = 1 := by nlinarith
      have hx : x l = signalFor col x 0 V p' := by rw [b1, ht, onWay_one]
      obtain ⟨rfl, rfl⟩ := C.dec hi hp' k1 k2 (rk_pos (mem_palette col p')) (rk_le _ _) hs hx
      rcases b3 ht with h | h
      · have : y l = x l := by rw [b1, b2, h, ht]
        rw [this]; exact ⟨Out.self c4, rfl⟩
      · rw [hyi] at h
        change V - ((rr col i : ℕ) : ℝ) - 1 / 2 ≤ _ at z1
        linarith
    · exact absurd h c4
    · exact ⟨h1, h2 hlt5⟩
  have hAf : Af col x y' l V i := ⟨k, x l, k1, k2, hs, Rl.self c4, by rw [hyl]; exact hO.1, fun _ => by rw [hyl]; exact hO.2, fun h => by rw [← h]; exact z1⟩
  have hRd : Rd col x y' l V := .inl ⟨c4, by rw [hyl]; exact hO.1, fun _ => by rw [hyl]; exact hO.2⟩
  have neq : ∀ j, j ≠ l → j ≠ i → j ≠ q := fun j j1 j2 h => hq.elim (fun h' => j1 (h.trans h')) fun h' => j2 (h.trans h'.symm)
  right
  by_cases hia : i = a
  · have hql : q = l := by
      rcases I.ld with ⟨h, -⟩ | ⟨⟨h1, h2⟩, -⟩
      · exact h
      · exact absurd (hia.symm.trans (hq.resolve_left h1)).symm h2
    refine ⟨l, I.called C hi hyi hy k1 k2 hs hG hxi z1 z2 hr hin han hO.2 I.pl I.pay (fun j j1 j2 _ j4 => ⟨fun h => j2 (h.trans hia), by rw [hql]; exact j1, j4⟩) (.inl ⟨rfl, hRd⟩),
      ⟨fun h => absurd h c4, fun j j1 j3 _ => ?_, .inr (hia ▸ hAf), fun hx => by subst hia; exact z2.le.trans hx⟩⟩
    have hji : j ≠ i := fun h => j3 (h.trans hia)
    rw [hy j hji]; exact K.up j j1 j3 (neq j j1 hji)
  · refine ⟨i, I.called C hi hyi hy k1 k2 hs hG hxi z1 z2 hr hin han hO.2 I.pl I.pay (fun j j1 _ j3 j4 => ⟨j3, neq j j1 j3, j4⟩) (.inr ⟨⟨hi, hia⟩, hAf⟩),
      ⟨fun h => absurd h c4, fun j j1 j3 j2 => ?_, .inl ?_, by rw [hy a (Ne.symm hia)]; exact K.bu⟩⟩
    · rw [hy j j2]; exact K.up j j1 j3 (neq j j1 j2)
    · rw [hy a (Ne.symm hia)]
      refine K.aw.resolve_right fun ⟨k', p', k1', k2', hp', hR, _⟩ => hia ?_
      exact (stays C I.bd.al hi k1' k2' k1 k2 hp' hR zero_le_one le_rfl hs1).2.1

/-- **The leader looks.** -/
theorem kt_lead (hβ : ∀ j, j ≠ l → β j ≤ V - rr col j - 1 / 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l ρ (y' l)) : Fin4 col x l a V ∨ ∃ P' q', Sk col x y' e l v η V a P' q' ∧ P ⊆ P' ∧ Kt col x y' l V a β q' := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨P, q, I, Finset.Subset.rfl, K⟩
  have hlv := I.lv
  -- after a service nobody is called, and the last call was right
  have done : ∀ {g t}, g ≠ l → 0 ≤ t → t ≤ 1 → x l = onWay 0 V (signalFor col x 0 V g) t → (∀ j, j ≠ l → j ≠ a → β j ≤ (y' j).2) ∧ β a ≤ (x a).2 ∧ β a ≤ (y' a).2 := fun {g t} hg t0 t1 b1 => by
    refine ⟨fun j j1 j3 => ?_, ?_⟩
    · rw [hy j j1]
      by_cases hj : j = q
      · subst hj
        obtain ⟨-, k, S, k1, k2, hS, hR, -, -, h⟩ := I.ld.resolve_left fun h => j1 h.1
        obtain ⟨-, a1, a2, -⟩ := stays C j1 hg k1 k2 (rk_pos (mem_palette col g)) (rk_le _ _) hS hR t0 t1 b1
        exact (hβ j j1).trans (h (by rw [← a2, a1]))
      · exact K.up j j1 j3 hj
    · rw [hy a I.bd.al]
      refine K.aw.resolve_right fun ⟨k, S, k1, k2, hS, hR, _, _, h⟩ => ?_
      obtain ⟨-, a1, a2, -⟩ := stays C I.bd.al hg k1 k2 (rk_pos (mem_palette col g)) (rk_le _ _) hS hR t0 t1 b1
      have := h (by rw [← a2, a1])
      linarith [I.yaa]
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h1, h2, h3⟩ | B | ⟨hS, hSd⟩
  · exact (I.no_home C D hW h1 h2 h3).elim
  · have lev : |(x l).1| < 2 / 5 → (y' l).2 = (x l).2 := fun hx => by
      refine le_antisymm B.le (not_lt.1 fun h => ?_)
      linarith [B.dn hx h a I.bd.al, I.xa, rr_one col a, (I.hh hx).1]
    refine .inr ⟨P, q, ⟨I.e0, I.e1, bd_brk I.bd C hW hyl hy hT B, I.lv, fun j hj => by rw [hy j hj]; exact I.fo j hj, ⟨I.xl.1, B.le.trans I.xl.1⟩,
      fun hx => by rw [lev hx]; exact ⟨(I.hh hx).1, (I.hh hx).1⟩, I.xa, fun j j1 j2 => by rw [hy j j1]; exact I.mv j j1 j2, fun j j1 j2 j3 j4 => ?_, I.pl, I.pay, ?_⟩,
      Finset.Subset.rfl, ⟨fun h0 => ⟨(K.md h0).1, fun _ => (lev (by rw [h0, abs_zero]; norm_num)).trans (K.md h0).1⟩, fun j j1 => by rw [hy j j1]; exact K.up j j1, ?_, by rw [hy a I.bd.al]; exact K.bu⟩⟩
    · have := I.gd j j1 j2 j3 j4
      unfold Fit Dn at this ⊢
      rw [hy j j1]; exact this
    · rcases I.ld with ⟨h, -⟩ | ⟨h, k, p, k1, k2, hp, hR, -, -, hq⟩
      · refine .inl ⟨h, ?_⟩
        by_cases h0 : (x l).1 = 0
        · exact .inr (.inr ⟨h0, B.le, B.mid h0⟩)
        · exact .inl ⟨h0, (B.out h0).mono fun j hj => hj.elim, lev⟩
      · have h0 : (x l).1 ≠ 0 := fun h => by have := hR.1; rw [h, mul_zero] at this; exact lt_irrefl _ this
        exact .inr ⟨h, k, p, k1, k2, hp, hR, (B.out h0).mono fun j hj => hj.elim, lev, by rw [hy q h.1]; exact hq⟩
    · rw [hy a I.bd.al]
      refine K.aw.imp_right fun h => ?_
      have h0 : (x l).1 ≠ 0 := af_mid h
      obtain ⟨k, p, k1, k2, hp, hR, -, -, hq⟩ := h
      exact ⟨k, p, k1, k2, hp, hR, (B.out h0).mono fun j hj => hj.elim, lev, by rw [hy a I.bd.al]; exact hq⟩
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, g, hg, hG, t, t', t0, t1, t0', t1', b1, b2, b3⟩ := serve C h0 hS hSd hz
    obtain ⟨-, r1', r2, r3⟩ := C.ray hg t0 t1 b1
    obtain ⟨hr, -, -⟩ := I.level (i := l) D (fun j hj _ => hG j hj) (by linarith) r2 (by linarith)
    have hΞ : V = Ξ := le_antisymm (by linarith [hr.1]) hr.2
    subst hΞ
    obtain ⟨⟨Q, h, hs⟩, -⟩ := I.served C D hy hG hg t0 t1 t0' t1' b1 b2 b3
    obtain ⟨d1, d2⟩ := done hg t0 t1 b1
    exact .inr ⟨Q, l, h, hs, ⟨fun h => absurd h h0, fun j j1 j2 _ => d1 j j1 j2, .inl d2, by rw [hy a I.bd.al]; exact K.bu⟩⟩
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
  · exact .inl (I.pat_fin C D h0 hP)
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl (I.pat_fin C D h0 hP)
  obtain ⟨g, g', hg, hg', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := gd_two (hG g hg) (hG g' hg') (hG' g hg) (hG' g' hg') hne
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hV := (K.md h0).1
    rw [hV] at hG h3
    have hx : x l = onWay 0 V (signalFor col x 0 V f) 0 := by rw [onWay_zero]; exact Prod.ext h0 hV
    obtain ⟨⟨Q, h, hs⟩, -⟩ := I.served C D hy hG hf le_rfl zero_le_one b0 b1 hx h3 fun h => absurd h zero_ne_one
    obtain ⟨d1, d2⟩ := done hf le_rfl zero_le_one hx
    exact .inr ⟨Q, l, h, hs, ⟨fun _ => ⟨hV, ray_mid C hf h3⟩, fun j j1 j2 _ => d1 j j1 j2, .inl d2, by rw [hy a I.bd.al]; exact K.bu⟩⟩
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

omit D hv in
/-- **The final phase begins**: the state is `SevenOddRank.Fv`, with the followers of `B` off their rows.  The bounds `β` of all others are their rows. -/
theorem kt_fv {B : Finset (Fin n)} (c3 : 3 ≤ (palette col).card) (rl : rr col l = (palette col).card) (hF : Fin4 col x l a V) (hB : ∀ j ∈ B, j ≠ l ∧ rr col j < (palette col).card) (hr : ∀ j, j ≠ l → j ∉ B → V - rr col j - 1 / 2 ≤ β j)
    (hp : p ≠ l) (hrp : rr col p < (palette col).card) (hpβ : V - (palette col).card - 1 / 2 < β p) (hhr : (rr col p + 1 < (palette col).card ∧ V - (palette col).card + 1 / 2 < β p) ∨ (∀ i, ∃ g, g ≠ l ∧ g ≠ i ∧ rr col g = (palette col).card) ∨ rr col p + 1 = (palette col).card)
    (an : (∀ i, ∃ f, f ≠ l ∧ f ∉ B ∧ f ≠ i ∧ rr col f < (palette col).card) ∨ ((∀ i, ∃ f f', f ≠ f' ∧ (f ≠ i ∧ SevenOddRank.Px col x l B f) ∧ f' ≠ i ∧ SevenOddRank.Px col x l B f') ∧
      ∃ p', (p' ≠ l ∧ p' ≠ p ∧ rr col p' < (palette col).card) ∧ V - (palette col).card - 1 / 2 < β p')) : SevenOddRank.Fv col x y l V B p := by
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast c3
  have h0 := hF.1
  obtain ⟨h1, h3⟩ := I.hh (by rw [h0, abs_zero]; norm_num)
  obtain ⟨m1, m2⟩ := I.fin_lead C h0
  obtain ⟨d1, d2⟩ := K.md h0
  have ql := SevenOddMates.q_mid I h0
  have fo := fun j hj => I.fo j hj
  obtain ⟨xa, ya⟩ := K.aw.resolve_right fun h => af_mid h h0
  have yx : ∀ j, j ≠ l → j ≠ a → (y j).2 ≤ (x j).2 := fun j j1 j2 => (I.mv j j1 j2).elim id fun h => by linarith [h.1, hF.2.1 j j1]
  have above : ∀ j, j ≠ l → β j ≤ (x j).2 ∧ β j ≤ (y j).2 := fun j j1 => by
    by_cases hj : j = a
    · rw [hj]; exact ⟨xa, ya⟩
    · have := K.up j j1 hj (by rw [ql]; exact j1)
      exact ⟨this.trans (yx j j1 hj), this⟩
  have rest : ∀ j, j ≠ l → j ∉ B → y j = x j ∧ (x j).2 = V - rr col j - 1 / 2 := fun j j1 j2 => by
    obtain ⟨g0, g1⟩ := above j j1
    have g2 := hr j j1 j2
    have g3 := I.fin_y hF j1
    have g4 := hF.2.1 j j1
    exact ⟨Prod.ext (C.yx j1) (by linarith), by linarith⟩
  have cm : Cm col x y l V := by
    refine ⟨c3, rl, fun j hj => ⟨by linarith [(fo j hj).1.1], hF.2.1 j hj⟩, fun j hj => ⟨by linarith [(fo j hj).2.1], I.fin_y hF hj⟩, ⟨by linarith, I.xl.1⟩, ⟨by linarith, I.xl.2⟩,
      fun _ => m2.imp_right fun h => .inl ⟨h, by linarith⟩, .inl (.inr ⟨h0, .inr m1⟩)⟩
  have hPx : ∀ {j}, SevenOddRank.Px col x l B j → j ∉ B := fun {j} hj h => by
    rcases hj.2 with h' | h'
    · exact h'.1 h
    · exact absurd (hB j h).2 (by omega)
  refine ⟨cm, hB, an.imp_right fun ⟨h, p', p1, p2⟩ => ⟨h, fun j hj => rest j hj.1 (hPx hj), p', p1, p2.trans_le (above p' p1.1).1, p2.trans_le (above p' p1.1).2⟩,
    ⟨⟨hp, hrp⟩, hpβ.trans_le (above p hp).1, hpβ.trans_le (above p hp).2⟩, hhr.imp (fun ⟨h, h'⟩ => ⟨h, h'.trans_le (above p hp).1, h'.trans_le (above p hp).2⟩)
      (.imp_right fun h => ⟨h, fun j j1 _ j3 => if h' : j = a then h' ▸ K.bu (h' ▸ j3) else (yx j j1 h').trans j3⟩), fun j j1 j2 _ => rest j j1 j2, fun _ => .inr (.inr (.inl h3)), fun _ => .inl m1, fun _ j j1 j2 => ?_, fun _ => ?_⟩
  · have j3 : ((rr col j : ℕ) : ℝ) = (palette col).card := by exact_mod_cast j2
    linarith [I.fin_y hF j1, (fo j j1).1.1]
  · rcases I.ld with ⟨-, ⟨h, -⟩ | ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, -⟩ | ⟨-, -, h⟩⟩ | ⟨h, -⟩
    · exact absurd h0 h
    · exact .inl ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2⟩
    · exact .inr (.inl ⟨d1, h.elim d2 fun h => h.trans d1⟩)
    · exact absurd ql h.1

end states

/-! ## Along the run -/

section run

open SevenOddHeld (Going)
open SevenOddEnter (NearRow near_of_close rests_of_units)
open SevenOddSink (SkAt no_end)
open SevenOddRank (fv_or FvAt McAt time)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c v η V ρ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l a i q p : Fin w.1.n} {s t₀ t T k : ℕ} {P L : Finset (Fin w.1.n)}

/-- **The account with the ledger along the run**, for every odd `n ≥ 9` and three or four colours: at each time after `Dropped`, or the run has been over or in the final phase before. -/
theorem book_run34 (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (Sides w.1.col (plc r α c t) (tgt r α c t) l ρ ∧ Book w.1.col (plc r α c t) (tgt r α c t) e l ρ)) := by
  obtain ⟨e, H⟩ := SevenOddLarge.account_sides hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three (c3.elim (fun h => h.ge) fun h => (by norm_num : 3 ≤ 4).trans h.ge)
  have hn : 5 ≤ n := le_trans (by norm_num) h9
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  refine ⟨e, fun t ht => ⟨(H t ht).1, ?_⟩⟩
  suffices h : (∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)) ∨ Book col (plc r α c t) (tgt r α c t) e l ρ by
    rcases h with h | h
    · exact .inl h
    · exact (H t ht).2.imp_right fun h' => ⟨h'.1, h⟩
  induction t, ht using Nat.le_induction with
  | base =>
    right
    have C := (H t₀ le_rfl).1
    obtain ⟨D, hx⟩ := hD
    obtain ⟨hx1, hx2⟩ := hx l C.hl
    have d1 : (plc r α c t₀ l).2 = ρ := (D.lead l C.hl).1
    have df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (tgt r α c t₀ j).2 ∧ (tgt r α c t₀ j).2 ≤ (plc r α c t₀ j).2 ∧ (plc r α c t₀ j).2 ≤ ρ := fun j hj => D.foll j (C.inn hj)
    refine ⟨ρ, ∅, l, 0, fun _ => 0, .start C hx1 hx2 d1 df fun _ h => h, fun _ => .inr fun j j1 _ => (df j j1).1, fun c hc => absurd hc (Finset.notMem_empty _),
      ⟨fun _ => le_rfl, by simp, fun j hj => absurd hj (Finset.notMem_empty _), fun j j1 _ h => ?_, fun j j1 _ _ => by linarith [(df j j1).1, (Nat.cast_nonneg _ : (0 : ℝ) ≤ (palette col).card)]⟩⟩
    have h1 := rr_one col j
    rw [row_eq] at h; linarith [(df j j1).1]
  | succ t ht ih =>
    rcases ih with ⟨u, u1, u2, h⟩ | ⟨V, P, q, k, F, I, D, N, E⟩
    · exact .inl ⟨u, u1, by omega, h⟩
    have C := (H t ht).1
    have C' := (H (t + 1) (by omega)).1
    by_cases hW : ∃ h, WaitAt n (Finset.univ.image (plc r α c t)) h
    · exact .inl ⟨t, ht, by omega, .inl (.inr (.inl (I.settled C c3 hW)))⟩
    rcases event hδ hr hn h2 (sy t (hs.trans ht)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
    · right
      rw [h1] at C' ⊢
      exact ⟨V, P, q, k, F, I.move C h3 C', D.move I C h3, N.move C C' I.nl, E⟩
    · rw [h3] at C' ⊢
      by_cases hi : i = l
      · subst hi; exact (book_lead I D N E C c3 h9 hW h1 h4 hT).imp_left fun h => ⟨t, ht, by omega, .inr h⟩
      · exact (book_foll I D N E C C' c3 h9 hW hi h1 h4 hT).imp_left fun h => ⟨t, ht, by omega, .inr h⟩

/-- `book_run34` for exactly three colours, in the form that the files on three colours use. -/
theorem book_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (Sides w.1.col (plc r α c t) (tgt r α c t) l ρ ∧ Book w.1.col (plc r α c t) (tgt r α c t) e l ρ)) :=
  book_run34 hδ hr ho h9 (.inl c3) hEn hl hs hD

/-- **From the used-up state to the end or to a call under `V - κ + 1/2`**: a leader of the last rank, every odd `n`; `β` are bounds for the targets of the followers, and when the final phase can begin the state is `SevenOddRank.Fv` (`fin`).
Task 7609: with `Fv` for `Fw`, and so with the outcome `SevenOddRank.McAt`. -/
theorem used_up {B : Finset (Fin w.1.n)} (c3 : 3 ≤ (palette w.1.col).card) {β : Fin w.1.n → ℝ} (hno : ¬ Soon r α c (v * α) s T) (G : Going r α c v e l (fun j => j ≠ l) s T) (D : FewPaid w.1.n (palette w.1.col).card e l η P) (hv : v - η = V) (hP : ∑ j ∈ P, wt w.1.n (palette w.1.col).card e j = η)
    (rl : rr w.1.col l = (palette w.1.col).card) (hβ : ∀ j, j ≠ l → β j ≤ V - rr w.1.col j - 1 / 2)
    (ba : β a ≤ V - (palette w.1.col).card - 1 / 2 ∨ (V - (palette w.1.col).card - 1 / 2 < β a ∧ β a ≤ V - (palette w.1.col).card + 3 / 4))
    (I : SkAt r α c e l v η V a P q s) (K : Kt w.1.col (plc r α c s) (tgt r α c s) l V a β q)
    (fin : ∀ t P' q, s ≤ t → SkAt r α c e l v η V a P' q t → Kt w.1.col (plc r α c t) (tgt r α c t) l V a β q → Fin4 w.1.col (plc r α c t) l a V → FvAt r α c V l B p t)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : ∃ t, s ≤ t ∧ t < T ∧ McAt r α c V l B p t := by
  have hα := (G.stay s le_rfl).1
  have hρ : 0 < δ / α := div_pos G.pos hα
  obtain ⟨u, e1, e2⟩ := epochs_add _ hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have he0 := I.e0
  have he1 := I.e1
  have H : ∀ {t V P q}, s ≤ t → t ≤ T → SkAt r α c e l v η V a P q t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun h1 h3 J => SevenOddSeveral.goes_of (G.fix h1) hα ⟨by linarith, by linarith⟩ hno h1 h3 J.bd
  by_cases hF : ∃ t, s ≤ t ∧ t ≤ u ∧ ∃ V' P' q, SkAt r α c e l v η V' a P' q t ∧ P ⊆ P' ∧ Fin4 w.1.col (plc r α c t) l a V'
  swap
  · have G' : Going r α c v e l (fun j => j ≠ l) s u := ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact (no_end G' D I (fun h1 h3 J => H h1 (by omega) J) (fun {t V P q} h1 h3 hs J h => hF ⟨t, h1, h3, V, P, q, J, hs, h⟩) e1).elim
  obtain ⟨t1, t2, V', P', q', J', hs', hFt⟩ := Nat.find_spec hF
  have hmin := fun {p : ℕ} (h : p < Nat.find hF) => Nat.find_min hF h
  generalize Nat.find hF = t at t1 t2 J' hFt hmin
  obtain rfl : V' = V := (tight J' (G.fix t1) hs' hP).trans hv
  have km : ∀ u, s ≤ u → u ≤ t → ∃ P' q, SkAt r α c e l v η V' a P' q u ∧ P ⊆ P' ∧ Kt w.1.col (plc r α c u) (tgt r α c u) l V' a β q := fun u u1 => by
    induction u, u1 using Nat.le_induction with
    | base => exact fun _ => ⟨P, q, I, Finset.Subset.rfl, K⟩
    | succ u u1 ih =>
      intro u2
      obtain ⟨P₁, q₁, J, hs, K₁⟩ := ih (by omega)
      have hF : ¬ Fin4 w.1.col (plc r α c u) l a V' := fun h => hmin (p := u) (by omega) ⟨u1, by omega, V', P₁, q₁, J, hs, h⟩
      have hW := (H u1 (by omega) J).2
      have D' := D.mono hs
      have C := G.fix u1
      have C' := G.fix (t := u + 1) (by omega)
      rcases event G.pos G.adm G.n5 G.two (G.stay u u1) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
      · unfold SkAt
        rw [h1] at C' ⊢
        exact ⟨P₁, q₁, J.move C C' h3, hs, kt_move J K₁ C C' h3⟩
      unfold SkAt
      rw [h3]
      by_cases hi : i = l
      · subst hi
        obtain ⟨P₂, q₂, J₂, hs₂, K₂⟩ := (kt_lead J K₁ C D' hv hβ hW h1 h4 hT).resolve_left hF
        exact ⟨P₂, q₂, J₂, hs.trans hs₂, K₂⟩
      · obtain ⟨q₂, J₂, K₂⟩ := (kt_foll J K₁ C D' hv c3 rl hβ ba hW hi h1 h4 hρ hT).resolve_left hF
        exact ⟨P₁, q₂, J₂, hs, K₂⟩
  obtain ⟨P₁, q₁, J, hs, K₁⟩ := km t t1 le_rfl
  have C := G.fix t1
  have hlv := J.lv
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have G' : Going r α c V' e l (fun j => j ≠ l) t T := by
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
  rcases fv_or G' ⟨hlv.2, by linarith⟩ (fin t P₁ q₁ t1 J K₁ hFt) (epochs_earlier t2 e2) with ⟨p', p1, p2, h⟩ | ⟨p', p1, p2, h⟩
  · exact (hno ⟨p', by omega, p2, h⟩).elim
  · exact ⟨p', by omega, p2, h⟩

/-- **`two_ends_or` from the rows of the state**, for three colours or more: no account and no prices but `SevenOddFinal.Cheap`. -/
theorem site_two_or (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (c3 : 3 ≤ (palette w.1.col).card) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (v1 : ρ - 1 / 10 ≤ V) (v2 : V ≤ ρ) (S : Site w.1.col (plc r α c t) (tgt r α c t) l i V) (Q : Cheap w.1.col (plc r α c t) (tgt r α c t) e l i V)
    {p : Fin w.1.n} (hp : p ≠ l) (hrp : rr w.1.col p < (palette w.1.col).card) (hpy : V - (palette w.1.col).card - 1 / 2 < (tgt r α c t p).2) (hhr : (rr w.1.col p + 1 < (palette w.1.col).card ∧ V - (palette w.1.col).card + 1 / 2 < (tgt r α c t p).2) ∨ (∀ i, ∃ g, g ≠ l ∧ g ≠ i ∧ rr w.1.col g = (palette w.1.col).card) ∨ rr w.1.col p + 1 = (palette w.1.col).card)
    (an : (∀ u, ∃ f, f ≠ l ∧ f ≠ u ∧ rr w.1.col f < (palette w.1.col).card ∧ rowOf w.1.col V f ≤ (tgt r α c t f).2) ∨
      ((∀ u, ∃ f f', f ≠ f' ∧ (f ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f) ∧ f' ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f') ∧
        ∀ u, ∃ p', p' ≠ l ∧ p' ≠ u ∧ rr w.1.col p' < (palette w.1.col).card ∧ V - (palette w.1.col).card - 1 / 2 < (tgt r α c t p').2)) (hO : TwoOff r α c V l t) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T ∨
      ∃ u, t ≤ u ∧ u < T ∧ McAt r α c V l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) p u := by
  obtain ⟨rl, a₀, b₀, a1, b1, hab, ⟨-, a3⟩, b2, b3⟩ := hO
  have hA : ∃ a, a ≠ l ∧ a ≠ i ∧ (tgt r α c t a).2 < rowOf w.1.col V a := by
    by_cases h : a₀ = i
    · refine ⟨b₀, b1, fun h' => hab (h.trans h'.symm), not_le.1 fun h' => b2 (S.dn_of C b1 (S.lo b₀ b1 fun h' => hab (h.trans h'.symm)) h')⟩
    · exact ⟨a₀, a1, h, a3⟩
  obtain ⟨a, a1, a2, a3, P', mem, p1, p2⟩ := Q hA
  have J := S.sk C c3 a1 (S.lo a a1 a2) a3 (fun j hj => ((mem j).1 hj).1) (fun j j1 j2 j3 => by_contra fun h => j3 ((mem j).2 ⟨j1, j2, h⟩)) p1
  have F := SevenOddFinal.few_of C p2
  have e0 := J.e0
  refine ⟨V + ∑ j ∈ P', wt w.1.n (palette w.1.col).card e j, ⟨by linarith, by linarith⟩, fun T hE => ?_⟩
  refine or_iff_not_imp_left.2 fun hno => ?_
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := C.h2
  have hn : 5 ≤ w.1.n := C.hn
  obtain ⟨e₀, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hEn.framed
  have hFr := p2_frame δ hδ _ r hr hn h2 α c s hEn.framed t hs
  have hl' : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t hs) hl
  obtain ⟨e', G⟩ := SevenOddSeveral.going_of hδ hr ho hn h2 hFr hl' hno
  have C' := G.fix le_rfl
  obtain rfl : e = e' := Equiv.ext fun j => Fin.ext (by
    by_cases hj : j = l
    · rw [hj]; exact_mod_cast (lead_col C).trans (lead_col C').symm
    · have h := (col_at C.hc (C.inn hj)).symm.trans (col_at C'.hc (C'.inn hj))
      exact_mod_cast (by linarith : ((e j : ℕ) : ℝ) = ((e' j : ℕ) : ℝ)))
  have low : ∀ j, j ∈ Finset.univ.filter (fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) ↔ j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j := fun j => by simp
  set B := Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j with hB
  have kk : (3 : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast c3
  have fo := S.fo
  have r3 : ∀ j, ((rr w.1.col j : ℕ) : ℝ) ≤ (palette w.1.col).card := fun j => by exact_mod_cast rk_le _ _
  have ya := (fo a a1).1
  -- the bounds: the least of the target and the row; for `a`, that it is above the lowest row
  obtain ⟨β, hβ⟩ : ∃ β : Fin w.1.n → ℝ, β = fun j => if j = a then (if V - (palette w.1.col).card - 1 / 2 < (tgt r α c t a).2 then min (tgt r α c t a).2 (V - (palette w.1.col).card + 3 / 4) else V - (palette w.1.col).card - 1 / 2) else min (tgt r α c t j).2 (V - rr w.1.col j - 1 / 2) := ⟨_, rfl⟩
  have βa : β a = if V - (palette w.1.col).card - 1 / 2 < (tgt r α c t a).2 then min (tgt r α c t a).2 (V - (palette w.1.col).card + 3 / 4) else V - (palette w.1.col).card - 1 / 2 := by rw [hβ]; exact ite_eq_left rfl
  have βj : ∀ {j}, j ≠ a → β j = min (tgt r α c t j).2 (V - rr w.1.col j - 1 / 2) := fun {j} h => by rw [hβ]; exact ite_eq_right h
  have ya' : V - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t a).2 := by linarith
  have βy : β a ≤ (tgt r α c t a).2 := by
    rw [βa]; split_ifs
    · exact min_le_left _ _
    · exact ya'
  have big : ∀ {j b}, b = V - (palette w.1.col).card + 1 / 2 ∨ b = V - (palette w.1.col).card - 1 / 2 → (b = V - (palette w.1.col).card + 1 / 2 → rr w.1.col j + 1 < (palette w.1.col).card) → rr w.1.col j < (palette w.1.col).card → b < (tgt r α c t j).2 → b < β j := fun {j b} hb h1 h2 h3 => by
    have h2 : ((rr w.1.col j : ℕ) : ℝ) + 1 ≤ (palette w.1.col).card := by exact_mod_cast h2
    by_cases hj : j = a
    · rw [hj] at h3 ⊢
      rw [βa, ite_eq_left (by rcases hb with h | h <;> linarith)]
      exact lt_min h3 (by rcases hb with h | h <;> linarith)
    · rw [βj hj]
      refine lt_min h3 ?_
      rcases hb with h | h
      · have : ((rr w.1.col j : ℕ) : ℝ) + 1 + 1 ≤ (palette w.1.col).card := by exact_mod_cast h1 h
        linarith
      · linarith
  refine used_up (p := p) (by omega) (β := β) hno G F (by ring) rfl rl (fun j j1 => ?_) ?_ J ⟨fun _ => ⟨S.xl, S.ym⟩, fun j _ j2 _ => ?_, .inl ⟨βy.trans (fo a a1).2.1, βy⟩, fun h => (fo a a1).2.1.trans h⟩ (fun t' P₁ q₁ ht' J' K' hF' => ?_)
    (epochs_fewer hE (Nat.le_add_left _ _))
  · by_cases hj : j = a
    · rw [hj]; rw [row_eq] at a3; exact βy.trans a3.le
    · rw [βj hj]; exact min_le_right _ _
  · rw [βa]; split_ifs with h
    · exact .inr ⟨lt_min (by linarith) (by linarith), by linarith [min_le_right (tgt r α c t a).2 (V - (palette w.1.col).card + 3 / 4)]⟩
    · exact .inl (by linarith)
  · rw [βj j2]; exact min_le_left _ _
  have Ct := G.fix ht'
  have sx : ∀ {j}, j ≠ l → (plc r α c t' j).1 = (plc r α c t j).1 := fun hj => (col_at Ct.hc (Ct.inn hj)).trans (col_at C.hc (C.inn hj)).symm
  have hP : ∀ {g}, SevenOddRank.Px w.1.col (plc r α c t) l B g → SevenOddRank.Px w.1.col (plc r α c t') l B g := fun {g} h =>
    ⟨h.1, h.2.imp_right fun ⟨g3, g', g1, g2, g4⟩ => ⟨g3, g', g1, g2, by rw [sx h.1, sx g1]; exact g4⟩⟩
  refine kt_fv J' K' Ct (by omega) rl hF' (fun j hj => ⟨((low j).1 hj).1, S.low_rank ((low j).1 hj).1 ((low j).1 hj).2⟩) (fun j j1 j2 => ?_) hp hrp (big (.inr rfl) (fun h => by linarith) hrp hpy)
    (hhr.imp_left fun ⟨h1, h2⟩ => ⟨h1, big (.inl rfl) (fun _ => h1) hrp h2⟩) ?_
  · have h : rowOf w.1.col V j ≤ (tgt r α c t j).2 := not_lt.1 fun h => j2 ((low j).2 ⟨j1, h⟩)
    rw [row_eq] at h
    have ja : j ≠ a := by rintro rfl; exact j2 ((low _).2 ⟨a1, a3⟩)
    rw [βj ja]; exact le_min h le_rfl
  · refine an.imp (fun an u => ?_) fun ⟨h1, h2⟩ => ⟨fun u => ?_, ?_⟩
    · obtain ⟨f, f1, f2, f3, f4⟩ := an u
      exact ⟨f, f1, fun h => absurd ((low f).1 h).2 (not_lt.2 f4), f2, f3⟩
    · obtain ⟨f, f', f1, ⟨f2, f3⟩, f4, f5⟩ := h1 u
      exact ⟨f, f', f1, ⟨f2, hP f3⟩, f4, hP f5⟩
    · obtain ⟨p', p1, p2, p3, p4⟩ := h2 p
      exact ⟨p', ⟨p1, p2, p3⟩, big (.inr rfl) (fun h => by linarith) p3 p4⟩

/-- **The end from `TwoOff` or a call under `V - κ + 1/2`** (task 7609), every odd `n ≥ 9`, under facts on the state `Last` as in `two_ends_low`, for a fixed follower `p` before the last rank with a target above `V - κ - 1/2`; in the third case it has the rank `κ - 1`.
`McAt` is the state at a time `u` with such a call; the followers that can be off their rows are those with low targets at `t`. -/
theorem two_ends_or (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (S : Last w.1.col (plc r α c t) (tgt r α c t) e l i ρ V P k)
    {p : Fin w.1.n} (hp : p ≠ l) (hrp : rr w.1.col p < (palette w.1.col).card) (hpy : V - (palette w.1.col).card - 1 / 2 < (tgt r α c t p).2) (hhr : (rr w.1.col p + 1 < (palette w.1.col).card ∧ V - (palette w.1.col).card + 1 / 2 < (tgt r α c t p).2) ∨ (∀ i, ∃ g, g ≠ l ∧ g ≠ i ∧ rr w.1.col g = (palette w.1.col).card) ∨ rr w.1.col p + 1 = (palette w.1.col).card)
    (an : (∀ u, ∃ f, f ≠ l ∧ f ≠ u ∧ rr w.1.col f < (palette w.1.col).card ∧ rowOf w.1.col V f ≤ (tgt r α c t f).2) ∨
      ((∀ u, ∃ f f', f ≠ f' ∧ (f ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f) ∧ f' ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f') ∧
        ∀ u, ∃ p', p' ≠ l ∧ p' ≠ u ∧ rr w.1.col p' < (palette w.1.col).card ∧ V - (palette w.1.col).card - 1 / 2 < (tgt r α c t p').2)) (hO : TwoOff r α c V l t) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T ∨
      ∃ u, t ≤ u ∧ u < T ∧ McAt r α c V l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) p u :=
  site_two_or hδ hr ho (by omega) hEn hl hs C S.ac.lv (S.ac.top C) S.site (S.choose C c3 h9) hp hrp hpy hhr an hO

/-- **`two_ends_low34` from the rows of the state**, for three colours or more (and odd `n`): the end from `TwoOff` without an account. -/
theorem site_two_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (c3 : 3 ≤ (palette w.1.col).card) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (v1 : ρ - 1 / 10 ≤ V) (v2 : V ≤ ρ) (S : Site w.1.col (plc r α c t) (tgt r α c t) l i V) (Q : Cheap w.1.col (plc r α c t) (tgt r α c t) e l i V)
    (hp : (∃ p, p ≠ l ∧ rr w.1.col p + 1 < (palette w.1.col).card ∧ V - (palette w.1.col).card + 1 / 2 < (tgt r α c t p).2) ∨ ∀ i, ∃ g, g ≠ l ∧ g ≠ i ∧ rr w.1.col g = (palette w.1.col).card)
    (an : (∀ u, ∃ f, f ≠ l ∧ f ≠ u ∧ rr w.1.col f < (palette w.1.col).card ∧ rowOf w.1.col V f ≤ (tgt r α c t f).2) ∨
      ((∀ u, ∃ f f', f ≠ f' ∧ (f ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f) ∧ f' ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f') ∧
        ∀ u, ∃ p', p' ≠ l ∧ p' ≠ u ∧ rr w.1.col p' < (palette w.1.col).card ∧ V - (palette w.1.col).card - 1 / 2 < (tgt r α c t p').2)) (hO : TwoOff r α c V l t) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  obtain ⟨p, hp, hrp, hpy, hhr⟩ : ∃ p, p ≠ l ∧ rr w.1.col p < (palette w.1.col).card ∧ V - (palette w.1.col).card - 1 / 2 < (tgt r α c t p).2 ∧ ((rr w.1.col p + 1 < (palette w.1.col).card ∧ V - (palette w.1.col).card + 1 / 2 < (tgt r α c t p).2) ∨ ∀ i, ∃ g, g ≠ l ∧ g ≠ i ∧ rr w.1.col g = (palette w.1.col).card) := by
    rcases hp with ⟨p, p1, p2, p3⟩ | h
    · exact ⟨p, p1, by omega, by linarith, .inl ⟨p2, p3⟩⟩
    rcases an with an | ⟨-, an⟩
    · obtain ⟨f, f1, -, f3, f4⟩ := an l
      have f5 : ((rr w.1.col f : ℕ) : ℝ) + 1 ≤ (palette w.1.col).card := by exact_mod_cast f3
      rw [row_eq] at f4
      exact ⟨f, f1, f3, by linarith, .inr h⟩
    · obtain ⟨f, f1, -, f3, f4⟩ := an l
      exact ⟨f, f1, f3, f4, .inr h⟩
  obtain ⟨v, hv, H⟩ := site_two_or hδ hr ho c3 hEn hl hs C v1 v2 S Q hp hrp hpy (hhr.imp_right .inl) an hO
  refine ⟨v, hv, fun T hE => (H T hE).resolve_right fun ⟨_, _, _, J, _, i, _, M⟩ => ?_⟩
  -- a call under `V - κ + 1/2` needs a follower `p` of the second rank and only one of the last rank
  rcases hhr with ⟨h, -⟩ | h
  · exact absurd M.p2.1 h.ne
  · obtain ⟨g, g1, g2, g3⟩ := h i
    have g3 : ((rr w.1.col g : ℕ) : ℝ) = (palette w.1.col).card := by exact_mod_cast g3
    linarith [M.al g g1 g2, (J.cm.fx g g1).2]

/-- **The end from `TwoOff`, every odd `n ≥ 9`, under facts on the state** `Last`: some follower with a rank below `κ - 1` has its target above `V - κ + 1/2`, **or besides any robot there is a follower of the last rank** (`hp`, task 7606); and (`an`) either besides any robot two followers before the last rank do not have their targets below their
rows, or besides any robot two others never leave their rows (`SevenOddRank.Px`) and a follower before the last rank has its target above `V - κ - 1/2`. -/
theorem two_ends_low34 (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (S : Last w.1.col (plc r α c t) (tgt r α c t) e l i ρ V P k)
    (hp : (∃ p, p ≠ l ∧ rr w.1.col p + 1 < (palette w.1.col).card ∧ V - (palette w.1.col).card + 1 / 2 < (tgt r α c t p).2) ∨ ∀ i, ∃ g, g ≠ l ∧ g ≠ i ∧ rr w.1.col g = (palette w.1.col).card)
    (an : (∀ u, ∃ f, f ≠ l ∧ f ≠ u ∧ rr w.1.col f < (palette w.1.col).card ∧ rowOf w.1.col V f ≤ (tgt r α c t f).2) ∨
      ((∀ u, ∃ f f', f ≠ f' ∧ (f ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f) ∧ f' ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f') ∧
        ∀ u, ∃ p', p' ≠ l ∧ p' ≠ u ∧ rr w.1.col p' < (palette w.1.col).card ∧ V - (palette w.1.col).card - 1 / 2 < (tgt r α c t p').2)) (hO : TwoOff r α c V l t) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T :=
  site_two_low hδ hr ho (by omega) hEn hl hs C S.ac.lv (S.ac.top C) S.site (S.choose C c3 h9) hp an hO

/-- `two_ends_low34` for exactly three colours, in the form that the files on three colours use. -/
theorem two_ends_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (S : Last w.1.col (plc r α c t) (tgt r α c t) e l i ρ V P k)
    (hp : (∃ p, p ≠ l ∧ rr w.1.col p = 1 ∧ V - 5 / 2 < (tgt r α c t p).2) ∨ ∀ i, ∃ g, g ≠ l ∧ g ≠ i ∧ rr w.1.col g = 3)
    (an : (∀ u, ∃ f, f ≠ l ∧ f ≠ u ∧ rr w.1.col f < 3 ∧ rowOf w.1.col V f ≤ (tgt r α c t f).2) ∨
      ((∀ u, ∃ f f', f ≠ f' ∧ (f ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f) ∧ f' ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f') ∧
        ∀ u, ∃ p', p' ≠ l ∧ p' ≠ u ∧ rr w.1.col p' < 3 ∧ V - 7 / 2 < (tgt r α c t p').2)) (hO : TwoOff r α c V l t) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  have e1 : V - ((3 : ℕ) : ℝ) - 1 / 2 = V - 7 / 2 := by push_cast; ring
  refine two_ends_low34 hδ hr ho h9 (.inl c3) hEn hl hs C S (hp.imp (fun ⟨p, p1, p2, p3⟩ => ⟨p, p1, by omega, by rw [c3]; push_cast; linarith⟩) fun h => by rw [c3]; exact h) ?_ hO
  rw [c3, e1]; exact an

/-- **The end from `TwoOff`, every odd `n ≥ 9`, under facts on the state** `Last`: some follower with a rank below `κ - 1` has its target above `V - κ + 1/2` (`hp`); and (`an`) either besides any robot two followers before the last rank do not have their targets below their
rows, or besides any robot two others never leave their rows (`SevenOddRank.Px`) and a follower before the last rank has its target above `V - κ - 1/2`. -/
theorem two_ends_of34 (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (S : Last w.1.col (plc r α c t) (tgt r α c t) e l i ρ V P k)
    (hp : ∃ p, p ≠ l ∧ rr w.1.col p + 1 < (palette w.1.col).card ∧ V - (palette w.1.col).card + 1 / 2 < (tgt r α c t p).2)
    (an : (∀ u, ∃ f, f ≠ l ∧ f ≠ u ∧ rr w.1.col f < (palette w.1.col).card ∧ rowOf w.1.col V f ≤ (tgt r α c t f).2) ∨
      ((∀ u, ∃ f f', f ≠ f' ∧ (f ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f) ∧ f' ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f') ∧
        ∀ u, ∃ p', p' ≠ l ∧ p' ≠ u ∧ rr w.1.col p' < (palette w.1.col).card ∧ V - (palette w.1.col).card - 1 / 2 < (tgt r α c t p').2)) (hO : TwoOff r α c V l t) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T :=
  two_ends_low34 hδ hr ho h9 c3 hEn hl hs C S (.inl hp) an hO

/-- `two_ends_of34` for exactly three colours, in the form that the files on three colours use. -/
theorem two_ends_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (S : Last w.1.col (plc r α c t) (tgt r α c t) e l i ρ V P k)
    (hp : ∃ p, p ≠ l ∧ rr w.1.col p = 1 ∧ V - 5 / 2 < (tgt r α c t p).2)
    (an : (∀ u, ∃ f, f ≠ l ∧ f ≠ u ∧ rr w.1.col f < 3 ∧ rowOf w.1.col V f ≤ (tgt r α c t f).2) ∨
      ((∀ u, ∃ f f', f ≠ f' ∧ (f ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f) ∧ f' ≠ u ∧ SevenOddRank.Px w.1.col (plc r α c t) l (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col V j) f') ∧
        ∀ u, ∃ p', p' ≠ l ∧ p' ≠ u ∧ rr w.1.col p' < 3 ∧ V - 7 / 2 < (tgt r α c t p').2)) (hO : TwoOff r α c V l t) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T :=
  two_ends_low hδ hr ho h9 c3 hEn hl hs C S (.inl hp) an hO

/-- **The end from `TwoOff`, every odd `n ≥ 9`, under two facts on the state** `Last`: besides any robot two followers before the last rank do not have their targets below their rows (`an`), and besides any low follower one with a rank below `κ - 1` has
its target above `V - κ + 1/2` (`hi`). -/
theorem two_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (S : Last w.1.col (plc r α c t) (tgt r α c t) e l i ρ V P k)
    (an : ∀ u, ∃ f, f ≠ l ∧ f ≠ u ∧ rr w.1.col f < (palette w.1.col).card ∧ rowOf w.1.col V f ≤ (tgt r α c t f).2)
    (hi : ∀ a, a ≠ l → (tgt r α c t a).2 < rowOf w.1.col V a → ∃ p, p ≠ l ∧ p ≠ a ∧ rr w.1.col p + 1 < (palette w.1.col).card ∧ V - (palette w.1.col).card + 1 / 2 < (tgt r α c t p).2) (hO : TwoOff r α c V l t) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  obtain ⟨a, a1, -, ⟨-, a3⟩, -⟩ : ∃ a, a ≠ l ∧ True ∧ ((plc r α c t a).2 ≤ rowOf w.1.col V a ∧ (tgt r α c t a).2 < rowOf w.1.col V a) ∧ True := by
    obtain ⟨-, a, -, a1, -, -, h, -⟩ := id hO
    exact ⟨a, a1, trivial, h, trivial⟩
  obtain ⟨p, p1, -, p2, p3⟩ := hi a a1 a3
  exact two_ends_of34 hδ hr ho h9 c3 hEn hl hs C S ⟨p, p1, p2, p3⟩ (.inl an) hO

/-- **Item (1): from the first `LastPhase` to the end, nine robots**, three colours, a leader of any rank: within `7 + SevenOddRank.time n (δ / α)` epochs the run is over or all robots rest.  `TwoOff` is not excluded, but the run ends from it. -/
theorem nine_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h9 : w.1.n = 9) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  have ho : Odd w.1.n := by rw [h9]; decide
  obtain ⟨e, H⟩ := book_run hδ hr ho h9.ge c3 hEn hl hs hD
  obtain ⟨C, h⟩ := H t ht
  obtain ⟨Sd, V, P, q, k, F, I, D, N, E⟩ := h.resolve_left fun ⟨u, u1, u2, h⟩ => h.elim (hF u u1 u2).1 (hF u u1 u2).2
  obtain ⟨h0, i, M, hP⟩ := hL
  obtain ⟨-, S⟩ := SevenOddFinal.last_rows I Sd D N C c3 h9.ge h0 hP
  obtain rfl := SevenOddFinal.none_called I h0
  rcases SevenOddFinal.last_ends_of hδ hr ho h9.ge c3 hEn hl hs ht C I.lv (I.top C) S with h | h
  · exact h
  · rw [c3] at E
    have rl := h.1.trans c3
    exact two_ends hδ hr ho h9.ge (.inl c3) hEn hl (hs.trans ht) C S (fun u => by rw [c3]; exact spare S C c3 h9 N E rl u) (fun a a1 a2 => by
      obtain ⟨p, p1, p2, p3, p4⟩ := high S C c3 h9 N E rl a1 a2
      exact ⟨p, p1, p2, by omega, by rw [c3]; push_cast; linarith⟩) h

/-- **Item (3) for nine robots: `SevenOddDrain.LooseDrain` for `n = 9` and three colours, a leader of any rank.**  The last two hypotheses of `LooseDrain` are not needed; the constant is `156 * 9 + 88 = 1492`. -/
theorem drain_nine : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 9 → (palette w.1.col).card = 3 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
      ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  refine ⟨156 * 9 + 88, fun δ hδ w h9 c3 r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  have ho : Odd w.1.n := by rw [h9]; decide
  have hn : 5 ≤ w.1.n := by omega
  rw [← h9, show (156 * w.1.n + 88) * epochs δ w.1 = 108 * w.1.n * epochs δ w.1 + (48 * w.1.n + 88) * epochs δ w.1 by ring] at hT
  obtain ⟨m, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  have hE := epochs_earlier h2 (epochs_fewer e1 (SevenOddCount.steps_le hδ hEn.framed.1 hn hEn.size))
  rcases SevenOddCount.drop_last hδ hr ho h9.ge c3 hEn hH.lead h1 hD hE with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h3, h4⟩
  · exact ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  obtain ⟨v, -, h⟩ := nine_ends hδ hr h9 c3 hEn hH.lead h1 hD u1 h3 h4
  obtain ⟨u', g1, g2, g3⟩ := h T (epochs_earlier u2 (epochs_fewer e2 (SevenOddFinal.time_le hδ hEn.framed.1 hn hEn.size)))
  exact ⟨_, u', (h1.trans u1).trans g1, g2, g3⟩

end run

end SevenOddTwoOff

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
