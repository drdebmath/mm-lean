module

public import MobilityMatters.Survey.Separation.Async.SevenOddLarge

/-!
# Seventh revision, nine robots or more, three or four colours: from the first final phase to the end

Hub task 7596, after tasks 7593 (`SevenOddCount.lean`) and 7597 (`SevenOddLarge.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the
signals p. 187, the last signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.  The accounts, the prices and the
numbers of epochs are ours and are not in the paper.

**Since task 7614 this file is for three or four colours** (`κ`; it was for three), but for `dear_nine`.  `third` puts the prices of both cases into one number `τ`.  `Nest` and its lemmas are now in `SevenOddCount.lean`, because the account carries it.  `dear_nest`, `last_rows`, `last_ends_of` and `held_ends` have their old three-colour
statements and follow from `dear_nest34`, `last_rows34`, `last_ends_of34` and `held_ends34`.  `TwoOff` says that the leader has the last rank, `rr col l = κ`.

**Since task 7629 the end from the first final phase needs only the rows of the state**, for three colours or more and `n ≥ 7` (`site_ends`).  `Site` says where the leader and the rows are, without account and prices; `Cheap` is what `Last.choose` gave.  `Site.cheap` proves `Cheap` when at most two followers besides `i` have targets below their
rows, since one price is at most `1/20` (`wt_small`).  `Last.site` gives `Site` from the account; the old lemmas `Last.*` and `last_ends_of34` keep their statements and follow.  For five colours or more `Site` comes from `SevenOddFiveLast.LastRows` in `SevenOddFiveEnds.lean`.

`SevenOddCount.held_last` leads every run after an `Entry` to its end or to its first `LastPhase`.  This file goes on from there, for every odd `n ≥ 9` (the task asked for `9 ≤ n ≤ 19`).

* **Item (1), in full** (`first_rows`): at the first `LastPhase` every pattern of all followers but one is that of the level `V` of the account, the leader is at `(0, V)`, and every follower of the pattern that is not on its row has been paid.
  For `n ≥ 11` the level of the pattern was known (`SevenOddLarge.first_last`); new are `n = 9` and the place of the leader.
* **Item (2), but for one state** (`last_ends`): from there the run is over, or all robots rest, within `7 + SevenOddRank.time n (δ / α)` epochs, or the state is `TwoOff`: **the leader has the last rank and at least two followers are off their rows**,
  one of them with a target below its row.  Whether a run after an `Entry` comes to `TwoOff` is not known, but what follows then is proved in `SevenOddTwoOff` (`site_two_low` and the `two_ends` lemmas) and, for five colours or more, in `SevenOddFiveEnds.rows_ends`.
* **Item (3), in part** (`drain_nine`): the statement of `SevenOddDrain.LooseDrain` for every fixed odd `n ≥ 9`, three or four colours and **a leader that does not have the last rank**, with the constant `240 n + 88`.  For a leader of any rank see `held_ends` (to `TwoOff`); the end from `TwoOff`, and so `LooseDrain` for a leader of the last rank, is proved for `n = 9` in `SevenOddTwoOff.lean` (`nine_ends`, `drain_nine`), for `n = 11` in `SevenOddEleven.lean` (`eleven_ends`, `drain_eleven`), and for `n = 13` and, under a condition on the colours, odd `n ≥ 15` in `SevenOddThirteen.lean` (`thirteen_ends`, `odd_ends`); for every odd `n ≥ 15` without that condition in `SevenOddFifteen.lean` (`odd_ends`, `drain_all`).  For four colours it is in `SevenOddFourColours.lean`.

## Why

*The paid followers are nested* (`Nest`).  When a follower is called, all nearer followers have been paid or are on their rows.  When this call is paid, no follower but the one of the next *Look* is on its row for the old level.  So of the followers nearer than
a paid one, at most one is not paid.

*Three unpaid followers besides `i`* (`dear_nest`).  For `n ≥ 11` the prices show it (`SevenOddLarge.dear_three`).  For `n = 9` they do not: the five cheapest followers cost `.0916` together (floating point), less than `1/10`.  With `Nest` the unpaid ones are not
all next to the middle, and the others cost more than `1/10` (`dear_nine`).  Three followers off their rows for one pattern are impossible, since such followers are in two columns; so the pattern is that of `V` (`last_rows`).

*The end with a low follower* (`Last.choose`, `Last.sk`).  Let `a` have a target below its row, and let `P'` be all other followers that neither rest on their rows nor are still at the level.  `SevenOddSink.sk_soon` ends the run, for every odd `n`, if the
prices of `P'` are together at most `1/8`, `P'` has at most `n - 5` members, and the leader does not have the last rank or `P'` is empty.  All of `P'` but `i` has been paid, and so has `a`.  If `a` is not in an outermost column, its own price makes
room for `i` (`wt_inner`).  If all low followers are in the two outermost columns, `P'` has at most two members.

*The end without a low follower*.  Then all followers but `i` rest on their rows.  The end lemmas of `SevenOddLeftLast` hold for `n ≥ 7` when nothing is paid (their hypothesis `n = 7` was weakened for this task); if `i` is still at the level, the state is
`SevenOddHeld.In`.

*What `TwoOff` needs.*  For `n = 7` it is done by `SevenOddMates.sk_mates_of`.  Its invariant `Km` and the lemmas `form`, `no_outer`, `left`, `inn_seven` use the numbers and prices of seven robots, and its target `SevenOddRank.Fp` asks for two followers
before the last rank on their rows besides any one.

## Status

`Fix`: as in `SevenOddHeld` (odd `n ≥ 5`, two colours, each used twice, the leader and the columns).  `Run`: `0 < δ`, an admitted run, odd `n ≥ 9`, three or four colours, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with `Dropped` for the row `ρ`.
`First`: `t ≥ t₀`, `LastPhase` at `t`, and the run neither over nor in `LastPhase` between `t₀` and `t`.

| statement | status | hypotheses |
|---|---|---|
| `wt_mid`, `tau_top`, `wt_inner` | PROVED | a column at the distance `d`; `n ≥ 9`; for `wt_inner` also `1 ≤ d`, `2 d + 3 ≤ n` |
| `third` | PROVED | `Fix`, three or four colours, `n ≥ 9` |
| `dear_nine`; `dear_nest34`, `dear_nest` (three colours) | PROVED | `Fix`, exactly three colours and `n = 9` / three or four colours and `n ≥ 9`, `Nest`, a set of followers whose prices are together at most `1/10` |
| `few_of` | PROVED | `Fix`, at most `n - 5` members |
| `none_called` | PROVED | `Acct`, the leader on the middle column |
| `Home.move`, `Home.brk` | PROVED | `Home`, `Acct`; `Fix` and a move / a break of the leader |
| `look_plus` | PROVED | `Acct`, `Home`, `Nest`, `Fix`, three or four colours, `n ≥ 9`, a *Look* without a complete break; the conclusion is `LastPhase` or the three facts again |
| `last_rows34`, `last_rows` (three colours) (item (1), one state) | PROVED | `Acct`, `Sides`, `Home`, `Nest`, `Fix`, three or four colours, `n ≥ 9`, the leader on the middle column, a pattern of all followers but `i` |
| `wt_small`: one price is at most `1/20` | PROVED | `n ≥ 7`, `κ ≥ 3` |
| `Site.low_rank`, `Site.ray0`, `Site.yle`, `Site.dn_of`, `Site.bnd`, `Site.rd`, `Site.ldr` (task 7629) | PROVED | `Site`, and `Fix` where it is an argument |
| `Site.sk`, `Site.home_in` (task 7629) | PROVED | as `Last.sk`, `Last.home_in`, with `Site` for `Last` and three colours or more |
| `Site.cheap` (task 7629) | PROVED | `Site`, `Fix`, three colours or more, `n ≥ 7`, a set of at most two robots that contains every follower but `i` with a target below its row |
| `Last.site` (task 7629) | PROVED | `Last` |
| `site_ends` (task 7629) | PROVED | an admitted run, odd `n ≥ 7`, three colours or more, an `Entry` before `t`, `Fix`, `Site` and `Cheap` at `t`, `ρ - 1/10 ≤ V ≤ ρ`; the conclusion is the end or `TwoOff` |
| `Last.why`, `Last.ray0`, `Last.yle`, `Last.dn_of`, `Last.bnd`, `Last.rd`, `Last.ldr` | PROVED | `Last`, and `Fix` but for `why` |
| `Last.sk` | PROVED | `Last`, `Fix`, three or four colours, a low follower `a`, a set `P'` of followers with prices at most `1/8`, all others on their rows or still at the level |
| `Last.home_in` | PROVED | `Last`, `Fix`, three or four colours, all followers but `i` on their rows, `i` still at the level |
| `Last.choose` | PROVED | `Last`, `Fix`, three or four colours, `n ≥ 9`, a low follower other than `i` |
| `account_plus` | PROVED | `Run`; the conclusion at each `t ≥ t₀` is `Sides`, `Acct`, `Home`, `Nest`, or the run was over or in `LastPhase` before `t` |
| `first_rows` (item (1)) | PROVED | `Run`, `First` |
| `last_ends_of34`, `last_ends_of` (three colours) (since task 7600: `last_ends` from the state `Last`, with the level of this state in `TwoOff`) | PROVED | an admitted run, odd `n ≥ 9`, three or four colours, an `Entry` before `t`, `Fix` and `Last` at `t`, `ρ - 1/10 ≤ V ≤ ρ` |
| `last_ends` (item (2), but for `TwoOff`) | PROVED | `Run`, `First` |
| `time_le` | PROVED | `0 < δ`, `0 < α`, `n ≥ 5`, the size of the start |
| `held_ends34`, `held_ends` (three colours, `156 n + 88`) | PROVED | `0 < δ`, an admitted run, odd `n ≥ 9`, three or four colours, an `Entry`, `Held`; `12 κ ^ 2 n + 48 n + 88` times `epochs`; the conclusion is the end or `TwoOff` |
| `drain_nine` (item (3), in part) | PROVED | the same, **and the leader does not have the last rank** |
| the end from `TwoOff` | PROVED for `n = 9` (`SevenOddTwoOff.nine_ends`), `n = 11` (`SevenOddEleven.eleven_ends`), `n = 13` (`SevenOddThirteen.thirteen_ends`) and every odd `n ≥ 15` (`SevenOddFifteen.odd_ends`), three colours; for four colours `SevenOddFourColours.fourColours_nine_ends` (`n = 9`) and `SevenOddFifteen.odd_ends_of` (`n ≥ 11`) | |
| a run after an `Entry` that comes to `TwoOff` | OPEN | |
| `SevenOddDrain.LooseDrain` for `n ≥ 9` and a leader of the last rank | PROVED for every fixed odd `n ≥ 9` and exactly three colours (`SevenOddFifteen.drain_all`; the constant depends on `n`) and for exactly four (`SevenOddFourColours.fourColours_ends`); for five colours or more `SevenOddFiveEnds.five_per_size` proves the end with a constant for each `n` and `k` | |

## Limits

* The account and the prices are for three or four colours; `Site`, `Cheap` and `site_ends` are for three or more.  Two colours and even teams are not treated.
* The constant of `drain_nine` depends on `n`; `LooseDrain` asks for one constant for all `n`.
* "All robots rest" is said of one moment, as in `Soon`.  No search was run.
* Import closure: 162 modules of this library with this file (limit 185).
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

namespace SevenOddFinal

open SevenSpan (plc tgt)
open SevenSpanOdd (Out same_col col_at)
open SevenSpanMid (rr row_eq rr_one Mv Pat)
open SevenMixed (Turn)
open SevenOddHeld (Fix Brk Dn event)
open SevenOddSink (wt wt_pos Sk FewPaid Dear)
open SevenOddEnter (Entry Soon Held)
open SevenOddWrongCalls (LastPhase)
open SevenOddCount (Acct Paid tau_le wt_at wt_step wt_all lead_col least4 wt_least tau4 least4_le dear4)
open SevenOddLarge (Sides)
open SevenOddLeftLast (Bnd Ldr)
open SevenRowRest (Dropped)

/-! ## Columns and prices -/

section team

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l : Fin n} {P : Finset (Fin n)}

/-- A price with the angle in the middle of its step. -/
theorem wt_mid {d : ℕ} (hd : |((e j : ℕ) : ℝ) - half n| = d) :
    wt n 3 e j = 2 / 3 * (Real.sin (Real.pi / ((n : ℝ) * (3 : ℕ)) / 2) * Real.cos ((3 * d - 1 / 2) * (Real.pi / ((n : ℝ) * (3 : ℕ))))) := by
  rw [wt_at hd, Real.sin_sub_sin]
  generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t
  rw [show (3 * d * t - (3 * d * t - t)) / 2 = t / 2 by ring, show (3 * d * t + (3 * d * t - t)) / 2 = (3 * d - 1 / 2) * t by ring]
  ring

/-- The angle of the outermost columns. -/
theorem tau_top (h9 : 9 ≤ n) : 3 * (n : ℝ) * (Real.pi / ((n : ℝ) * (3 : ℕ))) = Real.pi := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  field_simp; push_cast; ring

/-- **A follower outside the outermost columns costs at least `τ / 3 - 1 / 40`**, `τ = π / (3 n)`. -/
theorem wt_inner (h9 : 9 ≤ n) {d : ℕ} (hd : |((e j : ℕ) : ℝ) - half n| = d) (d1 : 1 ≤ d) (d2 : 2 * d + 3 ≤ n) : Real.pi / ((n : ℝ) * (3 : ℕ)) / 3 - 1 / 40 ≤ wt n 3 e j := by
  obtain ⟨t0, t1⟩ := tau_le h9
  have ht := tau_top h9
  rw [wt_mid hd]
  generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t at *
  have e1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
  have e2 : 2 * (d : ℝ) + 3 ≤ n := by exact_mod_cast d2
  have c1 : Real.sin (5 * t) ≤ Real.cos ((3 * d - 1 / 2) * t) := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by linarith [Real.pi_pos]) (by nlinarith)
  have s1 := Real.sin_gt_sub_cube (x := 5 * t) (by linarith)
  have s2 := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
  have t2 : t ^ 2 ≤ 0.01355 := by nlinarith
  have u1 : 4.57 * t ≤ Real.sin (5 * t) := by nlinarith
  have u2 : 0.499 * t ≤ Real.sin (t / 2) := by nlinarith
  have u3 : 0.499 * t * (4.57 * t) ≤ Real.sin (t / 2) * Real.cos ((3 * d - 1 / 2) * t) := mul_le_mul u2 (u1.trans c1) (by linarith) (by linarith)
  nlinarith [sq_nonneg (t - 1 / 9)]

/-- **Nine robots: all followers but three cost more than `1/10`**, if the paid followers are nested.  The prices alone do not give this. -/
theorem dear_nine (h9' : n = 9) (C : Fix col x y e l) (c3 : (palette col).card = 3) (hl : l ∉ P)
    (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (N : Nest x l P) (a b c : Fin n) : ∃ j, j ≠ l ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ∉ P := by
  by_contra h
  push Not at h
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin n), U = (Finset.univ.erase l) \ P := ⟨_, rfl⟩
  have memU : ∀ j, j ∈ U ↔ j ≠ l ∧ j ∉ P := fun j => by rw [hU]; simp
  have cU : U.card ≤ 3 := (Finset.card_le_card (t := {a, b, c}) fun j hj => by
    obtain ⟨j1, j2⟩ := (memU j).1 hj
    by_contra h'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h'
    exact j2 (h j j1 h'.1 h'.2.1 h'.2.2)).trans Finset.card_le_three
  -- at most one of them at each of the distances 1 and 2
  have one : ∀ d : ℕ, d < 3 → (U.filter fun j => |(x j).1| = d).card ≤ 1 := fun d hd => by
    by_contra hc
    obtain ⟨p, hp', g, hg, hne⟩ := Finset.one_lt_card.1 (not_le.1 hc)
    obtain ⟨pU, p1⟩ := Finset.mem_filter.1 hp'
    obtain ⟨gU, g1⟩ := Finset.mem_filter.1 hg
    obtain ⟨p2, p3⟩ := (memU p).1 pU
    obtain ⟨g2, g3⟩ := (memU g).1 gU
    have hd' : (d : ℝ) < (3 : ℕ) := by exact_mod_cast hd
    have no : ∀ r, r ≠ l → |(x r).1| = (3 : ℕ) → r ∈ U := fun r r1 r2 => (memU r).2 ⟨r1, fun hr =>
      (N r hr p g p2 g2 hne (by rw [p1, r2]; exact hd') (by rw [g1, r2]; exact hd')).elim p3 g3⟩
    obtain ⟨r, r', r1, r2, r3, r4, r5⟩ := at_col C (d := 3) (by norm_num) (by omega)
    have ne : ∀ {u v}, |(x u).1| = d → |(x v).1| = (3 : ℕ) → u ≠ v := fun {u v} h1 h2 h' => by rw [h', h2] at h1; exact hd'.ne h1.symm
    have h4 : ({p, g, r, r'} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, ne p1 r4, ne p1 r5]), Finset.card_insert_of_notMem (by simp [ne g1 r4, ne g1 r5]), Finset.card_pair r3]
    have h5 : ({p, g, r, r'} : Finset (Fin n)) ⊆ U := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact pU
      · exact gU
      · exact no _ r1 r4
      · exact no _ r2 r5
    have := Finset.card_le_card h5
    omega
  have o1 := one 1 (by norm_num)
  have o2 := one 2 (by norm_num)
  have h9 : 9 ≤ n := h9'.ge
  have hn : (n : ℝ) = 9 := by exact_mod_cast h9'
  have a6 := wt_all C.ho h9 (lead_col C)
  have hP : P ⊆ Finset.univ.erase l := fun j hj => Finset.mem_erase.2 ⟨fun h => hl (h ▸ hj), Finset.mem_univ _⟩
  have a7 := Finset.sum_sdiff (f := fun j => wt n 3 e j) hP
  rw [← hU] at a7
  rw [c3] at hp
  have t0 := (tau_le h9).1
  have t1 : Real.pi / ((n : ℝ) * (3 : ℕ)) ≤ 0.11636 := by rw [hn, div_le_iff₀ (by positivity)]; push_cast; linarith [Real.pi_lt_d4]
  have t2 : 0.11635 ≤ Real.pi / ((n : ℝ) * (3 : ℕ)) := by rw [hn, le_div_iff₀ (by positivity)]; push_cast; linarith [Real.pi_gt_d4]
  have ht := tau_top h9
  have wm := fun (j : Fin n) (d : ℕ) (hd : |((e j : ℕ) : ℝ) - half n| = d) => wt_mid hd
  generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t at *
  rw [hn] at ht
  have s1 : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
  have s0 : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  have cb : ∀ z c : ℝ, 0 ≤ z → z ≤ 1 → 1 - z ^ 2 / 2 + z ^ 4 * (5 / 96) ≤ c → Real.cos z ≤ c := fun z c z0 z1 h => by
    have h1 := (abs_le.1 (Real.cos_bound (by rw [abs_of_nonneg z0]; exact z1))).2
    rw [abs_of_nonneg z0] at h1; linarith
  have c2 : Real.cos (0.6399 : ℝ) ≤ 0.804 := cb _ _ (by norm_num) (by norm_num) (by norm_num)
  have c4 : Real.cos (0.9889 : ℝ) ≤ 0.561 := cb _ _ (by norm_num) (by norm_num) (by norm_num)
  have pr : ∀ j, j ≠ l → wt n 3 e j ≤ t / 3 * 0.561 + (if |(x j).1| = (1 : ℕ) then t / 3 * 0.439 else 0) + (if |(x j).1| = (2 : ℕ) then t / 3 * 0.243 else 0) := fun j hj => by
    obtain ⟨d, d1, d2, d3, d4⟩ := dist C hj
    rw [wm j d d3, d4]
    have cosle : ∀ z c : ℝ, 0 ≤ z → z ≤ (3 * d - 1 / 2) * t → Real.cos z ≤ c → 0 ≤ c → 2 / 3 * (Real.sin (t / 2) * Real.cos ((3 * d - 1 / 2) * t)) ≤ t / 3 * c := fun z c z0 z1 h1 c0 => by
      have d2' : (2 : ℝ) * d + 1 ≤ 9 := by exact_mod_cast d2.trans h9'.le
      have h2 : Real.cos ((3 * d - 1 / 2) * t) ≤ c := (Real.cos_le_cos_of_nonneg_of_le_pi z0 (by nlinarith) z1).trans h1
      have h3 := mul_le_mul_of_nonneg_left h2 s0
      have h4 := mul_le_mul_of_nonneg_right s1 c0
      linarith
    have hd : d = 1 ∨ d = 2 ∨ 3 ≤ d := by omega
    rcases hd with rfl | rfl | hd
    · rw [ite_eq_left rfl, ite_eq_right (by norm_num)]
      have := cosle 0 1 le_rfl (by push_cast; linarith) (Real.cos_le_one _) zero_le_one
      linarith
    · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      have := cosle 0.6399 0.804 (by norm_num) (by push_cast; linarith) c2 (by norm_num)
      linarith
    · rw [ite_eq_right (fun h => by have : d = 1 := by exact_mod_cast h
                                    omega), ite_eq_right (fun h => by have : d = 2 := by exact_mod_cast h
                                                                      omega)]
      have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have := cosle 0.9889 0.561 (by norm_num) (by nlinarith) c4 (by norm_num)
      linarith
  have a8 := Finset.sum_le_sum fun j (hj : j ∈ U) => pr j ((memU j).1 hj).1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at a8
  have q0 : (U.card : ℝ) ≤ 3 := by exact_mod_cast cU
  have q1 : ((U.filter fun j => |(x j).1| = (1 : ℕ)).card : ℝ) ≤ 1 := by exact_mod_cast o1
  have q2 : ((U.filter fun j => |(x j).1| = (2 : ℕ)).card : ℝ) ≤ 1 := by exact_mod_cast o2
  have r0 := mul_le_mul_of_nonneg_right q0 (by positivity : 0 ≤ t / 3 * 0.561)
  have r1 := mul_le_mul_of_nonneg_right q1 (by positivity : 0 ≤ t / 3 * 0.439)
  have r2 := mul_le_mul_of_nonneg_right q2 (by positivity : 0 ≤ t / 3 * 0.243)
  have b1 := Real.sin_le t0.le
  have b2 := Real.one_sub_sq_div_two_le_cos (x := t / 2)
  nlinarith

/-- **All followers but three cost more than `1/10`**, nine robots or more, if the followers are nested; for eleven or more this is `SevenOddLarge.dear_three`, without `Nest`. -/
theorem dear_nest34 (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (N : Nest x l P) (a b c : Fin n) :
    ∃ j, j ≠ l ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ∉ P := by
  rcases c3 with c3 | c4
  swap
  · exact dear4 C c4 h9 hl hp N a b c
  by_cases h11 : 11 ≤ n
  · exact SevenOddLarge.dear_three C c3 h11 hl hp a b c
  exact dear_nine (by obtain ⟨h, hn⟩ := C.ho; omega) C c3 hl hp N a b c

/-- `dear_nest34` for exactly three colours, in the form that the files on three colours use. -/
theorem dear_nest (C : Fix col x y e l) (c3 : (palette col).card = 3) (h9 : 9 ≤ n) (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (N : Nest x l P) (a b c : Fin n) :
    ∃ j, j ≠ l ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ∉ P :=
  dear_nest34 C (.inl c3) h9 hl hp N a b c

/-- **One price**, three or four colours: a number `τ` that no price exceeds, and outside the outermost columns every price is at least `τ - 1/40`. -/
theorem third (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) : ∃ τ : ℝ, (0 ≤ τ ∧ τ ≤ 0.0388) ∧ (∀ j, wt n (palette col).card e j ≤ τ) ∧
    ∀ j, j ≠ l → ∀ d : ℕ, |((e j : ℕ) : ℝ) - half n| = d → 1 ≤ d → 2 * d + 3 ≤ n → τ - 1 / 40 ≤ wt n (palette col).card e j := by
  rcases c3 with c3 | c4
  · obtain ⟨t0, t1⟩ := tau_le h9
    rw [c3]
    exact ⟨Real.pi / ((n : ℝ) * (3 : ℕ)) / 3, ⟨by positivity, by linarith⟩, fun j => wt_step h9, fun j _ d d3 d1 d2 => wt_inner h9 d3 d1 d2⟩
  obtain ⟨t0, t1, ht⟩ := tau4 h9
  refine ⟨Real.pi / ((n : ℝ) * (4 : ℕ)) / 3, ⟨by positivity, by linarith⟩, fun j => ?_, fun j hj d d3 d1 d2 => ?_⟩
  · rw [c4]
    unfold wt SevenOddTwo.cost
    linarith [SevenOddCount.sin_step_le (a := ang n 4 0 (((e j : ℕ) : ℝ) - half n) 4) t0.le (by linarith)]
  rw [wt_least C c4 hj (by rw [col_at C.hc (C.inn hj)]; exact d3)]
  unfold least4
  generalize Real.pi / ((n : ℝ) * (4 : ℕ)) = t at *
  have e1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
  have e2 : 2 * (d : ℝ) + 3 ≤ n := by exact_mod_cast d2
  have b1 : 2 * (d : ℝ) * t + 3 * t ≤ n * t := by nlinarith
  have b0 : (1 : ℝ) * t ≤ d * t := mul_le_mul_of_nonneg_right e1 t0.le
  have a0 : 0 ≤ Real.pi / 2 - (4 * d - 1 / 2) * t := by linarith
  have h1 : 13 / 2 * t ≤ Real.pi / 2 - (4 * d - 1 / 2) * t := by linarith
  have h2 : Real.sin (13 / 2 * t) ≤ Real.cos ((4 * d - 1 / 2) * t) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h1
  have h3 := Real.sin_gt_sub_cube (x := 13 / 2 * t) (by linarith)
  have h4 := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
  have q1 : (13 / 2 * t) ^ 3 ≤ (13 / 2 * t) * 0.33 := by nlinarith [mul_pos t0 t0]
  have q2 : (t / 2) ^ 3 ≤ (t / 2) * 0.01 := by nlinarith [mul_pos t0 t0]
  have h5 : t * 3 ≤ Real.cos ((4 * d - 1 / 2) * t) := by linarith
  have h6 : t * 0.4 ≤ Real.sin (t / 2) := by linarith
  have h7 := mul_le_mul h6 h5 (by linarith) (by linarith)
  nlinarith

/-- **One price is at most `1/20`**, seven robots or more and three colours or more: it is at most `π / (3 n κ)`. -/
theorem wt_small {κ : ℕ} (h7 : 7 ≤ n) (c3 : 3 ≤ κ) (e : Fin n ≃ Fin n) (j : Fin n) : wt n κ e j ≤ 1 / 20 := by
  have h1 : (7 : ℝ) ≤ n := by exact_mod_cast h7
  have h2 : (3 : ℝ) ≤ κ := by exact_mod_cast c3
  have h3 : (21 : ℝ) ≤ n * κ := by nlinarith
  have hp := Real.pi_pos
  have t0 : 0 ≤ Real.pi / ((n : ℝ) * κ) := by positivity
  have t1 : Real.pi / ((n : ℝ) * κ) ≤ 0.1498 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_lt_d4]
  unfold wt SevenOddTwo.cost
  linarith [SevenOddCount.sin_step_le (a := ang n κ 0 (((e j : ℕ) : ℝ) - half n) κ) t0 (by linarith)]

/-- A set of followers with fewer than `n - 4` members costs less than every larger one. -/
theorem few_of (C : Fix col x y e l) (h : P.card + 5 ≤ n) : FewPaid n (palette col).card e l (∑ j ∈ P, wt n (palette col).card e j) P := fun Q q1 q2 q3 => by
  obtain ⟨g, g1, g2⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : P.card < Q.card)
  exact Finset.sum_lt_sum_of_subset q1 g1 g2 (wt_pos C (q2 g g1)) fun j hj _ => (wt_pos C (q2 j hj)).le

end team

/-! ## Two more facts along the run -/

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a : Fin n} {ρ V M δ : ℝ} {k : ℕ} {P P' : Finset (Fin n)} {B : Fin n → Prop}

/-- **On the middle column the leader is at the level**, and a target on this column is the level too; or no unpaid follower has a low target.  As `SevenOddAfterLast.Md`, for every `n`. -/
def Home {n : ℕ} (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) : Prop :=
  (x l).1 = 0 → ((x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)) ∨ ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2

/-- With the leader on the middle column no call is pending. -/
theorem none_called (I : Acct col x y e l ρ V P q k B) (h0 : (x l).1 = 0) : q = l := by
  rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
  · exact h
  · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)

theorem Home.move (D : Home x y l ρ V P) (I : Acct col x y e l ρ V P q k B) (C : Fix col x y e l) (h : Mv x y x') : Home x' y l ρ V P := by
  intro h0'
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  by_cases h0 : (x l).1 = 0
  · refine (D h0).imp_left fun ⟨d1, d2⟩ => ⟨?_, d2⟩
    by_cases hy : (y l).1 = 0
    · rw [e2, d2 hy, d1]; ring
    · rw [h0'] at e1
      have : β = 0 := (mul_eq_zero.1 (by linarith : β * ((y l).1 - (x l).1) = 0)).resolve_right (by rw [h0, sub_zero]; exact hy)
      rw [e2, this, d1]; ring
  have out : ¬ Out (x l) (y l) (fun _ : Fin n => False) x := fun ho => by
    have := (ho.move b0 b1).side
    rw [← hβ, h0', zero_mul] at this; exact lt_irrefl _ this
  rcases I.ld with ⟨rfl, h | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, -⟩ | ⟨h, -⟩ | h⟩ | ⟨-, h⟩
  · exact absurd h.2 out
  · left
    obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 V g) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
    have q1 : x' q = onWay 0 V (signalFor col x 0 V g) (t + β * (t' - t)) := by rw [hβ, ← SevenOddHeld.way_ray, ← h1, ← h2]
    have q2 : (x' q).1 = (t + β * (t' - t)) * (signalFor col x 0 V g).1 := by rw [q1]; unfold onWay; simp only; ring
    have q3 : t + β * (t' - t) = 0 := (mul_eq_zero.1 (q2.symm.trans h0')).resolve_right c4
    refine ⟨by rw [q1, q3, onWay_zero], fun hy => ?_⟩
    have q4 : (y q).1 = t' * (signalFor col x 0 V g).1 := by rw [h2]; unfold onWay; simp only; ring
    rw [h2, (mul_eq_zero.1 (q4.symm.trans hy)).resolve_right c4, onWay_zero]
  · exact absurd h h0
  · exact .inr h.2.2.2.2
  · exact absurd h.2.2.2.1 out

/-- **A break keeps `Home`.** -/
theorem Home.brk (D : Home x y l ρ V P) (I : Acct col x y e l ρ V P q k B) (hy : ∀ j, j ≠ l → y' j = y j) (K : Brk col x l (y' l)) : Home x y' l ρ V P := by
  intro h0
  have ql := none_called I h0
  have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  rcases K.le.lt_or_eq with h | h
  · refine .inr fun j j1 j3 => ?_
    rw [hy j j1]
    by_contra hc
    have hd := ((I.gd j j1 (by rw [ql]; exact j1) j3).resolve_left hc).2
    rw [row_eq] at hd
    have h1 := ((I.hh hlt).resolve_right fun h' => hc (h' j j1 (by rw [ql]; exact j1) j3)).1
    linarith [K.dn hlt h j j1, rr_one col j]
  · exact (D h0).imp (fun h' => ⟨h'.1, fun _ => h.trans h'.1⟩) fun h' j j1 j3 => by rw [hy j j1]; exact h' j j1 j3

/-- **Any *Look* keeps the account, `Home` and `Nest`**, or the final phase is there. -/
theorem look_plus (I : Acct col x y e l ρ V P q k fun _ => False) (D : Home x y l ρ V P) (N : Nest x l P) (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) :
    LastPhase col x l ∨ ∃ V' P' q' k', Acct col x y' e l ρ V' P' q' k' (fun _ => False) ∧ Home x y' l ρ V' P' ∧ Nest x l P' := by
  by_cases hi : i = l
  · subst hi
    rcases I.lead_step C c3 h9 hW hyi hy hT (B' := fun _ => False) (fun _ h => h) with h | ⟨J, h⟩ | ⟨h0, -, -, V', P', q', k', J, H⟩ | ⟨Ξ, P', -, J, H, -, -, -, g, t, t', hg, b1, b2⟩
    · exact .inl h
    · refine .inr ⟨V, P, q, k, J, ?_, N⟩
      rcases h with h | K
      · rw [h]; exact D
      · exact D.brk I hy K
    · exact .inr ⟨V', P', q', k', J, fun h => absurd h h0, I.nest C H⟩
    · refine .inr ⟨Ξ, P', i, 0, J, fun h0 => .inl ⟨?_, fun hy0 => ?_⟩, I.nest C H⟩ <;>
        obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 Ξ g) (Ξ := Ξ) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
      · have q4 : (x i).1 = t * (signalFor col x 0 Ξ g).1 := by rw [b1]; unfold onWay; simp only; ring
        rw [b1, (mul_eq_zero.1 (q4.symm.trans h0)).resolve_right c4, onWay_zero]
      · have q4 : (y' i).1 = t' * (signalFor col x 0 Ξ g).1 := by rw [b2]; unfold onWay; simp only; ring
        rw [b2, (mul_eq_zero.1 (q4.symm.trans hy0)).resolve_right c4, onWay_zero]
  · rcases I.foll_step C c3 h9 hW hi hyi hy hT (B' := fun _ => False) (fun _ h => h.elim) with h | ⟨h, J⟩ | ⟨Ξ, P', k', -, h0, -, -, -, J, H⟩
    · exact .inl h
    · exact .inr ⟨V, P, q, k, J, by rw [h]; exact D, N⟩
    · exact .inr ⟨Ξ, P', i, k', J, fun h => absurd h h0, I.nest C H⟩

/-! ## At the first final phase -/

/-- **The rows of a state at a `LastPhase`**, for any number of colours, without an account and without prices.  The leader is at `(0, V)`; its target is on a ray to a right signal point or at the height `V`; no follower but `i` is above its row for `V`; no target is above
its place or below the row of the last rank. -/
structure Site {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l i : Fin n) (V : ℝ) : Prop where
  h0 : (x l).1 = 0
  xl : (x l).2 = V
  ym : (y l).1 = 0 → (y l).2 = V
  yl : V - 1 / 3 ≤ (y l).2
  why : SevenOddSingle.Ray col x y l V ∨ (y l).2 = V
  fo : ∀ j, j ≠ l → V - (palette col).card - 1 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ V
  lo : ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ rowOf col V j

/-- **The followers off their rows are cheap**: if some follower but `i` has a target below its row, one of them, `a`, can be chosen such that all followers besides `a` that neither rest on their rows nor are still at the level cost at most
`1/8` together, and there are at most `n - 5` of them. -/
def Cheap {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l i : Fin n) (V : ℝ) : Prop :=
  (∃ a, a ≠ l ∧ a ≠ i ∧ (y a).2 < rowOf col V a) →
    ∃ a, a ≠ l ∧ a ≠ i ∧ (y a).2 < rowOf col V a ∧ ∃ P' : Finset (Fin n), (∀ j, j ∈ P' ↔ j ≠ l ∧ j ≠ a ∧ ¬ (Dn col x y V j ∨ V ≤ (y j).2)) ∧
      ∑ j ∈ P', wt n (palette col).card e j ≤ 1 / 8 ∧ P'.card + 5 ≤ n

/-- **What the state is at a `LastPhase`**: the leader is on the middle column, no call is pending, the pattern of all followers but `i` is that of the level `V`, every follower of the pattern that is not on its row has been paid, and at least three
are on their rows. -/
structure Last {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l i : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) (k : ℕ) : Prop where
  ac : Acct col x y e l ρ V P l k fun _ => False
  h0 : (x l).1 = 0
  xl : (x l).2 = V
  ym : (y l).1 = 0 → (y l).2 = V
  yl : V - 1 / 3 ≤ (y l).2
  lo : ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ rowOf col V j
  dn : ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j
  tr : ∀ a b, ∃ j, j ≠ l ∧ j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ j ∉ P

/-- **Item (1), one state**: a pattern of last signals of all followers but `i` is that of the level of the account, `M = V - 1/2`. -/
theorem last_rows34 (I : Acct col x y e l ρ V P q k fun _ => False) (S : Sides col x y l ρ) (D : Home x y l ρ V P) (N : Nest x l P) (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) (h0 : (x l).1 = 0)
    (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = V - 1 / 2 ∧ Last col x y e l i ρ V P k := by
  obtain ⟨rfl, all⟩ := SevenOddLarge.last_rest I S C (by omega) h0 hP
  have hr := rr_one col
  have hρ := I.top C
  have tr : ∀ a b, ∃ j, j ≠ q ∧ j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ j ∉ P := dear_nest34 C c3 h9 I.nl (by linarith [I.pay, I.lv]) N i
  obtain ⟨a, ha, a1, -, -, a2⟩ := tr i i
  obtain ⟨b, hb, b1, b3, -, b2⟩ := tr a a
  obtain ⟨c, hc, c1, c3', c4, c2⟩ := tr a b
  have hM : M = V - 1 / 2 := by
    by_contra hM
    have off : ∀ j, j ≠ q → j ≠ i → j ∉ P → (x j).2 ≠ M - rr col j := fun j j1 j2 j3 h => hM (by
      have := (all j j1 j2 j3).2
      rw [row_eq] at this; linarith)
    have eab := hP.2 a b ⟨ha, a1⟩ ⟨hb, b1⟩ (off a ha a1 a2) (off b hb b1 b2)
    have eac := hP.2 a c ⟨ha, a1⟩ ⟨hc, c1⟩ (off a ha a1 a2) (off c hc c1 c2)
    have col_ne : ∀ {f g}, f ≠ q → g ≠ q → f ≠ g → (x f).1 ≠ (x g).1 := fun {f g} h1 h2 h h' => h (same_col C.hc (C.inn h1) (C.inn h2) h')
    have p1 := (abs_eq_abs.1 eab).resolve_left (col_ne ha hb b3.symm)
    have p2 := (abs_eq_abs.1 eac).resolve_left (col_ne ha hc c3'.symm)
    exact col_ne hb hc c4.symm (by linarith)
  obtain ⟨d1, d2⟩ := all a ha a1 a2
  have low : ¬ ρ - 1 / 10 ≤ (y a).2 := fun h => by
    rw [d1, d2, row_eq] at h; linarith [hr a]
  obtain ⟨m1, m2⟩ := (D h0).resolve_right fun h => low (h a ha a2)
  exact ⟨hM, I, h0, m1, m2, ((I.hh (by rw [h0, abs_zero]; norm_num)).resolve_right fun h => low (h a ha ha a2)).2, fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).2], all, tr⟩

/-- `last_rows34` for exactly three colours, in the form that the files on three colours use. -/
theorem last_rows (I : Acct col x y e l ρ V P q k fun _ => False) (S : Sides col x y l ρ) (D : Home x y l ρ V P) (N : Nest x l P) (C : Fix col x y e l) (c3 : (palette col).card = 3) (h9 : 9 ≤ n) (h0 : (x l).1 = 0)
    (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = V - 1 / 2 ∧ Last col x y e l i ρ V P k :=
  last_rows34 I S D N C (.inl c3) h9 h0 hP

namespace Site

variable (S : Site col x y l i V) (C : Fix col x y e l) (c3 : 3 ≤ (palette col).card)
include S

/-- A follower with a target below its row does not have the last rank. -/
theorem low_rank (hj : j ≠ l) (h : (y j).2 < rowOf col V j) : rr col j < (palette col).card := by
  have h1 := (S.fo j hj).1
  rw [row_eq] at h
  exact_mod_cast (by linarith : (rr col j : ℝ) < (palette col).card)

include C

/-- The ray of the leader begins on the middle column. -/
theorem ray0 : (∃ g, g ≠ l ∧ ∃ t t', t = 0 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 V (signalFor col x 0 V g) t ∧ y l = onWay 0 V (signalFor col x 0 V g) t') ∨ (y l).2 = V := by
  refine S.why.imp_left fun ⟨g, hg, t, t', _, _, t0', t1', b1, b2⟩ => ⟨g, hg, t, t', ?_, t0', t1', b1, b2⟩
  obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 V g) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
  have q1 : (x l).1 = t * (signalFor col x 0 V g).1 := by rw [b1]; unfold onWay; simp only; ring
  exact (mul_eq_zero.1 (q1.symm.trans S.h0)).resolve_right c4

theorem yle : (y l).2 ≤ V := by
  rcases S.ray0 C with ⟨g, hg, t, t', -, t0', t1', -, b2⟩ | h
  · exact (C.ray hg t0' t1' b2).2.2.1
  · exact h.le

/-- A follower on its row or lower with a target not below the row rests. -/
theorem dn_of (hj : j ≠ l) (h1 : (x j).2 ≤ rowOf col V j) (h2 : rowOf col V j ≤ (y j).2) : Dn col x y V j :=
  ⟨Prod.ext (C.yx hj) (le_antisymm (S.fo j hj).2.1 (h1.trans h2)), le_antisymm h1 (h2.trans (S.fo j hj).2.1)⟩

/-- The bounds of `SevenOddLeftLast`. -/
theorem bnd : Bnd x y l V (palette col).card := by
  have kk : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have h1 := S.xl
  have h2 := S.yl
  have h3 := S.yle C
  refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [h1]; constructor <;> linarith, ⟨by linarith, h3⟩, by rw [S.h0, zero_mul], fun _ => .inl ⟨by rw [h1]; linarith, by linarith⟩⟩ <;>
  · obtain ⟨b1, b2, b3⟩ := S.fo j hj
    constructor <;> linarith

/-- The leader of `SevenOddSink`. -/
theorem rd : SevenOddSink.Rd col x y l V := by
  rcases S.ray0 C with ⟨g, hg, t, t', t0, t0', t1', b1, b2⟩ | h
  · exact .inr (.inl ⟨g, hg, t, t', t0.ge, t0.le.trans zero_le_one, t0', t1', b1, b2, fun h => absurd (t0.symm.trans h) zero_ne_one⟩)
  · exact .inr (.inr ⟨S.h0, by rw [h, S.xl], .inr (h.trans S.xl.symm)⟩)

/-- The leader of `SevenOddLeftLast`. -/
theorem ldr : Ldr col x y l V := ⟨S.rd C, fun _ => ⟨by rw [S.xl]; linarith, S.yl⟩, fun _ => ⟨S.xl, S.ym⟩, fun h => absurd S.h0 h⟩

include c3

/-- **The state of `SevenOddSink` for a low follower `a`**: every follower but `a` rests on its row, or is still at the level `V`, or is in `P'`, whose prices are together at most `1/8`. -/
theorem sk (ha : a ≠ l) (hx : (x a).2 ≤ rowOf col V a) (hy : (y a).2 < rowOf col V a) (hl' : ∀ j ∈ P', j ≠ l) (ho : ∀ j, j ≠ l → j ≠ a → j ∉ P' → Dn col x y V j ∨ V ≤ (y j).2)
    (hS : ∑ j ∈ P', wt n (palette col).card e j ≤ 1 / 8) :
    Sk col x y e l (V + ∑ j ∈ P', wt n (palette col).card e j) (∑ j ∈ P', wt n (palette col).card e j) V a P' l := by
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast c3
  have a0 : |(x l).1| < 2 / 5 := by rw [S.h0, abs_zero]; norm_num
  have e0 := Finset.sum_nonneg fun j (hj : j ∈ P') => (wt_pos C (hl' j hj)).le
  generalize hη : ∑ j ∈ P', wt n (palette col).card e j = η at *
  have hv : V + η - η = V := by ring
  have fo := S.fo
  have h1 := S.xl
  have h2 := S.yl
  have h3 := S.yle C
  have hr := rr_one col a
  refine ⟨e0, hS, ?_, ⟨by linarith, by linarith⟩, fun j hj => ?_, ⟨h1.le, h3⟩, fun _ => ⟨by linarith, h2⟩, by rw [row_eq] at hx; exact hx, fun j j1 _ => .inl (fo j j1).2.1,
    fun j j1 j2 _ j4 => ?_, hl', by linarith, .inl ⟨rfl, S.rd C⟩⟩
  · rw [hv]
    rw [row_eq] at hx hy
    refine ⟨ha, by linarith, hy, fun j hj => ?_, fun j hj => ?_, ?_, ?_, by rw [S.h0, zero_mul], fun _ => .inl ⟨by linarith, by linarith⟩⟩
    · obtain ⟨f1, f2, f3⟩ := fo j hj
      constructor <;> linarith
    · obtain ⟨f1, f2, f3⟩ := fo j hj
      constructor <;> linarith
    · rw [h1]; constructor <;> linarith
    · constructor <;> linarith
  · obtain ⟨f1, f2, f3⟩ := fo j hj
    exact ⟨⟨by linarith, f3⟩, by linarith, by linarith⟩
  · unfold SevenOddSink.Fit
    rw [hv]; exact (ho j j1 j2 j4).elim .inr fun h => .inl ⟨h.trans (fo j j1).2.1, h⟩

/-- **All followers but `i` on their rows, and `i` still at the level**: the state `In` of `SevenOddHeld`. -/
theorem home_in (hd : ∀ j, j ≠ l → j ≠ i → Dn col x y V j) (hi : i ≠ l) (top : V ≤ (y i).2) : SevenOddHeld.In col x y l V (fun j => j ≠ l ∧ j ≠ i) := by
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast c3
  have a0 : |(x l).1| < 2 / 5 := by rw [S.h0, abs_zero]; norm_num
  have h1 := S.xl
  have h2 := S.yl
  have h3 := S.yle C
  have top' : V - 1 / 10 ≤ (y i).2 := by linarith
  refine ⟨⟨fun j hj => ?_, ?_, ?_, by rw [S.h0, zero_mul], fun h => absurd h (not_le.2 a0), fun h => ?_⟩, fun j hj => ?_, fun j hj => .inl ⟨(hd j hj.1 hj.2).1, .inr (hd j hj.1 hj.2).2⟩, fun _ _ => ⟨by linarith, h2⟩, .inr ?_,
    fun _ => .inr ⟨i, hi, top'⟩⟩
  · obtain ⟨f1, f2, f3⟩ := S.fo j hj
    exact ⟨by linarith, f2, f3⟩
  · rw [h1]; constructor <;> linarith
  · exact ⟨by linarith, h3⟩
  · rcases S.ray0 C with ⟨g, hg, t, t', -, t0', t1', -, b2⟩ | h'
    · exact .inl (lt_of_le_of_lt (C.ray hg t0' t1' b2).2.2.2 (by norm_num))
    · obtain ⟨p, -, p1, p2, -⟩ := SevenOddLarge.others C c3 i i
      have p3 := (hd p p1 p2).2
      rw [row_eq] at p3
      exact .inr (.inl ⟨h'.trans h1.symm, p, p1, by linarith [rr_one col p]⟩)
  · by_cases hj' : j = i
    · rw [hj']; exact .inl top'
    · exact .inr (.inl (hd j hj hj'))
  · rcases S.ray0 C with ⟨g, hg, t, t', t0, t0', t1', b1, b2⟩ | h
    · exact .inl ⟨g, hg, t, t', t0.ge, t0.le.trans zero_le_one, t0', t1', b1, b2, fun h => absurd (t0.symm.trans h) zero_ne_one⟩
    · exact .inr ⟨S.h0, .inr (h.trans h1.symm)⟩

/-- **At most two followers besides `i` are low**: then the followers off their rows are cheap, for seven robots or more and three colours or more, without an account. -/
theorem cheap (h7 : 7 ≤ n) {D : Finset (Fin n)} (hD : D.card ≤ 2) (out : ∀ j, j ≠ l → j ≠ i → (y j).2 < rowOf col V j → j ∈ D) : Cheap col x y e l i V := by
  rintro ⟨a, a1, a2, a3⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Finset (Fin n), P' = Finset.univ.filter fun j => j ≠ l ∧ j ≠ a ∧ ¬ (Dn col x y V j ∨ V ≤ (y j).2) := ⟨_, rfl⟩
  have mem : ∀ j, j ∈ P' ↔ j ≠ l ∧ j ≠ a ∧ ¬ (Dn col x y V j ∨ V ≤ (y j).2) := fun j => by rw [hP']; simp
  have sub : P' ⊆ insert i (D.erase a) := fun j hj => by
    obtain ⟨j1, j2, j3⟩ := (mem j).1 hj
    by_cases ji : j = i
    · rw [ji]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨j2, out j j1 ji (not_le.1 fun h => j3 (.inl (S.dn_of C j1 (S.lo j j1 ji) h)))⟩)
  have hc : P'.card ≤ 2 := by
    have h1 := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_erase_of_mem (out a a1 a2 a3)] at h1
    omega
  refine ⟨a, a1, a2, a3, P', mem, ?_, by omega⟩
  have h3 := Finset.sum_le_card_nsmul P' (fun j => wt n (palette col).card e j) _ fun j _ => wt_small h7 c3 e j
  rw [nsmul_eq_mul] at h3
  have h4 : (P'.card : ℝ) ≤ 2 := by exact_mod_cast hc
  linarith

end Site

namespace Last

variable (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n)
include S

/-- **Why the leader leaves `(0, V)`**, as `SevenOddAfterLast.lead_why`: its target is on a ray to a right signal point, or at the height `V`. -/
theorem why : SevenOddSingle.Ray col x y l V ∨ (y l).2 = V := by
  rcases S.ac.ld with ⟨-, h | ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, -⟩ | h | h⟩ | ⟨h, -⟩
  · exact absurd S.h0 h.1
  · exact .inl ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2⟩
  · exact .inr (h.2.2.elim S.ym fun h => h.trans S.xl)
  · have h3 := h.2.2.1
    rw [S.h0, abs_zero] at h3
    exact .inr (S.ym (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))))
  · exact absurd rfl h

/-- The rows of the state, without the account. -/
theorem site : Site col x y l i V := ⟨S.h0, S.xl, S.ym, S.yl, S.why, S.ac.fo, S.lo⟩

include C

/-- The ray of the leader begins on the middle column. -/
theorem ray0 : (∃ g, g ≠ l ∧ ∃ t t', t = 0 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 V (signalFor col x 0 V g) t ∧ y l = onWay 0 V (signalFor col x 0 V g) t') ∨ (y l).2 = V := S.site.ray0 C

theorem yle : (y l).2 ≤ V := S.site.yle C

/-- A follower on its row or lower with a target not below the row rests. -/
theorem dn_of (hj : j ≠ l) (h1 : (x j).2 ≤ rowOf col V j) (h2 : rowOf col V j ≤ (y j).2) : Dn col x y V j := S.site.dn_of C hj h1 h2

/-- The bounds of `SevenOddLeftLast`. -/
theorem bnd : Bnd x y l V (palette col).card := S.site.bnd C

/-- The leader of `SevenOddSink`. -/
theorem rd : SevenOddSink.Rd col x y l V := S.site.rd C

/-- The leader of `SevenOddLeftLast`. -/
theorem ldr : Ldr col x y l V := S.site.ldr C

include c3

/-- **The state of `SevenOddSink` for a low follower `a`**: every follower but `a` rests on its row, or is still at the level `V`, or is in `P'`, whose prices are together at most `1/8`. -/
theorem sk (ha : a ≠ l) (hx : (x a).2 ≤ rowOf col V a) (hy : (y a).2 < rowOf col V a) (hl' : ∀ j ∈ P', j ≠ l) (ho : ∀ j, j ≠ l → j ≠ a → j ∉ P' → Dn col x y V j ∨ V ≤ (y j).2)
    (hS : ∑ j ∈ P', wt n (palette col).card e j ≤ 1 / 8) :
    Sk col x y e l (V + ∑ j ∈ P', wt n (palette col).card e j) (∑ j ∈ P', wt n (palette col).card e j) V a P' l := S.site.sk C (by omega) ha hx hy hl' ho hS

/-- **All followers but `i` on their rows, and `i` still at the level**: the state `In` of `SevenOddHeld`. -/
theorem home_in (hd : ∀ j, j ≠ l → j ≠ i → Dn col x y V j) (hi : i ≠ l) (top : V ≤ (y i).2) : SevenOddHeld.In col x y l V (fun j => j ≠ l ∧ j ≠ i) := S.site.home_in C (by omega) hd hi top

include h9

/-- **The prices of the followers off their rows**: if some follower of the pattern has a target below its row, one of them, `a`, can be chosen such that all followers besides `a` that neither rest on their rows nor are still at the level cost at most
`1/8` together, and there are at most `n - 5` of them. -/
theorem choose (hA : ∃ a, a ≠ l ∧ a ≠ i ∧ (y a).2 < rowOf col V a) :
    ∃ a, a ≠ l ∧ a ≠ i ∧ (y a).2 < rowOf col V a ∧ ∃ P' : Finset (Fin n), (∀ j, j ∈ P' ↔ j ≠ l ∧ j ≠ a ∧ ¬ (Dn col x y V j ∨ V ≤ (y j).2)) ∧
      ∑ j ∈ P', wt n (palette col).card e j ≤ 1 / 8 ∧ P'.card + 5 ≤ n := by
  obtain ⟨τ, ⟨t0, t1⟩, step, inner⟩ := third C c3 h9
  have hpay := S.ac.pay
  have hlv := S.ac.lv
  have pos : ∀ j, j ≠ l → 0 ≤ wt n (palette col).card e j := fun j hj => (wt_pos C hj).le
  have low : ∀ {a}, a ≠ l → a ≠ i → (y a).2 < rowOf col V a → a ∈ P := fun {a} a1 a2 a3 => by
    by_contra h
    obtain ⟨d1, d2⟩ := S.dn a a1 a2 h
    rw [d1, d2] at a3; exact lt_irrefl _ a3
  have low' : ∀ {j}, j ≠ l → j ≠ i → ¬ Dn col x y V j → (y j).2 < rowOf col V j := fun {j} j1 j2 h => not_le.1 fun h' => h (S.dn_of C j1 (S.lo j j1 j2) h')
  -- the set, for any choice of `a`
  have mk : ∀ a, a ≠ l → a ≠ i → (y a).2 < rowOf col V a → ∃ P' : Finset (Fin n), (∀ j, j ∈ P' ↔ j ≠ l ∧ j ≠ a ∧ ¬ (Dn col x y V j ∨ V ≤ (y j).2)) ∧
      ∑ j ∈ P', wt n (palette col).card e j ≤ ∑ j ∈ P'.erase i, wt n (palette col).card e j + τ ∧ P'.card + 5 ≤ n := fun a a1 a2 a3 => by
    obtain ⟨P', hP'⟩ : ∃ P' : Finset (Fin n), P' = Finset.univ.filter fun j => j ≠ l ∧ j ≠ a ∧ ¬ (Dn col x y V j ∨ V ≤ (y j).2) := ⟨_, rfl⟩
    have mem : ∀ j, j ∈ P' ↔ j ≠ l ∧ j ≠ a ∧ ¬ (Dn col x y V j ∨ V ≤ (y j).2) := fun j => by rw [hP']; simp
    refine ⟨P', mem, ?_, ?_⟩
    · by_cases h : i ∈ P'
      · rw [← Finset.sum_erase_add _ _ h]; linarith [step i]
      · rw [Finset.erase_eq_of_notMem h]; linarith
    · obtain ⟨f, f1, f2, -, -, f3⟩ := S.tr l l
      obtain ⟨g, g1, g2, g3, -, g4⟩ := S.tr f f
      obtain ⟨h, h1, h2, h3, h4, h5⟩ := S.tr f g
      have aP := low a1 a2 a3
      have hc : ({l, a, f, g, h} : Finset (Fin n)).card = 5 := by
        have n1 : a ≠ f := fun h => f3 (h ▸ aP)
        have n2 : a ≠ g := fun h => g4 (h ▸ aP)
        have n3 : a ≠ h := fun h => h5 (h ▸ aP)
        rw [Finset.card_insert_of_notMem (by simp [a1.symm, f1.symm, g1.symm, h1.symm]), Finset.card_insert_of_notMem (by simp [n1, n2, n3]), Finset.card_insert_of_notMem (by simp [g3.symm, h3.symm]), Finset.card_pair h4.symm]
      have hd : Disjoint P' ({l, a, f, g, h} : Finset (Fin n)) := Finset.disjoint_left.2 fun j hj hj' => by
        obtain ⟨j1, j2, j3⟩ := (mem j).1 hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
        rcases hj' with rfl | rfl | rfl | rfl | rfl
        · exact j1 rfl
        · exact j2 rfl
        · exact j3 (.inl (S.dn _ f1 f2 f3))
        · exact j3 (.inl (S.dn _ g1 g2 g4))
        · exact j3 (.inl (S.dn _ h1 h2 h5))
      have := Finset.card_le_univ (P' ∪ {l, a, f, g, h})
      rw [Finset.card_union_of_disjoint hd, hc, Fintype.card_fin] at this
      exact this
  by_cases hB : ∃ a, a ≠ l ∧ a ≠ i ∧ (y a).2 < rowOf col V a ∧ ∃ d : ℕ, 1 ≤ d ∧ 2 * d + 3 ≤ n ∧ |((e a : ℕ) : ℝ) - half n| = d
  · obtain ⟨a, a1, a2, a3, d, d1, d2, d3⟩ := hB
    obtain ⟨P', mem, h1, h2⟩ := mk a a1 a2 a3
    refine ⟨a, a1, a2, a3, P', mem, ?_, h2⟩
    have h3 := Finset.add_sum_erase P (fun j => wt n (palette col).card e j) (low a1 a2 a3)
    have h4 : ∑ j ∈ P'.erase i, wt n (palette col).card e j ≤ ∑ j ∈ P.erase a, wt n (palette col).card e j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => pos j fun h => S.ac.nl (h ▸ Finset.mem_of_mem_erase hj)
      obtain ⟨j0, hj⟩ := Finset.mem_erase.1 hj
      obtain ⟨j1, j2, j3⟩ := (mem j).1 hj
      exact Finset.mem_erase.2 ⟨j2, low j1 j0 (low' j1 j0 fun h => j3 (.inl h))⟩
    have h5 := inner a a1 d d3 d1 d2
    linarith
  obtain ⟨a, a1, a2, a3⟩ := hA
  obtain ⟨P', mem, h1, h2⟩ := mk a a1 a2 a3
  refine ⟨a, a1, a2, a3, P', mem, ?_, h2⟩
  have far : ∀ j, j ≠ l → j ≠ i → (y j).2 < rowOf col V j → ∃ d : ℕ, n ≤ 2 * d + 2 ∧ 2 * d + 1 ≤ n ∧ |(x j).1| = d := fun j j1 j2 j3 => by
    obtain ⟨d, d1, d2, d3, d4⟩ := dist C j1
    exact ⟨d, not_lt.1 fun h => hB ⟨j, j1, j2, j3, d, d1, by omega, d3⟩, d2, d4⟩
  obtain ⟨d, d1, d2, d3⟩ := far a a1 a2 a3
  have hc : (P'.erase i).card ≤ 1 := Finset.card_le_one.2 fun f hf g hg => by
    have key : ∀ j ∈ P'.erase i, j ≠ l ∧ (x j).1 = -(x a).1 := fun j hj => by
      obtain ⟨j0, hj⟩ := Finset.mem_erase.1 hj
      obtain ⟨j1, j2, j3⟩ := (mem j).1 hj
      obtain ⟨d', d1', d2', d3'⟩ := far j j1 j0 (low' j1 j0 fun h => j3 (.inl h))
      have : d' = d := by omega
      exact ⟨j1, (abs_eq_abs.1 (by rw [d3', d3, this])).resolve_left fun h => j2 (same_col C.hc (C.inn j1) (C.inn a1) h)⟩
    obtain ⟨f1, f2⟩ := key f hf
    obtain ⟨g1, g2⟩ := key g hg
    exact same_col C.hc (C.inn f1) (C.inn g1) (f2.trans g2.symm)
  have h3 := Finset.sum_le_card_nsmul (P'.erase i) (fun j => wt n (palette col).card e j) _ fun j _ => step j
  rw [nsmul_eq_mul] at h3
  have h4 : ((P'.erase i).card : ℝ) ≤ 1 := by exact_mod_cast hc
  have h5 := mul_le_mul_of_nonneg_right h4 t0
  linarith

end Last

end state

/-! ## Along the run -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l : Fin w.1.n} {s t₀ t t₁ T : ℕ}

/-- **The account together with `Home` and `Nest`**, along every run after an `Entry`, for every odd `n ≥ 9` and three or four colours, as long as the run has not been over or in the final phase **before** the time `t`. -/
theorem account_plus (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (Sides w.1.col (plc r α c t) (tgt r α c t) l ρ ∧ ∃ V P q k, Acct w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k (fun _ => False) ∧ Home (plc r α c t) (tgt r α c t) l ρ V P ∧ Nest (plc r α c t) l P)) := by
  obtain ⟨e, H⟩ := SevenOddLarge.account_sides hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three (c3.elim (fun h => h.ge) fun h => (by norm_num : 3 ≤ 4).trans h.ge)
  have hn : 5 ≤ n := le_trans (by norm_num) h9
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  refine ⟨e, fun t ht => ⟨(H t ht).1, ?_⟩⟩
  suffices h : (∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)) ∨
      ∃ V P q k, Acct col (plc r α c t) (tgt r α c t) e l ρ V P q k (fun _ => False) ∧ Home (plc r α c t) (tgt r α c t) l ρ V P ∧ Nest (plc r α c t) l P by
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
    exact ⟨ρ, ∅, l, 0, .start C hx1 hx2 d1 df fun _ h => h, fun _ => .inr fun j j1 _ => (df j j1).1, fun c hc => absurd hc (Finset.notMem_empty _)⟩
  | succ t ht ih =>
    rcases ih with ⟨u, u1, u2, h⟩ | ⟨V, P, q, k, I, D, N⟩
    · exact .inl ⟨u, u1, by omega, h⟩
    have C := (H t ht).1
    have C' := (H (t + 1) (by omega)).1
    by_cases hW : ∃ h, WaitAt n (Finset.univ.image (plc r α c t)) h
    · exact .inl ⟨t, ht, by omega, .inl (.inr (.inl (I.settled C c3 hW)))⟩
    rcases event hδ hr hn h2 (sy t (hs.trans ht)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
    · right
      rw [h1] at C' ⊢
      exact ⟨V, P, q, k, I.move C h3 C', D.move I C h3, N.move C C' I.nl⟩
    · rw [h3]
      exact (look_plus I D N C c3 h9 hW h1 h4 hT).imp_left fun h => ⟨t, ht, by omega, .inr h⟩

/-- **Item (1): the first `LastPhase` after `Dropped`**, for every odd `n ≥ 9` and three or four colours: whatever pattern `M` of all followers but `i` is seen, `M = V - 1/2` for the level `V` of the account, and the state is `Last`. -/
theorem first_rows (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ e V P k, Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ (ρ - 1 / 10 ≤ V ∧ V ≤ ρ) ∧
      ∀ i M, Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) M → M = V - 1 / 2 ∧ Last w.1.col (plc r α c t) (tgt r α c t) e l i ρ V P k := by
  obtain ⟨e, H⟩ := account_plus hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨C, h⟩ := H t ht
  obtain ⟨S, V, P, q, k, I, D, N⟩ := h.resolve_left fun ⟨u, u1, u2, h⟩ => h.elim (hF u u1 u2).1 (hF u u1 u2).2
  exact ⟨e, V, P, k, C, ⟨I.lv, I.top C⟩, fun i M hP => last_rows34 I S D N C c3 h9 hL.1 hP⟩

/-- **The state reached from `site_ends` when the run has not ended**: the leader has the last rank, `a` is on its row for `V` or lower with a target below the row, and one more follower `b` neither rests on its row nor is still at the level. -/
def TwoOff (r : SepERun (axesAt δ) program w.1 w.junk) (α c V : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  rr w.1.col l = (palette w.1.col).card ∧ ∃ a b, a ≠ l ∧ b ≠ l ∧ a ≠ b ∧ ((plc r α c t a).2 ≤ rowOf w.1.col V a ∧ (tgt r α c t a).2 < rowOf w.1.col V a) ∧ ¬ Dn w.1.col (plc r α c t) (tgt r α c t) V b ∧ (tgt r α c t b).2 < V

/-- **From the rows of the state to the end**, for three colours or more and `n ≥ 7`, without an account: within `7 + SevenOddRank.time n (δ / α)` epochs the run is over or all robots rest, at a height within `1/8` of the row, or the state at `t` is `TwoOff` for the level `V`. -/
theorem site_ends {e : Fin w.1.n ≃ Fin w.1.n} {i : Fin w.1.n} {V : ℝ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h7 : 7 ≤ w.1.n) (c3 : 3 ≤ (palette w.1.col).card)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t) (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (v1 : ρ - 1 / 10 ≤ V) (v2 : V ≤ ρ)
    (S : Site w.1.col (plc r α c t) (tgt r α c t) l i V) (Q : Cheap w.1.col (plc r α c t) (tgt r α c t) e l i V) :
    (∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T) ∨ TwoOff r α c V l t := by
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := C.h2
  have hn : 5 ≤ w.1.n := C.hn
  obtain ⟨e₀, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hEn.framed
  have hFr := p2_frame δ hδ _ r hr hn h2 α c s hEn.framed t hs
  have hl' : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t hs) hl
  have going : ∀ {v T}, ¬ Soon r α c (v * α) t T → SevenOddHeld.Going r α c v e l (fun j => j ≠ l) t T := fun hno => by
    obtain ⟨e', G⟩ := SevenOddSeveral.going_of hδ hr ho hn h2 hFr hl' hno
    have C' := G.fix le_rfl
    obtain rfl : e = e' := Equiv.ext fun j => Fin.ext (by
      by_cases hj : j = l
      · rw [hj]; exact_mod_cast (lead_col C).trans (lead_col C').symm
      · have h := (col_at C.hc (C.inn hj)).symm.trans (col_at C'.hc (C'.inn hj))
        exact_mod_cast (by linarith : ((e j : ℕ) : ℝ) = ((e' j : ℕ) : ℝ)))
    exact G
  have tm := SevenOddLeftLast.time_sink h7 (δ / α)
  -- a low follower `a`, and no other follower off its row
  have alone : ∀ a, a ≠ l → (plc r α c t a).2 ≤ rowOf w.1.col V a → (tgt r α c t a).2 < rowOf w.1.col V a → (∀ j, j ≠ l → j ≠ a → Dn w.1.col (plc r α c t) (tgt r α c t) V j ∨ V ≤ (tgt r α c t j).2) →
      ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := fun a a1 a2 a3 a4 => by
    have J := S.sk C c3 (P' := ∅) a1 a2 a3 (fun j hj => absurd hj (Finset.notMem_empty _)) (fun j j1 j2 _ => a4 j j1 j2) (by rw [Finset.sum_empty]; norm_num)
    have F := few_of (P := ∅) C (by rw [Finset.card_empty]; omega)
    rw [Finset.sum_empty] at J F
    rw [add_zero] at J
    refine ⟨V, ⟨v1, by linarith⟩, fun T hE => ?_⟩
    by_contra hno
    exact SevenOddLeftLast.sunk_end' hno (going hno) h7 (by omega) J F (epochs_fewer hE (Nat.le_add_left _ _))
  by_cases hA : ∃ a, a ≠ l ∧ a ≠ i ∧ (tgt r α c t a).2 < rowOf w.1.col V a
  · obtain ⟨a, a1, a2, a3, P', mem, p1, p2⟩ := Q hA
    have a4 := S.lo a a1 a2
    by_cases hb : ∃ b, b ∈ P'
    swap
    · left
      push Not at hb
      exact alone a a1 a4 a3 fun j j1 j2 => by_contra fun h => hb j ((mem j).2 ⟨j1, j2, h⟩)
    by_cases h3 : rr w.1.col l < (palette w.1.col).card
    · left
      have J := S.sk C c3 a1 a4 a3 (fun j hj => ((mem j).1 hj).1) (fun j j1 j2 j3 => by_contra fun h => j3 ((mem j).2 ⟨j1, j2, h⟩)) p1
      have F := few_of C p2
      have e0 := J.e0
      refine ⟨V + ∑ j ∈ P', wt w.1.n (palette w.1.col).card e j, ⟨by linarith, by linarith⟩, fun T hE => ?_⟩
      by_contra hno
      exact SevenOddSink.sk_soon hno (going hno) (by omega) F (.inl h3) J (epochs_fewer hE (tm.trans (Nat.le_add_left _ _)))
    · right
      obtain ⟨b, hb⟩ := hb
      obtain ⟨b1, b2, b3⟩ := (mem b).1 hb
      push Not at b3
      exact ⟨(le_antisymm (rk_le (palette w.1.col) (w.1.col l)) (not_lt.1 h3)), a, b, a1, b1, b2.symm, ⟨a4, a3⟩, b3⟩
  left
  push Not at hA
  have hd : ∀ j, j ≠ l → j ≠ i → Dn w.1.col (plc r α c t) (tgt r α c t) V j := fun j j1 j2 => S.dn_of C j1 (S.lo j j1 j2) (hA j j1 j2)
  have above : (SevenOddLeftLast.Up w.1.col (plc r α c t) (tgt r α c t) e l i V V ∨ SevenOddLeftLast.Exit w.1.col (plc r α c t) (tgt r α c t) e l V V) →
      ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := fun h => by
    refine ⟨V, ⟨v1, by linarith⟩, fun T hE => ?_⟩
    by_contra hno
    rcases h with U | X
    · exact SevenOddLeftLast.up_end hno (going hno) (.inr ⟨h7, rfl⟩) (by omega) ⟨le_rfl, by linarith⟩ U hE
    · exact SevenOddLeftLast.exit_end hno (going hno) (.inr ⟨h7, rfl⟩) (by omega) ⟨le_rfl, by linarith⟩ X (epochs_fewer hE (by omega))
  by_cases hi : i ≠ l ∧ ¬ Dn w.1.col (plc r α c t) (tgt r α c t) V i
  · obtain ⟨c1, c2⟩ := hi
    by_cases c4 : (plc r α c t i).2 ≤ rowOf w.1.col V i
    · exact alone i c1 c4 (not_le.1 fun h => c2 (S.dn_of C c1 c4 h)) fun j j1 j2 => .inl (hd j j1 j2)
    by_cases c5 : (tgt r α c t i).2 < V
    · exact above (.inl ⟨c1, S.bnd C, S.ldr C, not_le.1 c4, c5, .inl ⟨rfl, hd⟩⟩)
    refine ⟨V, ⟨v1, by linarith⟩, fun T hE => ?_⟩
    by_contra hno
    have G := going hno
    obtain ⟨p, -, p1, p2, -⟩ := SevenOddLarge.others C (by omega) i i
    obtain ⟨g, -, q1, q2, -, -, -, hne, -⟩ := SevenOddLarge.others C (by omega) i p
    have crew : SevenOddHeld.Three3 w.1.col l (fun j => j ≠ l ∧ j ≠ i) := by
      refine ⟨fun _ h => h.1, fun f g => ?_, p, g, ⟨p1, p2⟩, ⟨q1, q2⟩, hne.symm⟩
      have : (({l, i, f, g} : Finset (Fin w.1.n))).card < (Finset.univ : Finset (Fin w.1.n)).card := lt_of_le_of_lt Finset.card_le_four (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact ⟨j, ⟨hj.1, hj.2.1⟩, hj.2.2⟩
    have G' : SevenOddHeld.Going r α c V e l (fun j => j ≠ l ∧ j ≠ i) t T := ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, crew, G.goes⟩
    exact G'.short (S.home_in C c3 hd c1 (not_lt.1 c5)) (epochs_fewer hE (by omega))
  have hall : ∀ j, j ≠ l → Dn w.1.col (plc r α c t) (tgt r α c t) V j := fun j j1 => by
    by_cases hj : j = i
    · subst hj; by_contra h; exact hi ⟨j1, h⟩
    · exact hd j j1 hj
  exact above (.inr (.inr (.inl ⟨rfl, S.bnd C, S.ldr C, hall⟩)))

/-- **From the state `Last` to the end**, the level `V` given: within `7 + SevenOddRank.time n (δ / α)` epochs the run is over or all robots rest, at a height within `1/8` of the row, or the state at `t` is `TwoOff` **for this `V`**. -/
theorem last_ends_of34 {e : Fin w.1.n ≃ Fin w.1.n} {i : Fin w.1.n} {V : ℝ} {P : Finset (Fin w.1.n)} {k : ℕ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (ht : t₀ ≤ t) (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (v1 : ρ - 1 / 10 ≤ V) (v2 : V ≤ ρ)
    (S : Last w.1.col (plc r α c t) (tgt r α c t) e l i ρ V P k) :
    (∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T) ∨ TwoOff r α c V l t :=
  site_ends hδ hr ho (le_trans (by norm_num) h9) (by omega) hEn hl (hs.trans ht) C v1 v2 S.site (S.choose C c3 h9)

/-- `last_ends_of34` for exactly three colours, in the form that the files on three colours use. -/
theorem last_ends_of {e : Fin w.1.n ≃ Fin w.1.n} {i : Fin w.1.n} {V : ℝ} {P : Finset (Fin w.1.n)} {k : ℕ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (ht : t₀ ≤ t) (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (v1 : ρ - 1 / 10 ≤ V) (v2 : V ≤ ρ)
    (S : Last w.1.col (plc r α c t) (tgt r α c t) e l i ρ V P k) :
    (∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T) ∨ TwoOff r α c V l t :=
  last_ends_of34 hδ hr ho h9 (.inl c3) hEn hl hs ht C v1 v2 S

/-- **Item (2): from the first `LastPhase` to the end**, for every odd `n ≥ 9` and three or four colours: within `7 + SevenOddRank.time n (δ / α)` epochs the run is over or all robots rest, at a height within `1/8` of the row, or the state at `t` is `TwoOff`. -/
theorem last_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l) :
    (∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T) ∨ ∃ V, (ρ - 1 / 10 ≤ V ∧ V ≤ ρ) ∧ TwoOff r α c V l t := by
  obtain ⟨e, V, P, k, C, ⟨v1, v2⟩, H⟩ := first_rows hδ hr ho h9 c3 hEn hl hs hD ht hF hL
  obtain ⟨-, i, M, hP⟩ := hL
  exact (last_ends_of34 hδ hr ho h9 c3 hEn hl hs ht C v1 v2 (H i M hP).2).imp_right fun h => ⟨V, ⟨v1, v2⟩, h⟩

/-! ## In the shape of `LooseDrain` -/

/-- The number of epochs in the size of the start. -/
theorem time_le (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) : 7 + SevenOddRank.time w.1.n (δ / α) ≤ (48 * w.1.n + 88) * epochs δ w.1 := by
  have hd : 0 < δ / α := div_pos hδ hα
  have h := SevenOddEqual.time_le (w := w) hδ hα hn hsp
  generalize δ / α = d at hd h ⊢
  have h2 : ⌊5 / 4 / d⌋₊ ≤ ⌊3 / 2 / d⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hd.le)
  unfold SevenOddEqual.time SevenOddEqual.Nn SevenOddEqual.top at h
  unfold SevenOddRank.time SevenOddRank.top SevenOddShort.cap
  generalize ⌊5 / 4 / d⌋₊ = A at h2 ⊢
  generalize ⌊3 / 2 / d⌋₊ = F at h h2
  generalize epochs δ w.1 = N at h ⊢
  generalize w.1.n = n at h ⊢
  have h3 : n * (A + 4) ≤ 6 * N := (Nat.mul_le_mul_left n (by omega : A + 4 ≤ F + 4)).trans (by omega)
  have h4 : 1 ≤ N := by omega
  have h5 : n * ((n + 1) * (A + 4)) ≤ (n + 1) * (6 * N) := by
    calc n * ((n + 1) * (A + 4)) = (n + 1) * (n * (A + 4)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  calc 7 + (4 + 2 * (n * (A + 4) + 1) + 8 * (n * ((n + 1) * (A + 4)) + 1)) ≤ 7 + (4 + 2 * (6 * N + 1) + 8 * ((n + 1) * (6 * N) + 1)) := by omega
    _ = 21 + (48 * n + 60) * N := by ring
    _ ≤ 28 * N + (48 * n + 60) * N := by omega
    _ = (48 * n + 88) * N := by ring

/-- **From `Held` to the end or to the open state**, for every fixed odd `n ≥ 9` and three or four colours; the constant is `12 k ^ 2 n + 48 n + 88` for `k` colours. -/
theorem held_ends34 (n : ℕ) (ho : Odd n) (h9 : 9 ≤ n) (k : ℕ) (hk : k = 3 ∨ k = 4) : ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = n → (palette w.1.col).card = k →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l → ∀ T, r.EpochsBetween ((12 * k ^ 2 * n + (48 * n + 88)) * epochs δ w.1) t₁ T →
      (∃ Y, Soon r α c Y s T) ∨ ∃ t₀ u V, (s ≤ t₀ ∧ Dropped r α c ρ t₀) ∧ (t₀ ≤ u ∧ u ≤ T) ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l ∧
        (ρ - 1 / 10 ≤ V ∧ V ≤ ρ) ∧ TwoOff r α c V l u := by
  intro δ hδ w hn hc r hr α c ρ s t₁ l hEn hH T hT
  subst hn
  subst hc
  have c3 := hk
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  rw [add_mul] at hT
  obtain ⟨m, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  have hn : 5 ≤ w.1.n := le_trans (by norm_num) h9
  have hE := epochs_earlier h2 (epochs_fewer e1 (SevenOddCount.stepsM_le hδ hEn.framed.1 hn hEn.size _ (by omega)))
  rcases SevenOddCount.drop_last34 hδ hr ho h9 c3 hEn hH.lead h1 hD hE with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h3, h4⟩
  · exact .inl ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  rcases last_ends hδ hr ho h9 c3 hEn hH.lead h1 hD u1 h3 h4 with ⟨v, -, h⟩ | ⟨V, hV, h⟩
  · obtain ⟨u', g1, g2, g3⟩ := h T (epochs_earlier u2 (epochs_fewer e2 (time_le hδ hEn.framed.1 hn hEn.size)))
    exact .inl ⟨_, u', (h1.trans u1).trans g1, g2, g3⟩
  · exact .inr ⟨t₀, u, V, ⟨h1, hD⟩, ⟨u1, u2.trans l2⟩, h3, h4, hV, h⟩

/-- `held_ends34` for exactly three colours, in the form that the files on three colours use. -/
theorem held_ends (n : ℕ) (ho : Odd n) (h9 : 9 ≤ n) : ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = n → (palette w.1.col).card = 3 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l → ∀ T, r.EpochsBetween ((156 * n + 88) * epochs δ w.1) t₁ T →
      (∃ Y, Soon r α c Y s T) ∨ ∃ t₀ u V, (s ≤ t₀ ∧ Dropped r α c ρ t₀) ∧ (t₀ ≤ u ∧ u ≤ T) ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l ∧
        (ρ - 1 / 10 ≤ V ∧ V ≤ ρ) ∧ TwoOff r α c V l u :=
  fun δ hδ w hn c3 r hr α c ρ s t₁ l hEn hH T hT => held_ends34 n ho h9 3 (.inl rfl) δ hδ w hn c3 r hr α c ρ s t₁ l hEn hH T (by rw [show 12 * 3 ^ 2 * n + (48 * n + 88) = 156 * n + 88 by ring]; exact hT)

/-- **Item (3), in part: `SevenOddDrain.LooseDrain` for every fixed odd `n ≥ 9` and three or four colours, if the leader does not have the last rank.**  The last two hypotheses of `LooseDrain` are not needed; the constant depends on `n`. -/
theorem drain_nine (n : ℕ) (ho : Odd n) (h9 : 9 ≤ n) : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = n → ((palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l → rr w.1.col l < (palette w.1.col).card →
      ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T :=
  ⟨240 * n + 88, fun δ hδ w hn c3 r hr α c ρ s t₁ l hEn hH h3 T hT =>
    (held_ends34 n ho h9 _ c3 δ hδ w hn rfl r hr α c ρ s t₁ l hEn hH T (epochs_fewer hT (Nat.mul_le_mul_right _ (by rcases c3 with h | h <;> rw [h] <;> omega)))).resolve_right fun ⟨_, _, _, _, _, _, _, _, h, _⟩ => h3.ne h⟩

end run

end SevenOddFinal

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
