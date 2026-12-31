module

public import MobilityMatters.Survey.Separation.Async.SevenOddPerSize
public import MobilityMatters.Survey.Separation.Async.SevenOddFifteen

/-!
# Seventh revision, odd teams of nine or more, four colours: every run ends, and all teams of nine robots are solved

Hub task 7614, after task 7612 (`SevenOddPerSize.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.  The prices, the ledger, the list of teams and the numbers of epochs are ours and are not in the paper.

* **Item (1), nine robots and exactly four colours** (`fourColours_nine`): `SevenOddPerSize.PerSizeEnds 9 4`, a leader of any rank, no hypothesis on the state.  The constant is `2248`.
* **Item (2), nine robots, every team** (`fourColours_drain_nine`, `fourColours_solved_nine`): `PerSizeDrainAt 9`, and every admitted run of nine robots separates, from every start and for every number of colours.
* **Item (3), exactly four colours, every fixed odd `n ≥ 11`** (`fourColours_odd`): `PerSizeEnds n 4` with the constant `480 n + 176`.  The end for five colours or more is proved in `SevenOddFiveEnds` (`five_ends`, `five_solved`; hub task 7629).  `FourColoursLeft` is the list of the odd teams that are left, and `fourColours_solved` says that every other odd team is solved.

## Why

The proof for three colours is `SevenOddCount`, `SevenOddLarge`, `SevenOddFinal`, `SevenOddTwoOff`, `SevenOddRank`, `SevenOddThirteen`, `SevenOddFifteen`.  Task 7614 has generalised these files in place.  Here is what the prices of four colours have to give.

*The followers that can be paid.*  If the paid followers are nested (`SevenOddFinal.Nest`), at least four are not paid (`SevenOddCount.dear4`), for every odd `n ≥ 9`.  By the least prices alone this is false for `n = 9`: the six cheapest followers cost `.0900` (floating point).

*What a wrong call costs* (`SevenOddTwoOff.call_steps`).  A call for the rank `k` lowers the level by the prices of the ranks `2`, ..., `k` together, if the leader then turns to another follower or to the first rank.

*Nine robots.*  At most one follower was called to the third or to the last row (`far_two`).  So one of the two followers of the first rank has its target above `V - 7/2` (`fourColours_top`).  Besides any robot an unpaid follower is before the last rank (`rest4`).  These are the two facts that `SevenOddTwoOff.two_ends_of34` asks for.

*Eleven robots or more.*  Any four robots leave an unpaid follower (`fourColours_spare`).  By `Nest` the unpaid ones, if they were at most four, would be the two in the outermost columns, one in the next column and one more (`fourColours_cover`), and all others cost more than `1/10` (`SevenOddCount.inner5`).  This is `SevenOddFifteen.SpareFour`, and
`SevenOddFifteen.odd_ends_of` ends the run, also if the level sinks once to `V - 7/2` in the final phase.

*Five colours or more, what is missing.*  The least prices are not enough, also with `Nest`: for `n = 11` and five colours eight of ten nested followers cost `.0968`, and for `n = 15` and seven colours all followers together cost `.0869` (floating point, not in Lean).  So the account of `SevenOddCount` has no pin there.
The states that are left are those in which three or fewer followers are unpaid by the least prices.  Until the first `LastPhase` the level is known without prices for every number of colours (`SevenOddLevelLost.lean`, hub task 7619); the end after it for five colours or more is proved in `SevenOddFiveEnds` (`five_ends`, `five_solved`), without this price account.

## Status

`Fix`: as in `SevenOddHeld` (odd `n ≥ 5`, two colours, each used twice, the leader and the columns).  `four`: exactly four colours.  `nested`: `P` is a set of followers with `Nest`.  `last`: the leader has the last rank.  `Run`: `0 < δ`, an admitted run, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with
`Dropped` for the row `ρ`.  `First`: `t ≥ t₀`, `LastPhase` at `t`, and the run neither over nor in `LastPhase` between `t₀` and `t`.

| statement | status | hypotheses |
|---|---|---|
| `pair_eq` | PROVED | `Fix`, `four`, the distance `d` of the column |
| `pair_le` | PROVED; used by nothing in the library | `Fix`, `four`, a follower, `k = 3` or `4` |
| `nine4` | PROVED | `n = 9` |
| `far_two` | PROVED | `Fix`, `four`, `n = 9`, `nested`, `F` at least the least price on `P`, and at least the prices of the ranks `2` and `3` for two followers of `P` |
| `rest4` | PROVED | `Fix`, `four`, `n = 9`, `last`, `nested`, least prices of `P` together at most `1/10` |
| `fourColours_top` | PROVED | `SevenOddFinal.Last`, `Fix`, `four`, `n = 9`, `nested`, the ledger `Fee` with no call pending, `last` |
| `fourColours_cover` | PROVED | `Fix`, `n = 2 h + 1`, `2 ≤ h`, `nested`, all followers but at most four robots are in `P`; any number of colours |
| `fourColours_spare` | PROVED | `Fix`, `four`, `n ≥ 11`, `nested`, least prices of `P` together at most `1/10`, at most four robots left out |
| `fourColours_nine_ends` | PROVED | `Run`, `First`, `four`, `n = 9` |
| `fourColours_nine` (item (1)) | PROVED | none |
| `fourColours_odd` (item (3), four colours) | PROVED | odd `n ≥ 11` |
| `fourColours_three` | PROVED, from `SevenOddFifteen.drain_all` | odd `n ≥ 9` |
| `fourColours_ends` | PROVED | odd `n ≥ 9`, three or four colours |
| `fourColours_mono` | PROVED | `K ≤ K'`, the team is solved with `K` |
| `fourColours_drain_nine` (item (2)) | PROVED | none |
| `FourColoursLeft` | DEFINED | |
| `fourColours_solved` | PROVED | odd `n`; a team of `n` robots that is not `FourColoursLeft` |
| `fourColours_solved_nine` (item (2)) | PROVED | none |
| `fourColours_row` | PROVED (CONDITIONAL: even teams and the odd teams `FourColoursLeft` are solved, `δ = 1`) | none other |
| five colours or more, odd `n ≥ 11`, start not in a frame (hub tasks 7620, 7629) | PROVED in `SevenOddFiveEnds`: `five_solved` | |
| two colours, odd `n ≥ 11`, start not in a frame | not here: `SevenOddElevenOne.elevenOne_per_size` for `n ≤ 29`, `SevenOddHomecoming.lean` for `n = 31` and for a part of the teams with `n ≥ 33`; OPEN for the others.  `FourColoursLeft` does not use these results | see there |

Limits.  "All robots rest" (`Soon`) is said of one moment; the separation itself is the goal of the model.  The constants depend on `n`; `SevenOddDrain.LooseDrain` asks for one constant for all `n`.  No search was run.
Import closure: 182 modules of this library with this file (limit 185).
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

namespace SevenOddFourColours

open SevenSpanOdd (same_col col_at)
open SevenSpanMid (rr)
open SevenOddHeld (Fix)
open SevenOddSink (wt wt_pos wt_eq)
open SevenOddTwo (cost)
open SevenOddWrongCalls (LastPhase)
open SevenOddCount (lead_col sum_sides cost_mid least4 wt_least tau4 cover total4 least4_le inner4 inner5 dear4)
open SevenOddFinal (Nest Last dist at_col)
open SevenOddTwoOff (Fee low_paid prs_eq call_steps)
open SevenOddPerSize (PerSizeEnds PerSizeDrainAt PerSizeSolved PerSizeLeft)

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a b c : Fin n} {p : ℝ × ℝ} {V t u : ℝ} {k k' κ d : ℕ} {P : Finset (Fin n)}

/-! ## Two followers called to the third or the last row, nine robots -/

/-- The prices of the ranks `2` and `3` together, `d` columns from the middle, four colours. -/
def pair4 (n d : ℕ) : ℝ := 2 / 3 * (Real.sin (Real.pi / ((n : ℝ) * (4 : ℕ)) / 2) * (Real.cos ((4 * d - 3 / 2) * (Real.pi / ((n : ℝ) * (4 : ℕ)))) + Real.cos ((4 * d - 5 / 2) * (Real.pi / ((n : ℝ) * (4 : ℕ))))))

theorem pair_eq (C : Fix col x y e l) (c4 : (palette col).card = 4) (hd : |(x j).1| = d) :
    cost n (palette col).card (x j).1 2 + cost n (palette col).card (x j).1 3 = pair4 n d := by
  have n0 : 0 < n := by have := C.hn; omega
  rw [c4, cost_mid (by norm_num) n0 hd, cost_mid (by norm_num) n0 hd]
  unfold pair4
  rw [show (((4 : ℕ) : ℝ) * ((d : ℝ) - 1) + ((2 : ℕ) : ℝ) - 1 / 2) = 4 * d - 5 / 2 by push_cast; ring, show (((4 : ℕ) : ℝ) * ((d : ℝ) - 1) + ((3 : ℕ) : ℝ) - 1 / 2) = 4 * d - 3 / 2 by push_cast; ring]
  ring

/-- **A call to the third row or to the last one costs at least the prices of the ranks `2` and `3`** (with `call_steps`), four colours. -/
theorem pair_le (C : Fix col x y e l) (c4 : (palette col).card = 4) (hj : j ≠ l) (k3 : 3 ≤ k) (k4 : k ≤ 4) :
    cost n (palette col).card (x j).1 2 + cost n (palette col).card (x j).1 3 ≤ ∑ r ∈ Finset.range (k - 1), cost n (palette col).card (x j).1 (r + 2) := by
  have h4 := SevenOddTwo.cost_pos C.ho (C.onc hj) (C.fol hj) (k := 4) (κ := (palette col).card) (by norm_num) c4.ge
  obtain rfl | rfl : k = 3 ∨ k = 4 := by omega
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show 3 - 1 = 2 from rfl]; exact le_rfl
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show 4 - 1 = 3 from rfl]; linarith

/-- The numbers for nine robots: the least prices, and the prices of the ranks `2` and `3` together. -/
theorem nine4 (h9 : n = 9) : (0.0276 ≤ least4 n 1 ∧ 0.0228 ≤ least4 n 2) ∧ 0.0571 ≤ pair4 n 1 ∧ 0.05 ≤ pair4 n 2 ∧ 0.0359 ≤ pair4 n 3 := by
  obtain ⟨t0, t1, ht⟩ := tau4 h9.ge
  have n9 : (n : ℝ) = 9 := by exact_mod_cast h9
  unfold least4 pair4
  generalize Real.pi / ((n : ℝ) * (4 : ℕ)) = t at *
  rw [n9] at ht
  have t2 : 0.08726 ≤ t := by linarith [Real.pi_gt_d4]
  have s2 := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
  have s3 : 0.0436 ≤ Real.sin (t / 2) := by
    have : (t / 2) ^ 3 ≤ 0.0001 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ t / 2) (by linarith : t / 2 ≤ 0.0437) 3
      exact this.trans (by norm_num)
    linarith
  have cb : ∀ z w c : ℝ, 0 ≤ z → z ≤ w → c ≤ 1 - w ^ 2 / 2 → c ≤ Real.cos z := fun z w c z0 z1 h => by
    have := Real.one_sub_sq_div_two_le_cos (x := z)
    nlinarith
  have mk : ∀ z c : ℝ, 0 ≤ c → c ≤ z → 0.0436 * c ≤ Real.sin (t / 2) * z := fun z c c0 h => mul_le_mul s3 h c0 (by linarith)
  have c1 : 0.953 ≤ Real.cos ((4 * ((1 : ℕ) : ℝ) - 1 / 2) * t) := cb _ 0.30545 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  have c2 : 0.7857 ≤ Real.cos ((4 * ((2 : ℕ) : ℝ) - 1 / 2) * t) := cb _ 0.65453 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  have a1 : 0.976 + 0.991 ≤ Real.cos ((4 * ((1 : ℕ) : ℝ) - 3 / 2) * t) + Real.cos ((4 * ((1 : ℕ) : ℝ) - 5 / 2) * t) :=
    add_le_add (cb _ 0.21818 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)) (cb _ 0.13091 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num))
  have a2 : 0.839 + 0.8848 ≤ Real.cos ((4 * ((2 : ℕ) : ℝ) - 3 / 2) * t) + Real.cos ((4 * ((2 : ℕ) : ℝ) - 5 / 2) * t) :=
    add_le_add (cb _ 0.56726 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)) (cb _ 0.47999 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num))
  have a3 : 0.58 + 0.6562 ≤ Real.cos ((4 * ((3 : ℕ) : ℝ) - 3 / 2) * t) + Real.cos ((4 * ((3 : ℕ) : ℝ) - 5 / 2) * t) :=
    add_le_add (cb _ 0.91634 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)) (cb _ 0.82907 _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num))
  have m1 := mk _ _ (by norm_num) c1
  have m2 := mk _ _ (by norm_num) c2
  have m3 := mk _ _ (by norm_num) a1
  have m4 := mk _ _ (by norm_num) a2
  have m5 := mk _ _ (by norm_num) a3
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

/-- **Nine robots, four colours: at most one follower was called to the third or to the last row.**  `F j` is what the calls of `j` have cost: at least the least price for each paid follower, and for `a` and `b` the prices of the ranks `2` and `3`.  If the
paid followers are nested, all calls together cost more than `1/10`. -/
theorem far_two (C : Fix col x y e l) (c4 : (palette col).card = 4) (h9 : n = 9) (N : Nest x l P) (hl : l ∉ P) {F : Fin n → ℝ} (hF : ∀ j ∈ P, wt n (palette col).card e j ≤ F j)
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) (fa : cost n (palette col).card (x a).1 2 + cost n (palette col).card (x a).1 3 ≤ F a)
    (fb : cost n (palette col).card (x b).1 2 + cost n (palette col).card (x b).1 3 ≤ F b) : 1 / 10 < ∑ j ∈ P, F j := by
  have ne : ∀ {j}, j ∈ P → j ≠ l := fun hj h => hl (h ▸ hj)
  have pos : ∀ j ∈ P, 0 ≤ F j := fun j hj => (wt_pos C (ne hj)).le.trans (hF j hj)
  obtain ⟨⟨w1, w2⟩, p1, p2, p3⟩ := nine4 h9
  -- `b` is not nearer than `a`
  wlog hle : |(x a).1| ≤ |(x b).1| generalizing a b
  · exact this hb ha hab.symm fb fa (not_le.1 hle).le
  obtain ⟨da, a1, a2, -, a4⟩ := dist C (ne ha)
  obtain ⟨db, b1, b2, -, b4⟩ := dist C (ne hb)
  rw [pair_eq C c4 a4] at fa
  rw [pair_eq C c4 b4] at fb
  have dab : da ≤ db := by rw [a4, b4] at hle; exact_mod_cast hle
  have low : ∀ {j : Fin n} {d : ℕ}, j ∈ P → |(x j).1| = d → least4 n d ≤ F j := fun hj hd => (wt_least C c4 (ne hj) hd).symm.le.trans (hF _ hj)
  have sub : ∀ Q : Finset (Fin n), Q ⊆ P → ∑ j ∈ Q, F j ≤ ∑ j ∈ P, F j := fun Q hQ => Finset.sum_le_sum_of_subset_of_nonneg hQ fun j hj _ => pos j hj
  have dne : ∀ {f g : Fin n} {d d' : ℕ}, |(x f).1| = d → |(x g).1| = d' → d ≠ d' → f ≠ g := fun h1 h2 h3 h => h3 (by rw [h, h2] at h1; exact_mod_cast h1.symm)
  obtain ⟨s, s', s1, s1', ss, es, es'⟩ := at_col C (d := 1) le_rfl (by omega)
  obtain ⟨r, r', r1, r1', rr, er, er'⟩ := at_col C (d := 2) (by norm_num) (by omega)
  have two := sub {a, b} (by simp [Finset.insert_subset_iff, ha, hb])
  rw [Finset.sum_pair hab] at two
  have hdb : db = 1 ∨ db = 2 ∨ db = 3 ∨ db = 4 := by omega
  rcases hdb with rfl | rfl | rfl | rfl
  · obtain rfl : da = 1 := by omega
    linarith
  · obtain rfl | rfl : da = 1 ∨ da = 2 := by omega
    · linarith
    have h1 : ∃ g ∈ P, |(x g).1| = (1 : ℕ) := (N b hb s s' s1 s1' ss (by rw [es, b4]; norm_num) (by rw [es', b4]; norm_num)).elim (fun h => ⟨s, h, es⟩) fun h => ⟨s', h, es'⟩
    obtain ⟨g, g1, g2⟩ := h1
    have h3 := sub {g, a, b} (by simp [Finset.insert_subset_iff, ha, hb, g1])
    rw [Finset.sum_insert (by simp [dne g2 a4 (by norm_num), dne g2 b4 (by norm_num)]), Finset.sum_pair hab] at h3
    linarith [low g1 g2]
  · have nst : ∀ f g : Fin n, f ≠ l → g ≠ l → f ≠ g → (|(x f).1| = (1 : ℕ) ∨ |(x f).1| = (2 : ℕ)) → (|(x g).1| = (1 : ℕ) ∨ |(x g).1| = (2 : ℕ)) → f ∈ P ∨ g ∈ P := fun f g f1 g1 h f2 g2 =>
      N b hb f g f1 g1 h (by rw [b4]; rcases f2 with h | h <;> rw [h] <;> norm_num) (by rw [b4]; rcases g2 with h | h <;> rw [h] <;> norm_num)
    have three : ∀ f g g' : Fin n, f ∈ P → g ∈ P → g' ∈ P → f ≠ g → f ≠ g' → g ≠ g' → |(x f).1| = (1 : ℕ) → (|(x g).1| = (1 : ℕ) ∨ |(x g).1| = (2 : ℕ)) → |(x g').1| = (2 : ℕ) → 1 / 10 < ∑ j ∈ P, F j :=
      fun f g g' f1 g1 g1' n1 n2 n3 f2 g2 g2' => by
        have h3 := sub {f, g, g', b} (by simp [Finset.insert_subset_iff, hb, f1, g1, g1'])
        have gb : g ≠ b := g2.elim (fun h => dne h b4 (by norm_num)) fun h => dne h b4 (by norm_num)
        rw [Finset.sum_insert (by simp [n1, n2, dne f2 b4 (by norm_num)]), Finset.sum_insert (by simp [n3, gb]), Finset.sum_pair (dne g2' b4 (by norm_num))] at h3
        have : 0.0228 ≤ F g := g2.elim (fun h => by linarith [low g1 h]) fun h => by linarith [low g1 h]
        linarith [low f1 f2, low g1' g2']
    have sr : ∀ {f g : Fin n}, |(x f).1| = (1 : ℕ) → |(x g).1| = (2 : ℕ) → f ≠ g := fun h1 h2 => dne h1 h2 (by norm_num)
    by_cases hs : s ∈ P
    · by_cases hs' : s' ∈ P
      · rcases nst r r' r1 r1' rr (.inr er) (.inr er') with h | h
        · exact three s s' r hs hs' h ss (sr es er) (sr es' er) es (.inl es') er
        · exact three s s' r' hs hs' h ss (sr es er') (sr es' er') es (.inl es') er'
      · have h1 := (nst s' r s1' r1 (sr es' er) (.inl es') (.inr er)).resolve_left hs'
        have h2 := (nst s' r' s1' r1' (sr es' er') (.inl es') (.inr er')).resolve_left hs'
        exact three s r r' hs h1 h2 (sr es er) (sr es er') rr es (.inr er) er'
    · have h0 := (nst s s' s1 s1' ss (.inl es) (.inl es')).resolve_left hs
      have h1 := (nst s r s1 r1 (sr es er) (.inl es) (.inr er)).resolve_left hs
      have h2 := (nst s r' s1 r1' (sr es er') (.inl es) (.inr er')).resolve_left hs
      exact three s' r r' h0 h1 h2 (sr es' er) (sr es' er') rr es' (.inr er) er'
  · -- one of them is in an outermost column: then nearly all are paid
    by_contra hno
    have hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10 := (Finset.sum_le_sum hF).trans (not_lt.1 hno)
    obtain ⟨v, v1, v2, v3⟩ : ∃ v, v ≠ l ∧ v ≠ b ∧ |(x v).1| = (4 : ℕ) := by
      obtain ⟨g, g', g1, g1', gg, eg, eg'⟩ := at_col C (d := 4) (by norm_num) (by omega)
      by_cases h : g = b
      · exact ⟨g', g1', fun h' => gg (h.trans h'.symm), eg'⟩
      · exact ⟨g, g1, h, eg⟩
    have near : ∀ j, j ≠ l → j ≠ b → j ≠ v → |(x j).1| < (4 : ℕ) := fun j j1 j2 j3 => by
      obtain ⟨d, d1, d2, -, d4⟩ := dist C j1
      have no : ∀ {f g : Fin n}, f ≠ l → g ≠ l → f ≠ g → (x f).1 ≠ (x g).1 := fun h1 h2 h3 h4 => h3 (same_col C.hc (C.inn h1) (C.inn h2) h4)
      refine lt_of_le_of_ne (by rw [d4]; exact_mod_cast (by omega : d ≤ 4)) fun hd => ?_
      have g1 := (abs_eq_abs.1 (hd.trans b4.symm)).resolve_left (no j1 (ne hb) j2)
      have g2 := (abs_eq_abs.1 (hd.trans v3.symm)).resolve_left (no j1 v1 j3)
      exact no (ne hb) v1 v2.symm (by linarith)
    obtain ⟨j, j1, j2, j3, -, j5⟩ := dear4 C c4 h9.ge hl hp N b v v
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := dear4 C c4 h9.ge hl hp N b v j
    exact (N b hb j g j1 g1 g4.symm (by rw [b4]; exact near j j1 j2 j3) (by rw [b4]; exact near g g1 g2 g3)).elim j5 g5

/-! ## What is left at the first final phase, nine robots -/

/-- **Besides any robot an unpaid follower does not have the last rank**, nine robots, four colours, a leader of the last rank.  This is the first case of `SevenOddRank.Lv`, if the set `B` there has only paid followers. -/
theorem rest4 (C : Fix col x y e l) (c4 : (palette col).card = 4) (h9 : n = 9) (rl : rr col l = 4) (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (N : Nest x l P) (i : Fin n) :
    ∃ f, f ≠ l ∧ f ∉ P ∧ f ≠ i ∧ rr col f < 4 := by
  have rl' := rl.trans c4.symm
  have le4 : ∀ j, rr col j ≤ 4 := fun j => (rk_le _ _).trans c4.le
  -- at most two followers have the last rank
  have fib := Finset.card_eq_sum_card_fiberwise (f := rr col) (s := Finset.univ) (t := Finset.Icc 1 4) (fun j _ => by
    simp only [Finset.coe_Icc, Set.mem_Icc]; exact ⟨rk_pos (mem_palette col j), le4 j⟩)
  have two : ∀ k, 1 ≤ k → k < 4 → 2 ≤ (Finset.univ.filter fun j => rr col j = k).card := fun k k1 k2 => by
    obtain ⟨g, g', h, ⟨-, h1⟩, -, h2⟩ := SevenOddBottom.two_of C rl' k1 (by omega)
    exact Finset.one_lt_card.2 ⟨g, by simp [h1], g', by simp [h2], h⟩
  have t1 := two 1 le_rfl (by norm_num)
  have t2 := two 2 (by norm_num) (by norm_num)
  have t3 := two 3 (by norm_num) (by norm_num)
  rw [Finset.card_univ, Fintype.card_fin, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at fib
  have few : ∃ g g', ∀ j, j ≠ l → rr col j = 4 → j = g ∨ j = g' := by
    obtain ⟨g, g1, g2⟩ := SevenOddBottom.mate C rl'
    by_cases h : ∃ g', g' ≠ l ∧ rr col g' = 4 ∧ g' ≠ g
    swap
    · push Not at h
      exact ⟨g, g, fun j j1 j2 => .inl (h j j1 j2)⟩
    obtain ⟨g', a1, a2, a3⟩ := h
    refine ⟨g, g', fun j j1 j2 => ?_⟩
    by_contra h'
    push Not at h'
    have h4 : ({j, g, g', l} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h'.1, h'.2, j1]), Finset.card_insert_of_notMem (by simp [a3.symm, g1]), Finset.card_pair a1]
    have h5 : ({j, g, g', l} : Finset (Fin n)) ⊆ Finset.univ.filter fun j => rr col j = 4 := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [j2, g2, c4, a2, rl]
    have := Finset.card_le_card h5
    omega
  obtain ⟨g, g', hg⟩ := few
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := dear4 C c4 h9.ge hl hp N i g g'
  exact ⟨j, j1, j5, j2, lt_of_le_of_ne (le4 j) fun h => (hg j j1 h).elim j3 j4⟩

/-! ## Nine robots and four colours: the end -/

/-- **A follower of the first rank has its target above `V - 7/2`**, nine robots, four colours, a leader of the last rank: else the two of the first rank were both called to the third row or lower, and `far_two` says that this is too much. -/
theorem fourColours_top {F : Fin n → ℝ} {ρ : ℝ} (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (c4 : (palette col).card = 4) (h9 : n = 9) (N : Nest x l P) (E : Fee col y e l ρ V P l F (palette col).card) (rl : rr col l = (palette col).card) :
    ∃ p, p ≠ l ∧ rr col p + 1 < (palette col).card ∧ V - (palette col).card + 1 / 2 < (y p).2 := by
  by_contra hno
  push Not at hno
  have kk : ((palette col).card : ℝ) = 4 := by exact_mod_cast c4
  obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := SevenOddBottom.two_of C rl (k := 1) le_rfl (by omega)
  have key : ∀ f, f ≠ l → rr col f = 1 → f ∈ P ∧ cost n (palette col).card (x f).1 2 + cost n (palette col).card (x f).1 3 ≤ F f := fun f f1 r1 => by
    have h := hno f f1 (by omega)
    have lf : (y f).2 < rowOf col V f := by rw [SevenSpanMid.row_eq, r1]; push_cast; linarith
    refine ⟨low_paid S C f1 lf, ?_⟩
    have := (E.lo f f1 f1 lf).2 r1 3 (by omega) (by push_cast; linarith)
    rw [← prs_eq C f1] at this
    simpa [Finset.sum_range_succ] using this
  obtain ⟨a1, a2⟩ := key g₁ g4 g5
  obtain ⟨b1, b2⟩ := key g₂ g6 g7
  have h := far_two C c4 h9 N S.ac.nl (fun j hj => E.inP j hj) a1 b1 g3 a2 b2
  linarith [E.pay, S.ac.lv, Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun j _ _ => E.f0 j]

/-! ## Eleven robots or more: any four robots leave an unpaid follower -/

/-- **If all followers but four robots are paid and the paid ones are nested**, then all are paid but the two in the outermost columns, one in the next column and one more. -/
theorem fourColours_cover (C : Fix col x y e l) {h : ℕ} (hn : n = 2 * h + 1) (h2 : 2 ≤ h) (N : Nest x l P) {Q : Finset (Fin n)} (hQ : Q.card ≤ 4) (H : ∀ j, j ∉ Q → j ≠ l → j ∈ P) :
    ∃ u v s w, (u ≠ l ∧ v ≠ l ∧ s ≠ l ∧ w ≠ l) ∧ (|(x u).1| = h ∧ |(x v).1| = h ∧ |(x s).1| = (h - 1 : ℕ)) ∧ ∀ j, j ≠ l → j ∉ P → j = u ∨ j = v ∨ j = s ∨ j = w := by
  obtain ⟨u, v, hu, hv, huv, eu, ev⟩ := at_col C (d := h) (by omega) (by omega)
  obtain ⟨s, s', hs, hs', hss, es, es'⟩ := at_col C (d := h - 1) (by omega) (by omega)
  have hh : ((h - 1 : ℕ) : ℝ) < h := by exact_mod_cast (by omega : h - 1 < h)
  have only : ∀ {f g j : Fin n} {d : ℕ}, f ≠ l → g ≠ l → f ≠ g → |(x f).1| = d → |(x g).1| = d → j ≠ l → |(x j).1| = d → j = f ∨ j = g := fun {f g j d} f1 g1 fg ef eg j1 ej => by
    by_contra h'
    push Not at h'
    exact SevenOddSink.three_far C f1 g1 j1 fg h'.1.symm h'.2.symm (ef.trans eg.symm) (ef.trans ej.symm)
  have lev : ∀ j, j ≠ l → (j = u ∨ j = v) ∨ (j = s ∨ j = s') ∨ |(x j).1| < (h - 1 : ℕ) := fun j j1 => by
    obtain ⟨d, d1, d2, -, d4⟩ := dist C j1
    have hd : d = h ∨ d = h - 1 ∨ d < h - 1 := by omega
    rcases hd with rfl | rfl | hd
    · exact .inl (only hu hv huv eu ev j1 d4)
    · exact .inr (.inl (only hs hs' hss es es' j1 d4))
    · exact .inr (.inr (by rw [d4]; exact_mod_cast hd))
  have one : ∀ c ∈ P, ∃ z, z ≠ l ∧ ∀ j, j ≠ l → |(x j).1| < |(x c).1| → j ∉ P → j = z := fun c hc => by
    obtain ⟨z, hz⟩ := SevenOddThirteen.but_one N hc
    by_cases h' : z = l
    · exact ⟨u, hu, fun j j1 j2 j3 => absurd ((hz j j1 j2).resolve_left fun h => j1 (h.trans h')) j3⟩
    · exact ⟨z, h', fun j j1 j2 j3 => (hz j j1 j2).resolve_right j3⟩
  by_cases h1 : u ∈ P ∨ v ∈ P
  · obtain ⟨c, hc, ec⟩ : ∃ c ∈ P, |(x c).1| = h := h1.elim (fun h => ⟨u, h, eu⟩) fun h => ⟨v, h, ev⟩
    obtain ⟨z, z1, hz⟩ := one c hc
    refine ⟨u, v, s, z, ⟨hu, hv, hs, z1⟩, ⟨eu, ev, es⟩, fun j j1 j2 => ?_⟩
    rcases lev j j1 with (h | h) | (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (hz j j1 (by rw [ec, h, es']; exact hh) j2)))
    · exact .inr (.inr (.inr (hz j j1 (by rw [ec]; exact h.trans hh) j2)))
  push Not at h1
  by_cases h3 : s ∈ P ∨ s' ∈ P
  · obtain ⟨c, c', hc, ec, hc', ec', cc⟩ : ∃ c c', c ∈ P ∧ |(x c).1| = (h - 1 : ℕ) ∧ c' ≠ l ∧ |(x c').1| = (h - 1 : ℕ) ∧ ∀ j, j = s ∨ j = s' → j = c ∨ j = c' :=
      h3.elim (fun h => ⟨s, s', h, es, hs', es', fun _ h => h⟩) fun h => ⟨s', s, h, es', hs, es, fun _ h => h.symm⟩
    obtain ⟨z, z1, hz⟩ := one c hc
    refine ⟨u, v, c', z, ⟨hu, hv, hc', z1⟩, ⟨eu, ev, ec'⟩, fun j j1 j2 => ?_⟩
    rcases lev j j1 with (h | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ((cc j h).resolve_left fun h => j2 (h ▸ hc))))
    · exact .inr (.inr (.inr (hz j j1 (by rw [ec]; exact h) j2)))
  push Not at h3
  refine ⟨u, v, s, s', ⟨hu, hv, hs, hs'⟩, ⟨eu, ev, es⟩, fun j j1 j2 => ?_⟩
  by_contra h'
  push Not at h'
  obtain ⟨g1, g2, g3, g4⟩ := h'
  have ne : ∀ {f g : Fin n}, |(x f).1| = h → |(x g).1| = (h - 1 : ℕ) → f ≠ g := fun h1 h2 h3 => hh.ne' (by rw [← h1, ← h2, h3])
  have h5 : ({j, u, v, s, s'} : Finset (Fin n)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [g1, g2, g3, g4]), Finset.card_insert_of_notMem (by simp [huv, ne eu es, ne eu es']), Finset.card_insert_of_notMem (by simp [ne ev es, ne ev es']), Finset.card_pair hss]
  have h6 : ({j, u, v, s, s'} : Finset (Fin n)) ⊆ Q := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    by_contra h'
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact j2 (H _ h' j1)
    · exact h1.1 (H _ h' hu)
    · exact h1.2 (H _ h' hv)
    · exact h3.1 (H _ h' hs)
    · exact h3.2 (H _ h' hs')
  have := Finset.card_le_card h6
  omega

/-- **Any four robots leave a follower that has not been paid**, four colours, eleven robots or more, if the paid followers are nested. -/
theorem fourColours_spare (C : Fix col x y e l) (c4 : (palette col).card = 4) (h11 : 11 ≤ n) (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (N : Nest x l P) (Q : Finset (Fin n)) (hQ : Q.card ≤ 4) :
    ∃ j, j ∉ Q ∧ j ≠ l ∧ j ∉ P := by
  by_contra hno
  push Not at hno
  obtain ⟨h, hn⟩ := C.ho
  obtain ⟨u, v, s, w, ⟨hu, hv, hs, hw⟩, ⟨eu, ev, es⟩, cov⟩ := fourColours_cover C hn (by omega) N hQ hno
  have pos : ∀ j, j ≠ l → 0 ≤ wt n (palette col).card e j := fun j hj => (wt_pos C hj).le
  have a1 : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ ∑ j ∈ P ∪ {u, v, s, w}, wt n (palette col).card e j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => pos j fun h' => ?_
    · have hj := Finset.ne_of_mem_erase hj
      by_cases h0 : j ∈ P
      · exact Finset.mem_union_left _ h0
      · exact Finset.mem_union_right _ (by simpa using cov j hj h0)
    · subst h'
      rcases Finset.mem_union.1 hj with h' | h'
      · exact hl h'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h'
        rcases h' with h' | h' | h' | h'
        · exact hu h'.symm
        · exact hv h'.symm
        · exact hs h'.symm
        · exact hw h'.symm
  have add : ∀ (A : Finset (Fin n)) (z : Fin n), z ≠ l → ∑ j ∈ insert z A, wt n (palette col).card e j ≤ wt n (palette col).card e z + ∑ j ∈ A, wt n (palette col).card e j := fun A z hz => by
    by_cases h' : z ∈ A
    · rw [Finset.insert_eq_of_mem h']; linarith [pos z hz]
    · rw [Finset.sum_insert h']
  have a2 : ∑ j ∈ P ∪ {u, v, s, w}, wt n (palette col).card e j ≤ wt n (palette col).card e u + (wt n (palette col).card e v + (wt n (palette col).card e s + (wt n (palette col).card e w + ∑ j ∈ P, wt n (palette col).card e j))) := by
    rw [show P ∪ {u, v, s, w} = insert u (insert v (insert s (insert w P))) by ext j; simp]
    linarith [add (insert v (insert s (insert w P))) u hu, add (insert s (insert w P)) v hv, add (insert w P) s hs, add P w hw]
  obtain ⟨d, d1, d2, -, d4⟩ := dist C hw
  rw [total4 C c4 hn] at a1
  rw [wt_least C c4 hu eu, wt_least C c4 hv ev, wt_least C c4 hs es, wt_least C c4 hw d4] at a2
  have h1 := (least4_le (by omega) d1 d2).1
  have h2 := inner5 hn (by omega)
  have h3 : ∑ i ∈ Finset.range h, least4 n (i + 1) = ∑ i ∈ Finset.range (h - 1), least4 n (i + 1) + least4 n h := by
    obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
  linarith

/-! ## The run -/

section run

open SevenSpan (plc tgt)
open SevenOddEnter (Entry Soon Held)
open SevenRowRest (Dropped)
open SevenOddRank (time)
open SevenOddExact (LooseAnyAt)
open SevenOddPerSize (perSize_mono perSize_solved perSize_solved_colours)

variable {δ α c ρ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {l : Fin w.1.n} {s t t₀ : ℕ}

/-- **From the first `LastPhase` to the end, nine robots and four colours**, a leader of any rank and no hypothesis on the state: within `7 + SevenOddRank.time n (δ / α)` epochs the run is over or all robots rest. -/
theorem fourColours_nine_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h9 : w.1.n = 9) (c4 : (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  have ho : Odd w.1.n := by rw [h9]; decide
  obtain ⟨e, H⟩ := SevenOddTwoOff.book_run34 hδ hr ho h9.ge (.inr c4) hEn hl hs hD
  obtain ⟨C, h⟩ := H t ht
  obtain ⟨Sd, V, P, q, k, F, I, D, N, E⟩ := h.resolve_left fun ⟨u, u1, u2, h⟩ => h.elim (hF u u1 u2).1 (hF u u1 u2).2
  obtain ⟨h0, i, M, hP⟩ := hL
  obtain ⟨-, S⟩ := SevenOddFinal.last_rows34 I Sd D N C (.inr c4) h9.ge h0 hP
  obtain rfl := SevenOddFinal.none_called I h0
  rcases SevenOddFinal.last_ends_of34 hδ hr ho h9.ge (.inr c4) hEn hl hs ht C I.lv (I.top C) S with h | h
  · exact h
  refine SevenOddTwoOff.two_ends_of34 hδ hr ho h9.ge (.inr c4) hEn hl (hs.trans ht) C S (fourColours_top S C c4 h9 N E h.1) (.inl fun u => ?_) h
  obtain ⟨f, f1, f2, f3, f4⟩ := rest4 C c4 h9 (h.1.trans c4) I.nl (by linarith [I.pay, I.lv]) N u
  exact ⟨f, f1, f3, by omega, not_lt.1 fun h => f2 (low_paid S C f1 h)⟩

/-- **Item (1) of the task: nine robots and exactly four colours**, a leader of any rank.  The constant is `240 * 9 + 88 = 2248`. -/
theorem fourColours_nine : PerSizeEnds 9 4 := by
  refine ⟨240 * 9 + 88, fun δ hδ w h9 c4 r hr α c ρ s t₁ l hEn _ _ hH _ T hT => ?_⟩
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  have ho : Odd w.1.n := by rw [h9]; decide
  have hn : 5 ≤ w.1.n := by omega
  rw [← h9, show (240 * w.1.n + 88) * epochs δ w.1 = 12 * 4 ^ 2 * w.1.n * epochs δ w.1 + (48 * w.1.n + 88) * epochs δ w.1 by ring] at hT
  obtain ⟨m, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  rcases SevenOddCount.drop_last34 hδ hr ho h9.ge (.inr c4) hEn hH.lead h1 hD (epochs_earlier h2 (epochs_fewer e1 (SevenOddCount.steps_le4 hδ hEn.framed.1 hn hEn.size (.inr c4)))) with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h3, h4⟩
  · exact ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  obtain ⟨v, -, h⟩ := fourColours_nine_ends hδ hr h9 c4 hEn hH.lead h1 hD u1 h3 h4
  obtain ⟨u', g1, g2, g3⟩ := h T (epochs_earlier u2 (epochs_fewer e2 (SevenOddFinal.time_le hδ hEn.framed.1 hn hEn.size)))
  exact ⟨_, u', (h1.trans u1).trans g1, g2, g3⟩

/-- **Item (3) of the task for four colours: every fixed odd `n ≥ 11`**, a leader of any rank and no condition on the colours.  The constant is `480 n + 176`. -/
theorem fourColours_odd {n : ℕ} (ho : Odd n) (h11 : 11 ≤ n) : PerSizeEnds n 4 := by
  refine ⟨480 * n + 176, fun δ hδ w hwn c4 r hr α c ρ s t₁ l hEn _ _ hH _ T hT => ?_⟩
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  subst hwn
  have hn : 5 ≤ w.1.n := by omega
  have a1 := SevenOddCount.steps_le4 hδ hEn.framed.1 hn hEn.size (.inr c4)
  have a2 := SevenOddFinal.time_le hδ hEn.framed.1 hn hEn.size
  rw [show (480 * w.1.n + 176) * epochs δ w.1 = 12 * 4 ^ 2 * w.1.n * epochs δ w.1 + ((48 * w.1.n + 88) * epochs δ w.1 + (12 * 4 ^ 2 * w.1.n * epochs δ w.1 + (48 * w.1.n + 88) * epochs δ w.1)) by ring] at hT
  obtain ⟨m, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  rcases SevenOddCount.drop_last34 hδ hr ho (by omega) (.inr c4) hEn hH.lead h1 hD (epochs_earlier h2 (epochs_fewer e1 a1)) with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h3, h4⟩
  · exact ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  obtain ⟨v, -, u', g1, g2, g3⟩ := SevenOddFifteen.odd_ends_of hδ hr ho (by omega) (.inr c4) (fun C hl hp N => fourColours_spare C c4 h11 hl hp N) hEn hH.lead h1 hD u1 h3 h4
    (epochs_earlier u2 (epochs_fewer e2 (Nat.add_le_add a2 (Nat.add_le_add a1 a2))))
  exact ⟨_, u', (h1.trans u1).trans g1, g2, g3⟩

/-- **Three colours, every odd `n ≥ 9`**: `SevenOddFifteen.drain_all` as a statement `PerSizeEnds`. -/
theorem fourColours_three {n : ℕ} (ho : Odd n) (h9 : 9 ≤ n) : PerSizeEnds n 3 := by
  obtain ⟨K, h⟩ := SevenOddFifteen.drain_all n ho h9
  exact ⟨K, fun δ hδ w hw c3 r hr α c ρ s t₁ l hE _ _ hH _ T hT => h δ hδ w hw c3 r hr α c ρ s t₁ l hE hH T hT⟩

/-- **Three and four colours, every odd `n ≥ 9`.** -/
theorem fourColours_ends {n k : ℕ} (ho : Odd n) (h9 : 9 ≤ n) (hk : k = 3 ∨ k = 4) : PerSizeEnds n k := by
  rcases hk with rfl | rfl
  · exact fourColours_three ho h9
  · by_cases h11 : 11 ≤ n
    · exact fourColours_odd ho h11
    · obtain rfl : n = 9 := by obtain ⟨h, hn⟩ := ho; omega
      exact fourColours_nine

/-! ## The teams that are solved and the teams that are left -/

/-- A larger constant asks for less. -/
theorem fourColours_mono {K K' : ℕ} (hK : K ≤ K') {w : SepWorld} (h : PerSizeSolved K w) : PerSizeSolved K' w :=
  fun δ hδ => ⟨(h δ hδ).1, fun r hr T hT => (h δ hδ).2 r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ hK))⟩

/-- **Item (2) of the task: `SevenOddDrain.LooseDrain` for the teams of nine robots**, every number of colours from three on. -/
theorem fourColours_drain_nine : PerSizeDrainAt 9 := by
  obtain ⟨K₃, h3⟩ := fourColours_three (n := 9) (by decide) le_rfl
  obtain ⟨K₄, h4⟩ := fourColours_nine
  refine ⟨K₃ + K₄, fun δ hδ w hw k3 r hr α c ρ s t₁ l a1 a2 a3 a4 a5 T hT _ => ?_⟩
  have k6 := two_colours_le w
  have hk : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4 := by omega
  rcases hk with hk | hk
  · exact perSize_mono (Nat.le_add_right _ _) (h3 δ hδ w hw hk) r hr α c ρ s t₁ l a1 a2 a3 a4 a5 T hT
  · exact perSize_mono (Nat.le_add_left _ _) (h4 δ hδ w hw hk) r hr α c ρ s t₁ l a1 a2 a3 a4 a5 T hT

/-- **The odd teams that are left**: the start is not in a frame, and the team has two colours and `n ≥ 11`, or five colours or more (so `n ≥ 11`, by `two_colours_le`). -/
def FourColoursLeft (w : SepWorld) : Prop := (¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)) ∧ ((11 ≤ w.1.n ∧ (palette w.1.col).card = 2) ∨ 5 ≤ (palette w.1.col).card)

/-- **Every odd team that is not in the list `FourColoursLeft` is solved**, with no other hypothesis, within a number of epochs whose constant depends on `n`. -/
theorem fourColours_solved (n : ℕ) (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → ¬ FourColoursLeft w → PerSizeSolved C w := by
  obtain ⟨C₀, h0⟩ := perSize_solved n ho
  have more : ∀ k, k = 3 ∨ k = 4 → ∃ C : ℕ, 9 ≤ n → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = k → PerSizeSolved C w := fun k hk => by
    by_cases h9 : 9 ≤ n
    · obtain ⟨C, h⟩ := perSize_solved_colours ho (fourColours_ends ho h9 hk)
      exact ⟨C, fun _ => h⟩
    · exact ⟨0, fun h => absurd h h9⟩
  obtain ⟨C₃, h3⟩ := more 3 (.inl rfl)
  obtain ⟨C₄, h4⟩ := more 4 (.inr rfl)
  refine ⟨C₀ + C₃ + C₄, fun w hw hL => ?_⟩
  by_cases hP : PerSizeLeft w
  swap
  · exact fourColours_mono (by omega) (h0 w hw hP)
  have k6 := two_colours_le w
  obtain ⟨m, hm⟩ := ho
  obtain ⟨hf, h | h | h⟩ := hP
  · exact absurd ⟨hf, .inl h⟩ hL
  · have h5 : ¬ 5 ≤ (palette w.1.col).card := fun h => hL ⟨hf, .inr h⟩
    exact fourColours_mono (by omega) (h4 (by omega) w hw (by omega))
  · exact fourColours_mono (by omega) (h3 (by omega) w hw h.2.1)

/-- **All teams of nine robots are solved**, from every start and for every number of colours. -/
theorem fourColours_solved_nine : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = 9 → PerSizeSolved C w := by
  obtain ⟨C, h⟩ := fourColours_solved 9 (by decide)
  refine ⟨C, fun w hw => h w hw fun hL => ?_⟩
  have k6 := two_colours_le w
  rcases hL.2 with h | h
  · have := h.1; omega
  · omega

/-- **The row from the teams that are left**: the even teams and the odd teams of `FourColoursLeft`.  This does not prove the row. -/
theorem fourColours_row (he : ∀ w : SepWorld, Even w.1.n → (modelAt 1).Solves program w) (ho : ∀ w : SepWorld, Odd w.1.n → FourColoursLeft w → (modelAt 1).Solves program w) :
    Claims.separation.obligation_Flocchini2025Separation_async_1 model_async model_async_assumptions :=
  SevenOddPerSize.perSize_row_of_solves fun w => (Nat.even_or_odd w.1.n).elim (he w) fun h => by
    by_cases hL : FourColoursLeft w
    · exact ho w h hL
    obtain ⟨C, h'⟩ := fourColours_solved _ h
    exact (h' w rfl hL 1 one_pos).1

end run

end SevenOddFourColours

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
