module

public import MobilityMatters.Survey.Separation.Async.SevenOddEleven

/-!
# Seventh revision, thirteen robots and more, three colours: the run ends from the first `LastPhase`

Hub task 7606, after task 7603 (`SevenOddEleven.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last
signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.  The ledger, the prices and the numbers of epochs are
ours and are not in the paper.

**Since task 7614** `second` is for `κ ≥ 3` colours and `fixed_of` for any number: read `V - κ - 1/2`, the last row, for `V - 7/2`.  `SevenOddFifteen.odd_ends_of` uses them for four colours.

* **Item (1), `n = 13`, in full** (`thirteen_ends`): from the first `LastPhase` after `Dropped` the run is over or all robots rest within `7 + SevenOddRank.time n (δ / α)` epochs, for a leader of any rank and with no hypothesis on the state.
  With it the statement of `SevenOddDrain.LooseDrain` for thirteen robots and three colours (`drain_thirteen`, the constant is `2116`).
* **Item (2), odd `n ≥ 15`: under a condition on the colours, none on the state** (`odd_ends`, `drain_odd`): if the leader has the last rank, two followers have its colour.  The constant of `drain_odd` is `156 n + 88`.
* Not proved in this file: odd `n ≥ 15` with a leader of the last rank and only one follower of its colour.  This case is proved in `SevenOddFifteen.lean` (`odd_ends`, `drain_all`).

## Why

*Low*: the target is below the row.  `V` is the level at the first `LastPhase`.  `SevenOddTwoOff.two_ends_low` asks for three facts.

*Besides any robot a follower before the last rank has its target above the last row* (`second`), **for every `n` and without prices**.  Such a follower gets a target on the last row, `V - 7/2`, only by a wrong call.  On the middle column no call is pending, so this
call has been paid, and the level has gone down strictly since then.  So its target is strictly above the last row of the present level (the field `st` of the ledger `Fee`).  The three followers on the last row for `.0999`, of which `SevenOddEleven` speaks, do not occur.

*Besides any robot two others never leave their rows* (`fixed_of`), for every odd `n ≥ 13`.  Any four robots leave a follower that has not been paid: for `n ≥ 15` by the sum of all prices (`spare_of`), for `n = 13` because nobody four columns out is paid (`near`, `five`).  An
unpaid follower is not low.  It can leave its row only if it is nearest to the middle in the last rank, and such followers are in two columns.

*Some follower of the first rank has its target above `V - 5/2`* (`high`): only for `n = 13`, by the prices.  Else two of the first rank have cost two prices each.  This is more than `1/10`, or both are not next to the middle, or one is three columns out; then a nearer
follower is paid too.

*Without `high`, if the colour of the leader has two followers.*  `high` excludes a view for the level `V - 5/2` in the final phase.  This view needs that all followers of the last rank but the robot that looks are on that level or on its rows, and they stand at `V - 7/2` or
lower.  So one follower of the last rank besides the robot that looks is enough (`SevenOddRank.Fw.hr`).

Prices of thirteen robots (floating point; `d` columns from the middle; `prices` has the lower bounds that are used):

| `d` | 1 | 2 | 3 |
|---|---|---|---|
| the last rank, least price | .0263 | .0242 | .0208 |
| the second rank | .0266 | .0251 | .0221 |

## What this file leaves out, and why

This case is closed in `SevenOddFifteen.lean`: after the wrong call described here the account begins anew at the lower level, and the level stays there.  The text below says why the prices alone do not give it.

*Odd `n ≥ 15`, the leader has the last rank and only one follower `g` has its colour.*  The prices do not give `high`: two followers of the first rank, both next to the middle, or one there and one two columns out, can have their targets at `V - 5/2` or lower for
`.0921` or `.0898`.  **By hand, not in Lean:** two next to the middle seem to be reachable, one on each side, called one after the other.  If the first rank has no other follower, all of them can pass `V - 5/2` at one time while the second rank rests there, and then `g`
sees all other followers on one level, `V - 5/2`.  It obeys a wrong call if the leader is at a signal point of this level on its way home.  So the level can sink by `5/2`, and the proof has to go on from the lower level, where all of the second rank that are not low rest.  This
is where the proof of this file stops; `SevenOddFifteen` goes on from there.  Whether a run after an `Entry` reaches such a state is not known.

## Status

`Fix`: as in `SevenOddHeld`.  `Ledger`: `Fix`, `Nest`, `Fee` with no call pending, `ρ - 1/10 ≤ V`, the leader is not paid.  `State`: `Last`, `Fix`, three colours.  `Run`: `0 < δ`, an admitted run, three colours, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with
`Dropped` for the row `ρ`.  `First`: `t ≥ t₀`, `LastPhase` at `t`, and the run neither over nor in `LastPhase` between `t₀` and `t`.

| statement | status | hypotheses |
|---|---|---|
| `second` | PROVED | `Fix`, three colours or more, `Fee` with no call pending, a leader of the last rank; any `n` |
| `spare_of` | PROVED | `Fix`, three colours, `n ≥ 15`, a set of followers whose prices are together at most `1/10`, at most four robots left out |
| `fixed_of` | PROVED | `Last`, `Fix`, any number of colours, any four robots leave a follower that has not been paid; any `n` |
| `price_ge` | PROVED | the distance `d ≥ 1` of the column, a rank `k ≥ 1`, bounds for half a step and for the angle; any `n` |
| `but_one` | PROVED | `Nest`, a paid follower |
| `prices` | PROVED | `n = 13`, the distance of the column |
| `ne_col`, `ex_col` | PROVED | two distances / `Fix`, a follower |
| `near`, `five` | PROVED | `Ledger`, `n = 13`; a paid follower / at most four robots left out |
| `high` | PROVED | `State`, `n = 13`, `Nest`, `Fee` with no call pending, a leader of the last rank |
| `mates` | PROVED | a leader of the last rank, two followers of its colour |
| `odd_ends` (items (1) and (2)) | PROVED | `Run`, `First`, odd `n ≥ 13`, **and `n = 13`, or: if the leader has the last rank, two followers have its colour** |
| `thirteen_ends` (item (1)) | PROVED | `Run`, `First`, `n = 13` |
| `drain_odd` | PROVED | one odd `n ≥ 13`, `0 < δ`, an admitted run, three colours, an `Entry`, `Held`, **and `n = 13`, or every colour has at least three robots** |
| `drain_thirteen` | PROVED | `0 < δ`, an admitted run, `n = 13`, three colours, an `Entry`, `Held` |
| item (2) for odd `n ≥ 15`, a leader of the last rank, one follower of its colour | not here: `SevenOddFifteen.odd_ends` | see there |

## Limits

* Exactly three colours.  "All robots rest" is said of one moment, as in `Soon`.  The constant of `drain_odd` depends on `n`; `LooseDrain` asks for one constant for all `n`.
* No run was searched for.  The sets of paid followers that the prices allow for `n = 11`, `13`, `15`, `17` were enumerated outside Lean, with rational bounds; the proofs do not use this.
* Import closure: 165 modules of this library with this file (limit 175).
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

namespace SevenOddThirteen

open SevenSpan (plc tgt)
open SevenSpanMid (rr)
open SevenOddHeld (Fix)
open SevenOddEnter (Entry Soon Held)
open SevenOddWrongCalls (LastPhase)
open SevenRowRest (Dropped)
open SevenOddFinal (Nest Last dist at_col)
open SevenOddRank (time Px)
open SevenOddBottom (two_of)
open SevenOddSink (wt wt_pos three_far)
open SevenOddCount (tau_le wt_step wt_all lead_col)
open SevenOddTwoOff (pr pr_mid Fee low_paid two_ends_low book_run)
open SevenOddEleven (sum_le)

section state

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b c g : Fin n} {ρ V : ℝ} {k d : ℕ} {P : Finset (Fin n)} {F : Fin n → ℝ}

/-! ## Every odd `n` -/

/-- **Besides any robot a follower before the last rank has its target above the last row**, for every `n` and without prices: a wrong call for the last rank that is paid has lowered the level. -/
theorem second (C : Fix col x y e l) (c3 : 3 ≤ (palette col).card) (E : Fee col y e l ρ V P l F (palette col).card) (rl : rr col l = (palette col).card) (u : Fin n) :
    ∃ p, p ≠ l ∧ p ≠ u ∧ rr col p < (palette col).card ∧ V - (palette col).card - 1 / 2 < (y p).2 := by
  obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := two_of C rl (k := 1) le_rfl (by omega)
  by_cases h : g₁ = u
  · exact ⟨g₂, g6, fun h' => g3 (h.trans h'.symm), by omega, E.st g₂ g6 g6 (by omega)⟩
  · exact ⟨g₁, g4, h, by omega, E.st g₁ g4 g4 (by omega)⟩

/-- **All followers but those of `Q` cost more than `1/10`**, if `Q` is small for the number of robots.  `SevenOddLarge.dear_three` is the case of three. -/
theorem spare_of (C : Fix col x y e l) (c3 : (palette col).card = 3) (h15 : 15 ≤ n) (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (Q : Finset (Fin n)) (hQ : Q.card ≤ 4) :
    ∃ j, j ∉ Q ∧ j ≠ l ∧ j ∉ P := by
  by_contra h
  push Not at h
  have h9 : 9 ≤ n := le_trans (by norm_num) h15
  have t0 := (tau_le h9).1
  have t1 : Real.pi / ((n : ℝ) * (3 : ℕ)) ≤ 0.0699 := by
    have hn : (15 : ℝ) ≤ n := by exact_mod_cast h15
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Real.pi_lt_d4]
  have pos : ∀ j, j ≠ l → 0 ≤ wt n (palette col).card e j := fun j hj => (wt_pos C hj).le
  have a1 : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ ∑ j ∈ P ∪ Q.erase l, wt n (palette col).card e j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => pos j fun h' => ?_
    · have hj := Finset.ne_of_mem_erase hj
      by_cases h0 : j ∈ Q
      · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hj, h0⟩)
      · exact Finset.mem_union_left _ (h j h0 hj)
    · subst h'
      exact (Finset.mem_union.1 hj).elim hl fun h' => Finset.ne_of_mem_erase h' rfl
  have a2 := Finset.sum_union_inter (s₁ := P) (s₂ := Q.erase l) (f := fun j => wt n (palette col).card e j)
  have a3 : 0 ≤ ∑ j ∈ P ∩ Q.erase l, wt n (palette col).card e j := Finset.sum_nonneg fun j hj => pos j fun h' => hl (h' ▸ (Finset.mem_inter.1 hj).1)
  have a4 := Finset.sum_le_card_nsmul (Q.erase l) (fun j => wt n (palette col).card e j) (Real.pi / ((n : ℝ) * (3 : ℕ)) / 3) fun j _ => by
    simp only [c3]; exact wt_step h9
  have a5 : (((Q.erase l).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans hQ
  rw [nsmul_eq_mul] at a4
  have a6 := wt_all C.ho h9 (lead_col C)
  rw [c3] at a1 a2 a3 a4 hp
  generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t at *
  have b1 := Real.sin_le t0.le
  have b2 := Real.one_sub_sq_div_two_le_cos (x := t / 2)
  have b3 : (((Q.erase l).card : ℕ) : ℝ) * (t / 3) ≤ 4 * (t / 3) := mul_le_mul_of_nonneg_right a5 (by linarith)
  nlinarith

/-- **Besides any robot two others never leave their rows** (`SevenOddRank.Px`), if any four robots leave a follower that has not been paid. -/
theorem fixed_of (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (H : ∀ Q : Finset (Fin n), Q.card ≤ 4 → ∃ j, j ∉ Q ∧ j ≠ l ∧ j ∉ P) (u : Fin n) :
    ∃ f f', f ≠ f' ∧ (f ≠ u ∧ Px col x l (Finset.univ.filter fun j => j ≠ l ∧ (y j).2 < rowOf col V j) f) ∧ f' ≠ u ∧ Px col x l (Finset.univ.filter fun j => j ≠ l ∧ (y j).2 < rowOf col V j) f' := by
  set B := Finset.univ.filter fun j => j ≠ l ∧ (y j).2 < rowOf col V j
  have out : ∀ {f}, f ≠ l → f ∉ P → ¬ Px col x l B f → rr col f = (palette col).card ∧ ∀ g, g ≠ l → rr col g = (palette col).card → |(x f).1| ≤ |(x g).1| := fun {f} h1 h2 h3 => by
    have hB : f ∉ B := fun h => h2 (low_paid S C h1 (Finset.mem_filter.1 h).2.2)
    have r3 : rr col f = (palette col).card := by
      by_contra h
      exact h3 ⟨h1, .inl ⟨hB, lt_of_le_of_ne (rk_le _ _) h⟩⟩
    exact ⟨r3, fun g g1 g2 => not_lt.1 fun h => h3 ⟨h1, .inr ⟨r3, g, g1, g2, h⟩⟩⟩
  -- three followers that are nearest in the last rank would be in two columns
  have key : ∀ Q : Finset (Fin n), Q.card ≤ 2 → ∃ f, f ∉ Q ∧ Px col x l B f := fun Q hQ => by
    by_contra h
    push Not at h
    obtain ⟨a, a1, a2, a3⟩ := H Q (by omega)
    obtain ⟨b, b1, b2, b3⟩ := H (insert a Q) ((Finset.card_insert_le _ _).trans (by omega))
    obtain ⟨c, c1, c2, c4⟩ := H (insert b (insert a Q)) ((Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le a Q; omega))
    simp only [Finset.mem_insert, not_or] at b1 c1
    obtain ⟨p1, p2⟩ := out a2 a3 (h a a1)
    obtain ⟨q1, q2⟩ := out b2 b3 (h b b1.2)
    obtain ⟨r1, r2⟩ := out c2 c4 (h c c1.2.2)
    exact three_far C a2 b2 c2 (Ne.symm b1.1) (Ne.symm c1.2.1) (Ne.symm c1.1) (le_antisymm (p2 b b2 q1) (q2 a a2 p1)) (le_antisymm (p2 c c2 r1) (r2 a a2 p1))
  obtain ⟨f, f1, f2⟩ := key {u} (by simp)
  obtain ⟨f', f3, f4⟩ := key {u, f} Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at f1 f3
  exact ⟨f, f', Ne.symm f3.2, ⟨f1, f2⟩, f3.1, f4⟩

/-- **A price from below**, any number of robots: `s` is below the sine of half a step, `u` above half the angle, `c` below the cosine of the angle. -/
theorem price_ge (hd : |((e j : ℕ) : ℝ) - half n| = d) (d1 : 1 ≤ d) (k1 : 1 ≤ k) {s u c : ℝ} (s0 : 0 ≤ s) (hs : s ≤ Real.sin (Real.pi / ((n : ℝ) * (3 : ℕ)) / 2))
    (hu : (3 * d - 3 + k - 1 / 2) * (Real.pi / ((n : ℝ) * (3 : ℕ))) ≤ 2 * u) (u1 : u ≤ 1) (c0 : 0 ≤ c) (hc : c ≤ 2 * (1 - u ^ 2 / 2) ^ 2 - 1) : 2 / 3 * (s * c) ≤ pr n e j k := by
  rw [pr_mid hd k]
  have t0 : 0 ≤ Real.pi / ((n : ℝ) * (3 : ℕ)) := by positivity
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have z0 : 0 ≤ (3 * (d : ℝ) - 3 + k - 1 / 2) * (Real.pi / ((n : ℝ) * (3 : ℕ))) := mul_nonneg (by linarith) t0
  generalize (3 * (d : ℝ) - 3 + k - 1 / 2) * (Real.pi / ((n : ℝ) * (3 : ℕ))) = z at hu z0 ⊢
  have a1 := Real.one_sub_sq_div_two_le_cos (x := z / 2)
  have a2 : (z / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a3 : u ^ 2 ≤ 1 := pow_le_one₀ (by linarith) u1
  have a5 := pow_le_pow_left₀ (by linarith) (by linarith : 1 - u ^ 2 / 2 ≤ Real.cos (z / 2)) 2
  have a6 := Real.cos_two_mul (z / 2)
  rw [show 2 * (z / 2) = z by ring] at a6
  have := mul_le_mul hs (by linarith : c ≤ Real.cos z) c0 (s0.trans hs)
  linarith

/-- By `Nest`, all followers nearer than a paid one have been paid, but for at most one. -/
theorem but_one (N : Nest x l P) (hc : c ∈ P) : ∃ z, ∀ j, j ≠ l → |(x j).1| < |(x c).1| → j = z ∨ j ∈ P := by
  by_cases h : ∃ z, z ≠ l ∧ |(x z).1| < |(x c).1| ∧ z ∉ P
  · obtain ⟨z, z1, z2, z3⟩ := h
    refine ⟨z, fun j j1 j2 => or_iff_not_imp_left.2 fun h => ?_⟩
    exact (N c hc j z j1 z1 h j2 z2).resolve_right z3
  · push Not at h
    exact ⟨l, fun j j1 j2 => .inr (h j j1 j2)⟩

/-! ## Thirteen robots -/

/-- **The prices of thirteen robots**, in the first three columns from the middle. -/
theorem prices (hn : n = 13) (hd : |((e j : ℕ) : ℝ) - half n| = d) :
    (d = 1 → 0.0262 ≤ pr n e j 3 ∧ 0.0265 ≤ pr n e j 2) ∧ (d = 2 → 0.0241 ≤ pr n e j 3 ∧ 0.025 ≤ pr n e j 2) ∧ (d = 3 → 0.0207 ≤ pr n e j 3 ∧ 0.022 ≤ pr n e j 2) := by
  have hn : (n : ℝ) = 13 := by exact_mod_cast hn
  have t1 : Real.pi / ((n : ℝ) * (3 : ℕ)) ≤ 0.080554 := by rw [hn, div_le_iff₀ (by positivity)]; push_cast; linarith [Real.pi_lt_d4]
  have t2 : 0.08055 ≤ Real.pi / ((n : ℝ) * (3 : ℕ)) := by rw [hn, le_div_iff₀ (by positivity)]; push_cast; linarith [Real.pi_gt_d4]
  have s1 : 0.04025 ≤ Real.sin (Real.pi / ((n : ℝ) * (3 : ℕ)) / 2) := by
    generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t at *
    have b := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
    have : (t / 2) ^ 3 ≤ 0.040277 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    norm_num at this ⊢; linarith
  have fin : ∀ {k : ℕ} (u c b : ℝ), 1 ≤ d → 1 ≤ k → (3 * d - 3 + k - 1 / 2) * 0.080554 ≤ 2 * u → u ≤ 1 → 0 ≤ c → c ≤ 2 * (1 - u ^ 2 / 2) ^ 2 - 1 → b ≤ 2 / 3 * (0.04025 * c) → b ≤ pr n e j k :=
    fun {k} u c b d1 k1 hu u1 c0 hc hb => hb.trans (price_ge hd d1 k1 (by norm_num) s1 (le_trans (mul_le_mul_of_nonneg_left t1 (by
      have d1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
      have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
      linarith)) hu) u1 c0 hc)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h
  · exact ⟨fin 0.1007 0.9797 _ le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fin 0.06042 0.9927 _ le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨fin 0.22153 0.903 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fin 0.18125 0.9348 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨fin 0.34236 0.7724 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fin 0.30208 0.8216 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem ne_col {f g : Fin n} {d d' : ℕ} (h1 : |(x f).1| = d) (h2 : |(x g).1| = d') (h : d ≠ d') : f ≠ g := fun h' => h (by rw [h', h2] at h1; exact_mod_cast h1.symm)

theorem ex_col (C : Fix col x y e l) (hj : j ≠ l) (h : |(x j).1| = d) : |((e j : ℕ) : ℝ) - half n| = d := by
  obtain ⟨d', -, -, d3, d4⟩ := dist C hj
  rw [d3, ← d4, h]

/-- **A paid follower of thirteen robots is at most three columns from the middle**: else five of the six followers in the first three columns are paid too. -/
theorem near (C : Fix col x y e l) (hn : n = 13) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (hv : ρ - 1 / 10 ≤ V) (hl : l ∉ P) (ha : a ∈ P) :
    ∃ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 3) ∧ |((e a : ℕ) : ℝ) - half n| = d ∧ |(x a).1| = d := by
  obtain ⟨d, d1, d2, d3, d4⟩ := dist C fun h : a = l => hl (h ▸ ha)
  by_cases h : d ≤ 3
  · exact ⟨d, by omega, d3, d4⟩
  exfalso
  obtain ⟨u, u', u1, u2, u3, u4, u5⟩ := at_col C (d := 1) (by norm_num) (by omega)
  obtain ⟨v, v', v1, v2, v3, v4, v5⟩ := at_col C (d := 2) (by norm_num) (by omega)
  obtain ⟨w, w', w1, w2, w3, w4, w5⟩ := at_col C (d := 3) (by norm_num) (by omega)
  obtain ⟨z, hz⟩ := but_one N ha
  have key : ∀ {f} {d' : ℕ}, f ≠ l → |(x f).1| = d' → d' ≤ 3 → f = z ∨ pr n e f 3 ≤ F f := fun {f d'} h1 h2 h3 =>
    (hz f h1 (by rw [h2, d4]; exact_mod_cast (by omega : d' < d))).imp_right (E.inP f)
  have p1 : ∀ {f}, f ≠ l → |(x f).1| = (1 : ℕ) → f = z ∨ 0.0262 ≤ F f := fun h1 h2 => (key h1 h2 (by norm_num)).imp_right (((prices hn (ex_col C h1 h2)).1 rfl).1.trans ·)
  have p2 : ∀ {f}, f ≠ l → |(x f).1| = (2 : ℕ) → f = z ∨ 0.0241 ≤ F f := fun h1 h2 => (key h1 h2 (by norm_num)).imp_right (((prices hn (ex_col C h1 h2)).2.1 rfl).1.trans ·)
  have p3 : ∀ {f}, f ≠ l → |(x f).1| = (3 : ℕ) → f = z ∨ 0.0207 ≤ F f := fun h1 h2 => (key h1 h2 (by norm_num)).imp_right (((prices hn (ex_col C h1 h2)).2.2 rfl).1.trans ·)
  have n12 : (1 : ℕ) ≠ 2 := by norm_num
  have n13 : (1 : ℕ) ≠ 3 := by norm_num
  have n23 : (2 : ℕ) ≠ 3 := by norm_num
  have hs := sum_le E hv {u, u', v, v', w, w'}
  rw [Finset.sum_insert (by simp [u3, ne_col u4 v4 n12, ne_col u4 v5 n12, ne_col u4 w4 n13, ne_col u4 w5 n13]), Finset.sum_insert (by simp [ne_col u5 v4 n12, ne_col u5 v5 n12, ne_col u5 w4 n13, ne_col u5 w5 n13]),
    Finset.sum_insert (by simp [v3, ne_col v4 w4 n23, ne_col v4 w5 n23]), Finset.sum_insert (by simp [ne_col v5 w4 n23, ne_col v5 w5 n23]), Finset.sum_pair w3] at hs
  have := E.f0 z
  have q1 := p1 u1 u4
  have q2 := p1 u2 u5
  have q3 := p2 v1 v4
  have q4 := p2 v2 v5
  have q5 := p3 w1 w4
  have q6 := p3 w2 w5
  norm_num at q1 q2 q3 q4 q5 q6
  by_cases z1 : u = z
  · have r2 := q2.resolve_left fun h => u3 (z1.trans h.symm)
    have r3 := q3.resolve_left fun h => ne_col u4 v4 n12 (z1.trans h.symm)
    have r4 := q4.resolve_left fun h => ne_col u4 v5 n12 (z1.trans h.symm)
    have r5 := q5.resolve_left fun h => ne_col u4 w4 n13 (z1.trans h.symm)
    have r6 := q6.resolve_left fun h => ne_col u4 w5 n13 (z1.trans h.symm)
    linarith [E.f0 u]
  replace q1 := q1.resolve_left z1
  by_cases z2 : u' = z
  · have r3 := q3.resolve_left fun h => ne_col u5 v4 n12 (z2.trans h.symm)
    have r4 := q4.resolve_left fun h => ne_col u5 v5 n12 (z2.trans h.symm)
    have r5 := q5.resolve_left fun h => ne_col u5 w4 n13 (z2.trans h.symm)
    have r6 := q6.resolve_left fun h => ne_col u5 w5 n13 (z2.trans h.symm)
    linarith [E.f0 u']
  replace q2 := q2.resolve_left z2
  by_cases z3 : v = z
  · have r4 := q4.resolve_left fun h => v3 (z3.trans h.symm)
    have r5 := q5.resolve_left fun h => ne_col v4 w4 n23 (z3.trans h.symm)
    have r6 := q6.resolve_left fun h => ne_col v4 w5 n23 (z3.trans h.symm)
    linarith [E.f0 v]
  replace q3 := q3.resolve_left z3
  by_cases z4 : v' = z
  · have r5 := q5.resolve_left fun h => ne_col v5 w4 n23 (z4.trans h.symm)
    have r6 := q6.resolve_left fun h => ne_col v5 w5 n23 (z4.trans h.symm)
    linarith [E.f0 v']
  linarith [q4.resolve_left z4, E.f0 w, E.f0 w']

/-- **Any four of thirteen robots leave a follower that has not been paid**: the six followers four columns out or more are not paid. -/
theorem five (C : Fix col x y e l) (hn : n = 13) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (hv : ρ - 1 / 10 ≤ V) (hl : l ∉ P) (Q : Finset (Fin n)) (hQ : Q.card ≤ 4) : ∃ j, j ∉ Q ∧ j ≠ l ∧ j ∉ P := by
  obtain ⟨u, u', u1, u2, u3, u4, u5⟩ := at_col C (d := 4) (by norm_num) (by omega)
  obtain ⟨v, v', v1, v2, v3, v4, v5⟩ := at_col C (d := 5) (by norm_num) (by omega)
  obtain ⟨w, -, w1, -, -, w4, -⟩ := at_col C (d := 6) (by norm_num) (by omega)
  have n45 : (4 : ℕ) ≠ 5 := by norm_num
  have n46 : (4 : ℕ) ≠ 6 := by norm_num
  have n56 : (5 : ℕ) ≠ 6 := by norm_num
  have hT : ({u, u', v, v', w} : Finset (Fin n)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [u3, ne_col u4 v4 n45, ne_col u4 v5 n45, ne_col u4 w4 n46]), Finset.card_insert_of_notMem (by simp [ne_col u5 v4 n45, ne_col u5 v5 n45, ne_col u5 w4 n46]),
      Finset.card_insert_of_notMem (by simp [v3, ne_col v4 w4 n56]), Finset.card_pair (ne_col v5 w4 n56)]
  obtain ⟨j, j1, j2⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : Q.card < ({u, u', v, v', w} : Finset (Fin n)).card)
  have far : ∀ {f} {d : ℕ}, 4 ≤ d → |(x f).1| = d → f ∉ P := fun {f d} h1 h2 h3 => by
    obtain ⟨d', d1, -, d3⟩ := near C hn N E hv hl h3
    have : d' = d := by exact_mod_cast d3.symm.trans h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at j1
  rcases j1 with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, j2, u1, far le_rfl u4⟩
  · exact ⟨_, j2, u2, far le_rfl u5⟩
  · exact ⟨_, j2, v1, far (by norm_num) v4⟩
  · exact ⟨_, j2, v2, far (by norm_num) v5⟩
  · exact ⟨_, j2, w1, far (by norm_num) w4⟩

/-- **A follower of the first rank has its target above `V - 5/2`**, thirteen robots and a leader of the last rank: else two of them have cost two prices each, and one of the nearer followers is paid too. -/
theorem high (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (c3 : (palette col).card = 3) (hn : n = 13) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (rl : rr col l = 3) :
    ∃ p, p ≠ l ∧ rr col p = 1 ∧ V - 5 / 2 < (y p).2 := by
  by_contra hno
  push Not at hno
  have hv := S.ac.lv
  have cost : ∀ {f}, f ≠ l → rr col f = 1 → f ∈ P ∧ ((|(x f).1| = (1 : ℕ) ∧ 0.0527 ≤ F f) ∨ (|(x f).1| = (2 : ℕ) ∧ 0.0491 ≤ F f) ∨ (|(x f).1| = (3 : ℕ) ∧ 0.0427 ≤ F f)) := fun {f} h1 h2 => by
    have h := hno f h1 h2
    have lf : (y f).2 < rowOf col V f := by rw [SevenSpanMid.row_eq, h2]; push_cast; linarith
    have hP := low_paid S C h1 lf
    have hF := ((E.lo3 h1 h1 lf).2 h2).2 h
    obtain ⟨d, d1, d2, d3⟩ := near C hn N E hv S.ac.nl hP
    have p := prices hn d2
    refine ⟨hP, ?_⟩
    rcases d1 with rfl | rfl | rfl
    · have := p.1 rfl; exact .inl ⟨d3, by norm_num at *; linarith⟩
    · have := p.2.1 rfl; exact .inr (.inl ⟨d3, by norm_num at *; linarith⟩)
    · have := p.2.2 rfl; exact .inr (.inr ⟨d3, by norm_num at *; linarith⟩)
  -- a third paid follower, nearer than `g` and in the column `d`
  have third : ∀ {f g} {d dg : ℕ} {q : ℝ}, f ≠ g → g ∈ P → 1 ≤ d → d ≤ 3 → |(x g).1| = dg → d < dg → (∀ z, |(x z).1| = d → z ≠ f) → (∀ z, z ≠ l → |(x z).1| = d → q ≤ pr n e z 3) → F f + F g + q ≤ 1 / 10 :=
    fun {f g d dg q} fg hg d1 d3 h1 h2 h3 h4 => by
    obtain ⟨u, u', u1, u2, u3, u4, u5⟩ := at_col C (d := d) d1 (by omega)
    have lt : ∀ {z}, |(x z).1| = d → |(x z).1| < |(x g).1| := fun h => by rw [h, h1]; exact_mod_cast h2
    have fin : ∀ {z}, z ≠ l → |(x z).1| = d → z ∈ P → F f + F g + q ≤ 1 / 10 := fun {z} z1 z2 z3 => by
      have h := sum_le E hv {f, g, z}
      rw [Finset.sum_insert (by simp [fg, (h3 z z2).symm]), Finset.sum_pair (fun h => (lt z2).ne (by rw [h]))] at h
      linarith [(h4 z z1 z2).trans (E.inP z z3)]
    exact (N g hg u u' u1 u2 u3 (lt u4) (lt u5)).elim (fin u1 u4) (fin u2 u5)
  have q1 : ∀ z, z ≠ l → |(x z).1| = (1 : ℕ) → 0.0262 ≤ pr n e z 3 := fun z h1 h2 => ((prices hn (ex_col C h1 h2)).1 rfl).1
  have q2 : ∀ z, z ≠ l → |(x z).1| = (2 : ℕ) → 0.0241 ≤ pr n e z 3 := fun z h1 h2 => ((prices hn (ex_col C h1 h2)).2.1 rfl).1
  have t1 : ∀ {f g} {df dg : ℕ}, f ≠ g → g ∈ P → |(x f).1| = df → |(x g).1| = dg → 1 < df → 1 < dg → F f + F g + 0.0262 ≤ 1 / 10 := fun fg hg h1 h2 h3 h4 =>
    third fg hg le_rfl (by norm_num) h2 h4 (fun z hz => ne_col hz h1 h3.ne) q1
  have t2 : ∀ {f g}, f ≠ g → g ∈ P → |(x f).1| = (1 : ℕ) → |(x g).1| = (3 : ℕ) → F f + F g + 0.0241 ≤ 1 / 10 := fun fg hg h1 h2 =>
    third fg hg (d := 2) (by norm_num) (by norm_num) h2 (by norm_num) (fun z hz => ne_col hz h1 (by norm_num)) q2
  obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := two_of C (rl.trans c3.symm) (k := 1) le_rfl (by omega)
  have h := sum_le E hv {g₁, g₂}
  rw [Finset.sum_pair g3] at h
  obtain ⟨m1, a⟩ := cost g4 g5
  obtain ⟨m2, b⟩ := cost g6 g7
  rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
  · norm_num at a2 b2 h; linarith
  · norm_num at a2 b2 h; linarith
  · have := t2 g3 m2 a1 b1; norm_num at a2 b2 this; linarith
  · norm_num at a2 b2 h; linarith
  · have := t1 g3 m2 a1 b1 (by norm_num) (by norm_num); norm_num at a2 b2 this; linarith
  · have := t1 g3 m2 a1 b1 (by norm_num) (by norm_num); norm_num at a2 b2 this; linarith
  · have := t2 g3.symm m1 b1 a1; norm_num at a2 b2 this; linarith
  · have := t1 g3 m2 a1 b1 (by norm_num) (by norm_num); norm_num at a2 b2 this; linarith
  · have := t1 g3 m2 a1 b1 (by norm_num) (by norm_num); norm_num at a2 b2 this; linarith

/-- Two followers with the colour of a leader of the last rank: besides any robot there is one of the last rank. -/
theorem mates (rl : rr col l = 3) (h : ∃ g g', g ≠ g' ∧ (g ≠ l ∧ col g = col l) ∧ g' ≠ l ∧ col g' = col l) (i : Fin n) : ∃ g, g ≠ l ∧ g ≠ i ∧ rr col g = 3 := by
  obtain ⟨g, g', h1, ⟨h2, h3⟩, h4, h5⟩ := h
  have r : ∀ {f}, col f = col l → rr col f = 3 := fun h => by rw [← rl]; unfold rr; rw [h]
  by_cases hi : g = i
  · exact ⟨g', h4, fun h => h1 (hi.trans h.symm), r h5⟩
  · exact ⟨g, h2, hi, r h3⟩

end state

/-! ## The run -/

section run

variable {δ α c ρ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {l : Fin w.1.n} {s t t₀ : ℕ}

/-- **From the first `LastPhase` to the end, every odd `n ≥ 13`**, three colours, no hypothesis on the state.  For `n = 13` the leader has any rank and nothing is asked; for `n ≥ 15` a condition on the colours: if the leader has the last rank, two followers
have its colour.  Within `7 + SevenOddRank.time n (δ / α)` epochs the run is over or all robots rest. -/
theorem odd_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h13 : 13 ≤ w.1.n) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hK : w.1.n = 13 ∨ (rr w.1.col l = 3 → ∃ g g', g ≠ g' ∧ (g ≠ l ∧ w.1.col g = w.1.col l) ∧ g' ≠ l ∧ w.1.col g' = w.1.col l)) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  have h9 : 9 ≤ w.1.n := by omega
  obtain ⟨e, H⟩ := book_run hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨C, h⟩ := H t ht
  obtain ⟨Sd, V, P, q, k, F, I, D, N, E⟩ := h.resolve_left fun ⟨u, u1, u2, h⟩ => h.elim (hF u u1 u2).1 (hF u u1 u2).2
  obtain ⟨h0, i, M, hP⟩ := hL
  obtain ⟨-, S⟩ := SevenOddFinal.last_rows I Sd D N C c3 h9 h0 hP
  obtain rfl := SevenOddFinal.none_called I h0
  rcases SevenOddFinal.last_ends_of hδ hr ho h9 c3 hEn hl hs ht C I.lv (I.top C) S with h | h
  · exact h
  have H5 : ∀ Q : Finset (Fin w.1.n), Q.card ≤ 4 → ∃ j, j ∉ Q ∧ j ≠ q ∧ j ∉ P := fun Q hQ => by
    by_cases h13' : w.1.n = 13
    · exact five C h13' N (by rw [c3] at E; exact E) I.lv I.nl Q hQ
    · obtain ⟨z, hz⟩ := ho
      exact spare_of C c3 (by omega) I.nl (by linarith [I.pay, I.lv]) Q hQ
  have rl := h.1.trans c3
  have E' := second C c3.ge E h.1
  rw [c3] at E E'
  refine two_ends_low hδ hr ho h9 c3 hEn hl (hs.trans ht) C S ?_ (.inr ⟨fixed_of S C H5, fun u => ?_⟩) h
  · exact hK.imp (fun hn => high S C c3 hn N E rl) fun hK => mates rl (hK rl)
  · obtain ⟨p, p1, p2, p3, p4⟩ := E' u
    exact ⟨p, p1, p2, p3, by push_cast at p4; linarith⟩

/-- **Item (1): from the first `LastPhase` to the end, thirteen robots**, three colours, a leader of any rank and no hypothesis on the state: within `7 + SevenOddRank.time n (δ / α)` epochs the run is over or all robots rest. -/
theorem thirteen_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : w.1.n = 13) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T :=
  odd_ends hδ hr (by rw [hn]; decide) hn.ge c3 hEn hl hs hD ht hF hL (.inl hn)

/-- **The statement of `SevenOddDrain.LooseDrain` for one odd `n ≥ 13` and three colours**, a leader of any rank; for `n ≥ 15` every colour is used by at least three robots.  The last two hypotheses of `LooseDrain` are not needed; the constant is
`156 n + 88`. -/
theorem drain_odd (n : ℕ) (ho : Odd n) (h13 : 13 ≤ n) : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = n → (palette w.1.col).card = 3 →
    (n = 13 ∨ ∀ i, ∃ j j', j ≠ j' ∧ (j ≠ i ∧ w.1.col j = w.1.col i) ∧ j' ≠ i ∧ w.1.col j' = w.1.col i) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
      ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  refine ⟨156 * n + 88, fun δ hδ w hwn c3 hK r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  subst hwn
  have hn : 5 ≤ w.1.n := by omega
  rw [show (156 * w.1.n + 88) * epochs δ w.1 = 108 * w.1.n * epochs δ w.1 + (48 * w.1.n + 88) * epochs δ w.1 by ring] at hT
  obtain ⟨m, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  have hE := epochs_earlier h2 (epochs_fewer e1 (SevenOddCount.steps_le hδ hEn.framed.1 hn hEn.size))
  rcases SevenOddCount.drop_last hδ hr ho (by omega) c3 hEn hH.lead h1 hD hE with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h3, h4⟩
  · exact ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  obtain ⟨v, -, h⟩ := odd_ends hδ hr ho h13 c3 hEn hH.lead h1 hD u1 h3 h4 (hK.imp_right fun h _ => h l)
  obtain ⟨u', g1, g2, g3⟩ := h T (epochs_earlier u2 (epochs_fewer e2 (SevenOddFinal.time_le hδ hEn.framed.1 hn hEn.size)))
  exact ⟨_, u', (h1.trans u1).trans g1, g2, g3⟩

/-- **`SevenOddDrain.LooseDrain` for `n = 13` and three colours, a leader of any rank**, with no other hypothesis.  The constant is `156 * 13 + 88 = 2116`. -/
theorem drain_thirteen : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 13 → (palette w.1.col).card = 3 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
      ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  obtain ⟨K, h⟩ := drain_odd 13 (by decide) le_rfl
  exact ⟨K, fun δ hδ w hn c3 => h δ hδ w hn c3 (.inl rfl)⟩

end run

end SevenOddThirteen

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
