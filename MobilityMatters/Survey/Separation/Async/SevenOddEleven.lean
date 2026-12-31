module

public import MobilityMatters.Survey.Separation.Async.SevenOddTwoOff

/-!
# Seventh revision, eleven robots, three colours: the run ends from the first `LastPhase`, and `LooseDrain` for `n = 11`

Hub task 7603, after task 7600 (`SevenOddTwoOff.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last
signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.  The ledger, the prices and the numbers of epochs are
ours and are not in the paper.

* **Item (1), `n = 11`, in full** (`eleven_ends`): from the first `LastPhase` after `Dropped` the run is over or all robots rest within `7 + SevenOddRank.time n (δ / α)` epochs, for a leader of any rank and with no hypothesis on the state.
* **Item (3), `n = 11` only** (`drain_eleven`): the statement of `SevenOddDrain.LooseDrain` for eleven robots and three colours, **a leader of any rank**.  The constant is `1804`.
* **Item (2), `n = 13`, and item (3) for odd `n ≥ 13`**: now proved in `SevenOddThirteen.lean` (`thirteen_ends`, `odd_ends`) for a leader of the last rank, the latter under a condition on the colours (two followers of the leader's colour if it has the last rank).  The only case left open there is odd `n ≥ 15` with a last-rank leader and only one follower of its colour.

## Why

`SevenOddTwoOff.two_ends` asks for two followers before the last rank on their rows.  For eleven robots the prices do not give this.  `SevenOddTwoOff.two_ends_of` asks for less, and the ledger `Fee` gives it.  *Low*: the target is below the row.

*A paid follower is at most two columns from the middle* (`near`).  By `Nest`, a paid one three columns out has all but one of the four nearer followers paid too; the four cost `.107` at least, more than `1/10`.  So the followers three, four and five
columns out are not low.

*Besides any robot two others never leave their rows* (`fixed`).  In the final phase a follower of the last rank goes down only if it is nearest to the middle in its rank.  If a follower three columns out has the last rank, all those four and five columns out stay on
their rows.  Else the two that are three columns out are before the last rank and not low, and one of those further out is a third.

*Some follower of the first rank has its target above `V - 5/2`* (`high`).  Else two of the first rank have cost two prices each, `.112` at least.

*Besides any robot a follower before the last rank has its target above the last row* (`second`).  Else three of them are on the last row, one of the first rank among them.  That one has cost two prices, and not all three are two columns out: `.114` at least.

Prices of eleven robots (floating point; `d` columns from the middle; `prices` has the lower bounds that are used):

| `d` | 1 | 2 | 3 |
|---|---|---|---|
| the last rank, least price | .0308 | .0275 | .0219 |
| the second rank | .0314 | .0289 | |

## What is open, and why

*Thirteen robots.*  Only `second` fails, by about `.0001`: three followers on the last row, one of the first rank two columns out, one two columns out and one next to the middle, cost `.0999` (floating point).  Whether a run after an `Entry` comes to such a state is
not known.  The ledger charges a follower of the second rank on the last row one price only, because the next ray of the leader can be the one for the right rank of the same follower.  This is settled in `SevenOddThirteen.second`, which proves `second` for every `n` and without prices: a follower gets a target on the last row only by a wrong call, which is paid, and the level has gone down strictly since then.

*Fifteen robots and more.*  Also `high` cannot follow from the prices: two followers of the first rank, one next to the middle and one two columns out, both at `V - 5/2` or lower, cost about `.09`.

These are places where the proof stops.  They are not counterexamples; no run was searched for.

## Status

`Fix`: as in `SevenOddHeld`.  `Ledger`: `Fix`, `n = 11`, `Nest`, `Fee` with no call pending.  `State`: `Ledger`, `Last`, three colours, a leader of the last rank.  `Run`: `0 < δ`, an admitted run, three colours, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s`
with `Dropped` for the row `ρ`.  `First`: `t ≥ t₀`, `LastPhase` at `t`, and the run neither over nor in `LastPhase` between `t₀` and `t`.

| statement | status | hypotheses |
|---|---|---|
| `prices` | PROVED | `n = 11`, the distance of the column |
| `sum_le` | PROVED | `Fee` with no call pending, `ρ - 1/10 ≤ V`; any `n` |
| `near` | PROVED | `Ledger`, `ρ - 1/10 ≤ V`, the leader is not paid |
| `low_cost` | PROVED | `Ledger`, `Last`, a low follower |
| `high`, `second` | PROVED | `State` |
| `fixed` | PROVED | `State` without the rank of the leader and the number of colours |
| `eleven_ends` (item (1)) | PROVED | `Run`, `First`, `n = 11` |
| `drain_eleven` (item (3), `n = 11`) | PROVED | `0 < δ`, an admitted run, `n = 11`, three colours, an `Entry`, `Held` |
| item (2): `n = 13`, a leader of the last rank | PROVED in `SevenOddThirteen.lean` (`thirteen_ends`) | |
| item (3): odd `n ≥ 13`, a leader of the last rank | PROVED in `SevenOddThirteen.lean` (`drain_thirteen`, `drain_odd`); `odd_ends` under a condition on the colours | |
| that `TwoOff` occurs, or does not, after an `Entry` | OPEN | |

## Limits

* Exactly three colours.  "All robots rest" is said of one moment, as in `Soon`.  No search was run.
* Import closure: 164 modules of this library with this file (limit 175).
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

namespace SevenOddEleven

open SevenSpan (plc tgt)
open SevenSpanMid (rr row_eq rr_one)
open SevenOddHeld (Fix)
open SevenOddEnter (Entry Soon Held)
open SevenOddWrongCalls (LastPhase)
open SevenRowRest (Dropped)
open SevenOddFinal (Nest Last TwoOff dist at_col)
open SevenOddRank (time Px)
open SevenOddBottom (two_of)
open SevenOddTwoOff (pr pr_mid Fee low_paid low_rank two_ends_of book_run)

section numbers

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b c g : Fin n} {ρ V : ℝ} {k : ℕ} {P : Finset (Fin n)} {F : Fin n → ℝ}

/-- **The prices of eleven robots**, in the first three columns from the middle. -/
theorem prices (hn : n = 11) {d : ℕ} (hd : |((e j : ℕ) : ℝ) - half n| = d) :
    (d = 1 → 0.0307 ≤ pr n e j 3 ∧ 0.0313 ≤ pr n e j 2) ∧ (d = 2 → 0.0273 ≤ pr n e j 3 ∧ 0.0287 ≤ pr n e j 2) ∧ (d = 3 → 0.0217 ≤ pr n e j 3) := by
  have hn : (n : ℝ) = 11 := by exact_mod_cast hn
  have t1 : Real.pi / ((n : ℝ) * (3 : ℕ)) ≤ 0.095203 := by rw [hn, div_le_iff₀ (by positivity)]; push_cast; linarith [Real.pi_lt_d4]
  have t2 : 0.095196 ≤ Real.pi / ((n : ℝ) * (3 : ℕ)) := by rw [hn, le_div_iff₀ (by positivity)]; push_cast; linarith [Real.pi_gt_d4]
  have hm := fun k => pr_mid (e := e) hd k
  generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t at *
  have s1 : 0.04757 ≤ Real.sin (t / 2) := by
    have b := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
    have : (t / 2) ^ 3 ≤ 0.0476015 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    norm_num at this ⊢; linarith
  -- the cosine by twice the half of the angle
  have fin : ∀ z u c b : ℝ, 0 ≤ z → z ≤ 2 * u → u ≤ 1 → 0 ≤ c → c ≤ 2 * (1 - u ^ 2 / 2) ^ 2 - 1 → b ≤ 2 / 3 * (0.04757 * c) → b ≤ 2 / 3 * (Real.sin (t / 2) * Real.cos z) := fun z u c b z0 z1 u1 c0 h hb => by
    have a1 := Real.one_sub_sq_div_two_le_cos (x := z / 2)
    have a2 : (z / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a3 : u ^ 2 ≤ 1 := pow_le_one₀ (by linarith) u1
    have a5 := pow_le_pow_left₀ (by linarith) (by linarith : 1 - u ^ 2 / 2 ≤ Real.cos (z / 2)) 2
    have a6 := Real.cos_two_mul (z / 2)
    rw [show 2 * (z / 2) = z by ring] at a6
    have := mul_le_mul s1 (by linarith : c ≤ Real.cos z) c0 (by linarith)
    linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h
  · rw [hm, hm]; push_cast
    exact ⟨fin _ 0.119004 0.9715 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fin _ 0.071403 0.9897 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [hm, hm]; push_cast
    exact ⟨fin _ 0.261809 0.8645 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fin _ 0.214207 0.909 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [hm]; push_cast
    exact fin _ 0.404613 0.685 _ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The ledger over a set of followers. -/
theorem sum_le (E : Fee col y e l ρ V P l F) (hv : ρ - 1 / 10 ≤ V) (s : Finset (Fin n)) : ∑ j ∈ s, F j ≤ 1 / 10 := by
  linarith [E.pay, Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun j _ _ => E.f0 j]

/-- **A paid follower of eleven robots is at most two columns from the middle.** -/
theorem near (C : Fix col x y e l) (hn : n = 11) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (hv : ρ - 1 / 10 ≤ V) (hl : l ∉ P) (ha : a ∈ P) :
    ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ |((e a : ℕ) : ℝ) - half n| = d ∧ |(x a).1| = d := by
  have ex : ∀ {j} {d : ℕ}, |(x j).1| = d → j ≠ l → |((e j : ℕ) : ℝ) - half n| = d := fun {j d} h hj => by
    obtain ⟨d', -, -, d3, d4⟩ := dist C hj
    rw [d3, ← d4, h]
  obtain ⟨u, u', u1, u2, u3, u4, u5⟩ := at_col C (d := 1) (by norm_num) (by omega)
  obtain ⟨v, v', v1, v2, v3, v4, v5⟩ := at_col C (d := 2) (by norm_num) (by omega)
  have ne : ∀ {f g} {d d' : ℕ}, |(x f).1| = d → |(x g).1| = d' → d ≠ d' → f ≠ g := fun h1 h2 h h' => h (by rw [h', h2] at h1; exact_mod_cast h1.symm)
  -- nobody three columns out: all but one of the four nearer followers are paid too
  have far : ∀ {b}, b ∈ P → |(x b).1| = (3 : ℕ) → False := fun {b} hb h3 => by
    have bl : b ≠ l := fun h => hl (h ▸ hb)
    have Fb := ((prices hn (ex h3 bl)).2.2 rfl).trans (E.inP b hb)
    have lt1 : ∀ {f}, |(x f).1| = (1 : ℕ) → |(x f).1| < |(x b).1| := fun h => by rw [h, h3]; norm_num
    have lt2 : ∀ {f}, |(x f).1| = (2 : ℕ) → |(x f).1| < |(x b).1| := fun h => by rw [h, h3]; norm_num
    have p1 : ∀ {f}, |(x f).1| = (1 : ℕ) → f ≠ l → f ∈ P → 0.0307 ≤ F f := fun h h' hP => ((prices hn (ex h h')).1 rfl).1.trans (E.inP _ hP)
    have p2 : ∀ {f}, |(x f).1| = (2 : ℕ) → f ≠ l → f ∈ P → 0.0273 ≤ F f := fun h h' hP => ((prices hn (ex h h')).2.1 rfl).1.trans (E.inP _ hP)
    have q1 := (N b hb u u' u1 u2 u3 (lt1 u4) (lt1 u5)).imp (p1 u4 u1) (p1 u5 u2)
    have q2 := (N b hb v v' v1 v2 v3 (lt2 v4) (lt2 v5)).imp (p2 v4 v1) (p2 v5 v2)
    have q3 := (N b hb u v u1 v1 (ne u4 v4 (by norm_num)) (lt1 u4) (lt2 v4)).imp (p1 u4 u1) (p2 v4 v1)
    have q4 := (N b hb u v' u1 v2 (ne u4 v5 (by norm_num)) (lt1 u4) (lt2 v5)).imp (p1 u4 u1) (p2 v5 v2)
    have q5 := (N b hb u' v u2 v1 (ne u5 v4 (by norm_num)) (lt1 u5) (lt2 v4)).imp (p1 u5 u2) (p2 v4 v1)
    have q6 := (N b hb u' v' u2 v2 (ne u5 v5 (by norm_num)) (lt1 u5) (lt2 v5)).imp (p1 u5 u2) (p2 v5 v2)
    have h := sum_le E hv {u, u', v, v', b}
    rw [Finset.sum_insert (by simp [u3, ne u4 v4, ne u4 v5, ne u4 h3]), Finset.sum_insert (by simp [ne u5 v4, ne u5 v5, ne u5 h3]), Finset.sum_insert (by simp [v3, ne v4 h3]), Finset.sum_pair (ne v5 h3 (by norm_num))] at h
    have z1 := E.f0 u
    have z2 := E.f0 u'
    have z3 := E.f0 v
    have z4 := E.f0 v'
    norm_num at Fb q1 q2 q3 q4 q5 q6
    rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> rcases q3 with q3 | q3 <;> rcases q4 with q4 | q4 <;> rcases q5 with q5 | q5 <;> rcases q6 with q6 | q6 <;> linarith
  obtain ⟨d, d1, d2, d3, d4⟩ := dist C fun h : a = l => hl (h ▸ ha)
  have hd : (d = 1 ∨ d = 2) ∨ d = 3 ∨ 3 < d := by omega
  rcases hd with h | rfl | h
  · exact ⟨d, h, d3, d4⟩
  · exact (far ha d4).elim
  · obtain ⟨w, w', w1, w2, w3, w4, w5⟩ := at_col C (d := 3) (by norm_num) (by omega)
    have h : ((3 : ℕ) : ℝ) < d := by exact_mod_cast h
    exact ((N a ha w w' w1 w2 w3 (by rw [w4, d4]; exact h) (by rw [w5, d4]; exact h)).elim (far · w4) (far · w5)).elim

/-- **What a low follower has cost**: at least the last price; two prices if it is of the first rank and at `V - 5/2` or lower. -/
theorem low_cost (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (hn : n = 11) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (ha : a ≠ l) (la : (y a).2 < rowOf col V a) :
    (|(x a).1| = 2 ∨ 0.0307 ≤ F a) ∧ 0.0273 ≤ F a ∧ (rr col a = 1 → (y a).2 ≤ V - 5 / 2 → (|(x a).1| = 2 ∨ 0.062 ≤ F a) ∧ 0.056 ≤ F a) := by
  obtain ⟨d, d1, d2, d3⟩ := near C hn N E S.ac.lv S.ac.nl (low_paid S C ha la)
  obtain ⟨h1, h2⟩ := E.lo3 ha ha la
  have p := prices hn d2
  rcases d1 with rfl | rfl
  · obtain ⟨p1, p2⟩ := p.1 rfl
    norm_num at p1 p2 ⊢
    exact ⟨.inr (by linarith), by linarith, fun r h => by have := (h2 r).2 h; exact ⟨.inr (by linarith), by linarith⟩⟩
  · obtain ⟨p1, p2⟩ := p.2.1 rfl
    norm_num at p1 p2 d3 ⊢
    exact ⟨.inl d3, by linarith, fun r h => by have := (h2 r).2 h; exact ⟨.inl d3, by linarith⟩⟩

/-- **A follower of the first rank has its target above `V - 5/2`.** -/
theorem high (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (c3 : (palette col).card = 3) (hn : n = 11) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (rl : rr col l = 3) :
    ∃ p, p ≠ l ∧ rr col p = 1 ∧ V - 5 / 2 < (y p).2 := by
  by_contra hno
  push Not at hno
  obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := two_of C (rl.trans c3.symm) (k := 1) le_rfl (by omega)
  have key : ∀ {f}, f ≠ l → rr col f = 1 → 0.056 ≤ F f := fun {f} h1 h2 => by
    have h := hno f h1 h2
    exact ((low_cost S C hn N E h1 (by rw [row_eq, h2]; push_cast; linarith)).2.2 h2 h).2
  have h := sum_le E S.ac.lv {g₁, g₂}
  rw [Finset.sum_pair g3] at h
  have a := key g4 g5
  have b := key g6 g7
  norm_num at a b h; linarith

/-- **Besides any robot a follower before the last rank has its target above the last row.** -/
theorem second (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (c3 : (palette col).card = 3) (hn : n = 11) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (rl : rr col l = 3) (u : Fin n) :
    ∃ p, p ≠ l ∧ p ≠ u ∧ rr col p < 3 ∧ V - 7 / 2 < (y p).2 := by
  by_contra hno
  push Not at hno
  have lo : ∀ {f}, f ≠ l → f ≠ u → rr col f < 3 → (y f).2 < rowOf col V f := fun {f} h1 h2 h3 => by
    have h := hno f h1 h2 h3
    have : ((rr col f : ℕ) : ℝ) + 1 ≤ 3 := by exact_mod_cast h3
    rw [row_eq]; linarith
  -- three on the last row, one of the first rank, cost too much
  have key : ∀ {a b c}, a ≠ l → b ≠ l → c ≠ l → a ≠ u → b ≠ u → c ≠ u → a ≠ b → a ≠ c → b ≠ c → rr col a = 1 → rr col b < 3 → rr col c < 3 → False := fun {a b c} a1 b1 c1 a2 b2 c2 h1 h2 h3 ra rb rc => by
    obtain ⟨p1, p2⟩ := (low_cost S C hn N E a1 (lo a1 a2 (by omega))).2.2 ra (by linarith [hno a a1 a2 (by omega)])
    obtain ⟨q1, q2, -⟩ := low_cost S C hn N E b1 (lo b1 b2 rb)
    obtain ⟨r1, r2, -⟩ := low_cost S C hn N E c1 (lo c1 c2 rc)
    have h := sum_le E S.ac.lv {a, b, c}
    rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3] at h
    norm_num at p1 p2 q1 q2 r1 r2 h
    rcases p1 with p1 | p1
    · rcases q1 with q1 | q1
      · rcases r1 with r1 | r1
        · exact SevenOddSink.three_far C a1 b1 c1 h1 h2 h3 (p1.trans q1.symm) (p1.trans r1.symm)
        · linarith
      · linarith
    · linarith
  have rlc : rr col l = (palette col).card := rl.trans c3.symm
  obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := two_of C rlc (k := 1) le_rfl (by omega)
  obtain ⟨h₁, h₂, e3, ⟨e4, e5⟩, e6, e7⟩ := two_of C rlc (k := 2) (by norm_num) (by omega)
  have ne : ∀ {f g : Fin n}, rr col f = 1 → rr col g = 2 → f ≠ g := fun h1 h2 h => by rw [h, h2] at h1; omega
  by_cases a1 : g₁ = u
  · subst a1
    exact key g6 e4 e6 g3.symm (ne g5 e5).symm (ne g5 e7).symm (ne g7 e5) (ne g7 e7) e3 g7 (by omega) (by omega)
  by_cases a3 : h₁ = u
  · subst a3
    by_cases a2 : g₂ = h₁
    · exact ne g7 e5 a2
    · exact key g4 g6 e6 a1 a2 e3.symm g3 (ne g5 e7) (ne g7 e7) g5 (by omega) (by omega)
  by_cases a2 : g₂ = u
  · subst a2
    exact key g4 e4 e6 a1 a3 (ne g7 e7).symm (ne g5 e5) (ne g5 e7) e3 g5 (by omega) (by omega)
  · exact key g4 g6 e4 a1 a2 a3 g3 (ne g5 e5) (ne g7 e5) g5 (by omega) (by omega)

/-- **Besides any robot two others never leave their rows**: a follower before the last rank that is not low, or one of the last rank that is not nearest to the middle (`SevenOddRank.Px`).  They are three columns out or more. -/
theorem fixed (S : Last col x y e l i ρ V P k) (C : Fix col x y e l) (hn : n = 11) (N : Nest x l P) (E : Fee col y e l ρ V P l F) (u : Fin n) :
    ∃ f f', f ≠ f' ∧ (f ≠ u ∧ Px col x l (Finset.univ.filter fun j => j ≠ l ∧ (y j).2 < rowOf col V j) f) ∧ f' ≠ u ∧ Px col x l (Finset.univ.filter fun j => j ≠ l ∧ (y j).2 < rowOf col V j) f' := by
  set B := Finset.univ.filter fun j => j ≠ l ∧ (y j).2 < rowOf col V j
  have r3 : ∀ j, rr col j ≤ (palette col).card := fun j => rk_le _ _
  have out : ∀ {f} {d : ℕ}, 3 ≤ d → |(x f).1| = d → f ∉ B := fun {f d} hd h hB => by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hB
    obtain ⟨d', d1, -, d3⟩ := near C hn N E S.ac.lv S.ac.nl (low_paid S C h1 h2)
    have : d' = d := by exact_mod_cast d3.symm.trans h
    omega
  have before : ∀ {f} {d : ℕ}, 3 ≤ d → |(x f).1| = d → f ≠ l → rr col f ≠ (palette col).card → Px col x l B f := fun {f d} hd h h1 h2 => ⟨h1, .inl ⟨out hd h, lt_of_le_of_ne (r3 f) h2⟩⟩
  have behind : ∀ {f g} {d d' : ℕ}, 3 ≤ d → |(x f).1| = d → f ≠ l → |(x g).1| = d' → d' < d → g ≠ l → rr col g = (palette col).card → Px col x l B f := fun {f g d d'} hd h h1 h2 h3 h4 h5 => by
    by_cases hf : rr col f = (palette col).card
    · exact ⟨h1, .inr ⟨hf, g, h4, h5, by rw [h, h2]; exact_mod_cast h3⟩⟩
    · exact before hd h h1 hf
  have three : ∀ {a b c}, a ≠ b → a ≠ c → b ≠ c → Px col x l B a → Px col x l B b → Px col x l B c → ∃ f f', f ≠ f' ∧ (f ≠ u ∧ Px col x l B f) ∧ f' ≠ u ∧ Px col x l B f' := fun {a b c} h1 h2 h3 ha hb hc => by
    by_cases hau : a = u
    · subst hau; exact ⟨b, c, h3, ⟨h1.symm, hb⟩, h2.symm, hc⟩
    by_cases hbu : b = u
    · subst hbu; exact ⟨a, c, h2, ⟨h1, ha⟩, h3.symm, hc⟩
    · exact ⟨a, b, h1, ⟨hau, ha⟩, hbu, hb⟩
  have ne : ∀ {f g} {d d' : ℕ}, |(x f).1| = d → |(x g).1| = d' → d ≠ d' → f ≠ g := fun h1 h2 h h' => h (by rw [h', h2] at h1; exact_mod_cast h1.symm)
  obtain ⟨w, w', w1, w2, w3, w4, w5⟩ := at_col C (d := 3) (by norm_num) (by omega)
  obtain ⟨z, z', z1, z2, z3, z4, z5⟩ := at_col C (d := 4) (by norm_num) (by omega)
  obtain ⟨v, -, v1, -, -, v4, -⟩ := at_col C (d := 5) (by norm_num) (by omega)
  have all : ∀ {g}, g ≠ l → |(x g).1| = (3 : ℕ) → rr col g = (palette col).card → ∃ f f', f ≠ f' ∧ (f ≠ u ∧ Px col x l B f) ∧ f' ≠ u ∧ Px col x l B f' := fun h1 h2 h3 =>
    three z3 (ne z4 v4 (by norm_num)) (ne z5 v4 (by norm_num)) (behind (by norm_num) z4 z1 h2 (by norm_num) h1 h3) (behind (by norm_num) z5 z2 h2 (by norm_num) h1 h3) (behind (by norm_num) v4 v1 h2 (by norm_num) h1 h3)
  by_cases h1 : rr col w = (palette col).card
  · exact all w1 w4 h1
  by_cases h2 : rr col w' = (palette col).card
  · exact all w2 w5 h2
  have a1 := before le_rfl w4 w1 h1
  have a2 := before le_rfl w5 w2 h2
  by_cases h3 : rr col z = (palette col).card
  · exact three w3 (ne w4 v4 (by norm_num)) (ne w5 v4 (by norm_num)) a1 a2 (behind (by norm_num) v4 v1 z4 (by norm_num) z1 h3)
  · exact three w3 (ne w4 z4 (by norm_num)) (ne w5 z4 (by norm_num)) a1 a2 (before (by norm_num) z4 z1 h3)

end numbers

/-! ## The run -/

section run

variable {δ α c ρ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {l : Fin w.1.n} {s t t₀ : ℕ}

/-- **Item (1): from the first `LastPhase` to the end, eleven robots**, three colours, a leader of any rank and no hypothesis on the state: within `7 + SevenOddRank.time n (δ / α)` epochs the run is over or all robots rest. -/
theorem eleven_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : w.1.n = 11) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ ∀ T, r.EpochsBetween (7 + time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  have ho : Odd w.1.n := by rw [hn]; decide
  have h9 : 9 ≤ w.1.n := by omega
  obtain ⟨e, H⟩ := book_run hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨C, h⟩ := H t ht
  obtain ⟨Sd, V, P, q, k, F, I, D, N, E⟩ := h.resolve_left fun ⟨u, u1, u2, h⟩ => h.elim (hF u u1 u2).1 (hF u u1 u2).2
  obtain ⟨h0, i, M, hP⟩ := hL
  obtain ⟨-, S⟩ := SevenOddFinal.last_rows I Sd D N C c3 h9 h0 hP
  obtain rfl := SevenOddFinal.none_called I h0
  rcases SevenOddFinal.last_ends_of hδ hr ho h9 c3 hEn hl hs ht C I.lv (I.top C) S with h | h
  · exact h
  · rw [c3] at E
    have rl := h.1.trans c3
    exact two_ends_of hδ hr ho h9 c3 hEn hl (hs.trans ht) C S (high S C c3 hn N E rl) (.inr ⟨fixed S C hn N E, second S C c3 hn N E rl⟩) h

/-- **Item (3) for eleven robots: `SevenOddDrain.LooseDrain` for `n = 11` and three colours, a leader of any rank.**  The last two hypotheses of `LooseDrain` are not needed; the constant is `156 * 11 + 88 = 1804`. -/
theorem drain_eleven : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 11 → (palette w.1.col).card = 3 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
      ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  refine ⟨156 * 11 + 88, fun δ hδ w h11 c3 r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  have ho : Odd w.1.n := by rw [h11]; decide
  have hn : 5 ≤ w.1.n := by omega
  rw [← h11, show (156 * w.1.n + 88) * epochs δ w.1 = 108 * w.1.n * epochs δ w.1 + (48 * w.1.n + 88) * epochs δ w.1 by ring] at hT
  obtain ⟨m, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  have hE := epochs_earlier h2 (epochs_fewer e1 (SevenOddCount.steps_le hδ hEn.framed.1 hn hEn.size))
  rcases SevenOddCount.drop_last hδ hr ho (by omega) c3 hEn hH.lead h1 hD hE with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h3, h4⟩
  · exact ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  obtain ⟨v, -, h⟩ := eleven_ends hδ hr h11 c3 hEn hH.lead h1 hD u1 h3 h4
  obtain ⟨u', g1, g2, g3⟩ := h T (epochs_earlier u2 (epochs_fewer e2 (SevenOddFinal.time_le hδ hEn.framed.1 hn hEn.size)))
  exact ⟨_, u', (h1.trans u1).trans g1, g2, g3⟩

end run

end SevenOddEleven

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
