module

public import MobilityMatters.Survey.TreasureHunt.LinePebblesModel
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Infix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# `O(d log d)` with `O(log log d)` pebbles, and the matching lower bound (hub task #6472)

Proofs over the accepted hand-written model `Survey/TreasureHunt/LinePebblesModel.lean`. No statement
is changed.

| Source ([Dobrev2026Pebbles]) | Lean name | Status |
|---|---|---|
| R0: `O(d log d)` moves with `O(log log d)` pebbles (abstract p. 253; Thm 2 p. 266; text after Thm 7, p. 268) | `r0Supply_holds : r0Supply` | PROVED (own construction) |
| Thm 8 (p. 268; proof omitted in the source): `Ω(d log d)` with an unlimited bag | `thm8Lower_holds : thm8Lower` | PROVED (own proof) |
| OPT time `Θ(d log d)`, the conjunction of the two | `optTimeConditional_holds : optTimeConditional` | PROVED (the lower half is for the unlimited bag, as in the source) |

## Theorem 8 (`namespace Lower`)

The source names a crossing-sequence argument and omits it. Let `T` be the first visit of `-d`, after a
visit of `d` (the other order is the mirror image, `mirror_run`). The crossing word of the boundary
between `x` and `x + 1` is the list of the states after its crossings up to `T`. If two boundaries
`0 ≤ x < y < d` had equal words, then cutting the cells `x + 1, …, y` out of the run would give a run of
the same controller from the same empty tape, hence by determinism the same run, and it would reach
`-d` before `T` (`cut`). So the `d` words are distinct words over `K` letters. Their total length is at
most `T` (`sum_word`), and few words are short (`short_words`), so `d log d ≤ 4 K T` (`count`).

## The upper bound (`namespace Machine`, `Window`, `Algo`)

* `Machine`: a one-head machine whose symbols are coded by `c` cells runs on a finite-state agent with at
  most `3c + 2` moves per step. If the machine keeps the number of pebbles, the bag is never empty when a
  pebble is placed (`machine_step`, `sim_run`).
* `Window`: the agent carries a window of `n` columns. Column `j` holds the spare pebbles `A_j`, `B_j` and
  two bits each of a counter `X` and a limit `V`. The column of a pebble on the ground is its name (the
  flavours of p. 257). A sweep of the window costs `2n + 2` steps, a shift by one block at most `5n²`.
* `Algo`: a run of level `0` moves the window by `N₀ = V` blocks, counted by `X`. A run of level `i + 1`
  consists of runs of level `i`, which move in turn the window and the pebble `A_i`, whose distance from
  the window grows by one each time. It ends when a run arrives at `A_i`, after `Nᵢ₊₁ = Nᵢ (Nᵢ + 1)`
  blocks (`level`). The cost is at most `13 · 2ⁱ` operations per block (`CC_le`).
* A round runs level `n` to the right of the origin and back, then to the left and back, and replaces `V`
  by `V + ⌊V / 2ⁿ⌋ + 1` (`round`). The lengths of the rounds grow by a factor of at least `3/2`
  (`NN_step`), and by at most `243` once `4 V ≥ 2ⁿ` (`NN_next`).
* With `n 2ⁿ ≤ 8 log d` (`choice`) the total is `O(n 2ⁿ d) = O(d log d)`. The supply is `10 n` pebbles; the
  agent learns `n` by laying out the window until the bag is empty (`started`).

## Declared deviations

* The construction is not the source's `RecCounter` (pp. 262-266). Lemma 6 (p. 265-266) bounds the
  overhead of `i` levels by `O(10ⁱ d₀)`, and #892 records a concern about the resulting factor for
  `i ~ log₄ log d`. We do not use or judge that bound. Here a level doubles the overhead and doubles
  `log N`, so the overhead stays proportional to `log d`.
* As in the statement `r0Supply`, the controller is one and the supply `k(d)` depends on `d`. Nothing is
  claimed for a fixed supply and all `d`. For `d < 2` the schedule is `0`.
* Constants are not optimised: `C = 3000000` in `r0Supply_holds`, `c = 4K` in `thm8Lower_holds`.
* Theorem 8 is proved for the unlimited bag only (`hasSupply none`), as stated in the model file.
-/

namespace MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesSupply

open MobilityMatters.Assemble.GraphAgents.FiniteStateAgent
open MobilityMatters.Survey.TreasureHunt.Models.LinePebbles

set_option linter.unusedSectionVars false

namespace Lower

variable {K : ℕ}

/-! ## Theorem 8: crossing words -/

/-- A step changes only the present cell. -/
theorem step_other (A : FSAgent K) (c : FConf K) {z : ℤ} (hz : z ≠ c.pos) :
    z ∈ (fstep A none c).tape ↔ z ∈ c.tape := by
  unfold fstep
  split
  · rfl
  · simp only [fact, newTape, hasSupply, ite_true]
    split <;> simp [hz]

/-- Two configurations with the same state and the same present cell act alike. -/
theorem step_same (A : FSAgent K) {c c' : FConf K} (hs : c.state = c'.state)
    (hh : c.halted = c'.halted) (hm : c.pos ∈ c.tape ↔ c'.pos ∈ c'.tape) :
    (fstep A none c).state = (fstep A none c').state ∧
    (fstep A none c).halted = (fstep A none c').halted ∧
    (c.pos ∈ (fstep A none c).tape ↔ c'.pos ∈ (fstep A none c').tape) ∧
    (fstep A none c).pos - c.pos = (fstep A none c').pos - c'.pos := by
  have ho : srcOut A none c = srcOut A none c' := by
    simp only [srcOut, hasSupply, hs, hm]
  unfold fstep
  rw [← hh]
  cases c.halted
  · simp only [Bool.false_eq_true, ite_false, fact, newTape, ho, hasSupply, ite_true]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · split <;> simp
    · split
      · simp
      · split <;> ring
  · simp only [ite_true]
    exact ⟨hs, hh, hm, by ring⟩

/-- One `fstep` of `A` with the unlimited bag from `c` either leaves `c.pos` unchanged or, when the step is not halted, moves it by exactly one cell, to `c.pos + 1` or `c.pos - 1`. -/
theorem step_pos (A : FSAgent K) (c : FConf K) :
    (fstep A none c).pos = c.pos ∨ ((fstep A none c).halted = false ∧
      ((fstep A none c).pos = c.pos + 1 ∨ (fstep A none c).pos = c.pos - 1)) := by
  unfold fstep
  split
  · exact .inl rfl
  · simp only [fact]
    cases (srcOut A none c).halt
    · right; refine ⟨rfl, ?_⟩
      cases (srcOut A none c).right <;> simp
    · left; simp

/-- The run with the unlimited bag. -/
abbrev rn (A : FSAgent K) (t : ℕ) : FConf K := frun A none t

/-- The side of the boundary between `x` and `x + 1` at time `t` (`true`: left). -/
def side (A : FSAgent K) (x : ℤ) (t : ℕ) : Bool := decide ((rn A t).pos ≤ x)

/-- The crossing word of the boundary between `x` and `x + 1` up to time `t`: the states after
the crossings. -/
def word (A : FSAgent K) (x : ℤ) : ℕ → List (Fin K)
  | 0 => []
  | t + 1 => if side A x t = side A x (t + 1) then word A x t
      else word A x t ++ [(rn A (t + 1)).state]

/-- The crossing word `word A x t` is a prefix of `word A x t'` whenever `t ≤ t'`; entries are only appended when the side of `x` changes. -/
theorem word_prefix (A : FSAgent K) (x : ℤ) {t t' : ℕ} (h : t ≤ t') :
    word A x t <+: word A x t' := by
  induction t', h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    rw [word]
    split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

/-- If `side A x t = b` and `side A x (t + 1) = !b`, the run crosses the boundary between `x` and `x + 1` in one step: it is at `x` when `b` is `true` (and at `x + 1` when `b` is `false`), then at `x + 1` when `b` is `true` (and at `x` when `b` is `false`), and the configuration at `t + 1` is not halted. -/
theorem cross_pos {A : FSAgent K} {x : ℤ} {t : ℕ} {b : Bool} (h : side A x t = b)
    (h' : side A x (t + 1) = !b) :
    (rn A t).pos = (if b then x else x + 1) ∧ (rn A (t + 1)).pos = (if b then x + 1 else x) ∧
      (rn A (t + 1)).halted = false := by
  have e : rn A (t + 1) = fstep A none (rn A t) := rfl
  have := step_pos A (rn A t)
  rw [← e] at this
  unfold side at h h'
  cases b <;> simp only [Bool.not_true, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not]
    at h h' <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · rcases this with h1 | ⟨h0, h1 | h1⟩
    · omega
    · omega
    · exact ⟨by omega, by omega, h0⟩
  · rcases this with h1 | ⟨h0, h1 | h1⟩
    · omega
    · exact ⟨by omega, by omega, h0⟩
    · omega

/-- The number of times before `t` on side `b` of `x`. -/
def cnt (A : FSAgent K) (b : Bool) (x : ℤ) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s => side A x s = b)).card

/-- Extending the counting window from `t` to `t + 1` adds `1` to `cnt A b x` exactly when `side A x t = b`, and adds `0` otherwise. -/
theorem cnt_succ (A : FSAgent K) (b : Bool) (x : ℤ) (t : ℕ) :
    cnt A b x (t + 1) = cnt A b x t + if side A x t = b then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- The count `cnt A b x t` of times before `t` on side `b` of `x` is monotone: `t ≤ t'` implies `cnt A b x t ≤ cnt A b x t'`. -/
theorem cnt_mono (A : FSAgent K) (b : Bool) (x : ℤ) {t t' : ℕ} (h : t ≤ t') :
    cnt A b x t ≤ cnt A b x t' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- The next crossing of `y` after time `v`. -/
theorem adv (A : FSAgent K) (y : ℤ) (b : Bool) (T : ℕ) (n : ℕ) : ∀ v, T - v = n → v ≤ T →
    side A y v = b → (word A y v).length < (word A y T).length →
    ∃ v', v < v' ∧ v' ≤ T ∧ word A y v' = word A y v ++ [(rn A v').state] ∧
      side A y v' = !b ∧ (rn A v').halted = false ∧
      (rn A v').pos = (if b then y + 1 else y) ∧ cnt A (!b) y v' = cnt A (!b) y v ∧
      ∀ z, decide (z ≤ y) = !b → (z ∈ (rn A v').tape ↔ z ∈ (rn A v).tape) := by
  induction n with
  | zero =>
    intro v h1 h2 _ h4
    have : v = T := by omega
    subst this; omega
  | succ n ih =>
    intro v h1 h2 h3 h4
    have hz : ∀ z, decide (z ≤ y) = !b → (z ∈ (rn A (v + 1)).tape ↔ z ∈ (rn A v).tape) := by
      intro z hz
      refine step_other A (rn A v) ?_
      rintro rfl
      unfold side at h3
      rw [h3] at hz
      cases b <;> simp at hz
    have hc : cnt A (!b) y (v + 1) = cnt A (!b) y v := by
      rw [cnt_succ, h3]; cases b <;> simp
    by_cases hs : side A y (v + 1) = b
    · have hw : word A y (v + 1) = word A y v := by rw [word, h3, hs, ite_eq_left rfl]
      obtain ⟨v', a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
        ih (v + 1) (by omega) (by omega) hs (by rw [hw]; exact h4)
      exact ⟨v', by omega, a2, by rw [a3, hw], a4, a5, a6, a7.trans hc,
        fun z h => (a8 z h).trans (hz z h)⟩
    · have hs' : side A y (v + 1) = !b := by
        cases b <;> cases h : side A y (v + 1) <;> simp_all
      obtain ⟨p1, p2, p3⟩ := cross_pos h3 hs'
      refine ⟨v + 1, by omega, by omega, ?_, hs', p3, p2, hc, hz⟩
      rw [word, h3, hs', ite_eq_right (by cases b <;> simp)]

/-- The cut run at time `s`: the part left of `x` as at time `u`, the part right of `x` as the
part right of `y` at time `v`; the agent is on side `b`. -/
structure Inv (A : FSAgent K) (x y : ℤ) (b : Bool) (s u v : ℕ) : Prop where
  su : side A x u = b
  sv : side A y v = b
  len : (word A x u).length = (word A y v).length
  time : s = cnt A true x u + cnt A false y v
  left : ∀ z ≤ x, (z ∈ (rn A s).tape ↔ z ∈ (rn A u).tape)
  right : ∀ z > x, (z ∈ (rn A s).tape ↔ z + (y - x) ∈ (rn A v).tape)
  act : if b then (rn A s).pos = (rn A u).pos ∧ (rn A s).state = (rn A u).state ∧
      (rn A s).halted = (rn A u).halted
    else (rn A s).pos + (y - x) = (rn A v).pos ∧ (rn A s).state = (rn A v).state ∧
      (rn A s).halted = (rn A v).halted

/-- Two one-entry extensions `l₁ ++ [q₁]` and `l₂ ++ [q₂]` that are both prefixes of `l`, with `l₁.length = l₂.length`, have the same next entry: `q₁ = q₂`. -/
theorem word_next {l l₁ l₂ : List (Fin K)} {q₁ q₂ : Fin K} (h1 : l₁ ++ [q₁] <+: l)
    (h2 : l₂ ++ [q₂] <+: l) (h : l₁.length = l₂.length) : q₁ = q₂ := by
  have := List.prefix_of_prefix_length_le h1 h2 (by simp [h])
  have := this.eq_of_length (by simp [h])
  simpa using (List.append_inj this h).2

/-- **Cutting.** Equal crossing words of `x < y` up to `T` give an earlier visit of the position
at time `T`, when that position is left of `x` and the cell `y` was visited before. -/
theorem cut (A : FSAgent K) {x y : ℤ} {T : ℕ} (hxy : x < y) (hT : (rn A T).pos ≤ x)
    (hw : word A x T = word A y T) {r : ℕ} (hr : r < T) (hry : (rn A r).pos = y) (n : ℕ) :
    ∀ (b : Bool) (s u v : ℕ), 2 * T - (u + v) = n → u ≤ T → v ≤ T → Inv A x y b s u v →
      ∃ s' < T, (rn A s').pos = (rn A T).pos := by
  have total : cnt A true x T + cnt A false y T < T := by
    unfold cnt
    rw [← Finset.card_union_of_disjoint]
    · refine lt_of_lt_of_eq (Finset.card_lt_card (t := Finset.range T) ?_) (Finset.card_range T)
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩
      · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · have : r ∈ Finset.range T := Finset.mem_range.2 hr
        rw [← h] at this
        simp only [Finset.mem_union, Finset.mem_filter, side, hry, decide_eq_true_eq,
          decide_eq_false_iff_not] at this
        omega
    · rw [Finset.disjoint_filter]
      intro s _ h1 h2
      simp only [side, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
      omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b s u v hn hu hv I
  obtain ⟨su, sv, len, time, left, right, act⟩ := I
  have es : rn A (s + 1) = fstep A none (rn A s) := rfl
  cases b with
  | true =>
    simp only [ite_true] at act
    obtain ⟨a1, a2, a3⟩ := act
    rcases hu.eq_or_lt with rfl | hu
    · have := cnt_mono A false y hv
      exact ⟨s, by omega, a1⟩
    have eu : rn A (u + 1) = fstep A none (rn A u) := rfl
    have hpu : (rn A u).pos ≤ x := by simpa [side] using su
    obtain ⟨b1, b2, b3, b4⟩ := step_same A (c := rn A s) (c' := rn A u) a2 a3
      (by rw [a1]; exact left _ hpu)
    rw [← es, ← eu] at b1 b2 b3 b4
    have ht : s + 1 = cnt A true x (u + 1) + cnt A false y v := by
      rw [cnt_succ, su, ite_eq_left rfl]; omega
    have hl : ∀ z ≤ x, (z ∈ (rn A (s + 1)).tape ↔ z ∈ (rn A (u + 1)).tape) := by
      intro z hz
      by_cases h : z = (rn A u).pos
      · rw [h]; rw [a1] at b3; exact b3
      · exact (step_other A (rn A s) (by rwa [a1])).trans
          ((left z hz).trans (step_other A (rn A u) h).symm)
    have hr' : ∀ z > x, (z ∈ (rn A (s + 1)).tape ↔ z + (y - x) ∈ (rn A v).tape) := by
      intro z hz
      exact (step_other A (rn A s) (by rw [a1]; omega)).trans (right z hz)
    cases hs : side A x (u + 1) with
    | true =>
      refine ih _ (by omega) true (s + 1) (u + 1) v rfl (by omega) hv
        ⟨hs, sv, ?_, ht, hl, hr', ?_⟩
      · rw [word, su, hs, ite_eq_left rfl, len]
      · simp only [ite_true]; exact ⟨by omega, b1, b2⟩
    | false =>
      obtain ⟨p1, p2, p3⟩ := cross_pos su hs
      have wu : word A x (u + 1) = word A x u ++ [(rn A (u + 1)).state] := by
        rw [word, su, hs, ite_eq_right (by simp)]
      have pre := word_prefix A x (show u + 1 ≤ T from hu)
      rw [wu] at pre
      have hlen : (word A y v).length < (word A y T).length := by
        have := pre.length_le
        rw [hw] at this; simp at this; omega
      obtain ⟨v', q1, q2, q3, q4, q5, q6, q7, q8⟩ := adv A y true T _ v rfl hv sv hlen
      have pre' := word_prefix A y q2
      rw [q3] at pre'
      rw [hw] at pre
      have qe := word_next pre pre' len
      refine ih _ (by omega) false (s + 1) (u + 1) v' rfl (by omega) q2
        ⟨hs, q4, ?_, ?_, hl, ?_, ?_⟩
      · rw [wu, q3]; simp [len]
      · rw [ht]; simp only [Bool.not_true] at q7; rw [q7]
      · intro z hz
        exact (hr' z hz).trans (q8 _ (by simp; omega)).symm
      · simp only [Bool.false_eq_true, ite_false]
        simp only [ite_true] at p1 p2 q6
        exact ⟨by omega, b1.trans qe, by rw [b2, p3, q5]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at act
    obtain ⟨a1, a2, a3⟩ := act
    have hpv : y < (rn A v).pos := by simpa [side] using sv
    have hv : v < T := by
      rcases hv.eq_or_lt with rfl | h
      · omega
      · exact h
    have ev : rn A (v + 1) = fstep A none (rn A v) := rfl
    obtain ⟨b1, b2, b3, b4⟩ := step_same A (c := rn A s) (c' := rn A v) a2 a3
      (by rw [← a1]; exact right _ (by omega))
    rw [← es, ← ev] at b1 b2 b3 b4
    have ht : s + 1 = cnt A true x u + cnt A false y (v + 1) := by
      rw [cnt_succ, sv, ite_eq_left rfl]; omega
    have hr' : ∀ z > x, (z ∈ (rn A (s + 1)).tape ↔ z + (y - x) ∈ (rn A (v + 1)).tape) := by
      intro z hz
      by_cases h : z = (rn A s).pos
      · rw [h, a1]; exact b3
      · exact (step_other A (rn A s) h).trans
          ((right z hz).trans (step_other A (rn A v) (by omega)).symm)
    have hl : ∀ z ≤ x, (z ∈ (rn A (s + 1)).tape ↔ z ∈ (rn A u).tape) := by
      intro z hz
      exact (step_other A (rn A s) (by omega)).trans (left z hz)
    cases hs : side A y (v + 1) with
    | false =>
      refine ih _ (by omega) false (s + 1) u (v + 1) rfl hu (by omega)
        ⟨su, hs, ?_, ht, hl, hr', ?_⟩
      · rw [word, sv, hs, ite_eq_left rfl, len]
      · simp only [Bool.false_eq_true, ite_false]; exact ⟨by omega, b1, b2⟩
    | true =>
      obtain ⟨p1, p2, p3⟩ := cross_pos sv hs
      have wv : word A y (v + 1) = word A y v ++ [(rn A (v + 1)).state] := by
        rw [word, sv, hs, ite_eq_right (by simp)]
      have pre := word_prefix A y (show v + 1 ≤ T from hv)
      rw [wv] at pre
      have hlen : (word A x u).length < (word A x T).length := by
        have := pre.length_le
        rw [← hw] at this; simp at this; omega
      obtain ⟨u', q1, q2, q3, q4, q5, q6, q7, q8⟩ := adv A x false T _ u rfl hu su hlen
      have pre' := word_prefix A x q2
      rw [q3] at pre'
      rw [← hw] at pre
      have qe := word_next pre pre' len.symm
      refine ih _ (by omega) true (s + 1) u' (v + 1) rfl q2 (by omega)
        ⟨q4, hs, ?_, ?_, ?_, hr', ?_⟩
      · rw [wv, q3]; simp [len]
      · rw [ht]; simp only [Bool.not_false] at q7; rw [q7]
      · intro z hz
        exact (hl z hz).trans (q8 _ (by simp; omega)).symm
      · simp only [ite_true]
        simp only [Bool.false_eq_true, ite_false] at p1 p2 q6
        exact ⟨by omega, b1.trans qe, by rw [b2, p3, q5]⟩

/-- The initial cut invariant holds at `s = u = v = 0` with side `true` when `0 ≤ x` and `x < y`: the initial configuration is on side `true` of both `x` and `y`, both crossing words are empty, the cut time is `0`, and the left and right tape parts and the active part match the initial configuration. -/
theorem inv_init (A : FSAgent K) {x y : ℤ} (hx : 0 ≤ x) (hxy : x < y) :
    Inv A x y true 0 0 0 where
  su := by simp [side, rn, frun, finit, hx]
  sv := by have h : (0 : ℤ) ≤ y := by omega
           simp [side, rn, frun, finit, h]
  len := rfl
  time := by simp [cnt]
  left := fun _ _ => Iff.rfl
  right := fun _ _ => by simp [rn, frun, finit]
  act := by simp

/-- A walk with unit steps visits every value between. -/
theorem visit {A : FSAgent K} {y : ℤ} (hy : 0 ≤ y) (n : ℕ) (h : y ≤ (rn A n).pos) :
    ∃ r ≤ n, (rn A r).pos = y := by
  induction n with
  | zero => exact ⟨0, le_rfl, le_antisymm (by simpa [rn, frun, finit] using hy) h⟩
  | succ n ih =>
    by_cases h' : y ≤ (rn A n).pos
    · obtain ⟨r, h1, h2⟩ := ih h'; exact ⟨r, by omega, h2⟩
    · refine ⟨n + 1, le_rfl, ?_⟩
      have := step_pos A (rn A n)
      have e : rn A (n + 1) = fstep A none (rn A n) := rfl
      rw [← e] at this
      rcases this with h1 | ⟨-, h1 | h1⟩ <;> omega

/-- The total length of the crossing words is at most the time. -/
theorem sum_word (A : FSAgent K) (d t : ℕ) :
    ∑ x ∈ Finset.range d, (word A (x : ℤ) t).length ≤ t := by
  induction t with
  | zero => simp [word]
  | succ t ih =>
    have h : ∀ x : ℕ, (word A (x : ℤ) (t + 1)).length = (word A (x : ℤ) t).length +
        if side A x t ≠ side A x (t + 1) then 1 else 0 := by
      intro x; rw [word]; by_cases h : side A x t = side A x (t + 1) <;> simp [h]
    simp only [h, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    have : ((Finset.range d).filter
        (fun x : ℕ => side A x t ≠ side A x (t + 1))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, side, ne_eq, decide_eq_decide] at ha hb
      have := step_pos A (rn A t)
      have e : rn A (t + 1) = fstep A none (rn A t) := rfl
      rw [← e] at this
      rcases this with h1 | ⟨-, h1 | h1⟩ <;> omega
    omega

/-- Few words are short. -/
theorem short_words (f : ℕ → List (Fin K)) (d l : ℕ)
    (hf : Set.InjOn f (Finset.range d : Set ℕ)) :
    ((Finset.range d).filter (fun x => (f x).length < l)).card ≤ 2 ^ (K * l) := by
  have hK : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · refine le_trans (Finset.card_le_one.2 ?_) (Nat.one_le_two_pow)
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    refine hf (by simpa using ha.1) (by simpa using hb.1) ?_
    have e : ∀ l : List (Fin 0), l = [] := fun l => by
      cases l with
      | nil => rfl
      | cons a _ => exact a.elim0
    rw [e (f a), e (f b)]
  let g : ℕ → ℕ := fun x => Nat.ofDigits (K + 1) ((f x).map (fun q => q.val + 1))
  calc _ ≤ (Finset.range ((K + 1) ^ l)).card := by
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp only [Finset.coe_range, Set.mem_Iio, g]
          refine lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length (by omega) ?_)
            (by rw [List.length_map]; exact Nat.pow_le_pow_right (by omega) hx.2.le)
          intro q hq
          simp only [List.mem_map] at hq
          obtain ⟨a, -, rfl⟩ := hq
          omega
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
          refine hf (by simpa using ha.1) (by simpa using hb.1) ?_
          have key : ∀ x, Nat.digits (K + 1) (g x) = (f x).map (fun q => q.val + 1) := by
            intro x
            refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
            · intro q hq
              simp only [List.mem_map] at hq
              obtain ⟨a, -, rfl⟩ := hq
              omega
            · intro h
              rw [List.getLast_map]; omega
          have := key a
          rw [hab, key b] at this
          refine (List.map_injective_iff.2 ?_ this).symm
          intro p q h
          exact Fin.ext (by simpa using h)
    _ = (K + 1) ^ l := Finset.card_range _
    _ ≤ (2 ^ K) ^ l := Nat.pow_le_pow_left hK l
    _ = _ := by rw [← pow_mul]

/-- A counting bound for distinct words over `Fin K`: if `f` is injective on `Finset.range d`, the total length of the `f x` for `x < d` is at most `T`, `K > 0`, and `2 ^ (2 * K) ≤ d`, then `d * Nat.log 2 d ≤ 4 * K * T`. -/
theorem count (f : ℕ → List (Fin K)) (d T : ℕ) (hf : Set.InjOn f (Finset.range d : Set ℕ))
    (hT : ∑ x ∈ Finset.range d, (f x).length ≤ T) (hK : 0 < K) (hd : 2 ^ (2 * K) ≤ d) :
    d * Nat.log 2 d ≤ 4 * K * T := by
  have hd0 : d ≠ 0 := by
    have := Nat.two_pow_pos (2 * K); omega
  set L := Nat.log 2 d with hL
  have hLK : 2 * K ≤ L := Nat.le_log_of_pow_le (by norm_num) hd
  set l := (L - 1) / K with hl
  have h1 : K * l ≤ L - 1 := Nat.mul_div_le _ _
  have h2 : L - 1 < K * l + K := Nat.lt_mul_div_succ (L - 1) hK
  have h3 := short_words f d l hf
  have h4 : 2 * 2 ^ (K * l) ≤ d := by
    calc 2 * 2 ^ (K * l) = 2 ^ (K * l + 1) := by ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ d := Nat.pow_log_le_self 2 hd0
  have h5 := Finset.card_filter_add_card_filter_not (s := Finset.range d)
    (fun x => (f x).length < l)
  rw [Finset.card_range] at h5
  have h6 : ((Finset.range d).filter (fun x => ¬ (f x).length < l)).card * l ≤ T := by
    refine le_trans ?_ hT
    rw [← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ _ l ?_)
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    intro x hx
    simpa using (Finset.mem_filter.1 hx).2
  set m := ((Finset.range d).filter (fun x => ¬ (f x).length < l)).card
  have h7 : d ≤ 2 * m := by omega
  have h8 : L ≤ 2 * (K * l) := by omega
  calc d * L ≤ (2 * m) * (2 * (K * l)) := Nat.mul_le_mul h7 h8
    _ = 4 * K * (m * l) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h6

/-- The far side costs `d log d`: `T` is the first visit of `-d`, after a visit of `d`. -/
theorem far_side (A : FSAgent K) {d T T' : ℕ} (hd : 2 ^ (2 * K) ≤ d)
    (h1 : (rn A T).pos = -(d : ℤ)) (h1' : ∀ t < T, (rn A t).pos ≠ -(d : ℤ))
    (h2 : (rn A T').pos = d) (h3 : T' ≤ T) : d * Nat.log 2 d ≤ 4 * K * T := by
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hd
  refine count (fun x => word A (x : ℤ) T) d T ?_ (sum_word A d T) A.init.pos hd
  have key : ∀ x y : ℕ, x < y → y < d → word A (x : ℤ) T ≠ word A (y : ℤ) T := by
    intro x y hxy hy hw
    obtain ⟨r, hr, hry⟩ := visit (A := A) (y := (y : ℤ)) (by omega) T' (by omega)
    have hrT : r < T := by
      rcases (hr.trans h3).eq_or_lt with rfl | h
      · omega
      · exact h
    obtain ⟨s, hs, hs'⟩ := cut A (x := x) (y := y) (by omega) (by omega) hw hrT hry _ true 0 0 0
      rfl (by omega) (by omega) (inv_init A (by omega) (by omega))
    exact h1' s hs (hs'.trans h1)
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key x y h hy)
  · exact h
  · exact absurd hxy.symm (key y x h hx)

/-! ### The mirror image -/

/-- The controller with left and right exchanged. -/
def mirror (A : FSAgent K) : FSAgent K :=
  ⟨A.init, fun s m e => ⟨(A.δ s m e).next, (A.δ s m e).write, !(A.δ s m e).right, (A.δ s m e).halt⟩⟩

/-- The effect of an output on a configuration. -/
def app (o : FSOut K) (c : FConf K) : FConf K :=
  ⟨if o.halt then c.pos else if o.right then c.pos + 1 else c.pos - 1, o.next,
    newTape o none c, o.halt⟩

/-- Applying the output `⟨o.next, o.write, !o.right, o.halt⟩` (the output `o` with left and right exchanged) to the mirrored configuration `c'` gives the mirror image of applying `o` to `c`: the position is negated, and `z` is in the resulting tape exactly when `-z` is in the tape obtained from `c`. The hypotheses say `c'` is already the mirror image of `c`: `c'.pos = -c.pos` and tape membership is reflected by negation. -/
theorem app_mirror (o : FSOut K) (c c' : FConf K) (i1 : c'.pos = -c.pos)
    (i4 : ∀ z, z ∈ c'.tape ↔ -z ∈ c.tape) :
    (app ⟨o.next, o.write, !o.right, o.halt⟩ c').pos = -(app o c).pos ∧
    ∀ z, z ∈ (app ⟨o.next, o.write, !o.right, o.halt⟩ c').tape ↔ -z ∈ (app o c).tape := by
  rcases o with ⟨q, w, r, h⟩
  constructor
  · cases h <;> cases r <;> simp [app, i1] <;> ring
  · intro z
    have : z = -c.pos ↔ -z = c.pos := by omega
    cases w <;> simp [app, newTape, hasSupply, i4, i1, this]

/-- The run `rn (mirror A) t` of the left-right mirrored controller is the mirror image of `rn A t` at every time `t`: its position is negated, its state and halted flag are the same, and tape membership is reflected by negation. -/
theorem mirror_run (A : FSAgent K) (t : ℕ) :
    (rn (mirror A) t).pos = -(rn A t).pos ∧ (rn (mirror A) t).state = (rn A t).state ∧
    (rn (mirror A) t).halted = (rn A t).halted ∧
    ∀ z, z ∈ (rn (mirror A) t).tape ↔ -z ∈ (rn A t).tape := by
  induction t with
  | zero => simp [rn, frun, finit, mirror]
  | succ t ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have e1 : rn (mirror A) (t + 1) = fstep (mirror A) none (rn (mirror A) t) := rfl
    have e2 : rn A (t + 1) = fstep A none (rn A t) := rfl
    rw [e1, e2]
    cases hh : (rn A t).halted
    · rw [fstep_of_active _ _ hh, fstep_of_active _ _ (i3.trans hh)]
      have hm : decide ((rn (mirror A) t).pos ∈ (rn (mirror A) t).tape) =
          decide ((rn A t).pos ∈ (rn A t).tape) := by
        rw [decide_eq_decide, i4, i1, neg_neg]
      have ho : srcOut (mirror A) none (rn (mirror A) t) =
          ⟨(srcOut A none (rn A t)).next, (srcOut A none (rn A t)).write,
            !(srcOut A none (rn A t)).right, (srcOut A none (rn A t)).halt⟩ := by
        simp only [srcOut, hasSupply, hm, i2]; rfl
      have h1 : fact (mirror A) none (rn (mirror A) t) =
          app (srcOut (mirror A) none (rn (mirror A) t)) (rn (mirror A) t) := rfl
      have h2 : fact A none (rn A t) = app (srcOut A none (rn A t)) (rn A t) := rfl
      rw [h1, h2, ho]
      obtain ⟨a, b⟩ := app_mirror (srcOut A none (rn A t)) _ _ i1 i4
      exact ⟨a, rfl, rfl, b⟩
    · rw [fstep_of_halted _ _ hh, fstep_of_halted _ _ (i3.trans hh)]
      exact ⟨i1, i2, i3.trans hh |>.trans hh.symm, i4⟩

/-- **Theorem 8** of [Dobrev2026Pebbles] (p. 268, proof omitted there): with an unlimited bag
every finite controller that solves the problem needs `Ω(d log d)` moves. -/
theorem thm8Lower_holds : thm8Lower := by
  intro K A _
  refine ⟨4 * K, Nat.mul_pos (by norm_num) A.init.pos, 2 ^ (2 * K), fun d hd T hT => ?_⟩
  unfold worstHit at hT
  cases ha : hitCost A none (d : ℤ) with
  | none => rw [ha] at hT; simp at hT
  | some a =>
    cases hb : hitCost A none (-(d : ℤ)) with
    | none => rw [ha, hb] at hT; simp at hT
    | some b =>
      rw [ha, hb] at hT
      simp only [Option.some.injEq] at hT
      rw [hitCost, firstHit_eq_some_iff] at ha hb
      subst hT
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact far_side A hd hb.1 hb.2 ha.1 h
      · rw [max_eq_left h]
        refine far_side (mirror A) (T' := b) hd ?_ ?_ ?_ h
        · rw [(mirror_run A a).1, ha.1]
        · intro t ht hc
          rw [(mirror_run A t).1] at hc
          exact ha.2 t ht (neg_injective hc)
        · rw [(mirror_run A b).1, hb.1, neg_neg]

end Lower

namespace Machine

/-! ## A multi-track machine run by a finite-state agent with pebbles -/

/-- A one-head machine over the alphabet `Γ`, whose symbols are coded by `c` cells each; its
third input says that the bag is empty. The third output is the direction (`true`: right). -/
structure TM (Q Γ : Type) (c : ℕ) where
  δ : Q → Γ → Bool → Q × Γ × Bool
  enc : Γ → Fin c → Bool
  dec : (Fin c → Bool) → Γ
  dec_enc : ∀ g, dec (enc g) = g

/-- The stages of the agent in one machine step. -/
inductive Stage (Q Γ : Type) (c : ℕ) where
  | rd (q : Q) (e : Bool) (i : Fin c) (b : Fin c → Bool)
  | wr (q : Q) (g : Γ) (r : Bool) (i : Fin (c + 1))
  | wk (q : Q) (r : Bool) (i : Fin (c + 1))
  deriving Fintype

variable {Q Γ : Type} {c : ℕ}

/-- The first stage of a machine step in state `q`. -/
def start [NeZero c] (q : Q) : Stage Q Γ c := .rd q false 0 (fun _ => false)

/-- The controller on stages: next stage, written bit, direction. -/
def act [NeZero c] (M : TM Q Γ c) (s : Stage Q Γ c) (m emp : Bool) : Stage Q Γ c × Bool × Bool :=
  match s with
  | .rd q e i b =>
    let e' := if i.val = 0 then emp else e
    let b' := fun j => if j = i then m else b j
    (if h : i.val + 1 < c then .rd q e' ⟨i.val + 1, h⟩ b'
      else .wr (M.δ q (M.dec b') e').1 (M.δ q (M.dec b') e').2.1 (M.δ q (M.dec b') e').2.2
        (Fin.last c), false, true)
  | .wr q g r i =>
    (if i.val = 0 then .wk q r (if r then Fin.last c else ⟨c - 2, by omega⟩)
      else .wr q g r ⟨i.val - 1, by omega⟩, if h : i.val < c then M.enc g ⟨i.val, h⟩ else m, false)
  | .wk q r i => (if i.val = 0 then start q else .wk q r ⟨i.val - 1, by omega⟩, m, r)

variable [Fintype Q] [Fintype Γ] [NeZero c]

/-- The number of states of the agent. -/
abbrev KK (Q Γ : Type) (c : ℕ) [Fintype Q] [Fintype Γ] : ℕ := Fintype.card (Stage Q Γ c)

/-- The agent that runs the machine `M` from the state `q₀`. -/
noncomputable def agent (M : TM Q Γ c) (q₀ : Q) : FSAgent (KK Q Γ c) where
  init := Fintype.equivFin _ (start q₀)
  δ := fun s m e =>
    let o := act M ((Fintype.equivFin (Stage Q Γ c)).symm s) m e
    ⟨Fintype.equivFin _ o.1, o.2.1, o.2.2, false⟩

/-- The configuration of the agent in a stage. -/
noncomputable def conf (s : Stage Q Γ c) (p : ℤ) (S : Finset ℤ) : FConf (KK Q Γ c) :=
  ⟨p, Fintype.equivFin _ s, S, false⟩

/-- One `fstep` of `agent M q₀` with supply `some k` from `conf s p S` is `conf o.1 (if o.2.2 then p + 1 else p - 1) (if o.2.1 then (if S.card < k then insert p S else S) else S.erase p)`, where `o = act M s (decide (p ∈ S)) (!decide (S.card < k))`: the stage, write bit and direction come from `act`, fed by whether `p ∈ S` and by the empty-bag flag `!decide (S.card < k)`. -/
theorem step_conf (M : TM Q Γ c) (q₀ : Q) (k : ℕ) (s : Stage Q Γ c) (p : ℤ) (S : Finset ℤ) :
    fstep (agent M q₀) (some k) (conf s p S) =
      let o := act M s (decide (p ∈ S)) (!decide (S.card < k))
      conf o.1 (if o.2.2 then p + 1 else p - 1)
        (if o.2.1 then (if S.card < k then insert p S else S) else S.erase p) := by
  by_cases h : S.card < k <;>
    simp only [fstep, conf, fact, srcOut, newTape, agent, hasSupply, h, Equiv.symm_apply_apply,
      Bool.false_eq_true, ite_false, ite_true, decide_true, decide_false] <;> rfl

/-- Rewriting the bit at `p` to the value it already has in `S` leaves `S` unchanged: if `p ∈ S` the write inserts `p` (already present, subject to the supply guard `S.card < k`), and if `p ∉ S` the write erases `p` (already absent). -/
theorem pass (k : ℕ) (p : ℤ) (S : Finset ℤ) :
    (if decide (p ∈ S) then (if S.card < k then insert p S else S) else S.erase p) = S := by
  by_cases h : p ∈ S
  · simp [h]
  · simp [h]

/-- Iterated steps of the agent. -/
noncomputable abbrev it (M : TM Q Γ c) (q₀ : Q) (k n : ℕ) : FConf (KK Q Γ c) → FConf (KK Q Γ c) :=
  (fstep (agent M q₀) (some k))^[n]

/-- `S` without the `i` first cells of the column that starts at `B`. -/
def cutS (S : Finset ℤ) (B : ℤ) (i : ℕ) : Finset ℤ := S.filter (fun z => ¬(B ≤ z ∧ z < B + i))

/-- The bits read in the first `i` cells. -/
def bitsS (S : Finset ℤ) (B : ℤ) (i : ℕ) : Fin c → Bool :=
  fun j => if j.val < i then decide (B + (j.val : ℤ) ∈ S) else false

/-- Reading the first `i` cells of the column at `B`. Under `hi : i < c`, after `i` steps (`it M q₀ k i`) from `conf (start q) B S`, the agent is at `B + i` in stage `.rd q (if i = 0 then false else !decide (S.card < k)) ⟨i, hi⟩ (bitsS S B i)`, where `bitsS S B i` records the bits read so far and the empty-bag flag is recorded only from the first step on. The tape is `cutS S B i`: the first `i` cells of the column have been erased as they were read. No supply hypothesis is needed, since reading only erases. -/
theorem read_phase (M : TM Q Γ c) (q₀ : Q) (k : ℕ) (q : Q) (B : ℤ) (S : Finset ℤ) (i : ℕ)
    (hi : i < c) :
    it M q₀ k i (conf (start q) B S) =
      conf (.rd q (if i = 0 then false else !decide (S.card < k)) ⟨i, hi⟩ (bitsS S B i))
        (B + i) (cutS S B i) := by
  induction i with
  | zero =>
    have h1 : cutS S B 0 = S := by
      unfold cutS; refine Finset.filter_true_of_mem ?_
      intro z _; push_cast; omega
    have h2 : (bitsS S B 0 : Fin c → Bool) = fun _ => false := by funext j; simp [bitsS]
    rw [h1, h2]; simp [start]
  | succ i ih =>
    rw [it, Function.iterate_succ_apply', ← it, ih (by omega), step_conf]
    have hm : (B + i ∈ cutS S B i) ↔ B + i ∈ S := by simp [cutS]
    have he : (cutS S B i).erase (B + i) = cutS S B (i + 1) := by
      ext z; simp only [cutS, Finset.mem_erase, Finset.mem_filter]; push_cast
      constructor
      · rintro ⟨a, b, d⟩; exact ⟨b, by omega⟩
      · rintro ⟨a, b⟩; exact ⟨by omega, a, by omega⟩
    have hb : (fun j => if j = (⟨i, by omega⟩ : Fin c) then decide (B + (i : ℤ) ∈ S)
        else bitsS S B i j) = bitsS S B (i + 1) := by
      funext j
      by_cases h : j = (⟨i, by omega⟩ : Fin c)
      · subst h; simp [bitsS]
      · have : j.val ≠ i := fun h' => h (Fin.ext h')
        simp only [h, ite_false, bitsS]
        by_cases h2 : j.val < i
        · simp [h2, show j.val < i + 1 by omega]
        · simp [h2, show ¬ j.val < i + 1 by omega]
    have hc0 : i = 0 → cutS S B i = S := by
      rintro rfl
      unfold cutS; refine Finset.filter_true_of_mem ?_
      intro z _; push_cast; omega
    simp only [act, hm, he, hb, hi, dite_true, ite_true, Bool.false_eq_true, ite_false]
    congr 1
    · by_cases h : i = 0
      · simp [h]; subst h; simp [hc0 rfl]
      · simp [h]
    · push_cast; ring

/-- The cells of the column at `B` that code `g`, from the `i`-th on. -/
def colS (M : TM Q Γ c) (B : ℤ) (g : Γ) (i : ℕ) : Finset ℤ :=
  (Finset.univ.filter (fun j : Fin c => i ≤ j.val ∧ M.enc g j = true)).image (fun j => B + (j.val : ℤ))

/-- Membership in the coding of `g` from the `i`-th cell on. `z ∈ colS M B g i` holds exactly when there is an index `j : Fin c` with `i ≤ j.val`, `M.enc g j = true`, and `z = B + (j.val : ℤ)`: the cell `z` is the `j`-th cell of the column at `B`, at or after position `i`, and the `j`-th bit of `g` is a pebble. No hypothesis is needed. -/
theorem mem_colS {M : TM Q Γ c} {B : ℤ} {g : Γ} {i : ℕ} {z : ℤ} :
    z ∈ colS M B g i ↔ ∃ j : Fin c, i ≤ j.val ∧ M.enc g j = true ∧ B + (j.val : ℤ) = z := by
  simp [colS, and_assoc]

/-- Writing the encoding of `g` backwards, one cell per step. Under `hk : (S ∪ colS M B g 0).card ≤ k` (the final column fits the supply of `k` pebbles), `hS : ∀ z ∈ S, ¬ (B ≤ z ∧ z < B + c)` (the starting tape `S` has no pebble in the column interval), and `hj : j < c`, after `j + 1` steps from `conf (.wr q g r (Fin.last c)) (B + c) S`, the agent is at `B + c - 1 - j` in stage `.wr q g r ⟨c - 1 - j, by omega⟩` and the tape is `S ∪ colS M B g (c - j)`: the cells already written code `g` from the `c - j`-th on. -/
theorem write_phase (M : TM Q Γ c) (q₀ : Q) (k : ℕ) (q : Q) (g : Γ) (r : Bool) (B : ℤ)
    (S : Finset ℤ) (hk : (S ∪ colS M B g 0).card ≤ k) (hS : ∀ z ∈ S, ¬ (B ≤ z ∧ z < B + c))
    (j : ℕ) (hj : j < c) :
    it M q₀ k (j + 1) (conf (.wr q g r (Fin.last c)) (B + c) S) =
      conf (.wr q g r ⟨c - 1 - j, by omega⟩) (B + c - 1 - j) (S ∪ colS M B g (c - j)) := by
  have hc := NeZero.pos c
  induction j with
  | zero =>
    have h0 : S ∪ colS M B g (c - 0) = S := by
      refine Finset.union_eq_left.2 fun z hz => ?_
      obtain ⟨j, h, -⟩ := mem_colS.1 hz; omega
    rw [h0]
    simp only [it, zero_add, Function.iterate_one]
    rw [step_conf]
    simp only [act, Fin.val_last, lt_irrefl, dite_false, hc.ne', ite_false, pass,
      Bool.false_eq_true]
    simp
  | succ j ih =>
    rw [it, Function.iterate_succ_apply', ← it, ih (by omega), step_conf]
    have hlt : c - 1 - j < c := by omega
    have hne : c - 1 - j ≠ 0 := by omega
    simp only [act, hlt, dite_true, hne, ite_false, Bool.false_eq_true]
    have hpos : (B + c - 1 - j : ℤ) = B + ((c - 1 - j : ℕ) : ℤ) := by omega
    have key : (if M.enc g ⟨c - 1 - j, hlt⟩ then
        (if (S ∪ colS M B g (c - j)).card < k then
          insert (B + c - 1 - j : ℤ) (S ∪ colS M B g (c - j)) else S ∪ colS M B g (c - j))
        else (S ∪ colS M B g (c - j)).erase (B + c - 1 - j)) = S ∪ colS M B g (c - (j + 1)) := by
      have hnot : (B + c - 1 - j : ℤ) ∉ S ∪ colS M B g (c - j) := by
        rw [Finset.mem_union, not_or]
        refine ⟨fun h => hS _ h (by omega), fun h => ?_⟩
        obtain ⟨i, h1, -, h2⟩ := mem_colS.1 h; omega
      by_cases hb : M.enc g ⟨c - 1 - j, hlt⟩ = true
      · have hins : insert (B + c - 1 - j : ℤ) (S ∪ colS M B g (c - j)) =
            S ∪ colS M B g (c - (j + 1)) := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_union, mem_colS]
          constructor
          · rintro (h | h | ⟨i, h1, h2, h3⟩)
            · exact .inr ⟨⟨c - 1 - j, hlt⟩, by simp; omega, hb, by rw [h, hpos]⟩
            · exact .inl h
            · exact .inr ⟨i, by omega, h2, h3⟩
          · rintro (h | ⟨i, h1, h2, h3⟩)
            · exact .inr (.inl h)
            · by_cases h : c - j ≤ i.val
              · exact .inr (.inr ⟨i, h, h2, h3⟩)
              · left; omega
        have hcard : (S ∪ colS M B g (c - j)).card < k := by
          have h1 := Finset.card_insert_of_notMem hnot
          rw [hins] at h1
          have h2 : (S ∪ colS M B g (c - (j + 1))).card ≤ (S ∪ colS M B g 0).card := by
            refine Finset.card_le_card (Finset.union_subset_union_right fun z hz => ?_)
            obtain ⟨i, -, h⟩ := mem_colS.1 hz
            exact mem_colS.2 ⟨i, Nat.zero_le _, h⟩
          omega
        rw [ite_eq_left hb, ite_eq_left hcard, hins]
      · rw [ite_eq_right hb, Finset.erase_eq_of_notMem hnot]
        congr 1
        ext z
        simp only [mem_colS]
        constructor
        · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, by omega, h2, h3⟩
        · rintro ⟨i, h1, h2, h3⟩
          refine ⟨i, ?_, h2, h3⟩
          by_contra h
          have : i = ⟨c - 1 - j, hlt⟩ := Fin.ext (by simp; omega)
          rw [this] at h2; exact hb h2
    rw [key]
    congr 1
    push_cast; ring

/-- Walking `i + 1` cells without changing the tape. For every `hi : i < c + 1` and every starting position `p`, after `i + 1` steps from `conf (.wk q r ⟨i, hi⟩) p S`, the agent is in `start q` at `p + (i + 1)` if `r` is `true` and at `p - (i + 1)` otherwise, with the tape still `S`: the walk rewrites each cell to the bit it already has. No supply or disjointness hypothesis is needed. -/
theorem walk_phase (M : TM Q Γ c) (q₀ : Q) (k : ℕ) (q : Q) (r : Bool) (S : Finset ℤ) (i : ℕ) :
    ∀ (hi : i < c + 1) (p : ℤ), it M q₀ k (i + 1) (conf (.wk q r ⟨i, hi⟩) p S) =
      conf (start q) (if r then p + (i + 1) else p - (i + 1)) S := by
  induction i with
  | zero =>
    intro hi p
    simp only [it, zero_add, Function.iterate_one]
    rw [step_conf]
    simp only [act, ite_true, pass]
    simp
  | succ i ih =>
    intro hi p
    rw [it, Function.iterate_succ_apply, step_conf]
    simp only [act, pass, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [← it, ih (by omega)]
    congr 1
    cases r <;> simp <;> ring

/-- The pebbles of `S` code the tape `τ`. -/
def Enc (M : TM Q Γ c) (S : Finset ℤ) (τ : ℤ → Γ) : Prop :=
  ∀ (p : ℤ) (i : Fin c), p * c + (i.val : ℤ) ∈ S ↔ M.enc (τ p) i = true

/-- The number of pebbles of a symbol. -/
def wt (M : TM Q Γ c) (g : Γ) : ℕ := (Finset.univ.filter (fun j : Fin c => M.enc g j = true)).card

/-- The full column coding `g` at `B` contains exactly `wt M g` pebbles, where `wt M g` counts the indices `j : Fin c` with `M.enc g j = true`. The position `B` does not matter. No hypothesis is needed. -/
theorem card_colS (M : TM Q Γ c) (B : ℤ) (g : Γ) : (colS M B g 0).card = wt M g := by
  unfold colS wt
  rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (by simpa using h))]
  simp

/-- Cells of different columns do not overlap. If `h1 : p * c ≤ p' * c + (i.val : ℤ)` and `h2 : p' * c + (i.val : ℤ) < p * c + c`, then the cell indexed by `i : Fin c` in column `p'` lies in the half-open interval `[p * c, p * c + c)` of column `p`, and so `p' = p`. The bound `i.val < c` (from `i : Fin c`) and `0 < c` are used. -/
theorem col_mem {p p' : ℤ} {i : Fin c} (h1 : p * c ≤ p' * c + (i.val : ℤ))
    (h2 : p' * c + (i.val : ℤ) < p * c + c) : p' = p := by
  have hc : (0 : ℤ) < c := by exact_mod_cast NeZero.pos c
  have hi := i.isLt
  have a : p < p' + 1 := by
    by_contra h; push Not at h
    nlinarith
  have b : p' < p + 1 := by
    by_contra h; push Not at h
    nlinarith
  omega

/-- **One machine step** costs the agent at most `3c + 2` moves. -/
theorem machine_step (M : TM Q Γ c) (q₀ : Q) (k : ℕ) (hc2 : 2 ≤ c) (q : Q) (p : ℤ) (τ : ℤ → Γ)
    (S : Finset ℤ) (hS : Enc M S τ) (o : Q × Γ × Bool)
    (ho : o = M.δ q (τ p) (!decide (S.card < k)))
    (hk : S.card + wt M o.2.1 ≤ k + wt M (τ p)) :
    ∃ t ≤ 3 * c + 2, ∃ S', it M q₀ k t (conf (start q) (p * c) S) =
        conf (start o.1) ((if o.2.2 then p + 1 else p - 1) * c) S' ∧
      Enc M S' (Function.update τ p o.2.1) ∧
      S'.card + wt M (τ p) = S.card + wt M o.2.1 := by
  set B : ℤ := p * c with hB
  set S0 := cutS S B c with hS0
  have mem0 : ∀ z, z ∈ S0 ↔ z ∈ S ∧ ¬ (B ≤ z ∧ z < B + c) := by
    intro z; rw [hS0, cutS, Finset.mem_filter]
  have hdis : ∀ g, Disjoint S0 (colS M B g 0) := by
    intro g
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨i, -, -, rfl⟩ := mem_colS.1 h2
    exact ((mem0 _).1 h1).2 (by have := i.isLt; omega)
  have hSeq : S = S0 ∪ colS M B (τ p) 0 := by
    ext z
    rw [Finset.mem_union, mem0, mem_colS]
    constructor
    · intro h
      by_cases h' : B ≤ z ∧ z < B + c
      · right
        have : z = B + (((z - B).toNat : ℕ) : ℤ) := by omega
        have hlt : (z - B).toNat < c := by omega
        refine ⟨⟨_, hlt⟩, Nat.zero_le _, ?_, this.symm⟩
        rw [← hS p ⟨_, hlt⟩]
        simp only; rw [← hB, ← this]; exact h
      · exact .inl ⟨h, h'⟩
    · rintro (h | ⟨i, -, h, rfl⟩)
      · exact h.1
      · exact (hS p i).2 h
  have hcS : S.card = S0.card + wt M (τ p) := by
    conv_lhs => rw [hSeq]
    rw [Finset.card_union_of_disjoint (hdis _), card_colS]
  have hcS' : (S0 ∪ colS M B o.2.1 0).card = S0.card + wt M o.2.1 := by
    rw [Finset.card_union_of_disjoint (hdis _), card_colS]
  refine ⟨(if o.2.2 then c + 1 else c - 1) + ((c + 1) + c), ?_, S0 ∪ colS M B o.2.1 0, ?_, ?_, ?_⟩
  · split <;> omega
  · -- the three phases
    have e1 : it M q₀ k c (conf (start q) B S) =
        conf (.wr o.1 o.2.1 o.2.2 (Fin.last c)) (B + c) S0 := by
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [it, Function.iterate_succ_apply', ← it, read_phase M q₀ k q B S c' (by omega), step_conf]
      have hm : (B + c' ∈ cutS S B c') ↔ B + c' ∈ S := by simp [cutS]
      have he : (cutS S B c').erase (B + c') = S0 := by
        ext z; simp only [cutS, Finset.mem_erase, Finset.mem_filter, mem0]; push_cast
        constructor
        · rintro ⟨a, b, d⟩; exact ⟨b, by omega⟩
        · rintro ⟨a, b⟩; exact ⟨by omega, a, by omega⟩
      have hb : (fun j => if j = (⟨c', by omega⟩ : Fin (c' + 1)) then decide (B + (c' : ℤ) ∈ S)
          else bitsS S B c' j) = M.enc (τ p) := by
        funext j
        have hj := hS p j
        rw [← hB] at hj
        have : (M.enc (τ p) j) = decide (B + (j.val : ℤ) ∈ S) := by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, hj]
        rw [this]
        by_cases h : j = (⟨c', by omega⟩ : Fin (c' + 1))
        · subst h; simp
        · have h1 : j.val ≠ c' := fun h' => h (Fin.ext h')
          have h2 : j.val < c' := by have := j.isLt; omega
          simp [h, bitsS, h2]
      simp only [act, hm, he, hb, lt_irrefl, dite_false, Bool.false_eq_true, ite_false, ite_true,
        M.dec_enc]
      have hc' : c' ≠ 0 := by omega
      simp only [hc', ite_false]
      rw [← ho]
      congr 1; push_cast; ring
    have e2 : it M q₀ k (c + 1) (conf (.wr o.1 o.2.1 o.2.2 (Fin.last c)) (B + c) S0) =
        conf (.wk o.1 o.2.2 (if o.2.2 then Fin.last c else ⟨c - 2, by omega⟩)) (B - 1)
          (S0 ∪ colS M B o.2.1 0) := by
      have hw := write_phase M q₀ k o.1 o.2.1 o.2.2 B S0 (by omega)
        (fun z hz => ((mem0 z).1 hz).2) (c - 1) (by omega)
      rw [show c - 1 + 1 = c by omega] at hw
      rw [it, Function.iterate_succ_apply', ← it, hw, step_conf]
      have h0 : c - 1 - (c - 1) = 0 := by omega
      have h1 : c - (c - 1) = 1 := by omega
      have hp : (B + c - 1 - ((c - 1 : ℕ) : ℤ)) = B := by omega
      have hcp : 0 < c := by omega
      simp only [act, h0, h1, hp, ite_true, hcp, dite_true, Bool.false_eq_true, ite_false]
      congr 1
      have hnot : B ∉ S0 ∪ colS M B o.2.1 1 := by
        rw [Finset.mem_union, not_or]
        refine ⟨fun h => ((mem0 _).1 h).2 (by omega), fun h => ?_⟩
        obtain ⟨i, h1, -, h2⟩ := mem_colS.1 h; omega
      by_cases hb : M.enc o.2.1 ⟨0, hcp⟩ = true
      · have hins : insert B (S0 ∪ colS M B o.2.1 1) = S0 ∪ colS M B o.2.1 0 := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_union, mem_colS]
          constructor
          · rintro (h | h | ⟨i, h1, h2, h3⟩)
            · exact .inr ⟨⟨0, hcp⟩, by simp, hb, by simp [h]⟩
            · exact .inl h
            · exact .inr ⟨i, by omega, h2, h3⟩
          · rintro (h | ⟨i, h1, h2, h3⟩)
            · exact .inr (.inl h)
            · by_cases h : 1 ≤ i.val
              · exact .inr (.inr ⟨i, h, h2, h3⟩)
              · left; have : i.val = 0 := by omega
                rw [this] at h3; simpa using h3.symm
        have hcard : (S0 ∪ colS M B o.2.1 1).card < k := by
          have h1 := Finset.card_insert_of_notMem hnot
          rw [hins] at h1; omega
        rw [ite_eq_left hb, ite_eq_left hcard, hins]
      · rw [ite_eq_right hb, Finset.erase_eq_of_notMem hnot]
        congr 1
        ext z
        simp only [mem_colS]
        constructor
        · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, by omega, h2, h3⟩
        · rintro ⟨i, h1, h2, h3⟩
          refine ⟨i, ?_, h2, h3⟩
          by_contra h
          have : i = ⟨0, hcp⟩ := Fin.ext (show i.val = 0 by omega)
          rw [this] at h2; exact hb h2
    rw [it, Function.iterate_add_apply, Function.iterate_add_apply, ← it, ← it, ← it, e1, e2]
    cases hr : o.2.2
    · simp only [Bool.false_eq_true, ite_false]
      have := walk_phase M q₀ k o.1 false (S0 ∪ colS M B o.2.1 0) (c - 2) (by omega) (B - 1)
      rw [show c - 2 + 1 = c - 1 by omega] at this
      rw [this]
      congr 1
      simp only [Bool.false_eq_true, ite_false]
      have : ((c - 2 : ℕ) : ℤ) = c - 2 := by omega
      rw [this, hB]; ring
    · simp only [ite_true]
      have := walk_phase M q₀ k o.1 true (S0 ∪ colS M B o.2.1 0) c (by omega) (B - 1)
      rw [show (Fin.last c) = ⟨c, by omega⟩ from rfl, this]
      congr 1
      simp only [ite_true]
      rw [hB]; ring
  · intro p' i
    rw [Finset.mem_union, mem0, mem_colS]
    by_cases hp : p' = p
    · subst hp
      rw [Function.update_self]
      constructor
      · rintro (h | ⟨j, -, h1, h2⟩)
        · exact absurd (by have := i.isLt; constructor <;> omega) h.2
        · have : j = i := Fin.ext (by omega)
          rwa [← this]
      · intro h
        exact .inr ⟨i, Nat.zero_le _, h, by rw [hB]⟩
    · rw [Function.update_of_ne hp, ← hS p' i]
      constructor
      · rintro (h | ⟨j, -, h1, h2⟩)
        · exact h.1
        · have := j.isLt
          exact absurd (col_mem (p := p) (i := i) (by omega) (by omega)) hp
      · intro h
        exact .inl ⟨h, fun h' => hp (col_mem h'.1 h'.2)⟩
  · omega

/-! ### Runs of the machine -/

/-- A configuration of the machine. -/
structure Cfg (Q Γ : Type) where
  q : Q
  p : ℤ
  τ : ℤ → Γ

/-- A machine step with a nonempty bag. -/
def tstep (M : TM Q Γ c) (x : Cfg Q Γ) : Cfg Q Γ :=
  let o := M.δ x.q (x.τ x.p) false
  ⟨o.1, if o.2.2 then x.p + 1 else x.p - 1, Function.update x.τ x.p o.2.1⟩

/-- The agent, with `k` pebbles, is at the start of a machine step in the configuration `x`,
and `hand` counts the pebbles that it holds. -/
def Sim (M : TM Q Γ c) (k : ℕ) (hand : Q → ℕ) (f : FConf (KK Q Γ c)) (x : Cfg Q Γ) : Prop :=
  ∃ S, f = conf (start x.q) (x.p * c) S ∧ Enc M S x.τ ∧ S.card + hand x.q = k

/-- **Simulation.** A machine part that keeps the number of pebbles and does not read the bag
runs on the agent with at most `3c + 2` moves per step. -/
theorem sim_run (M : TM Q Γ c) (q₀ : Q) (k : ℕ) (hc2 : 2 ≤ c) (hand : Q → ℕ) (Main : Q → Prop)
    (hM : ∀ q, Main q → ∀ g e, M.δ q g e = M.δ q g false ∧ Main (M.δ q g false).1 ∧
      hand (M.δ q g false).1 + wt M (M.δ q g false).2.1 = hand q + wt M g)
    (n : ℕ) : ∀ (f : FConf (KK Q Γ c)) (x : Cfg Q Γ), Main x.q → Sim M k hand f x →
      ∃ t ≤ (3 * c + 2) * n, Sim M k hand (it M q₀ k t f) ((tstep M)^[n] x) := by
  induction n with
  | zero => intro f x _ h; exact ⟨0, by simp, h⟩
  | succ n ih =>
    rintro f x hx ⟨S, rfl, h2, h3⟩
    obtain ⟨m1, m2, m3⟩ := hM x.q hx (x.τ x.p) (!decide (S.card < k))
    obtain ⟨t, ht, S', e1, e2, e3⟩ := machine_step M q₀ k hc2 x.q x.p x.τ S h2 _ m1.symm (by omega)
    obtain ⟨t', ht', hs⟩ := ih (it M q₀ k t (conf (start x.q) (x.p * c) S)) (tstep M x) m2
      ⟨S', e1, e2, by
        show S'.card + hand (M.δ x.q (x.τ x.p) false).1 = k
        omega⟩
    refine ⟨t' + t, by rw [Nat.mul_succ]; omega, ?_⟩
    rw [Function.iterate_succ_apply, it, Function.iterate_add_apply]
    exact hs

/-- The run of the agent is the iteration of `it`. `frun (agent M q₀) (some k) t` equals `it M q₀ k t (conf (start q₀) 0 ∅)`: the run starts in `start q₀` at position `0` with the empty tape `∅` and takes `t` steps with supply `some k`. No hypothesis is needed. -/
theorem frun_it (M : TM Q Γ c) (q₀ : Q) (k t : ℕ) :
    frun (agent M q₀) (some k) t = it M q₀ k t (conf (start q₀) 0 ∅) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [it, Function.iterate_succ_apply', ← it, ← ih]; rfl

end Machine

namespace Window

open Machine

/-! ## The carried window -/

/-- The ground tracks of a column: a pebble `A`, a pebble `B`, the origin mark. -/
structure G where
  a : Bool
  b : Bool
  o : Bool
  deriving Fintype

/-- The window tracks of a column: first and last column, spare pebbles `A` and `B` in the
window, two bits of the counter `X` and two bits of the limit `V`. -/
structure Win where
  first : Bool
  last : Bool
  a : Bool
  b : Bool
  xl : Bool
  xh : Bool
  vl : Bool
  vh : Bool
  deriving DecidableEq

instance : Fintype Win :=
  Fintype.ofSurjective (fun b : Fin 8 → Bool => (⟨b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7⟩ : Win))
    (fun w => ⟨![w.first, w.last, w.a, w.b, w.xl, w.xh, w.vl, w.vh], rfl⟩)

/-- A column. -/
abbrev Sym := G × Option Win

/-- The sweeps; the argument is the direction of the current run (`true`: right). -/
inductive Op where
  | start (d : Bool) | inc (d : Bool) | inc2 (d : Bool) | ret (d : Bool) | chkA (d : Bool)
  | putA (d : Bool) | chkB (d : Bool) | chkO (d : Bool) | upd1 | upd2
  deriving Fintype

/-- The two bits that a sweep carries. -/
abbrev Bit2 := Bool × Bool

/-- The states of the machine. -/
inductive Q where
  | setup0 | setup1 | setlast
  | swR (m : Op) (s : Bit2) | swL (m : Op) (s : Bit2)
  | rPick (m : Op) (s : Bit2) | rCar (m : Op) (s : Bit2) (w : Win)
  | rBack (m : Op) (s : Bit2) (done : Bool)
  | lGo (m : Op) (s : Bit2) | lPick (m : Op) (s : Bit2) | lCar (m : Op) (s : Bit2) (w : Win)
  | lTurn (m : Op) (s : Bit2) (done : Bool)
  deriving Fintype

/-- Exchange the pebble `A` of the window with the ground. -/
def swA (g : G) (w : Win) : G × Win := ({ g with a := w.a }, { w with a := g.a })

/-- Exchange the pebble `B` of the window with the ground. -/
def swB (g : G) (w : Win) : G × Win := ({ g with b := w.b }, { w with b := g.b })

/-- What a sweep does in one column of the window. -/
def colAct : Op → Bit2 → G → Win → Bit2 × G × Win
  | .start _, s, g, w =>
    if s.1 = false ∧ w.a = true ∧ w.b = true then
      (s, (swA g w).1, { (swA g w).2 with xl := false, xh := false })
    else ((true, s.2), g, { w with xl := false, xh := false })
  | .inc _, s, g, w => ((w.xl && s.1, s.2), g, { w with xl := w.xl ^^ s.1 })
  | .inc2 _, s, g, w => ((w.xh && s.1, s.2 && (w.xl == w.vl) && ((w.xh ^^ s.1) == w.vh)), g,
      { w with xh := w.xh ^^ s.1 })
  | .ret _, s, g, w =>
    if s.1 = true ∨ (w.a = true ∧ w.b = true) then (s, g, w)
    else if w.b = true then
      (if g.a = true then (s, swA g w) else ((true, false), swB g w))
    else ((true, true), g, w)
  | .chkA _, s, g, w =>
    if s.1 = true ∨ (w.a = true ∧ w.b = true) then (s, g, w)
    else if g.a = true then ((true, true), swA g w) else ((true, false), g, w)
  | .putA _, s, g, w =>
    if s.1 = true ∨ (w.a = true ∧ w.b = true) then (s, g, w) else ((true, false), swA g w)
  | .chkB _, s, g, w =>
    if s.1 = true ∨ (w.a = true ∧ w.b = true) then (s, g, w)
    else if g.b = true then ((true, true), swB g w) else ((true, false), g, w)
  | .chkO _, s, g, w => ((s.1, s.2 || g.o), g, w)
  | .upd1, s, g, w => (((w.vl && w.vh) || (s.1 && (w.vl ^^ w.vh)), s.2), g,
      { w with vl := w.vl ^^ w.vh ^^ s.1 })
  | .upd2, s, g, w => ((w.vh && s.1, s.2), g, { w with vh := w.vh ^^ s.1 })

/-- Shift the window by one block, then sweep. -/
def shiftQ (d : Bool) (m : Op) (s : Bit2) : Q := if d then .rPick m s else .lGo m s

/-- The state after a sweep. -/
def nxt : Op → Bit2 → Q
  | .start d, _ => shiftQ d (.inc d) (true, false)
  | .inc d, s => .swR (.inc2 d) (s.1, true)
  | .inc2 d, s => if s.2 then .swR (.ret d) (false, false) else shiftQ d (.inc d) (true, false)
  | .ret d, s => if s.1 then (if s.2 then shiftQ d (.putA d) (false, false)
      else shiftQ (!d) (.chkA d) (false, false)) else shiftQ (!d) (.chkO d) (false, false)
  | .chkA d, s => if s.2 then .swR (.start d) (false, false)
      else shiftQ (!d) (.chkA d) (false, false)
  | .putA d, _ => shiftQ (!d) (.chkB d) (false, false)
  | .chkB d, s => if s.2 then .swR (.start d) (false, false)
      else shiftQ (!d) (.chkB d) (false, false)
  | .chkO d, s => if s.2 then (if d then .swR (.start false) (false, false)
      else .swR .upd1 (true, false)) else shiftQ (!d) (.chkO d) (false, false)
  | .upd1, s => .swR .upd2 (s.1, false)
  | .upd2, _ => .swR (.start true) (false, false)

/-- A fresh column. -/
def fresh (f : Bool) : Sym := (⟨false, false, true⟩, some ⟨f, false, true, true, false, false, f, false⟩)

/-- The transition function. -/
def delta : Q → Sym → Bool → Q × Sym × Bool
  | .setup0, _, _ => (.setup1, fresh true, true)
  | .setup1, g, e => if e then (.setlast, g, false) else (.setup1, fresh false, true)
  | .setlast, g, _ => (.swL .upd2 (false, false), (g.1, g.2.map (fun w => { w with last := true })),
      false)
  | .swR m s, (g, some w), _ => (.swR m (colAct m s g w).1,
      ((colAct m s g w).2.1, some (colAct m s g w).2.2), true)
  | .swR m s, (g, none), _ => (.swL m s, (g, none), false)
  | .swL m s, (g, some w), _ => (.swL m s, (g, some w), false)
  | .swL m s, (g, none), _ => (nxt m s, (g, none), true)
  | .rPick m s, (g, some w), _ => (.rCar m s w, (g, none), true)
  | .rPick m s, (g, none), _ => (.rPick m s, (g, none), true)
  | .rCar m s w, (g, some v), _ => (.rCar m s w, (g, some v), true)
  | .rCar m s w, (g, none), _ => (.rBack m s w.last, (g, some w), false)
  | .rBack m s f, (g, some v), _ => (.rBack m s f, (g, some v), false)
  | .rBack m s f, (g, none), _ => (if f then .swR m s else .rPick m s, (g, none), true)
  | .lGo m s, (g, some v), _ => (.lGo m s, (g, some v), true)
  | .lGo m s, (g, none), _ => (.lPick m s, (g, none), false)
  | .lPick m s, (g, some w), _ => (.lCar m s w, (g, none), false)
  | .lPick m s, (g, none), _ => (.lPick m s, (g, none), false)
  | .lCar m s w, (g, some v), _ => (.lCar m s w, (g, some v), false)
  | .lCar m s w, (g, none), _ => (.lTurn m s w.first, (g, some w), false)
  | .lTurn m s f, g, _ => (if f then .swR m s else .lGo m s, g, true)

/-- The code of a column by 18 cells. Constant bits are coded by two cells, so that a window
column always holds the same number of pebbles, up to its spare pebbles. -/
def enc (g : Sym) : Fin 18 → Bool :=
  match g.2 with
  | none => ![g.1.a, g.1.b, g.1.o, false, false, false, false, false, false, false, false, false,
      false, false, false, false, false, false]
  | some w => ![g.1.a, g.1.b, g.1.o, true, w.a, w.b, w.first, !w.first, w.last, !w.last,
      w.xl, !w.xl, w.xh, !w.xh, w.vl, !w.vl, w.vh, !w.vh]

/-- The decoding. -/
def dec (b : Fin 18 → Bool) : Sym :=
  (⟨b 0, b 1, b 2⟩, if b 3 then some ⟨b 6, b 8, b 4, b 5, b 10, b 12, b 14, b 16⟩ else none)

/-- The machine. -/
def M : TM Q Sym 18 where
  δ := delta
  enc := enc
  dec := dec
  dec_enc := by
    rintro ⟨g, _ | w⟩ <;> rfl

/-- The number of pebbles in a column. -/
def wS (g : Sym) : ℕ := g.1.a.toNat + g.1.b.toNat + g.1.o.toNat +
  match g.2 with
  | none => 0
  | some w => 7 + w.a.toNat + w.b.toNat

/-- The sum over a vector cons. For `a : Bool` and `f : Fin n → Bool`, the sum of the `toNat` values of `Matrix.vecCons a f` over all indices equals `a.toNat + ∑ i, (f i).toNat`: the head contributes `a.toNat` and the tail contributes the sum over `f`. No hypothesis is needed. -/
theorem sum_cons {n : ℕ} (a : Bool) (f : Fin n → Bool) :
    ∑ i, (Matrix.vecCons a f i).toNat = a.toNat + ∑ i, (f i).toNat := Fin.sum_univ_succ _

/-- The pebble count of a window symbol agrees with its weight. `wt M g` counts the true bits of the encoding `M.enc g` (for the window machine `M`), and `wS g` is the direct count from the ground bits `g.1.a`, `g.1.b`, `g.1.o` plus, when `g.2` is `some w`, the seven constant pebbles and the spare pebbles `w.a`, `w.b`. The two counts are equal. No hypothesis is needed. -/
theorem wt_eq (g : Sym) : wt M g = wS g := by
  have h1 : ∀ x : Bool, (if x = true then 1 else 0) = x.toNat := by decide
  have h2 : ∀ x : Bool, (!x).toNat = 1 - x.toNat := by decide
  unfold wt
  rw [Finset.card_filter]
  simp only [h1]
  rcases g with ⟨g, _ | w⟩
  · have e : M.enc (g, none) = ![g.a, g.b, g.o, false, false, false, false, false, false, false,
      false, false, false, false, false, false, false, false] := rfl
    rw [e]
    simp only [sum_cons, Finset.univ_eq_empty, Finset.sum_empty, wS, Bool.toNat_false]
    omega
  · have e : M.enc (g, some w) = ![g.a, g.b, g.o, true, w.a, w.b, w.first, !w.first, w.last,
      !w.last, w.xl, !w.xl, w.xh, !w.xh, w.vl, !w.vl, w.vh, !w.vh] := rfl
    rw [e]
    simp only [sum_cons, Finset.univ_eq_empty, Finset.sum_empty, wS, Bool.toNat_true, h2]
    have b1 := Bool.toNat_le w.first
    have b2 := Bool.toNat_le w.last
    have b3 := Bool.toNat_le w.xl
    have b4 := Bool.toNat_le w.xh
    have b5 := Bool.toNat_le w.vl
    have b6 := Bool.toNat_le w.vh
    omega

/-- The pebbles in the hand of the machine. -/
def hand : Q → ℕ
  | .rCar _ _ w => 7 + w.a.toNat + w.b.toNat
  | .lCar _ _ w => 7 + w.a.toNat + w.b.toNat
  | _ => 0

/-- The states after the setup. -/
def Main : Q → Prop
  | .setup0 => False
  | .setup1 => False
  | _ => True

/-- A sweep preserves the pebble count of a window column. `colAct m s g w` acts on the ground track `g` and the window track `w` for sweep `m` carrying bits `s`, and the output column `((colAct m s g w).2.1, some (colAct m s g w).2.2)` has the same `wS` as the input column `(g, some w)`: exchanging spare pebbles between the ground and the window does not change the total. No hypothesis is needed. -/
theorem trans_wt (m : Op) (s : Bit2) (g : G) (w : Win) :
    wS ((colAct m s g w).2.1, some (colAct m s g w).2.2) = wS (g, some w) := by
  cases m <;> simp only [colAct] <;> (repeat' split) <;> simp only [wS, swA, swB] <;> omega

/-- The state after a sweep is a main state and carries nothing. `nxt m s` is the state following sweep `m` with carried bits `s`, and `Main (nxt m s)` holds (it is never `setup0` or `setup1`) with `hand (nxt m s) = 0`: the agent holds no pebbles in its hand at that point. No hypothesis is needed. -/
theorem main_nxt (m : Op) (s : Bit2) : Main (nxt m s) ∧ hand (nxt m s) = 0 := by
  cases m <;> simp only [nxt, shiftQ] <;> (repeat' split) <;> exact ⟨trivial, rfl⟩

/-- One step from a main state conserves pebbles. Under `hq : Main q` (so `q` is past the setup), a step `delta q g false` on the symbol `g` with the empty-bag flag `false` stays in a main state, `(delta q g false).1`, and `hand (delta q g false).1 + wS (delta q g false).2.1 = hand q + wS g`: the pebbles in hand plus the pebbles coding the current symbol are unchanged. The bag flag is `false` here; main states ignore it (see `delta_bag`). -/
theorem conserve_aux (q : Q) (hq : Main q) (g : Sym) : Main (delta q g false).1 ∧
    hand (delta q g false).1 + wS (delta q g false).2.1 = hand q + wS g := by
  rcases g with ⟨g, v⟩
  cases q with
  | setup0 => exact hq.elim
  | setup1 => exact hq.elim
  | setlast => cases v <;> exact ⟨trivial, rfl⟩
  | swR m s =>
    cases v with
    | none => exact ⟨trivial, rfl⟩
    | some v => exact ⟨trivial, congrArg (0 + ·) (trans_wt m s g v)⟩
  | swL m s =>
    cases v with
    | none => exact ⟨(main_nxt m s).1, congrArg (· + wS (g, none)) (main_nxt m s).2⟩
    | some v => exact ⟨trivial, rfl⟩
  | rPick m s =>
    cases v with
    | none => exact ⟨trivial, rfl⟩
    | some v => exact ⟨trivial, by simp only [delta, hand, wS]; omega⟩
  | rCar m s w =>
    cases v with
    | none =>
      refine ⟨trivial, ?_⟩
      show 0 + (g.a.toNat + g.b.toNat + g.o.toNat + (7 + w.a.toNat + w.b.toNat)) =
        7 + w.a.toNat + w.b.toNat + (g.a.toNat + g.b.toNat + g.o.toNat + 0)
      omega
    | some v => exact ⟨trivial, rfl⟩
  | rBack m s f => cases v <;> cases f <;> exact ⟨trivial, rfl⟩
  | lGo m s => cases v <;> exact ⟨trivial, rfl⟩
  | lPick m s =>
    cases v with
    | none => exact ⟨trivial, rfl⟩
    | some v => exact ⟨trivial, by simp only [delta, hand, wS]; omega⟩
  | lCar m s w =>
    cases v with
    | none =>
      refine ⟨trivial, ?_⟩
      show 0 + (g.a.toNat + g.b.toNat + g.o.toNat + (7 + w.a.toNat + w.b.toNat)) =
        7 + w.a.toNat + w.b.toNat + (g.a.toNat + g.b.toNat + g.o.toNat + 0)
      omega
    | some v => exact ⟨trivial, rfl⟩
  | lTurn m s f => cases f <;> exact ⟨trivial, rfl⟩

theorem delta_bag (q : Q) (hq : Main q) (g : Sym) (e : Bool) : delta q g e = delta q g false := by
  rcases g with ⟨g, v⟩
  cases q with
  | setup0 => exact hq.elim
  | setup1 => exact hq.elim
  | _ => cases v <;> rfl

theorem conserve : ∀ q, Main q → ∀ g e, M.δ q g e = M.δ q g false ∧ Main (M.δ q g false).1 ∧
    hand (M.δ q g false).1 + wt M (M.δ q g false).2.1 = hand q + wt M g := by
  intro q hq g e
  rw [wt_eq, wt_eq]
  exact ⟨delta_bag q hq g e, conserve_aux q hq g⟩

end Window

namespace Window

open Machine

/-! ### Sweeps and shifts of the window -/

/-- A configuration of the machine. -/
abbrev C := Cfg Q Sym

theorem st1 {q q' : Q} {p : ℤ} {τ : ℤ → Sym} {g : Sym} {r : Bool}
    (h : delta q (τ p) false = (q', g, r)) :
    tstep M ⟨q, p, τ⟩ = ⟨q', if r then p + 1 else p - 1, Function.update τ p g⟩ := by
  simp only [tstep, M, h]

theorem st1_same {q q' : Q} {p : ℤ} {τ : ℤ → Sym} {r : Bool}
    (h : delta q (τ p) false = (q', τ p, r)) :
    tstep M ⟨q, p, τ⟩ = ⟨q', if r then p + 1 else p - 1, τ⟩ := by
  rw [st1 h, Function.update_eq_self]

theorem passR {q : Q} {τ : ℤ → Sym} (L : ℕ) : ∀ p : ℤ,
    (∀ j : ℕ, j < L → delta q (τ (p + j)) false = (q, τ (p + j), true)) →
    (tstep M)^[L] ⟨q, p, τ⟩ = ⟨q, p + L, τ⟩ := by
  induction L with
  | zero => intro p _; simp
  | succ L ih =>
    intro p h
    have h0 := h 0 (Nat.succ_pos L)
    simp only [Nat.cast_zero, add_zero] at h0
    rw [Function.iterate_succ_apply, st1_same h0]
    simp only [ite_true]
    rw [ih (p + 1) (fun j hj => by
      have := h (j + 1) (by omega); push_cast at this
      rwa [show p + 1 + (j : ℤ) = p + ((j : ℤ) + 1) by ring])]
    congr 1; push_cast; ring

theorem passL {q : Q} {τ : ℤ → Sym} (L : ℕ) : ∀ p : ℤ,
    (∀ j : ℕ, j < L → delta q (τ (p - j)) false = (q, τ (p - j), false)) →
    (tstep M)^[L] ⟨q, p, τ⟩ = ⟨q, p - L, τ⟩ := by
  induction L with
  | zero => intro p _; simp
  | succ L ih =>
    intro p h
    have h0 := h 0 (Nat.succ_pos L)
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [Function.iterate_succ_apply, st1_same h0]
    simp only [Bool.false_eq_true, ite_false]
    rw [ih (p - 1) (fun j hj => by
      have := h (j + 1) (by omega); push_cast at this
      rwa [show p - 1 - (j : ℤ) = p - ((j : ℤ) + 1) by ring])]
    congr 1; push_cast; ring

/-- The tape with the ground `gr` and a window of `n` columns from `h` on. The column at `P`
holds the content of index `P % n`. -/
def tape (n : ℕ) (h : ℤ) (w : ℤ → Win) (gr : ℤ → G) : ℤ → Sym :=
  fun P => (gr P, if h ≤ P ∧ P < h + n then some (w (P % n)) else none)

theorem tape_in {n : ℕ} {h : ℤ} {w : ℤ → Win} {gr : ℤ → G} {P : ℤ} (h1 : h ≤ P)
    (h2 : P < h + n) : tape n h w gr P = (gr P, some (w (P % n))) := by
  simp [tape, h1, h2]

theorem tape_out {n : ℕ} {h : ℤ} {w : ℤ → Win} {gr : ℤ → G} {P : ℤ} (h1 : P < h ∨ h + n ≤ P) :
    tape n h w gr P = (gr P, none) := by
  have : ¬ (h ≤ P ∧ P < h + n) := by omega
  simp [tape, this]

theorem iter_add {X : Type} (f : X → X) {a b : ℕ} {x y z : X} (h1 : f^[a] x = y)
    (h2 : f^[b] y = z) : f^[b + a] x = z := by
  rw [Function.iterate_add_apply, h1, h2]

/-- From the first unmarked column on the right, back to the first column of the window. -/
theorem sweep_back (n : ℕ) (h : ℤ) (w : ℤ → Win) (gr : ℤ → G) (m : Op) (s : Bit2) (t : ℤ)
    (ht : t = h + n - 1) :
    (tstep M)^[1 + n] ⟨.swL m s, t, tape n h w gr⟩ = ⟨nxt m s, h, tape n h w gr⟩ := by
  refine iter_add _ (passL n t fun j hj => ?_) ?_
  · rw [tape_in (by omega) (by omega)]; rfl
  · rw [Function.iterate_one, st1_same (q' := nxt m s) (r := true)
      (by rw [tape_out (by omega)]; rfl)]
    simp only [ite_true]
    congr 1; omega

/-- **A sweep.** -/
theorem sweep (n : ℕ) (h : ℤ) (w w' : ℤ → Win) (gr gr' : ℤ → G) (m : Op) (s : ℕ → Bit2)
    (hs : ∀ j : ℕ, j < n → colAct m (s j) (gr (h + j)) (w ((h + j) % n)) =
      (s (j + 1), gr' (h + j), w' ((h + j) % n)))
    (ho : ∀ P, P < h ∨ h + n ≤ P → gr' P = gr P) :
    (tstep M)^[2 * n + 2] ⟨.swR m (s 0), h, tape n h w gr⟩ = ⟨nxt m (s n), h, tape n h w' gr'⟩ := by
  let mix : ℕ → ℤ → Sym := fun j P => if P < h + j then tape n h w' gr' P else tape n h w gr P
  have h1 : ∀ j : ℕ, j ≤ n → (tstep M)^[j] ⟨.swR m (s 0), h, tape n h w gr⟩ =
      ⟨.swR m (s j), h + j, mix j⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      have : mix 0 = tape n h w gr := by
        funext P
        simp only [mix, Nat.cast_zero, add_zero]
        split
        · rw [tape_out (.inl ‹_›), tape_out (.inl ‹_›), ho P (.inl ‹_›)]
        · rfl
      rw [this]; simp
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      have e : mix j (h + j) = (gr (h + j), some (w ((h + j) % n))) := by
        simp only [mix, lt_irrefl, ite_false]; exact tape_in (by omega) (by omega)
      rw [st1 (q' := .swR m (s (j + 1))) (g := (gr' (h + j), some (w' ((h + j) % n)))) (r := true)
        (by rw [e]; simp only [delta, hs j (by omega)])]
      simp only [ite_true]
      congr 1
      · push_cast; ring
      · funext P
        by_cases hP : P = h + j
        · subst hP
          rw [Function.update_self]
          simp only [mix]
          rw [ite_eq_left (by push_cast; omega), tape_in (by omega) (by omega)]
        · rw [Function.update_of_ne hP]
          simp only [mix]
          by_cases h2 : P < h + j
          · rw [ite_eq_left h2, ite_eq_left (by push_cast; omega)]
          · rw [ite_eq_right h2, ite_eq_right (by push_cast; omega)]
  have h2 : mix n = tape n h w' gr' := by
    funext P
    simp only [mix]
    split
    · rfl
    · rw [tape_out (.inr (by omega)), tape_out (.inr (by omega)), ho P (.inr (by omega))]
  have h3 := h1 n le_rfl
  rw [h2] at h3
  have h4 : (tstep M)^[1] ⟨.swR m (s n), h + n, tape n h w' gr'⟩ =
      ⟨.swL m (s n), h + n - 1, tape n h w' gr'⟩ := by
    rw [Function.iterate_one, st1_same (q' := .swL m (s n)) (r := false)
      (by rw [tape_out (by omega)]; rfl)]
    simp
  have h5 := iter_add _ (iter_add _ h3 h4) (sweep_back n h w' gr' m (s n) _ rfl)
  rwa [show 1 + n + (1 + n) = 2 * n + 2 by ring] at h5

/-- One column of a shift to the right. -/
theorem rotR (n : ℕ) (hn : 1 ≤ n) (h : ℤ) (w : ℤ → Win) (gr : ℤ → G) (m : Op) (s : Bit2) :
    (tstep M)^[2 * n + 1] ⟨.rPick m s, h, tape n h w gr⟩ =
      ⟨if (w (h % n)).last then .swR m s else .rPick m s, h + 1, tape n (h + 1) w gr⟩ := by
  set τ := Function.update (tape n h w gr) h (gr h, none) with hτ
  have a1 : (tstep M)^[1] ⟨.rPick m s, h, tape n h w gr⟩ = ⟨.rCar m s (w (h % n)), h + 1, τ⟩ := by
    rw [Function.iterate_one, st1 (q' := .rCar m s (w (h % n))) (g := (gr h, none)) (r := true)
      (by rw [tape_in le_rfl (by omega)]; rfl)]
    simp [hτ]
  have t1 : ∀ P, P ≠ h → τ P = tape n h w gr P := fun P hP => Function.update_of_ne hP _ _
  have a2 := passR (q := .rCar m s (w (h % n))) (τ := τ) (n - 1) (h + 1) (fun j hj => by
    rw [t1 _ (by omega), tape_in (by omega) (by omega)]; rfl)
  have hτ2 : Function.update τ (h + n) (gr (h + n), some (w (h % n))) = tape n (h + 1) w gr := by
    funext P
    by_cases h1 : P = h + n
    · subst h1
      rw [Function.update_self, tape_in (by omega) (by omega), Int.add_emod_right]
    · rw [Function.update_of_ne h1]
      by_cases h2 : P = h
      · subst h2; rw [hτ, Function.update_self, tape_out (by omega)]
      · rw [t1 _ h2]
        by_cases h3 : h ≤ P ∧ P < h + n
        · rw [tape_in h3.1 h3.2, tape_in (by omega) (by omega)]
        · rw [tape_out (by omega), tape_out (by omega)]
  have a3 : (tstep M)^[1] ⟨.rCar m s (w (h % n)), h + 1 + ((n - 1 : ℕ) : ℤ), τ⟩ =
      ⟨.rBack m s (w (h % n)).last, h + n - 1, tape n (h + 1) w gr⟩ := by
    have e : h + 1 + ((n - 1 : ℕ) : ℤ) = h + n := by omega
    rw [e, Function.iterate_one, st1 (q' := .rBack m s (w (h % n)).last)
      (g := (gr (h + n), some (w (h % n)))) (r := false)
      (by rw [t1 _ (by omega), tape_out (by omega)]; rfl), hτ2]
    simp
  have a4 := passL (q := .rBack m s (w (h % n)).last) (τ := tape n (h + 1) w gr) (n - 1)
    (h + n - 1) (fun j hj => by rw [tape_in (by omega) (by omega)]; rfl)
  have a5 : (tstep M)^[1] ⟨.rBack m s (w (h % n)).last, h + n - 1 - ((n - 1 : ℕ) : ℤ),
      tape n (h + 1) w gr⟩ =
      ⟨if (w (h % n)).last then .swR m s else .rPick m s, h + 1, tape n (h + 1) w gr⟩ := by
    have e : h + n - 1 - ((n - 1 : ℕ) : ℤ) = h := by omega
    rw [e, Function.iterate_one, st1_same
      (q' := if (w (h % n)).last then .swR m s else .rPick m s) (r := true)
      (by rw [tape_out (by omega)]; rfl)]
    simp
  have := iter_add _ (iter_add _ (iter_add _ (iter_add _ a1 a2) a3) a4) a5
  rwa [show 1 + (n - 1 + (1 + (n - 1 + 1))) = 2 * n + 1 by omega] at this

/-- One column of a shift to the left. -/
theorem rotL (n : ℕ) (hn : 1 ≤ n) (h : ℤ) (w : ℤ → Win) (gr : ℤ → G) (m : Op) (s : Bit2) :
    (tstep M)^[2 * n + 3] ⟨.lGo m s, h, tape n h w gr⟩ =
      ⟨if (w ((h - 1) % n)).first then .swR m s else .lGo m s, h - 1, tape n (h - 1) w gr⟩ := by
  have hmod : (h + n - 1) % n = (h - 1) % n := by
    rw [show h + n - 1 = h - 1 + n by ring, Int.add_emod_right]
  set c := w ((h - 1) % n) with hc
  set τ := Function.update (tape n h w gr) (h + n - 1) (gr (h + n - 1), none) with hτ
  have a0 := passR (q := .lGo m s) (τ := tape n h w gr) n h (fun j hj => by
    rw [tape_in (by omega) (by omega)]; rfl)
  have a1 : (tstep M)^[1] ⟨.lGo m s, h + n, tape n h w gr⟩ =
      ⟨.lPick m s, h + n - 1, tape n h w gr⟩ := by
    rw [Function.iterate_one, st1_same (q' := .lPick m s) (r := false)
      (by rw [tape_out (by omega)]; rfl)]
    simp
  have a2 : (tstep M)^[1] ⟨.lPick m s, h + n - 1, tape n h w gr⟩ =
      ⟨.lCar m s c, h + n - 1 - 1, τ⟩ := by
    rw [Function.iterate_one, st1 (q' := .lCar m s c) (g := (gr (h + n - 1), none)) (r := false)
      (by rw [tape_in (by omega) (by omega), hmod]; rfl)]
    simp [hτ]
  have t1 : ∀ P, P ≠ h + n - 1 → τ P = tape n h w gr P := fun P hP => Function.update_of_ne hP _ _
  have a3 := passL (q := .lCar m s c) (τ := τ) (n - 1) (h + n - 1 - 1) (fun j hj => by
    rw [t1 _ (by omega), tape_in (by omega) (by omega)]; rfl)
  have hτ2 : Function.update τ (h - 1) (gr (h - 1), some c) = tape n (h - 1) w gr := by
    funext P
    by_cases h1 : P = h - 1
    · subst h1
      rw [Function.update_self, tape_in (by omega) (by omega)]
    · rw [Function.update_of_ne h1]
      by_cases h2 : P = h + n - 1
      · subst h2; rw [hτ, Function.update_self, tape_out (by omega)]
      · rw [t1 _ h2]
        by_cases h3 : h ≤ P ∧ P < h + n
        · rw [tape_in h3.1 h3.2, tape_in (by omega) (by omega)]
        · rw [tape_out (by omega), tape_out (by omega)]
  have a4 : (tstep M)^[1] ⟨.lCar m s c, h + n - 1 - 1 - ((n - 1 : ℕ) : ℤ), τ⟩ =
      ⟨.lTurn m s c.first, h - 1 - 1, tape n (h - 1) w gr⟩ := by
    have e : h + n - 1 - 1 - ((n - 1 : ℕ) : ℤ) = h - 1 := by omega
    rw [e, Function.iterate_one, st1 (q' := .lTurn m s c.first)
      (g := (gr (h - 1), some c)) (r := false)
      (by rw [t1 _ (by omega), tape_out (by omega)]; rfl), hτ2]
    simp
  have a5 : (tstep M)^[1] ⟨.lTurn m s c.first, h - 1 - 1, tape n (h - 1) w gr⟩ =
      ⟨if c.first then .swR m s else .lGo m s, h - 1, tape n (h - 1) w gr⟩ := by
    rw [Function.iterate_one, st1_same
      (q' := if c.first then .swR m s else .lGo m s) (r := true) rfl]
    simp
  have := iter_add _ (iter_add _ (iter_add _ (iter_add _ (iter_add _ a0 a1) a2) a3) a4) a5
  rwa [show 1 + (1 + (n - 1 + (1 + (1 + n)))) = 2 * n + 3 by omega] at this

theorem emod_block (n : ℕ) (z : ℤ) (j : ℕ) (hj : j < n) : (z * n + j) % (n : ℤ) = j := by
  rw [add_comm, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem ediv_block (n : ℕ) (z : ℤ) (j : ℕ) (hj : j < n) : (z * n + j) / (n : ℤ) = z := by
  rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  simp

/-- **A shift by one block** in the direction `d`. -/
theorem shift (n : ℕ) (hn : 1 ≤ n) (z : ℤ) (w : ℤ → Win) (gr : ℤ → G) (d : Bool) (m : Op)
    (s : Bit2) (hf : ∀ j : ℕ, j < n → (w j).first = decide (j = 0))
    (hl : ∀ j : ℕ, j < n → (w j).last = decide (j + 1 = n)) :
    ∃ t ≤ 5 * n ^ 2, (tstep M)^[t] ⟨shiftQ d m s, z * n, tape n (z * n) w gr⟩ =
      ⟨.swR m s, (if d then z + 1 else z - 1) * n,
        tape n ((if d then z + 1 else z - 1) * n) w gr⟩ := by
  have hn2 : n ≤ n * n := Nat.le_mul_self n
  cases d with
  | true =>
    have h1 : ∀ i : ℕ, i < n → (tstep M)^[(2 * n + 1) * i] ⟨.rPick m s, z * n, tape n (z * n) w gr⟩ =
        ⟨.rPick m s, z * n + i, tape n (z * n + i) w gr⟩ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := iter_add _ (ih (by omega)) (rotR n hn _ w gr m s)
        rw [emod_block n z i (by omega), hl i (by omega), decide_eq_false (by omega)] at this
        rw [show (2 * n + 1) * (i + 1) = 2 * n + 1 + (2 * n + 1) * i by ring, this]
        simp [add_assoc]
    have h2 := iter_add _ (h1 (n - 1) (by omega)) (rotR n hn _ w gr m s)
    rw [emod_block n z (n - 1) (by omega), hl (n - 1) (by omega),
      decide_eq_true (show n - 1 + 1 = n by omega)] at h2
    refine ⟨_, ?_, h2.trans ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith
    · have : z * n + ((n - 1 : ℕ) : ℤ) + 1 = (z + 1) * n := by
        rw [Nat.cast_sub hn]; push_cast; ring
      simp only [ite_true, this]
  | false =>
    have hr : ∀ i : ℕ, i < n → z * n - i - 1 = (z - 1) * n + ((n - 1 - i : ℕ) : ℤ) := by
      intro i hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; push_cast; ring
    have h1 : ∀ i : ℕ, i < n → (tstep M)^[(2 * n + 3) * i] ⟨.lGo m s, z * n, tape n (z * n) w gr⟩ =
        ⟨.lGo m s, z * n - i, tape n (z * n - i) w gr⟩ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := iter_add _ (ih (by omega)) (rotL n hn _ w gr m s)
        rw [hr i (by omega), emod_block n (z - 1) _ (by omega), hf _ (by omega),
          decide_eq_false (by omega), ← hr i (by omega)] at this
        rw [show (2 * n + 3) * (i + 1) = 2 * n + 3 + (2 * n + 3) * i by ring, this]
        simp [sub_sub]
    have h2 := iter_add _ (h1 (n - 1) (by omega)) (rotL n hn _ w gr m s)
    rw [hr (n - 1) (by omega), emod_block n (z - 1) _ (by omega), hf _ (by omega),
      decide_eq_true (show n - 1 - (n - 1) = 0 by omega)] at h2
    refine ⟨_, ?_, h2.trans ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith
    · simp

/-! ### Abstract states -/

/-- An abstract state: the block of the window, the blocks of the pebbles `A_j`, `B_j` (`none`:
in the window), the counter and the limit. -/
structure AS where
  z : ℤ
  pA : ℕ → Option ℤ
  pB : ℕ → Option ℤ
  X : ℕ
  V : ℕ

/-- The content of index `j`. -/
def wN (n : ℕ) (x : AS) (j : ℕ) : Win :=
  ⟨decide (j = 0), decide (j + 1 = n), decide (x.pA j = none), decide (x.pB j = none),
    x.X.testBit j, x.X.testBit (n + j), x.V.testBit j, x.V.testBit (n + j)⟩

/-- The ground in column `j` of block `z`. -/
def gN (x : AS) (z : ℤ) (j : ℕ) : G :=
  ⟨decide (x.pA j = some z), decide (x.pB j = some z), decide (z = 0)⟩

/-- The machine configuration of an abstract state. -/
def cf (n : ℕ) (q : Q) (x : AS) : C :=
  ⟨q, x.z * n, tape n (x.z * n) (fun j => wN n x j.toNat) (fun P => gN x (P / n) (P % n).toNat)⟩

/-- At most `N` operations of `5 n²` steps each lead from `c` to `c'`. -/
def Go (n N : ℕ) (c c' : C) : Prop := ∃ t ≤ N * (5 * n ^ 2), (tstep M)^[t] c = c'

theorem Go.trans {n N N' : ℕ} {a b c : C} (h : Go n N a b) (h' : Go n N' b c) :
    Go n (N + N') a c := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨t', h1', h2'⟩ := h'
  exact ⟨t' + t, by rw [Nat.add_mul]; omega, iter_add _ h2 h2'⟩

theorem Go.refl (n : ℕ) (a : C) : Go n 0 a a := ⟨0, by simp, rfl⟩

theorem Go.mono {n N N' : ℕ} {a b : C} (h : Go n N a b) (hN : N ≤ N') : Go n N' a b := by
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨t, h1.trans (Nat.mul_le_mul_right _ hN), h2⟩

theorem go_sweep {n : ℕ} (hn : 1 ≤ n) (m : Op) (s : ℕ → Bit2) (x x' : AS) (hz : x'.z = x.z)
    (hs : ∀ j < n, colAct m (s j) (gN x x.z j) (wN n x j) = (s (j + 1), gN x' x.z j, wN n x' j))
    (ho : ∀ j < n, ∀ z ≠ x.z, (x'.pA j = some z ↔ x.pA j = some z) ∧
      (x'.pB j = some z ↔ x.pB j = some z)) :
    Go n 1 (cf n (.swR m (s 0)) x) (cf n (nxt m (s n)) x') := by
  refine ⟨2 * n + 2, by nlinarith, ?_⟩
  unfold cf
  rw [hz]
  refine sweep n _ _ _ _ _ m s (fun j hj => ?_) (fun P hP => ?_)
  · simp only [emod_block n x.z j hj, ediv_block n x.z j hj, Int.toNat_natCast]
    exact hs j hj
  · have h0 : (0 : ℤ) < n := by omega
    have h1 := Int.emod_nonneg P h0.ne'
    have h2 := Int.emod_lt_of_pos P h0
    have h3 := Int.mul_ediv_add_emod P n
    have h4 : P / n ≠ x.z := by
      intro h
      rw [h, mul_comm] at h3
      omega
    obtain ⟨a, b⟩ := ho (P % n).toNat (by omega) _ h4
    simp only [gN, a, b]

theorem go_shift {n : ℕ} (hn : 1 ≤ n) (d : Bool) (m : Op) (s : Bit2) (x : AS) :
    Go n 1 (cf n (shiftQ d m s) x)
      (cf n (.swR m s) { x with z := if d then x.z + 1 else x.z - 1 }) := by
  obtain ⟨t, h1, h2⟩ := shift n hn x.z (fun j => wN n x j.toNat)
    (fun P => gN x (P / n) (P % n).toNat) d m s (fun j _ => by simp [wN]) (fun j _ => by simp [wN])
  exact ⟨t, by omega, h2⟩

end Window

namespace Algo

open Machine Window

/-! ## Binary counters in the window -/

/-- The carry into bit `j` of `a + b + c`. -/
def carry (a b c j : ℕ) : Bool := decide (2 ^ j ≤ a % 2 ^ j + b % 2 ^ j + c)

theorem add_bit (a b c j : ℕ) (hc : c ≤ 1) :
    (a + b + c).testBit j = (a.testBit j ^^ b.testBit j ^^ carry a b c j) ∧
    carry a b c (j + 1) =
      ((a.testBit j && b.testBit j) || (carry a b c j && (a.testBit j ^^ b.testBit j))) := by
  have hP : 0 < 2 ^ j := Nat.two_pow_pos j
  simp only [carry, Nat.testBit_eq_decide_div_mod_eq, pow_succ, Nat.mod_mul]
  generalize 2 ^ j = P at *
  have ha := Nat.div_add_mod a P
  have hb := Nat.div_add_mod b P
  have ha' := Nat.mod_lt a hP
  have hb' := Nat.mod_lt b hP
  have hs : (a + b + c) / P = a / P + b / P + (a % P + b % P + c) / P := by
    have : a + b + c = (a % P + b % P + c) + P * (a / P + b / P) := by
      rw [Nat.mul_add]; omega
    conv_lhs => rw [this]
    rw [Nat.add_mul_div_left _ _ hP]; ring
  rw [hs]
  have hq : (a % P + b % P + c) / P = if P ≤ a % P + b % P + c then 1 else 0 := by
    split
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  rw [hq]
  rcases Nat.mod_two_eq_zero_or_one (a / P) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (b / P) with h2 | h2 <;>
  by_cases h3 : P ≤ a % P + b % P + c <;>
  simp only [h1, h2, h3, ite_true, ite_false] <;>
  constructor <;> simp <;> omega

/-- The low `n` bits of `a` below the other bits of `b`. -/
def mixN (n a b : ℕ) : ℕ := 2 ^ n * (b / 2 ^ n) + a % 2 ^ n

theorem mix_lo {n a b j : ℕ} (h : j < n) : (mixN n a b).testBit j = a.testBit j := by
  rw [mixN, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos n)), ite_eq_left h,
    Nat.testBit_mod_two_pow]
  simp [h]

theorem mix_hi {n a b j : ℕ} : (mixN n a b).testBit (n + j) = b.testBit (n + j) := by
  rw [mixN, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos n)),
    ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.testBit_div_two_pow, add_comm]

variable {n : ℕ}

theorem sweep' (hn : 1 ≤ n) {m : Op} {s0 : Bit2} {q' : Q} (s : ℕ → Bit2) {x x' : AS}
    (h0 : s 0 = s0) (hq : nxt m (s n) = q') (hz : x'.z = x.z)
    (hs : ∀ j < n, colAct m (s j) (gN x x.z j) (wN n x j) = (s (j + 1), gN x' x.z j, wN n x' j))
    (ho : ∀ j < n, ∀ z ≠ x.z, (x'.pA j = some z ↔ x.pA j = some z) ∧
      (x'.pB j = some z ↔ x.pB j = some z)) :
    Go n 1 (cf n (.swR m s0) x) (cf n q' x') := by
  have := go_sweep hn m s x x' hz hs ho
  rwa [h0, hq] at this

theorem pow_two_mul (n : ℕ) : (4 : ℕ) ^ n = 2 ^ (n + n) := by
  rw [← two_mul, pow_mul]; norm_num

theorem bits_eq {a b : ℕ} (ha : a < 4 ^ n) (hb : b < 4 ^ n)
    (h : ∀ i < n, a.testBit i = b.testBit i ∧ a.testBit (n + i) = b.testBit (n + i)) : a = b := by
  rw [pow_two_mul] at ha hb
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases h1 : i < n
  · exact (h i h1).1
  · by_cases h2 : i < n + n
    · have := (h (i - n) (by omega)).2
      rwa [show n + (i - n) = i by omega] at this
    · have h3 : 2 ^ (n + n) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- Adding one to the counter and comparing it with the limit. -/
theorem go_inc (hn : 1 ≤ n) (d : Bool) (x : AS) (hX : x.X + 1 < 4 ^ n) (hV : x.V < 4 ^ n) :
    Go n 2 (cf n (.swR (.inc d) (true, false)) x)
      (cf n (if x.X + 1 = x.V then .swR (.ret d) (false, false) else shiftQ d (.inc d) (true, false))
        { x with X := x.X + 1 }) := by
  have hb := fun j => add_bit x.X 0 1 j le_rfl
  simp only [add_zero, Nat.zero_testBit, Bool.xor_false, Bool.and_false, Bool.false_or] at hb
  have h1 : Go n 1 (cf n (.swR (.inc d) (true, false)) x)
      (cf n (.swR (.inc2 d) (carry x.X 0 1 n, true)) { x with X := mixN n (x.X + 1) x.X }) := by
    refine sweep' hn (fun j => (carry x.X 0 1 j, false)) (by simp [carry, Nat.mod_one]) rfl rfl
      (fun j hj => ?_) (fun j _ z _ => ⟨Iff.rfl, Iff.rfl⟩)
    simp only [colAct, wN, gN, mix_lo hj, mix_hi, (hb j).1, (hb j).2, Bool.and_comm]
  have h2 : Go n 1 (cf n (.swR (.inc2 d) (carry x.X 0 1 n, true)) { x with X := mixN n (x.X + 1) x.X })
      (cf n (if x.X + 1 = x.V then .swR (.ret d) (false, false) else shiftQ d (.inc d) (true, false))
        { x with X := x.X + 1 }) := by
    refine sweep' hn (fun j => (carry x.X 0 1 (n + j), decide (∀ i < j,
      (x.X + 1).testBit i = x.V.testBit i ∧ (x.X + 1).testBit (n + i) = x.V.testBit (n + i))))
      (by simp) ?_ rfl (fun j hj => ?_) (fun j _ z _ => ⟨Iff.rfl, Iff.rfl⟩)
    · have : decide (∀ i < n, (x.X + 1).testBit i = x.V.testBit i ∧
          (x.X + 1).testBit (n + i) = x.V.testBit (n + i)) = decide (x.X + 1 = x.V) := by
        rw [decide_eq_decide]
        exact ⟨bits_eq hX hV, fun h i _ => by rw [h]; exact ⟨rfl, rfl⟩⟩
      simp only [nxt, this, decide_eq_true_eq]
    · have hall : decide (∀ i < j + 1, (x.X + 1).testBit i = x.V.testBit i ∧
          (x.X + 1).testBit (n + i) = x.V.testBit (n + i)) =
          (decide (∀ i < j, (x.X + 1).testBit i = x.V.testBit i ∧
          (x.X + 1).testBit (n + i) = x.V.testBit (n + i)) &&
            ((x.X + 1).testBit j == x.V.testBit j) &&
            ((x.X + 1).testBit (n + j) == x.V.testBit (n + j))) := by
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          exact ⟨⟨fun i hi => h i (by omega), (h j (by omega)).1⟩, (h j (by omega)).2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · exact h1 i h
          · exact ⟨h2, h3⟩
      simp only [colAct, wN, gN, mix_lo hj, mix_hi, ← (hb (n + j)).1, hall, ← add_assoc,
        (hb (n + j)).2, Bool.and_comm (x.X.testBit (n + j))]
  exact h1.trans h2

/-- The new limit `V + ⌊V / 2^n⌋ + 1`. -/
def nextV (n v : ℕ) : ℕ := v + v / 2 ^ n + 1

theorem go_upd (hn : 1 ≤ n) (x : AS) (hV : x.V < 4 ^ n) :
    Go n 2 (cf n (.swR .upd1 (true, false)) x)
      (cf n (.swR (.start true) (false, false)) { x with V := nextV n x.V }) := by
  have hb := fun j => add_bit x.V (x.V / 2 ^ n) 1 j le_rfl
  have hd : ∀ j, (x.V / 2 ^ n).testBit j = x.V.testBit (n + j) := fun j => by
    rw [Nat.testBit_div_two_pow, add_comm]
  have hz : ∀ j, (x.V / 2 ^ n).testBit (n + j) = false := fun j => by
    rw [hd]
    refine Nat.testBit_lt_two_pow (hV.trans_le ?_)
    rw [pow_two_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : Go n 1 (cf n (.swR .upd1 (true, false)) x)
      (cf n (.swR .upd2 (carry x.V (x.V / 2 ^ n) 1 n, false))
        { x with V := mixN n (nextV n x.V) x.V }) := by
    refine sweep' hn (fun j => (carry x.V (x.V / 2 ^ n) 1 j, false))
      (by simp [carry, Nat.mod_one]) rfl rfl
      (fun j hj => ?_) (fun j _ z _ => ⟨Iff.rfl, Iff.rfl⟩)
    simp only [colAct, wN, gN, mix_lo hj, mix_hi, nextV, (hb j).1, (hb j).2, hd]
  have h2 : Go n 1 (cf n (.swR .upd2 (carry x.V (x.V / 2 ^ n) 1 n, false))
        { x with V := mixN n (nextV n x.V) x.V })
      (cf n (.swR (.start true) (false, false)) { x with V := nextV n x.V }) := by
    refine sweep' hn (fun j => (carry x.V (x.V / 2 ^ n) 1 (n + j), false))
      (by simp) rfl rfl (fun j hj => ?_) (fun j _ z _ => ⟨Iff.rfl, Iff.rfl⟩)
    have e1 := (hb (n + j)).1
    have e2 := (hb (n + j)).2
    simp only [hz, Bool.xor_false, Bool.and_false, Bool.false_or] at e1 e2
    simp only [colAct, wN, gN, mix_lo hj, mix_hi, nextV, e1, ← add_assoc, e2,
      Bool.and_comm (x.V.testBit (n + j))]
  exact h1.trans h2

/-! ## Levels -/

/-- The state in which level `i` is the lowest level at work: the pebbles `A_j`, `j < i`, are at
`L`, the pebbles `B_j`, `j < i`, are in the window, and `A_i`, `B_i` are at `α`, `β`. -/
def S (pA pB : ℕ → Option ℤ) (V : ℕ) (i : ℕ) (z : ℤ) (L α β : Option ℤ) (X : ℕ) : AS :=
  ⟨z, fun j => if j < i then L else if j = i then α else pA j,
    fun j => if j < i then none else if j = i then β else pB j, X, V⟩

/-- The direction as a sign. -/
def sg (d : Bool) : ℤ := if d then 1 else -1

variable {pA pB : ℕ → Option ℤ} {V i X : ℕ} {z v u : ℤ} {α β : Option ℤ} {d : Bool}

theorem sh_f : (if d then z + 1 else z - 1) = z + sg d := by cases d <;> simp [sg]; ring
theorem sh_b : (if (!d) then z + 1 else z - 1) = z - sg d := by cases d <;> simp [sg]

theorem go_ret1 (hn : 1 ≤ n) (hi : i < n) (h : v ≠ z) :
    Go n 1 (cf n (.swR (.ret d) (false, false)) (S pA pB V i z (some z) (some v) none X))
      (cf n (shiftQ (!d) (.chkA d) (false, false)) (S pA pB V i z none (some v) (some z) X)) := by
  refine sweep' hn (fun j => (decide (i < j), false)) (by simp) (by simp [nxt, hi]) rfl
    (fun j hj => ?_) (fun j hj y hy => ?_)
  · rcases lt_trichotomy j i with h1 | rfl | h1
    · simp [colAct, gN, wN, S, swA, h1, show ¬ i < j by omega, show ¬ i < j + 1 by omega]
    · simp [colAct, gN, wN, S, swB, h]
    · simp [colAct, gN, wN, S, h1, show ¬ j < i by omega, show j ≠ i by omega,
        show i < j + 1 by omega]
  · have := hy.symm
    rcases lt_trichotomy j i with h1 | rfl | h1
    · simp_all [S]
    · simp_all [S]
    · simp [S, show ¬ j < i by omega, show j ≠ i by omega]

theorem go_ret2 (hn : 1 ≤ n) (hi : i < n) :
    Go n 1 (cf n (.swR (.ret d) (false, false)) (S pA pB V i z (some z) none (some v) X))
      (cf n (shiftQ d (.putA d) (false, false)) (S pA pB V i z none none (some v) X)) := by
  refine sweep' hn (fun j => (decide (i < j), decide (i < j))) (by simp) (by simp [nxt, hi]) rfl
    (fun j hj => ?_) (fun j hj y hy => ?_)
  · rcases lt_trichotomy j i with h1 | rfl | h1
    · simp [colAct, gN, wN, S, swA, h1, show ¬ i < j by omega, show ¬ i < j + 1 by omega]
    · simp [colAct, gN, wN, S]
    · simp [colAct, gN, wN, S, h1, show ¬ j < i by omega, show j ≠ i by omega,
        show i < j + 1 by omega]
  · have := hy.symm
    rcases lt_trichotomy j i with h1 | rfl | h1
    · simp_all [S]
    · simp_all [S]
    · simp [S, show ¬ j < i by omega, show j ≠ i by omega]

theorem go_retTop (hn : 1 ≤ n) :
    Go n 1 (cf n (.swR (.ret d) (false, false)) (S pA pB V n z (some z) α β X))
      (cf n (shiftQ (!d) (.chkO d) (false, false)) (S pA pB V n z none α β X)) := by
  refine sweep' hn (fun j => (false, false)) rfl rfl rfl
    (fun j hj => ?_) (fun j hj y hy => ?_)
  · simp [colAct, gN, wN, S, swA, hj]
  · have := hy.symm
    simp_all [S]

theorem go_start (hn : 1 ≤ n) (hi : i ≤ n) (h : i = n ∨ ¬ (α = none ∧ β = none)) :
    Go n 1 (cf n (.swR (.start d) (false, false)) (S pA pB V i z none α β X))
      (cf n (shiftQ d (.inc d) (true, false)) (S pA pB V i z (some z) α β 0)) := by
  refine sweep' hn (fun j => (decide (i < j), false)) (by simp) rfl rfl
    (fun j hj => ?_) (fun j hj y hy => ?_)
  · rcases lt_trichotomy j i with h1 | rfl | h1
    · simp [colAct, gN, wN, S, swA, h1, show ¬ i < j by omega, show ¬ i < j + 1 by omega]
    · have h' : ¬ (α = none ∧ β = none) := h.resolve_left (by omega)
      simp [colAct, gN, wN, S, h']
    · simp [colAct, gN, wN, S, h1, show ¬ j < i by omega, show j ≠ i by omega,
        show i < j + 1 by omega]
  · have := hy.symm
    rcases lt_trichotomy j i with h1 | rfl | h1
    · simp_all [S]
    · simp_all [S]
    · simp [S, show ¬ j < i by omega, show j ≠ i by omega]

theorem go_chkA_no (hn : 1 ≤ n) (hi : i < n) (h : v ≠ z) :
    Go n 1 (cf n (.swR (.chkA d) (false, false)) (S pA pB V i z none (some v) β X))
      (cf n (shiftQ (!d) (.chkA d) (false, false)) (S pA pB V i z none (some v) β X)) := by
  refine sweep' hn (fun j => (decide (i < j), false)) (by simp) (by simp [nxt]) rfl
    (fun j hj => ?_) (fun j hj y hy => ⟨Iff.rfl, Iff.rfl⟩)
  rcases lt_trichotomy j i with h1 | rfl | h1
  · simp [colAct, gN, wN, S, h1, show ¬ i < j by omega, show ¬ i < j + 1 by omega]
  · simp [colAct, gN, wN, S, h]
  · simp [colAct, gN, wN, S, h1, show ¬ j < i by omega, show j ≠ i by omega,
      show i < j + 1 by omega]

theorem go_chkA_yes (hn : 1 ≤ n) (hi : i < n) :
    Go n 1 (cf n (.swR (.chkA d) (false, false)) (S pA pB V i z none (some z) β X))
      (cf n (.swR (.start d) (false, false)) (S pA pB V i z none none β X)) := by
  refine sweep' hn (fun j => (decide (i < j), decide (i < j))) (by simp) (by simp [nxt, hi]) rfl
    (fun j hj => ?_) (fun j hj y hy => ?_)
  · rcases lt_trichotomy j i with h1 | rfl | h1
    · simp [colAct, gN, wN, S, h1, show ¬ i < j by omega, show ¬ i < j + 1 by omega]
    · simp [colAct, gN, wN, S, swA]
    · simp [colAct, gN, wN, S, h1, show ¬ j < i by omega, show j ≠ i by omega,
        show i < j + 1 by omega]
  · have := hy.symm
    rcases lt_trichotomy j i with h1 | rfl | h1
    · simp_all [S]
    · simp_all [S]
    · simp [S, show ¬ j < i by omega, show j ≠ i by omega]

theorem go_putA (hn : 1 ≤ n) (hi : i < n) :
    Go n 1 (cf n (.swR (.putA d) (false, false)) (S pA pB V i z none none (some v) X))
      (cf n (shiftQ (!d) (.chkB d) (false, false)) (S pA pB V i z none (some z) (some v) X)) := by
  refine sweep' hn (fun j => (decide (i < j), false)) (by simp) (by simp [nxt]) rfl
    (fun j hj => ?_) (fun j hj y hy => ?_)
  · rcases lt_trichotomy j i with h1 | rfl | h1
    · simp [colAct, gN, wN, S, h1, show ¬ i < j by omega, show ¬ i < j + 1 by omega]
    · simp [colAct, gN, wN, S, swA]
    · simp [colAct, gN, wN, S, h1, show ¬ j < i by omega, show j ≠ i by omega,
        show i < j + 1 by omega]
  · have := hy.symm
    rcases lt_trichotomy j i with h1 | rfl | h1
    · simp_all [S]
    · simp_all [S]
    · simp [S, show ¬ j < i by omega, show j ≠ i by omega]

theorem go_chkB_no (hn : 1 ≤ n) (hi : i < n) (h : v ≠ z) :
    Go n 1 (cf n (.swR (.chkB d) (false, false)) (S pA pB V i z none (some u) (some v) X))
      (cf n (shiftQ (!d) (.chkB d) (false, false)) (S pA pB V i z none (some u) (some v) X)) := by
  refine sweep' hn (fun j => (decide (i < j), false)) (by simp) (by simp [nxt]) rfl
    (fun j hj => ?_) (fun j hj y hy => ⟨Iff.rfl, Iff.rfl⟩)
  rcases lt_trichotomy j i with h1 | rfl | h1
  · simp [colAct, gN, wN, S, h1, show ¬ i < j by omega, show ¬ i < j + 1 by omega]
  · simp [colAct, gN, wN, S, h]
  · simp [colAct, gN, wN, S, h1, show ¬ j < i by omega, show j ≠ i by omega,
      show i < j + 1 by omega]

theorem go_chkB_yes (hn : 1 ≤ n) (hi : i < n) :
    Go n 1 (cf n (.swR (.chkB d) (false, false)) (S pA pB V i z none (some u) (some z) X))
      (cf n (.swR (.start d) (false, false)) (S pA pB V i z none (some u) none X)) := by
  refine sweep' hn (fun j => (decide (i < j), decide (i < j))) (by simp) (by simp [nxt, hi]) rfl
    (fun j hj => ?_) (fun j hj y hy => ?_)
  · rcases lt_trichotomy j i with h1 | rfl | h1
    · simp [colAct, gN, wN, S, h1, show ¬ i < j by omega, show ¬ i < j + 1 by omega]
    · simp [colAct, gN, wN, S, swB]
    · simp [colAct, gN, wN, S, h1, show ¬ j < i by omega, show j ≠ i by omega,
        show i < j + 1 by omega]
  · have := hy.symm
    rcases lt_trichotomy j i with h1 | rfl | h1
    · simp_all [S]
    · simp_all [S]
    · simp [S, show ¬ j < i by omega, show j ≠ i by omega]

theorem go_chkO_no (hn : 1 ≤ n) (x : AS) (h : x.z ≠ 0) :
    Go n 1 (cf n (.swR (.chkO d) (false, false)) x)
      (cf n (shiftQ (!d) (.chkO d) (false, false)) x) := by
  refine sweep' hn (fun j => (false, false)) rfl rfl rfl
    (fun j hj => ?_) (fun j hj y hy => ⟨Iff.rfl, Iff.rfl⟩)
  simp [colAct, gN, h]

theorem go_chkO_yes (hn : 1 ≤ n) (x : AS) (h : x.z = 0) :
    Go n 1 (cf n (.swR (.chkO d) (false, false)) x)
      (cf n (if d then .swR (.start false) (false, false) else .swR .upd1 (true, false)) x) := by
  refine sweep' hn (fun j => (false, decide (0 < j))) (by simp)
    (by simp [nxt, show 0 < n by omega]) rfl
    (fun j hj => ?_) (fun j hj y hy => ⟨Iff.rfl, Iff.rfl⟩)
  simp [colAct, gN, h]

theorem shift_f (hn : 1 ≤ n) (m : Op) (s : Bit2) (L : Option ℤ) :
    Go n 1 (cf n (shiftQ d m s) (S pA pB V i z L α β X))
      (cf n (.swR m s) (S pA pB V i (z + sg d) L α β X)) := by
  have := go_shift hn d m s (S pA pB V i z L α β X)
  simp only [S, sh_f] at this ⊢
  exact this

theorem shift_b (hn : 1 ≤ n) (m : Op) (s : Bit2) (L : Option ℤ) :
    Go n 1 (cf n (shiftQ (!d) m s) (S pA pB V i z L α β X))
      (cf n (.swR m s) (S pA pB V i (z - sg d) L α β X)) := by
  have := go_shift hn (!d) m s (S pA pB V i z L α β X)
  simp only [S, sh_b] at this ⊢
  exact this

theorem sg_ne (d : Bool) (m : ℕ) (hm : m ≠ 0) : sg d * m ≠ 0 := by
  cases d <;> simp [sg, hm]

theorem srchA (hn : 1 ≤ n) (hi : i < n) (m : ℕ) : ∀ z, z = v + sg d * (m + 1 : ℕ) →
    Go n (2 * (m + 1)) (cf n (shiftQ (!d) (.chkA d) (false, false)) (S pA pB V i z none (some v) β X))
      (cf n (.swR (.start d) (false, false)) (S pA pB V i v none none β X)) := by
  induction m with
  | zero =>
    intro z hz
    have h1 := shift_b (pA := pA) (pB := pB) (V := V) (i := i) (z := z) (α := some v) (β := β)
      (X := X) (d := d) hn (.chkA d) (false, false) none
    rw [show z - sg d = v by rw [hz]; push_cast; ring] at h1
    exact h1.trans (go_chkA_yes hn hi)
  | succ m ih =>
    intro z hz
    have h1 := shift_b (pA := pA) (pB := pB) (V := V) (i := i) (z := z) (α := some v) (β := β)
      (X := X) (d := d) hn (.chkA d) (false, false) none
    have e : z - sg d = v + sg d * (m + 1 : ℕ) := by rw [hz]; push_cast; ring
    have hne : v ≠ z - sg d := by
      have := sg_ne d (m + 1) (by omega)
      rw [e]; intro h; exact this (by linarith)
    exact ((h1.trans (go_chkA_no hn hi hne)).trans (ih _ e)).mono (by omega)

theorem srchB (hn : 1 ≤ n) (hi : i < n) (m : ℕ) : ∀ z, z = v + sg d * (m + 1 : ℕ) →
    Go n (2 * (m + 1))
      (cf n (shiftQ (!d) (.chkB d) (false, false)) (S pA pB V i z none (some u) (some v) X))
      (cf n (.swR (.start d) (false, false)) (S pA pB V i v none (some u) none X)) := by
  induction m with
  | zero =>
    intro z hz
    have h1 := shift_b (pA := pA) (pB := pB) (V := V) (i := i) (z := z) (α := some u)
      (β := some v) (X := X) (d := d) hn (.chkB d) (false, false) none
    rw [show z - sg d = v by rw [hz]; push_cast; ring] at h1
    exact h1.trans (go_chkB_yes hn hi)
  | succ m ih =>
    intro z hz
    have h1 := shift_b (pA := pA) (pB := pB) (V := V) (i := i) (z := z) (α := some u)
      (β := some v) (X := X) (d := d) hn (.chkB d) (false, false) none
    have e : z - sg d = v + sg d * (m + 1 : ℕ) := by rw [hz]; push_cast; ring
    have hne : v ≠ z - sg d := by
      have := sg_ne d (m + 1) (by omega)
      rw [e]; intro h; exact this (by linarith)
    exact ((h1.trans (go_chkB_no hn hi hne)).trans (ih _ e)).mono (by omega)

theorem home (hn : 1 ≤ n) (m : ℕ) : ∀ z, z = sg d * (m + 1 : ℕ) →
    Go n (2 * (m + 1)) (cf n (shiftQ (!d) (.chkO d) (false, false)) (S pA pB V i z none α β X))
      (cf n (if d then .swR (.start false) (false, false) else .swR .upd1 (true, false))
        (S pA pB V i 0 none α β X)) := by
  induction m with
  | zero =>
    intro z hz
    have h1 := shift_b (pA := pA) (pB := pB) (V := V) (i := i) (z := z) (α := α) (β := β)
      (X := X) (d := d) hn (.chkO d) (false, false) none
    rw [show z - sg d = 0 by rw [hz]; push_cast; ring] at h1
    exact h1.trans (go_chkO_yes hn _ rfl)
  | succ m ih =>
    intro z hz
    have h1 := shift_b (pA := pA) (pB := pB) (V := V) (i := i) (z := z) (α := α) (β := β)
      (X := X) (d := d) hn (.chkO d) (false, false) none
    have e : z - sg d = sg d * (m + 1 : ℕ) := by rw [hz]; push_cast; ring
    have hne : z - sg d ≠ 0 := by rw [e]; exact sg_ne d (m + 1) (by omega)
    exact ((h1.trans (go_chkO_no hn _ hne)).trans (ih _ e)).mono (by omega)

/-- The length of a run of level `i` with limit `v`: `N₀ = v`, `Nᵢ₊₁ = Nᵢ (Nᵢ + 1)`. -/
def NN (v : ℕ) : ℕ → ℕ
  | 0 => v
  | i + 1 => NN v i * (NN v i + 1)

/-- The number of operations of a run of level `i`. -/
def CC (v : ℕ) : ℕ → ℕ
  | 0 => 3 * v
  | i + 1 => NN v i * (2 * CC v i + 2 * NN v i + 8) + CC v i

theorem base (hn : 1 ≤ n) (hV : V < 4 ^ n) (L : Option ℤ) (r : ℕ) : ∀ (z : ℤ) (X : ℕ),
    X + (r + 1) = V →
    Go n (3 * (r + 1)) (cf n (shiftQ d (.inc d) (true, false)) (S pA pB V i z L α β X))
      (cf n (.swR (.ret d) (false, false)) (S pA pB V i (z + sg d * (r + 1 : ℕ)) L α β V)) := by
  induction r with
  | zero =>
    intro z X hX
    have h1 := shift_f (pA := pA) (pB := pB) (V := V) (i := i) (z := z) (α := α) (β := β)
      (X := X) (d := d) hn (.inc d) (true, false) L
    have h2 := go_inc hn d (S pA pB V i (z + sg d) L α β X) (show X + 1 < 4 ^ n by omega) hV
    have h3 : (S pA pB V i (z + sg d) L α β X).X + 1 = (S pA pB V i (z + sg d) L α β X).V := hX
    rw [ite_eq_left h3] at h2
    have h4 := h1.trans h2
    have e : z + sg d * (0 + 1 : ℕ) = z + sg d := by push_cast; ring
    rw [e]
    have e2 : ({ S pA pB V i (z + sg d) L α β X with
        X := (S pA pB V i (z + sg d) L α β X).X + 1 } : AS) = S pA pB V i (z + sg d) L α β V := by
      rw [h3]; rfl
    rw [e2] at h4
    exact h4
  | succ r ih =>
    intro z X hX
    have h1 := shift_f (pA := pA) (pB := pB) (V := V) (i := i) (z := z) (α := α) (β := β)
      (X := X) (d := d) hn (.inc d) (true, false) L
    have h2 := go_inc hn d (S pA pB V i (z + sg d) L α β X) (show X + 1 < 4 ^ n by omega) hV
    have h3 : ¬ (S pA pB V i (z + sg d) L α β X).X + 1 = (S pA pB V i (z + sg d) L α β X).V := by
      show ¬ X + 1 = V
      omega
    rw [ite_eq_right h3] at h2
    have h4 := (h1.trans h2).trans (ih (z + sg d) (X + 1) (by omega))
    have e : z + sg d * (r + 1 + 1 : ℕ) = z + sg d + sg d * (r + 1 : ℕ) := by push_cast; ring
    rw [e]
    exact h4.mono (by omega)

theorem S_succ (L : Option ℤ) :
    S pA pB V (i + 1) z L α β X = S (fun j => if j = i + 1 then α else pA j)
      (fun j => if j = i + 1 then β else pB j) V i z L L none X := by
  unfold S
  congr 1 <;> funext j <;> rcases lt_trichotomy j i with h | rfl | h
  · simp [h, show j < i + 1 by omega]
  · simp
  · simp [show ¬ j < i by omega, show j ≠ i by omega, show ¬ j < i + 1 by omega]
  · simp [h, show j < i + 1 by omega]
  · simp
  · simp [show ¬ j < i by omega, show j ≠ i by omega, show ¬ j < i + 1 by omega]

/-- **A run of level `i`** moves the window by `Nᵢ` blocks. -/
theorem level (hn : 1 ≤ n) (hV : V < 4 ^ n) (hV0 : 0 < V) (i : ℕ) : i ≤ n →
    ∀ (pA pB : ℕ → Option ℤ) (z : ℤ) (α β : Option ℤ),
    Go n (CC V i) (cf n (shiftQ d (.inc d) (true, false)) (S pA pB V i z (some z) α β 0))
      (cf n (.swR (.ret d) (false, false))
        (S pA pB V i (z + sg d * (NN V i : ℕ)) (some (z + sg d * (NN V i : ℕ))) α β V)) := by
  induction i with
  | zero =>
    intro _ pA pB z α β
    have h := base (pA := pA) (pB := pB) (i := 0) (α := α) (β := β) (d := d) hn hV (some z)
      (V - 1) z 0 (by omega)
    rw [show V - 1 + 1 = V by omega] at h
    have e : S pA pB V 0 (z + sg d * (V : ℕ)) (some z) α β V =
        S pA pB V 0 (z + sg d * (V : ℕ)) (some (z + sg d * (V : ℕ))) α β V := by
      unfold S; simp
    rw [e] at h
    exact h
  | succ i ih =>
    intro hi pA' pB' z α' β'
    have ih := ih (by omega)
    have hin : i < n := by omega
    set s := NN V i with hs
    rw [S_succ, S_succ]
    generalize (fun j => if j = i + 1 then α' else pA' j) = pA
    generalize (fun j => if j = i + 1 then β' else pB' j) = pB
    have loop : ∀ (r a : ℕ) (b : ℤ), a + r = s →
        Go n (r * (2 * CC V i + 2 * s + 8) + CC V i)
          (cf n (shiftQ d (.inc d) (true, false))
            (S pA pB V i b (some b) (some (b + sg d * (a : ℕ))) none 0))
          (cf n (.swR (.ret d) (false, false)) (S pA pB V i (b + sg d * ((s * (r + 1) : ℕ)))
            (some (b + sg d * ((s * (r + 1) : ℕ)))) (some (b + sg d * ((s * (r + 1) : ℕ)))) none V)) := by
      intro r
      induction r with
      | zero =>
        intro a b ha
        have h := ih pA pB b (some (b + sg d * (a : ℕ))) none
        have : a = s := by omega
        subst this
        simpa using h
      | succ r ihr =>
        intro a b ha
        have h1 := ih pA pB b (some (b + sg d * (a : ℕ))) none
        have hne : b + sg d * (a : ℕ) ≠ b + sg d * (s : ℕ) := by
          cases d <;> simp [sg] <;> omega
        have h2 := go_ret1 (pA := pA) (pB := pB) (V := V) (X := V) (d := d) hn hin hne
        have h3 := srchA (pA := pA) (pB := pB) (V := V) (X := V) (d := d)
          (v := b + sg d * (a : ℕ)) (β := some (b + sg d * (s : ℕ))) hn hin r
          (b + sg d * (s : ℕ)) (by rw [← ha]; push_cast; ring)
        have h4 := go_start (pA := pA) (pB := pB) (V := V) (X := V) (d := d)
          (z := b + sg d * (a : ℕ)) (α := none) (β := some (b + sg d * (s : ℕ))) hn hin.le
          (.inr (by simp))
        have h5 := ih pA pB (b + sg d * (a : ℕ)) none (some (b + sg d * (s : ℕ)))
        have h6 := go_ret2 (pA := pA) (pB := pB) (V := V) (X := V) (d := d)
          (z := b + sg d * (a : ℕ) + sg d * (s : ℕ)) (v := b + sg d * (s : ℕ)) hn hin
        have h7 := shift_f (pA := pA) (pB := pB) (V := V) (i := i)
          (z := b + sg d * (a : ℕ) + sg d * (s : ℕ)) (α := none) (β := some (b + sg d * (s : ℕ)))
          (X := V) (d := d) hn (.putA d) (false, false) none
        have h8 := go_putA (pA := pA) (pB := pB) (V := V) (X := V) (d := d)
          (z := b + sg d * (a : ℕ) + sg d * (s : ℕ) + sg d) (v := b + sg d * (s : ℕ)) hn hin
        have h9 := srchB (pA := pA) (pB := pB) (V := V) (X := V) (d := d)
          (v := b + sg d * (s : ℕ)) (u := b + sg d * (a : ℕ) + sg d * (s : ℕ) + sg d) hn hin a
          (b + sg d * (a : ℕ) + sg d * (s : ℕ) + sg d) (by push_cast; ring)
        have h10 := go_start (pA := pA) (pB := pB) (V := V) (X := V) (d := d)
          (z := b + sg d * (s : ℕ)) (α := some (b + sg d * (a : ℕ) + sg d * (s : ℕ) + sg d))
          (β := none) hn hin.le (.inr (by simp))
        have h11 := ihr (a + 1) (b + sg d * (s : ℕ)) (by omega)
        rw [show b + sg d * (s : ℕ) + sg d * ((a + 1 : ℕ) : ℤ) =
          b + sg d * (a : ℕ) + sg d * (s : ℕ) + sg d by push_cast; ring,
          show b + sg d * (s : ℕ) + sg d * ((s * (r + 1) : ℕ) : ℤ) =
          b + sg d * ((s * (r + 1 + 1) : ℕ) : ℤ) by push_cast; ring] at h11
        refine ((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans
          h8).trans h9).trans h10).trans h11).mono ?_
        have : (r + 1) * (2 * CC V i + 2 * s + 8) =
          r * (2 * CC V i + 2 * s + 8) + (2 * CC V i + 2 * s + 8) := by ring
        rw [this]; omega
    have h := loop s 0 z (by omega)
    simp only [Nat.cast_zero, mul_zero, add_zero] at h
    exact h

/-- The state at the origin between two runs. -/
def Ori (V X : ℕ) : AS := ⟨0, fun _ => none, fun _ => none, X, V⟩

theorem S_ori : S (fun _ => none) (fun _ => none) V n 0 none none none X = Ori V X := by
  unfold S Ori; simp

theorem NN_pos {v : ℕ} (hv : 0 < v) (i : ℕ) : 0 < NN v i := by
  induction i with
  | zero => exact hv
  | succ i ih => exact Nat.mul_pos ih (Nat.succ_pos _)

/-- From the origin to the far end in the direction `d`. -/
theorem out (hn : 1 ≤ n) (hV : V < 4 ^ n) (hV0 : 0 < V) (X : ℕ) :
    ∃ x : AS, x.z = sg d * (NN V n : ℕ) ∧
      Go n (1 + CC V n) (cf n (.swR (.start d) (false, false)) (Ori V X))
        (cf n (.swR (.ret d) (false, false)) x) ∧
      Go n (1 + 2 * NN V n) (cf n (.swR (.ret d) (false, false)) x)
        (cf n (if d then .swR (.start false) (false, false) else .swR .upd1 (true, false))
          (Ori V V)) := by
  have hN := NN_pos hV0 n
  have h1 := go_start (pA := fun _ => none) (pB := fun _ => none) (V := V) (X := X) (d := d)
    (z := 0) (α := none) (β := none) hn le_rfl (.inl rfl)
  have h2 := level (d := d) hn hV hV0 n le_rfl (fun _ => none) (fun _ => none) 0 none none
  simp only [zero_add] at h2
  have h3 := go_retTop (pA := fun _ => none) (pB := fun _ => none) (V := V) (X := V) (d := d)
    (z := sg d * (NN V n : ℕ)) (α := none) (β := none) hn
  have h4 := home (pA := fun _ => none) (pB := fun _ => none) (V := V) (X := V) (d := d) (i := n)
    (α := none) (β := none) hn (NN V n - 1) (sg d * (NN V n : ℕ))
    (by rw [show NN V n - 1 + 1 = NN V n by omega])
  rw [show NN V n - 1 + 1 = NN V n by omega, S_ori] at h4
  rw [S_ori] at h1
  exact ⟨_, rfl, h1.trans h2, h3.trans h4⟩

/-- The operations of one round. -/
def RR (n v : ℕ) : ℕ := 2 * (CC v n + 2 * NN v n + 2) + 2

/-- **A round** visits both far ends and returns to the origin with the next limit. -/
theorem round (hn : 1 ≤ n) (hV : V < 4 ^ n) (hV0 : 0 < V) (X : ℕ) :
    (∃ (q : Q) (x : AS), x.z = ((NN V n : ℕ) : ℤ) ∧
      Go n (RR n V) (cf n (.swR (.start true) (false, false)) (Ori V X)) (cf n q x)) ∧
    (∃ (q : Q) (x : AS), x.z = -((NN V n : ℕ) : ℤ) ∧
      Go n (RR n V) (cf n (.swR (.start true) (false, false)) (Ori V X)) (cf n q x)) ∧
    Go n (RR n V) (cf n (.swR (.start true) (false, false)) (Ori V X))
      (cf n (.swR (.start true) (false, false)) (Ori (nextV n V) V)) := by
  obtain ⟨x, hx, h1, h2⟩ := out (d := true) hn hV hV0 X
  obtain ⟨y, hy, h3, h4⟩ := out (d := false) hn hV hV0 V
  have h5 := go_upd hn (Ori V V) hV
  simp only [sg, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul] at hx hy h2 h4
  refine ⟨⟨_, x, hx, h1.mono ?_⟩, ⟨_, y, hy, ((h1.trans h2).trans h3).mono ?_⟩,
    ((((h1.trans h2).trans h3).trans h4).trans h5).mono ?_⟩ <;> unfold RR <;> omega

end Algo

namespace Algo

/-! ## The cost -/

theorem CC_le {v : ℕ} (hv : 0 < v) (i : ℕ) : CC v i + 10 * NN v i ≤ 13 * 2 ^ i * NN v i := by
  induction i with
  | zero => simp only [CC, NN]; omega
  | succ i ih =>
    have hN := NN_pos hv i
    simp only [CC, NN, pow_succ]
    generalize NN v i = s at *
    generalize CC v i = C at *
    generalize hK : 13 * 2 ^ i * s = K at *
    have e : 13 * (2 ^ i * 2) * (s * (s + 1)) = 2 * (s + 1) * K := by rw [← hK]; ring
    rw [e]
    have h := Nat.mul_le_mul_left (2 * s + 1) ih
    nlinarith

theorem RR_le {n v : ℕ} (hv : 0 < v) : RR n v ≤ 26 * 2 ^ n * NN v n := by
  have h1 := CC_le hv n
  have h2 := NN_pos hv n
  have e : 26 * 2 ^ n * NN v n = 2 * (13 * 2 ^ n * NN v n) := by ring
  rw [e]; unfold RR; omega

theorem NN_mono {v v' : ℕ} (h : v ≤ v') (i : ℕ) : NN v i ≤ NN v' i := by
  induction i with
  | zero => exact h
  | succ i ih => exact Nat.mul_le_mul ih (Nat.succ_le_succ ih)

theorem NN_shift (v i : ℕ) : NN v (i + 1) = NN (v * (v + 1)) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [NN, ih]; rfl

theorem NN_ge (v i : ℕ) : v ^ 2 ^ i ≤ NN v i := by
  induction i with
  | zero => simp [NN]
  | succ i ih =>
    calc v ^ 2 ^ (i + 1) = v ^ 2 ^ i * v ^ 2 ^ i := by rw [← pow_add]; congr 1; ring
      _ ≤ NN v i * (NN v i + 1) := Nat.mul_le_mul ih (ih.trans (Nat.le_succ _))

theorem NN_growth {v : ℕ} (hv : 0 < v) (δ i : ℕ) :
    2 ^ i * δ * (NN v i + 1) + 2 * v * NN v i ≤ 2 * v * NN (v + δ) i := by
  induction i with
  | zero => simp only [NN]; nlinarith
  | succ i ih =>
    have hN := NN_pos hv i
    obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le (NN_mono (Nat.le_add_right v δ) i)
    simp only [NN, pow_succ]
    rw [hE] at ih ⊢
    generalize NN v i = N at *
    have h1 : 2 ^ i * δ * (N + 1) ≤ 2 * v * E := by nlinarith
    have h2 := Nat.mul_le_mul_right (2 * N + 1) h1
    have h3 : 2 ^ i * δ * N * 1 ≤ 2 ^ i * δ * N * N := Nat.mul_le_mul_left _ hN
    have h4 : 2 ^ i * δ ≤ 2 ^ i * δ * N := Nat.le_mul_of_pos_right _ hN
    nlinarith [Nat.zero_le (2 * v * E * E)]

theorem NN_step {n v : ℕ} (hv : 0 < v) : 3 * NN v n ≤ 2 * NN (nextV n v) n := by
  have h := NN_growth hv (v / 2 ^ n + 1) n
  have h1 : v ≤ 2 ^ n * (v / 2 ^ n + 1) := (Nat.lt_mul_div_succ v (Nat.two_pow_pos n)).le
  have h2 := Nat.mul_le_mul_right (NN v n + 1) h1
  have e : nextV n v = v + (v / 2 ^ n + 1) := rfl
  rw [e]
  have h3 : v * (3 * NN v n) ≤ v * (2 * NN (v + (v / 2 ^ n + 1)) n) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h3 hv

theorem NN_ratio {v v' : ℕ} (h : v ≤ v') (i : ℕ) :
    NN v' i * v ^ 2 ^ i ≤ v' ^ 2 ^ i * NN v i := by
  induction i with
  | zero => simp only [NN, pow_zero, pow_one]; exact le_rfl
  | succ i ih =>
    have e : ∀ w : ℕ, w ^ 2 ^ (i + 1) = w ^ 2 ^ i * w ^ 2 ^ i := by
      intro w; rw [← pow_add]; congr 1; ring
    have hp : v ^ 2 ^ i ≤ v' ^ 2 ^ i := Nat.pow_le_pow_left h _
    rw [e, e]
    simp only [NN]
    generalize NN v' i = N' at *
    generalize NN v i = N at *
    generalize v ^ 2 ^ i = P at *
    generalize v' ^ 2 ^ i = P' at *
    have h1 : (N' + 1) * P ≤ P' * (N + 1) := by nlinarith
    calc N' * (N' + 1) * (P * P) = (N' * P) * ((N' + 1) * P) := by ring
      _ ≤ (P' * N) * (P' * (N + 1)) := Nat.mul_le_mul ih h1
      _ = _ := by ring

theorem exp_bound {m : ℕ} (hm : 0 < m) : (m + 5) ^ m ≤ 243 * m ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((m : ℝ) + 5) ^ m ≤ 243 * (m : ℝ) ^ m := by
    have a : (m : ℝ) + 5 = m * (5 / m + 1) := by field_simp; ring
    have b : (5 / (m : ℝ) + 1) ^ m ≤ 243 := by
      calc (5 / (m : ℝ) + 1) ^ m ≤ (Real.exp (5 / m)) ^ m :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
        _ = Real.exp 1 ^ 5 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; field_simp; norm_num
        _ ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le
            (Real.exp_one_lt_d9.le.trans (by norm_num)) _
        _ = 243 := by norm_num
    rw [a, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  exact_mod_cast h1

theorem NN_next {n v : ℕ} (hv : 0 < v) (h : 2 ^ n ≤ 4 * v) :
    NN (nextV n v) n ≤ 243 * NN v n := by
  have hm := Nat.two_pow_pos n
  have h1 := NN_ratio (show v ≤ nextV n v from (Nat.le_add_right _ _).trans (Nat.le_succ _)) n
  have h2 : nextV n v * 2 ^ n ≤ v * (2 ^ n + 5) := by
    have := Nat.div_mul_le_self v (2 ^ n)
    unfold nextV; nlinarith
  have h3 := Nat.pow_le_pow_left h2 (2 ^ n)
  rw [mul_pow, mul_pow] at h3
  have h4 := exp_bound hm
  generalize 2 ^ n = m at *
  have hp : 0 < v ^ m * m ^ m := Nat.mul_pos (Nat.pow_pos hv) (Nat.pow_pos hm)
  refine Nat.le_of_mul_le_mul_left ?_ hp
  calc v ^ m * m ^ m * NN (nextV n v) n = (NN (nextV n v) n * v ^ m) * m ^ m := by ring
    _ ≤ (nextV n v ^ m * NN v n) * m ^ m := Nat.mul_le_mul_right _ h1
    _ = (nextV n v ^ m * m ^ m) * NN v n := by ring
    _ ≤ (v ^ m * (m + 5) ^ m) * NN v n := Nat.mul_le_mul_right _ h3
    _ ≤ (v ^ m * (243 * m ^ m)) * NN v n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
    _ = _ := by ring

/-- The limits of the rounds. -/
def Vs (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => nextV n (Vs n r)

theorem Vs_ge (n r : ℕ) : r + 1 ≤ Vs n r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => rw [Vs, nextV]; generalize Vs n r / 2 ^ n = q; omega

theorem Vs_pos (n r : ℕ) : 0 < Vs n r := (Nat.succ_pos r).trans_le (Vs_ge n r)

theorem sum_RR (n r : ℕ) : ∑ j ∈ Finset.range (r + 1), RR n (Vs n j) ≤
    26 * 2 ^ n * (3 * NN (Vs n r) n) := by
  have h : ∀ r, ∑ j ∈ Finset.range (r + 1), NN (Vs n j) n ≤ 3 * NN (Vs n r) n := by
    intro r
    induction r with
    | zero => simp; omega
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have : 3 * NN (Vs n r) n ≤ 2 * NN (Vs n (r + 1)) n := NN_step (Vs_pos n r)
      omega
  calc _ ≤ ∑ j ∈ Finset.range (r + 1), 26 * 2 ^ n * NN (Vs n j) n :=
        Finset.sum_le_sum fun j _ => RR_le (Vs_pos n j)
    _ = 26 * 2 ^ n * ∑ j ∈ Finset.range (r + 1), NN (Vs n j) n := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (h r)

/-- **The choice of the window and of the last round** for the distance `d`: `n` columns with
`n 2ⁿ ≤ 8 log d`, and a round `r` whose run covers `d` without a large overshoot. -/
theorem choice {d : ℕ} (hd : 2 ≤ d) : ∃ n r : ℕ, 2 ≤ n ∧ n * 2 ^ n ≤ 8 * Nat.log 2 d ∧
    (∀ j ≤ r, Vs n j < 4 ^ n) ∧ d ≤ 18 * n * NN (Vs n r) n ∧ 18 * n * NN (Vs n r) n ≤ 243 * d := by
  classical
  have hex : ∃ n, 2 ≤ n ∧ d ≤ 18 * n * NN (2 ^ (2 * n - 1)) n := by
    refine ⟨d, hd, ?_⟩
    have := NN_pos (Nat.two_pow_pos (2 * d - 1)) d
    calc d ≤ 18 * d * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ this
  obtain ⟨hn2, hnd⟩ := Nat.find_spec hex
  have hmin := fun m => Nat.find_min hex (m := m)
  set n := Nat.find hex with hn
  have hL : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) (by simpa using hd)
  have hprev : 3 ≤ n → 18 * (n - 1) * NN (2 ^ (2 * n - 3)) (n - 1) < d := by
    intro h3
    have := hmin (n - 1) (by omega)
    push Not at this
    have := this (by omega)
    rwa [show 2 * (n - 1) - 1 = 2 * n - 3 by omega] at this
  have hP : (4 : ℕ) ^ n = 2 * 2 ^ (2 * n - 1) := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega, pow_mul]; norm_num
  have hfound : ∀ r, 2 ^ (2 * n - 1) ≤ Vs n r → d ≤ 18 * n * NN (Vs n r) n := fun r hr =>
    hnd.trans (Nat.mul_le_mul_left _ (NN_mono hr n))
  have hexr : ∃ r, d ≤ 18 * n * NN (Vs n r) n :=
    ⟨2 ^ (2 * n - 1), hfound _ ((Nat.le_succ _).trans (Vs_ge n _))⟩
  have hr := Nat.find_spec hexr
  have hrmin := fun m => Nat.find_min hexr (m := m)
  set r := Nat.find hexr with hrdef
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hn2
  have hP2 : 2 ≤ 2 ^ (2 * n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨n, r, hn2, ?_, ?_, hr, ?_⟩
  · rcases hn2.eq_or_lt with h | h
    · rw [← h]; omega
    · have h1 := hprev h
      have h2 := NN_ge (2 ^ (2 * n - 3)) (n - 1)
      rw [← pow_mul] at h2
      have h3 : 2 ^ ((2 * n - 3) * 2 ^ (n - 1)) ≤ d := by
        refine h2.trans (le_trans ?_ h1.le)
        exact Nat.le_mul_of_pos_left _ (by omega)
      have h5 := Nat.le_log_of_pow_le (by norm_num) h3
      have e : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
      rw [e]
      have h6 : n * (2 * 2 ^ (n - 1)) ≤ 8 * ((2 * n - 3) * 2 ^ (n - 1)) := by
        have : 2 * n ≤ 8 * (2 * n - 3) := by omega
        calc n * (2 * 2 ^ (n - 1)) = 2 * n * 2 ^ (n - 1) := by ring
          _ ≤ 8 * (2 * n - 3) * 2 ^ (n - 1) := Nat.mul_le_mul_right _ this
          _ = _ := by ring
      omega
  · intro j hj
    cases j with
    | zero => rw [Vs, hP]; omega
    | succ j =>
      have h1 := hrmin j (by omega)
      have h2 : Vs n j < 2 ^ (2 * n - 1) := by
        by_contra h; exact h1 (hfound j (by omega))
      have h3 : Vs n j / 2 ^ n ≤ Vs n j / 4 := Nat.div_le_div_left h4 (by norm_num)
      rw [Vs, nextV, hP]; omega
  · by_cases hs : Vs n r ≤ 2 ^ (n - 2)
    · rcases hn2.eq_or_lt with h | h
      · have h1 : Vs n r ≤ 1 := by rw [← h] at hs ⊢; simpa using hs
        have h2 := NN_mono h1 n
        have h3 : NN 1 n = 6 := by rw [← h]; rfl
        rw [h3] at h2
        have : 18 * n * NN (Vs n r) n ≤ 18 * n * 6 := Nat.mul_le_mul_left _ h2
        rw [← h] at this ⊢; omega
      · have h1 := hprev h
        have h2 : NN (Vs n r) n ≤ NN (2 ^ (2 * n - 3)) (n - 1) := by
          have e := NN_shift (Vs n r) (n - 1)
          rw [show n - 1 + 1 = n by omega] at e
          rw [e]
          refine NN_mono ?_ _
          have a : Vs n r + 1 ≤ 2 ^ (n - 1) := by
            have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
              rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
            have := Nat.two_pow_pos (n - 2)
            omega
          calc Vs n r * (Vs n r + 1) ≤ 2 ^ (n - 2) * 2 ^ (n - 1) := Nat.mul_le_mul hs a
            _ = _ := by rw [← pow_add]; congr 1; omega
        have h3 : n * NN (Vs n r) n ≤ 2 * (n - 1) * NN (2 ^ (2 * n - 3)) (n - 1) :=
          Nat.mul_le_mul (by omega) h2
        have h5 : 18 * n * NN (Vs n r) n = 18 * (n * NN (Vs n r) n) := by ring
        have h6 : 18 * (2 * (n - 1) * NN (2 ^ (2 * n - 3)) (n - 1)) =
          2 * (18 * (n - 1) * NN (2 ^ (2 * n - 3)) (n - 1)) := by ring
        omega
    · push Not at hs
      have hpos := Nat.two_pow_pos (n - 2)
      obtain ⟨p, hp⟩ : ∃ p, r = p + 1 := by
        refine ⟨r - 1, ?_⟩
        rcases Nat.eq_zero_or_pos r with h | h
        · rw [h, Vs] at hs; omega
        · omega
      have h1 := hrmin p (by omega)
      rw [hp] at hs ⊢
      have e : 2 ^ n = 4 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n = 2 + (n - 2) by omega, pow_add]
        norm_num
      have h2 : 2 ^ n ≤ 4 * Vs n p := by
        by_contra h
        push Not at h
        have : Vs n p / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
        rw [Vs, nextV, this] at hs
        omega
      have h3 : NN (Vs n (p + 1)) n ≤ 243 * NN (Vs n p) n := NN_next (Vs_pos n p) h2
      have h5 := Nat.mul_le_mul_left (18 * n) h3
      have h6 : 18 * n * (243 * NN (Vs n p) n) = 243 * (18 * n * NN (Vs n p) n) := by ring
      omega

end Algo

open Machine Window Algo

/-! ## The setup -/

/-- An empty column. -/
def blank : Sym := (⟨false, false, false⟩, none)

/-- The tape after `j` columns of the setup. -/
def setT (j : ℕ) : ℤ → Sym := fun P => if 0 ≤ P ∧ P < j then fresh (decide (P = 0)) else blank

/-- The first agent configuration. -/
noncomputable abbrev ini : FConf (KK Q Sym 18) := conf (start Q.setup0) 0 ∅

theorem setT_succ (j : ℕ) :
    Function.update (setT j) (j : ℤ) (fresh (decide ((j : ℤ) = 0))) = setT (j + 1) := by
  funext P
  by_cases h : P = j
  · subst h; rw [Function.update_self]; simp [setT]
  · rw [Function.update_of_ne h]
    simp only [setT]
    by_cases h1 : 0 ≤ P ∧ P < j
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by push_cast; omega⟩]
    · rw [ite_eq_right h1, ite_eq_right (by push_cast; omega)]

theorem wt_fresh (f : Bool) : wt M (fresh f) = 10 := by rw [wt_eq]; rfl
theorem wt_blank : wt M blank = 0 := by rw [wt_eq]; rfl

theorem setup_run {n : ℕ} (_hn : 1 ≤ n) (j : ℕ) : j + 1 ≤ n →
    ∃ t ≤ 56 * (j + 1), ∃ S, it M Q.setup0 (10 * n) t ini =
      conf (start Q.setup1) (((j + 1 : ℕ) : ℤ) * (18 : ℕ)) S ∧ Enc M S (setT (j + 1)) ∧
      S.card = 10 * (j + 1) := by
  induction j with
  | zero =>
    intro _
    have h0 : Enc M ∅ (setT 0) := by
      intro p i
      have : setT 0 p = blank := by simp only [setT]; exact ite_eq_right (by push_cast; omega)
      rw [this]
      constructor
      · intro h; simp at h
      · intro h
        have hb : ∀ i, enc blank i = false := by decide
        have h' : enc blank i = true := h
        rw [hb] at h'; exact absurd h' (by simp)
    have hbl : setT 0 (0 : ℤ) = blank := by simp [setT]
    obtain ⟨t, ht, S, e1, e2, e3⟩ := machine_step M Q.setup0 (10 * n) (by norm_num) Q.setup0 0
      (setT 0) ∅ h0 (.setup1, fresh true, true) rfl (by rw [hbl, wt_fresh, wt_blank]; simp; omega)
    refine ⟨t, by omega, S, ?_, ?_, ?_⟩
    · have : (0 : ℤ) * (18 : ℕ) = 0 := by simp
      rw [this] at e1
      rw [e1]; simp
    · have := setT_succ 0
      simp only [Nat.cast_zero, decide_true, zero_add] at this
      rw [zero_add, ← this]; exact e2
    · rw [hbl, wt_fresh, wt_blank] at e3; simpa using e3
  | succ j ih =>
    intro hj
    obtain ⟨t, ht, S, e1, e2, e3⟩ := ih (by omega)
    have hbl : setT (j + 1) ((j + 1 : ℕ) : ℤ) = blank := by simp [setT]
    have hbag : (!decide (S.card < 10 * n)) = false := by simp; omega
    obtain ⟨t', ht', S', f1, f2, f3⟩ := machine_step M Q.setup0 (10 * n) (by norm_num) Q.setup1
      ((j + 1 : ℕ) : ℤ) (setT (j + 1)) S e2 (.setup1, fresh false, true)
      (by rw [hbag]; rfl) (by rw [hbl, wt_fresh, wt_blank]; omega)
    refine ⟨t' + t, by omega, S', ?_, ?_, ?_⟩
    · exact (iter_add _ e1 f1).trans (by simp)
    · have := setT_succ (j + 1)
      rw [decide_eq_false (by omega)] at this
      rw [← this]; exact f2
    · rw [hbl, wt_fresh, wt_blank] at f3; omega

theorem one_bit (m : ℕ) : Nat.testBit 1 m = decide (m = 0) := by
  cases m with
  | zero => rfl
  | succ m => simp [Nat.testBit_succ]

theorem setup_tape {n : ℕ} (hn : 1 ≤ n) :
    Function.update (setT n) ((n : ℤ) - 1) ((setT n ((n : ℤ) - 1)).1,
      (setT n ((n : ℤ) - 1)).2.map (fun w => { w with last := true })) =
    tape n 0 (fun j => wN n (Ori 1 0) j.toNat) (fun P => gN (Ori 1 0) (P / n) (P % n).toNat) := by
  have hn0 : (0 : ℤ) < n := by omega
  funext P
  by_cases hin : 0 ≤ P ∧ P < n
  · rw [tape_in hin.1 (by omega)]
    have h1 : P % n = P := Int.emod_eq_of_lt hin.1 hin.2
    have h2 : P / n = 0 := Int.ediv_eq_zero_of_lt hin.1 hin.2
    have hs : setT n P = fresh (decide (P = 0)) := by simp only [setT]; exact ite_eq_left hin
    have b1 : Nat.testBit 1 P.toNat = decide (P = 0) := by
      rw [one_bit, decide_eq_decide]; omega
    have b2 : Nat.testBit 1 (n + P.toNat) = false := by
      rw [one_bit, decide_eq_false_iff_not]; omega
    have b3 : decide (P.toNat = 0) = decide (P = 0) := by rw [decide_eq_decide]; omega
    by_cases h : P = n - 1
    · rw [← h, Function.update_self, hs, h1, h2]
      have b4 : P.toNat + 1 = n := by omega
      simp only [wN, gN, Ori, b1, b2, b3, fresh, Option.map, Nat.zero_testBit, b4]
      simp
    · rw [Function.update_of_ne h, hs, h1, h2]
      have b4 : ¬ P.toNat + 1 = n := by omega
      simp only [wN, gN, Ori, b1, b2, b3, fresh, Nat.zero_testBit, b4]
      simp
  · rw [tape_out (by omega), Function.update_of_ne (by omega)]
    have h2 : P / n ≠ 0 := by
      intro h
      have h3 := Int.mul_ediv_add_emod P n
      have h4 := Int.emod_nonneg P hn0.ne'
      have h5 := Int.emod_lt_of_pos P hn0
      rw [h] at h3; omega
    have hs : setT n P = blank := by simp only [setT]; exact ite_eq_right hin
    rw [hs]
    simp [gN, Ori, blank, h2]

/-- From the last column of the setup to the first round. -/
theorem setlast_run {n : ℕ} (hn : 1 ≤ n) :
    (tstep M)^[1 + (n - 1 + 1)] ⟨.setlast, (n : ℤ) - 1, setT n⟩ =
      cf n (.swR (.start true) (false, false)) (Ori 1 0) := by
  have h1 : (tstep M)^[1] ⟨.setlast, (n : ℤ) - 1, setT n⟩ =
      ⟨.swL .upd2 (false, false), (n : ℤ) - 1 - 1,
        tape n 0 (fun j => wN n (Ori 1 0) j.toNat) (fun P => gN (Ori 1 0) (P / n) (P % n).toNat)⟩ := by
    rw [Function.iterate_one, st1 (q' := .swL .upd2 (false, false)) (r := false)
      (g := ((setT n ((n : ℤ) - 1)).1,
        (setT n ((n : ℤ) - 1)).2.map (fun w => { w with last := true }))) rfl, setup_tape hn]
    simp
  have h2 := passL (q := .swL .upd2 (false, false))
    (τ := tape n 0 (fun j => wN n (Ori 1 0) j.toNat)
      (fun P => gN (Ori 1 0) (P / n) (P % n).toNat)) (n - 1) ((n : ℤ) - 1 - 1)
    (fun j hj => by rw [tape_in (by omega) (by omega)]; rfl)
  have h3 : (tstep M)^[1] ⟨.swL .upd2 (false, false), (n : ℤ) - 1 - 1 - ((n - 1 : ℕ) : ℤ),
      tape n 0 (fun j => wN n (Ori 1 0) j.toNat)
        (fun P => gN (Ori 1 0) (P / n) (P % n).toNat)⟩ =
      cf n (.swR (.start true) (false, false)) (Ori 1 0) := by
    rw [Function.iterate_one, st1_same (q' := .swR (.start true) (false, false)) (r := true)
      (by rw [tape_out (by omega)]; rfl)]
    have e : (n : ℤ) - 1 - 1 - ((n - 1 : ℕ) : ℤ) + 1 = 0 := by omega
    simp only [ite_true, e, cf, Ori, zero_mul]
  exact iter_add _ (iter_add _ h1 h2) h3

/-- **The start.** With `10 n` pebbles the agent lays out a window of `n` columns. -/
theorem started {n : ℕ} (hn : 1 ≤ n) : ∃ t ≤ 56 * (2 * n + 2),
    Sim M (10 * n) hand (it M Q.setup0 (10 * n) t ini)
      (cf n (.swR (.start true) (false, false)) (Ori 1 0)) := by
  obtain ⟨t, ht, S, e1, e2, e3⟩ := setup_run hn (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at ht e1 e2 e3
  have hbl : setT n (n : ℤ) = blank := by simp [setT]
  have hbag : (!decide (S.card < 10 * n)) = true := by simp; omega
  obtain ⟨t', ht', S', f1, f2, f3⟩ := machine_step M Q.setup0 (10 * n) (by norm_num) Q.setup1
    (n : ℤ) (setT n) S e2 (.setlast, setT n (n : ℤ), false)
    (by rw [hbag]; rfl) (by simp only; omega)
  simp only [Function.update_eq_self] at f2
  simp only at f3
  obtain ⟨t'', ht'', hs⟩ := sim_run M Q.setup0 (10 * n) (by norm_num) hand Main conserve
    (1 + (n - 1 + 1)) (it M Q.setup0 (10 * n) (t' + t) ini) ⟨.setlast, (n : ℤ) - 1, setT n⟩ trivial
    ⟨S', (iter_add _ e1 f1).trans (by simp), f2, by show S'.card + 0 = _; omega⟩
  rw [setlast_run hn] at hs
  refine ⟨t'' + (t' + t), by omega, ?_⟩
  rw [it, Function.iterate_add_apply]
  exact hs

/-! ## The rounds -/

theorem rounds {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : (∀ j < r, Vs n j < 4 ^ n) → ∃ X,
    Go n (∑ j ∈ Finset.range r, RR n (Vs n j))
      (cf n (.swR (.start true) (false, false)) (Ori 1 0))
      (cf n (.swR (.start true) (false, false)) (Ori (Vs n r) X)) := by
  induction r with
  | zero => intro _; exact ⟨0, Go.refl _ _⟩
  | succ r ih =>
    intro h
    obtain ⟨X, hX⟩ := ih (fun j hj => h j (by omega))
    refine ⟨Vs n r, ?_⟩
    rw [Finset.sum_range_succ]
    exact hX.trans (round hn (h r (by omega)) (Vs_pos n r) X).2.2

/-- A walk with unit steps from `0` visits every value up to where it goes. -/
theorem hit_le {f : ℕ → ℤ} (h0 : f 0 = 0)
    (hs : ∀ t, f t - 1 ≤ f (t + 1) ∧ f (t + 1) ≤ f t + 1) {T : ℕ} {z : ℤ}
    (hz : (0 ≤ z ∧ z ≤ f T) ∨ (z ≤ 0 ∧ f T ≤ z)) : ∃ a ≤ T, firstHit f z = some a := by
  classical
  have hv : ∃ t ≤ T, f t = z := by
    induction T with
    | zero => exact ⟨0, le_rfl, by omega⟩
    | succ T ih =>
      by_cases h : (0 ≤ z ∧ z ≤ f T) ∨ (z ≤ 0 ∧ f T ≤ z)
      · obtain ⟨t, h1, h2⟩ := ih h; exact ⟨t, by omega, h2⟩
      · refine ⟨T + 1, le_rfl, ?_⟩
        have := hs T; omega
  obtain ⟨t, ht, hft⟩ := hv
  have hex : ∃ t, f t = z := ⟨t, hft⟩
  exact ⟨Nat.find hex, (Nat.find_min' hex hft).trans ht,
    (firstHit_eq_some_iff _ _ _).2 ⟨Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩⟩

theorem step_unit {K : ℕ} (A : FSAgent K) (k : Option ℕ) (t : ℕ) :
    (frun A k t).pos - 1 ≤ (frun A k (t + 1)).pos ∧
    (frun A k (t + 1)).pos ≤ (frun A k t).pos + 1 := by
  show _ ≤ (fstep A k (frun A k t)).pos ∧ (fstep A k (frun A k t)).pos ≤ _
  unfold fstep
  split
  · constructor <;> omega
  · simp only [fact]
    split
    · constructor <;> omega
    · split <;> constructor <;> omega

/-- **`O(d log d)` moves with `O(log log d)` pebbles** ([Dobrev2026Pebbles], abstract p. 253,
p. 268), by a construction of our own. -/
theorem r0Supply_holds : r0Supply := by
  classical
  have hch : ∀ d : ℕ, ∃ n r : ℕ, 2 ≤ d → (2 ≤ n ∧ n * 2 ^ n ≤ 8 * Nat.log 2 d ∧
      (∀ j ≤ r, Vs n j < 4 ^ n) ∧ d ≤ 18 * n * NN (Vs n r) n ∧
      18 * n * NN (Vs n r) n ≤ 243 * d) := by
    intro d
    by_cases h : 2 ≤ d
    · obtain ⟨n, r, h'⟩ := choice h; exact ⟨n, r, fun _ => h'⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose nn rr hnr using hch
  refine ⟨3000000, KK Q Sym 18, agent M Q.setup0, fun d => if 2 ≤ d then 10 * nn d else 0, ?_, ?_⟩
  · intro d
    simp only
    split
    · rename_i hd
      obtain ⟨h2, hL, -⟩ := hnr d hd
      have h1 : 2 ^ nn d ≤ 4 * Nat.log 2 d := by nlinarith [Nat.two_pow_pos (nn d)]
      have h3 : Nat.log 2 d ≠ 0 := by
        intro h; rw [h] at h1; have := Nat.two_pow_pos (nn d); omega
      have h4 : 2 ^ (nn d - 2) ≤ Nat.log 2 d := by
        have : 2 ^ nn d = 4 * 2 ^ (nn d - 2) := by
          conv_lhs => rw [show nn d = 2 + (nn d - 2) by omega, pow_add]
          norm_num
        omega
      have h5 := Nat.le_log_of_pow_le (by norm_num) h4
      omega
    · exact Nat.zero_le _
  · intro d hd
    obtain ⟨h2, hL, hV, hd1, hd2⟩ := hnr d hd
    simp only [ite_eq_left hd]
    generalize nn d = n at *
    generalize rr d = r at *
    have hn : 1 ≤ n := by omega
    obtain ⟨t0, ht0, hs0⟩ := started hn
    obtain ⟨X, hX⟩ := rounds hn r (fun j hj => hV j hj.le)
    obtain ⟨⟨q1, x1, z1, g1⟩, ⟨q2, x2, z2, g2⟩, -⟩ := round hn (hV r le_rfl) (Vs_pos n r) X
    set T := 56 * (2 * n + 2) +
      56 * ((26 * 2 ^ n * (3 * NN (Vs n r) n)) * (5 * n ^ 2)) with hT
    have reach : ∀ (q : Q) (x : AS), Go n (RR n (Vs n r))
        (cf n (.swR (.start true) (false, false)) (Ori (Vs n r) X)) (cf n q x) →
        ∃ t ≤ T, (frun (agent M Q.setup0) (some (10 * n)) t).pos = x.z * n * 18 := by
      intro q x g
      have g' := hX.trans g
      rw [← Finset.sum_range_succ] at g'
      obtain ⟨m, hm, e⟩ := g'.mono (sum_RR n r)
      obtain ⟨t, ht, S, e1, -, -⟩ := sim_run M Q.setup0 (10 * n) (by norm_num) hand Main conserve m
        _ (cf n (.swR (.start true) (false, false)) (Ori 1 0)) trivial hs0
      refine ⟨t + t0, ?_, ?_⟩
      · have : (3 * 18 + 2) * m ≤ 56 * ((26 * 2 ^ n * (3 * NN (Vs n r) n)) * (5 * n ^ 2)) :=
          Nat.mul_le_mul_left 56 hm
        omega
      · rw [frun_it, it, Function.iterate_add_apply]
        show (it M Q.setup0 (10 * n) t (it M Q.setup0 (10 * n) t0 ini)).pos = _
        rw [e1, e]
        rfl
    have hdZ : (d : ℤ) ≤ (NN (Vs n r) n : ℕ) * n * 18 := by
      have : d ≤ NN (Vs n r) n * n * 18 := by
        calc d ≤ 18 * n * NN (Vs n r) n := hd1
          _ = _ := by ring
      exact_mod_cast this
    obtain ⟨t1, ht1, p1⟩ := reach q1 x1 g1
    obtain ⟨t2, ht2, p2⟩ := reach q2 x2 g2
    rw [z1] at p1
    rw [z2] at p2
    obtain ⟨a, ha, ea⟩ := hit_le (f := fun t => (frun (agent M Q.setup0) (some (10 * n)) t).pos)
      rfl (step_unit _ _) (T := t1) (z := (d : ℤ)) (.inl ⟨by omega, hdZ.trans p1.ge⟩)
    obtain ⟨b, hb, eb⟩ := hit_le (f := fun t => (frun (agent M Q.setup0) (some (10 * n)) t).pos)
      rfl (step_unit _ _) (T := t2) (z := -(d : ℤ))
      (.inr ⟨by omega, p2.le.trans (by simp only [neg_mul]; exact neg_le_neg hdZ)⟩)
    refine ⟨max a b, ?_, ?_⟩
    · unfold worstHit hitCost
      rw [ea, eb]
    · have h3 : max a b ≤ T := max_le (ha.trans ht1) (hb.trans ht2)
      refine h3.trans ?_
      have hL1 : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) (by simpa using hd)
      have h4 : n ≤ n * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
      have e1 : 56 * ((26 * 2 ^ n * (3 * NN (Vs n r) n)) * (5 * n ^ 2)) * 18 =
          21840 * ((n * 2 ^ n) * (18 * n * NN (Vs n r) n)) := by ring
      have h5 : (n * 2 ^ n) * (18 * n * NN (Vs n r) n) ≤ (8 * Nat.log 2 d) * (243 * d) :=
        Nat.mul_le_mul hL hd2
      have e2 : (8 * Nat.log 2 d) * (243 * d) = 1944 * (d * Nat.log 2 d) := by ring
      have h6 : Nat.log 2 d ≤ d * Nat.log 2 d := Nat.le_mul_of_pos_left _ (by omega)
      have e3 : 3000000 * d * Nat.log 2 d = 3000000 * (d * Nat.log 2 d) := by ring
      rw [e3, hT]
      omega

/-- **Theorem 8** ([Dobrev2026Pebbles], p. 268). -/
theorem thm8Lower_holds : thm8Lower := Lower.thm8Lower_holds

/-- **The time `Θ(d log d)`**: both halves. -/
theorem optTimeConditional_holds : optTimeConditional := ⟨r0Supply_holds, thm8Lower_holds⟩

end MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesSupply
