module

public import MobilityMatters.Survey.Exploration.Lemmas.KnownNDartProgram
public import MobilityMatters.Papers.BlackHoleRelabel
public import MobilityMatters.Formalization.Bound.Exploration.KnownN
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exploration with stop when a bound on `n` is known: `O(N⁴ log N)` and `Ω(n⁴)`

Hub task 6147.  Both rows are proved over the generated `model_known_n` (bound-indexed reading of
audit #235: a world is `(w, N)`, `size = N`, and the algorithm is a family `N ↦ A_N`).

| Source | Lean name | Status |
|---|---|---|
| [Pattanayak2026Rendezvous] Remark 5.5, p. 23 | `obligation_Pattanayak2026Rendezvous_known_n_1` | PROVED |
| [Pattanayak2026Rendezvous] Corollary 3.6, p. 14, asymptotic form `Ω(n⁴)` | `obligation_lb_Pattanayak2026Rendezvous_known_n_1` | PROVED |
| (non-vacuity) one family solves every admitted instance in bounded time | `obligation_lb_Pattanayak2026Rendezvous_known_n_1_nonvacuous` | PROVED |
| [Pattanayak2026Rendezvous] Lemma 5.1, p. 20, hitting time `O(n²)` | `surv_half`, `resistance`, `instance_half` | PROVED as a tail bound: `48 N²` steps miss a node with probability at most `1/2`; the constant `12 n²` for the expectation is NOT STATED |
| [Pattanayak2026Rendezvous] Lemma 3.1, p. 10, hidden edge | `hidden_edge`, `run_cover` | PROVED |
| [Pattanayak2026Rendezvous] Corollary 3.6, the constant `(1 - o(1)) n⁴ / 64`, every `n ≥ 7`, and the count of edge traversals | none | NOT STATED (the row is the `Ω` in time) |

**Upper bound.**  A row of random numbers drives one step of the lazy Metropolis walk, in two
activations.  The walk is symmetric and its hitting times are `O(n²)`; averaging over the rows
gives one word of `O(N⁴ log N)` rows that works for every port graph with at most `N` nodes,
every start and every target.  The word is chosen by `Classical.choose`, as in the source
("exhaustive search"): it is not explicit, and memory is unconstrained in the row.  The row
bounds the time on every world of the model, also on those that are not admitted
(`row_time_le`).  Time is counted in epochs of a fair schedule.

**Lower bound, and a deviation in the witness.**  The source hides an edge of a two-sheet cover of
a clique and subdivides it by new nodes.  The engine shows the arrival ports of a node before the
move (engine finding E4), so an agent at an end of the hidden edge would see the port numbers
of a new node.  Here the hidden edge of sheet `1` instead joins two copies of the cover
crosswise.  Every node then has the view of the clique, the agent stays in the first copy for
`C(q, 2) C(q - 1, 2) - 1` rounds, and the graph has `4 q` nodes instead of `2 q + 1`.  This
changes the constant, not the order.  The bound is a counting argument over `ZMod 2`; it uses no
bound on the memory.  An algorithm without a uniform time bound meets the row by definition
(`NeedsOmegaTime`).
-/

namespace MobilityMatters.Survey.Exploration.RowsKnownN.Part2
open Finset

section Chain
variable {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]

/-- `surv step y t x`: the probability that the walk from `x` that applies `step r` for
independent uniform rows `r : R` has not visited `y` in the rounds `0, …, t`, by recursion on `t`.
-/
noncomputable def surv (step : R → V → V) (y : V) : ℕ → V → ℝ
  | 0, x => if x = y then 0 else 1
  | t + 1, x => if x = y then 0 else (∑ r, surv step y t (step r x)) / Fintype.card R

/-- The transition probability `ρ(v, u)`: the fraction of the rows that take `v` to `u`. -/
noncomputable def prob (step : R → V → V) (v u : V) : ℝ :=
  ((univ.filter fun r => step r v = u).card : ℝ) / Fintype.card R

omit [Fintype V] in
/-- Transition probabilities are nonnegative. -/
theorem prob_nonneg (step : R → V → V) (v u : V) : 0 ≤ prob step v u := by
  unfold prob; positivity

/-- The average of `φ` after one uniform row is the sum of `φ` against the transition
probabilities. -/
theorem avg_eq (step : R → V → V) (φ : V → ℝ) (v : V) :
    (∑ r, φ (step r v)) / Fintype.card R = ∑ u, prob step v u * φ u := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun r => step r v)
    (fun _ _ => mem_univ _), Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ u) (fun r hr => by rw [(mem_filter.1 hr).2])]
  rw [Finset.sum_const, nsmul_eq_mul, prob]; ring

/-- The transition probabilities out of a node sum to `1`. -/
theorem prob_sum [Nonempty R] (step : R → V → V) (v : V) : ∑ u, prob step v u = 1 := by
  have h := avg_eq step (fun _ => (1 : ℝ)) v
  simp only [mul_one] at h
  rw [← h]
  have : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [this]

omit [Fintype V] in
/-- Survival probabilities are nonnegative. -/
theorem surv_nonneg (step : R → V → V) (y : V) (t : ℕ) (x : V) : 0 ≤ surv step y t x := by
  induction t generalizing x with
  | zero => unfold surv; split <;> norm_num
  | succ t ih =>
    unfold surv; split
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun r _ => ih _) (Nat.cast_nonneg _)

omit [Fintype V] in
/-- The walk started at the target has already visited it. -/
theorem surv_target (step : R → V → V) (y : V) (t : ℕ) : surv step y t y = 0 := by
  cases t <;> simp [surv]

omit [Fintype V] [DecidableEq V] in
/-- Averaging over the rows is monotone. -/
theorem avg_mono (step : R → V → V) (x : V) {φ ψ : V → ℝ} (h : ∀ v, φ v ≤ ψ v) :
    (∑ r, φ (step r x)) / Fintype.card R ≤ (∑ r, ψ (step r x)) / Fintype.card R :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

omit [Fintype V] in
/-- One more round does not increase the survival probability. -/
theorem surv_succ_le [Nonempty R] (step : R → V → V) (y : V) (t : ℕ) (x : V) :
    surv step y (t + 1) x ≤ surv step y t x := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction t generalizing x with
  | zero =>
    by_cases hx : x = y
    · subst hx; rw [surv_target, surv_target]
    · have h1 : ∀ v, surv step y 0 v ≤ (fun _ => (1 : ℝ)) v := by
        intro v; unfold surv; split <;> norm_num
      have := avg_mono step x h1
      rw [show surv step y 0 x = 1 by simp [surv, hx], surv, ite_eq_right hx]
      refine this.trans ?_
      simp [hR]
  | succ t ih =>
    by_cases hx : x = y
    · subst hx; rw [surv_target, surv_target]
    · rw [surv, ite_eq_right hx, surv, ite_eq_right hx]
      exact avg_mono step x ih

omit [Fintype V] in
/-- The survival probability is antitone in the number of rounds. -/
theorem surv_anti [Nonempty R] (step : R → V → V) (y : V) (x : V) :
    Antitone fun t => surv step y t x :=
  antitone_nat_of_succ_le fun t => surv_succ_le step y t x

omit [Fintype V] in
/-- If every start survives `a` rounds with probability at most `q`, then `a` further rounds
multiply the survival probability by at most `q` (Markov property). -/
theorem surv_add (step : R → V → V) (y : V) (a : ℕ) (q : ℝ)
    (hq : ∀ v, surv step y a v ≤ q) (b : ℕ) (x : V) :
    surv step y (a + b) x ≤ q * surv step y b x := by
  induction b generalizing x with
  | zero =>
    by_cases hx : x = y
    · subst hx; simp [surv_target]
    · simpa [surv, hx] using hq x
  | succ b ih =>
    by_cases hx : x = y
    · subst hx; simp [surv_target]
    · rw [← add_assoc, surv, ite_eq_right hx, surv, ite_eq_right hx]
      refine (avg_mono step x ih).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, mul_div_assoc]

omit [Fintype V] in
/-- If every start survives `a` rounds with probability at most `1/2`, it survives `a * k` rounds
with probability at most `(1/2)^k`. -/
theorem surv_pow [Nonempty R] (step : R → V → V) (y : V) (a : ℕ)
    (hq : ∀ v, surv step y a v ≤ 1 / 2) (k : ℕ) (x : V) :
    surv step y (a * k) x ≤ (1 / 2) ^ k := by
  induction k generalizing x with
  | zero => rw [Nat.mul_zero]; unfold surv; split <;> norm_num
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    refine (surv_add step y a (1/2) hq _ x).trans ?_
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (ih x) (by norm_num)

/-- **Hitting in quadratic time.** For a symmetric walk in which every function vanishing at `y`
satisfies `g(x)² ≤ Q · ∑ ρ(u,v)(g u - g v)²`, any `T ≥ 4 Q n` rounds leave `y` unvisited with
probability at most `1/2`. The proof takes `g` to be the expected hitting time truncated at `T`;
its energy is at most `2 ∑ g`. It replaces the electrical-network identity in
[Pattanayak2026Rendezvous] Lemma 5.1. -/
theorem surv_half [Nonempty R] (step : R → V → V) (y : V)
    (hsymm : ∀ u v, prob step u v = prob step v u) (Q : ℕ)
    (hQ : ∀ g : V → ℝ, g y = 0 → ∀ x,
      g x ^ 2 ≤ Q * ∑ u, ∑ v, prob step u v * (g u - g v) ^ 2)
    (T : ℕ) (hT : 0 < T) (hTQ : 4 * Q * Fintype.card V ≤ T) (x : V) :
    surv step y T x ≤ 1 / 2 := by
  classical
  let g : V → ℝ := fun v => ∑ t ∈ range T, surv step y t v
  have hg0 : ∀ v, 0 ≤ g v := fun v => Finset.sum_nonneg fun t _ => surv_nonneg step y t v
  have hgy : g y = 0 := Finset.sum_eq_zero fun t _ => surv_target step y t
  have hdrift : ∀ u, g u * (g u - ∑ v, prob step u v * g v) ≤ g u := by
    intro u
    by_cases hu : u = y
    · subst hu; rw [hgy]; simp
    · have h1 : ∑ v, prob step u v * g v = ∑ t ∈ range T, surv step y (t + 1) u := by
        rw [← avg_eq step g u, Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [surv, ite_eq_right hu]
      have h2 : g u - ∑ v, prob step u v * g v = surv step y 0 u - surv step y T u := by
        rw [h1, ← Finset.sum_sub_distrib, Finset.sum_range_sub']
      have h3 : surv step y 0 u = 1 := by simp [surv, hu]
      have h4 := surv_nonneg step y T u
      rw [h2, h3]
      nlinarith [hg0 u]
  have henergy : ∑ u, ∑ v, prob step u v * (g u - g v) ^ 2 ≤ 2 * ∑ u, g u := by
    have e1 : ∑ u, ∑ v, prob step u v * (g u - g v) ^ 2 =
        ∑ u, ∑ v, prob step u v * g u ^ 2 + ∑ u, ∑ v, prob step u v * g v ^ 2
          - 2 * ∑ u, ∑ v, prob step u v * (g u * g v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have e2 : ∑ u, ∑ v, prob step u v * g u ^ 2 = ∑ u, g u ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul, prob_sum, one_mul]
    have e3 : ∑ u, ∑ v, prob step u v * g v ^ 2 = ∑ u, g u ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_congr rfl fun v _ => by rw [hsymm v u], ← Finset.sum_mul, prob_sum, one_mul]
    have e4 : ∑ u, ∑ v, prob step u v * (g u * g v) = ∑ u, g u * ∑ v, prob step u v * g v :=
      Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    have e5 : ∑ u, g u * (g u - ∑ v, prob step u v * g v) ≤ ∑ u, g u :=
      Finset.sum_le_sum fun u _ => hdrift u
    have e6 : ∑ u, g u * (g u - ∑ v, prob step u v * g v) =
        ∑ u, g u ^ 2 - ∑ u, g u * ∑ v, prob step u v * g v := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [e1, e2, e3, e4]; linarith
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ g ⟨y, mem_univ y⟩
  have hsum : ∑ u, g u ≤ Fintype.card V * g m := by
    have := Finset.sum_le_card_nsmul univ g (g m) (fun u hu => hm u hu)
    simpa [nsmul_eq_mul] using this
  have hM : g m ≤ 2 * Q * Fintype.card V := by
    have h := hQ g hgy m
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have h' : g m ^ 2 ≤ (2 * Q * Fintype.card V) * g m := by
      have := mul_le_mul_of_nonneg_left
        (henergy.trans (mul_le_mul_of_nonneg_left hsum two_pos.le)) hQ0
      nlinarith
    rcases (hg0 m).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  have hmono : (T : ℝ) * surv step y T x ≤ g x := by
    have : ∑ _t ∈ range T, surv step y T x ≤ g x :=
      Finset.sum_le_sum fun t ht => surv_anti step y x (mem_range.1 ht).le
    simpa [nsmul_eq_mul] using this
  have hTQ' : (4 : ℝ) * Q * Fintype.card V ≤ T := by exact_mod_cast hTQ
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have := hm x (mem_univ x)
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

/-- The walk that applies the rows of the word in order from `x` visits `y`. -/
def Hit (step : R → V → V) (y : V) : List R → V → Prop
  | [], x => x = y
  | r :: w, x => x = y ∨ Hit step y w (step r x)

omit [Fintype V] [DecidableEq V] [Fintype R] in
/-- A walk that visits `y` is at `y` after some prefix of the word. -/
theorem Hit.prefix {step : R → V → V} {y : V} : ∀ {w : List R} {x : V}, Hit step y w x →
    ∃ k ≤ w.length, (w.take k).foldl (fun v r => step r v) x = y
  | [], x, h => ⟨0, le_rfl, h⟩
  | r :: w, x, h => by
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, h⟩
    · obtain ⟨k, hk, he⟩ := Hit.prefix h
      exact ⟨k + 1, by simpa using hk, by simpa using he⟩

end Chain

/-- **Derandomisation by averaging.** For a finite family of walks sharing their rows, some word
of length `T` leaves at most `∑ surv` of them without a visit to their target. -/
theorem exists_word {R ι : Type*} [Fintype R] [Nonempty R] {V : Type*} [DecidableEq V]
    (step : ι → R → V → V) (y : ι → V) (T : ℕ) : ∀ (I : Finset ι) (x : ι → V),
    ∃ w : List R, w.length = T ∧ ∀ J ⊆ I, (∀ i ∈ J, ¬ Hit (step i) (y i) w (x i)) →
      (J.card : ℝ) ≤ ∑ i ∈ I, surv (step i) (y i) T (x i) := by
  classical
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  induction T with
  | zero =>
    intro I x
    refine ⟨[], rfl, fun J hJ hn => ?_⟩
    calc (J.card : ℝ) = ∑ i ∈ J, surv (step i) (y i) 0 (x i) := by
          rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
          · simp
          · intro i hi; exact ite_eq_right (show ¬ x i = y i from hn i hi)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hJ fun i _ _ => surv_nonneg _ _ _ _
  | succ T ih =>
    intro I x
    let I' := I.filter fun i => x i ≠ y i
    have havg : ∑ r : R, ∑ i ∈ I', surv (step i) (y i) T (step i r (x i)) ≤
        ∑ _r : R, ∑ i ∈ I, surv (step i) (y i) (T + 1) (x i) := by
      rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, card_univ, Finset.mul_sum]
      calc _ = ∑ i ∈ I', (Fintype.card R : ℝ) * surv (step i) (y i) (T + 1) (x i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [surv, ite_eq_right (mem_filter.1 hi).2]; field_simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
            mul_nonneg hR.le (surv_nonneg _ _ _ _)
    obtain ⟨r, -, hr⟩ := Finset.exists_le_of_sum_le univ_nonempty havg
    obtain ⟨w, hw, hJ⟩ := ih I' fun i => step i r (x i)
    refine ⟨r :: w, by simp [hw], fun J hJI hn => (hJ J ?_ ?_).trans hr⟩
    · exact fun i hi => mem_filter.2 ⟨hJI hi, fun h => hn i hi (Or.inl h)⟩
    · exact fun i hi h => hn i hi (Or.inr h)

/-- Survival probabilities are carried along an injective map that commutes with the steps. -/
theorem surv_emb {R V V' : Type*} [Fintype R] [DecidableEq V] [DecidableEq V']
    (step : R → V → V) (step' : R → V' → V') (e : V → V') (he : Function.Injective e)
    (hs : ∀ r v, step' r (e v) = e (step r v)) (y : V) (t : ℕ) (x : V) :
    surv step' (e y) t (e x) = surv step y t x := by
  induction t generalizing x with
  | zero => simp [surv, he.eq_iff]
  | succ t ih => simp only [surv, he.eq_iff, hs, ih]

/-! ### shortest paths -/

/-- A shortest path from `y` to `x`, indexed by the distance from `y`. -/
theorem exists_levels {V : Type*} (H : SimpleGraph V) (hc : H.Connected) (y x : V) :
    ∃ z : ℕ → V, z 0 = y ∧ z (H.dist y x) = x ∧ (∀ i ≤ H.dist y x, H.dist y (z i) = i) ∧
      ∀ i < H.dist y x, H.Adj (z i) (z (i + 1)) := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist y x
  refine ⟨p.getVert, p.getVert_zero, by rw [← hp]; exact p.getVert_length, ?_, ?_⟩
  · intro i hi
    have h1 : H.dist y (p.getVert i) ≤ i :=
      (SimpleGraph.dist_le (p.take i)).trans (by rw [SimpleGraph.Walk.take_length]; omega)
    have h2 : H.dist (p.getVert i) x ≤ p.length - i :=
      (SimpleGraph.dist_le (p.drop i)).trans (by rw [SimpleGraph.Walk.drop_length])
    have h3 := hc.dist_triangle (u := y) (v := p.getVert i) (w := x)
    omega
  · intro i hi
    exact p.adj_getVert_succ (by omega)

/-- The degrees along a shortest path sum to at most `3 n`: a node is adjacent to at most three
nodes of the path ([Pattanayak2026Rendezvous] Lemma 5.1). -/
theorem level_degree_sum {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hc : H.Connected) (y : V) (L : ℕ) (z : ℕ → V)
    (hz : ∀ i ≤ L, H.dist y (z i) = i) :
    ∑ i ∈ range (L + 1), (univ.filter fun u => H.Adj (z i) u).card ≤ 3 * Fintype.card V := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _u : V, 3 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← Finset.card_filter]
        refine (Finset.card_le_card (t := Finset.Icc (H.dist y u - 1) (H.dist y u + 1)) ?_).trans
          (by rw [Nat.card_Icc]; omega)
        intro i hi
        obtain ⟨h1, h2⟩ := mem_filter.1 hi
        have h3 := hz i (by have := mem_range.1 h1; omega)
        have d1 : H.dist (z i) u ≤ 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.2 h2]
        have d2 : H.dist u (z i) ≤ 1 := by rw [SimpleGraph.dist_comm]; exact d1
        have t1 := hc.dist_triangle (u := y) (v := z i) (w := u)
        have t2 := hc.dist_triangle (u := y) (v := u) (w := z i)
        rw [Finset.mem_Icc]; omega
    _ = _ := by simp [mul_comm]

/-- **Resistance bound.** If every edge has `ρ(u,v) ≥ 1 / (2 (d(u) + d(v)))`, then `g(x)² ≤ 12 n ·
∑ ρ(u,v)(g u - g v)²` for every `g` with `g(y) = 0`: Cauchy–Schwarz along a shortest path. -/
theorem resistance {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hc : H.Connected) (P : V → V → ℝ) (hP0 : ∀ u v, 0 ≤ P u v)
    (hP : ∀ u v, H.Adj u v → P u v * (2 * (((univ.filter fun a => H.Adj u a).card : ℝ) +
      (univ.filter fun a => H.Adj v a).card)) ≥ 1)
    (y : V) (g : V → ℝ) (hy : g y = 0) (x : V) :
    g x ^ 2 ≤ ((12 * Fintype.card V : ℕ) : ℝ) * ∑ u, ∑ v, P u v * (g u - g v) ^ 2 := by
  obtain ⟨z, hz0, hzx, hz, hadj⟩ := exists_levels H hc y x
  set L := H.dist y x with hL
  let dg : V → ℝ := fun u => ((univ.filter fun a => H.Adj u a).card : ℝ)
  have hdg : ∀ u, 0 ≤ dg u := fun u => Nat.cast_nonneg _
  have htel : g x = ∑ i ∈ range L, (g (z (i + 1)) - g (z i)) := by
    rw [Finset.sum_range_sub (fun i => g (z i)), hz0, hy, hzx, sub_zero]
  have hcs : (∑ i ∈ range L, (g (z (i + 1)) - g (z i))) ^ 2 ≤
      (∑ i ∈ range L, 2 * (dg (z i) + dg (z (i + 1)))) *
        ∑ i ∈ range L, P (z i) (z (i + 1)) * (g (z i) - g (z (i + 1))) ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ?_) (fun i _ => ?_)
      (fun i hi => ?_)
    · have := hdg (z i); have := hdg (z (i + 1)); positivity
    · exact mul_nonneg (hP0 _ _) (sq_nonneg _)
    · have := hP _ _ (hadj i (mem_range.1 hi))
      have h2 := mul_le_mul_of_nonneg_right this (sq_nonneg (g (z i) - g (z (i + 1))))
      change (1 : ℝ) * _ ≤ P _ _ * (2 * (dg _ + dg _)) * _ at h2
      nlinarith
  have hdeg : ∑ i ∈ range (L + 1), dg (z i) ≤ 3 * Fintype.card V := by
    have := (Nat.cast_le (α := ℝ)).2 (level_degree_sum H hc y L z hz)
    push_cast at this
    exact this
  have hr : ∑ i ∈ range L, 2 * (dg (z i) + dg (z (i + 1))) ≤ 12 * Fintype.card V := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 := Finset.sum_range_succ (fun i => dg (z i)) L
    have h2 := Finset.sum_range_succ' (fun i => dg (z i)) L
    have h3 := hdg (z L); have h4 := hdg (z 0)
    linarith
  have hsub : ∑ i ∈ range L, P (z i) (z (i + 1)) * (g (z i) - g (z (i + 1))) ^ 2 ≤
      ∑ u, ∑ v, P u v * (g u - g v) ^ 2 := by
    rw [← Finset.sum_product']
    have hinj : Set.InjOn (fun i => (z i, z (i + 1))) (range L : Set ℕ) := by
      intro i hi j hj hij
      have h1 := hz i (by have := mem_range.1 hi; omega)
      have h2 := hz j (by have := mem_range.1 hj; omega)
      have h3 : z i = z j := congrArg Prod.fst hij
      rw [← h1, h3, h2]
    rw [← Finset.sum_image (f := fun q : V × V => P q.1 q.2 * (g q.1 - g q.2) ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun q _ => by simp)
      fun q _ _ => mul_nonneg (hP0 _ _) (sq_nonneg _)
  rw [htel]
  refine hcs.trans ?_
  have h0 : 0 ≤ ∑ i ∈ range L, P (z i) (z (i + 1)) * (g (z i) - g (z (i + 1))) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP0 _ _) (sq_nonneg _)
  push_cast
  exact mul_le_mul hr hsub h0 (by positivity)

/-! ### counting residues -/

/-- If `d ∣ M`, each residue modulo `d` is taken by `M / d` of the numbers below `M`. -/
theorem card_mod_eq (M d c : ℕ) (hd : 0 < d) (hM : d ∣ M) (hc : c < d) :
    (univ.filter fun a : Fin M => a.val % d = c).card = M / d := by
  have h1 : (univ.filter fun a : Fin M => a.val % d = c).card =
      ((range M).filter fun a => a % d = c).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fin.sum_univ_eq_sum_range (fun a => if a % d = c then 1 else 0) M
  rw [h1]
  obtain ⟨k, rfl⟩ := hM
  have h2 := Nat.count_modEq_card (d * k) hd c
  rw [Nat.count_eq_card_filter_range] at h2
  have h3 : ((range (d * k)).filter fun a => a % d = c) =
      (range (d * k)).filter fun a => a ≡ c [MOD d] :=
    Finset.filter_congr fun a _ => by rw [Nat.ModEq, Nat.mod_eq_of_lt hc]
  rw [h3, h2]; simp

/-- If `d ∣ M`, the residue modulo `d` is below `c` for `min c d * (M / d)` of the numbers below
`M`. -/
theorem card_mod_lt (M d c : ℕ) (hd : 0 < d) (hM : d ∣ M) :
    (univ.filter fun a : Fin M => a.val % d < c).card = min c d * (M / d) := by
  have : (univ.filter fun a : Fin M => a.val % d < c) =
      (range (min c d)).biUnion fun j => univ.filter fun a : Fin M => a.val % d = j := by
    ext a
    have := Nat.mod_lt a.val hd
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    constructor
    · intro h; exact ⟨_, by omega, rfl⟩
    · rintro ⟨j, hj, h⟩; omega
  rw [this, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun j hj => card_mod_eq M d j hd hM
      (by have := mem_range.1 hj; omega)]
    simp
  · intro i _ j _ hij
    exact Finset.disjoint_filter.2 fun a _ h1 h2 => hij (h1.symm.trans h2)


/-! ## The transition rows on a port graph -/

section Rows
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration
open MobilityMatters.Survey.Exploration.KnownNDartWord

/-- A row: a bit (stay), a number that selects the port, and a number that decides whether to
return. For `M = N!` both numbers are uniform modulo every degree up to `N`. -/
abbrev Row (M : ℕ) := Bool × Fin M × Fin M

/-- One transition of the lazy Metropolis walk driven by a row: stay if the bit is set or the node
has no port; otherwise go through port `a mod d` to a node of degree `d'` and stay there exactly
when `b mod d' < d` ([Pattanayak2026Rendezvous] Algorithm 1). -/
def rowStep {V : Type*} {M : ℕ} (deg : V → ℕ) (nbr : V → ℕ → V) (r : Row M) (v : V) : V :=
  if r.1 = true ∨ deg v = 0 then v
  else if r.2.2.val % deg (nbr v (r.2.1.val % deg v)) < deg v then nbr v (r.2.1.val % deg v)
  else v

variable (g : CFGraph) (hg : g.PortsOk) {M : ℕ}
  (hM : ∀ d, 0 < d → d ≤ g.n → d ∣ M) (hM0 : 0 < M)

include hg hM hM0 in
/-- The probability of crossing an edge is `min(d, d') / (2 d d') = 1 / (2 max(d, d'))`
([Pattanayak2026Rendezvous] (5.1), Lemma 5.2). -/
theorem prob_port (v : Fin g.n) (p : ℕ) (hp : p < g.deg v) :
    prob (rowStep (M := M) g.deg g.nbr) v (g.nbr v p) =
      min (g.deg v : ℝ) (g.deg (g.nbr v p)) / (2 * (g.deg v * g.deg (g.nbr v p))) := by
  set u := g.nbr v p with hu
  have hne : u ≠ v := hg.2.1 v p hp
  have hdv : 0 < g.deg v := by omega
  have hdu : 0 < g.deg u := lt_of_le_of_lt (Nat.zero_le _) (hg.1 v p hp).1
  have hset : (univ.filter fun r : Row M => rowStep g.deg g.nbr r v = u) =
      ({false} : Finset Bool) ×ˢ ((univ.filter fun a : Fin M => a.val % g.deg v = p) ×ˢ
        (univ.filter fun b : Fin M => b.val % g.deg u < g.deg v)) := by
    ext ⟨l, a, b⟩
    rw [mem_filter]
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
    unfold rowStep
    constructor
    · intro h
      split_ifs at h with h1 h2
      · exact absurd h.symm hne
      · have ha : a.val % g.deg v = p :=
          hg.2.2 v _ _ (Nat.mod_lt _ hdv) hp (by rw [h])
        rw [ha, ← hu] at h2
        exact ⟨by simpa using fun hl => h1 (Or.inl hl), ha, h2⟩
      · exact absurd h.symm hne
    · rintro ⟨rfl, ha, hb⟩
      rw [ha, ← hu, ite_eq_right (by simp; omega), ite_eq_left hb]
  have h1 := hM _ hdv (DartUXS.deg_lt g hg v).le
  have h2 := hM _ hdu (DartUXS.deg_lt g hg u).le
  rw [prob, hset, card_product, card_product, card_singleton, card_mod_eq M _ p hdv h1 hp,
    card_mod_lt M _ _ hdu h2]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hdv' : (g.deg v : ℝ) ≠ 0 := by exact_mod_cast hdv.ne'
  have hdu' : (g.deg u : ℝ) ≠ 0 := by exact_mod_cast hdu.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  push_cast [Nat.cast_div h1 hdv', Nat.cast_div h2 hdu']
  field_simp

/-- A node without a port to `u ≠ v` moves to `u` with probability `0`. -/
theorem prob_no_port (v u : Fin g.n) (hne : u ≠ v) (h : ∀ p < g.deg v, g.nbr v p ≠ u) :
    prob (rowStep (M := M) g.deg g.nbr) v u = 0 := by
  have : (univ.filter fun r : Row M => rowStep g.deg g.nbr r v = u) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun r _ hr => ?_
    unfold rowStep at hr
    split_ifs at hr with h1 h2
    · exact hne hr.symm
    · exact h _ (Nat.mod_lt _ (by have := not_or.1 h1; omega)) hr
    · exact hne hr.symm
  rw [prob, this]; simp

include hg hM hM0 in
/-- The lazy Metropolis walk is symmetric. -/
theorem prob_symm (u v : Fin g.n) : prob (rowStep (M := M) g.deg g.nbr) u v =
    prob (rowStep (M := M) g.deg g.nbr) v u := by
  by_cases huv : u = v
  · rw [huv]
  have key : ∀ a b : Fin g.n, (∃ p < g.deg a, g.nbr a p = b) →
      prob (rowStep (M := M) g.deg g.nbr) a b = prob (rowStep (M := M) g.deg g.nbr) b a := by
    rintro a b ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, -⟩ := hg.1 a p hp
    have e := prob_port g hg hM hM0 _ _ h1
    rw [h2] at e
    rw [prob_port g hg hM hM0 a p hp, e, min_comm, mul_comm (g.deg a : ℝ)]
  by_cases h1 : ∃ p < g.deg u, g.nbr u p = v
  · exact key u v h1
  by_cases h2 : ∃ p < g.deg v, g.nbr v p = u
  · exact (key v u h2).symm
  rw [prob_no_port g u v (Ne.symm huv) fun p hp h => h1 ⟨p, hp, h⟩,
    prob_no_port g v u huv fun p hp h => h2 ⟨p, hp, h⟩]

/-- In a connected instance with at most `N` nodes, `48 N²` transitions miss a given node with
probability at most `1/2`. -/
theorem instance_half (w : GraphAgentInstance) (hconn : w.H.Connected) (N : ℕ) (hN : w.n ≤ N)
    (hM0 : 0 < M) (hM : ∀ d, 0 < d → d ≤ N → d ∣ M) (y x : Fin (asCFGraph w).n) :
    surv (rowStep (M := M) (asCFGraph w).deg (asCFGraph w).nbr) y (48 * N ^ 2) x ≤ 1 / 2 := by
  classical
  let g := asCFGraph w
  have hg : g.PortsOk := asCFGraph_portsOk w
  have hM1 : ∀ d, 0 < d → d ≤ g.n → d ∣ M := fun d h1 h2 => hM d h1 (h2.trans hN)
  have : Nonempty (Row M) := ⟨(true, ⟨0, hM0⟩, ⟨0, hM0⟩)⟩
  have hn : 0 < w.n := lt_of_le_of_lt (Nat.zero_le _) x.isLt
  let H : SimpleGraph (Fin g.n) := w.H
  have hadj : ∀ a b : Fin g.n, H.Adj a b ↔ ∃ p < g.deg a, g.nbr a p = b := by
    intro a b
    refine (w.compat a b).trans ⟨?_, ?_⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p.val, hp, (asCFGraph_nbr w a p.val p.isLt).trans h⟩
    · rintro ⟨p, hp, h⟩
      have hD := port_lt_D w a p hp
      exact ⟨⟨p, hD⟩, hp, (asCFGraph_nbr w a p hD).symm.trans h⟩
  have hdeg : ∀ a : Fin g.n, g.deg a ≤ (univ.filter fun b => H.Adj a b).card := by
    intro a
    calc g.deg a = ((range (g.deg a)).image (g.nbr a)).card := by
          rw [Finset.card_image_of_injOn, card_range]
          intro p hp q hq h
          exact hg.2.2 a p q (mem_range.1 hp) (mem_range.1 hq) h
      _ ≤ _ := Finset.card_le_card fun b hb => by
          obtain ⟨p, hp, h⟩ := mem_image.1 hb
          exact mem_filter.2 ⟨mem_univ _, (hadj a b).2 ⟨p, mem_range.1 hp, h⟩⟩
  refine surv_half (rowStep (M := M) g.deg g.nbr) y (prob_symm g hg hM1 hM0) (12 * g.n)
    (fun φ hφ z => ?_) _ (by have : 0 < N := by omega
                             positivity) ?_ x
  · have := resistance H hconn (prob (rowStep (M := M) g.deg g.nbr))
      (prob_nonneg _) ?_ y φ hφ z
    · simpa using this
    · intro a b hab
      obtain ⟨p, hp, rfl⟩ := (hadj a b).1 hab
      rw [prob_port g hg hM1 hM0 a p hp]
      have ha : (0 : ℝ) < g.deg a := by exact_mod_cast (by omega : 0 < g.deg a)
      have hb : (0 : ℝ) < g.deg (g.nbr a p) := by
        exact_mod_cast (by have := (hg.1 a p hp).1; omega : 0 < g.deg (g.nbr a p))
      have h1 : (g.deg a : ℝ) ≤ _ := Nat.cast_le.2 (hdeg a)
      have h2 : (g.deg (g.nbr a p) : ℝ) ≤ _ := Nat.cast_le.2 (hdeg (g.nbr a p))
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      rcases le_total (g.deg a : ℝ) (g.deg (g.nbr a p)) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
  · rw [Fintype.card_fin]
    have h : g.n ≤ N := hN
    calc 4 * (12 * g.n) * g.n = 48 * g.n ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)

/-- The degrees and neighbours of a port graph padded to `N` nodes: the finite data a walk by rows
depends on. -/
abbrev Code (N : ℕ) := (Fin N → Fin (N + 1)) × (Fin N → Fin N → Fin N)

/-- One transition on a coded graph. -/
def codeStep {N : ℕ} (c : Code N) : Row M → Fin N → Fin N :=
  rowStep (fun v => (c.1 v).val) fun v p => if h : p < N then c.2 v ⟨p, h⟩ else v

/-- The code of a port graph padded to `N` nodes. -/
def codeOf (g : CFGraph) (N : ℕ) : Code N :=
  (fun v => ⟨min ((pad g N).deg v) N, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    fun v p => (pad g N).nbr v p.val)

/-- A transition commutes with a map that keeps the degrees and the neighbours. -/
theorem rowStep_map {V V' : Type*} (deg : V → ℕ) (nbr : V → ℕ → V) (deg' : V' → ℕ)
    (nbr' : V' → ℕ → V') (e : V → V') (hd : ∀ a, deg' (e a) = deg a)
    (hn : ∀ a p, p < deg a → nbr' (e a) p = e (nbr a p)) (r : Row M) (v : V) :
    rowStep deg' nbr' r (e v) = e (rowStep deg nbr r v) := by
  unfold rowStep
  rw [hd]
  by_cases h1 : r.1 = true ∨ deg v = 0
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1, hn v _ (Nat.mod_lt _ (by have := not_or.1 h1; omega)), hd]
    split_ifs <;> rfl

include hg in
/-- A transition on the code of a graph is the transition on the graph. -/
theorem codeStep_emb {N : ℕ} (hN : g.n ≤ N) (r : Row M) (v : Fin g.n) :
    codeStep (codeOf g N) r (emb g hN v) = emb g hN (rowStep g.deg g.nbr r v) := by
  refine rowStep_map g.deg g.nbr (fun v : Fin N => ((codeOf g N).1 v).val)
    (fun v p => if h : p < N then (codeOf g N).2 v ⟨p, h⟩ else v) (emb g hN) ?_ ?_ r v
  · intro a
    have h1 := pad_deg g hN a
    have h2 := DartUXS.deg_lt g hg a
    change min ((pad g N).deg (emb g hN a)) N = _
    rw [h1]; omega
  · intro a p hp
    have h2 := DartUXS.deg_lt g hg a
    exact (dite_eq_left (show p < N by omega)).trans (pad_nbr g hN a p)

/-- Walks along a word commute with a map that commutes with the steps. -/
theorem fold_emb {R V V' : Type*} (step : R → V → V) (step' : R → V' → V') (e : V → V')
    (hs : ∀ r v, step' r (e v) = e (step r v)) (ws : List R) (x : V) :
    ws.foldl (fun v r => step' r v) (e x) = e (ws.foldl (fun v r => step r v) x) := by
  induction ws generalizing x with
  | nil => rfl
  | cons r ws ih => rw [List.foldl_cons, hs, ih]; rfl

/-- The number of blocks of `48 N²` rows, `O(N² log N)`: more than the binary logarithm of the
number of coded graphs with a start and a target. -/
def blocks (N : ℕ) : ℕ := (Nat.log2 N + 1) * (N + N * N + 2) + 1

/-- There are at most `2 ^ blocks N / 2` triples of a coded graph, a start and a target. -/
theorem code_card (N : ℕ) :
    2 * Fintype.card (Code N × Fin N × Fin N) ≤ 2 ^ blocks N := by
  have hb : N + 1 ≤ 2 ^ (Nat.log2 N + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) N
  set b := 2 ^ (Nat.log2 N + 1) with hbdef
  have hb' : N ≤ b := by omega
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
  have h1 : (N + 1) ^ N * (N ^ N) ^ N * (N * N) ≤ b ^ N * (b ^ N) ^ N * (b * b) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hb _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb' _) _)) (Nat.mul_le_mul hb' hb')
  have h2 : ∀ a : ℕ, a ^ N * (a ^ N) ^ N * (a * a) = a ^ (N + N * N + 2) := by
    intro a
    rw [← pow_mul, pow_add, pow_add, pow_two]
  rw [blocks, pow_succ, pow_mul, ← hbdef, ← h2 b]
  omega

/-- **One word of `48 N² · blocks N = O(N⁴ log N)` rows visits every node of every connected
instance with at most `N` nodes, from every start** ([Pattanayak2026Rendezvous] Remark 5.5). -/
theorem exists_rows (N : ℕ) : ∃ ws : List (Row (Nat.factorial N)),
    ws.length = 48 * N ^ 2 * blocks N ∧
    ∀ w : GraphAgentInstance, w.n ≤ N → w.H.Connected → ∀ s v : Fin (asCFGraph w).n,
      ∃ k ≤ ws.length, (ws.take k).foldl
        (fun v r => rowStep (asCFGraph w).deg (asCFGraph w).nbr r v) s = v := by
  classical
  have hM0 : 0 < Nat.factorial N := Nat.factorial_pos N
  have : Nonempty (Row (Nat.factorial N)) := ⟨(true, ⟨0, hM0⟩, ⟨0, hM0⟩)⟩
  let ι := Code N × Fin N × Fin N
  let I : Finset ι := univ.filter fun i => ∃ (w : GraphAgentInstance) (h : (asCFGraph w).n ≤ N),
    w.H.Connected ∧ i.1 = codeOf (asCFGraph w) N ∧
      ∃ s v, i.2.1 = emb (asCFGraph w) h s ∧ i.2.2 = emb (asCFGraph w) h v
  obtain ⟨ws, hlen, hws⟩ := exists_word (R := Row (Nat.factorial N))
    (fun i : ι => codeStep i.1) (fun i => i.2.2) (48 * N ^ 2 * blocks N) I fun i => i.2.1
  refine ⟨ws, hlen, fun w hw hc s v => ?_⟩
  have hw' : (asCFGraph w).n ≤ N := hw
  have hg := asCFGraph_portsOk w
  have hsum : ∑ i ∈ I, surv (codeStep (M := Nat.factorial N) i.1) i.2.2
      (48 * N ^ 2 * blocks N) i.2.1 ≤ 1 / 2 := by
    have hb : ∀ i ∈ I, surv (codeStep (M := Nat.factorial N) i.1) i.2.2
        (48 * N ^ 2 * blocks N) i.2.1 ≤ (1 / 2) ^ blocks N := by
      intro i hi
      obtain ⟨-, w', h', hc', e1, s', v', e2, e3⟩ := mem_filter.1 hi
      rw [e1, e2, e3]
      refine le_of_eq_of_le (surv_emb (V' := Fin N)
        (rowStep (asCFGraph w').deg (asCFGraph w').nbr) _
        (emb (asCFGraph w') h') (emb_inj _ h')
        (codeStep_emb (asCFGraph w') (asCFGraph_portsOk w') h') _ _ _) ?_
      exact surv_pow _ _ _ (fun z => instance_half w' hc' N h' hM0
        (fun d h1 h2 => Nat.dvd_factorial h1 h2) v' z) _ _
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    have h1 : 2 * I.card ≤ 2 ^ blocks N :=
      (Nat.mul_le_mul_left 2 (Finset.card_le_univ I)).trans (code_card N)
    have h2 : (2 : ℝ) * I.card ≤ 2 ^ blocks N := by exact_mod_cast h1
    linarith
  let i₀ : ι := (codeOf (asCFGraph w) N, emb (asCFGraph w) hw' s, emb (asCFGraph w) hw' v)
  have hi₀ : i₀ ∈ I := mem_filter.2 ⟨mem_univ _, w, hw', hc, rfl, s, v, rfl, rfl⟩
  by_cases hh : Hit (codeStep i₀.1) i₀.2.2 ws i₀.2.1
  · obtain ⟨k, hk, he⟩ := hh.prefix
    refine ⟨k, hk, emb_inj _ hw' ?_⟩
    rw [← fold_emb (rowStep (asCFGraph w).deg (asCFGraph w).nbr) (codeStep i₀.1)
      (emb (asCFGraph w) hw') (codeStep_emb (asCFGraph w) hg hw')]
    exact he
  · have := hws {i₀} (Finset.singleton_subset_iff.2 hi₀) (fun i hi => by
      rw [Finset.mem_singleton.1 hi]; exact hh)
    rw [card_singleton, Nat.cast_one] at this
    linarith

end Rows

/-! ## The program that executes a word of rows -/

section Program
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration
open MobilityMatters.Survey.Exploration.KnownNDartWord
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.KnownCycleWitness

/-- The program that executes a word of rows, two activations per row. In the first it leaves by
the selected port, storing its degree in the data and the arrival port in the entry field; in the
second it stays or returns through the entry port. After the word it terminates. -/
def rowProgram (N : ℕ) {M : ℕ} (ws : List (Row M)) : GraphAgentProgram where
  agents := 1
  hagents := by omega
  states := 2 * ws.length + 1
  hstates := by omega
  dataStates := N + 1
  hdata := by omega
  init := ⟨0, by omega⟩
  initLight := fun _ => { mem := { entry := none, data := 0 }, label := none }
  compute := fun D s snap =>
    if hs : s.val < 2 * ws.length then
      let next : Fin (2 * ws.length + 1) := ⟨s.val + 1, by omega⟩
      let r := ws.get ⟨s.val / 2, by omega⟩
      if s.val % 2 = 0 then
        if r.1 = true ∨ snap.degree = 0 then
          (next, { snap.own with mem := { snap.own.mem with data := 0 } }, .stay)
        else if hD : r.2.1.val % snap.degree < D then
          (next, { snap.own with mem := { snap.own.mem with
            entry := some (snap.arrival ⟨_, hD⟩),
            data := ⟨min snap.degree N, Nat.lt_succ_of_le (min_le_right _ _)⟩ } }, .leave ⟨_, hD⟩)
        else (next, { snap.own with mem := { snap.own.mem with data := 0 } }, .stay)
      else if snap.own.mem.data.val = 0 ∨
          r.2.2.val % snap.degree < snap.own.mem.data.val then (next, snap.own, .stay)
      else (next, snap.own, match snap.own.mem.entry with
        | some q => .leave q
        | none => .stay)
    else (s, snap.own, .terminate)

/-- The program with an output channel, which the exploration goal does not read. -/
def rowAlgorithm (N : ℕ) {M : ℕ} (ws : List (Row M)) : GraphAgentAlgorithm where
  program := rowProgram N ws
  output := fun _ => ⟨fun _ _ => { bfs := none, mst := none, flag := none, count := none }⟩

/-- The program does not read other agents' memories. -/
theorem rowProgram_admissible (N : ℕ) {M : ℕ} (ws : List (Row M)) :
    parts_known_n.communication.isNone → (rowProgram N ws).Silent := by
  intro _ D s snap
  rfl

/-- The configuration of an activated agent after a round, from the output of its Compute phase,
for any program. -/
theorem active_step {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (t : ℕ)
    (i : Fin p.agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t)
    (out : p.stateType × (graphAgentSystem w p).Light × (graphAgentSystem w p).Act)
    (hc : p.computeFixed w.D (e.conf t i).2
        ((graphAgentSystem w p).look (e.adv t) (fun j => (e.conf t j).1) i) = out) :
    e.conf (t + 1) i = (((graphAgentSystem w p).move (e.adv t) (fun j => (e.conf t j).1) i
        out.2.2, out.2.1), out.1) := by
  have hstep : e.conf (t + 1) i = Common.step _ _ (e.sched t) (e.adv t) (e.conf t) i := hf
  rw [hstep, ← hc]
  exact Prod.ext (Prod.ext (Common.step_active_position _ _ _ _ _ ha)
    (Common.step_active_light _ _ _ _ _ ha)) (Common.step_active _ _ _ _ _ ha)

/-- The node of the walk from `s` after the first `j` rows. -/
def nodeAt (w : GraphAgentInstance) {M : ℕ} (ws : List (Row M)) (s : Fin w.n) (j : ℕ) : Fin w.n :=
  (ws.take j).foldl (fun v r => rowStep (asCFGraph w).deg (asCFGraph w).nbr r v) s

/-- The walk after `j + 1` rows is one transition from the walk after `j` rows. -/
theorem nodeAt_succ (w : GraphAgentInstance) {M : ℕ} (ws : List (Row M)) (s : Fin w.n) (j : ℕ)
    (hj : j < ws.length) : nodeAt w ws s (j + 1) =
      rowStep (asCFGraph w).deg (asCFGraph w).nbr (ws.get ⟨j, hj⟩) (nodeAt w ws s j) := by
  unfold nodeAt
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.get_eq_getElem]
  rfl

variable {N M : ℕ} {ws : List (Row M)} {w : GraphAgentInstance}

/-- The invariant of the program in state `k`: for `k = 2 j` the agent is at the walk's node after
`j` rows; for `k = 2 j + 1` it either stayed, and row `j` stays, or it is behind the selected port
with the old degree and the return port in memory. -/
def RowInv (N : ℕ) (ws : List (Row M)) (w : GraphAgentInstance) (s : Fin w.n) (k : ℕ)
    (v : Fin w.n) (m : GraphAgentMem (N + 1) w.D) : Prop :=
  (∀ j, k = 2 * j → v = nodeAt w ws s j) ∧
  ∀ j, k = 2 * j + 1 → ∀ hj : j < ws.length,
    (m.mem.data.val = 0 ∧ v = nodeAt w ws s j ∧
      rowStep (asCFGraph w).deg (asCFGraph w).nbr (ws.get ⟨j, hj⟩) (nodeAt w ws s j) =
        nodeAt w ws s j) ∨
    (¬ ((ws.get ⟨j, hj⟩).1 = true ∨ w.G.degree (nodeAt w ws s j) = 0) ∧
      m.mem.data.val = w.G.degree (nodeAt w ws s j) ∧
      ∃ hD : (ws.get ⟨j, hj⟩).2.1.val % w.G.degree (nodeAt w ws s j) < w.D,
        v = w.G.nbr (nodeAt w ws s j) ⟨_, hD⟩ ∧
          m.mem.entry = some (w.G.rev (nodeAt w ws s j) ⟨_, hD⟩))

/-- An activation advances the state by one up to the last state, where the agent does not move;
on every instance. -/
theorem row_state (e : GraphAgentExecution (rowAlgorithm N ws) w) (t : ℕ)
    (i : Fin (rowAlgorithm N ws).program.agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).2.val = min ((e.conf t i).2.val + 1) (2 * ws.length) ∧
      ((e.conf t i).2.val = 2 * ws.length → (e.conf (t + 1) i).1.1 = (e.conf t i).1.1) := by
  have hb : (e.conf t i).2.val < 2 * ws.length + 1 := (e.conf t i).2.isLt
  rw [active_step e t i hf ha _ rfl]
  let snap := (graphAgentSystem w (rowProgram N ws)).look (e.adv t) (fun j => (e.conf t j).1) i
  change ((rowProgram N ws).compute w.D (e.conf t i).2 snap).1.val = _ ∧ (_ →
    (graphAgentSystem w (rowProgram N ws)).move (e.adv t) (fun j => (e.conf t j).1) i
      ((rowProgram N ws).compute w.D (e.conf t i).2 snap).2.2 = _)
  by_cases hs : (e.conf t i).2.val < 2 * ws.length
  · refine ⟨?_, fun h => absurd h (by omega)⟩
    rw [min_eq_left (by omega)]
    simp only [rowProgram, dite_eq_left hs]
    split_ifs <;> rfl
  · simp only [rowProgram, dite_eq_right hs]
    exact ⟨by omega, fun _ => rfl⟩

/-- An activation before the last state preserves the invariant. -/
theorem row_inv_step (hsize : w.n ≤ N) (s : Fin w.n)
    (e : GraphAgentExecution (rowAlgorithm N ws) w) (t : ℕ)
    (i : Fin (rowAlgorithm N ws).program.agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t)
    (hs : (e.conf t i).2.val < 2 * ws.length)
    (h : RowInv N ws w s (e.conf t i).2.val (e.conf t i).1.1 (e.conf t i).1.2) :
    RowInv N ws w s ((e.conf t i).2.val + 1) (e.conf (t + 1) i).1.1 (e.conf (t + 1) i).1.2 := by
  rw [active_step e t i hf ha _ rfl]
  let snap := (graphAgentSystem w (rowProgram N ws)).look (e.adv t) (fun j => (e.conf t j).1) i
  change RowInv N ws w s ((e.conf t i).2.val + 1)
      ((graphAgentSystem w (rowProgram N ws)).move (e.adv t) (fun j => (e.conf t j).1) i
        ((rowProgram N ws).computeFixed w.D (e.conf t i).2 snap).2.2)
      ((rowProgram N ws).computeFixed w.D (e.conf t i).2 snap).2.1
  have hdeg : snap.degree = w.G.degree (e.conf t i).1.1 := rfl
  have hown : snap.own = (e.conf t i).1.2 := rfl
  have harr : ∀ q, snap.arrival q = if q.val < w.G.degree (e.conf t i).1.1 then
      w.G.rev (e.conf t i).1.1 q else q := fun _ => rfl
  generalize (e.conf t i).2 = k at *
  generalize hv : (e.conf t i).1.1 = v at *
  generalize (e.conf t i).1.2 = m at *
  have hleave : ∀ q : Fin w.D, q.val < w.G.degree v →
      (graphAgentSystem w (rowProgram N ws)).move (e.adv t) (fun j => (e.conf t j).1) i
        (.leave q) = w.G.nbr v q := by
    intro q hq
    rw [← hv] at hq ⊢
    exact ite_eq_left hq
  have hstay : (graphAgentSystem w (rowProgram N ws)).move (e.adv t) (fun j => (e.conf t j).1) i
        .stay = v := hv
  have hnode : ∀ (x : Fin w.n) (r : Row M), ¬ (r.1 = true ∨ w.G.degree x = 0) →
      ∀ hD : r.2.1.val % w.G.degree x < w.D,
      rowStep (asCFGraph w).deg (asCFGraph w).nbr r x =
        if r.2.2.val % w.G.degree (w.G.nbr x ⟨_, hD⟩) < w.G.degree x then w.G.nbr x ⟨_, hD⟩
        else x := by
    intro x r hr hD
    have h1 := asCFGraph_nbr w x _ hD
    refine (ite_eq_right hr).trans ?_
    change (if r.2.2.val % w.G.degree ((asCFGraph w).nbr x (r.2.1.val % w.G.degree x)) <
      w.G.degree x then (asCFGraph w).nbr x (r.2.1.val % w.G.degree x) else x) = _
    rw [h1]
    rfl
  have hsz : ∀ x : Fin w.n, w.G.degree x ≤ N := fun x =>
    ((DartUXS.deg_lt (asCFGraph w) (asCFGraph_portsOk w) x).le).trans hsize
  let next : Fin (2 * ws.length + 1) := ⟨k.val + 1, by omega⟩
  rcases Nat.even_or_odd' k.val with ⟨j, hk | hk⟩
  · -- first half
    have hj : j < ws.length := by omega
    have he : k.val % 2 = 0 := by omega
    have hx : v = nodeAt w ws s j := h.1 j hk
    refine ⟨fun j' h' => by omega, fun j' h' hj' => ?_⟩
    obtain rfl : j = j' := by omega
    have hget : ∀ h, ws.get ⟨k.val / 2, h⟩ = ws.get ⟨j, hj⟩ :=
      fun h => congrArg ws.get (Fin.ext (show k.val / 2 = j by omega))
    rw [← hx]
    generalize ws.get ⟨j, hj⟩ = r at hget
    by_cases hr : r.1 = true ∨ w.G.degree v = 0
    · have hc : (rowProgram N ws).computeFixed w.D k snap =
          (next, { m with mem := { m.mem with data := (0 : Fin (N + 1)) } }, .stay) := by
        simp only [GraphAgentProgram.computeFixed, rowProgram, dite_eq_left hs, ite_eq_left he,
          hdeg, hget, ite_eq_left hr, hown]
        rfl
      rw [hc]
      exact Or.inl ⟨rfl, hstay, ite_eq_left hr⟩
    · have hp : r.2.1.val % w.G.degree v < w.G.degree v :=
        Nat.mod_lt _ (by have := not_or.1 hr; omega)
      have hD := port_lt_D w v _ hp
      have hc : (rowProgram N ws).computeFixed w.D k snap =
          (next, { m with mem := { m.mem with
              entry := some (snap.arrival ⟨r.2.1.val % w.G.degree v, hD⟩)
              data := (⟨min (w.G.degree v) N, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
                Fin (N + 1)) } }, .leave ⟨r.2.1.val % w.G.degree v, hD⟩) := by
        simp only [GraphAgentProgram.computeFixed, rowProgram, dite_eq_left hs, ite_eq_left he,
          hdeg, hget, ite_eq_right hr, dite_eq_left hD, hown]
        rfl
      rw [hc]
      exact Or.inr ⟨hr, min_eq_left (hsz v), hD, hleave _ hp,
        congrArg some ((harr _).trans (ite_eq_left hp))⟩
  · have hj : j < ws.length := by omega
    have he : ¬ k.val % 2 = 0 := by omega
    refine ⟨fun j' h' => ?_, fun j' h' => by omega⟩
    obtain rfl : j' = j + 1 := by omega
    have hget : ∀ h, ws.get ⟨k.val / 2, h⟩ = ws.get ⟨j, hj⟩ :=
      fun h => congrArg ws.get (Fin.ext (show k.val / 2 = j by omega))
    have h := h.2 j hk hj
    rw [nodeAt_succ w ws s _ hj]
    generalize ws.get ⟨j, hj⟩ = r at hget h ⊢
    generalize nodeAt w ws s j = x at h ⊢
    rcases h with ⟨h0, hvx, hstep⟩ | ⟨hr, hd, hD, hvx, hent⟩
    · have hc : (rowProgram N ws).computeFixed w.D k snap = (next, m, .stay) := by
        simp only [GraphAgentProgram.computeFixed, rowProgram, dite_eq_left hs, ite_eq_right he,
          hown, ite_eq_left (Or.inl h0)]
        rfl
      rw [hc, hstep, ← hvx]
      exact hstay
    · have hd0 : ¬ m.mem.data.val = 0 := by rw [hd]; exact fun h => hr (Or.inr h)
      have hp : r.2.1.val % w.G.degree x < w.G.degree x :=
        Nat.mod_lt _ (by have := not_or.1 hr; omega)
      rw [hnode _ _ hr hD, ← hvx, ← hd]
      by_cases hb : r.2.2.val % w.G.degree v < m.mem.data.val
      · have hc : (rowProgram N ws).computeFixed w.D k snap = (next, m, .stay) := by
          simp only [GraphAgentProgram.computeFixed, rowProgram, dite_eq_left hs, ite_eq_right he,
            hdeg, hget, hown, ite_eq_left (Or.inr hb)]
          rfl
        rw [hc]
        exact hstay.trans (ite_eq_left hb).symm
      · have hc : (rowProgram N ws).computeFixed w.D k snap =
            (next, m, .leave (w.G.rev x ⟨_, hD⟩)) := by
          simp only [GraphAgentProgram.computeFixed, rowProgram, dite_eq_left hs, ite_eq_right he,
            hdeg, hget, hown, ite_eq_right (not_or.2 ⟨hd0, hb⟩), hent]
          rfl
        rw [hc]
        refine ((hleave _ ?_).trans ?_).trans (ite_eq_right hb).symm
        · rw [hvx]; exact w.G.rev_valid _ _ hp
        · rw [hvx]; exact w.G.rev_spec _ _ hp

section Runs
variable (e : GraphAgentExecution (rowAlgorithm N ws) w)
  (i : Fin (rowAlgorithm N ws).program.agents) (hf : ∀ t, e.FollowsStep t i)

include hf in
/-- The state is the number of activations, capped at twice the number of rows; on every instance.
-/
theorem row_count (h0 : (e.conf 0 i).2.val = 0) (t : ℕ) :
    (e.conf t i).2.val = min (activationCount i e.sched t) (2 * ws.length) := by
  induction t with
  | zero => rw [h0, activationCount_zero]; omega
  | succ t ih =>
    by_cases ha : i ∈ e.sched t
    · rw [(row_state e t i (hf t) ha).1, activationCount_succ, ite_eq_left ha, ih]; omega
    · rw [Common.RelaxedExecution.inactive_unchanged (hf t) ha, activationCount_succ,
        ite_eq_right ha, ih]; rfl

include hf in
/-- After two activations per row the agent never moves again; on every instance. -/
theorem row_halt (h0 : (e.conf 0 i).2.val = 0) (T : ℕ)
    (hT : 2 * ws.length ≤ activationCount i e.sched T) (t : ℕ) (ht : T ≤ t) :
    (e.conf t i).1.1 = (e.conf T i).1.1 := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [← ih]
    by_cases ha : i ∈ e.sched t
    · refine (row_state e t i (hf t) ha).2 ?_
      have := activationCount_mono i e.sched ht
      rw [row_count e i hf h0 t]; omega
    · rw [Common.RelaxedExecution.inactive_unchanged (hf t) ha]

include hf in
/-- The invariant holds in every round. -/
theorem row_run_inv (hsize : w.n ≤ N) (h0 : (e.conf 0 i).2.val = 0) (t : ℕ) :
    RowInv N ws w (e.conf 0 i).1.1 (e.conf t i).2.val (e.conf t i).1.1 (e.conf t i).1.2 := by
  induction t with
  | zero =>
    rw [h0]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hj' : 0 = 2 * j := hj
      obtain rfl : j = 0 := by omega
      rfl
    · have hj' : 0 = 2 * j + 1 := hj
      omega
  | succ t ih =>
    by_cases ha : i ∈ e.sched t
    · have hst := row_state e t i (hf t) ha
      have hb : (e.conf t i).2.val < 2 * ws.length + 1 := (e.conf t i).2.isLt
      by_cases hs : (e.conf t i).2.val < 2 * ws.length
      · have := row_inv_step hsize _ e t i (hf t) ha hs ih
        rwa [hst.1, min_eq_left (by omega)]
      · have he : (e.conf t i).2.val = 2 * ws.length := by omega
        rw [hst.1, hst.2 he, min_eq_right (by omega)]
        rw [he] at ih
        exact ⟨ih.1, fun j hj => by omega⟩
    · rw [Common.RelaxedExecution.inactive_unchanged (hf t) ha]; exact ih

include hf in
/-- If the word visits every node, the agent has visited every node after two activations per row.
-/
theorem row_covers (hsize : w.n ≤ N) (h0 : (e.conf 0 i).2.val = 0)
    (hcover : ∀ s v : Fin w.n, ∃ k ≤ ws.length, nodeAt w ws s k = v) (T : ℕ)
    (hT : 2 * ws.length ≤ activationCount i e.sched T) :
    Problems.CoversBy (fun t => (e.conf t i).1.1) T := by
  intro v
  obtain ⟨k, hk, hv⟩ := hcover (e.conf 0 i).1.1 v
  obtain ⟨t, ht, hc⟩ := activationCount_reaches i e.sched (T := T) (k := 2 * k) (by omega)
  refine ⟨t, ht, ?_⟩
  have h1 := row_run_inv e i hf hsize h0 t
  rw [row_count e i hf h0 t, hc, min_eq_left (by omega)] at h1
  exact (h1.1 k rfl).trans hv

end Runs

/-- In `j` epochs every agent is activated at least `j` times. -/
theorem count_of_epochs {A : Type*} (i : A) (σ : Schedule.RoundSchedule A)
    {j r : ℕ} (h : EpochsBy σ j r) : j ≤ activationCount i σ r := by
  classical
  induction j generalizing r with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    obtain ⟨s, _, hs, hall⟩ := h
    obtain ⟨u, hsu, hur, hu⟩ := hall i
    have h1 := ih hs
    have h2 := activationCount_mono i σ hsu
    have h3 := activationCount_mono i σ (show u + 1 ≤ r by omega)
    have h4 := activationCount_succ i σ u
    rw [ite_eq_left hu] at h4
    omega

/-- Under a fair schedule any number of epochs ends. -/
theorem epochs_exist {A : Type*} [Finite A] (σ : Schedule.RoundSchedule A) (hσ : σ.Fair) (j : ℕ) :
    ∃ r, EpochsBy σ j r := by
  classical
  cases nonempty_fintype A
  induction j with
  | zero => exact ⟨0, trivial⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    choose u hu hu' using fun a => hσ a s
    refine ⟨s + univ.sum u + 1, s, by omega, hs, fun a => ⟨u a, hu a, ?_, hu' a⟩⟩
    have : u a ≤ univ.sum u :=
      Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega

/-- The fault budget of the variant is `0`: every agent follows its program. -/
theorem follows_of_execOk {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (he : parts_known_n.execOk axes_known_n w h e) (t : ℕ) (i : Fin p.agents) :
    e.FollowsStep t i := by
  obtain ⟨F, hF, hfol, -⟩ := he.1
  refine hfol t i fun hi => ?_
  have h1 : F.ncard ≤ 0 := hF.2
  have h2 := (Set.ncard_eq_zero hF.1).1 (Nat.le_zero.1 h1)
  rw [h2] at hi; exact hi

/-- **The time is at most two epochs per row on every instance**, admitted or not: after that the
agent has halted, so if a uniform time bound exists this one holds, and otherwise the measure is
`0`. -/
theorem row_time_le (N : ℕ) (ws : List (Row M)) (w : GraphAgentInstance) :
    Compose.leastTime (parts_known_n.EpochTimeBound axes_known_n (rowAlgorithm N ws) w) ≤
      2 * ws.length := by
  classical
  unfold Compose.leastTime
  split_ifs with h hex
  · refine Nat.find_min' hex ?_
    obtain ⟨t₀, ht₀⟩ := hex
    intro e htim h0 he r hr
    let i : Fin (rowAlgorithm N ws).program.agents := ⟨0, Nat.zero_lt_one⟩
    have hf : ∀ t, e.FollowsStep t i := fun t => follows_of_execOk he t i
    have h00 : (e.conf 0 i).2.val = 0 := by rw [h0]; rfl
    have hc := count_of_epochs i e.sched hr
    have hh := row_halt e i hf h00 r hc
    have hfair : e.sched.Fair := htim
    obtain ⟨r₀, hr₀⟩ := epochs_exist e.sched hfair t₀
    obtain ⟨r', -, hcov, -⟩ : ∃ r' ≤ r₀, Problems.CoversBy (fun t => (e.conf t i).1.1) r' ∧
      Problems.HaltsAt (fun t => (e.conf t i).1.1) r' := ht₀ e htim h0 he r₀ hr₀
    refine ⟨r, le_rfl, ?_⟩
    change Problems.CoversBy (fun t => (e.conf t i).1.1) r ∧
      Problems.HaltsAt (fun t => (e.conf t i).1.1) r
    refine ⟨fun v => ?_, fun t ht => hh t ht⟩
    obtain ⟨t, -, hv⟩ := hcov v
    by_cases htr : t ≤ r
    · exact ⟨t, htr, hv⟩
    · exact ⟨r, le_rfl, (hh t (by omega)).symm.trans hv⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- If the word visits every node of the instance from every start, the program explores with stop
within two epochs per row. -/
theorem rowAlgorithm_correct (N : ℕ) (ws : List (Row M)) (w : GraphAgentInstance)
    (hsize : w.n ≤ N) (hteam : w.team = 1)
    (hcover : ∀ s v : Fin w.n, ∃ k ≤ ws.length, nodeAt w ws s k = v) :
    parts_known_n.graphTask axes_known_n (rowAlgorithm N ws) w
      (fun e => parts_known_n.read (rowAlgorithm N ws) w e) ∧
      ∃ h : (rowAlgorithm N ws).program.agents = w.team,
        parts_known_n.EpochTimeBound axes_known_n (rowAlgorithm N ws) w h (2 * ws.length) := by
  have hmatch : (rowAlgorithm N ws).program.agents = w.team := hteam.symm
  let i : Fin (rowAlgorithm N ws).program.agents := ⟨0, Nat.zero_lt_one⟩
  have main : ∀ (h : (rowAlgorithm N ws).program.agents = w.team)
      (e : GraphAgentExecution (rowAlgorithm N ws) w)
      (_ : e.conf 0 = parts_known_n.initialConf w (rowAlgorithm N ws).program h)
      (_ : parts_known_n.execOk axes_known_n w h e) (T : ℕ)
      (_ : 2 * ws.length ≤ activationCount i e.sched T),
      Problems.CoversBy (fun t => (e.conf t i).1.1) T ∧
        Problems.HaltsAt (fun t => (e.conf t i).1.1) T := by
    intro h e h0 he T hT
    have hf : ∀ t, e.FollowsStep t i := fun t => follows_of_execOk he t i
    have h00 : (e.conf 0 i).2.val = 0 := by rw [h0]; rfl
    exact ⟨row_covers e i hf hsize h00 hcover T hT, row_halt e i hf h00 T hT⟩
  constructor
  · refine ⟨hmatch, ⟨rowProgram_admissible N ws, ?_⟩, fun _ => hteam, ?_, ?_⟩
    · exact Compose.Parts.regBoundedOn_of_regBits_zero parts_known_n axes_known_n w
        (rowProgram N ws) (fun _ => rfl)
    · intro hr
      change GraphAgentFamily.exploration = GraphAgentFamily.rendezvous at hr
      cases hr
    · intro h e htiming h0 he
      obtain ⟨T, hT⟩ := fair_activationCount_unbounded i e.sched htiming (2 * ws.length)
      change Problems.ExploreStop (fun t => (e.conf t i).1.1)
      exact ⟨T, main h e h0 he T hT⟩
  · refine ⟨hmatch, ?_⟩
    intro e _ h0 he r hr
    exact ⟨r, le_rfl, main hmatch e h0 he r (count_of_epochs i e.sched hr)⟩

/-! ## the upper row -/

/-- The word of rows of `exists_rows`, chosen for the bound `N`. -/
noncomputable def rows (N : ℕ) : List (Row (Nat.factorial N)) := Classical.choose (exists_rows N)

/-- The algorithm family: for the announced bound `N`, the program that executes `rows N`. -/
noncomputable def rowFamily : model_known_n.Algo :=
  ⟨fun N => ⟨rowAlgorithm N (rows N), rowProgram_admissible N (rows N)⟩, fun _ => rfl⟩

/-- The family explores every admitted instance with stop, in bounded time. -/
theorem rowFamily_solves (w : model_known_n.World) (hw : model_known_n.admits rowFamily w) :
    model_known_n.Solves rowFamily w ∧ model_known_n.timeBounded rowFamily w := by
  obtain ⟨w, N⟩ := w
  change w.n ≤ N ∧ w.team = 1 ∧ parts_known_n.instanceOk axes_known_n w at hw
  obtain ⟨hsize, hteam, hok⟩ := hw
  have hconn : w.H.Connected := hok.2.2.2.2.2.2.1 (by trivial)
  obtain ⟨h1, h2, h3⟩ := rowAlgorithm_correct N (rows N) w hsize hteam
    ((Classical.choose_spec (exists_rows N)).2 w hsize hconn)
  exact ⟨h1, h2, _, h3⟩

/-- The number of epochs is at most `480 N⁴ log₂ N + 480`. -/
theorem time_arith (N : ℕ) :
    2 * (48 * N ^ 2 * blocks N) ≤ 480 * (N ^ 4 * Nat.log2 N) + 480 := by
  unfold blocks
  rcases Nat.lt_or_ge N 2 with h | h
  · interval_cases N <;> simp [Nat.log2_eq_log_two]
  · have hl : 1 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).2 (by omega)
    generalize Nat.log2 N = l at hl
    have h1 : N + N * N + 2 ≤ 2 * N ^ 2 := by nlinarith
    have h2 : (l + 1) * (N + N * N + 2) ≤ (2 * l) * (2 * N ^ 2) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : 1 ≤ l * N ^ 2 := Nat.mul_pos hl (by positivity)
    have h4 : (l + 1) * (N + N * N + 2) + 1 ≤ 5 * (l * N ^ 2) := by nlinarith
    calc 2 * (48 * N ^ 2 * ((l + 1) * (N + N * N + 2) + 1))
        ≤ 2 * (48 * N ^ 2 * (5 * (l * N ^ 2))) := by gcongr
      _ = 480 * (N ^ 4 * l) := by ring
      _ ≤ _ := Nat.le_add_right _ _

/-- **[Pattanayak2026Rendezvous] Remark 5.5, p. 23**: one agent that knows `N ≥ n` explores every
connected graph with `n` nodes and stops within `O(N⁴ log N)` epochs. -/
theorem obligation_Pattanayak2026Rendezvous_known_n_1 :
    Claims.exploration.obligation_Pattanayak2026Rendezvous_known_n_1_at_model := by
  refine ⟨rowFamily, trivial, trivial, trivial, ⟨⟨480, fun w => ?_⟩, fun w hw =>
    (rowFamily_solves w hw).2⟩, ?_, fun w hw => (rowFamily_solves w hw).1⟩
  · obtain ⟨w, N⟩ := w
    refine (row_time_le N (rows N) w).trans ?_
    rw [rows, (Classical.choose_spec (exists_rows N)).1]
    exact time_arith N
  · exact ⟨(StopImpossible.cycInst 0 1 le_rfl, 3), le_rfl, rfl,
      StopImpossible.cycInst_ok 0 1 le_rfl⟩

end Program

/-! ## The lower bound: a two-sheet cover with a hidden edge -/

section Lower
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.Models
open scoped Fin.CommRing

variable {m : ℕ}

/-- The edges of the clique that avoid `u`. -/
abbrev Free (u : Fin (m + 2)) := {e : Sym2 {x : Fin (m + 2) // x ≠ u} // ¬ e.IsDiag}

/-- The value of the signing on the pair `x, y`, linear in the values `τ` on the free edges; it is
`0` on every edge at `u`. -/
noncomputable def sg (u x y : Fin (m + 2)) : (Free u → ZMod 2) →ₗ[ZMod 2] ZMod 2 := by
  classical
  exact if h : ∃ (hx : x ≠ u) (hy : y ≠ u), x ≠ y then
    LinearMap.proj ⟨s(⟨x, h.1⟩, ⟨y, h.2.1⟩), by
      rw [Sym2.mk_isDiag_iff]; exact fun hh => h.2.2 (congrArg Subtype.val hh)⟩
  else 0

/-- The signing is symmetric. -/
theorem sg_symm (u x y : Fin (m + 2)) : sg u x y = sg u y x := by
  classical
  unfold sg
  by_cases h : ∃ (hx : x ≠ u) (hy : y ≠ u), x ≠ y
  · have h' : ∃ (hx : y ≠ u) (hy : x ≠ u), y ≠ x := ⟨h.2.1, h.1, Ne.symm h.2.2⟩
    rw [dite_eq_left h, dite_eq_left h']
    congr 2
    exact Sym2.eq_swap
  · have h' : ¬ ∃ (hx : y ≠ u) (hy : x ≠ u), y ≠ x := fun h' =>
      h ⟨h'.2.1, h'.1, Ne.symm h'.2.2⟩
    rw [dite_eq_right h, dite_eq_right h']

/-- The signing is `0` on the edges at `u`. -/
theorem sg_left (u y : Fin (m + 2)) : sg u u y = 0 := by
  classical
  unfold sg
  exact dite_eq_right fun h => h.1 rfl

/-- The signing is `0` on the edges at `u`, second end. -/
theorem sg_right (u y : Fin (m + 2)) : sg u y u = 0 := by rw [sg_symm, sg_left]

/-- A signing that is not zero has the value `1` on some edge that avoids `u`. -/
theorem exists_sg_one (u : Fin (m + 2)) (τ : Free u → ZMod 2) (hτ : τ ≠ 0) :
    ∃ x y : Fin (m + 2), x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ sg u x y τ = 1 := by
  classical
  obtain ⟨⟨e, he⟩, h⟩ := Function.ne_iff.1 hτ
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a.1 ≠ b.1 := fun hh => he (by rw [Sym2.mk_isDiag_iff]; exact Subtype.ext hh)
    refine ⟨a.1, b.1, a.2, b.2, hab, ?_⟩
    unfold sg
    rw [dite_eq_left ⟨a.2, b.2, hab⟩]
    change τ ⟨s(a, b), he⟩ = 1
    have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact h2 _ h

/-- There are `C(m + 1, 2)` free edges. -/
theorem free_card (u : Fin (m + 2)) : Fintype.card (Free u) = (m + 1).choose 2 := by
  classical
  rw [Sym2.card_subtype_not_diag]
  congr 1
  rw [Fintype.card_subtype_compl]
  simp

/-- The port of the clique that leads from `x` to `y`. -/
def portTo (x y : Fin (m + 2)) : Fin (m + 1) :=
  if h : y - x = 0 then 0 else (y - x).pred h

/-- The port `portTo x y` leads from `x` to `y`. -/
theorem add_portTo {x y : Fin (m + 2)} (h : x ≠ y) : x + (portTo x y).succ = y := by
  unfold portTo
  rw [dite_eq_right (sub_ne_zero.2 h.symm), Fin.succ_pred]; abel

/-- In the cyclic port labelling the ports `p` and `p.rev` undo each other. -/
theorem succ_add_rev (p : Fin (m + 1)) : p.succ + p.rev.succ = (0 : Fin (m + 2)) := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_succ, Fin.val_succ, Fin.val_rev, Fin.val_zero]
  have := p.isLt
  rw [show p.val + 1 + (m + 1 - (p.val + 1) + 1) = m + 2 by omega, Nat.mod_self]

/-- No port of the clique is a loop. -/
theorem add_succ_ne (x : Fin (m + 2)) (p : Fin (m + 1)) : x + p.succ ≠ x := by
  intro h
  simp at h

/-- Distinct ports of a node of the clique lead to distinct nodes. -/
theorem add_succ_inj {x : Fin (m + 2)} {p q : Fin (m + 1)} (h : x + p.succ = x + q.succ) :
    p = q := Fin.succ_injective _ (add_left_cancel h)

/-- The pair `x, y` is the hidden edge. -/
def IsUV (u v x y : Fin (m + 2)) : Prop := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- Being the hidden pair is decidable. -/
instance (u v x y : Fin (m + 2)) : Decidable (IsUV u v x y) := by unfold IsUV; infer_instance

/-- The hidden pair is unordered. -/
theorem IsUV.symm {u v x y : Fin (m + 2)} (h : IsUV u v x y) : IsUV u v y x := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr ⟨b, a⟩
  · exact Or.inl ⟨b, a⟩

/-- The signing is `0` on the hidden edge. -/
theorem IsUV.sg {u v x y : Fin (m + 2)} (h : IsUV u v x y) : sg u x y = 0 := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, sg_left]
  · rw [b, sg_right]

/-- Nodes `(x, s, c)`: the projection, the sheet and the copy. -/
abbrev CNode (m : ℕ) := Fin (m + 2) × ZMod 2 × ZMod 2

/-- The neighbour in the cover: the projection moves in the clique, the sheet changes by the
signing, and the copy changes exactly on the hidden edge of sheet `1`. -/
def cnbr (u v : Fin (m + 2)) (f : Fin (m + 2) → Fin (m + 2) → ZMod 2) (a : CNode m)
    (p : Fin (m + 1)) : CNode m :=
  (a.1 + p.succ, a.2.1 + f a.1 (a.1 + p.succ),
    a.2.2 + if a.2.1 = 1 ∧ IsUV u v a.1 (a.1 + p.succ) then 1 else 0)

/-- Twice any element of `ZMod 2` is `0`. -/
theorem zmod_two_add_self : ∀ z : ZMod 2, z + z = 0 := by decide

/-- Two copies of the two-sheet cover, joined crosswise along the hidden edge of sheet `1`. -/
def coverPG (u v : Fin (m + 2)) (f : Fin (m + 2) → Fin (m + 2) → ZMod 2)
    (hf : ∀ x y, f x y = f y x) (hf0 : ∀ x y, IsUV u v x y → f x y = 0) :
    PortGraph (CNode m) (m + 1) where
  degree _ := m + 1
  degree_le _ := le_rfl
  nbr := cnbr u v f
  nbr_inj a p q _ _ hpq h := hpq (add_succ_inj (congrArg Prod.fst h))
  rev _ p := p.rev
  rev_valid _ p _ := Fin.isLt _
  rev_spec := by
    rintro ⟨x, s, c⟩ p -
    have hback : x + p.succ + p.rev.succ = x := by rw [add_assoc, succ_add_rev, add_zero]
    have hiff : (s + f x (x + p.succ) = 1 ∧ IsUV u v (x + p.succ) x) ↔
        (s = 1 ∧ IsUV u v x (x + p.succ)) := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [hf0 _ _ h2.symm, add_zero] at h1
        exact ⟨h1, h2.symm⟩
      · rintro ⟨h1, h2⟩
        rw [hf0 _ _ h2, add_zero]
        exact ⟨h1, h2.symm⟩
    simp only [cnbr, hback, hiff]
    rw [hf (x + p.succ) x, add_assoc, zmod_two_add_self, add_zero, add_assoc,
      zmod_two_add_self, add_zero]

/-- A numbering of the `4 (m + 2)` nodes of the cover. -/
noncomputable def nodeEquiv (m : ℕ) : CNode m ≃ Fin (4 * m + 8) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; ring)

open MobilityMatters.Survey.BlackHoleSearch.Relabel in
/-- The witness instance: one agent, started at `(0, 0, 0)`. -/
noncomputable def coverInst (u v : Fin (m + 2)) (f : Fin (m + 2) → Fin (m + 2) → ZMod 2)
    (hf : ∀ x y, f x y = f y x) (hf0 : ∀ x y, IsUV u v x y → f x y = 0) :
    GraphAgentInstance where
  n := 4 * m + 8
  D := m + 1
  G := relabel (coverPG u v f hf hf0) (nodeEquiv m)
  H :=
    { Adj := fun a b => ∃ p : Fin (m + 1),
        p.val < (relabel (coverPG u v f hf hf0) (nodeEquiv m)).degree a ∧
          (relabel (coverPG u v f hf hf0) (nodeEquiv m)).nbr a p = b
      symm := ⟨by
        rintro a b ⟨p, hp, rfl⟩
        exact ⟨_, PortGraph.rev_valid _ _ _ hp, PortGraph.rev_spec _ _ _ hp⟩⟩
      loopless := ⟨by
        rintro a ⟨p, -, hp⟩
        have h : cnbr u v f ((nodeEquiv m).symm a) p = (nodeEquiv m).symm a :=
          (nodeEquiv m).injective (by rw [Equiv.apply_symm_apply]; exact hp)
        exact add_succ_ne _ p (congrArg Prod.fst h)⟩ }
  hAdj := Classical.decRel _
  compat := fun _ _ => Iff.rfl
  team := 1
  hteam := le_rfl
  start := fun _ => nodeEquiv m (0, 0, 0)
  labels := fun _ => 0
  blackHole := nodeEquiv m (0, 0, 0)
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := nodeEquiv m (0, 0, 0)

section Cover
variable (u v : Fin (m + 2)) (huv : u ≠ v)
    (f : Fin (m + 2) → Fin (m + 2) → ZMod 2) (hf : ∀ x y, f x y = f y x)
    (hf0 : ∀ x y, IsUV u v x y → f x y = 0)

/-- Every pair of distinct clique nodes gives an edge at each of its lifts. -/
theorem cover_adj (x y : Fin (m + 2)) (hxy : x ≠ y) (s c : ZMod 2) :
    (coverInst u v f hf hf0).H.Adj (nodeEquiv m (x, s, c))
      (nodeEquiv m (y, s + f x y, c + if s = 1 ∧ IsUV u v x y then 1 else 0)) := by
  refine ⟨portTo x y, Fin.isLt _, ?_⟩
  change nodeEquiv m (cnbr u v f ((nodeEquiv m).symm (nodeEquiv m (x, s, c))) (portTo x y)) = _
  rw [Equiv.symm_apply_apply]
  simp only [cnbr, add_portTo hxy]

/-- Off the hidden edge of sheet `1` the copy does not change. -/
theorem cover_adj' (x y : Fin (m + 2)) (hxy : x ≠ y) (s c : ZMod 2)
    (h : ¬ (s = 1 ∧ IsUV u v x y)) :
    (coverInst u v f hf hf0).H.Adj (nodeEquiv m (x, s, c)) (nodeEquiv m (y, s + f x y, c)) := by
  have := cover_adj u v f hf hf0 x y hxy s c
  rwa [ite_eq_right h, add_zero] at this

include huv in
/-- The cover is connected when the signing is `0` at `u` and not identically `0`. -/
theorem cover_connected (hfu : ∀ y, f u y = 0)
    (h1 : ∃ x y, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ f x y = 1) :
    (coverInst u v f hf hf0).H.Connected := by
  let H := (coverInst u v f hf hf0).H
  let e := nodeEquiv m
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have s0 : ∀ x c, H.Reachable (e (u, 0, c)) (e (x, 0, c)) := by
    intro x c
    by_cases hx : u = x
    · subst hx; exact SimpleGraph.Reachable.refl _
    · have := cover_adj' u v f hf hf0 u x hx 0 c (fun h => h01 h.1)
      rw [hfu, add_zero] at this
      exact this.reachable
  have s1 : ∀ x c, x ≠ v → H.Reachable (e (u, 1, c)) (e (x, 1, c)) := by
    intro x c hxv
    by_cases hx : u = x
    · subst hx; exact SimpleGraph.Reachable.refl _
    · have := cover_adj' u v f hf hf0 u x hx 1 c (by
        rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
        · exact hxv h
        · exact huv h)
      rw [hfu, add_zero] at this
      exact this.reachable
  have cross : ∀ x y c, x ≠ y → f x y = 1 → y ≠ v →
      H.Reachable (e (u, 0, c)) (e (u, 1, c)) := by
    intro x y c hxy hfxy hy
    have := cover_adj' u v f hf hf0 x y hxy 0 c (fun h => h01 h.1)
    rw [hfxy, zero_add] at this
    exact ((s0 x c).trans this.reachable).trans (s1 y c hy).symm
  have hu1 : ∀ c, H.Reachable (e (u, 0, c)) (e (u, 1, c)) := by
    intro c
    obtain ⟨x, y, -, -, hxy, hfxy⟩ := h1
    by_cases hy : y = v
    · exact cross y x c hxy.symm (by rw [hf]; exact hfxy) (fun h => hxy (h.trans hy.symm))
    · exact cross x y c hxy hfxy hy
  have hne : ∀ x s c, x ≠ v → H.Reachable (e (u, 0, c)) (e (x, s, c)) := by
    intro x s c hx
    rcases hz s with rfl | rfl
    · exact s0 x c
    · exact (hu1 c).trans (s1 x c hx)
  obtain ⟨a, hau, hav⟩ : ∃ a : Fin (m + 2), a ≠ u ∧ a ≠ v := by
    obtain ⟨x, y, hx, hy, hxy, -⟩ := h1
    by_cases h : x = v
    · exact ⟨y, hy, fun hh => hxy (h.trans hh.symm)⟩
    · exact ⟨x, hx, h⟩
  have copy : ∀ x s c, H.Reachable (e (u, 0, c)) (e (x, s, c)) := by
    intro x s c
    by_cases hx : x = v
    · have := cover_adj' u v f hf hf0 x a (fun h => hav (h.symm.trans hx)) s c (by
        rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
        · exact hav h
        · exact hau h)
      exact (hne a _ c hav).trans this.symm.reachable
    · exact hne x s c hx
  have swap : H.Reachable (e (u, 0, 0)) (e (u, 0, 1)) := by
    have := cover_adj u v f hf hf0 u v huv 1 0
    rw [ite_eq_left ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, zero_add] at this
    exact ((copy u 1 0).trans this.reachable).trans (copy v _ 1).symm
  have all : ∀ b, H.Reachable (e (u, 0, 0)) (e b) := by
    rintro ⟨x, s, c⟩
    rcases hz c with rfl | rfl
    · exact copy x s 0
    · exact swap.trans (copy x s 1)
  have : Nonempty (Fin (coverInst u v f hf hf0).n) := ⟨e (0, 0, 0)⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := e.surjective a
  obtain ⟨b', rfl⟩ := e.surjective b
  exact (all a').symm.trans (all b')

/-- The cover is an instance of the variant. -/
theorem cover_ok (hc : (coverInst u v f hf hf0).H.Connected) :
    parts_known_n.instanceOk axes_known_n (coverInst u v f hf hf0) := by
  refine ⟨le_rfl, trivial, fun i => Nat.zero_lt_one, ⟨le_rfl, le_rfl, fun h => ?_⟩, trivial, hc,
    fun _ => hc, fun _ a b hab => hab.symm, le_rfl, ?_⟩
  · exact absurd h (by decide)
  · exact ⟨by exact (inferInstance : Countable (Fin (4 * m + 8))), rfl,
      LabelSpaceOk.of_zero _ _ rfl⟩

end Cover

/-! ### the solo run -/

/-- The view of a lone agent in a sheet. -/
def soloSnap (p : GraphAgentProgram) (l : p.Mem (m + 1)) :
    AgentSnap (Fin p.agents) (p.Mem (m + 1)) (Fin (m + 1)) ℕ ℕ where
  entry := l.mem.entry
  degree := m + 1
  arrival := fun q => q.rev
  own := l
  others := fun _ => none
  board := 0
  extra := 1

/-- The state and memory of the solo run: the run of a lone agent whose view is always that of the
clique with cyclic ports ([Pattanayak2026Rendezvous] §2, solo sequence). -/
def solo (p : GraphAgentProgram) (m : ℕ) : ℕ → Fin p.states × p.Mem (m + 1)
  | 0 => (p.init, ⟨(p.initLight (m + 1)).mem, none, (p.initLight (m + 1)).reg⟩)
  | t + 1 => let o := p.computeFixed (m + 1) (solo p m t).1 (soloSnap p (solo p m t).2)
             (o.1, o.2.1)

/-- The action of the solo run in round `t`. -/
def soloAct (p : GraphAgentProgram) (m t : ℕ) : AgentAct (Fin (m + 1)) :=
  (p.computeFixed (m + 1) (solo p m t).1 (soloSnap p (solo p m t).2)).2.2

/-- The node of the clique reached by the actions `a`. -/
def base (a : ℕ → AgentAct (Fin (m + 1))) : ℕ → Fin (m + 2)
  | 0 => 0
  | t + 1 => match a t with
    | .leave p => base a t + p.succ
    | _ => base a t

/-- The sheet reached by the actions `a`, a linear function of the signing. -/
noncomputable def sheet (a : ℕ → AgentAct (Fin (m + 1))) (u : Fin (m + 2)) :
    ℕ → ((Free u → ZMod 2) →ₗ[ZMod 2] ZMod 2)
  | 0 => 0
  | t + 1 => match a t with
    | .leave p => sheet a u t + sg u (base a t) (base a t + p.succ)
    | _ => sheet a u t

/-- The actions `a` traverse the clique edge `e` in round `t`. -/
def Takes (a : ℕ → AgentAct (Fin (m + 1))) (t : ℕ) (e : Sym2 (Fin (m + 2))) : Prop :=
  ∃ p, a t = .leave p ∧ s(base a t, base a t + p.succ) = e

/-- **Hidden edge** ([Pattanayak2026Rendezvous] Lemma 3.1, p. 10): fewer than `C(m+2,2) ·
C(m+1,2)` rounds admit an edge `{u, v}` and a signing that is not zero such that the walk is in
sheet `0` whenever it takes `{u, v}`. Some edge is taken fewer than `C(m+1,2)` times, and each
time gives one linear equation over `ZMod 2`. -/
theorem hidden_edge (a : ℕ → AgentAct (Fin (m + 1))) (T : ℕ)
    (hT : T < (m + 2).choose 2 * (m + 1).choose 2) :
    ∃ (u v : Fin (m + 2)) (_ : u ≠ v) (τ : Free u → ZMod 2), τ ≠ 0 ∧
      ∀ t < T, Takes a t s(u, v) → sheet a u t τ = 0 := by
  classical
  let E := {e : Sym2 (Fin (m + 2)) // ¬ e.IsDiag}
  have hE : Fintype.card E = (m + 2).choose 2 := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  obtain ⟨⟨e, he⟩, hlt⟩ : ∃ e : E, ((range T).filter fun t => Takes a t e.1).card <
      (m + 1).choose 2 := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h1 : (m + 2).choose 2 * (m + 1).choose 2 ≤
        ∑ e : E, ((range T).filter fun t => Takes a t e.1).card := by
      calc _ = ∑ _e : E, (m + 1).choose 2 := by rw [sum_const, card_univ, hE, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun e _ => hcon e
    have h2 : ∑ e : E, ((range T).filter fun t => Takes a t e.1).card ≤ T := by
      rw [← Finset.card_biUnion]
      · refine (Finset.card_le_card (t := range T) ?_).trans (by rw [card_range])
        intro t ht
        obtain ⟨e, -, h⟩ := mem_biUnion.1 ht
        exact (mem_filter.1 h).1
      · intro e _ e' _ hee
        refine Finset.disjoint_filter.2 fun t _ h h' => hee (Subtype.ext ?_)
        obtain ⟨p, hp, h1⟩ := h
        obtain ⟨p', hp', h2⟩ := h'
        rw [hp] at hp'
        obtain rfl : p = p' := by injection hp'
        exact h1.symm.trans h2
    omega
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := fun h => he (by rw [Sym2.mk_isDiag_iff]; exact h)
    let B := (range T).filter fun t => Takes a t s(u, v)
    let L : (Free u → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2) := LinearMap.pi fun t => sheet a u t.1
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hker : LinearMap.ker L ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Module.finrank_pi, free_card, Fintype.card_coe]
      exact hlt
    obtain ⟨τ, hτ, hne⟩ := (Submodule.ne_bot_iff _).1 hker
    refine ⟨u, v, huv, τ, hne, fun t ht htk => ?_⟩
    exact congrFun (LinearMap.mem_ker.1 hτ) ⟨t, mem_filter.2 ⟨mem_range.2 ht, htk⟩⟩

/-! ### the run in the cover -/

section Run
variable (u v : Fin (m + 2)) (f : Fin (m + 2) → Fin (m + 2) → ZMod 2)
    (hf : ∀ x y, f x y = f y x) (hf0 : ∀ x y, IsUV u v x y → f x y = 0)

/-- At every node of the cover a lone agent has the view of the clique. -/
theorem look_cover (p : GraphAgentProgram) (h : p.agents = 1)
    (c : Fin p.agents → Fin (4 * m + 8) × p.Mem (m + 1)) (i : Fin p.agents) :
    (graphAgentSystem (coverInst u v f hf hf0) p).look ⟨fun _ => 0, ()⟩ c i =
      soloSnap p (c i).2 := by
  have hsub := StopImpossible.fin_subsingleton_of_one h
  unfold graphAgentSystem labelledAgentSystem
  simp only [soloSnap]
  congr 1
  · funext q
    exact ite_eq_left (show q.val < m + 1 from q.isLt)
  · funext a
    simp [Subsingleton.elim a i]
    rfl
  · rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext a
    simp [Subsingleton.elim a i]

/-- As long as the solo run is in sheet `0` whenever it takes the hidden edge, the run in the
cover is the solo run and stays in copy `0`. -/
theorem run_cover (p : GraphAgentProgram) (h : p.agents = 1) (τ : Free u → ZMod 2)
    (hfτ : ∀ x y, f x y = sg u x y τ) (T : ℕ)
    (hT : ∀ t < T, Takes (soloAct p m) t s(u, v) → sheet (soloAct p m) u t τ = 0) (t : ℕ)
    (ht : t ≤ T) (i : Fin p.agents) :
    let c := graphAgentRun (coverInst u v f hf hf0) p
      (parts_known_n.initialConf (coverInst u v f hf hf0) p h) t
    (c i).2 = (solo p m t).1 ∧ (c i).1.2 = (solo p m t).2 ∧
      (c i).1.1 = nodeEquiv m (base (soloAct p m) t, sheet (soloAct p m) u t τ, 0) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    set c := graphAgentRun (coverInst u v f hf hf0) p
      (parts_known_n.initialConf (coverInst u v f hf hf0) p h) t with hc
    have hi : i ∈ (Set.univ : Set (Fin p.agents)) := Set.mem_univ i
    have hlook := look_cover u v f hf hf0 p h (fun j => (c j).1) i
    have hcomp : p.computeFixed (m + 1) (c i).2
        ((graphAgentSystem (coverInst u v f hf hf0) p).look ⟨fun _ => 0, ()⟩
          (fun j => (c j).1) i) =
        p.computeFixed (m + 1) (solo p m t).1 (soloSnap p (solo p m t).2) := by
      rw [hlook, h1]
      exact congrArg (fun l => p.computeFixed (m + 1) (solo p m t).1 (soloSnap p l)) h2
    refine ⟨?_, ?_, ?_⟩
    · exact (Common.step_active _ _ _ _ _ hi).trans (congrArg (fun o => o.1) hcomp)
    · exact (Common.step_active_light _ _ _ _ _ hi).trans (congrArg (fun o => o.2.1) hcomp)
    · refine (Common.step_active_position _ _ _ _ _ hi).trans ?_
      refine (congrArg (fun o => (graphAgentSystem (coverInst u v f hf hf0) p).move
        ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i o.2.2) hcomp).trans ?_
      change (graphAgentSystem (coverInst u v f hf hf0) p).move ⟨fun _ => 0, ()⟩
        (fun j => (c j).1) i (soloAct p m t) = _
      cases ha : soloAct p m t with
      | stay => simp only [base, sheet, ha]; exact h3
      | terminate => simp only [base, sheet, ha]; exact h3
      | leave q =>
        simp only [base, sheet, ha]
        refine (ite_eq_left (show q.val < m + 1 from q.isLt)).trans ?_
        change nodeEquiv m (cnbr u v f ((nodeEquiv m).symm (c i).1.1) q) = _
        rw [h3, Equiv.symm_apply_apply]
        have hh : ¬ (sheet (soloAct p m) u t τ = 1 ∧
            IsUV u v (base (soloAct p m) t) (base (soloAct p m) t + q.succ)) := by
          rintro ⟨hs, hU⟩
          have h0 := hT t (by omega) ⟨q, ha, by
            rcases hU with ⟨a, b⟩ | ⟨a, b⟩
            · rw [b, a]
            · rw [b, a]; exact Sym2.eq_swap⟩
          rw [h0] at hs
          exact absurd hs (by decide)
        simp only [cnbr, ite_eq_right hh, add_zero, hfτ, LinearMap.add_apply]

end Run

/-- **The lower bound for one program**: some connected graph on `4 m + 8` nodes is not covered
by round `C(m+2, 2) C(m+1, 2) - 1` of the synchronous run. -/
theorem cover_time (hm : 1 ≤ m) (p : GraphAgentAlgorithm) (h : p.program.agents = 1) :
    ∃ w : GraphAgentInstance, w.n = 4 * m + 8 ∧ w.team = 1 ∧
      parts_known_n.instanceOk axes_known_n w ∧
      ∀ (hw : p.program.agents = w.team) (T : ℕ),
        parts_known_n.EpochTimeBound axes_known_n p w hw T →
          (m + 2).choose 2 * (m + 1).choose 2 ≤ T := by
  obtain ⟨u, v, huv, τ, hτ, hhid⟩ := hidden_edge (soloAct p.program m)
    ((m + 2).choose 2 * (m + 1).choose 2 - 1) (by
      have h1 : 0 < (m + 2).choose 2 := Nat.choose_pos (by omega)
      have h2 : 0 < (m + 1).choose 2 := Nat.choose_pos (by omega)
      have := Nat.mul_pos h1 h2
      omega)
  let f : Fin (m + 2) → Fin (m + 2) → ZMod 2 := fun x y => sg u x y τ
  have hf : ∀ x y, f x y = f y x := fun x y => by simp only [f, sg_symm u x y]
  have hf0 : ∀ x y, IsUV u v x y → f x y = 0 := fun x y hxy => by
    simp only [f, hxy.sg, LinearMap.zero_apply]
  let w := coverInst u v f hf hf0
  have hc : w.H.Connected := cover_connected u v huv f hf hf0
    (fun y => by simp only [f, sg_left, LinearMap.zero_apply]) (exists_sg_one u τ hτ)
  refine ⟨w, rfl, rfl, cover_ok u v f hf hf0 hc, fun hw T hTb => ?_⟩
  by_contra hcon
  let x := graphAgentExecution w p.program (parts_known_n.initialConf w p.program hw)
  let e : GraphAgentExecution p w := x.toRelaxed
  have hf' : ∀ t i, e.FollowsStep t i := fun t i => congrFun (x.step_eq t) i
  have hfair : parts_known_n.timing.predicate e.sched := fun a t => ⟨t, le_rfl, Set.mem_univ _⟩
  have hok : parts_known_n.execOk axes_known_n w hw e :=
    ⟨Assumptions.Model.Faults.StrongByzantine.execOk_of_follows _ _ hw e hf', fun _ _ _ => rfl,
      fun hs => absurd hs (by decide), fun hs => absurd hs (by decide)⟩
  have hne : Nonempty (Fin p.program.agents) := ⟨⟨0, by omega⟩⟩
  have hep : EpochsBy e.sched T T := (epochsBy_fsync _ (fun _ => rfl) T T).2 le_rfl
  obtain ⟨r, hr, hcov, -⟩ : ∃ r ≤ T, Problems.CoversBy
      (fun t => (e.conf t ⟨0, by omega⟩).1.1) r ∧ Problems.HaltsAt
      (fun t => (e.conf t ⟨0, by omega⟩).1.1) r := hTb e hfair rfl hok T hep
  obtain ⟨t, ht, hv⟩ := hcov (nodeEquiv m (0, 0, 1))
  have hrun := (run_cover u v f hf hf0 p.program h τ (fun _ _ => rfl) _ hhid t (by omega)
    ⟨0, by omega⟩).2.2
  have := (nodeEquiv m).injective (hrun.symm.trans hv)
  have h3 : (0 : ZMod 2) = 1 := congrArg (fun a => a.2.2) this
  exact absurd h3 (by decide)

/-- `(4 m + 8)⁴ ≤ 16384 · C(m+2,2) · C(m+1,2)` for `m ≥ 2`. -/
theorem choose_arith (m : ℕ) (hm : 2 ≤ m) :
    (4 * m + 8) ^ 4 ≤ 16384 * ((m + 2).choose 2 * (m + 1).choose 2) := by
  have h1 : m * m ≤ 2 * (m + 2).choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : m * m ≤ 2 * (m + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc (4 * m + 8) ^ 4 ≤ (8 * m) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 4096 * ((m * m) * (m * m)) := by ring
    _ ≤ 4096 * ((2 * (m + 2).choose 2) * (2 * (m + 1).choose 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = _ := by ring

/-- **[Pattanayak2026Rendezvous] Corollary 3.6, p. 14**, asymptotic form: exploration with stop
takes `Ω(n⁴)` time in the worst case, even when `n` is known and the memory is unbounded. The
witnesses have exactly `N` nodes, for `N = 4 (N₀ + 4)`. -/
theorem obligation_lb_Pattanayak2026Rendezvous_known_n_1 :
    Claims.exploration.obligation_lb_Pattanayak2026Rendezvous_known_n_1_at_model := by
  classical
  intro alg hsol
  -- an algorithm that solves its instances has a team of one agent
  have hteam : ∀ N, (alg.1 N).1.program.agents = 1 := by
    have h3 : (alg.1 3).1.program.agents = 1 := by
      have hk := (alg.1 3).1.program.hagents
      have := hsol (StopImpossible.cycInst 0 _ hk, 3)
        ⟨le_rfl, rfl, StopImpossible.cycInst_ok 0 _ hk⟩
      exact this.2.2.1 rfl
    intro N
    exact ((alg.2 N).trans (alg.2 3).symm).trans h3
  refine ⟨16384, by norm_num, fun N₀ => ?_⟩
  obtain ⟨w, hn, hw1, hok, hT⟩ := cover_time (m := N₀ + 2) (by omega)
    (alg.1 (4 * (N₀ + 2) + 8)).1 (hteam _)
  refine ⟨(w, 4 * (N₀ + 2) + 8), ⟨hn.le, hw1.trans (hteam _).symm, hok⟩, ?_, ?_⟩
  · change N₀ ≤ 4 * (N₀ + 2) + 8
    omega
  · by_cases hb : model_known_n.timeBounded alg (w, 4 * (N₀ + 2) + 8)
    · right
      obtain ⟨h, hex⟩ := hb
      have htime : ((N₀ + 2) + 2).choose 2 * ((N₀ + 2) + 1).choose 2 ≤
          model_known_n.time alg (w, 4 * (N₀ + 2) + 8) := by
        change _ ≤ Compose.leastTime (parts_known_n.EpochTimeBound axes_known_n
          (alg.1 (4 * (N₀ + 2) + 8)).1 w)
        unfold Compose.leastTime
        rw [dite_eq_left h, dite_eq_left hex]
        exact hT h _ (Nat.find_spec hex)
      change (4 * (N₀ + 2) + 8) ^ 4 ≤ _
      have := choose_arith (N₀ + 2) (by omega)
      omega
    · exact Or.inl hb

/-- The lower bound is not vacuous. -/
theorem obligation_lb_Pattanayak2026Rendezvous_known_n_1_nonvacuous :
    ∃ alg : model_known_n.Algo, (∃ w, model_known_n.admits alg w) ∧
      ∀ w, model_known_n.admits alg w → model_known_n.Solves alg w ∧
        model_known_n.timeBounded alg w :=
  ⟨rowFamily, ⟨(StopImpossible.cycInst 0 1 le_rfl, 3), le_rfl, rfl,
    StopImpossible.cycInst_ok 0 1 le_rfl⟩, rowFamily_solves⟩

end Lower

end MobilityMatters.Survey.Exploration.RowsKnownN.Part2
