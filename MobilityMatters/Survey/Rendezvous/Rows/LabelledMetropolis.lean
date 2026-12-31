module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import MobilityMatters.Survey.Rendezvous.Rows.UTSTransport

@[expose] public section

/-!
# Rows of the lazy Metropolis walk that meet every moving target (hub task #6150)

The table behind the upper bound `O(n^4 log n + n^2 log λ)` of [Pattanayak2026Rendezvous].

| Source | Lean name | Status |
|---|---|---|
| [Pattanayak2026Rendezvous] §5.1, Algorithm 1 and Lemma 5.2: the transition and its probabilities `1/(2 max(d, d'))` | `act`, `card_step`, `kern_lazy`, `kern_edge` | PROVED |
| Lemma 5.1, in the form of a spectral gap `1/(24 n²)` with one killed node | `sq_le_energy` | PROVED |
| Lemma 5.6 ([Oliveira and Peres]), with our own proof and constant | `avoid_sq`, `avoid_le` | PROVED |
| Lemma 5.11: rows of one stage by a union bound; here for frames without inserted explorations | `exists_rows` | PROVED |
| the rows of all labels, in the increasing order of the labels | `exists_table` | PROVED |

**Proof of the moving-target bound.** Let `P` be the lazy symmetric transition matrix. A function
`u` that vanishes at a node has `⟨u, P u⟩ ≤ (1 - ε)|u|²`, `ε = 1/(24 n²)`: along a geodesic to
that node the resistances sum to at most `12 n`. The form is positive semidefinite, so
`2⟨f, P g⟩ ≤ ⟨f, P f⟩ + ⟨g, P g⟩`, and the vector of avoidance probabilities loses a factor
`1 - ε` of its square sum in every step, wherever the target moves.

The probabilities are counted: an entry sequence is an element of a finite type, and
`card_miss` identifies the number of sequences that miss a target with the avoidance
probability. The label `0` is virtual: its rows stay forever, so hitting it is hitting a fixed
node.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.Metropolis

section kernel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A symmetric transition matrix that stays with probability at least one half. -/
structure LazyKernel (P : V → V → ℝ) : Prop where
  symm : ∀ a b, P a b = P b a
  nonneg : ∀ a b, 0 ≤ P a b
  sum_one : ∀ a, ∑ b, P a b = 1
  lazy : ∀ a, 1 / 2 ≤ P a a

/-- The energy of a function on the nodes, over ordered pairs. -/
def energy (P : V → V → ℝ) (u : V → ℝ) : ℝ := ∑ a, ∑ b, P a b * (u a - u b) ^ 2

/-- The bilinear form of the transition matrix. -/
def form (P : V → V → ℝ) (u v : V → ℝ) : ℝ := ∑ a, ∑ b, P a b * (u a * v b)

omit [DecidableEq V] in
/-- Summing `f a` against the rows of the matrix gives the sum of `f`. -/
theorem sum_left {P : V → V → ℝ} (hP : LazyKernel P) (f : V → ℝ) :
    ∑ a, ∑ b, P a b * f a = ∑ a, f a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, hP.sum_one, one_mul]

omit [DecidableEq V] in
/-- Summing `f b` against the columns of the matrix gives the sum of `f`. -/
theorem sum_right {P : V → V → ℝ} (hP : LazyKernel P) (f : V → ℝ) :
    ∑ a, ∑ b, P a b * f b = ∑ a, f a := by
  rw [Finset.sum_comm, ← sum_left hP f]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hP.symm]

omit [DecidableEq V] in
/-- The energy is twice the square sum minus twice the form. -/
theorem energy_eq {P : V → V → ℝ} (hP : LazyKernel P) (u : V → ℝ) :
    energy P u = 2 * ∑ a, u a ^ 2 - 2 * form P u u := by
  have h1 := sum_left hP (fun a => u a ^ 2)
  have h2 := sum_right hP (fun a => u a ^ 2)
  have : energy P u = (∑ a, ∑ b, P a b * u a ^ 2) + (∑ a, ∑ b, P a b * u b ^ 2)
      - 2 * form P u u := by
    unfold energy form
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [this, h1, h2]; ring

/-- A lazy symmetric walk has a nonnegative form. -/
theorem form_nonneg {P : V → V → ℝ} (hP : LazyKernel P) (u : V → ℝ) : 0 ≤ form P u u := by
  have h1 := sum_left hP (fun a => u a ^ 2)
  have h2 := sum_right hP (fun a => u a ^ 2)
  have hd : ∑ a, ∑ b, (if a = b then 2 * P a a * u a ^ 2 else 0) = ∑ a, 2 * P a a * u a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]; simp
  have hge : ∑ a, u a ^ 2 ≤ ∑ a, 2 * P a a * u a ^ 2 :=
    Finset.sum_le_sum fun a _ => by nlinarith [hP.lazy a, sq_nonneg (u a)]
  have key : (∑ a, ∑ b, (if a = b then 2 * P a a * u a ^ 2 else 0))
      - (1 / 2) * (∑ a, ∑ b, P a b * u a ^ 2) - (1 / 2) * (∑ a, ∑ b, P a b * u b ^ 2)
      ≤ form P u u := by
    unfold form
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with h
    · subst h; nlinarith
    · nlinarith [mul_nonneg (hP.nonneg a b) (sq_nonneg (u a + u b))]
  rw [hd, h1, h2] at key
  linarith

omit [DecidableEq V] in
/-- The form is symmetric. -/
theorem form_comm {P : V → V → ℝ} (hP : LazyKernel P) (u v : V → ℝ) :
    form P u v = form P v u := by
  unfold form
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hP.symm]; ring

/-- Young's inequality for the positive semidefinite form. -/
theorem two_form_le {P : V → V → ℝ} (hP : LazyKernel P) (u v : V → ℝ) :
    2 * form P u v ≤ form P u u + form P v v := by
  have h := form_nonneg hP (fun a => u a - v a)
  have e : form P (fun a => u a - v a) (fun a => u a - v a) =
      form P u u - form P u v - form P v u + form P v v := by
    unfold form
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, form_comm hP v u] at h
  linarith

/-- The probability that the walk from `x` avoids the moving target `y 0, …, y T`. -/
def avoid (P : V → V → ℝ) : ℕ → (ℕ → V) → V → ℝ
  | 0, y, x => if x = y 0 then 0 else 1
  | T + 1, y, x => if x = y 0 then 0 else ∑ b, P x b * avoid P T (fun t => y (t + 1)) b

/-- The walk does not avoid a target at its own node. -/
theorem avoid_target (P : V → V → ℝ) (T : ℕ) (y : ℕ → V) : avoid P T y (y 0) = 0 := by
  cases T <;> simp [avoid]

/-- **A moving target is not avoided for long**: if every function that vanishes somewhere has
form at most `(1 - ε)` times its square sum, the avoidance probabilities have square sum at most
`(1 - ε)^T n`. -/
theorem avoid_sq {P : V → V → ℝ} (hP : LazyKernel P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hgap : ∀ (u : V → ℝ) (y : V), u y = 0 → form P u u ≤ (1 - ε) * ∑ a, u a ^ 2) (T : ℕ) :
    ∀ y : ℕ → V, ∑ x, avoid P T y x ^ 2 ≤ (1 - ε) ^ T * Fintype.card V := by
  induction T with
  | zero =>
    intro y
    rw [pow_zero, one_mul, ← Finset.card_univ, ← nsmul_one (Finset.card _), ← Finset.sum_const]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold avoid; split_ifs <;> norm_num
  | succ T ih =>
    intro y
    set g := avoid P T (fun t => y (t + 1)) with hg
    set f := avoid P (T + 1) y with hf
    have hfg : ∑ x, f x ^ 2 = form P f g := by
      unfold form
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = y 0
      · have : f x = 0 := by rw [hx]; exact avoid_target P _ y
        simp [this]
      · have : f x = ∑ b, P x b * g b := by rw [hf, avoid, ite_eq_right hx]
        rw [sq]; nth_rewrite 2 [this]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    have a1 := two_form_le hP f g
    have a2 := hgap f (y 0) (avoid_target P _ y)
    have a3 := hgap g (y 1) (avoid_target P T (fun t => y (t + 1)))
    have a4 := ih (fun t => y (t + 1))
    have hs : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : ∑ x, f x ^ 2 ≤ (1 - ε) * ∑ x, g x ^ 2 := by nlinarith
    calc _ ≤ (1 - ε) * ∑ x, g x ^ 2 := hle
      _ ≤ (1 - ε) * ((1 - ε) ^ T * Fintype.card V) :=
        mul_le_mul_of_nonneg_left a4 (by linarith)
      _ = _ := by ring

/-- Avoidance probabilities are nonnegative. -/
theorem avoid_nonneg {P : V → V → ℝ} (hP : LazyKernel P) (T : ℕ) :
    ∀ (y : ℕ → V) (x : V), 0 ≤ avoid P T y x := by
  induction T with
  | zero => intro y x; unfold avoid; split_ifs <;> norm_num
  | succ T ih =>
    intro y x; unfold avoid; split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun b _ => mul_nonneg (hP.nonneg _ _) (ih _ _)

omit [Fintype V] [DecidableEq V] in
/-- A geodesic from `y`, as a sequence of nodes. -/
theorem exists_geodesic {H : SimpleGraph V} (hc : H.Connected) (y : V) (m : ℕ) :
    ∀ x, H.dist x y = m → ∃ v : ℕ → V, v 0 = y ∧ v m = x ∧
      (∀ k < m, H.Adj (v k) (v (k + 1))) ∧ ∀ k ≤ m, H.dist (v k) y = k := by
  induction m with
  | zero =>
    intro x hx
    have : x = y := hc.dist_eq_zero_iff.1 hx
    exact ⟨fun _ => y, rfl, this.symm, fun k hk => absurd hk (by omega),
      fun k hk => by simp; omega⟩
  | succ m ih =>
    intro x hx
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    cases p with
    | nil => simp at hx
    | @cons _ z _ hxz p =>
      have h1 : H.dist z y ≤ m := by
        have := SimpleGraph.dist_le p
        rw [SimpleGraph.Walk.length_cons, hx] at hp; omega
      have h2 : m + 1 ≤ 1 + H.dist z y := by
        rw [← hx, ← SimpleGraph.dist_eq_one_iff_adj.2 hxz]
        exact hc.dist_triangle
      obtain ⟨v, v0, vm, hadj, hd⟩ := ih z (by omega)
      refine ⟨fun k => if k ≤ m then v k else x, by simp [v0], by simp, ?_, ?_⟩
      · intro k hk
        by_cases hkm : k = m
        · subst hkm; simp [vm]; exact hxz.symm
        · have : k + 1 ≤ m := by omega
          simp only [show k ≤ m by omega, this, ite_true]
          exact hadj k (by omega)
      · intro k hk
        by_cases hkm : k ≤ m
        · simp [hkm, hd k hkm]
        · have : k = m + 1 := by omega
          subst this; simpa using hx

omit [DecidableEq V] in
/-- The degrees along a geodesic sum to at most `3 n`. -/
theorem geodesic_degrees {H : SimpleGraph V} [DecidableRel H.Adj] (hc : H.Connected) (y : V)
    (m : ℕ) (v : ℕ → V) (hd : ∀ k ≤ m, H.dist (v k) y = k) :
    ∑ k ∈ Finset.range (m + 1), H.degree (v k) ≤ 3 * Fintype.card V := by
  have h1 : ∀ k, H.degree (v k) = ∑ w, if H.Adj (v k) w then 1 else 0 := by
    intro k
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have : ∀ w, (∑ k ∈ Finset.range (m + 1), if H.Adj (v k) w then 1 else 0) ≤ 3 := by
    intro w
    rw [← Finset.card_filter]
    have hsub : (Finset.range (m + 1)).filter (fun k => H.Adj (v k) w) ⊆
        Finset.Icc (H.dist w y - 1) (H.dist w y + 1) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have e := hd k (by omega)
      have t1 : H.dist (v k) y ≤ H.dist (v k) w + H.dist w y := hc.dist_triangle
      have t2 : H.dist w y ≤ H.dist w (v k) + H.dist (v k) y := hc.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hk.2] at t1
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hk.2.symm] at t2
      rw [Finset.mem_Icc]; omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Icc]; omega
  calc _ ≤ ∑ _w : V, 3 := Finset.sum_le_sum fun w _ => this w
    _ = _ := by simp [mul_comm]

/-- **The spectral gap with a killed node**: if every edge `ab` has transition probability at
least `1 / (2 (deg a + deg b))`, a function that vanishes somewhere has square sum at most
`12 n²` times its energy (resistances along a geodesic). -/
theorem sq_le_energy {P : V → V → ℝ} (hP : LazyKernel P) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hc : H.Connected)
    (hw : ∀ a b, H.Adj a b → 1 ≤ P a b * (2 * ((H.degree a : ℝ) + H.degree b)))
    (u : V → ℝ) (y : V) (hy : u y = 0) :
    ∑ x, u x ^ 2 ≤ 12 * (Fintype.card V : ℝ) ^ 2 * energy P u := by
  have hE0 : 0 ≤ energy P u := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hP.nonneg _ _) (sq_nonneg _)
  have point : ∀ x, u x ^ 2 ≤ 12 * (Fintype.card V : ℝ) * energy P u := by
    intro x
    obtain ⟨v, v0, vm, hadj, hd⟩ := exists_geodesic hc y (H.dist x y) x rfl
    set m := H.dist x y
    have htel : u x = ∑ k ∈ Finset.range m, (u (v (k + 1)) - u (v k)) := by
      rw [Finset.sum_range_sub (fun k => u (v k)), v0, vm, hy, sub_zero]
    set r : ℕ → ℝ := fun k => 2 * ((H.degree (v k) : ℝ) + H.degree (v (k + 1)))
    have hpos : ∀ k ∈ Finset.range m, 0 < P (v k) (v (k + 1)) := by
      intro k hk
      have := hw _ _ (hadj k (Finset.mem_range.1 hk))
      rcases (hP.nonneg (v k) (v (k + 1))).eq_or_lt with h | h
      · rw [← h] at this; norm_num at this
      · exact h
    have hcs : (∑ k ∈ Finset.range m, (u (v (k + 1)) - u (v k))) ^ 2 ≤
        (∑ k ∈ Finset.range m, r k) *
          ∑ k ∈ Finset.range m, P (v k) (v (k + 1)) * (u (v k) - u (v (k + 1))) ^ 2 := by
      have h1 : (∑ k ∈ Finset.range m, (u (v (k + 1)) - u (v k))) ^ 2 ≤
          (∑ k ∈ Finset.range m, 1 / P (v k) (v (k + 1))) *
            ∑ k ∈ Finset.range m, P (v k) (v (k + 1)) * (u (v k) - u (v (k + 1))) ^ 2 := by
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k hk => ?_) (fun k hk => ?_)
          (fun k hk => ?_)
        · exact (one_div_pos.2 (hpos k hk)).le
        · exact mul_nonneg (hpos k hk).le (sq_nonneg _)
        · have := (hpos k hk).ne'
          refine le_of_eq ?_
          field_simp; ring
      refine h1.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k hk => ?_)
        (Finset.sum_nonneg fun k hk => mul_nonneg (hpos k hk).le (sq_nonneg _)))
      rw [div_le_iff₀ (hpos k hk), mul_comm]
      exact hw _ _ (hadj k (Finset.mem_range.1 hk))
    have hr : ∑ k ∈ Finset.range m, r k ≤ 12 * (Fintype.card V : ℝ) := by
      have hD : (∑ k ∈ Finset.range (m + 1), (H.degree (v k) : ℝ)) ≤ 3 * Fintype.card V := by
        exact_mod_cast geodesic_degrees hc y m v hd
      have h1 : ∑ k ∈ Finset.range m, (H.degree (v k) : ℝ) ≤
          ∑ k ∈ Finset.range (m + 1), (H.degree (v k) : ℝ) := by
        rw [Finset.sum_range_succ]; linarith [Nat.cast_nonneg (α := ℝ) (H.degree (v m))]
      have h2 : ∑ k ∈ Finset.range m, (H.degree (v (k + 1)) : ℝ) ≤
          ∑ k ∈ Finset.range (m + 1), (H.degree (v k) : ℝ) := by
        rw [Finset.sum_range_succ']; linarith [Nat.cast_nonneg (α := ℝ) (H.degree (v 0))]
      have : ∑ k ∈ Finset.range m, r k = 2 * (∑ k ∈ Finset.range m, (H.degree (v k) : ℝ) +
          ∑ k ∈ Finset.range m, (H.degree (v (k + 1)) : ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
      linarith
    have hE : ∑ k ∈ Finset.range m, P (v k) (v (k + 1)) * (u (v k) - u (v (k + 1))) ^ 2 ≤
        energy P u := by
      unfold energy
      rw [← Finset.sum_product']
      have hinj : Set.InjOn (fun k => (v k, v (k + 1))) (Finset.range m : Set ℕ) := by
        intro a ha b hb hab
        have h1 := hd a (by simp at ha; omega)
        have h2 := hd b (by simp at hb; omega)
        have : v a = v b := congrArg Prod.fst hab
        rw [this] at h1; omega
      rw [← Finset.sum_image (f := fun q : V × V => P q.1 q.2 * (u q.1 - u q.2) ^ 2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun q _ => Finset.mem_univ q)
        fun q _ _ => mul_nonneg (hP.nonneg _ _) (sq_nonneg _)
    rw [htel]
    refine hcs.trans (mul_le_mul hr hE (Finset.sum_nonneg fun k hk =>
      mul_nonneg (hpos k hk).le (sq_nonneg _)) (by positivity))
  calc ∑ x, u x ^ 2 ≤ ∑ _x : V, 12 * (Fintype.card V : ℝ) * energy P u :=
        Finset.sum_le_sum fun x _ => point x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **The avoidance bound**: under the edge bound of `sq_le_energy`, the walk avoids a moving
target for `T` steps with probability `p`, `p² ≤ (1 - 1/(24 n²))^T n`. -/
theorem avoid_le {P : V → V → ℝ} (hP : LazyKernel P) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hc : H.Connected)
    (hw : ∀ a b, H.Adj a b → 1 ≤ P a b * (2 * ((H.degree a : ℝ) + H.degree b)))
    (T : ℕ) (y : ℕ → V) (x : V) :
    avoid P T y x ^ 2 ≤ (1 - 1 / (24 * (Fintype.card V : ℝ) ^ 2)) ^ T * Fintype.card V := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hn2 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := one_le_pow₀ hn
  refine le_trans (Finset.single_le_sum (f := fun x => avoid P T y x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ x)) (avoid_sq hP (by positivity) ?_ ?_ T y)
  · rw [div_le_one (by positivity)]; linarith
  · intro u y hy
    have h1 := sq_le_energy hP hc hw u y hy
    rw [energy_eq hP] at h1
    have : (1 - 1 / (24 * (Fintype.card V : ℝ) ^ 2)) * ∑ a, u a ^ 2 =
        ∑ a, u a ^ 2 - (∑ a, u a ^ 2) / (24 * (Fintype.card V : ℝ) ^ 2) := by ring
    rw [this, le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith

end kernel

section counting

variable {V R : Type*}

/-- The nodes of the walk that reads the entries `σ 0, σ 1, …`. -/
def run (step : R → V → V) (σ : ℕ → R) (x : V) : ℕ → V
  | 0 => x
  | t + 1 => step (σ t) (run step σ x t)

/-- The walk after its first step. -/
theorem run_left (step : R → V → V) (σ : ℕ → R) (x : V) (t : ℕ) :
    run step σ x (t + 1) = run step (fun s => σ (s + 1)) (step (σ 0) x) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih]; rfl

/-- The walk after its first `s` steps. -/
theorem run_add (step : R → V → V) (σ : ℕ → R) (x : V) (s t : ℕ) :
    run step σ x (s + t) = run step (fun j => σ (s + j)) (run step σ x s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, run, ih]; rfl

/-- The walk from `x` with the entries `rs` misses the target `y 0, …, y T`. -/
def Miss (step : R → V → V) : (T : ℕ) → (Fin T → R) → (ℕ → V) → V → Prop
  | 0, _, y, x => x ≠ y 0
  | T + 1, rs, y, x => x ≠ y 0 ∧ Miss step T (Fin.tail rs) (fun t => y (t + 1)) (step (rs 0) x)

/-- A walk that does not miss the target is at the target at some time `t ≤ T`. -/
theorem hit_of_not_miss (step : R → V → V) (T : ℕ) : ∀ (rs : Fin T → R) (y : ℕ → V) (x : V)
    (σ : ℕ → R), (∀ t : Fin T, σ t = rs t) → ¬ Miss step T rs y x →
      ∃ t ≤ T, run step σ x t = y t := by
  induction T with
  | zero =>
    intro rs y x σ _ h
    exact ⟨0, le_rfl, not_not.1 h⟩
  | succ T ih =>
    intro rs y x σ hσ h
    by_cases hx : x = y 0
    · exact ⟨0, Nat.zero_le _, hx⟩
    · have h' : ¬ Miss step T (Fin.tail rs) (fun t => y (t + 1)) (step (rs 0) x) :=
        fun hm => h ⟨hx, hm⟩
      obtain ⟨t, ht, he⟩ := ih (Fin.tail rs) _ _ (fun s => σ (s + 1))
        (fun s => by simpa [Fin.tail] using hσ s.succ) h'
      refine ⟨t + 1, by omega, ?_⟩
      rw [run_left, show σ 0 = rs 0 from hσ 0]; exact he

variable [Fintype V] [DecidableEq V] [Fintype R]

/-- The transition probabilities when the entry is uniform. -/
noncomputable def kern (step : R → V → V) (v w : V) : ℝ :=
  ((Finset.univ.filter fun r => step r v = w).card : ℝ) / Fintype.card R

open Classical in
/-- The number of entry sequences that miss the target is the avoidance probability times the
number of sequences. -/
theorem card_miss [Nonempty R] (step : R → V → V) (T : ℕ) : ∀ (y : ℕ → V) (x : V),
    ((Finset.univ.filter fun rs : Fin T → R => Miss step T rs y x).card : ℝ) =
      (Fintype.card R : ℝ) ^ T * avoid (kern step) T y x := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction T with
  | zero =>
    intro y x
    by_cases hx : x = y 0 <;> simp [Miss, avoid, hx]
  | succ T ih =>
    intro y x
    by_cases hx : x = y 0
    · simp [Miss, avoid, hx]
    · have e1 : ((Finset.univ.filter fun rs : Fin (T + 1) → R => Miss step (T + 1) rs y x).card : ℝ)
          = ∑ r : R, ((Finset.univ.filter fun rs : Fin T → R =>
              Miss step T rs (fun t => y (t + 1)) (step r x)).card : ℝ) := by
        simp_rw [Finset.card_filter]
        push_cast
        rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => R)).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun rs _ => ?_
        simp [Miss, hx, Fin.consEquiv]
      rw [e1, avoid, ite_eq_right hx]
      simp_rw [ih]
      rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun r => step r x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => (Fintype.card R : ℝ) ^ T *
        avoid (kern step) T (fun t => y (t + 1)) b) (fun r hr => by rw [(Finset.mem_filter.1 hr).2]),
        Finset.sum_const, nsmul_eq_mul]
      unfold kern
      field_simp
      ring

/-- The transition probabilities of a node sum to one. -/
theorem kern_sum [Nonempty R] (step : R → V → V) (v : V) : ∑ w, kern step v w = 1 := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold kern
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise
    (fun r _ => Finset.mem_coe.2 (Finset.mem_univ _)), Finset.card_univ, div_self hR]

end counting

section code

/-- One row of random choices: stay or walk, the port, the acceptance threshold. The port and the
threshold are read modulo the degrees. -/
abbrev Row : Type := Bool × ℕ × ℕ

/-- A port-labelled graph on `Fin n`: degrees and neighbours. -/
abbrev Code (n : ℕ) : Type := (Fin n → Fin n) × (Fin n → Fin n → Fin n)

variable {n : ℕ}

/-- The node after the first round of a transition. -/
def mid (c : Code n) (ρ : Row) (v : Fin n) : Fin n :=
  if h : ρ.1 = false ∧ 0 < (c.1 v).val then
    c.2 v ⟨ρ.2.1 % (c.1 v).val, (Nat.mod_lt _ h.2).trans (c.1 v).isLt⟩ else v

/-- **One transition of the lazy Metropolis walk** ([Pattanayak2026Rendezvous], Algorithm 1). -/
def act (c : Code n) (ρ : Row) (v : Fin n) : Fin n :=
  if ρ.2.2 % (c.1 (mid c ρ v)).val < (c.1 v).val then mid c ρ v else v

/-- The code describes the connected simple graph `H`. -/
structure Good (c : Code n) (H : SimpleGraph (Fin n)) : Prop where
  adj : ∀ v w, H.Adj v w ↔ ∃ p : Fin n, p.val < (c.1 v).val ∧ c.2 v p = w
  inj : ∀ v p q, p.val < (c.1 v).val → q.val < (c.1 v).val → c.2 v p = c.2 v q → p = q
  conn : H.Connected

/-- The degree in the graph is the degree in the code. -/
theorem Good.degree {c : Code n} {H : SimpleGraph (Fin n)} (h : Good c H) [DecidableRel H.Adj]
    (v : Fin n) : H.degree v = (c.1 v).val := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : H.neighborFinset v =
      (Finset.univ.filter fun p : Fin n => p.val < (c.1 v).val).image (c.2 v) := by
    ext w; simp [h.adj]
  rw [this, Finset.card_image_of_injOn, Fin.card_filter_val_lt, min_eq_right (c.1 v).isLt.le]
  intro p hp q hq hpq
  exact h.inj v p q (by simpa using hp) (by simpa using hq) hpq

/-- The rows whose port and threshold are below `M`. -/
abbrev RowM (M : ℕ) : Type := Bool × Fin M × Fin M

/-- A bounded row as a row. -/
def toRow {M : ℕ} (r : RowM M) : Row := (r.1, r.2.1.val, r.2.2.val)

/-- One transition with a bounded row. -/
def stepM (c : Code n) (M : ℕ) (r : RowM M) (v : Fin n) : Fin n := act c (toRow r) v

/-- The numbers below `M` whose residue modulo `d` is below `e`. -/
theorem card_mod_lt {M d : ℕ} (hd : 0 < d) (hdvd : d ∣ M) (e : ℕ) :
    (Finset.univ.filter fun p : Fin M => p.val % d < e).card = min e d * (M / d) := by
  have : (Finset.univ.filter fun p : Fin M => p.val % d < e) =
      (Finset.range (min e d)).biUnion
        (fun r => Finset.univ.filter fun p : Fin M => p.val % d = r) := by
    ext p
    have := Nat.mod_lt p.val hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h; exact ⟨_, by omega, rfl⟩
    · rintro ⟨r, hr, he⟩; omega
  rw [this, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun r hr => UTSWalk.card_filter_mod hd hdvd r
      (by rw [Finset.mem_range] at hr; omega)]
    simp
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega

/-- A transition ends at the node of its first round or returns. -/
theorem act_cases (c : Code n) (ρ : Row) (v : Fin n) : act c ρ v = mid c ρ v ∨ act c ρ v = v := by
  unfold act; split_ifs <;> simp

/-- A node with a neighbour has positive degree. -/
theorem Good.pos {c : Code n} {H : SimpleGraph (Fin n)} (h : Good c H) {v w : Fin n}
    (hvw : H.Adj v w) : 0 < (c.1 v).val := by
  obtain ⟨p, hp, _⟩ := (h.adj v w).1 hvw; omega

/-- The first round stays or moves along an edge. -/
theorem Good.mid_adj {c : Code n} {H : SimpleGraph (Fin n)} (h : Good c H) (ρ : Row) (v : Fin n) :
    mid c ρ v = v ∨ H.Adj v (mid c ρ v) := by
  unfold mid; split_ifs with hd
  · exact Or.inr ((h.adj _ _).2 ⟨_, Nat.mod_lt _ hd.2, rfl⟩)
  · exact Or.inl rfl

/-- **The number of rows that move the walk along an edge.** -/
theorem card_step {c : Code n} {H : SimpleGraph (Fin n)} (h : Good c H) {M : ℕ}
    (hM : ∀ v, 0 < (c.1 v).val → (c.1 v).val ∣ M) {v w : Fin n} (hvw : H.Adj v w) :
    (Finset.univ.filter fun r : RowM M => stepM c M r v = w).card =
      (M / (c.1 v).val) * (min (c.1 v).val (c.1 w).val * (M / (c.1 w).val)) := by
  have hv := h.pos hvw
  have hw := h.pos hvw.symm
  obtain ⟨p, hp, hpw⟩ := (h.adj v w).1 hvw
  have : (Finset.univ.filter fun r : RowM M => stepM c M r v = w) =
      ({false} : Finset Bool) ×ˢ ((Finset.univ.filter fun k : Fin M => k.val % (c.1 v).val = p.val)
        ×ˢ (Finset.univ.filter fun a : Fin M => a.val % (c.1 w).val < (c.1 v).val)) := by
    ext ⟨b, k, a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    constructor
    · intro hs
      have hne : act c (toRow (b, k, a)) v ≠ v := by
        intro he; exact hvw.ne (he.symm.trans hs)
      have hm : mid c (toRow (b, k, a)) v = w :=
        ((act_cases c _ v).resolve_right hne).symm.trans hs
      have ha : a.val % (c.1 w).val < (c.1 v).val := by
        by_contra hcon
        apply hne
        unfold act; rw [hm, ite_eq_right]; exact hcon
      have hm' := hm
      unfold mid at hm'
      split_ifs at hm' with hd
      · refine ⟨hd.1, ?_, ha⟩
        exact congrArg Fin.val (h.inj v _ p (Nat.mod_lt _ hd.2) hp (hm'.trans hpw.symm))
      · exact absurd hm' hvw.ne
    · rintro ⟨rfl, hk, ha⟩
      have hm : mid c (toRow (false, k, a)) v = w := by
        unfold mid
        rw [dite_eq_left ⟨rfl, hv⟩, ← hpw]
        exact congrArg (c.2 v) (Fin.ext hk)
      show act c _ v = w
      unfold act; rw [hm]; exact ite_eq_left ha
  rw [this, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
    UTSWalk.card_filter_mod hv (hM v hv) _ hp, card_mod_lt hw (hM w hw)]

/-- **The transition probabilities are a lazy symmetric kernel.** -/
theorem kern_lazy {c : Code n} {H : SimpleGraph (Fin n)} (h : Good c H) {M : ℕ} (hM0 : 0 < M)
    (hM : ∀ v, 0 < (c.1 v).val → (c.1 v).val ∣ M) : LazyKernel (kern (stepM c M)) := by
  have : NeZero M := ⟨hM0.ne'⟩
  have hR : (0 : ℝ) < Fintype.card (RowM M) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun a b => ?_, fun a b => by unfold kern; positivity, kern_sum _, fun a => ?_⟩
  · unfold kern
    congr 2
    by_cases hab : a = b
    · subst hab; rfl
    by_cases hadj : H.Adj a b
    · rw [card_step h hM hadj, card_step h hM hadj.symm, min_comm]; ring
    · have none : ∀ v w, v ≠ w → ¬ H.Adj v w →
          (Finset.univ.filter fun r : RowM M => stepM c M r v = w).card = 0 := by
        intro v w hvw hna
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ hr
        rcases act_cases c (toRow r) v with h1 | h1
        · rcases h.mid_adj (toRow r) v with h2 | h2
          · exact hvw ((h1.trans h2).symm.trans hr)
          · rw [← h1] at h2; exact hna (hr ▸ h2)
        · exact hvw (h1.symm.trans hr)
      rw [none a b hab hadj, none b a (Ne.symm hab) fun h => hadj h.symm]
  · unfold kern
    rw [div_le_div_iff₀ (by norm_num) hR, one_mul]
    have hsub : ({true} : Finset Bool) ×ˢ (Finset.univ : Finset (Fin M × Fin M)) ⊆
        Finset.univ.filter fun r : RowM M => stepM c M r a = a := by
      rintro ⟨b, k⟩ hb
      rw [Finset.mem_product, Finset.mem_singleton] at hb
      have hb : b = true := hb.1
      subst hb
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have : mid c (toRow (true, k)) a = a := by
        unfold mid; exact dite_eq_right (by simp [toRow])
      show act c _ a = a
      unfold act; rw [this]; split_ifs <;> rfl
    have := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, one_mul] at this
    have e : Fintype.card (RowM M) = 2 * Fintype.card (Fin M × Fin M) := by
      rw [Fintype.card_prod, Fintype.card_bool]
    rw [e]; push_cast
    have : (Fintype.card (Fin M × Fin M) : ℝ) ≤
      (Finset.univ.filter fun r : RowM M => stepM c M r a = a).card := by exact_mod_cast this
    linarith

/-- The edge bound of `sq_le_energy` for the transition probabilities. -/
theorem kern_edge {c : Code n} {H : SimpleGraph (Fin n)} (h : Good c H) [DecidableRel H.Adj]
    {M : ℕ} (hM0 : 0 < M) (hM : ∀ v, 0 < (c.1 v).val → (c.1 v).val ∣ M) (a b : Fin n)
    (hab : H.Adj a b) :
    1 ≤ kern (stepM c M) a b * (2 * ((H.degree a : ℝ) + H.degree b)) := by
  have ha := h.pos hab
  have hb := h.pos hab.symm
  unfold kern
  rw [card_step h hM hab, h.degree, h.degree]
  obtain ⟨x, hx⟩ := hM a ha
  obtain ⟨z, hz⟩ := hM b hb
  have ex : M / (c.1 a).val = x := by
    rw [hx]; exact Nat.mul_div_cancel_left _ ha
  have ez : M / (c.1 b).val = z := by
    rw [hz]; exact Nat.mul_div_cancel_left _ hb
  have hc : Fintype.card (RowM M) = 2 * (((c.1 a).val * x) * ((c.1 b).val * z)) := by
    rw [← hx, ← hz]; simp
  rw [ex, ez, hc]
  generalize (c.1 a).val = p at *
  generalize (c.1 b).val = q at *
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hz0 : 0 < z := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have key : p * q ≤ min p q * (p + q) := by
    rcases le_total p q with hpq | hpq
    · rw [min_eq_left hpq]; nlinarith
    · rw [min_eq_right hpq]; nlinarith
  have key' : 2 * (p * x * (q * z)) ≤ x * (min p q * z) * (2 * (p + q)) := by
    calc 2 * (p * x * (q * z)) = 2 * (x * z) * (p * q) := by ring
      _ ≤ 2 * (x * z) * (min p q * (p + q)) := Nat.mul_le_mul_left _ key
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast key'

end code

section table

/-- `log₂ n + 1`. -/
def lg (n : ℕ) : ℕ := Nat.log2 n + 1

/-- `n < 2^(log₂ n + 1)`. -/
theorem lt_two_pow_lg (n : ℕ) : n < 2 ^ lg n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · positivity
  · exact (Nat.log2_lt h.ne').1 (Nat.lt_succ_self _)

/-- `T` transitions are enough for graphs of `n` nodes against a target that depends on the label
`m`: `T ≥ 3072 n² (n² (log₂ n + 1) + |m|)`. -/
def Elig (n m T : ℕ) : Prop := 3072 * n ^ 2 * (n ^ 2 * lg n + Nat.size m) ≤ T

/-- `Q + 1 ≤ 2^(Q/2)` for `Q ≥ 6`. -/
theorem succ_le_two_pow_half {Q : ℕ} (hQ : 6 ≤ Q) : Q + 1 ≤ 2 ^ (Q / 2) := by
  obtain ⟨k, hk, hk3⟩ : ∃ k, k = Q / 2 ∧ 3 ≤ k := ⟨_, rfl, by omega⟩
  rw [← hk]
  have : ∀ j, 2 * (j + 3) + 2 ≤ 2 ^ (j + 3) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [show j + 1 + 3 = (j + 3) + 1 by omega, pow_succ]; omega
  have := this (k - 3)
  rw [show k - 3 + 3 = k by omega] at this
  omega

/-- The union bound over the configurations of the graphs of `n` nodes. -/
theorem config_count {n T Q : ℕ} (hn : 1 ≤ n) (hQ : Q = T / (48 * n ^ 2))
    (h64 : 64 * (n ^ 2 * lg n) ≤ Q) :
    Fintype.card (Code n × Fin (2 ^ (Q / 64)) × Fin n × Fin (T + 1) × Bool × Fin n) *
      2 ^ lg n * 2 ^ (n + 1) ≤ 2 ^ Q := by
  set L := lg n with hL
  have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hnL : n ≤ 2 ^ L := (lt_two_pow_lg n).le
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hn2L : n ^ 2 ≤ n ^ 2 * L := Nat.le_mul_of_pos_right _ hL1
  have hLn : L ≤ n ^ 2 * L := Nat.le_mul_of_pos_left _ (by positivity)
  have hnLn : L * n ≤ n ^ 2 * L := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hn2
  have h1 : T + 1 ≤ 2 ^ (6 + 2 * L + Q / 2) := by
    have hlt : T < 48 * n ^ 2 * (Q + 1) := by
      rw [hQ]; exact Nat.lt_mul_div_succ _ (by positivity)
    calc T + 1 ≤ 48 * n ^ 2 * (Q + 1) := hlt
      _ ≤ 2 ^ 6 * (2 ^ L) ^ 2 * 2 ^ (Q / 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hnL 2))
          (succ_le_two_pow_half (by omega))
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have h2 : n ^ n ≤ 2 ^ (L * n) := by rw [pow_mul]; exact Nat.pow_le_pow_left hnL n
  have h3 : (n ^ n) ^ n ≤ 2 ^ (n ^ 2 * L) := by
    rw [show n ^ 2 * L = L * n * n by ring, pow_mul]; exact Nat.pow_le_pow_left h2 n
  have hcard : Fintype.card (Code n × Fin (2 ^ (Q / 64)) × Fin n × Fin (T + 1) × Bool × Fin n) =
      (n ^ n * (n ^ n) ^ n) * (2 ^ (Q / 64) * (n * ((T + 1) * (2 * n)))) := by
    simp [Fintype.card_prod]
  rw [hcard]
  calc _ ≤ (2 ^ (L * n) * 2 ^ (n ^ 2 * L)) * (2 ^ (Q / 64) *
          (2 ^ L * (2 ^ (6 + 2 * L + Q / 2) * (2 * 2 ^ L)))) * 2 ^ L * 2 ^ (n + 1) := by
        gcongr
    _ = 2 ^ (L * n + n ^ 2 * L + (Q / 64 + (L + (6 + 2 * L + Q / 2 + (1 + L)))) + L + (n + 1)) := by
        simp only [pow_add, pow_one]
    _ ≤ 2 ^ Q := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The probability that `T` random rows miss a target on a good graph of `n` nodes. -/
theorem miss_count {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) {c : Code n} {H : SimpleGraph (Fin n)}
    (h : Good c H) (y : ℕ → Fin n) (x : Fin n) [DecidablePred fun rs : Fin T → RowM T.factorial =>
      Miss (stepM c T.factorial) T rs y x] :
    ((Finset.univ.filter fun rs : Fin T → RowM T.factorial =>
        Miss (stepM c T.factorial) T rs y x).card : ℝ) * 2 ^ (T / (48 * n ^ 2)) ≤
      (Fintype.card (Fin T → RowM T.factorial) : ℝ) * 2 ^ lg n := by
  classical
  have hM0 : 0 < T.factorial := Nat.factorial_pos T
  have : NeZero T.factorial := ⟨hM0.ne'⟩
  have hM : ∀ v, 0 < (c.1 v).val → (c.1 v).val ∣ T.factorial := fun v hv =>
    Nat.dvd_factorial hv ((c.1 v).isLt.le.trans hnT)
  have hav := avoid_le (kern_lazy h hM0 hM) h.conn (fun a b hab => kern_edge h hM0 hM a b hab) T y x
  have ha0 := avoid_nonneg (kern_lazy h hM0 hM) T y x
  have hcm := card_miss (stepM c T.factorial) T y x
  have hfil : (Finset.univ.filter fun rs : Fin T → RowM T.factorial =>
      Miss (stepM c T.factorial) T rs y x).card = (@Finset.filter _ (fun rs : Fin T → RowM T.factorial =>
      Miss (stepM c T.factorial) T rs y x) (fun _ => Classical.propDecidable _) Finset.univ).card := by
    congr
  rw [hfil, hcm]
  set a := avoid (kern (stepM c T.factorial)) T y x
  set Q := T / (48 * n ^ 2) with hQ
  rw [Fintype.card_fin] at hav
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  set δ : ℝ := 1 / (24 * (n : ℝ) ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have hhalf : (1 - δ) ^ (24 * n ^ 2) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ (1 + δ) ^ (24 * n ^ 2) := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) (24 * n ^ 2)
      have e : ((24 * n ^ 2 : ℕ) : ℝ) * δ = 1 := by rw [hδ]; push_cast; field_simp
      rw [e] at this; linarith
    have h2 : (1 - δ) ^ (24 * n ^ 2) * (1 + δ) ^ (24 * n ^ 2) ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h3 : 0 ≤ (1 - δ) ^ (24 * n ^ 2) := pow_nonneg (by linarith) _
    nlinarith
  have hpow : (1 - δ) ^ T ≤ (1 / 4 : ℝ) ^ Q := by
    have hle : 24 * n ^ 2 * (2 * Q) ≤ T := by
      have := Nat.mul_div_le T (48 * n ^ 2)
      rw [← hQ] at this; linarith
    calc (1 - δ) ^ T ≤ (1 - δ) ^ (24 * n ^ 2 * (2 * Q)) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hle
      _ = ((1 - δ) ^ (24 * n ^ 2)) ^ (2 * Q) := pow_mul _ _ _
      _ ≤ (1 / 2 : ℝ) ^ (2 * Q) := pow_le_pow_left₀ (pow_nonneg (by linarith) _) hhalf _
      _ = _ := by rw [pow_mul]; norm_num
  have hnL : (n : ℝ) ≤ (2 ^ lg n) ^ 2 := by
    have h1 : (n : ℝ) ≤ 2 ^ lg n := by exact_mod_cast (lt_two_pow_lg n).le
    have h2 : (1 : ℝ) ≤ 2 ^ lg n := one_le_pow₀ (by norm_num)
    nlinarith
  have hsq : (a * 2 ^ Q) ^ 2 ≤ (2 ^ lg n) ^ 2 := by
    have h4 : (1 / 4 : ℝ) ^ Q * (2 ^ Q) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm Q 2, pow_mul, ← mul_pow]; norm_num
    calc (a * 2 ^ Q) ^ 2 = a ^ 2 * (2 ^ Q) ^ 2 := by ring
      _ ≤ ((1 / 4 : ℝ) ^ Q * n) * (2 ^ Q) ^ 2 := by
        refine mul_le_mul_of_nonneg_right (hav.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hpow (by linarith)
      _ = n * ((1 / 4 : ℝ) ^ Q * (2 ^ Q) ^ 2) := by ring
      _ = n := by rw [h4, mul_one]
      _ ≤ _ := hnL
  have hfin : a * 2 ^ Q ≤ 2 ^ lg n := le_of_sq_le_sq hsq (by positivity)
  have hcard : (Fintype.card (Fin T → RowM T.factorial) : ℝ) =
      (Fintype.card (RowM T.factorial) : ℝ) ^ T := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [hcard, mul_assoc]
  exact mul_le_mul_of_nonneg_left hfin (by positivity)

/-- **One stage of the table**: `T` rows that hit every eligible target on every connected graph
([Pattanayak2026Rendezvous] Lemma 5.11, for arbitrary moving targets `Y`). -/
theorem exists_rows (T : ℕ)
    (Y : (n : ℕ) → Code n → ℕ → Fin n → ℕ → Bool → ℕ → Fin n) :
    ∃ rs : Fin T → RowM T.factorial, ∀ (n : ℕ) (c : Code n) (H : SimpleGraph (Fin n)) (m : ℕ)
      (s : Fin n) (τ : ℕ) (o : Bool) (x : Fin n), Good c H → Elig n m T → τ ≤ T →
        ¬ Miss (stepM c T.factorial) T rs (Y n c m s τ o) x := by
  classical
  have : NeZero T.factorial := ⟨(Nat.factorial_pos T).ne'⟩
  let Ω := Fin T → RowM T.factorial
  let Bad (n : ℕ) : Finset Ω := Finset.univ.filter fun rs => ∃ (c : Code n)
    (H : SimpleGraph (Fin n)) (m : ℕ) (s : Fin n) (τ : ℕ) (o : Bool) (x : Fin n),
      Good c H ∧ Elig n m T ∧ τ ≤ T ∧ Miss (stepM c T.factorial) T rs (Y n c m s τ o) x
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hbad : ∀ n, ((Bad n).card : ℝ) ≤ Fintype.card Ω * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    by_cases hex : ∃ m, 1 ≤ n ∧ Elig n m T
    · obtain ⟨m0, hn, hm0⟩ := hex
      set Q := T / (48 * n ^ 2) with hQ
      have hpos : 0 < 48 * n ^ 2 := by positivity
      have hel : ∀ m, Elig n m T → 64 * (n ^ 2 * lg n + Nat.size m) ≤ Q := by
        intro m hm
        rw [hQ, Nat.le_div_iff_mul_le hpos]
        unfold Elig at hm; linarith
      have h64 : 64 * (n ^ 2 * lg n) ≤ Q := by have := hel m0 hm0; omega
      have hnT : n ≤ T := by
        have h1 : n ≤ n ^ 2 := by nlinarith
        have h2 : n ^ 2 ≤ n ^ 2 * lg n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have h3 : Q ≤ T := Nat.div_le_self _ _
        omega
      let K := Code n × Fin (2 ^ (Q / 64)) × Fin n × Fin (T + 1) × Bool × Fin n
      let S (k : K) : Finset Ω := if ∃ H, Good k.1 H then
        Finset.univ.filter fun rs => Miss (stepM k.1 T.factorial) T rs
          (Y n k.1 k.2.1.val k.2.2.1 k.2.2.2.1.val k.2.2.2.2.1) k.2.2.2.2.2 else ∅
      have hsub : Bad n ⊆ Finset.univ.biUnion S := by
        intro rs hrs
        obtain ⟨c, H, m, s, τ, o, x, hg, he, hτ, hmiss⟩ := (Finset.mem_filter.1 hrs).2
        have hm : m < 2 ^ (Q / 64) := by
          refine (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
          have := hel m he; omega
        refine Finset.mem_biUnion.2 ⟨(c, ⟨m, hm⟩, s, ⟨τ, by omega⟩, o, x), Finset.mem_univ _, ?_⟩
        show rs ∈ (if ∃ H, Good c H then _ else _)
        rw [ite_eq_left ⟨H, hg⟩]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmiss⟩
      have hS : ∀ k, ((S k).card : ℝ) ≤ Fintype.card Ω * 2 ^ lg n / 2 ^ Q := by
        intro k
        rw [le_div_iff₀ (by positivity)]
        by_cases hk : ∃ H, Good k.1 H
        · obtain ⟨H, hg⟩ := hk
          have := miss_count hn hnT hg
            (Y n k.1 k.2.1.val k.2.2.1 k.2.2.2.1.val k.2.2.2.2.1) k.2.2.2.2.2
          simp only [S, ite_eq_left (show ∃ H, Good k.1 H from ⟨H, hg⟩)]
          exact this
        · simp only [S, ite_eq_right hk, Finset.card_empty, Nat.cast_zero, zero_mul]
          positivity
      have hcfg : (Fintype.card K : ℝ) * 2 ^ lg n * 2 ^ (n + 1) ≤ 2 ^ Q := by
        exact_mod_cast config_count hn hQ h64
      calc ((Bad n).card : ℝ) ≤ ((Finset.univ.biUnion S).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ k, ((S k).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _k : K, (Fintype.card Ω * 2 ^ lg n / 2 ^ Q : ℝ) := Finset.sum_le_sum fun k _ => hS k
        _ = Fintype.card Ω * ((Fintype.card K : ℝ) * 2 ^ lg n / 2 ^ Q) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ Fintype.card Ω * (1 / 2 : ℝ) ^ (n + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hΩ.le
            rw [div_le_iff₀ (by positivity), one_div, inv_pow, inv_mul_eq_div,
              le_div_iff₀ (by positivity)]
            exact hcfg
    · have : Bad n = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro rs - ⟨c, H, m, s, τ, o, x, -, he, -⟩
        exact hex ⟨m, Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by rintro rfl; exact x.elim0)), he⟩
      rw [this]; simp
  have hgeo : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) = 1 - (1 / 2) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have htot : (((Finset.range (T + 1)).biUnion Bad).card : ℝ) < Fintype.card Ω := by
    calc (((Finset.range (T + 1)).biUnion Bad).card : ℝ)
        ≤ ∑ n ∈ Finset.range (T + 1), ((Bad n).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.range (T + 1), Fintype.card Ω * (1 / 2 : ℝ) ^ (n + 1) :=
          Finset.sum_le_sum fun n _ => hbad n
      _ = Fintype.card Ω * (1 - (1 / 2) ^ (T + 1)) := by rw [← Finset.mul_sum, hgeo]
      _ < Fintype.card Ω := by
          have : (0 : ℝ) < (1 / 2) ^ (T + 1) := by positivity
          nlinarith
  obtain ⟨rs, hrs⟩ : ∃ rs, rs ∉ (Finset.range (T + 1)).biUnion Bad := by
    by_contra hcon
    push Not at hcon
    rw [Finset.eq_univ_iff_forall.2 hcon, Finset.card_univ] at htot
    exact lt_irrefl _ htot
  refine ⟨rs, fun n c H m s τ o x hg he hτ hmiss => hrs ?_⟩
  refine Finset.mem_biUnion.2 ⟨n, ?_, Finset.mem_filter.2
    ⟨Finset.mem_univ _, c, H, m, s, τ, o, x, hg, he, hτ, hmiss⟩⟩
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by rintro rfl; exact x.elim0))
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 2 * lg n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : n ^ 2 * lg n ≤ 3072 * n ^ 2 * (n ^ 2 * lg n + Nat.size m) := by
    have : 1 ≤ 3072 * n ^ 2 := by nlinarith
    nlinarith
  unfold Elig at he
  rw [Finset.mem_range]; omega

variable {n : ℕ}

/-- The node of an agent after `r` rounds of its own: it makes one transition in two rounds. -/
def opos (c : Code n) (σ : ℕ → Row) (s : Fin n) (r : ℕ) : Fin n :=
  if r % 2 = 0 then run (act c) σ s (r / 2) else mid c (σ (r / 2)) (run (act c) σ s (r / 2))

/-- The row sequence of the virtual label `0` stays forever. -/
def stayRow : ℕ → Row := fun _ => (true, 0, 0)

/-- The virtual label `0` never moves. -/
theorem opos_stay (c : Code n) (s : Fin n) (r : ℕ) : opos c stayRow s r = s := by
  have hm : ∀ v, mid c (true, 0, 0) v = v := fun v => by
    unfold mid; exact dite_eq_right (by simp)
  have ha : ∀ v, act c (true, 0, 0) v = v := fun v => by
    unfold act; rw [hm]; split_ifs <;> rfl
  have hr : ∀ t, run (act c) stayRow s t = s := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [run, ih]; exact ha s
  unfold opos; rw [hr]; split_ifs
  · rfl
  · exact hm s

/-- The property of the rows `σ` of a label against the rows `σ'` of the label `m`: in stage `i`
(the transitions `2^i, …, 2^(i+1)`) the agent meets the other agent, whatever the graph, the
start nodes and the delay `τ ≤ 2^i` of either agent. -/
def Beats (σ σ' : ℕ → Row) (m : ℕ) : Prop :=
  ∀ (i n : ℕ) (c : Code n) (H : SimpleGraph (Fin n)), Good c H → Elig n m (2 ^ i) →
    ∀ (a s : Fin n) (τ : ℕ), τ ≤ 2 ^ i → ∀ o : Bool, ∃ t ≤ 2 ^ i,
      run (act c) σ a (2 ^ i + t) =
        opos c σ' s (if o then 2 * (2 ^ i + t) + τ else 2 * (2 ^ i + t) - τ)

/-- One row sequence beats any given family of row sequences, in every stage. -/
theorem exists_beats (P : ℕ → ℕ → Row) : ∃ σ : ℕ → Row, ∀ m, Beats σ (P m) m := by
  choose rs hrs using fun i : ℕ => exists_rows (2 ^ i) (fun n c m s τ o t =>
    opos c (P m) s (if o then 2 * (2 ^ i + t) + τ else 2 * (2 ^ i + t) - τ))
  refine ⟨fun j => if h : j - 2 ^ Nat.log2 j < 2 ^ Nat.log2 j then
    toRow (rs (Nat.log2 j) ⟨_, h⟩) else (true, 0, 0), ?_⟩
  intro m i n c H hg he a s τ hτ o
  obtain ⟨t, ht, h⟩ := hit_of_not_miss _ _ _ _ _ (fun t => if h : t < 2 ^ i then rs i ⟨t, h⟩ else
    rs i ⟨0, by positivity⟩) (fun t => by simp) (hrs i n c H m s τ o
      (run (act c) (fun j => if h : j - 2 ^ Nat.log2 j < 2 ^ Nat.log2 j then
        toRow (rs (Nat.log2 j) ⟨_, h⟩) else (true, 0, 0)) a (2 ^ i)) hg he hτ)
  refine ⟨t, ht, ?_⟩
  rw [run_add, ← h]
  have hcongr : ∀ (x : Fin n) (t : ℕ), t ≤ 2 ^ i →
      run (act c) (fun j => if h : 2 ^ i + j - 2 ^ Nat.log2 (2 ^ i + j) < 2 ^ Nat.log2 (2 ^ i + j)
        then toRow (rs (Nat.log2 (2 ^ i + j)) ⟨_, h⟩) else (true, 0, 0)) x t =
      run (stepM c (2 ^ i).factorial) (fun t => if h : t < 2 ^ i then rs i ⟨t, h⟩ else
        rs i ⟨0, by positivity⟩) x t := by
    intro x t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [run, run, ih (by omega)]
      have hlog : Nat.log2 (2 ^ i + t) = i := by
        rw [Nat.log2_eq_iff (by positivity)]
        rw [pow_succ]; omega
      have key : ∀ l, l = i → (if h : 2 ^ i + t - 2 ^ l < 2 ^ l then toRow (rs l ⟨_, h⟩)
          else (true, 0, 0)) = toRow (rs i ⟨t, by omega⟩) := by
        rintro l rfl
        rw [dite_eq_left (by omega)]
        congr 2; exact Fin.ext (by simp)
      rw [key _ hlog, dite_eq_left (show t < 2 ^ i by omega)]
      rfl
  exact hcongr _ t ht

/-- **The table of rows** for all labels, chosen in the increasing order of the labels
([Pattanayak2026Rendezvous] Lemma 5.11). -/
theorem exists_table : ∃ ρ : ℕ → ℕ → Row, ρ 0 = stayRow ∧
    ∀ l m, m < l → Beats (ρ l) (ρ m) m := by
  choose F hF using exists_beats
  let tb : ℕ → ℕ → ℕ → Row := fun k => Nat.rec (fun _ => stayRow)
    (fun k t => Function.update t (k + 1) (F t)) k
  have hst : ∀ k m, m ≤ k → tb k m = tb m m := by
    intro k
    induction k with
    | zero => intro m hm; rw [Nat.le_zero.1 hm]
    | succ k ih =>
      intro m hm
      rcases Nat.lt_or_ge k m with h | h
      · rw [show m = k + 1 by omega]
      · rw [← ih m h]
        exact Function.update_of_ne (by omega) _ _
  refine ⟨fun l => tb l l, rfl, fun l m hml => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have e : tb (k + 1) (k + 1) = F (tb k) := Function.update_self _ _ _
  show Beats (tb (k + 1) (k + 1)) (tb m m) m
  rw [e, ← hst k m (by omega)]
  exact hF (tb k) m

end table

end MobilityMatters.Survey.Rendezvous.Rows.Metropolis
