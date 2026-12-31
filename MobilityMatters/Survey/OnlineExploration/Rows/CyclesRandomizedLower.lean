module

public import MobilityMatters.Formalization.Bound.OnlineExploration.CyclesRandomized
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Online exploration, variant `cycles_randomized`: lower bounds for a randomized agent

The two lower-bound rows of the variant "Weighted cycles, randomized agent" over the model
`model_cycles_randomized`: a randomized agent on a weighted cycle revealed on visiting, cost
`E[ALG]/OPT` on the cycles with `OPT > 0`.

## The proof

* `E` is the expectation over the walk after `k` steps; `expected_ge` turns a bound on the weight of
  the finished walks into a bound on `E[ALG]`.
* `couple`: if two cycles agree at every node outside `D`, the first visit to `D` has the same
  distribution in both.  This replaces "the agent makes the same decision on both cycles".
* **Theorem 3** (pp. 12-13): the cycles `(1, 0, x, 1)`, `(1, x, 0, 1)`, `(1, x, x, 1)` with
  `x = 2 + 2√2`; `cost_left`, `cost_right`, `cost_both` bound the finished walks.
* **Theorem 4** (pp. 13-15): `Γ₁`, `Γ₂` with `m = M²` light edges of weight `e² = 1/M²`; `greedy_inv`
  reads off `View.step` that a forward-greedy agent crosses all light edges unless its first move is
  over the edge `e`; the third cycle `(e², 0, …, 0, e)` bounds the probability of that (Claim 12).

## Declared deviations

* Yao's principle is not stated as a theorem.  The distribution over the instances appears as the
  weights of the linear combination of the expected costs that ends each proof.
* The edge of `Γ₂` of weight `2 + √2` in the paper has weight `2 + √2 - e` here, so that the optimum is
  exactly `4 + 2√2`.  The cycle of Claim 12 is filled up with edges of weight `0` to the same number of
  nodes.  The model allows weights `≥ 0`.
* The bounds are suprema (`RNeeds`), as the rows state them.

## Table

| Source | Lean name | Status |
|---|---|---|
| [Baligacs2026Randomization] Theorem 3, p. 3 and p. 12 | `lower_all`, `obligation_lb_Baligacs2026Randomization_cycles_randomized_0` | PROVED |
| [Baligacs2026Randomization] Theorem 4, p. 3 and p. 13 | `lower_greedy`, `obligation_lb_Baligacs2026Randomization_cycles_randomized_1` | PROVED |
| [Baligacs2026Randomization] Claim 12, p. 13 | inside `lower_greedy`, from `cost_zero` and `couple` | PROVED (for the cycle filled up with edges of weight `0`) |
| the forward-greedy class has a solver (the clockwise tour) | `clockwise_forwardGreedy`, `obligation_lb_Baligacs2026Randomization_cycles_randomized_1_programs_met` | PROVED |
-/

namespace MobilityMatters.Survey.OnlineExploration.Rows.CyclesRandomizedLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.OnlineExploration.WeightedCycles
open MobilityMatters.Survey.OnlineExploration.VisitingModels
open SimpleGraph Filter
open Classical

/-! ## Expectations over the law of the walk -/

section Law

variable {R : RAlgorithm} {I : Instance}

/-- The expectation of `f` over the walk after `k` steps. -/
noncomputable def E (R : RAlgorithm) (I : Instance) (k : ℕ) (f : List (Fin I.n) → ℝ) : ℝ :=
  ((law R I k).map fun x => x.1 * f x.2).sum

/-- The expectation of `f` after one more step from the walk `h`. -/
noncomputable def T (R : RAlgorithm) (I : Instance) (f : List (Fin I.n) → ℝ)
    (h : List (Fin I.n)) : ℝ :=
  ((R.next (I.view h)).map fun q => q.1 * f (move I q.2 h)).sum

/-- One-step recursion for the expectation: `E R I (k + 1) f` is the expectation, over the walk
after `k` steps, of the one-step operator `T R I f` applied to the walk reached.  There are no
hypotheses on `k` or on `f`; `R` and `I` are the implicit algorithm and instance. -/
theorem E_succ (k : ℕ) (f : List (Fin I.n) → ℝ) : E R I (k + 1) f = E R I k (T R I f) := by
  unfold E T
  simp only [law]
  induction law R I k with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih,
      List.map_map]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro q _
    simp [mul_assoc]

/-- Linearity of the expectation: for every `k`, coefficients `a b : ℝ` and functions
`f g : List (Fin I.n) → ℝ`, the expectation of the pointwise combination `a * f h + b * g h`
is `a * E R I k f + b * E R I k g`.  No hypothesis on `f`, `g`, `a` or `b` is needed. -/
theorem E_lin (k : ℕ) (a b : ℝ) (f g : List (Fin I.n) → ℝ) :
    E R I k (fun h => a * f h + b * g h) = a * E R I k f + b * E R I k g := by
  unfold E
  induction law R I k with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The one-step operator sends a function that is constantly `c` on every successor of `h` to
the value `c`: if `hf` says `f (move I o h) = c` for every choice `o`, then `T R I f h = c`.
This uses that the probabilities in `R.next` sum to `1` (`R.sum_one`). -/
theorem T_const (h : List (Fin I.n)) (f : List (Fin I.n) → ℝ) (c : ℝ)
    (hf : ∀ o, f (move I o h) = c) : T R I f h = c := by
  unfold T
  simp only [hf, List.sum_map_mul_right, R.sum_one, one_mul]

/-- The expectation of the constant function `fun _ => c` is `c` at every step `k`, with no
hypothesis on `k` or `c`. -/
theorem E_const (k : ℕ) (c : ℝ) : E R I k (fun _ => c) = c := by
  induction k with
  | zero => simp [E, law]
  | succ k ih =>
    rw [E_succ]
    have : T R I (fun _ => c) = fun _ => c := funext fun h => T_const h _ c fun _ => rfl
    rw [this, ih]

/-- Every entry `x` of `law R I k` has a non-negative first component: the `x.1` are
probabilities, built from `1` at `k = 0` and multiplied by the non-negative probabilities
`R.nonneg` at each step. -/
theorem law_nonneg (k : ℕ) : ∀ x ∈ law R I k, 0 ≤ x.1 := by
  induction k with
  | zero => simp [law]
  | succ k ih =>
    intro x hx
    simp only [law, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨y, hy, q, hq, rfl⟩ := hx
    exact mul_nonneg (ih y hy) (R.nonneg _ q hq)

/-- Monotonicity of the expectation.  The hypothesis `h` only compares `f` and `g` on walks
`x.2` that occur in `law R I k` with nonzero probability `x.1 ≠ 0`; entries of probability `0`
contribute nothing.  Then `E R I k f ≤ E R I k g`. -/
theorem E_mono (k : ℕ) {f g : List (Fin I.n) → ℝ}
    (h : ∀ x ∈ law R I k, x.1 ≠ 0 → f x.2 ≤ g x.2) : E R I k f ≤ E R I k g := by
  apply List.sum_le_sum
  intro x hx
  by_cases h0 : x.1 = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h x hx h0) (law_nonneg k x hx)

/-- An invariant of the walks of positive probability. -/
theorem law_inv (P : List (Fin I.n) → Prop) (h0 : P [I.s])
    (hs : ∀ k, ∀ x ∈ law R I k, x.1 ≠ 0 → P x.2 → ∀ q ∈ R.next (I.view x.2), q.1 ≠ 0 →
      P (move I q.2 x.2)) (k : ℕ) : ∀ x ∈ law R I k, x.1 ≠ 0 → P x.2 := by
  induction k with
  | zero => intro x hx _; simp only [law, List.mem_singleton] at hx; subst hx; exact h0
  | succ k ih =>
    intro x hx h1
    simp only [law, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨y, hy, q, hq, rfl⟩ := hx
    have h2 : y.1 ≠ 0 := left_ne_zero_of_mul h1
    exact hs k y hy h2 (ih y hy h2) q hq (right_ne_zero_of_mul h1)

/-- The two possibilities for one move.  Either `move I o h` leaves the walk `h` unchanged
(for example when `h` is already done, or the choice `o` does not name a neighbour), or
`o = some (I.label v)` for some node `v`, `v` is adjacent to the last node `h.getLastD I.s`
under `I.G`, and the move appends `v`: `move I o h = h ++ [v]`. -/
theorem move_cases (I : Instance) (o : Option ℕ) (h : List (Fin I.n)) :
    move I o h = h ∨ ∃ v, o = some (I.label v) ∧ I.G.Adj (h.getLastD I.s) v ∧
      move I o h = h ++ [v] := by
  unfold move
  split_ifs with hd
  · exact Or.inl rfl
  · split
    · rename_i v hv
      split_ifs with ha
      · right
        obtain ⟨a, rfl, h2⟩ := Option.bind_eq_some_iff.1 hv
        exact ⟨v, by rw [Instance.node_eq_some.1 h2], ha, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- The walks of the law are walks from the start along edges. -/
theorem law_walk (k : ℕ) : ∀ x ∈ law R I k, x.1 ≠ 0 →
    x.2.head? = some I.s ∧ x.2.IsChain I.G.Adj := by
  refine law_inv (fun h => h.head? = some I.s ∧ h.IsChain I.G.Adj)
    ⟨rfl, List.isChain_singleton _⟩ ?_ k
  rintro k x _ _ ⟨h1, h2⟩ q _ _
  rcases move_cases I q.2 x.2 with h | ⟨v, _, ha, h⟩
  · rw [h]; exact ⟨h1, h2⟩
  · rw [h]
    refine ⟨by simp [h1], ?_⟩
    rw [List.isChain_append]
    refine ⟨h2, List.isChain_singleton _, ?_⟩
    intro a ha' b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb ha'
    subst hb
    rw [List.getLastD_eq_getLast?, ha'] at ha
    exact ha

/-- `partialCost R I k` is the expectation over `law R I k` of the weight of a finished walk:
the function is `walkWeight I.w h` when `Done I h` holds and `0` otherwise. -/
theorem partialCost_eq (k : ℕ) :
    partialCost R I k = E R I k fun h => if Done I h then walkWeight I.w h else 0 := by
  unfold partialCost E
  congr 1; apply List.map_congr_left; intro x _; simp

/-- `doneMass R I k` is the expectation over `law R I k` of the indicator of being done:
the function is `1` when `Done I h` holds and `0` otherwise. -/
theorem doneMass_eq (k : ℕ) :
    doneMass R I k = E R I k fun h => if Done I h then 1 else 0 := by
  unfold doneMass E
  congr 1; apply List.map_congr_left; intro x _; simp

/-- `expected R I`, the supremum of `partialCost R I k` over `k`, is non-negative: every
`partialCost` is an expectation of a non-negative quantity (`walkWeight` is non-negative by
`I.w_nonneg` on finished walks, and `0` on the rest). -/
theorem expected_nonneg : 0 ≤ expected R I := by
  apply Real.iSup_nonneg
  intro k
  rw [partialCost_eq]
  have := E_mono (R := R) (I := I) k (f := fun _ => 0)
    (g := fun h => if Done I h then walkWeight I.w h else 0) (by
      intro x _ _
      show (0 : ℝ) ≤ if Done I x.2 then walkWeight I.w x.2 else 0
      split_ifs
      · exact walkWeight_nonneg I.w_nonneg _
      · exact le_rfl)
  rwa [E_const] at this

/-- **A bound on the weight of the finished walks bounds the expected cost**, up to the mass that is
not finished, which vanishes. -/
theorem expected_ge (hR : RSolves R I) (X : List (Fin I.n) → ℝ) (K : ℝ) (hK : ∀ h, X h ≤ K)
    (hX : ∀ k, ∀ x ∈ law R I k, x.1 ≠ 0 → Done I x.2 → X x.2 ≤ walkWeight I.w x.2)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, E R I k X - η ≤ expected R I := by
  have h1 : Tendsto (fun k => K - K * doneMass R I k) atTop (nhds 0) := by
    have := (hR.1.const_mul K).const_sub K
    simpa using this
  filter_upwards [h1.eventually (gt_mem_nhds hη)] with k hk
  have h2 : partialCost R I k ≤ expected R I := le_ciSup hR.2 k
  have h3 : E R I k (fun h => 1 * X h + K * (if Done I h then 1 else 0)) ≤
      E R I k (fun h => 1 * (if Done I h then walkWeight I.w h else 0) + 1 * K) := by
    apply E_mono
    intro x hx h0
    by_cases hd : Done I x.2
    · have := hX k x hx h0 hd
      simp only [hd, ite_true]; linarith
    · have := hK x.2
      simp only [hd, ite_false]; linarith
  rw [E_lin, E_lin, E_const, ← partialCost_eq, ← doneMass_eq] at h3
  linarith

end Law

/-! ## Segments of walks -/

section Seg

variable {α : Type} {G : SimpleGraph α} {w : Sym2 α → ℝ}

/-- `L` is a walk from `a` to `b`. -/
def Seg (G : SimpleGraph α) (L : List α) (a b : α) : Prop :=
  L.head? = some a ∧ L.getLast? = some b ∧ L.IsChain G.Adj

/-- The weight of a walk split at the distinguished node `x` is the sum of the weights of the
two pieces: `walkWeight w (l₁ ++ x :: l₂)` equals `walkWeight w (l₁ ++ [x])` plus
`walkWeight w (x :: l₂)`.  The edge into `x` belongs to the first piece and the edge out of
`x` to the second, so no edge is counted twice.  No hypothesis on `l₁`, `x` or `l₂` is needed. -/
theorem ww_split (l₁ : List α) (x : α) (l₂ : List α) :
    walkWeight w (l₁ ++ x :: l₂) = walkWeight w (l₁ ++ [x]) + walkWeight w (x :: l₂) := by
  induction l₁ with
  | nil => simp [walkWeight]
  | cons a l ih =>
    cases l with
    | nil => simp [walkWeight]
    | cons b l => simp only [List.cons_append, walkWeight] at ih ⊢; rw [ih]; ring

/-- Cutting a segment at its distinguished node `x`: if `l₁ ++ x :: l₂` is a segment from `a`
to `b` in the sense of `Seg G`, then the prefix `l₁ ++ [x]` is a segment from `a` to `x` and
the suffix `x :: l₂` is a segment from `x` to `b`.  The hypothesis `h` is the only one. -/
theorem seg_split {l₁ : List α} {x : α} {l₂ : List α} {a b : α} (h : Seg G (l₁ ++ x :: l₂) a b) :
    Seg G (l₁ ++ [x]) a x ∧ Seg G (x :: l₂) x b := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.isChain_split] at h3
  refine ⟨⟨?_, by simp, h3.1⟩, ⟨rfl, ?_, h3.2⟩⟩
  · cases l₁ <;> simpa using h1
  · rw [List.getLast?_append] at h2
    simpa [List.getLast?_cons] using h2

/-- A walk is cut at a node that it visits. -/
theorem seg_mem {L : List α} {a b x : α} (h : Seg G L a b) (hx : x ∈ L) :
    ∃ L₁ L₂, Seg G L₁ a x ∧ Seg G L₂ x b ∧ walkWeight w L = walkWeight w L₁ + walkWeight w L₂ ∧
      ∀ y ∈ L, y ∈ L₁ ∨ y ∈ L₂ := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  obtain ⟨h1, h2⟩ := seg_split h
  refine ⟨_, _, h1, h2, ww_split _ _ _, ?_⟩
  intro y hy
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
  tauto

/-- A walk is cut at two nodes that it visits, in one of the two orders. -/
theorem seg_mem2 {L : List α} {a b x y : α} (h : Seg G L a b) (hx : x ∈ L) (hy : y ∈ L) :
    ∃ L₁ L₂ L₃, walkWeight w L = walkWeight w L₁ + walkWeight w L₂ + walkWeight w L₃ ∧
      (Seg G L₁ a x ∧ Seg G L₂ x y ∧ Seg G L₃ y b ∨ Seg G L₁ a y ∧ Seg G L₂ y x ∧ Seg G L₃ x b) := by
  obtain ⟨M, N, h1, h2, h3, h4⟩ := seg_mem (w := w) h hx
  rcases h4 y hy with h5 | h5
  · obtain ⟨P, Q, p1, p2, p3, -⟩ := seg_mem (w := w) h1 h5
    exact ⟨P, Q, N, by rw [h3, p3], Or.inr ⟨p1, p2, h2⟩⟩
  · obtain ⟨P, Q, p1, p2, p3, -⟩ := seg_mem (w := w) h2 h5
    exact ⟨M, P, Q, by rw [h3, p3]; ring, Or.inl ⟨h1, p1, p2⟩⟩

/-- A walk is at least as long as the change of a function that every edge respects. -/
theorem seg_lip {φ : α → ℝ} (hφ : ∀ a b, G.Adj a b → |φ a - φ b| ≤ w s(a, b)) :
    ∀ {L : List α} {a b : α}, Seg G L a b → |φ a - φ b| ≤ walkWeight w L
  | [], a, b, h => by simp [Seg] at h
  | [c], a, b, h => by
    obtain ⟨h1, h2, -⟩ := h
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
    subst h1; subst h2; simp [walkWeight]
  | c :: d :: l, a, b, h => by
    obtain ⟨h1, h2, h3⟩ := h
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.isChain_cons_cons] at h3
    rw [List.getLast?_cons_cons] at h2
    have := seg_lip hφ (L := d :: l) ⟨rfl, h2, h3.2⟩
    have := hφ _ _ h3.1
    have := abs_sub_le (φ c) (φ d) (φ b)
    simp only [walkWeight]; linarith

/-- A closed walk is at least twice as long as the change between two nodes it visits. -/
theorem seg_closed {φ : α → ℝ} (hφ : ∀ a b, G.Adj a b → |φ a - φ b| ≤ w s(a, b)) {L : List α}
    {a x y : α} (h : Seg G L a a) (hx : x ∈ L) (hy : y ∈ L) :
    2 * |φ x - φ y| ≤ walkWeight w L := by
  obtain ⟨P, Q, S, h0, h1⟩ := seg_mem2 (w := w) h hx hy
  have e1 := abs_sub_le (φ x) (φ a) (φ y)
  have e2 := abs_sub_comm (φ x) (φ a)
  have e3 := abs_sub_comm (φ y) (φ a)
  have e4 := abs_sub_comm (φ y) (φ x)
  rcases h1 with ⟨p, q, r⟩ | ⟨p, q, r⟩ <;>
  · have := seg_lip hφ p; have := seg_lip hφ q; have := seg_lip hφ r
    linarith

/-- The walk up to its first visit to `D`. -/
theorem find_split {D : α → Bool} : ∀ {h : List α} {v : α}, h.find? D = some v →
    ∃ l, h = h.takeWhile (fun x => !D x) ++ v :: l
  | [], v, hv => by simp at hv
  | a :: h, v, hv => by
    by_cases ha : D a
    · simp only [List.find?_cons, ha, Option.some.injEq] at hv
      subst hv; exact ⟨h, by simp [ha]⟩
    · simp only [List.find?_cons, ha] at hv
      obtain ⟨l, hl⟩ := find_split hv
      refine ⟨l, ?_⟩
      simp only [List.takeWhile_cons, ha, Bool.not_false, ite_true, List.cons_append]
      rw [← hl]

/-- **The first visit to `D`** is over an edge from a node `u` outside `D`. -/
theorem first_hit {D : α → Bool} {h : List α} {a b v : α} (hs : Seg G h a b) (ha : D a = false)
    (hv : h.find? D = some v) : ∃ u L₁ L₂, D u = false ∧ G.Adj u v ∧ Seg G L₁ a u ∧ Seg G L₂ v b ∧
      walkWeight w h = walkWeight w L₁ + w s(u, v) + walkWeight w L₂ := by
  obtain ⟨l, hl⟩ := find_split hv
  set t := h.takeWhile (fun x => !D x) with ht
  have hD : ∀ x ∈ t, D x = false := by
    intro x hx
    have := List.all_eq_true.1 (List.all_takeWhile (p := fun x => !D x) (l := h)) x hx
    simpa using this
  rcases List.eq_nil_or_concat t with h0 | ⟨t', u, h0⟩
  · exfalso
    rw [h0, List.nil_append] at hl
    have h1 := hs.1
    rw [hl] at h1
    simp only [List.head?_cons, Option.some.injEq] at h1
    have h2 := List.find?_some hv
    rw [h1, ha] at h2
    exact absurd h2 (by simp)
  · rw [List.concat_eq_append] at h0
    rw [h0, List.append_assoc] at hl
    rw [hl] at hs
    obtain ⟨h1, h2⟩ := seg_split (l₂ := v :: l) hs
    obtain ⟨-, h3, h4⟩ := h2
    rw [List.isChain_cons_cons] at h4
    rw [List.getLast?_cons_cons] at h3
    refine ⟨u, _, _, hD u (by rw [h0]; simp), h4.1, h1, ⟨rfl, h3, h4.2⟩, ?_⟩
    rw [hl]
    refine (ww_split t' u (v :: l)).trans ?_
    simp only [walkWeight]; ring

/-- Reversing a walk does not change its weight: `walkWeight w l.reverse = walkWeight w l`.
The weight of a walk sums `w s(a, b)` over its consecutive pairs, and `Sym2` identifies
`s(a, b)` with `s(b, a)`, so the pairs of `l.reverse` are exactly those of `l` in reverse
order. There are no hypotheses on `l` or `w`. -/
theorem ww_reverse (l : List α) : walkWeight w l.reverse = walkWeight w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
      rw [ww_split, ih]
      simp only [walkWeight]; rw [Sym2.eq_swap]; ring

/-- A walk of weight `r` from `a` to `b` through every node of `S`. -/
def Trip (G : SimpleGraph α) (w : Sym2 α → ℝ) (a b : α) (r : ℝ) (S : α → Prop) : Prop :=
  ∃ L, Seg G L a b ∧ walkWeight w L = r ∧ ∀ v, S v → v ∈ L

/-- The trivial trip from `a` to itself: the one-node walk `[a]`, of weight `0`, visits
exactly the node `a`.  This is the instance of `Trip G w a b r S` with `b = a`, `r = 0`
and `S = fun v => v = a`.  There are no hypotheses on `a`, `G` or `w`. -/
theorem Trip.refl (a : α) : Trip G w a a 0 (fun v => v = a) :=
  ⟨[a], ⟨rfl, rfl, List.isChain_singleton _⟩, rfl, by simp⟩

/-- A single edge gives a trip: if `h : G.Adj a b`, then the walk `[a, b]` is a
`Trip G w a b (w s(a, b)) (fun v => v = a ∨ v = b)`, of weight `w s(a, b)` and visiting
exactly the endpoints `a` and `b`.  The hypothesis `h` is the only one. -/
theorem Trip.edge {a b : α} (h : G.Adj a b) : Trip G w a b (w s(a, b)) (fun v => v = a ∨ v = b) :=
  ⟨[a, b], ⟨rfl, rfl, by simpa using h⟩, by simp [walkWeight], by simp⟩

/-- Trips concatenate at their common endpoint: if `h : Trip G w a b r S` and
`h' : Trip G w b c r' S'`, then joining the two walks at `b` gives a
`Trip G w a c (r + r') (fun v => S v ∨ S' v)`, of weight `r + r'` and visiting every node
with `S v` or `S' v`.  The hypotheses `h` and `h'` are the only ones. -/
theorem Trip.trans {a b c : α} {r r' : ℝ} {S S' : α → Prop} (h : Trip G w a b r S)
    (h' : Trip G w b c r' S') : Trip G w a c (r + r') (fun v => S v ∨ S' v) := by
  obtain ⟨L, ⟨h1, h2, h3⟩, h4, h5⟩ := h
  obtain ⟨M, ⟨k1, k2, k3⟩, k4, k5⟩ := h'
  obtain ⟨l, rfl⟩ : ∃ l, L = l ++ [b] := by
    rcases List.eq_nil_or_concat L with rfl | ⟨l, x, rfl⟩
    · simp at h2
    · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.some.injEq] at h2
      exact ⟨l, by rw [h2, List.concat_eq_append]⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = b :: m := by
    cases M with
    | nil => simp at k1
    | cons x m => simp only [List.head?_cons, Option.some.injEq] at k1; exact ⟨m, by rw [k1]⟩
  refine ⟨l ++ b :: m, ⟨?_, ?_, List.isChain_split.2 ⟨h3, k3⟩⟩, ?_, ?_⟩
  · cases l <;> simpa using h1
  · rw [List.getLast?_append, k2]; rfl
  · rw [ww_split, h4, k4]
  · intro v hv
    rcases hv with hv | hv
    · have := h5 v hv
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
    · exact List.mem_append_right _ (k5 v hv)

/-- A trip can be traversed backwards: if `h : Trip G w a b r S`, then reversing the
underlying walk gives a `Trip G w b a r S`, of the same weight `r` and visiting the same
nodes.  The hypothesis `h` is the only one; `ww_reverse` supplies the weight equality. -/
theorem Trip.symm {a b : α} {r : ℝ} {S : α → Prop} (h : Trip G w a b r S) : Trip G w b a r S := by
  obtain ⟨L, ⟨h1, h2, h3⟩, h4, h5⟩ := h
  refine ⟨L.reverse, ⟨by simp [h2], by simp [h1], ?_⟩, by rw [ww_reverse, h4], by simpa using h5⟩
  rw [List.isChain_reverse]
  exact h3.imp fun _ _ h => h.symm

/-- A trip is monotone in its weight and in the set it must visit: if
`h : Trip G w a b r S`, `hr : r = r'` and `hS` says every node with `S' v` also satisfies
`S v`, then the same walk is a `Trip G w a b r' S'`.  The hypotheses are `h`, `hr` and
`hS`; no new walk is needed. -/
theorem Trip.mono {a b : α} {r r' : ℝ} {S S' : α → Prop} (h : Trip G w a b r S) (hr : r = r')
    (hS : ∀ v, S' v → S v) : Trip G w a b r' S' := by
  subst hr
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1, h2, fun v hv => h3 v (hS v hv)⟩

end Seg

/-! ## Cycles from a list of weights -/

section Cyc

variable {m : ℕ}

/-- Successor in `Fin (m + 3)`, read on values: `v = u + 1` holds exactly when
`v.val = u.val + 1`, or when `u` is the last node (`u.val = m + 2`) and `v` wraps around to
the start (`v.val = 0`).  The addition is modulo `m + 3`.  There are no hypotheses on `u`
or `v`. -/
theorem succ_val {u v : Fin (m + 3)} :
    v = u + 1 ↔ v.val = u.val + 1 ∨ (u.val = m + 2 ∧ v.val = 0) := by
  have hu := u.isLt
  have hv := v.isLt
  have h1 : (1 : Fin (m + 3)).val = 1 := rfl
  rw [Fin.ext_iff, Fin.val_add, h1]
  rcases Nat.lt_or_ge (u.val + 1) (m + 3) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : u.val + 1 = m + 3 := by omega
    rw [this, Nat.mod_self]; omega

/-- Adjacency in `cycleGraph (m + 3)`, read on values: `u` and `v` are adjacent exactly
when `v` is the successor of `u` (`v.val = u.val + 1`), or `u` is the successor of `v`
(`u.val = v.val + 1`), or they are the wrapping pair `0` and `m + 2` in either order.
There are no hypotheses on `u` or `v`. -/
theorem adj_val {u v : Fin (m + 3)} : (cycleGraph (m + 3)).Adj u v ↔
    v.val = u.val + 1 ∨ u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = m + 2) ∨
      (u.val = m + 2 ∧ v.val = 0) := by
  have h : v = u - 1 ↔ u = v + 1 := by
    constructor
    · rintro rfl; exact (sub_add_cancel _ _).symm
    · rintro rfl; exact (add_sub_cancel_right _ _).symm
  rw [ring_adj, h, succ_val, succ_val]
  tauto

/-- The weights `g 0, …, g (m + 2)` around the cycle: `g j` on the edge from `j` to `j + 1`, and
`g (m + 2)` on the edge from the last node to the start. -/
noncomputable def gw (g : ℕ → ℝ) : Sym2 (Fin (m + 3)) → ℝ :=
  Sym2.lift ⟨fun u v => if min u.val v.val = 0 ∧ max u.val v.val = m + 2 then g (m + 2)
    else g (min u.val v.val), fun u v => by simp only [min_comm, max_comm]⟩

/-- Unfolding `gw` on the edge `s(u, v)`: the weight is `g (m + 2)` when the edge is the
wrapping edge between the nodes with values `0` and `m + 2` (i.e. `min u.val v.val = 0`
and `max u.val v.val = m + 2`), and `g (min u.val v.val)` otherwise, i.e. `g j` on the edge
from `j` to `j + 1`.  There are no hypotheses on `g`, `u` or `v`; the equality is definitional. -/
theorem gw_mk (g : ℕ → ℝ) (u v : Fin (m + 3)) : gw g s(u, v) =
    if min u.val v.val = 0 ∧ max u.val v.val = m + 2 then g (m + 2) else g (min u.val v.val) := rfl

/-- Every edge weight of `gw g` is non-negative when all the listed weights are: if
`hg : ∀ j, 0 ≤ g j`, then `0 ≤ gw g e` for every edge `e`.  The hypothesis `hg` is the
only one; the proof splits on whether `e` is the wrapping edge. -/
theorem gw_nonneg {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (e : Sym2 (Fin (m + 3))) : 0 ≤ gw g e := by
  induction e using Sym2.ind with
  | _ u v => rw [gw_mk]; split_ifs <;> exact hg _

/-- The weight of a forward edge: if `h : v.val = u.val + 1`, then `gw g s(u, v) = g u.val`.
The hypothesis `h` excludes the wrapping edge (where `v.val = 0`), so `min u.val v.val =
u.val` and the definition of `gw` applies. -/
theorem gw_up (g : ℕ → ℝ) {u v : Fin (m + 3)} (h : v.val = u.val + 1) : gw g s(u, v) = g u.val := by
  have := v.isLt
  rw [gw_mk, ite_eq_right (by omega), show min u.val v.val = u.val by omega]

/-- The weight of a backward edge: if `h : u.val = v.val + 1`, then `gw g s(u, v) = g v.val`.
The edge `s(u, v)` is `s(v, u)` in `Sym2`, and `v` is the successor of `u` read the other
way, so this is `gw_up` applied to the swapped edge.  The hypothesis `h` is the only one. -/
theorem gw_down (g : ℕ → ℝ) {u v : Fin (m + 3)} (h : u.val = v.val + 1) :
    gw g s(u, v) = g v.val := by
  rw [Sym2.eq_swap, gw_up g h]

/-- The weight of the wrapping edge from `0` to `m + 2`: if `h : u.val = 0` and `h' : v.val = m + 2`, then `gw g s(u, v) = g (m + 2)`.  The hypotheses `h` and `h'` are the only ones; this is the `gw_mk` case where `min u.val v.val = 0` and `max u.val v.val = m + 2`. -/
theorem gw_last (g : ℕ → ℝ) {u v : Fin (m + 3)} (h : u.val = 0) (h' : v.val = m + 2) :
    gw g s(u, v) = g (m + 2) := by
  rw [gw_mk, ite_eq_left (by omega)]

/-- The weight of the wrapping edge from `m + 2` to `0`: if `h : u.val = m + 2` and `h' : v.val = 0`, then `gw g s(u, v) = g (m + 2)`.  The hypotheses `h` and `h'` are the only ones; as with `gw_last`, this is the `gw_mk` case where `min u.val v.val = 0` and `max u.val v.val = m + 2`. -/
theorem gw_last' (g : ℕ → ℝ) {u v : Fin (m + 3)} (h : u.val = m + 2) (h' : v.val = 0) :
    gw g s(u, v) = g (m + 2) := by
  rw [gw_mk, ite_eq_left (by omega)]

/-- The cycle with the weights `g` from the start `0`. -/
noncomputable abbrev cyc (m : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) : Instance :=
  cycInst (m + 3) (by omega) Fin.val Fin.val_injective (gw g) (gw_nonneg hg) 0

/-- A potential `F` is `1`-Lipschitz for the cycle weights `g`: if `h1` bounds `|F j - F (j + 1)|` by `g j` for every `j < m + 2` and `h2` bounds `|F 0 - F (m + 2)|` by `g (m + 2)` on the wrapping edge, then for adjacent `a b` in `cycleGraph (m + 3)` (`h`), `|F a.val - F b.val| ≤ gw g s(a, b)`.  The hypotheses are `h1`, `h2` and `h`. -/
theorem lip {g F : ℕ → ℝ} (h1 : ∀ j < m + 2, |F j - F (j + 1)| ≤ g j)
    (h2 : |F 0 - F (m + 2)| ≤ g (m + 2)) (a b : Fin (m + 3)) (h : (cycleGraph (m + 3)).Adj a b) :
    |F a.val - F b.val| ≤ gw g s(a, b) := by
  have ha := a.isLt
  have hb := b.isLt
  rcases adj_val.1 h with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [gw_up g h, h]; exact h1 _ (by omega)
  · rw [gw_down g h, h, abs_sub_comm]; exact h1 _ (by omega)
  · rw [gw_last g h h', h, h']; exact h2
  · rw [gw_last' g h h', h, h', abs_sub_comm]; exact h2

variable {g g' : ℕ → ℝ} {hg : ∀ j, 0 ≤ g j} {hg' : ∀ j, 0 ≤ g' j}

/-- The forward trip from `0` to `⟨j, hj⟩`: for `hj : j < m + 3`, there is a `Trip` in `cycleGraph (m + 3)` with weights `gw g` from `0` to `⟨j, hj⟩`, of weight `∑ i ∈ Finset.range j, g i`, visiting every `v` with `v.val ≤ j`.  The hypothesis `hj` is the only one. -/
theorem trip_up : ∀ (j : ℕ) (hj : j < m + 3), Trip (cycleGraph (m + 3)) (gw g) 0 ⟨j, hj⟩
    (∑ i ∈ Finset.range j, g i) (fun v => v.val ≤ j)
  | 0, hj => (Trip.refl _).mono (by simp) fun v hv => Fin.ext (by simpa using hv)
  | j + 1, hj => by
    have h1 := trip_up j (by omega)
    have h2 := Trip.edge (w := gw g) (G := cycleGraph (m + 3)) (a := ⟨j, by omega⟩)
      (b := ⟨j + 1, hj⟩) (adj_val.2 (Or.inl rfl))
    refine (h1.trans h2).mono ?_ ?_
    · rw [gw_up g rfl, Finset.sum_range_succ]
    · intro v hv
      rcases Nat.lt_or_ge j v.val with h | h
      · exact Or.inr (Or.inr (Fin.ext (by simp only; omega)))
      · exact Or.inl h

/-- The backward trip from `0` to `⟨m + 2 - j, _⟩`: for `hj : j < m + 2`, there is a `Trip` in `cycleGraph (m + 3)` with weights `gw g` from `0` to `⟨m + 2 - j, _⟩`, of weight `g (m + 2) + ∑ i ∈ Finset.range j, g (m + 1 - i)`, visiting every `v` with `m + 2 - j ≤ v.val`.  The hypothesis `hj` is the only one. -/
theorem trip_down : ∀ (j : ℕ) (hj : j < m + 2), Trip (cycleGraph (m + 3)) (gw g) 0
    ⟨m + 2 - j, by omega⟩ (g (m + 2) + ∑ i ∈ Finset.range j, g (m + 1 - i))
    (fun v => m + 2 - j ≤ v.val)
  | 0, hj => by
    have h2 := Trip.edge (w := gw g) (G := cycleGraph (m + 3)) (a := 0)
      (b := ⟨m + 2, by omega⟩) (adj_val.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    refine h2.mono ?_ ?_
    · rw [gw_last g rfl rfl]; simp
    · intro v hv; exact Or.inr (Fin.ext (by have := v.isLt; simp only; omega))
  | j + 1, hj => by
    have h1 := trip_down j (by omega)
    have e : m + 2 - j = m + 2 - (j + 1) + 1 := by omega
    have h2 := Trip.edge (w := gw g) (G := cycleGraph (m + 3)) (a := ⟨m + 2 - j, by omega⟩)
      (b := ⟨m + 2 - (j + 1), by omega⟩) (adj_val.2 (Or.inr (Or.inl e)))
    refine (h1.trans h2).mono ?_ ?_
    · rw [gw_down g e, Finset.sum_range_succ]
      show _ + g (m + 2 - (j + 1)) = _
      rw [show m + 2 - (j + 1) = m + 1 - j by omega]; ring
    · intro v hv
      rcases Nat.lt_or_ge v.val (m + 2 - j) with h | h
      · exact Or.inr (Or.inr (Fin.ext (by simp only; omega)))
      · exact Or.inl h

/-- A trip that visits every node bounds the optimum: if `h : Trip (cycleGraph (m + 3)) (gw g) 0 0 r S` and `hS` says `S v` holds for every `v`, then `opt (cyc m g hg) ≤ r`.  The hypotheses are `h` and `hS`; the underlying walk of `h` is a feasible tour for `cyc m g hg`. -/
theorem opt_le_trip {r : ℝ} {S : Fin (m + 3) → Prop}
    (h : Trip (cycleGraph (m + 3)) (gw g) 0 0 r S) (hS : ∀ v, S v) : opt (cyc m g hg) ≤ r := by
  obtain ⟨L, ⟨h1, h2, h3⟩, h4, h5⟩ := h
  rw [← h4]
  exact csInf_le ⟨0, by rintro _ ⟨Q, -, rfl⟩; exact walkWeight_nonneg (gw_nonneg hg) Q⟩
    ⟨L, ⟨h1, h2, h3, fun v => h5 v (hS v)⟩, rfl⟩

/-- The optimum is at most the weight of the cycle. -/
theorem opt_loop : opt (cyc m g hg) ≤ ∑ i ∈ Finset.range (m + 3), g i := by
  have h2 := Trip.edge (w := gw g) (G := cycleGraph (m + 3)) (a := ⟨m + 2, by omega⟩)
      (b := 0) (adj_val.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  refine opt_le_trip (((trip_up (m + 2) (by omega)).trans h2).mono ?_ fun v hv => hv) ?_
  · rw [gw_last' g rfl rfl, Finset.sum_range_succ _ (m + 2)]
  · intro v; exact Or.inl (by have := v.isLt; omega)

/-- The optimum is at most twice the weight of all edges but the `z`-th. -/
theorem opt_skip (z : ℕ) (hz : z < m + 2) : opt (cyc m g hg) ≤
    2 * (∑ i ∈ Finset.range z, g i + (g (m + 2) + ∑ i ∈ Finset.range (m + 1 - z), g (m + 1 - i))) := by
  have h1 := trip_up (m := m) (g := g) z (by omega)
  have h2 := trip_down (m := m) (g := g) (m + 1 - z) (by omega)
  refine opt_le_trip (((h1.trans h1.symm).trans (h2.trans h2.symm)).mono (by ring) fun v hv => hv) ?_
  intro v
  rcases Nat.lt_or_ge z v.val with h | h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (Or.inl h)

/-- The optimum is at most twice the weight of all edges but the last. -/
theorem opt_up : opt (cyc m g hg) ≤ 2 * ∑ i ∈ Finset.range (m + 2), g i := by
  have h1 := trip_up (m := m) (g := g) (m + 2) (by omega)
  refine opt_le_trip ((h1.trans h1.symm).mono (by ring) fun v hv => hv) ?_
  intro v; exact Or.inl (by have := v.isLt; omega)

/-- Congruence of `gw` on one edge: if `h1 : g (m + 2) = g' (m + 2)` and `h2 : g (min u.val v.val) = g' (min u.val v.val)`, then `gw g s(u, v) = gw g' s(u, v)`.  The hypotheses `h1` and `h2` cover the two cases of `gw_mk`: the wrapping edge and the edge from `min u.val v.val`. -/
theorem gw_congr {u v : Fin (m + 3)} (h1 : g (m + 2) = g' (m + 2))
    (h2 : g (min u.val v.val) = g' (min u.val v.val)) : gw g s(u, v) = gw g' s(u, v) := by
  rw [gw_mk, gw_mk, h1, h2]

/-- A finished walk is a closed segment: if `h0` says `h` starts at `0` and is a chain in `cycleGraph (m + 3)`, and `hd : Done (cyc m g hg) h` (so `h` ends at the start `0`), then `Seg (cycleGraph (m + 3)) h 0 0`.  The hypotheses are `h0` and `hd`. -/
theorem seg_of_done {h : List (Fin (m + 3))} (h0 : h.head? = some 0 ∧ h.IsChain (cycleGraph (m + 3)).Adj)
    (hd : Done (cyc m g hg) h) : Seg (cycleGraph (m + 3)) h 0 0 := by
  refine ⟨h0.1, ?_, h0.2⟩
  have h1 : h.getLastD 0 = 0 := hd.1
  cases h with
  | nil => simp at h0
  | cons a l =>
    rw [List.getLastD_cons] at h1
    rw [List.getLast?_cons, ← List.getLastD_eq_getLast?, h1]

/-- The optimum is positive if every closed walk through all nodes has weight at least `r > 0`. -/
theorem admitted_of {r : ℝ} (hr : 0 < r) (H : ∀ L, Seg (cycleGraph (m + 3)) L 0 0 → (∀ v, v ∈ L) →
    r ≤ walkWeight (gw g) L) : Admitted (cyc m g hg) := by
  refine ⟨isCycle_cycInst _ _ _ _ _ _ _, lt_of_lt_of_le hr ?_⟩
  obtain ⟨P0, hP0⟩ := exists_tour (cyc m g hg)
  refine le_csInf ⟨_, P0, hP0, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  exact H P ⟨hP.1, hP.2.1, hP.2.2.1⟩ hP.2.2.2

/-! ## Two cycles that the agent cannot tell apart -/

/-- The views of two cycles agree when their edge weights agree on the visited walk: if `H` says `gw g s(u, v) = gw g' s(u, v)` whenever `u ∈ h` and `u` and `v` are adjacent in `cycleGraph (m + 3)`, then `(cyc m g hg).view h = (cyc m g' hg').view h`.  The hypothesis `H` is the only one; both views have the same walk, and `known` agrees on the edges incident to `h`. -/
theorem view_congr {h : List (Fin (m + 3))}
    (H : ∀ u ∈ h, ∀ v, (cycleGraph (m + 3)).Adj u v → gw g s(u, v) = gw g' s(u, v)) :
    (cyc m g hg).view h = (cyc m g' hg').view h := by
  have hk : ((cyc m g hg).view h).known = ((cyc m g' hg').view h).known := by
    funext a b
    simp only [Instance.view]
    refine congrArg _ (funext fun u => congrArg _ (funext fun v => ?_))
    by_cases hc : (u ∈ h ∨ v ∈ h) ∧ (cycleGraph (m + 3)).Adj u v
    · refine (ite_eq_left hc).trans (Eq.trans ?_ (ite_eq_left hc).symm)
      rcases hc.1 with h1 | h1
      · exact congrArg some (H u h1 v hc.2)
      · refine congrArg some ?_
        show gw g s(u, v) = gw g' s(u, v)
        rw [Sym2.eq_swap, H v h1 u hc.2.symm]
    · exact (ite_eq_right hc).trans (ite_eq_right hc).symm
  have e : ∀ v v' : View, v.walk = v'.walk → v.known = v'.known → v = v' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h1 h2; cases h1; cases h2; rfl
  exact e _ _ rfl hk

/-- A move depends only on the walk, the choice `o`, and `Done` and `node`, which are the same for `cyc m g hg` and `cyc m g' hg'`: for every `o` and `h`, `move (cyc m g hg) o h = move (cyc m g' hg') o h`.  There are no hypotheses. -/
theorem move_congr (o : Option ℕ) (h : List (Fin (m + 3))) :
    move (cyc m g hg) o h = move (cyc m g' hg') o h := by
  unfold move
  have hn : (cyc m g hg).node = (cyc m g' hg').node := by
    funext a; unfold Instance.node; rfl
  by_cases hd : Done (cyc m g hg) h
  · have hd' : Done (cyc m g' hg') h := hd
    rw [ite_eq_left hd, ite_eq_left hd']
  · have hd' : ¬ Done (cyc m g' hg') h := hd
    rw [ite_eq_right hd, ite_eq_right hd', hn]
    cases o.bind (cyc m g' hg').node <;> rfl

/-- The coupling step: if `H` says `gw g s(u, v) = gw g' s(u, v)` whenever `u` and `v` are adjacent in `cycleGraph (m + 3)` and `D u = false`, then for every `k` and every `f` that is unchanged by appending a node once `h` already contains a node `x` with `D x = true`, `E R (cyc m g hg) k f = E R (cyc m g' hg') k f`.  The hypotheses are `H` and the stability condition on `f`; before the first visit to `D` the two cycles are indistinguishable (`view_congr`, `move_congr`), and afterwards `f` does not change. -/
theorem couple_aux (R : RAlgorithm) (D : Fin (m + 3) → Bool)
    (H : ∀ u v, (cycleGraph (m + 3)).Adj u v → D u = false → gw g s(u, v) = gw g' s(u, v)) (k : ℕ) :
    ∀ f : List (Fin (m + 3)) → ℝ, (∀ h v, (∃ x ∈ h, D x = true) → f (h ++ [v]) = f h) →
      E R (cyc m g hg) k f = E R (cyc m g' hg') k f := by
  induction k with
  | zero => intro f _; rfl
  | succ k ih =>
    intro f hf
    have hc : ∀ (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (h : List (Fin (m + 3))), (∃ x ∈ h, D x = true) →
        T R (cyc m g hg) f h = f h := by
      intro g hg h hx
      refine T_const (I := cyc m g hg) h f _ fun o => ?_
      rcases move_cases (cyc m g hg) o h with h1 | ⟨v, _, _, h1⟩
      · rw [h1]
      · rw [h1]; exact hf h v hx
    have h1 : T R (cyc m g hg) f = T R (cyc m g' hg') f := by
      funext h
      by_cases hx : ∃ x ∈ h, D x = true
      · rw [hc g hg h hx]; exact (hc g' hg' h hx).symm
      · unfold T
        have hv := view_congr (hg := hg) (hg' := hg') (h := h) fun u hu v huv => H u v huv (by
          by_contra h2; exact hx ⟨u, hu, by simpa using h2⟩)
        rw [hv]
        refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
        exact congrArg (fun l => q.1 * f l) (move_congr q.2 h)
    rw [E_succ, E_succ, h1]
    apply ih
    intro h v hx
    rw [← h1]
    refine (hc g hg (h ++ [v]) ?_).trans ((hf h v hx).trans (hc g hg h hx).symm)
    obtain ⟨x, hx, h2⟩ := hx
    exact ⟨x, List.mem_append_left _ hx, h2⟩

/-- **Coupling**: if two cycles agree at every node outside `D`, then the first visit to `D` has the
same distribution in both. -/
theorem couple (R : RAlgorithm) (D : Fin (m + 3) → Bool)
    (H : ∀ u v, (cycleGraph (m + 3)).Adj u v → D u = false → gw g s(u, v) = gw g' s(u, v)) (k : ℕ)
    (φ : Option (Fin (m + 3)) → ℝ) :
    E R (cyc m g hg) k (fun h => φ (h.find? D)) = E R (cyc m g' hg') k (fun h => φ (h.find? D)) := by
  refine couple_aux R D H k _ ?_
  rintro h v ⟨x, hx, h1⟩
  have : (h.find? D).isSome := List.find?_isSome.2 ⟨x, hx, h1⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 this
  simp only [List.find?_append, hy, Option.some_or]

/-- The cost in the model, on an admitted instance with optimum at most `U`. -/
theorem expected_le {R : RAlgorithm} {I : Instance} (hA : Admitted I) {U ρ : ℝ} (hU : opt I ≤ U)
    (h : model_cycles_randomized.cost R I < ρ) : expected R I ≤ ρ * U := by
  have h1 : model_cycles_randomized.cost R I = expected R I / opt I := ite_eq_left hA
  rw [h1, div_lt_iff₀ hA.2] at h
  have h2 : 0 ≤ expected R I := expected_nonneg
  have h3 : 0 < ρ := by
    by_contra h4
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h4) hA.2.le
    linarith
  exact h.le.trans (mul_le_mul_of_nonneg_left hU h3.le)

/-! ## Forward-greedy algorithms on the light edges -/

/-- What `Nbr` means on a cycle: `((cyc m g hg).view h).Nbr a b` holds exactly when there are nodes `u v : Fin (m + 3)` with `u.val = a` and `v.val = b`, at least one of `u`, `v` in `h`, and `u` and `v` adjacent in `cycleGraph (m + 3)`.  There are no hypotheses on `h`, `a` or `b`. -/
theorem nbr_iff (h : List (Fin (m + 3))) (a b : ℕ) : ((cyc m g hg).view h).Nbr a b ↔
    ∃ u v : Fin (m + 3), u.val = a ∧ v.val = b ∧ (u ∈ h ∨ v ∈ h) ∧ (cycleGraph (m + 3)).Adj u v := by
  constructor
  · intro hn
    unfold View.Nbr at hn
    simp only [Instance.view] at hn
    cases ha : (cyc m g hg).node a with
    | none => simp [ha] at hn
    | some u =>
      cases hb : (cyc m g hg).node b with
      | none => simp [ha, hb] at hn
      | some v =>
        simp only [ha, hb, Option.bind_some] at hn
        split_ifs at hn with hc
        · exact ⟨u, v, Instance.node_eq_some.1 ha, Instance.node_eq_some.1 hb, hc.1, hc.2⟩
        · simp at hn
  · rintro ⟨u, v, rfl, rfl, h1, h2⟩
    unfold View.Nbr
    have := Instance.view_known_label (I := cyc m g hg) h u v
    refine (congrArg Option.isSome this).trans ?_
    rw [ite_eq_left ⟨h1, h2⟩]; rfl

/-- The weight recorded by the view at `h` for the adjacent nodes `u` and `v` is the actual edge weight: given `h1 : u ∈ h` and `h2 : (cycleGraph (m + 3)).Adj u v`, `((cyc m g hg).view h).wt u.val v.val = gw g s(u, v)`. -/
theorem wt_eq (h : List (Fin (m + 3))) (u v : Fin (m + 3)) (h1 : u ∈ h)
    (h2 : (cycleGraph (m + 3)).Adj u v) : ((cyc m g hg).view h).wt u.val v.val = gw g s(u, v) := by
  unfold View.wt
  have := Instance.view_known_label (I := cyc m g hg) h u v
  refine (congrArg (fun o => Option.getD o 0) this).trans ?_
  rw [ite_eq_left ⟨Or.inl h1, h2⟩]; rfl

/-- After the first `j` edges, the step is a decision with `direct = j + 1` and `b ≤ a + d`, if the
edge ahead is not heavier than the last edge of the cycle. -/
theorem greedy_step {h : List (Fin (m + 3))} {j : ℕ} (hh : h.map Fin.val = List.range (j + 1))
    (h1 : 1 ≤ j) (hj : j < m + 1) (hw : g j ≤ g (m + 2)) :
    ∃ a b d back, ((cyc m g hg).view h).step = .test a b d (some (j + 1)) back ∧ b ≤ a + d := by
  have hmem : ∀ u : Fin (m + 3), u ∈ h ↔ u.val < j + 1 := by
    intro u
    rw [← List.mem_range, ← hh, List.mem_map]
    exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨v, h, e⟩ => Fin.ext e ▸ h⟩
  have hW : ((cyc m g hg).view h).walk = List.range (j + 1) := hh
  have hcur : ((cyc m g hg).view h).cur = j := by
    unfold View.cur; rw [hW, List.range_succ, List.getLastD_concat]
  have hstart : ((cyc m g hg).view h).start = 0 := by
    unfold View.start; rw [hW, List.range_succ_eq_map]; rfl
  have aj : (cycleGraph (m + 3)).Adj ⟨j, by omega⟩ ⟨j + 1, by omega⟩ := adj_val.2 (Or.inl rfl)
  have a0 : (cycleGraph (m + 3)).Adj (0 : Fin (m + 3)) ⟨m + 2, by omega⟩ :=
    adj_val.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have mj : (⟨j, by omega⟩ : Fin (m + 3)) ∈ h := (hmem _).2 (by simp)
  have m0 : (0 : Fin (m + 3)) ∈ h := (hmem _).2 (by simp)
  have nj : ((cyc m g hg).view h).Nbr j (j + 1) := (nbr_iff _ _ _).2 ⟨_, _, rfl, rfl, Or.inl mj, aj⟩
  have n0 : ((cyc m g hg).view h).Nbr 0 (m + 2) := (nbr_iff _ _ _).2 ⟨_, _, rfl, rfl, Or.inl m0, a0⟩
  have uj : ((cyc m g hg).view h).unvisitedNbr j = some (j + 1) := by
    refine unvisitedNbr_eq_some ⟨nj, by rw [hW]; simp⟩ ?_
    rintro n hn ⟨_, h2⟩
    exact h2 (by rw [hW]; exact List.mem_range.2 hn)
  have u0 : ((cyc m g hg).view h).unvisitedNbr 0 = some (m + 2) := by
    refine unvisitedNbr_eq_some ⟨n0, by rw [hW]; simp; omega⟩ ?_
    rintro n hn ⟨h3, h2⟩
    rw [hW, List.mem_range] at h2
    obtain ⟨u, v, e1, e2, _, h4⟩ := (nbr_iff _ _ _).1 h3
    have := adj_val.1 h4
    omega
  have fj : ((cyc m g hg).view h).Frontier j :=
    ⟨by rw [hW]; simp, j + 1, nj, by rw [hW]; simp⟩
  have f0 : ((cyc m g hg).view h).Frontier 0 :=
    ⟨by rw [hW]; simp, m + 2, n0, by rw [hW]; simp; omega⟩
  have hex : ∃ x, ((cyc m g hg).view h).Frontier x ∧ x ≠ ((cyc m g hg).view h).cur :=
    ⟨0, f0, by rw [hcur]; omega⟩
  have hfind : Nat.find hex = 0 := (Nat.find_eq_zero hex).2 ⟨f0, by rw [hcur]; omega⟩
  have hs : ((cyc m g hg).view h).step = .test
      (((cyc m g hg).view h).dist j 0) (((cyc m g hg).view h).wt j (j + 1))
      (((cyc m g hg).view h).dist 0 0 + ((cyc m g hg).view h).wt 0 (m + 2)) (some (j + 1))
      (((cyc m g hg).view h).toward 0) := by
    have hdx : (if h' : ∃ x, ((cyc m g hg).view h).Frontier x ∧ x ≠ ((cyc m g hg).view h).cur then
        Nat.find h' else ((cyc m g hg).view h).cur) = 0 := (dite_eq_left hex).trans hfind
    unfold View.step
    rw [ite_eq_right (not_not.2 ⟨j, fj⟩), ite_eq_right (by rw [hW]; simp; omega),
      ite_eq_right (by rw [hcur, hW, List.range_succ, List.dropLast_concat]; simp)]
    simp only [hdx]
    simp only [hcur, hstart, uj, u0, Option.getD_some]
  refine ⟨_, _, _, _, hs, ?_⟩
  have e1 := wt_eq (g := g) (hg := hg) h _ _ mj aj
  have e2 := wt_eq (g := g) (hg := hg) h _ _ m0 a0
  rw [gw_up g rfl] at e1
  rw [gw_last g rfl rfl] at e2
  have e3 := dist_nonneg (cyc m g hg) h j 0
  have e4 := dist_nonneg (cyc m g hg) h 0 0
  simp only [Fin.val_zero] at e1 e2
  rw [e1, e2]; linarith

/-- **The walks of a forward-greedy algorithm** on a cycle with `m` light edges: the first move is to
the last node, or the walk is still on the light edges, or it reached node `m` before the nodes
`m + 1` and `m + 2`. -/
theorem greedy_inv {R : RAlgorithm} (hR : ForwardGreedy R) (hm : 1 ≤ m)
    (hw : ∀ j < m, g j ≤ g (m + 2)) (k : ℕ) : ∀ x ∈ law R (cyc m g hg) k, x.1 ≠ 0 →
      (x.2.find? (fun u : Fin (m + 3) => decide (u.val ≠ 0)) = some ⟨m + 2, by omega⟩ ∨
        (∃ j ≤ m, x.2.map Fin.val = List.range (j + 1)) ∨
        (⟨m, by omega⟩ : Fin (m + 3)) ∈ x.2.takeWhile (fun u => !decide (m < u.val))) := by
  refine law_inv (I := cyc m g hg) (fun h : List (Fin (m + 3)) =>
      (h.find? (fun u : Fin (m + 3) => decide (u.val ≠ 0)) = some ⟨m + 2, by omega⟩ ∨
        (∃ j ≤ m, h.map Fin.val = List.range (j + 1)) ∨
        (⟨m, by omega⟩ : Fin (m + 3)) ∈ h.takeWhile (fun u => !decide (m < u.val))))
    (Or.inr (Or.inl ⟨0, by omega, rfl⟩)) ?_ k
  rintro k ⟨p, h⟩ hx hp hJ q hq hq0
  rcases move_cases (cyc m g hg) q.2 h with h1 | ⟨v, hv, ha, h1⟩
  · show _ ∨ _; simp only [h1]; exact hJ
  simp only [h1]
  rcases hJ with h2 | ⟨j, hj, h2⟩ | h2
  · left; simp only at h2; rw [List.find?_append, h2]; rfl
  · simp only at h2
    have hlast : (h.getLastD 0).val = j := by
      rcases List.eq_nil_or_concat h with rfl | ⟨l, x, rfl⟩
      · simp [List.range_succ] at h2
      · rw [List.concat_eq_append, List.map_append, List.range_succ] at h2
        have := List.append_inj_right' h2 rfl
        rw [List.concat_eq_append, List.getLastD_concat]
        simpa using this
    have hadj := adj_val.1 ha
    have ha' : v.val = (h.getLastD 0).val + 1 ∨ (h.getLastD 0).val = v.val + 1 ∨
      ((h.getLastD 0).val = 0 ∧ v.val = m + 2) ∨ ((h.getLastD 0).val = m + 2 ∧ v.val = 0) := hadj
    rw [hlast] at ha'
    have hup : v.val = j + 1 → j < m → ∃ j ≤ m, (h ++ [v]).map Fin.val = List.range (j + 1) := by
      intro e hjm
      exact ⟨j + 1, hjm, by rw [List.map_append, h2, List.range_succ (n := j + 1), ← e]; rfl⟩
    have hsm : ∀ u ∈ h, u.val < j + 1 := by
      intro u hu
      rw [← List.mem_range, ← h2]; exact List.mem_map_of_mem hu
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rcases ha' with e | e | e | e
      · exact Or.inr (Or.inl (hup e (by omega)))
      · omega
      · left
        rw [List.find?_append, List.find?_eq_none.2 (by
          intro u hu; have := hsm u hu; simp only [decide_eq_true_eq]; omega)]
        have hv2 : v = ⟨m + 2, by omega⟩ := Fin.ext e.2
        rw [hv2]; simp
      · omega
    · rcases Nat.lt_or_ge j m with hjm | hjm
      · obtain ⟨a, b, d, back, h3, h4⟩ := greedy_step (g := g) (hg := hg) h2 h0 (by omega) (hw j hjm)
        have h5 := hR (cyc m g hg) (isCycle_cycInst _ _ _ _ _ _ _) k p h hx hp a b d _ back h3 h4 q hq hq0
        rw [h5] at hv
        have h6 : j + 1 = v.val := Option.some.inj hv
        exact Or.inr (Or.inl (hup h6.symm hjm))
      · right; right
        obtain rfl : j = m := by omega
        rw [List.takeWhile_append_of_pos (by intro u hu; have := hsm u hu; simp; omega)]
        apply List.mem_append_left
        have : j ∈ h.map Fin.val := by rw [h2]; simp
        obtain ⟨u, hu, e⟩ := List.mem_map.1 this
        have e' : u = ⟨j, by omega⟩ := Fin.ext e
        exact e' ▸ hu
  · right; right
    simp only at h2
    rw [List.takeWhile_append]
    split_ifs with hl
    · exact List.mem_append_left _ ((List.takeWhile_prefix _).subset h2)
    · exact h2

end Cyc

/-- `1` if the first visit to `D` is at `v`, and `0` otherwise. -/
noncomputable def ind {α : Type} (D : α → Bool) (v : α) (h : List α) : ℝ :=
  if h.find? D = some v then 1 else 0

/-- The indicator `ind D v h` is nonnegative: it is `1` when `h.find? D = some v` and `0` otherwise. No hypotheses are needed. -/
theorem ind_nonneg {α : Type} (D : α → Bool) (v : α) (h : List α) : 0 ≤ ind D v h := by
  unfold ind; split_ifs <;> norm_num

/-- The indicator `ind D v h` is at most `1`: it is `1` when `h.find? D = some v` and `0` otherwise. No hypotheses are needed. -/
theorem ind_le {α : Type} (D : α → Bool) (v : α) (h : List α) : ind D v h ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- Expectation is affine: for the algorithm `R`, instance `I` and horizon `k`, `E R I k (fun h => c + b * f h + b' * g h) = c + b * E R I k f + b' * E R I k g`, for arbitrary constants `c b b'` and functions `f g`. No hypotheses are needed. -/
theorem E_aff (R : RAlgorithm) (I : Instance) (k : ℕ) (c b b' : ℝ) (f g : List (Fin I.n) → ℝ) :
    E R I k (fun h => c + b * f h + b' * g h) = c + b * E R I k f + b' * E R I k g := by
  have h1 := E_lin (R := R) (I := I) k c b (fun _ => 1) f
  have h2 := E_lin (R := R) (I := I) k 1 b' (fun h => c * 1 + b * f h) g
  rw [h1, E_const] at h2
  simpa using h2

/-- The expected value of the indicator `ind D v` lies in `[0, 1]`: `0 ≤ E R I k (ind D v) ∧ E R I k (ind D v) ≤ 1`, from `ind_nonneg`, `ind_le`, monotonicity of `E`, and `E_const`. No hypotheses are needed. -/
theorem E_ind (R : RAlgorithm) (I : Instance) (k : ℕ) (D : Fin I.n → Bool) (v : Fin I.n) :
    0 ≤ E R I k (ind D v) ∧ E R I k (ind D v) ≤ 1 := by
  constructor
  · have := E_mono (R := R) (I := I) k (f := fun _ => 0) (g := ind D v) fun x _ _ => ind_nonneg _ _ _
    rwa [E_const] at this
  · have := E_mono (R := R) (I := I) k (f := ind D v) (g := fun _ => 1) fun x _ _ => ind_le _ _ _
    rwa [E_const] at this

/-- The probability that the first visit to `D` is at `v` is the same in two cycles that agree outside
`D`. -/
theorem couple_ind {m : ℕ} {g g' : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (hg' : ∀ j, 0 ≤ g' j) (R : RAlgorithm)
    (D : Fin (m + 3) → Bool)
    (H : ∀ u v, (cycleGraph (m + 3)).Adj u v → D u = false → gw g s(u, v) = gw g' s(u, v)) (k : ℕ)
    (v : Fin (m + 3)) : E R (cyc m g hg) k (ind D v) = E R (cyc m g' hg') k (ind D v) := by
  have e : ind D v = fun h => (fun o : Option (Fin (m + 3)) => if o = some v then (1 : ℝ) else 0)
      (h.find? D) := by
    funext h; unfold ind; congr
  rw [e]
  exact couple (hg := hg) (hg' := hg') R D H k fun o => if o = some v then (1 : ℝ) else 0

/-- The expected cost from a bound on the finished walks that is affine in two indicators. -/
theorem cost_ge {m : ℕ} {g : ℕ → ℝ} {hg : ∀ j, 0 ≤ g j} {R : RAlgorithm}
    (hR : RSolves R (cyc m g hg)) (c b b' : ℝ) (D D' : Fin (m + 3) → Bool) (v v' : Fin (m + 3))
    (hX : ∀ k, ∀ x ∈ law R (cyc m g hg) k, x.1 ≠ 0 → Seg (cycleGraph (m + 3)) x.2 0 0 →
      (∀ u, u ∈ x.2) → c + b * ind D v x.2 + b' * ind D' v' x.2 ≤ walkWeight (gw g) x.2)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, c + b * E R (cyc m g hg) k (ind D v) +
      b' * E R (cyc m g hg) k (ind D' v') - η ≤ expected R (cyc m g hg) := by
  have h := expected_ge hR (fun h => c + b * ind D v h + b' * ind D' v' h) (|c| + |b| + |b'|) (by
    intro h
    have h1 := ind_nonneg D v h
    have h2 := ind_nonneg D' v' h
    have h3 := ind_le D v h
    have h4 := ind_le D' v' h
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self b) h1
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self b') h2
    have h7 := mul_le_mul_of_nonneg_left h3 (abs_nonneg b)
    have h8 := mul_le_mul_of_nonneg_left h4 (abs_nonneg b')
    have h9 := le_abs_self c
    show c + b * ind D v h + b' * ind D' v' h ≤ _
    linarith) (fun k x hx h0 hd => hX k x hx h0 (seg_of_done (law_walk k x hx h0) hd) hd.2) hη
  filter_upwards [h] with k hk
  rwa [E_aff] at hk

/-- Facts about `Real.sqrt 2`: it is greater than `1`, less than `3 / 2`, and its square is `2`. No hypotheses are needed. -/
theorem sqrt2_facts : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 ∧ Real.sqrt 2 * Real.sqrt 2 = 2 := by
  refine ⟨?_, ?_, Real.mul_self_sqrt (by norm_num)⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## The lower bound for every algorithm ([Baligacs2026Randomization] Theorem 3) -/

section Three

/-- The cycle `(1, a, b, 1)`. -/
def g3 (a b : ℝ) (j : ℕ) : ℝ := if j = 1 then a else if j = 2 then b else 1

/-- The edge-weight function `g3 a b` is nonnegative at every `j`, given `ha : 0 ≤ a` and `hb : 0 ≤ b`: its values are `a` at `j = 1`, `b` at `j = 2`, and `1` elsewhere. -/
theorem g3_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) : 0 ≤ g3 a b j := by
  unfold g3; split_ifs <;> first | assumption | norm_num

/-- A function of the nodes `0, 1, 2, 3`, with value `0` at the start. -/
def F3 (p q r : ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else if j = 1 then p else if j = 2 then q else r

/-- The function `F3 p q r` is Lipschitz for `g3 a b` on adjacent nodes `u v` of `cycleGraph (1 + 3)`: `|F3 p q r u.val - F3 p q r v.val| ≤ gw (g3 a b) s(u, v)`. The hypotheses bound the successive differences of `F3` (values `0, p, q, r` at `0, 1, 2, 3`): `h1 : |p| ≤ 1`, `h2 : |p - q| ≤ a`, `h3 : |q - r| ≤ b`, and `h4 : |r| ≤ 1`. -/
theorem lip3 {a b p q r : ℝ} (h1 : |p| ≤ 1) (h2 : |p - q| ≤ a) (h3 : |q - r| ≤ b) (h4 : |r| ≤ 1)
    (u v : Fin (1 + 3)) (h : (cycleGraph (1 + 3)).Adj u v) :
    |F3 p q r u.val - F3 p q r v.val| ≤ gw (g3 a b) s(u, v) := by
  refine lip ?_ ?_ u v h
  · intro j hj
    interval_cases j
    · simpa [F3, g3] using h1
    · simpa [F3, g3] using h2
    · simpa [F3, g3] using h3
  · simpa [F3, g3] using h4

/-- `D23 u` is `true` exactly when `2 ≤ u.val`, i.e. for the nodes `2` and `3` of `Fin (1 + 3)`. -/
abbrev D23 (u : Fin (1 + 3)) : Bool := decide (2 ≤ u.val)
/-- `D12 u` is `true` exactly when `u.val = 1 ∨ u.val = 2`, i.e. for the nodes `1` and `2` of `Fin (1 + 3)`. -/
abbrev D12 (u : Fin (1 + 3)) : Bool := decide (u.val = 1 ∨ u.val = 2)
/-- The node `1 : Fin (1 + 3)`. -/
abbrev n1 : Fin (1 + 3) := ⟨1, by omega⟩
/-- The node `2 : Fin (1 + 3)`. -/
abbrev n2 : Fin (1 + 3) := ⟨2, by omega⟩
abbrev n3 : Fin (1 + 3) := ⟨3, by omega⟩

variable {x : ℝ} {h : List (Fin (1 + 3))}

/-- On `(1, x, 0, 1)`: a finished walk weighs at least `4`, and `2 + x` if it crosses the heavy edge
before it visits node `3`. -/
theorem cost_right (hx : 2 ≤ x) (hs : Seg (cycleGraph (1 + 3)) h 0 0) (hc : ∀ v, v ∈ h) :
    4 + (x - 2) * ind D23 n2 h ≤ walkWeight (gw (g3 x 0)) h := by
  have hL := lip3 (a := x) (b := 0) (p := 1) (q := -1) (r := -1) (by norm_num) (by norm_num; exact hx)
    (by norm_num) (by norm_num)
  unfold ind
  split_ifs with hi
  · obtain ⟨u, L₁, L₂, h1, h2, h3, h4, h5⟩ := first_hit (w := gw (g3 x 0)) hs (by decide) hi
    have hu : u.val = 1 := by
      have := adj_val.1 h2
      simp only [decide_eq_false_iff_not] at h1
      simp only at this; omega
    have e1 := seg_lip hL h3
    have e2 := seg_lip hL h4
    rw [h5, gw_up _ (by simp only [hu]), hu]
    rw [hu] at e1
    simp [F3] at e1 e2
    simp only [g3, ite_true]
    linarith
  · have := seg_closed hL hs (hc n1) (hc n3)
    simp [F3] at this
    norm_num at this
    linarith

/-- The mirror image, on `(1, 0, x, 1)`. -/
theorem cost_left (hx : 2 ≤ x) (hs : Seg (cycleGraph (1 + 3)) h 0 0) (hc : ∀ v, v ∈ h) :
    4 + (x - 2) * ind D12 n2 h ≤ walkWeight (gw (g3 0 x)) h := by
  have hL := lip3 (a := 0) (b := x) (p := 1) (q := 1) (r := -1) (by norm_num) (by norm_num)
    (by norm_num; exact hx) (by norm_num)
  unfold ind
  split_ifs with hi
  · obtain ⟨u, L₁, L₂, h1, h2, h3, h4, h5⟩ := first_hit (w := gw (g3 0 x)) hs (by decide) hi
    have hu : u.val = 3 := by
      have := adj_val.1 h2
      simp only [decide_eq_false_iff_not] at h1
      simp only at this; omega
    have e1 := seg_lip hL h3
    have e2 := seg_lip hL h4
    rw [h5, gw_down _ (by simp only [hu])]
    rw [hu] at e1
    simp [F3] at e1 e2
    simp only [g3]
    norm_num
    linarith
  · have := seg_closed hL hs (hc n1) (hc n3)
    simp [F3] at this
    norm_num at this
    linarith

/-- If the first visit to `D ∋ 2` is not at node `2`, then the other node of `D` comes before `2`. -/
theorem before_two {D : Fin (1 + 3) → Bool} {t l : List (Fin (1 + 3))} {y : Fin (1 + 3)}
    (hD : ∀ u, D u = true → u = n2 ∨ u = y) (h2 : D n2 = true) (ht : n2 ∉ t)
    (hi : ¬ (t ++ n2 :: l).find? D = some n2) : y ∈ t := by
  by_contra hy
  apply hi
  rw [List.find?_append, List.find?_eq_none.2 (by
    intro u hu h3
    rcases hD u h3 with rfl | rfl
    · exact ht hu
    · exact hy hu)]
  simp [h2]

/-- On `(1, x, x, 1)`: a finished walk weighs at least `2 + 2x`, and `4 + 2x` if it turns back at the
first heavy edge. -/
theorem cost_both (hx : 2 ≤ x) (hs : Seg (cycleGraph (1 + 3)) h 0 0) (hc : ∀ v, v ∈ h) :
    4 + 2 * x + (-2) * ind D23 n2 h + (-2) * ind D12 n2 h ≤ walkWeight (gw (g3 x x)) h := by
  have hL := lip3 (a := x) (b := x) (p := 1) (q := 1 + x) (r := 1) (by norm_num)
    (by rw [abs_sub_comm, abs_of_nonneg] <;> linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
    (by norm_num)
  have hM := lip3 (a := x) (b := x) (p := 1) (q := 0) (r := -1) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have hbase := seg_closed hL hs (hc 0) (hc n2)
  have hx0 : |(-x) + (-1)| = 1 + x := by rw [abs_of_nonpos] <;> linarith
  have hx1 : |(1 : ℝ) + x| = 1 + x := abs_of_nonneg (by linarith)
  have hx2 : |x| = x := abs_of_nonneg (by linarith)
  have hb : 2 + 2 * x ≤ walkWeight (gw (g3 x x)) h := by
    simp [F3, hx0] at hbase; linarith
  unfold ind
  by_cases h1 : h.find? D23 = some n2
  · rw [ite_eq_left h1]; split_ifs <;> linarith
  by_cases h2 : h.find? D12 = some n2
  · rw [ite_eq_left h2]; split_ifs; linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := fun u : Fin (1 + 3) => decide (u = n2)).2 ⟨n2, hc n2, by simp⟩)
  obtain rfl : v = n2 := by simpa using List.find?_some hv
  obtain ⟨l, hl⟩ := find_split hv
  set t := h.takeWhile (fun u => !decide (u = n2)) with ht
  have h0 : n2 ∉ t := by
    intro h3
    have := List.all_eq_true.1 (List.all_takeWhile (p := fun u => !decide (u = n2)) (l := h)) _ h3
    simp at this
  rw [hl] at h1 h2 hs ⊢
  have a3 : n3 ∈ t := before_two (D := D23) (by decide) (by decide) h0 h1
  have a1 : n1 ∈ t := before_two (D := D12) (by decide) (by decide) h0 h2
  obtain ⟨s1, s2⟩ := seg_split hs
  obtain ⟨P, Q, S, e0, e1⟩ := seg_mem2 (w := gw (g3 x x)) s1 (List.mem_append_left _ a1)
    (List.mem_append_left _ a3)
  rw [ww_split, e0]
  have k4 := seg_lip hL s2
  simp [F3, hx1] at k4
  rcases e1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
  · have k1 := seg_lip hM p1
    have k2 := seg_lip hM p2
    have k3 := seg_lip hL p3
    simp [F3, hx2] at k1 k2 k3
    norm_num at k2
    linarith

/-- **Every randomized algorithm** has a ratio of at least `1 + √2/(8 + 3√2)`: its expected costs on the
three cycles cannot all be smaller. -/
theorem lower_all : RNeeds model_cycles_randomized (1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2)) := by
  intro R hsol ε hε
  by_contra hcon
  have hcost : ∀ I, model_cycles_randomized.cost R I < 1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2) - ε :=
    fun I => lt_of_not_ge fun h => hcon ⟨I, h⟩
  have hS : ∀ I, Admitted I → RSolves R I := hsol
  obtain ⟨q1, q2, q3⟩ := sqrt2_facts
  set q := Real.sqrt 2
  obtain ⟨x, hx⟩ : ∃ x, x = 2 + 2 * q := ⟨_, rfl⟩
  have x2 : 2 ≤ x := by linarith
  have gR : ∀ j, 0 ≤ g3 x 0 j := g3_nonneg (by linarith) le_rfl
  have gL : ∀ j, 0 ≤ g3 0 x j := g3_nonneg le_rfl (by linarith)
  have gB : ∀ j, 0 ≤ g3 x x j := g3_nonneg (by linarith) (by linarith)
  have aR : Admitted (cyc 1 (g3 x 0) gR) := admitted_of (r := 4) (by norm_num) fun L h1 h2 => by
    have := cost_right x2 h1 h2
    nlinarith [mul_nonneg (sub_nonneg.2 x2) (ind_nonneg D23 n2 L)]
  have aL : Admitted (cyc 1 (g3 0 x) gL) := admitted_of (r := 4) (by norm_num) fun L h1 h2 => by
    have := cost_left x2 h1 h2
    nlinarith [mul_nonneg (sub_nonneg.2 x2) (ind_nonneg D12 n2 L)]
  have aB : Admitted (cyc 1 (g3 x x) gB) := admitted_of (r := 4) (by norm_num) fun L h1 h2 => by
    have := cost_both x2 h1 h2
    linarith [ind_le D12 n2 L, ind_le D23 n2 L]
  have oR : opt (cyc 1 (g3 x 0) gR) ≤ 4 := by
    refine (opt_skip 1 (by omega)).trans (le_of_eq ?_)
    simp [g3]; norm_num
  have oL : opt (cyc 1 (g3 0 x) gL) ≤ 4 := by
    refine (opt_skip 2 (by omega)).trans (le_of_eq ?_)
    simp [Finset.sum_range_succ, g3]; norm_num
  have oB : opt (cyc 1 (g3 x x) gB) ≤ 2 + 2 * x := by
    refine opt_loop.trans (le_of_eq ?_)
    simp [Finset.sum_range_succ, g3]; ring
  have cR := cost_ge (hS _ aR) 4 (x - 2) 0 D23 D23 n2 n2 (fun k y _ _ h1 h2 => by
    have := cost_right x2 h1 h2; linarith) hε
  have cL := cost_ge (hS _ aL) 4 (x - 2) 0 D12 D12 n2 n2 (fun k y _ _ h1 h2 => by
    have := cost_left x2 h1 h2; linarith) hε
  have cB := cost_ge (hS _ aB) (4 + 2 * x) (-2) (-2) D23 D12 n2 n2
    (fun k y _ _ h1 h2 => cost_both x2 h1 h2) hε
  obtain ⟨k, hR, hL, hB⟩ := (cR.and (cL.and cB)).exists
  have kR : E R (cyc 1 (g3 x 0) gR) k (ind D23 n2) = E R (cyc 1 (g3 x x) gB) k (ind D23 n2) :=
    couple_ind gR gB R D23 (fun u v _ hu => gw_congr rfl (by
      simp only [decide_eq_false_iff_not] at hu
      have : min u.val v.val ≠ 2 := by omega
      simp only [g3, this, ite_false])) k n2
  have kL : E R (cyc 1 (g3 0 x) gL) k (ind D12 n2) = E R (cyc 1 (g3 x x) gB) k (ind D12 n2) :=
    couple_ind gL gB R D12 (fun u v ha hu => gw_congr rfl (by
      simp only [decide_eq_false_iff_not] at hu
      have : min u.val v.val ≠ 1 := by have := adj_val.1 ha; omega
      simp only [g3, this, ite_false])) k n2
  rw [kR] at hR
  rw [kL] at hL
  have eR := hR.trans (expected_le aR oR (hcost _))
  have eL := hL.trans (expected_le aL oL (hcost _))
  have eB := hB.trans (expected_le aB oB (hcost _))
  generalize E R (cyc 1 (g3 x x) gB) k (ind D23 n2) = A at *
  generalize E R (cyc 1 (g3 x x) gB) k (ind D12 n2) = B at *
  obtain ⟨t, ht⟩ : ∃ t, t = q / (8 + 3 * q) := ⟨_, rfl⟩
  have ht' : t * (8 + 3 * q) = q := by rw [ht]; exact div_mul_cancel₀ _ (by linarith)
  rw [← ht] at eR eL eB
  subst hx
  have e1 := mul_le_mul_of_nonneg_left eB (by linarith : (0 : ℝ) ≤ q)
  have e2 : q * q * t = 2 * t := by rw [q3]
  have e3 : q * q * ε = 2 * ε := by rw [q3]
  have e4 : 0 < q * ε := mul_pos (by linarith) hε
  nlinarith [e1, e2, e3, e4, ht', eR, eL]

end Three

/-! ## The lower bound for forward-greedy algorithms ([Baligacs2026Randomization] Theorem 4) -/

section Four

/-- `m` light edges of weight `l`, then `b`, `y` and `e`. -/
def g4 (m : ℕ) (l b y e : ℝ) (j : ℕ) : ℝ :=
  if j < m then l else if j = m then b else if j = m + 1 then y else e

theorem g4_nonneg {m : ℕ} {l b y e : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b) (hy : 0 ≤ y) (he : 0 ≤ e)
    (j : ℕ) : 0 ≤ g4 m l b y e j := by
  unfold g4; split_ifs <;> assumption

/-- The cycle of the proof of Claim 12: `l` and `e` at the start, all other edges `0`. -/
def g0 (m : ℕ) (l e : ℝ) (j : ℕ) : ℝ := if j = 0 then l else if j = m + 2 then e else 0

theorem g0_nonneg {m : ℕ} {l e : ℝ} (hl : 0 ≤ l) (he : 0 ≤ e) (j : ℕ) : 0 ≤ g0 m l e j := by
  unfold g0; split_ifs <;> first | assumption | exact le_rfl

/-- The distance along the light edges, then the values `u` and `v`. -/
def F4 (m : ℕ) (l u v : ℝ) (j : ℕ) : ℝ := if j ≤ m then j * l else if j = m + 1 then u else v

variable {m : ℕ} {l b y e : ℝ}

theorem F4_zero (u v : ℝ) : F4 m l u v 0 = 0 := by simp [F4]
theorem F4_m (hml : m * l = 1) (u v : ℝ) : F4 m l u v m = 1 := by simp [F4, hml]
theorem F4_p (u v : ℝ) : F4 m l u v (m + 1) = u := by simp [F4]
theorem F4_u (u v : ℝ) : F4 m l u v (m + 2) = v := by simp [F4]

theorem lip4 (hl : 0 ≤ l) (hml : m * l = 1) {u v : ℝ} (h1 : |1 - u| ≤ b) (h2 : |u - v| ≤ y)
    (h3 : |v| ≤ e) (c d : Fin (m + 3)) (h : (cycleGraph (m + 3)).Adj c d) :
    |F4 m l u v c.val - F4 m l u v d.val| ≤ gw (g4 m l b y e) s(c, d) := by
  refine lip ?_ ?_ c d h
  · intro j hj
    rcases Nat.lt_trichotomy j m with h4 | rfl | h4
    · have e1 : F4 m l u v j - F4 m l u v (j + 1) = -l := by
        simp only [F4, h4.le, Nat.succ_le_of_lt h4, ite_true]; push_cast; ring
      rw [e1, abs_neg, abs_of_nonneg hl]
      simp [g4, h4]
    · rw [F4_m hml, F4_p]; simpa [g4] using h1
    · obtain rfl : j = m + 1 := by omega
      rw [F4_p, F4_u]; simpa [g4] using h2
  · rw [F4_zero, F4_u, zero_sub, abs_neg]; simpa [g4] using h3

variable (m) in
/-- The nodes after the light edges. -/
abbrev D4 (u : Fin (m + 3)) : Bool := decide (m < u.val)
variable (m) in
/-- The nodes other than the start. -/
abbrev D0 (u : Fin (m + 3)) : Bool := decide (u.val ≠ 0)
variable (m) in
/-- The node before the edge of weight `b`: `v` in the paper. -/
abbrev nm : Fin (m + 3) := ⟨m, by omega⟩
variable (m) in
/-- The node between the edges of weight `b` and `y`. -/
abbrev np : Fin (m + 3) := ⟨m + 1, by omega⟩
variable (m) in
/-- The node before the edge of weight `e`: `u` in the paper. -/
abbrev nu : Fin (m + 3) := ⟨m + 2, by omega⟩

variable {h : List (Fin (m + 3))} {q : ℝ}

/-- On `Γ₁`: the optimum is `2 + 2e`, and crossing the edge `b` costs `√2 - e` more. -/
theorem cost_one (hq : 1 < q) (hl : 0 ≤ l) (hml : m * l = 1) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hs : Seg (cycleGraph (m + 3)) h 0 0) (hc : ∀ v, v ∈ h) :
    2 + 2 * e + (q - e) * ind (D4 m) (np m) h ≤ walkWeight (gw (g4 m l (1 + q) 0 e)) h := by
  have hL := lip4 (b := 1 + q) (y := 0) (e := e) hl hml (u := -e) (v := -e)
    (by rw [abs_of_nonneg] <;> linarith) (by simp) (by rw [abs_neg, abs_of_nonneg he])
  unfold ind
  split_ifs with hi
  · obtain ⟨u, L₁, L₂, h1, h2, h3, h4, h5⟩ :=
      first_hit (w := gw (g4 m l (1 + q) 0 e)) hs (by simp) hi
    have hu : u.val = m := by
      have := adj_val.1 h2
      simp only [decide_eq_false_iff_not] at h1
      simp only at this; omega
    have e1 := seg_lip hL h3
    have e2 := seg_lip hL h4
    rw [h5, gw_up _ (by simp only [hu]), hu]
    rw [hu, F4_m hml, Fin.val_zero, F4_zero, zero_sub, abs_neg, abs_one] at e1
    rw [Fin.val_zero, F4_zero, F4_p, sub_zero, abs_neg, abs_of_nonneg he] at e2
    have e3 : g4 m l (1 + q) 0 e m = 1 + q := by simp [g4]
    rw [e3]; linarith
  · have := seg_closed hL hs (hc (nm m)) (hc (nu m))
    rw [F4_m hml, F4_u, abs_of_nonneg (by linarith)] at this
    linarith

/-- On `Γ₂`: the optimum is `4 + 2√2`, and turning back at node `m` costs `2` more. -/
theorem cost_two (hq : 1 < q) (hl : 0 ≤ l) (hml : m * l = 1) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hs : Seg (cycleGraph (m + 3)) h 0 0) (hc : ∀ v, v ∈ h)
    (hJ : h.find? (D0 m) = some (nu m) ∨ (∃ j ≤ m, h.map Fin.val = List.range (j + 1)) ∨
      nm m ∈ h.takeWhile (fun u => !D4 m u)) :
    6 + 2 * q + (-2) * ind (D4 m) (np m) h + (-2) * ind (D0 m) (nu m) h ≤
      walkWeight (gw (g4 m l (1 + q) (2 + q - e) e)) h := by
  have hL := lip4 (b := 1 + q) (y := 2 + q - e) (e := e) hl hml (u := 2 + q) (v := e)
    (by rw [abs_sub_comm, abs_of_nonneg] <;> linarith) (by rw [abs_of_nonneg]; linarith)
    (by rw [abs_of_nonneg he])
  have hM := lip4 (b := 1 + q) (y := 2 + q - e) (e := e) hl hml (u := 0) (v := -e)
    (by rw [sub_zero, abs_one]; linarith) (by rw [abs_of_nonneg] <;> linarith)
    (by rw [abs_neg, abs_of_nonneg he])
  have hbase := seg_closed hL hs (hc (np m)) (hc 0)
  rw [Fin.val_zero, F4_zero, F4_p, sub_zero, abs_of_nonneg (by linarith)] at hbase
  unfold ind
  by_cases h1 : h.find? (D4 m) = some (np m)
  · rw [ite_eq_left h1]; split_ifs <;> linarith
  by_cases h2 : h.find? (D0 m) = some (nu m)
  · rw [ite_eq_left h2]; split_ifs; linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  rcases hJ with h3 | ⟨j, hj, h3⟩ | h3
  · exact absurd h3 h2
  · have : (np m).val ∈ h.map Fin.val := List.mem_map_of_mem (hc _)
    rw [h3, List.mem_range] at this
    simp only at this; omega
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := D4 m).2 ⟨np m, hc _, by simp⟩)
  have hv1 : m < v.val := by simpa using List.find?_some hv
  obtain rfl : v = nu m := by
    refine Fin.ext ?_
    have h4 : v.val ≠ m + 1 := fun h4 => h1 (by rw [hv]; exact congrArg some (Fin.ext h4))
    have := v.isLt
    simp only; omega
  obtain ⟨r, hr⟩ := find_split hv
  have hp : np m ∈ nu m :: r := by
    have h5 := hc (np m)
    rw [hr, List.mem_append] at h5
    rcases h5 with h5 | h5
    · have := List.all_eq_true.1 (List.all_takeWhile (p := fun u => !D4 m u) (l := h)) _ h5
      simp at this
    · exact h5
  set t := h.takeWhile (fun u => !D4 m u)
  rw [hr] at hs ⊢
  obtain ⟨s1, s2⟩ := seg_split hs
  obtain ⟨P, Q, p1, p2, p3, -⟩ := seg_mem (w := gw (g4 m l (1 + q) (2 + q - e) e)) s1
    (List.mem_append_left _ h3)
  obtain ⟨S, U, r1, r2, r3, -⟩ := seg_mem (w := gw (g4 m l (1 + q) (2 + q - e) e)) s2 hp
  have k1 := seg_lip hM p1
  have k2 := seg_lip hM p2
  have k3 := seg_lip hL r1
  have k4 := seg_lip hL r2
  rw [Fin.val_zero, F4_zero, F4_m hml, zero_sub, abs_neg, abs_one] at k1
  rw [F4_m hml, F4_u, abs_of_nonneg (by linarith)] at k2
  rw [F4_u, F4_p, abs_sub_comm, abs_of_nonneg (by linarith)] at k3
  rw [Fin.val_zero, F4_zero, F4_p, sub_zero, abs_of_nonneg (by linarith)] at k4
  rw [ww_split, p3, r3]; linarith

/-- On the cycle of Claim 12: starting with the edge `e` costs at least `e`. -/
theorem cost_zero (hl : 0 ≤ l) (he : 0 ≤ e) (hs : Seg (cycleGraph (m + 3)) h 0 0) :
    e * ind (D0 m) (nu m) h ≤ walkWeight (gw (g0 m l e)) h := by
  have hw := gw_nonneg (m := m) (g0_nonneg (m := m) hl he)
  unfold ind
  split_ifs with hi
  · obtain ⟨u, L₁, L₂, h1, h2, h3, h4, h5⟩ := first_hit (w := gw (g0 m l e)) hs (by simp) hi
    have hu : u.val = 0 := by simpa using h1
    have e1 := walkWeight_nonneg hw L₁
    have e2 := walkWeight_nonneg hw L₂
    rw [h5, gw_last _ hu rfl]
    have e3 : g0 m l e (m + 2) = e := by simp [g0]
    rw [e3]; linarith
  · rw [mul_zero]; exact walkWeight_nonneg hw h

theorem cost_zero' (hl : 0 ≤ l) (hle : l ≤ e) (hs : Seg (cycleGraph (m + 3)) h 0 0)
    (hc : ∀ v, v ∈ h) : 2 * l ≤ walkWeight (gw (g0 m l e)) h := by
  have hL := lip (m := m) (g := g0 m l e) (F := fun j => if j = 0 then 0 else l) (by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp [g0, abs_of_nonneg hl]
    · simp only [h0.ne', Nat.succ_ne_zero, ite_false, sub_self, abs_zero]
      exact g0_nonneg hl (hl.trans hle) j) (by simp [g0, abs_of_nonneg hl, hle])
  have := seg_closed hL hs (hc (nu m)) (hc 0)
  simpa [abs_of_nonneg hl] using this

/-- The final inequality: the three expected costs cannot all be below `(1 + √2)/2 - ε` times the
optimum. -/
theorem arith_four {q e ε C F l : ℝ} (q1 : 1 < q) (q2 : q < 3 / 2) (q3 : q * q = 2) (e0 : 0 < e)
    (e1 : e ≤ 1) (e4 : 4 * e < ε) (hl : l = e * e) (b2 : C ≤ 1)
    (f1 : 2 + 2 * e + (q - e) * C + 0 * C - l ≤ ((1 + q) / 2 - ε) * (2 + 2 * e))
    (f2 : 6 + 2 * q + (-2) * C + (-2) * F - l ≤ ((1 + q) / 2 - ε) * (4 + 2 * q))
    (hF : F ≤ 4 * e) : False := by
  have x0 : l ≤ e := by rw [hl]; exact mul_le_of_le_one_left e0.le e1
  have x1 : e * C ≤ e := mul_le_of_le_one_right e0.le b2
  have x2 : q * e ≤ 3 / 2 * e := mul_le_mul_of_nonneg_right q2.le e0.le
  have hε : 0 < ε := by linarith
  have x3 : 0 < ε * e := mul_pos hε e0
  have x4 : 0 < q * ε := mul_pos (by linarith) hε
  have hqC : q * C ≤ (q - 1) - 2 * ε + 3 * e := by linarith
  have x5 := mul_le_mul_of_nonneg_left f2 (by linarith : (0 : ℝ) ≤ q)
  have x6 : q * F ≤ q * (4 * e) := mul_le_mul_of_nonneg_left hF (by linarith)
  have x7 : q * l ≤ q * e := mul_le_mul_of_nonneg_left x0 (by linarith)
  have x8 : q * q * ε = 2 * ε := by rw [q3]
  have x9 : q * q * q = 2 * q := by rw [q3]
  linarith

/-- **Every forward-greedy randomized algorithm** has a ratio of at least `(1 + √2)/2`. -/
theorem lower_greedy :
    RNeeds (model_cycles_randomized.onPrograms ForwardGreedy) ((1 + Real.sqrt 2) / 2) := by
  rintro ⟨R, hR⟩ hsol ε hε
  by_contra hcon
  have hcost : ∀ I, model_cycles_randomized.cost R I < (1 + Real.sqrt 2) / 2 - ε :=
    fun I => lt_of_not_ge fun h => hcon ⟨I, h⟩
  have hS : ∀ I, Admitted I → RSolves R I := hsol
  obtain ⟨q1, q2, q3⟩ := sqrt2_facts
  set q := Real.sqrt 2
  -- the parameters: `M` large, `e = 1 / M`, `l = e²`, `m = M²`
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (4 / ε))
  have hM1 : (1 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM2 : 4 / ε < M := (le_max_right _ _).trans_lt hM
  have hM0 : (0 : ℝ) < M := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / M := ⟨_, rfl⟩
  have heM : e * M = 1 := by rw [he]; exact div_mul_cancel₀ _ hM0.ne'
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 := by nlinarith
  have e4 : 4 * e < ε := by
    rw [div_lt_iff₀ hε] at hM2; nlinarith
  obtain ⟨m, hm⟩ : ∃ m, m = M * M := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    have : 1 < M := by exact_mod_cast hM1
    rw [hm]; nlinarith
  obtain ⟨l, hl⟩ : ∃ l, l = e * e := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have hle : l ≤ e := by rw [hl]; nlinarith
  have hml : m * l = 1 := by
    rw [hm, hl]; push_cast
    calc (M : ℝ) * M * (e * e) = (e * M) * (e * M) := by ring
      _ = 1 := by rw [heM]; norm_num
  have g1 : ∀ j, 0 ≤ g4 m l (1 + q) 0 e j := g4_nonneg l0.le (by linarith) le_rfl e0.le
  have g2 : ∀ j, 0 ≤ g4 m l (1 + q) (2 + q - e) e j :=
    g4_nonneg l0.le (by linarith) (by linarith) e0.le
  have gz : ∀ j, 0 ≤ g0 m l e j := g0_nonneg l0.le e0.le
  have hsum : ∀ y, ∑ i ∈ Finset.range m, g4 m l (1 + q) y e i = 1 := by
    intro y
    rw [← hml, Finset.sum_congr rfl (g := fun _ => l) fun i hi => by
      simp [g4, Finset.mem_range.1 hi]]
    simp
  -- the three cycles are admitted, with these optima
  have a1 : Admitted (cyc m _ g1) := admitted_of (r := 2) (by norm_num) fun L h1 h2 => by
    have := cost_one q1 l0.le hml e0.le e1 h1 h2
    nlinarith [mul_nonneg (by linarith : 0 ≤ q - e) (ind_nonneg (D4 m) (np m) L)]
  have a2 : Admitted (cyc m _ g2) := admitted_of (r := 2 * |0 - (2 + q)|)
      (by rw [abs_of_nonpos] <;> linarith) fun L h1 h2 => by
    have hL := lip4 (b := 1 + q) (y := 2 + q - e) (e := e) l0.le hml (u := 2 + q) (v := e)
      (by rw [abs_sub_comm, abs_of_nonneg] <;> linarith) (by rw [abs_of_nonneg]; linarith)
      (by rw [abs_of_nonneg e0.le])
    have := seg_closed hL h1 (h2 0) (h2 (np m))
    rwa [Fin.val_zero, F4_zero, F4_p] at this
  have az : Admitted (cyc m _ gz) := admitted_of (r := 2 * l) (by linarith) fun L h1 h2 =>
    cost_zero' l0.le hle h1 h2
  have o1 : opt (cyc m _ g1) ≤ 2 + 2 * e := by
    refine (opt_skip m (by omega)).trans (le_of_eq ?_)
    rw [hsum, show m + 1 - m = 1 by omega]
    simp [g4]; ring
  have o2 : opt (cyc m _ g2) ≤ 4 + 2 * q := by
    refine opt_loop.trans (le_of_eq ?_)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hsum]
    simp [g4]; ring
  have oz : opt (cyc m _ gz) ≤ 2 * l := by
    refine opt_up.trans (le_of_eq ?_)
    rw [Finset.sum_eq_single 0 (by
      intro i hi h0
      have := Finset.mem_range.1 hi
      simp [g0, h0, show i ≠ m + 2 by omega]) (by simp)]
    simp [g0]
  -- the expected costs
  have c1 := cost_ge (hS _ a1) (2 + 2 * e) (q - e) 0 (D4 m) (D4 m) (np m) (np m)
    (fun k y _ _ h1 h2 => by have := cost_one q1 l0.le hml e0.le e1 h1 h2; linarith) l0
  have c2 := cost_ge (hS _ a2) (6 + 2 * q) (-2) (-2) (D4 m) (D0 m) (np m) (nu m)
    (fun k y hy h0 h1 h2 => cost_two q1 l0.le hml e0.le e1 h1 h2
      (greedy_inv hR hm1 (fun j hj => by simp [g4, hj, hle]) k y hy h0)) l0
  have cz := cost_ge (hS _ az) 0 e 0 (D0 m) (D0 m) (nu m) (nu m)
    (fun k y _ _ h1 _ => by have := cost_zero (l := l) l0.le e0.le h1; linarith) l0
  obtain ⟨k, h1, h2, hz⟩ := (c1.and (c2.and cz)).exists
  have k1 : E R (cyc m _ g1) k (ind (D4 m) (np m)) = E R (cyc m _ g2) k (ind (D4 m) (np m)) :=
    couple_ind g1 g2 R (D4 m) (fun u v _ hu => gw_congr (by simp [g4]) (by
      simp only [decide_eq_false_iff_not] at hu
      have : min u.val v.val ≠ m + 1 := by omega
      simp only [g4, this, ite_false])) k (np m)
  have kz : E R (cyc m _ gz) k (ind (D0 m) (nu m)) = E R (cyc m _ g2) k (ind (D0 m) (nu m)) :=
    couple_ind gz g2 R (D0 m) (fun u v _ hu => gw_congr (by simp [g4, g0]) (by
      have hu' : u.val = 0 := by simpa using hu
      have : min u.val v.val = 0 := by omega
      rw [this]; simp [g4, g0, show 0 < m by omega])) k (nu m)
  rw [k1] at h1
  rw [kz] at hz
  have f1 := h1.trans (expected_le a1 o1 (hcost _))
  have f2 := h2.trans (expected_le a2 o2 (hcost _))
  have fz := hz.trans (expected_le az oz (hcost _))
  obtain ⟨b1, b2⟩ := E_ind R (cyc m _ g2) k (D4 m) (np m)
  generalize E R (cyc m _ g2) k (ind (D4 m) (np m)) = C at *
  generalize E R (cyc m _ g2) k (ind (D0 m) (nu m)) = F at *
  have hF : F ≤ 4 * e := by
    refine le_of_mul_le_mul_left (a := e) ?_ e0
    have : 0 < ε * (e * e) := by positivity
    have : 0 < (3 / 2 - q) * (e * e) := mul_pos (by linarith) (by positivity)
    rw [hl] at fz
    nlinarith
  exact arith_four q1 q2 q3 e0 e1 e4 hl b2 f1 f2 hF

end Four

/-! ## The class of forward-greedy algorithms has a solver -/

section Class

open Fin.NatCast Fin.CommRing

/-- The clockwise tour, as a randomized algorithm, is forward-greedy. -/
theorem clockwise_forwardGreedy : ForwardGreedy clockwise.dirac := by
  rintro ⟨n, G, hconn, label, hinj, w, hw, s⟩ ⟨hn, hG⟩ k p h hx hp a b d direct back hs hb x hx' -
  simp only at hn hG
  subst hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨c, hc, hrun⟩ := clockwise_run label hinj w hw s
  set I := cycInst (m + 3) (by omega) label hinj w hw s with hI
  change (p, h) ∈ law clockwise.dirac I k at hx
  change (I.view h).step = _ at hs
  change x ∈ [(1, clockwise.next (I.view h))] at hx'
  rw [law_of_diracAlong (A := clockwise) (fun _ => rfl), List.mem_singleton] at hx
  obtain ⟨-, rfl⟩ := Prod.mk.inj hx
  rw [List.mem_singleton] at hx'
  subst hx'
  show clockwise.next (I.view (run clockwise I k)) = direct
  have hnb : ∀ (h : List (Fin (m + 3))) (u : Fin (m + 3)) (z : ℕ), u ∈ h →
      (I.view h).Nbr (label u) z → ∃ v, (cycleGraph (m + 3)).Adj u v ∧ label v = z :=
    fun h u z hu hz => (Instance.view_known_isSome (I := I) hu z).1 hz
  -- once every node is visited there is no decision
  have hall : ¬ ∀ v : Fin (m + 3), v ∈ run clockwise I k := by
    intro hv
    unfold View.step at hs
    rw [ite_eq_left (by
      rintro ⟨z, hz, z', h1, h2⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      obtain ⟨v, -, rfl⟩ := hnb _ u z' hu h1
      exact h2 (List.mem_map_of_mem (hv v)))] at hs
    split_ifs at hs
  have hk : k < m + 2 := by
    by_contra hk
    apply hall
    rcases Nat.lt_or_ge k (m + 3) with h1 | h1
    · obtain rfl : k = m + 2 := by omega
      rw [hrun _ (by omega)]
      intro v
      have : v ∈ tour s c (m + 2 + 1) := tour_covers (s := s) hc v
      rw [tour_succ, List.mem_append, List.mem_singleton] at this
      rcases this with h2 | h2
      · exact h2
      · rw [h2, tour_done_last]
        have := mem_tour (s := s) (c := c) (Nat.zero_le (m + 2))
        rwa [pos_zero] at this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hd : Done I (run clockwise I (m + 3)) := by
        rw [hrun _ le_rfl]
        refine ⟨?_, tour_covers hc⟩
        change (tour s c (m + 3)).getLastD s = s
        rw [tour_getLastD, tour_done_last]
      rw [run_add_of_done hd]; exact hd.2
  have hstep : run clockwise I (k + 1) = move I (clockwise.next (I.view (run clockwise I k)))
    (run clockwise I k) := rfl
  rw [hrun _ (by omega), hrun _ (by omega)] at hstep
  rw [hrun _ (by omega)] at hs ⊢
  have hnext : clockwise.next (I.view (tour s c k)) = some (label (pos s c (k + 1))) := by
    rcases move_cases I (clockwise.next (I.view (tour s c k))) (tour s c k) with h1 | ⟨v, h1, -, h2⟩
    · rw [h1] at hstep
      have := congrArg List.length hstep
      rw [tour_length, tour_length] at this; omega
    · rw [h2, tour_succ] at hstep
      have := List.append_cancel_left hstep
      rw [h1, List.singleton_inj.1 this]
  rw [hnext]
  have hcur : (I.view (tour s c k)).cur = label (pos s c k) := tour_map_getLastD label s c k 0
  have hnew : pos s c (k + 1) ∉ tour s c k := by
    intro h1
    obtain ⟨i, hi, h2⟩ := List.mem_map.1 h1
    rw [List.mem_range] at hi
    refine pos_ne_start (s := pos s c i) hc (k := k + 1 - i) (by omega) (by omega) ?_
    have : ((k + 1 : ℕ) : Fin (m + 3)) = (i : Fin (m + 3)) + ((k + 1 - i : ℕ) : Fin (m + 3)) := by
      rw [← Nat.cast_add]; congr 1; omega
    refine Eq.trans ?_ h2.symm
    simp only [pos]
    rw [this]; ring
  obtain ⟨h6, h3⟩ : (I.view (tour s c k)).unvisitedNbr (I.view (tour s c k)).cur = direct ∧
      ¬ (I.view (tour s c k)).walk.length ≤ 1 := by
    unfold View.step at hs
    split_ifs at hs <;>
    · injection hs with _ _ _ h6 _
      exact ⟨h6, by assumption⟩
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h7
    · exact absurd (by rw [tour_zero]; exact le_rfl) h3
    · exact h7
  have hv : (I.view (tour s c k)).Nbr (label (pos s c k)) (label (pos s c (k + 1))) :=
    (Instance.view_known_isSome (I := I) (mem_tour le_rfl) _).2
      ⟨_, (ring_adj_c hc).2 (Or.inl (pos_succ s c k)), rfl⟩
  have hw' : label (pos s c (k + 1)) ∉ (I.view (tour s c k)).walk := by
    intro h7
    obtain ⟨u, hu, h8⟩ := List.mem_map.1 h7
    exact hnew (hinj h8 ▸ hu)
  rw [← h6, hcur]
  symm
  refine unvisitedNbr_eq_some ⟨hv, hw'⟩ ?_
  rintro z hz ⟨h7, h8⟩
  obtain ⟨u, hu, rfl⟩ := hnb _ _ _ (mem_tour le_rfl) h7
  rcases (ring_adj_c hc).1 hu with h9 | h9
  · rw [h9, ← pos_succ] at hz; exact lt_irrefl _ hz
  · apply h8
    refine List.mem_map_of_mem ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [h9, pos_succ, add_sub_cancel_right]
    exact mem_tour (by omega)

end Class

/-! ## The rows -/

/-- **[Baligacs2026Randomization] Theorem 3**: every randomized algorithm on weighted cycles has a
ratio of at least `1 + √2/(8 + 3√2)`. -/
theorem obligation_lb_Baligacs2026Randomization_cycles_randomized_0 :
    Claims.online_exploration.obligation_lb_Baligacs2026Randomization_cycles_randomized_0_at_model :=
  lower_all

/-- **[Baligacs2026Randomization] Theorem 4**: every forward-greedy randomized algorithm on weighted
cycles has a ratio of at least `(1 + √2)/2`. -/
theorem obligation_lb_Baligacs2026Randomization_cycles_randomized_1 :
    Claims.online_exploration.obligation_lb_Baligacs2026Randomization_cycles_randomized_1_at_model :=
  lower_greedy

/-- The class of forward-greedy algorithms has a solver, so the second row is not vacuous. -/
theorem obligation_lb_Baligacs2026Randomization_cycles_randomized_1_programs_met :
    Claims.online_exploration.obligation_lb_Baligacs2026Randomization_cycles_randomized_1_at_model_programs_met :=
  ⟨clockwise.dirac, clockwise_forwardGreedy, ⟨_, admitted_unitCycle 0⟩,
    fun I hI => rsolves_dirac (clockwise_explores I (show Admitted I from hI).1)⟩

end MobilityMatters.Survey.OnlineExploration.Rows.CyclesRandomizedLower
