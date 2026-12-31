module

public import MobilityMatters.Survey.OnlineExploration.Models.Estimates
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Online exploration, variant `estimates`: no algorithm has a ratio below `min(ϑ, 3/2)`

The lower bound of the variant "Known graph, weight estimates" over the model `model_estimates`
([Gehnen2025Graph], Definition 2, p. 3; `ϑ` is the paper's `α`).  Theorem 3 (p. 7) and Remark 4
(p. 9) claim `min(ϑ, 2)`.  The proof in the paper has a gap (p. 8, the traversal of a component "to
the end and back"; finding 589, notes of hub task #6095).  This file proves the bound
`min(ϑ, 3/2)`, which is the claim of Theorem 3 for every `ϑ ≤ 3/2`.  For `ϑ > 3/2` the row is
neither proved nor refuted here.

## The instance

The recursive graph of the paper (p. 7): a component of the next depth is a chain of `K` components
between two new ports `s`, `t`; consecutive positions are joined by links between all their ports,
announced in `[ω, ϑ ω]`, and `ω` grows by the factor `K` per depth.  With `τ = 1 + σ = min(ϑ, 3/2)`,
the true weight of a link is `ω` or `τ ω`.

**The adversary** (`owner`, `linkW`): of all end nodes of the links between two consecutive
positions, the first visited one is the owner; the links at the owner weigh `ω`, the others
`τ ω`.
The choice is made when the first of these links is revealed.

## The argument (not the one of p. 8)

A walk visits a component in several excursions between its ports.  By induction on the depth
(`Gadget.any`, `Gadget.closed`):

* every set of excursions that covers a component pays at least `a`;
* a single covering excursion that returns to its first port pays at least `a + σ ω'`, where
  `ω'` is the link weight of the next depth.

For the step, count the crossings of each cut between consecutive positions; all cuts have the same
parity (`cnt_parity`).  Even: every cut but one is crossed twice, which costs `2 ω ≥ τ ω`.  Odd:
a cut crossed once over a link of weight `ω` is paid by its owner's component, which either was
visited in one excursion that returned to its first port (`cheap_comp`), or has its other cut
crossed three
times (`accounting`).  A single returning excursion crosses all `K + 1` cuts twice; it pays
`(1 - σ) K ω ≥ σ K ω` more than the open cost exactly when `σ ≤ 1/2`.  This is where `3/2` comes
from.

The offline tour enters every component at the port that it owns on its left and leaves it at the
port that it owns on its right (`choose_ports`, `level_tour`), so all its links weigh `ω`.
At depth `n` the online cost is `n τ K^n`, and the offline cost is at most `(1 + n (K + 1)/K) K^n`
(`exists_gadget`).

## Declared conventions

* The adversary is adaptive; `adaptive_instance` turns it into one fixed instance per algorithm.
* The bound is a supremum (`RNeedsAt`): for every `ε > 0` some instance with the same `ϑ` has
  ratio at least the bound minus `ε`.
* All intervals of the instance have the ratio `ϑ` exactly; for `ϑ > 3/2` the true weights use only
  the part up to `3/2` times the lower end.

## Table

| Source | Lean name | Status |
|---|---|---|
| [Gehnen2025Graph] Theorem 3, p. 7, for `ϑ ≤ 3/2` | `needsAt_of_le_three_halves` | PROVED (hypotheses: `1 ≤ ϑ`, and the restriction `ϑ ≤ 3/2`) |
| weaker bound `min(ϑ, 3/2)` for every `ϑ ≥ 1` | `ratio_ge_min`, `needsAt_min_three_halves` | PROVED (hypotheses: `1 ≤ ϑ`; the algorithm explores every instance, as in the row) |
| survey row E2 (`min(ϑ, 2)`); Theorem 3, p. 7, for `3/2 < ϑ ≤ 2`; Remark 4, p. 9 | none | STATED ONLY (as `Claims.online_exploration.obligation_lb_Gehnen2025Graph_estimates_0`); by `Rows/EstimatesLowerTwo.lean` (hub task #7375) open only for `3/2 < ϑ < 25/4` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates

/-! ## Sums over the steps of a walk -/

/-- The sum of `f` over the consecutive pairs of a list. -/
def stepSum {α M : Type} [AddCommMonoid M] (f : α → α → M) : List α → M
  | a :: b :: l => f a b + stepSum f (b :: l)
  | _ => 0

/-- `x, y` are consecutive in `l`. -/
def Step {α : Type} (l : List α) (x y : α) : Prop := [x, y] <:+: l

/-- The steps of a list with at least two elements. -/
theorem step_cons_cons {α : Type} {a b x y : α} {l : List α} :
    Step (a :: b :: l) x y ↔ (x = a ∧ y = b) ∨ Step (b :: l) x y := by
  unfold Step
  rw [List.infix_cons_iff]
  simp [List.cons_prefix_cons]

/-- The empty list has no step. -/
theorem not_step_nil {α : Type} {x y : α} : ¬ Step ([] : List α) x y := by
  simp [Step]

/-- A list with one element has no step. -/
theorem not_step_singleton {α : Type} {a x y : α} : ¬ Step [a] x y := by
  intro h
  have := h.length_le
  simp at this

/-- A step of a walk is an edge. -/
theorem Step.rel {α : Type} {R : α → α → Prop} {l : List α} {x y : α} (h : Step l x y)
    (hl : l.IsChain R) : R x y := by
  have := hl.infix h
  simpa using this

/-- The sum depends only on the values at the steps. -/
theorem stepSum_congr {α M : Type} [AddCommMonoid M] {f g : α → α → M} :
    ∀ l : List α, (∀ x y, Step l x y → f x y = g x y) → stepSum f l = stepSum g l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    simp only [stepSum]
    rw [h a b (step_cons_cons.2 (Or.inl ⟨rfl, rfl⟩)),
      stepSum_congr (b :: l) (fun x y hs => h x y (step_cons_cons.2 (Or.inr hs)))]

/-- The sum is monotone in the values at the steps. -/
theorem stepSum_le {α : Type} {f g : α → α → ℝ} :
    ∀ l : List α, (∀ x y, Step l x y → f x y ≤ g x y) → stepSum f l ≤ stepSum g l
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | a :: b :: l, h => by
    simp only [stepSum]
    exact add_le_add (h a b (step_cons_cons.2 (Or.inl ⟨rfl, rfl⟩)))
      (stepSum_le (b :: l) (fun x y hs => h x y (step_cons_cons.2 (Or.inr hs))))

/-- The sum of zeros is zero. -/
theorem stepSum_zero {α M : Type} [AddCommMonoid M] :
    ∀ l : List α, stepSum (fun _ _ => (0 : M)) l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp only [stepSum, stepSum_zero (b :: l), add_zero]

/-- The sum is additive. -/
theorem stepSum_add {α M : Type} [AddCommMonoid M] (f g : α → α → M) :
    ∀ l : List α, stepSum (fun x y => f x y + g x y) l = stepSum f l + stepSum g l
  | [] => by simp [stepSum]
  | [_] => by simp [stepSum]
  | a :: b :: l => by
    simp only [stepSum, stepSum_add f g (b :: l)]
    exact add_add_add_comm _ _ _ _

/-- A constant on the steps with property `P` sums to the constant times their number. -/
theorem stepSum_ite {α : Type} (P : α → α → Prop) [∀ x y, Decidable (P x y)] (r : ℝ) :
    ∀ l : List α, stepSum (fun x y => if P x y then r else 0) l =
      r * ((stepSum (fun x y => if P x y then 1 else 0) l : ℕ) : ℝ)
  | [] => by simp [stepSum]
  | [_] => by simp [stepSum]
  | a :: b :: l => by
    simp only [stepSum, stepSum_ite P r (b :: l)]
    split_ifs <;> push_cast <;> ring

/-- One step is at most the sum. -/
theorem le_stepSum {α : Type} (f : α → α → ℕ) {x y : α} :
    ∀ l : List α, Step l x y → f x y ≤ stepSum f l
  | [], h => absurd h not_step_nil
  | [_], h => absurd h not_step_singleton
  | a :: b :: l, h => by
    simp only [stepSum]
    rcases step_cons_cons.1 h with ⟨rfl, rfl⟩ | h
    · omega
    · have := le_stepSum f (b :: l) h
      omega

/-- The sum over two joined walks. -/
theorem stepSum_append {α M : Type} [AddCommMonoid M] (f : α → α → M) {x y : α} {B : List α}
    (hB : B.head? = some y) : ∀ A : List α, A.getLast? = some x →
      stepSum f (A ++ B) = stepSum f A + (f x y + stepSum f B)
  | [], h => by simp at h
  | [a], h => by
    cases B with
    | nil => simp at hB
    | cons b B =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      simp only [List.head?_cons, Option.some.injEq] at hB
      subst h; subst hB
      simp [stepSum]
  | a :: b :: A, h => by
    have := stepSum_append f hB (b :: A) (by simpa using h)
    simp only [List.cons_append, stepSum] at this ⊢
    rw [this, add_assoc]

/-- The sum over a renamed walk. -/
theorem stepSum_map {α β M : Type} [AddCommMonoid M] (f : β → β → M) (g : α → β) :
    ∀ l : List α, stepSum f (l.map g) = stepSum (fun x y => f (g x) (g y)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := stepSum_map f g (b :: l)
    simp only [List.map_cons, stepSum] at this ⊢
    rw [this]

/-- The sum over the reversed walk, for a symmetric function. -/
theorem stepSum_reverse {α M : Type} [AddCommMonoid M] (f : α → α → M)
    (hf : ∀ x y, f x y = f y x) : ∀ l : List α, stepSum f l.reverse = stepSum f l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have h := stepSum_reverse f hf (b :: l)
    rw [List.reverse_cons, stepSum_append f (x := b) (y := a) (by simp) _ (by simp), h]
    simp only [stepSum, add_zero]
    rw [hf b a, add_comm]

/-- The weight of a walk is the sum of the weights of its steps. -/
theorem stepSum_eq_walkWeight {α : Type} (w : Sym2 α → ℝ) :
    ∀ l : List α, stepSum (fun x y => w s(x, y)) l = walkWeight w l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp only [stepSum, walkWeight, stepSum_eq_walkWeight w (b :: l)]

/-! ## Sums over a list of excursions -/

/-- The sum of `f` over the steps of all excursions. -/
def esum {α M : Type} [AddCommMonoid M] (f : α → α → M) (Es : List (List α)) : M :=
  (Es.map (stepSum f)).sum

/-- The sum over one more excursion. -/
theorem esum_cons {α M : Type} [AddCommMonoid M] (f : α → α → M) (E : List α)
    (Es : List (List α)) : esum f (E :: Es) = stepSum f E + esum f Es := by
  simp [esum]

/-- The sum over no excursion. -/
theorem esum_nil {α M : Type} [AddCommMonoid M] (f : α → α → M) : esum f [] = 0 := rfl

/-- The sum over two lists of excursions. -/
theorem esum_append {α M : Type} [AddCommMonoid M] (f : α → α → M) (Es Fs : List (List α)) :
    esum f (Es ++ Fs) = esum f Es + esum f Fs := by
  simp [esum]

/-- The sum depends only on the values at the steps. -/
theorem esum_congr {α M : Type} [AddCommMonoid M] {f g : α → α → M} (Es : List (List α))
    (h : ∀ E ∈ Es, ∀ x y, Step E x y → f x y = g x y) : esum f Es = esum g Es := by
  unfold esum
  congr 1
  exact List.map_congr_left (fun E hE => stepSum_congr E (h E hE))

/-- The sum is monotone in the values at the steps. -/
theorem esum_le {α : Type} {f g : α → α → ℝ} : ∀ Es : List (List α),
    (∀ E ∈ Es, ∀ x y, Step E x y → f x y ≤ g x y) → esum f Es ≤ esum g Es
  | [], _ => le_rfl
  | E :: Es, h => by
    rw [esum_cons, esum_cons]
    exact add_le_add (stepSum_le E (h E (by simp))) (esum_le Es (fun F hF => h F (by simp [hF])))

/-- The sum of zeros is zero. -/
theorem esum_zero {α M : Type} [AddCommMonoid M] (Es : List (List α)) :
    esum (fun _ _ => (0 : M)) Es = 0 := by
  induction Es with
  | nil => rfl
  | cons E Es ih => rw [esum_cons, ih, stepSum_zero, add_zero]

/-- The sum is additive. -/
theorem esum_add {α M : Type} [AddCommMonoid M] (f g : α → α → M) (Es : List (List α)) :
    esum (fun x y => f x y + g x y) Es = esum f Es + esum g Es := by
  induction Es with
  | nil => simp [esum]
  | cons E Es ih => rw [esum_cons, ih, stepSum_add, esum_cons, esum_cons, add_add_add_comm]

/-- The sum commutes with finite sums. -/
theorem esum_sum {α M : Type} [AddCommMonoid M] (f : ℕ → α → α → M) (Es : List (List α)) :
    ∀ n, esum (fun x y => ∑ i ∈ Finset.range n, f i x y) Es =
      ∑ i ∈ Finset.range n, esum (f i) Es
  | 0 => by simpa using esum_zero Es
  | n + 1 => by
    simp only [Finset.sum_range_succ]
    rw [esum_add, esum_sum f Es n]

/-- A constant on the steps with property `P` sums to the constant times their number. -/
theorem esum_ite {α : Type} (P : α → α → Prop) [∀ x y, Decidable (P x y)] (r : ℝ)
    (Es : List (List α)) : esum (fun x y => if P x y then r else 0) Es =
      r * ((esum (fun x y => if P x y then 1 else 0) Es : ℕ) : ℝ) := by
  induction Es with
  | nil => simp [esum]
  | cons E Es ih => rw [esum_cons, ih, stepSum_ite, esum_cons]; push_cast; ring

/-- One step is at most the sum. -/
theorem le_esum {α : Type} (f : α → α → ℕ) {x y : α} : ∀ {Es : List (List α)} {E : List α},
    E ∈ Es → Step E x y → f x y ≤ esum f Es
  | [], _, h, _ => by simp at h
  | F :: Es, E, h, hs => by
    rw [esum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have := le_stepSum f _ hs
      omega
    · have := le_esum f h hs
      omega

/-! ## The excursions of a walk into one component -/

/-- The maximal runs of consecutive elements on which `q` is defined, read through `q`. -/
def parts {α β : Type} (q : α → Option β) : List α → List (List β)
  | [] => []
  | a :: l =>
    match q a with
    | none => parts q l
    | some x =>
      match l.head?.bind q, parts q l with
      | some _, E :: Es => (x :: E) :: Es
      | _, Es => [x] :: Es

/-- An element outside the component is dropped. -/
theorem parts_none {α β : Type} {q : α → Option β} {a : α} (h : q a = none) (l : List α) :
    parts q (a :: l) = parts q l := by
  simp only [parts, h]

/-- A single element of the component is one excursion. -/
theorem parts_single {α β : Type} {q : α → Option β} {a : α} {x : β} (h : q a = some x) :
    parts q [a] = [[x]] := by
  simp [parts, h]

/-- An excursion ends when the walk leaves the component. -/
theorem parts_some_none {α β : Type} {q : α → Option β} {a b : α} {x : β} (h : q a = some x)
    (hb : q b = none) (l : List α) : parts q (a :: b :: l) = [x] :: parts q (b :: l) := by
  rw [parts]
  simp only [h, List.head?_cons, Option.bind_some, hb]

/-- A walk that starts in the component starts with an excursion. -/
theorem parts_head {α β : Type} {q : α → Option β} {b : α} {y : β} (h : q b = some y)
    (l : List α) : ∃ E Es, parts q (b :: l) = (y :: E) :: Es := by
  rw [parts]
  simp only [h]
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- A step inside the component extends the first excursion. -/
theorem parts_some_some {α β : Type} {q : α → Option β} {a b : α} {x y : β} (h : q a = some x)
    (hb : q b = some y) (l : List α) : ∃ E Es, parts q (b :: l) = (y :: E) :: Es ∧
      parts q (a :: b :: l) = (x :: y :: E) :: Es := by
  obtain ⟨E, Es, hE⟩ := parts_head hb l
  refine ⟨E, Es, hE, ?_⟩
  rw [parts]
  simp only [h, List.head?_cons, Option.bind_some, hb, hE]

/-- The excursions together are the visits to the component, in order. -/
theorem parts_flatten {α β : Type} (q : α → Option β) :
    ∀ l : List α, (parts q l).flatten = l.filterMap q
  | [] => rfl
  | [a] => by
    cases h : q a with
    | none => rw [parts_none h]; simp [parts, h]
    | some x => rw [parts_single h]; simp [h]
  | a :: b :: l => by
    have ih := parts_flatten q (b :: l)
    cases h : q a with
    | none => rw [parts_none h, ih, List.filterMap_cons_none h]
    | some x =>
      rw [List.filterMap_cons_some h, ← ih]
      cases hb : q b with
      | none => rw [parts_some_none h hb]; simp
      | some y =>
        obtain ⟨E, Es, h1, h2⟩ := parts_some_some h hb l
        rw [h1, h2]; simp

/-- The excursions are walks of the component that end at ports: `S` holds where a walk may leave
the component. -/
theorem parts_valid {α β : Type} {q : α → Option β} {R : α → α → Prop} {R' : β → β → Prop}
    {S : β → Prop} (hR : ∀ a b x y, R a b → q a = some x → q b = some y → R' x y)
    (hout : ∀ a b x, R a b → q a = some x → q b = none → S x) :
    ∀ l : List α, l.IsChain R → (∀ a, l.getLast? = some a → q a = none) →
      ∀ E ∈ parts q l, E ≠ [] ∧ E.IsChain R' ∧ ∃ z, E.getLast? = some z ∧ S z
  | [], _, _, E, hE => by simp [parts] at hE
  | [a], _, hl, E, hE => by
    rw [parts_none (hl a rfl)] at hE; simp [parts] at hE
  | a :: b :: l, hc, hl, E, hE => by
    rw [List.isChain_cons_cons] at hc
    have ih := parts_valid hR hout (b :: l) hc.2 (fun c hc' => hl c (by simpa using hc'))
    cases ha : q a with
    | none => rw [parts_none ha] at hE; exact ih E hE
    | some x =>
      cases hb : q b with
      | none =>
        rw [parts_some_none ha hb] at hE
        rcases List.mem_cons.1 hE with rfl | hE
        · exact ⟨by simp, by simp, x, rfl, hout a b x hc.1 ha hb⟩
        · exact ih E hE
      | some y =>
        obtain ⟨F, Fs, h1, h2⟩ := parts_some_some ha hb l
        rw [h2] at hE
        rw [h1] at ih
        rcases List.mem_cons.1 hE with rfl | hE
        · obtain ⟨-, i2, z, i3, i4⟩ := ih (y :: F) (by simp)
          exact ⟨by simp, List.isChain_cons_cons.2 ⟨hR a b x y hc.1 ha hb, i2⟩,
            z, by simpa using i3, i4⟩
        · exact ih E (by simp [hE])

/-- The excursions start at ports: `S` holds where a walk may enter the component. -/
theorem parts_heads {α β : Type} {q : α → Option β} {R : α → α → Prop} {S : β → Prop}
    (hin : ∀ a b y, R a b → q a = none → q b = some y → S y) :
    ∀ l : List α, l.IsChain R →
      (l.head?.bind q = none → ∀ E ∈ parts q l, ∃ z, E.head? = some z ∧ S z) ∧
        ∀ E ∈ (parts q l).tail, ∃ z, E.head? = some z ∧ S z
  | [], _ => by simp [parts]
  | [a], _ => by
    cases h : q a with
    | none => rw [parts_none h]; simp [parts]
    | some x => rw [parts_single h]; simp [h]
  | a :: b :: l, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := parts_heads hin (b :: l) hc.2
    simp only [List.head?_cons, Option.bind_some] at ih ⊢
    cases ha : q a with
    | none =>
      rw [parts_none ha]
      refine ⟨fun _ => ?_, ih.2⟩
      cases hb : q b with
      | none => exact ih.1 hb
      | some y =>
        obtain ⟨F, Fs, h1⟩ := parts_head hb l
        rw [h1] at ih ⊢
        intro E hE
        rcases List.mem_cons.1 hE with rfl | hE
        · exact ⟨y, rfl, hin a b y hc.1 ha hb⟩
        · exact ih.2 E hE
    | some x =>
      refine ⟨fun h => by simp at h, ?_⟩
      cases hb : q b with
      | none => rw [parts_some_none ha hb]; exact ih.1 hb
      | some y =>
        obtain ⟨F, Fs, h1, h2⟩ := parts_some_some ha hb l
        rw [h2]; rw [h1] at ih; exact ih.2

/-- The steps inside the component are the steps of the excursions. -/
theorem stepSum_parts {α β M : Type} [AddCommMonoid M] {q : α → Option β} (f : β → β → M)
    {F : α → α → M} (h1 : ∀ a b x y, q a = some x → q b = some y → F a b = f x y)
    (h2 : ∀ a b, q a = none ∨ q b = none → F a b = 0) :
    ∀ l : List α, stepSum F l = esum f (parts q l)
  | [] => rfl
  | [a] => by
    cases h : q a with
    | none => rw [parts_none h]; rfl
    | some x => rw [parts_single h]; simp [esum, stepSum]
  | a :: b :: l => by
    have ih := stepSum_parts f h1 h2 (b :: l)
    simp only [stepSum]
    rw [ih]
    cases h : q a with
    | none => rw [parts_none h, h2 a b (Or.inl h), zero_add]
    | some x =>
      cases hb : q b with
      | none =>
        rw [parts_some_none h hb, h2 a b (Or.inr hb), esum_cons]; simp [stepSum]
      | some y =>
        obtain ⟨E, Es, e1, e2⟩ := parts_some_some h hb l
        rw [e1, e2, esum_cons, esum_cons, h1 a b x y h hb]
        simp only [stepSum]
        rw [add_assoc]

/-- A walk that starts outside the component enters it once per excursion. -/
theorem enter_parts {α β : Type} (q : α → Option β) : ∀ l : List α,
    stepSum (fun a b => if q a = none ∧ q b ≠ none then 1 else 0) l +
      (if l.head?.bind q = none then 0 else 1) = (parts q l).length
  | [] => rfl
  | [a] => by
    cases h : q a with
    | none => rw [parts_none h]; simp [stepSum, parts, h]
    | some x => rw [parts_single h]; simp [stepSum, h]
  | a :: b :: l => by
    have ih := enter_parts q (b :: l)
    simp only [stepSum, List.head?_cons, Option.bind_some] at ih ⊢
    rcases Option.eq_none_or_eq_some (q a) with h | ⟨x, h⟩
    · rw [parts_none h, ← ih]
      rcases Option.eq_none_or_eq_some (q b) with hb | ⟨y, hb⟩ <;> simp [h, hb, add_comm]
    · rcases Option.eq_none_or_eq_some (q b) with hb | ⟨y, hb⟩
      · rw [parts_some_none h hb, List.length_cons, ← ih]; simp [h, hb]
      · obtain ⟨E, Es, e1, e2⟩ := parts_some_some h hb l
        rw [e2, List.length_cons, ← List.length_cons (a := y :: E), ← e1, ← ih]; simp [h, hb]

/-- A walk that ends outside the component leaves it once per excursion. -/
theorem leave_parts {α β : Type} (q : α → Option β) : ∀ l : List α,
    stepSum (fun a b => if q a ≠ none ∧ q b = none then 1 else 0) l +
      (if l.getLast?.bind q = none then 0 else 1) = (parts q l).length
  | [] => rfl
  | [a] => by
    cases h : q a with
    | none => rw [parts_none h]; simp [stepSum, parts, h]
    | some x => rw [parts_single h]; simp [stepSum, h]
  | a :: b :: l => by
    have ih := leave_parts q (b :: l)
    simp only [stepSum, List.getLast?_cons_cons] at ih ⊢
    cases h : q a with
    | none => rw [parts_none h, ← ih]; simp
    | some x =>
      cases hb : q b with
      | none =>
        rw [parts_some_none h hb, List.length_cons, ← ih]; simp; omega
      | some y =>
        obtain ⟨E, Es, e1, e2⟩ := parts_some_some h hb l
        rw [e2, List.length_cons, ← List.length_cons (a := y :: E), ← e1, ← ih]; simp

/-- A step that leaves the component ends an excursion. -/
theorem last_parts {α β : Type} {q : α → Option β} {u v : α} {x : β} (hu : q u = some x)
    (hv : q v = none) : ∀ l : List α, Step l u v → ∃ E ∈ parts q l, E.getLast? = some x
  | [], h => absurd h not_step_nil
  | [_], h => absurd h not_step_singleton
  | a :: b :: l, h => by
    rcases step_cons_cons.1 h with ⟨rfl, rfl⟩ | h
    · exact ⟨[x], by rw [parts_some_none hu hv]; simp, rfl⟩
    · obtain ⟨E, hE, hl⟩ := last_parts hu hv (b :: l) h
      cases ha : q a with
      | none => exact ⟨E, by rw [parts_none ha]; exact hE, hl⟩
      | some z =>
        cases hb : q b with
        | none => exact ⟨E, by rw [parts_some_none ha hb]; simp [hE], hl⟩
        | some y =>
          obtain ⟨F, Fs, e1, e2⟩ := parts_some_some ha hb l
          rw [e1] at hE
          rcases List.mem_cons.1 hE with rfl | hE
          · exact ⟨z :: y :: F, by rw [e2]; simp, by simpa using hl⟩
          · exact ⟨E, by rw [e2]; simp [hE], hl⟩

/-- The parity of the number of changes of side. -/
theorem parity_changes {α : Type} (S : α → Prop) [DecidablePred S] : ∀ (l : List α) (x y : α),
    l.head? = some x → l.getLast? = some y →
      stepSum (fun a b => if (S a ∧ ¬ S b) ∨ (S b ∧ ¬ S a) then 1 else 0) l % 2 =
        if S x ↔ S y then 0 else 1
  | [], x, _, h, _ => by simp at h
  | [a], x, y, h, h' => by
    simp at h h'; subst h; subst h'; simp [stepSum]
  | a :: b :: l, x, y, h, h' => by
    have ih := parity_changes S (b :: l) b y rfl (by simpa using h')
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp only [stepSum]
    rw [Nat.add_mod, ih]
    by_cases h1 : S a <;> by_cases h2 : S b <;> by_cases h3 : S y <;> simp [h1, h2, h3]

/-- A walk without a change of side stays on the side of its start. -/
theorem side_const {α : Type} (S : α → Prop) [DecidablePred S] : ∀ (l : List α) (x : α),
    l.head? = some x →
      stepSum (fun a b => if (S a ∧ ¬ S b) ∨ (S b ∧ ¬ S a) then 1 else 0) l = 0 →
        ∀ v ∈ l, (S v ↔ S x)
  | [], x, h, _ => by simp at h
  | [a], x, h, _ => by simp at h; subst h; simp
  | a :: b :: l, x, h, h0 => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp only [stepSum, Nat.add_eq_zero_iff] at h0
    have ih := side_const S (b :: l) b rfl h0.2
    have hab : S b ↔ S a := by
      have := h0.1
      by_cases h1 : S a <;> by_cases h2 : S b <;> simp_all
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · rfl
    · exact (ih v hv).trans hab


/-! ## Gadgets -/

/-- A list of excursions into a component: each is a nonempty walk between ports. -/
def Valid {V : Type} (Adj : V → V → Prop) (port : Bool → V) (Es : List (List V)) : Prop :=
  ∀ E ∈ Es, E ≠ [] ∧ E.IsChain Adj ∧ (∃ b, E.head? = some (port b)) ∧
    ∃ b, E.getLast? = some (port b)

/-- **A component of the recursive instance** with an adversary: `W h` are the true weights after
the walk `h` inside the component.  Every covering set of excursions pays at least `a`, a single
excursion that returns to its first port pays at least `a + σ ω`, and there is an offline tour from
port to port of weight at most `p`.  `ω` is the weight of the links of the next level. -/
structure Gadget (σ a p ω : ℝ) where
  V : Type
  fin : Fintype V
  Adj : V → V → Prop
  adj_symm : ∀ x y, Adj x y → Adj y x
  adj_irrefl : ∀ x, ¬ Adj x x
  port : Bool → V
  port_ne : port false ≠ port true
  conn : ∃ P : List V, P.head? = some (port false) ∧ P.getLast? = some (port true) ∧ P.IsChain Adj ∧
    ∀ v, v ∈ P
  lo : V → V → ℝ
  lo_symm : ∀ x y, lo x y = lo y x
  lo_pos : ∀ x y, 0 < lo x y
  W : List V → V → V → ℝ
  W_symm : ∀ h x y, W h x y = W h y x
  lo_le : ∀ h x y, lo x y ≤ W h x y
  le_hi : ∀ h x y, W h x y ≤ (1 + σ) * lo x y
  stable : ∀ h v x y, Adj x y → x ∈ h ∨ y ∈ h → W (h ++ [v]) x y = W h x y
  any : ∀ Es, Valid Adj port Es → (∀ v, v ∈ Es.flatten) → a ≤ esum (W Es.flatten) Es
  closed : ∀ E, Valid Adj port [E] → (∀ v, v ∈ E) → E.head? = E.getLast? →
    a + σ * ω ≤ stepSum (W E) E
  tour : ∀ Es, Valid Adj port Es → (∀ v, v ∈ Es.flatten) →
    ∃ P, P.head? = some (port false) ∧ P.getLast? = some (port true) ∧ P.IsChain Adj ∧
      (∀ v, v ∈ P) ∧ stepSum (W Es.flatten) P ≤ p

/-- A sum of nonnegative values is nonnegative. -/
theorem stepSum_nonneg {α : Type} {f : α → α → ℝ} (h : ∀ x y, 0 ≤ f x y) (l : List α) :
    0 ≤ stepSum f l := by
  rw [← stepSum_zero (M := ℝ) l]
  exact stepSum_le l (fun x y _ => h x y)

/-- A sum of nonnegative values is nonnegative. -/
theorem esum_nonneg {α : Type} {f : α → α → ℝ} (h : ∀ x y, 0 ≤ f x y) (Es : List (List α)) :
    0 ≤ esum f Es := by
  rw [← esum_zero (M := ℝ) Es]
  exact esum_le Es (fun E _ x y _ => h x y)

/-- **Depth `0`**: one edge of weight `1`. -/
def baseGadget (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 2) : Gadget σ 0 1 1 where
  V := Bool
  fin := inferInstance
  Adj x y := x ≠ y
  adj_symm _ _ h := h.symm
  adj_irrefl _ h := h rfl
  port := id
  port_ne := by decide
  conn := ⟨[false, true], rfl, rfl, by simp, by decide⟩
  lo _ _ := 1
  lo_symm _ _ := rfl
  lo_pos _ _ := one_pos
  W _ _ _ := 1
  W_symm _ _ _ := rfl
  lo_le _ _ _ := le_rfl
  le_hi _ _ _ := by linarith
  stable _ _ _ _ _ _ := rfl
  any Es _ _ := esum_nonneg (fun _ _ => zero_le_one) Es
  closed E _ hc _ := by
    match E, hc with
    | [], hc => exact absurd (hc true) (by simp)
    | [x], hc =>
      have h1 := hc true
      have h2 := hc false
      simp only [List.mem_singleton] at h1 h2
      exact absurd (h1.trans h2.symm) (by decide)
    | x :: y :: l, _ =>
      have := stepSum_nonneg (f := fun _ _ : Bool => (1 : ℝ)) (fun _ _ => zero_le_one) (y :: l)
      simp only [stepSum]
      linarith
  tour _ _ _ := ⟨[false, true], rfl, rfl, by simp, by decide, by simp [stepSum]⟩

/-! ## One more level -/

section level

variable {V : Type} {K : ℕ}

/-- The position in the chain: `s`, the components `1, …, K`, `t`. -/
def pos : Bool ⊕ (Fin K × V) → ℕ
  | Sum.inl false => 0
  | Sum.inl true => K + 1
  | Sum.inr (j, _) => j + 1

/-- The nodes at which links are attached. -/
def isPort (port : Bool → V) : Bool ⊕ (Fin K × V) → Prop
  | Sum.inl _ => True
  | Sum.inr (_, x) => ∃ b, x = port b

/-- The node read in the component number `j`. -/
def comp (j : ℕ) : Bool ⊕ (Fin K × V) → Option V
  | Sum.inl _ => none
  | Sum.inr (i, x) => if i.val = j then some x else none

/-- Edges inside a component, and links between the ports of consecutive positions. -/
def SAdj (Adj : V → V → Prop) (port : Bool → V) (u v : Bool ⊕ (Fin K × V)) : Prop :=
  (∃ i x y, u = Sum.inr (i, x) ∧ v = Sum.inr (i, y) ∧ Adj x y) ∨
    (isPort port u ∧ isPort port v ∧ (pos u + 1 = pos v ∨ pos v + 1 = pos u))

/-- The end nodes of the links between the positions `l` and `l + 1`. -/
def atCut (port : Bool → V) (l : ℕ) (v : Bool ⊕ (Fin K × V)) : Prop :=
  isPort port v ∧ (pos v = l ∨ pos v = l + 1)

/-- The links between the positions `l` and `l + 1`. -/
def cross (l : ℕ) (u v : Bool ⊕ (Fin K × V)) : Prop :=
  (pos u ≤ l ∧ ¬ pos v ≤ l) ∨ (pos v ≤ l ∧ ¬ pos u ≤ l)

/-- Crossing a cut is decidable. -/
instance (l : ℕ) (u v : Bool ⊕ (Fin K × V)) : Decidable (cross l u v) := by
  unfold cross; infer_instance

open Classical in
/-- **The adversary's choice for a cut**: its first visited end node.  Exactly the links at this
node are cheap. -/
noncomputable def owner (port : Bool → V) (h : List (Bool ⊕ (Fin K × V))) (l : ℕ) :
    Option (Bool ⊕ (Fin K × V)) := h.find? (fun v => decide (atCut port l v))

open Classical in
/-- The true weight of a link. -/
noncomputable def linkW (σ ω : ℝ) (port : Bool → V) (h : List (Bool ⊕ (Fin K × V)))
    (u v : Bool ⊕ (Fin K × V)) : ℝ :=
  if owner port h (min (pos u) (pos v)) = some u ∨ owner port h (min (pos u) (pos v)) = some v
  then ω else (1 + σ) * ω

/-- A weight that is given inside the components, and by `f` between them. -/
def glue (g : ℕ → V → V → ℝ) (f : Bool ⊕ (Fin K × V) → Bool ⊕ (Fin K × V) → ℝ) (ω : ℝ)
    (u v : Bool ⊕ (Fin K × V)) : ℝ :=
  if pos u = pos v then
    match u, v with
    | Sum.inr (i, x), Sum.inr (_, y) => g i x y
    | _, _ => ω
  else f u v

/-- The nodes read in component `j`. -/
theorem comp_eq_some {j : ℕ} {u : Bool ⊕ (Fin K × V)} {x : V} :
    comp j u = some x ↔ ∃ h : j < K, u = Sum.inr (⟨j, h⟩, x) := by
  rcases u with b | ⟨i, y⟩
  · simp [comp]
  · simp only [comp]
    split_ifs with h
    · subst h; simp
    · constructor
      · intro h'; simp at h'
      · rintro ⟨h1, h2⟩
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h2
        exact absurd (by rw [h2.1]) h

/-- The nodes outside component `j` stand at another position. -/
theorem comp_eq_none {j : ℕ} (hj : j < K) {u : Bool ⊕ (Fin K × V)} :
    comp j u = none ↔ pos u ≠ j + 1 := by
  rcases u with (_ | _) | ⟨i, y⟩
  · simp [comp, pos]
  · simp only [comp, pos, true_iff]; omega
  · simp only [comp, pos]
    split_ifs with h
    · simp [h]
    · simp only [true_iff]; omega

/-- Component `j` stands at position `j + 1`. -/
theorem comp_pos {j : ℕ} {u : Bool ⊕ (Fin K × V)} {x : V} (h : comp j u = some x) :
    pos u = j + 1 := by
  obtain ⟨h1, rfl⟩ := comp_eq_some.1 h
  rfl

/-- The last position is `K + 1`. -/
theorem pos_le (u : Bool ⊕ (Fin K × V)) : pos u ≤ K + 1 := by
  rcases u with (_ | _) | ⟨i, y⟩ <;> simp only [pos] <;> omega

/-- An edge stays at its position or goes to a neighbouring one. -/
theorem SAdj.pos {Adj : V → V → Prop} {port : Bool → V} {u v : Bool ⊕ (Fin K × V)}
    (h : SAdj Adj port u v) : pos u = pos v ∨ pos u + 1 = pos v ∨ pos v + 1 = pos u := by
  rcases h with ⟨i, x, y, rfl, rfl, -⟩ | ⟨-, -, h⟩
  · exact Or.inl rfl
  · exact Or.inr h

/-- An edge between two positions joins ports. -/
theorem SAdj.port_of_ne {Adj : V → V → Prop} {port : Bool → V} {u v : Bool ⊕ (Fin K × V)}
    (h : SAdj Adj port u v) (hne : EstimatesLower.pos u ≠ EstimatesLower.pos v) :
    isPort port u ∧ isPort port v := by
  rcases h with ⟨i, x, y, rfl, rfl, -⟩ | ⟨h1, h2, -⟩
  · exact absurd rfl hne
  · exact ⟨h1, h2⟩

/-- Glued symmetric weights are symmetric. -/
theorem glue_symm {g : ℕ → V → V → ℝ} {f : Bool ⊕ (Fin K × V) → Bool ⊕ (Fin K × V) → ℝ} {ω : ℝ}
    (hg : ∀ i x y, g i x y = g i y x) (hf : ∀ u v, f u v = f v u) (u v : Bool ⊕ (Fin K × V)) :
    glue g f ω u v = glue g f ω v u := by
  unfold glue
  by_cases h : pos u = pos v
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rcases u with b | ⟨i, x⟩ <;> rcases v with b' | ⟨j, y⟩ <;> try rfl
    have : i = j := by simp only [pos] at h; exact Fin.ext (by omega)
    subst this; exact hg _ _ _
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; exact hf u v

/-- Gluing is monotone. -/
theorem glue_le {g g' : ℕ → V → V → ℝ} {f f' : Bool ⊕ (Fin K × V) → Bool ⊕ (Fin K × V) → ℝ}
    {ω ω' : ℝ} (hg : ∀ i x y, g i x y ≤ g' i x y) (hf : ∀ u v, f u v ≤ f' u v) (hω : ω ≤ ω')
    (u v : Bool ⊕ (Fin K × V)) : glue g f ω u v ≤ glue g' f' ω' u v := by
  unfold glue
  split_ifs
  · rcases u with b | ⟨i, x⟩ <;> rcases v with b' | ⟨j, y⟩ <;> first | exact hω | exact hg _ _ _
  · exact hf u v

/-- Gluing commutes with scaling. -/
theorem glue_mul {g : ℕ → V → V → ℝ} {f : Bool ⊕ (Fin K × V) → Bool ⊕ (Fin K × V) → ℝ}
    {ω c : ℝ} (u v : Bool ⊕ (Fin K × V)) :
    glue (fun i x y => c * g i x y) (fun u v => c * f u v) (c * ω) u v = c * glue g f ω u v := by
  unfold glue
  split_ifs
  · rcases u with b | ⟨i, x⟩ <;> rcases v with b' | ⟨j, y⟩ <;> rfl
  · rfl

/-- Link weights are symmetric. -/
theorem linkW_symm (σ ω : ℝ) (port : Bool → V) (h : List (Bool ⊕ (Fin K × V)))
    (u v : Bool ⊕ (Fin K × V)) : linkW σ ω port h u v = linkW σ ω port h v u := by
  unfold linkW
  rw [min_comm]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-! ### The first visit to a component -/

/-- The first visit of a node of a component comes from a visited node, by a step of the walk. -/
theorem pred_step {α : Type} {Q : α → Prop} : ∀ (Es : List (List α)),
    (∀ E ∈ Es, ∀ x, E.head? = some x → ¬ Q x) → ∀ A v B, Es.flatten = A ++ v :: B → Q v →
      ∃ z ∈ A, ∃ E ∈ Es, Step E z v
  | [], _, A, v, B, h, _ => by simp at h
  | E :: Es, hh, A, v, B, h, hv => by
    rw [List.flatten_cons, List.append_eq_append_iff] at h
    rcases h with ⟨A', rfl, h⟩ | ⟨C, rfl, h⟩
    · obtain ⟨z, hz, F, hF, hs⟩ := pred_step Es (fun F hF => hh F (by simp [hF])) A' v B h hv
      exact ⟨z, by simp [hz], F, by simp [hF], hs⟩
    · cases C with
      | nil =>
        obtain ⟨z, hz, -⟩ := pred_step Es (fun F hF => hh F (by simp [hF])) [] v B
          (by simpa using h.symm) hv
        simp at hz
      | cons c C =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        rcases List.eq_nil_or_concat A with rfl | ⟨A0, z, rfl⟩
        · exact absurd hv (hh _ List.mem_cons_self v (by simp))
        · exact ⟨z, by simp, _, List.mem_cons_self, A0, C, by simp⟩

variable {Adj : V → V → Prop} {port : Bool → V} {Es : List (List (Bool ⊕ (Fin K × V)))}

/-- What an owner inside component `j` tells: it is the first visited node of the component, which
was entered through the other cut. -/
theorem owner_spec (hV : Valid (SAdj Adj port) Sum.inl Es) {j l : ℕ} (hl : l = j ∨ l = j + 1)
    {u : Bool ⊕ (Fin K × V)} {x : V} (ho : owner port Es.flatten l = some u)
    (hu : comp j u = some x) :
    (Es.flatten.filterMap (comp j)).head? = some x ∧
      ∃ z, (∃ E ∈ Es, Step E z u) ∧ pos z ≠ j + 1 ∧ ¬ atCut port l z ∧
        ∀ l' u', atCut port l' z → owner port Es.flatten l' = some u' → pos u' ≠ j + 1 := by
  classical
  have hj : j < K := (comp_eq_some.1 hu).1
  have hpu := comp_pos hu
  have hmem : u ∈ Es.flatten := List.mem_of_find?_eq_some ho
  -- the first visited node of the component
  obtain ⟨v, hv⟩ : ∃ v, Es.flatten.find? (fun v => decide (pos v = j + 1)) = some v :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨u, hmem, by simpa using hpu⟩)
  obtain ⟨hpv, A, B, hAB, hA⟩ := List.find?_eq_some_iff_append.1 hv
  have hpv : pos v = j + 1 := by simpa using hpv
  have hA : ∀ a ∈ A, pos a ≠ j + 1 := fun a ha => by simpa using hA a ha
  have hheads : ∀ E ∈ Es, ∀ x, E.head? = some x → ¬ pos x = j + 1 := by
    intro E hE y hy
    obtain ⟨-, -, ⟨b, hb⟩, -⟩ := hV E hE
    rw [hb] at hy
    obtain rfl := Option.some.inj hy
    cases b <;> simp only [pos] <;> omega
  obtain ⟨z, hzA, E, hE, hs⟩ := pred_step Es hheads A v B hAB hpv
  have hadj : SAdj Adj port z v := hs.rel (hV E hE).2.1
  have hzv := hA z hzA
  have hport := hadj.port_of_ne (by rw [hpv]; exact hzv)
  have hvcut : atCut port l v := ⟨hport.2, by omega⟩
  have hfind : ∀ l' u', owner port Es.flatten l' = some u' →
      (u' ∈ A ∨ ((∀ a ∈ A, ¬ atCut port l' a) ∧ (atCut port l' v → u' = v))) := by
    intro l' u' h'
    unfold owner at h'
    rw [hAB, List.find?_append] at h'
    cases hc : A.find? (fun v => decide (atCut port l' v)) with
    | some y =>
      rw [hc] at h'
      simp only [Option.some_or, Option.some.injEq] at h'
      subst h'
      exact Or.inl (List.mem_of_find?_eq_some hc)
    | none =>
      rw [hc] at h'
      refine Or.inr ⟨fun a ha => by simpa using List.find?_eq_none.1 hc a ha, fun hv' => ?_⟩
      simp only [Option.none_or, List.find?_cons, hv', decide_true, Option.some.injEq] at h'
      exact h'.symm
  rcases hfind l u ho with h | ⟨h1, h2⟩
  · exact absurd hpu (hA u h)
  obtain rfl := h2 hvcut
  refine ⟨?_, z, ⟨E, hE, hs⟩, hzv, h1 z hzA, ?_⟩
  · have : A.filterMap (comp j) = [] := by
      rw [List.filterMap_eq_nil_iff]
      exact fun a ha => (comp_eq_none hj).2 (hA a ha)
    rw [hAB, List.filterMap_append, this, List.nil_append, List.filterMap_cons_some hu]
    rfl
  · intro l' u' hz ho'
    rcases hfind l' u' ho' with h | ⟨h, -⟩
    · exact hA u' h
    · exact absurd hz (h z hzA)

/-- No component owns both its cuts. -/
theorem owner_unique (hV : Valid (SAdj Adj port) Sum.inl Es) {j : ℕ}
    {u u' : Bool ⊕ (Fin K × V)} {x x' : V} (ho : owner port Es.flatten j = some u)
    (hu : comp j u = some x) (ho' : owner port Es.flatten (j + 1) = some u')
    (hu' : comp j u' = some x') : False := by
  obtain ⟨-, z, ⟨E, hE, hs⟩, hz, hz', h⟩ := owner_spec hV (Or.inl rfl) ho hu
  have hadj : SAdj Adj port z u := hs.rel (hV E hE).2.1
  have hpu := comp_pos hu
  have hp := hadj.port_of_ne (by rw [hpu]; exact hz)
  have h3 := hadj.pos
  refine h (j + 1) u' ⟨hp.1, ?_⟩ ho' (comp_pos hu')
  have : ¬ (pos z = j ∨ pos z = j + 1) := fun h => hz' ⟨hp.1, h⟩
  omega

/-! ### The excursions into component `j` -/

/-- All excursions into component `j`. -/
def subs (j : ℕ) (Es : List (List (Bool ⊕ (Fin K × V)))) : List (List V) :=
  Es.flatMap (parts (comp j))

/-- The excursions into component `j` together are its visits. -/
theorem subs_flatten (j : ℕ) : ∀ Es : List (List (Bool ⊕ (Fin K × V))),
    (subs j Es).flatten = Es.flatten.filterMap (comp j)
  | [] => rfl
  | E :: Es => by
    have ih := subs_flatten j Es
    unfold subs at ih ⊢
    rw [List.flatMap_cons, List.flatten_append, ih, parts_flatten, List.flatten_cons,
      List.filterMap_append]

/-- The excursions into component `j` are walks between its ports. -/
theorem subs_valid (hV : Valid (SAdj Adj port) Sum.inl Es) (j : ℕ) :
    Valid Adj port (subs j Es) := by
  intro F hF
  obtain ⟨E, hE, hF⟩ := List.mem_flatMap.1 hF
  obtain ⟨-, hc, ⟨b, hb⟩, b', hb'⟩ := hV E hE
  have h1 := parts_valid (q := comp j) (R := SAdj Adj port) (R' := Adj)
    (S := fun x => ∃ b, x = port b) (by
      intro u v x y huv hx hy
      have p1 := comp_pos hx
      have p2 := comp_pos hy
      rcases huv with ⟨i, x', y', rfl, rfl, h⟩ | ⟨-, -, h⟩
      · obtain ⟨_, e1⟩ := comp_eq_some.1 hx
        obtain ⟨_, e2⟩ := comp_eq_some.1 hy
        simp only [Sum.inr.injEq, Prod.mk.injEq] at e1 e2
        rw [← e1.2, ← e2.2]; exact h
      · omega) (by
      intro u v x huv hx hy
      obtain ⟨hj, rfl⟩ := comp_eq_some.1 hx
      have := (comp_eq_none hj).1 hy
      exact (huv.port_of_ne (by simpa [pos] using this.symm)).1) E hc
    (by intro a ha; rw [hb'] at ha; obtain rfl := Option.some.inj ha; rfl) F hF
  have h2 := (parts_heads (q := comp j) (R := SAdj Adj port) (S := fun x => ∃ b, x = port b) (by
      intro u v y huv hx hy
      obtain ⟨hj, rfl⟩ := comp_eq_some.1 hy
      have := (comp_eq_none hj).1 hx
      exact (huv.port_of_ne (by simpa [pos] using this)).2) E hc).1 (by rw [hb]; rfl) F hF
  obtain ⟨g1, g2, z, g3, c, rfl⟩ := h1
  obtain ⟨z', g4, c', rfl⟩ := h2
  exact ⟨g1, g2, ⟨c', g4⟩, c, g3⟩

/-- If the walk covers the level, the excursions cover component `j`. -/
theorem subs_cover (hC : ∀ v, v ∈ Es.flatten) {j : ℕ} (hj : j < K) (x : V) :
    x ∈ (subs j Es).flatten := by
  rw [subs_flatten, List.mem_filterMap]
  exact ⟨Sum.inr (⟨j, hj⟩, x), hC _, by simp [comp]⟩

/-- The steps inside component `j` are the steps of its excursions. -/
theorem subs_esum {M : Type} [AddCommMonoid M] (j : ℕ) (f : V → V → M)
    {F : Bool ⊕ (Fin K × V) → Bool ⊕ (Fin K × V) → M}
    (h1 : ∀ a b x y, comp j a = some x → comp j b = some y → F a b = f x y)
    (h2 : ∀ a b, comp j a = none ∨ comp j b = none → F a b = 0) :
    ∀ Es : List (List (Bool ⊕ (Fin K × V))), esum F Es = esum f (subs j Es)
  | [] => rfl
  | E :: Es => by
    have ih := subs_esum j f h1 h2 Es
    unfold subs at ih ⊢
    rw [List.flatMap_cons, esum_append, ← ih, esum_cons, stepSum_parts f h1 h2]

/-- The walk enters component `j` once per excursion. -/
theorem subs_enter (hV : Valid (SAdj Adj port) Sum.inl Es) (j : ℕ) :
    esum (fun a b => if comp j a = none ∧ comp j b ≠ none then 1 else 0) Es =
      (subs j Es).length := by
  induction Es with
  | nil => rfl
  | cons E Es ih =>
    have ih := ih (fun F hF => hV F (by simp [hF]))
    obtain ⟨-, -, ⟨b, hb⟩, -⟩ := hV E (by simp)
    have := enter_parts (comp j) E
    rw [hb] at this
    unfold subs at ih ⊢
    rw [esum_cons, ih, List.flatMap_cons, List.length_append, ← this]
    simp [comp]

/-- The walk leaves component `j` once per excursion. -/
theorem subs_leave (hV : Valid (SAdj Adj port) Sum.inl Es) (j : ℕ) :
    esum (fun a b => if comp j a ≠ none ∧ comp j b = none then 1 else 0) Es =
      (subs j Es).length := by
  induction Es with
  | nil => rfl
  | cons E Es ih =>
    have ih := ih (fun F hF => hV F (by simp [hF]))
    obtain ⟨-, -, -, b, hb⟩ := hV E (by simp)
    have := leave_parts (comp j) E
    rw [hb] at this
    unfold subs at ih ⊢
    rw [esum_cons, ih, List.flatMap_cons, List.length_append, ← this]
    simp [comp]

/-! ### Crossings of the cuts -/

/-- The number of crossings of the cut `l`. -/
def cnt (l : ℕ) (Es : List (List (Bool ⊕ (Fin K × V)))) : ℕ :=
  esum (fun u v => if cross l u v then 1 else 0) Es

/-- The crossings of the two cuts of component `j` are the entries and the exits. -/
theorem cnt_add (hV : Valid (SAdj Adj port) Sum.inl Es) {j : ℕ} (hj : j < K) :
    cnt j Es + cnt (j + 1) Es = 2 * (subs j Es).length := by
  have h1 := subs_enter hV j
  have h2 := subs_leave hV j
  have : cnt j Es + cnt (j + 1) Es =
      esum (fun a b => if comp j a = none ∧ comp j b ≠ none then 1 else 0) Es +
        esum (fun a b => if comp j a ≠ none ∧ comp j b = none then 1 else 0) Es := by
    unfold cnt
    rw [← esum_add, ← esum_add]
    refine esum_congr Es (fun E hE u v hs => ?_)
    have h3 := (hs.rel (hV E hE).2.1).pos
    simp only [ne_eq, comp_eq_none hj, cross]
    split_ifs <;> omega
  omega

/-- All cuts are crossed with the same parity. -/
theorem cnt_parity (hV : Valid (SAdj Adj port) Sum.inl Es) :
    ∃ N, ∀ l, l ≤ K → cnt l Es % 2 = N % 2 := by
  classical
  induction Es with
  | nil => exact ⟨0, fun l _ => rfl⟩
  | cons E Es ih =>
    obtain ⟨N, hN⟩ := ih (fun F hF => hV F (by simp [hF]))
    obtain ⟨-, -, ⟨b, hb⟩, b', hb'⟩ := hV E (by simp)
    refine ⟨(if b = b' then 0 else 1) + N, fun l hl => ?_⟩
    have h1 := hN l hl
    have h2 := parity_changes (fun u : Bool ⊕ (Fin K × V) => pos u ≤ l) E _ _ hb hb'
    unfold cnt at h1 ⊢
    rw [esum_cons, Nat.add_mod, h1, Nat.add_mod _ N]
    congr 2
    refine (Eq.trans ?_ h2).trans ?_
    · rfl
    · cases b <;> cases b' <;> simp [pos, hl]

/-- At most one cut is never crossed. -/
theorem cnt_zero (hV : Valid (SAdj Adj port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (x : V)
    {l l' : ℕ} (hl' : l' ≤ K) (h : l < l') (h0 : cnt l Es = 0) (h0' : cnt l' Es = 0) : False := by
  obtain ⟨E, hE, hv⟩ := List.mem_flatten.1 (hC (Sum.inr (⟨l, by omega⟩, x)))
  obtain ⟨-, -, ⟨b, hb⟩, -⟩ := hV E hE
  have key : ∀ m, cnt m Es = 0 →
      stepSum (fun a b : Bool ⊕ (Fin K × V) =>
        if (pos a ≤ m ∧ ¬ pos b ≤ m) ∨ (pos b ≤ m ∧ ¬ pos a ≤ m) then 1 else 0) E = 0 := by
    intro m hm
    unfold cnt at hm
    obtain ⟨S, T, rfl⟩ := List.append_of_mem hE
    rw [esum_append, esum_cons] at hm
    have : stepSum (fun u v : Bool ⊕ (Fin K × V) => if cross m u v then 1 else 0) E = 0 := by
      omega
    exact this
  have h1 := side_const (fun u : Bool ⊕ (Fin K × V) => pos u ≤ l) E _ hb (key l h0) _ hv
  have h2 := side_const (fun u : Bool ⊕ (Fin K × V) => pos u ≤ l') E _ hb (key l' h0') _ hv
  cases b <;> simp only [pos] at h1 h2 <;> omega

end level

/-! ## The accounting -/

/-- **The count of one level**, as arithmetic.  `c l` crossings of cut `l` cost `L l`; `y j` is what
component `j` pays above `a`; `A l` and `B l` say that cut `l` is crossed once over a cheap link of
the component on its right or on its left. -/
theorem accounting {K : ℕ} {σ ω : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 2) (hω : 0 < ω) (c : ℕ → ℕ)
    (L y : ℕ → ℝ) (A B : ℕ → Prop) (hodd : ∀ l, l ≤ K → c l % 2 = 1)
    (hL : ∀ l, l ≤ K → ω * c l ≤ L l)
    (hc : ∀ l, l ≤ K → c l = 1 → (1 + σ) * ω ≤ L l ∨ A l ∨ B l)
    (hy : ∀ j, j < K → 0 ≤ y j)
    (hAB : ∀ j, j < K → A j ∨ B (j + 1) → σ * ω ≤ y j ∨ 3 ≤ c j ∨ 3 ≤ c (j + 1))
    (hn : ∀ j, j < K → ¬ (A j ∧ B (j + 1))) :
    K * ((1 + σ) * ω) ≤ ∑ l ∈ Finset.range (K + 1), L l + ∑ j ∈ Finset.range K, y j := by
  classical
  have hσω : 0 ≤ σ * ω := mul_nonneg h0 hω.le
  have hσω' : σ * ω ≤ ω / 2 := by nlinarith
  let α : ℕ → ℝ := fun l => if A l then σ * ω else 0
  let β : ℕ → ℝ := fun l => if B l then σ * ω else 0
  let g : ℕ → ℝ := fun l => if 3 ≤ c l then σ * ω else 0
  have hα : ∀ l, 0 ≤ α l ∧ α l ≤ σ * ω := fun l => by
    simp only [α]; split_ifs <;> constructor <;> linarith
  have hβ : ∀ l, 0 ≤ β l ∧ β l ≤ σ * ω := fun l => by
    simp only [β]; split_ifs <;> constructor <;> linarith
  have hg : ∀ l, 0 ≤ g l := fun l => by simp only [g]; split_ifs <;> linarith
  have e1 : ∀ l ∈ Finset.range (K + 1), (1 + σ) * ω ≤ L l + α l + β l - 2 * g l := by
    intro l hl
    have hl : l ≤ K := by simpa [Nat.lt_succ_iff] using hl
    have p1 := hodd l hl
    have p2 := hL l hl
    have p3 := hα l
    have p4 := hβ l
    by_cases h3 : 3 ≤ c l
    · have : (3 : ℝ) ≤ c l := by exact_mod_cast h3
      have : ω * 3 ≤ ω * c l := mul_le_mul_of_nonneg_left this hω.le
      simp only [g, h3, ite_true]
      linarith
    · have hc1 : c l = 1 := by omega
      simp only [g, h3, ite_false]
      rw [hc1] at p2
      push_cast at p2
      rcases hc l hl hc1 with h | h | h
      · linarith
      · have : α l = σ * ω := by simp only [α, h, ite_true]
        linarith
      · have : β l = σ * ω := by simp only [β, h, ite_true]
        linarith
  have e2 : ∀ j ∈ Finset.range K, α j + β (j + 1) ≤ y j + (g j + g (j + 1)) := by
    intro j hj
    have hj : j < K := by simpa using hj
    have p1 := hy j hj
    have p2 := hg j
    have p3 := hg (j + 1)
    by_cases h : A j ∨ B (j + 1)
    · have : α j + β (j + 1) ≤ σ * ω := by
        have := hn j hj
        simp only [α, β]
        by_cases hA : A j <;> by_cases hB : B (j + 1) <;> simp_all
      rcases hAB j hj h with h | h | h
      · linarith
      · have : g j = σ * ω := by simp only [g, h, ite_true]
        linarith
      · have : g (j + 1) = σ * ω := by simp only [g, h, ite_true]
        linarith
    · have h' := not_or.1 h
      have : α j + β (j + 1) = 0 := by simp [α, β, h'.1, h'.2]
      linarith
  have s1 := Finset.sum_le_sum e1
  have s2 := Finset.sum_le_sum e2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum] at s1 s2
  have t1 := Finset.sum_range_succ α K
  have t2 := Finset.sum_range_succ' β K
  have t3 := Finset.sum_range_succ g K
  have t4 := Finset.sum_range_succ' g K
  have t5 := hα K
  have t6 := hβ 0
  have t7 := hg K
  have t8 := hg 0
  push_cast at s1
  nlinarith

/-- Even crossing numbers of which at most one vanishes. -/
theorem even_sum {K : ℕ} (c : ℕ → ℕ) (h : ∀ l, l ≤ K → c l % 2 = 0)
    (h0 : ∀ l l', l < l' → l' ≤ K → ¬ (c l = 0 ∧ c l' = 0)) :
    2 * K ≤ ∑ l ∈ Finset.range (K + 1), c l := by
  by_cases hz : ∃ l, l ≤ K ∧ c l = 0
  · obtain ⟨m, hm, hm0⟩ := hz
    have hmem : m ∈ Finset.range (K + 1) := by simp; omega
    rw [← Finset.add_sum_erase _ (fun l => c l) hmem, hm0, zero_add]
    have : ∀ l ∈ (Finset.range (K + 1)).erase m, 2 ≤ c l := by
      intro l hl
      simp only [Finset.mem_erase, Finset.mem_range] at hl
      have h1 := h l (by omega)
      have h2 : c l ≠ 0 := by
        intro h2
        rcases lt_or_gt_of_ne hl.1 with h3 | h3
        · exact h0 l m h3 hm ⟨h2, hm0⟩
        · exact h0 m l h3 (by omega) ⟨hm0, h2⟩
      omega
    have : ((Finset.range (K + 1)).erase m).card • 2 ≤
        ∑ l ∈ (Finset.range (K + 1)).erase m, c l := Finset.card_nsmul_le_sum _ _ _ this
    rw [Finset.card_erase_of_mem hmem, Finset.card_range, smul_eq_mul] at this
    omega
  · have : ∀ l ∈ Finset.range (K + 1), 2 ≤ c l := by
      intro l hl
      have hl : l ≤ K := by simpa [Nat.lt_succ_iff] using hl
      have h1 := h l hl
      have h2 : c l ≠ 0 := fun h2 => hz ⟨l, hl, h2⟩
      omega
    have : (Finset.range (K + 1)).card • 2 ≤ ∑ l ∈ Finset.range (K + 1), c l :=
      Finset.card_nsmul_le_sum _ _ _ this
    rw [Finset.card_range, smul_eq_mul] at this
    omega

section lower

variable {σ a p ω : ℝ} (G : Gadget σ a p ω) {K : ℕ}

/-- The true weights of one more level after the walk `h`. -/
noncomputable def SW (h : List (Bool ⊕ (Fin K × G.V))) :
    Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → ℝ :=
  glue (fun j => G.W (h.filterMap (comp j))) (linkW σ ω G.port h) ω

/-- What the walk pays inside component `j`. -/
noncomputable def inside (Es : List (List (Bool ⊕ (Fin K × G.V)))) (j : ℕ) : ℝ :=
  esum (G.W (subs j Es).flatten) (subs j Es)

/-- What the walk pays on the links of the cut `l`. -/
noncomputable def cutW (Es : List (List (Bool ⊕ (Fin K × G.V)))) (l : ℕ) : ℝ :=
  esum (fun u v => if cross l u v then SW G Es.flatten u v else 0) Es

variable {Es : List (List (Bool ⊕ (Fin K × G.V)))}

/-- Between two positions the weight is the link weight. -/
theorem SW_of_ne (h : List (Bool ⊕ (Fin K × G.V))) {u v : Bool ⊕ (Fin K × G.V)}
    (hne : pos u ≠ pos v) : SW G h u v = linkW σ ω G.port h u v := by
  unfold SW glue; rw [ite_eq_right hne]

/-- A crossing changes the position. -/
theorem cross_ne {l : ℕ} {u v : Bool ⊕ (Fin K × G.V)} (h : cross l u v) : pos u ≠ pos v := by
  unfold cross at h; omega

/-- A link weighs at least `ω`. -/
theorem linkW_ge (h0 : 0 ≤ σ) (hω : 0 < ω) (h : List (Bool ⊕ (Fin K × G.V)))
    (u v : Bool ⊕ (Fin K × G.V)) : ω ≤ linkW σ ω G.port h u v := by
  unfold linkW
  split_ifs
  · exact le_rfl
  · nlinarith

/-- The weight of a step is paid in one component or on one cut. -/
theorem SW_split (h : List (Bool ⊕ (Fin K × G.V))) {u v : Bool ⊕ (Fin K × G.V)}
    (huv : SAdj G.Adj G.port u v) : SW G h u v =
      (∑ j ∈ Finset.range K, match comp j u, comp j v with
        | some x, some y => G.W (h.filterMap (comp j)) x y
        | _, _ => 0) +
      ∑ l ∈ Finset.range (K + 1), if cross l u v then SW G h u v else 0 := by
  by_cases hp : pos u = pos v
  · rcases huv with ⟨i, x, y, rfl, rfl, -⟩ | ⟨-, -, h⟩
    · rw [Finset.sum_eq_single i.val, Finset.sum_eq_zero, add_zero]
      · simp [comp, SW, glue, pos]
      · intro l _
        rw [ite_eq_right (by simp [cross, pos])]
      · intro j _ hj
        simp [comp, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_range.2 i.2) h
    · omega
  · rw [Finset.sum_eq_zero, zero_add, Finset.sum_eq_single (min (pos u) (pos v))]
    · have := huv.pos
      rw [ite_eq_left]; unfold cross; omega
    · intro l _ hl
      have := huv.pos
      rw [ite_eq_right]; unfold cross; omega
    · intro h
      have h1 := pos_le u
      have h2 := pos_le v
      exact absurd (Finset.mem_range.2 (by omega)) h
    · intro j _
      cases hu : comp j u with
      | none => rfl
      | some x =>
        cases hv : comp j v with
        | none => rfl
        | some y => exact absurd ((comp_pos hu).trans (comp_pos hv).symm) hp

/-- The cost is the cost inside the components plus the cost on the cuts. -/
theorem cost_split (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) :
    esum (SW G Es.flatten) Es =
      ∑ j ∈ Finset.range K, inside G Es j + ∑ l ∈ Finset.range (K + 1), cutW G Es l := by
  rw [esum_congr Es (fun E hE u v hs => SW_split G Es.flatten (hs.rel (hV E hE).2.1)), esum_add,
    esum_sum, esum_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold inside
  rw [subs_flatten]
  refine subs_esum j _ ?_ ?_ Es
  · intro a b x y ha hb; simp only [ha, hb]
  · rintro a b (h | h)
    · simp only [h]
    · simp only [h]; split <;> simp_all

/-- Every component costs at least `a`. -/
theorem inside_ge (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) {j : ℕ}
    (hj : j < K) : a ≤ inside G Es j :=
  G.any _ (subs_valid hV j) (subs_cover hC hj)

/-- Every crossing costs at least `ω`. -/
theorem cutW_ge (h0 : 0 ≤ σ) (hω : 0 < ω) (l : ℕ) : ω * cnt l Es ≤ cutW G Es l := by
  unfold cnt
  rw [← esum_ite]
  refine esum_le Es (fun E _ u v _ => ?_)
  split_ifs with h
  · rw [SW_of_ne G _ (cross_ne G h)]; exact linkW_ge G h0 hω _ u v
  · exact le_rfl

/-- Cut `l` is crossed once, over a link of its owner, which stands at position `i`. -/
def Cheap (Es : List (List (Bool ⊕ (Fin K × G.V)))) (l i : ℕ) : Prop :=
  cnt l Es = 1 ∧ ∃ w, owner G.port Es.flatten l = some w ∧ pos w = i ∧
    ∃ E ∈ Es, ∃ u v, Step E u v ∧ cross l u v ∧ (w = u ∨ w = v)

/-- A cut crossed once is dear, or cheap for the component on its right or on its left. -/
theorem cut_alt (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {l : ℕ} (hc : cnt l Es = 1) :
    (1 + σ) * ω ≤ cutW G Es l ∨ Cheap G Es l (l + 1) ∨ Cheap G Es l l := by
  by_cases h : ∃ E ∈ Es, ∃ u v, Step E u v ∧ cross l u v ∧
      (owner G.port Es.flatten l = some u ∨ owner G.port Es.flatten l = some v)
  · obtain ⟨E, hE, u, v, hs, hx, ho⟩ := h
    have h1 := (hs.rel (hV E hE).2.1).pos
    have h2 := hx
    unfold cross at h2
    right
    rcases ho with ho | ho
    · by_cases hp : pos u = l + 1
      · exact Or.inl ⟨hc, u, ho, hp, E, hE, u, v, hs, hx, Or.inl rfl⟩
      · exact Or.inr ⟨hc, u, ho, by omega, E, hE, u, v, hs, hx, Or.inl rfl⟩
    · by_cases hp : pos v = l + 1
      · exact Or.inl ⟨hc, v, ho, hp, E, hE, u, v, hs, hx, Or.inr rfl⟩
      · exact Or.inr ⟨hc, v, ho, by omega, E, hE, u, v, hs, hx, Or.inr rfl⟩
  · left
    have : cutW G Es l = (1 + σ) * ω * cnt l Es := by
      unfold cnt
      rw [← esum_ite]
      refine esum_congr Es (fun E hE u v hs => ?_)
      by_cases hx : cross l u v
      · rw [ite_eq_left hx, ite_eq_left hx, SW_of_ne G _ (cross_ne G hx)]
        have h1 := (hs.rel (hV E hE).2.1).pos
        have h2 := hx
        unfold cross at h2
        have h3 : min (pos u) (pos v) = l := by omega
        unfold linkW
        rw [h3, ite_eq_right]
        exact fun ho => h ⟨E, hE, u, v, hs, hx, ho⟩
      · rw [ite_eq_right hx, ite_eq_right hx]
    rw [this, hc]; simp

/-- **A cheap single crossing**: if both cuts of component `j` are crossed once and one of them over
a link of component `j`, the walk returned to the port at which it entered the component. -/
theorem cheap_comp (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    {j l l' : ℕ} (hj : j < K) (hl : (l = j ∧ l' = j + 1) ∨ (l = j + 1 ∧ l' = j))
    (h : Cheap G Es l (j + 1)) (h' : cnt l' Es = 1) : a + σ * ω ≤ inside G Es j := by
  obtain ⟨hc, w, ho, hw, E, hE, u, v, hs, hx, hwuv⟩ := h
  obtain ⟨x, hwx⟩ : ∃ x, comp j w = some x :=
    Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw)
  obtain ⟨hhead, z, ⟨F, hF, hsF⟩, hz, hzc, -⟩ :=
    owner_spec hV (by omega : l = j ∨ l = j + 1) ho hwx
  have hlen : (subs j Es).length = 1 := by
    have := cnt_add hV hj
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hent := subs_enter hV j
  have hadj := hs.rel (hV E hE).2.1
  have hadjF := hsF.rel (hV F hF).2.1
  -- the crossing leaves the component
  have huw : w = u := by
    rcases hwuv with h | h
    · exact h
    · exfalso
      subst h
      have key : esum (fun a b => if cross l a b ∧ pos a ≠ j + 1 ∧ pos b = j + 1 then 1 else 0) Es +
          esum (fun a b => if cross l' a b ∧ pos a ≠ j + 1 ∧ pos b = j + 1 then 1 else 0) Es =
          esum (fun a b => if comp j a = none ∧ comp j b ≠ none then 1 else 0) Es := by
        rw [← esum_add]
        refine esum_congr Es (fun E hE u v hs => ?_)
        have h3 := (hs.rel (hV E hE).2.1).pos
        simp only [ne_eq, comp_eq_none hj, not_not]
        by_cases h4 : ¬ pos u = j + 1 ∧ pos v = j + 1
        · by_cases h5 : cross l u v
          · have h6 : ¬ cross l' u v := by unfold cross at h5 ⊢; omega
            rw [ite_eq_left ⟨h5, h4⟩, ite_eq_right (fun h => h6 h.1), ite_eq_left h4]
          · have h6 : cross l' u v := by unfold cross at h5 ⊢; omega
            rw [ite_eq_right (fun h => h5 h.1), ite_eq_left ⟨h6, h4⟩, ite_eq_left h4]
        · rw [ite_eq_right (fun h => h4 h.2), ite_eq_right (fun h => h4 h.2), ite_eq_right h4]
      have q1 : cross l u w ∧ pos u ≠ j + 1 ∧ pos w = j + 1 :=
        ⟨hx, by rw [← hw]; exact cross_ne G hx, hw⟩
      have q2 : cross l' z w ∧ pos z ≠ j + 1 ∧ pos w = j + 1 := by
        refine ⟨?_, hz, hw⟩
        have p1 := (hadjF.port_of_ne (by rw [hw]; exact hz)).1
        have p2 := hadjF.pos
        have p3 : ¬ (pos z = l ∨ pos z = l + 1) := fun h => hzc ⟨p1, h⟩
        unfold cross; omega
      have k1 : 1 ≤ esum
          (fun a b => if cross l a b ∧ pos a ≠ j + 1 ∧ pos b = j + 1 then 1 else 0) Es := by
        refine le_trans (le_of_eq ?_) (le_esum _ hE hs)
        exact (ite_eq_left q1).symm
      have k2 : 1 ≤ esum
          (fun a b => if cross l' a b ∧ pos a ≠ j + 1 ∧ pos b = j + 1 then 1 else 0) Es := by
        refine le_trans (le_of_eq ?_) (le_esum _ hF hsF)
        exact (ite_eq_left q2).symm
      omega
  subst huw
  have hvn : comp j v = none := by
    rw [comp_eq_none hj, ← hw]; exact (cross_ne G hx).symm
  obtain ⟨E', hE', hlast⟩ := last_parts hwx hvn E hs
  obtain ⟨E0, hE0⟩ := List.length_eq_one_iff.1 hlen
  have : E' = E0 := by
    have : E' ∈ subs j Es := List.mem_flatMap.2 ⟨E, hE, hE'⟩
    rw [hE0] at this; simpa using this
  subst this
  have hV' := subs_valid hV j
  have hC' := fun x => subs_cover hC hj x
  rw [← subs_flatten] at hhead
  unfold inside
  rw [hE0] at hV' hC' hhead ⊢
  have e : [E'].flatten = E' := by simp
  rw [e] at hC' hhead ⊢
  have := G.closed E' hV' hC' (hhead.trans hlast.symm)
  simpa [esum] using this

/-- **Every covering set of excursions pays the online cost of the level.** -/
theorem lower_any (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 2) (hω : 0 < ω)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) :
    K * (a + (1 + σ) * ω) ≤ esum (SW G Es.flatten) Es := by
  rw [cost_split G hV]
  obtain ⟨N, hN⟩ := cnt_parity hV
  have hin : ∀ j ∈ Finset.range K, a ≤ inside G Es j :=
    fun j hj => inside_ge G hV hC (Finset.mem_range.1 hj)
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · have s1 := Finset.sum_le_sum hin
    have s2 := Finset.sum_le_sum (fun l (_ : l ∈ Finset.range (K + 1)) =>
      cutW_ge G (Es := Es) h0 hω l)
    have s3 := even_sum (K := K) (fun l => cnt l Es) (fun l hl => (hN l hl).trans h)
      (fun l l' hll hl' hz => cnt_zero hV hC (G.port false) hl' hll hz.1 hz.2)
    have s4 : (2 : ℝ) * K ≤ ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) := by exact_mod_cast s3
    rw [← Finset.mul_sum] at s2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1
    have s5 := mul_le_mul_of_nonneg_left s4 hω.le
    have s6 : (K : ℝ) * ω * σ ≤ K * ω * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  · have s1 := accounting (K := K) h0 h1 hω (fun l => cnt l Es) (cutW G Es)
      (fun j => inside G Es j - a) (fun l => Cheap G Es l (l + 1)) (fun l => Cheap G Es l l)
      (fun l hl => (hN l hl).trans h) (fun l _ => cutW_ge G h0 hω l)
      (fun l _ hc => cut_alt G hV hc)
      (fun j hj => sub_nonneg.2 (inside_ge G hV hC hj)) (by
        intro j hj hAB
        have o1 := (hN j hj.le).trans h
        have o2 := (hN (j + 1) hj).trans h
        by_cases h3 : 3 ≤ cnt j Es
        · exact Or.inr (Or.inl h3)
        by_cases h4 : 3 ≤ cnt (j + 1) Es
        · exact Or.inr (Or.inr h4)
        left
        rcases hAB with hA | hB
        · have := cheap_comp G hV hC hj (Or.inl ⟨rfl, rfl⟩) hA (by omega)
          linarith
        · have := cheap_comp G hV hC hj (Or.inr ⟨rfl, rfl⟩) hB (by omega)
          linarith) (by
        rintro j hj ⟨⟨-, w, ho, hw, -⟩, -, w', ho', hw', -⟩
        obtain ⟨x, hx⟩ : ∃ x, comp j w = some x :=
          Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw)
        obtain ⟨x', hx'⟩ : ∃ x, comp j w' = some x :=
          Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw')
        exact owner_unique hV ho hx ho' hx')
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1
    linarith

/-- **A single excursion that returns to its first port pays more.** -/
theorem lower_closed (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 2) (hω : 0 < ω)
    {E : List (Bool ⊕ (Fin K × G.V))}
    (hV : Valid (SAdj G.Adj G.port) Sum.inl [E]) (hC : ∀ v, v ∈ E) (hE : E.head? = E.getLast?) :
    K * (a + (1 + σ) * ω) + σ * (K * ω) ≤ stepSum (SW G E) E := by
  have hC' : ∀ v, v ∈ [E].flatten := by simpa using hC
  have e : stepSum (SW G E) E = esum (SW G [E].flatten) [E] := by simp [esum]
  rw [e, cost_split G hV]
  obtain ⟨-, -, ⟨b, hb⟩, -⟩ := hV E (by simp)
  have hc : ∀ l ∈ Finset.range (K + 1), ω * 2 ≤ cutW G [E] l := by
    intro l hl
    have hl : l ≤ K := by simpa [Nat.lt_succ_iff] using hl
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hω.le) (cutW_ge G h0 hω l)
    have p1 := parity_changes (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ l) E _ _ hb (hE ▸ hb)
    simp only [ite_true] at p1
    have p2 : cnt l [E] = stepSum (fun a b : Bool ⊕ (Fin K × G.V) =>
        if (pos a ≤ l ∧ ¬ pos b ≤ l) ∨ (pos b ≤ l ∧ ¬ pos a ≤ l) then 1 else 0) E := by
      unfold cnt; rw [esum_cons, esum_nil, add_zero]; rfl
    have p3 : cnt l [E] ≠ 0 := by
      intro h
      have k := side_const (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ l) E _ hb (p2 ▸ h)
      have k1 := (k (Sum.inl false) (hC _)).trans (k (Sum.inl true) (hC _)).symm
      simp only [pos] at k1
      omega
    have : 2 ≤ cnt l [E] := by omega
    exact_mod_cast this
  have s1 := Finset.sum_le_sum
    (fun j (hj : j ∈ Finset.range K) => inside_ge G hV hC' (Finset.mem_range.1 hj))
  have s2 := Finset.sum_le_sum hc
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  push_cast at s2
  have s6 : (K : ℝ) * ω * (2 * σ) ≤ K * ω * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end lower

/-! ## The offline tour -/

/-- Walks joined by links. -/
theorem join_walks {α : Type} (f : α → α → ℝ) (R : α → α → Prop) (c : ℕ → ℝ) (ω : ℝ)
    (seg : ℕ → List α) (i o : ℕ → α) : ∀ n,
    (∀ k, k ≤ n → (seg k).head? = some (i k) ∧ (seg k).getLast? = some (o k) ∧
      (seg k).IsChain R ∧ stepSum f (seg k) ≤ c k) →
    (∀ k, k < n → R (o k) (i (k + 1)) ∧ f (o k) (i (k + 1)) ≤ ω) →
    ∃ P : List α, P.head? = some (i 0) ∧ P.getLast? = some (o n) ∧ P.IsChain R ∧
      (∀ k, k ≤ n → ∀ x ∈ seg k, x ∈ P) ∧
      stepSum f P ≤ ∑ k ∈ Finset.range (n + 1), c k + n * ω
  | 0, h, _ => by
    obtain ⟨h1, h2, h3, h4⟩ := h 0 le_rfl
    refine ⟨seg 0, h1, h2, h3, fun k hk x hx => ?_, by simpa using h4⟩
    obtain rfl : k = 0 := by omega
    exact hx
  | n + 1, h, hl => by
    obtain ⟨P, p1, p2, p3, p4, p5⟩ := join_walks f R c ω seg i o n
      (fun k hk => h k (by omega)) (fun k hk => hl k (by omega))
    obtain ⟨h1, h2, h3, h4⟩ := h (n + 1) le_rfl
    obtain ⟨l1, l2⟩ := hl n (by omega)
    refine ⟨P ++ seg (n + 1), ?_, ?_, ?_, fun k hk x hx => ?_, ?_⟩
    · rw [List.head?_append, p1]; rfl
    · rw [List.getLast?_append, h2]; rfl
    · rw [List.isChain_append]
      refine ⟨p3, h3, fun x hx y hy => ?_⟩
      rw [p2] at hx; rw [h1] at hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact l1
    · rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
      · exact List.mem_append_left _ (p4 k (by omega) x hx)
      · obtain rfl : k = n + 1 := by omega
        exact List.mem_append_right _ hx
    · rw [stepSum_append f h1 P p2, Finset.sum_range_succ]
      push_cast
      linarith

section tour

variable {σ a p ω : ℝ} (G : Gadget σ a p ω) {K : ℕ} {Es : List (List (Bool ⊕ (Fin K × G.V)))}

/-- The port at which the tour stands at position `k`, when it uses the port `d j` of component
`j`. -/
def stand (K : ℕ) {V : Type} (port : Bool → V) (d : ℕ → Bool) : ℕ → Bool ⊕ (Fin K × V)
  | 0 => Sum.inl false
  | j + 1 => if h : j < K then Sum.inr (⟨j, h⟩, port (d j)) else Sum.inl true

/-- The part of the tour at position `k`. -/
def segment (K : ℕ) {V : Type} (T : ℕ → List V) : ℕ → List (Bool ⊕ (Fin K × V))
  | 0 => [Sum.inl false]
  | j + 1 => if h : j < K then (T j).map (fun x => Sum.inr (⟨j, h⟩, x)) else [Sum.inl true]

/-- The tour stands at a port of its position. -/
theorem stand_pos {V : Type} (port : Bool → V) (d : ℕ → Bool) {k : ℕ} (hk : k ≤ K + 1) :
    pos (stand K port d k) = k ∧ isPort port (stand K port d k) := by
  cases k with
  | zero => exact ⟨rfl, trivial⟩
  | succ j =>
    by_cases h : j < K
    · simp only [stand, h, dite_true]
      exact ⟨rfl, _, rfl⟩
    · simp only [stand, h, dite_false]
      refine ⟨?_, trivial⟩
      simp only [pos]; omega

/-- The choice of the entry ports: the tour leaves every component at the port that the component
owns on its right cut, and enters it at the port that it owns on its left cut. -/
theorem choose_ports (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (j : ℕ) : ∃ d : Bool,
    (∀ (h : j < K) b, owner G.port Es.flatten j = some (Sum.inr (⟨j, h⟩, G.port b)) → d = b) ∧
    ∀ (h : j < K) b, owner G.port Es.flatten (j + 1) = some (Sum.inr (⟨j, h⟩, G.port b)) →
      (!d) = b := by
  have hinj : ∀ b b', G.port b = G.port b' → b = b' := by
    intro b b' h
    have := G.port_ne
    cases b <;> cases b' <;> first | rfl | exact absurd h this | exact absurd h.symm this
  by_cases h1 : ∃ (h : j < K) (b : Bool),
      owner G.port Es.flatten j = some (Sum.inr (⟨j, h⟩, G.port b))
  · obtain ⟨h, b, hb⟩ := h1
    refine ⟨b, fun h' b' hb' => ?_, fun h' b' hb' => ?_⟩
    · rw [hb] at hb'
      simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at hb'
      exact hinj _ _ hb'
    · exact (owner_unique hV (j := j) hb (comp_eq_some.2 ⟨h, rfl⟩) hb'
        (comp_eq_some.2 ⟨h, rfl⟩)).elim
  · by_cases h2 : ∃ (h : j < K) (b : Bool),
        owner G.port Es.flatten (j + 1) = some (Sum.inr (⟨j, h⟩, G.port b))
    · obtain ⟨h, b, hb⟩ := h2
      refine ⟨!b, fun h' b' hb' => (h1 ⟨h', b', hb'⟩).elim, fun h' b' hb' => ?_⟩
      rw [hb] at hb'
      simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at hb'
      rw [Bool.not_not]; exact hinj _ _ hb'
    · exact ⟨false, fun h' b' hb' => (h1 ⟨h', b', hb'⟩).elim,
        fun h' b' hb' => (h2 ⟨h', b', hb'⟩).elim⟩

/-- A tour of a component in either direction. -/
theorem tour_dir {Fs : List (List G.V)} (hV : Valid G.Adj G.port Fs)
    (hC : ∀ v, v ∈ Fs.flatten) (d : Bool) :
    ∃ P, P.head? = some (G.port d) ∧ P.getLast? = some (G.port (!d)) ∧ P.IsChain G.Adj ∧
      (∀ v, v ∈ P) ∧ stepSum (G.W Fs.flatten) P ≤ p := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := G.tour Fs hV hC
  cases d with
  | false => exact ⟨P, h1, h2, h3, h4, h5⟩
  | true =>
    refine ⟨P.reverse, by rw [List.head?_reverse]; exact h2,
      by rw [List.getLast?_reverse]; exact h1, ?_, fun v => List.mem_reverse.2 (h4 v), ?_⟩
    · rw [List.isChain_reverse]
      exact h3.imp (fun x y h => G.adj_symm x y h)
    · rw [stepSum_reverse _ (G.W_symm _)]; exact h5

/-- A walk through the whole level from walks through the components. -/
theorem level_walk {V : Type} {Adj : V → V → Prop} {port : Bool → V}
    (f : Bool ⊕ (Fin K × V) → Bool ⊕ (Fin K × V) → ℝ) (c ω : ℝ) (d : ℕ → Bool) (T : ℕ → List V)
    (hT : ∀ (j : ℕ) (hj : j < K), (T j).head? = some (port (d j)) ∧
      (T j).getLast? = some (port (!d j)) ∧ (T j).IsChain Adj ∧ (∀ v, v ∈ T j) ∧
        stepSum f ((T j).map (fun x => Sum.inr (⟨j, hj⟩, x))) ≤ c)
    (hf : ∀ k, k ≤ K → f (stand K port (fun j => !d j) k) (stand K port d (k + 1)) ≤ ω) :
    ∃ P, P.head? = some (Sum.inl false) ∧ P.getLast? = some (Sum.inl true) ∧
      P.IsChain (SAdj Adj port) ∧ (∀ v, v ∈ P) ∧ stepSum f P ≤ K * c + (K + 1) * ω := by
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := join_walks f (SAdj Adj port)
    (fun k => if k = 0 ∨ K < k then 0 else c) ω (segment K T) (stand K port d)
    (stand K port (fun j => !d j)) (K + 1) (by
      intro k hk
      cases k with
      | zero => exact ⟨rfl, rfl, by simp [segment], by simp [segment, stepSum]⟩
      | succ j =>
        by_cases hj : j < K
        · obtain ⟨t1, t2, t3, -, t5⟩ := hT j hj
          simp only [segment, stand, hj, dite_true]
          refine ⟨by rw [List.head?_map, t1]; rfl, by rw [List.getLast?_map, t2]; rfl, ?_, ?_⟩
          · rw [List.isChain_map]
            exact t3.imp (fun x y h => Or.inl ⟨_, x, y, rfl, rfl, h⟩)
          · rw [ite_eq_right (by omega)]; exact t5
        · simp only [segment, stand, hj, dite_false]
          refine ⟨rfl, rfl, by simp, ?_⟩
          rw [ite_eq_left (by omega)]; simp [stepSum]) (by
      intro k hk
      obtain ⟨a1, a2⟩ := stand_pos (K := K) port (fun j => !d j) (show k ≤ K + 1 by omega)
      obtain ⟨b1, b2⟩ := stand_pos (K := K) port d (show k + 1 ≤ K + 1 by omega)
      exact ⟨Or.inr ⟨a2, b2, Or.inl (by omega)⟩, hf k (by omega)⟩)
  refine ⟨P, p1, ?_, p3, ?_, p5.trans (le_of_eq ?_)⟩
  · rw [p2]; simp [stand]
  · rintro ((_ | _) | ⟨i, x⟩)
    · exact p4 0 (by omega) _ (by simp [segment])
    · exact p4 (K + 1) le_rfl _ (by simp [segment])
    · refine p4 (i.val + 1) (by omega) _ ?_
      simp only [segment, i.2, dite_true]
      exact List.mem_map.2 ⟨x, (hT i.val i.2).2.2.2.1 x, rfl⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', ite_eq_left (Or.inl rfl),
      ite_eq_left (Or.inr (Nat.lt_succ_self K)), Finset.sum_congr rfl
        (fun j hj => ite_eq_right (by have := Finset.mem_range.1 hj; omega))]
    simp

/-- **The offline tour of the level uses cheap links only.** -/
theorem level_tour (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) :
    ∃ P, P.head? = some (Sum.inl false) ∧ P.getLast? = some (Sum.inl true) ∧
      P.IsChain (SAdj G.Adj G.port) ∧ (∀ v, v ∈ P) ∧
        stepSum (SW G Es.flatten) P ≤ K * p + (K + 1) * ω := by
  classical
  choose d hd1 hd2 using choose_ports G hV
  have hT : ∀ j, ∃ P : List G.V, j < K → P.head? = some (G.port (d j)) ∧
      P.getLast? = some (G.port (!d j)) ∧ P.IsChain G.Adj ∧ (∀ v, v ∈ P) ∧
        stepSum (G.W (Es.flatten.filterMap (comp j))) P ≤ p := by
    intro j
    by_cases hj : j < K
    · obtain ⟨P, hP⟩ := tour_dir G (subs_valid hV j) (subs_cover hC hj) (d j)
      rw [subs_flatten] at hP
      exact ⟨P, fun _ => hP⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose T hT using hT
  refine level_walk (SW G Es.flatten) p ω d T (fun j hj => ?_) (fun k hk => ?_)
  · obtain ⟨t1, t2, t3, t4, t5⟩ := hT j hj
    refine ⟨t1, t2, t3, t4, ?_⟩
    rw [stepSum_map]
    refine le_trans (le_of_eq (stepSum_congr _ (fun x y _ => ?_))) t5
    simp [SW, glue, pos]
  · obtain ⟨a1, a2⟩ := stand_pos (K := K) G.port (fun j => !d j) (show k ≤ K + 1 by omega)
    obtain ⟨b1, b2⟩ := stand_pos (K := K) G.port d (show k + 1 ≤ K + 1 by omega)
    rw [SW_of_ne G _ (by omega)]
    unfold linkW
    rw [ite_eq_left]
    rw [a1, b1, min_eq_left (Nat.le_succ k)]
    -- the owner of the cut
    obtain ⟨w, hw⟩ : ∃ w, owner G.port Es.flatten k = some w :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hC (stand K G.port d (k + 1)),
        decide_eq_true (⟨b2, Or.inr b1⟩ : atCut G.port k _)⟩)
    have hwc : atCut G.port k w := by simpa using List.find?_some hw
    rw [hw]
    rcases w with b | ⟨i, x⟩
    · cases b with
      | false =>
        have : k = 0 := by have := hwc.2; simp only [pos] at this; omega
        subst this; exact Or.inl rfl
      | true =>
        have : k = K := by have := hwc.2; simp only [pos] at this; omega
        subst this; right; simp [stand]
    · obtain ⟨⟨b, rfl⟩, h⟩ := hwc
      have hi := i.2
      rcases h with h | h
      · left
        simp only [pos] at h
        subst h
        have := hd2 i.val hi b hw
        simp [stand, hi, this]
      · right
        simp only [pos] at h
        obtain rfl : i.val = k := by omega
        have := hd1 i.val hi b hw
        simp [stand, hi, this]

end tour

/-- **One more level**: a chain of `K` components between two new ports, with links of weight
`ω` or `(1 + σ) ω`. -/
noncomputable def levelGadget {σ a p ω : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 2) (hω : 0 < ω)
    (G : Gadget σ a p ω) (K : ℕ) :
    Gadget σ (K * (a + (1 + σ) * ω)) (K * p + (K + 1) * ω) (K * ω) where
  V := Bool ⊕ (Fin K × G.V)
  fin := by have := G.fin; infer_instance
  Adj := SAdj G.Adj G.port
  adj_symm := by
    rintro u v (⟨i, x, y, rfl, rfl, h⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨i, y, x, rfl, rfl, G.adj_symm x y h⟩
    · exact Or.inr ⟨h2, h1, h3.symm⟩
  adj_irrefl := by
    rintro u (⟨i, x, y, rfl, h, h'⟩ | ⟨-, -, h⟩)
    · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h
      subst h; exact G.adj_irrefl _ h'
    · omega
  port := Sum.inl
  port_ne := by simp
  conn := by
    obtain ⟨P, h1, h2, h3, h4⟩ := G.conn
    obtain ⟨Q, q1, q2, q3, q4, -⟩ := level_walk (K := K) (Adj := G.Adj) (port := G.port)
      (fun _ _ => 0) 0 0 (fun _ => false) (fun _ => P)
      (fun j _ => ⟨h1, h2, h3, h4, (stepSum_zero _).le⟩) (fun _ _ => le_rfl)
    exact ⟨Q, q1, q2, q3, q4⟩
  lo := glue (fun _ => G.lo) (fun _ _ => ω) ω
  lo_symm := glue_symm (fun _ => G.lo_symm) (fun _ _ => rfl)
  lo_pos u v := by
    unfold glue
    split_ifs
    · rcases u with b | ⟨i, x⟩ <;> rcases v with b' | ⟨j, y⟩ <;>
        first | exact hω | exact G.lo_pos _ _
    · exact hω
  W := SW G
  W_symm h := glue_symm (fun _ => G.W_symm _) (linkW_symm σ ω G.port h)
  lo_le h := glue_le (fun _ => G.lo_le _) (linkW_ge G h0 hω h) le_rfl
  le_hi h u v := by
    rw [← glue_mul]
    refine glue_le (fun _ => G.le_hi _) (fun u v => ?_) (by nlinarith) u v
    unfold linkW
    split_ifs
    · nlinarith
    · exact le_rfl
  stable h v x y hxy hm := by
    classical
    rcases hxy with ⟨i, x, y, rfl, rfl, h'⟩ | ⟨p1, p2, p3⟩
    · have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), SW G h' (Sum.inr (i, x)) (Sum.inr (i, y)) =
          G.W (h'.filterMap (comp i.val)) x y := fun h' => ite_eq_left rfl
      rw [key, key, List.filterMap_append]
      have hm' : x ∈ h.filterMap (comp i.val) ∨ y ∈ h.filterMap (comp i.val) := by
        rcases hm with hm | hm
        · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
        · exact Or.inr (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
      cases hv : comp i.val v with
      | none => rw [List.filterMap_cons_none hv]; simp
      | some z =>
        rw [List.filterMap_cons_some hv]
        exact G.stable _ z x y h' hm'
    · have hne : pos x ≠ pos y := by omega
      rw [SW_of_ne G _ hne, SW_of_ne G _ hne]
      have : owner G.port (h ++ [v]) (min (pos x) (pos y)) =
          owner G.port h (min (pos x) (pos y)) := by
        unfold owner
        rw [List.find?_append]
        have : (h.find? (fun v => decide (atCut G.port (min (pos x) (pos y)) v))).isSome := by
          rw [List.find?_isSome]
          rcases hm with hm | hm
          · exact ⟨x, hm, decide_eq_true (⟨p1, by omega⟩ : atCut G.port _ x)⟩
          · exact ⟨y, hm, decide_eq_true (⟨p2, by omega⟩ : atCut G.port _ y)⟩
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 this
        rw [hz]; rfl
      unfold linkW
      rw [this]
  any _ hV hC := lower_any G h0 h1 hω hV hC
  closed _ hV hC hE := lower_closed G h0 h1 hω hV hC hE
  tour _ hV hC := level_tour G hV hC

/-- **The recursive instance** of depth `n` with chains of `K` components. -/
theorem exists_gadget {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 2) {K : ℕ} (hK : 0 < K) : ∀ n : ℕ,
    Nonempty (Gadget σ (n * (1 + σ) * K ^ n) (K ^ n * (1 + n * ((K + 1) / K))) (K ^ n))
  | 0 => ⟨by simpa using baseGadget σ h0 h1⟩
  | n + 1 => by
    obtain ⟨G⟩ := exists_gadget h0 h1 hK n
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have G' := levelGadget h0 h1 (by positivity) G K
    have e1 : (K : ℝ) * (n * (1 + σ) * K ^ n + (1 + σ) * K ^ n) =
        ((n + 1 : ℕ) : ℝ) * (1 + σ) * K ^ (n + 1) := by push_cast; ring
    have e2 : (K : ℝ) * (K ^ n * (1 + n * ((K + 1) / K))) + (K + 1) * K ^ n =
        K ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * ((K + 1) / K)) := by
      push_cast; field_simp; ring
    have e3 : (K : ℝ) * K ^ n = K ^ (n + 1) := by ring
    rw [e1, e2, e3] at G'
    exact ⟨G'⟩

/-! ## The adversary against an online algorithm -/

section adaptive

variable (A : Algorithm) (K : Known) (pol : List (Fin K.n) → Sym2 (Fin K.n) → ℝ)
  (hmem : ∀ h, ∀ e ∈ K.G.edgeSet, K.lo e ≤ pol h e ∧ pol h e ≤ K.hi e)

open Classical in
/-- The walk of the algorithm when the weights after the walk `h` are `pol h`. -/
noncomputable def hist : ℕ → List (Fin K.n)
  | 0 => [K.s]
  | k + 1 =>
    let h := hist k
    let v := A.next K (view ⟨K, pol h, hmem h⟩ h)
    if K.G.Adj (h.getLastD K.s) v then h ++ [v] else h

/-- One step of the walk: it stays or moves along an edge. -/
theorem hist_cases (k : ℕ) : hist A K pol hmem (k + 1) = hist A K pol hmem k ∨
    ∃ v, K.G.Adj ((hist A K pol hmem k).getLastD K.s) v ∧
      hist A K pol hmem (k + 1) = hist A K pol hmem k ++ [v] := by
  simp only [hist]
  split_ifs with h
  · exact Or.inr ⟨_, h, rfl⟩
  · exact Or.inl rfl

/-- The walk starts at `s` and goes along edges. -/
theorem hist_walk : ∀ k, (hist A K pol hmem k).head? = some K.s ∧
    (hist A K pol hmem k).IsChain K.G.Adj
  | 0 => ⟨rfl, by simp [hist]⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := hist_walk k
    rcases hist_cases A K pol hmem k with h | ⟨v, hv, h⟩
    · rw [h]; exact ⟨h1, h2⟩
    · rw [h]
      refine ⟨by rw [List.head?_append, h1]; rfl, ?_⟩
      rw [List.isChain_append]
      refine ⟨h2, by simp, fun x hx y hy => ?_⟩
      obtain rfl : v = y := by simpa using hy
      rw [List.getLastD_eq_getLast?, Option.mem_def.1 hx] at hv
      exact hv

variable (hst : ∀ h v e, (∃ x ∈ h, x ∈ e) → pol (h ++ [v]) e = pol h e)

include hst in
/-- Visited nodes stay visited and revealed weights stay as they are. -/
theorem hist_mono {j k : ℕ} (hjk : j ≤ k) : hist A K pol hmem j ⊆ hist A K pol hmem k ∧
    ∀ e, (∃ x ∈ hist A K pol hmem j, x ∈ e) →
      pol (hist A K pol hmem k) e = pol (hist A K pol hmem j) e := by
  induction hjk with
  | refl => exact ⟨List.Subset.refl _, fun _ _ => rfl⟩
  | @step k _ ih =>
    rcases hist_cases A K pol hmem k with h | ⟨v, -, h⟩
    · rw [h]; exact ih
    · rw [h]
      refine ⟨fun x hx => List.mem_append_left _ (ih.1 hx), fun e he => ?_⟩
      obtain ⟨x, hx, hxe⟩ := he
      rw [hst _ v e ⟨x, ih.1 hx, hxe⟩]
      exact ih.2 e ⟨x, hx, hxe⟩

/-- On a fixed instance whose weights agree with the revealed ones the algorithm walks the same. -/
theorem run_eq_hist (g : List (Fin K.n))
    (hg : ∀ k e, (∃ x ∈ hist A K pol hmem k, x ∈ e) → pol g e = pol (hist A K pol hmem k) e) :
    ∀ k, run A ⟨K, pol g, hmem g⟩ k = hist A K pol hmem k
  | 0 => rfl
  | k + 1 => by
    have ih := run_eq_hist g hg k
    have hview : view ⟨K, pol g, hmem g⟩ (hist A K pol hmem k) =
        view ⟨K, pol (hist A K pol hmem k), hmem _⟩ (hist A K pol hmem k) := by
      unfold view
      congr 1
      funext e
      unfold revealed
      by_cases he : ∃ x ∈ hist A K pol hmem k, x ∈ e
      · rw [ite_eq_left he, ite_eq_left he]
        exact congrArg some (hg k e he)
      · rw [ite_eq_right he, ite_eq_right he]
    simp only [run, hist]
    rw [ih, hview]

include hst in
/-- **An adaptive adversary is an instance**: if the weights of the edges at visited nodes never
change, there is one instance on which the algorithm meets the adversary's weights. -/
theorem adaptive_instance (hsol : ∀ I : Instance, Solves A I) :
    ∃ h, Done K h ∧ h.head? = some K.s ∧ h.IsChain K.G.Adj ∧
      travelled A ⟨K, pol h, hmem h⟩ = walkWeight (pol h) h := by
  classical
  obtain ⟨_, ⟨J, rfl⟩, hJ⟩ := Set.exists_max_image
    (Set.range (fun j => (hist A K pol hmem j).toFinset)) Finset.card (Set.toFinite _)
    ⟨_, 0, rfl⟩
  have hg : ∀ k e, (∃ x ∈ hist A K pol hmem k, x ∈ e) →
      pol (hist A K pol hmem J) e = pol (hist A K pol hmem k) e := by
    rintro k e ⟨x, hx, hxe⟩
    rcases le_total k J with hk | hk
    · exact (hist_mono A K pol hmem hst hk).2 e ⟨x, hx, hxe⟩
    · have hsub : (hist A K pol hmem J).toFinset ⊆ (hist A K pol hmem k).toFinset := by
        intro y hy
        exact List.mem_toFinset.2
          ((hist_mono A K pol hmem hst hk).1 (List.mem_toFinset.1 hy))
      have heq := Finset.eq_of_subset_of_card_le hsub (hJ _ ⟨k, rfl⟩)
      have hx' : x ∈ hist A K pol hmem J := by
        rw [← List.mem_toFinset, heq]; exact List.mem_toFinset.2 hx
      exact ((hist_mono A K pol hmem hst hk).2 e ⟨x, hx', hxe⟩).symm
  have hrun := run_eq_hist A K pol hmem _ hg
  have hs : ∃ k, Done K (run A ⟨K, pol (hist A K pol hmem J), hmem _⟩ k) :=
    hsol ⟨K, pol (hist A K pol hmem J), hmem _⟩
  have hd := Nat.find_spec hs
  have hpol : pol (hist A K pol hmem (Nat.find hs)) = pol (hist A K pol hmem J) := by
    funext e
    rw [hrun] at hd
    induction e with
    | h x y => exact (hg _ _ ⟨x, hd.2 x, by simp⟩).symm
  refine ⟨hist A K pol hmem (Nat.find hs), hrun _ ▸ hd, (hist_walk A K pol hmem _).1,
    (hist_walk A K pol hmem _).2, ?_⟩
  simp only [hpol]
  unfold travelled
  rw [dite_eq_left hs]
  show walkWeight (pol (hist A K pol hmem J)) _ = _
  rw [hrun]

end adaptive

/-- All nodes of a walk are reachable from its first node. -/
theorem reachable_of_chain {V : Type} {G : SimpleGraph V} : ∀ (l : List V) (a : V),
    (a :: l).IsChain G.Adj → ∀ x ∈ a :: l, G.Reachable a x
  | [], a, _, x, hx => by simp at hx; subst hx; exact SimpleGraph.Reachable.refl _
  | b :: l, a, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact SimpleGraph.Reachable.refl _
    · exact h.1.reachable.trans (reachable_of_chain l b h.2 x hx)

/-- **A gadget defeats every algorithm** on one instance: the algorithm pays at least `a`, the
offline optimum is at most `p`, and the announced ratio is any given `θ ≥ 1 + σ`. -/
theorem gadget_instance (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) {σ a p ω θ : ℝ}
    (h0 : 0 ≤ σ) (hθ : 1 + σ ≤ θ) (G : Gadget σ a p ω) :
    ∃ I : Instance, I.known.vartheta = θ ∧ a ≤ travelled A I ∧ 0 < opt I ∧ opt I ≤ p := by
  classical
  have := G.fin
  let e : G.V ≃ Fin (Fintype.card G.V) := Fintype.equivFin G.V
  let H : SimpleGraph (Fin (Fintype.card G.V)) :=
    { Adj := fun x y => G.Adj (e.symm x) (e.symm y)
      symm := ⟨fun x y h => G.adj_symm _ _ h⟩
      loopless := ⟨fun x h => G.adj_irrefl _ h⟩ }
  have hAdj : ∀ x y, H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := fun _ _ => Iff.rfl
  have hmapChain : ∀ P : List G.V, P.IsChain G.Adj → (P.map e).IsChain H.Adj := by
    intro P hP
    rw [List.isChain_map]
    exact hP.imp (fun x y h => by rw [hAdj]; simpa using h)
  obtain ⟨P0, c1, c2, c3, c4⟩ := G.conn
  obtain ⟨x0, y0, P1, rfl⟩ : ∃ x y l, P0 = x :: y :: l := by
    match P0, c1, c2 with
    | [], h, _ => simp at h
    | [x], h, h' =>
      simp at h h'
      exact absurd (h.symm.trans h') G.port_ne
    | x :: y :: l, _, _ => exact ⟨x, y, l, rfl⟩
  have hxy : G.Adj x0 y0 := (List.isChain_cons_cons.1 c3).1
  have hconn : H.Connected := by
    have hr : ∀ v, H.Reachable (e x0) v := fun v =>
      reachable_of_chain ((y0 :: P1).map e) (e x0) (hmapChain _ c3) v
        (List.mem_map.2 ⟨e.symm v, c4 _, by simp⟩)
    have : Nonempty (Fin (Fintype.card G.V)) := ⟨e x0⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  let lo : Sym2 (Fin (Fintype.card G.V)) → ℝ :=
    Sym2.lift ⟨fun x y => G.lo (e.symm x) (e.symm y), fun x y => G.lo_symm _ _⟩
  have hlo : ∀ x y, lo s(x, y) = G.lo (e.symm x) (e.symm y) := fun _ _ => rfl
  have hlopos : ∀ q, 0 < lo q := by
    intro q
    induction q with
    | h x y => rw [hlo]; exact G.lo_pos _ _
  let K : Known :=
    { n := Fintype.card G.V
      G := H
      connected := hconn
      lo := lo
      hi := fun q => θ * lo q
      lo_pos := fun q _ => hlopos q
      lo_le_hi := fun q _ => by nlinarith [hlopos q]
      s := e (G.port false)
      t := e (G.port true)
      s_ne_t := fun h => G.port_ne (e.injective h) }
  have hvar : K.vartheta = θ := by
    have : Nonempty K.G.edgeSet :=
      ⟨⟨s(e x0, e y0), by
        show H.Adj (e x0) (e y0)
        rw [hAdj]; simpa using hxy⟩⟩
    have hc : ∀ q : K.G.edgeSet, K.hi q / K.lo q = θ := fun q =>
      mul_div_cancel_right₀ θ (hlopos q).ne'
    simp only [Known.vartheta, hc, ciSup_const]
  let W : List (Fin K.n) → Sym2 (Fin K.n) → ℝ := fun h =>
    Sym2.lift ⟨fun x y => G.W (h.map e.symm) (e.symm x) (e.symm y), fun x y => G.W_symm _ _ _⟩
  have hW : ∀ h x y, W h s(x, y) = G.W (h.map e.symm) (e.symm x) (e.symm y) := fun _ _ _ => rfl
  let pol : List (Fin K.n) → Sym2 (Fin K.n) → ℝ := fun h q => if q ∈ K.G.edgeSet then W h q else 1
  have hpol : ∀ h x y, K.G.Adj x y →
      pol h s(x, y) = G.W (h.map e.symm) (e.symm x) (e.symm y) := fun h x y hxy => ite_eq_left hxy
  have hmem : ∀ h, ∀ q ∈ K.G.edgeSet, K.lo q ≤ pol h q ∧ pol h q ≤ K.hi q := by
    intro h q hq
    induction q with
    | h x y =>
      rw [hpol h x y hq]
      refine ⟨G.lo_le _ _ _, (G.le_hi _ _ _).trans ?_⟩
      exact mul_le_mul_of_nonneg_right hθ (G.lo_pos _ _).le
  have hst : ∀ h v q, (∃ x ∈ h, x ∈ q) → pol (h ++ [v]) q = pol h q := by
    intro h v q hq
    induction q with
    | h x y =>
      by_cases hadj : K.G.Adj x y
      · rw [hpol _ x y hadj, hpol _ x y hadj, List.map_append]
        refine G.stable _ _ _ _ hadj ?_
        obtain ⟨z, hz, hzq⟩ := hq
        rcases Sym2.mem_iff.1 hzq with rfl | rfl
        · exact Or.inl (List.mem_map_of_mem hz)
        · exact Or.inr (List.mem_map_of_mem hz)
      · have : ¬ s(x, y) ∈ K.G.edgeSet := hadj
        simp only [pol, this, ite_false]
  obtain ⟨h, ⟨d1, d2⟩, d3, d4, d5⟩ := adaptive_instance A K pol hmem hst hsol
  -- the walk as one excursion
  have hE1 : Valid G.Adj G.port [h.map e.symm] := by
    intro E hE
    obtain rfl := List.mem_singleton.1 hE
    refine ⟨?_, ?_, ⟨false, ?_⟩, true, ?_⟩
    · intro hn
      have : h = [] := by simpa using hn
      rw [this] at d3; simp at d3
    · rw [List.isChain_map]; exact d4
    · rw [List.head?_map, d3]; simp [K]
    · rw [List.getLast?_map]
      cases hl : h.getLast? with
      | none =>
        have : h = [] := by simpa using hl
        rw [this] at d3; simp at d3
      | some z =>
        rw [List.getLastD_eq_getLast?, hl] at d1
        have d1 : z = e (G.port true) := d1
        simp [d1]
  have hE2 : ∀ v, v ∈ [h.map e.symm].flatten := by
    intro v
    rw [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.mem_map.2 ⟨e v, d2 (e v), by simp⟩
  have hflat : [h.map e.symm].flatten = h.map e.symm := by simp
  have hcost : ∀ l : List (Fin K.n), l.IsChain K.G.Adj →
      walkWeight (pol h) l = stepSum (G.W (h.map e.symm)) (l.map e.symm) := by
    intro l hl
    rw [← stepSum_eq_walkWeight, stepSum_map]
    exact stepSum_congr l (fun x y hs => hpol h x y (hs.rel hl))
  refine ⟨⟨K, pol h, hmem h⟩, hvar, ?_, ?_, ?_⟩
  · have := G.any _ hE1 hE2
    rw [hflat, esum_cons, esum_nil, add_zero] at this
    rw [d5, hcost h d4]; exact this
  · -- the optimum is positive
    have : Nonempty (Fin K.n) := ⟨K.s⟩
    obtain ⟨⟨u, v⟩, hmin⟩ := Finite.exists_min
      (fun q : Fin K.n × Fin K.n => lo s(q.1, q.2))
    refine (hlopos s(u, v)).trans_le (le_csInf ⟨_, K.tour, K.tour_spec, rfl⟩ ?_)
    rintro _ ⟨Q, ⟨q1, q2, q3, -⟩, rfl⟩
    match Q, q1, q2, q3 with
    | [], q1, _, _ => simp at q1
    | [x], q1, q2, _ =>
      simp at q1 q2
      exact absurd (q1.symm.trans q2) K.s_ne_t
    | x :: y :: l, _, _, q3 =>
      have q4 := List.isChain_cons_cons.1 q3
      have r1 : lo s(x, y) ≤ pol h s(x, y) := (hmem h _ q4.1).1
      have r2 : 0 ≤ walkWeight (pol h) (y :: l) := by
        rw [hcost _ q4.2]
        exact stepSum_nonneg (fun x y => (G.lo_pos x y).le.trans (G.lo_le _ x y)) _
      have r3 := hmin (x, y)
      show lo s(u, v) ≤ pol h s(x, y) + walkWeight (pol h) (y :: l)
      simp only at r3
      linarith
  · obtain ⟨P, p1, p2, p3, p4, p5⟩ := G.tour _ hE1 hE2
    rw [hflat] at p5
    have hP := hmapChain P p3
    have htour : IsTour K (P.map e) := by
      refine ⟨?_, ?_, hP, ?_⟩
      · rw [List.head?_map, p1]; rfl
      · rw [List.getLast?_map, p2]; rfl
      · intro v
        have hv : e (e.symm v) = v := by simp
        exact hv ▸ List.mem_map_of_mem (f := e) (p4 (e.symm v))
    refine (csInf_le ⟨0, ?_⟩ ⟨P.map e, htour, rfl⟩ :
      opt ⟨K, pol h, hmem h⟩ ≤ walkWeight (pol h) (P.map e)).trans ?_
    · rintro _ ⟨Q, ⟨-, -, q3, -⟩, rfl⟩
      show 0 ≤ walkWeight (pol h) Q
      rw [hcost Q q3]
      exact stepSum_nonneg (fun x y => (G.lo_pos x y).le.trans (G.lo_le _ x y)) _
    · rw [hcost _ hP]
      simpa [Function.comp_def] using p5

/-- **The lower bound `min(θ, 3/2)`**: for every algorithm that explores all instances, every
`θ ≥ 1` and every `ε > 0`, some instance with `ϑ = θ` has ratio at least `min(θ, 3/2) - ε`. -/
theorem ratio_ge_min (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 1 ≤ θ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Instance, I.known.vartheta = θ ∧ min θ (3 / 2) - ε ≤ ratio A I := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 3 / ε).trans hN
  have hN0' : 0 < N := by exact_mod_cast hN0
  rw [div_lt_iff₀ hε] at hN
  have t1 : 1 ≤ min θ (3 / 2) := le_min hθ (by norm_num)
  have t2 : min θ (3 / 2) ≤ 3 / 2 := min_le_right _ _
  obtain ⟨G⟩ := exists_gadget (σ := min θ (3 / 2) - 1) (by linarith) (by linarith) hN0' N
  obtain ⟨I, h1, h2, h3, h4⟩ := gadget_instance A hsol (θ := θ) (by linarith)
    (by linarith [min_le_left θ (3 / 2)]) G
  refine ⟨I, h1, ?_⟩
  unfold ratio
  rw [le_div_iff₀ h3]
  have hpow : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have e1 : (N : ℝ) ^ N * (1 + N * ((N + 1) / N)) = (N : ℝ) ^ N * (N + 2) := by
    field_simp; ring
  rw [e1] at h4
  rcases le_total (min θ (3 / 2) - ε) 0 with hc | hc
  · refine (mul_nonpos_of_nonpos_of_nonneg hc h3.le).trans (le_trans ?_ h2)
    have : 0 ≤ 1 + (min θ (3 / 2) - 1) := by linarith
    positivity
  · refine (mul_le_mul_of_nonneg_left h4 hc).trans (le_trans ?_ h2)
    have key : (min θ (3 / 2) - ε) * (N + 2) ≤ N * (1 + (min θ (3 / 2) - 1)) := by nlinarith
    calc (min θ (3 / 2) - ε) * ((N : ℝ) ^ N * (N + 2))
        = (N : ℝ) ^ N * ((min θ (3 / 2) - ε) * (N + 2)) := by ring
      _ ≤ (N : ℝ) ^ N * (N * (1 + (min θ (3 / 2) - 1))) :=
          mul_le_mul_of_nonneg_left key hpow.le
      _ = _ := by ring

/-! ## Over the survey's model -/

/-- **Lower bound `min(ϑ, 3/2)` on `model_estimates`** (weaker than row E2 for `ϑ > 3/2`). -/
theorem needsAt_min_three_halves :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => min (model_estimates.q w) (3 / 2)) := by
  intro alg hsol w₀ _ hw ε hε
  obtain ⟨I, h1, h2⟩ := ratio_ge_min alg (fun I => hsol I trivial) (model_estimates.q w₀) hw ε hε
  exact ⟨I, trivial, h1, h2⟩

/-- **[Gehnen2025Graph] Theorem 3 for `ϑ ≤ 3/2`**: the bound `min(ϑ, 2) = ϑ` of row E2 holds at
every instance with `1 ≤ ϑ ≤ 3/2`. -/
theorem needsAt_of_le_three_halves :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w ∧ model_estimates.q w ≤ 3 / 2)
      (fun w => min (model_estimates.q w) 2) := by
  intro alg hsol w₀ hw₀ hw ε hε
  obtain ⟨w, h1, h2, h3⟩ := needsAt_min_three_halves alg hsol w₀ hw₀ hw.1 ε hε
  refine ⟨w, h1, h2, le_trans (le_of_eq ?_) h3⟩
  show min (model_estimates.q w₀) 2 - ε = min (model_estimates.q w₀) (3 / 2) - ε
  rw [min_eq_left hw.2, min_eq_left (hw.2.trans (by norm_num))]

end MobilityMatters.Survey.OnlineExploration.EstimatesLower
