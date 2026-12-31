module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-! Shared one-hop ring model and certificate-independent realization interface. -/

namespace MobilityMatters.Theorems.RingOblivious

/-- Count three robots satisfying a decidable predicate by their individual contributions. -/
lemma card_filter_three (p : Fin 3 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

/-- The seven views of a robot that sees three robots in all: (robots on my node,
robots on the emptier neighbour, robots on the fuller neighbour). -/
def viewOf : Fin 7 → ℕ × ℕ × ℕ
  | 0 => (1, 0, 0)
  | 1 => (1, 0, 1)
  | 2 => (1, 0, 2)
  | 3 => (1, 1, 1)
  | 4 => (2, 0, 0)
  | 5 => (2, 0, 1)
  | 6 => (3, 0, 0)

/-- A view is symmetric when both neighbours hold the same number of robots. -/
def isSym (v : Fin 7) : Bool := (viewOf v).2.1 == (viewOf v).2.2

/-- May a robot with decision `d`, `L` robots on its left and `R` on its right, move by `e`?
When `L = R` the robot cannot tell its sides apart, so the adversary picks. -/
def allowed (d L R : ℕ) (e : ℤ) : Bool :=
  match d with
  | 0 => e == 0
  | 1 => if L < R then e == -1 else if R < L then e == 1 else (e == 1 || e == -1)
  | _ => if L < R then e == 1 else if R < L then e == -1 else (e == 1 || e == -1)

/-! ## The model -/

/-- What a robot does after looking, in its own frame. -/
inductive Act
  | stay
  | fst
  | snd

/-- An algorithm for oblivious robots with visibility one: robots on my node, on my "first"
neighbour, on my "second" neighbour ↦ what to do. -/
abbrev Algo := ℕ → ℕ → ℕ → Act

/-- Where each of the three robots is. -/
abbrev Config (n : ℕ) := Fin 3 → ZMod n

variable {n : ℕ}

/-- The number of robots on node `x`. -/
def cnt (c : Config n) (x : ZMod n) : ℕ := (Finset.univ.filter fun i => c i = x).card

/-- Where robot `i` goes if it calls `c i + d` its first neighbour. -/
def target (A : Algo) (c : Config n) (i : Fin 3) (d : ZMod n) : ZMod n :=
  match A (cnt c (c i)) (cnt c (c i + d)) (cnt c (c i - d)) with
  | .stay => c i
  | .fst => c i + d
  | .snd => c i - d

/-- One SSYNC round activating the robots in `S`. Each active robot's orientation `d` is
chosen by the adversary; the others stay put. -/
def Step (A : Algo) (c : Config n) (S : Finset (Fin 3)) (c' : Config n) : Prop :=
  S.Nonempty ∧ ∀ i, (i ∈ S → ∃ d : ZMod n, (d = 1 ∨ d = -1) ∧ c' i = target A c i d) ∧
    (i ∉ S → c' i = c i)

/-- A fair SSYNC execution from `c₀`. -/
structure Execution (A : Algo) (c₀ : Config n) where
  conf : ℕ → Config n
  act : ℕ → Finset (Fin 3)
  start : conf 0 = c₀
  step : ∀ t, Step A (conf t) (act t) (conf (t + 1))
  fair : ∀ i t, ∃ t' ≥ t, i ∈ act t'

/-- Perpetual exploration: every node is visited infinitely often. -/
def ExploresPerpetually {A : Algo} {c₀ : Config n} (e : Execution A c₀) : Prop :=
  ∀ x : ZMod n, ∀ t, ∃ t' ≥ t, ∃ i, e.conf t' i = x

/-! ## From an algorithm to a table of seven decisions -/

/-- The decision on a view, as a number: `0` stay, `1` towards the neighbour with fewer
robots (or just "move" if both have as many), `2` towards the one with more. -/
def code (A : Algo) (o a b : ℕ) : ℕ :=
  match A o a b with
  | .stay => 0
  | .fst => 1
  | .snd => if a = b then 1 else 2

/-- The algorithm's table, read with the emptier neighbour first. -/
def canon (A : Algo) : Fin 7 → ℕ := fun v => code A (viewOf v).1 (viewOf v).2.1 (viewOf v).2.2

lemma canon_le (A : Algo) (v : Fin 7) : canon A v ≤ 2 := by
  unfold canon code; split <;> [simp; simp; split <;> simp]

lemma canon_sym (A : Algo) (v : Fin 7) (h : isSym v = true) : canon A v ≤ 1 := by
  unfold canon code
  have hab : (viewOf v).2.1 = (viewOf v).2.2 := by simpa [isSym] using h
  split <;> simp [hab]

/-- Whatever move the table allows, the adversary can obtain by choosing the robot's
orientation. -/
lemma realize (A : Algo) (f : ZMod n → ℕ) (x : ZMod n) (e : ℤ)
    (h : allowed (code A (f x) (min (f (x - 1)) (f (x + 1))) (max (f (x - 1)) (f (x + 1))))
      (f (x - 1)) (f (x + 1)) e = true) :
    ∃ d : ZMod n, (d = 1 ∨ d = -1) ∧ x + (e : ZMod n) =
      match A (f x) (f (x + d)) (f (x - d)) with
      | .stay => x
      | .fst => x + d
      | .snd => x - d := by
  have e1 : x + -1 = x - 1 := by ring
  have e2 : x - -1 = x + 1 := by ring
  rcases lt_trichotomy (f (x - 1)) (f (x + 1)) with hlt | heq | hgt
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [e1, e2]
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at h
    unfold code at h
    cases hA : A (f x) (f (x - 1)) (f (x + 1)) <;>
      simp [hA, allowed, hlt, hlt.ne] at h ⊢ <;> subst h <;> push_cast <;> ring
  · have hR : f (x + 1) = f (x - 1) := heq.symm
    rw [hR, min_self, max_self] at h
    unfold code at h
    cases hA : A (f x) (f (x - 1)) (f (x - 1)) <;> simp [hA, allowed] at h
    · subst h
      exact ⟨1, Or.inl rfl, by rw [hR, hA]; simp⟩
    · rcases h with rfl | rfl
      · exact ⟨1, Or.inl rfl, by rw [hR, hA]; dsimp only; push_cast; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [e1, e2, hR, hA]; dsimp only; push_cast; ring⟩
    · rcases h with rfl | rfl
      · exact ⟨-1, Or.inr rfl, by rw [e1, e2, hR, hA]; dsimp only; push_cast; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [hR, hA]; dsimp only; push_cast; ring⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [min_eq_right hgt.le, max_eq_left hgt.le] at h
    unfold code at h
    cases hA : A (f x) (f (x + 1)) (f (x - 1)) <;>
      simp [hA, allowed, hgt, hgt.ne, not_lt.mpr hgt.le] at h ⊢ <;> subst h <;> push_cast <;> ring

lemma cnt_eq (c : Config n) (x : ZMod n) :
    cnt c x = (if c 0 = x then 1 else 0) + (if c 1 = x then 1 else 0) +
      (if c 2 = x then 1 else 0) := by
  exact card_filter_three (fun i => c i = x)

end MobilityMatters.Theorems.RingOblivious
