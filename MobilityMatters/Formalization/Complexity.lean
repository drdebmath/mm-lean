module

public import Mathlib.Computability.TuringMachine.Config
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complexity framework: decision problems, polynomial time, NP and Karp reductions

Hub task #1178 (prerequisite of #50). A minimal, self-contained complexity framework for the
planner rows of the survey (decision and optimisation problems that are polynomial-time solvable
or NP-hard). No survey row is stated here; #50 restates the energy-delivery entries on top of it.

## Cost model (why not TM2)

Mathlib provides `Turing.TM2ComputableInPolyTime`, but nothing that composes two polynomial-time
TM2 computations, so not even transitivity of reductions could be checked on it. As the brief
allows, polynomial time is defined through a step-counted cost model on a Mathlib machine model:

* programs are Mathlib's `Turing.ToPartrec.Code` (the basis `zero'`, `succ`, `tail`, `cons`,
  `comp`, `case`, `fix` on values `List ℕ`, which Mathlib compiles to TM2 in
  `Mathlib.Computability.TuringMachine.ToPartrec`);
* `Costs c v w t` is a big-step cost semantics: program `c` on input `v` returns `w` after `t`
  steps, one unit per constructor visited and per `fix` iteration;
* `Costs.sound` proves that the semantics agrees with Mathlib's `Code.eval`, so a cost derivation
  is never a claim about a function Mathlib's semantics does not compute;
* `Costs.bnd` proves that one step grows the length of the value, and each of its entries, by at
  most one; hence outputs are polynomially bounded and polynomial-time functions compose
  (`PolyTimeFun.comp`).

Sizes: `sz v = v.length + v.sum`, so a number stored as a list entry is charged in unary. To
measure a number in binary, encode it as a list of bits (`bitsEnc`). Strong versus weak hardness
is therefore a choice of the instance encoding. The polynomial-time equivalence of this cost model
with Turing-machine time is standard but NOT FORMALISED here.

## Table: source → Lean name → status

| item of the brief | Lean name | status |
|---|---|---|
| cost model checked against Mathlib's semantics | `Costs`, `Costs.sound`, `Costs.bnd` | DEFINED / PROVED |
| polynomial-time computable function | `PolyTimeFun` | DEFINED |
| identity and composition of polynomial-time functions | `PolyTimeFun.id`, `PolyTimeFun.comp` | PROVED |
| decision problem over an encoded instance type | `DecisionProblem` | DEFINED |
| polynomial-time decidability (class P) | `InP` | DEFINED |
| NP (polynomial verifier, polynomially bounded certificates) | `InNP`, `pairEnc` | DEFINED |
| Karp (polynomial-time many-one) reduction | `KarpReduces` | DEFINED |
| reductions are reflexive and transitive | `KarpReduces.refl`, `KarpReduces.trans` | PROVED |
| P is closed under reductions | `InP.of_karpReduces` | PROVED |
| P ⊆ NP | `inNP_of_inP` | PROVED |
| NP-hardness, NP-completeness, promise NP-hardness | `NPHard`, `NPComplete`, `NPHardOn` | DEFINED |
| hardness transfers along a reduction | `NPHard.of_karpReduces`, `NPHardOn.of_reduction`, `NPHardOn.of_npHard` | PROVED |
| an NP-hard problem in P gives P = NP | `PEqNP`, `pEqNP_of_npHard_inP`, `pEqNP_of_npHardOn_decidable` | DEFINED / PROVED |
| worked example: a trivial problem in P (and in NP) | `firstBit`, `firstBit_inP`, `firstBit_inNP` | PROVED |
| a concrete NP-hard problem | none | NOT STATED: Mathlib has no NP-hard problem (no Cook–Levin); hardness of a row is stated as `KarpReduces` from a named problem, or as `NPHardOn` |

The promise form `NPHardOn` (the reduction lands in a class `C` of instances) follows the
coordinator's ruling on #50 (15 Nov 2026, decision (b)).
-/

namespace MobilityMatters.Formalization.Complexity

open Turing.ToPartrec

/-! ### The cost model -/

/-- Size of a value: its length plus the sum of its entries (entries are charged in unary). -/
def sz (v : List ℕ) : ℕ := v.length + v.sum

/-- Big-step cost semantics for Mathlib's `Turing.ToPartrec.Code`: `Costs c v w t` says that
program `c` on input `v` returns `w` in `t` steps. It mirrors `Code.eval` clause by clause
(`Costs.sound`); each constructor visited and each iteration of `fix` costs one step. -/
inductive Costs : Code → List ℕ → List ℕ → ℕ → Prop
  | zero' (v : List ℕ) : Costs Code.zero' v (0 :: v) 1
  | succ (v : List ℕ) : Costs Code.succ v [v.headI.succ] 1
  | tail (v : List ℕ) : Costs Code.tail v v.tail 1
  | cons {f fs : Code} {v n ns : List ℕ} {t₁ t₂ : ℕ} :
      Costs f v n t₁ → Costs fs v ns t₂ → Costs (Code.cons f fs) v (n.headI :: ns) (t₁ + t₂ + 1)
  | comp {f g : Code} {v w u : List ℕ} {t₁ t₂ : ℕ} :
      Costs g v w t₁ → Costs f w u t₂ → Costs (Code.comp f g) v u (t₁ + t₂ + 1)
  | case_zero {f g : Code} {v w : List ℕ} {t : ℕ} :
      v.headI = 0 → Costs f v.tail w t → Costs (Code.case f g) v w (t + 1)
  | case_succ {f g : Code} {v w : List ℕ} {y t : ℕ} :
      v.headI = y + 1 → Costs g (y :: v.tail) w t → Costs (Code.case f g) v w (t + 1)
  | fix_done {f : Code} {v w : List ℕ} {t : ℕ} :
      Costs f v w t → w.headI = 0 → Costs (Code.fix f) v w.tail (t + 1)
  | fix_loop {f : Code} {v w u : List ℕ} {t₁ t₂ : ℕ} :
      Costs f v w t₁ → w.headI ≠ 0 → Costs (Code.fix f) w.tail u t₂ →
        Costs (Code.fix f) v u (t₁ + t₂ + 1)

/-- Rewrite the step count of a cost derivation. -/
theorem Costs.cast {c : Code} {v w : List ℕ} {t t' : ℕ} (h : Costs c v w t) (ht : t = t') :
    Costs c v w t' := ht ▸ h

/-- Soundness: the cost semantics computes what Mathlib's `Code.eval` computes. -/
theorem Costs.sound {c : Code} {v w : List ℕ} {t : ℕ} (h : Costs c v w t) : w ∈ c.eval v := by
  induction h with
  | zero' v => simp [Code.eval]
  | succ v => simp [Code.eval]
  | tail v => simp [Code.eval]
  | cons _ _ ih₁ ih₂ =>
      simp only [Code.eval]
      exact Part.mem_bind_iff.2 ⟨_, ih₁, Part.mem_bind_iff.2 ⟨_, ih₂, Part.mem_some _⟩⟩
  | comp _ _ ih₁ ih₂ =>
      simp only [Code.eval]
      exact Part.mem_bind_iff.2 ⟨_, ih₁, ih₂⟩
  | case_zero hv _ ih =>
      simp only [Code.eval, hv]
      exact ih
  | case_succ hv _ ih =>
      simp only [Code.eval, hv]
      exact ih
  | fix_done _ h0 ih =>
      exact PFun.mem_fix_iff.2 (Or.inl ((Part.mem_map_iff _).2 ⟨_, ih, by simp [h0]⟩))
  | fix_loop _ h0 _ ih₁ ih₂ =>
      exact PFun.mem_fix_iff.2 (Or.inr ⟨_, (Part.mem_map_iff _).2 ⟨_, ih₁, by simp [h0]⟩, ih₂⟩)

/-- `Bnd B v`: the value `v` has length at most `B` and every entry at most `B`. -/
def Bnd (B : ℕ) (v : List ℕ) : Prop := v.length ≤ B ∧ ∀ x ∈ v, x ≤ B

theorem Bnd.mono {B B' : ℕ} {v : List ℕ} (h : Bnd B v) (hB : B ≤ B') : Bnd B' v :=
  ⟨h.1.trans hB, fun x hx => (h.2 x hx).trans hB⟩

theorem Bnd.headI_le {B : ℕ} {v : List ℕ} (h : Bnd B v) : v.headI ≤ B := by
  cases v with
  | nil => simp
  | cons a l => exact h.2 a (by simp)

theorem Bnd.tail {B : ℕ} {v : List ℕ} (h : Bnd B v) : Bnd B v.tail :=
  ⟨by rw [List.length_tail]; have := h.1; omega, fun x hx => h.2 x (List.mem_of_mem_tail hx)⟩

/-- One step grows the length and the entries of the value by at most one. -/
theorem Costs.bnd {c : Code} {v w : List ℕ} {t : ℕ} (h : Costs c v w t) :
    ∀ {B : ℕ}, Bnd B v → Bnd (B + t) w := by
  induction h with
  | zero' v =>
      intro B hB
      obtain ⟨h1, h2⟩ := hB
      refine ⟨by simp; omega, fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := h2 x hx; omega
  | succ v =>
      intro B hB
      have hh := hB.headI_le
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx; simp; omega
  | tail v => intro B hB; exact hB.tail.mono (by omega)
  | cons _ _ ih₁ ih₂ =>
      intro B hB
      have h1 := ih₁ hB
      have h2 := ih₂ hB
      have hh := h1.headI_le
      obtain ⟨h21, h22⟩ := h2
      refine ⟨by simp; omega, fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := h22 x hx; omega
  | comp _ _ ih₁ ih₂ => intro B hB; exact (ih₂ (ih₁ hB)).mono (by omega)
  | case_zero _ _ ih => intro B hB; exact (ih hB.tail).mono (by omega)
  | @case_succ f g v w y t hv _ ih =>
      intro B hB
      have hy := hB.headI_le
      rw [hv] at hy
      have hlen : (y :: v.tail).length ≤ B := by
        cases v with
        | nil => simp at hv
        | cons a l => simpa using hB.1
      refine (ih ⟨hlen, fun x hx => ?_⟩).mono (by omega)
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hB.2 x (List.mem_of_mem_tail hx)
  | fix_done _ _ ih => intro B hB; exact (ih hB).tail.mono (by omega)
  | fix_loop _ _ _ ih₁ ih₂ => intro B hB; exact (ih₂ (ih₁ hB).tail).mono (by omega)

theorem bnd_sz (v : List ℕ) : Bnd (sz v) v :=
  ⟨by unfold sz; omega, fun x hx => by unfold sz; have := List.le_sum_of_mem hx; omega⟩

theorem sz_le_of_bnd {B : ℕ} {v : List ℕ} (h : Bnd B v) : sz v + 1 ≤ (B + 1) ^ 2 := by
  have hs : v.sum ≤ v.length * B := by simpa using List.sum_le_length_nsmul v B h.2
  have h1 := h.1
  have : v.length * B ≤ B * B := Nat.mul_le_mul_right B h1
  unfold sz; nlinarith

/-- The output of a computation of `t` steps has size polynomial in the input size and `t`. -/
theorem Costs.sz_out {c : Code} {v w : List ℕ} {t : ℕ} (h : Costs c v w t) :
    sz w + 1 ≤ (sz v + 1 + t) ^ 2 := by
  have := sz_le_of_bnd (h.bnd (bnd_sz v))
  calc sz w + 1 ≤ (sz v + t + 1) ^ 2 := this
    _ = (sz v + 1 + t) ^ 2 := by ring

/-! ### Basic programs -/

theorem costs_id (v : List ℕ) : Costs Code.id v v 3 := by
  show Costs (Code.tail.comp Code.zero') v v 3
  exact Costs.comp (Costs.zero' v) (Costs.tail _)

theorem costs_nil (v : List ℕ) : Costs Code.nil v [] 3 := by
  show Costs (Code.tail.comp Code.succ) v [] 3
  exact Costs.comp (Costs.succ v) (Costs.tail _)

theorem costs_head (v : List ℕ) : Costs Code.head v [v.headI] 7 := by
  show Costs (Code.cons Code.id Code.nil) v [v.headI] 7
  exact Costs.cons (costs_id v) (costs_nil v)

/-! ### Polynomial-time functions -/

/-- `f : α → β` is computable in polynomial time for the encodings `ea`, `eb`: one program
computes `eb (f x)` from `ea x` within `a * (sz (ea x) + 1) ^ k` steps, for all `x`. -/
def PolyTimeFun {α β : Type*} (ea : α → List ℕ) (eb : β → List ℕ) (f : α → β) : Prop :=
  ∃ (c : Code) (a k : ℕ), ∀ x, ∃ t, Costs c (ea x) (eb (f x)) t ∧ t ≤ a * (sz (ea x) + 1) ^ k

/-- A polynomial-time function is computed, in Mathlib's semantics, by a `Code`. -/
theorem PolyTimeFun.eval {α β : Type*} {ea : α → List ℕ} {eb : β → List ℕ} {f : α → β}
    (h : PolyTimeFun ea eb f) : ∃ c : Code, ∀ x, eb (f x) ∈ c.eval (ea x) := by
  obtain ⟨c, _, _, hc⟩ := h
  exact ⟨c, fun x => (hc x).elim fun _ h => h.1.sound⟩

theorem PolyTimeFun.id {α : Type*} (ea : α → List ℕ) : PolyTimeFun ea ea (fun x => x) :=
  ⟨Code.id, 3, 0, fun x => ⟨3, costs_id _, by simp⟩⟩

/-- Arithmetic of composing two polynomial bounds. -/
theorem poly_comp_arith (N m t₁ t₂ a₁ k₁ a₂ k₂ : ℕ) (hN : 1 ≤ N) (h₁ : t₁ ≤ a₁ * N ^ k₁)
    (hm : m ≤ (N + t₁) ^ 2) (h₂ : t₂ ≤ a₂ * m ^ k₂) :
    t₁ + t₂ + 1 ≤ (a₁ + a₂ * (a₁ + 1) ^ (2 * k₂) + 1) * N ^ (k₁ + 2 * (k₁ + 1) * k₂) := by
  have hpow : ∀ {i j : ℕ}, i ≤ j → N ^ i ≤ N ^ j := fun h => Nat.pow_le_pow_right hN h
  have e1 : N ≤ N ^ (k₁ + 1) := by simpa using hpow (by omega : 1 ≤ k₁ + 1)
  have e2 : a₁ * N ^ k₁ ≤ a₁ * N ^ (k₁ + 1) := Nat.mul_le_mul_left _ (hpow (Nat.le_succ k₁))
  have hNt : N + t₁ ≤ (a₁ + 1) * N ^ (k₁ + 1) := by
    have : (a₁ + 1) * N ^ (k₁ + 1) = a₁ * N ^ (k₁ + 1) + N ^ (k₁ + 1) := by ring
    linarith
  have hm' : m ≤ (a₁ + 1) ^ 2 * N ^ (2 * (k₁ + 1)) :=
    calc m ≤ (N + t₁) ^ 2 := hm
      _ ≤ ((a₁ + 1) * N ^ (k₁ + 1)) ^ 2 := Nat.pow_le_pow_left hNt 2
      _ = (a₁ + 1) ^ 2 * N ^ (2 * (k₁ + 1)) := by rw [mul_pow, ← pow_mul, mul_comm (k₁ + 1) 2]
  have hmk : m ^ k₂ ≤ (a₁ + 1) ^ (2 * k₂) * N ^ (2 * (k₁ + 1) * k₂) :=
    calc m ^ k₂ ≤ ((a₁ + 1) ^ 2 * N ^ (2 * (k₁ + 1))) ^ k₂ := Nat.pow_le_pow_left hm' k₂
      _ = (a₁ + 1) ^ (2 * k₂) * N ^ (2 * (k₁ + 1) * k₂) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have f1 : N ^ k₁ ≤ N ^ (k₁ + 2 * (k₁ + 1) * k₂) := hpow (by omega)
  have f2 : N ^ (2 * (k₁ + 1) * k₂) ≤ N ^ (k₁ + 2 * (k₁ + 1) * k₂) := hpow (by omega)
  have f3 : 1 ≤ N ^ (k₁ + 2 * (k₁ + 1) * k₂) := Nat.one_le_pow _ _ hN
  have g1 := Nat.mul_le_mul_left a₁ f1
  have g2 : t₂ ≤ a₂ * ((a₁ + 1) ^ (2 * k₂) * N ^ (k₁ + 2 * (k₁ + 1) * k₂)) :=
    h₂.trans (Nat.mul_le_mul_left _ (hmk.trans (Nat.mul_le_mul_left _ f2)))
  have : (a₁ + a₂ * (a₁ + 1) ^ (2 * k₂) + 1) * N ^ (k₁ + 2 * (k₁ + 1) * k₂) =
      a₁ * N ^ (k₁ + 2 * (k₁ + 1) * k₂)
        + a₂ * ((a₁ + 1) ^ (2 * k₂) * N ^ (k₁ + 2 * (k₁ + 1) * k₂))
        + N ^ (k₁ + 2 * (k₁ + 1) * k₂) := by ring
  linarith

/-- Polynomial-time functions compose. -/
theorem PolyTimeFun.comp {α β γ : Type*} {ea : α → List ℕ} {eb : β → List ℕ} {ec : γ → List ℕ}
    {f : α → β} {g : β → γ} (hg : PolyTimeFun eb ec g) (hf : PolyTimeFun ea eb f) :
    PolyTimeFun ea ec (fun x => g (f x)) := by
  obtain ⟨c₁, a₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, a₂, k₂, h₂⟩ := hg
  refine ⟨Code.comp c₂ c₁, a₁ + a₂ * (a₁ + 1) ^ (2 * k₂) + 1, k₁ + 2 * (k₁ + 1) * k₂,
    fun x => ?_⟩
  obtain ⟨t₁, hc₁, ht₁⟩ := h₁ x
  obtain ⟨t₂, hc₂, ht₂⟩ := h₂ (f x)
  exact ⟨t₁ + t₂ + 1, Costs.comp hc₁ hc₂,
    poly_comp_arith _ _ _ _ _ _ _ _ (by omega) ht₁ hc₁.sz_out ht₂⟩

/-! ### Decision problems, P and NP -/

/-- A decision problem: a type of instances, an encoding of instances as values of the machine
model, and the predicate of yes-instances. -/
structure DecisionProblem where
  /-- The instances. -/
  Inst : Type
  /-- The encoding of an instance as the machine's input. -/
  enc : Inst → List ℕ
  /-- The yes-instances. -/
  Yes : Inst → Prop

/-- Encoding of a Boolean answer: `[1]` for yes, `[0]` for no. -/
def boolEnc (b : Bool) : List ℕ := [b.toNat]

/-- Encoding of a bit string, one entry `0` or `1` per bit (its size is at most twice its
length, so bit strings are measured by their length). -/
def bitsEnc (x : List Bool) : List ℕ := x.map Bool.toNat

/-- Encoding of a certificate: each bit `b` as the nonzero entry `b.toNat + 1`. -/
def certEnc (y : List Bool) : List ℕ := y.map (fun b => b.toNat + 1)

/-- Encoding of an instance with a certificate: the certificate, the separator `0`, then the
instance. -/
def pairEnc {α : Type*} (e : α → List ℕ) (p : α × List Bool) : List ℕ :=
  certEnc p.2 ++ 0 :: e p.1

/-- The class P: a polynomial-time decider. -/
def InP (P : DecisionProblem) : Prop :=
  ∃ d : P.Inst → Bool, PolyTimeFun P.enc boolEnc d ∧ ∀ x, d x = true ↔ P.Yes x

/-- The class NP: a polynomial-time verifier on (instance, certificate) and a polynomial bound
`a * (sz (enc x) + 1) ^ k` on the length of the certificates. -/
def InNP (P : DecisionProblem) : Prop :=
  ∃ (V : P.Inst × List Bool → Bool) (a k : ℕ), PolyTimeFun (pairEnc P.enc) boolEnc V ∧
    ∀ x, P.Yes x ↔ ∃ y : List Bool, y.length ≤ a * (sz (P.enc x) + 1) ^ k ∧ V (x, y) = true

/-- Polynomial-time many-one (Karp) reduction from `P` to `Q`. -/
def KarpReduces (P Q : DecisionProblem) : Prop :=
  ∃ f : P.Inst → Q.Inst, PolyTimeFun P.enc Q.enc f ∧ ∀ x, P.Yes x ↔ Q.Yes (f x)

/-- NP-hardness: every problem of NP Karp-reduces to `Q`. -/
def NPHard (Q : DecisionProblem) : Prop :=
  ∀ P : DecisionProblem, InNP P → KarpReduces P Q

/-- NP-completeness. -/
def NPComplete (Q : DecisionProblem) : Prop := InNP Q ∧ NPHard Q

/-- Promise NP-hardness: every problem of NP reduces to `Q` by a polynomial-time reduction whose
images lie in the class `C` of instances (the form the papers' reductions give). -/
def NPHardOn (Q : DecisionProblem) (C : Q.Inst → Prop) : Prop :=
  ∀ P : DecisionProblem, InNP P →
    ∃ f : P.Inst → Q.Inst, PolyTimeFun P.enc Q.enc f ∧ ∀ x, C (f x) ∧ (P.Yes x ↔ Q.Yes (f x))

/-- The statement P = NP (every problem of NP is in P). -/
def PEqNP : Prop := ∀ P : DecisionProblem, InNP P → InP P

/-! ### Sanity theorems -/

theorem KarpReduces.refl (P : DecisionProblem) : KarpReduces P P :=
  ⟨fun x => x, PolyTimeFun.id _, fun _ => Iff.rfl⟩

/-- Karp reductions compose. -/
theorem KarpReduces.trans {P Q R : DecisionProblem} (h₁ : KarpReduces P Q)
    (h₂ : KarpReduces Q R) : KarpReduces P R := by
  obtain ⟨f, hf, hfy⟩ := h₁
  obtain ⟨g, hg, hgy⟩ := h₂
  exact ⟨fun x => g (f x), hg.comp hf, fun x => (hfy x).trans (hgy (f x))⟩

/-- P is closed under Karp reductions. -/
theorem InP.of_karpReduces {P Q : DecisionProblem} (hQ : InP Q) (h : KarpReduces P Q) :
    InP P := by
  obtain ⟨d, hd, hdy⟩ := hQ
  obtain ⟨f, hf, hfy⟩ := h
  exact ⟨fun x => d (f x), hd.comp hf, fun x => (hdy (f x)).trans (hfy x).symm⟩

/-- The program that drops a certificate and its separator: `fix id`. -/
abbrev strip : Code := Code.fix Code.id

theorem costs_strip (w : List ℕ) :
    ∀ y : List Bool, Costs strip (certEnc y ++ 0 :: w) w (4 * (y.length + 1))
  | [] => by
      show Costs (Code.fix Code.id) (0 :: w) w 4
      exact Costs.fix_done (costs_id (0 :: w)) rfl
  | b :: y => by
      show Costs (Code.fix Code.id) ((b.toNat + 1) :: (certEnc y ++ 0 :: w)) w
        (4 * (y.length + 1 + 1))
      exact (Costs.fix_loop (costs_id ((b.toNat + 1) :: (certEnc y ++ 0 :: w))) (by simp)
        (costs_strip w y)).cast (by ring)

theorem sz_pairEnc {α : Type*} (e : α → List ℕ) (x : α) (y : List Bool) :
    y.length + sz (e x) + 1 ≤ sz (pairEnc e (x, y)) := by
  simp only [pairEnc, sz, certEnc, List.length_append, List.length_cons, List.sum_append,
    List.sum_cons, List.length_map]
  omega

theorem pnp_arith (L S M t a k : ℕ) (hM : L + S + 2 ≤ M) (ht : t ≤ a * (S + 1) ^ k) :
    4 * (L + 1) + t + 1 ≤ (a + 5) * M ^ (k + 1) := by
  have hM1 : 1 ≤ M := by omega
  have e1 : (S + 1) ^ k ≤ M ^ (k + 1) :=
    (Nat.pow_le_pow_left (by omega : S + 1 ≤ M) k).trans (Nat.pow_le_pow_right hM1 (Nat.le_succ k))
  have e2 : M ≤ M ^ (k + 1) := by simpa using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ k + 1)
  have e3 : a * (S + 1) ^ k ≤ a * M ^ (k + 1) := Nat.mul_le_mul_left a e1
  have : (a + 5) * M ^ (k + 1) = a * M ^ (k + 1) + 5 * M ^ (k + 1) := by ring
  linarith

/-- P ⊆ NP: a decider is a verifier that ignores its certificate. -/
theorem inNP_of_inP {P : DecisionProblem} (h : InP P) : InNP P := by
  obtain ⟨d, ⟨c, a, k, hc⟩, hd⟩ := h
  refine ⟨fun p => d p.1, 0, 0, ⟨Code.comp c strip, a + 5, k + 1, ?_⟩, fun x => ?_⟩
  · rintro ⟨x, y⟩
    obtain ⟨t, hct, ht⟩ := hc x
    exact ⟨4 * (y.length + 1) + t + 1, Costs.comp (costs_strip _ y) hct,
      pnp_arith _ _ _ _ _ _ (by have := sz_pairEnc P.enc x y; omega) ht⟩
  · constructor
    · intro hx
      exact ⟨[], by simp, (hd x).2 hx⟩
    · rintro ⟨y, _, hy⟩
      exact (hd x).1 hy

/-- NP-hardness transfers along a Karp reduction. -/
theorem NPHard.of_karpReduces {P Q : DecisionProblem} (hP : NPHard P) (h : KarpReduces P Q) :
    NPHard Q := fun R hR => (hP R hR).trans h

/-- NP-hardness is promise NP-hardness for the trivial promise. -/
theorem NPHardOn.of_npHard {Q : DecisionProblem} (hQ : NPHard Q) :
    NPHardOn Q (fun _ => True) := by
  intro P hP
  obtain ⟨f, hf, hfy⟩ := hQ P hP
  exact ⟨f, hf, fun x => ⟨trivial, hfy x⟩⟩

/-- Promise NP-hardness transfers along a polynomial-time reduction that maps the promise `C`
into the promise `D` and is correct on `C`. -/
theorem NPHardOn.of_reduction {Q R : DecisionProblem} {C : Q.Inst → Prop} {D : R.Inst → Prop}
    (hQ : NPHardOn Q C) (g : Q.Inst → R.Inst) (hg : PolyTimeFun Q.enc R.enc g)
    (hgC : ∀ y, C y → D (g y) ∧ (Q.Yes y ↔ R.Yes (g y))) : NPHardOn R D := by
  intro P hP
  obtain ⟨f, hf, hfy⟩ := hQ P hP
  refine ⟨fun x => g (f x), hg.comp hf, fun x => ?_⟩
  obtain ⟨hC, hiff⟩ := hfy x
  obtain ⟨hD, hiff'⟩ := hgC (f x) hC
  exact ⟨hD, hiff.trans hiff'⟩

/-- An NP-hard problem in P gives P = NP. -/
theorem pEqNP_of_npHard_inP {Q : DecisionProblem} (hQ : NPHard Q) (hP : InP Q) : PEqNP :=
  fun P hNP => hP.of_karpReduces (hQ P hNP)

/-- A promise NP-hard problem decidable in polynomial time on its promise gives P = NP. -/
theorem pEqNP_of_npHardOn_decidable {Q : DecisionProblem} {C : Q.Inst → Prop}
    (hQ : NPHardOn Q C) (d : Q.Inst → Bool) (hd : PolyTimeFun Q.enc boolEnc d)
    (hdy : ∀ y, C y → (d y = true ↔ Q.Yes y)) : PEqNP := by
  intro P hP
  obtain ⟨f, hf, hfy⟩ := hQ P hP
  exact ⟨fun x => d (f x), hd.comp hf, fun x => (hdy (f x) (hfy x).1).trans (hfy x).2.symm⟩

/-! ### Worked example: a trivial problem in P -/

/-- Bit strings whose first bit is `1`. -/
def firstBit : DecisionProblem where
  Inst := List Bool
  enc := bitsEnc
  Yes := fun x => x.headI = true

/-- `firstBit` is in P: the program `Code.head` decides it in 7 steps. -/
theorem firstBit_inP : InP firstBit := by
  refine ⟨fun x => x.headI, ⟨Code.head, 7, 0, fun x => ⟨7, ?_, by simp⟩⟩, fun x => Iff.rfl⟩
  have h : (bitsEnc x).headI = x.headI.toNat := by cases x <;> rfl
  have hc := costs_head (bitsEnc x)
  rw [h] at hc
  exact hc

theorem firstBit_inNP : InNP firstBit := inNP_of_inP firstBit_inP

end MobilityMatters.Formalization.Complexity
