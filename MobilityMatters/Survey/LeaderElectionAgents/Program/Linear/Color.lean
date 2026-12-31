module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Init
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# Colours on a map without fixed points: at most 8 colours, different at `x` and `h x` (hub task 445)

Pure part of the election program of hub task 445 for the rows of [Chand2026MDS] and
[Kshemkalyani2025NearLinear]; **our own algorithm, not the printed one of either source**.  Every
agent `x` has a helper `h x ≠ x`; both scan the ports of the node of `x`, in the phases of their own
colours.  The colours come from the bit trick of Cole and Vishkin: the new colour of `x` is
`2 i + b`, where `i` is the least bit in which the colours of `x` and `h x` differ and `b` is that
bit of the colour of `x`.  No survey row is proved here.

| source | Lean name | status |
|---|---|---|
| own algorithm (hub task 445): one colour step | `cv` | DEFINED |
| the step keeps the colours of `x` and `h x` different | `cv_ne` | PROVED |
| colours below `2 ^ b` become colours below `2 b` | `cv_lt` | PROVED |
| after `f` steps from distinct labels below `2 ^ f`: fewer than 8 colours, `x` and `h x` differ | `colours_final` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Linear

/-- **One colour step**: `2 i + b`, where `i` is the least bit (below `f`) in which `c` and `d`
differ and `b` is that bit of `c`. -/
def cv : ℕ → ℕ → ℕ → ℕ
  | 0, c, _ => c % 2
  | f + 1, c, d => if c % 2 = d % 2 then cv f (c / 2) (d / 2) + 2 else c % 2

/-- The step keeps colours different along the map. -/
theorem cv_ne : ∀ (f c d e : ℕ), c < 2 ^ f → d < 2 ^ f → e < 2 ^ f → c ≠ d → d ≠ e →
    cv f c d ≠ cv f d e
  | 0, c, d, e, hc, hd, _, h, _ => by
    simp only [pow_zero] at hc hd
    omega
  | f + 1, c, d, e, hc, hd, he, h1, h2 => by
    rw [pow_succ] at hc hd he
    unfold cv
    by_cases a : c % 2 = d % 2 <;> by_cases b : d % 2 = e % 2
    · rw [ite_eq_left a, ite_eq_left b]
      have h3 : c / 2 ≠ d / 2 := by omega
      have h4 : d / 2 ≠ e / 2 := by omega
      have := cv_ne f (c / 2) (d / 2) (e / 2) (by omega) (by omega) (by omega) h3 h4
      omega
    · rw [ite_eq_left a, ite_eq_right b]; omega
    · rw [ite_eq_right a, ite_eq_left b]; omega
    · rw [ite_eq_right a, ite_eq_right b]; exact a

/-- Colours below `2 ^ b` become colours below `2 b`. -/
theorem cv_lt : ∀ (b f c d : ℕ), b ≤ f → c < 2 ^ b → d < 2 ^ b → c ≠ d → cv f c d < 2 * b
  | 0, _, c, d, _, hc, hd, h => by
    simp only [pow_zero] at hc hd
    omega
  | b + 1, 0, _, _, hf, _, _, _ => by omega
  | b + 1, f + 1, c, d, hf, hc, hd, h => by
    rw [pow_succ] at hc hd
    unfold cv
    by_cases a : c % 2 = d % 2
    · rw [ite_eq_left a]
      have := cv_lt b f (c / 2) (d / 2) (by omega) (by omega) (by omega) (by omega)
      omega
    · rw [ite_eq_right a]; omega

/-- `2 b ≤ 2 ^ (b - 1)` for `b ≥ 4`. -/
theorem two_mul_le_pow (a : ℕ) : 2 * (a + 4) ≤ 2 ^ (a + 3) := by
  induction a with
  | zero => decide
  | succ a ih =>
    have : 2 ^ (a + 1 + 3) = 2 * 2 ^ (a + 3) := by ring
    omega

/-- **Fewer than 8 colours after `f` steps**, different at `x` and `h x`, from colours below
`2 ^ f` that differ at `x` and `h x`. -/
theorem colours_final {V : Type*} (h : V → V) (f : ℕ) (hf : 3 ≤ f) (col : ℕ → V → ℕ)
    (h0 : ∀ x, col 0 x < 2 ^ f) (hne : ∀ x, col 0 x ≠ col 0 (h x))
    (hstep : ∀ i x, i < f → col (i + 1) x = cv f (col i x) (col i (h x))) :
    ∀ x, col f x < 8 ∧ col f x ≠ col f (h x) := by
  have key : ∀ i ≤ f, ∀ x, col i x < 2 ^ (max 3 (f - i)) ∧ col i x ≠ col i (h x) := by
    intro i
    induction i with
    | zero => exact fun _ x => ⟨by rw [Nat.sub_zero, max_eq_right hf]; exact h0 x, hne x⟩
    | succ i ih =>
      intro hi x
      have ih := ih (by omega)
      have hb : max 3 (f - i) ≤ f := by omega
      have hp : 2 ^ (max 3 (f - i)) ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hb
      rw [hstep i x hi, hstep i (h x) hi]
      refine ⟨(cv_lt _ _ _ _ hb (ih x).1 (ih (h x)).1 (ih x).2).trans_le ?_,
        cv_ne f _ _ _ ((ih x).1.trans_le hp) ((ih (h x)).1.trans_le hp)
          ((ih (h (h x))).1.trans_le hp) (ih x).2 (ih (h x)).2⟩
      by_cases h4 : f - i ≤ 3
      · rw [max_eq_left h4, max_eq_left (by omega)]; decide
      · obtain ⟨a, ha⟩ : ∃ a, f - i = a + 4 := ⟨f - i - 4, by omega⟩
        rw [ha, show f - (i + 1) = a + 3 by omega, max_eq_right (by omega : 3 ≤ a + 4),
          max_eq_right (by omega : 3 ≤ a + 3)]
        exact two_mul_le_pow a
  intro x
  have := key f le_rfl x
  rw [Nat.sub_self, max_eq_left (by omega)] at this
  exact this

end MobilityMatters.Survey.LeaderElectionAgents.Linear
