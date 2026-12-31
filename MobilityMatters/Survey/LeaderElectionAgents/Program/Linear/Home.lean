module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Excursions return home, and two scanners of different colours are enough (hub task 445)

Pure part of the election program of hub task 445 for the rows of [Chand2026MDS] and
[Kshemkalyani2025NearLinear]; **our own algorithm, not the printed one of either source**.  An agent
leaves its home by a list of ports, stops at the first port the node does not have, and stores the
reverse ports; following them brings it home from every graph, also before the agents are dispersed.
So the excursions never disturb the dispersion that runs in the other rounds.  No survey row is
proved here.

| source | Lean name | status |
|---|---|---|
| the way out, with the stored reverse ports; the way back | `walkOut`, `walkBack` | DEFINED |
| the way back ends at home | `walkBack_walkOut` | PROVED |
| at most as many ports are stored as were asked for | `walkOut_length` | PROVED |
| two agents of different colours scan a node: one of them scans while a given third agent is at home | `exists_scanner` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Linear

variable {V : Type*}

/-- The way out from `v` by a list of ports, with the reverse ports stored on `bk`; it stops at the
first port that the node does not have. -/
def walkOut (deg : V → ℕ) (nb : V → ℕ → V) (rv : V → ℕ → ℕ) : V → List ℕ → List ℕ → V × List ℕ
  | v, bk, [] => (v, bk)
  | v, bk, p :: ps => if p < deg v then walkOut deg nb rv (nb v p) (rv v p :: bk) ps else (v, bk)

/-- The way back by the stored ports. -/
def walkBack (nb : V → ℕ → V) (v : V) (bk : List ℕ) : V := bk.foldl nb v

/-- **The way back ends where the way out began.** -/
theorem walkBack_walkOut {deg : V → ℕ} {nb : V → ℕ → V} {rv : V → ℕ → ℕ}
    (h : ∀ v p, p < deg v → nb (nb v p) (rv v p) = v) (ps : List ℕ) :
    ∀ (v : V) (bk : List ℕ),
      walkBack nb (walkOut deg nb rv v bk ps).1 (walkOut deg nb rv v bk ps).2 = walkBack nb v bk := by
  induction ps with
  | nil => exact fun _ _ => rfl
  | cons p ps ih =>
    intro v bk
    unfold walkOut
    by_cases hp : p < deg v
    · rw [ite_eq_left hp, ih]
      simp only [walkBack, List.foldl_cons, h v p hp]
    · rw [ite_eq_right hp]

/-- At most `ps.length` ports are stored. -/
theorem walkOut_length {deg : V → ℕ} {nb : V → ℕ → V} {rv : V → ℕ → ℕ} (ps : List ℕ) :
    ∀ (v : V) (bk : List ℕ), (walkOut deg nb rv v bk ps).2.length ≤ bk.length + ps.length := by
  induction ps with
  | nil => exact fun _ _ => Nat.le_add_right _ _
  | cons p ps ih =>
    intro v bk
    unfold walkOut
    by_cases hp : p < deg v
    · rw [ite_eq_left hp]
      have := ih (nb v p) (rv v p :: bk)
      simp only [List.length_cons] at this ⊢
      omega
    · rw [ite_eq_right hp]
      exact Nat.le_add_right _ _

/-- **Two scanners of different colours are enough**: whatever the colour of `y`, the agent `x` or
its helper `h x` has another colour, so it scans the node of `x` while `y` is at home. -/
theorem exists_scanner {A : Type*} (c : A → ℕ) (h : A → A) (x y : A) (hne : c x ≠ c (h x)) :
    ∃ s, (s = x ∨ s = h x) ∧ c s ≠ c y := by
  by_cases hx : c x = c y
  · exact ⟨h x, Or.inr rfl, fun e => hne (hx.trans e.symm)⟩
  · exact ⟨x, Or.inl rfl, hx⟩

end MobilityMatters.Survey.LeaderElectionAgents.Linear
