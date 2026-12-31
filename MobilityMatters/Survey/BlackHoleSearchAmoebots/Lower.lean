module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.ParticleModel

@[expose] public section

/-!
# Colour lower bounds for black hole search by three particles ([DiLuna2026Proximity])

Hub task #6801 (coordinator ruling of 23 Dec 2026). Model: `ParticleModel.lean`, with its declared
restrictions: three particles, no Δ start, and "exact" means that every survivor names the black hole.
Source: arXiv 2611.12170v1; pages are PDF pages.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): "3 particles and 1 color, it is impossible to solve the PBHS problem" | `cor2_three_one` | STATED ONLY |
| Theorem 3 (p. 5): 3 particles, 1 colour, "impossible to identify the black hole vertex" | `thm3` | PROVED in `OneColourFixed.lean` (`oneColourFixed_thm3`, hub task #7367) |
| Theorem 4 (p. 6): the same with 2 colours | `thm4` | STATED ONLY |
| the per-instance shape (`Needs … 2`) that the generated row `obligation_lb_DiLuna2026Proximity_proximity_1` had until 23 Dec 2026 | `not_needs_proximity` | NEGATION PROVED (that shape, not the source) |
| the per-instance shape (`Needs … 3`) that the generated row `obligation_lb_DiLuna2026Proximity_exact_1` had until 23 Dec 2026 | `not_needs_exact` | NEGATION PROVED (that shape, not the source) |
| generated row `obligation_DiLuna2026Proximity_proximity_0` (Theorem 5, algorithm OPBHS, `18N` rounds) | none here | NOT STATED here; hub task #6802 |
| the uniform shape (`QuestionOn` over all admitted instances), which the two generated rows have since 23 Dec 2026 | `uniform_proximity_iff`, `uniform_exact_iff` | PROVED: equivalent to `cor2_three_one`, and to `thm3 ∧ thm4` |

## What the two negations say

`Needs M μ b` asks that every algorithm below the bound fails on **every** admitted instance. The
source says that every such algorithm fails on **some** instance: "solves" (Def. 2, p. 4) ranges over
all areas and black holes. An algorithm fitted to one instance refutes the first and says nothing
about the second. The witness is `fitted` on the world `near`, with one colour: `q` moves into the
black hole, and `p` and `r` then name it. **The negations do not contradict [DiLuna2026Proximity].**

## Why the source's claims are only stated

The proofs of Theorem 4 and Corollary 2 are sketches, and one step has a gap. The source says that
"having just 1 color means that any strategy can only make the particles explore in a fixed way"
(p. 6), and for two colours that "they must proceed in a fixed way with fixed colors" (p. 6). While no
boundary is in view, the shape of the formation and blocked expansions also carry information from
one step to the next. A partial computer search (interior only, one enabled particle at a time; notes
of task #6801) found pairs of different straight-line modes under one rule table: with one colour for
the proximity goal, and with two colours for the exact goal. The search does **not** show that a
statement is false: no complete algorithm was found, and turns at the boundary, corners and starts
were not examined. For one colour and the exact goal it found no such pair, but it was not exhaustive.
Settling the three statements is a separate task.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters.Formalization

/-! ## The source's claims, stated -/

/-- [DiLuna2026Proximity], Corollary 2 (p. 6), three particles: every algorithm with one colour fails
the proximity goal on some admitted instance. STATED ONLY. -/
def cor2_three_one : Prop :=
  ∀ P : Algo, P.colours = 1 → ∃ w : World, w.Admitted ∧ ¬ Solves .proximity P w

/-- [DiLuna2026Proximity], Theorem 3 (p. 5): every algorithm with one colour fails the exact goal on
some admitted instance. STATED ONLY. -/
def thm3 : Prop :=
  ∀ P : Algo, P.colours = 1 → ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w

/-- [DiLuna2026Proximity], Theorem 4 (p. 6): every algorithm with two colours fails the exact goal on
some admitted instance. STATED ONLY. -/
def thm4 : Prop :=
  ∀ P : Algo, P.colours = 2 → ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w

/-- The uniform question "at most `k` colours" at the model of a goal. -/
theorem uniform_iff (asm : Assumptions) (g : Goal) (k : ℕ) :
    QuestionOn (particleModel asm g) (fun _ => True) Bound.finite (Bound.atMost fun _ => k)
      Bound.finite Bound.finite ↔
    ∀ P : Algo, P.colours ≤ k → ∃ w : World, w.Admitted ∧ ¬ Solves g P w := by
  constructor
  · intro h P hP
    by_contra hcon
    push Not at hcon
    exact h ⟨P, trivial, fun _ => hP, trivial, by simp [TimeHolds], ⟨near, near_admitted, trivial⟩,
      fun w hw _ => hcon w hw⟩
  · rintro h ⟨P, -, hP, -, -, -, hs⟩
    obtain ⟨w, hw, hn⟩ := h P (hP near)
    exact hn (hs w hw trivial)

theorem colours_pos (P : Algo) : 1 ≤ P.colours := Nat.succ_pos _

/-- **The uniform shape of the proximity row is Corollary 2** for three particles. -/
theorem uniform_proximity_iff :
    QuestionOn model_proximity (fun _ => True) Bound.finite (Bound.atMost fun _ => 1)
      Bound.finite Bound.finite ↔ cor2_three_one :=
  (uniform_iff _ _ 1).trans
    ⟨fun h P hP => h P hP.le, fun h P hP => h P (le_antisymm hP (colours_pos P))⟩

/-- **The uniform shape of the exact row is Theorems 3 and 4 together.** -/
theorem uniform_exact_iff :
    QuestionOn model_exact (fun _ => True) Bound.finite (Bound.atMost fun _ => 2)
      Bound.finite Bound.finite ↔ thm3 ∧ thm4 := by
  refine (uniform_iff _ _ 2).trans ⟨fun h => ⟨fun P hP => h P (by omega), fun P hP => h P hP.le⟩, ?_⟩
  rintro ⟨h3, h4⟩ P hP
  have := colours_pos P
  rcases (by omega : P.colours = 1 ∨ P.colours = 2) with h | h
  · exact h3 P h
  · exact h4 P h

/-! ## The per-instance shape of the rows is false -/

/-- **The per-instance shape of the proximity row is false at the model** (the generated row had it until
23 Dec 2026; it now has the uniform shape of `uniform_proximity_iff`): one colour suffices on the single instance
`near`. This refutes the per-instance shape `Needs`, not Corollary 2 of the source. -/
theorem not_needs_proximity :
    ¬ Needs model_proximity (fun alg _ => model_proximity.colours alg) 2 := fun h =>
  h fitted near near_admitted (show (1 : ℕ) < 2 by decide) (fitted_solves .proximity)

/-- **The per-instance shape of the exact row is false at the model** (the generated row had it until
23 Dec 2026; it now has the uniform shape of `uniform_exact_iff`): one colour suffices on the single instance
`near`. This refutes the per-instance shape `Needs`, not Theorems 3 and 4 of the source. -/
theorem not_needs_exact :
    ¬ Needs model_exact (fun alg _ => model_exact.colours alg) 3 := fun h =>
  h fitted near near_admitted (show (1 : ℕ) < 3 by decide) (fitted_solves .exact)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
