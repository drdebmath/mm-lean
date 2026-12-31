module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Exploring an unknown dangerous graph using tokens

Stefan Dobrev, Paola Flocchini, Rastislav Královič, and Nicola Santoro,
*Exploring an Unknown Dangerous Graph Using Tokens*, Theoretical Computer Science 472
(2013), pp. 28–45.

This file formalises the link-marking argument that yields the counting step of Corollary 1:
under the paper's invariants that a death occurs only on a token-marked ingress link, marks
persist, and an agent cannot enter a marked link, distinct deaths use distinct links; hence
at most `Δ` agents die. The derivation of those protocol invariants from Lemma 9 and the
algorithm is not formalised here, so the Corollary 1 result is conditional on them.

## Model

The paper studies asynchronous anonymous agents on an unknown anonymous graph with local
ports and FIFO links. Every agent has one indistinguishable token; it may carry the token,
place it at a node or on an incident link, and later retrieve it. There is one black hole,
which destroys each agent entering it without trace. The task is to leave at least one
surviving agent with a correct map of the graph and the black-hole links. The algorithm uses
`Δ + 1` agents and the enhanced token model.

`DeathTrace` abstracts the part of this model used by Lemma 9 and Corollary 1: the ingress
port of each dead agent has a persistent token mark from the time of death, agents cannot
enter a marked port, and death events have a linear order as in the asynchronous execution.
The graph and the rest of the token protocol are not defined by this abstraction.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| Lemma 9, p. 41: if an agent enters the black hole, its ingress link is marked by its token | `DeathTrace` fields | DEFINED as hypotheses; not derived from Algorithm 1 |
| Corollary 1, p. 41: at most `Δ` agents die | `death_port_injective`, `corollary1_counting_step` | PROVED (CONDITIONAL: the `DeathTrace` invariants) |
| Theorem 1 (main algorithm), pp. 37–42 | — | STATED ONLY |
| Corollary 4 (move bound), p. 45 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Papers.Dobrev2013Tokens

/-- The trace invariants needed for the counting argument in Corollary 1. The `Δ` ports
represent the links incident to the black hole. -/
structure DeathTrace (k Δ : ℕ) where
  /-- Whether a given agent eventually dies in the black hole. -/
  dies : Fin k → Prop
  /-- The step at which a dead agent enters the black hole. -/
  deathTime : ∀ i, dies i → ℕ
  /-- The ingress link used by a dead agent. -/
  deathPort : ∀ i, dies i → Fin Δ
  /-- Distinct death events are ordered at distinct asynchronous steps. -/
  distinctDeathTimes : ∀ i j hi hj, i ≠ j → deathTime i hi ≠ deathTime j hj
  /-- A token mark on a link at a given time. -/
  marked : Fin Δ → ℕ → Prop
  /-- Once marked, an ingress link stays marked. -/
  mark_persistent : ∀ p t u, t ≤ u → marked p t → marked p u
  /-- An agent that dies has its token marking its ingress link after entry. -/
  death_marks_ingress : ∀ i hi, marked (deathPort i hi) (deathTime i hi + 1)
  /-- The agent cannot enter a link while its token mark is present there. -/
  cannot_enter_marked : ∀ i hi, ¬ marked (deathPort i hi) (deathTime i hi)

/-- Different dead agents use different ingress links: a mark left by the earlier death
would otherwise prevent the later agent from entering that link. -/
theorem death_port_injective {k Δ : ℕ} (T : DeathTrace k Δ) :
    Function.Injective (fun a : {i : Fin k // T.dies i} => T.deathPort a.1 a.2) := by
  intro a b hab
  have hport : T.deathPort a.1 a.2 = T.deathPort b.1 b.2 := hab
  by_contra hne
  have hagent : a.1 ≠ b.1 := by
    intro h
    exact hne (Subtype.ext h)
  have htimes := T.distinctDeathTimes a.1 b.1 a.2 b.2 hagent
  rcases lt_or_gt_of_ne htimes with hlt | hgt
  · have hmarked := T.death_marks_ingress a.1 a.2
    have hmarkedLater : T.marked (T.deathPort b.1 b.2) (T.deathTime b.1 b.2) := by
      rw [← hport]
      exact T.mark_persistent _ _ _ (by omega) hmarked
    exact T.cannot_enter_marked b.1 b.2 hmarkedLater
  · have hmarked := T.death_marks_ingress b.1 b.2
    have hmarkedLater : T.marked (T.deathPort a.1 a.2) (T.deathTime a.1 a.2) := by
      rw [hport]
      exact T.mark_persistent _ _ _ (by omega) hmarked
    exact T.cannot_enter_marked a.1 a.2 hmarkedLater

/-- **Corollary 1's counting step (p. 41).** Under the marked-ingress invariants, no more
than `Δ` agents can die. -/
theorem corollary1_counting_step {k Δ : ℕ} (T : DeathTrace k Δ)
    [Fintype {i : Fin k // T.dies i}] :
    Fintype.card {i : Fin k // T.dies i} ≤ Δ := by
  simpa using Fintype.card_le_of_injective
    (fun a : {i : Fin k // T.dies i} => T.deathPort a.1 a.2)
    (death_port_injective T)

end MobilityMatters.Papers.Dobrev2013Tokens
