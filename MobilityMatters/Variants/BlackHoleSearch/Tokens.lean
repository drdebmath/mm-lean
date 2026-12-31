module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Variant `black-hole-search/tokens`

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), a counting abstraction in its own model. Catalogue record `black-hole-search/tokens/lower_bound/Balamohan2016Tokens#4a9efe8b28fe37e3edc75991f0f7d204c13eea6736375f32edeb2e712833f8dd`, row `Claims.black_hole_search.obligation_lb_Balamohan2016Tokens_tokens_0` (`Δ + 2` agents, Theorem 1); it is not proved anywhere. Missing bridge: the adversarial graph family, the actual token configurations and their link to `model_tokens`. The result row `obligation_Balamohan2016Tokens_tokens_1` is not addressed.

Sources in this module (each in its own namespace `MobilityMatters.Variants.BlackHoleSearch.Tokens.<Source>`): Balamohan2016Tokens.
Moved from `Papers/<Source>.lean` on 23 Oct 2026 (layout by problem, `CODEX.md` section 1). The sources still carry their own model; factoring a shared model into `Variants/BlackHoleSearch/Model.lean` is future work.
-/

/-!
# Exploring an unknown dangerous graph with a constant number of tokens

B. Balamohan, S. Dobrev, P. Flocchini, and N. Santoro, *Exploring an unknown dangerous graph
with a constant number of tokens*, Theoretical Computer Science 610 (2016), pp. 169–181.

This file formalises the finite counting step in the proof of Theorem 1: if there are more
possible labelled paths than token configurations, two paths give the same token
configuration. It also defines the indexed token-placement space used for the upper bound on
the number of configurations. The adversarial graph construction, the asymptotic comparison
for every fixed token load, and the case analysis of Theorem 2 are not formalised.

## Model

The paper considers a connected anonymous simple undirected graph with local port numbers; an
unknown single black hole destroys every agent that enters it. Anonymous agents start at a
common homebase in the same state. There are `t` identical tokens, initially at the homebase;
agents may carry tokens, leave them at nodes, and observe the number at a node under fair
mutual exclusion. The scheduler is asynchronous. A successful protocol explicitly
terminates with exact information about every edge incident to the black hole, and at least
one agent survives.

The declarations below isolate the counting step of Theorem 1. At the critical part of its
adversarial execution, a token can be at a graph node or held by an agent; the paper's
construction has at most `2Δ + 1` such locations. Treating the `t` identical tokens as
indexed only increases the count, giving the elementary upper bound `(2Δ + 1)^t`.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| token placement counting abstraction, Theorem 1, pp. 173–174 | `TokenPlace`, `IndexedTokenPlacement`, `placement_count` | DEFINED; `placement_count` is PROVED (actual configurations are not modelled) |
| Theorem 1 proof, p. 174: more candidate paths than token configurations force a repeated configuration | `more_paths_than_configurations`, `theorem1_counting_step` | PROVED (conditional on the explicit cardinal inequality and configuration encoding) |
| Theorem 1, pp. 173–174: `Δ + 1` agents cannot solve with constant tokens | — | STATED ONLY (the adversarial graph argument and asymptotic comparison are not formalised) |
| Theorem 2, pp. 174–175: two tokens never suffice | — | STATED ONLY (the asynchronous case analysis is not formalised) |
| Theorem 3, p. 175; Algorithm and Theorem 4, pp. 175–180 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Variants.BlackHoleSearch.Tokens.Balamohan2016Tokens

/-! ## Token placement counting -/

/-- A possible location of a token in the counting part of Theorem 1: either a node centre
or one of the agents that may hold a token. -/
abbrev TokenPlace (Δ : ℕ) := Fin (2 * Δ + 1)

/-- An indexed placement of `t` tokens over the available locations. The paper's tokens are
identical; indexing them gives an upper bound on the number of observational configurations. -/
abbrev IndexedTokenPlacement (Δ t : ℕ) := Fin t → TokenPlace Δ

/-- The number of indexed token placements is `(2Δ + 1)^t`. -/
theorem placement_count (Δ t : ℕ) :
    Fintype.card (IndexedTokenPlacement Δ t) = (2 * Δ + 1) ^ t := by
  simp [IndexedTokenPlacement, TokenPlace]

/-- The family of candidate labelled paths counted in the proof of Theorem 1. -/
abbrev CandidatePath (Δ : ℕ) := Fin (2 ^ (Δ - 5))

/-- If a finite family of candidate paths is larger than the set of observable
configurations, any assignment of configurations to paths identifies two distinct paths.
This is the pigeonhole step used in Theorem 1. -/
theorem more_paths_than_configurations {P O : Type*} [Fintype P] [Fintype O]
    (observe : P → O) (hcard : Fintype.card O < Fintype.card P) :
    ∃ p q, p ≠ q ∧ observe p = observe q := by
  by_contra h
  have hinj : Function.Injective observe := by
    intro p q hpq
    by_contra hpq'
    exact h ⟨p, q, hpq', hpq⟩
  have hle := Fintype.card_le_of_injective observe hinj
  omega

/-- The concrete pigeonhole step of Theorem 1: when the path family is larger than the
indexed token-placement space, two different candidate paths have the same encoding. The
paper's adversary uses an asymptotic argument to choose `Δ` satisfying this hypothesis; that
choice and the interpretation of the encoding are not proved here. -/
theorem theorem1_counting_step (Δ t : ℕ)
    (hcount : Fintype.card (IndexedTokenPlacement Δ t) < Fintype.card (CandidatePath Δ))
    (encode : CandidatePath Δ → IndexedTokenPlacement Δ t) :
    ∃ p q, p ≠ q ∧ encode p = encode q :=
  more_paths_than_configurations encode hcount

end MobilityMatters.Variants.BlackHoleSearch.Tokens.Balamohan2016Tokens
