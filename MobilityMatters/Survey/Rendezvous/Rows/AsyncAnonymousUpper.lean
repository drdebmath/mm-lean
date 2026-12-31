module

public import MobilityMatters.Survey.Rendezvous.Models.AsyncAnonymous
public import MobilityMatters.Survey.Rendezvous.Goal
public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousBridge
public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousStrategy

@[expose] public section

/-!
# Asynchronous anonymous rendezvous from feasible starts

Hub task #2390. The model has anonymous, silent agents with unrestricted registers
(hub task #2980), fair atomic moves, and wake-up delays. A node meeting or a swap
in one round satisfies goal D1 (hub task #309).

The strategy proof extends finite prefixes over an enumeration of finite port graphs.
It constructs a tunnel for each feasible pair of starts, using either a difference
in their views or a palindrome between them. The engine bridge runs the resulting
history-dependent strategy with the observation history stored in a register. The
bridge supplies the admitted two-node palindrome instance.

| Source | Lean | Status |
|---|---|---|
| Guilbault–Pelc (2011), Lemma 1 and Theorem 1, sufficiency, pp. 429–431 | `feasible_claimOn` | PROVED (existence in the fair atomic D1 model) |
| Guilbault–Pelc (2011), Section 3, Algorithm Deterministic-RV, pp. 428–429 | — | NOT FORMALISED (the strategy uses classical choice) |
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncAnonymousUpper

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-- **Sufficiency in [Guilbault2011Asynchronous] Theorem 1 (p. 431)**, in the fair atomic-move
model `model_async_anonymous`. One algorithm, the same for all instances, solves rendezvous on
every instance it admits that has exactly two agents and feasible starts (`StartsFeasible`: the
views from the two starting nodes differ, or a palindrome joins these nodes).

All four bounds are `Bound.finite`, so nothing is claimed about the number of agents, the colours,
the memory or the time. `ClaimOn` also asks for an admitted instance of this class;
`feasible_claimOn_of_universal` supplies the two-node path.

Proof: `exists_universal` gives one route strategy that works for all feasible starts (it exists by
classical choice and is not the algorithm of the paper), and `feasible_claimOn_of_universal` turns
it into an algorithm of the model. The necessity half of Theorem 1 is not stated here. -/
theorem feasible_claimOn :
    ClaimOn model_async_anonymous (fun w => w.team = 2 ∧ StartsFeasible w)
      Bound.finite Bound.finite Bound.finite Bound.finite := by
  obtain ⟨σ, hσ⟩ := AsyncAnonymousRoutes.exists_universal
  exact AsyncAnonymousRoutes.feasible_claimOn_of_universal σ hσ

end MobilityMatters.Survey.Rendezvous.AsyncAnonymousUpper
