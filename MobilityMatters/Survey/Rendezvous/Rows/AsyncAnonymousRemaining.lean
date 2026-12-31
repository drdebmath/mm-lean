module

public import MobilityMatters.Formalization.Bound.Rendezvous.AsyncAnonymous
public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousImpossible
public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousUpper

@[expose] public section

/-!
# Rendezvous, variant `async_anonymous`: the Guilbault–Pelc characterisation (hub task #910)

[Guilbault2011Asynchronous] §3, pp.427-431: two anonymous agents meet asynchronously from their
starts iff the views differ or a palindrome joins the starts (Theorem 1 with Lemma 1). The row is
the pair of
* `AsyncAnonymousUpper.feasible_claimOn`: one algorithm meets from all feasible starts (#2390);
* `AsyncAnonymousImpossible.infeasible_unsolvable`: no algorithm meets from infeasible starts (#2389).

| Source | Lean name | Status |
|---|---|---|
| [Guilbault2011Asynchronous] Thm 1 with Lemma 1, §3 pp.427-431 (row `obligation_Guilbault2011Asynchronous_async_anonymous_0`) | `obligation_Guilbault2011Asynchronous_async_anonymous_0` | PROVED (in the fair atomic-move D1 model of #309: fair SSYNC, a restriction of the source ASYNC, engine finding A1) |
| [Guilbault2011Asynchronous] §3 pp.428-429, Algorithm Deterministic-RV itself | — | NOT FORMALISED (the sufficiency algorithm is obtained by classical choice, see `AsyncAnonymousUpper`) |
| [Guilbault2011Asynchronous] Thm 2 (randomized) | — | NOT STATED (engine finding E1: no random source) |
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncAnonymousRemaining

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-- **[Guilbault2011Asynchronous] Theorem 1** (two agents, finite graphs, D1 goal), at the
variant's model. -/
theorem obligation_Guilbault2011Asynchronous_async_anonymous_0 :
    Claims.rendezvous.obligation_Guilbault2011Asynchronous_async_anonymous_0_at_model :=
  ⟨AsyncAnonymousUpper.feasible_claimOn,
    fun a w ha h2 hf => AsyncAnonymousImpossible.infeasible_unsolvable a w ha h2 hf⟩

end MobilityMatters.Survey.Rendezvous.AsyncAnonymousRemaining
