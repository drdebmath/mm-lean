module

public import MobilityMatters.Formalization.Claims.Exploration.KnownN
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# Statement preview: the memory lower bound of `exploration/known_n` (task #47, step 2a, 16 Nov 2026)

NOT GENERATED. The exact definition `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/Exploration/KnownN.lean`, namespace `Claims.exploration`, for the one entry
the coordinator approved (APPROVAL #47, notes of 15 Nov 2026, decision D2). It is written here in
the namespace `Previews.exploration` so that it does not clash with the generated name. It is a
statement only: no proof is given (status STATED ONLY).

Intended model: `MobilityMatters.Survey.Exploration.Models.model_known_n`
(`Compose.composeKnown`, which for the knowledge `bound-n` is `withBoundFixed` of the composed
model). In `withBoundFixed` (`Formalization/BoundedKnowledge.lean`) a world is a pair `(w, N)`,
`size (w, N) = N` is the **announced** bound `N`, an algorithm is a family indexed by `N`, and
`admits f (w, N)` requires that the actual size of `w` is at most `N`. This matches the survey's
precondition "the agent may depend on `n`: it must explore all graphs with at most `n` nodes".
(If `size` were the actual `n` instead, the statement would still follow from this one, because
the bound function is monotone in the size.)

| entry | source | Lean | status |
|---|---|---|---|
| known-n, lower bound 0 (memory, `(log n)^{1-ε}`) | [Disser2019Pebbles] Cor. 25 (from Thm 24), PDF p.33 | `obligation_lb_Disser2019Pebbles_known_n_0` | STATED ONLY |
| memoryless-pebbles, lower bound 0 and optimality memory | [Pattanayak2024Memoryless] | none | NOT STATED (report-only, APPROVAL D3) |
| directed-pebble, lower bound 0 | [Fraigniaud2004Digraphs] Thm 1 | none | NOT STATED (report-only, APPROVAL D4) |
| directed-labelled, lower bound 0 | [Deng1999Exploring] Thm 1, Cor. 3 | none | NOT STATED (report-only, APPROVAL D4) |
| dynamic-ring, lower bound 0 and optimality time | [Ilcinkas2018Ring] Thms 3, 4 | none | NOT STATED (report-only, APPROVAL D6) |
| dynamic-labelled, lower bound 1 | [Sudo2026Tight] Thm 3 | none | NOT STATED (report-only, APPROVAL D6) |
-/

namespace Previews

open MobilityMatters.Formalization

namespace exploration

/-- **Survey lower bound [Disser2019Pebbles]** on the measure `memory`, on the variant
"Exploration with stop when $n$ is known": the survey writes "at least
\\omega((\\log n)^{1-\\varepsilon})". Bottleneck: trap graphs.
Preconditions: for every constant $\\varepsilon>0$; the agent may depend on $n$: it must explore
all graphs with at most $n$ nodes; no pebbles; deterministic.

Source: [Disser2019Pebbles], **Corollary 25**, PDF p.33, "a direct corollary of Theorem 24"
(p.33, "The number of agents needed to explore every graph on at most n vertices is at least
Ω(log log n), if we allow O((log n)^{1−ε}) bits of memory for an arbitrary constant ε > 0 for
every agent"; its proof takes `A` exploring "any graph on at most n vertices", so the agents may
depend on `n`). Corollary 25: "An agent with O((log n)^{1−ε}) bits of memory for an arbitrary
constant ε > 0 needs Ω(log log n) pebbles to explore every graph with at most n vertices." With no
pebbles, therefore, no such agent explores every graph with at most `n` vertices.

**Not O versus ω.** This is Corollary 25 as printed: for every `ε > 0`, the memory is *not*
`O((log n)^{1−ε})`. The survey's `ω((log n)^{1−ε})` (an eventual, little-omega reading: the
memory exceeds every constant multiple for all large `n`) is stronger and is **not** stated here.

Statement: for every real `ε > 0`, no deterministic algorithm (a family indexed by the announced
`N`) explores every admitted instance with memory `O(⌊(log₂ N)^{1−ε}⌋₊)`. The floor and the base of
the logarithm are absorbed by the `O`. Read on `model_known_n`. -/
def obligation_lb_Disser2019Pebbles_known_n_0 (M : Model)
    (hassumptions : M.assumptions = Claims.exploration.assumptions_known_n) : Prop :=
  ∀ ε : ℝ, 0 < ε → QuestionT M (Bound.finite) (Bound.finite)
    (Bound.bigO (fun w => ⌊((Nat.log2 (M.size w) : ℝ) ^ (1 - ε))⌋₊)) (Bound.finite)

end exploration

end Previews
