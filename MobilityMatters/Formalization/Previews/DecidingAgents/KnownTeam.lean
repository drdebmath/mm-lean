module

public import MobilityMatters.Survey.DecidingAgents.Problems
public import MobilityMatters.Survey.DecidingAgents.Models.KnownTeam

@[expose] public section

/-!
# Statement preview: `deciding-agents/known-team` (task #191, step 2, 18 Nov 2026)

NOT GENERATED. APPROVAL #191 of 18 Nov 2026: the row of the variant is **unchanged**; nothing is
to be emitted by `scripts/formalize.py` for it.

| entry | source | Lean | status |
|---|---|---|---|
| result 0 (every decidable problem, `k ≥ 2` known) | [Fraigniaud2017Decidability] §4 p.12, §5 p.14; Claims 3.1 p.8, 3.3 p.10, 3.4 p.11 | `obligation_Fraigniaud2017Decidability_known_team_0` (`ClaimT model_known_team .finite×4`) | unchanged (STATED ONLY) |
| optimality, memory / time | p.3 ("unlimited memory"); only finiteness is shown | no declaration | unknown (no declaration is right) |

Contract verdict: FAITHFUL in shape, with two recorded differences.
* G1 / engine finding D1: `InstanceOk` admits self-loops and parallel edges, so the generated
  claim also covers multigraphs (stronger than the paper, whose graphs are simple, p.2, §2.1).
  The coordinator adds `PGraph.Simple` to `InstanceOk` (engine work); until then the claim reads
  over the larger class.
* G2 / engine finding D3: problems read no identifiers, so "every decidable problem" is narrower
  than the paper's class `Δ` (p.12). Recorded in `MODEL_NOTES` only (approval Q4).

The model is not vacuous: `sanity_known_team` (two agents at the node of the one-node graph).
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Problems

namespace deciding_agents

/-- **Sanity facts** of `model_known_team`: some algorithm solves an admitted instance, and not
every algorithm does (two agents, `k = 2` known). -/
theorem sanity_known_team :
    (∃ alg w, model_known_team.admits alg w ∧ model_known_team.Solves alg w) ∧
    (∃ alg w, model_known_team.admits alg w ∧ ¬ model_known_team.Solves alg w) :=
  sanity axes_known_team 2 (by norm_num) (show 2 ≤ 2 from le_rfl)

end deciding_agents

end Previews
