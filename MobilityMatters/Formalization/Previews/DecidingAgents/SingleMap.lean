module

public import MobilityMatters.Survey.DecidingAgents.Problems
public import MobilityMatters.Survey.DecidingAgents.Proofs
public import MobilityMatters.Formalization.Claims.DecidingAgents.SingleMap

@[expose] public section

/-!
# Statement preview: the rows of `deciding-agents/single-map` (task #192, step 2, 18 Nov 2026)

NOT GENERATED. Coordinator ruling of 18 Nov 2026 on CONTRACT #192 (Q1): the survey's result row
is kept, restated on simple graphs (engine finding D1), and recorded REFUTED (SOURCE ERROR,
arXiv v1 Thm 4.3), distinct from "REFUTED IN THE MODEL". The coordinator's step 2b emits it through
`scripts/formalize.py` into `Formalization/Claims/DecidingAgents/SingleMap.lean`;
`restated_single_map` below is the exact proposition. The refutation `¬ restated_single_map` is
not proved here (brief item 3); it goes to a re-proof task, from
`Proofs.mapCheck_no_uniform_decision` with the simple witness `mapCheckG` (`mapCheck_simpleG`).

| entry | source | Lean | status |
|---|---|---|---|
| result 0 (best; time finite) | [Fraigniaud2017Decidability] Thm 4.3, p.14: "MAD1^map = Δ1"; proof: "if the map G is given to the agent then it can compute its starting position s ∈ V(G) (up to automorphism)" | `obligation_Fraigniaud2017Decidability_single_map_0` = `restated_single_map` | REFUTED (SOURCE ERROR, arXiv v1 Thm 4.3), STATED ONLY until the refutation is proved |
| optimality, memory (unknown) | p.14 gives existence only | none (no proposition) | FAITHFUL |
| optimality, time (unknown) | p.14 gives existence only | none (no proposition) | FAITHFUL |

Why the source is wrong (CONTRACT #192 2/6, checked by the coordinator): a lone agent without
marks learns only the view of its start (Lemma 3.1, p.7, with `H = G`); view-equivalent nodes
need not be related by a port-preserving automorphism. Witnesses: `mapCheckG` (oriented
eight-cycle with the port-2 matching 02, 14, 36, 57; `rootChordProblem` separates the starts 0
and 1, `Proofs.mapCheck_no_uniform_decision`), and the six-node prism with self-paired ports
(tracker only). The JPDC 2017 version (doi 10.1016/j.jpdc.2017.04.003) is to be checked by the
coordinator before the survey is corrected.

Non-vacuity: the class `w.c.g.Simple` of `model_single_map` is met
(`Problems.met_simple_single_map`), so the claim is not vacuously refutable.

Fidelity (MODEL_NOTES of `model_single_map`): one agent (`Team.ok .single`); the map is the
labelled graph `c.g` itself (`knowOf`), with the start node withheld (paper p.13: "an isomorphic
copy of the underlying graph"; the agent never reads node indices); the view in a round is
(degree, entry port, `∅`); no node marks; programs are arbitrary deterministic functions with
unbounded state; problems read no identifiers (D3).
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Problems
open MobilityMatters.Survey.DecidingAgents.Proofs

namespace deciding_agents

/-- The witness graph `mapCheckG` of `Proofs` is simple in the sense `PGraph.Simple`. -/
theorem mapCheck_simpleG : mapCheckG.Simple := by
  intro v p hp
  have hp3 : p < 3 := hp
  refine ⟨mapCheck_simple.1 v ⟨p, hp3⟩, fun q hq hpq => ?_⟩
  by_contra hne
  exact mapCheck_simple.2 v ⟨p, hp3⟩ ⟨q, hq⟩ (fun h => hne (congrArg Fin.val h)) hpq

/-- **The restated result row** `Fraigniaud2017Decidability_single_map_0` (ruling Q1 of 18 Nov
2026): one algorithm decides every problem on every simple instance of the variant. REFUTED
(SOURCE ERROR); the refutation is a separate task. -/
def restated_single_map : Prop :=
  ClaimTOn model_single_map (fun w : DInstance => w.c.g.Simple) .finite .finite .finite .finite

/-- The class of the restated row is met (non-vacuity). -/
theorem restated_single_map_met :
    QuestionOnT.Met model_single_map (fun w : DInstance => w.c.g.Simple) .finite :=
  met_simple_single_map

/-- The generated rows (coordinator step 2b of hub task 192, `CONCRETE_QUESTION_ON` of
`scripts/formalize.py`) are this preview's proposition. -/
theorem restated_single_map_generated (M : Model) :
    (∀ h : M.assumptions = Claims.deciding_agents.assumptions_single_map,
        Claims.deciding_agents.obligation_Fraigniaud2017Decidability_single_map_0 M h ↔ restated_single_map) :=
  fun _ => Iff.rfl

end deciding_agents

end Previews
