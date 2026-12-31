module

public import MobilityMatters.Survey.DecidingAgents.Problems
public import MobilityMatters.Survey.DecidingAgents.Proofs
public import MobilityMatters.Formalization.Claims.DecidingAgents.SingleSize

@[expose] public section

/-!
# Statement preview: the rows of `deciding-agents/single-size` (task #192, step 2, 18 Nov 2026)

NOT GENERATED. Coordinator ruling of 18 Nov 2026 on CONTRACT #192 (Q2): the impossibility rows
of the variant are restated over the concrete model `model_single_size`, on the instances whose
problem is "the graph is `H`" (`Problems.isoProb H`) and whose graph is simple (engine findings
D1, D2 of the engine `decide`), for some valid, connected, simple `H`. The coordinator's step 2b
emits them through `scripts/formalize.py` (table `CONCRETE_QUESTION_ON`) into
`Formalization/Claims/DecidingAgents/SingleSize.lean`; `restated_single_size` below is the exact
proposition. The three rows have the same proposition. No impossibility is proved here (brief
item 3; status STATED ONLY; the old `Question`-shape proofs in `Survey/DecidingAgents/Proofs.lean`
go to a re-proof task).

| entry | source | Lean | status |
|---|---|---|---|
| lower bound 0 (time: impossible) | [Fraigniaud2017Decidability] Thm 4.3, p.14: "map ∉ MAD1^#nodes ... there exist non-isomorphic graphs with the same size and the same quotient (Figure 1 (c) and (d))"; `map = {(G,S,Id,H) : G = H}` p.13 | `obligation_lb_Fraigniaud2017Decidability_single_size_0` = `restated_single_size` | STATED ONLY |
| optimality, memory (impossible) | same | `obligation_optimal_memory_single_size` = `restated_single_size` | STATED ONLY |
| optimality, time (impossible) | same | `obligation_optimal_time_single_size` = `restated_single_size` | STATED ONLY |
| open 0 (decidability of membership in MAD1^#nodes) | p.15, §5 | `open_single_size_deciding_agents_0` | NOT STATED (a `Problem` carries no Turing machine: engine finding D3) |

Witness for the prover (not proved here): `H = trianglesG` (two oriented triangles joined at 0,3,
Fig. 1(d)) against `hexG` (the oriented six-cycle with the chord 0-3, Fig. 1(c)), both of six
nodes, simple (`triangles_simple`, `hex_simple`), valid and connected (`Proofs`); the views of a
lone agent coincide (`Proofs.equal_size_simulation`).

Non-vacuity: the class of the witness is met (`restated_single_size_met`), and for every valid,
connected, simple `H` (`Problems.met_iso_single_size`).

Fidelity (MODEL_NOTES of `model_single_size`): one agent (`Team.ok .single`); the agent is told
`n = c.g.n` (`knowOf`, paper p.13 "the oracle #nodes is equivalent to having the size"); its
view in a round is (degree, entry port, `∅`); no node marks; programs are arbitrary deterministic
functions with unbounded state (a superset of the paper's Turing machines); problems read no
identifiers (D3); `isoProb H` fixes the paper's input `H` and reads no input, so the restated row
is the paper's problem for one fixed `H`.
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Problems
open MobilityMatters.Survey.DecidingAgents.Proofs

namespace deciding_agents

/-- Figure 1(d) of [Fraigniaud2017Decidability] (`trianglesG`) is simple. -/
theorem triangles_simple : trianglesG.Simple := by
  intro v p hp
  have hp3 : p < 3 := by dsimp [trianglesG] at hp; split_ifs at hp <;> omega
  refine ⟨?_, fun q hq hpq => ?_⟩
  · fin_cases v <;> interval_cases p <;> simp_all [trianglesG]
  · have hq3 : q < 3 := by dsimp [trianglesG] at hq; split_ifs at hq <;> omega
    fin_cases v <;> interval_cases p <;> interval_cases q <;> simp_all [trianglesG]

/-- Figure 1(c) of [Fraigniaud2017Decidability] (`hexG`) is simple. -/
theorem hex_simple : hexG.Simple := by
  intro v p hp
  have hp3 : p < 3 := by dsimp [hexG] at hp; split_ifs at hp <;> omega
  refine ⟨?_, fun q hq hpq => ?_⟩
  · fin_cases v <;> interval_cases p <;> simp_all [hexG]
  · have hq3 : q < 3 := by dsimp [hexG] at hq; split_ifs at hq <;> omega
    fin_cases v <;> interval_cases p <;> interval_cases q <;> simp_all [hexG] <;> revert hpq <;>
      decide

/-- **The restated rows** `lb_0`, `optimal_memory`, `optimal_time` of `single-size` (one
proposition; ruling Q2 of 18 Nov 2026): for some valid, connected, simple `H`, no algorithm decides
"the graph is `H`" on the simple graphs of the variant. -/
def restated_single_size : Prop :=
  ∃ H : PGraph, H.Valid ∧ H.Connected ∧ H.Simple ∧
    QuestionOnT model_single_size (fun w : DInstance => w.prob = isoProb H ∧ w.c.g.Simple)
      .finite .finite .finite .finite

/-- The class of the witness `H = trianglesG` is admissible and met (non-vacuity). -/
theorem restated_single_size_met :
    trianglesG.Valid ∧ trianglesG.Connected ∧ trianglesG.Simple ∧
      QuestionOnT.Met model_single_size
        (fun w : DInstance => w.prob = isoProb trianglesG ∧ w.c.g.Simple) .finite :=
  ⟨triangles_valid, triangles_connected, triangles_simple,
    met_iso_single_size trianglesG triangles_valid triangles_connected triangles_simple⟩

/-- The generated rows (coordinator step 2b of hub task 192, `CONCRETE_QUESTION_ON` of
`scripts/formalize.py`) are this preview's proposition. -/
theorem restated_single_size_generated (M : Model) :
    (∀ h : M.assumptions = Claims.deciding_agents.assumptions_single_size,
        Claims.deciding_agents.obligation_lb_Fraigniaud2017Decidability_single_size_0 M h ↔ restated_single_size) ∧
    (∀ h : M.assumptions = Claims.deciding_agents.assumptions_single_size,
        Claims.deciding_agents.obligation_optimal_memory_single_size M h ↔ restated_single_size) ∧
    (∀ h : M.assumptions = Claims.deciding_agents.assumptions_single_size,
        Claims.deciding_agents.obligation_optimal_time_single_size M h ↔ restated_single_size) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end deciding_agents

end Previews
