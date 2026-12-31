module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Survey.DecidingAgents.VerificationCert
public import MobilityMatters.Survey.DecidingAgents.VerificationIds

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `verification` of the family `deciding-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/DecidingAgents.lean` imports the files of all its variants.

Hub task 193 (rulings of 18 Nov 2026): the rows of the variant are stated over its
concrete model, the axes `axes_verification` with the goal `MAV` ([Bampas2018Mobile],
Definition 5, p.9), with the generic signature; the propositions do not read `M`.

| row | source | Lean | status |
|---|---|---|---|
| lower bound 0 (time: impossible) | [Bampas2018Mobile] Prop. 7, p.23; Def. 5, p.9; Table 2, p.10 | `obligation_lb_Bampas2018Mobile_verification_0` | STATED ONLY |
| optimality, memory (impossible) | the same statement as the lower bound | `obligation_optimal_memory_verification` | STATED ONLY |
| optimality, time (impossible) | [Bampas2018Mobile] Prop. 7, p.23 (`teamsize ∉ MAV`) | `obligation_optimal_time_verification` | STATED ONLY |
| `teamsize ∈ Δ01` | [Bampas2018Mobile] Prop. 7, p.23 | none | NOT STATED (report-only: computability is outside the model) |
| open 0 (identifier-dependent certificates) | [Bampas2018Mobile] §8, p.33 | `open_verification_deciding_agents_0` | OPEN (stated) |
| open 1 (promise of at most two agents) | [Bampas2018Mobile] §8, p.33 | none | NOT STATED (characterization; the strict-inclusion form is trivial) |
-/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models

namespace deciding_agents
-- The survey's problem `deciding-agents`: Deciding graph properties by mobile agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section verification
-- Variant "Any number of agents, with certificates".

/-- The variant's assumptions, as the survey records them: certificate = given, communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync. -/
def assumptions_verification : Assumptions :=
  [("certificate", "given"), ("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("timing", "sync")]

/-- The verification assumptions of the axes of the variant are literally the survey's
assumptions of the variant. -/
theorem verifyAssumptions_verification :
    verifyAssumptions axes_verification = assumptions_verification := rfl

/-- **Survey lower bound [Bampas2018Mobile]** on the measure `time`: at least \\text{impossible}.
Bottleneck: locality.
Preconditions: the problem whether every agent's input equals the number of agents (`teamsize`):
a lone agent on a ring accepts with some certificate; two such agents, placed at the roots of
their truncated views joined by an edge, run as if alone, so both accept although there are two
of them; the same argument shows that this problem cannot be verified for no-instances either.
Source: [Bampas2018Mobile], Proposition 7, printed p.23: "teamsize ∈ Δ01 \ (MAV ∪ co-MAV)"; the
proof joins the truncated views `V^(T1+1)` and `V^(T2+1)` of two lone agents by one edge (port 2
at both ends; the graph `G′` is a path, footnote 3, so simple) and applies Proposition 1; "by a
completely symmetric argument, with input 2", `teamsize ∉ co-MAV`. `MAV` and `co-MAV` are
Definition 5 and p.9 (`co-X = {Π̄ : Π ∈ X}`); `teamsize` is Table 2, p.10.
The first conjunct is `teamsize ∉ MAV`, the second `teamsize ∉ co-MAV` (no protocol verifies
its complement). Stated over the concrete axes `axes_verification` (no knowledge, team
unknown), not over an abstract model.
The statement is stronger than Proposition 7 in two ways, both covered by its proof:
protocols are arbitrary deterministic functions with unbounded state, not only Turing machines,
and agents may keep moving after they decide. `teamsize ∈ Δ01` is REPORT-ONLY. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 193, rulings of 18 Nov 2026): stated over the concrete axes `axes_verification`
-- with the goal `MAV` (the variant's hand-written model, hub task 67); the proposition
-- does not read `M`.  STATED ONLY.
def obligation_lb_Bampas2018Mobile_verification_0 (M : Model) (hassumptions : M.assumptions = assumptions_verification) : Prop :=
  (¬ ∃ prog, MAV axes_verification teamsize prog) ∧
    (¬ ∃ prog, MAV axes_verification teamsize.compl prog)

/-- **Survey optimality**: the measure `memory` of the variant "Any number of agents, with
certificates" is impossible.  Impossible whatever the memory of the agents.
This is the **same statement** as the lower bound `obligation_lb_Bampas2018Mobile_verification_0`
(Proposition 7, p.23), not a separate result: programs have unbounded state (`ℕ`), so "no
program at all" is "impossible whatever the memory"; "impossible on the measure memory" is read
as no program at all. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 193, rulings of 18 Nov 2026): stated over the concrete axes `axes_verification`
-- with the goal `MAV` (the variant's hand-written model, hub task 67); the proposition
-- does not read `M`.  STATED ONLY.
def obligation_optimal_memory_verification (M : Model) (hassumptions : M.assumptions = assumptions_verification) : Prop :=
  (¬ ∃ prog, MAV axes_verification teamsize prog) ∧
    (¬ ∃ prog, MAV axes_verification teamsize.compl prog)

/-- **Survey optimality**: the measure `time` of the variant "Any number of agents, with
certificates" is impossible.  Some decidable problems cannot be verified [Bampas2018Mobile].
The problem `teamsize` (Table 2, p.10) instantiates "some decidable problem"; "cannot be
verified" is `teamsize ∉ MAV` ([Bampas2018Mobile], Proposition 7, p.23); "impossible on the
measure time" is read as no program at all. That `teamsize` is decidable (`teamsize ∈ Δ01`) is
REPORT-ONLY: Turing computability is outside the model (F2 of the contract #193). -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 193, rulings of 18 Nov 2026): stated over the concrete axes `axes_verification`
-- with the goal `MAV` (the variant's hand-written model, hub task 67); the proposition
-- does not read `M`.  STATED ONLY.
def obligation_optimal_time_verification (M : Model) (hassumptions : M.assumptions = assumptions_verification) : Prop :=
  ¬ ∃ prog, MAV axes_verification teamsize prog

/-- **Open question of the survey**: Do certificates that may depend on the agents' identifiers
verify more problems? Raised in [Bampas2018Mobile] (§8 Discussion, p.33).
Stated as strict inclusion: some problem is verifiable with identifier-dependent certificates
(`MAVid`, `Survey/DecidingAgents/VerificationIds.lean`) but not with certificates chosen before
the identifiers (`MAV`); `MAV ⊆ MAVid` is `mav_imp_mavid`. The problems range over the engine's
isomorphism-closed problems and programs are arbitrary functions, not Turing machines (F1), so
this is the model's question, not literally the paper's. Status OPEN. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 193, rulings of 18 Nov 2026): stated over the concrete axes `axes_verification`
-- with the goal `MAV` (the variant's hand-written model, hub task 67); the proposition
-- does not read `M`.  Status OPEN (stated, no proof).
def open_verification_deciding_agents_0 (M : Model) (hassumptions : M.assumptions = assumptions_verification) : Prop :=
  ∃ P : Problem, (∃ prog, MAVid axes_verification P prog) ∧
    ¬ ∃ prog, MAV axes_verification P prog

-- **Open question of the survey**: Which problems become verifiable under the promise that there are at most two agents? Raised in [Bampas2018Mobile].
-- NOT STATED (hub task 193, ruling of 18 Nov 2026, R5): the question asks for a
-- characterization of a promise class, not for a proposition ([Bampas2018Mobile] §8
-- Discussion, p.33); its strict-inclusion form is trivial (the problem "k ≤ 2" is
-- verifiable under the promise, where every instance is a yes-instance, but not in MAV, by
-- gluing three lone agents), so stating it would misrepresent the question.

end verification

end deciding_agents

end Claims
