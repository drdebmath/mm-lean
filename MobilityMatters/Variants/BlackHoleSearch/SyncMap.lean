module

public import Mathlib.Tactic

@[expose] public section

/-!
# Variant `black-hole-search/sync-map`

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), lemmas in the sources' own models (`Scheme`, `MeetingPhase`). Catalogue records `black-hole-search/sync-map/result/Czyzowicz2006Complexity` and `.../result/Klasing2007Hardness`, rows `Claims.black_hole_search.obligation_Czyzowicz2006Complexity_sync_map_0` and `obligation_Klasing2007Hardness_sync_map_1`; neither row is proved anywhere. Missing bridge: these are trace-level proof lemmas, while the rows are the papers' cost/approximation results over `model_sync_map`.

Sources in this module (each in its own namespace `MobilityMatters.Variants.BlackHoleSearch.SyncMap.<Source>`): Czyzowicz2006Complexity, Klasing2007Hardness.
Moved from `Papers/<Source>.lean` on 23 Oct 2026 (layout by problem, `CODEX.md` section 1). The sources carry their own models (`Scheme`, `MeetingPhase`). This module does not use the family's shared assembly `Variants/BlackHoleSearch/Model.lean` (`ofAxes`, the generated model over `Assemble/BlackHole.lean`): it imports only Mathlib. To use it, the trace-level lemmas would have to be restated over runs of the assembled model (hub task 694 corrected this sentence, which called the shared model future work).
-/

/-!
# Complexity of searching for a black hole (Czyzowicz et al.)

Jurek Czyzowicz, Dariusz Kowalski, Euripides Markou, and Andrzej Pelc,
*Complexity of Searching for a Black Hole*, Fundamenta Informaticae 71(2–3) (2006),
pp. 229–242.

This file formalises the core fatal-execution argument of Lemma 3.1 (p. 232): if both agents
traverse the same edge into the black hole before a meeting marks the target explored, both
are destroyed, so the scheme has no surviving agent. The NP-hardness reduction and the
approximation algorithm are not formalised.

## Model

The paper's black-hole-search scheme has two agents starting at the same safe node in a
partially synchronous graph. Each move takes one time unit; agents may traverse an edge or
wait, and they must return to the start after exploration. There is at most one black hole,
which destroys any entering agent. A valid scheme must leave at least one surviving agent
that knows the black-hole location (or that no black hole exists). The structure below
records graph adjacency, the black-hole node, the move log, meetings, and agent survival;
the return and information requirements are omitted because Lemma 3.1 uses only survival.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| partially synchronous two-agent scheme, §2, pp. 231–232 | `Scheme`, `Scheme.Survives` | DEFINED (relevant fields only) |
| Lemma 3.1, p. 232: an edge to an unexplored unsafe node is not traversed by both agents | `lemma3_1_fatal_crossing` | PROVED (the black-hole case; the no-meeting interval is included as a hypothesis) |
| Lemmas 3.2–3.3 and Theorems 1–3 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Variants.BlackHoleSearch.SyncMap.Czyzowicz2006Complexity

/-- The logged traversal of an edge, or a wait when the endpoints are equal. -/
abbrev Move (V : Type*) := V × V

/-- The two-agent scheme data needed for Lemma 3.1. -/
structure Scheme (V : Type*) where
  /-- Adjacency in the input graph. -/
  adjacent : V → V → Prop
  /-- The black-hole node in the considered instance. -/
  blackHole : V
  /-- The edge traversed by agent `i` at time `t`; equal endpoints encode waiting. -/
  move : Fin 2 → ℕ → Move V
  /-- Whether the agents meet and exchange information after a time step. -/
  meeting : ℕ → Prop
  /-- Whether an agent is alive at time `t`. -/
  alive : Fin 2 → ℕ → Prop
  /-- Every logged move is either a wait or an edge traversal. -/
  move_valid : ∀ i t, (move i t).1 = (move i t).2 ∨ adjacent (move i t).1 (move i t).2
  /-- Entering the black hole destroys the agent. -/
  blackHole_destroys : ∀ i t, (move i t).2 = blackHole → ¬ alive i (t + 1)

/-- A scheme has a survivor if at least one agent remains alive at every time. -/
def Scheme.Survives (S : Scheme V) : Prop :=
  ∃ i : Fin 2, ∀ t, S.alive i t

/-- The two agents traverse the same edge into an unsafe node in different steps, and no
meeting occurs between those traversals. In the paper, this means the node remains
unexplored when the second traversal begins. -/
def RepeatedUnexploredCrossing (S : Scheme V) (u v : V) (t₁ t₂ : ℕ) : Prop :=
  t₁ < t₂ ∧ S.adjacent u v ∧ S.move 0 t₁ = (u, v) ∧ S.move 1 t₂ = (u, v) ∧
  (∀ t, t₁ < t → t < t₂ → ¬ S.meeting t)

/-- **Lemma 3.1's fatal case (p. 232).** If both agents traverse the same edge into the
black hole before a meeting, then both are destroyed and the scheme has no surviving agent. -/
theorem lemma3_1_fatal_crossing (S : Scheme V) (u v : V) (t₁ t₂ : ℕ)
    (hbh : v = S.blackHole)
    (hcross : RepeatedUnexploredCrossing S u v t₁ t₂) :
    ¬ S.Survives := by
  rcases hcross with ⟨horder, hadj, hmove₀, hmove₁, hnoMeet⟩
  have hdead₀ : ¬ S.alive 0 (t₁ + 1) := by
    apply S.blackHole_destroys
    simpa [hbh] using congrArg Prod.snd hmove₀
  have hdead₁ : ¬ S.alive 1 (t₂ + 1) := by
    apply S.blackHole_destroys
    simpa [hbh] using congrArg Prod.snd hmove₁
  intro hsurv
  rcases hsurv with ⟨i, hi⟩
  fin_cases i
  · exact hdead₀ (hi (t₁ + 1))
  · exact hdead₁ (hi (t₂ + 1))

end MobilityMatters.Variants.BlackHoleSearch.SyncMap.Czyzowicz2006Complexity

/-!
# Hardness and approximation results for Black Hole Search in arbitrary networks

Ralf Klasing, Euripides Markou, Tomasz Radzik, and Fabiano Sarracco,
*Hardness and Approximation Results for Black Hole Search in Arbitrary Networks*,
Theoretical Computer Science 384 (2007), pp. 201–221.

This file formalises the set argument at the heart of Lemma 1 (p. 204): if both agents meet
at the end of a phase, their common endpoint must already be in the explored territory from
the previous meeting. The main NP-hardness reduction, the approximation algorithm, and the
spanning-tree lower bound are not formalised.

## Model

The paper studies a connected, simple, undirected graph with at most one black hole, two
distinct agents, and a known map. The starting node is safe; the agents move synchronously,
one edge or a wait per unit step, and communicate only when they meet. An exploration scheme
is a pair of equal-length node sequences, starting together and ending together, whose
visited nodes cover the graph. The explored territory grows at meeting steps. Within each
phase, each agent may visit at most one previously unexplored node, and the agents may not
visit the same unexplored node. `MeetingPhase` records only the two phase visit sequences,
the old explored territory, the meeting endpoint, and the disjoint-new-visits constraint.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| phase data from Constraints 4(a)–(b), pp. 203–204 | `newVisits`, `MeetingPhase` | DEFINED (phase-level fragment) |
| Lemma 1, p. 204: a meeting endpoint belongs to the previous explored territory | `lemma1_meetingNode_old` | PROVED from the phase constraints |
| Lemma 2, p. 204: every phase has length at least two | — | STATED ONLY (the explored-territory update is not formalised) |
| Theorem 1, Section 3; approximation results, Sections 4–5 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Variants.BlackHoleSearch.SyncMap.Klasing2007Hardness

universe u

variable {V : Type u}

/-- The nodes an agent visits during a phase that were not in the previously explored
territory. -/
def newVisits (old : Set V) (visits : List V) : Set V :=
  {v | v ∈ visits ∧ v ∉ old}

/-- The data of one phase between consecutive meetings. The meeting endpoint occurs in each
agent's phase visits; Constraint 4(b) makes their new-visit sets disjoint. -/
structure MeetingPhase (V : Type*) where
  /-- The explored territory at the previous meeting. -/
  oldTerritory : Set V
  /-- Nodes visited by Agent-1 during this phase. -/
  agentOneVisits : List V
  /-- Nodes visited by Agent-2 during this phase. -/
  agentTwoVisits : List V
  /-- Agent-1's endpoint. -/
  agentOneEnd : V
  /-- Agent-2's endpoint. -/
  agentTwoEnd : V
  /-- Agent-1's endpoint was visited during the phase. -/
  agentOneEnd_mem : agentOneEnd ∈ agentOneVisits
  /-- Agent-2's endpoint was visited during the phase. -/
  agentTwoEnd_mem : agentTwoEnd ∈ agentTwoVisits
  /-- A meeting means the agents have the same endpoint. -/
  meeting : agentOneEnd = agentTwoEnd
  /-- The agents cannot visit the same previously unexplored node in one phase. -/
  newVisits_disjoint : Disjoint (newVisits oldTerritory agentOneVisits)
    (newVisits oldTerritory agentTwoVisits)

/-- **Lemma 1 (p. 204).** At a meeting after a phase, the common endpoint is in the explored
territory that was present at the preceding meeting. -/
theorem lemma1_meetingNode_old (P : MeetingPhase V) :
    P.agentOneEnd ∈ P.oldTerritory := by
  rcases P with ⟨old, one, two, x, y, hx, hy, hmeet, hdisjoint⟩
  subst y
  by_contra hnotOld
  have hOneNew : x ∈ newVisits old one := ⟨hx, hnotOld⟩
  have hTwoNew : x ∈ newVisits old two := ⟨hy, hnotOld⟩
  exact (Set.disjoint_left.mp hdisjoint) hOneNew hTwoNew

end MobilityMatters.Variants.BlackHoleSearch.SyncMap.Klasing2007Hardness
