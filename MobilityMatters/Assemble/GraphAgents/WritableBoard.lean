module

public import MobilityMatters.Assemble.GraphAgents.Compose

@[expose] public section

/-!
# Agent-writable whiteboards

| Source | Lean name | Status |
| --- | --- | --- |
| Fraigniaud2006Collective §1.1 p. 167 | `boardStep` at `WritePlace.arrival` | DEFINED |
| Cosson2025Asynchronous §3.1 pp. 7–8 and App. A p. 18 | `boardStep` at `WritePlace.origin` | DEFINED |
| Fraigniaud2006Collective Thm. 4.1 p. 175, Cosson2025Asynchronous Thm. 3.1 | survey bounds | NOT STATED here |
| Cosson2025Asynchronous §3.1 p. 7 (S4: every grant is a move) | `scheduleOk`, `MovesAt`, `movesBefore` | DEFINED |
| GA-wb compatibility and round log | `execOk_eq_of_not_writable`, `boardStep_decode` | PROVED |

The board in `Graphs/AgentsRound.lean` is the board at the beginning of a round. The
writable reading starts it empty and derives every subsequent board from agent actions.
Origin writes implement S1–S4 in one activation. Arrival writes publish a batch after
the move, before the next Look at the destination. A staying robot can read that batch
in the next Look and makes no arrival write of its own.

The append log preserves multiplicities without ordering simultaneous writes. A program
can interpret the latest batch as overwriting registers, as in Cosson's appendix. Board
storage is unbounded and excluded from the bit measure.

**The sequential reading** (`scheduleOk` and `TimeBound` at `oneAtATime`;
Cosson2025Asynchronous §3.1 p. 7). In each round the adversary chooses one robot `i(t)`,
and a move of that robot is S1–S4: it reads and writes the whiteboard at its position and
then (S4) "moves along one [edge] to a neighbour of its choice". In the source every grant
is therefore an edge traversal, and the cost is the number of moves. A Lean program may
also stay or terminate, so the reading makes two choices, both of which agree with the
source on programs whose granted robots always traverse an edge (S4):

* the adversary grants a robot whose action is a traversal (`MovesAt`) whenever some robot
  has one, and may grant any single robot only when none does. A staying or terminated
  robot cannot be granted while another robot would move, so the task cannot be defeated
  by granting only such robots. There is no fairness assumption;
* the time bound charges edge traversals (`movesBefore`), not grants.

The statements of Cosson2025Asynchronous that are move counts, and so hold without
fairness: Theorem 3.1 (p. 7: "exploring any tree with n nodes and depth D in at most
2n + O(k² 2^k D) moves", 2n + O(k 2^k D) in arXiv v2, and the variant "requiring
O(k/log k)(n + kD) moves"), and Lemma 3.3 (p. 8: the team split, by the pigeonhole
principle on the moves the adversary grants). Each bounds the number of moves after which
every node has been visited, whatever robots the adversary picks. Completion of the
exploration under an unfair adversary is thus the source's own reading (§3.1 p. 7:
"Exploration finishes at the first round t ∈ ℕ, at which all nodes have been visited"),
not an added assumption. The lower bound Theorem 3.2 (p. 8) is also a move count, but it
ranges over robots that must move when granted (S4). Here a stay is free and cannot be
granted while another robot moves, so that bound does not transfer to this reading and no
row states it over this model.

The exploration goal reads visits from the position trace. Cosson counts a visit when
a robot at the node is activated (§3.1 p. 8); the model retains the family goal's
occupancy reading. The synchronous reading measures elapsed rounds, with the existing
start-delay convention.
-/

namespace MobilityMatters.Assemble.GraphAgents.WritableBoard

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphAgents.Compose

noncomputable section

/-- The node where the active robot publishes its record. -/
inductive WritePlace where
  | origin
  | arrival

/-- A graph-agent program with an additional whiteboard output during Compute. -/
structure WProgram where
  toProgram : GraphAgentProgram
  write : ∀ D, Fin toProgram.states →
    AgentSnap (Fin toProgram.agents) (toProgram.Mem D) (Fin D) ℕ ℕ → Option ℕ

/-- When direct communication is absent, neither Compute nor the board output reads
the lights of other robots. -/
def WProgram.Silent (A : WProgram) : Prop :=
  A.toProgram.Silent ∧ ∀ D s snap, A.write D s snap = A.write D s (forgetOthers snap)

/-- The output channel of the graph-agent algorithm is independent of the whiteboard. -/
structure WAlgorithm where
  program : WProgram
  output : ∀ D, OutputChannel (Fin program.toProgram.states)
    (AgentSnap (Fin program.toProgram.agents) (program.toProgram.Mem D) (Fin D) ℕ ℕ) AgentOutput

def WAlgorithm.toAlgorithm (A : WAlgorithm) : GraphAgentAlgorithm :=
  ⟨A.program.toProgram, A.output⟩

abbrev WExecution (A : WProgram) (w : GraphAgentInstance) :=
  RelaxedExecution (graphAgentSystem w A.toProgram) (A.toProgram.toAlgorithm w)

abbrev WConfiguration (A : WProgram) (w : GraphAgentInstance) :=
  Configuration (graphAgentSystem w A.toProgram) A.toProgram.stateType

/-- The view used for a board write is the same view used by Compute. -/
def writeView {A : WProgram} {w : GraphAgentInstance} (glob : Bool)
    (env : AgentEnv (Fin w.n) ℕ Unit) (c : WConfiguration A w)
    (i : Fin A.toProgram.agents) :=
  (graphAgentSystemG glob w A.toProgram).look env (fun j => (c j).1) i

/-- The destination and record of one active robot. Arrival records carry the incoming port. -/
def writeAt {A : WProgram} {w : GraphAgentInstance} (pl : WritePlace) (glob : Bool)
    (active : Set (Fin A.toProgram.agents)) (env : AgentEnv (Fin w.n) ℕ Unit)
    (c : WConfiguration A w) (i : Fin A.toProgram.agents) : Option (Fin w.n × ℕ) := by
  classical
  exact if i ∈ active then do
    let snap := writeView glob env c i
    let v := (c i).1.1
    let record ← A.write w.D (c i).2 snap
    let action := (A.toProgram.computeFixed w.D (c i).2 snap).2.2
    match pl with
    | .origin => if action = .terminate then none else some (v, record)
    | .arrival =>
      match action with
      | .leave p =>
        if p.val < w.G.degree v then some (w.G.nbr v p, Nat.pair (w.G.rev v p).val record)
        else none
      | _ => none
  else none

/-- All records written at one node in the round, including repeated records. -/
def roundRecords {A : WProgram} {w : GraphAgentInstance} (pl : WritePlace) (glob : Bool)
    (active : Set (Fin A.toProgram.agents)) (env : AgentEnv (Fin w.n) ℕ Unit)
    (c : WConfiguration A w) (v : Fin w.n) : Multiset ℕ := by
  classical
  exact ∑ i : Fin A.toProgram.agents,
    match writeAt pl glob active env c i with
    | some (u, r) => if u = v then {r} else 0
    | none => 0

/-- Publish one node's entire batch, keeping its old board when there are no writes. -/
def boardStep {A : WProgram} {w : GraphAgentInstance} (pl : WritePlace) (glob : Bool)
    (active : Set (Fin A.toProgram.agents)) (env : AgentEnv (Fin w.n) ℕ Unit)
    (c : WConfiguration A w) (v : Fin w.n) : ℕ :=
  let records := roundRecords pl glob active env c v
  if records = 0 then env.board v else Nat.pair (env.board v) (Encodable.encode records) + 1

/-- Read the previous board and the last nonempty batch. -/
def decodeBoard : ℕ → Option (ℕ × Multiset ℕ)
  | 0 => none
  | n + 1 => (Encodable.decode (Nat.unpair n).2).map (fun ms => ((Nat.unpair n).1, ms))

theorem boardStep_decode {A : WProgram} {w : GraphAgentInstance} {pl glob active env c v}
    (h : @roundRecords A w pl glob active env c v ≠ 0) :
    decodeBoard (boardStep pl glob active env c v) =
      some (env.board v, roundRecords pl glob active env c v) := by
  simp [boardStep, h, decodeBoard, Nat.unpair_pair, Encodable.encodek]

theorem boardStep_of_no_writer {A : WProgram} {w : GraphAgentInstance} {pl glob active env c}
    (h : ∀ i, @writeAt A w pl glob active env c i = none) :
    boardStep pl glob active env c = env.board := by
  funext v
  simp [boardStep, roundRecords, h]

theorem boardStep_arrival_stay {A : WProgram} {w : GraphAgentInstance} {glob active env c i}
    (h : (A.toProgram.computeFixed w.D (c i).2 (@writeView A w glob env c i)).2.2 = .stay) :
    writeAt .arrival glob active env c i = none := by
  classical
  by_cases hi : i ∈ active
  · simp only [writeAt, ite_eq_left hi, h]
    cases A.write w.D (c i).2 (writeView glob env c i) <;> rfl
  · simp only [writeAt, ite_eq_right hi]

theorem roundRecords_origin_single {A : WProgram} {w : GraphAgentInstance} {glob env c i r}
    (hact : (A.toProgram.computeFixed w.D (c i).2 (@writeView A w glob env c i)).2.2 ≠
      .terminate)
    (hwrite : A.write w.D (c i).2 (writeView glob env c i) = some r) :
    roundRecords .origin glob {i} env c (c i).1.1 = {r} := by
  classical
  have inactive (j : Fin A.toProgram.agents) (hj : j ≠ i) :
      writeAt .origin glob {i} env c j = none := by simp [writeAt, hj]
  have active : writeAt .origin glob {i} env c i = some ((c i).1.1, r) := by
    simp only [writeAt, Set.mem_singleton_iff, ↓reduceIte, hwrite]
    change (if (A.toProgram.computeFixed w.D (c i).2 (writeView glob env c i)).2.2 = .terminate
      then none else some ((c i).1.1, r)) = _
    rw [ite_eq_right hact]
  unfold roundRecords
  rw [Finset.sum_eq_single i]
  · simp [active]; rfl
  · intro j _ hj
    simp [inactive j hj]
  · simp

theorem boardStep_origin_single {A : WProgram} {w : GraphAgentInstance} {glob env c i r}
    (hact : (A.toProgram.computeFixed w.D (c i).2 (@writeView A w glob env c i)).2.2 ≠
      .terminate)
    (hwrite : A.write w.D (c i).2 (writeView glob env c i) = some r) :
    boardStep .origin glob {i} env c (c i).1.1 =
      Nat.pair (env.board (c i).1.1) (Encodable.encode ({r} : Multiset ℕ)) + 1 := by
  simp [boardStep, roundRecords_origin_single hact hwrite]

/-- The initial board is empty and all later boards come from the preceding round. -/
def BoardFollows {A : WProgram} {w : GraphAgentInstance} (pl : WritePlace) (glob : Bool)
    (e : WExecution A w) : Prop :=
  (e.adv 0).board = 0 ∧
  ∀ t, (e.adv (t + 1)).board = boardStep pl glob (e.sched t) (e.adv t) (e.conf t)

private theorem silent_writeAt {A : WProgram} {w : GraphAgentInstance} {pl glob active env c i}
    (h : ∀ D s snap, A.write D s snap = none) :
    @writeAt A w pl glob active env c i = none := by
  classical
  by_cases hi : i ∈ active
  · simp only [writeAt, ite_eq_left hi]
    rw [h w.D (c i).2 (writeView glob env c i)]
    rfl
  · simp only [writeAt, ite_eq_right hi]

/-- The other admission conditions are those of `Parts.execOk`, with its old
node-memory guard disabled and replaced by the persistent board. -/
def execOk (pl : WritePlace) (axes : GraphAgentAxes) (X : Parts)
    {A : WProgram} {w : GraphAgentInstance} (h : A.toProgram.agents = w.team)
    (e : WExecution A w) : Prop :=
  ({X with nodeMemory := ⟨False⟩} : Parts).execOk axes w h e ∧
    BoardFollows pl X.communication.glob e

/-- The silent whiteboard restriction is exactly the old board-free admission
predicate. The timing predicate is supplied separately in both builders. -/
theorem execOk_eq_of_not_writable (pl : WritePlace) (axes : GraphAgentAxes) (X : Parts)
    {A : WProgram} {w : GraphAgentInstance} (h : A.toProgram.agents = w.team)
    (e : WExecution A w) (hnone : X.nodeMemory.isNone)
    (hsilent : ∀ D s snap, A.write D s snap = none) :
    execOk pl axes X h e ↔ X.execOk axes w h e := by
  have hstep (t : ℕ) : boardStep pl X.communication.glob (e.sched t) (e.adv t) (e.conf t) =
      (e.adv t).board :=
    boardStep_of_no_writer (fun _ => silent_writeAt hsilent)
  have hboard : BoardFollows pl X.communication.glob e ↔ ∀ t v, (e.adv t).board v = 0 := by
    simp only [BoardFollows, hstep]
    constructor
    · rintro ⟨hz, hs⟩ t
      have ht : (e.adv t).board = 0 := by
        induction t with
        | zero => exact hz
        | succ t ih => exact (hs t).trans ih
      intro v
      exact congrFun ht v
    · intro hz
      have hall (t : ℕ) : (e.adv t).board = 0 := funext (hz t)
      exact ⟨hall 0, fun t => (hall (t + 1)).trans (hall t).symm⟩
  simp only [execOk, Parts.execOk, false_implies, true_and, hnone, true_implies, hboard]
  constructor
  · rintro ⟨⟨hF, hS, hG⟩, hB⟩
    exact ⟨hF, hB, hS, hG⟩
  · rintro ⟨hF, hB, hS, hG⟩
    exact ⟨⟨hF, hS, hG⟩, hB⟩

/-- The action robot `i` computes in round `t`, from the view of its board write. -/
def actionAt {A : WProgram} {w : GraphAgentInstance} (glob : Bool) (e : WExecution A w)
    (t : ℕ) (i : Fin A.toProgram.agents) : AgentAct (Fin w.D) :=
  (A.toProgram.computeFixed w.D (e.conf t i).2 (writeView glob (e.adv t) (e.conf t) i)).2.2

/-- Robot `i`, if granted in round `t`, traverses an edge: it leaves by a port of its node
(Cosson2025Asynchronous §3.1 p. 7, step S4). -/
def MovesAt {A : WProgram} {w : GraphAgentInstance} (glob : Bool) (e : WExecution A w)
    (t : ℕ) (i : Fin A.toProgram.agents) : Prop :=
  ∃ p : Fin w.D, actionAt glob e t i = .leave p ∧ p.val < w.G.degree (e.conf t i).1.1

/-- The edge traversals made in the first `r` rounds: the active robots whose action is a
traversal. Stays and terminations are not charged. -/
def movesBefore {A : WProgram} {w : GraphAgentInstance} (glob : Bool) (e : WExecution A w)
    (r : ℕ) : ℕ := by
  classical
  exact ∑ s ∈ Finset.range r, ∑ i : Fin A.toProgram.agents,
    if i ∈ e.sched s ∧ MovesAt glob e s i then 1 else 0

/-- The timing reading. In the Cosson branch one robot is granted per round, with no
fairness, and it is a robot that traverses an edge whenever one exists (S4,
Cosson2025Asynchronous §3.1 p. 7). The other branch is the timing meaning of the parts. -/
def scheduleOk (oneAtATime : Bool) (X : Parts) {A : WProgram} {w : GraphAgentInstance}
    (e : WExecution A w) : Prop :=
  if oneAtATime then
    ∀ t, ∃ i, e.sched t = {i} ∧
      (MovesAt X.communication.glob e t i ∨ ∀ j, ¬ MovesAt X.communication.glob e t j)
  else X.timing.predicate (X.schedule e)

/-- Initial data and every run constraint used by the goal and the time measure. -/
def AdmittedRun (pl : WritePlace) (oneAtATime : Bool) (axes : GraphAgentAxes) (X : Parts)
    {A : WProgram} {w : GraphAgentInstance} (h : A.toProgram.agents = w.team)
    (e : WExecution A w) : Prop :=
  scheduleOk oneAtATime X e ∧ e.conf 0 = X.initialConf w A.toProgram h ∧ execOk pl axes X h e

/-- Control states and register values measured on the same writable runs as the goal. -/
def usedMemory (pl : WritePlace) (oneAtATime : Bool) (axes : GraphAgentAxes) (X : Parts)
    (w : GraphAgentInstance) (A : WProgram) :
    Finset (Fin A.toProgram.states × Fin A.toProgram.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (h : A.toProgram.agents = w.team) (e : WExecution A w) (t : ℕ) (i : Fin A.toProgram.agents),
      AdmittedRun pl oneAtATime axes X h e ∧ X.memoryHorizon e t ∧
        ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

def usedRegs (pl : WritePlace) (oneAtATime : Bool) (axes : GraphAgentAxes) (X : Parts)
    (w : GraphAgentInstance) (A : WProgram) : Set A.toProgram.Reg :=
  {r | ∃ (h : A.toProgram.agents = w.team) (e : WExecution A w) (t : ℕ) (i : Fin A.toProgram.agents),
    AdmittedRun pl oneAtATime axes X h e ∧
      (∀ s < t, cond X.communication.glob ((e.viewAs true).FollowsStep s i) (e.FollowsStep s i)) ∧
      X.memoryHorizon e t ∧ (e.conf t i).1.2.reg = r}

def Task (pl : WritePlace) (oneAtATime : Bool) (axes : GraphAgentAxes) (X : Parts)
    (A : WAlgorithm) (w : GraphAgentInstance) : Prop :=
  A.program.toProgram.agents = w.team ∧
    ((X.communication.isNone → A.program.Silent) ∧
      BddAbove (A.program.toProgram.regBits '' usedRegs pl oneAtATime axes X w A.program)) ∧
    (X.goal.isExploration → w.team = 1) ∧ (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : A.program.toProgram.agents = w.team) (e : WExecution A.program w),
      AdmittedRun pl oneAtATime axes X h e → X.read A.toAlgorithm w e

/-- Uniform time. In the sequential reading the goal holds after at most `t` edge
traversals (`movesBefore`): stays and terminations are not charged. The other branch
retains the engine's round or epoch bound. -/
def TimeBound (pl : WritePlace) (oneAtATime : Bool) (axes : GraphAgentAxes)
    (epochs : Bool) (X : Parts) (A : WAlgorithm) (w : GraphAgentInstance)
    (h : A.program.toProgram.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : WExecution A.program w), AdmittedRun pl oneAtATime axes X h e →
    if oneAtATime then
      ∃ r, X.holdsAt (a := A.toAlgorithm) e r ∧ movesBefore X.communication.glob e r ≤ t
    else if epochs && ! X.goal.live then
      ∀ r, EpochsBy e.sched t r → ∃ r' ≤ r, X.holdsAt (a := A.toAlgorithm) e r'
    else ∃ r ≤ execDelay e + t, X.holdsAt (a := A.toAlgorithm) e r

/-- The writable builder. The bits count the same control and register storage as
`compose`, with the writable admission predicate determining the reachable storage. -/
def composeWhiteboard (pl : WritePlace) (oneAtATime : Bool) (axes : GraphAgentAxes)
    (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) : Model where
  assumptions := axesToAssumptions axes goal
  World := GraphAgentInstance
  Algo := { A : WAlgorithm // X.communication.isNone → A.program.Silent }
  goal A w := Task pl oneAtATime axes X A.1 w
  Solves A w := Task pl oneAtATime axes X A.1 w
  team w := w.team
  size w := instanceSize w
  edges w := instanceEdges w
  degree w := w.D
  diameter w := graphDiameter w.H
  agents A := A.1.program.toProgram.agents
  teamAt _ w := w.team
  colours A := A.1.program.toProgram.dataStates
  bits A w := X.knowledge.control (programBits A.1.program.toProgram)
    (usedMemory pl oneAtATime axes X w A.1.program).card +
      sSup (A.1.program.toProgram.regBits '' usedRegs pl oneAtATime axes X w A.1.program)
  time A w := leastTime (a := A.1.toAlgorithm) (TimeBound pl oneAtATime axes epochs X A.1 w)
  admits A w := w.team = A.1.program.toProgram.agents ∧ X.instanceOk axes w
  timeBounded A w := ∃ h, ∃ t, TimeBound pl oneAtATime axes epochs X A.1 w h t

theorem composeWhiteboard_assumptions (pl : WritePlace) (oneAtATime : Bool)
    (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    (composeWhiteboard pl oneAtATime axes goal epochs X).assumptions =
      axesToAssumptions axes goal := rfl

/-- An index-free program for the team supplied by the instance. -/
structure WUniformProgram where
  toUniform : GraphUniformProgram
  write : ∀ D, Fin toUniform.states →
    GraphUniformView (toUniform.Mem D) (Fin D) ℕ ℕ → Option ℕ

def WUniformProgram.Silent (U : WUniformProgram) : Prop :=
  U.toUniform.Silent ∧ ∀ D s v, U.write D s v = U.write D s {v with others := 0}

def WUniformProgram.run (U : WUniformProgram) (k : ℕ) : WAlgorithm where
  program := ⟨U.toUniform.runProgram k, fun D s v => U.write D s (collapseView v)⟩
  output := (U.toUniform.runAlgorithm k).output

theorem WUniformProgram.run_silent {U : WUniformProgram} (h : U.Silent) (k : ℕ) :
    (U.run k).program.Silent := by
  refine ⟨runProgram_silent (g := True) U.toUniform (fun _ => h.1) k trivial, ?_⟩
  intro D s v
  dsimp [WUniformProgram.run, GraphUniformProgram.runProgram] at s v
  change U.write D s (collapseView v) = U.write D s (collapseView (forgetOthers v))
  rw [collapseView_forgetOthers]
  exact h.2 D s (collapseView v)

/-- The team-input builder keeps the program uniform across all admitted team sizes. -/
def composeWhiteboardU (pl : WritePlace) (oneAtATime : Bool) (axes : GraphAgentAxes)
    (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) : Model :=
  (composeWhiteboard pl oneAtATime axes goal epochs X).teamFromInstance
    { U : WUniformProgram // X.communication.isNone → U.Silent }
    (MobilityMatters.Formalization.Knowledge.nothing _)
    (fun U _ k => ⟨U.1.run k, fun h => WUniformProgram.run_silent (U.2 h) k⟩)

theorem composeWhiteboardU_assumptions (pl : WritePlace) (oneAtATime : Bool)
    (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    (composeWhiteboardU pl oneAtATime axes goal epochs X).assumptions =
      axesToAssumptions axes goal := rfl


end

end MobilityMatters.Assemble.GraphAgents.WritableBoard
