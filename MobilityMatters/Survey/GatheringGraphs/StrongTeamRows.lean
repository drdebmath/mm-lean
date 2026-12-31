module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
public import MobilityMatters.Assemble.GraphAgents.Advice
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary

@[expose] public section

/-!
# Polynomial-time Byzantine gathering with a strong team: [Bouchard2022Polynomial], Theorem 4.1

Hub task #7124, statements and non-vacuity (contract approved 25 Dec 2026). **The theorem is not proved
here**; `StrongTeam/Row.lean` proves it (hub task #7168), by our repaired version of GATHER, not by the
printed algorithm. The generated row
`obligation_Bouchard2022Polynomial_byzantine_2` was false until 25 Dec 2026 (#6086: it
admitted a single good agent and gave no advice); this did not contradict the source. This file
states the theorem over a model that can carry it, and the row is now bound to it
(`RowsByzantineTeam.bouchard2022_at_model_iff`).

**The source** (pages of `Bouchard2022Polynomial.pdf`).
* Theorem 4.1, p. 34: "Assuming that GK = ⌈log log n⌉, Algorithm GATHER solves f-Byzantine gathering with
  every strong team in all graph of size at most n, and has a time complexity that is polynomial in n
  and |l_min|."
* `n` is an upper bound on the number of nodes, "several agents may initially share the same node and the
  size of the team may be larger than n" (p. 2).
* A dormant agent is woken by the adversary or as soon as a non-dormant agent is at its starting node; if
  the adversary wakes one dormant agent of a node, all dormant agents of that node wake (p. 3).
* The advice `GK` is given at the start by an oracle that knows the instance, and is the same for all
  agents; its size is the length of its binary representation (p. 4). Here it is the number
  `⌈log log n⌉`, coded with `O(log log log n)` bits (p. 24).
* The time counts the rounds from the start of the earliest good agent until the task is done (p. 4).
* A strong team has at least `5f^2 + 6f + 2` good agents; `|l_min|` is the length of the smallest label of
  a **good** agent (p. 6).
* "The agents do not know f" (p. 26): one algorithm serves every `f`.

**The size of the model is the bound, not the number of nodes.** An instance of `model_strongTeam` is a
triple (graph with its team, `N`, `f`), and `model_strongTeam.size` is `N`, with at most `N` nodes in the
graph. So "polynomial in the size" means polynomial in `N`, as in the source ("graphs of size at most n").

**Why a new model.** The accepted families `FsUW` and `FsKW` admit distinct starts only, wake co-located
dormant agents in round `0` if starts are shared, and their claims give one algorithm for each `f`. With
distinct starts the team is at most the number of nodes, so `N` alone bounds `f`.
`model_strongTeam` changes the starts, the wake condition and the place of `f`; the other axes and the
goal are those of `FsUW`.

| source | Lean name | status |
|---|---|---|
| Thm 4.1, p. 34 | `bouchard41` | PROVED in `StrongTeam/Row.lean`, by our repaired program; weaker than the source by D1 and D2 |
| Thm 4.1, p. 34, with the simultaneous stop (D1 repaired) | `bouchard41Strict` | PROVED in `StrongTeam/Row.lean`, by our repaired program; weaker than the source by D2 |
| `GK = ⌈log log n⌉`, p. 24 | `gk`, `gkOracle` | DEFINED |
| strong team, p. 6 | `StrongTeam`, `strongSize` | DEFINED |
| the length of `l_min`, p. 6 | `goodMinLen` | DEFINED |
| Thm 5.1, p. 36: no polynomial-time algorithm for all `f` with advice of size `o(log log log n)` | none | NOT STATED |

| checked here | Lean name | status |
|---|---|---|
| the assumptions are those of the variant | `model_strongTeam_assumptions` | PROVED |
| with distinct starts the wake runs are those of the accepted families | `teamWakeRun_iff` | PROVED |
| the advice is one string for each `N` | `gkOracle_congr` | PROVED |
| the advice has at most `⌈log log log N⌉ + 1` bits | `gkOracle_length` | PROVED |
| `N ≤ 2 ^ 2 ^ GK`, the bound the programs compute (p. 24) | `le_of_gk` | PROVED |
| strict implies plain | `bouchard41_of_strict` | PROVED |
| for every `f` and every large `N`, an admitted strong team, for every algorithm | `strongTeam_inhabited` | PROVED |
| for every `f`, an admitted strong team with two agents on one start | `strongTeam_shared_start` | PROVED |
| for every `f`, an admitted strong team with more agents than nodes | `strongTeam_more_agents_than_nodes` | PROVED |
| `FsKW` admits neither kind of instance | `FsKW_start_injective`, `FsKW_team_le` | PROVED |
| a program that solves a strong team (all agents on one node), strictly and in time `0`, for every `f` | `declare_solves_home`, `declare_stops_home` | PROVED |
| the same program fails with `k ≥ 2` good agents on distinct nodes | `declare_fails_disp` | PROVED |
| the strict claim gives the strict claim over `FsKW`, with one polynomial for all `f` | `strictClaimOn_FsKW` | PROVED (an implication: its premise is proved in `StrongTeam/Row.lean`) |

**Deviations.**
* **D1, the goal** (V1 of `FaultBudgetRows`). The plain goal does not ask that the common declaration is
  the first one: weaker. `bouchard41Strict` asks it.
* **D2, ports.** The programs know the port bound `D` and see the arrival port of every incident edge:
  weaker.
* **D3, memory** (V2 of `FaultBudgetRows`). The register of an agent has to be bounded over all runs of the
  instance: stronger.
* **D4, labels and faults.** Label `0` is admitted, and at most `f` agents are Byzantine instead of exactly
  `f`: stronger.
* **D5, polynomial.** "Polynomial in `n` and `|l_min|`" is read as `c * (N + |l_min| + 1) ^ d`, with `c`, `d`
  and the programs fixed before `f`, `N` and the graph.
-/

namespace MobilityMatters.Survey.GatheringGraphs.StrongTeamRows

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows

/-! ## Wake-up with shared starts -/

section wake
variable {p : GraphAgentProgram} {w : GraphAgentInstance}

/-- `i` is active in round `t` if another agent `j` is on its node that came from another start, or
that was awake or has moved by round `t`. Dormant agents with one start do not wake each other. -/
def WokenByNonDormant (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : Prop :=
  ∀ t i j, i ≠ j → agentPosition e t j = agentPosition e t i →
    (agentPosition e 0 j ≠ agentPosition e 0 i ∨
      ∃ s ≤ t, j ∈ e.sched s ∨ agentPosition e s j ≠ agentPosition e 0 j) → i ∈ e.sched t

/-- The wake runs of the source (p. 3): an awake agent stays awake, a non-dormant agent wakes the dormant
agents of its node, and some good agent wakes up. -/
def TeamWakeRun (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : Prop :=
  IsWakeSchedule e.sched ∧ WokenByNonDormant e ∧ GoodWoken e

/-- A wake run of the accepted families is a wake run here. -/
theorem teamWakeRun_of_wakeRun {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (h : WakeRun e) : TeamWakeRun e :=
  ⟨h.1, fun t i j hij hp _ => h.2.1 t i j hij hp, h.2.2⟩

/-- With distinct starts the wake runs are those of the accepted families. -/
theorem teamWakeRun_iff (X : Parts) (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (h0 : e.conf 0 = X.initialConf w p h) (hd : Function.Injective w.start) :
    TeamWakeRun e ↔ WakeRun e :=
  ⟨fun H => ⟨H.1, fun t i j hij hp =>
      H.2.1 t i j hij hp (Or.inl (not_colocated_zero X h e h0 hd hij)), H.2.2⟩,
    teamWakeRun_of_wakeRun⟩

end wake

/-! ## The model -/

/-- The axes of `FsUW` with arbitrary starts. -/
def axes_team (f : ℕ) : GraphAgentAxes := { axes_strongU f with initial := .arbitrary }

/-- The parts of `FsUW` with arbitrary starts: agents may share a node. -/
noncomputable def parts_team : Parts :=
  { parts_strongU with
    initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning }

/-- The admitted runs with budget `f`. -/
def TeamRun (f : ℕ) {p : GraphAgentProgram} {w : GraphAgentInstance} (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : Prop :=
  TeamWakeRun e ∧ e.conf 0 = parts_team.initialConf w p h ∧ parts_team.execOk (axes_team f) w h e

/-- The register contents of the agents that follow the program, over all admitted runs. -/
def teamRegs (f : ℕ) (w : GraphAgentInstance) (p : GraphAgentProgram) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      TeamRun f h e ∧ (∀ s < t, e.FollowsStep s i) ∧ (e.conf t i).1.2.reg = r}

/-- The memory contents of the agents over all admitted runs. -/
noncomputable def teamMemory (f : ℕ) (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x => ∃ (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (t : ℕ) (i : Fin p.agents),
      TeamRun f h e ∧ ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- The goal holds at most `t` rounds after the first wake-up of a good agent, in every admitted run. -/
def TeamTimeBound (f : ℕ) (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ e : GraphAgentExecution a w, TeamRun f h e → ∃ r ≤ firstGoodWake e + t, parts_team.holdsAt e r

/-- What the model reads: the goal, the memory and the time over the admitted runs with budget `f`. -/
noncomputable def readingsTeam (f : ℕ) : Readings where
  admissible p := parts_team.communication.isNone → p.Silent
  instanceOk w := parts_team.instanceOk (axes_team f) w
  task a w := a.program.agents = w.team ∧ BddAbove (a.program.regBits '' teamRegs f w a.program) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w), TeamRun f h e →
      parts_team.read a w e
  bits w p := parts_team.knowledge.control (programBits p) (teamMemory f w p).card +
    sSup (p.regBits '' teamRegs f w p)
  time a w := leastTime (TeamTimeBound f a w)
  timeBounded a w := ∃ h : a.program.agents = w.team, ∃ t, TeamTimeBound f a w h t

/-- The model for a fixed budget `f`, without the bound `N`. -/
noncomputable def model_team (f : ℕ) : Model :=
  modelOfU (axes_team f) familyGoal (readingsTeam f) parts_team.uniformAdmissible
    (fun u k hu => runProgram_silent u hu k)

/-- An instance: the graph with its team, the bound `N` on the number of nodes, the budget `f`. -/
abbrev TeamInstance := GraphAgentInstance × ℕ × ℕ

/-- The uniform programs. They are told neither `f` nor `N`. -/
abbrev TeamProgram := { u : GraphUniformProgram // parts_team.uniformAdmissible u }

/-- The model of Theorem 4.1. Its size is the bound `N`, **not** the number of nodes, which is at most `N`.
The budget `f` belongs to the instance, so one algorithm has to serve every `f`. -/
noncomputable def model_strongTeam : Model where
  assumptions := (model_team 0).assumptions
  World := TeamInstance
  Algo := TeamProgram
  goal u w := (model_team w.2.2).goal u w.1
  Solves u w := (model_team w.2.2).Solves u w.1
  team w := w.1.team
  size w := w.2.1
  edges w := instanceEdges w.1
  degree w := w.1.D
  agents u := (model_team 0).agents u
  colours u := (model_team 0).colours u
  bits u w := (model_team w.2.2).bits u w.1
  time u w := (model_team w.2.2).time u w.1
  cost u w := (model_team w.2.2).cost u w.1
  admits u w := instanceSize w.1 ≤ w.2.1 ∧ (model_team w.2.2).admits u w.1
  timeBounded u w := (model_team w.2.2).timeBounded u w.1
  teamAt _ w := w.1.team
  coloursAt u w := (model_team w.2.2).coloursAt u w.1
  diameter w := (model_team w.2.2).diameter w.1

/-- The assumptions are those of the variant `byzantine`, for every budget. -/
theorem model_strongTeam_assumptions (f : ℕ) :
    model_strongTeam.assumptions = Claims.gathering_graphs.assumptions_byzantine ∧
      (model_team f).assumptions = Claims.gathering_graphs.assumptions_byzantine := ⟨rfl, rfl⟩

/-! ## The advice -/

/-- `GK = ⌈log log n⌉` (p. 24). -/
def gk (N : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 N)

/-- The oracle of Theorem 4.1: the number `GK` in binary. -/
def gkOracle (w : TeamInstance) : List Bool := Nat.bits (gk w.2.1)

/-- The advice is one string for each bound `N`: it depends neither on the graph nor on `f`. -/
theorem gkOracle_congr {w w' : TeamInstance} (h : w.2.1 = w'.2.1) : gkOracle w = gkOracle w' := by
  unfold gkOracle; rw [h]

/-- The agents can compute the upper bound `2 ^ 2 ^ GK` on the size (p. 24). -/
theorem le_of_gk (N : ℕ) : N ≤ 2 ^ 2 ^ gk N :=
  (Nat.le_pow_clog one_lt_two N).trans
    (Nat.pow_le_pow_right two_pos (Nat.le_pow_clog one_lt_two _))

/-- The advice has `O(log log log N)` bits (p. 24). -/
theorem gkOracle_length (w : TeamInstance) :
    (gkOracle w).length ≤ Nat.clog 2 (Nat.clog 2 (Nat.clog 2 w.2.1)) + 1 := by
  unfold gkOracle
  rw [Nat.size_eq_bits_len, Nat.size_le]
  exact (Nat.le_pow_clog one_lt_two (gk w.2.1)).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))

/-! ## The statements -/

/-- A strong team: at least `5f^2 + 6f + 2` good agents and at most `f` others. -/
def StrongTeam (w : TeamInstance) : Prop :=
  5 * w.2.2 ^ 2 + 6 * w.2.2 + 2 ≤ w.1.goodCount ∧ w.1.team ≤ w.1.goodCount + w.2.2

/-- `|l_min|`: the length of the smallest label of a good agent. -/
noncomputable def goodMinLen (w : GraphAgentInstance) : ℕ :=
  Nat.size (sInf {l | ∃ i : Fin w.team, i.val < w.goodCount ∧ w.labels i = l})

/-- The polynomial time bound in `N` and `|l_min|`. -/
noncomputable def time41 (c d : ℕ) (w : TeamInstance) : ℕ := c * (w.2.1 + goodMinLen w.1 + 1) ^ d

/-- One advised algorithm with the oracle `g` solves every admitted instance of the class `P` in time
`T`, and there is such an instance. -/
def AdvisedClaimOn (M : Model) (g : M.World → List Bool) (P : M.World → Prop) (T : M.World → ℕ) : Prop :=
  ∃ a : AdvisedAlgo M, a.oracle = g ∧ (∃ w, M.admits (a.run w) w ∧ P w) ∧
    ∀ w, M.admits (a.run w) w → P w →
      M.Solves (a.run w) w ∧ M.timeBounded (a.run w) w ∧ M.time (a.run w) w ≤ T w

/-- **[Bouchard2022Polynomial], Theorem 4.1 (p. 34)**. Proved in `StrongTeam/Row.lean`; weaker than the
source by D1 and D2. -/
def bouchard41 : Prop := ∃ c d, AdvisedClaimOn model_strongTeam gkOracle StrongTeam (time41 c d)

/-- The common stop at most `t` rounds after the first wake-up of a good agent, in every run. -/
def TeamStopWithin (u : TeamProgram) (w : TeamInstance) (t : ℕ) : Prop :=
  ∀ (h : (u.1.runAlgorithm w.1.team).program.agents = w.1.team)
    (e : GraphAgentExecution (u.1.runAlgorithm w.1.team) w.1), TeamRun w.2.2 h e →
      ∃ T ≤ firstGoodWake e + t, SimultaneousStopAt e T

/-- **[Bouchard2022Polynomial], Theorem 4.1 (p. 34)** with the simultaneous stop. Proved in
`StrongTeam/Row.lean`; weaker than the source by D2. -/
def bouchard41Strict : Prop := ∃ c d, ∃ a : AdvisedAlgo model_strongTeam, a.oracle = gkOracle ∧
  (∃ w, model_strongTeam.admits (a.run w) w ∧ StrongTeam w) ∧
    ∀ w, model_strongTeam.admits (a.run w) w → StrongTeam w →
      model_strongTeam.Solves (a.run w) w ∧ TeamStopWithin (a.run w) w (time41 c d w)

/-- A common stop within `t` rounds bounds the time by `t`. -/
theorem time_of_stop {u : TeamProgram} {w : TeamInstance} {t : ℕ}
    (hs : model_strongTeam.Solves u w) (H : TeamStopWithin u w t) :
    model_strongTeam.timeBounded u w ∧ model_strongTeam.time u w ≤ t := by
  have hag : (u.1.runAlgorithm w.1.team).program.agents = w.1.team := hs.1
  have hb : TeamTimeBound w.2.2 (u.1.runAlgorithm w.1.team) w.1 hag t := fun e he =>
    let ⟨T, hle, hT⟩ := H hag e he
    ⟨T, hle, holdsAt_weakU e T hT⟩
  exact ⟨⟨hag, t, hb⟩, leastTime_le hag t hb⟩

/-- The strict claim implies the plain one. -/
theorem bouchard41_of_strict (h : bouchard41Strict) : bouchard41 := by
  obtain ⟨c, d, a, ho, hin, hs⟩ := h
  exact ⟨c, d, a, ho, hin, fun w hw hc =>
    ⟨(hs w hw hc).1, time_of_stop (hs w hw hc).1 (hs w hw hc).2⟩⟩

/-! ## Inhabited; a solver and a failing program -/

/-- `ringDisp k` with all agents on node `0`. -/
def ringHome (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance :=
  { ringDisp k hk with start := fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (k + 3)) }

/-- The size of a strong team. -/
def strongSize (f : ℕ) : ℕ := 5 * f ^ 2 + 6 * f + 2

/-- A strong team is not empty. -/
theorem one_le_strongSize (f : ℕ) : 1 ≤ strongSize f := by unfold strongSize; omega

/-- Every algorithm admits the ring with `k` agents, on one node or on distinct nodes. -/
theorem admits_of (u : TeamProgram) (f k N : ℕ) (hk : 1 ≤ k) (hN : k + 3 ≤ N) :
    model_strongTeam.admits u (ringHome k hk, N, f) ∧
      model_strongTeam.admits u (ringDisp k hk, N, f) := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := ringDisp_ok_strong f k hk
  exact ⟨⟨hN, (Nat.max_eq_right hk).symm, h1, h2, h3, h4, trivial, h6⟩,
    ⟨hN, (Nat.max_eq_right hk).symm, h1, h2, h3, h4, trivial, h6⟩⟩

/-- For every budget and every bound that is large enough, every algorithm admits a strong team. -/
theorem strongTeam_inhabited (u : TeamProgram) (f N : ℕ) (hN : strongSize f + 3 ≤ N) :
    ∃ w : TeamInstance, w.2 = (N, f) ∧ model_strongTeam.admits u w ∧ StrongTeam w :=
  ⟨(ringHome _ (one_le_strongSize f), N, f), rfl, (admits_of u f _ N _ hN).1,
    le_rfl, Nat.le_add_right _ _⟩

/-- For every budget, some admitted strong team has two agents on one start. -/
theorem strongTeam_shared_start (u : TeamProgram) (f N : ℕ) (hN : strongSize f + 3 ≤ N) :
    ∃ w : TeamInstance, w.2 = (N, f) ∧ model_strongTeam.admits u w ∧ StrongTeam w ∧
      ∃ i j, i ≠ j ∧ w.1.start i = w.1.start j :=
  have h2 : 2 ≤ strongSize f := by unfold strongSize; omega
  ⟨(ringHome _ (one_le_strongSize f), N, f), rfl, (admits_of u f _ N _ hN).1,
    ⟨le_rfl, Nat.le_add_right _ _⟩, (⟨0, by omega⟩ : Fin (strongSize f)),
    (⟨1, by omega⟩ : Fin (strongSize f)), fun h => absurd (congrArg Fin.val h) Nat.zero_ne_one, rfl⟩

/-- The ring with four nodes and `k` good agents, all on node `0`, with labels `0, …, k - 1`. -/
def ringCrowd (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance :=
  { ringDisp 1 le_rfl with
    team := k
    hteam := hk
    start := fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (1 + 3))
    labels := fun i => i.val
    goodCount := k
    hgoodCount := le_rfl }

/-- Every algorithm admits the crowded ring, for every budget and every bound `N ≥ 4`. -/
theorem admits_crowd (u : TeamProgram) (f k N : ℕ) (hk : 1 ≤ k) (hN : 4 ≤ N) :
    model_strongTeam.admits u (ringCrowd k hk, N, f) := by
  have hconn : (SimpleGraph.cycleGraph (1 + 3)).Connected :=
    SimpleGraph.cycleGraph_connected (n := 1 + 2)
  refine ⟨hN, (Nat.max_eq_right hk).symm, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_, ?_,
    ComposeFacts.countable_ok _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · intro a b hab; exact Fin.val_injective hab
  · intro i; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  · exact ⟨hk, le_rfl, fun h => by cases h⟩
  · exact hconn
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · exact hk

/-- For every budget and every bound `N ≥ 4`, some admitted strong team has more agents than the graph
has nodes. -/
theorem strongTeam_more_agents_than_nodes (u : TeamProgram) (f N : ℕ) (hN : 4 ≤ N) :
    ∃ w : TeamInstance, w.2 = (N, f) ∧ model_strongTeam.admits u w ∧ StrongTeam w ∧
      instanceSize w.1 < w.1.team :=
  have h2 : 2 ≤ strongSize f := by unfold strongSize; omega
  ⟨(ringCrowd (strongSize f + 3) (by omega), N, f), rfl, admits_crowd u f _ N _ hN,
    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    show 1 + 3 < strongSize f + 3 by omega⟩

/-- The program that declares in every round and never moves. -/
noncomputable def declareT : TeamProgram := declareU parts_team

/-- Good agents follow the program in every round. -/
theorem teamRun_follows {f : ℕ} {p : GraphAgentProgram} {w : GraphAgentInstance}
    {h : p.agents = w.team} {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (R : TeamRun f h e) : ∀ i ∈ goodTeamOf (p := p) (w := w), ∀ t, e.FollowsStep t i := by
  obtain ⟨-, -, ⟨F, -, hF, hg, -⟩, -⟩ := R
  exact fun i hi t => hF t i fun hiF => hg i hiF hi

/-- The program that declares at once stops strictly, in time `0`, when all agents start together. -/
theorem declare_stops_home (f k N : ℕ) (hk : 1 ≤ k) :
    TeamStopWithin declareT (ringHome k hk, N, f) 0 := by
  classical
  intro h e R
  have hfol := teamRun_follows R
  obtain ⟨⟨-, hv, hgw⟩, h0, -⟩ := R
  have hfg : firstGoodWake e = Nat.find hgw := by
    unfold firstGoodWake; rw [dite_eq_left hgw]
  have hp0 : ∀ i, agentPosition e 0 i = (⟨0, Nat.succ_pos _⟩ : Fin (k + 3)) := fun i => by
    unfold agentPosition; rw [h0]; rfl
  have hp : ∀ i ∈ goodTeamOf (p := (declareProgram.runAlgorithm k).program) (w := ringHome k hk),
      ∀ t, agentPosition e t i = (⟨0, Nat.succ_pos _⟩ : Fin (k + 3)) := fun i hi t =>
    (declare_position e i (hfol i hi) t).trans (hp0 i)
  obtain ⟨j, hj, hjs⟩ := Nat.find_spec hgw
  refine ⟨Nat.find hgw, by rw [hfg, add_zero], ⟨_, fun t _ i hi => hp i hi t⟩, fun i hi => ⟨?_, rfl⟩,
    fun t ht i hi his => (Nat.find_min hgw ht ⟨i, hi, his⟩).elim⟩
  rcases eq_or_ne i j with rfl | hij
  · exact hjs
  · exact hv _ i j hij ((hp j hj _).trans (hp i hi _).symm) (Or.inr ⟨_, le_rfl, Or.inl hjs⟩)

/-- The program that declares at once solves the ring with all agents on one node; with
`k = strongSize f` this is a strong team. -/
theorem declare_solves_home (f k N : ℕ) (hk : 1 ≤ k) :
    model_strongTeam.Solves declareT (ringHome k hk, N, f) := by
  refine ⟨Nat.max_eq_right hk, ⟨0, ?_⟩, fun h e R => ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact ((declareProgram.runProgram k).regBits_of_not_usesReg rfl r).le
  · obtain ⟨T, -, ⟨v, hv⟩, hd, -⟩ := declare_stops_home f k N hk h e R
    exact ⟨T, v, hv, fun i hi => (hd i hi).2⟩

/-- The same program fails on a strong team with distinct starts. -/
theorem declare_fails_disp (f k N : ℕ) (hk : 2 ≤ k) :
    ¬ model_strongTeam.Solves declareT (ringDisp k (by omega), N, f) := by
  intro hs
  have h : (declareProgram.runAlgorithm (ringDisp k (by omega)).team).program.agents =
      (ringDisp k (by omega)).team := hs.1
  have hall := hs.2.2 h (declareRun parts_team _ h)
    ⟨teamWakeRun_of_wakeRun (wakeRun_of_FSync _ (fun _ => rfl) (show 1 ≤ k by omega)).1, rfl,
      walkingStrongByzantine_execOk_empty _ _ h _ (declareRun_follows _ _ h),
      fun _ _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  obtain ⟨T, v, hv, -⟩ := hall
  have hk' : k ≤ max 1 k := Nat.le_max_right 1 k
  have h0 := hv T le_rfl ⟨0, by show 0 < max 1 k; omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < k by omega⟩)
  have h1 := hv T le_rfl ⟨1, by show 1 < max 1 k; omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 < k by omega⟩)
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm)
  omega

/-! ## Distinct starts: the accepted family `FsKW` -/

/-- The accepted family `FsKW` admits distinct starts only. -/
theorem FsKW_start_injective {f : ℕ} {a : (FaultBudgetWakeModels.FsKW.model f).Algo}
    {w : GraphAgentInstance} {N : ℕ} (h : (FaultBudgetWakeModels.FsKW.model f).admits a (w, N)) :
    Function.Injective w.start := by
  obtain ⟨-, -, -, -, -, -, i5, -⟩ := h
  exact i5

/-- The accepted family `FsKW` has at most as many agents as nodes. -/
theorem FsKW_team_le {f : ℕ} {a : (FaultBudgetWakeModels.FsKW.model f).Algo}
    {w : GraphAgentInstance} {N : ℕ} (h : (FaultBudgetWakeModels.FsKW.model f).admits a (w, N)) :
    w.team ≤ instanceSize w := by
  simpa [instanceSize] using Fintype.card_le_of_injective _ (FsKW_start_injective h)

/-- A run of the accepted family with distinct starts is an admitted run here. -/
theorem teamRun_of_wake {f : ℕ} {p : GraphAgentProgram} {w : GraphAgentInstance}
    {h : p.agents = w.team} {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (hw : WakeRun e) (h0 : e.conf 0 = parts_strongK.initialConf w p h)
    (hok : parts_strongK.execOk (axes_strongK f) w h e) : TeamRun f h e :=
  ⟨teamWakeRun_of_wakeRun hw, h0, hok⟩

/-- The strict claim gives, for every budget, the strict claim over the accepted family with distinct
starts and the size told, with a polynomial that does not depend on the budget. -/
theorem strictClaimOn_FsKW (H : bouchard41Strict) : ∃ c d, StrictClaimOn FaultBudgetWakeModels.FsKW stopFsKW
    strongSize fun _ (w : GraphAgentInstance × ℕ) =>
      ((c * (instanceSize w.1 + goodMinLen w.1 + 1) ^ d : ℕ) : ℕ∞) := by
  obtain ⟨c, d, a, ho, -, hs⟩ := H
  refine ⟨c, d, fun f _ => ⟨⟨fun N => a.prog (Nat.bits (gk N)), fun _ => rfl⟩,
    coversEvery_FsKW f _ (one_le_strongSize f) _, ?_⟩⟩
  rintro ⟨w, N⟩ hw ⟨hg, ht, hN⟩
  have hN' : N = instanceSize w := hN
  subst hN'
  have hrun : a.run (w, instanceSize w, f) = a.prog (Nat.bits (gk (instanceSize w))) := by
    unfold AdvisedAlgo.run; rw [ho]; rfl
  obtain ⟨ha1, ha2, i1, i2, i3, i4, -, i6⟩ := hw
  have := hs (w, instanceSize w, f) ⟨le_rfl, ha2, i1, i2, i3, i4, trivial, i6⟩ ⟨hg, ht⟩
  rw [hrun] at this
  obtain ⟨⟨s1, s2, s3⟩, hst⟩ := this
  refine ⟨⟨s1, ⟨(fun h => by cases h), s2.mono (Set.image_mono ?_)⟩, (fun h => by cases h),
    (fun h => by cases h), fun h e hw h0 hok => s3 h e (teamRun_of_wake hw h0 hok)⟩,
    fun h e hw h0 hok => ?_⟩
  · rintro r ⟨h, e, t, i, hw, h0, hok, hf, -, hr⟩
    exact ⟨h, e, t, i, teamRun_of_wake hw h0 hok, hf, hr⟩
  · obtain ⟨T, hT, hS⟩ := hst h e (teamRun_of_wake hw h0 hok)
    exact ⟨T, (Nat.cast_le.2 hT).trans (le_of_eq (Nat.cast_add _ _)), hS⟩

end MobilityMatters.Survey.GatheringGraphs.StrongTeamRows
