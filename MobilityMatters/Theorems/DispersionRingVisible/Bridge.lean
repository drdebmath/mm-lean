module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Theorems.DispersionRingVisible

@[expose] public section

/-!
# The dispersion model `M_vis`, as an instance of the engine

The **bridge** between the model of the dispersion on a ring of
`MobilityMatters/Theorems/DispersionRingVisible.lean` -- the model `M_vis` of
[Molla2019Randomness], §2, whose terminated agents stay visible -- and the generic
Look-Compute-Move engine of `MobilityMatters/Common/Round.lean`.

The bridge is the system `dispSystem`, the algorithm `dispAlg` (**Straight-Settle**),
the configuration `dispConf`, the environment `dispEnv` and the round `dispRound`,
together with the lemmas that say that the round of the engine is the round of the
model (`dispRound_cases`, `dispRound_agrees` and `step_agrees_stepCfg`).

This bridge used to live in `MobilityMatters/Graphs/AgentsRound.lean`; it moved here
so that the domain layer no longer depends on a result.  The **namespace is
unchanged**: every name is still `MobilityMatters.Graphs.AgentsRound.…`.
-/

namespace MobilityMatters.Graphs.AgentsRound

open MobilityMatters.Common
open MobilityMatters.Theorems.DispersionRingVisible

-- Classical decidability is used throughout: the *Look* phase of the model has to
-- compare the nodes and the agents, and no assumption of computability is made
-- about the agents' programs.
open Classical

/-! ## The dispersion model `M_vis`, as an instance of the engine -/

variable {n : ℕ}

/-- On a ring of at least three nodes, the two ports of a node lead to two
different neighbours: the port numbering is injective, as the model of
[Molla2019Randomness], §2 requires. -/
lemma nbr_zero_ne_nbr_one (hn : 3 ≤ n) (lab : Lab n) (x : Node n) :
    nbr lab x 0 ≠ nbr lab x 1 := by
  intro h
  rw [nbr_zero, nbr_one] at h
  rcases dir_cases lab x with hdir | hdir
  · rw [hdir] at h
    have h2 : (x : Node n) + 1 = x + (-1) := by
      rw [sub_eq_add_neg] at h
      exact h
    exact (two_ne_zero hn) (two_eq_zero_of h2)
  · rw [hdir] at h
    have h2 : (x : Node n) + 1 = x + (-1) := by
      simpa only [sub_eq_add_neg, neg_neg] using h.symm
    exact (two_ne_zero hn) (two_eq_zero_of h2)

/-- The **port-labelled graph of a ring**: `n` nodes, each with the two ports `0`
and `1`; the port `p` of the node `x` leads to the neighbour `nbr lab x p`, and the
reverse port of `p` at `x` is `revPort lab x p`, the port through which `x` is
reached from that neighbour.  This is the port-labelled graph of the model of
[Molla2019Randomness], §2, in which the two ends of an edge number their ports
independently. -/
def ringPortGraph (n : ℕ) (lab : Lab n) (hn : 3 ≤ n) : PortGraph (Node n) 2 where
  degree := fun _ => 2
  degree_le := by intro v; simp
  nbr := fun x p => nbr lab x p
  nbr_inj := by
    intro x p q _ _ hpq
    fin_cases p <;> fin_cases q
    · exact absurd hpq (by decide)
    · exact nbr_zero_ne_nbr_one hn lab x
    · exact fun h => nbr_zero_ne_nbr_one hn lab x h.symm
    · exact absurd hpq (by decide)
  rev := fun x p => revPort lab x p
  rev_valid := by intro x p _; exact Fin.isLt _
  rev_spec := by intro x p _; exact revPort_spec lab x p

/-- The memory of an agent of the model of `Theorems/DispersionRingVisible.lean`, as
the memory of the engine. -/
def toMemory (s : AgentState) : AgentMemory Status (Fin 2) :=
  ⟨s.entry, s.status⟩

/-- The memory of an agent of the engine, as the memory of the model of
`Theorems/DispersionRingVisible.lean`. -/
def toState (m : AgentMemory Status (Fin 2)) : AgentState :=
  ⟨m.data, m.entry⟩

/-- The **presence bit** of the model `M_vis`: is there a **terminated** agent among
the agents co-located with the agent?  The agent reads it off the states of the
co-located agents, which the *local* communication model lets it read
([Molla2019Randomness], §2; the report `proof/dispersion-ring.md`, §3). -/
def terminatedCoLocated {ι Mem : Type*} (others : ι → Option Mem)
    (isTerm : Mem → Prop) : Prop :=
  ∃ a m, others a = some m ∧ isTerm m

/-- The **system of the dispersion model `M_vis`**: the lone agent of the model of
`Theorems/DispersionRingVisible.lean` on the ring with the port labelling `lab`.

The agent reads the port view of its node and the states of the agents co-located
with it -- the *presence bit*: an active agent can tell a terminated agent from an
empty node -- and it is told whether the Local Leader Election names it at its node,
which is how the report abstracts that election. -/
noncomputable def dispSystem (n : ℕ) (lab : Lab n) (hn : 3 ≤ n) : Common.System (Fin 1) :=
  @agentSystem (Node n) 2 (Fin 1) Status Unit Prop (Node n → Option (Fin 1))
    (ringPortGraph n lab hn)
    (fun (extra : Node n → Option (Fin 1))
        (c : Fin 1 → Node n × AgentMemory Status (Fin 2)) (i : Fin 1) =>
      extra (c i).1 = some i)

/-- The action of an **active** agent of the dispersion model that moves on: it
leaves by the exit port -- the port `0` if it has not moved yet, the other port
otherwise -- and records the port through which it enters its new node (step 3 of
**Straight-Settle**). -/
noncomputable def straightSettleMove
    (snap : AgentSnap (Fin 1) (AgentMemory Status (Fin 2)) (Fin 2) Unit Prop) :
    Unit × AgentMemory Status (Fin 2) × AgentAct (Fin 2) :=
  ((), ⟨some (snap.arrival (exitPort snap.own.entry)), .active⟩,
   .leave (exitPort snap.own.entry))

/-- What the lone agent of the dispersion model does in a round, given the view it
sees: **Straight-Settle** of [Molla2019Randomness], §2.

* an agent that has **terminated** stays where it is;
* an active agent at a node that holds a terminated agent does not terminate there
  (step 1 of the algorithm): it moves on;
* an active agent that the Local Leader Election names at its node **terminates**
  there (step 2);
* every other active agent **moves on** (step 3). -/
noncomputable def straightSettle
    (snap : AgentSnap (Fin 1) (AgentMemory Status (Fin 2)) (Fin 2) Unit Prop) :
    Unit × AgentMemory Status (Fin 2) × AgentAct (Fin 2) :=
  if snap.own.data = .terminated then ((), snap.own, .stay)
  else if terminatedCoLocated snap.others (fun m => m.data = .terminated) then
    straightSettleMove snap
  else if snap.extra then
    ((), ⟨snap.own.entry, .terminated⟩, .terminate)
  else
    straightSettleMove snap

/-- The **algorithm of Straight-Settle** in the engine. -/
noncomputable def dispAlg (n : ℕ) (lab : Lab n) (hn : 3 ≤ n) :
    Algorithm (dispSystem n lab hn) Unit where
  init := ()
  initLight := ⟨none, .active⟩
  compute := fun _ snap => straightSettle snap

set_option linter.unusedVariables false in
/-- The engine's configuration of the lone agent, from the configuration of the
model of `Theorems/DispersionRingVisible.lean`: the position of the agent, its
memory (its *light* of the engine), and its (trivial) internal state.

The parameters `lab` and `hn` are those of the system `dispSystem n lab hn` this
configuration is a configuration of; they do not occur in the configuration
itself. -/
def dispConf (lab : Lab n) (hn : 3 ≤ n) (c : Config n 1) :
    Fin 1 → ((Node n × AgentMemory Status (Fin 2)) × Unit) :=
  fun i => (((c i).1, toMemory (c i).2), ())

/-- The environment of the round `t`: the outcome of the Local Leader Election at
every node in that round. -/
def dispEnv (el : Election n 1) (t : ℕ) :
    AgentEnv (Node n) Unit (Node n → Option (Fin 1)) :=
  ⟨fun _ => (), el t⟩

/-- The only agent of a `Fin 1` team is the agent `0`. -/
lemma fin1_eq_zero (a : Fin 1) : a = 0 := Fin.ext (by omega)

/-- For the lone agent, the Local Leader Election of the model `M_vis` names it at
its node exactly when it names some agent there. -/
lemma leaderAt_lone (el : Election n 1) (t : ℕ) (c : Config n 1) (x : Node n)
    (hx : (c 0).1 = x) (hact : (c 0).2.status = .active) :
    leaderAt el t c x = el t x := by
  have hnot : ¬ hasTerm c x := by
    intro h
    obtain ⟨i, hi, hs⟩ := h
    have hi' : (c i).1 = x := (Finset.mem_filter.mp hi).2
    have : i = 0 := fin1_eq_zero i
    subst this
    exact Status.noConfusion (hact.symm.trans hs)
  by_cases hex : ∃ j, el t x = some j ∧ (c j).1 = x ∧ (c j).2.status = .active
  · simp [leaderAt, hnot, hex]
  · cases he : el t x with
    | none => simp [leaderAt, hnot, he]
    | some j =>
      exfalso
      refine hex ⟨j, he, ?_, ?_⟩
      · have : j = 0 := fin1_eq_zero j
        subst this
        exact hx
      · have : j = 0 := fin1_eq_zero j
        subst this
        exact hact

/-- The view of the lone agent: the port view of its node, no co-located agent, and
the outcome of the Local Leader Election at its node. -/
lemma dispLook (n : ℕ) (hn : 3 ≤ n) (lab : Lab n) (el : Election n 1) (t : ℕ)
    (c : Config n 1) :
    (dispSystem n lab hn).look (dispEnv el t) (fun j => (dispConf lab hn c j).1) 0 =
      { entry := (c 0).2.entry
      , degree := 2
      , arrival := revPort lab (c 0).1
      , own := toMemory (c 0).2
      , others := fun _ => none
      , board := ()
      , extra := el t (c 0).1 = some 0 } := by
  have hfin : ∀ a : Fin 1, a = 0 := fun a => fin1_eq_zero a
  have h2 : ∀ p : Fin 2, (p : ℕ) ≤ 1 := fun p => by omega
  simp [dispSystem, agentSystem, dispConf, dispEnv, toMemory, ringPortGraph, hfin, h2]

/-- What the lone agent does in a round of the engine: the *Move* phase sends it to
the neighbour of the port it leaves by, and leaves it where it is when it stays or
when it terminates. -/
lemma dispMove (n : ℕ) (hn : 3 ≤ n) (lab : Lab n) (el : Election n 1) (t : ℕ)
    (c : Config n 1) (a : AgentAct (Fin 2)) :
    (dispSystem n lab hn).move (dispEnv el t) (fun j => (dispConf lab hn c j).1) 0 a =
      match a with
      | .stay => (c 0).1
      | .leave p => nbr lab (c 0).1 p
      | .terminate => (c 0).1 := by
  have h2 : ∀ p : Fin 2, ¬ 1 < (p : ℕ) := fun p => by omega
  cases a <;> simp [dispSystem, agentSystem, dispConf, ringPortGraph, h2]

/-- The engine's **round** for the lone agent: the position it ends the round at and
the memory it carries.  This is the *Look–Compute–Move* cycle of
`Common/Round.lean`, written out. -/
noncomputable def dispRound (n : ℕ) (lab : Lab n) (hn : 3 ≤ n) (el : Election n 1) (t : ℕ)
    (c : Config n 1) :
    Node n × AgentMemory Status (Fin 2) :=
  let out := (dispAlg n lab hn).compute (dispConf lab hn c 0).2
      ((dispSystem n lab hn).look (dispEnv el t) (fun j => (dispConf lab hn c j).1) 0)
  ((dispSystem n lab hn).move (dispEnv el t) (fun j => (dispConf lab hn c j).1) 0 out.2.2,
   out.2.1)

/-- One round of the model `M_vis` for the lone agent: the position and the memory
it ends the round with.  The agent that has already terminated stays where it is,
the agent that the Local Leader Election names at its node terminates there, and
every other agent moves on. -/
lemma stepCfg_lone (lab : Lab n) (el : Election n 1) (t : ℕ) (c : Config n 1) :
    ((stepCfg lab el t c 0).1, toMemory (stepCfg lab el t c 0).2)
      = ((if (c 0).2.status = .terminated then (c 0).1
          else if el t (c 0).1 = some 0 then (c 0).1
          else nbr lab (c 0).1 (exitPort (c 0).2.entry)),
         (if (c 0).2.status = .terminated then toMemory (c 0).2
          else if el t (c 0).1 = some 0 then ⟨(c 0).2.entry, .terminated⟩
          else ⟨some (revPort lab (c 0).1 (exitPort (c 0).2.entry)), .active⟩)) := by
  simp only [stepCfg]
  split
  · -- the agent has terminated: the model leaves it where it is
    rfl
  · -- the agent is active
    have hact : (c 0).2.status = .active := by
      cases h : (c 0).2.status <;> simp_all
    have hlead' : leaderAt el t c (c 0).1 = el t (c 0).1 := leaderAt_lone el t c (c 0).1 rfl hact
    split
    · -- the election names the agent: it terminates at its node
      have hel : el t (c 0).1 = some 0 := by
        rw [← hlead']
        exact ‹leaderAt el t c (c 0).1 = some 0›
      simp only [ite_eq_left hel]
      rfl
    · -- the election does not name the agent: it moves on
      have hel : el t (c 0).1 ≠ some 0 := by
        intro h
        rw [← hlead'] at h
        exact ‹¬ leaderAt el t c (c 0).1 = some 0› h
      simp only [ite_eq_right hel]
      rfl

/-- The engine's round for the lone agent, in the three cases of the model: the
agent that has already terminated stays where it is, the agent that the Local
Leader Election names terminates at its node, and every other agent moves on. -/
lemma dispRound_cases (n : ℕ) (hn : 3 ≤ n) (lab : Lab n) (el : Election n 1) (t : ℕ)
    (c : Config n 1) :
    dispRound n lab hn el t c
      = ((if (c 0).2.status = .terminated then (c 0).1
          else if el t (c 0).1 = some 0 then (c 0).1
          else nbr lab (c 0).1 (exitPort (c 0).2.entry)),
         (if (c 0).2.status = .terminated then toMemory (c 0).2
          else if el t (c 0).1 = some 0 then ⟨(c 0).2.entry, .terminated⟩
          else ⟨some (revPort lab (c 0).1 (exitPort (c 0).2.entry)), .active⟩)) := by
  have hlook := dispLook n hn lab el t c
  have hmove := dispMove n hn lab el t c
  have hpres : ¬ terminatedCoLocated (fun _ : Fin 1 => none)
      (fun m : AgentMemory Status (Fin 2) => m.data = .terminated) := by
    rintro ⟨a, m, hm, _⟩
    simp at hm
  simp only [dispRound, dispAlg]
  simp only [hlook]
  simp only [straightSettle, straightSettleMove, toMemory]
  split
  · -- the agent has terminated: it stays where it is
    refine Prod.ext ?_ ?_
    · refine (hmove .stay).trans ?_
      rfl
    · rfl
  · -- the agent is active
    have hact : (c 0).2.status = .active := by
      cases h : (c 0).2.status <;> simp_all
    split
    · -- the election names the agent: it terminates at its node
      have hel : el t (c 0).1 = some 0 := ‹el t (c 0).1 = some 0›
      refine Prod.ext ?_ ?_
      · refine (hmove .terminate).trans ?_
        rfl
      · rfl
    · -- the election does not name the agent: it moves on
      have hel : el t (c 0).1 ≠ some 0 := by
        intro h
        simp_all
      refine Prod.ext ?_ ?_
      · refine (hmove (.leave (exitPort (c 0).2.entry))).trans ?_
        rfl
      · rfl

/-- The engine's round for the lone agent is the model's round: the position and the
memory of the agent after the round are those of `stepCfg`. -/
lemma dispRound_agrees (n : ℕ) (hn : 3 ≤ n) (lab : Lab n) (el : Election n 1) (t : ℕ)
    (c : Config n 1) :
    dispRound n lab hn el t c
      = ((stepCfg lab el t c 0).1, toMemory (stepCfg lab el t c 0).2) :=
  (dispRound_cases n hn lab el t c).trans (stepCfg_lone lab el t c).symm

/-- **One round of the engine agrees with one round of the model `M_vis`**, for a
lone agent: the position and the memory of the agent after the round are those of
`stepCfg` of `Theorems/DispersionRingVisible.lean`.  This is the sanity check of the
file: the model of [Molla2019Randomness], §2 is an instance of the engine of
`Common/Round.lean`, and the two agree round by round. -/
theorem step_agrees_stepCfg (n : ℕ) (hn : 3 ≤ n) (lab : Lab n) (el : Election n 1)
    (t : ℕ) (c : Config n 1) :
    (step (dispSystem n lab hn) (dispAlg n lab hn) Set.univ (dispEnv el t) (dispConf lab hn c) 0).1
      = (dispConf lab hn (stepCfg lab el t c) 0).1 := by
  have hmem : (0 : Fin 1) ∈ (Set.univ : Set (Fin 1)) := Set.mem_univ _
  have hmain : dispRound n lab hn el t c
      = ((stepCfg lab el t c 0).1, toMemory (stepCfg lab el t c 0).2) :=
    dispRound_agrees n hn lab el t c
  refine Prod.ext ?_ ?_
  · exact (step_active_position (dispSystem n lab hn) (dispAlg n lab hn) Set.univ
      (dispEnv el t) (dispConf lab hn c) (i := 0) hmem).trans (congrArg Prod.fst hmain)
  · exact (step_active_light (dispSystem n lab hn) (dispAlg n lab hn) Set.univ
      (dispEnv el t) (dispConf lab hn c) (i := 0) hmem).trans (congrArg Prod.snd hmain)

end MobilityMatters.Graphs.AgentsRound
