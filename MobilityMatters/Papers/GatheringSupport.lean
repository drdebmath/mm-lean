module

public import MobilityMatters.Graphs.AgentsRound

@[expose] public section

/-!
# The common model of the papers on gathering in graphs

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**  The agent model of
the second half of this file (`Perception`, `Algo`, `AgentState`, `agentStep`, `agentRun`,
`GoodGathersWithTermination`) is **not faithful** to most of the gathering papers that use it:
* `Perception.labels : ι → Option ℕ` is indexed by the agents' **global identities**, so every
  agent can tell the others apart whatever labels they report.  This breaks anonymity and
  homonymy ([Devismes2026Homonymous]) and weakens the Byzantine adversary
  ([Bouchard2016Byzantine], [Dieudonne2014Mischief]).
* `GoodGathersWithTermination` takes a **free** `stopped : ι → Bool`, not tied to the run; in
  practice it is always `fun _ => true`, so termination and detection are vacuous.
* There is **no wake-up schedule** and no dormant agents, **no exchange** of information
  between co-located agents, and **no connectivity** of `Net`.
* `Algo` may return a port that does not exist at the agent's node.
* There is **no bound** "at most `f` Byzantine agents".
Every positive or termination statement built on this model is therefore about a WRONG MODEL.
Impossibility arguments in which the adversary may choose simultaneous wake-up (Lemma 3.1 of
[Dieudonne2016Anonymous]) are not affected.  `PortAut`, `Gathers` and `GathersWithDetection`
are faithful as definitions.  The model is not rewritten here.

This file collects the mathematics that the papers of the survey's family
*gathering-graphs* share, so that the paper files do not define it twice:

* [Dieudonne2016Anonymous], [Dieudonne2014Mischief], [Bouchard2016Byzantine],
  [Bouchard2022Polynomial], [Bouchard2023Chatter], [Molla2023Fast],
  [Devismes2026Homonymous] and [TaShma2014Deterministic].

## The network

All the papers model the environment as an **undirected connected graph whose edges
are numbered at each of their ends** ("port numbering"; [Dieudonne2016Anonymous], §1;
[Dieudonne2014Mischief], §1.2).  The numbers at the two ends of an edge are
independent.  This is the `PortGraph` of the library
(`MobilityMatters.Graphs.AgentsRound`), which is used here as it is.

## The configurations, and the goals

* a **configuration** gives, for every agent, the node it stands on (`Config`);
* the agents **gather** at the round `t` when they all stand on one node (`Gathers`);
* the agents **gather with detection** when they gather at the round `t` *and* all of
  them declare it at that round (`GathersWithDetection`): this is the paper's
  "gathering with detection" ([Dieudonne2016Anonymous], §1).

## The symmetries

Several of the papers' lower bounds are *symmetry* arguments: the agents that cannot
be told apart follow the same path and never meet ([Dieudonne2016Anonymous], §3,
"Lemma 3.1"; [Dieudonne2014Mischief], §4.3).  The symmetry used is a **port-preserving
automorphism** of the network (`PortAut`): a bijection of the nodes that preserves
adjacency and the port numbering.  `PortAut.nbr`, `PortAut.degree` and `PortAut.rev`
are the three facts about it that the arguments use.
-/

namespace MobilityMatters.Papers.GatheringSupport

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {ι : Type*}

/-- The **network** of the gathering problems: an undirected connected graph whose
edges are numbered at each of their ends, the numbering being local
([Dieudonne2016Anonymous], §1; [Dieudonne2014Mischief], §1.2). -/
abbrev Net (V : Type*) (D : ℕ) := PortGraph V D

/-- A **configuration** of agents: the node every agent stands on.  Several agents may
stand on the same node. -/
abbrev Config (V : Type*) (ι : Type*) := ι → V

/-- The agents **gather** at the round `t` when they all stand on one and the same node.

This is the paper's notion of meeting: "all agents must be at the same node at the
same time" ([Dieudonne2016Anonymous], §1). -/
def Gathers {V : Type*} {ι : Type*} (pos : ℕ → Config V ι) (t : ℕ) : Prop :=
  ∃ v, ∀ i, pos t i = v

/-- The agents **gather with detection** at the round `t` when they gather there and
all of them declare that the gathering is accomplished.

This is the paper's "gathering with detection" ([Dieudonne2016Anonymous], §1: "the
existence of a round for any gatherable configuration, such that all agents are at the
same node and all declare that gathering is accomplished"). -/
def GathersWithDetection {V : Type*} {ι : Type*} (pos : ℕ → Config V ι)
    (declares : ℕ → ι → Prop) (t : ℕ) : Prop :=
  Gathers pos t ∧ ∀ i, declares t i

/-- Two agents are **at the same node** in the round `t`. -/
def At {V : Type*} {ι : Type*} (pos : ℕ → Config V ι) (t : ℕ) (i j : ι) : Prop :=
  pos t i = pos t j

/-! ## The port-preserving automorphisms -/

/-- A **port-preserving automorphism** of the network `G`: a bijection of the nodes
that preserves the degree of every node and the port numbering.

Such a map is a symmetry of the network *as the agents see it*: the agents cannot
distinguish `v` from `σ v`, because the local structure -- the degree, the ports and
the ports of arrival -- is the same on both sides.  It is the symmetry the papers'
lower bounds use ([Dieudonne2016Anonymous], §3; [Dieudonne2014Mischief], §4.3). -/
structure PortAut (G : Net V D) where
  /-- the map -/
  toFun : V → V
  /-- its inverse -/
  invFun : V → V
  /-- the map and its inverse are inverse to each other -/
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  /-- it preserves the degree of the nodes -/
  degree : ∀ v, G.degree (toFun v) = G.degree v
  /-- it preserves the port numbering -/
  nbr : ∀ v p, G.nbr (toFun v) p = toFun (G.nbr v p)
  /-- it preserves the ports of arrival -/
  rev : ∀ v p, G.rev (toFun v) p = G.rev v p

/-- A port-preserving automorphism is injective. -/
theorem PortAut.inj {G : Net V D} (σ : PortAut G) : Function.Injective σ.toFun := by
  intro a b h
  calc a = σ.invFun (σ.toFun a) := (σ.left_inv a).symm
    _ = σ.invFun (σ.toFun b) := by rw [h]
    _ = b := σ.left_inv b

/-- A port-preserving automorphism is surjective. -/
theorem PortAut.surj {G : Net V D} (σ : PortAut G) : Function.Surjective σ.toFun :=
  fun v => ⟨σ.invFun v, σ.right_inv v⟩

/-- The identity is a port-preserving automorphism. -/
def PortAut.refl (G : Net V D) : PortAut G where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  degree := fun _ => rfl
  nbr := fun _ _ => rfl
  rev := fun _ _ => rfl

/-- The port-preserving automorphism preserves the port of arrival. -/
theorem PortAut.rev_eq {G : Net V D} (σ : PortAut G) (v : V) (p : Fin D) :
    G.rev (σ.toFun v) p = G.rev v p := σ.rev v p

/-- The port-preserving automorphism preserves the degree. -/
theorem PortAut.degree_eq {G : Net V D} (σ : PortAut G) (v : V) :
    G.degree (σ.toFun v) = G.degree v := σ.degree v

/-- The port-preserving automorphism preserves the neighbours. -/
theorem PortAut.nbr_eq {G : Net V D} (σ : PortAut G) (v : V) (p : Fin D) :
    G.nbr (σ.toFun v) p = σ.toFun (G.nbr v p) := σ.nbr v p

/-- Two nodes are **symmetric** when a port-preserving automorphism carries one to
the other. -/
def Symmetric (G : Net V D) (v w : V) : Prop := ∃ σ : PortAut G, σ.toFun v = w

/-- The symmetry of a node with itself. -/
theorem symmetric_refl (G : Net V D) (v : V) : Symmetric G v v :=
  ⟨PortAut.refl G, rfl⟩

/-- A symmetry of `v` onto `w` is a symmetry of `w` onto `v`: the inverse of a
port-preserving automorphism is one. -/
theorem symmetric_sym {G : Net V D} {v w : V} (h : Symmetric G v w) : Symmetric G w v := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨{ toFun := σ.invFun
            invFun := σ.toFun
            left_inv := σ.right_inv
            right_inv := σ.left_inv
            degree := fun x => ?_
            nbr := fun x p => ?_
            rev := fun x p => ?_ }, ?_⟩
  · have h1 := σ.degree (σ.invFun x)
    rw [σ.right_inv x] at h1
    exact h1.symm
  · have h1 := σ.nbr (σ.invFun x) p
    rw [σ.right_inv x] at h1
    have h2 := congrArg σ.invFun h1
    rw [σ.left_inv] at h2
    exact h2.symm
  · have h1 := σ.rev (σ.invFun x) p
    rw [σ.right_inv x] at h1
    exact h1.symm
  · rw [← hσ]
    exact σ.left_inv v

/-! ## The labelled agents, with faults -/

/-! ## The model -/

/-- The **perception** of an agent in a round: the degree of the node it stands on,
the port it entered that node by, and the labels the agents co-located with it
report.

This is what an agent learns in a round (§1.2: "it then learns the degree `deg(v)` as
well as the local port number `j` of `(u, v)` at node `v`"; "when several agents are
at the same node in the same round, they see the labels of the other agents"). -/
structure Perception (ι : Type*) (D : ℕ) where
  /-- the degree of the node the agent is at -/
  degree : ℕ
  /-- the port through which the agent entered its node -/
  entry : Option (Fin D)
  /-- the labels reported by the agents co-located with it.  **Audit (22 Oct 2026):** indexed
      by the agents' global identities, so it leaks who is who (not faithful for anonymous,
      homonymous or Byzantine agents). -/
  labels : ι → Option ℕ

/-- The **algorithm** of the good agents: the port the agent leaves by, given the
perceptions of its previous rounds (its memory) and its own label (§1.2: "the input
of the algorithm executed by an agent `a` is made up of the label of agent `a` and
the up-to-date memory of what agent `a` has seen and learnt since its waking up"). -/
def Algo (ι : Type*) (D : ℕ) := List (Perception ι D) → ℕ → Option (Fin D)

/-- The **state** of the labelled agents: the node of every agent, the label it reports, the
port it entered its node by, and the perceptions of its previous rounds. -/
structure AgentState (V ι : Type*) (D : ℕ) where
  /-- the node of every agent -/
  pos : ι → V
  /-- the label every agent reports -/
  label : ι → ℕ
  /-- the port every agent entered its node by -/
  entry : ι → Option (Fin D)
  /-- the perceptions of every agent, in the order of the rounds -/
  hist : ι → List (Perception ι D)

/-- The **perception** of the agent `i` in the state `s`: the degree of its node, the
port it entered it by, and the labels reported by the agents co-located with it. -/
def perception (G : Net V D) [DecidableEq V] (s : AgentState V ι D) (i : ι) : Perception ι D
    where
  degree := G.degree (s.pos i)
  entry := s.entry i
  labels := fun j => if s.pos j = s.pos i then some (s.label j) else none

/-- The **port** an agent leaves by in the round that follows the state `s`: the port
the algorithm prescribes, for a good agent, and the port the adversary chooses, for a
Byzantine one (§1.2: a Byzantine agent "can choose an arbitrary port when it
moves"). -/
def exitPort (G : Net V D) (A : Algo ι D) (faulty : ι → Bool)
    (adv : ℕ → AgentState V ι D → (ι → Option (Fin D)) → ι → Option (Fin D))
    (t : ℕ) (s : AgentState V ι D) (i : ι) : Option (Fin D) :=
  if faulty i then adv t s (fun j => A (s.hist j) (s.label j)) i
  else A (s.hist i) (s.label i)

/-- The **label** an agent reports in the round that follows the state `s`: its own
label, for a good agent, and the label the adversary chooses, for a Byzantine one
(§1.2: a Byzantine agent "can change its label in every round"). -/
def reportedLabel (faulty : ι → Bool) (advLabel : ℕ → AgentState V ι D → ι → ℕ)
    (t : ℕ) (s : AgentState V ι D) (i : ι) : ℕ :=
  if faulty i then advLabel t s i else s.label i

/-- One **round** of the execution: the good agents leave by the port the algorithm
prescribes, the Byzantine ones leave by the port the adversary chooses; every agent
then perceives the new round. -/
def agentStep (G : Net V D) [DecidableEq V] (A : Algo ι D) (faulty : ι → Bool)
    (adv : ℕ → AgentState V ι D → (ι → Option (Fin D)) → ι → Option (Fin D))
    (advLabel : ℕ → AgentState V ι D → ι → ℕ) (t : ℕ) (s : AgentState V ι D) :
    AgentState V ι D :=
  let exit : ι → Option (Fin D) := exitPort G A faulty adv t s
  let label' : ι → ℕ := reportedLabel faulty advLabel t s
  let pos' : ι → V := fun i =>
    match exit i with
    | none => s.pos i
    | some p => G.nbr (s.pos i) p
  let entry' : ι → Option (Fin D) := fun i =>
    match exit i with
    | none => s.entry i
    | some p => some (G.rev (s.pos i) p)
  let perc : ι → Perception ι D := fun i =>
    { degree := G.degree (pos' i), entry := entry' i
      labels := fun j => if pos' j = pos' i then some (label' j) else none }
  { pos := pos'
    label := label'
    entry := entry'
    hist := fun i => s.hist i ++ [perc i] }

/-- The **execution** of the algorithm from the initial state `s₀`: the state of the
agents after each round. -/
def agentRun (G : Net V D) [DecidableEq V] (A : Algo ι D) (faulty : ι → Bool)
    (adv : ℕ → AgentState V ι D → (ι → Option (Fin D)) → ι → Option (Fin D))
    (advLabel : ℕ → AgentState V ι D → ι → ℕ) (s₀ : AgentState V ι D) :
    ℕ → AgentState V ι D
  | 0 => s₀
  | t + 1 => agentStep G A faulty adv advLabel t (agentRun G A faulty adv advLabel s₀ t)

/-- The good agents **gather** in the state `s`: they all stand on one and the same
node (§1.2: "all good agents must eventually be in the same node in the same round"). -/
def GoodGathers (good : ι → Bool) (s : AgentState V ι D) : Prop :=
  ∃ v, ∀ i, good i → s.pos i = v

/-- The good agents **gather with termination** in the state `s`: they all stand on
one and the same node *and* they all stopped (§1.2: "all good agents must eventually
be in the same node in the same round, simultaneously declare termination and stop").

**Audit (22 Oct 2026):** `stopped` is a free parameter, not tied to the run, so this does not
model termination. -/
def GoodGathersWithTermination (good : ι → Bool) (stopped : ι → Bool) (s : AgentState V ι D) :
    Prop :=
  GoodGathers good s ∧ ∀ i, good i → stopped i = true

/-! ## The symmetry of the labelled agents -/

/-- **Two good agents with the same label and the same memory leave by the same
port.**  This is the paper's argument on the labelled agents: the faulty agent `k̂`
"acts according to the instructions of Algorithm `A` for label `k`", and the good agent
`k` acts according to the same instructions (§4.3). -/
theorem good_agents_same_port (A : Algo ι D) (faulty : ι → Bool)
    (adv : ℕ → AgentState V ι D → (ι → Option (Fin D)) → ι → Option (Fin D))
    (t : ℕ) (s : AgentState V ι D) (i j : ι)
    (hgood : faulty i = false) (hgood' : faulty j = false)
    (hlabel : s.label i = s.label j) (hhist : s.hist i = s.hist j) :
    exitPort G A faulty adv t s i = exitPort G A faulty adv t s j := by
  simp [exitPort, hgood, hgood', hhist, hlabel]

end MobilityMatters.Papers.GatheringSupport
