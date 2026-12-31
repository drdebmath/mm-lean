module

public import MobilityMatters.Papers.GatheringSupport

@[expose] public section

/-!
# A faithful model of gathering in anonymous port-labelled networks

This file replaces, for new work, the agent model of `GatheringSupport.lean`, which the audit
(`verify/papers-audit.md`, 22 Oct 2026) recorded as NOT FAITHFUL.  The old file is kept so that
its users still compile; only its `PortAut` is reused here.

## The model (as in [Dieudonne2016Anonymous] §1-§2, [Dieudonne2014Mischief] §1.2,
[Bouchard2016Byzantine] §1)

* **Network.**  A port-labelled graph (`PortGraph`): the edges at a node of degree `d` carry
  the ports `0, …, d-1`; the numbering at the two ends of an edge is independent.  The nodes
  are anonymous: nothing in the model gives an agent a node identity.  Connectivity is the
  predicate `Connected`, required by the variants that need it.
* **Agents and labels.**  The agents are indexed by a finite type `ι`; the index is the
  *model's* bookkeeping and is never shown to an agent.  Each agent has a label in a type `L`
  given by the variant: anonymous agents have `L = Unit` (every agent has the same label);
  homonymous agents have labels that need not be distinct; labelled agents have distinct
  labels (`LabelsDistinct`).
* **Program.**  A deterministic program (`Algo`) with an arbitrary memory type `Mem`
  (agents have unlimited memory: any memory type is allowed, in particular the paper's full
  sequence of memory boxes): `init` is the memory at wake-up (it reads the agent's own
  label), `update` folds in the perception of a round, `act` chooses the port to leave by
  (`none` = stay) and `halt` says whether the memory is a halting state.  **Termination is a
  state of the program**: an agent whose memory is halting never moves and never changes its
  memory again ("declare termination and stop").  A port that does not exist at the node is
  treated as "stay" (an agent knows the degree, so this adds no behaviour).
* **Perception** (`Percept`): the degree of the node the agent is at, the port by which it
  entered it in this round (`none` if it did not move), and the **set** of what the
  co-located agents communicate: their (shown) label, their port of entry and their memory at
  the end of the previous round.  This is the paper's memory box
  `(d, p, q, {(p₁, q₁, R₁), …})` ([Dieudonne2016Anonymous] §2): co-located agents "exchange
  all information they currently have".  The perception never mentions agent indices.
* **Adversary** (`Instance`): it chooses the start nodes, the labels, the wake-up round of each
  agent (`wake i = none`: never woken by the adversary), the set of Byzantine agents and their
  behaviour.  A dormant agent is woken by the adversary or by the first agent that visits its
  node; it starts executing the program in the round it is woken.
* **Byzantine agents** act arbitrarily: in each round the adversary chooses the port they take
  (`bmove`), the label they show (`bshow`) and what they say (`bsay`).  Their behaviour is
  given open-loop, as functions of the round: since the good agents are deterministic, every
  adaptive strategy of the adversary produces one such sequence, so this loses nothing.
  `WeaklyByzantine` forces the shown label to be the true one ("a weakly Byzantine agent can
  do the same, except changing its label"); a strongly Byzantine agent is unconstrained.  The
  budget `f` is the variant's parameter (`ByzBound`).
* **Goals**: `AllMeet` (all agents at one node: the meeting of [Dieudonne2016Anonymous]) and
  `GathersWithTermination` (all good agents at one node in one round, all entering a halting
  state in that very round: "all good agents must eventually be in the same node in the same
  round and simultaneously declare termination and stop", [Dieudonne2014Mischief] §1.2).

The ghost field `State.walk` (the ports an agent has traversed) is bookkeeping for the proofs;
no agent reads it.

## The shared mathematics

* walks, the reverse walk `back`, and the **view** (`SameView`) and the **enhanced view**
  (`SameEnhancedView`, with the marking by labels; for `L = Unit` it is the paper's binary
  marking);
* `homologs_same`: under the simultaneous wake-up and with no Byzantine agent, two agents
  with the same enhanced view have, in every round, the same memory, the same walk and the
  same port of entry.  This is the induction of the second case of Lemma 3.1 of
  [Dieudonne2016Anonymous] ("whenever `A` meets an agent `B` in some round, its homolog `A′`
  meets a homolog `B′` of `B` in the same round");
* `sameView_same`: if all agents have the same view (and the same label), they have the same
  memory and walk in every round (first case of that lemma);
* `never_meet_of_same_walk`: two agents with the same view and the same walk never stand on
  the same node;
* `simulate`: Byzantine agents that copy the moves and messages of agents of a reference run
  leave the good agents' run unchanged (the mimicry of [Dieudonne2014Mischief] §4.3);
* `portAut_sameEnhancedView`: a port-preserving automorphism that preserves the labelled
  placement gives the same enhanced view.
-/

set_option linter.unusedSectionVars false

namespace MobilityMatters.Papers.GatheringModel

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.GatheringSupport (PortAut)

/-! ## Walks -/

section Walks

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The node reached from `v` by following the ports of `l`. -/
def reach : V → List (Fin D) → V
  | v, [] => v
  | v, p :: l => reach (G.nbr v p) l

/-- A walk is **valid** when each port exists at the node where it is taken. -/
def ValidWalk : V → List (Fin D) → Prop
  | _, [] => True
  | v, p :: l => p.val < G.degree v ∧ ValidWalk (G.nbr v p) l

/-- The **reverse walk**: the ports by which one walks back from `reach v l` to `v`. -/
def back : V → List (Fin D) → List (Fin D)
  | _, [] => []
  | v, p :: l => back (G.nbr v p) l ++ [G.rev v p]

/-- The network is **connected**. -/
def Connected : Prop := ∀ v w, ∃ l, ValidWalk G v l ∧ reach G v l = w

variable {G}

@[simp] theorem reach_nil (v : V) : reach G v [] = v := rfl
@[simp] theorem reach_cons (v : V) (p : Fin D) (l : List (Fin D)) :
    reach G v (p :: l) = reach G (G.nbr v p) l := rfl

theorem reach_append (v : V) (l₁ l₂ : List (Fin D)) :
    reach G v (l₁ ++ l₂) = reach G (reach G v l₁) l₂ := by
  induction l₁ generalizing v with
  | nil => rfl
  | cons p l ih => exact ih _

theorem validWalk_append (v : V) (l₁ l₂ : List (Fin D)) :
    ValidWalk G v (l₁ ++ l₂) ↔ ValidWalk G v l₁ ∧ ValidWalk G (reach G v l₁) l₂ := by
  induction l₁ generalizing v with
  | nil => simp [ValidWalk]
  | cons p l ih =>
    simp only [List.cons_append, ValidWalk, reach_cons, ih]
    tauto

theorem validWalk_single (v : V) (p : Fin D) : ValidWalk G v [p] ↔ p.val < G.degree v := by
  simp [ValidWalk]

/-- The ports of an edge are paired: going and coming back gives the original port. -/
theorem rev_rev (v : V) (p : Fin D) (hp : p.val < G.degree v) :
    G.rev (G.nbr v p) (G.rev v p) = p := by
  have hq := G.rev_valid v p hp
  have hr := G.rev_valid _ _ hq
  have h1 := G.rev_spec v p hp
  rw [h1] at hr
  have h2 := G.rev_spec _ _ hq
  rw [h1] at h2
  by_contra hne
  exact G.nbr_inj v _ p hr hp hne h2

theorem back_spec (v : V) (l : List (Fin D)) (hl : ValidWalk G v l) :
    ValidWalk G (reach G v l) (back G v l) ∧ reach G (reach G v l) (back G v l) = v := by
  induction l generalizing v with
  | nil => simp [back, ValidWalk]
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hl
    obtain ⟨h1, h2⟩ := ih _ hl
    simp only [reach_cons, back]
    refine ⟨?_, ?_⟩
    · rw [validWalk_append, h2, validWalk_single]
      exact ⟨h1, G.rev_valid v p hp⟩
    · rw [reach_append, h2]
      exact G.rev_spec v p hp

theorem back_append (v : V) (l₁ l₂ : List (Fin D)) :
    back G v (l₁ ++ l₂) = back G (reach G v l₁) l₂ ++ back G v l₁ := by
  induction l₁ generalizing v with
  | nil => simp [back]
  | cons p l ih => simp [back, ih]

theorem back_back (v : V) (l : List (Fin D)) (hl : ValidWalk G v l) :
    back G (reach G v l) (back G v l) = l := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hl
    simp only [reach_cons, back]
    rw [back_append, ih _ hl, (back_spec _ l hl).2]
    simp [back, rev_rev v p hp]

end Walks

/-! ## Views -/

section Views

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- Two nodes have the **same view** ([Dieudonne2016Anonymous] §2; [YK]): the trees of the
port-labelled paths from them are equal.  A node of the view is a valid walk, and the edge to
a child carries the port at the near end and the port of arrival at the far end; so the views
are equal exactly when the same port sequences are valid from both nodes and the ports of
arrival (and the degrees) agree along every valid walk. -/
def SameView (v w : V) : Prop :=
  (∀ l, ValidWalk G v l ↔ ValidWalk G w l) ∧
  ∀ l, ValidWalk G v l → G.degree (reach G v l) = G.degree (reach G w l) ∧
    ∀ p : Fin D, p.val < G.degree (reach G v l) →
      G.rev (reach G v l) p = G.rev (reach G w l) p

variable {G}

theorem SameView.refl (v : V) : SameView G v v :=
  ⟨fun _ => Iff.rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

theorem SameView.symm {v w : V} (h : SameView G v w) : SameView G w v := by
  refine ⟨fun l => (h.1 l).symm, fun l hl => ?_⟩
  obtain ⟨hd, hr⟩ := h.2 l ((h.1 l).2 hl)
  exact ⟨hd.symm, fun p hp => (hr p (hd ▸ hp)).symm⟩

theorem SameView.trans {u v w : V} (h₁ : SameView G u v) (h₂ : SameView G v w) :
    SameView G u w := by
  refine ⟨fun l => (h₁.1 l).trans (h₂.1 l), fun l hl => ?_⟩
  obtain ⟨hd₁, hr₁⟩ := h₁.2 l hl
  obtain ⟨hd₂, hr₂⟩ := h₂.2 l ((h₁.1 l).1 hl)
  exact ⟨hd₁.trans hd₂, fun p hp => (hr₁ p hp).trans (hr₂ p (hd₁ ▸ hp))⟩

/-- The view from the node reached by a walk is the subtree of the view at that walk. -/
theorem SameView.along {v w : V} (h : SameView G v w) (l : List (Fin D))
    (hl : ValidWalk G v l) : SameView G (reach G v l) (reach G w l) := by
  refine ⟨fun l' => ?_, fun l' hl' => ?_⟩
  · have := h.1 (l ++ l')
    rw [validWalk_append, validWalk_append] at this
    constructor
    · intro h'; exact (this.1 ⟨hl, h'⟩).2
    · intro h'; exact (this.2 ⟨(h.1 l).1 hl, h'⟩).2
  · have hv : ValidWalk G v (l ++ l') := (validWalk_append _ _ _).2 ⟨hl, hl'⟩
    have := h.2 _ hv
    simpa [reach_append] using this

theorem SameView.degree_eq {v w : V} (h : SameView G v w) : G.degree v = G.degree w :=
  (h.2 [] trivial).1

theorem SameView.rev_eq {v w : V} (h : SameView G v w) (p : Fin D) (hp : p.val < G.degree v) :
    G.rev v p = G.rev w p :=
  (h.2 [] trivial).2 p hp

/-- The reverse walk only depends on the view. -/
theorem SameView.back_eq {v w : V} (h : SameView G v w) (l : List (Fin D))
    (hl : ValidWalk G v l) : back G v l = back G w l := by
  induction l generalizing v w with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hp, hl'⟩ := hl
    have hs : SameView G (G.nbr v p) (G.nbr w p) := h.along [p] ((validWalk_single _ _).2 hp)
    simp only [back]
    rw [ih hs hl', h.rev_eq p hp]

/-- **Two nodes with the same view that reach the same node by the same valid walk are equal**
(the paper's "they both enter the node at which they first meet by the same port", iterated). -/
theorem SameView.eq_of_reach_eq {v w : V} (h : SameView G v w) (l : List (Fin D))
    (hl : ValidWalk G v l) (he : reach G v l = reach G w l) : v = w := by
  have h1 := (back_spec v l hl).2
  have h2 := (back_spec w l ((h.1 l).1 hl)).2
  rw [← h1, ← h2, he, h.back_eq l hl]

variable {ι L : Type*}

/-- The **marking** of the enhanced view, with labels: an agent with label `x` starts at `u`.
For anonymous agents (`L = Unit`) this is the paper's binary marking. -/
def Occ (start : ι → V) (label : ι → L) (u : V) (x : L) : Prop :=
  ∃ a, start a = u ∧ label a = x

variable (G) in
/-- Two nodes have the **same enhanced view** ([Dieudonne2016Anonymous] §2): the same view,
and the same marking of the positions (and labels) of the agents along every valid walk. -/
def SameEnhancedView (start : ι → V) (label : ι → L) (v w : V) : Prop :=
  SameView G v w ∧ ∀ l, ValidWalk G v l → ∀ x,
    (Occ start label (reach G v l) x ↔ Occ start label (reach G w l) x)

variable {start : ι → V} {label : ι → L}

theorem SameEnhancedView.symm {v w : V} (h : SameEnhancedView G start label v w) :
    SameEnhancedView G start label w v :=
  ⟨h.1.symm, fun l hl x => (h.2 l ((h.1.1 l).2 hl) x).symm⟩

theorem SameEnhancedView.trans {u v w : V} (h₁ : SameEnhancedView G start label u v)
    (h₂ : SameEnhancedView G start label v w) : SameEnhancedView G start label u w :=
  ⟨h₁.1.trans h₂.1, fun l hl x => (h₁.2 l hl x).trans (h₂.2 l ((h₁.1.1 l).1 hl) x)⟩

theorem SameEnhancedView.along {v w : V} (h : SameEnhancedView G start label v w)
    (l : List (Fin D)) (hl : ValidWalk G v l) :
    SameEnhancedView G start label (reach G v l) (reach G w l) := by
  refine ⟨h.1.along l hl, fun l' hl' x => ?_⟩
  have hv : ValidWalk G v (l ++ l') := (validWalk_append _ _ _).2 ⟨hl, hl'⟩
  have := h.2 _ hv x
  simpa [reach_append] using this

/-- Agents starting at nodes with the same enhanced view have the same label. -/
theorem SameEnhancedView.label_eq (hinj : Function.Injective start) {a b : ι}
    (h : SameEnhancedView G start label (start a) (start b)) : label a = label b := by
  obtain ⟨c, hc, hl⟩ := (h.2 [] trivial (label a)).1 ⟨a, rfl, rfl⟩
  rw [hinj hc] at hl
  exact hl.symm

/-! ### Port-preserving automorphisms -/

theorem portAut_reach (σ : PortAut G) (v : V) (l : List (Fin D)) :
    reach G (σ.toFun v) l = σ.toFun (reach G v l) := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih => simp [σ.nbr, ih]

theorem portAut_validWalk (σ : PortAut G) (v : V) (l : List (Fin D)) :
    ValidWalk G (σ.toFun v) l ↔ ValidWalk G v l := by
  induction l generalizing v with
  | nil => simp [ValidWalk]
  | cons p l ih => simp [ValidWalk, σ.nbr, ih, σ.degree]

theorem portAut_sameView (σ : PortAut G) (v : V) : SameView G v (σ.toFun v) := by
  refine ⟨fun l => (portAut_validWalk σ v l).symm, fun l _ => ?_⟩
  rw [portAut_reach σ]
  exact ⟨(σ.degree _).symm, fun p _ => (σ.rev _ p).symm⟩

/-- A port-preserving automorphism that preserves the labelled placement of the agents gives
the same enhanced view. -/
theorem portAut_sameEnhancedView (σ : PortAut G)
    (hocc : ∀ u x, Occ start label u x ↔ Occ start label (σ.toFun u) x) (v : V) :
    SameEnhancedView G start label v (σ.toFun v) :=
  ⟨portAut_sameView σ v, fun l _ x => by rw [portAut_reach σ]; exact hocc _ x⟩

end Views

/-! ## The agents, the adversary and the run -/

section Model

/-- What an agent perceives in a round: the degree of its node, the port by which it entered
it in this round (`none` if it did not move), and the **set** of the messages of the
co-located agents, each made of a shown label, a port of entry and a memory. -/
structure Percept (L : Type) (D : ℕ) (Mem : Type) where
  /-- the degree of the node -/
  degree : ℕ
  /-- the port of entry, in this round -/
  entry : Option (Fin D)
  /-- what the co-located agents communicate -/
  heard : Finset (L × Option (Fin D) × Mem)

/-- A deterministic **program** with memory type `Mem`. -/
structure Algo (L : Type) (D : ℕ) (Mem : Type) where
  /-- the memory at wake-up; it holds the agent's own label -/
  init : L → Mem
  /-- the memory after the perception of a round -/
  update : Mem → Percept L D Mem → Mem
  /-- the port the agent leaves by (`none`: it stays) -/
  act : Mem → Option (Fin D)
  /-- the halting states: an agent in such a state has declared termination and stops -/
  halt : Mem → Bool

/-- An **instance**: the network, and everything the adversary (or the variant) chooses. -/
structure Instance (V L : Type) (D : ℕ) (Mem ι : Type) where
  /-- the network -/
  G : PortGraph V D
  /-- the start node of every agent -/
  start : ι → V
  /-- the (true) label of every agent -/
  label : ι → L
  /-- the round in which the adversary wakes the agent (`none`: it does not) -/
  wake : ι → Option ℕ
  /-- the Byzantine agents -/
  byz : ι → Bool
  /-- the port a Byzantine agent takes in each round -/
  bmove : ℕ → ι → Option (Fin D)
  /-- the label a Byzantine agent shows in each round -/
  bshow : ℕ → ι → L
  /-- what a Byzantine agent says in each round (port of entry, memory) -/
  bsay : ℕ → ι → Option (Fin D) × Mem

/-- The **state** after some rounds: positions, ports of entry, memories (`none`: dormant)
and the ghost walks. -/
structure State (V : Type) (D : ℕ) (Mem ι : Type) where
  /-- the node of every agent -/
  pos : ι → V
  /-- the port by which it entered its node in the last round -/
  entry : ι → Option (Fin D)
  /-- the memory of every good agent (`none`: dormant) -/
  mem : ι → Option Mem
  /-- the ports it has traversed (ghost) -/
  walk : ι → List (Fin D)

variable {V L Mem ι : Type} {D : ℕ} [Fintype ι] (A : Algo L D Mem) (I : Instance V L D Mem ι)

/-- The port an agent chooses in round `t`. -/
def port (t : ℕ) (s : State V D Mem ι) (i : ι) : Option (Fin D) :=
  if I.byz i then I.bmove t i else
    match s.mem i with
    | none => none
    | some m => if A.halt m then none else A.act m

/-- Only existing ports are traversed. -/
def validPort (G : PortGraph V D) (v : V) : Option (Fin D) → Option (Fin D)
  | some p => if p.val < G.degree v then some p else none
  | none => none

/-- The port actually traversed in round `t`. -/
def moved (t : ℕ) (s : State V D Mem ι) (i : ι) : Option (Fin D) :=
  validPort I.G (s.pos i) (port A I t s i)

/-- The node after round `t`. -/
def newPos (t : ℕ) (s : State V D Mem ι) (i : ι) : V :=
  reach I.G (s.pos i) (moved A I t s i).toList

/-- The port of entry after round `t`. -/
def newEntry (t : ℕ) (s : State V D Mem ι) (i : ι) : Option (Fin D) :=
  (moved A I t s i).map (I.G.rev (s.pos i))

/-- The walk after round `t`. -/
def newWalk (t : ℕ) (s : State V D Mem ι) (i : ι) : List (Fin D) :=
  s.walk i ++ (moved A I t s i).toList

/-- A good agent is **awake** after round `t`: it was awake, or the adversary wakes it in
this round, or an agent that was active (awake, or Byzantine) visits its node. -/
def awake (t : ℕ) (s : State V D Mem ι) (i : ι) : Prop :=
  (s.mem i).isSome ∨ I.wake i = some t ∨
    ∃ j, j ≠ i ∧ (I.byz j = true ∨ (s.mem j).isSome) ∧ newPos A I t s j = newPos A I t s i

/-- What an agent communicates in round `t`: a good agent its label, its port of entry and its
memory; a Byzantine agent whatever the adversary chooses. -/
def tells (t : ℕ) (s : State V D Mem ι) (j : ι) : L × Option (Fin D) × Mem :=
  if I.byz j then (I.bshow t j, I.bsay t j)
  else (I.label j, newEntry A I t s j, (s.mem j).getD (A.init (I.label j)))

open Classical in
/-- The messages an agent hears in round `t`: those of the other agents on its node that are
awake or Byzantine. -/
noncomputable def heard (t : ℕ) (s : State V D Mem ι) (i : ι) :
    Finset (L × Option (Fin D) × Mem) :=
  (Finset.univ.filter fun j => j ≠ i ∧ (I.byz j = true ∨ awake A I t s j) ∧
    newPos A I t s j = newPos A I t s i).image (tells A I t s)

/-- The perception of round `t`. -/
noncomputable def percept (t : ℕ) (s : State V D Mem ι) (i : ι) : Percept L D Mem :=
  ⟨I.G.degree (newPos A I t s i), newEntry A I t s i, heard A I t s i⟩

open Classical in
/-- The memory after round `t`: a halted agent keeps its memory; an awake agent updates it;
an agent woken in this round starts from `init` of its label. -/
noncomputable def newMem (t : ℕ) (s : State V D Mem ι) (i : ι) : Option Mem :=
  if I.byz i then none else
    match s.mem i with
    | some m => if A.halt m then some m else some (A.update m (percept A I t s i))
    | none => if awake A I t s i then some (A.update (A.init (I.label i)) (percept A I t s i))
      else none

/-- One synchronous **round**. -/
noncomputable def step (t : ℕ) (s : State V D Mem ι) : State V D Mem ι :=
  ⟨newPos A I t s, newEntry A I t s, newMem A I t s, newWalk A I t s⟩

/-- The initial state: every agent at its start node, dormant. -/
def initState : State V D Mem ι := ⟨I.start, fun _ => none, fun _ => none, fun _ => []⟩

/-- The **run**. -/
noncomputable def run : ℕ → State V D Mem ι
  | 0 => initState I
  | t + 1 => step A I t (run t)

/-- A good agent has **halted** (declared termination) in the state `s`. -/
def Halted (s : State V D Mem ι) (i : ι) : Prop := ∃ m, s.mem i = some m ∧ A.halt m = true

/-- All the agents stand on one node after `t` rounds. -/
def AllMeet (t : ℕ) : Prop := ∃ v, ∀ i, (run A I t).pos i = v

/-- **Gathering with termination**: in some round all good agents stand on one node and all
of them enter a halting state in that very round. -/
def GathersWithTermination : Prop :=
  ∃ t v, ∀ i, I.byz i = false → (run A I t).pos i = v ∧ Halted A (run A I t) i ∧
    ∀ t' < t, ¬ Halted A (run A I t') i

/-! ### The constraints of the variants -/

/-- The agents start at distinct nodes. -/
def StartsDistinct : Prop := Function.Injective I.start
/-- The labels are distinct (labelled agents). -/
def LabelsDistinct : Prop := Function.Injective I.label
open Classical in
/-- At most `f` agents are Byzantine. -/
def ByzBound (f : ℕ) : Prop := (Finset.univ.filter fun i => I.byz i = true).card ≤ f
open Classical in
/-- The number of good agents. -/
noncomputable def goodCount : ℕ := (Finset.univ.filter fun i => I.byz i = false).card
/-- Weakly Byzantine agents cannot change their label. -/
def WeaklyByzantine : Prop := ∀ t i, I.byz i = true → I.bshow t i = I.label i
/-- The adversary wakes at least one good agent. -/
def SomeGoodWoken : Prop := ∃ i, I.byz i = false ∧ (I.wake i).isSome
/-- The adversary wakes all the agents in round 0. -/
def Simultaneous : Prop := ∀ i, I.wake i = some 0
/-- No agent is Byzantine. -/
def NoByz : Prop := ∀ i, I.byz i = false

end Model

/-! ## Basic facts about the run -/

section RunFacts

variable {V L Mem ι : Type} {D : ℕ} [Fintype ι] (A : Algo L D Mem) (I : Instance V L D Mem ι)

theorem validPort_valid (G : PortGraph V D) (v : V) (o : Option (Fin D)) :
    ValidWalk G v (validPort G v o).toList := by
  cases o with
  | none => simp [validPort, ValidWalk]
  | some p =>
    by_cases h : p.val < G.degree v
    · simp [validPort, h, ValidWalk]
    · simp [validPort, h, ValidWalk]

/-- The walk invariant: every agent stands where its valid walk from its start leads. -/
def WalkInv (s : State V D Mem ι) : Prop :=
  ∀ i, ValidWalk I.G (I.start i) (s.walk i) ∧ s.pos i = reach I.G (I.start i) (s.walk i)

variable {A I}

theorem newWalk_inv {t : ℕ} {s : State V D Mem ι} (h : WalkInv I s) (i : ι) :
    ValidWalk I.G (I.start i) (newWalk A I t s i) ∧
      newPos A I t s i = reach I.G (I.start i) (newWalk A I t s i) := by
  obtain ⟨hv, hp⟩ := h i
  refine ⟨?_, ?_⟩
  · rw [newWalk, validWalk_append, ← hp]
    exact ⟨hv, validPort_valid _ _ _⟩
  · rw [newPos, newWalk, reach_append, ← hp]

theorem run_inv (t : ℕ) : WalkInv I (run A I t) := by
  induction t with
  | zero => intro i; exact ⟨trivial, rfl⟩
  | succ t ih => exact fun i => newWalk_inv ih i

theorem newMem_isSome {t : ℕ} {s : State V D Mem ι} {i : ι} (hb : I.byz i = false)
    (ha : awake A I t s i) : (newMem A I t s i).isSome := by
  unfold newMem
  simp only [hb, Bool.false_eq_true, ite_false]
  cases hm : s.mem i with
  | some m => by_cases h : A.halt m <;> simp [h]
  | none => simp [ha]

/-- Under the simultaneous wake-up every good agent is awake in every round. -/
theorem awake_of_simultaneous (hsim : Simultaneous I) (t : ℕ) (i : ι) (hb : I.byz i = false) :
    awake A I t (run A I t) i := by
  induction t with
  | zero => exact Or.inr (Or.inl (hsim i))
  | succ t ih => exact Or.inl (newMem_isSome hb ih)

open Classical in
/-- Under the simultaneous wake-up an agent hears every other agent on its node. -/
theorem heard_of_simultaneous (hsim : Simultaneous I) (t : ℕ) (i : ι) :
    heard A I t (run A I t) i = (Finset.univ.filter fun j => j ≠ i ∧
      newPos A I t (run A I t) j = newPos A I t (run A I t) i).image
      (tells A I t (run A I t)) := by
  unfold heard
  congr 1
  apply Finset.filter_congr
  intro j _
  have : I.byz j = true ∨ awake A I t (run A I t) j := by
    cases hb : I.byz j
    · exact Or.inr (awake_of_simultaneous hsim t j hb)
    · exact Or.inl rfl
  simp only [this, true_and]

theorem port_eq_of_mem {t : ℕ} {s : State V D Mem ι} {i j : ι} (hi : I.byz i = false)
    (hj : I.byz j = false) (hm : s.mem i = s.mem j) : port A I t s i = port A I t s j := by
  simp [port, hi, hj, hm]

end RunFacts

/-! ## Homologs: agents with the same enhanced view behave identically -/

section Homologs

variable {V L Mem ι : Type} {D : ℕ} [Fintype ι] {A : Algo L D Mem} {I : Instance V L D Mem ι}

/-- Two good agents with the same memory and the same walk from starts with the same view
traverse the same port. -/
theorem moved_eq {t : ℕ} {s : State V D Mem ι} (hinv : WalkInv I s) {X Y : ι}
    (hX : I.byz X = false) (hY : I.byz Y = false)
    (hv : SameView I.G (I.start X) (I.start Y)) (hm : s.mem X = s.mem Y)
    (hw : s.walk X = s.walk Y) : moved A I t s X = moved A I t s Y := by
  have hdeg : I.G.degree (s.pos X) = I.G.degree (s.pos Y) := by
    rw [(hinv X).2, (hinv Y).2, ← hw]
    exact (hv.2 _ (hinv X).1).1
  unfold moved
  rw [port_eq_of_mem hX hY hm]
  cases port A I t s Y with
  | none => rfl
  | some p => simp [validPort, hdeg]

theorem newWalk_eq {t : ℕ} {s : State V D Mem ι} (hinv : WalkInv I s) {X Y : ι}
    (hX : I.byz X = false) (hY : I.byz Y = false)
    (hv : SameView I.G (I.start X) (I.start Y)) (hm : s.mem X = s.mem Y)
    (hw : s.walk X = s.walk Y) : newWalk A I t s X = newWalk A I t s Y := by
  simp [newWalk, hw, moved_eq hinv hX hY hv hm hw]

theorem newEntry_eq {t : ℕ} {s : State V D Mem ι} (hinv : WalkInv I s) {X Y : ι}
    (hX : I.byz X = false) (hY : I.byz Y = false)
    (hv : SameView I.G (I.start X) (I.start Y)) (hm : s.mem X = s.mem Y)
    (hw : s.walk X = s.walk Y) : newEntry A I t s X = newEntry A I t s Y := by
  have hsv : SameView I.G (s.pos X) (s.pos Y) := by
    rw [(hinv X).2, (hinv Y).2, ← hw]
    exact hv.along _ (hinv X).1
  unfold newEntry
  rw [← moved_eq hinv hX hY hv hm hw]
  cases hmv : moved A I t s X with
  | none => rfl
  | some p =>
    have hp : p.val < I.G.degree (s.pos X) := by
      have := validPort_valid I.G (s.pos X) (port A I t s X)
      rw [← moved, hmv] at this
      exact this.1
    simp [hsv.rev_eq p hp]

/-- Two agents with the same view and the same walk never stand on the same node. -/
theorem never_meet_of_same_walk (hinj : Function.Injective I.start) {X Y : ι} (hXY : X ≠ Y)
    (hv : SameView I.G (I.start X) (I.start Y)) (w : List (Fin D))
    (hw : ValidWalk I.G (I.start X) w) :
    reach I.G (I.start X) w ≠ reach I.G (I.start Y) w :=
  fun he => hXY (hinj (hv.eq_of_reach_eq w hw he))

/-- The inclusion step of the homolog induction: whatever `X` hears, its homolog `Y` hears. -/
theorem heard_subset (hnb : NoByz I) (hinj : Function.Injective I.start) {t : ℕ}
    {s : State V D Mem ι} (hinv : WalkInv I s) (hawake : ∀ j, awake A I t s j)
    (IH : ∀ X Y, SameEnhancedView I.G I.start I.label (I.start X) (I.start Y) →
      s.mem X = s.mem Y ∧ s.walk X = s.walk Y)
    {X Y : ι} (hXY : SameEnhancedView I.G I.start I.label (I.start X) (I.start Y)) :
    heard A I t s X ⊆ heard A I t s Y := by
  classical
  intro x hx
  simp only [heard, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨Z, ⟨hZX, _, hpos⟩, rfl⟩ := hx
  obtain ⟨vX, pX⟩ := newWalk_inv (A := A) (t := t) hinv X
  obtain ⟨vZ, pZ⟩ := newWalk_inv (A := A) (t := t) hinv Z
  obtain ⟨vY, pY⟩ := newWalk_inv (A := A) (t := t) hinv Y
  set wX := newWalk A I t s X
  set wZ := newWalk A I t s Z
  set m := back I.G (I.start Z) wZ
  have hmeet : reach I.G (I.start X) wX = reach I.G (I.start Z) wZ := by rw [← pX, ← pZ, hpos]
  have hm : ValidWalk I.G (reach I.G (I.start X) wX) m := by
    rw [hmeet]; exact (back_spec _ _ vZ).1
  have hq : ValidWalk I.G (I.start X) (wX ++ m) := (validWalk_append _ _ _).2 ⟨vX, hm⟩
  have hreach : reach I.G (I.start X) (wX ++ m) = I.start Z := by
    rw [reach_append, hmeet]; exact (back_spec _ _ vZ).2
  obtain ⟨Z', hZ'st, hZ'lab⟩ :=
    (hXY.2 (wX ++ m) hq (I.label Z)).1 ⟨Z, hreach.symm, rfl⟩
  have hZZ' : SameEnhancedView I.G I.start I.label (I.start Z) (I.start Z') := by
    rw [← hreach, hZ'st]; exact hXY.along _ hq
  obtain ⟨hmZ, hwZ⟩ := IH Z Z' hZZ'
  obtain ⟨hmX, hwX⟩ := IH X Y hXY
  have hwZ' : newWalk A I t s Z' = wZ :=
    (newWalk_eq hinv (hnb Z) (hnb Z') hZZ'.1 hmZ hwZ).symm
  have hwY : newWalk A I t s Y = wX :=
    (newWalk_eq hinv (hnb X) (hnb Y) hXY.1 hmX hwX).symm
  -- the homolog `Z'` stands on the node of `Y`
  have hposZ' : newPos A I t s Z' = newPos A I t s Y := by
    rw [(newWalk_inv hinv Z').2, pY, hwZ', hwY, hZ'st, reach_append]
    set u := reach I.G (I.start Y) wX
    have hsv : SameView I.G (reach I.G (I.start X) wX) u := hXY.1.along wX vX
    have hmu : ValidWalk I.G u m := (hsv.1 m).1 hm
    have hb : back I.G u m = wZ := by
      rw [← hsv.back_eq m hm, hmeet]
      exact back_back _ _ vZ
    calc reach I.G (reach I.G u m) wZ = reach I.G (reach I.G u m) (back I.G u m) := by rw [hb]
      _ = u := (back_spec u m hmu).2
  have hZ'Y : Z' ≠ Y := by
    rintro rfl
    have hZX' : SameEnhancedView I.G I.start I.label (I.start Z) (I.start X) :=
      hZZ'.trans hXY.symm
    obtain ⟨hm2, hw2⟩ := IH Z X hZX'
    have hw3 := newWalk_eq (A := A) (t := t) hinv (hnb Z) (hnb X) hZX'.1 hm2 hw2
    apply never_meet_of_same_walk hinj hZX hZX'.1 wZ vZ
    have h3 : wX = wZ := hw3.symm
    rw [← pZ, hpos, pX, h3]
  refine ⟨Z', ⟨hZ'Y, Or.inr (hawake Z'), hposZ'⟩, ?_⟩
  simp only [tells, hnb Z, hnb Z', Bool.false_eq_true, ite_false, hZ'lab, hmZ,
    newEntry_eq hinv (hnb Z) (hnb Z') hZZ'.1 hmZ hwZ]

/-- **Homologs** ([Dieudonne2016Anonymous], Lemma 3.1, second case, the induction on the round
number): with no Byzantine agent and the simultaneous wake-up, two agents with the same
enhanced view have the same memory and the same walk in every round. -/
theorem homologs_same (hnb : NoByz I) (hsim : Simultaneous I)
    (hinj : Function.Injective I.start) (t : ℕ) :
    ∀ X Y, SameEnhancedView I.G I.start I.label (I.start X) (I.start Y) →
      (run A I t).mem X = (run A I t).mem Y ∧ (run A I t).walk X = (run A I t).walk Y := by
  induction t with
  | zero => intro X Y _; exact ⟨rfl, rfl⟩
  | succ t IH =>
    intro X Y hXY
    have hinv := run_inv (A := A) (I := I) t
    have hawake : ∀ j, awake A I t (run A I t) j :=
      fun j => awake_of_simultaneous hsim t j (hnb j)
    obtain ⟨hm, hw⟩ := IH X Y hXY
    have hheard : heard A I t (run A I t) X = heard A I t (run A I t) Y :=
      Finset.Subset.antisymm (heard_subset hnb hinj hinv hawake IH hXY)
        (heard_subset hnb hinj hinv hawake IH hXY.symm)
    have hwalk := newWalk_eq (A := A) (t := t) hinv (hnb X) (hnb Y) hXY.1 hm hw
    have hdeg : I.G.degree (newPos A I t (run A I t) X) =
        I.G.degree (newPos A I t (run A I t) Y) := by
      rw [(newWalk_inv hinv X).2, (newWalk_inv hinv Y).2, ← hwalk]
      exact (hXY.1.2 _ (newWalk_inv hinv X).1).1
    have hperc : percept A I t (run A I t) X = percept A I t (run A I t) Y := by
      simp only [percept, hdeg, hheard, newEntry_eq hinv (hnb X) (hnb Y) hXY.1 hm hw]
    have hlab := hXY.label_eq hinj
    refine ⟨?_, hwalk⟩
    show newMem A I t (run A I t) X = newMem A I t (run A I t) Y
    unfold newMem
    simp only [hnb X, hnb Y, Bool.false_eq_true, ite_false, hm, hperc, hlab, hawake X,
      hawake Y, ite_true]

/-- **Same view** ([Dieudonne2016Anonymous], Lemma 3.1, first case): with no Byzantine agent,
the simultaneous wake-up, all the agents at nodes with the same view and all with the same
label, all the agents have the same memory and the same walk in every round. -/
theorem sameView_same (hnb : NoByz I) (hsim : Simultaneous I)
    (hinj : Function.Injective I.start)
    (hview : ∀ X Y, SameView I.G (I.start X) (I.start Y)) (hlab : ∀ X Y, I.label X = I.label Y)
    (t : ℕ) : ∀ X Y, (run A I t).mem X = (run A I t).mem Y ∧
      (run A I t).walk X = (run A I t).walk Y := by
  classical
  induction t with
  | zero => intro X Y; exact ⟨rfl, rfl⟩
  | succ t IH =>
    intro X Y
    have hinv := run_inv (A := A) (I := I) t
    have hawake : ∀ j, awake A I t (run A I t) j :=
      fun j => awake_of_simultaneous hsim t j (hnb j)
    have hwalk : ∀ X Y, newWalk A I t (run A I t) X = newWalk A I t (run A I t) Y :=
      fun X Y => newWalk_eq hinv (hnb X) (hnb Y) (hview X Y) (IH X Y).1 (IH X Y).2
    have hempty : ∀ X, heard A I t (run A I t) X = ∅ := by
      intro X
      rw [heard_of_simultaneous hsim]
      apply Finset.image_eq_empty.2
      apply Finset.filter_eq_empty_iff.2
      rintro Z - ⟨hZX, hpos⟩
      apply never_meet_of_same_walk hinj hZX (hview Z X) (newWalk A I t (run A I t) Z)
        (newWalk_inv hinv Z).1
      rw [← (newWalk_inv hinv Z).2, hpos, (newWalk_inv hinv X).2, hwalk X Z]
    obtain ⟨hm, hw⟩ := IH X Y
    have hdeg : I.G.degree (newPos A I t (run A I t) X) =
        I.G.degree (newPos A I t (run A I t) Y) := by
      rw [(newWalk_inv hinv X).2, (newWalk_inv hinv Y).2, ← hwalk X Y]
      exact ((hview X Y).2 _ (newWalk_inv hinv X).1).1
    have hperc : percept A I t (run A I t) X = percept A I t (run A I t) Y := by
      simp only [percept, hdeg, hempty, newEntry_eq hinv (hnb X) (hnb Y) (hview X Y) hm hw]
    refine ⟨?_, hwalk X Y⟩
    show newMem A I t (run A I t) X = newMem A I t (run A I t) Y
    unfold newMem
    simp only [hnb X, hnb Y, Bool.false_eq_true, ite_false, hm, hperc, hlab X Y, hawake X,
      hawake Y, ite_true]

/-- Two distinct agents with the same view and the same walk after `t` rounds are not on the
same node. -/
theorem apart_of_same_walk (hinj : Function.Injective I.start) {X Y : ι} (hXY : X ≠ Y)
    (hv : SameView I.G (I.start X) (I.start Y)) (t : ℕ)
    (hw : (run A I t).walk X = (run A I t).walk Y) :
    (run A I t).pos X ≠ (run A I t).pos Y := by
  have hinv := run_inv (A := A) (I := I) t
  rw [(hinv X).2, (hinv Y).2, ← hw]
  exact never_meet_of_same_walk hinj hXY hv _ (hinv X).1

end Homologs

/-! ## Byzantine agents that mimic a reference run -/

section Simulation

variable {V L Mem ι : Type} {D : ℕ} [Fintype ι] {A : Algo L D Mem}

/-- **Mimicry** ([Dieudonne2014Mischief] §4.3: "agent `k̂` … acts according to the instructions
of Algorithm `A` for label `k`").  Let `R` be a run with no Byzantine agent, and `E` an
instance on the same network, from the same starts, with the simultaneous wake-up in both,
in which every good agent has its label of `R` and every Byzantine agent takes, in each round,
the port its namesake takes in `R`, shows its label of `R` and says what it says in `R`.  Then
the positions and walks of all the agents, and the memories of the good agents, are those of
`R` in every round. -/
theorem simulate (R E : Instance V L D Mem ι) (hG : E.G = R.G) (hst : E.start = R.start)
    (hRnb : NoByz R) (hRsim : Simultaneous R) (hEsim : Simultaneous E)
    (hlab : ∀ i, E.byz i = false → E.label i = R.label i)
    (hmove : ∀ t i, E.byz i = true → E.bmove t i = port A R t (run A R t) i)
    (hshow : ∀ t i, E.byz i = true → E.bshow t i = R.label i)
    (hsay : ∀ t i, E.byz i = true → E.bsay t i =
      (newEntry A R t (run A R t) i, ((run A R t).mem i).getD (A.init (R.label i)))) :
    ∀ t, (run A E t).pos = (run A R t).pos ∧ (run A E t).walk = (run A R t).walk ∧
      ∀ i, E.byz i = false → (run A E t).mem i = (run A R t).mem i := by
  classical
  intro t
  induction t with
  | zero => exact ⟨by simp [run, initState, hst], rfl, fun _ _ => rfl⟩
  | succ t IH =>
    obtain ⟨hpos, hwalk, hmem⟩ := IH
    have hport : ∀ i, port A E t (run A E t) i = port A R t (run A R t) i := by
      intro i
      cases hb : E.byz i
      · simp [port, hb, hRnb i, hmem i hb]
      · simp only [port, hb, ite_true]; exact hmove t i hb
    have hmoved : ∀ i, moved A E t (run A E t) i = moved A R t (run A R t) i := by
      intro i; simp only [moved, hport, hG, hpos]
    have hnpos : ∀ i, newPos A E t (run A E t) i = newPos A R t (run A R t) i := by
      intro i; simp only [newPos, hmoved, hG, hpos]
    have hnent : ∀ i, newEntry A E t (run A E t) i = newEntry A R t (run A R t) i := by
      intro i; simp only [newEntry, hmoved, hG, hpos]
    have htells : ∀ j, tells A E t (run A E t) j = tells A R t (run A R t) j := by
      intro j
      cases hb : E.byz j
      · simp [tells, hb, hRnb j, hlab j hb, hnent j, hmem j hb]
      · simp only [tells, hb, hRnb j, ite_true, Bool.false_eq_true, ite_false]
        rw [hshow t j hb, hsay t j hb]
    have hheard : ∀ i, heard A E t (run A E t) i = heard A R t (run A R t) i := by
      intro i
      rw [heard_of_simultaneous hEsim, heard_of_simultaneous hRsim]
      simp only [hnpos]
      exact Finset.image_congr (fun j _ => htells j)
    have hperc : ∀ i, percept A E t (run A E t) i = percept A R t (run A R t) i := by
      intro i; simp only [percept, hnpos, hnent, hheard, hG]
    refine ⟨funext hnpos, funext fun i => by
      show newWalk A E t (run A E t) i = newWalk A R t (run A R t) i
      unfold newWalk; rw [hwalk, hmoved],
      fun i hb => ?_⟩
    show newMem A E t (run A E t) i = newMem A R t (run A R t) i
    unfold newMem
    simp only [hb, hRnb i, Bool.false_eq_true, ite_false, hmem i hb, hperc, hlab i hb,
      awake_of_simultaneous hEsim t i hb, awake_of_simultaneous hRsim t i (hRnb i), ite_true]

end Simulation

/-! ## The goal can be met: a sanity check of the model -/

section Sanity

variable {V L Mem ι : Type} {D : ℕ} [Fintype ι]

/-- The program that declares termination at once. -/
def haltAtOnce (L : Type) (D : ℕ) : Algo L D Unit :=
  ⟨fun _ => (), fun _ _ => (), fun _ => none, fun _ => true⟩

/-- **Gathering with termination is not vacuous**: when there is exactly one good agent and the
adversary wakes it, the program that halts at once gathers with termination, whatever the
Byzantine agents do.  (So the goal is satisfiable in the model, and the lower bounds proved in
it are not vacuous.) -/
theorem haltAtOnce_gathers (I : Instance V L D Unit ι) (g : ι)
    (hone : ∀ i, I.byz i = false → i = g) (hg : I.byz g = false) (w : ℕ)
    (hw : I.wake g = some w) : GathersWithTermination (haltAtOnce L D) I := by
  classical
  -- first round in which `g` is awake
  have hex : ∃ t, ((run (haltAtOnce L D) I t).mem g).isSome := by
    refine ⟨w + 1, ?_⟩
    exact newMem_isSome (A := haltAtOnce L D) (s := run (haltAtOnce L D) I w) hg
      (Or.inr (Or.inl hw))
  let t := Nat.find hex
  have ht : ((run (haltAtOnce L D) I t).mem g).isSome := Nat.find_spec hex
  have hbefore : ∀ t' < t, ¬ ((run (haltAtOnce L D) I t').mem g).isSome :=
    fun t' h => Nat.find_min hex h
  refine ⟨t, (run (haltAtOnce L D) I t).pos g, fun i hi => ?_⟩
  obtain rfl := hone i hi
  refine ⟨rfl, ?_, fun t' h' => ?_⟩
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ht
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, -⟩
    exact hbefore t' h' (by simp [hm])

end Sanity

/-! ## The speed of an agent -/

/-- **An agent traverses at most one edge per round**: after `t` rounds its walk has at most
`t` ports, so it is at distance at most `t` from its start (the fact used in the lower bound
of §3 of [Dieudonne2014Mischief]). -/
theorem walk_length_le {V L Mem ι : Type} {D : ℕ} [Fintype ι] (A : Algo L D Mem)
    (I : Instance V L D Mem ι) (t : ℕ) (i : ι) : ((run A I t).walk i).length ≤ t := by
  induction t with
  | zero => simp [run, initState]
  | succ t ih =>
    show (newWalk A I t (run A I t) i).length ≤ t + 1
    unfold newWalk
    cases moved A I t (run A I t) i <;> simp <;> omega

end MobilityMatters.Papers.GatheringModel
