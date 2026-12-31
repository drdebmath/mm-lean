module

public import MobilityMatters.Assemble.GraphAgents.OrientedRing
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine

@[expose] public section

/-!
# The follow primitive of [Molla2020WeakRing] for the graph-agent engine (hub task 783)

**The finding** (engine finding GA-follow, a consequence of E3; hub task 201 G2, ruling of
19 Nov 2026).  In the engine `Common.step` on `graphAgentSystem` (= `labelledAgentSystem`), an
agent's *Move* is computed from its own *Look* of the configuration at the beginning of the round:
it cannot move through the port that a co-located agent chooses in the same round.
[Molla2020WeakRing] §3 p.10 assumes exactly that: "one robot (say A) can follow the movement of
the other robot B ... even if B is a Byzantine robot" (and a stationary target, p.10 n.9).

**The source theorem** (contract posted and approved, 8 Dec 2026).  [Molla2020WeakRing] (arXiv v2)
Theorem 2, p.11, with §1.1 pp.3–5 and §3 pp.10–11: for every anonymous `n`-node ring (`n ≥ 3`),
every port numbering, every placement of `n` robots, every assignment of distinct IDs in `[1, n]`
and every known `f ≤ ⌊(n − 4)/17⌋`, the algorithm Opt-Ring-Dispersion (robots know `n`,
`O(log n)` bits, synchronous rounds, all robots awake) achieves Byzantine dispersion in `O(n)`
rounds against every weakly Byzantine set of at most `f` robots.  The algorithm uses the follow
primitive of §3.

**This file.**

* `FollowAct`: a robot's command is a **direct** action of the engine (`AgentAct`: stay, leave by
  a port, terminate) or **follow a robot**, named by its **true ID**: a label `ℓ`, the value the
  follower reads in its view (the label in a co-located robot's light), not an engine index.
* `Profile`: the commands of one round.  **Chains and cycles are excluded by type**: a follow
  command may only name a label whose robots all have direct commands (`Profile.direct_target`).
  A Byzantine robot's command is its actual move, a direct action.
* `resolve`: the same-round resolution.  A direct command moves as in the engine.  The target of
  `follow ℓ` is the co-located robot `j` with `labels j = some ℓ`, unique when the labelling is
  injective (the IDs are distinct).  A follower ends on its target's node: if the target leaves
  by the port `q`, the follower leaves by `q` too and **enters through `G.rev v q`, the reverse of
  the target's port**; if the target stays or terminates, the follower stays.  **If no co-located
  robot has the label `ℓ`, the follower stays** (the deterministic rule of the ruling,
  condition 3).
* `followStep`: one round of the follow engine on `graphAgentSystem`: one *Look* per robot (E3 is
  kept: no post-*Compute* light is read), the follower's own state and light from its own
  *Compute*, with the arrival port pinned; Byzantine robots move by the adversary's direct action.
* `FollowExecution`: the runs of the follow engine.

| source (statement, page) | Lean name | status |
|---|---|---|
| [Molla2020WeakRing] §3 p.10, the follow primitive (direct target: the leader moves or stays, also Byzantine) | `FollowAct`, `Profile`, `resolve`, `followStep`, `FollowExecution` | DEFINED |
| same, "A follows the movement of B" | `resolve_follow_tracks`, `followStep_follow_tracks` (same node), `resolve_follow_entry` (arrival port `G.rev v q`, at a port `q < degree v`) | PROVED |
| older reading recovered on direct commands, for runs without Byzantine robots (`byz = none`) (#201 G2 / E3) | `followStep_ofAlgorithm` (`followStep` = `Common.step` on `graphAgentSystem`), `Execution.toFollow`, `FollowExecution.toExecution`, `FollowExecution.conf_eq_of_ofAlgorithm` | PROVED |
| separating execution (`n = 21`, `f = 1`, robot A of ID 3, Byzantine robot B of ID 1, both at node 0, B leaves by port 0 or port 1) | `legacy_cannot_follow` (every legacy program, both runs legal under `WeakByzantine.meaning`), `follow_tracks_witness` (the follow engine tracks B in both) | PROVED |
| quantified class of the witness | `witness_f_le`, `ring21_labels_mem`, `ring21_labels_injective`, `ring21_labels_admitted` (the instance field `labelBound`) | PROVED |
| general chains and cycles of followers | — | NOT FORMALISED (outside the approved contract; excluded by type) |
| `obligation_Molla2020WeakRing_byzantine_ring_0` and the `_memory` / `_time` optimality rows using its upper bound (`Formalization/Claims/Dispersion/ByzantineRing.lean`) | — | WITHHELD / NOT STATED (#201; this file wires nothing into `model_byzantine_ring`) |

**Affected builder.** `Survey.Dispersion.Models.model_byzantine_ring` (`composeTCounted` with
`axes_byzantine_ring`, `parts_byzantine_ring`) is built on `Common.step` of `graphAgentSystem`, so
it has no follow primitive.  The rooted `paperRingModel FullRings` of the lower-bound subfamily
(`Survey/Dispersion/Proofs.lean`) has no specialised follow builder; its scope is unchanged.  The
direct-command bridge `followStep_ofAlgorithm` is the bridge to the engine.  Wiring this component
into the generated model needs the generator owner (patch text only, not done here).

**The separation.**  `legacy_cannot_follow` says: for every legacy program (every *Compute* of a
robot's view), every schedule, every adversary's environment and every initial configuration with
B on node 0 and the true labels (the start is otherwise arbitrary, with no hypothesis on A's node,
which strengthens the theorem), there are two runs, equal at round 0, both legal under
`WeakByzantine.meaning` with `f = 1` (B faulty and walking), in which B moves to node 1 and to
node 20 respectively; in at least one of them A does not end round 0 on B's node.  It refutes a
legacy implementation of the primitive, not the existence of another dispersion algorithm.

Survey terms: robot, node, ring, scheduler, view.  Agents of the engine are the robots.
-/

namespace MobilityMatters.Assemble.GraphAgents.FollowMove

open MobilityMatters.Common
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-! ## Follow commands and the profiles of a round -/

/-- A robot's command in the follow engine: a **direct** action of the engine, or **follow** the
robot whose **true ID** is the label `ℓ` (the value the follower reads in its view, the label in a
co-located robot's light; not an engine index). -/
inductive FollowAct (L P : Type*) where
  /-- A direct action: stay, leave by a port, terminate. -/
  | direct (a : AgentAct P)
  /-- Follow, in this round, the co-located robot with the label `ℓ`. -/
  | follow (ℓ : L)

namespace FollowAct

/-- The label a command names, if it is a follow command. -/
def target? {L P : Type*} : FollowAct L P → Option L
  | .direct _ => none
  | .follow ℓ => some ℓ

/-- The direct action of a command, if it is direct. -/
def act? {L P : Type*} : FollowAct L P → Option (AgentAct P)
  | .direct a => some a
  | .follow _ => none

/-- A command that names no label to follow (`target? = none`) is direct: its `act?` is `some _`. The proof is by cases: a `direct` command has `act? = some a`, and a `follow ℓ` command has `target? = some ℓ`, which contradicts `h`. -/
theorem act?_isSome_of_target?_none {L P : Type*} {c : FollowAct L P} (h : c.target? = none) :
    c.act?.isSome := by
  cases c with
  | direct a => rfl
  | follow ℓ => simp [target?] at h

end FollowAct

/-- The **commands of one round**, for robots with the labels `labels` (`none`: no label is
visible).  The field `direct_target` excludes chains and cycles of followers by type: a follow
command may only name a label whose robots have direct commands. -/
structure Profile (ι L P : Type*) (labels : ι → Option L) where
  /-- The command of every robot. -/
  cmd : ι → FollowAct L P
  /-- A robot with a named label has a direct command. -/
  direct_target : ∀ i j ℓ, (cmd i).target? = some ℓ → labels j = some ℓ → ((cmd j).act?).isSome

/-- The node reached by a direct action, as in the engine's *Move*: leaving by a port
`q ≥ degree v` (no such edge) is a stay (engine finding of task #2389). -/
def moveNode {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) : AgentAct (Fin D) → V
  | .stay => v
  | .leave q => if q.val < G.degree v then G.nbr v q else v
  | .terminate => v

/-- A follower at the node `v` of a target whose direct action is `a`: if the target leaves by
`q` (a port of `v`), the follower leaves by `q` and enters through `G.rev v q`; otherwise it
stays (a target leaving by a port `q ≥ degree v` stays, engine finding of task #2389).  The second
component is the pinned arrival port (`none`: the follower's own *Compute* sets its port). -/
def followLeader {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) :
    AgentAct (Fin D) → V × Option (Fin D)
  | .leave q => if q.val < G.degree v then (G.nbr v q, some (G.rev v q)) else (v, none)
  | _ => (v, none)

/-- The **same-round resolution** of a profile: the new node of every robot and, for a follower
that moved, its pinned arrival port.  The target of `follow ℓ` is a co-located robot with the
label `ℓ` (the unique one when the labelling is injective); if no co-located robot has the label
`ℓ`, the follower stays. -/
noncomputable def resolve {ι L V : Type*} {D : ℕ} (G : PortGraph V D) (pos : ι → V)
    {labels : ι → Option L} (pr : Profile ι L (Fin D) labels) (i : ι) : V × Option (Fin D) :=
  open Classical in
  match hc : (pr.cmd i).target? with
  | none => (moveNode G (pos i) ((pr.cmd i).act?.getD .stay), none)
  | some ℓ =>
      if hex : ∃ j, pos j = pos i ∧ labels j = some ℓ then
        followLeader G (pos i) ((pr.cmd (Classical.choose hex)).act?.get
          (pr.direct_target i _ ℓ hc (Classical.choose_spec hex).2))
      else (pos i, none)

/-- A direct command moves as in the engine, with no pinned port. -/
theorem resolve_direct {ι L V : Type*} {D : ℕ} (G : PortGraph V D) (pos : ι → V)
    {labels : ι → Option L} (pr : Profile ι L (Fin D) labels) {i : ι} {a : AgentAct (Fin D)}
    (h : pr.cmd i = .direct a) :
    resolve G pos pr i = (moveNode G (pos i) a, none) := by
  unfold resolve
  split
  · next hc => simp [h, FollowAct.act?]
  · next ℓ hc => simp [h, FollowAct.target?] at hc

/-- A follower of the label `ℓ` of a co-located target `j` whose action is `a` moves as
`followLeader`, when the labelling is injective (`j` is then the unique such robot). -/
theorem resolve_follow {ι L V : Type*} {D : ℕ} (G : PortGraph V D) (pos : ι → V)
    {labels : ι → Option L} (hinj : Function.Injective labels) (pr : Profile ι L (Fin D) labels)
    {i j : ι} {ℓ : L} {a : AgentAct (Fin D)} (h : pr.cmd i = .follow ℓ)
    (hl : labels j = some ℓ) (hj : pr.cmd j = .direct a) (hco : pos j = pos i) :
    resolve G pos pr i = followLeader G (pos i) a := by
  unfold resolve
  split
  · next hc => simp [h, FollowAct.target?] at hc
  · next ℓ' hc =>
      have hℓ : ℓ' = ℓ := by simpa [h, FollowAct.target?] using hc.symm
      subst hℓ
      have hex : ∃ k, pos k = pos i ∧ labels k = some ℓ' := ⟨j, hco, hl⟩
      rw [dite_eq_left hex]
      have hk : Classical.choose hex = j := hinj ((Classical.choose_spec hex).2.trans hl.symm)
      have hact : (pr.cmd (Classical.choose hex)).act? = some a := by rw [hk, hj]; rfl
      rw [Option.get_of_mem _ hact]

/-- **If no co-located robot has the named label, the follower stays.** -/
theorem resolve_follow_far {ι L V : Type*} {D : ℕ} (G : PortGraph V D) (pos : ι → V)
    {labels : ι → Option L} (pr : Profile ι L (Fin D) labels) {i : ι} {ℓ : L}
    (h : pr.cmd i = .follow ℓ) (hno : ¬ ∃ j, pos j = pos i ∧ labels j = some ℓ) :
    resolve G pos pr i = (pos i, none) := by
  unfold resolve
  split
  · next hc => simp [h, FollowAct.target?] at hc
  · next ℓ' hc =>
      have hℓ : ℓ' = ℓ := by simpa [h, FollowAct.target?] using hc.symm
      subst hℓ
      rw [dite_eq_right hno]

/-- **A follower ends on its target's node** ([Molla2020WeakRing] §3 p.10: "A can follow the
movement of B"), when the robot with the named label is co-located and the labelling injective. -/
theorem resolve_follow_tracks {ι L V : Type*} {D : ℕ} (G : PortGraph V D) (pos : ι → V)
    {labels : ι → Option L} (hinj : Function.Injective labels) (pr : Profile ι L (Fin D) labels)
    {i j : ι} {ℓ : L} (h : pr.cmd i = .follow ℓ) (hl : labels j = some ℓ)
    (hco : pos j = pos i) :
    (resolve G pos pr i).1 = (resolve G pos pr j).1 := by
  obtain ⟨a, ha⟩ : ∃ a, pr.cmd j = .direct a := by
    have hs := pr.direct_target i j ℓ (by simp [h, FollowAct.target?]) hl
    cases hcj : pr.cmd j with
    | direct a => exact ⟨a, rfl⟩
    | follow k => simp [hcj, FollowAct.act?] at hs
  rw [resolve_follow G pos hinj pr h hl ha hco, resolve_direct G pos pr ha, hco]
  cases a with
  | leave q => simp only [followLeader, moveNode]; split <;> rfl
  | _ => rfl

/-- **The follower's arrival port is the reverse of the target's port.** -/
theorem resolve_follow_entry {ι L V : Type*} {D : ℕ} (G : PortGraph V D) (pos : ι → V)
    {labels : ι → Option L} (hinj : Function.Injective labels) (pr : Profile ι L (Fin D) labels)
    {i j : ι} {ℓ : L} {q : Fin D} (h : pr.cmd i = .follow ℓ) (hl : labels j = some ℓ)
    (hj : pr.cmd j = .direct (.leave q)) (hco : pos j = pos i) (hq : q.val < G.degree (pos i)) :
    resolve G pos pr i = (G.nbr (pos i) q, some (G.rev (pos i) q)) := by
  rw [resolve_follow G pos hinj pr h hl hj hco]
  exact if_pos hq

/-! ## One round of the follow engine on `graphAgentSystem` -/

section Engine

variable {w : GraphAgentInstance} {p : GraphAgentProgram}

/-- A **follow algorithm** on the system `graphAgentSystem w p`: an `Algorithm` of the engine
whose *Compute* outputs a follow command instead of a direct action. -/
structure FollowAlgorithm (w : GraphAgentInstance) (p : GraphAgentProgram) (S : Type) where
  /-- The internal state before the first round. -/
  init : S
  /-- The light before the first round. -/
  initLight : (graphAgentSystem w p).Light
  /-- *Compute*: the new state, the new light and the command. -/
  compute : S → (graphAgentSystem w p).Snap →
    S × (graphAgentSystem w p).Light × FollowAct ℕ (Fin w.D)

/-- The **direct embedding** of an algorithm of the engine: every stay, leave or terminate becomes
a direct command. -/
def FollowAlgorithm.ofAlgorithm {S : Type} (alg : Common.Algorithm (graphAgentSystem w p) S) :
    FollowAlgorithm w p S where
  init := alg.init
  initLight := alg.initLight
  compute := fun s v =>
    let out := alg.compute s v
    (out.1, out.2.1, .direct out.2.2)

/-- What a **Byzantine robot** does in a round, when it is faulty: its actual move (a direct
action: it walks along a port or stays) and its new light and state. -/
abbrev ByzMove (w : GraphAgentInstance) (p : GraphAgentProgram) (S : Type) :=
  Fin p.agents → Option (AgentAct (Fin w.D) × (graphAgentSystem w p).Light × S)

/-- The **commands of a round**: a Byzantine robot's actual move, an active robot's computed
command (one *Look* of the configuration at the beginning of the round), and `stay` for an
inactive robot. -/
noncomputable def cmdOf {S : Type} (fa : FollowAlgorithm w p S) (active : Set (Fin p.agents))
    (adv : (graphAgentSystem w p).Adv) (c : Configuration (graphAgentSystem w p) S)
    (byz : ByzMove w p S) (i : Fin p.agents) : FollowAct ℕ (Fin w.D) :=
  open Classical in
  match byz i with
  | some b => .direct b.1
  | none =>
      if i ∈ active then
        (fa.compute (c i).2 ((graphAgentSystem w p).look adv (fun j => (c j).1) i)).2.2
      else .direct .stay

/-- The **labels the robots read** in the *Look* of a round: the label in every robot's light at
the beginning of the round (`none` when no label is visible). -/
def lookLabels {S : Type} (c : Configuration (graphAgentSystem w p) S) :
    Fin p.agents → Option ℕ :=
  fun j => (c j).1.2.label

/-- The commands of a round have **direct targets only** (no chain, no cycle): every robot with a
label named by a follow command has a direct command. -/
def DirectTargets {S : Type} (fa : FollowAlgorithm w p S) (active : Set (Fin p.agents))
    (adv : (graphAgentSystem w p).Adv) (c : Configuration (graphAgentSystem w p) S)
    (byz : ByzMove w p S) : Prop :=
  ∀ i j ℓ, (cmdOf fa active adv c byz i).target? = some ℓ → lookLabels c j = some ℓ →
    ((cmdOf fa active adv c byz j).act?).isSome

/-- The profile of a round, over the labels the robots read. -/
noncomputable def profileOf {S : Type} (fa : FollowAlgorithm w p S) (active : Set (Fin p.agents))
    (adv : (graphAgentSystem w p).Adv) (c : Configuration (graphAgentSystem w p) S)
    (byz : ByzMove w p S) (hwf : DirectTargets fa active adv c byz) :
    Profile (Fin p.agents) ℕ (Fin w.D) (lookLabels c) :=
  ⟨cmdOf fa active adv c byz, hwf⟩

/-- The light `l` with its port register set to `some e`, when a port is pinned. -/
def pinEntry (l : (graphAgentSystem w p).Light) :
    Option (Fin w.D) → (graphAgentSystem w p).Light
  | none => l
  | some e =>
      let l' : p.Mem w.D := l
      (show p.Mem w.D from { l' with mem := { l'.mem with entry := some e } })

/-- **One round of the follow engine.**  Every active correct robot looks once and computes;
the round's commands are resolved together (`resolve`); a follower keeps its own new state and
light, with the arrival port pinned to the reverse of its target's port; a Byzantine robot walks
by its actual move; an inactive robot is left as it was. -/
noncomputable def followStep {S : Type} (fa : FollowAlgorithm w p S)
    (active : Set (Fin p.agents)) (adv : (graphAgentSystem w p).Adv)
    (c : Configuration (graphAgentSystem w p) S) (byz : ByzMove w p S)
    (hwf : DirectTargets fa active adv c byz) : Configuration (graphAgentSystem w p) S :=
  open Classical in
  let pos : Fin p.agents → Fin w.n := fun j => (c j).1.1
  let pr := profileOf fa active adv c byz hwf
  fun i =>
    match byz i with
    | some b => ((moveNode w.G (pos i) b.1, b.2.1), b.2.2)
    | none =>
        if i ∈ active then
          let out := fa.compute (c i).2 ((graphAgentSystem w p).look adv (fun j => (c j).1) i)
          let r := resolve w.G pos pr i
          ((r.1, pinEntry out.2.1 r.2), out.1)
        else c i

/-- The direct embedding has direct targets only, in every round with no Byzantine robot. -/
theorem directTargets_ofAlgorithm {S : Type} (alg : Common.Algorithm (graphAgentSystem w p) S)
    (active : Set (Fin p.agents)) (adv : (graphAgentSystem w p).Adv)
    (c : Configuration (graphAgentSystem w p) S) :
    DirectTargets (FollowAlgorithm.ofAlgorithm alg) active adv c (fun _ => none) := by
  intro i j ℓ h _
  exfalso
  by_cases hi : i ∈ active <;>
    simp [cmdOf, hi, FollowAlgorithm.ofAlgorithm, FollowAct.target?] at h

/-- **The older reading is recovered on direct commands**: with every command direct and no
Byzantine robot, a round of the follow engine is the round `Common.step` of the engine on
`graphAgentSystem`: the same configuration, from the same configuration, schedule and
adversary's choice. -/
theorem followStep_ofAlgorithm {S : Type} (alg : Common.Algorithm (graphAgentSystem w p) S)
    (active : Set (Fin p.agents)) (adv : (graphAgentSystem w p).Adv)
    (c : Configuration (graphAgentSystem w p) S) :
    followStep (FollowAlgorithm.ofAlgorithm alg) active adv c (fun _ => none)
        (directTargets_ofAlgorithm alg active adv c) =
      Common.step (graphAgentSystem w p) alg active adv c := by
  funext i
  by_cases hi : i ∈ active
  · have hcmd : cmdOf (FollowAlgorithm.ofAlgorithm alg) active adv c (fun _ => none) i =
        .direct (alg.compute (c i).2
          ((graphAgentSystem w p).look adv (fun j => (c j).1) i)).2.2 := by
      simp [cmdOf, hi, FollowAlgorithm.ofAlgorithm]
    simp only [followStep, Common.step, hi, ↓reduceIte]
    rw [resolve_direct w.G (fun j => (c j).1.1)
      (profileOf _ active adv c _ (directTargets_ofAlgorithm alg active adv c)) hcmd]
    cases halg : (alg.compute (c i).2
        ((graphAgentSystem w p).look adv (fun j => (c j).1) i)).2.2 <;>
      simp [FollowAlgorithm.ofAlgorithm, halg, moveNode, pinEntry] <;> rfl
  · simp [followStep, Common.step, hi]

/-- **A follower ends the round on its target's node**, for an active correct follower of the
label `ℓ` of a co-located robot `j` (also a Byzantine target, which walks by its actual move), when
the labels read are distinct. -/
theorem followStep_follow_tracks {S : Type} (fa : FollowAlgorithm w p S)
    (active : Set (Fin p.agents)) (adv : (graphAgentSystem w p).Adv)
    (c : Configuration (graphAgentSystem w p) S) (byz : ByzMove w p S)
    (hwf : DirectTargets fa active adv c byz) (hinj : Function.Injective (lookLabels c))
    {i j : Fin p.agents} {ℓ : ℕ} (hbi : byz i = none)
    (hi : i ∈ active) (hj : j ∈ active ∨ byz j ≠ none)
    (h : cmdOf fa active adv c byz i = .follow ℓ) (hl : lookLabels c j = some ℓ)
    (hco : (c j).1.1 = (c i).1.1) :
    (followStep fa active adv c byz hwf i).1.1 = (followStep fa active adv c byz hwf j).1.1 := by
  have key := resolve_follow_tracks w.G (fun k => (c k).1.1) hinj
    (profileOf fa active adv c byz hwf) (i := i) (j := j) h hl hco
  have ei : (followStep fa active adv c byz hwf i).1.1 =
      (resolve w.G (fun k => (c k).1.1) (profileOf fa active adv c byz hwf) i).1 := by
    simp only [followStep, hbi, hi, ↓reduceIte]
    try rfl
  rw [ei, key]
  cases hbj : byz j with
  | some b =>
      have hcj : cmdOf fa active adv c byz j = .direct b.1 := by simp [cmdOf, hbj]
      simp only [followStep, hbj]
      rw [resolve_direct w.G (fun k => (c k).1.1) (profileOf fa active adv c byz hwf) hcj]
      try rfl
  | none =>
      have hja : j ∈ active := by
        rcases hj with hj | hj
        · exact hj
        · exact absurd hbj hj
      simp only [followStep, hbj, hja, ↓reduceIte]
      try rfl

/-- `followStep` depends on the Byzantine moves only through their value. -/
theorem followStep_congr_byz {S : Type} {fa : FollowAlgorithm w p S}
    {active : Set (Fin p.agents)} {adv : (graphAgentSystem w p).Adv}
    {c : Configuration (graphAgentSystem w p) S} {b b' : ByzMove w p S} (hb : b = b')
    (hw : DirectTargets fa active adv c b) (hw' : DirectTargets fa active adv c b') :
    followStep fa active adv c b hw = followStep fa active adv c b' hw' := by
  subst hb; rfl

/-! ## Runs of the follow engine -/

/-- A **run of the follow engine**: configurations, schedule, adversary's choices, the Byzantine
robots' actual moves, and in every round commands with direct targets only. -/
structure FollowExecution {S : Type} (fa : FollowAlgorithm w p S) where
  /-- The configuration at the beginning of round `t`. -/
  conf : ℕ → Configuration (graphAgentSystem w p) S
  /-- The round schedule. -/
  sched : Schedule.RoundSchedule (Fin p.agents)
  /-- The adversary's choice in each round. -/
  adv : ℕ → (graphAgentSystem w p).Adv
  /-- The Byzantine robots' actual moves in each round. -/
  byz : ℕ → ByzMove w p S
  /-- Direct targets only, in every round. -/
  wf : ∀ t, DirectTargets fa (sched t) (adv t) (conf t) (byz t)
  /-- The configurations are produced by `followStep`. -/
  step_eq : ∀ t, conf (t + 1) = followStep fa (sched t) (adv t) (conf t) (byz t) (wf t)

/-- **Lift to runs (engine to follow engine)**: every run of the engine is a run of the follow
engine of the direct embedding, with the same configurations, schedule and adversary. -/
noncomputable def Execution.toFollow {S : Type}
    {alg : Common.Algorithm (graphAgentSystem w p) S}
    (e : Common.Execution (graphAgentSystem w p) alg) :
    FollowExecution (FollowAlgorithm.ofAlgorithm alg) where
  conf := e.conf
  sched := e.sched
  adv := e.adv
  byz := fun _ _ => none
  wf := fun t => directTargets_ofAlgorithm alg (e.sched t) (e.adv t) (e.conf t)
  step_eq := fun t => by rw [followStep_ofAlgorithm]; exact e.step_eq t

/-- **Lift to runs (follow engine to engine)**: a run of the follow engine of the direct embedding
with no Byzantine robot is a run of the engine. -/
noncomputable def FollowExecution.toExecution {S : Type}
    {alg : Common.Algorithm (graphAgentSystem w p) S}
    (e : FollowExecution (FollowAlgorithm.ofAlgorithm alg)) (hb : ∀ t, e.byz t = fun _ => none) :
    Common.Execution (graphAgentSystem w p) alg where
  conf := e.conf
  sched := e.sched
  adv := e.adv
  step_eq := fun t => by
    rw [e.step_eq t, followStep_congr_byz (hb t) (e.wf t)
      (directTargets_ofAlgorithm alg (e.sched t) (e.adv t) (e.conf t)), followStep_ofAlgorithm]

/-- **Pointwise agreement of runs**: a run of the follow engine of the direct embedding with no
Byzantine robot and a run of the engine from the same initial configuration, schedule and
adversary have the same configurations in every round. -/
theorem FollowExecution.conf_eq_of_ofAlgorithm {S : Type}
    {alg : Common.Algorithm (graphAgentSystem w p) S}
    (e : FollowExecution (FollowAlgorithm.ofAlgorithm alg)) (hb : ∀ t, e.byz t = fun _ => none)
    (e' : Common.Execution (graphAgentSystem w p) alg) (h0 : e.conf 0 = e'.conf 0)
    (hs : e.sched = e'.sched) (ha : e.adv = e'.adv) : e.conf = e'.conf :=
  Common.Execution.unique (e := e.toExecution hb) (e' := e') h0 hs ha

end Engine

/-! ## The separating execution: `n = 21`, `f = 1` -/

open MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults

/-- The **IDs** of the witness, in `[1, 21]`: robot `i` has ID `(i + 1) mod 21 + 1`, so robot `20`
(the Byzantine robot B) has ID 1 and robot `1` (the robot A) has ID 3. -/
def ring21Labels (i : Fin 21) : ℕ := (i.val + 1) % 21 + 1

/-- The **21-node ring with 21 robots**, all on node `0`, 20 good robots (the first 20) and one
robot that may be faulty, robot `20`.  `labelBound := 1`: the field `GraphAgentInstance.labelBound`
(`Assemble/GraphAgents/Core.lean`) says the labels are below `team + labelBound`, the conjunct
`∀ i, w.labels i < w.team + w.labelBound` of `Compose.Parts.instanceOk`; with IDs in `[1, 21]`
and `team = 21` the least admissible value is `1` (`ring21_labels_admitted`). -/
def ring21 : GraphAgentInstance where
  n := 21
  D := 2
  G := OrientedRing.ringPorts 21 (by norm_num)
  H := OrientedRing.ringGraph 21 (by norm_num)
  hAdj := OrientedRing.ringGraph_decRel 21 (by norm_num)
  compat := OrientedRing.ringPorts_compat 21 (by norm_num)
  team := 21
  hteam := by norm_num
  start := fun _ => 0
  labels := fun i => ring21Labels i
  blackHole := 0
  goodCount := 20
  hgoodCount := by norm_num
  weights := fun _ => 0
  treasure := 0
  labelBound := 1

/-- The fault bound of the witness is in the theorem's class: `1 ≤ ⌊(21 − 4)/17⌋`. -/
theorem witness_f_le : 1 ≤ (21 - 4) / 17 := by norm_num

/-- The IDs are in `[1, 21]`. -/
theorem ring21_labels_mem (i : Fin 21) : 1 ≤ ring21Labels i ∧ ring21Labels i ≤ 21 := by
  unfold ring21Labels; omega

/-- **The IDs are admitted by the instance field `labelBound`**: every label is below
`team + labelBound = 22` (the bound of `GraphAgentInstance.labelBound`, `Compose.Parts.instanceOk`). -/
theorem ring21_labels_admitted (i : Fin ring21.team) :
    ring21.labels i < ring21.team + ring21.labelBound := by
  show ring21Labels i < 21 + 1
  have := (ring21_labels_mem i).2
  omega

/-- The IDs are distinct. -/
theorem ring21_labels_injective : Function.Injective ring21Labels := by
  intro a b h
  unfold ring21Labels at h
  apply Fin.ext
  have := a.isLt; have := b.isLt
  omega

/-- Robot B has ID 1, robot A has ID 3. -/
theorem ring21_ids : ring21Labels 20 = 1 ∧ ring21Labels 1 = 3 := by decide

/-- The two continuations of B: port `0` leads node `0` to node `1`, port `1` to node `20`. -/
theorem ring21_ports :
    ring21.G.nbr (0 : Fin 21) ⟨0, by decide⟩ ≠ ring21.G.nbr (0 : Fin 21) ⟨1, by decide⟩ := by
  decide

section Witness

variable {p : GraphAgentProgram} (h : p.agents = ring21.team)

/-- Robot A (ID 3). -/
def robotA : Fin p.agents := ⟨1, by rw [h]; decide⟩

/-- Robot B (ID 1), the Byzantine robot. -/
def robotB : Fin p.agents := ⟨20, by rw [h]; decide⟩

/-- The run in which the good robots follow `Common.step` and B leaves node `0` by the port `k`
in round `0`, then stays, keeping its light and state. -/
noncomputable def byzRun (k : Fin 2) (sched : Schedule.RoundSchedule (Fin p.agents))
    (adv : ℕ → (graphAgentSystem ring21 p).Adv)
    (c0 : Configuration (graphAgentSystem ring21 p) p.stateType) :
    ℕ → Configuration (graphAgentSystem ring21 p) p.stateType
  | 0 => c0
  | t + 1 => fun i =>
      open Classical in
      if i = robotB h then
        (((if t = 0 then ring21.G.nbr (byzRun k sched adv c0 t i).1.1 k
            else (byzRun k sched adv c0 t i).1.1), (byzRun k sched adv c0 t i).1.2),
          (byzRun k sched adv c0 t i).2)
      else Common.step (graphAgentSystem ring21 p) (p.toAlgorithm ring21) (sched t) (adv t)
        (byzRun k sched adv c0 t) i

/-- The relaxed execution of `byzRun`. -/
noncomputable def byzExec (k : Fin 2) (sched : Schedule.RoundSchedule (Fin p.agents))
    (adv : ℕ → (graphAgentSystem ring21 p).Adv)
    (c0 : Configuration (graphAgentSystem ring21 p) p.stateType) :
    Common.RelaxedExecution (graphAgentSystem ring21 p) (p.toAlgorithm ring21) where
  conf := byzRun h k sched adv c0
  sched := sched
  adv := adv

/-- `Common.step` keeps the label of every robot (the label is read-only, `computeFixed`). -/
theorem step_label (sched : Set (Fin p.agents)) (adv : (graphAgentSystem ring21 p).Adv)
    (c : Configuration (graphAgentSystem ring21 p) p.stateType) (i : Fin p.agents) :
    (Common.step (graphAgentSystem ring21 p) (p.toAlgorithm ring21) sched adv c i).1.2.label =
      (c i).1.2.label := by
  by_cases hi : i ∈ sched
  · rw [Common.step_active_light _ _ _ _ _ hi]
    rfl
  · rw [Common.step_inactive _ _ _ _ _ hi]

/-- The labels are constant along `byzRun`. -/
theorem byzRun_label (k : Fin 2) (sched : Schedule.RoundSchedule (Fin p.agents))
    (adv : ℕ → (graphAgentSystem ring21 p).Adv)
    (c0 : Configuration (graphAgentSystem ring21 p) p.stateType) :
    ∀ t i, (byzRun h k sched adv c0 t i).1.2.label = (c0 i).1.2.label := by
  intro t
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
      intro i
      by_cases hi : i = robotB h
      · subst hi
        simp only [byzRun, ↓reduceIte]
        exact ih _
      · simp only [byzRun, hi, ↓reduceIte]
        rw [step_label]
        exact ih i

/-- **Both continuations are legal** under `WeakByzantine.meaning` with `f = 1`: B is the only
faulty robot, it is not a good robot, it walks (one port in round `0`, then it stays), every other
robot follows `Common.step`, and every robot reports its true label. -/
theorem byzExec_legal (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ) (k : Fin 2)
    (sched : Schedule.RoundSchedule (Fin p.agents)) (adv : ℕ → (graphAgentSystem ring21 p).Adv)
    (c0 : Configuration (graphAgentSystem ring21 p) p.stateType)
    (hlab : ∀ i, (c0 i).1.2.label = vis ring21 (Fin.cast h i)) :
    WeakByzantine.meaning.execOk 1 vis h (byzExec h k sched adv c0) := by
  refine ⟨{robotB h}, ⟨Set.finite_singleton _, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro t i hi
    have hi' : i ≠ robotB h := by simpa using hi
    show byzRun h k sched adv c0 (t + 1) i = _
    simp only [byzRun, hi', ↓reduceIte]
    rfl
  · intro t i
    show (byzRun h k sched adv c0 t i).1.2.label = _
    rw [byzRun_label, hlab]
  · intro i hi
    have hi' : i = robotB h := by simpa using hi
    subst hi'
    intro hm
    simp only [goodTeamOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact absurd hm (by show ¬ (20 < 20); omega)
  · intro t i hi
    have hi' : i = robotB h := by simpa using hi
    subst hi'
    show (byzRun h k sched adv c0 (t + 1) (robotB h)).1.1 = (byzRun h k sched adv c0 t (robotB h)).1.1 ∨
      ring21.H.Adj (byzRun h k sched adv c0 t (robotB h)).1.1
        (byzRun h k sched adv c0 (t + 1) (robotB h)).1.1
    by_cases ht : t = 0
    · subst ht
      right
      simp only [byzRun, ↓reduceIte]
      exact (ring21.compat _ _).2 ⟨k, by
        show k.val < 2
        exact k.isLt, rfl⟩
    · left
      simp only [byzRun, ht, ↓reduceIte]

/-- **The separating execution.**  For every legacy program (every *Compute* of a robot's view,
the engine's deterministic step), every schedule, every adversary's environment and every initial
configuration `c0` with B on node `0` and the true labels, the two continuations in which B
leaves by port `0` (to node `1`) or port `1` (to node `20`) are runs legal under
`WeakByzantine.meaning` with `f = 1`, with the same configuration, schedule and adversary at
round `0`; and in at least one of them A does not end round `0` on B's node.  The start `c0` is
arbitrary apart from B on node `0` (and the true labels): there is no hypothesis on A's node and
`c0` need not be `ring21.start`; this strengthens the theorem (the source's run, with A on node `0`
too, is one instance). -/
theorem legacy_cannot_follow (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    (sched : Schedule.RoundSchedule (Fin p.agents)) (adv : ℕ → (graphAgentSystem ring21 p).Adv)
    (c0 : Configuration (graphAgentSystem ring21 p) p.stateType)
    (hlab : ∀ i, (c0 i).1.2.label = vis ring21 (Fin.cast h i))
    (hB : (c0 (robotB h)).1.1 = (0 : Fin 21)) :
    let e₀ := byzExec h ⟨0, by decide⟩ sched adv c0
    let e₁ := byzExec h ⟨1, by decide⟩ sched adv c0
    e₀.conf 0 = e₁.conf 0 ∧ e₀.sched = e₁.sched ∧ e₀.adv = e₁.adv ∧
      WeakByzantine.meaning.execOk 1 vis h e₀ ∧ WeakByzantine.meaning.execOk 1 vis h e₁ ∧
      (agentPosition e₀ 1 (robotA h) ≠ agentPosition e₀ 1 (robotB h) ∨
        agentPosition e₁ 1 (robotA h) ≠ agentPosition e₁ 1 (robotB h)) := by
  intro e₀ e₁
  refine ⟨rfl, rfl, rfl, byzExec_legal h vis _ sched adv c0 hlab,
    byzExec_legal h vis _ sched adv c0 hlab, ?_⟩
  have hAB : robotA h ≠ robotB h := by
    intro hab
    have := congrArg Fin.val hab
    simp [robotA, robotB] at this
  -- A's position after round 0 is the same in both runs: it follows `Common.step` from `c0`.
  have hA : agentPosition e₀ 1 (robotA h) = agentPosition e₁ 1 (robotA h) := by
    show (byzRun h _ sched adv c0 1 (robotA h)).1.1 = (byzRun h _ sched adv c0 1 (robotA h)).1.1
    simp only [byzRun, hAB, ↓reduceIte]
  have hB0 : agentPosition e₀ 1 (robotB h) = ring21.G.nbr (0 : Fin 21) ⟨0, by decide⟩ := by
    show (byzRun h _ sched adv c0 1 (robotB h)).1.1 = _
    simp only [byzRun, ↓reduceIte]
    exact congrArg (fun v : Fin 21 => ring21.G.nbr v ⟨0, by decide⟩) hB
  have hB1 : agentPosition e₁ 1 (robotB h) = ring21.G.nbr (0 : Fin 21) ⟨1, by decide⟩ := by
    show (byzRun h _ sched adv c0 1 (robotB h)).1.1 = _
    simp only [byzRun, ↓reduceIte]
    exact congrArg (fun v : Fin 21 => ring21.G.nbr v ⟨1, by decide⟩) hB
  by_contra hcon
  simp only [ne_eq, not_or, not_not] at hcon
  apply ring21_ports
  rw [← hB0, ← hB1, ← hcon.1, ← hcon.2, hA]

end Witness

/-- **The follow engine tracks B in both continuations**: in a profile over distinct labels where
B (Byzantine, ID `ring21Labels 20 = 1`) leaves node `0` by the port `k` (its actual move, a direct
action) and A, co-located, follows the ID of B, A ends on B's node and enters through the reverse
of B's port, for both ports `k`. -/
theorem follow_tracks_witness {ι : Type*} (pos : ι → Fin 21) {labels : ι → Option ℕ}
    (hinj : Function.Injective labels) (pr : Profile ι ℕ (Fin 2) labels) {a b : ι}
    (k : Fin 2) (hlb : labels b = some (ring21Labels 20)) (hb : pr.cmd b = .direct (.leave k))
    (ha : pr.cmd a = .follow (ring21Labels 20)) (hA : pos a = 0) (hB : pos b = 0) :
    (resolve ring21.G pos pr a).1 = (resolve ring21.G pos pr b).1 ∧
      (resolve ring21.G pos pr a).2 = some (ring21.G.rev (0 : Fin 21) k) := by
  refine ⟨resolve_follow_tracks ring21.G pos hinj pr ha hlb (hB.trans hA.symm), ?_⟩
  have hk : k.val < ring21.G.degree (pos a) := by
    rw [hA]; exact lt_of_lt_of_eq k.isLt (by decide)
  rw [resolve_follow_entry ring21.G pos hinj pr ha hlb hb (hB.trans hA.symm) hk, hA]

end MobilityMatters.Assemble.GraphAgents.FollowMove
