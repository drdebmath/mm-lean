module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Asynchronous agents and an eventually-emerging black hole on rings

The semantics and the assembler of the variant `emerging-ring-async` of the family
`black-hole-search` ([Bonnet2026Searching], §2, pp. 18:3-18:5), as fixed by the Step-1
contract of hub task #341 (4 Dec 2026, approved by the coordinator on 6 Dec 2026).  This is a
leaf file: `Assemble/BlackHole.lean` is not changed; the file reuses its instances (`World`,
`graph`, `home`, `size`, `codeOf`, `Admitted`, `axesToAssumptions`) and defines its own
protocols and its own assembler `assembleEA`.

* (A) **Face-to-face views**: an agent at a node sees the degree, its entry port and the states
  of the other alive agents at the node (`EView`, `mates`).  Agents on a link are invisible
  ("invisible on the edge", p. 18:4).  No whiteboards and no pebbles.
* (B) **Appearance** at the node `u` at the instant `t₀`: from `t₀` on, an agent arriving at `u`
  is destroyed, and at `t₀` every agent that is at `u` (and did not leave it) is destroyed
  (`kill`); an agent in transit from `u` survives ("Agents in node u at time t−1 that do not
  leave u, or those arriving on u at time t′ ≥ t, are killed", p. 18:4).  The home base may be
  the black hole only after one asynchronous round (`Admissible`, p. 18:4).
* (C) **Implicit termination** (p. 18:5): there is no `stop`; every agent carries a suspicion
  (`EProtocol.suspect`), and the goal (`StableFrom`) asks that from some instant on every
  surviving agent either suspects nothing or suspects the black hole forever, and some
  surviving agent suspects it forever.
* (D) **Cost in asynchronous rounds after the appearance** (`roundEnd`, `roundsAfter`,
  `EACostBound`; Table 1, p. 18:3, and p. 18:5).
* (E) **Team**: one team per algorithm, as in the engine; team growth is handled by the
  per-size-class claim of `Claims/BlackHoleSearch/EmergingRingAsync.lean` (A1 of task 172).

## Recorded deviations (for MODEL_NOTES)

* D1 (RECORDED DEVIATION, approved 6 Dec 2026): reading the co-located states and computing
  are one atomic event; the new state is visible to co-located agents at once.  This removes
  interleavings, so upper rows are proved against a weaker scheduler than the source's; lower
  rows are unaffected.
* D2: the suspicion of an agent in transit is read relative to the node it left.
* D3: no pebbles and no whiteboards (Theorem 8's two pebbles are not modelled); the marking
  axis is not read.  No knowledge level without `n`.
* D4: agents see only co-located agents at a node, never agents on a link (faithful).

## Table

| source | Lean name | status |
|---|---|---|
| face-to-face view, p. 18:4 | `EView`, `mates`, `eview` | DEFINED |
| implicit termination, no `stop` (Thm 6, p. 18:13) | `EAction`, `EProtocol.suspect` | DEFINED |
| async events (per-agent delivery, non-FIFO links) | `estep`, `eact`, `earrive` | DEFINED |
| appearance of the black hole, p. 18:4 | `kill`, `killAt`, `active`, `earun`, `nrun` | DEFINED |
| asynchronous round, p. 18:4 | `CycleIn`, `roundEnd`, `roundsAfter` | DEFINED |
| home base safe in the first round, p. 18:4 | `Admissible` | DEFINED |
| implicit termination conditions, p. 18:5 | `Leads`, `StableFrom`, `EASolves` | DEFINED |
| time after the appearance, p. 18:5, Table 1 p. 18:3 | `EACostBound`, `eaCost` | DEFINED |
| the model of `emerging-ring-async` | `assembleEA` | DEFINED |
| S1: the run is the black-hole-free run before `t₀` | `earun_before` | PROVED |
| S2: agents at `u` die at `t₀`, agents in transit from `u` survive | `kill_here`, `kill_spares_transit`, `earun_hole_clear` | PROVED |
| S3: the time is at most any cost bound | `cost_le` | PROVED |
| S4: every size `n ≥ 3` has an admitted ring instance | `admitted_nonvacuous`, `assembleEA_inhabited` | PROVED |
| S5: `EASolves` is not trivially true | `easolves_not_trivial`, `silent_fails` | PROVED |
-/

namespace MobilityMatters.Assemble.BlackHoleEmergingAsync

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole

variable {V : Type*} {S : Type*} {D k : ℕ}

/-! ## Agents -/

/-- What an agent sees at a node: the number of ports, the port through which it entered
(`none` at the home base before its first move), and the states of the **other** alive agents
at the node, in increasing identifier order.  Agents in transit are invisible. -/
structure EView (S : Type*) (D : ℕ) where
  /-- the number of ports of the node -/
  deg : ℕ
  /-- the label, at this node, of the link through which the agent arrived -/
  entry : Option (Fin D)
  /-- the states of the other agents at the node -/
  mates : List S

/-- The action of an agent: wait, or leave through a port.  There is no `stop`: termination is
implicit (explicit termination is unsolvable, [Bonnet2026Searching] Theorem 6, p. 18:13). -/
inductive EAction (D : ℕ) where
  | wait
  | go (p : Fin D)

/-- A **protocol**: the initial state of the agent with each identifier, the rule of an atomic
look-compute event, and the **suspicion** of a state: `none` (⊥), or a port path from the
agent's node to the node it suspects ("distance and direction relative to its own position",
p. 18:4). -/
structure EProtocol (S : Type*) (D : ℕ) where
  /-- the initial state of the agent with a given identifier -/
  init : ℕ → S
  /-- one atomic event: from the state and the view, the new state and the action -/
  act : S → EView S D → S × EAction D
  /-- the suspected location of the black hole, as a port path from the agent's node -/
  suspect : S → Option (List (Fin D))

/-- The **status** of an agent. -/
inductive EStatus (D : ℕ) where
  /-- at a node, ready to act -/
  | here
  /-- in transit on the link of the port `p` of its node -/
  | transit (p : Fin D)
  /-- destroyed by the black hole -/
  | dead
  deriving DecidableEq

/-- A **configuration** (`BlackHoleModel.Config` without the whiteboards). -/
structure EConfig (V S : Type*) (D k : ℕ) where
  /-- the node of every agent (for an agent in transit: the node it left) -/
  pos : Fin k → V
  /-- the status of every agent -/
  status : Fin k → EStatus D
  /-- the port through which every agent entered its node -/
  entry : Fin k → Option (Fin D)
  /-- the state of every agent -/
  state : Fin k → S

/-- The initial configuration: every agent at the home base, in its initial state. -/
def einit (P : EProtocol S D) (h : V) : EConfig V S D k where
  pos := fun _ => h
  status := fun _ => .here
  entry := fun _ => none
  state := fun i => P.init i.val

/-- The states of the other agents that are at the node of `i` (status `here`), in increasing
identifier order. -/
def mates [DecidableEq V] (c : EConfig V S D k) (i : Fin k) : List S :=
  ((List.finRange k).filter fun j =>
    decide (j ≠ i ∧ c.pos j = c.pos i ∧ c.status j = .here)).map c.state

/-- The view of the agent `i`. -/
def eview [DecidableEq V] (N : Net V D) (c : EConfig V S D k) (i : Fin k) : EView S D :=
  ⟨N.degree (c.pos i), c.entry i, mates c i⟩

/-- The status after an action at the node `x`; a port that does not exist is ignored. -/
def eafter (N : Net V D) (x : V) : EAction D → EStatus D
  | .wait => .here
  | .go p => if p.val < N.degree x then .transit p else .here

/-- The agent `i`, at its node, reads the co-located states, computes and acts (one atomic
event, deviation D1). -/
def eact [DecidableEq V] (N : Net V D) (P : EProtocol S D) (c : EConfig V S D k) (i : Fin k) :
    EConfig V S D k :=
  let r := P.act (c.state i) (eview N c i)
  { c with
    state := Function.update c.state i r.1
    status := Function.update c.status i (eafter N (c.pos i) r.2) }

/-- The agent `i`, in transit on the port `p`, arrives: at the active black hole `bh` (if any)
it is destroyed; elsewhere it enters the neighbour. -/
def earrive [DecidableEq V] (N : Net V D) (bh : Option V) (c : EConfig V S D k) (i : Fin k)
    (p : Fin D) : EConfig V S D k :=
  if bh = some (N.nbr (c.pos i) p) then { c with status := Function.update c.status i .dead }
  else
    { c with
      pos := Function.update c.pos i (N.nbr (c.pos i) p)
      entry := Function.update c.entry i (some (N.rev (c.pos i) p))
      status := Function.update c.status i .here }

/-- One instant of the schedule (as `BlackHoleModel.step`), with the black hole `bh` active at
this instant (`none`: no black hole yet). -/
def estep [DecidableEq V] (N : Net V D) (bh : Option V) (P : EProtocol S D)
    (c : EConfig V S D k) (e : Fin k × Bool) : EConfig V S D k :=
  if e.2 = true then
    match c.status e.1 with
    | .here => eact N P c e.1
    | .transit p => earrive N bh c e.1 p
    | .dead => c
  else c

/-! ## The appearance of the black hole -/

/-- The appearance at the node `u`: every agent that is at `u` (status `here`) is destroyed;
agents in transit that left `u` survive. -/
def kill [DecidableEq V] (u : V) (c : EConfig V S D k) : EConfig V S D k :=
  { c with status := fun i => if c.pos i = u ∧ c.status i = .here then .dead else c.status i }

/-- The black hole active at the instant `t`, for the appearance `ap` (`none`: never;
`some (u, t₀)`: at `u` from `t₀` on). -/
def active (ap : Option (V × ℕ)) (t : ℕ) : Option V :=
  match ap with
  | none => none
  | some (u, t₀) => if t₀ ≤ t then some u else none

/-- The appearance step at the instant `t`. -/
def killAt [DecidableEq V] (ap : Option (V × ℕ)) (t : ℕ) (c : EConfig V S D k) :
    EConfig V S D k :=
  match ap with
  | none => c
  | some (u, t₀) => if t = t₀ then kill u c else c

/-- The execution with the appearance `ap`. -/
def xrun [DecidableEq V] (N : Net V D) (ap : Option (V × ℕ)) (h : V) (P : EProtocol S D)
    (σ : ℕ → Fin k × Bool) : ℕ → EConfig V S D k
  | 0 => killAt ap 0 (einit P h)
  | t + 1 => killAt ap (t + 1) (estep N (active ap (t + 1)) P (xrun N ap h P σ t) (σ t))

/-- The **execution** with the black hole appearing at `u` at the instant `t₀`. -/
def earun [DecidableEq V] (N : Net V D) (u : V) (t₀ : ℕ) (h : V) (P : EProtocol S D)
    (σ : ℕ → Fin k × Bool) : ℕ → EConfig V S D k :=
  xrun N (some (u, t₀)) h P σ

/-- The execution with no black hole. -/
def nrun [DecidableEq V] (N : Net V D) (h : V) (P : EProtocol S D) (σ : ℕ → Fin k × Bool) :
    ℕ → EConfig V S D k :=
  xrun N none h P σ

/-! ## Asynchronous rounds -/

/-- The agent `i` completes a cycle in `[a, b]`: it is dead at `b`, or it acts at some
`t ≥ a` (at a node) and is no longer in transit at some instant `t' + 1 ≤ b` with `t' ≥ t`
("from reading states to arriving at the destination node, if applicable", p. 18:4). -/
def CycleIn (ρ : ℕ → EConfig V S D k) (σ : ℕ → Fin k × Bool) (a b : ℕ) (i : Fin k) : Prop :=
  (ρ b).status i = .dead ∨
    ∃ t t', a ≤ t ∧ t ≤ t' ∧ t' < b ∧ σ t = (i, true) ∧ (ρ t).status i = .here ∧
      ∀ p, (ρ (t' + 1)).status i ≠ .transit p

/-- The end of the asynchronous round starting at `a`: the least `b > a` by which every agent
has completed a cycle (`a` when there is none, which happens only for unfair schedules). -/
noncomputable def roundEnd (ρ : ℕ → EConfig V S D k) (σ : ℕ → Fin k × Bool) (a : ℕ) : ℕ := by
  classical
  exact if h : ∃ b, a < b ∧ ∀ i, CycleIn ρ σ a b i then Nat.find h else a

/-- The end of `m` asynchronous rounds from `a`. -/
noncomputable def roundsAfter (ρ : ℕ → EConfig V S D k) (σ : ℕ → Fin k × Bool) (a : ℕ) :
    ℕ → ℕ
  | 0 => a
  | m + 1 => roundEnd ρ σ (roundsAfter ρ σ a m)

/-- The appearance `(u, t₀)` is **admissible** for the schedule `σ`: away from the home base,
or at the home base only after one asynchronous round ("the home base is safe in the first
round", p. 18:4).  The adversary picks `u` and `t₀` after `σ`. -/
def Admissible [DecidableEq V] (N : Net V D) (h : V) (P : EProtocol S D)
    (σ : ℕ → Fin k × Bool) (u : V) (t₀ : ℕ) : Prop :=
  u ≠ h ∨ roundEnd (nrun N h P σ) σ 0 ≤ t₀

/-! ## Implicit termination and the cost -/

/-- The agent `i` survives the execution. -/
def Survivor (ρ : ℕ → EConfig V S D k) (i : Fin k) : Prop := ∀ t, (ρ t).status i ≠ .dead

/-- At the instant `t`, the agent `i` suspects the node `u`. -/
def Leads (N : Net V D) (P : EProtocol S D) (ρ : ℕ → EConfig V S D k) (t : ℕ) (i : Fin k)
    (u : V) : Prop :=
  ∃ out, P.suspect ((ρ t).state i) = some out ∧ follow N ((ρ t).pos i) out = some u

/-- From the instant `T` on, every surviving agent suspects `u` forever or suspects nothing
forever, and some surviving agent suspects `u` forever (the two conditions of p. 18:5, with
`T` the maximum of the per-agent times). -/
def StableFrom (N : Net V D) (P : EProtocol S D) (ρ : ℕ → EConfig V S D k) (u : V) (T : ℕ) :
    Prop :=
  (∀ i, Survivor ρ i →
      (∀ t, T ≤ t → Leads N P ρ t i u) ∨ (∀ t, T ≤ t → P.suspect ((ρ t).state i) = none)) ∧
    ∃ i, Survivor ρ i ∧ ∀ t, T ≤ t → Leads N P ρ t i u

/-- The protocol `P` with `k` agents **solves** the instance with an eventually-emerging black
hole, under implicit termination: the team is not empty, and for every fair schedule and every
admissible appearance the suspicions stabilise on the black hole. -/
def EASolves [DecidableEq V] (G : PortGraph V D) (h : V) (P : EProtocol S D) (k : ℕ) : Prop :=
  0 < k ∧ ∀ σ : ℕ → Fin k × Bool, Fair σ → ∀ u t₀, Admissible (net G) h P σ u t₀ →
    ∃ T, StableFrom (net G) P (earun (net G) u t₀ h P σ) u T

/-- `m` bounds the cost: the suspicions stabilise within `m` asynchronous rounds after the
appearance (p. 18:5; Table 1, p. 18:3), for every fair schedule and admissible appearance. -/
def EACostBound [DecidableEq V] (G : PortGraph V D) (h : V) (P : EProtocol S D) (k m : ℕ) :
    Prop :=
  ∀ σ : ℕ → Fin k × Bool, Fair σ → ∀ u t₀, Admissible (net G) h P σ u t₀ →
    ∃ T, StableFrom (net G) P (earun (net G) u t₀ h P σ) u T ∧
      T ≤ roundsAfter (earun (net G) u t₀ h P σ) σ t₀ m

/-! ## The algorithms -/

/-- An algorithm of agents that know `n`: a protocol for every size and bound on the ports,
and a team. -/
structure EKnownAlgo where
  /-- the protocol run on the instances of `n` nodes with ports `Fin D` -/
  P : ℕ → (D : ℕ) → EProtocol ℕ D
  /-- the number of agents -/
  k : ℕ

/-- An algorithm of agents with a sense of direction: a protocol for every size, bound on the
ports and coding, and a team. -/
structure ESodAlgo where
  /-- the protocol run on the instances of `n` nodes, ports `Fin D`, coding `c` -/
  P : ℕ → (D : ℕ) → (List (Fin D) → ℕ) → EProtocol ℕ D
  /-- the number of agents -/
  k : ℕ

/-- An algorithm of agents that have the map: a protocol for every instance, and a team. -/
structure EMapAlgo (t : Topology) where
  /-- the protocol run on the instance -/
  P : (w : World t) → EProtocol ℕ (Ports t w)
  /-- the number of agents -/
  k : ℕ

/-- The algorithms, for a knowledge and a topology. -/
def EAlgoOf : Knowledge → Topology → Type
  | .none, _ => EKnownAlgo
  | .sod, _ => ESodAlgo
  | .map, t => EMapAlgo t

/-- The protocol an algorithm runs on an instance. -/
def eprotoOf : (kn : Knowledge) → (t : Topology) → EAlgoOf kn t → (w : World t) →
    EProtocol ℕ (Ports t w)
  | .none, t, alg, w => (alg : EKnownAlgo).P (size t w) (Ports t w)
  | .sod, t, alg, w => (alg : ESodAlgo).P (size t w) (Ports t w) (codeOf t w)
  | .map, _, alg, w => (alg : EMapAlgo _).P w

/-- The team of an algorithm. -/
def eteamOf : (kn : Knowledge) → (t : Topology) → EAlgoOf kn t → ℕ
  | .none, _, alg => (alg : EKnownAlgo).k
  | .sod, _, alg => (alg : ESodAlgo).k
  | .map, _, alg => (alg : EMapAlgo _).k

/-- The algorithms of a variant. -/
abbrev EAlgo (axes : BlackHoleAxes) : Type := EAlgoOf axes.knowledge axes.topology

/-- The protocol an algorithm of the variant runs on an instance. -/
abbrev eproto (axes : BlackHoleAxes) (alg : EAlgo axes) (w : World axes.topology) :
    EProtocol ℕ (Ports axes.topology w) :=
  eprotoOf axes.knowledge axes.topology alg w

/-- The team of an algorithm of the variant. -/
abbrev eteam (axes : BlackHoleAxes) : EAlgo axes → ℕ := eteamOf axes.knowledge axes.topology

/-- The algorithm solves the instance. -/
def EASolvesAt (axes : BlackHoleAxes) (alg : EAlgo axes) (w : World axes.topology) : Prop :=
  EASolves (graph axes.topology w) (home axes.topology w) (eproto axes alg w) (eteam axes alg)

/-- `m` bounds the cost of the algorithm on the instance. -/
def EACostAt (axes : BlackHoleAxes) (alg : EAlgo axes) (w : World axes.topology) (m : ℕ) :
    Prop :=
  EACostBound (graph axes.topology w) (home axes.topology w) (eproto axes alg w)
    (eteam axes alg) m

/-- The **cost**: the least bound on admitted instances, `0` when there is none or off the
admitted instances (the convention of `BlackHole.cost`). -/
noncomputable def eaCost (axes : BlackHoleAxes) (alg : EAlgo axes) (w : World axes.topology) :
    ℕ := by
  classical
  exact if Admitted axes w then (if h : ∃ m, EACostAt axes alg w m then Nat.find h else 0)
    else 0

/-! ## The assembler -/

/-- **The model of the variant `emerging-ring-async`** (asynchronous agents, an
eventually-emerging black hole, implicit termination, cost in asynchronous rounds after the
appearance). -/
noncomputable def assembleEA (axes : BlackHoleAxes) (_goal : BlackHoleGoal) : Model where
  assumptions := axesToAssumptions axes
  World := World axes.topology
  Algo := EAlgo axes
  goal alg w := EASolvesAt axes alg w
  Solves alg w := EASolvesAt axes alg w
  admits _ w := Admitted axes w
  timeBounded alg w := ∃ m, EACostAt axes alg w m
  team _ := 0
  size w := size axes.topology w
  edges w := edges axes.topology w
  degree w := maxDegree axes.topology w
  diameter w := diameter axes.topology w
  agents alg := eteam axes alg
  colours _ := 0
  bits _ _ := 0
  time alg w := eaCost axes alg w

/-- The assembled model carries the assumptions of the axes. -/
theorem assembleEA_assumptions (axes : BlackHoleAxes) (goal : BlackHoleGoal) :
    (assembleEA axes goal).assumptions = axesToAssumptions axes := rfl

/-! ## S1: before the appearance, the run is the black-hole-free run -/

/-- The execution `xrun` at instant `0` is the initial configuration after the appearance step of instant `0` (a definitional unfolding). -/
theorem xrun_zero [DecidableEq V] (N : Net V D) (ap : Option (V × ℕ)) (h : V)
    (P : EProtocol S D) (σ : ℕ → Fin k × Bool) :
    xrun N ap h P σ 0 = killAt ap 0 (einit P h) := rfl

/-- The execution `xrun` at instant `t + 1` applies the schedule event `σ t` with the black hole `active ap (t + 1)`, then the appearance step `killAt ap (t + 1)`, to the configuration at `t` (a definitional unfolding). -/
theorem xrun_succ [DecidableEq V] (N : Net V D) (ap : Option (V × ℕ)) (h : V)
    (P : EProtocol S D) (σ : ℕ → Fin k × Bool) (t : ℕ) :
    xrun N ap h P σ (t + 1) =
      killAt ap (t + 1) (estep N (active ap (t + 1)) P (xrun N ap h P σ t) (σ t)) := rfl

/-- With no appearance (`ap = none`), no black hole is active at any instant `t`. -/
theorem active_none (t : ℕ) : active (none : Option (V × ℕ)) t = none := rfl

/-- If `t < t₀`, the black hole appearing at `u` at the instant `t₀` is not yet active at the instant `t`. -/
theorem active_before {u : V} {t₀ t : ℕ} (ht : t < t₀) : active (some (u, t₀)) t = none := by
  show (if t₀ ≤ t then some u else none) = none
  simp only [Nat.not_le.2 ht, ↓reduceIte]

/-- With no appearance, the appearance step `killAt` leaves every configuration unchanged. -/
theorem killAt_none [DecidableEq V] (t : ℕ) (c : EConfig V S D k) :
    killAt (none : Option (V × ℕ)) t c = c := rfl

/-- If `t ≠ t₀`, the appearance step of `some (u, t₀)` at the instant `t` leaves the configuration `c` unchanged. -/
theorem killAt_ne [DecidableEq V] {u : V} {t₀ t : ℕ} (ht : t ≠ t₀) (c : EConfig V S D k) :
    killAt (some (u, t₀)) t c = c := by
  show (if t = t₀ then kill u c else c) = c
  simp only [ht, ↓reduceIte]

/-- **S1**: up to the instant before the appearance, the execution is the black-hole-free
one. -/
theorem earun_before [DecidableEq V] (N : Net V D) (u : V) (t₀ : ℕ) (h : V) (P : EProtocol S D)
    (σ : ℕ → Fin k × Bool) : ∀ t, t < t₀ → earun N u t₀ h P σ t = nrun N h P σ t := by
  intro t
  induction t with
  | zero =>
    intro ht
    show xrun N (some (u, t₀)) h P σ 0 = xrun N none h P σ 0
    simp only [xrun_zero, killAt_ne (u := u) (by omega : (0 : ℕ) ≠ t₀), killAt_none]
  | succ t ih =>
    intro ht
    have ih' : xrun N (some (u, t₀)) h P σ t = xrun N none h P σ t := ih (by omega)
    show xrun N (some (u, t₀)) h P σ (t + 1) = xrun N none h P σ (t + 1)
    simp only [xrun_succ, killAt_ne (u := u) (by omega : t + 1 ≠ t₀), active_before ht,
      active_none, killAt_none, ih']

/-! ## S2: who dies at the appearance -/

/-- **S2 (a)**: an agent that is at `u` when the black hole appears there is destroyed. -/
theorem kill_here [DecidableEq V] {u : V} {c : EConfig V S D k} {i : Fin k}
    (hp : c.pos i = u) (hs : c.status i = .here) : (kill u c).status i = .dead := by
  show (if c.pos i = u ∧ c.status i = .here then EStatus.dead else c.status i) = .dead
  simp only [hp, hs, and_self, ↓reduceIte]

/-- **S2 (b)**: an agent in transit (from `u` or elsewhere) survives the appearance. -/
theorem kill_spares_transit [DecidableEq V] {u : V} {c : EConfig V S D k} {i : Fin k}
    {p : Fin D} (hs : c.status i = .transit p) : (kill u c).status i = .transit p := by
  show (if c.pos i = u ∧ c.status i = .here then EStatus.dead else c.status i) = .transit p
  split
  · rename_i hc
    rw [hs] at hc
    exact absurd hc.2 (by intro h; cases h)
  · exact hs

/-- The appearance does not move agents. -/
theorem kill_pos [DecidableEq V] (u : V) (c : EConfig V S D k) : (kill u c).pos = c.pos := rfl

/-- After the appearance step no agent is at `u` with status `here`. -/
theorem kill_clear [DecidableEq V] {u : V} {c : EConfig V S D k} {i : Fin k}
    (hp : (kill u c).pos i = u) : (kill u c).status i ≠ .here := by
  have hp' : c.pos i = u := hp
  show (if c.pos i = u ∧ c.status i = .here then EStatus.dead else c.status i) ≠ .here
  split
  · intro h; cases h
  · rename_i hc
    exact fun hs => hc ⟨hp', hs⟩

/-- If the black hole appears at `u` at the instant `0`, the execution at instant `0` is the initial configuration after `kill u`. -/
theorem earun_appear_zero [DecidableEq V] (N : Net V D) (u : V) (h : V) (P : EProtocol S D)
    (σ : ℕ → Fin k × Bool) : earun N u 0 h P σ 0 = kill u (einit P h) := by
  show (if (0 : ℕ) = 0 then kill u (einit P h) else einit P h) = kill u (einit P h)
  simp only [↓reduceIte]

/-- If the black hole appears at `u` at the instant `t + 1`, the execution at `t + 1` is `kill u` applied to the step `estep` (with `u` active) of the configuration at `t` on the event `σ t`. -/
theorem earun_appear_succ [DecidableEq V] (N : Net V D) (u : V) (h : V) (P : EProtocol S D)
    (σ : ℕ → Fin k × Bool) (t : ℕ) :
    earun N u (t + 1) h P σ (t + 1) =
      kill u (estep N (some u) P (earun N u (t + 1) h P σ t) (σ t)) := by
  show killAt (some (u, t + 1)) (t + 1)
      (estep N (active (some (u, t + 1)) (t + 1)) P (xrun N (some (u, t + 1)) h P σ t) (σ t)) =
    kill u (estep N (some u) P (xrun N (some (u, t + 1)) h P σ t) (σ t))
  have h1 : active (some (u, t + 1)) (t + 1) = some u := by
    show (if t + 1 ≤ t + 1 then some u else none) = some u
    simp only [le_refl, ↓reduceIte]
  rw [h1]
  show (if t + 1 = t + 1 then _ else _) = _
  simp only [↓reduceIte]

/-- **S2 (run)**: at the instant of the appearance, no agent at `u` is alive at a node (the
agents there that did not leave are destroyed). -/
theorem earun_hole_clear [DecidableEq V] (N : Net V D) (u : V) (t₀ : ℕ) (h : V)
    (P : EProtocol S D) (σ : ℕ → Fin k × Bool) (i : Fin k)
    (hp : (earun N u t₀ h P σ t₀).pos i = u) : (earun N u t₀ h P σ t₀).status i ≠ .here := by
  cases t₀ with
  | zero =>
    rw [earun_appear_zero] at hp ⊢
    exact kill_clear hp
  | succ t =>
    rw [earun_appear_succ] at hp ⊢
    exact kill_clear hp

/-! ## S3: the time is at most any cost bound -/

/-- **S3**: the time is at most any uniform bound (on an admitted instance, and trivially
off). -/
theorem cost_le (axes : BlackHoleAxes) (alg : EAlgo axes) (w : World axes.topology) (m : ℕ)
    (hm : EACostAt axes alg w m) : eaCost axes alg w ≤ m := by
  classical
  unfold eaCost
  split_ifs with h1 h2
  · exact Nat.find_min' h2 hm
  · exact absurd ⟨m, hm⟩ h2
  · exact Nat.zero_le _

/-! ## S4: every size has an admitted instance -/

/-- The displacement of a port sequence on the oriented ring (port `0` clockwise). -/
def oringDisp (n : ℕ) : List (Fin 2) → ZMod n
  | [] => 0
  | p :: ps => (if p.val = 0 then 1 else -1) + oringDisp n ps

/-- The displacement coding of the oriented ring. -/
def oringCode (n : ℕ) (ps : List (Fin 2)) : ℕ := (oringDisp n ps).val

/-- Following ports on the oriented ring adds the displacement (after
`GeneratedEmerging.follow_ringL0`, restated here to keep this file a leaf of
`Assemble.BlackHole`). -/
theorem oring_follow (n : ℕ) (hn : 3 ≤ n) (x : ZMod n) (ps : List (Fin 2)) :
    follow (net (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0))) x ps =
      some (x + oringDisp n ps) := by
  induction ps generalizing x with
  | nil => simp [follow, oringDisp]
  | cons p ps ih =>
    have hp : p.val < (net (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0))).degree x :=
      p.isLt
    simp only [follow, hp, ↓reduceIte]
    rw [ih]
    congr 1
    obtain ⟨pv, hpv⟩ := p
    rcases (by omega : pv = 0 ∨ pv = 1) with rfl | rfl <;>
      simp [net, Papers.BlackHoleRingTwoAgents.ringL, oringDisp] <;> ring

/-- **The displacement coding is a weak sense of direction** of the oriented ring (after
`GeneratedEmerging.dispCode_sod`). -/
theorem oringCode_sod (n : ℕ) (hn : 3 ≤ n) :
    WeakSoD (Papers.BlackHoleRingTwoAgents.ringL n hn (fun _ => 0)) (oringCode n) := by
  have : NeZero n := ⟨by omega⟩
  intro x p q y z hp hq
  rw [oring_follow] at hp hq
  cases hp
  cases hq
  constructor
  · intro h
    have h' : oringDisp n p = oringDisp n q := ZMod.val_injective n h
    rw [h']
  · intro h
    have h' : oringDisp n p = oringDisp n q := add_left_cancel h
    unfold oringCode
    rw [h']

/-- The oriented ring of `n` nodes with its displacement coding, home base `0`. -/
def oringInst (n : ℕ) (hn : 3 ≤ n) : RingInst := ⟨n, hn, fun _ => 0, 0, oringCode n⟩

/-- **S4**: on rings, every size `n ≥ 3` has an admitted instance (with a sense of direction:
a consistently oriented ring with a weak sense of direction), so the per-size claim of
`emerging-ring-async` is not vacuous. -/
theorem admitted_nonvacuous (axes : BlackHoleAxes) (ht : axes.topology = .ring) (n : ℕ)
    (hn : 3 ≤ n) : ∃ w : World axes.topology, Admitted axes w ∧ size axes.topology w = n := by
  obtain ⟨a, d, dy, f, kn, mk, tm, t⟩ := axes
  dsimp only at ht ⊢
  subst ht
  exact ⟨oringInst n hn, fun _ => ⟨oringCode_sod n hn, fun _ => rfl⟩, rfl⟩

/-- **S4 (model)**: in the assembled model every algorithm admits an instance of every ring
size `n ≥ 3`. -/
theorem assembleEA_inhabited (axes : BlackHoleAxes) (ht : axes.topology = .ring)
    (goal : BlackHoleGoal) (alg : (assembleEA axes goal).Algo) (n : ℕ) (hn : 3 ≤ n) :
    ∃ w : (assembleEA axes goal).World,
      (assembleEA axes goal).admits alg w ∧ (assembleEA axes goal).size w = n :=
  admitted_nonvacuous axes ht n hn

/-! ## S5: the goal is not trivially true -/

/-- The round-robin schedule of `k > 0` agents. -/
def rrSched (k : ℕ) (hk : 0 < k) (t : ℕ) : Fin k × Bool := (⟨t % k, Nat.mod_lt _ hk⟩, true)

/-- The round-robin schedule is fair. -/
theorem rrSched_fair (hk : 0 < k) : Fair (rrSched k hk) := by
  intro i t
  refine ⟨k * t + i.val, ?_, ?_⟩
  · have h1 : 1 * t ≤ k * t := Nat.mul_le_mul hk (le_refl t)
    omega
  · refine Prod.ext (Fin.ext ?_) rfl
    show (k * t + i.val) % k = i.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

/-- **S5**: a protocol that never suspects anything does not solve the problem, whatever the
team and the graph (the second condition of p. 18:5 needs a correct suspecter): `EASolves`
is not vacuously true. -/
theorem easolves_not_trivial [DecidableEq V] (G : PortGraph V D) (h : V) (P : EProtocol S D)
    (k : ℕ) (hP : ∀ s, P.suspect s = none) : ¬ EASolves G h P k := by
  rintro ⟨hk, hall⟩
  obtain ⟨T, -, i, -, hi⟩ := hall (rrSched k hk) (rrSched_fair hk) h
    (roundEnd (nrun (net G) h P (rrSched k hk)) (rrSched k hk) 0) (Or.inr le_rfl)
  obtain ⟨out, hout, -⟩ := hi T le_rfl
  rw [hP] at hout
  cases hout

/-- The silent protocol: wait forever and suspect nothing. -/
def silent (s₀ : S) : EProtocol S D := ⟨fun _ => s₀, fun s _ => (s, .wait), fun _ => none⟩

/-- **S5 (the contract's instance)**: one agent running the silent protocol fails. -/
theorem silent_fails [DecidableEq V] (G : PortGraph V D) (h : V) (s₀ : S) :
    ¬ EASolves G h (silent (D := D) s₀) 1 :=
  easolves_not_trivial G h _ 1 (fun _ => rfl)

end MobilityMatters.Assemble.BlackHoleEmergingAsync
