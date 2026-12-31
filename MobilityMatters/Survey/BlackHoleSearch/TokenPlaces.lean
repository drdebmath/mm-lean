module

public import MobilityMatters.Assemble.BlackHole

@[expose] public section

/-!
# Native token places (Dobrev et al., TCS 472 (2013), §2)

Printed pages are used below. This is the source sentence → definition table;
all listed definitions have status DEFINED. Graph and home-base fields reuse
`GraphInst` and `PortGraph` (simple two-connected undirected graph). The arithmetic and ghost bookkeeping
package the cited physical rules and the coordinator's corrected balance contract.

| Quoted source sentence | Definitions (DEFINED) |
| --- | --- |
| p.31: “More precisely, a node can be marked by a token in different modalities: in the center, or in correspondence of one of the incident ports.” | `Place`, `Resources`, `boardCount`, `LocalView`, `localView`, `replace`, `TokenChange`, `markedConfiguration` |
| p.30: “In our algorithm there are never two tokens placed on the same location (node center or port), nor does an agent ever carry more than one token.” | `TokenChange`; the one-carried-token bound holds by construction of `TokenChange`, not by a protocol invariant. `Legal` (DEFINED, unused by `Step`) records only well-formedness: at most one carried token and no token on a port beyond the degree. Stacking is allowed in the semantics: no stacking is an algorithm invariant, not an axiom for arbitrary protocols. |
| p.31: “Each agent has a token that can be placed on a node and removed from it; tokens are identical and their placement can be used to mark nodes and ports/links.” | `initial`, `TokenChange`, `CountAction`, `project` (the latter two forget place information) |
| p.31: “The agents obey the same set of behavioral rules (the ‘algorithm’) and initially, they are all located at the same node H, called homebase.” | `Protocol`, `Reply`, `Chosen`, `initial`; one common initial state, no identifier passed to the rule |
| p.31: “Based on the state (local memory) of A and on the presence of tokens at v and incident links (examined atomically):” followed by “remove (or place) at most one token from v or an incident link” and “start waiting (for a token to disappear) or leave v via one of the incident links.” | `compute`, `TokenChange`, `Enabled`, `Configuration.awake`, `Reply.waitFor`; atomic state/token/movement event |
| p.31: “The computational steps are atomic and mutually exclusive, i.e. no more than one agent computes in the same node at the same time.” | `Step`, `compute`, `Execution` |
| p.31: “More precisely, the configuration of the system at any particular time consists of the locations of the tokens (in a node, at a link, or held by an agent), internal states of the agents, and locations of the agents (on a link or waiting in some node).” | `Configuration`, `Resources`, `inventory`, `liveInventory`, `accounted`, `DeadEmpty` |
| p.31: “The links satisfy FIFO property, i.e. the agents entering a link e = (u, v) at u will arrive at v and execute the computational steps in the same order they entered e.” | `Configuration.queue`, `delivered`, `Step.arrival`; delivery and destination computation are a single event |
| p.31: “The computation is governed by a scheduler that, given a configuration, selects an agent to perform a computational step. The selected agent is either one residing on a link, in which case it is taken to the end-node, and performs its step, or one waiting in a node where the waiting condition is satisfied.” | `Step.arrival`, `Step.node`, `Enabled`; atomic delivery and computation |
| p.31: “Operating in G is a team of ∆ + 1 anonymous (i.e., identical) agents. The agents have no knowledge of the network except for the number of nodes N and the maximum degree ∆.” | `SolvesNative` team size; uniform knowledge restriction NOT MODELLED (see below) |
| p.31: “Note that the scheduler may not be fair, i.e. the algorithm must ensure no livelock can happen even if some agents are infinitely faster than others.” | `Scheduler`, `Execution`; no blanket per-agent fairness |
| p.31: “The agents are asynchronous in the sense that traversing a link takes an unpredictable (but finite) amount of time; similarly, when waiting (for a token to disappear), the waking up happens after an unpredictable but finite amount of time.” | `Scheduler`, `Enabled`; disappearance is latched by `Configuration.awake` so replacement cannot revoke pending wakeup |
| p.31: “The network contains a black hole (Bh) that destroys any incoming agent without leaving any trace of that destruction.” | `destroy`, `Step.death`, `DeadEmpty`, `accounted`; lost tokens are ghost bookkeeping excluded from agent views |
| pp.30–31: “Let N = \|V\| and M = \|E\| be the number of nodes and of edges of G, respectively, d(x) denote the degree of x, and ∆ denote the maximum degree in G.” | `delta`, computed from degrees rather than identified with the port bound D |
| p.31: “The goal of a black hole search algorithm P is to identify the location of Bh; that is, within finite time, at least one agent must terminate, and all the surviving agents must construct a map of the entire graph where the homebase, the current position of the agent, and the location of the black hole, are indicated.” | `MapOutput`, `Solved`, `SolvesNative` |
| p.31: “In other words, if we require termination within finite time, an agent might incorrectly label some links as incident to Bh; however the agents need to be wrong only on at most ∆ − d(Bh) links.” | `Accurate`: local map indices with an existential decoding bijection, no ports at Bh required; false safe-link labels counted once per undirected edge |

PROVED below: destruction-aware balance including lost tokens (true by
construction: `lost` is a ghost counter that `destroy` increases by exactly the
carried amount, so this balance records the bookkeeping and is not a property
of the paper's system); live inventory
non-increase and exact loss on black-hole arrival; safe-step conservation;
one-place-one-token bound; one carried token per agent (by construction of
`TokenChange`, which puts only from a full hand and takes only into an empty
one; not a protocol invariant); count-view aliasing;
board invariance on engine arrival; and full eventwise projection to a tokenized
count-engine step or stutter for every event without ingress.
The projection witness is specific to the event: this is not a uniform compiler
for place-sensitive protocols. Waiting sets name tokens whose disappearance
wakes an agent (disjunction); empty means ready. Queue contents, lost supply,
other agents, and vertex identities are excluded from local observations.

NOT MODELLED: the §3 protocol, memory/move bounds, a generated row, protocol
correctness, a map/covering-walk adequacy theorem, or existence of a solving
protocol, a uniform topology-independent protocol family, or a global count-engine
protocol translation. Safe FIFO delivery combines arrival and computation; the
one-step projection theorem explicitly excludes all ingress, where FIFO applies.
Queue coherence is STATED ONLY as `QueueCoherent`: each agent occurs exactly
once in its own directed-link queue precisely when in transit, and zero times
in every other queue. Preservation from `initial` is NOT PROVED.

Strict `Chosen` is retained (review repair option (b)). `ProtocolProgress`
explicitly requires enabled-node progress on every finitely reachable state,
arrival progress on every finitely reachable state (the head of the queue of a
safe link has a step: the operation its rule requests at the destination is
legal; second review, 14 Nov 2026) AND
existence of a scheduler-admissible execution for each black-hole position other
than home.  Without the arrival clause a protocol could discard the schedules
in which a queue head arrives "too early" by requesting an illegal operation
there; `illegal_arrival_no_step`, `illegal_arrival_not_progress` and
`illegal_arrival_not_solvesNative` prove that such a protocol is rejected, and
`carriedTake_not_solvesNative` exhibits one (go out carrying the token, then
ask to take a token on arrival). `SolvesNative` now includes this condition; it cannot hold merely
because there are no executions. `solvesNative_execution` proves non-vacuity
under this exact condition; existence for arbitrary protocols is NOT claimed
and is false with strict operations (`illegal_take_no_execution`).
All pre-existing theorem statements are unchanged.
Scheduler admissibility and map accuracy are definitions, not theorems
about a protocol. The team in `SolvesNative` is exactly maximum degree plus one.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokenPlaces
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel
open scoped BigOperators

/-- A token place at a node: `none` is the node centre and `some q` is the port (incident link) with local port index `q : Fin D`. `D` is the port bound of the graph, so a place is an `Option (Fin D)`. -/
abbrev Place (D : ℕ) := Option (Fin D)

/-- Native token resources of a configuration for the graph instance `w` and team size `k`: `places z` is the number of tokens at the place `z : Fin w.n × Place w.D` (a node centre or a port), `carry i` is the number of tokens in the hand of agent `i`, and `lost` is a ghost counter of the tokens destroyed with agents at the black hole. `lost` is bookkeeping only and is excluded from every agent view. -/
structure Resources (w : GraphInst) (k : ℕ) where
  places : Fin w.n × Place w.D → ℕ
  carry : Fin k → ℕ
  lost : ℕ

/-- `boardCount r x` is the number of tokens at node `x`, summed over its centre `(x, none)` and all its ports `(x, some p)`. It is the board entry of node `x` in the tokenized count engine that `project` builds. -/
noncomputable def boardCount {w : GraphInst} {k : ℕ} (r : Resources w k)
    (x : Fin w.n) : ℕ := ∑ p, r.places (x,p)
/-- `inventory r` is the number of tokens present in the system: all placed tokens `∑ z, r.places z` plus all carried tokens `∑ i, r.carry i`, excluding the ghost counter `r.lost`. -/
noncomputable def inventory {w : GraphInst} {k : ℕ} (r : Resources w k) : ℕ :=
  (∑ z, r.places z) + ∑ i, r.carry i
/-- `accounted r = inventory r + r.lost` is the token supply that also counts the tokens lost at the black hole, so it is conserved by every native event (`step_balance`). -/
noncomputable def accounted {w : GraphInst} {k : ℕ} (r : Resources w k) : ℕ :=
  inventory r + r.lost

/-- `Legal r` is the well-formedness of token resources: every agent carries at most one token (`∀ i, r.carry i ≤ 1`) and no token sits on a port beyond the degree of its node (`w.G.degree x ≤ p.val → r.places (x,some p) = 0`). It is a state predicate only: `Step` does not require it, so the semantics allows stacking and no protocol may rely on `Legal`. -/
def Legal {w : GraphInst} {k : ℕ} (r : Resources w k) : Prop :=
  (∀ i, r.carry i ≤ 1) ∧
  ∀ x p, w.G.degree x ≤ p.val → r.places (x,some p) = 0

/-- `replace r i z a b` is the resource update that writes `a` tokens at the place `z : Fin w.n × Place w.D` and `b` tokens in the hand of agent `i`, leaving every other place and hand (`Function.update` on `r.places` and on `r.carry`) and the counter `r.lost` unchanged. It is the result form of `TokenChange.put` (`a = r.places z + 1`, `b = 0`) and of `TokenChange.take` (`a = r.places z - 1`, `b = 1`). -/
noncomputable def replace {w : GraphInst} {k : ℕ} (r : Resources w k)
    (i : Fin k) (z : Fin w.n × Place w.D) (a b : ℕ) : Resources w k :=
  { r with places := Function.update r.places z a, carry := Function.update r.carry i b }

/-- The single token operation that agent `i` performs at node `x`, as a relation on resources. `keep r` changes nothing. `put r p valid held` places the one token agent `i` holds (`held : r.carry i = 1`) at the place `(x,p)` and empties the hand, where `valid` requires a port `p = some q` to satisfy `q.val < w.G.degree x`. `take r p valid empty present` removes one of the `present : 0 < r.places (x,p)` tokens at `(x,p)` into the empty hand (`empty : r.carry i = 0`), with the same port bound `valid`. Both transfers update the resources to `replace r i (x,p) …`. -/
inductive TokenChange {w : GraphInst} {k : ℕ} (i : Fin k) (x : Fin w.n) :
    Resources w k → Resources w k → Prop
  | keep (r) : TokenChange i x r r
  | put (r) (p : Place w.D) (valid : ∀ q, p = some q → q.val < w.G.degree x)
      (held : r.carry i = 1) :
      TokenChange i x r (replace r i (x,p) (r.places (x,p) + 1) 0)
  | take (r) (p : Place w.D) (valid : ∀ q, p = some q → q.val < w.G.degree x)
      (empty : r.carry i = 0) (present : 0 < r.places (x,p)) :
      TokenChange i x r (replace r i (x,p) (r.places (x,p) - 1) 1)

/-- Pointwise update of a finite sum: after writing `v` at the index `i`, the new total `∑ j, Function.update f i v j` plus the old value `f i` equals the old total `∑ j, f j` plus `v`. This is the arithmetic behind `tokenChange_balance` and `board_replace`, applied to `r.places` and to `r.carry`. -/
private theorem sum_update_balance {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (i : α) (v : ℕ) :
    (∑ j, Function.update f i v j) + f i = (∑ j, f j) + v := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  omega

/-- Every token operation preserves the inventory and the ghost counter: if `h : TokenChange i x r s`, then `inventory s = inventory r` and `s.lost = r.lost`. A `put` moves one token from the hand of `i` to the place `(x,p)` and a `take` moves one token back, so no token is created or destroyed. -/
theorem tokenChange_balance {w : GraphInst} {k : ℕ} {i : Fin k} {x}
    {r s : Resources w k} (h : TokenChange i x r s) :
    inventory s = inventory r ∧ s.lost = r.lost := by
  classical
  cases h with
  | keep => exact ⟨rfl,rfl⟩
  | put p _ held =>
    have a := sum_update_balance r.places (x,p) (r.places (x,p)+1)
    have b := sum_update_balance r.carry i 0
    change (∑ z, Function.update r.places (x,p) _ z) + (∑ j, Function.update r.carry i _ j) = inventory r ∧ _
    unfold inventory
    constructor
    · omega
    · rfl
  | take p _ empty present =>
    have a := sum_update_balance r.places (x,p) (r.places (x,p)-1)
    have b := sum_update_balance r.carry i 1
    change (∑ z, Function.update r.places (x,p) _ z) + (∑ j, Function.update r.carry i _ j) = inventory r ∧ _
    unfold inventory
    constructor
    · omega
    · rfl

/-- A token operation touches at most one place: for `h : TokenChange i x r s` either `r.places = s.places` (the `keep` case) or there is a place `(x,p)` with `s.places z = r.places z` for every `z ≠ (x,p)`, and the counts at `(x,p)` differ by at most one in each direction, `s.places (x,p) ≤ r.places (x,p)+1` and `r.places (x,p) ≤ s.places (x,p)+1`. -/
theorem tokenChange_one_place {w : GraphInst} {k : ℕ} {i : Fin k} {x}
    {r s : Resources w k} (h : TokenChange i x r s) :
    r.places = s.places ∨ ∃ p, (∀ z, z ≠ (x,p) → s.places z = r.places z) ∧
      s.places (x,p) ≤ r.places (x,p)+1 ∧ r.places (x,p) ≤ s.places (x,p)+1 := by
  classical
  cases h with
  | keep => exact Or.inl rfl
  | put p _ _ =>
    right; refine ⟨p, ?_, ?_, ?_⟩
    · intro z hz; simp [replace, Function.update_of_ne hz]
    · simp [replace]
    · simp [replace]; omega
  | take p _ _ present =>
    right; refine ⟨p, ?_, ?_, ?_⟩
    · intro z hz; simp [replace, Function.update_of_ne hz]
    · simp [replace]; omega
    · simp [replace]; omega

/-- The local map that an agent can output: `home`, `current` and `black` are the agent's indices for the home base, its own position and the black hole; `degree u` is the degree it records for the node `u`; `target u p` is the node it records behind port `p` of `u`; and `reverse u p` is the port it records back to `u`. `Accurate` relates these indices to the graph `w` through a decoding bijection. -/
structure MapOutput (w : GraphInst) where
  home : Fin w.n
  current : Fin w.n
  black : Fin w.n
  degree : Fin w.n → ℕ
  target : Fin w.n → Fin w.D → Fin w.n
  reverse : Fin w.n → Fin w.D → Fin w.D

/-- The maximum degree in the graph of the instance `w`: the supremum of `w.G.degree` over all nodes. It is computed from the degrees rather than identified with the port bound `w.D`. -/
noncomputable def delta (w : GraphInst) : ℕ := Finset.univ.sup w.G.degree

/-- The map `m` is accurate for the instance `w`, with black hole `b` and the reporting agent at `x`, when some decoding bijection `e : Fin w.n ≃ Fin w.n` sends `m.home`, `m.current` and `m.black` to `w.h`, `x` and `b` respectively, records the correct degree at every node `u` with `e u ≠ b`, records every link from such a `u` to `b` as leading to `m.black`, and records the correct target and reverse port for every link from such a `u` whose recorded target is not `m.black`. Links to other nodes may be wrongly recorded as leading to `m.black`, but only boundedly many: the number of index-oriented pairs `(u, p)` with `e u ≠ b`, `p` below the degree of `e u`, the neighbour of `e u` on `p` past `e u` in index order, that neighbour not `b`, and the edge in either direction recorded as leading to `m.black`, is at most `delta w - w.G.degree b` (natural subtraction). -/
noncomputable def Accurate (w : GraphInst) (b x : Fin w.n) (m : MapOutput w) : Prop :=
  ∃ e : Fin w.n ≃ Fin w.n,
    e m.home = w.h ∧ e m.current = x ∧ e m.black = b ∧
    (∀ u, e u ≠ b → m.degree u = w.G.degree (e u)) ∧
    (∀ u p, e u ≠ b → p.val < m.degree u →
      (w.G.nbr (e u) p = b → m.target u p = m.black) ∧
      (m.target u p ≠ m.black → e (m.target u p) = w.G.nbr (e u) p ∧
        m.reverse u p = w.G.rev (e u) p)) ∧
    ((Finset.univ : Finset (Fin w.n × Fin w.D)).filter (fun up =>
      e up.1 ≠ b ∧ up.2.val < w.G.degree (e up.1) ∧
      (e up.1).val < (w.G.nbr (e up.1) up.2).val ∧
      w.G.nbr (e up.1) up.2 ≠ b ∧ (m.target up.1 up.2 = m.black ∨
        m.target (e.symm (w.G.nbr (e up.1) up.2)) (w.G.rev (e up.1) up.2) = m.black))).card ≤
      delta w - w.G.degree b

/-- A configuration of the token protocol on the instance `w` with `k` agents: `resources` holds the token places and carried tokens; `agents` holds each agent's position, transit or resting status, entry port, state and unit board; `waitFor i` is the set of places agent `i` waits for to become empty; `awake i` records a pending wake-up for agent `i`; `output i` is the map, if any, that agent `i` has output; and `queue z` lists, in entry order, the agents traversing the link from node `z.1` on port `z.2`. -/
structure Configuration (w : GraphInst) (k : ℕ) where
  resources : Resources w k
  agents : Config (Fin w.n) ℕ Unit w.D k
  waitFor : Fin k → Finset (Place w.D)
  awake : Fin k → Prop
  output : Fin k → Option (MapOutput w)
  queue : Fin w.n × Fin w.D → List (Fin k)

/-- STATED ONLY: the queue-coherence invariant intended for reachable states.
The count formulation also rules out duplicates and membership in other queues.
Its preservation by Step and Execution is not proved here. -/
noncomputable def QueueCoherent {w : GraphInst} {k : ℕ}
    (c : Configuration w k) : Prop := by
  classical
  exact ∀ z i, (c.queue z).count i =
    if c.agents.pos i = z.1 ∧ c.agents.status i = .transit z.2 then 1 else 0

/-- What an agent can see at its current node, for a graph whose ports are indexed below `D`: `degree` is the node's degree, `entry` is the port through which the agent arrived (`none` if it started there), `tokens p` is the number of tokens at place `p` of the current node (its centre if `p = none`, otherwise its port `p`), and `carried` is the number of tokens the agent itself carries. -/
structure LocalView (D : ℕ) where
  degree : ℕ
  entry : Option (Fin D)
  tokens : Place D → ℕ
  carried : ℕ

/-- The local view of agent `i` in configuration `c`: its node's degree, its entry port, the token counts at the places of its current node, and the tokens it carries. This is exactly the view passed to the rule of a `Protocol`. -/
noncomputable def localView {w : GraphInst} {k : ℕ} (c : Configuration w k)
    (i : Fin k) : LocalView w.D :=
  ⟨w.G.degree (c.agents.pos i), c.agents.entry i,
    fun p => c.resources.places (c.agents.pos i,p), c.resources.carry i⟩

/-- Agent `i` is enabled in configuration `c` when it is waiting at a node (status `.here`) and either it is marked `awake`, it waits for no place (`c.waitFor i = ∅`), or some place `p` in `c.waitFor i` now holds no token at its current node. -/
def Enabled {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) : Prop :=
  c.agents.status i = .here ∧ (c.awake i ∨ c.waitFor i = ∅ ∨
    ∃ p ∈ c.waitFor i, c.resources.places (c.agents.pos i,p) = 0)

/-- The reply a protocol gives to a local view: `operation` is `none` for no token change, or `some (true, p)` for a put at place `p` of the current node and `some (false, p)` for a take from place `p` (the exact meaning of the two forms is enforced by `Chosen`); `state` is the agent's next state; `action` is its next movement or termination action; `waitFor` is the set of places to wait for; and `output` is the map, if any, to output. -/
structure Reply (w : GraphInst) where
  operation : Option (Bool × Place w.D)
  state : ℕ
  action : Action w.D
  waitFor : Finset (Place w.D)
  output : Option (MapOutput w)

/-- A token protocol for the instance `w`: a common `initialState` shared by all agents, and a single `rule` taking an agent's state and local view to a `Reply`. No agent identifier is passed to the rule, so all agents obey the same rule. -/
structure Protocol (w : GraphInst) where
  initialState : ℕ
  rule : ℕ → LocalView w.D → Reply w

/-- The initial configuration for `k` agents under protocol `P` on `w`: no token at any place, none lost, each agent carrying one token, at the home base `w.h` with entry `none`, status `.here`, state `P.initialState` and no output, waiting for nothing, not awake, and with every link queue empty. -/
noncomputable def initial (w : GraphInst) (k : ℕ) (P : Protocol w) : Configuration w k :=
  { resources := ⟨fun _ => 0, fun _ => 1, 0⟩
    agents := { pos := fun _ => w.h, status := fun _ => .here,
                entry := fun _ => none, state := fun _ => P.initialState, board := fun _ => () }
    waitFor := fun _ => ∅, awake := fun _ => False, output := fun _ => none, queue := fun _ => [] }

/-- The protocol, rather than the scheduler, chooses the token operation. -/
noncomputable def Chosen {w : GraphInst} {k : ℕ} (r s : Resources w k)
    (i : Fin k) (x : Fin w.n) (op : Option (Bool × Place w.D)) : Prop :=
  match op with
  | none => s = r
  | some (true,p) => (∀ q, p = some q → q.val < w.G.degree x) ∧
      r.carry i = 1 ∧ s = replace r i (x,p) (r.places (x,p)+1) 0
  | some (false,p) => (∀ q, p = some q → q.val < w.G.degree x) ∧
      r.carry i = 0 ∧ 0 < r.places (x,p) ∧ s = replace r i (x,p) (r.places (x,p)-1) 1

/-- The configuration obtained when agent `i` computes in configuration `c` with reply `a` and the token resources are replaced by `r` (whether `r` is the change `Chosen` allows for `a.operation` is checked by the caller, not here). The agent's state and action are updated, `i`'s `waitFor` and `output` are replaced by `a.waitFor` and `a.output`, and every other agent `j` is marked awake when it was already `Enabled` in `c` or a place it waited for is now empty in `r`; `i` itself is not marked awake. If `a.action` is `.go p` with `p.val` below the degree of `i`'s current node, `i` is appended to the queue for that link; otherwise the queues are unchanged. -/
noncomputable def compute {w : GraphInst} {k : ℕ} (c : Configuration w k)
    (i : Fin k) (r : Resources w k) (a : Reply w) : Configuration w k :=
  let d : Configuration w k :=
    { c with resources := r
             agents := actStep (net w.G) ⟨fun _ => 0, (), fun _ _ => (a.state, (), a.action)⟩ c.agents i
             waitFor := Function.update c.waitFor i a.waitFor
             awake := Function.update (fun j => Enabled c j ∨
               ∃ p ∈ c.waitFor j, r.places (c.agents.pos j,p) = 0) i False
             output := Function.update c.output i a.output }
  match a.action with
  | .go p => if p.val < w.G.degree (c.agents.pos i) then
      { d with queue := Function.update c.queue (c.agents.pos i,p) (c.queue (c.agents.pos i,p) ++ [i]) }
    else d
  | _ => d

/-- Agent `i` completes its traversal of port `p` of its current node, where `b` is the black hole: `arriveStep` moves it to `w.G.nbr (c.agents.pos i) p` with the matching entry port and status `.here`, or, if that neighbour is `b`, only sets its status to `.dead`. The head of the queue for `(c.agents.pos i, p)` is removed. Resources, agent states and the other fields of `c` are unchanged. -/
noncomputable def delivered {w : GraphInst} {k : ℕ} (c : Configuration w k)
    (b : Fin w.n) (i : Fin k) (p : Fin w.D) : Configuration w k :=
  { c with agents := arriveStep (net w.G) b c.agents i p
           queue := Function.update c.queue (c.agents.pos i,p)
             (c.queue (c.agents.pos i,p)).tail }

/-- The update for the destruction of agent `i` when port `p` of its current node leads to the black hole `b` (that it does is not checked here): this is `delivered c b i p`, except that the tokens `i` carried are removed from its hand and added to the ghost counter `resources.lost`. Places and all other fields are unchanged. -/
noncomputable def destroy {w : GraphInst} {k : ℕ} (c : Configuration w k)
    (b : Fin w.n) (i : Fin k) (p : Fin w.D) : Configuration w k :=
  { delivered c b i p with resources :=
      { c.resources with carry := Function.update c.resources.carry i 0
                         lost := c.resources.lost + c.resources.carry i } }

/-- No blanket fairness: selection is allowed only at an enabled node or queue head. -/
inductive Step {w : GraphInst} {k : ℕ} (b : Fin w.n) (P : Protocol w) :
    Configuration w k → Configuration w k → Fin k → Bool → Prop
  | delay (c) (i) (asleep : ¬ Enabled c i)
      (notTransit : ∀ p, c.agents.status i ≠ .transit p) : Step b P c c i false
  | node (c) (i) (r) (enabled : Enabled c i)
      (chosen : Chosen c.resources r i (c.agents.pos i)
        (P.rule (c.agents.state i) (localView c i)).operation)
      (change : TokenChange i (c.agents.pos i) c.resources r) :
      Step b P c (compute c i r (P.rule (c.agents.state i) (localView c i))) i false
  | arrival (c) (i) (p) (tail : List (Fin k))
      (transit : c.agents.status i = .transit p)
      (fifo : c.queue (c.agents.pos i,p) = i :: tail)
      (safe : w.G.nbr (c.agents.pos i) p ≠ b) (r)
      (chosen : Chosen c.resources r i (w.G.nbr (c.agents.pos i) p)
        (P.rule ((delivered c b i p).agents.state i) (localView (delivered c b i p) i)).operation)
      (change : TokenChange i (w.G.nbr (c.agents.pos i) p) c.resources r) :
      Step b P c (compute (delivered c b i p) i r
        (P.rule ((delivered c b i p).agents.state i) (localView (delivered c b i p) i))) i false
  | death (c) (i) (p) (tail : List (Fin k))
      (transit : c.agents.status i = .transit p)
      (fifo : c.queue (c.agents.pos i,p) = i :: tail)
      (black : w.G.nbr (c.agents.pos i) p = b) :
      Step b P c (destroy c b i p) i true

/-- An infinite execution of protocol `P` on instance `w` with `k` agents and black hole `b`: `config t` is the configuration at time `t`, `selected t` is the agent acting at that time, and `death t` records whether that step destroys the agent. The fields `starts` and `next` require the execution to begin in `initial w k P` and every successive pair of configurations to be related by `Step b P (config t) (config (t+1)) (selected t) (death t)`. No fairness condition is imposed here; that is the separate predicate `Scheduler`. -/
structure Execution (w : GraphInst) (k : ℕ) (b : Fin w.n) (P : Protocol w) where
  config : ℕ → Configuration w k
  selected : ℕ → Fin k
  death : ℕ → Bool
  starts : config 0 = initial w k P
  next : ∀ t, Step b P (config t) (config (t+1)) (selected t) (death t)

/-- Finite traversal and finite wakeup, including a latched enabled condition:
once enabled, the waiting agent must eventually execute, even if the token returns. -/
def Scheduler {w : GraphInst} {k : ℕ} {b} {P} (e : Execution w k b P) : Prop :=
  (∀ t i p, (e.config t).agents.status i = .transit p →
    ∃ u, t ≤ u ∧ e.selected u = i ∧
      (Enabled (e.config u) i ∨ ∃ q, (e.config u).agents.status i = .transit q)) ∧
  (∀ t i, Enabled (e.config t) i → ∃ u, t ≤ u ∧ e.selected u = i ∧
      (Enabled (e.config u) i ∨ ∃ q, (e.config u).agents.status i = .transit q))

/-- The configuration `c` solves the search for black hole `b` when at least one agent is not `.dead` and every non-dead agent `i` is `.done out` with output `some m` for a map `m` that is `Accurate w b (c.agents.pos i) m`, i.e. accurate for the black hole `b` relative to the reporting agent's current position. Termination and accuracy are required of all surviving agents, not only one. -/
noncomputable def Solved {w : GraphInst} {k : ℕ} (b : Fin w.n)
    (c : Configuration w k) : Prop :=
  (∃ i, c.agents.status i ≠ .dead) ∧
  ∀ i, c.agents.status i ≠ .dead → ∃ m out,
    c.agents.status i = .done out ∧ c.output i = some m ∧ Accurate w b (c.agents.pos i) m

/-- `compute c i r a` has token resources exactly `r`: computing replaces the resources of `c` by the given `r` and leaves no other resource change. The hypothesis-free statement is about the resource component only; whether `r` is the change the protocol's reply `a` allows is checked by the caller. -/
@[simp] theorem compute_resources {w : GraphInst} {k : ℕ} (c : Configuration w k)
    (i) (r) (a) : (compute c i r a).resources = r := by
  unfold compute; split <;> try rfl
  split <;> rfl

/-- Token balance for one step `h : Step b P c d i death` from `c` to `d` acting on agent `i`. The `accounted` supply is conserved, `accounted d.resources = accounted c.resources`, counting placed and carried tokens together with the ghost counter `lost`. The live inventory `inventory d.resources` equals `inventory c.resources` minus the tokens `i` carried in `c` if `death` is true (a death at the black hole), and equals it unchanged when `death` is false. -/
theorem step_balance {w : GraphInst} {k : ℕ} {b} {P} {c d : Configuration w k}
    {i death} (h : Step b P c d i death) :
    accounted d.resources = accounted c.resources ∧
    inventory d.resources + (if death then c.resources.carry i else 0) = inventory c.resources := by
  classical
  cases h with
  | delay => simp [accounted]
  | node i r _ _ h =>
    obtain ⟨a,b⟩ := tokenChange_balance h
    simp only [compute_resources, accounted, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ⟨by omega,a⟩
  | arrival i p tail _ _ _ r _ h =>
    obtain ⟨a,b⟩ := tokenChange_balance h
    simp only [compute_resources, accounted, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ⟨by omega,a⟩
  | death i p tail _ _ _ =>
    have h := sum_update_balance c.resources.carry i 0
    simp only [destroy, inventory, accounted, ↓reduceIte]
    constructor <;> omega

/-- For any step `h : Step b P c d i death`, the inventory never increases: `inventory d.resources ≤ inventory c.resources`. This follows from `step_balance`: a non-death step conserves inventory and a death step removes exactly the dying agent's carried tokens. -/
theorem step_inventory_nonincreasing {w : GraphInst} {k : ℕ} {b} {P}
    {c d : Configuration w k} {i death} (h : Step b P c d i death) :
    inventory d.resources ≤ inventory c.resources := by
  have := (step_balance h).2
  omega

/-- For a step `h : Step b P c d i false` with `death = false`, the inventory is conserved: `inventory d.resources = inventory c.resources`. This is the `death = false` case of `step_balance`, so no token is lost when the acting agent survives. -/
theorem safe_step_inventory {w : GraphInst} {k : ℕ} {b} {P}
    {c d : Configuration w k} {i} (h : Step b P c d i false) :
    inventory d.resources = inventory c.resources := by
  simpa using (step_balance h).2

/-- For any step `h : Step b P c d i death`, token places change in at most one place. Either `c.resources.places = d.resources.places` (the `delay` and `death` cases), or there is a place `z` such that every other place `y ≠ z` is unchanged and the counts at `z` differ by at most one in each direction: `d.resources.places z ≤ c.resources.places z + 1` and `c.resources.places z ≤ d.resources.places z + 1`. -/
theorem step_one_place {w : GraphInst} {k : ℕ} {b} {P}
    {c d : Configuration w k} {i death} (h : Step b P c d i death) :
    c.resources.places = d.resources.places ∨ ∃ z,
      (∀ y, y ≠ z → d.resources.places y = c.resources.places y) ∧
      d.resources.places z ≤ c.resources.places z + 1 ∧
      c.resources.places z ≤ d.resources.places z + 1 := by
  cases h with
  | delay => exact Or.inl rfl
  | node i r _ _ h =>
    simpa only [compute_resources] using
      (tokenChange_one_place h).imp id (fun ⟨p,h⟩ => ⟨(c.agents.pos i,p),h⟩)
  | arrival i p tail _ _ _ r _ h =>
    simpa only [compute_resources] using
      (tokenChange_one_place h).imp id (fun ⟨q,h⟩ => ⟨(w.G.nbr (c.agents.pos i) p,q),h⟩)
  | death => exact Or.inl rfl

/-- The count-engine projection of a native configuration `c`: positions, statuses, entries and agent states are kept, each agent's state is paired as `Nat.pair (c.resources.carry i) (c.agents.state i)` so the carried-token count is visible, and the board at node `x` is the place-forgetting count `boardCount c.resources x`. Place distinctions (centre versus ports) and the ghost counter `lost` are forgotten. -/
noncomputable def project {w : GraphInst} {k : ℕ} (c : Configuration w k) :
    Config (Fin w.n) ℕ ℕ w.D k :=
  { pos := c.agents.pos, status := c.agents.status, entry := c.agents.entry,
    state := fun i => Nat.pair (c.resources.carry i) (c.agents.state i),
    board := boardCount c.resources }

/-- Eventwise count action: one legal token transfer at a node. -/
def CountAction (x y a b : ℕ) : Prop :=
  tokenCount x y a = y ∧ tokenCarry x y a = b

/-- Writing `v` tokens at place `(x, p)` and `b` tokens in agent `i`'s hand via `replace r i (x, p) v b` changes the board count at `x` by the replacement amount: `boardCount (replace r i (x, p) v b) x + r.places (x, p) = boardCount r x + v`. The hand value `b` does not affect the board count. -/
private theorem board_replace {w : GraphInst} {k : ℕ} (r : Resources w k)
    (i) (x : Fin w.n) (p : Place w.D) (v b) :
    boardCount (replace r i (x,p) v b) x + r.places (x,p) =
      boardCount r x + v := by
  classical
  have := sum_update_balance (fun q => r.places (x,q)) p v
  simpa [boardCount, replace, Function.update, Prod.mk.injEq] using this

/-- The exact resource component of `tokenize`'s `actStep`, forgetting token places.
It is eventwise: no single count protocol can implement arbitrary place-sensitive rules. -/
theorem tokenChange_projects {w : GraphInst} {k : ℕ} {i : Fin k} {x}
    {r s : Resources w k} (h : TokenChange i x r s) :
    CountAction (boardCount r x) (boardCount s x) (r.carry i) (s.carry i) ∧
    (∀ y, y ≠ x → boardCount s y = boardCount r y) ∧
    (∀ j, j ≠ i → s.carry j = r.carry j) := by
  classical
  cases h with
  | keep => simp [CountAction, tokenCount, tokenCarry]
  | put p _ held =>
    have h := board_replace r i x p (r.places (x,p)+1) 0
    have eq : boardCount (replace r i (x,p) (r.places (x,p)+1) 0) x = boardCount r x + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · unfold CountAction
      rw [eq]
      simp only [replace, Function.update_self]
      rw [held]
      simp [tokenCount, tokenCarry]
      omega
    · intro y hy; simp [boardCount, replace, Function.update, hy]
    · intro j hj; simp [replace, Function.update_of_ne hj]
  | take p _ empty present =>
    have h := board_replace r i x p (r.places (x,p)-1) 1
    have eq : boardCount r x = boardCount (replace r i (x,p) (r.places (x,p)-1) 1) x + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · have carry : (replace r i (x,p) (r.places (x,p)-1) 1).carry i = 1 := by simp [replace]
      rw [carry, empty, eq]
      simp [CountAction, tokenCount, tokenCarry]
    · intro y hy; simp [boardCount, replace, Function.update, hy]
    · intro j hj; simp [replace, Function.update_of_ne hj]


/-- The full local computation projects to an actual action of the tokenized
count engine. The witness protocol is specific to this observed event. -/
theorem compute_projects {w : GraphInst} {k : ℕ} (c : Configuration w k)
    (i : Fin k) (r : Resources w k) (a : Reply w)
    (h : TokenChange i (c.agents.pos i) c.resources r) :
    ∃ Q : MobilityMatters.Papers.BlackHoleModel.Protocol ℕ ℕ w.D,
      project (compute c i r a) =
        actStep (net w.G) (tokenize .async 1 Q) (project c) i := by
  classical
  obtain ⟨⟨hc,ht⟩,hb,hi⟩ := tokenChange_projects h
  refine ⟨⟨fun _ => 0, 0, fun _ _ => (a.state, boardCount r (c.agents.pos i), a.action)⟩, ?_⟩
  have bb : boardCount r = Function.update (boardCount c.resources) (c.agents.pos i)
      (boardCount r (c.agents.pos i)) := by
    funext y
    by_cases hy : y = c.agents.pos i
    · subst y; simp
    · simp [Function.update_of_ne hy, hb y hy]
  have main : ∀ (d : Configuration w k), d.resources = r →
      d.agents = actStep (net w.G)
        ⟨fun _ => 0, (), fun _ _ => (a.state, (), a.action)⟩ c.agents i →
      project d = actStep (net w.G)
        (tokenize .async 1
          (⟨fun _ => 0, 0, fun _ _ => (a.state, boardCount r (c.agents.pos i), a.action)⟩ :
            MobilityMatters.Papers.BlackHoleModel.Protocol ℕ ℕ w.D)) (project c) i := by
    intro d hr ha
    dsimp [project, actStep, tokenize, viewOf]
    rw [hr, ha]
    dsimp [actStep, viewOf]
    simp only [Nat.unpair_pair]
    rw [hc, ht, bb]
    simp only [Function.update_self]
    congr 1
    · funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj, hi j hj]
    · funext y
      by_cases hy : y = c.agents.pos i
      · subst y; simp
      · simp [Function.update, hy]
  apply main
  · exact compute_resources c i r a
  · unfold compute
    split <;> try rfl
    split <;> rfl

/-- The audited engine leaves the board unchanged even at destructive arrivals. -/
theorem arriveStep_board_unchanged {V S W : Type*} {D k : ℕ}
    (N : Net V D) (b : V) (c : Config V S W D k) (i : Fin k) (p : Fin D) :
    (arriveStep N b c i p).board = c.board := by
  classical
  unfold arriveStep
  split <;> rfl

/-- Centre and port are different native observations with the same count observation. -/
theorem centre_port_indistinguishable (D : ℕ) (p : Fin D) :
    ∃ f g : Place D → ℕ, f ≠ g ∧ (∑ q, f q) = (∑ q, g q) := by
  classical
  refine ⟨fun q => if q = none then 1 else 0,
    fun q => if q = some p then 1 else 0, ?_, ?_⟩
  · intro h
    have := congrFun h none
    simp at this
  · simp


/-- One placed token, with the single agent carrying none; its node is x. -/
noncomputable def markedConfiguration (w : GraphInst) (x : Fin w.n) (p : Place w.D) :
    Configuration w 1 :=
  { resources := ⟨Function.update (fun _ => 0) (x,p) 1, fun _ => 0, 0⟩
    agents := { pos := fun _ => x
                status := fun _ => .here
                entry := fun _ => none
                state := fun _ => 0
                board := fun _ => () }
    waitFor := fun _ => ∅, awake := fun _ => False, output := fun _ => none, queue := fun _ => [] }

/-- The audit expressed using actual native configurations and engine views. -/
theorem native_views_alias (w : GraphInst) (x : Fin w.n) (p : Fin w.D)
    (_valid : p.val < w.G.degree x) :
    ∃ c d : Configuration w 1,
      (localView c 0).tokens ≠ (localView d 0).tokens ∧
      viewOf (net w.G) (project c) 0 = viewOf (net w.G) (project d) 0 := by
  classical
  refine ⟨markedConfiguration w x none, markedConfiguration w x (some p), ?_, ?_⟩
  · intro h
    have := congrFun h none
    simp [localView, markedConfiguration, Function.update] at this
  · simp [viewOf, project, markedConfiguration, boardCount, Function.update, Prod.mk.injEq]

/-- Carry bounds are stable under every permitted single token operation. -/
theorem tokenChange_carry_bound {w : GraphInst} {k : ℕ} {i : Fin k} {x}
    {r s : Resources w k} (h : TokenChange i x r s) (hr : ∀ j, r.carry j ≤ 1) :
    ∀ j, s.carry j ≤ 1 := by
  classical
  cases h with
  | keep => exact hr
  | put p _ _ =>
    intro j; by_cases hj : j = i
    · subst j; simp [replace]
    · simpa [replace, Function.update_of_ne hj] using hr j
  | take p _ _ _ =>
    intro j; by_cases hj : j = i
    · subst j; simp [replace]
    · simpa [replace, Function.update_of_ne hj] using hr j

/-- Dead agents have no carried token. This is preserved by every native event. -/
def DeadEmpty {w : GraphInst} {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ i, c.agents.status i = .dead → c.resources.carry i = 0

/-- The number of tokens still in play in configuration `c`: all placed tokens `∑ z, c.resources.places z` plus the carried tokens of agents that are not `.dead`, with a `.dead` agent contributing `0` in place of `c.resources.carry i`. Dead agents' carried tokens are excluded here, unlike in `inventory`, which counts them until `destroy` moves them to `lost`. -/
noncomputable def liveInventory {w : GraphInst} {k : ℕ} (c : Configuration w k) : ℕ := by
  classical
  exact (∑ z, c.resources.places z) + ∑ i,
    if c.agents.status i = .dead then 0 else c.resources.carry i

/-- Under `h : DeadEmpty c`, every `.dead` agent in `c` carries no token, so excluding dead agents' hands changes nothing: `liveInventory c = inventory c.resources`. -/
theorem liveInventory_eq {w : GraphInst} {k : ℕ} (c : Configuration w k)
    (h : DeadEmpty c) : liveInventory c = inventory c.resources := by
  classical
  unfold liveInventory inventory
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : c.agents.status i = .dead
  · simp [hi, h i hi]
  · simp [hi]

/-- Applying an action `a : Action w.D` at node `x` through `afterAct (net w.G) x a` never yields status `.dead`: `.wait` and `.stop out` stay at a node, and `.go p` either stays at the node or enters transit. Death in this model comes only from arrival at the black hole (`delivered`/`destroy`), not from an action. -/
private theorem afterAct_ne_dead {w : GraphInst} (x : Fin w.n) (a : Action w.D) :
    afterAct (net w.G) x a ≠ .dead := by
  cases a with
  | wait => simp [afterAct]
  | stop out => simp [afterAct]
  | go p => simp only [afterAct]; split <;> simp

private theorem compute_dead_empty {w : GraphInst} {k : ℕ}
    (c : Configuration w k) (i : Fin k) (r : Resources w k) (a : Reply w)
    (h : DeadEmpty c) (frame : ∀ j, j ≠ i → r.carry j = c.resources.carry j) :
    DeadEmpty (compute c i r a) := by
  classical
  have main : ∀ d : Configuration w k, d.resources = r →
      d.agents = actStep (net w.G)
        ⟨fun _ => 0, (), fun _ _ => (a.state, (), a.action)⟩ c.agents i → DeadEmpty d := by
    intro d hr ha j hj
    rw [ha] at hj
    dsimp [actStep] at hj
    by_cases ji : j = i
    · subst j
      simp only [Function.update_self] at hj
      exact False.elim (afterAct_ne_dead (c.agents.pos i) a.action hj)
    · rw [hr, frame j ji]
      apply h j
      simpa [Function.update_of_ne ji] using hj
  apply main
  · exact compute_resources c i r a
  · unfold compute; split <;> try rfl
    split <;> rfl

theorem step_dead_empty {w : GraphInst} {k : ℕ} {b} {P}
    {c d : Configuration w k} {i death} (hs : Step b P c d i death)
    (h : DeadEmpty c) : DeadEmpty d := by
  classical
  cases hs with
  | delay => exact h
  | node i r _ _ ht =>
    exact compute_dead_empty c i r _ h (tokenChange_projects ht).2.2
  | arrival i p tail transit fifo safe r chosen ht =>
    apply compute_dead_empty (delivered c b i p) i r _
    · intro j hj
      dsimp [delivered, arriveStep] at hj
      simp only [show (net w.G).nbr (c.agents.pos i) p ≠ b from safe, ↓reduceIte] at hj
      by_cases ji : j = i
      · subst j; simp at hj
      · apply h j; simpa [Function.update_of_ne ji] using hj
    · exact (tokenChange_projects ht).2.2
  | death i p tail transit fifo black =>
    intro j hj
    by_cases ji : j = i
    · subst j; simp [destroy]
    · dsimp [destroy, delivered, arriveStep] at hj ⊢
      simp only [show (net w.G).nbr (c.agents.pos i) p = b from black, ↓reduceIte,
        Function.update_of_ne ji] at hj ⊢
      exact h j hj

theorem execution_dead_empty {w : GraphInst} {k : ℕ} {b} {P}
    (e : Execution w k b P) (t : ℕ) : DeadEmpty (e.config t) := by
  induction t with
  | zero => rw [e.starts]; intro i h; simp [initial] at h
  | succ t ih => exact step_dead_empty (e.next t) ih

/-- The corrected balance law, explicitly summing only live carried tokens. -/
theorem execution_live_balance {w : GraphInst} {k : ℕ} {b} {P}
    (e : Execution w k b P) (t : ℕ) :
    liveInventory (e.config (t+1)) + (e.config (t+1)).resources.lost =
      liveInventory (e.config t) + (e.config t).resources.lost ∧
    liveInventory (e.config (t+1)) +
      (if e.death t then (e.config t).resources.carry (e.selected t) else 0) =
      liveInventory (e.config t) := by
  rw [liveInventory_eq _ (execution_dead_empty e (t+1)),
      liveInventory_eq _ (execution_dead_empty e t)]
  exact step_balance (e.next t)


theorem execution_live_nonincreasing {w : GraphInst} {k : ℕ} {b} {P}
    (e : Execution w k b P) (t : ℕ) :
    liveInventory (e.config (t+1)) ≤ liveInventory (e.config t) := by
  have := (execution_live_balance e t).2
  omega

theorem execution_live_safe {w : GraphInst} {k : ℕ} {b} {P}
    (e : Execution w k b P) (t : ℕ) (safe : e.death t = false) :
    liveInventory (e.config (t+1)) = liveInventory (e.config t) := by
  have h := (execution_live_balance e t).2
  simpa [safe] using h

/-- Every native event without ingress projects to one count-engine step or
stutter. The state hypothesis precisely excludes both safe and black-hole ingress. -/
theorem step_projects_without_arrival {w : GraphInst} {k : ℕ} {b} {P}
    {c d : Configuration w k} {i death} (h : Step b P c d i death)
    (notTransit : ∀ p, c.agents.status i ≠ .transit p) :
    project d = project c ∨
      ∃ Q : MobilityMatters.Papers.BlackHoleModel.Protocol ℕ ℕ w.D,
        project d = step (net w.G) b (tokenize .async 1 Q) (project c) (i,true) := by
  classical
  cases h with
  | delay => exact Or.inl rfl
  | node i r enabled _ ht =>
    have here := enabled.1
    obtain ⟨Q,hQ⟩ := compute_projects c i r _ ht
    right; refine ⟨Q, ?_⟩
    simpa only [step, project, here, ↓reduceIte] using hQ
  | arrival i p tail transit _ _ _ _ _ => exact False.elim (notTransit p transit)
  | death i p tail transit _ _ => exact False.elim (notTransit p transit)

theorem step_carry_bound {w : GraphInst} {k : ℕ} {b} {P}
    {c d : Configuration w k} {i death} (hs : Step b P c d i death)
    (hr : ∀ j, c.resources.carry j ≤ 1) : ∀ j, d.resources.carry j ≤ 1 := by
  classical
  cases hs with
  | delay => exact hr
  | node i r _ _ ht => simpa only [compute_resources] using tokenChange_carry_bound ht hr
  | arrival i p tail _ _ _ r _ ht =>
    simpa only [compute_resources] using tokenChange_carry_bound ht hr
  | death i p tail _ _ _ =>
    intro j
    by_cases ji : j = i
    · subst j; simp [destroy]
    · simpa [destroy, Function.update_of_ne ji] using hr j

theorem execution_one_carried_token {w : GraphInst} {k : ℕ} {b} {P}
    (e : Execution w k b P) (t : ℕ) : ∀ i, (e.config t).resources.carry i ≤ 1 := by
  induction t with
  | zero => rw [e.starts]; simp [initial]
  | succ t ih => exact step_carry_bound (e.next t) ih

/-- Finite reachability does not presuppose an infinite execution. -/
inductive Reachable {w : GraphInst} {k : ℕ} (b : Fin w.n) (P : Protocol w) :
    Configuration w k → Prop
  | initial : Reachable b P (initial w k P)
  | next {c d i death} : Reachable b P c → Step b P c d i death → Reachable b P d

/-- Strict-operation repair: a protocol must supply node progress, arrival
progress (the head of the queue of a safe link can be delivered: the operation
its rule requests at the destination is legal) and at least one
scheduler-admissible execution. None follows for arbitrary strict rules.
The last is an explicit requirement, not a theorem of scheduler existence;
deriving it from the two progress clauses needs `QueueCoherent` on reachable
configurations, which is NOT PROVED here. -/
def ProtocolProgress (w : GraphInst) (P : Protocol w) : Prop :=
  ∀ b, b ≠ w.h →
    (∀ c : Configuration w (delta w + 1), Reachable b P c →
      ∀ i, Enabled c i → ∃ d, Step b P c d i false) ∧
    (∀ c : Configuration w (delta w + 1), Reachable b P c →
      ∀ i p tail, c.agents.status i = .transit p →
        c.queue (c.agents.pos i,p) = i :: tail → w.G.nbr (c.agents.pos i) p ≠ b →
        ∃ d, Step b P c d i false) ∧
    ∃ e : Execution w (delta w + 1) b P, Scheduler e

/-- The paper's team size and finite termination requirement, with explicit
progress and scheduler non-vacuity (review option (b)). -/
noncomputable def SolvesNative (w : GraphInst) (P : Protocol w) : Prop :=
  ProtocolProgress w P ∧
  ∀ b, b ≠ w.h → ∀ e : Execution w (delta w + 1) b P,
    Scheduler e → ∃ T, Solved b (e.config T)

/-- Exact non-vacuity condition required by this strict semantics. -/
theorem progress_execution {w : GraphInst} {P : Protocol w}
    (h : ProtocolProgress w P) (b : Fin w.n) (hb : b ≠ w.h) :
    ∃ e : Execution w (delta w + 1) b P, Scheduler e :=
  (h b hb).2.2

theorem solvesNative_execution {w : GraphInst} {P : Protocol w}
    (h : SolvesNative w P) (b : Fin w.n) (hb : b ≠ w.h) :
    ∃ e : Execution w (delta w + 1) b P, Scheduler e :=
  progress_execution h.1 b hb

/-- The previous universal termination obligation is preserved verbatim. -/
theorem solvesNative_termination {w : GraphInst} {P : Protocol w}
    (h : SolvesNative w P) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b P) (hs : Scheduler e) :
    ∃ T, Solved b (e.config T) := h.2 b hb e hs

/-- A rule asking to take at the initial full hand has no initial event.
This witnesses why scheduler existence cannot be asserted for arbitrary protocols. -/
theorem illegal_take_no_step {w : GraphInst} {k : ℕ} {P : Protocol w}
    (bad : ∀ v, (P.rule P.initialState v).operation = some (false, none))
    {b : Fin w.n} {d : Configuration w k} {i death} :
    ¬ Step b P (initial w k P) d i death := by
  intro h
  cases h with
  | delay i asleep nt => exact asleep ⟨rfl, Or.inr (Or.inl rfl)⟩
  | node i r enabled chosen change =>
    simp only [initial] at chosen
    rw [bad] at chosen
    have impossible : (1 : ℕ) = 0 := chosen.2.1
    omega
  | arrival i p tail transit fifo safe r chosen change =>
    simp [initial] at transit
  | death i p tail transit fifo black => simp [initial] at transit

theorem illegal_take_no_execution {w : GraphInst} {k : ℕ} {P : Protocol w}
    (bad : ∀ v, (P.rule P.initialState v).operation = some (false, none))
    (b : Fin w.n) : ¬ Nonempty (Execution w k b P) := by
  rintro ⟨e⟩
  have h := e.next 0
  rw [e.starts] at h
  exact illegal_take_no_step bad h

theorem illegal_take_not_solvesNative {w : GraphInst} {P : Protocol w}
    (bad : ∀ v, (P.rule P.initialState v).operation = some (false, none))
    (b : Fin w.n) (hb : b ≠ w.h) : ¬ SolvesNative w P := by
  intro h
  obtain ⟨e, _⟩ := solvesNative_execution h b hb
  exact illegal_take_no_execution bad b ⟨e⟩

/-- Every configuration of an execution is finitely reachable. -/
theorem execution_reachable {w : GraphInst} {k : ℕ} {b} {P}
    (e : Execution w k b P) (t : ℕ) : Reachable b P (e.config t) := by
  induction t with
  | zero => rw [e.starts]; exact Reachable.initial
  | succ t ih => exact Reachable.next ih (e.next t)

/-- `SolvesNative` is not vacuous: for every black-hole position other than home
some finitely reachable configuration is solved. -/
theorem solvesNative_reachable_solved {w : GraphInst} {P : Protocol w}
    (h : SolvesNative w P) (b : Fin w.n) (hb : b ≠ w.h) :
    ∃ c : Configuration w (delta w + 1), Reachable b P c ∧ Solved b c := by
  obtain ⟨e, hs⟩ := solvesNative_execution h b hb
  obtain ⟨T, hT⟩ := solvesNative_termination h b hb e hs
  exact ⟨e.config T, execution_reachable e T, hT⟩

/-- The arrival analogue of `illegal_take_no_step`: an agent in transit whose rule
requests an illegal token operation at its destination has no event of its own
other than a death (a `delay` needs an agent that is not in transit, a `node`
step an agent at a node, an `arrival` a legal operation). -/
theorem illegal_arrival_no_step {w : GraphInst} {k : ℕ} {P : Protocol w} {b : Fin w.n}
    {c : Configuration w k} {i : Fin k} {p : Fin w.D}
    (transit : c.agents.status i = .transit p)
    (illegal : ∀ r, ¬ Chosen c.resources r i (w.G.nbr (c.agents.pos i) p)
      (P.rule ((delivered c b i p).agents.state i) (localView (delivered c b i p) i)).operation)
    {d : Configuration w k} : ¬ Step b P c d i false := by
  intro h
  cases h with
  | delay _ asleep nt => exact nt p transit
  | node _ r enabled chosen change =>
    have := enabled.1
    rw [transit] at this
    cases this
  | arrival _ q tail tr fifo safe r chosen change =>
    rw [transit] at tr
    cases tr
    exact illegal r chosen

/-- A protocol that can reach a configuration in which the head of the queue of a
safe link requests an illegal operation at its destination has no arrival
progress. -/
theorem illegal_arrival_not_progress {w : GraphInst} {P : Protocol w} {b : Fin w.n}
    (hb : b ≠ w.h) {c : Configuration w (delta w + 1)} (hc : Reachable b P c)
    {i : Fin (delta w + 1)} {p : Fin w.D} {tail : List (Fin (delta w + 1))}
    (transit : c.agents.status i = .transit p)
    (fifo : c.queue (c.agents.pos i,p) = i :: tail)
    (safe : w.G.nbr (c.agents.pos i) p ≠ b)
    (illegal : ∀ r, ¬ Chosen c.resources r i (w.G.nbr (c.agents.pos i) p)
      (P.rule ((delivered c b i p).agents.state i) (localView (delivered c b i p) i)).operation) :
    ¬ ProtocolProgress w P := by
  intro h
  obtain ⟨d, hd⟩ := (h b hb).2.1 c hc i p tail transit fifo safe
  exact illegal_arrival_no_step transit illegal hd

/-- The arrival analogue of `illegal_take_not_solvesNative`. -/
theorem illegal_arrival_not_solvesNative {w : GraphInst} {P : Protocol w} {b : Fin w.n}
    (hb : b ≠ w.h) {c : Configuration w (delta w + 1)} (hc : Reachable b P c)
    {i : Fin (delta w + 1)} {p : Fin w.D} {tail : List (Fin (delta w + 1))}
    (transit : c.agents.status i = .transit p)
    (fifo : c.queue (c.agents.pos i,p) = i :: tail)
    (safe : w.G.nbr (c.agents.pos i) p ≠ b)
    (illegal : ∀ r, ¬ Chosen c.resources r i (w.G.nbr (c.agents.pos i) p)
      (P.rule ((delivered c b i p).agents.state i) (localView (delivered c b i p) i)).operation) :
    ¬ SolvesNative w P :=
  fun h => illegal_arrival_not_progress hb hc transit fifo safe illegal h.1

/-- The configuration after one agent leaves home through a valid port `p`, keeping its
token and entering the state `s₁`. -/
private theorem carriedTake_after {w : GraphInst} {k : ℕ} {P : Protocol w} {s₁ : ℕ}
    {p : Fin w.D} (i : Fin k) (valid : p.val < w.G.degree w.h) :
    (compute (initial w k P) i (initial w k P).resources ⟨none, s₁, .go p, ∅, none⟩).agents.pos i
        = w.h ∧
    (compute (initial w k P) i (initial w k P).resources ⟨none, s₁, .go p, ∅, none⟩).agents.status i
        = .transit p ∧
    (compute (initial w k P) i (initial w k P).resources ⟨none, s₁, .go p, ∅, none⟩).queue (w.h,p)
        = [i] ∧
    (compute (initial w k P) i (initial w k P).resources ⟨none, s₁, .go p, ∅, none⟩).resources.carry i
        = 1 ∧
    (compute (initial w k P) i (initial w k P).resources ⟨none, s₁, .go p, ∅, none⟩).agents.state i
        = s₁ := by
  simp [compute, initial, valid, actStep, afterAct, net]

/-- **A protocol the arrival clause rejects.**  Every agent leaves home through the valid
port `p` carrying its token and enters the state `s₁`; in the state `s₁` the rule asks to take
a token from the centre.  On arrival the hand is full, so the request is illegal, and the
first agent to leave has no arrival step: the protocol is not `SolvesNative` (for a black hole
`b` that is neither home nor the node behind `p`).  Before the arrival clause was added to
`ProtocolProgress` this protocol passed its node clause. -/
theorem carriedTake_not_solvesNative {w : GraphInst} {P : Protocol w} {s₁ : ℕ} {p : Fin w.D}
    (out : ∀ v, P.rule P.initialState v = ⟨none, s₁, .go p, ∅, none⟩)
    (bad : ∀ v, (P.rule s₁ v).operation = some (false, none))
    (valid : p.val < w.G.degree w.h)
    {b : Fin w.n} (hb : b ≠ w.h) (safe : w.G.nbr w.h p ≠ b) : ¬ SolvesNative w P := by
  classical
  let i : Fin (delta w + 1) := 0
  obtain ⟨hpos, hstatus, hqueue, hcarry, hstate⟩ :=
    carriedTake_after (P := P) (s₁ := s₁) (k := delta w + 1) i valid
  have hstep : Step b P (initial w (delta w + 1) P)
      (compute (initial w (delta w + 1) P) i (initial w (delta w + 1) P).resources
        ⟨none, s₁, .go p, ∅, none⟩) i false := by
    have hst : (initial w (delta w + 1) P).agents.state i = P.initialState := rfl
    have h := Step.node (b := b) (P := P) (initial w (delta w + 1) P) i
      (initial w (delta w + 1) P).resources ⟨rfl, Or.inr (Or.inl rfl)⟩
      (by rw [hst, out]; rfl) (TokenChange.keep _)
    rwa [hst, out] at h
  refine illegal_arrival_not_solvesNative hb (Reachable.next Reachable.initial hstep)
    (i := i) (p := p) (tail := []) hstatus ?_ ?_ ?_
  · rw [hpos]; exact hqueue
  · rw [hpos]; exact safe
  · intro r hch
    have hs : ((delivered (compute (initial w (delta w + 1) P) i
        (initial w (delta w + 1) P).resources ⟨none, s₁, .go p, ∅, none⟩) b i p).agents.state i)
        = s₁ := by
      simp only [delivered, arriveStep]
      split <;> exact hstate
    rw [hs, bad] at hch
    have h0 := hch.2.1
    rw [hcarry] at h0
    omega

#print axioms solvesNative_execution
#print axioms solvesNative_reachable_solved
#print axioms carriedTake_not_solvesNative
#print axioms illegal_arrival_not_solvesNative
#print axioms illegal_take_not_solvesNative
#print axioms native_views_alias
#print axioms arriveStep_board_unchanged
#print axioms execution_one_carried_token
#print axioms step_projects_without_arrival
#print axioms execution_live_balance
#print axioms step_balance
#print axioms step_one_place
#print axioms tokenChange_projects
end MobilityMatters.Survey.BlackHoleSearch.TokenPlaces
