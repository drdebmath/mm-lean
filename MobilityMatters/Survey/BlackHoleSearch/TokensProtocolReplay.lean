module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolRegression

@[expose] public section

/-!
# Shared replay snapshots of the Dobrev token protocols (#6485)

The snapshot layer used by `TokensProtocolRefute` (accepted protocol `dobrevProtocol`) and
`TokensProtocolFaithful` (paper-faithful `dobrevProtocolF`): neither protocol appears in these
declarations, so both files import this one instead of keeping a copy each.

| Source | Lean name | Status |
|---|---|---|
| replay snapshot with wait sets, `Matches2`, `enabledB` | `Snap`, `start2`, `Matches2`, `enabledB`, `enabled_iff` | DEFINED / PROVED (helper) |
| local computation of `compute` | `compute_waitFor`, `compute_awake`, `getD_map_finRange` | PROVED (helper) |
| atom and its application | `Atom2`, `Atom2.raw`, `applyAtom2` | DEFINED |
| arrival | `land2`, `land2_matches` | DEFINED / PROVED (helper) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolReplay

open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolRegression

section Replay

variable {w : GraphInst} {k : ℕ}

/-- A replay snapshot for runs with wait sets: the `Snapshot` fields of
`TokensProtocolRegression`, the wait set of each agent as a list of places (`Configuration.waitFor`)
and the latched `awake` flags as a list indexed by agent number (`Configuration.awake`). -/
structure Snap (w : GraphInst) (k : ℕ) where
  base : Snapshot w k
  wait : Fin k → List (Place w.D)
  awake : List Bool

/-- The snapshot of the initial configuration: `TokensProtocolRegression.start` (every agent at the
homebase, `here`, memory `mem0`), empty wait sets and no agent latched `awake` (`k` copies of `false`).
`matches2_initial` shows it describes `initial w k (dobrevProtocol w)`. -/
def start2 (w : GraphInst) (k : ℕ) : Snap w k := ⟨start w k, fun _ => [], List.replicate k false⟩

/-- A snapshot describes a configuration: positions, entry ports, statuses, resources and queues
agree, each agent state is the code of the snapshot memory, each wait set is the snapshot list as a
finset, and agent `j` is latched `awake` iff entry `j` of `s.awake` is `true` (`false` past the end). -/
structure Matches2 (s : Snap w k) (c : Configuration w k) : Prop where
  pos : c.agents.pos = s.base.pos
  entry : c.agents.entry = s.base.entry
  status : c.agents.status = s.base.status
  state : c.agents.state = fun i => Encodable.encode (s.base.mem i)
  resources : c.resources = s.base.resources
  queue : c.queue = s.base.queue
  waitFor : c.waitFor = fun j => (s.wait j).toFinset
  awake : ∀ j : Fin k, c.awake j ↔ s.awake.getD j.val false = true

/-- Boolean test for the status `here`. -/
def isHere : Status w.D → Bool
  | .here => true
  | _ => false

/-- Boolean test for a status `transit p` (any port `p`). -/
def isTransit : Status w.D → Bool
  | .transit _ => true
  | _ => false

/-- Boolean form of `Enabled` on a snapshot: agent `j` is `here` and is latched `awake`, or waits for
nothing, or some place it waits for at its node holds no token. -/
def enabledB (s : Snap w k) (j : Fin k) : Bool :=
  isHere (s.base.status j) && (s.awake.getD j.val false || (s.wait j).isEmpty ||
    (s.wait j).any (fun p => decide (s.base.resources.places (s.base.pos j, p) = 0)))

/-- On a matching snapshot `enabledB` decides `Enabled`. -/
theorem enabled_iff {s : Snap w k} {c : Configuration w k} (hm : Matches2 s c) (j : Fin k) :
    Enabled c j ↔ enabledB s j = true := by
  unfold Enabled enabledB
  rw [hm.status, hm.waitFor, hm.resources, hm.pos, hm.awake j]
  cases s.base.status j <;>
    simp [isHere, List.isEmpty_iff, List.toFinset_eq_empty_iff, List.any_eq_true, or_assoc]

/-- A local computation replaces the wait set of the computing agent by the reply's wait set (same
statement as `TokensProtocolFairRun.compute_waitFor`, restated here). -/
theorem compute_waitFor (c : Configuration w k) (i : Fin k) (r : Resources w k) (a : Reply w) :
    (compute c i r a).waitFor = Function.update c.waitFor i a.waitFor := by
  unfold compute; split <;> try rfl
  split <;> rfl

/-- After a local computation of agent `i` with new resources `r`, another agent is latched `awake`
iff it was enabled or some place it waits for is empty under `r`; agent `i` itself is not latched
(same statement as `TokensProtocolFairRun.compute_awake`, restated here). -/
theorem compute_awake (c : Configuration w k) (i : Fin k) (r : Resources w k) (a : Reply w) :
    (compute c i r a).awake = Function.update (fun j => Enabled c j ∨
      ∃ p ∈ c.waitFor j, r.places (c.agents.pos j, p) = 0) i False := by
  unfold compute; split <;> try rfl
  split <;> rfl

/-- Reading entry `j` of the list `g 0, …, g (k - 1)` gives `g j`. -/
theorem getD_map_finRange (g : Fin k → Bool) (j : Fin k) :
    ((List.finRange k).map g).getD j.val false = g j := by
  simp [List.getD_eq_getElem?_getD]

/-- An atomic step of the core rule with an arbitrary wait set: the token operation, the action
(`wait` or `go p`), the wait places as natural-number places, and the next memory. -/
structure Atom2 where
  op : Option (Bool × Option ℕ)
  act : CAct
  wf : List (Option ℕ)
  next : Mem

/-- The core reply of an atom, with state `s` and no map output. -/
def Atom2.raw (a : Atom2) (s : ℕ) : CReply := ⟨a.op, s, a.act, a.wf, none⟩

/-- The snapshot after agent `i` performs atom `a`: status from `afterAct`, new memory, token
operation by `updateResources`, the agent appended to the queue of the link it enters, its wait set
replaced, and the `awake` latches recomputed as in `compute_awake` (agent `i` unlatched; another
agent latched iff it was enabled or a place it waits for is empty after the operation). -/
def applyAtom2 (s : Snap w k) (i : Fin k) (a : Atom2) : Snap w k :=
  let r := decorate w.D (a.raw 0)
  let res := updateResources s.base i r.operation
  ⟨{ s.base with
      status := Function.update s.base.status i (afterAct (net w.G) (s.base.pos i) r.action)
      mem := Function.update s.base.mem i a.next
      resources := res
      queue := match r.action with
        | .go p => if p.val < w.G.degree (s.base.pos i) then
            Function.update s.base.queue (s.base.pos i, p) (s.base.queue (s.base.pos i, p) ++ [i])
          else s.base.queue
        | _ => s.base.queue },
   Function.update s.wait i (a.wf.filterMap (convPlace w.D)),
   (List.finRange k).map (fun j => if j = i then false else (enabledB s j ||
      (s.wait j).any (fun p => decide (res.places (s.base.pos j, p) = 0))))⟩

/-- Arrival of agent `i` through port `p` at a node that is not the black hole (`land`). -/
def land2 (s : Snap w k) (i : Fin k) (p : Fin w.D) : Snap w k := { s with base := land s.base i p }

/-- `land2` matches `delivered` when the link from port `p` does not lead to the black hole `b`. -/
theorem land2_matches {b : Fin w.n} {s : Snap w k} {c : Configuration w k} (hm : Matches2 s c)
    (i : Fin k) (p : Fin w.D) (h : w.G.nbr (s.base.pos i) p ≠ b) :
    Matches2 (land2 s i p) (delivered c b i p) := by
  constructor <;> simp [land2, land, delivered, arriveStep, hm.pos, hm.entry, hm.status,
    hm.state, hm.queue, hm.waitFor, hm.resources, hm.awake, net, h]

end Replay

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolReplay
