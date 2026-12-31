module

public import MobilityMatters.Survey.Decontamination.SearchNumber
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.Whiteboard
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None

@[expose] public section

/-!
# The lower-bound model of monotone connected decontamination of unknown graphs (task #56, step 2a; task #96)

NEW MODULE (16 Nov 2026), additive: no existing declaration changes; in particular
`model_unknown_monotone` (`Survey/Decontamination/Models/UnknownMonotone.lean`, generated) is not
edited (as of task #56; since task #96 the variant is the corrected one, see below).  A **pinned sibling** of the model of the variant `unknown-monotone`, with the model of the
lower bound of [Ilcinkas2009Monotonicity], Theorem 2 (HAL manuscript p. 3; the model, §1.1 and
§1.2, p. 2), decided by the coordinator (APPROVAL #56 step 2a, notes of 16 Nov 2026).

The variant's model after hub task 96.  Since the coordinator ruling of 25 Nov 2026 on task 96
(contract-96, route B) the variant `unknown-monotone` itself has distinct identifiers
(`ids := .unique`), synchronous rounds (`timing := .sync`) and the knowledge `unknown`, with
`nodeMemory := .none`.  This task #56 compatibility model is the corrected variant with
`nodeMemory := .whiteboard` (`axes_unknown_monotone_lb_eq_variant`,
`parts_unknown_monotone_lb_eq_variant`, both `rfl`); it also keeps the time flag `epochs = true`
of the old asynchronous variant, where the synchronous variant counts rounds (`composeT … false`),
which changes only the time readings.  The goal is monotone connected **node** decontamination
(`parts_unknown_monotone_lb_read`), the node version of Ilcinkas's edge search (APPROVAL #56,
Q2).  Use `homeBase_lb` to select instances with one home base: the axis `initial` stays
`arbitrary`.  Whiteboard snapshots are read-only and chosen by the adversary (engine finding
GA-wb, planned task 365): the paper allows writes under fair mutual exclusion (§1.1); the
`O(n)`-bit bound is mc_search's use (§1.2).  With `.whiteboard` the adversary may also choose
the board contents, so this model admits more runs than the variant with the same programs; a
lower bound on the agents proved over the variant would transfer here, but no transfer theorem
is claimed.

The knowledge meaning `Unknown` has the same `control` and `knowsBound` as `None`
(`knowledge_lb_control`, `rfl`): it changes only the goal guard, which asks for monotonicity
(`parts_unknown_monotone_lb_read`).

| item | Lean | status |
|---|---|---|
| the axes of the sibling | `axes_unknown_monotone_lb`, `axes_unknown_monotone_lb_eq` | definition; PROVED (`rfl`) |
| they are the corrected variant's with `nodeMemory := .whiteboard` (hub task 96) | `axes_unknown_monotone_lb_eq_variant` | PROVED (`rfl`) |
| the parts of the sibling | `parts_unknown_monotone_lb`, `parts_unknown_monotone_lb_eq` | definition; PROVED (`rfl`) |
| they are the corrected variant's with `NodeMemory.Whiteboard` (hub task 96) | `parts_unknown_monotone_lb_eq_variant` | PROVED (`rfl`) |
| `Unknown` and `None` have the same control and bound | `knowledge_lb_control` | PROVED (`rfl`) |
| the model | `model_unknown_monotone_lb` | definition |
| its read is `Goal ∧ CleanConnected ∧ Monotone` | `parts_unknown_monotone_lb_read` | PROVED |
| its instances are the variant's | `model_unknown_monotone_lb_world` | PROVED (`rfl`) |
| the team belongs to the instance | `model_unknown_monotone_lb_teamAt` | PROVED |
| the home-base class / the benchmark on it (the variant's, delegated) | `homeBase_lb`, `searchNumber_lb`; `homeBase_lb_eq`, `searchNumber_lb_eq` | definitions; PROVED (`rfl`) |
-/

namespace MobilityMatters.Survey.Decontamination.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the task #56 compatibility model for [Ilcinkas2009Monotonicity] (Theorem 2):
distinct identifiers (`ids = unique`), adversary-written read-only whiteboards
(`nodeMemory = whiteboard`), synchronous rounds (`timing = sync`) and an unknown graph
(`knowledge = unknown`).  Since hub task 96 these are the axes of the variant with
`nodeMemory := .whiteboard` (`axes_unknown_monotone_lb_eq_variant`). -/
def axes_unknown_monotone_lb : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .whiteboard
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .unknown
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The sibling's axes, written against the variant's axes (true by `rfl` before and after hub
task 96, which set the variant's `ids`, `timing` and `knowledge` to these values). -/
theorem axes_unknown_monotone_lb_eq : axes_unknown_monotone_lb =
    { axes_unknown_monotone with
      ids := .unique
      timing := .sync
      nodeMemory := .whiteboard
      knowledge := .unknown } := rfl

/-- **The sibling is the corrected variant with whiteboards** (hub task 96): its axes are
`axes_unknown_monotone` with `nodeMemory := .whiteboard` only. -/
theorem axes_unknown_monotone_lb_eq_variant :
    axes_unknown_monotone_lb = { axes_unknown_monotone with nodeMemory := .whiteboard } := rfl

/-- The **meanings** of the task #56 compatibility model: the parts of the variant
(`parts_unknown_monotone`) with `Timing.Sync`, `Ids.Unique`, `NodeMemory.Whiteboard` and
`Knowledge.Unknown`; since hub task 96 only `NodeMemory.Whiteboard` differs
(`parts_unknown_monotone_lb_eq_variant`). -/
noncomputable def parts_unknown_monotone_lb : MobilityMatters.Assemble.GraphAgents.Compose.Parts :=
  { parts_unknown_monotone with
    timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
    ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
    nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.Whiteboard.meaning
    knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown.meaning }

/-- The sibling's parts, written against the variant's parts (true by `rfl` before and after
hub task 96). -/
theorem parts_unknown_monotone_lb_eq : parts_unknown_monotone_lb =
    { parts_unknown_monotone with
      timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
      ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
      nodeMemory :=
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.Whiteboard.meaning
      knowledge :=
        MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown.meaning } := rfl

/-- **The sibling's parts are the corrected variant's with whiteboards** (hub task 96). -/
theorem parts_unknown_monotone_lb_eq_variant :
    parts_unknown_monotone_lb =
      { parts_unknown_monotone with
        nodeMemory :=
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.Whiteboard.meaning } :=
  rfl

/-- The knowledge `unknown` has the **same control bits and the same bound** as `none`: it changes
only the goal guard. -/
theorem knowledge_lb_control :
    MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown.meaning.control =
      MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning.control ∧
    MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown.meaning.knowsBound =
      MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning.knowsBound :=
  ⟨rfl, rfl⟩

/-- **The task #56 compatibility model for [Ilcinkas2009Monotonicity]**, Theorem 2: a team of
agents with distinct identifiers and adversary-written, read-only whiteboards, in synchronous
rounds, clears an unknown graph in a monotone connected way (the team from the instance, as in
`model_unknown_monotone`); rows select the home-base instances with `homeBase_lb`.  It keeps the
time flag `true` (epochs) of the old asynchronous variant. -/
noncomputable def model_unknown_monotone_lb : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_unknown_monotone_lb familyGoal true
    parts_unknown_monotone_lb

/-- **The check of the goal**: the sibling reads a run as decontaminated, with a connected clean
part, **and monotone** (the guard `K.isUnknown` holds). -/
theorem parts_unknown_monotone_lb_read (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (e : GraphAgentExecution a w) :
    parts_unknown_monotone_lb.read a w e ↔
      letI := w.hAdj
      ∃ C : ℕ → Set (Fin w.n),
        Survey.Decontamination.Goal w.H (decontaminationState e C) ∧
          Survey.Decontamination.CleanConnected w.H (decontaminationState e C) ∧
          Survey.Decontamination.Monotone (decontaminationState e C) := by
  simp [MobilityMatters.Assemble.GraphAgents.Compose.Parts.read, parts_unknown_monotone_lb,
    parts_unknown_monotone,
    MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Decontamination.Goal.meaning,
    MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Decontamination.Goal.readOf,
    MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown.isUnknown_iff]

/-- The sibling's instances are the variant's (definitionally). -/
theorem model_unknown_monotone_lb_world :
    model_unknown_monotone_lb.World = model_unknown_monotone.World := rfl

/-- The team belongs to the instance. -/
theorem model_unknown_monotone_lb_teamAt (u : model_unknown_monotone_lb.Algo)
    (w : model_unknown_monotone_lb.World) :
    model_unknown_monotone_lb.teamAt u w = model_unknown_monotone_lb.team w :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

/-- **The home-base instances** of the lower-bound model: all the agents start on one node, the
home base (`homeBase_unknown_monotone`). -/
def homeBase_lb (w : model_unknown_monotone_lb.World) : Prop :=
  homeBase_unknown_monotone w

/-- **The benchmark at the lower-bound model**: the search number `mcsNumber` (node version) of the
instance's graph from the node of the first agent (`searchNumber_unknown_monotone`). -/
noncomputable def searchNumber_lb (w : model_unknown_monotone_lb.World) : ℕ :=
  searchNumber_unknown_monotone w

/-- The benchmark is the variant's, read on the same instances. -/
theorem searchNumber_lb_eq :
    searchNumber_lb = (searchNumber_unknown_monotone : model_unknown_monotone_lb.World → ℕ) := rfl

/-- The home-base class is the variant's, read on the same instances. -/
theorem homeBase_lb_eq :
    homeBase_lb = (homeBase_unknown_monotone : model_unknown_monotone_lb.World → Prop) := rfl

end MobilityMatters.Survey.Decontamination.Models
