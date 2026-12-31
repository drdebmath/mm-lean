module

public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabels
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled

@[expose] public section

/-!
# Root marks for graph agents

Bhagat2024Deterministic §3, p. 20, treats the root as the only marked node.
An instance uses its internal node label zero to encode that mark. The program
and its output channel see only the mark at the current node.

| Source | Lean name | Status |
|---|---|---|
| §3, p. 20, one marked root | `rootOnlyNode`, `GraphAgentProgram.rootOnly`, `GraphAgentAlgorithm.rootOnly` | DEFINED |
| §3, p. 20, observation of the marked root | `rootOnlyNode_look`, `GraphAgentProgram.rootOnly_compute_look`, `GraphAgentAlgorithm.rootOnly_output_look` | PROVED (model sanity) |
| §3, p. 20, root-marked model readings | `Compose.Readings.rootOnly`, `Compose.composeArbitraryRooted` | DEFINED |
-/

namespace MobilityMatters.Assemble.GraphAgents

open MobilityMatters.Formalization

/-- The local mark is present exactly at the node with internal label zero. -/
def rootOnlyNode (node : Option ℕ) : Option ℕ :=
  if node = some 0 then some 0 else none

/-- The root mark filter keeps the node field `some 0`, the internal label of the root. -/
@[simp] theorem rootOnlyNode_zero : rootOnlyNode (some 0) = some 0 := by
  simp [rootOnlyNode]

/-- For any internal node label `n` different from zero, the root mark filter returns `none`: only the root is marked. -/
@[simp] theorem rootOnlyNode_nonzero {n : ℕ} (hn : n ≠ 0) :
    rootOnlyNode (some n) = none := by
  simp [rootOnlyNode, hn]

/-- The root mark filter returns `none` when the node field is empty (labels are not visible). -/
@[simp] theorem rootOnlyNode_none : rootOnlyNode none = none := by
  simp [rootOnlyNode]

/-- Present only the root mark in the local node field at Compute. -/
def GraphAgentProgram.rootOnly (p : GraphAgentProgram) : GraphAgentProgram :=
  { p with compute := fun D s v => p.compute D s { v with node := rootOnlyNode v.node } }

/-- Present the same root mark to Compute and Output. -/
def GraphAgentAlgorithm.rootOnly (a : GraphAgentAlgorithm) : GraphAgentAlgorithm where
  program := a.program.rootOnly
  output := fun D => ⟨fun s v =>
    (a.output D).produce s { v with node := rootOnlyNode v.node }⟩

/-- In a world with visible internal node labels, the filtered observation identifies the
designated root. Injectivity ensures every other node has an empty observation. -/
theorem rootOnlyNode_look (w : GraphAgentInstance) (p : GraphAgentProgram)
    (adv : (graphAgentSystem w p).Adv) (c : Fin p.agents → Fin w.n × p.Mem w.D)
    (i : Fin p.agents) (r : Fin w.n) (hvisible : w.labelsVisible = true)
    (hr : w.nodeLabel r = 0) :
    rootOnlyNode ((graphAgentSystem w p).look adv c i).node =
      if (c i).1 = r then some 0 else none := by
  have hlabel : w.nodeLabel (c i).1 = 0 ↔ (c i).1 = r :=
    ⟨fun h => w.nodeLabel.injective (h.trans hr.symm), fun h => h.symm ▸ hr⟩
  change rootOnlyNode (if w.labelsVisible then some (w.nodeLabel (c i).1) else none) = _
  simp [hvisible, rootOnlyNode, hlabel]

/-- Compute receives the mark at the root and an empty node field everywhere else. -/
theorem GraphAgentProgram.rootOnly_compute_look (p : GraphAgentProgram) (w : GraphAgentInstance)
    (adv : (graphAgentSystem w p).Adv) (c : Fin p.agents → Fin w.n × p.Mem w.D)
    (i : Fin p.agents) (s : Fin p.states) (r : Fin w.n)
    (hvisible : w.labelsVisible = true) (hr : w.nodeLabel r = 0) :
    p.rootOnly.compute w.D s ((graphAgentSystem w p).look adv c i) =
      p.compute w.D s
        { (graphAgentSystem w p).look adv c i with node := if (c i).1 = r then some 0 else none } := by
  simp only [GraphAgentProgram.rootOnly, rootOnlyNode_look w p adv c i r hvisible hr]

/-- Output receives the same local root observation as Compute. -/
theorem GraphAgentAlgorithm.rootOnly_output_look (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (adv : (graphAgentSystem w a.program).Adv)
    (c : Fin a.program.agents → Fin w.n × a.program.Mem w.D)
    (i : Fin a.program.agents) (s : Fin a.program.states) (r : Fin w.n)
    (hvisible : w.labelsVisible = true) (hr : w.nodeLabel r = 0) :
    (a.rootOnly.output w.D).produce s ((graphAgentSystem w a.program).look adv c i) =
      (a.output w.D).produce s
        { (graphAgentSystem w a.program).look adv c i with
          node := if (c i).1 = r then some 0 else none } := by
  simp only [GraphAgentAlgorithm.rootOnly, rootOnlyNode_look w a.program adv c i r hvisible hr]

namespace Compose

noncomputable section

/-- Add the root constraint to admission and evaluate executions with the root-only view. -/
def Readings.rootOnly (R : Readings) (rootOk : GraphAgentInstance → Prop) : Readings :=
  { R with
    instanceOk := fun w => R.instanceOk w ∧ rootOk w
    task := fun a w => R.task a.rootOnly w
    bits := fun w p => R.bits w p.rootOnly
    time := fun a w => R.time a.rootOnly w
    timeBounded := fun a w => R.timeBounded a.rootOnly w }

/-- Compose a root-marked model with arbitrary positive agent labels. The node labels
are available to the engine so that it can present the root mark to each agent. -/
def composeArbitraryRooted (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (rootOk : GraphAgentInstance → Prop) : Model :=
  let X := { X with nodeIds := Assumptions.Model.NodeIds.Labelled.meaning }
  let R := { X.readings axes goal epochs with instanceOk := X.arbitraryInstanceOk axes }
  { modelOf axes goal (R.rootOnly rootOk) with
    labelSpace := GraphAgentsArbitraryLabels.labelSpace
    minLabel := GraphAgentsArbitraryLabels.minLabel
    startDistance := GraphAgentsArbitraryLabels.startDistance }

end

end Compose
end MobilityMatters.Assemble.GraphAgents
