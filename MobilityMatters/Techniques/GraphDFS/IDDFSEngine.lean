module

public import MobilityMatters.Techniques.GraphDFS.IDDFSRun

@[expose] public section

/-!
# The ID-DFS walker in the engine: port connectivity and the move of a decoded action

Two engine-level facts of `Survey/Dispersion/IDDFSEngine.lean`, moved verbatim (same namespace,
same names) on 18 Dec 2026 (hub task 4674, technique layer) because more than one family uses
them (dispersion, mis-agents):

* `padj_of_connected`: a connected underlying graph of an instance is connected through the
  ports (`UniformRotor.PAdj`);
* `moveTo_toAct`: the engine's move on the decoded action `toAct w.D a` is the node `mv G v a` of
  the abstract run `IDDFS.IRun`.

They read only the instance (`GraphAgentInstance`), not the parts of a model.
-/

namespace MobilityMatters.Survey.Dispersion.IDDFSEngine

open Classical MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.IDDFS
open MobilityMatters.Survey.Dispersion.CoverDFS (toAct arrN)
open MobilityMatters.Survey.Dispersion.UniformRotor (moveTo)

variable {w : GraphAgentInstance}

/-- A connected underlying graph is connected through the ports. -/
theorem padj_of_connected (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (UniformRotor.PAdj w.G) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, rfl⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, rfl⟩ ih

/-- Moving by the engine's `moveTo` on the decoded action `toAct w.D a` goes to the node `mv G v a`
of the abstract run. Used in `toIRun` for the field `hstep`. -/
theorem moveTo_toAct (G : PortGraph (Fin w.n) w.D) (v : Fin w.n) (a : AgentAct ℕ) :
    moveTo G v (toAct w.D a) = mv G v a := by
  cases a with
  | stay => rfl
  | terminate => rfl
  | leave q =>
    simp only [toAct, mv, nb]
    split <;> rfl

end MobilityMatters.Survey.Dispersion.IDDFSEngine
