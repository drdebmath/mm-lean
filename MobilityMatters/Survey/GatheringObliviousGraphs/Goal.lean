module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Gathering by oblivious robots on graphs: the goal

The survey's family `gathering-oblivious-graphs` ("Gathering by oblivious robots on graphs")
asks `k` anonymous, oblivious robots that stand on the **nodes** of a graph and take
**snapshots** of the whole graph (Look–Compute–Move) to end on one node and stay there.

The goal, as the papers state it ([Klasing2008Ring], §1: "all robots ... in the same node
... and remain there"; [Navarra2025Oblivious], §II; [DAngelo2016Gathering], §2): there is a
round from which on every robot is at the same node `x`, for good.

The goal is stated on the **positions** of an execution, `pos : ℕ → Fin k → V`, for any
type of nodes `V`, so that every network of the family can use it.  The model of a variant
is in `MobilityMatters/Survey/GatheringObliviousGraphs/Models.lean` (generated) and its
engine in `MobilityMatters/Assemble/ObliviousGraphGathering.lean`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs

variable {V : Type*} {k : ℕ}

/-- A configuration is **gathered**: every robot is at the same node. -/
def Gathered (c : Fin k → V) : Prop := ∀ i j, c i = c j

/-- **The goal of the family**: from some round on, every robot is at one node `x`, for
good. -/
def Gathers (pos : ℕ → Fin k → V) : Prop := ∃ T : ℕ, ∃ x : V, ∀ t, T ≤ t → ∀ j, pos t j = x

/-- A run that gathers is gathered at some round. -/
theorem Gathers.gathered {pos : ℕ → Fin k → V} (h : Gathers pos) : ∃ t, Gathered (pos t) := by
  obtain ⟨T, x, hT⟩ := h
  exact ⟨T, fun i j => by rw [hT T le_rfl i, hT T le_rfl j]⟩

/-- A run that is never gathered does not gather. -/
theorem not_gathers_of_forall {pos : ℕ → Fin k → V} (h : ∀ t, ¬ Gathered (pos t)) :
    ¬ Gathers pos := fun hg => by
  obtain ⟨t, ht⟩ := hg.gathered
  exact h t ht

end MobilityMatters.Survey.GatheringObliviousGraphs
