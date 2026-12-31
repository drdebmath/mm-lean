module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-! Axis-independent idle program and algorithm, shared by assumption-based proofs
and the legacy reference engine. Names and definitions are preserved verbatim. -/
namespace MobilityMatters.Assemble.GraphAgents

/-- The program that **does nothing**: every agent stays where it is and never
changes its memory.  It is the algorithm that does not meet the goal of the
families, since the agents never leave the node they start on. -/
def idleProgram (k : ℕ) (hk : 1 ≤ k) : GraphAgentProgram where
  agents := k
  hagents := hk
  states := 1
  hstates := by decide
  dataStates := 1
  hdata := by decide
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ _ snap => (0, snap.own, .stay)


/-- The **idle algorithm**: the program that does nothing, with an output channel
that produces nothing. -/
def idleAlgorithm (k : ℕ) (hk : 1 ≤ k) : GraphAgentAlgorithm where
  program := idleProgram k hk
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩


/-- The idle program ignores every other agent's memory. -/
theorem idleProgram_silent (k : ℕ) (hk : 1 ≤ k) : (idleProgram k hk).Silent := by
  intro D s snap
  rfl

end MobilityMatters.Assemble.GraphAgents
