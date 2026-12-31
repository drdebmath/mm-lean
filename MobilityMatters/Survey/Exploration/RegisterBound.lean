module

public import MobilityMatters.Assemble.GraphAgents.Compose

@[expose] public section

/-! A bound on the measured register holds through first coverage for perpetual
exploration, and for the whole execution in the stopping and returning variants. -/
namespace MobilityMatters.Survey.Exploration.RegisterBound

open MobilityMatters.Assemble.GraphAgents

/-- Bounded register memory bounds every register in the measured prefix.
This helper is stated over the parts; at a variant's composed parts its predicates
are definitionally equal to the legacy measured-register predicates. -/
theorem used_reg_code_bounded (axes : GraphAgentAxes) (parts : Compose.Parts)
    (w : GraphAgentInstance) (p : GraphAgentProgram)
    (h : parts.RegBoundedOn axes w p) :
    ∃ N : ℕ, ∀ r ∈ parts.usedRegs axes w p, regCode p.usesReg r < N := by
  obtain ⟨B, hB⟩ := h
  refine ⟨2 ^ B, ?_⟩
  intro r hr
  apply regCode_lt_of_regSize_le
  exact hB ⟨r, hr, rfl⟩

end MobilityMatters.Survey.Exploration.RegisterBound
