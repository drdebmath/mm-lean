module

public import MobilityMatters.Assemble.GraphAgents.Compose

@[expose] public section

namespace MobilityMatters.Assemble.GraphAgents.Compose

variable (X : Parts) (axes : GraphAgentAxes)

/-- A zero-sized register is bounded over any set of admitted runs. -/
theorem Parts.regBoundedOn_of_regBits_zero (w : GraphAgentInstance) (p : GraphAgentProgram)
    (h : ∀ r, p.regBits r = 0) : X.RegBoundedOn axes w p := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r, -, rfl⟩
  exact (h r).le

/-- A program without a register uses zero measured register bits. -/
theorem Parts.registerBits_of_not_usesReg (w : GraphAgentInstance) (p : GraphAgentProgram)
    (h : p.usesReg = false := by rfl) : X.registerBits axes w p = 0 := by
  unfold Parts.registerBits
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨r, -, rfl⟩
  exact (p.regBits_of_not_usesReg h r).le

/-- Each reachable register is below the measured supremum when bounded. -/
theorem Parts.regBits_le_registerBits {w : GraphAgentInstance} {p : GraphAgentProgram}
    (hb : X.RegBoundedOn axes w p) {r : p.Reg}
    (hr : r ∈ X.usedRegs axes w p) : p.regBits r ≤ X.registerBits axes w p :=
  le_csSup hb ⟨r, hr, rfl⟩

end MobilityMatters.Assemble.GraphAgents.Compose

namespace MobilityMatters.Survey.Dispersion.UniformRotorUpper

open MobilityMatters.Formalization

/-- **A memory bound `O(log (k + Δ))` is a memory bound `O(k log (k + Δ))`** (the team is at least
one). -/
theorem bigO_log_le_team_log {M : Model} {S : M.World → Prop} {g : M.World → ℕ}
    (hteam : ∀ w, S w → 1 ≤ M.team w)
    (h : (Bound.bigO (fun w => Nat.log2 (M.team w + M.degree w))).holdsOn S g) :
    (Bound.bigO (fun w => M.team w * Nat.log2 (M.team w + M.degree w))).holdsOn S g := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun w hw => ?_⟩
  have h0 : g w ≤ C * Nat.log2 (M.team w + M.degree w) + C := hC w hw
  have h1 : Nat.log2 (M.team w + M.degree w) ≤ M.team w * Nat.log2 (M.team w + M.degree w) :=
    Nat.le_mul_of_pos_left _ (hteam w hw)
  have := Nat.mul_le_mul_left C h1
  show g w ≤ C * (M.team w * Nat.log2 (M.team w + M.degree w)) + C
  omega

end MobilityMatters.Survey.Dispersion.UniformRotorUpper
