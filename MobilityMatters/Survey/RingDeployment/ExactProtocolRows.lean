module

public import MobilityMatters.Survey.RingDeployment.ExactProtocol
public import MobilityMatters.Survey.RingDeployment.Models.Assumptions.Oriented

@[expose] public section

/-!
# Rows 1 and 3 of `ring-deployment/oriented`: the protocol of Theorem 2 and the colour optimality

[Flocchini2008Deployment] P. Flocchini, G. Prencipe, N. Santoro, *Self-deployment of mobile
sensors on a ring*, Theoret. Comput. Sci. 402 (2008) 67–80, Theorem 2 (p. 73) and the protocol
*Uniform Known* (§4.1, p. 74).

The witness is the rule `ExactProtocol.uniformKnown` (oblivious: one colour, one state), and
its correctness on every admitted instance, under every fair asynchronous schedule the model
admits, is `ExactProtocol.uniformKnown_solves` (`Survey/RingDeployment/ExactProtocol.lean`).

| source | Lean name | status |
|---|---|---|
| Theorem 2, p. 73: exact self-deployment on an oriented ring, `d` known, ASYNC, 0 colours, finite time, every team | `obligation_Flocchini2008Deployment_oriented_0` (`Claims.ring_deployment.obligation_Flocchini2008Deployment_oriented_0 model_oriented model_oriented_assumptions`) | PROVED |
| survey optimality: 0 colours are tight | `obligation_optimal_colours_oriented` (`Claims.ring_deployment.obligation_optimal_colours_oriented model_oriented model_oriented_assumptions`) | PROVED |

The colour bound `0` is the model's colour measure of an oblivious rule
(`assembleT_coloursAt_oblivious`), not a counting argument; the lower half of row 3 is the
trivial `0 ≤ c` (the same proof as `obligation_optimal_colours_oriented_lower_half_T` of
`Survey/RingDeployment/Proofs.lean`, restated here so as not to import a row proof file).  The
model measures no time: the bound `finite` of row 1 is the generated `Bound.finite`, and the
finiteness of the deployment itself is part of the goal (`Specs.DeploysUniformly`).
-/

namespace MobilityMatters.Survey.RingDeployment.ExactProtocolRows

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.RingDeploymentTeam
open MobilityMatters.Survey.RingDeployment.Models
open MobilityMatters.Survey.RingDeployment.ExactProtocol

/-- *Uniform Known* as an algorithm of the generated model. -/
noncomputable def uniformKnownAlgo : model_oriented.Algo :=
  ⟨uniformKnown, uniformKnown_admissible _⟩

/-- *Uniform Known* covers an instance, has `0` colours, and meets the goal on every covered
instance. -/
theorem uniformKnown_meets :
    MeetsOn model_oriented (Covers model_oriented .finite 0 uniformKnownAlgo)
      (Bound.atMost (fun _ => 0)) .finite .finite uniformKnownAlgo := by
  refine ⟨⟨⟨1, one_pos, 1, le_rfl, fun _ => 0⟩, (Covers_finite _ _ _ _).2
      ⟨⟨rfl, trivial⟩, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩⟩,
    fun w _ => (assembleT_coloursAt_oblivious axes_oriented goal_oriented rfl uniformKnownAlgo w).le,
    trivial, trivial, ?_⟩
  intro w hw
  exact ⟨⟨rfl, uniformKnown_solves w hw.1.2⟩, hw.1.2⟩

/-- **Row 1** ([Flocchini2008Deployment] Theorem 2), exactly as generated. -/
theorem obligation_Flocchini2008Deployment_oriented_0 :
    Claims.ring_deployment.obligation_Flocchini2008Deployment_oriented_0 model_oriented
      model_oriented_assumptions :=
  ⟨uniformKnownAlgo, 0, uniformKnown_meets⟩

/-- **Row 3** (the colours are tight at `0`), exactly as generated: the upper half is row 1,
the lower half is `0 ≤ c`. -/
theorem obligation_optimal_colours_oriented :
    Claims.ring_deployment.obligation_optimal_colours_oriented model_oriented
      model_oriented_assumptions :=
  ⟨obligation_Flocchini2008Deployment_oriented_0,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end MobilityMatters.Survey.RingDeployment.ExactProtocolRows
