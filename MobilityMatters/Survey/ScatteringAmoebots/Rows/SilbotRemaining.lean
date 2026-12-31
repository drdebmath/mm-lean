module

public import MobilityMatters.Formalization.Bound.ScatteringAmoebots.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.Basic
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformCertificate

@[expose] public section

/-!
# Scattering amoebots, `silbot`: the impossibility rows are refuted over `model_silbot`

Hub task 948. Variant `silbot`, model `Models.model_silbot` (the SILBOT engine of hub task 145:
committed expansion, stale views, fixed per-particle orientations, one-hop view, fair
adversarial activation). Both rows are
`QuestionOnT model_silbot (fun _ => True) (Bound.exact 3) .finite .finite .finite`: no
program scatters every admitted start of three contracted particles in every admitted run.

The certificate of hub task #3147 (`uniformCandidate_solves`) shows that the uniform candidate
`SilbotUniformGeometry.program` (#2017) scatters every admitted world of three particles in
every admitted run. So the class is met by one program and both rows are false over the model.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Scattering] Thm 4, PDF p. 5 (any-start reading, coordinator caveat of 25 Nov 2026) | `refuted_obligation_lb_Navarra2025Scattering_silbot_0` : `¬ obligation_lb_Navarra2025Scattering_silbot_0_at_model` | REFUTED IN THE MODEL (witness `SilbotUniformGeometry.program`) |
| survey: time "impossible" (same statement) | `refuted_obligation_optimal_time_silbot` : `¬ obligation_optimal_time_silbot_at_model` | REFUTED IN THE MODEL, same witness |
| the witness meets the rows' class | `uniformCandidate_claimTOn` | PROVED |
| non-vacuity: the stay program solves an admitted three-particle start | `three_question_met` (piece #1999) | PROVED |

**Model-fidelity finding, not a source error.** Thm 4's proof (p. 5) lets the adversary move the
middle particle back and forth; it covers responses that move away from or around the neighbour.
Under the model's fixed per-particle frames the candidate answers with uniform non-reversing
expansions, which the source's adversary does not defeat (lane-1 finding of 29 Nov 2026,
certificate #3147). The refutation is of the generated rows over `model_silbot`, not of the
paper's theorem in its own model.

Deviations relied on: none beyond those of the model's docstring.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-- **The uniform candidate meets the rows' class**: it is admitted on some three-particle
world and scatters every admitted three-particle world (certificate #3147). -/
theorem uniformCandidate_claimTOn :
    ClaimTOn model_silbot (fun _ => True) (Bound.exact 3) .finite .finite .finite := by
  let p : Fin 3 → Matter.Node := ![(0,0), (5,0), (10,0)]
  have hp : ∀ i j, i ≠ j → p i ≠ p j := by decide
  refine ⟨SilbotUniformGeometry.program, 0,
    ⟨⟨Easy.trioWorld p, ⟨Easy.trio_admits p hp _, rfl⟩, trivial⟩, trivial, trivial, trivial,
      fun w hw => uniformCandidate_solves w hw.1.2 hw.1.1⟩⟩

/-- **Row `obligation_lb_Navarra2025Scattering_silbot_0` is refuted** over `model_silbot`. -/
theorem refuted_obligation_lb_Navarra2025Scattering_silbot_0 :
    ¬ Claims.scattering_amoebots.obligation_lb_Navarra2025Scattering_silbot_0_at_model :=
  fun h => h uniformCandidate_claimTOn

/-- **Row `obligation_optimal_time_silbot` is refuted** over `model_silbot` (the same statement). -/
theorem refuted_obligation_optimal_time_silbot :
    ¬ Claims.scattering_amoebots.obligation_optimal_time_silbot_at_model :=
  fun h => h uniformCandidate_claimTOn

/-- The class of the rows is met (non-vacuity), piece #1999. -/
theorem three_question_met : QuestionOnT.Met model_silbot (fun _ => True) (Bound.exact 3) :=
  three_met

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining
