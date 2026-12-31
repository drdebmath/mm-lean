module

public import MobilityMatters.Survey.Dispersion.CoverDFSBounds
public import MobilityMatters.Survey.Dispersion.UniformRotorRows

@[expose] public section

namespace MobilityMatters.Survey.Dispersion.CoverDFSRows

open Classical MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverDFSEngine

/-- Rooted dispersion: the generated O(k) time and O(log(k+Δ)) memory claim. -/
theorem obligation_Kshemkalyani2025Almost_rooted_2_cover :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_rooted_2 model_rooted
      model_rooted_assumptions := by
  have hcomm : axes_rooted.communication ≠ .none := by decide
  unfold Claims.dispersion.obligation_Kshemkalyani2025Almost_rooted_2
  rw [show model_rooted = composeTCounted axes_rooted familyGoal false
    (partsOf axes_rooted familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeU axes_rooted familyGoal false (partsOf axes_rooted familyGoal))
      .finite 0
      (coverAlg axes_rooted hcomm) w → (partsOf axes_rooted familyGoal).instanceOk axes_rooted w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨coverAlg axes_rooted hcomm, 0, ⟨GraphFacts.oneDispInst, ?_⟩, trivial, ?_,
    ⟨⟨48, fun w hw => ?_⟩, fun w hw => (cover_time axes_rooted hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)).2⟩, ?_⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_rooted rfl (Or.inl rfl)))
  · -- since 12 Nov 2026 the identifier is counted (`assembleTCounted`)
    refine ⟨261, fun w hw => ?_⟩
    show (composeTCounted axes_rooted familyGoal false (partsOf axes_rooted familyGoal)).bits
      (coverAlg axes_rooted hcomm) w ≤
      261 * Nat.log2 (w.team + w.D) + 261
    have := cover_bits axes_rooted hcomm rfl rfl rfl rfl rfl trivial (by decide) w (hadm w hw)
    have h2 := composeTCounted_bits_le axes_rooted familyGoal false (partsOf axes_rooted familyGoal)
      (coverAlg axes_rooted hcomm) w
    have h3 := clog_le_log2_add w.team w.D
    omega
  · have := (cover_time axes_rooted hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)).1
    show (composeU axes_rooted familyGoal false (partsOf axes_rooted familyGoal)).time
      (coverAlg axes_rooted hcomm) w ≤ 48 * w.team + 48
    omega
  · intro w hw
    exact cover_solves axes_rooted hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)

/-- Matching lower and upper bounds for the generated rooted time row. -/
theorem obligation_optimal_time_rooted_cover :
    Claims.dispersion.obligation_optimal_time_rooted model_rooted model_rooted_assumptions :=
  ⟨obligation_Kshemkalyani2025Almost_rooted_2_cover,
    UniformRotorRows.obligation_lb_Kshemkalyani2019Efficient_rooted_0_nonvacuous.1⟩

end MobilityMatters.Survey.Dispersion.CoverDFSRows
