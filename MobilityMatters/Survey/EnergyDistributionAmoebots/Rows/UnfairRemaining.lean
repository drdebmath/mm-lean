module

public import MobilityMatters.Formalization.Bound.EnergyDistributionAmoebots.Unfair

@[expose] public section

/-!
# energy-distribution-amoebots / unfair: the two outstanding rows are refuted over the generated model

Hub task 939.  The rows `obligation_Daymude2021Energy_unfair_0` (Daymude2021Energy, Theorem 8,
time `O(n)`) and `obligation_Weber2023Energy_unfair_1` (Weber2023Energy, Theorem 4) are `ClaimT`
over `model_unfair`, with every team class `Bound.finite`.  Both are **false over the model**:
the family's input is `True` (`Assumptions/Goal/EnergyDistributionAmoebots.lean`), so the model
admits an instance with **no source** and action cost `1`.  On it the task
(`Specs.DistributesEnergy`) asks the total battery to drop by at least the cost at every
activation, with no harvest and with the particle acting infinitely often.  No natural number
does that, so no program solves the instance.

The papers are not refuted: their valid instances have at least one source.  The witness
`noSourceInstance` (one contracted particle, no source, cost 1) shows a model-fidelity gap in
the family input (it lacks `w.sources.Nonempty`); see the task note.
-/

namespace MobilityMatters.Survey.EnergyDistributionAmoebots.RowsUnfairRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.EnergyDistributionAmoebots.Models

/-- With no source and a positive cost, no run distributes energy when some particle exists. -/
theorem no_distribute {ι : Type*} [Fintype ι] (i₀ : ι) (sources : Set ι) (cost : ℕ)
    (energy harvest : ℕ → ι → ℕ) (acts : ℕ → ι → Prop) (hsrc : ∀ p, p ∉ sources)
    (hcost : 1 ≤ cost)
    (h : MobilityMatters.Specs.DistributesEnergy sources cost energy harvest acts) : False := by
  classical
  obtain ⟨-, hharv, hcons, hlive⟩ := h
  set E : ℕ → ℕ := fun t => ∑ p, energy t p with hE
  have hstep : ∀ t, E (t + 1) + (Finset.univ.filter (acts t)).card ≤ E t := by
    intro t
    have h0 : ∑ p, harvest t p = 0 := Finset.sum_eq_zero (fun p _ => hharv t p (hsrc p))
    have := hcons t
    rw [h0, add_zero] at this
    have hle : (Finset.univ.filter (acts t)).card ≤ cost * (Finset.univ.filter (acts t)).card :=
      Nat.le_mul_of_pos_left _ hcost
    exact le_trans (Nat.add_le_add_left hle _) this
  have hmono : ∀ t d, E (t + d) ≤ E t := by
    intro t d
    induction d with
    | zero => simp
    | succ d ih => have := hstep (t + d); rw [← add_assoc]; omega
  have hdec : ∀ m, ∃ t, E t + m ≤ E 0 := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht', hact⟩ := hlive i₀ t
      have hcard : 1 ≤ (Finset.univ.filter (acts t')).card :=
        Finset.card_pos.mpr ⟨i₀, by simp [hact]⟩
      have h1 := hstep t'
      have h2 := hmono t (t' - t)
      rw [Nat.add_sub_cancel' ht'] at h2
      exact ⟨t' + 1, by omega⟩
  obtain ⟨t, ht⟩ := hdec (E 0 + 1)
  omega

/-- The admitted instance with no source: one contracted particle at the origin, action cost 1. -/
def noSourceInstance : MatterInstance := { lineInstance 1 with sources := ∅, cost := 1 }

/-- Every algorithm `u` of `model_unfair` is admitted on `noSourceInstance`: the instance is a connected single-node shape, physically valid, and the family input (`True`) imposes nothing else. -/
theorem noSource_admits (u : model_unfair.Algo) : model_unfair.admits u noSourceInstance := by
  refine (Amoebot.assembleT_admits _ _ _ u _).2 ⟨⟨by decide, ?_, ?_⟩, trivial⟩
  · show Assumptions.Model.Shape.Holes.meaning.holds (lineInstance 1).occupied
    rw [lineInstance_occupied]; exact lineNodes_connected 1 le_rfl
  · exact lineInstance_physicallyValid 1

/-- No algorithm `u` solves `noSourceInstance` over `model_unfair`: unfolding the goal yields `Specs.DistributesEnergy` for the sourceless, cost-1 instance, which `no_distribute` shows to be impossible. -/
theorem noSource_not_solves (u : model_unfair.Algo) : ¬ model_unfair.Solves u noSourceInstance := by
  rintro ⟨⟨e, he⟩, hall⟩
  have htask := (hall e he).2.2
  dsimp only [Amoebot.Parts.readings, parts_unfair,
    MobilityMatters.Assemble.Matter.Assumptions.Goal.EnergyDistributionAmoebots.meaning,
    MobilityMatters.Survey.EnergyDistributionAmoebots.ExecGoal,
    MobilityMatters.Survey.EnergyDistributionAmoebots.Goal] at htask
  exact no_distribute (⟨0, by decide⟩ : Fin noSourceInstance.n) _ _ _ _ _
    (fun p h => by
      change p ∈ (∅ : Finset (Fin noSourceInstance.n)) at h; simp at h) (by decide) htask

/-- No claim with every admitted team holds over `model_unfair`, whatever the other bounds. -/
theorem not_claimT (c b t : Bound model_unfair.World) : ¬ ClaimT model_unfair .finite c b t := by
  rintro ⟨alg, C, -, -, -, -, hs⟩
  exact noSource_not_solves alg
    (hs noSourceInstance ((Covers_finite _ _ _ _).2 (noSource_admits alg)))

/-- Row `obligation_Daymude2021Energy_unfair_0` as generated until 25 Dec 2026, over every admitted instance: REFUTED over
`model_unfair` (witness `noSourceInstance`). The row is now read on `EnergySharing.model_energySharing`, where it is
proved (`EnergySharingTime.lean`, hub task 7088). -/
theorem obligation_Daymude2021Energy_unfair_0_refuted :
    ¬ ClaimT model_unfair .finite .finite .finite (.bigO fun w => model_unfair.size w) :=
  not_claimT _ _ _

/-- Row `obligation_Weber2023Energy_unfair_1`: REFUTED over `model_unfair` (witness `noSourceInstance`). -/
theorem obligation_Weber2023Energy_unfair_1_refuted : ¬ Claims.energy_distribution_amoebots.obligation_Weber2023Energy_unfair_1_at_model :=
  not_claimT _ _ _



end MobilityMatters.Survey.EnergyDistributionAmoebots.RowsUnfairRemaining
