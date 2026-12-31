module

public import MobilityMatters.Survey.Gathering.ThreeColourNative
public import MobilityMatters.Survey.Gathering.ThreeColourReachability
public import MobilityMatters.Variants.Gathering.ThreeColourMixed
public import MobilityMatters.Variants.Gathering.ThreeColourHomogeneous

@[expose] public section

/-!
# A global solving witness for the full-light SSYNC model

The three-colour program is used only to certify that the model has a solver
from every admitted start.  This does not prove the survey's optimal two-colour
upper bound, nor does the unbounded convergence proof assert a time bound.
-/

namespace MobilityMatters.Survey.Gathering.ThreeColourSolves

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.ThreeColourNative
open MobilityMatters.Survey.Gathering.ThreeColourReachability
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Variants.Gathering.ThreeColourPhases
open MobilityMatters.Variants.Gathering.ThreeColourMixed
open MobilityMatters.Variants.Gathering.ThreeColourHomogeneous

theorem fair_tail {σ : RoundSchedule (Fin 3)} (h : σ.Fair) (T : ℕ) :
    RoundSchedule.Fair (fun t => σ (T + t)) := by
  intro i t
  obtain ⟨u, hu, hi⟩ := h i (T + t)
  refine ⟨u - T, by omega, ?_⟩
  simpa only [Nat.add_sub_of_le (by omega : T ≤ u)] using hi

/-- A fair SSYNC execution of the branch table gathers from every all-A start. -/
theorem global_gathers (cfg : ℕ → Config) (σ : RoundSchedule (Fin 3))
    (τ : ℕ → Fin 3 → ℝ) (hss : IsSSync σ)
    (h0 : ∀ i, (cfg 0 i).2 = A)
    (hrec : ∀ t, cfg (t + 1) = globalStep (σ t) (τ t) (cfg t)) :
    ∃ T g, ∀ t ≥ T, ∀ i, (cfg t i).1 = g := by
  by_cases hex : ∃ t i, (cfg t i).2 = C
  · obtain ⟨T, i, hi⟩ := hex
    obtain ⟨g, hg⟩ := C_coherent cfg σ τ h0 hrec T
    have ht : ∀ t, cfg (T + (t + 1)) =
        globalStep (σ (T + t)) (τ (T + t)) (cfg (T + t)) := by
      intro t
      simpa only [Nat.add_assoc] using hrec (T + t)
    obtain ⟨D, hD⟩ := C_phase_gathers (fair_tail hss.2 T)
      (fun t => cfg (T + t)) g (fun t => τ (T + t))
      (by simpa using (show ∃ j, (cfg T j).2 = C from ⟨i, hi⟩))
      (by simpa using hg) ht
    refine ⟨T + D, g, ?_⟩
    intro t ht' j
    have hh := (hD (t - T) (by omega) j).1
    simpa only [Nat.add_sub_of_le (by omega : T ≤ t)] using hh
  · have hnC : ∀ t i, (cfg t i).2 ≠ C := by simpa only [not_exists] using hex
    have hnomix : ¬ ∃ t, (∃ i, (cfg t i).2 = A) ∧ (∃ j, (cfg t j).2 = B) := by
      rintro ⟨T, hA, hB⟩
      have ht : ∀ t, cfg (T + (t + 1)) =
          globalStep (σ (T + t)) (τ (T + t)) (cfg (T + t)) := by
        intro t
        simpa only [Nat.add_assoc] using hrec (T + t)
      obtain ⟨t, i, hi⟩ := mixedAB_eventually_C (fair_tail hss.2 T)
        (fun t => cfg (T + t)) (fun t => τ (T + t))
        (by simpa using hA) (by simpa using hB) ht
      exact hnC (T + t) i hi
    have hAB (t : ℕ) (i : Fin 3) : (cfg t i).2 = A ∨ (cfg t i).2 = B := by
      have hn := hnC t i
      generalize (cfg t i).2 = c at *
      fin_cases c <;> simp_all [A, B, C, colorA, colorB, colorC]
    have hhom : ∀ t, (∀ i, (cfg t i).2 = A) ∨ (∀ i, (cfg t i).2 = B) := by
      intro t
      by_cases ha : ∀ i, (cfg t i).2 = A
      · exact Or.inl ha
      · push Not at ha
        obtain ⟨i, hi⟩ := ha
        have hiB := (hAB t i).resolve_left hi
        refine Or.inr (fun j => ?_)
        rcases hAB t j with hj | hj
        · exact (hnomix ⟨t, ⟨j, hj⟩, ⟨i, hiB⟩⟩).elim
        · exact hj
    obtain ⟨T, hT⟩ := homogeneous_attains cfg σ τ hss.1 h0 hhom hrec
    let g := (cfg T 0).1
    have hstay : ∀ d i, (cfg (T + d) i).1 = g := by
      intro d
      induction d with
      | zero => simpa using (fun i => hT i 0)
      | succ d ih =>
          intro i
          rw [show T + (d + 1) = (T + d) + 1 by omega, hrec (T + d)]
          exact globalStep_at_point ih _ _ i
    refine ⟨T, g, ?_⟩
    intro t ht i
    simpa only [Nat.add_sub_of_le ht] using hstay (t - T) i

/-- Every native execution of the actual three-colour program gathers. -/
theorem native_gathers
    (e : Execution (planeAlgorithm.system axes_lights_ssync)
      (planeAlgorithm.algorithm axes_lights_ssync))
    (hss : SSExec e) (h0 : ∀ i, (e.conf 0 i).1.2 = A) :
    ∃ T g, ∀ t ≥ T, ∀ i, (e.conf t i).1.1 = g := by
  apply global_gathers (fun t i => (e.conf t i).1) e.sched
    (fun t => (e.adv t).travel) hss h0
  intro t
  rw [e.step_eq t]
  exact native_step _ _ _

/-- The same fixed program solves every admitted world, with arbitrary starts,
frames and non-rigid interruptions.  The time semantics is used only for the
unbounded gathering goal; no numerical running-time assertion is made. -/
theorem algorithm_solves (w : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).World)
    (hadmit : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).admits algorithm w) :
    (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Solves algorithm w := by
  refine ⟨hadmit, ?_⟩
  intro h e he0 hs _hf hfl
  have hn : NoFaults e := hfl
  have h0 : ∀ i, (e.conf 0 i).1.2 = A := by
    intro i
    rw [he0]
    rfl
  have hg := native_gathers (e.toExecution hn) hs h0
  exact hg

end MobilityMatters.Survey.Gathering.ThreeColourSolves
