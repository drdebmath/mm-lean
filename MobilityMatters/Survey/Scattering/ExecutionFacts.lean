module

public import MobilityMatters.Survey.PatternFormation.ExecutionFacts
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Scattering.Goal

@[expose] public section

/-! # The co-located-run obstruction, independent of the legacy assembler.
Moved verbatim from Scattering.Proofs with declaration names preserved. -/

namespace MobilityMatters.Survey.Scattering.Proofs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane MobilityMatters.Specs
open MobilityMatters.Survey.Scattering

variable {k : ℕ}

/-- **On the home run from a uniform start the robots never stand on distinct points**
(`k ≥ 2`), whatever the program, the memory, the frames axis, the visibility, the
multiplicity detection and the movement: the robots stay together for ever
(`Scope.homeConf_uniform`). -/
theorem home_not_injective (axes : PlaneAxes) (ho : axes.opacity = .transparent)
    (hk : 2 ≤ k) (palg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes palg) (planeState axes.memory))
    (h0 : ∀ i j, c0 i = c0 j) (t : ℕ) :
    ¬ Function.Injective (fun i =>
      ((Survey.PatternFormation.Scope.homeExec axes palg c0).toRun.conf t i).1.1 : Config k) := by
  intro hinj
  have h01 := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
    (congrArg (fun x => x.1.1)
      (Survey.PatternFormation.Scope.homeConf_uniform axes ho palg c0 h0 t ⟨0, by omega⟩
        ⟨1, by omega⟩))
  exact absurd (congrArg Fin.val h01) (by simp)

/-- **The home run from a uniform start does not scatter**, in either reading of the goal:
the plain one, and the connectivity-preserving one of radius `V ≥ 0` (all the robots on one
point see each other, so the start is connected, and the robots never scatter). -/
theorem home_not_scatteringHolds (axes : PlaneAxes) (ho : axes.opacity = .transparent)
    (hk : 2 ≤ k) (palg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes palg) (planeState axes.memory))
    (h0 : ∀ i j, c0 i = c0 j) (r : Option ℝ) (hr : ∀ V, r = some V → 0 ≤ V) :
    ¬ scatteringHolds r (fun t i =>
      ((Survey.PatternFormation.Scope.homeExec axes palg c0).toRun.conf t i).1.1 :
        ℕ → Config k) := by
  have hns : ¬ Scatters (fun t i =>
      ((Survey.PatternFormation.Scope.homeExec axes palg c0).toRun.conf t i).1.1 :
        ℕ → Config k) := by
    rintro ⟨T, hinj, -⟩
    exact home_not_injective axes ho hk palg c0 h0 T hinj
  cases r with
  | none => exact hns
  | some V =>
      intro h
      apply hns
      refine (h ?_).1
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      let f : Config k := fun i => (c0 i).1.1
      have hgt : Survey.Scattering.visibilityGraph V f = ⊤ := by
        apply Survey.Scattering.visibilityGraph_eq_top
        intro i j
        have hij : f i = f j := congrArg (fun x => x.1.1) (h0 i j)
        rw [hij, dist_self]
        exact hr V rfl
      show (Survey.Scattering.visibilityGraph V f).Connected
      rw [hgt]
      exact SimpleGraph.connected_top


end MobilityMatters.Survey.Scattering.Proofs
