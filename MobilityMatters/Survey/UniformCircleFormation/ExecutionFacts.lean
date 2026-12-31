module

public import MobilityMatters.Survey.UniformCircleFormation.Geometry
public import MobilityMatters.Survey.PatternFormation.ExecutionFacts

@[expose] public section

/-! # The co-located regular-polygon obstruction over program/run types only.
Moved verbatim from UniformCircleFormation.Proofs with declaration names preserved. -/

namespace MobilityMatters.Survey.UniformCircleFormation.Proofs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane MobilityMatters.Specs
open MobilityMatters.Survey.UniformCircleFormation
open MobilityMatters.Survey.PatternFormation

/-- **On the FSYNC run with equal frames from a co-located start, no regular `k`-gon is
ever formed** (`k ≥ 2`), whatever the program, the memory, the frames axis, the
visibility, the multiplicity detection and the movement: the robots stay on one point
(`Scope.homeConf_uniform`). -/
theorem home_never_forms (axes : PlaneAxes) (ho : axes.opacity = .transparent) {k : ℕ}
    (hk : 2 ≤ k) (palg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes palg) (planeState axes.memory))
    (h0 : ∀ i j, c0 i = c0 j) :
    ¬ Survey.UniformCircleFormation.Goal
      (fun t i => ((Scope.homeExec axes palg c0).toRun.conf t i).1.1 : ℕ → Config k) := by
  intro h
  obtain ⟨T, hreg, -⟩ := (formsRegularPolygon_iff).1 h
  let i0 : Fin k := ⟨0, by omega⟩
  have hpos : (fun i => ((Scope.homeExec axes palg c0).toRun.conf T i).1.1 : Config k) =
      fun _ => ((Scope.homeConf axes palg c0 T) i0).1.1 := by
    funext i
    exact congrArg (fun x => x.1.1) (Scope.homeConf_uniform axes ho palg c0 h0 T i i0)
  rw [hpos] at hreg
  exact not_isRegularPolygon_const hk _ hreg


end MobilityMatters.Survey.UniformCircleFormation.Proofs
