module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleRun

@[expose] public section

/-!
# Uniform circle formation in ASYNC: three robots

| Source | Lean statement |
| --- | --- |
| Three robots, Flocchini2017Uniform Theorem 5.4.1 | `triangle_solver` |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncTriangle

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

theorem triangle_solver : ∃ target : View .none → P, SolvesTeam 3 target := by
  obtain ⟨target, h⟩ := AsyncTriangleSpec.exists_triSpec
  exact ⟨target, AsyncTriangleRun.solvesTeam_of_triSpec h⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncTriangle
