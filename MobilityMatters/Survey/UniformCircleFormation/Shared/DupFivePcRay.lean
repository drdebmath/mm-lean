module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFivePcMono

@[expose] public section

/-!
# Uniform circle formation in ASYNC: critical points of a path depend only on the ray

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 and §5.1 (cautious move, critical points).
Cleanup of #6674: the proof shared by `AsyncFiveCrit` and `AsyncPreRegularCoverBi`.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 (critical points on the path of a robot depend only on the centre and its ray) | `ucf_dup_pc_ray` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The critical points on the path of a robot only depend on the centre and its ray. -/
theorem ucf_dup_pc_ray {S I C : Finset P} {d x a : P} {κ : ℝ} (hc : center S = center I)
    (hκ : 0 < κ) (hx : x - center I = κ • (a - center I)) (ha : a ≠ center I) :
    pathCritical S C d x = pathCritical I C d a := by
  unfold pathCritical
  dsimp only
  rw [hc]
  have hray : OnRay (center I) x = OnRay (center I) a := by
    funext q
    apply propext
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ * κ, by positivity, by rw [hx, smul_smul]⟩
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨τ / κ, by positivity, ?_⟩
      rw [hx, smul_smul, div_mul_cancel₀ _ hκ.ne']
  have himg : (fun q => center I + (dist q (center I) / dist x (center I)) • (x - center I)) =
      fun q => center I + (dist q (center I) / dist a (center I)) • (a - center I) := by
    funext q
    exact ucf_dup_scale_ray hκ hx ha
  rw [himg, hray]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
