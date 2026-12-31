module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Clocked
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Sight
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2.Boundary
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2.Label
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2.Scout
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2.Decode
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2.Anchor
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2.Finish
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2.Support
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2.Injectivity

@[expose] public section

/-!
# UCF opaque lights FSYNC, CV phase (hub task #1886 split): Phase2

Stub. Phase 2 ([Sharma2016Complete] FSYNC rounds 2.1-2.4, pp. 339-342, safe apex p. 332): every robot a corner (ConvexIndependent).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- Assemble the five-round phase from its opaque-view rules and the two final
geometry results. The extra round labels the initially uncoloured configuration.
The scouts and anchors use parabolas in place of the arcs in Sharma et al. (2016),
pp. 339–342. This combines the subtask contracts for the OnBoundary-to-Done phase. -/
theorem phase2_exists : ∃ A : ClockedAlgo, A.Correct OnBoundary Done := by
  obtain ⟨label, hlabel⟩ := phase2_label
  obtain ⟨scout, hscout⟩ := phase2_scout
  obtain ⟨decode, hdecode⟩ := phase2_decode
  obtain ⟨align, halign⟩ := phase2_align decode hdecode
  obtain ⟨anchor, hanchor⟩ := phase2_anchor
  obtain ⟨finish, hfinish⟩ := phase2_finish
  let step : ℕ → CView 4 → P × Fin 4
    | 0 => label
    | 1 => scout
    | 2 => align
    | 3 => anchor
    | _ => finish
  have hreal (t : ℕ) (ht : t < 5) : Phase2Realizes t (step t) := by
    interval_cases t
    · exact hlabel
    · exact hscout
    · exact halign
    · exact hanchor
    · exact hfinish
  let A : ClockedAlgo := ⟨4, 5, 0, step⟩
  refine ⟨A, ?_⟩
  intro k r hinit hboundary
  let p : Fin k → P := fun i => (r.conf 0 i).1
  obtain ⟨D⟩ := phase2_layout p hboundary
  have hconf (t : ℕ) (ht : t ≤ 5) : r.conf t = D.state t := by
    induction t with
    | zero =>
      funext i
      change r.conf 0 i = (p i, (0 : Fin 4))
      exact Prod.ext rfl (hinit i)
    | succ t ih =>
      have hlt : t < 5 := Nat.lt_of_succ_le ht
      funext i
      rw [r.follows t hlt i, ih (Nat.le_of_lt hlt)]
      exact hreal t hlt D (r.frames t i) i
  change Done k (fun i => (r.conf 5 i).1)
  rw [hconf 5 le_rfl]
  exact ⟨phase2_injective D, phase2_strict D⟩

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
