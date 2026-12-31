module

public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Program
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase0
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase1
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2

@[expose] public section

/-!
# UCF opaque lights FSYNC (hub task #1884 split): the complete-visibility phase

Stub.  A team-free program of `model_opaque_lights_fsync`'s type, a round `C₀` and two colours
`d ≠ e` such that, whatever the program does on views whose own colour is `d` or `e` (the override
`g`), every admitted run with at least three robots from an injective start reaches by round `C₀`
a convex-independent injective configuration with every light `d`, and no light is `d` or `e`
before `C₀`.  Source: [Sharma2016Complete] (FSYNC, Theorem 4 p. 342), used by [Feletti2018Opaque]
sect. 3 p. 321.

**Proof (hub task #1886).**  `cv` is the clocked program `A.program` (`Solver/CV/Program.lean`)
of `A = Phase0 ++ (Phase1 ++ Phase2)` (`ClockedAlgo.append`, `Solver/CV/Clocked.lean`), with
`C₀ = A.T`, `d = A.d`, `e = A.e`.  `program_run` turns an admitted run into a clocked run of `A`
from the start, `append_correct` chains the phase specifications
`StartOk → Spread → OnBoundary → Done`.

| Source | Lean | Status |
|---|---|---|
| [Sharma2016Complete] Thm 4 (FSYNC CV in O(1) rounds) | `cv_exists` | PROVED (through the subtasks #1940-#1945: `append_correct`, `program_run`, the Sight lemmas, `phase0_exists`, `phase1_exists`, `phase2_exists`; all sorry-free) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models

theorem cv_exists :
    ∃ (cv : PlaneUniformProgram axes_opaque_lights_fsync) (C₀ : ℕ) (d e : Fin cv.c), d ≠ e ∧
      ∀ (g : Multiset P →
          planeView (axes_opaque_lights_fsync.multiplicity.level)
            (axes_opaque_lights_fsync.memory.access) cv.c 0 →
          planeState axes_opaque_lights_fsync.memory ×
            planeLight axes_opaque_lights_fsync.memory.access cv.c × P),
      ∀ (k : ℕ), 3 ≤ k → ∀ (w : PlaneInstance k), Function.Injective w.start →
      ∀ (e' : PlaneRun axes_opaque_lights_fsync
          ((PlaneUniformProgram.run
            ({ cv with
                compute := fun F v =>
                  if (show LightView Common.Multiplicity.none (Fin cv.c) 0 from v).ownLight = some d ∨
                      (show LightView Common.Multiplicity.none (Fin cv.c) 0 from v).ownLight = some e
                  then g F v else cv.compute F v } : PlaneUniformProgram axes_opaque_lights_fsync)
            k).at w.pattern)),
        Compose.Admitted (parts_opaque_lights_fsync.readings axes_opaque_lights_fsync
            goal_opaque_lights_fsync) _ rfl w e' →
        (∀ t < C₀, ∀ i, (e'.conf t i).1.2 ≠ d ∧ (e'.conf t i).1.2 ≠ e) ∧
        (∀ i, (e'.conf C₀ i).1.2 = d) ∧
        Function.Injective (fun i => (show P from (e'.conf C₀ i).1.1)) ∧
        ConvexIndependent ℝ (fun i => (show P from (e'.conf C₀ i).1.1)) := by
  obtain ⟨A0, h0⟩ := CV.phase0_exists
  obtain ⟨A1, h1⟩ := CV.phase1_exists
  obtain ⟨A2, h2⟩ := CV.phase2_exists
  have hA := CV.append_correct h0 (CV.append_correct h1 h2)
  refine ⟨(A0.append (A1.append A2)).program, (A0.append (A1.append A2)).T,
    (A0.append (A1.append A2)).d, (A0.append (A1.append A2)).e,
    CV.d_ne_e _, ?_⟩
  intro g k hk w hinj e' hadm
  obtain ⟨hb, hd, r, hr0, hrT⟩ := CV.program_run _ g k w e' hadm
  have hpos : (fun i => (r.conf 0 i).1) = w.start := funext fun i => by rw [hr0]
  have hcol : ∀ i, (r.conf 0 i).2 = (A0.append (A1.append A2)).init := fun i => by rw [hr0]
  have hpre : CV.StartOk k (fun i => (r.conf 0 i).1) := by rw [hpos]; exact ⟨hinj, hk⟩
  obtain ⟨hinj', hci⟩ := hA k r hcol hpre
  have hT : (fun i => (r.conf (A0.append (A1.append A2)).T i).1) =
      (fun i => (show P from (e'.conf (A0.append (A1.append A2)).T i).1.1)) := funext hrT
  rw [hT] at hinj' hci
  exact ⟨hb, hd, hinj', hci⟩

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver
