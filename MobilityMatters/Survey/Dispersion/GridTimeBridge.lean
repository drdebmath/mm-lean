module

public import MobilityMatters.Theorems.GridDispersionTime
public import MobilityMatters.Survey.Dispersion.GridTimeModel
public import MobilityMatters.Papers.DispersionModel
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.Dispersion.ByzantineGrid
public import MobilityMatters.Formalization.Claims.Dispersion.CrashGrid
public import MobilityMatters.Formalization.Claims.Dispersion.CrashGridOriented
public import MobilityMatters.Formalization.Claims.Dispersion.Grid

@[expose] public section

/-!
# The square-grid dispersion time lower bound

The source TIME claim is proved in a movement-only relaxation allowing global
coordinates and arbitrary communication. All starts and all feasible positive
teams are included. The independent memory and local-algorithm upper bounds are
not claimed. Hard witnesses have unbounded admitted teams, not merely large grids
with one robot. An operational projection below relates the synchronous local
port-labelled paper model to the movement premise.
-/

namespace MobilityMatters.Survey.Dispersion.GridTime

open MobilityMatters.Formalization MobilityMatters.Graphs
open MobilityMatters.GridDispersionTime

/-- Pointwise corner lower bound for every successful relaxed trajectory,
not just for programs solving all grids. -/
theorem rooted_time_lower_bound (τ : Trajectory) (s k : ℕ)
    (hs : 0 < s) (hk : 0 < k) (hks : k ≤ s * s) (hk4 : 4 ≤ k)
    (hsolve : τ.Solves (rootedInst s k hs hk hks)) :
    Nat.sqrt k ≤ 2 * τ.time (rootedInst s k hs hk hks) := by
  let w := rootedInst s k hs hk hks
  apply sqrt_le_two_mul_time (τ.pos w) ?_ ?_ (Trajectory.time_spec hsolve) hk4
  · intro i
    have hstart := hsolve.1.1 i
    change τ.pos w 0 i = (⟨0, hs⟩, ⟨0, hs⟩) at hstart
    rw [hstart]
    exact ⟨rfl, rfl⟩
  · intro t i
    exact (hsolve.1.2 t i).imp Eq.symm id

/-- The hard square has both team and node count unbounded. -/
def hardWorld (N : ℕ) : GridInst :=
  rootedInst (max N 2) (max N 2 * max N 2) (by omega)
    (Nat.mul_pos (by omega) (by omega)) le_rfl

/-- A stronger form than the legacy `NeedsOmega`: every witness is admitted,
and both the team and the grid size grow. -/
theorem admitted_unbounded_team_lower_bound (asm : Assumptions) (τ : Trajectory)
    (hsolve : ∀ w, (trajectoryModel asm).admits τ w → (trajectoryModel asm).Solves τ w)
    (N : ℕ) :
    ∃ w, (trajectoryModel asm).admits τ w ∧
      N ≤ (trajectoryModel asm).size w ∧ N ≤ (trajectoryModel asm).team w ∧
      Nat.sqrt ((trajectoryModel asm).team w) ≤ 2 * (trajectoryModel asm).time τ w := by
  have hs : 2 ≤ max N 2 := le_max_right _ _
  have hN : N ≤ max N 2 := le_max_left _ _
  have hgrow : N ≤ max N 2 * max N 2 := by nlinarith
  refine ⟨hardWorld N, trivial, hgrow, hgrow, ?_⟩
  apply rooted_time_lower_bound τ (max N 2) (max N 2 * max N 2)
    (by omega) (Nat.mul_pos (by omega) (by omega)) le_rfl
  · nlinarith
  · exact hsolve (hardWorld N) trivial

/-- **The movement-relaxation time bound in the shape with the team from the instance**
(`NeedsOmegaTimeT`, growth clause: the witness has `N²` agents), for any assumptions. -/
theorem sourceMovement_time (asm : Assumptions) :
    NeedsOmegaTimeT (trajectoryModel asm) (fun w => Nat.sqrt ((trajectoryModel asm).team w)) := by
  intro τ hsolve
  refine ⟨2, by decide, ?_⟩
  intro N
  obtain ⟨w, hadm, _, hteam, hbound⟩ :=
    admitted_unbounded_team_lower_bound asm τ (fun w hw => hsolve w hw trivial) (N * N)
  exact ⟨w, hadm, trivial, Nat.le_sqrt.2 hteam, Or.inr (Nat.le_add_right_of_le hbound)⟩

/-- **The movement-relaxation time bound on the full squares** (`k = n`, the instance
predicate): `Ω(√n)` rounds.  The hard square `hardWorld N` has `s²` agents on `s²` nodes. -/
theorem sourceMovement_time_full (asm : Assumptions) :
    NeedsOmegaTimeT (trajectoryModel asm) (fun w => Nat.sqrt ((trajectoryModel asm).size w))
      (fun w => (trajectoryModel asm).team w = (trajectoryModel asm).size w) := by
  intro τ hsolve
  refine ⟨2, by decide, fun N => ?_⟩
  have hs : 2 ≤ max N 2 := le_max_right _ _
  have hN : N ≤ max N 2 := le_max_left _ _
  refine ⟨hardWorld N, trivial, rfl, ?_, Or.inr ?_⟩
  · change N ≤ Nat.sqrt (max N 2 * max N 2)
    rw [Nat.sqrt_eq]
    exact hN
  · have hb := rooted_time_lower_bound τ (max N 2) (max N 2 * max N 2)
      (by omega) (Nat.mul_pos (by omega) (by omega)) le_rfl (by nlinarith)
      (hsolve (hardWorld N) trivial rfl)
    exact Nat.le_add_right_of_le hb

/-- The exact survey TIME obligation over the stronger-capability square-grid
movement relaxation. This is not an endpoint over the generated `model_grid`. -/
theorem obligation_lb_Kshemkalyani2020Grids_grid_0_sourceMovement :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_0
      (trajectoryModel Claims.dispersion.assumptions_grid) rfl :=
  sourceMovement_time _

/-- The TIME obligation of `crash-grid` over the movement relaxation, in its crash-free runs
(a crash-tolerant algorithm meets the goal when the adversary crashes no agent; the
precondition of the source is the locality bound, "any algorithm"). -/
theorem obligation_lb_Kshemkalyani2020Grids_crash_grid_0_sourceMovement :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_crash_grid_0
      (trajectoryModel Claims.dispersion.assumptions_crash_grid) rfl :=
  sourceMovement_time _

/-- The TIME obligation of `crash-grid-oriented` over the movement relaxation (global
coordinates grant the compass), in its crash-free runs. -/
theorem obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0_sourceMovement :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0
      (trajectoryModel Claims.dispersion.assumptions_crash_grid_oriented) rfl :=
  sourceMovement_time _

/-- The TIME obligation of `byzantine-grid` (`Ω(√n)` for `k = n`, the instance predicate) over
the movement relaxation, in the runs in which the adversary corrupts no agent. -/
theorem obligation_lb_Kshemkalyani2020Grids_byzantine_grid_0_sourceMovement :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_byzantine_grid_0
      (trajectoryModel Claims.dispersion.assumptions_byzantine_grid) rfl :=
  sourceMovement_time_full _

section PaperProjection
open MobilityMatters.Papers.DispersionModel

variable {s k : ℕ} {L Q : Type*}
  [DecidableEq (Fin s × Fin s)] [(gridGraph s s).LocallyFinite]

/-- Every synchronous round of the local port-labelled paper engine projects
to staying or traversing one actual grid edge. The clock is unchanged. -/
theorem paper_run_grid_step (A : Algo L Q) (P : PortLabelling (gridGraph s s))
    (lab : Fin k → L) (x : Fin k → Fin s × Fin s) (t : ℕ) (i : Fin k) :
    (run A P lab x t).pos i = (run A P lab x (t + 1)).pos i ∨
      (gridGraph s s).Adj ((run A P lab x t).pos i) ((run A P lab x (t + 1)).pos i) := by
  let c := run A P lab x t
  change c.pos i = (step A P c).pos i ∨ (gridGraph s s).Adj (c.pos i) ((step A P c).pos i)
  let out := A.act (c.st i) ((gridGraph s s).degree (c.pos i)) (c.entry i) (view c (c.pos i))
  change c.pos i = (move P (c.pos i) (c.entry i) out.2).1 ∨
    (gridGraph s s).Adj (c.pos i) (move P (c.pos i) (c.entry i) out.2).1
  cases h : out.2 with
  | none => exact Or.inl rfl
  | some p => exact Or.inr (P.adj (c.pos i) p)

/-- Source-model execution lower bound at every actual dispersed round.
It permits arbitrary states, identifiers, port labels and algorithms; hence no
memory accounting or local solver construction is needed for this TIME result. -/
theorem paper_grid_dispersed_round_lower_bound (A : Algo L Q)
    (P : PortLabelling (gridGraph s s)) (lab : Fin k → L) (hs : 0 < s)
    (hk : 4 ≤ k) (T : ℕ)
    (hdisp : Dispersed (run A P lab (fun _ => (⟨0, hs⟩, ⟨0, hs⟩)) T)) :
    Nat.sqrt k ≤ 2 * T := by
  apply sqrt_le_two_mul_time
    (fun t i => (run A P lab (fun _ => (⟨0, hs⟩, ⟨0, hs⟩)) t).pos i) ?_ ?_ hdisp hk
  · exact fun _ => ⟨rfl, rfl⟩
  · exact paper_run_grid_step A P lab _

/-- A deadline for reaching dispersion preserves the same numerical lower bound.
No termination or post-dispersion permanence is assumed by this reduction. -/
theorem paper_grid_deadline_lower_bound (A : Algo L Q)
    (P : PortLabelling (gridGraph s s)) (lab : Fin k → L) (hs : 0 < s)
    (hk : 4 ≤ k) (T : ℕ)
    (hdeadline : ∃ t ≤ T, Dispersed (run A P lab (fun _ => (⟨0, hs⟩, ⟨0, hs⟩)) t)) :
    Nat.sqrt k ≤ 2 * T := by
  obtain ⟨t, ht, hdisp⟩ := hdeadline
  have hbound := paper_grid_dispersed_round_lower_bound A P lab hs hk t hdisp
  omega

end PaperProjection

#print axioms obligation_lb_Kshemkalyani2020Grids_grid_0_sourceMovement
#print axioms obligation_lb_Kshemkalyani2020Grids_crash_grid_0_sourceMovement
#print axioms obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0_sourceMovement
#print axioms obligation_lb_Kshemkalyani2020Grids_byzantine_grid_0_sourceMovement
#print axioms admitted_unbounded_team_lower_bound
#print axioms trajectoryModel_nonvacuous
#print axioms paper_grid_deadline_lower_bound
end MobilityMatters.Survey.Dispersion.GridTime
