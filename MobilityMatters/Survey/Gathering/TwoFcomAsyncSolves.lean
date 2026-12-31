module

public import MobilityMatters.Survey.Gathering.TwoRobotNormalised
public import MobilityMatters.Survey.Gathering.TwoRobotMirror
public import MobilityMatters.Survey.Gathering.FstaFixedUnit
public import MobilityMatters.Survey.Gathering.FstaDeltaKnown
public import MobilityMatters.Survey.Gathering.TwoFcomSolves
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFcom

@[expose] public section

/-!
# Algorithm 3 of Flocchini et al. in the generated ASYNC FCOM models (`two-fcom`, `two-fcom-rigid`)

Source: Flocchini2016Constant, Algorithm 3 and Theorem 16 (PDF pp. 12--13): two robots with an
external light (FCOM) of three colours rendezvous under every **fair** activation schedule, with
non-rigid moves, no unit or axis agreement, from any start.

**Superseded on 11 Nov 2026.**  The ASYNC runs of the plane assembler are now **event runs**
(separate Look, Compute and Move events, stale snapshots, robots seen while moving:
`Assemble/PlaneEventModel.lean`).  The convergence proof of Theorem 16
(`TwoFcomConvergence.rendezvous_gathers`) is a **round** proof (a per-round measure under a fair
round schedule), so it does not prove the rows under the event semantics; and for non-rigid
FCOM the source needs `δ` known (an open sub-decision of the migration).  Rows 40, 42, 43, 44
are therefore **STATED ONLY**.

What is kept, under the name `…_ssync`, is the old theorem **for the atomic-round reading of
ASYNC** (`PlaneAxes.atomic`: the fair round runs of the assembler before 11 Nov 2026):

| old row proof | kept as | over |
|---|---|---|
| Algorithm 3, ASYNC non-rigid | `fcomAsync`, `algorithm`, `algorithm_solves_ssync` | `{
    axes_two_fcom with atomicAsync := true }` |
| Algorithm 3, ASYNC rigid | `fcomRigid`, `algorithmRigid`, `algorithmRigid_solves_ssync` | `{
    axes_two_fcom_rigid with atomicAsync := true }` |
| row 40 | `obligation_Flocchini2016Constant_two_fcom_0_ssync` | `assembleT { axes_two_fcom with
    atomicAsync := true }` |
| row 43 | `obligation_Flocchini2016Constant_two_fcom_rigid_0_ssync` | `assembleT {
    axes_two_fcom_rigid with atomicAsync := true }` |
| row 44 | `obligation_Masuzawa2026Disorientation_two_fcom_rigid_1_ssync` | `assembleT {
    axes_two_fcom_rigid with atomicAsync := true }` |

Row 42 (exactly three colours) combined row 40 with the lower bound of row 41; it is not
restated.  **11 Nov 2026, unit of distance** (`proof/plane-unit-distance-fix.md`): the models now
read the sources' unit (`two-fcom`: `known`, δ known; `two-fcom-rigid`: `fixed`, each robot its
own unit), so rows 40, 43, 44 are no longer false as generated (they need the sources' ASYNC
algorithms at the event level: Algorithm 5, and Masuzawa's six colours); the lower bounds of
rows 41 and 45 lost their proof (the normalised adversary rescales) and are STATED ONLY.
-/

namespace MobilityMatters.Survey.Gathering.TwoFcomAsyncSolves

open Classical MobilityMatters
open MobilityMatters.Common hiding step
open MobilityMatters.Plane hiding other
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.TwoFcomNative
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous
open MobilityMatters.Assemble.Plane.Compose (compose composeT solves_iff_runs
  composeT_claim_exact_of_solver)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf_access)

/-! ## ASYNC, non-rigid (`two-fcom`) -/

/-- Algorithm 3 as a program of the ASYNC non-rigid axes: the program type reads the memory and
the multiplicity axes only, which are those of `axes_two_fcom_ssync`. -/
noncomputable def fcomAsync : PlaneAlgo { axes_two_fcom with atomicAsync := true } 2 :=
  ⟨fcomAlgorithm.c, fcomAlgorithm.init, fcomAlgorithm.initLight, fcomAlgorithm.compute,
    fcomAlgorithm.keep, fcomAlgorithm.halt⟩

/-- `fcomAsync` is admissible for the parts of the ASYNC non-rigid axes read with atomic rounds
(`atomicAsync := true`): it meets the light constraint of external lights, its output does not
depend on the internal state, and its team of two robots is allowed. Used to define `algorithm`. -/
theorem fcomAsync_admissible : (partsOf { axes_two_fcom with atomicAsync := true }
    goal_two_fcom).AlgoAdmissible { axes_two_fcom with atomicAsync := true } goal_two_fcom
    fcomAsync := by
  refine ⟨lightConstraint_others_planeLightSystem _ _ _ _ _, ?_, ?_⟩
  · intro s s' v
    rfl
  · exact rfl

/-- One engine round of the ASYNC model is the analytical round `step 1` (the system is the one
of the SSYNC model). -/
theorem native_step_async (active : Set (Fin 2)) (adv : PlaneAdv 2)
    (cfg : Configuration (PlaneAlgo.system { axes_two_fcom with atomicAsync := true } fcomAsync)
      (planeState { axes_two_fcom with atomicAsync := true }.memory)) :
    (fun i => (Common.step (PlaneAlgo.system { axes_two_fcom with atomicAsync := true } fcomAsync)
      (PlaneAlgo.algorithm { axes_two_fcom with atomicAsync := true } fcomAsync) active
          adv cfg i).1) =
      step 1 active adv.travel (fun i => (cfg i).1) :=
  native_step active adv cfg

/-- Algorithm 3 as an algorithm of the fixed-team ASYNC model. -/
noncomputable def algorithm : (compose { axes_two_fcom with atomicAsync := true } goal_two_fcom
    (partsOf { axes_two_fcom with atomicAsync := true } goal_two_fcom)).Algo :=
  ⟨2, PlaneProgram.ofAlgo fcomAsync, (Compose.Parts.admissible_ofAlgo _ _ fcomAsync_admissible.1
      fcomAsync_admissible.2.1 fcomAsync_admissible.2.2)⟩

/-- **Algorithm 3 solves every instance of the ASYNC non-rigid model** (atomic-round reading of ASYNC only, superseded 11 Nov 2026): an
admitted run has a fair round schedule, which is all Theorem 16 uses. -/
theorem algorithm_solves_ssync (w : (compose { axes_two_fcom with atomicAsync := true }
    goal_two_fcom (partsOf { axes_two_fcom with atomicAsync := true } goal_two_fcom)).World)
    (hw : w.1.1 = 2) :
    (compose { axes_two_fcom with atomicAsync := true } goal_two_fcom (partsOf { axes_two_fcom with
        atomicAsync := true } goal_two_fcom)).Solves algorithm w := by
  have hev : ¬ ((partsOf { axes_two_fcom with atomicAsync := true } goal_two_fcom).readings
      { axes_two_fcom with atomicAsync := true } goal_two_fcom).events := fun h => by cases h.2
  refine (solves_iff_runs _ hev _ _).2 ⟨hw.symm, ?_⟩
  rintro h e ⟨_he0, hs, _hf, hfl⟩
  have hnf : NoFaults e := (Compose.Parts.none_holdsRun
    (partsOf { axes_two_fcom with atomicAsync := true } goal_two_fcom) e rfl).1 hfl
  have hfair : e.sched.Fair := hs.1
  let e' := e.toExecution hnf
  exact rendezvous_gathers (σ := e'.sched) hfair one_pos (fun t i => (e'.conf t i).1)
    (fun t => (e'.adv t).travel) (fun t => by rw [e'.step_eq t]; exact native_step_async _ _ _)

/-! ## ASYNC, rigid (`two-fcom-rigid`) -/

/-- Algorithm 3 as a program of the ASYNC rigid axes. -/
noncomputable def fcomRigid : PlaneAlgo { axes_two_fcom_rigid with atomicAsync := true } 2 :=
  ⟨fcomAlgorithm.c, fcomAlgorithm.init, fcomAlgorithm.initLight, fcomAlgorithm.compute,
    fcomAlgorithm.keep, fcomAlgorithm.halt⟩

/-- `fcomRigid` is admissible for the parts of the ASYNC rigid axes read with atomic rounds
(`atomicAsync := true`), for the same three reasons as `fcomAsync_admissible`. Used to define
`algorithmRigid`. -/
theorem fcomRigid_admissible : (partsOf { axes_two_fcom_rigid with atomicAsync := true }
    goal_two_fcom_rigid).AlgoAdmissible { axes_two_fcom_rigid with atomicAsync := true }
    goal_two_fcom_rigid fcomRigid := by
  refine ⟨lightConstraint_others_planeLightSystem _ _ _ _ _, ?_, ?_⟩
  · intro s s' v
    rfl
  · exact rfl

/-- One engine round under **rigid** moves is the analytical round with the full travel
`τ = 1`: a rigid move ends at the destination, and so does `stopPoint p D 1 1`. -/
theorem native_step_rigid (active : Set (Fin 2)) (adv : PlaneAdv 2)
    (cfg : Configuration (PlaneAlgo.system { axes_two_fcom_rigid with atomicAsync :=
        true } fcomRigid)
      (planeState { axes_two_fcom_rigid with atomicAsync := true }.memory)) :
    (fun i => (Common.step (PlaneAlgo.system { axes_two_fcom_rigid with atomicAsync :=
        true } fcomRigid)
      (PlaneAlgo.algorithm { axes_two_fcom_rigid with atomicAsync := true } fcomRigid) active
          adv cfg i).1) =
      step 1 active (fun _ => 1) (fun i => (cfg i).1) := by
  funext i
  by_cases hi : i ∈ active
  · simp only [Common.step, hi, ↓reduceIte, Variants.Gathering.TwoFcomRendezvous.step]
    rw [← native_rule adv (fun j => (cfg j).1) i]
    have hstop : ∀ p D : P, stopPoint p D 1 1 = D := fun p D => by
      simp [stopPoint]
    rw [hstop]
    rfl
  · simp only [Common.step, hi, ↓reduceIte, Variants.Gathering.TwoFcomRendezvous.step]

/-- Algorithm 3 as an algorithm of the fixed-team ASYNC rigid model. -/
noncomputable def algorithmRigid : (compose { axes_two_fcom_rigid with atomicAsync := true }
    goal_two_fcom_rigid (partsOf { axes_two_fcom_rigid with atomicAsync := true }
    goal_two_fcom_rigid)).Algo :=
  ⟨2, PlaneProgram.ofAlgo fcomRigid, (Compose.Parts.admissible_ofAlgo _ _ fcomRigid_admissible.1
      fcomRigid_admissible.2.1 fcomRigid_admissible.2.2)⟩

/-- **Algorithm 3 solves every instance of the ASYNC rigid model** under atomic rounds
(superseded 11 Nov 2026). -/
theorem algorithmRigid_solves_ssync (w : (compose { axes_two_fcom_rigid with atomicAsync := true }
    goal_two_fcom_rigid (partsOf { axes_two_fcom_rigid with atomicAsync := true }
    goal_two_fcom_rigid)).World)
    (hw : w.1.1 = 2) :
    (compose { axes_two_fcom_rigid with atomicAsync := true } goal_two_fcom_rigid (partsOf {
        axes_two_fcom_rigid with atomicAsync := true } goal_two_fcom_rigid)).Solves
        algorithmRigid w := by
  have hev : ¬ ((partsOf { axes_two_fcom_rigid with atomicAsync := true }
      goal_two_fcom_rigid).readings { axes_two_fcom_rigid with atomicAsync := true }
        goal_two_fcom_rigid).events := fun h => by cases h.2
  refine (solves_iff_runs _ hev _ _).2 ⟨hw.symm, ?_⟩
  rintro h e ⟨_he0, hs, _hf, hfl⟩
  have hnf : NoFaults e := (Compose.Parts.none_holdsRun
    (partsOf { axes_two_fcom_rigid with atomicAsync := true } goal_two_fcom_rigid) e rfl).1 hfl
  have hfair : e.sched.Fair := hs.1
  let e' := e.toExecution hnf
  exact rendezvous_gathers (σ := e'.sched) hfair one_pos (fun t i => (e'.conf t i).1)
    (fun _ _ => 1) (fun t => by rw [e'.step_eq t]; exact native_step_rigid _ _ _)

/-! ## The old row theorems, for the atomic-round reading of ASYNC (`…_ssync`) -/

/-- **Row 40, superseded 11 Nov 2026**: three external-light colours suffice in the ASYNC
non-rigid model **read with atomic rounds**.  Under the event semantics the row is STATED ONLY. -/
theorem obligation_Flocchini2016Constant_two_fcom_0_ssync :
    Claims.gathering.obligation_Flocchini2016Constant_two_fcom_0
      (composeT { axes_two_fcom with atomicAsync := true } goal_two_fcom (partsOf { axes_two_fcom
          with atomicAsync := true } goal_two_fcom) (memoryOf_access _))
          model_two_fcom_assumptions :=
  TeamClass.claimT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_claim_exact_of_solver _ _ algorithm 3 (le_of_eq rfl)
      ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial, trivial⟩, rfl⟩
      (fun w hw => algorithm_solves_ssync w hw.symm))

/-- Three colours, in the rigid ASYNC model read with atomic rounds, uniformly. -/
theorem rigid_claim_three_ssync :
    ClaimT (composeT { axes_two_fcom_rigid with atomicAsync := true } goal_two_fcom_rigid (partsOf
        { axes_two_fcom_rigid with atomicAsync := true } goal_two_fcom_rigid)
        (memoryOf_access _)) .finite
      (Bound.atMost (fun _ => 3)) .finite .finite :=
  TeamClass.claimT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_claim_exact_of_solver _ _ algorithmRigid 3 (le_of_eq rfl)
      ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial, trivial⟩, rfl⟩
      (fun w hw => algorithmRigid_solves_ssync w hw.symm))

/-- A claim with fewer colours is a claim with more. -/
theorem claimT_colours_mono {M : Model} {a b t : Bound M.World} {q r : ℕ} (hqr : q ≤ r)
    (h : ClaimT M a (Bound.atMost (fun _ => q)) b t) :
    ClaimT M a (Bound.atMost (fun _ => r)) b t := by
  obtain ⟨u, C, hin, hc, hb, ht, hs⟩ := h
  exact ⟨u, C, hin, fun w hw => (hc w hw).trans hqr, hb, ht, hs⟩

/-- **Row 43, superseded 11 Nov 2026** (atomic rounds; STATED ONLY under the event semantics). -/
theorem obligation_Flocchini2016Constant_two_fcom_rigid_0_ssync :
    Claims.gathering.obligation_Flocchini2016Constant_two_fcom_rigid_0
      (composeT { axes_two_fcom_rigid with atomicAsync := true } goal_two_fcom_rigid (partsOf {
          axes_two_fcom_rigid with atomicAsync := true } goal_two_fcom_rigid) (memoryOf_access _))
      model_two_fcom_rigid_assumptions :=
  claimT_colours_mono (by norm_num) rigid_claim_three_ssync

/-- **Row 44, superseded 11 Nov 2026** (atomic rounds; STATED ONLY under the event semantics). -/
theorem obligation_Masuzawa2026Disorientation_two_fcom_rigid_1_ssync :
    Claims.gathering.obligation_Masuzawa2026Disorientation_two_fcom_rigid_1
      (composeT { axes_two_fcom_rigid with atomicAsync := true } goal_two_fcom_rigid (partsOf {
          axes_two_fcom_rigid with atomicAsync := true } goal_two_fcom_rigid) (memoryOf_access _))
      model_two_fcom_rigid_assumptions :=
  claimT_colours_mono (by norm_num) rigid_claim_three_ssync

/-! ## The two-colour lower bounds (rows 41 and 45)

**11 Nov 2026 (`proof/plane-unit-distance-fix.md`)**: the generated models now carry the unit of
distance of the sources (`two-fcom`: `known`; `two-fcom-rigid`: `fixed`), in which the
normalised adversary of `TwoRobotNormalised` (a new scale at every *Look*) is not admitted.  The
two lower-bound theorems of this section were removed; rows 41 and 45 are STATED ONLY until
Theorem 1 of [Otaka2026TwoState] (point-symmetric frames, a common unit) is ported.  The round
solvers above do not read the frames, so they hold in the re-routed models read with atomic
rounds (`.atomic`). -/

end MobilityMatters.Survey.Gathering.TwoFcomAsyncSolves
