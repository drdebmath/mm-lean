module

public import MobilityMatters.Survey.Gathering.FcomSixAsyncReach
public import MobilityMatters.Survey.Gathering.TeamClass
public import MobilityMatters.Survey.Gathering.TwoRobotMirror

@[expose] public section

/-!
# Row 43 (`two-fcom-rigid`, ≤ 12 colours) under true ASYNC; non-vacuity of row 45

NS-FCOM-6-color of [Masuzawa2026Disorientation] (Algorithm 7, Theorem 10; `FcomSixAsync.program`)
meets the gathering goal in every admitted **event run** of the generated model
`model_two_fcom_rigid` (stale *Looks*, robots seen while they move, rigid moves, a unit of
distance fixed per robot, rotations and reflections free at every *Look*, FCOM with `Keep`):
`FcomSixAsync.gathers`.  So the generated claim of row 43 (at most 12 colours) holds with six
colours, and the lower bound of row 45 (`TwoRobotMirror`) is not vacuous.

The theorem with the bound `6` is also the generated claim of row 44
(`obligation_Masuzawa2026Disorientation_two_fcom_rigid_1`); it is stated here for the main
session (`six_colours_claim`).  Design: `proof/gathering-fcom-alg2.md`.
-/

namespace MobilityMatters.Survey.Gathering.FcomSixAsync

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- NS-FCOM-6-color as an algorithm of the fixed-team model of `two-fcom-rigid`. -/
noncomputable def algorithm : (Compose.compose axes_two_fcom_rigid goal_two_fcom_rigid
    parts_two_fcom_rigid).Algo :=
  ⟨2, PlaneProgram.ofAlgo program, (Compose.Parts.admissible_ofAlgo _ _ program_admissible.1
      program_admissible.2.1 program_admissible.2.2)⟩

/-- A crash set within the budget `0` is empty. -/
theorem crashed_empty {F : Set (Fin 2)} (h : AtMostFaulty 0 F) : F = ∅ := by
  have h0 : F.ncard = 0 := Nat.le_zero.1 h.2
  exact (Set.ncard_eq_zero h.1).1 h0

/-- **NS-FCOM-6-color gathers in every admitted event run** of the generated model. -/
theorem event_gathers {F : Multiset P} {k' : ℕ} (hk : k' = 2) (w : PlaneInstance k')
    (r : PlaneEventRun axes_two_fcom_rigid ((PlaneProgram.ofAlgo program).at F))
    (d : PlaneEventCrash r)
    (hadm : parts_two_fcom_rigid.eventAdmitted axes_two_fcom_rigid
      (PlaneInstance.initialConf axes_two_fcom_rigid ((PlaneProgram.ofAlgo program).at F) hk w) r d) :
    parts_two_fcom_rigid.goal.holdsEv parts_two_fcom_rigid.faults r.posAt d.crashed d.crashAt F :=
      by
  obtain ⟨h0, hfr, hb, hc, -⟩ := hadm
  have hcr : d.crashed = ∅ := crashed_empty hb
  have hF : ERun.Fair (r : Run) := fun i T =>
    hc i (by rw [hcr]; exact Set.notMem_empty i)
      (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  -- the fixed unit of distance
  have hu := PlaneUnit.withUnit.holds hfr
  change PlaneUnit.Holds .fixed _ at hu
  obtain ⟨s, hs⟩ := hu
  have hR : RunOk s (r : Run) := fun t i => hs t i
  have hpos : ∀ i, 0 < s i := fun i => hs 0 i ▸ ((r.adv 0).frames i).scale_pos
  have hg0 : gst (r : Run) 0 = ⟨fun i => (r.c₀ i).1.1, fun _ => cI, fun _ => .idle⟩ := by
    show (⟨fun i => (r.c₀ i).1.1, fun i => (r.c₀ i).1.2, fun _ => .idle⟩ : GS) = _
    congr 1
    funext i
    rw [h0]
    rfl
  obtain ⟨p, T, hp⟩ := gathers hpos (r : Run) hF hR hg0
  show gatheringHolds r.posAt
  exact ⟨T, p, fun t ht i => hp t ht i⟩

/-- **The algorithm solves every instance** of the fixed-team model, under true (event-level)
ASYNC. -/
theorem algorithm_solves (w : (Compose.compose axes_two_fcom_rigid goal_two_fcom_rigid
    parts_two_fcom_rigid).World)
    (hw : w.1.1 = 2) : (Compose.compose axes_two_fcom_rigid goal_two_fcom_rigid
        parts_two_fcom_rigid).Solves algorithm w := by
  refine ⟨hw.symm, ?_⟩
  rw [if_pos ⟨rfl, rfl⟩]
  intro h r d hadm
  exact event_gathers h w.1.2 r d hadm

/-- **Six colours, uniformly** (the generated claim of row 44, bound `6`). -/
theorem six_colours_claim :
    ClaimT model_two_fcom_rigid .finite (Bound.atMost (fun _ => 6)) .finite .finite :=
  TeamClass.claimT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (Compose.composeT_claim_exact_of_solver _ _ algorithm 6 (le_of_eq rfl)
      ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial, trivial⟩, rfl⟩
      (fun w hw => algorithm_solves w hw.symm))

/-- A claim with fewer colours is a claim with more. -/
theorem claimT_colours_mono' {M : Model} {a b t : Bound M.World} {q r : ℕ} (hqr : q ≤ r)
    (h : ClaimT M a (Bound.atMost (fun _ => q)) b t) :
    ClaimT M a (Bound.atMost (fun _ => r)) b t := by
  obtain ⟨u, C, hin, hc, hb, ht, hs⟩ := h
  exact ⟨u, C, hin, fun w hw => (hc w hw).trans hqr, hb, ht, hs⟩

/-- **Row 43** (`obligation_Flocchini2016Constant_two_fcom_rigid_0`): two FCOM robots with at most
12 colours rendezvous under true ASYNC with rigid moves, each robot with its own fixed unit of
distance — met with six colours by NS-FCOM-6-color. -/
theorem obligation_Flocchini2016Constant_two_fcom_rigid_0_discharged :
    Claims.gathering.obligation_Flocchini2016Constant_two_fcom_rigid_0 model_two_fcom_rigid
      model_two_fcom_rigid_assumptions :=
  claimT_colours_mono' (by norm_num) six_colours_claim

/-- **Row 44 in the same model** (`obligation_Masuzawa2026Disorientation_two_fcom_rigid_1`,
at most six colours): the source's own algorithm (not booked here). -/
theorem obligation_Masuzawa2026Disorientation_two_fcom_rigid_1_discharged :
    Claims.gathering.obligation_Masuzawa2026Disorientation_two_fcom_rigid_1 model_two_fcom_rigid
      model_two_fcom_rigid_assumptions :=
  six_colours_claim

/-- **The smaller values exist** in `two-fcom-rigid`: the one-colour idle program is admitted on a
start of two distinct points. -/
theorem small_admitted_fcom_rigid :
    ∃ (alg : (Compose.compose axes_two_fcom_rigid goal_two_fcom_rigid parts_two_fcom_rigid).Algo)
      (w : (Compose.compose axes_two_fcom_rigid goal_two_fcom_rigid parts_two_fcom_rigid).World),
      (Compose.compose axes_two_fcom_rigid goal_two_fcom_rigid parts_two_fcom_rigid).admits alg w ∧
        (Compose.compose axes_two_fcom_rigid goal_two_fcom_rigid
            parts_two_fcom_rigid).colours alg = 1 ∧
          Function.Injective w.1.2.start := by
  refine ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo _ 2),
      parts_two_fcom_rigid.admitsIdle axes_two_fcom_rigid goal_two_fcom_rigid rfl 2 rfl⟩,
    ⟨⟨2, TwoRobotNormalised.inst2⟩, ⟨rfl, trivial, trivial⟩⟩, rfl, rfl,
        TwoRobotNormalised.inst2_injective⟩

/-- **The lower bound of row 45 is not vacuous**: a uniform program with six colours meets the
goal on every instance under true ASYNC (row 43), and a uniform one-colour program covers a start
of two distinct points. -/
theorem two_fcom_rigid_nonvacuousT :
    ClaimT model_two_fcom_rigid .finite (Bound.atMost (fun _ => 6)) .finite .finite ∧
    ∃ (v : model_two_fcom_rigid.Algo) (w : model_two_fcom_rigid.World),
      Covers model_two_fcom_rigid .finite 0 v w ∧ model_two_fcom_rigid.coloursAt v w = 1 ∧
        Function.Injective w.1.2.start := by
  refine ⟨six_colours_claim, ?_⟩
  obtain ⟨alg, w, hw, hc, hinj⟩ := small_admitted_fcom_rigid
  obtain ⟨v, hv, hcv⟩ := TeamClass.assembleT_coloursAt_of_old _ _ alg w hw
  exact ⟨v, w, hv, hcv.trans hc, hinj⟩

/-- **Row 45 and its non-vacuity together**: no uniform program with at most two colours solves
every instance (`TwoRobotMirror`), while six colours do (row 43) and a one-colour program is
admitted on a start of two distinct points. -/
theorem row45_with_nonvacuity :
    Claims.gathering.obligation_lb_Otaka2026TwoState_two_fcom_rigid_0 model_two_fcom_rigid
      model_two_fcom_rigid_assumptions ∧
    (ClaimT model_two_fcom_rigid .finite (Bound.atMost (fun _ => 6)) .finite .finite ∧
    ∃ (v : model_two_fcom_rigid.Algo) (w : model_two_fcom_rigid.World),
      Covers model_two_fcom_rigid .finite 0 v w ∧ model_two_fcom_rigid.coloursAt v w = 1 ∧
        Function.Injective w.1.2.start) :=
  ⟨TwoRobotMirror.obligation_lb_Otaka2026TwoState_two_fcom_rigid_0_discharged,
    two_fcom_rigid_nonvacuousT⟩

end MobilityMatters.Survey.Gathering.FcomSixAsync
