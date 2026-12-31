module

public import MobilityMatters.Survey.Gathering.FcomAlg5Reach
public import MobilityMatters.Survey.Gathering.TeamClass
public import MobilityMatters.Survey.Gathering.TwoRobotNormalised
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFcom

@[expose] public section

/-!
# Row 40 (`two-fcom`, ≤ 3 colours) under true ASYNC with termination

Algorithm 5 of [Flocchini2016Constant] (`FcomAlg5.program`: three colours, `δ = 1` known, every
robot terminates when it sees `Come` at distance `0`) meets the gathering goal in every admitted
**event run** of the generated model `model_two_fcom` (stale *Looks*, robots seen while they move,
non-rigid moves with `δ = 1`, frames of the global unit with any rotation, reflection and origin
at every *Look*, a terminated robot has no further event, fairness for the robots that never
terminate): `event_gathers`.  Design: `proof/gathering-fcom-alg5.md`.
-/

namespace MobilityMatters.Survey.Gathering.FcomAlg5

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

/-- Algorithm 5 as an algorithm of the fixed-team model of `two-fcom`. -/
noncomputable def algorithm : (Compose.compose axes_two_fcom goal_two_fcom parts_two_fcom).Algo :=
  ⟨2, PlaneProgram.ofAlgo program, (Compose.Parts.admissible_ofAlgo _ _ program_admissible.1
      program_admissible.2.1 program_admissible.2.2)⟩

/-- A crash set within the budget `0` is empty. -/
theorem crashed_empty {F : Set (Fin 2)} (h : AtMostFaulty 0 F) : F = ∅ := by
  have h0 : F.ncard = 0 := Nat.le_zero.1 h.2
  exact (Set.ncard_eq_zero h.1).1 h0

/-! ## The line through the two starting points -/

/-- A unit vector. -/
noncomputable def e1 : P := EuclideanSpace.single 0 1

/-- The vector `e1` has norm `1`. Used in `norm_dirOf` for the case `u₀ = u₁`. -/
theorem norm_e1 : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.norm_single]

/-- The direction of the line through `u₀` and `u₁`. -/
noncomputable def dirOf (u₀ u₁ : P) : P := if u₀ = u₁ then e1 else (dist u₀ u₁)⁻¹ • (u₁ - u₀)

/-- For all points `u₀` and `u₁`, equal or not, the direction `dirOf u₀ u₁` has norm `1`. Used in
`u1_on_line`, and in `event_gathers` as the unit-direction field `he` of `RunOk`. -/
theorem norm_dirOf (u₀ u₁ : P) : ‖dirOf u₀ u₁‖ = 1 := by
  unfold dirOf
  split_ifs with h
  · exact norm_e1
  · have hd : 0 < dist u₀ u₁ := dist_pos.2 h
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, ← dist_eq_norm]
    rw [dist_comm u₁ u₀]; exact inv_mul_cancel₀ hd.ne'

/-- The base point `u₀` has coordinate `0` on the line through `u₀` with direction `e`, for every
vector `e` (no unit norm is needed). Used in `event_gathers` for the start of robot `0`. -/
theorem prj_self (u₀ e : P) : prj u₀ e u₀ = 0 := by simp [prj]

/-- For all points `u₀` and `u₁`, equal or not, `u₁` is the point of the line through `u₀` with
direction `dirOf u₀ u₁` at parameter `dist u₀ u₁`, and its coordinate `prj` on that line is also
`dist u₀ u₁`. Used in `event_gathers` for the start of robot `1`. -/
theorem u1_on_line (u₀ u₁ : P) :
    u₁ = Lp u₀ (dirOf u₀ u₁) (dist u₀ u₁) ∧ prj u₀ (dirOf u₀ u₁) u₁ = dist u₀ u₁ := by
  by_cases h : u₀ = u₁
  · subst h; simp [Lp, prj]
  · have hd : 0 < dist u₀ u₁ := dist_pos.2 h
    have hl : u₁ = Lp u₀ (dirOf u₀ u₁) (dist u₀ u₁) := by
      simp only [Lp, dirOf, if_neg h, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]; abel
    refine ⟨hl, ?_⟩
    have := prj_Lp (u₀ := u₀) (norm_dirOf u₀ u₁) (dist u₀ u₁)
    rw [← hl] at this; exact this

/-! ## Admitted event runs gather -/

/-- **Algorithm 5 gathers in every admitted event run** of the generated model. -/
theorem event_gathers {F : Multiset P} {k' : ℕ} (hk : k' = 2) (w : PlaneInstance k')
    (r : PlaneEventRun axes_two_fcom ((PlaneProgram.ofAlgo program).at F))
    (d : PlaneEventCrash r)
    (hadm : parts_two_fcom.eventAdmitted axes_two_fcom
      (PlaneInstance.initialConf axes_two_fcom ((PlaneProgram.ofAlgo program).at F) hk w) r d) :
    parts_two_fcom.goal.holdsEv parts_two_fcom.faults r.posAt d.crashed d.crashAt F := by
  obtain ⟨h0, hfr, hb, hc, hN⟩ := hadm
  have hcr : d.crashed = ∅ := crashed_empty hb
  set u₀ : P := (r.c₀ 0).1.1 with hu₀
  set u₁ : P := (r.c₀ 1).1.1 with hu₁
  set e : P := dirOf u₀ u₁ with he_def
  have he : ‖e‖ = 1 := norm_dirOf u₀ u₁
  have hunit := PlaneUnit.withUnit.holds hfr
  change PlaneUnit.Holds .known _ at hunit
  have hg0 : gst (r : Run) 0 = ⟨fun i => (r.c₀ i).1.1, fun _ => cS, fun _ => .idle,
      fun _ => False⟩ := by
    refine (gst_zero (r : Run)).trans ?_
    congr 1
    funext i
    rw [h0]
    rfl
  obtain ⟨hl1, hp1⟩ := u1_on_line u₀ u₁
  have hR : RunOk (r : Run) u₀ e :=
    { he := he
      noEv := fun i t ht t' ht' => hN i t ht t' ht'
      unit := fun t i => hunit t i
      line0 := by
        rw [hg0]
        refine ⟨fun i => ?_, fun i σ τ cf h => by simp at h, fun i y h => by simp at h⟩
        rcases fin_two' i with rfl | rfl
        · show u₀ = Lp u₀ e (prj u₀ e u₀)
          rw [prj_self]; simp [Lp]
        · show u₁ = Lp u₀ e (prj u₀ e u₁)
          rw [hp1]; exact hl1
      fair := fun i hi T => hc i (by rw [hcr]; exact Set.notMem_empty i) hi T }
  have hl0 : lst (r : Run) u₀ e 0 = ⟨![0, dist u₀ u₁], fun _ => cS, fun _ => .idle,
      fun _ => False⟩ := by
    unfold lst absL
    rw [hg0]
    simp only
    congr 1
    · funext i
      rcases fin_two' i with rfl | rfl
      · exact prj_self u₀ e
      · exact hp1
  have hI0 : LInv (lst (r : Run) u₀ e 0) := by
    intro i τ cf h; rw [hl0] at h; simp at h
  have hI := linv_lst_of hR hI0
  have hstart : PIn (lst (r : Run) u₀ e 0) ∨ PAway (lst (r : Run) u₀ e 0) ∨
      GAny (lst (r : Run) u₀ e 0) := by
    rw [hl0]
    have hD : Dst ⟨![0, dist u₀ u₁], fun _ => cS, fun _ => .idle, fun _ => False⟩ =
        dist u₀ u₁ := by simp [Dst]
    have hF : Fv ⟨![0, dist u₀ u₁], fun _ => cS, fun _ => .idle, fun _ => False⟩ =
        dist u₀ u₁ := by simp [Fv, Dst, rp, rpOf]
    rcases lt_trichotomy (dist u₀ u₁) 0 with hneg | hzero | hpos
    · exact absurd hneg (not_lt.2 dist_nonneg)
    · right; right
      refine ⟨0, fun i => ?_⟩
      refine ⟨?_, fun τ cf h => by simp at h, fun y h => by simp at h⟩
      rcases fin_two' i with rfl | rfl
      · rfl
      · simp [hzero]
    · by_cases h1 : 1 < dist u₀ u₁
      · left
        exact ⟨fun _ h => h, fun _ => rfl, by rw [hD]; exact h1, by rw [hF]; exact h1,
          fun i => Or.inl rfl⟩
      · right; left
        exact ⟨fun _ h => h, fun _ => rfl, by rw [hD]; exact hpos, by rw [hF]; linarith,
          fun i => Or.inl rfl⟩
  obtain ⟨p, T, hp⟩ := gathers_line hR hI hstart
  show gatheringHolds r.posAt
  exact ⟨T, Lp u₀ e p, fun t ht i => hp t ht i⟩

/-- **The algorithm solves every instance** of the fixed-team model, under true (event-level)
ASYNC with termination. -/
theorem algorithm_solves (w : (Compose.compose axes_two_fcom goal_two_fcom parts_two_fcom).World)
    (hw : w.1.1 = 2) : (Compose.compose axes_two_fcom goal_two_fcom parts_two_fcom).Solves
        algorithm w := by
  refine ⟨hw.symm, ?_⟩
  rw [if_pos ⟨rfl, rfl⟩]
  intro h r d hadm
  exact event_gathers h w.1.2 r d hadm

/-- **Three colours, uniformly.** -/
theorem three_colours_claim :
    ClaimT model_two_fcom .finite (Bound.atMost (fun _ => 3)) .finite .finite :=
  TeamClass.claimT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (Compose.composeT_claim_exact_of_solver _ _ algorithm 3 (le_of_eq rfl)
      ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial, trivial⟩, rfl⟩
      (fun w hw => algorithm_solves w hw.symm))

/-- **Row 40** (`obligation_Flocchini2016Constant_two_fcom_0`): two FCOM robots with three
colours rendezvous under true ASYNC with non-rigid moves (`δ = 1`, known), with the source's
termination — Algorithm 5 of [Flocchini2016Constant]. -/
theorem obligation_Flocchini2016Constant_two_fcom_0_discharged :
    Claims.gathering.obligation_Flocchini2016Constant_two_fcom_0 model_two_fcom
      model_two_fcom_assumptions :=
  three_colours_claim

/-- **Row 42 from row 41**: exactly three colours, once the two-colour lower bound of row 41
holds in the same model (row 40 gives the upper bound). -/
theorem obligation_optimal_colours_two_fcom_of_lb
    (h41 : Claims.gathering.obligation_lb_Otaka2026TwoState_two_fcom_0 model_two_fcom
      model_two_fcom_assumptions) :
    Claims.gathering.obligation_optimal_colours_two_fcom model_two_fcom
      model_two_fcom_assumptions :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 2)
    obligation_Flocchini2016Constant_two_fcom_0_discharged h41

/-- **The smaller values exist** in `two-fcom`: the one-colour idle program is admitted on a start
of two distinct points. -/
theorem small_admitted_fcom :
    ∃ (alg : (Compose.compose axes_two_fcom goal_two_fcom parts_two_fcom).Algo)
      (w : (Compose.compose axes_two_fcom goal_two_fcom parts_two_fcom).World),
      (Compose.compose axes_two_fcom goal_two_fcom parts_two_fcom).admits alg w ∧
        (Compose.compose axes_two_fcom goal_two_fcom parts_two_fcom).colours alg = 1 ∧
          Function.Injective w.1.2.start := by
  refine ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo _ 2),
      parts_two_fcom.admitsIdle axes_two_fcom goal_two_fcom rfl 2 rfl⟩,
    ⟨⟨2, TwoRobotNormalised.inst2⟩, ⟨rfl, trivial, trivial⟩⟩,
    rfl, rfl, TwoRobotNormalised.inst2_injective⟩

/-- **A lower bound of row 41 would not be vacuous**: a uniform three-colour program meets the
goal on every instance under true ASYNC with termination (row 40), and a uniform one-colour
program covers a start of two distinct points. -/
theorem two_fcom_nonvacuousT :
    ClaimT model_two_fcom .finite (Bound.atMost (fun _ => 3)) .finite .finite ∧
    ∃ (v : model_two_fcom.Algo) (w : model_two_fcom.World),
      Covers model_two_fcom .finite 0 v w ∧ model_two_fcom.coloursAt v w = 1 ∧
        Function.Injective w.1.2.start := by
  refine ⟨three_colours_claim, ?_⟩
  obtain ⟨alg, w, hw, hc, hinj⟩ := small_admitted_fcom
  obtain ⟨v, hv, hcv⟩ := TeamClass.assembleT_coloursAt_of_old _ _ alg w hw
  exact ⟨v, w, hv, hcv.trans hc, hinj⟩

end MobilityMatters.Survey.Gathering.FcomAlg5
