module

public import MobilityMatters.Plane.CommonTargetContraction
public import MobilityMatters.Survey.Gathering.Models.Fsync
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# FSYNC: two oblivious robots that go to the midpoint gather

The generated model `(Compose.compose axes_fsync goal_fsync parts_fsync)` (variant "FSYNC, no multiplicity detection" of the family
`gathering`: oblivious point robots, no common frame, non-rigid moves with `δ = 1`, no
multiplicity detection, unlimited visibility, every team `k ≥ 2`) carries the survey's row
[Balabonski2018Synchronous] as a `Claim`: *some* program, of *some* team, with no colour,
gathers from every start of its team.  The team is the algorithm's measure in the generated
models, so the row is met by a program of two robots: each robot goes to the midpoint of the two
points it sees (or stays, when it sees one point).

* The destination is frame-independent: in every frame, the global image of the local midpoint
  is the global midpoint (`Frame.toLocal_toGlobal_midpoint`), so both robots aim at the same
  point (`dest_global`).
* Under FSYNC both robots move towards that point in every round; a non-rigid move travels at
  least `δ = 1` or reaches the target, so the distance between the robots drops by `1` in every
  round until it is `0` (`stopPoint_common_target_contraction`), and then the robots stay.

What this is **not**: the survey's result is that the centre-of-gravity algorithm gathers `n`
robots for **every** `n` (certified in Coq); that is not formalised here.  The row is booked
`PROVED (SUB-FAMILY: team two)` in `verify/survey/gathering.md`.
-/

namespace MobilityMatters.Survey.Gathering.FsyncTwoMidpoint

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models

/-- The other point a robot sees, or its own point when it sees only one. -/
noncomputable def otherPt (v : planeView .none .none 1 2) : P :=
  if h : ∃ x ∈ (v.seen : Finset P), x ≠ v.own then Classical.choose h else v.own

/-- The program: go to the midpoint of the (at most two) points seen. -/
noncomputable def midAlgo : PlaneAlgo axes_fsync 2 where
  c := 1
  init := ()
  initLight := ()
  compute := fun v => ((), (), Plane.midpoint v.own (otherPt v))

theorem midAlgo_admissible :
    Compose.Parts.AlgoAdmissible parts_fsync axes_fsync goal_fsync midAlgo := by
  refine ⟨planeLightSystem_oblivious 2 _ _ _, ?_, ?_⟩
  · intro s s' v
    rfl
  · show 2 ≤ 2
    omega

/-- The other robot. -/
def oth (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem visibleRobots_two (pos : Fin 2 → P) (i : Fin 2) :
    visibleRobots .unlimited pos i = {oth i} := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [visibleRobots, Visibility.Sees, SeesUnlimited, oth]

theorem toLocal_injective (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

/-- **The destination is the global midpoint**, whatever the frame. -/
theorem dest_global (F : Frame) (pos : Fin 2 → P) (i : Fin 2) :
    F.toGlobal (Plane.midpoint (F.toLocal (pos i))
      (otherPt (⟨F.toLocal (pos i),
        Multiplicity.observe .none (visiblePositions .unlimited F pos i)⟩ :
          View .none))) = Plane.midpoint (pos i) (pos (oth i)) := by
  have hseen : (Multiplicity.observe .none (visiblePositions .unlimited F pos i) : Finset P) =
      {F.toLocal (pos i), F.toLocal (pos (oth i))} := by
    ext x
    rw [Multiplicity.observe_none_mem]
    simp [visiblePositions, visibleRobots_two]
  by_cases hp : pos i = pos (oth i)
  · have hno : ¬ ∃ x ∈ (({F.toLocal (pos i), F.toLocal (pos (oth i))} : Finset P)),
        x ≠ F.toLocal (pos i) := by
      rintro ⟨x, hx, hne⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hne rfl
      · exact hne (by rw [hp])
    have : otherPt (⟨F.toLocal (pos i),
        Multiplicity.observe .none (visiblePositions .unlimited F pos i)⟩ : View .none) =
        F.toLocal (pos i) := by
      unfold otherPt
      rw [dif_neg (by rw [hseen]; exact hno)]
    rw [this, ← hp, Frame.toLocal_toGlobal_midpoint]
  · have hex : ∃ x ∈ (({F.toLocal (pos i), F.toLocal (pos (oth i))} : Finset P)),
        x ≠ F.toLocal (pos i) :=
      ⟨F.toLocal (pos (oth i)), by simp, fun h => hp (toLocal_injective F h).symm⟩
    have hex' : ∃ x ∈ (Multiplicity.observe .none (visiblePositions .unlimited F pos i) :
        Finset P), x ≠ F.toLocal (pos i) := by rw [hseen]; exact hex
    have hch := Classical.choose_spec hex'
    have hmem : Classical.choose hex' ∈
        ({F.toLocal (pos i), F.toLocal (pos (oth i))} : Finset P) := by
      rw [← hseen]; exact hch.1
    have hval : Classical.choose hex' = F.toLocal (pos (oth i)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact absurd h hch.2
      · exact h
    have : otherPt (⟨F.toLocal (pos i),
        Multiplicity.observe .none (visiblePositions .unlimited F pos i)⟩ : View .none) =
        F.toLocal (pos (oth i)) := by
      unfold otherPt
      rw [dif_pos hex']
      exact hval
    rw [this, Frame.toLocal_toGlobal_midpoint]

theorem midpoint_comm' (p q : P) : Plane.midpoint p q = Plane.midpoint q p := by
  unfold Plane.midpoint; rw [add_comm]

theorem dist_midpoint_left (p q : P) : dist p (Plane.midpoint p q) = dist p q / 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  have : p - Plane.midpoint p q = (1 / 2 : ℝ) • (p - q) := by
    unfold Plane.midpoint; module
  rw [this, norm_smul]
  norm_num
  ring

theorem dist_midpoint_right (p q : P) : dist q (Plane.midpoint p q) = dist p q / 2 := by
  rw [midpoint_comm', dist_midpoint_left, dist_comm]

section Run

variable (ex : Execution (PlaneAlgo.system axes_fsync midAlgo)
  (PlaneAlgo.algorithm axes_fsync midAlgo))

/-- The position of robot `i` at the beginning of round `t`. -/
def pos (t : ℕ) (i : Fin 2) : P := (ex.conf t i).1.1

theorem midpoint_oth (t : ℕ) (i : Fin 2) :
    Plane.midpoint (pos ex t i) (pos ex t (oth i)) = Plane.midpoint (pos ex t 0) (pos ex t 1) := by
  fin_cases i
  · rfl
  · exact midpoint_comm' _ _

/-- One FSYNC round: each robot stops on its way to the common midpoint. -/
theorem step_pos (hF : ∀ t, ex.sched t = Set.univ) (t : ℕ) (i : Fin 2) :
    pos ex (t + 1) i = stopPoint (pos ex t i)
      (Plane.midpoint (pos ex t 0) (pos ex t 1)) ((ex.adv t).travel i) 1 := by
  rw [← midpoint_oth ex t i]
  unfold pos
  rw [ex.step_eq t]
  have h := step_active_position (PlaneAlgo.system axes_fsync midAlgo)
    (PlaneAlgo.algorithm axes_fsync midAlgo) (ex.sched t) (ex.adv t) (ex.conf t) (i := i)
    (by rw [hF t]; trivial)
  rw [h]
  show stopPoint (ex.conf t i).1.1 (((ex.adv t).frames i).toGlobal
    (Plane.midpoint (((ex.adv t).frames i).toLocal (ex.conf t i).1.1)
      (otherPt (⟨((ex.adv t).frames i).toLocal (ex.conf t i).1.1,
        Multiplicity.observe .none (visiblePositions .unlimited ((ex.adv t).frames i)
          (fun j => (ex.conf t j).1.1) i)⟩ : View .none)))) ((ex.adv t).travel i) 1 = _
  rw [dest_global ((ex.adv t).frames i) (fun j => (ex.conf t j).1.1) i]

/-- The distance between the two robots drops by `1` in every round, down to `0`. -/
theorem dist_step (hF : ∀ t, ex.sched t = Set.univ) (t : ℕ) :
    dist (pos ex (t + 1) 0) (pos ex (t + 1) 1) ≤
      max (dist (pos ex t 0) (pos ex t 1) - 1) 0 := by
  rw [step_pos ex hF t 0, step_pos ex hF t 1]
  set p := (pos ex t 0)
  set q := (pos ex t 1)
  set m := Plane.midpoint p q
  have hb : ∀ x ∈ Metric.closedBall m (dist p q / 2), ∀ y ∈ Metric.closedBall m (dist p q / 2),
      dist x y ≤ dist p q := by
    intro x hx y hy
    rw [Metric.mem_closedBall] at hx hy
    calc dist x y ≤ dist x m + dist m y := dist_triangle x m y
      _ ≤ dist p q / 2 + dist p q / 2 := by rw [dist_comm m y]; linarith
      _ = dist p q := by ring
  exact stopPoint_common_target_contraction (convex_closedBall m _)
    (by rw [Metric.mem_closedBall, dist_midpoint_left])
    (by rw [Metric.mem_closedBall, dist_midpoint_right])
    (Metric.mem_closedBall_self (by positivity)) dist_nonneg one_pos hb _ _

/-- After `t` rounds the distance is at most `max (d₀ - t) 0`. -/
theorem dist_le (hF : ∀ t, ex.sched t = Set.univ) (t : ℕ) :
    dist (pos ex t 0) (pos ex t 1) ≤
      max (dist (pos ex 0 0) (pos ex 0 1) - t) 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    refine (dist_step ex hF t).trans ?_
    push_cast
    apply max_le
    · have : dist (pos ex t 0) (pos ex t 1) - 1 ≤
          max (dist (pos ex 0 0) (pos ex 0 1) - t) 0 - 1 := by linarith
      refine this.trans ?_
      rcases le_total (dist (pos ex 0 0) (pos ex 0 1) - t) 0 with h | h
      · rw [max_eq_right h]; exact le_max_of_le_right (by norm_num)
      · rw [max_eq_left h]; exact le_max_of_le_left (by linarith)
    · exact le_max_right _ _

/-- **The two robots gather and stay.** -/
theorem gathers (hF : ∀ t, ex.sched t = Set.univ) :
    ∃ T g, ∀ t ≥ T, ∀ i, (pos ex t i) = g := by
  obtain ⟨T, hT⟩ := exists_nat_ge (dist (pos ex 0 0) (pos ex 0 1))
  have hzero : ∀ t ≥ T, (pos ex t 0) = (pos ex t 1) := by
    intro t ht
    have h := dist_le ex hF t
    have : dist (pos ex 0 0) (pos ex 0 1) - t ≤ 0 := by
      have : (T : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    rw [max_eq_right this] at h
    exact dist_le_zero.1 h
  have hstay : ∀ t ≥ T, ∀ i, (pos ex (t + 1) i) = (pos ex t i) := by
    intro t ht i
    rw [step_pos ex hF t i, ← hzero t ht]
    have hm : Plane.midpoint (pos ex t 0) (pos ex t 0) = (pos ex t 0) := by
      unfold Plane.midpoint; module
    rw [hm]
    have hi : (pos ex t i) = (pos ex t 0) := by
      fin_cases i
      · rfl
      · exact (hzero t ht).symm
    rw [hi]
    exact stopPoint_eq_target_of_dist_le one_pos (by simp)
  refine ⟨T, (pos ex T 0), ?_⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro i
    fin_cases i
    · rfl
    · exact (hzero T le_rfl).symm
  | succ t ht ih =>
    intro i
    rw [hstay t ht i]
    exact ih i

end Run

/-- The two-robot midpoint program as an algorithm of the model. -/
noncomputable def algorithm : (Compose.compose axes_fsync goal_fsync parts_fsync).Algo :=
  ⟨2, PlaneProgram.ofAlgo midAlgo, Compose.Parts.admissible_ofAlgo parts_fsync midAlgo
    midAlgo_admissible.1 midAlgo_admissible.2.1 midAlgo_admissible.2.2⟩

/-- **The program solves every admitted instance of `(Compose.compose axes_fsync goal_fsync parts_fsync)`**: every start of two robots,
under arbitrary frames in every round and non-rigid moves. -/
theorem algorithm_solves (w : (Compose.compose axes_fsync goal_fsync parts_fsync).World) (hw : (Compose.compose axes_fsync goal_fsync parts_fsync).admits algorithm w) :
    (Compose.compose axes_fsync goal_fsync parts_fsync).Solves algorithm w := by
  refine ⟨hw, ?_⟩
  intro h e _he0 hs _hf hfl
  have hnf : NoFaults e := (Compose.Parts.none_holdsRun (X := parts_fsync) e rfl).1 hfl
  exact gathers (e.toExecution hnf) hs

/-- The program admits an instance of its team: two robots spread on a line. -/
private theorem algorithm_admits_instance :
    ∃ w, (Compose.compose axes_fsync goal_fsync parts_fsync).admits algorithm w :=
  ⟨⟨⟨2, Compose.spreadInstance 2⟩, midAlgo_admissible.2.2, trivial, trivial⟩, rfl⟩

/-- Row `obligation_Balabonski2018Synchronous_fsync_0`, fixed-team form: a program of two
robots with no colour gathers from every admitted start of its team. -/
theorem obligation_Balabonski2018Synchronous_fsync_0_fixed :
    Claim (Compose.compose axes_fsync goal_fsync parts_fsync) (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite) :=
  ⟨algorithm, trivial, fun _ => le_of_eq rfl, trivial, trivial, algorithm_admits_instance, algorithm_solves⟩

/-- Row `obligation_optimal_colours_fsync`, fixed-team form: colour complexity `0` (the lower
half, `0 ≤ colours`, is trivial). -/
theorem obligation_optimal_colours_fsync_fixed :
    ColourComplexityIs (Compose.compose axes_fsync goal_fsync parts_fsync) 0 :=
  ⟨⟨algorithm, le_of_eq rfl, algorithm_admits_instance, algorithm_solves⟩, fun _ _ => Nat.zero_le _⟩

/-! ## The exact-two sub-family of the uniform model

`model_fsync` is `assembleT` since 6 Nov 2026 and its rows ask for one program for every
team.  The midpoint program meets the goal on the instances of team two only: rows 79--80 are
**sub-family** results (`Bound.exact 2`), not the generated all-team rows. -/

/-- **Row 79 on the exact-two sub-family**: the uniformization of the midpoint program meets
the goal on every instance of team two, with no colour. -/
theorem obligation_Balabonski2018Synchronous_fsync_0_teamTwo :
    ClaimT model_fsync (Bound.exact 2) (Bound.atMost (fun _ => 0)) .finite .finite :=
  Compose.composeT_claim_exact_of_solver parts_fsync rfl algorithm 0 le_rfl algorithm_admits_instance
    algorithm_solves

/-- **Row 80 on the exact-two sub-family**: colour complexity `0`. -/
theorem obligation_optimal_colours_fsync_teamTwo :
    ColourComplexityIsT model_fsync 0 (Bound.exact 2) :=
  ⟨obligation_Balabonski2018Synchronous_fsync_0_teamTwo,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end MobilityMatters.Survey.Gathering.FsyncTwoMidpoint
