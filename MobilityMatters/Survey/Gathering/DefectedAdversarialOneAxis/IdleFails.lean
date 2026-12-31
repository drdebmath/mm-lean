module

public import MobilityMatters.Survey.Gathering.DefectedAdversarialOneAxisModel
public import MobilityMatters.Survey.Gathering.DefectedAdversarialView

@[expose] public section

/-!
# gathering/defected-adversarial-one-axis: the idle program fails on the spread start

Subtask of hub task 814. In the defected model (`Survey/Gathering/DefectedAdversarialOneAxisModel.lean`),
the idle program does not solve the spread start `world_spread` (two robots at `(0, 1)`, one at
`(0, 0)`): some admitted event run (frames of the variant, legal defected choices for some `K` with
`1 ≤ K i ≤ 1`, every robot completing infinitely many cycles) never gathers.

| fact | Lean name | status |
|---|---|---|
| the idle program fails on the spread start | `idle_fails_spread` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.DefectedAdversarialOneAxisWitness

open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Gathering.Models

/-- The axes of the variant (a local name). -/
abbrev axesD : PlaneAxes := axes_defected_adversarial_one_axis

/-- The idle program as the model runs it on the spread start. -/
noncomputable abbrev idleAlg : PlaneAlgo axesD 3 :=
  (PlaneProgram.ofAlgo (idlePlaneAlgo axesD 3)).at world_spread.2.pattern

/-- The states of the event runs of the idle program in the defected system. -/
abbrev IdleState :=
  MobilityMatters.Assemble.PlaneEvents.EState (DefectedAdversarialView.system axesD idleAlg)
    (planeState axesD.memory)

/-- The invariant of the runs of the idle program: every robot is at `p`, every held snapshot
shows `p`, and every robot moves towards its own position. -/
def IdleInv (p : Fin 3 → (DefectedAdversarialView.system axesD idleAlg).Pos) (s : IdleState) : Prop :=
  ∀ j, (s.conf j).1.1 = p j ∧
    (∀ a cf, s.phase j = .looked a cf → ∀ l, (cf l).1 = p l) ∧
    (∀ y, s.phase j = .moving y → y = p j)

/-- A non-rigid stop on the way from a point to itself is the point. -/
theorem stopPoint_self (p : MobilityMatters.Plane.P) (τ δ : ℝ) :
    MobilityMatters.Plane.stopPoint p p τ δ = p := by
  unfold MobilityMatters.Plane.stopPoint
  split_ifs with h1 h2 h3 <;> simp_all

/-- **The idle program moves to its own position**: the target of its *Compute* is the
position of the robot in the snapshot. -/
theorem idle_move (a : (DefectedAdversarialView.system axesD idleAlg).Adv)
    (cf : Fin 3 → (DefectedAdversarialView.system axesD idleAlg).Pos × (DefectedAdversarialView.system axesD idleAlg).Light)
    (i : Fin 3) (st : planeState axesD.memory) :
    (DefectedAdversarialView.system axesD idleAlg).move a cf i
      ((DefectedAdversarialView.algorithm axesD idleAlg).compute st
        ((DefectedAdversarialView.system axesD idleAlg).look a cf i)).2.2 = (cf i).1 := by
  have key : ∀ (F : MobilityMatters.Plane.Frame) (q : MobilityMatters.Plane.P) (τ : ℝ),
      MobilityMatters.Plane.stopPoint q (F.toGlobal (F.toLocal q)) τ 1 = q := by
    intro F q τ
    rw [MobilityMatters.Plane.Frame.toGlobal_toLocal, stopPoint_self]
  exact key (a.1.frames i) (cf i).1 (a.1.travel i)

/-- The position after an update of the robot itself. -/
theorem upd_self_pos [inst : DecidableEq (Fin 3)]
    (c : Common.Configuration (DefectedAdversarialView.system axesD idleAlg) (planeState axesD.memory))
    (i : Fin 3) (v : ((DefectedAdversarialView.system axesD idleAlg).Pos × (DefectedAdversarialView.system axesD idleAlg).Light) ×
      planeState axesD.memory) :
    (@Function.update _ _ inst c i v i).1.1 = v.1.1 := by
  unfold Function.update
  split_ifs with h'
  · rfl
  · exact absurd rfl h'

/-- The position of another robot after an update. -/
theorem upd_ne_pos [inst : DecidableEq (Fin 3)]
    (c : Common.Configuration (DefectedAdversarialView.system axesD idleAlg) (planeState axesD.memory))
    {i j : Fin 3} (h : j ≠ i)
    (v : ((DefectedAdversarialView.system axesD idleAlg).Pos × (DefectedAdversarialView.system axesD idleAlg).Light) ×
      planeState axesD.memory) :
    (@Function.update _ _ inst c i v j).1.1 = (c j).1.1 := by
  unfold Function.update
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- **Every event keeps the invariant.** -/
theorem idleInv_run (p : Fin 3 → (DefectedAdversarialView.system axesD idleAlg).Pos) (adv : (DefectedAdversarialView.system axesD idleAlg).Adv)
    (s : IdleState) (hs : IdleInv p s)
    (e : MobilityMatters.Assemble.PlaneEvents.Ev 3 (DefectedAdversarialView.system axesD idleAlg).Pos) :
    IdleInv p (s.run (DefectedAdversarialView.algorithm axesD idleAlg) (DefectedAdversarialView.paths axesD idleAlg) adv e) := by
  cases e with
  | idle => exact hs
  | look i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · intro j
      refine ⟨(hs j).1, ?_, ?_⟩
      · intro a cf h l
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, MobilityMatters.Assemble.PlaneEvents.Phase.looked.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact (hs l).1
        · simp only [Function.update_of_ne hji] at h
          exact (hs j).2.1 a cf h l
      · intro y h
        by_cases hji : j = i
        · subst hji
          simp at h
        · simp only [Function.update_of_ne hji] at h
          exact (hs j).2.2 y h
    · exact hs
  | compute i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i a cf heq
      intro j
      by_cases hji : j = i
      · subst hji
        refine ⟨?_, ?_, ?_⟩
        · exact (upd_self_pos s.conf j _).trans (hs j).1
        · intro a' cf' h
          simp at h
        · intro y h
          simp only [Function.update_self, MobilityMatters.Assemble.PlaneEvents.Phase.moving.injEq] at h
          rw [← h]
          exact (idle_move a cf j (s.conf j).2).trans ((hs j).2.1 a cf heq j)
      · refine ⟨?_, ?_, ?_⟩
        · exact (upd_ne_pos s.conf hji _).trans (hs j).1
        · intro a' cf' h
          simp only [Function.update_of_ne hji] at h
          exact (hs j).2.1 a' cf' h
        · intro y h
          simp only [Function.update_of_ne hji] at h
          exact (hs j).2.2 y h
    · exact hs
  | progress i q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y heq
      split
      · rename_i hon
        have key : ∀ x z w c : MobilityMatters.Plane.P, x = c → z = c → w ∈ segment ℝ x z →
            w = c := by
          intro x z w c hx hz hw
          subst hx hz
          rw [segment_same, Set.mem_singleton_iff] at hw
          exact hw
        have hon' : q = p i := key _ _ q (p i) (hs i).1 ((hs i).2.2 y heq) hon
        intro j
        by_cases hji : j = i
        · subst hji
          refine ⟨?_, (hs j).2.1, (hs j).2.2⟩
          exact (upd_self_pos s.conf j _).trans hon'
        · refine ⟨?_, (hs j).2.1, (hs j).2.2⟩
          exact (upd_ne_pos s.conf hji _).trans (hs j).1
      · exact hs
    · exact hs
  | arrive i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y heq
      intro j
      by_cases hji : j = i
      · subst hji
        refine ⟨?_, ?_, ?_⟩
        · exact (upd_self_pos s.conf j _).trans ((hs j).2.2 y heq)
        · intro a' cf' h
          simp at h
        · intro y' h
          simp at h
      · refine ⟨?_, ?_, ?_⟩
        · exact (upd_ne_pos s.conf hji _).trans (hs j).1
        · intro a' cf' h
          simp only [Function.update_of_ne hji] at h
          exact (hs j).2.1 a' cf' h
        · intro y' h
          simp only [Function.update_of_ne hji] at h
          exact (hs j).2.2 y' h
    · exact hs

/-- **Every run of the idle program from the spread start keeps its positions.** -/
theorem idleInv_state (r : DefectedAdversarialView.DRun axesD idleAlg)
    (h0 : r.c₀ = DefectedAdversarialView.initialConf axesD idleAlg rfl world_spread.2) :
    ∀ t, IdleInv world_spread.2.start (r.state t) := by
  intro t
  induction t with
  | zero =>
    intro j
    refine ⟨?_, ?_, ?_⟩
    · show ((r.c₀ j).1.1 : MobilityMatters.Plane.P) = _
      rw [h0]
      rfl
    · intro a cf h
      cases h
    · intro y h
      cases h
  | succ t ih => exact idleInv_run _ (r.adv t) _ ih (r.ev t)

/-- The adversary of the run: the global frames, full travel, and all the other positions. -/
noncomputable def spreadAdv : (DefectedAdversarialView.system axesD idleAlg).Adv :=
  (⟨fun _ => MobilityMatters.Plane.compassFrame, fun _ => 1⟩,
    fun i => DefectedAdversarialView.othersPositions world_spread.2.start i)

/-- The round execution (every robot in every round) of the idle program from the spread start. -/
noncomputable def spreadExec :
    MobilityMatters.Assemble.PlaneEvents.WExecution (DefectedAdversarialView.system axesD idleAlg)
      (DefectedAdversarialView.algorithm axesD idleAlg) (DefectedAdversarialView.paths axesD idleAlg) where
  conf := fun t => (MobilityMatters.Assemble.PlaneEvents.stepW (DefectedAdversarialView.algorithm axesD idleAlg)
    (DefectedAdversarialView.paths axesD idleAlg) Set.univ spreadAdv)^[t]
      (DefectedAdversarialView.initialConf axesD idleAlg rfl world_spread.2)
  sched := fun _ => Set.univ
  adv := fun _ => spreadAdv
  step_eq := fun _ => Function.iterate_succ_apply' _ _ _

/-- The event run of that round execution. -/
noncomputable def spreadRun : DefectedAdversarialView.DRun axesD idleAlg := spreadExec.run

/-- Every robot of the spread start is at `(0, 1)` or at `(0, 0)`. -/
theorem spread_start_cases (j : Fin 3) :
    world_spread.2.start j = EuclideanSpace.single 1 1 ∨ world_spread.2.start j = 0 := by
  fin_cases j <;> simp [world_spread]

/-- At the spread start every robot sees at most one other position. -/
theorem othersPositions_card_le (i : Fin 3) :
    (DefectedAdversarialView.othersPositions world_spread.2.start i).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [DefectedAdversarialView.othersPositions, Finset.mem_erase, Finset.mem_image] at ha hb
  obtain ⟨hai, j₁, -, rfl⟩ := ha
  obtain ⟨hbi, j₂, -, rfl⟩ := hb
  rcases spread_start_cases j₁ with h1 | h1 <;> rcases spread_start_cases j₂ with h2 | h2 <;>
    rcases spread_start_cases i with h3 | h3 <;> simp_all

/-- The two positions of the spread start differ. -/
theorem single_ne_zero : (EuclideanSpace.single 1 1 : MobilityMatters.Plane.P) ≠ 0 := by
  intro h
  have := congrArg (fun v : MobilityMatters.Plane.P => v 1) h
  simp at this

/-- **The idle program fails** on the spread start of the defected model. -/
theorem idle_fails_spread :
    ¬ (DefectedAdversarialView.events parts_defected_adversarial_one_axis
        axes_defected_adversarial_one_axis).solves 3
      (PlaneProgram.ofAlgo (idlePlaneAlgo axes_defected_adversarial_one_axis 3)) world_spread := by
  intro hsol
  have hinv := idleInv_state spreadRun rfl
  have hpos : ∀ t, spreadRun.posAt t = world_spread.2.start :=
    fun t => funext fun j => (hinv t j).1
  have hK : DefectedAdversarialView.KOk 3 (fun _ => 1) := fun _ => ⟨le_rfl, le_rfl⟩
  have hadm : DefectedAdversarialView.Admitted parts_defected_adversarial_one_axis axesD
      (DefectedAdversarialView.initialConf axesD idleAlg rfl world_spread.2) (fun _ => 1) spreadRun := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · apply PlaneUnit.withUnit_intro
      · apply Assumptions.Model.FramePersistence.guard_intro
        · intro t i
          change MobilityMatters.Plane.compassFrame.similarity ∈
            parts_defected_adversarial_one_axis.frames.group.frames
          have hidentity : MobilityMatters.Plane.compassFrame.similarity = 1 := rfl
          rw [hidentity]
          exact parts_defected_adversarial_one_axis.frames.group.frames.one_mem
        · intro t i
          rfl
      · apply PlaneUnit.holds_of_one
        intro t i
        rfl
    · intro t i _
      rw [hpos t]
      show DefectedAdversarialView.LegalSelection 1 world_spread.2.start i
        (DefectedAdversarialView.othersPositions world_spread.2.start i)
      exact ⟨subset_rfl, (min_eq_right (othersPositions_card_le i)).symm⟩
    · exact spreadExec.run_fair (by norm_num) (fun a t => ⟨t, le_rfl, Set.mem_univ a⟩)
  have hg := hsol rfl (fun _ => 1) hK spreadRun hadm
  obtain ⟨T, p, hp⟩ : ∃ T p, ∀ t ≥ T, ∀ i, spreadRun.posAt t i = p := hg
  have h0 := hp T le_rfl 0
  have h2 := hp T le_rfl 2
  rw [hpos T] at h0 h2
  exact single_ne_zero (h0.trans h2.symm)

end MobilityMatters.Survey.Gathering.DefectedAdversarialOneAxisWitness
