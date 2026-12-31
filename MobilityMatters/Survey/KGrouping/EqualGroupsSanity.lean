module

public import MobilityMatters.Survey.KGrouping.EqualGroupsModel
public import MobilityMatters.Survey.KGrouping.EqualGroupsRows
public import MobilityMatters.Assemble.Plane.EventCycles

@[expose] public section

/-!
# `k-grouping/equal-groups`: the model is not degenerate (hub task #6837)

The sanity facts of hub task #391 (`EqualGroupsRows.lean`), read at the hand-written model
`model_equal_groups` (`EqualGroupsModel.lean`), and two facts on its time.  The solver of every world
is Part (`EqualGroupsPart.lean`).

| fact | Lean name | status |
|---|---|---|
| an admitted instance with a solver (two robots, two groups, idle program) | `some_solves` | PROVED |
| a failing algorithm on an admitted instance (four robots, two groups, idle program) | `idle_fails` | PROVED |
| the time can be bounded: the idle program needs `0` epochs on two robots and two groups | `idle_time_pair` | PROVED |
| the time can be unbounded: the idle program on four robots and two groups | `idle_unbounded` | PROVED |

The last two show that the time of the model separates programs, unlike the engine's field, which is
bounded by `0` epochs for every solver of a goal on the tail of the run.
-/

namespace MobilityMatters.Survey.KGrouping.EqualGroupsSanity

open MobilityMatters.Formalization
open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal (groups)
open MobilityMatters.Survey.KGrouping.EqualGroupsModel MobilityMatters.Survey.KGrouping.EqualGroupsRows
open MobilityMatters.Survey.KGrouping.RandomizedSsyncModel (FormedFrom)

noncomputable section

/-- **An admitted instance and a solver.** -/
theorem some_solves : QuestionOnT.Met model_equal_groups (fun _ => True) (Bound.exact 2) :=
  sanity_some_solves_T parts_equal_groups goal_eq faults_eq events_on rfl body_eq
    startCondition_eq team_eq

/-- `n` robots on a line and `k` groups. -/
def line (n k : ℕ) (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ∣ n) : model_equal_groups.World :=
  lineWorld (axes := axes_equal_groups) parts_equal_groups goal_eq body_eq startCondition_eq team_eq
    n k hn hk hkn

/-- The idle program for the team of `w`, as an algorithm of the model. -/
def idleAlgo (w : model_equal_groups.World) : model_equal_groups.Algo :=
  parts_equal_groups.uniformOf rfl (idleOn parts_equal_groups rfl w)

/-- On its own team the idle algorithm runs the idle program. -/
theorem idle_run (w : model_equal_groups.World) : (idleAlgo w).1.run w.1.1 =
    PlaneProgram.ofAlgo (idlePlaneAlgo axes_equal_groups w.1.1) :=
  PlaneUniformProgram.run_ofProgram _

/-- **A failing algorithm**: the idle program does not split four robots into two groups. -/
theorem idle_fails : ∃ u w, model_equal_groups.admits u w ∧ ¬ model_equal_groups.Solves u w := by
  let w := line 4 2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨idleAlgo w, w, admits_all _ _, fun h => ?_⟩
  have h' : (compose axes_equal_groups goal_equal_groups parts_equal_groups).Solves
      (uniformRun axes_equal_groups goal_equal_groups _ _ (idleAlgo w) () w.1.1) w := h
  rw [show uniformRun axes_equal_groups goal_equal_groups _ _ (idleAlgo w) () w.1.1 =
    idleOn parts_equal_groups rfl w from
      parts_equal_groups.uniformRun_ofProgram rfl (idleOn parts_equal_groups rfl w)] at h'
  exact idleOn_not_solves parts_equal_groups goal_eq faults_eq events_on rfl w
    (by simp [w, line, lineWorld]) spreadConfig_injective rfl h'

/-- One robot per group: the idle program has the groups from the start, whoever crashes. -/
theorem idle_formedWithin (w : model_equal_groups.World)
    (hk : Multiset.card w.1.2.pattern = w.1.1) :
    FormedWithin ((idleAlgo w).1.run w.1.1) w.1 0 := by
  rw [idle_run]
  intro h r d ha T _
  have hinj := w.2.2.2.1
  have hpos := idle_posAt w.1 r h (Parts.eventAdmitted.core ha).1
  obtain ⟨η, hη, g, hsize, hnear, T', hfar⟩ :=
    faulty_of_const hk _ hinj (correctRobots d.crashed) r.posAt hpos
  refine ⟨η, hη, g, hsize, fun t _ i hi i' hi' => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · have h0 : dist (r.posAt t i) (r.posAt t i') = 0 := by
      by_contra hne
      obtain ⟨S, hS⟩ := hnear _ (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
      have := hS S le_rfl i hi i' hi' hg
      rw [hpos, hpos, hpos, hpos] at this
      exact lt_irrefl _ this
    rw [h0, mul_zero]
    refine ⟨hη, fun a b hab => dist_pos.2 fun e => hab (hinj ?_)⟩
    rw [hpos, hpos] at e
    exact e
  · have := hfar T' le_rfl _ _ hg i (Finset.mem_inter.2 ⟨by simp [group], hi⟩) i'
      (Finset.mem_inter.2 ⟨by simp [group], hi'⟩)
    rw [hpos, hpos] at this ⊢
    exact this

/-- **The time can be bounded.** -/
theorem idle_time_pair : ∃ u w, model_equal_groups.timeBounded u w ∧
    model_equal_groups.time u w = 0 := by
  let w := line 2 2 le_rfl (by norm_num) dvd_rfl
  have h := idle_formedWithin w (by simp [w, line, lineWorld])
  have hb : model_equal_groups.timeBounded (idleAlgo w) w := ⟨0, h⟩
  exact ⟨idleAlgo w, w, hb, Nat.le_zero.1 ((time_spec _ _ hb).2 0 h)⟩

open MobilityMatters.Assemble.PlaneEvents in
/-- A fair run has `m` consecutive epochs from every time.  (`AsyncTime.exists_epochsOn_of_fair` of
`Survey/Convergence` is the same fact; its imports exceed the closure budget of this file.) -/
private theorem epochs_exist {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Paths sys} (r : ERun sys alg paths) (hfair : r.Fair)
    (C : Set (Fin n)) : ∀ m s, ∃ T, r.EpochsOn C m s T
  | 0, s => ⟨s, le_rfl⟩
  | m + 1, s => by
    choose a b hsa hab ha hb using fun i => r.cycle_of_fair hfair i s
    obtain ⟨T, hT⟩ := epochs_exist r hfair C m (s + Finset.univ.sup fun i => b i + 1)
    refine ⟨T, _, ⟨Nat.le_add_right _ _, fun i _ => ⟨a i, b i, hsa i, hab i, ?_, ha i, hb i⟩⟩, hT⟩
    have : b i + 1 ≤ Finset.univ.sup fun i => b i + 1 :=
      Finset.le_sup (f := fun i => b i + 1) (Finset.mem_univ i)
    omega

/-- Groups of at least two robots: no number of epochs is enough for the idle program. -/
theorem idle_not_bounded (w : model_equal_groups.World)
    (hm : 2 ≤ w.1.1 / Multiset.card w.1.2.pattern) :
    ¬ model_equal_groups.timeBounded (idleAlgo w) w := by
  rintro ⟨m, hF⟩
  rw [idle_run] at hF
  obtain ⟨r, d, ha, hd⟩ := exists_admitted_eventRun parts_equal_groups
    (PlaneInstance.initialConf axes_equal_groups
      ((PlaneProgram.ofAlgo (idlePlaneAlgo axes_equal_groups w.1.1)).at w.1.2.pattern) rfl w.1.2) rfl
  have hinj := w.2.2.2.1
  have hpos := idle_posAt w.1 r rfl (Parts.eventAdmitted.core ha).1
  have hnh := PlaneAlgo.noHalt_of_axes (axes := axes_equal_groups)
    ((PlaneProgram.ofAlgo (idlePlaneAlgo axes_equal_groups w.1.1)).at w.1.2.pattern) rfl
  have hfair : r.Fair := fun i => (Parts.eventAdmitted.core ha).2.2.2.1 i (by rw [hd]; simp)
    (PlaneEventRun.not_halts hnh r i)
  obtain ⟨T, hT⟩ := epochs_exist r hfair d.crashedᶜ m (lastCrash d)
  obtain ⟨η, -, g, hsize, hT'⟩ := hF rfl r d ha T ((r.epochsOn_iff hnh _ _ _ _).2 hT)
  have hU : correctRobots d.crashed = Finset.univ := by
    rw [hd]; ext i; simp [correctRobots]
  rw [hU] at hsize hT'
  have hk0 : 0 < groups w.1.2.pattern := w.2.2.2.2.2.1
  have h1 := (hsize ⟨0, hk0⟩).1
  rw [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.sub_zero, Finset.inter_univ] at h1
  obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le hm h1)
  have hg : g i = g i' := by
    simp only [group, Finset.mem_filter] at hi hi'
    rw [hi.2, hi'.2]
  have := ((hT' T le_rfl i (Finset.mem_univ _) i' (Finset.mem_univ _)).1 hg).2 i i' hne
  rw [hpos, hpos, hpos, hpos] at this
  have hd0 : 0 < dist (w.1.2.start i) (w.1.2.start i') := dist_pos.2 fun e => hne (hinj e)
  linarith

/-- **The time can be unbounded.** -/
theorem idle_unbounded : ∃ u w, ¬ model_equal_groups.timeBounded u w :=
  let w := line 4 2 (by norm_num) (by norm_num) (by norm_num)
  ⟨idleAlgo w, w, idle_not_bounded w (by simp [w, line, lineWorld])⟩

end

end MobilityMatters.Survey.KGrouping.EqualGroupsSanity
