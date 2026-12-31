module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.CrashGoal
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Assemble.Plane.EventRunExists

@[expose] public section

/-!
# k-grouping, `equal-groups`: sanity facts of the crash goal (hub task 391, contract C4)

[Efrima2009Partition] `Partition(n, k)` with crashes, over the composed model of any parts whose
goal is `CrashGoal.meaningCrash g`, whose faults are `crash`, whose scheduler routes the event
runs (ASYNC, as Proposition 2.7, p. 1360), with point robots, no start condition of the axes and
the team `any` -- the parts the generated model of `equal-groups` will have (generator step 2b).
The generated model does not exist yet, so the facts are stated over such parts (hypotheses
`hg`, `hf`, `hev`, `hbody`, `hsc`, `hteam`) and apply to it by `rfl` for each hypothesis.

* (i) **some program solves an admitted instance**: the idle program solves every admitted
  instance with `k = n` (one robot per group, whatever robots crash: `idleOn_solves_of_card_eq`),
  in particular two robots on a line with two groups (`sanity_some_solves`, and
  `sanity_some_solves_T` in the model with the team in the instance).
* (ii) **not every program solves every admitted instance**: the idle program does not solve an
  admitted instance with groups of at least two robots (`idleOn_not_solves`: in the crash-free
  admitted event run, `exists_admitted_eventRun`, two robots of a group never approach), in
  particular four robots on a line with two groups (`sanity_not_every_solves`).  This replaces the
  centre-of-gravity program of the contract: the same fact (non-degeneracy) with a program whose
  event runs the engine already describes (`idle_event_pos`).

The rows R3/R4 ([Efrima2009Partition] Prop. 2.7, algorithm `Part`) are not stated here: they go
to the follow-up task the coordinator files.

| source | Lean name | status |
|---|---|---|
| contract C4 (i), idle program, `k = n` | `idleOn_solves_of_card_eq`, `sanity_some_solves`, `sanity_some_solves_T` | PROVED |
| contract C4 (ii), idle program, `n / k ≥ 2` | `idleOn_not_solves`, `sanity_not_every_solves` | PROVED |
| [Efrima2009Partition] Prop. 2.7, rows R3/R4 | -- | NOT STATED (follow-up task) |

Depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.KGrouping.EqualGroupsRows

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.CrashGoal
open MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal (groups partition)

/-! ## The goal on frozen positions -/

/-- Frozen distinct positions with `k = n` meet the crash goal, for every set of correct robots. -/
theorem faulty_of_const {n k : ℕ} (hk : k = n) (c : Config n) (hc : Function.Injective c)
    (C : Finset (Fin n)) (pos : ℕ → Config n) (hpos : ∀ t i, pos t i = c i) :
    GoalPartitionFaulty k (n / k) C pos := by
  subst hk
  obtain ⟨η, hη, hsep⟩ := exists_separation (Finset.univ.image c)
  have hgrp : ∀ j : Fin k, group id j = {j} := by
    intro j; ext i; simp [group]
  refine ⟨η, hη, id, fun j => ?_, fun ε hε => ⟨0, fun t _ i _ i' _ hii' => ?_⟩,
    ⟨0, fun t _ j j' hjj' i hi i' hi' => ?_⟩⟩
  · have hk0 : 0 < k := Fin.pos j
    rw [Nat.div_self hk0, hgrp]
    by_cases hj : j ∈ C
    · rw [Finset.singleton_inter_of_mem hj, Finset.card_singleton]
      exact ⟨by omega, le_rfl⟩
    · rw [Finset.singleton_inter_of_notMem hj, Finset.card_empty]
      have : C.card < k := by
        calc C.card < (Finset.univ : Finset (Fin k)).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.subset_univ _, fun h => hj (h ▸ Finset.mem_univ j)⟩)
          _ = k := by simp
      exact ⟨by omega, by omega⟩
  · have : i = i' := hii'
    subst this
    simpa using hε
  · rw [hgrp] at hi hi'
    have hi1 : i = j := Finset.mem_singleton.mp (Finset.mem_inter.mp hi).1
    have hi2 : i' = j' := Finset.mem_singleton.mp (Finset.mem_inter.mp hi').1
    subst hi1 hi2
    rw [hpos, hpos]
    exact hsep _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun h => hjj' (hc h))

/-- Frozen distinct positions with groups of at least two robots do not meet the goal with no crash. -/
theorem not_faulty_univ_of_const {n k : ℕ} (hm : 2 ≤ n / k) (c : Config n)
    (hc : Function.Injective c) (pos : ℕ → Config n) (hpos : ∀ t i, pos t i = c i) :
    ¬ GoalPartitionFaulty k (n / k) Finset.univ pos := by
  rintro ⟨η, -, g, hsize, hprox, -⟩
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hm
    · exact h
  have h1 := (hsize ⟨0, hk0⟩).1
  rw [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.sub_zero, Finset.inter_univ] at h1
  obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (group g ⟨0, hk0⟩).card)
  have hgi : g i = g i' := by
    simp only [group, Finset.mem_filter] at hi hi'
    rw [hi.2, hi'.2]
  have hd : 0 < dist (c i) (c i') := dist_pos.mpr (fun h => hne (hc h))
  obtain ⟨T, hT⟩ := hprox _ hd
  have := hT T le_rfl i (Finset.mem_univ _) i' (Finset.mem_univ _) hgi
  rw [hpos, hpos] at this
  exact lt_irrefl _ this

/-! ## The idle program in the composed model -/

variable {axes : PlaneAxes} {g goal : PlaneGoal} (X : Parts)

/-- The idle program of the team of the instance `w`, in the composed model. -/
noncomputable def idleOn (hacc : X.memory.access = axes.memory.access)
    (w : (compose axes goal X).World) : (compose axes goal X).Algo :=
  ⟨w.1.1, PlaneProgram.ofAlgo (idlePlaneAlgo axes w.1.1), X.admitsIdle axes goal hacc _ w.2.1⟩

/-- In an event run of the idle program from the start of `w`, every robot stays at its start. -/
theorem idle_posAt (w : PlaneWorld)
    (r : PlaneEventRun axes ((PlaneProgram.ofAlgo (idlePlaneAlgo axes w.1)).at w.2.pattern))
    (h : w.1 = w.1)
    (h0 : r.c₀ = PlaneInstance.initialConf axes
      ((PlaneProgram.ofAlgo (idlePlaneAlgo axes w.1)).at w.2.pattern) h w.2) :
    ∀ t i, r.posAt t i = w.2.start i := by
  intro t i
  refine (idle_event_pos axes (k := w.1) r t i).trans ?_
  show (r.c₀ i).1.1 = _
  rw [h0]
  rfl

/-- The idle program solves every admitted instance `w` of the crash-goal composed model whose pattern has `k = n` points (as many groups as robots, so one robot per group) and whose start positions are injective: the robots never move, so the crash goal holds in every admitted event run, whatever robots crash. -/
theorem idleOn_solves_of_card_eq (hg : X.goal = meaningCrash g)
    (hf : X.faults = Assumptions.Model.Faults.Crash.meaning)
    (hev : (X.readings axes goal).events) (hacc : X.memory.access = axes.memory.access)
    (w : (compose axes goal X).World) (hk : Multiset.card w.1.2.pattern = w.1.1)
    (hinj : Function.Injective w.1.2.start) :
    (compose axes goal X).Solves (idleOn X hacc w) w := by
  refine And.intro rfl ?_
  rw [ite_eq_left hev]
  intro h r d hadm
  have hpos := idle_posAt w.1 r h (MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadm).1
  show X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.1.2.pattern
  rw [hg, hf]
  exact faulty_of_const hk _ hinj _ _ hpos

/-- The idle program does not solve an instance `w` with groups of at least two robots (`2 ≤ n / k`) and injective start positions: in the crash-free admitted event run (given by `exists_admitted_eventRun`, which needs the scheduler's `eventRun = none`), the frozen robots of one group never approach each other. -/
theorem idleOn_not_solves (hg : X.goal = meaningCrash g)
    (hf : X.faults = Assumptions.Model.Faults.Crash.meaning)
    (hev : (X.readings axes goal).events) (hacc : X.memory.access = axes.memory.access)
    (w : (compose axes goal X).World) (hm : 2 ≤ w.1.1 / Multiset.card w.1.2.pattern)
    (hinj : Function.Injective w.1.2.start) (hevr : X.scheduler.eventRun = none := by rfl) :
    ¬ (compose axes goal X).Solves (idleOn X hacc w) w := by
  intro hS
  have h2 := hS.2
  rw [ite_eq_left hev] at h2
  obtain ⟨r, d, hadm, hd⟩ := exists_admitted_eventRun X
    (PlaneInstance.initialConf axes
      ((PlaneProgram.ofAlgo (idlePlaneAlgo axes w.1.1)).at w.1.2.pattern) rfl w.1.2) hevr
  have hgoal : X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.1.2.pattern :=
    h2 rfl r d hadm
  rw [hg, hf] at hgoal
  have hgoal' : GoalPartitionFaulty (groups w.1.2.pattern) (w.1.1 / groups w.1.2.pattern)
      (correctRobots d.crashed) r.posAt := hgoal
  have hU : correctRobots d.crashed = Finset.univ := by
    rw [hd]; ext i; simp [correctRobots]
  rw [hU] at hgoal'
  exact not_faulty_univ_of_const hm _ hinj _ (idle_posAt w.1 r rfl (MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadm).1) hgoal'

/-! ## The sanity facts on concrete instances -/

/-- The instance of `n` robots on a line, three units apart, with the pattern of `k` copies of
the origin, as a world of the composed model (point robots, no start condition of the axes,
the family's team `any`). -/
noncomputable def lineWorld (hg : X.goal = meaningCrash g)
    (hbody : X.body = Assumptions.Model.Body.Point.meaning) (hsc : X.startCondition = .any)
    (hteam : goal.team = .any) (n k : ℕ) (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ∣ n) :
    (compose axes goal X).World :=
  ⟨⟨n, ⟨spreadConfig, Multiset.replicate k 0⟩⟩, by
    refine ⟨?_, ?_, ?_⟩
    · rw [hteam]; exact hn
    · rw [hbody]; trivial
    · rw [hsc, StartCondition.guard_any, hg, meaningCrash_start_iff]
      refine ⟨spreadConfig_injective, by simp, ?_, ?_⟩
      · simpa [groups] using hk
      · simpa [groups] using hkn⟩

/-- **Sanity fact (i)**: some program solves an admitted instance -- the idle program, on two
robots at distinct points and two groups (`m = 1`), whatever robot crashes. -/
theorem sanity_some_solves (hg : X.goal = meaningCrash g)
    (hf : X.faults = Assumptions.Model.Faults.Crash.meaning)
    (hev : (X.readings axes goal).events) (hacc : X.memory.access = axes.memory.access)
    (hbody : X.body = Assumptions.Model.Body.Point.meaning) (hsc : X.startCondition = .any)
    (hteam : goal.team = .any) :
    ∃ u w, (compose axes goal X).admits u w ∧ (compose axes goal X).Solves u w := by
  let w := lineWorld (axes := axes) X hg hbody hsc hteam 2 2 le_rfl (by norm_num) dvd_rfl
  exact ⟨idleOn X hacc w, w, rfl,
    idleOn_solves_of_card_eq X hg hf hev hacc w (by simp [w, lineWorld]) spreadConfig_injective⟩

/-- **Sanity fact (ii)**: not every program solves every admitted instance -- the idle program
does not solve four robots at distinct points with two groups (`m = 2`), in the crash-free
admitted event run. -/
theorem sanity_not_every_solves (hg : X.goal = meaningCrash g)
    (hf : X.faults = Assumptions.Model.Faults.Crash.meaning)
    (hev : (X.readings axes goal).events) (hacc : X.memory.access = axes.memory.access)
    (hbody : X.body = Assumptions.Model.Body.Point.meaning) (hsc : X.startCondition = .any)
    (hteam : goal.team = .any) (hevr : X.scheduler.eventRun = none := by rfl) :
    ∃ u w, (compose axes goal X).admits u w ∧ ¬ (compose axes goal X).Solves u w := by
  let w := lineWorld (axes := axes) X hg hbody hsc hteam 4 2 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨idleOn X hacc w, w, rfl,
    idleOn_not_solves X hg hf hev hacc w (by simp [w, lineWorld]) spreadConfig_injective hevr⟩

/-- Sanity fact (i) in the model with the team in the instance (the shape of the generated
model): a uniform program meets the goal on an admitted instance of two robots. -/
theorem sanity_some_solves_T (hg : X.goal = meaningCrash g)
    (hf : X.faults = Assumptions.Model.Faults.Crash.meaning)
    (hev : (X.readings axes goal).events) (hacc : X.memory.access = axes.memory.access)
    (hbody : X.body = Assumptions.Model.Body.Point.meaning) (hsc : X.startCondition = .any)
    (hteam : goal.team = .any) :
    QuestionOnT.Met (composeT axes goal X hacc) (fun _ => True) (Bound.exact 2) := by
  let w := lineWorld (axes := axes) X hg hbody hsc hteam 2 2 le_rfl (by norm_num) dvd_rfl
  exact composeT_met_exact_of_old X hacc (idleOn X hacc w) w rfl
    (idleOn_solves_of_card_eq X hg hf hev hacc w (by simp [w, lineWorld]) spreadConfig_injective)

end MobilityMatters.Survey.KGrouping.EqualGroupsRows
