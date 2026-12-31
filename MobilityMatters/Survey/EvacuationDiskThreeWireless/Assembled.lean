module

public import MobilityMatters.Assemble.Search.DiskInstances
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication
public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Bridge
public import MobilityMatters.Survey.Evacuation.Models.DiskThreeWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskThreeWireless

@[expose] public section

/-!
# Algorithm A3 solves the unchanged generated three-wireless disk model

A full-world export of the same three-robot protocol as `Bridge.lean`, not an
additional source claim. `SearchStrategy.ofDisk` is two-robot specific, so the
native strategy is written for three robots here; its admissibility clauses are
proved from the concrete physicality and wireless causality of `path`, for every
well-formed native instance. No embedding restriction or correctness hypothesis.
-/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeWireless.Assembled

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation

/-- The native three-robot `SearchStrategy`: `k = 3`, unit speed `fun _ => 1`, no senders, zero coins, deadline `T = bound`, motion `γ w r i t = path (OneExit.ofSearch w) i t`, and a report of `some w.hidden` exactly when that motion has reached `w.hidden`, and `none` otherwise. The strategy is written directly for three robots, as `SearchStrategy.ofDisk` is two-robot specific. -/
noncomputable def nativePlan : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => path (OneExit.ofSearch w) i t
  T := bound
  reports := fun w i t =>
    if path (OneExit.ofSearch w) i t = w.hidden then some w.hidden else none

/-- The native world type is the entire original well-formed subtype. -/
theorem native_world_semantics :
    Models.model_disk_three_wireless.World =
      {w : SearchInstance // Compose.WellFormed Models.parts_disk_three_wireless w} := rfl

/-- For a `SearchInstance` `w` satisfying `Compose.WellFormed Models.parts_disk_three_wireless w`, the number of robots `w.k` is `3`. This is the first component of `hw`. -/
theorem team_eq (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_wireless w) : w.k = 3 :=
  hw.1

/-- The actual exit set is the singleton containing the actual hidden point. -/
theorem exit_set (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_wireless w) :
    w.exits = {w.hidden} := by
  classical
  have hcard : w.exits.card = 1 := hw.2.1
  have hmem : w.hidden ∈ w.exits := hw.2.2.1.2.2.2
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  rw [he] at hmem
  have heq : w.hidden = e := Finset.mem_singleton.mp hmem
  simpa only [heq] using he

/-- On every legal native world, `ofSearch` selects the actual hidden exit. -/
theorem actual_exit (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_wireless w) :
    (OneExit.ofSearch w).exit.pos = w.hidden := by
  have hb : w.hidden ∈ Metric.sphere 0 1 := hw.2.2.1.1
  simp only [OneExit.ofSearch, dite_eq_left hb]

/-- A hand-model discovery is a discovery of the native hidden point. -/
theorem found_native (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_wireless w) (j : Fin 3) (u : ℝ)
    (h : FoundExit path OneExit.exits (OneExit.ofSearch w) j u) :
    Found nativePlan w j u := by
  obtain ⟨s', hs0, hs1, e, he, hreach⟩ := h
  have he' : e = (OneExit.ofSearch w).exit := by simpa [OneExit.exits] using he
  refine ⟨s', hs0, hs1, ?_⟩
  change path (OneExit.ofSearch w) j s' = w.hidden
  rw [hreach, he']
  exact actual_exit w hw

/-- Exit-dependent motion is preceded by an actual discovery in one of the two
worlds, at a time no later than the divergence: instantaneous wireless news. -/
theorem native_commOk (w w' : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_wireless w)
    (hw' : Compose.WellFormed Models.parts_disk_three_wireless w') :
    CommOk .wireless nativePlan w w' := by
  intro _ r i s hne
  have hne' : path (OneExit.ofSearch w) i s ≠ path (OneExit.ofSearch w') i s := hne
  obtain ⟨j, t, ht0, ht1, hfound⟩ :=
    path_wireless (OneExit.ofSearch w) (OneExit.ofSearch w') i s hne'
  refine ⟨j, t, ht0, ht1, ?_⟩
  rcases hfound with h | h
  · exact Or.inl ⟨ht1, found_native w hw j t h⟩
  · exact Or.inr ⟨ht1, found_native w' hw' j t h⟩

/-- All native admissibility clauses, each proved from the concrete paths. -/
theorem native_admissible :
    Compose.Admissible Models.parts_disk_three_wireless nativePlan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (3 : ℕ) = 3
    rfl
  · intro w hw r i
    change path (OneExit.ofSearch w) i 0 = w.start
    exact (path_physical.1 (OneExit.ofSearch w) i).trans (hw.2.2.1.2.2.1).symm
  · intro w _
    change MobilityMatters.Search.EqualSpeeds (fun i t => path (OneExit.ofSearch w) i t)
    exact path_physical.2.1 (OneExit.ofSearch w)
  · intro w hw r i t ht
    have hd : w.domain = MobilityMatters.Search.unitDisk := hw.2.2.1.2.1
    rw [hd]
    exact path_physical.2.2.1 (OneExit.ofSearch w) i t ht
  · intro w w' hw hw'
    exact native_commOk w w' hw hw'
  · intro w _
    change MobilityMatters.Search.NoFaults
      (fun i t => path (OneExit.ofSearch w) i t) w.hidden (nativePlan.reports w)
    intro i
    exact reports_reliable (γ := fun i t => path (OneExit.ofSearch w) i t)
      (fun _ _ => rfl) i
  · intro _ w r r' i t
    rfl
  · intro _ i
    rfl

/-- One strategy selected before the adversary chooses its world. -/
noncomputable def solver : Models.model_disk_three_wireless.Algo :=
  ⟨nativePlan, native_admissible⟩

/-- For every `Models.model_disk_three_wireless.World` `w`, the model admits `solver` at `w`: admissibility of `solver` reduces to `w.1.k = 3`, which is `team_eq w.1 w.2` for the underlying well-formed instance `w.1`. -/
theorem solver_admitted (w : Models.model_disk_three_wireless.World) :
    Models.model_disk_three_wireless.admits solver w := by
  change w.1.k = 3
  exact team_eq w.1 w.2

/-- For a well-formed instance `w`, every robot `i : Fin 3` is at the hidden point at the deadline: `nativePlan.γ w r i bound = w.hidden`, where the initial positions `r` do not enter the motion. This follows from `path_all_at_bound` and `actual_exit w hw`. -/
theorem native_all_at_bound (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_wireless w)
    (r : Fin 3 → ℝ) (i : Fin 3) :
    nativePlan.γ w r i bound = w.hidden := by
  change path (OneExit.ofSearch w) i bound = w.hidden
  exact (path_all_at_bound (OneExit.ofSearch w) i).trans (actual_exit w hw)

/-- For a `Models.model_disk_three_wireless.World` `w`, every robot `i : Fin 3` remains at the hidden point from the deadline on: if `bound ≤ t`, then `nativePlan.γ w.1 r i t = w.1.hidden`, where the initial positions `r` do not enter the motion. -/
theorem native_permanent (w : Models.model_disk_three_wireless.World)
    (r : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) (ht : bound ≤ t) :
    nativePlan.γ w.1 r i t = w.1.hidden :=
  (path_permanent (OneExit.ofSearch w.1) i ht).trans (actual_exit w.1 w.2)

/-- The original absolute-time task, on every well-formed native instance. -/
theorem nativeSolves (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_wireless w) :
    Models.parts_disk_three_wireless.goal.within Models.parts_disk_three_wireless.algorithm nativePlan w := by
  intro i _
  refine ⟨bound, bound_nonneg, le_rfl, w.hidden, ?_, ?_⟩
  · rw [exit_set w hw]
    exact Finset.mem_singleton_self _
  · exact native_all_at_bound w hw nativePlan.coins i

/-- For every `Models.model_disk_three_wireless.World` `w`, `solver` solves the model at `w`. This is `nativeSolves w.1 w.2`, unfolded to the `goal.within` form for `nativePlan` on the underlying instance `w.1`. -/
theorem solver_solves (w : Models.model_disk_three_wireless.World) :
    Models.model_disk_three_wireless.Solves solver w := by
  change Models.parts_disk_three_wireless.goal.within Models.parts_disk_three_wireless.algorithm nativePlan w.1
  exact nativeSolves w.1 w.2

/-- For every `Models.model_disk_three_wireless.World` `w`, the model goal holds for `solver` at `w`: unfolded, this is `nativePlan.k = w.1.k` together with `EvacuationAll nativePlan w.1`, obtained from `team_eq w.1 w.2` and `nativeSolves w.1 w.2`. -/
theorem solver_goal (w : Models.model_disk_three_wireless.World) :
    Models.model_disk_three_wireless.goal solver w := by
  change nativePlan.k = w.1.k ∧ EvacuationAll nativePlan w.1
  refine ⟨(team_eq w.1 w.2).symm, ?_⟩
  intro i hi
  obtain ⟨t, ht0, _, e, he, hpos⟩ := nativeSolves w.1 w.2 i hi
  exact ⟨t, ht0, e, he, hpos⟩

/-- The generated real measure is the constant deadline. -/
theorem solver_cost (w : Models.model_disk_three_wireless.World) :
    Models.model_disk_three_wireless.cost solver w = bound := by
  change nativePlan.dist.expect (fun _ => nativePlan.T) = bound
  exact SearchDistribution.expect_const _ bound

/-- A concrete admitted native instance, independently of universal correctness. -/
noncomputable def exampleWorld : Models.model_disk_three_wireless.World := by
  let e : OneExit := ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩
  refine ⟨{ SearchInstance.ofDisk e with k := 3 }, ?_⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  · change MobilityMatters.Problems.OneExit ({e.exit.pos} : Finset (EuclideanSpace ℝ (Fin 2)))
    simp [MobilityMatters.Problems.OneExit]
  · exact ⟨e.exit.onBoundary, rfl, rfl, by simp [SearchInstance.ofDisk]⟩
  · change (0 : ℕ) < 3
    omega
  · change (0 : ℕ) < 3
    omega
  · change (∅ : Finset ℕ).card ≤ 0
    simp
  · intro h
    cases h

/-- The survey's upper obligation over the actual generated model. -/
theorem source_upper :
    Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_three_wireless_0
      Models.model_disk_three_wireless Models.model_disk_three_wireless_assumptions := by
  refine ⟨solver, trivial, trivial, trivial, ?_, ⟨exampleWorld, solver_admitted exampleWorld⟩, ?_⟩
  · intro w
    change Models.model_disk_three_wireless.cost solver w ≤ (422 : ℝ) / 100
    rw [solver_cost w]
    exact le_of_lt bound_lt_422_div_100
  · intro w _
    exact solver_solves w

/-- The strict bound `< 4.22` the survey records. -/
theorem solver_cost_lt (w : Models.model_disk_three_wireless.World) :
    Models.model_disk_three_wireless.cost solver w < (422 : ℝ) / 100 := by
  rw [solver_cost w]
  exact bound_lt_422_div_100

/-- There is a single algorithm `a : Models.model_disk_three_wireless.Algo` with `Models.model_disk_three_wireless.agents a = 3` that, for every `Models.model_disk_three_wireless.World` `w`, is admitted at `w` and both solves and meets the goal there. The witness is `solver`, using `solver_admitted`, `solver_solves` and `solver_goal`. -/
theorem uniform_solver :
    ∃ a : Models.model_disk_three_wireless.Algo,
      Models.model_disk_three_wireless.agents a = 3 ∧
      ∀ w : Models.model_disk_three_wireless.World,
        Models.model_disk_three_wireless.admits a w ∧
        Models.model_disk_three_wireless.Solves a w ∧
        Models.model_disk_three_wireless.goal a w :=
  ⟨solver, rfl, fun w => ⟨solver_admitted w, solver_solves w, solver_goal w⟩⟩

/-- The uniform solver statement is witnessed by an actual instance: there exist an algorithm `a` and a `Models.model_disk_three_wireless.World` `w` such that `a` is admitted at `w`, solves the model at `w`, and meets the goal at `w`. The witnesses are `solver` and `exampleWorld`. -/
theorem nonvacuous :
    ∃ (a : Models.model_disk_three_wireless.Algo)
      (w : Models.model_disk_three_wireless.World),
      Models.model_disk_three_wireless.admits a w ∧
      Models.model_disk_three_wireless.Solves a w ∧
      Models.model_disk_three_wireless.goal a w :=
  ⟨solver, exampleWorld, solver_admitted exampleWorld, solver_solves exampleWorld,
    solver_goal exampleWorld⟩

#print axioms native_admissible
#print axioms solver_solves
#print axioms solver_goal
#print axioms source_upper
#print axioms solver_cost_lt
#print axioms uniform_solver
#print axioms nonvacuous

end MobilityMatters.Survey.EvacuationDisk.ThreeWireless.Assembled
