module

public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Costs
public import MobilityMatters.Formalization.Claims.Evacuation.DiskThreeWireless
public import MobilityMatters.Survey.EvacuationDisk.DiskThreeWireless

@[expose] public section

/-!
# Three wireless robots: disk upper bound below 4.22

Algorithm A3 / Theorem 6 of Czyzowicz et al. (2014). Two robots scan opposite
fronts from the boundary points at angles `y` and `0`; the third scans the short
arc `[0, y]`, returns through the centre and moves radially toward the last
unsearched point. The finder is an actual trajectory witness at `D = 1 + offset`;
afterwards every robot follows a clamped unit-speed chord to the exit and stays.
The deadline `B = 3 + y + 1/200` is proved below `4.22` in `Bounds`. This is the
hand-written disk model; no lower bound or optimality is asserted.
-/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeWireless

open MobilityMatters.Formalization

theorem path_eq_baseline (w : OneExit) (i : Fin 3) {t : ℝ}
    (ht : t ≤ discoveryTime w) : path w i t = baseline i t := by
  rw [path, if_pos ht]

/-- Exit-dependent steering occurs only after an actual robot has found it. -/
theorem path_causal :
    ∀ w w' t, (∀ i, ¬ FoundExit path OneExit.exits w i t) →
      (∀ i, ¬ FoundExit path OneExit.exits w' i t) →
      ∀ i s, s ≤ t → path w i s = path w' i s := by
  intro w w' t hnot hnot' i s hst
  have before (v : OneExit) (hn : ∀ j, ¬ FoundExit path OneExit.exits v j t) :
      t < discoveryTime v := by
    by_contra h
    have ht : discoveryTime v ≤ t := le_of_not_gt h
    exact hn (finder v) ⟨discoveryTime v, discoveryTime_nonneg v, ht,
      v.exit, by simp [OneExit.exits], path_discovery v⟩
  rw [path_eq_baseline w i (hst.trans (le_of_lt (before w hnot))),
    path_eq_baseline w' i (hst.trans (le_of_lt (before w' hnot')))]

/-- Origin start, unit speed, disk containment and pre-discovery causality,
all proved from the concrete trajectories. -/
theorem path_physical : Physical path OneExit.exits (fun _ _ => 1) :=
  ⟨fun w i => path_origin w i (one_le_discoveryTime w),
    fun w i => path_speedBounded w i (one_le_discoveryTime w),
    fun w i _ ht => path_mem_unitDisk w i (one_le_discoveryTime w) ht, path_causal⟩

theorem path_wireless : WirelessComm path OneExit.exits := path_physical.wirelessComm

/-- All robots are simultaneously at the actual exit at the deadline. -/
theorem path_all_at_bound (w : OneExit) (i : Fin 3) : path w i bound = w.exit.pos :=
  path_eq_exit_of_arrival_le w i (budget w i)

/-- The clamped chords ensure permanent occupancy, not merely a visit. -/
theorem path_permanent (w : OneExit) (i : Fin 3) {t : ℝ} (ht : bound ≤ t) :
    path w i t = w.exit.pos :=
  path_eq_exit_of_arrival_le w i ((budget w i).trans ht)

noncomputable def strategy : UnitStrategy 3 OneExit OneExit.exits where
  γ := path
  T := bound
  physical := path_physical

theorem strategy_goal (w : OneExit) : GoalAll path OneExit.exits bound w := by
  intro i
  exact ⟨bound, bound_nonneg, le_rfl, w.exit, by simp [OneExit.exits],
    path_all_at_bound w i⟩

/-- Exact declared real cost plus a separate success proof. -/
theorem upper_real_exact :
    RClaim model_disk_three_wireless Bound.finite Bound.finite Bound.finite
      (RBound.exact bound) := by
  refine ⟨strategy, trivial, trivial, trivial, ?_,
    ⟨(⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩ : OneExit), trivial⟩, ?_⟩
  · intro w
    rfl
  · intro w _
    exact strategy_goal w

/-- Algorithm A3 / Theorem 6: the survey's upper-bound row, time `< 4.22`
(stated by the generator as `≤ 4.22`; the strict bound is `bound_lt_422_div_100`). -/
theorem source_upper :
    Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_three_wireless_0
      model_disk_three_wireless rfl := by
  obtain ⟨A, ha, hc, hb, ht, hsol⟩ := upper_real_exact
  refine ⟨A, ha, hc, hb, ?_, hsol⟩
  intro w
  have heq := ht w
  change model_disk_three_wireless.cost A w = bound at heq
  change model_disk_three_wireless.cost A w ≤ (422 : ℝ) / 100
  rw [heq]
  exact le_of_lt bound_lt_422_div_100

/-- The strict form recorded in the survey. -/
theorem cost_lt_422 (w : model_disk_three_wireless.World) :
    model_disk_three_wireless.cost strategy w < (422 : ℝ) / 100 :=
  bound_lt_422_div_100

theorem uniform_solver :
    ∃ A : model_disk_three_wireless.Algo, ∀ w : model_disk_three_wireless.World,
      model_disk_three_wireless.admits A w ∧ model_disk_three_wireless.Solves A w :=
  ⟨strategy, fun w => ⟨trivial, strategy_goal w⟩⟩

#print axioms path_physical
#print axioms path_wireless
#print axioms path_all_at_bound
#print axioms path_permanent
#print axioms source_upper
#print axioms cost_lt_422
#print axioms uniform_solver
end MobilityMatters.Survey.EvacuationDisk.ThreeWireless
