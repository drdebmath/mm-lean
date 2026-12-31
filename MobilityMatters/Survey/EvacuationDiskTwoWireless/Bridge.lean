module

public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Geometry
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.CostBound
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Motion
public import MobilityMatters.Formalization.Claims.Evacuation.DiskTwoWireless
public import MobilityMatters.Survey.EvacuationDisk.DiskTwoWireless

@[expose] public section

/-!
# Two wireless robots: disk upper bound 1 + 2π/3 + √3

The concrete opposite-boundary searches give an actual discovery witness at
D=1+theta. Only after discovery do trajectories depend on the hidden exit; they
follow unit-speed chords and stop there. Exact circle geometry and a proved
sine-concavity bound supply the deadline. No lower-bound or optimality theorem,
zero-memory implementation or general model equivalence is asserted. The
full-world generated-model export of this concrete strategy is in Assembled.
-/
namespace MobilityMatters.Survey.EvacuationDisk.TwoWireless

open MobilityMatters.Formalization

/-- Exit-dependent steering occurs only after an actual robot has found it.
For every earlier history time both instances share the same baseline. -/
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

/-- Concrete physical constraints, with all geometric discovery premises
proved rather than supplied as hypotheses to the final strategy. -/
theorem path_physical : Physical path OneExit.exits (fun _ _ => 1) :=
  ⟨path_zero, fun w i => path_speedBounded w i (one_le_discoveryTime w),
    fun w i _ ht => path_mem_unitDisk w i (one_le_discoveryTime w) ht, path_causal⟩

theorem path_wireless : WirelessComm path OneExit.exits := path_physical.wirelessComm

/-- The actual chord arrival schedule is bounded by the exact source constant. -/
theorem arrival_le_bound (w : OneExit) (i : Fin 2) :
    discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos ≤ bound := by
  have hc := dist_baseline_discovery_le w i
  have ha := one_add_angle_cost_le_bound (theta_nonneg w) (theta_le_pi w)
  unfold discoveryTime at hc ⊢
  linarith

/-- All robots are simultaneously at the actual exit at the deadline. -/
theorem path_all_at_bound (w : OneExit) (i : Fin 2) : path w i bound = w.exit.pos :=
  path_eq_exit_of_arrival_le w i (arrival_le_bound w i)

/-- The clamped chords ensure permanent occupancy, not merely a visit. -/
theorem path_permanent (w : OneExit) (i : Fin 2) {t : ℝ} (ht : bound ≤ t) :
    path w i t = w.exit.pos :=
  path_eq_exit_of_arrival_le w i ((arrival_le_bound w i).trans ht)

noncomputable def strategy : UnitStrategy 2 OneExit OneExit.exits where
  γ := path
  T := bound
  physical := path_physical

theorem strategy_goal (w : OneExit) : GoalAll path OneExit.exits bound w := by
  intro i
  exact ⟨bound, le_of_lt bound_pos, le_rfl, w.exit,
    by simp [OneExit.exits], path_all_at_bound w i⟩

/-- This is exact declared real cost plus a separate success proof, not a
claim that every exit realizes this evacuation time. -/
theorem upper_real_exact :
    RClaim model_disk_two_wireless Bound.finite Bound.finite Bound.finite (RBound.exact bound) := by
  refine ⟨strategy, trivial, trivial, trivial, ?_,
    ⟨(⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩ : OneExit), trivial⟩, ?_⟩
  · intro w
    rfl
  · intro w _
    exact strategy_goal w

/-- Algorithm A2 / Theorem 3: the exact real source upper-bound row. -/
theorem source_upper :
    Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_two_wireless_0
      model_disk_two_wireless rfl := by
  obtain ⟨A, ha, hc, hb, ht, hsol⟩ := upper_real_exact
  refine ⟨A, ha, hc, hb, ?_, hsol⟩
  intro w
  have heq := ht w
  change model_disk_two_wireless.cost A w = bound at heq
  change model_disk_two_wireless.cost A w ≤ 1 + 2 * Real.pi / 3 + Real.sqrt 3
  rw [heq]
  exact le_rfl

theorem uniform_solver :
    ∃ A : model_disk_two_wireless.Algo, ∀ w : model_disk_two_wireless.World,
      model_disk_two_wireless.admits A w ∧ model_disk_two_wireless.Solves A w :=
  ⟨strategy, fun w => ⟨trivial, strategy_goal w⟩⟩

#print axioms path_not_found_before
#print axioms angle_cost_le
#print axioms path_physical
#print axioms path_wireless
#print axioms path_all_at_bound
#print axioms path_permanent
#print axioms source_upper
#print axioms uniform_solver
end MobilityMatters.Survey.EvacuationDisk.TwoWireless
