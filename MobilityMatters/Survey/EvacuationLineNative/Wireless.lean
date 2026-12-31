module

public import MobilityMatters.Survey.EvacuationLineNative.Physical
public import MobilityMatters.Survey.Evacuation.Models.LineWireless
public import MobilityMatters.Survey.Evacuation.Models.Common
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineWireless

@[expose] public section

/-!
# The existing cloned wireless upper bound in the native line model

For each fixed `k ≥ 2`, embed the source cloned paths with declared ratio three.
The generated model retains all its worlds, original admission, untimed goal
and real cost. Only the assembler's task-adjusted copy reads a distance-scaled
deadline. This is a model bridge for already counted upper rows, not a new
counted result, lower bound or optimality claim. Arrival is not permanence:
the source paths need not remain at the exit after their common arrival time.
-/

namespace MobilityMatters.Survey.EvacuationLine.Native.Wireless

/-!
Stated over the parts of the composed engine since task 90 (16 Nov 2026): the statements about
the variant read `Models.parts_line_wireless` in place of `Models.axes_line_wireless` (`WellFormed`, `Admissible`, the
domain condition and the task of the model), each checked equal to its reference text by `rfl` in
`Assemble/Search/RestateCheckCleanup.lean`.
-/

open Classical
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation

/-- Existing source identifiers, not additional survey claims. -/
def sourceCites : List String :=
  ["BaezaYates1995Parallel", "Bampas2019Speeds"]

/-- The full generated native model, not an adapter submodel. -/
noncomputable abbrev nativeModel : Model := Models.model_line_wireless

/-- One fixed team and ratio; neither is selected after seeing the world. -/
noncomputable def clonedPlanStrategy (k : ℕ) : SearchStrategy :=
  nativePlan (WirelessClonedUpper.clonedPos k) 3

/-- The embedded program is exactly the existing scalar program. -/
theorem source_program_identity (k : ℕ) :
    clonedPlanStrategy k = nativePlan (WirelessClonedUpper.clonedPos k) 3 := rfl

/-- For every fixed team size `k`, world `w`, coin assignment `r : Fin k → ℝ`,
robot `i` and time `t`, the embedded plan trajectory is the source cloned
position at the first coordinate of the hidden point, embedded in the plane:
`!₂[clonedPos k (w.hidden 0) i t, 0]`. The equality is definitional (`rfl`); it
holds for every `SearchInstance`, legal or not, and the coin assignment does
not affect the trajectory. No library theorem consumes it: the success
argument goes through `simultaneous_arrival` instead. -/
theorem source_trajectory_identity (k : ℕ) (w : SearchInstance)
    (r : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    (clonedPlanStrategy k).γ w r i t =
      !₂[WirelessClonedUpper.clonedPos k (w.hidden 0) i t, 0] := rfl

/-- Source success for every real exit, with no legal-instance restriction.
This reuses the existing numerical analysis, rather than repeating it. -/
theorem clonedGoal3 (k : ℕ) (x : ℝ) :
    MobilityMatters.Survey.EvacuationLine.GoalAll
      (WirelessClonedUpper.clonedPos k) 3 |x| x :=
  WirelessClonedUpper.cloned_goal k x

/-- The source supplies a single arrival deadline for the whole cloned team. -/
theorem all_at_deadline (k : ℕ) (x : ℝ) (i : Fin k) :
    WirelessClonedUpper.clonedPos k x i (3 * |x|) = x :=
  WirelessClonedUpper.cloned_all_at_deadline k x i

/-- The world type is unchanged. -/
theorem native_world_semantics :
    nativeModel.World =
      {w : SearchInstance // WellFormed Models.parts_line_wireless w} := rfl

/-- Legal worlds have any positive team, independently of the solver team. -/
theorem world_team_positive (w : SearchInstance)
    (hw : WellFormed Models.parts_line_wireless w) : 0 < w.k := by
  have hteam : 1 ≤ w.k := hw.1
  exact Nat.succ_le_iff.mp hteam

/-- In particular, keep the original horizontal domain, start and exit-set
membership, including the native normalization `1 ≤ |hidden 0|`. -/
theorem native_domain (w : SearchInstance)
    (hw : WellFormed Models.parts_line_wireless w) : Family.Domain.Line.meaning.ok w :=
  hw.2.2.1

/-- Both legal worlds are horizontal. Scalar causality therefore gives the
native wireless observation condition, including its actual-found witnesses. -/
theorem nativeCommOk (k : ℕ) (hk : 2 ≤ k)
    (w w' : SearchInstance)
    (hw : WellFormed Models.parts_line_wireless w)
    (hw' : WellFormed Models.parts_line_wireless w') :
    CommOk Models.axes_line_wireless.communication (clonedPlanStrategy k) w w' := by
  exact MobilityMatters.Survey.EvacuationLine.Native.native_wireless_comm
    (WirelessClonedUpper.clonedPos k) 3 (WirelessClonedUpper.cloned_causal hk)
    w w' (native_domain w hw).1 (native_domain w' hw').1

/-- All eight native admissibility fields on every legal world. The shared
physical constructor supplies origin, speeds, domain, faults and determinism;
wireless communication is supplied above, not by a trajectory-independence claim. -/
theorem native_admissible (k : ℕ) (hk : 2 ≤ k) :
    Admissible Models.parts_line_wireless (clonedPlanStrategy k) := by
  have hrobots : Models.parts_line_wireless.robots.ok k := by
    change 1 ≤ k
    omega
  exact MobilityMatters.Survey.EvacuationLine.Native.native_admissible
    (WirelessClonedUpper.clonedPos k) 3 Models.parts_line_wireless
    rfl rfl rfl hrobots (WirelessClonedUpper.cloned_zero k)
    (WirelessClonedUpper.cloned_speed k) (nativeCommOk k hk) rfl
    Model.Algorithm.Deterministic.admitsCoinFree

/-- An admissible native algorithm chosen before the adversary's world. -/
noncomputable def solver (k : ℕ) (hk : 2 ≤ k) : nativeModel.Algo :=
  ⟨clonedPlanStrategy k, native_admissible k hk⟩

/-- The admissible algorithm `solver k hk` has exactly `k` agents in the
generated native model, for every `k ≥ 2`. The hypothesis `hk` only supplies
admissibility through `native_admissible`; the count itself is definitional
(`rfl`). Used by `nativeModelLineWirelessUpper3`,
`nativeModelLineWirelessDeclaredCost3` and `uniform_solver` in this file, and
by `WirelessLower.native_nonvacuous`. -/
theorem solver_agents (k : ℕ) (hk : 2 ≤ k) :
    nativeModel.agents (solver k hk) = k := rfl

/-- Original admission is world-team equality, not universal admission. -/
theorem solver_admits_iff (k : ℕ) (hk : 2 ≤ k) (w : nativeModel.World) :
    nativeModel.admits (solver k hk) w ↔ w.1.k = k := Iff.rfl

/-- Only the task copy's deadline is adjusted. Original paths, coins, admission,
untimed goal and cost still belong to the original algorithm. -/
theorem native_solves_iff (a : nativeModel.Algo) (w : nativeModel.World) :
    nativeModel.Solves a w ↔
      ∀ i : Fin a.1.k, i.val ∉ w.1.faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ a.1.T * dist w.1.start w.1.hidden ∧
          ∃ e ∈ w.1.exits, a.1.γ w.1 a.1.coins i t = e := Iff.rfl

/-- Every robot, for every coin, is at the ACTUAL hidden exit at the SAME time
`3 * dist start hidden`. The world need not have the solver's team size.
No occupancy after this time is asserted. -/
theorem simultaneous_arrival (k : ℕ) (_hk : 2 ≤ k) (w : SearchInstance)
    (hw : WellFormed Models.parts_line_wireless w) :
    ∃ t : ℝ, t = 3 * dist w.start w.hidden ∧
      0 ≤ t ∧ t ≤ 3 * dist w.start w.hidden ∧ w.hidden ∈ w.exits ∧
      ∀ (r : Fin k → ℝ) (i : Fin k),
        (clonedPlanStrategy k).γ w r i t = w.hidden := by
  have hd := native_domain w hw
  have hdist : dist w.start w.hidden = |w.hidden 0| :=
    dist_start_hidden w hd.2.2.2.1 hd.1
  refine ⟨3 * dist w.start w.hidden, rfl,
    mul_nonneg (by norm_num) dist_nonneg, le_rfl, hd.2.2.2.2, ?_⟩
  intro r i
  change (!₂[WirelessClonedUpper.clonedPos k (w.hidden 0) i
    (3 * dist w.start w.hidden), 0] : EuclideanSpace ℝ (Fin 2)) = w.hidden
  rw [hdist, all_at_deadline k (w.hidden 0) i]
  exact (hidden_eq_linePoint hd.1).symm

/-- Success is read using the assembler's task-adjusted copy, not the original
ratio as an absolute deadline. Its trajectories and coins are unchanged. -/
theorem native_taskWithin (k : ℕ) (hk : 2 ≤ k) (w : SearchInstance)
    (hw : WellFormed Models.parts_line_wireless w) :
    withinOf Models.parts_line_wireless
      (withDeadline (clonedPlanStrategy k) (Models.parts_line_wireless.goal.deadline
        Models.parts_line_wireless.domain Models.parts_line_wireless.speeds (clonedPlanStrategy k) w)) w := by
  obtain ⟨t, _, ht0, ht3, hexit, hpos⟩ := simultaneous_arrival k hk w hw
  intro i _
  refine ⟨t, ht0, ht3, w.hidden, hexit, ?_⟩
  exact hpos (clonedPlanStrategy k).coins i

/-- Stronger than admitted-world success: the same fixed algorithm solves all
native legal worlds, including worlds with a different team field. -/
theorem solver_solves (k : ℕ) (hk : 2 ≤ k) (w : nativeModel.World) :
    nativeModel.Solves (solver k hk) w := by
  exact native_taskWithin k hk w.1 w.2

/-- The unchanged untimed goal retains team equality and hence is asserted
on admitted worlds. Its paths are those of the original algorithm. -/
theorem solver_goal (k : ℕ) (hk : 2 ≤ k) (w : nativeModel.World)
    (hadmit : nativeModel.admits (solver k hk) w) :
    nativeModel.goal (solver k hk) w := by
  change k = w.1.k ∧ EvacuationAll (clonedPlanStrategy k) w.1
  refine ⟨((solver_admits_iff k hk w).mp hadmit).symm, ?_⟩
  obtain ⟨t, _, ht0, _, hexit, hpos⟩ := simultaneous_arrival k hk w.1 w.2
  intro i _
  exact ⟨t, ht0, w.1.hidden, hexit, hpos (clonedPlanStrategy k).coins i⟩

/-- The real cost is the expectation of the constant declared ratio, on ALL
worlds. It is not a rounded time or the distance-scaled task deadline. -/
theorem solver_cost (k : ℕ) (hk : 2 ≤ k) (w : nativeModel.World) :
    nativeModel.cost (solver k hk) w = (3 : ℝ) := by
  change (clonedPlanStrategy k).dist.expect (fun _ => (clonedPlanStrategy k).T) = 3
  exact SearchDistribution.expect_const _ 3

/-- Exact team size and upper bound three, for every fixed source team. -/
theorem nativeModelLineWirelessUpper3 (k : ℕ) (hk : 2 ≤ k) :
    RClaim Models.model_line_wireless (Bound.exact k) Bound.finite Bound.finite
      (RBound.atMost 3) := by
  refine ⟨solver k hk, ?_, trivial, trivial, ?_, admits_line_instance _ _ _ (show 1 ≤ k by omega) (show 1 ≤ k by omega) rfl rfl trivial
    (fun h => nomatch h), ?_⟩
  · intro _
    exact solver_agents k hk
  · intro w
    change nativeModel.cost (solver k hk) w ≤ 3
    rw [solver_cost k hk w]
  · intro w _
    exact solver_solves k hk w

/-- Exactness describes this witness's DECLARED real cost, not optimality.
No native lower bound is inferred from the scalar model. -/
theorem nativeModelLineWirelessDeclaredCost3 (k : ℕ) (hk : 2 ≤ k) :
    RClaim Models.model_line_wireless (Bound.exact k) Bound.finite Bound.finite
      (RBound.exact 3) := by
  refine ⟨solver k hk, ?_, trivial, trivial, ?_, admits_line_instance _ _ _ (show 1 ≤ k by omega) (show 1 ≤ k by omega) rfl rfl trivial
    (fun h => nomatch h), ?_⟩
  · intro _
    exact solver_agents k hk
  · intro w
    exact solver_cost k hk w
  · intro w _
    exact solver_solves k hk w

/-- The introductory source's actual generated upper obligation; choose two
robots only for this finite-team corollary. -/
theorem sourceUpperBY1995_line_wireless_0 :
    Claims.evacuation.obligation_BaezaYates1995Parallel_line_wireless_0
      Models.model_line_wireless Models.model_line_wireless_assumptions := by
  obtain ⟨a, _, hc, hb, ht, hs⟩ := nativeModelLineWirelessUpper3 2 (by decide)
  exact ⟨a, trivial, hc, hb, ht, hs⟩

/-- The best source's actual generated upper obligation, again choosing two.
This does not add another counted upper row or assert native optimality. -/
theorem sourceBampas2019Speeds_line_wireless_1 :
    Claims.evacuation.obligation_Bampas2019Speeds_line_wireless_1
      Models.model_line_wireless Models.model_line_wireless_assumptions := by
  obtain ⟨a, _, hc, hb, ht, hs⟩ := nativeModelLineWirelessUpper3 2 (by decide)
  exact ⟨a, trivial, hc, hb, ht, hs⟩

/-- One fixed algorithm for every world, with the original admission and goal. -/
theorem uniform_solver (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : nativeModel.Algo,
      nativeModel.agents a = k ∧
      (∀ w : nativeModel.World, nativeModel.admits a w ↔ w.1.k = k) ∧
      (∀ w : nativeModel.World, nativeModel.Solves a w) ∧
      (∀ w : nativeModel.World, nativeModel.cost a w = 3) ∧
      ∀ w : nativeModel.World, nativeModel.admits a w → nativeModel.goal a w :=
  ⟨solver k hk, solver_agents k hk, solver_admits_iff k hk,
    solver_solves k hk, solver_cost k hk, solver_goal k hk⟩

/-- Every positive team occurs in the original native world type, not only
teams supported by this particular upper-bound construction. -/
theorem world_exists (m : ℕ) (hm : 0 < m) :
    ∃ w : nativeModel.World, w.1.k = m := by
  have hm1 : 1 ≤ m := Nat.succ_le_iff.mpr hm
  exact ⟨⟨instanceOf .line .one m, wellFormed_instanceOf Models.parts_line_wireless .line .one m hm1 hm1
    (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) trivial (fun h => nomatch h)⟩, rfl⟩

/-- Each fixed `k ≥ 2` solver really admits a legal instance and solves it,
with both the native timed task and original untimed goal. -/
theorem nonvacuous (k : ℕ) (hk : 2 ≤ k) :
    ∃ w : nativeModel.World,
      w.1.k = k ∧ nativeModel.admits (solver k hk) w ∧
        nativeModel.Solves (solver k hk) w ∧ nativeModel.goal (solver k hk) w := by
  obtain ⟨w, hw⟩ := world_exists k (by omega)
  have ha := (solver_admits_iff k hk w).mpr hw
  exact ⟨w, hw, ha, solver_solves k hk w, solver_goal k hk w ha⟩

#print axioms native_admissible
#print axioms nativeCommOk
#print axioms simultaneous_arrival
#print axioms nativeModelLineWirelessUpper3
#print axioms sourceUpperBY1995_line_wireless_0
#print axioms sourceBampas2019Speeds_line_wireless_1
#print axioms nonvacuous

end MobilityMatters.Survey.EvacuationLine.Native.Wireless
