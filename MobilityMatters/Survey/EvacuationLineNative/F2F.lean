module

public import MobilityMatters.Survey.EvacuationLineNative.Physical
public import MobilityMatters.Survey.Evacuation.Models.LineF2f
public import MobilityMatters.Survey.Evacuation.Models.Common
public import MobilityMatters.Survey.LinearSearch.Models.Common
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineF2f

@[expose] public section

/-!
# The existing synchronized doubling upper bound in the native line model

This is a model bridge, not a new algorithm or a new doubling analysis. The
algorithm is fixed before the world, has a fixed team and declares ratio nine.
Only `assemble.Solves` scales its task deadline by the exit distance; neither
admission, the untimed goal, the algorithm nor its real cost is changed here.

Scope: the native normalization is `D ≥ 1`, not every `D > 0`. Success means
arrival, with one simultaneous arrival witness for the whole team; these paths
do not stop permanently at the exit. The Baeza-Yates--Schott corollary is its
numerical existential upper bound, not a transcription of its fetch protocol.
No lower bound, optimality assertion or new counted survey claim is added.
-/

namespace MobilityMatters.Survey.EvacuationLine.Native.F2F

/-!
Stated over the parts of the composed engine since task 90 (16 Nov 2026): the statements about
the variant read `Models.parts_line_f2f` in place of `Models.axes_line_f2f` (`WellFormed`, `Admissible`, the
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

/-- Existing survey source keys, not new result identifiers. -/
def sourceCites : List String :=
  ["BaezaYates1995Parallel", "Chrobak2015GroupSearch"]

/-- The generated native model, without a restriction of its worlds. -/
noncomputable abbrev nativeModel : Model := Models.model_line_f2f

/-- Native packaging of the existing plane-valued trajectories and reliable
reports, not an independent algorithm or motion analysis. Its team and ratio do not depend on a world.
(Written as the embedded scalar program since task 90, 16 Nov 2026; it is the reference engine's
record `{k, speed := 1, senders := ∅, coins := 0, γ := doublingPlan, T := 9, reports :=
doublingReports}` by `rfl`, `RestateCheckCleanup.f2f_doublingPlanStrategy_eq`.) -/
noncomputable def doublingPlanStrategy (k : ℕ) : SearchStrategy :=
  nativePlan (DoublingAdapter.synchronizedPos k) 9

/-- This constructor is definitionally the scalar source program embedded by
`Plan`, including its reports, coins and declared ratio. -/
theorem source_program_identity (k : ℕ) :
    doublingPlanStrategy k =
      nativePlan (DoublingAdapter.synchronizedPos k) 9 := rfl

/-- Explicit trajectory identity with the source, for every world and coin. -/
theorem source_trajectory_identity (k : ℕ) (w : SearchInstance)
    (r : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    (doublingPlanStrategy k).γ w r i t =
      !₂[DoublingAdapter.synchronizedPos k (w.hidden 0) i t, 0] := rfl

/-- All original legal worlds remain in the model. -/
theorem native_world_semantics :
    nativeModel.World =
      {w : SearchInstance // WellFormed Models.parts_line_f2f w} := rfl

/-- World teams are positive, not fixed to the algorithm's team. -/
theorem world_team_positive (w : SearchInstance)
    (hw : WellFormed Models.parts_line_f2f w) : 0 < w.k := by
  have hteam : 1 ≤ w.k := hw.1
  exact Nat.succ_le_iff.mp hteam

/-- In particular the distance normalization is inherited, not strengthened. -/
theorem native_domain (w : SearchInstance)
    (hw : WellFormed Models.parts_line_f2f w) : Family.Domain.Line.meaning.ok w :=
  hw.2.2.1

/-- All eight admissibility clauses hold on ALL native legal worlds, including
worlds whose team differs from the fixed algorithm team. -/
theorem native_admissible (k : ℕ) (hk : 2 ≤ k) :
    Admissible Models.parts_line_f2f (doublingPlanStrategy k) := by
  rw [source_program_identity k]
  exact MobilityMatters.Survey.EvacuationLine.Native.native_admissible
    (DoublingAdapter.synchronizedPos k) 9 Models.parts_line_f2f rfl rfl rfl
    (by change 1 ≤ k; omega)
    (DoublingAdapter.synchronizedPos_origin k)
    (fun x i => DoublingAdapter.synchronizedPos_speed k x i)
    (by intro w w' _ _ _ r i s hne; exact (hne rfl).elim) rfl
    Model.Algorithm.Deterministic.admitsCoinFree

/-- One fixed admissible algorithm, chosen before the adversary's world. -/
noncomputable def solver (k : ℕ) (hk : 2 ≤ k) : nativeModel.Algo :=
  ⟨doublingPlanStrategy k, native_admissible k hk⟩

theorem solver_agents (k : ℕ) (hk : 2 ≤ k) :
    nativeModel.agents (solver k hk) = k := rfl

/-- Original admission is exactly world-team equality, not `True`. -/
theorem solver_admits_iff (k : ℕ) (hk : 2 ≤ k) (w : nativeModel.World) :
    nativeModel.admits (solver k hk) w ↔ w.1.k = k := Iff.rfl

/-- The native timed goal is an absolute arrival time bounded by ratio times
actual distance. The trajectories and coins are those of the ORIGINAL algorithm. -/
theorem native_solves_iff (a : nativeModel.Algo) (w : nativeModel.World) :
    nativeModel.Solves a w ↔
      ∀ i : Fin a.1.k, i.val ∉ w.1.faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ a.1.T * dist w.1.start w.1.hidden ∧
          ∃ e ∈ w.1.exits, a.1.γ w.1 a.1.coins i t = e := Iff.rfl

/-- Reuse the existing reach theorem once, then use the identical robot paths.
One time works simultaneously for every robot and every coin, on every native
world; there is no permanence assertion and no world-team equality hypothesis. -/
theorem simultaneous_arrival (k : ℕ) (hk : 2 ≤ k) (w : SearchInstance)
    (hw : WellFormed Models.parts_line_f2f w) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 9 * dist w.start w.hidden ∧
      ∀ (r : Fin k → ℝ) (i : Fin k),
        (doublingPlanStrategy k).γ w r i t = w.hidden := by
  have hd := native_domain w hw
  obtain ⟨t, ht0, ht9, hpos⟩ := MobilityMatters.Survey.LinearSearch.doubling_reaches (w.hidden 0) hd.2.1
  refine ⟨t, ht0, ?_, ?_⟩
  · rw [dist_start_hidden w hd.2.2.2.1 hd.1]
    exact ht9
  intro r i
  change (!₂[MobilityMatters.Survey.LinearSearch.doublingPos t, 0] :
    EuclideanSpace ℝ (Fin 2)) = w.hidden
  rw [hidden_eq_linePoint hd.1, hpos]

/-- The task-adjusted copy is used ONLY to read the deadline. -/
theorem native_taskWithin (k : ℕ) (hk : 2 ≤ k) (w : SearchInstance)
    (hw : WellFormed Models.parts_line_f2f w) :
    withinOf Models.parts_line_f2f
      (withDeadline (doublingPlanStrategy k) (Models.parts_line_f2f.goal.deadline
        Models.parts_line_f2f.domain Models.parts_line_f2f.speeds (doublingPlanStrategy k) w)) w := by
  obtain ⟨t, ht0, ht9, hpos⟩ := simultaneous_arrival k hk w hw
  intro i _
  refine ⟨t, ht0, ht9, w.hidden, (native_domain w hw).2.2.2.2, ?_⟩
  exact hpos (doublingPlanStrategy k).coins i

/-- Stronger than admitted-world success: the same solver succeeds on all native
worlds, even though only equal-team worlds are admitted by the model. -/
theorem solver_solves (k : ℕ) (hk : 2 ≤ k) (w : nativeModel.World) :
    nativeModel.Solves (solver k hk) w := by
  exact native_taskWithin k hk w.1 w.2

/-- The ORIGINAL untimed goal keeps its team-equality conjunct. -/
theorem solver_goal (k : ℕ) (hk : 2 ≤ k) (w : nativeModel.World)
    (hadmit : nativeModel.admits (solver k hk) w) :
    nativeModel.goal (solver k hk) w := by
  change k = w.1.k ∧ EvacuationAll (doublingPlanStrategy k) w.1
  refine ⟨((solver_admits_iff k hk w).mp hadmit).symm, ?_⟩
  obtain ⟨t, ht0, _, hpos⟩ := simultaneous_arrival k hk w.1 w.2
  intro i _
  exact ⟨t, ht0, w.1.hidden, (native_domain w.1 w.2).2.2.2.2,
    hpos (doublingPlanStrategy k).coins i⟩

/-- Real cost remains the expectation of the constant ratio NINE on every
world, not nine times distance, and not a natural-number ceiling. -/
theorem solver_cost (k : ℕ) (hk : 2 ≤ k) (w : nativeModel.World) :
    nativeModel.cost (solver k hk) w = (9 : ℝ) := by
  change (doublingPlanStrategy k).dist.expect (fun _ => (doublingPlanStrategy k).T) = 9
  exact SearchDistribution.expect_const _ 9

/-- Full native upper bound for EACH fixed source team `k ≥ 2`. Exactness is
only for the team size; the real competitive upper bound is `atMost 9`. -/
theorem nativeModelLineF2Fupper9 (k : ℕ) (hk : 2 ≤ k) :
    RClaim Models.model_line_f2f (Bound.exact k) Bound.finite Bound.finite
      (RBound.atMost 9) := by
  refine ⟨solver k hk, ?_, trivial, trivial, ?_, admits_line_instance _ _ _ (show 1 ≤ k by omega) (show 1 ≤ k by omega) rfl rfl trivial
    (fun h => nomatch h), ?_⟩
  · intro _
    exact solver_agents k hk
  · intro w
    change nativeModel.cost (solver k hk) w ≤ 9
    rw [solver_cost k hk w]
  · intro w _
    exact solver_solves k hk w

/-- The two-robot introductory source's generated upper obligation. This is a
corollary of the native solver, not a proof of its distinct fetch protocol. -/
theorem generatedClaims_BaezaYates1995Parallel_line_f2f_0 :
    Claims.evacuation.obligation_BaezaYates1995Parallel_line_f2f_0
      Models.model_line_f2f Models.model_line_f2f_assumptions := by
  obtain ⟨a, _, hc, hb, ht, hs⟩ := nativeModelLineF2Fupper9 2 (by decide)
  exact ⟨a, trivial, hc, hb, ht, hs⟩

/-- The best-source generated upper obligation; choose two robots only for this
finite-team corollary. The stronger theorem above exposes every `k ≥ 2`. -/
theorem generatedClaims_Chrobak2015GroupSearch_line_f2f_1 :
    Claims.evacuation.obligation_Chrobak2015GroupSearch_line_f2f_1
      Models.model_line_f2f Models.model_line_f2f_assumptions := by
  obtain ⟨a, _, hc, hb, ht, hs⟩ := nativeModelLineF2Fupper9 2 (by decide)
  exact ⟨a, trivial, hc, hb, ht, hs⟩

/-- Uniformity with the unchanged admission relation and untimed goal. -/
theorem uniform_solver (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : nativeModel.Algo,
      nativeModel.agents a = k ∧
      (∀ w : nativeModel.World, nativeModel.admits a w ↔ w.1.k = k) ∧
      (∀ w : nativeModel.World, nativeModel.Solves a w) ∧
      (∀ w : nativeModel.World, nativeModel.cost a w = 9) ∧
      ∀ w : nativeModel.World, nativeModel.admits a w → nativeModel.goal a w :=
  ⟨solver k hk, solver_agents k hk, solver_admits_iff k hk,
    solver_solves k hk, solver_cost k hk, solver_goal k hk⟩

/-- The original world type contains EVERY positive team, independently of the
team of any algorithm. No adapter submodel has been substituted. -/
theorem world_exists (m : ℕ) (hm : 0 < m) :
    ∃ w : nativeModel.World, w.1.k = m := by
  have hm1 : 1 ≤ m := Nat.succ_le_iff.mpr hm
  exact ⟨⟨instanceOf .line .one m, wellFormed_instanceOf Models.parts_line_f2f .line .one m hm1 hm1
    (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) trivial (fun h => nomatch h)⟩, rfl⟩

/-- Each fixed-team solver genuinely admits a legal world and solves it. -/
theorem nonvacuous (k : ℕ) (hk : 2 ≤ k) :
    ∃ w : nativeModel.World,
      w.1.k = k ∧ nativeModel.admits (solver k hk) w ∧
        nativeModel.Solves (solver k hk) w ∧ nativeModel.goal (solver k hk) w := by
  obtain ⟨w, hw⟩ := world_exists k (by omega)
  have ha := (solver_admits_iff k hk w).mpr hw
  exact ⟨w, hw, ha, solver_solves k hk w, solver_goal k hk w ha⟩

#print axioms native_admissible
#print axioms simultaneous_arrival
#print axioms nativeModelLineF2Fupper9
#print axioms generatedClaims_BaezaYates1995Parallel_line_f2f_0
#print axioms generatedClaims_Chrobak2015GroupSearch_line_f2f_1
#print axioms nonvacuous

end MobilityMatters.Survey.EvacuationLine.Native.F2F
