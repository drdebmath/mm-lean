module

public import MobilityMatters.Variants.ObliviousExploration.FiveSixNode
public import MobilityMatters.Survey.ObliviousExploration.RingSourceResults

@[expose] public section

/-!
# An admitted solved instance in the assembled terminating ring model

The six-node source solver is upgraded operationally from weak multiplicity
to exact counts, then restricted to the assembled SSYNC task. This proves
solvability of an actual admitted algorithm/world pair. It is not a solver
for every ring, or evidence for the unfinished arbitrary-size ASYNC theorem.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), non-vacuity witness only; proves no row. `admitted_solved_instance` is used by `Survey.ObliviousExploration.GeneratedRing.ring_ssync_met`, the non-vacuity witness of the generated SSYNC model `Models.model_ring_ssync` (it accompanies the lower-bound rows `GeneratedRing.lb_lamani_ring_ssync`, `lb_devismes_ring_ssync` and `lb_flocchini_ring_ssync`). It bears on record `oblivious-exploration/ring/result/Lamani2010Ring` (`Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_1`) only as the six-node instance. No theorem proves this row: it needs every ring size in the row's class, and the Block Module (Algorithms 1--2), phase composition and the arbitrary-size asynchronous transport are not formalized. Since hub task 99 (25 Nov 2026) the record `oblivious-exploration/ring-ssync/result/Lamani2010Ring` (`obligation_Lamani2010Ring_ring_ssync_0`) is the four-robot Exploration-odd row on odd `n > 7` (Appendix A, Algorithm 5, at most 4 robots); the five-robot Block Module results and the six-node instance lie outside its class and bound, so this file does not bear on it.
-/

namespace MobilityMatters.Variants.ObliviousExploration.FiveSixNative

open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

noncomputable def program : ObliviousRingProgram :=
  RingSourceResults.upgradeProgram FiveSixNode.program

theorem source_ssync (w : ObliviousRingInstance) (hn : w.n = 6) :
    SourceOperational.SourceRoundTask program w .strong Schedule.IsSSync .terminating := by
  exact MultiplicityBridge.task_upgrade (FiveSixNode.program.toAlgorithm w.n .weak)
    Schedule.IsSSync .terminating (FiveSixNode.source_ssync w hn)

/-- The six-node program solves the instance in the assembled SSYNC model.  The proof goes
through `SourceOperational.sourceRoundTask_implies_legacy_ssync`, a legacy route kept from
before hub task 139 (the legacy-engine retirement). -/
theorem native_ssync (w : ObliviousRingInstance) (hn : w.n = 6) :
    Models.model_ring_ssync.Solves program w := by
  exact SourceOperational.sourceRoundTask_implies_legacy_ssync
    (P := Models.parts_ring_ssync) (d := .strong) (kind := .terminating) rfl rfl rfl rfl rfl
    (source_ssync w hn)

theorem admitted_solved_instance :
    ∃ (p : Models.model_ring_ssync.Algo) (w : Models.model_ring_ssync.World),
      Models.model_ring_ssync.admits p w ∧ Models.model_ring_ssync.Solves p w := by
  refine ⟨program, ⟨6, by omega⟩, ?_, native_ssync _ rfl⟩
  change 0 < 5 ∧ 5 < 6
  omega

end MobilityMatters.Variants.ObliviousExploration.FiveSixNative
