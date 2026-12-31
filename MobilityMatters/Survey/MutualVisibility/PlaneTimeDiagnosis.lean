module

public import MobilityMatters.Assemble.Plane.Assumptions.PartsOf
public import MobilityMatters.Survey.MutualVisibility.Readiness

@[expose] public section

/-!
# Mutual visibility: two defects of the plane assembler, in Lean (the first one repaired)

The family `mutual-visibility` is assembled by `MobilityMatters.Assemble.Plane` since 5 Nov
2026 (`Survey/MutualVisibility/Models.lean`; its goal is read with its round by
`Assemble.Plane.mutualVisibilityFrom`, and the rows it carries are in
`Survey/MutualVisibility/Proofs.lean`).  Before that was done, two shapes of
the assembler must be repaired, because they make some rows of the family degenerate.
This file proved both defects over the assembled model **for every axes and every goal**,
so the diagnosis applied to the two families assembled today as well; the first defect
is repaired (5 Nov 2026), and the file now proves that the repair holds.  It is a
**diagnosis**, not a result: by the rule of the project, a refutation that comes from the
shape of a model is not a result, and none of these theorems discharges a row.

1. **The time was not measured — repaired 5 Nov 2026.**  The goal within the claimed time
   used to be `∃ T ≤ alg.timeBound, PlaneGoal.holdsRun goal e _`, with `T` absent from
   `holdsRun`, and the time measure was the bound the algorithm *declared*; so every claim
   with a finite time was a claim with the time `0`, hence `O(f)` for every `f`.  The
   theorems that proved it (`holdsWithin_iff`, `solves_withTimeZero`,
   `assemble_claim_time_free`, `assemble_claim_bigO_of_finite`) are **retired**: they are
   false for the repaired assembler.  The time is now measured on the runs
   (`Assemble.Plane.PlaneTimeBound`, `planeTime`): the least number of epochs of the round
   schedule (rounds, under FSYNC) after which every admitted run has met the goal and keeps
   it, with `timeBounded` false when there is no uniform bound.  What replaces the
   diagnosis (both stated in `Assemble/Plane/RestateCheck.lean` since 16 Nov 2026, with the
   legacy engine they are about): the time is not free (`time_not_free`, from
   `Assemble.Plane.assemble_twoFsync_not_time_zero`), and it is the true time of an
   algorithm (`time_measured`, from `assemble_twoFsync_time_eq_one`).  For this family the
   goal must still be written with its round (every robot sees every other one, no
   collision before, every robot stopped from `T` on) when its plane model is assembled:
   `PlaneGoal.holdsRunFrom` is where that reading goes.

2. **The size of an instance is bounded by the team of the algorithm**
   (`assemble_size_le_agents`, `assemble_not_needsOmegaTime_one`).  An algorithm of the
   assembled model carries its team (`Σ k, PlaneAlgo axes k`) and admits only the instances
   of that team, and the size of an instance is the number of distinct points of its start.
   So the `Ω(1)` time row of the family (`NeedsOmegaTime M (fun _ => 1)`, read by
   `Readiness.needsOmegaTime_one_iff` as "every solver admits instances of every size") is
   **false** in every assembled model in which some algorithm meets the goal.  The same
   fixed team makes the algorithm know `n`, which the family's colour lower bounds exclude
   ([DiLuna2017Mutual], §7: one colour does not suffice when `n` is **unknown**; with `n`
   known, oblivious robots suffice, Theorem 1.1(a)).  The repair: algorithms uniform in the
   team (one program for every `n`, admitting every instance), at least for this family.
-/

namespace MobilityMatters.Survey.MutualVisibility.PlaneTimeDiagnosis

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose (compose)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf)

/-! The two time theorems of this diagnosis, `time_not_free` and `time_measured`, are about the
legacy assembler's own two-robot FSYNC example (`twoFsyncAxes`, `twoFsyncGoal`,
`midpointPlaneAlgoIn`, `twoRobotWorld`, defined only in `Assemble/Plane.lean`).  Since 16 Nov 2026
(task 90) they are stated, with their names and statements unchanged, in the legacy-side check file
`Assemble/Plane/RestateCheck.lean`, which keeps the legacy engine as the reference; this file no
longer imports it.  The two theorems below are restated over the parts of the axes
(`compose axes goal (partsOf axes goal)`); each is proved equivalent to its legacy statement in
`RestateCheck.lean` (`PlaneTimeDiagnosis.*_restate`). -/

/-- **The size of an admitted instance is at most the team of the algorithm**: the size is
the number of distinct points of the start, and an algorithm admits only the instances of
its own team. -/
theorem assemble_size_le_agents (axes : PlaneAxes) (goal : PlaneGoal)
    (alg : (compose axes goal (partsOf axes goal)).Algo) (w : (compose axes goal (partsOf
        axes goal)).World)
    (hw : (compose axes goal (partsOf axes goal)).admits alg w) :
    (compose axes goal (partsOf axes goal)).size w ≤ (compose axes goal (partsOf axes
        goal)).agents alg := by
  show (Finset.univ.image w.1.2.start).card ≤ alg.1
  have hk : alg.1 = w.1.1 := hw
  calc (Finset.univ.image w.1.2.start).card ≤ (Finset.univ : Finset (Fin w.1.1)).card :=
        Finset.card_image_le
    _ = alg.1 := by rw [Finset.card_univ, Fintype.card_fin, hk]

/-- **The `Ω(1)` time row is false in every assembled plane model that has a solver**: a
refutation from the shape of the model (the fixed team), recorded so that the row is not
"proved" or "refuted" through it. -/
theorem assemble_not_needsOmegaTime_one (axes : PlaneAxes) (goal : PlaneGoal)
    (hsolver : ∃ alg : (compose axes goal (partsOf axes goal)).Algo,
      ∀ w, (compose axes goal (partsOf axes goal)).admits alg w → (compose axes goal (partsOf axes
          goal)).Solves alg w) :
    ¬ NeedsOmegaTime (compose axes goal (partsOf axes goal)) (fun _ => 1) :=
  Readiness.not_needsOmegaTime_one_of_bounded_size _ (assemble_size_le_agents axes goal)
    hsolver

end MobilityMatters.Survey.MutualVisibility.PlaneTimeDiagnosis
