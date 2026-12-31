module

public import MobilityMatters.Survey.MutualVisibility.CrashSsync.Program
public import MobilityMatters.Formalization.Bound.MutualVisibility.CrashSsync

@[expose] public section

/-!
# Mutual visibility, lights, mobility faults, SSYNC, movement budget: the rows of [Shukla2026BudgetConstrained]

Hub task #7034.  The rows `obligation_Shukla2026BudgetConstrained_crash_ssync_0` and
`obligation_optimal_colours_crash_ssync` over the hand-written model `model_crash_ssync`
(`CrashSsyncModel.lean`, #6908), from `CrashSsync.shukla_theorem1` (`CrashSsync/Program.lean`, #7029).

**The statement** is [Shukla2026BudgetConstrained] Theorem 1, p. 20: at most 12 colours and `O(n)`
epochs, for `n ≥ 3` opaque robots with a common reference point `P*`, a movement budget, non-rigid
fair SSYNC and any number of mobility faults.

**The program is ours, not the printed one.**  `beaconProg` uses 4 colours, moves every robot at most
3 times and needs `3k + 1` epochs for `k` robots.  The printed algorithm (pp. 7-15) is NOT STATED.  Its
printed rules fail in two ways, G1 and G2 in the docstring of `CrashSsyncModel.lean`; this was found by
hand and by simulation and is not proved in Lean.

| source | Lean name | status |
|---|---|---|
| row `obligation_Shukla2026BudgetConstrained_crash_ssync_0` at `model_crash_ssync` (12 colours, `O(n)` epochs) | `obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model_proof` | PROVED, by our program |
| row `obligation_optimal_colours_crash_ssync` at `model_crash_ssync` (12 colours suffice, one does not) | `obligation_optimal_colours_crash_ssync_at_model_proof` | PROVED; the lower half is `cs_lb_row` (#6908, own argument through mobility faults) |
| (ours) 4 colours, and every instance is solved | `beaconProg_four_colours_solves` | PROVED |
| (ours) `3k + 1` epochs suffice on every instance | `beaconProg_timeBound` | PROVED |
| (ours) at most 3 moves per robot; the source: at most 4, Lemma 10, p. 15 | `CrashSsync.moves` | PROVED (imported, #7029) |
| non-vacuity: an admitted instance with at least 3 robots, solved within the colour bound | `obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model_inhabited` | PROVED |
| non-vacuity of both halves; for the lower half, a one-colour program that solves an instance | `obligation_optimal_colours_crash_ssync_at_model_inhabited` | PROVED |
| the printed algorithm, pp. 7-15, and its failures G1 and G2 | none | NOT STATED |
| [DiLuna2017Mutual] Section 7, p. 55: one colour does not suffice without faults | none | NOT STATED |
| the exact minimum number of colours | none | NOT STATED (open here) |

**Readings of the model on which the result rests** (approved in #6908):
* every robot terminates, faulty ones too; the lower half needs this, and the upper half is stronger
  than the problem definition (p. 6), which asks only for sight;
* a robot sees its own light;
* `P*` and the robot's own remaining budget are part of every Look.

**What the optimality row does not say.**  The bounds do not meet.  At this model 4 colours suffice
and one does not, so the exact minimum is 2, 3 or 4 and stays open.  The row itself records only the
interval from 2 to 12.

**Exclusions**: none beyond the instances of the source (`n ≥ 3`, p. 6; distinct starts; `P*` outside the
initial hull, p. 5).  **Declared deviations**: those of the model file, none new.
-/

namespace MobilityMatters.Survey.MutualVisibility.RowsCrashSsync

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.CrashSsync

/-! ## The stronger result, for the program `beaconProg` -/

/-- **`3k + 1` epochs suffice** for `beaconProg` on every instance with `k` robots, under all
mobility faults, schedules, frames and non-rigid stops. -/
theorem beaconProg_timeBound (w : CSWorld) : CSTimeBound beaconProg w (3 * w.k + 1) := by
  intro a ha T hE
  obtain ⟨u, v, h1, h2, h3⟩ := bp_last_epoch hE
  have hu := progress w a ha u h1
  have hall : ∀ i, bpCol w a T i = 3 := fun i => by
    have := bp_col_mono (a := a) (h2.1.trans h3) i
    have := bp_col_le (a := a) T i
    have := hu i
    omega
  exact ⟨disjointPaths w a ha, budget w a ha, termination w a ha u v hu h2 T h3,
    finalSight w a ha T hall⟩

/-- **Four colours suffice**: `beaconProg` has 4 colours and solves every instance.  The source
([Shukla2026BudgetConstrained] Theorem 1, p. 20) uses 12. -/
theorem beaconProg_four_colours_solves : beaconProg.c = 4 ∧ ∀ w, CSSolves beaconProg w := by
  refine ⟨rfl, fun w a ha => ?_⟩
  obtain ⟨T, hE⟩ := exists_epochsBetween (σ := a.active) (fun i t => ha.2.1 i t) (3 * w.k + 1) 0
  exact ⟨T, beaconProg_timeBound w a ha T hE⟩

/-! ## The rows -/

/-- **The row of [Shukla2026BudgetConstrained] Theorem 1, p. 20**: at most 12 colours and `O(n)`
epochs for all `n ≥ 3`, with any number of mobility faults.  Proved by our program `beaconProg`, not
by the printed algorithm. -/
theorem obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model_proof :
    Claims.mutual_visibility.obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model :=
  cs_row_of_theorem1 shukla_theorem1

/-- **The colour row**: 12 colours suffice, and no program with at most one colour solves every
instance.  The exact minimum is open (2, 3 or 4, by `beaconProg_four_colours_solves`). -/
theorem obligation_optimal_colours_crash_ssync_at_model_proof :
    Claims.mutual_visibility.obligation_optimal_colours_crash_ssync_at_model :=
  cs_optimal_of_theorem1 shukla_theorem1

/-! ## Non-vacuity -/

/-- The class of the upper row is met: the model admits the triangle `csTriW` for `beaconProg`, it has
at least 3 robots, and the program has at most 12 colours and solves it. -/
theorem obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model_inhabited :
    ∃ (alg : model_crash_ssync.Algo) (w : model_crash_ssync.World), model_crash_ssync.admits alg w ∧
      3 ≤ model_crash_ssync.team w ∧ model_crash_ssync.colours alg ≤ 12 ∧
      model_crash_ssync.Solves alg w :=
  ⟨beaconProg, csTriW, trivial, csTriW.three, show 4 ≤ 12 by norm_num,
    beaconProg_four_colours_solves.2 csTriW⟩

/-- The classes of both halves of the colour row are met.  For the lower half, the one-colour program
`csHaltNow` is admitted on the triangle and solves it, so one colour fails on the class of all
instances and not on every single one. -/
theorem obligation_optimal_colours_crash_ssync_at_model_inhabited :
    (∃ (alg : model_crash_ssync.Algo) (w : model_crash_ssync.World), model_crash_ssync.admits alg w ∧
      3 ≤ model_crash_ssync.team w ∧ model_crash_ssync.colours alg ≤ 12 ∧
      model_crash_ssync.Solves alg w) ∧
    ∃ (alg : model_crash_ssync.Algo) (w : model_crash_ssync.World), model_crash_ssync.admits alg w ∧
      model_crash_ssync.colours alg ≤ 1 ∧ model_crash_ssync.Solves alg w :=
  ⟨obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model_inhabited,
    csHaltNow, csTriW, trivial, le_rfl, csHaltNow_solves⟩

end MobilityMatters.Survey.MutualVisibility.RowsCrashSsync
