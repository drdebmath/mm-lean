module

public import MobilityMatters.Formalization.Bound.ObliviousExploration.RingExclusivePerpetual
public import MobilityMatters.Survey.ObliviousExploration.PeriodicBridge

@[expose] public section

/-!
# `ring-exclusive-perpetual`: the outstanding row of [DAngelo2015Unified] (hub task #906)

The generated row `obligation_DAngelo2015Unified_ring_exclusive_perpetual_2` is the **uniform**
`Claim M finite finite finite finite` over `Models.model_ring_exclusive_perpetual`: one program,
with one fixed team `k`, explores exclusively and perpetually every ring of `n > k ≥ 1` nodes
from **every** tower-free start, under every fair round schedule.

The source ([DAngelo2015Unified], HAL author version, Theorem 6, PDF p. 30; Theorem 7, p. 33)
states: from any exclusive and **rigid** start, Algorithm Ring Clear solves exclusive perpetual
exploration with `k` robots on any `n`-node ring, `n ≥ 9`, `4 < k < n - 3` (but for `n = 10`,
`k = 5`); Algorithm NminusThree does so with `n - 3` robots, `n ≥ 10`.

The generated statement is **false for a shape reason** (the analogue of the engine finding
GR-rwv-team for the terminating rows): every team `k ≥ 1` fails on the ring of `3 k` nodes from
the evenly spaced start (Lemma 1 of [Ilcinkas2019Exploration], `k ∣ n`, `2 k < n`;
`PeriodicBridge.native_task_fails_fixed`, in the exact generated model).  The source is not
contradicted: its starts are rigid, and the start class is not a parameter of the model's
instances (the start is the adversary's, quantified in the task under the tower-free policy).

| Source | Lean name | Status |
|---|---|---|
| generated row `obligation_DAngelo2015Unified_ring_exclusive_perpetual_2_at_model` | `not_obligation_DAngelo2015Unified_ring_exclusive_perpetual_2_at_model` | REFUTED WITH A WITNESS (shape reason: a uniform team on every ring and every tower-free start; the ring of `3 k` nodes) |
| [DAngelo2015Unified] Thm 6 (p. 30) and Thm 7 (p. 33), rigid starts, `4 < k < n - 3`, resp. `k = n - 3` | — | NOT STATED (rigid starts are not expressible as an instance class of this model) |

The model's exclusivity is still the run filter (engine finding GR-excl); the witness run of
`native_task_fails_fixed` is exclusive, so the refutation does not use the filter vacuously.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingExclusivePerpetualRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The ring of `3 k` nodes, for a team of `k ≥ 1` robots. -/
def tripleRing (k : ℕ) (hk : 0 < k) : ObliviousRingInstance := ⟨3 * k, by omega⟩

/-- Every program with at least one robot admits the ring of three times as many nodes. -/
theorem tripleRing_admitted (p : ObliviousRingProgram) (hk : 0 < p.robots) :
    Models.model_ring_exclusive_perpetual.admits p (tripleRing p.robots hk) :=
  ⟨hk, by show p.robots < 3 * p.robots; omega⟩

/-- **Lemma 1 of [Ilcinkas2019Exploration] at `n = 3 k`**: no program with `k ≥ 1` robots
explores the ring of `3 k` nodes exclusively and perpetually in the generated model. -/
theorem fails_on_tripleRing (p : ObliviousRingProgram) (hk : 0 < p.robots) :
    ¬ Models.model_ring_exclusive_perpetual.Solves p (tripleRing p.robots hk) :=
  PeriodicBridge.native_task_fails_fixed p (tripleRing p.robots hk)
    ⟨by show 3 ≤ 3 * p.robots; omega, hk, dvd_mul_left p.robots 3,
      by show 2 * p.robots < 3 * p.robots; omega⟩

/-- **The generated row `obligation_DAngelo2015Unified_ring_exclusive_perpetual_2` is false
over its own model** (shape reason): a program that admits some ring has `k ≥ 1` robots, admits
the ring of `3 k` nodes, and fails there. -/
theorem not_obligation_DAngelo2015Unified_ring_exclusive_perpetual_2_at_model :
    ¬ Claims.oblivious_exploration.obligation_DAngelo2015Unified_ring_exclusive_perpetual_2_at_model := by
  rintro ⟨alg, -, -, -, -, ⟨w, hw⟩, hall⟩
  have hk : 0 < (alg : ObliviousRingProgram).robots := hw.1
  exact fails_on_tripleRing alg hk (hall _ (tripleRing_admitted alg hk))

#print axioms not_obligation_DAngelo2015Unified_ring_exclusive_perpetual_2_at_model

end MobilityMatters.Survey.ObliviousExploration.RingExclusivePerpetualRemaining
