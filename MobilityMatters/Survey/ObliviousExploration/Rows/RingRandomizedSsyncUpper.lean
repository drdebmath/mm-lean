module

public import MobilityMatters.Formalization.Bound.ObliviousExploration.RingRandomizedSsync
public import MobilityMatters.Survey.ObliviousExploration.Rows.Shared.RandomizedFourLarge

@[expose] public section
/-!
# Row of `ring-randomized-ssync`: four probabilistic robots explore every ring of more than 8 nodes

Hub task #6390; the row is stated over the generated model `Models.model_ring_randomized_ssync`
(audit #298, engine #829).

| Source | Lean | Status |
|---|---|---|
| [Devismes2013Probabilistic] (report RR-6838) Theorem 3, p. 23: four probabilistic robots explore every ring of `n > 8` nodes, fair SSYNC scheduler | `obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model` (through `four_robots_explore`) | PROVED |
| the same: termination in finite *expected* time (Theorem 3, p. 23) | -- | NOT FORMALISED (the model's goal is termination with probability 1) |
| the report's Algorithms 1-3, literally (pp. 17-22) | -- | NOT FORMALISED (see the deviations) |

No start and no ring size of the row is excluded.  The class is inhabited (the ring of nine nodes;
part of `ClaimOn`).

**Fairness, and the trap.**  The engine puts SSYNC fairness inside the event: against every
adaptive strategy, "the run is fair implies it explores" has probability 1.  A scheduler that is
fair only with probability 1, such as `Theorems/RingProbabilisticTime.lean`, `trap` (not fair on
every path, `trap_not_pathwise_fair`), is therefore a legal adversary here, and it bears on
rule 4(c) of the report's Phase I (proof of Lemma 7, p. 21).  This file neither uses that rule nor
decides whether the report's algorithm is correct in this model.  For the rule below the trap is
harmless: every move of a single robot lowers one potential, whatever the scheduler does.

**Declared deviations.**  The row asks for the existence of a program, and `program` is not a
transcription of Algorithm 1.
* Every move is a *Try to move* (one fair bit); some moves of the report are deterministic.
* Phase I: the longest hole grows, by its neighbours walking away from it, and symmetric
  configurations are left by one move.  The report has separate rules for 3-segments, 2-segments
  and isolated robots.
* Phase II is the report's: the inner robots of a 4-segment try to change places.  A tower may also
  come from two 2-segments at distance two.
* Phase III: both isolated robots walk towards each other through the hole without the tower; in
  the report only the tail of the arrow moves.
* The rule is stated by the holes that the view shows (`Four`, `Tail`); they are unique
  (`four_unique`) and shorter than `n`, so finding them is a finite search, but `act` is written
  with classical decidability.  The adversary chooses the orientations, so also the direction in a
  symmetric view.

**Proof.**
1. `Desc` lists the robots in the order of the ring with their holes `a, b, p, d`, `Tow` does it for
   one tower; `Desc.read_fwd`, `Desc.read_bwd`, `Tow.read` say what each robot does.
2. `Good.step`: whichever robots move, a configuration without a tower stays so, or it gets one
   tower and then only the hole between the two isolated robots may be unvisited (`meet`,
   `step_meet`); that hole shrinks until it is empty or both robots meet in its last node.
3. `Rk.drop`: a move of a single robot lowers the rank: `n + 2 (n - 4 - longest hole)`, plus one in a
   symmetric configuration, without a tower; the length of the hole with one tower; `0` with two.
4. `potential`: with `W = 16^(3n) - 16^(3n - rank)`, when a robot that tries to move is activated,
   the outcome "only this robot moves" (probability at least `1/16`) makes the mean of `W` drop.
   By `ae_eventually_not` there are almost surely finitely many such rounds, and in a fair run
   nobody tries to move from some round on; then every node is visited (`Good.done`).

**Files.**  The program and its proof are in `Rows/Shared/RandomizedFourLarge.lean` (same names and
namespace); this file has the row.
-/

namespace MobilityMatters.Survey.ObliviousExploration.Rows.RingRandomizedSsyncUpper

open MeasureTheory ProbabilityTheory Filter
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.RingRandomized
open MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync
  (bitsAt next OneBit trace_succ_next ae_eventually_not measurable_firstBit)

/-- **The survey row, over the generated model.** -/
theorem obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model :
    Claims.oblivious_exploration.obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model := by
  refine ⟨program, ?_, ?_, ?_, ?_, ⟨⟨9, by omega⟩, ⟨by decide, by decide⟩, by decide⟩, ?_⟩
  · exact fun _ => le_refl 4
  · trivial
  · trivial
  · trivial
  · exact fun w _ hw => four_robots_explore w hw

end MobilityMatters.Survey.ObliviousExploration.Rows.RingRandomizedSsyncUpper
