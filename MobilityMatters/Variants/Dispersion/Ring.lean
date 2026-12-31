module

public import MobilityMatters.Variants.Dispersion.Model

@[expose] public section

/-!
# Variant `dispersion/ring`

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), results in the rooted-ring submodel. Catalogue records `dispersion/ring/lower_bound/Kshemkalyani2019Efficient` and `.../lower_bound/Augustine2018Tradeoffs`, rows `Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_ring_0` and `obligation_lb_Augustine2018Tradeoffs_ring_1`. Difference from the generated model `model_ring`: all agents start at one node here, while the generated model leaves the start to the adversary. Over `model_ring` both rows are proved independently, in `Survey/Dispersion/RingTimeLower.lean` (`obligation_lb_Kshemkalyani2019Efficient_ring_0_generated`) and `Survey/Dispersion/CountedMemoryLower.lean` (`obligation_lb_Augustine2018Tradeoffs_ring_1_nonvacuous`).

The survey variant is deterministic dispersion by distinct-ID agents with local
communication on a static anonymous ring, in synchronous rounds, with `1 ≤ k ≤ n`.
The goal is to reach a configuration with at most one agent per node, and the survey
model leaves the initial configuration to the adversary. The generated model and its
assumption check are `surveyRingModel` and `surveyRingModel_assumptions` in the shared
family model.

The cited lower-bound proofs use a paper-specific model with all agents initially at one
node. This is a valid worst-case subfamily, but it is not the entire survey model. Their
formal obligations are discharged over `rootedRingModel`; the ring cardinality argument
itself is stated below without a conditional hypothesis.

| source (statement, page) | Lean name | status |
|---|---|---|
| Kshemkalyani–Ali, Theorem 2.1, p. 5: from a rooted start on a ring, dispersion at round `T` requires `k ≤ 2T+1` | `theorem2_1_ring_cardinality` | PROVED |
| Kshemkalyani–Ali, Theorem 2.1, p. 5: `Ω(k)` rounds in the worst case | `kshemkalyani_time_lower_bound` | PROVED in the rooted ring submodel, with `k=n` witnesses |
| Augustine–Moses, Theorem 2, p. 6: `Ω(log k)` memory (the survey's `k=n` setting) | `augustine_memory_lower_bound` | PROVED in the rooted ring submodel, with `k=n` witnesses |
| Augustine–Moses, Theorem 3, p. 6: `Path-Ring-Tree-LogN` disperses rings in `O(n)` rounds | — | STATED ONLY; its full sweep and time proof are absent from the Lean development |
| Kshemkalyani et al., Theorem 8.1: arbitrary-start ring dispersion in `O(k)` rounds and `O(log(k+Δ))` bits | — | STATED ONLY; the general-graph algorithm is not formalised |

The witness `walkerAlgo` establishes non-vacuity of the rooted ring proof model and attains
the paper model's `k−1` round and `⌈log₂ k⌉` bit bounds. It is included as a mathematical
witness in the shared proof development, not attributed to either cited algorithm.

The 2018 Theorem 3 algorithm runs a counter through `2n` rounds, so it assumes knowledge of
`n`; the generated survey model does not record that knowledge. The existing
`prt_disperses` declaration of `Papers/Augustine2018Tradeoffs.lean` also omits the DFS sweep argument and the advertised time bound.
Accordingly this module does not treat that result as proved for the survey variant.
-/

namespace MobilityMatters.Variants.Dispersion.Ring

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Proofs

/-- The survey's two displayed worst-case ring lower bounds, in the faithful rooted-ring
model used in the cited proofs. -/
theorem kshemkalyani_time_lower_bound :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_ring_0
      (rootedRingModel Claims.dispersion.assumptions_ring AllRings) rfl :=
  obligation_lb_Kshemkalyani2019Efficient_ring_0_paperRing

/-- **Augustine–Moses, Theorem 2 (p. 6).** The `Ω(log k)` memory obligation, witnessed on
rooted rings with `k=n`; the paper-specific start restriction is explicit in the model. -/
theorem augustine_memory_lower_bound :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_ring_1
      (rootedRingModel Claims.dispersion.assumptions_ring AllRings) rfl :=
  obligation_lb_Augustine2018Tradeoffs_ring_1_paperRing

/-- **Kshemkalyani–Ali, Theorem 2.1 (p. 5).** Any successful run from a rooted start on the
`n`-node ring reaches `k` distinct nodes inside a radius-`T` ball, so `k ≤ 2T+1`. -/
theorem theorem2_1_ring_cardinality
    (A : RingAlgorithm) (w : RingInstance)
    (h : A.SolvesAt w.P w.k w.r) :
    w.k ≤ 2 * A.timeAt w.P w.k w.r + 1 := by
  exact paperRing_time_ge h

/-- **Non-vacuity witness.** The shared paper model's labelled walker disperses from every
rooted ring instance. This helper is proved in the family proof module and is not presented
as either cited paper's algorithm. -/
theorem rooted_ring_walker_solves (asm : Assumptions) (Fam : RingInstance → Prop) :
    ∀ w : {w : RingInstance // Fam w},
      (rootedRingModel asm Fam).Solves walkerAlgo w := by
  exact (paperRingModel_nonvacuous asm Fam).1

end MobilityMatters.Variants.Dispersion.Ring
