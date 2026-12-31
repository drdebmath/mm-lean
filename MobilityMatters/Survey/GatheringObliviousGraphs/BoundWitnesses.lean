module

public import MobilityMatters.Formalization.Bound.GatheringObliviousGraphs.CompleteFsyncStrong
public import MobilityMatters.Formalization.Bound.GatheringObliviousGraphs.CompleteRr
public import MobilityMatters.Formalization.Bound.GatheringObliviousGraphs.HypercubeRr
public import MobilityMatters.Formalization.Bound.GatheringObliviousGraphs.RingRr
public import MobilityMatters.Formalization.Bound.GatheringObliviousGraphs.RingRrDistinct
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRDistance
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDistance

@[expose] public section

/-!
# Non-vacuity witnesses of twelve held `gathering-oblivious-graphs` rows (repair 3; hub task 969)

Repair 3 of the formalisation audit (Lean commit edd89f4e) credits a row on a class of
instances only with a proof that the class has a member that the variant's model admits for
some program: the generated statement
`Claims.gathering_oblivious_graphs.<row>_at_model_inhabited`
(`MobilityMatters/Formalization/Bound/GatheringObliviousGraphs/<Variant>.lean`,
`∃ alg w, M.admits alg w ∧ cls w`, Lean 64e4ee14).  Admission in these models does not read
the rule, so the program is the idle rule of each engine; the witnesses are:

* `complete_fsync_strong` (`initial = dispersed`, admission is an injective start):
  gatherable start `k3two` (two robots on `K₃`: `2 ≤ k < n`, `n − k = 1 < 2 = minFac k`,
  [Cicerone2021Gathering] Theorem 10); ungatherable start `k4two` (two robots on `K₄`:
  `minFac 2 = 2 ≤ 4 − 2`, Theorem 10); Fibonacci start `k5three` (`ℓ = 4`: `F₄ = 3` robots
  on `F₅ = 5` nodes, Theorem 16).
* `complete_rr` (`initial = arbitrary`): the occupancy `⟨3, {0, 1}⟩`, two robots on nodes
  `0, 1` of `K₃` (as `RowsCompleteRr.inhabited3`).
* `hypercube_rr` (`initial = arbitrary`): two antipodal robots on `Q₃`
  (`HypercubeAH.antipodal`, outside `U_H` by `HypercubeAH.antipodal_solvable`).
* `ring_rr`, `ring_rr_distinct` (the models exclude gathered starts): two robots at distance
  `3` on the 6-ring (`RingRRDistance.wD 0`, not gathered, injective, and in the solvable
  classes by `RingRRDistance.two_in_class`, `two_in_class_distinct`).

| Row (`Claims.gathering_oblivious_graphs.`, suffix `_at_model_inhabited`) | Witness | Status |
|---|---|---|
| `obligation_Cicerone2021Gathering_complete_fsync_strong_0` | `k3two` | PROVED |
| `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0` | `k4two` | PROVED |
| `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1` | `k5three` | PROVED |
| `obligation_lb_Cicerone2025Gathering_complete_rr_0` | `⟨3, {0, 1}⟩`, `k3two` | PROVED |
| `obligation_optimal_time_complete_rr` | `⟨3, {0, 1}⟩`, `k3two` | PROVED |
| `obligation_lb_Cicerone2025Gathering_hypercube_rr_1` | `antipodal 3` | PROVED |
| `obligation_Navarra2025Oblivious_ring_rr_0` | `wD 0` | PROVED |
| `obligation_lb_Navarra2025Oblivious_ring_rr_1` | `wD 0` | PROVED |
| `obligation_optimal_time_ring_rr` | `wD 0` | PROVED |
| `obligation_Navarra2025Oblivious_ring_rr_distinct_0` | `wD 0` | PROVED |
| `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1` | `wD 0` | PROVED |
| `obligation_optimal_time_ring_rr_distinct` | `wD 0` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.BoundWitnesses

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The idle rule on complete graphs (target: the robot's own node). -/
def idleC : CRule := ⟨fun _ _ => 0⟩

/-- The idle rule on hypercubes. -/
def idleH : HRule := ⟨fun _ _ => none⟩

/-- The idle rule on rings. -/
def idleR : UniformRingProgram := ⟨fun _ _ => .stay⟩

/-- Two robots on nodes `0, 1` of `K₃`. -/
def k3two : CInstance := ⟨3, le_rfl, 2, by norm_num, ![0, 1]⟩

/-- Two robots on nodes `0, 1` of `K₄`. -/
def k4two : CInstance := ⟨4, by norm_num, 2, by norm_num, ![0, 1]⟩

/-- Three robots on nodes `0, 1, 2` of `K₅`. -/
def k5three : CInstance := ⟨5, by norm_num, 3, by norm_num, ![0, 1, 2]⟩

theorem obligation_Cicerone2021Gathering_complete_fsync_strong_0_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_Cicerone2021Gathering_complete_fsync_strong_0_at_model_inhabited :=
  ⟨idleC, k3two, by show Function.Injective (![0, 1] : Fin 2 → Fin 3); decide,
    ⟨le_rfl, by show 2 < 3; norm_num, by
      show 3 - 2 < Nat.minFac 2
      rw [Nat.prime_two.minFac_eq]; norm_num⟩⟩

theorem obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0_at_model_inhabited :=
  ⟨idleC, k4two, by show Function.Injective (![0, 1] : Fin 2 → Fin 4); decide,
    ⟨le_rfl, Or.inr (by
      show Nat.minFac 2 ≤ 4 - 2
      rw [Nat.prime_two.minFac_eq])⟩⟩

theorem obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1_at_model_inhabited :=
  ⟨idleC, k5three, by show Function.Injective (![0, 1, 2] : Fin 3 → Fin 5); decide,
    ⟨4, le_rfl, by show 3 = Nat.fib 4; decide, by show 5 = Nat.fib 5; decide⟩⟩

/-- The occupancy `⟨3, {0, 1}⟩` of `K₃` has an admitted placement. -/
theorem occClass_complete_rr_admitted :
    ∃ i : (Σ n : ℕ, Finset (Fin n)), ∃ alg : Models.model_complete_rr.Algo,
      ∃ w : Models.model_complete_rr.World,
        Models.model_complete_rr.admits alg w ∧ Models.occClass_complete_rr i w :=
  ⟨⟨3, {0, 1}⟩, idleC, k3two, trivial, ⟨by decide, rfl, by decide⟩⟩

theorem obligation_lb_Cicerone2025Gathering_complete_rr_0_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_complete_rr_0_at_model_inhabited :=
  occClass_complete_rr_admitted

theorem obligation_optimal_time_complete_rr_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_complete_rr_at_model_inhabited :=
  occClass_complete_rr_admitted

theorem obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model_inhabited :=
  ⟨idleH, HypercubeAH.antipodal 3 le_rfl, trivial, HypercubeAH.antipodal_solvable 3 le_rfl⟩

/-- Two robots at distance `3` on the 6-ring: an admitted solvable start of `ring_rr`. -/
theorem solvableStart_ring_rr_admitted :
    ∃ alg : Models.model_ring_rr.Algo, ∃ w : Models.model_ring_rr.World,
      Models.model_ring_rr.admits alg w ∧ Models.solvableStart_ring_rr w :=
  ⟨idleR, RingRRDistance.wD 0, ⟨⟨rfl, trivial⟩, RingRRDistance.wD_not_gathered 0⟩,
    RingRRDistance.two_in_class 0⟩

theorem obligation_Navarra2025Oblivious_ring_rr_0_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_Navarra2025Oblivious_ring_rr_0_at_model_inhabited :=
  solvableStart_ring_rr_admitted

theorem obligation_lb_Navarra2025Oblivious_ring_rr_1_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_lb_Navarra2025Oblivious_ring_rr_1_at_model_inhabited :=
  solvableStart_ring_rr_admitted

theorem obligation_optimal_time_ring_rr_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_ring_rr_at_model_inhabited :=
  solvableStart_ring_rr_admitted

/-- The same start, one robot per node: an admitted solvable start of `ring_rr_distinct`. -/
theorem solvableStart_ring_rr_distinct_admitted :
    ∃ alg : Models.model_ring_rr_distinct.Algo, ∃ w : Models.model_ring_rr_distinct.World,
      Models.model_ring_rr_distinct.admits alg w ∧ Models.solvableStart_ring_rr_distinct w :=
  ⟨idleR, RingRRDistance.wD 0,
    ⟨⟨rfl, RingRRDistance.wD_injective 0⟩, RingRRDistance.wD_not_gathered 0⟩,
    RingRRDistance.two_in_class_distinct 0⟩

theorem obligation_Navarra2025Oblivious_ring_rr_distinct_0_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_Navarra2025Oblivious_ring_rr_distinct_0_at_model_inhabited :=
  solvableStart_ring_rr_distinct_admitted

theorem obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1_at_model_inhabited :=
  solvableStart_ring_rr_distinct_admitted

theorem obligation_optimal_time_ring_rr_distinct_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_ring_rr_distinct_at_model_inhabited :=
  solvableStart_ring_rr_distinct_admitted

end MobilityMatters.Survey.GatheringObliviousGraphs.BoundWitnesses
