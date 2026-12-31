module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.HypercubeRr
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDistance
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHClaim
public import MobilityMatters.Formalization.Bound.GatheringObliviousGraphs.HypercubeRr

@[expose] public section

/-!
# Rows of `gathering-oblivious-graphs/hypercube_rr` (hub task #773)

| source | Lean name | status |
|---|---|---|
| [Cicerone2025Gathering] Theorem 4 p.18 (algorithm `A_H`, corrected) | `obligation_Cicerone2025Gathering_hypercube_rr_0` | PROVED (bridge to `HypercubeAHClaim.cube_AH_claim`, #1158) |
| [Cicerone2025Gathering] Theorem 1 p.6, Corollary 1 p.8 | `obligation_lb_Cicerone2025Gathering_hypercube_rr_0` | LEFT OUT: FALSE as generated, refuted by `HypercubeP3Refute.refute_obligation_lb_0` (`P₃` on `Q₄` is gatherable) |
| [Cicerone2025Gathering] Lemma 1 p.4 (two robots on antipodal nodes) | `obligation_lb_Cicerone2025Gathering_hypercube_rr_1` | PROVED (bridge to `HypercubeAH.obligation_lb_Cicerone2025Gathering_hypercube_rr_1`, `HypercubeAHDistance.lean`; non-vacuous: `cube_AH_claim` solves the class) |
| survey optimality record (Theorem 4 + Lemma 1) | `obligation_optimal_time_hypercube_rr` | PROVED (`⟨cube_AH_claim, lb_1⟩`) |
| bound statement of row 0 (Theorem 4) | `obligation_Cicerone2025Gathering_hypercube_rr_0_at_model` | PROVED (via `_at_model_iff`) |
| non-vacuity of row 0 | `obligation_Cicerone2025Gathering_hypercube_rr_0_at_model_inhabited` | PROVED (`antipodalWitness`) |
| bound statement of row lb_1 (Lemma 1) | `obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model` | PROVED (via `_at_model_iff`) |
| non-vacuity of row lb_1 | `obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model_inhabited` | PROVED (`antipodalWitness`) |
| bound statement of the optimality row | `obligation_optimal_time_hypercube_rr_at_model` | PROVED (via `_at_model_iff`) |
| non-vacuity of the optimality row | `obligation_optimal_time_hypercube_rr_at_model_inhabited` | PROVED (`antipodalWitness`) |

**The row left out.** `obligation_lb_Cicerone2025Gathering_hypercube_rr_0` (no rule gathers every
placement of an occupancy in `U_H`) is false over `model_hypercube_rr`: the rule `u4` of
`HypercubeP3Refute.lean` gathers every placement of the three-node path `{e₀, 0, e₁}` of `Q₄` under
every round-robin order and every frame (`HypercubeP3Refute.refute_obligation_lb_0`, standard
axioms).  The proof of [Cicerone2025Gathering] Theorem 3 p.7 lets the adversary choose the moving
robot mid-run, which the fixed round-robin order (p.3) does not allow; Corollary 1 p.8 fails for
`P₃` on `Q₄` (proved here; `d > 4` is not proved) (user decision 10 Dec 2026: stay true to the paper's model, record the
refutation).  The `P₂` and full-cube shapes (Theorem 1) remain ungatherable for every `d`.

Declared deviations used (contract #267, approved): rows 0, lb_1 and optimal at
`instances := Models.solvableStart_hypercube_rr` (Theorem 4: `d ≥ 3`, the start not in `U_H`).
Readings: E3 (time = complete epochs before the gather round), E4 (frames `z ↦ p ⊕ π z`, chosen by
the adversary).  The printed `A_H` fails on the class 4.4 of Figure 6 (12 Nov 2026 simulation: the
two inner robots of a path of four occupied nodes swap for ever); the row asks for some rule, and
#1158 proves it for the corrected rule (the inner robot moves to its own end).  The lower bound
`lb_1` counts because a solver in the same model and class exists (`cube_AH_claim`).

**Bindings (hub task #3351).** Each proved row is restated at its bound model through
`Claims.gathering_oblivious_graphs.<row>_at_model_iff` (`Formalization/Bound/GatheringObliviousGraphs/HypercubeRr.lean`).
The three rows share the class `solvableStart_hypercube_rr`; one witness serves all three:
two robots on the antipodal nodes `000`, `111` of `Q_3` (`HypercubeAH.antipodal 3`, in the class
by `HypercubeAH.antipodal_solvable`: `d = 3`, the occupied nodes are not adjacent and not every node),
admitted by every rule (initial positions arbitrary).

Imports: the variant's model, assumptions and claims; `HypercubeAHDistance.lean` (this variant's
distance lemma file) and `HypercubeAHClaim.lean` (the finished #1158, algorithm `A_H`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RowsHypercubeRr

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **[Cicerone2025Gathering] Theorem 4**: algorithm `A_H` (corrected; #1158) gathers every start
of the class in `O(log n)` epochs. -/
theorem obligation_Cicerone2025Gathering_hypercube_rr_0 :
    Claims.gathering_oblivious_graphs.obligation_Cicerone2025Gathering_hypercube_rr_0
      Models.model_hypercube_rr Models.model_hypercube_rr_assumptions
      Models.solvableStart_hypercube_rr :=
  HypercubeAHClaim.cube_AH_claim

/-- **[Cicerone2025Gathering] Lemma 1**: `Ω(log n)` epochs on the class (two robots on antipodal
nodes of `Q_d`, for every rule). -/
theorem obligation_lb_Cicerone2025Gathering_hypercube_rr_1 :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_hypercube_rr_1
      Models.model_hypercube_rr Models.model_hypercube_rr_assumptions
      Models.solvableStart_hypercube_rr :=
  HypercubeAH.obligation_lb_Cicerone2025Gathering_hypercube_rr_1

/-- **The optimality row**: Theorem 4 (#1158) and Lemma 1 on the class, `Θ(log n)` epochs. -/
theorem obligation_optimal_time_hypercube_rr :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_hypercube_rr
      Models.model_hypercube_rr Models.model_hypercube_rr_assumptions
      Models.solvableStart_hypercube_rr :=
  ⟨HypercubeAHClaim.cube_AH_claim, HypercubeAH.obligation_lb_Cicerone2025Gathering_hypercube_rr_1⟩

/-! ## The rows at their bound model, and the witnesses of their class -/

/-- **The class `solvableStart_hypercube_rr` is inhabited**: two robots on the antipodal nodes
of `Q_3`, admitted by every rule (shared by the three rows). -/
theorem antipodalWitness :
    ∃ alg : Models.model_hypercube_rr.Algo, ∃ w : Models.model_hypercube_rr.World,
      Models.model_hypercube_rr.admits alg w ∧ Models.solvableStart_hypercube_rr w :=
  ⟨HypercubeAH.ahRule, HypercubeAH.antipodal 3 le_rfl, trivial,
    HypercubeAH.antipodal_solvable 3 le_rfl⟩

/-- Row 0 (Theorem 4) at its bound model. -/
theorem obligation_Cicerone2025Gathering_hypercube_rr_0_at_model :
    Claims.gathering_oblivious_graphs.obligation_Cicerone2025Gathering_hypercube_rr_0_at_model :=
  Claims.gathering_oblivious_graphs.obligation_Cicerone2025Gathering_hypercube_rr_0_at_model_iff.2
    obligation_Cicerone2025Gathering_hypercube_rr_0

/-- The class of row 0 is inhabited. -/
theorem obligation_Cicerone2025Gathering_hypercube_rr_0_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_Cicerone2025Gathering_hypercube_rr_0_at_model_inhabited :=
  antipodalWitness

/-- Row lb_1 (Lemma 1) at its bound model. -/
theorem obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model :=
  Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model_iff.2
    obligation_lb_Cicerone2025Gathering_hypercube_rr_1

/-- The class of row lb_1 is inhabited. -/
theorem obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model_inhabited :=
  antipodalWitness

/-- The optimality row at its bound model. -/
theorem obligation_optimal_time_hypercube_rr_at_model :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_hypercube_rr_at_model :=
  Claims.gathering_oblivious_graphs.obligation_optimal_time_hypercube_rr_at_model_iff.2
    obligation_optimal_time_hypercube_rr

/-- The class of the optimality row is inhabited. -/
theorem obligation_optimal_time_hypercube_rr_at_model_inhabited :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_hypercube_rr_at_model_inhabited :=
  antipodalWitness

end MobilityMatters.Survey.GatheringObliviousGraphs.RowsHypercubeRr
