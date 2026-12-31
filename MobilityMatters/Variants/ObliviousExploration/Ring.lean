module

public import MobilityMatters.Variants.ObliviousExploration.Model

@[expose] public section

/-!
# Oblivious exploration on rings, ASYNC, terminating

The survey variant has anonymous, deterministic, oblivious robots on an unoriented static ring,
strong multiplicity detection, a tower-free initial configuration, an asynchronous scheduler,
and the goal that every node is visited and all robots eventually stop. The survey model's
assumptions are checked in `Model.ring_assumptions_are_survey_record`. For the paper lower bounds,
the formalised results use the explicit `paperRing` model: every tower-free start is considered,
the protocol may depend on `n` and the team size as in the papers, and FSYNC executions witness
impossibility for the paper's stronger ASYNC scheduler.

| source (statement, page) | Lean name | status |
|---|---|---|
| Flocchini et al. 2013, Lemma 2.1, p. 7 | `flocchini_divisibility_impossibility` | PROVED |
| Flocchini et al. 2013, Theorem 4.1 part 2, p. 19 | `flocchini_logarithmic_lower_bound_lcm` | PROVED on `LcmFamily` |
| Lamani et al. 2010, Lemma 1, p. 4 | `lamani_four_robot_even_ring_impossibility` | PROVED for even `n ≥ 8` |
| Lamani et al. 2010, lower bound, p. 11; Flocchini et al. 2013, Lemma 2.1 | `lamani_five_robot_lower_bound_six_family` | PROVED on `SixFamily` |
| Model check for the five-robot bound | `Proofs.paperRingModel_sixFamily_nonvacuous` | PROVED |
| Flocchini et al. 2013, 17-robot algorithm; Lamani et al. 2010, five-robot algorithm | — | NOT FORMALISED in this file (nothing is stated); the generated-model file `Survey/ObliviousExploration/GeneratedRingUpper.lean` has no counterpart either (it proves only the three-robot rows 15, 16: `berard_claimOn`, `blin_claimOn`) |
| Devismes et al. 2013, three-robot lower bound | — | not stated in this module; the generated row is discharged in `Survey.ObliviousExploration.GeneratedRing.lb_devismes_ring` (see below) |

The logarithmic bound and five-robot lower bound are restricted to explicit infinite subfamilies;
they do not assert the same bounds for every ring size. The statements here use the explicit
synchronous paper model; this module proves nothing about the generated model `model_ring`.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) paper-model evidence, duplicated over the generated model by `GeneratedRing`**:
the proved paper-model theorems of this module are reached from the library root
(`MobilityMatters.lean`), and the generated rows of `oblivious-exploration/ring` are proved over
the exact generated model in other files. Generated counterparts:
`lamani_five_robot_lower_bound_six_family` ↔ `Survey.ObliviousExploration.GeneratedRing.lb_lamani_ring`,
`flocchini_logarithmic_lower_bound_lcm` ↔ `Survey.ObliviousExploration.GeneratedRing.lb_flocchini_ring`,
`flocchini_divisibility_impossibility` ↔ `Survey.ObliviousExploration.DivisibilityExport.obligation_ring`.
Records of `data/statement-catalogue.json`:

| catalogue record (`oblivious-exploration/ring/…`) | generated declaration | proof over `model_ring` | this module |
|---|---|---|---|
| `lower_bound/Flocchini2013Ring#6405ea…` | `obligation_lb_Flocchini2013Ring_ring_2` | `Survey.ObliviousExploration.DivisibilityExport.obligation_ring` | `flocchini_divisibility_impossibility` (paper model) |
| `lower_bound/Flocchini2013Ring#2f2c34…` | `obligation_lb_Flocchini2013Ring_ring_3` | `Survey.ObliviousExploration.GeneratedRing.lb_flocchini_ring` | `flocchini_logarithmic_lower_bound_lcm` (paper model, `LcmFamily`) |
| `lower_bound/Lamani2010Ring#7d5774…` | `obligation_lb_Lamani2010Ring_ring_1` | `Survey.ObliviousExploration.GeneratedRing.lb_lamani_ring` | `lamani_five_robot_lower_bound_six_family` (the row over `paperRing … SixFamily`), `lamani_four_robot_even_ring_impossibility` |
| `lower_bound/Devismes2013Probabilistic` | `obligation_lb_Devismes2013Probabilistic_ring_0` | `Survey.ObliviousExploration.GeneratedRing.lb_devismes_ring` | — |

Only the root `MobilityMatters.lean` imports this module.
-/

namespace MobilityMatters.Variants.ObliviousExploration.Ring

open MobilityMatters.Survey.ObliviousExploration.Proofs

/-- The axes recorded for the survey's ASYNC ring variant agree with its generated model. -/
theorem assumptions_match_survey : Model.ring.assumptions =
    Claims.oblivious_exploration.assumptions_ring :=
  Model.ring_assumptions_are_survey_record

/-- Flocchini et al., Lemma 2.1: when `k < n` and `k ∣ n`, oblivious robots cannot explore
the `n`-node ring and stop. -/
theorem flocchini_divisibility_impossibility {n k : ℕ} (hkn : k < n) (hdvd : k ∣ n) :
    ¬ MobilityMatters.Papers.Flocchini2013Ring.Explorable n k :=
  no_explore_of_dvd hkn hdvd

/-- Flocchini et al., Theorem 4.1 part 2: on `n = lcm(1,…,m)`, any exploring team has at least
`(log₂ n)/8` robots. This is the paper's infinite subfamily statement. -/
theorem flocchini_logarithmic_lower_bound_lcm {m k : ℕ}
    (hkn : k < Nat.lcmUpto m)
    (hexplore : MobilityMatters.Papers.Flocchini2013Ring.Explorable (Nat.lcmUpto m) k) :
    Nat.log2 (Nat.lcmUpto m) ≤ 8 * k :=
  log2_le_of_explorable_lcm hkn hexplore

/-- Lamani et al., Lemma 1: four robots cannot explore an even ring of size at least eight
and stop. -/
theorem lamani_four_robot_even_ring_impossibility {h : ℕ} (hh : 4 ≤ h) :
    ¬ MobilityMatters.Papers.Flocchini2013Ring.Explorable (2 * h) 4 :=
  MobilityMatters.Papers.Lamani2010Ring.lemma1 hh

/-- The surveyed five-robot lower bound on the infinite subfamily `SixFamily` (`n ≥ 12` and
`6 ∣ n`). Its paper-model instances permit four robots, and a permitted algorithm solves one
instance, so the lower bound is non-vacuous there. -/
theorem lamani_five_robot_lower_bound_six_family :
    Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_1
      (Model.paperRing (Claims.oblivious_exploration.assumptions_ring)
        SixFamily) rfl :=
  lb_agents_ring_lamani_sixFamily

end MobilityMatters.Variants.ObliviousExploration.Ring
