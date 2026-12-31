module

public import MobilityMatters.Variants.ObliviousExploration.Model

@[expose] public section

/-!
# Oblivious exploration on rings, SSYNC, terminating

The survey variant has anonymous, deterministic, oblivious robots on an unoriented static ring,
strong multiplicity detection, a tower-free start, an SSYNC scheduler, and terminating
exploration. The recorded axis values are checked by `Model.ringSsync_assumptions_are_survey_record`.
The lower-bound proofs use the explicit paper model: an FSYNC execution is a legal SSYNC
execution, so an impossibility for that sub-scheduler implies the SSYNC lower bound. The source
module records the scheduler inclusion and the different paper execution semantics.

| source (statement, page) | Lean name | status |
|---|---|---|
| Flocchini et al. 2013, Lemma 2.1, p. 7 | `flocchini_divisibility_impossibility` | PROVED |
| Flocchini et al. 2013, Theorem 4.1 part 2, p. 19 | `flocchini_logarithmic_lower_bound_lcm` | PROVED on `LcmFamily` |
| Lamani et al. 2010, Lemma 1, p. 4 | `lamani_four_robot_even_ring_impossibility` | PROVED for even `n ≥ 8` |
| Lamani et al. 2010, lower bound, p. 11; Flocchini et al. 2013, Lemma 2.1 | `lamani_five_robot_lower_bound_six_family` | PROVED on `SixFamily` |
| Flocchini et al. 2013 and Lamani et al. 2010, algorithms | — | STATED ONLY; algorithm correctness proofs are not formalised in the source modules |
| Devismes et al. 2013, three-robot lower bound | — | not stated in this module; the generated row is discharged in `Survey.ObliviousExploration.GeneratedRing.lb_devismes_ring_ssync` (see below) |

The logarithmic and five-robot bounds are proved on explicit infinite subfamilies, not every
ring size. As in the ASYNC module, the generated model is checked here only for its recorded
assumptions; this module proves nothing about `model_ring_ssync`.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) paper-model evidence** (relabelled 25 Nov 2026 from "(d) superseded as row
evidence", contract-99 finding 7): the generated lower-bound rows of `oblivious-exploration/ring-ssync`
are proved over the exact generated model in other files, and this module keeps their paper-model
versions. The result row `obligation_Lamani2010Ring_ring_ssync_0` is restated on odd `n > 7` with at
most 4 robots since hub task 99 (STATED ONLY).

| catalogue record (`oblivious-exploration/ring-ssync/…`) | generated declaration | proof over `model_ring_ssync` | this module |
|---|---|---|---|
| `lower_bound/Flocchini2013Ring#12572f…` | `obligation_lb_Flocchini2013Ring_ring_ssync_2` | `Survey.ObliviousExploration.DivisibilityExport.obligation_ring_ssync` | `flocchini_divisibility_impossibility` (paper model) |
| `lower_bound/Flocchini2013Ring#07606d…` | `obligation_lb_Flocchini2013Ring_ring_ssync_3` | `Survey.ObliviousExploration.GeneratedRing.lb_flocchini_ring_ssync` | `flocchini_logarithmic_lower_bound_lcm`, `flocchini_logarithmic_lower_bound_survey_lcm` (the row over `paperRing … LcmFamily`) |
| `lower_bound/Lamani2010Ring` | `obligation_lb_Lamani2010Ring_ring_ssync_1` | `Survey.ObliviousExploration.GeneratedRing.lb_lamani_ring_ssync` | `lamani_five_robot_lower_bound_six_family` (the row over `paperRing … SixFamily`), `lamani_four_robot_even_ring_impossibility` |
| `lower_bound/Devismes2013Probabilistic` | `obligation_lb_Devismes2013Probabilistic_ring_ssync_0` | `Survey.ObliviousExploration.GeneratedRing.lb_devismes_ring_ssync` | — |

Only the root `MobilityMatters.lean` imports this module.
-/

namespace MobilityMatters.Variants.ObliviousExploration.RingSsync

open MobilityMatters.Survey.ObliviousExploration.Proofs

/-- The SSYNC model's axes agree with the survey record. -/
theorem assumptions_match_survey : Model.ringSsync.assumptions =
    Claims.oblivious_exploration.assumptions_ring_ssync :=
  Model.ringSsync_assumptions_are_survey_record

/-- Flocchini et al., Lemma 2.1: a team of `k < n` with `k ∣ n` cannot explore and stop. -/
theorem flocchini_divisibility_impossibility {n k : ℕ} (hkn : k < n) (hdvd : k ∣ n) :
    ¬ MobilityMatters.Papers.Flocchini2013Ring.Explorable n k :=
  no_explore_of_dvd hkn hdvd

/-- Flocchini et al., Theorem 4.1 part 2 on `n = lcm(1,…,m)`. -/
theorem flocchini_logarithmic_lower_bound_lcm {m k : ℕ}
    (hkn : k < Nat.lcmUpto m)
    (hexplore : MobilityMatters.Papers.Flocchini2013Ring.Explorable (Nat.lcmUpto m) k) :
    Nat.log2 (Nat.lcmUpto m) ≤ 8 * k :=
  log2_le_of_explorable_lcm hkn hexplore

/-- Lamani et al., Lemma 1: four robots cannot explore and stop on an even ring of size at
least eight. -/
theorem lamani_four_robot_even_ring_impossibility {h : ℕ} (hh : 4 ≤ h) :
    ¬ MobilityMatters.Papers.Flocchini2013Ring.Explorable (2 * h) 4 :=
  MobilityMatters.Papers.Lamani2010Ring.lemma1 hh

/-- The five-robot lower bound discharged for the survey's SSYNC claim on `SixFamily`. -/
theorem lamani_five_robot_lower_bound_six_family :
    Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_ssync_1
      (Model.paperRing (Claims.oblivious_exploration.assumptions_ring_ssync)
        SixFamily) rfl :=
  lb_agents_ring_ssync_lamani_sixFamily

/-- The logarithmic lower bound discharged for the SSYNC survey claim on `LcmFamily`. -/
theorem flocchini_logarithmic_lower_bound_survey_lcm :
    Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_ssync_3
      (Model.paperRing (Claims.oblivious_exploration.assumptions_ring_ssync)
        LcmFamily) rfl :=
  lb_agents_ring_ssync_flocchini_lcmFamily

end MobilityMatters.Variants.ObliviousExploration.RingSsync
