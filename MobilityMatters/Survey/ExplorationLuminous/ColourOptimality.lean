module

public import MobilityMatters.Survey.ExplorationLuminous.RingStopOneColour

@[expose] public section

/-!
# The colour optimality rows of `exploration-luminous`, for the team of the survey's note

On 5 Nov 2026 the claim generator restated the colour optimality rows of the family for the team
the survey's note names: `Claim M (Bound.exact t) (Bound.atMost (fun _ => c)) … ∧
QuestionOn M (fun _ => True) (Bound.exact t) (Bound.atMost (fun _ => c - 1)) …`.  The row of
`ring-fsync-perpetual` is `RingOneColour.optimal_colours_perpetual`.  This file proves the row
of `ring-fsync-stop`:

| obligation | theorem |
|---|---|
| `optimal_colours_ring_fsync_stop`: two colours, for three robots | `optimal_colours_stop` |

* the upper half: Algorithm 2 of [Ooshita2022Ring] (three robots, two colours) explores every
  ring `C_n`, `n ≥ 3`, and terminates (`algorithm2Ring_solves_all`);
* the lower half (`lb_colours_stop`): no algorithm with three robots and at most one colour
  explores every ring and terminates (`RingStopOneColour.three_robots_one_colour_not_term`,
  new: a far robot pins every robot, and a near pattern is Theorem 8's argument);
* the non-vacuity witness of the lower half (`ringStop_met`): Algorithm 2 meets the goal on the
  ring of six nodes, so the bound is about the colours and not about a model in which the goal
  is out of reach.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.ColourOptimality

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.PaperRing
open MobilityMatters.Survey.ExplorationLuminous.GeneratedRing
open MobilityMatters.Survey.ExplorationLuminous.RingStopOneColour

/-- **Three robots with one colour do not explore every ring and terminate — PROVED over the
generated model**: an algorithm with three robots and at most one colour fails on some ring of
sixteen nodes or more. -/
theorem lb_colours_stop :
    QuestionOn model_ring_fsync_stop (fun _ => True) (Bound.exact 3)
      (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite := by
  rintro ⟨alg, ha, hc, -, -, -, hall⟩
  have hk : (alg : RingAlgo).robots = 3 := ha ring6
  have hc1 : (alg : RingAlgo).colours ≤ 1 := hc ring6
  obtain ⟨n, hn, hnot⟩ := three_robots_one_colour_not_term alg hk hc1
  exact hnot (hall ⟨n, hn⟩ trivial trivial)

/-- **The non-vacuity witness** of `lb_colours_stop`: Algorithm 2 (three robots, two colours)
explores the ring of six nodes and terminates. -/
theorem ringStop_met : QuestionOn.Met model_ring_fsync_stop (fun _ => True) :=
  ⟨algorithm2Ring, ring6, trivial, trivial, algorithm2Ring_solves_all ring6.2⟩

/-- **The colour complexity of `ring-fsync-stop` is two, for three robots — PROVED over the
generated model** (as restated on 5 Nov 2026 for the team of the survey's note): Algorithm 2
(three robots, two colours) explores every ring and terminates, and no three-robot algorithm
with one colour does (`lb_colours_stop`, non-vacuous by `ringStop_met`). -/
theorem optimal_colours_stop :
    Claims.exploration_luminous.obligation_optimal_colours_ring_fsync_stop
      model_ring_fsync_stop model_ring_fsync_stop_assumptions :=
  ⟨⟨algorithm2Ring, fun _ => rfl, fun _ => le_rfl, trivial, trivial, ⟨⟨6, by norm_num⟩, trivial⟩,
    fun w _ => algorithm2Ring_solves_all w.2⟩, lb_colours_stop⟩

#print axioms lb_colours_stop
#print axioms ringStop_met
#print axioms optimal_colours_stop

end MobilityMatters.Survey.ExplorationLuminous.ColourOptimality
