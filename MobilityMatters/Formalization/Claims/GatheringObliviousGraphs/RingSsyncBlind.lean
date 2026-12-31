module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_ssync_blind` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringObliviousGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_oblivious_graphs
-- The survey's problem `gathering-oblivious-graphs`: Gathering by oblivious robots on graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring_ssync_blind
-- Variant "Rings, SSYNC, no multiplicity detection".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = none, network = ring, scheduler = ssync. -/
def assumptions_ring_ssync_blind : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "dispersed"), ("multiplicity", "none"), ("network", "ring"), ("scheduler", "ssync")]

/-- **Survey lower bound [Klasing2008Ring]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable multiplicities.
Preconditions: every $k \\ge 2$ and every ring, from some start with one robot per node (Proposition 2.1); stated for ASYNC, the adversary's schedules are semi-synchronous (not stated in the paper).
Stated per instance: for every team of two or more, every rule fails from every admitted start. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub task 269,
-- coordinator ruling of 23 Nov 2026): the team of the instance is the source's `k`, so the
-- precondition "every k ≥ 2 and every ring" is statable.  The row is the per-instance form
-- of the optimality row `obligation_optimal_time_ring_ssync_blind` (the same proposition, which
-- overlaps it): every rule fails from every admitted start of a team of two or more.  This is
-- STRONGER than [Klasing2008Ring] Proposition 2.1 p.33 (PDF p.7) ("If multiplicity detection is not
-- available then gathering any k > 1 robots is impossible on any ring"), whose adversary
-- chooses the hard start ("some start"); Klasing states it for ASYNC, and its adversary is
-- semi-synchronous, so it holds under SSYNC (not stated in the paper).
def obligation_lb_Klasing2008Ring_ring_ssync_blind_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_ssync_blind) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, (2 ≤ M.teamAt alg w) → ¬ M.Solves alg w

/-- **Survey optimality**: the measure `time` of the variant "Rings, SSYNC, no multiplicity detection" is impossible.  For every $k \\ge 2$. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- The precondition reads the team of the instance.
def obligation_optimal_time_ring_ssync_blind (M : Model) (hassumptions : M.assumptions = assumptions_ring_ssync_blind) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, (2 ≤ M.teamAt alg w) → ¬ M.Solves alg w

end ring_ssync_blind

end gathering_oblivious_graphs

end Claims
