module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The robots on graphs: the precondition of a variant (S10)

A model **restricted to the instances and the teams of a precondition**: the survey states many of
its bounds under a precondition on the ring ("even `n`", "`k ∣ n`").  Moved verbatim from
`Assemble/GraphRobots.lean` on 13 Nov 2026 (full names unchanged): it is a combinator over
`Formalization.Model` and reads no axis, so a variant or a proof that restricts its model needs
this file and not the old engine.

Part of the split of the graph-robot engine by assumption (`ownscratch/assumption-split-2/`).
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Formalization

/-- **The model of a variant, restricted to the instances and the teams of a
precondition** (S10): the instances whose size satisfies `Q`, and the algorithms
admitted only on the instances where the pair (team, size) satisfies `P`.

The survey states many of its bounds under a precondition on the ring ("even `n`",
"`n = lcm(1, …, m)`") or on the team and the ring ("`k ∣ n`"); the Framework's
obligations of a variant are stated over *a* model of the variant, so the obligation
read over the restricted model is the survey's claim under its precondition, and not a
stronger one.  The generator writes the restricted models of the preconditions the survey
records (`scripts/generate_models.py`, `GRAPHROBOT_PRECONDITIONS`). -/
def restrictModel (M : Model) (Q : ℕ → Prop) (P : ℕ → ℕ → Prop) : Model where
  assumptions := M.assumptions
  World := {w : M.World // Q (M.size w)}
  Algo := M.Algo
  goal alg w := M.goal alg w.1
  Solves alg w := M.Solves alg w.1
  team w := M.team w.1
  size w := M.size w.1
  edges w := M.edges w.1
  degree w := M.degree w.1
  diameter w := M.diameter w.1
  labelSpace w := M.labelSpace w.1
  minLabel w := M.minLabel w.1
  agents := M.agents
  colours := M.colours
  bits alg w := M.bits alg w.1
  time alg w := M.time alg w.1
  cost alg w := M.cost alg w.1
  moves alg w := M.moves alg w.1
  movesBounded alg w := M.movesBounded alg w.1
  admits alg w := M.admits alg w.1 ∧ P (M.agents alg) (M.size w.1)

/-- A restricted model has the assumptions of the model: it is a model of the same
variant. -/
theorem restrictModel_assumptions (M : Model) (Q : ℕ → Prop) (P : ℕ → ℕ → Prop) :
    (restrictModel M Q P).assumptions = M.assumptions := rfl

end MobilityMatters.Assemble.GraphRobots
