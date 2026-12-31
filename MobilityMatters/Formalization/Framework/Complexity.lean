module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The agent and colour complexity of a family

Split from `Formalization/Framework.lean` on 12 Nov 2026 so that a family depends only on the
shapes it uses; `Framework.lean` imports every part.  A new shape goes into a new small file,
never into `Framework/Core.lean`.
-/

namespace MobilityMatters.Formalization

/-- **The colour complexity** of a family is `c` when some algorithm with at most `c`
colours admits an instance and meets the goal in every instance it admits (the upper half
carries the inhabitation guard of `Claim`), and no algorithm that meets the goal in every
instance uses fewer.  This is what the survey means when it records a measure as "tight". -/
def ColourComplexityIs (M : Model) (c : ℕ) : Prop :=
  (∃ alg : M.Algo, M.colours alg ≤ c ∧ (∃ w : M.World, M.admits alg w) ∧
    ∀ w : M.World, M.admits alg w → M.Solves alg w) ∧
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) → c ≤ M.colours alg

/-- **The agent complexity** of a family, likewise. -/
def AgentComplexityIs (M : Model) (c : ℕ) : Prop :=
  (∃ alg : M.Algo, M.agents alg ≤ c ∧ (∃ w : M.World, M.admits alg w) ∧
    ∀ w : M.World, M.admits alg w → M.Solves alg w) ∧
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) → c ≤ M.agents alg

/-- **The agent complexity on a class of instances** `P` (12 Nov 2026): some algorithm with at
most `c` agents meets the goal on every admitted instance of `P` (and admits one), and every
algorithm that admits an instance of `P` and meets the goal on all of them has at least `c`
agents.  The guard `∃ w, P w ∧ M.admits alg w` keeps out the programs that admit no instance of
the class (a team of zero robots), which would otherwise meet the goal vacuously.  It states a
question the survey asks for a class of sizes ("when `n` is a multiple of 5").  As for
`AgentComplexityIs`, a "how many" question counts only with an explicit value `c` (AGENTS.md). -/
def AgentComplexityIsOn (M : Model) (P : M.World → Prop) (c : ℕ) : Prop :=
  (∃ alg : M.Algo, M.agents alg ≤ c ∧ (∃ w : M.World, P w ∧ M.admits alg w) ∧
    ∀ w : M.World, P w → M.admits alg w → M.Solves alg w) ∧
  ∀ alg : M.Algo, (∃ w : M.World, P w ∧ M.admits alg w) →
    (∀ w : M.World, P w → M.admits alg w → M.Solves alg w) → c ≤ M.agents alg

end MobilityMatters.Formalization
