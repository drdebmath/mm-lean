module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_pebbles` of the family `treasure-hunt`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/TreasureHunt.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace treasure_hunt
-- The survey's problem `treasure-hunt`: Treasure hunt
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line_pebbles
-- Variant "Finite-state agent with pebbles on the infinite path".
-- MODEL: hand-written and accepted (hub task 6536), bound by `HAND_WRITTEN_BINDINGS`:
-- `Survey/TreasureHunt/LinePebblesBinding.lean`, an agent with a fixed number of states and a bag of
-- pebbles whose content depends on the distance of the treasure.  No lower bound may be read on it (its
-- module docstring says why) ([Dobrev2026Pebbles]).

/-- The variant's assumptions, as the survey records them: agent-memory = finite, direction = undirected, dynamics = static, graph-size = locally-finite, markers = pebbles, topology = path. -/
def assumptions_line_pebbles : Assumptions :=
  [("agent-memory", "finite"), ("direction", "undirected"), ("dynamics", "static"), ("graph-size", "locally-finite"), ("markers", "pebbles"), ("topology", "path")]

/-- **Survey result [Dobrev2026Pebbles]** (role "best"), on the variant "Finite-state agent with pebbles on the infinite path", under the assumptions agent-memory = finite, direction = undirected, dynamics = static, graph-size = locally-finite, markers = pebbles, topology = path: - agents, memory -, time O(d\\log d).  Conditions the survey records for this result: the infinite path; $p = O(\\log\\log d)$ identical pebbles; deterministic.  Introductory and current best. Theorem 7 gives competitive ratio $O(d^{1/(p-2)})$ for $4\\le p\\le 10$ pebbles and $O(10^r d^{1/(4r)})$ with $r=\\lfloor p/5\\rfloor$ for $p\\ge 11$ (the rounding brackets are lost in the text of the PDF; the floor is the reading taken here). The paper concludes that $O(\\log\\log d)$ pebbles give $O(d\\log d)$ steps. The agent counts with pebbles: nested counters, five pebbles per level of recursion. -/
-- Restated by review (hub task 6536, ruling of 26 Dec 2026): one deterministic finite-state agent finds
-- the treasure at every distance `d`, with `O(log log d)` pebbles and in `O(d log d)` moves
-- ([Dobrev2026Pebbles] abstract p. 253, Thm 2 p. 266, text after Thm 7 p. 268).  `M.size w` is `d`,
-- `M.bits` is the number of pebbles in the bag at the start; that number depends on `d`, as in the
-- source.  NOT STATED: Theorem 7 for a fixed number of pebbles (proved at the model:
-- `line_pebbles_fixed_small_at_model`, `line_pebbles_fixed_large_at_model`).
def obligation_Dobrev2026Pebbles_line_pebbles_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_pebbles) : Prop :=
  Claim M (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => Nat.log 2 (Nat.log 2 (M.size w))))
      (Bound.bigO (fun w => M.size w * Nat.log 2 (M.size w)))

/-- **Survey result [Dobrev2026Pebbles]** (role "other"), on the variant "Finite-state agent with pebbles on the infinite path", under the assumptions agent-memory = finite, direction = undirected, dynamics = static, graph-size = locally-finite, markers = pebbles, topology = path: - agents, memory -, time O(d^2/K).  Conditions the survey records for this result: the infinite path; exactly $p = 2$ pebbles; deterministic.  Theorem 5: with two pebbles $\\Theta(d^2/K)$ steps are necessary and sufficient. The two pebbles delimit the explored interval, which the agent extends on alternating sides. -/
-- Restated by review (hub task 6536, ruling of 26 Dec 2026): [Dobrev2026Pebbles] Theorem 5, upper bound
-- (pp. 267-268): with exactly two pebbles, for every even `K ≥ 4` an agent with `K` states finds every
-- treasure, and needs at most `C d²/K` moves when the distance `d` is large; `C` does not depend on `K`.
-- `states` is the number of states of the agent, pinned at `model_line_pebbles` (`ROW_BINDINGS`).
-- Restricted to even `K`, as the construction is.  The lower bound of Theorem 5 is not in this row.
def obligation_Dobrev2026Pebbles_line_pebbles_1 (M : Model) (hassumptions : M.assumptions = assumptions_line_pebbles) (states : M.Algo → ℕ) : Prop :=
  ∃ C : ℕ, ∀ K : ℕ, 4 ≤ K → Even K → ∃ a : M.Algo, states a = K ∧
      (∀ w, M.bits a w = 2) ∧ (∀ w, M.Solves a w) ∧
      ∃ d₀ : ℕ, ∀ w, d₀ ≤ M.size w → M.time a w * K ≤ C * M.size w ^ 2

-- **Survey lower bound [Dobrev2026Pebbles]** on the measure `time`: at least \\Omega(d\\log d).  Bottleneck: memory.  
-- The precondition: Theorem 8, stated without proof in the conference version; the paper names a crossing-sequence argument.
-- The precondition: a deterministic agent with a fixed number of states on the infinite path, the treasure at distance $d$ on either side.
-- The precondition: proved for an unlimited supply of pebbles (a bag that is never empty); the authors conclude that no number of pebbles gives fewer steps.
-- The bound \\Omega(d\\log d) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey lower bound [Dobrev2026Pebbles]** on the measure `time`: at least \\Omega(d^2/K).  Bottleneck: memory.  
-- The precondition: Theorem 5: exactly $p = 2$ pebbles.
-- The precondition: a deterministic agent with $K$ states on the infinite path.
-- The bound \\Omega(d^2/K) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Finite-state agent with pebbles on the infinite path" is unknown.  No oracle helps here. For the pebbles the agent carries: fewer than 2 make the task impossible (Theorem 4, proof omitted), and the number needed for $O(d\\log d)$ steps is not known to be $\\Omega(\\log\\log d)$ [Dobrev2026Pebbles].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Finite-state agent with pebbles on the infinite path" is tight.  $\\Theta(d\\log d)$ steps when $O(\\log\\log d)$ pebbles are available; the lower bound is stated for an unlimited supply of pebbles, and its proof is omitted in the conference version [Dobrev2026Pebbles].
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Open question of the survey**: How many pebbles does a deterministic finite-state agent need to find the treasure on the infinite path in $O(d\\log d)$ steps? $O(\\log\\log d)$ suffice [Dobrev2026Pebbles].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_pebbles

end treasure_hunt

end Claims
