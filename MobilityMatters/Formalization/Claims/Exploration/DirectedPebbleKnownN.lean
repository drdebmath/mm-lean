module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `directed_pebble_known_n` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section directed_pebble_known_n
-- Variant "Directed graphs, one pebble, bound on $n$ known".

/-- The variant's assumptions, as the survey records them: direction = directed, dynamics = static, knowledge = bound-n, markers = one-pebble, termination = stop. -/
def assumptions_directed_pebble_known_n : Assumptions :=
  [("direction", "directed"), ("dynamics", "static"), ("knowledge", "bound-n"), ("markers", "one-pebble"), ("termination", "stop")]

-- **Survey result [Bender2002Pebble]** (role "best"), on the variant "Directed graphs, one pebble, bound on $n$ known", under the assumptions direction = directed, dynamics = static, knowledge = bound-n, markers = one-pebble, termination = stop: - agents, memory -, time O(N^2 n^6 \\Delta_{out}^2).  Conditions the survey records for this result: unbounded memory; all out-degrees padded to $\\Delta_{out}$ with self-loops; $\\Delta_{out}$ known.  Introductory and current best (Theorem 3.1; $N$ is the paper's $\\hat n$, $\\Delta_{out}$ its $d$). Without a bound on $n$, for every constant $c>0$, $c\\log\\log n$ pebbles give a deterministic polynomial-time algorithm (Theorem 4.1), and $\\Omega(\\log\\log n)$ pebbles are necessary for any algorithm, even randomized, that learns every graph in expected polynomial time with probability greater than $1/2$ (Theorem 4.2).
-- Not stated (hub task 234, ruling of 20 Nov 2026): the variant has no model.  The graph-agent
-- engine has no pebble (scripts/generate_models.py l. 201-202, ("markers", "one-pebble"):
-- "the view has no slot for a marker"; engine finding GA-no-pebble), and it reads digraphs as
-- bidirected and gives the reverse port (engine finding GA-bidirected; finding E4), whereas the
-- robot of [Bender2002Pebble] "cannot retrace its steps to retrieve the pebble" and does not see
-- in-degrees (p. 2); out-degrees are padded to d with self-loops (p. 2), outside SimpleGraph.
-- Thm 3.1 p. 12: "A robot having a single pebble can learn any strongly connected graph given an
-- upper bound n̂ on the size of the graph in time O(n̂^2 n^6 d^2)"; the source's goal is mapping
-- (p. 6), which implies exploration with stop, so the upper row would transfer.  The withdrawn
-- obligation was a placeholder (`Claim M` with every bound finite; the time bound was dropped).
-- Restated after the directed exploration builder with a pebble slot (planned hub tasks 393,
-- 396).

-- **Survey optimality**: the measure `memory` of the variant "Directed graphs, one pebble, bound on $n$ known" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Directed graphs, one pebble, bound on $n$ known" is unknown.  No lower bound beyond the trivial $\\Omega(m)$.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Improve the $O(N^2 n^6 \\Delta_{out}^2)$ running time (Section 5 of [Bender2002Pebble]).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end directed_pebble_known_n

end exploration

end Claims
