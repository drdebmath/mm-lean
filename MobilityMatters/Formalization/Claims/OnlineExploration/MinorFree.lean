module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `minor_free` of the family `online-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/OnlineExploration.lean` imports the files of all its variants.

| Source | Lean declaration | Status |
|---|---|---|
| Baligacs2026Exploration Theorem 1 and Corollary 11 | — | NOT STATED |
| Baligacs2026Lower Theorem 1 | — | NOT STATED |
| Survey optimality and open question | — | NOT STATED |
-/

namespace Claims

open MobilityMatters.Formalization

namespace online_exploration
-- The survey's problem `online-exploration`: Online exploration of weighted graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section minor_free
-- Variant "Graphs excluding a fixed minor".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, minors = minor-free, node-ids = labelled. -/
def assumptions_minor_free : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("minors", "minor-free"), ("node-ids", "labelled")]

-- **Survey result [Baligacs2026Exploration]** (role "best"), on the variant "Graphs excluding a fixed minor", under the assumptions direction = undirected, dynamics = static, minors = minor-free, node-ids = labelled: - agents, memory -, time O(1).  Conditions the survey records for this result: the constant depends on $H$ and on the parameter of Blocking.  Introductory and current best (Theorem 1; Corollaries 11 and 13b). Blocking with parameter $\\chi$ (their $\\delta$) is $2(\\chi+2)\\Upsilon$-competitive on every class closed under subgraphs in which every graph has a $(1+\\chi)$-spanner of weight at most $\\Upsilon$ times that of a minimum spanning tree (Theorem 9), and $H$-minor-free graphs have such spanners with $\\Upsilon$ depending on $H$ and $\\chi$. On graphs of genus at most $\\mathfrak g$ the ratio is $16(1+\\tfrac23\\mathfrak g)$ (Corollary 13a), slightly better than $16(1+2\\mathfrak g)$ of Megow, Mehlhorn and Schweitzer, as reported.
-- Not stated (hub task 300, MF1): the constant depends on the fixed excluded minor H
-- and the Blocking parameter (Baligacs2026Exploration Theorem 1, PDF p. 2, and
-- Corollary 11, p. 6). The family has no model indexed by H. See task 152.

-- **Survey lower bound [Baligacs2026Lower]** on the measure `time`: at least 4.  Bottleneck: online graph revelation.
-- The precondition: planar bound: holds for every non-planar excluded minor $H$, since planar graphs have only planar minors.
-- The precondition: deterministic algorithms.
-- Not stated (hub task 300, MF2): `NeedsTime` constrains every instance. The real
-- competitive-ratio lower bound for deterministic algorithms uses subcubic planar
-- witnesses (Baligacs2026Lower Theorem 1, PDF p. 2) and transfers for non-planar H.
-- For H = K₃, the connected H-minor-free graphs are trees and depth-first search is optimal.
-- See task 152 for the fixed-H model and restatement.

-- **Survey optimality**: the measure `time` of the variant "Graphs excluding a fixed minor" is tight.  Both constant: at least 4 for every non-planar $H$, at most a constant that depends on $H$.
-- Not stated (hub task 300, MF3): the upper constant depends on H and the lower bound 4
-- requires non-planar H. The constants leave a gap (Baligacs2026Exploration Corollary 11,
-- PDF p. 6, and Baligacs2026Lower Theorem 1, p. 2). The survey status correction is tracked
-- in the coordinator's survey-data batch.

-- **Open question of the survey**: How does the best constant depend on the excluded minor $H$, and on the genus for graphs of bounded genus [Baligacs2026Exploration]?
-- Not stated (hub task 300): There is no online-exploration model indexed by the excluded minor H or a genus bound (task 152).
-- This question was emitted as a `True` placeholder.

end minor_free

end online_exploration

end Claims
