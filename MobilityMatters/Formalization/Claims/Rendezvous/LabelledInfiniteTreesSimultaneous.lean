module

public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Framework.NatQuantity
public import MobilityMatters.Survey.Rendezvous.OrientedRooted

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `labelled_infinite_trees_simultaneous` of the family `rendezvous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Rendezvous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace rendezvous
-- The survey's problem `rendezvous`: Rendezvous
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section labelled_infinite_trees_simultaneous
-- Variant "Labelled agents in infinite trees, simultaneous start".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = locally-finite, ids = unique, start = simultaneous, timing = sync, topology = tree. -/
def assumptions_labelled_infinite_trees_simultaneous : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "locally-finite"), ("ids", "unique"), ("start", "simultaneous"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Bhagat2024Deterministic]** (role "best"), on the variant "Labelled agents in infinite trees, simultaneous start", under the assumptions direction = undirected, dynamics = static, graph-size = locally-finite, ids = unique, start = simultaneous, timing = sync, topology = tree: - agents, memory -, time O(d\\log L).  Conditions the survey records for this result: oriented trees: a root is marked and port 0 leads towards it; the tree need not be regular; a polynomial upper bound on $L$, or a linear upper bound on $d$, is known.  Theorems 3.1 and 3.2; optimal. -/
-- [Bhagat2024Deterministic] Thms 3.1-3.2 (pp. 22-23) on finite oriented root-marked trees
-- (§4 p. 25, hub task #2381): one constant C uniform across all bounds B; known L* >= L
-- gives time <= C * d * (Nat.log2 B + 1) and known D* >= d gives time <= C * B * (Nat.log2 L + 1).
-- Bound to `model_labelled_infinite_trees_simultaneous_oriented` (`ROW_BINDINGS`). STATED ONLY.
def obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled_infinite_trees_simultaneous) : Prop :=
  MobilityMatters.Survey.Rendezvous.KnownBoundTimeOn M (fun B w => M.labelSpace w ≤ B) (fun B w => M.startDistance w * (Nat.log2 B + 1)) ∧ MobilityMatters.Survey.Rendezvous.KnownBoundTimeOn M (fun B w => M.startDistance w ≤ B) (fun B w => B * (Nat.log2 (M.labelSpace w) + 1))

/-- **Survey result [Bhagat2024Deterministic]** (role "other"), on the variant "Labelled agents in infinite trees, simultaneous start", under the assumptions direction = undirected, dynamics = static, graph-size = locally-finite, ids = unique, start = simultaneous, timing = sync, topology = tree: - agents, memory -, time O(d^2+\\log^2 L).  Conditions the survey records for this result: oriented trees; no knowledge of $L$ or $d$.  Theorem 3.3; optimal when $d$ and $\\log L$ are of the same order. -/
-- [Bhagat2024Deterministic] Thm 3.3 (p. 24) on finite oriented root-marked trees (§4 p. 25,
-- hub task #2381): no knowledge of d or L, time O(d^2 + (Nat.log2 L + 1)^2).
-- Bound to `model_labelled_infinite_trees_simultaneous_oriented` (`ROW_BINDINGS`). STATED ONLY.
def obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_1 (M : Model) (hassumptions : M.assumptions = assumptions_labelled_infinite_trees_simultaneous) : Prop :=
  ClaimT M (Bound.exact 2) Bound.finite Bound.finite (Bound.bigO (fun w => (M.startDistance w)^2 + (Nat.log2 (M.labelSpace w) + 1)^2))

/-- **Survey lower bound [Bhagat2024Deterministic]** on the measure `time`: at least \\Omega(\\mathrm{ball}(d)+d\\log L).  Bottleneck: port addressing. -/
-- [Bhagat2024Deterministic] Theorem 2.2 (PDF p.19) and Corollary 2.3 (PDF p.20):
-- Ω(z(D) + D log L) even with simultaneous start and known D and L, on unoriented
-- regular trees whose ports are equal at both ends of each edge. Promoted from the
-- preview of hub task 48 (Previews/Rendezvous/Quantities.lean), hub task 311 P3 (ruling
-- of 2 Dec 2026): three conjuncts Ω(z(d)), Ω(d log L), and Ω(log L) alone on the
-- instances with d ≤ 1, each on the class `instances` (bound to InternalRegular: finite
-- trees whose internal nodes have one degree, Bhagat §4 p.25). Infinite trees NOT STATED
-- (the engine holds Fin n graphs only). Proof obligation (finite truncation): with equal
-- ports at both ends an agent stays within radius D + t by time t, so a regular ball of
-- radius > D + t looks infinite. The oriented-tree precondition (Ω(d log L) only) is
-- about a different graph class and is not part of this row. STATED ONLY.
-- The precondition: regular trees of degree $\\Delta \\ge 2$ with an adversarial port numbering, even with simultaneous start and known $d$ and $L$ (Theorem 2.2 and Corollary 2.3).
-- The precondition: $\\mathrm{ball}(d)$ is the number of nodes within distance $d$ of a node, exponential in $d$ when $\\Delta > 2$.
-- The precondition: in oriented trees only $\\Omega(d\\log L)$ is known, from [Dessmark2006Deterministic] (Section 3).
def obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0 (M : Model.WithNat "startBall")
    (hassumptions : M.assumptions = assumptions_labelled_infinite_trees_simultaneous) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M.toModel (fun w => M.q w) instances ∧
    NeedsOmegaTimeT M.toModel (fun w => M.startDistance w * (Nat.log2 (M.labelSpace w) + 1))
      instances ∧
    NeedsOmegaTimeT M.toModel (fun w => Nat.log2 (M.labelSpace w) + 1)
      (fun w => instances w ∧ M.startDistance w ≤ 1)

-- **Survey optimality**: the measure `memory` of the variant "Labelled agents in infinite trees, simultaneous start" is unknown.  Memory is unbounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Labelled agents in infinite trees, simultaneous start" is near.  Unoriented regular trees: within a factor $\\log L$, as with a delay. Oriented trees: $\\Theta(d\\log L)$ with a known bound on $L$ or $d$; without one, $O(d^2+\\log^2 L)$ against $\\Omega(d\\log L)$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: In oriented trees with simultaneous start, can agents meet in time $O(d\\log L)$ without knowing anything about $d$ or $L$? Posed in [Bhagat2024Deterministic]. -/
-- [Bhagat2024Deterministic] §4 p. 25 (hub task #2381): existence of one program with no
-- common advice meeting in time O(d * (Nat.log2 L + 1)) on finite oriented root-marked
-- trees (`model_labelled_infinite_trees_simultaneous_oriented`). OPEN.
def open_labelled_infinite_trees_simultaneous_rendezvous_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled_infinite_trees_simultaneous) : Prop :=
  ClaimT M (Bound.exact 2) Bound.finite Bound.finite
    (Bound.bigO (fun w => M.startDistance w * (Nat.log2 (M.labelSpace w) + 1)))

end labelled_infinite_trees_simultaneous

end rendezvous

end Claims
