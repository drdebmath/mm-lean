module

public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Framework.NatQuantity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `labelled_infinite_trees` of the family `rendezvous`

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

section labelled_infinite_trees
-- Variant "Labelled agents in infinite trees".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = locally-finite, ids = unique, timing = sync, topology = tree. -/
def assumptions_labelled_infinite_trees : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "locally-finite"), ("ids", "unique"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Bhagat2024Deterministic]** (role "best"), on the variant "Labelled agents in infinite trees", under the assumptions direction = undirected, dynamics = static, graph-size = locally-finite, ids = unique, timing = sync, topology = tree: - agents, memory -, time O(\\mathrm{ball}(d)\\log L).  Conditions the survey records for this result: regular trees of constant degree; no knowledge of $L$ or $d$; any delay.  Introductory and current best (Theorem 2.1, Algorithm URT): each agent explores balls of growing radius, at times set by its transformed label. Time is counted from the wake-up of the earlier agent. -/
-- [Bhagat2024Deterministic] Theorem 2.1 (PDF p.18), Algorithm URT: O(z(D) log L), from
-- the wake-up of the earlier agent; the model counts from the later wake-up (execDelay),
-- so its time is at most the paper's. q = regBall = z(D) = 1 + Δ Σ_{i<D} (Δ-1)^i, the
-- ball of the infinite Δ-regular tree, Δ the largest degree (hub task 6106, ruling of
-- 22 Dec 2026; the ball of the finite tree itself may be smaller). labelSpace (the largest
-- label) is at most the paper's L. Hub task 310 (ruling of 28 Nov 2026, R8): stated on
-- the class `instances` (bound to InternalRegular: finite trees whose internal nodes have
-- one degree, Bhagat §4 p.25). SUB-FAMILY: finite internally regular trees; infinite
-- trees NOT STATED (the engine holds Fin n graphs only). Declared deviation (#310 M1): a
-- dormant agent occupies its start node and can be met.
def obligation_Bhagat2024Deterministic_labelled_infinite_trees_0 (M : Model.WithNat "regBall")
    (hassumptions : M.assumptions = assumptions_labelled_infinite_trees) (instances : M.World → Prop) : Prop :=
  ClaimTOn M.toModel instances (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.bigO (fun w => M.q w * (Nat.log2 (M.labelSpace w) + 1)))

/-- **Survey lower bound [Bhagat2024Deterministic]** on the measure `time`: at least \\Omega(\\mathrm{ball}(d)+d\\log L).  Bottleneck: port addressing. -/
-- [Bhagat2024Deterministic] Theorem 2.2 (PDF p.19) and Corollary 2.3 (PDF p.20):
-- Ω(z(D) + D log L) even with simultaneous start and known D and L. Promoted from the
-- preview of hub task 48 (Previews/Rendezvous/Quantities.lean), hub task 310 R9: three
-- conjuncts Ω(z(d)), Ω(d log L), and Ω(log L) alone on the instances with d ≤ 1, each on
-- the class `instances` (bound to InternalRegular). The model's time is a supremum over
-- every delay (0 included), so it is at least the paper's time on the simultaneous run.
-- Proof obligation (finite truncation): with equal ports at both ends an agent stays
-- within radius D + t by time t, so a regular ball of radius > D + t looks infinite.
-- STATED ONLY.
-- The precondition: regular trees of degree $\\Delta \\ge 2$ with an adversarial port numbering, even with simultaneous start and known $d$ and $L$ (Theorem 2.2 and Corollary 2.3).
-- The precondition: $\\mathrm{ball}(d)$ is the number of nodes within distance $d$ of a node, exponential in $d$ when $\\Delta > 2$.
-- The precondition: with arbitrary delay $\\Omega(\\mathrm{ball}(d))$ holds even in oriented trees, where a root is marked and port 0 leads towards it (Proposition 3.1).
def obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0 (M : Model.WithNat "startBall")
    (hassumptions : M.assumptions = assumptions_labelled_infinite_trees) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M.toModel (fun w => M.q w) instances ∧
    NeedsOmegaTimeT M.toModel (fun w => M.startDistance w * (Nat.log2 (M.labelSpace w) + 1))
      instances ∧
    NeedsOmegaTimeT M.toModel (fun w => Nat.log2 (M.labelSpace w) + 1)
      (fun w => instances w ∧ M.startDistance w ≤ 1)

-- **Survey optimality**: the measure `memory` of the variant "Labelled agents in infinite trees" is unknown.  Memory is unbounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Labelled agents in infinite trees" is near.  At most a factor $\\log L$; tight on the infinite path ($\\Delta = 2$), where $\\mathrm{ball}(d) = \\Theta(d)$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between $O(\\mathrm{ball}(d)\\log L)$ and $\\Omega(\\mathrm{ball}(d)+d\\log L)$ in unoriented regular trees. Posed in [Bhagat2024Deterministic].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Find efficient rendezvous algorithms for arbitrary infinite graphs without extra knowledge such as the agents' positions. Posed in [Bhagat2024Deterministic].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end labelled_infinite_trees

end rendezvous

end Claims
