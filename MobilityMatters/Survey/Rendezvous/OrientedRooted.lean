module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# Oriented trees for rendezvous

Bhagat2024Deterministic §3, PDF pp. 20–23, directs port `0` at each non-root
node along the simple path to the root. The graph-agent instance has nodes
`Fin n`. Section 4, p. 25, states that the algorithms also work on finite trees.
The visible root belongs to the model's observation and admission rules.

| Source | Lean name | Status |
|---|---|---|
| §3, p. 20, orientation toward a specified root | `PortsTowardRoot` | DEFINED |
| §3, p. 20, existence of an orientation root in a tree | `OrientedRooted` | DEFINED |
| §3.1–3.2, pp. 21–23, a family indexed by common advice | `KnownBoundTimeOn` | DEFINED |
-/

namespace MobilityMatters.Survey.Rendezvous

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Formalization

/-- Each non-root node has a valid port `0`, whose edge starts a simple path
to the specified root. On a tree this is the unique simple path. -/
def PortsTowardRoot (w : GraphAgentInstance) (r : Fin w.n) : Prop :=
  ∀ v : Fin w.n, v ≠ r →
    ∃ p : Fin w.D, p.val = 0 ∧ w.G.Valid v p ∧
      ∃ (h : w.H.Adj v (w.G.nbr v p)) (tail : w.H.Walk (w.G.nbr v p) r),
        (SimpleGraph.Walk.cons h tail).IsPath

/-- A tree whose port numbering is oriented toward some root. -/
def OrientedRooted (w : GraphAgentInstance) : Prop :=
  ∃ r : Fin w.n, w.H.IsTree ∧ PortsTowardRoot w r

/-- A two-agent algorithm family with common numerical advice `B`.
Each admitted advice class has one program, and the same time constant
works across all classes. The rate can depend on both the advice and the
instance measures. -/
def KnownBoundTimeOn (M : Model) (adviceClass : ℕ → M.World → Prop)
    (rate : ℕ → M.World → ℕ) : Prop :=
  ∃ C : ℕ, ∀ B : ℕ,
    (∃ (alg : M.Algo) (w : M.World),
      M.admits alg w ∧ M.teamAt alg w = 2 ∧ adviceClass B w) →
    ClaimTOn M (adviceClass B) (.exact 2) .finite .finite
      (.atMost fun w => C * rate B w)

end MobilityMatters.Survey.Rendezvous
