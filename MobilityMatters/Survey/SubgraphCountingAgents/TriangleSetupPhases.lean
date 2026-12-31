module

public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

@[expose] public section

/-!
# Setup sub-phases for triangle counting (hub task #2181)

[Chand2026Triangle] Theorem 1, §IV and its cited [20] (Kshemkalyani, Kumar, Molla and Sharma,
near-linear time leader election): the setup phase `SetupCert` of `TrianglePhases` splits into

* `TreeCert`: from an arbitrary start with zero registers, termination-detecting dispersion with
  leader election and a spanning tree. In one common first-ready round every node holds one agent,
  and each agent's ready value encodes (`treeCode`) its parent port (`none` at the unique leader)
  and its number of children (`SpanTree`);
* `WidthCert`: from such a dispersed spanning tree, a convergecast of the label bit-lengths and the
  subtree sizes, then a broadcast of the common width with a delayed common activation (the root
  knows `n`). The agents are back at their homes in one common first-ready round.

Both are contracts on synchronous local runs (`PhaseRun`); `D` is only an upper bound on the
degree, so neither phase may sweep all `D` ports at each node within its time budget.

| source | Lean name | status |
|---|---|---|
| spanning tree on dispersed homes | `SpanTree` | DEFINED |
| boundary register encoding | `treeCode` | DEFINED |
| §IV, [20]: detecting dispersion, leader, tree | `TreeCert` | DEFINED |
| §IV: common ID width by convergecast/broadcast | `WidthCert` | DEFINED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

/-- The register handed from the tree phase to the width phase: the parent port
(`0` for the root, `q + 1` for port `q`) paired with the number of children. -/
def treeCode {D : ℕ} (par : Option (Fin D)) (nch : ℕ) : ℕ :=
  Nat.pair (match par with
    | none => 0
    | some q => q.val + 1) nch

/-- A rooted spanning tree on the homes: every non-root agent names a valid port to the
home of its parent, depths decrease towards the unique root, and `nch` counts the children. -/
def SpanTree (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ) : Prop :=
  (∃ depth : Fin k → ℕ, ∀ i, (par i = none ↔ depth i = 0) ∧
    ∀ q, par i = some q → q.val < w.G.degree (home i) ∧
      ∃ j, home j = w.G.nbr (home i) q ∧ depth i = depth j + 1) ∧
  (∃! i, par i = none) ∧
  ∀ i, nch i = (Finset.univ.filter fun j =>
    ∃ q, par j = some q ∧ w.G.nbr (home j) q = home i).card

/-- Arbitrary-start, termination-detecting dispersion with a leader and a spanning tree. -/
def TreeCert (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k), 2 ≤ w.n →
    (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
    Bounded R C ∧
    ∃ r ≤ C * (w.n * Nat.log2 w.n ^ 2) + C,
      ∃ (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ),
        Function.Bijective (R.pos r) ∧ SpanTree w (R.pos r) par nch ∧
        (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
        (∀ i, ready w.D (R.lt r i) = some (treeCode (par i) (nch i)))

/-- From a dispersed spanning tree, a common ID width in one common first-ready round,
with every agent back at its home. -/
def WidthCert (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k)
      (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ), 2 ≤ w.n →
    Function.Bijective (R.pos 0) → SpanTree w (R.pos 0) par nch →
    (∀ i, R.lt 0 i = phaseLight w.D (treeCode (par i) (nch i)) (some (R.lab i))) →
    Bounded R C ∧
    ∃ r ≤ C * w.n + C, ∃ B, WidthOk w.n B R.lab ∧
      (∀ i, R.pos r i = R.pos 0 i) ∧
      (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
      (∀ i, ready w.D (R.lt r i) = some B)

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
