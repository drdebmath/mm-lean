module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Local phase contracts for triangle counting

[Chand2026Triangle], Theorem 1 and §V-A/B. All phases use synchronous local views
from `TriangleSpec`. Each handoff is at everyone’s home, before the following
rule takes a step. Ready outputs are absent before the common handoff.

| source | Lean name | status |
|---|---|---|
| Theorem 1 | `SetupCert` | DEFINED |
| §V-A, Protocol MYN | `DiscoveryCert` | DEFINED |
| §V-B | `CountingCert`, `TrianglePairFormula` | DEFINED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec

/-- A synchronous phase may start with different registers at different agents. -/
structure PhaseRun (rule : TRule 1) (w : GraphAgentInstance) (k : ℕ) where
  pos : ℕ → Fin k → Fin w.n
  lt : ℕ → Fin k → TMem 1 w.D
  hstep : ∀ t i,
    pos (t + 1) i = tStepTo w.G (pos t i)
      (rule w.D (w.G.degree (pos t i)) (w.G.rev (pos t i)) (lt t i)
        (tCoLights (pos t) (lt t) i)).2 ∧
    lt (t + 1) i =
      { (rule w.D (w.G.degree (pos t i)) (w.G.rev (pos t i)) (lt t i)
          (tCoLights (pos t) (lt t) i)).1 with label := (lt t i).label }
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlabk : ∀ i, lab i < k + k ^ 2
  label0 : ∀ i, (lt 0 i).label = some (lab i)
  hkn : k = w.n
  hconn : w.H.Connected

/-- Initial light at a phase boundary. -/
def phaseLight (D reg : ℕ) (label : Option ℕ) : TMem 1 D :=
  ⟨⟨none, 0⟩, label, reg⟩

/-- The local register bound, including the rounds after reporting. -/
def Bounded {rule : TRule 1} {w : GraphAgentInstance} {k : ℕ}
    (R : PhaseRun rule w k) (C : ℕ) : Prop :=
  ∀ t i, Nat.size (R.lt t i).reg ≤ C * (w.D * Nat.log2 w.n) + C

/-- A positive bit width that covers the actual labels and has the required size. -/
def WidthOk (n B : ℕ) {k : ℕ} (lab : Fin k → ℕ) : Prop :=
  0 < B ∧ B ≤ 6 * Nat.log2 n ∧ ∀ i, Nat.size (lab i) ≤ B

/-- The agents at nodes adjacent to an agent's home node. -/
def homeNeighbours (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (i : Fin k) : Finset (Fin k) :=
  letI := w.hAdj
  Finset.univ.filter fun j => w.H.Adj (home i) (home j)

/-- The labels at nodes adjacent to an agent's home node. -/
def neighbourLabels (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (lab : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (homeNeighbours w home i).image lab

/-- Pack sorted labels into width-`B` digits, with a leading sentinel digit 1.
The sentinel preserves the length, including when the first label is zero. -/
def packLabels (B : ℕ) (s : Finset ℕ) : ℕ :=
  (s.sort (· ≤ ·)).foldl (fun acc x => acc * 2 ^ B + x) 1

/-- A pair of adjacent neighbours in increasing label order contributes one triangle. -/
def orderedPairs (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (lab : Fin k → ℕ) (i : Fin k) : Finset (Fin k × Fin k) :=
  letI := w.hAdj
  ((homeNeighbours w home i) ×ˢ (homeNeighbours w home i)).filter
    fun p => lab p.1 < lab p.2 ∧ w.H.Adj (home p.1) (home p.2)

/-- Exact counting identity on a dispersed configuration. -/
def TrianglePairFormula : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (home : Fin k → Fin w.n)
      (lab : Fin k → ℕ), Function.Bijective home → Function.Injective lab →
    ∀ i, (orderedPairs w home lab i).card =
      (letI := w.hAdj; Specs.trianglesAt w.H (home i))

/-- Setup starts anywhere with zero registers and detects simultaneous readiness. -/
def SetupCert (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k), 2 ≤ w.n →
    (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
    Bounded R C ∧
    ∃ r ≤ C * (w.n * Nat.log2 w.n ^ 2) + C, ∃ B,
      WidthOk w.n B R.lab ∧ Function.Bijective (R.pos r) ∧
      (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
      (∀ i, ready w.D (R.lt r i) = some B)

/-- Discovery starts with a common width at dispersed homes, and hands off packed lists. -/
def DiscoveryCert (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option (ℕ × ℕ))
    (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k) (B : ℕ), 2 ≤ w.n →
    WidthOk w.n B R.lab → Function.Bijective (R.pos 0) →
    (∀ i, R.lt 0 i = phaseLight w.D B (some (R.lab i))) →
    Bounded R C ∧
    ∃ r ≤ C * (w.D * Nat.log2 w.n) + C,
      (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
      (∀ i, R.pos r i = R.pos 0 i ∧
        ready w.D (R.lt r i) = some (B, packLabels B (neighbourLabels w (R.pos 0) R.lab i)))

/-- Counting starts at the same homes with the width and the packed neighbour lists.
The reported count stays available at the home node. -/
def CountingCert (rule : TRule 1) (out : ∀ D, TMem 1 D → Option ℕ) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k) (B : ℕ), 2 ≤ w.n →
    WidthOk w.n B R.lab → Function.Bijective (R.pos 0) →
    (∀ i, R.lt 0 i = phaseLight w.D
      (Nat.pair B (packLabels B (neighbourLabels w (R.pos 0) R.lab i))) (some (R.lab i))) →
    Bounded R C ∧
    ∃ r ≤ C * (w.D * Nat.log2 w.n) + C,
      ∀ t ≥ r, ∀ i, R.pos t i = R.pos 0 i ∧
        out w.D (R.lt t i) = some (orderedPairs w (R.pos 0) R.lab i).card

end MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
