module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Dispersion over fair schedules in `O(k)` epochs: the abstract run and the certificate (hub task 500)

The interface between the research core (`AsyncLinearTimeRun.lean`) and the engine bridge
(`AsyncLinearTimeBridge.lean`) of the row `async_3` ([Pattanayak2025OptimalAsync] Thm 2 p. 19,
arbitrary starts: §6 p. 20).

* `ARule ds`: the Compute of one index-free program with `ds` data values and a register (a
  natural number): from the degree bound `D`, the degree of the node, the reverse ports of the node
  (`PortGraph.rev`, what the engine's view shows as `arrival`), the agent's own light and the
  multiset of the lights of the co-located agents, the new light and the action.  The engine
  resets the label of the new light (`computeFixed`).
* `ARun`: a run of the rule on a port-labelled graph under a **fair** schedule (graph-agent
  finding A1: `timing = async` is fair SSYNC with atomic Look-Compute-Move), from an
  **arbitrary** start, with unique labels in `[0, k)`, `k ≤ n` and a connected graph: exactly the
  runs of the engine on the admitted instances of `model_async`.
* `LinearCert`: every such run keeps registers of at most `C·log₂(k + D) + C` bits, and after
  `C·k + C` epochs (`EpochsBy`) the agents are on pairwise distinct nodes and stay there.

Nothing is proved here but the label lemma; the theorems are in the two files above.

| source | Lean name | status |
|---|---|---|
| the run, labels unbounded; the run with labels below `k` | `WRun`; `ARun` (extends `WRun`) | DEFINED |
| interface lemma (labels are fixed; engine `computeFixed`) | `WRun.label_eq`, `ARun.label_eq` | PROVED |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (certificate shape) | `LinearCert` | DEFINED |

Moved from `Survey/Dispersion/AsyncLinearTimeSpec.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- The light of an agent of a program with `ds` data values and a register. -/
abbrev AMem (ds D : ℕ) : Type := GraphAgentMem ds D ℕ

/-- **A rule**: from the degree bound `D`, the degree of the node, the reverse ports of the node,
the own light and the lights of the co-located agents, the new light and the action. -/
abbrev ARule (ds : ℕ) : Type :=
  ∀ D : ℕ, ℕ → (Fin D → Fin D) → AMem ds D → Multiset (AMem ds D) → AMem ds D × AgentAct (Fin D)

/-- The node an action leads to (as `UniformRotor.moveTo`, restated here so that this interface
imports no proof file). -/
def stepTo {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) : AgentAct (Fin D) → Fin n
  | .stay => v
  | .leave q => G.nbr v q
  | .terminate => v

/-- Two nodes joined by a valid port of the first. -/
def PortAdj {n D : ℕ} (G : PortGraph (Fin n) D) (a b : Fin n) : Prop :=
  ∃ q : Fin D, q.val < G.degree a ∧ G.nbr a q = b

/-- The lights of the agents co-located with `i` (with multiplicity), as the engine's uniform view
shows them (`collapseView`). -/
def coLights {n k : ℕ} {L : Type*} (pos : Fin k → Fin n) (lt : Fin k → L) (i : Fin k) :
    Multiset L :=
  (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i).val.map lt

/-- **A run of the rule, labels unbounded**: a port-labelled graph, a fair schedule, an arbitrary
start, unique labels (any natural numbers), `k ≤ n` and a connected graph. -/
structure WRun (ds : ℕ) (rule : ARule ds) (init : ∀ D, AMem ds D) (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  lt : ℕ → Fin k → AMem ds D
  act : ℕ → Set (Fin k)
  hact : ∀ t i, i ∈ act t →
    pos (t + 1) i = stepTo G (pos t i)
      (rule D (G.degree (pos t i)) (G.rev (pos t i)) (lt t i) (coLights (pos t) (lt t) i)).2 ∧
    lt (t + 1) i =
      { (rule D (G.degree (pos t i)) (G.rev (pos t i)) (lt t i)
          (coLights (pos t) (lt t) i)).1 with label := (lt t i).label }
  hidle : ∀ t i, i ∉ act t → pos (t + 1) i = pos t i ∧ lt (t + 1) i = lt t i
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlt0 : ∀ i, lt 0 i = { init D with label := some (lab i) }
  hfair : ∀ i t, ∃ s, t ≤ s ∧ i ∈ act s
  hkn : k ≤ n
  hconn : ∀ u v, Relation.ReflTransGen (PortAdj G) u v

/-- **A run of the rule** on a port-labelled graph under a fair schedule, from an arbitrary
start, with unique labels in `[0, k)`, `k ≤ n` and a connected graph. -/
structure ARun (ds : ℕ) (rule : ARule ds) (init : ∀ D, AMem ds D) (n D k : ℕ) extends
    WRun ds rule init n D k where
  hlabk : ∀ i, lab i < k

/-- **The certificate** of a rule: on every run, registers of at most `C·log₂(k + D) + C` bits,
and after `C·k + C` epochs the agents are dispersed and stay where they are. -/
def LinearCert (ds : ℕ) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ) : Prop :=
  ∀ (n D k : ℕ) (R : ARun ds rule init n D k),
    (∀ t i, Nat.size (R.lt t i).reg ≤ C * Nat.log2 (k + D) + C) ∧
    ∀ r, EpochsBy R.act (C * k + C) r →
      ∃ r' ≤ r, (∀ i j, i ≠ j → R.pos r' i ≠ R.pos r' j) ∧
        ∀ t, r' ≤ t → ∀ i, R.pos t i = R.pos r' i

/-- The label of an agent never changes along a run. -/
theorem WRun.label_eq {ds : ℕ} {rule : ARule ds} {init : ∀ D, AMem ds D} {n D k : ℕ}
    (R : WRun ds rule init n D k) (t : ℕ) (i : Fin k) : (R.lt t i).label = some (R.lab i) := by
  induction t with
  | zero => rw [R.hlt0 i]
  | succ t ih =>
    by_cases h : i ∈ R.act t
    · rw [(R.hact t i h).2]
      exact ih
    · rw [(R.hidle t i h).2]
      exact ih

/-- The label of an agent never changes along a run. -/
theorem ARun.label_eq {ds : ℕ} {rule : ARule ds} {init : ∀ D, AMem ds D} {n D k : ℕ}
    (R : ARun ds rule init n D k) (t : ℕ) (i : Fin k) : (R.lt t i).label = some (R.lab i) :=
  R.toWRun.label_eq t i

end MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
