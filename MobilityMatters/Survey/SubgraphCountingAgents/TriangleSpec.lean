module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Triangle counting from an arbitrary start: the certificate of a rule (hub task 899)

The interface between the research core (`TriangleCore.lean`) and the engine bridge
(`TriangleBridge.lean`) of the row `obligation_Chand2026Triangle_triangles_0`
([Chand2026Triangle] Theorem 2 p. 9, parts 1 and 2: `n` agents with distinct IDs in
`[0, n^c]`, arbitrary start, no global knowledge; each agent computes the number of
triangles through its node; `O(n log² n + Δ log λ)` rounds, `O(Δ log λ)` bits).

A **rule** (`TRule ds`, the shape of `AsyncLinearTimeSpec.ARule`, copied, not imported) is the
Compute of one index-free uniform program with `ds` data values and a register: from the
degree bound `D`, the degree of the node, the reverse ports of the node, the own light and the
multiset of the co-located lights, the new light and the action.  `TRun ds rule init w k` is a
**synchronous run** of the rule on the instance `w`: every agent active in every round (the
engine's `timing = sync`, under which the start delay is inert), `k = n` agents (the row's class
`team = size`), an arbitrary start, unique labels below `k + k²` (the label space `.powTeam 2`,
`labelBound ≤ team²`), a connected graph.  The agents read the count off their own light
(`out`).

`TriCert ds rule init out C`: on every such run,
* registers of at most `C·(D·log₂ n) + C` bits in every round;
* on the one-node graph the memory contents (data, entry port) stay the initial ones (so the
  used-memory charge is `0` there, where `D·log₂ n = 0`);
* some round `r ≤ C·(n·log₂² n + D·log₂ n) + C` in which every node carries an agent and every
  agent reports (`out`) the number of triangles through its node (the family goal
  `ReportsEveryNode`, read in a round; stabilisation time).

| source | Lean name | status |
|---|---|---|
| a rule and its synchronous runs | `TRule`, `TRun` | DEFINED |
| [Chand2026Triangle] Thm 2 parts 1-2 (certificate shape) | `TriCert` | DEFINED |
| interface lemma (monotone in the constant) | `TriCert.mono` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- The light of an agent of a program with `ds` data values and a register. -/
abbrev TMem (ds D : ℕ) : Type := GraphAgentMem ds D ℕ

/-- **A rule**: from the degree bound `D`, the degree of the node, the reverse ports of the node,
the own light and the lights of the co-located agents, the new light and the action. -/
abbrev TRule (ds : ℕ) : Type :=
  ∀ D : ℕ, ℕ → (Fin D → Fin D) → TMem ds D → Multiset (TMem ds D) → TMem ds D × AgentAct (Fin D)

/-- The node an action leads to. -/
def tStepTo {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) : AgentAct (Fin D) → Fin n
  | .stay => v
  | .leave q => G.nbr v q
  | .terminate => v

/-- The lights of the agents co-located with `i` (with multiplicity), as the engine's uniform
view shows them (`collapseView`). -/
def tCoLights {n k : ℕ} {L : Type*} (pos : Fin k → Fin n) (lt : Fin k → L) (i : Fin k) :
    Multiset L :=
  (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i).val.map lt

/-- **A synchronous run of the rule** on the instance `w` with `k = n` agents: every agent
applies the rule in every round, from an arbitrary start, with unique labels below `k + k²`, on
a connected graph. -/
structure TRun (ds : ℕ) (rule : TRule ds) (init : ∀ D, TMem ds D) (w : GraphAgentInstance)
    (k : ℕ) where
  pos : ℕ → Fin k → Fin w.n
  lt : ℕ → Fin k → TMem ds w.D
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
  hlt0 : ∀ i, lt 0 i = { init w.D with label := some (lab i) }
  hkn : k = w.n
  hconn : w.H.Connected

/-- **The certificate** of a rule with the output `out`: on every synchronous run, registers of
at most `C·(D·log₂ n) + C` bits, the initial memory contents on the one-node graph, and some
round `r ≤ C·(n·log₂² n + D·log₂ n) + C` in which every node carries an agent and every agent
reports the number of triangles through its node. -/
def TriCert (ds : ℕ) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : TRun ds rule init w k),
    (∀ t i, Nat.size (R.lt t i).reg ≤ C * (w.D * Nat.log2 w.n) + C) ∧
    (w.n = 1 → ∀ t i, (R.lt t i).mem = (init w.D).mem) ∧
    ∃ r ≤ C * (w.n * Nat.log2 w.n ^ 2 + w.D * Nat.log2 w.n) + C,
      (∀ v, ∃ i, R.pos r i = v) ∧
      ∀ i, out w.D (R.lt r i) = some (letI := w.hAdj; Specs.trianglesAt w.H (R.pos r i))

/-- The certificate is monotone in its constant. -/
theorem TriCert.mono {ds : ℕ} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C C' : ℕ}
    (h : TriCert ds rule init out C) (hC : C ≤ C') : TriCert ds rule init out C' := by
  intro w k R
  obtain ⟨hreg, hone, r, hr, hcover, hout⟩ := h w k R
  refine ⟨fun t i => (hreg t i).trans ?_, hone, r, hr.trans ?_, hcover, hout⟩
  · have := Nat.mul_le_mul_right (w.D * Nat.log2 w.n) hC
    omega
  · have := Nat.mul_le_mul_right (w.n * Nat.log2 w.n ^ 2 + w.D * Nat.log2 w.n) hC
    omega

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
