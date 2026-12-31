module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Survey.BfsAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family (13 Nov 2026; read by ports, in a round, hub task 127, 17 Nov 2026)

The reading of the goal of the family on an execution.  Part of the split of the graph-agent
engine by assumption (`ownscratch/assumption-split-agents/`).

**17 Nov 2026 (hub task 127, APPROVAL #127, F3 and F7).**

* **F3, ports instead of indices.**  The old reading asked every agent to output the **index**
  of the root and of the parent and children of its node.  The nodes are anonymous: the view
  of an agent carries no node index, so on the two-node graph the swap of the two nodes maps
  every run to a run with the same views and outputs, and no algorithm meets the old goal on
  both starts (audit #127, F3: the row `obligation_Chand2025Trees_dispersed_0` was false in
  the model).  The source asks for less: \"construct a BFS tree of G such that each edge in
  the BFS tree is known to at least one of its endpoint agents\" ([Chand2025Trees] §2.1 (3),
  PDF p. 4).  The goal is now read **by ports**, reusing the fields of `BFSOutput` (no
  `Core.lean` change): `root ≠ 0` is the flag \"my node is the root\", `parent = some q` is the
  port `q` of the agent's node leading to its parent, and `children` are the ports of the
  agent's node leading to its children.  `BfsPortsAt` asks that the agents at the root, and
  only they, declare it; that every port an agent claims is right (a claimed parent port
  leads to the parent of its node, a claimed child port to a child); and that every edge of
  the tree is known, by its port, to an agent at one of its two ends.
* **F7, the round.**  `holdsAt` read the run, not the round, so the engine's time was `0` for
  every algorithm that solves.  `bfsAgentsHoldsAt e t` fixes one BFS tree and asks
  `BfsPortsAt` in round `t` and in every later round (the convention of APPROVAL #125).

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §2.1 (3), read by ports, in one round (APPROVAL #127, F3) | `BfsPortsAt` | DEFINED |
| the same, from round `t` on, with one fixed BFS tree (F7) | `bfsAgentsHoldsAt` | DEFINED |
| the goal on a run: in some round | `bfsAgentsRead` | DEFINED |
| the goal, once it holds, holds in every later round | `bfsAgentsHoldsAt_mono` | PROVED |
| the run reading is the goal in some round | `bfsAgentsRead_iff` | PROVED |
| sanity, non-trivial: if no agent ever declares the root, the goal fails in every round | `not_bfsAgentsHoldsAt_of_no_root` | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open AtlasAxis

/-- **The BFS tree `(r, parent)` is known by ports in one round** ([Chand2025Trees] §2.1 (3);
APPROVAL #127, F3), for the agents at the nodes `pos` with the BFS outputs `out`:

* some agent stands on the root, and the agents that declare the root (`root ≠ 0`) are
  exactly the agents on it;
* a parent port an agent claims is a port of its node that leads to the parent of its node;
* a child port an agent claims is a port of its node that leads to a child of its node;
* every edge `{v, parent v}` of the tree is known by its port to an agent at one of its ends:
  an agent on `v` claims the port of `v` leading to `parent v` as its parent port, or an agent
  on `parent v` claims the port leading to `v` as a child port. -/
def BfsPortsAt (w : GraphAgentInstance) {k : ℕ} (pos : Fin k → Fin w.n)
    (out : Fin k → Option BFSOutput) (r : Fin w.n) (parent : Fin w.n → Option (Fin w.n)) :
    Prop :=
  (∃ i, pos i = r) ∧
  (∀ i, (∃ b, out i = some b ∧ b.root ≠ 0) ↔ pos i = r) ∧
  (∀ i b, out i = some b → ∀ q, b.parent = some q →
    ∃ p : Fin w.D, p.val = q ∧ p.val < w.G.degree (pos i) ∧
      parent (pos i) = some (w.G.nbr (pos i) p)) ∧
  (∀ i b, out i = some b → ∀ q ∈ b.children,
    ∃ p : Fin w.D, p.val = q ∧ p.val < w.G.degree (pos i) ∧
      parent (w.G.nbr (pos i) p) = some (pos i)) ∧
  (∀ v u, parent v = some u → ∃ i b, out i = some b ∧
    ((pos i = v ∧ ∃ p : Fin w.D, p.val < w.G.degree v ∧ w.G.nbr v p = u ∧
        b.parent = some p.val) ∨
      (pos i = u ∧ ∃ p : Fin w.D, p.val < w.G.degree u ∧ w.G.nbr u p = v ∧
        p.val ∈ b.children)))

/-- The **goal** of the family `bfs-agents`, read **in the round `t`** of an execution: there
is a BFS tree of the graph that the agents know by ports (`BfsPortsAt`) in round `t` and in
every later round (APPROVAL #127, F3 and F7). -/
noncomputable def bfsAgentsHoldsAt {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (t : ℕ) : Prop :=
  ∃ r : Fin w.n, ∃ parent : Fin w.n → Option (Fin w.n),
    Specs.IsBFSTree w.H r parent ∧
      ∀ t' ≥ t, BfsPortsAt w (agentPosition e t') (fun i => (algorithmOutput e t' i).bfs)
        r parent

/-- The **goal** of the family `bfs-agents`, read on an execution: it holds in some round
([Chand2025Trees], §2.1). -/
noncomputable def bfsAgentsRead {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : Prop :=
  ∃ t, bfsAgentsHoldsAt e t

/-- **The goal in a round holds in every later round** (the convention of APPROVAL #125). -/
theorem bfsAgentsHoldsAt_mono {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {e : GraphAgentExecution a w} {t t' : ℕ} (h : bfsAgentsHoldsAt e t) (htt' : t ≤ t') :
    bfsAgentsHoldsAt e t' := by
  obtain ⟨r, parent, hT, h⟩ := h
  exact ⟨r, parent, hT, fun s hs => h s (le_trans htt' hs)⟩

/-- **The run reading is the goal in some round.** -/
theorem bfsAgentsRead_iff {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : bfsAgentsRead e ↔ ∃ t, bfsAgentsHoldsAt e t :=
  Iff.rfl

/-- **Sanity, the goal is not trivial**: if no agent ever declares the root, the goal fails in
every round -- some agent stands on the root of the tree, and the agents on the root are
exactly the ones that declare it. -/
theorem not_bfsAgentsHoldsAt_of_no_root {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (t : ℕ)
    (hroot : ∀ t i b, (algorithmOutput e t i).bfs = some b → b.root = 0) :
    ¬ bfsAgentsHoldsAt e t := by
  rintro ⟨r, parent, -, h⟩
  obtain ⟨⟨i, hi⟩, hdecl, -⟩ := h t le_rfl
  obtain ⟨b, hb, hne⟩ := (hdecl i).mpr hi
  exact hne (hroot t i b hb)

end MobilityMatters.Assemble.GraphAgents

-- ## The meaning of the goal (13 Nov 2026; by ports, in a round, hub task 127, 17 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.BfsAgents.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `bfsAgents`**: in a round, a BFS tree is known by ports from that
round on (`bfsAgentsHoldsAt`); on a run, in some round (`bfsAgentsRead`). -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.bfsAgents = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.bfsAgents = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.bfsAgents = .rendezvous)
  holdsAt := fun _ _ _ {_} {_} e t =>
      bfsAgentsHoldsAt e t
  read := fun _ _ _ _ _ e =>
      bfsAgentsRead e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.BfsAgents.Goal
