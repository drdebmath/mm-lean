module

public import MobilityMatters.Assemble.GraphAgents.TreasureQuantities
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Assemble

@[expose] public section

/-!
# Treasure hunt with labelled nodes: the hunter as a history policy ([Bouchard2023Almost], Theorem 5.1)

Engine-free and register-free core of the row `obligation_Bouchard2023Almost_labelled_0` (hub tasks
913, 1867). A hunter with unbounded memory is described by a **history policy**: from the degree
bound `D` and the list of its observations so far (at each node where it decided, and at the
current node: the label of the node, its degree and the arrival ports `G.rev v p` of its ports,
as numbers), it returns the port to leave by (`none`: stay). Since the policy is a function, the
hunter can recompute every port it took from prefixes of its history, so the history is its whole
knowledge. On an instance the policy is a deterministic walk (`HistPolicy.walk`); a step that
stays leaves the walk unchanged for ever.

`HistPolicy.Good P C` is Theorem 5.1 on the walk, on every instance: the walk eventually stops
(once its map is complete), and every node `v` reachable from the source `s` is visited within
`C * (e(d) * log₂ d) + C` steps, `d = max 2 (dist s v)`. Task 1867 turns a good policy into a good
register `Strategy` (`Labelled/Strategy.lean`).

| source | Lean | status |
|---|---|---|
| what the agent sees at a node (§1.2) | `Obs`, `obs` | DEFINED |
| the hunter with unbounded memory | `HistPolicy`, `HistPolicy.step`, `HistPolicy.walk` | DEFINED |
| Theorem 5.1 (PDF p.28), read on the walk | `HistPolicy.Good` | DEFINED |
| Theorem 5.1: `TreasureHunt(x)` has cost `O(e(d) log d)` | `exists_good` | PROVED (from the sorry-free pieces 1873-1878, `Labelled/Hunt/*.lean`; `exists_good` is `Algo.exists_good_pol` of `Hunt/Assemble.lean`, the walks agree by definition) |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt

open MobilityMatters.Assemble.GraphAgents

/-- What the hunter observes at a node: its label, its degree and the arrival ports of its ports
(`G.rev v p` for every `p : Fin D`, as numbers). -/
abbrev Obs : Type := ℕ × ℕ × List ℕ

/-- The observation at the node `v` of the instance `w`. -/
def obs (w : GraphAgentInstance) (v : Fin w.n) : Obs :=
  (w.nodeLabel v, w.G.degree v, List.ofFn fun p : Fin w.D => (w.G.rev v p).val)

/-- A hunter with unbounded memory: the port to leave by (`none`: stay), from the degree bound and
the list of observations so far, the current one last. -/
structure HistPolicy where
  pol : (D : ℕ) → List Obs → Option (Fin D)

/-- One step of the walk of a history policy: the node and the history before the step. On a move
the observation at the node is appended; when the policy stays, nothing changes. -/
def HistPolicy.step (P : HistPolicy) (w : GraphAgentInstance) (x : Fin w.n × List Obs) :
    Fin w.n × List Obs :=
  match P.pol w.D (x.2 ++ [obs w x.1]) with
  | some p => (w.G.nbr x.1 p, x.2 ++ [obs w x.1])
  | none => x

/-- The walk of a history policy from the source (the start of agent `0`) after `j` steps. -/
def HistPolicy.walk (P : HistPolicy) (w : GraphAgentInstance) (j : ℕ) : Fin w.n × List Obs :=
  (P.step w)^[j] (w.start ⟨0, w.hteam⟩, [])

/-- **Theorem 5.1 for the walk of a history policy, with the constant `C`**: on every instance the
walk eventually stops, and every node `v` reachable from the source is visited within
`C * (e(d) * log₂ d) + C` steps, where `d = max 2 (dist s v)`. -/
def HistPolicy.Good (P : HistPolicy) (C : ℕ) : Prop :=
  ∀ w : GraphAgentInstance,
    (∃ J : ℕ, ∀ j : ℕ, J ≤ j → P.walk w j = P.walk w J) ∧
    ∀ v : Fin w.n, w.H.Reachable (w.start ⟨0, w.hteam⟩) v →
      ∃ j : ℕ, j ≤ C * (ballEdges w (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v)) *
          Nat.log 2 (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v))) + C ∧
        (P.walk w j).1 = v

/-- **[Bouchard2023Almost], Theorem 5.1**: some history policy is good. -/
theorem exists_good : ∃ P : HistPolicy, ∃ C : ℕ, P.Good C := by
  obtain ⟨pol, C, h⟩ := Algo.exists_good_pol
  exact ⟨⟨pol⟩, C, h⟩

end MobilityMatters.Survey.TreasureHunt.LabelledHunt
