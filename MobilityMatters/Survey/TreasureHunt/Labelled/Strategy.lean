module

public import MobilityMatters.Assemble.GraphAgents.TreasureQuantities
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt

@[expose] public section

/-!
# Treasure hunt with labelled nodes: the hunter as a walk strategy ([Bouchard2023Almost], Theorem 5.1)

The engine-free half of the row `obligation_Bouchard2023Almost_labelled_0` (hub task 913). A
single hunter with an unbounded register is a `Strategy`: an initial register and a decision
that reads the degree bound, the label of the node, its degree, the arrival ports of its ports
and the register, and returns the new register and the port to leave by (`none`: stay). On an
instance the strategy is a deterministic walk (`Strategy.run`). `Strategy.Good S C` is the
statement of Theorem 5.1 for the walk, on every instance: every node `v` reachable from the
source is visited within `C * (e(d) * log₂ d) + C` steps, `d = max 2 (dist s v)`, and the
register is bounded on the instance (the walk stops changing its register once the map is
complete; the engine asks for this).

| source | Lean | status |
|---|---|---|
| the hunter (§1.2, PDF p.2) | `Strategy`, `Strategy.step`, `Strategy.run` | DEFINED |
| Theorem 5.1 (PDF p.28), read on the walk | `Strategy.Good` | DEFINED |
| a history policy as a register strategy (the register codes the history; a stay keeps it) | `ofPolicy`, `ofPolicy_step`, `ofPolicy_run` | PROVED |
| Theorem 5.1: `TreasureHunt(x)` has cost `O(e(d) log d)` | `exists_good` | PROVED (from the sorry-free `LabelledHunt.exists_good`, `Labelled/Hunt.lean`, hub task 1872: the algorithm as a history policy) |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledStrategy

open MobilityMatters.Assemble.GraphAgents

/-- A hunter with a register: the initial register, and the decision from the degree bound `D`,
the label of the node, its degree, the arrival ports and the register. -/
structure Strategy where
  init : ℕ
  dec : (D : ℕ) → ℕ → ℕ → (Fin D → Fin D) → ℕ → ℕ × Option (Fin D)

/-- One step of the walk of the strategy on an instance: node and register. -/
def Strategy.step (S : Strategy) (w : GraphAgentInstance) (x : Fin w.n × ℕ) : Fin w.n × ℕ :=
  ((match (S.dec w.D (w.nodeLabel x.1) (w.G.degree x.1) (w.G.rev x.1) x.2).2 with
    | some p => w.G.nbr x.1 p
    | none => x.1),
   (S.dec w.D (w.nodeLabel x.1) (w.G.degree x.1) (w.G.rev x.1) x.2).1)

/-- The walk from the source (the start of agent `0`) after `j` steps. -/
def Strategy.run (S : Strategy) (w : GraphAgentInstance) (j : ℕ) : Fin w.n × ℕ :=
  (S.step w)^[j] (w.start ⟨0, w.hteam⟩, S.init)

/-- **Theorem 5.1 for the walk, with the constant `C`**: on every instance the register is
bounded, and every node `v` reachable from the source is visited within
`C * (e(d) * log₂ d) + C` steps, where `d = max 2 (dist s v)`. -/
def Strategy.Good (S : Strategy) (C : ℕ) : Prop :=
  ∀ w : GraphAgentInstance,
    (∃ B : ℕ, ∀ j : ℕ, (S.run w j).2 ≤ B) ∧
    ∀ v : Fin w.n, w.H.Reachable (w.start ⟨0, w.hteam⟩) v →
      ∃ j : ℕ, j ≤ C * (ballEdges w (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v)) *
          Nat.log 2 (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v))) + C ∧
        (S.run w j).1 = v

/-- The register strategy of a history policy: the register codes the history; on a move the
observation at the node is appended, and a stay leaves the register unchanged. -/
def ofPolicy (P : LabelledHunt.HistPolicy) : Strategy where
  init := Encodable.encode ([] : List LabelledHunt.Obs)
  dec D lab deg rev r :=
    match P.pol D (((Encodable.decode r : Option (List LabelledHunt.Obs)).getD []) ++
        [(lab, deg, List.ofFn fun p : Fin D => (rev p).val)]) with
    | some p => (Encodable.encode (((Encodable.decode r : Option (List LabelledHunt.Obs)).getD []) ++
        [(lab, deg, List.ofFn fun p : Fin D => (rev p).val)]), some p)
    | none => (r, none)

/-- One step of the register strategy is one step of the history walk, the history coded. -/
theorem ofPolicy_step (P : LabelledHunt.HistPolicy) (w : GraphAgentInstance)
    (x : Fin w.n × List LabelledHunt.Obs) :
    (ofPolicy P).step w (x.1, Encodable.encode x.2) =
      ((P.step w x).1, Encodable.encode (P.step w x).2) := by
  obtain ⟨v, h⟩ := x
  simp only [Strategy.step, ofPolicy, LabelledHunt.HistPolicy.step, LabelledHunt.obs,
    Encodable.encodek, Option.getD_some]
  cases P.pol w.D (h ++ [(w.nodeLabel v, w.G.degree v, List.ofFn fun p : Fin w.D => (w.G.rev v p).val)])
    <;> rfl

/-- The run of the register strategy is the history walk, the history coded. -/
theorem ofPolicy_run (P : LabelledHunt.HistPolicy) (w : GraphAgentInstance) (j : ℕ) :
    (ofPolicy P).run w j = ((P.walk w j).1, Encodable.encode (P.walk w j).2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Strategy.run, Function.iterate_succ_apply', ← Strategy.run, ih, ofPolicy_step]
    simp only [LabelledHunt.HistPolicy.walk, Function.iterate_succ_apply']

/-- **[Bouchard2023Almost], Theorem 5.1**: some strategy is good. -/
theorem exists_good : ∃ S : Strategy, ∃ C : ℕ, S.Good C := by
  obtain ⟨P, C, hP⟩ := LabelledHunt.exists_good
  refine ⟨ofPolicy P, C, fun w => ⟨?_, fun v hv => ?_⟩⟩
  · obtain ⟨J, hJ⟩ := (hP w).1
    refine ⟨∑ i ∈ Finset.range (J + 1), Encodable.encode (P.walk w i).2, fun j => ?_⟩
    rw [ofPolicy_run]
    have key : ∀ i, i ≤ J → Encodable.encode (P.walk w i).2 ≤
        ∑ i ∈ Finset.range (J + 1), Encodable.encode (P.walk w i).2 := fun i hi =>
      Finset.single_le_sum (f := fun i => Encodable.encode (P.walk w i).2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rcases le_or_gt j J with h | h
    · exact key j h
    · rw [hJ j h.le]; exact key J le_rfl
  · obtain ⟨j, hj, hjv⟩ := (hP w).2 v hv
    exact ⟨j, hj, by rw [ofPolicy_run]; exact hjv⟩

end MobilityMatters.Survey.TreasureHunt.LabelledStrategy
