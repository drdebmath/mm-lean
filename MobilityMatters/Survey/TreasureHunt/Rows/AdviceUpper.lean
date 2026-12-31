module

public import MobilityMatters.Formalization.Bound.TreasureHunt.Advice
public import MobilityMatters.Survey.TreasureHunt.Advice.Walk
public import MobilityMatters.Survey.TreasureHunt.Advice.GraphCore
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Treasure hunt with advice: the upper bounds of [Miller2015Tradeoffs] (hub task #2977)

The row R1 (Thm 3.1, p.11) over `model_advice_cost` (`Survey/TreasureHunt/AdviceModel.lean`),
assembled from two pieces, and the assembly lemma `claim_of_core` that R2 (Thm 4.1, p.14) also uses:

* `Advice/Walk.lean` (#3088): a register walker run by one agent of the labelled first-hit model;
  a hit of its walk within `C` traversals solves the instance at cost `C` (`walk_solves`);
* `Advice/GraphCore.lean` (#3089): the advice scheme on arbitrary graphs (`graph_core`);
* R2 is not proved here (coordinator ruling 9 Dec 2026): its core `tree_core` (`Advice/TreeCore.lean`)
  is an open research item, and `miller_tree_upper` lives in `Rows/AdviceTreeUpper.lean`, outside this
  task's tree.

**The assembly** (`claim_of_core`): the advised algorithm runs the walker `S K` on the advice `K`;
the oracle gives, on a connected instance of the class, the advice the core provides, and the
empty string elsewhere (so the advice is `O(q)` on every instance, as `Bound.bigO` asks).  The
team is one agent; an admitted instance is connected (`admits_connected`); the class is inhabited
by the path of four nodes with `D = C = e = 3` (`pathWorld_range`, a tree: `pathInst_isTree`).

**Source note** (hub note of 7 Dec 2026): the cost bounds of Lemmas 3.7 and 4.2 are at least `8De`
resp. `8e > C` whenever `β < 1`, so the source's proofs of Thms 3.1 and 4.1 do not certify cost
`C`; R1 is proved through a fixed-width variant of FindTreasure (#3089), R2 needs a new argument.

| Source | Lean | Status |
|---|---|---|
| Thm 3.1 p.11 (R1) | `miller_graph_upper` | PROVED (through the proved pieces `walk_solves` #3088 and `graph_core` #3089, #3097, #3098; the cost bound is `C` itself, the constant slack is in the advice) |
| Thm 4.1 p.14 (R2) | `miller_tree_upper` | NOT PROVED here: research item #3180 (`Rows/AdviceTreeUpper.lean`) |
| R1 class inhabited | `miller_graph_upper_inhabited` | PROVED |
| a core and the walker bridge give the row | `claim_of_core` | PROVED |
| the path world is in the tree range | `pathWorld_treeRange` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceUpper

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Survey.TreasureHunt.AdviceWalk

/-- An instance admitted by the advice-hunt model has a connected graph: connectivity is one of the instance conditions of `model_advice_hunt`, and this lemma extracts it. `claim_of_core` uses it to apply the core only on connected instances. -/
theorem admits_connected {a : model_advice_hunt.Algo} {w : GraphAgentInstance × ℕ}
    (hw : model_advice_hunt.admits a w) : w.1.H.Connected := by
  obtain ⟨-, hinst⟩ := hw
  obtain ⟨-, -, -, -, -, htop, -⟩ := hinst
  exact htop

/-- The advised algorithm of the assembly: for a walker family `S` indexed by the advice string, the agent runs the walker `S s` on the advice `s` that the oracle `sel` gives for the instance. The final field is `rfl`, since the algorithm is `walkAlgo (S s)` by construction. -/
def advised (S : List Bool → Walker) (sel : GraphAgentInstance × ℕ → List Bool) :
    AdvisedAlgo model_advice_hunt :=
  ⟨fun s => walkAlgo (S s), sel, fun _ => rfl⟩

/-- Assembly lemma. Suppose a walker family `S` and a constant `K` give, on every connected instance of class `P`, an advice string of length at most `K * q w + K` whose walker hits the treasure. Then `model_advice_cost` satisfies the claim on `P`: cost exactly `C` (`Bound.exact 1`) with advice `O(q)`. The oracle returns the core advice on connected instances of `P` and the empty string elsewhere; the class is shown inhabited by `(pathInst, 3)` through hypothesis `hP0`. Used by `miller_graph_upper` (R1) and by R2. -/
theorem claim_of_core (P : GraphAgentInstance × ℕ → Prop) (q : GraphAgentInstance × ℕ → ℕ)
    (hP0 : P (pathInst, 3))
    (hcore : ∃ (S : List Bool → Walker) (K : ℕ), ∀ w : GraphAgentInstance × ℕ,
      w.1.H.Connected → P w → ∃ s : List Bool, s.length ≤ K * q w + K ∧ (S s).Hits w.1 w.2) :
    ClaimOn model_advice_cost P (Bound.exact 1) .finite (Bound.bigO q) .finite := by
  classical
  obtain ⟨S, K, hS⟩ := hcore
  let sel : GraphAgentInstance × ℕ → List Bool := fun w =>
    if h : w.1.H.Connected ∧ P w then Classical.choose (hS w h.1 h.2) else []
  refine ⟨advised S sel, fun _ => rfl, trivial, ⟨K, fun w => ?_⟩, trivial,
    ⟨(pathInst, 3), pathWorld_admits _ rfl, hP0⟩, fun w hw hPw => ?_⟩
  · show (sel w).length ≤ K * q w + K
    by_cases h : w.1.H.Connected ∧ P w
    · simp only [sel, h, and_self, ↓reduceDIte]
      exact (Classical.choose_spec (hS w h.1 h.2)).1
    · simp only [sel, h, ↓reduceDIte, List.length_nil]
      exact Nat.zero_le _
  · have hw' : model_advice_hunt.admits (walkAlgo (S (sel w))) w := hw
    have h : w.1.H.Connected ∧ P w := ⟨admits_connected hw', hPw⟩
    have hsel : sel w = Classical.choose (hS w h.1 h.2) := by
      simp only [sel, h, and_self, ↓reduceDIte]
    show model_advice_hunt.Solves (walkAlgo (S (sel w))) w
    rw [hsel] at hw' ⊢
    exact walk_solves _ w hw' (Classical.choose_spec (hS w h.1 h.2)).2

/-- The path instance `pathInst` is a tree: it is connected and has one edge fewer than nodes (4 nodes, 3 edges, from `pathInst_edges`). With `pathWorld_range` it puts the path world in the tree range (`pathWorld_treeRange`). -/
theorem pathInst_isTree : pathInst.H.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨pathInst_connected, ?_⟩
  have h := pathInst_edges
  unfold instanceEdges at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← SimpleGraph.edgeFinset_card]
  convert congrArg (· + 1) h using 2
  · congr!
  · rfl

theorem pathWorld_treeRange : MillerTreeRange (pathInst, 3) :=
  ⟨pathWorld_range, pathInst_isTree⟩

theorem miller_graph_upper :
    Claims.treasure_hunt.obligation_Miller2015Tradeoffs_advice_0_at_model :=
  claim_of_core (fun w => MillerRange w) millerGraphBound pathWorld_range
    AdviceGraphCore.graph_core

theorem miller_graph_upper_inhabited :
    Claims.treasure_hunt.obligation_Miller2015Tradeoffs_advice_0_at_model_inhabited :=
  ⟨noAdvice walkerHunter, (pathInst, 3), pathWorld_admits _ rfl, pathWorld_range⟩

end MobilityMatters.Survey.TreasureHunt.AdviceUpper
