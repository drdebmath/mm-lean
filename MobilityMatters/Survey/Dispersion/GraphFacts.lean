module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# Small graph and model facts of the family `dispersion` (hub task 421, 20 Nov 2026)

A light lemma file, so that row files need not import heavy solver or row files for a few
facts.  Dedup batch 16 (hub task 4636) removed the copies of these facts from the solver and row
files of the family (`IDDFSSolver`, `UniformRotorUpper`, `UniformRotorSolver`, `GroupDFSRows`,
`TourWalkRows`, `CrashGroupDFSSolver`, `SilentDFSSolver`, `Rows/*`, the bridges); their users
import this file.

| Lean name | origin | status |
|---|---|---|
| `knowledgeOf_control_of_ne_boundN` | `UniformRotorUpper` (copies removed, #4636) | PROVED |
| `clog_five_le` | `UniformRotorUpper` (copy removed, #4636) | PROVED |
| `oneDispInst`, `oneDispInst_connected`, `oneDispInst_tree`, `oneDispInst_ok` (the one-node instance, admitted) | `UniformRotorUpper` (copies removed, #4636) | PROVED |
| `degree_eq_H` (ports = degree in the underlying graph) | `IDDFSSolver` (copies removed, #4636) | PROVED |
| `sum_degree_le` (`∑ ports ≤ 2 m`) | `IDDFSSolver` (copies removed, #4636) | PROVED |
| `look_others_some` (the engine look shows the co-located lights) | `UniformRotorSolver` (copies removed, #4636) | PROVED |
| `mem_of_closed` (a closed set of a connected graph holds every node) | same statement as `Techniques.GraphWalks.TourWalkRing.mem_of_closed`, kept so that this file does not import `TourWalk` | PROVED |
| `n_le_two` (connected, at most one port per node ⇒ at most two nodes) | `IDDFSSolver` (copy removed, #4636) | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.GraphFacts

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

/-- Every knowledge other than `bound-n` scores the control by the memory contents used. -/
theorem knowledgeOf_control_of_ne_boundN (k : Knowledge) (h : k ≠ .boundN) (b u : ℕ) :
    (knowledgeOf k).control b u = Nat.clog 2 u := by
  cases k <;> first | exact absurd rfl h | rfl

/-- `⌈log₂ (5 (D + 1))⌉ ≤ log₂ D + 4`. -/
theorem clog_five_le (D : ℕ) : Nat.clog 2 (5 * (D + 1)) ≤ Nat.log2 D + 4 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.log2_eq_log_two]
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) D
  have : 5 * (D + 1) ≤ 8 * 2 ^ (Nat.log 2 D).succ := by omega
  calc 5 * (D + 1) ≤ 8 * 2 ^ (Nat.log 2 D).succ := this
    _ = 2 ^ (Nat.log 2 D + 4) := by rw [pow_add, pow_succ]; ring

/-! ## The one-node instance -/

/-- The port-labelled graph with one node and no port. -/
def onePG0 : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => p.elim0
  rev := fun _ p => p
  rev_valid := fun _ p => p.elim0
  rev_spec := fun _ p => p.elim0

/-- The instance with one node and one agent (labelled `0`). -/
def oneDispInst : GraphAgentInstance where
  n := 1
  D := 0
  G := onePG0
  H := ⊥
  hAdj := inferInstance
  compat := by
    intro v w
    simp only [SimpleGraph.bot_adj, false_iff, not_exists]
    exact fun p => p.elim0
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The topology `H = ⊥` of the one-node instance `oneDispInst` is connected: its node type `Fin 1`
is nonempty and any two nodes are equal.  Used by `oneDispInst_tree` and `oneDispInst_ok`. -/
theorem oneDispInst_connected : (oneDispInst.H).Connected := by
  have : Nonempty (Fin oneDispInst.n) := ⟨(0 : Fin 1)⟩
  exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩

/-- The topology of the one-node instance is a tree: it is connected (`oneDispInst_connected`)
and the edgeless graph `⊥` is acyclic.  Used by `oneDispInst_ok` for the `tree` topology. -/
theorem oneDispInst_tree : (oneDispInst.H).IsTree :=
  ⟨oneDispInst_connected, SimpleGraph.isAcyclic_bot⟩

/-- The one-node instance is well formed for every axes with unique labels and an arbitrary or
tree topology. -/
theorem oneDispInst_ok (axes : GraphAgentAxes) (hids : axes.ids = .unique)
    (htop : axes.topology = .arbitrary ∨ axes.topology = .tree)
    (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes familyGoal).instanceOk axes oneDispInst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (countOf axes.count).ok _ _
    cases axes.count <;>
      simp [countOf, Assumptions.Model.Count.Any.meaning, Assumptions.Model.Count.KLeN.meaning,
        oneDispInst, Graphs.AtMostNodes, Graphs.AnyCount]
  · show (idsOf axes.ids).admits _
    rw [hids]; intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · show (initialOf axes.initial).ok _
    cases axes.initial
    · trivial
    · intro a b; rfl
    · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · show (topologyOfAxes axes.topology familyGoal.family axes.orientation).ok _
    rcases htop with h | h <;> rw [h]
    · exact oneDispInst_connected
    · exact oneDispInst_tree
  · intro _; exact oneDispInst_connected
  · intro _ u v huv; exact huv.symm
  · show (teamOf axes.team).ok _ _
    cases axes.team <;>
      simp [teamOf, Assumptions.Family.Team.Any.meaning, Assumptions.Family.Team.KEqN.meaning,
        Assumptions.Family.Team.Large.meaning, oneDispInst]
  · exact ⟨partsOf_graphSize_ok _ _ _,
      by show (nodeIdsOf axes.nodeIds).ok _; rw [hnode]; rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-! ## Graph facts -/

/-- The number of ports of a node is its degree in the underlying graph. -/
theorem degree_eq_H (w : GraphAgentInstance) (v : Fin w.n) :
    letI := w.hAdj; w.G.degree v = w.H.degree v := by
  let := w.hAdj
  apply le_antisymm
  · rw [← SimpleGraph.card_neighborSet_eq_degree]
    let f : Fin (w.G.degree v) → w.H.neighborSet v := fun j =>
      ⟨w.G.nbr v ⟨j.val, lt_of_lt_of_le j.isLt (w.G.degree_le v)⟩,
        (w.compat v _).2 ⟨_, j.isLt, rfl⟩⟩
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have : w.G.nbr v ⟨a.val, lt_of_lt_of_le a.isLt (w.G.degree_le v)⟩ =
          w.G.nbr v ⟨b.val, lt_of_lt_of_le b.isLt (w.G.degree_le v)⟩ :=
        congrArg Subtype.val hab
      exact w.G.nbr_inj v _ _ a.isLt b.isLt
        (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) this
    simpa using Fintype.card_le_of_injective f hinj
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : w.H.neighborFinset v ⊆
        (Finset.univ.filter (fun p : Fin w.D => p.val < w.G.degree v)).image (w.G.nbr v) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨p, hp, rfl⟩ := (w.compat v u).1 hu
      exact Finset.mem_image.2 ⟨p, by simp [hp], rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    have := Fin.card_filter_val_lt (n := w.D) (m := w.G.degree v)
    rw [this]
    exact min_le_right _ _

/-- **The sum of the numbers of ports is at most twice the number of edges** (handshaking, with
`degree_eq_H`). -/
theorem sum_degree_le (w : GraphAgentInstance) : ∑ v, w.G.degree v ≤ 2 * instanceEdges w := by
  letI := w.hAdj
  unfold instanceEdges
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_le_sum (fun v _ => (degree_eq_H w v).le)

/-- **What the engine's look shows of the other agents**: in the look of agent `i` under the
configuration `c`, the entry for agent `a` is `some m` exactly when `a ≠ i`, `a` is at the node of
`i` and its light is `m`. -/
theorem look_others_some {w : GraphAgentInstance} (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i a : Fin p.agents) (m : (graphAgentSystem w p).Light) :
    ((graphAgentSystem w p).look env c i).others a = some m ↔
      a ≠ i ∧ (c a).1 = (c i).1 ∧ (c a).2 = m := by
  unfold graphAgentSystem labelledAgentSystem
  dsimp only
  split_ifs with h1 h2 <;> simp_all
  exact Option.some_inj

/-- A set of nodes closed under adjacency, in a connected graph, holds every node. -/
theorem mem_of_closed {V : Type*} {H : SimpleGraph V} (hconn : H.Connected) (S : Finset V) {v : V}
    (hv : v ∈ S) (hcl : ∀ y ∈ S, ∀ z, H.Adj y z → z ∈ S) (z : V) : z ∈ S := by
  obtain ⟨p⟩ := hconn.preconnected v z
  revert hv
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hv => ih (hcl _ hv _ h)

/-- **A connected graph whose nodes have at most one port has at most two nodes.** -/
theorem n_le_two (w : GraphAgentInstance) (hc : w.H.Connected) (hD : w.D ≤ 1) : w.n ≤ 2 := by
  let := w.hAdj
  have hdeg : ∀ v, w.H.degree v ≤ 1 := fun v => by
    rw [← degree_eq_H w v]; exact (w.G.degree_le v).trans hD
  by_contra hn
  have v0 : Fin w.n := ⟨0, by omega⟩
  let S := insert v0 (w.H.neighborFinset v0)
  have hcl : ∀ y ∈ S, ∀ z, w.H.Adj y z → z ∈ S := by
    intro y hy z hz
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_insert_of_mem (by simpa using hz)
    · rw [SimpleGraph.mem_neighborFinset] at hy
      have h1 : v0 ∈ w.H.neighborFinset y := by simpa using hy.symm
      have h2 : z ∈ w.H.neighborFinset y := by simpa using hz
      have hc1 : (w.H.neighborFinset y).card ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg y
      have := Finset.card_le_one.1 hc1 z h2 v0 h1
      rw [this]; exact Finset.mem_insert_self _ _
  have hall : ∀ z, z ∈ S := fun z =>
    mem_of_closed hc S (Finset.mem_insert_self v0 _) hcl z
  have h1 : w.n ≤ S.card := by
    have := Finset.card_le_card (fun z (_ : z ∈ (Finset.univ : Finset (Fin w.n))) => hall z)
    simpa using this
  have h2 : S.card ≤ 2 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg v0; omega
  omega

end MobilityMatters.Survey.Dispersion.GraphFacts
