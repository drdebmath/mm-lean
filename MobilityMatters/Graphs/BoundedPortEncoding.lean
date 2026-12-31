module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Common.UniversalCoverWord

@[expose] public section

/-!
# Finite transition tables for port-labelled graphs

An elementary encoding used by finite-state arguments: a port-labelled graph on
`Fin n` embeds into a table with `N` states and `N` actions whenever `n ≤ N`.
States outside the graph stay fixed.  Every actual edge in the table has a return
action, because the graph records the port at the other endpoint.

This file is deliberately independent of the universal-cover development; that
development can use `next` and `next_edge_returns` as its transition system.
-/

namespace MobilityMatters.Graphs.AgentsRound

open Classical

variable {n N D : ℕ}

/-- Taking a valid port traverses its edge; an invalid port leaves the agent in
place. -/
def portAction {V : Type*} (G : PortGraph V D) (v : V) (a : Fin N) : V :=
  if h : a.val < G.degree v then
    G.nbr v ⟨a.val, lt_of_lt_of_le h (G.degree_le v)⟩
  else v

/-- Distinct valid ports at a node lead to distinct nodes, so the degree of a node
is at most the number of nodes. -/
theorem degree_le_card [Fintype V] {D : ℕ} (G : PortGraph V D) (v : V) :
    G.degree v ≤ Fintype.card V := by
  let toNode : Fin (G.degree v) → V := fun p =>
    G.nbr v (Fin.castLE (G.degree_le v) p)
  have hinj : Function.Injective toNode := by
    intro p q hpq
    apply Fin.ext
    by_contra hneq
    have hp : (Fin.castLE (G.degree_le v) p).val < G.degree v := p.isLt
    have hq : (Fin.castLE (G.degree_le v) q).val < G.degree v := q.isLt
    have hports : Fin.castLE (G.degree_le v) p ≠ Fin.castLE (G.degree_le v) q := by
      intro heq
      apply hneq
      exact congrArg Fin.val (Fin.castLE_injective (G.degree_le v) heq)
    exact (G.nbr_inj v _ _ hp hq hports) hpq
  simpa using Fintype.card_le_of_injective toNode hinj

variable (G : PortGraph (Fin n) D) (hn : n ≤ N)

/-- Embed the nodes of the graph into the first `n` entries of the table. -/
def embedNode (v : Fin n) : Fin N := Fin.castLE hn v

/-- The padded transition table.  A state among the first `n` states acts as its
corresponding graph node; every extra state is fixed. -/
def next (x a : Fin N) : Fin N :=
  if hx : x.val < n then
    Fin.castLE hn (portAction G ⟨x.val, hx⟩ a)
  else x

@[simp]
theorem next_embed (v : Fin n) (a : Fin N) :
    next G hn (embedNode hn v) a = Fin.castLE hn (portAction G v a) := by
  simp [next, embedNode]

/-- Evaluating an action word in the padded table from an embedded node agrees
with evaluating it in the port graph and embedding the resulting node. -/
theorem eval_embed (v : Fin n) (word : List (Fin N)) :
    MobilityMatters.Common.UniversalCoverWord.eval (next G hn) (embedNode hn v) word =
      embedNode hn
        (MobilityMatters.Common.UniversalCoverWord.eval (portAction G) v word) := by
  induction word generalizing v with
  | nil => rfl
  | cons a rest ih =>
      simp only [MobilityMatters.Common.UniversalCoverWord.eval]
      rw [next_embed]
      exact ih (portAction G v a)

/-- A padded state remains fixed under every action. -/
theorem next_padded (x a : Fin N) (hx : n ≤ x.val) : next G hn x a = x := by
  simp [next, Nat.not_lt.mpr hx]

/-- Every edge taken by the table can be traversed back in one further action;
otherwise the first action was already a stay. -/
theorem next_edge_returns (x a : Fin N) :
    x = next G hn x a ∨ ∃ b : Fin N, next G hn (next G hn x a) b = x := by
  by_cases hx : x.val < n
  · let v : Fin n := ⟨x.val, hx⟩
    by_cases ha : a.val < G.degree v
    · right
      let p : Fin D := ⟨a.val, lt_of_lt_of_le ha (G.degree_le v)⟩
      have hneighbor : G.degree (G.nbr v p) ≤ n := by
        simpa using degree_le_card G (G.nbr v p)
      let b : Fin N := ⟨(G.rev v p).val,
        lt_of_lt_of_le (G.rev_valid v p ha) (Nat.le_trans hneighbor hn)⟩
      have hb : b.val < G.degree (G.nbr v p) := G.rev_valid v p ha
      refine ⟨b, ?_⟩
      apply Fin.ext
      simp [next, hx, v, portAction, ha, b, hb, p, G.rev_spec v p ha]
    · left
      apply Fin.ext
      simp [next, hx, v, portAction, ha]
  · left
    simp [next, hx]

/-- The padded transition table is reversible in the sense used by the
universal-word theorem. -/
theorem next_reversible :
    MobilityMatters.Common.UniversalCoverWord.Reversible (next G hn) := by
  intro x a
  rcases next_edge_returns G hn x a with hstay | ⟨b, hb⟩
  · exact ⟨[], by simpa [MobilityMatters.Common.UniversalCoverWord.eval] using hstay.symm⟩
  · exact ⟨[b], by simpa [MobilityMatters.Common.UniversalCoverWord.eval] using hb⟩

/-- A graph edge represented by a valid outgoing port is reachable in one table
action. -/
theorem reaches_adjacent_of_port {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hcompatible : ∀ v w, H.Adj v w ↔ ∃ p : Fin D,
      p.val < G.degree v ∧ G.nbr v p = w) (v w : Fin n) (hvw : H.Adj v w) :
    MobilityMatters.Common.UniversalCoverWord.Reaches (next G hn)
      (embedNode hn v) (embedNode hn w) := by
  obtain ⟨p, hp, hpn⟩ := (hcompatible v w).mp hvw
  have hdegree : G.degree v ≤ n := by simpa using degree_le_card G v
  let a : Fin N := ⟨p.val, lt_of_lt_of_le hp (Nat.le_trans hdegree hn)⟩
  refine ⟨[a], ?_⟩
  simp [MobilityMatters.Common.UniversalCoverWord.eval, next, embedNode, portAction,
    hp, hpn, a]

/-- If the simple graph is connected and its edges are exactly the edges listed by
the port graph, every embedded node is reachable in the padded transition table. -/
theorem reaches_of_connected {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hconnected : H.Connected)
    (hcompatible : ∀ v w, H.Adj v w ↔ ∃ p : Fin D,
      p.val < G.degree v ∧ G.nbr v p = w) (v w : Fin n) :
    MobilityMatters.Common.UniversalCoverWord.Reaches (next G hn)
      (embedNode hn v) (embedNode hn w) := by
  have hrt : Relation.ReflTransGen H.Adj v w :=
    (H.reachable_iff_reflTransGen v w).mp (hconnected.preconnected v w)
  induction hrt with
  | refl => exact ⟨[], rfl⟩
  | tail hseq hadj ih =>
      exact MobilityMatters.Common.UniversalCoverWord.reaches_trans ih
        (reaches_adjacent_of_port G hn hcompatible _ _ hadj)

end MobilityMatters.Graphs.AgentsRound
