module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedSod

@[expose] public section

/-!
# Black hole search with a sense of direction: the lower half of `Θ(n²)` does not transfer

The survey records the cost of `async-sod` as tight, `Θ(n²)` moves, after [Dobrev2006Searching].
The upper half is proved over the generated model (`GeneratedSod.result_async_sod`, at most
`16n² + 6` moves).  This file records why the **lower half** is not the paper's theorem in the
generated model `Models.model_async_sod`, and proves the one fact the argument rests on.

## What the paper proves

[Dobrev2006Searching], Theorem 4.2 (and §1.2: "types of sense of direction that, if present,
impose an `Ω(n²)` worst-case cost on any generic **two-agent** algorithm"):

* the algorithm has **two agents**;
* it must work under **every** sense of direction, and the adversary uses one in particular,
  the **neighbouring** sense of direction: the label of a link at `x` towards `z` is the name of
  `z`, the same at every neighbour of `z` (`λx{x,z} = λy{y,w} ↔ z = w`), with the coding
  "the last label of the walk";
* labels come from an arbitrary set, so an agent learns the labels at a node (the names of
  its neighbours) only when it gets there, and the adversary chooses them as it plays: it
  builds the graph (a ring of triangles) while the agents explore, and "directs" two agents
  that explore without communicating into the same black hole (Figure 7(b)).

## Why it does not transfer to the generated model

The generated model differs in the two places the proof uses:

1. **The labels are the ports `0, …, deg x - 1`** (`BlackHoleModel.follow`), not names.  Under
   such labels the neighbouring sense of direction does not exist on any admitted instance
   (`no_neighbouring`, `lastLabel_not_weakSoD` below): port `0` of `x` leads to some `u`,
   port `0` of `u` would have to lead to the same node, and `u` would carry a loop.
2. **The coding is given in advance, as a function on every port sequence**
   (`SodAlgo.P n D c`).  Since every potential walk is a sequence of known labels, the
   algorithm knows, before any move, whether any two potential walks from a node would end at
   the same node.  The adversary of Theorem 4.2 cannot "direct" two agents into the same node
   by naming the unexplored nodes as it plays: whether two walks meet is fixed by the coding
   the algorithm already holds.

In addition, `NeedsOmegaTime` quantifies over algorithms with **any** team (`SodAlgo.k` is a
constant chosen by the algorithm), while Theorem 4.2 is for two agents; the paper says nothing
about three or more agents with a sense of direction.

So the statement `NeedsOmegaTime model_async_sod (fun w => w.n ^ 2)` is **neither proved by
the paper nor refuted here**: its truth in this model is open.  (It is not degenerate: the
bound grows with `n`, which the adversary chooses after the constant.)  An instance family
with one coding shared by many graphs exists (the ring `ℤ/M` with ports `±1` and any set of
antipodal chords on port `2`, coded by the sum mod `M`), but there the ring is known and the
cost is `O(n log n)`; whether some family forces `Ω(n²)` is the open part.

The lemmas below are the precise content of point 1.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedSodLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/-- The **neighbouring labelling** of [Dobrev2006Searching], §4, read on the ports of the
model: two links (one at `x`, one at `y`) carry the same label exactly when they lead to the
same node. -/
def NeighbouringLabelling {V : Type*} {D : ℕ} (G : PortGraph V D) : Prop :=
  ∀ x y (p q : Fin D), p.val < G.degree x → q.val < G.degree y →
    (G.nbr x p = G.nbr y q ↔ p = q)

/-- Every admitted graph has a node with a port. -/
theorem exists_port (w : GraphInst) : ∃ x : Fin w.n, ∃ p : Fin w.D, p.val < w.G.degree x := by
  obtain ⟨h3, hc⟩ := w.twoConnected
  rw [Fintype.card_fin] at h3
  have hab : (⟨0, by omega⟩ : Fin w.n) ≠ ⟨2, by omega⟩ := by simp
  have hbz : (⟨1, by omega⟩ : Fin w.n) ≠ ⟨2, by omega⟩ := by simp
  have hne : (⟨0, by omega⟩ : Fin w.n) ≠ ⟨1, by omega⟩ := by simp
  rcases (hc ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ hab hbz).cases_head with h | ⟨c, hac, _⟩
  · exact absurd h hne
  · obtain ⟨_, _, p, hp, _⟩ := hac
    exact ⟨_, p, hp⟩

/-- Port `0` of a node with a port, its neighbour `u`, and port `0` of `u` leading elsewhere. -/
theorem port_zero_chain (w : GraphInst) :
    ∃ (hD : 0 < w.D) (x : Fin w.n), 0 < w.G.degree x ∧ 0 < w.G.degree (w.G.nbr x ⟨0, hD⟩) ∧
      w.G.nbr (w.G.nbr x ⟨0, hD⟩) ⟨0, hD⟩ ≠ w.G.nbr x ⟨0, hD⟩ := by
  obtain ⟨x, p, hp⟩ := exists_port w
  have hD : 0 < w.D := lt_of_le_of_lt (Nat.zero_le _) p.isLt
  have hx : 0 < w.G.degree x := lt_of_le_of_lt (Nat.zero_le _) hp
  have hu : 0 < w.G.degree (w.G.nbr x ⟨0, hD⟩) :=
    lt_of_le_of_lt (Nat.zero_le _) (w.G.rev_valid x ⟨0, hD⟩ hx)
  exact ⟨hD, x, hx, hu, w.noLoops _ ⟨0, hD⟩ hu⟩

/-- **No admitted graph carries the neighbouring labelling**: port `0` of `x` leads to `u`, and
port `0` of `u`, carrying the same label, would lead to `u` itself. -/
theorem no_neighbouring (w : GraphInst) : ¬ NeighbouringLabelling w.G := by
  intro hN
  obtain ⟨hD, x, hx, hu, hloop⟩ := port_zero_chain w
  exact hloop ((hN _ x ⟨0, hD⟩ ⟨0, hD⟩ hu hx).2 rfl)

/-- **The coding of the neighbouring sense of direction ("the last label of the walk") is not
a weak sense of direction of any admitted graph**: the walks `[0]` and `[0, 0]` end with the
same label and at two different nodes. -/
theorem lastLabel_not_weakSoD (w : GraphInst) (f : Option (Fin w.D) → ℕ) :
    ¬ WeakSoD w.G (fun p => f p.getLast?) := by
  intro hS
  obtain ⟨hD, x, hx, hu, hloop⟩ := port_zero_chain w
  have h1 : follow (net w.G) x [⟨0, hD⟩] = some (w.G.nbr x ⟨0, hD⟩) := by
    simp [follow, net, hx]
  have h2 : follow (net w.G) x [⟨0, hD⟩, ⟨0, hD⟩] =
      some (w.G.nbr (w.G.nbr x ⟨0, hD⟩) ⟨0, hD⟩) := by
    simp [follow, net, hx, hu]
  exact hloop ((hS x _ _ _ _ h2 h1).1 rfl)

/-- **No instance of the generated model with the paper's adversary coding is admitted**: the
generated model of `async-sod` admits no instance whose coding reads only the last label, so
the adversary of [Dobrev2006Searching], Theorem 4.2, has no counterpart in it. -/
theorem model_async_sod_no_lastLabel (alg : model_async_sod.Algo) (w : model_async_sod.World)
    (hw : model_async_sod.admits alg w) (f : Option (Fin (w : GraphInst).D) → ℕ)
    (hc : (w : GraphInst).code = fun p => f p.getLast?) : False := by
  have hS : WeakSoD (w : GraphInst).G (w : GraphInst).code := (hw rfl).1
  rw [hc] at hS
  exact lastLabel_not_weakSoD w f hS

#print axioms no_neighbouring
#print axioms lastLabel_not_weakSoD
#print axioms model_async_sod_no_lastLabel

end MobilityMatters.Survey.BlackHoleSearch.GeneratedSodLower
