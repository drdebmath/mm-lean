module

public import MobilityMatters.Survey.DynamicExploration.V1IntervalInhabited
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Fewer than `m - n + 1` agents fail on every graph (hub task 7364)

| Source | Lean name | Status |
|---|---|---|
| Dobrev2020Exploration, Thm 2, p. 150: from a homebase, `m - n + 1` agents are needed on every connected graph, in the model of the variant | `EveryGraphLower` (the statement), `dobrev_theorem_two`, `dobrev_team_ge`; the row `obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model` | PROVED |
| Dobrev2020Exploration, Thm 2, p. 150, for a central scheduler that knows the map and all states, but not the coming snapshots | `central_scheduler_fails` | PROVED |
| Dobrev2020Exploration, Lemma 5, p. 154: the snapshots are connected | part of `Inv.step` | PROVED (for the adversary of this file) |
| Dobrev2020Exploration, Algorithm 2, p. 152, with its special edges, and Lemmas 1, 2 and 4 word for word | none | NOT FORMALISED (a simpler adversary is used) |
| the class of the theorem is inhabited, on `K₄` with one and with two agents | `every_graph_class_inhabited` | PROVED |

**The statement.**  `EveryGraphLower M homebase` says: for every instance `w` of the class with
`team w < edges w + 1 - size w`, every admitted program fails on `w`.  The instance (graph, ports,
homebase, team) comes before the program, so the program may depend on it.  The generated row
`obligation_lb_Dobrev2020Exploration_v_1_interval_0` has this form since 27 Dec 2026; before, it asked
for one bad instance per program, and one agent on `K₄` settled that (hub task 6105).  The subtraction of natural numbers loses
nothing: an admitted footprint is connected, so `n ≤ m + 1`.

**Hypotheses.**  `dobrev_theorem_two`: all agents start at one node (`Rooted`, the homebase of the
source), the team is below the bound, and the model admits the program on the instance (this
includes a connected footprint).  `engine_fails`: the same for any parts of the engine with the
plain exploration goal and synchronous rounds.  `central_scheduler_fails`: a finite connected
graph, one start node, and `k < m - n + 1`.

**The adversary.**  Fix a depth-first search tree of the footprint rooted at the homebase
(`exists_searchTree_univ`), so that each edge joins a node to an ancestor.  Let `d v` be the
number of non-tree edges in the subtree of `v` (`IsLoad`); for the root it is
`m - n + 1` (`load_root`).  In every round each node `v` other than the root accepts a nonempty set of the edges that
lead up from it, and all other edges are absent.  So every snapshot is connected.  Let `f u v` be
the net number of agents that have crossed from `u` to `v`.  The invariant `Inv` says that each
`v` is in one of two states:

* hungry (`Low`): the flow from the parent is at most `d v`, the flow on the other up edges is at
  most `0`, and the subtree of `v` is not all visited;
* full (`High`): the flow on the other up edges is at least `1`, and the flow from the parent is
  at least `d v + 1`, or at least `d v` once the subtree of `v` is all visited.

If some up edge has no net request, `v` accepts one such edge and its flows do not change.
Otherwise `choice` accepts one edge that keeps the state of `v`; if there is none, all up edges
are requested in the same direction, and accepting them all changes the state.  `Inv.step` shows
that a subtree which becomes all visited in a round has a full root before the round, or is a leaf
that is entered over all its edges.  If all nodes were visited, the flows down from the root would
carry at least `m - n + 1` agents (`Inv.load_le_team`).

**Differences from the source.**  The source also tracks a "special" edge per node and treats
nodes that are done separately; the two states above replace both.  The agents of the model see
co-location counts and move reports, and have no sense of direction (hub tasks 218 and 383).
Co-location counts do not break the bound: `central_scheduler_fails` allows any information about
the past.  In that theorem `act` fixes the requests of a round before the adversary chooses the
snapshot and the winners, as on p. 148.

Import closure: 62 files.
-/

namespace MobilityMatters.Survey.DynamicExploration.V1IntervalLowerSource

open Classical

noncomputable section

/-! ## Depth-first search trees -/

section Tree

variable {V : Type*}

/-- A depth-first search tree on the node set `S` with root `r`: `lt a b` says that `a` is a proper
ancestor of `b`, and `par` gives the parent.  Every edge inside `S` joins a node to an ancestor. -/
structure SearchTree (H : SimpleGraph V) (S : Set V) (r : V) (lt : V → V → Prop) (par : V → V) :
    Prop where
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  mem : ∀ {a b}, lt a b → a ∈ S ∧ b ∈ S
  comp : ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → lt a b ∨ lt b a
  parent : ∀ v ∈ S, v ≠ r → H.Adj (par v) v ∧ lt (par v) v
  root : ∀ v ∈ S, v ≠ r → lt r v
  child : ∀ {v w}, lt v w → ∃ c, c ≠ r ∧ par c = v ∧ (c = w ∨ lt c w)

/-- `b` is reached from `a` by edges whose far ends lie in `S`. -/
def Within (H : SimpleGraph V) (S : Set V) : V → V → Prop :=
  Relation.ReflTransGen fun a b => H.Adj a b ∧ b ∈ S

/-- Every node set connected from `r` has a depth-first search tree with root `r`. -/
theorem exists_searchTree [Finite V] (H : SimpleGraph V) (N : ℕ) : ∀ (S : Set V) (r : V),
    S.ncard = N → r ∈ S → (∀ v ∈ S, Within H S r v) → ∃ lt par, SearchTree H S r lt par := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S r hN hr hS
  by_cases hone : ∃ v ∈ S, v ≠ r
  swap
  · have hall : ∀ v ∈ S, v = r := fun v hv => by_contra fun h => hone ⟨v, hv, h⟩
    refine ⟨fun _ _ => False, id, fun _ h => h, fun h _ => h, fun h => h.elim, ?_, ?_, ?_,
      fun h => h.elim⟩
    · intro a ha b hb hab
      rw [hall a ha, hall b hb] at hab
      exact (hab.ne rfl).elim
    · exact fun v hv h => (h (hall v hv)).elim
    · exact fun v hv h => (h (hall v hv)).elim
  obtain ⟨v₀, hv₀, hne₀⟩ := hone
  obtain ⟨y, hry, hyS⟩ : ∃ y, H.Adj r y ∧ y ∈ S := by
    rcases Relation.ReflTransGen.cases_head (hS v₀ hv₀) with h | ⟨y, h, _⟩
    · exact (hne₀ h.symm).elim
    · exact ⟨y, h⟩
  have hyr : y ≠ r := hry.ne'
  let C : Set V := {v | Within H (S \ {r}) y v}
  have hyC : y ∈ C := Relation.ReflTransGen.refl
  have hCS : ∀ v ∈ C, v ∈ S ∧ v ≠ r := by
    intro v hv
    rcases Relation.ReflTransGen.cases_tail hv with h | ⟨_, _, h⟩
    · exact h ▸ ⟨hyS, hyr⟩
    · exact ⟨h.2.1, h.2.2⟩
  have hrC : r ∉ C := fun h => (hCS r h).2 rfl
  have hcl : ∀ a ∈ C, ∀ b ∈ S, b ≠ r → H.Adj a b → b ∈ C := fun a ha b hb hbr hab =>
    Relation.ReflTransGen.tail ha ⟨hab, hb, hbr⟩
  have hCC : ∀ v ∈ C, Within H C y v := by
    intro v hv
    have hv' : Within H (S \ {r}) y v := hv
    induction hv' with
    | refl => exact Relation.ReflTransGen.refl
    | tail h1 h2 ih' => exact (ih' h1).tail ⟨h2.1, Relation.ReflTransGen.tail h1 h2⟩
  have hDD : ∀ v, Within H S r v → v ∈ C ∨ Within H (S \ C) r v := by
    intro v hv
    induction hv with
    | refl => exact Or.inr Relation.ReflTransGen.refl
    | @tail a b _ h2 ih' =>
      by_cases hbr : b = r
      · exact Or.inr (hbr ▸ Relation.ReflTransGen.refl)
      by_cases hbC : b ∈ C
      · exact Or.inl hbC
      rcases ih' with h | h
      · exact Or.inl (hcl a h b h2.2 hbr h2.1)
      · exact Or.inr (h.tail ⟨h2.1, h2.2, hbC⟩)
  have hcC : C.ncard < N := hN ▸ Set.ncard_lt_ncard
    ⟨fun v hv => (hCS v hv).1, fun h => hrC (h hr)⟩ (Set.toFinite S)
  have hcD : (S \ C).ncard < N := hN ▸ Set.ncard_lt_ncard
    ⟨Set.sdiff_subset, fun h => (h hyS).2 hyC⟩ (Set.toFinite S)
  obtain ⟨lC, pC, hC⟩ := ih _ hcC C y rfl hyC hCC
  obtain ⟨lD, pD, hD⟩ := ih _ hcD (S \ C) r rfl ⟨hr, hrC⟩
    (fun v hv => (hDD v (hS v hv.1)).resolve_left hv.2)
  have hDr : ∀ a, ¬ lD a r := by
    intro a h
    by_cases ha : a = r
    · exact hD.irrefl r (ha ▸ h)
    · exact hD.irrefl r (hD.trans (hD.root a (hD.mem h).1 ha) h)
  refine ⟨fun a b => lC a b ∨ lD a b ∨ (a = r ∧ b ∈ C),
    fun v => if v = y then r else if v ∈ C then pC v else pD v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a (h | h | ⟨rfl, h⟩)
    · exact hC.irrefl a h
    · exact hD.irrefl a h
    · exact hrC h
  · rintro a b c (h | h | ⟨rfl, h⟩) (h' | h' | ⟨rfl, h'⟩)
    · exact Or.inl (hC.trans h h')
    · exact ((hD.mem h').1.2 (hC.mem h).2).elim
    · exact (hrC (hC.mem h).2).elim
    · exact ((hD.mem h).2.2 (hC.mem h').1).elim
    · exact Or.inr (Or.inl (hD.trans h h'))
    · exact (hDr _ h).elim
    · exact Or.inr (Or.inr ⟨rfl, (hC.mem h').2⟩)
    · exact ((hD.mem h').1.2 h).elim
    · exact (hrC h).elim
  · rintro a b (h | h | ⟨rfl, h⟩)
    · exact ⟨(hCS a (hC.mem h).1).1, (hCS b (hC.mem h).2).1⟩
    · exact ⟨(hD.mem h).1.1, (hD.mem h).2.1⟩
    · exact ⟨hr, (hCS b h).1⟩
  · intro a ha b hb hab
    by_cases h1 : a ∈ C <;> by_cases h2 : b ∈ C
    · exact (hC.comp a h1 b h2 hab).imp Or.inl Or.inl
    · have hbr : b = r := by_contra fun h => h2 (hcl a h1 b hb h hab)
      exact Or.inr (Or.inr (Or.inr ⟨hbr, h1⟩))
    · have har : a = r := by_contra fun h => h1 (hcl b h2 a ha h hab.symm)
      exact Or.inl (Or.inr (Or.inr ⟨har, h2⟩))
    · exact (hD.comp a ⟨ha, h1⟩ b ⟨hb, h2⟩ hab).imp (fun h => Or.inr (Or.inl h))
        (fun h => Or.inr (Or.inl h))
  · intro v hv hvr
    by_cases hvy : v = y
    · subst hvy
      exact ⟨by simpa using hry, Or.inr (Or.inr ⟨by simp, hyC⟩)⟩
    by_cases hvC : v ∈ C
    · simp only [ite_eq_right hvy, ite_eq_left hvC]
      exact ⟨(hC.parent v hvC hvy).1, Or.inl (hC.parent v hvC hvy).2⟩
    · simp only [ite_eq_right hvy, ite_eq_right hvC]
      exact ⟨(hD.parent v ⟨hv, hvC⟩ hvr).1, Or.inr (Or.inl (hD.parent v ⟨hv, hvC⟩ hvr).2)⟩
  · intro v hv hvr
    by_cases hvC : v ∈ C
    · exact Or.inr (Or.inr ⟨rfl, hvC⟩)
    · exact Or.inr (Or.inl (hD.root v ⟨hv, hvC⟩ hvr))
  · rintro v w (h | h | ⟨rfl, h⟩)
    · obtain ⟨c, hcy, hpc, hcw⟩ := hC.child h
      have hcC' : c ∈ C := by
        rcases hcw with rfl | h'
        · exact (hC.mem h).2
        · exact (hC.mem h').1
      exact ⟨c, (hCS c hcC').2, by simp only [ite_eq_right hcy, ite_eq_left hcC', hpc], hcw.imp_right Or.inl⟩
    · obtain ⟨c, hcr, hpc, hcw⟩ := hD.child h
      have hcD' : c ∈ S \ C := by
        rcases hcw with rfl | h'
        · exact (hD.mem h).2
        · exact (hD.mem h').1
      have hcy : c ≠ y := fun h' => hcD'.2 (h' ▸ hyC)
      exact ⟨c, hcr, by simp only [ite_eq_right hcy, ite_eq_right hcD'.2, hpc],
        hcw.imp_right fun h' => Or.inr (Or.inl h')⟩
    · refine ⟨y, hyr, by simp only [ite_true], ?_⟩
      by_cases hwy : w = y
      · exact Or.inl hwy.symm
      · exact Or.inr (Or.inl (hC.root w h hwy))

/-- A connected graph has a depth-first search tree from every node. -/
theorem exists_searchTree_univ [Finite V] (H : SimpleGraph V) (hH : H.Connected) (h : V) :
    ∃ lt par, SearchTree H Set.univ h lt par := by
  refine exists_searchTree H _ Set.univ h rfl trivial fun v _ => ?_
  have hr := (SimpleGraph.reachable_iff_reflTransGen h v).1 (hH.preconnected h v)
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.tail (ih trivial) ⟨h2, trivial⟩

end Tree

/-! ## The load of a subtree -/

section Load

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {h : V} {lt : V → V → Prop} {par : V → V}

theorem SearchTree.wf (T : SearchTree H Set.univ h lt par) : WellFounded lt := by
  have : IsTrans V lt := ⟨fun _ _ _ => T.trans⟩
  have : Std.Irrefl lt := ⟨T.irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl lt

theorem SearchTree.wf_swap (T : SearchTree H Set.univ h lt par) :
    WellFounded fun a b => lt b a := by
  have : IsTrans V fun a b => lt b a := ⟨fun _ _ _ h1 h2 => T.trans h2 h1⟩
  have : Std.Irrefl fun a b => lt b a := ⟨T.irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

omit [Fintype V] in
theorem SearchTree.asymm (T : SearchTree H Set.univ h lt par) {a b : V} (h1 : lt a b) :
    ¬ lt b a := fun h2 => T.irrefl a (T.trans h1 h2)

omit [Fintype V] in
theorem SearchTree.not_lt_root (T : SearchTree H Set.univ h lt par) (a : V) : ¬ lt a h := by
  intro h1
  by_cases ha : a = h
  · exact T.irrefl h (ha ▸ h1)
  · exact T.asymm h1 (T.root a trivial ha)

/-- `d` counts the non-tree edges of each subtree (`d(v)` of the source, p. 150), written as a
recursion over the edges that lead down from the node. -/
def IsLoad (H : SimpleGraph V) (lt : V → V → Prop) (par : V → V) (d : V → ℕ) : Prop :=
  ∀ v, d v = ∑ w, if lt v w ∧ H.Adj v w then (if par w = v then d w else 1) else 0

theorem SearchTree.exists_load (T : SearchTree H Set.univ h lt par) : ∃ d, IsLoad H lt par d := by
  refine ⟨T.wf_swap.fix fun v ih => ∑ w, if hw : lt v w ∧ H.Adj v w then
    (if par w = v then ih w hw.1 else 1) else 0, fun v => ?_⟩
  rw [T.wf_swap.fix_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : lt v w ∧ H.Adj v w
  · rw [dite_eq_left hw, ite_eq_left hw]
  · rw [dite_eq_right hw, ite_eq_right hw]

/-- The load of the root is the number of non-tree edges, `m - n + 1`. -/
theorem SearchTree.load_root (T : SearchTree H Set.univ h lt par) {d : V → ℕ}
    (hd : IsLoad H lt par d) : d h + Fintype.card V = H.edgeSet.ncard + 1 := by
  have hm : ∑ v, ∑ w, (if lt v w ∧ H.Adj v w then 1 else 0) = H.edgeSet.ncard := by
    have h1 := H.sum_degrees_eq_twice_card_edges
    have h2 : H.edgeFinset.card = H.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    have h3 : ∀ v, H.degree v = (∑ w, if lt v w ∧ H.Adj v w then 1 else 0) +
        ∑ w, if lt w v ∧ H.Adj w v then 1 else 0 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases ha : H.Adj v w
      · rcases T.comp v trivial w trivial ha with hl | hl
        · simp [ha, ha.symm, hl, T.asymm hl]
        · simp [ha, ha.symm, hl, T.asymm hl]
      · have ha' : ¬ H.Adj w v := fun h' => ha h'.symm
        simp [ha, ha']
    rw [Finset.sum_congr rfl fun v _ => h3 v, Finset.sum_add_distrib,
      Finset.sum_comm (f := fun v w => if lt w v ∧ H.Adj w v then 1 else 0), h2] at h1
    omega
  have hp : ∀ g : V → ℕ, ∑ v, ∑ w, (if (lt v w ∧ H.Adj v w) ∧ par w = v then g w else 0) + g h =
      ∑ w, g w := by
    intro g
    have h1 : ∀ w, ∑ v, (if (lt v w ∧ H.Adj v w) ∧ par w = v then g w else 0) =
        if w = h then 0 else g w := by
      intro w
      by_cases hw : w = h
      · rw [ite_eq_left hw]
        refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h' => ?_
        exact T.not_lt_root v (hw ▸ h'.1.1)
      · rw [ite_eq_right hw, Finset.sum_eq_single (par w)]
        · exact ite_eq_left ⟨⟨(T.parent w trivial hw).2, (T.parent w trivial hw).1⟩, rfl⟩
        · exact fun v _ hv => ite_eq_right fun h' => hv h'.2.symm
        · exact fun h' => (h' (Finset.mem_univ _)).elim
    rw [Finset.sum_comm, Finset.sum_congr rfl fun w _ => h1 w]
    have h2 : g h = ∑ w, if w = h then g w else 0 := by simp
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w = h <;> simp [hw]
  have h1 : ∑ v, d v + ∑ v, ∑ w, (if (lt v w ∧ H.Adj v w) ∧ par w = v then 1 else 0) =
      H.edgeSet.ncard + ∑ v, ∑ w, (if (lt v w ∧ H.Adj v w) ∧ par w = v then d w else 0) := by
    rw [← hm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hd v, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : lt v w ∧ H.Adj v w <;> by_cases h2 : par w = v <;> simp [h1, h2, add_comm]
  have h2 := hp fun _ => 1
  have h3 := hp d
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h2
  omega

end Load

/-! ## The choice of the adversary at one node -/

section Choice

variable {V : Type*}

/-- The indicator of a proposition. -/
def ind (p : Prop) : ℤ := if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := ite_eq_right h
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> decide

/-- The **hungry** flows into a node with up edges `U`, parent `p` and load `d`. -/
def Low (U : V → Prop) (p : V) (f : V → ℤ) (d : ℤ) : Prop :=
  f p ≤ d ∧ ∀ u, U u → u ≠ p → f u ≤ 0

/-- The **full** flows into a node with up edges `U`, parent `p` and load `d`. -/
def High (U : V → Prop) (p : V) (f : V → ℤ) (d : ℤ) : Prop :=
  d ≤ f p ∧ ∀ u, U u → u ≠ p → 1 ≤ f u

/-- The flows after the edges of `S` are accepted, with requests `I` into and `O` out of the
node. -/
def after (f : V → ℤ) (S I O : V → Prop) (u : V) : ℤ :=
  f u + if S u then ind (I u) - ind (O u) else 0

/-- The adversary's choice at one node: a nonempty set `S` of up edges.  `c` says that the whole
subtree of the node is visited. -/
theorem choice (U : V → Prop) (p : V) (hp : U p) (f : V → ℤ) (I O : V → Prop) (d : ℤ) (c : Prop)
    (hm : (Low U p f d ∧ ¬ c) ∨ (High U p f d ∧ (¬ c → d + 1 ≤ f p)))
    (hc : c → (∀ u, U u → O u) → (∀ u, U u → u ≠ p → f u = 1) → d + 1 ≤ f p) :
    ∃ S : V → Prop, (∀ u, S u → U u) ∧ (∃ u, S u) ∧
      ((∀ u, S u → (I u ↔ O u)) ∨ ∀ u, U u → ¬ (I u ↔ O u)) ∧
      ((Low U p f d ∧ Low U p (after f S I O) d ∧ ¬ c) ∨
        (High U p (after f S I O) d ∧ d + 1 ≤ after f S I O p) ∨
        (High U p f d ∧ High U p (after f S I O) d ∧
          (¬ c → d + 1 ≤ f p ∧ d + 1 ≤ after f S I O p)) ∨
        (¬ c ∧ f p = d + 1 ∧ (∀ u, U u → u ≠ p → f u = 1) ∧ (∀ u, U u → O u) ∧
          Low U p (after f S I O) d)) := by
  by_cases hid : ∃ u, U u ∧ (I u ↔ O u)
  · obtain ⟨u₀, hu₀, hio⟩ := hid
    have hg : after f (fun u => u = u₀) I O = f := by
      funext u
      unfold after
      by_cases hu : u = u₀
      · subst hu
        rw [ite_eq_left rfl, propext hio, sub_self, add_zero]
      · rw [ite_eq_right hu, add_zero]
    refine ⟨fun u => u = u₀, fun u hu => hu ▸ hu₀, ⟨u₀, rfl⟩, Or.inl fun u hu => hu ▸ hio, ?_⟩
    rw [hg]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h1, fun h => ⟨h2 h, h2 h⟩⟩))
  have hbusy : ∀ u, U u → ¬ (I u ↔ O u) := fun u hu h => hid ⟨u, hu, h⟩
  have hin : ∀ {S : V → Prop} {u}, S u → I u → ¬ O u → after f S I O u = f u + 1 := by
    intro S u h1 h2 h3
    unfold after
    rw [ite_eq_left h1, ind_true h2, ind_false h3]; ring
  have hout : ∀ {S : V → Prop} {u}, S u → ¬ I u → O u → after f S I O u = f u - 1 := by
    intro S u h1 h2 h3
    unfold after
    rw [ite_eq_left h1, ind_false h2, ind_true h3]; ring
  have hno : ∀ {S : V → Prop} {u}, ¬ S u → after f S I O u = f u := by
    intro S u h1
    unfold after
    rw [ite_eq_right h1, add_zero]
  have hin1 : ∀ {u}, I u → ¬ O u → after f (fun x => x = u) I O u = f u + 1 := fun h1 h2 =>
    hin (S := fun x => x = _) rfl h1 h2
  have hout1 : ∀ {u}, ¬ I u → O u → after f (fun x => x = u) I O u = f u - 1 := fun h1 h2 =>
    hout (S := fun x => x = _) rfl h1 h2
  have hno1 : ∀ {u u₀}, u ≠ u₀ → after f (fun x => x = u₀) I O u = f u := fun h1 =>
    hno (S := fun x => x = _) h1
  rcases hm with ⟨hl, hnc⟩ | ⟨hh, hs⟩
  · by_cases h1 : ∃ u, U u ∧ u ≠ p ∧ (O u ∨ f u ≤ -1)
    · obtain ⟨u₀, hu₀, hne, h2⟩ := h1
      refine ⟨fun u => u = u₀, fun u hu => hu ▸ hu₀, ⟨u₀, rfl⟩, Or.inr hbusy,
        Or.inl ⟨hl, ⟨?_, fun u hu hup => ?_⟩, hnc⟩⟩
      · rw [hno1 (Ne.symm hne)]; exact hl.1
      · by_cases hu1 : u = u₀
        · subst hu1
          have h3 := hl.2 u hu hup
          by_cases hO : O u
          · rw [hout1 (fun h => hbusy u hu ⟨fun _ => hO, fun _ => h⟩) hO]; omega
          · have hI : I u := by_contra fun h => hbusy u hu ⟨fun h' => (h h').elim, fun h' => (hO h').elim⟩
            rw [hin1 hI hO]
            have := h2.resolve_left hO
            omega
        · rw [hno1 hu1]; exact hl.2 u hu hup
    by_cases h2 : O p ∨ f p ≤ d - 1
    · refine ⟨fun u => u = p, fun u hu => hu ▸ hp, ⟨p, rfl⟩, Or.inr hbusy,
        Or.inl ⟨hl, ⟨?_, fun u hu hup => ?_⟩, hnc⟩⟩
      · have h3 := hl.1
        by_cases hO : O p
        · rw [hout1 (fun h => hbusy p hp ⟨fun _ => hO, fun _ => h⟩) hO]; omega
        · have hI : I p := by_contra fun h => hbusy p hp ⟨fun h' => (h h').elim, fun h' => (hO h').elim⟩
          rw [hin1 hI hO]
          have := h2.resolve_left hO
          omega
      · rw [hno1 hup]; exact hl.2 u hu hup
    · have hnO : ∀ u, U u → ¬ O u := by
        intro u hu hO
        by_cases hup : u = p
        · exact h2 (Or.inl (hup ▸ hO))
        · exact h1 ⟨u, hu, hup, Or.inl hO⟩
      have hI : ∀ u, U u → I u := fun u hu => by_contra fun h =>
        hbusy u hu ⟨fun h' => (h h').elim, fun h' => (hnO u hu h').elim⟩
      have h3 : d ≤ f p := by
        by_contra h; exact h2 (Or.inr (by omega))
      refine ⟨U, fun _ hu => hu, ⟨p, hp⟩, Or.inr hbusy, Or.inr (Or.inl ⟨⟨?_, fun u hu hup => ?_⟩, ?_⟩)⟩
      · rw [hin hp (hI p hp) (hnO p hp)]; omega
      · have h4 : ¬ f u ≤ -1 := fun h => h1 ⟨u, hu, hup, Or.inr h⟩
        rw [hin hu (hI u hu) (hnO u hu)]; omega
      · rw [hin hp (hI p hp) (hnO p hp)]; omega
  · by_cases h1 : ∃ u, U u ∧ u ≠ p ∧ (I u ∨ 2 ≤ f u)
    · obtain ⟨u₀, hu₀, hne, h2⟩ := h1
      have hgp : after f (fun u => u = u₀) I O p = f p := hno1 (Ne.symm hne)
      refine ⟨fun u => u = u₀, fun u hu => hu ▸ hu₀, ⟨u₀, rfl⟩, Or.inr hbusy,
        Or.inr (Or.inr (Or.inl ⟨hh, ⟨?_, fun u hu hup => ?_⟩, fun h => ⟨hs h, ?_⟩⟩))⟩
      · rw [hgp]; exact hh.1
      · by_cases hu1 : u = u₀
        · subst hu1
          have h3 := hh.2 u hu hup
          by_cases hI : I u
          · rw [hin1 hI (fun h => hbusy u hu ⟨fun _ => h, fun _ => hI⟩)]; omega
          · have hO : O u := by_contra fun h => hbusy u hu ⟨fun h' => (hI h').elim, fun h' => (h h').elim⟩
            rw [hout1 hI hO]
            have := h2.resolve_left hI
            omega
        · rw [hno1 hu1]; exact hh.2 u hu hup
      · rw [hgp]; exact hs h
    by_cases h2 : I p ∨ (d + 1 ≤ f p ∧ (¬ c → d + 2 ≤ f p))
    · have hg : (d ≤ after f (fun u => u = p) I O p) ∧
          (¬ c → d + 1 ≤ after f (fun u => u = p) I O p) := by
        have h3 := hh.1
        by_cases hI : I p
        · rw [hin1 hI (fun h => hbusy p hp ⟨fun _ => h, fun _ => hI⟩)]
          exact ⟨by omega, fun h => by have := hs h; omega⟩
        · have hO : O p := by_contra fun h => hbusy p hp ⟨fun h' => (hI h').elim, fun h' => (h h').elim⟩
          rw [hout1 hI hO]
          have h4 := h2.resolve_left hI
          exact ⟨by omega, fun h => by have := h4.2 h; omega⟩
      refine ⟨fun u => u = p, fun u hu => hu ▸ hp, ⟨p, rfl⟩, Or.inr hbusy,
        Or.inr (Or.inr (Or.inl ⟨hh, ⟨hg.1, fun u hu hup => ?_⟩, fun h => ⟨hs h, hg.2 h⟩⟩))⟩
      rw [hno1 hup]; exact hh.2 u hu hup
    · have hnI : ∀ u, U u → ¬ I u := by
        intro u hu hI
        by_cases hup : u = p
        · exact h2 (Or.inl (hup ▸ hI))
        · exact h1 ⟨u, hu, hup, Or.inl hI⟩
      have hO : ∀ u, U u → O u := fun u hu => by_contra fun h =>
        hbusy u hu ⟨fun h' => (hnI u hu h').elim, fun h' => (h h').elim⟩
      have hf1 : ∀ u, U u → u ≠ p → f u = 1 := by
        intro u hu hup
        have h3 := hh.2 u hu hup
        have h4 : ¬ 2 ≤ f u := fun h => h1 ⟨u, hu, hup, Or.inr h⟩
        omega
      have hcn : ¬ c := fun h => h2 (Or.inr ⟨hc h hO hf1, fun h' => (h' h).elim⟩)
      have h3 := hs hcn
      have h4 : f p = d + 1 := by
        by_contra h
        exact h2 (Or.inr ⟨h3, fun _ => by omega⟩)
      refine ⟨U, fun _ hu => hu, ⟨p, hp⟩, Or.inr hbusy,
        Or.inr (Or.inr (Or.inr ⟨hcn, h4, hf1, hO, ?_, fun u hu hup => ?_⟩))⟩
      · rw [hout hp (hnI p hp) (hO p hp)]; omega
      · rw [hout hu (hnI u hu) (hO u hu), hf1 u hu hup]; omega

end Choice

/-! ## One round of the game -/

section Game

variable {V : Type*} [Fintype V] {k : ℕ}

/-- Some agent at `u` asks for the edge from `u` to `v`. -/
def Asks (H : SimpleGraph V) (pos : Fin k → V) (rq : Fin k → Option V) (u v : V) : Prop :=
  H.Adj u v ∧ ∃ i, pos i = u ∧ rq i = some v

/-- One winner is chosen among the agents that ask for the same edge at the same end. -/
def Legal (H : SimpleGraph V) (pos : Fin k → V) (rq : Fin k → Option V)
    (W : V → V → Option (Fin k)) : Prop :=
  ∀ u v, Asks H pos rq u v → ∃ i, W u v = some i ∧ pos i = u ∧ rq i = some v

/-- The positions after a round with snapshot `A` and winners `W`: a winner crosses its edge if the
edge is present, and every other agent stays. -/
def next (A : SimpleGraph V) (W : V → V → Option (Fin k)) (pos : Fin k → V)
    (rq : Fin k → Option V) (i : Fin k) : V :=
  match rq i with
  | none => pos i
  | some v => if W (pos i) v = some i ∧ A.Adj (pos i) v then v else pos i

omit [Fintype V] in
theorem next_none {A : SimpleGraph V} {W : V → V → Option (Fin k)} {pos : Fin k → V}
    {rq : Fin k → Option V} {i : Fin k} (h : rq i = none) : next A W pos rq i = pos i := by
  unfold next; rw [h]

omit [Fintype V] in
theorem next_some {A : SimpleGraph V} {W : V → V → Option (Fin k)} {pos : Fin k → V}
    {rq : Fin k → Option V} {i : Fin k} {v : V} (h : rq i = some v) :
    next A W pos rq i = if W (pos i) v = some i ∧ A.Adj (pos i) v then v else pos i := by
  unfold next; rw [h]

/-- The number of agents at a node. -/
def count (pos : Fin k → V) (v : V) : ℤ := ∑ i, ind (pos i = v)

omit [Fintype V] in
/-- An agent that has moved asked for a present edge. -/
theorem next_ne {A H : SimpleGraph V} (hA : A ≤ H) {W : V → V → Option (Fin k)}
    {pos : Fin k → V} {rq : Fin k → Option V} {i : Fin k} (h : next A W pos rq i ≠ pos i) :
    A.Adj (pos i) (next A W pos rq i) ∧ Asks H pos rq (pos i) (next A W pos rq i) := by
  unfold next at h ⊢
  cases hr : rq i with
  | none => rw [hr] at h; exact (h rfl).elim
  | some v =>
    rw [hr] at h
    simp only at h ⊢
    by_cases hc : W (pos i) v = some i ∧ A.Adj (pos i) v
    · rw [ite_eq_left hc]
      exact ⟨hc.2, hA hc.2, i, rfl, hr⟩
    · rw [ite_eq_right hc] at h
      exact (h rfl).elim

omit [Fintype V] in
/-- Some agent crosses a present edge that is asked for. -/
theorem exists_next {A H : SimpleGraph V} {W : V → V → Option (Fin k)}
    {pos : Fin k → V} {rq : Fin k → Option V} (hW : Legal H pos rq W) {u v : V} (hA : A.Adj u v)
    (hr : Asks H pos rq u v) : ∃ i, pos i = u ∧ next A W pos rq i = v := by
  obtain ⟨i, h1, h2, h3⟩ := hW u v hr
  refine ⟨i, h2, ?_⟩
  unfold next
  rw [h3]
  simp only
  rw [h2, ite_eq_left ⟨h1, hA⟩]

/-- The numbers of agents change by the net flow over the present edges. -/
theorem count_next {A H : SimpleGraph V} (hA : A ≤ H) {W : V → V → Option (Fin k)}
    {pos : Fin k → V} {rq : Fin k → Option V} (hW : Legal H pos rq W) (v : V) :
    count (next A W pos rq) v = count pos v +
      ∑ w, if A.Adj w v then ind (Asks H pos rq w v) - ind (Asks H pos rq v w) else 0 := by
  let m : Fin k → V → V → Prop := fun i a b =>
    pos i = a ∧ rq i = some b ∧ W a b = some i ∧ A.Adj a b
  have h1 : ∀ i, ind (next A W pos rq i = v) =
      ind (pos i = v) + ∑ w, (ind (m i w v) - ind (m i v w)) := by
    intro i
    rw [Finset.sum_sub_distrib]
    cases hr : rq i with
    | none =>
      have hz : ∀ a b, ind (m i a b) = 0 := fun a b =>
        ind_false fun h => by have := h.2.1; rw [hr] at this; cases this
      simp only [hz, Finset.sum_const_zero, sub_self, add_zero, next, hr]
    | some b =>
      by_cases hc : W (pos i) b = some i ∧ A.Adj (pos i) b
      · have e1 : ∀ w, ind (m i w v) = if w = pos i then ind (b = v) else 0 := by
          intro w
          by_cases hw : w = pos i
          · subst hw
            rw [ite_eq_left rfl]
            by_cases hb : b = v
            · subst hb
              rw [ind_true rfl]; exact ind_true ⟨rfl, hr, hc.1, hc.2⟩
            · rw [ind_false hb]
              exact ind_false fun h => hb (by have := h.2.1; rw [hr] at this; exact Option.some.inj this)
          · rw [ite_eq_right hw]; exact ind_false fun h => hw h.1.symm
        have e2 : ∀ w, ind (m i v w) = if w = b then ind (pos i = v) else 0 := by
          intro w
          by_cases hw : w = b
          · subst hw
            rw [ite_eq_left rfl]
            by_cases hb : pos i = v
            · subst hb
              rw [ind_true rfl]; exact ind_true ⟨rfl, hr, hc.1, hc.2⟩
            · rw [ind_false hb]; exact ind_false fun h => hb h.1
          · rw [ite_eq_right hw]
            exact ind_false fun h => hw (by
              have := h.2.1; rw [hr] at this; exact (Option.some.inj this).symm)
        have e3 : next A W pos rq i = b := by
          unfold next; rw [hr]; exact ite_eq_left hc
        rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl fun w _ => e2 w,
          Finset.sum_ite_eq' Finset.univ, Finset.sum_ite_eq' Finset.univ, e3,
          ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
        ring
      · have hz : ∀ a b', ind (m i a b') = 0 := fun a b' =>
          ind_false fun h => hc (by
            have h2 := h.2.1; rw [hr] at h2
            rw [h.1, Option.some.inj h2]; exact h.2.2)
        have e3 : next A W pos rq i = pos i := by
          unfold next; rw [hr]; exact ite_eq_right hc
        simp only [hz, Finset.sum_const_zero, sub_self, add_zero, e3]
  have h2 : ∀ a b, ∑ i, ind (m i a b) = if A.Adj a b then ind (Asks H pos rq a b) else 0 := by
    intro a b
    by_cases ha : A.Adj a b
    · rw [ite_eq_left ha]
      by_cases hr : Asks H pos rq a b
      · obtain ⟨j, j1, j2, j3⟩ := hW a b hr
        rw [ind_true hr, Finset.sum_eq_single j]
        · exact ind_true ⟨j2, j3, j1, ha⟩
        · exact fun i _ hi => ind_false fun h => hi (by
            have := h.2.2.1; rw [j1] at this; exact (Option.some.inj this).symm)
        · exact fun h => (h (Finset.mem_univ _)).elim
      · rw [ind_false hr]
        exact Finset.sum_eq_zero fun i _ => ind_false fun h => hr ⟨hA ha, i, h.1, h.2.1⟩
    · rw [ite_eq_right ha]
      exact Finset.sum_eq_zero fun i _ => ind_false fun h => ha h.2.2.2
  unfold count
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_sub_distrib, h2, h2]
  by_cases ha : A.Adj w v
  · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha.symm]
  · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right fun h => ha h.symm, sub_zero]

/-- Each asked edge at a node has its own agent. -/
theorem asks_le_count (H : SimpleGraph V) (pos : Fin k → V) (rq : Fin k → Option V) (v : V) :
    ∑ w, ind (Asks H pos rq v w) ≤ count pos v := by
  have h1 : ∀ w, ind (Asks H pos rq v w) ≤ ∑ i, ind (pos i = v ∧ rq i = some w) := by
    intro w
    by_cases hr : Asks H pos rq v w
    · obtain ⟨_, i, hi⟩ := hr
      calc ind (Asks H pos rq v w) ≤ 1 := by unfold ind; split_ifs <;> decide
        _ = ind (pos i = v ∧ rq i = some w) := (ind_true hi).symm
        _ ≤ _ := Finset.single_le_sum (f := fun i => ind (pos i = v ∧ rq i = some w))
          (fun _ _ => ind_nonneg _) (Finset.mem_univ i)
    · rw [ind_false hr]; exact Finset.sum_nonneg fun _ _ => ind_nonneg _
  refine (Finset.sum_le_sum fun w _ => h1 w).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : pos i = v
  · rw [ind_true hp]
    cases hr : rq i with
    | none =>
      refine (Finset.sum_eq_zero fun w _ => ind_false fun h => ?_).le.trans (by decide)
      exact nomatch h.2
    | some b =>
      rw [Finset.sum_eq_single b]
      · unfold ind; split_ifs <;> decide
      · exact fun w _ hw => ind_false fun h => hw (Option.some.inj h.2).symm
      · exact fun h => (h (Finset.mem_univ _)).elim
  · exact (Finset.sum_eq_zero fun w _ => ind_false fun h => hp h.1).le.trans (ind_nonneg _)

variable {H : SimpleGraph V} {h : V} {lt : V → V → Prop} {par : V → V} {d : V → ℕ}

/-- The up edges of a node. -/
def Up (H : SimpleGraph V) (lt : V → V → Prop) (v u : V) : Prop := lt u v ∧ H.Adj u v

/-- The whole subtree of `v` is visited. -/
def Done (lt : V → V → Prop) (vis : V → Prop) (v : V) : Prop := ∀ w, w = v ∨ lt v w → vis w

/-- The invariant of the adversary.  `f u v` is the net number of agents that crossed from `u` to
`v`, and `vis` holds the visited nodes. -/
structure Inv (H : SimpleGraph V) (h : V) (lt : V → V → Prop) (par : V → V) (d : V → ℕ)
    (pos : Fin k → V) (vis : V → Prop) (f : V → V → ℤ) : Prop where
  anti : ∀ u v, f u v = - f v u
  nadj : ∀ u v, ¬ H.Adj u v → f u v = 0
  cnt : ∀ v, count pos v = (if v = h then (k : ℤ) else 0) + ∑ w, f w v
  occ : ∀ i, vis (pos i)
  unv : ∀ v, ¬ vis v → ∀ w, f w v = 0
  clo : ∀ v, v ≠ h → vis v → vis (par v)
  home : vis h
  mode : ∀ v, v ≠ h → (Low (Up H lt v) (par v) (fun u => f u v) (d v) ∧ ¬ Done lt vis v) ∨
    (High (Up H lt v) (par v) (fun u => f u v) (d v) ∧
      (¬ Done lt vis v → (d v : ℤ) + 1 ≤ f (par v) v))

variable {pos : Fin k → V} {vis : V → Prop} {f : V → V → ℤ}

/-- What has gone down from a node, or is asked to, is at most what came from above and does not
ask to go back. -/
theorem Inv.balance (T : SearchTree H Set.univ h lt par) (J : Inv H h lt par d pos vis f)
    (rq : Fin k → Option V) (v : V) :
    ∑ w, (if lt v w ∧ H.Adj v w then f v w + ind (Asks H pos rq v w) else 0) ≤
      (if v = h then (k : ℤ) else 0) +
        ∑ u, if Up H lt v u then f u v - ind (Asks H pos rq v u) else 0 := by
  have h1 := asks_le_count H pos rq v
  rw [J.cnt v] at h1
  have h2 : ∑ w, (f w v - ind (Asks H pos rq v w)) =
      (∑ u, if Up H lt v u then f u v - ind (Asks H pos rq v u) else 0) -
      ∑ w, (if lt v w ∧ H.Adj v w then f v w + ind (Asks H pos rq v w) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases ha : H.Adj v w
    · rcases T.comp v trivial w trivial ha with hl | hl
      · rw [ite_eq_right fun h' : Up H lt v w => T.asymm hl h'.1, ite_eq_left ⟨hl, ha⟩, J.anti w v]; ring
      · rw [ite_eq_left (show Up H lt v w from ⟨hl, ha.symm⟩), ite_eq_right fun h' => T.asymm hl h'.1]; ring
    · rw [ite_eq_right fun h' : Up H lt v w => ha h'.2.symm, ite_eq_right fun h' => ha h'.2,
        J.nadj w v fun h' => ha h'.symm, ind_false fun h' => ha h'.1]
  rw [Finset.sum_sub_distrib] at h2
  linarith

/-- Lower bounds on the edges that lead down add up to the load. -/
theorem load_le (hd : IsLoad H lt par d) {v : V} {g : V → ℤ}
    (hg : ∀ w, lt v w → H.Adj v w → (if par w = v then (d w : ℤ) else 1) ≤ g w) :
    (d v : ℤ) ≤ ∑ w, if lt v w ∧ H.Adj v w then g w else 0 := by
  rw [hd v]
  push_cast
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw : lt v w ∧ H.Adj v w
  · rw [ite_eq_left hw, ite_eq_left hw]; exact hg w hw.1 hw.2
  · rw [ite_eq_right hw, ite_eq_right hw]

/-- The same with one more agent on the edge to a child. -/
theorem load_lt (hd : IsLoad H lt par d) {v : V} {g : V → ℤ}
    (hg : ∀ w, lt v w → H.Adj v w → (if par w = v then (d w : ℤ) else 1) ≤ g w)
    {c : V} (hc : lt v c ∧ H.Adj v c) (hp : par c = v) (hgc : (d c : ℤ) + 1 ≤ g c) :
    (d v : ℤ) + 1 ≤ ∑ w, if lt v w ∧ H.Adj v w then g w else 0 := by
  rw [hd v]
  push_cast
  refine Int.add_one_le_iff.2 (Finset.sum_lt_sum (fun w _ => ?_) ⟨c, Finset.mem_univ c, ?_⟩)
  · by_cases hw : lt v w ∧ H.Adj v w
    · rw [ite_eq_left hw, ite_eq_left hw]; exact hg w hw.1 hw.2
    · rw [ite_eq_right hw, ite_eq_right hw]
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hp]; omega

/-- If the up edges other than the parent edge contribute nothing, the parent edge bounds the
sum. -/
theorem up_le (T : SearchTree H Set.univ h lt par) {v : V} (hv : v ≠ h) {g : V → ℤ}
    (hg : ∀ u, Up H lt v u → u ≠ par v → g u ≤ 0) :
    (∑ u, if Up H lt v u then g u else 0) ≤ g (par v) := by
  have h1 : (∑ u, if Up H lt v u then g u else 0) ≤ ∑ u, if u = par v then g u else 0 := by
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : u = par v
    · rw [ite_eq_left hu, ite_eq_left (hu ▸ ⟨(T.parent v trivial hv).2, (T.parent v trivial hv).1⟩)]
    · rw [ite_eq_right hu]
      by_cases hU : Up H lt v u
      · rw [ite_eq_left hU]; exact hg u hU hu
      · rw [ite_eq_right hU]
  rwa [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)] at h1

/-- An ancestor of a visited node is visited. -/
theorem Inv.vis_up (T : SearchTree H Set.univ h lt par) (J : Inv H h lt par d pos vis f) :
    ∀ v w, lt v w → vis w → vis v := by
  intro v
  induction v using T.wf_swap.induction with
  | _ v ih =>
  intro w hw hv
  obtain ⟨c, hc, hpc, hcw⟩ := T.child hw
  have h1 : vis c := by
    rcases hcw with rfl | h'
    · exact hv
    · exact ih c (hpc ▸ (T.parent c trivial hc).2) w h' hv
  exact hpc ▸ J.clo c hc h1

/-- The edges down from a node whose subtree is visited carry the load of the node. -/
theorem Inv.done_load (T : SearchTree H Set.univ h lt par) (hd : IsLoad H lt par d)
    (J : Inv H h lt par d pos vis f) (rq : Fin k → Option V) {v : V} (hv : Done lt vis v) :
    (d v : ℤ) ≤ ∑ w, if lt v w ∧ H.Adj v w then f v w + ind (Asks H pos rq v w) else 0 := by
  refine load_le hd fun w hl ha => ?_
  have hwh : w ≠ h := fun h' => T.not_lt_root v (h' ▸ hl)
  have hdw : Done lt vis w := fun x hx => hv x (Or.inr (by
    rcases hx with rfl | hx
    · exact hl
    · exact T.trans hl hx))
  have h1 := ind_nonneg (Asks H pos rq v w)
  rcases J.mode w hwh with ⟨_, h2⟩ | ⟨h2, _⟩
  · exact (h2 hdw).elim
  · by_cases hp : par w = v
    · have h3 := h2.1
      simp only [hp] at h3
      rw [ite_eq_left hp]; linarith
    · have h3 := h2.2 v ⟨hl, ha⟩ (Ne.symm hp)
      simp only at h3
      rw [ite_eq_right hp]; linarith

/-- **One round.**  Whatever the agents ask for, the adversary has a connected snapshot and winners
that keep the invariant. -/
theorem Inv.step (T : SearchTree H Set.univ h lt par) (hd : IsLoad H lt par d)
    (J : Inv H h lt par d pos vis f) (rq : Fin k → Option V) :
    ∃ (A : SimpleGraph V) (W : V → V → Option (Fin k)), A ≤ H ∧ A.Connected ∧ Legal H pos rq W ∧
      ∃ f', Inv H h lt par d (next A W pos rq)
        (fun v => vis v ∨ ∃ i, next A W pos rq i = v) f' := by
  let R := Asks H pos rq
  -- the choices at the nodes
  have hch : ∀ v, ∃ S : V → Prop, v ≠ h → (∀ u, S u → Up H lt v u) ∧ (∃ u, S u) ∧
      ((∀ u, S u → (R u v ↔ R v u)) ∨ ∀ u, Up H lt v u → ¬ (R u v ↔ R v u)) ∧
      ((Low (Up H lt v) (par v) (fun u => f u v) (d v) ∧ Low (Up H lt v) (par v)
          (after (fun u => f u v) S (fun u => R u v) (fun u => R v u)) (d v) ∧ ¬ Done lt vis v) ∨
        (High (Up H lt v) (par v)
          (after (fun u => f u v) S (fun u => R u v) (fun u => R v u)) (d v) ∧
          (d v : ℤ) + 1 ≤ after (fun u => f u v) S (fun u => R u v) (fun u => R v u) (par v)) ∨
        (High (Up H lt v) (par v) (fun u => f u v) (d v) ∧ High (Up H lt v) (par v)
          (after (fun u => f u v) S (fun u => R u v) (fun u => R v u)) (d v) ∧
          (¬ Done lt vis v → (d v : ℤ) + 1 ≤ f (par v) v ∧
            (d v : ℤ) + 1 ≤ after (fun u => f u v) S (fun u => R u v) (fun u => R v u) (par v))) ∨
        (¬ Done lt vis v ∧ f (par v) v = d v + 1 ∧
          (∀ u, Up H lt v u → u ≠ par v → f u v = 1) ∧ (∀ u, Up H lt v u → R v u) ∧
          Low (Up H lt v) (par v)
            (after (fun u => f u v) S (fun u => R u v) (fun u => R v u)) (d v))) := by
    intro v
    by_cases hv : v = h
    · exact ⟨fun _ => False, fun h' => (h' hv).elim⟩
    obtain ⟨S, hS⟩ := choice (Up H lt v) (par v)
      ⟨(T.parent v trivial hv).2, (T.parent v trivial hv).1⟩ (fun u => f u v) (fun u => R u v)
      (fun u => R v u) (d v) (Done lt vis v) (J.mode v hv) (by
        intro hD hO h1
        have e1 := J.done_load T hd rq hD
        have e2 := J.balance T rq v
        rw [ite_eq_right hv, zero_add] at e2
        have e3 := up_le T hv (g := fun u => f u v - ind (Asks H pos rq v u)) (by
          intro u hu hup
          rw [show f u v = 1 from h1 u hu hup, ind_true (hO u hu), sub_self])
        rw [ind_true (hO (par v) ⟨(T.parent v trivial hv).2, (T.parent v trivial hv).1⟩)] at e3
        linarith)
    exact ⟨S, fun _ => hS⟩
  choose S hS using hch
  -- the snapshot
  let A : SimpleGraph V := SimpleGraph.fromRel fun u v => v ≠ h ∧ S v u
  have hAup : ∀ {u v}, v ≠ h → lt u v → (A.Adj u v ↔ S v u) := by
    intro u v hv hl
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h1 | h1⟩
      · exact h1.2
      · exact (T.asymm hl ((hS u h1.1).1 v h1.2).1).elim
    · exact fun h1 => ⟨fun h' => T.irrefl v (h' ▸ hl), Or.inl ⟨hv, h1⟩⟩
  have hAH : A ≤ H := by
    intro u v h1
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h1).2 with h2 | h2
    · exact ((hS v h2.1).1 u h2.2).2
    · exact ((hS u h2.1).1 v h2.2).2.symm
  have hAc : A.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨h, fun v => ?_⟩
    induction v using T.wf.induction with
    | _ v ih =>
    by_cases hv : v = h
    · exact hv ▸ SimpleGraph.Reachable.refl _
    · obtain ⟨u, hu⟩ := (hS v hv).2.1
      have hl := ((hS v hv).1 u hu).1
      exact (ih u hl).trans ((hAup hv hl).2 hu).reachable
  let W : V → V → Option (Fin k) := fun u v =>
    if h' : ∃ i, pos i = u ∧ rq i = some v then some (Classical.choose h') else none
  have hW : Legal H pos rq W := fun u v h1 =>
    ⟨Classical.choose h1.2, dite_eq_left h1.2, Classical.choose_spec h1.2⟩
  refine ⟨A, W, hAH, hAc, hW, ?_⟩
  let vis' : V → Prop := fun v => vis v ∨ ∃ i, next A W pos rq i = v
  let f' : V → V → ℤ := fun u v => f u v + if A.Adj u v then ind (R u v) - ind (R v u) else 0
  have hRv : ∀ {u v}, R u v → vis u := fun h1 => by
    obtain ⟨_, i, h2, _⟩ := h1
    exact h2 ▸ J.occ i
  have hf' : ∀ {u v}, v ≠ h → Up H lt v u →
      f' u v = after (fun u => f u v) (S v) (fun u => R u v) (fun u => R v u) u := by
    intro u v hv hu
    simp only [f', after, hAup hv hu.1]
  have hmono : ∀ v, Done lt vis v → Done lt vis' v := fun v h1 w hw => Or.inl (h1 w hw)
  -- a node is entered from above
  have hent : ∀ v, ¬ vis v → vis' v → v ≠ h ∧ (∃ u, S v u ∧ R u v) ∧
      ∀ u, Up H lt v u → R u v := by
    intro v h1 h2
    have hv : v ≠ h := fun h' => h1 (h' ▸ J.home)
    obtain ⟨i, hi⟩ := h2.resolve_left h1
    have h3 := next_ne (H := H) hAH (W := W) (pos := pos) (rq := rq) (i := i)
      (fun h' => h1 (hi ▸ h' ▸ J.occ i))
    rw [hi] at h3
    have hl : lt (pos i) v := by
      rcases T.comp (pos i) trivial v trivial (hAH h3.1) with hl | hl
      · exact hl
      · exact (h1 (J.vis_up T v (pos i) hl (J.occ i))).elim
    have hSv : S v (pos i) := (hAup hv hl).1 h3.1
    refine ⟨hv, ⟨pos i, hSv, h3.2⟩, fun u hu => ?_⟩
    rcases (hS v hv).2.2.1 with h4 | h4
    · exact (h1 (hRv ((h4 _ hSv).1 h3.2))).elim
    · by_contra h5
      exact h4 u hu ⟨fun h' => (h5 h').elim, fun h' => (h1 (hRv h')).elim⟩
  -- a subtree that becomes visited in this round has received enough agents
  have key : ∀ v, v ≠ h → ¬ Done lt vis v → Done lt vis' v →
      (∀ u, Up H lt v u → (if u = par v then (d v : ℤ) + 1 else 1) ≤ f u v + ind (R u v)) ∧
      ((¬ vis v ∧ d v = 0 ∧ ∃ u, S v u ∧ R u v) ∨
        (d v : ℤ) + 1 ≤ ∑ u, if Up H lt v u then f u v - ind (R v u) else 0) := by
    intro v
    induction v using T.wf_swap.induction with
    | _ v ih =>
    intro hv hnd hd'
    by_cases hleaf : ∃ w, lt v w
    · -- an inner node has a child that is not done
      obtain ⟨c, hch', hpc, hcn⟩ : ∃ c, c ≠ h ∧ par c = v ∧ ¬ Done lt vis c := by
        by_cases hvis : vis v
        · obtain ⟨w, hw⟩ := not_forall.1 hnd
          obtain ⟨hw1, hw2⟩ := Classical.not_imp.1 hw
          have hvw : lt v w := hw1.resolve_left fun h' => hw2 (h' ▸ hvis)
          obtain ⟨c, h1, h2, h3⟩ := T.child hvw
          exact ⟨c, h1, h2, fun h' => hw2 (h' w (h3.imp_left Eq.symm))⟩
        · obtain ⟨w, hw⟩ := hleaf
          obtain ⟨c, h1, h2, _⟩ := T.child hw
          exact ⟨c, h1, h2, fun h' => hvis (h2 ▸ J.clo c h1 (h' c (Or.inl rfl)))⟩
      have hvc : lt v c ∧ H.Adj v c := hpc ▸ ⟨(T.parent c trivial hch').2, (T.parent c trivial hch').1⟩
      have hdn : ∀ {w}, lt v w → Done lt vis' w := fun hl x hx => hd' x (Or.inr (by
        rcases hx with rfl | hx
        · exact hl
        · exact T.trans hl hx))
      have hsum := load_lt hd (v := v) (g := fun w => f v w + ind (R v w)) (by
        intro w hl ha
        have hwh : w ≠ h := fun h' => T.not_lt_root v (h' ▸ hl)
        have h1 := ind_nonneg (R v w)
        by_cases hdw : Done lt vis w
        · rcases J.mode w hwh with ⟨_, h2⟩ | ⟨h2, _⟩
          · exact (h2 hdw).elim
          · by_cases hp : par w = v
            · have h3 := h2.1
              simp only [hp] at h3
              rw [ite_eq_left hp]; linarith
            · have h3 := h2.2 v ⟨hl, ha⟩ (Ne.symm hp)
              simp only at h3
              rw [ite_eq_right hp]; linarith
        · have h2 := (ih w hl hwh hdw (hdn hl)).1 v ⟨hl, ha⟩
          by_cases hp : par w = v
          · rw [ite_eq_left hp.symm] at h2
            rw [ite_eq_left hp]; linarith
          · rw [ite_eq_right (Ne.symm hp)] at h2
            rw [ite_eq_right hp]; exact h2) hvc hpc (by
        have h2 := (ih c hvc.1 hch' hcn (hdn hvc.1)).1 v hvc
        rw [ite_eq_left hpc.symm] at h2
        exact h2)
      have hbal := J.balance T rq v
      rw [ite_eq_right hv, zero_add] at hbal
      have htot := hsum.trans hbal
      refine ⟨?_, Or.inr htot⟩
      rcases J.mode v hv with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exfalso
        have h3 := up_le T hv (g := fun u => f u v - ind (Asks H pos rq v u)) (by
          intro u hu hup
          have h4 := h1.2 u hu hup
          have h5 := ind_nonneg (Asks H pos rq v u)
          simp only at h4 ⊢
          linarith)
        have h4 := h1.1
        have h5 := ind_nonneg (Asks H pos rq v (par v))
        simp only at h3 h4
        linarith
      · intro u hu
        have h3 := ind_nonneg (R u v)
        by_cases hup : u = par v
        · rw [ite_eq_left hup]
          have h4 := h2 hnd
          rw [← hup] at h4
          linarith
        · rw [ite_eq_right hup]
          have h4 := h1.2 u hu hup
          simp only at h4
          linarith
    · -- a leaf has just been entered, over all its edges
      have hvis : ¬ vis v := by
        intro h1
        refine hnd fun w hw => ?_
        rcases hw with rfl | hw
        · exact h1
        · exact (hleaf ⟨w, hw⟩).elim
      have hd0 : d v = 0 := by
        rw [hd v]
        exact Finset.sum_eq_zero fun w _ => ite_eq_right fun h' => hleaf ⟨w, h'.1⟩
      obtain ⟨_, h1, h2⟩ := hent v hvis (hd' v (Or.inl rfl))
      refine ⟨fun u hu => ?_, Or.inl ⟨hvis, hd0, h1⟩⟩
      rw [J.unv v hvis u, ind_true (h2 u hu), hd0]
      split_ifs <;> simp
  refine ⟨f', ?_, ?_, ?_, ?_, ?_, ?_, Or.inl J.home, ?_⟩
  · intro u v
    simp only [f']
    rw [J.anti u v]
    by_cases ha : A.Adj u v
    · rw [ite_eq_left ha, ite_eq_left ha.symm]; ring
    · rw [ite_eq_right ha, ite_eq_right fun h' => ha h'.symm]; ring
  · intro u v ha
    simp only [f']
    rw [J.nadj u v ha, ite_eq_right fun h' => ha (hAH h'), add_zero]
  · intro v
    change _ = _ + ∑ w, (f w v + if A.Adj w v then ind (R w v) - ind (R v w) else 0)
    rw [count_next hAH hW v, J.cnt v, Finset.sum_add_distrib, add_assoc]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun w _ => ?_))
    by_cases ha : A.Adj w v
    · rw [ite_eq_left ha, ite_eq_left ha]
    · rw [ite_eq_right ha, ite_eq_right ha]
  · exact fun i => Or.inr ⟨i, rfl⟩
  · intro v hv w
    have h1 : ¬ vis v := fun h' => hv (Or.inl h')
    simp only [f']
    rw [J.unv v h1 w, zero_add]
    by_cases ha : A.Adj w v
    · rw [ite_eq_left ha, ind_false fun h' : R v w => h1 (hRv h'), ind_false, sub_zero]
      intro h2
      obtain ⟨i, _, hi⟩ := exists_next hW ha h2
      exact hv (Or.inr ⟨i, hi⟩)
    · rw [ite_eq_right ha]
  · intro v hv h1
    by_cases h2 : vis v
    · exact Or.inl (J.clo v hv h2)
    · exact Or.inl (hRv ((hent v h2 h1).2.2 (par v)
        ⟨(T.parent v trivial hv).2, (T.parent v trivial hv).1⟩))
  · intro v hv
    have hpU : Up H lt v (par v) := ⟨(T.parent v trivial hv).2, (T.parent v trivial hv).1⟩
    have hLow : Low (Up H lt v) (par v)
        (after (fun u => f u v) (S v) (fun u => R u v) (fun u => R v u)) (d v) →
        Low (Up H lt v) (par v) (fun u => f' u v) (d v) := fun h1 =>
      ⟨(hf' hv hpU).le.trans h1.1, fun u hu hup => (hf' hv hu).le.trans (h1.2 u hu hup)⟩
    have hHigh : High (Up H lt v) (par v)
        (after (fun u => f u v) (S v) (fun u => R u v) (fun u => R v u)) (d v) →
        High (Up H lt v) (par v) (fun u => f' u v) (d v) := fun h1 =>
      ⟨h1.1.trans (hf' hv hpU).ge, fun u hu hup => (h1.2 u hu hup).trans (hf' hv hu).ge⟩
    rcases (hS v hv).2.2.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨_, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · refine Or.inl ⟨hLow h2, fun hD => ?_⟩
      rcases (key v hv h3 hD).2 with ⟨e1, e2, u, e3, e4⟩ | e1
      · have hu := (hS v hv).1 u e3
        have e5 : after (fun u => f u v) (S v) (fun u => R u v) (fun u => R v u) u = 1 := by
          simp only [after]
          rw [ite_eq_left e3, J.unv v e1 u, ind_true e4, ind_false fun h' : R v u => e1 (hRv h')]
          rfl
        by_cases hup : u = par v
        · have e6 := h2.1
          rw [← hup, e5, e2] at e6
          exact absurd e6 (by decide)
        · have e6 := h2.2 u hu hup
          rw [e5] at e6
          exact absurd e6 (by decide)
      · have e2 := up_le T hv (g := fun u => f u v - ind (R v u)) (by
          intro u hu hup
          have h4 := h1.2 u hu hup
          have h5 := ind_nonneg (R v u)
          simp only at h4 ⊢
          linarith)
        have e3 := h1.1
        have e4 := ind_nonneg (R v (par v))
        simp only at e2 e3
        linarith
    · exact Or.inr ⟨hHigh h1, fun _ => h2.trans (hf' hv hpU).ge⟩
    · exact Or.inr ⟨hHigh h2, fun hD => (h3 fun h' => hD (hmono v h')).2.trans (hf' hv hpU).ge⟩
    · refine Or.inl ⟨hLow h5, fun hD => ?_⟩
      rcases (key v hv h1 hD).2 with ⟨e1, _⟩ | e1
      · exact e1 (hRv (h4 (par v) hpU))
      · have e2 := up_le T hv (g := fun u => f u v - ind (R v u)) (by
          intro u hu hup
          rw [h3 u hu hup, ind_true (h4 u hu), sub_self])
        rw [ind_true (h4 (par v) hpU), h2] at e2
        linarith

/-- The invariant holds when all agents are at the root and nothing else is visited. -/
theorem Inv.start (_ : SearchTree H Set.univ h lt par) :
    Inv H h lt par d (fun _ : Fin k => h) (fun v => v = h) (fun _ _ => 0) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun v => ?_, fun _ => rfl, fun _ _ _ => rfl,
    fun v hv h' => (hv h').elim, rfl, fun v hv => Or.inl ⟨⟨?_, fun _ _ _ => le_rfl⟩, ?_⟩⟩
  · by_cases hv : v = h
    · simp [count, ind, hv]
    · simp [count, ind, hv, Ne.symm hv]
  · exact Int.natCast_nonneg _
  · exact fun h' => hv (h' v (Or.inl rfl))

/-- If every node is visited, the team has at least as many agents as there are non-tree edges. -/
theorem Inv.load_le_team (T : SearchTree H Set.univ h lt par) (hd : IsLoad H lt par d)
    (J : Inv H h lt par d pos vis f) (hall : ∀ v, vis v) : d h ≤ k := by
  have h1 := J.done_load T hd (fun _ => none) (v := h) fun w _ => hall w
  have h2 := J.balance T (fun _ => none) h
  rw [ite_eq_left rfl, Finset.sum_eq_zero (s := Finset.univ)
    (f := fun u => if Up H lt h u then f u h - ind (Asks H pos (fun _ => none) h u) else 0)
    (fun u _ => ite_eq_right fun h' => T.not_lt_root u h'.1), add_zero] at h2
  exact_mod_cast h1.trans h2

end Game

/-! ## Theorem 2 for a central scheduler -/

/-- **[Dobrev2020Exploration], Theorem 2, p. 150**, for a central scheduler.  Let `H` be a connected
graph with `n` nodes and `m` edges, and let `k < m - n + 1` agents start at one node `h`.  The agents
are moved by a deterministic scheduler with an arbitrary state `s`, which may hold the map, all
positions and the whole past, and which decides all requests by `act`.  After the requests of a round
are fixed, the adversary has a connected snapshot `G t ≤ H` and one winner for each requested port,
such that some node is never visited. -/
theorem central_scheduler_fails {V : Type*} [Fintype V] (H : SimpleGraph V) (hH : H.Connected)
    (h : V) {k : ℕ} (hk : k < H.edgeSet.ncard + 1 - Fintype.card V) {σ : Type*} (s₀ : σ)
    (act : σ → Fin k → Option V)
    (upd : σ → SimpleGraph V → (V → V → Option (Fin k)) → σ) :
    ∃ (s : ℕ → σ) (pos : ℕ → Fin k → V) (G : ℕ → SimpleGraph V) (W : ℕ → V → V → Option (Fin k)),
      s 0 = s₀ ∧ (∀ i, pos 0 i = h) ∧
      (∀ t, s (t + 1) = upd (s t) (G t) (W t) ∧ G t ≤ H ∧ (G t).Connected ∧
        Legal H (pos t) (act (s t)) (W t) ∧ pos (t + 1) = next (G t) (W t) (pos t) (act (s t))) ∧
      ∃ v, ∀ t i, pos t i ≠ v := by
  obtain ⟨lt, par, T⟩ := exists_searchTree_univ H hH h
  obtain ⟨d, hd⟩ := T.exists_load
  have hload := T.load_root hd
  let State := {x : σ × (Fin k → V) × (V → Prop) // ∃ f, Inv H h lt par d x.2.1 x.2.2 f}
  have hstep : ∀ x : State, ∃ (A : SimpleGraph V) (W : V → V → Option (Fin k)), A ≤ H ∧
      A.Connected ∧ Legal H x.1.2.1 (act x.1.1) W ∧
      ∃ f', Inv H h lt par d (next A W x.1.2.1 (act x.1.1))
        (fun v => x.1.2.2 v ∨ ∃ i, next A W x.1.2.1 (act x.1.1) i = v) f' := fun x => by
    obtain ⟨f, J⟩ := x.2
    exact J.step T hd (act x.1.1)
  choose A W hAH hAc hL hI using hstep
  let run : ℕ → State := fun t => Nat.rec ⟨(s₀, fun _ => h, fun v => v = h), _, Inv.start T⟩
    (fun _ x => ⟨(upd x.1.1 (A x) (W x), next (A x) (W x) x.1.2.1 (act x.1.1),
      fun v => x.1.2.2 v ∨ ∃ i, next (A x) (W x) x.1.2.1 (act x.1.1) i = v), hI x⟩) t
  refine ⟨fun t => (run t).1.1, fun t => (run t).1.2.1, fun t => A (run t), fun t => W (run t),
    rfl, fun _ => rfl, fun t => ⟨rfl, hAH _, hAc _, hL _, rfl⟩, ?_⟩
  by_contra hno
  push Not at hno
  have hmono : ∀ v t t', t ≤ t' → (run t).1.2.2 v → (run t').1.2.2 v := by
    intro v t t' ht hv
    induction ht with
    | refl => exact hv
    | step _ ih => exact Or.inl ih
  choose τ hτ using hno
  have hall : ∀ v, (run (Finset.univ.sup τ)).1.2.2 v := by
    intro v
    refine hmono v (τ v) _ (Finset.le_sup (Finset.mem_univ v)) ?_
    obtain ⟨i, hi⟩ := hτ v
    obtain ⟨f, J⟩ := (run (τ v)).2
    exact Eq.mp (congrArg (run (τ v)).1.2.2 hi) (J.occ i)
  obtain ⟨f, J⟩ := (run (Finset.univ.sup τ)).2
  have := J.load_le_team T hd hall
  omega

/-! ## Theorem 2 in the model of the variant -/

section Engine

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.DynamicExploration.Models

variable (X : Parts) (p : DynProgram) (w : GraphAgentInstance)

/-- The action of agent `i` in the configuration `c`, on blank boards.  The round graph and the
winners are not in the view, so any choice of them gives this action. -/
def chosen (c : Common.Configuration (dynSystemC w p.base.program) p.base.program.stateType)
    (i : Fin p.base.program.agents) : AgentAct (Fin w.D) :=
  ((dynAlgorithmC p w).compute (c i).2
    ((dynSystemC w p.base.program).look
      (⟨fun _ => 0, ⟨w.H, fun _ _ => none⟩⟩ :
        AgentEnv (Fin w.n) ℕ (PortArbitration w p.base.program.agents))
      (fun j => (c j).1) i)).2.2

/-- The node that an agent at `v` asks for with an action. -/
def target (v : Fin w.n) : AgentAct (Fin w.D) → Option (Fin w.n)
  | .leave q => if q.val < w.G.degree v then some (w.G.nbr v q) else none
  | _ => none

/-- The round environment with a given snapshot and given winners. -/
def envOf (G : SimpleGraph (Fin w.n)) (W : Fin w.n → Fin w.n → Option (Fin p.base.program.agents)) :
    (dynSystemC w p.base.program).Adv :=
  (⟨fun _ => 0, ⟨G, fun v q => W v (w.G.nbr v q)⟩⟩ :
    AgentEnv (Fin w.n) ℕ (PortArbitration w p.base.program.agents))

/-- **No program explores a connected graph from a homebase with fewer than `m - n + 1` agents**, in
the collision-aware engine. -/
theorem engine_fails (hT : X.termination = Assumptions.Family.Termination.Return.meaning)
    (hSync : X.timing = Assumptions.Model.Timing.Sync.meaning) (hH : w.H.Connected)
    (hroot : Graphs.Rooted w.start) (hk : w.team < instanceEdges w + 1 - w.n) :
    ¬ X.dynGoalTaskC (dynamicsReading .oneInterval) DynGoal.exploration p w := by
  rintro ⟨hteam, _, hall⟩
  let home : Fin w.n := w.start ⟨0, w.hteam⟩
  have hm : w.H.edgeSet.ncard = instanceEdges w := by
    let := w.hAdj
    unfold instanceEdges
    rw [Set.ncard_eq_toFinset_card']
    congr
  obtain ⟨s, pos, G, W, hs0, hp0, hst, v, hv⟩ := central_scheduler_fails w.H hH home
    (k := p.base.program.agents) (by rw [hm, Fintype.card_fin, hteam]; exact hk)
    (X.dynInitialConfC w p hteam)
    (fun c i => target w (c i).1.1.1 (chosen p w c i))
    (fun c G W => Common.step _ (dynAlgorithmC p w) Set.univ (envOf p w G W) c)
  let e : DynRunC p w :=
    { conf := s
      sched := fun _ => Set.univ
      adv := fun t => envOf p w (G t) (W t) }
  have hpos : ∀ t i, e.position t i = pos t i := by
    intro t
    induction t with
    | zero =>
      intro i
      rw [hp0 i]
      change (s 0 i).1.1.1 = _
      rw [hs0]
      exact hroot _ _
    | succ t ih =>
      intro i
      have h1 := Common.step_active_position (dynSystemC w p.base.program) (dynAlgorithmC p w)
        Set.univ (envOf p w (G t) (W t)) (s t) (Set.mem_univ i)
      have h2 : e.position (t + 1) i = ((dynSystemC w p.base.program).move (envOf p w (G t) (W t))
          (fun j => (s t j).1) i (chosen p w (s t) i)).1 := by
        change (s (t + 1) i).1.1.1 = _
        rw [(hst t).1]
        exact congrArg Prod.fst h1
      have h3 : (s t i).1.1.1 = pos t i := ih i
      rw [h2, (hst t).2.2.2.2]
      cases ha : chosen p w (s t) i with
      | stay => rw [next_none (by simp only [ha, target])]; exact h3
      | terminate => rw [next_none (by simp only [ha, target])]; exact h3
      | leave q =>
        by_cases hq : q.val < w.G.degree (s t i).1.1.1
        · rw [next_some (v := w.G.nbr (s t i).1.1.1 q) (by simp only [ha, target, ite_eq_left hq]),
            ← h3]
          simp only [dynSystemC, envOf]
          by_cases hw : W t (s t i).1.1.1 (w.G.nbr (s t i).1.1.1 q) = some i
          · by_cases hg : (G t).Adj (s t i).1.1.1 (w.G.nbr (s t i).1.1.1 q)
            · simp [hq, hw, hg]
            · simp [hq, hw, hg]
          · simp [hq, hw]
        · rw [next_none (by simp only [ha, target, ite_eq_right hq]), ← h3]
          simp only [dynSystemC, envOf]
          simp [hq]
  have hok : X.DynExecOkC (dynamicsReading .oneInterval) w e := by
    refine ⟨fun t i => congrFun (hst t).1 i, fun _ _ _ => rfl, fun _ => rfl,
      ⟨fun t => (hst t).2.1, fun t => (hst t).2.2.1⟩, ?_⟩
    rintro t v q hq ⟨j, _, hj1, hj2⟩
    have hj3 : chosen p w (s t) j = .leave q := hj2
    have hj4 : (s t j).1.1.1 = v := hj1
    obtain ⟨i, h1, h2, h3⟩ := (hst t).2.2.2.1 v (w.G.nbr v q)
      ⟨(w.compat _ _).2 ⟨q, hq, rfl⟩, j, (hpos t j).symm.trans hj1, by
        simp only [hj3, hj4, target, ite_eq_left hq]⟩
    refine ⟨i, h1, Set.mem_univ i, (hpos t i).trans h2, ?_⟩
    have h4 : (s t i).1.1.1 = v := (hpos t i).trans h2
    change chosen p w (s t) i = .leave q
    simp only [h4] at h3
    cases ha : chosen p w (s t) i with
    | stay | terminate => rw [ha] at h3; cases h3
    | leave q' =>
      rw [ha] at h3
      simp only [target] at h3
      by_cases hq' : q'.val < w.G.degree v
      · rw [ite_eq_left hq'] at h3
        by_contra hne
        exact w.G.nbr_inj v q' q hq' hq (fun h' => hne (h' ▸ rfl)) (Option.some.inj h3)
      · rw [ite_eq_right hq'] at h3; cases h3
  have hf := hall hteam e (by rw [hSync]; exact fun _ => rfl) hs0 hok
  rw [hT] at hf
  obtain ⟨_, τ, hcov⟩ := (show Specs.MovesAlongEdges _ _ ∧ ∃ τ, Specs.TeamExploresBy _ τ from hf)
  obtain ⟨t, _, i, hi⟩ := hcov v
  exact hv t i ((hpos t i).symm.trans hi)

/-- **The statement of [Dobrev2020Exploration], Theorem 2, p. 150, over a model**: on *every*
instance of the class (graph, ports, homebase and team) with fewer than `m - n + 1` agents, *every*
admitted program fails.  The instance is quantified before the program, so the program may depend on
the graph; the generated row `QuestionOnT` asks only for one bad instance per program. -/
def EveryGraphLower (M : Model) (homebase : M.World → Prop) : Prop :=
  ∀ w : M.World, homebase w → M.team w < M.edges w + 1 - M.size w →
    ∀ alg : M.Algo, M.admits alg w → ¬ M.Solves alg w

/-- **[Dobrev2020Exploration], Theorem 2, p. 150**, over the model of the variant: with all agents
at one homebase, `m - n + 1` agents are needed on every connected graph. -/
theorem dobrev_theorem_two : EveryGraphLower model_v_1_interval
    fun w => Assumptions.Model.Initial.Rooted.meaning.ok w.start := by
  intro w hroot hk alg hadm
  have hok := (composeUDynGoalC_admits _ _ _ _ _ _ _).1 hadm
  exact engine_fails parts_v_1_interval (alg.1.run w.team) w rfl rfl hok.2.2.2.2.2.1 hroot hk

/-- **The row `lb_Dobrev2020Exploration_v_1_interval_0`** ([Dobrev2020Exploration], Theorem 2). -/
theorem obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model :
    Claims.dynamic_exploration.obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model :=
  dobrev_theorem_two

/-- The same bound as a lower bound on the team of a solved instance. -/
theorem dobrev_team_ge (w : model_v_1_interval.World)
    (hroot : Assumptions.Model.Initial.Rooted.meaning.ok w.start) (alg : model_v_1_interval.Algo)
    (hadm : model_v_1_interval.admits alg w) (hsol : model_v_1_interval.Solves alg w) :
    model_v_1_interval.edges w + 1 - model_v_1_interval.size w ≤ model_v_1_interval.team w :=
  not_lt.1 fun hk => dobrev_theorem_two w hroot hk alg hadm hsol

/-- A team of `k` agents at one node of `K₄`. -/
def teamAtK4 (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance :=
  { Claims.dynamic_exploration.rootedK4 with
    team := k
    hteam := hk
    start := fun _ => (0 : Fin 4)
    labels := fun _ => 0
    goodCount := k
    hgoodCount := le_rfl }

/-- **The class is inhabited**: on `K₄` (`m - n + 1 = 3`) teams of one and of two agents are
admitted for every program and lie below the bound. -/
theorem every_graph_class_inhabited (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (alg : model_v_1_interval.Algo) : ∃ w : model_v_1_interval.World,
      model_v_1_interval.admits alg w ∧ Assumptions.Model.Initial.Rooted.meaning.ok w.start ∧
      model_v_1_interval.team w = k ∧
      model_v_1_interval.team w < model_v_1_interval.edges w + 1 - model_v_1_interval.size w := by
  have hc : (teamAtK4 k hk).H.Connected :=
    (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 4)).Connected)
  have edges : model_v_1_interval.edges (teamAtK4 k hk) = 6 := by
    change (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  refine ⟨teamAtK4 k hk, (composeUDynGoalC_admits _ _ _ _ _ _ _).2
    ⟨hk, trivial, fun _ => hk, ⟨hk, le_rfl, fun _ => rfl⟩, trivial, hc, fun _ => hc,
      fun _ _ _ h => h.symm, hk, (inferInstance : Countable (Fin 4)), rfl,
      LabelSpaceOk.of_zero _ _ rfl⟩, fun _ _ => rfl, rfl, ?_⟩
  rw [edges]
  change k < 6 + 1 - 4
  omega

end Engine

end

end MobilityMatters.Survey.DynamicExploration.V1IntervalLowerSource
