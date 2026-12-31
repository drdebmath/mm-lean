module

public import MobilityMatters.Survey.ExplorationRecolourable.PortColourModel

@[expose] public section

/-!
# Runs of an agent that sees colours only: shared lemmas (hub task #6795)

HAND-WRITTEN.  Lemmas on the runs of a `ViewAgent` that several variants of the family
`exploration-recolourable` use.  No row of the survey is stated here.

* The first part was moved from `OnceTrees.lean` with names and statements unchanged (namespace
  `OnceTrees`).
* The second part, `NumGraph`, is for lower bounds.  A graph is given by numbers: the nodes are
  `0, …, N-1`, the start is `0`, and `E u v` says that `u < v` are adjacent.  An adversary leads the
  agent from the start to some configuration (`Reach`) and keeps an invariant from there on;
  `NumGraph.finish` says what a correct agent then does at the end.

| Source | Lean name | Status |
|---|---|---|
| the agent never waits; the lengths of the runs | `OnceTrees.NeverStays`, `OnceTrees.runLengths` | DEFINED |
| a coloured node was visited | `OnceTrees.visited_of_coloured` | PROVED |
| an invariant kept by an adversary from the start holds at the end | `OnceTrees.exists_end` | PROVED |
| a graph on numbered nodes and its instance | `NumGraph`, `NumGraph.world` | DEFINED |
| a reached configuration is the end of a run | `NumGraph.Reach.run` | PROVED |
| an invariant kept from a reached configuration holds at the end | `NumGraph.finish` | PROVED |
| a correct agent does not end while a node is unvisited | `NumGraph.must_move` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

namespace OnceTrees

/-- the agent moves or stops; it never waits at a node -/
def NeverStays {C : Type} (a : ViewAgent C) : Prop := ∀ c M, (a.rule c M).2 ≠ .stay

/-- the lengths of the runs, over all adversaries -/
def runLengths {C : Type} (a : ViewAgent C) (w : GraphWorld) : Set ℕ := {T | ∃ ρ, a.IsRun w ρ T}

/-- A coloured node was visited: the agent colours only the node it is at. -/
theorem visited_of_coloured {C : Type} {a : ViewAgent C} {w : GraphWorld}
    {ρ : ℕ → ViewAgent.Conf C w} {T : ℕ} (hρ : a.IsRun w ρ T) (v : Fin w.n) :
    ∀ t ≤ T, (ρ t).col v ≠ a.init → ∃ s ≤ t, (ρ s).pos = v := by
  intro t
  induction t with
  | zero => intro _ h; rw [hρ.1] at h; exact (h rfl).elim
  | succ t ih =>
    intro ht h
    by_cases hv : (ρ t).pos = v
    · exact ⟨t, by omega, hv⟩
    · have : (ρ (t + 1)).col v = (ρ t).col v := by
        have hs := hρ.2 t (by omega)
        generalize ρ (t + 1) = c' at hs
        cases hs with
        | move _ _ _ => exact Function.update_of_ne (Ne.symm hv) _ _
        | stay _ => exact Function.update_of_ne (Ne.symm hv) _ _
      rw [this] at h
      obtain ⟨s, hs, hv'⟩ := ih (by omega) h
      exact ⟨s, by omega, hv'⟩

/-- **An invariant kept by some adversary holds at the end of a correct run.**  `S c H` speaks of a
configuration and of the set `H` of the nodes visited so far.  If the adversary can keep `S` at every
configuration with a step, then an agent that explores and returns reaches a configuration at the
start with `S` and all nodes visited. -/
theorem exists_end {C : Type} {a : ViewAgent C} {w : GraphWorld}
    (S : ViewAgent.Conf C w → Set (Fin w.n) → Prop) (h0 : S (a.start w) {w.start})
    (hs : ∀ c H, S c H → (∃ c', a.Step c c') → ∃ c', a.Step c c' ∧ S c' (insert c'.pos H))
    (h : a.ExploresReturn w) : ∃ c, S c Set.univ ∧ c.pos = w.start := by
  classical
  let X := {p : ViewAgent.Conf C w × Set (Fin w.n) // S p.1 p.2}
  let f : X → X := fun x =>
    if h : ∃ c', a.Step x.1.1 c' then
      ⟨((hs _ _ x.2 h).choose, insert (hs _ _ x.2 h).choose.pos x.1.2),
        (hs _ _ x.2 h).choose_spec.2⟩
    else x
  have hf : ∀ x : X, (∃ c', a.Step x.1.1 c') → a.Step x.1.1 (f x).1.1 := fun x hx => by
    simp only [f, hx, dite_true]; exact (hs _ _ x.2 hx).choose_spec.1
  have hH : ∀ x : X, (f x).1.2 = insert (f x).1.1.pos x.1.2 ∨ f x = x := fun x => by
    by_cases hx : ∃ c', a.Step x.1.1 c'
    · left; simp only [f, hx, dite_true]
    · right; simp only [f, hx, dite_false]
  let ξ : ℕ → X := fun t => f^[t] ⟨(a.start w, {w.start}), h0⟩
  have hξ : ∀ t, ξ (t + 1) = f (ξ t) := fun t => Function.iterate_succ_apply' _ _ _
  have hrun : ∀ T, (∀ t < T, ∃ c', a.Step (ξ t).1.1 c') → a.IsRun w (fun t => (ξ t).1.1) T :=
    fun T hT => ⟨rfl, fun t ht => by
      show a.Step (ξ t).1.1 (ξ (t + 1)).1.1
      rw [hξ]; exact hf _ (hT t ht)⟩
  by_cases hall : ∀ t, ∃ c', a.Step (ξ t).1.1 c'
  · exact (h.1 ⟨_, fun T => hrun T fun t _ => hall t⟩).elim
  · have hex : ∃ t, ¬ ∃ c', a.Step (ξ t).1.1 c' := not_forall.1 hall
    obtain ⟨-, hp, hv⟩ := h.2 _ _ (hrun (Nat.find hex) fun t ht => not_not.1 (Nat.find_min hex ht))
      (Nat.find_spec hex)
    -- the second component contains the nodes visited so far
    have hmem : ∀ t, ∀ s ≤ t, (ξ s).1.1.pos ∈ (ξ t).1.2 := by
      intro t
      induction t with
      | zero => intro s hs; obtain rfl := Nat.le_zero.1 hs; exact Set.mem_singleton _
      | succ t ih =>
        intro s hs
        rcases Nat.lt_or_ge s (t + 1) with hlt | hge
        · have hi := ih s (by omega)
          rw [hξ]
          rcases hH (ξ t) with h | h
          · rw [h]; exact Set.mem_insert_of_mem _ hi
          · rw [h]; exact hi
        · obtain rfl : s = t + 1 := by omega
          rw [hξ]
          rcases hH (ξ t) with h | h
          · rw [h]; exact Set.mem_insert _ _
          · rw [h]; exact ih t le_rfl
    have huniv : (ξ (Nat.find hex)).1.2 = Set.univ := by
      refine Set.eq_univ_of_forall fun v => ?_
      obtain ⟨s, hs, rfl⟩ := hv v
      exact hmem _ s hs
    exact ⟨_, huniv ▸ (ξ (Nat.find hex)).2, hp⟩

end OnceTrees

open OnceTrees

/-! ## Graphs on numbered nodes -/

/-- **A graph on the nodes `0, …, N-1`**: `E u v` is read for `u < v` only.  Every node but `0` has a
smaller neighbour, so the graph is connected. -/
structure NumGraph where
  /-- the number of nodes -/
  N : ℕ
  /-- the edges `u < v` -/
  E : ℕ → ℕ → Prop
  /-- there is a node -/
  pos : 0 < N
  /-- a smaller neighbour -/
  down : ∀ v, 0 < v → v < N → ∃ u < v, E u v

namespace NumGraph

/-- adjacency -/
def Adj (G : NumGraph) (u v : ℕ) : Prop := (u < v ∧ G.E u v) ∨ (v < u ∧ G.E v u)

/-- the simple graph -/
def graph (G : NumGraph) : SimpleGraph (Fin G.N) where
  Adj u v := G.Adj u v
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact absurd h.1 (lt_irrefl _)⟩

theorem graph_connected (G : NumGraph) : G.graph.Connected := by
  have R := MobilityMatters.Graphs.reachable_of_rank (G := G.graph) ⟨0, G.pos⟩ (fun v => v.1)
    (fun v hv => by
      have h0 : 0 < v.1 := Nat.pos_of_ne_zero fun h => hv (Fin.ext h)
      obtain ⟨u, hu, hE⟩ := G.down v.1 h0 v.2
      exact ⟨⟨u, hu.trans v.2⟩, Or.inr ⟨hu, hE⟩, hu⟩)
  have : Nonempty (Fin G.N) := ⟨⟨0, G.pos⟩⟩
  exact { preconnected := fun u v => (R u).trans (R v).symm }

/-- **The instance**: the graph with the start node `0`. -/
noncomputable def world (G : NumGraph) : GraphWorld :=
  ⟨G.N, G.graph, Classical.decRel _, G.graph_connected, ⟨0, G.pos⟩⟩

variable {C : Type}

/-- a configuration with numbered nodes, and the nodes visited so far -/
structure St (C : Type) where
  /-- the node of the agent -/
  pos : ℕ
  /-- the colours -/
  col : ℕ → C
  /-- the visited nodes -/
  vis : Set ℕ

open Classical in
/-- the multiset of the colours of the neighbours of `p` -/
noncomputable def view (G : NumGraph) (g : ℕ → C) (p : ℕ) : Multiset C :=
  ((Finset.range G.N).filter (G.Adj p)).val.map g

/-- The view, from a list of the neighbours. -/
theorem view_eq (G : NumGraph) (g : ℕ → C) {p : ℕ} (l : List ℕ) (hl : l.Nodup)
    (h : ∀ u, (u < G.N ∧ G.Adj p u) ↔ u ∈ l) : G.view g p = ((l.map g : List C) : Multiset C) := by
  classical
  have : ((Finset.range G.N).filter (G.Adj p)).val = (l : Multiset ℕ) :=
    (Multiset.Nodup.ext (Finset.nodup _) (Multiset.coe_nodup.2 hl)).2 fun u => by
      rw [Finset.mem_val, Finset.mem_filter, Finset.mem_range, Multiset.mem_coe]; exact h u
  unfold view
  exact (congrArg (Multiset.map g) this).trans (Multiset.map_coe _ _)

/-- what the agent decides -/
noncomputable def act (G : NumGraph) (a : ViewAgent C) (x : St C) : C × ViewAct C :=
  a.rule (x.col x.pos) (G.view x.col x.pos)

/-- the adversary may lead the agent to `q` -/
def CanGo (G : NumGraph) (a : ViewAgent C) (x : St C) (q : ℕ) : Prop :=
  q < G.N ∧ G.Adj x.pos q ∧ (G.act a x).2 = .move (x.col q)

/-- the configuration after the move to `q` -/
noncomputable def next (G : NumGraph) (a : ViewAgent C) (x : St C) (q : ℕ) : St C :=
  ⟨q, Function.update x.col x.pos (G.act a x).1, insert q x.vis⟩

/-- one move -/
def Step (G : NumGraph) (a : ViewAgent C) (x y : St C) : Prop := ∃ q, G.CanGo a x q ∧ y = G.next a x q

/-- the initial configuration -/
def init (a : ViewAgent C) : St C := ⟨0, fun _ => a.init, {0}⟩

/-- **The adversary can lead the agent from the start to `x`.** -/
def Reach (G : NumGraph) (a : ViewAgent C) : St C → Prop :=
  Relation.ReflTransGen (G.Step a) (init a)

theorem Reach.next {G : NumGraph} {a : ViewAgent C} {x : St C} {q : ℕ} (h : G.Reach a x)
    (hq : G.CanGo a x q) : G.Reach a (G.next a x q) := h.tail ⟨q, hq, rfl⟩

theorem Reach.lt {G : NumGraph} {a : ViewAgent C} {x : St C} (h : G.Reach a x) : x.pos < G.N := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, _, q, hq, rfl⟩
  · rw [h]; exact G.pos
  · exact hq.1

/-- the configuration of the model -/
noncomputable def conf (G : NumGraph) (x : St C) : ViewAgent.Conf C G.world :=
  ⟨⟨x.pos % G.N, Nat.mod_lt _ G.pos⟩, fun v => x.col v.1⟩

theorem act_conf (G : NumGraph) (a : ViewAgent C) {x : St C} (hx : x.pos < G.N) :
    a.act (G.conf x) = G.act a x := by
  classical
  have hp : (G.conf x).pos = (⟨x.pos, hx⟩ : Fin G.N) := Fin.ext (Nat.mod_eq_of_lt hx)
  have h1 : (G.conf x).col (G.conf x).pos = x.col x.pos := by rw [hp]; rfl
  have h2 : ViewAgent.nbrs (G.conf x) = G.view x.col x.pos := by
    unfold ViewAgent.nbrs view
    rw [hp]
    have e : (G.conf x).col = x.col ∘ Fin.val := rfl
    rw [e, ← Multiset.map_map]
    congr 1
    refine (Multiset.Nodup.ext (Multiset.Nodup.map Fin.val_injective (Finset.nodup _))
      (Finset.nodup _)).2 fun u => ?_
    rw [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_range]
    have hm : ∀ v : Fin G.N, v ∈ (G.world.G.neighborFinset (⟨x.pos, hx⟩ : Fin G.N)).val ↔
        G.Adj x.pos v.1 := fun v => SimpleGraph.mem_neighborFinset G.world.G (⟨x.pos, hx⟩ : Fin G.N) v
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, (hm v).1 hv⟩
    · rintro ⟨hu, h⟩
      exact ⟨⟨u, hu⟩, (hm ⟨u, hu⟩).2 h, rfl⟩
  unfold ViewAgent.act act
  rw [h1, h2]

theorem conf_step {G : NumGraph} {a : ViewAgent C} {x y : St C} (hx : x.pos < G.N)
    (h : G.Step a x y) : a.Step (G.conf x) (G.conf y) := by
  obtain ⟨q, ⟨hq, hadj, hact⟩, rfl⟩ := h
  have hp : (G.conf x).pos = (⟨x.pos, hx⟩ : Fin G.N) := Fin.ext (Nat.mod_eq_of_lt hx)
  have key := ViewAgent.Step.move (a := a) (c := G.conf x) (d := x.col q) (u := (⟨q, hq⟩ : Fin G.N))
    (by rw [act_conf G a hx]; exact hact) (by rw [hp]; exact hadj) rfl
  rw [act_conf G a hx, hp] at key
  have e : G.conf (G.next a x q) = ⟨(⟨q, hq⟩ : Fin G.N),
      Function.update (G.conf x).col (⟨x.pos, hx⟩ : Fin G.N) (G.act a x).1⟩ := by
    have h1 : (G.conf (G.next a x q)).pos = (⟨q, hq⟩ : Fin G.N) := Fin.ext (Nat.mod_eq_of_lt hq)
    have h2 : (G.conf (G.next a x q)).col =
        Function.update (G.conf x).col (⟨x.pos, hx⟩ : Fin G.N) (G.act a x).1 := by
      funext v
      change Fin G.N at v
      by_cases hv : v = ⟨x.pos, hx⟩
      · subst hv
        exact (Function.update_self x.pos (G.act a x).1 x.col).trans
          (Function.update_self (⟨x.pos, hx⟩ : Fin G.N) (G.act a x).1 (G.conf x).col).symm
      · exact (Function.update_of_ne (fun h => hv (Fin.ext h)) (G.act a x).1 x.col).trans
          (Function.update_of_ne hv (G.act a x).1 (G.conf x).col).symm
    rw [← h1, ← h2]
  rw [e]; exact key

theorem canGo_of_conf {G : NumGraph} {a : ViewAgent C} (hstay : NeverStays a) {x : St C}
    (hx : x.pos < G.N) (h : ∃ c, a.Step (G.conf x) c) : ∃ q, G.CanGo a x q := by
  have hp : (G.conf x).pos = (⟨x.pos, hx⟩ : Fin G.N) := Fin.ext (Nat.mod_eq_of_lt hx)
  obtain ⟨c, h⟩ := h
  cases h with
  | stay h => exact (hstay _ _ h).elim
  | @move d u h hu hd =>
    rw [act_conf G a hx] at h
    rw [hp] at hu
    subst hd
    exact ⟨u.1, u.2, hu, h⟩

theorem conf_init (G : NumGraph) (a : ViewAgent C) : G.conf (init a) = a.start G.world := by
  have h : (G.conf (init a)).pos = (⟨0, G.pos⟩ : Fin G.N) := Fin.ext (Nat.zero_mod _)
  show (⟨(G.conf (init a)).pos, _⟩ : ViewAgent.Conf C G.world) = _
  rw [h]; rfl

/-- **A reached configuration is the end of a run**, and `vis` is the set of the visited nodes. -/
theorem Reach.run {G : NumGraph} {a : ViewAgent C} {x : St C} (h : G.Reach a x) :
    ∃ ρ T, a.IsRun G.world ρ T ∧ ρ T = G.conf x ∧ ∀ v, v ∈ x.vis ↔ ∃ t ≤ T, (ρ t).pos.1 = v := by
  induction h with
  | refl =>
    refine ⟨fun _ => a.start G.world, 0, ⟨rfl, fun t ht => by omega⟩, (conf_init G a).symm,
      fun v => ⟨fun hv => ⟨0, le_rfl, (Set.mem_singleton_iff.1 hv).symm⟩, ?_⟩⟩
    rintro ⟨_, -, rfl⟩
    exact Set.mem_singleton _
  | @tail x y hx hs ih =>
    obtain ⟨ρ, T, hρ, hT, hv⟩ := ih
    have hstep := conf_step (Reach.lt hx) hs
    refine ⟨fun t => if t ≤ T then ρ t else G.conf y, T + 1, ⟨?_, fun t ht => ?_⟩, ?_, ?_⟩
    · simp only [Nat.zero_le, ite_true]; exact hρ.1
    · by_cases h : t + 1 ≤ T
      · simp only [h, (by omega : t ≤ T), ite_true]; exact hρ.2 t (by omega)
      · obtain rfl : t = T := by omega
        simp only [h, le_refl, ite_true, ite_false, hT]; exact hstep
    · simp
    · obtain ⟨q, hq, rfl⟩ := hs
      have e : (G.conf (G.next a x q)).pos.1 = q := Nat.mod_eq_of_lt hq.1
      intro v
      show v ∈ insert q x.vis ↔ _
      rw [Set.mem_insert_iff, hv]
      constructor
      · rintro (rfl | ⟨t, ht, h⟩)
        · exact ⟨T + 1, le_rfl, by simp only [show ¬ T + 1 ≤ T by omega, ite_false]; exact e⟩
        · exact ⟨t, by omega, by simp only [ht, ite_true]; exact h⟩
      · rintro ⟨t, -, h⟩
        by_cases ht : t ≤ T
        · simp only [ht, ite_true] at h; exact Or.inr ⟨t, ht, h⟩
        · simp only [ht, ite_false] at h; exact Or.inl (h.symm.trans e)

/-- **An invariant that the adversary keeps from a reached configuration on holds at the end of a
correct run**: then the agent stops at the start, and every node is visited. -/
theorem finish {G : NumGraph} {a : ViewAgent C} (hstay : NeverStays a)
    (h : a.ExploresReturn G.world) (S : St C → Prop)
    (hs : ∀ x, x.pos < G.N → S x → (∃ q, G.CanGo a x q) → ∃ q, G.CanGo a x q ∧ S (G.next a x q))
    {x : St C} (hr : G.Reach a x) (h0 : S x) :
    ∃ y, S y ∧ y.pos = 0 ∧ (G.act a y).2 = .stop ∧ ∀ v < G.N, v ∈ y.vis := by
  by_contra hno
  have hstep : ∀ y, G.Reach a y → S y → ∃ q, G.CanGo a y q := by
    intro y hy hS
    by_contra hq
    obtain ⟨ρ, T, hρ, hT, hvis⟩ := hy.run
    have hend : ¬ ∃ c, a.Step (ρ T) c := fun hc => hq (canGo_of_conf hstay hy.lt (hT ▸ hc))
    obtain ⟨h1, h2, h3⟩ := h.2 ρ T hρ hend
    rw [hT] at h1 h2
    have hpos : y.pos = 0 := by
      have := congrArg Fin.val h2
      have e : y.pos % G.N = 0 := this
      rwa [Nat.mod_eq_of_lt hy.lt] at e
    refine hno ⟨y, hS, hpos, ?_, ?_⟩
    · rw [← act_conf G a hy.lt]; exact h1
    · intro v hv
      obtain ⟨t, ht, e⟩ := h3 (⟨v, hv⟩ : Fin G.N)
      exact (hvis v).2 ⟨t, ht, congrArg Fin.val e⟩
  let X := {y : St C // G.Reach a y ∧ ∃ z, Relation.ReflTransGen (G.Step a) y z ∧ S z}
  have hX : ∀ y : X, ∃ z : X, G.Step a y.1 z.1 := by
    rintro ⟨y, hy, z, hyz, hz⟩
    rcases Relation.ReflTransGen.cases_head hyz with rfl | ⟨y', hy', hz'⟩
    · obtain ⟨q, hq, hS⟩ := hs y hy.lt hz (hstep y hy hz)
      exact ⟨⟨_, hy.next hq, _, .refl, hS⟩, q, hq, rfl⟩
    · exact ⟨⟨y', Relation.ReflTransGen.tail hy hy', z, hz', hz⟩, hy'⟩
  choose f hf using hX
  let ξ : ℕ → X := fun t => f^[t] ⟨init a, .refl, x, hr, h0⟩
  have hξ : ∀ t, ξ (t + 1) = f (ξ t) := fun t => Function.iterate_succ_apply' _ _ _
  refine h.1 ⟨fun t => G.conf (ξ t).1, fun T => ⟨?_, fun t _ => ?_⟩⟩
  · exact conf_init G a
  · refine conf_step (ξ t).2.1.lt ?_
    rw [hξ]; exact hf _

/-- **A correct agent moves on while a node is unvisited.** -/
theorem must_move {G : NumGraph} {a : ViewAgent C} (hstay : NeverStays a)
    (h : a.ExploresReturn G.world) {x : St C} (hr : G.Reach a x) {v : ℕ} (hv : v < G.N)
    (hx : v ∉ x.vis) : ∃ q, G.CanGo a x q := by
  by_contra hq
  obtain ⟨y, rfl, -, -, h'⟩ := finish hstay h (fun y => y = x)
    (fun y _ hy hq' => (hq (hy ▸ hq')).elim) hr rfl
  exact hx (h' v hv)

end NumGraph

end MobilityMatters.Survey.ExplorationRecolourable
