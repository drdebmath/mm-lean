module

public import MobilityMatters.Survey.CollaborativeExploration.Shared.TopologyWalkLe
public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Shared port-graph construction of the neighbour-identifier counterexamples (GA-nbr-ids)

One copy of the declarations that `LargeGlobal/NbrIdsCounterexample.lean` and
`LargeLocal/NbrIdsCounterexample.lean` repeated word for word (cleanup task 6429): the two copies of
a switched complete bipartite graph `K_{m,m}` (`portGraph`, `topology`, `topology_dist_le`), the
instance `portInstance` built from a port graph, the view comparison `fixedView_eq`, the step
comparison `portStep_eq` and the counting lemma `exists_unread`. Declarations that mention the
variant's own `syncRun` (and so its `parts_large_*`) stay in the variant files.

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] Thm 3.4 counterexample (GA-nbr-ids), construction | `portGraph`, `topology`, `topology_dist_le` | PROVED (lemmas only) |
| same, run comparison | `fixedView_eq`, `portStep_eq`, `exists_unread` | PROVED (lemmas only) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound

/-- The copy, the side in the copy, and the index on that side. -/
def coords (m : ℕ) : Fin (2 * (2 * m)) ≃ Fin 2 × Fin 2 × Fin m :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- The node with copy `c`, side `s`, and index `x` on that side: `(coords m).symm (c, s, x)`. -/
def node (m : ℕ) (c s : Fin 2) (x : Fin m) : Fin (2 * (2 * m)) :=
  (coords m).symm (c, s, x)

/-- Every `v : Fin (2 * (2 * m))` is `node m c s x` for some copy `c`, side `s`, and index `x`, namely the components of `coords m v`. -/
theorem node_surjective {m : ℕ} (v : Fin (2 * (2 * m))) :
    ∃ c s x, node m c s x = v := by
  refine ⟨(coords m v).1, (coords m v).2.1, (coords m v).2.2, ?_⟩
  simp [node]

/-- The copy of `v`: the first component of `coords m v`. -/
def copy {m : ℕ} (v : Fin (2 * (2 * m))) : Fin 2 := (coords m v).1

/-- The copy of `node m c s x` is `c`, whatever the side `s` and index `x`. -/
theorem copy_node {m : ℕ} (c s : Fin 2) (x : Fin m) : copy (node m c s x) = c := by
  simp [copy, node]

/-- The root: `node m 0 0 ⟨0, hm⟩`, the node of copy `0`, side `0`, and index `0`. The hypothesis `hm : 0 < m` supplies that index as an element of `Fin m`. -/
def root (m : ℕ) (hm : 0 < m) : Fin (2 * (2 * m)) := node m 0 0 ⟨0, hm⟩

/-- The root `root m hm` lies in copy `0`. -/
theorem copy_root (m : ℕ) (hm : 0 < m) : copy (root m hm) = 0 :=
  copy_node 0 0 ⟨0, hm⟩

/-- An edge is indexed by the index of its left endpoint and its port at both ends. -/
def edgeIndex {m : ℕ} (v : Fin (2 * (2 * m))) (p : Fin m) : Fin m × Fin m :=
  let (_, s, x) := coords m v
  (if s = 0 then x else x - p, p)

/-- The coordinates of the neighbour reached from the coordinates `(c, s, x)` by port `p`, under the switch `sw`. The copy `c` is replaced by `c.rev` exactly when `sw` is `some (if s = 0 then x else x - p, p)`; the side `s` is replaced by `s.rev`; and the index becomes `x + p` when `s = 0` and `x - p` when `s ≠ 0`. -/
def nextCoord {m : ℕ} (sw : Option (Fin m × Fin m)) (c s : Fin 2)
    (x p : Fin m) : Fin 2 × Fin 2 × Fin m :=
  (if sw = some (if s = 0 then x else x - p, p) then c.rev else c,
    s.rev, if s = 0 then x + p else x - p)

/-- The neighbour of `v` reached by port `p` under the switch `sw`: unpack `v` as `(c, s, x)` via `coords m`, apply `nextCoord sw c s x p`, and re-encode with `(coords m).symm`. -/
def nextNode {m : ℕ} (sw : Option (Fin m × Fin m))
    (v : Fin (2 * (2 * m))) (p : Fin m) : Fin (2 * (2 * m)) :=
  let (c, s, x) := coords m v
  (coords m).symm (nextCoord sw c s x p)

/-- On a node written as `node m c s x`, `nextNode sw _ p` is `(coords m).symm (nextCoord sw c s x p)`, with no further hypotheses. -/
private theorem nextNode_node {m : ℕ} (sw : Option (Fin m × Fin m)) (c s : Fin 2)
    (x p : Fin m) :
    nextNode sw (node m c s x) p = (coords m).symm (nextCoord sw c s x p) := by
  simp [nextNode, node]

/-- A side `s : Fin 2` is `0` or `1`. -/
private theorem two_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  fin_cases s <;> simp

/-- `nextNode sw` is an involution in the port: going from `v` by port `p` and back by the same port `p` returns `v`, for every switch `sw`, node `v`, and port `p`. -/
theorem nextNode_involution {m : ℕ} (sw : Option (Fin m × Fin m))
    (v : Fin (2 * (2 * m))) (p : Fin m) :
    nextNode sw (nextNode sw v p) p = v := by
  let : NeZero m := ⟨by have := p.isLt; omega⟩
  obtain ⟨c, s, x, rfl⟩ := node_surjective v
  rcases two_cases s with rfl | rfl
  · change nextNode sw (nextNode sw (node m c 0 x) p) p = node m c 0 x
    rw [nextNode_node]
    change nextNode sw (node m (if sw = some (x, p) then c.rev else c) 1 (x + p)) p = _
    rw [nextNode_node]
    simp [nextCoord, node]
    split <;> simp_all
  · rw [nextNode_node]
    change nextNode sw (node m (if sw = some (x - p, p) then c.rev else c) 0 (x - p)) p = _
    rw [nextNode_node]
    simp [nextCoord, node]
    split <;> simp_all

/-- For fixed `sw` and `v`, the map `p ↦ nextNode sw v p` from ports to neighbours is injective: distinct ports `p` and `q` reach distinct neighbours. -/
theorem nextNode_inj {m : ℕ} (sw : Option (Fin m × Fin m))
    (v : Fin (2 * (2 * m))) : Function.Injective (nextNode sw v) := by
  intro p q h
  let : NeZero m := ⟨by have := p.isLt; omega⟩
  obtain ⟨c, s, x, rfl⟩ := node_surjective v
  rw [nextNode_node, nextNode_node] at h
  have hc := congrArg (fun t : Fin 2 × Fin 2 × Fin m => t.2.2) ((coords m).symm.injective h)
  rcases two_cases s with rfl | rfl
  · exact add_left_cancel (by simpa [nextCoord] using hc : x + p = x + q)
  · have hs : x - p = x - q := by simpa [nextCoord] using hc
    exact (sub_right_inj).mp hs

/-- With no switch the graph is two disjoint complete bipartite graphs.
Selecting an edge index exchanges the copies at both edges with that index. -/
def portGraph (m : ℕ) (sw : Option (Fin m × Fin m)) :
    MobilityMatters.Graphs.AgentsRound.PortGraph (Fin (2 * (2 * m))) m where
  degree _ := m
  degree_le _ := le_rfl
  nbr := nextNode sw
  nbr_inj v _ _ _ _ hpq h := hpq (nextNode_inj sw v h)
  rev _ p := p
  rev_valid _ p _ := p.isLt
  rev_spec v p _ := nextNode_involution sw v p

/-- With no switch (`sw = none`), moving from `v` by port `p` stays in the same copy: `copy ((portGraph m none).nbr v p) = copy v`. Here `copy` is the first component of `coords m`, and `(portGraph m none).nbr` is `nextNode none`. -/
theorem copy_nbr_none {m : ℕ} (v : Fin (2 * (2 * m))) (p : Fin m) :
    copy ((portGraph m none).nbr v p) = copy v := by
  obtain ⟨c, s, x, rfl⟩ := node_surjective v
  change copy (nextNode none (node m c s x) p) = _
  rw [nextNode_node, copy_node]
  simp [copy, nextCoord]

/-- If `h : edgeIndex v p ≠ q`, the neighbour reached from `v` by port `p` is the same under the switch `some q` as under no switch: `(portGraph m (some q)).nbr v p = (portGraph m none).nbr v p`. The hypothesis excludes exactly the edge index at which the switch exchanges the two copies. -/
theorem nbr_some_eq_none {m : ℕ} (q : Fin m × Fin m) (v : Fin (2 * (2 * m))) (p : Fin m)
    (h : edgeIndex v p ≠ q) :
    (portGraph m (some q)).nbr v p = (portGraph m none).nbr v p := by
  obtain ⟨c, s, x, rfl⟩ := node_surjective v
  change nextNode (some q) (node m c s x) p = nextNode none (node m c s x) p
  rw [nextNode_node, nextNode_node]
  have hq : q ≠ (if s = 0 then x else x - p, p) := by
    simpa [edgeIndex, node] using h.symm
  simp [nextCoord, hq]

/-- The simple graph on `Fin (2 * (2 * m))` whose adjacency is given by the port graph: `v` is adjacent to `w` iff some port `p : Fin m` has `(portGraph m sw).nbr v p = w`. Symmetry uses `nextNode_involution`, and there are no loops because a port step always changes the side `s`. -/
def topology (m : ℕ) (sw : Option (Fin m × Fin m)) : SimpleGraph (Fin (2 * (2 * m))) where
  Adj v w := ∃ p : Fin m, (portGraph m sw).nbr v p = w
  symm.symm := by
    rintro v w ⟨p, rfl⟩
    exact ⟨p, nextNode_involution sw v p⟩
  loopless.irrefl := by
    rintro v ⟨p, hp⟩
    obtain ⟨c, s, x, rfl⟩ := node_surjective v
    change nextNode sw (node m c s x) p = node m c s x at hp
    rw [nextNode_node] at hp
    have hs := congrArg (fun t : Fin 2 × Fin 2 × Fin m => t.2.1) ((coords m).symm.injective hp)
    rcases two_cases s with rfl | rfl
    · exact (by decide : (1 : Fin 2) ≠ 0) hs
    · exact (by decide : (0 : Fin 2) ≠ 1) hs

/-- From a left-side node `node m c 0 x`, port `p` leads to `node m (if sw = some (x, p) then c.rev else c) 1 (x + p)`: the side becomes `1`, the index becomes `x + p`, and the copy `c` is reversed exactly when the switch is `some (x, p)`. -/
private theorem nbr_left {m : ℕ} (sw : Option (Fin m × Fin m)) (c : Fin 2) (x p : Fin m) :
    (portGraph m sw).nbr (node m c 0 x) p =
      node m (if sw = some (x, p) then c.rev else c) 1 (x + p) := by
  change nextNode sw (node m c 0 x) p = _
  rw [nextNode_node]
  simp [nextCoord, node]

/-- Under the switch `some q`, the left-side node `node m c 0 x` is adjacent in `topology m (some q)` to the right-side node `node m c 1 y` in the same copy `c`, provided `h : x ≠ q.1 ∨ y ≠ q.1 + q.2`. The hypothesis excludes the single edge whose index is `q`, which is the edge exchanged with the other copy. -/
private theorem kept_adj {m : ℕ} (q : Fin m × Fin m) (c : Fin 2) (x y : Fin m)
    (h : x ≠ q.1 ∨ y ≠ q.1 + q.2) :
    (topology m (some q)).Adj (node m c 0 x) (node m c 1 y) := by
  let : NeZero m := ⟨by have := x.isLt; omega⟩
  have hxy : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
  have hq : some q ≠ some (x, y - x) := by
    intro he
    have hq := Option.some.inj he
    have hx := congrArg Prod.fst hq
    have hp := congrArg Prod.snd hq
    have hy : q.1 + q.2 = y := by rw [hx, hp, hxy]
    exact h.elim (fun hx' => hx' hx.symm) (fun hy' => hy' hy.symm)
  exact ⟨y - x, by rw [nbr_left]; simp [hq, hxy]⟩

/-- Thin application of the shared `Shared.switched_bipartite_walk_le_eight` (task 5084). -/
private theorem topology_walk_le (m : ℕ) (hm : 2 ≤ m) (q : Fin m × Fin m)
    (v : Fin (2 * (2 * m))) :
    ∃ p : (topology m (some q)).Walk (root m (by omega)) v, p.length ≤ 8 := by
  unfold root
  have hcross : (topology m (some q)).Adj (node m 0 0 q.1) (node m 1 1 (q.1 + q.2)) := by
    refine ⟨q.2, ?_⟩
    rw [nbr_left]
    obtain ⟨x, y⟩ := q
    simp
  exact MobilityMatters.Survey.CollaborativeExploration.Shared.switched_bipartite_walk_le_eight
    (topology m (some q)) (node m) hm q node_surjective (kept_adj q) hcross v

/-- For `hm : 2 ≤ m` and any switch index `q`, the switched topology `topology m (some q)` is connected: every pair of nodes is joined by a walk through the root `root m (by omega)`, using `topology_walk_le`. -/
theorem topology_connected (m : ℕ) (hm : 2 ≤ m) (q : Fin m × Fin m) :
    (topology m (some q)).Connected := by
  let : Nonempty (Fin (2 * (2 * m))) := ⟨root m (by omega)⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨pu, _⟩ := topology_walk_le m hm q u
  obtain ⟨pv, _⟩ := topology_walk_le m hm q v
  exact ⟨pu.reverse.append pv⟩

/-- For `hm : 2 ≤ m` and any switch index `q`, every node `v` is within distance `8` of the root in `topology m (some q)`: `(topology m (some q)).dist (root m (by omega)) v ≤ 8`, from the walk given by `topology_walk_le`. -/
theorem topology_dist_le (m : ℕ) (hm : 2 ≤ m) (q : Fin m × Fin m)
    (v : Fin (2 * (2 * m))) :
    (topology m (some q)).dist (root m (by omega)) v ≤ 8 := by
  obtain ⟨p, hp⟩ := topology_walk_le m hm q v
  exact ((topology m (some q)).dist_le p).trans hp

/-- Put all agents on a chosen root and label the nodes and agents by their indices. -/
abbrev portInstance {n d : ℕ} (G : PortGraph (Fin n) d) (H : SimpleGraph (Fin n))
    (hAdj : DecidableRel H.Adj)
    (hCompat : ∀ v w, H.Adj v w ↔ ∃ p : Fin d, p.val < G.degree v ∧ G.nbr v p = w)
    (root : Fin n) (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := n
  D := d
  G := G
  H := H
  hAdj := hAdj
  compat := hCompat
  team := k
  hteam := hk
  start := fun _ => root
  labels := Fin.val
  blackHole := root
  treasure := root
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  labelsVisible := true

/-- The empty board environment on `Fin n` with values in `ℕ`: every node has board value `0`, and the shared board data is `()`. Used as the adversary board in `syncRun`. -/
def zeroBoards (n : ℕ) : AgentEnv (Fin n) ℕ Unit := ⟨fun _ => 0, ()⟩

/-- A fixed configuration snapshot for program `p` on `Fin n` with degree parameter `d`: for each agent `i : Fin p.agents`, the pair of its position and memory state together with its state, i.e. `Fin p.agents → (Fin n × p.Mem d) × p.stateType`. Used to compare views and steps independently of a particular execution. -/
abbrev FixedConf (p : GraphAgentProgram) (n d : ℕ) :=
  Fin p.agents → (Fin n × p.Mem d) × p.stateType

/-- The view of agent `i` for program `p` in the `graphAgentSystem` of the instance `portInstance G H hAdj hCompat root k hk`, taken on the empty board `zeroBoards n` and with agent positions given by the first component of the fixed configuration `c`. The hypotheses `hCompat` (adjacency in `H` matches steps of `G`), `root`, `k` and `hk : 1 ≤ k` are those needed to form that instance; `c` and `i` fix the positions and the agent whose view is taken. -/
noncomputable def fixedView {n d : ℕ} (p : GraphAgentProgram) (G : PortGraph (Fin n) d)
    (H : SimpleGraph (Fin n)) (hAdj : DecidableRel H.Adj)
    (hCompat : ∀ v w, H.Adj v w ↔ ∃ q : Fin d, q.val < G.degree v ∧ G.nbr v q = w)
    (root : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (c : FixedConf p n d) (i : Fin p.agents) :
    AgentSnap (Fin p.agents) (p.Mem d) (Fin d) ℕ ℕ :=
  (graphAgentSystem (portInstance G H hAdj hCompat root k hk) p).look
    (zeroBoards n) (fun j => (c j).1) i

/-- Two instances built from port graphs `G₀` and `G₁` with the same degrees (`hd : G₀.degree = G₁.degree`) and the same reverse ports (`hr : G₀.rev = G₁.rev`) give agent `i` the same view on the same fixed configuration `c`, with the same `root`, `k` and `hk : 1 ≤ k`. The simple graphs `H₀` and `H₁` and their decidability and compatibility data `hAdj₀`, `hAdj₁`, `hCompat₀` and `hCompat₁` do not affect the view, so they may differ. -/
theorem fixedView_eq {n d : ℕ} (p : GraphAgentProgram)
    (G₀ G₁ : PortGraph (Fin n) d)
    (H₀ H₁ : SimpleGraph (Fin n)) (hAdj₀ : DecidableRel H₀.Adj) (hAdj₁ : DecidableRel H₁.Adj)
    (hCompat₀ : ∀ v w, H₀.Adj v w ↔ ∃ q : Fin d, q.val < G₀.degree v ∧ G₀.nbr v q = w)
    (hCompat₁ : ∀ v w, H₁.Adj v w ↔ ∃ q : Fin d, q.val < G₁.degree v ∧ G₁.nbr v q = w)
    (root : Fin n) (k : ℕ) (hk : 1 ≤ k) (c : FixedConf p n d) (i : Fin p.agents)
    (hd : G₀.degree = G₁.degree) (hr : G₀.rev = G₁.rev) :
    fixedView p G₀ H₀ hAdj₀ hCompat₀ root k hk c i =
      fixedView p G₁ H₁ hAdj₁ hCompat₁ root k hk c i := by
  simp only [fixedView, graphAgentSystem, labelledAgentSystem, portInstance, hd, hr]

/-- The move chosen by the agent before any position changes in the round. -/
noncomputable def action (p : GraphAgentProgram) (w : GraphAgentInstance)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem w p) p.stateType)
    (i : Fin p.agents) : AgentAct (Fin w.D) :=
  (p.computeFixed w.D (c i).2 ((graphAgentSystem w p).look
    (zeroBoards w.n) (fun j => (c j).1) i)).2.2

/-- The synchronous step from the fixed configuration `c` is the same for the instances built from `G₀` and `G₁` when their degrees agree (`hd`) and their reverse ports agree (`hr`), and when every port actually used is a neighbour in both graphs: `hm` says that whenever `action p` in the `G₀` instance chooses `.leave q` for agent `i`, then `G₀.nbr (c i).1.1 q = G₁.nbr (c i).1.1 q`. The `stay` and `terminate` actions need no neighbour agreement. The step is taken with all agents active (`Set.univ`) on the empty board `zeroBoards n`. -/
theorem portStep_eq {n d : ℕ} (p : GraphAgentProgram)
    (G₀ G₁ : PortGraph (Fin n) d)
    (H₀ H₁ : SimpleGraph (Fin n)) (hAdj₀ : DecidableRel H₀.Adj) (hAdj₁ : DecidableRel H₁.Adj)
    (hCompat₀ : ∀ v w, H₀.Adj v w ↔ ∃ q : Fin d, q.val < G₀.degree v ∧ G₀.nbr v q = w)
    (hCompat₁ : ∀ v w, H₁.Adj v w ↔ ∃ q : Fin d, q.val < G₁.degree v ∧ G₁.nbr v q = w)
    (root : Fin n) (k : ℕ) (hk : 1 ≤ k) (c : FixedConf p n d)
    (hd : G₀.degree = G₁.degree) (hr : G₀.rev = G₁.rev)
    (hm : ∀ i q, action p (portInstance G₀ H₀ hAdj₀ hCompat₀ root k hk) c i = .leave q →
      G₀.nbr (c i).1.1 q = G₁.nbr (c i).1.1 q) :
    MobilityMatters.Common.step (graphAgentSystem (portInstance G₀ H₀ hAdj₀ hCompat₀ root k hk) p)
      (p.toAlgorithm (portInstance G₀ H₀ hAdj₀ hCompat₀ root k hk)) Set.univ (zeroBoards n) c =
    MobilityMatters.Common.step (graphAgentSystem (portInstance G₁ H₁ hAdj₁ hCompat₁ root k hk) p)
      (p.toAlgorithm (portInstance G₁ H₁ hAdj₁ hCompat₁ root k hk)) Set.univ (zeroBoards n) c := by
  funext i
  have hv := fixedView_eq p G₀ G₁ H₀ H₁ hAdj₀ hAdj₁ hCompat₀ hCompat₁ root k hk c i hd hr
  let out := p.computeFixed d (c i).2 (fixedView p G₀ H₀ hAdj₀ hCompat₀ root k hk c i)
  have hout : out.2.2 = action p (portInstance G₀ H₀ hAdj₀ hCompat₀ root k hk) c i := rfl
  let w₀ := portInstance G₀ H₀ hAdj₀ hCompat₀ root k hk
  let w₁ := portInstance G₁ H₁ hAdj₁ hCompat₁ root k hk
  simp only [MobilityMatters.Common.step, Set.mem_univ]
  let out₁ := p.computeFixed d (c i).2 (fixedView p G₁ H₁ hAdj₁ hCompat₁ root k hk c i)
  change (((graphAgentSystem w₀ p).move (zeroBoards n) (fun j => (c j).1) i out.2.2,
    out.2.1), out.1) =
    (((graphAgentSystem w₁ p).move (zeroBoards n) (fun j => (c j).1) i out₁.2.2,
    out₁.2.1), out₁.1)
  have heq : out₁ = out := by
    dsimp only [out₁, out]
    rw [← hv]
  rw [heq]
  cases ha : out.2.2 with
  | stay | terminate => rfl
  | leave q =>
    change ((if q.val < G₀.degree (c i).1.1 then G₀.nbr (c i).1.1 q else (c i).1.1, out.2.1),
        out.1) =
      ((if q.val < G₁.degree (c i).1.1 then G₁.nbr (c i).1.1 q else (c i).1.1, out.2.1), out.1)
    rw [hm i q (hout ▸ ha), hd]

/-- Pigeonhole: a map `f : Fin T × Fin k → Fin m × Fin m` from a domain of cardinality `T * k` to a codomain of cardinality `m * m` misses some value when `h : T * k < m * m` holds, i.e. there is `q : Fin m × Fin m` with `f x ≠ q` for every `x`. -/
theorem exists_unread {m k T : ℕ} (f : Fin T × Fin k → Fin m × Fin m)
    (h : T * k < m * m) : ∃ q, ∀ x, f x ≠ q := by
  classical
  by_contra! hn
  have hs : Function.Surjective f := fun q => hn q
  have hc := Fintype.card_le_of_surjective f hs
  simp at hc
  omega

/-- Adjacency in `topology m sw` is exactly a one-port step of `portGraph m sw`: `v` is adjacent to `w` iff there is a port `q : Fin m` with `q.val < (portGraph m sw).degree v` and `(portGraph m sw).nbr v q = w`. This is the compatibility condition `hCompat` required by `portInstance` for the pair `(portGraph m sw, topology m sw)`. -/
theorem topology_compat (m : ℕ) (sw : Option (Fin m × Fin m)) (v w : Fin (2 * (2 * m))) :
    (topology m sw).Adj v w ↔
      ∃ q : Fin m, q.val < (portGraph m sw).degree v ∧ (portGraph m sw).nbr v q = w := by
  constructor
  · rintro ⟨q, h⟩
    exact ⟨q, q.isLt, h⟩
  · rintro ⟨q, _, h⟩
    exact ⟨q, h⟩

/-- The `GraphAgentInstance` for `m` and `k` with switch `sw`, built as `portInstance (portGraph m sw) (topology m sw) (Classical.decRel _) (topology_compat m sw) (root m hm) k hk`. The hypothesis `hm : 0 < m` supplies the root, and `hk : 1 ≤ k` is the team-size hypothesis of `portInstance`; all agents start at `root m hm`. -/
noncomputable abbrev world (m k : ℕ) (hm : 0 < m) (hk : 1 ≤ k)
    (sw : Option (Fin m × Fin m)) : GraphAgentInstance := by
  classical
  exact portInstance (portGraph m sw) (topology m sw) (Classical.decRel _)
    (topology_compat m sw) (root m hm) k hk

end MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared
