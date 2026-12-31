module

public import MobilityMatters.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Problem-specific axes of the exploration family

Problems `exploration`, `exploration-recolourable`, `exploration-luminous`,
`map-construction`, `collaborative-exploration`, `black-hole-search` and
`decontamination`.
-/

namespace MobilityMatters.Problems

open AtlasAxis

variable {V : Type*}

/-! ## Termination requirement

An agent's run is its node at each step, `w : ℕ → V`. -/

/-- Every node is visited by time `T`. -/
def CoversBy (w : ℕ → V) (T : ℕ) : Prop := ∀ v, ∃ t ≤ T, w t = v

/-- The agent has halted at time `T`: it never moves again. -/
def HaltsAt (w : ℕ → V) (T : ℕ) : Prop := ∀ t ≥ T, w t = w T

-- problem: exploration-recolourable
-- atlas: exploration/termination/return
-- atlas: exploration-recolourable/termination/return
/-- **Exploration with return**: visit every node, then halt at the start node. -/
def ExploreReturn (w : ℕ → V) : Prop := ∃ T, CoversBy w T ∧ HaltsAt w T ∧ w T = w 0

-- atlas: exploration/termination/stop
-- atlas: exploration-recolourable/termination/stop
/-- **Exploration with stop**: visit every node, then halt anywhere. -/
def ExploreStop (w : ℕ → V) : Prop := ∃ T, CoversBy w T ∧ HaltsAt w T

-- problem: exploration
-- problem: oblivious-exploration
-- atlas: exploration/termination/perpetual
-- atlas: exploration-recolourable/termination/perpetual
/-- **Perpetual exploration**: every node is visited at least once; no halting
required. -/
def ExplorePerpetual (w : ℕ → V) : Prop := ∀ v, ∃ t, w t = v

/-- Periodic (or perpetual, in the strong sense) exploration: every node is visited
infinitely often. -/
def ExploreInfinitelyOften (w : ℕ → V) : Prop := ∀ v t, ∃ t' ≥ t, w t' = v

/-- Exploration with return implies exploration with stop: the same halting time works, and the requirement to halt at the start node is dropped. -/
theorem ExploreReturn.stop {w : ℕ → V} (h : ExploreReturn w) : ExploreStop w :=
  let ⟨T, hc, hh, _⟩ := h; ⟨T, hc, hh⟩

/-- Exploration with stop implies perpetual exploration: nodes covered by the halting time are in particular visited at some time. -/
theorem ExploreStop.perpetual {w : ℕ → V} (h : ExploreStop w) : ExplorePerpetual w :=
  fun v => let ⟨_, hc, _⟩ := h; let ⟨t, _, ht⟩ := hc v; ⟨t, ht⟩

/-- Visiting every node infinitely often implies visiting every node at least once (take the bound `t = 0`). -/
theorem ExploreInfinitelyOften.perpetual {w : ℕ → V} (h : ExploreInfinitelyOften w) :
    ExplorePerpetual w := fun v => let ⟨t, _, ht⟩ := h v 0; ⟨t, ht⟩

/-- The termination axis. Here a *higher* level asks less of the algorithm. -/
inductive Termination | return_ | stop | perpetual
  deriving DecidableEq

instance : AtlasAxis Termination where
  level | .return_ => 0 | .stop => 1 | .perpetual => 2
  none := .return_
  level_eq_zero_iff a := by cases a <;> simp

/-- What the algorithm must achieve under each value. -/
def Termination.goal : Termination → (ℕ → V) → Prop
  | .return_, w => ExploreReturn w
  | .stop, w => ExploreStop w
  | .perpetual, w => ExplorePerpetual w

/-- The atlas order on termination requirements is sound: an algorithm that meets a
stronger requirement (lower level) meets every weaker one. Here the goals, not the
environments, are ordered, so the implication runs from low to high level. -/
theorem Termination.goal_anti {a b : Termination} (h : AtlasAxis.AssumesLess a b)
    (w : ℕ → V) : a.goal w → b.goal w := by
  rcases h with rfl | h
  · exact id
  · cases a <;> cases b <;> simp [AtlasAxis.level] at h <;> simp only [Termination.goal]
    · exact ExploreReturn.stop
    · exact fun h => h.stop.perpetual
    · exact ExploreStop.perpetual

/-! ## Knowledge of the graph -/

-- atlas: exploration/knowledge/none
-- atlas: map-construction/knowledge/none
-- atlas: decontamination/knowledge/unknown
-- atlas: bfs-agents/knowledge/none
-- atlas: exploration-recolourable/knowledge/none
-- atlas: leader-election-agents/knowledge/none
-- atlas: mds-agents/knowledge/none
-- atlas: mis-agents/knowledge/none
-- atlas: mst-agents/knowledge/none
-- atlas: subgraph-counting-agents/knowledge/none
/-- **Nothing known**: the algorithm is the same for every graph (a *uniform*
algorithm). `alg : Param → Prog` must be constant. -/
def KnowsNothing {Param Prog : Type*} (alg : Param → Prog) : Prop := ∀ p q, alg p = alg q

-- atlas: exploration/knowledge/bound-n
-- atlas: map-construction/knowledge/bound-n
/-- **An upper bound `N ≥ n`**: the program may depend on `N`, and must work on every
graph with at most `N` nodes. -/
def KnowsBoundN [Fintype V] (N : ℕ) : Prop := Fintype.card V ≤ N

-- atlas: exploration-recolourable/knowledge/exact-n
/-- **The exact `n`** (non-uniform algorithm). -/
def KnowsExactN [Fintype V] (N : ℕ) : Prop := Fintype.card V = N

-- atlas: bfs-agents/knowledge/n-delta
-- atlas: leader-election-agents/knowledge/n-delta
-- atlas: mds-agents/knowledge/n-delta
-- atlas: mis-agents/knowledge/n-delta
-- atlas: mst-agents/knowledge/n-delta
-- atlas: subgraph-counting-agents/knowledge/n-delta
/-- **`n` and `Δ` known** (upper bounds suffice where stated): the given `(N, D)`
bound the number of nodes and the maximum degree. -/
def KnowsNDelta [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (N D : ℕ) : Prop :=
  Fintype.card V ≤ N ∧ G.maxDegree ≤ D

-- atlas: exploration/knowledge/map
-- atlas: black-hole-search/knowledge/map
-- atlas: decontamination/knowledge/known
/-- **A map**: the agent is given a graph `M` isomorphic to `G` (and, where stated, its
position on it). -/
def KnowsMap {W : Type*} (G : SimpleGraph V) (M : SimpleGraph W) : Prop := Nonempty (G ≃g M)

/-- A map gives the exact number of nodes, hence an upper bound: the atlas order
`bound-n < map` is sound. -/
theorem KnowsMap.card_eq [Fintype V] {W : Type*} [Fintype W] {G : SimpleGraph V}
    {M : SimpleGraph W} (h : KnowsMap G M) : KnowsExactN (V := V) (Fintype.card W) := by
  obtain ⟨e⟩ := h
  exact Fintype.card_congr e.toEquiv

/-- Knowing the exact number of nodes `N` gives the upper bound `n ≤ N`, so the atlas order `bound-n < exact-n` is sound. -/
theorem KnowsExactN.boundN [Fintype V] {N : ℕ} (h : KnowsExactN (V := V) N) :
    KnowsBoundN (V := V) N := h.le

-- atlas: black-hole-search/knowledge/none
/-- Black hole search, **no topology** knowledge: `n` is known. -/
def BHSKnowsN [Fintype V] (N : ℕ) : Prop := KnowsExactN (V := V) N

-- atlas: black-hole-search/knowledge/sod
/-- **Sense of direction**: a labelling of the arcs (`λ u v` at the `u` end of edge
`uv`) and a coding function `c` on label strings such that two walks from the same
node end at the same node iff their label strings have the same code. -/
def SenseOfDirection {Λ C : Type*} (G : SimpleGraph V) (lab : V → V → Λ)
    (c : List Λ → C) : Prop :=
  ∀ u v w (p : G.Walk u v) (q : G.Walk u w),
    c (p.darts.map fun d => lab d.fst d.snd) = c (q.darts.map fun d => lab d.fst d.snd) ↔ v = w

/-! ## Marking nodes -/

-- atlas: exploration/markers/none
-- atlas: map-construction/markers/none
-- atlas: black-hole-search/marking/none
-- atlas: map-construction/marking/none
/-- **No markers**: node state is trivial. -/
abbrev NoMarks (V : Type*) := V → Unit

-- atlas: exploration/markers/one-pebble
/-- **One pebble**: at most one node holds the pebble; otherwise the agent carries it. -/
def OnePebble (peb : V → Bool) : Prop := ∀ u v, peb u → peb v → u = v

-- atlas: exploration/markers/pebbles
-- atlas: map-construction/markers/pebbles
-- atlas: black-hole-search/marking/tokens
/-- **`p` pebbles (tokens)**: identical markers, at most `p` of them on nodes. -/
def Pebbles [Fintype V] (p : ℕ) (peb : V → ℕ) : Prop := ∑ v, peb v ≤ p

-- atlas: black-hole-search/marking/whiteboards
-- atlas: map-construction/marking/whiteboards
/-- **Whiteboards**: every node stores a word of a bounded alphabet `W`. -/
abbrev WhiteboardsAt (V W : Type*) := V → W

/-- One pebble is the case `p = 1` of pebbles. -/
theorem onePebble_iff [Fintype V] [DecidableEq V] (peb : V → Bool) :
    OnePebble peb ↔ Pebbles 1 (fun v => if peb v then 1 else 0) := by
  classical
  simp only [OnePebble, Pebbles, Finset.sum_boole, Nat.cast_id]
  constructor
  · intro h
    rw [Finset.card_le_one]
    intro a ha b hb
    simp at ha hb
    exact h a b ha hb
  · intro h u v hu hv
    rw [Finset.card_le_one] at h
    exact h u (by simpa using hu) v (by simpa using hv)

/-! ## Preprocessing (exploration) -/

-- atlas: exploration/advice/none
/-- **Adversarial ports and labels**: the algorithm must work for every port
numbering. -/
def ForAllPortNumberings {Pn : Type*} (Works : Pn → Prop) : Prop := ∀ π, Works π

-- atlas: exploration/advice/ports
/-- **Designer's ports**: some port numbering (a *local orientation*) works. -/
def SomePortNumbering {Pn : Type*} (Works : Pn → Prop) : Prop := ∃ π, Works π

-- atlas: exploration/advice/labels
/-- **Designer's labels**: some labelling of the nodes by `b`-bit labels works, for
every adversarial port numbering. -/
def SomeLabelling {Pn : Type*} (b : ℕ) (Works : (V → Fin (2 ^ b)) → Pn → Prop) : Prop :=
  ∃ lab, ∀ π, Works lab π

/-- If the algorithm works for every port numbering and at least one numbering exists, then some port numbering works: adversarial ports are harder than designer ports. -/
theorem forAll_some {Pn : Type*} [Nonempty Pn] {Works : Pn → Prop}
    (h : ForAllPortNumberings Works) : SomePortNumbering Works :=
  ⟨Classical.arbitrary _, h _⟩

/-! ## Recolourable exploration -/

/-- A step of the agent at `v` changes the colour from `c₀` to `c₁`. -/
inductive Recolouring | fixed | once | unrestricted
  deriving DecidableEq

instance : AtlasAxis Recolouring where
  level | .fixed => 0 | .once => 1 | .unrestricted => 2
  none := .fixed
  level_eq_zero_iff a := by cases a <;> simp

/-- The colour changes allowed under each value, with initial colour `c0`. -/
def Recolouring.allows {C : Type*} (c0 : C) : Recolouring → C → C → Prop
  -- atlas: exploration-recolourable/recolouring/fixed
  | .fixed, old, new => new = old
  -- atlas: exploration-recolourable/recolouring/once
  | .once, old, new => new = old ∨ old = c0
  -- atlas: exploration-recolourable/recolouring/unrestricted
  | .unrestricted, _, _ => True

/-- The allowed recolourings grow along the axis. -/
theorem Recolouring.allows_mono {C : Type*} (c0 : C) {a b : Recolouring}
    (h : AtlasAxis.AssumesLess a b) (old new : C) :
    a.allows c0 old new → b.allows c0 old new := by
  rcases h with rfl | h
  · exact id
  · cases a <;> cases b <;> simp [AtlasAxis.level] at h <;>
      simp only [Recolouring.allows] <;> tauto

-- atlas: exploration-recolourable/colouring/adversarial
/-- **Adversarial initial colours**: the algorithm works from every colouring. -/
def AdversarialColouring {C : Type*} (Works : (V → C) → Prop) : Prop := ∀ ψ, Works ψ

-- atlas: exploration-recolourable/colouring/uniform
/-- **Uniform initial colour `c0`**. -/
def UniformColouring {C : Type*} (c0 : C) (Works : (V → C) → Prop) : Prop :=
  Works fun _ => c0

-- atlas: exploration-recolourable/colouring/designer
/-- **Designer's colours**: some colouring, chosen knowing `G`, works. -/
def DesignerColouring {C : Type*} (Works : (V → C) → Prop) : Prop := ∃ ψ, Works ψ

/-- Working from every initial colouring implies working from the uniform colouring `c0`: the atlas order on initial colourings is sound. -/
theorem AdversarialColouring.uniform {C : Type*} {c0 : C} {Works : (V → C) → Prop}
    (h : AdversarialColouring Works) : UniformColouring c0 Works := h _

/-- Working from the uniform colouring implies that some colouring works, namely the uniform one: uniform colours are harder than designer colours. -/
theorem UniformColouring.designer {C : Type*} {c0 : C} {Works : (V → C) → Prop}
    (h : UniformColouring c0 Works) : DesignerColouring Works := ⟨_, h⟩

-- atlas: exploration-recolourable/ports/none
/-- **No ports**: the agent names a colour; the adversary picks any neighbour of that
colour. -/
def MoveByColour {C : Type*} (G : SimpleGraph V) (ψ : V → C) (v : V) (x : C) (u : V) : Prop :=
  G.Adj v u ∧ ψ u = x

-- result: backtracking: the agent sees its entry port
-- atlas: exploration-recolourable/ports/ports
-- atlas: exploration-recolourable/ports/inport
/-- **Ports** (with or without the entry port): the agent leaves `v` by port `i`. The
entry port is part of the observation when the `inport` value holds. -/
def MoveByPort (G : SimpleGraph V) [G.LocallyFinite]
    (port : ∀ v, G.neighborSet v ≃ Fin (G.degree v)) (v : V) (i : Fin (G.degree v)) : V :=
  ((port v).symm i).1

-- atlas: exploration-recolourable/view/own
/-- **Own view**: `ψ v` and `deg v`. -/
def OwnView {C : Type*} (G : SimpleGraph V) [G.LocallyFinite] (ψ : V → C) (v : V) : C × ℕ :=
  (ψ v, G.degree v)

-- atlas: exploration-recolourable/view/neighbours
/-- **Neighbour view**: also the multiset of neighbours' colours. -/
noncomputable def NeighbourView {C : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (ψ : V → C) (v : V) : C × Multiset C :=
  (ψ v, (G.neighborFinset v).val.map ψ)

/-- The neighbour view determines the own view (degree = size of the multiset). -/
theorem ownView_of_neighbourView {C : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (ψ : V → C) (v : V) :
    OwnView G ψ v = ((NeighbourView G ψ v).1, Multiset.card (NeighbourView G ψ v).2) := by
  simp [OwnView, NeighbourView, SimpleGraph.card_neighborFinset_eq_degree]

-- atlas: exploration-recolourable/memory/oblivious
/-- **Oblivious agent**: action is a function of the observation. -/
def ObliviousAgent (O A : Type*) := O → A

-- atlas: exploration-recolourable/memory/finite
/-- **Finite automaton** with `K` states. -/
def FiniteAgent (K : ℕ) (O A : Type*) := Fin K → O → Fin K × A

-- atlas: exploration-recolourable/memory/log
/-- **`O(log n)` bits**: `b ≤ c · log₂ n` bits for a constant `c`. -/
def LogMemory (c b n : ℕ) : Prop := b ≤ c * Nat.log 2 n

/-- An oblivious agent is a one-state automaton. -/
def ObliviousAgent.toFinite {O A : Type*} (f : ObliviousAgent O A) : FiniteAgent 1 O A :=
  fun s o => (s, f o)

/-! ### Network classes -/

/-- Edge `e` lies on the cycle `c`. -/
def OnCycle (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ e ∈ c.edges

-- atlas: exploration-recolourable/network/arbitrary
/-- **Arbitrary**: finite, simple, connected. -/
def ArbitraryNetwork [Finite V] (G : SimpleGraph V) : Prop := G.Connected

-- atlas: exploration-recolourable/network/cactus
/-- **Cactus**: connected, and every edge lies on at most one cycle (cycles compared by
their edge sets). -/
def IsCactus (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ e, ∀ v (c : G.Walk v v) w (c' : G.Walk w w), c.IsCycle → c'.IsCycle →
    e ∈ c.edges → e ∈ c'.edges → {x | x ∈ c.edges} = {x | x ∈ c'.edges}

-- atlas: exploration-recolourable/network/tree
/-- **Tree**. -/
def IsTreeNetwork (G : SimpleGraph V) : Prop := G.IsTree

/-- A tree is a cactus (it has no cycle at all): the atlas order is sound. -/
theorem IsTreeNetwork.isCactus {G : SimpleGraph V} (h : IsTreeNetwork G) :
    IsCactus G :=
  ⟨h.1, fun _ _ c _ _ hc _ _ _ => absurd hc (h.2 c)⟩

/-! ## Exploration by luminous robots on graphs -/

/-- The nodes a robot at `v` sees with visibility range `φ`. -/
def ballView (G : SimpleGraph V) (φ : ℕ) (v : V) : Set V := {u | G.dist v u ≤ φ}

-- result: 1-hop visibility
-- result: 1-hop view
-- result: 2-hop view
-- result: $\varphi = 1$
-- result: holds for every $\varphi \ge 1$
-- atlas: exploration-luminous/visibility/phi-1
-- atlas: exploration-luminous/visibility/phi-2
-- atlas: exploration-luminous/visibility/phi-3
/-- **Visibility `φ`**: a larger range sees a superset, so an algorithm for `φ` runs
for every larger `φ` by ignoring what lies further away. -/
theorem ballView_mono (G : SimpleGraph V) {φ φ' : ℕ} (h : φ ≤ φ') (v : V) :
    ballView G φ v ⊆ ballView G φ' v := fun _ hu => le_trans hu h

-- problem: exploration-luminous
-- atlas: exploration-luminous/goal/terminating
/-- **Terminating exploration** (robots): every node is visited, and from some time on
no robot is enabled. `pos t r` is robot `r`'s node, `enabled t r` whether its next
cycle would change its position or colour. -/
def TerminatingExploration {R : Type*} (pos : ℕ → R → V) (enabled : ℕ → R → Prop) : Prop :=
  (∀ v, ∃ t r, pos t r = v) ∧ ∃ T, ∀ t ≥ T, ∀ r, ¬ enabled t r

-- atlas: exploration-luminous/goal/perpetual
/-- **Perpetual exploration** (robots): every node is visited infinitely often. -/
def PerpetualExploration {R : Type*} (pos : ℕ → R → V) : Prop :=
  ∀ v t, ∃ t' ≥ t, ∃ r, pos t' r = v

-- atlas: exploration-luminous/goal/both
/-- **Both goals**: solve both (possibly with two algorithms). -/
def BothGoals (Term Perp : Prop) : Prop := Term ∧ Perp

/-- The torus `a × b`: the grid with wrap-around edges. -/
def torus (a b : ℕ) : SimpleGraph (ZMod a × ZMod b) where
  Adj x y := x ≠ y ∧ ((x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1)) ∨
    (x.2 = y.2 ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1)))
  symm := ⟨fun x y => by
    rintro ⟨hne, h⟩
    exact ⟨hne.symm, h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.1.symm, h.2.symm⟩)⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

-- atlas: exploration-luminous/network/torus
/-- **Torus**: isomorphic to some `a × b` torus. -/
def IsTorus (G : SimpleGraph V) : Prop := ∃ a b, Nonempty (G ≃g torus a b)

-- atlas: exploration-luminous/chirality/none
/-- **No chirality**: a snapshot is known only up to an automorphism of the local
lattice (rotation and reflection), chosen anew by the adversary at every Look
(self-inconsistent robots). `Sym` is the symmetry group of the lattice's view. -/
def SnapshotUpTo {S G : Type*} [Group G] [MulAction G S] (s : S) : Set S :=
  MulAction.orbit G s

-- atlas: exploration-luminous/chirality/common
/-- **Common chirality**: a snapshot known up to rotations only: a subgroup of the
symmetries, hence a finer view. -/
theorem snapshotUpTo_subgroup {S G : Type*} [Group G] [MulAction G S] (H : Subgroup G)
    (s : S) : MulAction.orbit H s ⊆ MulAction.orbit G s := by
  rintro _ ⟨h, rfl⟩
  exact ⟨h, rfl⟩

/-! ## Team sizes -/

-- atlas: collaborative-exploration/team/any
/-- Any `k ≥ 2`. -/
def TeamAny (k : ℕ) : Prop := 2 ≤ k
-- atlas: collaborative-exploration/team/k-eq-n
/-- Exactly `k = n`. -/
def TeamEqN (k n : ℕ) : Prop := k = n
-- atlas: collaborative-exploration/team/large
/-- Large teams: `k ≥ D · n^(1+ε)` for a constant `ε > 0`. -/
def TeamLarge (k n D : ℕ) (ε : ℝ) : Prop := 0 < ε ∧ (D : ℝ) * (n : ℝ) ^ (1 + ε) ≤ k

-- atlas: map-construction/team/one
/-- A single agent. -/
def SingleAgent (k : ℕ) : Prop := k = 1
-- atlas: map-construction/team/many
/-- `k ≥ 2` identical agents. -/
def ManyAgents (k : ℕ) : Prop := 2 ≤ k

end MobilityMatters.Problems
