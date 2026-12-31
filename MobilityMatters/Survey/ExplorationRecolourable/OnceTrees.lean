module

public import MobilityMatters.Survey.ExplorationRecolourable.PortColourModel
public import MobilityMatters.Survey.ExplorationRecolourable.ViewAgentRuns
public import MobilityMatters.Survey.ExplorationRecolourable.Shared.DupPathgraphIstree
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.OnceTrees
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Once-colourable nodes on trees: four colours are enough and needed (hub task #6794)

HAND-WRITTEN.  The variant `once-trees` of the family `exploration-recolourable`: one agent without
memory on a tree.  It sees the colour of its node and the colours of the neighbours, no port numbers,
and may colour a node only while the node is uncoloured.  It has to visit every node, return to its
start and stop.  The source is [Bockenhauer2023Inports] (arXiv version).

## The model `model_once_trees`

* `World = TreeWorld`: every finite tree with a start node, the one-node tree included.
* `Algo = OnceAgent`: a rule from the colour of the node and the multiset of the colours of the
  neighbours to a new colour and either a colour to go to or a stop (p. 5).  `Once`: only a node of
  colour `c₀` changes its colour (p. 5).  `NeverStays`: the paper has only a move or `Stop`.
  The agent may leave an uncoloured node uncoloured (p. 5; the proof of Theorem 2 treats that case).
* `Solves` (= `goal`) is `ViewAgent.ExploresReturn` (correctness, p. 6): over **all** runs, that is
  over all choices of the adversary among the neighbours of the requested colour, no run is
  infinite, and every run that has ended has visited every node and has stopped at the start.
* `colours`: the size of the colour type, **the uncoloured state `c₀` included**.  The paper does not
  count `c₀` (p. 6): its "at most 3 colors" is `4` here, its "less than 3 colors" is `< 4` here.
* `time`: the number of moves of the longest run; `timeBounded`: the runs have a common bound.
* `bits = 0`: a `ViewAgent` has no state at all, so no memory is left out of the count.
* `team = agents = 1`; `size = n`, `edges = m`, `degree`, `diameter`: of the tree.

**Deviations.**
* The paper forbids a rule that asks for a colour no neighbour has (p. 5).  Here the rule is
  allowed and the run fails.  An agent that solves an instance never does this on a run.
  TreeExploration itself has such a rule value on neighbourhoods that never occur.
* The rule of an agent that stops also gives a colour, which is not written.  The goal does not
  read it.

## Rows and theorems

| Source | Lean name | Status |
|---|---|---|
| [Bockenhauer2023Inports] Thm 1, p. 8 (Algorithm 1, p. 7): TreeExploration is correct on trees | `OnceTrees.treeExploration_solves` | PROVED |
| generated row `obligation_Bockenhauer2023Inports_once_trees_0` | `Bockenhauer2023Inports_once_trees_0_at_model` | PROVED; the row leaves the time `finite` |
| generated row `obligation_optimal_memory_once_trees` | `optimal_memory_once_trees_at_model` | PROVED (same statement) |
| [Bockenhauer2023Inports] Thm 2, p. 8: no algorithm with fewer than 4 colours (`c₀` included) is correct on every tree | `Bockenhauer2023Inports_thm2_at_model` (`QuestionT … (atMost 3)`), `OnceTrees.four_le_palette` | PROVED |
| its proof: every such algorithm fails on the path of seven nodes started at an end | `OnceTrees.fails_on_pathSeven`, `Bockenhauer2023Inports_thm2_pathSeven_at_model` | PROVED |
| generated row `obligation_optimal_colours_once_trees`: exactly 4 | `optimal_colours_once_trees_at_model` | PROVED |
| generated row `obligation_lb_Bockenhauer2023Inports_once_trees_0` (uniform since 29 Dec 2026) | `lb_Bockenhauer2023Inports_once_trees_0_at_model` | PROVED |
| its earlier shape per instance (`Needs … 4`) | `lb_Bockenhauer2023Inports_once_trees_0_false` | FALSE; the negation is PROVED (see below) |
| time of TreeExploration: every run that ends has exactly `2(n-1)` moves | `OnceTrees.treeExploration_runsWithin`, `OnceTrees.treeExploration_time` | PROVED; **ours**, the paper does not analyse the time; no row |
| an admitted instance, solved by TreeExploration | `OnceTrees.pathSeven` | PROVED |
| an algorithm that fails: stop at once (it solves only the one-node tree) | `OnceTrees.stopper_solves_iff` | PROVED |

**The earlier shape of the lower-bound row.**  `Needs M colours 4` is per instance: it says that an agent with
fewer than four colours fails on *every* tree.  The one-node tree refutes it, since the agent that
stops at once solves it with one colour.  This refutes the shape of the row, not Theorem 2, which says
that no such agent is correct on *all* trees.  Theorem 2 is proved here in that uniform form.

## The proofs

**Theorem 1.**  `d` is the distance from the start.  The invariant `TreeInv` of a run says:
a coloured node `v` has colour `(d v mod 3) + 1`; the parent of a visited node is coloured; a coloured
node with an uncoloured neighbour is the node of the agent or one of its ancestors; and
`t + d(pos) + 2 = 2 · #visited`.  *Termination:* the proof of Lemma 2 (p. 7) is informal here.  It
assumes that the agent returns ("Clearly … always returns", "at some point") and does not prove that a
run ends.  The last part of the invariant supplies this, with the bound `2(n-1)`.

**Theorem 2.**  The nodes are `x 0, …, x 6`, the start is `x 0`.  The paper lets the adversary force an
endless loop.  Here one adversary without memory does it: if both neighbours of the agent's node have
the same colour, it sends the agent back if the colour is `c₀`, and forward otherwise.  Then a node
two or more steps before a visited node is coloured (`Behind`), so `x 0, …, x 4` are coloured for good
once `x 6` is visited.  The return crosses `x 3 → x 2`, `x 2 → x 1` and `x 1 → x 0`
(`Crossed`), and with two colours besides `c₀` the three crossings contradict each other
(`not_crossed`).
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

namespace OnceTrees

/-! ## The model -/

/-- **The instances**: a finite tree and a start node. -/
def TreeWorld := {w : GraphWorld // w.G.IsTree}

/-- **The algorithms**: a neighbour-view agent with a finite palette that colours a node at most once
and never waits. -/
def OnceAgent := {a : BoundedViewAgent // a.agent.Once ∧ NeverStays a.agent}

end OnceTrees

open OnceTrees

/-- **The model of the variant `once-trees`** (see the module docstring). -/
noncomputable def model_once_trees : Model where
  assumptions := [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"),
    ("memory", "oblivious"), ("network", "tree"), ("ports", "none"), ("recolouring", "once"),
    ("termination", "return"), ("view", "neighbours")]
  World := TreeWorld
  Algo := OnceAgent
  goal a w := a.1.agent.ExploresReturn w.1
  Solves a w := a.1.agent.ExploresReturn w.1
  team _ := 1
  size w := w.1.n
  edges w := w.1.m
  degree w := w.1.G.maxDegree
  agents _ := 1
  colours a := a.1.palette
  bits _ _ := 0
  time a w := sSup (runLengths a.1.agent w.1)
  timeBounded a w := ∃ B, a.1.agent.RunsWithin w.1 B
  diameter w := w.1.D

theorem model_once_trees_assumptions : model_once_trees.assumptions = Claims.exploration_recolourable.assumptions_once_trees := rfl

namespace OnceTrees

/-! ## TreeExploration -/

/-- **The rule of TreeExploration** ([Bockenhauer2023Inports] Algorithm 1, p. 7); `0` is the
uncoloured state.  An uncoloured node gets the colour after the largest colour of a neighbour,
cyclically in `1, 2, 3`.  Then the agent goes to an uncoloured neighbour; if there is none, it stops at
a node of colour `1` without a neighbour of colour `3`, and otherwise goes to the previous colour. -/
def treeRule (c : Fin 4) (M : Multiset (Fin 4)) : Fin 4 × ViewAct (Fin 4) :=
  let k : Fin 4 :=
    if c ≠ 0 then c else if 3 ∈ M then 1 else if 2 ∈ M then 3 else if 1 ∈ M then 2 else 1
  if 0 ∈ M then (k, .move 0)
  else if k = 1 ∧ 3 ∉ M then (k, .stop)
  else (k, .move (if k = 1 then 3 else if k = 2 then 1 else 2))

/-- TreeExploration as a neighbour-view agent -/
def treeAgent : ViewAgent (Fin 4) := ⟨0, treeRule⟩

/-- **TreeExploration**, with four colours counting the uncoloured state. -/
def treeExploration : OnceAgent := ⟨⟨4, treeAgent⟩, by
  refine ⟨fun c M hc => ?_, fun c M => ?_⟩
  · have hc' : c ≠ 0 := hc
    show (treeRule c M).1 = c
    simp only [treeRule, hc', ne_eq, not_false_eq_true, ite_true]; split_ifs <;> rfl
  · show (treeRule c M).2 ≠ .stay
    simp only [treeRule]; split_ifs <;> simp⟩

/-- the colour `(j mod 3) + 1` of a node at depth `j` -/
def code (j : ℕ) : Fin 4 := ⟨j % 3 + 1, by omega⟩

theorem code_ne_zero (j : ℕ) : code j ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [code] at this

/-- **What TreeExploration does at a node of depth `j`** whose neighbourhood is coloured by depth. -/
theorem treeRule_spec (j : ℕ) (c : Fin 4) (M : Multiset (Fin 4)) (h1 : c ≠ 0 → c = code j)
    (h2 : 0 < j → code (j - 1) ∈ M)
    (h3 : ∀ m ∈ M, m ≠ 0 → (0 < j ∧ m = code (j - 1)) ∨ (c ≠ 0 ∧ m = code (j + 1))) :
    (treeRule c M).1 = code j ∧
      ((0 ∈ M ∧ (treeRule c M).2 = .move 0) ∨
        (0 ∉ M ∧ 0 < j ∧ (treeRule c M).2 = .move (code (j - 1))) ∨
        (0 ∉ M ∧ j = 0 ∧ (treeRule c M).2 = .stop)) := by
  have m1 := h3 1
  have m2 := h3 2
  have m3 := h3 3
  have hc : c = 0 ∨ c = code j := by
    by_cases h : c = 0
    · exact Or.inl h
    · exact Or.inr (h1 h)
  clear h1 h3
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have e0 : code 0 = 1 := rfl
    have e1 : code (0 + 1) = 2 := rfl
    rw [e1] at m1 m2 m3
    rw [e0] at hc ⊢
    have n3 : (3 : Fin 4) ∉ M := fun h => by have := m3 h (by decide); simp at this
    have n1 : (1 : Fin 4) ∉ M := fun h => by have := m1 h (by decide); simp at this
    by_cases h0 : (0 : Fin 4) ∈ M <;> rcases hc with hc | hc
    · have n2 : (2 : Fin 4) ∉ M := fun h => by have := m2 h (by decide); simp [hc] at this
      simp [treeRule, h0, hc, n1, n2, n3]
    · simp [treeRule, h0, hc]
    · have n2 : (2 : Fin 4) ∉ M := fun h => by have := m2 h (by decide); simp [hc] at this
      simp [treeRule, h0, hc, n1, n2, n3]
    · simp [treeRule, h0, hc, n3]
  · have hp := h2 hj
    clear h2
    have key : (code j = 1 ∧ code (j - 1) = 3 ∧ code (j + 1) = 2) ∨
        (code j = 2 ∧ code (j - 1) = 1 ∧ code (j + 1) = 3) ∨
        (code j = 3 ∧ code (j - 1) = 2 ∧ code (j + 1) = 1) := by
      have h3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases h3 with h | h | h
      · exact Or.inl ⟨Fin.ext (show j % 3 + 1 = 1 by omega),
          Fin.ext (show (j - 1) % 3 + 1 = 3 by omega), Fin.ext (show (j + 1) % 3 + 1 = 2 by omega)⟩
      · exact Or.inr (Or.inl ⟨Fin.ext (show j % 3 + 1 = 2 by omega),
          Fin.ext (show (j - 1) % 3 + 1 = 1 by omega), Fin.ext (show (j + 1) % 3 + 1 = 3 by omega)⟩)
      · exact Or.inr (Or.inr ⟨Fin.ext (show j % 3 + 1 = 3 by omega),
          Fin.ext (show (j - 1) % 3 + 1 = 2 by omega), Fin.ext (show (j + 1) % 3 + 1 = 1 by omega)⟩)
    have hj' : j ≠ 0 := by omega
    rcases key with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> rw [b, d] at m1 m2 m3 <;>
      rw [b] at hp <;> rw [a] at hc <;> rw [a, b] <;> rcases hc with hc | hc <;>
      subst hc <;> by_cases h0 : (0 : Fin 4) ∈ M <;>
      simp at m1 m2 m3 <;> simp [treeRule, *]

/-! ## Trees, by the distance from the start -/

/-- In a tree a node has at most one neighbour one step closer to `r`. -/
private theorem parent_unique {V : Type*} {G : SimpleGraph V} (ht : G.IsTree) {r v x y : V}
    (hx : G.Adj x v) (hy : G.Adj y v) (hdx : G.dist r v = G.dist r x + 1)
    (hdy : G.dist r v = G.dist r y + 1) : x = y := by
  classical
  have key : ∀ z, G.Adj z v → G.dist r v = G.dist r z + 1 →
      ∃ (p : G.Walk r z) (h : G.Adj z v), (p.concat h).IsPath := by
    intro z hz hd
    obtain ⟨p, hp, hl⟩ := ht.connected.exists_path_of_dist r z
    refine ⟨p, hz, hp.concat (fun h => ?_) hz⟩
    have h1 := SimpleGraph.dist_le (p.takeUntil v h)
    have h2 := p.length_takeUntil_le_length h
    omega
  obtain ⟨p, hp, hpp⟩ := key x hx hdx
  obtain ⟨q, hq, hqp⟩ := key y hy hdy
  have he := congrArg Subtype.val ((ht.isAcyclic.subsingleton_path r v).elim ⟨_, hpp⟩ ⟨_, hqp⟩)
  exact (SimpleGraph.Walk.concat_inj he).1

/-- the distance from the start -/
noncomputable def depth (w : GraphWorld) (v : Fin w.n) : ℕ := w.G.dist w.start v

/-- `u` is the parent of `v` -/
def Par (w : GraphWorld) (u v : Fin w.n) : Prop := w.G.Adj u v ∧ depth w v = depth w u + 1

/-- `u` is `v` or an ancestor of `v` -/
def Anc (w : GraphWorld) : Fin w.n → Fin w.n → Prop := Relation.ReflTransGen (Par w)

theorem depth_start (w : GraphWorld) : depth w w.start = 0 := SimpleGraph.dist_self

theorem depth_eq_zero {w : GraphWorld} {v : Fin w.n} (h : depth w v = 0) : v = w.start :=
  ((w.conn.dist_eq_zero_iff).1 h).symm

theorem par_or_par (w : TreeWorld) {u v : Fin w.1.n} (h : w.1.G.Adj u v) :
    Par w.1 u v ∨ Par w.1 v u := by
  rcases w.2.dist_eq_dist_add_one_of_adj w.1.start h with h' | h'
  · exact Or.inr ⟨h.symm, h'⟩
  · exact Or.inl ⟨h, h'⟩

/-- A node other than the start has a parent. -/
theorem exists_par (w : GraphWorld) {v : Fin w.n} (h : 0 < depth w v) : ∃ u, Par w u v := by
  obtain ⟨p, hp⟩ := w.conn.exists_walk_length_eq_dist w.start v
  have hnn : ¬ p.Nil := fun hn => by
    have := SimpleGraph.Walk.length_eq_zero_iff.2 hn
    unfold depth at h; omega
  have hadj := p.adj_penultimate hnn
  refine ⟨p.penultimate, hadj, ?_⟩
  have h1 := SimpleGraph.dist_le p.dropLast
  have h2 : p.dropLast.length + 1 = p.length := by
    rw [SimpleGraph.Walk.length_dropLast_add_one hnn]
  have h3 : w.G.dist w.start v ≤ w.G.dist w.start p.penultimate + w.G.dist p.penultimate v :=
    w.conn.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj] at h3
  unfold depth; omega

/-- A proper ancestor of `v` is an ancestor of the parent of `v`. -/
theorem Anc.of_par (w : TreeWorld) {a u v : Fin w.1.n} (h : Anc w.1 a v) (hne : a ≠ v)
    (hu : Par w.1 u v) : Anc w.1 a u := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨p, hp, hpv⟩
  · exact (hne h.symm).elim
  · rwa [parent_unique w.2 hu.1 hpv.1 hu.2 hpv.2]

/-- The start has no proper ancestor. -/
theorem Anc.eq_start {w : GraphWorld} {a : Fin w.n} (h : Anc w a w.start) : a = w.start := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨p, _, hp⟩
  · exact h.symm
  · have := hp.2; rw [depth_start] at this; omega

/-! ## Theorem 1: TreeExploration is correct on trees -/

/-- the visited nodes: the coloured ones and the node of the agent -/
def visited {w : GraphWorld} (c : ViewAgent.Conf (Fin 4) w) : Finset (Fin w.n) :=
  Finset.univ.filter fun v => c.col v ≠ 0 ∨ v = c.pos

theorem mem_visited {w : GraphWorld} {c : ViewAgent.Conf (Fin 4) w} {v : Fin w.n} :
    v ∈ visited c ↔ c.col v ≠ 0 ∨ v = c.pos := by simp [visited]

/-- **The invariant of TreeExploration** after `t` moves. -/
structure TreeInv (w : GraphWorld) (t : ℕ) (c : ViewAgent.Conf (Fin 4) w) : Prop where
  /-- a coloured node has the colour of its depth -/
  colour : ∀ v, c.col v ≠ 0 → c.col v = code (depth w v)
  /-- the parent of a visited node is coloured -/
  parent : ∀ u v, Par w u v → (c.col v ≠ 0 ∨ v = c.pos) → c.col u ≠ 0
  /-- a coloured node with an uncoloured neighbour is the agent's node or an ancestor of it -/
  open_anc : ∀ v u, c.col v ≠ 0 → w.G.Adj v u → c.col u = 0 → Anc w v c.pos
  /-- the number of moves -/
  moves : t + depth w c.pos + 2 = 2 * (visited c).card

theorem treeInv_start (w : GraphWorld) : TreeInv w 0 (treeAgent.start w) where
  colour v h := (h rfl).elim
  parent u v h hv := by
    rcases hv with hv | hv
    · exact (hv rfl).elim
    · have h2 := h.2
      have hv' : v = w.start := hv
      rw [hv', depth_start] at h2; omega
  open_anc v u h := (h rfl).elim
  moves := by
    have : visited (treeAgent.start w) = {w.start} := by
      ext v
      rw [mem_visited, Finset.mem_singleton]
      exact ⟨fun h => h.resolve_left fun h => h rfl, Or.inr⟩
    rw [this, Finset.card_singleton]
    show 0 + depth w w.start + 2 = 2 * 1
    rw [depth_start]

/-- What the agent does in a configuration that satisfies the invariant. -/
theorem TreeInv.act (w : TreeWorld) {t : ℕ} {c : ViewAgent.Conf (Fin 4) w.1}
    (h : TreeInv w.1 t c) :
    (treeAgent.act c).1 = code (depth w.1 c.pos) ∧
      ((0 ∈ ViewAgent.nbrs c ∧ (treeAgent.act c).2 = .move 0) ∨
        (0 ∉ ViewAgent.nbrs c ∧ 0 < depth w.1 c.pos ∧
          (treeAgent.act c).2 = .move (code (depth w.1 c.pos - 1))) ∨
        (0 ∉ ViewAgent.nbrs c ∧ depth w.1 c.pos = 0 ∧
          (treeAgent.act c).2 = .stop)) := by
  refine treeRule_spec _ _ _ (h.colour _) (fun hd => ?_) (fun m hm hm0 => ?_)
  · obtain ⟨u, hu⟩ := exists_par w.1 hd
    refine ViewAgent.mem_nbrs.2 ⟨u, hu.1.symm, ?_⟩
    rw [h.colour u (h.parent u _ hu (Or.inr rfl)), hu.2, Nat.add_sub_cancel]
  · obtain ⟨u, hu, rfl⟩ := ViewAgent.mem_nbrs.1 hm
    rcases par_or_par w hu with hp | hp
    · exact Or.inr ⟨h.parent _ _ hp (Or.inl hm0), by rw [h.colour u hm0, hp.2]⟩
    · refine Or.inl ⟨by have := hp.2; omega, ?_⟩
      rw [h.colour u hm0, hp.2, Nat.add_sub_cancel]

/-- **The invariant is kept by every move**, whatever the adversary chooses. -/
theorem TreeInv.step (w : TreeWorld) {t : ℕ} {c c' : ViewAgent.Conf (Fin 4) w.1}
    (h : TreeInv w.1 t c) (hs : treeAgent.Step c c') : TreeInv w.1 (t + 1) c' := by
  obtain ⟨hk, hact⟩ := h.act w
  cases hs with
  | stay h' => exact (treeExploration.2.2 _ _ h').elim
  | @move e u hm hu he =>
    generalize hkk : (treeAgent.act c).1 = k at hk
    subst hk
    have hself : Function.update c.col c.pos (code (depth w.1 c.pos)) c.pos =
        code (depth w.1 c.pos) := Function.update_self _ _ _
    have hoth : ∀ v, v ≠ c.pos →
        Function.update c.col c.pos (code (depth w.1 c.pos)) v = c.col v :=
      fun v hv => Function.update_of_ne hv _ _
    have hcol : ∀ v, Function.update c.col c.pos (code (depth w.1 c.pos)) v ≠ 0 ↔
        c.col v ≠ 0 ∨ v = c.pos := by
      intro v
      by_cases hv : v = c.pos
      · subst hv; rw [hself]; exact ⟨fun _ => Or.inr rfl, fun _ => code_ne_zero _⟩
      · rw [hoth v hv]; exact ⟨Or.inl, fun h => h.resolve_right hv⟩
    -- the two kinds of move
    have hkind : (c.col u = 0 ∧ Par w.1 c.pos u) ∨
        (c.col u ≠ 0 ∧ Par w.1 u c.pos ∧ 0 ∉ ViewAgent.nbrs c) := by
      rcases hact with ⟨_, h2⟩ | ⟨h0, hd, h2⟩ | ⟨_, _, h2⟩
      · rw [h2] at hm; cases hm
        refine Or.inl ⟨he, (par_or_par w hu).resolve_right fun hp => ?_⟩
        exact h.parent _ _ hp (Or.inr rfl) he
      · rw [h2] at hm; cases hm
        have hne : c.col u ≠ 0 := by rw [he]; exact code_ne_zero _
        refine Or.inr ⟨hne, (par_or_par w hu).resolve_left fun hp => ?_, h0⟩
        have h3 := h.colour u hne
        rw [he, hp.2] at h3
        have := congrArg Fin.val h3
        simp only [code] at this
        omega
      · rw [h2] at hm; cases hm
    refine ⟨fun v hv => ?_, fun a v hp hv => ?_, fun v x hv hx hx0 => ?_, ?_⟩
    · by_cases hvp : v = c.pos
      · subst hvp; exact hself
      · have hv' := (hoth v hvp ▸ hv : c.col v ≠ 0)
        exact (hoth v hvp).trans (h.colour v hv')
    · refine (hcol a).2 ?_
      rcases hv with hv | hv
      · exact Or.inl (h.parent _ _ hp ((hcol v).1 hv))
      · have hv' : v = u := hv
        subst hv'
        rcases hkind with ⟨_, h2⟩ | ⟨h1, _, _⟩
        · exact Or.inr (parent_unique w.2 hp.1 h2.1 hp.2 h2.2)
        · exact Or.inl (h.parent _ _ hp (Or.inl h1))
    · show Anc w.1 v u
      have hx' : c.col x = 0 := by
        by_contra hne; exact (hcol x).2 (Or.inl hne) hx0
      have hv' := (hcol v).1 hv
      rcases hkind with ⟨_, h2⟩ | ⟨_, h2, h0⟩
      · by_cases hvp : v = c.pos
        · subst hvp; exact Relation.ReflTransGen.single h2
        · exact (h.open_anc v x (hv'.resolve_right hvp) hx hx').tail h2
      · have hvp : v ≠ c.pos := by
          rintro rfl; exact h0 (ViewAgent.mem_nbrs.2 ⟨x, hx, hx'⟩)
        exact (h.open_anc v x (hv'.resolve_right hvp) hx hx').of_par w hvp h2
    · have hmv := h.moves
      show t + 1 + depth w.1 u + 2 = _
      rcases hkind with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
      · have hnot : u ∉ visited c := by
          rw [mem_visited]; rintro (h | h)
          · exact h h1
          · exact hu.ne h.symm
        have : visited (⟨u, Function.update c.col c.pos (code (depth w.1 c.pos))⟩ :
            ViewAgent.Conf (Fin 4) w.1) = insert u (visited c) := by
          ext v
          rw [mem_visited, Finset.mem_insert, mem_visited, ← hcol v]
          exact or_comm
        rw [this, Finset.card_insert_of_notMem hnot]
        have := h2.2
        omega
      · have : visited (⟨u, Function.update c.col c.pos (code (depth w.1 c.pos))⟩ :
            ViewAgent.Conf (Fin 4) w.1) = visited c := by
          ext v
          rw [mem_visited, mem_visited, ← hcol v]
          refine ⟨fun h => h.elim id fun hv => ?_, Or.inl⟩
          have hv' : v = u := hv
          rw [hv']; exact (hcol u).2 (Or.inl h1)
        rw [this]
        have := h2.2
        omega

theorem treeInv_run (w : TreeWorld) {ρ : ℕ → ViewAgent.Conf (Fin 4) w.1} {T : ℕ}
    (hρ : treeAgent.IsRun w.1 ρ T) : ∀ t ≤ T, TreeInv w.1 t (ρ t) := by
  intro t
  induction t with
  | zero => intro _; rw [hρ.1]; exact treeInv_start w.1
  | succ t ih => intro ht; exact (ih (by omega)).step w (hρ.2 t (by omega))

/-- **The end of a run of TreeExploration**: the agent stops, at the start, and every node is
visited. -/
theorem TreeInv.at_end (w : TreeWorld) {t : ℕ} {c : ViewAgent.Conf (Fin 4) w.1}
    (h : TreeInv w.1 t c) (hend : ¬ ∃ c', treeAgent.Step c c') :
    treeAgent.Stops c ∧ c.pos = w.1.start ∧ ∀ v, v ∈ visited c := by
  obtain ⟨_, ⟨h0, h2⟩ | ⟨_, hd, h2⟩ | ⟨h0, hd, h2⟩⟩ := h.act w
  · obtain ⟨u, hu, hcu⟩ := ViewAgent.mem_nbrs.1 h0
    exact (hend ⟨_, .move h2 hu hcu⟩).elim
  · obtain ⟨u, hu⟩ := exists_par w.1 hd
    refine (hend ⟨_, .move h2 hu.1.symm ?_⟩).elim
    rw [h.colour u (h.parent u _ hu (Or.inr rfl)), hu.2, Nat.add_sub_cancel]
  · have hpos := depth_eq_zero hd
    refine ⟨h2, hpos, fun v => ?_⟩
    have hclosed : ∀ x y, w.1.G.Adj x y → x ∈ visited c → y ∈ visited c := by
      intro x y hxy hx
      rw [mem_visited] at hx ⊢
      left
      intro hy
      have hxpos : x = c.pos := by
        rcases hx with hx | hx
        · have ha := h.open_anc x y hx hxy hy
          rw [hpos] at ha ⊢
          exact ha.eq_start
        · exact hx
      subst hxpos
      exact h0 (ViewAgent.mem_nbrs.2 ⟨y, hxy, hy⟩)
    have hw : ∀ {x y : Fin w.1.n}, w.1.G.Walk x y → x ∈ visited c → y ∈ visited c := by
      intro x y p
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun hx => ih (hclosed _ _ hadj hx)
    obtain ⟨p⟩ := w.1.conn.preconnected c.pos v
    exact hw p (mem_visited.2 (Or.inr rfl))

/-- **Every run of TreeExploration has at most `2(n-1)` moves** (ours; the paper assumes
termination and does not analyse the time). -/
theorem treeExploration_runsWithin (w : TreeWorld) :
    treeAgent.RunsWithin w.1 (2 * (w.1.n - 1)) := by
  intro ρ T hρ
  have h := (treeInv_run w hρ T le_rfl).moves
  have h2 := Finset.card_le_univ (visited (ρ T))
  rw [Fintype.card_fin] at h2
  omega

/-- **[Bockenhauer2023Inports] Theorem 1**: TreeExploration is correct on every tree, from every
start and against every adversary. -/
theorem treeExploration_solves (w : TreeWorld) : model_once_trees.Solves treeExploration w := by
  refine ⟨(treeExploration_runsWithin w).no_infinite, fun ρ T hρ hend => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (treeInv_run w hρ T le_rfl).at_end w hend
  refine ⟨h1, h2, fun v => ?_⟩
  rcases mem_visited.1 (h3 v) with hv | hv
  · exact visited_of_coloured hρ v T le_rfl hv
  · exact ⟨T, le_rfl, hv.symm⟩

/-- A run of TreeExploration that has ended has exactly `2(n-1)` moves (ours). -/
theorem treeExploration_run_length (w : TreeWorld) {ρ : ℕ → ViewAgent.Conf (Fin 4) w.1} {T : ℕ}
    (hρ : treeAgent.IsRun w.1 ρ T)
    (hend : ¬ ∃ c, treeAgent.Step (ρ T) c) : T = 2 * (w.1.n - 1) := by
  have hi := treeInv_run w hρ T le_rfl
  obtain ⟨-, h2, h3⟩ := hi.at_end w hend
  have h := hi.moves
  rw [h2, depth_start, Finset.eq_univ_iff_forall.2 h3, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- **The time of TreeExploration is exactly `2(n-1)` moves** (ours; no row of the survey). -/
theorem treeExploration_time (w : TreeWorld) :
    model_once_trees.time treeExploration w = 2 * (w.1.n - 1) := by
  have hle : ∀ T ∈ runLengths treeAgent w.1, T ≤ 2 * (w.1.n - 1) :=
    fun T ⟨ρ, hρ⟩ => treeExploration_runsWithin w ρ T hρ
  rcases treeAgent.exists_maximal w.1 with h | ⟨ρ, T, hρ, hend⟩
  · exact ((treeExploration_runsWithin w).no_infinite h).elim
  · have hT := treeExploration_run_length w hρ hend
    refine le_antisymm (csSup_le ⟨T, ρ, hρ⟩ hle) ?_
    exact hT ▸ le_csSup ⟨_, hle⟩ ⟨ρ, hρ⟩

/-! ## Theorem 2: an adversary that keeps an invariant -/

/-- **`x 0, …, x 6` is the path on seven nodes, started at the end `x 0`.** -/
structure IsPathSeven (w : GraphWorld) (x : ℕ → Fin w.n) : Prop where
  /-- two nodes are adjacent when their numbers differ by one -/
  adj : ∀ i j, i < 7 → j < 7 → (w.G.Adj (x i) (x j) ↔ i + 1 = j ∨ j + 1 = i)
  /-- the nodes are distinct -/
  inj : ∀ i j, i < 7 → j < 7 → x i = x j → i = j
  /-- there are no others -/
  surj : ∀ v, ∃ i < 7, v = x i
  /-- the start -/
  start : w.start = x 0

section Path

variable {C : Type} {a : ViewAgent C} {w : GraphWorld} {x : ℕ → Fin w.n}

/-- a node two or more steps before a visited node is coloured -/
def Behind (a : ViewAgent C) (x : ℕ → Fin w.n) (c : ViewAgent.Conf C w) : Prop :=
  ∀ i j, i + 2 ≤ j → j < 7 → (c.col (x j) ≠ a.init ∨ c.pos = x j) → c.col (x i) ≠ a.init

/-- **The agent can be led from `x (m+1)` back to `x m`**: the two neighbours of `x (m+1)` have
different colours, and the rule asks for the colour of `x m`. -/
def Crossed (a : ViewAgent C) (x : ℕ → Fin w.n) (g : Fin w.n → C) (m : ℕ) : Prop :=
  g (x m) ≠ g (x (m + 2)) ∧
    (a.rule (g (x (m + 1))) {g (x m), g (x (m + 2))}).2 = .move (g (x m))

/-- the invariant of the adversary: `Behind`, and once `x 6` is visited, `x 0, …, x 4` are coloured
and the agent has crossed every edge between its node and `x 3` on its way back -/
def PathInv (a : ViewAgent C) (x : ℕ → Fin w.n) (c : ViewAgent.Conf C w)
    (H : Set (Fin w.n)) : Prop :=
  Behind a x c ∧ (x 6 ∈ H → (∀ i ≤ 4, c.col (x i) ≠ a.init) ∧
    ∀ m < 3, ∀ i ≤ m, c.pos = x i → Crossed a x c.col m)

/-- the neighbours of an inner node -/
theorem nbrs_inner (hx : IsPathSeven w x) {c : ViewAgent.Conf C w} {m : ℕ} (hm : m + 2 < 7)
    (hc : c.pos = x (m + 1)) : ViewAgent.nbrs c = {c.col (x m), c.col (x (m + 2))} := by
  classical
  have hne : x m ≠ x (m + 2) := fun h => by
    have := hx.inj _ _ (by omega) hm h; omega
  have : w.G.neighborFinset c.pos = {x m, x (m + 2)} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, hc]
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := hx.surj v
      rcases (hx.adj _ _ (by omega) hi).1 h with h | h
      · right; rw [← h]
      · left; rw [show i = m by omega]
    · rintro (rfl | rfl)
      · exact (hx.adj _ _ (by omega) (by omega)).2 (Or.inr rfl)
      · exact (hx.adj _ _ (by omega) (by omega)).2 (Or.inl rfl)
  unfold ViewAgent.nbrs
  rw [this, Finset.insert_val_of_notMem (by simpa using hne)]
  simp

/-- **The adversary**: between two neighbours of the same colour it takes the one closer to the
start if the colour is the initial one, and the other one otherwise. -/
theorem exists_choice (hx : IsPathSeven w x) (hstay : NeverStays a) {c : ViewAgent.Conf C w}
    (h : ∃ c', a.Step c c') : ∃ u, w.G.Adj c.pos u ∧ (a.act c).2 = .move (c.col u) ∧
      ∀ m, m + 2 < 7 → c.pos = x (m + 1) → c.col (x m) = c.col (x (m + 2)) →
        (c.col (x m) = a.init → u = x m) ∧ (c.col (x m) ≠ a.init → u = x (m + 2)) := by
  classical
  obtain ⟨c', hc'⟩ := h
  cases hc' with
  | stay h => exact (hstay _ _ h).elim
  | @move d u hd hu hud =>
    subst hud
    by_cases hm : ∃ m, m + 2 < 7 ∧ c.pos = x (m + 1) ∧ c.col (x m) = c.col (x (m + 2))
    · obtain ⟨m, hm, hp, he⟩ := hm
      have hadj1 : w.G.Adj c.pos (x m) := by
        rw [hp]; exact (hx.adj _ _ (by omega) (by omega)).2 (Or.inr rfl)
      have hadj2 : w.G.Adj c.pos (x (m + 2)) := by
        rw [hp]; exact (hx.adj _ _ (by omega) (by omega)).2 (Or.inl rfl)
      have hcu : c.col u = c.col (x m) := by
        obtain ⟨i, hi, rfl⟩ := hx.surj u
        rw [hp] at hu
        rcases (hx.adj _ _ (by omega) hi).1 hu with h | h
        · rw [← h]; exact he.symm
        · rw [show i = m by omega]
      have huniq : ∀ m', m' + 2 < 7 → c.pos = x (m' + 1) → m' = m := fun m' h1 h2 => by
        have := hx.inj _ _ (by omega) (by omega) (h2.symm.trans hp); omega
      by_cases hi : c.col (x m) = a.init
      · refine ⟨x m, hadj1, by rw [hd, hcu], fun m' h1 h2 _ => ?_⟩
        obtain rfl := huniq m' h1 h2
        exact ⟨fun _ => rfl, fun h => (h hi).elim⟩
      · refine ⟨x (m + 2), hadj2, by rw [hd, hcu, he], fun m' h1 h2 _ => ?_⟩
        obtain rfl := huniq m' h1 h2
        exact ⟨fun h => (hi h).elim, fun _ => rfl⟩
    · exact ⟨u, hu, hd, fun m h1 h2 h3 => (hm ⟨m, h1, h2, h3⟩).elim⟩

theorem Crossed.congr {g g' : Fin w.n → C} {m : ℕ} (h : Crossed a x g m)
    (h0 : g' (x m) = g (x m)) (h1 : g' (x (m + 1)) = g (x (m + 1)))
    (h2 : g' (x (m + 2)) = g (x (m + 2))) : Crossed a x g' m := by
  unfold Crossed; rw [h0, h1, h2]; exact h

/-- **The adversary keeps its invariant.** -/
theorem PathInv.step (hx : IsPathSeven w x) (honce : a.Once) (hstay : NeverStays a)
    {c : ViewAgent.Conf C w} {H : Set (Fin w.n)} (h : PathInv a x c H) (hs : ∃ c', a.Step c c') :
    ∃ c', a.Step c c' ∧ PathInv a x c' (insert c'.pos H) := by
  obtain ⟨u, hu, hact, hch⟩ := exists_choice hx hstay hs
  obtain ⟨hB, hF⟩ := h
  have hstep : a.Step c ⟨u, Function.update c.col c.pos (a.act c).1⟩ := .move hact hu rfl
  refine ⟨_, hstep, ?_⟩
  have hkeep : ∀ v, c.col v ≠ a.init →
      Function.update c.col c.pos (a.act c).1 v = c.col v := fun v hv => honce.step_col hstep hv
  have hoth : ∀ v, v ≠ c.pos → Function.update c.col c.pos (a.act c).1 v = c.col v :=
    fun v hv => Function.update_of_ne hv _ _
  generalize hg : Function.update c.col c.pos (a.act c).1 = g at hstep hkeep hoth
  obtain ⟨p, hp7, hp⟩ := hx.surj c.pos
  obtain ⟨q, hq7, rfl⟩ := hx.surj u
  have hpq : p + 1 = q ∨ q + 1 = p := (hx.adj _ _ hp7 hq7).1 (hp ▸ hu)
  have hB' : Behind a x ⟨x q, g⟩ := by
    intro i j hij hj hv
    show g (x i) ≠ a.init
    have key : c.col (x i) ≠ a.init := by
      rcases hv with hv | hv
      · have hv' : g (x j) ≠ a.init := hv
        by_cases hjp : x j = c.pos
        · exact hB i j hij hj (Or.inr hjp.symm)
        · rw [hoth _ hjp] at hv'; exact hB i j hij hj (Or.inl hv')
      · obtain rfl : q = j := hx.inj _ _ hq7 hj hv
        rcases Nat.lt_or_ge p (i + 2) with hlt | hge
        · -- the move goes from `x (i+1)` to `x (i+2)`
          obtain rfl : p = i + 1 := by omega
          obtain rfl : q = i + 2 := by omega
          intro h0
          by_cases h2 : c.col (x (i + 2)) = a.init
          · have := (hch i hj hp (h0.trans h2.symm)).1 h0
            have := hx.inj _ _ hj (by omega) this
            omega
          · exact hB i (i + 2) le_rfl hj (Or.inl h2) h0
        · exact hB i p hge hp7 (Or.inr hp)
    rw [hkeep _ key]; exact key
  refine ⟨hB', fun h6 => ?_⟩
  rcases h6 with h6 | h6
  · -- the agent arrives at `x 6`
    have h6' : x q = x 6 := h6.symm
    refine ⟨fun i hi => hB' i 6 (by omega) (by omega) (Or.inr h6'), fun m hm i hi hpos => ?_⟩
    have := hx.inj _ _ (by omega) (by omega) (h6'.symm.trans hpos)
    omega
  · obtain ⟨hcol, hcr⟩ := hF h6
    have hsame : ∀ i ≤ 4, g (x i) = c.col (x i) := fun i hi => hkeep _ (hcol i hi)
    refine ⟨fun i hi => by show g (x i) ≠ _; rw [hsame i hi]; exact hcol i hi,
      fun m hm i hi hpos => ?_⟩
    obtain rfl : q = i := hx.inj _ _ hq7 (by omega) hpos
    refine Crossed.congr (g := c.col) ?_ (hsame _ (by omega)) (hsame _ (by omega))
      (hsame _ (by omega))
    rcases Nat.lt_or_ge m p with hlt | hge
    · -- the move goes from `x (m+1)` to `x m`
      obtain rfl : p = m + 1 := by omega
      obtain rfl : q = m := by omega
      refine ⟨fun he => ?_, ?_⟩
      · have := (hch q (by omega) hp he).2 (hcol q (by omega))
        have := hx.inj _ _ hq7 (by omega) this
        omega
      · have h2 := hact
        unfold ViewAgent.act at h2
        rwa [nbrs_inner hx (by omega) hp, hp] at h2
    · exact hcr m hm p hge hp

/-- **With at most two colours besides the initial one the three crossings contradict each other.** -/
theorem not_crossed {g : Fin w.n → C}
    (hC : ∀ p q r : C, p ≠ a.init → q ≠ a.init → r ≠ a.init → p = q ∨ q = r ∨ p = r)
    (hcol : ∀ i ≤ 4, g (x i) ≠ a.init) (h0 : Crossed a x g 0) (h1 : Crossed a x g 1)
    (h2 : Crossed a x g 2) : False := by
  obtain ⟨n0, r0⟩ := h0
  obtain ⟨n1, r1⟩ := h1
  obtain ⟨n2, r2⟩ := h2
  have c0 := hcol 0 (by omega)
  have c1 := hcol 1 (by omega)
  have c2 := hcol 2 (by omega)
  have c3 := hcol 3 (by omega)
  have c4 := hcol 4 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at n0 r0 n1 r1 n2 r2
  generalize g (x 0) = y0 at *
  generalize g (x 1) = y1 at *
  generalize g (x 2) = y2 at *
  generalize g (x 3) = y3 at *
  generalize g (x 4) = y4 at *
  have two : ∀ z, z ≠ a.init → z = y0 ∨ z = y2 := fun z hz => by
    rcases hC y0 z y2 c0 hz c2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr h
    · exact (n0 h).elim
  have e4 : y4 = y0 := (two y4 c4).resolve_right fun h => n2 h.symm
  subst e4
  rcases two y1 c1 with e1 | e1 <;> rcases two y3 c3 with e3 | e3 <;> subst e1 <;> subst e3
  · exact n1 rfl
  · rw [Multiset.pair_comm, r2] at r1
    exact n0 (ViewAct.move.inj r1).symm
  · rw [Multiset.pair_comm, r1] at r0
    exact n0 (ViewAct.move.inj r0).symm
  · exact n1 rfl

/-- **An agent with at most two colours besides the initial one fails on the path of seven nodes
started at an end.** -/
theorem not_exploresReturn_path (hx : IsPathSeven w x) (honce : a.Once) (hstay : NeverStays a)
    (hC : ∀ p q r : C, p ≠ a.init → q ≠ a.init → r ≠ a.init → p = q ∨ q = r ∨ p = r) :
    ¬ a.ExploresReturn w := by
  intro h
  have h0 : PathInv a x (a.start w) {w.start} := by
    refine ⟨fun i j hij hj hv => ?_, fun h6 => ?_⟩
    · rcases hv with hv | hv
      · exact (hv rfl).elim
      · have := hx.inj _ _ (by omega) hj (hx.start.symm.trans hv); omega
    · have h6' : x 6 = w.start := h6
      have := hx.inj _ _ (by omega) (by omega) (h6'.trans hx.start); omega
  obtain ⟨c, ⟨-, hF⟩, hpos⟩ := exists_end (PathInv a x) h0
    (fun c H hc hs => hc.step hx honce hstay hs) h
  obtain ⟨hcol, hcr⟩ := hF (Set.mem_univ _)
  rw [hx.start] at hpos
  exact not_crossed hC hcol (hcr 0 (by omega) 0 le_rfl hpos) (hcr 1 (by omega) 0 (by omega) hpos)
    (hcr 2 (by omega) 0 (by omega) hpos)

end Path

/-- the tree is the path on seven nodes, and the start is an end of it -/
def IsPathSevenEnd (w : TreeWorld) : Prop :=
  ∃ e : w.1.G ≃g SimpleGraph.pathGraph 7, e w.1.start = 0

theorem IsPathSevenEnd.isPathSeven {w : TreeWorld} (h : IsPathSevenEnd w) :
    ∃ x, IsPathSeven w.1 x := by
  obtain ⟨e, he⟩ := h
  have hval : ∀ i (hi : i < 7), (if h : i < 7 then e.symm ⟨i, h⟩ else w.1.start) =
      e.symm ⟨i, hi⟩ := fun i hi => dite_eq_left hi
  refine ⟨fun i => if h : i < 7 then e.symm ⟨i, h⟩ else w.1.start, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    simp only [hval i hi, hval j hj]
    rw [e.symm.map_adj_iff, SimpleGraph.pathGraph_adj]
  · intro i j hi hj hij
    simp only [hval i hi, hval j hj] at hij
    exact congrArg Fin.val (e.symm.injective hij)
  · intro v
    refine ⟨(e v).1, (e v).2, ?_⟩
    simp only [hval _ (e v).2]
    exact (e.symm_apply_apply v).symm
  · simp only [hval 0 (by omega)]
    rw [← e.symm_apply_apply w.1.start, he]
    rfl

/-- **The core of [Bockenhauer2023Inports] Theorem 2** (its proof, p. 8): every agent with fewer than
four colours, the uncoloured state included, fails on the path of seven nodes started at an end. -/
theorem fails_on_pathSeven (a : OnceAgent) (ha : a.1.palette < 4) (w : TreeWorld)
    (hw : IsPathSevenEnd w) : ¬ model_once_trees.Solves a w := by
  obtain ⟨x, hx⟩ := hw.isPathSeven
  refine not_exploresReturn_path hx a.2.1 a.2.2 fun p q r hp hq hr => ?_
  have hp' := fun h => hp (Fin.ext h)
  have hq' := fun h => hq (Fin.ext h)
  have hr' := fun h => hr (Fin.ext h)
  have := p.2
  have := q.2
  have := r.2
  have := a.1.agent.init.2
  simp only [Fin.ext_iff]
  omega

/-! ## Instances -/

/-- The path on `n + 1` nodes is a tree, via
`MobilityMatters.Survey.ExplorationRecolourable.Shared.pathGraph_isTree`. -/
theorem pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree :=
  MobilityMatters.Survey.ExplorationRecolourable.Shared.pathGraph_isTree n

/-- **An admitted instance**: the path on seven nodes started at an end. -/
noncomputable def pathSeven : TreeWorld :=
  ⟨⟨7, SimpleGraph.pathGraph 7, Classical.decRel _, SimpleGraph.pathGraph_connected 6, 0⟩,
    pathGraph_isTree 6⟩

theorem pathSeven_isPathSevenEnd : IsPathSevenEnd pathSeven := ⟨SimpleGraph.Iso.refl, rfl⟩

/-- the tree with one node -/
def oneNode : TreeWorld :=
  ⟨⟨1, ⊥, fun _ _ => .isFalse id, (SimpleGraph.IsTree.of_subsingleton).connected, 0⟩,
    SimpleGraph.IsTree.of_subsingleton⟩

/-- **An algorithm that fails**: stop at once, with one colour. -/
def stopper : OnceAgent :=
  ⟨⟨1, ⟨0, fun c _ => (c, .stop)⟩⟩, fun _ _ _ => rfl, fun _ _ => by simp⟩

/-- The agent that stops at once solves exactly the one-node tree. -/
theorem stopper_solves_iff (w : TreeWorld) : model_once_trees.Solves stopper w ↔ w.1.n = 1 := by
  have hno : ∀ c : ViewAgent.Conf (Fin 1) w.1, ¬ ∃ c', stopper.1.agent.Step c c' :=
    fun c => (ViewAgent.no_step_iff _ c).2 (Or.inl rfl)
  constructor
  · rintro ⟨-, h⟩
    have h2 := (h (fun _ => stopper.1.agent.start w.1) 0 ⟨rfl, fun t ht => by omega⟩ (hno _)).2.2
    have hsub : Subsingleton (Fin w.1.n) := ⟨fun u v => by
      obtain ⟨_, _, hu⟩ := h2 u
      obtain ⟨_, _, hv⟩ := h2 v
      exact hu.symm.trans hv⟩
    have h3 := Fintype.card_le_one_iff_subsingleton.2 hsub
    rw [Fintype.card_fin] at h3
    have := w.1.start.pos
    omega
  · intro hn
    have : Subsingleton (Fin w.1.n) := by rw [hn]; infer_instance
    refine ⟨?_, fun ρ T _ _ => ⟨rfl, Subsingleton.elim _ _, fun v => ⟨0, Nat.zero_le _,
      Subsingleton.elim _ _⟩⟩⟩
    rintro ⟨ρ, hρ⟩
    exact hno _ ⟨_, (hρ 1).2 0 Nat.one_pos⟩

/-- **[Bockenhauer2023Inports] Theorem 2**: an agent that is correct on every tree has at least four
colours, the uncoloured state included. -/
theorem four_le_palette (a : OnceAgent) (h : ∀ w, model_once_trees.Solves a w) :
    4 ≤ a.1.palette := by
  by_contra hlt
  exact fails_on_pathSeven a (by omega) pathSeven pathSeven_isPathSevenEnd (h _)

end OnceTrees

/-! ## The rows -/

/-- **Row `obligation_Bockenhauer2023Inports_once_trees_0`** ([Bockenhauer2023Inports] Theorem 1):
TreeExploration, four colours, no memory. -/
theorem Bockenhauer2023Inports_once_trees_0_at_model :
    Claims.exploration_recolourable.obligation_Bockenhauer2023Inports_once_trees_0
      model_once_trees model_once_trees_assumptions :=
  ⟨treeExploration, 0, ⟨pathSeven, trivial, trivial⟩, fun _ _ => le_refl 4, fun _ _ => rfl, trivial,
    fun w _ => treeExploration_solves w⟩

/-- **Row `obligation_optimal_memory_once_trees`**: the same algorithm, zero bits. -/
theorem optimal_memory_once_trees_at_model :
    Claims.exploration_recolourable.obligation_optimal_memory_once_trees
      model_once_trees model_once_trees_assumptions :=
  Bockenhauer2023Inports_once_trees_0_at_model

/-- **[Bockenhauer2023Inports] Theorem 2 in its uniform form**: no agent with at most three colours,
the uncoloured state included, is correct on every tree. -/
theorem Bockenhauer2023Inports_thm2_at_model :
    QuestionT model_once_trees .finite (.atMost fun _ => 3) .finite .finite := by
  rintro ⟨a, C, ⟨w, hw⟩, hc, -, -, hall⟩
  have h1 : a.1.palette ≤ 3 := hc w hw
  have h2 := four_le_palette a fun w => hall w ⟨trivial, trivial⟩
  omega

/-- **The same on the instance of the proof**: no agent with at most three colours is correct on the
paths of seven nodes started at an end. -/
theorem Bockenhauer2023Inports_thm2_pathSeven_at_model :
    QuestionOnT model_once_trees IsPathSevenEnd .finite (.atMost fun _ => 3) .finite .finite := by
  rintro ⟨a, C, ⟨w, hw⟩, hc, -, -, hall⟩
  have h1 : a.1.palette ≤ 3 := hc w hw
  exact fails_on_pathSeven a (by omega) w hw.2 (hall w hw)

/-- The class of `Bockenhauer2023Inports_thm2_pathSeven_at_model` has an instance that an algorithm of
the model solves. -/
theorem pathSevenEnd_met : QuestionOnT.Met model_once_trees IsPathSevenEnd .finite :=
  ⟨treeExploration, 0, pathSeven, ⟨trivial, trivial⟩, pathSeven_isPathSevenEnd,
    treeExploration_solves _⟩

/-- **Row `obligation_optimal_colours_once_trees`**: exactly four colours, the uncoloured state
included (Theorems 1 and 2). -/
theorem optimal_colours_once_trees_at_model :
    Claims.exploration_recolourable.obligation_optimal_colours_once_trees
      model_once_trees model_once_trees_assumptions :=
  ⟨⟨treeExploration, le_refl 4, ⟨pathSeven, trivial⟩, fun w _ => treeExploration_solves w⟩,
    fun a h => four_le_palette a fun w => h w trivial⟩

/-- **The per-instance shape that the row `obligation_lb_Bockenhauer2023Inports_once_trees_0` had until
29 Dec 2026 is false.**  It asks an
agent with fewer than four colours to fail on every tree, and the agent that stops at once solves the
one-node tree with one colour.  This refutes the per-instance shape of the row, not Theorem 2, which
is `Bockenhauer2023Inports_thm2_at_model`. -/
theorem lb_Bockenhauer2023Inports_once_trees_0_false :
    ¬ Needs model_once_trees (fun alg _ => model_once_trees.colours alg) 4 :=
  fun h => h stopper oneNode trivial (show 1 < 4 by omega) ((stopper_solves_iff oneNode).2 rfl)

/-- **Row `obligation_lb_Bockenhauer2023Inports_once_trees_0`** (uniform shape since 29 Dec 2026): Theorem 2. -/
theorem lb_Bockenhauer2023Inports_once_trees_0_at_model :
    Claims.exploration_recolourable.obligation_lb_Bockenhauer2023Inports_once_trees_0
      model_once_trees model_once_trees_assumptions :=
  Bockenhauer2023Inports_thm2_at_model

end MobilityMatters.Survey.ExplorationRecolourable
