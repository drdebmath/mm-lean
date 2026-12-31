module

public import MobilityMatters.Survey.ExplorationRecolourable.PortColourModel
public import MobilityMatters.Survey.ExplorationRecolourable.ViewAgentRuns
public import MobilityMatters.Survey.ExplorationRecolourable.Shared.DupPathgraphIstree
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.RecolourableTrees
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Recolourable nodes on trees: three colours are enough and needed (hub task #6796)

HAND-WRITTEN.  The variant `recolourable-trees` of the family `exploration-recolourable`: one agent
without memory on a tree.  It sees the colour of its node and the colours of the neighbours, no port
numbers, and may recolour its node at every visit.  It has to visit every node, return to its start and
stop.  The main source is [Hiraoka2026Block] (arXiv version).

## The model `model_recolourable_trees`

* `World = TreeWorld`: every finite tree with a start node, the one-node tree included.
* `Algo = BoundedViewAgent`: a rule from the colour of the node and the multiset of the colours of the
  neighbours to a new colour and an action: go to a colour, stay, or stop (Section 2, p. 4).  There is
  no restriction on recolouring; going back to `c₀` is allowed.
* `Solves` (= `goal`) is `ViewAgent.ExploresReturn` (p. 4): over **all** runs, that is over all choices
  of the adversary among the neighbours of the requested colour, no run is infinite, and every run that
  has ended has visited every node and has stopped at the start.  A request for an absent colour fails.
* `colours`: the size of the colour type, **the initial colour `c₀` included**, as in the paper.
* `time`: the number of rule applications of the longest run, stays included; `timeBounded`: the runs
  have a common bound.
* `bits = 0`: a `ViewAgent` has no state at all, so no memory is left out of the count.
* `team = agents = 1`; `size = n`, `edges = m`, `degree`, `diameter`: of the tree.

**Deviations.**
* The final stop is not counted as a step; the paper counts it (one more).
* Algorithm 1 omits the outputs for observations that never occur (p. 5: they "may be assigned
  arbitrarily").  Here they are a stop.
* Theorem 3 also says that the same algorithm explores every simple cycle.  Cycles are not instances of
  this variant (network = tree): that half is NOT FORMALISED.

## Rows and theorems

| Source | Lean name | Status |
|---|---|---|
| [Hiraoka2026Block] Thm 3, p. 5 (Algorithm 1, ATC3, p. 6), tree half: ATC3 explores every tree with three colours | `RecolourableTrees.atc3_explores` | PROVED |
| the same, `O(n)` moves: at most `4(n-1)` steps | `RecolourableTrees.atc3_runsWithin` | PROVED; the constant is **ours**, no row |
| the same, cycle half | none | NOT FORMALISED (outside the variant) |
| generated row `obligation_Hiraoka2026Block_recolourable_trees_0` | `Hiraoka2026Block_recolourable_trees_0_at_model` | PROVED |
| generated row `obligation_optimal_memory_recolourable_trees` | `optimal_memory_recolourable_trees_at_model` | PROVED (same statement) |
| [Hiraoka2026Block] Lemma 4, p. 6: the path `P₃` cannot be explored with at most two colours | `RecolourableTrees.fails_on_pathThree`, `Hiraoka2026Block_lemma4_at_model` (`QuestionOnT` on `P₃`, any start) | PROVED |
| hence no agent with at most two colours is correct on every tree | `Hiraoka2026Block_lemma4_uniform_at_model` (`QuestionT … (atMost 2)`) | PROVED |
| generated row `obligation_lb_Hiraoka2026Block_recolourable_trees_0` (uniform since 29 Dec 2026) | `lb_Hiraoka2026Block_recolourable_trees_0_at_model` | PROVED |
| its earlier shape per instance (`Needs … 3`) | `lb_Hiraoka2026Block_recolourable_trees_0_false` | FALSE; the negation is PROVED (see below) |
| generated row `obligation_optimal_colours_recolourable_trees`: exactly 3 | `optimal_colours_recolourable_trees_at_model` | PROVED |
| [Bojko2022Dual] p. 1, a remark: time `Ω(n)`; generated row `obligation_lb_Bojko2022Dual_recolourable_trees_1` | `lb_Bojko2022Dual_recolourable_trees_1_at_model` | PROVED |
| generated row `obligation_optimal_time_recolourable_trees` | `optimal_time_recolourable_trees_at_model` | PROVED |
| an admitted instance, solved by ATC3 | `RecolourableTrees.pathThree`, `RecolourableTrees.pathThree_met` | PROVED |
| an algorithm that fails: stop at once (it solves only the one-node tree) | `RecolourableTrees.stopper_solves_iff` | PROVED |

**The earlier shape of the lower-bound row.**  `Needs M colours 3` is per instance: it says that an agent with
fewer than three colours fails on *every* tree from *every* start.  The one-node tree refutes it: the
agent that stops at once solves it with one colour.  Lemma 4 says that every such agent fails on `P₃`
from *some* start, and it is proved here in that form.

## The proofs

**Theorem 3.**  The invariant `Good` says: the proper ancestors of the agent's node `p` have colour
`ℓ₀`; the subtree of any other node is wholly initial or wholly `ℓ₁` (`Core`).  The agent is at a fresh
node (`fresh`), at a node on which it has worked (`back`), or at a child that it probes to find out
which neighbour is its parent (`probe`).  In each case the number of steps plus the depth is at most four
times the number of coloured nodes, less a constant, which gives termination and the bound.

**Lemma 4.**  The paper distinguishes the cases by hand.  Here the kernel evaluates a search over all
two-colour rules on the observations of `P₃`, stays included (`search`, by `decide +kernel`), and
`search_sound` is the proof that the search is right.  It uses the starts at an end and at the middle.
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

namespace RecolourableTrees

/-! ## The model -/

/-- **The instances**: a finite tree and a start node. -/
def TreeWorld := {w : GraphWorld // w.G.IsTree}

end RecolourableTrees

open RecolourableTrees OnceTrees

/-- **The model of the variant `recolourable-trees`** (see the module docstring). -/
noncomputable def model_recolourable_trees : Model where
  assumptions := [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"),
    ("memory", "oblivious"), ("network", "tree"), ("ports", "none"),
    ("recolouring", "unrestricted"), ("termination", "return"), ("view", "neighbours")]
  World := TreeWorld
  Algo := BoundedViewAgent
  goal a w := a.agent.ExploresReturn w.1
  Solves a w := a.agent.ExploresReturn w.1
  team _ := 1
  size w := w.1.n
  edges w := w.1.m
  degree w := w.1.G.maxDegree
  agents _ := 1
  colours a := a.palette
  bits _ _ := 0
  time a w := sSup (runLengths a.agent w.1)
  timeBounded a w := ∃ B, a.agent.RunsWithin w.1 B
  diameter w := w.1.D

theorem model_recolourable_trees_assumptions : model_recolourable_trees.assumptions = Claims.exploration_recolourable.assumptions_recolourable_trees := rfl

namespace RecolourableTrees

/-! ## ATC3 -/

/-- **The rule of ATC3** ([Hiraoka2026Block] Algorithm 1, p. 6): `0` is the initial colour, `1 = ℓ₀`,
`2 = ℓ₁`; the outputs that the paper omits are a stop. -/
def atcRule (c : Fin 3) (M : Multiset (Fin 3)) : Fin 3 × ViewAct (Fin 3) :=
  if c = 0 then
    if 0 ∉ M ∧ 1 ∉ M ∧ 2 ∉ M then (2, .stop)          -- D1
    else if 0 ∈ M ∧ 1 ∉ M ∧ 2 ∉ M then (1, .move 0)   -- D2
    else if 0 ∈ M ∧ 1 ∈ M then (2, .move 0)           -- D3
    else if 0 ∈ M ∧ 2 ∈ M then (0, .move 2)           -- D4
    else if 2 ∈ M then (2, .move 2)                   -- D5
    else (2, .move 1)                                 -- D6
  else if c = 1 then
    if 0 ∈ M ∧ 2 ∈ M then (1, .move 0)                -- D7
    else if 1 ∈ M ∧ 2 ∈ M then (2, .move 1)           -- D8
    else (2, .stop)                                   -- D9
  else
    if 0 ∈ M ∧ 1 ∈ M then (1, .move 0)                -- D10
    else if 1 ∈ M ∧ 2 ∈ M then (2, .move 1)           -- D11
    else (2, .stop)

/-- ATC3 as a neighbour-view agent -/
def atcAgent : ViewAgent (Fin 3) := ⟨0, atcRule⟩

/-- **ATC3**, with three colours counting the initial one. -/
def atc3 : BoundedViewAgent := ⟨3, atcAgent⟩

/-- The path on `n + 1` nodes is a tree, via
`MobilityMatters.Survey.ExplorationRecolourable.Shared.pathGraph_isTree`. -/
theorem pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree :=
  MobilityMatters.Survey.ExplorationRecolourable.Shared.pathGraph_isTree n


/-- the path on `N + 1` nodes, started at an end -/
noncomputable def pathWorld (N : ℕ) : TreeWorld :=
  ⟨⟨N + 1, SimpleGraph.pathGraph (N + 1), Classical.decRel _, SimpleGraph.pathGraph_connected N, 0⟩,
    pathGraph_isTree N⟩

/-- the path on three nodes, any start -/
def IsPathThree (w : TreeWorld) : Prop := Nonempty (w.1.G ≃g SimpleGraph.pathGraph 3)

/-! ## Trees, by the distance from the start

Copies of the lemmas of `OnceTrees.lean`, a row file, which must not be imported; to be merged. -/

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

private theorem depth_start (w : GraphWorld) : depth w w.start = 0 := SimpleGraph.dist_self

private theorem depth_eq_zero {w : GraphWorld} {v : Fin w.n} (h : depth w v = 0) : v = w.start :=
  ((w.conn.dist_eq_zero_iff).1 h).symm

private theorem par_or_par (w : TreeWorld) {u v : Fin w.1.n} (h : w.1.G.Adj u v) :
    Par w.1 u v ∨ Par w.1 v u := by
  rcases w.2.dist_eq_dist_add_one_of_adj w.1.start h with h' | h'
  · exact Or.inr ⟨h.symm, h'⟩
  · exact Or.inl ⟨h, h'⟩

/-- A node other than the start has a parent. -/
private theorem exists_par (w : GraphWorld) {v : Fin w.n} (h : 0 < depth w v) : ∃ u, Par w u v := by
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
private theorem Anc.of_par (w : TreeWorld) {a u v : Fin w.1.n} (h : Anc w.1 a v) (hne : a ≠ v)
    (hu : Par w.1 u v) : Anc w.1 a u := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨p, hp, hpv⟩
  · exact (hne h.symm).elim
  · rwa [parent_unique w.2 hu.1 hpv.1 hu.2 hpv.2]

/-- The start has no proper ancestor. -/
private theorem Anc.eq_start {w : GraphWorld} {a : Fin w.n} (h : Anc w a w.start) : a = w.start := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨p, _, hp⟩
  · exact h.symm
  · have := hp.2; rw [depth_start] at this; omega

/-! ## Theorem 3 on trees: ATC3 is correct -/

theorem Par.not_anc {w : GraphWorld} {p u : Fin w.n} (h : Par w p u) : ¬ Anc w u p := by
  have key : ∀ {a b}, Anc w a b → depth w a ≤ depth w b := fun h => by
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => have := h.2; omega
  intro ha
  have := key ha
  have := h.2
  omega

/-- **The colours off the agent's node.**  The proper ancestors of `p` have colour `ℓ₀ = 1`; a node
that is neither `p` nor an ancestor of `p` has another colour, and its children have the same one, so
its subtree is wholly fresh (`0`) or wholly finished (`2`). -/
structure Core (w : GraphWorld) (p : Fin w.n) (col : Fin w.n → Fin 3) : Prop where
  /-- the proper ancestors -/
  anc : ∀ v, v ≠ p → Anc w v p → col v = 1
  /-- the other nodes -/
  off : ∀ v, ¬ Anc w v p → col v ≠ 1 ∧ ∀ u, Par w v u → col u = col v

section Core

variable {w : TreeWorld} {p q x : Fin w.1.n} {col : Fin w.1.n → Fin 3}

/-- the core does not speak of the colour of `p` -/
theorem Core.congr {col' : Fin w.1.n → Fin 3} (h : Core w.1 p col) (hc : ∀ v, v ≠ p → col' v = col v) :
    Core w.1 p col' where
  anc v hv ha := by rw [hc v hv]; exact h.anc v hv ha
  off v hv := by
    have hvp : v ≠ p := fun e => hv (e ▸ Relation.ReflTransGen.refl)
    rw [hc v hvp]
    refine ⟨(h.off v hv).1, fun u hu => ?_⟩
    have hup : u ≠ p := fun e => hv (Relation.ReflTransGen.single (e ▸ hu))
    rw [hc u hup]; exact (h.off v hv).2 u hu

/-- the children of `p` do not have colour `1` -/
theorem Core.child_ne (h : Core w.1 p col) (hx : Par w.1 p x) : col x ≠ 1 := (h.off x hx.not_anc).1

/-- the agent goes down from a node that it leaves with colour `1` -/
theorem Core.down (h : Core w.1 p col) (hp : col p = 1) (hx : Par w.1 p x) : Core w.1 x col where
  anc v hv ha := by
    have := ha.of_par w hv hx
    by_cases hvp : v = p
    · rw [hvp]; exact hp
    · exact h.anc v hvp this
  off v hv := h.off v fun ha => hv (ha.tail hx)

/-- the agent goes up from a finished node -/
theorem Core.up (h : Core w.1 p col) (hq : Par w.1 q p) (hp : col p = 2)
    (hch : ∀ u, Par w.1 p u → col u = 2) : Core w.1 q col where
  anc v hv ha := h.anc v (fun e => hq.not_anc (e ▸ ha)) (ha.tail hq)
  off v hv := by
    by_cases hvp : v = p
    · subst hvp; rw [hp]; exact ⟨by decide, hch⟩
    · exact h.off v fun ha => hv (ha.of_par w hvp hq)

end Core

/-- the number of coloured nodes -/
def coloured {n : ℕ} (col : Fin n → Fin 3) : ℕ := (Finset.univ.filter fun v => col v ≠ 0).card

theorem coloured_mono {n : ℕ} {col col' : Fin n → Fin 3} (h : ∀ v, col v ≠ 0 → col' v ≠ 0) :
    coloured col ≤ coloured col' :=
  Finset.card_le_card fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact h v hv

theorem coloured_update {n : ℕ} (col : Fin n → Fin 3) (p : Fin n) {k : Fin 3} (hk : k ≠ 0) :
    coloured col ≤ coloured (Function.update col p k) :=
  coloured_mono fun v hv => by
    by_cases h : v = p
    · subst h; rw [Function.update_self]; exact hk
    · rw [Function.update_of_ne h]; exact hv

theorem coloured_update_fresh {n : ℕ} {col : Fin n → Fin 3} {p : Fin n} {k : Fin 3} (hk : k ≠ 0)
    (hp : col p = 0) : coloured col + 1 ≤ coloured (Function.update col p k) :=
  Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [Function.update_of_ne (fun h => hv (by rw [h, hp]))]; exact hv).2
    ⟨p, by simpa using hk, by simpa using hp⟩

theorem coloured_le {n : ℕ} (col : Fin n → Fin 3) : coloured col ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem coloured_lt {n : ℕ} {col : Fin n → Fin 3} {p : Fin n} (hp : col p = 0) : coloured col < n := by
  have := coloured_update_fresh (k := 1) (by decide) hp
  have := coloured_le (Function.update col p 1)
  omega

/-- **The invariant of ATC3** after `t` steps. -/
inductive Good (w : GraphWorld) (t : ℕ) (c : ViewAgent.Conf (Fin 3) w) : Prop
  /-- nothing has happened -/
  | init (ht : t = 0) (hc : c = atcAgent.start w)
  /-- the agent has entered a fresh subtree below a node of colour `ℓ₀` -/
  | fresh (hs : c.pos ≠ w.start) (core : Core w c.pos c.col) (hp : c.col c.pos = 0)
      (hch : ∀ u, Par w c.pos u → c.col u = 0)
      (count : t + depth w c.pos + 2 ≤ 4 * coloured c.col)
  /-- the agent is at a node on which it has worked before -/
  | back (hs : c.pos = w.start → c.col c.pos = 1) (core : Core w c.pos c.col)
      (hp : c.col c.pos ≠ 0)
      (hch : ∃ u, Par w c.pos u ∧ (c.col c.pos = 2 ∨ c.col u = 2))
      (count : t + depth w c.pos + 4 ≤ 4 * coloured c.col)
  /-- the agent probes a child of `v` to find out that `v` is its parent -/
  | probe (v : Fin w.n) (hv : Par w v c.pos) (hs : v ≠ w.start) (core : Core w v c.col)
      (hp : c.col v = 2) (hch : ∀ u, Par w v u → c.col u = 0)
      (count : t + depth w c.pos + 4 ≤ 4 * coloured c.col)

theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide

section Steps

variable {w : TreeWorld} {t : ℕ} {c c' : ViewAgent.Conf (Fin 3) w.1}

/-- what a step does when the output of the rule is known -/
theorem step_inv {k d : Fin 3} (h : atcAgent.act c = (k, .move d)) (hs : atcAgent.Step c c') :
    ∃ u, w.1.G.Adj c.pos u ∧ c.col u = d ∧ c' = ⟨u, Function.update c.col c.pos k⟩ := by
  cases hs with
  | move h' hu hd => rw [h] at h' ⊢; cases h'; exact ⟨_, hu, hd, rfl⟩
  | stay h' => rw [h] at h'; cases h'

theorem step_exists {k d : Fin 3} (h : atcAgent.act c = (k, .move d))
    (hd : d ∈ ViewAgent.nbrs c) : ∃ c', atcAgent.Step c c' := by
  obtain ⟨u, hu, hud⟩ := ViewAgent.mem_nbrs.1 hd
  exact ⟨_, .move (by rw [h]) hu hud⟩

theorem no_step_of_stop {k : Fin 3} (h : atcAgent.act c = (k, .stop)) :
    ¬ ∃ c', atcAgent.Step c c' := (ViewAgent.no_step_iff _ c).2 (Or.inl (by
      show (atcAgent.act c).2 = _; rw [h]))

/-- What a configuration of the invariant leads to: a correct end, or a step, and every step keeps
the invariant. -/
def Next (w : GraphWorld) (t : ℕ) (c : ViewAgent.Conf (Fin 3) w) : Prop :=
  (atcAgent.Stops c ∧ c.pos = w.start ∧ ∀ v, v = w.start ∨ c.col v ≠ 0) ∨
    ((∃ c', atcAgent.Step c c') ∧ ∀ c', atcAgent.Step c c' → Good w (t + 1) c')

theorem next_of_move {k d : Fin 3} (h : atcAgent.act c = (k, .move d))
    (hd : d ∈ ViewAgent.nbrs c)
    (hg : ∀ u, w.1.G.Adj c.pos u → c.col u = d →
      Good w.1 (t + 1) ⟨u, Function.update c.col c.pos k⟩) : Next w.1 t c :=
  Or.inr ⟨step_exists h hd, fun c' hs => by
    obtain ⟨u, h1, h2, rfl⟩ := step_inv h hs; exact hg u h1 h2⟩

theorem act_eq {k : Fin 3} (hk : c.col c.pos = k) :
    atcAgent.act c = atcRule k (ViewAgent.nbrs c) := by rw [← hk]; rfl

/-- Case 0: the first step, or the stop on the one-node tree. -/
theorem next_init (hc : c = atcAgent.start w.1) : Next w.1 0 c := by
  have hcol : ∀ v, c.col v = 0 := fun v => by rw [hc]; rfl
  have hpos : c.pos = w.1.start := by rw [hc]; rfl
  have hn1 : (1 : Fin 3) ∉ ViewAgent.nbrs c := fun h => by
    obtain ⟨u, -, h⟩ := ViewAgent.mem_nbrs.1 h; rw [hcol] at h; exact absurd h (by decide)
  have hn2 : (2 : Fin 3) ∉ ViewAgent.nbrs c := fun h => by
    obtain ⟨u, -, h⟩ := ViewAgent.mem_nbrs.1 h; rw [hcol] at h; exact absurd h (by decide)
  by_cases h0 : (0 : Fin 3) ∈ ViewAgent.nbrs c
  · refine next_of_move (k := 1) (d := 0) (by rw [act_eq (hcol _)]; simp [atcRule, h0, hn1, hn2]) h0
      fun u hu _ => ?_
    have hpar : Par w.1 c.pos u := (par_or_par w hu).resolve_right fun h => by
      have := h.2; rw [hpos, depth_start] at this; omega
    have hoff : ∀ v, v ≠ c.pos → Function.update c.col c.pos 1 v = 0 := fun v hv => by
      rw [Function.update_of_ne hv, hcol]
    have hne : ∀ {a b}, Par w.1 a b → b ≠ c.pos := fun h e => by
      have := h.2; rw [e, hpos, depth_start] at this; omega
    refine .fresh (hpos ▸ hne hpar) ⟨fun v hv ha => ?_, fun v hv => ?_⟩ (hoff u (hne hpar))
      (fun x hx => hoff x (hne hx)) ?_
    · have := (ha.of_par w hv hpar)
      rw [hpos] at this
      show Function.update c.col c.pos 1 v = 1
      rw [this.eq_start, ← hpos, Function.update_self]
    · have hvp : v ≠ c.pos := fun e => hv (by rw [e]; exact Relation.ReflTransGen.single hpar)
      show Function.update c.col c.pos 1 v ≠ 1 ∧ ∀ x, Par w.1 v x →
        Function.update c.col c.pos 1 x = Function.update c.col c.pos 1 v
      rw [hoff v hvp]
      exact ⟨by decide, fun x hx => hoff x (hne hx)⟩
    · have h1 := coloured_update_fresh (k := 1) (by decide) (hcol c.pos)
      have h2 : depth w.1 u = 1 := by rw [hpar.2, hpos, depth_start]
      show 0 + 1 + depth w.1 u + 2 ≤ 4 * coloured (Function.update c.col c.pos 1)
      omega
  · refine Or.inl ⟨?_, hpos, fun v => ?_⟩
    · show (atcAgent.act c).2 = _
      rw [act_eq (hcol _)]; simp [atcRule, h0, hn1, hn2]
    · by_contra hv
      push Not at hv
      -- a second node gives the start a neighbour
      have : Nontrivial (Fin w.1.n) := ⟨⟨v, _, hv.1⟩⟩
      obtain ⟨u, hu⟩ := w.1.conn.preconnected.exists_adj_of_nontrivial c.pos
      exact h0 (ViewAgent.mem_nbrs.2 ⟨u, hu, hcol u⟩)

/-- the agent goes up from its finished node `p` -/
theorem good_up {q : Fin w.1.n} (core : Core w.1 c.pos c.col) (hq : Par w.1 q c.pos)
    (hq1 : c.col q = 1) (hch : ∀ u, Par w.1 c.pos u → c.col u = 2)
    (count : t + depth w.1 c.pos + 4 ≤ 4 * coloured (Function.update c.col c.pos 2)) :
    Good w.1 (t + 1) ⟨q, Function.update c.col c.pos 2⟩ := by
  have hoff : ∀ v, v ≠ c.pos → Function.update c.col c.pos 2 v = c.col v :=
    fun v hv => Function.update_of_ne hv _ _
  have hself : Function.update c.col c.pos (2 : Fin 3) c.pos = 2 := Function.update_self _ _ _
  have h1 : Function.update c.col c.pos 2 q = 1 := (hoff q hq.1.ne).trans hq1
  refine .back (fun _ => h1) ?_ (by show Function.update c.col c.pos 2 q ≠ 0; rw [h1]; decide)
    ⟨c.pos, hq, Or.inr hself⟩ ?_
  · exact (core.congr hoff).up hq hself fun u hu => (hoff u hu.1.ne').trans (hch u hu)
  · have := hq.2
    show t + 1 + depth w.1 q + 4 ≤ 4 * coloured (Function.update c.col c.pos 2)
    omega

/-- the agent goes down from `p`, which gets or keeps colour `ℓ₀`, into a fresh subtree -/
theorem good_down {x : Fin w.1.n} (core : Core w.1 c.pos c.col) (hx : Par w.1 c.pos x)
    (hx0 : c.col x = 0) (count : t + depth w.1 c.pos + 4 ≤ 4 * coloured c.col) :
    Good w.1 (t + 1) ⟨x, Function.update c.col c.pos 1⟩ := by
  have hoff : ∀ v, v ≠ c.pos → Function.update c.col c.pos 1 v = c.col v :=
    fun v hv => Function.update_of_ne hv _ _
  have hself : Function.update c.col c.pos (1 : Fin 3) c.pos = 1 := Function.update_self _ _ _
  have hd := (core.congr hoff).down hself hx
  have hx0' : Function.update c.col c.pos 1 x = 0 := (hoff x hx.1.ne').trans hx0
  refine .fresh (fun e => ?_) hd hx0' (fun u hu => ?_) ?_
  · have h1 := hx.2
    have e' : x = w.1.start := e
    rw [e', depth_start] at h1; omega
  · have hu' : Par w.1 x u := hu
    have hup : u ≠ c.pos := fun e => by
      have h1 := hx.2; have h2 := hu'.2; rw [e] at h2; omega
    show Function.update c.col c.pos 1 u = 0
    rw [hoff u hup, (core.off x hx.not_anc).2 u hu', hx0]
  · have h1 := coloured_update c.col c.pos (k := 1) (by decide)
    have h2 := hx.2
    show t + 1 + depth w.1 x + 2 ≤ 4 * coloured (Function.update c.col c.pos 1)
    omega

/-- a neighbour of the agent is its parent or a child -/
theorem nbr_cases {q u : Fin w.1.n} (hq : Par w.1 q c.pos) (hu : w.1.G.Adj c.pos u) :
    u = q ∨ Par w.1 c.pos u := by
  rcases par_or_par w hu with h | h
  · exact Or.inr h
  · exact Or.inl (parent_unique w.2 h.1 hq.1 h.2 hq.2)

theorem exists_parent (hs : c.pos ≠ w.1.start) : ∃ q, Par w.1 q c.pos :=
  exists_par w.1 (Nat.pos_of_ne_zero fun h => hs (depth_eq_zero h))

/-- the parent of the agent's node has colour `ℓ₀` -/
theorem Core.parent {q : Fin w.1.n} (core : Core w.1 c.pos c.col) (hq : Par w.1 q c.pos) :
    c.col q = 1 := core.anc q hq.1.ne (Relation.ReflTransGen.single hq)

/-- Case 1: at a fresh node. -/
theorem next_fresh (hs : c.pos ≠ w.1.start) (core : Core w.1 c.pos c.col) (hp : c.col c.pos = 0)
    (hch : ∀ u, Par w.1 c.pos u → c.col u = 0)
    (count : t + depth w.1 c.pos + 2 ≤ 4 * coloured c.col) : Next w.1 t c := by
  obtain ⟨q, hq⟩ := exists_parent hs
  have hq1 := core.parent hq
  have h1 : (1 : Fin 3) ∈ ViewAgent.nbrs c := ViewAgent.mem_nbrs.2 ⟨q, hq.1.symm, hq1⟩
  have h2 : (2 : Fin 3) ∉ ViewAgent.nbrs c := fun h => by
    obtain ⟨u, hu, h⟩ := ViewAgent.mem_nbrs.1 h
    rcases nbr_cases hq hu with rfl | hu
    · rw [hq1] at h; exact absurd h (by decide)
    · rw [hch u hu] at h; exact absurd h (by decide)
  have hk := coloured_update_fresh (k := 2) (by decide) hp
  by_cases h0 : (0 : Fin 3) ∈ ViewAgent.nbrs c
  · refine next_of_move (k := 2) (d := 0) (by rw [act_eq hp]; simp [atcRule, h0, h1]) h0
      fun u hu hu0 => ?_
    have hpar : Par w.1 c.pos u := (nbr_cases hq hu).resolve_left fun e => by
      rw [e, hq1] at hu0; exact absurd hu0 (by decide)
    refine .probe c.pos hpar hs (core.congr fun v hv => Function.update_of_ne hv _ _)
      (Function.update_self _ _ _)
      (fun x hx => (Function.update_of_ne hx.1.ne' _ _).trans (hch x hx)) ?_
    have := hpar.2
    show t + 1 + depth w.1 u + 4 ≤ 4 * coloured (Function.update c.col c.pos 2)
    omega
  · refine next_of_move (k := 2) (d := 1) (by rw [act_eq hp]; simp [atcRule, h0, h1, h2]) h1
      fun u hu hu1 => ?_
    have huq : u = q := (nbr_cases hq hu).resolve_right fun h => by
      rw [hch u h] at hu1; exact absurd hu1 (by decide)
    subst huq
    exact good_up core hq hq1 (fun x hx => (h0 (ViewAgent.mem_nbrs.2 ⟨x, hx.1, hch x hx⟩)).elim)
      (by omega)

/-- Case 2: at a node on which the agent has worked before. -/
theorem next_back (hs : c.pos = w.1.start → c.col c.pos = 1) (core : Core w.1 c.pos c.col)
    (hp : c.col c.pos ≠ 0) (hch : ∃ u, Par w.1 c.pos u ∧ (c.col c.pos = 2 ∨ c.col u = 2))
    (count : t + depth w.1 c.pos + 4 ≤ 4 * coloured c.col) : Next w.1 t c := by
  have hk := coloured_update c.col c.pos (k := 2) (by decide)
  -- without a fresh neighbour all children are finished
  have hdone : (0 : Fin 3) ∉ ViewAgent.nbrs c → ∀ u, Par w.1 c.pos u → c.col u = 2 := fun h0 u hu => by
    rcases fin3_cases (c.col u) with h | h | h
    · exact (h0 (ViewAgent.mem_nbrs.2 ⟨u, hu.1, h⟩)).elim
    · exact (core.child_ne hu h).elim
    · exact h
  obtain ⟨x, hx, hx2⟩ := hch
  by_cases h0 : (0 : Fin 3) ∈ ViewAgent.nbrs c
  · -- the next fresh child
    have hact : atcAgent.act c = (1, .move 0) := by
      rcases fin3_cases (c.col c.pos) with h | h | h
      · exact (hp h).elim
      · have h2 : (2 : Fin 3) ∈ ViewAgent.nbrs c :=
          ViewAgent.mem_nbrs.2 ⟨x, hx.1, hx2.resolve_left (by rw [h]; decide)⟩
        rw [act_eq h]; simp [atcRule, h0, h2]
      · have hs' : c.pos ≠ w.1.start := fun e => by
          have := hs e; rw [h] at this; exact absurd this (by decide)
        obtain ⟨q, hq⟩ := exists_parent hs'
        have h1 : (1 : Fin 3) ∈ ViewAgent.nbrs c :=
          ViewAgent.mem_nbrs.2 ⟨q, hq.1.symm, core.parent hq⟩
        rw [act_eq h]; simp [atcRule, h0, h1]
    refine next_of_move hact h0 fun u hu hu0 => good_down core ?_ hu0 count
    refine (par_or_par w hu).resolve_right fun h => ?_
    rw [core.parent h] at hu0; exact absurd hu0 (by decide)
  · have hall := hdone h0
    have h2 : (2 : Fin 3) ∈ ViewAgent.nbrs c := ViewAgent.mem_nbrs.2 ⟨x, hx.1, hall x hx⟩
    by_cases hst : c.pos = w.1.start
    · -- the end
      have hp1 := hs hst
      have h1 : (1 : Fin 3) ∉ ViewAgent.nbrs c := fun h => by
        obtain ⟨u, hu, h⟩ := ViewAgent.mem_nbrs.1 h
        rcases par_or_par w hu with hu | hu
        · exact core.child_ne hu h
        · have := hu.2; rw [hst, depth_start] at this; omega
      refine Or.inl ⟨?_, hst, fun v => ?_⟩
      · show (atcAgent.act c).2 = _
        rw [act_eq hp1]; simp [atcRule, h0, h1]
      · -- by induction on the depth every other node has colour 2
        have key : ∀ m v, depth w.1 v = m → v = w.1.start ∨ c.col v = 2 := by
          intro m
          induction m with
          | zero => exact fun v hv => Or.inl (depth_eq_zero hv)
          | succ m ih =>
            intro v hv
            obtain ⟨u, hu⟩ := exists_par w.1 (v := v) (by omega)
            rcases ih u (by have := hu.2; omega) with rfl | h
            · exact Or.inr (hall v (hst ▸ hu))
            · by_cases hus : u = w.1.start
              · exact Or.inr (hall v (hst ▸ hus ▸ hu))
              · refine Or.inr (((core.off u fun ha => hus ?_).2 v hu).trans h)
                rw [hst] at ha; exact ha.eq_start
        exact (key _ v rfl).imp id fun h => by rw [h]; decide
    · obtain ⟨q, hq⟩ := exists_parent hst
      have hq1 := core.parent hq
      have h1 : (1 : Fin 3) ∈ ViewAgent.nbrs c := ViewAgent.mem_nbrs.2 ⟨q, hq.1.symm, hq1⟩
      have hact : atcAgent.act c = (2, .move 1) := by
        rcases fin3_cases (c.col c.pos) with h | h | h
        · exact (hp h).elim
        · rw [act_eq h]; simp [atcRule, h0, h1, h2]
        · rw [act_eq h]; simp [atcRule, h0, h1, h2]
      refine next_of_move hact h1 fun u hu hu1 => ?_
      have huq : u = q := (nbr_cases hq hu).resolve_right fun h => core.child_ne h hu1
      subst huq
      exact good_up core hq hq1 hall (by omega)

/-- Case 3: the probe. -/
theorem next_probe {v : Fin w.1.n} (hv : Par w.1 v c.pos) (hs : v ≠ w.1.start)
    (core : Core w.1 v c.col) (hp : c.col v = 2) (hch : ∀ u, Par w.1 v u → c.col u = 0)
    (count : t + depth w.1 c.pos + 4 ≤ 4 * coloured c.col) : Next w.1 t c := by
  have hc0 : c.col c.pos = 0 := hch _ hv
  have hkids : ∀ u, Par w.1 c.pos u → c.col u = 0 := fun u hu =>
    ((core.off c.pos hv.not_anc).2 u hu).trans hc0
  have h2 : (2 : Fin 3) ∈ ViewAgent.nbrs c := ViewAgent.mem_nbrs.2 ⟨v, hv.1.symm, hp⟩
  have h1 : (1 : Fin 3) ∉ ViewAgent.nbrs c := fun h => by
    obtain ⟨u, hu, h⟩ := ViewAgent.mem_nbrs.1 h
    rcases nbr_cases hv hu with rfl | hu
    · rw [hp] at h; exact absurd h (by decide)
    · rw [hkids u hu] at h; exact absurd h (by decide)
  have huv : ∀ u, w.1.G.Adj c.pos u → c.col u = 2 → u = v := fun u hu hu2 =>
    (nbr_cases hv hu).resolve_right fun h => by
      rw [hkids u h] at hu2; exact absurd hu2 (by decide)
  have hd := hv.2
  by_cases h0 : (0 : Fin 3) ∈ ViewAgent.nbrs c
  · refine next_of_move (k := 0) (d := 2) (by rw [act_eq hc0]; simp [atcRule, h0, h1, h2]) h2
      fun u hu hu2 => ?_
    obtain rfl := huv u hu hu2
    have he : Function.update c.col c.pos 0 = c.col := by
      rw [← hc0]; exact Function.update_eq_self _ _
    rw [he]
    refine .back (fun e => (hs e).elim) core (by show c.col u ≠ 0; rw [hp]; decide)
      ⟨c.pos, hv, Or.inl hp⟩ ?_
    show t + 1 + depth w.1 u + 4 ≤ 4 * coloured c.col
    omega
  · refine next_of_move (k := 2) (d := 2) (by rw [act_eq hc0]; simp [atcRule, h0, h1, h2]) h2
      fun u hu hu2 => ?_
    obtain rfl := huv u hu hu2
    have hk := coloured_update_fresh (k := 2) (by decide) hc0
    have hu2' : Function.update c.col c.pos 2 u = 2 := (Function.update_of_ne hv.1.ne _ _).trans hp
    refine .back (fun e => (hs e).elim) ⟨fun a ha haa => ?_, fun a ha => ?_⟩
      (by show Function.update c.col c.pos 2 u ≠ 0; rw [hu2']; decide)
      ⟨c.pos, hv, Or.inl hu2'⟩ ?_
    · have hac : a ≠ c.pos := fun e => hv.not_anc (e ▸ haa)
      exact (Function.update_of_ne hac _ _).trans (core.anc a ha haa)
    · show Function.update c.col c.pos 2 a ≠ 1 ∧ ∀ x, Par w.1 a x →
        Function.update c.col c.pos 2 x = Function.update c.col c.pos 2 a
      by_cases hac : a = c.pos
      · subst hac
        rw [Function.update_self]
        exact ⟨by decide, fun x hx => (h0 (ViewAgent.mem_nbrs.2 ⟨x, hx.1, hkids x hx⟩)).elim⟩
      · rw [Function.update_of_ne hac]
        refine ⟨(core.off a ha).1, fun x hx => ?_⟩
        have hxc : x ≠ c.pos := fun e => by
          subst e
          exact ha (parent_unique w.2 hx.1 hv.1 hx.2 hv.2 ▸ Relation.ReflTransGen.refl)
        rw [Function.update_of_ne hxc]; exact (core.off a ha).2 x hx
    · show t + 1 + depth w.1 u + 4 ≤ 4 * coloured (Function.update c.col c.pos 2)
      omega

theorem Good.next (h : Good w.1 t c) : Next w.1 t c := by
  cases h with
  | init ht hc => subst ht; exact next_init hc
  | fresh hs core hp hch count => exact next_fresh hs core hp hch count
  | back hs core hp hch count => exact next_back hs core hp hch count
  | probe v hv hs core hp hch count => exact next_probe hv hs core hp hch count

theorem Good.le (h : Good w.1 t c) : t ≤ 4 * (w.1.n - 1) := by
  cases h with
  | init ht hc => omega
  | fresh hs core hp hch count => have := coloured_lt hp; omega
  | back hs core hp hch count => have := coloured_le c.col; omega
  | probe v hv hs core hp hch count => have := coloured_le c.col; omega

end Steps

theorem good_run (w : TreeWorld) {ρ : ℕ → ViewAgent.Conf (Fin 3) w.1} {T : ℕ}
    (hρ : atcAgent.IsRun w.1 ρ T) : ∀ t ≤ T, Good w.1 t (ρ t) := by
  intro t
  induction t with
  | zero => exact fun _ => .init rfl hρ.1
  | succ t ih =>
    intro ht
    have hs := hρ.2 t (by omega)
    rcases (ih (by omega)).next with ⟨h, -⟩ | ⟨-, h⟩
    · exact ((ViewAgent.no_step_iff _ _).2 (Or.inl h) ⟨_, hs⟩).elim
    · exact h _ hs

/-- **ATC3 makes at most `4(n-1)` steps on a tree with `n` nodes**, whatever the adversary does.  The
constant is ours; the paper says `O(n)`. -/
theorem atc3_runsWithin (w : TreeWorld) : atc3.agent.RunsWithin w.1 (4 * (w.1.n - 1)) :=
  fun ρ T hρ => (good_run w (ρ := ρ) hρ T le_rfl).le

/-- **[Hiraoka2026Block] Theorem 3 on trees** (p. 5): ATC3 explores every tree from every start and
returns, whatever the adversary does. -/
theorem atc3_explores (w : TreeWorld) : atc3.agent.ExploresReturn w.1 := by
  refine ⟨(atc3_runsWithin w).no_infinite, fun ρ T hρ hend => ?_⟩
  rcases (good_run w (ρ := ρ) hρ T le_rfl).next with ⟨h1, h2, h3⟩ | ⟨h, -⟩
  · refine ⟨h1, h2, fun v => ?_⟩
    rcases h3 v with rfl | hv
    · exact ⟨0, Nat.zero_le _, by rw [hρ.1]; rfl⟩
    · exact OnceTrees.visited_of_coloured (a := atcAgent) hρ v T le_rfl hv
  · exact (hend h).elim

/-! ## Lemma 4: two colours do not suffice on the path of three nodes

Two colours are read as Booleans, `false` for `c₀`.  An agent becomes a table from observations to
outputs (`tableOf`).  `search` runs over all tables: it fills an entry when a run first reads it, tries
the choices of the adversary, and accepts a table when some run loops or ends wrongly.  `search_sound`
says that an accepted search excludes every correct table; the kernel evaluates the search. -/

/-- a configuration on the path `0 - 1 - 2` with two colours -/
structure PathConf where
  /-- the node of the agent -/
  pos : Fin 3
  /-- the colour of node 0 -/
  x : Bool
  /-- the colour of node 1 -/
  y : Bool
  /-- the colour of node 2 -/
  z : Bool
deriving DecidableEq

/-- an observation: at the middle?, own colour, and the two colours of the neighbours in order -/
abbrev PathObs := Bool × Bool × Bool × Bool

/-- the output of a rule with two colours -/
abbrev PathOut := Bool × ViewAct Bool

/-- the observation of a configuration -/
def PathConf.obs (c : PathConf) : PathObs :=
  match c.pos with
  | 0 => (false, c.x, c.y, c.y)
  | 1 => (true, c.y, c.x && c.z, c.x || c.z)
  | 2 => (false, c.z, c.y, c.y)

/-- the agent recolours its node -/
def PathConf.recolour (c : PathConf) (k : Bool) : PathConf :=
  match c.pos with
  | 0 => ⟨0, k, c.y, c.z⟩
  | 1 => ⟨1, c.x, k, c.z⟩
  | 2 => ⟨2, c.x, c.y, k⟩

/-- the configurations after one step with the output `o` -/
def PathConf.succs (c : PathConf) (o : PathOut) : List PathConf :=
  match o.2 with
  | .stop => []
  | .stay => [c.recolour o.1]
  | .move d =>
    match c.pos with
    | 1 => (if c.x = d then [⟨0, c.x, o.1, c.z⟩] else []) ++
        (if c.z = d then [⟨2, c.x, o.1, c.z⟩] else [])
    | 0 => if c.y = d then [⟨1, o.1, c.y, c.z⟩] else []
    | 2 => if c.y = d then [⟨1, c.x, c.y, o.1⟩] else []

/-- the initial configuration -/
def PathConf.init (s : Fin 3) : PathConf := ⟨s, false, false, false⟩

/-- the table entry says stop -/
def isStop : ViewAct Bool → Bool
  | .stop => true
  | _ => false

/-- all outputs -/
def allOut : List PathOut :=
  [(false, .stop), (true, .stop), (false, .stay), (true, .stay), (false, .move false),
    (true, .move false), (false, .move true), (true, .move true)]

theorem mem_allOut (o : PathOut) : o ∈ allOut := by
  rcases o with ⟨_ | _, (_ | _) | _ | _⟩ <;> simp [allOut]

/-- the run ended correctly: a stop at the start, with all nodes among those of the run -/
def goodEnd (s : Fin 3) (L : List PathConf) (c : PathConf) (o : PathOut) : Bool :=
  isStop o.2 && decide (c.pos = s) &&
    (L.any (fun c => decide (c.pos = 0)) && L.any (fun c => decide (c.pos = 1)) &&
      L.any (fun c => decide (c.pos = 2)))

/-- **The search over all tables.**  `t` is the part of the table read so far, `s` the start of the
present run, `l` the starts still to try, `hist` the earlier configurations of the run and `c` the
present one.  `true` means that every table that extends `t` fails. -/
def search : ℕ → (PathObs → Option PathOut) → Fin 3 → List (Fin 3) → List PathConf → PathConf → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, t, s, l, hist, c =>
    if c ∈ hist then true else
    match t c.obs with
    | none => allOut.all fun o => search n (fun i => if i = c.obs then some o else t i) s l hist c
    | some o =>
      match c.succs o with
      | [] =>
        if goodEnd s (c :: hist) c o then
          match l with
          | [] => false
          | s' :: l' => search n t s' l' [] (.init s')
        else true
      | [c₁] => search n t s l (c :: hist) c₁
      | c₁ :: c₂ :: _ => search n t s l (c :: hist) c₁ || search n t s l (c :: hist) c₂

/-- **A table is correct from the start `s`**, as far as the search needs it: in every finite set of
configurations that contains the initial one and that some adversary does not leave, a run ends
correctly and visits every node. -/
def TableCorrect (R : PathObs → PathOut) (s : Fin 3) : Prop :=
  ∀ L : List PathConf, PathConf.init s ∈ L →
    (∀ c ∈ L, c.succs (R c.obs) = [] ∨ ∃ c' ∈ L, c' ∈ c.succs (R c.obs)) →
    ∃ c ∈ L, c.succs (R c.obs) = [] ∧ isStop (R c.obs).2 = true ∧ c.pos = s ∧
      ∀ p, ∃ c' ∈ L, c'.pos = p

theorem search_sound (R : PathObs → PathOut) (hR : ∀ s, TableCorrect R s) :
    ∀ (n : ℕ) (t : PathObs → Option PathOut) (s : Fin 3) (l : List (Fin 3)) (hist : List PathConf)
      (c : PathConf), (∀ i o, t i = some o → R i = o) → PathConf.init s ∈ c :: hist →
      (∀ h ∈ hist, ∃ h' ∈ c :: hist, h' ∈ h.succs (R h.obs)) →
      search n t s l hist c = false := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t s l hist c ht hs hh
    have hstep : ∀ h ∈ hist, h.succs (R h.obs) ≠ [] := fun h hm he => by
      obtain ⟨h', -, h2⟩ := hh h hm
      rw [he] at h2; exact (List.not_mem_nil h2)
    have hc : c ∉ hist := by
      intro hc
      have hsub : ∀ h ∈ c :: hist, h ∈ hist := fun h hm => by
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hc
        · exact hm
      obtain ⟨e, he, h1, -⟩ := hR s hist (hsub _ hs) fun h hm => by
        obtain ⟨h', h1, h2⟩ := hh h hm
        exact Or.inr ⟨h', hsub _ h1, h2⟩
      exact hstep e he h1
    rw [search.eq_def]
    dsimp only
    rw [ite_eq_right hc]
    cases hto : t c.obs with
    | none =>
      show (allOut.all fun o => _) = false
      rw [List.all_eq_false]
      refine ⟨R c.obs, mem_allOut _, ?_⟩
      rw [Bool.not_eq_true]
      refine ih _ s l hist c (fun i o hi => ?_) hs hh
      by_cases hic : i = c.obs
      · rw [ite_eq_left hic] at hi; rw [hic]; exact Option.some.inj hi
      · rw [ite_eq_right hic] at hi; exact ht i o hi
    | some o =>
      have hRo := ht _ _ hto
      have hgo : ∀ c' ∈ c.succs o, search n t s l (c :: hist) c' = false := fun c' hc' => by
        refine ih t s l _ c' ht (List.mem_cons_of_mem _ hs) fun h hm => ?_
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨c', List.mem_cons_self, by rw [hRo]; exact hc'⟩
        · obtain ⟨h', h1, h2⟩ := hh h hm
          exact ⟨h', List.mem_cons_of_mem _ h1, h2⟩
      dsimp only
      cases hsu : c.succs o with
      | nil =>
        have hgood : goodEnd s (c :: hist) c o = true := by
          obtain ⟨e, he, h1, h2, h3, h4⟩ := hR s (c :: hist) hs fun h hm => by
            rcases List.mem_cons.1 hm with rfl | hm
            · left; rw [hRo]; exact hsu
            · exact Or.inr (hh h hm)
          rcases List.mem_cons.1 he with rfl | he
          · rw [hRo] at h2
            have hany : ∀ p, (e :: hist).any (fun c => decide (c.pos = p)) = true := fun p => by
              obtain ⟨c', h5, h6⟩ := h4 p
              exact List.any_eq_true.2 ⟨c', h5, decide_eq_true h6⟩
            simp only [goodEnd, h2, h3, hany, decide_true, Bool.and_self]
          · exact (hstep e he h1).elim
        simp only [hgood, ite_true]
        cases l with
        | nil => rfl
        | cons s' l' =>
          exact ih t s' l' [] _ ht List.mem_cons_self fun _ h => (List.not_mem_nil h).elim
      | cons c₁ r =>
        rw [hsu] at hgo
        cases r with
        | nil => exact hgo c₁ List.mem_cons_self
        | cons c₂ r =>
          show (search n t s l (c :: hist) c₁ || search n t s l (c :: hist) c₂) = false
          rw [hgo c₁ List.mem_cons_self, hgo c₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
          rfl

set_option maxRecDepth 100000 in
/-- the search accepts: every table fails from node 0 or from node 1 (evaluated by the kernel) -/
theorem search_true : search 40 (fun _ => none) 0 [1] [] (.init 0) = true := by
  decide +kernel

/-- **No table is correct from every start of the path.** -/
theorem no_table (R : PathObs → PathOut) : ¬ ∀ s, TableCorrect R s := fun hR => by
  have := search_sound R hR 40 (fun _ => none) 0 [1] [] (.init 0) (fun _ _ h => by cases h)
    List.mem_cons_self fun _ h => (List.not_mem_nil h).elim
  rw [search_true] at this
  cases this

/-- the path on three nodes with the start `s` -/
noncomputable abbrev pathThreeGraph (s : Fin 3) : GraphWorld :=
  ⟨3, SimpleGraph.pathGraph 3, Classical.decRel _, SimpleGraph.pathGraph_connected 2, s⟩

/-- the path on three nodes with the start `s`, as an instance of the variant -/
noncomputable def pathThree (s : Fin 3) : TreeWorld := ⟨pathThreeGraph s, pathGraph_isTree 2⟩

section Lemma4

variable {C : Type} (a : ViewAgent C) (d : C → Bool) (e : Bool → C)

/-- the output, with colours read as Booleans -/
def decodeOut (o : C × ViewAct C) : PathOut :=
  (d o.1, match o.2 with
    | .move k => .move (d k)
    | .stay => .stay
    | .stop => .stop)

/-- the table of an agent with at most two colours -/
def tableOf (i : PathObs) : PathOut :=
  decodeOut d (a.rule (e i.2.1) (if i.1 then {e i.2.2.1, e i.2.2.2} else {e i.2.2.1}))

/-- a configuration on the path, with colours read as Booleans -/
def decodeConf {s : Fin 3} (c : ViewAgent.Conf C (pathThreeGraph s)) : PathConf :=
  ⟨c.pos, d (c.col (0 : Fin 3)), d (c.col (1 : Fin 3)), d (c.col (2 : Fin 3))⟩

theorem mem_ite_singleton {α : Type} {p : Prop} [Decidable p] {b x : α} :
    b ∈ (if p then [x] else []) ↔ p ∧ b = x := by
  split_ifs with h <;> simp [h]

theorem path_adj {s : Fin 3} {u v : Fin 3} :
    (pathThreeGraph s).G.Adj u v ↔ (u = 1 ∧ v ≠ 1) ∨ (u ≠ 1 ∧ v = 1) := by
  show (SimpleGraph.pathGraph 3).Adj u v ↔ _
  rw [SimpleGraph.pathGraph_adj]
  revert u v; decide

theorem path_neighborFinset (p : Fin 3) {_ : Fintype ((SimpleGraph.pathGraph 3).neighborSet p)} :
    (SimpleGraph.pathGraph 3).neighborFinset p =
      if p = 1 then ({0, 2} : Finset (Fin 3)) else {1} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  fin_cases p <;> fin_cases v <;> simp

theorem nbrs_path {s : Fin 3} (c : ViewAgent.Conf C (pathThreeGraph s)) :
    ViewAgent.nbrs c = if c.pos = (1 : Fin 3) then {c.col (0 : Fin 3), c.col (2 : Fin 3)}
      else {c.col (1 : Fin 3)} := by
  refine (congrArg (fun F : Finset (Fin 3) => F.val.map c.col) (path_neighborFinset c.pos)).trans ?_
  by_cases hp : c.pos = (1 : Fin 3)
  · simp only [hp, ite_true]; rfl
  · simp only [hp, ite_false]; rfl

variable {a d e} (he : ∀ c, e (d c) = c)

include he

theorem tableOf_obs {s : Fin 3} (c : ViewAgent.Conf C (pathThreeGraph s)) :
    tableOf a d e (decodeConf d c).obs = decodeOut d (a.act c) := by
  rw [ViewAgent.act, nbrs_path]
  obtain ⟨p, col⟩ := c
  change Fin 3 at p
  have hx := he (col (0 : Fin 3))
  have hz := he (col (2 : Fin 3))
  fin_cases p
  · simp [tableOf, decodeConf, PathConf.obs, he]
  · have : ({e (d (col (0 : Fin 3)) && d (col (2 : Fin 3))),
        e (d (col (0 : Fin 3)) || d (col (2 : Fin 3)))} : Multiset C) =
        {col (0 : Fin 3), col (2 : Fin 3)} := by
      generalize d (col (0 : Fin 3)) = b at hx ⊢
      generalize d (col (2 : Fin 3)) = b' at hz ⊢
      rw [← hx, ← hz]
      cases b <;> cases b' <;> first | rfl | exact Multiset.pair_comm _ _
    simp [tableOf, decodeConf, PathConf.obs, he, this]
  · simp [tableOf, decodeConf, PathConf.obs, he]

/-- a step of the agent is a step of its table -/
theorem step_decode {s : Fin 3} {c c' : ViewAgent.Conf C (pathThreeGraph s)} (h : a.Step c c') :
    decodeConf d c' ∈ (decodeConf d c).succs (tableOf a d e (decodeConf d c).obs) := by
  rw [tableOf_obs he]
  obtain ⟨p, col⟩ := c
  change Fin 3 at p
  cases h with
  | @move k u h hu hk =>
    simp only [decodeOut, h]
    generalize (a.act _).1 = q
    change Fin 3 at u
    have hu' := path_adj.1 hu
    subst hk
    fin_cases p <;> fin_cases u <;> simp at hu' <;>
      simp [PathConf.succs, decodeConf, Function.update]
  | stay h =>
    simp only [decodeOut, h]
    generalize (a.act _).1 = q
    fin_cases p <;> simp [PathConf.succs, PathConf.recolour, decodeConf, Function.update]

/-- a step of the table is a step of the agent -/
theorem decode_step {s : Fin 3} {c : ViewAgent.Conf C (pathThreeGraph s)} {b : PathConf}
    (h : b ∈ (decodeConf d c).succs (tableOf a d e (decodeConf d c).obs)) :
    ∃ c', a.Step c c' ∧ decodeConf d c' = b := by
  have hinj : ∀ {k k' : C}, d k = d k' → k = k' := fun {k k'} h => by rw [← he k, h, he]
  rw [tableOf_obs he] at h
  rcases hact : (a.act c).2 with k | _ | _
  · have go : ∀ u : Fin 3, (pathThreeGraph s).G.Adj c.pos u → d (c.col u) = d k →
        decodeConf d (⟨u, Function.update c.col c.pos (a.act c).1⟩ :
          ViewAgent.Conf C (pathThreeGraph s)) = b → ∃ c', a.Step c c' ∧ decodeConf d c' = b :=
      fun u h1 h2 h3 => ⟨_, .move hact h1 (hinj h2), h3⟩
    simp only [decodeOut, hact] at h
    generalize (a.act c).1 = q at h go
    obtain ⟨p, col⟩ := c
    change Fin 3 at p
    fin_cases p
    · simp [PathConf.succs, decodeConf] at h
      replace h := mem_ite_singleton.1 h
      exact go 1 (path_adj.2 (by simp)) h.1 (by rw [h.2]; simp [decodeConf, Function.update])
    · simp [PathConf.succs, decodeConf] at h
      rcases h with h | h
      · replace h := mem_ite_singleton.1 h
        exact go 0 (path_adj.2 (by simp)) h.1 (by rw [h.2]; simp [decodeConf, Function.update])
      · replace h := mem_ite_singleton.1 h
        exact go 2 (path_adj.2 (by simp)) h.1 (by rw [h.2]; simp [decodeConf, Function.update])
    · simp [PathConf.succs, decodeConf] at h
      replace h := mem_ite_singleton.1 h
      exact go 1 (path_adj.2 (by simp)) h.1 (by rw [h.2]; simp [decodeConf, Function.update])
  · refine ⟨_, .stay hact, ?_⟩
    simp only [decodeOut, hact] at h
    generalize (a.act c).1 = q at h
    obtain ⟨p, col⟩ := c
    change Fin 3 at p
    fin_cases p <;> simp [PathConf.succs, PathConf.recolour, decodeConf] at h <;>
      rw [h] <;> simp [decodeConf, Function.update]
  · simp [decodeOut, hact, PathConf.succs] at h

omit he in
/-- **A correct agent ends correctly inside every set that some adversary does not leave.** -/
theorem exists_end_in {w : GraphWorld} (W : Set (ViewAgent.Conf C w)) (h0 : a.start w ∈ W)
    (hW : ∀ c ∈ W, (∃ c', a.Step c c') → ∃ c' ∈ W, a.Step c c') (h : a.ExploresReturn w) :
    ∃ c ∈ W, (¬ ∃ c', a.Step c c') ∧ a.Stops c ∧ c.pos = w.start ∧ ∀ v, ∃ c' ∈ W, c'.pos = v := by
  classical
  let f : ViewAgent.Conf C w → ViewAgent.Conf C w :=
    fun c => if h : ∃ c' ∈ W, a.Step c c' then h.choose else c
  have hfW : ∀ c ∈ W, f c ∈ W := fun c hc => by
    by_cases h : ∃ c' ∈ W, a.Step c c'
    · simp only [f, h, dite_true]; exact h.choose_spec.1
    · simp only [f, h, dite_false]; exact hc
  have hf : ∀ c ∈ W, (∃ c', a.Step c c') → a.Step c (f c) := fun c hc h => by
    have h' := hW c hc h
    simp only [f, h', dite_true]; exact h'.choose_spec.2
  let ρ : ℕ → ViewAgent.Conf C w := fun t => f^[t] (a.start w)
  have hs : ∀ t, ρ (t + 1) = f (ρ t) := fun t => Function.iterate_succ_apply' _ _ _
  have hρ : ∀ t, ρ t ∈ W := fun t => by
    induction t with
    | zero => exact h0
    | succ t ih => rw [hs]; exact hfW _ ih
  by_cases hall : ∀ t, ∃ c', a.Step (ρ t) c'
  · exact (h.1 ⟨ρ, fun T => ⟨rfl, fun t _ => by rw [hs]; exact hf _ (hρ t) (hall t)⟩⟩).elim
  · have hex : ∃ t, ¬ ∃ c', a.Step (ρ t) c' := not_forall.1 hall
    obtain ⟨h1, h2, h3⟩ := h.2 ρ (Nat.find hex) ⟨rfl, fun t ht => by
      rw [hs]; exact hf _ (hρ t) (not_not.1 (Nat.find_min hex ht))⟩ (Nat.find_spec hex)
    exact ⟨_, hρ _, Nat.find_spec hex, h1, h2, fun v => let ⟨t, _, ht⟩ := h3 v; ⟨_, hρ t, ht⟩⟩

theorem tableCorrect_of_explores {s : Fin 3} (h0 : d a.init = false)
    (h : a.ExploresReturn (pathThreeGraph s)) : TableCorrect (tableOf a d e) s := by
  intro L hL hcl
  obtain ⟨c, hc, h1, h2, h3, h4⟩ := exists_end_in (a := a) (w := (pathThreeGraph s))
    {c | decodeConf d c ∈ L}
    (by
      show decodeConf d (a.start (pathThreeGraph s)) ∈ L
      have : decodeConf d (a.start (pathThreeGraph s)) = PathConf.init s := by
        simp only [decodeConf, ViewAgent.start, h0]; rfl
      rw [this]; exact hL)
    (fun c hc hex => by
      obtain ⟨c', hc'⟩ := hex
      have h1 := step_decode he hc'
      rcases hcl _ hc with h2 | ⟨b, hb, h2⟩
      · rw [h2] at h1; exact (List.not_mem_nil h1).elim
      · obtain ⟨c'', h3, h4⟩ := decode_step he h2
        exact ⟨c'', by show decodeConf d c'' ∈ L; rw [h4]; exact hb, h3⟩) h
  refine ⟨decodeConf d c, hc, ?_, ?_, h3, fun p => let ⟨c', h5, h6⟩ := h4 p; ⟨_, h5, h6⟩⟩
  · refine List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_
    obtain ⟨c', h5, -⟩ := decode_step he hb
    exact h1 ⟨c', h5⟩
  · rw [tableOf_obs he]
    have h2' : (a.act c).2 = .stop := h2
    simp only [decodeOut, h2']; rfl

end Lemma4

/-- **[Hiraoka2026Block] Lemma 4** (p. 6): an agent with at most two colours, the initial one
included, fails on the path of three nodes from some start. -/
theorem fails_on_pathThree (a : BoundedViewAgent) (ha : a.palette ≤ 2) :
    ∃ s, ¬ a.agent.ExploresReturn (pathThree s).1 := by
  classical
  by_contra hcon
  have hcon' := fun s => not_not.1 (not_exists.1 hcon s)
  let d : Fin a.palette → Bool := fun c => decide (c ≠ a.agent.init)
  let e : Bool → Fin a.palette := fun b =>
    if h : b = true ∧ ∃ c, c ≠ a.agent.init then h.2.choose else a.agent.init
  have he : ∀ c, e (d c) = c := by
    intro c
    by_cases hc : c = a.agent.init
    · simp [e, d, hc]
    · have hex : ∃ c, c ≠ a.agent.init := ⟨c, hc⟩
      have hh : d c = true ∧ ∃ c, c ≠ a.agent.init := ⟨by simp [d, hc], hex⟩
      have h1 : e (d c) = hex.choose := dite_eq_left hh
      have h2 := hex.choose_spec
      rw [h1]
      have h3 := fun h => h2 (Fin.ext h)
      have h4 := fun h => hc (Fin.ext h)
      have := c.2
      have := hex.choose.2
      have := a.agent.init.2
      exact Fin.ext (by omega)
  exact no_table (tableOf a.agent d e) fun s =>
    tableCorrect_of_explores he (by simp [d]) (hcon' s)

theorem isPathThree_pathThree (s : Fin 3) : IsPathThree (pathThree s) := ⟨SimpleGraph.Iso.refl⟩

/-! ## Instances and the trivial bound -/

/-- Some run of a solver has at least `n - 1` steps. -/
theorem size_le_of_run {a : BoundedViewAgent} {w : GraphWorld} (h : a.agent.ExploresReturn w) :
    ∃ T ∈ runLengths a.agent w, w.n ≤ T + 1 := by
  rcases a.agent.exists_maximal w with hinf | ⟨ρ, T, hr, hm⟩
  · exact (h.1 hinf).elim
  · refine ⟨T, ⟨ρ, hr⟩, ?_⟩
    have hv := (h.2 ρ T hr hm).2.2
    choose f hf hfv using hv
    have hinj : Function.Injective (fun v => (⟨f v, Nat.lt_succ_of_le (hf v)⟩ : Fin (T + 1))) := by
      intro u v huv
      have : f u = f v := congrArg Fin.val huv
      rw [← hfv u, ← hfv v, this]
    simpa using Fintype.card_le_of_injective _ hinj


/-- The time of a solver on a tree with `n` nodes is at least `n - 1`, if it is bounded. -/
theorem size_le_time {a : BoundedViewAgent} {w : TreeWorld}
    (h : model_recolourable_trees.Solves a w) (hb : model_recolourable_trees.timeBounded a w) :
    w.1.n ≤ model_recolourable_trees.time a w + 1 := by
  obtain ⟨T, hT, hn⟩ := size_le_of_run h
  obtain ⟨B, hB⟩ := hb
  have : T ≤ sSup (runLengths a.agent w.1) := le_csSup ⟨B, fun _ ⟨ρ, hr⟩ => hB ρ _ hr⟩ hT
  exact hn.trans (Nat.succ_le_succ this)

/-- the one-node tree -/
def oneNode : TreeWorld :=
  ⟨⟨1, ⊥, fun _ _ => .isFalse id, (SimpleGraph.IsTree.of_subsingleton).connected, 0⟩,
    SimpleGraph.IsTree.of_subsingleton⟩

/-- the agent with one colour that stops at once -/
def stopper : BoundedViewAgent := ⟨1, ⟨0, fun c _ => (c, .stop)⟩⟩

/-- **An algorithm that fails**: stopping at once solves exactly the one-node tree. -/
theorem stopper_solves_iff (w : TreeWorld) :
    model_recolourable_trees.Solves stopper w ↔ w.1.n = 1 := by
  have hno : ∀ c : ViewAgent.Conf (Fin 1) w.1, ¬ ∃ c', stopper.agent.Step c c' :=
    fun c => (ViewAgent.no_step_iff _ c).2 (Or.inl rfl)
  constructor
  · intro h
    obtain ⟨T, ⟨ρ, hr⟩, hT⟩ := size_le_of_run h
    have h0 : T = 0 := by
      by_contra hne
      exact hno _ ⟨_, hr.2 0 (Nat.pos_of_ne_zero hne)⟩
    have := w.1.start.pos
    omega
  · intro hn
    have : Subsingleton (Fin w.1.n) := by rw [hn]; infer_instance
    refine ⟨?_, fun ρ T _ _ => ⟨rfl, Subsingleton.elim _ _,
      fun v => ⟨0, Nat.zero_le _, Subsingleton.elim _ _⟩⟩⟩
    rintro ⟨ρ, hρ⟩
    exact hno _ ⟨_, (hρ 1).2 0 Nat.one_pos⟩

end RecolourableTrees

/-! ## The rows -/

/-- **The generated row `obligation_lb_Hiraoka2026Block_recolourable_trees_0` is false** (its statement
is written out here): one colour is enough on the one-node tree. -/
theorem lb_Hiraoka2026Block_recolourable_trees_0_false :
    ¬ Needs model_recolourable_trees (fun alg _ => model_recolourable_trees.colours alg) 3 :=
  fun h => h stopper oneNode trivial (show 1 < 3 by omega) ((stopper_solves_iff oneNode).2 rfl)

/-- **The trivial lower bound** (a remark of [Bojko2022Dual], p. 1): a solver needs time `Ω(n)`. -/
theorem lb_Bojko2022Dual_recolourable_trees_1_at_model :
    Claims.exploration_recolourable.obligation_lb_Bojko2022Dual_recolourable_trees_1
      model_recolourable_trees model_recolourable_trees_assumptions := by
  intro a hs
  refine ⟨1, one_pos, fun N => ⟨pathWorld N, trivial, Nat.le_succ N, ?_⟩⟩
  by_cases hb : model_recolourable_trees.timeBounded a (pathWorld N)
  · right
    have := size_le_time (hs _ trivial) hb
    show (pathWorld N).1.n ≤ 1 * _ + 1
    rw [one_mul]; exact this
  · exact Or.inl hb

/-- **[Hiraoka2026Block] Theorem 3 on trees**: three colours, no memory, time `O(n)`. -/
theorem Hiraoka2026Block_recolourable_trees_0_at_model :
    Claims.exploration_recolourable.obligation_Hiraoka2026Block_recolourable_trees_0
      model_recolourable_trees model_recolourable_trees_assumptions := by
  refine ⟨atc3, 4, ⟨oneNode, trivial, trivial⟩, fun _ _ => le_refl 3, fun _ _ => rfl,
    ⟨⟨4, fun w _ => ?_⟩, fun w _ => ⟨_, atc3_runsWithin w⟩⟩, fun w _ => atc3_explores w⟩
  have h1 : model_recolourable_trees.time atc3 w ≤ 4 * (w.1.n - 1) :=
    csSup_le ⟨0, fun _ => atc3.agent.start w.1, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      fun _ ⟨ρ, hr⟩ => atc3_runsWithin w ρ _ hr
  show model_recolourable_trees.time atc3 w ≤ 4 * w.1.n + 4
  omega

/-- The memory row has the same statement. -/
theorem optimal_memory_recolourable_trees_at_model :
    Claims.exploration_recolourable.obligation_optimal_memory_recolourable_trees
      model_recolourable_trees model_recolourable_trees_assumptions := Hiraoka2026Block_recolourable_trees_0_at_model

/-- **The time is `Θ(n)`.** -/
theorem optimal_time_recolourable_trees_at_model :
    Claims.exploration_recolourable.obligation_optimal_time_recolourable_trees
      model_recolourable_trees model_recolourable_trees_assumptions := by
  refine ⟨Hiraoka2026Block_recolourable_trees_0_at_model, fun a hs => ?_⟩
  obtain ⟨c, hc, hN⟩ := lb_Bojko2022Dual_recolourable_trees_1_at_model a fun w hw => hs w hw trivial
  exact ⟨c, hc, fun N => let ⟨w, h1, h2, h3⟩ := hN N; ⟨w, h1, trivial, h2, h3⟩⟩

/-- **[Hiraoka2026Block] Lemma 4** (p. 6): no agent with at most two colours explores the path of three
nodes from every start. -/
theorem Hiraoka2026Block_lemma4_at_model :
    QuestionOnT model_recolourable_trees IsPathThree .finite (.atMost fun _ => 2) .finite .finite := by
  rintro ⟨a, C, ⟨w, hw⟩, hc, -, -, hall⟩
  obtain ⟨s, hs⟩ := fails_on_pathThree a (hc w hw)
  exact hs (hall (pathThree s) ⟨⟨trivial, trivial⟩, isPathThree_pathThree s⟩)

/-- **Hence no agent with at most two colours explores every tree.** -/
theorem Hiraoka2026Block_lemma4_uniform_at_model :
    QuestionT model_recolourable_trees .finite (.atMost fun _ => 2) .finite .finite := by
  rintro ⟨a, C, ⟨w, hw⟩, hc, -, -, hall⟩
  obtain ⟨s, hs⟩ := fails_on_pathThree a (hc w hw)
  exact hs (hall (pathThree s) ⟨trivial, trivial⟩)

/-- ATC3 solves the path of three nodes, so the class of Lemma 4 is not empty and the goal can be met. -/
theorem RecolourableTrees.pathThree_met : QuestionOnT.Met model_recolourable_trees IsPathThree .finite :=
  ⟨atc3, 0, pathThree 0, ⟨trivial, trivial⟩, isPathThree_pathThree 0, atc3_explores _⟩

/-- **Three colours are enough and needed.** -/
theorem optimal_colours_recolourable_trees_at_model :
    Claims.exploration_recolourable.obligation_optimal_colours_recolourable_trees
      model_recolourable_trees model_recolourable_trees_assumptions := by
  refine ⟨⟨atc3, le_refl 3, ⟨oneNode, trivial⟩, fun w _ => atc3_explores w⟩, fun a hs => ?_⟩
  by_contra hlt
  obtain ⟨s, hw⟩ := fails_on_pathThree a (by have : a.palette < 3 := not_le.1 hlt; omega)
  exact hw (hs (pathThree s) trivial)

/-- **Row `obligation_lb_Hiraoka2026Block_recolourable_trees_0`** (uniform shape since 29 Dec 2026): Lemma 4. -/
theorem lb_Hiraoka2026Block_recolourable_trees_0_at_model :
    Claims.exploration_recolourable.obligation_lb_Hiraoka2026Block_recolourable_trees_0
      model_recolourable_trees model_recolourable_trees_assumptions :=
  Hiraoka2026Block_lemma4_uniform_at_model

end MobilityMatters.Survey.ExplorationRecolourable
