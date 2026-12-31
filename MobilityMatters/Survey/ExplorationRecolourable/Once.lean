module

public import MobilityMatters.Survey.ExplorationRecolourable.OnceBase
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.Once
public import MobilityMatters.Formalization.Previews.ExplorationRecolourable
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Once-colourable nodes on all graphs: `n` colours are enough and needed (hub task #6795)

HAND-WRITTEN.  The variant `once` of the family `exploration-recolourable`: one agent without memory on
a connected graph.  It sees the colour of its node and the colours of the neighbours, no port numbers,
and may colour a node only while the node is uncoloured.  It has to visit every node, return to its
start and stop.  It is not told `n`.  The source is [Bockenhauer2023Inports] (arXiv version).

## The model `model_once`

* `World = GraphWorld`: every finite connected simple graph with a start node, the one-node graph
  included.  Every algorithm admits every instance.
* `Algo = UniformAgent`: **one rule for all graphs**, from the colour of the node and the multiset of
  the colours of the neighbours to a new colour and either a colour to go to or a stop (p. 5).  The
  colours are the natural numbers, `0` is the uncoloured state `c₀`.  `Once`: only a node of colour `0`
  changes its colour (p. 5).  `NeverStays`: the paper has only a move or `Stop`.
* `Solves` (= `goal`) is `ViewAgent.ExploresReturn` (correctness, p. 6): over **all** choices of the
  adversary, no run is infinite, and every run that has ended has visited every node and has stopped at
  the start.
* `coloursAt a w`: the largest number of colours on the nodes of `w` in a run of `a`, over all runs,
  **`c₀` always counted**.  It is a true maximum (`Once.used_isGreatest`).  The paper does not count
  `c₀` (p. 6): its `n - 1` is `n` here.
* `colours a`: the supremum of `coloursAt a` over all instances.  **For every correct algorithm this is
  the junk value `0`** (`Once.colours_eq_zero`), since by Theorem 4 the numbers are unbounded.  The rows
  therefore read `coloursAt`.
* `time`: the number of moves of the longest run; `timeBounded`: the runs have a common bound.
* `bits = 0`: a `ViewAgent` has no state (p. 5, "no persistent memory").  `team = agents = 1`;
  `size = n`, `edges = m`, `degree`, `diameter`: of the graph.

**Deviations.**
* `PortColourModel.lean` asks a leaf with a `colours` row to take its agents from `BoundedViewAgent`.
  Here that would make Theorem 3 false: by Theorem 4 no agent with a finite palette is correct on all
  graphs.
* The paper forbids a rule that asks for a colour no neighbour has (p. 5).  Here the rule is allowed and
  the run fails.
* On the one-node graph line 2 of Algorithm 2 takes the maximum of an empty set and goes to a neighbour
  that does not exist.  Here DepthFirstSearch stops at a node without neighbours.

## Rows and theorems

| Source | Lean name | Status |
|---|---|---|
| [Bockenhauer2023Inports] Thm 3, p. 12 (Algorithm 2, p. 10): DepthFirstSearch is correct on every graph, with at most `n` colours (`c₀` included) | `Bockenhauer2023Inports_thm3_at_model` | PROVED |
| [Bockenhauer2023Inports] Thm 4, p. 15: every algorithm that is correct on all graphs uses, for every `n ≥ 1`, at least `n` colours (`c₀` included) on some graph with `n` nodes | `Bockenhauer2023Inports_thm4_at_model` | PROVED |
| generated row `obligation_Bockenhauer2023Inports_once_0` | `Bockenhauer2023Inports_once_0_at_model` | PROVED; the row leaves the time `finite` |
| generated row `obligation_optimal_memory_once` | `optimal_memory_once_at_model` | PROVED (same statement) |
| generated row `obligation_optimal_colours_once` (since 29 Dec 2026) | `optimal_colours_once_row_at_model` | PROVED (the statement of the preview) |
| preview row `Previews…obligation_optimal_colours_once`: exactly `n` | `optimal_colours_once_at_model` | PROVED (Theorems 3 and 4) |
| generated row `obligation_lb_Bockenhauer2023Inports_once_0` (uniform since 29 Dec 2026, over `coloursAt`) | `lb_Bockenhauer2023Inports_once_0_at_model` | PROVED |
| its earlier shape (`colours < n → ¬ Solves`, per instance) | `lb_Bockenhauer2023Inports_once_0_false`, `lb_Bockenhauer2023Inports_once_0_at_false` | FALSE; the negation is PROVED (see below) |
| generated `open_once_exploration_recolourable_0` (circumference) | none | NOT STATED (the generated text is `True`) |
| time of DepthFirstSearch: at most `2(n-1)` moves | `Once.dfs_runsWithin`, `Once.dfs_time_le` | PROVED; **ours**, the paper does not analyse the time; no row |
| an admitted instance, solved by DepthFirstSearch | `Once.path3` | PROVED |
| an algorithm that fails: stop at once (it solves only the one-node graph) | `Once.stopper_solves_iff` | PROVED |

**The earlier shape of the lower-bound row** is per instance: it says that an agent with fewer than `n` colours
fails on *every* graph with `n` nodes.  An agent with two colours that solves the path on three nodes
from the middle refutes it.  This refutes the shape of the row, not Theorem 4, which says that for every
`n` *some* graph needs `n` colours.  The negation is written out here, not through the generated name.

## The proof of Theorem 3

The invariant `DfsInv` keeps the path `s 1, …, s k` from the start to the agent.  Its nodes before the last
have the colours `1, …, k-1`; a coloured node off the path has no uncoloured neighbour, and its colour is
at least the number of every node of the path next to it; and `t + k + 1 = 2 · #visited`.

*What the printed proof leaves open.*  Lemma 3 (pp. 10-11) says that a repeated colour needs line 11; line 4
also goes back and repeats a colour.  That the neighbour chosen in line 4 is unique is not shown, and that a
run ends is assumed (Lemmas 4 and 5).  The invariant supplies all three; these additions are ours.

## The proof of Theorem 4

Let `c_1, c_2, …` (`Once.spine`) be the colours the agent gives along a path whose nodes have, when first
visited, the previous node and two uncoloured neighbours.  For a correct agent:
1. at a new node it goes to an uncoloured neighbour (`Once.side_move`, graph `Once.twins`);
2. the new colour is not `0` (`Once.side_ne_zero`, graph `Once.triangle`);
3. no colour is repeated (`Once.side_ne_spine`, graph `Once.merged`; it is the construction of the paper,
   where two nodes of one colour get a common neighbour, and it also covers adjacent nodes);
4. so on a path with one node adjacent to all of its nodes (`Once.fan`) the `n - 1` nodes of the path get
   different colours, and the last node is still uncoloured.

*The gap in the printed proof.*  P. 16 says "Without loss of generality `v_i` and `v_j` are not adjacent",
since otherwise all later nodes would get the colour of `v_j`.  This does not cover the last node of the
path: it has one uncoloured neighbour, not two, so another value of the rule colours it, and there is no
later node.  `Once.side_one_ne` (graph `Once.tail`) repairs this: in a row of nodes with one uncoloured
neighbour each, the colour would be repeated at the next node, and the node between never lets the agent
back.  **The repair is ours.**  Observation 12 (p. 12) replaces uncoloured neighbours by leaves; this
changes the run if one of them was visited before and left uncoloured.  It is used here only on the concrete
graphs above, where this does not happen.
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization OnceTrees

open Once

/-! ## The model -/

/-- **The model of the variant `once`** (see the module docstring).  `colours` is the junk value `0` for
every correct algorithm (`Once.colours_eq_zero`); the rows read `coloursAt`. -/
noncomputable def model_once : Model where
  assumptions := [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"),
    ("memory", "oblivious"), ("ports", "none"), ("recolouring", "once"),
    ("termination", "return"), ("view", "neighbours")]
  World := GraphWorld
  Algo := UniformAgent
  goal a w := a.1.ExploresReturn w
  Solves a w := a.1.ExploresReturn w
  team _ := 1
  size w := w.n
  edges w := w.m
  degree w := w.G.maxDegree
  agents _ := 1
  colours a := sSup (Set.range (used a.1))
  coloursAt a w := used a.1 w
  bits _ _ := 0
  time a w := sSup (runLengths a.1 w)
  timeBounded a w := ∃ B, a.1.RunsWithin w B
  diameter w := w.D

theorem model_once_assumptions : model_once.assumptions = Claims.exploration_recolourable.assumptions_once := rfl

namespace Once

/-! ## Theorem 4: the adversary -/

/-- What the agent does at the `k`-th node of a path all of whose nodes have, at the first visit,
the previous node and two uncoloured neighbours: the new colour `c_(k+1)` and the action. -/
def spine (a : ViewAgent ℕ) : ℕ → ℕ × ViewAct ℕ
  | 0 => a.rule 0 (([0, 0] : List ℕ) : Multiset ℕ)
  | k + 1 => a.rule 0 (([(spine a k).1, 0, 0] : List ℕ) : Multiset ℕ)

/-- what the agent does at an uncoloured node with a neighbour of colour `c` and `r` uncoloured
neighbours -/
def side (a : ViewAgent ℕ) (c r : ℕ) : ℕ × ViewAct ℕ :=
  a.rule 0 ((c :: List.replicate r 0 : List ℕ) : Multiset ℕ)

theorem side_two (a : ViewAgent ℕ) (k : ℕ) : side a (spine a k).1 2 = spine a (k + 1) := rfl

/-- the agent colours the `k`-th node and goes to an uncoloured neighbour -/
def Good (a : ViewAgent ℕ) (k : ℕ) : Prop := (spine a k).1 ≠ 0 ∧ (spine a k).2 = .move 0

/-- correct on every graph -/
def Correct (a : ViewAgent ℕ) : Prop := ∀ w, a.ExploresReturn w

variable {a : ViewAgent ℕ}

/-- `NumGraph.finish` for the agents of this variant, with the new colouring spelt out. -/
theorem trap (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a)
    (G : NumGraph) (S : ℕ → (ℕ → ℕ) → Set ℕ → Prop)
    (hs : ∀ p g H q, p < G.N → S p g H → G.CanGo a ⟨p, g, H⟩ q → ∀ g' : ℕ → ℕ,
      g' p = (a.rule (g p) (G.view g p)).1 → (∀ u, u ≠ p → g' u = g u) →
      (g p ≠ 0 → g' p = g p) → ∃ q', G.CanGo a ⟨p, g, H⟩ q' ∧ S q' g' (insert q' H))
    {p : ℕ} {g : ℕ → ℕ} {H : Set ℕ} (hr : G.Reach a ⟨p, g, H⟩) (hS : S p g H) :
    ∃ p g H, S p g H ∧ p = 0 ∧ (a.rule (g p) (G.view g p)).2 = .stop ∧ ∀ v < G.N, v ∈ H := by
  obtain ⟨⟨p, g, H⟩, h1, h2, h3, h4⟩ := NumGraph.finish hstay (h G.world)
    (fun x => S x.pos x.col x.vis) (by
      rintro ⟨p, g, H⟩ hp hS ⟨q, hq⟩
      exact hs p g H q hp hS hq _ (Function.update_self _ _ _)
        (fun u hu => Function.update_of_ne hu _ _)
        (fun hg => (Function.update_self _ _ _).trans (honce _ _ (h0 ▸ hg)))) hr hS
  exact ⟨p, g, H, h1, h2, h3, h4⟩

/-- **The walk along the path** `x 0, x 1, …, x K`: every node `x k`, `k < K`, has the neighbours
`x (k-1)`, `x (k+1)` and one more node `y k` off the path. -/
theorem walk (h0 : a.init = 0) (honce : a.Once) (G : NumGraph) (x y : ℕ → ℕ) (K : ℕ)
    (hx0 : x 0 = 0) (hinj : ∀ j k, j ≤ K → k ≤ K → x j = x k → j = k)
    (hy : ∀ k < K, ∀ j ≤ K, y k ≠ x j)
    (hn0 : 0 < K → ∀ u, (u < G.N ∧ G.Adj (x 0) u) ↔ u = x 1 ∨ u = y 0)
    (hn : ∀ k, k + 1 < K → ∀ u, (u < G.N ∧ G.Adj (x (k + 1)) u) ↔
      u = x k ∨ u = x (k + 2) ∨ u = y (k + 1))
    (hg : ∀ k < K, (spine a k).2 = .move 0) :
    ∀ k ≤ K, ∃ g H, G.Reach a ⟨x k, g, H⟩ ∧ (∀ j < k, g (x j) = (spine a j).1) ∧
      (∀ v, (∀ j < k, v ≠ x j) → g v = 0) ∧ ∀ v ∈ H, ∃ j ≤ k, v = x j := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, {0}, ?_, fun j hj => by omega, fun _ _ => rfl,
      fun v hv => ⟨0, le_rfl, hv.trans hx0.symm⟩⟩
    have : (⟨x 0, fun _ => 0, {0}⟩ : NumGraph.St ℕ) = NumGraph.init a := by
      rw [hx0]; unfold NumGraph.init; rw [h0]
    rw [this]; exact .refl
  | succ k ih =>
    intro hk
    obtain ⟨g, H, hr, hc, hz, hH⟩ := ih (by omega)
    have hne : ∀ j < k, x k ≠ x j := fun j hj h => by
      have := hinj k j (by omega) (by omega) h; omega
    have hgk : g (x k) = 0 := hz _ hne
    have hnext : g (x (k + 1)) = 0 := hz _ fun j hj h => by
      have := hinj (k + 1) j (by omega) (by omega) h; omega
    have hyk : g (y k) = 0 := hz _ fun j hj => hy k (by omega) j (by omega)
    have hadj : x (k + 1) < G.N ∧ G.Adj (x k) (x (k + 1)) := by
      cases k with
      | zero => exact (hn0 (by omega) _).2 (Or.inl rfl)
      | succ k => exact (hn k (by omega) _).2 (Or.inr (Or.inl rfl))
    have hrule : a.rule (g (x k)) (G.view g (x k)) = spine a k := by
      rw [hgk]
      cases k with
      | zero =>
        rw [view_two G g (x 1) (y 0) (hy 0 (by omega) 1 (by omega)).symm (hn0 (by omega)), hyk, hnext]
        rfl
      | succ k =>
        have h1 : x k ≠ x (k + 2) := fun h => by
          have := hinj k (k + 2) (by omega) (by omega) h; omega
        rw [view_three G g (x k) (x (k + 2)) (y (k + 1)) h1 (hy (k + 1) (by omega) k (by omega)).symm
          (hy (k + 1) (by omega) (k + 2) (by omega)).symm (hn k (by omega)), hyk, hnext,
          hc k (by omega)]
        rfl
    have hgo : G.CanGo a ⟨x k, g, H⟩ (x (k + 1)) := by
      refine ⟨hadj.1, hadj.2, ?_⟩
      show (a.rule (g (x k)) (G.view g (x k))).2 = .move (g (x (k + 1)))
      rw [hrule, hnext]; exact hg k (by omega)
    obtain ⟨g', hr', hself, hoth, -⟩ := reach_next h0 honce hr hgo
    rw [hrule] at hself
    refine ⟨g', _, hr', fun j hj => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases hjk : j = k
      · subst hjk; exact hself
      · rw [hoth _ (hne j (by omega)).symm]; exact hc j (by omega)
    · rw [hoth v (hv k (by omega))]; exact hz v fun j hj => hv j (by omega)
    · rcases hv with hv | hv
      · exact ⟨k + 1, le_rfl, hv⟩
      · obtain ⟨j, hj, h⟩ := hH v hv
        exact ⟨j, by omega, h⟩

/-- **The walk along a comb**: the path is `0, 2, 4, …`, and `2k` has the pendant node `2k+1`. -/
theorem walk_comb (h0 : a.init = 0) (honce : a.Once) (G : NumGraph) (K : ℕ)
    (hn : ∀ k < K, ∀ u, (u < G.N ∧ G.Adj (2 * k) u) ↔
      (u + 2 = 2 * k ∨ u = 2 * k + 2 ∨ u = 2 * k + 1))
    (hg : ∀ k < K, (spine a k).2 = .move 0) :
    ∃ g H, G.Reach a ⟨2 * K, g, H⟩ ∧ (∀ k < K, g (2 * k) = (spine a k).1) ∧
      (∀ v, (v % 2 = 1 ∨ 2 * K ≤ v) → g v = 0) ∧ ∀ v ∈ H, v % 2 = 0 ∧ v ≤ 2 * K := by
  obtain ⟨g, H, h1, h2, h3, h4⟩ := walk h0 honce G (fun k => 2 * k) (fun k => 2 * k + 1) K rfl
    (fun j k _ _ h => by omega) (fun k _ j _ => by omega)
    (fun hK u => by rw [hn 0 hK u]; omega) (fun k hk u => by rw [hn (k + 1) hk u]; omega) hg K le_rfl
  refine ⟨g, H, h1, h2, fun v hv => h3 v fun j hj => by omega, fun v hv => ?_⟩
  obtain ⟨j, hj, rfl⟩ := h4 v hv
  omega

/-! ### Step 1: at a new node the agent goes to an uncoloured neighbour -/

/-- The comb up to `2i`; the two last neighbours `2i+1`, `2i+2` of `2i` have `r` leaves each. -/
def twins (i r : ℕ) : NumGraph where
  N := 2 * i + 3 + 2 * r
  E u v := (u % 2 = 0 ∧ u ≤ 2 * i ∧ (v = u + 1 ∨ v = u + 2)) ∨
    ((u = 2 * i + 1 ∨ u = 2 * i + 2) ∧ v % 2 = u % 2)
  pos := by omega
  down v h0 hv := by
    by_cases h : v ≤ 2 * i + 2
    · exact ⟨2 * ((v - 1) / 2), by omega, by omega⟩
    · by_cases h' : v % 2 = 1
      · exact ⟨2 * i + 1, by omega, by omega⟩
      · exact ⟨2 * i + 2, by omega, by omega⟩

theorem twins_adj {i r : ℕ} {u v : ℕ} : (twins i r).Adj u v ↔ (u < v ∧ ((u % 2 = 0 ∧ u ≤ 2 * i ∧ (v = u + 1 ∨ v = u + 2)) ∨
      ((u = 2 * i + 1 ∨ u = 2 * i + 2) ∧ v % 2 = u % 2))) ∨
    (v < u ∧ ((v % 2 = 0 ∧ v ≤ 2 * i ∧ (u = v + 1 ∨ u = v + 2)) ∨
      ((v = 2 * i + 1 ∨ v = 2 * i + 2) ∧ u % 2 = v % 2))) := Iff.rfl

theorem twins_N {i r : ℕ} : (twins i r).N = 2 * i + 3 + 2 * r := rfl

theorem twins_view {i r : ℕ} (hr : r = 1 ∨ r = 2) {g : ℕ → ℕ} {p : ℕ}
    (hp : p = 2 * i + 1 ∨ p = 2 * i + 2) (hg : ∀ u, u % 2 = p % 2 → 2 * i + 2 < u → g u = 0) :
    (twins i r).view g p = ((g (2 * i) :: List.replicate r 0 : List ℕ) : Multiset ℕ) := by
  rcases hr with rfl | rfl
  · rw [view_two (twins i 1) g (2 * i) (p + 2) (by omega) 
        (fun u => by rw [twins_adj, twins_N]; omega)]
    simp [hg (p + 2) (by omega) (by omega)]
  · rw [view_three (twins i 2) g (2 * i) (p + 2) (p + 4) (by omega) (by omega) (by omega) 
        (fun u => by rw [twins_adj, twins_N]; omega)]
    simp [hg (p + 2) (by omega) (by omega), hg (p + 4) (by omega) (by omega)]

/-- The invariant of the adversary in step 1; `c` is the colour of `2i`, and `d` the one its two last
neighbours get. -/
structure TwinInv (i c d p : ℕ) (g : ℕ → ℕ) (H : Set ℕ) : Prop where
  /-- the colour of `2i` -/
  base : g (2 * i) = c
  /-- the leaves of `2i+1` are never visited -/
  leaves : ∀ u, u % 2 = 1 → 2 * i + 2 < u → g u = 0 ∧ u ∉ H
  /-- so the agent is not there -/
  off : p % 2 = 1 → p ≤ 2 * i + 1
  /-- the agent is at `2i+1` only while that node is uncoloured, and after `2i+2` was coloured -/
  first : p = 2 * i + 1 → g (2 * i + 1) = 0 ∧ (d ≠ 0 → g (2 * i + 2) ≠ 0)
  /-- if `2i+1` has a colour, `2i+2` has the same -/
  same : g (2 * i + 1) = 0 ∨ (g (2 * i + 1) = d ∧ g (2 * i + 2) = d)
  /-- the colour of `2i+2` -/
  col : d ≠ 0 → g (2 * i + 2) = 0 ∨ g (2 * i + 2) = d
  /-- before `2i+2` is coloured its leaves are not visited -/
  fresh : d ≠ 0 → g (2 * i + 2) = 0 → (∀ u, u % 2 = 0 → 2 * i + 2 < u → g u = 0) ∧
    ¬ (p % 2 = 0 ∧ 2 * i + 2 < p)

set_option maxHeartbeats 1000000 in
/-- The adversary keeps the invariant. -/
theorem TwinInv.step {i r c p q : ℕ} {g g' : ℕ → ℕ} {H : Set ℕ} (hr : r = 1 ∨ r = 2) (hci : c ≠ 0)
    (hα : (side a c r).2 ≠ .move 0) (hp : p < (twins i r).N)
    (hS : TwinInv i c (side a c r).1 p g H) (hq : (twins i r).CanGo a ⟨p, g, H⟩ q)
    (hself : g' p = (a.rule (g p) ((twins i r).view g p)).1) (hoth : ∀ u, u ≠ p → g' u = g u)
    (hkeep : g p ≠ 0 → g' p = g p) :
    ∃ q', (twins i r).CanGo a ⟨p, g, H⟩ q' ∧ TwinInv i c (side a c r).1 q' g' (insert q' H) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hS
  obtain ⟨hqN, hadj, hact⟩ := id hq
  change (twins i r).Adj p q at hadj
  change (a.rule (g p) ((twins i r).view g p)).2 = .move (g q) at hact
  rw [twins_adj] at hadj; change q < _ at hqN; rw [twins_N] at hqN hp
  have hodd : ∀ q', q' % 2 = 0 ∨ q' ≤ 2 * i + 1 → ∀ u, u % 2 = 1 → 2 * i + 2 < u →
      g' u = 0 ∧ u ∉ insert q' H := fun q' hq' u h1 h2 => by
    refine ⟨(hoth u ?_).trans (s2 u h1 h2).1, ?_⟩
    · rintro rfl; have := s3 h1; omega
    · rintro (h | h)
      · omega
      · exact (s2 u h1 h2).2 h
  have hgo := hodd q
  have hview : g p = 0 → (p = 2 * i + 1 ∨ p = 2 * i + 2) →
      (∀ u, u % 2 = p % 2 → 2 * i + 2 < u → g u = 0) →
      g' p = (side a c r).1 ∧ q = 2 * i := by
    intro h1 h2 h3
    rw [h1, twins_view hr h2 h3, s1] at hself hact
    refine ⟨hself, ?_⟩
    by_contra hne
    rw [h3 q (by omega) (by omega)] at hact
    exact hα hact
  generalize (side a c r).1 = d at *
  by_cases hp0 : p = 2 * i
  · subst hp0
    have e0 := hkeep (by omega)
    have e1 := hoth (2 * i + 1) (by omega)
    have e2 := hoth (2 * i + 2) (by omega)
    have e3 : d ≠ 0 → g' (2 * i + 2) = 0 → ∀ u, u % 2 = 0 → 2 * i + 2 < u → g' u = 0 :=
      fun h1 h2 u h3 h4 => (hoth u (by omega)).trans ((s7 h1 (by omega)).1 u h3 h4)
    clear s7 s4 s3 s2 hview hself hkeep
    by_cases hq1 : q = 2 * i + 1 ∧ g (2 * i + 2) = g (2 * i + 1)
    · obtain ⟨rfl, hsame⟩ := hq1
      exact ⟨2 * i + 2, canGo_mk (by rw [twins_N]; omega) (twins_adj.2 (by omega))
        (by rw [hsame]; exact hact),
        ⟨by omega, hodd _ (by omega), by omega, by omega, by omega, by omega,
          fun h1 h2 => ⟨e3 h1 h2, by omega⟩⟩⟩
    · exact ⟨q, hq, ⟨by omega, hgo (by omega), by omega, by omega, by omega, by omega,
        fun h1 h2 => ⟨e3 h1 h2, by omega⟩⟩⟩
  refine ⟨q, hq, ?_⟩
  have e0 := hoth (2 * i) (by omega)
  by_cases hp1 : p = 2 * i + 1
  · have e2 := hoth (2 * i + 2) (by omega)
    obtain ⟨h4, h4'⟩ := s4 hp1
    obtain ⟨e1, rfl⟩ := hview (by rw [hp1]; exact h4) (Or.inl hp1)
      (fun u h1 h2 => (s2 u (by omega) h2).1)
    rw [hp1] at e1
    exact ⟨by omega, hgo (by omega), by omega, by omega, by omega, by omega, fun h1 h2 => by omega⟩
  have e1 := hoth (2 * i + 1) (by omega)
  by_cases hp2 : p = 2 * i + 2
  · by_cases hd0 : d = 0
    · exact ⟨by omega, hgo (by omega), by omega, by omega, by omega, by omega,
        fun h1 => (h1 hd0).elim⟩
    · have e2 : g' (2 * i + 2) = d := by
        by_cases hg0 : g (2 * i + 2) = 0
        · rw [← hp2]
          exact (hview (by rw [hp2]; exact hg0) (Or.inr hp2)
            (fun u h1 h2 => (s7 hd0 hg0).1 u (by omega) h2)).1
        · rw [← hp2, hkeep (by rw [hp2]; exact hg0), hp2]
          exact (s6 hd0).resolve_left hg0
      have h5 : g (2 * i + 1) = 0 ∨ g (2 * i + 1) = d := by omega
      exact ⟨by omega, hgo (by omega), by omega, by omega, by omega, by omega,
        fun h1 h2 => by omega⟩
  have e2 := hoth (2 * i + 2) (by omega)
  refine ⟨by omega, hgo (by omega), by omega, by omega, by omega, by omega, fun h1 h2 => ?_⟩
  have h3 := s7 h1 (by omega)
  exact ⟨fun u h4 h5 => (hoth u (by omega)).trans (h3.1 u h4 h5), by omega⟩

/-- **Step 1.**  Otherwise the agent goes back to the previous node.  That node gets two equal
neighbours, and the adversary never lets the leaves of the second one be visited. -/
theorem side_move (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a)
    {i r : ℕ} (hr : r = 1 ∨ r = 2) (hg : ∀ k ≤ i, Good a k) :
    (side a (spine a i).1 r).2 = .move 0 := by
  by_contra hα
  obtain ⟨g, H, hreach, hc, hz, hH⟩ := walk_comb h0 honce (twins i r) (i + 1)
    (fun k hk u => by rw [twins_adj, twins_N]; omega) (fun k hk => (hg k (by omega)).2)
  obtain ⟨p, g, H, hS, -, -, huniv⟩ := trap h0 honce hstay h (twins i r)
    (TwinInv i (spine a i).1 (side a (spine a i).1 r).1)
    (fun p g H q hp hS hq g' h1 h2 h3 => hS.step hr (hg i le_rfl).1 hα hp hq h1 h2 h3)
    hreach ⟨hc i (by omega), fun u h1 h2 => ⟨hz u (by omega), fun hu => by have := hH u hu; omega⟩,
      by omega, by omega, Or.inl (hz _ (by omega)), fun _ => Or.inl (hz _ (by omega)),
      fun _ _ => ⟨fun u h1 h2 => hz u (by omega), by omega⟩⟩
  exact (hS.leaves (2 * i + 3) (by omega) (by omega)).2 (huniv _ (by rw [twins_N]; omega))

/-! ### Step 2: the agent colours a new node -/

/-- The comb up to `2i`; its two last neighbours are adjacent, and for `r = 2` they have one more
common neighbour. -/
def triangle (i r : ℕ) : NumGraph where
  N := 2 * i + 2 + r
  E u v := (u % 2 = 0 ∧ u ≤ 2 * i ∧ (v = u + 1 ∨ v = u + 2)) ∨
    (u = 2 * i + 1 ∧ (v = 2 * i + 2 ∨ v = 2 * i + 3)) ∨ (2 * i + 2 ≤ u ∧ v = u + 1)
  pos := by omega
  down v h0 hv := by
    by_cases h : v ≤ 2 * i + 2
    · exact ⟨2 * ((v - 1) / 2), by omega, by omega⟩
    · exact ⟨v - 1, by omega, by omega⟩

theorem triangle_adj {i r : ℕ} {u v : ℕ} : (triangle i r).Adj u v ↔ (u < v ∧ ((u % 2 = 0 ∧ u ≤ 2 * i ∧ (v = u + 1 ∨ v = u + 2)) ∨
      (u = 2 * i + 1 ∧ (v = 2 * i + 2 ∨ v = 2 * i + 3)) ∨ (2 * i + 2 ≤ u ∧ v = u + 1))) ∨
    (v < u ∧ ((v % 2 = 0 ∧ v ≤ 2 * i ∧ (u = v + 1 ∨ u = v + 2)) ∨
      (v = 2 * i + 1 ∧ (u = 2 * i + 2 ∨ u = 2 * i + 3)) ∨ (2 * i + 2 ≤ v ∧ u = v + 1))) := Iff.rfl

theorem triangle_N {i r : ℕ} : (triangle i r).N = 2 * i + 2 + r := rfl

/-- **Step 2.**  Otherwise the adversary leads the agent to and fro between two uncoloured nodes. -/
theorem side_ne_zero (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a)
    {i r : ℕ} (hr : r = 1 ∨ r = 2) (hg : ∀ k ≤ i, Good a k) :
    (side a (spine a i).1 r).1 ≠ 0 := by
  intro hzero
  have hmove := side_move h0 honce hstay h hr hg
  obtain ⟨g, H, hreach, hc, hz, hH⟩ := walk_comb h0 honce (triangle i r) (i + 1)
    (fun k hk u => by rw [triangle_adj, triangle_N]; omega) (fun k hk => (hg k (by omega)).2)
  have hc := hc i (by omega)
  generalize (spine a i).1 = c at *
  have hrule : ∀ p g, (p = 2 * i + 1 ∨ p = 2 * i + 2) → g (2 * i) = c → g (2 * i + 1) = 0 →
      g (2 * i + 2) = 0 → g (2 * i + 3) = 0 →
      a.rule (g p) ((triangle i r).view g p) = side a c r := by
    intro p g hp s1 s2 s3 s4
    have hgp : g p = 0 := by rcases hp with rfl | rfl <;> assumption
    have hgo : g (4 * i + 3 - p) = 0 := by
      rcases hp with rfl | rfl
      · rwa [show 4 * i + 3 - (2 * i + 1) = 2 * i + 2 by omega]
      · rwa [show 4 * i + 3 - (2 * i + 2) = 2 * i + 1 by omega]
    rw [hgp]
    rcases hr with rfl | rfl
    · rw [view_two (triangle i 1) g (2 * i) (4 * i + 3 - p) (by omega) 
        (fun u => by rw [triangle_adj, triangle_N]; omega)]
      rw [s1, hgo]; rfl
    · rw [view_three (triangle i 2) g (2 * i) (4 * i + 3 - p) (2 * i + 3) (by omega) (by omega) (by omega) 
        (fun u => by rw [triangle_adj, triangle_N]; omega)]
      rw [s1, hgo, s4]; rfl
  obtain ⟨p, g, H, ⟨s0, s1, s2, s3, s4⟩, -, hstop, -⟩ := trap h0 honce hstay h (triangle i r)
    (fun p g _ => (p = 2 * i + 1 ∨ p = 2 * i + 2) ∧ g (2 * i) = c ∧ g (2 * i + 1) = 0 ∧
      g (2 * i + 2) = 0 ∧ g (2 * i + 3) = 0) (by
    rintro p g H q hp ⟨s0, s1, s2, s3, s4⟩ hq g' hself hoth -
    have hR := hrule p g s0 s1 s2 s3 s4
    rw [hR, hzero] at hself
    have e1 := hoth (2 * i) (by omega)
    have e4 := hoth (2 * i + 3) (by omega)
    rcases s0 with rfl | rfl
    · have e2 := hoth (2 * i + 2) (by omega)
      refine ⟨2 * i + 2, canGo_mk (by rw [triangle_N]; omega) (triangle_adj.2 (by omega)) ?_, by omega, by omega, by omega, by omega,
        by omega⟩
      show (a.rule _ _).2 = .move (g (2 * i + 2))
      rw [hR, s3]; exact hmove
    · have e2 := hoth (2 * i + 1) (by omega)
      refine ⟨2 * i + 1, canGo_mk (by rw [triangle_N]; omega) (triangle_adj.2 (by omega)) ?_, by omega, by omega, by omega, by omega,
        by omega⟩
      show (a.rule _ _).2 = .move (g (2 * i + 1))
      rw [hR, s2]; exact hmove)
    hreach ⟨by omega, hc, hz _ (by omega), hz _ (by omega), hz _ (by omega)⟩
  rw [hrule p g s0 s1 s2 s3 s4, hmove] at hstop
  cases hstop

/-- the triangle -/
def three : NumGraph where
  N := 3
  E _ _ := True
  pos := by omega
  down v h0 _ := ⟨0, h0, trivial⟩

theorem three_adj {u v : ℕ} : three.Adj u v ↔ u ≠ v :=
  ⟨fun h => by rcases h with h | h <;> have := h.1 <;> omega,
    fun h => (lt_or_gt_of_ne h).imp (⟨·, trivial⟩) (⟨·, trivial⟩)⟩

theorem three_N : three.N = 3 := rfl

/-- Steps 1 and 2 at the start node. -/
theorem good_zero (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a) :
    Good a 0 := by
  have hreach : three.Reach a ⟨0, fun _ => 0, {0}⟩ := by
    have : (⟨0, fun _ => 0, {0}⟩ : NumGraph.St ℕ) = NumGraph.init a := by
      unfold NumGraph.init; rw [h0]
    rw [this]; exact .refl
  have hrule : ∀ p g, p < 2 → g 0 = 0 → g 1 = 0 → g 2 = 0 →
      a.rule (g p) (three.view g p) = spine a 0 := by
    intro p g hp s0 s1 s2
    have hgp : g p = 0 := by obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
                             all_goals assumption
    have hgo : g (1 - p) = 0 := by obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
                                   all_goals assumption
    rw [hgp, view_two three g (1 - p) (2) (by omega) 
        (fun u => by rw [three_adj, three_N]; omega)]
    rw [hgo, s2]; rfl
  have hmove : (spine a 0).2 = .move 0 := by
    obtain ⟨q, -, -, hact⟩ := NumGraph.must_move hstay (h three.world) hreach (v := 1)
      (by rw [three_N]; omega) (by simp)
    rw [← hrule 0 (fun _ => 0) (by omega) rfl rfl rfl]; exact hact
  refine ⟨fun hzero => ?_, hmove⟩
  obtain ⟨p, g, H, ⟨s, s0, s1, s2⟩, -, hstop, -⟩ := trap h0 honce hstay h three
    (fun p g _ => p < 2 ∧ g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0) (by
    rintro p g H q hp ⟨s, s0, s1, s2⟩ hq g' hself hoth -
    have hR := hrule p g s s0 s1 s2
    rw [hR, hzero] at hself
    have hz : ∀ u, g u = 0 → g' u = 0 := fun u hu => by
      by_cases hup : u = p
      · rw [hup]; exact hself
      · rw [hoth u hup]; exact hu
    refine ⟨1 - p, canGo_mk (by rw [three_N]; omega) (three_adj.2 (by omega)) ?_,
      by omega, hz 0 s0, hz 1 s1, hz 2 s2⟩
    show (a.rule _ _).2 = .move (g (1 - p))
    have hgo : g (1 - p) = 0 := by obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
                                   all_goals assumption
    rw [hR, hgo]; exact hmove) hreach ⟨by omega, rfl, rfl, rfl⟩
  rw [hrule p g s s0 s1 s2, hmove] at hstop
  cases hstop

/-- **Steps 1 and 2 along the whole path.** -/
theorem good_all (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a) :
    ∀ k, Good a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => exact good_zero h0 honce hstay h
    | succ k =>
      have hg : ∀ j ≤ k, Good a j := fun j hj => ih j (by omega)
      exact ⟨side_ne_zero h0 honce hstay h (Or.inr rfl) hg,
        side_move h0 honce hstay h (Or.inr rfl) hg⟩

/-! ### Step 3: no colour is repeated -/

/-- The comb up to `2j`, with the pendant node `2i+1` also adjacent to `2j`.  The node `2j` has its
own pendant node for `r = 2` only. -/
def merged (i j r : ℕ) (hr : 0 < r) : NumGraph where
  N := 2 * j + r
  E u v := (u % 2 = 0 ∧ (v = u + 1 ∨ v = u + 2)) ∨ (u = 2 * i + 1 ∧ v = 2 * j)
  pos := by omega
  down v h0 hv := ⟨2 * ((v - 1) / 2), by omega, by omega⟩

theorem merged_adj {i j r : ℕ} {hr : 0 < r} {u v : ℕ} : (merged i j r hr).Adj u v ↔ (u < v ∧ ((u % 2 = 0 ∧ (v = u + 1 ∨ v = u + 2)) ∨
      (u = 2 * i + 1 ∧ v = 2 * j))) ∨
    (v < u ∧ ((v % 2 = 0 ∧ (u = v + 1 ∨ u = v + 2)) ∨
      (v = 2 * i + 1 ∧ u = 2 * j))) := Iff.rfl

theorem merged_N {i j r : ℕ} {hr : 0 < r} : (merged i j r hr).N = 2 * j + r := rfl

/-- **Step 3**: the new colour at the `j`-th node is not that of the `i`-th.  Otherwise the common
neighbour of the two nodes sees one colour twice, and the adversary leads the agent from it to the
`i`-th node.  There the agent always does the same.  If it can go forward, it never gets back to the
start; if not, the pendant node `2i+3` is never visited. -/
theorem side_ne_spine (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a)
    {i j r : ℕ} (hij : i ≤ j) (hr : (r = 1 ∧ i < j) ∨ r = 2) :
    (side a (spine a j).1 r).1 ≠ (spine a i).1 := by
  intro heq
  have hr0 : 0 < r := by omega
  have good := good_all h0 honce hstay h
  have hmove := side_move h0 honce hstay h (i := j) (r := r) (by omega) fun k _ => good k
  obtain ⟨G, hAdj, hNG⟩ : ∃ G : NumGraph, (∀ u v, G.Adj u v ↔ (u < v ∧ ((u % 2 = 0 ∧
      (v = u + 1 ∨ v = u + 2)) ∨ (u = 2 * i + 1 ∧ v = 2 * (j + 1)))) ∨ (v < u ∧ ((v % 2 = 0 ∧
      (u = v + 1 ∨ u = v + 2)) ∨ (v = 2 * i + 1 ∧ u = 2 * (j + 1))))) ∧ G.N = 2 * (j + 1) + r :=
    ⟨merged i (j + 1) r hr0, fun _ _ => merged_adj, merged_N⟩
  obtain ⟨g, H, hreach, hc, hz, hH⟩ := walk_comb h0 honce G (j + 1)
    (fun k hk u => by rw [hAdj, hNG]; omega) (fun k _ => (good k).2)
  -- the `j`-th node is coloured, and the agent goes to the common neighbour
  have hrule : a.rule (g (2 * (j + 1))) (G.view g (2 * (j + 1))) = side a (spine a j).1 r := by
    rw [hz _ (Or.inr le_rfl)]
    have e1 := hc j (by omega)
    have e2 := hz (2 * i + 1) (by omega)
    have e3 := hz (2 * j + 3) (by omega)
    obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
    · rw [view_two G g (2 * j) (2 * i + 1) (by omega) 
        (fun u => by rw [hAdj, hNG]; omega)]
      rw [e1, e2]; rfl
    · rw [view_three G g (2 * j) (2 * i + 1) (2 * j + 3) (by omega) (by omega) (by omega) 
        (fun u => by rw [hAdj, hNG]; omega)]
      rw [e1, e2, e3]; rfl
  obtain ⟨g1, hreach1, hself1, hoth1, -⟩ := reach_next h0 honce (q := 2 * i + 1) hreach
    (canGo_mk (by rw [hNG]; omega) ((hAdj _ _).2 (by omega))
      (by rw [hrule, hz _ (by omega)]; exact hmove))
  rw [hrule, heq] at hself1
  have hi1 : g1 (2 * i) = (spine a i).1 := (hoth1 _ (by omega)).trans (hc i (by omega))
  have hl1 : g1 (2 * i + 1) = 0 := (hoth1 _ (by omega)).trans (hz _ (by omega))
  have hne1 : ∀ u, u % 2 = 0 → u ≤ 2 * (j + 1) → g1 u ≠ 0 := by
    intro u h1 h2
    by_cases hu : u = 2 * (j + 1)
    · rw [hu, hself1]; exact (good i).1
    · rw [hoth1 u hu, show u = 2 * (u / 2) by omega, hc (u / 2) (by omega)]; exact (good _).1
  -- the view at the common neighbour
  have hview : ∀ g : ℕ → ℕ, g (2 * i) = (spine a i).1 → g (2 * (j + 1)) = (spine a i).1 →
      G.view g (2 * i + 1) = (([(spine a i).1, (spine a i).1] : List ℕ) : Multiset ℕ) := by
    intro g h1 h2
    rw [view_two G g (2 * i) (2 * (j + 1)) (by omega) 
        (fun u => by rw [hAdj, hNG]; omega)]
    rw [h1, h2]
  -- the adversary leads the agent to the `i`-th node
  have hfree : 2 * i + 3 ∉ insert (2 * i + 1) H := by
    rintro (h | h)
    · omega
    · have := hH _ h; omega
  have hN : 2 * i + 3 < G.N := by rw [hNG]; omega
  obtain ⟨q, hqN, hqadj, hqact⟩ := NumGraph.must_move hstay (h G.world) hreach1 hN hfree
  have hqc : g1 q = g1 (2 * i) := by
    obtain rfl | rfl : q = 2 * i ∨ q = 2 * (j + 1) := by
      have := (hAdj _ _).1 hqadj; change q < G.N at hqN; dsimp only at this; omega
    · rfl
    · rw [hself1, hi1]
  obtain ⟨g2, hreach2, hself2, hoth2, -⟩ := reach_next h0 honce (q := 2 * i) hreach1
    (canGo_mk (by omega) ((hAdj _ _).2 (by omega)) (by rw [← hqc]; exact hqact))
  have hi2 : g2 (2 * i) = (spine a i).1 := (hoth2 _ (by omega)).trans hi1
  have hj2 : g2 (2 * (j + 1)) = (spine a i).1 := (hoth2 _ (by omega)).trans hself1
  rw [hl1, hview g1 hi1 hself1] at hself2
  have hne2 : ∀ u, u % 2 = 0 → u ≤ 2 * (j + 1) → g2 u ≠ 0 := fun u h1 h2 => by
    rw [hoth2 u (by omega)]; exact hne1 u h1 h2
  -- from now on the colours of the path and of the common neighbour do not change
  let Fr : (ℕ → ℕ) → Prop := fun g =>
    (∀ u, u % 2 = 0 → u ≤ 2 * (j + 1) → g u = g2 u) ∧ g (2 * i + 1) = g2 (2 * i + 1)
  have hFr : ∀ p g g', Fr g → g' p = (a.rule (g p) (G.view g p)).1 → (∀ u, u ≠ p → g' u = g u) →
      (g p ≠ 0 → g' p = g p) → Fr g' := by
    intro p g g' hF h1 h2 h3
    refine ⟨fun u hu hu' => ?_, ?_⟩
    · by_cases hup : u = p
      · subst hup
        rw [h3 (by rw [hF.1 u hu hu']; exact hne2 u hu hu')]; exact hF.1 u hu hu'
      · rw [h2 u hup]; exact hF.1 u hu hu'
    · by_cases hup : 2 * i + 1 = p
      · subst hup
        by_cases hg : g (2 * i + 1) = 0
        · rw [h1, hg, hview g ((hF.1 _ (by omega) (by omega)).trans hi2)
            ((hF.1 _ (by omega) (by omega)).trans hj2), hself2]
        · rw [h3 hg]; exact hF.2
      · rw [h2 _ hup]; exact hF.2
  have hnb : ∀ g, Fr g → ∀ u, u < G.N → G.Adj (2 * i) u → g u = g2 u := by
    intro g hF u hu hadj
    rw [hAdj] at hadj
    by_cases hu1 : u = 2 * i + 1
    · rw [hu1]; exact hF.2
    · exact hF.1 u (by omega) (by omega)
  have hact : ∀ g, Fr g → a.rule (g (2 * i)) (G.view g (2 * i)) =
      a.rule (g2 (2 * i)) (G.view g2 (2 * i)) := fun g hF => by
    rw [hF.1 _ (by omega) (by omega), view_congr G (hnb g hF)]
  by_cases hR : ∃ u, 2 * i < u ∧ u < G.N ∧ G.Adj (2 * i) u ∧
      (a.rule (g2 (2 * i)) (G.view g2 (2 * i))).2 = .move (g2 u)
  · obtain ⟨u, hu, huN, huadj, humove⟩ := hR
    obtain ⟨p, g, H, ⟨hF, hp⟩, hp0, hstop, -⟩ := trap h0 honce hstay h G
      (fun p g _ => Fr g ∧ 2 * i ≤ p) (by
      rintro p g H q hp ⟨hF, hpi⟩ hq g' h1 h2 h3
      have hF' := hFr p g g' hF h1 h2 h3
      by_cases hpe : p = 2 * i
      · subst hpe
        refine ⟨u, ⟨huN, huadj, ?_⟩, hF', by omega⟩
        show (a.rule (g (2 * i)) (G.view g (2 * i))).2 = .move (g u)
        rw [hact g hF, hnb g hF u huN huadj]; exact humove
      · refine ⟨q, hq, hF', ?_⟩
        obtain ⟨-, hadj, -⟩ := hq
        change G.Adj p q at hadj; rw [hAdj] at hadj
        omega) hreach2 ⟨⟨fun _ _ _ => rfl, rfl⟩, le_rfl⟩
    obtain rfl : p = 2 * i := by omega
    rw [hact g hF, humove] at hstop
    cases hstop
  · obtain ⟨p, g, H, ⟨-, -, hH⟩, -, -, huniv⟩ := trap h0 honce hstay h G
      (fun p g H => Fr g ∧ p ≤ 2 * i ∧ 2 * i + 3 ∉ H) (by
      rintro p g H q hp ⟨hF, hpi, hH⟩ hq g' h1 h2 h3
      have hqi : q ≤ 2 * i := by
        obtain ⟨hqN, hadj, hqact⟩ := hq
        by_cases hpe : p = 2 * i
        · subst hpe
          by_contra hlt
          refine hR ⟨q, by omega, hqN, hadj, ?_⟩
          rw [← hact g hF, ← hnb g hF q hqN hadj]; exact hqact
        · change G.Adj p q at hadj; rw [hAdj] at hadj
          omega
      refine ⟨q, hq, hFr p g g' hF h1 h2 h3, hqi, ?_⟩
      rintro (h | h)
      · omega
      · exact hH h) hreach2 ⟨⟨fun _ _ _ => rfl, rfl⟩, le_rfl, by
        rintro (h | h)
        · omega
        · exact hfree h⟩
    exact hH (huniv _ hN)

/-- The comb up to `2i`, continued by three nodes in a row. -/
def tail (i : ℕ) : NumGraph where
  N := 2 * i + 5
  E u v := (u % 2 = 0 ∧ u ≤ 2 * i ∧ (v = u + 1 ∨ v = u + 2)) ∨ (2 * i + 2 ≤ u ∧ v = u + 1)
  pos := by omega
  down v h0 hv := by
    by_cases h : v ≤ 2 * i + 2
    · exact ⟨2 * ((v - 1) / 2), by omega, by omega⟩
    · exact ⟨v - 1, by omega, by omega⟩

theorem tail_adj {i : ℕ} {u v : ℕ} : (tail i).Adj u v ↔ (u < v ∧ ((u % 2 = 0 ∧ u ≤ 2 * i ∧ (v = u + 1 ∨ v = u + 2)) ∨
      (2 * i + 2 ≤ u ∧ v = u + 1))) ∨
    (v < u ∧ ((v % 2 = 0 ∧ v ≤ 2 * i ∧ (u = v + 1 ∨ u = v + 2)) ∨
      (2 * i + 2 ≤ v ∧ u = v + 1))) := Iff.rfl

theorem tail_N {i : ℕ} : (tail i).N = 2 * i + 5 := rfl

/-- **Step 3, the case the printed proof misses**: the last node of the path, with one uncoloured
neighbour, does not get the colour of the node before it.  Otherwise the next node of such a kind gets
the same colour again, and the node between two equal colours never lets the agent back. -/
theorem side_one_ne (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a)
    (i : ℕ) : (side a (spine a i).1 1).1 ≠ (spine a i).1 := by
  intro heq
  have good := good_all h0 honce hstay h
  have hmove := side_move h0 honce hstay h (i := i) (r := 1) (Or.inl rfl) fun k _ => good k
  obtain ⟨g, H, hreach, hc, hz, hH⟩ := walk_comb h0 honce (tail i) (i + 1)
    (fun k hk u => by rw [tail_adj, tail_N]; omega) (fun k _ => (good k).2)
  have hc := hc i (by omega)
  have hc0 := (good i).1
  generalize (spine a i).1 = c at *
  have hview : ∀ p g, (p = 2 * i + 2 → (tail i).view g p =
      (([g (2 * i), g (2 * i + 3)] : List ℕ) : Multiset ℕ)) ∧
      (p = 2 * i + 3 → (tail i).view g p =
      (([g (2 * i + 2), g (2 * i + 4)] : List ℕ) : Multiset ℕ)) := by
    intro p g
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact view_two (tail i) g (2 * i) (2 * i + 3) (by omega) 
        (fun u => by rw [tail_adj, tail_N]; omega)
    · rintro rfl
      exact view_two (tail i) g (2 * i + 2) (2 * i + 4) (by omega) 
        (fun u => by rw [tail_adj, tail_N]; omega)
  have hrule : a.rule (g (2 * (i + 1))) ((tail i).view g (2 * (i + 1))) = side a c 1 := by
    rw [hz _ (by omega), (hview (2 * (i + 1)) g).1 (by omega), hc, hz (2 * i + 3) (by omega)]; rfl
  obtain ⟨g1, hreach1, hself1, hoth1, -⟩ := reach_next h0 honce (q := 2 * i + 3) hreach
    (canGo_mk (by rw [tail_N]; omega) (tail_adj.2 (by omega)) (by
      show (a.rule _ _).2 = .move (g (2 * i + 3))
      rw [hrule, hz _ (by omega)]; exact hmove))
  rw [hrule, heq] at hself1
  obtain ⟨p, g, H, ⟨hp, -⟩, hp0, -⟩ := trap h0 honce hstay h (tail i)
    (fun p g _ => 2 * i + 2 ≤ p ∧ g (2 * i) = c ∧ g (2 * i + 2) = c ∧
      (g (2 * i + 3) = c ∨ (p = 2 * i + 3 ∧ g (2 * i + 3) = 0 ∧ g (2 * i + 4) = 0))) (by
    rintro p g H q hp ⟨s0, s1, s2, s3⟩ hq g' hself hoth hkeep
    have e1 := hoth (2 * i) (by omega)
    have hq' := hq
    obtain ⟨hqN, hadj, hact⟩ := hq'
    change (tail i).Adj p q at hadj
    change (a.rule (g p) ((tail i).view g p)).2 = .move (g q) at hact
    rw [tail_adj] at hadj; rw [tail_N] at hqN hp
    by_cases h2 : p = 2 * i + 2
    · subst h2
      have e2 := hkeep (by omega)
      have e3 := hoth (2 * i + 3) (by omega)
      refine ⟨2 * i + 3, canGo_mk (by rw [tail_N]; omega) (tail_adj.2 (by omega)) ?_,
        by omega, by omega, by omega, by omega⟩
      show _ = ViewAct.move (g (2 * i + 3))
      have : g q = g (2 * i + 3) := by
        obtain rfl | rfl : q = 2 * i ∨ q = 2 * i + 3 := by omega
        · omega
        · rfl
      rw [← this]; exact hact
    · have e2 := hoth (2 * i + 2) (by omega)
      refine ⟨q, hq, by omega, by omega, by omega, Or.inl ?_⟩
      by_cases h3 : p = 2 * i + 3
      · subst h3
        by_cases hg : g (2 * i + 3) = 0
        · have h4 : g (2 * i + 4) = 0 := by omega
          rw [hself, hg, (hview _ g).2 rfl, s2, h4]; exact heq
        · rw [hkeep hg]; omega
      · rw [hoth _ (by omega)]; omega)
    hreach1 ⟨by omega, (hoth1 _ (by omega)).trans hc,
      (by rw [show 2 * i + 2 = 2 * (i + 1) by omega]; exact hself1),
      Or.inr ⟨rfl, (hoth1 _ (by omega)).trans (hz _ (by omega)),
        (hoth1 _ (by omega)).trans (hz _ (by omega))⟩⟩
  omega

/-- The colours of the path are pairwise different. -/
theorem spine_ne (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a)
    {i j : ℕ} (hij : i < j) : (spine a j).1 ≠ (spine a i).1 := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact side_ne_spine h0 honce hstay h (r := 2) (by omega) (Or.inr rfl)

/-- The last node of the path has a colour of its own, too. -/
theorem side_one_ne_spine (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a)
    (h : Correct a) {i j : ℕ} (hij : i ≤ j) : (side a (spine a j).1 1).1 ≠ (spine a i).1 := by
  rcases hij.lt_or_eq with hij | rfl
  · exact side_ne_spine h0 honce hstay h hij.le (Or.inl ⟨rfl, hij⟩)
  · exact side_one_ne h0 honce hstay h i

/-! ### Step 4: the graph of Theorem 4 -/

/-- **The fan**: a path on `m + 2` nodes and one node adjacent to all of them. -/
def fan (m : ℕ) : NumGraph where
  N := m + 3
  E u v := v = u + 1 ∨ v = m + 2
  pos := by omega
  down v h0 _ := ⟨v - 1, by omega, by omega⟩

theorem fan_adj {m : ℕ} {u v : ℕ} : (fan m).Adj u v ↔ (u < v ∧ (v = u + 1 ∨ v = m + 2)) ∨
    (v < u ∧ (u = v + 1 ∨ u = m + 2)) := Iff.rfl

theorem fan_N {m : ℕ} : (fan m).N = m + 3 := rfl

/-- On the fan with `n` nodes some run gives `n` different colours to the nodes, `0` included. -/
theorem fan_run (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a)
    (m : ℕ) : ∃ x, (fan m).Reach a x ∧ ∀ u < (fan m).N, ∀ v < (fan m).N, x.col u = x.col v → u = v := by
  have good := good_all h0 honce hstay h
  obtain ⟨g, H, hreach, hc, hz, -⟩ := walk h0 honce (fan m) id (fun _ => m + 2) (m + 1) rfl
    (fun _ _ _ _ h => h) (fun k _ j hj => by simp only [id]; omega)
    (fun _ u => by simp only [id]; rw [fan_adj, fan_N]; omega)
    (fun k hk u => by simp only [id]; rw [fan_adj, fan_N]; omega) (fun k _ => (good k).2) (m + 1) le_rfl
  simp only [id] at hreach hc hz
  have hrule : a.rule (g (m + 1)) ((fan m).view g (m + 1)) = side a (spine a m).1 1 := by
    rw [hz (m + 1) (by omega), view_two (fan m) g (m) (m + 2) (by omega) 
        (fun u => by rw [fan_adj, fan_N]; omega)]
    rw [hc m (by omega), hz (m + 2) (by omega)]; rfl
  obtain ⟨g', hreach', hself, hoth, -⟩ := reach_next h0 honce (q := m + 2) hreach
    (canGo_mk (by rw [fan_N]; omega) (fan_adj.2 (by omega)) (by
      show (a.rule _ _).2 = .move (g (m + 2))
      rw [hrule, hz _ (by omega)]
      exact side_move h0 honce hstay h (Or.inl rfl) fun k _ => good k))
  rw [hrule] at hself
  refine ⟨_, hreach', ?_⟩
  have key : ∀ u v, u < v → v < m + 3 → g' v ≠ g' u := by
    intro u v huv hv
    by_cases hv2 : v = m + 2
    · rw [hoth v (by omega), hz v (by omega)]
      by_cases hu : u = m + 1
      · rw [hu, hself]
        exact (side_ne_zero h0 honce hstay h (Or.inl rfl) fun k _ => good k).symm
      · rw [hoth u hu, hc u (by omega)]; exact (good u).1.symm
    · rw [hoth u (by omega), hc u (by omega)]
      by_cases hv1 : v = m + 1
      · rw [hv1, hself]; exact side_one_ne_spine h0 honce hstay h (by omega)
      · rw [hoth v hv1, hc v (by omega)]; exact spine_ne h0 honce hstay h huv
  intro u hu v hv e
  rw [fan_N] at hu hv
  rcases lt_trichotomy u v with hlt | heq | hlt
  · exact (key u v hlt hv e.symm).elim
  · exact heq
  · exact (key v u hlt hu e).elim

/-- one edge, or one node -/
def small (n : ℕ) (hn : 0 < n) : NumGraph where
  N := n
  E _ _ := True
  pos := hn
  down _ h0 _ := ⟨0, h0, trivial⟩

theorem small_adj {n : ℕ} {hn : 0 < n} {u v : ℕ} : (small n hn).Adj u v ↔ u ≠ v :=
  ⟨fun h => by rcases h with h | h <;> have := h.1 <;> omega,
    fun h => (lt_or_gt_of_ne h).imp (⟨·, trivial⟩) (⟨·, trivial⟩)⟩

/-- On two nodes some run colours the start. -/
theorem two_run (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (h : Correct a) :
    ∃ x, (small 2 two_pos).Reach a x ∧ ∀ u < 2, ∀ v < 2, x.col u = x.col v → u = v := by
  have hreach : (small 2 two_pos).Reach a ⟨0, fun _ => 0, {0}⟩ := by
    have : (⟨0, fun _ => 0, {0}⟩ : NumGraph.St ℕ) = NumGraph.init a := by
      unfold NumGraph.init; rw [h0]
    rw [this]; exact .refl
  have hrule : ∀ p g, p < 2 → g 0 = 0 → g 1 = 0 → a.rule (g p) ((small 2 two_pos).view g p) =
      a.rule 0 (([0] : List ℕ) : Multiset ℕ) := by
    intro p g hp s0 s1
    have hgp : g p = 0 := by obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
                             all_goals assumption
    have hgo : g (1 - p) = 0 := by obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
                                   all_goals assumption
    rw [hgp, (small 2 two_pos).view_eq g [1 - p] (by simp) (fun u => by
        rw [small_adj, List.mem_singleton]; show u < 2 ∧ _ ↔ _; omega)]
    simp only [List.map_cons, List.map_nil, hgo]
  obtain ⟨q, hq⟩ := NumGraph.must_move hstay (h (small 2 two_pos).world) hreach (v := 1)
    (show 1 < 2 by omega) (by simp)
  have hmove : (a.rule 0 (([0] : List ℕ) : Multiset ℕ)).2 = .move 0 := by
    rw [← hrule 0 (fun _ => 0) (by omega) rfl rfl]; exact hq.2.2
  by_cases hzero : (a.rule 0 (([0] : List ℕ) : Multiset ℕ)).1 = 0
  · obtain ⟨p, g, H, ⟨s, s0, s1⟩, -, hstop, -⟩ := trap h0 honce hstay h (small 2 two_pos)
      (fun p g _ => p < 2 ∧ g 0 = 0 ∧ g 1 = 0) (by
      rintro p g H q hp ⟨s, s0, s1⟩ hq g' hself hoth -
      rw [hrule p g s s0 s1, hzero] at hself
      have hz : ∀ u, g u = 0 → g' u = 0 := fun u hu => by
        by_cases hup : u = p
        · rw [hup]; exact hself
        · rw [hoth u hup]; exact hu
      exact ⟨q, hq, hq.1, hz 0 s0, hz 1 s1⟩) hreach ⟨by omega, rfl, rfl⟩
    rw [hrule p g s s0 s1, hmove] at hstop
    cases hstop
  · obtain ⟨g', hreach', hself, hoth, -⟩ := reach_next h0 honce hreach hq
    replace hself := hself.trans (congrArg Prod.fst (hrule 0 (fun _ => 0) (by omega) rfl rfl))
    have h1 := hoth 1 (by omega)
    refine ⟨_, hreach', fun u hu v hv e => ?_⟩
    change g' u = g' v at e
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    all_goals obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    all_goals first | rfl | (exfalso; omega)

/-! ## The colours of a run, and Theorem 4 -/

/-- **[Bockenhauer2023Inports] Theorem 4**, for an agent of `UniformAgent`. -/
theorem exists_used_ge (a : UniformAgent) (h : ∀ w, model_once.Solves a w) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : GraphWorld, w.n = n ∧ n ≤ used a.1 w := by
  obtain ⟨a, h0, honce, hstay⟩ := a
  have h : Correct a := h
  obtain rfl | rfl | ⟨m, rfl⟩ : n = 1 ∨ n = 2 ∨ ∃ m, n = m + 3 := by
    by_cases h1 : n = 1
    · exact Or.inl h1
    · by_cases h2 : n = 2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨n - 3, by omega⟩)
  · refine ⟨(small 1 one_pos).world, rfl, ?_⟩
    exact le_used_of_reach (G := small 1 one_pos) .refl fun u hu v hv _ => by
      change u < 1 at hu; change v < 1 at hv; omega
  · obtain ⟨x, hr, hx⟩ := two_run h0 honce hstay h
    exact ⟨(small 2 two_pos).world, rfl, le_used_of_reach hr hx⟩
  · obtain ⟨x, hr, hx⟩ := fan_run h0 honce hstay h m
    exact ⟨(fan m).world, rfl, le_used_of_reach hr hx⟩

/-- **`colours` is the junk value `0` for every correct algorithm**: the colours it uses are unbounded. -/
theorem colours_eq_zero (a : UniformAgent) (h : ∀ w, model_once.Solves a w) :
    model_once.colours a = 0 := by
  refine Nat.sSup_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨w, -, hw⟩ := exists_used_ge a h (B + 1) (by omega)
  have := hB ⟨w, rfl⟩
  omega

/-- **DepthFirstSearch makes at most `2(n-1)` moves** (ours; no row of the survey). -/
theorem dfs_time_le (w : GraphWorld) :
    model_once.timeBounded dfs w ∧ model_once.time dfs w ≤ 2 * (w.n - 1) :=
  ⟨⟨_, dfs_runsWithin w⟩, csSup_le ⟨0, fun _ => dfs.1.start w, rfl, fun t ht => by omega⟩
    fun T ⟨ρ, hρ⟩ => dfs_runsWithin w ρ T hρ⟩

/-- **An algorithm that fails**: stop at once. -/
def stopper : UniformAgent := ⟨⟨0, fun c _ => (c, .stop)⟩, rfl, fun _ _ _ => rfl, fun _ _ => by simp⟩

/-- The agent that stops at once solves exactly the one-node graph. -/
theorem stopper_solves_iff (w : GraphWorld) : model_once.Solves stopper w ↔ w.n = 1 := by
  have hno : ∀ c : ViewAgent.Conf ℕ w, ¬ ∃ c', stopper.1.Step c c' :=
    fun c => (ViewAgent.no_step_iff _ c).2 (Or.inl rfl)
  constructor
  · intro h
    have h2 := (h.2 (fun _ => stopper.1.start w) 0 ⟨rfl, fun t ht => by omega⟩ (hno _)).2.2
    by_contra hn
    have h3 := w.start.2
    obtain ⟨_, _, e0⟩ := h2 ⟨0, by omega⟩
    obtain ⟨_, _, e1⟩ := h2 ⟨1, by omega⟩
    have := congrArg Fin.val (e0.symm.trans e1)
    simp at this
  · intro hn
    have : Subsingleton (Fin w.n) := by rw [hn]; infer_instance
    refine ⟨?_, fun ρ T _ _ => ⟨rfl, Subsingleton.elim _ _, fun v => ⟨0, Nat.zero_le _,
      Subsingleton.elim _ _⟩⟩⟩
    rintro ⟨ρ, hρ⟩
    exact hno _ ⟨_, (hρ 1).2 0 Nat.one_pos⟩

/-! ## The agent that refutes the per-instance lower bound -/

/-- the path `0 - 1 - 2`, started in the middle -/
noncomputable def path3 : GraphWorld :=
  ⟨3, SimpleGraph.pathGraph 3, Classical.decRel _, SimpleGraph.pathGraph_connected 2, 1⟩

/-- the same over all graphs, so `2` is not the junk value -/
theorem star_colours_le : model_once.colours starAgent ≤ 2 :=
  csSup_le ⟨_, path3, rfl⟩ (by rintro k ⟨w, rfl⟩; exact star_used_le w)

/-- the invariant of the run on `path3` after `t` moves -/
def StarInv (t : ℕ) (p : Fin 3) (g : Fin 3 → ℕ) : Prop :=
  (t = 0 ∧ p = 1 ∧ g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0) ∨
  (t = 1 ∧ g 1 = 1 ∧ g 0 = 0 ∧ g 2 = 0 ∧ p ≠ 1) ∨
  (t = 2 ∧ g 1 = 1 ∧ p = 1 ∧ ((g 0 = 1 ∧ g 2 = 0) ∨ (g 0 = 0 ∧ g 2 = 1))) ∨
  (t = 3 ∧ g 1 = 1 ∧ ((p = 2 ∧ g 0 = 1 ∧ g 2 = 0) ∨ (p = 0 ∧ g 0 = 0 ∧ g 2 = 1))) ∨
  (t = 4 ∧ g 1 = 1 ∧ p = 1 ∧ g 0 = 1 ∧ g 2 = 1)

theorem path3_adj (u v : Fin 3) : path3.G.Adj u v ↔ (u = 1 ∧ v ≠ 1) ∨ (u ≠ 1 ∧ v = 1) := by
  show (SimpleGraph.pathGraph 3).Adj u v ↔ _
  rw [SimpleGraph.pathGraph_adj]
  revert u v; decide

theorem mem_mid (g : Fin 3 → ℕ) (d : ℕ) :
    d ∈ ViewAgent.nbrs (w := path3) ⟨(1 : Fin 3), g⟩ ↔ g 0 = d ∨ g 2 = d := by
  rw [ViewAgent.mem_nbrs]
  constructor
  · rintro ⟨u, hu, h⟩
    have hu := (path3_adj 1 u).1 hu
    change Fin 3 at u
    change g u = d at h
    fin_cases u <;> simp_all
  · rintro (h | h)
    · exact ⟨(0 : Fin 3), (path3_adj 1 0).2 (by decide), h⟩
    · exact ⟨(2 : Fin 3), (path3_adj 1 2).2 (by decide), h⟩

theorem mem_end (g : Fin 3 → ℕ) (p : Fin 3) (hp : p ≠ 1) (d : ℕ) :
    d ∈ ViewAgent.nbrs (w := path3) ⟨p, g⟩ ↔ g 1 = d := by
  rw [ViewAgent.mem_nbrs]
  constructor
  · rintro ⟨u, hu, h⟩
    have hu := (path3_adj p u).1 hu
    have : u = (1 : Fin 3) := by tauto
    subst this; exact h
  · intro h; exact ⟨(1 : Fin 3), (path3_adj _ _).2 (Or.inr ⟨hp, rfl⟩), h⟩

theorem act_mid (g : Fin 3 → ℕ) : (starAgent.1.act (w := path3) ⟨(1 : Fin 3), g⟩).2 =
    if g 0 = 0 ∨ g 2 = 0 then ViewAct.move 0 else if g 1 = 0 then .move 1 else .stop := by
  have h := mem_mid g 0
  show (if 0 ∈ ViewAgent.nbrs (w := path3) ⟨(1 : Fin 3), g⟩ then ViewAct.move 0
      else if g 1 = 0 then .move 1 else .stop) = _
  by_cases h0 : g 0 = 0 ∨ g 2 = 0
  · exact (ite_eq_left (h.2 h0)).trans (ite_eq_left h0).symm
  · exact (ite_eq_right (fun h' => h0 (h.1 h'))).trans (ite_eq_right h0).symm

theorem act_end (g : Fin 3 → ℕ) (p : Fin 3) (hp : p ≠ 1) :
    (starAgent.1.act (w := path3) ⟨p, g⟩).2 =
    if g 1 = 0 then ViewAct.move 0 else if g p = 0 then .move 1 else .stop := by
  have h := mem_end g p hp 0
  show (if 0 ∈ ViewAgent.nbrs (w := path3) ⟨p, g⟩ then ViewAct.move 0
      else if g p = 0 then .move 1 else .stop) = _
  by_cases h0 : g 1 = 0
  · exact (ite_eq_left (h.2 h0)).trans (ite_eq_left h0).symm
  · exact (ite_eq_right (fun h' => h0 (h.1 h'))).trans (ite_eq_right h0).symm

theorem StarInv.step {t : ℕ} {c c' : ViewAgent.Conf ℕ path3} (h : StarInv t c.pos c.col)
    (hs : starAgent.1.Step c c') : StarInv (t + 1) c'.pos c'.col := by
  obtain ⟨p, g⟩ := c
  change Fin 3 at p
  change Fin 3 → ℕ at g
  change StarInv t p g at h
  cases hs with
  | stay h' => exact (starAgent.2.2.2 _ _ h').elim
  | @move d u hm hu hd =>
    have hu := (path3_adj p u).1 hu
    change Fin 3 at u
    change g u = d at hd
    subst hd
    show StarInv (t + 1) u (Function.update g p (if g p = 0 then 1 else g p))
    by_cases hp : p = 1
    · subst hp
      rw [act_mid] at hm
      rcases h with ⟨rfl, h, h0, h1, h2⟩ | ⟨rfl, h1, h0, h2, h⟩ | ⟨rfl, h1, h, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩ |
        ⟨rfl, h1, ⟨h, h0, h2⟩ | ⟨h, h0, h2⟩⟩ | ⟨rfl, h1, h, h0, h2⟩ <;>
        fin_cases u <;> simp_all [StarInv]
    · rw [act_end g p hp] at hm
      have hu1 : u = 1 := by tauto
      subst hu1
      fin_cases p <;> rcases h with ⟨rfl, h, h0, h1, h2⟩ | ⟨rfl, h1, h0, h2, h⟩ | ⟨rfl, h1, h, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩ |
        ⟨rfl, h1, ⟨h, h0, h2⟩ | ⟨h, h0, h2⟩⟩ | ⟨rfl, h1, h, h0, h2⟩ <;>
        simp_all [StarInv]

/-- it is correct on `path3` -/
theorem star_solves : model_once.Solves starAgent path3 := by
  have inv : ∀ ρ T, starAgent.1.IsRun path3 ρ T → ∀ t ≤ T, StarInv t (ρ t).pos (ρ t).col := by
    intro ρ T h t
    induction t with
    | zero => intro _; rw [h.1]; exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ t ih => intro ht; exact (ih (by omega)).step (h.2 t (by omega))
  refine ⟨?_, fun ρ T h hend => ?_⟩
  · rintro ⟨ρ, h⟩
    have := inv ρ 5 (h 5) 5 le_rfl
    simp [StarInv] at this
  · have hi := inv ρ T h T le_rfl
    have hv : ∀ v, (ρ T).col v ≠ 0 → ∃ t ≤ T, (ρ t).pos = v := by
      intro v
      have : ∀ t ≤ T, (ρ t).col v ≠ 0 → ∃ s ≤ t, (ρ s).pos = v := by
        intro t
        induction t with
        | zero => intro _ h0; rw [h.1] at h0; exact (h0 rfl).elim
        | succ t ih =>
          intro ht h0
          by_cases hp : (ρ t).pos = v
          · exact ⟨t, by omega, hp⟩
          · have hs := h.2 t (by omega)
            have : (ρ (t + 1)).col v = (ρ t).col v := by
              generalize ρ (t + 1) = c' at hs
              cases hs with
              | move _ _ _ => exact Function.update_of_ne (Ne.symm hp) _ _
              | stay _ => exact Function.update_of_ne (Ne.symm hp) _ _
            rw [this] at h0
            obtain ⟨s, hs, hv⟩ := ih (by omega) h0
            exact ⟨s, by omega, hv⟩
      exact this T le_rfl
    have hend' := (ViewAgent.no_step_iff _ _).1 hend
    generalize ρ T = c at hi hv hend' ⊢
    obtain ⟨p, g⟩ := c
    change Fin 3 at p
    change Fin 3 → ℕ at g
    change StarInv T p g at hi
    have hfin : g 0 = 1 ∧ g 1 = 1 ∧ g 2 = 1 ∧ p = 1 := by
      unfold ViewAgent.Stops ViewAgent.Blocked at hend'
      by_cases hp : p = 1
      · subst hp
        simp only [mem_mid, act_mid] at hend'
        rcases hi with ⟨rfl, h, h0, h1, h2⟩ | ⟨rfl, h1, h0, h2, h⟩ | ⟨rfl, h1, h, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩ |
        ⟨rfl, h1, ⟨h, h0, h2⟩ | ⟨h, h0, h2⟩⟩ | ⟨rfl, h1, h, h0, h2⟩ <;>
          simp_all
      · simp only [mem_end g p hp, act_end g p hp] at hend'
        exfalso
        fin_cases p <;> rcases hi with ⟨rfl, h, h0, h1, h2⟩ | ⟨rfl, h1, h0, h2, h⟩ | ⟨rfl, h1, h, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩ |
        ⟨rfl, h1, ⟨h, h0, h2⟩ | ⟨h, h0, h2⟩⟩ | ⟨rfl, h1, h, h0, h2⟩ <;>
          simp_all
    obtain ⟨h0, h1, h2, rfl⟩ := hfin
    refine ⟨?_, rfl, fun v => hv v ?_⟩
    · show (starAgent.1.act (w := path3) ⟨(1 : Fin 3), g⟩).2 = .stop
      rw [act_mid]; simp [h0, h1, h2]
    · change Fin 3 at v
      show g v ≠ 0
      fin_cases v <;> simp [h0, h1, h2]

end Once

/-! ## The rows -/

/-- **[Bockenhauer2023Inports] Theorem 3**: DepthFirstSearch is correct on every graph and uses at most
`n` colours, `c₀` included. -/
theorem Bockenhauer2023Inports_thm3_at_model (w : model_once.World) :
    model_once.Solves dfs w ∧ model_once.coloursAt dfs w ≤ model_once.size w :=
  ⟨dfs_explores w, dfs_used_le w⟩

/-- **[Bockenhauer2023Inports] Theorem 4**: an algorithm that is correct on every graph uses, for every
`n ≥ 1`, at least `n` colours (`c₀` included) on some graph with `n` nodes. -/
theorem Bockenhauer2023Inports_thm4_at_model (a : model_once.Algo)
    (h : ∀ w, model_once.Solves a w) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w, model_once.size w = n ∧ n ≤ model_once.coloursAt a w :=
  exists_used_ge a h n hn

/-- **Row `obligation_Bockenhauer2023Inports_once_0`** ([Bockenhauer2023Inports] Theorem 3): at most `n`
colours, zero bits. -/
theorem Bockenhauer2023Inports_once_0_at_model :
    Claims.exploration_recolourable.obligation_Bockenhauer2023Inports_once_0
      model_once model_once_assumptions :=
  ⟨dfs, 0, ⟨path3, trivial, trivial⟩, fun w _ => dfs_used_le w, fun _ _ => rfl, trivial,
    fun w _ => dfs_explores w⟩

/-- **Row `obligation_optimal_memory_once`**: the same algorithm, zero bits. -/
theorem optimal_memory_once_at_model :
    Claims.exploration_recolourable.obligation_optimal_memory_once
      model_once model_once_assumptions := Bockenhauer2023Inports_once_0_at_model

/-- **Preview row `obligation_optimal_colours_once`** (task #58): exactly `n` colours, `c₀` included, in
the per-size form of Theorems 3 and 4. -/
theorem optimal_colours_once_at_model :
    Previews.exploration_recolourable.obligation_optimal_colours_once
      model_once model_once_assumptions :=
  ⟨⟨dfs, fun w => ⟨trivial, dfs_explores w, dfs_used_le w, rfl⟩⟩,
    fun a ha _ n hn => exists_used_ge a (fun w => (ha w).2) n (by omega)⟩

/-- **The per-instance shape (until 29 Dec 2026) of the generated row `obligation_lb_Bockenhauer2023Inports_once_0` is
false**: an agent with two colours is correct on the path on three nodes, started in the middle.  This
does not refute Theorem 4, which says that *some* graph with `n` nodes needs `n` colours. -/
theorem lb_Bockenhauer2023Inports_once_0_false :
    ¬ ∀ (a : model_once.Algo) (w : model_once.World), model_once.colours a < model_once.size w →
      ¬ model_once.Solves a w := fun h =>
  h starAgent path3 (lt_of_le_of_lt star_colours_le (show 2 < 3 by omega)) star_solves

/-- **It is also false for the colours used on the instance.** -/
theorem lb_Bockenhauer2023Inports_once_0_at_false :
    ¬ ∀ (a : model_once.Algo) (w : model_once.World), model_once.coloursAt a w < model_once.size w →
      ¬ model_once.Solves a w := fun h => by
  refine h starAgent path3 (lt_of_le_of_lt (star_used_le path3) (show 2 < 3 by omega)) star_solves

/-- **Row `obligation_lb_Bockenhauer2023Inports_once_0`** (uniform shape since 29 Dec 2026): Theorem 4, in the colours used on the instance. -/
theorem lb_Bockenhauer2023Inports_once_0_at_model :
    Claims.exploration_recolourable.obligation_lb_Bockenhauer2023Inports_once_0
      model_once model_once_assumptions :=
  fun a h n hn => Bockenhauer2023Inports_thm4_at_model a (fun w => (h w).2) n hn

/-- **Row `obligation_optimal_colours_once`**: the statement of the preview. -/
theorem optimal_colours_once_row_at_model :
    Claims.exploration_recolourable.obligation_optimal_colours_once
      model_once model_once_assumptions :=
  optimal_colours_once_at_model

end MobilityMatters.Survey.ExplorationRecolourable
