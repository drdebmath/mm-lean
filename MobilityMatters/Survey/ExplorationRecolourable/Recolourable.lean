module

public import MobilityMatters.Survey.ExplorationRecolourable.PortColourModel
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.Recolourable
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Recolourable nodes, an agent without memory, any graph (hub task #6814)

HAND-WRITTEN.  The variant `recolourable` of the family `exploration-recolourable`: one agent without
memory on a finite connected graph.  It sees the colour of its node and the colours of the neighbours,
no port numbers, and may recolour its node at every visit.  It has to visit every node, return to its
start and stop.

## The model `model_recolourable`

* `World = GraphWorld`: every finite connected simple graph with a start node, one node included.
* `Algo = BoundedViewAgent`: a finite palette, and a rule from the colour of the node and the multiset
  of the colours of the neighbours to a new colour and an action: go to a neighbour of a given colour,
  stay, or stop.  Any recolouring is allowed, back to `c₀` too ([Bockenhauer2023Inports] p. 5 and
  Section 6, p. 34: the restriction `c₁ = c₀ unless c₀ = 0` is dropped).
* `Solves` (= `goal`) is `ViewAgent.ExploresReturn` ([Bockenhauer2023Inports] p. 6): over **all** runs,
  that is over all choices of the adversary, no run is infinite, and every run that has ended has
  visited every node and has stopped at the start.
* `colours`: the palette, **`c₀` included**.  [Bockenhauer2023Inports] does not count `c₀`: its
  "never uses more than 7 colors" is `8` here.
* `time`: the number of steps of the longest run.  A step is one use of the rule followed by a move or
  a stay; the final stop is not counted.  `timeBounded`: the runs have a common bound.
* `bits = 0`: a `ViewAgent` has no state at all, so no memory is left out of the count.
* `team = agents = 1`; `size = n`, `edges = m`, `degree`, `diameter = D`: of the graph.

**Deviations.**
* `stay` is allowed, as in [Hiraoka2026Block] (p. 4) and [Takahashi2025Recolorable] (p. 4), which
  belong to this variant; [Bockenhauer2023Inports] does not have it.  Recolorer never uses it
  (`recolorer_neverStays`), and a lower bound for the larger class is stronger.
* A request for a colour that no neighbour has ends the run as a failure ([Hiraoka2026Block] p. 4).
  [Bockenhauer2023Inports] (p. 5) forbids such a rule; [Takahashi2025Recolorable] (p. 5) reads it as a
  stop, which a rule can say explicitly since it sees the colours of the neighbours.

## Rows and theorems

| Source | Lean name | Status |
|---|---|---|
| [Bockenhauer2023Inports] Thm 11, p. 40 (Algorithm 5, p. 37, line 7 corrected): Recolorer explores every graph | `Recolourable.recolorer_solves` | PROVED |
| generated row `obligation_Bockenhauer2023Inports_recolourable_0` | `Bockenhauer2023Inports_recolourable_0_at_model` | PROVED; the row leaves the time `finite`, and the source has no time bound |
| time of Recolorer: every run has at most `2(n-1)(D+1)` steps | `Recolourable.recolorer_runsWithin`, `Recolourable.recolorer_time` | PROVED; **ours**, not in the source; no row; the literature was not searched for it |
| generated row `obligation_lb_Bojko2022Dual_recolourable_1`: time `Ω(n)` ([Bojko2022Dual] p. 1, a remark without proof, for trees) | `lb_Bojko2022Dual_recolourable_1_at_model` | PROVED, on paths |
| every solver with bounded time needs `n - 1` steps, on every instance | `Recolourable.size_le_time` | PROVED |
| generated row `obligation_lb_Hiraoka2026Block_recolourable_0` (uniform since 29 Dec 2026): Theorem 13 | none | STATED ONLY |
| its earlier shape per instance (`Needs … 4`) | `lb_Hiraoka2026Block_recolourable_0_false` | FALSE; the negation is PROVED (see below) |
| [Hiraoka2026Block] Thm 13, p. 15: no rule with at most three colours explores every subcubic pseudotree | none | STATED ONLY (its uniform form is the lower half of `obligation_optimal_colours_recolourable`); computer-assisted |
| generated rows `obligation_Takahashi2025Recolorable_recolourable_1` (six colours) and `obligation_optimal_memory_recolourable` | none here; `RecolourableSix.lean` | PROVED there |
| generated row `obligation_optimal_colours_recolourable` | none | STATED ONLY (its lower half is Theorem 13) |
| an admitted instance, solved | `Recolourable.oneNode`, by `Recolourable.recolorer_solves` | PROVED |
| an algorithm that fails: stop at once (it solves only the one-node graph) | `Recolourable.stopper_solves_iff` | PROVED |

**The earlier shape of the colour lower bound.**  `Needs M colours 4` is per instance: an agent with fewer than
four colours fails on *every* graph.  The agent that stops at once solves the one-node graph with one
colour.  This refutes the shape of the row, not Theorem 13, which is uniform.

## The algorithm, and line 7 of Algorithm 5

Colours: `0 = c₀`; `mkCol l g` has label `l mod 3 + 1` in green (`g` even) or red (`g` odd);
`7` = deleted.  A node at distance `d` from the start gets label `d mod 3 + 1`.

**Line 7 is wrong as printed.**  It computes the label of a new node from a minimum over the labelled
neighbours, but labels are cyclic and a node may see parents and siblings.  Both readings loop for
ever: `(min l) + 1` on the edges 0-4, 4-1, 1-2, 1-3, 2-3 and `min (l + 1)` on the edges 0-1, 1-2, 1-3,
2-3, from node 0 (found by enumeration outside Lean; not proved here).  The text (p. 35, Lemma 20)
gives the label that is meant, `(depth + 1) mod1 3`, and `freshLab` computes it: the label of the
parents is the label `a` that is present while `a - 1` is absent.  Theorem 11 is not affected.  In
line 1, on a first visit, an uncoloured neighbour counts as a possible child (Observation 15, p. 38).

## The proof of Theorem 11

Lemma 20 (p. 35) shows that a phase ends.  The source ("immediately implies", p. 40) **leaves open that
there are finitely many phases and that every node was visited when the agent stops**.  Both are
supplied here.  In phase `k` the live nodes have the old or the new shade, and `CInv` says:
unvisited nodes are at distance `≥ k`; the children of a deleted node are deleted; the children of a
new node, up to distance `k`, are new or deleted; a new node at distance `< k` has a new child.  So the
parents of an unfinished node are live and old (`CInv.old_parent`), and the agent finds its way up.
* *A phase ends:* `2 · #finished + d(pos)` grows by one in each step (`Good.step`).
* *Finitely many phases:* if the start is recoloured in phase `k`, a chain of new nodes reaches
  distance `k`, so `k ≤ D` (`CInv.le_diameter`).
* *Coverage:* the agent stops only at the start with all children deleted, so all nodes are deleted
  (`all_deleted`), and a node whose colour is not `c₀` was visited (`visited_of_col`).

`depth` and `exists_parent` repeat small facts of `OnceTrees.lean`, a proof file of another row, which
this file must not import.
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

namespace Recolourable

/-- the lengths of the runs: steps taken, the final stop not counted -/
def runLengths {C : Type} (a : ViewAgent C) (w : GraphWorld) : Set ℕ := {T | ∃ ρ, a.IsRun w ρ T}

end Recolourable

open Recolourable

/-- **The model of the variant `recolourable`**: one agent without memory that sees colours only, on
every finite connected graph; any node may be recoloured at any visit. -/
noncomputable def model_recolourable : Model where
  assumptions := [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"),
    ("memory", "oblivious"), ("ports", "none"), ("recolouring", "unrestricted"),
    ("termination", "return"), ("view", "neighbours")]
  World := GraphWorld
  Algo := BoundedViewAgent
  goal a w := a.agent.ExploresReturn w
  Solves a w := a.agent.ExploresReturn w
  team _ := 1
  size w := w.n
  edges w := w.m
  degree w := w.G.maxDegree
  agents _ := 1
  colours a := a.palette
  bits _ _ := 0
  time a w := sSup (runLengths a.agent w)
  timeBounded a w := ∃ B, a.agent.RunsWithin w B
  diameter w := w.D

theorem model_recolourable_assumptions : model_recolourable.assumptions = Claims.exploration_recolourable.assumptions_recolourable := rfl

namespace Recolourable

/-! ## The algorithm -/

/-- the colour of label `l mod 3 + 1` and shade `g mod 2` (`0` green, `1` red) -/
def mkCol (l g : ℕ) : Fin 8 := ⟨1 + l % 3 + 3 * (g % 2), by omega⟩

/-- the label of a live colour, minus one -/
def lab (c : Fin 8) : ℕ := (c.1 - 1) % 3

/-- the shade of a live colour -/
def shade (c : Fin 8) : ℕ := (c.1 - 1) / 3

/-- some neighbour has label `l mod 3 + 1`, in either shade -/
def Has (M : Multiset (Fin 8)) (l : ℕ) : Prop := mkCol l 0 ∈ M ∨ mkCol l 1 ∈ M

instance (M : Multiset (Fin 8)) (l : ℕ) : Decidable (Has M l) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- the label of a node on its first visit: one more than the label of its parents, which is the label
`a` that is present while `a - 1` is absent -/
def freshLab (M : Multiset (Fin 8)) : ℕ :=
  if Has M 0 ∧ ¬ Has M 2 then 1 else if Has M 1 ∧ ¬ Has M 0 then 2 else 0

/-- go to a parent (a neighbour with the label before `l`); without one, do `e` -/
def upAct (M : Multiset (Fin 8)) (l : ℕ) (e : ViewAct (Fin 8)) : ViewAct (Fin 8) :=
  if mkCol (l + 2) 0 ∈ M then .move (mkCol (l + 2) 0)
  else if mkCol (l + 2) 1 ∈ M then .move (mkCol (l + 2) 1) else e

/-- the rule at a node of colour `c` and label `l` -/
def ruleAt (c : Fin 8) (l : ℕ) (M : Multiset (Fin 8)) : Fin 8 × ViewAct (Fin 8) :=
  if 0 ∉ M ∧ ¬ Has M (l + 1) then (7, upAct M l .stop)
  else if c = 0 then (mkCol l (if mkCol (l + 2) 1 ∈ M then 0 else 1), upAct M l (.move 0))
  else if 0 ∈ M then (c, .move 0)
  else if mkCol (l + 1) (shade c) ∈ M then (c, .move (mkCol (l + 1) (shade c)))
  else (mkCol l (shade c + 1), upAct M l (.move (mkCol (l + 1) (shade c + 1))))

/-- **The rule of Recolorer** ([Bockenhauer2023Inports] Algorithm 5, p. 37), line 7 corrected.
`0` is `c₀`, `7` is "deleted". -/
def recRule (c : Fin 8) (M : Multiset (Fin 8)) : Fin 8 × ViewAct (Fin 8) :=
  ruleAt c (if c = 0 then freshLab M else lab c) M

/-- Recolorer as an agent -/
def recAgent : ViewAgent (Fin 8) := ⟨0, recRule⟩

/-- **Recolorer**, with its palette of eight colours, `c₀` included -/
def recolorer : BoundedViewAgent := ⟨8, recAgent⟩

/-- Recolorer never uses the action `stay`, which its source does not have. -/
theorem recolorer_neverStays (c : Fin 8) (M : Multiset (Fin 8)) : (recRule c M).2 ≠ .stay := by
  simp only [recRule, ruleAt, upAct]; split_ifs <;> simp

/-! ## Colours -/

theorem mkCol_inj {l l' g g' : ℕ} : mkCol l g = mkCol l' g' ↔ l % 3 = l' % 3 ∧ g % 2 = g' % 2 := by
  simp only [mkCol, Fin.mk.injEq]; omega

theorem mkCol_ne_zero (l g : ℕ) : mkCol l g ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [mkCol] at this

theorem mkCol_ne_seven (l g : ℕ) : mkCol l g ≠ 7 := by
  intro h
  have h1 : 1 + l % 3 + 3 * (g % 2) = 7 := congrArg Fin.val h
  omega

theorem mkCol_ne_succ (l l' g : ℕ) : mkCol l g ≠ mkCol l' (g + 1) := fun h => by
  have := (mkCol_inj.1 h).2; omega

theorem seven_ne_zero : (7 : Fin 8) ≠ 0 := by decide

theorem lab_mkCol (l g : ℕ) : lab (mkCol l g) = l % 3 := by simp only [lab, mkCol]; omega

theorem shade_mkCol (l g : ℕ) : shade (mkCol l g) = g % 2 := by simp only [shade, mkCol]; omega

theorem has_of_mem {M : Multiset (Fin 8)} {l g : ℕ} (h : mkCol l g ∈ M) : Has M l := by
  rcases Nat.mod_two_eq_zero_or_one g with hg | hg
  · left; rwa [mkCol_inj.2 (⟨rfl, hg⟩ : l % 3 = l % 3 ∧ g % 2 = 0 % 2)] at h
  · right; rwa [mkCol_inj.2 (⟨rfl, hg⟩ : l % 3 = l % 3 ∧ g % 2 = 1 % 2)] at h

theorem Has.exists {M : Multiset (Fin 8)} {l : ℕ} (h : Has M l) : ∃ g, mkCol l g ∈ M :=
  h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩

theorem has_congr {M : Multiset (Fin 8)} {l l' : ℕ} (h : l % 3 = l' % 3) : Has M l ↔ Has M l' := by
  have e : ∀ g, mkCol l g = mkCol l' g := fun g => mkCol_inj.2 ⟨h, rfl⟩
  simp only [Has, e]

theorem ruleAt_congr {c : Fin 8} {l l' : ℕ} (M : Multiset (Fin 8)) (h : l % 3 = l' % 3) :
    ruleAt c l M = ruleAt c l' M := by
  have e : ∀ i g, mkCol (l + i) g = mkCol (l' + i) g := fun i g => mkCol_inj.2 ⟨by omega, rfl⟩
  have e0 : ∀ g, mkCol l g = mkCol l' g := fun g => mkCol_inj.2 ⟨h, rfl⟩
  simp only [ruleAt, upAct, Has, e, e0]
  congr!

/-- The label of a first visit is right if the labels of the parents are present and those of the
children are absent. -/
theorem freshLab_eq {M : Multiset (Fin 8)} {l : ℕ} (h1 : Has M (l + 2)) (h2 : ¬ Has M (l + 1)) :
    freshLab M = l % 3 := by
  have h3 : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  rcases h3 with h | h | h
  · rw [has_congr (l' := 2) (by omega)] at h1
    rw [has_congr (l' := 1) (by omega)] at h2
    simp [freshLab, h1, h2, h]
  · rw [has_congr (l' := 0) (by omega)] at h1
    rw [has_congr (l' := 2) (by omega)] at h2
    simp [freshLab, h1, h2, h]
  · rw [has_congr (l' := 1) (by omega)] at h1
    rw [has_congr (l' := 0) (by omega)] at h2
    simp [freshLab, h1, h2, h]

theorem upAct_parent {M : Multiset (Fin 8)} {l o : ℕ} (e : ViewAct (Fin 8))
    (h1 : mkCol (l + 2) o ∈ M) (h2 : mkCol (l + 2) (o + 1) ∉ M) :
    upAct M l e = .move (mkCol (l + 2) o) := by
  rcases Nat.mod_two_eq_zero_or_one o with ho | ho
  · have e1 : mkCol (l + 2) o = mkCol (l + 2) 0 := mkCol_inj.2 ⟨rfl, by omega⟩
    rw [e1] at h1 ⊢
    simp [upAct, h1]
  · have e1 : mkCol (l + 2) o = mkCol (l + 2) 1 := mkCol_inj.2 ⟨rfl, by omega⟩
    have e2 : mkCol (l + 2) (o + 1) = mkCol (l + 2) 0 := mkCol_inj.2 ⟨rfl, by omega⟩
    rw [e1] at h1 ⊢; rw [e2] at h2
    simp [upAct, h1, h2]

theorem upAct_root {M : Multiset (Fin 8)} {l : ℕ} (e : ViewAct (Fin 8))
    (h : ∀ g, mkCol (l + 2) g ∉ M) : upAct M l e = e := by simp [upAct, h]

/-- the shade of a first visit is the new one -/
theorem freshShade {M : Multiset (Fin 8)} {l o : ℕ}
    (h1 : mkCol (l + 2) o ∈ M) (h2 : mkCol (l + 2) (o + 1) ∉ M) :
    mkCol l (if mkCol (l + 2) 1 ∈ M then 0 else 1) = mkCol l (o + 1) := by
  rcases Nat.mod_two_eq_zero_or_one o with ho | ho
  · have e2 : mkCol (l + 2) (o + 1) = mkCol (l + 2) 1 := mkCol_inj.2 ⟨rfl, by omega⟩
    rw [e2] at h2
    rw [ite_eq_right h2]; exact mkCol_inj.2 ⟨rfl, by omega⟩
  · have e1 : mkCol (l + 2) o = mkCol (l + 2) 1 := mkCol_inj.2 ⟨rfl, by omega⟩
    rw [e1] at h1
    rw [ite_eq_left h1]; exact mkCol_inj.2 ⟨rfl, by omega⟩

/-! ## Distances from the start -/

/-- the distance from the start -/
noncomputable def depth (w : GraphWorld) (v : Fin w.n) : ℕ := w.G.dist w.start v

theorem depth_start (w : GraphWorld) : depth w w.start = 0 := SimpleGraph.dist_self

theorem depth_eq_zero {w : GraphWorld} {v : Fin w.n} (h : depth w v = 0) : v = w.start :=
  ((w.conn.dist_eq_zero_iff).1 h).symm

theorem depth_adj {w : GraphWorld} {u v : Fin w.n} (h : w.G.Adj u v) :
    depth w v ≤ depth w u + 1 := by
  have h1 : w.G.dist w.start v ≤ w.G.dist w.start u + w.G.dist u v := w.conn.dist_triangle
  rwa [SimpleGraph.dist_eq_one_iff_adj.2 h] at h1

/-- A node other than the start has a parent. -/
theorem exists_parent {w : GraphWorld} {v : Fin w.n} (h : 0 < depth w v) :
    ∃ u, w.G.Adj u v ∧ depth w v = depth w u + 1 := by
  obtain ⟨p, hp⟩ := w.conn.exists_walk_length_eq_dist w.start v
  have hnn : ¬ p.Nil := fun hn => by
    have := SimpleGraph.Walk.length_eq_zero_iff.2 hn
    unfold depth at h; omega
  have hadj := p.adj_penultimate hnn
  refine ⟨p.penultimate, hadj, ?_⟩
  have h1 := SimpleGraph.dist_le p.dropLast
  have h2 : p.dropLast.length + 1 = p.length := by
    rw [SimpleGraph.Walk.length_dropLast_add_one hnn]
  have h3 := depth_adj hadj
  unfold depth at h3 ⊢; omega

/-! ## The invariant of a phase

Phase `k ≥ 1` colours the nodes at distance `k`.  The shade `o` is the old one, `o + 1` the new one. -/

/-- `v` is finished in this phase: deleted, or live in the new shade -/
def Done (w : GraphWorld) (o : ℕ) (col : Fin w.n → Fin 8) (v : Fin w.n) : Prop :=
  col v = 7 ∨ col v = mkCol (depth w v) (o + 1)

/-- the invariant of the colours in phase `k` with old shade `o` -/
structure CInv (w : GraphWorld) (k o : ℕ) (col : Fin w.n → Fin 8) : Prop where
  /-- a node is unvisited, deleted, live and old, or live and new, at the right distances -/
  kind : ∀ v, (col v = 0 ∧ k ≤ depth w v) ∨ (col v = 7 ∧ depth w v ≤ k) ∨
    (col v = mkCol (depth w v) o ∧ depth w v < k) ∨
    (col v = mkCol (depth w v) (o + 1) ∧ depth w v ≤ k)
  /-- the children of a deleted node are deleted -/
  del : ∀ v u, w.G.Adj v u → depth w u = depth w v + 1 → col v = 7 → col u = 7
  /-- the children of a new node are finished, up to distance `k` -/
  new : ∀ v u, w.G.Adj v u → depth w u = depth w v + 1 → col v = mkCol (depth w v) (o + 1) →
    depth w u ≤ k → Done w o col u
  /-- a new node at distance less than `k` has a new child -/
  wit : ∀ v, col v = mkCol (depth w v) (o + 1) → depth w v < k →
    ∃ u, w.G.Adj v u ∧ depth w u = depth w v + 1 ∧ col u = mkCol (depth w u) (o + 1)

/-- the invariant of a configuration in phase `k` -/
structure Good (w : GraphWorld) (k o : ℕ) (c : ViewAgent.Conf (Fin 8) w) : Prop
    extends CInv w k o c.col where
  /-- the agent is at an old node, or at an unvisited node at distance `k` -/
  here : c.col c.pos = mkCol (depth w c.pos) o ∨ (c.col c.pos = 0 ∧ depth w c.pos = k)
  one_le : 1 ≤ k

/-- `x` may be written at `p` to finish it -/
def Closes (w : GraphWorld) (k o : ℕ) (col : Fin w.n → Fin 8) (p : Fin w.n) (x : Fin 8) : Prop :=
  (x = 7 ∧ ∀ u, w.G.Adj p u → depth w u = depth w p + 1 → col u = 7) ∨
  (x = mkCol (depth w p) (o + 1) ∧
    (∀ u, w.G.Adj p u → depth w u = depth w p + 1 → depth w u ≤ k → Done w o col u) ∧
    (depth w p < k →
      ∃ u, w.G.Adj p u ∧ depth w u = depth w p + 1 ∧ col u = mkCol (depth w u) (o + 1)))

section Invariant

variable {w : GraphWorld} {k o : ℕ} {col : Fin w.n → Fin 8}

theorem CInv.label (h : CInv w k o col) {u : Fin w.n} {l g : ℕ} (hu : col u = mkCol l g) :
    depth w u % 3 = l % 3 := by
  rcases h.kind u with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact (mkCol_ne_zero _ _ (hu.symm.trans h1)).elim
  · exact (mkCol_ne_seven _ _ (hu.symm.trans h1)).elim
  · exact (mkCol_inj.1 (h1.symm.trans hu)).1
  · exact (mkCol_inj.1 (h1.symm.trans hu)).1

theorem CInv.child (h : CInv w k o col) {p u : Fin w.n} (ha : w.G.Adj p u) {g : ℕ}
    (hu : col u = mkCol (depth w p + 1) g) : depth w u = depth w p + 1 := by
  have h1 := h.label hu
  have h2 := depth_adj ha
  have h3 := depth_adj ha.symm
  omega

theorem CInv.parent (h : CInv w k o col) {p u : Fin w.n} (ha : w.G.Adj p u) {g : ℕ}
    (hu : col u = mkCol (depth w p + 2) g) : depth w p = depth w u + 1 := by
  have h1 := h.label hu
  have h2 := depth_adj ha
  have h3 := depth_adj ha.symm
  omega

/-- **The parents of an unfinished node are live and old.** -/
theorem CInv.old_parent (h : CInv w k o col) {u v : Fin w.n} (hv : ¬ Done w o col v)
    (hk : depth w v ≤ k) (ha : w.G.Adj u v) (hd : depth w v = depth w u + 1) :
    col u = mkCol (depth w u) o := by
  rcases h.kind u with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · omega
  · exact (hv (Or.inl (h.del u v ha hd h1))).elim
  · exact h1
  · exact (hv (h.new u v ha hd h1 hk)).elim

theorem not_done_old {v : Fin w.n} (h : col v = mkCol (depth w v) o) : ¬ Done w o col v := by
  rintro (h1 | h1)
  · exact mkCol_ne_seven _ _ (h.symm.trans h1)
  · exact mkCol_ne_succ _ _ _ (h.symm.trans h1)

theorem not_done_zero {v : Fin w.n} (h : col v = 0) : ¬ Done w o col v := by
  rintro (h1 | h1)
  · exact seven_ne_zero (h1.symm.trans h)
  · exact mkCol_ne_zero _ _ (h1.symm.trans h)

theorem CInv.old_lt (h : CInv w k o col) {v : Fin w.n} (hv : col v = mkCol (depth w v) o) :
    depth w v < k := by
  rcases h.kind v with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
  · exact (mkCol_ne_zero _ _ (hv.symm.trans h1)).elim
  · exact (mkCol_ne_seven _ _ (hv.symm.trans h1)).elim
  · exact h1
  · exact (mkCol_ne_succ _ _ _ (hv.symm.trans h1)).elim

theorem CInv.zero_le (h : CInv w k o col) {v : Fin w.n} (hv : col v = 0) : k ≤ depth w v := by
  rcases h.kind v with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1
  · exact (seven_ne_zero (h1.symm.trans hv)).elim
  · exact (mkCol_ne_zero _ _ (h1.symm.trans hv)).elim
  · exact (mkCol_ne_zero _ _ (h1.symm.trans hv)).elim

theorem CInv.nonzero_le (h : CInv w k o col) {v : Fin w.n} (hv : col v ≠ 0) : depth w v ≤ k := by
  rcases h.kind v with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
  · exact (hv h1).elim
  all_goals omega

theorem Good.not_done {c : ViewAgent.Conf (Fin 8) w} (h : Good w k o c) :
    ¬ Done w o c.col c.pos :=
  h.here.elim not_done_old fun h => not_done_zero h.1

theorem Good.depth_le {c : ViewAgent.Conf (Fin 8) w} (h : Good w k o c) : depth w c.pos ≤ k :=
  h.here.elim (fun h1 => (h.old_lt h1).le) fun h => h.2.le

theorem Closes.done {p : Fin w.n} {x : Fin 8} (h : Closes w k o col p x) :
    x = 7 ∨ x = mkCol (depth w p) (o + 1) := h.imp And.left And.left

/-- Finishing a node keeps the invariant. -/
theorem CInv.close (h : CInv w k o col) {p : Fin w.n} (hp : ¬ Done w o col p)
    (hk : depth w p ≤ k) {x : Fin 8} (hx : Closes w k o col p x) :
    CInv w k o (Function.update col p x) := by
  have hself : Function.update col p x p = x := Function.update_self ..
  have hne : ∀ v, v ≠ p → Function.update col p x v = col v := fun v hv =>
    Function.update_of_ne hv ..
  have hdone : ∀ v, Done w o col v → Done w o (Function.update col p x) v := fun v hv => by
    have : v ≠ p := fun e => hp (e ▸ hv)
    unfold Done; rw [hne v this]; exact hv
  have hdp : Done w o (Function.update col p x) p := by
    unfold Done; rw [hself]; exact hx.done
  refine ⟨fun v => ?_, fun v u ha hd h7 => ?_, fun v u ha hd hv hu => ?_, fun v hv hd => ?_⟩
  · by_cases hvp : v = p
    · subst hvp; rw [hself]
      rcases hx.done with h1 | h1
      · exact Or.inr (Or.inl ⟨h1, hk⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h1, hk⟩))
    · rw [hne v hvp]; exact h.kind v
  · by_cases hvp : v = p
    · subst hvp
      have hu : u ≠ v := fun e => ha.ne e.symm
      rw [hself] at h7; rw [hne u hu]
      rcases hx with h1 | h1
      · exact h1.2 u ha hd
      · exact (mkCol_ne_seven _ _ (h1.1.symm.trans h7)).elim
    · rw [hne v hvp] at h7
      have h1 := h.del v u ha hd h7
      have hu : u ≠ p := fun e => hp (e ▸ Or.inl h1)
      rw [hne u hu]; exact h1
  · by_cases hup : u = p
    · rw [hup]; exact hdp
    · by_cases hvp : v = p
      · subst hvp
        rw [hself] at hv
        rcases hx with h1 | h1
        · exact (mkCol_ne_seven _ _ (hv.symm.trans h1.1)).elim
        · exact hdone u (h1.2.1 u ha hd hu)
      · rw [hne v hvp] at hv
        exact hdone u (h.new v u ha hd hv hu)
  · have key : ∃ u, w.G.Adj v u ∧ depth w u = depth w v + 1 ∧
        col u = mkCol (depth w u) (o + 1) := by
      by_cases hvp : v = p
      · subst hvp
        rw [hself] at hv
        rcases hx with h1 | h1
        · exact (mkCol_ne_seven _ _ (hv.symm.trans h1.1)).elim
        · exact h1.2.2 hd
      · rw [hne v hvp] at hv
        exact h.wit v hv hd
    obtain ⟨u, h1, h2, h3⟩ := key
    refine ⟨u, h1, h2, ?_⟩
    rw [hne u fun e => hp (e ▸ Or.inr h3)]; exact h3

/-- Once the start is new, every node up to distance `k` is finished. -/
theorem CInv.clear (h : CInv w k o col) (hs : col w.start = mkCol (depth w w.start) (o + 1)) :
    ∀ d v, depth w v = d → d ≤ k → Done w o col v := by
  intro d
  induction d with
  | zero => intro v hv _; rw [depth_eq_zero hv]; exact Or.inr hs
  | succ d ih =>
    intro v hv hd
    obtain ⟨u, ha, hu⟩ := exists_parent (v := v) (by omega)
    rcases ih u (by omega) (by omega) with h1 | h1
    · exact Or.inl (h.del u v ha hu h1)
    · exact h.new u v ha hu h1 (by omega)

/-- **The next phase**: when the start is recoloured, the two shades exchange their roles. -/
theorem CInv.flip (h : CInv w k o col) (hs : col w.start = mkCol (depth w w.start) (o + 1)) :
    CInv w (k + 1) (o + 1) col := by
  have hc := h.clear hs
  have h2 : ∀ l, mkCol l (o + 1 + 1) = mkCol l o := fun l => mkCol_inj.2 ⟨rfl, by omega⟩
  have hold : ∀ v, col v ≠ mkCol (depth w v) o := fun v hv =>
    not_done_old hv (hc _ v rfl (h.old_lt hv).le)
  refine ⟨fun v => ?_, h.del, fun v u _ _ hv => ?_, fun v hv => ?_⟩
  · rcases h.kind v with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, _⟩ | ⟨h1, h3⟩
    · refine Or.inl ⟨h1, Nat.succ_le_of_lt (lt_of_le_of_ne h3 fun e => ?_)⟩
      exact not_done_zero h1 (hc _ v rfl e.ge)
    · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · exact (hold v h1).elim
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))
  · rw [h2] at hv; exact (hold v hv).elim
  · rw [h2] at hv; exact (hold v hv).elim

/-- **There are finitely many phases**: when the start is recoloured in phase `k`, there is a new node
at distance `k`. -/
theorem CInv.le_diameter (h : CInv w k o col)
    (hs : col w.start = mkCol (depth w w.start) (o + 1)) : k ≤ w.D := by
  have key : ∀ j ≤ k, ∃ v, depth w v = j ∧ col v = mkCol (depth w v) (o + 1) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨w.start, depth_start w, hs⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, hv, hc⟩ := ih (by omega)
      obtain ⟨u, _, h2, h3⟩ := h.wit v hc (by omega)
      exact ⟨u, by omega, h3⟩
  obtain ⟨v, hv, _⟩ := key k le_rfl
  rw [← hv]; exact dist_le_graphDiameter w.conn _ _

end Invariant

/-! ## The number of finished nodes -/

open Classical in
/-- the finished nodes -/
noncomputable def doneSet (w : GraphWorld) (o : ℕ) (col : Fin w.n → Fin 8) : Finset (Fin w.n) :=
  Finset.univ.filter (Done w o col)

theorem mem_doneSet {w : GraphWorld} {o : ℕ} {col : Fin w.n → Fin 8} {v : Fin w.n} :
    v ∈ doneSet w o col ↔ Done w o col v := by simp [doneSet]

theorem doneSet_update {w : GraphWorld} {o : ℕ} {col : Fin w.n → Fin 8} {p : Fin w.n} {x : Fin 8}
    (hp : ¬ Done w o col p) (hx : x = 7 ∨ x = mkCol (depth w p) (o + 1)) :
    (doneSet w o (Function.update col p x)).card = (doneSet w o col).card + 1 := by
  classical
  have : doneSet w o (Function.update col p x) = insert p (doneSet w o col) := by
    ext v
    rw [Finset.mem_insert, mem_doneSet, mem_doneSet]
    by_cases hv : v = p
    · subst hv; simp only [Done, Function.update_self, true_or, iff_true]; exact hx
    · simp only [Done, Function.update_of_ne hv, hv, false_or]
  rw [this, Finset.card_insert_of_notMem (mt mem_doneSet.1 hp)]

/-- The node of the agent and its ancestors are not finished. -/
theorem Good.card_done {w : GraphWorld} {k o : ℕ} {c : ViewAgent.Conf (Fin 8) w}
    (h : Good w k o c) : (doneSet w o c.col).card + depth w c.pos + 1 ≤ w.n := by
  classical
  have key : ∀ i ≤ depth w c.pos, ∃ v, ¬ Done w o c.col v ∧ depth w v + i = depth w c.pos := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨c.pos, h.not_done, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨v, hv, hd⟩ := ih (by omega)
      obtain ⟨u, ha, hu⟩ := exists_parent (v := v) (by omega)
      have := h.depth_le
      exact ⟨u, not_done_old (h.old_parent hv (by omega) ha hu), by omega⟩
  have h1 : Finset.range (depth w c.pos + 1) ⊆ (doneSet w o c.col)ᶜ.image (depth w) := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨v, hv, hd⟩ := key (depth w c.pos - j) (by omega)
    exact Finset.mem_image.2 ⟨v, Finset.mem_compl.2 (mt mem_doneSet.1 hv), by omega⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  have h3 := Finset.card_le_univ (doneSet w o c.col)
  rw [Finset.card_range, Finset.card_compl] at h2
  rw [Fintype.card_fin] at h2 h3
  omega

/-! ## What the agent does in a phase -/

/-- **The four kinds of step in a phase**: stop at the start; finish the node and go to an old parent;
go down to an unvisited or old child; recolour the start and begin the next phase. -/
theorem Good.act {w : GraphWorld} {k o : ℕ} {c : ViewAgent.Conf (Fin 8) w} (h : Good w k o c) :
    (recAgent.act c = (7, .stop) ∧ depth w c.pos = 0 ∧
      ∀ u, w.G.Adj c.pos u → depth w u = depth w c.pos + 1 → c.col u = 7) ∨
    (∃ x, Closes w k o c.col c.pos x ∧ 0 < depth w c.pos ∧
      recAgent.act c = (x, .move (mkCol (depth w c.pos + 2) o)) ∧
      mkCol (depth w c.pos + 2) o ∈ ViewAgent.nbrs c) ∨
    (∃ e, recAgent.act c = (c.col c.pos, .move e) ∧ e ∈ ViewAgent.nbrs c ∧
      depth w c.pos < k ∧ (e = 0 ∨ e = mkCol (depth w c.pos + 1) o)) ∨
    (Closes w k o c.col c.pos (mkCol (depth w c.pos) (o + 1)) ∧ depth w c.pos = 0 ∧
      recAgent.act c = (mkCol (depth w c.pos) (o + 1), .move (mkCol (depth w c.pos + 1) (o + 1))) ∧
      mkCol (depth w c.pos + 1) (o + 1) ∈ ViewAgent.nbrs c) := by
  have hmem : ∀ {x}, x ∈ ViewAgent.nbrs c ↔ ∃ u, w.G.Adj c.pos u ∧ c.col u = x :=
    ViewAgent.mem_nbrs
  have hact0 : recAgent.act c = recRule (c.col c.pos) (ViewAgent.nbrs c) := rfl
  have hpar : 0 < depth w c.pos → mkCol (depth w c.pos + 2) o ∈ ViewAgent.nbrs c ∧
      mkCol (depth w c.pos + 2) (o + 1) ∉ ViewAgent.nbrs c := by
    intro hD
    constructor
    · obtain ⟨u, ha, hu⟩ := exists_parent hD
      refine hmem.2 ⟨u, ha.symm, ?_⟩
      rw [h.old_parent h.not_done h.depth_le ha hu]
      exact mkCol_inj.2 ⟨by omega, rfl⟩
    · intro hx
      obtain ⟨u, ha, hu⟩ := hmem.1 hx
      have hd := h.parent ha hu
      have := h.old_parent h.not_done h.depth_le ha.symm hd
      exact mkCol_ne_succ _ _ _ (this.symm.trans hu)
  have hroot : depth w c.pos = 0 → ∀ g, mkCol (depth w c.pos + 2) g ∉ ViewAgent.nbrs c := by
    intro hD g hx
    obtain ⟨u, ha, hu⟩ := hmem.1 hx
    have := h.parent ha hu
    omega
  have hact : recAgent.act c = ruleAt (c.col c.pos) (depth w c.pos) (ViewAgent.nbrs c) := by
    rw [hact0, recRule]
    refine ruleAt_congr _ ?_
    rcases h.here with h1 | ⟨h1, h2⟩
    · rw [ite_eq_right (by rw [h1]; exact mkCol_ne_zero _ _), h1, lab_mkCol]; omega
    · have hk := h.one_le
      rw [ite_eq_left h1, freshLab_eq (has_of_mem (hpar (by omega)).1)]
      · omega
      · intro hx
        obtain ⟨g, hg⟩ := hx.exists
        obtain ⟨u, ha, hu⟩ := hmem.1 hg
        have h3 := h.child ha hu
        have h4 := h.nonzero_le (v := u) (by rw [hu]; exact mkCol_ne_zero _ _)
        omega
  by_cases hdel : 0 ∉ ViewAgent.nbrs c ∧ ¬ Has (ViewAgent.nbrs c) (depth w c.pos + 1)
  · have hch : ∀ u, w.G.Adj c.pos u → depth w u = depth w c.pos + 1 → c.col u = 7 := by
      intro u ha hd
      rcases h.kind u with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hdel.1 (hmem.2 ⟨u, ha, h1⟩)).elim
      · exact h1
      · rw [hd] at h1; exact (hdel.2 (has_of_mem (hmem.2 ⟨u, ha, h1⟩))).elim
      · rw [hd] at h1; exact (hdel.2 (has_of_mem (hmem.2 ⟨u, ha, h1⟩))).elim
    rw [ruleAt, ite_eq_left hdel] at hact
    rcases Nat.eq_zero_or_pos (depth w c.pos) with hD | hD
    · rw [upAct_root _ (hroot hD)] at hact
      exact Or.inl ⟨hact, hD, hch⟩
    · rw [upAct_parent _ (hpar hD).1 (hpar hD).2] at hact
      exact Or.inr (Or.inl ⟨7, Or.inl ⟨rfl, hch⟩, hD, hact, (hpar hD).1⟩)
  · rw [ruleAt, ite_eq_right hdel] at hact
    rcases h.here with h1 | ⟨h1, h2⟩
    · have hlt := h.old_lt h1
      rw [ite_eq_right (by rw [h1]; exact mkCol_ne_zero _ _)] at hact
      have hs1 : ∀ l, mkCol l (shade (c.col c.pos)) = mkCol l o := fun l => by
        rw [h1, shade_mkCol]; exact mkCol_inj.2 ⟨rfl, by omega⟩
      have hs2 : ∀ l, mkCol l (shade (c.col c.pos) + 1) = mkCol l (o + 1) := fun l => by
        rw [h1, shade_mkCol]; exact mkCol_inj.2 ⟨rfl, by omega⟩
      rw [hs1, hs2, hs2] at hact
      by_cases h0 : 0 ∈ ViewAgent.nbrs c
      · rw [ite_eq_left h0] at hact
        exact Or.inr (Or.inr (Or.inl ⟨0, hact, h0, hlt, Or.inl rfl⟩))
      rw [ite_eq_right h0] at hact
      by_cases ho : mkCol (depth w c.pos + 1) o ∈ ViewAgent.nbrs c
      · rw [ite_eq_left ho] at hact
        exact Or.inr (Or.inr (Or.inl ⟨_, hact, ho, hlt, Or.inr rfl⟩))
      rw [ite_eq_right ho] at hact
      have hn : mkCol (depth w c.pos + 1) (o + 1) ∈ ViewAgent.nbrs c := by
        have hH : Has (ViewAgent.nbrs c) (depth w c.pos + 1) := by
          by_contra hH; exact hdel ⟨h0, hH⟩
        obtain ⟨g, hg⟩ := hH.exists
        rcases (by omega : g % 2 = o % 2 ∨ g % 2 = (o + 1) % 2) with e | e
        · rw [mkCol_inj.2 ⟨rfl, e⟩] at hg; exact (ho hg).elim
        · rwa [mkCol_inj.2 ⟨rfl, e⟩] at hg
      have hcl : Closes w k o c.col c.pos (mkCol (depth w c.pos) (o + 1)) := by
        refine Or.inr ⟨rfl, fun u ha hd _ => ?_, fun _ => ?_⟩
        · rcases h.kind u with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩
          · exact (h0 (hmem.2 ⟨u, ha, h3⟩)).elim
          · exact Or.inl h3
          · rw [hd] at h3; exact (ho (hmem.2 ⟨u, ha, h3⟩)).elim
          · exact Or.inr h3
        · obtain ⟨u, ha, hu⟩ := hmem.1 hn
          have hd := h.child ha hu
          exact ⟨u, ha, hd, by rw [hd]; exact hu⟩
      rcases Nat.eq_zero_or_pos (depth w c.pos) with hD | hD
      · rw [upAct_root _ (hroot hD)] at hact
        exact Or.inr (Or.inr (Or.inr ⟨hcl, hD, hact, hn⟩))
      · rw [upAct_parent _ (hpar hD).1 (hpar hD).2] at hact
        exact Or.inr (Or.inl ⟨_, hcl, hD, hact, (hpar hD).1⟩)
    · have hD : 0 < depth w c.pos := by have := h.one_le; omega
      rw [ite_eq_left h1, freshShade (hpar hD).1 (hpar hD).2,
        upAct_parent _ (hpar hD).1 (hpar hD).2] at hact
      exact Or.inr (Or.inl ⟨_, Or.inr ⟨rfl, fun u _ hd hu => by omega, fun hlt => by omega⟩, hD,
        hact, (hpar hD).1⟩)

/-- **One step**: inside a phase `2 · #finished + d(pos)` grows by one; otherwise the start is
recoloured and the next phase begins. -/
theorem Good.step {w : GraphWorld} {k o : ℕ} {c c' : ViewAgent.Conf (Fin 8) w}
    (h : Good w k o c) (hs : recAgent.Step c c') :
    (Good w k o c' ∧ 2 * (doneSet w o c'.col).card + depth w c'.pos =
      2 * (doneSet w o c.col).card + depth w c.pos + 1) ∨
    (Good w (k + 1) (o + 1) c' ∧ k ≤ w.D ∧ depth w c.pos = 0 ∧ depth w c'.pos = 1) := by
  rcases h.act with ⟨ha, -, -⟩ | ⟨x, hx, hD, ha, -⟩ | ⟨e, ha, -, hlt, he⟩ | ⟨hx, hD, ha, -⟩
  · cases hs with
    | move hm _ _ => rw [ha] at hm; cases hm
    | stay hm => rw [ha] at hm; cases hm
  · cases hs with
    | stay hm => rw [ha] at hm; cases hm
    | @move d u hm hu hd =>
      rw [ha] at hm ⊢
      cases hm
      have hdu := h.parent hu hd
      have hne : u ≠ c.pos := hu.ne'
      left
      refine ⟨⟨h.toCInv.close h.not_done h.depth_le hx, Or.inl ?_, h.one_le⟩, ?_⟩
      · show Function.update c.col c.pos x u = mkCol (depth w u) o
        rw [Function.update_of_ne hne, hd]; exact mkCol_inj.2 ⟨by omega, rfl⟩
      · show 2 * (doneSet w o (Function.update c.col c.pos x)).card + depth w u = _
        rw [doneSet_update h.not_done hx.done]; omega
  · cases hs with
    | stay hm => rw [ha] at hm; cases hm
    | @move d u hm hu hd =>
      rw [ha] at hm ⊢
      cases hm
      left
      have hself : Function.update c.col c.pos (c.col c.pos) = c.col := Function.update_eq_self ..
      have hdu : depth w u = depth w c.pos + 1 ∧
          (c.col u = mkCol (depth w u) o ∨ (c.col u = 0 ∧ depth w u = k)) := by
        rcases he with he | he
        · have h1 := h.zero_le (hd.trans he)
          have h2 := depth_adj hu
          exact ⟨by omega, Or.inr ⟨hd.trans he, by omega⟩⟩
        · have h1 := h.child hu (hd.trans he)
          exact ⟨h1, Or.inl (by rw [h1]; exact hd.trans he)⟩
      show Good w k o ⟨u, Function.update c.col c.pos (c.col c.pos)⟩ ∧
        2 * (doneSet w o (Function.update c.col c.pos (c.col c.pos))).card + depth w u = _
      rw [hself]
      exact ⟨⟨h.toCInv, hdu.2, h.one_le⟩, by omega⟩
  · cases hs with
    | stay hm => rw [ha] at hm; cases hm
    | @move d u hm hu hd =>
      rw [ha] at hm ⊢
      cases hm
      right
      have hdu := h.child hu hd
      have hne : u ≠ c.pos := hu.ne'
      have hinv := h.toCInv.close h.not_done h.depth_le hx
      have hst : Function.update c.col c.pos (mkCol (depth w c.pos) (o + 1)) w.start =
          mkCol (depth w w.start) (o + 1) := by
        rw [← depth_eq_zero hD, Function.update_self]
      refine ⟨⟨hinv.flip hst, Or.inl ?_, by omega⟩, hinv.le_diameter hst, hD, ?_⟩
      · show Function.update c.col c.pos _ u = mkCol (depth w u) (o + 1)
        rw [Function.update_of_ne hne, hd, hdu]
      · show depth w u = 1
        omega

/-! ## The first step -/

theorem start_act {w : GraphWorld} {u : Fin w.n} (hu : w.G.Adj w.start u) :
    recAgent.act (recAgent.start w) = (mkCol 0 1, .move 0) := by
  have hall : ∀ x ∈ ViewAgent.nbrs (recAgent.start w), x = 0 := fun x hx => by
    obtain ⟨v, _, hv⟩ := ViewAgent.mem_nbrs.1 hx; exact hv.symm
  have h0 : (0 : Fin 8) ∈ ViewAgent.nbrs (recAgent.start w) := ViewAgent.mem_nbrs.2 ⟨u, hu, rfl⟩
  have hm : ∀ l g, mkCol l g ∉ ViewAgent.nbrs (recAgent.start w) := fun l g hx =>
    mkCol_ne_zero l g (hall _ hx)
  have hH : ∀ l, ¬ Has (ViewAgent.nbrs (recAgent.start w)) l := fun l hx =>
    hx.elim (hm _ _) (hm _ _)
  show recRule 0 (ViewAgent.nbrs (recAgent.start w)) = _
  simp [recRule, ruleAt, freshLab, upAct, h0, hm, hH]

theorem start_act_alone {w : GraphWorld} (hu : ∀ u, ¬ w.G.Adj w.start u) :
    recAgent.act (recAgent.start w) = (7, .stop) := by
  have hm : ∀ x, x ∉ ViewAgent.nbrs (recAgent.start w) := fun x hx => by
    obtain ⟨v, hv, _⟩ := ViewAgent.mem_nbrs.1 hx; exact hu v hv
  show recRule 0 (ViewAgent.nbrs (recAgent.start w)) = _
  simp [recRule, ruleAt, freshLab, upAct, hm, Has]

/-- The first step colours the start and begins phase 1. -/
theorem start_step {w : GraphWorld} {c' : ViewAgent.Conf (Fin 8) w}
    (hs : recAgent.Step (recAgent.start w) c') : Good w 1 1 c' ∧ depth w c'.pos = 1 := by
  cases hs with
  | stay hm =>
    by_cases hu : ∃ u, w.G.Adj w.start u
    · obtain ⟨u, hu⟩ := hu; rw [start_act hu] at hm; cases hm
    · rw [start_act_alone (not_exists.1 hu)] at hm; cases hm
  | @move d u hm hu hd =>
    have hu' : w.G.Adj w.start u := hu
    rw [start_act hu']
    have hdu : depth w u = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hu'
    show Good w 1 1 ⟨u, Function.update (fun _ => (0 : Fin 8)) w.start (mkCol 0 1)⟩ ∧ depth w u = 1
    have hcol : ∀ v, (v = w.start ∧
        Function.update (fun _ => (0 : Fin 8)) w.start (mkCol 0 1) v = mkCol (depth w v) 1) ∨
        (v ≠ w.start ∧ Function.update (fun _ => (0 : Fin 8)) w.start (mkCol 0 1) v = 0) := by
      intro v
      by_cases hv : v = w.start
      · subst hv; exact Or.inl ⟨rfl, by rw [Function.update_self, depth_start]⟩
      · exact Or.inr ⟨hv, Function.update_of_ne hv ..⟩
    refine ⟨⟨⟨fun v => ?_, fun v _ _ _ h7 => ?_, fun v _ _ _ hv => ?_, fun v hv => ?_⟩, ?_, le_rfl⟩,
      hdu⟩
    · rcases hcol v with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inr (Or.inr (Or.inl ⟨h2, ?_⟩)); rw [h1, depth_start]; exact one_pos
      · exact Or.inl ⟨h2, Nat.pos_of_ne_zero fun h => h1 (depth_eq_zero h)⟩
    · rcases hcol v with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (mkCol_ne_seven _ _ (h2.symm.trans h7)).elim
      · exact (seven_ne_zero (h7.symm.trans h2)).elim
    · rcases hcol v with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (mkCol_ne_succ _ _ _ (h2.symm.trans hv)).elim
      · exact (mkCol_ne_zero _ _ (hv.symm.trans h2)).elim
    · rcases hcol v with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (mkCol_ne_succ _ _ _ (h2.symm.trans hv)).elim
      · exact (mkCol_ne_zero _ _ (hv.symm.trans h2)).elim
    · rcases hcol u with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hu'.ne h1.symm).elim
      · exact Or.inr ⟨h2, hdu⟩

/-! ## Runs -/

/-- **Every configuration of a run after the first is in a phase `k ≤ D + 1`**, and the phases before
it took at most `2(n-1)` steps each. -/
theorem run_inv {w : GraphWorld} {ρ : ℕ → ViewAgent.Conf (Fin 8) w} {T : ℕ}
    (hr : recAgent.IsRun w ρ T) : ∀ t, t + 1 ≤ T → ∃ j o, Good w (j + 1) o (ρ (t + 1)) ∧ j ≤ w.D ∧
      t + 1 ≤ 2 * (w.n - 1) * j +
        (2 * (doneSet w o (ρ (t + 1)).col).card + depth w (ρ (t + 1)).pos) := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hs := hr.2 0 ht
    rw [hr.1] at hs
    obtain ⟨h1, h2⟩ := start_step hs
    exact ⟨0, 1, h1, Nat.zero_le _, by omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨j, o, hg, hj, hb⟩ := ih (by omega)
    rcases hg.step (hr.2 (t + 1) ht) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨j, o, h1, hj, by omega⟩
    · refine ⟨j + 1, o + 1, h1, h2, ?_⟩
      have h5 := hg.card_done
      have h6 : 2 * (w.n - 1) * (j + 1) = 2 * (w.n - 1) * j + 2 * (w.n - 1) := Nat.mul_succ _ _
      omega

/-- A node whose colour is not `c₀` was visited. -/
theorem visited_of_col {w : GraphWorld} {ρ : ℕ → ViewAgent.Conf (Fin 8) w} {T : ℕ}
    (hr : recAgent.IsRun w ρ T) : ∀ t ≤ T, ∀ v, (ρ t).col v ≠ 0 → ∃ s ≤ t, (ρ s).pos = v := by
  intro t
  induction t with
  | zero => intro _ v hv; rw [hr.1] at hv; exact (hv rfl).elim
  | succ t ih =>
    intro ht v hv
    by_cases hp : v = (ρ t).pos
    · exact ⟨t, Nat.le_succ t, hp.symm⟩
    · have hc : (ρ (t + 1)).col v = (ρ t).col v := by
        have hs := hr.2 t ht
        generalize ρ (t + 1) = c' at hs
        cases hs with
        | move _ _ _ => exact Function.update_of_ne hp ..
        | stay _ => exact Function.update_of_ne hp ..
      rw [hc] at hv
      obtain ⟨s, hs, h⟩ := ih (by omega) v hv
      exact ⟨s, by omega, h⟩

/-- **The time of Recolorer**: every run has at most `2(n-1)(D+1)` steps.  Not in the source. -/
theorem recolorer_runsWithin (w : GraphWorld) :
    recolorer.agent.RunsWithin w (2 * (w.n - 1) * (w.D + 1)) := by
  intro ρ T hr
  rcases T with _ | T
  · exact Nat.zero_le _
  · obtain ⟨j, o, hg, hj, hb⟩ := run_inv hr T le_rfl
    have h1 := hg.card_done
    have h2 : 2 * (w.n - 1) * j ≤ 2 * (w.n - 1) * w.D := Nat.mul_le_mul_left _ hj
    have h3 : 2 * (w.n - 1) * (w.D + 1) = 2 * (w.n - 1) * w.D + 2 * (w.n - 1) := Nat.mul_succ _ _
    omega

/-- If an agent stops at the start and the children of the start are deleted, all other nodes are. -/
theorem all_deleted {w : GraphWorld} {k o : ℕ} {col : Fin w.n → Fin 8} (h : CInv w k o col)
    (hs : ∀ u, w.G.Adj w.start u → depth w u = depth w w.start + 1 → col u = 7) :
    ∀ d v, depth w v = d → v = w.start ∨ col v = 7 := by
  intro d
  induction d with
  | zero => exact fun v hv => Or.inl (depth_eq_zero hv)
  | succ d ih =>
    intro v hv
    obtain ⟨u, ha, hu⟩ := exists_parent (v := v) (by omega)
    rcases ih u (by omega) with rfl | h1
    · exact Or.inr (hs v ha hu)
    · exact Or.inr (h.del u v ha hu h1)

/-- **Theorem 11 of [Bockenhauer2023Inports]** (p. 40): Recolorer explores every finite connected
graph from every start, against every adversary, returns to the start and stops. -/
theorem recolorer_solves (w : GraphWorld) : model_recolourable.Solves recolorer w := by
  refine ⟨(recolorer_runsWithin w).no_infinite, ?_⟩
  show ∀ (ρ : ℕ → ViewAgent.Conf (Fin 8) w) (T : ℕ), recAgent.IsRun w ρ T →
    (¬ ∃ c, recAgent.Step (ρ T) c) →
    recAgent.Stops (ρ T) ∧ (ρ T).pos = w.start ∧ ∀ v, ∃ t ≤ T, (ρ t).pos = v
  intro ρ T hr hend
  have hstart : ∃ t ≤ T, (ρ t).pos = w.start := ⟨0, Nat.zero_le _, by rw [hr.1]; rfl⟩
  have hno : ∀ {x e}, recAgent.act (ρ T) = (x, .move e) → e ∉ ViewAgent.nbrs (ρ T) := by
    intro x e ha he
    obtain ⟨u, hu, hd⟩ := ViewAgent.mem_nbrs.1 he
    exact hend ⟨_, .move (by rw [ha]) hu hd⟩
  rcases T with _ | T
  · have halone : ∀ u, ¬ w.G.Adj w.start u := fun u hu => by
      have h1 := start_act hu
      rw [← hr.1] at h1
      refine hno h1 (ViewAgent.mem_nbrs.2 ⟨u, ?_, ?_⟩)
      · rw [hr.1]; exact hu
      · rw [hr.1]; rfl
    refine ⟨?_, by rw [hr.1]; rfl, fun v => ?_⟩
    · show (recAgent.act (ρ 0)).2 = .stop
      rw [hr.1, start_act_alone halone]
    · have hv : v = w.start := by
        by_contra hv
        have : Nontrivial (Fin w.n) := ⟨v, w.start, hv⟩
        obtain ⟨u, hu⟩ := (w.G.degree_pos_iff_exists_adj w.start).1 (w.deg_pos w.start)
        exact halone u hu
      rw [hv]; exact hstart
  · obtain ⟨j, o, hg, -, -⟩ := run_inv hr T le_rfl
    rcases hg.act with ⟨ha, hD, hch⟩ | ⟨x, -, -, ha, hm⟩ | ⟨e, ha, hm, -⟩ | ⟨-, -, ha, hm⟩
    · have hpos := depth_eq_zero hD
      refine ⟨by rw [ViewAgent.Stops, ha], hpos, fun v => ?_⟩
      rw [hpos] at hch
      rcases all_deleted hg.toCInv hch _ v rfl with rfl | h7
      · exact hstart
      · exact visited_of_col hr _ le_rfl v (by rw [h7]; exact seven_ne_zero)
    · exact (hno ha hm).elim
    · exact (hno ha hm).elim
    · exact (hno ha hm).elim

/-- The time of the model, for Recolorer: at most `2(n-1)(D+1)`.  Not in the source. -/
theorem recolorer_time (w : GraphWorld) : model_recolourable.timeBounded recolorer w ∧
    model_recolourable.time recolorer w ≤ 2 * (w.n - 1) * (w.D + 1) :=
  ⟨⟨_, recolorer_runsWithin w⟩,
    csSup_le ⟨0, fun _ => recAgent.start w, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      fun _ ⟨ρ, hr⟩ => recolorer_runsWithin w ρ _ hr⟩

/-! ## The lower bound on the time -/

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

/-- every solver of an instance needs `n - 1` steps on it -/
theorem size_le_time {a : BoundedViewAgent} {w : GraphWorld} (h : model_recolourable.Solves a w)
    (hb : model_recolourable.timeBounded a w) : w.n ≤ model_recolourable.time a w + 1 := by
  obtain ⟨T, hT, hn⟩ := size_le_of_run h
  obtain ⟨B, hB⟩ := hb
  have : T ≤ sSup (runLengths a.agent w) := le_csSup ⟨B, fun _ ⟨ρ, hr⟩ => hB ρ _ hr⟩ hT
  exact hn.trans (Nat.succ_le_succ this)

/-- the path of `N + 1` nodes, started at an end -/
noncomputable def pathWorld (N : ℕ) : GraphWorld :=
  ⟨N + 1, SimpleGraph.pathGraph (N + 1), Classical.decRel _, SimpleGraph.pathGraph_connected N, 0⟩

/-! ## The one-node graph and the agent that stops at once -/

/-- the graph with one node -/
def oneNode : GraphWorld :=
  ⟨1, ⊥, fun _ _ => .isFalse id, (SimpleGraph.IsTree.of_subsingleton).connected, 0⟩

/-- the agent that stops at once, with one colour -/
def stopper : BoundedViewAgent := ⟨1, ⟨0, fun c _ => (c, .stop)⟩⟩

/-- **A failing algorithm**: the agent that stops at once solves exactly the one-node graph. -/
theorem stopper_solves_iff (w : GraphWorld) : model_recolourable.Solves stopper w ↔ w.n = 1 := by
  have hno : ∀ c : ViewAgent.Conf (Fin 1) w, ¬ ∃ c', stopper.agent.Step c c' :=
    fun c => (ViewAgent.no_step_iff _ c).2 (Or.inl rfl)
  constructor
  · intro h
    obtain ⟨T, ⟨ρ, hr⟩, hT⟩ := size_le_of_run h
    have h0 : T = 0 := by
      by_contra hne
      exact hno _ ⟨_, hr.2 0 (Nat.pos_of_ne_zero hne)⟩
    have := w.start.pos
    omega
  · intro hn
    have : Subsingleton (Fin w.n) := by rw [hn]; infer_instance
    refine ⟨?_, fun ρ T _ _ => ⟨rfl, Subsingleton.elim _ _,
      fun v => ⟨0, Nat.zero_le _, Subsingleton.elim _ _⟩⟩⟩
    rintro ⟨ρ, hρ⟩
    exact hno _ ⟨_, (hρ 1).2 0 Nat.one_pos⟩

end Recolourable

/-! ## The rows -/

/-- **Row `obligation_Bockenhauer2023Inports_recolourable_0`** (Theorem 11, p. 40): one agent without
memory and with eight colours, `c₀` included, explores every finite connected graph. -/
theorem Bockenhauer2023Inports_recolourable_0_at_model :
    Claims.exploration_recolourable.obligation_Bockenhauer2023Inports_recolourable_0
      model_recolourable model_recolourable_assumptions :=
  ⟨recolorer, 0, ⟨oneNode, trivial, trivial⟩, fun _ _ => le_refl 8, fun _ _ => rfl, trivial,
    fun w _ => recolorer_solves w⟩

/-- **Row `obligation_lb_Bojko2022Dual_recolourable_1`** (p. 1): the time is `Ω(n)`. -/
theorem lb_Bojko2022Dual_recolourable_1_at_model :
    Claims.exploration_recolourable.obligation_lb_Bojko2022Dual_recolourable_1
      model_recolourable model_recolourable_assumptions := by
  intro a hs
  refine ⟨1, one_pos, fun N => ⟨pathWorld N, trivial, Nat.le_succ N, ?_⟩⟩
  by_cases hb : model_recolourable.timeBounded a (pathWorld N)
  · right
    have := size_le_time (hs _ trivial) hb
    show (pathWorld N).n ≤ 1 * _ + 1
    rw [one_mul]; exact this
  · exact Or.inl hb

/-- **The per-instance shape that the row `obligation_lb_Hiraoka2026Block_recolourable_0` had until
29 Dec 2026 is false**: it asks an agent
with fewer than four colours to fail on every graph, and the agent that stops at once solves the
one-node graph.  This refutes the per-instance shape of the row, not Theorem 13 of
[Hiraoka2026Block], which is about all subcubic pseudotrees at once. -/
theorem lb_Hiraoka2026Block_recolourable_0_false :
    ¬ Needs model_recolourable (fun alg _ => model_recolourable.colours alg) 4 :=
  fun h => h stopper oneNode trivial (show 1 < 4 by omega) ((stopper_solves_iff oneNode).2 rfl)

end MobilityMatters.Survey.ExplorationRecolourable
