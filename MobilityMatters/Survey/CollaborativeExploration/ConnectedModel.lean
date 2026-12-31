module

public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Formalization.Framework.Core
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-!
# The model of the variant `connected` of the family `collaborative-exploration`

Hand-written leaf module of hub task 7030 (contract approved by the coordinator, 24 Dec 2026): a team
of robots explores an unknown graph from a root, its occupied nodes must be connected in every round,
and its time is compared with the optimum of a team under the same restriction that knows the graph.

**Source.** [Mutzari2026Competitive] (pages of the PDF; p. 1 is p. 297 of the proceedings).  Model:
Section 3, pp. 2-3.  Corollary 3 (p. 5): overhead `O(max(√D, log k) log k)`.  Theorem 4 (p. 5):
overhead `O(k^(1/3) log k)`.  Both are for `n ≤ k` (title of Section 4, p. 3).  Algorithms 1 and 2 use
no random choices.  `D` is the radius from the root.

| source | Lean name | status |
|---|---|---|
| pp. 2-3 rooted connected graph, team of `k` at the root; distinct labels (survey) | `CCWorld` | DEFINITION |
| p. 3 radius `D` from the root | `CCWorld.radius` | DEFINITION |
| p. 2 connected configuration, transition; p. 3 `t`-traversal | `CCWorld.ConnectedAt`, `CCWorld.Trans`, `CCWorld.Traversal` | DEFINITION |
| p. 3 what the team learns at a visited node | `CCView`, `ccView` | DEFINITION; neighbour labels are OUR READING (Q1) |
| pp. 2-3 deterministic centralised program and its run | `CCAlgo`, `ccRun` | DEFINITION |
| p. 3 termination at the root, runtime | `CCGoalAt`, `CCSolves`, `ccTime` | DEFINITION |
| p. 3 `Runtime*` for a connected team | `ccOpt` (no return), `ccOptReturn` (with return) | DEFINITION; `ccOpt` is OUR READING (Q2) |
| the model | `model_connected` | DEFINITION; its assumptions are the survey's: `Claims.collaborative_exploration.model_connected_assumptions`, PROVED in the claims file, which imports this file |
| Corollary 3 and Theorem 4, p. 5, as one minimum; hypothesis `n ≤ k` | `ccRowMutzari` | STATED here; PROVED by our own program, `ccRowMutzari_proved` (`Connected/Program.lean`, hub task 7036) |
| contribution sentence, p. 2; hypothesis `n ≤ k` | `ccRowMutzariIntro` | STATED here; PROVED by our own program, `ccRowMutzariIntro_proved` (same file) |
| (ours) the form of p. 2 implies the form of p. 5 | `ccRow_of_intro` | PROVED |
| (ours) the row over the optimum with return | `ccRowMutzariReturn` | STATED here; equivalent to the row by `ccRowMutzari_iff_return` |
| (ours) both readings of the optimum give the same row | `ccRowMutzari_iff_return` | PROVED |
| open question, Section 8, p. 8; no hypothesis on `n` and `k` | `ccOpenSublinear` | STATED ONLY; OUR READING |
| (ours) `ccOpt ≤ ccOptReturn ≤ 2 ccOpt` | `ccOpt_le_return`, `ccOptReturn_le_two_mul` | PROVED |
| (ours) the optimum is finite and attained | `cc_exists_traversal`, `ccOpt_spec` | PROVED |
| (ours) `D ≤ ccOpt` | `cc_radius_le_opt` | PROVED |
| p. 3 "will take precisely D"; hypothesis `n ≤ k` | `ccOpt_eq_radius` | PROVED |
| (ours) a program that solves an instance meets the goal at its runtime, which is at least the optimum with return | `cc_goalAt_time`, `ccOptReturn_le_time` | PROVED |
| (ours) one edge, `k = 2`: a program that explores it in 2 rounds, one that fails | `ccCross_solves`, `ccHaltNow_fails` | PROVED (evidence for no row) |
| (ours) path on three nodes, `n = k = 3`, `D = 2`: optimum 2, a program with runtime 4, within twice the factor of the row | `ccPath_radius`, `ccPath_opt`, `ccPathTour_solves`, `ccPathTour_overhead` | PROVED (evidence for no row) |
| (ours) robots on both ends of that path only are not connected | `ccPath_ends_not_connected` | PROVED |

No row of the survey is proved in this file; the row is proved in `Rows/Connected.lean`.

**Readings approved in the contract.**
* **Q1, neighbour labels (our reading).**  A visited node shows the labels of its neighbours.  The
  paper says only that the team learns "its degree and ... all unexplored edges adjacent to v" (p. 3).
  Elsewhere it writes that after an iteration "all vertices in the subgraph of radius i are visited,
  and the subgraph of radius i + 1 is observed" (p. 3), and it sets "both visibility and proximity to
  one" (p. 8).  With degrees and ports only, the bounds would fail.  Argument BY HAND, NOT PROVED in
  Lean: on the complete graph with `m` nodes and `m + 1` robots a correct program must cross every
  edge before it stops, because a further node placed on an uncrossed edge gives the same run.  That
  takes at least `m(m-1)/(2(m+1))` rounds, about `k/2`, while `D = 1` and the optimum is 1.
* **Q2, the optimum does not return (our reading).**  This follows the definition of a `t`-traversal
  (p. 3) and "will take precisely D" (p. 3).  But p. 3 also defines `Runtime*` as the number of rounds
  "required before termination", which can include the meeting at the root.  The optimum with return
  lies between `ccOpt` and `2 ccOpt`, so the row is the same statement up to its constant in both
  readings (`ccRowMutzari_iff_return`).
* **Q3, the form of the bound.**  The row is the form of p. 5, with `max(√D, log k)`; p. 2 writes
  `O(min(√D, k^(1/3)) log k)`, which is stronger.  The paper has two algorithms, one per bound; asking
  for the minimum from one program that does not know `D` is ours.
* **Q4, the open question.**  The paper asks for "a theoretical upper bound for CCGE under n ≫ k"
  (p. 8).  "Sublinear" is read as: overhead `f k` with `f = o(k)`, one program for all `k`.
* **Nodes, not edges.**  Every node must be visited, as in the definition of a `t`-traversal.  The
  general description on p. 3 ends the exploration when no unexplored edge is left; with neighbour
  labels an edge between two visited nodes is known without being crossed.
* **Connectivity is a duty of the program**: a run with a disconnected configuration misses the goal.

**Measures of `model_connected`.**  `size` is `n`; `team` and `teamAt` are `k`; `time` is `ccTime`,
bounded when the program solves the instance.  `agents` is 0 because the team is read from the
instance; `colours` and `bits` are 0 because the paper does not measure them, so no statement about
them may be read from this model.  `diameter` keeps the default 0, because the `D` of the paper is the
radius from the root: use `CCWorld.radius`.

**Gaps in the printed proofs, found BY HAND, not in Lean.**  They concern the written argument.  They
are not refutations of Corollary 3 or Theorem 4.
* G1. Lemma 1 (p. 4) asks for a tree of size `n ≥ k`; complete exploration needs `n ≤ k`.
* G2. Lemmas 1 and 2 argue on trees.  On graphs the parallel calls of Algorithm 1 can meet in one
  component, so the count of newly discovered nodes on p. 5 can count a node twice.
* G3. The bound `4D/Δ` on the number of Case 3 iterations (p. 5) does not follow as written: the leaves
  that advance need not include the deepest one.  It needs the bracketed remark on that page, that such
  leaves leave the repetition, which Algorithm 2 does not do.
* G4. Corollary 3 runs `Δ_i` iterations for each guess; the count needs `O(D/Δ_i + log k)`.
* G5. Theorem 4 with the fixed `Δ = k^(1/3)` gives a further factor `log k` when `D` is about `k^(1/3)`.
* G6. The minimum of the two bounds needs one program that does not know `D`.
-/


namespace MobilityMatters.Survey.CollaborativeExploration.Connected

open MobilityMatters.Specs MobilityMatters.Formalization

noncomputable section
open Classical

/-- An instance: a finite connected undirected graph with a root, distinct node labels and a team of
`k ≥ 1` robots ([Mutzari2026Competitive] Section 3, pp. 2-3). -/
structure CCWorld where
  n : ℕ
  G : SimpleGraph (Fin n)
  conn : G.Connected
  root : Fin n
  label : Fin n → ℕ
  label_inj : Function.Injective label
  k : ℕ
  k_pos : 0 < k

/-- `D`, the **radius from the root**: the largest distance from the root to a node (p. 3), not the
diameter of the graph. -/
def CCWorld.radius (w : CCWorld) : ℕ := Finset.univ.sup fun v => w.G.dist w.root v

/-- A configuration is connected when the occupied nodes induce a connected subgraph (p. 2).  This is
a condition on positions only. -/
def CCWorld.ConnectedAt (w : CCWorld) (x : Fin w.k → Fin w.n) : Prop :=
  (w.G.induce (Set.range x)).Connected

/-- One round: every robot stays or crosses one edge; robots may share nodes and edges (p. 2). -/
def CCWorld.Trans (w : CCWorld) (x y : Fin w.k → Fin w.n) : Prop :=
  ∀ i, y i = x i ∨ w.G.Adj (x i) (y i)

/-- A connected `T`-traversal (p. 3): all robots start at the root, every configuration up to time `T`
is connected, and every node is occupied at some time `t ≤ T`. -/
structure CCWorld.Traversal (w : CCWorld) (X : ℕ → Fin w.k → Fin w.n) (T : ℕ) : Prop where
  start : ∀ i, X 0 i = w.root
  step : ∀ t < T, w.Trans (X t) (X (t + 1))
  connected : ∀ t ≤ T, w.ConnectedAt (X t)
  explores : TeamExploresBy X T

/-- The connected offline optimum: the least `T` with a connected `T`-traversal of the known graph.
The team need not return to the root (reading Q2 of the module docstring). -/
def ccOpt (w : CCWorld) : ℕ := sInf {T | ∃ X, w.Traversal X T}

/-- The connected offline optimum when the team must also be back at the root at time `T`. -/
def ccOptReturn (w : CCWorld) : ℕ :=
  sInf {T | ∃ X, w.Traversal X T ∧ ∀ i, X T i = w.root}

/-- What the team knows after a round: the labels of the nodes the robots are on, the labels of the
visited nodes, and the edges at visited nodes as pairs of labels.  The labels of the unvisited
neighbours are therefore known (reading Q1 of the module docstring). -/
structure CCView (k : ℕ) where
  pos : Fin k → ℕ
  visited : Finset ℕ
  edges : Finset (ℕ × ℕ)

/-- A deterministic centralised program, one for all team sizes: from `k` and the list of all views so
far (newest first) it gives each robot the label of its next node, or `none` to terminate.  It is not
given `n`, `D` or the graph. -/
structure CCAlgo where
  act : (k : ℕ) → List (CCView k) → Option (Fin k → ℕ)

/-- The state of a run: positions, visited nodes, and the views so far (newest first). -/
structure CCState (w : CCWorld) where
  pos : Fin w.k → Fin w.n
  seen : Finset (Fin w.n)
  hist : List (CCView w.k)

/-- The view of the team when the visited nodes are `seen`. -/
def ccView (w : CCWorld) (pos : Fin w.k → Fin w.n) (seen : Finset (Fin w.n)) : CCView w.k where
  pos := fun i => w.label (pos i)
  visited := seen.image w.label
  edges := (Finset.univ.filter fun e : Fin w.n × Fin w.n => e.1 ∈ seen ∧ w.G.Adj e.1 e.2).image
    fun e => (w.label e.1, w.label e.2)

/-- The robots arrive at `pos`: these nodes become visited and a new view is recorded. -/
def ccArrive (w : CCWorld) (pos : Fin w.k → Fin w.n) (seen : Finset (Fin w.n))
    (hist : List (CCView w.k)) : CCState w :=
  ⟨pos, seen ∪ Finset.univ.image pos, ccView w pos (seen ∪ Finset.univ.image pos) :: hist⟩

/-- The node a robot on `v` reaches when it is sent to label `l`; if no neighbour has that label it
stays. -/
def ccMove (w : CCWorld) (v : Fin w.n) (l : ℕ) : Fin w.n :=
  if h : ∃ u, w.G.Adj v u ∧ w.label u = l then h.choose else v

/-- The run of a program from the root.  After termination the state no longer changes. -/
def ccRun (a : CCAlgo) (w : CCWorld) : ℕ → CCState w
  | 0 => ccArrive w (fun _ => w.root) ∅ []
  | t + 1 =>
    match a.act w.k (ccRun a w t).hist with
    | none => ccRun a w t
    | some g => ccArrive w (fun i => ccMove w ((ccRun a w t).pos i) (g i))
        (ccRun a w t).seen (ccRun a w t).hist

/-- The program declares termination in the state of time `t`. -/
def CCHalted (a : CCAlgo) (w : CCWorld) (t : ℕ) : Prop := a.act w.k (ccRun a w t).hist = none

/-- The goal at time `T`: the program has terminated, all robots are at the root, every node was
visited, and every configuration up to `T` was connected (p. 3). -/
structure CCGoalAt (a : CCAlgo) (w : CCWorld) (T : ℕ) : Prop where
  halted : CCHalted a w T
  home : ∀ i, (ccRun a w T).pos i = w.root
  explores : TeamExploresBy (fun t => (ccRun a w t).pos) T
  connected : ∀ t ≤ T, w.ConnectedAt (ccRun a w t).pos

/-- The program explores the instance. -/
def CCSolves (a : CCAlgo) (w : CCWorld) : Prop := ∃ T, CCGoalAt a w T

/-- Runtime (p. 3): the number of rounds before termination. -/
def ccTime (a : CCAlgo) (w : CCWorld) : ℕ := sInf {T | CCHalted a w T}

/-- The overhead factor of p. 5: `min (max (√D) (log₂ k)) (k^(1/3)) * log₂ k`. -/
def ccFactor (k D : ℕ) : ℝ :=
  min (max (Real.sqrt D) (Real.logb 2 k)) ((k : ℝ) ^ ((1 : ℝ) / 3)) * Real.logb 2 k

/-- The overhead factor as the introduction writes it (p. 2): `min (√D) (k^(1/3)) * log₂ k`. -/
def ccFactorIntro (k D : ℕ) : ℝ :=
  min (Real.sqrt D) ((k : ℝ) ^ ((1 : ℝ) / 3)) * Real.logb 2 k

/-- **One deterministic program for all `k`** solves every instance in the class `P` within a constant
times `f` times the connected optimum.  There is no additive constant. -/
def CCOverheadUpper (P : CCWorld → Prop) (f : CCWorld → ℝ) : Prop :=
  ∃ a : CCAlgo, ∃ C : ℝ, 0 ≤ C ∧ ∀ w, P w → CCSolves a w ∧ (ccTime a w : ℝ) ≤ C * f w * ccOpt w

/-- The row of [Mutzari2026Competitive] (Corollary 3 and Theorem 4, p. 5): for `n ≤ k`,
one deterministic program for all `k` has overhead `O(min(max(√D, log k), k^(1/3)) log k)`, where `D`
is the radius from the root.  The paper has two algorithms; the minimum by one program is ours.  Proved in `Connected/Program.lean`. -/
def ccRowMutzari : Prop := CCOverheadUpper (fun w => w.n ≤ w.k) fun w => ccFactor w.k w.radius
/-- The stronger form of the introduction (p. 2), without `log k` inside the minimum.  Proved in
`Connected/Program.lean`. -/
def ccRowMutzariIntro : Prop :=
  CCOverheadUpper (fun w => w.n ≤ w.k) fun w => ccFactorIntro w.k w.radius

/-- STATED ONLY.  The open question of Section 8 (p. 8), in **our reading**: one program for all `k`
explores every instance, `n > k` included, with overhead `f k` for some `f = o(k)`. -/
def ccOpenSublinear : Prop :=
  ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun k => (k : ℝ)) ∧
    ∃ a : CCAlgo, ∀ w, CCSolves a w ∧ (ccTime a w : ℝ) ≤ f w.k * ccOpt w

/-- The form of p. 2 implies the form of p. 5. -/
theorem ccRow_of_intro (h : ccRowMutzariIntro) : ccRowMutzari := by
  obtain ⟨a, C, hC, h⟩ := h
  refine ⟨a, C, hC, fun w hw => ⟨(h w hw).1, (h w hw).2.trans ?_⟩⟩
  have hl : 0 ≤ Real.logb 2 w.k :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast w.k_pos)
  unfold ccFactor ccFactorIntro
  have hm : min (Real.sqrt w.radius) ((w.k : ℝ) ^ ((1 : ℝ) / 3)) ≤
      min (max (Real.sqrt w.radius) (Real.logb 2 w.k)) ((w.k : ℝ) ^ ((1 : ℝ) / 3)) :=
    min_le_min_right _ (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hl) hC) (Nat.cast_nonneg _)

/-- A team on one node is connected. -/
theorem cc_unit_connected (w : CCWorld) (v : Fin w.n) : w.ConnectedAt fun _ => v := by
  have : Nonempty (Fin w.k) := ⟨⟨0, w.k_pos⟩⟩
  unfold CCWorld.ConnectedAt
  rw [Set.range_const]
  have : Subsingleton ({v} : Set (Fin w.n)) := by infer_instance
  have : Nonempty ({v} : Set (Fin w.n)) := ⟨⟨v, rfl⟩⟩
  exact { preconnected := fun a b => by rw [Subsingleton.elim a b], nonempty := inferInstance }

/-- A single token can visit any finite set of nodes, starting at the root. -/
theorem cc_tour (w : CCWorld) (s : Finset (Fin w.n)) :
    ∃ (T : ℕ) (p : ℕ → Fin w.n), p 0 = w.root ∧ (∀ t, p (t + 1) = p t ∨ w.G.Adj (p t) (p (t + 1))) ∧
      ∀ v ∈ s, ∃ t ≤ T, p t = v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => w.root, rfl, fun _ => Or.inl rfl, by simp⟩
  | insert v s _ ih =>
    obtain ⟨T, p, h0, hs, hv⟩ := ih
    obtain ⟨q⟩ := w.conn.preconnected (p T) v
    refine ⟨T + q.length, fun t => if t ≤ T then p t else q.getVert (t - T), by simp [h0], ?_, ?_⟩
    · intro t
      rcases lt_trichotomy t T with h | h | h
      · simpa [h.le, Nat.succ_le_of_lt h] using hs t
      · subst h
        by_cases hq : 0 < q.length
        · right; simpa using q.adj_getVert_succ hq
        · left
          have := q.getVert_of_length_le (i := 1) (by omega)
          have h2 := q.getVert_of_length_le (i := 0) (by omega)
          simp only [SimpleGraph.Walk.getVert_zero] at h2
          simp [this, h2]
      · have h1 : ¬ t ≤ T := by omega
        have h2 : ¬ t + 1 ≤ T := by omega
        simp only [h1, h2, ite_false]
        rw [show t + 1 - T = (t - T) + 1 by omega]
        by_cases hq : t - T < q.length
        · right; exact q.adj_getVert_succ hq
        · left
          rw [q.getVert_of_length_le (by omega), q.getVert_of_length_le (by omega)]
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · by_cases hq : q.length = 0
        · refine ⟨T, by omega, ?_⟩
          have h2 := q.getVert_of_length_le (i := 0) (by omega)
          simpa using h2
        · refine ⟨T + q.length, le_rfl, ?_⟩
          have : ¬ T + q.length ≤ T := by omega
          simp [this]
      · obtain ⟨t, ht, e⟩ := hv u hu
        exact ⟨t, by omega, by simp [ht, e]⟩

/-- The optimum is attained: some connected traversal exists. -/
theorem cc_exists_traversal (w : CCWorld) : ∃ T X, w.Traversal X T := by
  obtain ⟨T, p, h0, hs, hv⟩ := cc_tour w Finset.univ
  exact ⟨T, fun t _ => p t, fun _ => h0, fun t _ _ => hs t, fun t _ => cc_unit_connected w _,
    fun v => let ⟨t, ht, e⟩ := hv v (Finset.mem_univ v); ⟨t, ht, ⟨0, w.k_pos⟩, e⟩⟩

/-- The optimum is attained by a connected traversal. -/
theorem ccOpt_spec (w : CCWorld) : ∃ X, w.Traversal X (ccOpt w) :=
  Nat.sInf_mem (s := {T | ∃ X, w.Traversal X T}) (cc_exists_traversal w)

/-- The optimum is at least the radius from the root. -/
theorem cc_radius_le_opt (w : CCWorld) : w.radius ≤ ccOpt w := by
  obtain ⟨X, hX⟩ := ccOpt_spec w
  have key : ∀ t ≤ ccOpt w, ∀ i, w.G.dist w.root (X t i) ≤ t := by
    intro t
    induction t with
    | zero => intro _ i; simp [hX.start i]
    | succ t ih =>
      intro ht i
      have h1 := ih (by omega) i
      rcases hX.step t (by omega) i with h | h
      · rw [h]; omega
      · have := w.conn.dist_triangle (u := w.root) (v := X t i) (w := X (t + 1) i)
        rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at this
        omega
  refine Finset.sup_le fun v _ => ?_
  obtain ⟨t, ht, i, rfl⟩ := hX.explores v
  exact (key t ht i).trans ht

/-- One edge and two robots, both at node 0. -/
def ccEdge : CCWorld where
  n := 2
  G := ⊤
  conn := SimpleGraph.connected_top
  root := 0
  label := fun v => v
  label_inj := Fin.val_injective
  k := 2
  k_pos := by norm_num

/-- The program that terminates at once. -/
def ccHaltNow : CCAlgo := ⟨fun _ _ => none⟩

/-- Terminating at once does not explore the edge. -/
theorem ccHaltNow_fails : ¬ CCSolves ccHaltNow ccEdge := by
  rintro ⟨T, h⟩
  have hp : ∀ t i, (ccRun ccHaltNow ccEdge t).pos i = ccEdge.root := by
    intro t; induction t with
    | zero => intro i; rfl
    | succ t ih => exact ih
  obtain ⟨t, _, i, e⟩ := h.explores (1 : Fin 2)
  have e' : (0 : Fin 2) = 1 := (hp t i).symm.trans e
  exact absurd e' (by decide)

/-- Go to node 1, come back to node 0, stop. -/
def ccCross : CCAlgo := ⟨fun _ h => match h with
  | [_] => some fun _ => 1
  | [_, _] => some fun _ => 0
  | _ => none⟩

/-- A robot sent to the label of a neighbour reaches that neighbour. -/
theorem ccMove_adj (w : CCWorld) {v u : Fin w.n} (h : w.G.Adj v u) : ccMove w v (w.label u) = u := by
  have hx : ∃ x, w.G.Adj v x ∧ w.label x = w.label u := ⟨u, h, rfl⟩
  unfold ccMove
  rw [dite_eq_left hx]
  exact w.label_inj hx.choose_spec.2

/-- `ccCross` explores the edge in exactly two rounds. -/
theorem ccCross_solves : CCSolves ccCross ccEdge ∧ ccTime ccCross ccEdge = 2 := by
  have a01 : ccMove ccEdge (0 : Fin 2) 1 = (1 : Fin 2) :=
    ccMove_adj ccEdge (v := (0 : Fin 2)) (u := (1 : Fin 2)) (by simp [ccEdge])
  have a10 : ccMove ccEdge (1 : Fin 2) 0 = (0 : Fin 2) :=
    ccMove_adj ccEdge (v := (1 : Fin 2)) (u := (0 : Fin 2)) (by simp [ccEdge])
  have p0 : (ccRun ccCross ccEdge 0).pos = fun _ => (0 : Fin 2) := rfl
  have p1 : (ccRun ccCross ccEdge 1).pos = fun _ => (1 : Fin 2) := funext fun _ => a01
  have p2 : (ccRun ccCross ccEdge 2).pos = fun _ => (0 : Fin 2) := by
    funext i
    change ccMove ccEdge ((ccRun ccCross ccEdge 1).pos i) 0 = _
    rw [p1]; exact a10
  have h2 : CCHalted ccCross ccEdge 2 := rfl
  have h0 : ¬ CCHalted ccCross ccEdge 0 := by intro h; exact Option.some_ne_none _ h
  have h1 : ¬ CCHalted ccCross ccEdge 1 := by intro h; exact Option.some_ne_none _ h
  refine ⟨⟨2, h2, fun i => congrFun p2 i, ?_, ?_⟩, ?_⟩
  · intro v
    have hv : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
      have : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
      exact this v
    rcases hv with rfl | rfl
    · exact ⟨0, by omega, (0 : Fin 2), rfl⟩
    · exact ⟨1, by omega, (0 : Fin 2), congrFun p1 _⟩
  · intro t ht
    interval_cases t
    · rw [p0]; exact cc_unit_connected ccEdge _
    · rw [p1]; exact cc_unit_connected ccEdge _
    · rw [p2]; exact cc_unit_connected ccEdge _
  · refine le_antisymm (Nat.sInf_le h2) ?_
    refine le_csInf ⟨2, h2⟩ fun t ht => ?_
    by_contra hlt
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · exact h0 ht
    · exact h1 ht

/-! ### The optimum with return -/

/-- A transition can be reversed. -/
theorem CCWorld.Trans.symm {w : CCWorld} {x y : Fin w.k → Fin w.n} (h : w.Trans x y) :
    w.Trans y x := fun i => (h i).imp Eq.symm fun e => e.symm

/-- Every connected `T`-traversal extends to one of length `2 T` that ends at the root: walk back. -/
theorem cc_traversal_return {w : CCWorld} {X : ℕ → Fin w.k → Fin w.n} {T : ℕ}
    (hX : w.Traversal X T) : ∃ Y, w.Traversal Y (2 * T) ∧ ∀ i, Y (2 * T) i = w.root := by
  refine ⟨fun t => if t ≤ T then X t else X (2 * T - t), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; simp [hX.start i]
  · intro t ht
    by_cases h1 : t + 1 ≤ T
    · have h0 : t ≤ T := by omega
      simp only [h0, h1, ite_true]
      exact hX.step t (by omega)
    · by_cases h0 : t ≤ T
      · have e : t = T := by omega
        subst e
        simp only [h0, h1, ite_true, ite_false]
        have := (hX.step (t - 1) (by omega)).symm
        rw [show t - 1 + 1 = t by omega] at this
        rwa [show 2 * t - (t + 1) = t - 1 by omega]
      · simp only [h0, h1, ite_false]
        have := (hX.step (2 * T - (t + 1)) (by omega)).symm
        rwa [show 2 * T - (t + 1) + 1 = 2 * T - t by omega] at this
  · intro t ht
    by_cases h0 : t ≤ T
    · simp only [h0, ite_true]; exact hX.connected t h0
    · simp only [h0, ite_false]; exact hX.connected _ (by omega)
  · intro v
    obtain ⟨t, ht, i, e⟩ := hX.explores v
    exact ⟨t, by omega, i, by simp only [ht, ite_true]; exact e⟩
  · intro i
    by_cases h0 : 2 * T ≤ T
    · have e : T = 0 := by omega
      subst e
      simpa using hX.start i
    · simp only [h0, ite_false, Nat.sub_self]; exact hX.start i

/-- The optimum with return is at most twice the optimum without. -/
theorem ccOptReturn_le_two_mul (w : CCWorld) : ccOptReturn w ≤ 2 * ccOpt w := by
  obtain ⟨X, hX⟩ := ccOpt_spec w
  exact Nat.sInf_le (cc_traversal_return hX)

/-- The optimum with return is attained. -/
theorem ccOptReturn_spec (w : CCWorld) :
    ∃ X, w.Traversal X (ccOptReturn w) ∧ ∀ i, X (ccOptReturn w) i = w.root := by
  obtain ⟨X, hX⟩ := ccOpt_spec w
  exact Nat.sInf_mem (s := {T | ∃ X, w.Traversal X T ∧ ∀ i, X T i = w.root})
    ⟨_, cc_traversal_return hX⟩

/-- The optimum without return is at most the optimum with return. -/
theorem ccOpt_le_return (w : CCWorld) : ccOpt w ≤ ccOptReturn w := by
  obtain ⟨X, hX, _⟩ := ccOptReturn_spec w
  exact Nat.sInf_le ⟨X, hX⟩

/-- `CCOverheadUpper` with the optimum that returns to the root. -/
def CCOverheadUpperReturn (P : CCWorld → Prop) (f : CCWorld → ℝ) : Prop :=
  ∃ a : CCAlgo, ∃ C : ℝ, 0 ≤ C ∧
    ∀ w, P w → CCSolves a w ∧ (ccTime a w : ℝ) ≤ C * f w * ccOptReturn w

/-- For a nonnegative factor the two readings of the optimum give the same overhead statement; only
the constant changes, by at most 2. -/
theorem ccOverheadUpper_iff_return {P : CCWorld → Prop} {f : CCWorld → ℝ} (hf : ∀ w, 0 ≤ f w) :
    CCOverheadUpper P f ↔ CCOverheadUpperReturn P f := by
  constructor
  · rintro ⟨a, C, hC, h⟩
    refine ⟨a, C, hC, fun w hw => ⟨(h w hw).1, (h w hw).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ccOpt_le_return w) (mul_nonneg hC (hf w))
  · rintro ⟨a, C, hC, h⟩
    refine ⟨a, 2 * C, by positivity, fun w hw => ⟨(h w hw).1, (h w hw).2.trans ?_⟩⟩
    have h2 : (ccOptReturn w : ℝ) ≤ 2 * ccOpt w := by exact_mod_cast ccOptReturn_le_two_mul w
    calc C * f w * ccOptReturn w ≤ C * f w * (2 * ccOpt w) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (hf w))
      _ = 2 * C * f w * ccOpt w := by ring

/-- The factor of the row is nonnegative. -/
theorem ccFactor_nonneg {k : ℕ} (hk : 0 < k) (D : ℕ) : 0 ≤ ccFactor k D := by
  have hl : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
  exact mul_nonneg (le_min (le_max_of_le_right hl) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hl

/-- The factor of the row is at least 1 once `k ≥ 2`. -/
theorem ccFactor_one_le {k : ℕ} (hk : 2 ≤ k) (D : ℕ) : 1 ≤ ccFactor k D := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ Real.logb 2 k := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hk'
  have hr : 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  exact one_le_mul_of_one_le_of_one_le (le_min (le_max_of_le_right hl) hr) hl

/-- STATED ONLY.  The row `ccRowMutzari` measured against the optimum with return. -/
def ccRowMutzariReturn : Prop :=
  CCOverheadUpperReturn (fun w => w.n ≤ w.k) fun w => ccFactor w.k w.radius

/-- The row is the same statement in both readings of the optimum. -/
theorem ccRowMutzari_iff_return : ccRowMutzari ↔ ccRowMutzariReturn :=
  ccOverheadUpper_iff_return fun w => ccFactor_nonneg w.k_pos w.radius

/-! ### Runs are traversals -/

/-- A robot stays or crosses one edge. -/
theorem ccMove_step (w : CCWorld) (v : Fin w.n) (l : ℕ) :
    ccMove w v l = v ∨ w.G.Adj v (ccMove w v l) := by
  by_cases h : ∃ u, w.G.Adj v u ∧ w.label u = l
  · right
    unfold ccMove
    rw [dite_eq_left h]
    exact h.choose_spec.1
  · left
    unfold ccMove
    rw [dite_eq_right h]

/-- After termination the state does not change. -/
theorem ccRun_succ_of_halted {a : CCAlgo} {w : CCWorld} {t : ℕ} (h : CCHalted a w t) :
    ccRun a w (t + 1) = ccRun a w t := by
  unfold CCHalted at h
  simp only [ccRun, h]

/-- After termination the state is constant. -/
theorem ccRun_eq_of_halted {a : CCAlgo} {w : CCWorld} {t s : ℕ} (h : CCHalted a w t)
    (hs : t ≤ s) : ccRun a w s = ccRun a w t := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s _ ih =>
    have : CCHalted a w s := by unfold CCHalted; rw [ih]; exact h
    rw [ccRun_succ_of_halted this, ih]

/-- Every round of a run is a transition. -/
theorem ccRun_trans (a : CCAlgo) (w : CCWorld) (t : ℕ) :
    w.Trans (ccRun a w t).pos (ccRun a w (t + 1)).pos := by
  intro i
  cases h : a.act w.k (ccRun a w t).hist with
  | none => left; rw [ccRun_succ_of_halted h]
  | some g =>
    have e : (ccRun a w (t + 1)).pos i = ccMove w ((ccRun a w t).pos i) (g i) := by
      simp only [ccRun, h, ccArrive]
    rw [e]
    exact ccMove_step w _ _

/-- A run that meets the goal at `T` is a connected `T`-traversal. -/
theorem CCGoalAt.traversal {a : CCAlgo} {w : CCWorld} {T : ℕ} (h : CCGoalAt a w T) :
    w.Traversal (fun t => (ccRun a w t).pos) T :=
  ⟨fun _ => rfl, fun t _ => ccRun_trans a w t, h.connected, h.explores⟩

/-- A program that solves an instance meets the goal at its runtime `ccTime`. -/
theorem cc_goalAt_time {a : CCAlgo} {w : CCWorld} (h : CCSolves a w) :
    CCGoalAt a w (ccTime a w) := by
  obtain ⟨T, hT⟩ := h
  have hh : CCHalted a w (ccTime a w) := Nat.sInf_mem (s := {T | CCHalted a w T}) ⟨T, hT.halted⟩
  have hle : ccTime a w ≤ T := Nat.sInf_le hT.halted
  refine ⟨hh, fun i => ?_, fun v => ?_, fun t ht => hT.connected t (ht.trans hle)⟩
  · rw [← ccRun_eq_of_halted hh hle]; exact hT.home i
  · obtain ⟨t, _, i, e⟩ := hT.explores v
    by_cases h1 : t ≤ ccTime a w
    · exact ⟨t, h1, i, e⟩
    · refine ⟨ccTime a w, le_rfl, i, ?_⟩
      have e' : (ccRun a w t).pos i = v := e
      rwa [ccRun_eq_of_halted hh (by omega)] at e'

/-- No program that solves an instance is faster than the optimum with return. -/
theorem ccOptReturn_le_time {a : CCAlgo} {w : CCWorld} (h : CCSolves a w) :
    ccOptReturn w ≤ ccTime a w :=
  Nat.sInf_le ⟨_, (cc_goalAt_time h).traversal, (cc_goalAt_time h).home⟩

/-! ### With `n ≤ k` the optimum is the radius -/

/-- Consecutive nodes of a walk are equal (past its end) or adjacent. -/
theorem cc_getVert_step {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (q : G.Walk u v) (s : ℕ) :
    q.getVert (s + 1) = q.getVert s ∨ G.Adj (q.getVert s) (q.getVert (s + 1)) := by
  by_cases hq : s < q.length
  · exact Or.inr (q.adj_getVert_succ hq)
  · left
    rw [q.getVert_of_length_le (by omega), q.getVert_of_length_le (by omega)]

/-- The node of a walk at step `s` is within distance `s` of its start. -/
theorem cc_dist_getVert_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) {u v : Fin n}
    (q : G.Walk u v) (s : ℕ) : G.dist u (q.getVert s) ≤ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rcases cc_getVert_step q s with h | h
    · rw [h]; omega
    · have := hG.dist_triangle (u := u) (v := q.getVert s) (w := q.getVert (s + 1))
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at this
      omega

/-- With at least as many robots as nodes the connected optimum is the radius from the root (p. 3):
one robot walks to each node along a shortest path, and at time `t` the team occupies exactly the
nodes within distance `t` of the root. -/
theorem ccOpt_eq_radius (w : CCWorld) (h : w.n ≤ w.k) : ccOpt w = w.radius := by
  refine le_antisymm (Nat.sInf_le ?_) (cc_radius_le_opt w)
  choose p hp using fun v => (w.conn.preconnected w.root v).exists_walk_length_eq_dist
  let f : Fin w.k → Fin w.n := fun i => if hi : i.val < w.n then ⟨i.val, hi⟩ else w.root
  have hf : ∀ v, ∃ i, f i = v := fun v =>
    ⟨⟨v.val, v.isLt.trans_le h⟩, by simp [f]⟩
  have hend : ∀ v t, w.G.dist w.root v ≤ t → (p v).getVert t = v := fun v t hv =>
    (p v).getVert_of_length_le (by rw [hp]; exact hv)
  have hrob : ∀ i v t, f i = v → w.G.dist w.root v ≤ t → (p (f i)).getVert t = v := by
    rintro i v t rfl hv
    exact hend _ t hv
  refine ⟨fun t i => (p (f i)).getVert t, ⟨fun i => by simp, fun t _ i => ?_, fun t _ => ?_, ?_⟩⟩
  · exact cc_getVert_step _ t
  · have hball : ∀ x, w.G.dist w.root x ≤ t →
        x ∈ Set.range fun i => (p (f i)).getVert t := by
      intro x hx
      obtain ⟨i, hi⟩ := hf x
      exact ⟨i, hrob i x t hi hx⟩
    have hr : w.root ∈ Set.range fun i => (p (f i)).getVert t := hball _ (by simp)
    have reach : ∀ u s, s ≤ t → ∀ x, x = (p u).getVert s →
        ∀ hx : x ∈ Set.range fun i => (p (f i)).getVert t,
          (w.G.induce (Set.range fun i => (p (f i)).getVert t)).Reachable ⟨w.root, hr⟩ ⟨x, hx⟩ := by
      intro u s
      induction s with
      | zero =>
        intro _ x hx hm
        have e : x = w.root := by simpa using hx
        subst e
        exact SimpleGraph.Reachable.refl _
      | succ s ih =>
        intro hs x hx hm
        rcases cc_getVert_step (p u) s with e | e
        · exact ih (by omega) x (hx.trans e) hm
        · have hm' := hball _ ((cc_dist_getVert_le w.conn (p u) s).trans (by omega : s ≤ t))
          refine (ih (by omega) _ rfl hm').trans (SimpleGraph.Adj.reachable ?_)
          subst hx
          exact e
    have hall : ∀ a : Set.range fun i => (p (f i)).getVert t,
        (w.G.induce (Set.range fun i => (p (f i)).getVert t)).Reachable ⟨w.root, hr⟩ a := by
      rintro ⟨x, i, hi⟩
      exact reach (f i) t le_rfl x hi.symm _
    exact { preconnected := fun a b => (hall a).symm.trans (hall b), nonempty := ⟨⟨w.root, hr⟩⟩ }
  · intro v
    obtain ⟨i, hi⟩ := hf v
    exact ⟨w.radius, le_rfl, i, hrob i v _ hi
      (Finset.le_sup (f := fun v => w.G.dist w.root v) (Finset.mem_univ v))⟩

/-! ### An instance with `D = 2` -/

/-- The path on three nodes with three robots at the end node 0: `n = k = 3` and `D = 2`. -/
def ccPath : CCWorld where
  n := 3
  G := SimpleGraph.pathGraph 3
  conn := SimpleGraph.pathGraph_connected 2
  root := 0
  label := fun v => v
  label_inj := Fin.val_injective
  k := 3
  k_pos := by norm_num

/-- The edge between nodes 0 and 1 of the path. -/
theorem ccPath_adj01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by
  rw [SimpleGraph.pathGraph_adj]; decide

/-- The edge between nodes 1 and 2 of the path. -/
theorem ccPath_adj12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by
  rw [SimpleGraph.pathGraph_adj]; decide

/-- Nodes 0 and 2 of the path are not adjacent. -/
theorem ccPath_not_adj02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by
  rw [SimpleGraph.pathGraph_adj]; decide

/-- The path has radius 2 from its end node. -/
theorem ccPath_radius : ccPath.radius = 2 := by
  have hc : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.pathGraph_connected 2
  have h1 : (SimpleGraph.pathGraph 3).dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.2 ccPath_adj01
  have h12 : (SimpleGraph.pathGraph 3).dist 1 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.2 ccPath_adj12
  have hle : (SimpleGraph.pathGraph 3).dist 0 2 ≤ 2 := by
    have := hc.dist_triangle (u := 0) (v := 1) (w := 2)
    omega
  have hne1 : (SimpleGraph.pathGraph 3).dist 0 2 ≠ 1 := fun h =>
    ccPath_not_adj02 (SimpleGraph.dist_eq_one_iff_adj.1 h)
  have hne0 : (SimpleGraph.pathGraph 3).dist 0 2 ≠ 0 := fun h =>
    absurd (hc.dist_eq_zero_iff.1 h) (by decide)
  refine le_antisymm (Finset.sup_le fun v _ => ?_) ?_
  · change (SimpleGraph.pathGraph 3).dist 0 v ≤ 2
    have hv : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    rcases hv v with rfl | rfl | rfl
    · simp
    · omega
    · exact hle
  · have h2 : (SimpleGraph.pathGraph 3).dist 0 2 ≤ ccPath.radius :=
      Finset.le_sup (f := fun v : Fin 3 => (SimpleGraph.pathGraph 3).dist 0 v) (Finset.mem_univ 2)
    omega

/-- The connected optimum of the path is 2. -/
theorem ccPath_opt : ccOpt ccPath = 2 :=
  (ccOpt_eq_radius ccPath (le_refl 3)).trans ccPath_radius

/-- Robots on the two end nodes of the path only are not a connected configuration. -/
theorem ccPath_ends_not_connected :
    ¬ ccPath.ConnectedAt fun i : Fin 3 => if i = 0 then (0 : Fin 3) else (2 : Fin 3) := by
  intro h
  have m0 : (0 : Fin 3) ∈ Set.range fun i : Fin 3 => if i = 0 then (0 : Fin 3) else 2 := ⟨0, rfl⟩
  have m2 : (2 : Fin 3) ∈ Set.range fun i : Fin 3 => if i = 0 then (0 : Fin 3) else 2 := ⟨1, rfl⟩
  have hb : (SimpleGraph.pathGraph 3).induce
      (Set.range fun i : Fin 3 => if i = 0 then (0 : Fin 3) else 2) = ⊥ := by
    ext ⟨x, i, hi⟩ ⟨y, j, hj⟩
    have hx : x = 0 ∨ x = 2 := by
      by_cases hc : i = 0
      · left; simpa [hc] using hi.symm
      · right; simpa [hc] using hi.symm
    have hy : y = 0 ∨ y = 2 := by
      by_cases hc : j = 0
      · left; simpa [hc] using hj.symm
      · right; simpa [hc] using hj.symm
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, SimpleGraph.bot_adj,
      iff_false]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.irrefl _
    · exact ccPath_not_adj02
    · exact fun e => ccPath_not_adj02 e.symm
    · exact SimpleGraph.irrefl _
  have hr : ((SimpleGraph.pathGraph 3).induce
      (Set.range fun i : Fin 3 => if i = 0 then (0 : Fin 3) else 2)).Reachable ⟨0, m0⟩ ⟨2, m2⟩ :=
    h.preconnected _ _
  rw [hb, SimpleGraph.reachable_bot] at hr
  exact absurd (congrArg Subtype.val hr) (by decide : (0 : Fin 3) ≠ 2)

/-- The whole team walks 0, 1, 2, 1, 0 and stops. -/
def ccPathTour : CCAlgo := ⟨fun _ h => match h with
  | [_] => some fun _ => 1
  | [_, _] => some fun _ => 2
  | [_, _, _] => some fun _ => 1
  | [_, _, _, _] => some fun _ => 0
  | _ => none⟩

/-- `ccPathTour` explores the path in exactly four rounds. -/
theorem ccPathTour_solves : CCSolves ccPathTour ccPath ∧ ccTime ccPathTour ccPath = 4 := by
  have a01 : ccMove ccPath (0 : Fin 3) 1 = (1 : Fin 3) :=
    ccMove_adj ccPath (v := (0 : Fin 3)) (u := (1 : Fin 3)) ccPath_adj01
  have a12 : ccMove ccPath (1 : Fin 3) 2 = (2 : Fin 3) :=
    ccMove_adj ccPath (v := (1 : Fin 3)) (u := (2 : Fin 3)) ccPath_adj12
  have a21 : ccMove ccPath (2 : Fin 3) 1 = (1 : Fin 3) :=
    ccMove_adj ccPath (v := (2 : Fin 3)) (u := (1 : Fin 3)) ccPath_adj12.symm
  have a10 : ccMove ccPath (1 : Fin 3) 0 = (0 : Fin 3) :=
    ccMove_adj ccPath (v := (1 : Fin 3)) (u := (0 : Fin 3)) ccPath_adj01.symm
  have p0 : (ccRun ccPathTour ccPath 0).pos = fun _ => (0 : Fin 3) := rfl
  have p1 : (ccRun ccPathTour ccPath 1).pos = fun _ => (1 : Fin 3) := funext fun _ => a01
  have p2 : (ccRun ccPathTour ccPath 2).pos = fun _ => (2 : Fin 3) := by
    funext i
    change ccMove ccPath ((ccRun ccPathTour ccPath 1).pos i) 2 = _
    rw [p1]; exact a12
  have p3 : (ccRun ccPathTour ccPath 3).pos = fun _ => (1 : Fin 3) := by
    funext i
    change ccMove ccPath ((ccRun ccPathTour ccPath 2).pos i) 1 = _
    rw [p2]; exact a21
  have p4 : (ccRun ccPathTour ccPath 4).pos = fun _ => (0 : Fin 3) := by
    funext i
    change ccMove ccPath ((ccRun ccPathTour ccPath 3).pos i) 0 = _
    rw [p3]; exact a10
  have h4 : CCHalted ccPathTour ccPath 4 := rfl
  have h0 : ¬ CCHalted ccPathTour ccPath 0 := fun h => Option.some_ne_none _ h
  have h1 : ¬ CCHalted ccPathTour ccPath 1 := fun h => Option.some_ne_none _ h
  have h2 : ¬ CCHalted ccPathTour ccPath 2 := fun h => Option.some_ne_none _ h
  have h3 : ¬ CCHalted ccPathTour ccPath 3 := fun h => Option.some_ne_none _ h
  refine ⟨⟨4, h4, fun i => congrFun p4 i, ?_, ?_⟩, ?_⟩
  · intro v
    have hv : v = (0 : Fin 3) ∨ v = (1 : Fin 3) ∨ v = (2 : Fin 3) := by
      have : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
      exact this v
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, by omega, (0 : Fin 3), rfl⟩
    · exact ⟨1, by omega, (0 : Fin 3), congrFun p1 _⟩
    · exact ⟨2, by omega, (0 : Fin 3), congrFun p2 _⟩
  · intro t ht
    interval_cases t
    · rw [p0]; exact cc_unit_connected ccPath _
    · rw [p1]; exact cc_unit_connected ccPath _
    · rw [p2]; exact cc_unit_connected ccPath _
    · rw [p3]; exact cc_unit_connected ccPath _
    · rw [p4]; exact cc_unit_connected ccPath _
  · refine le_antisymm (Nat.sInf_le h4) ?_
    refine le_csInf ⟨4, h4⟩ fun t ht => ?_
    by_contra hlt
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h0 ht
    · exact h1 ht
    · exact h2 ht
    · exact h3 ht

/-- The hypothesis and the conclusion of the row hold together on an instance with `D = 2` and
`k = 3`: `ccPathTour` stays within twice the factor of the row times the optimum. -/
theorem ccPathTour_overhead : ccPath.n ≤ ccPath.k ∧
    (ccTime ccPathTour ccPath : ℝ) ≤ 2 * ccFactor ccPath.k ccPath.radius * ccOpt ccPath := by
  refine ⟨le_refl 3, ?_⟩
  have hf : 1 ≤ ccFactor ccPath.k ccPath.radius := ccFactor_one_le (by decide : 2 ≤ 3) _
  rw [ccPathTour_solves.2, ccPath_opt]
  push_cast
  linarith

/-! ### The model record -/

/-- The model of the variant `connected` (see the module docstring for the measures). -/
def model_connected : Model where
  assumptions := [("communication", "global"), ("connectivity", "connected"),
    ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"),
    ("timing", "sync")]
  World := CCWorld
  Algo := CCAlgo
  goal := CCSolves
  Solves := CCSolves
  team w := w.k
  size w := w.n
  edges w := Nat.card w.G.edgeSet
  degree w := w.G.maxDegree
  agents _ := 0
  teamAt _ w := w.k
  colours _ := 0
  bits _ _ := 0
  time := ccTime
  timeBounded := CCSolves

end

end MobilityMatters.Survey.CollaborativeExploration.Connected
