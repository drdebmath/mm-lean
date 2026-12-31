module

public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InfhexObliviousFsyncVisitPhi3
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Nine oblivious robots explore the infinite hexagonal grid with visibility 3

The algorithm `A⎔₂` of [Babicky2026Infinite] (Sect. 5, Theorem 6; Appendix C.2, Theorem 12): a
moving group of three robots walks along an outward hexagonal spiral, and six beacons mark its
corners.  When the group passes a beacon, the beacon moves outwards by two nodes and the group
turns.

| Source | Lean name | Status |
|---|---|---|
| [Babicky2026Infinite] Figs. 32-34 (pp. 37-39), the algorithm `A⎔₂` | `alg` | DEFINED |
| [Babicky2026Infinite] Theorem 12 (p. 38), the sequence of configurations | `next_spec`, `run_eq` | PROVED |
| [Babicky2026Infinite] Theorem 12, every node is visited | `cover` | PROVED |
| [Babicky2026Infinite] Theorems 6 and 12 (survey row `obligation_Babicky2026Infinite_infhex_oblivious_fsync_visit_phi3_0`) | `nine_robots_one_colour` | PROVED |
| survey row `obligation_optimal_colours_infhex_oblivious_fsync_visit_phi3` | `one_colour_optimal` | PROVED |

## Conventions

* The model is `model_infhex_oblivious_fsync_visit_phi3` (engine `Assemble/LuminousInfGrid.lean`),
  with its reading D-hex: the adversary uses the frames that map the neighbours of the robot's node
  to the neighbours of the origin.
* `patterns` lists each rule at the left-facing node `(0, 0)`.  A view that matches no rule means
  "stay"; the paper leaves this case implicit.
* The paper gives the rules by figures only ("implicitly depicted", p. 38), and it draws the first
  round (Fig. 32), the moving group (Fig. 33) and an adjustment (Fig. 34).  The single-use rules of
  the later start-up rounds are described in words.  Here they are three rules, reconstructed from
  that description and checked by the proof: the middle robot of the group walks on while it sees
  the center-right beacon (round 3), and the front robot turns at the two beacons in rounds 4 and 5 (the
  paper names one such rule, for "the fourth round", p. 38).
* The lower half of the colour row is trivial: every algorithm of the model has at least one colour.
* The survey records memory and time as finite only; the model does not measure them.
* Deviations from the paper's proof sketch: the first 28 rounds are checked one by one, and the
  phases start afterwards; the visited nodes are listed directly instead of through the sets `S_i`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Rows.InfhexNineOblivious

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousInfGrid
open MobilityMatters.Survey.ExplorationLuminous.InfiniteGridModels

/-! ## The algorithm -/

/-- The nodes at distance 1, 2 or 3 from the left-facing node `(0, 0)`. -/
def pts : List Node :=
  [(-1, 0), (0, -1), (1, 1), (-2, -1), (-1, -2), (-1, 1), (1, -1), (1, 2), (2, 1), (-3, -1),
    (-2, -2), (-2, 1), (-1, -3), (0, 2), (1, -2), (2, 0), (2, 3), (3, 2)]

/-- The rules (offsets of the visible robots, move), seen from a left-facing node. -/
def patterns : List (List Node × Node) :=
  [([], (0, 0)),
   ([(-3, -1)], (1, 1)),
   ([(-2, -2)], (1, 1)),
   ([(-3, -1), (-2, -1)], (1, 1)),
   ([(-3, -1), (-1, 0)], (-1, 0)),
   ([(-2, -2), (-2, -1)], (1, 1)),
   ([(-2, -2), (-1, 0)], (-1, 0)),
   ([(-2, -1), (0, -1)], (-1, 0)),
   ([(-2, -1), (1, 1)], (-1, 0)),
   ([(-3, -1), (-2, -1), (2, 0)], (1, 1)),
   ([(-3, -1), (-2, -1), (2, 3)], (0, -1)),
   ([(-3, -1), (0, -1), (1, 2)], (1, 1)),
   ([(-3, -1), (0, -1), (2, 1)], (1, 1)),
   ([(-3, -1), (1, -1), (2, 0)], (1, 1)),
   ([(-3, -1), (1, 1), (2, 0)], (0, -1)),
   ([(-3, -1), (-2, -1), (2, 0), (2, 3)], (0, -1))]

/-- The six isometries that map the neighbours of a left-facing node to themselves. -/
def syms : List IT :=
  [(0, false), (2, false), (4, false), (1, true), (3, true), (5, true)]

/-- The rule on the list `W` of the offsets of the visible robots: the first rule that matches up to
a symmetry of the grid; a robot whose view matches no rule stays. -/
def ruleL (W : List Node) : Node :=
  match (syms.product patterns).find?
      (fun q => decide (q.2.1.length = W.length) &&
        q.2.1.all fun u => decide (act q.1 u ∈ W)) with
  | some q => act q.1 q.2.2
  | none => (0, 0)

/-- The transition function `T` of `A⎔₂`. -/
def ruleT (V : Node → Option (Fin 1)) : Node × Fin 1 :=
  (ruleL (pts.filter fun u => (V u).isSome), 0)

/-- The positions in the first 28 rounds: the front, the middle and the back robot of the moving
group, then the six beacons in the order in which the group meets them. -/
def iniTab : List (Fin 9 → Node) :=
  [![(1, 1), (1, -1), (0, 0), (-2, 1), (-4, -3), (-1, -5), (3, -1), (6, 5), (2, 4)],
   ![(2, 1), (1, -1), (0, -1), (-2, 2), (-4, -3), (-1, -5), (4, -1), (6, 5), (3, 5)],
   ![(3, 2), (2, 0), (1, -1), (-2, 2), (-4, -3), (-1, -5), (4, -1), (6, 5), (3, 5)],
   ![(3, 3), (2, 1), (2, 0), (-2, 2), (-4, -3), (-1, -5), (4, -2), (6, 5), (3, 5)],
   ![(2, 3), (3, 2), (2, 1), (-2, 2), (-4, -3), (-1, -5), (4, -2), (7, 5), (3, 6)],
   ![(1, 2), (3, 3), (3, 2), (-2, 2), (-4, -3), (-1, -5), (4, -2), (7, 5), (4, 7)],
   ![(0, 2), (2, 3), (3, 3), (-2, 2), (-4, -3), (-1, -5), (4, -2), (7, 5), (4, 7)],
   ![(-1, 1), (1, 2), (2, 3), (-3, 2), (-4, -3), (-1, -5), (4, -2), (7, 5), (4, 7)],
   ![(-1, 0), (0, 2), (1, 2), (-3, 3), (-4, -3), (-1, -5), (4, -2), (7, 5), (4, 7)],
   ![(-2, -1), (-1, 1), (0, 2), (-3, 3), (-4, -3), (-1, -5), (4, -2), (7, 5), (4, 7)],
   ![(-2, -2), (-1, 0), (-1, 1), (-3, 3), (-5, -4), (-1, -5), (4, -2), (7, 5), (4, 7)],
   ![(-1, -2), (-2, -1), (-1, 0), (-3, 3), (-6, -4), (-1, -5), (4, -2), (7, 5), (4, 7)],
   ![(-1, -3), (-2, -2), (-2, -1), (-3, 3), (-6, -4), (-1, -5), (4, -2), (7, 5), (4, 7)],
   ![(0, -3), (-1, -2), (-2, -2), (-3, 3), (-6, -4), (-1, -6), (4, -2), (7, 5), (4, 7)],
   ![(1, -2), (-1, -3), (-1, -2), (-3, 3), (-6, -4), (-2, -7), (4, -2), (7, 5), (4, 7)],
   ![(2, -2), (0, -3), (-1, -3), (-3, 3), (-6, -4), (-2, -7), (4, -2), (7, 5), (4, 7)],
   ![(3, -1), (1, -2), (0, -3), (-3, 3), (-6, -4), (-2, -7), (5, -2), (7, 5), (4, 7)],
   ![(3, 0), (2, -2), (1, -2), (-3, 3), (-6, -4), (-2, -7), (5, -3), (7, 5), (4, 7)],
   ![(4, 1), (3, -1), (2, -2), (-3, 3), (-6, -4), (-2, -7), (5, -3), (7, 5), (4, 7)],
   ![(4, 2), (3, 0), (3, -1), (-3, 3), (-6, -4), (-2, -7), (5, -3), (7, 5), (4, 7)],
   ![(5, 3), (4, 1), (3, 0), (-3, 3), (-6, -4), (-2, -7), (5, -3), (7, 5), (4, 7)],
   ![(5, 4), (4, 2), (4, 1), (-3, 3), (-6, -4), (-2, -7), (5, -3), (8, 6), (4, 7)],
   ![(4, 4), (5, 3), (4, 2), (-3, 3), (-6, -4), (-2, -7), (5, -3), (9, 6), (4, 7)],
   ![(4, 5), (5, 4), (5, 3), (-3, 3), (-6, -4), (-2, -7), (5, -3), (9, 6), (4, 7)],
   ![(3, 5), (4, 4), (5, 4), (-3, 3), (-6, -4), (-2, -7), (5, -3), (9, 6), (4, 8)],
   ![(2, 4), (4, 5), (4, 4), (-3, 3), (-6, -4), (-2, -7), (5, -3), (9, 6), (5, 9)],
   ![(1, 4), (3, 5), (4, 5), (-3, 3), (-6, -4), (-2, -7), (5, -3), (9, 6), (5, 9)],
   ![(0, 3), (2, 4), (3, 5), (-3, 3), (-6, -4), (-2, -7), (5, -3), (9, 6), (5, 9)]]

/-- The positions in round `t < 28`. -/
def ini (t : ℕ) : Fin 9 → Node := iniTab.getD t (fun _ => (0, 0))

/-- The configuration of the robots of one colour at the given positions. -/
def st (P : Fin 9 → Node) : Fin 9 → Node × Fin 1 := fun i => (P i, 0)

/-- The algorithm `A⎔₂`: nine robots, one colour. -/
@[reducible] def alg : InfGridAlgo .hex where
  robots := 9
  colours := 1
  robots_pos := by decide
  colours_pos := by decide
  start := st (ini 0)
  start_node := by
    intro i
    show ((ini 0 i).1 + (ini 0 i).2) % 3 ≠ 1
    revert i; decide
  start_inj := by
    show Function.Injective (fun i => ini 0 i)
    decide
  rule := ruleT

/-! ## Views on the hexagonal grid -/

/-- The offsets of the neighbours of a left-facing node. -/
def nbs : List Node := [(1, 1), (-1, 0), (0, -1)]

/-- `d` is a neighbour of the origin, as a decidable statement. -/
def IsN0 (d : Node) : Prop := d ∈ nbs

instance (d : Node) : Decidable (IsN0 d) := by unfold IsN0; infer_instance

/-- `IsN0` is the engine's `N0` on the hexagonal grid. -/
theorem isN0_iff (d : Node) : IsN0 d ↔ N0 .hex d := by
  obtain ⟨a, b⟩ := d
  simp [IsN0, nbs, N0]

/-- The frame `f` maps the neighbours of a node of the given type to `N0`. -/
def FrameOK (left : Bool) (f : IT) : Prop :=
  if left then IsN0 (act f (1, 1)) ∧ IsN0 (act f (-1, 0)) ∧ IsN0 (act f (0, -1))
  else IsN0 (act f (-1, -1)) ∧ IsN0 (act f (1, 0)) ∧ IsN0 (act f (0, 1))

instance (b : Bool) (f : IT) : Decidable (FrameOK b f) := by unfold FrameOK; infer_instance

/-- The type of a node: `true` for a left-facing one. -/
def left (v : Node) : Bool := decide ((v.1 + v.2) % 3 = 0)

/-- An admissible frame at `v` is one of the six frames for the type of `v`. -/
theorem frameOK_of_adm {v : Node} {f : IT} (hv : (v.1 + v.2) % 3 ≠ 1) (h : Adm .hex v f) :
    FrameOK (left v) f := by
  have key : ∀ d : Node, triDir d → (v.1 + d.1 + (v.2 + d.2)) % 3 ≠ 1 → IsN0 (act f d) :=
    fun d hd hn => (isN0_iff _).2 ((h d).1 ⟨hv, hn, hd⟩)
  unfold FrameOK left
  by_cases h0 : (v.1 + v.2) % 3 = 0
  · simp only [h0, decide_true, ite_true]
    refine ⟨key _ ?_ ?_, key _ ?_ ?_, key _ ?_ ?_⟩ <;>
      first | (simp [triDir]; done) | (simp only; omega)
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨key _ ?_ ?_, key _ ?_ ?_, key _ ?_ ?_⟩ <;>
      first | (simp [triDir]; done) | (simp only; omega)

/-- `u` is an offset at distance 1, 2 or 3 from a node of the given type. -/
def InBall (left : Bool) (u : Node) : Prop := if left then u ∈ pts else -u ∈ pts

instance (b : Bool) (u : Node) : Decidable (InBall b u) := by unfold InBall; infer_instance

/-- The inverse of an admissible frame maps `pts` to the offsets at distance 1, 2 or 3. -/
theorem act_mem_ball : ∀ (b : Bool) (f : IT), FrameOK b f →
    ∀ w ∈ pts, InBall b (act (inv f) w) := by
  decide +kernel

/-- A walk from a left-facing node to a neighbour. -/
theorem adj_left {p a : Node} (hp : (p.1 + p.2) % 3 = 0) (ha : a ∈ nbs) :
    Adj .hex p (p + a) ∧ ((p + a).1 + (p + a).2) % 3 = 2 := by
  obtain ⟨x, y⟩ := p
  simp only at hp
  simp only [nbs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp [Adj, NbrOff, IsNode, triDir] <;> omega

/-- A walk from a right-facing node to a neighbour. -/
theorem adj_right {p a : Node} (hp : (p.1 + p.2) % 3 = 2) (ha : a ∈ nbs) :
    Adj .hex p (p - a) ∧ ((p - a).1 + (p - a).2) % 3 = 0 := by
  obtain ⟨x, y⟩ := p
  simp only at hp
  simp only [nbs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp [Adj, NbrOff, IsNode, triDir] <;> omega

/-- Every offset of `pts` is a walk of at most three steps. -/
theorem pts_walk : ∀ u ∈ pts, u ∈ nbs ∨ (∃ a ∈ nbs, ∃ b ∈ nbs, u = a - b) ∨
    ∃ a ∈ nbs, ∃ b ∈ nbs, ∃ c ∈ nbs, u = a - b + c := by
  decide +kernel

/-- Every offset at distance at most 3 is reached by a walk of length at most 3. -/
theorem reach_ball {v u : Node} (hv : (v.1 + v.2) % 3 ≠ 1) (hu : InBall (left v) u) :
    Reach .hex 3 v (v + u) := by
  unfold InBall left at hu
  by_cases h0 : (v.1 + v.2) % 3 = 0
  · simp only [h0, decide_true, ite_true] at hu
    rcases pts_walk u hu with h | ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, c, hc, rfl⟩
    · exact .step (adj_left h0 h).1 .here
    · obtain ⟨h1, h2⟩ := adj_left h0 ha
      have h3 := (adj_right h2 hb).1
      rw [show v + (a - b) = v + a - b by abel]
      exact .step h1 (.step h3 .here)
    · obtain ⟨h1, h2⟩ := adj_left h0 ha
      obtain ⟨h3, h4⟩ := adj_right h2 hb
      have h5 := (adj_left h4 hc).1
      rw [show v + (a - b + c) = v + a - b + c by abel]
      exact .step h1 (.step h3 (.step h5 .here))
  · have h0' : (v.1 + v.2) % 3 = 2 := by omega
    simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hu
    rcases pts_walk _ hu with h | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, c, hc, h⟩
    · have h1 := (adj_right h0' h).1
      rw [sub_neg_eq_add] at h1
      exact .step h1 .here
    · obtain ⟨h1, h2⟩ := adj_right h0' ha
      have h3 := (adj_left h2 hb).1
      rw [show v + u = v - a + b by rw [← neg_neg u, h]; abel]
      exact .step h1 (.step h3 .here)
    · obtain ⟨h1, h2⟩ := adj_right h0' ha
      obtain ⟨h3, h4⟩ := adj_left h2 hb
      have h5 := (adj_right h4 hc).1
      rw [show v + u = v - a + b - c by rw [← neg_neg u, h]; abel]
      exact .step h1 (.step h3 (.step h5 .here))

/-- No robot hides another one at distance at most 3: only the centre of a hexagon can lie between
two nodes. -/
theorem not_between {v w u : Node} (hv : (v.1 + v.2) % 3 ≠ 1) (hw : (w.1 + w.2) % 3 ≠ 1)
    (hu : InBall (left v) u) : ¬ Between (w - v) u := by
  obtain ⟨x, y⟩ := v
  obtain ⟨a, b⟩ := w
  obtain ⟨c, d⟩ := u
  rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
  rw [abs_le] at h5 h6
  unfold InBall left at hu
  by_cases h : (x + y) % 3 = 0
  · simp only [h, decide_true, ite_true, pts, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Prod.ext_iff] at h0 h1 h2 h3 h4 h5 h6 hv hw h <;> omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, pts, List.mem_cons,
      List.not_mem_nil, or_false, Prod.neg_mk, Prod.mk.injEq, neg_eq_iff_eq_neg, neg_neg,
      neg_zero] at hu
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Prod.ext_iff] at h0 h1 h2 h3 h4 h5 h6 hv hw h <;> omega

/-- A robot sees exactly the robots at distance at most 3. -/
theorem view_isSome {P : Fin 9 → Node} (hP : ∀ j, ((P j).1 + (P j).2) % 3 ≠ 1) {v u : Node}
    (hv : (v.1 + v.2) % 3 ≠ 1) (hu : InBall (left v) u) :
    (view .hex 3 (st P) v u).isSome = decide (∃ j, P j = v + u) := by
  unfold view
  by_cases h : ∃ j, P j = v + u
  · have h' : ∃ j, (st P j).1 = v + u ∧ Reach .hex 3 v (v + u) ∧
        ¬ ∃ j', Between ((st P j').1 - v) u := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, hj, reach_ball hv hu, fun ⟨j', h⟩ => not_between hv (hP j') hu h⟩
    rw [dite_eq_left h', decide_eq_true h]; rfl
  · have h' : ¬ ∃ j, (st P j).1 = v + u ∧ Reach .hex 3 v (v + u) ∧
        ¬ ∃ j', Between ((st P j').1 - v) u := fun ⟨j, hj, _⟩ => h ⟨j, hj⟩
    rw [dite_eq_right h', decide_eq_false h]; rfl

/-! ## One round -/

/-- One round leads from the positions `G` to `G'` for every choice of admissible frames, without a
possible collision. -/
def StepTo (G G' : Fin 9 → Node) : Prop :=
  (∀ (i : Fin 9) (f : IT), Adm .hex (G i) f → move 3 alg (st G) i f = st G' i) ∧
  (∀ j k, j ≠ k → G' j ≠ G' k) ∧
  (∀ j k, j ≠ k → ¬ (G' j = G k ∧ G' k = G j))

/-- Robot `j` of the robots `S`, alone on the grid, moves from `K j` to `K' j` under the frame
`f`. -/
def ChkMove (S : List (Fin 9)) (K K' : Fin 9 → Node) (j : Fin 9) (f : IT) : Prop :=
  ruleL (pts.filter fun w => S.any fun k => decide (K k = K j + act (inv f) w)) =
      act f (K' j - K j) ∧
    (IsN0 (act f (K' j - K j)) ∨ K' j = K j)

instance (S : List (Fin 9)) (K K' : Fin 9 → Node) (j : Fin 9) (f : IT) :
    Decidable (ChkMove S K K' j f) := by
  unfold ChkMove; infer_instance

/-- Robots `j` and `k` do not share a node and do not collide in the round from `K` to `K'`. -/
def ChkPair (K K' : Fin 9 → Node) (j k : Fin 9) : Prop :=
  K j ≠ K k ∧ K' j ≠ K' k ∧ ¬ (K' j = K k ∧ K' k = K j)

instance (K K' : Fin 9 → Node) (j k : Fin 9) : Decidable (ChkPair K K' j k) := by
  unfold ChkPair; infer_instance

/-- The offset `d` is a move or a stay. -/
def Small (d : Node) : Prop :=
  -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 ∧ -1 ≤ d.1 - d.2 ∧ d.1 - d.2 ≤ 1

instance (d : Node) : Decidable (Small d) := by unfold Small; infer_instance

/-- The robots `S` of `K`, alone on the grid, move to their positions in `K'`. -/
def Chk (S : List (Fin 9)) (K K' : Fin 9 → Node) : Prop :=
  ∀ j ∈ S, ((K j).1 + (K j).2) % 3 ≠ 1 ∧
    (∀ f : IT, FrameOK (left (K j)) f → ChkMove S K K' j f) ∧
    Small (K' j - K j) ∧ ∀ k ∈ S, j ≠ k → ChkPair K K' j k

instance (S : List (Fin 9)) (K K' : Fin 9 → Node) : Decidable (Chk S K K') := by
  unfold Chk; infer_instance

/-- A beacon that sees no robot stays. -/
theorem ruleL_nil : ruleL [] = (0, 0) := by decide +kernel

/-- `b` is at distance at least 4 from `a` in the triangular lattice. -/
def Far (a b : Node) : Prop :=
  a.1 + 4 ≤ b.1 ∨ b.1 + 4 ≤ a.1 ∨ a.2 + 4 ≤ b.2 ∨ b.2 + 4 ≤ a.2 ∨
    a.1 - a.2 + 4 ≤ b.1 - b.2 ∨ b.1 - b.2 + 4 ≤ a.1 - a.2

/-- `Far` is symmetric. -/
theorem Far.symm {a b : Node} (h : Far a b) : Far b a := by unfold Far at *; omega

/-- The offsets at distance at most 3 have length at most 3 in the triangular lattice. -/
theorem ball_bound {b : Bool} {u : Node} (hu : InBall b u) :
    -3 ≤ u.1 ∧ u.1 ≤ 3 ∧ -3 ≤ u.2 ∧ u.2 ≤ 3 ∧ -3 ≤ u.1 - u.2 ∧ u.1 - u.2 ≤ 3 := by
  have h : ∀ w ∈ pts, -3 ≤ w.1 ∧ w.1 ≤ 3 ∧ -3 ≤ w.2 ∧ w.2 ≤ 3 ∧ -3 ≤ w.1 - w.2 ∧
      w.1 - w.2 ≤ 3 := by decide +kernel
  unfold InBall at hu
  split_ifs at hu
  · exact h u hu
  · have := h _ hu
    simp only [Prod.fst_neg, Prod.snd_neg] at this
    omega

/-- A far node is not in the ball. -/
theorem Far.ne_ball {a b u : Node} {l : Bool} (h : Far a b) (hu : InBall l u) : b ≠ a + u := by
  rintro rfl
  have := ball_bound hu
  simp only [Far, Prod.fst_add, Prod.snd_add] at h
  omega

/-- Far nodes are different. -/
theorem Far.ne {a b : Node} (h : Far a b) : a ≠ b := by
  rintro rfl
  simp only [Far] at h
  omega

/-- After one move towards each other, a robot is not on the node of a far beacon. -/
theorem Far.ne_small {a a' b : Node} (h : Far a b) (hs : Small (a' - a)) : a' ≠ b := by
  rintro rfl
  simp only [Far, Small, Prod.fst_sub, Prod.snd_sub] at h hs
  omega

/-- The offset 0 is not in `pts`. -/
theorem zero_not_ball : ∀ b : Bool, ¬ InBall b (0 : Node) := by decide +kernel

/-- Every isometry fixes the origin. -/
theorem act_zero : ∀ f : IT, act f 0 = (0, 0) := by decide

/-- The move of robot `i` from the list of the robots that it sees. -/
theorem move_of_list {G : Fin 9 → Node} (hN : ∀ j, ((G j).1 + (G j).2) % 3 ≠ 1) {i : Fin 9}
    {f : IT} (hf : FrameOK (left (G i)) f) {d : Node} (q : Node → Bool)
    (hq : ∀ w ∈ pts, q w = decide (∃ j, G j = G i + act (inv f) w))
    (hr : ruleL (pts.filter q) = act f d) (hd : IsN0 (act f d) ∨ d = 0) :
    move 3 alg (st G) i f = (G i + d, 0) := by
  have ho : out 3 alg (st G) i f = (act f d, 0) := by
    show ruleT (fun u => view .hex 3 (st G) (G i) (act (inv f) u)) = _
    unfold ruleT
    rw [← hr]
    congr 2
    apply List.filter_congr
    intro w hw
    rw [hq w hw]
    exact view_isSome hN (hN i) (act_mem_ball _ f hf w hw)
  unfold move
  rw [ho]
  rcases hd with hd | rfl
  · rw [ite_eq_left ((isN0_iff _).1 hd), act_inv_act]; rfl
  · have h0 : ¬ N0 .hex (act f 0) := by rw [act_zero]; exact not_N0_zero .hex
    rw [ite_eq_right h0]; rfl

/-- **One round from a local check.**  The robots `S` form a group whose round is checked at
concrete nodes; every other robot is a beacon that is far from all robots. -/
theorem stepTo_of_chk {S : List (Fin 9)} {p : Node} {K K' G G' : Fin 9 → Node}
    (hp : (p.1 + p.2) % 3 = 0) (hchk : Chk S K K')
    (hG : ∀ j ∈ S, G j = p + K j) (hG' : ∀ j ∈ S, G' j = p + K' j)
    (hR : ∀ j ∉ S, G' j = G j ∧ ((G j).1 + (G j).2) % 3 ≠ 1)
    (hF : ∀ j k, k ∉ S → j ≠ k → Far (G j) (G k)) : StepTo G G' := by
  have hN : ∀ j, ((G j).1 + (G j).2) % 3 ≠ 1 := by
    intro j
    by_cases hj : j ∈ S
    · have := (hchk j hj).1
      rw [hG j hj]; simp only [Prod.fst_add, Prod.snd_add]; omega
    · exact (hR j hj).2
  have hinj : ∀ j k, j ≠ k → G j ≠ G k := by
    intro j k hjk
    by_cases hk : k ∈ S
    · by_cases hj : j ∈ S
      · rw [hG j hj, hG k hk]
        exact fun h => ((hchk j hj).2.2.2 k hk hjk).1 (add_left_cancel h)
      · exact (hF k j hj hjk.symm).symm.ne
    · exact (hF j k hk hjk).ne
  have hsm : ∀ j, Small (G' j - G j) := by
    intro j
    by_cases hj : j ∈ S
    · rw [hG j hj, hG' j hj, add_sub_add_left_eq_sub]
      exact (hchk j hj).2.2.1
    · rw [(hR j hj).1, sub_self]; decide
  refine ⟨?_, ?_, ?_⟩
  · intro i f hf
    have hfr := frameOK_of_adm (hN i) hf
    by_cases hi : i ∈ S
    · obtain ⟨hn, hr, -, -⟩ := hchk i hi
      have hleft : left (G i) = left (K i) := by
        rw [hG i hi]; unfold left
        simp only [Prod.fst_add, Prod.snd_add]
        congr 1
        apply propext
        constructor <;> intro h <;> omega
      obtain ⟨hr1, hr2⟩ := hr f (hleft ▸ hfr)
      rw [move_of_list hN hfr _ ?_ hr1 ?_]
      · show _ = (G' i, _)
        rw [hG i hi, hG' i hi, add_assoc, add_sub_cancel]
      · intro w hw
        have hu := act_mem_ball _ f hfr w hw
        rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨k, hk, h⟩
          exact ⟨k, by rw [hG k hk, hG i hi, h, add_assoc]⟩
        · rintro ⟨k, h⟩
          by_cases hk : k ∈ S
          · refine ⟨k, hk, ?_⟩
            rw [hG k hk, hG i hi, add_assoc] at h
            exact add_left_cancel h
          · exact absurd h ((hF i k hk (fun e => hk (e ▸ hi))).ne_ball hu)
      · rcases hr2 with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h, sub_self])
    · rw [move_of_list (d := 0) hN hfr (fun _ => false) ?_ ?_ (Or.inr rfl)]
      · show _ = (G' i, _)
        rw [(hR i hi).1, add_zero]
      · intro w hw
        have hu := act_mem_ball _ f hfr w hw
        symm
        rw [decide_eq_false_iff_not]
        rintro ⟨k, h⟩
        by_cases hki : k = i
        · subst hki
          have h0 : act (inv f) w = 0 := left_eq_add.1 h
          rw [h0] at hu
          exact zero_not_ball _ hu
        · exact (hF k i hi hki).symm.ne_ball hu h
      · rw [act_zero, List.filter_false]; exact ruleL_nil
  · intro j k hjk
    by_cases hk : k ∈ S
    · by_cases hj : j ∈ S
      · rw [hG' j hj, hG' k hk]
        exact fun h => ((hchk j hj).2.2.2 k hk hjk).2.1 (add_left_cancel h)
      · rw [(hR j hj).1]
        exact ((hF k j hj hjk.symm).ne_small (hsm k)).symm
    · rw [(hR k hk).1]
      exact (hF j k hk hjk).ne_small (hsm j)
  · rintro j k hjk ⟨h, h'⟩
    by_cases hk : k ∈ S
    · by_cases hj : j ∈ S
      · rw [hG' j hj, hG k hk] at h
        rw [hG' k hk, hG j hj] at h'
        exact ((hchk j hj).2.2.2 k hk hjk).2.2 ⟨add_left_cancel h, add_left_cancel h'⟩
      · rw [(hR j hj).1] at h
        exact hinj j k hjk h
    · rw [(hR k hk).1] at h'
      exact hinj j k hjk h'.symm

/-! ## The configurations of the spiral -/

/-- The configuration with the group `g` (front, middle, back) and the beacons `b`. -/
def conf (g : Fin 3 → Node) (b : Fin 6 → Node) : Fin 9 → Node := Fin.append g b

/-- The positions of the six beacons when phase 0 begins. -/
def bs : Fin 6 → Node := ![(-3, 3), (-6, -4), (-2, -7), (5, -3), (9, 6), (5, 9)]

/-- The shift of a beacon, and of the side that begins at it, in one phase. -/
def rd : Fin 6 → Node := ![(-1, 1), (-2, -1), (-1, -2), (1, -1), (2, 1), (1, 2)]

/-- The first of the two moves of a beacon in an adjustment. -/
def md : Fin 6 → Node := ![(-1, 0), (-1, -1), (0, -1), (1, 0), (1, 1), (0, 1)]

/-- The shift of the group in two rounds on each side of the spiral. -/
def vd : Fin 6 → Node := ![(-1, -2), (1, -1), (2, 1), (1, 2), (-1, 1), (-2, -1)]

/-- The group in the first round of an adjustment (Fig. 34a). -/
def gA : Fin 6 → Fin 3 → Node :=
  ![![(-1, 3), (1, 4), (2, 4)],
    ![(-4, -2), (-3, 0), (-2, 1)],
    ![(-2, -5), (-3, -4), (-3, -3)],
    ![(3, -3), (1, -4), (0, -4)],
    ![(7, 4), (6, 2), (5, 1)],
    ![(5, 7), (6, 6), (6, 5)]]

/-- The group in the second round of an adjustment (Fig. 34b). -/
def gB : Fin 6 → Fin 3 → Node :=
  ![![(-2, 2), (0, 3), (1, 4)],
    ![(-4, -3), (-3, -1), (-3, 0)],
    ![(-1, -5), (-2, -4), (-3, -4)],
    ![(4, -2), (2, -3), (1, -4)],
    ![(7, 5), (6, 3), (6, 2)],
    ![(4, 7), (5, 6), (6, 6)]]

/-- The group in the third round of an adjustment (Fig. 34c). -/
def gC : Fin 6 → Fin 3 → Node :=
  ![![(-2, 1), (-1, 3), (0, 3)],
    ![(-3, -3), (-4, -2), (-3, -1)],
    ![(0, -4), (-2, -5), (-2, -4)],
    ![(4, -1), (3, -3), (2, -3)],
    ![(6, 5), (7, 4), (6, 3)],
    ![(3, 6), (5, 7), (5, 6)]]

/-- The group in the first round of a double step (Fig. 33). -/
def gW : Fin 6 → Fin 3 → Node :=
  ![![(-3, 0), (-2, 2), (-1, 3)],
    ![(-3, -4), (-4, -3), (-4, -2)],
    ![(1, -4), (-1, -5), (-2, -5)],
    ![(5, 0), (4, -2), (3, -3)],
    ![(6, 6), (7, 5), (7, 4)],
    ![(2, 6), (4, 7), (5, 7)]]

/-- The group in the second round of a double step (Fig. 33, reflected). -/
def gV : Fin 6 → Fin 3 → Node :=
  ![![(-3, -1), (-2, 1), (-2, 2)],
    ![(-2, -4), (-3, -3), (-4, -3)],
    ![(2, -3), (0, -4), (-1, -5)],
    ![(5, 1), (4, -1), (4, -2)],
    ![(5, 6), (6, 5), (7, 5)],
    ![(1, 5), (3, 6), (4, 7)]]

/-- The next beacon at the end of a side, relative to the group. -/
def kn : Fin 6 → Node := ![(-6, -4), (-2, -7), (5, -3), (8, 4), (5, 9), (-2, 5)]

/-- The shift of phase `i` and of `n` double steps on side `s`. -/
def sh (s : Fin 6) (i n : ℕ) : Node :=
  (i * (rd s).1 + n * (vd s).1, i * (rd s).2 + n * (vd s).2)

/-- The beacons in phase `i` when the first `m` beacons have been moved. -/
def bea (m i : ℕ) (k : Fin 6) : Node :=
  bs k + sh k (if k.val < m then i + 1 else i) 0

/-- The beacons in the second round of the adjustment at beacon `s`. -/
def beaB (s : Fin 6) (i : ℕ) (k : Fin 6) : Node :=
  if k = s then sh s i 0 + (bs s + md s) else bea s.val i k

/-- The number of double steps on side `s` in phase `i`. -/
def len (s : Fin 6) (i : ℕ) : ℕ := if s = 3 ∨ s = 5 then i + 2 else i + 1

/-- The states of the execution: the first 28 rounds, the three rounds `A`, `B`, `C` of the
adjustment at beacon `s` in phase `i`, and the two rounds `W`, `V` of the `n`-th double step on the
way to the next beacon. -/
inductive St
  | init (t : ℕ)
  | A (s : Fin 6) (i : ℕ) | B (s : Fin 6) (i : ℕ) | C (s : Fin 6) (i : ℕ)
  | W (s : Fin 6) (i n : ℕ) | V (s : Fin 6) (i n : ℕ)

/-- The positions in a state. -/
def cfg : St → Fin 9 → Node
  | .init t => ini t
  | .A s i => conf (fun j => sh s i 0 + gA s j) (bea s.val i)
  | .B s i => conf (fun j => sh s i 0 + gB s j) (beaB s i)
  | .C s i => conf (fun j => sh s i 0 + gC s j) (bea (s.val + 1) i)
  | .W s i n => conf (fun j => sh s i n + gW s j) (bea (s.val + 1) i)
  | .V s i n => conf (fun j => sh s i n + gV s j) (bea (s.val + 1) i)

/-- The state at the end of side `s`. -/
def corner (s : Fin 6) (i : ℕ) : St := if s = 5 then .A 0 (i + 1) else .A (s + 1) i

/-- The next state. -/
def next : St → St
  | .init t => if t = 27 then .A 0 0 else .init (t + 1)
  | .A s i => .B s i
  | .B s i => .C s i
  | .C s i => .W s i 0
  | .W s i n => .V s i n
  | .V s i n => if n + 1 = len s i then corner s i else .W s i (n + 1)

/-- The states that occur. -/
def Valid : St → Prop
  | .init t => t < 28
  | .W s i n => n < len s i
  | .V s i n => n < len s i
  | _ => True

/-- The next state of a valid state is valid. -/
theorem valid_next (s : St) (h : Valid s) : Valid (next s) := by
  cases s with
  | init t =>
    simp only [next]
    split_ifs
    · trivial
    · simp only [Valid] at h ⊢; omega
  | A s i => trivial
  | B s i => trivial
  | C s i => simp only [next, Valid, len]; split_ifs <;> omega
  | W s i n => exact h
  | V s i n =>
    simp only [next]
    split_ifs with h1
    · unfold corner; split_ifs <;> trivial
    · simp only [Valid] at h ⊢; omega

/-! ## Distances -/

/-- The shifts keep the type of a node. -/
theorem sh_class (s : Fin 6) (i n : ℕ) : ((sh s i n).1 + (sh s i n).2) % 3 = 0 := by
  fin_cases s <;> simp [sh, rd, vd] <;> omega

/-- A beacon on its ray, possibly in the middle of its adjustment. -/
def ray (k : Fin 6) (x : ℕ) (e : ℤ) : Node :=
  ((bs k).1 + x * (rd k).1 + e * (md k).1, (bs k).2 + x * (rd k).2 + e * (md k).2)

/-- Two beacons are far from each other. -/
theorem ray_far (k l : Fin 6) (h : k ≠ l) (x y : ℕ) (e e' : ℤ) (h0 : 0 ≤ e) (h1 : e ≤ 1)
    (h0' : 0 ≤ e') (h1' : e' ≤ 1) : Far (ray k x e) (ray l y e') := by
  fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl h
    | (simp [Far, ray, bs, rd, md]; omega)

/-- `bea` is a point of the ray. -/
theorem bea_ray (m i : ℕ) (k : Fin 6) :
    bea m i k = ray k (if k.val < m then i + 1 else i) 0 := by
  unfold bea ray sh
  apply Prod.ext <;> simp

/-- `beaB` is a point of the ray. -/
theorem beaB_ray (s : Fin 6) (i : ℕ) (k : Fin 6) : ∃ (x : ℕ) (e : ℤ), 0 ≤ e ∧ e ≤ 1 ∧
    beaB s i k = ray k x e := by
  unfold beaB
  split_ifs with h
  · subst h
    refine ⟨i, 1, by norm_num, le_rfl, ?_⟩
    unfold ray sh
    apply Prod.ext <;> simp <;> ring
  · exact ⟨_, 0, le_rfl, by norm_num, bea_ray _ _ _⟩

/-- The beacons are on nodes. -/
theorem ray_class (k : Fin 6) (x : ℕ) : ((ray k x 0).1 + (ray k x 0).2) % 3 ≠ 1 := by
  fin_cases k <;> simp [ray, bs, rd, md] <;> omega

/-- The group near beacon `s` is far from the other beacons (first round of an adjustment). -/
theorem farA (s : Fin 6) (i : ℕ) (j : Fin 3) (k : Fin 6) (h : k ≠ s) :
    Far (sh s i 0 + gA s j) (bea s.val i k) := by
  rw [bea_ray]
  fin_cases s <;> fin_cases k <;> first
    | exact absurd rfl h
    | (fin_cases j <;> simp [Far, ray, sh, gA, bs, rd, md] <;> omega)

/-- The group near beacon `s` is far from the other beacons (second round of an adjustment). -/
theorem farB (s : Fin 6) (i : ℕ) (j : Fin 3) (k : Fin 6) (h : k ≠ s) :
    Far (sh s i 0 + gB s j) (bea s.val i k) := by
  rw [bea_ray]
  fin_cases s <;> fin_cases k <;> first
    | exact absurd rfl h
    | (fin_cases j <;> simp [Far, ray, sh, gB, bs, rd, md] <;> omega)

/-- The group is far from all beacons in the third round of an adjustment. -/
theorem farC (s : Fin 6) (i : ℕ) (j : Fin 3) (k : Fin 6) :
    Far (sh s i 0 + gC s j) (bea (s.val + 1) i k) := by
  rw [bea_ray]
  fin_cases s <;> fin_cases k <;> fin_cases j <;> simp [Far, ray, sh, gC, bs, rd, md] <;> omega

set_option maxHeartbeats 1000000 in
/-- The group is far from all beacons in the first round of a double step. -/
theorem farW (s : Fin 6) (i n : ℕ) (hn : n < len s i) (j : Fin 3) (k : Fin 6) :
    Far (sh s i n + gW s j) (bea (s.val + 1) i k) := by
  rw [bea_ray]
  fin_cases s <;> fin_cases k <;> fin_cases j <;>
    simp [Far, ray, sh, gW, bs, rd, md, vd, len] at hn ⊢ <;> omega

set_option maxHeartbeats 1000000 in
/-- In the second round of a double step, only the next beacon can be near, and only at the end of
the side. -/
theorem farV (s : Fin 6) (i n : ℕ) (hn : n < len s i) (j : Fin 3) (k : Fin 6)
    (h : k ≠ s + 1 ∨ n + 1 ≠ len s i) : Far (sh s i n + gV s j) (bea (s.val + 1) i k) := by
  rw [bea_ray]
  fin_cases s <;> fin_cases k <;> fin_cases j <;>
    simp [Far, ray, sh, gV, bs, rd, md, vd, len] at hn h ⊢ <;> omega

/-! ## The rounds of the spiral -/

/-- The group, as robots of the configuration. -/
def S3 : List (Fin 9) := [0, 1, 2]

/-- The group and the beacon `s`, as robots of the configuration. -/
def S4 (s : Fin 6) : List (Fin 9) := [0, 1, 2, Fin.natAdd 3 s]

theorem castAdd_mem_S3 : ∀ j : Fin 3, (Fin.castAdd 6 j : Fin 9) ∈ S3 := by decide

theorem natAdd_not_mem_S3 : ∀ k : Fin 6, (Fin.natAdd 3 k : Fin 9) ∉ S3 := by decide

theorem castAdd_mem_S4 : ∀ (s : Fin 6) (j : Fin 3), (Fin.castAdd 6 j : Fin 9) ∈ S4 s := by decide

theorem natAdd_mem_S4 : ∀ s k : Fin 6, (Fin.natAdd 3 k : Fin 9) ∈ S4 s ↔ k = s := by decide

/-- The value of a configuration at a robot of the group. -/
theorem conf_left (g : Fin 3 → Node) (b : Fin 6 → Node) (j : Fin 3) :
    conf g b (Fin.castAdd 6 j) = g j := Fin.append_left g b j

/-- The value of a configuration at a beacon. -/
theorem conf_right (g : Fin 3 → Node) (b : Fin 6 → Node) (k : Fin 6) :
    conf g b (Fin.natAdd 3 k) = b k := Fin.append_right g b k

/-- A statement on all robots is a statement on the group and on the beacons. -/
theorem robots_ind {Q : Fin 9 → Prop} (h : ∀ j : Fin 3, Q (Fin.castAdd 6 j))
    (h' : ∀ k : Fin 6, Q (Fin.natAdd 3 k)) : ∀ i, Q i :=
  fun i => Fin.addCases (m := 3) (n := 6) (motive := Q) h h' i

/-- A round of the group far from all beacons. -/
theorem step3 {p : Node} {kg kg' : Fin 3 → Node} {b : Fin 6 → Node} (hp : (p.1 + p.2) % 3 = 0)
    (hchk : Chk S3 (conf kg fun _ => 0) (conf kg' fun _ => 0))
    (hb : ∀ k, ((b k).1 + (b k).2) % 3 ≠ 1) (hgb : ∀ j k, Far (p + kg j) (b k))
    (hbb : ∀ k l, k ≠ l → Far (b k) (b l)) :
    StepTo (conf (fun j => p + kg j) b) (conf (fun j => p + kg' j) b) := by
  refine stepTo_of_chk hp hchk ?_ ?_ ?_ ?_
  · refine robots_ind (fun j _ => ?_) (fun k h => absurd h (natAdd_not_mem_S3 k))
    rw [conf_left, conf_left]
  · refine robots_ind (fun j _ => ?_) (fun k h => absurd h (natAdd_not_mem_S3 k))
    rw [conf_left, conf_left]
  · refine robots_ind (fun j h => absurd (castAdd_mem_S3 j) h) (fun k _ => ?_)
    rw [conf_right, conf_right]
    exact ⟨rfl, hb k⟩
  · have key : ∀ k, k ∉ S3 → ∀ j, j ≠ k →
        Far (conf (fun j => p + kg j) b j) (conf (fun j => p + kg j) b k) := by
      refine robots_ind (fun k h => absurd (castAdd_mem_S3 k) h) (fun k _ => ?_)
      refine robots_ind (fun j _ => ?_) (fun l h => ?_)
      · rw [conf_left, conf_right]; exact hgb j k
      · rw [conf_right, conf_right]; exact hbb l k (fun e => h (by rw [e]))
    exact fun j k hk hjk => key k hk j hjk

/-- A round of the group near beacon `s`. -/
theorem step4 (s : Fin 6) {p kb kb' : Node} {kg kg' : Fin 3 → Node} {b b' : Fin 6 → Node}
    (hp : (p.1 + p.2) % 3 = 0)
    (hchk : Chk (S4 s) (conf kg fun _ => kb) (conf kg' fun _ => kb'))
    (hs : b s = p + kb) (hs' : b' s = p + kb') (hb' : ∀ k, k ≠ s → b' k = b k)
    (hb : ∀ k, k ≠ s → ((b k).1 + (b k).2) % 3 ≠ 1) (hgb : ∀ j k, k ≠ s → Far (p + kg j) (b k))
    (hbb : ∀ k l, k ≠ l → Far (b k) (b l)) :
    StepTo (conf (fun j => p + kg j) b) (conf (fun j => p + kg' j) b') := by
  refine stepTo_of_chk hp hchk ?_ ?_ ?_ ?_
  · refine robots_ind (fun j _ => ?_) (fun k h => ?_)
    · rw [conf_left, conf_left]
    · rw [conf_right, conf_right, (natAdd_mem_S4 s k).1 h, hs]
  · refine robots_ind (fun j _ => ?_) (fun k h => ?_)
    · rw [conf_left, conf_left]
    · rw [conf_right, conf_right, (natAdd_mem_S4 s k).1 h, hs']
  · refine robots_ind (fun j h => absurd (castAdd_mem_S4 s j) h) (fun k h => ?_)
    have hk : k ≠ s := fun e => h ((natAdd_mem_S4 s k).2 e)
    rw [conf_right, conf_right]
    exact ⟨hb' k hk, hb k hk⟩
  · have key : ∀ k, k ∉ S4 s → ∀ j, j ≠ k →
        Far (conf (fun j => p + kg j) b j) (conf (fun j => p + kg j) b k) := by
      refine robots_ind (fun k h => absurd (castAdd_mem_S4 s k) h) (fun k h => ?_)
      refine robots_ind (fun j _ => ?_) (fun l h' => ?_)
      · rw [conf_left, conf_right]; exact hgb j k (fun e => h ((natAdd_mem_S4 s k).2 e))
      · rw [conf_right, conf_right]; exact hbb l k (fun e => h' (by rw [e]))
    exact fun j k hk hjk => key k hk j hjk

/-- The beacons are pairwise far. -/
theorem bea_far (m i : ℕ) (k l : Fin 6) (h : k ≠ l) : Far (bea m i k) (bea m i l) := by
  rw [bea_ray, bea_ray]
  exact ray_far k l h _ _ 0 0 le_rfl (by norm_num) le_rfl (by norm_num)

/-- The beacons are pairwise far in the second round of an adjustment. -/
theorem beaB_far (s : Fin 6) (i : ℕ) (k l : Fin 6) (h : k ≠ l) :
    Far (beaB s i k) (beaB s i l) := by
  obtain ⟨x, e, h0, h1, hk⟩ := beaB_ray s i k
  obtain ⟨y, e', h0', h1', hl⟩ := beaB_ray s i l
  rw [hk, hl]
  exact ray_far k l h _ _ e e' h0 h1 h0' h1'

/-- The beacons are on nodes. -/
theorem bea_class (m i : ℕ) (k : Fin 6) : ((bea m i k).1 + (bea m i k).2) % 3 ≠ 1 := by
  rw [bea_ray]; exact ray_class _ _

theorem chkA : ∀ s : Fin 6, Chk (S4 s) (conf (gA s) fun _ => bs s)
    (conf (gB s) fun _ => bs s + md s) := by decide +kernel

theorem chkB : ∀ s : Fin 6, Chk (S4 s) (conf (gB s) fun _ => bs s + md s)
    (conf (gC s) fun _ => bs s + rd s) := by decide +kernel

theorem chkC : ∀ s : Fin 6, Chk S3 (conf (gC s) fun _ => 0) (conf (gW s) fun _ => 0) := by
  decide +kernel

theorem chkW : ∀ s : Fin 6, Chk S3 (conf (gW s) fun _ => 0) (conf (gV s) fun _ => 0) := by
  decide +kernel

theorem chkV : ∀ s : Fin 6, Chk S3 (conf (gV s) fun _ => 0)
    (conf (fun j => vd s + gW s j) fun _ => 0) := by decide +kernel

theorem chkVn : ∀ s : Fin 6, Chk (S4 (s + 1)) (conf (gV s) fun _ => kn s)
    (conf (fun j => vd s + gW s j) fun _ => kn s) := by decide +kernel

/-- First round of the adjustment at beacon `s` (Fig. 34a). -/
theorem step_A (s : Fin 6) (i : ℕ) : StepTo (cfg (.A s i)) (cfg (.B s i)) := by
  refine step4 s (sh_class s i 0) (chkA s) ?_ ?_ ?_ (fun k _ => bea_class _ _ k)
    (fun j k h => farA s i j k h) (bea_far _ _)
  · simp [bea, add_comm]
  · simp [beaB]
  · intro k hk; simp [beaB, hk]

/-- Second round of the adjustment at beacon `s` (Fig. 34b). -/
theorem step_B (s : Fin 6) (i : ℕ) : StepTo (cfg (.B s i)) (cfg (.C s i)) := by
  have hb : ∀ k, k ≠ s → beaB s i k = bea s.val i k := fun k hk => by simp [beaB, hk]
  refine step4 s (sh_class s i 0) (chkB s) ?_ ?_ ?_ (fun k h => ?_)
    (fun j k h => ?_) (beaB_far _ _)
  · simp [beaB]
  · unfold bea sh
    rw [ite_eq_left (Nat.lt_succ_self _)]
    apply Prod.ext <;> simp <;> ring
  · intro k hk
    rw [hb k hk]
    unfold bea
    have : k.val ≠ s.val := fun e => hk (Fin.ext e)
    congr 2
    split_ifs <;> omega
  · rw [hb k h]; exact bea_class _ _ k
  · rw [hb k h]; exact farB s i j k h

/-- Third round of the adjustment at beacon `s` (Fig. 34c). -/
theorem step_C (s : Fin 6) (i : ℕ) : StepTo (cfg (.C s i)) (cfg (.W s i 0)) :=
  step3 (sh_class s i 0) (chkC s) (bea_class _ _) (farC s i) (bea_far _ _)

/-- First round of a double step (Fig. 33). -/
theorem step_W (s : Fin 6) (i n : ℕ) (hn : n < len s i) :
    StepTo (cfg (.W s i n)) (cfg (.V s i n)) :=
  step3 (sh_class s i n) (chkW s) (bea_class _ _) (farW s i n hn) (bea_far _ _)

/-- The next double step. -/
theorem cfg_W_succ (s : Fin 6) (i n : ℕ) :
    cfg (.W s i (n + 1)) = conf (fun j => sh s i n + (vd s + gW s j)) (bea (s.val + 1) i) := by
  have h : sh s i (n + 1) = sh s i n + vd s := by
    unfold sh; apply Prod.ext <;> simp <;> ring
  simp only [cfg, h, add_assoc]

/-- The next beacon at the end of a side. -/
theorem bea_end (s : Fin 6) (i n : ℕ) (hn : n + 1 = len s i) :
    bea (s.val + 1) i (s + 1) = sh s i n + kn s := by
  rw [bea_ray]
  fin_cases s <;> simp [ray, sh, kn, bs, rd, vd, md, len] at hn ⊢ <;> omega

/-- Second round of a double step (Fig. 33). -/
theorem step_V (s : Fin 6) (i n : ℕ) (hn : n < len s i) :
    StepTo (cfg (.V s i n)) (cfg (.W s i (n + 1))) := by
  rw [cfg_W_succ]
  by_cases h : n + 1 = len s i
  · exact step4 (s + 1) (sh_class s i n) (chkVn s) (bea_end s i n h) (bea_end s i n h)
      (fun _ _ => rfl) (fun k _ => bea_class _ _ k) (fun j k hk => farV s i n hn j k (Or.inl hk))
      (bea_far _ _)
  · exact step3 (sh_class s i n) (chkV s) (bea_class _ _)
      (fun j k => farV s i n hn j k (Or.inr h)) (bea_far _ _)

/-- The end of a side is the beginning of the next adjustment. -/
theorem cfg_corner (s : Fin 6) (i : ℕ) : cfg (corner s i) = cfg (.W s i (len s i)) := by
  have hg : ∀ s : Fin 6, s ≠ 5 →
      ∀ j, sh (s + 1) i 0 + gA (s + 1) j = sh s i (len s i) + gW s j := by
    intro s hs j
    fin_cases s <;> first
      | exact absurd rfl hs
      | (fin_cases j <;> simp [sh, gA, gW, rd, vd, len] <;> omega)
  have hg5 : ∀ j, sh 0 (i + 1) 0 + gA 0 j = sh 5 i (len 5 i) + gW 5 j := by
    intro j
    fin_cases j <;> simp [sh, gA, gW, rd, vd, len] <;> omega
  unfold corner
  split_ifs with h
  · subst h
    simp only [cfg, hg5]
    congr 1
    funext k
    have := k.isLt
    simp [bea, this]
  · simp only [cfg, hg s h]
    congr 1
    have : ((s + 1 : Fin 6)).val = s.val + 1 := by
      revert h; revert s; decide
    rw [this]

/-- The first 28 rounds, checked at concrete nodes (Fig. 32). -/
theorem chk_init : ∀ t : Fin 28, Chk (List.finRange 9) (ini t.val)
    (if t.val = 27 then cfg (.A 0 0) else ini (t.val + 1)) := by
  decide +kernel

/-- **The rounds of `A⎔₂`** ([Babicky2026Infinite], Theorem 12): each state is followed by the next
one, whatever frames the adversary chooses, and no collision is possible. -/
theorem next_spec (s : St) (h : Valid s) : StepTo (cfg s) (cfg (next s)) := by
  cases s with
  | init t =>
    have h1 := chk_init ⟨t, h⟩
    have h2 : cfg (next (.init t)) = if t = 27 then cfg (.A 0 0) else ini (t + 1) := by
      simp only [next]; split_ifs <;> rfl
    rw [h2]
    refine stepTo_of_chk (p := 0) (by decide) h1 (fun j _ => (zero_add _).symm)
      (fun j _ => (zero_add _).symm) ?_ ?_
    · intro j hj; exact absurd (List.mem_finRange j) hj
    · intro j k hk; exact absurd (List.mem_finRange k) hk
  | A s i => exact step_A s i
  | B s i => exact step_B s i
  | C s i => exact step_C s i
  | W s i n => exact step_W s i n h
  | V s i n =>
    have h1 := step_V s i n h
    simp only [next]
    split_ifs with hn
    · rw [cfg_corner, ← hn]; exact h1
    · exact h1

/-! ## Every valid state occurs -/

/-- The state occurs in the execution. -/
def Occurs (s : St) : Prop := ∃ t, next^[t] (.init 0) = s

/-- The state after an occurring state occurs. -/
theorem Occurs.next {s : St} (h : Occurs s) : Occurs (next s) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t + 1, Function.iterate_succ_apply' _ _ _⟩

/-- The first 28 rounds occur. -/
theorem occurs_init : ∀ t < 28, Occurs (.init t)
  | 0, _ => ⟨0, rfl⟩
  | t + 1, h => by
    have h1 := (occurs_init t (by omega)).next
    have h2 : t ≠ 27 := by omega
    simpa [InfhexNineOblivious.next, h2] using h1

/-- All double steps of a side occur. -/
theorem occurs_W {s : Fin 6} {i : ℕ} (h : Occurs (.A s i)) : ∀ n < len s i, Occurs (.W s i n) := by
  intro n
  induction n with
  | zero => intro _; exact h.next.next.next
  | succ n ih =>
    intro hn
    have h1 := (ih (by omega)).next.next
    have h2 : n + 1 ≠ len s i := by omega
    simpa [InfhexNineOblivious.next, h2] using h1

/-- A side ends at the next beacon. -/
theorem occurs_corner {s : Fin 6} {i : ℕ} (h : Occurs (.A s i)) : Occurs (corner s i) := by
  have h0 : len s i - 1 + 1 = len s i := by unfold len; split_ifs <;> omega
  have h1 := (occurs_W h (len s i - 1) (by omega)).next.next
  simpa [InfhexNineOblivious.next, h0] using h1

/-- Every adjustment occurs. -/
theorem occurs_A (s : Fin 6) (i : ℕ) : Occurs (.A s i) := by
  have all : ∀ i, Occurs (.A 0 i) → ∀ s : Fin 6, Occurs (.A s i) := by
    intro i h0
    have h1 : Occurs (.A 1 i) := occurs_corner h0
    have h2 : Occurs (.A 2 i) := occurs_corner h1
    have h3 : Occurs (.A 3 i) := occurs_corner h2
    have h4 : Occurs (.A 4 i) := occurs_corner h3
    have h5 : Occurs (.A 5 i) := occurs_corner h4
    intro s
    match s with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
  have zero : ∀ i, Occurs (.A 0 i) := by
    intro i
    induction i with
    | zero => exact (occurs_init 27 (by omega)).next
    | succ i ih => exact occurs_corner (all i ih 5)
  exact all i (zero i) s

/-- Every valid state occurs in the execution. -/
theorem occurs_of_valid (s : St) (h : Valid s) : Occurs s := by
  cases s with
  | init t => exact occurs_init t h
  | A s i => exact occurs_A s i
  | B s i => exact (occurs_A s i).next
  | C s i => exact (occurs_A s i).next.next
  | W s i n => exact occurs_W (occurs_A s i) n h
  | V s i n => exact (occurs_W (occurs_A s i) n h).next

/-! ## Every node is visited -/

/-- The node `v` is occupied in some valid state. -/
def Vis (v : Node) : Prop := ∃ s, Valid s ∧ ∃ k, cfg s k = v

/-- The back robot of the group visits the nodes of one type on a side. -/
theorem vis_back (s : Fin 6) (i n : ℕ) (h : n < len s i) : Vis (sh s i n + gW s 2) :=
  ⟨.W s i n, h, Fin.castAdd 6 2, conf_left _ _ _⟩

/-- The middle robot of the group visits the nodes of the other type on a side. -/
theorem vis_mid (s : Fin 6) (i n : ℕ) (h : n < len s i) : Vis (sh s i n + gW s 1) :=
  ⟨.W s i n, h, Fin.castAdd 6 1, conf_left _ _ _⟩

/-- The configuration at the end of a side. -/
theorem vis_end (s : Fin 6) (i : ℕ) (j : Fin 3) : Vis (sh s i (len s i) + gW s j) := by
  refine ⟨corner s i, ?_, Fin.castAdd 6 j, ?_⟩
  · unfold corner; split_ifs <;> trivial
  · rw [cfg_corner]; exact conf_left _ _ _

/-- The node behind the corner is visited in the third round of the adjustment. -/
theorem vis_behind (s : Fin 6) (i : ℕ) : Vis (sh s i (len s i + 1) + gW s 2) := by
  by_cases hs : s = 5
  · subst hs
    refine ⟨.C 0 (i + 1), trivial, Fin.castAdd 6 2, (conf_left _ _ _).trans ?_⟩
    simp [sh, gC, gW, rd, vd, len]; omega
  · refine ⟨.C (s + 1) i, trivial, Fin.castAdd 6 2, (conf_left _ _ _).trans ?_⟩
    fin_cases s <;> first
      | exact absurd rfl hs
      | (simp [sh, gC, gW, rd, vd, len]; omega)

/-- The nodes of the first type on side `s` in phase `i`. -/
theorem vis_P (s : Fin 6) (i n : ℤ) (v : Node) (hi : 0 ≤ i) (h0 : 0 ≤ n)
    (h : n ≤ (len s i.toNat : ℕ) + 1)
    (e1 : v.1 = i * (rd s).1 + n * (vd s).1 + (gW s 2).1)
    (e2 : v.2 = i * (rd s).2 + n * (vd s).2 + (gW s 2).2) : Vis v := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [Int.toNat_natCast] at h
  have e : v = sh s i n + gW s 2 := Prod.ext e1 e2
  rw [e]
  rcases (by omega : n < len s i ∨ n = len s i ∨ n = len s i + 1) with h | rfl | rfl
  · exact vis_back s i n h
  · exact vis_end s i 2
  · exact vis_behind s i

/-- The nodes of the second type on side `s` in phase `i`. -/
theorem vis_Q (s : Fin 6) (i n : ℤ) (v : Node) (hi : 0 ≤ i) (h0 : 0 ≤ n)
    (h : n ≤ (len s i.toNat : ℕ))
    (e1 : v.1 = i * (rd s).1 + n * (vd s).1 + (gW s 1).1)
    (e2 : v.2 = i * (rd s).2 + n * (vd s).2 + (gW s 1).2) : Vis v := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [Int.toNat_natCast] at h
  have e : v = sh s i n + gW s 1 := Prod.ext e1 e2
  rw [e]
  rcases (by omega : n < len s i ∨ n = len s i) with h | rfl
  · exact vis_mid s i n h
  · exact vis_end s i 1

/-- The nodes in the centre of the spiral are visited in the first 28 rounds. -/
theorem vis_centre : ∀ x ∈ Finset.Icc (-2 : ℤ) 5, ∀ y ∈ Finset.Icc (-3 : ℤ) 5, (x + y) % 3 ≠ 1 →
    -4 ≤ x + y ∧ x + y ≤ 9 ∧ -3 ≤ 2 * x - y ∧ 2 * x - y ≤ 7 ∧ -7 ≤ x - 2 * y ∧ x - 2 * y ≤ 6 →
    ∃ t : Fin 28, ∃ k : Fin 9, ini t.val k = (x, y) := by
  decide +kernel

/-- Every left-facing node outside the centre is visited: the plane is divided into six sectors,
one for each side of the spiral; in a sector, `i` counts the phases and `n` the double steps. -/
theorem cover_left (x y : ℤ) (hc : (x + y) % 3 = 0)
    (hbox : ¬ (-4 ≤ x + y ∧ x + y ≤ 9 ∧ -3 ≤ 2 * x - y ∧ 2 * x - y ≤ 7 ∧
      -7 ≤ x - 2 * y ∧ x - 2 * y ≤ 6)) : Vis (x, y) := by
  by_cases h0 : 0 ≤ -x - y ∧ x - 2 * y < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = -2 * x + y - 6 ∧
        3 * n = -x - y :=
      ⟨(-2 * x + y - 6) / 3, (-x - y) / 3, by omega, by omega⟩
    exact vis_Q 0 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h1 : 0 ≤ x - 2 * y ∧ 2 * x - y - 3 < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = -x - y - 6 ∧
        3 * n = x - 2 * y :=
      ⟨(-x - y - 6) / 3, (x - 2 * y) / 3, by omega, by omega⟩
    exact vis_P 1 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h2 : 0 ≤ 2 * x - y - 3 ∧ x + y < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = x - 2 * y - 9 ∧
        3 * n = 2 * x - y - 3 :=
      ⟨(x - 2 * y - 9) / 3, (2 * x - y - 3) / 3, by omega, by omega⟩
    exact vis_Q 2 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h3 : 0 ≤ x + y ∧ -x + 2 * y - 3 < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = 2 * x - y - 9 ∧
        3 * n = x + y :=
      ⟨(2 * x - y - 9) / 3, (x + y) / 3, by omega, by omega⟩
    exact vis_P 3 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h4 : 0 ≤ -x + 2 * y - 3 ∧ -2 * x + y + 3 < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = x + y - 12 ∧
        3 * n = -x + 2 * y - 3 :=
      ⟨(x + y - 12) / 3, (-x + 2 * y - 3) / 3, by omega, by omega⟩
    exact vis_Q 4 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h5 : 0 ≤ -2 * x + y + 3 ∧ -x - y < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = -x + 2 * y - 9 ∧
        3 * n = -2 * x + y + 3 :=
      ⟨(-x + 2 * y - 9) / 3, (-2 * x + y + 3) / 3, by omega, by omega⟩
    exact vis_P 5 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  omega

/-- Every right-facing node outside the centre is visited: the plane is divided into six sectors,
one for each side of the spiral; in a sector, `i` counts the phases and `n` the double steps. -/
theorem cover_right (x y : ℤ) (hc : (x + y) % 3 = 2)
    (hbox : ¬ (-4 ≤ x + y ∧ x + y ≤ 9 ∧ -3 ≤ 2 * x - y ∧ 2 * x - y ≤ 7 ∧
      -7 ≤ x - 2 * y ∧ x - 2 * y ≤ 6)) : Vis (x, y) := by
  by_cases h0 : 0 ≤ -x - y + 2 ∧ x - 2 * y - 2 < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = -2 * x + y - 5 ∧
        3 * n = -x - y + 2 :=
      ⟨(-2 * x + y - 5) / 3, (-x - y + 2) / 3, by omega, by omega⟩
    exact vis_P 0 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h1 : 0 ≤ x - 2 * y - 2 ∧ 2 * x - y - 1 < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = -x - y - 7 ∧
        3 * n = x - 2 * y - 2 :=
      ⟨(-x - y - 7) / 3, (x - 2 * y - 2) / 3, by omega, by omega⟩
    exact vis_Q 1 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h2 : 0 ≤ 2 * x - y - 1 ∧ x + y - 2 < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = x - 2 * y - 8 ∧
        3 * n = 2 * x - y - 1 :=
      ⟨(x - 2 * y - 8) / 3, (2 * x - y - 1) / 3, by omega, by omega⟩
    exact vis_P 2 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h3 : 0 ≤ x + y - 2 ∧ -x + 2 * y - 1 < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = 2 * x - y - 10 ∧
        3 * n = x + y - 2 :=
      ⟨(2 * x - y - 10) / 3, (x + y - 2) / 3, by omega, by omega⟩
    exact vis_Q 3 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h4 : 0 ≤ -x + 2 * y - 1 ∧ -2 * x + y + 1 < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = x + y - 11 ∧
        3 * n = -x + 2 * y - 1 :=
      ⟨(x + y - 11) / 3, (-x + 2 * y - 1) / 3, by omega, by omega⟩
    exact vis_P 4 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  by_cases h5 : 0 ≤ -2 * x + y + 1 ∧ -x - y + 2 < 0
  · obtain ⟨i, n, hi, hn⟩ : ∃ i n : ℤ, 3 * i = -x + 2 * y - 10 ∧
        3 * n = -2 * x + y + 1 :=
      ⟨(-x + 2 * y - 10) / 3, (-2 * x + y + 1) / 3, by omega, by omega⟩
    exact vis_Q 5 i n (x, y) (by omega) (by omega) (by simp [len]; omega)
      (by simp [rd, vd, gW]; omega) (by simp [rd, vd, gW]; omega)
  omega

/-- **Every node of the hexagonal grid is occupied in some valid state.** -/
theorem cover (v : Node) (hv : IsNode .hex v) : ∃ s, Valid s ∧ ∃ k, cfg s k = v := by
  obtain ⟨x, y⟩ := v
  have hv : (x + y) % 3 ≠ 1 := hv
  by_cases hbox : -4 ≤ x + y ∧ x + y ≤ 9 ∧ -3 ≤ 2 * x - y ∧ 2 * x - y ≤ 7 ∧
      -7 ≤ x - 2 * y ∧ x - 2 * y ≤ 6
  · obtain ⟨t, k, h⟩ := vis_centre x (Finset.mem_Icc.2 (by omega)) y
      (Finset.mem_Icc.2 (by omega)) hv hbox
    exact ⟨.init t.val, t.isLt, k, h⟩
  rcases (by omega : (x + y) % 3 = 0 ∨ (x + y) % 3 = 2) with hc | hc
  · exact cover_left x y hc hbox
  · exact cover_right x y hc hbox

/-! ## The rows -/

/-- Every state of the execution is valid. -/
theorem valid_iterate (t : ℕ) : Valid (next^[t] (.init 0)) := by
  induction t with
  | zero => exact Nat.zero_lt_succ _
  | succ t ih => rw [Function.iterate_succ_apply']; exact valid_next _ ih

/-- The run under every admissible schedule is the sequence of the states: `A⎔₂` is well-defined. -/
theorem run_eq (σ : ℕ → Fin 9 → IT) (hσ : SchedAdm 3 alg σ) (t : ℕ) :
    run 3 alg σ t = st (cfg (next^[t] (.init 0))) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h1, -, -⟩ := next_spec _ (valid_iterate t)
    funext i
    have hf := hσ t i
    rw [ih] at hf
    show move 3 alg (run 3 alg σ t) i (σ t i) = _
    rw [ih, Function.iterate_succ_apply']
    exact h1 i (σ t i) hf

/-- **[Babicky2026Infinite], Theorems 6 and 12**: `A⎔₂` explores the infinite hexagonal grid with
visibility 3. -/
theorem alg_solves : Solves 3 alg := by
  constructor
  · intro σ hσ v hv
    obtain ⟨s, hs, k, hk⟩ := cover v hv
    obtain ⟨t, rfl⟩ := occurs_of_valid s hs
    exact ⟨t, k, by rw [run_eq σ hσ t]; exact hk⟩
  · intro σ hσ t
    obtain ⟨h0, h1, h2⟩ := next_spec _ (valid_iterate t)
    rw [run_eq σ hσ t]
    rintro ⟨i, j, hij, f, f', hf, hf', h⟩
    rw [h0 i f hf, h0 j f' hf'] at h
    rcases h with h | h
    · exact h1 i j hij h
    · exact h2 i j hij h

/-- `A⎔₂` as an algorithm of the oblivious variant. -/
def algObl : {a : InfGridAlgo .hex // a.colours = 1} := ⟨alg, rfl⟩

/-- **The survey row** ([Babicky2026Infinite], Theorems 6 and 12): nine oblivious robots explore the
infinite hexagonal grid under FSYNC with visibility 3. -/
theorem nine_robots_one_colour :
    Claims.exploration_luminous.obligation_Babicky2026Infinite_infhex_oblivious_fsync_visit_phi3_0_at_model :=
  ⟨algObl, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨(), trivial⟩, fun _ _ => alg_solves⟩

/-- **The survey row**: one colour is enough, and no algorithm has fewer. -/
theorem one_colour_optimal :
    Claims.exploration_luminous.obligation_optimal_colours_infhex_oblivious_fsync_visit_phi3_at_model := by
  exact ⟨⟨algObl, le_rfl, ⟨(), trivial⟩, fun _ _ => alg_solves⟩, fun a _ => a.1.colours_pos⟩

end MobilityMatters.Survey.ExplorationLuminous.Rows.InfhexNineOblivious
