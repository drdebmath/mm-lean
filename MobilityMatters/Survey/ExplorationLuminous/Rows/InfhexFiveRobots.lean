module

public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InfhexFsyncVisitPhi2
public import Mathlib.Tactic.FinCases
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-!
# Five robots with three colours explore the infinite hexagonal grid with visibility 2

The algorithm `A⎔₁` of [Babicky2026Infinite] (Sect. 5, Theorem 5; Appendix, Theorem 11): a moving
group of one leader (colour `L`) and one follower (colour `F`) walks along an outward triangular
spiral, and three beacons (colour `B`) mark its corners.  At a corner the leader and the beacon
exchange their roles, and the corner moves outwards by three nodes.

| Source | Lean name | Status |
|---|---|---|
| [Babicky2026Infinite] Figs. 26-29, the algorithm `A⎔₁` | `alg` | DEFINED |
| [Babicky2026Infinite] Theorem 11, the sequence of configurations | `next_spec`, `run_eq` | PROVED |
| [Babicky2026Infinite] Theorem 11, every node is visited | `cover` | PROVED |
| [Babicky2026Infinite] Theorems 5 and 11 (survey row `obligation_Babicky2026Infinite_infhex_fsync_visit_phi2_0`) | `five_robots_three_colours` | PROVED |

## Conventions

* The model is `model_infhex_fsync_visit_phi2` (engine `Assemble/LuminousInfGrid.lean`), with its
  reading D-hex: the adversary uses the frames that map the neighbours of the robot's node to the
  neighbours of the origin.
* The colours are `0 = L`, `1 = F`, `2 = B`.  The figures of the paper are drawn at nodes of both
  types; `patterns` lists each rule at the left-facing node `(0, 0)`.
* A view that matches no rule of the paper means "stay and keep the colour"; the paper leaves
  this case implicit (it occurs for the beacons).
* The survey records memory and time as finite only; the model does not measure them.
* Deviations from the paper's proof: the execution is described by the states `St` instead of the
  phases `Cⁱ`; the visited nodes are listed directly instead of through the sets `S_i`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Rows.InfhexFiveRobots

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousInfGrid
open MobilityMatters.Survey.ExplorationLuminous.InfiniteGridModels

/-! ## The algorithm -/

/-- A robot's state: its node and its colour (`0 = L`, `1 = F`, `2 = B`). -/
abbrev RState := Node × Fin 3

/-- The nodes at distance at most 2 from the left-facing node `(0, 0)`. -/
def pts : List Node :=
  [(0, 0), (1, 1), (-1, 0), (0, -1), (2, 1), (1, 2), (-2, -1), (-1, 1), (-1, -2), (1, -1)]

/-- The rules of the paper (view, move, new colour), seen from a left-facing node: the rules of
the first round (Fig. 27), of the moving group (Fig. 28) and of an adjustment (Fig. 29). -/
def patterns : List (List RState × Node × Fin 3) :=
  [([((-1, 1), 1), ((-2, -1), 0), ((0, 0), 2), ((1, 2), 2)], (1, 1), 0),
   ([((0, 0), 1), ((-1, -2), 0), ((1, -1), 2), ((2, 1), 2), ((-1, 1), 1)], (0, -1), 1),
   ([((1, -1), 1), ((0, 0), 1)], (0, 0), 2),
   ([((1, 2), 1), ((0, 0), 0)], (0, -1), 0),
   ([((0, 0), 1), ((-1, -2), 0)], (0, -1), 1),
   ([((0, 0), 0), ((-2, -1), 2), ((1, -1), 1)], (-1, 0), 0),
   ([((0, 0), 0), ((1, 1), 2), ((-1, 1), 1)], (0, -1), 0),
   ([((0, 0), 0), ((-1, -2), 2), ((1, -1), 1)], (-1, 0), 2),
   ([((-1, 1), 0), ((-2, -1), 2), ((0, 0), 1)], (-1, 0), 1),
   ([((1, 2), 0), ((0, 0), 2), ((2, 1), 1)], (0, -1), 0),
   ([((0, 0), 2), ((-1, 1), 1)], (0, -1), 2),
   ([((1, -1), 2), ((1, 2), 0), ((0, 0), 1)], (1, 1), 1)]

/-- The colour at `u` in a list of states. -/
def look (W : List RState) (u : Node) : Option (Fin 3) :=
  (W.find? (fun s => decide (s.1 = u))).map Prod.snd

/-- The colour at `u` in a view that is given by its values on `pts`. -/
def lookC (code : List (Option (Fin 3))) (u : Node) : Option (Fin 3) :=
  ((pts.zip code).find? (fun s => decide (s.1 = u))).bind Prod.snd

/-- The six isometries that map the neighbours of a left-facing node to themselves. -/
def syms : List IT :=
  [(0, false), (2, false), (4, false), (1, true), (3, true), (5, true)]

/-- The rule on a view given by its values on `pts`: the first rule that matches up to a symmetry
of the grid; a robot whose view matches no rule stays and keeps its colour. -/
def ruleC (code : List (Option (Fin 3))) : Node × Fin 3 :=
  match (syms.product patterns).find?
      (fun q => pts.all fun u => decide (lookC code (act q.1 u) = look q.2.1 u)) with
  | some q => (act q.1 q.2.2.1, q.2.2.2)
  | none => ((0, 0), (lookC code (0, 0)).getD 0)

/-- The transition function `T` of `A⎔₁`. -/
def ruleT (V : Node → Option (Fin 3)) : Node × Fin 3 := ruleC (pts.map V)

/-- The initial configuration (Fig. 26). -/
def init0 : Fin 5 → RState :=
  ![((0, 2), 2), ((1, 1), 1), ((-1, 0), 2), ((2, 0), 1), ((2, 3), 0)]

/-- The algorithm `A⎔₁`: five robots, three colours. -/
@[reducible] def alg : InfGridAlgo .hex where
  robots := 5
  colours := 3
  robots_pos := by decide
  colours_pos := by decide
  start := init0
  start_node := by
    intro i
    show ((init0 i).1.1 + (init0 i).1.2) % 3 ≠ 1
    revert i; decide
  start_inj := by
    show Function.Injective (fun i => (init0 i).1)
    decide
  rule := ruleT

/-- The rule depends only on the values of the view on `pts`. -/
theorem ruleT_congr {V V' : Node → Option (Fin 3)} (h : ∀ u ∈ pts, V u = V' u) :
    ruleT V = ruleT V' := by
  unfold ruleT
  rw [List.map_congr_left h]

/-! ## Views on the hexagonal grid -/

/-- The offsets at distance at most 2 from `v`. -/
def ball (v : Node) : List Node :=
  if (v.1 + v.2) % 3 = 0 then pts else pts.map (fun u => (-u.1, -u.2))

/-- The offsets at distance at most 2 from a node of either type. -/
def offs : List Node :=
  [(0, 0), (1, 1), (-1, 0), (0, -1), (2, 1), (1, 2), (-2, -1), (-1, 1), (-1, -2), (1, -1),
    (-1, -1), (1, 0), (0, 1)]

/-- `N0` on the hexagonal grid, as a decidable statement. -/
def IsN0 (d : Node) : Prop := d = (1, 1) ∨ d = (-1, 0) ∨ d = (0, -1)

instance (d : Node) : Decidable (IsN0 d) := by unfold IsN0; infer_instance

/-- `IsN0` is the engine's `N0` on the hexagonal grid. -/
theorem isN0_iff (d : Node) : IsN0 d ↔ N0 .hex d := by
  obtain ⟨a, b⟩ := d
  simp [IsN0, N0]

/-- The frame `f` maps the neighbours of a node of the type of `v` to `N0`. -/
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
    refine ⟨key _ ?_ ?_, key _ ?_ ?_, key _ ?_ ?_⟩ <;> first | (simp [triDir]; done) | (simp only; omega)
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨key _ ?_ ?_, key _ ?_ ?_, key _ ?_ ?_⟩ <;> first | (simp [triDir]; done) | (simp only; omega)

/-- The inverse of an admissible frame maps `pts` to the offsets at distance at most 2 (both types). -/
theorem act_mem_pts : ∀ f : IT, (FrameOK true f → ∀ w ∈ pts, act (inv f) w ∈ pts) ∧
    (FrameOK false f → ∀ w ∈ pts, act (inv f) w ∈ pts.map (fun u => (-u.1, -u.2))) := by
  decide +kernel

/-- The inverse of an admissible frame at `v` maps `pts` into `ball v`. -/
theorem act_mem_ball {v : Node} {f : IT} (h : FrameOK (left v) f) {w : Node} (hw : w ∈ pts) :
    act (inv f) w ∈ ball v := by
  unfold ball
  by_cases h0 : (v.1 + v.2) % 3 = 0
  · rw [ite_eq_left h0]
    exact (act_mem_pts f).1 (by simpa [left, h0] using h) w hw
  · rw [ite_eq_right h0]
    exact (act_mem_pts f).2 (by simpa [left, h0] using h) w hw

/-- `ball v` is contained in `offs`. -/
theorem ball_sub_offs {v u : Node} (hu : u ∈ ball v) : u ∈ offs := by
  have h : (∀ u ∈ pts, u ∈ offs) ∧ ∀ u ∈ pts.map (fun u => (-u.1, -u.2)), u ∈ offs := by
    decide +kernel
  unfold ball at hu
  split_ifs at hu
  · exact h.1 u hu
  · exact h.2 u hu

/-- A walk of two steps through `v + d`. -/
theorem reach_two {v u : Node} (d : Node) (h1 : NbrOff .hex v d)
    (h2 : NbrOff .hex (v + d) (u - d)) : Reach .hex 2 v (v + u) := by
  refine .step (w := v + d) ?_ (.step (w := v + u) ?_ .here)
  · simpa [Adj] using h1
  · have : v + u - (v + d) = u - d := by abel
    simpa [Adj, this] using h2

/-- A walk of one step. -/
theorem reach_one {v u : Node} (h1 : NbrOff .hex v u) : Reach .hex 2 v (v + u) :=
  .step (w := v + u) (by simpa [Adj] using h1) .here

/-- Every offset of `ball v` is reached by a walk of length at most 2. -/
theorem reach_ball {v u : Node} (hv : (v.1 + v.2) % 3 ≠ 1) (hu : u ∈ ball v) :
    Reach .hex 2 v (v + u) := by
  obtain ⟨x, y⟩ := v
  simp only at hv
  unfold ball at hu
  split_ifs at hu with h0
  · simp only at h0
    simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : ((x, y) : Node) + (0, 0) = (x, y) := by simp
      rw [this]; exact .here
    · apply reach_one; simp [NbrOff, IsNode, triDir]; omega
    · apply reach_one; simp [NbrOff, IsNode, triDir]; omega
    · apply reach_one; simp [NbrOff, IsNode, triDir]; omega
    · apply reach_two (1, 1) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (1, 1) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (-1, 0) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (-1, 0) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (0, -1) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (0, -1) <;> simp [NbrOff, IsNode, triDir] <;> omega
  · simp only at h0
    simp only [pts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      neg_zero, neg_neg] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : ((x, y) : Node) + (0, 0) = (x, y) := by simp
      rw [this]; exact .here
    · apply reach_one; simp [NbrOff, IsNode, triDir]; omega
    · apply reach_one; simp [NbrOff, IsNode, triDir]; omega
    · apply reach_one; simp [NbrOff, IsNode, triDir]; omega
    · apply reach_two (-1, -1) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (-1, -1) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (1, 0) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (1, 0) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (0, 1) <;> simp [NbrOff, IsNode, triDir] <;> omega
    · apply reach_two (0, 1) <;> simp [NbrOff, IsNode, triDir] <;> omega

/-- No robot hides another one at distance at most 2 on the hexagonal grid. -/
theorem not_between {w u : Node} (hu : u ∈ offs) : ¬ Between w u := by
  obtain ⟨a, b⟩ := w
  rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
  rw [abs_le] at h5 h6
  simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Prod.ext_iff] at h0 h1 h2 h3 h4 h5 h6 <;> omega

/-- The view at an offset of `ball v` is `o` as soon as `o` describes the robot on that node. -/
theorem view_eq {C : Fin 5 → RState} (hinj : Function.Injective (fun i => (C i).1)) {v u : Node}
    (hv : (v.1 + v.2) % 3 ≠ 1) (hu : u ∈ ball v) (o : Option (Fin 3))
    (hs : ∀ c, o = some c → ∃ j, C j = (v + u, c)) (hn : o = none → ∀ j, (C j).1 ≠ v + u) :
    view .hex 2 C v u = o := by
  unfold view
  cases o with
  | none =>
    rw [dite_eq_right]
    rintro ⟨j, hj, -⟩
    exact hn rfl j hj
  | some c =>
    obtain ⟨j, hj⟩ := hs c rfl
    have h : ∃ j, (C j).1 = v + u ∧ Reach .hex 2 v (v + u) ∧
        ¬ ∃ j', Between ((C j').1 - v) u :=
      ⟨j, by rw [hj], reach_ball hv hu, fun ⟨_, h⟩ => not_between (ball_sub_offs hu) h⟩
    rw [dite_eq_left h]
    have h1 := (Classical.choose_spec h).1
    have h2 : Classical.choose h = j := hinj (by simp only [h1, hj])
    rw [h2, hj]

/-! ## One round -/

/-- One round leads from `G` to `G'` for every numbering of the robots and every choice of
admissible frames, without a possible collision. -/
def StepTo (G G' : Fin 5 → RState) : Prop :=
  (∀ (π : Equiv.Perm (Fin 5)) (i : Fin 5) (f : IT), Adm .hex (G (π i)).1 f →
    move 2 alg (fun i => G (π i)) i f = G' (π i)) ∧
  (∀ j k, j ≠ k → (G' j).1 ≠ (G' k).1) ∧
  (∀ j k, j ≠ k → ¬ ((G' j).1 = (G k).1 ∧ (G' k).1 = (G j).1))

/-- The colour at `u` among the first `m` robots of `K`. -/
def seen (m : ℕ) (K : Fin 5 → RState) (u : Node) : Option (Fin 3) :=
  ((List.finRange 5).find? (fun k => decide (k.val < m ∧ (K k).1 = u))).map (fun k => (K k).2)

/-- Robot `j` of the group `K` moves to its state in `K'` under the frame `f`. -/
def ChkMove (m : ℕ) (K K' : Fin 5 → RState) (j : Fin 5) (f : IT) : Prop :=
  ruleT (fun w => seen m K ((K j).1 + act (inv f) w)) = (act f ((K' j).1 - (K j).1), (K' j).2) ∧
    (IsN0 (act f ((K' j).1 - (K j).1)) ∨ (K' j).1 = (K j).1)

instance (m : ℕ) (K K' : Fin 5 → RState) (j : Fin 5) (f : IT) : Decidable (ChkMove m K K' j f) := by
  unfold ChkMove; infer_instance

/-- Robots `j` and `k` do not share a node and do not collide in the round from `K` to `K'`. -/
def ChkPair (K K' : Fin 5 → RState) (j k : Fin 5) : Prop :=
  (K j).1 ≠ (K k).1 ∧ (K' j).1 ≠ (K' k).1 ∧ ¬ ((K' j).1 = (K k).1 ∧ (K' k).1 = (K j).1)

instance (K K' : Fin 5 → RState) (j k : Fin 5) : Decidable (ChkPair K K' j k) := by
  unfold ChkPair; infer_instance

/-- The first `m` robots of `K`, alone on the grid, move to the first `m` states of `K'`. -/
def Chk (m : ℕ) (K K' : Fin 5 → RState) : Prop :=
  ∀ j : Fin 5, j.val < m →
    ((K j).1.1 + (K j).1.2) % 3 ≠ 1 ∧
    (∀ f : IT, FrameOK (left (K j).1) f → ChkMove m K K' j f) ∧
    (K' j).1 - (K j).1 ∈ offs ∧
    ∀ k : Fin 5, k.val < m → j ≠ k → ChkPair K K' j k

instance (m : ℕ) (K K' : Fin 5 → RState) : Decidable (Chk m K K') := by
  unfold Chk; infer_instance

/-- A beacon that sees no robot stays. -/
theorem alone_stays : ∀ f : IT,
    ruleT (fun w => if act (inv f) w = (0, 0) then some 2 else none) = ((0, 0), 2) := by
  decide +kernel

/-- `b` is not within distance 2 of `a`, for either type of `a`. -/
def Far (a b : Node) : Prop := ∀ u ∈ offs, b ≠ a + u

/-- `Far` is symmetric. -/
theorem Far.symm {a b : Node} (h : Far a b) : Far b a := by
  intro u hu hab
  have hneg : ∀ u ∈ offs, -u ∈ offs := by decide +kernel
  exact h (-u) (hneg u hu) (by rw [hab]; abel)

/-- `Far` from linear arithmetic on the coordinates. -/
theorem far_of {a b : Node}
    (h : ¬ (b.1 = a.1 ∧ b.2 = a.2) ∧ ¬ (b.1 = a.1 + 1 ∧ b.2 = a.2 + 1) ∧
      ¬ (b.1 = a.1 - 1 ∧ b.2 = a.2) ∧ ¬ (b.1 = a.1 ∧ b.2 = a.2 - 1) ∧
      ¬ (b.1 = a.1 + 2 ∧ b.2 = a.2 + 1) ∧ ¬ (b.1 = a.1 + 1 ∧ b.2 = a.2 + 2) ∧
      ¬ (b.1 = a.1 - 2 ∧ b.2 = a.2 - 1) ∧ ¬ (b.1 = a.1 - 1 ∧ b.2 = a.2 + 1) ∧
      ¬ (b.1 = a.1 - 1 ∧ b.2 = a.2 - 2) ∧ ¬ (b.1 = a.1 + 1 ∧ b.2 = a.2 - 1) ∧
      ¬ (b.1 = a.1 - 1 ∧ b.2 = a.2 - 1) ∧ ¬ (b.1 = a.1 + 1 ∧ b.2 = a.2) ∧
      ¬ (b.1 = a.1 ∧ b.2 = a.2 + 1)) : Far a b := by
  obtain ⟨x, y⟩ := a
  obtain ⟨z, t⟩ := b
  intro u hu hab
  simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hab h <;> omega

/-- Every isometry fixes the origin. -/
theorem act_zero : ∀ f : IT, act f 0 = (0, 0) := by decide

/-- The origin is an offset of `offs`. -/
theorem zero_mem_offs : (0 : Node) ∈ offs := by decide

/-- The result of a move whose rule output is the image of the offset `d`. -/
theorem move_of_out {C : Fin 5 → RState} {i : Fin 5} {f : IT} {d : Node} {c : Fin 3}
    (ho : ruleT (fun u => view .hex 2 C (C i).1 (act (inv f) u)) = (act f d, c))
    (hd : IsN0 (act f d) ∨ d = 0) : move 2 alg C i f = ((C i).1 + d, c) := by
  have ho' : out 2 alg C i f = (act f d, c) := ho
  unfold move
  rw [ho']
  rcases hd with hd | rfl
  · rw [ite_eq_left ((isN0_iff _).1 hd), act_inv_act]
  · have h0 : ¬ N0 .hex (act f 0) := by rw [act_zero]; exact not_N0_zero .hex
    rw [ite_eq_right h0]

/-- **One round from a local check.**  The first `m` robots form a group whose round is checked at
concrete nodes; every other robot is a beacon that is far from all robots. -/
theorem stepTo_of_chk {m : ℕ} {p : Node} {K K' G G' : Fin 5 → RState}
    (hp : (p.1 + p.2) % 3 = 0) (hchk : Chk m K K')
    (hG : ∀ j : Fin 5, j.val < m → G j = (p + (K j).1, (K j).2))
    (hG' : ∀ j : Fin 5, j.val < m → G' j = (p + (K' j).1, (K' j).2))
    (hR : ∀ j : Fin 5, m ≤ j.val → G' j = G j ∧ (G j).2 = 2 ∧ ((G j).1.1 + (G j).1.2) % 3 ≠ 1)
    (hF : ∀ j k : Fin 5, m ≤ k.val → j ≠ k → Far (G j).1 (G k).1) : StepTo G G' := by
  have hinj : ∀ j k, j ≠ k → (G j).1 ≠ (G k).1 := by
    intro j k hjk h
    by_cases hk : k.val < m
    · by_cases hj : j.val < m
      · rw [hG j hj, hG k hk] at h
        exact ((hchk j hj).2.2.2 k hk hjk).1 (add_left_cancel h)
      · exact hF k j (not_lt.1 hj) hjk.symm 0 zero_mem_offs (by rw [h, add_zero])
    · exact hF j k (not_lt.1 hk) hjk 0 zero_mem_offs (by rw [h, add_zero])
  have hmv : ∀ j : Fin 5, ∃ u ∈ offs, (G' j).1 = (G j).1 + u := by
    intro j
    by_cases hj : j.val < m
    · refine ⟨_, (hchk j hj).2.2.1, ?_⟩
      rw [hG j hj, hG' j hj]
      simp only
      abel
    · exact ⟨0, zero_mem_offs, by rw [(hR j (not_lt.1 hj)).1, add_zero]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro π i f hf
    have hCinj : Function.Injective (fun i => ((fun i => G (π i)) i).1) := by
      intro a b hab
      by_contra hne
      exact hinj (π a) (π b) (fun h => hne (π.injective h)) hab
    by_cases hj : (π i).val < m
    · obtain ⟨hn, hr, -, -⟩ := hchk (π i) hj
      have hG1 := hG (π i) hj
      have hG1' := hG' (π i) hj
      have hv : ((G (π i)).1.1 + (G (π i)).1.2) % 3 ≠ 1 := by
        rw [hG1]; simp only [Prod.fst_add, Prod.snd_add]; omega
      have hleft : left (G (π i)).1 = left (K (π i)).1 := by
        rw [hG1]; unfold left
        simp only [Prod.fst_add, Prod.snd_add]
        congr 1
        apply propext
        constructor <;> intro h <;> omega
      have hfr := frameOK_of_adm hv hf
      obtain ⟨hr1, hr2⟩ := hr f (hleft ▸ hfr)
      have key := move_of_out (C := fun i => G (π i)) (i := i) (f := f)
        (d := (K' (π i)).1 - (K (π i)).1) (c := (K' (π i)).2) ?_ ?_
      · rw [key]
        simp only
        rw [hG1, hG1']
        congr 1
        simp only
        abel
      · rw [← hr1]
        apply ruleT_congr
        intro w hw
        have hu := act_mem_ball hfr hw
        refine view_eq hCinj hv hu _ ?_ ?_
        · intro c hc
          unfold seen at hc
          rw [Option.map_eq_some_iff] at hc
          obtain ⟨k, hk, rfl⟩ := hc
          have hk' := List.find?_some hk
          simp only [decide_eq_true_eq] at hk'
          refine ⟨π.symm k, ?_⟩
          simp only [Equiv.apply_symm_apply]
          rw [hG k hk'.1, hk'.2, hG1, add_assoc]
        · intro hnone l hl
          by_cases hk : (π l).val < m
          · unfold seen at hnone
            rw [Option.map_eq_none_iff, List.find?_eq_none] at hnone
            apply hnone (π l) (List.mem_finRange _)
            rw [hG (π l) hk, hG1, add_assoc] at hl
            simp only [decide_eq_true_eq]
            exact ⟨hk, add_left_cancel hl⟩
          · refine hF (π i) (π l) (not_lt.1 hk) ?_ _ (ball_sub_offs hu) hl
            intro h; rw [h] at hj; exact hk hj
      · rcases hr2 with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h, sub_self])
    · obtain ⟨h1, h2, h3⟩ := hR (π i) (not_lt.1 hj)
      have hfr := frameOK_of_adm h3 hf
      have h0 := act_zero f
      have key := move_of_out (C := fun i => G (π i)) (i := i) (f := f) (d := 0) (c := 2) ?_
        (Or.inr rfl)
      · rw [key, h1]
        simp only [add_zero]
        rw [← h2]
      · rw [h0, ← alone_stays f]
        apply ruleT_congr
        intro w hw
        have hu := act_mem_ball hfr hw
        refine view_eq hCinj h3 hu _ ?_ ?_
        · intro c hc
          split_ifs at hc with hz
          refine ⟨i, ?_⟩
          rw [hz]
          simp only [Option.some.injEq] at hc
          rw [← hc, ← h2]
          have : (G (π i)).1 + ((0, 0) : Node) = (G (π i)).1 := add_zero _
          rw [this]
        · intro hnone l hl
          split_ifs at hnone with hz
          by_cases hil : π l = π i
          · rw [hil] at hl
            exact hz (left_eq_add.1 hl)
          · have hsub := ball_sub_offs hu
            exact (hF (π l) (π i) (not_lt.1 hj) hil).symm _ hsub hl
  · intro j k hjk h
    by_cases hk : k.val < m
    · by_cases hj : j.val < m
      · rw [hG' j hj, hG' k hk] at h
        exact ((hchk j hj).2.2.2 k hk hjk).2.1 (add_left_cancel h)
      · obtain ⟨u, hu, hu'⟩ := hmv k
        rw [(hR j (not_lt.1 hj)).1, hu'] at h
        exact hF k j (not_lt.1 hj) hjk.symm u hu h
    · obtain ⟨u, hu, hu'⟩ := hmv j
      rw [(hR k (not_lt.1 hk)).1, hu'] at h
      exact hF j k (not_lt.1 hk) hjk u hu h.symm
  · rintro j k hjk ⟨h, h'⟩
    by_cases hk : k.val < m
    · by_cases hj : j.val < m
      · rw [hG' j hj, hG k hk] at h
        rw [hG' k hk, hG j hj] at h'
        exact ((hchk j hj).2.2.2 k hk hjk).2.2 ⟨add_left_cancel h, add_left_cancel h'⟩
      · rw [(hR j (not_lt.1 hj)).1] at h
        exact hinj j k hjk h
    · rw [(hR k (not_lt.1 hk)).1] at h'
      exact hinj j k hjk h'.symm

/-! ## Configurations by role -/

/-- The configuration with the leader at `l`, the follower at `f` and the beacons at `a`, `b`,
`c`. -/
def cf (l f a b c : Node) : Fin 5 → RState := ![(l, 0), (f, 1), (a, 2), (b, 2), (c, 2)]

/-- One round leads from `G` to `G'` up to the numbering of the robots. -/
def Leads (G G' : Fin 5 → RState) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 5), StepTo G (fun j => G' (ρ j))

/-- `Leads` does not depend on the numbering of the robots. -/
theorem Leads.congr {G H H' : Fin 5 → RState} (h : Leads G H)
    (hH : ∃ τ : Equiv.Perm (Fin 5), H = fun j => H' (τ j)) : Leads G H' := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨τ, rfl⟩ := hH
  exact ⟨ρ.trans τ, hρ⟩

/-- The three beacons can be renamed cyclically. -/
theorem cf_rot (l f a b c : Node) :
    ∃ τ : Equiv.Perm (Fin 5), cf l f a b c = fun j => cf l f b c a (τ j) := by
  refine ⟨(Equiv.swap 2 4).trans (Equiv.swap 2 3), ?_⟩
  have h0 : ((Equiv.swap 2 4).trans (Equiv.swap 2 3) : Equiv.Perm (Fin 5)) 0 = 0 := by decide
  have h1 : ((Equiv.swap 2 4).trans (Equiv.swap 2 3) : Equiv.Perm (Fin 5)) 1 = 1 := by decide
  have h2 : ((Equiv.swap 2 4).trans (Equiv.swap 2 3) : Equiv.Perm (Fin 5)) 2 = 4 := by decide
  have h3 : ((Equiv.swap 2 4).trans (Equiv.swap 2 3) : Equiv.Perm (Fin 5)) 3 = 2 := by decide
  have h4 : ((Equiv.swap 2 4).trans (Equiv.swap 2 3) : Equiv.Perm (Fin 5)) 4 = 3 := by decide
  funext j
  match j with
  | 0 => rw [h0]; rfl
  | 1 => rw [h1]; rfl
  | 2 => rw [h2]; rfl
  | 3 => rw [h3]; rfl
  | 4 => rw [h4]; rfl

/-- A round in which the leader and the follower see no beacon. -/
theorem leads_two {l f a b c l' f' p kl kf kl' kf' : Node} (hp : (p.1 + p.2) % 3 = 0)
    (hchk : Chk 2 (cf kl kf 0 0 0) (cf kl' kf' 0 0 0))
    (hl : l = p + kl) (hf : f = p + kf) (hl' : l' = p + kl') (hf' : f' = p + kf')
    (ha : (a.1 + a.2) % 3 ≠ 1) (hb : (b.1 + b.2) % 3 ≠ 1) (hc : (c.1 + c.2) % 3 ≠ 1)
    (hla : Far l a) (hlb : Far l b) (hlc : Far l c) (hfa : Far f a) (hfb : Far f b)
    (hfc : Far f c) (hab : Far a b) (hac : Far a c) (hbc : Far b c) :
    Leads (cf l f a b c) (cf l' f' a b c) := by
  subst hl hf hl' hf'
  refine ⟨Equiv.refl _, stepTo_of_chk hp hchk ?_ ?_ ?_ ?_⟩
  · intro j hj
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro j hj
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro j hj
    match j, hj with
    | 2, _ => exact ⟨rfl, rfl, ha⟩
    | 3, _ => exact ⟨rfl, rfl, hb⟩
    | 4, _ => exact ⟨rfl, rfl, hc⟩
  · intro j k hk hjk
    match j, k, hk, hjk with
    | 0, 2, _, _ => exact hla
    | 0, 3, _, _ => exact hlb
    | 0, 4, _, _ => exact hlc
    | 1, 2, _, _ => exact hfa
    | 1, 3, _, _ => exact hfb
    | 1, 4, _, _ => exact hfc
    | 2, 3, _, _ => exact hab
    | 2, 4, _, _ => exact hac
    | 3, 4, _, _ => exact hbc
    | 3, 2, _, _ => exact hab.symm
    | 4, 2, _, _ => exact hac.symm
    | 4, 3, _, _ => exact hbc.symm
    | 2, 2, _, h => exact absurd rfl h
    | 3, 3, _, h => exact absurd rfl h
    | 4, 4, _, h => exact absurd rfl h

/-- A round of the moving group near the beacon `a`; `ρ = swap 0 2` when the leader and the
beacon exchange their colours. -/
theorem leads_three {l f a b c l' f' a' p kl kf ka kl' kf' ka' : Node} (ρ : Equiv.Perm (Fin 5))
    (hρ : ρ = Equiv.refl _ ∨ ρ = Equiv.swap 0 2) (hp : (p.1 + p.2) % 3 = 0)
    (hchk : Chk 3 (cf kl kf ka 0 0) (fun j => cf kl' kf' ka' 0 0 (ρ j)))
    (hl : l = p + kl) (hf : f = p + kf) (ha : a = p + ka)
    (hl' : l' = p + kl') (hf' : f' = p + kf') (ha' : a' = p + ka')
    (hb : (b.1 + b.2) % 3 ≠ 1) (hc : (c.1 + c.2) % 3 ≠ 1)
    (hlb : Far l b) (hlc : Far l c) (hfb : Far f b)
    (hfc : Far f c) (hab : Far a b) (hac : Far a c) (hbc : Far b c) :
    Leads (cf l f a b c) (cf l' f' a' b c) := by
  subst hl hf ha hl' hf' ha'
  refine ⟨ρ, stepTo_of_chk hp hchk ?_ ?_ ?_ ?_⟩
  · intro j hj
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · intro j hj
    rcases hρ with rfl | rfl
    · match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
  · intro j hj
    rcases hρ with rfl | rfl
    · match j, hj with
      | 3, _ => exact ⟨rfl, rfl, hb⟩
      | 4, _ => exact ⟨rfl, rfl, hc⟩
    · match j, hj with
      | 3, _ => exact ⟨rfl, rfl, hb⟩
      | 4, _ => exact ⟨rfl, rfl, hc⟩
  · intro j k hk hjk
    match j, k, hk, hjk with
    | 0, 3, _, _ => exact hlb
    | 0, 4, _, _ => exact hlc
    | 1, 3, _, _ => exact hfb
    | 1, 4, _, _ => exact hfc
    | 2, 3, _, _ => exact hab
    | 2, 4, _, _ => exact hac
    | 3, 4, _, _ => exact hbc
    | 4, 3, _, _ => exact hbc.symm
    | 3, 3, _, h => exact absurd rfl h
    | 4, 4, _, h => exact absurd rfl h

/-! ## The execution -/

/-- The configurations of the execution.  In phase `i` the group meets the three beacons one after
the other: `adjS i` and `adjS' i` are the two rounds of the adjustment at beacon `S`, and
`walkS i n`, `walkS' i n` are the two rounds of the `n`-th double step on the way to the next
beacon. -/
inductive St
  | init0 | init1
  | adj1 (i : ℕ) | adj1' (i : ℕ) | walk1 (i n : ℕ) | walk1' (i n : ℕ)
  | adj2 (i : ℕ) | adj2' (i : ℕ) | walk2 (i n : ℕ) | walk2' (i n : ℕ)
  | adj3 (i : ℕ) | adj3' (i : ℕ) | walk3 (i n : ℕ) | walk3' (i n : ℕ)

/-- The configuration of a state. -/
def cfg : St → Fin 5 → RState
  | .init0 => init0
  | .init1 => cf (-1, 1) (1, 2) (-1, 0) (2, 0) (2, 4)
  | .adj1 i => cf (-3 * i - 2, 1) (-3 * i, 2) (-3 * i - 1, 0) (2, -3 * i) (3 * i + 3, 3 * i + 5)
  | .adj1' i => cf (-3 * i, 0) (-3 * i - 1, 1) (-3 * i - 3, 0) (2, -3 * i) (3 * i + 3, 3 * i + 5)
  | .walk1 i n => cf (-3 * i + n, -1 - n) (-3 * i - 1 + n, -n)
      (2, -3 * i) (3 * i + 3, 3 * i + 5) (-3 * i - 4, 0)
  | .walk1' i n => cf (-3 * i + n + 1, -1 - n) (-3 * i + n, -n)
      (2, -3 * i) (3 * i + 3, 3 * i + 5) (-3 * i - 4, 0)
  | .adj2 i => cf (1, -3 * i - 2) (0, -3 * i - 1)
      (2, -3 * i) (3 * i + 3, 3 * i + 5) (-3 * i - 4, 0)
  | .adj2' i => cf (2, -3 * i + 1) (1, -3 * i - 1)
      (2, -3 * i - 2) (3 * i + 3, 3 * i + 5) (-3 * i - 4, 0)
  | .walk2 i n => cf (3 + n, -3 * i + 2 + 2 * n) (2 + n, -3 * i + 2 * n)
      (3 * i + 3, 3 * i + 5) (-3 * i - 4, 0) (2, -3 * i - 3)
  | .walk2' i n => cf (3 + n, -3 * i + 3 + 2 * n) (2 + n, -3 * i + 1 + 2 * n)
      (3 * i + 3, 3 * i + 5) (-3 * i - 4, 0) (2, -3 * i - 3)
  | .adj3 i => cf (3 * i + 5, 3 * i + 6) (3 * i + 4, 3 * i + 4)
      (3 * i + 3, 3 * i + 5) (-3 * i - 4, 0) (2, -3 * i - 3)
  | .adj3' i => cf (3 * i + 2, 3 * i + 4) (3 * i + 4, 3 * i + 5)
      (3 * i + 5, 3 * i + 7) (-3 * i - 4, 0) (2, -3 * i - 3)
  | .walk3 i n => cf (3 * i + 1 - 2 * n, 3 * i + 4 - n) (3 * i + 3 - 2 * n, 3 * i + 5 - n)
      (-3 * i - 4, 0) (2, -3 * i - 3) (3 * i + 6, 3 * i + 8)
  | .walk3' i n => cf (3 * i - 2 * n, 3 * i + 3 - n) (3 * i + 2 - 2 * n, 3 * i + 4 - n)
      (-3 * i - 4, 0) (2, -3 * i - 3) (3 * i + 6, 3 * i + 8)

/-- The next state. -/
def next : St → St
  | .init0 => .init1
  | .init1 => .adj1 0
  | .adj1 i => .adj1' i
  | .adj1' i => .walk1 i 0
  | .walk1 i n => .walk1' i n
  | .walk1' i n => if n = 3 * i then .adj2 i else .walk1 i (n + 1)
  | .adj2 i => .adj2' i
  | .adj2' i => .walk2 i 0
  | .walk2 i n => .walk2' i n
  | .walk2' i n => if n = 3 * i + 1 then .adj3 i else .walk2 i (n + 1)
  | .adj3 i => .adj3' i
  | .adj3' i => .walk3 i 0
  | .walk3 i n => .walk3' i n
  | .walk3' i n => if n = 3 * i + 2 then .adj1 (i + 1) else .walk3 i (n + 1)

/-- The states that occur: the number of double steps between two beacons is bounded. -/
def Valid : St → Prop
  | .walk1 i n => n ≤ 3 * i
  | .walk1' i n => n ≤ 3 * i
  | .walk2 i n => n ≤ 3 * i + 1
  | .walk2' i n => n ≤ 3 * i + 1
  | .walk3 i n => n ≤ 3 * i + 2
  | .walk3' i n => n ≤ 3 * i + 2
  | _ => True

/-- The next state of a valid state is valid. -/
theorem valid_next (s : St) (h : Valid s) : Valid (next s) := by
  cases s <;> simp only [next] <;> (try split_ifs) <;> simp only [Valid] at h ⊢ <;> omega

/-- The first round (Fig. 26). -/
theorem step_init0 : Leads (cfg .init0) (cfg .init1) := by
  refine ⟨Equiv.refl _, stepTo_of_chk (m := 5) (p := 0) (K := init0)
    (K' := fun j => cfg .init1 j) (by decide) (by decide +kernel) ?_ ?_ ?_ ?_⟩
  · intro j _; simp only [zero_add]; rfl
  · intro j _; simp only [zero_add]; rfl
  · intro j hj; omega
  · intro j k hk; omega

/-- The second round, which ends in phase 0. -/
theorem step_init1 : Leads (cfg .init1) (cfg (.adj1 0)) := by
  refine ⟨Equiv.refl _, stepTo_of_chk (m := 5) (p := 0) (K := cfg .init1)
    (K' := cf (-2, 1) (0, 2) (-1, 0) (2, 0) (3, 5)) (by decide) (by decide +kernel) ?_ ?_ ?_ ?_⟩
  · intro j _; simp only [zero_add]
  · intro j _; simp only [zero_add]; rfl
  · intro j hj; omega
  · intro j k hk; omega

/-- First round of the adjustment at beacon 1: the leader and the beacon exchange their colours. -/
theorem step_adj1 (i : ℕ) : Leads (cfg (.adj1 i)) (cfg (.adj1' i)) := by
  refine leads_three (p := (-3 * i, 0)) (kl := (-2, 1)) (kf := (0, 2)) (ka := (-1, 0))
    (kl' := (0, 0)) (kf' := (-1, 1)) (ka' := (-3, 0)) (Equiv.swap 0 2) (Or.inr rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Second round of the adjustment at beacon 1. -/
theorem step_adj1' (i : ℕ) : Leads (cfg (.adj1' i)) (cfg (.walk1 i 0)) := by
  refine Leads.congr ?_ (cf_rot _ _ (-3 * i - 4, 0) _ _)
  refine leads_three (p := (-3 * i, 0)) (kl := (0, 0)) (kf := (-1, 1)) (ka := (-3, 0))
    (kl' := (0, -1)) (kf' := (-1, 0)) (ka' := (-4, 0)) (Equiv.refl _) (Or.inl rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 1, first round of a double step far from the next beacon. -/
theorem step_walk1 (i n : ℕ) (h : n < 3 * i) : Leads (cfg (.walk1 i n)) (cfg (.walk1' i n)) := by
  refine leads_two (p := (-3 * i + n, -n)) (kl := (0, -1)) (kf := (-1, 0))
    (kl' := (1, -1)) (kf' := (0, 0))
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 1, second round of a double step far from the next beacon. -/
theorem step_walk1' (i n : ℕ) (h : n < 3 * i) :
    Leads (cfg (.walk1' i n)) (cfg (.walk1 i (n + 1))) := by
  refine leads_two (p := (-3 * i + n, -n)) (kl := (1, -1)) (kf := (0, 0))
    (kl' := (1, -2)) (kf' := (0, -1))
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 1, first round of the last double step, where the leader sees the next beacon. -/
theorem step_walk1_near (i n : ℕ) (h : n = 3 * i) :
    Leads (cfg (.walk1 i n)) (cfg (.walk1' i n)) := by
  refine leads_three (p := (-3 * i + n, -n)) (kl := (0, -1)) (kf := (-1, 0)) (ka := (2, 0))
    (kl' := (1, -1)) (kf' := (0, 0)) (ka' := (2, 0)) (Equiv.refl _) (Or.inl rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 1, second round of the last double step, where the leader sees the next beacon. -/
theorem step_walk1'_near (i n : ℕ) (h : n = 3 * i) : Leads (cfg (.walk1' i n)) (cfg (.adj2 i)) := by
  refine leads_three (p := (-3 * i + n, -n)) (kl := (1, -1)) (kf := (0, 0)) (ka := (2, 0))
    (kl' := (1, -2)) (kf' := (0, -1)) (ka' := (2, 0)) (Equiv.refl _) (Or.inl rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- First round of the adjustment at beacon 2: the leader and the beacon exchange their colours. -/
theorem step_adj2 (i : ℕ) : Leads (cfg (.adj2 i)) (cfg (.adj2' i)) := by
  refine leads_three (p := (0, -3 * i)) (kl := (1, -2)) (kf := (0, -1)) (ka := (2, 0))
    (kl' := (2, 1)) (kf' := (1, -1)) (ka' := (2, -2)) (Equiv.swap 0 2) (Or.inr rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Second round of the adjustment at beacon 2. -/
theorem step_adj2' (i : ℕ) : Leads (cfg (.adj2' i)) (cfg (.walk2 i 0)) := by
  refine Leads.congr ?_ (cf_rot _ _ (2, -3 * i - 3) _ _)
  refine leads_three (p := (0, -3 * i)) (kl := (2, 1)) (kf := (1, -1)) (ka := (2, -2))
    (kl' := (3, 2)) (kf' := (2, 0)) (ka' := (2, -3)) (Equiv.refl _) (Or.inl rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 2, first round of a double step far from the next beacon. -/
theorem step_walk2 (i n : ℕ) (h : n < 3 * i + 1) :
    Leads (cfg (.walk2 i n)) (cfg (.walk2' i n)) := by
  refine leads_two (p := (n, -3 * i + 2 * n)) (kl := (3, 2)) (kf := (2, 0))
    (kl' := (3, 3)) (kf' := (2, 1))
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 2, second round of a double step far from the next beacon. -/
theorem step_walk2' (i n : ℕ) (h : n < 3 * i + 1) :
    Leads (cfg (.walk2' i n)) (cfg (.walk2 i (n + 1))) := by
  refine leads_two (p := (n, -3 * i + 2 * n)) (kl := (3, 3)) (kf := (2, 1))
    (kl' := (4, 4)) (kf' := (3, 2))
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 2, first round of the last double step, where the leader sees the next beacon. -/
theorem step_walk2_near (i n : ℕ) (h : n = 3 * i + 1) :
    Leads (cfg (.walk2 i n)) (cfg (.walk2' i n)) := by
  refine leads_three (p := (n, -3 * i + 2 * n)) (kl := (3, 2)) (kf := (2, 0)) (ka := (2, 3))
    (kl' := (3, 3)) (kf' := (2, 1)) (ka' := (2, 3)) (Equiv.refl _) (Or.inl rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 2, second round of the last double step, where the leader sees the next beacon. -/
theorem step_walk2'_near (i n : ℕ) (h : n = 3 * i + 1) :
    Leads (cfg (.walk2' i n)) (cfg (.adj3 i)) := by
  refine leads_three (p := (n, -3 * i + 2 * n)) (kl := (3, 3)) (kf := (2, 1)) (ka := (2, 3))
    (kl' := (4, 4)) (kf' := (3, 2)) (ka' := (2, 3)) (Equiv.refl _) (Or.inl rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- First round of the adjustment at beacon 3: the leader and the beacon exchange their colours. -/
theorem step_adj3 (i : ℕ) : Leads (cfg (.adj3 i)) (cfg (.adj3' i)) := by
  refine leads_three (p := (3 * i, 3 * i)) (kl := (5, 6)) (kf := (4, 4)) (ka := (3, 5))
    (kl' := (2, 4)) (kf' := (4, 5)) (ka' := (5, 7)) (Equiv.swap 0 2) (Or.inr rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add])

/-- Second round of the adjustment at beacon 3. -/
theorem step_adj3' (i : ℕ) : Leads (cfg (.adj3' i)) (cfg (.walk3 i 0)) := by
  refine Leads.congr ?_ (cf_rot _ _ (3 * i + 6, 3 * i + 8) _ _)
  refine leads_three (p := (3 * i, 3 * i)) (kl := (2, 4)) (kf := (4, 5)) (ka := (5, 7))
    (kl' := (1, 4)) (kf' := (3, 5)) (ka' := (6, 8)) (Equiv.refl _) (Or.inl rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 3, first round of a double step far from the next beacon. -/
theorem step_walk3 (i n : ℕ) (h : n < 3 * i + 2) :
    Leads (cfg (.walk3 i n)) (cfg (.walk3' i n)) := by
  refine leads_two (p := (3 * i - 2 * n, 3 * i - n)) (kl := (1, 4)) (kf := (3, 5))
    (kl' := (0, 3)) (kf' := (2, 4))
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 3, second round of a double step far from the next beacon. -/
theorem step_walk3' (i n : ℕ) (h : n < 3 * i + 2) :
    Leads (cfg (.walk3' i n)) (cfg (.walk3 i (n + 1))) := by
  refine leads_two (p := (3 * i - 2 * n, 3 * i - n)) (kl := (0, 3)) (kf := (2, 4))
    (kl' := (-1, 3)) (kf' := (1, 4))
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 3, first round of the last double step, where the leader sees the next beacon. -/
theorem step_walk3_near (i n : ℕ) (h : n = 3 * i + 2) :
    Leads (cfg (.walk3 i n)) (cfg (.walk3' i n)) := by
  refine leads_three (p := (3 * i - 2 * n, 3 * i - n)) (kl := (1, 4)) (kf := (3, 5)) (ka := (0, 2))
    (kl' := (0, 3)) (kf' := (2, 4)) (ka' := (0, 2)) (Equiv.refl _) (Or.inl rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- Side 3, second round of the last double step, where the leader sees the next beacon. -/
theorem step_walk3'_near (i n : ℕ) (h : n = 3 * i + 2) :
    Leads (cfg (.walk3' i n)) (cfg (.adj1 (i + 1))) := by
  have e : cfg (.adj1 (i + 1)) = cf (-3 * i - 5, 1) (-3 * i - 3, 2) (-3 * i - 4, 0)
      (2, -3 * i - 3) (3 * i + 6, 3 * i + 8) := by
    have h1 : ((i + 1 : ℕ) : ℤ) = i + 1 := by push_cast; rfl
    simp only [cfg, h1]
    congr 1 <;> apply Prod.ext <;> (try simp only) <;> omega
  rw [e]
  refine leads_three (p := (3 * i - 2 * n, 3 * i - n)) (kl := (0, 3)) (kf := (2, 4)) (ka := (0, 2))
    (kl' := (-1, 3)) (kf' := (1, 4)) (ka' := (0, 2)) (Equiv.refl _) (Or.inl rfl)
    ?_ (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (apply far_of; simp only; omega)
    | omega
    | (apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

/-- **The rounds of `A⎔₁`** ([Babicky2026Infinite], Theorem 11): each state is followed by the next
one, whatever frames the adversary chooses, and no collision is possible. -/
theorem next_spec (s : St) (h : Valid s) : Leads (cfg s) (cfg (next s)) := by
  cases s with
  | init0 => exact step_init0
  | init1 => exact step_init1
  | adj1 i => exact step_adj1 i
  | adj1' i => exact step_adj1' i
  | walk1 i n =>
    rcases Nat.lt_or_eq_of_le (show n ≤ 3 * i from h) with h | h
    · exact step_walk1 i n h
    · exact step_walk1_near i n h
  | walk1' i n =>
    simp only [next]
    split_ifs with hn
    · exact step_walk1'_near i n hn
    · exact step_walk1' i n (lt_of_le_of_ne h hn)
  | adj2 i => exact step_adj2 i
  | adj2' i => exact step_adj2' i
  | walk2 i n =>
    rcases Nat.lt_or_eq_of_le (show n ≤ 3 * i + 1 from h) with h | h
    · exact step_walk2 i n h
    · exact step_walk2_near i n h
  | walk2' i n =>
    simp only [next]
    split_ifs with hn
    · exact step_walk2'_near i n hn
    · exact step_walk2' i n (lt_of_le_of_ne h hn)
  | adj3 i => exact step_adj3 i
  | adj3' i => exact step_adj3' i
  | walk3 i n =>
    rcases Nat.lt_or_eq_of_le (show n ≤ 3 * i + 2 from h) with h | h
    · exact step_walk3 i n h
    · exact step_walk3_near i n h
  | walk3' i n =>
    simp only [next]
    split_ifs with hn
    · exact step_walk3'_near i n hn
    · exact step_walk3' i n (lt_of_le_of_ne h hn)

/-! ## Every valid state occurs -/

/-- The state occurs in the execution. -/
def Occurs (s : St) : Prop := ∃ t, next^[t] .init0 = s

/-- The state after an occurring state occurs. -/
theorem Occurs.next {s : St} (h : Occurs s) : Occurs (next s) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t + 1, Function.iterate_succ_apply' _ _ _⟩

/-- All double steps of side 1 occur. -/
theorem occurs_walk1 {i : ℕ} (h : Occurs (.adj1 i)) : ∀ n ≤ 3 * i, Occurs (.walk1 i n) := by
  intro n
  induction n with
  | zero => intro _; exact h.next.next
  | succ n ih =>
    intro hn
    have h1 := (ih (by omega)).next.next
    have h2 : n ≠ 3 * i := by omega
    simpa [next, h2] using h1

/-- Side 1 ends at the next beacon. -/
theorem occurs_side1 {i : ℕ} (h : Occurs (.adj1 i)) : Occurs (.adj2 i) := by
  have h1 := (occurs_walk1 h (3 * i) le_rfl).next.next
  simpa [next] using h1

/-- All double steps of side 2 occur. -/
theorem occurs_walk2 {i : ℕ} (h : Occurs (.adj2 i)) : ∀ n ≤ 3 * i + 1, Occurs (.walk2 i n) := by
  intro n
  induction n with
  | zero => intro _; exact h.next.next
  | succ n ih =>
    intro hn
    have h1 := (ih (by omega)).next.next
    have h2 : n ≠ 3 * i + 1 := by omega
    simpa [next, h2] using h1

/-- Side 2 ends at the next beacon. -/
theorem occurs_side2 {i : ℕ} (h : Occurs (.adj2 i)) : Occurs (.adj3 i) := by
  have h1 := (occurs_walk2 h (3 * i + 1) le_rfl).next.next
  simpa [next] using h1

/-- All double steps of side 3 occur. -/
theorem occurs_walk3 {i : ℕ} (h : Occurs (.adj3 i)) : ∀ n ≤ 3 * i + 2, Occurs (.walk3 i n) := by
  intro n
  induction n with
  | zero => intro _; exact h.next.next
  | succ n ih =>
    intro hn
    have h1 := (ih (by omega)).next.next
    have h2 : n ≠ 3 * i + 2 := by omega
    simpa [next, h2] using h1

/-- Side 3 ends at the next beacon. -/
theorem occurs_side3 {i : ℕ} (h : Occurs (.adj3 i)) : Occurs (.adj1 (i + 1)) := by
  have h1 := (occurs_walk3 h (3 * i + 2) le_rfl).next.next
  simpa [next] using h1

/-- Every phase is reached. -/
theorem occurs_adj1 : ∀ i, Occurs (.adj1 i)
  | 0 => ⟨2, rfl⟩
  | i + 1 => occurs_side3 (occurs_side2 (occurs_side1 (occurs_adj1 i)))

/-- Every valid state occurs in the execution. -/
theorem occurs_of_valid (s : St) (h : Valid s) : Occurs s := by
  have h1 := occurs_adj1
  have h2 := fun i => occurs_side1 (h1 i)
  have h3 := fun i => occurs_side2 (h2 i)
  cases s with
  | init0 => exact ⟨0, rfl⟩
  | init1 => exact ⟨1, rfl⟩
  | adj1 i => exact h1 i
  | adj1' i => exact (h1 i).next
  | walk1 i n => exact occurs_walk1 (h1 i) n h
  | walk1' i n => exact (occurs_walk1 (h1 i) n h).next
  | adj2 i => exact h2 i
  | adj2' i => exact (h2 i).next
  | walk2 i n => exact occurs_walk2 (h2 i) n h
  | walk2' i n => exact (occurs_walk2 (h2 i) n h).next
  | adj3 i => exact h3 i
  | adj3' i => exact (h3 i).next
  | walk3 i n => exact occurs_walk3 (h3 i) n h
  | walk3' i n => exact (occurs_walk3 (h3 i) n h).next

/-! ## Every node is visited -/

/-- The leader or the follower of the state `s` is at `v`. -/
theorem visit_of {v : Node} (s : St) (hs : Valid s) (k : Fin 5) (h : (cfg s k).1 = v) :
    ∃ s, Valid s ∧ ∃ k, (cfg s k).1 = v := ⟨s, hs, k, h⟩

/-- **Every node of the hexagonal grid is occupied in some valid state**: the double lines
`x + y ∈ {-3i, -3i-1}`, `2x - y ∈ {3i+3, 3i+4}` and `2y - x ∈ {3i+6, 3i+7}` of phase `i` are walked by
the group, and the few nodes inside are occupied in the first rounds. -/
theorem cover (v : Node) (hv : IsNode .hex v) : ∃ s, Valid s ∧ ∃ k, (cfg s k).1 = v := by
  obtain ⟨x, y⟩ := v
  have hv : (x + y) % 3 ≠ 1 := hv
  by_cases c1 : y ≤ 0 ∧ x ≤ 1
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (-(x + y)) / 3 := ⟨((-(x + y)) / 3).toNat, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -y := ⟨(-y).toNat, by omega⟩
    by_cases r : (x + y) % 3 = 0
    · by_cases e : n ≤ 3 * i
      · exact visit_of (.walk1' i n) e 1 (Prod.ext (show -3 * (i : ℤ) + n = x by omega)
          (show -(n : ℤ) = y by omega))
      · exact visit_of (.walk1' i (3 * i)) le_rfl 0
          (Prod.ext (show -3 * (i : ℤ) + ((3 * i : ℕ) : ℤ) + 1 = x by omega)
            (show -1 - ((3 * i : ℕ) : ℤ) = y by omega))
    · by_cases e : n ≤ 3 * i
      · exact visit_of (.walk1 i n) e 1 (Prod.ext (show -3 * (i : ℤ) - 1 + n = x by omega)
          (show -(n : ℤ) = y by omega))
      · by_cases e' : n = 3 * i + 1
        · exact visit_of (.adj2 i) trivial 1 (Prod.ext (show (0 : ℤ) = x by omega)
            (show -3 * (i : ℤ) - 1 = y by omega))
        · exact visit_of (.adj2 i) trivial 0 (Prod.ext (show (1 : ℤ) = x by omega)
            (show -3 * (i : ℤ) - 2 = y by omega))
  by_cases c2 : 2 ≤ x ∧ y ≤ x + 1
  · by_cases c0 : 2 * x - y < 3
    · exact visit_of .init0 trivial 4 (Prod.ext (show (2 : ℤ) = x by omega)
        (show (3 : ℤ) = y by omega))
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (2 * x - y - 3) / 3 :=
      ⟨((2 * x - y - 3) / 3).toNat, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = x - 2 := ⟨(x - 2).toNat, by omega⟩
    by_cases r : (x + y) % 3 = 0
    · by_cases e : n ≤ 3 * i + 1
      · exact visit_of (.walk2' i n) e 1 (Prod.ext (show 2 + (n : ℤ) = x by omega)
          (show -3 * (i : ℤ) + 1 + 2 * n = y by omega))
      · exact visit_of (.adj3' i) trivial 1 (Prod.ext (show 3 * (i : ℤ) + 4 = x by omega)
          (show 3 * (i : ℤ) + 5 = y by omega))
    · by_cases e : n ≤ 3 * i + 1
      · exact visit_of (.walk2 i n) e 1 (Prod.ext (show 2 + (n : ℤ) = x by omega)
          (show -3 * (i : ℤ) + 2 * n = y by omega))
      · by_cases e' : n = 3 * i + 2
        · exact visit_of (.adj3 i) trivial 1 (Prod.ext (show 3 * (i : ℤ) + 4 = x by omega)
            (show 3 * (i : ℤ) + 4 = y by omega))
        · exact visit_of (.adj3 i) trivial 0 (Prod.ext (show 3 * (i : ℤ) + 5 = x by omega)
            (show 3 * (i : ℤ) + 6 = y by omega))
  by_cases c0 : 2 * y - x < 6
  · have h : (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2) ∨ (x = -1 ∧ y = 1) ∨
        (x = -2 ∧ y = 1) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact visit_of .init0 trivial 1 rfl
    · exact visit_of .init1 trivial 1 rfl
    · exact visit_of .init0 trivial 0 rfl
    · exact visit_of .init1 trivial 0 rfl
    · exact visit_of (.adj1 0) trivial 0 rfl
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (2 * y - x - 6) / 3 :=
    ⟨((2 * y - x - 6) / 3).toNat, by omega⟩
  by_cases r : (x + y) % 3 = 0
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = 3 * i + 4 - y := ⟨(3 * (i : ℤ) + 4 - y).toNat, by omega⟩
    by_cases e : n ≤ 3 * i + 2
    · exact visit_of (.walk3' i n) e 1 (Prod.ext (show 3 * (i : ℤ) + 2 - 2 * n = x by omega)
        (show 3 * (i : ℤ) + 4 - n = y by omega))
    · exact visit_of (.walk3' i (3 * i + 2)) le_rfl 0
        (Prod.ext (show 3 * (i : ℤ) - 2 * ((3 * i + 2 : ℕ) : ℤ) = x by omega)
          (show 3 * (i : ℤ) + 3 - ((3 * i + 2 : ℕ) : ℤ) = y by omega))
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = 3 * i + 5 - y := ⟨(3 * (i : ℤ) + 5 - y).toNat, by omega⟩
    by_cases e : n ≤ 3 * i + 2
    · exact visit_of (.walk3 i n) e 1 (Prod.ext (show 3 * (i : ℤ) + 3 - 2 * n = x by omega)
        (show 3 * (i : ℤ) + 5 - n = y by omega))
    · by_cases e' : n = 3 * i + 3
      · exact visit_of (.adj1 (i + 1)) trivial 1
          (Prod.ext (show -3 * ((i + 1 : ℕ) : ℤ) = x by omega) (show (2 : ℤ) = y by omega))
      · exact visit_of (.adj1 (i + 1)) trivial 0
          (Prod.ext (show -3 * ((i + 1 : ℕ) : ℤ) - 2 = x by omega) (show (1 : ℤ) = y by omega))

/-! ## The row -/

/-- Every state of the execution is valid. -/
theorem valid_iterate (t : ℕ) : Valid (next^[t] .init0) := by
  induction t with
  | zero => trivial
  | succ t ih => rw [Function.iterate_succ_apply']; exact valid_next _ ih

/-- The run under every admissible schedule is the sequence of the states, up to the numbering of the
robots: `A⎔₁` is well-defined. -/
theorem run_eq (σ : ℕ → Fin 5 → IT) (hσ : SchedAdm 2 alg σ) (t : ℕ) :
    ∃ π : Equiv.Perm (Fin 5), run 2 alg σ t = fun i => cfg (next^[t] .init0) (π i) := by
  induction t with
  | zero => exact ⟨Equiv.refl _, rfl⟩
  | succ t ih =>
    obtain ⟨π, hπ⟩ := ih
    obtain ⟨ρ, hρ, -, -⟩ := next_spec _ (valid_iterate t)
    refine ⟨π.trans ρ, ?_⟩
    funext i
    have hf := hσ t i
    rw [hπ] at hf
    show move 2 alg (run 2 alg σ t) i (σ t i) = _
    rw [hπ, Function.iterate_succ_apply']
    exact hρ π i (σ t i) hf

/-- **[Babicky2026Infinite], Theorems 5 and 11**: `A⎔₁` explores the infinite hexagonal grid with
visibility 2. -/
theorem alg_solves : Solves 2 alg := by
  constructor
  · intro σ hσ v hv
    obtain ⟨s, hs, k, hk⟩ := cover v hv
    obtain ⟨t, rfl⟩ := occurs_of_valid s hs
    obtain ⟨π, hπ⟩ := run_eq σ hσ t
    refine ⟨t, π.symm k, ?_⟩
    rw [hπ]
    simpa using hk
  · intro σ hσ t
    obtain ⟨π, hπ⟩ := run_eq σ hσ t
    obtain ⟨ρ, hρ, h1, h2⟩ := next_spec _ (valid_iterate t)
    rw [hπ]
    rintro ⟨i, j, hij, f, f', hf, hf', h⟩
    have hne : π i ≠ π j := fun h => hij (π.injective h)
    rw [hρ π i f hf, hρ π j f' hf'] at h
    rcases h with h | h
    · exact h1 _ _ hne h
    · exact h2 _ _ hne h

/-- **The survey row** ([Babicky2026Infinite], Theorems 5 and 11): five robots with three colours
explore the infinite hexagonal grid under FSYNC with visibility 2. -/
theorem five_robots_three_colours :
    Claims.exploration_luminous.obligation_Babicky2026Infinite_infhex_fsync_visit_phi2_0_at_model :=
  ⟨alg, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨(), trivial⟩, fun _ _ => alg_solves⟩

end MobilityMatters.Survey.ExplorationLuminous.Rows.InfhexFiveRobots
