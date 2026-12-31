module

public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InfhexFsyncVisit
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.List.Sections

@[expose] public section

/-!
# Twelve robots with four colours explore the infinite hexagonal grid with visibility 1

The algorithm `A⎔₃` of [Babicky2026Infinite] (Theorem 7): a moving group of six robots walks along an
outward hexagonal spiral, and six beacons mark its corners.  With visibility 1 every solution needs
ambiguous rules ([Babicky2026Infinite], Lemma 1), so the adversary's frames influence the run: a
leader `L` that sees one `F` only, or one `S` only, moves to one of its two empty neighbours, and the
adversary chooses which.  The proof follows all the outcomes.

| Source | Lean name | Status |
|---|---|---|
| [Babicky2026Infinite] Theorem 7 and its figures (initial configuration, moving group, adjustment), the algorithm `A⎔₃` | `alg` | DEFINED |
| [Babicky2026Infinite] Sect. 5, the two ambiguous rules | `ambiguous_rules` | PROVED |
| [Babicky2026Infinite] Theorem 7, the moving group (a cycle of four rounds) | `seg_cycle`, `seg_half` | PROVED |
| [Babicky2026Infinite] Theorem 7, the adjustment at a beacon | `seg_corner`, `seg_c5` | PROVED |
| [Babicky2026Infinite] Theorem 7, every node is visited | `vis_all` | PROVED |
| [Babicky2026Infinite] Theorem 7 (survey row `obligation_Babicky2026Infinite_infhex_fsync_visit_0`) | `twelve_robots_four_colours` | PROVED |

## Conventions

* The model is `model_infhex_fsync_visit` (engine `Assemble/LuminousInfGrid.lean`), with its reading
  D-hex: the adversary uses the frames that map the neighbours of the robot's node to the neighbours
  of the origin.
* The colours are `0 = F`, `1 = L`, `2 = S`, `3 = B`.  With visibility 1 and no chirality a view is the
  robot's colour with the multiset of its neighbours' colours; `table` lists the rules of the figures
  in this form.
* A view that matches no rule of the paper means "stay and keep the colour"; the paper leaves this
  case implicit (it occurs for the beacons and for some robots `S`).
* The rules `F, {F, B}` (towards `F`) and `B, {F}` (stay, become `L`) of the last figure of the adjustment
  also act in the second round, where a robot `F` is next to the last beacon.  The rule `L, {}` (stay,
  become `B`) is the paper's "additional rule".
* A configuration is described by the set of its states, so the numbering of the robots, which depends
  on the adversary, does not matter.  The corner `o` of lap `i` is at the hexagon centre `pc o i`; the
  six sides are the images of one local picture under the rotations `rotO`.
* The survey records memory and time as finite only; the model does not measure them.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Rows.InfhexTwelveRobots

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousInfGrid
open MobilityMatters.Survey.ExplorationLuminous.InfiniteGridModels

/-! ## The algorithm -/

/-- A robot's state: its node and its colour (`0 = F`, `1 = L`, `2 = S`, `3 = B`). -/
abbrev RState := Node × Fin 4

/-- The rules of the paper: own colour, colours of the neighbours, target, new colour.  The target is
`none` (stay), `some none` (an empty neighbour) or `some (some c)` (a neighbour of colour `c`). -/
def table : List (Fin 4 × List (Fin 4) × Option (Option (Fin 4)) × Fin 4) :=
  [-- the first rounds
   (0, [1, 3], some (some 1), 0), (1, [0, 1], some none, 1), (0, [2, 1], some (some 1), 0),
   (2, [0], some (some 0), 0), (3, [0, 2], some (some 0), 0), (2, [3], some (some 3), 3),
   (0, [0, 3], some (some 0), 0),
   -- the moving group
   (0, [0], some (some 0), 0), (0, [0, 0, 1], some (some 1), 2), (1, [0], some none, 2),
   (2, [2, 0], some none, 2), (0, [2, 0], some (some 2), 1), (1, [2, 2], none, 0),
   (2, [1, 2], none, 1),
   -- the adjustment at a beacon
   (1, [0, 3], some none, 1), (1, [2], some none, 0), (2, [1, 0, 3], some (some 1), 0),
   (0, [0, 1], some (some 1), 3), (2, [1, 3], none, 3), (3, [0, 3], some (some 3), 0),
   (3, [3, 3], some none, 3), (0, [3, 2], some (some 3), 2), (3, [3, 0, 1], none, 1),
   (0, [3], none, 1), (1, [3], none, 0), (2, [0, 0], some none, 3), (3, [0], none, 1),
   (1, [0, 1, 0], none, 0), (0, [2], some (some 2), 0), (1, [], none, 3)]

/-- The first neighbour of the origin whose colour is `t`. -/
def dirTo (t n1 n2 n3 : Option (Fin 4)) : Node :=
  if n1 = t then (1, 1) else if n2 = t then (-1, 0) else if n3 = t then (0, -1) else (0, 0)

/-- The rule on a view of radius 1: own colour and the colours at `(1, 1)`, `(-1, 0)`, `(0, -1)`. -/
def ruleN (a n1 n2 n3 : Option (Fin 4)) : Node × Fin 4 :=
  match table.find? (fun r => decide (some r.1 = a) &&
      r.2.1.isPerm ([n1, n2, n3].filterMap id)) with
  | some (_, _, none, c) => ((0, 0), c)
  | some (_, _, some t, c) => (dirTo t n1 n2 n3, c)
  | none => ((0, 0), a.getD 0)

/-- The transition function `T` of `A⎔₃`. -/
def ruleT (V : Node → Option (Fin 4)) : Node × Fin 4 :=
  ruleN (V (0, 0)) (V (1, 1)) (V (-1, 0)) (V (0, -1))

/-- The initial configuration of the paper, in coordinates centred at the first `L`. -/
def init0 : Fin 12 → RState :=
  ![((0, -1), 0), ((-3, 3), 3), ((-5, -5), 3), ((-3, -1), 2), ((1, -2), 2), ((-2, -1), 0),
    ((0, 0), 1), ((-7, 0), 3), ((1, -1), 3), ((0, 2), 3), ((-1, 0), 1), ((-8, -4), 3)]

/-- The algorithm `A⎔₃`: twelve robots, four colours. -/
@[reducible] def alg : InfGridAlgo .hex where
  robots := 12
  colours := 4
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

/-- **The two ambiguous rules**: a leader that sees one `F` only, or one `S` only, moves to one of its
two empty neighbours, and the frame decides which. -/
theorem ambiguous_rules :
    ruleN (some 1) (some 0) none none = ((-1, 0), 2) ∧
    ruleN (some 1) none none (some 0) = ((1, 1), 2) ∧
    ruleN (some 1) (some 2) none none = ((-1, 0), 0) ∧
    ruleN (some 1) none none (some 2) = ((1, 1), 0) := by decide +kernel

/-! ## Views on the hexagonal grid -/

/-- The nodes at distance at most 1 from the left-facing node `(0, 0)`. -/
def pts : List Node := [(0, 0), (1, 1), (-1, 0), (0, -1)]

/-- The rule depends only on the values of the view on `pts`. -/
theorem ruleT_congr {V V' : Node → Option (Fin 4)} (h : ∀ u ∈ pts, V u = V' u) :
    ruleT V = ruleT V' := by
  unfold ruleT
  rw [h (0, 0) (by decide), h (1, 1) (by decide), h (-1, 0) (by decide), h (0, -1) (by decide)]

/-- The offsets at distance at most 1 from `v`. -/
def ball (v : Node) : List Node :=
  if (v.1 + v.2) % 3 = 0 then pts else [(0, 0), (-1, -1), (1, 0), (0, 1)]

/-- The offsets at distance at most 1 from a node of either type. -/
def offs : List Node := [(0, 0), (1, 1), (-1, 0), (0, -1), (-1, -1), (1, 0), (0, 1)]

/-- `N0` on the hexagonal grid, as a decidable statement. -/
def IsN0 (d : Node) : Prop := d = (1, 1) ∨ d = (-1, 0) ∨ d = (0, -1)

instance (d : Node) : Decidable (IsN0 d) := by unfold IsN0; infer_instance

/-- `IsN0` is the engine's `N0` on the hexagonal grid. -/
theorem isN0_iff (d : Node) : IsN0 d ↔ N0 .hex d := by
  obtain ⟨a, b⟩ := d
  simp [IsN0, N0]

/-- The frame `f` maps the neighbours of a left-facing (`l = true`) or right-facing node to `N0`. -/
def FrameOK (l : Bool) (f : IT) : Prop :=
  if l then IsN0 (act f (1, 1)) ∧ IsN0 (act f (-1, 0)) ∧ IsN0 (act f (0, -1))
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

/-- The inverse of an admissible frame maps `pts` to the offsets at distance at most 1. -/
theorem act_mem_pts : ∀ f : IT, (FrameOK true f → ∀ w ∈ pts, act (inv f) w ∈ pts) ∧
    (FrameOK false f → ∀ w ∈ pts,
      act (inv f) w ∈ ([(0, 0), (-1, -1), (1, 0), (0, 1)] : List Node)) := by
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
  have h : (∀ u ∈ pts, u ∈ offs) ∧
      ∀ u ∈ ([(0, 0), (-1, -1), (1, 0), (0, 1)] : List Node), u ∈ offs := by decide +kernel
  unfold ball at hu
  split_ifs at hu
  · exact h.1 u hu
  · exact h.2 u hu

/-- Every offset of `ball v` is reached by a walk of length at most 1. -/
theorem reach_ball {v u : Node} (hv : (v.1 + v.2) % 3 ≠ 1) (hu : u ∈ ball v) :
    Reach .hex 1 v (v + u) := by
  have one : ∀ d, NbrOff .hex v d → Reach .hex 1 v (v + d) := fun d h1 =>
    .step (w := v + d) (by simpa [Adj] using h1) .here
  have zero : Reach .hex 1 v (v + ((0, 0) : Node)) := by
    have : v + ((0, 0) : Node) = v := add_zero v
    rw [this]; exact .here
  obtain ⟨x, y⟩ := v
  simp only at hv
  unfold ball at hu
  split_ifs at hu with h0 <;> simp only at h0 <;>
    simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hu <;>
    rcases hu with rfl | rfl | rfl | rfl <;>
    first
      | exact zero
      | (apply one; simp [NbrOff, IsNode, triDir]; omega)

/-- No robot hides another one at distance at most 1. -/
theorem not_between {w u : Node} (hu : u ∈ offs) : ¬ Between w u := by
  obtain ⟨a, b⟩ := w
  rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
  rw [abs_le] at h5 h6
  simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Prod.ext_iff] at h0 h1 h2 h3 h4 h5 h6 <;> omega

/-- The view at an offset of `ball v` is `o` as soon as `o` describes the robot on that node. -/
theorem view_eq {C : Fin 12 → RState} (hinj : Function.Injective (fun i => (C i).1)) {v u : Node}
    (hv : (v.1 + v.2) % 3 ≠ 1) (hu : u ∈ ball v) (o : Option (Fin 4))
    (hs : ∀ c, o = some c → ∃ j, C j = (v + u, c)) (hn : o = none → ∀ j, (C j).1 ≠ v + u) :
    view .hex 1 C v u = o := by
  unfold view
  cases o with
  | none =>
    rw [dite_eq_right]
    rintro ⟨j, hj, -⟩
    exact hn rfl j hj
  | some c =>
    obtain ⟨j, hj⟩ := hs c rfl
    have h : ∃ j, (C j).1 = v + u ∧ Reach .hex 1 v (v + u) ∧
        ¬ ∃ j', Between ((C j').1 - v) u :=
      ⟨j, by rw [hj], reach_ball hv hu, fun ⟨_, h⟩ => not_between (ball_sub_offs hu) h⟩
    rw [dite_eq_left h]
    have h1 := (Classical.choose_spec h).1
    have h2 : Classical.choose h = j := hinj (by simp only [h1, hj])
    rw [h2, hj]

/-! ## One round -/

/-- The move of a robot whose rule output is `r`. -/
theorem move_of_out {C : Fin 12 → RState} {i : Fin 12} {f : IT} {r : Node × Fin 4}
    (ho : ruleT (fun u => view .hex 1 C (C i).1 (act (inv f) u)) = r) :
    move 1 alg C i f = ((C i).1 + (if IsN0 r.1 then act (inv f) r.1 else 0), r.2) := by
  have ho' : out 1 alg C i f = r := ho
  unfold move
  rw [ho']
  by_cases h : IsN0 r.1
  · rw [ite_eq_left h, ite_eq_left ((isN0_iff _).1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isN0_iff _).2 h'))]

/-- The colour at `u` in a list of states. -/
def look (K : List RState) (u : Node) : Option (Fin 4) :=
  (K.find? (fun s => decide (s.1 = u))).map Prod.snd

/-- The type of the node `k` in a local picture whose origin is a hexagon centre. -/
def leftL (k : Node) : Bool := decide ((k.1 + k.2) % 3 = 2)

/-- The next state of the robot `s` of the local picture `K` under the frame `f`. -/
def res (K : List RState) (s : RState) (f : IT) : RState :=
  let r := ruleT (fun w => look K (s.1 + act (inv f) w))
  (s.1 + (if IsN0 r.1 then act (inv f) r.1 else 0), r.2)

/-- All isometries. -/
def allIT : List IT := (List.finRange 6).product [false, true]

/-- `allIT` lists every isometry. -/
theorem mem_allIT (f : IT) : f ∈ allIT := by revert f; decide +kernel

/-- The possible next states of the robot `s` of the local picture `K`. -/
def outs (K : List RState) (s : RState) : List RState :=
  ((allIT.filter (fun f => decide (FrameOK (leftL s.1) f))).map (res K s)).dedup

/-- Two robots `s` and `s'` of the picture `K` have no possible collision. -/
def PairOK (K : List RState) (s s' : RState) : Prop :=
  s.1 ≠ s'.1 ∧ ∀ t ∈ outs K s, ∀ t' ∈ outs K s', t.1 ≠ t'.1 ∧ ¬ (t.1 = s'.1 ∧ t'.1 = s.1)

instance (K : List RState) (s s' : RState) : Decidable (PairOK K s s') := by
  unfold PairOK; infer_instance

/-- The combination `F` of outcomes is one of the pictures `Ks'`. -/
def InPics (Ks' : List (List RState)) (F : List RState) : Prop :=
  ∃ K' ∈ Ks', (∀ x ∈ F, x ∈ K') ∧ ∀ x ∈ K', x ∈ F

instance (Ks' : List (List RState)) (F : List RState) : Decidable (InPics Ks' F) := by
  unfold InPics; infer_instance

/-- The local check of one round: no possible collision in the picture `K`, and every combination of
outcomes is one of the pictures `Ks'`. -/
def Good (K : List RState) (Ks' : List (List RState)) : Prop :=
  (∀ s ∈ K, (s.1.1 + s.1.2) % 3 ≠ 0) ∧ (∀ s ∈ K, ∀ s' ∈ K, s ≠ s' → PairOK K s s') ∧
  (∀ s ∈ K, ∀ t ∈ outs K s, t.1 - s.1 ∈ offs) ∧
  ∀ F ∈ (K.map (outs K)).sections, InPics Ks' F

instance (K : List RState) (Ks' : List (List RState)) : Decidable (Good K Ks') := by
  unfold Good; infer_instance

/-- `a` and `b` are at distance at least 2 in the triangular lattice. -/
def Far (a b : Node) : Prop :=
  b.1 - a.1 ≥ 2 ∨ b.1 - a.1 ≤ -2 ∨ b.2 - a.2 ≥ 2 ∨ b.2 - a.2 ≤ -2 ∨
    (b.1 - a.1) - (b.2 - a.2) ≥ 2 ∨ (b.1 - a.1) - (b.2 - a.2) ≤ -2

/-- Far nodes are not joined by an offset of `offs`. -/
theorem Far.ne {a b u : Node} (h : Far a b) (hu : u ∈ offs) : b ≠ a + u := by
  obtain ⟨x, y⟩ := a
  rintro rfl
  simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Far, Prod.mk_add_mk] at h <;> omega

/-- The set of states of `C`: the local picture `K` placed at `p`, and beacons at the nodes `Bc`. -/
def Fits (p : Node) (K : List RState) (Bc : Node → Prop) (C : Fin 12 → RState) : Prop :=
  (∀ s, (∃ j, C j = s) ↔ (∃ k ∈ K, s = (p + k.1, k.2)) ∨ (Bc s.1 ∧ s.2 = 3)) ∧
    Function.Injective (fun j => (C j).1)

/-- A beacon that sees no robot stays. -/
theorem alone_stays : ∀ f : IT,
    ruleT (fun w => if act (inv f) w = (0, 0) then some 3 else none) = ((0, 0), 3) := by
  decide +kernel

section Round

variable {p : Node} {K : List RState} {Ks' : List (List RState)} {Bc : Node → Prop}
  {C : Fin 12 → RState}

/-- The move of a robot of the group. -/
theorem move_group (hp : (p.1 + p.2) % 3 = 1) (hK : ∀ s ∈ K, (s.1.1 + s.1.2) % 3 ≠ 0)
    (hf : ∀ k ∈ K, ∀ b, Bc b → Far (p + k.1) b) (hC : Fits p K Bc C) {i : Fin 12} {k : RState}
    (hk : k ∈ K) (hi : C i = (p + k.1, k.2)) {f : IT} (ha : Adm .hex (C i).1 f) :
    ∃ t ∈ outs K k, move 1 alg C i f = (p + t.1, t.2) := by
  have hk0 := hK k hk
  have hi1 : (C i).1 = p + k.1 := by rw [hi]
  have hv : ((C i).1.1 + (C i).1.2) % 3 ≠ 1 := by
    rw [hi1]; simp only [Prod.fst_add, Prod.snd_add]; omega
  have hfr := frameOK_of_adm hv ha
  have hl : left (C i).1 = leftL k.1 := by
    rw [hi1]; unfold left leftL
    simp only [Prod.fst_add, Prod.snd_add]
    congr 1
    apply propext
    constructor <;> intro h <;> omega
  refine ⟨res K k f, ?_, ?_⟩
  · unfold outs
    rw [List.mem_dedup]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨mem_allIT f, by simpa using hl ▸ hfr⟩)
  · have key := move_of_out (C := C) (i := i) (f := f)
      (r := ruleT (fun w => look K (k.1 + act (inv f) w))) ?_
    · rw [key, hi1]
      simp only [res, add_assoc]
    · apply ruleT_congr
      intro w hw
      have hu := act_mem_ball hfr hw
      refine view_eq hC.2 hv hu _ ?_ ?_
      · intro c hc
        unfold look at hc
        rw [Option.map_eq_some_iff] at hc
        obtain ⟨s, hs, rfl⟩ := hc
        have h1 := List.find?_some hs
        simp only [decide_eq_true_eq] at h1
        refine (hC.1 _).2 (Or.inl ⟨s, List.mem_of_find?_eq_some hs, ?_⟩)
        rw [h1, hi1, add_assoc]
      · intro hnone j hj
        rcases (hC.1 (C j)).1 ⟨j, rfl⟩ with ⟨s, hs, h⟩ | ⟨h, -⟩
        · unfold look at hnone
          rw [Option.map_eq_none_iff, List.find?_eq_none] at hnone
          apply hnone s hs
          rw [h, hi1, add_assoc] at hj
          simpa using hj
        · rw [hj, hi1] at h
          exact (hf k hk _ h).ne (ball_sub_offs hu) rfl

/-- A beacon outside the group stays. -/
theorem move_beacon (hb1 : ∀ b, Bc b → (b.1 + b.2) % 3 ≠ 1)
    (hb2 : ∀ b b', Bc b → Bc b' → b ≠ b' → Far b b')
    (hf : ∀ k ∈ K, ∀ b, Bc b → Far b (p + k.1)) (hC : Fits p K Bc C) {i : Fin 12}
    (hb : Bc (C i).1) (hc : (C i).2 = 3) {f : IT} (ha : Adm .hex (C i).1 f) :
    move 1 alg C i f = C i := by
  have hv := hb1 _ hb
  have hfr := frameOK_of_adm hv ha
  have key := move_of_out (C := C) (i := i) (f := f) (r := ((0, 0), 3)) ?_
  · have h0 : ¬ IsN0 ((0, 0) : Node) := by decide
    rw [key]
    simp only [h0, ite_false, add_zero]
    exact Prod.ext rfl hc.symm
  · rw [← alone_stays f]
    apply ruleT_congr
    intro w hw
    have hu := act_mem_ball hfr hw
    refine view_eq hC.2 hv hu _ ?_ ?_
    · intro c hc'
      split_ifs at hc' with hz
      simp only [Option.some.injEq] at hc'
      have h1 : (C i).1 + ((0, 0) : Node) = (C i).1 := add_zero _
      exact ⟨i, by rw [hz, h1, ← hc', ← hc]⟩
    · intro hnone j hj
      split_ifs at hnone with hz
      have hsub := ball_sub_offs hu
      rcases (hC.1 (C j)).1 ⟨j, rfl⟩ with ⟨s, hs, h⟩ | ⟨h, -⟩
      · have h1 : (C j).1 = p + s.1 := by rw [h]
        exact (hf s hs _ hb).ne hsub (h1.symm.trans hj)
      · by_cases hij : (C i).1 = (C j).1
        · rw [← hij] at hj
          exact hz (left_eq_add.1 hj)
        · exact (hb2 _ _ hb h hij).ne hsub hj

/-- `Far` is symmetric. -/
theorem Far.symm {a b : Node} (h : Far a b) : Far b a := by
  unfold Far at h ⊢; omega

/-- **One round from a local check**: the group placed at `p` is checked at concrete nodes, and the
other robots are beacons that are far from all robots.  No configuration that can follow has a
collision, whatever frames the adversary uses. -/
theorem round_base (hp : (p.1 + p.2) % 3 = 1) (hg : Good K Ks')
    (hb1 : ∀ b, Bc b → (b.1 + b.2) % 3 ≠ 1)
    (hb2 : ∀ b b', Bc b → Bc b' → b ≠ b' → Far b b')
    (hf : ∀ k ∈ K, ∀ b, Bc b → Far (p + k.1) b) (hC : Fits p K Bc C) :
    ¬ Dangerous 1 alg C ∧ ∀ φ : Fin 12 → IT, (∀ i, Adm .hex (C i).1 (φ i)) →
      ∃ K' ∈ Ks', Fits p K' Bc (fun i => move 1 alg C i (φ i)) := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have hgrp : ∀ {i : Fin 12} {k : RState}, k ∈ K → C i = (p + k.1, k.2) → ∀ {f : IT},
      Adm .hex (C i).1 f → ∃ t ∈ outs K k, move 1 alg C i f = (p + t.1, t.2) :=
    fun hk hi _ ha => move_group hp g1 hf hC hk hi ha
  have hbea : ∀ {i : Fin 12}, Bc (C i).1 → (C i).2 = 3 → ∀ {f : IT}, Adm .hex (C i).1 f →
      move 1 alg C i f = C i :=
    fun hb hc _ ha => move_beacon hb1 hb2 (fun k hk b h => (hf k hk b h).symm) hC hb hc ha
  have hrole : ∀ i, (∃ k ∈ K, C i = (p + k.1, k.2)) ∨ (Bc (C i).1 ∧ (C i).2 = 3) :=
    fun i => (hC.1 (C i)).1 ⟨i, rfl⟩
  have hsafe : ¬ Dangerous 1 alg C := by
    rintro ⟨i, j, hij, f, f', ha, ha', h⟩
    have hne : (C i).1 ≠ (C j).1 := fun h => hij (hC.2 h)
    have mixed : ∀ {i j : Fin 12} {f : IT}, (C i).1 ≠ (C j).1 → (∃ k ∈ K, C i = (p + k.1, k.2)) →
        Bc (C j).1 → Adm .hex (C i).1 f → (move 1 alg C i f).1 ≠ (C j).1 := by
      rintro i j f hne ⟨k, hk, hi⟩ hb ha h
      obtain ⟨t, ht, hm⟩ := hgrp hk hi ha
      refine (hf k hk _ hb).ne (g3 k hk t ht) ?_
      rw [← h, hm]
      simp only
      abel
    rcases hrole i with ⟨k, hk, hi⟩ | ⟨hb, hc⟩
    · rcases hrole j with ⟨k', hk', hj⟩ | ⟨hb', hc'⟩
      · obtain ⟨t, ht, hm⟩ := hgrp hk hi ha
        obtain ⟨t', ht', hm'⟩ := hgrp hk' hj ha'
        have hkk : k ≠ k' := by
          rintro rfl
          exact hne (by rw [hi, hj])
        have h2 := (g2 k hk k' hk' hkk).2 t ht t' ht'
        rw [hm, hm', hi, hj] at h
        rcases h with h | ⟨h, h'⟩
        · exact h2.1 (add_left_cancel h)
        · exact h2.2 ⟨add_left_cancel h, add_left_cancel h'⟩
      · rw [hbea hb' hc' ha'] at h
        rcases h with h | ⟨h, h'⟩
        · exact mixed hne ⟨k, hk, hi⟩ hb' ha h
        · exact hne h'.symm
    · rw [hbea hb hc ha] at h
      rcases h with h | ⟨h, h'⟩
      · rcases hrole j with hj | ⟨hb', hc'⟩
        · exact mixed hne.symm hj hb ha' h.symm
        · rw [hbea hb' hc' ha'] at h
          exact hne h
      · exact hne h
  refine ⟨hsafe, fun φ hφ => ?_⟩
  have hch : ∀ k : RState, ∃ t : RState, k ∈ K → t ∈ outs K k ∧
      ∀ i, C i = (p + k.1, k.2) → move 1 alg C i (φ i) = (p + t.1, t.2) := by
    intro k
    by_cases hk : k ∈ K
    · obtain ⟨i, hi⟩ := (hC.1 (p + k.1, k.2)).2 (Or.inl ⟨k, hk, rfl⟩)
      obtain ⟨t, ht, hm⟩ := hgrp hk hi (hφ i)
      refine ⟨t, fun _ => ⟨ht, fun j hj => ?_⟩⟩
      have : j = i := hC.2 (by simp only [hi, hj])
      rw [this, hm]
    · exact ⟨k, fun h => absurd h hk⟩
  choose g hgo using hch
  obtain ⟨K', hK', hs1, hs2⟩ := g4 (K.map g) (by
    rw [List.mem_sections, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    exact fun k hk => (hgo k hk).1)
  refine ⟨K', hK', ?_, ?_⟩
  · intro s
    constructor
    · rintro ⟨j, rfl⟩
      rcases hrole j with ⟨k, hk, hj⟩ | ⟨hb, hc⟩
      · exact Or.inl ⟨g k, hs1 _ (List.mem_map_of_mem hk), (hgo k hk).2 j hj⟩
      · right
        simp only
        rw [hbea hb hc (hφ j)]
        exact ⟨hb, hc⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨hb, hc⟩)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (hs2 x hx)
        obtain ⟨i, hi⟩ := (hC.1 (p + k.1, k.2)).2 (Or.inl ⟨k, hk, rfl⟩)
        exact ⟨i, (hgo k hk).2 i hi⟩
      · obtain ⟨i, hi⟩ := (hC.1 s).2 (Or.inr ⟨hb, hc⟩)
        refine ⟨i, ?_⟩
        simp only
        rw [hbea (hi ▸ hb) (hi ▸ hc) (hφ i), hi]
  · intro i j h
    by_contra hij
    exact hsafe ⟨i, j, hij, φ i, φ j, hφ i, hφ j, Or.inl h⟩

end Round

/-! ## Rounds of the run -/

/-- In round `t` the configuration satisfies `P` under every admissible schedule, and no earlier
configuration is dangerous. -/
def Occ (t : ℕ) (P : (Fin 12 → RState) → Prop) : Prop :=
  ∀ σ, SchedAdm 1 alg σ → P (run 1 alg σ t) ∧ ∀ t' < t, ¬ Dangerous 1 alg (run 1 alg σ t')

/-- One of the local pictures `Ks`, placed at `p`, with beacons at the nodes `Bc`. -/
def Pic (p : Node) (Ks : List (List RState)) (Bc : Node → Prop) (C : Fin 12 → RState) : Prop :=
  ∃ K ∈ Ks, Fits p K Bc C

/-- From `P` the run always reaches `Q` later. -/
def Seg (P Q : (Fin 12 → RState) → Prop) : Prop := ∀ t, Occ t P → ∃ t', t < t' ∧ Occ t' Q

/-- `Seg` is transitive. -/
theorem Seg.trans {P Q R : (Fin 12 → RState) → Prop} (h : Seg P Q) (h' : Seg Q R) : Seg P R := by
  intro t ht
  obtain ⟨t1, h1, h2⟩ := h t ht
  obtain ⟨t2, h3, h4⟩ := h' t1 h2
  exact ⟨t2, h1.trans h3, h4⟩

/-- A description of a configuration may be replaced by a weaker one. -/
theorem Occ.mono {t : ℕ} {P Q : (Fin 12 → RState) → Prop} (h : Occ t P) (hPQ : ∀ C, P C → Q C) :
    Occ t Q := fun σ hσ => ⟨hPQ _ (h σ hσ).1, (h σ hσ).2⟩

/-- The target of `Seg` may be replaced by a weaker description. -/
theorem Seg.mono {P Q R : (Fin 12 → RState) → Prop} (h : Seg P Q) (hQR : ∀ C, Q C → R C) :
    Seg P R := by
  intro t ht
  obtain ⟨t1, h1, h2⟩ := h t ht
  exact ⟨t1, h1, h2.mono hQR⟩

/-- One round of the run, from `round_base`. -/
theorem seg_round {p : Node} {Ks Ks' : List (List RState)} {Bc : Node → Prop}
    (hp : (p.1 + p.2) % 3 = 1) (hg : ∀ K ∈ Ks, Good K Ks')
    (hb1 : ∀ b, Bc b → (b.1 + b.2) % 3 ≠ 1)
    (hb2 : ∀ b b', Bc b → Bc b' → b ≠ b' → Far b b')
    (hf : ∀ K ∈ Ks, ∀ k ∈ K, ∀ b, Bc b → Far (p + k.1) b) :
    Seg (Pic p Ks Bc) (Pic p Ks' Bc) := by
  intro t ht
  refine ⟨t + 1, Nat.lt_succ_self t, fun σ hσ => ?_⟩
  obtain ⟨⟨K, hK, hC⟩, hs⟩ := ht σ hσ
  obtain ⟨h1, h2⟩ := round_base hp (hg K hK) hb1 hb2 (hf K hK) hC
  refine ⟨h2 (σ t) (hσ t), fun t' ht' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | rfl
  · exact hs t' h
  · exact h1

/-! ## Moving the origin and the beacons of a picture -/

/-- The picture `K` translated by `d`. -/
def shift (d : Node) (K : List RState) : List RState := K.map (fun s => (d + s.1, s.2))

/-- Translating the picture and moving the origin back describe the same configuration. -/
theorem fits_shift {p p' d : Node} {K : List RState} {Bc : Node → Prop} {C : Fin 12 → RState}
    (hp : p' = p + d) (h : Fits p (shift d K) Bc C) : Fits p' K Bc C := by
  subst hp
  refine ⟨fun s => (h.1 s).trans (or_congr_left ?_), h.2⟩
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact ⟨x, hx, by simp only [add_assoc]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, List.mem_map_of_mem hx, by simp only [add_assoc]⟩

/-- Beacons of the picture may be counted among the beacons `Bc`, and conversely. -/
theorem fits_beacons {p : Node} {K : List RState} {bs : List Node} {Bc Bc' : Node → Prop}
    {C : Fin 12 → RState} (hB : ∀ x, Bc' x ↔ Bc x ∨ ∃ b ∈ bs, x = p + b) :
    Fits p (K ++ bs.map (fun b => (b, 3))) Bc C ↔ Fits p K Bc' C := by
  refine and_congr_left fun _ => forall_congr' fun s => iff_congr Iff.rfl ?_
  rw [hB]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨h, h'⟩)
    · rcases List.mem_append.1 hk with hk | hk
      · exact Or.inl ⟨k, hk, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hk
        exact Or.inr ⟨Or.inr ⟨b, hb, rfl⟩, rfl⟩
    · exact Or.inr ⟨Or.inl h, h'⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨h | ⟨b, hb, h⟩, h'⟩)
    · exact Or.inl ⟨k, List.mem_append_left _ hk, rfl⟩
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inl ⟨(b, 3), List.mem_append_right _ (List.mem_map_of_mem hb), Prod.ext h h'⟩

/-! ## The six sides -/

/-- The six corners of the spiral. -/
inductive Side
  | s0 | s1 | s2 | s3 | s4 | s5
  deriving DecidableEq

/-- The rotation of the local picture at each corner. -/
def rotO : Side → Node → Node
  | .s0, q => (q.1, q.2)
  | .s1, q => (q.1 - q.2, q.1)
  | .s2, q => (-q.2, q.1 - q.2)
  | .s3, q => (-q.1, -q.2)
  | .s4, q => (q.2 - q.1, -q.1)
  | .s5, q => (q.2, q.2 - q.1)

/-- The rotated picture. -/
def rl (o : Side) (K : List RState) : List RState := K.map (fun s => (rotO o s.1, s.2))

/-- The hexagon centre of corner `o` in lap `i`. -/
def pc : Side → ℤ → Node
  | .s0, i => (2 * i, 1 + i)
  | .s1, i => (-2 + i, 3 + 2 * i)
  | .s2, i => (-6 - i, 1 + i)
  | .s3, i => (-8 - 2 * i, -3 - i)
  | .s4, i => (-6 - i, -5 - 2 * i)
  | .s5, i => (i, -2 - i)

/-- The beacon of corner `o` in lap `i`. -/
def be : Side → ℤ → Node
  | .s0, i => (2 * i, 2 + i)
  | .s1, i => (-3 + i, 3 + 2 * i)
  | .s2, i => (-7 - i, i)
  | .s3, i => (-8 - 2 * i, -4 - i)
  | .s4, i => (-5 - i, -5 - 2 * i)
  | .s5, i => (1 + i, -1 - i)

/-- The hexagon centre `m` cycles before corner `o` of lap `i`. -/
def pw : Side → ℤ → ℤ → Node
  | .s0, i, m => (2 * i - m, 1 + i - 2 * m)
  | .s1, i, m => (-2 + i + m, 3 + 2 * i - m)
  | .s2, i, m => (-6 - i + 2 * m, 1 + i + m)
  | .s3, i, m => (-8 - 2 * i + m, -3 - i + 2 * m)
  | .s4, i, m => (-6 - i - m, -5 - 2 * i + m)
  | .s5, i, m => (i - 2 * m, -2 - i - m)

/-- The number of cycles on the way to corner `o` in lap `i`. -/
def len : Side → ℤ → ℤ
  | .s0, i => i
  | .s5, i => i + 2
  | _, i => i + 1

/-- The next corner. -/
def nx : Side → Side
  | .s0 => .s1 | .s1 => .s2 | .s2 => .s3 | .s3 => .s4 | .s4 => .s5 | .s5 => .s0

/-- The lap of the next corner. -/
def ni : Side → ℤ → ℤ
  | .s5, i => i + 1
  | _, i => i

/-- The number of a corner. -/
def ord : Side → ℕ
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3 | .s4 => 4 | .s5 => 5

/-- The lap of beacon `j` while the group walks to corner `o` in lap `i`. -/
def lap (o j : Side) (i : ℤ) : ℤ := if ord j < ord o then i + 1 else i

/-- The six beacons while the group walks to corner `o` in lap `i`. -/
def BW (o : Side) (i : ℤ) (b : Node) : Prop := ∃ j, b = be j (lap o j i)

/-- The five other beacons while the group is at corner `o` in lap `i`. -/
def BC (o : Side) (i : ℤ) (b : Node) : Prop := ∃ j, j ≠ o ∧ b = be j (lap o j i)

/-- A beacon is in the current lap or in the next one. -/
theorem lap_mem (o j : Side) (i : ℤ) : i ≤ lap o j i ∧ lap o j i ≤ i + 1 := by
  unfold lap; split_ifs <;> omega

/-- Every beacon is on a node. -/
theorem be_node (j : Side) (x : ℤ) : ((be j x).1 + (be j x).2) % 3 ≠ 1 := by
  cases j <;> simp only [be] <;> omega

/-- The beacons are far from each other. -/
theorem be_far {j j' : Side} (h : j ≠ j') {i x y : ℤ} (hi : 0 ≤ i) (hx : i ≤ x ∧ x ≤ i + 1)
    (hy : i ≤ y ∧ y ≤ i + 1) : Far (be j x) (be j' y) := by
  cases j <;> cases j' <;> first | exact absurd rfl h | (simp only [Far, be]; omega)

/-- The five other beacons are among the six beacons. -/
theorem BC.bw {o : Side} {i : ℤ} {b : Node} (h : BC o i b) : BW o i b := by
  obtain ⟨j, -, h⟩ := h; exact ⟨j, h⟩

/-- Every beacon of `BW` is on a node. -/
theorem bw_node {o : Side} {i : ℤ} : ∀ b, BW o i b → (b.1 + b.2) % 3 ≠ 1 := by
  rintro _ ⟨j, rfl⟩; exact be_node _ _

/-- The beacons of `BW` are far from each other. -/
theorem bw_far {o : Side} {i : ℤ} (hi : 0 ≤ i) :
    ∀ b b', BW o i b → BW o i b' → b ≠ b' → Far b b' := by
  rintro _ _ ⟨j, rfl⟩ ⟨j', rfl⟩ h
  exact be_far (fun e => h (by rw [e])) hi (lap_mem o j i) (lap_mem o j' i)

/-! ## The local pictures -/

/-- The moving group in the shape H. -/
def kH : List RState :=
  [((0, -2), 0), ((-1, 0), 1), ((-2, -2), 0), ((0, -1), 0), ((-1, -1), 0), ((1, 0), 1)]

/-- The moving group one round later: the leaders have chosen a side. -/
def w1 : List (List RState) :=
  [[((-1, 0), 2), ((0, -1), 0), ((-1, -1), 0), ((1, 0), 2), ((2, 0), 2), ((0, 1), 2)],
   [((-1, 0), 2), ((0, -1), 0), ((-1, -1), 0), ((1, 0), 2), ((2, 0), 2), ((-2, 0), 2)],
   [((-1, 0), 2), ((0, -1), 0), ((-1, -1), 0), ((1, 0), 2), ((1, 1), 2), ((0, 1), 2)],
   [((-1, 0), 2), ((0, -1), 0), ((-1, -1), 0), ((1, 0), 2), ((1, 1), 2), ((-2, 0), 2)]]

/-- The moving group two rounds after the shape H. -/
def k2 : List RState :=
  [((-2, 0), 2), ((-1, 0), 1), ((1, 1), 2), ((2, 0), 2), ((0, 1), 2), ((1, 0), 1)]

/-- The moving group three rounds after the shape H. -/
def k3 : List RState :=
  [((-2, 0), 2), ((-1, 0), 0), ((1, 1), 1), ((2, 0), 2), ((0, 1), 1), ((1, 0), 0)]

/-- The group and the beacon in the first round of an adjustment. -/
def c0 : List RState := kH ++ [((0, 1), 3)]

/-- The pictures of the second round of an adjustment. -/
def c1 : List (List RState) :=
  [[((-2, 0), 1), ((-1, -1), 0), ((-1, 0), 2), ((0, -1), 0), ((0, 1), 3), ((1, 0), 2), ((2, 0), 2)],
   [((-2, 0), 1), ((-1, -1), 0), ((-1, 0), 2), ((0, -1), 0), ((0, 1), 3), ((1, 0), 2), ((1, 1), 2)]]

/-- The pictures of the third round of an adjustment. -/
def c2 : List (List RState) :=
  [[((-3, -1), 0), ((-2, 0), 0), ((-1, 0), 1), ((0, 1), 3), ((1, 0), 1), ((1, 1), 2), ((2, 0), 2)],
   [((-2, 0), 0), ((-2, 1), 0), ((-1, 0), 1), ((0, 1), 3), ((1, 0), 1), ((1, 1), 2), ((2, 0), 2)]]

/-- The picture of the fourth round of an adjustment. -/
def c3 : List RState :=
  [((-2, 0), 0), ((-1, -1), 1), ((-1, 0), 3), ((0, 1), 3), ((1, 0), 0), ((1, 1), 3), ((2, 0), 2)]

/-- The picture of the fifth round of an adjustment. -/
def c4 : List RState :=
  [((-2, 0), 1), ((-1, -1), 0), ((-1, 0), 1), ((0, 1), 0), ((0, 2), 3), ((1, 0), 0), ((1, 1), 2)]

/-- The shape H of the next side, before its first cycle, with the new beacon. -/
def c5 (o : Side) : List RState :=
  shift (rotO o (-1, 1)) (rl (nx o) kH) ++ [rotO o (2, 2)].map (fun b => (b, 3))

/-- The pictures of the round after the shape H with the new beacon, which has become `L`. -/
def c6 : List (List RState) :=
  [[((-3, -1), 2), ((-2, 0), 2), ((-1, 0), 0), ((0, 1), 0), ((0, 2), 2), ((1, 3), 2), ((2, 2), 1)],
   [((-3, -1), 2), ((-2, 0), 2), ((-1, 0), 0), ((-1, 2), 2), ((0, 1), 0), ((0, 2), 2), ((2, 2), 1)],
   [((-2, 0), 2), ((-2, 1), 2), ((-1, 0), 0), ((-1, 2), 2), ((0, 1), 0), ((0, 2), 2), ((2, 2), 1)],
   [((-2, 0), 2), ((-2, 1), 2), ((-1, 0), 0), ((0, 1), 0), ((0, 2), 2), ((1, 3), 2), ((2, 2), 1)]]

/-- The second round of the first cycle of the next side, with the new beacon. -/
def c7 (o : Side) : List RState :=
  shift (rotO o (-1, 1)) (rl (nx o) k2) ++ [rotO o (2, 2)].map (fun b => (b, 3))

/-! ### The kernel checks -/

/-- Kernel check of round 1 at a corner. -/
theorem good_c0 (o : Side) : ∀ K ∈ [rl o c0], Good K (c1.map (rl o)) := by
  cases o <;> decide +kernel
/-- Kernel check of round 2 at a corner. -/
theorem good_c1 (o : Side) : ∀ K ∈ c1.map (rl o), Good K (c2.map (rl o)) := by
  cases o <;> decide +kernel
/-- Kernel check of round 3 at a corner. -/
theorem good_c2 (o : Side) : ∀ K ∈ c2.map (rl o), Good K [rl o c3] := by
  cases o <;> decide +kernel
/-- Kernel check of round 4 at a corner. -/
theorem good_c3 (o : Side) : ∀ K ∈ [rl o c3], Good K [rl o c4] := by
  cases o <;> decide +kernel
/-- Kernel check of round 5 at a corner. -/
theorem good_c4 (o : Side) : ∀ K ∈ [rl o c4], Good K [c5 o] := by
  cases o <;> decide +kernel
/-- Kernel check of round 6 at a corner. -/
theorem good_c5 (o : Side) : ∀ K ∈ [c5 o], Good K (c6.map (rl o)) := by
  cases o <;> decide +kernel
/-- Kernel check of round 7 at a corner. -/
theorem good_c6 (o : Side) : ∀ K ∈ c6.map (rl o), Good K [c7 o] := by
  cases o <;> decide +kernel
/-- Kernel check of round 1 of a cycle. -/
theorem good_w0 (o : Side) : ∀ K ∈ [rl o kH], Good K (w1.map (rl o)) := by
  cases o <;> decide +kernel
/-- Kernel check of round 2 of a cycle. -/
theorem good_w1 (o : Side) : ∀ K ∈ w1.map (rl o), Good K [rl o k2] := by
  cases o <;> decide +kernel
/-- Kernel check of round 3 of a cycle. -/
theorem good_w2 (o : Side) : ∀ K ∈ [rl o k2], Good K [rl o k3] := by
  cases o <;> decide +kernel
/-- Kernel check of round 4 of a cycle. -/
theorem good_w3 (o : Side) : ∀ K ∈ [rl o k3], Good K [shift (rotO o (1, 2)) (rl o kH)] := by
  cases o <;> decide +kernel

/-! ### The other beacons are far -/

/-- The nodes of the group in the first two rounds of an adjustment. -/
def supA : List Node :=
  [(0, -2), (-1, 0), (-2, -2), (0, -1), (-1, -1), (1, 0), (0, 1), (-2, 0), (2, 0), (1, 1)]

/-- The nodes of the group in the later rounds of an adjustment. -/
def supB : List Node :=
  [(-3, -1), (-2, 0), (-1, 0), (0, 1), (1, 0), (1, 1), (2, 0), (-2, 1), (-1, -1), (0, 2), (2, 2),
    (1, 3), (-1, 2)]

/-- The nodes of the moving group in the first two rounds of a cycle. -/
def supC : List Node :=
  [(0, -2), (-1, 0), (-2, -2), (0, -1), (-1, -1), (1, 0), (0, 1), (-2, 0), (2, 0), (1, 1)]

/-- The nodes of the moving group in the last two rounds of a cycle. -/
def supD : List Node := [(-2, 0), (-1, 0), (1, 1), (2, 0), (0, 1), (1, 0)]

/-- The other beacons are far in the first two rounds of an adjustment. -/
theorem far_A {o : Side} {i : ℤ} (hi : 0 ≤ i) (h0 : o = .s0 → 1 ≤ i) :
    ∀ k ∈ supA, ∀ b, BC o i b → Far (pc o i + rotO o k) b := by
  rintro k hk _ ⟨j, hj, rfl⟩
  revert k
  simp only [supA, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> cases j <;>
    first
      | exact absurd rfl hj
      | (simp only [lap, ord, Nat.reduceLT, reduceIte, pc, be, rotO, Far, Prod.mk_add_mk]; omega)
      | (have h1 := h0 rfl; simp only [lap, ord, Nat.reduceLT, reduceIte, pc, be, rotO, Far, Prod.mk_add_mk]; omega)

/-- The other beacons are far in the later rounds of an adjustment. -/
theorem far_B {o : Side} {i : ℤ} (hi : 0 ≤ i) :
    ∀ k ∈ supB, ∀ b, BC o i b → Far (pc o i + rotO o k) b := by
  rintro k hk _ ⟨j, hj, rfl⟩
  revert k
  simp only [supB, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> cases j <;>
    first
      | exact absurd rfl hj
      | (simp only [lap, ord, Nat.reduceLT, reduceIte, pc, be, rotO, Far, Prod.mk_add_mk]; omega)

private theorem far_C0 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m < len o i) :
    ∀ k ∈ supC, Far (pw o i m + rotO o k) (be .s0 (lap o .s0 i)) := by
  simp only [supC, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_C1 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m < len o i) :
    ∀ k ∈ supC, Far (pw o i m + rotO o k) (be .s1 (lap o .s1 i)) := by
  simp only [supC, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_C2 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m < len o i) :
    ∀ k ∈ supC, Far (pw o i m + rotO o k) (be .s2 (lap o .s2 i)) := by
  simp only [supC, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_C3 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m < len o i) :
    ∀ k ∈ supC, Far (pw o i m + rotO o k) (be .s3 (lap o .s3 i)) := by
  simp only [supC, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_C4 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m < len o i) :
    ∀ k ∈ supC, Far (pw o i m + rotO o k) (be .s4 (lap o .s4 i)) := by
  simp only [supC, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_C5 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m < len o i) :
    ∀ k ∈ supC, Far (pw o i m + rotO o k) (be .s5 (lap o .s5 i)) := by
  simp only [supC, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

/-- The beacons are far in the first two rounds of a cycle that is not the first of its side. -/
theorem far_C {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m < len o i) :
    ∀ k ∈ supC, ∀ b, BW o i b → Far (pw o i m + rotO o k) b := by
  rintro k hk _ ⟨j, rfl⟩
  cases j
  · exact far_C0 hi h1 h2 k hk
  · exact far_C1 hi h1 h2 k hk
  · exact far_C2 hi h1 h2 k hk
  · exact far_C3 hi h1 h2 k hk
  · exact far_C4 hi h1 h2 k hk
  · exact far_C5 hi h1 h2 k hk

private theorem far_D0 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m ≤ len o i) :
    ∀ k ∈ supD, Far (pw o i m + rotO o k) (be .s0 (lap o .s0 i)) := by
  simp only [supD, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_D1 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m ≤ len o i) :
    ∀ k ∈ supD, Far (pw o i m + rotO o k) (be .s1 (lap o .s1 i)) := by
  simp only [supD, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_D2 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m ≤ len o i) :
    ∀ k ∈ supD, Far (pw o i m + rotO o k) (be .s2 (lap o .s2 i)) := by
  simp only [supD, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_D3 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m ≤ len o i) :
    ∀ k ∈ supD, Far (pw o i m + rotO o k) (be .s3 (lap o .s3 i)) := by
  simp only [supD, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_D4 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m ≤ len o i) :
    ∀ k ∈ supD, Far (pw o i m + rotO o k) (be .s4 (lap o .s4 i)) := by
  simp only [supD, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

private theorem far_D5 {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m ≤ len o i) :
    ∀ k ∈ supD, Far (pw o i m + rotO o k) (be .s5 (lap o .s5 i)) := by
  simp only [supD, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases o <;> simp only [len] at h2 <;>
    simp only [lap, ord, Nat.reduceLT, reduceIte, pw, be, rotO, Far, Prod.mk_add_mk] <;> omega

/-- The beacons are far in the last two rounds of a cycle. -/
theorem far_D {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m ≤ len o i) :
    ∀ k ∈ supD, ∀ b, BW o i b → Far (pw o i m + rotO o k) b := by
  rintro k hk _ ⟨j, rfl⟩
  cases j
  · exact far_D0 hi h1 h2 k hk
  · exact far_D1 hi h1 h2 k hk
  · exact far_D2 hi h1 h2 k hk
  · exact far_D3 hi h1 h2 k hk
  · exact far_D4 hi h1 h2 k hk
  · exact far_D5 hi h1 h2 k hk

/-- Every corner is a hexagon centre. -/
theorem pc_node (o : Side) (i : ℤ) : ((pc o i).1 + (pc o i).2) % 3 = 1 := by
  cases o <;> simp only [pc] <;> omega

/-- The origin of every picture on a side is a hexagon centre. -/
theorem pw_node (o : Side) (i m : ℤ) : ((pw o i m).1 + (pw o i m).2) % 3 = 1 := by
  cases o <;> simp only [pw] <;> omega

/-! ## The adjustment and the cycle -/

/-- One round at a corner. -/
theorem seg_c {o : Side} {i : ℤ} (hi : 0 ≤ i) {Ks Ks' : List (List RState)} {sup : List Node}
    (hg : ∀ K ∈ Ks, Good K Ks') (hs : ∀ K ∈ Ks, ∀ k ∈ K, k.1 ∈ sup.map (rotO o))
    (hf : ∀ k ∈ sup, ∀ b, BC o i b → Far (pc o i + rotO o k) b) :
    Seg (Pic (pc o i) Ks (BC o i)) (Pic (pc o i) Ks' (BC o i)) := by
  refine seg_round (pc_node o i) hg (fun b h => bw_node b h.bw)
    (fun b b' h h' => bw_far hi b b' h.bw h'.bw) fun K hK k hk b hb => ?_
  obtain ⟨q, hq, h⟩ := List.mem_map.1 (hs K hK k hk)
  rw [← h]
  exact hf q hq b hb

/-- One round on a side. -/
theorem seg_w {o : Side} {i m : ℤ} (hi : 0 ≤ i) {Ks Ks' : List (List RState)} {sup : List Node}
    (hg : ∀ K ∈ Ks, Good K Ks') (hs : ∀ K ∈ Ks, ∀ k ∈ K, k.1 ∈ sup.map (rotO o))
    (hf : ∀ k ∈ sup, ∀ b, BW o i b → Far (pw o i m + rotO o k) b) :
    Seg (Pic (pw o i m) Ks (BW o i)) (Pic (pw o i m) Ks' (BW o i)) := by
  refine seg_round (pw_node o i m) hg bw_node (bw_far hi) fun K hK k hk b hb => ?_
  obtain ⟨q, hq, h⟩ := List.mem_map.1 (hs K hK k hk)
  rw [← h]
  exact hf q hq b hb

/-- `Pic` with one picture is `Fits`. -/
theorem pic_one {p : Node} {K : List RState} {Bc : Node → Prop} {C : Fin 12 → RState} :
    Pic p [K] Bc C ↔ Fits p K Bc C := by simp [Pic]

/-- The moving group in the shape H, `m` cycles before corner `o` of lap `i`. -/
def HAt (o : Side) (i m : ℤ) : (Fin 12 → RState) → Prop := Pic (pw o i m) [rl o kH] (BW o i)

/-- The moving group in the middle of the cycle that starts `m` cycles before the corner. -/
def MAt (o : Side) (i m : ℤ) : (Fin 12 → RState) → Prop := Pic (pw o i m) [rl o k2] (BW o i)

/-- **The moving group**: the last two rounds of a cycle, which moves the group by one cycle. -/
theorem seg_half {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m ≤ len o i) :
    Seg (MAt o i m) (HAt o i (m - 1)) := by
  refine ((seg_w hi (good_w2 o) (by cases o <;> decide +kernel) (far_D hi h1 h2)).trans
    (seg_w hi (good_w3 o) (by cases o <;> decide +kernel) (far_D hi h1 h2))).mono ?_
  intro C h
  refine pic_one.2 (fits_shift ?_ (pic_one.1 h))
  cases o <;> simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq] <;> omega

/-- **The moving group**: the first two rounds of a cycle that is not the first of its side. -/
theorem seg_cycle {o : Side} {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m < len o i) :
    Seg (HAt o i m) (MAt o i m) :=
  (seg_w hi (good_w0 o) (by cases o <;> decide +kernel) (far_C hi h1 h2)).trans
    (seg_w hi (good_w1 o) (by cases o <;> decide +kernel) (far_C hi h1 h2))

/-- The five other beacons and the beacon of the corner. -/
theorem bw_iff (o : Side) (i : ℤ) (x : Node) :
    BW o i x ↔ BC o i x ∨ ∃ b ∈ [rotO o (0, 1)], x = pc o i + b := by
  have e : pc o i + rotO o (0, 1) = be o (lap o o i) := by
    cases o <;> simp [pc, rotO, be, lap, Prod.ext_iff] <;> omega
  simp only [List.mem_singleton, exists_eq_left, e]
  constructor
  · rintro ⟨j, h⟩
    by_cases hj : j = o
    · subst hj; exact Or.inr h
    · exact Or.inl ⟨j, hj, h⟩
  · rintro (h | h)
    · exact h.bw
    · exact ⟨o, h⟩

/-- The five other beacons and the new beacon of the corner. -/
theorem bw_next_iff (o : Side) (i : ℤ) (x : Node) :
    BW (nx o) (ni o i) x ↔ BC o i x ∨ ∃ b ∈ [rotO o (2, 2)], x = pc o i + b := by
  have e : pc o i + rotO o (2, 2) = be o (lap (nx o) o (ni o i)) := by
    cases o <;> simp [pc, rotO, be, lap, nx, ni, ord, Prod.ext_iff] <;> omega
  have e' : ∀ j, j ≠ o → lap (nx o) j (ni o i) = lap o j i := by
    intro j hj
    cases o <;> cases j <;> first | exact absurd rfl hj | simp [lap, nx, ni, ord]
  simp only [List.mem_singleton, exists_eq_left, e]
  constructor
  · rintro ⟨j, h⟩
    by_cases hj : j = o
    · subst hj; exact Or.inr h
    · exact Or.inl ⟨j, hj, by rw [h, e' j hj]⟩
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by rw [h, e' j hj]⟩
    · exact ⟨o, h⟩

/-- The start of the next side, seen from the corner. -/
theorem pw_next (o : Side) (i : ℤ) :
    pw (nx o) (ni o i) (len (nx o) (ni o i)) = pc o i + rotO o (-1, 1) := by
  cases o <;> simp [pw, pc, nx, ni, len, rotO, Prod.ext_iff] <;> omega

/-- The third to the sixth round of an adjustment. -/
theorem seg_c2 {o : Side} {i : ℤ} (hi : 0 ≤ i) :
    Seg (Pic (pc o i) (c2.map (rl o)) (BC o i))
      (HAt (nx o) (ni o i) (len (nx o) (ni o i))) := by
  refine (((seg_c hi (good_c2 o) (by cases o <;> decide +kernel) (far_B hi)).trans
    (seg_c hi (good_c3 o) (by cases o <;> decide +kernel) (far_B hi))).trans
    (seg_c hi (good_c4 o) (by cases o <;> decide +kernel) (far_B hi))).mono ?_
  intro C h
  have h1 := pic_one.1 h
  exact pic_one.2 (fits_shift (pw_next o i) ((fits_beacons (bw_next_iff o i)).1 h1))

/-- The first half of the first cycle of a side, where the new beacon sees the group. -/
theorem seg_c5 {o : Side} {i : ℤ} (hi : 0 ≤ i) :
    Seg (HAt (nx o) (ni o i) (len (nx o) (ni o i)))
      (MAt (nx o) (ni o i) (len (nx o) (ni o i))) := by
  have e : ∀ {K : List RState} {C : Fin 12 → RState},
      Fits (pw (nx o) (ni o i) (len (nx o) (ni o i))) K (BW (nx o) (ni o i)) C ↔
      Fits (pc o i) (shift (rotO o (-1, 1)) K) (BW (nx o) (ni o i)) C := by
    intro K C
    refine ⟨fun h => ⟨fun s => (h.1 s).trans (or_congr_left ?_), h.2⟩, fits_shift (pw_next o i)⟩
    rw [pw_next]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, List.mem_map_of_mem hx, by simp only [add_assoc]⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
      exact ⟨x, hx, by simp only [add_assoc]⟩
  have key := (seg_c (sup := supB) (o := o) hi (good_c5 o) (by clear * -; cases o <;> decide +kernel) (far_B hi)).trans
    (seg_c (sup := supB) (o := o) hi (good_c6 o) (by clear * -; cases o <;> decide +kernel) (far_B hi))
  intro t ht
  obtain ⟨t', h1, h2⟩ := key t (ht.mono fun C h =>
    pic_one.2 ((fits_beacons (bw_next_iff o i)).2 (e.1 (pic_one.1 h))))
  exact ⟨t', h1, h2.mono fun C h =>
    pic_one.2 (e.2 ((fits_beacons (bw_next_iff o i)).1 (pic_one.1 h)))⟩

/-- **The adjustment**: from the arrival at a corner to the first cycle of the next side. -/
theorem seg_corner {o : Side} {i : ℤ} (hi : 0 ≤ i) (h0 : o = .s0 → 1 ≤ i) :
    Seg (HAt o i 0) (HAt (nx o) (ni o i) (len (nx o) (ni o i))) := by
  have key := ((seg_c hi (good_c0 o) (by cases o <;> decide +kernel) (far_A hi h0)).trans
    (seg_c hi (good_c1 o) (by cases o <;> decide +kernel) (far_A hi h0))).trans (seg_c2 hi)
  intro t ht
  refine key t (ht.mono fun C h => pic_one.2 ?_)
  have e : pw o i 0 = pc o i := by cases o <;> simp [pw, pc]
  have e' : rl o c0 = rl o kH ++ [rotO o (0, 1)].map (fun b => (b, 3)) := by
    simp [c0, rl]
  rw [e', fits_beacons (bw_iff o i), ← e]
  exact pic_one.1 h

/-! ## The first rounds -/

/-- The initial configuration, seen from the hexagon centre `(0, 1)`. -/
def i0 : List RState :=
  [((0, -2), 0), ((-3, 2), 3), ((-5, -6), 3), ((-3, -2), 2), ((1, -3), 2), ((-2, -2), 0),
    ((0, -1), 1), ((-7, -1), 3), ((1, -2), 3), ((0, 1), 3), ((-1, -1), 1), ((-8, -5), 3)]

/-- The beacons of the other corners in the first rounds, seen from `(0, 1)`. -/
def oth : List Node := [(-3, 2), (-7, -1), (-8, -5), (-5, -6), (1, -2)]

/-- The first round: the shape H with the beacons of lap 0. -/
def i1 : List RState := kH ++ ((0, 1) :: oth).map (fun b => (b, 3))

/-- The second round: the last beacon has seen a robot `F` and is `L`. -/
def i2 : List (List RState) :=
  c1.map (fun K => K ++ [((-3, 2), 3), ((-7, -1), 3), ((-8, -5), 3), ((-5, -6), 3), ((1, -2), 1)])

/-- The third round: the last beacon is `B` again. -/
def i3 : List (List RState) := c2.map (fun K => K ++ oth.map (fun b => (b, 3)))

/-- Kernel check of round 1 of the run. -/
theorem good_i0 : ∀ K ∈ [i0], Good K [i1] := by decide +kernel
/-- Kernel check of round 2 of the run. -/
theorem good_i1 : ∀ K ∈ [i1], Good K i2 := by decide +kernel
/-- Kernel check of round 3 of the run. -/
theorem good_i2 : ∀ K ∈ i2, Good K i3 := by decide +kernel

/-- The run starts in the initial configuration. -/
theorem occ_i0 : Occ 0 (Pic (0, 1) [i0] (fun _ => False)) := by
  intro σ _
  refine ⟨pic_one.2 ⟨?_, alg.start_inj⟩, fun t' h => absurd h (Nat.not_lt_zero _)⟩
  have h1 : ∀ j : Fin 12, ∃ k ∈ i0, init0 j = ((0, 1) + k.1, k.2) := by decide +kernel
  have h2 : ∀ k ∈ i0, ∃ j : Fin 12, init0 j = ((0, 1) + k.1, k.2) := by decide +kernel
  intro s
  simp only [false_and, or_false]
  constructor
  · rintro ⟨j, rfl⟩; exact h1 j
  · rintro ⟨k, hk, rfl⟩; exact h2 k hk

/-- A round without beacons outside the picture. -/
theorem seg_i {Ks Ks' : List (List RState)} (hg : ∀ K ∈ Ks, Good K Ks') :
    Seg (Pic (0, 1) Ks (fun _ => False)) (Pic (0, 1) Ks' (fun _ => False)) :=
  seg_round (by decide) hg (fun _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ _ _ _ h => h.elim)

/-- The beacons of the other corners in lap 0. -/
theorem bc0_iff (x : Node) :
    BC .s0 0 x ↔ False ∨ ∃ b ∈ oth, x = ((0, 1) : Node) + b := by
  simp only [oth, List.mem_cons, List.not_mem_nil, or_false, false_or]
  constructor
  · rintro ⟨j, hj, rfl⟩
    cases j <;> first | exact absurd rfl hj | simp [be, lap, ord]
  · rintro ⟨b, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨.s1, by decide, by decide⟩
    · exact ⟨.s2, by decide, by decide⟩
    · exact ⟨.s3, by decide, by decide⟩
    · exact ⟨.s4, by decide, by decide⟩
    · exact ⟨.s5, by decide, by decide⟩

/-- The first round. -/
theorem occ_i1 : ∃ t, Occ t (Pic (0, 1) [i1] (fun _ => False)) := by
  obtain ⟨t, -, h⟩ := seg_i good_i0 0 occ_i0
  exact ⟨t, h⟩

/-- After the first round the group is at corner 0 of lap 0. -/
theorem occ_start : ∃ t, Occ t (HAt .s0 0 0) := by
  obtain ⟨t, h⟩ := occ_i1
  refine ⟨t, h.mono fun C hC => pic_one.2 ?_⟩
  refine (fits_beacons (bs := (0, 1) :: oth) ?_).1 (pic_one.1 hC)
  intro x
  rw [bw_iff, bc0_iff]
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false, false_or]
  exact or_comm

/-- The group enters the side to corner 1 of lap 0. -/
theorem occ_first : ∃ t, Occ t (HAt .s1 0 1) := by
  obtain ⟨t, h⟩ := occ_i1
  obtain ⟨t', -, h'⟩ := ((seg_i good_i1).trans (seg_i good_i2)) t h
  obtain ⟨t'', -, h''⟩ := seg_c2 (o := .s0) (i := 0) le_rfl t' (h'.mono (by
    rintro C ⟨K, hK, hC⟩
    obtain ⟨K0, hK0, rfl⟩ := List.mem_map.1 hK
    have e : rl .s0 K0 = K0 := by simp [rl, rotO]
    exact ⟨K0, List.mem_map.2 ⟨K0, hK0, e⟩, (fits_beacons bc0_iff).1 hC⟩))
  exact ⟨t'', h''⟩

/-! ## The spiral -/

/-- On each side the whole walk occurs. -/
theorem occ_side {o : Side} {i : ℤ} (hi : 0 ≤ i) {t : ℕ} (ht : Occ t (HAt o i (len o i)))
    (h5 : 1 ≤ len o i → Seg (HAt o i (len o i)) (MAt o i (len o i))) (n : ℕ) (hn : (n : ℤ) ≤ len o i) :
    (∃ t', t + n ≤ t' ∧ Occ t' (HAt o i (len o i - n))) ∧
      ((n : ℤ) < len o i → ∃ t', Occ t' (MAt o i (len o i - n))) := by
  have mid : ∀ (n : ℕ) (t' : ℕ), (n : ℤ) < len o i → Occ t' (HAt o i (len o i - n)) →
      ∃ t'', t' < t'' ∧ Occ t'' (MAt o i (len o i - n)) := by
    intro n t' h h'
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [Nat.cast_zero, sub_zero] at h' ⊢
      exact h5 (by omega) t' h'
    · exact seg_cycle hi (by omega) (by omega) t' h'
  have main : ∃ t', t + n ≤ t' ∧ Occ t' (HAt o i (len o i - n)) := by
    induction n with
    | zero => exact ⟨t, le_rfl, by simpa using ht⟩
    | succ n ih =>
      have hn' : (n : ℤ) < len o i := by push_cast at hn; omega
      obtain ⟨t1, h1, h2⟩ := ih (by omega)
      obtain ⟨t2, h3, h4⟩ := mid n t1 hn' h2
      obtain ⟨t3, h6, h7⟩ := seg_half hi (by omega) (by omega) t2 h4
      refine ⟨t3, by omega, ?_⟩
      have e : len o i - ((n + 1 : ℕ) : ℤ) = len o i - n - 1 := by push_cast; ring
      rw [e]; exact h7
  refine ⟨main, fun h => ?_⟩
  obtain ⟨t1, -, h1⟩ := main
  obtain ⟨t2, -, h2⟩ := mid n t1 h h1
  exact ⟨t2, h2⟩

/-- The side to corner `o` of lap `i` is entered after round `n`. -/
def Enter (n : ℕ) (o : Side) (i : ℤ) : Prop :=
  0 ≤ i ∧ (o = .s0 → 1 ≤ i) ∧ (∃ t, n ≤ t ∧ Occ t (HAt o i (len o i))) ∧
    Seg (HAt o i (len o i)) (MAt o i (len o i))

/-- The number of cycles of a side is not negative. -/
theorem len_nonneg {o : Side} {i : ℤ} (hi : 0 ≤ i) : 0 ≤ len o i := by
  cases o <;> simp only [len] <;> omega

/-- After a side the next one is entered. -/
theorem Enter.next {n : ℕ} {o : Side} {i : ℤ} (h : Enter n o i) :
    Enter (n + 1) (nx o) (ni o i) := by
  obtain ⟨hi, h0, ⟨t, hnt, ht⟩, h5⟩ := h
  have hl := len_nonneg (o := o) hi
  obtain ⟨l, hl'⟩ := Int.eq_ofNat_of_zero_le hl
  obtain ⟨⟨t1, h1, h2⟩, -⟩ := occ_side hi ht (fun _ => h5) l (by omega)
  have e : len o i - (l : ℤ) = 0 := by omega
  rw [e] at h2
  obtain ⟨t2, h3, h4⟩ := seg_corner hi h0 t1 h2
  refine ⟨?_, ?_, ⟨t2, by omega, h4⟩, seg_c5 hi⟩
  · cases o <;> simp only [ni] <;> omega
  · intro h
    cases o <;> simp [nx, ni] at h ⊢
    omega

/-- The first side is entered. -/
theorem enter_first : Enter 0 .s1 0 := by
  obtain ⟨t, h⟩ := occ_first
  exact ⟨le_rfl, fun h => (by cases h), ⟨t, Nat.zero_le t, h⟩, seg_c5 (o := .s0) (i := 0) le_rfl⟩

/-- Six sides make a lap. -/
theorem Enter.lap {n : ℕ} {i : ℤ} (h : Enter n .s1 i) : Enter (n + 6) .s1 (i + 1) :=
  h.next.next.next.next.next.next

/-- The first side of every lap is entered. -/
theorem enter_s1 (i : ℕ) : Enter (6 * i) .s1 i := by
  induction i with
  | zero => exact enter_first
  | succ i ih => exact_mod_cast ih.lap

/-- Every side of the spiral is entered. -/
theorem enter_all (o : Side) {i : ℤ} (hi : 0 ≤ i) (h0 : o = .s0 → 1 ≤ i) : ∃ n, Enter n o i := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have h1 := enter_s1 n
  cases o with
  | s0 =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h0 rfl; omega⟩
    have h2 := (enter_s1 m).next.next.next.next.next
    exact ⟨_, by exact_mod_cast h2⟩
  | s1 => exact ⟨_, h1⟩
  | s2 => exact ⟨_, h1.next⟩
  | s3 => exact ⟨_, h1.next.next⟩
  | s4 => exact ⟨_, h1.next.next.next⟩
  | s5 => exact ⟨_, h1.next.next.next.next⟩

/-- The shape H occurs at every place of the spiral. -/
theorem occ_H (o : Side) {i m : ℤ} (hi : 0 ≤ i) (h1 : 0 ≤ m) (h2 : m ≤ len o i) :
    ∃ t, Occ t (HAt o i m) := by
  by_cases h0 : o = .s0 → 1 ≤ i
  · obtain ⟨n, -, -, ⟨t, -, ht⟩, h5⟩ := enter_all o hi h0
    obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ len o i - m by omega)
    obtain ⟨⟨t1, -, h3⟩, -⟩ := occ_side hi ht (fun _ => h5) l (by omega)
    have e : len o i - (l : ℤ) = m := by omega
    rw [e] at h3
    exact ⟨t1, h3⟩
  · rw [Classical.not_imp] at h0
    obtain ⟨rfl, h0⟩ := h0
    simp only [len] at h2
    obtain rfl : i = 0 := by omega
    obtain rfl : m = 0 := by omega
    exact occ_start

/-- The middle of every cycle occurs. -/
theorem occ_M (o : Side) {i m : ℤ} (hi : 0 ≤ i) (h1 : 1 ≤ m) (h2 : m ≤ len o i) :
    ∃ t, Occ t (MAt o i m) := by
  have h0 : o = .s0 → 1 ≤ i := by rintro rfl; simp only [len] at h2; omega
  obtain ⟨n, -, -, ⟨t, -, ht⟩, h5⟩ := enter_all o hi h0
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ len o i - m by omega)
  obtain ⟨-, h3⟩ := occ_side hi ht (fun _ => h5) l (by omega)
  have e : len o i - (l : ℤ) = m := by omega
  rw [e] at h3
  exact h3 (by omega)

/-! ## Every node is visited -/

/-- The node `v` is occupied in some round, the same for all admissible schedules. -/
def Vis (v : Node) : Prop := ∃ t, ∀ σ, SchedAdm 1 alg σ → ∃ j, (run 1 alg σ t j).1 = v

/-- The nodes of a picture that occurs are visited. -/
theorem vis_pic {t : ℕ} {p : Node} {K : List RState} {Bc : Node → Prop} (h : Occ t (Pic p [K] Bc))
    {k : RState} (hk : k ∈ K) {v : Node} (hv : v = p + k.1) : Vis v := by
  refine ⟨t, fun σ hσ => ?_⟩
  obtain ⟨j, hj⟩ := ((pic_one.1 (h σ hσ).1).1 (p + k.1, k.2)).2 (Or.inl ⟨k, hk, rfl⟩)
  exact ⟨j, by rw [hj, hv]⟩

/-- The nodes of the shape H are visited. -/
theorem vis_H (o : Side) (i m : ℤ) {v : Node} (k : RState) (hk : k ∈ kH)
    (h : 0 ≤ i ∧ 0 ≤ m ∧ m ≤ len o i) (hv : v = pw o i m + rotO o k.1) : Vis v := by
  obtain ⟨t, ht⟩ := occ_H o h.1 h.2.1 h.2.2
  exact vis_pic ht (List.mem_map_of_mem hk) hv

/-- The nodes in the middle of a cycle are visited. -/
theorem vis_M (o : Side) (i m : ℤ) {v : Node} (k : RState) (hk : k ∈ k2)
    (h : 0 ≤ i ∧ 1 ≤ m ∧ m ≤ len o i) (hv : v = pw o i m + rotO o k.1) : Vis v := by
  obtain ⟨t, ht⟩ := occ_M o h.1 h.2.1 h.2.2
  exact vis_pic ht (List.mem_map_of_mem hk) hv

/-- The left-facing nodes `(a, b, 0)⎔`. -/
theorem vis_left (a b : ℤ) : Vis (2 * a + b, a + 2 * b) := by
  by_cases h0 : 0 ≤ a + 1 ∧ 0 ≤ 1 - b ∧ 1 - b ≤ a + 1
  · exact vis_H .s0 (a + 1) (1 - b) ((-1, 0), 1) (by decide) h0
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h1 : 0 ≤ a + b ∧ 0 ≤ a + 2 ∧ a + 2 ≤ a + b + 1
  · exact vis_H .s1 (a + b) (a + 2) ((-1, -1), 0) (by decide) h1
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h2 : 0 ≤ b - 2 ∧ 0 ≤ a + b + 2 ∧ a + b + 2 ≤ b - 2 + 1
  · exact vis_H .s2 (b - 2) (a + b + 2) ((-1, 0), 1) (by decide) h2
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h3 : 0 ≤ -a - 5 ∧ 0 ≤ b - 2 ∧ b - 2 ≤ -a - 5 + 1
  · exact vis_H .s3 (-a - 5) (b - 2) ((0, -2), 0) (by decide) h3
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h4 : 0 ≤ -a - b - 3 ∧ 0 ≤ -a - 3 ∧ -a - 3 ≤ -a - b - 3 + 1
  · exact vis_H .s4 (-a - b - 3) (-a - 3) ((-2, -2), 0) (by decide) h4
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h5 : 0 ≤ -b - 1 ∧ 0 ≤ -a - b - 1 ∧ -a - b - 1 ≤ -b - 1 + 2
  · exact vis_H .s5 (-b - 1) (-a - b - 1) ((-1, -1), 0) (by decide) h5
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  have h : (a = -3 ∧ b = 1) ∨ (a = -2 ∧ b = 0) ∨ (a = -2 ∧ b = 1) ∨ (a = -1 ∧ b = 0) := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vis_M .s3 0 1 ((-2, 0), 2) (by decide) (by decide) (by decide)
  · exact vis_M .s5 0 2 ((-2, 0), 2) (by decide) (by decide) (by decide)
  · exact vis_M .s1 0 1 ((-2, 0), 2) (by decide) (by decide) (by decide)
  · exact vis_H .s0 0 0 ((-2, -2), 0) (by decide) (by decide) (by decide)

/-- The right-facing nodes `(a, b, 1)⎔`. -/
theorem vis_right (a b : ℤ) : Vis (2 * a + b + 1, a + 2 * b + 1) := by
  by_cases h0 : 0 ≤ a ∧ 0 ≤ -b - 1 ∧ -b - 1 ≤ a
  · exact vis_H .s0 a (-b - 1) ((0, -2), 0) (by decide) h0
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h1 : 0 ≤ a + b + 1 ∧ 0 ≤ a + 2 ∧ a + 2 ≤ a + b + 1 + 1
  · exact vis_H .s1 (a + b + 1) (a + 2) ((-2, -2), 0) (by decide) h1
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h2 : 0 ≤ b - 2 ∧ 0 ≤ a + b + 2 ∧ a + b + 2 ≤ b - 2 + 1
  · exact vis_H .s2 (b - 2) (a + b + 2) ((-1, -1), 0) (by decide) h2
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h3 : 0 ≤ -a - 4 ∧ 0 ≤ b ∧ b ≤ -a - 4 + 1
  · exact vis_H .s3 (-a - 4) b ((-1, 0), 1) (by decide) h3
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h4 : 0 ≤ -a - b - 4 ∧ 0 ≤ -a - 3 ∧ -a - 3 ≤ -a - b - 4 + 1
  · exact vis_H .s4 (-a - b - 4) (-a - 3) ((-1, -1), 0) (by decide) h4
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases h5 : 0 ≤ -b - 1 ∧ 0 ≤ -a - b - 1 ∧ -a - b - 1 ≤ -b - 1 + 2
  · exact vis_H .s5 (-b - 1) (-a - b - 1) ((-1, 0), 1) (by decide) h5
      (by simp only [pw, rotO, Prod.mk_add_mk, Prod.mk.injEq]; omega)
  have h : (a = -3 ∧ b = 0) ∨ (a = -3 ∧ b = 1) ∨ (a = -2 ∧ b = 0) := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vis_M .s4 0 1 ((-2, 0), 2) (by decide) (by decide) (by decide)
  · exact vis_M .s2 0 1 ((-2, 0), 2) (by decide) (by decide) (by decide)
  · exact vis_pic occ_i0 (k := ((-3, -2), 2)) (by decide) (by decide)

/-- **Every node of the hexagonal grid is visited**, in a round that does not depend on the
adversary. -/
theorem vis_all (v : Node) (hv : IsNode .hex v) : Vis v := by
  obtain ⟨⟨a, b, z⟩, h⟩ := hexCoord_bijective.2 ⟨v, hv⟩
  have h' : hexCoord (a, b, z) = v := congrArg Subtype.val h
  rw [← h']
  cases z
  · simpa [hexCoord] using vis_left a b
  · simpa [hexCoord] using vis_right a b

/-! ## The row -/

/-- **[Babicky2026Infinite], Theorem 7**: `A⎔₃` explores the infinite hexagonal grid with visibility 1,
whatever the adversary chooses for the ambiguous rules. -/
theorem alg_solves : Solves 1 alg := by
  constructor
  · intro σ hσ v hv
    obtain ⟨t, h⟩ := vis_all v hv
    exact ⟨t, h σ hσ⟩
  · intro σ hσ t
    obtain ⟨-, -, ⟨t', h1, h2⟩, -⟩ := enter_s1 (t + 1)
    exact (h2 σ hσ).2 t (by omega)

/-- **Survey row `obligation_Babicky2026Infinite_infhex_fsync_visit_0`**: twelve robots with four colours
explore the infinite hexagonal grid under FSYNC with visibility 1. -/
theorem twelve_robots_four_colours :
    Claims.exploration_luminous.obligation_Babicky2026Infinite_infhex_fsync_visit_0_at_model :=
  ⟨alg, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨(), trivial⟩, fun _ _ => alg_solves⟩

end MobilityMatters.Survey.ExplorationLuminous.Rows.InfhexTwelveRobots
