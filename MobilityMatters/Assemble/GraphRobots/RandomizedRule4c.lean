module

public import MobilityMatters.Assemble.GraphRobots.RandomizedProgram
public import MobilityMatters.Theorems.RingProbabilisticTime

@[expose] public section

/-!
# Rule 4(c) as a randomized graph-robot program: the bridge to `Conf.step` (T3 of hub task #798)

Split off from hub task #798 (approved contract, ruling of 8 Dec 2026, item T3).  The specialised
source builder is `Theorems/RingProbabilisticTime.lean` (`Gaps`, `rule4c`, `Conf.step`,
`Computation`): only rule 4(c) of Algorithm 2 of [Devismes2013Probabilistic] (report RR-6838,
2009) with four robots, a sequential scheduler and one coin per activation.  This file reads that
policy as a `GraphRobotRandomizedProgram` of the graph-robot engine (one colour, one state, whole
ring visible, `n ≤ φ`): each robot reads the four holes from its own view, starting with the hole
in the positive direction of its frame, applies `rule4c` to itself (robot `0` of its local gap
vector) and, if its coin is `true`, steps one node left or right.

**Bridge (`rule4c_bridge`)**: under a sequential schedule (`seqAdversary`: the robot
`comp.robot t` alone, rotation frames, i.e. a common chirality) with the coin `comp.coin t`, from a
start whose positions are those of `c₀` (`Conf.Fits`), the positions of the randomized run are
`Conf.pos` of the computation at every round.

| Source | Lean | Status |
|---|---|---|
| rule 4(c), Alg. 2 of RR-6838 as formalised in `RingProbabilisticTime.rule4c` | `rule4cProgram` | DEFINITION |
| one round = `Conf.step` (sequential, rotation frames, `n ≤ φ`) | `rule4c_bridge` | PROVED (CONDITIONAL: rule 4(c) only, sequential scheduler, common chirality, whole-ring view) |

Rows R1-R6 of `ring-randomized-ssync` stay WITHHELD (see `RandomizedProgram.lean`).
-/

namespace MobilityMatters.Assemble.GraphRobots.RandomizedRule4c

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Theorems.RingProbabilisticTime

/-- The node `d` steps after `x` in the positive direction of the ring of `n` nodes. -/
def fwd {n : ℕ} (x : Fin n) (d : ℕ) : Fin n := ⟨(x.val + d) % n, Nat.mod_lt _ x.pos⟩

/-- The nodes of the view on which some robot stands. -/
def occ {n : ℕ} (v : HopView (Fin n) (Fin 1)) (x : Fin n) : Bool := decide (v.colours x ≠ 0)

/-- The number of free nodes after the node `x` in the positive direction, before the next
occupied node (`0` if no node of `x + 1, …, x + n` is occupied). -/
def holeAfter {n : ℕ} (o : Fin n → Bool) (x : Fin n) : ℕ :=
  ((List.range n).find? (fun d => o (fwd x (d + 1)))).getD 0

/-- The four holes as the robot reads them from its view: `h 0` after its own node in the
positive direction of its frame, then the holes after the next three occupied nodes. -/
def localGaps {n : ℕ} (v : HopView (Fin n) (Fin 1)) : Gaps :=
  let o := occ v
  let h0 := holeAfter o v.origin
  let r1 := fwd v.origin (h0 + 1)
  let h1 := holeAfter o r1
  let r2 := fwd r1 (h1 + 1)
  let h2 := holeAfter o r2
  let r3 := fwd r2 (h2 + 1)
  let h3 := holeAfter o r3
  ![h0, h1, h2, h3]

/-- **Rule 4(c) as a randomized program of the graph-robot engine**: four robots, one colour,
one state; an activated robot applies `rule4c` to itself (robot `0` of its local gap vector) and,
on a coin `true`, steps one node towards the chosen longest hole; on a coin `false` it stays. -/
def rule4cProgram : GraphRobotRandomizedProgram 1 1 where
  robots := 4
  initPos := fun n hn i => ⟨i.val % n, Nat.mod_lt _ (by omega)⟩
  init := 0
  initLight := 0
  compute := fun n s v b =>
    (s, 0,
      if b then
        match rule4c (localGaps v) 0 with
        | none => .stay
        | some .left => .step (fwd v.origin (n - 1))
        | some .right => .step (fwd v.origin 1)
      else .stay)
  stopped := fun _ => False
  staysWhenStopped := fun _ _ _ _ h => h.elim

/-- The **sequential adversary** of a computation: in round `t` it activates the robot
`robot t` alone, and gives every robot `i` the rotation frame `rot t i` (a common chirality).
It reads no configuration and no coin. -/
def seqAdversary (n : ℕ) (hn : 2 ≤ n) (φ : ℕ) (robot : ℕ → Fin 4) (rot : ℕ → Fin 4 → Fin n) :
    RingAdversary n hn φ 1 1 rule4cProgram.robots :=
  ⟨fun t _ _ => (({robot t} : Set (Fin 4)), fun i => ringRotation n hn (rot t i))⟩


/-! ## Helpers: nodes of the ring as residues -/

/-- A node of the ring read as a residue modulo `n`. -/
def toZ {n : ℕ} (x : Fin n) : ZMod n := ((x.val : ℕ) : ZMod n)

lemma toZ_inj {n : ℕ} {x y : Fin n} (h : toZ x = toZ y) : x = y :=
  Fin.ext (natCast_inj x.isLt y.isLt h)

lemma toZ_add {n : ℕ} (x y : Fin n) : toZ (x + y) = toZ x + toZ y := by
  simp [toZ, Fin.val_add, ZMod.natCast_mod]

lemma toZ_sub {n : ℕ} (x y : Fin n) : toZ (x - y) = toZ x - toZ y := by
  have h : ((x - y : Fin n) : ℕ) = ((n - y.val) + x.val) % n := Fin.val_sub x y
  simp only [toZ, h, ZMod.natCast_mod]
  rw [Nat.cast_add, Nat.cast_sub y.isLt.le, ZMod.natCast_self]
  ring

lemma toZ_fwd {n : ℕ} (x : Fin n) (d : ℕ) : toZ (fwd x d) = toZ x + (d : ZMod n) := by
  simp [toZ, fwd, ZMod.natCast_mod]

/-! ## Helpers: the holes of a configuration that fits -/

lemma offset_zero (g : Gaps) : offset g 0 = 0 := rfl
lemma offset_one (g : Gaps) : offset g 1 = g 0 + 1 := rfl
lemma offset_two (g : Gaps) : offset g 2 = g 0 + g 1 + 2 := rfl
lemma offset_three (g : Gaps) : offset g 3 = g 0 + g 1 + g 2 + 3 := rfl

/-- The hole after robot `j` ends before the next robot, inside the ring. -/
lemma offset_add_gap_lt {n : ℕ} {c : Conf n} (hf : c.Fits) (j : Fin 4) :
    offset c.g j + c.g j < n := by
  unfold Conf.Fits gapSum at hf
  fin_cases j <;> simp [offset_zero, offset_one, offset_two, offset_three] <;> omega

/-- The nodes of the hole after robot `j` are free. -/
lemma pos_add_ne {n : ℕ} {c : Conf n} (hf : c.Fits) (j k : Fin 4) (d : ℕ) (hd : d < c.g j) :
    c.pos j + ((d + 1 : ℕ) : ZMod n) ≠ c.pos k := by
  intro h
  have h' : ((offset c.g j + (d + 1) : ℕ) : ZMod n) = ((offset c.g k : ℕ) : ZMod n) := by
    unfold Conf.pos at h
    push_cast at h ⊢
    linear_combination h
  have hl := offset_add_gap_lt hf j
  have := natCast_inj (by omega) (offset_lt hf k) h'
  fin_cases j <;> fin_cases k <;>
    simp [offset_zero, offset_one, offset_two, offset_three] at this hd hl <;> omega

/-- The node after the hole after robot `j` is the node of robot `j + 1`. -/
lemma pos_next {n : ℕ} {c : Conf n} (hf : c.Fits) (j : Fin 4) :
    c.pos j + ((c.g j + 1 : ℕ) : ZMod n) = c.pos (j + 1) := by
  unfold Conf.Fits gapSum at hf
  unfold Conf.pos
  fin_cases j
  · simp [offset_zero, offset_one]
  · simp [offset_one, offset_two]; ring
  · simp [offset_two, offset_three]; ring
  · have h0 : ((offset c.g 3 + (c.g 3 + 1) : ℕ) : ZMod n) = 0 := by
      rw [show offset c.g 3 + (c.g 3 + 1) = n by rw [offset_three]; omega]
      exact ZMod.natCast_self n
    have h3 : ((3 : Fin 4) + 1) = 0 := rfl
    simp only [Fin.isValue, Fin.reduceFinMk] at *
    rw [h3, offset_zero]
    push_cast at h0 ⊢
    linear_combination h0

lemma gapSum_moveLeft (g : Gaps) (i : Fin 4) (h : 0 < g (prevIdx i)) :
    gapSum (moveLeft g i) = gapSum g := by
  fin_cases i <;> simp [gapSum, moveLeft, prevIdx] at h ⊢ <;> omega

lemma gapSum_moveRight (g : Gaps) (i : Fin 4) (h : 0 < g i) :
    gapSum (moveRight g i) = gapSum g := by
  fin_cases i <;> simp [gapSum, moveRight, prevIdx] at h ⊢ <;> omega

lemma pos_moveLeft {n : ℕ} (c : Conf n) (i : Fin 4) (h : 0 < c.g (prevIdx i)) (j : Fin 4) :
    ({ c with g := moveLeft c.g i, base := c.base - (if i = 0 then 1 else 0) } : Conf n).pos j =
      if j = i then c.pos i - 1 else c.pos j := by
  obtain ⟨m, hm⟩ : ∃ m, c.g (prevIdx i) = m + 1 := ⟨c.g (prevIdx i) - 1, by omega⟩
  unfold Conf.pos
  fin_cases i <;> simp at hm <;> fin_cases j <;>
    simp [moveLeft, prevIdx, offset_zero, offset_one, offset_two, offset_three, hm] <;> ring

lemma pos_moveRight {n : ℕ} (c : Conf n) (i : Fin 4) (h : 0 < c.g i) (j : Fin 4) :
    ({ c with g := moveRight c.g i, base := c.base + (if i = 0 then 1 else 0) } : Conf n).pos j =
      if j = i then c.pos i + 1 else c.pos j := by
  obtain ⟨m, hm⟩ : ∃ m, c.g i = m + 1 := ⟨c.g i - 1, by omega⟩
  unfold Conf.pos
  fin_cases i <;> simp at hm <;> fin_cases j <;>
    simp [moveRight, prevIdx, offset_zero, offset_one, offset_two, offset_three, hm] <;> ring

lemma applies_of_rule4c {g : Gaps} {i : Fin 4} {d : Dir} (h : rule4c g i = some d) :
    Applies4c g := by
  unfold rule4c at h
  split_ifs at h with h1 <;> exact h1

lemma pos_of_applies {g : Gaps} (h : Applies4c g) (j : Fin 4) : 0 < g j := by
  obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := h
  fin_cases j <;> assumption

lemma step_fits {n : ℕ} {c : Conf n} (hf : c.Fits) (i : Fin 4) (b : Bool) :
    (c.step i b).Fits := by
  unfold Conf.step
  split
  · exact hf
  · by_cases hb : b = true ∧ 0 < c.g (prevIdx i)
    · rw [ite_eq_left hb]
      show gapSum (moveLeft c.g i) + 4 = n
      rw [gapSum_moveLeft _ _ hb.2]; exact hf
    · rw [ite_eq_right hb]; exact hf
  · by_cases hb : b = true ∧ 0 < c.g i
    · rw [ite_eq_left hb]
      show gapSum (moveRight c.g i) + 4 = n
      rw [gapSum_moveRight _ _ hb.2]; exact hf
    · rw [ite_eq_right hb]; exact hf

lemma step_pos_ne {n : ℕ} (c : Conf n) (i : Fin 4) (b : Bool) {j : Fin 4} (hj : j ≠ i) :
    (c.step i b).pos j = c.pos j := by
  unfold Conf.step
  split
  · rfl
  · by_cases hb : b = true ∧ 0 < c.g (prevIdx i)
    · rw [ite_eq_left hb, pos_moveLeft c i hb.2 j, ite_eq_right hj]
    · rw [ite_eq_right hb]
  · by_cases hb : b = true ∧ 0 < c.g i
    · rw [ite_eq_left hb, pos_moveRight c i hb.2 j, ite_eq_right hj]
    · rw [ite_eq_right hb]

/-- The gap vector read from robot `i`: the hole after robot `i` first. -/
def rotG (g : Gaps) (i : Fin 4) : Gaps := ![g i, g (i + 1), g (i + 1 + 1), g (i + 1 + 1 + 1)]

lemma lmax_rotG (g : Gaps) (i : Fin 4) : lmax (rotG g i) = lmax g := by
  fin_cases i <;> simp [rotG, lmax] <;> omega

lemma applies_rotG (g : Gaps) (i : Fin 4) : Applies4c (rotG g i) ↔ Applies4c g := by
  unfold Applies4c Isolated AllNeighbourLmax
  rw [lmax_rotG]
  fin_cases i <;> simp [rotG, leftHole, rightHole] <;> tauto

lemma leftHole_rotG (g : Gaps) (i : Fin 4) : leftHole (rotG g i) 0 = leftHole g i := by
  fin_cases i <;> simp [rotG, leftHole, prevIdx]

lemma rightHole_rotG (g : Gaps) (i : Fin 4) : rightHole (rotG g i) 0 = rightHole g i := by
  fin_cases i <;> simp [rotG, rightHole]

/-- **Rotation invariance of rule 4(c)**: robot `0` of the gap vector read from robot `i`
gets the move robot `i` gets. -/
lemma rule4c_rotG (g : Gaps) (i : Fin 4) : rule4c (rotG g i) 0 = rule4c g i := by
  unfold rule4c
  rw [lmax_rotG, leftHole_rotG, rightHole_rotG]
  by_cases h : Applies4c g
  · rw [ite_eq_left h, ite_eq_left ((applies_rotG g i).2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((applies_rotG g i).1 h'))]

/-! ## Helpers: the view of a robot and its move -/

lemma step_false {n : ℕ} (c : Conf n) (i : Fin 4) : c.step i false = c := by
  unfold Conf.step
  split <;> simp

lemma step_none {n : ℕ} (c : Conf n) (i : Fin 4) (b : Bool) (h : rule4c c.g i = none) :
    c.step i b = c := by
  unfold Conf.step
  rw [h]

lemma step_left {n : ℕ} {c : Conf n} {i : Fin 4} (hrule : rule4c c.g i = some Dir.left)
    (hpos : 0 < c.g (prevIdx i)) :
    c.step i true = { c with g := moveLeft c.g i, base := c.base - (if i = 0 then 1 else 0) } := by
  unfold Conf.step
  rw [hrule]
  exact ite_eq_left (show true = true ∧ 0 < c.g (prevIdx i) from ⟨rfl, hpos⟩)

lemma step_right {n : ℕ} {c : Conf n} {i : Fin 4} (hrule : rule4c c.g i = some Dir.right)
    (hpos : 0 < c.g i) :
    c.step i true = { c with g := moveRight c.g i, base := c.base + (if i = 0 then 1 else 0) } := by
  unfold Conf.step
  rw [hrule]
  exact ite_eq_left (show true = true ∧ 0 < c.g i from ⟨rfl, hpos⟩)

/-- The hole read from a node of the view that holds robot `j` is the hole after robot `j`. -/
lemma holeAfter_eq {n : ℕ} {c : Conf n} (hf : c.Fits) (o : Fin n → Bool) (A : ZMod n)
    (ho : ∀ x, o x = true ↔ ∃ k, toZ x = c.pos k + A) (x : Fin n) (j : Fin 4)
    (hx : toZ x = c.pos j + A) : holeAfter o x = c.g j := by
  unfold holeAfter
  have hlt : c.g j < n := by have := offset_add_gap_lt hf j; omega
  have hfind : (List.range n).find? (fun d => o (fwd x (d + 1))) = some (c.g j) := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, List.mem_range.2 hlt, ?_⟩
    · show o (fwd x (c.g j + 1)) = true
      rw [ho]
      exact ⟨j + 1, by rw [toZ_fwd, hx, ← pos_next hf j]; ring⟩
    · intro d hd
      show (!o (fwd x (d + 1))) = true
      cases h : o (fwd x (d + 1)) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨k, hk⟩ := (ho _).1 h
        rw [toZ_fwd, hx] at hk
        exact pos_add_ne hf j k d hd (by linear_combination hk)
  rw [hfind]
  rfl

/-- The four holes a robot reads from its view are the holes after it, in ring order. -/
lemma localGaps_eq {n : ℕ} {c : Conf n} (hf : c.Fits) (v : HopView (Fin n) (Fin 1))
    (A : ZMod n) (ho : ∀ x, occ v x = true ↔ ∃ k, toZ x = c.pos k + A) (i : Fin 4)
    (horig : toZ v.origin = c.pos i + A) : localGaps v = rotG c.g i := by
  have e1 : toZ (fwd v.origin (c.g i + 1)) = c.pos (i + 1) + A := by
    rw [toZ_fwd, horig, ← pos_next hf i]; ring
  have e2 : toZ (fwd (fwd v.origin (c.g i + 1)) (c.g (i + 1) + 1)) = c.pos (i + 1 + 1) + A := by
    rw [toZ_fwd, e1, ← pos_next hf (i + 1)]; ring
  have e3 : toZ (fwd (fwd (fwd v.origin (c.g i + 1)) (c.g (i + 1) + 1)) (c.g (i + 1 + 1) + 1)) =
      c.pos (i + 1 + 1 + 1) + A := by
    rw [toZ_fwd, e2, ← pos_next hf (i + 1 + 1)]; ring
  have h0 := holeAfter_eq hf (occ v) A ho _ i horig
  have h1 := holeAfter_eq hf (occ v) A ho _ (i + 1) e1
  have h2 := holeAfter_eq hf (occ v) A ho _ (i + 1 + 1) e2
  have h3 := holeAfter_eq hf (occ v) A ho _ (i + 1 + 1 + 1) e3
  simp only [localGaps, h0, h1, h2, h3, rotG]

/-- With the whole ring visible and a rotation frame, a node of the view is occupied exactly
when a robot stands on the node it names. -/
lemma occ_look {n : ℕ} (hn : 2 ≤ n) {φ : ℕ} (hφ : n ≤ φ) (fr : Fin 4 → Fin n)
    (pc : Fin 4 → Fin n × Fin 1) (i0 : Fin 4) (x : Fin n) :
    occ ((graphSystem n hn φ (Fin 1) 4).look (fun j => ringRotation n hn (fr j)) pc i0) x
      = true ↔ ∃ k, (pc k).1 = x - fr i0 := by
  have hd : cycleDist n (pc i0).1 (x - fr i0) ≤ φ := by
    rw [cycleDist_eq_min_sub]
    exact (min_le_right _ _).trans ((Nat.sub_le _ _).trans hφ)
  simp only [occ, decide_eq_true_eq]
  show (if cycleDist n (pc i0).1 (x - fr i0) ≤ φ then coloursAt pc (x - fr i0) else 0) ≠ 0 ↔ _
  rw [ite_eq_left hd]
  simp [coloursAt, Multiset.filter_eq_nil]

lemma adj_of_toZ {n : ℕ} (hn : 2 ≤ n) {x y : Fin n} (h : toZ y - toZ x = 1) :
    (RingGraph n).Adj x y := by
  rw [RingGraph, SimpleGraph.cycleGraph_adj']
  right
  have h1 : toZ (y - x) = toZ (⟨1, by omega⟩ : Fin n) := by
    rw [toZ_sub, h]; simp [toZ]
  exact congrArg Fin.val (toZ_inj h1)

lemma adj_of_toZ' {n : ℕ} (hn : 2 ≤ n) {x y : Fin n} (h : toZ x - toZ y = 1) :
    (RingGraph n).Adj x y := by
  rw [RingGraph, SimpleGraph.cycleGraph_adj']
  left
  have h1 : toZ (x - y) = toZ (⟨1, by omega⟩ : Fin n) := by
    rw [toZ_sub, h]; simp [toZ]
  exact congrArg Fin.val (toZ_inj h1)

lemma toZ_target {n : ℕ} (P a : Fin n) (d : ℕ) :
    toZ (fwd (P + a) d - a) = toZ P + (d : ZMod n) := by
  rw [toZ_sub, toZ_fwd, toZ_add]; ring

lemma cast_pred {n : ℕ} (hn : 1 ≤ n) : (((n - 1 : ℕ)) : ZMod n) = -1 := by
  rw [Nat.cast_sub hn, ZMod.natCast_self]; simp

/-- An activated robot that steps to the node `n - 1` of its rotation frame (its left
neighbour) ends one node to the left. -/
lemma move_left_pos {n : ℕ} (hn : 2 ≤ n) {φ : ℕ} (fr : Fin 4 → Fin n)
    (pc : Fin 4 → Fin n × Fin 1) (j : Fin 4) {x : ZMod n} (hx : toZ (pc j).1 = x)
    (hn3 : 3 ≤ n) :
    toZ ((graphSystem n hn φ (Fin 1) 4).move (fun k => ringRotation n hn (fr k)) pc j
      (.step (fwd ((pc j).1 + fr j) (n - 1)))) = x - 1 := by
  have ht : toZ (fwd ((pc j).1 + fr j) (n - 1) - fr j) = x - 1 := by
    rw [toZ_target, hx, cast_pred (by omega)]; ring
  have hadj : (RingGraph n).Adj (pc j).1 (fwd ((pc j).1 + fr j) (n - 1) - fr j) :=
    adj_of_toZ' hn (by rw [ht, hx]; ring)
  show toZ (if (RingGraph n).Adj (pc j).1 (fwd ((pc j).1 + fr j) (n - 1) - fr j)
    then fwd ((pc j).1 + fr j) (n - 1) - fr j else (pc j).1) = _
  rw [ite_eq_left hadj, ht]

/-- An activated robot that steps to the node `1` of its rotation frame (its right
neighbour) ends one node to the right. -/
lemma move_right_pos {n : ℕ} (hn : 2 ≤ n) {φ : ℕ} (fr : Fin 4 → Fin n)
    (pc : Fin 4 → Fin n × Fin 1) (j : Fin 4) {x : ZMod n} (hx : toZ (pc j).1 = x) :
    toZ ((graphSystem n hn φ (Fin 1) 4).move (fun k => ringRotation n hn (fr k)) pc j
      (.step (fwd ((pc j).1 + fr j) 1))) = x + 1 := by
  have ht : toZ (fwd ((pc j).1 + fr j) 1 - fr j) = x + 1 := by
    rw [toZ_target, hx]; simp
  have hadj : (RingGraph n).Adj (pc j).1 (fwd ((pc j).1 + fr j) 1 - fr j) :=
    adj_of_toZ hn (by rw [ht, hx]; ring)
  show toZ (if (RingGraph n).Adj (pc j).1 (fwd ((pc j).1 + fr j) 1 - fr j)
    then fwd ((pc j).1 + fr j) 1 - fr j else (pc j).1) = _
  rw [ite_eq_left hadj, ht]

/-- **One round.**  If the robots stand on the nodes of a configuration that fits, then after
the round of the activated robot `i0` (rotation frames, coin `b`) they stand on the nodes of
`Conf.step`. -/
lemma round_pos {n : ℕ} (hn : 2 ≤ n) {φ : ℕ} (hφ : n ≤ φ) (c : Conf n) (hf : c.Fits)
    (cf : RingConfig n hn φ 1 1 rule4cProgram.robots)
    (hcf : ∀ j : Fin 4, toZ (cf j).1.1 = c.pos j) (i0 : Fin 4) (fr : Fin 4 → Fin n)
    (b : Bool) (j : Fin 4) :
    toZ ((rule4cProgram.roundStep n hn φ ({i0} : Set (Fin 4))
      (fun k => ringRotation n hn (fr k)) (fun _ => b) cf j).1.1) = (c.step i0 b).pos j := by
  by_cases hj : j = i0
  swap
  · have hne : j ∉ ({i0} : Set (Fin 4)) := fun h => hj (Set.mem_singleton_iff.1 h)
    have : rule4cProgram.roundStep n hn φ ({i0} : Set (Fin 4))
        (fun k => ringRotation n hn (fr k)) (fun _ => b) cf j = cf j := by
      unfold GraphRobotRandomizedProgram.roundStep
      split
      · exact absurd ‹_› hne
      · rfl
    rw [this, hcf, step_pos_ne c i0 b hj]
  subst hj
  have hn4 : 4 ≤ n := by unfold Conf.Fits at hf; omega
  set v := (graphSystem n hn φ (Fin 1) 4).look
      (fun k => ringRotation n hn (fr k)) (fun k => (cf k).1) j with hv
  have hocc : ∀ x, occ v x = true ↔ ∃ k, toZ x = c.pos k + toZ (fr j) := by
    intro x
    rw [hv, occ_look hn hφ fr (fun k => (cf k).1) j x]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hk' : toZ (cf k).1.1 = toZ (x - fr j) := congrArg toZ hk
      rw [toZ_sub, hcf] at hk'
      linear_combination -hk'
    · rintro ⟨k, hk⟩
      refine ⟨k, toZ_inj ?_⟩
      show toZ (cf k).1.1 = toZ (x - fr j)
      rw [toZ_sub, hcf]
      linear_combination -hk
  have horig : toZ v.origin = c.pos j + toZ (fr j) := by
    exact (toZ_add (cf j).1.1 (fr j)).trans (by rw [hcf])
  have hr : rule4c (localGaps v) 0 = rule4c c.g j := by
    rw [localGaps_eq hf v _ hocc j horig, rule4c_rotG]
  have hmove : (rule4cProgram.roundStep n hn φ ({j} : Set (Fin 4))
      (fun k => ringRotation n hn (fr k)) (fun _ => b) cf j).1.1 =
      (graphSystem n hn φ (Fin 1) 4).move (fun k => ringRotation n hn (fr k))
        (fun k => (cf k).1) j (rule4cProgram.compute n (cf j).2 v b).2.2 := by
    unfold GraphRobotRandomizedProgram.roundStep
    split
    · rfl
    · exact absurd (Set.mem_singleton j) ‹_›
  rw [hmove]
  cases b with
  | false =>
    rw [step_false]
    exact hcf j
  | true =>
    rcases hrule : rule4c c.g j with _ | ⟨_ | _⟩
    · rw [step_none c j true hrule]
      simp only [rule4cProgram, hr, hrule, ite_true]
      exact hcf j
    · have hpos := pos_of_applies (applies_of_rule4c hrule) (prevIdx j)
      rw [step_left hrule hpos, pos_moveLeft c j hpos j, ite_eq_left rfl]
      simp only [rule4cProgram, hr, hrule, ite_true]
      exact move_left_pos hn fr (fun k => (cf k).1) j (hcf j) (by omega)
    · have hpos := pos_of_applies (applies_of_rule4c hrule) j
      rw [step_right hrule hpos, pos_moveRight c j hpos j, ite_eq_left rfl]
      simp only [rule4cProgram, hr, hrule, ite_true]
      exact move_right_pos hn fr (fun k => (cf k).1) j (hcf j)
/-- **T3, the bridge to `Conf.step`.**  On the ring of `n` nodes with the whole ring visible
(`n ≤ φ`), from a start `cf0` whose robot `i` stands on `Conf.pos c₀ i` of a configuration `c₀`
that fits the ring, the randomized run of `rule4cProgram` under the sequential adversary of the
computation `comp` (any rotation frames) with the computation's coins puts every robot `i`, at
every round `t`, on the node `Conf.pos (comp.conf t) i`. -/
theorem rule4c_bridge (n : ℕ) (hn : 2 ≤ n) (φ : ℕ) (hφ : n ≤ φ) (c₀ : Conf n)
    (hfit : c₀.Fits) (comp : Computation n c₀) (rot : ℕ → Fin 4 → Fin n)
    (cf0 : RingConfig n hn φ 1 1 rule4cProgram.robots)
    (hcf0 : ∀ i : Fin 4, ((Fin.val (n := n) (cf0 i).1.1 : ℕ) : ZMod n) = c₀.pos i) :
    ∀ (t : ℕ) (i : Fin 4),
      ((Fin.val (n := n)
          (rule4cProgram.randomizedRun n hn φ (seqAdversary n hn φ comp.robot rot) cf0
            (fun t _ => comp.coin t) t i).1.1 : ℕ) : ZMod n) = (comp.conf t).pos i := by
  have key : ∀ t, (comp.conf t).Fits ∧ ∀ i : Fin 4,
      toZ ((rule4cProgram.randomizedRun n hn φ (seqAdversary n hn φ comp.robot rot) cf0
        (fun t _ => comp.coin t) t i).1.1) = (comp.conf t).pos i := by
    intro t
    induction t with
    | zero =>
      rw [comp.start]
      exact ⟨hfit, fun i => hcf0 i⟩
    | succ t ih =>
      obtain ⟨hf, hp⟩ := ih
      rw [comp.step t]
      refine ⟨step_fits hf _ _, fun i => ?_⟩
      rw [GraphRobotRandomizedProgram.randomizedRun_succ]
      exact round_pos hn hφ (comp.conf t) hf _ hp (comp.robot t) (rot t) (comp.coin t) i
  intro t i
  exact (key t).2 i

end MobilityMatters.Assemble.GraphRobots.RandomizedRule4c
