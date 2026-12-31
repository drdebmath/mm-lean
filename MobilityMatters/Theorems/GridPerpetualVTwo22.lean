module

public import MobilityMatters.Theorems.GridPerpetualVOne32

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# `V^two_22`: two robots with two colours explore every grid perpetually (`φ = 2`, chirality)

Linkage (audit task 328): class (a), a proof of generated rows, in the generated model
`model_grid_fsync_perpetual_chirality_phi2`.  The bridge is
`Survey/ExplorationLuminous/GeneratedGridPerpetualVTwo22.lean` (`vTwo22_admitted` from
`vTwo22_solves`): `result_chirality_phi2`
(`obligation_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_0`, record
`exploration-luminous/grid-fsync-perpetual-chirality-phi2/result/Bramas2023Chirality#3af1ab4f8a990b25e8670a6154474d06966a1e0503bcd7204e97264fbeb7d601`)
and `optimal_colours_chirality_phi2` (record
`exploration-luminous/grid-fsync-perpetual-chirality-phi2/optimality/colours`).  Also class (b):
imported by `GridPerpetualVTwo13.lean` and `GridPerpetualTwoColourTable.lean` (`sig`,
`nbr_sig`, `sig_lt`).  Reachable (root import).

The algorithm `V^two_22` of Bramas, Lafourcade and Devismes ([Bramas2023Chirality], §5.1,
Figs. 12–22), on the grid model of `Assemble/LuminousGridPerpetual.lean` (`φ = 2`: the twelve
nodes at distance one or two, a common chirality, the canonical view is the least of the four
rotated copies, the scheduler's frames are rotations that realise it; FSYNC).

* **Colours**: `F = 0` (the follower), `L = 1` (the leader).
* **The rule** (`Rv`): the robot locates the other robot in its view (`robIdx`), turns the view
  so that the other robot sits at a canonical node (`(-1, 0)` at distance one, `(-2, 0)` at
  distance two, `(-1, 1)` on a diagonal), and applies the first fitting picture of the table
  `pats` (each picture: the colours, the nodes that must be walls, the nodes that must be empty);
  the move is turned back.  The pictures are the paper's Figs. 14–22, transcribed by
  `search/grid-perpetual/vtwo22.py` (the paper's pictures, matched in every rotation) and
  `vtwo22canon.py` (this form; same moves on every view reached).
* **One correction**: as transcribed, the paper's rules never visit the centre of the `3 × 3`
  grid, from any start of two robots at distance at most two (the leader turns left at every
  corner and the pair circles the border).  Two rules for two leaders `L`, which never meet on
  another grid, fix it (`P1`, `P2`): on the `3 × 3` grid a leader sits on the centre and the
  other circles around it.
* **Starts** (the model designates one start per grid): on a grid with `m ≥ 4` rows, the leader
  on `(m - 3, 1)` and the follower on `(m - 1, 1)`; with `m ≤ 3 < n`, the same start turned by a
  quarter (`σ`); on the four grids with sides `2` and `3`, explicit starts.

**Frame independence** (`Rv_rot`): the rule is written relative to the other robot, so it
commutes with the rotations (a structural proof: `perm`, the rotation of the indices, and
`decide` only on the tables of twelve indices), and the step of the model is the step in the
world frame (`stepR2_world`).  With two robots at distance at most two (`Valid`), that step is
`nextS`, which reads only the colours, the relative position and the walls (`Tw`, `bitsOf`).

**The walk** (`m ≥ 4` rows, `n ≥ 2` columns): the columns are the lanes.  Eastwards from column
`1`: an odd column is climbed with the robots two apart (`U2`), followed by a right turn at the
top (`RT`); an even column is descended with the robots adjacent (`D1`), followed by a left turn
at the bottom (`LB`); the last column ends with a corner (`C21`, Fig. 21, or `C19`, Fig. 19)
that swaps the roles.  The way back westwards is the image of the way out by the half turn `ψ`
of the grid (`ψ = σ ∘ σ`, `tour_sigma`), and ends in column `0` with the corner that leads to
the start again.  Each step is a `decide` on the finitely many wall patterns it can see.
-/

namespace MobilityMatters.Theorems.GridPerpetualVTwo22

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG)
open MobilityMatters.Assemble.LuminousGridVariants (rots moveG offs hat cellAt)
open MobilityMatters.Assemble.LuminousGridPerpetual

/-! ## Views on the twelve indices -/

/-- What the rule distinguishes in a node: a wall, an empty node, one robot `F`, one robot `L`,
anything else. -/
inductive Cls where
  | wall
  | emp
  | robF
  | robL
  | robX
  deriving DecidableEq

/-- The class of a content (two colours). -/
def cls : GCell → Cls
  | .wall => .wall
  | .node l => if l = [0, 0] then .emp else if l = [1, 0] then .robF
    else if l = [0, 1] then .robL else .robX

def isRob : Cls → Bool
  | .robF => true
  | .robL => true
  | .robX => true
  | _ => false

/-- A view: the classes of the twelve nodes, in the order of `offs`. -/
abbrev V12 := Fin 12 → Cls

/-- The offsets, as a function of the index. -/
def offsF (i : Fin 12) : ℤ × ℤ := offs.get ⟨i.val, by have := i.isLt; simp [offs]⟩

/-- The rotation by a quarter turn, on the indices. -/
def r1 : Fin 12 → Fin 12 := ![7, 3, 6, 10, 0, 2, 9, 11, 1, 5, 8, 4]

/-- The rotation `rot k`, on the indices. -/
def perm (k : Dir) (i : Fin 12) : Fin 12 := r1^[k.val] i

lemma hat_perm : ∀ (k : Dir) (i : Fin 12), hat (rot k) (offsF i) = offsF (perm k i) := by
  decide +kernel

lemma perm_perm : ∀ (a b : Dir) (i : Fin 12), perm a (perm b i) = perm (b + a) i := by
  decide +kernel

lemma perm_inv : ∀ (a : Dir) (i : Fin 12), perm a (perm (-a) i) = i := by decide +kernel

lemma perm_inj (a : Dir) {i j : Fin 12} (h : perm a i = perm a j) : i = j := by
  have h1 := perm_inv (-a) i
  have h2 := perm_inv (-a) j
  rw [neg_neg] at h1 h2
  rw [← h1, ← h2, h]

/-- The class of a relative position: `0` at distance one, `1` at distance two in a line, `2` on
a diagonal. -/
def clsOf : Fin 12 → Fin 3 := ![1, 2, 0, 2, 1, 0, 0, 1, 2, 0, 2, 1]

/-- The canonical index of each class: `(-1, 0)`, `(-2, 0)`, `(-1, 1)`. -/
def canon : Fin 3 → Fin 12 := ![2, 0, 3]

/-- The rotation that brings the canonical index of the class to the index. -/
def dirOf : Fin 12 → Dir := ![0, 3, 0, 0, 3, 3, 1, 1, 2, 2, 1, 2]

lemma dirOf_spec : ∀ j : Fin 12, perm (dirOf j) (canon (clsOf j)) = j := by decide +kernel
lemma clsOf_perm : ∀ (a : Dir) (i : Fin 12), clsOf (perm a i) = clsOf i := by decide +kernel
lemma dirOf_perm : ∀ (a : Dir) (i : Fin 12), dirOf (perm a i) = dirOf i + a := by decide +kernel

/-! ## The rule -/

/-- A picture of the paper, in the canonical frame: the robot's colour, the class of the other
robot's position and its content, the nodes that must be walls, the nodes that must be empty,
the new colour and the move. -/
structure Pat where
  own : Fin 2
  cl : Fin 3
  oc : Cls
  ws : List (Fin 12)
  es : List (Fin 12)
  col : Fin 2
  mv : Move

/-- **The pictures of `V^two_22`** (Figs. 14–22 of [Bramas2023Chirality], turned so that the
other robot is at the canonical index), and the two pictures `P1`, `P2` for the `3 × 3` grid.
Directions: `0` north, `1` east, `2` south, `3` west. -/
def pats : List Pat := [
  -- 19b
  ⟨0, 0, .robF, [3, 6, 8, 9, 10], [0, 1, 5], 0, .step 3⟩,
  -- 19c
  ⟨0, 0, .robF, [0, 1, 5, 8], [3, 6, 9, 10], 1, .step 1⟩,
  -- 15b
  ⟨0, 0, .robL, [], [3, 6], 0, .step 0⟩,
  -- 21b
  ⟨0, 1, .robF, [3, 6, 10], [1, 2, 5, 8, 9], 1, .step 3⟩,
  -- 21c
  ⟨0, 1, .robF, [1, 5, 8, 9, 10], [2, 3, 6], 0, .step 1⟩,
  -- 15a
  ⟨0, 1, .robL, [], [2], 0, .step 0⟩,
  -- 17a
  ⟨0, 2, .robL, [0], [1, 2, 5, 6, 8, 9, 10, 11], 0, .step 0⟩,
  -- 17c
  ⟨0, 2, .robL, [1, 5, 8], [2, 6, 7, 9, 10], 0, .step 0⟩,
  -- 18b
  ⟨0, 2, .robL, [8, 9, 10], [2, 6], 0, .step 1⟩,
  -- 14b
  ⟨1, 0, .robF, [], [1, 3, 5, 6, 8, 9, 10], 1, .step 2⟩,
  -- 14d
  ⟨1, 0, .robF, [3, 6, 10], [1, 5, 8, 9, 11], 1, .step 2⟩,
  -- 16b
  ⟨1, 0, .robF, [8, 9, 10], [0, 1, 3, 5, 6], 1, .step 1⟩,
  -- 18a
  ⟨1, 0, .robF, [1, 5, 8], [3, 6], 1, .step 1⟩,
  -- 19a
  ⟨1, 0, .robF, [3, 6, 10, 11], [1, 5, 8, 9], 0, .step 2⟩,
  -- 22a
  ⟨1, 0, .robF, [3, 6, 8, 9, 10], [0, 1, 5], 1, .step 3⟩,
  -- 22b
  ⟨1, 0, .robF, [0, 8, 9, 10], [1, 3, 5, 6], 1, .step 3⟩,
  -- P1 (the `3 × 3` grid)
  ⟨1, 0, .robL, [9], [], 1, .step 3⟩,
  -- 14a
  ⟨1, 1, .robF, [], [1, 2, 3, 5, 6, 8, 9, 10], 1, .step 2⟩,
  -- 14c
  ⟨1, 1, .robF, [1, 5, 8], [2, 3, 6, 9, 10, 11], 1, .step 2⟩,
  -- 16a
  ⟨1, 1, .robF, [8, 9, 10], [1, 2, 3, 5, 6], 1, .step 3⟩,
  -- 21a
  ⟨1, 1, .robF, [1, 5, 8, 11], [2, 3, 6, 9, 10], 0, .step 2⟩,
  -- 17b
  ⟨1, 2, .robF, [8, 9, 10], [0, 2, 6, 7], 1, .step 0⟩,
  -- 18c
  ⟨1, 2, .robF, [0], [2, 6, 9, 10], 1, .step 2⟩,
  -- 22c
  ⟨1, 2, .robF, [0, 1, 5, 7, 8, 9, 10], [2, 6], 1, .step 1⟩,
  -- P2 (the `3 × 3` grid)
  ⟨1, 2, .robL, [5, 9], [], 1, .step 0⟩]

/-- A picture fits the view (turned to the canonical frame). -/
def fits (own : Fin 2) (c : Fin 3) (v : V12) (r : Pat) : Bool :=
  r.own == own && r.cl == c && v (canon c) == r.oc && r.ws.all (fun i => v i == .wall) &&
    r.es.all (fun i => v i == .emp)

/-- The rule in the canonical frame: the first fitting picture; none: stay. -/
def Rcore (own : Fin 2) (c : Fin 3) (v : V12) : Fin 2 × Move :=
  match pats.find? (fits own c v) with
  | some r => (r.col, r.mv)
  | none => (own, .stay)

/-- The index `i` holds the only robot of the view. -/
def onlyRob (g : V12) (i : Fin 12) : Bool :=
  isRob (g i) && (List.finRange 12).all (fun j => j == i || !isRob (g j))

/-- The position of the other robot, if the view holds exactly one robot. -/
def robIdx (g : V12) : Option (Fin 12) := (List.finRange 12).find? (onlyRob g)

/-- A move turned by `rot k`. -/
def mvRot (k : Dir) : Move → Move
  | .stay => .stay
  | .step d => .step (rot k d)

/-- **The rule of `V^two_22`** on a view: locate the other robot, turn the view to the canonical
frame, apply `Rcore`, turn the move back. -/
def Rv (own : Fin 2) (g : V12) : Fin 2 × Move :=
  match robIdx g with
  | none => (own, .stay)
  | some j =>
    let a := Rcore own (clsOf j) (fun i => g (perm (dirOf j) i))
    (a.1, mvRot (dirOf j) a.2)

/-! ## Frame independence -/

lemma find_unique {P : Fin 12 → Bool} {i : Fin 12} (hi : P i = true)
    (hu : ∀ j, P j = true → j = i) : (List.finRange 12).find? P = some i := by
  cases h : (List.finRange 12).find? P with
  | none =>
    have := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp_all
  | some j =>
    have := List.find?_some h
    rw [hu j this]

lemma find_none {P : Fin 12 → Bool} (hn : ∀ j, P j = false) :
    (List.finRange 12).find? P = none := by
  apply List.find?_eq_none.mpr
  intro j _
  simp [hn j]

lemma onlyRob_iff (g : V12) (i : Fin 12) :
    onlyRob g i = true ↔ isRob (g i) = true ∧ ∀ j, j ≠ i → isRob (g j) = false := by
  unfold onlyRob
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => (h2 j).resolve_left hj⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    by_cases hj : j = i
    · exact Or.inl hj
    · exact Or.inr (h2 j hj)

lemma onlyRob_unique {g : V12} {i j : Fin 12} (hi : onlyRob g i = true)
    (hj : onlyRob g j = true) : j = i := by
  rw [onlyRob_iff] at hi hj
  by_contra h
  have := hi.2 j h
  rw [hj.1] at this
  exact Bool.noConfusion this

lemma onlyRob_perm (g : V12) (a : Dir) (i : Fin 12) :
    onlyRob (fun x => g (perm a x)) i = onlyRob g (perm a i) := by
  apply Bool.eq_iff_iff.mpr
  rw [onlyRob_iff, onlyRob_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    have := h2 (perm (-a) j) (fun e => hj (by rw [← e, perm_inv]))
    rwa [perm_inv] at this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => h2 _ (fun e => hj (perm_inj a e))⟩

lemma robIdx_perm (g : V12) (a : Dir) :
    robIdx (fun x => g (perm a x)) = (robIdx g).map (perm (-a)) := by
  unfold robIdx
  cases h : (List.finRange 12).find? (onlyRob g) with
  | none =>
    apply find_none
    intro j
    rw [onlyRob_perm]
    cases hj : onlyRob g (perm a j)
    · rfl
    · have := List.find?_eq_none.mp h (perm a j) (List.mem_finRange _)
      simp_all
  | some i =>
    have hi := List.find?_some h
    simp only [Option.map_some]
    apply find_unique
    · rw [onlyRob_perm, perm_inv]; exact hi
    · intro j hj
      rw [onlyRob_perm] at hj
      have := onlyRob_unique hi hj
      rw [← this, perm_perm]
      rw [add_neg_cancel]
      generalize j = x
      revert x; decide

/-- A move read through a frame. -/
def mvMap (ρ : Dir → Dir) (a : Fin 2 × Move) : Fin 2 × Move :=
  (a.1, match a.2 with
    | .stay => .stay
    | .step d => .step (ρ d))

lemma rot_rot : ∀ a b d : Dir, rot a (rot b d) = rot (b + a) d := by decide

/-- **The rule commutes with the rotations.** -/
theorem Rv_rot (own : Fin 2) (g : V12) (a : Dir) :
    mvMap (rot a) (Rv own (fun x => g (perm a x))) = Rv own g := by
  unfold Rv
  rw [robIdx_perm]
  cases h : robIdx g with
  | none => rfl
  | some j =>
    simp only [Option.map_some]
    have hd : dirOf j = dirOf (perm (-a) j) + a := by
      rw [← dirOf_perm, perm_inv]
    have hc : clsOf (perm (-a) j) = clsOf j := by
      rw [← clsOf_perm a, perm_inv]
    have hv : (fun i => g (perm a (perm (dirOf (perm (-a) j)) i))) =
        fun i => g (perm (dirOf j) i) := by
      funext i
      rw [perm_perm, hd]
    rw [hc, hv]
    unfold mvMap mvRot
    cases (Rcore own (clsOf j) fun i => g (perm (dirOf j) i)).2 with
    | stay => rfl
    | step d => simp only [rot_rot, ← hd]

/-! ## The step of the model in the world frame -/

/-- The view read off a list of twelve contents. -/
def g12 (l : List GCell) : V12 := fun i => cls (at2 l i.val)

/-- The view of the node `p` in the world frame. -/
def gWorld {r : ℕ} (m n : ℕ) (c : GConfig 2 r) (p : ℕ × ℕ) : V12 := fun i =>
  cls (cellAt m n c ((p.1 : ℤ) + (offsF i).1) ((p.2 : ℤ) + (offsF i).2))

lemma at2_copy2 {r : ℕ} (m n : ℕ) (c : GConfig 2 r) (p : ℕ × ℕ) (ρ : Dir → Dir) (i : Fin 12) :
    at2 (copy2 m n c p ρ) i.val =
      cellAt m n c ((p.1 : ℤ) + (hat ρ (offsF i)).1) ((p.2 : ℤ) + (hat ρ (offsF i)).2) := by
  unfold at2 copy2 offsF
  rw [List.getElem?_map]
  have h : offs[i.val]? = some (offs.get ⟨i.val, by have := i.isLt; simp [offs]⟩) := by
    simp
  rw [h]
  rfl

lemma g12_copy2 {r : ℕ} (m n : ℕ) (c : GConfig 2 r) (p : ℕ × ℕ) (k : Dir) :
    g12 (copy2 m n c p (rot k)) = fun i => gWorld m n c p (perm k i) := by
  funext i
  unfold g12 gWorld
  rw [at2_copy2, hat_perm]

/-- The robot after its move, the frame turned into the action. -/
lemma moveG_mvMap (m n : ℕ) (pos : ℕ × ℕ) (a : Fin 2 × Move) (ρ : Dir → Dir) :
    moveG m n pos a ρ = moveG m n pos (mvMap ρ a) id := by
  obtain ⟨c, mv⟩ := a
  cases mv <;> rfl

/-- **The step in the world frame**: every robot applies `Rv` to its view in the world. -/
def wstep (m n : ℕ) (c : GConfig 2 2) : GConfig 2 2 := fun i =>
  moveG m n (c i).pos (Rv (c i).col (gWorld m n c (c i).pos)) id

/-- **Frame independence**: the move of a robot in the world, under any rotation that realises
its canonical view, is the move of the rule on its view in the world. -/
lemma world_move (m n : ℕ) (c : GConfig 2 2) (p : ℕ × ℕ) (own : Fin 2) (ρ : Dir → Dir)
    (hρ : ρ ∈ rots) (hreal : copy2 m n c p ρ = canon2R m n c p) :
    moveG m n p (Rv own (g12 (canon2R m n c p))) ρ = moveG m n p (Rv own (gWorld m n c p)) id := by
  obtain ⟨k, rfl⟩ := MobilityMatters.Theorems.GridPerpetualVOne32.rots_rot hρ
  rw [← hreal, g12_copy2, moveG_mvMap, Rv_rot]

/-! ## Two robots: the step read on the colours, the relative position and the walls -/

/-- **Two robots**: robot `0` on `p` with colour `a`, robot `1` on `q` with colour `b`. -/
structure St where
  p : ℕ × ℕ
  a : Fin 2
  q : ℕ × ℕ
  b : Fin 2
  deriving DecidableEq

def cfg (s : St) : GConfig 2 2 := fun i => if i = 0 then ⟨s.p, s.a⟩ else ⟨s.q, s.b⟩

/-- The two robots exchanged. -/
def swap (s : St) : St := ⟨s.q, s.b, s.p, s.a⟩

/-- The walls around a node: how many rows above (at most two), below, columns on the left, on
the right. -/
abbrev Bits := Fin 3 × Fin 3 × Fin 3 × Fin 3

def bitsOf (m n : ℕ) (p : ℕ × ℕ) : Bits :=
  (⟨min p.1 2, by omega⟩, ⟨min (m - 1 - p.1) 2, by omega⟩, ⟨min p.2 2, by omega⟩,
    ⟨min (n - 1 - p.2) 2, by omega⟩)

/-- The node at the index `i` exists, for the walls `b`. -/
def inb (b : Bits) (i : Fin 12) : Bool :=
  decide (-(b.1.val : ℤ) ≤ (offsF i).1 ∧ (offsF i).1 ≤ b.2.1.val ∧
    -(b.2.2.1.val : ℤ) ≤ (offsF i).2 ∧ (offsF i).2 ≤ b.2.2.2.val)

/-- The robot's content of colour `oc`. -/
def robC (oc : Fin 2) : Cls := if oc = 0 then .robF else .robL

/-- The view of a robot that sees the other robot (colour `oc`) at the index `j`, with the walls
`b`. -/
def gW (j : Fin 12) (oc : Fin 2) (b : Bits) : V12 := fun i =>
  if i = j then robC oc else if inb b i then .emp else .wall

/-- **The rule on two robots**: colour, relative position of the other robot, its colour, walls. -/
def Tw (own : Fin 2) (j : Fin 12) (oc : Fin 2) (b : Bits) : Fin 2 × Move := Rv own (gW j oc b)

/-- The index of the relative position of `q` seen from `p`, if it is in the view. -/
def relIdx (p q : ℕ × ℕ) : Option (Fin 12) :=
  (List.finRange 12).find? (fun i =>
    decide ((q.1 : ℤ) = p.1 + (offsF i).1 ∧ (q.2 : ℤ) = p.2 + (offsF i).2))

/-- The move of the robot on `p` (colour `a`) that sees the other robot on `q` (colour `b`). -/
def robMove (m n : ℕ) (p : ℕ × ℕ) (a : Fin 2) (q : ℕ × ℕ) (b : Fin 2) : GBot 2 :=
  match relIdx p q with
  | none => ⟨p, a⟩
  | some j => moveG m n p (Tw a j b (bitsOf m n p)) id

/-- **One round of two robots.** -/
def nextS (m n : ℕ) (s : St) : St :=
  ⟨(robMove m n s.p s.a s.q s.b).pos, (robMove m n s.p s.a s.q s.b).col,
    (robMove m n s.q s.b s.p s.a).pos, (robMove m n s.q s.b s.p s.a).col⟩

lemma nextS_swap (m n : ℕ) (s : St) : nextS m n (swap s) = swap (nextS m n s) := rfl

lemma iter_swap (m n k : ℕ) (s : St) : (nextS m n)^[k] (swap s) = swap ((nextS m n)^[k] s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, nextS_swap, ih]

lemma swap_swap (s : St) : swap (swap s) = s := rfl

/-- **The two robots are on the grid, and each sees the other.** -/
def Valid (m n : ℕ) (s : St) : Prop :=
  s.p.1 < m ∧ s.p.2 < n ∧ s.q.1 < m ∧ s.q.2 < n ∧ (relIdx s.p s.q).isSome

instance (m n : ℕ) (s : St) : Decidable (Valid m n s) := by unfold Valid; infer_instance

lemma offsF_inj : ∀ i j : Fin 12, offsF i = offsF j → i = j := by decide +kernel
lemma offsF_ne : ∀ i : Fin 12, offsF i ≠ (0, 0) := by decide +kernel
lemma offsF_neg : ∀ i : Fin 12, offsF (perm 2 i) = (-(offsF i).1, -(offsF i).2) := by
  decide +kernel
lemma offsF_bd : ∀ i : Fin 12, -2 ≤ (offsF i).1 ∧ (offsF i).1 ≤ 2 ∧ -2 ≤ (offsF i).2 ∧
    (offsF i).2 ≤ 2 := by decide +kernel

lemma relIdx_eq {p q : ℕ × ℕ} {j : Fin 12} (h1 : (q.1 : ℤ) = p.1 + (offsF j).1)
    (h2 : (q.2 : ℤ) = p.2 + (offsF j).2) : relIdx p q = some j := by
  apply find_unique
  · simp [h1, h2]
  · intro i hi
    simp only [decide_eq_true_eq] at hi
    apply offsF_inj
    apply Prod.ext <;> omega

lemma relIdx_spec {p q : ℕ × ℕ} {j : Fin 12} (h : relIdx p q = some j) :
    (q.1 : ℤ) = p.1 + (offsF j).1 ∧ (q.2 : ℤ) = p.2 + (offsF j).2 := by
  have := List.find?_some h
  simpa using this

lemma relIdx_symm {p q : ℕ × ℕ} {j : Fin 12} (h : relIdx p q = some j) :
    relIdx q p = some (perm 2 j) := by
  obtain ⟨h1, h2⟩ := relIdx_spec h
  apply relIdx_eq <;> rw [offsF_neg] <;> simp only <;> omega

lemma valid_swap {m n : ℕ} {s : St} (h : Valid m n s) : Valid m n (swap s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h3, h4, h1, h2, ?_⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h5
  show (relIdx s.q s.p).isSome
  rw [relIdx_symm hj]; rfl

lemma content_cfg (s : St) (z : ℕ × ℕ) :
    contentG (cfg s) z = .node [(if s.p = z ∧ s.a = 0 then 1 else 0) +
      (if s.q = z ∧ s.b = 0 then 1 else 0), (if s.p = z ∧ s.a = 1 then 1 else 0) +
      (if s.q = z ∧ s.b = 1 then 1 else 0)] := by
  unfold contentG
  simp only [List.ofFn_succ, List.ofFn_zero,
    MobilityMatters.Theorems.GridPerpetualVOne32.countG_two, cfg]
  rfl

lemma content_swap (s : St) : contentG (cfg (swap s)) = contentG (cfg s) := by
  funext z
  rw [content_cfg, content_cfg]
  simp only [swap]
  congr 1
  simp only [List.cons.injEq]
  exact ⟨Nat.add_comm _ _, Nat.add_comm _ _, trivial⟩

lemma gWorld_swap (m n : ℕ) (s : St) : gWorld m n (cfg (swap s)) = gWorld m n (cfg s) := by
  funext p i
  unfold gWorld cellAt
  rw [content_swap]

lemma inb_iff (m n : ℕ) (p : ℕ × ℕ) (hp1 : p.1 < m) (hp2 : p.2 < n) (i : Fin 12) :
    inb (bitsOf m n p) i = true ↔ (0 ≤ (p.1 : ℤ) + (offsF i).1 ∧ (p.1 : ℤ) + (offsF i).1 < m ∧
      0 ≤ (p.2 : ℤ) + (offsF i).2 ∧ (p.2 : ℤ) + (offsF i).2 < n) := by
  unfold inb
  rw [decide_eq_true_iff]
  have hb := offsF_bd i
  generalize offsF i = o at hb ⊢
  obtain ⟨x, y⟩ := o
  simp only [bitsOf] at hb ⊢
  have h1 : ((min p.1 2 : ℕ) : ℤ) = min (p.1 : ℤ) 2 := by push_cast; rfl
  have h2 : ((min (m - 1 - p.1) 2 : ℕ) : ℤ) = min ((m : ℤ) - 1 - p.1) 2 := by
    rw [Nat.cast_min]; congr 1; omega
  have h3 : ((min p.2 2 : ℕ) : ℤ) = min (p.2 : ℤ) 2 := by push_cast; rfl
  have h4 : ((min (n - 1 - p.2) 2 : ℕ) : ℤ) = min ((n : ℤ) - 1 - p.2) 2 := by
    rw [Nat.cast_min]; congr 1; omega
  rw [h1, h2, h3, h4]
  constructor <;> intro h <;> omega

lemma cls_robC (oc : Fin 2) :
    cls (.node [(if oc = 0 then 1 else 0), (if oc = 1 then 1 else 0)]) = robC oc := by
  fin_cases oc <;> rfl

/-- **The view of robot `0`**: the other robot at its relative index, walls where the grid
ends. -/
lemma gWorld_cfg (m n : ℕ) (s : St) (hp1 : s.p.1 < m) (hp2 : s.p.2 < n) (hq1 : s.q.1 < m)
    (hq2 : s.q.2 < n) (j : Fin 12)
    (hj : relIdx s.p s.q = some j) : gWorld m n (cfg s) s.p = gW j s.b (bitsOf m n s.p) := by
  obtain ⟨e1, e2⟩ := relIdx_spec hj
  funext i
  unfold gWorld gW cellAt
  have hne0 := offsF_ne i
  by_cases hij : i = j
  · subst hij
    have hin : 0 ≤ (s.p.1 : ℤ) + (offsF i).1 ∧ (s.p.1 : ℤ) + (offsF i).1 < m ∧
        0 ≤ (s.p.2 : ℤ) + (offsF i).2 ∧ (s.p.2 : ℤ) + (offsF i).2 < n := by omega
    rw [ite_eq_left hin, ite_eq_left rfl, content_cfg]
    have hz : (((s.p.1 : ℤ) + (offsF i).1).toNat, ((s.p.2 : ℤ) + (offsF i).2).toNat) = s.q := by
      apply Prod.ext <;> simp only <;> omega
    have hpq : s.p ≠ s.q := by
      intro h
      apply hne0
      rw [← h] at e1 e2
      apply Prod.ext <;> simp only <;> omega
    rw [hz]
    simp only [hpq, false_and, ↓reduceIte, true_and, zero_add]
    exact cls_robC s.b
  · rw [ite_eq_right hij]
    by_cases hin : 0 ≤ (s.p.1 : ℤ) + (offsF i).1 ∧ (s.p.1 : ℤ) + (offsF i).1 < m ∧
        0 ≤ (s.p.2 : ℤ) + (offsF i).2 ∧ (s.p.2 : ℤ) + (offsF i).2 < n
    · rw [ite_eq_left hin, ite_eq_left ((inb_iff m n s.p hp1 hp2 i).mpr hin), content_cfg]
      have hzp : s.p ≠ (((s.p.1 : ℤ) + (offsF i).1).toNat, ((s.p.2 : ℤ) + (offsF i).2).toNat) := by
        intro h
        apply hne0
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        apply Prod.ext <;> simp only <;> omega
      have hzq : s.q ≠ (((s.p.1 : ℤ) + (offsF i).1).toNat, ((s.p.2 : ℤ) + (offsF i).2).toNat) := by
        intro h
        apply hij
        apply offsF_inj
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        apply Prod.ext <;> omega
      simp only [hzp, hzq, false_and, ↓reduceIte]
      rfl
    · rw [ite_eq_right hin]
      have : inb (bitsOf m n s.p) i = false := by
        cases h : inb (bitsOf m n s.p) i
        · rfl
        · exact absurd ((inb_iff m n s.p hp1 hp2 i).mp h) hin
      rw [this]
      rfl

/-- **One round of two robots in the world frame** is `nextS`. -/
theorem wstep_cfg (m n : ℕ) (s : St) (hv : Valid m n s) : wstep m n (cfg s) = cfg (nextS m n s) := by
  obtain ⟨hp1, hp2, hq1, hq2, hs⟩ := hv
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  have hj' := relIdx_symm hj
  funext i
  fin_cases i
  · show moveG m n s.p (Rv s.a (gWorld m n (cfg s) s.p)) id = _
    rw [gWorld_cfg m n s hp1 hp2 hq1 hq2 j hj]
    show _ = (⟨(robMove m n s.p s.a s.q s.b).pos, (robMove m n s.p s.a s.q s.b).col⟩ : GBot 2)
    unfold robMove
    rw [hj]
    rfl
  · show moveG m n s.q (Rv s.b (gWorld m n (cfg s) s.q)) id = _
    have := gWorld_cfg m n (swap s) hq1 hq2 hp1 hp2 _ hj'
    rw [gWorld_swap] at this
    change gWorld m n (cfg s) s.q = gW _ s.a (bitsOf m n s.q) at this
    rw [this]
    show _ = (⟨(robMove m n s.q s.b s.p s.a).pos, (robMove m n s.q s.b s.p s.a).col⟩ : GBot 2)
    unfold robMove
    rw [hj']
    rfl

/-! ## The quarter turn of the grid

`σ A B` sends the `A × B` grid onto the `B × A` grid, `(r, c) ↦ (B - 1 - c, r)` (a quarter turn
counterclockwise).  Since the rule commutes with the rotations, `nextS` commutes with `σ`
(`nextS_sigma`).  The half turn `ψ = σ B A ∘ σ A B` maps the `A × B` grid onto itself. -/

def sig (A B : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (B - 1 - x.2, x.1)

def sigS (A B : ℕ) (s : St) : St := ⟨sig A B s.p, s.a, sig A B s.q, s.b⟩

/-- The walls after the quarter turn. -/
def rotB (b : Bits) : Bits := (b.2.2.2, b.2.2.1, b.1, b.2.1)

lemma offsF_perm3 : ∀ i : Fin 12, offsF (perm 3 i) = (-(offsF i).2, (offsF i).1) := by
  decide +kernel

lemma inb_rot : ∀ (b : Bits) (i : Fin 12), inb (rotB b) (perm 3 i) = inb b i := by
  decide +kernel

lemma Tw_rot (own : Fin 2) (j : Fin 12) (oc : Fin 2) (b : Bits) :
    Tw own (perm 3 j) oc (rotB b) = mvMap (rot 3) (Tw own j oc b) := by
  unfold Tw
  rw [← Rv_rot own (gW (perm 3 j) oc (rotB b)) 3]
  congr 2
  funext i
  unfold gW
  rw [inb_rot]
  by_cases h : i = j
  · subst h; simp
  · have : perm 3 i ≠ perm 3 j := fun e => h (perm_inj 3 e)
    simp [h, this]

lemma bits_sig (A B : ℕ) (x : ℕ × ℕ) (h1 : x.1 < A) (h2 : x.2 < B) :
    bitsOf B A (sig A B x) = rotB (bitsOf A B x) := by
  obtain ⟨r, c⟩ := x
  simp only at h1 h2
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
    simp [bitsOf, sig, rotB] <;> omega

lemma relIdx_sig {A B : ℕ} {p q : ℕ × ℕ} {j : Fin 12} (hp : p.2 < B) (hq : q.2 < B)
    (h : relIdx p q = some j) : relIdx (sig A B p) (sig A B q) = some (perm 3 j) := by
  obtain ⟨h1, h2⟩ := relIdx_spec h
  apply relIdx_eq <;> rw [offsF_perm3] <;> simp only [sig] <;> omega

lemma nbr_sig (A B : ℕ) (x : ℕ × ℕ) (h1 : x.1 < A) (h2 : x.2 < B) (d : Dir) :
    nbrPos B A (sig A B x) (rot 3 d) = (nbrPos A B x d).map (sig A B) := by
  obtain ⟨r, c⟩ := x
  simp only at h1 h2
  fin_cases d <;> simp [nbrPos, sig, rot] <;> (repeat' split_ifs) <;>
    first | rfl | (exfalso; omega) | (simp only [Option.map_some, Option.map_none, sig,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq]; omega) | (simp [sig]; omega) |
      (dsimp only; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl)

lemma robMove_sig (A B : ℕ) (p q : ℕ × ℕ) (a b : Fin 2) (j : Fin 12) (hp1 : p.1 < A)
    (hp2 : p.2 < B) (hq2 : q.2 < B) (hj : relIdx p q = some j) :
    robMove B A (sig A B p) a (sig A B q) b =
      ⟨sig A B (robMove A B p a q b).pos, (robMove A B p a q b).col⟩ := by
  unfold robMove
  rw [hj, relIdx_sig hp2 hq2 hj]
  simp only
  rw [bits_sig A B p hp1 hp2, Tw_rot]
  generalize Tw a j b (bitsOf A B p) = t
  obtain ⟨c, mv⟩ := t
  cases mv with
  | stay => rfl
  | step d =>
    simp only [mvMap, moveG, id]
    rw [nbr_sig A B p hp1 hp2]
    cases nbrPos A B p d <;> rfl

lemma sig_lt (A B : ℕ) (x : ℕ × ℕ) (h1 : x.1 < A) (h2 : x.2 < B) :
    (sig A B x).1 < B ∧ (sig A B x).2 < A := by
  simp only [sig]; omega

lemma valid_sig {A B : ℕ} {s : St} (h : Valid A B s) : Valid B A (sigS A B s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h5
  refine ⟨(sig_lt A B _ h1 h2).1, (sig_lt A B _ h1 h2).2, (sig_lt A B _ h3 h4).1,
    (sig_lt A B _ h3 h4).2, ?_⟩
  show (relIdx (sig A B s.p) (sig A B s.q)).isSome
  rw [relIdx_sig h2 h4 hj]; rfl

/-- **`nextS` commutes with the quarter turn.** -/
theorem nextS_sigma {A B : ℕ} {s : St} (h : Valid A B s) :
    nextS B A (sigS A B s) = sigS A B (nextS A B s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h5
  unfold nextS sigS
  simp only
  rw [robMove_sig A B s.p s.q s.a s.b j h1 h2 h4 hj,
    robMove_sig A B s.q s.p s.b s.a _ h3 h4 h2 (relIdx_symm hj)]

lemma sigS_swap (A B : ℕ) (s : St) : sigS A B (swap s) = swap (sigS A B s) := rfl

/-! ## Tours

`Tour m n s t V`: from `s`, the run reaches `t` (or `t` with the robots exchanged), the two robots
see each other all along, and every node of `V` is occupied on the way. -/

def Occ (s : St) (v : ℕ × ℕ) : Prop := s.p = v ∨ s.q = v

def Tour (m n : ℕ) (s t : St) (V : ℕ × ℕ → Prop) : Prop :=
  ∃ k, ((nextS m n)^[k] s = t ∨ (nextS m n)^[k] s = swap t) ∧
    (∀ i ≤ k, Valid m n ((nextS m n)^[i] s)) ∧ ∀ v, V v → ∃ i ≤ k, Occ ((nextS m n)^[i] s) v

lemma occ_swap {s : St} {v : ℕ × ℕ} : Occ (swap s) v ↔ Occ s v := by
  unfold Occ swap; simp only; tauto

lemma valid_swap_iff {m n : ℕ} {s : St} : Valid m n (swap s) ↔ Valid m n s :=
  ⟨fun h => valid_swap h, fun h => valid_swap h⟩

lemma tour_swap_start {m n : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) :
    Tour m n (swap s) t V := by
  obtain ⟨k, hk, hv, hc⟩ := h
  refine ⟨k, ?_, fun i hi => ?_, fun v hv' => ?_⟩
  · rw [iter_swap]
    rcases hk with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [iter_swap]; exact valid_swap (hv i hi)
  · obtain ⟨i, hi, ho⟩ := hc v hv'
    exact ⟨i, hi, by rw [iter_swap]; exact occ_swap.mpr ho⟩

lemma tour_swap_end {m n : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) :
    Tour m n s (swap t) V := by
  obtain ⟨k, hk, hv, hc⟩ := h
  refine ⟨k, ?_, hv, hc⟩
  rcases hk with e | e
  · exact Or.inr (by rw [e]; rfl)
  · exact Or.inl e

lemma tour_mono {m n : ℕ} {s t : St} {V W : ℕ × ℕ → Prop} (h : Tour m n s t V)
    (hW : ∀ v, W v → V v) : Tour m n s t W := by
  obtain ⟨k, hk, hv, hc⟩ := h
  exact ⟨k, hk, hv, fun v hw => hc v (hW v hw)⟩

lemma tour_trans {m n : ℕ} {s t u : St} {V W : ℕ × ℕ → Prop} (h1 : Tour m n s t V)
    (h2 : Tour m n t u W) : Tour m n s u (fun v => V v ∨ W v) := by
  obtain ⟨k, hk, hv, hc⟩ := h1
  -- reduce to the case where the first tour ends exactly at `t`
  have h2' : Tour m n ((nextS m n)^[k] s) u W := by
    rcases hk with e | e
    · rw [e]; exact h2
    · rw [e]; exact tour_swap_start h2
  obtain ⟨l, hl, hw, hd⟩ := h2'
  refine ⟨l + k, ?_, fun i hi => ?_, fun v hvw => ?_⟩
  · rw [Function.iterate_add_apply]; exact hl
  · by_cases hik : i ≤ k
    · exact hv i hik
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
      rw [show k + i' = i' + k by omega, Function.iterate_add_apply]
      exact hw i' (by omega)
  · rcases hvw with hV | hW
    · obtain ⟨i, hi, ho⟩ := hc v hV
      exact ⟨i, by omega, ho⟩
    · obtain ⟨i, hi, ho⟩ := hd v hW
      refine ⟨i + k, by omega, ?_⟩
      rw [Function.iterate_add_apply]; exact ho

/-- A walk through explicit states. -/
lemma tour_walk {m n : ℕ} (st : ℕ → St) (k : ℕ) (h : ∀ i < k, nextS m n (st i) = st (i + 1))
    (hv : ∀ i ≤ k, Valid m n (st i)) :
    Tour m n (st 0) (st k) (fun v => ∃ i ≤ k, Occ (st i) v) := by
  have hit : ∀ i ≤ k, (nextS m n)^[i] (st 0) = st i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), h i (by omega)]
  refine ⟨k, Or.inl (hit k le_rfl), fun i hi => ?_, fun v ⟨i, hi, ho⟩ => ⟨i, hi, ?_⟩⟩
  · rw [hit i hi]; exact hv i hi
  · rw [hit i hi]; exact ho

/-- **Tours are carried by the quarter turn.** -/
theorem tour_sigma {A B : ℕ} {s t : St} {V : ℕ × ℕ → Prop} (h : Tour A B s t V) :
    Tour B A (sigS A B s) (sigS A B t) (fun v => ∃ u, V u ∧ sig A B u = v) := by
  obtain ⟨k, hk, hv, hc⟩ := h
  have hit : ∀ i ≤ k, (nextS B A)^[i] (sigS A B s) = sigS A B ((nextS A B)^[i] s) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), nextS_sigma (hv i (by omega)),
        Function.iterate_succ_apply']
  refine ⟨k, ?_, fun i hi => ?_, fun v ⟨u, hu, hvu⟩ => ?_⟩
  · rw [hit k le_rfl]
    rcases hk with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hit i hi]; exact valid_sig (hv i hi)
  · obtain ⟨i, hi, ho⟩ := hc u hu
    refine ⟨i, hi, ?_⟩
    rw [hit i hi, ← hvu]
    rcases ho with e | e
    · left; show sig A B _ = _; rw [e]
    · right; show sig A B _ = _; rw [e]

/-! ## One round, robot by robot -/

lemma robMove_step {m n : ℕ} {p q p' : ℕ × ℕ} {a b a' : Fin 2} {j : Fin 12} {d : Dir}
    (hj : relIdx p q = some j) (ht : Tw a j b (bitsOf m n p) = (a', .step d))
    (hn : nbrPos m n p d = some p') : robMove m n p a q b = ⟨p', a'⟩ := by
  unfold robMove
  rw [hj]
  simp only [ht, moveG, id, hn]

lemma robMove_stay {m n : ℕ} {p q : ℕ × ℕ} {a b a' : Fin 2} {j : Fin 12}
    (hj : relIdx p q = some j) (ht : Tw a j b (bitsOf m n p) = (a', .stay)) :
    robMove m n p a q b = ⟨p, a'⟩ := by
  unfold robMove
  rw [hj]
  simp only [ht, moveG]

lemma nextS_eq {m n : ℕ} {s : St} {p' q' : ℕ × ℕ} {a' b' : Fin 2}
    (h0 : robMove m n s.p s.a s.q s.b = ⟨p', a'⟩) (h1 : robMove m n s.q s.b s.p s.a = ⟨q', b'⟩) :
    nextS m n s = ⟨p', a', q', b'⟩ := by
  unfold nextS
  rw [h0, h1]

/-! ## The rule on the walls a robot can see on the way

Each fact: for every wall pattern `b = (rows above, rows below, columns left, columns right)`
(each capped at two) allowed by the hypothesis, the rule gives the move.  Checked by `decide`. -/

/-- U2: the leader climbs (Fig. 14a). -/
lemma fU2L : ∀ b : Bits, 1 ≤ b.1.val ∧ b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 1 11 0 b = (1, .step 0) := by decide +kernel

/-- U2: the follower follows (Fig. 15a). -/
lemma fU2F : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 0 0 1 b = (0, .step 0) := by decide +kernel

/-- RT: right turn at the top (Fig. 16a). -/
lemma fRT0L : ∀ b : Bits, b.1.val = 0 ∧ b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 1 11 0 b = (1, .step 1) := by decide +kernel

/-- RT (Fig. 17b). -/
lemma fRT1L : ∀ b : Bits, b.1.val = 0 ∧ b.2.1.val = 2 ∧ b.2.2.1.val = 2 → Tw 1 8 0 b = (1, .step 2) := by decide +kernel

/-- RT (Fig. 17a). -/
lemma fRT1F : ∀ b : Bits, b.1.val = 1 ∧ b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 0 3 1 b = (0, .step 0) := by decide +kernel

/-- RT: the leader waits. -/
lemma fRT2L : ∀ b : Bits, b.1.val = 1 ∧ b.2.1.val = 2 ∧ b.2.2.1.val = 2 → Tw 1 1 0 b = (1, .stay) := by decide +kernel

/-- RT (Fig. 17c). -/
lemma fRT2F : ∀ b : Bits, b.1.val = 0 ∧ b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 0 10 1 b = (0, .step 1) := by decide +kernel

/-- D1: the leader descends (Fig. 14b). -/
lemma fD1L : ∀ b : Bits, 1 ≤ b.1.val ∧ 1 ≤ b.2.1.val ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 1 2 0 b = (1, .step 2) := by decide +kernel

/-- D1: the follower follows (Fig. 15b). -/
lemma fD1F : ∀ b : Bits, b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 0 9 1 b = (0, .step 2) := by decide +kernel

/-- LB: left turn at the bottom (Fig. 16b). -/
lemma fLB0L : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 0 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 1 2 0 b = (1, .step 1) := by decide +kernel

/-- LB (Fig. 15b). -/
lemma fLB0F : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 1 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 0 9 1 b = (0, .step 2) := by decide +kernel

/-- LB (Fig. 18a). -/
lemma fLB1L : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 0 ∧ b.2.2.1.val = 2 → Tw 1 5 0 b = (1, .step 0) := by decide +kernel

/-- LB: the follower waits (wall on its right). -/
lemma fLB1F : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 0 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 0 6 1 b = (0, .stay) := by decide +kernel

/-- LB (Fig. 18c). -/
lemma fLB2L : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 1 ∧ b.2.2.1.val = 2 → Tw 1 8 0 b = (1, .step 0) := by decide +kernel

/-- LB (Fig. 18b). -/
lemma fLB2F : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 0 ∧ 1 ≤ b.2.2.1.val ∧ 1 ≤ b.2.2.2.val → Tw 0 3 1 b = (0, .step 1) := by decide +kernel

/-- U2 along the east wall (Fig. 14c). -/
lemma fU2lL : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 1 11 0 b = (1, .step 0) := by decide +kernel

/-- U2 along the east wall (Fig. 15a). -/
lemma fU2lF : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 0 0 1 b = (0, .step 0) := by decide +kernel

/-- corner, two apart (Fig. 21a). -/
lemma fC21aL : ∀ b : Bits, b.1.val = 1 ∧ b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 1 11 0 b = (0, .step 0) := by decide +kernel

/-- corner (Fig. 21c). -/
lemma fC21bA : ∀ b : Bits, b.1.val = 0 ∧ b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 0 11 0 b = (0, .step 3) := by decide +kernel

/-- corner (Fig. 21b). -/
lemma fC21bB : ∀ b : Bits, b.1.val = 2 ∧ 1 ≤ b.2.1.val ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 0 0 0 b = (1, .step 3) := by decide +kernel

/-- D1 along the east wall (Fig. 14d). -/
lemma fD1lL : ∀ b : Bits, 1 ≤ b.1.val ∧ b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 1 2 0 b = (1, .step 2) := by decide +kernel

/-- D1 along the east wall (Fig. 15b). -/
lemma fD1lF : ∀ b : Bits, b.2.1.val = 2 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 0 9 1 b = (0, .step 2) := by decide +kernel

/-- corner, adjacent (Fig. 19a). -/
lemma fC19aL : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 1 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 1 2 0 b = (0, .step 2) := by decide +kernel

/-- corner (Fig. 19b). -/
lemma fC19bA : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 0 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 0 2 0 b = (0, .step 3) := by decide +kernel

/-- corner (Fig. 19c). -/
lemma fC19bB : ∀ b : Bits, b.1.val = 2 ∧ b.2.1.val = 1 ∧ 1 ≤ b.2.2.1.val ∧ b.2.2.2.val = 0 → Tw 0 9 0 b = (1, .step 3) := by decide +kernel

/-! ## The states of the walk -/

lemma offsF_vals : offsF 0 = (-2, 0) ∧ offsF 1 = (-1, -1) ∧ offsF 2 = (-1, 0) ∧
    offsF 3 = (-1, 1) ∧ offsF 4 = (0, -2) ∧ offsF 5 = (0, -1) ∧ offsF 6 = (0, 1) ∧
    offsF 7 = (0, 2) ∧ offsF 8 = (1, -1) ∧ offsF 9 = (1, 0) ∧ offsF 10 = (1, 1) ∧
    offsF 11 = (2, 0) := by decide

/-- The offset of a direction. -/
def vecI (d : Dir) : ℤ × ℤ :=
  if d.val = 0 then (-1, 0) else if d.val = 1 then (0, 1) else if d.val = 2 then (1, 0) else (0, -1)

lemma nbr_eq {m n : ℕ} {p q : ℕ × ℕ} (d : Dir) (h1 : (q.1 : ℤ) = p.1 + (vecI d).1)
    (h2 : (q.2 : ℤ) = p.2 + (vecI d).2) (hq1 : q.1 < m) (hq2 : q.2 < n) :
    nbrPos m n p d = some q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨x, y⟩ := q
  simp only at h1 h2 hq1 hq2
  fin_cases d <;> simp only [vecI] at h1 h2 <;> norm_num at h1 h2
  · have ha : a ≠ 0 := by omega
    simp [nbrPos, ha]; omega
  · simp [nbrPos]; omega
  · simp [nbrPos]; omega
  · have hb : b ≠ 0 := by omega
    simp [nbrPos, hb]; omega

lemma rel_of {p q : ℕ × ℕ} (j : Fin 12) (h1 : (q.1 : ℤ) = p.1 + (offsF j).1)
    (h2 : (q.2 : ℤ) = p.2 + (offsF j).2) : relIdx p q = some j := relIdx_eq h1 h2

lemma valid_of {m n : ℕ} {s : St} (j : Fin 12) (hp1 : s.p.1 < m) (hp2 : s.p.2 < n)
    (hq1 : s.q.1 < m) (hq2 : s.q.2 < n) (h1 : (s.q.1 : ℤ) = s.p.1 + (offsF j).1)
    (h2 : (s.q.2 : ℤ) = s.p.2 + (offsF j).2) : Valid m n s :=
  ⟨hp1, hp2, hq1, hq2, by rw [relIdx_eq h1 h2]; rfl⟩

/-- Discharges the side conditions of a robot move: offsets, walls, neighbours. -/
macro "vtwo22_side" : tactic => `(tactic| (
  simp only [offsF_vals, vecI, bitsOf, Fin.isValue] <;> norm_num <;> omega))

/-- The two robots climb, two apart: the leader on row `r`, the follower on row `r + 2`. -/
def U2st (c r : ℕ) : St := ⟨(r, c), 1, (r + 2, c), 0⟩

/-- The two robots descend, adjacent: the follower on row `r`, the leader on row `r + 1`. -/
def D1st (c r : ℕ) : St := ⟨(r + 1, c), 1, (r, c), 0⟩

/-- After the corner of Fig. 21: the robots two apart at the top of column `c`, going down. -/
def SD2 (c : ℕ) : St := ⟨(2, c), 1, (0, c), 0⟩

/-- After the corner of Fig. 19: the robots adjacent at the bottom of column `c`, going up. -/
def SU1 (m c : ℕ) : St := ⟨(m - 2, c), 1, (m - 1, c), 0⟩

section walk

variable {m n : ℕ}

/-- **Climbing a column**, two apart, without a wall on either side. -/
lemma step_U2 {c r : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hr : r + 4 ≤ m) :
    nextS m n (U2st c (r + 1)) = U2st c r := by
  unfold U2st
  refine nextS_eq (robMove_step (rel_of 11 (by vtwo22_side) (by vtwo22_side)) (fU2L _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 0 (by vtwo22_side) (by vtwo22_side)) (fU2F _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

/-- **Descending a column**, adjacent, without a wall on either side. -/
lemma step_D1 {c r : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hr : r + 3 ≤ m) :
    nextS m n (D1st c r) = D1st c (r + 1) := by
  unfold D1st
  refine nextS_eq (robMove_step (rel_of 2 (by vtwo22_side) (by vtwo22_side)) (fD1L _ (by vtwo22_side))
    (nbr_eq 2 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 9 (by vtwo22_side) (by vtwo22_side)) (fD1F _ (by vtwo22_side))
    (nbr_eq 2 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

/-- The right turn at the top (Figs. 13, 16, 17), round 1. -/
lemma step_RT0 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    nextS m n (U2st c 0) = ⟨(0, c + 1), 1, (1, c), 0⟩ := by
  unfold U2st
  refine nextS_eq (robMove_step (rel_of 11 (by vtwo22_side) (by vtwo22_side)) (fRT0L _ (by vtwo22_side))
    (nbr_eq 1 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 0 (by vtwo22_side) (by vtwo22_side)) (fU2F _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

lemma step_RT1 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    nextS m n ⟨(0, c + 1), 1, (1, c), 0⟩ = ⟨(1, c + 1), 1, (0, c), 0⟩ := by
  refine nextS_eq (robMove_step (rel_of 8 (by vtwo22_side) (by vtwo22_side)) (fRT1L _ (by vtwo22_side))
    (nbr_eq 2 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 3 (by vtwo22_side) (by vtwo22_side)) (fRT1F _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

lemma step_RT2 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    nextS m n ⟨(1, c + 1), 1, (0, c), 0⟩ = D1st (c + 1) 0 := by
  unfold D1st
  refine nextS_eq (robMove_stay (rel_of 1 (by vtwo22_side) (by vtwo22_side)) (fRT2L _ (by vtwo22_side)))
    (robMove_step (rel_of 10 (by vtwo22_side) (by vtwo22_side)) (fRT2F _ (by vtwo22_side))
    (nbr_eq 1 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

/-- The left turn at the bottom (Figs. 12, 16, 18), round 1. -/
lemma step_LB0 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    nextS m n (D1st c (m - 2)) = ⟨(m - 1, c + 1), 1, (m - 1, c), 0⟩ := by
  unfold D1st
  refine nextS_eq (robMove_step (rel_of 2 (by vtwo22_side) (by vtwo22_side)) (fLB0L _ (by vtwo22_side))
    (nbr_eq 1 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 9 (by vtwo22_side) (by vtwo22_side)) (fLB0F _ (by vtwo22_side))
    (nbr_eq 2 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

lemma step_LB1 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    nextS m n ⟨(m - 1, c + 1), 1, (m - 1, c), 0⟩ = ⟨(m - 2, c + 1), 1, (m - 1, c), 0⟩ := by
  refine nextS_eq (robMove_step (rel_of 5 (by vtwo22_side) (by vtwo22_side)) (fLB1L _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_stay (rel_of 6 (by vtwo22_side) (by vtwo22_side)) (fLB1F _ (by vtwo22_side)))

lemma step_LB2 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    nextS m n ⟨(m - 2, c + 1), 1, (m - 1, c), 0⟩ = U2st (c + 1) (m - 3) := by
  unfold U2st
  refine nextS_eq (robMove_step (rel_of 8 (by vtwo22_side) (by vtwo22_side)) (fLB2L _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 3 (by vtwo22_side) (by vtwo22_side)) (fLB2F _ (by vtwo22_side))
    (nbr_eq 1 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

/-- Climbing the last column (the east wall on the right of the leader). -/
lemma step_U2l {c r : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 = n) (hr : r + 4 ≤ m) (hr1 : 1 ≤ r) :
    nextS m n (U2st c (r + 1)) = U2st c r := by
  unfold U2st
  refine nextS_eq (robMove_step (rel_of 11 (by vtwo22_side) (by vtwo22_side)) (fU2lL _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 0 (by vtwo22_side) (by vtwo22_side)) (fU2lF _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

/-- The corner of Fig. 21 (top right), round 1: the leader becomes a follower. -/
lemma step_C21a {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 = n) (hm : 4 ≤ m) :
    nextS m n (U2st c 1) = ⟨(0, c), 0, (2, c), 0⟩ := by
  unfold U2st
  refine nextS_eq (robMove_step (rel_of 11 (by vtwo22_side) (by vtwo22_side)) (fC21aL _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 0 (by vtwo22_side) (by vtwo22_side)) (fU2lF _ (by vtwo22_side))
    (nbr_eq 0 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

lemma step_C21b {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 = n) (hm : 4 ≤ m) :
    nextS m n ⟨(0, c), 0, (2, c), 0⟩ = swap (SD2 (c - 1)) := by
  show _ = (⟨(0, c - 1), 0, (2, c - 1), 1⟩ : St)
  refine nextS_eq (robMove_step (rel_of 11 (by vtwo22_side) (by vtwo22_side)) (fC21bA _ (by vtwo22_side))
    (nbr_eq 3 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 0 (by vtwo22_side) (by vtwo22_side)) (fC21bB _ (by vtwo22_side))
    (nbr_eq 3 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

/-- Descending the last column (the east wall on the left of the leader). -/
lemma step_D1l {c r : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 = n) (hr : r + 4 ≤ m) :
    nextS m n (D1st c r) = D1st c (r + 1) := by
  unfold D1st
  refine nextS_eq (robMove_step (rel_of 2 (by vtwo22_side) (by vtwo22_side)) (fD1lL _ (by vtwo22_side))
    (nbr_eq 2 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 9 (by vtwo22_side) (by vtwo22_side)) (fD1lF _ (by vtwo22_side))
    (nbr_eq 2 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

/-- The corner of Fig. 19 (bottom right), round 1: the leader becomes a follower. -/
lemma step_C19a {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 = n) (hm : 4 ≤ m) :
    nextS m n (D1st c (m - 3)) = ⟨(m - 1, c), 0, (m - 2, c), 0⟩ := by
  unfold D1st
  refine nextS_eq (robMove_step (rel_of 2 (by vtwo22_side) (by vtwo22_side)) (fC19aL _ (by vtwo22_side))
    (nbr_eq 2 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 9 (by vtwo22_side) (by vtwo22_side)) (fD1lF _ (by vtwo22_side))
    (nbr_eq 2 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

lemma step_C19b {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 = n) (hm : 4 ≤ m) :
    nextS m n ⟨(m - 1, c), 0, (m - 2, c), 0⟩ = swap (SU1 m (c - 1)) := by
  show _ = (⟨(m - 1, c - 1), 0, (m - 2, c - 1), 1⟩ : St)
  refine nextS_eq (robMove_step (rel_of 2 (by vtwo22_side) (by vtwo22_side)) (fC19bA _ (by vtwo22_side))
    (nbr_eq 3 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))
    (robMove_step (rel_of 9 (by vtwo22_side) (by vtwo22_side)) (fC19bB _ (by vtwo22_side))
    (nbr_eq 3 (by vtwo22_side) (by vtwo22_side) (by omega) (by omega)))

/-! ### Tours of the columns -/

lemma tour_refl {s : St} (hv : Valid m n s) : Tour m n s s (fun _ => False) :=
  ⟨0, Or.inl rfl, fun i hi => by rw [show i = 0 by omega]; exact hv, fun v h => h.elim⟩

lemma tour_one {s t : St} (hs : Valid m n s) (ht : Valid m n t) (h : nextS m n s = t) :
    Tour m n s t (fun v => Occ s v ∨ Occ t v) := by
  refine ⟨1, Or.inl h, fun i hi => ?_, fun v hv => ?_⟩
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hs
    · show Valid m n (nextS m n s); rw [h]; exact ht
  · rcases hv with hv | hv
    · exact ⟨0, by omega, hv⟩
    · exact ⟨1, le_rfl, by show Occ (nextS m n s) v; rw [h]; exact hv⟩

lemma valid_U2 {c r : ℕ} (hc : c < n) (hr : r + 2 < m) : Valid m n (U2st c r) :=
  valid_of 11 (by simp [U2st]; omega) (by simp [U2st]; omega) (by simp [U2st]; omega)
    (by simp [U2st]; omega) (by simp [U2st, offsF_vals]) (by simp [U2st, offsF_vals])

lemma valid_D1 {c r : ℕ} (hc : c < n) (hr : r + 1 < m) : Valid m n (D1st c r) :=
  valid_of 2 (by simp [D1st]; omega) (by simp [D1st]; omega) (by simp [D1st]; omega)
    (by simp [D1st]; omega) (by simp [D1st, offsF_vals]) (by simp [D1st, offsF_vals])

/-- A state given by its two positions is valid. -/
macro "vtwo22_vstate" j:term : tactic => `(tactic| exact valid_of $j
  (by first | omega | (simp only <;> omega)) (by first | omega | (simp only <;> omega))
  (by first | omega | (simp only <;> omega)) (by first | omega | (simp only <;> omega))
  (by simp only [offsF_vals] <;> push_cast <;> omega)
  (by simp only [offsF_vals] <;> push_cast <;> omega))

/-- A column. -/
def col (m c : ℕ) (v : ℕ × ℕ) : Prop := v.2 = c ∧ v.1 < m

/-- **The climb of a column**, two apart: every node of the column is occupied. -/
lemma tour_U2 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    Tour m n (U2st c (m - 3)) (U2st c 0) (col m c) := by
  have h := tour_walk (m := m) (n := n) (fun i => U2st c (m - 3 - i)) (m - 3)
    (fun i hi => by
      show nextS m n (U2st c (m - 3 - i)) = U2st c (m - 3 - (i + 1))
      rw [show m - 3 - i = (m - 3 - (i + 1)) + 1 by omega]
      exact step_U2 hc1 hc2 (by omega))
    (fun i hi => valid_U2 (by omega) (by omega))
  simp only [Nat.sub_zero, Nat.sub_self] at h
  refine tour_mono h (fun v ⟨hv1, hv2⟩ => ?_)
  by_cases hx : v.1 ≤ m - 3
  · exact ⟨m - 3 - v.1, by omega, Or.inl (by simp [U2st]; ext <;> simp <;> omega)⟩
  · exact ⟨m - 1 - v.1, by omega, Or.inr (by simp [U2st]; ext <;> simp <;> omega)⟩

/-- **The descent of a column**, adjacent. -/
lemma tour_D1 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    Tour m n (D1st c 0) (D1st c (m - 2)) (col m c) := by
  have h := tour_walk (m := m) (n := n) (fun i => D1st c i) (m - 2)
    (fun i hi => step_D1 hc1 hc2 (by omega))
    (fun i hi => valid_D1 (by omega) (by omega))
  refine tour_mono h (fun v ⟨hv1, hv2⟩ => ?_)
  by_cases hx : v.1 ≤ m - 2
  · exact ⟨v.1, by omega, Or.inr (by simp [D1st]; ext <;> simp <;> omega)⟩
  · exact ⟨m - 2, le_rfl, Or.inl (by simp [D1st]; ext <;> simp <;> omega)⟩

/-- A climb and the right turn at the top. -/
lemma tour_colA {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    Tour m n (U2st c (m - 3)) (D1st (c + 1) 0) (col m c) := by
  have h1 := tour_one (m := m) (n := n) (valid_U2 (by omega) (by omega)) (by vtwo22_vstate 8)
    (step_RT0 hc1 hc2 hm)
  have h2 := tour_one (m := m) (n := n) (by vtwo22_vstate 8) (by vtwo22_vstate 1) (step_RT1 hc1 hc2 hm)
  have h3 := tour_one (m := m) (n := n) (by vtwo22_vstate 1) (valid_D1 (by omega) (by omega))
    (step_RT2 hc1 hc2 hm)
  exact tour_mono (tour_trans (tour_U2 hc1 hc2 hm) (tour_trans h1 (tour_trans h2 h3)))
    (fun v hv => Or.inl hv)

/-- A descent and the left turn at the bottom. -/
lemma tour_colB {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    Tour m n (D1st c 0) (U2st (c + 1) (m - 3)) (col m c) := by
  have h1 := tour_one (m := m) (n := n) (valid_D1 (by omega) (by omega)) (by vtwo22_vstate 5)
    (step_LB0 hc1 hc2 hm)
  have h2 := tour_one (m := m) (n := n) (by vtwo22_vstate 5) (by vtwo22_vstate 8) (step_LB1 hc1 hc2 hm)
  have h3 := tour_one (m := m) (n := n) (by vtwo22_vstate 8) (valid_U2 (by omega) (by omega))
    (step_LB2 hc1 hc2 hm)
  exact tour_mono (tour_trans (tour_D1 hc1 hc2 hm) (tour_trans h1 (tour_trans h2 h3)))
    (fun v hv => Or.inl hv)

/-- The last column climbed, and the corner of Fig. 21. -/
lemma tour_lastA {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 = n) (hm : 4 ≤ m) :
    Tour m n (U2st c (m - 3)) (SD2 (c - 1)) (col m c) := by
  have h := tour_walk (m := m) (n := n) (fun i => U2st c (m - 3 - i)) (m - 4)
    (fun i hi => by
      show nextS m n (U2st c (m - 3 - i)) = U2st c (m - 3 - (i + 1))
      rw [show m - 3 - i = (m - 3 - (i + 1)) + 1 by omega]
      exact step_U2l hc1 hcn (by omega) (by omega))
    (fun i hi => valid_U2 (by omega) (by omega))
  simp only [Nat.sub_zero, show m - 3 - (m - 4) = 1 by omega] at h
  have h1 := tour_one (m := m) (n := n) (valid_U2 (by omega) (by omega)) (by vtwo22_vstate 11)
    (step_C21a hc1 hcn hm)
  have h2 := tour_swap_end (tour_one (m := m) (n := n) (by vtwo22_vstate 11)
    (valid_swap (by unfold SD2; vtwo22_vstate 0)) (step_C21b hc1 hcn hm))
  rw [swap_swap] at h2
  refine tour_mono (tour_trans h (tour_trans h1 h2)) (fun v ⟨hv1, hv2⟩ => ?_)
  by_cases hx0 : v.1 = 0
  · right; left; right; left; ext <;> simp <;> omega
  by_cases hx2 : v.1 = 2
  · right; left; right; right; ext <;> simp <;> omega
  by_cases hx : v.1 ≤ m - 3
  · left; exact ⟨m - 3 - v.1, by omega, Or.inl (by simp [U2st]; ext <;> simp <;> omega)⟩
  · left; exact ⟨m - 1 - v.1, by omega, Or.inr (by simp [U2st]; ext <;> simp <;> omega)⟩

/-- The last column descended, and the corner of Fig. 19. -/
lemma tour_lastB {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 = n) (hm : 4 ≤ m) :
    Tour m n (D1st c 0) (SU1 m (c - 1)) (col m c) := by
  have h := tour_walk (m := m) (n := n) (fun i => D1st c i) (m - 3)
    (fun i hi => step_D1l hc1 hcn (by omega))
    (fun i hi => valid_D1 (by omega) (by omega))
  have h1 := tour_one (m := m) (n := n) (valid_D1 (by omega) (by omega)) (by vtwo22_vstate 2)
    (step_C19a hc1 hcn hm)
  have h2 := tour_swap_end (tour_one (m := m) (n := n) (by vtwo22_vstate 2)
    (valid_swap (by unfold SU1; vtwo22_vstate 9)) (step_C19b hc1 hcn hm))
  rw [swap_swap] at h2
  refine tour_mono (tour_trans h (tour_trans h1 h2)) (fun v ⟨hv1, hv2⟩ => ?_)
  by_cases hx : v.1 ≤ m - 3
  · left; exact ⟨v.1, by omega, Or.inr (by simp [D1st]; ext <;> simp <;> omega)⟩
  by_cases hx2 : v.1 = m - 2
  · left; exact ⟨m - 3, le_rfl, Or.inl (by simp [D1st]; ext <;> simp <;> omega)⟩
  · right; left; right; left; ext <;> simp <;> omega

/-! ### The way out, column by column -/

/-- The state at the start of column `c`: a climb (two apart) or a descent (adjacent), by the
parity of `c` (`b` tells which parity climbs). -/
def X (m : ℕ) (b : Bool) (c : ℕ) : St := if decide (c % 2 = 1) = b then U2st c (m - 3) else D1st c 0

lemma tour_next {c : ℕ} (b : Bool) (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ n) (hm : 4 ≤ m) :
    Tour m n (X m b c) (X m b (c + 1)) (col m c) := by
  unfold X
  by_cases h : decide (c % 2 = 1) = b
  · have h' : ¬ decide ((c + 1) % 2 = 1) = b := by
      rw [← h]; cases Nat.mod_two_eq_zero_or_one c with
      | inl e => simp [e, Nat.succ_mod_two_eq_one_iff.mpr e]
      | inr e => simp [e, Nat.succ_mod_two_eq_zero_iff.mpr e]
    rw [ite_eq_left h, ite_eq_right h']
    exact tour_colA hc1 hc2 hm
  · have h' : decide ((c + 1) % 2 = 1) = b := by
      cases b <;> cases Nat.mod_two_eq_zero_or_one c with
      | inl e => simp_all [Nat.succ_mod_two_eq_one_iff.mpr e]
      | inr e => simp_all [Nat.succ_mod_two_eq_zero_iff.mpr e]
    rw [ite_eq_right h, ite_eq_left h']
    exact tour_colB hc1 hc2 hm

lemma valid_X (b : Bool) {c : ℕ} (hc : c < n) (hm : 4 ≤ m) : Valid m n (X m b c) := by
  unfold X
  split_ifs
  · exact valid_U2 hc (by omega)
  · exact valid_D1 hc (by omega)

/-- **The way out**, columns `1, …, 1 + k - 1`. -/
lemma tour_chain (b : Bool) (hm : 4 ≤ m) :
    ∀ k, k + 2 ≤ n → Tour m n (X m b 1) (X m b (1 + k)) (fun v => 1 ≤ v.2 ∧ v.2 < 1 + k ∧ v.1 < m)
  | 0, hk => tour_mono (tour_refl (valid_X b (by omega) hm)) (fun v hv => by omega)
  | k + 1, hk => by
    refine tour_mono (tour_trans (tour_chain b hm k (by omega)) (tour_next b (by omega)
      (by omega) hm)) (fun v ⟨h1, h2, h3⟩ => ?_)
    by_cases hv : v.2 < 1 + k
    · exact Or.inl ⟨h1, hv, h3⟩
    · exact Or.inr ⟨by omega, h3⟩

/-! ### The half turn `ψ` -/

/-- The half turn of the grid, `(r, c) ↦ (m - 1 - r, n - 1 - c)`. -/
def psiS (m n : ℕ) (s : St) : St := sigS n m (sigS m n s)

lemma tour_psi {s t : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) :
    Tour m n (psiS m n s) (psiS m n t)
      (fun v => ∃ u, (∃ w, V w ∧ sig m n w = u) ∧ sig n m u = v) :=
  tour_sigma (tour_sigma h)

lemma psi_U2 (hm : 4 ≤ m) (hn : 2 ≤ n) : psiS m n (U2st 1 (m - 3)) = SD2 (n - 2) := by
  simp [psiS, sigS, sig, U2st, SD2]; omega

lemma psi_D1 (hm : 4 ≤ m) (hn : 2 ≤ n) : psiS m n (D1st 1 0) = SU1 m (n - 2) := by
  simp [psiS, sigS, sig, D1st, SU1]; omega

lemma psi_SD2 (hm : 4 ≤ m) (hn : 2 ≤ n) : psiS m n (SD2 (n - 2)) = U2st 1 (m - 3) := by
  simp [psiS, sigS, sig, U2st, SD2]; omega

/-- The last column, and the corner that ends the way out. -/
lemma tour_last (b : Bool) (hm : 4 ≤ m) (hn : 2 ≤ n) :
    Tour m n (X m b (n - 1)) (psiS m n (X m (decide ((n - 1) % 2 = 1) == b) 1)) (col m (n - 1)) := by
  unfold X
  by_cases h : decide ((n - 1) % 2 = 1) = b
  · have hb : (decide ((n - 1) % 2 = 1) == b) = true := by rw [h]; simp
    rw [ite_eq_left h, hb, ite_eq_left (by decide), psi_U2 hm hn,
      show n - 2 = n - 1 - 1 by omega]
    exact tour_lastA (by omega) (by omega) hm
  · have hb : (decide ((n - 1) % 2 = 1) == b) = false := by
      cases b <;> simp_all
    rw [ite_eq_right h, hb, ite_eq_right (by decide), psi_D1 hm hn, show n - 2 = n - 1 - 1 by omega]
    exact tour_lastB (by omega) (by omega) hm

/-- **Half a period**: from column `1` to the last column, then the corner. -/
lemma tour_half (b : Bool) (hm : 4 ≤ m) (hn : 2 ≤ n) :
    Tour m n (X m b 1) (psiS m n (X m (decide ((n - 1) % 2 = 1) == b) 1))
      (fun v => 1 ≤ v.2 ∧ v.2 < n ∧ v.1 < m) := by
  have h1 := tour_chain (m := m) (n := n) b hm (n - 2) (by omega)
  rw [show 1 + (n - 2) = n - 1 by omega] at h1
  refine tour_mono (tour_trans h1 (tour_last b hm hn)) (fun v ⟨h1, h2, h3⟩ => ?_)
  by_cases hv : v.2 < n - 1
  · exact Or.inl ⟨h1, hv, h3⟩
  · exact Or.inr ⟨by omega, h3⟩

/-- **A full period** on a grid with at least four rows: the way out and, turned by `ψ`, the way
back; every node is occupied. -/
theorem tour_full (hm : 4 ≤ m) (hn : 2 ≤ n) :
    Tour m n (U2st 1 (m - 3)) (U2st 1 (m - 3)) (fun v => v.1 < m ∧ v.2 < n) := by
  have hX : X m true 1 = U2st 1 (m - 3) := by simp [X]
  set b' := (decide ((n - 1) % 2 = 1) == true) with hb'
  have hb'' : (decide ((n - 1) % 2 = 1) == b') = true := by
    rw [hb']; cases decide ((n - 1) % 2 = 1) <;> rfl
  have h1 := tour_half (m := m) (n := n) true hm hn
  have h2 := tour_psi (tour_half (m := m) (n := n) b' hm hn)
  rw [hb'', hX, psi_U2 hm hn, psi_SD2 hm hn] at h2
  rw [hX] at h1
  refine tour_mono (tour_trans h1 h2) (fun v ⟨hv1, hv2⟩ => ?_)
  by_cases hv : 1 ≤ v.2
  · exact Or.inl ⟨hv, hv2, hv1⟩
  · right
    refine ⟨(0, m - 1 - v.1), ⟨(m - 1 - v.1, n - 1), ⟨by simp; omega, by simp; omega, by simp; omega⟩,
      ?_⟩, ?_⟩
    · simp [sig]
    · ext <;> simp [sig] <;> omega

end walk

/-! ## Every grid -/

instance (s : St) (v : ℕ × ℕ) : Decidable (Occ s v) := by unfold Occ; infer_instance

/-- A finite check of a period: the run returns (up to exchanging the robots) after `k` rounds,
the robots see each other all along, and every node is occupied. -/
def check (m n k : ℕ) (s : St) : Bool :=
  decide ((nextS m n)^[k] s = s ∨ (nextS m n)^[k] s = swap s) &&
    (List.range (k + 1)).all (fun i => decide (Valid m n ((nextS m n)^[i] s))) &&
    (List.range m).all (fun x => (List.range n).all (fun y =>
      (List.range (k + 1)).any (fun i => decide (Occ ((nextS m n)^[i] s) (x, y)))))

lemma tour_of_check {m n k : ℕ} {s : St} (h : check m n k s = true) :
    Tour m n s s (fun v => v.1 < m ∧ v.2 < n) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.any_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨k, h1, fun i hi => h2 i (by omega), fun v ⟨hv1, hv2⟩ => ?_⟩
  obtain ⟨i, hi, ho⟩ := h3 v.1 hv1 v.2 hv2
  exact ⟨i, by omega, by simpa using ho⟩

/-- The start: on a grid with at least four rows, the leader on `(m - 3, 1)` and the follower on
`(m - 1, 1)`; with fewer rows and at least four columns, the same start turned by a quarter; on
the four small grids, explicit starts (on the `3 × 3` grid, two leaders: `P1`, `P2`). -/
def s0 (m n : ℕ) : St :=
  if 4 ≤ m then U2st 1 (m - 3)
  else if 4 ≤ n then sigS n m (U2st 1 (n - 3))
  else if m = 3 ∧ n = 3 then ⟨(1, 1), 1, (0, 0), 1⟩
  else if m = 2 ∧ n = 2 then ⟨(1, 0), 1, (0, 1), 0⟩
  else ⟨(0, 0), 1, (0, 1), 0⟩

lemma check22 : check 2 2 4 (s0 2 2) = true := by decide +kernel
lemma check23 : check 2 3 10 (s0 2 3) = true := by decide +kernel
lemma check32 : check 3 2 10 (s0 3 2) = true := by decide +kernel
lemma check33 : check 3 3 8 (s0 3 3) = true := by decide +kernel

/-- **A period of the run from the start, on every grid with two rows and two columns.** -/
theorem tour_s0 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Tour m n (s0 m n) (s0 m n) (fun v => v.1 < m ∧ v.2 < n) := by
  by_cases h4 : 4 ≤ m
  · rw [show s0 m n = U2st 1 (m - 3) by simp [s0, h4]]
    exact tour_full h4 hn
  by_cases h4' : 4 ≤ n
  · rw [show s0 m n = sigS n m (U2st 1 (n - 3)) by simp [s0, h4, h4']]
    refine tour_mono (tour_sigma (tour_full (m := n) (n := m) h4' hm)) (fun v ⟨hv1, hv2⟩ => ?_)
    refine ⟨(v.2, m - 1 - v.1), ⟨by simp; omega, by simp; omega⟩, ?_⟩
    ext <;> simp [sig] <;> omega
  · have hm' : m = 2 ∨ m = 3 := by omega
    have hn' : n = 2 ∨ n = 3 := by omega
    rcases hm' with rfl | rfl <;> rcases hn' with rfl | rfl
    · exact tour_of_check check22
    · exact tour_of_check check23
    · exact tour_of_check check32
    · exact tour_of_check check33

/-- **The run is periodic**: it comes back to the start, the robots always see each other, and
every node is occupied infinitely often. -/
theorem run_often {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ t, Valid m n ((nextS m n)^[t] (s0 m n))) ∧
      ∀ v, v.1 < m → v.2 < n → ∀ t, ∃ t', t ≤ t' ∧ Occ ((nextS m n)^[t'] (s0 m n)) v := by
  obtain ⟨k, hk, hv, hc⟩ := tour_s0 hm hn
  set s := s0 m n
  -- the period `2k`
  have hP : (nextS m n)^[k + k] s = s := by
    rw [Function.iterate_add_apply]
    rcases hk with e | e
    · rw [e, e]
    · rw [e, iter_swap, e]; rfl
  -- `k ≥ 1`: three nodes cannot all be occupied by two robots
  have hk1 : 1 ≤ k := by
    by_contra h0
    have h0 : k = 0 := by omega
    have occ : ∀ v : ℕ × ℕ, v.1 < m → v.2 < n → Occ s v := by
      intro v h1 h2
      obtain ⟨i, hi, ho⟩ := hc v ⟨h1, h2⟩
      rw [show i = 0 by omega] at ho; exact ho
    have a := occ (0, 0) (by simp; omega) (by simp; omega)
    have b := occ (0, 1) (by simp; omega) (by simp; omega)
    have c := occ (1, 0) (by simp; omega) (by simp; omega)
    unfold Occ at a b c
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp_all
  have hvalid : ∀ i ≤ k + k, Valid m n ((nextS m n)^[i] s) := by
    intro i hi
    by_cases hik : i ≤ k
    · exact hv i hik
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
      rw [show k + j = j + k by omega, Function.iterate_add_apply]
      rcases hk with e | e <;> rw [e]
      · exact hv j (by omega)
      · rw [iter_swap]; exact valid_swap (hv j (by omega))
  have hper : ∀ a i, (nextS m n)^[i + (k + k) * a] s = (nextS m n)^[i] s := by
    intro a i
    rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hP]
  refine ⟨fun t => ?_, fun v h1 h2 t => ?_⟩
  · have := hper (t / (k + k)) (t % (k + k))
    rw [Nat.mod_add_div] at this
    rw [this]
    exact hvalid _ (by have := Nat.mod_lt t (show 0 < k + k by omega); omega)
  · obtain ⟨i, hi, ho⟩ := hc v ⟨h1, h2⟩
    refine ⟨i + (k + k) * t, by nlinarith, ?_⟩
    rw [hper]; exact ho

/-! ## `V^two_22` in the model -/

/-- **`V^two_22`** (with the `3 × 3` pictures `P1`, `P2`): two robots, two colours, the rule
`Rv` on the classes of the canonical `φ = 2` view, the start `s0`. -/
def vTwo22 : GridAlgoR2 where
  robots := 2
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := Rv v.own (g12 v.nb)
  start m n := cfg (s0 m n)

/-- The step of the model is the step in the world frame. -/
lemma stepR2_world (m n : ℕ) (σ : Fin vTwo22.robots → Dir → Dir) (c : GConfig 2 2)
    (hσ : ∀ i, OkR2 m n c i (σ i)) : stepR2 vTwo22 m n σ c = wstep m n c := by
  funext i
  obtain ⟨hρ, hreal⟩ := hσ i
  exact world_move m n c (c i).pos (c i).col (σ i) hρ hreal

/-- **The run of `V^two_22` is the walk `nextS`**, for every admissible scheduler. -/
theorem runR2_walk (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (σ : ℕ → Fin vTwo22.robots → Dir → Dir)
    (hσ : AdmissibleR2 vTwo22 m n σ) :
    ∀ t, runR2 vTwo22 m n σ t = cfg ((nextS m n)^[t] (s0 m n)) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hσt : ∀ i, OkR2 m n (cfg ((nextS m n)^[t] (s0 m n))) i (σ t i) := by
      intro i; have := hσ t i; rwa [ih] at this
    show stepR2 vTwo22 m n (σ t) (runR2 vTwo22 m n σ t) = _
    rw [ih, stepR2_world m n (σ t) _ hσt, wstep_cfg m n _ ((run_often hm hn).1 t),
      Function.iterate_succ_apply']

/-- **[Bramas2023Chirality], Theorem 6, corrected on the `3 × 3` grid: `V^two_22` (two robots,
two colours, `φ = 2`) explores every grid with at least two rows and two columns perpetually**,
with a common chirality, for every admissible scheduler. -/
theorem vTwo22_solves (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : PerpR2 vTwo22 m n := by
  obtain ⟨hval, hocc⟩ := run_often hm hn
  refine ⟨fun i => ?_, fun σ hσ => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hval 0
    fin_cases i
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  · intro u hu t
    have hu' : u.1 < m ∧ u.2 < n := by
      obtain ⟨a, b⟩ := u
      simpa [allNodes, Finset.mem_product] using hu
    obtain ⟨t', ht', ho⟩ := hocc u hu'.1 hu'.2 t
    refine ⟨t', ht', ?_⟩
    rw [runR2_walk m n hm hn σ hσ t']
    rcases ho with e | e
    · exact ⟨⟨0, by decide⟩, e⟩
    · exact ⟨⟨1, by decide⟩, e⟩

end MobilityMatters.Theorems.GridPerpetualVTwo22

#print axioms MobilityMatters.Theorems.GridPerpetualVTwo22.vTwo22_solves
