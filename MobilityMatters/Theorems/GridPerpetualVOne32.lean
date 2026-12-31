module

public import MobilityMatters.Assemble.LuminousGridPerpetual

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# `V^one_32`: two robots with three colours explore every grid perpetually (chirality)

Linkage (audit task 328): class (a), a proof of generated rows, in the generated models
(`Assemble/LuminousGridPerpetual.lean`).  The bridge is
`Survey/ExplorationLuminous/GeneratedGridPerpetualUpper.lean` (`vOne32_admitted` from
`vOne32_solves`, `vOne32R2_admitted` from `vOne32R2_solves`): `result_chirality`
(`obligation_Bramas2023Chirality_grid_fsync_perpetual_chirality_0`, record
`exploration-luminous/grid-fsync-perpetual-chirality/result/Bramas2023Chirality`),
`optimal_agents_chirality` (record `exploration-luminous/grid-fsync-perpetual-chirality/optimality/agents`),
`optimal_colours_chirality_upper` (the upper half of record
`exploration-luminous/grid-fsync-perpetual-chirality/optimality/colours`) and
`optimal_agents_chirality_phi2` (record `exploration-luminous/grid-fsync-perpetual-chirality-phi2/optimality/agents`).
Also class (b): imported by `GridPerpetualVTwo22.lean`, and its grid lemmas (`nb0`…`nb3`,
`nbr_cases`, `ex`) are used by the `GridPerpetualTwoColourTable*` family.  Reachable (root import).

The algorithm `V^one_32` of Bramas, Lafourcade and Devismes ([Bramas2023Chirality], §4,
Figs. 6, 7, 9), on the grid model of `Assemble/LuminousGridPerpetual.lean` (`φ = 1`, a common
chirality: the canonical view is the least of the four rotated copies, the scheduler's frames
are rotations that realise it; FSYNC).

* **Colours**: `F = 0` (the follower), `L = 1`, `R = 2` (the leader).
* **The follower** steps towards the robot it sees (Fig. 6, left).
* **The leader** reads, relative to the follower behind it, whether the nodes ahead, on its
  left and on its right are empty (or walls), and applies one of the eight rules of Figs. 6,
  7, 9 (`lrule`): it moves straight, or turns, and may swap `L ↔ R`.

**Frame independence** (`Rr_rot`, by `decide`): the rule is written relative to the direction
of the other robot, so it commutes with the rotations, and the move in the world does not
depend on the rotation the scheduler gives (`stepC_world`).  When the two robots are adjacent
(`Valid`), the step of the model is the step of a deterministic **walk of the leader**
(`nextA`, on states `(node, heading, colour)`), and the follower is always on the node behind
the leader (`cfg`; `wstep_cfg`, `stepC_world`, `runC_walk`).

**The walk** (`row_dn`, `row_bottom`, `row_up`, `row_top`): row `r` is always traversed east
when `r` is odd and west when `r` is even; the group goes down through the rows `1, …, m - 1`
and up through `m - 2, …, 0`, then again; each row takes `n` rounds (`seqA_step`,
`iter_seqA`), and the leader visits every node of each row (`covers`).  So the run is periodic
with period `2n(m - 1)` (`iter_period`) and every node is occupied infinitely often
(`covers_often`, `vOne32_solves`), on every grid
with at least two rows and two columns — exactly the grids an algorithm of two robots admits.
(The paper proves its Theorem 5 by a simulation of the small grids and an induction on the
size; the proof here is direct.  The rules were read off Figs. 6, 7, 9 and checked first by
`search/grid-perpetual/vone32.py` in this model: every start with the two robots adjacent
works on every grid with sides `2..13`.)

The same rule reading only the four neighbours in the `φ = 2` view (`vOne32R2`) solves the
`φ = 2` model (`vOne32R2_solves`, `stepR2_world`, `runR2_walk`).
-/

namespace MobilityMatters.Theorems.GridPerpetualVOne32

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG nbhdG GridAlgo
  StartOnGrid)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR viewR stepC runC AdmissibleC moveG)
open MobilityMatters.Assemble.LuminousGridPerpetual

/-! ## The rule -/

/-- What the rule distinguishes in a node: a wall, an empty node, the follower alone, any other
occupied node. -/
inductive Cls where
  | wall
  | emp
  | robF
  | robX
  deriving DecidableEq

instance : Fintype Cls := ⟨{.wall, .emp, .robF, .robX}, by intro x; cases x <;> simp⟩

/-- The class of a content (three colours: `F`, `L`, `R`). -/
def cls : GCell → Cls
  | .wall => .wall
  | .node l => if l.sum = 0 then .emp else if l = [1, 0, 0] then .robF else .robX

def isRob : Cls → Bool
  | .robF => true
  | .robX => true
  | _ => false

/-- The direction of the only occupied neighbour, if there is exactly one. -/
def robDir (g : Dir → Cls) : Option Dir :=
  match (List.finRange 4).filter (fun d => isRob (g d)) with
  | [d] => some d
  | _ => none

/-- **The leader's rules** (Figs. 6, 7, 9 of [Bramas2023Chirality]), relative to its heading
(the direction away from the follower): `col` is `true` for `R`; `a`, `l`, `r` tell whether the
node ahead, on the left, on the right is empty.  The result is the new colour (`true` for `R`)
and the turn (`0` straight, `3` left, `1` right, as a rotation of the heading). -/
def lrule (col a l r : Bool) : Option (Bool × Fin 4) :=
  if !col then
    if a && r then some (false, 0)                     -- Fig. 6: `L` straight
    else if !a && l && r then some (false, 3)          -- Fig. 7: `L` turns left at a wall
    else if !r && l then some (true, 3)                -- Fig. 7: wall on the right: left, `R`
    else if !a && !l && r then some (true, 1)          -- Fig. 9: corner: right, `R`
    else none
  else
    if a && l then some (true, 0)                      -- Fig. 6: `R` straight
    else if !a && l && r then some (true, 1)           -- Fig. 7: `R` turns right at a wall
    else if !l && r then some (false, 1)               -- Fig. 7: wall on the left: right, `L`
    else if !a && !r && l then some (false, 3)         -- Fig. 9: corner: left, `L`
    else none

/-- **The rule of `V^one_32`** on a neighbourhood (in the frame of the view): the follower
steps to the robot it sees; the leader, which sees the follower in the direction `b`, applies
`lrule` relative to its heading `b + 2` (its left is `b + 1`, its right `b + 3`).  Anything
else: stay. -/
def Rr (col : Fin 3) (g : Dir → Cls) : Fin 3 × Move :=
  match robDir g with
  | none => (col, .stay)
  | some b =>
    if col = 0 then (0, .step b)
    else if g b = .robF then
      match lrule (col = 2) (g (b + 2) = .emp) (g (b + 1) = .emp) (g (b + 3) = .emp) with
      | some (c', t) => (if c' then 2 else 1, .step (b + 2 + t))
      | none => (col, .stay)
    else (col, .stay)

/-- A move read through a frame. -/
def mvMap (ρ : Dir → Dir) (a : Fin 3 × Move) : Fin 3 × Move :=
  (a.1, match a.2 with
    | .stay => .stay
    | .step d => .step (ρ d))

/-- A neighbourhood from its four values. -/
def g4 (a b c d : Cls) : Dir → Cls := fun j =>
  if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else d

lemma g4_eta (g : Dir → Cls) : g = g4 (g 0) (g 1) (g 2) (g 3) := by
  funext j
  fin_cases j <;> rfl

/-- **The rule commutes with the rotations** (checked on all `3 · 4⁴ · 4` cases). -/
lemma Rr_rot4 : ∀ (col : Fin 3) (a b c d : Cls) (k : Dir),
    mvMap (rot k) (Rr col (fun j => g4 a b c d (rot k j))) = Rr col (g4 a b c d) := by
  decide +kernel

lemma Rr_rot (col : Fin 3) (g : Dir → Cls) (k : Dir) :
    mvMap (rot k) (Rr col (fun j => g (rot k j))) = Rr col g := by
  rw [g4_eta g]
  exact Rr_rot4 _ _ _ _ _ _

/-! ## The algorithm and frame independence -/

/-- The follower's colour, the leader's colours. -/
def colOf (c : Bool) : Fin 3 := if c then 2 else 1

/-- **A state of the walk**: the leader's node, its heading (from the follower to the leader)
and its colour (`true` for `R`). -/
structure St where
  p : ℕ × ℕ
  h : Dir
  c : Bool

/-- The node behind `p` for the heading `h` (where the follower is). -/
def back (p : ℕ × ℕ) (h : Dir) : ℕ × ℕ :=
  if h.val = 0 then (p.1 + 1, p.2) else if h.val = 1 then (p.1, p.2 - 1)
  else if h.val = 2 then (p.1 - 1, p.2) else (p.1, p.2 + 1)

/-- The configuration of a state: robot `0`, the follower (colour `F`), behind the leader,
robot `1`. -/
def cfg (s : St) : GConfig 3 2 := fun i =>
  if i = 0 then ⟨back s.p s.h, 0⟩ else ⟨s.p, colOf s.c⟩

/-- The start: the leader `L` on `(1, 0)`, the follower `F` on `(0, 0)` above it. -/
def s0 : St := ⟨(1, 0), 2, false⟩

/-- **`V^one_32`** in the model: two robots, three colours, the rule `Rr` on the classes of the
canonical view, the start `s0` on every grid. -/
def vOne32 : GridAlgo where
  robots := 2
  colours := 3
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := Rr v.own (fun j => cls (v.nb j))
  start _ _ := cfg s0

lemma rots_rot {ρ : Dir → Dir} (h : ρ ∈ rots) : ∃ k, ρ = rot k := by
  simp only [rots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

lemma moveG_mvMap (m n : ℕ) (pos : ℕ × ℕ) (a : Fin 3 × Move) (ρ : Dir → Dir) :
    moveG m n pos a ρ = moveG m n pos (mvMap ρ a) id := by
  obtain ⟨c, mv⟩ := a
  cases mv <;> rfl

/-- **Frame independence**: the robot's move in the world, under any admissible rotation, is
the rule applied to its neighbourhood in the world frame. -/
lemma world_move' (m n : ℕ) (pos : ℕ × ℕ) (col : Fin 3) (N : Dir → GCell) (ρ : Dir → Dir)
    (hρ : ρ ∈ rots) :
    moveG m n pos (Rr col (fun j => cls (N (ρ j)))) ρ =
      moveG m n pos (Rr col (fun d => cls (N d))) id := by
  obtain ⟨k, rfl⟩ := rots_rot hρ
  rw [moveG_mvMap, Rr_rot col (fun d => cls (N d)) k]

lemma world_move (m n : ℕ) (pos : ℕ × ℕ) (col : Fin 3) (N : Dir → GCell) (ρ : Dir → Dir)
    (hρ : ρ ∈ rots) (hreal : ∀ j, N (ρ j) = canonR N j) :
    moveG m n pos (Rr col (fun j => cls (canonR N j))) ρ =
      moveG m n pos (Rr col (fun d => cls (N d))) id := by
  have : (fun j => cls (canonR N j)) = fun j => cls (N (ρ j)) := by
    funext j; rw [← hreal j]
  rw [this, world_move' m n pos col N ρ hρ]

/-- **The step in the world frame**: every robot applies the rule to its neighbourhood as it
is in the world. -/
def wstep (m n : ℕ) (c : GConfig 3 2) : GConfig 3 2 := fun i =>
  moveG m n (c i).pos (Rr (c i).col (fun d => cls (nbhdG m n c (c i).pos d))) id

/-- The step of `vOne32` (`φ = 1`) in the world frame. -/
lemma stepC_world (m n : ℕ) (σ : Fin vOne32.robots → Dir → Dir) (c : GConfig 3 2)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ j, nbhdG m n c (c i).pos (σ i j) = canonR (nbhdG m n c (c i).pos) j)
    :
    stepC vOne32 m n σ c = wstep m n c :=
  funext fun i => world_move m n _ _ _ _ (hσ i).1 (hσ i).2

/-! ## The contents seen by the two robots -/

lemma countG_two {k : ℕ} (c : GConfig k 2) (q : ℕ × ℕ) (j : Fin k) :
    countG c q j = (if (c 0).pos = q ∧ (c 0).col = j then 1 else 0) +
      (if (c 1).pos = q ∧ (c 1).col = j then 1 else 0) := by
  unfold countG
  rw [Finset.card_filter, Fin.sum_univ_two]

/-- The class of a node in the configuration of a state whose two robots are apart. -/
lemma cls_cfg (s : St) (hne : back s.p s.h ≠ s.p) (q : ℕ × ℕ) :
    cls (contentG (cfg s) q) =
      if q = back s.p s.h then .robF else if q = s.p then .robX else .emp := by
  obtain ⟨p, h, c⟩ := s
  simp only at hne ⊢
  unfold contentG
  simp only [List.ofFn_succ, List.ofFn_zero, countG_two, cfg]
  by_cases h1 : q = back p h
  · subst h1
    have h2 : ¬ p = back p h := fun e => hne e.symm
    cases c <;> simp [h2, colOf, cls]
  · by_cases h2 : q = p
    · subst h2
      have h3 : ¬ q = back q h := fun e => hne e.symm
      cases c <;> simp [hne, h3, colOf, cls]
    · have h3 : ¬ back p h = q := fun e => h1 e.symm
      have h4 : ¬ p = q := fun e => h2 e.symm
      simp [h1, h2, h3, h4, cls]

/-! ## Neighbours on the grid -/

/-- The neighbour in the direction `d` exists. -/
def ex (m n : ℕ) (p : ℕ × ℕ) (d : Dir) : Bool := (nbrPos m n p d).isSome

lemma nbr_cases (m n : ℕ) (x q : ℕ × ℕ) (d : Dir) (h : nbrPos m n x d = some q) :
    q.1 < m ∧ q.2 < n ∧
      ((d = 0 ∧ q.1 + 1 = x.1 ∧ q.2 = x.2) ∨ (d = 1 ∧ q.1 = x.1 ∧ q.2 = x.2 + 1) ∨
        (d = 2 ∧ q.1 = x.1 + 1 ∧ q.2 = x.2) ∨ (d = 3 ∧ q.1 = x.1 ∧ q.2 + 1 = x.2)) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨u, v⟩ := q
  fin_cases d <;> simp only [nbrPos] at h <;> split_ifs at h <;> simp_all <;> omega

lemma nbr_ne_self {m n : ℕ} {x q : ℕ × ℕ} {d : Dir} (h : nbrPos m n x d = some q) : q ≠ x := by
  obtain ⟨-, -, h⟩ := nbr_cases m n x q d h
  intro e; subst e
  omega

lemma nbr_inj {m n : ℕ} {x q : ℕ × ℕ} {d d' : Dir} (h : nbrPos m n x d = some q)
    (h' : nbrPos m n x d' = some q) : d = d' := by
  obtain ⟨-, -, h⟩ := nbr_cases m n x q d h
  obtain ⟨-, -, h'⟩ := nbr_cases m n x q d' h'
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
  rcases h' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | rfl | omega

lemma nbr_back {m n : ℕ} {x q : ℕ × ℕ} {d : Dir} (h : nbrPos m n x d = some q) :
    back q d = x := by
  obtain ⟨-, -, h⟩ := nbr_cases m n x q d h
  obtain ⟨a, b⟩ := x
  obtain ⟨u, v⟩ := q
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [back] <;> omega

lemma nbr_opp {m n : ℕ} {x q : ℕ × ℕ} {d : Dir} (hx1 : x.1 < m) (hx2 : x.2 < n)
    (h : nbrPos m n x d = some q) : nbrPos m n q (d + 2) = some x := by
  obtain ⟨-, -, h⟩ := nbr_cases m n x q d h
  obtain ⟨a, b⟩ := x
  obtain ⟨u, v⟩ := q
  simp only at hx1 hx2
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    simp only [nbrPos] <;> simp only [show ((0 : Dir) + 2) = 2 from rfl,
      show ((1 : Dir) + 2) = 3 from rfl, show ((2 : Dir) + 2) = 0 from rfl,
      show ((3 : Dir) + 2) = 1 from rfl] <;> simp <;> (try split_ifs) <;> simp_all

lemma ex_some {m n : ℕ} {x : ℕ × ℕ} {d : Dir} (h : ex m n x d = true) :
    ∃ q, nbrPos m n x d = some q := by
  unfold ex at h
  exact Option.isSome_iff_exists.mp h

/-- On a grid with two rows and two columns, a node has a neighbour in one of two opposite
directions. -/
lemma ex_opp (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (x : ℕ × ℕ) (hx1 : x.1 < m) (hx2 : x.2 < n)
    (d : Dir) : ex m n x d = true ∨ ex m n x (d + 2) = true := by
  obtain ⟨a, b⟩ := x
  simp only at hx1 hx2
  unfold ex
  fin_cases d
  · by_cases ha : a = 0
    · right; subst ha; simp [nbrPos]; omega
    · left; simp [nbrPos, ha]; omega
  · by_cases hb : b + 1 < n
    · left; simp [nbrPos, hb, hx1]
    · right
      have hb0 : b ≠ 0 := by omega
      simp [nbrPos, hb0, hx1]; omega
  · by_cases ha : a + 1 < m
    · left; simp [nbrPos, ha, hx2]
    · right
      have ha0 : a ≠ 0 := by omega
      simp [nbrPos, ha0, hx2]; omega
  · by_cases hb : b = 0
    · right; subst hb; simp [nbrPos]; omega
    · left; simp [nbrPos, hb]; omega

/-! ## One round: the walk of the leader -/

/-- **The two robots are adjacent**: the leader is on the grid and the follower is its
neighbour behind it. -/
def Valid (m n : ℕ) (s : St) : Prop :=
  s.p.1 < m ∧ s.p.2 < n ∧ nbrPos m n s.p (s.h + 2) = some (back s.p s.h)

/-- **The walk of the leader**: the rule `lrule` on the neighbours ahead, on the left, on the
right. -/
def nextA (m n : ℕ) (s : St) : St :=
  match lrule s.c (ex m n s.p s.h) (ex m n s.p (s.h + 3)) (ex m n s.p (s.h + 1)) with
  | some (c', t) =>
    match nbrPos m n s.p (s.h + t) with
    | some q => ⟨q, s.h + t, c'⟩
    | none => s
  | none => s

lemma nextA_of {m n : ℕ} {s : St} {c' : Bool} {t : Fin 4} {q : ℕ × ℕ}
    (h1 : lrule s.c (ex m n s.p s.h) (ex m n s.p (s.h + 3)) (ex m n s.p (s.h + 1)) =
      some (c', t))
    (h2 : nbrPos m n s.p (s.h + t) = some q) : nextA m n s = ⟨q, s.h + t, c'⟩ := by
  unfold nextA
  rw [h1]
  simp only [h2]

lemma lrule_total : ∀ c a l r : Bool, (l = true ∨ r = true) → lrule c a l r ≠ none := by
  decide

lemma lrule_dir : ∀ (c a l r c' : Bool) (t : Fin 4), lrule c a l r = some (c', t) →
    (t = 0 ∧ a = true) ∨ (t = 3 ∧ l = true) ∨ (t = 1 ∧ r = true) := by
  decide

/-- The world classes of the follower's neighbours. -/
def gF (e : Dir → Bool) (h : Dir) : Dir → Cls := fun d =>
  if d = h then .robX else if e d then .emp else .wall

/-- The world classes of the leader's neighbours. -/
def gL (e : Dir → Bool) (h : Dir) : Dir → Cls := fun d =>
  if d = h + 2 then .robF else if e d then .emp else .wall

def e4 (a b c d : Bool) : Dir → Bool := fun j =>
  if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else d

lemma e4_eta (e : Dir → Bool) : e = e4 (e 0) (e 1) (e 2) (e 3) := by
  funext j
  fin_cases j <;> rfl

lemma Rr_gF4 : ∀ (h : Dir) (a b c d : Bool), Rr 0 (gF (e4 a b c d) h) = (0, .step h) := by
  decide +kernel

lemma Rr_gL4 : ∀ (h : Dir) (col a b c d : Bool),
    Rr (colOf col) (gL (e4 a b c d) h) =
      match lrule col (e4 a b c d h) (e4 a b c d (h + 3)) (e4 a b c d (h + 1)) with
      | some (c', t) => (colOf c', .step (h + t))
      | none => (colOf col, .stay) := by
  decide +kernel

lemma Rr_gF (e : Dir → Bool) (h : Dir) : Rr 0 (gF e h) = (0, .step h) := by
  rw [e4_eta e]; exact Rr_gF4 _ _ _ _ _

lemma Rr_gL (e : Dir → Bool) (h : Dir) (col : Bool) :
    Rr (colOf col) (gL e h) =
      match lrule col (e h) (e (h + 3)) (e (h + 1)) with
      | some (c', t) => (colOf c', .step (h + t))
      | none => (colOf col, .stay) := by
  rw [e4_eta e]; exact Rr_gL4 _ _ _ _ _ _

lemma dir_add2 : ∀ h : Dir, h + 2 + 2 = h := by decide

/-- **One round in the world frame is one step of the walk**, and the two robots stay
adjacent. -/
theorem wstep_cfg (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (s : St) (hv : Valid m n s) :
    wstep m n (cfg s) = cfg (nextA m n s) ∧ Valid m n (nextA m n s) := by
  obtain ⟨hp1, hp2, hb⟩ := hv
  set b := back s.p s.h with hbdef
  have hb1 : b.1 < m ∧ b.2 < n := ⟨(nbr_cases m n _ _ _ hb).1, (nbr_cases m n _ _ _ hb).2.1⟩
  have hbp : nbrPos m n b s.h = some s.p := by
    have := nbr_opp hp1 hp2 hb
    rwa [dir_add2] at this
  have hne : b ≠ s.p := nbr_ne_self hb
  -- the next state
  obtain ⟨⟨c', t⟩, hl⟩ : ∃ r, lrule s.c (ex m n s.p s.h) (ex m n s.p (s.h + 3))
      (ex m n s.p (s.h + 1)) = some r := by
    apply Option.ne_none_iff_exists'.mp
    apply lrule_total
    rcases ex_opp m n hm hn s.p hp1 hp2 (s.h + 1) with h | h
    · exact Or.inr h
    · left; rwa [show s.h + 1 + 2 = s.h + 3 by
        generalize s.h = x; revert x; decide] at h
  obtain ⟨q, hq⟩ : ∃ q, nbrPos m n s.p (s.h + t) = some q := by
    apply ex_some
    rcases lrule_dir _ _ _ _ _ _ hl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simpa using h
    · exact h
    · exact h
  have hnext := nextA_of hl hq
  -- the classes of the neighbourhoods
  have hF : (fun d => cls (nbhdG m n (cfg s) b d)) = gF (ex m n b) s.h := by
    funext d
    unfold gF nbhdG
    by_cases hd : d = s.h
    · subst hd; rw [hbp]; simp [cls_cfg s hne, hne.symm, ← hbdef]
    · cases hx : nbrPos m n b d with
      | none => simp [hd, ex, hx, cls]
      | some x =>
        have h1 : x ≠ b := nbr_ne_self hx
        have h2 : x ≠ s.p := fun e => hd (nbr_inj hx (e ▸ hbp))
        simp [hd, ex, hx, cls_cfg s hne, ← hbdef, h1, h2]
  have hL : (fun d => cls (nbhdG m n (cfg s) s.p d)) = gL (ex m n s.p) s.h := by
    funext d
    unfold gL nbhdG
    by_cases hd : d = s.h + 2
    · subst hd; rw [hb]; simp [cls_cfg s hne, ← hbdef]
    · cases hx : nbrPos m n s.p d with
      | none => simp [hd, ex, hx, cls]
      | some x =>
        have h1 : x ≠ s.p := nbr_ne_self hx
        have h2 : x ≠ b := fun e => hd (nbr_inj hx (e ▸ hb))
        simp [hd, ex, hx, cls_cfg s hne, ← hbdef, h1, h2]
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i
    · show moveG m n b (Rr 0 (fun d => cls (nbhdG m n (cfg s) b d))) id = _
      rw [hF, Rr_gF, hnext]
      simp only [moveG, id, hbp, cfg]
      rw [nbr_back hq]
      rfl
    · show moveG m n s.p (Rr (colOf s.c) (fun d => cls (nbhdG m n (cfg s) s.p d))) id = _
      rw [hL, Rr_gL, hl, hnext]
      simp only [moveG, id, hq, cfg]
      rfl
  · rw [hnext]
    obtain ⟨hq1, hq2, -⟩ := nbr_cases m n _ _ _ hq
    refine ⟨hq1, hq2, ?_⟩
    simp only
    rw [nbr_back hq]
    exact nbr_opp hp1 hp2 hq


/-! ## The walk -/

section walk

variable {m n : ℕ}

lemma nb0 {r x : ℕ} (h : 1 ≤ r) (hr : r < m) (hx : x < n) :
    nbrPos m n (r, x) 0 = some (r - 1, x) := by
  have : r ≠ 0 := by omega
  simp [nbrPos, this, hx]; omega

lemma nb1 {r x : ℕ} (hr : r < m) (h : x + 1 < n) : nbrPos m n (r, x) 1 = some (r, x + 1) := by
  simp [nbrPos, hr, h]

lemma nb2 {r x : ℕ} (h : r + 1 < m) (hx : x < n) : nbrPos m n (r, x) 2 = some (r + 1, x) := by
  simp [nbrPos, h, hx]

lemma nb3 {r x : ℕ} (h : 1 ≤ x) (hr : r < m) (hx : x < n) :
    nbrPos m n (r, x) 3 = some (r, x - 1) := by
  have : x ≠ 0 := by omega
  simp [nbrPos, this, hr]; omega

lemma ex0 {r x : ℕ} (hr : r < m) (hx : x < n) : ex m n (r, x) 0 = decide (1 ≤ r) := by
  by_cases h : 1 ≤ r
  · simp [ex, nb0 h hr hx, h]
  · have : r = 0 := by omega
    subst this; simp [ex, nbrPos]

lemma ex1 {r x : ℕ} (hr : r < m) (hx : x < n) : ex m n (r, x) 1 = decide (x + 1 < n) := by
  by_cases h : x + 1 < n
  · simp [ex, nb1 hr h, h]
  · simp [ex, nbrPos, hr, h]

lemma ex2 {r x : ℕ} (hr : r < m) (hx : x < n) : ex m n (r, x) 2 = decide (r + 1 < m) := by
  by_cases h : r + 1 < m
  · simp [ex, nb2 h hx, h]
  · simp [ex, nbrPos, hx, h]

lemma ex3 {r x : ℕ} (hr : r < m) (hx : x < n) : ex m n (r, x) 3 = decide (1 ≤ x) := by
  by_cases h : 1 ≤ x
  · simp [ex, nb3 h hr hx, h]
  · have : x = 0 := by omega
    subst this; simp [ex, nbrPos]

/-- Evaluates a step of the walk: the existence of the three neighbours, the rule, the target. -/
macro "walk_step" : tactic => `(tactic| (
  refine (nextA_of (c' := _) (t := _) ?_ ?_).trans ?_
  rotate_left 2
  all_goals (try simp only [show ((0 : Dir) + 3) = 3 from rfl, show ((0 : Dir) + 1) = 1 from rfl,
    show ((1 : Dir) + 3) = 0 from rfl, show ((1 : Dir) + 1) = 2 from rfl,
    show ((2 : Dir) + 3) = 1 from rfl, show ((2 : Dir) + 1) = 3 from rfl,
    show ((3 : Dir) + 3) = 2 from rfl, show ((3 : Dir) + 1) = 0 from rfl])))

/-- The leader moves straight east. -/
lemma nx_E {r x : ℕ} {c : Bool} (hr : r < m) (hx : x + 1 < n)
    (hc : (c = true ∧ 1 ≤ r) ∨ (c = false ∧ r + 1 < m)) :
    nextA m n ⟨(r, x), 1, c⟩ = ⟨(r, x + 1), 1, c⟩ := by
  have h := nextA_of (m := m) (n := n) (s := ⟨(r, x), 1, c⟩) (c' := c) (t := 0) (q := (r, x + 1))
    ?_ (nb1 hr hx)
  · exact h
  · show lrule c (ex m n (r, x) 1) (ex m n (r, x) 0) (ex m n (r, x) 2) = some (c, 0)
    rw [ex1 hr (by omega), ex0 hr (by omega), ex2 hr (by omega)]
    rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [lrule, h, hx]

/-- The leader moves straight west. -/
lemma nx_W {r x : ℕ} {c : Bool} (hr : r < m) (hxn : x < n) (hx : 1 ≤ x)
    (hc : (c = true ∧ r + 1 < m) ∨ (c = false ∧ 1 ≤ r)) :
    nextA m n ⟨(r, x), 3, c⟩ = ⟨(r, x - 1), 3, c⟩ := by
  have h := nextA_of (m := m) (n := n) (s := ⟨(r, x), 3, c⟩) (c' := c) (t := 0) (q := (r, x - 1))
    ?_ (nb3 hx hr hxn)
  · exact h
  · show lrule c (ex m n (r, x) 3) (ex m n (r, x) 2) (ex m n (r, x) 0) = some (c, 0)
    rw [ex3 hr hxn, ex0 hr hxn, ex2 hr hxn]
    rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [lrule, h, hx]

lemma iter_E {r x : ℕ} {c : Bool} (hr : r < m)
    (hc : (c = true ∧ 1 ≤ r) ∨ (c = false ∧ r + 1 < m)) :
    ∀ k, x + k < n → (nextA m n)^[k] ⟨(r, x), 1, c⟩ = ⟨(r, x + k), 1, c⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), nx_E hr (by omega) hc]
    rfl

lemma iter_W {r x : ℕ} {c : Bool} (hr : r < m) (hxn : x < n)
    (hc : (c = true ∧ r + 1 < m) ∨ (c = false ∧ 1 ≤ r)) :
    ∀ k, k ≤ x → (nextA m n)^[k] ⟨(r, x), 3, c⟩ = ⟨(r, x - k), 3, c⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), nx_W hr (by omega) (by omega) hc,
      Nat.sub_sub]

/-- **A row traversed east**: one step from the arrival onto `(r, 1)`, then straight to the
east wall, then one step to the next arrival; `n` rounds, every node of the row visited. -/
lemma rowE {r : ℕ} {cT : Bool} (A Z : St) (hn : 2 ≤ n) (hr : r < m) (hA : A.p = (r, 0))
    (h1 : nextA m n A = ⟨(r, 1), 1, cT⟩)
    (hc : (cT = true ∧ 1 ≤ r) ∨ (cT = false ∧ r + 1 < m))
    (hZ : nextA m n ⟨(r, n - 1), 1, cT⟩ = Z) :
    (nextA m n)^[n] A = Z ∧ ∀ y < n, ∃ k < n, ((nextA m n)^[k] A).p = (r, y) := by
  have hmid : ∀ k, k ≤ n - 2 → (nextA m n)^[k + 1] A = ⟨(r, 1 + k), 1, cT⟩ := by
    intro k hk
    rw [Function.iterate_succ_apply, h1, iter_E hr hc k (by omega)]
  refine ⟨?_, ?_⟩
  · have e : (nextA m n)^[n] A = (nextA m n)^[(n - 2 + 1) + 1] A := by congr 1; omega
    rw [e, Function.iterate_succ_apply', hmid _ le_rfl, show 1 + (n - 2) = n - 1 by omega, hZ]
  · intro y hy
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · exact ⟨0, by omega, hA⟩
    · refine ⟨(y - 1) + 1, by omega, ?_⟩
      rw [hmid _ (by omega)]
      ext <;> simp; omega

/-- **A row traversed west**. -/
lemma rowW {r : ℕ} {cT : Bool} (A Z : St) (hn : 2 ≤ n) (hr : r < m) (hA : A.p = (r, n - 1))
    (h1 : nextA m n A = ⟨(r, n - 2), 3, cT⟩)
    (hc : (cT = true ∧ r + 1 < m) ∨ (cT = false ∧ 1 ≤ r))
    (hZ : nextA m n ⟨(r, 0), 3, cT⟩ = Z) :
    (nextA m n)^[n] A = Z ∧ ∀ y < n, ∃ k < n, ((nextA m n)^[k] A).p = (r, y) := by
  have hmid : ∀ k, k ≤ n - 2 → (nextA m n)^[k + 1] A = ⟨(r, n - 2 - k), 3, cT⟩ := by
    intro k hk
    rw [Function.iterate_succ_apply, h1, iter_W hr (by omega) hc k (by omega)]
  refine ⟨?_, ?_⟩
  · have e : (nextA m n)^[n] A = (nextA m n)^[(n - 2 + 1) + 1] A := by congr 1; omega
    rw [e, Function.iterate_succ_apply', hmid _ le_rfl, show n - 2 - (n - 2) = 0 by omega, hZ]
  · intro y hy
    rcases Nat.lt_or_ge y (n - 1) with hy1 | hy1
    · refine ⟨(n - 2 - y) + 1, by omega, ?_⟩
      rw [hmid _ (by omega)]
      ext <;> simp; omega
    · exact ⟨0, by omega, by show A.p = (r, y); rw [hA]; congr 1; omega⟩


/-! ### The turns

Row `r` is traversed east when `r` is odd and west when `r` is even.  The group arrives in it
vertically, going down (`arrD`) or up (`arrU`), at its west end (`r` odd) or at its east end
(`r` even). -/

/-- The arrival in row `r` going down. -/
def arrD (n r : ℕ) : St := if r % 2 = 1 then ⟨(r, 0), 2, false⟩ else ⟨(r, n - 1), 2, true⟩

/-- The arrival in row `r` going up. -/
def arrU (n r : ℕ) : St := if r % 2 = 1 then ⟨(r, 0), 0, true⟩ else ⟨(r, n - 1), 0, false⟩

lemma t_dn_odd {r : ℕ} (hr : r < m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, 0), 2, false⟩ = ⟨(r, 1), 1, true⟩ :=
  (nextA_of (s := ⟨(r, 0), 2, false⟩) (c' := true) (t := 3) (q := (r, 1))
    (by show lrule false (ex m n (r, 0) 2) (ex m n (r, 0) 1) (ex m n (r, 0) 3) = _
        rw [ex2 hr (by omega), ex1 hr (by omega), ex3 hr (by omega)]
        rw [decide_eq_true (show 0 + 1 < n by omega), decide_eq_false (show ¬ (1 ≤ 0) by omega)]
        cases decide (r + 1 < m) <;> rfl)
    (by show nbrPos m n (r, 0) 1 = _; exact nb1 hr (by omega)))

lemma t_dn_even {r : ℕ} (hr : r < m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, n - 1), 2, true⟩ = ⟨(r, n - 2), 3, false⟩ :=
  (nextA_of (s := ⟨(r, n - 1), 2, true⟩) (c' := false) (t := 1) (q := (r, n - 2))
    (by show lrule true (ex m n (r, n - 1) 2) (ex m n (r, n - 1) 1) (ex m n (r, n - 1) 3) = _
        rw [ex2 hr (by omega), ex1 hr (by omega), ex3 hr (by omega)]
        rw [decide_eq_false (show ¬ (n - 1 + 1 < n) by omega), decide_eq_true (show 1 ≤ n - 1 by omega)]
        cases decide (r + 1 < m) <;> rfl)
    (by show nbrPos m n (r, n - 1) 3 = _
        rw [nb3 (by omega) hr (by omega)]; congr 2))

lemma t_up_odd {r : ℕ} (hr : r < m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, 0), 0, true⟩ = ⟨(r, 1), 1, false⟩ :=
  (nextA_of (s := ⟨(r, 0), 0, true⟩) (c' := false) (t := 1) (q := (r, 1))
    (by show lrule true (ex m n (r, 0) 0) (ex m n (r, 0) 3) (ex m n (r, 0) 1) = _
        rw [ex0 hr (by omega), ex3 hr (by omega), ex1 hr (by omega)]
        rw [decide_eq_false (show ¬ (1 ≤ 0) by omega), decide_eq_true (show 0 + 1 < n by omega)]
        cases decide (1 ≤ r) <;> rfl)
    (by show nbrPos m n (r, 0) 1 = _; exact nb1 hr (by omega)))

lemma t_up_even {r : ℕ} (hr : r < m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, n - 1), 0, false⟩ = ⟨(r, n - 2), 3, true⟩ :=
  (nextA_of (s := ⟨(r, n - 1), 0, false⟩) (c' := true) (t := 3) (q := (r, n - 2))
    (by show lrule false (ex m n (r, n - 1) 0) (ex m n (r, n - 1) 3) (ex m n (r, n - 1) 1) = _
        rw [ex0 hr (by omega), ex3 hr (by omega), ex1 hr (by omega)]
        rw [decide_eq_true (show 1 ≤ n - 1 by omega), decide_eq_false (show ¬ (n - 1 + 1 < n) by omega)]
        cases decide (1 ≤ r) <;> rfl)
    (by show nbrPos m n (r, n - 1) 3 = _
        rw [nb3 (by omega) hr (by omega)]; congr 2))

/-- End of an east row going down, not the last row: turn right, down. -/
lemma e_dn_odd {r : ℕ} (h1 : 1 ≤ r) (hr : r + 1 < m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, n - 1), 1, true⟩ = ⟨(r + 1, n - 1), 2, true⟩ :=
  (nextA_of (s := ⟨(r, n - 1), 1, true⟩) (c' := true) (t := 1) (q := (r + 1, n - 1))
    (by show lrule true (ex m n (r, n - 1) 1) (ex m n (r, n - 1) 0) (ex m n (r, n - 1) 2) = _
        rw [ex1 (by omega) (by omega), ex0 (by omega) (by omega), ex2 (by omega) (by omega)]
        rw [decide_eq_false (show ¬ (n - 1 + 1 < n) by omega), decide_eq_true (show 1 ≤ r by omega), decide_eq_true (show r + 1 < m by omega)]
        rfl)
    (by show nbrPos m n (r, n - 1) 2 = _; exact nb2 hr (by omega)))

/-- End of an east row, the last row: the corner, turn left, up. -/
lemma e_dn_odd_bot {r : ℕ} (h1 : 1 ≤ r) (hr : r + 1 = m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, n - 1), 1, true⟩ = ⟨(r - 1, n - 1), 0, false⟩ :=
  (nextA_of (s := ⟨(r, n - 1), 1, true⟩) (c' := false) (t := 3) (q := (r - 1, n - 1))
    (by show lrule true (ex m n (r, n - 1) 1) (ex m n (r, n - 1) 0) (ex m n (r, n - 1) 2) = _
        rw [ex1 (by omega) (by omega), ex0 (by omega) (by omega), ex2 (by omega) (by omega)]
        rw [decide_eq_false (show ¬ (n - 1 + 1 < n) by omega), decide_eq_true (show 1 ≤ r by omega), decide_eq_false (show ¬ (r + 1 < m) by omega)]
        rfl)
    (by show nbrPos m n (r, n - 1) 0 = _; exact nb0 h1 (by omega) (by omega)))

/-- End of a west row going down, not the last row: turn left, down. -/
lemma e_dn_even {r : ℕ} (h1 : 1 ≤ r) (hr : r + 1 < m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, 0), 3, false⟩ = ⟨(r + 1, 0), 2, false⟩ :=
  (nextA_of (s := ⟨(r, 0), 3, false⟩) (c' := false) (t := 3) (q := (r + 1, 0))
    (by show lrule false (ex m n (r, 0) 3) (ex m n (r, 0) 2) (ex m n (r, 0) 0) = _
        rw [ex3 (by omega) (by omega), ex2 (by omega) (by omega), ex0 (by omega) (by omega)]
        rw [decide_eq_false (show ¬ (1 ≤ 0) by omega), decide_eq_true (show r + 1 < m by omega), decide_eq_true (show 1 ≤ r by omega)]
        rfl)
    (by show nbrPos m n (r, 0) 2 = _; exact nb2 hr (by omega)))

/-- End of a west row, the last row: the corner, turn right, up. -/
lemma e_dn_even_bot {r : ℕ} (h1 : 1 ≤ r) (hr : r + 1 = m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, 0), 3, false⟩ = ⟨(r - 1, 0), 0, true⟩ :=
  (nextA_of (s := ⟨(r, 0), 3, false⟩) (c' := true) (t := 1) (q := (r - 1, 0))
    (by show lrule false (ex m n (r, 0) 3) (ex m n (r, 0) 2) (ex m n (r, 0) 0) = _
        rw [ex3 (by omega) (by omega), ex2 (by omega) (by omega), ex0 (by omega) (by omega)]
        rw [decide_eq_false (show ¬ (1 ≤ 0) by omega), decide_eq_false (show ¬ (r + 1 < m) by omega), decide_eq_true (show 1 ≤ r by omega)]
        rfl)
    (by show nbrPos m n (r, 0) 0 = _; exact nb0 h1 (by omega) (by omega)))

/-- End of an east row going up: turn left, up. -/
lemma e_up_odd {r : ℕ} (h1 : 1 ≤ r) (hr : r + 1 < m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, n - 1), 1, false⟩ = ⟨(r - 1, n - 1), 0, false⟩ :=
  (nextA_of (s := ⟨(r, n - 1), 1, false⟩) (c' := false) (t := 3) (q := (r - 1, n - 1))
    (by show lrule false (ex m n (r, n - 1) 1) (ex m n (r, n - 1) 0) (ex m n (r, n - 1) 2) = _
        rw [ex1 (by omega) (by omega), ex0 (by omega) (by omega), ex2 (by omega) (by omega)]
        rw [decide_eq_false (show ¬ (n - 1 + 1 < n) by omega), decide_eq_true (show 1 ≤ r by omega), decide_eq_true (show r + 1 < m by omega)]
        rfl)
    (by show nbrPos m n (r, n - 1) 0 = _; exact nb0 h1 (by omega) (by omega)))

/-- End of a west row going up, not the first row: turn right, up. -/
lemma e_up_even {r : ℕ} (h1 : 1 ≤ r) (hr : r + 1 < m) (hn : 2 ≤ n) :
    nextA m n ⟨(r, 0), 3, true⟩ = ⟨(r - 1, 0), 0, true⟩ :=
  (nextA_of (s := ⟨(r, 0), 3, true⟩) (c' := true) (t := 1) (q := (r - 1, 0))
    (by show lrule true (ex m n (r, 0) 3) (ex m n (r, 0) 2) (ex m n (r, 0) 0) = _
        rw [ex3 (by omega) (by omega), ex2 (by omega) (by omega), ex0 (by omega) (by omega)]
        rw [decide_eq_false (show ¬ (1 ≤ 0) by omega), decide_eq_true (show r + 1 < m by omega), decide_eq_true (show 1 ≤ r by omega)]
        rfl)
    (by show nbrPos m n (r, 0) 0 = _; exact nb0 h1 (by omega) (by omega)))

/-- End of the first row (west, going up): the corner, turn left, down. -/
lemma e_up_top (hm : 2 ≤ m) (hn : 2 ≤ n) :
    nextA m n ⟨(0, 0), 3, true⟩ = ⟨(1, 0), 2, false⟩ :=
  (nextA_of (s := ⟨(0, 0), 3, true⟩) (c' := false) (t := 3) (q := (1, 0))
    (by show lrule true (ex m n (0, 0) 3) (ex m n (0, 0) 2) (ex m n (0, 0) 0) = _
        rw [ex3 (by omega) (by omega), ex2 (by omega) (by omega), ex0 (by omega) (by omega)]
        rw [decide_eq_false (show ¬ (1 ≤ 0) by omega), decide_eq_true (show 0 + 1 < m by omega)]
        rfl)
    (by show nbrPos m n (0, 0) 2 = _; exact nb2 (by omega) (by omega)))

/-! ### The rows -/

/-- A row going down, not the last one. -/
lemma row_dn {r : ℕ} (h1 : 1 ≤ r) (hr : r + 1 < m) (hn : 2 ≤ n) :
    (nextA m n)^[n] (arrD n r) = arrD n (r + 1) ∧
      ∀ y < n, ∃ k < n, ((nextA m n)^[k] (arrD n r)).p = (r, y) := by
  rcases Nat.mod_two_eq_zero_or_one r with he | ho
  · have hA : arrD n r = ⟨(r, n - 1), 2, true⟩ := by simp [arrD, he]
    have hZ : arrD n (r + 1) = ⟨(r + 1, 0), 2, false⟩ := by
      simp [arrD, show (r + 1) % 2 = 1 by omega]
    rw [hA, hZ]
    exact rowW _ _ hn (by omega) rfl (t_dn_even (by omega) hn) (Or.inr ⟨rfl, h1⟩)
      (e_dn_even h1 hr hn)
  · have hA : arrD n r = ⟨(r, 0), 2, false⟩ := by simp [arrD, ho]
    have hZ : arrD n (r + 1) = ⟨(r + 1, n - 1), 2, true⟩ := by
      simp [arrD, show (r + 1) % 2 = 0 by omega]
    rw [hA, hZ]
    exact rowE _ _ hn (by omega) rfl (t_dn_odd (by omega) hn) (Or.inl ⟨rfl, h1⟩)
      (e_dn_odd h1 hr hn)

/-- The last row (going down), then up. -/
lemma row_bottom {r : ℕ} (h1 : 1 ≤ r) (hr : r + 1 = m) (hn : 2 ≤ n) :
    (nextA m n)^[n] (arrD n r) = arrU n (r - 1) ∧
      ∀ y < n, ∃ k < n, ((nextA m n)^[k] (arrD n r)).p = (r, y) := by
  rcases Nat.mod_two_eq_zero_or_one r with he | ho
  · have hA : arrD n r = ⟨(r, n - 1), 2, true⟩ := by simp [arrD, he]
    have hZ : arrU n (r - 1) = ⟨(r - 1, 0), 0, true⟩ := by
      simp [arrU, show (r - 1) % 2 = 1 by omega]
    rw [hA, hZ]
    exact rowW _ _ hn (by omega) rfl (t_dn_even (by omega) hn) (Or.inr ⟨rfl, h1⟩)
      (e_dn_even_bot h1 hr hn)
  · have hA : arrD n r = ⟨(r, 0), 2, false⟩ := by simp [arrD, ho]
    have hZ : arrU n (r - 1) = ⟨(r - 1, n - 1), 0, false⟩ := by
      simp [arrU, show (r - 1) % 2 = 0 by omega]
    rw [hA, hZ]
    exact rowE _ _ hn (by omega) rfl (t_dn_odd (by omega) hn) (Or.inl ⟨rfl, h1⟩)
      (e_dn_odd_bot h1 hr hn)

/-- A row going up, not the first one. -/
lemma row_up {r : ℕ} (h1 : 1 ≤ r) (hr : r + 1 < m) (hn : 2 ≤ n) :
    (nextA m n)^[n] (arrU n r) = arrU n (r - 1) ∧
      ∀ y < n, ∃ k < n, ((nextA m n)^[k] (arrU n r)).p = (r, y) := by
  rcases Nat.mod_two_eq_zero_or_one r with he | ho
  · have hA : arrU n r = ⟨(r, n - 1), 0, false⟩ := by simp [arrU, he]
    have hZ : arrU n (r - 1) = ⟨(r - 1, 0), 0, true⟩ := by
      simp [arrU, show (r - 1) % 2 = 1 by omega]
    rw [hA, hZ]
    exact rowW _ _ hn (by omega) rfl (t_up_even (by omega) hn) (Or.inl ⟨rfl, hr⟩)
      (e_up_even h1 hr hn)
  · have hA : arrU n r = ⟨(r, 0), 0, true⟩ := by simp [arrU, ho]
    have hZ : arrU n (r - 1) = ⟨(r - 1, n - 1), 0, false⟩ := by
      simp [arrU, show (r - 1) % 2 = 0 by omega]
    rw [hA, hZ]
    exact rowE _ _ hn (by omega) rfl (t_up_odd (by omega) hn) (Or.inr ⟨rfl, hr⟩)
      (e_up_odd h1 hr hn)

/-- The first row (going up), then down. -/
lemma row_top (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (nextA m n)^[n] (arrU n 0) = arrD n 1 ∧
      ∀ y < n, ∃ k < n, ((nextA m n)^[k] (arrU n 0)).p = (0, y) := by
  have hA : arrU n 0 = ⟨(0, n - 1), 0, false⟩ := by simp [arrU]
  have hZ : arrD n 1 = ⟨(1, 0), 2, false⟩ := by simp [arrD]
  rw [hA, hZ]
  exact rowW _ _ hn (by omega) rfl (t_up_even (by omega) hn) (Or.inl ⟨rfl, by omega⟩)
    (e_up_top hm hn)

/-! ### The cycle -/

/-- The `j`-th arrival of the cycle: down through the rows `1, …, m - 1`, then up through
`m - 2, …, 0`. -/
def seqA (m n j : ℕ) : St := if j < m - 1 then arrD n (j + 1) else arrU n (2 * m - 3 - j)

lemma seqA_lt {j : ℕ} (h : j < m - 1) : seqA m n j = arrD n (j + 1) := by simp [seqA, h]

lemma seqA_ge {j : ℕ} (h : ¬ j < m - 1) : seqA m n j = arrU n (2 * m - 3 - j) := by
  simp [seqA, h]

lemma seqA_zero (hm : 2 ≤ m) : seqA m n 0 = s0 := by
  simp [seqA, show 0 < m - 1 by omega, arrD, s0]

lemma seqA_step (hm : 2 ≤ m) (hn : 2 ≤ n) (j : ℕ) (hj : j + 1 < 2 * (m - 1)) :
    (nextA m n)^[n] (seqA m n j) = seqA m n (j + 1) := by
  by_cases h1 : j + 1 < m - 1
  · rw [seqA_lt (by omega), seqA_lt h1]
    exact (row_dn (by omega) (by omega) hn).1
  · by_cases h2 : j + 1 = m - 1
    · rw [seqA_lt (by omega), seqA_ge (by omega),
        show 2 * m - 3 - (j + 1) = j + 1 - 1 by omega]
      exact (row_bottom (by omega) (by omega) hn).1
    · rw [seqA_ge (by omega), seqA_ge (by omega),
        show 2 * m - 3 - (j + 1) = 2 * m - 3 - j - 1 by omega]
      exact (row_up (by omega) (by omega) hn).1

lemma iter_seqA (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∀ j, j < 2 * (m - 1) → (nextA m n)^[n * j] s0 = seqA m n j := by
  intro j
  induction j with
  | zero => intro _; rw [seqA_zero hm]; rfl
  | succ j ih =>
    intro hj
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih (by omega), seqA_step hm hn j hj]

/-- **The walk is periodic**, with period `2n(m - 1)`. -/
lemma iter_period (hm : 2 ≤ m) (hn : 2 ≤ n) : (nextA m n)^[n * (2 * (m - 1))] s0 = s0 := by
  have e : n * (2 * (m - 1)) = n + n * (2 * m - 3) := by
    rw [show 2 * (m - 1) = (2 * m - 3) + 1 by omega, Nat.mul_succ, Nat.add_comm]
  rw [e, Function.iterate_add_apply, iter_seqA hm hn _ (by omega)]
  have : seqA m n (2 * m - 3) = arrU n 0 := by
    rw [seqA_ge (by omega), Nat.sub_self]
  rw [this, (row_top hm hn).1]
  simp [arrD, s0]

/-- **Every node is the leader's node at some round of the first period.** -/
lemma covers (hm : 2 ≤ m) (hn : 2 ≤ n) (r y : ℕ) (hr : r < m) (hy : y < n) :
    ∃ i, ((nextA m n)^[i] s0).p = (r, y) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · obtain ⟨k, -, hk⟩ := (row_top hm hn).2 y hy
    refine ⟨k + n * (2 * m - 3), ?_⟩
    rw [Function.iterate_add_apply, iter_seqA hm hn _ (by omega)]
    have : seqA m n (2 * m - 3) = arrU n 0 := by
      rw [seqA_ge (by omega), Nat.sub_self]
    rw [this]; exact hk
  · have hs : seqA m n (r - 1) = arrD n r := by
      rw [seqA_lt (by omega), Nat.sub_add_cancel hr0]
    have hcov : ∀ y < n, ∃ k < n, ((nextA m n)^[k] (arrD n r)).p = (r, y) := by
      by_cases hb : r + 1 < m
      · exact (row_dn hr0 hb hn).2
      · exact (row_bottom hr0 (by omega) hn).2
    obtain ⟨k, -, hk⟩ := hcov y hy
    refine ⟨k + n * (r - 1), ?_⟩
    rw [Function.iterate_add_apply, iter_seqA hm hn _ (by omega), hs]
    exact hk

/-- **Every node is the leader's node infinitely often.** -/
lemma covers_often (hm : 2 ≤ m) (hn : 2 ≤ n) (r y : ℕ) (hr : r < m) (hy : y < n) (t : ℕ) :
    ∃ t', t ≤ t' ∧ ((nextA m n)^[t'] s0).p = (r, y) := by
  obtain ⟨i, hi⟩ := covers hm hn r y hr hy
  set P := n * (2 * (m - 1)) with hP
  have hP1 : 1 ≤ P := Nat.mul_pos (by omega) (by omega)
  refine ⟨i + P * t, ?_, ?_⟩
  · nlinarith
  · rw [Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed (iter_period hm hn)]
    exact hi

end walk

/-! ## `V^one_32` explores every grid it admits -/

lemma valid_s0 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : Valid m n s0 := by
  refine ⟨by show 1 < m; omega, by show 0 < n; omega, ?_⟩
  show nbrPos m n (1, 0) 0 = some (back (1, 0) 2)
  rw [nb0 le_rfl (by omega) (by omega)]
  rfl

/-- **The run of `V^one_32` is the walk**, for every admissible scheduler. -/
theorem runC_walk (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (σ : ℕ → Fin vOne32.robots → Dir → Dir)
    (hσ : AdmissibleC vOne32 m n σ) :
    ∀ t, runC vOne32 m n σ t = cfg ((nextA m n)^[t] s0) ∧ Valid m n ((nextA m n)^[t] s0) := by
  intro t
  induction t with
  | zero => exact ⟨rfl, valid_s0 m n hm hn⟩
  | succ t ih =>
    obtain ⟨hrun, hv⟩ := ih
    have hσt := hσ t
    rw [hrun] at hσt
    have := wstep_cfg m n hm hn _ hv
    refine ⟨?_, ?_⟩
    · show stepC vOne32 m n (σ t) (runC vOne32 m n σ t) = _
      rw [hrun, stepC_world m n (σ t) _ hσt, this.1, Function.iterate_succ_apply']
    · rw [Function.iterate_succ_apply']; exact this.2

/-- **[Bramas2023Chirality], Theorem 5: `V^one_32` (two robots, three colours) explores every
grid with at least two rows and two columns perpetually**, `φ = 1`, common chirality, for every
admissible scheduler. -/
theorem vOne32_solves (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : PerpC vOne32 m n := by
  refine ⟨fun i => ?_, fun σ hσ => ?_⟩
  · fin_cases i
    · show 0 < m ∧ 0 < n; omega
    · show 1 < m ∧ 0 < n; omega
  · intro u hu t
    obtain ⟨r, y⟩ := u
    have hu' : r < m ∧ y < n := by simpa [allNodes, Finset.mem_product] using hu
    obtain ⟨t', ht', hp⟩ := covers_often hm hn r y hu'.1 hu'.2 t
    refine ⟨t', ht', ⟨1, by decide⟩, ?_⟩
    rw [(runC_walk m n hm hn σ hσ t').1]
    exact hp

/-! ## `φ = 2`: the same rule on the four neighbours of the `φ = 2` view -/

/-- **`V^one_32` at `φ = 2`**: the rule `Rr` on the four nodes at distance one of the canonical
`φ = 2` view (the eight nodes at distance two are ignored). -/
def vOne32R2 : GridAlgoR2 where
  robots := 2
  colours := 3
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := Rr v.own (fun d => cls (at2 v.nb (idxD d)))
  start _ _ := cfg s0

lemma stepR2_world (m n : ℕ) (σ : Fin vOne32R2.robots → Dir → Dir) (c : GConfig 3 2)
    (hσ : ∀ i, OkR2 m n c i (σ i)) : stepR2 vOne32R2 m n σ c = wstep m n c := by
  funext i
  obtain ⟨hρ, hreal⟩ := hσ i
  show moveG m n (c i).pos
      (Rr (c i).col (fun d => cls (at2 (canon2R m n c (c i).pos) (idxD d)))) (σ i) = _
  have : (fun d => cls (at2 (canon2R m n c (c i).pos) (idxD d))) =
      fun d => cls (nbhdG m n c (c i).pos (σ i d)) := by
    funext d; rw [← hreal, at2_copy2 m n c _ _ hρ d]
  rw [this, world_move' m n _ _ _ _ hρ]
  rfl

theorem runR2_walk (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (σ : ℕ → Fin vOne32R2.robots → Dir → Dir) (hσ : AdmissibleR2 vOne32R2 m n σ) :
    ∀ t, runR2 vOne32R2 m n σ t = cfg ((nextA m n)^[t] s0) ∧ Valid m n ((nextA m n)^[t] s0) := by
  intro t
  induction t with
  | zero => exact ⟨rfl, valid_s0 m n hm hn⟩
  | succ t ih =>
    obtain ⟨hrun, hv⟩ := ih
    have hσt : ∀ i, OkR2 m n (cfg ((nextA m n)^[t] s0)) i (σ t i) := by
      intro i; have := hσ t i; rwa [hrun] at this
    have := wstep_cfg m n hm hn _ hv
    refine ⟨?_, ?_⟩
    · show stepR2 vOne32R2 m n (σ t) (runR2 vOne32R2 m n σ t) = _
      rw [hrun, stepR2_world m n (σ t) _ hσt, this.1, Function.iterate_succ_apply']
    · rw [Function.iterate_succ_apply']; exact this.2

/-- **`V^one_32` at `φ = 2`**: two robots, three colours, explore every grid with at least two
rows and two columns perpetually, for every admissible scheduler. -/
theorem vOne32R2_solves (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : PerpR2 vOne32R2 m n := by
  refine ⟨fun i => ?_, fun σ hσ => ?_⟩
  · fin_cases i
    · show 0 < m ∧ 0 < n; omega
    · show 1 < m ∧ 0 < n; omega
  · intro u hu t
    obtain ⟨r, y⟩ := u
    have hu' : r < m ∧ y < n := by simpa [allNodes, Finset.mem_product] using hu
    obtain ⟨t', ht', hp⟩ := covers_often hm hn r y hu'.1 hu'.2 t
    refine ⟨t', ht', ⟨1, by decide⟩, ?_⟩
    rw [(runR2_walk m n hm hn σ hσ t').1]
    exact hp

end MobilityMatters.Theorems.GridPerpetualVOne32

#print axioms MobilityMatters.Theorems.GridPerpetualVOne32.vOne32_solves
#print axioms MobilityMatters.Theorems.GridPerpetualVOne32.vOne32R2_solves
