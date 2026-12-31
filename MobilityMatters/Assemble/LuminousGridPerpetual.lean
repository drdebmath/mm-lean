module

public import MobilityMatters.Assemble.LuminousGridVariants

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# The assemblers of `grid-fsync-perpetual-chirality` and `grid-fsync-perpetual-chirality-phi2`

The survey's variants "Grids, FSYNC, perpetual, chirality, `φ = 1`"
(`grid-fsync-perpetual-chirality`) and "Grids, FSYNC, perpetual, chirality, `φ = 2`"
(`grid-fsync-perpetual-chirality-phi2`), whose source is Bramas, Lafourcade and Devismes
([Bramas2023Chirality], TCS 977, 2023, §2), on the grid model of `Assemble/LuminousGrid.lean`
and `Assemble/LuminousGridVariants.lean`.

* **Robots and algorithms.** A team of `robots ≥ 1` robots whose only memory is a light of
  `colours ≥ 1` colours; a rule table on the views (a new colour and a move in the frame of
  the view); a designated start on every grid (the paper's `Init(G)` is a non-empty set; a
  designated start is one of its elements, see "Directions" below).  The rule reads only the
  view, so the robots do not know the size of the grid.
* **Chirality** (§2.2: "the set IT of indistinguishable transformations contains the rotations
  of angle 0, π/2, π and 3π/2"; "robots are self-inconsistent"): the robot sees the canonical
  view, the least of the four **rotated** copies of its neighbourhood, and the scheduler gives
  it, in every round, a rotation that realises it; the move is read in that rotation.
  * `φ = 1`: exactly the model of `grid-fsync-stop-chirality` (`GridAlgo`, `viewR`, `stepC`,
    `runC`, `AdmissibleC`; the canonical copy is `canonR`).
  * `φ = 2`: the contents of the twelve nodes at Manhattan distance one or two, in the order
    `offs` of the paper's view (`copy2`); the canonical copy is the least of the four rotated
    copies for a fixed total order on views (`canon2R`; any fixed total order gives the same
    model up to a renaming of the views, since the rule is an arbitrary table).  The
    algorithm is a `GridAlgoR2`, the round `stepR2`, the scheduler `AdmissibleR2`.
* **FSYNC**: every robot looks, computes and moves in every round.
* **Instances** (`PGridWorld`): the `m × n` grids, `m, n ≥ 1`; an algorithm of `k` robots
  **admits** the grids with at least `k` rows and `k` columns (§2.4, "every finite grid with
  at least n lines and n columns").
* **Goal** (`PerpC`, `PerpR2`): the start is on the grid and, for every admissible scheduler,
  every node is occupied infinitely often (§2.4, Perpetual Finite Grid Exploration).
* **Measures**: the team (`agents`) and the number of colours (`colours`).

**Directions.**  The model differs from the paper's in three places, and each makes the
paper's impossibilities *stronger* here, and its algorithms *weaker* claims here:
1. towers are allowed (the paper forbids two robots on a node; an exclusive algorithm runs
   unchanged);
2. the robots are transparent at `φ = 2` (the paper's are opaque; an opaque rule reads the
   transparent view through the function that hides the nodes behind a robot, which commutes
   with the rotations);
3. the start is designated (the paper's `Init(G)` is a set; an algorithm that solves from
   every start of `Init(G)` solves from any one of them).
The paper's adversary picks any rotation `f` in every round; here it picks one that realises
the canonical view.  A paper algorithm that solves the problem against every `f` gives a rule
on the canonical views whose executions here are executions of the paper, so the paper's
lower bounds follow from the ones proved here.

**What is proved here.**
* `one_robot_fails_C`, `one_robot_fails_R2`: **one robot fails** ([Bramas2023Chirality],
  Theorem 1) on the `3 × 4` grid (`φ = 1`) and on the `5 × 6` grid (`φ = 2`).  The robot,
  alone and away from the walls, sees the same view at the two inner nodes, whatever its
  colour; the adversary turns its frame so that every move goes to the other inner node.
* `two_robots_one_colour_fail_R2` (in `Theorems/GridPerpetualTwoOneColour.lean`): **two robots
  with one colour fail at `φ = 2`**
  ([Bramas2023Chirality], Theorem 2) on the `13 × 13` grid.  Phase A (Lemma 3 of the paper): the
  adversary keeps a robot that reaches the centre pair `c₁ c₂` oscillating there, and a robot
  that reaches the pair `u₁ u₂` oscillating there, as long as they are isolated; so either the
  robots meet near the centre, or the corner is never visited.  Phase B: from then on the two
  robots, with one colour and blind to the walls, have views that are rotations of each other
  by `π`, and the adversary gives them opposite frames; their middle never moves, and when they
  do not see each other the adversary turns them towards each other, so they stay within
  distance four of each other and never see a wall: the corner is never visited again.
* `oscillate_solvesC`, `oscillate_solvesR2`: **the goal is met** on an admitted instance (one
  robot on the `1 × 2` grid, which walks to its only neighbour), so the lower bounds are not
  vacuous.
-/

namespace MobilityMatters.Assemble.LuminousGridPerpetual

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot syms nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid
  (GCell GView GBot GConfig countG contentG nbhdG GridAlgo StartOnGrid permG leastOfG)
open MobilityMatters.Assemble.LuminousGridVariants
  (rots rots_sub canonR canonFrameR canonFrameR_spec viewR stepC runC AdmissibleC moveG vec offs
    hat hat_vec hat_offs vec_mem cellAt nbhd2G nbhd2G_vec)

/-! ## The instances and the perpetual goal -/

/-- The instances: every `m × n` grid, `m, n ≥ 1`. -/
def PGridWorld : Type := {mn : ℕ × ℕ // 1 ≤ mn.1 ∧ 1 ≤ mn.2}

/-- **Perpetual exploration** of the `m × n` grid by an execution: every node is occupied
infinitely often. -/
def Perpetual {k r : ℕ} (m n : ℕ) (run : ℕ → GConfig k r) : Prop :=
  ∀ u ∈ allNodes m n, ∀ t, ∃ t', t ≤ t' ∧ ∃ i, (run t' i).pos = u

/-- **The algorithm solves perpetual exploration of the `m × n` grid with a common chirality,
`φ = 1`**: its start is on the grid, and every execution under an admissible scheduler explores
the grid perpetually. -/
def PerpC (alg : GridAlgo) (m n : ℕ) : Prop :=
  StartOnGrid alg m n ∧ ∀ σ, AdmissibleC alg m n σ → Perpetual m n (runC alg m n σ)

/-! ## `φ = 2` with a common chirality -/

/-- A code of a content, to order the contents. -/
def encG : GCell → List ℕ
  | .wall => []
  | .node l => 0 :: l

lemma encG_inj : Function.Injective encG := by
  intro a b h
  cases a <;> cases b <;> simp_all [encG]

/-- A total order on the contents (any fixed one serves). -/
scoped instance gcellOrder : LinearOrder GCell := LinearOrder.lift' encG encG_inj

/-- **The copy of the `φ = 2` neighbourhood of `p` in the frame `ρ`**: the contents of the
nodes `p + ρ(o)` for the twelve offsets `o` of the view, in the paper's order (`offs`); a node
that does not exist is a wall. -/
def copy2 {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ) (ρ : Dir → Dir) : List GCell :=
  offs.map fun o => cellAt m n c ((p.1 : ℤ) + (hat ρ o).1) ((p.2 : ℤ) + (hat ρ o).2)

/-- **The canonical `φ = 2` view with a common chirality**: the least of the four rotated
copies. -/
def canon2R {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ) : List GCell :=
  min (min (copy2 m n c p (rot 0)) (copy2 m n c p (rot 1)))
    (min (copy2 m n c p (rot 2)) (copy2 m n c p (rot 3)))

/-- A rotation that realises the canonical view. -/
def canonFrame2R {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ) : Dir → Dir :=
  if copy2 m n c p (rot 0) = canon2R m n c p then rot 0
  else if copy2 m n c p (rot 1) = canon2R m n c p then rot 1
  else if copy2 m n c p (rot 2) = canon2R m n c p then rot 2
  else rot 3

lemma canonFrame2R_spec {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ) :
    canonFrame2R m n c p ∈ rots ∧ copy2 m n c p (canonFrame2R m n c p) = canon2R m n c p := by
  unfold canonFrame2R
  split_ifs with h0 h1 h2
  · exact ⟨by simp [rots], h0⟩
  · exact ⟨by simp [rots], h1⟩
  · exact ⟨by simp [rots], h2⟩
  · refine ⟨by simp [rots], ?_⟩
    unfold canon2R at *
    rcases min_choice (copy2 m n c p (rot 0)) (copy2 m n c p (rot 1)) with e1 | e1 <;>
    rcases min_choice (copy2 m n c p (rot 2)) (copy2 m n c p (rot 3)) with e2 | e2 <;>
    rw [e1, e2] at h0 h1 h2 ⊢ <;>
    rcases min_choice (copy2 m n c p (rot 0)) (copy2 m n c p (rot 2)) with e3 | e3 <;>
    rcases min_choice (copy2 m n c p (rot 0)) (copy2 m n c p (rot 3)) with e4 | e4 <;>
    rcases min_choice (copy2 m n c p (rot 1)) (copy2 m n c p (rot 2)) with e5 | e5 <;>
    rcases min_choice (copy2 m n c p (rot 1)) (copy2 m n c p (rot 3)) with e6 | e6 <;>
    simp_all

/-- A `φ = 2` view with a common chirality: own colour, the content of its node, the canonical
copy. -/
structure GViewR2 (k : ℕ) where
  own : Fin k
  self : GCell
  nb : List GCell

/-- **An algorithm with `φ = 2`** and a common chirality: a rule table on the views. -/
structure GridAlgoR2 where
  robots : ℕ
  colours : ℕ
  robots_pos : 0 < robots
  colours_pos : 0 < colours
  rule : GViewR2 colours → Fin colours × Move
  start : ∀ m n : ℕ, GConfig colours robots

def viewR2 {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) : GViewR2 k :=
  ⟨(c i).col, contentG c (c i).pos, canon2R m n c (c i).pos⟩

/-- One FSYNC round, the scheduler giving robot `i` the rotation `σ i`. -/
def stepR2 (alg : GridAlgoR2) (m n : ℕ) (σ : Fin alg.robots → Dir → Dir)
    (c : GConfig alg.colours alg.robots) : GConfig alg.colours alg.robots := fun i =>
  moveG m n (c i).pos (alg.rule (viewR2 m n c i)) (σ i)

def runR2 (alg : GridAlgoR2) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) :
    ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => stepR2 alg m n (σ t) (runR2 alg m n σ t)

/-- A rotation that realises the canonical view of robot `i`. -/
def OkR2 {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) (ρ : Dir → Dir) : Prop :=
  ρ ∈ rots ∧ copy2 m n c (c i).pos ρ = canon2R m n c (c i).pos

/-- **An admissible scheduler**: its frames are rotations that realise the canonical views. -/
def AdmissibleR2 (alg : GridAlgoR2) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) : Prop :=
  ∀ t i, OkR2 m n (runR2 alg m n σ t) i (σ t i)

def StartOnGridR2 (alg : GridAlgoR2) (m n : ℕ) : Prop :=
  ∀ i, (alg.start m n i).pos.1 < m ∧ (alg.start m n i).pos.2 < n

/-- **Perpetual exploration with `φ = 2` and a common chirality.** -/
def PerpR2 (alg : GridAlgoR2) (m n : ℕ) : Prop :=
  StartOnGridR2 alg m n ∧ ∀ σ, AdmissibleR2 alg m n σ → Perpetual m n (runR2 alg m n σ)

/-! ## Schedulers given by strategies

A strategy chooses the frames from the configuration (and the round); the execution under it,
and the scheduler it induces. -/

/-- The execution under a strategy, `φ = 1`. -/
def srunC (alg : GridAlgo) (m n : ℕ)
    (S : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir) :
    ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => stepC alg m n (S t (srunC alg m n S t)) (srunC alg m n S t)

lemma runC_srun (alg : GridAlgo) (m n : ℕ)
    (S : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir) :
    ∀ t, runC alg m n (fun t => S t (srunC alg m n S t)) t = srunC alg m n S t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepC alg m n _ (runC alg m n _ t) = _
    rw [ih]; rfl

/-- A rotation that realises the canonical view of robot `i`, `φ = 1`. -/
def OkC {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) (ρ : Dir → Dir) : Prop :=
  ρ ∈ rots ∧ ∀ j, nbhdG m n c (c i).pos (ρ j) = canonR (nbhdG m n c (c i).pos) j

lemma admissible_srunC (alg : GridAlgo) (m n : ℕ)
    (S : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir)
    (hS : ∀ t c i, OkC m n c i (S t c i)) :
    AdmissibleC alg m n (fun t => S t (srunC alg m n S t)) := by
  intro t i
  rw [runC_srun]
  exact hS t _ i

/-- The execution under a strategy, `φ = 2`. -/
def srunR2 (alg : GridAlgoR2) (m n : ℕ)
    (S : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir) :
    ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => stepR2 alg m n (S t (srunR2 alg m n S t)) (srunR2 alg m n S t)

lemma runR2_srun (alg : GridAlgoR2) (m n : ℕ)
    (S : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir) :
    ∀ t, runR2 alg m n (fun t => S t (srunR2 alg m n S t)) t = srunR2 alg m n S t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepR2 alg m n _ (runR2 alg m n _ t) = _
    rw [ih]; rfl

lemma admissible_srunR2 (alg : GridAlgoR2) (m n : ℕ)
    (S : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir)
    (hS : ∀ t c i, OkR2 m n c i (S t c i)) :
    AdmissibleR2 alg m n (fun t => S t (srunR2 alg m n S t)) := by
  intro t i
  rw [runR2_srun]
  exact hS t _ i

/-- The canonical strategies. -/
lemma canonFrameR_ok {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) :
    OkC m n c i (canonFrameR (nbhdG m n c (c i).pos)) :=
  canonFrameR_spec _

lemma canonFrame2R_ok {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) :
    OkR2 m n c i (canonFrame2R m n c (c i).pos) :=
  canonFrame2R_spec m n c _

/-! ## Frames that send a move to a chosen direction -/

/-- The rotation that turns the move `mv` into the world direction `e`. -/
def frameFor (mv : Move) (e : Dir) : Dir → Dir :=
  match mv with
  | .stay => rot 0
  | .step d => rot (e - d)

lemma frameFor_mem (mv : Move) (e : Dir) : frameFor mv e ∈ rots := by
  cases mv with
  | stay => simp [frameFor, rots]
  | step d =>
    simp only [frameFor, rots, List.mem_cons, List.not_mem_nil, or_false]
    have : ∀ x : Dir, rot x = rot 0 ∨ rot x = rot 1 ∨ rot x = rot 2 ∨ rot x = rot 3 := by decide
    exact this _

lemma rot_sub_self : ∀ d e : Dir, rot (e - d) d = e := by decide

lemma frameFor_step (d e : Dir) : frameFor (.step d) e d = e := rot_sub_self d e

/-- The robot after its move, when the frame turns the move to `e`: it stays, or it goes to
the neighbour in the direction `e` (if it exists). -/
lemma moveG_frameFor {k : ℕ} (m n : ℕ) (pos : ℕ × ℕ) (a : Fin k × Move) (e : Dir) :
    (moveG m n pos a (frameFor a.2 e)).pos = pos ∨
      some (moveG m n pos a (frameFor a.2 e)).pos = nbrPos m n pos e := by
  obtain ⟨col, mv⟩ := a
  cases mv with
  | stay => left; rfl
  | step d =>
    simp only [moveG, frameFor_step]
    cases h : nbrPos m n pos e with
    | none => left; rfl
    | some q => right; rfl

/-! ## An isolated robot away from the walls sees an empty neighbourhood -/

/-- The content of an empty node. -/
def emptyG (k : ℕ) : GCell := .node (List.ofFn fun _ : Fin k => 0)

lemma contentG_empty {k r : ℕ} (c : GConfig k r) (q : ℕ × ℕ) (h : ∀ i, (c i).pos ≠ q) :
    contentG c q = emptyG k := by
  unfold contentG emptyG
  congr 2
  funext j
  unfold countG
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact h i hi.1

/-- The canonical copy of a constant neighbourhood is the neighbourhood. -/
lemma canonR_const (x : GCell) : canonR (fun _ : Dir => x) = fun _ => x := by
  funext j
  exact ((canonFrameR_spec (fun _ : Dir => x)).2 j).symm

/-- A robot whose four neighbours exist and are empty sees the same thing in every rotation. -/
lemma okC_of_const {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) (ρ : Dir → Dir)
    (hρ : ρ ∈ rots) (x : GCell) (h : nbhdG m n c (c i).pos = fun _ => x) : OkC m n c i ρ := by
  refine ⟨hρ, fun j => ?_⟩
  rw [h, canonR_const]

/-- The neighbourhood of a node whose four neighbours exist and hold no robot. -/
lemma nbhdG_lone {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ)
    (hin : ∀ d, ∃ q, nbrPos m n p d = some q ∧ ∀ j, (c j).pos ≠ q) :
    nbhdG m n c p = fun _ => emptyG k := by
  funext d
  obtain ⟨q, hq, hne⟩ := hin d
  simp only [nbhdG, hq]
  exact contentG_empty c q hne

/-! ## One robot fails, `φ = 1` ([Bramas2023Chirality], Theorem 1)

On the `3 × 4` grid the two inner nodes `(1, 1)` and `(1, 2)` have four neighbours.  A robot
alone there sees four empty neighbours, so every rotation realises its view; the adversary turns
every move of the robot towards the other inner node.  So once the robot is on an inner node,
it never leaves the two inner nodes, and the corner `(0, 0)` is never visited again; and if it
never reaches an inner node, the node `(1, 1)` is never visited. -/

/-- The adversary of one robot on the `3 × 4` grid. -/
def oneStratC (alg : GridAlgo) :
    ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir := fun _ c i =>
  if (c i).pos = (1, 1) then frameFor (alg.rule (viewR 3 4 c i)).2 1
  else if (c i).pos = (1, 2) then frameFor (alg.rule (viewR 3 4 c i)).2 3
  else canonFrameR (nbhdG 3 4 c (c i).pos)

lemma one_robot_eq {r : ℕ} (hr : r ≤ 1) (i j : Fin r) : i = j := by
  apply Fin.ext; omega

lemma oneStratC_ok (alg : GridAlgo) (h1 : alg.robots ≤ 1) :
    ∀ t c i, OkC 3 4 c i (oneStratC alg t c i) := by
  intro t c i
  have hlone : ∀ p, (c i).pos = p → (∀ d, ∃ q, nbrPos 3 4 p d = some q ∧ q ≠ p) →
      nbhdG 3 4 c p = fun _ => emptyG alg.colours := by
    intro p hp hin
    apply nbhdG_lone
    intro d
    obtain ⟨q, hq, hne⟩ := hin d
    refine ⟨q, hq, fun j hj => hne ?_⟩
    rw [← hj, one_robot_eq h1 j i, hp]
  unfold oneStratC
  split_ifs with ha hb
  · refine okC_of_const 3 4 c i _ (frameFor_mem _ _) _ (ha ▸ hlone _ ha ?_)
    decide
  · refine okC_of_const 3 4 c i _ (frameFor_mem _ _) _ (hb ▸ hlone _ hb ?_)
    decide
  · exact canonFrameR_ok 3 4 c i

lemma move_from {k : ℕ} (m n : ℕ) (p q : ℕ × ℕ) (e : Dir) (hq : nbrPos m n p e = some q)
    (a : Fin k × Move) :
    (moveG m n p a (frameFor a.2 e)).pos = p ∨ (moveG m n p a (frameFor a.2 e)).pos = q := by
  rcases moveG_frameFor m n p a e with h | h
  · exact Or.inl h
  · rw [hq] at h; exact Or.inr (Option.some_injective _ h)

/-- Under the adversary, a robot on an inner node stays on the inner nodes. -/
lemma oneStratC_inner (alg : GridAlgo) (i : Fin alg.robots) (t : ℕ)
    (h : (srunC alg 3 4 (oneStratC alg) t i).pos = (1, 1) ∨
      (srunC alg 3 4 (oneStratC alg) t i).pos = (1, 2)) :
    (srunC alg 3 4 (oneStratC alg) (t + 1) i).pos = (1, 1) ∨
      (srunC alg 3 4 (oneStratC alg) (t + 1) i).pos = (1, 2) := by
  set c := srunC alg 3 4 (oneStratC alg) t with hc
  show (moveG 3 4 (c i).pos (alg.rule (viewR 3 4 c i)) (oneStratC alg t c i)).pos = _ ∨
    (moveG 3 4 (c i).pos (alg.rule (viewR 3 4 c i)) (oneStratC alg t c i)).pos = _
  rcases h with h | h
  · have hS : oneStratC alg t c i = frameFor (alg.rule (viewR 3 4 c i)).2 1 := by
      simp [oneStratC, h]
    rw [hS, h]
    exact move_from 3 4 (1, 1) (1, 2) 1 (by decide) _
  · have hS : oneStratC alg t c i = frameFor (alg.rule (viewR 3 4 c i)).2 3 := by
      simp [oneStratC, h]
    rw [hS, h]
    exact (move_from 3 4 (1, 2) (1, 1) 3 (by decide) _).symm

/-- **One robot does not explore the `3 × 4` grid perpetually** (`φ = 1`, chirality). -/
theorem one_robot_fails_C (alg : GridAlgo) (h1 : alg.robots ≤ 1) : ¬ PerpC alg 3 4 := by
  rintro ⟨-, hall⟩
  have hP := hall _ (admissible_srunC alg 3 4 (oneStratC alg) (oneStratC_ok alg h1))
  rw [show runC alg 3 4 _ = srunC alg 3 4 (oneStratC alg) from
    funext (runC_srun alg 3 4 (oneStratC alg))] at hP
  set R := srunC alg 3 4 (oneStratC alg) with hR
  by_cases hreach : ∃ t i, (R t i).pos = (1, 1) ∨ (R t i).pos = (1, 2)
  · obtain ⟨t0, i, h0⟩ := hreach
    have hstay : ∀ s, (R (t0 + s) i).pos = (1, 1) ∨ (R (t0 + s) i).pos = (1, 2) := by
      intro s
      induction s with
      | zero => exact h0
      | succ s ih => exact oneStratC_inner alg i (t0 + s) ih
    obtain ⟨t', ht', j, hj⟩ := hP (0, 0) (by decide) t0
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht'
    rw [one_robot_eq h1 j i] at hj
    rcases hstay s with e | e <;> rw [e] at hj <;> simp at hj
  · obtain ⟨t', -, j, hj⟩ := hP (1, 1) (by decide) 0
    exact hreach ⟨t', j, Or.inl hj⟩

/-! ## One robot fails, `φ = 2`

The same argument on the `5 × 6` grid, whose inner nodes `(2, 2)` and `(2, 3)` see no wall at
distance two. -/

/-- The empty `φ = 2` copy. -/
def emptyCopy (k : ℕ) : List GCell := offs.map fun _ => emptyG k

lemma cellAt_empty {k r : ℕ} (m n : ℕ) (c : GConfig k r) (x y : ℤ)
    (hin : 0 ≤ x ∧ x < m ∧ 0 ≤ y ∧ y < n) (hfree : ∀ j, (c j).pos ≠ (x.toNat, y.toNat)) :
    cellAt m n c x y = emptyG k := by
  unfold cellAt
  simp only [hin, and_self, ite_true]
  exact contentG_empty c _ hfree

/-- A robot that sees twelve empty nodes sees the empty copy in every rotation. -/
lemma copy2_free {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ)
    (hfree : ∀ o ∈ offs, cellAt m n c ((p.1 : ℤ) + o.1) ((p.2 : ℤ) + o.2) = emptyG k)
    (ρ : Dir → Dir) (hρ : ρ ∈ rots) : copy2 m n c p ρ = emptyCopy k := by
  unfold copy2 emptyCopy
  apply List.map_congr_left
  intro o ho
  exact hfree _ (hat_offs ρ (rots_sub ρ hρ) o ho)

lemma rot_mem_rots (j : Dir) : rot j ∈ rots := by
  have : ∀ x : Dir, rot x = rot 0 ∨ rot x = rot 1 ∨ rot x = rot 2 ∨ rot x = rot 3 := by decide
  simpa [rots] using this j

lemma canon2R_free {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ)
    (hfree : ∀ o ∈ offs, cellAt m n c ((p.1 : ℤ) + o.1) ((p.2 : ℤ) + o.2) = emptyG k) :
    canon2R m n c p = emptyCopy k := by
  unfold canon2R
  simp only [copy2_free m n c p hfree _ (rot_mem_rots _), min_self]

lemma okR2_of_free {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) (ρ : Dir → Dir)
    (hρ : ρ ∈ rots)
    (hfree : ∀ o ∈ offs, cellAt m n c (((c i).pos.1 : ℤ) + o.1) (((c i).pos.2 : ℤ) + o.2) =
      emptyG k) : OkR2 m n c i ρ :=
  ⟨hρ, by rw [copy2_free m n c _ hfree ρ hρ, canon2R_free m n c _ hfree]⟩

/-- The adversary of one robot on the `5 × 6` grid. -/
def oneStratR2 (alg : GridAlgoR2) :
    ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir := fun _ c i =>
  if (c i).pos = (2, 2) then frameFor (alg.rule (viewR2 5 6 c i)).2 1
  else if (c i).pos = (2, 3) then frameFor (alg.rule (viewR2 5 6 c i)).2 3
  else canonFrame2R 5 6 c (c i).pos

lemma inner56_22 : ∀ o ∈ offs, (0 ≤ (2 : ℤ) + o.1 ∧ (2 : ℤ) + o.1 < (5 : ℕ) ∧ 0 ≤ (2 : ℤ) + o.2 ∧
    (2 : ℤ) + o.2 < (6 : ℕ)) ∧ (((2 : ℤ) + o.1).toNat, ((2 : ℤ) + o.2).toNat) ≠ (2, 2) := by
  decide

lemma inner56_23 : ∀ o ∈ offs, (0 ≤ (2 : ℤ) + o.1 ∧ (2 : ℤ) + o.1 < (5 : ℕ) ∧ 0 ≤ (3 : ℤ) + o.2 ∧
    (3 : ℤ) + o.2 < (6 : ℕ)) ∧ (((2 : ℤ) + o.1).toNat, ((3 : ℤ) + o.2).toNat) ≠ (2, 3) := by
  decide

lemma oneStratR2_ok (alg : GridAlgoR2) (h1 : alg.robots ≤ 1) :
    ∀ t c i, OkR2 5 6 c i (oneStratR2 alg t c i) := by
  intro t c i
  unfold oneStratR2
  split_ifs with ha hb
  · refine okR2_of_free 5 6 c i _ (frameFor_mem _ _) ?_
    intro o ho
    rw [ha]
    obtain ⟨hin, hne⟩ := inner56_22 o ho
    refine cellAt_empty 5 6 c _ _ hin (fun j hj => hne ?_)
    have e := hj
    rw [one_robot_eq h1 j i, ha] at e
    exact e.symm
  · refine okR2_of_free 5 6 c i _ (frameFor_mem _ _) ?_
    intro o ho
    rw [hb]
    obtain ⟨hin, hne⟩ := inner56_23 o ho
    refine cellAt_empty 5 6 c _ _ hin (fun j hj => hne ?_)
    have e := hj
    rw [one_robot_eq h1 j i, hb] at e
    exact e.symm
  · exact canonFrame2R_ok 5 6 c i

lemma oneStratR2_inner (alg : GridAlgoR2) (i : Fin alg.robots) (t : ℕ)
    (h : (srunR2 alg 5 6 (oneStratR2 alg) t i).pos = (2, 2) ∨
      (srunR2 alg 5 6 (oneStratR2 alg) t i).pos = (2, 3)) :
    (srunR2 alg 5 6 (oneStratR2 alg) (t + 1) i).pos = (2, 2) ∨
      (srunR2 alg 5 6 (oneStratR2 alg) (t + 1) i).pos = (2, 3) := by
  set c := srunR2 alg 5 6 (oneStratR2 alg) t with hc
  show (moveG 5 6 (c i).pos (alg.rule (viewR2 5 6 c i)) (oneStratR2 alg t c i)).pos = _ ∨
    (moveG 5 6 (c i).pos (alg.rule (viewR2 5 6 c i)) (oneStratR2 alg t c i)).pos = _
  rcases h with h | h
  · have hS : oneStratR2 alg t c i = frameFor (alg.rule (viewR2 5 6 c i)).2 1 := by
      simp [oneStratR2, h]
    rw [hS, h]
    exact move_from 5 6 (2, 2) (2, 3) 1 (by decide) _
  · have hS : oneStratR2 alg t c i = frameFor (alg.rule (viewR2 5 6 c i)).2 3 := by
      simp [oneStratR2, h]
    rw [hS, h]
    exact (move_from 5 6 (2, 3) (2, 2) 3 (by decide) _).symm

/-- **One robot does not explore the `5 × 6` grid perpetually** (`φ = 2`, chirality). -/
theorem one_robot_fails_R2 (alg : GridAlgoR2) (h1 : alg.robots ≤ 1) : ¬ PerpR2 alg 5 6 := by
  rintro ⟨-, hall⟩
  have hP := hall _ (admissible_srunR2 alg 5 6 (oneStratR2 alg) (oneStratR2_ok alg h1))
  rw [show runR2 alg 5 6 _ = srunR2 alg 5 6 (oneStratR2 alg) from
    funext (runR2_srun alg 5 6 (oneStratR2 alg))] at hP
  set R := srunR2 alg 5 6 (oneStratR2 alg) with hR
  by_cases hreach : ∃ t i, (R t i).pos = (2, 2) ∨ (R t i).pos = (2, 3)
  · obtain ⟨t0, i, h0⟩ := hreach
    have hstay : ∀ s, (R (t0 + s) i).pos = (2, 2) ∨ (R (t0 + s) i).pos = (2, 3) := by
      intro s
      induction s with
      | zero => exact h0
      | succ s ih => exact oneStratR2_inner alg i (t0 + s) ih
    obtain ⟨t', ht', j, hj⟩ := hP (0, 0) (by decide) t0
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht'
    rw [one_robot_eq h1 j i] at hj
    rcases hstay s with e | e <;> rw [e] at hj <;> simp at hj
  · obtain ⟨t', -, j, hj⟩ := hP (2, 2) (by decide) 0
    exact hreach ⟨t', j, Or.inl hj⟩

/-! ## The goal is met: one robot on the `1 × 2` grid

The robot walks to a neighbour that exists.  On the `1 × 2` grid each node has exactly one
neighbour, so the robot alternates between the two nodes, whatever the admissible frames. -/

lemma rot_add_sub : ∀ k e : Dir, rot k (e - k) = e := by decide

lemma rots_surj : ∀ σ ∈ rots, ∀ e : Dir, ∃ j, σ j = e := by
  intro σ hσ e
  simp only [rots, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl <;> exact ⟨_, rot_add_sub _ e⟩

lemma contentG_ne_wall {k r : ℕ} (c : GConfig k r) (q : ℕ × ℕ) : contentG c q ≠ .wall := by
  simp [contentG]

/-- The first direction whose content is not a wall. -/
def pickDir (f : Dir → GCell) : Move :=
  match (List.finRange 4).find? (fun d => f d != .wall) with
  | some d => .step d
  | none => .stay

lemma pickDir_spec (f : Dir → GCell) (h : ∃ d, f d ≠ .wall) :
    ∃ d, pickDir f = .step d ∧ f d ≠ .wall := by
  unfold pickDir
  cases hf : (List.finRange 4).find? (fun d => f d != .wall) with
  | none =>
    exfalso
    obtain ⟨d, hd⟩ := h
    have := List.find?_eq_none.mp hf d (List.mem_finRange d)
    simp_all
  | some d =>
    refine ⟨d, rfl, ?_⟩
    have := List.find?_some hf
    simpa using this

lemma nbr12 : ∀ e : Dir, (nbrPos 1 2 (0, 0) e ≠ none → nbrPos 1 2 (0, 0) e = some (0, 1)) ∧
    (nbrPos 1 2 (0, 1) e ≠ none → nbrPos 1 2 (0, 1) e = some (0, 0)) ∧
    (∃ e : Dir, nbrPos 1 2 (0, 0) e ≠ none) ∧ (∃ e : Dir, nbrPos 1 2 (0, 1) e ≠ none) := by
  decide +kernel

lemma moveG_step_pos {k : ℕ} (m n : ℕ) (p : ℕ × ℕ) (a : Fin k × Move) (ρ : Dir → Dir) (d : Dir)
    (q : ℕ × ℕ) (ha : a.2 = .step d) (hq : nbrPos m n p (ρ d) = some q) :
    (moveG m n p a ρ).pos = q := by
  obtain ⟨col, mv⟩ := a
  simp only at ha
  subst ha
  simp [moveG, hq]

/-- The other node of the `1 × 2` grid. -/
def other12 (p : ℕ × ℕ) : ℕ × ℕ := if p = (0, 0) then (0, 1) else (0, 0)

/-- **The oscillating robot**, `φ = 1`: one robot, one colour, it walks to the first
neighbour (in the frame of its view) that is not a wall. -/
def oscC : GridAlgo where
  robots := 1
  colours := 1
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := (0, pickDir v.nb)
  start _ _ := fun _ => ⟨(0, 0), 0⟩

/-- One round of `oscC` on the `1 × 2` grid moves the robot to the other node. -/
lemma oscC_step (σ : Fin oscC.robots → Dir → Dir) (c : GConfig oscC.colours oscC.robots)
    (i : Fin oscC.robots)
    (hp : (c i).pos = (0, 0) ∨ (c i).pos = (0, 1)) (hσ : OkC 1 2 c i (σ i)) :
    (stepC oscC 1 2 σ c i).pos = other12 (c i).pos := by
  obtain ⟨hrot, hreal⟩ := hσ
  set nb := nbhdG 1 2 c (c i).pos with hnb
  have hwall : ∀ e, nb e ≠ .wall ↔ nbrPos 1 2 (c i).pos e ≠ none := by
    intro e
    simp only [hnb, nbhdG]
    cases nbrPos 1 2 (c i).pos e with
    | none => simp
    | some q => simp [contentG_ne_wall]
  have hex : ∃ d, canonR nb d ≠ .wall := by
    have hE : ∃ e, nbrPos 1 2 (c i).pos e ≠ none := by
      rcases hp with h | h <;> rw [h]
      · exact (nbr12 0).2.2.1
      · exact (nbr12 0).2.2.2
    obtain ⟨e, he⟩ := hE
    obtain ⟨j, hj⟩ := rots_surj _ hrot e
    refine ⟨j, ?_⟩
    rw [← hreal j, hj]
    exact (hwall e).mpr he
  obtain ⟨d, hd, hdw⟩ := pickDir_spec _ hex
  have hmove : (oscC.rule (viewR 1 2 c i)).2 = .step d := hd
  have hne : nbrPos 1 2 (c i).pos (σ i d) ≠ none := (hwall _).mp (by rw [hreal d]; exact hdw)
  show (moveG 1 2 (c i).pos (oscC.rule (viewR 1 2 c i)) (σ i)).pos = _
  rcases hp with h | h
  · have := (nbr12 (σ i d)).1 (by rw [← h]; exact hne)
    rw [← h] at this
    rw [moveG_step_pos 1 2 _ _ _ d _ hmove this, h]; rfl
  · have := (nbr12 (σ i d)).2.1 (by rw [← h]; exact hne)
    rw [← h] at this
    rw [moveG_step_pos 1 2 _ _ _ d _ hmove this, h]; rfl

/-- The robot of `oscC`. -/
def r0 : Fin oscC.robots := ⟨0, Nat.one_pos⟩

/-- **`oscC` explores the `1 × 2` grid perpetually.** -/
theorem oscillate_solvesC : PerpC oscC 1 2 := by
  refine ⟨fun i => ⟨Nat.one_pos, Nat.two_pos⟩, fun σ hσ => ?_⟩
  have halt : ∀ t, (runC oscC 1 2 σ t r0).pos = if t % 2 = 0 then (0, 0) else (0, 1) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hp : (runC oscC 1 2 σ t r0).pos = (0, 0) ∨ (runC oscC 1 2 σ t r0).pos = (0, 1) := by
        rw [ih]; split_ifs <;> simp
      rw [show runC oscC 1 2 σ (t + 1) r0 = stepC oscC 1 2 (σ t) (runC oscC 1 2 σ t) r0 from rfl,
        oscC_step _ _ r0 hp (hσ t r0), ih]
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · simp [h, other12, Nat.succ_mod_two_eq_one_iff.mpr h]
      · simp [h, other12, Nat.succ_mod_two_eq_zero_iff.mpr h]
  intro u hu t
  have hu' : u = (0, 0) ∨ u = (0, 1) := by
    obtain ⟨a, b⟩ := u
    have hu2 : b ≤ 1 ∧ 0 = a := by simpa [allNodes, Finset.mem_product] using hu
    have ha : a = 0 := by omega
    subst ha
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> rcases hu' with rfl | rfl
  · exact ⟨t, le_refl _, r0, by rw [halt]; simp [h]⟩
  · exact ⟨t + 1, by omega, r0, by rw [halt]; simp [Nat.succ_mod_two_eq_one_iff.mpr h]⟩
  · exact ⟨t + 1, by omega, r0, by rw [halt]; simp [Nat.succ_mod_two_eq_zero_iff.mpr h]⟩
  · exact ⟨t, le_refl _, r0, by rw [halt]; simp [h]⟩

/-- The content at position `i` of a copy (a wall past its end). -/
def at2 (l : List GCell) (i : ℕ) : GCell := (l[i]?).getD .wall

/-- The position of the neighbour in the direction `d` in the paper's order of the offsets. -/
def idxD (d : Dir) : ℕ := if d.val = 0 then 2 else if d.val = 1 then 6 else if d.val = 2 then 9 else 5

lemma offs_idxD : ∀ d : Dir, offs[idxD d]? = some (vec d) := by decide

/-- The neighbour in the direction `d` of the view, in the frame `ρ`, is the neighbour in the
world direction `ρ d`. -/
lemma at2_copy2 {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ) (ρ : Dir → Dir)
    (hρ : ρ ∈ rots) (d : Dir) :
    at2 (copy2 m n c p ρ) (idxD d) = nbhdG m n c p (ρ d) := by
  unfold at2 copy2
  rw [List.getElem?_map, offs_idxD]
  simp only [Option.map_some, Option.getD_some]
  rw [hat_vec ρ (rots_sub ρ hρ) d, ← nbhd2G_vec m n c p (ρ d)]
  simp [nbhd2G, vec_mem]

/-- **The oscillating robot**, `φ = 2`: one robot, one colour, it walks to the first
neighbour (in the frame of its view) that is not a wall. -/
def oscR2 : GridAlgoR2 where
  robots := 1
  colours := 1
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := (0, pickDir fun d => at2 v.nb (idxD d))
  start _ _ := fun _ => ⟨(0, 0), 0⟩

lemma oscR2_step (σ : Fin oscR2.robots → Dir → Dir) (c : GConfig oscR2.colours oscR2.robots)
    (i : Fin oscR2.robots)
    (hp : (c i).pos = (0, 0) ∨ (c i).pos = (0, 1)) (hσ : OkR2 1 2 c i (σ i)) :
    (stepR2 oscR2 1 2 σ c i).pos = other12 (c i).pos := by
  obtain ⟨hrot, hreal⟩ := hσ
  set nb := nbhdG 1 2 c (c i).pos with hnb
  have hwall : ∀ e, nb e ≠ .wall ↔ nbrPos 1 2 (c i).pos e ≠ none := by
    intro e
    simp only [hnb, nbhdG]
    cases nbrPos 1 2 (c i).pos e with
    | none => simp
    | some q => simp [contentG_ne_wall]
  have hview : (fun d => at2 (canon2R 1 2 c (c i).pos) (idxD d)) = fun d => nb (σ i d) := by
    funext d
    rw [← hreal, at2_copy2 1 2 c _ _ hrot d]
  have hex : ∃ d, at2 (canon2R 1 2 c (c i).pos) (idxD d) ≠ .wall := by
    have hE : ∃ e, nbrPos 1 2 (c i).pos e ≠ none := by
      rcases hp with h | h <;> rw [h]
      · exact (nbr12 0).2.2.1
      · exact (nbr12 0).2.2.2
    obtain ⟨e, he⟩ := hE
    obtain ⟨j, hj⟩ := rots_surj _ hrot e
    refine ⟨j, ?_⟩
    have := congrFun hview j
    rw [this, hj]
    exact (hwall e).mpr he
  obtain ⟨d, hd, hdw⟩ := pickDir_spec _ hex
  have hmove : (oscR2.rule (viewR2 1 2 c i)).2 = .step d := hd
  have hne : nbrPos 1 2 (c i).pos (σ i d) ≠ none := by
    have := congrFun hview d
    exact (hwall _).mp (by rw [← this]; exact hdw)
  show (moveG 1 2 (c i).pos (oscR2.rule (viewR2 1 2 c i)) (σ i)).pos = _
  rcases hp with h | h
  · have := (nbr12 (σ i d)).1 (by rw [← h]; exact hne)
    rw [← h] at this
    rw [moveG_step_pos 1 2 _ _ _ d _ hmove this, h]; rfl
  · have := (nbr12 (σ i d)).2.1 (by rw [← h]; exact hne)
    rw [← h] at this
    rw [moveG_step_pos 1 2 _ _ _ d _ hmove this, h]; rfl

/-- The robot of `oscR2`. -/
def r0' : Fin oscR2.robots := ⟨0, Nat.one_pos⟩

/-- **`oscR2` explores the `1 × 2` grid perpetually.** -/
theorem oscillate_solvesR2 : PerpR2 oscR2 1 2 := by
  refine ⟨fun i => ⟨Nat.one_pos, Nat.two_pos⟩, fun σ hσ => ?_⟩
  have halt : ∀ t, (runR2 oscR2 1 2 σ t r0').pos = if t % 2 = 0 then (0, 0) else (0, 1) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hp : (runR2 oscR2 1 2 σ t r0').pos = (0, 0) ∨ (runR2 oscR2 1 2 σ t r0').pos = (0, 1) := by
        rw [ih]; split_ifs <;> simp
      rw [show runR2 oscR2 1 2 σ (t + 1) r0' = stepR2 oscR2 1 2 (σ t) (runR2 oscR2 1 2 σ t) r0'
        from rfl, oscR2_step _ _ r0' hp (hσ t r0'), ih]
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · simp [h, other12, Nat.succ_mod_two_eq_one_iff.mpr h]
      · simp [h, other12, Nat.succ_mod_two_eq_zero_iff.mpr h]
  intro u hu t
  have hu' : u = (0, 0) ∨ u = (0, 1) := by
    obtain ⟨a, b⟩ := u
    have hu2 : b ≤ 1 ∧ 0 = a := by simpa [allNodes, Finset.mem_product] using hu
    have ha : a = 0 := by omega
    subst ha
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> rcases hu' with rfl | rfl
  · exact ⟨t, le_refl _, r0', by rw [halt]; simp [h]⟩
  · exact ⟨t + 1, by omega, r0', by rw [halt]; simp [Nat.succ_mod_two_eq_one_iff.mpr h]⟩
  · exact ⟨t + 1, by omega, r0', by rw [halt]; simp [Nat.succ_mod_two_eq_zero_iff.mpr h]⟩
  · exact ⟨t, le_refl _, r0', by rw [halt]; simp [h]⟩

end MobilityMatters.Assemble.LuminousGridPerpetual

#print axioms MobilityMatters.Assemble.LuminousGridPerpetual.one_robot_fails_C
#print axioms MobilityMatters.Assemble.LuminousGridPerpetual.one_robot_fails_R2
#print axioms MobilityMatters.Assemble.LuminousGridPerpetual.oscillate_solvesC
#print axioms MobilityMatters.Assemble.LuminousGridPerpetual.oscillate_solvesR2
