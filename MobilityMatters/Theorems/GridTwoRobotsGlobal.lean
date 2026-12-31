module

public import MobilityMatters.Assemble.LuminousGrid

@[expose] public section

set_option linter.unusedVariables false

/-!
# The adversary of the grid lower bound, in the general model

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting file of row proofs,
in the generated grid model (`Assemble/LuminousGrid.lean`).  `one_robot_fails` gives the row
`obligation_lb_Bramas2023Chirality_grid_fsync_stop_0` in `Survey/ExplorationLuminous/GridOpen.lean`
(`lb_Bramas2023Chirality_grid_fsync_stop_0`); the trap and freeze feed, through `GridTwoRobotsCentre`,
the chain to `GridTwoRobotsTheorem` (`open_grid_fsync_stop_exploration_luminous_0`).  Reachable (root
import).

This file works in the general model of Nagahama, Ooshita and Inoue
(`Assemble/LuminousGrid.lean`): any number of robots and colours, adversary frames among those
that realise the canonical view, towers and swaps allowed.  It formalises the adversary's
**trap** and **freeze**, and from them the lower bound for **one** robot.  This is part of
Theorem 1 of `proof/grid-two-robots.md` §4.1.

## What is proved

* `trap_check` (finite check), `block_walls`, `block_move`, `trap_step`: the trap, on a `2 × 2`
  block (the report's Lemma 3 in the form the referee suggests).  A robot that sees nobody, in
  a block, can be given a frame that realises its canonical view and keeps it in the block.
  The frame is found among those that realise the same *wall pattern*, so the canonical view
  never has to be computed.  The check therefore holds for every number of colours.
* `freeze`: the adversary's freeze, for **any number of robots**.  Suppose an admissible
  prefix of the scheduler brings every robot, at time `t0`, into a block of its own, with the
  blocks pairwise at distance at least 2 (`FarBlocks`).  Then some admissible scheduler agrees
  with the prefix up to `t0` and keeps every robot in its block for ever.  This is the
  terminal regime of the report's Lemmas 2 and 3 (two robots at distance at least 6 can always
  be given such blocks).
* `one_robot_fails`, `two_le_robots`: **one robot cannot explore** the `2 × 3` grid (an
  instance of the survey's range).
  The robot starts on the grid (`StartOnGrid`, part of `SolvesGrid`), and the adversary
  freezes it in a block from the start on, so a node is never visited.

* `freezeTraps`: the freeze for any family of traps (`TrapSet`), with `block_trap` (`2 × 2`
  blocks) and `edge_trap` (two adjacent off-boundary nodes) as instances.
* **Lemma 3** (`separated_freeze`, improved to `s ≥ 6`) and **Lemma 2 in full**
  (`pair_edges_full`, `pair_freeze`, for `m, n ≥ 6`, with the inner-corner exception
  `InnerCornerException`): see the section "Stage 1".

## Theorem 1 for two robots: proved in other files

This file does not itself prove Theorem 1 for **two** robots (the global part of the report);
the other files of the chain do (status checked 22 Nov 2026, hub task 626):

* the centre (Lemma 4): `GridTwoRobotsCentre.centre` (`Theorems/GridTwoRobotsCentre.lean`);
* the strips (Lemmas 5 and 6), with the mirror bits and the greedy window:
  `GridTwoRobotsStrip.stripNS` (`Theorems/GridTwoRobotsStrip.lean`);
* the assembly and the counting: `GridTwoRobotsFinal.twoRobotsFail_of_strip`;
* the statement `TwoRobotsFail` of `Survey/ExplorationLuminous/GridOpen.lean` (every two-robot
  algorithm fails on some grid of the range): `GridTwoRobotsTheorem.twoRobotsFail`, PROVED, and
  with it the generated row `open_grid_fsync_stop_exploration_luminous_0`:
  `GridTwoRobotsTheorem.open_question_answered`, PROVED.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsGlobal

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid

/-! ## Blocks -/

/-- The `2 × 2` block with north-west corner `β`. -/
def inB (β q : ℕ × ℕ) : Prop := (q.1 = β.1 ∨ q.1 = β.1 + 1) ∧ (q.2 = β.2 ∨ q.2 = β.2 + 1)

/-- The `L¹` distance. -/
def dist (x y : ℕ × ℕ) : ℕ := (x.1 - y.1) + (y.1 - x.1) + ((x.2 - y.2) + (y.2 - x.2))

/-- The directions from a node of a block back into the block: `x` says the node is in the
south row of the block, `y` that it is in the east column. -/
def inward (x y : Bool) (d : Dir) : Bool :=
  (d.val == 2 && !x) || (d.val == 0 && x) || (d.val == 1 && !y) || (d.val == 3 && y)

/-- **The trap, on the shapes.**  For a lone robot in a block (its walls are among the outward
directions of the block), every frame `g0` that realises its view can be replaced by a frame
`g` that realises the same view and sends the rule's direction `d` into a wall or back into
the block.  A finite check over the positions in the block, the wall patterns, the frames and
the directions. -/
theorem trap_check : ∀ x y : Bool, ∀ w : Dir → Bool, (∀ δ, w δ = true → inward x y δ = false) →
    ∀ g0 ∈ syms, ∀ d : Dir, ∃ g ∈ syms, (∀ j, w (g j) = w (g0 j)) ∧
      (w (g d) = true ∨ inward x y (g d) = true) := by
  decide +kernel

/-- A neighbour is at distance one. -/
lemma dist_nbr {m n : ℕ} (p q : ℕ × ℕ) (d : Dir) (h : nbrPos m n p d = some q) : dist p q = 1 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨q1, q2⟩ := q
  fin_cases d
  · by_cases ha : a = 0
    · subst ha; simp [nbrPos] at h
    · simp [nbrPos, ha] at h
      obtain ⟨_, rfl, rfl⟩ := h
      simp [dist]; omega
  · simp [nbrPos] at h
    obtain ⟨_, rfl, rfl⟩ := h
    simp [dist]
  · simp [nbrPos] at h
    obtain ⟨_, rfl, rfl⟩ := h
    simp [dist]
  · by_cases hb : b = 0
    · subst hb; simp [nbrPos] at h
    · simp [nbrPos, hb] at h
      obtain ⟨_, rfl, rfl⟩ := h
      simp [dist]; omega


lemma dist_self (x : ℕ × ℕ) : dist x x = 0 := by simp [dist]

/-- The walls of a node of a block are outward directions of the block. -/
lemma block_walls {m n : ℕ} (β p : ℕ × ℕ) (hβ : β.1 + 1 < m ∧ β.2 + 1 < n) (hp : inB β p)
    (δ : Dir) (hw : (nbrPos m n p δ).isNone = true) :
    inward (decide (p.1 = β.1 + 1)) (decide (p.2 = β.2 + 1)) δ = false := by
  obtain ⟨b1, b2⟩ := β
  obtain ⟨p1, p2⟩ := p
  simp only [inB] at hp hβ
  obtain ⟨h1 | h1, h2 | h2⟩ := hp <;> subst h1 <;> subst h2 <;>
    fin_cases δ <;> simp_all [nbrPos, inward] <;> omega

/-- From a node of a block, a wall or an inward direction keeps the robot in the block. -/
lemma block_move {m n : ℕ} (β p : ℕ × ℕ) (hβ : β.1 + 1 < m ∧ β.2 + 1 < n) (hp : inB β p)
    (δ : Dir) (hs : (nbrPos m n p δ).isNone = true ∨
      inward (decide (p.1 = β.1 + 1)) (decide (p.2 = β.2 + 1)) δ = true) :
    inB β (match nbrPos m n p δ with | some q => q | none => p) := by
  rcases hs with hs | hs
  · cases h : nbrPos m n p δ with
    | none => exact hp
    | some q => rw [h] at hs; simp at hs
  · obtain ⟨b1, b2⟩ := β
    obtain ⟨p1, p2⟩ := p
    simp only [inB] at hp hβ ⊢
    have h3 : b1 < m := by omega
    have h4 : b2 < n := by omega
    obtain ⟨h1 | h1, h2 | h2⟩ := hp <;> subst h1 <;> subst h2 <;>
      fin_cases δ <;> simp_all [nbrPos, inward]

/-! ## The view of a robot that sees nobody -/

/-- An empty node, for `k` colours. -/
def emptyG (k : ℕ) : GCell := .node (List.ofFn fun _ : Fin k => 0)

lemma contentG_free {k r : ℕ} (c : GConfig k r) (q : ℕ × ℕ) (h : ∀ i, (c i).pos ≠ q) :
    contentG c q = emptyG k := by
  unfold contentG emptyG countG
  congr 2
  funext j
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact h i hi.1

/-- The neighbourhood of a robot that sees nobody: walls and empty nodes. -/
lemma nbhd_free {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ)
    (h : ∀ i d q, nbrPos m n p d = some q → (c i).pos ≠ q) (d : Dir) :
    nbhdG m n c p d = if (nbrPos m n p d).isNone then .wall else emptyG k := by
  unfold nbhdG
  cases hq : nbrPos m n p d with
  | none => rfl
  | some q => exact contentG_free c q (fun i => h i d q hq)

/-- The node a robot moves to: the move of the rule, read through the frame `g`. -/
def newPos (m n : ℕ) (p : ℕ × ℕ) (a : Move) (g : Dir → Dir) : ℕ × ℕ :=
  match a with
  | .stay => p
  | .step d => match nbrPos m n p (g d) with
    | some q => q
    | none => p

lemma stepG_pos (alg : GridAlgo) (m n : ℕ) (σ : Fin alg.robots → Dir → Dir)
    (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) :
    (stepG alg m n σ c i).pos = newPos m n (c i).pos (alg.rule (viewG m n c i)).2 (σ i) := by
  unfold stepG newPos
  rcases alg.rule (viewG m n c i) with ⟨col, mv⟩
  cases mv with
  | stay => rfl
  | step d =>
    simp only
    cases nbrPos m n (c i).pos (σ i d) <;> rfl

/-- **The trap (Lemma 3 of the report, on a `2 × 2` block).**  A robot in a block that sees
nobody can be given a frame that realises its canonical view and keeps it in the block. -/
theorem trap_step (alg : GridAlgo) (m n : ℕ) (c : GConfig alg.colours alg.robots)
    (i : Fin alg.robots) (β : ℕ × ℕ) (hβ : β.1 + 1 < m ∧ β.2 + 1 < n) (hin : inB β (c i).pos)
    (hfree : ∀ j d q, nbrPos m n (c i).pos d = some q → (c j).pos ≠ q) :
    ∃ g ∈ syms, (∀ j, nbhdG m n c (c i).pos (g j) = canonG (nbhdG m n c (c i).pos) j) ∧
      inB β (newPos m n (c i).pos (alg.rule (viewG m n c i)).2 g) := by
  set p := (c i).pos with hp
  set N := nbhdG m n c p with hN
  set w : Dir → Bool := fun δ => (nbrPos m n p δ).isNone with hw
  have hNw : ∀ δ, N δ = if w δ then .wall else emptyG alg.colours := nbhd_free m n c p hfree
  obtain ⟨hg0, hg0r⟩ := canonFrameG_spec N
  set g0 := canonFrameG N
  have hreal : ∀ g : Dir → Dir, (∀ j, w (g j) = w (g0 j)) → ∀ j, N (g j) = canonG N j := by
    intro g hg j
    rw [← hg0r j, hNw, hNw, hg j]
  generalize (alg.rule (viewG m n c i)).2 = mv
  cases mv with
  | stay => exact ⟨g0, hg0, hg0r, hin⟩
  | step d =>
    obtain ⟨g, hg, hgw, hsafe⟩ := trap_check (decide (p.1 = β.1 + 1)) (decide (p.2 = β.2 + 1)) w
      (fun δ hδ => block_walls β p hβ hin δ hδ) g0 hg0 d
    exact ⟨g, hg, hreal g hgw, block_move β p hβ hin (g d) hsafe⟩

/-! ## The freeze -/

/-- A **trap** for a lone robot: a set of nodes such that a robot on one of them that sees
nobody can always be given a frame that realises its canonical view and keeps it in the set. -/
def TrapSet (alg : GridAlgo) (m n : ℕ) (S : ℕ × ℕ → Prop) : Prop :=
  ∀ (c : GConfig alg.colours alg.robots) (i : Fin alg.robots), S (c i).pos →
    (∀ j d q, nbrPos m n (c i).pos d = some q → (c j).pos ≠ q) →
    ∃ g ∈ syms, (∀ j, nbhdG m n c (c i).pos (g j) = canonG (nbhdG m n c (c i).pos) j) ∧
      S (newPos m n (c i).pos (alg.rule (viewG m n c i)).2 g)

/-- A `2 × 2` block in the grid is a trap (`trap_step`). -/
theorem block_trap (alg : GridAlgo) (m n : ℕ) (β : ℕ × ℕ) (hβ : β.1 + 1 < m ∧ β.2 + 1 < n) :
    TrapSet alg m n (inB β) :=
  fun c i hin hfree => trap_step alg m n c i β hβ hin hfree

section Freeze
variable (alg : GridAlgo) (m n : ℕ) (σ0 : ℕ → Fin alg.robots → Dir → Dir) (t0 : ℕ)
  (S : Fin alg.robots → ℕ × ℕ → Prop)

open Classical in
/-- The frame that keeps robot `i` in its trap, if there is one. -/
noncomputable def trapFrame (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) :
    Dir → Dir :=
  if h : ∃ g ∈ syms, (∀ j, nbhdG m n c (c i).pos (g j) = canonG (nbhdG m n c (c i).pos) j) ∧
      S i (newPos m n (c i).pos (alg.rule (viewG m n c i)).2 g) then
    Classical.choose h
  else canonFrameG (nbhdG m n c (c i).pos)

lemma trapFrame_spec (c : GConfig alg.colours alg.robots) (i : Fin alg.robots) :
    trapFrame alg m n S c i ∈ syms ∧ ∀ j,
      nbhdG m n c (c i).pos (trapFrame alg m n S c i j) = canonG (nbhdG m n c (c i).pos) j := by
  unfold trapFrame
  split
  · rename_i h
    obtain ⟨h1, h2, _⟩ := Classical.choose_spec h
    exact ⟨h1, h2⟩
  · exact canonFrameG_spec _

/-- The run: the scheduler `σ0` before `t0`, the trap frames from `t0` on. -/
noncomputable def frun : ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => stepG alg m n (if t < t0 then σ0 t else fun i => trapFrame alg m n S (frun t) i)
      (frun t)

/-- The scheduler of the freeze. -/
noncomputable def fsched : ℕ → Fin alg.robots → Dir → Dir :=
  fun t => if t < t0 then σ0 t else fun i => trapFrame alg m n S (frun alg m n σ0 t0 S t) i

lemma runG_fsched : ∀ t, runG alg m n (fsched alg m n σ0 t0 S) t = frun alg m n σ0 t0 S t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepG alg m n (fsched alg m n σ0 t0 S t) (runG alg m n (fsched alg m n σ0 t0 S) t) = _
    rw [ih]; rfl

lemma frun_prefix : ∀ t, t ≤ t0 → frun alg m n σ0 t0 S t = runG alg m n σ0 t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    show stepG alg m n _ (frun alg m n σ0 t0 S t) = stepG alg m n (σ0 t) (runG alg m n σ0 t)
    rw [ih (by omega)]
    simp only [show t < t0 by omega, ↓reduceIte]

lemma fsched_admissible (hσ0 : ∀ t < t0, ∀ i, σ0 t i ∈ syms ∧ ∀ j,
      nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos (σ0 t i j) =
        canonG (nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos) j) :
    AdmissibleG alg m n (fsched alg m n σ0 t0 S) := by
  intro t i
  rw [runG_fsched]
  by_cases ht : t < t0
  · rw [frun_prefix alg m n σ0 t0 S t (by omega)]
    simp only [fsched, ht, ↓reduceIte]
    exact hσ0 t ht i
  · simp only [fsched, ht, ↓reduceIte]
    exact trapFrame_spec alg m n S _ i

/-- Traps far apart: two robots in two different traps never see each other. -/
def FarTraps (S : Fin alg.robots → ℕ × ℕ → Prop) : Prop :=
  ∀ i j, i ≠ j → ∀ x y, S i x → S j y → 2 ≤ dist x y

lemma free_of_farTraps (c : GConfig alg.colours alg.robots) (hfar : FarTraps alg S)
    (hin : ∀ i, S i (c i).pos) (i : Fin alg.robots) :
    ∀ j d q, nbrPos m n (c i).pos d = some q → (c j).pos ≠ q := by
  intro j d q hq heq
  have h1 := dist_nbr _ _ d hq
  by_cases hij : i = j
  · subst hij; rw [heq, dist_self] at h1; omega
  · have h2 := hfar i j hij _ _ (hin i) (hin j)
    rw [heq] at h2; omega

lemma frun_in (hS : ∀ i, TrapSet alg m n (S i)) (hfar : FarTraps alg S)
    (h0 : ∀ i, S i (runG alg m n σ0 t0 i).pos) :
    ∀ t, t0 ≤ t → ∀ i, S i (frun alg m n σ0 t0 S t i).pos := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro i; rw [frun_prefix alg m n σ0 t0 S t0 (le_refl _)]; exact h0 i
  | succ t ht ih =>
    intro i
    show S i (stepG alg m n _ (frun alg m n σ0 t0 S t) i).pos
    rw [stepG_pos]
    simp only [show ¬ t < t0 by omega, ↓reduceIte]
    have hex := hS i (frun alg m n σ0 t0 S t) i (ih i)
      (free_of_farTraps alg m n S _ hfar ih i)
    unfold trapFrame
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact (Classical.choose_spec hex).2.2

/-- **The freeze, for traps.**  If an admissible prefix brings every robot, at time `t0`, into a
trap of its own, the traps pairwise at distance at least 2, then an admissible scheduler agrees
with the prefix up to `t0` and keeps every robot in its trap for ever after. -/
theorem freezeTraps (hσ0 : ∀ t < t0, ∀ i, σ0 t i ∈ syms ∧ ∀ j,
      nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos (σ0 t i j) =
        canonG (nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos) j)
    (hS : ∀ i, TrapSet alg m n (S i)) (hfar : FarTraps alg S)
    (h0 : ∀ i, S i (runG alg m n σ0 t0 i).pos) :
    ∃ σ, AdmissibleG alg m n σ ∧ (∀ t, t ≤ t0 → runG alg m n σ t = runG alg m n σ0 t) ∧
      ∀ t, t0 ≤ t → ∀ i, S i (runG alg m n σ t i).pos := by
  refine ⟨fsched alg m n σ0 t0 S, fsched_admissible alg m n σ0 t0 S hσ0, fun t ht => ?_,
    fun t ht i => ?_⟩
  · rw [runG_fsched, frun_prefix alg m n σ0 t0 S t ht]
  · rw [runG_fsched]; exact frun_in alg m n σ0 t0 S hS hfar h0 t ht i

end Freeze

/-- Blocks far apart. -/
def FarBlocks (alg : GridAlgo) (β : Fin alg.robots → ℕ × ℕ) : Prop :=
  FarTraps alg (fun i => inB (β i))

/-- **The freeze, for blocks.** -/
theorem freeze (alg : GridAlgo) (m n : ℕ) (σ0 : ℕ → Fin alg.robots → Dir → Dir) (t0 : ℕ)
    (β : Fin alg.robots → ℕ × ℕ)
    (hσ0 : ∀ t < t0, ∀ i, σ0 t i ∈ syms ∧ ∀ j,
      nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos (σ0 t i j) =
        canonG (nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos) j)
    (hβ : ∀ i, (β i).1 + 1 < m ∧ (β i).2 + 1 < n) (hfar : FarBlocks alg β)
    (h0 : ∀ i, inB (β i) (runG alg m n σ0 t0 i).pos) :
    ∃ σ, AdmissibleG alg m n σ ∧ (∀ t, t ≤ t0 → runG alg m n σ t = runG alg m n σ0 t) ∧
      ∀ t, t0 ≤ t → ∀ i, inB (β i) (runG alg m n σ t i).pos :=
  freezeTraps alg m n σ0 t0 (fun i => inB (β i)) hσ0
    (fun i => block_trap alg m n (β i) (hβ i)) hfar h0

/-! ## Stage 1: the separated regimes (Lemmas 2 and 3 of the report)

The report's Lemma 2 (freeze of two off-boundary robots at distance `s ≥ 2`, outside the
inner-corner exception, in two-node traps) and Lemma 3 (two robots at distance `s ≥ 8` kept
near their nodes).  Here:

* `edge_trap`: two adjacent off-boundary nodes are a trap.  A lone off-boundary robot sees
  nothing, so every frame realises its view, and the adversary sends it to the other node.
* `separated_freeze` (Lemma 3, improved to `s ≥ 6`, with the referee's `2 × 2` blocks): robots
  pairwise at distance `≥ 6` are frozen, each within distance 2 of its node.
* `pair_edges_full`, `pair_freeze` (**Lemma 2, in full**, on grids with `m, n ≥ 6`): two
  off-boundary robots at distance `s ≥ 2`, outside the inner-corner exception
  (`InnerCornerException`: diagonal neighbours, one of them on an inner corner), are frozen in
  two-node traps, each within distance 1 of its node.  The report's machine check (and the
  referee's) is replaced by a proof: `away` (a robot that is not `Blocked` steps away),
  `blocked_edges` (the blocked robot at `s = 3` steps towards the other). -/

/-- A node off the boundary. -/
def OffB (m n : ℕ) (p : ℕ × ℕ) : Prop := 1 ≤ p.1 ∧ p.1 + 2 ≤ m ∧ 1 ≤ p.2 ∧ p.2 + 2 ≤ n

lemma offB_nbr {m n : ℕ} {p : ℕ × ℕ} (h : OffB m n p) (d : Dir) :
    (nbrPos m n p d).isNone = false := by
  obtain ⟨a, b⟩ := p
  simp only [OffB] at h
  have ha : a ≠ 0 := by omega
  have hb : b ≠ 0 := by omega
  fin_cases d <;> simp [nbrPos, ha, hb] <;> omega

/-- Two adjacent nodes. -/
def Adj (m n : ℕ) (p q : ℕ × ℕ) : Prop :=
  (∃ δ, nbrPos m n p δ = some q) ∧ (∃ δ, nbrPos m n q δ = some p)

lemma syms_trans : ∀ d e : Dir, ∃ g ∈ syms, g d = e := by decide +kernel

/-- **Two adjacent off-boundary nodes are a trap.** -/
theorem edge_trap (alg : GridAlgo) (m n : ℕ) (x y : ℕ × ℕ) (hx : OffB m n x) (hy : OffB m n y)
    (hxy : Adj m n x y) : TrapSet alg m n (fun z => z = x ∨ z = y) := by
  intro c i hin hfree
  set p := (c i).pos
  have hoff : OffB m n p := by rcases hin with h | h <;> rw [h] <;> assumption
  set N := nbhdG m n c p
  have hN : ∀ δ, N δ = emptyG alg.colours := by
    intro δ
    rw [show N δ = _ from nbhd_free m n c p hfree δ, offB_nbr hoff δ]
    rfl
  obtain ⟨hg0, hg0r⟩ := canonFrameG_spec N
  have hreal : ∀ g : Dir → Dir, ∀ j, N (g j) = canonG N j := by
    intro g j; rw [← hg0r j, hN, hN]
  obtain ⟨δ, hδ⟩ : ∃ δ, nbrPos m n p δ = some (if p = x then y else x) := by
    rcases hin with h | h
    · simp only [h, ↓reduceIte]; exact hxy.1
    · by_cases h' : p = x
      · simp only [h', ↓reduceIte]; exact hxy.1
      · simp only [h', ↓reduceIte]; rw [h]; exact hxy.2
  generalize (alg.rule (viewG m n c i)).2 = mv
  cases mv with
  | stay => exact ⟨canonFrameG N, hg0, hreal _, hin⟩
  | step d =>
    obtain ⟨g, hg, hgd⟩ := syms_trans d δ
    refine ⟨g, hg, hreal g, ?_⟩
    have key : newPos m n p (.step d) g = (if p = x then y else x) := by
      simp only [newPos, hgd, hδ]
    rw [key]
    split_ifs with h'
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- The block of a node of the grid: it contains the node, it is in the grid, and its nodes
are within distance 2 of the node. -/
def blockOf (m n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 (m - 2), min p.2 (n - 2))

lemma blockOf_spec {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p.1 < m ∧ p.2 < n) :
    inB (blockOf m n p) p ∧ ((blockOf m n p).1 + 1 < m ∧ (blockOf m n p).2 + 1 < n) ∧
      ∀ x, inB (blockOf m n p) x → dist p x ≤ 2 := by
  obtain ⟨a, b⟩ := p
  simp only [blockOf, inB, dist] at hp ⊢
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  rintro ⟨x1, x2⟩ ⟨h1, h2⟩
  simp only at h1 h2 ⊢
  omega

lemma dist_tri (x y z : ℕ × ℕ) : dist x z ≤ dist x y + dist y z := by
  simp only [dist]; omega

lemma dist_comm (x y : ℕ × ℕ) : dist x y = dist y x := by
  simp only [dist]; omega

/-- **Lemma 3 (separated robots), improved to `s ≥ 6`.**  If an admissible prefix brings the
robots, at time `t0`, onto nodes of the grid pairwise at distance at least 6, the adversary
keeps every robot for ever within distance 2 of its node at `t0`. -/
theorem separated_freeze (alg : GridAlgo) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (σ0 : ℕ → Fin alg.robots → Dir → Dir) (t0 : ℕ)
    (hσ0 : ∀ t < t0, ∀ i, σ0 t i ∈ syms ∧ ∀ j,
      nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos (σ0 t i j) =
        canonG (nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos) j)
    (hgrid : ∀ i, (runG alg m n σ0 t0 i).pos.1 < m ∧ (runG alg m n σ0 t0 i).pos.2 < n)
    (hsep : ∀ i j, i ≠ j → 6 ≤ dist (runG alg m n σ0 t0 i).pos (runG alg m n σ0 t0 j).pos) :
    ∃ σ, AdmissibleG alg m n σ ∧ (∀ t, t ≤ t0 → runG alg m n σ t = runG alg m n σ0 t) ∧
      ∀ t, t0 ≤ t → ∀ i, dist (runG alg m n σ0 t0 i).pos (runG alg m n σ t i).pos ≤ 2 := by
  let β := fun i => blockOf m n (runG alg m n σ0 t0 i).pos
  have hspec := fun i => blockOf_spec hm hn (hgrid i)
  have hfar : FarBlocks alg β := by
    intro i j hij x y hx hy
    have h1 := (hspec i).2.2 x hx
    have h2 := (hspec j).2.2 y hy
    have h3 : 6 ≤ dist (runG alg m n σ0 t0 i).pos (runG alg m n σ0 t0 j).pos := hsep i j hij
    have t1 := dist_tri (runG alg m n σ0 t0 i).pos x (runG alg m n σ0 t0 j).pos
    have t2 := dist_tri x y (runG alg m n σ0 t0 j).pos
    have t3 := dist_comm y (runG alg m n σ0 t0 j).pos
    omega
  obtain ⟨σ, hσ, hpre, hin⟩ := freeze alg m n σ0 t0 β hσ0 (fun i => (hspec i).2.1) hfar
    (fun i => (hspec i).1)
  exact ⟨σ, hσ, hpre, fun t ht i => (hspec i).2.2 _ (hin t ht i)⟩

/-- **The two-node traps of Lemma 2.**  Two off-boundary robots at distance `s ≥ 2`, on a grid
with `m, n ≥ 4`, have adjacent off-boundary nodes `q1`, `q2` such that the two traps
`{p1, q1}`, `{p2, q2}` are at distance at least 2, when `s ≥ 4` or when both robots are at
distance at least 2 from every wall. -/
theorem pair_edges {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) (p1 p2 : ℕ × ℕ) (h1 : OffB m n p1)
    (h2 : OffB m n p2) (hs : 2 ≤ dist p1 p2)
    (hcase : 4 ≤ dist p1 p2 ∨ (2 ≤ p1.1 ∧ p1.1 + 3 ≤ m ∧ 2 ≤ p1.2 ∧ p1.2 + 3 ≤ n ∧
      2 ≤ p2.1 ∧ p2.1 + 3 ≤ m ∧ 2 ≤ p2.2 ∧ p2.2 + 3 ≤ n)) :
    ∃ q1 q2, OffB m n q1 ∧ OffB m n q2 ∧ Adj m n p1 q1 ∧ Adj m n p2 q2 ∧
      ∀ x y, (x = p1 ∨ x = q1) → (y = p2 ∨ y = q2) → 2 ≤ dist x y := by
  obtain ⟨a1, b1⟩ := p1
  obtain ⟨a2, b2⟩ := p2
  simp only [OffB, dist] at h1 h2 hs hcase
  -- the vertical neighbours, up and down
  have adj_dn : ∀ a b, 1 ≤ a → a + 3 ≤ m → 1 ≤ b → b + 2 ≤ n →
      Adj m n (a, b) (a + 1, b) := by
    intro a b _ _ _ _
    refine ⟨⟨2, ?_⟩, ⟨0, ?_⟩⟩ <;> simp [nbrPos] <;> omega
  have adj_up : ∀ a b, 2 ≤ a → a + 2 ≤ m → 1 ≤ b → b + 2 ≤ n →
      Adj m n (a, b) (a - 1, b) := by
    intro a b _ _ _ _
    have ha : a ≠ 0 := by omega
    have ha' : a - 1 ≠ 0 := by omega
    refine ⟨⟨0, ?_⟩, ⟨2, ?_⟩⟩ <;> simp [nbrPos, ha] <;> omega
  have adj_rt : ∀ a b, 1 ≤ a → a + 2 ≤ m → 1 ≤ b → b + 3 ≤ n →
      Adj m n (a, b) (a, b + 1) := by
    intro a b _ _ _ _
    refine ⟨⟨1, ?_⟩, ⟨3, ?_⟩⟩ <;> simp [nbrPos] <;> omega
  have adj_lt : ∀ a b, 1 ≤ a → a + 2 ≤ m → 2 ≤ b → b + 2 ≤ n →
      Adj m n (a, b) (a, b - 1) := by
    intro a b _ _ _ _
    have hb : b ≠ 0 := by omega
    refine ⟨⟨3, ?_⟩, ⟨1, ?_⟩⟩ <;> simp [nbrPos, hb] <;> omega
  -- a vertical off-boundary neighbour
  have vnb : ∀ a b, 1 ≤ a → a + 2 ≤ m → 1 ≤ b → b + 2 ≤ n → ∃ a', OffB m n (a', b) ∧
      Adj m n (a, b) (a', b) ∧ (a' = a + 1 ∨ a' + 1 = a) := by
    intro a b ha1 ha2 hb1 hb2
    by_cases h : a + 3 ≤ m
    · exact ⟨a + 1, by simp only [OffB]; omega, adj_dn a b ha1 h hb1 hb2, Or.inl rfl⟩
    · exact ⟨a - 1, by simp only [OffB]; omega, adj_up a b (by omega) ha2 hb1 hb2,
        Or.inr (by omega)⟩
  rcases hcase with hcase | hcase
  · obtain ⟨a1', hq1, hadj1, ha1'⟩ := vnb a1 b1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
    obtain ⟨a2', hq2, hadj2, ha2'⟩ := vnb a2 b2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
    refine ⟨_, _, hq1, hq2, hadj1, hadj2, ?_⟩
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [dist] <;> omega
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcase
    by_cases hrow : a1 = a2
    · subst hrow
      by_cases hc : b1 < b2
      · refine ⟨(a1, b1 - 1), (a1, b2 + 1), by simp only [OffB]; omega,
          by simp only [OffB]; omega, adj_lt a1 b1 (by omega) (by omega) c3 (by omega),
          adj_rt a1 b2 (by omega) (by omega) (by omega) c8, ?_⟩
        rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [dist] <;> omega
      · refine ⟨(a1, b1 + 1), (a1, b2 - 1), by simp only [OffB]; omega,
          by simp only [OffB]; omega, adj_rt a1 b1 (by omega) (by omega) (by omega) c4,
          adj_lt a1 b2 (by omega) (by omega) c7 (by omega), ?_⟩
        rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [dist] <;> omega
    · by_cases hr : a1 < a2
      · refine ⟨(a1 - 1, b1), (a2 + 1, b2), by simp only [OffB]; omega,
          by simp only [OffB]; omega, adj_up a1 b1 c1 (by omega) (by omega) (by omega),
          adj_dn a2 b2 (by omega) c6 (by omega) (by omega), ?_⟩
        rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [dist] <;> omega
      · refine ⟨(a1 + 1, b1), (a2 - 1, b2), by simp only [OffB]; omega,
          by simp only [OffB]; omega, adj_dn a1 b1 (by omega) c2 (by omega) (by omega),
          adj_up a2 b2 c5 (by omega) (by omega) (by omega), ?_⟩
        rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [dist] <;> omega

/-! ### Lemma 2 in full: the inner-corner exception -/

lemma adj_dn {m n : ℕ} (a b : ℕ) (h1 : 1 ≤ a) (h2 : a + 3 ≤ m) (h3 : 1 ≤ b) (h4 : b + 2 ≤ n) :
    Adj m n (a, b) (a + 1, b) := by
  refine ⟨⟨2, ?_⟩, ⟨0, ?_⟩⟩ <;> simp [nbrPos] <;> omega

lemma adj_up {m n : ℕ} (a b : ℕ) (h1 : 2 ≤ a) (h2 : a + 2 ≤ m) (h3 : 1 ≤ b) (h4 : b + 2 ≤ n) :
    Adj m n (a, b) (a - 1, b) := by
  have ha : a ≠ 0 := by omega
  refine ⟨⟨0, ?_⟩, ⟨2, ?_⟩⟩ <;> simp [nbrPos, ha] <;> omega

lemma adj_rt {m n : ℕ} (a b : ℕ) (h1 : 1 ≤ a) (h2 : a + 2 ≤ m) (h3 : 1 ≤ b) (h4 : b + 3 ≤ n) :
    Adj m n (a, b) (a, b + 1) := by
  refine ⟨⟨1, ?_⟩, ⟨3, ?_⟩⟩ <;> simp [nbrPos] <;> omega

lemma adj_lt {m n : ℕ} (a b : ℕ) (h1 : 1 ≤ a) (h2 : a + 2 ≤ m) (h3 : 2 ≤ b) (h4 : b + 2 ≤ n) :
    Adj m n (a, b) (a, b - 1) := by
  have hb : b ≠ 0 := by omega
  refine ⟨⟨3, ?_⟩, ⟨1, ?_⟩⟩ <;> simp [nbrPos, hb] <;> omega

/-- A robot at `p` is **blocked** with respect to `p'` if both directions away from `p'` lead to
the boundary: `p` is on an inner corner and `p'` lies towards the interior in both coordinates. -/
def Blocked (m n : ℕ) (p p' : ℕ × ℕ) : Prop :=
  p.1 ≠ p'.1 ∧ p.2 ≠ p'.2 ∧ (p.1 < p'.1 → p.1 = 1) ∧ (p'.1 < p.1 → p.1 + 2 = m) ∧
    (p.2 < p'.2 → p.2 = 1) ∧ (p'.2 < p.2 → p.2 + 2 = n)

/-- An off-boundary robot that is not blocked has an off-boundary neighbour farther from `p'`. -/
lemma away {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) (p p' : ℕ × ℕ) (hp : OffB m n p)
    (hb : ¬ Blocked m n p p') :
    ∃ q, OffB m n q ∧ Adj m n p q ∧ dist q p' = dist p p' + 1 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  simp only [OffB, Blocked] at hp hb
  by_cases h1 : a < a' ∧ 2 ≤ a
  · exact ⟨(a - 1, b), by simp only [OffB]; omega, adj_up a b h1.2 hp.2.1 hp.2.2.1 hp.2.2.2,
      by simp only [dist]; omega⟩
  by_cases h2 : a' < a ∧ a + 3 ≤ m
  · exact ⟨(a + 1, b), by simp only [OffB]; omega, adj_dn a b hp.1 h2.2 hp.2.2.1 hp.2.2.2,
      by simp only [dist]; omega⟩
  by_cases h3 : a = a'
  · by_cases h3' : a + 3 ≤ m
    · exact ⟨(a + 1, b), by simp only [OffB]; omega, adj_dn a b hp.1 h3' hp.2.2.1 hp.2.2.2,
        by simp only [dist]; omega⟩
    · exact ⟨(a - 1, b), by simp only [OffB]; omega,
        adj_up a b (by omega) hp.2.1 hp.2.2.1 hp.2.2.2, by simp only [dist]; omega⟩
  by_cases h4 : b < b' ∧ 2 ≤ b
  · exact ⟨(a, b - 1), by simp only [OffB]; omega, adj_lt a b hp.1 hp.2.1 h4.2 hp.2.2.2,
      by simp only [dist]; omega⟩
  by_cases h5 : b' < b ∧ b + 3 ≤ n
  · exact ⟨(a, b + 1), by simp only [OffB]; omega, adj_rt a b hp.1 hp.2.1 hp.2.2.1 h5.2,
      by simp only [dist]; omega⟩
  by_cases h6 : b = b'
  · by_cases h6' : b + 3 ≤ n
    · exact ⟨(a, b + 1), by simp only [OffB]; omega, adj_rt a b hp.1 hp.2.1 hp.2.2.1 h6',
        by simp only [dist]; omega⟩
    · exact ⟨(a, b - 1), by simp only [OffB]; omega,
        adj_lt a b hp.1 hp.2.1 (by omega) hp.2.2.2, by simp only [dist]; omega⟩
  exfalso
  exact hb ⟨h3, h6, by omega, by omega, by omega, by omega⟩

/-- The blocked case with `s = 3`: the blocked robot steps towards the other along the
coordinate in which they differ by one, the other steps away. -/
lemma blocked_edges {m n : ℕ} (hm : 6 ≤ m) (hn : 6 ≤ n) (p1 p2 : ℕ × ℕ) (h1 : OffB m n p1)
    (h2 : OffB m n p2) (hs : dist p1 p2 = 3) (hb1 : Blocked m n p1 p2) :
    ∃ q1 q2, OffB m n q1 ∧ OffB m n q2 ∧ Adj m n p1 q1 ∧ Adj m n p2 q2 ∧
      ∀ x y, (x = p1 ∨ x = q1) → (y = p2 ∨ y = q2) → 2 ≤ dist x y := by
  have hb2 : ¬ Blocked m n p2 p1 := by
    obtain ⟨a1, b1⟩ := p1; obtain ⟨a2, b2⟩ := p2
    simp only [Blocked, OffB, dist] at hb1 h1 h2 hs ⊢
    omega
  obtain ⟨q2, hq2, hadj2, hd2⟩ := away (by omega) (by omega) p2 p1 h2 hb2
  have hq1 : ∃ q1, OffB m n q1 ∧ Adj m n p1 q1 ∧ 2 ≤ dist q1 p2 := by
    obtain ⟨a1, b1⟩ := p1; obtain ⟨a2, b2⟩ := p2
    simp only [Blocked, OffB, dist] at hb1 h1 h2 hs
    by_cases hx : a1 + 1 = a2
    · exact ⟨(a1 + 1, b1), by simp only [OffB]; omega, adj_dn a1 b1 h1.1 (by omega) h1.2.2.1
        h1.2.2.2, by simp only [dist]; omega⟩
    by_cases hx' : a2 + 1 = a1
    · exact ⟨(a1 - 1, b1), by simp only [OffB]; omega, adj_up a1 b1 (by omega) h1.2.1 h1.2.2.1
        h1.2.2.2, by simp only [dist]; omega⟩
    by_cases hy : b1 + 1 = b2
    · exact ⟨(a1, b1 + 1), by simp only [OffB]; omega, adj_rt a1 b1 h1.1 h1.2.1 h1.2.2.1
        (by omega), by simp only [dist]; omega⟩
    · exact ⟨(a1, b1 - 1), by simp only [OffB]; omega, adj_lt a1 b1 h1.1 h1.2.1 (by omega)
        h1.2.2.2, by simp only [dist]; omega⟩
  obtain ⟨q1, hq1, hadj1, hd1⟩ := hq1
  refine ⟨q1, q2, hq1, hq2, hadj1, hadj2, ?_⟩
  have hp1q1 : dist p1 q1 = 1 := by obtain ⟨δ, hδ⟩ := hadj1.1; exact dist_nbr _ _ δ hδ
  have e1 := dist_comm p1 p2
  have e2 := dist_comm p1 q2
  have e3 := dist_tri p1 q1 q2
  intro x y hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · omega
  · omega
  · exact hd1
  · omega

/-- **The inner-corner exception of Lemma 2**: the two robots are diagonal neighbours and one of
them is on an inner corner with the other towards the interior. -/
def InnerCornerException (m n : ℕ) (p1 p2 : ℕ × ℕ) : Prop :=
  dist p1 p2 = 2 ∧ (Blocked m n p1 p2 ∨ Blocked m n p2 p1)

/-- **Lemma 2 (the traps), in full.**  Two off-boundary robots at distance `s ≥ 2`, on a grid
with `m, n ≥ 6`, outside the inner-corner exception, have two-node traps at distance at least
2. -/
theorem pair_edges_full {m n : ℕ} (hm : 6 ≤ m) (hn : 6 ≤ n) (p1 p2 : ℕ × ℕ) (h1 : OffB m n p1)
    (h2 : OffB m n p2) (hs : 2 ≤ dist p1 p2) (hexc : ¬ InnerCornerException m n p1 p2) :
    ∃ q1 q2, OffB m n q1 ∧ OffB m n q2 ∧ Adj m n p1 q1 ∧ Adj m n p2 q2 ∧
      ∀ x y, (x = p1 ∨ x = q1) → (y = p2 ∨ y = q2) → 2 ≤ dist x y := by
  by_cases hs4 : 4 ≤ dist p1 p2
  · exact pair_edges (by omega) (by omega) p1 p2 h1 h2 hs (Or.inl hs4)
  by_cases hb1 : Blocked m n p1 p2
  · have h3 : dist p1 p2 = 3 := by
      have : dist p1 p2 ≠ 2 := fun h => hexc ⟨h, Or.inl hb1⟩
      omega
    exact blocked_edges hm hn p1 p2 h1 h2 h3 hb1
  by_cases hb2 : Blocked m n p2 p1
  · have h3 : dist p2 p1 = 3 := by
      have : dist p1 p2 ≠ 2 := fun h => hexc ⟨h, Or.inr hb2⟩
      rw [dist_comm]; omega
    obtain ⟨q2, q1, hq2, hq1, hadj2, hadj1, hfar⟩ := blocked_edges hm hn p2 p1 h2 h1 h3 hb2
    refine ⟨q1, q2, hq1, hq2, hadj1, hadj2, fun x y hx hy => ?_⟩
    rw [dist_comm]; exact hfar y x hy hx
  obtain ⟨q1, hq1, hadj1, hd1⟩ := away (by omega) (by omega) p1 p2 h1 hb1
  obtain ⟨q2, hq2, hadj2, hd2⟩ := away (by omega) (by omega) p2 p1 h2 hb2
  refine ⟨q1, q2, hq1, hq2, hadj1, hadj2, ?_⟩
  have hp2q2 : dist p2 q2 = 1 := by obtain ⟨δ, hδ⟩ := hadj2.1; exact dist_nbr _ _ δ hδ
  have e1 := dist_comm p1 p2
  have e2 := dist_comm p1 q2
  have e3 := dist_tri q1 q2 p2
  have e4 := dist_comm q2 p2
  intro x y hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · exact hs
  · omega
  · omega
  · omega

/-- **Lemma 2 (freeze of two robots).**  If an admissible prefix brings the two robots, at time
`t0`, onto off-boundary nodes at distance `s ≥ 2`, outside the inner-corner exception, on a grid
with `m, n ≥ 6`, the adversary keeps each robot for ever within distance 1 of its node at
`t0`. -/
theorem pair_freeze (alg : GridAlgo) (h2 : alg.robots = 2) (m n : ℕ) (hm : 6 ≤ m) (hn : 6 ≤ n)
    (σ0 : ℕ → Fin alg.robots → Dir → Dir) (t0 : ℕ)
    (hσ0 : ∀ t < t0, ∀ i, σ0 t i ∈ syms ∧ ∀ j,
      nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos (σ0 t i j) =
        canonG (nbhdG m n (runG alg m n σ0 t) (runG alg m n σ0 t i).pos) j)
    (i0 i1 : Fin alg.robots) (h01 : i0 ≠ i1)
    (hoff0 : OffB m n (runG alg m n σ0 t0 i0).pos) (hoff1 : OffB m n (runG alg m n σ0 t0 i1).pos)
    (hs : 2 ≤ dist (runG alg m n σ0 t0 i0).pos (runG alg m n σ0 t0 i1).pos)
    (hexc : ¬ InnerCornerException m n (runG alg m n σ0 t0 i0).pos (runG alg m n σ0 t0 i1).pos) :
    ∃ σ, AdmissibleG alg m n σ ∧ (∀ t, t ≤ t0 → runG alg m n σ t = runG alg m n σ0 t) ∧
      ∀ t, t0 ≤ t → ∀ i, dist (runG alg m n σ0 t0 i).pos (runG alg m n σ t i).pos ≤ 1 := by
  have hall : ∀ i : Fin alg.robots, i = i0 ∨ i = i1 := by
    intro i
    have := i.2; have := i0.2; have := i1.2
    have h01' : i0.val ≠ i1.val := fun h => h01 (Fin.ext h)
    rcases (show i.val = i0.val ∨ i.val = i1.val by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  set P := fun i => (runG alg m n σ0 t0 i).pos
  obtain ⟨q0, q1, hq0, hq1, hadj0, hadj1, hfar01⟩ :=
    pair_edges_full hm hn (P i0) (P i1) hoff0 hoff1 hs hexc
  classical
  let Q : Fin alg.robots → ℕ × ℕ := fun i => if i = i0 then q0 else q1
  let S : Fin alg.robots → ℕ × ℕ → Prop := fun i z => z = P i ∨ z = Q i
  have hQ0 : Q i0 = q0 := by simp [Q]
  have hQ1 : Q i1 = q1 := by simp [Q, Ne.symm h01]
  have hS : ∀ i, TrapSet alg m n (S i) := by
    intro i
    rcases hall i with rfl | rfl
    · simp only [S]; rw [hQ0]; exact edge_trap alg m n _ _ hoff0 hq0 hadj0
    · simp only [S]; rw [hQ1]; exact edge_trap alg m n _ _ hoff1 hq1 hadj1
  have hfar : FarTraps alg S := by
    intro i j hij x y hx hy
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · exact absurd rfl hij
    · simp only [S] at hx hy; rw [hQ0] at hx; rw [hQ1] at hy; exact hfar01 x y hx hy
    · simp only [S] at hx hy; rw [hQ1] at hx; rw [hQ0] at hy
      rw [dist_comm]; exact hfar01 y x hy hx
    · exact absurd rfl hij
  obtain ⟨σ, hσ, hpre, hin⟩ := freezeTraps alg m n σ0 t0 S hσ0 hS hfar (fun i => Or.inl rfl)
  refine ⟨σ, hσ, hpre, fun t ht i => ?_⟩
  have hdq : dist (P i) (Q i) = 1 := by
    rcases hall i with rfl | rfl
    · rw [hQ0]; obtain ⟨δ, hδ⟩ := hadj0.1; exact dist_nbr _ _ δ hδ
    · rw [hQ1]; obtain ⟨δ, hδ⟩ := hadj1.1; exact dist_nbr _ _ δ hδ
  rcases hin t ht i with h | h
  · show dist (P i) _ ≤ 1; rw [h, dist_self]; omega
  · show dist (P i) _ ≤ 1; rw [h]; omega

/-! ## One robot cannot explore -/

lemma mem_visitedG {alg : GridAlgo} {m n : ℕ} {σ : ℕ → Fin alg.robots → Dir → Dir} {T : ℕ}
    {q : ℕ × ℕ} (h : q ∈ visitedG alg m n σ T) :
    ∃ t ≤ T, ∃ i, (runG alg m n σ t i).pos = q := by
  simp only [visitedG, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and] at h
  obtain ⟨t, ht, i, hi⟩ := h
  exact ⟨t, by omega, i, hi⟩

lemma mem_allNodes {m n a b : ℕ} (ha : a < m) (hb : b < n) : (a, b) ∈ allNodes m n :=
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩

/-- **One robot cannot explore** (the `2 × 3` grid, an instance of the survey's range).  The
robot starts on the grid; the adversary keeps it in a `2 × 2` block from the start on
(`freeze`); a node of the third column (or of the first) is never visited. -/
theorem one_robot_fails (alg : GridAlgo) (h1 : alg.robots = 1) : ¬ SolvesGrid alg 2 3 := by
  intro ⟨hon, hsol⟩
  have huniq : ∀ i j : Fin alg.robots, i = j := fun i j => Fin.ext (by omega)
  let i0 : Fin alg.robots := ⟨0, by omega⟩
  set σc := canonSched alg 2 3
  have hstart := hon i0
  set b := (alg.start 2 3 i0).pos.2 with hb
  let β : Fin alg.robots → ℕ × ℕ := fun _ => (0, min b 1)
  have hβ : ∀ i, (β i).1 + 1 < 2 ∧ (β i).2 + 1 < 3 := fun i => ⟨by simp [β], by
    simp only [β]; omega⟩
  have hfar : FarBlocks alg β := fun i j hij => absurd (huniq i j) hij
  have h0 : ∀ i, inB (β i) (runG alg 2 3 σc 0 i).pos := by
    intro i
    rw [huniq i i0]
    show inB (β i0) (alg.start 2 3 i0).pos
    simp only [inB, β]
    constructor <;> omega
  obtain ⟨σ, hσ, _, hin⟩ := freeze alg 2 3 σc 0 β (fun t ht => absurd ht (Nat.not_lt_zero t))
    hβ hfar h0
  obtain ⟨T, _, hvis⟩ := hsol σ hσ
  let x : ℕ := if min b 1 = 0 then 2 else 0
  have hx : x < 3 := by simp only [x]; split <;> omega
  obtain ⟨t, _, i, hi⟩ := mem_visitedG (hvis (mem_allNodes (show 0 < 2 by omega) hx))
  have h := hin t (Nat.zero_le t) i
  rw [hi] at h
  simp only [inB, β, x] at h
  split at h <;> omega

/-- **Every algorithm that solves every grid of the survey's range has at least two robots.** -/
theorem two_le_robots (alg : GridAlgo) (h : SolvesGrid alg 2 3) : 2 ≤ alg.robots := by
  by_contra hlt
  exact one_robot_fails alg (by have := alg.robots_pos; omega) h

end MobilityMatters.Theorems.GridTwoRobotsGlobal

#print axioms MobilityMatters.Theorems.GridTwoRobotsGlobal.one_robot_fails
#print axioms MobilityMatters.Theorems.GridTwoRobotsGlobal.freeze
#print axioms MobilityMatters.Theorems.GridTwoRobotsGlobal.trap_step
#print axioms MobilityMatters.Theorems.GridTwoRobotsGlobal.pair_freeze
#print axioms MobilityMatters.Theorems.GridTwoRobotsGlobal.separated_freeze
