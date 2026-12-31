module

public import MobilityMatters.Survey.ObliviousExploration.GeneratedGrid

@[expose] public section

/-!
# The grid variant of `oblivious-exploration` with the full view: a three-robot witness

`Models.model_grid` is assembled with the full view of [Devismes2012Grid]
(`Assemble/ObliviousGridFull.lean`): every robot sees the number of robots on every node of
the grid, in a frame of the grid that the adversary chooses among all its symmetries.

This file gives the generated model a **non-degenerate** witness: an algorithm with three
oblivious robots that explores the `(1,4)`-grid (the path of four nodes, `k = 3 < n = 4`) and
stops, against every fair schedule and every choice of frames
(`chain_solves`).  It is the non-vacuity witness of row 22
(`obligation_lb_Devismes2012Grid_grid_0`, `QuestionOn True (agents ≤ 2)`): the class of every
grid is met by a three-robot algorithm on a grid where three robots do not already cover the
nodes (`grid_met_three`), whereas the earlier witness `GeneratedGrid.grid_met` is one robot on
the one-node grid.

**The algorithm** (`chainRule`, in the robot's frame of the path `0 – 1 – 2 – 3`; the rules are
closed under the reversal of the path, so the move does not depend on the frame,
`dest_frame`):

| occupancy of `0,1,2,3` | robot that moves | to |
|---|---|---|
| `1,1,1,0` (and mirror `0,1,1,1`) | the end of the block next to the free end | the free end |
| `1,1,0,1` (and mirror `1,0,1,1`) | the robot at the end of the pair | onto the middle robot (a tower) |
| `0,2,0,1` (and mirror `1,0,2,0`) | the lone robot | towards the tower |
| anything else | nobody | |

From the start `{0, 1, 3}` the run is `{0,1,3} → {1,1,3} → {1,1,2}` (terminal), and every node
is visited.  In every configuration at most one robot is enabled, so the schedule only delays
the run (fairness makes each step happen).  This is not the algorithm of [Devismes2012Grid]
(§4, three phases on every grid of at least four columns); it is a small exact witness that the
model's goal is reachable by a non-trivial team.
-/

namespace MobilityMatters.Survey.ObliviousExploration.GridFull

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.ObliviousGridFull
open MobilityMatters.Survey.ObliviousExploration.GeneratedGrid

/-! ## The algorithm -/

/-- The number of robots the view shows on the node of row `0` and column `j` (`0` if there is
no such node). -/
def colCount {a b : ℕ} (v : HopView (Fin a × Fin b) (Fin 1)) (j : ℕ) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin a × Fin b => x.1.val = 0 ∧ x.2.val = j),
    (v.colours x).card

/-- A step to the next column of the local frame. -/
def stepRight {a b : ℕ} (o : Fin a × Fin b) : RobotAct (Fin a × Fin b) :=
  if h : o.2.val + 1 < b then .step (o.1, ⟨o.2.val + 1, h⟩) else .stay

/-- A step to the previous column of the local frame. -/
def stepLeft {a b : ℕ} (o : Fin a × Fin b) : RobotAct (Fin a × Fin b) :=
  if h : 1 ≤ o.2.val then .step (o.1, ⟨o.2.val - 1, by omega⟩) else .stay

/-- The **rule** of the three robots on the path of four nodes (the table above); on every
other grid the robots stay. -/
def chainRule (a b : ℕ) (v : HopView (Fin a × Fin b) (Fin 1)) : RobotAct (Fin a × Fin b) :=
  if a = 1 ∧ b = 4 then
    if ((colCount v 0, colCount v 1, colCount v 2, colCount v 3) = (1, 1, 1, 0) ∧
          v.origin.2.val = 2) ∨
       ((colCount v 0, colCount v 1, colCount v 2, colCount v 3) = (1, 1, 0, 1) ∧
          v.origin.2.val = 0) ∨
       ((colCount v 0, colCount v 1, colCount v 2, colCount v 3) = (1, 0, 2, 0) ∧
          v.origin.2.val = 0)
    then stepRight v.origin
    else if ((colCount v 0, colCount v 1, colCount v 2, colCount v 3) = (0, 1, 1, 1) ∧
          v.origin.2.val = 1) ∨
       ((colCount v 0, colCount v 1, colCount v 2, colCount v 3) = (1, 0, 1, 1) ∧
          v.origin.2.val = 3) ∨
       ((colCount v 0, colCount v 1, colCount v 2, colCount v 3) = (0, 2, 0, 1) ∧
          v.origin.2.val = 3)
    then stepLeft v.origin
    else .stay
  else .stay

/-- The **program**: three oblivious robots (one state, one colour) running `chainRule`. -/
def chainProgram : GridRobotProgram 1 1 where
  robots := 3
  initPos := fun _ _ ha hb _ => (⟨0, ha⟩, ⟨0, hb⟩)
  init := 0
  initLight := 0
  compute := fun a b s v => (s, 0, chainRule a b v)
  stopped := fun _ => False
  staysWhenStopped := fun _ _ _ _ h => h.elim

/-- The **algorithm** of the generated model: oblivious, three robots. -/
def chainAlgo : Models.model_grid.Algo :=
  ⟨{ colours := 1, states := 1, program := chainProgram }, ⟨rfl, rfl⟩⟩

theorem chainAlgo_agents : Models.model_grid.agents chainAlgo = 3 := rfl

/-! ## The moves on the path of four nodes do not depend on the frame -/

/-- The system of the three robots on the `(1,4)`-grid with the full view. -/
abbrev Sys := gridSystem 1 4 (fullRange 1 4) (Fin 1) 3

/-- The algorithm the program gives there. -/
abbrev Alg := chainProgram.toAlgorithm 1 4 (fullRange 1 4)

/-- The **global destination** of robot `i` in the placement `p`, under the frames `adv`. -/
def dest (adv : Sys.Adv) (p : Fin 3 → Fin 1 × Fin 4) (i : Fin 3) : Fin 1 × Fin 4 :=
  Sys.move adv (fun j => (p j, (0 : Fin 1))) i
    (Alg.compute 0 (Sys.look adv (fun j => (p j, (0 : Fin 1))) i)).2.2

/-- The identity frames. -/
def idAdv : Sys.Adv := fun _ => Frame.identity _

/-- The reversed frames. -/
def flipAdv : Sys.Adv := fun _ => gridFlipSecond 1 4

theorem look_own (adv : Sys.Adv) (c : Fin 3 → Sys.Pos × Sys.Light) (i : Fin 3) :
    Sys.look adv c i = Sys.look (fun _ => adv i) c i := rfl

theorem move_own (adv : Sys.Adv) (c : Fin 3 → Sys.Pos × Sys.Light) (i : Fin 3) (a : Sys.Act) :
    Sys.move adv c i a = Sys.move (fun _ => adv i) c i a := rfl

/-- The destination reads only the robot's own frame. -/
theorem dest_own (adv : Sys.Adv) (p : Fin 3 → Fin 1 × Fin 4) (i : Fin 3) :
    dest adv p i = dest (fun _ => adv i) p i := rfl

set_option maxRecDepth 100000 in
/-- The symmetries of the path of four nodes: the identity and the reversal. -/
theorem path4_automorphisms : ∀ g : Fin 1 × Fin 4 → Fin 1 × Fin 4,
    (∀ x y, (gridGraph 1 4).Adj x y ↔ (gridGraph 1 4).Adj (g x) (g y)) →
    (∀ x, g x = x) ∨ (∀ x, g x = (gridFlipSecond 1 4).toFun x) := by
  decide +kernel

/-- **Every frame of the path of four nodes is the identity or the reversal.** -/
theorem path4_frames (f : Frame (gridGraph 1 4)) :
    f = Frame.identity _ ∨ f = gridFlipSecond 1 4 := by
  rcases path4_automorphisms f.toFun f.adj with h | h
  · left
    have hinv : ∀ x, f.invFun x = x := fun x => by
      have := f.left_inv x
      rwa [h x] at this
    cases f with
    | mk tf inf l r ad =>
      have h1 : tf = (Frame.identity (gridGraph 1 4)).toFun := funext h
      have h2 : inf = (Frame.identity (gridGraph 1 4)).invFun := funext hinv
      subst h1 h2
      rfl
  · right
    have hinv : ∀ x, f.invFun x = (gridFlipSecond 1 4).toFun x := fun x => by
      have := f.left_inv ((gridFlipSecond 1 4).toFun x)
      have hh : (gridFlipSecond 1 4).toFun ((gridFlipSecond 1 4).toFun x) = x :=
        (gridFlipSecond 1 4).left_inv x
      rw [h, hh] at this
      exact this
    cases f with
    | mk tf inf l r ad =>
      have h1 : tf = (gridFlipSecond 1 4).toFun := funext h
      have h2 : inf = (gridFlipSecond 1 4).invFun := funext hinv
      subst h1 h2
      rfl

set_option maxRecDepth 100000 in
/-- The rule is closed under the reversal of the path. -/
theorem dest_flip : ∀ p i, dest flipAdv p i = dest idAdv p i := by
  decide +kernel

/-- **The move does not depend on the frames.** -/
theorem dest_frame (adv : Sys.Adv) (p : Fin 3 → Fin 1 × Fin 4) (i : Fin 3) :
    dest adv p i = dest idAdv p i := by
  rw [dest_own]
  rcases path4_frames (adv i) with h | h
  · rw [h]; rfl
  · rw [h]; exact dest_flip p i

/-- The **positions after a round**: an active robot goes to its destination, the others stay. -/
noncomputable def nxt (S : Set (Fin 3)) (p : Fin 3 → Fin 1 × Fin 4) : Fin 3 → Fin 1 × Fin 4 :=
  open Classical in fun i => if i ∈ S then dest idAdv p i else p i

/-- **One round of the engine** on the path of four nodes, in positions. -/
theorem step_pos (S : Set (Fin 3)) (adv : Sys.Adv) (c : Configuration Sys (Fin 1)) (i : Fin 3) :
    (step Sys Alg S adv c i).1.1 = nxt S (fun j => (c j).1.1) i := by
  classical
  have hc : (fun j => (c j).1) = fun j => ((c j).1.1, (0 : Fin 1)) :=
    funext fun j => Prod.ext rfl (Subsingleton.elim (α := Fin 1) _ _)
  have hs : (c i).2 = 0 := Subsingleton.elim (α := Fin 1) _ _
  by_cases hi : i ∈ S
  · have h1 := step_active_position Sys Alg S adv c hi
    rw [hc, hs] at h1
    have h2 : nxt S (fun j => (c j).1.1) i = dest idAdv (fun j => (c j).1.1) i := by
      unfold nxt
      exact ite_eq_left hi
    exact h1.trans ((dest_frame adv _ i).trans h2.symm)
  · rw [step_inactive Sys Alg S adv c hi]
    unfold nxt
    exact (ite_eq_right hi).symm

/-- A configuration is its positions. -/
theorem conf_ext {c d : Configuration Sys (Fin 1)} (h : ∀ i, (c i).1.1 = (d i).1.1) : c = d := by
  funext i
  exact Prod.ext (Prod.ext (h i) (Subsingleton.elim (α := Fin 1) _ _)) (Subsingleton.elim (α := Fin 1) _ _)

/-! ## The run from `{0, 1, 3}` -/

/-- The start: robots on the nodes `0`, `1`, `3` of the path. -/
def P0 : Fin 3 → Fin 1 × Fin 4 := ![(0, 0), (0, 1), (0, 3)]
/-- After the robot on `0` joins the robot on `1`. -/
def P1 : Fin 3 → Fin 1 × Fin 4 := ![(0, 1), (0, 1), (0, 3)]
/-- After the lone robot steps towards the tower: the terminal configuration. -/
def P2 : Fin 3 → Fin 1 × Fin 4 := ![(0, 1), (0, 1), (0, 2)]

set_option maxRecDepth 100000 in
theorem dest_P0 : ∀ i, dest idAdv P0 i = P1 i := by decide +kernel
set_option maxRecDepth 100000 in
theorem dest_P1 : ∀ i, dest idAdv P1 i = P2 i := by decide +kernel
set_option maxRecDepth 100000 in
theorem dest_P2 : ∀ i, dest idAdv P2 i = P2 i := by decide +kernel

theorem nxt_P0 (S : Set (Fin 3)) : nxt S P0 = P0 ∨ nxt S P0 = P1 := by
  classical
  by_cases h : (0 : Fin 3) ∈ S
  · right; funext i
    simp only [nxt, dest_P0]
    split_ifs <;> first | rfl | (fin_cases i <;> simp_all [P0, P1])
  · left; funext i
    simp only [nxt, dest_P0]
    split_ifs with hi <;> first | rfl | (fin_cases i <;> simp_all [P0, P1])

theorem nxt_P0_active (S : Set (Fin 3)) (h : (0 : Fin 3) ∈ S) : nxt S P0 = P1 := by
  classical
  funext i
  simp only [nxt, dest_P0]
  split_ifs <;> first | rfl | (fin_cases i <;> simp_all [P0, P1])

theorem nxt_P1 (S : Set (Fin 3)) : nxt S P1 = P1 ∨ nxt S P1 = P2 := by
  classical
  by_cases h : (2 : Fin 3) ∈ S
  · right; funext i
    simp only [nxt, dest_P1]
    split_ifs <;> first | rfl | (fin_cases i <;> simp_all [P1, P2])
  · left; funext i
    simp only [nxt, dest_P1]
    split_ifs with hi <;> first | rfl | (fin_cases i <;> simp_all [P1, P2])

theorem nxt_P1_active (S : Set (Fin 3)) (h : (2 : Fin 3) ∈ S) : nxt S P1 = P2 := by
  classical
  funext i
  simp only [nxt, dest_P1]
  split_ifs <;> first | rfl | (fin_cases i <;> simp_all [P1, P2])

theorem nxt_P2 (S : Set (Fin 3)) : nxt S P2 = P2 := by
  classical
  funext i
  simp only [nxt, dest_P2]
  split_ifs <;> rfl

/-- The instance: the `(1,4)`-grid with the adversary's placement `{0, 1, 3}`. -/
def chainWorld : GridRobotInstance := gridWith 1 4 le_rfl (by norm_num) 3 P0

theorem P0_injective : Function.Injective P0 := by decide

theorem chain_admits : Models.model_grid.admits chainAlgo chainWorld := by
  show Function.Injective (extendStart 3 P0 _ 3)
  rw [extendStart_self]
  exact P0_injective

/-- **The three robots explore the path of four nodes and stop**, from `{0, 1, 3}`, against
every fair schedule and every choice of frames of the generated model. -/
theorem chain_solves : Models.model_grid.Solves chainAlgo chainWorld := by
  intro e h0 henv hsched
  have hnf : NoFaults e := henv.2.2.1
  have hfair : e.sched.Fair := hsched.1
  -- the positions
  let pos : ℕ → Fin 3 → Fin 1 × Fin 4 := fun t i => (e.conf t i).1.1
  have hpos0 : pos 0 = P0 := by
    funext i
    show (e.conf 0 i).1.1 = P0 i
    rw [h0]
    show extendStart 3 P0 _ 3 i = P0 i
    rw [extendStart_self]
  have hstep : ∀ t, pos (t + 1) = nxt (e.sched t) (pos t) := by
    intro t
    funext i
    show (e.conf (t + 1) i).1.1 = _
    rw [hnf t i]
    exact step_pos (e.sched t) (e.adv t) (e.conf t) i
  -- the invariant
  have hinv : ∀ t, pos t = P0 ∨ pos t = P1 ∨ pos t = P2 := by
    intro t
    induction t with
    | zero => exact Or.inl hpos0
    | succ t ih =>
      rw [hstep t]
      rcases ih with h | h | h <;> rw [h]
      · rcases nxt_P0 (e.sched t) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases nxt_P1 (e.sched t) with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inr (nxt_P2 _))
  have hP2 : ∀ t, pos t = P2 → ∀ s ≥ t, pos s = P2 := by
    intro t ht s hs
    induction s, hs using Nat.le_induction with
    | base => exact ht
    | succ s _ ih => rw [hstep s, ih]; exact nxt_P2 _
  have hP12 : ∀ t, pos t ≠ P0 → ∀ s ≥ t, pos s ≠ P0 := by
    intro t ht s hs
    induction s, hs using Nat.le_induction with
    | base => exact ht
    | succ s _ ih =>
      rw [hstep s]
      rcases hinv s with h | h | h
      · exact absurd h ih
      · rw [h]; rcases nxt_P1 (e.sched s) with h' | h' <;> rw [h'] <;> decide
      · rw [h, show nxt (e.sched s) P2 = P2 from nxt_P2 _]; decide
  -- robot `0` is activated at some round `t1`; robot `2` at some round `t2 > t1`
  obtain ⟨t1, -, ht1⟩ := hfair (0 : Fin 3) 0
  have hne1 : pos (t1 + 1) ≠ P0 := by
    rw [hstep t1]
    rcases hinv t1 with h | h | h <;> rw [h]
    · rw [show nxt (e.sched t1) P0 = P1 from nxt_P0_active _ ht1]; decide
    · rcases nxt_P1 (e.sched t1) with h' | h' <;> rw [h'] <;> decide
    · rw [show nxt (e.sched t1) P2 = P2 from nxt_P2 _]; decide
  obtain ⟨t2, ht2le, ht2⟩ := hfair (2 : Fin 3) (t1 + 1)
  have hend : pos (t2 + 1) = P2 := by
    rw [hstep t2]
    rcases hinv t2 with h | h | h
    · exact absurd h (hP12 _ hne1 t2 ht2le)
    · rw [h]; exact nxt_P1_active _ ht2
    · rw [h]; exact nxt_P2 _
  refine ⟨?_, t2 + 1, fun t ht => conf_ext fun i => ?_⟩
  · -- every node is visited
    intro v
    obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := v
    change r < 1 at hr
    change c < 4 at hc
    have hr0 : r = 0 := by omega
    subst hr0
    have hv : ∀ j : Fin 3, (e.conf 0 j).1.1 = P0 j := fun j => congrFun hpos0 j
    have hw : ∀ j : Fin 3, (e.conf (t2 + 1) j).1.1 = P2 j := fun j => congrFun hend j
    interval_cases c
    · exact ⟨0, (0 : Fin 3), hv 0⟩
    · exact ⟨0, (1 : Fin 3), hv 1⟩
    · exact ⟨t2 + 1, (2 : Fin 3), hw 2⟩
    · exact ⟨0, (2 : Fin 3), hv 2⟩
  · have h1 := congrFun (hP2 _ hend t ht) i
    have h2 := congrFun hend i
    exact h1.trans h2.symm

/-! ## The non-degenerate witness of row 22 -/

/-- **The class of row 22 is met by a three-robot algorithm on a grid of four nodes** (`k = 3 <
n = 4`): the generated model with the full view is not degenerate, and its goal is reached by
moves, not by the start.  (`GeneratedGrid.grid_met` is the trivial case `k = n = 1`.) -/
theorem grid_met_three :
    ∃ alg w, Models.model_grid.admits alg w ∧ Models.model_grid.agents alg = 3 ∧
      Models.model_grid.size w = 4 ∧ Models.model_grid.Solves alg w :=
  ⟨chainAlgo, chainWorld, chain_admits, rfl, rfl, chain_solves⟩

/-- `grid_met_three` in the shape of the non-vacuity witness of `QuestionOn`. -/
theorem grid_met_nondegenerate : QuestionOn.Met Models.model_grid (fun _ => True) :=
  ⟨chainAlgo, chainWorld, chain_admits, trivial, chain_solves⟩

end MobilityMatters.Survey.ObliviousExploration.GridFull

#print axioms MobilityMatters.Survey.ObliviousExploration.GridFull.chain_solves
#print axioms MobilityMatters.Survey.ObliviousExploration.GridFull.grid_met_three
#print axioms MobilityMatters.Survey.ObliviousExploration.GridFull.grid_met_nondegenerate
