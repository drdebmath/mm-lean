module

public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Theorems.GridThreeRobotsThreeColours

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# The assembler of the luminous grid variant `grid-fsync-stop` of `exploration-luminous`

The survey's variant "Grids, FSYNC, terminating, no chirality, `φ = 1`" (`grid-fsync-stop`)
on the model of Nagahama, Ooshita and Inoue (IJNC 12(1), 2022, Sections 2.1-2.3), as a `Model`.
This follows the pattern of `Assemble/LuminousRing.lean`.

* **Instances** (`GridWorld`): the `m × n` grids of the survey's range, `m ≥ 2` and `n ≥ 3`,
  and the transposed ones, `m ≥ 3` and `n = 2`.
* **Algorithms** (`GridAlgo`): a team of `robots ≥ 1` robots with a light of `colours ≥ 1`
  colours and no other memory, a rule table on the views, and a designated start on every
  grid (towers allowed).
  * The rule gives a new colour and a move in the frame of the canonical view.
  * The rule reads only the view, so the robots do not know `m` or `n`.
* **The view** (`viewG`, `φ = 1`): the own colour, and the multiset of colours (a count per
  colour) at the robot's node and at each of its four neighbours, or a wall.
* **No chirality**: the robot sees only the canonical view, the least of the eight copies of
  its neighbourhood under the symmetries of the square (`canonG`).
* **Scheduler**: the scheduler picks, for every robot in every round, a frame that realises the
  canonical view (`AdmissibleG`), and the move is read in that frame.  When the view is
  symmetric, the scheduler thus resolves the choice.  This is the paper's "one combination of a
  view and a rule is selected by the scheduler".
* **FSYNC** (`stepG`, `runG`): every robot moves in every round.
* **Goal** (`SolvesGrid`): for every admissible scheduler, the execution from the start visits
  every node and from some round on never changes (terminating exploration).
* **Measures**: the team (`agents`) and the number of colours (`colours`).  Memory and time
  are not measured (`0`); the claim of the variant bounds neither.

`threeAlgo` is the three-robot, three-colour algorithm of
`Theorems/GridThreeRobotsThreeColours.lean`.  `runG_three` shows that its execution in this
model is exactly that file's run `run3`, for every admissible scheduler.  So
`threeAlgo_solves` holds on every instance, and `result_grid_fsync_stop` discharges the
survey's claim [Nagahama2022Grid] (at most 4 robots, at most 3 colours) with 3 robots and 3
colours.  `canonSched_admissible`: every algorithm has an admissible scheduler (the canonical
frames), so `SolvesGrid` is not vacuous.
-/

namespace MobilityMatters.Assemble.LuminousGrid

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours
  (Dir syms nbrPos Move allNodes Config neighbourhood canon perm)
open MobilityMatters.Theorems.GridThreeRobotsStrips (run2 step2 stepAdv2 stepAdv2_eq_step2)
open MobilityMatters.Theorems.GridThreeRobotsThreeColours

/-! ## The model of Nagahama, Ooshita and Inoue -/

/-- The content of a node as a robot sees it at `φ = 1`: a wall (the neighbour does not
exist), or the multiset of the colours on the node, as the list of the numbers of robots of
each colour (`colours` entries). -/
inductive GCell where
  | wall
  | node (counts : List ℕ)
  deriving DecidableEq

/-- The lexicographic order on count lists. -/
def lexLt : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && lexLt as bs)
  | _, _ => false

/-- The order on contents: a wall is larger than any node, nodes are compared by their count
lists (the order of `search/grid2/model.py`). -/
def GCell.lt : GCell → GCell → Bool
  | .wall, _ => false
  | .node _, .wall => true
  | .node a, .node b => lexLt a b

/-- The lexicographic order on neighbourhoods. -/
def nbLtG (a b : Dir → GCell) : Bool :=
  if a 0 != b 0 then (a 0).lt (b 0)
  else if a 1 != b 1 then (a 1).lt (b 1)
  else if a 2 != b 2 then (a 2).lt (b 2)
  else (a 3).lt (b 3)

/-- The permuted neighbourhood. -/
def permG (σ : Dir → Dir) (nb : Dir → GCell) : Dir → GCell := fun i => nb (σ i)

/-- One step of the fold that computes the least permuted copy. -/
def betterG (nb : Dir → GCell) (p : (Dir → GCell) × (Dir → Dir)) (σ : Dir → Dir) :
    (Dir → GCell) × (Dir → Dir) :=
  if nbLtG (permG σ nb) p.1 then (permG σ nb, σ) else p

/-- The least permuted copy, with the symmetry that gives it. -/
def leastOfG (nb : Dir → GCell) : List (Dir → Dir) → (Dir → GCell) × (Dir → Dir)
  | [] => (nb, fun i => i)
  | s :: rest => rest.foldl (betterG nb) (permG s nb, s)

/-- **The canonical view** of a neighbourhood: the least of its copies under the eight
symmetries of the square.  A robot has no chirality, so it sees only this. -/
def canonG (nb : Dir → GCell) : Dir → GCell := (leastOfG nb syms).1

/-- A frame that realises the canonical view (the first one of the fold). -/
def canonFrameG (nb : Dir → GCell) : Dir → Dir := (leastOfG nb syms).2

/-- A view: own colour, the content of its node, the canonical neighbourhood. -/
structure GView (k : ℕ) where
  own : Fin k
  self : GCell
  nb : Dir → GCell

/-- A robot: its node and the colour of its light (its only memory). -/
structure GBot (k : ℕ) where
  pos : ℕ × ℕ
  col : Fin k

/-- A configuration of `r` robots with `k` colours; several robots may share a node. -/
abbrev GConfig (k r : ℕ) := Fin r → GBot k

/-- The number of robots of colour `j` on the node `p`. -/
def countG {k r : ℕ} (c : GConfig k r) (p : ℕ × ℕ) (j : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin r)).filter fun i => (c i).pos = p ∧ (c i).col = j).card

/-- The content of the node `p`. -/
def contentG {k r : ℕ} (c : GConfig k r) (p : ℕ × ℕ) : GCell := .node (List.ofFn (countG c p))

/-- The four neighbours of `p` on the `m × n` grid, in the world frame (north, east, south,
west). -/
def nbhdG {k r : ℕ} (m n : ℕ) (c : GConfig k r) (p : ℕ × ℕ) : Dir → GCell :=
  fun d => match nbrPos m n p d with
    | none => .wall
    | some q => contentG c q

/-- The view of robot `i`. -/
def viewG {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) : GView k :=
  ⟨(c i).col, contentG c (c i).pos, canonG (nbhdG m n c (c i).pos)⟩

/-- **An algorithm** of the model: a team of `robots` robots with a light of `colours`
colours, a **rule table** on the views (a new colour and a move in the frame of the canonical
view), and a designated start on every grid (towers allowed).  The rule reads nothing but the
view, so the light is the only memory and the robots do not know `m` or `n`. -/
structure GridAlgo where
  robots : ℕ
  colours : ℕ
  robots_pos : 0 < robots
  colours_pos : 0 < colours
  rule : GView colours → Fin colours × Move
  start : ∀ m n : ℕ, GConfig colours robots

/-- **One FSYNC round**: every robot looks, computes and moves; the scheduler gives robot `i`
the frame `σ i`, which tells which world direction each place of the canonical view stands
for. -/
def stepG (alg : GridAlgo) (m n : ℕ) (σ : Fin alg.robots → Dir → Dir)
    (c : GConfig alg.colours alg.robots) : GConfig alg.colours alg.robots := fun i =>
  let a := alg.rule (viewG m n c i)
  match a.2 with
  | .stay => ⟨(c i).pos, a.1⟩
  | .step d =>
    match nbrPos m n (c i).pos (σ i d) with
    | some q => ⟨q, a.1⟩
    | none => ⟨(c i).pos, a.1⟩

/-- The FSYNC execution from the designated start, under the scheduler `σ`. -/
def runG (alg : GridAlgo) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) :
    ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => stepG alg m n (σ t) (runG alg m n σ t)

/-- **An admissible scheduler**: in every round, the frame of every robot is one of the eight
symmetries of the square and realises the canonical view of the robot (no chirality: when the
view is symmetric, the scheduler chooses among the frames that realise it). -/
def AdmissibleG (alg : GridAlgo) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) : Prop :=
  ∀ t i, σ t i ∈ syms ∧ ∀ j,
    nbhdG m n (runG alg m n σ t) (runG alg m n σ t i).pos (σ t i j) =
      canonG (nbhdG m n (runG alg m n σ t) (runG alg m n σ t i).pos) j

/-- The nodes visited during the first `T` rounds. -/
def visitedG (alg : GridAlgo) (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) (T : ℕ) :
    Finset (ℕ × ℕ) :=
  (Finset.range (T + 1)).biUnion fun t =>
    (Finset.univ : Finset (Fin alg.robots)).image fun i => (runG alg m n σ t i).pos

/-- The designated start places every robot on a node of the `m × n` grid (the paper's robots
start on nodes). -/
def StartOnGrid (alg : GridAlgo) (m n : ℕ) : Prop :=
  ∀ i, (alg.start m n i).pos.1 < m ∧ (alg.start m n i).pos.2 < n

/-- **The algorithm solves terminating exploration of the `m × n` grid**: its start is on the
grid, and for every admissible scheduler, the execution from the start visits every node and
from some round on never changes. -/
def SolvesGrid (alg : GridAlgo) (m n : ℕ) : Prop :=
  StartOnGrid alg m n ∧ ∀ σ, AdmissibleG alg m n σ →
    ∃ T, (∀ t, T ≤ t → runG alg m n σ t = runG alg m n σ T) ∧
      allNodes m n ⊆ visitedG alg m n σ T

/-! ### Admissible schedulers exist -/

lemma foldlG_inv (nb : Dir → GCell) : ∀ (l : List (Dir → Dir)), (∀ σ ∈ l, σ ∈ syms) →
    ∀ p : (Dir → GCell) × (Dir → Dir), p.2 ∈ syms ∧ permG p.2 nb = p.1 →
      (l.foldl (betterG nb) p).2 ∈ syms ∧ permG (l.foldl (betterG nb) p).2 nb =
        (l.foldl (betterG nb) p).1 := by
  intro l
  induction l with
  | nil => intro _ p hp; exact hp
  | cons σ l ih =>
    intro hs p hp
    apply ih (fun τ hτ => hs τ (List.mem_cons_of_mem _ hτ))
    unfold betterG
    split
    · exact ⟨hs σ List.mem_cons_self, rfl⟩
    · exact hp

lemma canonFrameG_spec (nb : Dir → GCell) :
    canonFrameG nb ∈ syms ∧ ∀ j, nb (canonFrameG nb j) = canonG nb j := by
  have h := foldlG_inv nb (syms.tail) (fun σ hσ => List.mem_of_mem_tail hσ)
    (permG (syms.headD id) nb, syms.headD id) ⟨by simp [syms], rfl⟩
  unfold canonFrameG canonG
  exact ⟨by simpa [leastOfG, syms] using h.1,
    fun j => by simpa [leastOfG, syms, permG] using congrFun h.2 j⟩

/-- The execution under the canonical frames. -/
def crunG (alg : GridAlgo) (m n : ℕ) : ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => stepG alg m n (fun i => canonFrameG (nbhdG m n (crunG alg m n t) (crunG alg m n t i).pos))
      (crunG alg m n t)

/-- The canonical scheduler. -/
def canonSched (alg : GridAlgo) (m n : ℕ) : ℕ → Fin alg.robots → Dir → Dir :=
  fun t i => canonFrameG (nbhdG m n (crunG alg m n t) (crunG alg m n t i).pos)

lemma runG_canon (alg : GridAlgo) (m n : ℕ) :
    ∀ t, runG alg m n (canonSched alg m n) t = crunG alg m n t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepG alg m n (canonSched alg m n t) (runG alg m n (canonSched alg m n) t) = _
    rw [ih]; rfl

/-- **Every algorithm has an admissible scheduler**, so `SolvesGrid` is not vacuous. -/
theorem canonSched_admissible (alg : GridAlgo) (m n : ℕ) :
    AdmissibleG alg m n (canonSched alg m n) := by
  intro t i
  rw [runG_canon]
  exact canonFrameG_spec _

/-! ## The assembler -/

/-- The instances: the grids `m × n` of the survey's range, `m ≥ 2` and `n ≥ 3` (`a ≥ 2`,
`b ≥ 3`), in both orientations. -/
def GridWorld : Type := {mn : ℕ × ℕ // (2 ≤ mn.1 ∧ 3 ≤ mn.2) ∨ (3 ≤ mn.1 ∧ mn.2 = 2)}

/-! ## The three-robot, three-colour algorithm in the model -/

/-- The colours. -/
def toFin : Col3 → Fin 3
  | .W => 0
  | .K => 1
  | .R => 2

def ofFin (j : Fin 3) : Col3 := if j = 0 then .W else if j = 1 then .K else .R

lemma ofFin_toFin (c : Col3) : ofFin (toFin c) = c := by cases c <;> rfl

/-- The contents. -/
def toG : Cell3 → GCell
  | .wall => .wall
  | .node w k r => .node [w, k, r]

def ofG : GCell → Cell3
  | .wall => .wall
  | .node [w, k, r] => .node w k r
  | .node _ => .wall

lemma ofG_toG (c : Cell3) : ofG (toG c) = c := by cases c <;> rfl

lemma toG_inj {a b : Cell3} (h : toG a = toG b) : a = b := by
  rw [← ofG_toG a, h, ofG_toG]

lemma lt_toG (a b : Cell3) : (toG a).lt (toG b) = cellLt3 a b := by
  cases a <;> cases b <;> simp [toG, GCell.lt, lexLt, cellLt3]

lemma bne_toG (a b : Cell3) : (toG a != toG b) = (a != b) := by
  by_cases h : a = b
  · subst h; rw [bne_self_eq_false, bne_self_eq_false]
  · have h' : toG a ≠ toG b := fun e => h (toG_inj e)
    rw [bne_iff_ne.mpr h', bne_iff_ne.mpr h]

/-- A neighbourhood of the three-colour model, in the general model. -/
abbrev Gnb (nb : Dir → Cell3) : Dir → GCell := fun i => toG (nb i)

lemma nbLtG_toG (a b : Dir → Cell3) : nbLtG (Gnb a) (Gnb b) = nbLt3 a b := by
  simp only [nbLtG, nbLt3, bne_toG, lt_toG]

lemma foldlG_toG (nb : Dir → Cell3) : ∀ (l : List (Dir → Dir)) (best : Dir → Cell3)
    (sb : Dir → Dir),
    l.foldl (betterG (Gnb nb)) (Gnb best, sb) =
      (Gnb (l.foldl (better3 nb) (best, sb)).1, (l.foldl (better3 nb) (best, sb)).2) := by
  intro l
  induction l with
  | nil => intro best sb; rfl
  | cons σ l ih =>
    intro best sb
    have h : betterG (Gnb nb) (Gnb best, sb) σ =
        (Gnb (better3 nb (best, sb) σ).1, (better3 nb (best, sb) σ).2) := by
      unfold betterG better3
      rw [show permG σ (Gnb nb) = Gnb (perm3 σ nb) from rfl, nbLtG_toG]
      split <;> rfl
    simp only [List.foldl]
    rw [h]
    exact ih _ _

lemma leastOfG_toG (nb : Dir → Cell3) :
    leastOfG (Gnb nb) syms = (Gnb (leastOf3 nb syms).1, (leastOf3 nb syms).2) := by
  unfold syms
  simp only [leastOfG, leastOf3]
  exact foldlG_toG nb _ _ _

lemma canonG_toG (nb : Dir → Cell3) : canonG (Gnb nb) = Gnb (canon3 nb) := by
  unfold canonG canon3; rw [leastOfG_toG]

/-- The robots and configurations. -/
def botG (b : Bot3) : GBot 3 := ⟨b.pos, toFin b.col⟩

def confG {m n : ℕ} (c : Config3 m n) : GConfig 3 3 := fun i => botG (c i)

lemma countG_conf {m n : ℕ} (c : Config3 m n) (q : ℕ × ℕ) (j : Col3) :
    countG (confG c) q (toFin j) = count3 c q j := by
  unfold countG count3
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [confG, botG]
  cases (c i).col <;> cases j <;> simp [toFin]

lemma contentG_conf {m n : ℕ} (c : Config3 m n) (q : ℕ × ℕ) :
    contentG (confG c) q = toG (contentAt3 c q) := by
  unfold contentG contentAt3
  simp only [List.ofFn_succ, List.ofFn_zero, toG]
  have h0 := countG_conf c q .W
  have h1 := countG_conf c q .K
  have h2 := countG_conf c q .R
  simp only [toFin] at h0 h1 h2
  show GCell.node [countG (confG c) q 0, countG (confG c) q 1, countG (confG c) q 2] = _
  rw [h0, h1, h2]

lemma nbhdG_conf {m n : ℕ} (c : Config3 m n) (p : ℕ × ℕ) :
    nbhdG m n (confG c) p = Gnb (neighbourhood3 c p) := by
  funext d
  show (match nbrPos m n p d with
    | none => GCell.wall
    | some q => contentG (confG c) q) = toG (match nbrPos m n p d with
    | none => Cell3.wall
    | some q => contentAt3 c q)
  cases nbrPos m n p d with
  | none => rfl
  | some q => exact contentG_conf c q

/-- The view of the three-colour model, in the general model, and back. -/
def viewToG (v : View3) : GView 3 := ⟨toFin v.own, toG v.self, Gnb v.nb⟩
def viewOfG (v : GView 3) : View3 := ⟨ofFin v.own, ofG v.self, fun i => ofG (v.nb i)⟩

lemma viewOfG_toG (v : View3) : viewOfG (viewToG v) = v := by
  obtain ⟨o, s, nb⟩ := v
  simp only [viewOfG, viewToG, ofFin_toFin, ofG_toG]

lemma viewG_conf {m n : ℕ} (c : Config3 m n) (i : Fin 3) :
    viewG m n (confG c) i = viewToG (viewOf3 c i) := by
  unfold viewG viewOf3 viewToG
  rw [show (confG c i).pos = (c i).pos from rfl, nbhdG_conf, contentG_conf, canonG_toG]
  rfl

/-- **The three-robot, three-colour algorithm** (`action3`, with the start `startAll`) as an
algorithm of the model. -/
def threeAlgo : GridAlgo where
  robots := 3
  colours := 3
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := ((toFin (action3 (viewOfG v)).1), (action3 (viewOfG v)).2)
  start m n := confG (startAll m n)

/-- **The rounds agree**: a round of the model, with the frames `σ`, is the round of
`stepAdv3` with the same frames. -/
lemma stepG_conf {m n : ℕ} (σ : Fin 3 → Dir → Dir) (c : Config3 m n) :
    stepG threeAlgo m n σ (confG c) = confG (stepAdv3 m n σ c) := by
  funext i
  show (let a := threeAlgo.rule (viewG m n (confG c) i)
    match a.2 with
    | .stay => (⟨(confG c i).pos, a.1⟩ : GBot 3)
    | .step d =>
      match nbrPos m n (confG c i).pos (σ i d) with
      | some q => ⟨q, a.1⟩
      | none => ⟨(confG c i).pos, a.1⟩) = botG (newBot3 m n c i fun d => d.map (σ i))
  erw [viewG_conf]
  simp only [threeAlgo, viewOfG_toG]
  unfold newBot3
  rcases action3 (viewOf3 c i) with ⟨col, mv⟩
  cases mv with
  | stay => rfl
  | step d =>
    simp only [moveBot3, Option.map_some, confG, botG]
    cases nbrPos m n (c i).pos (σ i d) <;> rfl

/-- **One round of the runs of `startAll` does not depend on the frames**, as long as they
realise the canonical views. -/
lemma step_indep (m n t : ℕ) (σ₀ : Fin 3 → Dir → Dir)
    (hσ : ∀ i, σ₀ i ∈ syms ∧ ∀ j,
      perm3 (σ₀ i) (neighbourhood3 (run3 m n (startAll m n) t)
        (run3 m n (startAll m n) t i).pos) j =
      canon3 (neighbourhood3 (run3 m n (startAll m n) t) (run3 m n (startAll m n) t i).pos) j) :
    stepAdv3 m n σ₀ (run3 m n (startAll m n) t) = step3 m n (run3 m n (startAll m n) t) := by
  by_cases h33 : m = 3 ∧ n = 3
  · obtain ⟨rfl, rfl⟩ := h33
    have hs : startAll 3 3 = start33 := by simp [startAll]
    rw [hs] at hσ ⊢
    exact stepAdv3_eq_of_frameIndep _ (frameIndep_33 t) σ₀ hσ
  · obtain ⟨c₀, hc⟩ : ∃ c₀ : Config m n, startAll m n = embC c₀ := by
      unfold startAll
      simp only [h33, ite_false]
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · split
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
    rw [hc] at hσ ⊢
    rw [run3_emb] at hσ ⊢
    rw [stepAdv3_emb, step3_emb]
    congr 1
    apply stepAdv2_eq_step2 _ σ₀ (fun i => (hσ i).1)
    intro i j
    have h := (hσ i).2 j
    rw [show (embC (run2 m n c₀ t) i).pos = (run2 m n c₀ t i).pos from rfl,
      neighbourhood3_emb, canon3_emb] at h
    exact embCell_inj _ _ h

/-- **The executions agree**: under every admissible scheduler of the model, the execution of
`threeAlgo` is the run `run3` of `startAll`, coloured into `Fin 3`. -/
lemma runG_three (m n : ℕ) (σ : ℕ → Fin 3 → Dir → Dir) (hσ : AdmissibleG threeAlgo m n σ) :
    ∀ t, runG threeAlgo m n σ t = confG (run3 m n (startAll m n) t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepG threeAlgo m n (σ t) (runG threeAlgo m n σ t) = confG (step3 m n _)
    rw [ih, stepG_conf, step_indep m n t (σ t)]
    intro i
    obtain ⟨h1, h2⟩ := hσ t i
    refine ⟨h1, fun j => ?_⟩
    have h := h2 j
    rw [ih] at h
    erw [nbhdG_conf, canonG_toG] at h
    exact toG_inj h

/-- The designated starts are on the grid. -/
lemma startAll_onGrid (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) (i : Fin 3) :
    (startAll m n i).pos.1 < m ∧ (startAll m n i).pos.2 < n := by
  unfold startAll
  split_ifs <;> fin_cases i <;>
    simp [start33, embC, embB, MobilityMatters.Theorems.GridThreeRobotsStrips.stripStart,
      MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll.mk3,
      MobilityMatters.Theorems.GridThreeRobotsTwoColours.start, trC, trB, swapP] <;> omega

/-- **The three-robot, three-colour algorithm solves terminating exploration of every grid of
the survey's range.** -/
theorem threeAlgo_solves (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    SolvesGrid threeAlgo m n := by
  refine ⟨fun i => startAll_onGrid m n h i, ?_⟩
  intro σ hσ
  obtain ⟨T, hstop, _, hvis⟩ := explores_terminates_every_grid m n h
  refine ⟨T, fun t ht => ?_, ?_⟩
  · rw [runG_three m n σ hσ, runG_three m n σ hσ, hstop t ht]
  · intro q hq
    have hq3 := hvis hq
    simp only [visited3, Finset.mem_biUnion, Finset.mem_image] at hq3
    obtain ⟨t, ht, i, hi, hpos⟩ := hq3
    simp only [visitedG, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨t, ht, i, hi, ?_⟩
    rw [runG_three m n σ hσ]
    exact hpos

end MobilityMatters.Assemble.LuminousGrid

#print axioms MobilityMatters.Assemble.LuminousGrid.threeAlgo_solves
#print axioms MobilityMatters.Assemble.LuminousGrid.canonSched_admissible
