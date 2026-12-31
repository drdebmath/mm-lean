module

public import MobilityMatters.Theorems.GridThreeRobotsStrips

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Three robots with three colours explore every grid of the survey's range

Linkage (audit task 328): class (a), a proof of a generated row.  The bridge to the generated
model `model_grid_fsync_stop` (`Assemble/LuminousGrid.lean`, `assemble`) is in
`Assemble/LuminousGrid.lean`: `threeAlgo` (this file's `action3`), `runG_three`,
`threeAlgo_solves` and `result_grid_fsync_stop`, restated by
`Survey/ExplorationLuminous/GeneratedGrid.lean` `result_grid_fsync_stop`
(`obligation_Nagahama2022Grid_grid_fsync_stop_0`, record `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#5c0ffddcf6147ffcc32501d250b67a986a8ee772903ce1df3c82e6dca6c5982f`).
Also class (b): its transposition lemmas (`trC`, `run2_tr`, `viewOf_tr`, `explores_tr`) are used
by `GridThreeRobotsTwoColoursEvery.lean`.  Reachable (root import).

One algorithm (`action3`: three robots, three colours `W`, `K`, `R`; FSYNC, `φ = 1`, no
chirality, towers allowed) and a start designated per grid (`startAll`) explore **every** grid
of the survey's range and terminate, for every scheduler (`explores_terminates_every_grid`):
every `m × n` grid with `m ≥ 2`, `n ≥ 3`, and every `m × 2` grid with `m ≥ 3`.

## The algorithm

* A view that shows a red robot takes its action in `table3` (four views; `table3_hasR`).
  They are the views of a `3 × 3` extension found by re-running
  `search/grid3/extend_three_colours.py` with every view *without* red forced to the action of
  the two-colour algorithm.  (The table `search/grid3/table_three_robots_three_colours.json`
  gives one view without red, `(W, w1; empty, w1, empty, wall)`, the action `(W, stay)`
  instead of the two-colour `(K, stay)`.  So its `3 × 3` run is not a run of `action2` on the
  views without red.  The re-run found the start `W(0,0) K(0,1) R(1,0)` and needs no such
  change.)
* A view without red takes the action of the two-colour algorithm `action2` of
  `GridThreeRobotsStrips.lean`: the 37 views of the large grids, the 8 views of the strips,
  and the rule table of the base file.

## The proof

* **Three-colour model** (`Cell3`, `canon3`, `step3`, `run3`, `runAdv3`, `Admissible3`), as
  the base model with the order of `search/grid2/model.py` for `C = 3`.
* **Colour embedding** (`embC`): `canon3_emb`, `canonFrame3_emb`, `action3_emb`,
  `step3_emb`, `run3_emb`.  A two-colour configuration, coloured into three colours, makes
  the round of the two-colour algorithm, because it shows no red robot.  So the two-colour
  theorems transfer, for every scheduler (`transfer`, `admissible_emb`).
* **`3 × 3`** (`start33`, `check33_eq`, by `decide +kernel`): the scheduler has no influence on
  any round (`frameIndep`, checked over all the frames that realise each canonical view), the
  configuration after 11 rounds is a fixed point, and every node is visited
  (`grid33_explores_terminates`).
* **Transposition** (`trC`, `step2_tr`, `run2_tr`, `explores_tr`): the model has no chirality.
  The canonical view does not change under the transposition (`canon_tr_all`, a kernel check
  of all `11⁴` neighbourhoods, about one CPU-minute).  The direction is moved by the reflection
  `refl 3` (by `frames_agree`).  So the grids `3 × n` (`n ≥ 4`) and `2 × n` (`n ≥ 3`) are
  the transposes of the large grids `n × 3` and of the strips `n × 2`.
* `canonical_admissible3`: the canonical scheduler is admissible (not vacuous).
-/

namespace MobilityMatters.Theorems.GridThreeRobotsThreeColours

open MobilityMatters.Theorems.GridThreeRobotsTwoColours
open MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll
open MobilityMatters.Theorems.GridThreeRobotsStrips

/-! ## The three-colour model -/

/-- The three colours: white, black and red (`0`, `1`, `2` of `search/grid2/model.py`). -/
inductive Col3 where
  | W
  | K
  | R
  deriving DecidableEq, Repr

/-- The content of a node: a wall, or the numbers of white, black and red robots on it. -/
inductive Cell3 where
  | wall
  | node (w k r : ℕ)
  deriving DecidableEq, Repr

/-- The order of `search/grid2/model.py` with `C = 3`: a wall (`(99,)`) is larger than any
node, and two nodes are compared by their count tuples, lexicographically. -/
def cellLt3 : Cell3 → Cell3 → Bool
  | .wall, _ => false
  | .node _ _ _, .wall => true
  | .node a b c, .node a' b' c' =>
    decide (a < a') || (decide (a = a') && (decide (b < b') || (decide (b = b') && decide (c < c'))))

/-- The lexicographic order on neighbourhoods (as `nbLt`). -/
def nbLt3 (a b : Dir → Cell3) : Bool :=
  if a 0 != b 0 then cellLt3 (a 0) (b 0)
  else if a 1 != b 1 then cellLt3 (a 1) (b 1)
  else if a 2 != b 2 then cellLt3 (a 2) (b 2)
  else cellLt3 (a 3) (b 3)

/-- Pointwise equality of two neighbourhoods. -/
def nbEq3 (a b : Dir → Cell3) : Bool :=
  a 0 == b 0 && a 1 == b 1 && a 2 == b 2 && a 3 == b 3

/-- The permuted neighbourhood. -/
def perm3 (σ : Dir → Dir) (nb : Dir → Cell3) : Dir → Cell3 := fun i => nb (σ i)

/-- One step of the fold (as `better'`). -/
def better3 (nb : Dir → Cell3) (p : (Dir → Cell3) × (Dir → Dir)) (σ : Dir → Dir) :
    (Dir → Cell3) × (Dir → Dir) :=
  if nbLt3 (perm3 σ nb) p.1 then (perm3 σ nb, σ) else p

/-- The least permuted copy, with its symmetry (as `leastOf`). -/
def leastOf3 (nb : Dir → Cell3) : List (Dir → Dir) → (Dir → Cell3) × (Dir → Dir)
  | [] => (nb, fun i => i)
  | s :: rest => rest.foldl (better3 nb) (perm3 s nb, s)

/-- The canonical view of a neighbourhood. -/
def canon3 (nb : Dir → Cell3) : Dir → Cell3 := (leastOf3 nb syms).1

/-- The frame that realises the canonical view. -/
def canonFrame3 (nb : Dir → Cell3) : Dir → Dir := (leastOf3 nb syms).2

/-- A view: own colour, content of the own node, canonical neighbourhood. -/
structure View3 where
  own : Col3
  self : Cell3
  nb : Dir → Cell3

/-- A robot. -/
structure Bot3 where
  pos : ℕ × ℕ
  col : Col3
  deriving DecidableEq

/-- A configuration. -/
abbrev Config3 (m n : ℕ) := Fin 3 → Bot3

/-- The number of robots of colour `k` on the node `p`. -/
def count3 {m n : ℕ} (c : Config3 m n) (p : ℕ × ℕ) (k : Col3) : ℕ :=
  ((Finset.univ : Finset (Fin 3)).filter fun i => (c i).pos = p ∧ (c i).col = k).card

/-- The content of the node `p`. -/
def contentAt3 {m n : ℕ} (c : Config3 m n) (p : ℕ × ℕ) : Cell3 :=
  .node (count3 c p .W) (count3 c p .K) (count3 c p .R)

/-- The four neighbours of `p`, in the world frame. -/
def neighbourhood3 {m n : ℕ} (c : Config3 m n) (p : ℕ × ℕ) : Dir → Cell3 :=
  fun d => match nbrPos m n p d with
    | none => .wall
    | some q => contentAt3 c q

/-- The view of robot `i`. -/
def viewOf3 {m n : ℕ} (c : Config3 m n) (i : Fin 3) : View3 :=
  { own := (c i).col, self := contentAt3 c (c i).pos,
    nb := canon3 (neighbourhood3 c (c i).pos) }

/-! ### The rule table -/

/-- The key of a view, for the table. -/
def View3.key (v : View3) : Col3 × Cell3 × Cell3 × Cell3 × Cell3 × Cell3 :=
  (v.own, v.self, v.nb 0, v.nb 1, v.nb 2, v.nb 3)

/-- The views of the `3 × 3` extension that use the third colour, found by a re-run of
`search/grid3/extend_three_colours.py` in which every view without the third colour keeps the
action of the two-colour algorithm (`action2`); written
`(own, self, north, east, south, west) ↦ (new colour, move in the canonical frame)`. -/
def table3 : List ((Col3 × Cell3 × Cell3 × Cell3 × Cell3 × Cell3) × (Col3 × Move)) :=
  [ -- (0, (1,0,0), (0,0,1), (0,1,0), X, X) -> (2, 2)
    ((.W, .node 1 0 0, .node 0 0 1, .node 0 1 0, .wall, .wall), (.R, .step 1)),
    -- (2, (0,0,1), (0,0,0), (0,0,0), (1,0,0), X) -> (0, 0)
    ((.R, .node 0 0 1, .node 0 0 0, .node 0 0 0, .node 1 0 0, .wall), (.W, .stay)),
    -- (2, (0,0,1), (0,0,0), (0,0,0), (0,1,0), X) -> (0, 1)
    ((.R, .node 0 0 1, .node 0 0 0, .node 0 0 0, .node 0 1 0, .wall), (.W, .step 0)),
    -- (1, (0,1,0), (0,0,0), (0,0,1), X, X) -> (0, 1)
    ((.K, .node 0 1 0, .node 0 0 0, .node 0 0 1, .wall, .wall), (.W, .step 0))]

/-- Does a content hold a red robot? -/
def Cell3.hasR : Cell3 → Bool
  | .wall => false
  | .node _ _ r => decide (0 < r)

/-- Does a view show a red robot (its own colour, its node or a neighbour)? -/
def keyHasR (k : Col3 × Cell3 × Cell3 × Cell3 × Cell3 × Cell3) : Bool :=
  decide (k.1 = .R) || k.2.1.hasR || k.2.2.1.hasR || k.2.2.2.1.hasR || k.2.2.2.2.1.hasR ||
    k.2.2.2.2.2.hasR

/-- Every view of `table3` shows a red robot. -/
theorem table3_hasR : (table3.all fun e => keyHasR e.1) = true := by decide

/-- The colour of the two-colour model. -/
def embCol : Colour → Col3
  | .W => .W
  | .K => .K

/-- Back to two colours (red, which does not occur there, is sent to white). -/
def projCol : Col3 → Colour
  | .W => .W
  | .K => .K
  | .R => .W

/-- The content of a node of the two-colour model. -/
def embCell (c : Cell) : Cell3 :=
  match c with
  | .wall => .wall
  | c => .node c.key.1 c.key.2 0

/-- Back to two colours. -/
def projCell : Cell3 → Cell
  | .wall => .wall
  | .node w k _ => cellOf w k

/-- Back to the two-colour view. -/
def projView (v : View3) : View :=
  ⟨projCol v.own, projCell v.self, fun i => projCell (v.nb i)⟩

/-- **The algorithm with three colours.**  A view of `table3` (all show a red robot) takes its
action there; a view without a red robot takes the action of the two-colour algorithm
`action2` (the 37 views of the large grids, the 8 views of the strips and the rule table of the
base file); any other view is a no-op. -/
def action3 (v : View3) : Col3 × Move :=
  match table3.find? fun e => e.1 == v.key with
  | some e => e.2
  | none =>
    if keyHasR v.key then (v.own, .stay)
    else (embCol (action2 (projView v)).1, (action2 (projView v)).2)

/-- The new robot after the round. -/
def moveBot3 (m n : ℕ) (b : Bot3) (col : Col3) (d : Option Dir) : Bot3 :=
  match d with
  | none => { pos := b.pos, col := col }
  | some w =>
    match nbrPos m n b.pos w with
    | some q => { pos := q, col := col }
    | none => { pos := b.pos, col := col }

/-- The new robot of robot `i`, the direction of the canonical frame being read by `dirf`. -/
def newBot3 (m n : ℕ) (c : Config3 m n) (i : Fin 3) (dirf : Option Dir → Option Dir) : Bot3 :=
  let a := action3 (viewOf3 c i)
  match a.2 with
  | .stay => moveBot3 m n (c i) a.1 none
  | .step d => moveBot3 m n (c i) a.1 (dirf (some d))

/-- One FSYNC round, in the canonical frames. -/
def step3 (m n : ℕ) (c : Config3 m n) : Config3 m n := fun i =>
  newBot3 m n c i fun d => d.map (canonFrame3 (neighbourhood3 c (c i).pos))

/-- One FSYNC round, the scheduler choosing the frames. -/
def stepAdv3 (m n : ℕ) (σ : Fin 3 → (Dir → Dir)) (c : Config3 m n) : Config3 m n := fun i =>
  newBot3 m n c i fun d => d.map (σ i)

/-- The run. -/
def run3 (m n : ℕ) (c₀ : Config3 m n) : ℕ → Config3 m n
  | 0 => c₀
  | t + 1 => step3 m n (run3 m n c₀ t)

/-- The run with the scheduler's frames. -/
def runAdv3 (m n : ℕ) (σ : ℕ → Fin 3 → (Dir → Dir)) (c₀ : Config3 m n) : ℕ → Config3 m n
  | 0 => c₀
  | t + 1 => stepAdv3 m n (σ t) (runAdv3 m n σ c₀ t)

/-- The nodes visited during the first `T` rounds. -/
def visited3 (m n : ℕ) (c₀ : Config3 m n) (T : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (T + 1)).biUnion fun t =>
    (Finset.univ : Finset (Fin 3)).image fun i => (run3 m n c₀ t i).pos

/-- A scheduler is **admissible** for a run if, in every round, the frame of every robot is a
symmetry of the square that realises the canonical view of the robot. -/
def Admissible3 (m n : ℕ) (c₀ : Config3 m n) (σ : ℕ → Fin 3 → (Dir → Dir)) : Prop :=
  ∀ t i, σ t i ∈ syms ∧
    ∀ j, (perm3 (σ t i) (neighbourhood3 (run3 m n c₀ t) (run3 m n c₀ t i).pos)) j
      = (canon3 (neighbourhood3 (run3 m n c₀ t) (run3 m n c₀ t i).pos)) j

/-- The fold keeps a symmetry that gives the copy it keeps. -/
lemma foldl3_inv (nb : Dir → Cell3) : ∀ (l : List (Dir → Dir)), (∀ σ ∈ l, σ ∈ syms) →
    ∀ p : (Dir → Cell3) × (Dir → Dir), p.2 ∈ syms ∧ perm3 p.2 nb = p.1 →
      (l.foldl (better3 nb) p).2 ∈ syms ∧ perm3 (l.foldl (better3 nb) p).2 nb =
        (l.foldl (better3 nb) p).1 := by
  intro l
  induction l with
  | nil => intro _ p hp; exact hp
  | cons σ l ih =>
    intro hs p hp
    apply ih (fun τ hτ => hs τ (List.mem_cons_of_mem _ hτ))
    unfold better3
    split
    · exact ⟨hs σ List.mem_cons_self, rfl⟩
    · exact hp

/-- The canonical frame is a symmetry of the square and realises the canonical view. -/
lemma canonFrame3_spec (nb : Dir → Cell3) :
    canonFrame3 nb ∈ syms ∧ ∀ j, perm3 (canonFrame3 nb) nb j = canon3 nb j := by
  have h := foldl3_inv nb (syms.tail) (fun σ hσ => List.mem_of_mem_tail hσ)
    (perm3 (syms.headD id) nb, syms.headD id) ⟨by simp [syms], rfl⟩
  unfold canonFrame3 canon3
  exact ⟨by simpa [leastOf3, syms] using h.1,
    fun j => by simpa [leastOf3, syms] using congrFun h.2 j⟩

/-- The **canonical scheduler** (the frames of the simulation) is admissible, so the
statements "for every admissible scheduler" below are not vacuous. -/
theorem canonical_admissible3 (m n : ℕ) (c₀ : Config3 m n) :
    Admissible3 m n c₀ fun t i =>
      canonFrame3 (neighbourhood3 (run3 m n c₀ t) (run3 m n c₀ t i).pos) :=
  fun t i => canonFrame3_spec _

/-! ## The `3 × 3` grid -/

/-- The start on `3 × 3`: `W` at `(0,0)`, `K` at `(0,1)`, `R` at `(1,0)`. -/
def start33 : Config3 3 3 := fun i =>
  match i with
  | 0 => ⟨(0, 0), .W⟩
  | 1 => ⟨(0, 1), .K⟩
  | 2 => ⟨(1, 0), .R⟩

/-- **The scheduler has no influence on this round**: for every robot and every symmetry that
realises its canonical view, the round gives the same robot. -/
def frameIndep {m n : ℕ} (c : Config3 m n) : Bool :=
  (List.finRange 3).all fun i => syms.all fun g =>
    !(nbEq3 (perm3 g (neighbourhood3 c (c i).pos)) (canon3 (neighbourhood3 c (c i).pos))) ||
      decide (newBot3 m n c i (fun d => d.map g) = step3 m n c i)

lemma stepAdv3_eq_of_frameIndep {m n : ℕ} (c : Config3 m n) (h : frameIndep c = true)
    (σ : Fin 3 → (Dir → Dir)) (hσ : ∀ i, σ i ∈ syms ∧
      ∀ j, (perm3 (σ i) (neighbourhood3 c (c i).pos)) j = (canon3 (neighbourhood3 c (c i).pos)) j) :
    stepAdv3 m n σ c = step3 m n c := by
  funext i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hg := List.all_eq_true.mp hi (σ i) (hσ i).1
  have heq : nbEq3 (perm3 (σ i) (neighbourhood3 c (c i).pos))
      (canon3 (neighbourhood3 c (c i).pos)) = true := by
    simp only [nbEq3, (hσ i).2, beq_self_eq_true, Bool.and_self]
  rw [heq] at hg
  show newBot3 m n c i (fun d => d.map (σ i)) = step3 m n c i
  simpa using hg

/-- The machine check of `3 × 3`: the scheduler has no influence on the first 12 rounds, the
configuration after 11 rounds is a fixed point, and every node is visited by then. -/
def check33 : Bool :=
  (List.range 12).all (fun t => frameIndep (run3 3 3 start33 t)) &&
    decide (step3 3 3 (run3 3 3 start33 11) = run3 3 3 start33 11) &&
    decide (allNodes 3 3 ⊆ visited3 3 3 start33 11)

theorem check33_eq : check33 = true := by decide +kernel


lemma run3_33_fix : ∀ t, 11 ≤ t → run3 3 3 start33 t = run3 3 3 start33 11 := by
  have hfix : step3 3 3 (run3 3 3 start33 11) = run3 3 3 start33 11 := by
    have h := check33_eq
    simp only [check33, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => show step3 3 3 (run3 3 3 start33 t) = _; rw [ih, hfix]

lemma frameIndep_33 : ∀ t, frameIndep (run3 3 3 start33 t) = true := by
  have h := check33_eq
  simp only [check33, Bool.and_eq_true, decide_eq_true_eq] at h
  have hall := List.all_eq_true.mp h.1.1
  intro t
  rcases (show t < 12 ∨ 11 ≤ t by omega) with ht | ht
  · exact hall t (List.mem_range.mpr ht)
  · rw [run3_33_fix t ht]; exact hall 11 (List.mem_range.mpr (by omega))

/-- **For every admissible scheduler, the run with the scheduler's frames is the run.** -/
theorem runAdv3_eq_run3_of_frameIndep {m n : ℕ} (c₀ : Config3 m n)
    (hfi : ∀ t, frameIndep (run3 m n c₀ t) = true) (σ : ℕ → Fin 3 → (Dir → Dir))
    (hσ : Admissible3 m n c₀ σ) : ∀ t, runAdv3 m n σ c₀ t = run3 m n c₀ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepAdv3 m n (σ t) (runAdv3 m n σ c₀ t) = step3 m n (run3 m n c₀ t)
    rw [ih]
    exact stepAdv3_eq_of_frameIndep _ (hfi t) (σ t) (hσ t)

/-- **The `3 × 3` grid**, for every scheduler: every node is visited and from round 11 on the
robots never move again. -/
theorem grid33_explores_terminates (σ : ℕ → Fin 3 → (Dir → Dir))
    (hσ : Admissible3 3 3 start33 σ) :
    (∀ t, 11 ≤ t → runAdv3 3 3 σ start33 t = run3 3 3 start33 11) ∧
      allNodes 3 3 ⊆ visited3 3 3 start33 11 := by
  have h := check33_eq
  simp only [check33, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun t ht => ?_, h.2⟩
  rw [runAdv3_eq_run3_of_frameIndep start33 frameIndep_33 σ hσ t, run3_33_fix t ht]

/-! ## The two-colour runs are runs of the three-colour algorithm -/

/-- The neighbourhood of the two-colour model, in three colours. -/
abbrev E (nb : Dir → Cell) : Dir → Cell3 := fun i => embCell (nb i)

/-- The robot of the two-colour model, in three colours. -/
def embB (b : Bot) : Bot3 := ⟨b.pos, embCol b.col⟩

/-- The configuration of the two-colour model, in three colours. -/
def embC {m n : ℕ} (c : Config m n) : Config3 m n := fun i => embB (c i)

/-- The view of the two-colour model, in three colours. -/
def embView (v : View) : View3 := ⟨embCol v.own, embCell v.self, E v.nb⟩

lemma cellLt3_emb : ∀ a b : Cell, cellLt3 (embCell a) (embCell b) = cellLt a b := by decide
lemma embCell_bne : ∀ a b : Cell, (embCell a != embCell b) = (a != b) := by decide
lemma embCell_inj : ∀ a b : Cell, embCell a = embCell b → a = b := by decide
lemma projCell_emb : ∀ a : Cell, projCell (embCell a) = a := by decide
lemma embCell_hasR : ∀ a : Cell, (embCell a).hasR = false := by decide
lemma projCol_emb : ∀ a : Colour, projCol (embCol a) = a := by decide
lemma embCol_ne_R : ∀ a : Colour, decide (embCol a = .R) = false := by decide

lemma ofCounts_emb (w k : ℕ) (h : w + k ≤ 3) : embCell (Cell.ofCounts w k h) = .node w k 0 := by
  have key : ∀ w < 4, ∀ k < 4, w + k ≤ 3 → embCell (cellOf w k) = .node w k 0 := by decide
  exact key w (by omega) k (by omega) h

lemma nbLt3_emb (a b : Dir → Cell) : nbLt3 (E a) (E b) = nbLt a b := by
  simp only [nbLt3, nbLt, embCell_bne, cellLt3_emb]

lemma foldl_emb (nb : Dir → Cell) : ∀ (l : List (Dir → Dir)) (best : Dir → Cell) (sb : Dir → Dir),
    l.foldl (better3 (E nb)) (E best, sb) =
      (E (l.foldl (better' nb) (best, sb)).1, (l.foldl (better' nb) (best, sb)).2) := by
  intro l
  induction l with
  | nil => intro best sb; rfl
  | cons σ l ih =>
    intro best sb
    have h : better3 (E nb) (E best, sb) σ =
        (E (better' nb (best, sb) σ).1, (better' nb (best, sb) σ).2) := by
      unfold better3 better' better
      rw [show perm3 σ (E nb) = E (perm σ nb) from rfl, nbLt3_emb]
      split <;> rfl
    simp only [List.foldl]
    rw [h]
    exact ih _ _

lemma leastOf3_emb (nb : Dir → Cell) :
    leastOf3 (E nb) syms = (E (leastOf nb syms).1, (leastOf nb syms).2) := by
  unfold syms
  simp only [leastOf3, leastOf]
  exact foldl_emb nb _ _ _

lemma canon3_emb (nb : Dir → Cell) : canon3 (E nb) = E (canon nb) := by
  unfold canon3 canon; rw [leastOf3_emb]

lemma canonFrame3_emb (nb : Dir → Cell) : canonFrame3 (E nb) = canonFrame nb := by
  unfold canonFrame3 canonFrame; rw [leastOf3_emb]

lemma count3_emb {m n : ℕ} (c : Config m n) (q : ℕ × ℕ) :
    count3 (embC c) q .W = (whites c q).card ∧ count3 (embC c) q .K = (blacks c q).card ∧
      count3 (embC c) q .R = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold count3 whites
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [embC, embB]
    cases (c i).col <;> simp [embCol]
  · unfold count3 blacks
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [embC, embB]
    cases (c i).col <;> simp [embCol]
  · unfold count3
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp only [embC, embB]
    cases (c i).col <;> simp [embCol]

lemma contentAt3_emb {m n : ℕ} (c : Config m n) (q : ℕ × ℕ) :
    contentAt3 (embC c) q = embCell (contentAt c q) := by
  obtain ⟨h1, h2, h3⟩ := count3_emb c q
  unfold contentAt3 contentAt
  rw [h1, h2, h3, ofCounts_emb]

lemma neighbourhood3_emb {m n : ℕ} (c : Config m n) (p : ℕ × ℕ) :
    neighbourhood3 (embC c) p = E (neighbourhood c p) := by
  funext d
  show (match nbrPos m n p d with
    | none => Cell3.wall
    | some q => contentAt3 (embC c) q) = embCell (match nbrPos m n p d with
    | none => Cell.wall
    | some q => contentAt c q)
  cases nbrPos m n p d with
  | none => rfl
  | some q => exact contentAt3_emb c q

lemma viewOf3_emb {m n : ℕ} (c : Config m n) (i : Fin 3) :
    viewOf3 (embC c) i = embView (viewOf c i) := by
  unfold viewOf3 viewOf embView
  rw [show (embC c i).pos = (c i).pos from rfl, neighbourhood3_emb, contentAt3_emb, canon3_emb]
  rfl

lemma action3_emb (v : View) : action3 (embView v) = (embCol (action2 v).1, (action2 v).2) := by
  have hR : keyHasR (embView v).key = false := by
    have := embCol_ne_R v.own
    simp only [keyHasR, View3.key, embView, embCell_hasR, Bool.or_false]
    exact this
  have hnone : table3.find? (fun e => e.1 == (embView v).key) = none := by
    rw [List.find?_eq_none]
    intro e he hbeq
    have heq : e.1 = (embView v).key := beq_iff_eq.mp hbeq
    have h1 := List.all_eq_true.mp table3_hasR e he
    rw [heq, hR] at h1
    exact Bool.false_ne_true h1
  have hproj : projView (embView v) = v := by
    obtain ⟨own, self, nb⟩ := v
    simp only [projView, embView, projCol_emb, projCell_emb]
  unfold action3
  rw [hnone]
  simp only [hR, hproj, Bool.false_eq_true, ite_false]

lemma newBot3_emb {m n : ℕ} (c : Config m n) (i : Fin 3) (dirf : Option Dir → Option Dir) :
    newBot3 m n (embC c) i dirf = embB (newBot2 m n c i dirf) := by
  unfold newBot3 newBot2
  rw [viewOf3_emb, action3_emb]
  generalize action2 (viewOf c i) = a
  obtain ⟨col, mv⟩ := a
  cases mv with
  | stay => rfl
  | step d =>
    simp only [moveBot3, moveBot, embC, embB]
    cases dirf (some d) with
    | none => rfl
    | some w =>
      simp only
      cases nbrPos m n (c i).pos w <;> rfl

lemma step3_emb {m n : ℕ} (c : Config m n) : step3 m n (embC c) = embC (step2 m n c) := by
  funext i
  unfold step3 step2
  rw [show (embC c i).pos = (c i).pos from rfl, neighbourhood3_emb, canonFrame3_emb]
  exact newBot3_emb c i _

lemma stepAdv3_emb {m n : ℕ} (σ : Fin 3 → (Dir → Dir)) (c : Config m n) :
    stepAdv3 m n σ (embC c) = embC (stepAdv2 m n σ c) := by
  funext i
  exact newBot3_emb c i _

lemma run3_emb {m n : ℕ} (c₀ : Config m n) :
    ∀ t, run3 m n (embC c₀) t = embC (run2 m n c₀ t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => show step3 m n (run3 m n (embC c₀) t) = _; rw [ih, step3_emb]; rfl

lemma runAdv3_emb {m n : ℕ} (σ : ℕ → Fin 3 → (Dir → Dir)) (c₀ : Config m n) :
    ∀ t, runAdv3 m n σ (embC c₀) t = embC (runAdv2 m n σ c₀ t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => show stepAdv3 m n (σ t) (runAdv3 m n σ (embC c₀) t) = _; rw [ih, stepAdv3_emb]; rfl

lemma visited3_emb {m n : ℕ} (c₀ : Config m n) (T : ℕ) :
    visited3 m n (embC c₀) T = visited2 m n c₀ T := by
  unfold visited3 visited2
  simp only [run3_emb]
  rfl

/-- An admissible scheduler of the three-colour run of a two-colour start is admissible for the
two-colour run. -/
lemma admissible_emb {m n : ℕ} (c₀ : Config m n) (σ : ℕ → Fin 3 → (Dir → Dir))
    (hσ : Admissible3 m n (embC c₀) σ) :
    ∀ t i, σ t i ∈ syms ∧
      ∀ j, (perm (σ t i) (neighbourhood (run2 m n c₀ t) (run2 m n c₀ t i).pos)) j
        = (canon (neighbourhood (run2 m n c₀ t) (run2 m n c₀ t i).pos)) j := by
  intro t i
  obtain ⟨h1, h2⟩ := hσ t i
  refine ⟨h1, fun j => ?_⟩
  have h := h2 j
  rw [run3_emb, show (embC (run2 m n c₀ t) i).pos = (run2 m n c₀ t i).pos from rfl,
    neighbourhood3_emb, canon3_emb] at h
  exact embCell_inj _ _ h

/-- **The transfer.**  If the two-colour run from `c₀` stops for ever in `F` from round `T` on
and has visited every node by then, the three-colour run from `c₀` (colour-mapped) does the
same, for every admissible scheduler. -/
theorem transfer {m n : ℕ} (c₀ F : Config m n) (T : ℕ)
    (hstop : ∀ t, T ≤ t → run2 m n c₀ t = F) (hvis : allNodes m n ⊆ visited2 m n c₀ T)
    (σ : ℕ → Fin 3 → (Dir → Dir)) (hσ : Admissible3 m n (embC c₀) σ) :
    (∀ t, T ≤ t → runAdv3 m n σ (embC c₀) t = embC F) ∧
      allNodes m n ⊆ visited3 m n (embC c₀) T := by
  refine ⟨fun t ht => ?_, by rw [visited3_emb]; exact hvis⟩
  rw [runAdv3_emb, runAdv2_eq_run2 m n σ c₀ (admissible_emb c₀ σ hσ), hstop t ht]

/-! ## Transposition

The model has no chirality, so the run from the transposed start on the transposed grid is the
transposed run.  The transposition maps north to west and east to south: it is the reflection
`refl 3` of the square. -/

/-- The transposed node. -/
def swapP (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1)

/-- The transposed robot. -/
def trB (b : Bot) : Bot := ⟨swapP b.pos, b.col⟩

/-- The transposed configuration. -/
def trC {m n : ℕ} (c : Config m n) : Config n m := fun i => trB (c i)

/-- The eleven contents of a node. -/
def cellsL : List Cell := [.wall, .empty, .w1, .k1, .w2, .k2, .wk, .w3, .k3, .w2k, .wk2]

lemma mem_cellsL : ∀ c : Cell, c ∈ cellsL := by decide

/-- **The canonical view does not see the transposition** (all `11⁴` neighbourhoods). -/
theorem canon_tr_all : (cellsL.all fun a => cellsL.all fun b => cellsL.all fun c =>
    cellsL.all fun d =>
      nbEq (canon (perm (refl 3) (nb4 a b c d))) (canon (nb4 a b c d))) = true := by
  set_option maxRecDepth 100000 in decide +kernel

lemma nbEq_eq {a b : Dir → Cell} (h : nbEq a b = true) : a = b := by
  simp only [nbEq, Bool.and_eq_true, beq_iff_eq] at h
  funext i
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

lemma nb4_eta (nb : Dir → Cell) : nb = nb4 (nb 0) (nb 1) (nb 2) (nb 3) := by
  funext d; fin_cases d <;> rfl

lemma canon_tr (nb : Dir → Cell) : canon (perm (refl 3) nb) = canon nb := by
  rw [nb4_eta nb]
  apply nbEq_eq
  have h0 := List.all_eq_true.mp canon_tr_all (nb 0) (mem_cellsL _)
  have h1 := List.all_eq_true.mp h0 (nb 1) (mem_cellsL _)
  have h2 := List.all_eq_true.mp h1 (nb 2) (mem_cellsL _)
  exact List.all_eq_true.mp h2 (nb 3) (mem_cellsL _)

lemma refl3_refl3 : ∀ d : Dir, refl 3 (refl 3 d) = d := by decide

lemma syms_refl3 : ∀ σ ∈ syms, (fun j => refl 3 (σ j)) ∈ syms := by decide +kernel

lemma nbrPos_tr (m n : ℕ) (p : ℕ × ℕ) (d : Dir) :
    nbrPos n m (swapP p) d = (nbrPos m n p (refl 3 d)).map swapP := by
  obtain ⟨a, b⟩ := p
  fin_cases d
  · show nbrPos n m (b, a) 0 = (nbrPos m n (a, b) 3).map swapP
    unfold nbrPos
    by_cases hb : b = 0
    · simp [hb]
    · by_cases h1 : a < m <;> by_cases h2 : b - 1 < n <;> simp [hb, h1, h2, swapP]
  · show nbrPos n m (b, a) 1 = (nbrPos m n (a, b) 2).map swapP
    unfold nbrPos
    simp [swapP]
    split_ifs <;> simp_all
  · show nbrPos n m (b, a) 2 = (nbrPos m n (a, b) 1).map swapP
    unfold nbrPos
    simp [swapP]
    split_ifs <;> simp_all
  · show nbrPos n m (b, a) 3 = (nbrPos m n (a, b) 0).map swapP
    unfold nbrPos
    by_cases ha : a = 0
    · simp [ha]
    · by_cases h1 : a - 1 < m <;> by_cases h2 : b < n <;> simp [ha, h1, h2, swapP]

lemma swapP_inj {p q : ℕ × ℕ} : swapP p = swapP q ↔ p = q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp [swapP, and_comm]

lemma contentAt_tr {m n : ℕ} (c : Config m n) (q : ℕ × ℕ) :
    contentAt (trC c) (swapP q) = contentAt c q := by
  have hw : whites (trC c) (swapP q) = whites c q := by
    ext i; simp [whites, trC, trB, swapP_inj]
  have hb : blacks (trC c) (swapP q) = blacks c q := by
    ext i; simp [blacks, trC, trB, swapP_inj]
  show cellOf _ _ = cellOf _ _
  rw [hw, hb]

lemma neighbourhood_tr {m n : ℕ} (c : Config m n) (p : ℕ × ℕ) :
    neighbourhood (trC c) (swapP p) = perm (refl 3) (neighbourhood c p) := by
  funext d
  show (match nbrPos n m (swapP p) d with
    | none => Cell.wall
    | some q => contentAt (trC c) q) = (match nbrPos m n p (refl 3 d) with
    | none => Cell.wall
    | some q => contentAt c q)
  rw [nbrPos_tr]
  cases nbrPos m n p (refl 3 d) with
  | none => rfl
  | some q => exact contentAt_tr c q

lemma viewOf_tr {m n : ℕ} (c : Config m n) (i : Fin 3) : viewOf (trC c) i = viewOf c i := by
  show View.mk (c i).col (contentAt (trC c) (swapP (c i).pos))
      (canon (neighbourhood (trC c) (swapP (c i).pos))) =
    View.mk (c i).col (contentAt c (c i).pos) (canon (neighbourhood c (c i).pos))
  rw [neighbourhood_tr, canon_tr, contentAt_tr]

/-- The direction of an action of the extended algorithm comes with its certificate. -/
lemma action2_step (v : View) (col : Colour) (d : Dir) (ha : action2 v = (col, .step d)) :
    ∃ ch, DirChoice.Valid v ch ∧ ch.dirIn v = some d := by
  cases hc : choice2 v with
  | none => simp [hc, action2] at ha
  | some p =>
    obtain ⟨col', ch⟩ := p
    have h2 : action2 v = (col', match ch.dirIn v with
        | none => Move.stay | some d' => Move.step d') := by
      unfold action2; rw [hc]; rfl
    rw [ha] at h2
    have h3 := (congrArg Prod.snd h2).symm
    refine ⟨ch, choice2_valid v col' ch hc, ?_⟩
    cases hdir : ch.dirIn v with
    | none => simp [hdir] at h3
    | some d' =>
      simp only [hdir, Move.step.injEq] at h3
      exact congrArg some h3

lemma moveBot_tr (m n : ℕ) (b : Bot) (col : Colour) (w : Dir) :
    moveBot n m (trB b) col (some (refl 3 w)) = trB (moveBot m n b col (some w)) := by
  simp only [moveBot, trB]
  rw [nbrPos_tr, refl3_refl3]
  cases nbrPos m n b.pos w <;> rfl

lemma step2_tr {m n : ℕ} (c : Config m n) : step2 n m (trC c) = trC (step2 m n c) := by
  funext i
  show newBot2 n m (trC c) i _ = trB (newBot2 m n c i _)
  unfold newBot2
  rw [viewOf_tr]
  rcases ha : action2 (viewOf c i) with ⟨col, mv⟩
  cases mv with
  | stay => simp only [moveBot, trC, trB]
  | step d =>
    obtain ⟨ch, hvalid, hd⟩ := action2_step (viewOf c i) col d ha
    -- the frame of the transposed robot
    have hpos : (trC c i).pos = swapP (c i).pos := rfl
    have hframe : canonFrame (neighbourhood (trC c) (trC c i).pos) d =
        refl 3 (canonFrame (neighbourhood c (c i).pos) d) := by
      rw [hpos, neighbourhood_tr]
      have hv : (viewOf (trC c) i).nb = canon (perm (refl 3) (neighbourhood c (c i).pos)) := by
        show canon (neighbourhood (trC c) (trC c i).pos) = _
        rw [hpos, neighbourhood_tr]
      have hvalid' : DirChoice.Valid (viewOf (trC c) i) ch := by rw [viewOf_tr]; exact hvalid
      have hd' : ch.dirIn (viewOf (trC c) i) = some d := by rw [viewOf_tr]; exact hd
      have := frames_agree (perm (refl 3) (neighbourhood c (c i).pos)) (viewOf (trC c) i) hv col
        ch hvalid' (fun j => refl 3 (canonFrame (neighbourhood c (c i).pos) j))
        (syms_refl3 _ (canonFrame_spec _).1)
        (by
          intro j
          rw [canon_tr]
          show neighbourhood c (c i).pos (refl 3 (refl 3 (canonFrame _ j))) = _
          rw [refl3_refl3]
          exact canonFrame_frame (neighbourhood c (c i).pos) j) d hd'
      exact this.symm
    show moveBot n m (trC c i) col (Option.map _ (some d)) = trB (moveBot m n (c i) col _)
    simp only [Option.map_some]
    rw [hframe]
    exact moveBot_tr m n (c i) col _

lemma run2_tr {m n : ℕ} (c₀ : Config m n) : ∀ t, run2 n m (trC c₀) t = trC (run2 m n c₀ t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => show step2 n m (run2 n m (trC c₀) t) = _; rw [ih, step2_tr]; rfl

lemma mem_visited2_iff {m n : ℕ} (c₀ : Config m n) (T : ℕ) (q : ℕ × ℕ) :
    q ∈ visited2 m n c₀ T ↔ ∃ t ≤ T, ∃ i, (run2 m n c₀ t i).pos = q := by
  simp only [visited2, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨t, ht, i, hi⟩; exact ⟨t, by omega, i, hi⟩
  · rintro ⟨t, ht, i, hi⟩; exact ⟨t, by omega, i, hi⟩

/-- **Transposition.**  A two-colour run that stops for ever and visits every node gives the
same on the transposed grid, from the transposed start. -/
theorem explores_tr {m n : ℕ} (c₀ F : Config m n) (T : ℕ)
    (hstop : ∀ t, T ≤ t → run2 m n c₀ t = F) (hvis : allNodes m n ⊆ visited2 m n c₀ T) :
    (∀ t, T ≤ t → run2 n m (trC c₀) t = trC F) ∧ allNodes n m ⊆ visited2 n m (trC c₀) T := by
  refine ⟨fun t ht => by rw [run2_tr, hstop t ht], ?_⟩
  intro q hq
  obtain ⟨a, b⟩ := q
  have hq' : a ∈ Finset.range n ∧ b ∈ Finset.range m := Finset.mem_product.mp hq
  have hba : (b, a) ∈ allNodes m n :=
    Finset.mem_product.mpr ⟨hq'.2, hq'.1⟩
  obtain ⟨t, ht, i, hi⟩ := (mem_visited2_iff c₀ T _).mp (hvis hba)
  refine (mem_visited2_iff (trC c₀) T _).mpr ⟨t, ht, i, ?_⟩
  rw [run2_tr]
  show swapP (run2 m n c₀ t i).pos = (a, b)
  rw [hi]; rfl

/-! ## Every grid -/

/-- What the algorithm achieves from a start `c₀` on the `m × n` grid: from some round `T` on
the configuration never changes (for the canonical scheduler and for every admissible
scheduler alike), and every node has been visited by round `T`. -/
def ExploresTerminates (m n : ℕ) (c₀ : Config3 m n) : Prop :=
  ∃ T, (∀ t, T ≤ t → run3 m n c₀ t = run3 m n c₀ T) ∧
    (∀ σ, Admissible3 m n c₀ σ → ∀ t, T ≤ t → runAdv3 m n σ c₀ t = run3 m n c₀ T) ∧
    allNodes m n ⊆ visited3 m n c₀ T

lemma explores_of_two {m n : ℕ} (c₀ F : Config m n) (T : ℕ)
    (hstop : ∀ t, T ≤ t → run2 m n c₀ t = F) (hvis : allNodes m n ⊆ visited2 m n c₀ T) :
    ExploresTerminates m n (embC c₀) := by
  have hrun : ∀ t, T ≤ t → run3 m n (embC c₀) t = embC F := fun t ht => by
    rw [run3_emb, hstop t ht]
  refine ⟨T, fun t ht => by rw [hrun t ht, hrun T (le_refl _)], fun σ hσ t ht => ?_,
    by rw [visited3_emb]; exact hvis⟩
  rw [(transfer c₀ F T hstop hvis σ hσ).1 t ht, hrun T (le_refl _)]

/-- The designated start of the `m × n` grid: the `3 × 3` start; the strip start on the strips
`m × 2`; the start of the large grids when `m ≥ 4`; and the transposed ones on the grids with
three or two rows. -/
def startAll (m n : ℕ) : Config3 m n :=
  if m = 3 ∧ n = 3 then start33
  else if n = 2 then embC (stripStart m n)
  else if 4 ≤ m then embC (start m n)
  else if m = 3 then embC (trC (start n m))
  else embC (trC (stripStart n m))

/-- **Three robots with three colours explore every grid of the survey's range and terminate,
for every scheduler.**  On every `m × n` grid with `m ≥ 2` and `n ≥ 3`, and on every `m × 2`
grid with `m ≥ 3`, the algorithm `action3`, started from `startAll m n`, visits every node, and
from some round on the robots never move again, whatever frames an admissible scheduler picks. -/
theorem explores_terminates_every_grid (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    ExploresTerminates m n (startAll m n) := by
  by_cases h33 : m = 3 ∧ n = 3
  · obtain ⟨rfl, rfl⟩ := h33
    have hs : startAll 3 3 = start33 := by simp [startAll]
    rw [hs]
    have h := check33_eq
    simp only [check33, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨11, run3_33_fix, fun σ hσ t ht => (grid33_explores_terminates σ hσ).1 t ht, h.2⟩
  by_cases h2 : n = 2
  · subst h2
    have hs : startAll m 2 = embC (stripStart m 2) := by simp [startAll]
    rw [hs]
    obtain ⟨T, hstop, hvis⟩ := strip_explores_terminates m (by omega)
    exact explores_of_two _ _ T hstop hvis
  by_cases h4 : 4 ≤ m
  · have hs : startAll m n = embC (start m n) := by simp [startAll, h33, h2, h4]
    rw [hs]
    obtain ⟨T, hstop, hvis⟩ := grid_explores_terminates m n h4 (by omega)
    exact explores_of_two _ _ T hstop hvis
  by_cases h3 : m = 3
  · subst h3
    have hn3 : n ≠ 3 := fun h => h33 ⟨rfl, h⟩
    have hs : startAll 3 n = embC (trC (start n 3)) := by simp [startAll, hn3, h2]
    rw [hs]
    obtain ⟨T, hstop, hvis⟩ := grid_explores_terminates n 3 (by omega) (le_refl _)
    obtain ⟨hstop', hvis'⟩ := explores_tr _ _ T hstop hvis
    exact explores_of_two _ _ T hstop' hvis'
  · obtain rfl : m = 2 := by omega
    have hs : startAll 2 n = embC (trC (stripStart n 2)) := by simp [startAll, h2]
    rw [hs]
    obtain ⟨T, hstop, hvis⟩ := strip_explores_terminates n (by omega)
    obtain ⟨hstop', hvis'⟩ := explores_tr _ _ T hstop hvis
    exact explores_of_two _ _ T hstop' hvis'

end MobilityMatters.Theorems.GridThreeRobotsThreeColours

#print axioms MobilityMatters.Theorems.GridThreeRobotsThreeColours.explores_terminates_every_grid
#print axioms MobilityMatters.Theorems.GridThreeRobotsThreeColours.grid33_explores_terminates
#print axioms MobilityMatters.Theorems.GridThreeRobotsThreeColours.canonical_admissible3
#print axioms MobilityMatters.Theorems.GridThreeRobotsThreeColours.step3_emb
#print axioms MobilityMatters.Theorems.GridThreeRobotsThreeColours.run2_tr
