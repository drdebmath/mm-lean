module

public import MobilityMatters.Theorems.GridTwoRobotsPhases

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# Theorem 1 of the two-robot grid impossibility: the assembly

Linkage (audit task 328): class (b), a supporting file of the proof of the generated row
`open_grid_fsync_stop_exploration_luminous_0` (record
`exploration-luminous/grid-fsync-stop/open/content-8c435d4577f0dd7bedda783a6ba979ab7df582ecb97dc8d0c2c9adac23235065`).
`fails_of_strip` is used by `GridTwoRobotsFinal.twoRobotsFail_of_strip`; `StripNS` (defined
here) is proved by `GridTwoRobotsStrip.stripNS`; together they give
`GridTwoRobotsTheorem.twoRobotsFail` and `open_question_answered`.  Reachable (root import).

The assembly of Theorem 1 of `proof/grid-two-robots.md` §4.1 (two robots, any number of
colours, FSYNC, `φ = 1`, no chirality, towers allowed: some grid of the survey's range is not
explored), in the general grid model (`Assemble/LuminousGrid.lean`).

## The strip lemma (`StripNS`)

What Lemmas 5 and 6 of the report give, for one strip (the north and south walls), stated as a
hypothesis (it is proved in `GridTwoRobotsStrip.lean`, `stripNS`): an *NS-phase* (every robot in the columns `[3, N-4]`, so no robot sees the east or
west wall) that starts with the robots at distance at most 5, within `d0` of the north or
south wall, and with their columns at least `W` from the column `y` of a target node `(x, y)`
whose row `x` is deeper than `D`, can be continued by an admissible scheduler that never puts a
robot on the target, either for ever or until a round where some robot reaches the column 2
or `N - 3`, the robots then being within `D` of the north or south wall and at distance at most
7.  (The report's Lemma 5 bounds the depth outside runs, Lemma 6 keeps the runs in a window of
columns.)

## What is proved here (`fails_of_strip`)

`StripNS alg` for a two-robot algorithm `alg` implies that `alg` fails on some `N × N` grid
(`fails_of_strip`).  `GridTwoRobotsFinal.twoRobotsFail_of_strip` turns this into
`TwoRobotsFail`, hence (by `GridOpen.agentComplexity_three_iff`) the number of robots of
`grid-fsync-stop` is exactly 3.

* **The modes** (`Good`): separated robots (distance ≥ 6, frozen by Lemma 3,
  `separated_freeze`), the corner mode, the NS-mode (with `StripNS`) and the EW-mode (with
  `StripNS` for the transposed configuration, `runF_tr`).  Each mode ends in a good
  configuration of another mode (`phases_ok`), and the phases are iterated
  (`iterate_phases`).
* **The start**: robots far from the walls are handled by Lemma 4 (`centre`); its run ends in
  a good configuration, or it keeps the robots in a box.  Any other start is good.
* **The target** (`pick`): a node far from the walls and from the starting rows and columns
  (one of three candidates in each coordinate).  The grid is the square `N × N`, `N` chosen
  after the algorithm.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsFail

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal
open MobilityMatters.Theorems.GridTwoRobotsCentre (Far toZ boxOK bandOK cz centre dist_stepG)
open MobilityMatters.Theorems.GridTwoRobotsSym
open MobilityMatters.Theorems.GridTwoRobotsPhases

/-- The `L¹` distance of the grid. -/
local notation "gdist" => GridTwoRobotsGlobal.dist

/-! ## Predicates on configurations -/

section Pred
variable {k r : ℕ}

def OnGrid (N : ℕ) (c : GConfig k r) : Prop := ∀ i, (c i).pos.1 < N ∧ (c i).pos.2 < N
def Close (d : ℕ) (c : GConfig k r) : Prop := ∀ i j, gdist (c i).pos (c j).pos ≤ d
/-- NS-mode: no robot sees the east or west wall (columns in `[3, N-4]`). -/
def NSc (N : ℕ) (c : GConfig k r) : Prop := ∀ i, 3 ≤ (c i).pos.2 ∧ (c i).pos.2 + 4 ≤ N
/-- EW-mode: rows in `[3, N-4]`. -/
def EWc (N : ℕ) (c : GConfig k r) : Prop := ∀ i, 3 ≤ (c i).pos.1 ∧ (c i).pos.1 + 4 ≤ N
def RowBand (N d : ℕ) (c : GConfig k r) : Prop := ∀ i, (c i).pos.1 ≤ d ∨ N ≤ (c i).pos.1 + 1 + d
def ColBand (N d : ℕ) (c : GConfig k r) : Prop := ∀ i, (c i).pos.2 ≤ d ∨ N ≤ (c i).pos.2 + 1 + d
def ColFar (W y : ℕ) (c : GConfig k r) : Prop := ∀ i, (c i).pos.2 + W ≤ y ∨ y + W ≤ (c i).pos.2
def RowFar (W x : ℕ) (c : GConfig k r) : Prop := ∀ i, (c i).pos.1 + W ≤ x ∨ x + W ≤ (c i).pos.1
/-- No robot on the target. -/
def Avoid (T : ℕ × ℕ) (c : GConfig k r) : Prop := ∀ i, (c i).pos ≠ T

lemma dist_tr (p q : ℕ × ℕ) : gdist (trP p) (trP q) = gdist p q := by
  unfold GridTwoRobotsGlobal.dist trP; simp only; omega

lemma onGrid_tr (N : ℕ) (c : GConfig k r) : OnGrid N (trC c) ↔ OnGrid N c := by
  unfold OnGrid; exact forall_congr' fun i => and_comm

lemma close_tr (d : ℕ) (c : GConfig k r) : Close d (trC c) ↔ Close d c := by
  unfold Close
  exact forall_congr' fun i => forall_congr' fun j => by
    rw [show (trC c i).pos = trP (c i).pos from rfl, show (trC c j).pos = trP (c j).pos from rfl,
      dist_tr]

lemma avoid_tr (x y : ℕ) (c : GConfig k r) : Avoid (y, x) (trC c) ↔ Avoid (x, y) c := by
  unfold Avoid
  refine forall_congr' fun i => ?_
  show ¬ (trP (c i).pos = (y, x)) ↔ ¬ ((c i).pos = (x, y))
  generalize (c i).pos = p
  obtain ⟨a, b⟩ := p
  simp [trP, and_comm]

/-! ## The modes -/

/-- **A good configuration** for the target `(x, y)`: on the grid, and separated (and not
near the target), or in the corner mode, or in the NS-mode within `d0` of the north or south
wall with the columns `W` away from `y`, or the same in the EW-mode. -/
def Good (N d0 W x y : ℕ) (c : GConfig k r) : Prop :=
  OnGrid N c ∧
  (((∀ i j, i ≠ j → 6 ≤ gdist (c i).pos (c j).pos) ∧ ∀ i, 3 ≤ gdist (c i).pos (x, y)) ∨
   (Close 5 c ∧ ¬ NSc N c ∧ ¬ EWc N c) ∨
   (Close 5 c ∧ NSc N c ∧ RowBand N d0 c ∧ ColFar W y c) ∨
   (Close 5 c ∧ EWc N c ∧ ColBand N d0 c ∧ RowFar W x c))

lemma good_tr (N d0 W x y : ℕ) (c : GConfig k r) :
    Good N d0 W y x (trC c) ↔ Good N d0 W x y c := by
  unfold Good
  rw [onGrid_tr, close_tr]
  have e1 : (∀ i j, i ≠ j → 6 ≤ gdist (trC c i).pos (trC c j).pos) ↔
      (∀ i j, i ≠ j → 6 ≤ gdist (c i).pos (c j).pos) := by
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [show (trC c i).pos = trP (c i).pos from rfl, show (trC c j).pos = trP (c j).pos from rfl,
      dist_tr]
  have e2 : (∀ i, 3 ≤ gdist (trC c i).pos (y, x)) ↔ (∀ i, 3 ≤ gdist (c i).pos (x, y)) := by
    refine forall_congr' fun i => ?_
    rw [show (trC c i).pos = trP (c i).pos from rfl, show ((y, x) : ℕ × ℕ) = trP (x, y) from rfl,
      dist_tr]
  rw [e1, e2]
  have h1 : NSc N (trC c) ↔ EWc N c := Iff.rfl
  have h2 : EWc N (trC c) ↔ NSc N c := Iff.rfl
  have h3 : RowBand N d0 (trC c) ↔ ColBand N d0 c := Iff.rfl
  have h4 : ColBand N d0 (trC c) ↔ RowBand N d0 c := Iff.rfl
  have h5 : ColFar W x (trC c) ↔ RowFar W x c := Iff.rfl
  have h6 : RowFar W y (trC c) ↔ ColFar W y c := Iff.rfl
  rw [h1, h2, h3, h4, h5, h6]
  constructor
  · rintro ⟨h0, h | ⟨a, b, c'⟩ | h | h⟩
    · exact ⟨h0, Or.inl h⟩
    · exact ⟨h0, Or.inr (Or.inl ⟨a, c', b⟩)⟩
    · exact ⟨h0, Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨h0, Or.inr (Or.inr (Or.inl h))⟩
  · rintro ⟨h0, h | ⟨a, b, c'⟩ | h | h⟩
    · exact ⟨h0, Or.inl h⟩
    · exact ⟨h0, Or.inr (Or.inl ⟨a, c', b⟩)⟩
    · exact ⟨h0, Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨h0, Or.inr (Or.inr (Or.inl h))⟩

end Pred

/-! ## Basic facts -/

lemma nbrPos_lt {m n : ℕ} {p q : ℕ × ℕ} {d : Dir} (h : nbrPos m n p d = some q) :
    q.1 < m ∧ q.2 < n := by
  obtain ⟨a, b⟩ := p
  obtain ⟨q1, q2⟩ := q
  fin_cases d
  · by_cases ha : a = 0
    · subst ha; simp [nbrPos] at h
    · simp [nbrPos, ha] at h
      obtain ⟨hc, rfl, rfl⟩ := h
      simp only; omega
  · simp [nbrPos] at h
    obtain ⟨hc, rfl, rfl⟩ := h
    simp only; omega
  · simp [nbrPos] at h
    obtain ⟨hc, rfl, rfl⟩ := h
    simp only; omega
  · by_cases hb : b = 0
    · subst hb; simp [nbrPos] at h
    · simp [nbrPos, hb] at h
      obtain ⟨hc, rfl, rfl⟩ := h
      simp only; omega

section Alg
variable {alg : GridAlgo}

lemma onGrid_step (N : ℕ) (σ : Fin alg.robots → Dir → Dir) (c : GConfig alg.colours alg.robots)
    (h : OnGrid N c) : OnGrid N (stepG alg N N σ c) := by
  intro i
  rw [stepG_pos]
  generalize (alg.rule (viewG N N c i)).2 = mv
  cases mv with
  | stay => exact h i
  | step d =>
    simp only [newPos]
    cases hq : nbrPos N N (c i).pos (σ i d) with
    | none => exact h i
    | some q => exact nbrPos_lt hq

lemma onGrid_runF (N : ℕ) (c : GConfig alg.colours alg.robots)
    (σ : ℕ → Fin alg.robots → Dir → Dir) (h : OnGrid N c) :
    ∀ t, OnGrid N (runF alg N N c σ t) := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih => exact onGrid_step N (σ t) _ ih

lemma move_runF (N : ℕ) (c : GConfig alg.colours alg.robots)
    (σ : ℕ → Fin alg.robots → Dir → Dir) (t : ℕ) (i : Fin alg.robots) :
    gdist (runF alg N N c σ t i).pos (runF alg N N c σ (t + 1) i).pos ≤ 1 :=
  dist_stepG alg N N (σ t) _ i

lemma two_robots (h2 : alg.robots = 2) :
    ∃ i0 i1 : Fin alg.robots, i0 ≠ i1 ∧ ∀ x, x = i0 ∨ x = i1 := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], fun x => ?_⟩
  have := x.2
  rcases (show x.val = 0 ∨ x.val = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

lemma close_or_sep (h2 : alg.robots = 2) (c : GConfig alg.colours alg.robots) :
    Close 5 c ∨ ∀ i j, i ≠ j → 6 ≤ gdist (c i).pos (c j).pos := by
  obtain ⟨i0, i1, h01, hall⟩ := two_robots h2
  by_cases hc : gdist (c i0).pos (c i1).pos ≤ 5
  · left
    intro i j
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · rw [GridTwoRobotsGlobal.dist_self]; omega
    · exact hc
    · rw [GridTwoRobotsGlobal.dist_comm]; exact hc
    · rw [GridTwoRobotsGlobal.dist_self]; omega
  · right
    intro i j hij
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · exact absurd rfl hij
    · omega
    · rw [GridTwoRobotsGlobal.dist_comm]; omega
    · exact absurd rfl hij

end Alg

section Bands
variable {k r : ℕ}

lemma colBand_of_notNS {N d : ℕ} {c : GConfig k r} (hcl : Close d c) (hns : ¬ NSc N c) :
    ColBand N (d + 3) c := by
  unfold NSc at hns
  push Not at hns
  obtain ⟨i, hi⟩ := hns
  intro j
  have := hcl i j
  unfold GridTwoRobotsGlobal.dist at this
  by_cases h : 3 ≤ (c i).pos.2
  · have := hi h; right; omega
  · left; omega

lemma rowBand_of_notEW {N d : ℕ} {c : GConfig k r} (hcl : Close d c) (hew : ¬ EWc N c) :
    RowBand N (d + 3) c := by
  unfold EWc at hew
  push Not at hew
  obtain ⟨i, hi⟩ := hew
  intro j
  have := hcl i j
  unfold GridTwoRobotsGlobal.dist at this
  by_cases h : 3 ≤ (c i).pos.1
  · have := hi h; right; omega
  · left; omega

lemma rowBand_mono {N d e : ℕ} {c : GConfig k r} (h : RowBand N d c) (hde : d ≤ e) :
    RowBand N e c := fun i => by rcases h i with h | h <;> [left; right] <;> omega

lemma colBand_mono {N d e : ℕ} {c : GConfig k r} (h : ColBand N d c) (hde : d ≤ e) :
    ColBand N e c := fun i => by rcases h i with h | h <;> [left; right] <;> omega

lemma rowBand_step {N d : ℕ} {c c' : GConfig k r} (h : RowBand N d c)
    (hm : ∀ i, gdist (c i).pos (c' i).pos ≤ 1) : RowBand N (d + 1) c' := fun i => by
  have := hm i; unfold GridTwoRobotsGlobal.dist at this; rcases h i with h | h <;> [left; right] <;> omega

lemma colBand_step {N d : ℕ} {c c' : GConfig k r} (h : ColBand N d c)
    (hm : ∀ i, gdist (c i).pos (c' i).pos ≤ 1) : ColBand N (d + 1) c' := fun i => by
  have := hm i; unfold GridTwoRobotsGlobal.dist at this; rcases h i with h | h <;> [left; right] <;> omega

lemma close_step {d : ℕ} {c c' : GConfig k r} (h : Close d c)
    (hm : ∀ i, gdist (c i).pos (c' i).pos ≤ 1) : Close (d + 2) c' := fun i j => by
  have h1 := hm i; have h2 := hm j; have h3 := h i j
  have e1 := GridTwoRobotsGlobal.dist_tri (c' i).pos (c i).pos (c' j).pos
  have e2 := GridTwoRobotsGlobal.dist_tri (c i).pos (c j).pos (c' j).pos
  rw [GridTwoRobotsGlobal.dist_comm (c' i).pos (c i).pos] at e1
  omega

lemma avoid_of_rowBand {N d x y : ℕ} {c : GConfig k r} (h : RowBand N d c) (hx : d < x)
    (hx' : x + 1 + d < N) : Avoid (x, y) c := fun i e => by
  have := h i; rw [e] at this; simp only at this; omega

lemma avoid_of_colBand {N d x y : ℕ} {c : GConfig k r} (h : ColBand N d c) (hy : d < y)
    (hy' : y + 1 + d < N) : Avoid (x, y) c := fun i e => by
  have := h i; rw [e] at this; simp only at this; omega

lemma far_of_rowBand {N d x y : ℕ} {c : GConfig k r} (h : RowBand N d c) (hx : d + 3 ≤ x)
    (hx' : x + 4 + d ≤ N) : ∀ i, 3 ≤ gdist (c i).pos (x, y) := fun i => by
  have := h i; unfold GridTwoRobotsGlobal.dist; simp only; omega

lemma far_of_colBand {N d x y : ℕ} {c : GConfig k r} (h : ColBand N d c) (hy : d + 3 ≤ y)
    (hy' : y + 4 + d ≤ N) : ∀ i, 3 ≤ gdist (c i).pos (x, y) := fun i => by
  have := h i; unfold GridTwoRobotsGlobal.dist; simp only; omega

lemma colFar_of_colBand {N d W y : ℕ} {c : GConfig k r} (h : ColBand N d c) (hy : d + W ≤ y)
    (hy' : y + W + d + 1 ≤ N) : ColFar W y c := fun i => by
  rcases h i with h | h <;> [left; right] <;> omega

lemma rowFar_of_rowBand {N d W x : ℕ} {c : GConfig k r} (h : RowBand N d c) (hx : d + W ≤ x)
    (hx' : x + W + d + 1 ≤ N) : RowFar W x c := fun i => by
  rcases h i with h | h <;> [left; right] <;> omega

end Bands

/-! ## The strip lemma (Lemmas 5 and 6 of the report), as a hypothesis -/

/-- **The strip lemma** for the north and south walls (Lemmas 5 and 6 of the report). -/
def StripNS (alg : GridAlgo) : Prop :=
  ∀ d0 : ℕ, ∃ D W N0 : ℕ, ∀ N, N0 ≤ N → ∀ (c : GConfig alg.colours alg.robots) (x y : ℕ),
    OnGrid N c → NSc N c → Close 5 c → RowBand N d0 c → ColFar W y c →
    D < x → x + D + 1 < N →
    ∃ σ, AdmF alg N N c σ ∧
      ((∀ t, Avoid (x, y) (runF alg N N c σ t)) ∨
        ∃ t1, 0 < t1 ∧ (∀ t < t1, Avoid (x, y) (runF alg N N c σ t)) ∧
          ¬ NSc N (runF alg N N c σ t1) ∧ RowBand N D (runF alg N N c σ t1) ∧
          Close 7 (runF alg N N c σ t1))

/-! ## The phases -/

section Phases
variable {alg : GridAlgo} (h2 : alg.robots = 2) (N d0 W x y : ℕ)

/-- **Separated robots** (Lemma 3): frozen near their nodes, so they never reach the target. -/
lemma sep_phase (hN : 2 ≤ N) (c : GConfig alg.colours alg.robots) (hon : OnGrid N c)
    (hsep : ∀ i j, i ≠ j → 6 ≤ gdist (c i).pos (c j).pos) (hT : ∀ i, 3 ≤ gdist (c i).pos (x, y)) :
    ∃ σ, AdmF alg N N c σ ∧ ∀ t, Avoid (x, y) (runF alg N N c σ t) := by
  obtain ⟨σ0, -⟩ := admF_exists alg N N c
  obtain ⟨σ, hσ, -, hfrz⟩ := separated_freeze (withStart alg c) N N hN hN σ0 0
    (fun t ht => absurd ht (Nat.not_lt_zero t)) (fun i => hon i) hsep
  refine ⟨σ, (adm_withStart alg N N c σ).mp hσ, fun t i e => ?_⟩
  have h1 := hfrz t (Nat.zero_le t) i
  have h1' : gdist (runF alg N N c σ0 0 i).pos (runF alg N N c σ t i).pos ≤ 2 := by
    have := runG_withStart alg N N c σ t
    rw [runG_withStart] at h1
    rw [← this]; exact h1
  have h3 := hT i
  have h4 := GridTwoRobotsGlobal.dist_tri (c i).pos (runF alg N N c σ t i).pos (x, y)
  rw [e, GridTwoRobotsGlobal.dist_self] at h4
  have : gdist (c i).pos (x, y) ≤ 2 := by
    have h5 : gdist (c i).pos (runF alg N N c σ t i).pos ≤ 2 := h1'
    rw [e] at h5; exact h5
  omega

/-- The hypotheses on the target used by the phases. -/
structure TargetOK (N d0 W D x y : ℕ) : Prop where
  hd0 : 9 ≤ d0
  hx : D + W + d0 + 20 ≤ x
  hx' : x + D + W + d0 + 20 ≤ N
  hy : D + W + d0 + 20 ≤ y
  hy' : y + D + W + d0 + 20 ≤ N

lemma TargetOK.swap {N d0 W D x y : ℕ} (h : TargetOK N d0 W D x y) : TargetOK N d0 W D y x :=
  ⟨h.hd0, h.hy, h.hy', h.hx, h.hx'⟩

include h2 in
/-- A configuration reached from a corner, an NS-phase or an EW-phase (distance at most 7, in
a corner band or a strip band) is good. -/
lemma good_of_close7 {D : ℕ} (hT : TargetOK N d0 W D x y) (c : GConfig alg.colours alg.robots)
    (hon : OnGrid N c) (hcl : Close 7 c)
    (hband : (RowBand N D c ∧ ¬ NSc N c) ∨ (ColBand N D c ∧ ¬ EWc N c) ∨
      (RowBand N 9 c ∧ ColBand N 9 c)) :
    Good N d0 W x y c := by
  obtain ⟨hd0, hx, hx', hy, hy'⟩ := hT
  refine ⟨hon, ?_⟩
  rcases close_or_sep h2 c with h5 | hsep
  · right
    by_cases hns : NSc N c
    · by_cases hew : EWc N c
      · -- both strip modes: the band says which
        rcases hband with ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb1, hb2⟩
        · exact absurd hns hn
        · exact absurd hew hn
        · right; left
          exact ⟨h5, hns, rowBand_mono hb1 (by omega),
            colFar_of_colBand hb2 (by omega) (by omega)⟩
      · -- NS-mode, not EW: rows near a wall
        have hr := rowBand_of_notEW h5 hew
        right; left
        refine ⟨h5, hns, rowBand_mono hr (by omega), ?_⟩
        rcases hband with ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb1, hb2⟩
        · exact absurd hns hn
        · exact colFar_of_colBand hb (by omega) (by omega)
        · exact colFar_of_colBand hb2 (by omega) (by omega)
    · have hc := colBand_of_notNS h5 hns
      by_cases hew : EWc N c
      · right; right
        refine ⟨h5, hew, colBand_mono hc (by omega), ?_⟩
        rcases hband with ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨hb1, hb2⟩
        · exact rowFar_of_rowBand hb (by omega) (by omega)
        · exact absurd hew hn
        · exact rowFar_of_rowBand hb1 (by omega) (by omega)
      · left; exact ⟨h5, hns, hew⟩
  · left
    refine ⟨hsep, ?_⟩
    rcases hband with ⟨hb, -⟩ | ⟨hb, -⟩ | ⟨hb, -⟩
    · exact far_of_rowBand hb (by omega) (by omega)
    · exact far_of_colBand hb (by omega) (by omega)
    · exact far_of_rowBand hb (by omega) (by omega)

include h2 in
/-- **The corner mode**: the canonical scheduler, until the robots leave the corner. -/
lemma corner_phase {D : ℕ} (hT : TargetOK N d0 W D x y) (c : GConfig alg.colours alg.robots)
    (hon : OnGrid N c) (hcl : Close 5 c) (hns : ¬ NSc N c) (hew : ¬ EWc N c) :
    ∃ σ e, PhaseOK N N (Good N d0 W x y) (Avoid (x, y)) c σ e := by
  obtain ⟨σ, hσ⟩ := admF_exists alg N N c
  set R := runF alg N N c σ with hR
  have hband : ∀ t, Close 5 (R t) → ¬ NSc N (R t) → ¬ EWc N (R t) →
      RowBand N 8 (R t) ∧ ColBand N 8 (R t) := fun t h1 h2 h3 =>
    ⟨rowBand_of_notEW h1 h3, colBand_of_notNS h1 h2⟩
  have hsafe : ∀ t, Close 5 (R t) → ¬ NSc N (R t) → ¬ EWc N (R t) → Avoid (x, y) (R t) :=
    fun t h1 h2 h3 => avoid_of_rowBand (hband t h1 h2 h3).1 (by have := hT.hx; omega)
      (by have := hT.hx'; omega)
  by_cases hall : ∀ t, Close 5 (R t) ∧ ¬ NSc N (R t) ∧ ¬ EWc N (R t)
  · exact ⟨σ, none, hσ, fun t => hsafe t (hall t).1 (hall t).2.1 (hall t).2.2⟩
  · push Not at hall
    classical
    have hex : ∃ t, ¬ (Close 5 (R t) ∧ ¬ NSc N (R t) ∧ ¬ EWc N (R t)) := by
      obtain ⟨t, ht⟩ := hall
      exact ⟨t, fun ⟨a, b, c⟩ => by
        by_cases hb : NSc N (R t)
        · exact b hb
        · exact c (ht a hb)⟩
    set t1 := Nat.find hex with ht1
    have hpos : 0 < t1 := by
      by_contra h0
      have : t1 = 0 := by omega
      have := Nat.find_spec hex
      rw [← ht1, show t1 = 0 by omega] at this
      exact this ⟨hcl, hns, hew⟩
    have hbefore : ∀ t < t1, Close 5 (R t) ∧ ¬ NSc N (R t) ∧ ¬ EWc N (R t) := by
      intro t ht
      have := Nat.find_min hex ht
      by_contra h; exact this h
    refine ⟨σ, some t1, hσ, hpos, fun t ht => ?_, ?_⟩
    · obtain ⟨a, b, c⟩ := hbefore t ht
      exact hsafe t a b c
    · obtain ⟨a, b, c'⟩ := hbefore (t1 - 1) (by omega)
      have hb := hband (t1 - 1) a b c'
      have hm : ∀ i, gdist (R (t1 - 1) i).pos (R t1 i).pos ≤ 1 := by
        intro i
        have := move_runF N c σ (t1 - 1) i
        rw [show t1 - 1 + 1 = t1 by omega] at this
        exact this
      exact good_of_close7 h2 N d0 W x y hT (R t1) (onGrid_runF N c σ hon t1) (close_step a hm)
        (Or.inr (Or.inr ⟨rowBand_step hb.1 hm, colBand_step hb.2 hm⟩))

variable {D N0 : ℕ}
  (hstrip : ∀ N, N0 ≤ N → ∀ (c : GConfig alg.colours alg.robots) (x y : ℕ),
    OnGrid N c → NSc N c → Close 5 c → RowBand N d0 c → ColFar W y c →
    D < x → x + D + 1 < N →
    ∃ σ, AdmF alg N N c σ ∧
      ((∀ t, Avoid (x, y) (runF alg N N c σ t)) ∨
        ∃ t1, 0 < t1 ∧ (∀ t < t1, Avoid (x, y) (runF alg N N c σ t)) ∧
          ¬ NSc N (runF alg N N c σ t1) ∧ RowBand N D (runF alg N N c σ t1) ∧
          Close 7 (runF alg N N c σ t1)))

include h2 hstrip in
/-- **The NS-mode** (the strip lemma). -/
lemma ns_phase (hN : N0 ≤ N) (hT : TargetOK N d0 W D x y) (c : GConfig alg.colours alg.robots)
    (hon : OnGrid N c) (hcl : Close 5 c) (hns : NSc N c) (hrb : RowBand N d0 c)
    (hcf : ColFar W y c) :
    ∃ σ e, PhaseOK N N (Good N d0 W x y) (Avoid (x, y)) c σ e := by
  obtain ⟨σ, hσ, hres⟩ := hstrip N hN c x y hon hns hcl hrb hcf
    (by have := hT.hx; omega) (by have := hT.hx'; omega)
  rcases hres with hall | ⟨t1, hpos, hsafe, hns1, hrb1, hcl1⟩
  · exact ⟨σ, none, hσ, hall⟩
  · exact ⟨σ, some t1, hσ, hpos, hsafe,
      good_of_close7 h2 N d0 W x y hT _ (onGrid_runF N c σ hon t1) hcl1 (Or.inl ⟨hrb1, hns1⟩)⟩

include h2 hstrip in
/-- **The EW-mode**: the strip lemma for the transposed configuration. -/
lemma ew_phase (hN : N0 ≤ N) (hT : TargetOK N d0 W D x y) (c : GConfig alg.colours alg.robots)
    (hon : OnGrid N c) (hcl : Close 5 c) (hew : EWc N c) (hcb : ColBand N d0 c)
    (hrf : RowFar W x c) :
    ∃ σ e, PhaseOK N N (Good N d0 W x y) (Avoid (x, y)) c σ e := by
  obtain ⟨σ', e, hσ', hres⟩ := ns_phase h2 N d0 W y x hstrip hN hT.swap (trC c)
    ((onGrid_tr N c).mpr hon) ((close_tr 5 c).mpr hcl) hew hcb hrf
  have hrun : ∀ t, runF alg N N c (trS σ') t = trC (runF alg N N (trC c) σ' t) := by
    intro t
    have := runF_tr (alg := alg) N (trC c) σ' t
    rw [trC_trC] at this
    exact this
  refine ⟨trS σ', e, ?_, ?_⟩
  · have := admF_tr (alg := alg) N (trC c) σ' hσ'
    rw [trC_trC] at this
    exact this
  · cases e with
    | none =>
      intro t
      rw [hrun]
      exact (avoid_tr y x _).mpr (hres t)
    | some t1 =>
      obtain ⟨hpos, hsafe, hgood⟩ := hres
      refine ⟨hpos, fun t ht => ?_, ?_⟩
      · rw [hrun]
        exact (avoid_tr y x _).mpr (hsafe t ht)
      · rw [hrun]
        exact (good_tr N d0 W y x _).mpr hgood

include h2 hstrip in
/-- **Every good configuration starts a phase.** -/
theorem phases_ok (hN : N0 ≤ N) (hN2 : 2 ≤ N) (hT : TargetOK N d0 W D x y) :
    ∀ c : GConfig alg.colours alg.robots, Good N d0 W x y c →
      ∃ σ e, PhaseOK (alg := alg) N N (Good N d0 W x y) (Avoid (x, y)) c σ e := by
  intro c ⟨hon, hc⟩
  rcases hc with ⟨hsep, hfar⟩ | ⟨h5, hns, hew⟩ | ⟨h5, hns, hrb, hcf⟩ | ⟨h5, hew, hcb, hrf⟩
  · obtain ⟨σ, hσ, hs⟩ := sep_phase N x y hN2 c hon hsep hfar
    exact ⟨σ, none, hσ, hs⟩
  · exact corner_phase h2 N d0 W x y hT c hon h5 hns hew
  · exact ns_phase h2 N d0 W x y hstrip hN hT c hon h5 hns hrb hcf
  · exact ew_phase h2 N d0 W x y hstrip hN hT c hon h5 hew hcb hrf

end Phases

/-! ## The start and the target -/

/-- One of three candidates is far from two given values. -/
lemma pick (a b M : ℕ) : ∃ x, 2 * M ≤ x ∧ x ≤ 6 * M ∧ (x + M ≤ a ∨ a + M ≤ x) ∧
    (x + M ≤ b ∨ b + M ≤ x) := by
  by_cases h1 : (2 * M + M ≤ a ∨ a + M ≤ 2 * M) ∧ (2 * M + M ≤ b ∨ b + M ≤ 2 * M)
  · exact ⟨2 * M, le_rfl, by omega, h1⟩
  by_cases h3 : (4 * M + M ≤ a ∨ a + M ≤ 4 * M) ∧ (4 * M + M ≤ b ∨ b + M ≤ 4 * M)
  · exact ⟨4 * M, by omega, by omega, h3⟩
  refine ⟨6 * M, by omega, le_rfl, ?_, ?_⟩ <;> omega

section Start
variable {alg : GridAlgo} (h2 : alg.robots = 2)

include h2 in
/-- **The start**: a start that is not far from every wall (with the robots close) is good. -/
lemma start_good (N d0 W x y R M : ℕ) (hd0 : R + 10 ≤ d0) (hM : W + 3 ≤ M)
    (c : GConfig alg.colours alg.robots) (hon : OnGrid N c)
    (hxr : ∀ i, (c i).pos.1 + M ≤ x ∨ x + M ≤ (c i).pos.1)
    (hyc : ∀ i, (c i).pos.2 + M ≤ y ∨ y + M ≤ (c i).pos.2) :
    Good N d0 W x y c ∨ (Close 5 c ∧ ∀ i, Far N N R (c i).pos) := by
  have hcf : ColFar W y c := fun i => by rcases hyc i with h | h <;> [left; right] <;> omega
  have hrf : RowFar W x c := fun i => by rcases hxr i with h | h <;> [left; right] <;> omega
  rcases close_or_sep h2 c with h5 | hsep
  · by_cases hc : ∀ i, Far N N R (c i).pos
    · exact Or.inr ⟨h5, hc⟩
    · left
      push Not at hc
      obtain ⟨i, hi⟩ := hc
      refine ⟨hon, Or.inr ?_⟩
      by_cases hns : NSc N c
      · by_cases hrb : RowBand N d0 c
        · exact Or.inr (Or.inl ⟨h5, hns, hrb, hcf⟩)
        · unfold RowBand at hrb
          push Not at hrb
          obtain ⟨j, hj1, hj2⟩ := hrb
          have hrow : ∀ l, d0 ≤ (c l).pos.1 + 5 ∧ (c l).pos.1 + d0 ≤ N + 4 := by
            intro l
            have := h5 j l
            unfold GridTwoRobotsGlobal.dist at this
            omega
          have hi' := hrow i
          have hcol : (c i).pos.2 < R ∨ N ≤ (c i).pos.2 + R := by
            unfold Far at hi
            by_contra hh
            push Not at hh
            exact hi ⟨by omega, by omega, hh.1, hh.2⟩
          refine Or.inr (Or.inr ⟨h5, fun l => ?_, fun l => ?_, hrf⟩)
          · have := hrow l; constructor <;> omega
          · have := h5 i l
            unfold GridTwoRobotsGlobal.dist at this
            rcases hcol with h | h <;> [left; right] <;> omega
      · have hcb := colBand_of_notNS h5 hns
        by_cases hew : EWc N c
        · exact Or.inr (Or.inr ⟨h5, hew, colBand_mono hcb (by omega), hrf⟩)
        · exact Or.inl ⟨h5, hns, hew⟩
  · left
    refine ⟨hon, Or.inl ⟨hsep, fun i => ?_⟩⟩
    have := hxr i
    unfold GridTwoRobotsGlobal.dist
    simp only
    omega

end Start

/-! ## The theorem -/

/-- **Theorem 1 of the report, from the strip lemma**: an algorithm of two robots for which the
strip lemma holds does not explore some square grid and terminate. -/
theorem fails_of_strip (alg : GridAlgo) (h2 : alg.robots = 2) (hS : StripNS alg) :
    ∃ N, 3 ≤ N ∧ ¬ SolvesGrid alg N N := by
  obtain ⟨B, hB⟩ := centre alg h2
  set Bn : ℕ := B.toNat with hBn
  have hBB : B ≤ (Bn : ℤ) := Int.self_le_toNat B
  set R : ℕ := 2 * Bn + 12 with hR
  set d0 : ℕ := R + 10 with hd0
  obtain ⟨D, W, N0, hstrip⟩ := hS d0
  set M : ℕ := D + W + d0 + 2 * Bn + 40 with hM
  set N : ℕ := N0 + 8 * M + 8 with hN
  refine ⟨N, by omega, ?_⟩
  rintro ⟨hon, hsol⟩
  set s := alg.start N N with hs
  have hons : OnGrid N s := fun i => hon i
  obtain ⟨i0, i1, h01, hall⟩ := two_robots h2
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := pick (s i0).pos.1 (s i1).pos.1 M
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := pick (s i0).pos.2 (s i1).pos.2 M
  have hxr : ∀ i, (s i).pos.1 + M ≤ x ∨ x + M ≤ (s i).pos.1 := by
    intro i; rcases hall i with rfl | rfl <;> omega
  have hyc : ∀ i, (s i).pos.2 + M ≤ y ∨ y + M ≤ (s i).pos.2 := by
    intro i; rcases hall i with rfl | rfl <;> omega
  have hT : TargetOK N d0 W D x y := ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hph := phases_ok h2 N d0 W x y hstrip (by omega) (by omega) hT
  have hit := iterate_phases N N (Good N d0 W x y) (Avoid (x, y)) hph
  -- a scheduler that avoids the target from the start
  have hmain : ∃ σ, AdmF alg N N s σ ∧ ∀ t, Avoid (x, y) (runF alg N N s σ t) := by
    rcases start_good h2 N d0 W x y R M (by omega) (by omega) s hons hxr hyc with hg | ⟨h5, hfar⟩
    · exact hit s hg
    · -- Lemma 4 (the centre)
      obtain ⟨σ0, hσ0⟩ := admF_exists alg N N s
      have hfar3 : ∀ i, Far N N 3 (runG alg N N σ0 0 i).pos := by
        intro i; have := hfar i; show Far N N 3 (s i).pos; unfold Far at this ⊢; omega
      have hd7 : ∀ i j, gdist (runG alg N N σ0 0 i).pos (runG alg N N σ0 0 j).pos ≤ 7 := by
        intro i j; have := h5 i j; show gdist (s i).pos (s j).pos ≤ 7; omega
      obtain ⟨σ1, hσ1, -, ρ, hcase⟩ := hB N N σ0 0 (fun t ht => absurd ht (Nat.not_lt_zero t))
        hfar3 hd7
      have hσ1' := (adm_iff alg N N σ1).mp hσ1
      have hrun : ∀ t, runG alg N N σ1 t = runF alg N N s σ1 t := runG_eq alg N N σ1
      rcases hcase with hA | ⟨j, t2, -, hband, -, hnear, hd1⟩
      · refine ⟨σ1, hσ1', fun t i e => ?_⟩
        have h1 := hA t (Nat.zero_le t) i
        have h0 := hA 0 le_rfl i0
        rw [hrun] at h1
        rw [hrun] at h0
        rw [e] at h1
        have hs0 : runF alg N N s σ1 0 = s := rfl
        rw [hs0] at h0
        have := hxr i0
        unfold boxOK GridTwoRobotsCentre.toZ at h1 h0
        simp only at h1 h0
        omega
      · -- the band, then a good configuration at `t2`
        have hb : ∀ t, t ≤ t2 → ∀ i, (j = true → (runF alg N N s σ1 t i).pos.2 ≤ (s i0).pos.2 + 2 * Bn ∧
            (s i0).pos.2 ≤ (runF alg N N s σ1 t i).pos.2 + 2 * Bn) ∧
            (j = false → (runF alg N N s σ1 t i).pos.1 ≤ (s i0).pos.1 + 2 * Bn ∧
            (s i0).pos.1 ≤ (runF alg N N s σ1 t i).pos.1 + 2 * Bn) := by
          intro t ht i
          have h1 := hband t (Nat.zero_le t) ht i
          have h0 := hband 0 le_rfl (Nat.zero_le t2) i0
          rw [hrun] at h1 h0
          have hs0 : runF alg N N s σ1 0 = s := rfl
          rw [hs0] at h0
          unfold bandOK cz GridTwoRobotsCentre.toZ at h1 h0
          cases j <;> simp at h1 h0 ⊢ <;> omega
        have hsafe : ∀ t, t ≤ t2 → Avoid (x, y) (runF alg N N s σ1 t) := by
          intro t ht i e
          have := hb t ht i
          rw [e] at this
          simp only at this
          have h3 := hxr i0
          have h4 := hyc i0
          cases j <;> simp at this <;> omega
        set c2 := runF alg N N s σ1 t2 with hc2
        have hon2 : OnGrid N c2 := onGrid_runF N s σ1 hons t2
        have hcl2 : Close 5 c2 := by
          intro i' j'; have h := hd1 i' j'; simp only [hrun] at h; rw [← hc2] at h; omega
        obtain ⟨i2, hi2⟩ := hnear
        rw [hrun, ← hc2] at hi2
        have hfar0 := hfar i0
        unfold Far at hfar0 hi2
        have hgood : Good N d0 W x y c2 := by
          refine ⟨hon2, Or.inr (Or.inr ?_)⟩
          cases j
          · -- rows stay near the start: the EW-mode
            have hb2 : ∀ i, (c2 i).pos.1 ≤ (s i0).pos.1 + 2 * Bn ∧
                (s i0).pos.1 ≤ (c2 i).pos.1 + 2 * Bn := fun i => (hb t2 le_rfl i).2 rfl
            have hr2 := hb2 i2
            have hcol : (c2 i2).pos.2 < 3 ∨ N ≤ (c2 i2).pos.2 + 3 := by
              by_contra hh; push Not at hh; exact hi2 ⟨by omega, by omega, hh.1, hh.2⟩
            right
            refine ⟨hcl2, fun i => ?_, fun i => ?_, fun i => ?_⟩
            · have := hb2 i; constructor <;> omega
            · have := hcl2 i2 i
              unfold GridTwoRobotsGlobal.dist at this
              rcases hcol with h | h <;> [left; right] <;> omega
            · have := hb2 i; have := hxr i0
              rcases this with h | h <;> [left; right] <;> omega
          · -- columns stay near the start: the NS-mode
            have hb2 : ∀ i, (c2 i).pos.2 ≤ (s i0).pos.2 + 2 * Bn ∧
                (s i0).pos.2 ≤ (c2 i).pos.2 + 2 * Bn := fun i => (hb t2 le_rfl i).1 rfl
            have hr2 := hb2 i2
            have hrow : (c2 i2).pos.1 < 3 ∨ N ≤ (c2 i2).pos.1 + 3 := by
              by_contra hh; push Not at hh; exact hi2 ⟨hh.1, hh.2, by omega, by omega⟩
            left
            refine ⟨hcl2, fun i => ?_, fun i => ?_, fun i => ?_⟩
            · have := hb2 i; constructor <;> omega
            · have := hcl2 i2 i
              unfold GridTwoRobotsGlobal.dist at this
              rcases hrow with h | h <;> [left; right] <;> omega
            · have := hb2 i; have := hyc i0
              rcases this with h | h <;> [left; right] <;> omega
        obtain ⟨σ2, hσ2, hsafe2⟩ := hit c2 hgood
        refine ⟨glue alg σ1 σ2 t2, admF_glue N N s σ1 σ2 t2 hσ1' hσ2, fun t => ?_⟩
        by_cases ht : t ≤ t2
        · rw [runF_glue_pre N N s σ1 σ2 t2 t ht]; exact hsafe t ht
        · obtain ⟨u, rfl⟩ : ∃ u, t = t2 + u := ⟨t - t2, by omega⟩
          rw [runF_glue_post]; exact hsafe2 u
  obtain ⟨σ, hσ, hav⟩ := hmain
  obtain ⟨T, -, hvis⟩ := hsol σ ((adm_iff alg N N σ).mpr hσ)
  obtain ⟨t, -, i, hi⟩ := mem_visitedG (hvis (mem_allNodes (show x < N by omega)
    (show y < N by omega)))
  rw [runG_eq] at hi
  exact hav t i hi

end MobilityMatters.Theorems.GridTwoRobotsFail

#print axioms MobilityMatters.Theorems.GridTwoRobotsFail.fails_of_strip
