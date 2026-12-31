module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeLineLocal
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeLineGrid

@[expose] public section

/-!
# Lifting a four-robot line adversary into the egocentric grid (stub of hub task #630)

| Source | Lean name | Status |
| --- | --- | --- |
| Supplementary obstruction (Bramas2026AsyncGrid §2 p.3 excludes such grids, engine finding GR4), hub task #679 | `a1LineGridRow` | PROVED (CONDITIONAL: `LineMissFour b`, the four-robot line adversary of #677/#678) |
| same | `a1LineGridColumn` | PROVED (CONDITIONAL: `LineMissFour b`) |

Proof.  A one-colour grid rule `rule : Rule 1` induces the line rule `a1lRule rule`: the line
view is embedded along the robot's own axis `(0, d)` (`tlgHop`) and the grid act is read back as
a line move (`tlgAct`).  The fair line run given by `LineMissFour b` becomes an execution of
`egoSystem` with the same activations, frames `tlgFrame` (no turn / half turn) on the row
`1 × b` and one / three quarter turns (`a1lColFrame`) on the column `b × 1`, so that in both
cases the line appears along the robot's local `(0, d)` axis.  The views and moves agree
(`tlg_view`/`tlg_move` for the row, `a1l_col_view`/`a1l_col_move` for the column), all frames are
rotations (`Oriented`), the schedule is fair, and the node the line run misses from round `T`
on is a grid node no robot visits after `T`, contradicting `Explores`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- The line statement for four robots on a segment of `b` nodes. -/
def LineMissFour (b : ℕ) : Prop :=
  ∀ (rule : LineRule) (start : Fin 4 → ℤ),
    (∀ i, start i ∈ lineSegment b) →
    ∃ (run : LineRun (lineSegment b) rule start) (v : ℤ),
      v ∈ lineSegment b ∧ ∃ T : ℕ, ∀ t ≥ T, ∀ i, run.pos t i ≠ v

/-- The line rule induced by a one-colour grid rule. -/
noncomputable def a1lRule (rule : Rule 1) : LineRule :=
  fun vis cnt => tlgAct (rule (tlgHop vis cnt)).2

/-- The one-colour algorithm of a rule. -/
noncomputable abbrev a1lAlg (n m : ℕ) (rule : Rule 1) :
    Common.Algorithm (Assemble.GridEgo.egoSystem n m 2 (Fin 1) 4) (Fin 1) :=
  { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) }

theorem a1l_tick_eq {k n : ℕ} (rule : Rule 1) (X : Fin k → ℤ) (b : Bool) (i : Fin k) :
    lineTick (lineSegment n) (a1lRule rule) X b i =
      open Classical in
      (if (tlgAct (rule (tlgHop (tlgVis (lineSegment n) (X i) b)
            (tlgCnt (lineSegment n) X (X i) b))).2 = 1 ∨
          tlgAct (rule (tlgHop (tlgVis (lineSegment n) (X i) b)
            (tlgCnt (lineSegment n) X (X i) b))).2 = -1) ∧
          tlgAct (rule (tlgHop (tlgVis (lineSegment n) (X i) b)
            (tlgCnt (lineSegment n) X (X i) b))).2 ∈ tlgVis (lineSegment n) (X i) b
        then X i + (if b then -tlgAct (rule (tlgHop (tlgVis (lineSegment n) (X i) b)
            (tlgCnt (lineSegment n) X (X i) b))).2
          else tlgAct (rule (tlgHop (tlgVis (lineSegment n) (X i) b)
            (tlgCnt (lineSegment n) X (X i) b))).2)
        else X i) := by
  unfold lineTick a1lRule tlgCnt tlgVis
  simp only
  congr
  all_goals
    funext d
    congr

open Assemble.GridEgo in
/-- A row robot moves as its line robot. -/
theorem a1l_row_move {n : ℕ} (rule : Rule 1) (X : Fin 4 → ℤ) (hX : ∀ j, X j ∈ lineSegment n)
    (adv : Fin 4 → GFrame) (b : Bool) (i : Fin 4) (hadv : adv i = tlgFrame b) (y : ℤ)
    (hy : y ∈ lineSegment n) (hyx : y = lineTick (lineSegment n) (a1lRule rule) X b i) :
    (egoSystem 1 n 2 (Fin 1) 4).move adv (fun j => (tlgNode (X j) (hX j), (0 : Fin 1))) i
      (rule ((egoSystem 1 n 2 (Fin 1) 4).look adv
        (fun j => (tlgNode (X j) (hX j), (0 : Fin 1))) i)).2 = tlgNode y hy := by
  have hv := tlg_view X hX (fun _ => (0 : Fin 1)) adv b i hadv
  show (egoSystem 1 n 2 (Fin 1) 4).move adv (fun j => (tlgNode (X j) (hX j), (0 : Fin 1))) i
      (rule (egoView 1 n 2 adv (fun j => (tlgNode (X j) (hX j), (0 : Fin 1))) i)).2 = _
  rw [hv]
  exact tlg_move X hX (fun _ => (0 : Fin 1)) adv b i hadv _ y hy (by rw [hyx, a1l_tick_eq])

/-- The grid execution of a row line run. -/
noncomputable def a1lRowExec (rule : Rule 1) {n : ℕ} {start : Fin 4 → ℤ}
    (run : LineRun (lineSegment n) (a1lRule rule) start) :
    Common.Execution (Assemble.GridEgo.egoSystem 1 n 2 (Fin 1) 4) (a1lAlg 1 n rule) where
  conf t i := ((tlgNode (run.pos t i) (run.valid t i), (0 : Fin 1)), (0 : Fin 1))
  sched t := {i | i ∈ run.active t}
  adv t i := tlgFrame (run.backward t i)
  step_eq t := by
    funext i
    simp only [Common.step]
    by_cases hi : i ∈ run.active t
    · rw [ite_eq_left (show i ∈ {i : Fin 4 | i ∈ run.active t} from hi)]
      refine Prod.ext (Prod.ext ?_ (Subsingleton.elim (α := Fin 1) _ _))
        (Subsingleton.elim (α := Fin 1) _ _)
      dsimp only
      exact (a1l_row_move rule (run.pos t) (run.valid t) _ (run.backward t i) i rfl _
        (run.valid (t + 1) i) (by rw [run.step t i, ite_eq_left hi])).symm
    · rw [ite_eq_right (show i ∉ {i : Fin 4 | i ∈ run.active t} from hi)]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      exact tlg_node_congr (by rw [run.step t i, ite_eq_right hi]) (run.valid _ _) (run.valid _ _)

/-! ## The column -/

open Assemble.GridEgo in
/-- The node of the one-column grid `n × 1` at the line coordinate `x`. -/
def a1lColNode {n : ℕ} (x : ℤ) (h : x ∈ lineSegment n) : Fin n × Fin 1 :=
  (⟨x.toNat, by simp only [lineSegment, Set.mem_Ico] at h; omega⟩, 0)

open Assemble.GridEgo in
theorem a1l_col_node_val {n : ℕ} (x : ℤ) (h : x ∈ lineSegment n) :
    (((a1lColNode x h).1 : ℕ) : ℤ) = x := by
  simp only [lineSegment, Set.mem_Ico] at h
  simp only [a1lColNode]
  omega

open Assemble.GridEgo in
theorem a1l_col_node_congr {n : ℕ} {x y : ℤ} (hxy : x = y) (hx : x ∈ lineSegment n)
    (hy : y ∈ lineSegment n) : a1lColNode x hx = a1lColNode y hy := by
  subst hxy; rfl

open Assemble.GridEgo in
theorem a1l_col_node_eq {n : ℕ} (w : Fin n × Fin 1) (h : ((w.1 : ℕ) : ℤ) ∈ lineSegment n) :
    a1lColNode ((w.1 : ℕ) : ℤ) h = w := by
  refine Prod.ext (Fin.ext ?_) (Subsingleton.elim _ _)
  simp [a1lColNode]

open Assemble.GridEgo in
theorem a1l_col_gAx {n : ℕ} (w : Fin n × Fin 1) : gAx w = (((w.1 : ℕ) : ℤ), 0) := by
  simp [gAx, Fin.fin_one_eq_zero w.2]

open Assemble.GridEgo in
theorem a1l_col_gAx_node {n : ℕ} (x : ℤ) (h : x ∈ lineSegment n) :
    gAx (a1lColNode x h) = (x, 0) := by
  rw [a1l_col_gAx, a1l_col_node_val]

open Assemble.GridEgo in
/-- The column frame: one quarter turn, or three when the line frame is reversed. -/
def a1lColFrame (b : Bool) : GFrame := ⟨if b then 3 else 1, false⟩

open Assemble.GridEgo in
theorem a1l_col_fwd (b : Bool) (z : ℤ) :
    (a1lColFrame b).fwd (z, 0) = (0, if b then -z else z) := by
  cases b <;> simp [a1lColFrame, GFrame.fwd, qRot]

open Assemble.GridEgo in
theorem a1l_col_disp (y x : ℤ) : (y, (0 : ℤ)) - (x, 0) = (y - x, 0) := by
  simp [Prod.mk_sub_mk]

open Assemble.GridEgo in
theorem a1l_col_mNorm (z : ℤ) : mNorm (z, (0 : ℤ)) = z.natAbs := by
  simp [mNorm]

open Assemble.GridEgo in
/-- The egocentric view of a robot of the one-column grid is the embedded line view. -/
theorem a1l_col_view {k n : ℕ} (X : Fin k → ℤ) (hX : ∀ j, X j ∈ lineSegment n)
    (L : Fin k → Fin 1) (adv : Fin k → GFrame) (b : Bool) (i : Fin k)
    (hadv : adv i = a1lColFrame b) :
    egoView n 1 2 adv (fun j => (a1lColNode (X j) (hX j), L j)) i =
      tlgHop (tlgVis (lineSegment n) (X i) b) (tlgCnt (lineSegment n) X (X i) b) := by
  unfold egoView tlgHop
  simp only [a1l_col_gAx_node, hadv]
  congr 1
  · ext ⟨δ1, δ2⟩
    simp only [Set.mem_ofPred_eq, tlgVis]
    constructor
    · rintro ⟨w, hw, hfw⟩
      rw [a1l_col_gAx, a1l_col_disp, a1l_col_fwd, Prod.mk.injEq] at hfw
      rw [a1l_col_gAx, a1l_col_disp, a1l_col_mNorm] at hw
      have hw2 := w.1.isLt
      simp only [lineSegment, Set.mem_Ico]
      refine ⟨hfw.1.symm, ?_, ?_⟩ <;> cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hfw ⊢ <;>
        first | (rw [abs_le]; omega) | omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨a1lColNode _ h3, ?_, ?_⟩
      · rw [a1l_col_gAx_node, a1l_col_disp, a1l_col_mNorm]
        rw [abs_le] at h2
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · rw [a1l_col_gAx_node, a1l_col_disp, a1l_col_fwd, Prod.mk.injEq]
        refine ⟨h1.symm, ?_⟩
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · funext δ
    rw [Multiset.eq_replicate.mpr ⟨Multiset.card_map _ _, fun _ _ => Subsingleton.elim _ _⟩]
    split_ifs with hδ
    · congr 1
      unfold tlgCnt
      simp only [Finset.card_val]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨δ1, δ2⟩ := δ
      simp only at hδ
      subst hδ
      rw [a1l_col_disp, a1l_col_mNorm, a1l_col_fwd, Prod.mk.injEq]
      have hj := hX j
      simp only [tlgVis, lineSegment, Set.mem_Ico] at hj ⊢
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, true_and, Set.mem_ofPred_eq] <;>
        rw [abs_le] <;>
        constructor <;> intro h <;> omega
    · rw [Finset.card_val, Finset.card_eq_zero.mpr, Multiset.replicate_zero]
      rw [Finset.filter_eq_empty_iff]
      rintro j _ ⟨_, h⟩
      rw [a1l_col_disp, a1l_col_fwd] at h
      exact hδ (by rw [← h])

open Classical Assemble.GridEgo in
/-- The grid move of an act on the column is the line move of its translation. -/
theorem a1l_col_move {k n : ℕ} (X : Fin k → ℤ) (hX : ∀ j, X j ∈ lineSegment n)
    (L : Fin k → Fin 1) (adv : Fin k → GFrame) (b : Bool) (i : Fin k)
    (hadv : adv i = a1lColFrame b)
    (act : Graphs.RobotAct (ℤ × ℤ)) (y : ℤ) (hy : y ∈ lineSegment n)
    (hyx : y = if (tlgAct act = 1 ∨ tlgAct act = -1) ∧ tlgAct act ∈ tlgVis (lineSegment n) (X i) b
      then X i + (if b then -tlgAct act else tlgAct act) else X i) :
    (egoSystem n 1 2 (Fin 1) k).move adv (fun j => (a1lColNode (X j) (hX j), L j)) i act =
      a1lColNode y hy := by
  cases act with
  | stay =>
    have h' : y = X i := by rw [hyx, ite_eq_right (by simp [tlgAct])]
    exact a1l_col_node_congr h'.symm (hX i) hy
  | step δ =>
    show (if h : ∃ w : Fin n × Fin 1, mNorm (gAx w - gAx (a1lColNode (X i) (hX i))) = 1 ∧
          (adv i).fwd (gAx w - gAx (a1lColNode (X i) (hX i))) = δ
        then Classical.choose h else a1lColNode (X i) (hX i)) = a1lColNode y hy
    rw [hadv]
    have key : ∀ w : Fin n × Fin 1, (mNorm (gAx w - gAx (a1lColNode (X i) (hX i))) = 1 ∧
        (a1lColFrame b).fwd (gAx w - gAx (a1lColNode (X i) (hX i))) = δ) ↔
        (δ.1 = 0 ∧ (δ.2 = 1 ∨ δ.2 = -1) ∧
          ((w.1 : ℕ) : ℤ) = X i + (if b then -δ.2 else δ.2)) := by
      intro w
      obtain ⟨δ1, δ2⟩ := δ
      rw [a1l_col_gAx, a1l_col_gAx_node, a1l_col_disp, a1l_col_mNorm, a1l_col_fwd, Prod.mk.injEq]
      simp only
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
        rintro ⟨h1, h2, h3⟩ <;> omega
    by_cases hδ : δ.1 = 0 ∧ (δ.2 = 1 ∨ δ.2 = -1)
    · have hs : tlgAct (.step δ) = δ.2 := by simp only [tlgAct, hδ, and_self, ↓reduceIte]
      rw [hs] at hyx
      by_cases hin : X i + (if b then -δ.2 else δ.2) ∈ lineSegment n
      · have hv : δ.2 ∈ tlgVis (lineSegment n) (X i) b := by
          refine ⟨?_, hin⟩
          rw [abs_le]; omega
        rw [ite_eq_left ⟨hδ.2, hv⟩] at hyx
        have hex : ∃ w : Fin n × Fin 1, mNorm (gAx w - gAx (a1lColNode (X i) (hX i))) = 1 ∧
            (a1lColFrame b).fwd (gAx w - gAx (a1lColNode (X i) (hX i))) = δ :=
          ⟨a1lColNode _ hin, (key _).mpr ⟨hδ.1, hδ.2, a1l_col_node_val _ _⟩⟩
        rw [dite_eq_left hex]
        have hc := (key _).mp (Classical.choose_spec hex)
        apply gAx_injective
        rw [a1l_col_gAx (Classical.choose hex), a1l_col_gAx_node y hy, hc.2.2, hyx]
      · have hnv : ¬ ((δ.2 = 1 ∨ δ.2 = -1) ∧ δ.2 ∈ tlgVis (lineSegment n) (X i) b) :=
          fun h => hin h.2.2
        rw [ite_eq_right hnv] at hyx
        have hex : ¬ ∃ w : Fin n × Fin 1, mNorm (gAx w - gAx (a1lColNode (X i) (hX i))) = 1 ∧
            (a1lColFrame b).fwd (gAx w - gAx (a1lColNode (X i) (hX i))) = δ := by
          rintro ⟨w, hw⟩
          have h3 := ((key w).mp hw).2.2
          have hw2 := w.1.isLt
          apply hin
          rw [← h3]
          simp only [lineSegment, Set.mem_Ico]
          omega
        rw [dite_eq_right hex]
        exact a1l_col_node_congr hyx.symm _ _
    · have hs : tlgAct (.step δ) = 0 := by simp only [tlgAct, hδ, ↓reduceIte]
      rw [hs, ite_eq_right (by simp)] at hyx
      have hex : ¬ ∃ w : Fin n × Fin 1, mNorm (gAx w - gAx (a1lColNode (X i) (hX i))) = 1 ∧
          (a1lColFrame b).fwd (gAx w - gAx (a1lColNode (X i) (hX i))) = δ := by
        rintro ⟨w, hw⟩
        have h := (key w).mp hw
        exact hδ ⟨h.1, h.2.1⟩
      rw [dite_eq_right hex]
      exact a1l_col_node_congr hyx.symm _ _

open Assemble.GridEgo in
/-- A column robot moves as its line robot. -/
theorem a1l_col_move' {n : ℕ} (rule : Rule 1) (X : Fin 4 → ℤ) (hX : ∀ j, X j ∈ lineSegment n)
    (adv : Fin 4 → GFrame) (b : Bool) (i : Fin 4) (hadv : adv i = a1lColFrame b) (y : ℤ)
    (hy : y ∈ lineSegment n) (hyx : y = lineTick (lineSegment n) (a1lRule rule) X b i) :
    (egoSystem n 1 2 (Fin 1) 4).move adv (fun j => (a1lColNode (X j) (hX j), (0 : Fin 1))) i
      (rule ((egoSystem n 1 2 (Fin 1) 4).look adv
        (fun j => (a1lColNode (X j) (hX j), (0 : Fin 1))) i)).2 = a1lColNode y hy := by
  have hv := a1l_col_view X hX (fun _ => (0 : Fin 1)) adv b i hadv
  show (egoSystem n 1 2 (Fin 1) 4).move adv (fun j => (a1lColNode (X j) (hX j), (0 : Fin 1))) i
      (rule (egoView n 1 2 adv (fun j => (a1lColNode (X j) (hX j), (0 : Fin 1))) i)).2 = _
  rw [hv]
  exact a1l_col_move X hX (fun _ => (0 : Fin 1)) adv b i hadv _ y hy (by rw [hyx, a1l_tick_eq])

open Assemble.GridEgo in
/-- The grid execution of a column line run. -/
noncomputable def a1lColExec (rule : Rule 1) {n : ℕ} {start : Fin 4 → ℤ}
    (run : LineRun (lineSegment n) (a1lRule rule) start) :
    Common.Execution (egoSystem n 1 2 (Fin 1) 4) (a1lAlg n 1 rule) where
  conf t i := ((a1lColNode (run.pos t i) (run.valid t i), (0 : Fin 1)), (0 : Fin 1))
  sched t := {i | i ∈ run.active t}
  adv t i := a1lColFrame (run.backward t i)
  step_eq t := by
    funext i
    simp only [Common.step]
    by_cases hi : i ∈ run.active t
    · rw [ite_eq_left (show i ∈ {i : Fin 4 | i ∈ run.active t} from hi)]
      refine Prod.ext (Prod.ext ?_ (Subsingleton.elim (α := Fin 1) _ _))
        (Subsingleton.elim (α := Fin 1) _ _)
      dsimp only
      exact (a1l_col_move' rule (run.pos t) (run.valid t) _ (run.backward t i) i rfl _
        (run.valid (t + 1) i) (by rw [run.step t i, ite_eq_left hi])).symm
    · rw [ite_eq_right (show i ∉ {i : Fin 4 | i ∈ run.active t} from hi)]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      exact a1l_col_node_congr (by rw [run.step t i, ite_eq_right hi]) (run.valid _ _) (run.valid _ _)

/-- One row of `b` nodes: a line adversary defeats every one-colour rule from every start. -/
theorem a1LineGridRow {b : ℕ} (hline : LineMissFour b)
    (start : Fin 4 → Fin 1 × Fin b) (rule : Rule 1) :
    ¬ Explores (fun _ => (0 : Fin 1)) 0 start rule := by
  intro hexp
  have hs : ∀ i, (((start i).2 : ℕ) : ℤ) ∈ lineSegment b := by
    intro i
    have := (start i).2.isLt
    simp only [lineSegment, Set.mem_Ico]
    omega
  obtain ⟨run, v, hv, T, hT⟩ := hline (a1lRule rule) (fun i => (((start i).2 : ℕ) : ℤ)) hs
  let E := a1lRowExec rule run
  have h0 : E.conf 0 = fun i => ((start i, (fun _ => (0 : Fin 1)) i), (0 : Fin 1)) := by
    funext i
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    show tlgNode (run.pos 0 i) (run.valid 0 i) = start i
    rw [← tlg_node_eq (start i) (hs i)]
    apply tlg_node_congr
    rw [run.initial]
  have hfair : E.sched.Fair := by
    intro i t
    obtain ⟨u, hu, hiu⟩ := run.fair i t
    exact ⟨u, hu, hiu⟩
  obtain ⟨t, ht, i, hi⟩ := hexp E h0 hfair (fun _ _ => rfl) (tlgNode v hv) T
  apply hT t ht i
  have := congrArg (fun w : Fin 1 × Fin b => ((w.2 : ℕ) : ℤ)) hi
  simp only [E, a1lRowExec, tlg_node_val] at this
  exact this

/-- One column of `b` nodes: a line adversary defeats every one-colour rule from every start. -/
theorem a1LineGridColumn {b : ℕ} (hline : LineMissFour b)
    (start : Fin 4 → Fin b × Fin 1) (rule : Rule 1) :
    ¬ Explores (fun _ => (0 : Fin 1)) 0 start rule := by
  intro hexp
  have hs : ∀ i, (((start i).1 : ℕ) : ℤ) ∈ lineSegment b := by
    intro i
    have := (start i).1.isLt
    simp only [lineSegment, Set.mem_Ico]
    omega
  obtain ⟨run, v, hv, T, hT⟩ := hline (a1lRule rule) (fun i => (((start i).1 : ℕ) : ℤ)) hs
  let E := a1lColExec rule run
  have h0 : E.conf 0 = fun i => ((start i, (fun _ => (0 : Fin 1)) i), (0 : Fin 1)) := by
    funext i
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    show a1lColNode (run.pos 0 i) (run.valid 0 i) = start i
    rw [← a1l_col_node_eq (start i) (hs i)]
    apply a1l_col_node_congr
    rw [run.initial]
  have hfair : E.sched.Fair := by
    intro i t
    obtain ⟨u, hu, hiu⟩ := run.fair i t
    exact ⟨u, hu, hiu⟩
  obtain ⟨t, ht, i, hi⟩ := hexp E h0 hfair (fun _ _ => rfl) (a1lColNode v hv) T
  apply hT t ht i
  have := congrArg (fun w : Fin b × Fin 1 => ((w.1 : ℕ) : ℤ)) hi
  simp only [E, a1lColExec, a1l_col_node_val] at this
  exact this

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
