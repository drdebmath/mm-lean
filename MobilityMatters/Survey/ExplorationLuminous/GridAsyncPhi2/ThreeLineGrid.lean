module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeLineFinite

@[expose] public section

/-!
# The finite-line adversary in the generated grid model

| Source | Lean name | Status |
| --- | --- | --- |
| Model-specific argument for Bramas2026AsyncGrid, Theorem 3 (PDF p. 9), audit #240 | `lineGridThree` | PROVED (hub task 613; grid embedding obligation: `lineFiniteThree` lifted to a 1 × n `GridRobotInstance`, fair run via `AsyncRun.of_fair`, empty crash set). Caveat: the witness is a `1 × n` line, admitted by the model (GR4) but excluded by Bramas2026AsyncGrid ("a finite grid made of L ≥ n lines and C ≥ n columns", §2, PDF p. 4); this is not the paper's Theorem 3 and no row is booked on it |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- The node of the one-row grid `1 × n` at the line coordinate `x`. -/
def tlgNode {n : ℕ} (x : ℤ) (h : x ∈ lineSegment n) : Fin 1 × Fin n :=
  (0, ⟨x.toNat, by simp only [lineSegment, Set.mem_Ico] at h; omega⟩)

/-- For `x` in `lineSegment n` (that is, `0 ≤ x < n`), the column index of `tlgNode x h`, read as an
integer, is `x`. -/
theorem tlg_node_val {n : ℕ} (x : ℤ) (h : x ∈ lineSegment n) :
    (((tlgNode x h).2 : ℕ) : ℤ) = x := by
  simp only [lineSegment, Set.mem_Ico] at h
  simp only [tlgNode]
  omega

/-- Equal line coordinates in `lineSegment n` give the same node of the grid `1 × n`, whichever
membership proofs `hx` and `hy` are used. -/
theorem tlg_node_congr {n : ℕ} {x y : ℤ} (hxy : x = y) (hx : x ∈ lineSegment n)
    (hy : y ∈ lineSegment n) : tlgNode x hx = tlgNode y hy := by
  subst hxy; rfl

/-- Every node `w` of the grid `1 × n` is the `tlgNode` of its own column index, for any proof `h` that
this index lies in `lineSegment n`. -/
theorem tlg_node_eq {n : ℕ} (w : Fin 1 × Fin n) (h : ((w.2 : ℕ) : ℤ) ∈ lineSegment n) :
    tlgNode ((w.2 : ℕ) : ℤ) h = w := by
  refine Prod.ext (Subsingleton.elim _ _) (Fin.ext ?_)
  simp [tlgNode]

private theorem tlg_gAx {n : ℕ} (w : Fin 1 × Fin n) : gAx w = (0, ((w.2 : ℕ) : ℤ)) := by
  simp [gAx, Fin.fin_one_eq_zero w.1]

private theorem tlg_gAx_node {n : ℕ} (x : ℤ) (h : x ∈ lineSegment n) :
    gAx (tlgNode x h) = (0, x) := by
  rw [tlg_gAx, tlg_node_val]

/-- The line frame `backward` as a rotation of the square: no turn or a half turn. -/
def tlgFrame (b : Bool) : GFrame := ⟨if b then 2 else 0, false⟩

private theorem tlg_fwd (b : Bool) (z : ℤ) :
    (tlgFrame b).fwd (0, z) = (0, if b then -z else z) := by
  cases b <;> simp [tlgFrame, GFrame.fwd, qRot]

/-- The line view embedded as a grid view along the offsets `(0, d)`. -/
noncomputable def tlgHop (vis : Set ℤ) (cnt : ℤ → ℕ) : Graphs.HopView (ℤ × ℤ) (Fin 1) where
  visible := {δ | δ.1 = 0 ∧ δ.2 ∈ vis}
  colours δ := if δ.1 = 0 then Multiset.replicate (cnt δ.2) 0 else 0
  origin := 0

/-- An axial unit step becomes `±1`, every other act `0`. -/
def tlgAct : Graphs.RobotAct (ℤ × ℤ) → ℤ
  | .stay => 0
  | .step δ => if δ.1 = 0 ∧ (δ.2 = 1 ∨ δ.2 = -1) then δ.2 else 0

/-- The line rule of a grid program on the grid `1 × n`. -/
noncomputable def tlgRule (p : EgoProgram 1 1) (n : ℕ) : LineRule :=
  fun vis cnt => tlgAct (p.compute 0 (tlgHop vis cnt)).2.2

/-- The offsets a line robot at `x` sees. -/
def tlgVis (nodes : Set ℤ) (x : ℤ) (b : Bool) : Set ℤ :=
  {d | |d| ≤ 2 ∧ x + (if b then -d else d) ∈ nodes}

/-- The counts a line robot at `x` sees, for a team indexed by `ι`. -/
noncomputable def tlgCnt {ι : Type} [Fintype ι] (nodes : Set ℤ) (X : ι → ℤ) (x : ℤ) (b : Bool) :
    ℤ → ℕ :=
  open Classical in
  fun d => (Finset.univ.filter (fun j => d ∈ tlgVis nodes x b ∧
    X j = x + (if b then -d else d))).card

/-- `lineTick` for a team indexed by `ι`. -/
noncomputable def tlgTick {ι : Type} [Fintype ι] (nodes : Set ℤ) (rule : LineRule) (X : ι → ℤ)
    (b : Bool) (i : ι) : ℤ :=
  open Classical in
  if (rule (tlgVis nodes (X i) b) (tlgCnt nodes X (X i) b) = 1 ∨
      rule (tlgVis nodes (X i) b) (tlgCnt nodes X (X i) b) = -1) ∧
    rule (tlgVis nodes (X i) b) (tlgCnt nodes X (X i) b) ∈ tlgVis nodes (X i) b
  then X i + (if b then -(rule (tlgVis nodes (X i) b) (tlgCnt nodes X (X i) b))
    else rule (tlgVis nodes (X i) b) (tlgCnt nodes X (X i) b))
  else X i

/-- Relabelling the three robots along an equivalence does not change a move. -/
private theorem tlg_tick_relabel {ι : Type} [Fintype ι] (σ : ι ≃ Fin 3) (nodes : Set ℤ)
    (rule : LineRule) (Y : Fin 3 → ℤ) (b : Bool) (i : ι) :
    lineTick nodes rule Y b (σ i) = tlgTick nodes rule (fun j => Y (σ j)) b i := by
  have hc : tlgCnt nodes (fun j => Y (σ j)) (Y (σ i)) b = fun d =>
      (open Classical in (Finset.univ.filter (fun j => d ∈ tlgVis nodes (Y (σ i)) b ∧
        Y j = Y (σ i) + (if b then -d else d))).card) := by
    funext d
    unfold tlgCnt
    apply Finset.card_equiv σ
    intro j
    simp
  unfold tlgTick
  rw [hc]
  unfold lineTick
  simp only [tlgVis]
  congr
  all_goals
    funext d
    congr

private theorem tlg_disp (y x : ℤ) : ((0 : ℤ), y) - (0, x) = (0, y - x) := by
  simp [Prod.mk_sub_mk]

private theorem tlg_mNorm (z : ℤ) : mNorm ((0 : ℤ), z) = z.natAbs := by
  simp [mNorm]

/-- The egocentric view of a robot of the one-row grid is the embedded line view. -/
theorem tlg_view {k n : ℕ} (X : Fin k → ℤ) (hX : ∀ j, X j ∈ lineSegment n) (L : Fin k → Fin 1)
    (adv : Fin k → GFrame) (b : Bool) (i : Fin k) (hadv : adv i = tlgFrame b) :
    egoView 1 n 2 adv (fun j => (tlgNode (X j) (hX j), L j)) i =
      tlgHop (tlgVis (lineSegment n) (X i) b) (tlgCnt (lineSegment n) X (X i) b) := by
  unfold egoView tlgHop
  simp only [tlg_gAx_node, hadv]
  congr 1
  · ext ⟨δ1, δ2⟩
    simp only [Set.mem_ofPred_eq, tlgVis]
    constructor
    · rintro ⟨w, hw, hfw⟩
      rw [tlg_gAx, tlg_disp, tlg_fwd, Prod.mk.injEq] at hfw
      rw [tlg_gAx, tlg_disp, tlg_mNorm] at hw
      have hw2 := w.2.isLt
      simp only [lineSegment, Set.mem_Ico]
      refine ⟨hfw.1.symm, ?_, ?_⟩ <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfw ⊢ <;>
        first | (rw [abs_le]; omega) | omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨tlgNode _ h3, ?_, ?_⟩
      · rw [tlg_gAx_node, tlg_disp, tlg_mNorm]
        rw [abs_le] at h2
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · rw [tlg_gAx_node, tlg_disp, tlg_fwd, Prod.mk.injEq]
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
      rw [tlg_disp, tlg_mNorm, tlg_fwd, Prod.mk.injEq]
      have hj := hX j
      simp only [tlgVis, lineSegment, Set.mem_Ico] at hj ⊢
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, true_and, Set.mem_ofPred_eq] <;>
        rw [abs_le] <;>
        constructor <;> intro h <;> omega
    · rw [Finset.card_val, Finset.card_eq_zero.mpr, Multiset.replicate_zero]
      rw [Finset.filter_eq_empty_iff]
      rintro j _ ⟨_, h⟩
      rw [tlg_disp, tlg_fwd] at h
      exact hδ (by rw [← h])

open Classical in
/-- The grid move of an act is the line move of its translation, including invalid acts. -/
theorem tlg_move {k n : ℕ} (X : Fin k → ℤ) (hX : ∀ j, X j ∈ lineSegment n) (L : Fin k → Fin 1)
    (adv : Fin k → GFrame) (b : Bool) (i : Fin k) (hadv : adv i = tlgFrame b)
    (act : Graphs.RobotAct (ℤ × ℤ)) (y : ℤ) (hy : y ∈ lineSegment n)
    (hyx : y = if (tlgAct act = 1 ∨ tlgAct act = -1) ∧ tlgAct act ∈ tlgVis (lineSegment n) (X i) b
      then X i + (if b then -tlgAct act else tlgAct act) else X i) :
    (egoSystem 1 n 2 (Fin 1) k).move adv (fun j => (tlgNode (X j) (hX j), L j)) i act =
      tlgNode y hy := by
  cases act with
  | stay =>
    have h' : y = X i := by rw [hyx, ite_eq_right (by simp [tlgAct])]
    exact tlg_node_congr h'.symm (hX i) hy
  | step δ =>
    show (if h : ∃ w : Fin 1 × Fin n, mNorm (gAx w - gAx (tlgNode (X i) (hX i))) = 1 ∧
          (adv i).fwd (gAx w - gAx (tlgNode (X i) (hX i))) = δ
        then Classical.choose h else tlgNode (X i) (hX i)) = tlgNode y hy
    rw [hadv]
    have key : ∀ w : Fin 1 × Fin n, (mNorm (gAx w - gAx (tlgNode (X i) (hX i))) = 1 ∧
        (tlgFrame b).fwd (gAx w - gAx (tlgNode (X i) (hX i))) = δ) ↔
        (δ.1 = 0 ∧ (δ.2 = 1 ∨ δ.2 = -1) ∧
          ((w.2 : ℕ) : ℤ) = X i + (if b then -δ.2 else δ.2)) := by
      intro w
      obtain ⟨δ1, δ2⟩ := δ
      rw [tlg_gAx, tlg_gAx_node, tlg_disp, tlg_mNorm, tlg_fwd, Prod.mk.injEq]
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
        have hex : ∃ w : Fin 1 × Fin n, mNorm (gAx w - gAx (tlgNode (X i) (hX i))) = 1 ∧
            (tlgFrame b).fwd (gAx w - gAx (tlgNode (X i) (hX i))) = δ :=
          ⟨tlgNode _ hin, (key _).mpr ⟨hδ.1, hδ.2, tlg_node_val _ _⟩⟩
        rw [dite_eq_left hex]
        have hc := (key _).mp (Classical.choose_spec hex)
        apply gAx_injective
        rw [tlg_gAx (Classical.choose hex), tlg_gAx_node y hy, hc.2.2, hyx]
      · have hnv : ¬ ((δ.2 = 1 ∨ δ.2 = -1) ∧ δ.2 ∈ tlgVis (lineSegment n) (X i) b) :=
          fun h => hin h.2.2
        rw [ite_eq_right hnv] at hyx
        have hex : ¬ ∃ w : Fin 1 × Fin n, mNorm (gAx w - gAx (tlgNode (X i) (hX i))) = 1 ∧
            (tlgFrame b).fwd (gAx w - gAx (tlgNode (X i) (hX i))) = δ := by
          rintro ⟨w, hw⟩
          have h3 := ((key w).mp hw).2.2
          have hw2 := w.2.isLt
          apply hin
          rw [← h3]
          simp only [lineSegment, Set.mem_Ico]
          omega
        rw [dite_eq_right hex]
        exact tlg_node_congr hyx.symm _ _
    · have hs : tlgAct (.step δ) = 0 := by simp only [tlgAct, hδ, ↓reduceIte]
      rw [hs, ite_eq_right (by simp)] at hyx
      have hex : ¬ ∃ w : Fin 1 × Fin n, mNorm (gAx w - gAx (tlgNode (X i) (hX i))) = 1 ∧
          (tlgFrame b).fwd (gAx w - gAx (tlgNode (X i) (hX i))) = δ := by
        rintro ⟨w, hw⟩
        have h := (key w).mp hw
        exact hδ ⟨h.1, h.2.1⟩
      rw [dite_eq_right hex]
      exact tlg_node_congr hyx.symm _ _

/-- One grid move of an embedded robot is its line move. -/
private theorem tlg_step {k n : ℕ} (p : EgoProgram 1 1) (X : Fin k → ℤ)
    (hX : ∀ j, X j ∈ lineSegment n) (L : Fin k → Fin 1) (adv : Fin k → GFrame) (b : Bool)
    (i : Fin k) (hadv : adv i = tlgFrame b)
    (hy : tlgTick (lineSegment n) (tlgRule p n) X b i ∈ lineSegment n) :
    (egoSystem 1 n 2 (Fin 1) k).move adv (fun j => (tlgNode (X j) (hX j), L j)) i
      (p.compute 0 ((egoSystem 1 n 2 (Fin 1) k).look adv
        (fun j => (tlgNode (X j) (hX j), L j)) i)).2.2 = tlgNode _ hy := by
  have hv : (egoSystem 1 n 2 (Fin 1) k).look adv (fun j => (tlgNode (X j) (hX j), L j)) i =
      tlgHop (tlgVis (lineSegment n) (X i) b) (tlgCnt (lineSegment n) X (X i) b) :=
    tlg_view X hX L adv b i hadv
  generalize (egoSystem 1 n 2 (Fin 1) k).look adv (fun j => (tlgNode (X j) (hX j), L j)) i = V at hv ⊢
  subst hv
  exact tlg_move X hX L adv b i hadv _ _ hy rfl

/-- The ordinary grid execution of a line run, relabelled along `σ`. -/
noncomputable def tlgExec (p : EgoProgram 1 1) (σ : Fin p.robots ≃ Fin 3) (n : ℕ)
    {start : Fin 3 → ℤ} (run : LineRun (lineSegment n) (tlgRule p n) start) :
    Common.Execution (egoSystem 1 n 2 (Fin 1) p.robots) (p.toAlgorithm 1 n 2) where
  conf t i := ((tlgNode (run.pos t (σ i)) (run.valid t (σ i)), (0 : Fin 1)), (0 : Fin 1))
  sched t := {i | σ i ∈ run.active t}
  adv t i := tlgFrame (run.backward t (σ i))
  step_eq t := by
    funext i
    simp only [Common.step]
    by_cases hi : σ i ∈ run.active t
    · rw [ite_eq_left (show i ∈ {i : Fin p.robots | σ i ∈ run.active t} from hi)]
      refine Prod.ext (Prod.ext ?_ (Subsingleton.elim (α := Fin 1) _ _)) (Subsingleton.elim (α := Fin 1) _ _)
      dsimp only
      have hy : tlgTick (lineSegment n) (tlgRule p n) (fun j => run.pos t (σ j))
          (run.backward t (σ i)) i ∈ lineSegment n := by
        rw [← tlg_tick_relabel σ]
        exact tlf_tick_mem _ _ _ _ _ (run.valid t (σ i))
      have hs := tlg_step p (fun j => run.pos t (σ j)) (fun j => run.valid t (σ j))
        (fun _ => (0 : Fin 1)) (fun j => tlgFrame (run.backward t (σ j))) (run.backward t (σ i)) i
        rfl hy
      refine Eq.trans (tlg_node_congr ?_ (run.valid _ _) hy) hs.symm
      rw [run.step t (σ i), ite_eq_left hi, tlg_tick_relabel σ]
    · rw [ite_eq_right (show i ∉ {i : Fin p.robots | σ i ∈ run.active t} from hi)]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      exact tlg_node_congr (by rw [run.step t (σ i), ite_eq_right hi]) (run.valid _ _) (run.valid _ _)

/-- The one-row adversary defeats every exact-three program with one light and one state. -/
theorem lineGridThree (p : EgoProgram 1 1) (hteam : p.robots = 3) :
    ∃ w : GridRobotInstance,
      ¬ Assumptions.Model.Topology.GridEgo.task parts_grid_async_perpetual_chirality_phi2
        (⟨1, 1, p⟩ : EgoAlgorithm) w := by
  obtain ⟨n, hn, hline⟩ := lineFiniteThree
  let σ : Fin p.robots ≃ Fin 3 := finCongr hteam
  have : Nonempty (Fin p.robots) := ⟨σ.symm 0⟩
  let start : Fin 3 → ℤ := fun i => (((p.initPos 1 n le_rfl hn (σ.symm i)).2 : ℕ) : ℤ)
  have hstart : ∀ i, start i ∈ lineSegment n := by
    intro i
    have := (p.initPos 1 n le_rfl hn (σ.symm i)).2.isLt
    simp only [start, lineSegment, Set.mem_Ico]
    omega
  obtain ⟨run, v, hv, T, hT⟩ := hline (tlgRule p n) start hstart
  refine ⟨⟨1, n, le_rfl, hn, fun _ _ => (0, ⟨0, hn⟩)⟩, fun htask => ?_⟩
  let E := tlgExec p σ n run
  have h0 : E.toRelaxed.conf 0 = Assumptions.Model.Topology.GridEgo.startConfig
      parts_grid_async_perpetual_chirality_phi2.start p
      ⟨1, n, le_rfl, hn, fun _ _ => (0, ⟨0, hn⟩)⟩ 2 := by
    funext i
    refine Prod.ext (Prod.ext ?_ (Subsingleton.elim (α := Fin 1) _ _)) (Subsingleton.elim (α := Fin 1) _ _)
    show tlgNode (run.pos 0 (σ i)) (run.valid 0 (σ i)) = p.initPos 1 n le_rfl hn i
    rw [← tlg_node_eq (p.initPos 1 n le_rfl hn i) (by
      have := (p.initPos 1 n le_rfl hn i).2.isLt
      simp only [lineSegment, Set.mem_Ico]; omega)]
    apply tlg_node_congr
    rw [run.initial]
    simp only [start, Equiv.symm_apply_apply]
  have hfair : E.sched.Fair := by
    intro i t
    obtain ⟨u, hu, hiu⟩ := run.fair (σ i) t
    exact ⟨u, hu, hiu⟩
  have hgoal := htask E.toRelaxed h0
    (And.intro (fun _ _ _ => rfl) (And.intro trivial (And.intro E.noFaults
      (And.intro trivial (And.intro trivial trivial)))))
    (And.intro hfair (fun _ => AsyncRun.of_fair E hfair))
  have hcov := hgoal ⟨∅, fun _ => 0, fun t i _ => E.noFaults t i,
    fun _ hi => absurd hi (Set.notMem_empty _)⟩ (Common.AtMostFaulty.empty 0)
  obtain ⟨t', ht', r, _, hr⟩ := hcov (tlgNode v hv) T
  apply hT t' ht' (σ r)
  have := congrArg (fun w : Fin 1 × Fin n => ((w.2 : ℕ) : ℤ)) hr
  simp only [tlg_node_val] at this
  rw [← tlg_node_val (run.pos t' (σ r)) (run.valid t' (σ r))]
  exact this

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
