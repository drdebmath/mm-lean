module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Thin.Width3Horizontal

@[expose] public section

/-! Supplementary thin-grid case (GR4) of Bramas2026AsyncGrid §4.1: grids of width three (vertical). -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-!
| Source | Lean name | Status |
|---|---|---|
| Supplement to Bramas2026AsyncGrid §2 p. 3 and §4.1 (GR4) | `a1ThinWidth3Vertical` | PROVED (hub task 628; uses `a1ThinWidth3Horizontal`, task #627, proved) |

The vertical case is deduced from the horizontal one (`a1ThinWidth3Horizontal`, task #627) by a
chirality-preserving quarter turn of the grid (`explores_turn`, proved here for all sides, team
sizes and colours). An execution on `b × a` is mapped node by node to one on `a × b` by
`(y, x) ↦ (a - 1 - x, y)`, every frame `f` being replaced by `f` with three more quarter turns;
the replaced frames stay oriented (common chirality), every egocentric view is unchanged, the
moves commute with the turn, and the schedule (fair SSYNC rounds, GR-async) is the same. The
rule is therefore the horizontal one, and the start is the turned horizontal start.
-/

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
/-- The quarter turn of the grid: `b × a` onto `a × b`, `(y, x) ↦ (a - 1 - x, y)`. -/
def gridTurn (a b : ℕ) : Fin b × Fin a ≃ Fin a × Fin b where
  toFun p := (⟨a - 1 - p.2.val, by have := p.2.isLt; omega⟩, p.1)
  invFun q := (q.2, ⟨a - 1 - q.1.val, by have := q.1.isLt; omega⟩)
  left_inv p := Prod.ext rfl (Fin.ext (by have := p.2.isLt; dsimp; omega))
  right_inv q := Prod.ext (Fin.ext (by have := q.1.isLt; dsimp; omega)) rfl

open MobilityMatters.Assemble.GridEgo in
private theorem gridTurn_sub (a b : ℕ) (w v : Fin b × Fin a) :
    gAx (gridTurn a b w) - gAx (gridTurn a b v) = qRot (gAx w - gAx v) := by
  have hw := w.2.isLt
  have hv := v.2.isLt
  change (((a - 1 - w.2.val : ℕ) : ℤ) - ((a - 1 - v.2.val : ℕ) : ℤ),
    (w.1.val : ℤ) - v.1.val) = qRot ((w.1.val : ℤ) - v.1.val, (w.2.val : ℤ) - v.2.val)
  exact Prod.ext (by simp only [qRot]; omega) rfl

open MobilityMatters.Assemble.GridEgo in
/-- The frame that names a turned displacement as the original frame names the displacement. -/
def turnFrame (f : GFrame) : GFrame := ⟨f.turns + 3, f.mirror⟩

open MobilityMatters.Assemble.GridEgo in
private theorem turnFrame_fwd (f : GFrame) (hf : f.Oriented) (d : ℤ × ℤ) :
    (turnFrame f).fwd (qRot d) = f.fwd d := by
  obtain ⟨n, m⟩ := f
  change m = false at hf
  subst hf
  obtain ⟨x, y⟩ := d
  fin_cases n <;>
    simp [turnFrame, GFrame.fwd, qRot, Function.iterate_succ, Fin.add_def]

open MobilityMatters.Assemble.GridEgo in
private theorem mNorm_qRot (d : ℤ × ℤ) : mNorm (qRot d) = mNorm d := by
  obtain ⟨x, y⟩ := d
  simp only [qRot, mNorm, Int.natAbs_neg]
  omega

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
private theorem egoView_turn {a b k c : ℕ} (adv : Fin k → GFrame) (hadv : ∀ i, (adv i).Oriented)
    (cf : Fin k → (Fin b × Fin a) × Fin c) (i : Fin k) :
    egoView a b 2 (fun j => turnFrame (adv j)) (fun j => (gridTurn a b (cf j).1, (cf j).2)) i =
      egoView b a 2 adv cf i := by
  have key (w : Fin b × Fin a) (δ : ℤ × ℤ) :
      (mNorm (gAx (gridTurn a b w) - gAx (gridTurn a b (cf i).1)) ≤ 2 ∧
        (turnFrame (adv i)).fwd (gAx (gridTurn a b w) - gAx (gridTurn a b (cf i).1)) = δ) ↔
      (mNorm (gAx w - gAx (cf i).1) ≤ 2 ∧ (adv i).fwd (gAx w - gAx (cf i).1) = δ) := by
    rw [gridTurn_sub, mNorm_qRot, turnFrame_fwd _ (hadv i)]
  unfold egoView
  congr 1
  · ext δ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨(gridTurn a b).symm w, (key _ δ).mp ?_⟩
      rwa [Equiv.apply_symm_apply]
    · rintro ⟨w, hw⟩
      exact ⟨gridTurn a b w, (key w δ).mpr hw⟩
  · funext δ
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact key (cf j).1 δ

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
private theorem egoMove_turn {a b k c : ℕ} (adv : Fin k → GFrame) (hadv : ∀ i, (adv i).Oriented)
    (cf : Fin k → (Fin b × Fin a) × Fin c) (i : Fin k) (act : RobotAct (ℤ × ℤ)) :
    (egoSystem a b 2 (Fin c) k).move (fun j => turnFrame (adv j))
        (fun j => (gridTurn a b (cf j).1, (cf j).2)) i act =
      gridTurn a b ((egoSystem b a 2 (Fin c) k).move adv cf i act) := by
  cases act with
  | stay => rfl
  | step δ =>
    classical
    change (if h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (gridTurn a b (cf i).1)) = 1 ∧
          (turnFrame (adv i)).fwd (gAx w - gAx (gridTurn a b (cf i).1)) = δ
        then Classical.choose h else gridTurn a b (cf i).1) =
      gridTurn a b (if h : ∃ w : Fin b × Fin a, mNorm (gAx w - gAx (cf i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (cf i).1) = δ
        then Classical.choose h else (cf i).1)
    have key (w : Fin b × Fin a) :
        (mNorm (gAx (gridTurn a b w) - gAx (gridTurn a b (cf i).1)) = 1 ∧
          (turnFrame (adv i)).fwd (gAx (gridTurn a b w) - gAx (gridTurn a b (cf i).1)) = δ) ↔
        (mNorm (gAx w - gAx (cf i).1) = 1 ∧ (adv i).fwd (gAx w - gAx (cf i).1) = δ) := by
      rw [gridTurn_sub, mNorm_qRot, turnFrame_fwd _ (hadv i)]
    by_cases h0 : ∃ w : Fin b × Fin a, mNorm (gAx w - gAx (cf i).1) = 1 ∧
        (adv i).fwd (gAx w - gAx (cf i).1) = δ
    · have h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (gridTurn a b (cf i).1)) = 1 ∧
          (turnFrame (adv i)).fwd (gAx w - gAx (gridTurn a b (cf i).1)) = δ :=
        ⟨gridTurn a b (Classical.choose h0), (key _).mpr (Classical.choose_spec h0)⟩
      rw [dite_eq_left h, dite_eq_left h0]
      have hs := Classical.choose_spec h
      have hs0 := (key _).mpr (Classical.choose_spec h0)
      apply gAx_injective a b
      have := (turnFrame (adv i)).fwd_injective (hs.2.trans hs0.2.symm)
      exact sub_left_inj.mp this
    · have h : ¬∃ w : Fin a × Fin b, mNorm (gAx w - gAx (gridTurn a b (cf i).1)) = 1 ∧
          (turnFrame (adv i)).fwd (gAx w - gAx (gridTurn a b (cf i).1)) = δ := by
        rintro ⟨w, hw⟩
        refine h0 ⟨(gridTurn a b).symm w, (key _).mp ?_⟩
        rwa [Equiv.apply_symm_apply]
      rw [dite_eq_right h, dite_eq_right h0]

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- The configuration of `a × b` that corresponds to one of `b × a`. -/
def turnConf {a b k c : ℕ} (cf : Configuration (egoSystem b a 2 (Fin c) k) (Fin 1)) :
    Configuration (egoSystem a b 2 (Fin c) k) (Fin 1) :=
  fun i => ((gridTurn a b (cf i).1.1, (cf i).1.2), (cf i).2)

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- The algorithm of a rule. -/
noncomputable abbrev ruleAlg (a b k : ℕ) {c : ℕ} (d0 : Fin c) (rule : Rule c) :
    Algorithm (egoSystem a b 2 (Fin c) k) (Fin 1) :=
  { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, rule v) }

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
private theorem step_turn {a b k c : ℕ} (d0 : Fin c) (rule : Rule c) (s : Set (Fin k))
    (adv : Fin k → GFrame) (hadv : ∀ i, (adv i).Oriented)
    (cf : Configuration (egoSystem b a 2 (Fin c) k) (Fin 1)) :
    step (egoSystem a b 2 (Fin c) k) (ruleAlg a b k d0 rule) s
        (fun j => turnFrame (adv j)) (turnConf cf) =
      turnConf (step (egoSystem b a 2 (Fin c) k) (ruleAlg b a k d0 rule) s adv cf) := by
  funext i
  by_cases ha : i ∈ s
  · have hv : (egoSystem a b 2 (Fin c) k).look (fun j => turnFrame (adv j))
        (fun j => (turnConf cf j).1) i =
        (egoSystem b a 2 (Fin c) k).look adv (fun j => (cf j).1) i :=
      egoView_turn adv hadv (fun j => (cf j).1) i
    have hm (act : RobotAct (ℤ × ℤ)) : (egoSystem a b 2 (Fin c) k).move
        (fun j => turnFrame (adv j)) (fun j => (turnConf cf j).1) i act =
        gridTurn a b ((egoSystem b a 2 (Fin c) k).move adv (fun j => (cf j).1) i act) :=
      egoMove_turn adv hadv (fun j => (cf j).1) i act
    have p1 := step_active_position (egoSystem a b 2 (Fin c) k) (ruleAlg a b k d0 rule) s
      (fun j => turnFrame (adv j)) (turnConf cf) ha
    have p2 := step_active_position (egoSystem b a 2 (Fin c) k) (ruleAlg b a k d0 rule) s
      adv cf ha
    have l1 := step_active_light (egoSystem a b 2 (Fin c) k) (ruleAlg a b k d0 rule) s
      (fun j => turnFrame (adv j)) (turnConf cf) ha
    have l2 := step_active_light (egoSystem b a 2 (Fin c) k) (ruleAlg b a k d0 rule) s
      adv cf ha
    have s1 := step_active (egoSystem a b 2 (Fin c) k) (ruleAlg a b k d0 rule) s
      (fun j => turnFrame (adv j)) (turnConf cf) ha
    have s2 := step_active (egoSystem b a 2 (Fin c) k) (ruleAlg b a k d0 rule) s
      adv cf ha
    rw [hv] at p1 l1
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact p1.trans ((hm _).trans (congrArg (gridTurn a b) p2.symm))
    · exact l1.trans l2.symm
    · exact s1.trans s2.symm
  · have i1 := step_inactive (egoSystem a b 2 (Fin c) k) (ruleAlg a b k d0 rule) s
      (fun j => turnFrame (adv j)) (turnConf cf) ha
    have i2 := step_inactive (egoSystem b a 2 (Fin c) k) (ruleAlg b a k d0 rule) s
      adv cf ha
    rw [i1]
    unfold turnConf
    rw [i2]

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
/-- A chirality-preserving quarter turn: a rule exploring `a × b` explores `b × a`. -/
private theorem explores_turn {a b k c : ℕ} (lights : Fin k → Fin c) (d0 : Fin c)
    (start : Fin k → Fin a × Fin b) (rule : Rule c)
    (h : Explores lights d0 start rule) :
    Explores lights d0 (fun i => (gridTurn a b).symm (start i)) rule := by
  intro e h0 hfair hor v T
  let e' : Execution (egoSystem a b 2 (Fin c) k)
      { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, rule v) } :=
    { conf := fun t => turnConf (e.conf t)
      sched := e.sched
      adv := fun t j => turnFrame (e.adv t j)
      step_eq := fun t => by
        rw [e.step_eq t]
        exact (step_turn d0 rule (e.sched t) (e.adv t) (hor t) (e.conf t)).symm }
  have h0' : e'.conf 0 = fun i => ((start i, lights i), 0) := by
    funext i
    change turnConf (e.conf 0) i = _
    simp only [turnConf, h0, Equiv.apply_symm_apply]
    rfl
  have hor' : ∀ t i, (e'.adv t i).Oriented := fun t i => hor t i
  obtain ⟨t, ht, i, hi⟩ := h e' h0' hfair hor' (gridTurn a b v) T
  exact ⟨t, ht, i, (gridTurn a b).injective hi⟩

/-- Four oblivious one-colour robots perpetually explore an a × 3 grid (a ≥ 3). -/
theorem a1ThinWidth3Vertical (a : ℕ) (ha : 3 ≤ a) :
    ∃ (start : Fin 4 → Fin a × Fin 3) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule := by
  obtain ⟨start, rule, h⟩ := a1ThinWidth3Horizontal a ha
  exact ⟨fun i => (gridTurn 3 a).symm (start i), rule, explores_turn _ _ start rule h⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
