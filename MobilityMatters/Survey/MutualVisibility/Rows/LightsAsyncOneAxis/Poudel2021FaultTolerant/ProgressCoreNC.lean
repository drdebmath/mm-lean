module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC
public import MobilityMatters.Survey.MutualVisibility.Shared.PwRuleOff
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Geometry
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressShared

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Algorithms 3-4, f = 0): run facts, order invariant, two-epoch window for `poudelProgNC`

Stub of hub task #1728 (split, 27 Nov 2026, after the restub over `ProgramNC`).  Status: PROVED (on the
`GeometryNC` stubs `destNCσ_ne`, `destNCσ_strip`).

| source | Lean name | status |
|---|---|---|
| the branches of `GeometryNC.gruleNC` | `gruleNC_fst`, `gruleNC_moves`, `gruleNC_stays` | PROVED |
| one event on one robot (colour, snapshot, target, position) | `pf_col_step`, `pf_looked_step`, `pf_moving_step`, `pf_pos_step` | PROVED |
| run invariants: snapshot colour, a `Final` robot targets its own point | `pf_snap`, `pf_finv` | PROVED |
| [Poudel2021FaultTolerant] §2, f = 0: no robot crashes; every robot starts `Off` | `crashed_empty`, `colAt_zero` | PROVED |
| Algorithms 3-4: colours never go back; a `Final` robot never moves; a terminating robot is `Final` | `colour_mono`, `final_stays`, `halts_final` | PROVED |
| a settled non-`Off` robot is strictly South of every `Off` robot | `settled_below` | PROVED |
| two quiet epochs (no colour change, no first termination) mean every robot has terminated | `Quiet`, `quiet_halted` | PROVED |

`colAt r t i`: the colour of robot `i` at time `t`.  `StepRule r`: the *Compute* events of `r`
follow `GeometryNC.gruleNC` (exactly the conclusion of `BridgeNC.compute_gruleNC`).

**Route.**  These are the done pieces `ProgressFacts` (#1759), `ProgressOrder` (#1760) and
`ProgressWindow` (#1761) for `Program.poudelProg`, translated to `poudelProgNC` (`Program.Run` ->
`RunNC`, `RunAdmitted` -> `RunAdmittedNC`, `grule` -> `gruleNC`, `destσ` -> `destNCσ`,
`SafetyDest.destσ_strip` -> `GeometryNC.destNCσ_strip`, `po_dest_ne` -> `GeometryNC.destNCσ_ne`)
and merged into one namespace.  None of their proofs uses more of the destination than the strip
and `destNCσ_ne`.  A complete translation compiles (single core, no errors):
`Lean/ownscratch/lane1/nc/Core.lean` (generator `merge.py` next to it).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight


theorem gruleNC_fst (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    (gruleNC σ p col O).1 = (rule p col O).1 := by
  unfold gruleNC rule
  split_ifs <;> rfl

theorem gruleNC_moves (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3))
    (h : (gruleNC σ p col O).2 ≠ p) :
    col = cOff ∧ (gruleNC σ p col O).1 = cTransit ∧ ¬ blocked p O ∧ endpoint p O ∧
      ((lineL p O).Nonempty ∨ (southL p O).Nonempty) ∧ (gruleNC σ p col O).2 = destNCσ σ p O := by
  by_cases h1 : col = cFinal
  · exfalso; unfold gruleNC at h; rw [ite_eq_left h1] at h; exact h rfl
  by_cases h2 : col = cTransit
  · exfalso; unfold gruleNC at h; rw [ite_eq_right h1, ite_eq_left h2] at h; exact h rfl
  by_cases h3 : blocked p O
  · exfalso; unfold gruleNC at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at h; exact h rfl
  by_cases h4 : ¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty
  · exfalso; unfold gruleNC at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at h; exact h rfl
  by_cases h5 : endpoint p O
  · have hg : gruleNC σ p col O = (cTransit, destNCσ σ p O) := by
      unfold gruleNC
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
    rw [hg]
    refine ⟨pg_off h1 h2, rfl, h3, h5, ?_, rfl⟩
    by_contra hc
    exact h4 ⟨fun hl => hc (Or.inl hl), fun hs => hc (Or.inr hs)⟩
  · exfalso; unfold gruleNC at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5] at h
    exact h rfl

theorem gruleNC_stays (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3))
    (h : ¬ (col = cOff ∧ ¬ blocked p O ∧ endpoint p O ∧
      ((lineL p O).Nonempty ∨ (southL p O).Nonempty))) :
    (gruleNC σ p col O).2 = p := by
  by_contra hne
  obtain ⟨a, -, b, c, d, -⟩ := gruleNC_moves σ p col O hne
  exact h ⟨a, b, c, d⟩






export MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressShared (po_off_min po_stop_ne po_key po_line po_moving_next pf_col_run pf_looked_run pf_moving_run pf_stop_self pf_final_max pw_look pw_keep pw_look_at pw_look_compute pw_rule_transit pw_rule_off pw_comb)


/-- The colour of robot `i` at time `t`. -/
noncomputable def colAt {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (t : ℕ) (i : Fin k) :
    Fin 3 :=
  ((r.state t).conf i).1.2

/-- The *Compute* events of `r` follow `gruleNC` (the conclusion of `BridgeNC.compute_gruleNC`). -/
def StepRule {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) : Prop :=
  ∀ t i a (cf : Fin k → P × Fin 3), r.ev t = .compute i → (r.state t).phase i = .looked a cf →
    (cf i).1 = r.posAt t i ∧
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ ((lineL (cf i).1 (gview cf i)).Nonempty →
        σ = sideS (cf i).1 (gview cf i)) ∧
      ((r.state (t + 1)).conf i).1.2 = (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).1 ∧
      (r.state (t + 1)).phase i =
        .moving (stopPoint (cf i).1 (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).2 τ 1)

/-! ## One event, read on one robot (generic event runs) -/

/-! ## The same, read on the runs of the program -/

/-- One event on the colour of robot `j`. -/
theorem pf_col_step {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (t : ℕ) (j : Fin k) :
    colAt r (t + 1) j = colAt r t j ∨
      (r.ev t = .compute j ∧ ∃ a, ∃ cf : Fin k → P × Fin 3, (r.state t).phase j = .looked a cf) :=
  pf_col_run (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j

/-- One event on the snapshot of robot `j`. -/
theorem pf_looked_step {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (t : ℕ) (j : Fin k)
    (a : (PlaneAlgo.system axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern)).Adv)
    (cf : Fin k → P × Fin 3) (h : (r.state (t + 1)).phase j = .looked a cf) :
    (r.state t).phase j = .looked a cf ∨ cf = (r.state t).seen :=
  pf_looked_run (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j a cf h

/-- One event on the phase of a moving robot `j`. -/
theorem pf_moving_step {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (t : ℕ) (j : Fin k)
    (y : P) (h : (r.state (t + 1)).phase j = .moving y) :
    (r.state t).phase j = .moving y ∨
      (r.ev t = .compute j ∧ ∃ a cf, (r.state t).phase j = .looked a cf) :=
  pf_moving_run (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j y h

/-- One event on the position of robot `j`: it stays, or it is moving to `y` and its new
position is on the segment towards `y` or is `y`. -/
theorem pf_pos_step {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (t : ℕ) (j : Fin k) :
    r.posAt (t + 1) j = r.posAt t j ∨
      ∃ y, (r.state t).phase j = .moving y ∧
        (r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y ∨ r.posAt (t + 1) j = y) :=
  Assemble.PlaneEvents.EState.pos_run
    (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j

/-- A robot whose target (if it moves) is its own position does not move in one event. -/
theorem pf_pos_keep {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (t : ℕ) (j : Fin k)
    (h : ∀ y, (r.state t).phase j = .moving y → y = r.posAt t j) :
    r.posAt (t + 1) j = r.posAt t j := by
  rcases pf_pos_step r t j with h1 | ⟨y, hy, h2 | h2⟩
  · exact h1
  · have hy' := h y hy
    rw [hy', segment_same] at h2
    exact Set.mem_singleton_iff.1 h2
  · rw [h2]
    exact h y hy

/-! ## The run invariants -/

/-- **The colour in a held snapshot is the robot's current colour.** -/
theorem pf_snap {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (hstep : StepRule r) :
    ∀ t i a (cf : Fin k → P × Fin 3), (r.state t).phase i = .looked a cf →
      (cf i).2 = colAt r t i := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    cases h
  | succ t ih =>
    intro i a cf h
    have hcol : colAt r (t + 1) i = colAt r t i := by
      rcases pf_col_step r t i with hc | ⟨hev, a', cf', hph⟩
      · exact hc
      · obtain ⟨-, σ, τ, -, -, -, hmv⟩ := hstep t i a' cf' hev hph
        rw [hmv] at h
        cases h
    rw [hcol]
    rcases pf_looked_step r t i a cf h with h1 | h1
    · exact ih i a cf h1
    · subst h1
      rfl

/-- One event never lowers a colour. -/
theorem pf_col_le {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (hstep : StepRule r)
    (t : ℕ) (i : Fin k) : colAt r t i ≤ colAt r (t + 1) i := by
  rcases pf_col_step r t i with hc | ⟨hev, a, cf, hph⟩
  · rw [hc]
  · obtain ⟨-, σ, τ, -, -, hc, -⟩ := hstep t i a cf hev hph
    have hs := pf_snap r hstep t i a cf hph
    calc colAt r t i = (cf i).2 := hs.symm
      _ ≤ (rule (cf i).1 (cf i).2 (gview cf i)).1 := rule_colour_mono _ _ _
      _ = colAt r (t + 1) i := (hc.trans (gruleNC_fst σ _ _ _)).symm

/-- **A `Final` robot that moves targets its own position.** -/
theorem pf_finv {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (hstep : StepRule r) :
    ∀ t i (y : P), colAt r t i = cFinal → (r.state t).phase i = .moving y → y = r.posAt t i := by
  intro t
  induction t with
  | zero =>
    intro i y _ h
    cases h
  | succ t ih =>
    intro i y hc hm
    rcases pf_moving_step r t i y hm with h1 | ⟨hev, a, cf, hph⟩
    · have hcol : colAt r (t + 1) i = colAt r t i := by
        rcases pf_col_step r t i with hc' | ⟨-, a, cf, hph⟩
        · exact hc'
        · rw [hph] at h1
          cases h1
      have hc0 : colAt r t i = cFinal := by rw [← hcol]; exact hc
      have hy := ih i y hc0 h1
      have hkeep : r.posAt (t + 1) i = r.posAt t i := by
        refine pf_pos_keep r t i (fun y' h' => ?_)
        rw [h1] at h'
        injection h' with h''
        rw [← h'']
        exact hy
      rw [hkeep]
      exact hy
    · obtain ⟨hp, σ, τ, -, -, hc', hmv⟩ := hstep t i a cf hev hph
      rw [hmv] at hm
      injection hm with hy
      have hg1 : (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).1 = cFinal := hc'.symm.trans hc
      have hg2 : (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).2 = (cf i).1 := by
        by_contra hne
        have h3 := (gruleNC_moves σ _ _ _ hne).2.1
        rw [hg1] at h3
        exact absurd h3 (by decide)
      have hkeep : r.posAt (t + 1) i = r.posAt t i := by
        refine pf_pos_keep r t i (fun y' h' => ?_)
        rw [hph] at h'
        cases h'
      rw [← hy, hg2, pf_stop_self, hp, hkeep]

/-! ## The five facts -/

/-- **No robot crashes** (the no-fault budget is `0`). -/
theorem crashed_empty {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) : d.crashed = ∅ := by
  obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
  have hc : d.crashed.ncard ≤ 0 := hcard
  exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)

/-- **Every robot starts `Off`.** -/
theorem colAt_zero {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (i : Fin k) : colAt r 0 i = cOff := by
  obtain ⟨h0, -⟩ := hadm
  unfold colAt
  show (r.c₀ i).1.2 = cOff
  rw [h0]
  rfl

/-- **Colours never decrease** (`Off < Transit < Final`). -/
theorem colour_mono {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) {t t' : ℕ} (h : t ≤ t') (i : Fin k) :
    colAt r t i ≤ colAt r t' i := by
  have _h := hadm
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (pf_col_le r hstep _ i)

/-- **A `Final` robot never moves again.** -/
theorem final_stays {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) {t t' : ℕ} (h : t ≤ t') (i : Fin k)
    (hf : colAt r t i = cFinal) : r.posAt t' i = r.posAt t i := by
  have hfin : ∀ m, t ≤ m → colAt r m i = cFinal := by
    intro m hm
    have h2 := colour_mono inst r d hadm hstep hm i
    rw [hf] at h2
    exact pf_final_max h2
  induction h with
  | refl => rfl
  | @step m hle ih =>
    exact (pf_pos_keep r m i (fun y hy => pf_finv r hstep m i y (hfin m hle) hy)).trans ih

/-- **A terminating robot is `Final`.** -/
theorem halts_final {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) {t : ℕ} {i : Fin k} (hh : r.HaltsAt t i) :
    colAt r t i = cFinal := by
  have _h := hadm
  obtain ⟨-, -, a, cf, hph, hhalt⟩ := hh
  have h3 : (some (cf i).2 : Option (Fin 3)) = some cFinal := of_decide_eq_true hhalt
  rw [← pf_snap r hstep t i a cf hph]
  exact Option.some.inj h3






/-! ## Small facts -/

/-- A robot `Off` at time `t` was `Off` at every earlier time. -/
theorem po_off_before {k : ℕ} (inst : PlaneInstance k)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) {s t : ℕ}
    (hst : s ≤ t) {j : Fin k} (h : colAt r t j = cOff) : colAt r s j = cOff := by
  have h2 := colour_mono inst r d hadm hstep hst j
  rw [h] at h2
  exact po_off_min h2

/-- Every robot starts at its start position. -/
theorem po_pos_zero {k : ℕ} (inst : PlaneInstance k)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (j : Fin k) :
    r.posAt 0 j = inst.start j := by
  obtain ⟨h0, -⟩ := hadm
  show (r.c₀ j).1.1 = _
  rw [h0]
  rfl

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest in
/-- The destination of a move is not the start point. -/
theorem po_dest_ne (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) : destNCσ σ p O ≠ p := by
  intro h
  have h1 : destNCσ σ p O 1 = p 1 := by rw [h]
  exact GeometryNC.destNCσ_ne σ p O h

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest in
/-- **The branches of `gruleNC` for an `Off` robot that changes colour**: it is not blocked, and it
either turns `Final` in place (no robot seen on its line or South) or moves to `destNCσ`. -/
theorem po_grule_off (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) (h : (gruleNC σ p cOff O).1 ≠ cOff) :
    ¬ blocked p O ∧ (((gruleNC σ p cOff O).2 = p ∧ ¬ (lineL p O).Nonempty ∧
      ¬ (southL p O).Nonempty) ∨ (gruleNC σ p cOff O).2 = destNCσ σ p O) := by
  have h1 : ¬ cOff = cFinal := by decide
  have h2 : ¬ cOff = cTransit := by decide
  unfold gruleNC at h ⊢
  rw [ite_eq_right h1, ite_eq_right h2] at h ⊢
  by_cases hb : blocked p O
  · rw [ite_eq_left hb] at h
    exact (h rfl).elim
  · rw [ite_eq_right hb] at h ⊢
    refine ⟨hb, ?_⟩
    by_cases hn : ¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty
    · rw [ite_eq_left hn]
      exact Or.inl ⟨rfl, hn⟩
    · rw [ite_eq_right hn] at h ⊢
      by_cases he : endpoint p O
      · rw [ite_eq_left he]
        exact Or.inr rfl
      · rw [ite_eq_right he] at h
        exact (h rfl).elim

/-! ## Events -/

/-- The same, on the runs of the program. -/
theorem po_moving_next_run {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst)
    (t : ℕ) (j : Fin k) (y0 : P) (h : (r.state t).phase j = .moving y0) :
    (r.state (t + 1)).phase j = .moving y0 ∨ r.posAt (t + 1) j = y0 :=
  po_moving_next (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j y0 h

/-- **A held snapshot is the configuration at an earlier time.** -/
theorem po_snapshot {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) :
    ∀ t i a (cf : Fin k → P × Fin 3), (r.state t).phase i = .looked a cf →
      ∃ s < t, cf = (r.state s).seen := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    cases h
  | succ t ih =>
    intro i a cf h
    rcases pf_looked_step r t i a cf h with h1 | h1
    · obtain ⟨s, hs, hcf⟩ := ih i a cf h1
      exact ⟨s, by omega, hcf⟩
    · exact ⟨t, by omega, h1⟩

/-! ## The invariant -/

/-- The order invariant at time `t`, with its two companions. -/
def POInv {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst)
    (t : ℕ) : Prop :=
  (∀ j, colAt r t j = cOff → r.posAt t j = inst.start j ∧
    ∀ y : P, (r.state t).phase j = .moving y → y = r.posAt t j) ∧
  (∀ i j, colAt r t i ≠ cOff → colAt r t j = cOff →
    (∀ y : P, (r.state t).phase i = .moving y → y = r.posAt t i) →
      r.posAt t i 1 < r.posAt t j 1) ∧
  (∀ i j (y : P), colAt r t i ≠ cOff → colAt r t j = cOff →
    (r.state t).phase i = .moving y → y 1 < r.posAt t j 1)

/-- The invariant at time `0`: every robot is `Off`, at its start, waiting. -/
theorem po_base {k : ℕ} (inst : PlaneInstance k)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) : POInv r 0 := by
  unfold POInv
  refine ⟨fun j _ => ⟨po_pos_zero inst r d hadm j, fun y hy => by cases hy⟩,
    fun i j hi _ _ => absurd (colAt_zero inst r d hadm i) hi,
    fun i j y hi _ _ => absurd (colAt_zero inst r d hadm i) hi⟩

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight in
/-- **One event keeps the invariant** (given it at every earlier time). -/
theorem po_step {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) (t : ℕ)
    (H : ∀ s, s ≤ t → POInv r s) : POInv r (t + 1) := by
  obtain ⟨Ot, It, Jt⟩ := H t le_rfl
  have hOff : ∀ j, colAt r (t + 1) j = cOff → colAt r t j = cOff :=
    fun j hj => po_off_before inst r d hadm hstep (Nat.le_succ t) hj
  -- `Off` robots stay at their start and target their own position
  have Ot1 : ∀ j, colAt r (t + 1) j = cOff → r.posAt (t + 1) j = inst.start j ∧
      ∀ y : P, (r.state (t + 1)).phase j = .moving y → y = r.posAt (t + 1) j := by
    intro j hj
    have hj0 := hOff j hj
    obtain ⟨hpos, hmv⟩ := Ot j hj0
    have hkeep : r.posAt (t + 1) j = r.posAt t j := pf_pos_keep r t j hmv
    refine ⟨hkeep.trans hpos, fun y hy => ?_⟩
    rw [hkeep]
    rcases pf_moving_step r t j y hy with h1 | ⟨hev, a, cf, hph⟩
    · exact hmv y h1
    · obtain ⟨hp, σ, τ, -, -, hc, hm⟩ := hstep t j a cf hev hph
      rw [hm] at hy
      injection hy with hy'
      have hg : (gruleNC σ (cf j).1 (cf j).2 (gview cf j)).2 = (cf j).1 := by
        by_contra hne
        have h3 := (gruleNC_moves σ _ _ _ hne).2.1
        have h4 : (gruleNC σ (cf j).1 (cf j).2 (gview cf j)).1 = cOff := hc.symm.trans hj
        rw [h4] at h3
        exact absurd h3 (by decide)
      rw [← hy', hg, pf_stop_self, hp]
  -- the order facts for a non-`Off` robot `i` and an `Off` robot `j`
  have IJ : ∀ i j, colAt r (t + 1) i ≠ cOff → colAt r (t + 1) j = cOff →
      ((∀ y : P, (r.state (t + 1)).phase i = .moving y → y = r.posAt (t + 1) i) →
        r.posAt (t + 1) i 1 < r.posAt (t + 1) j 1) ∧
      (∀ y : P, (r.state (t + 1)).phase i = .moving y → y 1 < r.posAt (t + 1) j 1) := by
    intro i j hi hj
    have hj0 := hOff j hj
    have hposj : r.posAt (t + 1) j = r.posAt t j := pf_pos_keep r t j (Ot j hj0).2
    rw [hposj]
    by_cases hcomp : r.ev t = .compute i ∧
        ∃ a, ∃ cf : Fin k → P × Fin 3, (r.state t).phase i = .looked a cf
    · obtain ⟨hev, a, cf, hph⟩ := hcomp
      obtain ⟨hp, σ, τ, -, -, hc, hm⟩ := hstep t i a cf hev hph
      have hkeep : r.posAt (t + 1) i = r.posAt t i :=
        pf_pos_keep r t i (fun y hy => by rw [hph] at hy; cases hy)
      have hcol := pf_snap r hstep t i a cf hph
      rw [hkeep]
      by_cases hio : (cf i).2 = cOff
      · -- `i` was `Off` at its *Look*: a fresh decision
        obtain ⟨s, hst, hcf⟩ := po_snapshot r t i a cf hph
        obtain ⟨Os, Is, -⟩ := H s hst.le
        have hjs : colAt r s j = cOff := po_off_before inst r d hadm hstep (by omega) hj
        have hcis : (cf i).2 = colAt r s i := by rw [hcf]; rfl
        have his : colAt r s i = cOff := hcis.symm.trans hio
        have hcjs : (cf j).1 = r.posAt s j := by rw [hcf]; rfl
        have hcis1 : (cf i).1 = r.posAt s i := by rw [hcf]; rfl
        have hpj : r.posAt s j = r.posAt t j := (Os j hjs).1.trans (Ot j hj0).1.symm
        rw [hio] at hc hm
        have hcolne : (gruleNC σ (cf i).1 cOff (gview cf i)).1 ≠ cOff := fun h => hi (hc.trans h)
        obtain ⟨hnb, hbr⟩ := po_grule_off σ (cf i).1 (gview cf i) hcolne
        -- no `Off` robot is South of `i` at its *Look*
        have hKC : (cf i).1 1 ≤ (cf j).1 1 := by
          by_contra hlt
          obtain ⟨m, hmF, -, hjm⟩ := po_key cf i j hnb (not_le.1 hlt)
          have hcm2 : (cf m).2 = colAt r s m := by rw [hcf]; rfl
          have hms : colAt r s m = cFinal := hcm2.symm.trans hmF
          have hset : ∀ y : P, (r.state s).phase m = .moving y → y = r.posAt s m :=
            fun y hy => pf_finv r hstep s m y hms hy
          have hlt2 := Is m j (by rw [hms]; decide) hjs hset
          have hcm : (cf m).1 = r.posAt s m := by rw [hcf]; rfl
          rw [hcjs, hcm] at hjm
          linarith
        have hKC' : r.posAt t i 1 ≤ r.posAt t j 1 := by
          rw [← hp, ← hpj, ← hcjs]
          exact hKC
        rcases hbr with ⟨hg, hnl, -⟩ | hg
        · -- `i` turns `Final` where it stands
          have hstrict : r.posAt t i 1 < r.posAt t j 1 := by
            rcases lt_or_eq_of_le hKC' with h | h
            · exact h
            · exfalso
              have hij : i ≠ j := by
                rintro rfl
                exact hi hj
              have hne : (cf j).1 ≠ (cf i).1 := by
                rw [hcjs, hcis1, (Os j hjs).1, (Os i his).1]
                exact fun h' => hij (hinj h').symm
              apply po_line cf i j hnl ?_ hne
              rw [hcjs, hpj, hp]
              exact h.symm
          refine ⟨fun _ => hstrict, fun y hy => ?_⟩
          rw [hm] at hy
          injection hy with hy'
          rw [← hy', hg, pf_stop_self, hp]
          exact hstrict
        · -- `i` turns `Transit` and moves down
          have hy_ne : ∀ y : P, (r.state (t + 1)).phase i = .moving y →
              y ≠ r.posAt t i ∧ y 1 < r.posAt t j 1 := by
            intro y hy
            rw [hm] at hy
            injection hy with hy'
            have hseg : y ∈ segment ℝ (cf i).1 (destNCσ σ (cf i).1 (gview cf i)) := by
              rw [← hy', hg]
              exact stopPoint_mem_segment _ _ _ _
            have hyp : y ≠ (cf i).1 := by
              intro h
              rw [← hy', hg] at h
              exact po_dest_ne σ _ _ (po_stop_ne h)
            have hlow := (GeometryNC.destNCσ_strip σ (cf i).1 (gview cf i) y hseg hyp).1
            rw [hp] at hyp hlow
            exact ⟨hyp, lt_of_lt_of_le hlow hKC'⟩
          refine ⟨fun hset => ?_, fun y hy => (hy_ne y hy).2⟩
          exfalso
          exact (hy_ne _ hm).1 (hset _ hm)
      · -- `i` was not `Off`: it stays where it is
        have hiT : colAt r t i ≠ cOff := by
          rw [← hcol]
          exact hio
        have hg : (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).2 = (cf i).1 := by
          by_contra hne
          exact hio (gruleNC_moves σ _ _ _ hne).1
        have hlt : r.posAt t i 1 < r.posAt t j 1 :=
          It i j hiT hj0 (fun y hy => by rw [hph] at hy; cases hy)
        refine ⟨fun _ => hlt, fun y hy => ?_⟩
        rw [hm] at hy
        injection hy with hy'
        rw [← hy', hg, pf_stop_self, hp]
        exact hlt
    · -- no *Compute* of `i`
      have hcol : colAt r (t + 1) i = colAt r t i := by
        rcases pf_col_step r t i with h | ⟨hev, a, cf, hph⟩
        · exact h
        · exact (hcomp ⟨hev, a, cf, hph⟩).elim
      have hiT : colAt r t i ≠ cOff := by
        rw [← hcol]
        exact hi
      have hJ : ∀ y : P, (r.state (t + 1)).phase i = .moving y → y 1 < r.posAt t j 1 := by
        intro y hy
        rcases pf_moving_step r t i y hy with h1 | ⟨hev, a, cf, hph⟩
        · exact Jt i j y hiT hj0 h1
        · exact (hcomp ⟨hev, a, cf, hph⟩).elim
      refine ⟨fun hset => ?_, hJ⟩
      by_cases hmv : ∃ y0 : P, (r.state t).phase i = .moving y0
      · obtain ⟨y0, hy0⟩ := hmv
        have hlt := Jt i j y0 hiT hj0 hy0
        rcases po_moving_next_run r t i y0 hy0 with h1 | h1
        · rw [← hset y0 h1]
          exact hlt
        · rw [h1]
          exact hlt
      · have hkeep : r.posAt (t + 1) i = r.posAt t i :=
          pf_pos_keep r t i (fun y hy => (hmv ⟨y, hy⟩).elim)
        rw [hkeep]
        exact It i j hiT hj0 (fun y hy => (hmv ⟨y, hy⟩).elim)
  unfold POInv
  exact ⟨Ot1, fun i j hi hj hset => (IJ i j hi hj).1 hset,
    fun i j y hi hj hy => (IJ i j hi hj).2 y hy⟩

/-- **The invariant holds at every time.** -/
theorem po_all {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) :
    ∀ t, POInv r t := by
  have key : ∀ t, ∀ s, s ≤ t → POInv r s := by
    intro t
    induction t with
    | zero =>
      intro s hs
      have hs0 : s = 0 := by omega
      subst hs0
      exact po_base inst r d hadm
    | succ t ih =>
      intro s hs
      rcases Nat.lt_or_ge s (t + 1) with h | h
      · exact ih s (by omega)
      · have hs1 : s = t + 1 := by omega
        subst hs1
        exact po_step inst hinj r d hadm hstep t ih
  exact fun t => key t t le_rfl

/-- **Settled robots are strictly South of every `Off` robot.** -/
theorem settled_below {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) :
    ∀ t i j, colAt r t i ≠ cOff → colAt r t j = cOff →
      (∀ y : P, (r.state t).phase i = .moving y → y = r.posAt t i) →
        r.posAt t i 1 < r.posAt t j 1 := by
  intro t i j hi hj hset
  exact (po_all inst hinj r d hadm hstep t).2.1 i j hi hj hset






/-- No robot changes colour or terminates for the first time at the times `s, …, u - 1`. -/
def Quiet {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (s u : ℕ) : Prop :=
  ∀ t, s ≤ t → t < u → ∀ i, colAt r (t + 1) i = colAt r t i ∧
    (r.HaltsAt t i → ∃ t' < t, r.HaltsAt t' i)

/-! ## Events -/

/-! ## The rule on a static configuration -/

/-! ## Two quiet epochs -/

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight in
/-- The proof of `quiet_halted`. -/
theorem pw_quiet_halted {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r)
    {s u : ℕ} (hep : r.EpochsOn d.crashedᶜ 2 s u) (hq : Quiet r s u) :
    ∀ i, ∃ t < s, r.HaltsAt t i := by
  classical
  have hcr := crashed_empty inst r d hadm
  have hmem : ∀ j, j ∈ d.crashedᶜ := by
    intro j
    rw [hcr]
    simp
  obtain ⟨u1, ⟨hsu1, he1⟩, u2, ⟨hu12, he2⟩, hu2u0⟩ := hep
  have hu2u : u2 ≤ u := hu2u0
  -- a termination inside the window had an earlier one before it
  have hHd : ∀ i t, t < u → r.HaltsAt t i → ∃ t' < s, r.HaltsAt t' i := by
    intro i t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht hh
      by_cases hts : t < s
      · exact ⟨t, hts, hh⟩
      · obtain ⟨t', ht', hh'⟩ := (hq t (by omega) ht i).2 hh
        exact ih t' ht' (by omega) hh'
  by_contra hnot
  have hex : ∃ i, ¬ ∃ t < s, r.HaltsAt t i := by
    by_contra h
    exact hnot (fun i => by
      by_contra hi
      exact h ⟨i, hi⟩)
  obtain ⟨i0, hi0⟩ := hex
  -- colours are constant on the window
  have hcolc : ∀ t, s ≤ t → t ≤ u → ∀ j, colAt r t j = colAt r s j := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _ j; rfl
    | succ t ht ih =>
      intro htu j
      exact (hq t ht (by omega) j).1.trans (ih (by omega) j)
  -- the robots not yet terminated look and complete a cycle in each epoch
  have hep1 : ∀ j, ¬ (∃ t < s, r.HaltsAt t j) →
      ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u1 ∧ r.Looks a j ∧ r.Completes b j := by
    intro j hj
    rcases he1 j (hmem j) with ⟨t, ht, hh⟩ | h
    · exact (hj (hHd j t (by omega) hh)).elim
    · exact h
  have hep2 : ∀ j, ¬ (∃ t < s, r.HaltsAt t j) →
      ∃ a b, u1 ≤ a ∧ a ≤ b ∧ b < u2 ∧ r.Looks a j ∧ r.Completes b j := by
    intro j hj
    rcases he2 j (hmem j) with ⟨t, ht, hh⟩ | h
    · exact (hj (hHd j t (by omega) hh)).elim
    · exact h
  -- every robot is still from `u1` to `u`, and settled at `u1`
  have hstat : ∀ j, (∀ t, u1 ≤ t → t ≤ u → r.posAt t j = r.posAt u1 j) ∧
      (∀ y : P, (r.state u1).phase j = .moving y → y = r.posAt u1 j) := by
    intro j
    by_cases hj : ∃ t < s, r.HaltsAt t j
    · obtain ⟨th, hth, hh⟩ := hj
      have hF : colAt r u1 j = cFinal := by
        have h1 := halts_final inst r d hadm hstep hh
        have h2 := colour_mono inst r d hadm hstep (show th ≤ u1 by omega) j
        rw [h1] at h2
        exact pf_final_max h2
      exact ⟨fun t ht _ => final_stays inst r d hadm hstep ht j hF,
        fun y hy => pf_finv r hstep u1 j y hF hy⟩
    · obtain ⟨a1, b1, ha1, hab1, hb1, hl1, -⟩ := hep1 j hj
      have TI : ∀ t, a1 + 1 ≤ t → t ≤ u →
          ∀ y : P, (r.state t).phase j = .moving y → y = r.posAt t j := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          intro _ y hy
          rw [pw_look_at r hl1] at hy
          cases hy
        | succ t ht ih =>
          intro htu y hy
          have IH := ih (by omega)
          rcases pf_moving_step r t j y hy with h1 | ⟨hev, a, cf, hph⟩
          · rw [pf_pos_keep r t j IH]
            exact IH y h1
          · obtain ⟨hp, σ, τ, -, -, hc, hm⟩ := hstep t j a cf hev hph
            have hcol := pf_snap r hstep t j a cf hph
            have hq1 := (hq t (by omega) (by omega) j).1
            have hg1 : (gruleNC σ (cf j).1 (cf j).2 (gview cf j)).1 = (cf j).2 :=
              hc.symm.trans (hq1.trans hcol.symm)
            have hg : (gruleNC σ (cf j).1 (cf j).2 (gview cf j)).2 = (cf j).1 := by
              by_contra hne
              obtain ⟨hoff, htr, -⟩ := gruleNC_moves σ _ _ _ hne
              rw [hg1, hoff] at htr
              exact absurd htr (by decide)
            rw [hm] at hy
            injection hy with hy'
            have hkeep : r.posAt (t + 1) j = r.posAt t j :=
              pf_pos_keep r t j (fun y' h' => by rw [hph] at h'; cases h')
            rw [← hy', hg, pf_stop_self, hp, hkeep]
      refine ⟨?_, TI u1 (by omega) (by omega)⟩
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; rfl
      | succ t ht ih =>
        intro htu
        rw [pf_pos_keep r t j (TI t (by omega) (by omega))]
        exact ih (by omega)
  -- the static configuration
  obtain ⟨C, hC⟩ : ∃ C : Fin k → P × Fin 3, (r.state u1).seen = C := ⟨_, rfl⟩
  have hseen : ∀ t, u1 ≤ t → t ≤ u → (r.state t).seen = C := by
    intro t ht htu
    rw [← hC]
    funext j
    exact Prod.ext ((hstat j).1 t ht htu)
      ((hcolc t (by omega) htu j).trans (hcolc u1 (by omega) (by omega) j).symm)
  have hCpos : ∀ j, (C j).1 = r.posAt u1 j := fun j => by rw [← hC]; rfl
  have hCcol : ∀ j, (C j).2 = colAt r u1 j := fun j => by rw [← hC]; rfl
  have hord : ∀ i j, (C i).2 ≠ cOff → (C j).2 = cOff → (C i).1 1 < (C j).1 1 := by
    intro i j hi hj
    rw [hCpos, hCpos]
    rw [hCcol] at hi hj
    exact settled_below inst hinj r d hadm hstep u1 i j hi hj (hstat i).2
  -- the *Compute* of the second epoch, on the static configuration
  have hcomp2 : ∀ j, ¬ (∃ t < s, r.HaltsAt t j) →
      (C j).2 ≠ cFinal ∧ (rule (C j).1 (C j).2 (gview C j)).1 = (C j).2 := by
    intro j hj
    obtain ⟨a2, b2, ha2, hab2, hb2, hl2, hc2⟩ := hep2 j hj
    obtain ⟨c, hac, hcb, hev, hph⟩ := pw_look_compute r hl2 hab2 hc2
    rw [hseen a2 (by omega) (by omega)] at hph
    refine ⟨fun hF => hj (hHd j c (by omega) ⟨rfl, hev, r.adv a2, C, hph, ?_⟩), ?_⟩
    · exact decide_eq_true (show (some (C j).2 : Option (Fin 3)) = some cFinal by rw [hF])
    · obtain ⟨-, σ, τ, -, -, hc, -⟩ := hstep c j (r.adv a2) C hev hph
      have h1 : colAt r (c + 1) j = colAt r u1 j :=
        (hcolc (c + 1) (by omega) (by omega) j).trans (hcolc u1 (by omega) (by omega) j).symm
      exact (gruleNC_fst σ _ _ _).symm.trans (hc.symm.trans (h1.trans (hCcol j).symm))
  have hrule : ∀ j, (C j).2 ≠ cFinal → (rule (C j).1 (C j).2 (gview C j)).1 = (C j).2 := by
    intro j hj
    by_cases hh : ∃ t < s, r.HaltsAt t j
    · exfalso
      apply hj
      rw [hCcol]
      obtain ⟨th, hth, hh'⟩ := hh
      have h1 := halts_final inst r d hadm hstep hh'
      have h2 := colour_mono inst r d hadm hstep (show th ≤ u1 by omega) j
      rw [h1] at h2
      exact pf_final_max h2
    · exact (hcomp2 j hh).2
  exact pw_comb C hord hrule ⟨i0, (hcomp2 i0 hi0).1⟩

/-- **Two quiet epochs: every robot has terminated before them.** -/
theorem quiet_halted {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC.RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r)
    {s u : ℕ} (hep : r.EpochsOn d.crashedᶜ 2 s u) (hq : Quiet r s u) :
    ∀ i, ∃ t < s, r.HaltsAt t i := by
  exact pw_quiet_halted inst hinj r d hadm hstep hep hq


end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
