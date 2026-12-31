module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressShared

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0): facts of the event runs

Stub of hub task #1728 (split), proved in hub task #1759.  Status: PROVED.

| source | Lean name | status |
| --- | --- | --- |
| [Poudel2021FaultTolerant] §2 model, f = 0: no robot crashes | `crashed_empty` | PROVED |
| [Poudel2021FaultTolerant] Algorithm 3: every robot starts `Off` | `colAt_zero` | PROVED |
| [Poudel2021FaultTolerant] Algorithms 3-4: colours never go back (`Off < Transit < Final`) | `colour_mono` | PROVED |
| [Poudel2021FaultTolerant] Algorithm 4: a `Final` robot never moves again | `final_stays` | PROVED |
| [Poudel2021FaultTolerant] Thm 1.1 (termination): a terminating robot is `Final` | `halts_final` | PROVED |

Shared by the progress pieces (and usable by the safety pieces).  `colAt r t i`: the colour of
robot `i` at time `t`.  `StepRule r`: the *Compute* events of `r` follow the global rule
`SafetyDest.grule` (exactly the conclusion of `SafetyStep.compute_grule`).  The facts, read off
the event semantics (`Assemble.PlaneEvents.EState.run`: *Look* stores `s.seen`, colours change
only at a *Compute*, *progress*/*arrive* move along the segment to the target) and the branches of
`grule` (`grule_moves`, `grule_stays`, `grule_fst`, `Program.rule_colour_mono`): no robot crashes
(no-fault budget `0`); every robot starts `Off`; colours never decrease; a `Final` robot never
moves again (it turned `Final` at a *Compute* whose target is its own position); a terminating
robot is `Final` (`halt` reads `ownLight = Final` from its snapshot).

Moved to `ProgressShared` (re-exported here, also by `ProgressCoreNC`): `pw_look`, `pw_keep`, `pw_look_at`, `pw_look_compute`, `pw_rule_transit`, `pw_rule_off`, `pw_comb`.

Helpers: one event read on one robot (`pf_col_run`: the colour changes only at the robot's own
*Compute*; `pf_looked_run`: a held snapshot is the old one or the current configuration;
`pf_moving_run`: a moving robot was moving to the same target or has just computed), the two
run invariants `pf_snap` (the colour in a held snapshot is the robot's current colour) and
`pf_finv` (a `Final` robot that moves targets its own position), and `pf_pos_keep` (a robot whose
target is its own position does not move in one event).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

export MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressShared (pf_col_run pf_looked_run pf_moving_run pf_stop_self pf_final_max pw_look pw_keep pw_look_at pw_look_compute pw_rule_transit pw_rule_off pw_comb)

/-- The colour of robot `i` at time `t`. -/
noncomputable def colAt {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (t : ℕ) (i : Fin k) :
    Fin 3 :=
  ((r.state t).conf i).1.2

/-- The *Compute* events of `r` follow `grule` (the conclusion of `SafetyStep.compute_grule`). -/
def StepRule {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) : Prop :=
  ∀ t i a (cf : Fin k → P × Fin 3), r.ev t = .compute i → (r.state t).phase i = .looked a cf →
    (cf i).1 = r.posAt t i ∧
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ ((lineL (cf i).1 (gview cf i)).Nonempty →
        σ = sideS (cf i).1 (gview cf i)) ∧
      ((r.state (t + 1)).conf i).1.2 = (grule σ (cf i).1 (cf i).2 (gview cf i)).1 ∧
      (r.state (t + 1)).phase i =
        .moving (stopPoint (cf i).1 (grule σ (cf i).1 (cf i).2 (gview cf i)).2 τ 1)

/-! ## One event, read on one robot (generic event runs) -/

/-! ## The same, read on the runs of the program -/

/-- One event on the colour of robot `j`. -/
theorem pf_col_step {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (t : ℕ) (j : Fin k) :
    colAt r (t + 1) j = colAt r t j ∨
      (r.ev t = .compute j ∧ ∃ a, ∃ cf : Fin k → P × Fin 3, (r.state t).phase j = .looked a cf) :=
  pf_col_run (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j

/-- One event on the snapshot of robot `j`. -/
theorem pf_looked_step {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (t : ℕ) (j : Fin k)
    (a : (PlaneAlgo.system axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern)).Adv)
    (cf : Fin k → P × Fin 3) (h : (r.state (t + 1)).phase j = .looked a cf) :
    (r.state t).phase j = .looked a cf ∨ cf = (r.state t).seen :=
  pf_looked_run (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j a cf h

/-- One event on the phase of a moving robot `j`. -/
theorem pf_moving_step {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (t : ℕ) (j : Fin k)
    (y : P) (h : (r.state (t + 1)).phase j = .moving y) :
    (r.state t).phase j = .moving y ∨
      (r.ev t = .compute j ∧ ∃ a cf, (r.state t).phase j = .looked a cf) :=
  pf_moving_run (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j y h

/-- One event on the position of robot `j`: it stays, or it is moving to `y` and its new
position is on the segment towards `y` or is `y`. -/
theorem pf_pos_step {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (t : ℕ) (j : Fin k) :
    r.posAt (t + 1) j = r.posAt t j ∨
      ∃ y, (r.state t).phase j = .moving y ∧
        (r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y ∨ r.posAt (t + 1) j = y) :=
  Assemble.PlaneEvents.EState.pos_run
    (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j

/-- A robot whose target (if it moves) is its own position does not move in one event. -/
theorem pf_pos_keep {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (t : ℕ) (j : Fin k)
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
theorem pf_snap {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (hstep : StepRule r) :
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
theorem pf_col_le {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (hstep : StepRule r)
    (t : ℕ) (i : Fin k) : colAt r t i ≤ colAt r (t + 1) i := by
  rcases pf_col_step r t i with hc | ⟨hev, a, cf, hph⟩
  · rw [hc]
  · obtain ⟨-, σ, τ, -, -, hc, -⟩ := hstep t i a cf hev hph
    have hs := pf_snap r hstep t i a cf hph
    calc colAt r t i = (cf i).2 := hs.symm
      _ ≤ (rule (cf i).1 (cf i).2 (gview cf i)).1 := rule_colour_mono _ _ _
      _ = colAt r (t + 1) i := (hc.trans (grule_fst σ _ _ _)).symm

/-- **A `Final` robot that moves targets its own position.** -/
theorem pf_finv {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (hstep : StepRule r) :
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
      have hg1 : (grule σ (cf i).1 (cf i).2 (gview cf i)).1 = cFinal := hc'.symm.trans hc
      have hg2 : (grule σ (cf i).1 (cf i).2 (gview cf i)).2 = (cf i).1 := by
        by_contra hne
        have h3 := (grule_moves σ _ _ _ hne).2.1
        rw [hg1] at h3
        exact absurd h3 (by decide)
      have hkeep : r.posAt (t + 1) i = r.posAt t i := by
        refine pf_pos_keep r t i (fun y' h' => ?_)
        rw [hph] at h'
        cases h'
      rw [← hy, hg2, pf_stop_self, hp, hkeep]

/-! ## The five facts -/

/-- **No robot crashes** (the no-fault budget is `0`). -/
theorem crashed_empty {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted inst r d) : d.crashed = ∅ := by
  obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
  have hc : d.crashed.ncard ≤ 0 := hcard
  exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)

/-- **Every robot starts `Off`.** -/
theorem colAt_zero {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted inst r d) (i : Fin k) : colAt r 0 i = cOff := by
  obtain ⟨h0, -⟩ := hadm
  unfold colAt
  show (r.c₀ i).1.2 = cOff
  rw [h0]
  rfl

/-- **Colours never decrease** (`Off < Transit < Final`). -/
theorem colour_mono {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted inst r d) (hstep : StepRule r) {t t' : ℕ} (h : t ≤ t') (i : Fin k) :
    colAt r t i ≤ colAt r t' i := by
  have _h := hadm
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (pf_col_le r hstep _ i)

/-- **A `Final` robot never moves again.** -/
theorem final_stays {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted inst r d) (hstep : StepRule r) {t t' : ℕ} (h : t ≤ t') (i : Fin k)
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
theorem halts_final {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted inst r d) (hstep : StepRule r) {t : ℕ} {i : Fin k} (hh : r.HaltsAt t i) :
    colAt r t i = cFinal := by
  have _h := hadm
  obtain ⟨-, -, a, cf, hph, hhalt⟩ := hh
  have h3 : (some (cf i).2 : Option (Fin 3)) = some cFinal := of_decide_eq_true hhalt
  rw [← pf_snap r hstep t i a cf hph]
  exact Option.some.inj h3

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts
