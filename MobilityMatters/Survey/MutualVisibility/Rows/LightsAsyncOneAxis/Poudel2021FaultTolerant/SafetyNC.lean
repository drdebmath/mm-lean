module

public import MobilityMatters.Survey.MutualVisibility.Shared.ScSegY
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.BridgeNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.1-5.3): no collision for `poudelProgNC`

Stub of hub task #1722 (split), proved in hub task #1787.  Status: PROVED.

| source | Lean name | status |
|---|---|---|
| [Poudel2021FaultTolerant] Lemmas 5.1-5.3 (collision-free), the program with the North-cone cap | `safety` | PROVED |
| the collision invariant for any run whose *Compute* follows `gruleNC` | `safety_of_gruleNC` | PROVED |

Route (coordinator ruling 27 Nov 2026): the proof for `Program.poudelProg` (`Safety.safety` =
`SafetyCore.safety_of_grule` + `SafetyStep.compute_grule`, hub tasks #1727, #1748-#1750) uses of the
destination only the strip, side and shadow facts (`SafetyDest.destσ_strip`, `destσ_side`,
`destσ_sees`) and the step bounds `ε ≤ hS/4`, `ε ≤ dL h/(8(K h + dL))`; `destNCσ` has all of them
(`GeometryNC`; `epsNC ≤ epsS`, and `destNCσ_sees_all` covers the South pairs).  Prefer generalising
`safety_of_grule` over the destination (a destination with these facts as hypotheses) in a helper
of this file, then instantiate it with `BridgeNC.compute_gruleNC`; do not edit the done files.
Import `GeometryNC`, `BridgeNC`, `SafetySight` and what you reuse; keep the closure small.

**Lean proof (hub task #1787).**  The proof of `SafetyCore.safety_of_grule` (hub task #1750) is
copied with the run type `RunNC`, the rule `GeometryNC.gruleNC` and the destination
`GeometryNC.destNCσ`; of the destination it uses only `destNCσ_strip`, `destNCσ_side` and that the
move goes down (`nc_dest1`, `epsNC_pos`).  The run facts of `ProgressFacts` (stated for
`Program.Run`) are re-read on `RunNC` from their generic event-run versions (`nf_*`), and the part
of the order invariant `ProgressOrder.po_all` the argument needs (an `Off` robot is at its start
and has no target but its position) is proved directly (`nf_off_all`): under `gruleNC` a robot
whose colour stays `Off` targets its own position.  Invariant `NcInv`: every robot is at its start
or on the segment from its start to the destination `destNCσ σ (start i) (gview (seen s) i)` of a
move decided on the snapshot of a time `s < t`; targets lie on that segment.  Two robots at one
point: both at their starts contradicts injective starts; one moved contradicts the strip; both
moved forces one start line and opposite sides.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC

/-! ## The rule `gruleNC` -/

open Program GeometryNC in
/-- The colour part of `gruleNC` is that of `Program.rule`. -/
theorem gn_fst (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    (gruleNC σ p col O).1 = (rule p col O).1 := by
  unfold gruleNC rule
  split_ifs <;> rfl

open Program GeometryNC in
/-- Who moves under `gruleNC`: an `Off` endpoint, turning `Transit`, to `destNCσ σ`. -/
theorem gn_moves (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3))
    (h : (gruleNC σ p col O).2 ≠ p) :
    col = cOff ∧ (gruleNC σ p col O).1 = cTransit ∧ endpoint p O ∧
      (gruleNC σ p col O).2 = destNCσ σ p O := by
  unfold gruleNC at h ⊢
  split_ifs at h ⊢ <;>
    first
    | exact absurd rfl h
    | exact ⟨pg_off (by assumption) (by assumption), rfl, by assumption, rfl⟩

open Program GeometryNC in
/-- A robot that stays `Off` under `gruleNC` stays where it is. -/
theorem gn_off (σ : ℝ) (p : P) (col : Fin 3) (O : Finset (P × Fin 3))
    (h : (gruleNC σ p col O).1 = cOff) : (gruleNC σ p col O).2 = p := by
  by_contra hne
  obtain ⟨-, h2, -, -⟩ := gn_moves σ p col O hne
  rw [h] at h2
  exact absurd h2 (by decide)

/-! ## Facts of the event runs of `poudelProgNC` -/

/-- The colour of robot `i` at time `t`. -/
noncomputable def colNC {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) (i : Fin k) :
    Fin 3 :=
  ((r.state t).conf i).1.2

open Program SafetySight GeometryNC in
/-- The *Compute* events of `r` follow `gruleNC` (the conclusion of `BridgeNC.compute_gruleNC`). -/
def StepRuleNC {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) : Prop :=
  ∀ t i a (cf : Fin k → P × Fin 3), r.ev t = .compute i → (r.state t).phase i = .looked a cf →
    (cf i).1 = r.posAt t i ∧
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ ((lineL (cf i).1 (gview cf i)).Nonempty →
        σ = sideS (cf i).1 (gview cf i)) ∧
      ((r.state (t + 1)).conf i).1.2 = (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).1 ∧
      (r.state (t + 1)).phase i =
        .moving (stopPoint (cf i).1 (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).2 τ 1)

/-- One event on the colour of robot `j`. -/
theorem nf_col_step {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) (j : Fin k) :
    colNC r (t + 1) j = colNC r t j ∨
      (r.ev t = .compute j ∧ ∃ a, ∃ cf : Fin k → P × Fin 3, (r.state t).phase j = .looked a cf) :=
  ProgressFacts.pf_col_run
    (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j

/-- One event on the snapshot of robot `j`. -/
theorem nf_looked_step {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) (j : Fin k)
    (a : (PlaneAlgo.system axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern)).Adv)
    (cf : Fin k → P × Fin 3) (h : (r.state (t + 1)).phase j = .looked a cf) :
    (r.state t).phase j = .looked a cf ∨ cf = (r.state t).seen :=
  ProgressFacts.pf_looked_run
    (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j a cf h

/-- One event on the phase of a moving robot `j`. -/
theorem nf_moving_step {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) (j : Fin k)
    (y : P) (h : (r.state (t + 1)).phase j = .moving y) :
    (r.state t).phase j = .moving y ∨
      (r.ev t = .compute j ∧ ∃ a cf, (r.state t).phase j = .looked a cf) :=
  ProgressFacts.pf_moving_run
    (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j y h

/-- One event on the position of robot `j`. -/
theorem nf_pos_step {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) (j : Fin k) :
    r.posAt (t + 1) j = r.posAt t j ∨
      ∃ y, (r.state t).phase j = .moving y ∧
        (r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y ∨ r.posAt (t + 1) j = y) :=
  Assemble.PlaneEvents.EState.pos_run
    (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j

/-- A robot whose target (if it moves) is its own position does not move in one event. -/
theorem nf_pos_keep {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) (j : Fin k)
    (h : ∀ y, (r.state t).phase j = .moving y → y = r.posAt t j) :
    r.posAt (t + 1) j = r.posAt t j := by
  rcases nf_pos_step r t j with h1 | ⟨y, hy, h2 | h2⟩
  · exact h1
  · have hy' := h y hy
    rw [hy', segment_same] at h2
    exact Set.mem_singleton_iff.1 h2
  · rw [h2]
    exact h y hy

/-- **The colour in a held snapshot is the robot's current colour.** -/
theorem nf_snap {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (hstep : StepRuleNC r) :
    ∀ t i a (cf : Fin k → P × Fin 3), (r.state t).phase i = .looked a cf →
      (cf i).2 = colNC r t i := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    cases h
  | succ t ih =>
    intro i a cf h
    have hcol : colNC r (t + 1) i = colNC r t i := by
      rcases nf_col_step r t i with hc | ⟨hev, a', cf', hph⟩
      · exact hc
      · obtain ⟨-, σ, τ, -, -, -, hmv⟩ := hstep t i a' cf' hev hph
        rw [hmv] at h
        cases h
    rw [hcol]
    rcases nf_looked_step r t i a cf h with h1 | h1
    · exact ih i a cf h1
    · subst h1
      rfl

/-- One event never lowers a colour. -/
theorem nf_col_le {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (hstep : StepRuleNC r)
    (t : ℕ) (i : Fin k) : colNC r t i ≤ colNC r (t + 1) i := by
  rcases nf_col_step r t i with hc | ⟨hev, a, cf, hph⟩
  · rw [hc]
  · obtain ⟨-, σ, τ, -, -, hc, -⟩ := hstep t i a cf hev hph
    have hs := nf_snap r hstep t i a cf hph
    calc colNC r t i = (cf i).2 := hs.symm
      _ ≤ (Program.rule (cf i).1 (cf i).2 (SafetySight.gview cf i)).1 :=
          Program.rule_colour_mono _ _ _
      _ = colNC r (t + 1) i := (hc.trans (gn_fst σ _ _ _)).symm

/-- `Off` is the least colour. -/
theorem nf_off_min {x : Fin 3} (h : x ≤ Program.cOff) : x = Program.cOff := by
  revert h
  fin_cases x <;> decide

/-- A robot `Off` at time `t` was `Off` at every earlier time. -/
theorem nf_off_before {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (hstep : StepRuleNC r)
    {s t : ℕ} (hst : s ≤ t) {j : Fin k} (h : colNC r t j = Program.cOff) :
    colNC r s j = Program.cOff := by
  have h2 : colNC r s j ≤ colNC r t j := by
    clear h
    induction hst with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (nf_col_le r hstep _ j)
  rw [h] at h2
  exact nf_off_min h2

/-- Every robot starts at its start position. -/
theorem nf_pos_zero {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (j : Fin k) : r.posAt 0 j = inst.start j := by
  obtain ⟨h0, -⟩ := hadm
  show (r.c₀ j).1.1 = _
  rw [h0]
  rfl

/-- **A held snapshot is the configuration at an earlier time.** -/
theorem nf_snapshot {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) :
    ∀ t i a (cf : Fin k → P × Fin 3), (r.state t).phase i = .looked a cf →
      ∃ s < t, cf = (r.state s).seen := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    cases h
  | succ t ih =>
    intro i a cf h
    rcases nf_looked_step r t i a cf h with h1 | h1
    · obtain ⟨s, hs, hcf⟩ := ih i a cf h1
      exact ⟨s, by omega, hcf⟩
    · exact ⟨t, by omega, h1⟩

/-- **An `Off` robot is at its start and has no target but its position.** -/
theorem nf_off_all {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) :
    ∀ t j, colNC r t j = Program.cOff → r.posAt t j = inst.start j ∧
      ∀ y : P, (r.state t).phase j = .moving y → y = r.posAt t j := by
  intro t
  induction t with
  | zero =>
    intro j _
    exact ⟨nf_pos_zero inst r d hadm j, fun y hy => by cases hy⟩
  | succ t ih =>
    intro j hoff
    have hoff0 : colNC r t j = Program.cOff := nf_off_before r hstep (Nat.le_succ t) hoff
    obtain ⟨hpos, hmv⟩ := ih j hoff0
    have hkeep : r.posAt (t + 1) j = r.posAt t j := nf_pos_keep r t j hmv
    refine ⟨hkeep.trans hpos, fun y hy => ?_⟩
    rw [hkeep]
    rcases nf_moving_step r t j y hy with h1 | ⟨hev, a, cf, hph⟩
    · exact hmv y h1
    · obtain ⟨hp, σ, τ, -, -, hc, hm⟩ := hstep t j a cf hev hph
      rw [hm] at hy
      injection hy with hy'
      have hg : (GeometryNC.gruleNC σ (cf j).1 (cf j).2 (SafetySight.gview cf j)).1 =
          Program.cOff := hc.symm.trans hoff
      rw [← hy', gn_off σ _ _ _ hg, ProgressFacts.pf_stop_self, hp]

/-! ## The collision invariant (copy of `SafetyCore`, over `destNCσ`) -/

/-- On a segment whose end `b` is not above `a`, the height lies between (shared `Shared.sc_seg_y`). -/
theorem nc_seg_y {a b x : P} (hx : x ∈ segment ℝ a b) (h : b 1 ≤ a 1) :
    b 1 ≤ x 1 ∧ x 1 ≤ a 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.sc_seg_y hx h

/-- The configuration seen at time `s`. -/
noncomputable def ncC {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (s : ℕ) :
    Fin k → P × Fin 3 :=
  (r.state s).seen

open Program SafetySight in
/-- A move of robot `i` decided on the snapshot of time `s` with side `σ`. -/
abbrev NcRec {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (s : ℕ) (σ : ℝ) (i : Fin k) :
    Prop :=
  (σ = 1 ∨ σ = -1) ∧
  ((lineL (inst.start i) (gview (ncC r s) i)).Nonempty →
    σ = sideS (inst.start i) (gview (ncC r s) i)) ∧
  endpoint (inst.start i) (gview (ncC r s) i) ∧
  colNC r s i = cOff ∧ r.posAt s i = inst.start i

/-- The destination of that move. -/
noncomputable def NcD {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (s : ℕ) (σ : ℝ)
    (i : Fin k) : P :=
  GeometryNC.destNCσ σ (inst.start i) (SafetySight.gview (ncC r s) i)

/-- The destination is strictly below the start. -/
theorem nc_D_lt {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (s : ℕ) (σ : ℝ) (i : Fin k) :
    NcD r s σ i 1 < inst.start i 1 := by
  unfold NcD
  rw [GeometryNC.nc_dest1]
  have := GeometryNC.epsNC_pos (inst.start i) (SafetySight.gview (ncC r s) i)
  linarith

/-- **The invariant**: positions and targets lie on the segment of a decided move. -/
abbrev NcInv {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) : Prop :=
  ∀ i,
    (r.posAt t i = inst.start i ∨
      ∃ s, s < t ∧ ∃ σ, NcRec r s σ i ∧ r.posAt t i ∈ segment ℝ (inst.start i) (NcD r s σ i)) ∧
    (∀ y : P, (r.state t).phase i = .moving y → y = r.posAt t i ∨
      ∃ s, s < t ∧ ∃ σ, NcRec r s σ i ∧ y ∈ segment ℝ (inst.start i) (NcD r s σ i) ∧
        r.posAt t i ∈ segment ℝ (inst.start i) y)

/-- One event keeps the invariant. -/
theorem nc_step {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) (t : ℕ)
    (H : NcInv r t) : NcInv r (t + 1) := by
  intro i
  obtain ⟨hP, hT⟩ := H i
  have hT' : ∀ y : P, (r.state (t + 1)).phase i = .moving y → y = r.posAt (t + 1) i ∨
      ∃ s, s < t + 1 ∧ ∃ σ, NcRec r s σ i ∧ y ∈ segment ℝ (inst.start i) (NcD r s σ i) ∧
        r.posAt (t + 1) i ∈ segment ℝ (inst.start i) y := by
    intro y hy
    rcases nf_moving_step r t i y hy with h1 | ⟨hev, a, cf, hph⟩
    · rcases hT y h1 with h2 | ⟨s, hs, σ, hR, hyD, hpy⟩
      · have hk : r.posAt (t + 1) i = r.posAt t i :=
          nf_pos_keep r t i (fun y' hy' => by
            rw [h1] at hy'
            injection hy' with e
            rw [← e]
            exact h2)
        left
        rw [hk]
        exact h2
      · right
        refine ⟨s, by omega, σ, hR, hyD, ?_⟩
        rcases nf_pos_step r t i with h3 | ⟨y', hy', hmv⟩
        · rw [h3]
          exact hpy
        · rw [h1] at hy'
          injection hy' with e
          subst e
          rcases hmv with h4 | h4
          · exact (convex_segment _ _).segment_subset hpy (right_mem_segment ℝ _ _) h4
          · rw [h4]
            exact right_mem_segment ℝ _ _
    · obtain ⟨hp, σ, τ, hσ, hside, -, hm⟩ := hstep t i a cf hev hph
      rw [hm] at hy
      injection hy with hy'
      have hkeep : r.posAt (t + 1) i = r.posAt t i :=
        nf_pos_keep r t i (fun y' h' => by rw [hph] at h'; cases h')
      by_cases hg : (GeometryNC.gruleNC σ (cf i).1 (cf i).2 (SafetySight.gview cf i)).2 = (cf i).1
      · left
        rw [← hy', hg, ProgressFacts.pf_stop_self, hp, hkeep]
      · obtain ⟨hoff, -, hend, hD⟩ := gn_moves σ _ _ _ hg
        obtain ⟨s, hst, hcf⟩ := nf_snapshot r t i a cf hph
        have hcol := nf_snap r hstep t i a cf hph
        have hoffT : colNC r t i = Program.cOff := hcol.symm.trans hoff
        have hst_i : r.posAt t i = inst.start i :=
          (nf_off_all inst r d hadm hstep t i hoffT).1
        have hcs0 : (cf i).2 = colNC r s i := by rw [hcf]; rfl
        have hcs : colNC r s i = Program.cOff := hcs0.symm.trans hoff
        have hps : r.posAt s i = inst.start i :=
          (nf_off_all inst r d hadm hstep s i hcs).1
        have hcfeq : cf = ncC r s := hcf
        have hp1 : (cf i).1 = inst.start i := hp.trans hst_i
        right
        refine ⟨s, by omega, σ, ⟨hσ, ?_, ?_, hcs, hps⟩, ?_, ?_⟩
        · rw [← hcfeq, ← hp1]
          exact hside
        · rw [← hcfeq, ← hp1]
          exact hend
        · rw [← hy', hD]
          unfold NcD
          rw [← hcfeq, ← hp1]
          exact stopPoint_mem_segment _ _ _ _
        · rw [hkeep, hst_i]
          exact left_mem_segment ℝ _ _
  refine ⟨?_, hT'⟩
  rcases nf_pos_step r t i with h | ⟨y, hy, hmv⟩
  · rw [h]
    rcases hP with h0 | ⟨s, hs, σ, hR, hq⟩
    · exact Or.inl h0
    · exact Or.inr ⟨s, by omega, σ, hR, hq⟩
  · rcases hT y hy with h1 | ⟨s, hs, σ, hR, hyD, hpy⟩
    · have hk : r.posAt (t + 1) i = r.posAt t i := by
        rcases hmv with h2 | h2
        · rw [h1, segment_same] at h2
          exact Set.mem_singleton_iff.1 h2
        · rw [h2, h1]
      rw [hk]
      rcases hP with h0 | ⟨s, hs, σ, hR, hq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨s, by omega, σ, hR, hq⟩
    · right
      refine ⟨s, by omega, σ, hR, ?_⟩
      have hsub : segment ℝ (inst.start i) y ⊆ segment ℝ (inst.start i) (NcD r s σ i) :=
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hyD
      rcases hmv with h2 | h2
      · exact hsub ((convex_segment _ _).segment_subset hpy (right_mem_segment ℝ _ _) h2)
      · rw [h2]
        exact hyD

/-- The invariant holds at every time. -/
theorem nc_inv_all {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) :
    ∀ t, NcInv r t := by
  intro t
  induction t with
  | zero =>
    intro i
    exact ⟨Or.inl (nf_pos_zero inst r d hadm i), fun y hy => by cases hy⟩
  | succ t ih => exact nc_step inst r d hadm hstep t ih

/-- No robot goes up in one event. -/
theorem nc_mono {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) (t : ℕ)
    (i : Fin k) : r.posAt (t + 1) i 1 ≤ r.posAt t i 1 := by
  obtain ⟨-, hT⟩ := nc_inv_all inst r d hadm hstep t i
  rcases nf_pos_step r t i with h | ⟨y, hy, hmv⟩
  · rw [h]
  · have hseg : r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y := by
      rcases hmv with h2 | h2
      · exact h2
      · rw [h2]
        exact right_mem_segment ℝ _ _
    rcases hT y hy with h1 | ⟨s, -, σ, -, hyD, hpy⟩
    · rw [h1, segment_same] at hseg
      exact le_of_eq (congrArg (fun z : P => z 1) (Set.mem_singleton_iff.1 hseg))
    · have hy1 := (nc_seg_y hyD (nc_D_lt r s σ i).le).2
      have hp1 := (nc_seg_y hpy hy1).1
      exact (nc_seg_y hseg hp1).2

/-- No robot ever goes up. -/
theorem nc_mono_le {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) {t t' : ℕ}
    (h : t ≤ t') (i : Fin k) : r.posAt t' i 1 ≤ r.posAt t i 1 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (nc_mono inst r d hadm hstep _ i).trans ih

/-- Every robot is at most at its start height. -/
theorem nc_below {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) (t : ℕ)
    (i : Fin k) : r.posAt t i 1 ≤ inst.start i 1 := by
  rcases (nc_inv_all inst r d hadm hstep t i).1 with h | ⟨s, -, σ, -, hq⟩
  · rw [h]
  · exact (nc_seg_y hq (nc_D_lt r s σ i).le).2

open Program SafetySight in
/-- **The strip**: a moved robot is strictly below its start line and strictly above every robot
that was South of its start at the snapshot of its decision. -/
theorem nc_strip {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst)
    {s : ℕ} {σ : ℝ} {i : Fin k} (hR : NcRec r s σ i) {q : P}
    (hq : q ∈ segment ℝ (inst.start i) (NcD r s σ i)) (hne : q ≠ inst.start i) :
    q 1 < inst.start i 1 ∧ ∀ l, r.posAt s l 1 < inst.start i 1 → r.posAt s l 1 < q 1 := by
  have hstrip := GeometryNC.destNCσ_strip σ (inst.start i) (gview (ncC r s) i) q hq hne
  refine ⟨hstrip.1, fun l hl => ?_⟩
  have hps : r.posAt s i = inst.start i := hR.2.2.2.2
  obtain ⟨m, hmi, hsee, hm1, hlm⟩ := exists_seen_south_above (fun l => r.posAt s l) i l
    (by show r.posAt s l 1 < r.posAt s i 1; rw [hps]; exact hl)
  have hmem : ncC r s m ∈ southL (inst.start i) (gview (ncC r s) i) := by
    unfold southL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview (ncC r s) i _).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, ?_⟩
    show r.posAt s m 1 < inst.start i 1
    rw [← hps]
    exact hm1
  exact lt_of_le_of_lt hlm (hstrip.2 _ hmem)

open Program SafetySight in
/-- A robot of the line seen to the right of a deciding robot makes it move left (`σ = -1`). -/
theorem nc_side_right {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst)
    {s : ℕ} {σ : ℝ} {i : Fin k} (hR : NcRec r s σ i) (l : Fin k)
    (hl1 : r.posAt s l 1 = inst.start i 1) (hl0 : inst.start i 0 < r.posAt s l 0) : σ = -1 := by
  have hps : r.posAt s i = inst.start i := hR.2.2.2.2
  obtain ⟨m, hmi, hsee, hm1, hm0⟩ := exists_seen_line_right (fun l => r.posAt s l) i l
    (by show r.posAt s l 1 = r.posAt s i 1; rw [hps]; exact hl1)
    (by show r.posAt s i 0 < r.posAt s l 0; rw [hps]; exact hl0)
  have hmline : ncC r s m ∈ lineL (inst.start i) (gview (ncC r s) i) := by
    unfold lineL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview (ncC r s) i _).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, ?_, ?_⟩
    · show r.posAt s m 1 = inst.start i 1
      rw [← hps]
      exact hm1
    · intro h
      have h0 : (ncC r s m).1 0 = inst.start i 0 := by rw [h]
      rw [← hps] at h0
      exact absurd h0 (ne_of_gt hm0)
  have hright : ncC r s m ∈ (lineL (inst.start i) (gview (ncC r s) i)).filter
      (fun x => inst.start i 0 < x.1 0) := by
    rw [Finset.mem_filter]
    refine ⟨hmline, ?_⟩
    show inst.start i 0 < r.posAt s m 0
    rw [← hps]
    exact hm0
  have hσ := hR.2.1 ⟨_, hmline⟩
  have hleft : ¬ ((lineL (inst.start i) (gview (ncC r s) i)).filter
      (fun x => x.1 0 < inst.start i 0)).Nonempty := fun hl => hR.2.2.1 ⟨hl, ⟨_, hright⟩⟩
  rw [hσ]
  unfold sideS
  rw [ite_eq_right hleft]

open Program SafetySight in
/-- A robot of the line seen to the left of a deciding robot makes it move right (`σ = 1`). -/
theorem nc_side_left {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst)
    {s : ℕ} {σ : ℝ} {i : Fin k} (hR : NcRec r s σ i) (l : Fin k)
    (hl1 : r.posAt s l 1 = inst.start i 1) (hl0 : r.posAt s l 0 < inst.start i 0) : σ = 1 := by
  have hps : r.posAt s i = inst.start i := hR.2.2.2.2
  obtain ⟨m, hmi, hsee, hm1, hm0⟩ := exists_seen_line_left (fun l => r.posAt s l) i l
    (by show r.posAt s l 1 = r.posAt s i 1; rw [hps]; exact hl1)
    (by show r.posAt s l 0 < r.posAt s i 0; rw [hps]; exact hl0)
  have hmline : ncC r s m ∈ lineL (inst.start i) (gview (ncC r s) i) := by
    unfold lineL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview (ncC r s) i _).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, ?_, ?_⟩
    · show r.posAt s m 1 = inst.start i 1
      rw [← hps]
      exact hm1
    · intro h
      have h0 : (ncC r s m).1 0 = inst.start i 0 := by rw [h]
      rw [← hps] at h0
      exact absurd h0 (ne_of_lt hm0)
  have hleft : ncC r s m ∈ (lineL (inst.start i) (gview (ncC r s) i)).filter
      (fun x => x.1 0 < inst.start i 0) := by
    rw [Finset.mem_filter]
    refine ⟨hmline, ?_⟩
    show r.posAt s m 0 < inst.start i 0
    rw [← hps]
    exact hm0
  have hσ := hR.2.1 ⟨_, hmline⟩
  rw [hσ]
  unfold sideS
  rw [ite_eq_left ⟨_, hleft⟩]

/-- A moved robot and a robot at the same point: the other robot was not South of the mover at
the mover's snapshot. -/
theorem nc_notSouth {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) {t s : ℕ}
    (hst : s < t) {σ : ℝ} {i j : Fin k} (hR : NcRec r s σ i)
    (hq : r.posAt t i ∈ segment ℝ (inst.start i) (NcD r s σ i)) (hne : r.posAt t i ≠ inst.start i)
    (heq : r.posAt t i = r.posAt t j) : inst.start i 1 ≤ r.posAt s j 1 := by
  by_contra hlt
  have h1 := (nc_strip r hR hq hne).2 j (not_le.1 hlt)
  have h2 := nc_mono_le inst r d hadm hstep hst.le j
  rw [← heq] at h2
  linarith

/-- A moved robot never meets a robot at its start. -/
theorem nc_one {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) (t : ℕ)
    (i j : Fin k) (heq : r.posAt t i = r.posAt t j) (hi : r.posAt t i ≠ inst.start i)
    (hj : r.posAt t j = inst.start j) : False := by
  obtain ⟨s, hst, σ, hR, hq⟩ := (nc_inv_all inst r d hadm hstep t i).1.resolve_left hi
  have hns := nc_notSouth inst r d hadm hstep hst hR hq hi heq
  have hstr := (nc_strip r hR hq hi).1
  have hb := nc_below inst r d hadm hstep s j
  rw [heq, hj] at hstr
  linarith

/-- Two moved robots never meet (the snapshot of `i` not later than that of `j`). -/
theorem nc_two_ord {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRuleNC r) (t : ℕ)
    (i j : Fin k) (hij : i ≠ j) (heq : r.posAt t i = r.posAt t j)
    {si sj : ℕ} {σi σj : ℝ} (hsi : si < t) (hsj : sj < t) (hle : si ≤ sj)
    (hRi : NcRec r si σi i) (hRj : NcRec r sj σj j)
    (hqi : r.posAt t i ∈ segment ℝ (inst.start i) (NcD r si σi i))
    (hqj : r.posAt t j ∈ segment ℝ (inst.start j) (NcD r sj σj j))
    (hi : r.posAt t i ≠ inst.start i) (hj : r.posAt t j ≠ inst.start j) : False := by
  have hns_i := nc_notSouth inst r d hadm hstep hsi hRi hqi hi heq
  have hns_j := nc_notSouth inst r d hadm hstep hsj hRj hqj hj heq.symm
  have hjoff : colNC r si j = Program.cOff := nf_off_before r hstep hle hRj.2.2.2.1
  have hjsi : r.posAt si j = inst.start j := (nf_off_all inst r d hadm hstep si j hjoff).1
  have hbi := nc_below inst r d hadm hstep sj i
  rw [hjsi] at hns_i
  have hline : inst.start i 1 = inst.start j 1 := by linarith
  have hisj1 : r.posAt sj i 1 = inst.start i 1 := by linarith
  have hisj : r.posAt sj i = inst.start i := by
    by_contra hne
    obtain ⟨s', -, σ', hR', hq'⟩ :=
      (nc_inv_all inst r d hadm hstep sj i).1.resolve_left hne
    have := (nc_strip r hR' hq' hne).1
    linarith
  have hx : inst.start i 0 ≠ inst.start j 0 := by
    intro h0
    exact hij (hinj (Geometry.g_ext h0 hline))
  have hsidei := GeometryNC.destNCσ_side σi hRi.1 (inst.start i)
    (SafetySight.gview (ncC r si) i) _ hqi
  have hsidej := GeometryNC.destNCσ_side σj hRj.1 (inst.start j)
    (SafetySight.gview (ncC r sj) j) _ hqj
  rw [← heq] at hsidej
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · have h1 : σi = -1 := nc_side_right r hRi j (by rw [hjsi]; exact hline.symm)
      (by rw [hjsi]; exact hlt)
    have h2 : σj = 1 := nc_side_left r hRj i (by rw [hisj]; exact hline)
      (by rw [hisj]; exact hlt)
    rw [h1] at hsidei
    rw [h2] at hsidej
    linarith
  · have h1 : σi = 1 := nc_side_left r hRi j (by rw [hjsi]; exact hline.symm)
      (by rw [hjsi]; exact hlt)
    have h2 : σj = -1 := nc_side_right r hRj i (by rw [hisj]; exact hline)
      (by rw [hisj]; exact hlt)
    rw [h1] at hsidei
    rw [h2] at hsidej
    linarith

/-- **No two robots at one point.** -/
theorem nc_pair {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRuleNC r) (t : ℕ)
    (i j : Fin k) (hij : i ≠ j) (heq : r.posAt t i = r.posAt t j) : False := by
  by_cases hi : r.posAt t i = inst.start i
  · by_cases hj : r.posAt t j = inst.start j
    · exact hij (hinj (hi.symm.trans (heq.trans hj)))
    · exact nc_one inst r d hadm hstep t j i heq.symm hj hi
  · by_cases hj : r.posAt t j = inst.start j
    · exact nc_one inst r d hadm hstep t i j heq hi hj
    · obtain ⟨si, hsi, σi, hRi, hqi⟩ :=
        (nc_inv_all inst r d hadm hstep t i).1.resolve_left hi
      obtain ⟨sj, hsj, σj, hRj, hqj⟩ :=
        (nc_inv_all inst r d hadm hstep t j).1.resolve_left hj
      rcases le_total si sj with hle | hle
      · exact nc_two_ord inst hinj r d hadm hstep t i j hij heq hsi hsj hle hRi hRj hqi hqj hi hj
      · exact nc_two_ord inst hinj r d hadm hstep t j i (Ne.symm hij) heq.symm hsj hsi hle hRj hRi
          hqj hqi hj hi

/-- **No collision** on an admitted event run of `poudelProgNC` whose *Compute* events follow
`gruleNC` (the generalisation of `SafetyCore.safety_of_grule` to the destination `destNCσ`). -/
theorem safety_of_gruleNC {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRuleNC r) : ∀ t, NoCollisionOn Finset.univ (r.posAt t) := by
  intro t
  unfold NoCollisionOn
  intro i _ j _ hij heq
  exact nc_pair inst hinj r d hadm hstep t i j hij heq

/-- **No collision** on every admitted event run of `poudelProgNC`. -/
theorem safety : SafetyStmtNC := by
  intro k inst _hk hinj r d hadm
  exact safety_of_gruleNC inst hinj r d hadm (BridgeNC.compute_gruleNC inst r d hadm)

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC
