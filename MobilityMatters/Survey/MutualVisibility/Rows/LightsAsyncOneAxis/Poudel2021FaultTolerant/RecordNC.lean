module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Algorithm 3): decisions are taken unblocked (`poudelProgNC`)

Stub of hub task #1790 (split), proved in hub task #1797.  Status: PROVED.

| source | Lean name | status |
|---|---|---|
| Algorithm 3: a robot leaves `Off` only when no seen robot South is non-`Final` | `decided_record` | PROVED |
| the move of a robot that left its start was decided unblocked (`SafetyNC.NcInv` with `¬ blocked`) | `moved_record` | PROVED |

`gruleNC` keeps a blocked `Off` robot `Off` and in place (`ProgressCoreNC.gruleNC_moves` gives
`¬ blocked` for every move).  `moved_record` is `SafetyNC.nc_inv_all` (first component) with
`¬ blocked` added to the record: re-run the induction of `SafetyNC.nc_step` keeping that conjunct
(the record's `s` is the snapshot time of the *Compute* `Off → Transit`, `nf_snapshot`).

**Lean proof (hub task #1797).**  `decided_record`: `rec_first` finds the first event `u` after which
`i` is not `Off`; it is a *Compute* of `i` (`nf_col_step`) on a snapshot of time `s < u`
(`nf_snapshot`) taken while `i` was `Off` at its start (`nf_snap`, `nf_off_all`), and
`ProgressCoreNC.po_grule_off` gives `¬ blocked`.  `moved_record`: `InvB` is `SafetyNC.NcInv` with
the record `RecB = NcRec ∧ ¬ blocked`; `invB_step` copies `SafetyNC.nc_step`, taking `¬ blocked`
from `ProgressCoreNC.gruleNC_moves`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.RecordNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

/-- The first time the colour of `i` leaves `Off`. -/
theorem rec_first {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (i : Fin k) :
    ∀ t, colAt r t i ≠ cOff → ∃ u < t, colAt r u i = cOff ∧ colAt r (u + 1) i ≠ cOff := by
  intro t
  induction t with
  | zero => intro h; exact absurd (colAt_zero inst r d hadm i) h
  | succ t ih =>
    intro h
    by_cases h0 : colAt r t i = cOff
    · exact ⟨t, by omega, h0, h⟩
    · obtain ⟨u, hu, h1, h2⟩ := ih h0
      exact ⟨u, by omega, h1, h2⟩

/-- **A robot that left `Off` decided on an unblocked snapshot at its start.** -/
theorem decided_record {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) (t : ℕ)
    (i : Fin k) (hc : colAt r t i ≠ cOff) :
    ∃ s < t, colAt r s i = cOff ∧ r.posAt s i = inst.start i ∧
      ¬ blocked (inst.start i) (gview (SafetyNC.ncC r s) i) := by
  have hs : SafetyNC.StepRuleNC r := hstep
  obtain ⟨u, hut, hu0, hu1⟩ := rec_first inst r d hadm i t hc
  rcases SafetyNC.nf_col_step r u i with he | ⟨hev, a, cf, hph⟩
  · exact absurd (by exact he.trans hu0) hu1
  · obtain ⟨hp, σ, τ, -, -, hcol, -⟩ := hstep u i a cf hev hph
    obtain ⟨s, hsu, hcf⟩ := SafetyNC.nf_snapshot r u i a cf hph
    have hsnap : (cf i).2 = colAt r u i := SafetyNC.nf_snap r hs u i a cf hph
    have hoff : (cf i).2 = cOff := hsnap.trans hu0
    have hcs : colAt r s i = cOff := by
      have h1 : (cf i).2 = colAt r s i := by rw [hcf]; rfl
      exact h1.symm.trans hoff
    have hps : r.posAt s i = inst.start i := (SafetyNC.nf_off_all inst r d hadm hs s i hcs).1
    have hpu : r.posAt u i = inst.start i := (SafetyNC.nf_off_all inst r d hadm hs u i hu0).1
    have hp1 : (cf i).1 = inst.start i := hp.trans hpu
    have hne : (GeometryNC.gruleNC σ (cf i).1 cOff (gview cf i)).1 ≠ cOff := by
      intro h
      apply hu1
      show ((r.state (u + 1)).conf i).1.2 = cOff
      rw [hcol, hoff]
      exact h
    obtain ⟨hnb, -⟩ := po_grule_off σ _ _ hne
    refine ⟨s, by omega, hcs, hps, ?_⟩
    have hcfeq : cf = SafetyNC.ncC r s := hcf
    rw [← hcfeq, ← hp1]
    exact hnb

open SafetyNC in
/-- A move record decided on an unblocked snapshot. -/
abbrev RecB {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (s : ℕ) (σ : ℝ) (i : Fin k) :
    Prop :=
  NcRec r s σ i ∧ ¬ blocked (inst.start i) (gview (ncC r s) i)

open SafetyNC in
/-- `SafetyNC.NcInv` with `RecB` in place of `NcRec`. -/
abbrev InvB {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) : Prop :=
  ∀ i,
    (r.posAt t i = inst.start i ∨
      ∃ s, s < t ∧ ∃ σ, RecB r s σ i ∧ r.posAt t i ∈ segment ℝ (inst.start i) (NcD r s σ i)) ∧
    (∀ y : P, (r.state t).phase i = .moving y → y = r.posAt t i ∨
      ∃ s, s < t ∧ ∃ σ, RecB r s σ i ∧ y ∈ segment ℝ (inst.start i) (NcD r s σ i) ∧
        r.posAt t i ∈ segment ℝ (inst.start i) y)

open SafetyNC in
/-- One event keeps `InvB` (the induction of `SafetyNC.nc_step`, keeping `¬ blocked`). -/
theorem invB_step {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) (t : ℕ)
    (H : InvB r t) : InvB r (t + 1) := by
  intro i
  obtain ⟨hP, hT⟩ := H i
  have hT' : ∀ y : P, (r.state (t + 1)).phase i = .moving y → y = r.posAt (t + 1) i ∨
      ∃ s, s < t + 1 ∧ ∃ σ, RecB r s σ i ∧ y ∈ segment ℝ (inst.start i) (NcD r s σ i) ∧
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
      · obtain ⟨hoff, -, hnb, hend, -, hD⟩ := gruleNC_moves σ _ _ _ hg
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
        refine ⟨s, by omega, σ, ⟨⟨hσ, ?_, ?_, hcs, hps⟩, ?_⟩, ?_, ?_⟩
        · rw [← hcfeq, ← hp1]
          exact hside
        · rw [← hcfeq, ← hp1]
          exact hend
        · rw [← hcfeq, ← hp1]
          exact hnb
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

open SafetyNC in
/-- `InvB` holds at every time. -/
theorem invB_all {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRuleNC r) :
    ∀ t, InvB r t := by
  intro t
  induction t with
  | zero =>
    intro i
    exact ⟨Or.inl (nf_pos_zero inst r d hadm i), fun y hy => by cases hy⟩
  | succ t ih => exact invB_step inst r d hadm hstep t ih

/-- **A robot that left its start is on the segment of a move decided unblocked.** -/
theorem moved_record {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) (t : ℕ)
    (i : Fin k) (hne : r.posAt t i ≠ inst.start i) :
    ∃ s < t, ∃ σ : ℝ, SafetyNC.NcRec r s σ i ∧
      ¬ blocked (inst.start i) (gview (SafetyNC.ncC r s) i) ∧
      r.posAt t i ∈ segment ℝ (inst.start i) (SafetyNC.NcD r s σ i) := by
  obtain ⟨hP, -⟩ := invB_all inst r d hadm hstep t i
  rcases hP with h0 | ⟨s, hs, σ, ⟨hR, hnb⟩, hq⟩
  · exact absurd h0 hne
  · exact ⟨s, hs, σ, hR, hnb, hq⟩

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.RecordNC
