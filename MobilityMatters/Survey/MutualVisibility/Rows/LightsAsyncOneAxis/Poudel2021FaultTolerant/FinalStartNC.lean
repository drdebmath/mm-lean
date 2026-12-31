module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Algorithm 3): a `Final` robot still at its start is the strictly lowest robot (`poudelProgNC`)

Stub of hub task #1790 (split), proved in hub task #1796.  Status: PROVED (on the `GeometryNC`
stubs that `ProgressCoreNC` and `SafetyNC` rest on).

| source | Lean name | status |
|---|---|---|
| Algorithm 3 (f = 0): a robot turns `Final` without moving only when it sees nobody on its line and nobody South | `final_at_start` (helpers `fs_inv`, `fs_main`) | PROVED |

A robot that is `Final` at time `t` and at its start either turned `Final` directly from `Off`
(`gruleNC`: not blocked, `lineL` and `southL` empty; then every other robot starts strictly
higher: a robot South at the snapshot gives a seen robot South (`SafetySight.exists_seen_south_above`),
a robot on its line at its start gives a seen line robot (`ProgressCoreNC.po_line`), and a robot that
left its start is strictly below its start line (`SafetyNC.nc_strip`)), or it was `Transit`: its
*Compute* `Off → Transit` set the target `stopPoint p (destNCσ …) τ 1 ≠ p`
(`ProgressCoreNC.po_stop_ne`, `po_dest_ne`), its next *Look* needs the move finished at that target
(`po_moving_next_run`), and later targets are its own position (`pf_finv`, `gruleNC_stays`).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.FinalStartNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

open GeometryNC in
/-- After the *Compute* `Off → Transit` at time `u` with target `y`, robot `i` is moving to `y` and
`Transit`, or is at `y` with no target but its position. -/
theorem fs_inv {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) (i : Fin k) (u : ℕ) (y : P)
    (hy : (r.state (u + 1)).phase i = .moving y) (hc : colAt r (u + 1) i = cTransit) :
    ∀ n, u + 1 ≤ n → ((r.state n).phase i = .moving y ∧ colAt r n i = cTransit) ∨
      (r.posAt n i = y ∧ ∀ z : P, (r.state n).phase i = .moving z → z = r.posAt n i) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact Or.inl ⟨hy, hc⟩
  | succ n hn ih =>
    rcases ih with ⟨hph, hcn⟩ | ⟨hpos, hmv⟩
    · have hcol : colAt r (n + 1) i = colAt r n i := by
        rcases pf_col_step r n i with h | ⟨-, a, cf, h⟩
        · exact h
        · rw [hph] at h; cases h
      rcases po_moving_next_run r n i y hph with h1 | h1
      · exact Or.inl ⟨h1, hcol.trans hcn⟩
      · refine Or.inr ⟨h1, fun z hz => ?_⟩
        rcases pf_moving_step r n i z hz with h2 | ⟨-, a, cf, h2⟩
        · rw [hph] at h2
          injection h2 with h3
          rw [h1]
          exact h3.symm
        · rw [hph] at h2; cases h2
    · have hkeep : r.posAt (n + 1) i = r.posAt n i := pf_pos_keep r n i hmv
      refine Or.inr ⟨hkeep.trans hpos, fun z hz => ?_⟩
      rw [hkeep]
      rcases pf_moving_step r n i z hz with h2 | ⟨hev, a, cf, h2⟩
      · exact hmv z h2
      · obtain ⟨hpc, σ, τ, -, -, -, hm⟩ := hstep n i a cf hev h2
        rw [hm] at hz
        injection hz with hz'
        have hnoff : (cf i).2 ≠ cOff := by
          rw [pf_snap r hstep n i a cf h2]
          intro h0
          have h5 := colour_mono inst r d hadm hstep hn i
          rw [hc, h0] at h5
          exact absurd h5 (by decide)
        have hg : (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).2 = (cf i).1 :=
          gruleNC_stays σ _ _ _ (fun h => hnoff h.1)
        rw [← hz', hg, pf_stop_self, hpc]

open GeometryNC in
/-- `final_at_start`, proved with `GeometryNC` open. -/
theorem fs_main {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRule r) (t : ℕ) (i : Fin k) (hf : colAt r t i = cFinal)
    (hp : r.posAt t i = inst.start i) (j : Fin k) (hji : j ≠ i) :
    inst.start i 1 < inst.start j 1 := by
  classical
  have hstepNC : SafetyNC.StepRuleNC r := hstep
  have hex : ∃ n, colAt r n i ≠ cOff := ⟨t, by rw [hf]; decide⟩
  obtain ⟨n0, hn0, hmin, hle⟩ : ∃ n, colAt r n i ≠ cOff ∧ (∀ m < n, colAt r m i = cOff) ∧
      n ≤ t :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.1 (Nat.find_min hex hm),
      Nat.find_min' hex (by rw [hf]; decide)⟩
  have hpos0 : n0 ≠ 0 := by
    intro h
    apply hn0
    rw [h]
    exact colAt_zero inst r d hadm i
  obtain ⟨u, hu⟩ : ∃ u, n0 = u + 1 := Nat.exists_eq_succ_of_ne_zero hpos0
  subst hu
  have hcu : colAt r u i = cOff := hmin u (by omega)
  rcases pf_col_step r u i with hc | ⟨hev, a, cf, hph⟩
  · exact absurd (hc.trans hcu) hn0
  obtain ⟨hpc, σ, τ, -, -, hc, hm⟩ := hstep u i a cf hev hph
  have hci : (cf i).2 = cOff := (pf_snap r hstep u i a cf hph).trans hcu
  rw [hci] at hc hm
  have hcolne : (gruleNC σ (cf i).1 cOff (gview cf i)).1 ≠ cOff := fun h => hn0 (hc.trans h)
  obtain ⟨-, hbr⟩ := po_grule_off σ (cf i).1 (gview cf i) hcolne
  have hpu : r.posAt u i = inst.start i := ((po_all inst hinj r d hadm hstep u).1 i hcu).1
  have hci1 : (cf i).1 = inst.start i := hpc.trans hpu
  rcases hbr with ⟨-, hnl, hns⟩ | hg
  · -- `i` turned `Final` directly from `Off`
    obtain ⟨s, -, hcf⟩ := po_snapshot r u i a cf hph
    have hcs : ∀ l, (cf l).1 = r.posAt s l := fun l => by rw [hcf]; rfl
    have hjne : r.posAt s j ≠ r.posAt s i := fun h =>
      SafetyNC.nc_pair inst hinj r d hadm hstepNC s j i hji h
    have hjb : r.posAt s j 1 ≤ inst.start j 1 := SafetyNC.nc_below inst r d hadm hstepNC s j
    rcases lt_trichotomy (r.posAt s j 1) (inst.start i 1) with hlt | heq | hgt
    · exfalso
      have hj' : (cf j).1 1 < (cf i).1 1 := by rw [hcs j, hci1]; exact hlt
      obtain ⟨m, hmi, hsee, hm1, -⟩ := exists_seen_south_above (fun l => (cf l).1) i j hj'
      apply hns
      refine ⟨cf m, ?_⟩
      unfold southL
      rw [Finset.mem_filter]
      exact ⟨(mem_gview cf i (cf m)).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, hm1⟩
    · exfalso
      apply po_line cf i j hnl
      · rw [hcs j, hci1]; exact heq
      · rw [hcs j, hcs i]; exact hjne
    · linarith
  · -- `i` turned `Transit` and must reach its target, which is not its start
    exfalso
    have hdne : (gruleNC σ (cf i).1 cOff (gview cf i)).2 ≠ (cf i).1 := by
      rw [hg]; exact po_dest_ne σ _ _
    have hT := (gruleNC_moves σ _ _ _ hdne).2.1
    have hyne : stopPoint (cf i).1 (gruleNC σ (cf i).1 cOff (gview cf i)).2 τ 1 ≠
        inst.start i := by
      intro h
      rw [← hci1] at h
      exact hdne (po_stop_ne h)
    rcases fs_inv inst r d hadm hstep i u _ hm (hc.trans hT) t hle with ⟨-, hct⟩ | ⟨hpt, -⟩
    · rw [hf] at hct
      exact absurd hct (by decide)
    · exact hyne (hpt.symm.trans hp)

/-- **A `Final` robot at its start starts strictly below every other robot.** -/
theorem final_at_start {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRule r) (t : ℕ) (i : Fin k) (hf : colAt r t i = cFinal)
    (hp : r.posAt t i = inst.start i) (j : Fin k) (hji : j ≠ i) :
    inst.start i 1 < inst.start j 1 :=
  fs_main inst hinj r d hadm hstep t i hf hp j hji

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.FinalStartNC
