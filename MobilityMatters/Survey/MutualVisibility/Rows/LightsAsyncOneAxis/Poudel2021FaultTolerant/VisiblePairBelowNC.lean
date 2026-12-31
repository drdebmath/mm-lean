module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SeenRayNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.FinalStartNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.RecordNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.LowerFinalNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7): `a`, `c` line-mates below `b`'s line (`poudelProgNC`)

Stub of hub task #1789 (split), proved in hub task #1791.  Status: PROVED (CONDITIONAL: on the
stubs `LowerFinalNC.lower_final` (#1798), `FinalStartNC.final_at_start` (#1796),
`RecordNC.moved_record` (#1797) and `SeenRayNC.seen_ray` (#1794), the shared pieces of #1790).

| source | Lean name | status |
|---|---|---|
| [Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7 (f = 0), one start-height case | `visible_pair_below` | PROVED (CONDITIONAL: the four #1790 pieces) |

One case of `ProgressVisibleNC.visible_of_halted`: once every robot has terminated, no robot `c`
lies on the open segment between two others `a`, `b`, when `a`, `c` on one start line strictly below that of `b`.

Route (as `VisibleThreeLinesNC.visible_three_lines`, which uses only that the start lines of `a`
and `c` are strictly below that of `b`): `b` is `Final` at `t`; it is not at its start, since a
`Final` robot at its start is strictly the lowest (`final_at_start`, Lemma 5.3).  So it moved on a
decision taken at some `s < t`, unblocked (`moved_record`); by Lemma 5.1 (`lower_final`) every robot
of a lower start line, `a` and `c` among them, was `Final` at `s`, so they stay where they were
(`final_stays`).  Every robot lies on a ray from `b`'s start through a robot `b` saw at `s`
(`seen_ray`), and the North cone (`GeometryNC.destNCσ_sees_all`, Algorithm 4 l. 7, 10, 20-23, 28-31)
keeps `c` off the segment from any point of `b`'s move to `a`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisiblePairBelowNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

/-- **Final visibility, one start-height case** (`poudelProgNC`). -/
theorem visible_pair_below {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r)
    (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) (t : ℕ)
    (hall : ∀ i, ∃ t' < t, r.HaltsAt t' i) (a b c : Fin k) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hac : inst.start a 1 = inst.start c 1)
    (hcb1 : inst.start c 1 < inst.start b 1) :
    r.posAt t c ∉ openSegment ℝ (r.posAt t a) (r.posAt t b) := by
  have hinjt : ∀ s, Function.Injective (r.posAt s) := by
    intro s x y hxy
    by_contra h
    have hs := hsafe s
    unfold NoCollisionOn at hs
    exact hs x (Finset.mem_univ _) y (Finset.mem_univ _) h hxy
  obtain ⟨tb, htb, hhb⟩ := hall b
  have hfb : colAt r t b = Program.cFinal := by
    have h1 := halts_final inst r d hadm hstep hhb
    have h2 := colour_mono inst r d hadm hstep htb.le b
    rw [h1] at h2
    exact pf_final_max h2
  have hmov : r.posAt t b ≠ inst.start b := by
    intro hp
    have := FinalStartNC.final_at_start inst hinj r d hadm hstep t b hfb hp a hab
    linarith
  obtain ⟨s, hst, σ, hR, hnb, hq⟩ := RecordNC.moved_record inst r d hadm hstep t b hmov
  have hoff : colAt r s b = Program.cOff := hR.2.2.2.1
  have hps : r.posAt s b = inst.start b := hR.2.2.2.2
  have hfa := LowerFinalNC.lower_final inst hinj r d hadm hstep hsafe s b a hoff hnb
    (by linarith)
  have hfc := LowerFinalNC.lower_final inst hinj r d hadm hstep hsafe s b c hoff hnb hcb1
  have hpa : r.posAt t a = r.posAt s a := final_stays inst r d hadm hstep hst.le a hfa
  have hpc : r.posAt t c = r.posAt s c := final_stays inst r d hadm hstep hst.le c hfc
  have hray : ∀ l, l ≠ b → ∃ x ∈ SafetySight.gview (SafetyNC.ncC r s) b,
      x.1 ≠ inst.start b ∧ ∃ α : ℝ, 1 ≤ α ∧
        r.posAt s l = inst.start b + α • (x.1 - inst.start b) := by
    intro l hl
    obtain ⟨m, hmb, hsee, -, α, hα, heq⟩ :=
      SeenRayNC.seen_ray (fun l => r.posAt s l) (hinjt s) b l hl
    refine ⟨SafetyNC.ncC r s m, (SafetySight.mem_gview _ b _).2 ⟨m, Or.inr ⟨hmb, hsee⟩, rfl⟩,
      ?_, α, hα, ?_⟩
    · show r.posAt s m ≠ inst.start b
      rw [← hps]
      exact fun h => hmb (hinjt s h)
    · show r.posAt s l = inst.start b + α • (r.posAt s m - inst.start b)
      rw [← hps]
      exact heq
  have hq' : r.posAt t b ∈ segment ℝ (inst.start b)
      (GeometryNC.destNCσ σ (inst.start b) (SafetySight.gview (SafetyNC.ncC r s) b)) := hq
  have key := GeometryNC.destNCσ_sees_all σ hR.1 (inst.start b)
    (SafetySight.gview (SafetyNC.ncC r s) b) {x | x = r.posAt s a ∨ x = r.posAt s c}
    (by
      rintro x (rfl | rfl)
      · exact hray a hab
      · exact hray c hcb)
    (r.posAt t b) hq' hmov (r.posAt s a) (Or.inl rfl) (r.posAt s c) (Or.inr rfl)
    (fun h => hca (hinjt s h))
  intro hmem
  rw [hpa, hpc, openSegment_symm] at hmem
  exact key (openSegment_subset_segment ℝ _ _ hmem)


end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisiblePairBelowNC
