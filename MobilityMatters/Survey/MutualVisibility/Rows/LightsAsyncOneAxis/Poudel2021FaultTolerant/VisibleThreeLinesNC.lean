module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SeenRayNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.FinalStartNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.RecordNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.LowerFinalNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7): three robots on three start lines (`poudelProgNC`)

Piece of hub task #1789 (split), hub task #1790.  Status: PROVED from the pieces SeenRayNC (#1794), FinalStartNC (#1796), RecordNC (#1797) and LowerFinalNC (#1798, which uses CrossLineNC #1795).

| source | Lean name | status |
|---|---|---|
| [Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7 (f = 0), one start-height case | `visible_three_lines` | PROVED |

One case of `ProgressVisibleNC.visible_of_halted`: once every robot has terminated, no robot `c`
lies on the open segment between two others `a`, `b`, when `c`'s start line strictly between those of `a` (lower) and `b` (higher).

Suggested route: the counterexample case of the old program (`Counter1766.visible_of_halted_false`, `Lean/ownscratch/lane2/Refute1762.lean`): there the line partner `m` of the lower mover `a` moved onto the segment from the upper robot `c` to the later position of `a`, so `c` saw only `Final` robots South. Under `poudelProgNC` that is blocked: the move of `a` is shorter than `shadowA / 4` for the pair (its nearest seen line robot `m`, the robot `c` or a robot hiding it), so the segment from `c` to any point of the move of `a` crosses `Hor(L)` strictly on `a`'s side of `m` (`GeometryNC.destNCσ_sees_all`), while `m` moves outward (`GeometryNC.destNCσ_side`). Route: Lemma 5.1 of the paper (while a robot of the lowest non-`Final` line is not `Final`, every robot of the next line up that looks sees a non-`Final` robot South, so it is `blocked`); then `b` decides after `a` and `c` are `Final` and `destNCσ_sees_all` (hidden robots lie on rays beyond seen ones) keeps `c` off the segment from `b`'s final point to `a`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleThreeLinesNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

/-- **Final visibility, one start-height case** (`poudelProgNC`). -/
theorem visible_three_lines {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r)
    (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) (t : ℕ)
    (hall : ∀ i, ∃ t' < t, r.HaltsAt t' i) (a b c : Fin k) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hac : inst.start a 1 < inst.start c 1)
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

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleThreeLinesNC
