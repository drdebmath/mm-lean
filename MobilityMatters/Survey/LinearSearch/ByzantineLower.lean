module

public import MobilityMatters.Techniques.LineSearch.CrashCover
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.LinearSearch.CrashLower

@[expose] public section

/-!
# Three robots on a line, one Byzantine fault: the lower bound [Kupavskii2018Lower]

The row `obligation_lb_Kupavskii2018Lower_line_byzantine_0` (restated per team, 11 Nov 2026):
every algorithm of **three** robots that finds the target in every instance it admits, with one
Byzantine robot, has competitive ratio at least `5.22` (the survey's `≈ 5.23`, rounded down).

**A crash adversary is a Byzantine adversary.**  The instances of the proof have Byzantine
robots that claim nothing (`lies := none`): such a robot is silent, as a crashed one.  Then the
news of the Byzantine communication condition (a difference between the messages of a robot in
two runs) is a discovery by a robot that is not faulty, or a discovery of the far target of the
reference run, exactly as with crashes; and `CrashLower.follow_team` gives the common reference
run.  The rest is `CrashLower`: every point is reached on the reference run by two distinct
robots, one robot reaches both `y` and `−y` (pigeonhole), and `CrashLower.pure_three` bounds the
ratio by `(8/3)·4^{1/3} + 1 ≈ 5.2331`.  The pigeonhole step is stated here once for any model
(`T3_le_of_reach`), so that the evacuation row of `line-crash` uses it too.

**Not vacuous**: the honest triple (`Proofs.tripleAlgorithm`, three robots that all walk the
doubling path) solves every instance of the model with three robots.
-/

namespace MobilityMatters.Survey.LinearSearch.ByzantineLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Search
open MobilityMatters.Survey.LinearSearch

noncomputable section

/-! ## The Byzantine instances with silent liars -/

/-- The instance with the shape of `w` whose target is `x`, whose Byzantine robots are `F`, and
whose Byzantine robots claim nothing (they are silent, as crashed robots). -/
def byzInst (w : SearchInstance) (x : ℝ) (F : Finset ℕ) : SearchInstance :=
  { w with hidden := !₂[x, 0], exits := {!₂[x, 0]}, faulty := F, lies := fun _ _ => none }

/-- **`byzInst` stays well formed.** If `w` is a well-formed instance of `parts_line_byzantine`, the target `x` satisfies `1 ≤ |x|` and `F` has at most one robot, then `byzInst w x F` is well formed: a single exit on the line, same start and robot count, at most one Byzantine robot. Used in `reach_on_ref` (for target `x` and for the reference target `R * G + 1`) and in `T3_le_T` (reference run). -/
lemma byzInst_wellFormed {w : SearchInstance} (hw : WellFormed Models.parts_line_byzantine w)
    {x : ℝ} (hx : 1 ≤ |x|) {F : Finset ℕ} (hF : F.card ≤ 1) :
    WellFormed Models.parts_line_byzantine (byzInst w x F) := by
  obtain ⟨h1, -, h3, h4, h5, -, h7, h8⟩ := hw
  obtain ⟨-, -, hdom, hstart, -⟩ := h3
  refine ⟨h1, ?_, ⟨?_, ?_, hdom, hstart, Finset.mem_singleton_self _⟩, h4, h5, hF, h7, h8⟩
  · show ({!₂[x, 0]} : Finset _).card = 1
    simp
  · show (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0
    simp
  · show 1 ≤ |(!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) 0|
    simpa using hx

/-- **Any two `byzInst` of one base instance have the same shape up to faults**: only the target, the faulty set and the (silent) claims differ, which `SameShapeUpToFaults` permits. This lets the communication condition compare the run with target `x` and faulty set `F` against the reference run (target `H`, `F = ∅`); used in `reach_on_ref` (`hagree`). -/
lemma byzInst_shape (w : SearchInstance) (x x' : ℝ) (F F' : Finset ℕ) :
    SameShapeUpToFaults (byzInst w x F) (byzInst w x' F') := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [byzInst]

/-- **The message of a robot with silent liars**: a faulty robot sends nothing; another robot
announces the target when it is on it. -/
lemma message_byzInst (alg : SearchStrategy) (w : SearchInstance) (x : ℝ) (F : Finset ℕ)
    (r : Fin alg.k → ℝ) (j : Fin alg.k) (u : ℝ) :
    Model.Faults.Byzantine.message alg (byzInst w x F) r j u =
      if j.val ∈ F then none
      else if alg.γ (byzInst w x F) r j u = !₂[x, 0] then some !₂[x, 0] else none := rfl

/-- **Every point is reached on the reference run by a robot outside any faulty set of size
`≤ 1`**, within the ratio `R ≥ T`, when the reference target is beyond `R G`: the Byzantine
counterpart of `CrashLower.reach_on_ref`. -/
theorem reach_on_ref (alg : Models.model_line_byzantine.Algo)
    (hsol : ∀ w : Models.model_line_byzantine.World, Models.model_line_byzantine.admits alg w →
      Models.model_line_byzantine.Solves alg w)
    (w₀ : Models.model_line_byzantine.World) (hw₀ : Models.model_line_byzantine.admits alg w₀)
    {R G : ℝ} (hR : alg.1.T ≤ R) (hR0 : 0 ≤ R) (hG : 1 ≤ G) :
    ∀ x : ℝ, 1 ≤ |x| → |x| ≤ G → ∀ F : Finset ℕ, F.card ≤ 1 →
      ∃ i : Fin alg.1.k, i.val ∉ F ∧ ∃ e, 0 ≤ e ∧ e ≤ R * |x| ∧
        alg.1.γ (byzInst w₀.1 (R * G + 1) ∅) alg.1.coins i e = !₂[x, 0] := by
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := alg.2
  have hwf₀ : WellFormed Models.parts_line_byzantine w₀.1 := w₀.2
  have hstart₀ : w₀.1.start = 0 := hwf₀.2.2.1.2.2.2.1
  set H := R * G + 1 with hH
  have hRG : 0 ≤ R * G := mul_nonneg hR0 (by linarith)
  have hH1 : 1 ≤ |H| := by rw [abs_of_pos (by linarith)]; linarith
  have hwref : WellFormed Models.parts_line_byzantine (byzInst w₀.1 H ∅) :=
    byzInst_wellFormed hwf₀ hH1 (by simp)
  intro x hx hxG F hF
  have hw : WellFormed Models.parts_line_byzantine (byzInst w₀.1 x F) :=
    byzInst_wellFormed hwf₀ hx hF
  have hs := hsol ⟨byzInst w₀.1 x F, hw⟩ hw₀
  change withinOf Models.parts_line_byzantine
    (taskStrategyOf Models.parts_line_byzantine alg.1 (byzInst w₀.1 x F))
    (byzInst w₀.1 x F) at hs
  obtain ⟨i, t, hiF, ht0, htT, hγ⟩ := hs.1
  have hT : (taskStrategyOf Models.parts_line_byzantine alg.1
      (byzInst w₀.1 x F)).T = alg.1.T := rfl
  have hdist : dist (byzInst w₀.1 x F).start (byzInst w₀.1 x F).hidden = |x| := by
    show dist w₀.1.start !₂[x, 0] = |x|
    rw [hstart₀, CrashLower.dist_zero_line]
  rw [hT, hdist] at htT
  have htR : t ≤ R * |x| := htT.trans (mul_le_mul_of_nonneg_right hR (abs_nonneg x))
  have htH : t < H := by
    have : R * |x| ≤ R * G := mul_le_mul_of_nonneg_left hxG hR0
    linarith
  have hlipW : ∀ w, WellFormed Models.parts_line_byzantine w → ∀ (j : Fin alg.1.k) s u, 0 ≤ s →
      s ≤ u → dist (alg.1.γ w alg.1.coins j s) (alg.1.γ w alg.1.coins j u) ≤ u - s := by
    intro w hw' j s u hs hsu
    have := hspeed w hw' j s u hs hsu
    linarith
  have hx0 : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h
    simp at this
    rw [this, abs_zero] at hx
    linarith
  have hagree : ∀ s, 0 ≤ s → ∀ j : Fin alg.1.k,
      alg.1.γ (byzInst w₀.1 x F) alg.1.coins j s ≠
        alg.1.γ (byzInst w₀.1 H ∅) alg.1.coins j s →
      ∃ j' s', 0 ≤ s' ∧ s' ≤ s ∧
        ((j'.val ∉ F ∧ alg.1.γ (byzInst w₀.1 x F) alg.1.coins j' s' = !₂[x, 0]) ∨
          alg.1.γ (byzInst w₀.1 H ∅) alg.1.coins j' s' = !₂[H, 0]) := by
    intro s _ j hne
    obtain ⟨j', u, hu0, hus, hnews⟩ := hcomm _ _ hw hwref (byzInst_shape w₀.1 x H F ∅)
      alg.1.coins j s hne
    have hm : Model.Faults.Byzantine.message alg.1 (byzInst w₀.1 x F) alg.1.coins j' u ≠
        Model.Faults.Byzantine.message alg.1 (byzInst w₀.1 H ∅) alg.1.coins j' u := hnews.2
    rw [message_byzInst, message_byzInst] at hm
    refine ⟨j', u, hu0, hus, ?_⟩
    by_cases hr : alg.1.γ (byzInst w₀.1 H ∅) alg.1.coins j' u = !₂[H, 0]
    · exact Or.inr hr
    · left
      simp only [Finset.notMem_empty, hr, ↓reduceIte] at hm
      by_cases hjF : j'.val ∈ F
      · simp [hjF] at hm
      · by_cases hx' : alg.1.γ (byzInst w₀.1 x F) alg.1.coins j' u = !₂[x, 0]
        · exact ⟨hjF, hx'⟩
        · simp [hjF, hx'] at hm
  obtain ⟨i', hi', e, he0, het, hge⟩ := CrashLower.follow_team (nf := fun j => j.val ∉ F)
    (hlipW _ hw) (hlipW _ hwref)
    (fun j => by rw [hstart _ hw alg.1.coins j]; exact hstart₀)
    (fun j => by rw [hstart _ hwref alg.1.coins j]; exact hstart₀)
    hx0 (P' := !₂[H, 0])
    (by rw [CrashLower.dist_zero_line, abs_of_pos (by linarith)]) ht0 htH ⟨i, hiF, hγ⟩ hagree
  exact ⟨i', hi', e, he0, het.trans htR, hge⟩

/-- **Three robots, one Byzantine fault: `T ≥ (8/3)·4^{1/3} + 1`.** -/
theorem T3_le_T (alg : Models.model_line_byzantine.Algo)
    (hsol : ∀ w : Models.model_line_byzantine.World, Models.model_line_byzantine.admits alg w →
      Models.model_line_byzantine.Solves alg w)
    (w₀ : Models.model_line_byzantine.World) (hw₀ : Models.model_line_byzantine.admits alg w₀)
    (hk : alg.1.k = 3) : CrashLine.T3 ≤ alg.1.T := by
  apply T3_le_of_reach hk
  intro R G hR hR0 hG
  obtain ⟨-, hstart, hspeed, -, -, -, -, -⟩ := alg.2
  have hwf₀ : WellFormed Models.parts_line_byzantine w₀.1 := w₀.2
  have hstart₀ : w₀.1.start = 0 := hwf₀.2.2.1.2.2.2.1
  have hH1 : 1 ≤ |R * G + 1| := by
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have hwref : WellFormed Models.parts_line_byzantine (byzInst w₀.1 (R * G + 1) ∅) :=
    byzInst_wellFormed hwf₀ hH1 (by simp)
  refine ⟨alg.1.γ (byzInst w₀.1 (R * G + 1) ∅) alg.1.coins, fun j => ?_, fun j s t hs hst => ?_,
    reach_on_ref alg hsol w₀ hw₀ hR hR0 hG⟩
  · rw [hstart _ hwref alg.1.coins j]; exact hstart₀
  · have := hspeed _ hwref j s t hs hst
    linarith

/-! ## The row -/

/-- **Row `obligation_lb_Kupavskii2018Lower_line_byzantine_0`**, exactly as generated (per
team, 11 Nov 2026): every algorithm of three robots that finds the target in every instance it
admits, with one Byzantine robot, has competitive ratio at least `5.22`. -/
theorem obligation_lb_Kupavskii2018Lower_line_byzantine_0 :
    Claims.linear_search.obligation_lb_Kupavskii2018Lower_line_byzantine_0
      Models.model_line_byzantine rfl := by
  apply RNeedsAt.of_attained
  intro alg hsol w₀ hw₀ hD
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hcost : Models.model_line_byzantine.cost alg w₀ = alg.1.T := by
    show alg.1.dist.expect
        (fun _ => measureOf Models.parts_line_byzantine alg.1 w₀.1) = _
    have hmeasure : measureOf Models.parts_line_byzantine alg.1 w₀.1 =
        alg.1.T := rfl
    rw [hmeasure, SearchDistribution.expect_const]
  have hk : alg.1.k = 3 := by
    have h3 : w₀.1.k = 3 := hD
    have : w₀.1.k = alg.1.k := hw₀
    omega
  rw [hcost]
  exact le_trans T3_ge_522 (T3_le_T alg hsol w₀ hw₀ hk)

/-- **Non-vacuity**: the honest triple (three robots on the doubling path) is an algorithm of the
same model that solves every instance it admits, and it admits an instance of three robots. -/
theorem byzantine_nonvacuous :
    (∀ w : Models.model_line_byzantine.World,
      Models.model_line_byzantine.admits Proofs.tripleAlgorithm w →
        Models.model_line_byzantine.Solves Proofs.tripleAlgorithm w) ∧
    ∃ w : Models.model_line_byzantine.World,
      Models.model_line_byzantine.admits Proofs.tripleAlgorithm w ∧
        Models.model_line_byzantine.team w = 3 := by
  refine ⟨fun w hw => Proofs.tripleStrategy_solves w hw, ?_⟩
  obtain ⟨w, hw⟩ := admits_line_instance Models.axes_line_byzantine _ Proofs.tripleAlgorithm
    (show Problems.RobotsAny 3 by simp [Problems.RobotsAny]) (by norm_num [Proofs.tripleAlgorithm,
      Proofs.tripleStrategy]) rfl rfl trivial (fun h => nomatch h)
  exact ⟨w, hw, hw⟩

end

end MobilityMatters.Survey.LinearSearch.ByzantineLower
