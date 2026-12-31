module

public import MobilityMatters.Techniques.LineSearch.CrashCover
public import MobilityMatters.Techniques.LineSearch.DoublingPlans
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.Evacuation.Models.LineCrash
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineCrash

@[expose] public section

/-!
# Evacuation on a line, three robots, one crash: the lower bound [Kupavskii2018Lower]

The row `obligation_lb_Kupavskii2018Lower_line_crash_0` of the evacuation variant `line-crash`
(restated per team, 11 Nov 2026): every algorithm of **three** robots that evacuates every
instance it admits, with one crash fault, has competitive ratio at least `5.232` (the survey's
`≈ 5.233`, rounded down; "inherited from search with crash faults").

**Evacuation is at least search.**  The goal `all` asks every robot that has not crashed to
reach the exit within `T|x|`; with three robots and at most one crash, some robot outside the
faulty set does, so the run is a search run, and the crash communication condition is the one
of linear search.  The proof is `LinearSearch.CrashLower`'s, on the instances of this model:
the reference run (`reach_on_ref`) and the pigeonhole step (`ByzantineLower.T3_le_of_reach`)
give `T ≥ (8/3)·4^{1/3} + 1 ≈ 5.2331 ≥ 5.232`.

**Not vacuous**: three robots that all walk the doubling path (`evacTriple`) evacuate every
instance with ratio `9`, crashes or not (no robot needs a message).
-/

namespace MobilityMatters.Survey.EvacuationRows.CrashLineLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.LinearSearch.Proofs (doublingPlan doublingReports doublingPlan_start doublingPlan_speed doublingPlan_domain doublingReports_reliable doublingPlan_reaches)
open MobilityMatters.Search
open MobilityMatters.Survey

noncomputable section

/-- The instance with the shape of `w` whose exit is `x` and whose crashed robots are `F`. -/
def evacInst (w : SearchInstance) (x : ℝ) (F : Finset ℕ) : SearchInstance :=
  { w with hidden := !₂[x, 0], exits := {!₂[x, 0]}, faulty := F }

/-- The instance `evacInst w x F` is well formed for the `line-crash` model whenever `w` is, the exit `x` satisfies `1 ≤ |x|` and at most one robot is crashed (`F.card ≤ 1`). The exit set is the singleton `{(x, 0)}`, the exit lies on the line axis, and the other components are inherited from `w`. Used in `reach_on_ref` (for the reference and the perturbed instances) and in `T3_le_T` (for the reference instance). -/
lemma evacInst_wellFormed {w : SearchInstance}
    (hw : WellFormed Evacuation.Models.parts_line_crash w)
    {x : ℝ} (hx : 1 ≤ |x|) {F : Finset ℕ} (hF : F.card ≤ 1) :
    WellFormed Evacuation.Models.parts_line_crash (evacInst w x F) := by
  obtain ⟨h1, -, h3, h4, h5, -, h7, h8⟩ := hw
  obtain ⟨-, -, hdom, hstart, -⟩ := h3
  refine ⟨h1, ?_, ⟨?_, ?_, hdom, hstart, Finset.mem_singleton_self _⟩, h4, h5, hF, h7, h8⟩
  · show ({!₂[x, 0]} : Finset _).card = 1
    simp
  · show (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0
    simp
  · show 1 ≤ |(!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) 0|
    simpa using hx

/-- Any two instances `evacInst w x F` and `evacInst w x' F'` have the same shape up to faults: they differ only in the exit position and the crashed set. This is the hypothesis the algorithm's communication condition (`hcomm`) needs to compare the two runs; it is applied in `reach_on_ref` with `evacInst_shape w₀.1 x H F ∅`. -/
lemma evacInst_shape (w : SearchInstance) (x x' : ℝ) (F F' : Finset ℕ) :
    SameShapeUpToFaults (evacInst w x F) (evacInst w x' F') := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [evacInst]

/-- A robot outside a set of at most one robot index, among three robots. -/
lemma exists_outside {k : ℕ} (hk : k = 3) {F : Finset ℕ} (hF : F.card ≤ 1) :
    ∃ i : Fin k, i.val ∉ F := by
  by_cases h0 : (0 : ℕ) ∈ F
  · refine ⟨⟨1, by omega⟩, fun h1 => ?_⟩
    have := Finset.card_le_one.mp hF 0 h0 1 h1
    omega
  · exact ⟨⟨0, by omega⟩, h0⟩

/-- **Every point is reached on the reference run by a robot outside any crashed set of size
`≤ 1`**, within the ratio `R ≥ T`, when the reference exit is beyond `R G`. -/
theorem reach_on_ref (alg : Evacuation.Models.model_line_crash.Algo)
    (hsol : ∀ w : Evacuation.Models.model_line_crash.World,
      Evacuation.Models.model_line_crash.admits alg w →
        Evacuation.Models.model_line_crash.Solves alg w)
    (w₀ : Evacuation.Models.model_line_crash.World)
    (hw₀ : Evacuation.Models.model_line_crash.admits alg w₀) (hk3 : alg.1.k = 3)
    {R G : ℝ} (hR : alg.1.T ≤ R) (hR0 : 0 ≤ R) (hG : 1 ≤ G) :
    ∀ x : ℝ, 1 ≤ |x| → |x| ≤ G → ∀ F : Finset ℕ, F.card ≤ 1 →
      ∃ i : Fin alg.1.k, i.val ∉ F ∧ ∃ e, 0 ≤ e ∧ e ≤ R * |x| ∧
        alg.1.γ (evacInst w₀.1 (R * G + 1) ∅) alg.1.coins i e = !₂[x, 0] := by
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := alg.2
  have hwf₀ : WellFormed Evacuation.Models.parts_line_crash w₀.1 := w₀.2
  have hstart₀ : w₀.1.start = 0 := hwf₀.2.2.1.2.2.2.1
  set H := R * G + 1 with hH
  have hRG : 0 ≤ R * G := mul_nonneg hR0 (by linarith)
  have hH1 : 1 ≤ |H| := by rw [abs_of_pos (by linarith)]; linarith
  have hwref : WellFormed Evacuation.Models.parts_line_crash (evacInst w₀.1 H ∅) :=
    evacInst_wellFormed hwf₀ hH1 (by simp)
  intro x hx hxG F hF
  have hw : WellFormed Evacuation.Models.parts_line_crash (evacInst w₀.1 x F) :=
    evacInst_wellFormed hwf₀ hx hF
  have hs := hsol ⟨evacInst w₀.1 x F, hw⟩ hw₀
  change withinOf Evacuation.Models.parts_line_crash
    (taskStrategyOf Evacuation.Models.parts_line_crash alg.1 (evacInst w₀.1 x F))
    (evacInst w₀.1 x F) at hs
  obtain ⟨i, hiF⟩ := exists_outside hk3 hF
  obtain ⟨t, ht0, htT, e, he, hγ⟩ := hs i hiF
  have he' : e = !₂[x, 0] := Finset.mem_singleton.mp he
  rw [he'] at hγ
  have hT : (taskStrategyOf Evacuation.Models.parts_line_crash alg.1
      (evacInst w₀.1 x F)).T = alg.1.T * dist (evacInst w₀.1 x F).start
        (evacInst w₀.1 x F).hidden := rfl
  have hdist : dist (evacInst w₀.1 x F).start (evacInst w₀.1 x F).hidden = |x| := by
    show dist w₀.1.start !₂[x, 0] = |x|
    rw [hstart₀, LinearSearch.CrashLower.dist_zero_line]
  rw [hT, hdist] at htT
  have htR : t ≤ R * |x| := htT.trans (mul_le_mul_of_nonneg_right hR (abs_nonneg x))
  have htH : t < H := by
    have : R * |x| ≤ R * G := mul_le_mul_of_nonneg_left hxG hR0
    linarith
  have hlipW : ∀ w, WellFormed Evacuation.Models.parts_line_crash w → ∀ (j : Fin alg.1.k) s u,
      0 ≤ s → s ≤ u →
        dist (alg.1.γ w alg.1.coins j s) (alg.1.γ w alg.1.coins j u) ≤ u - s := by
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
      alg.1.γ (evacInst w₀.1 x F) alg.1.coins j s ≠
        alg.1.γ (evacInst w₀.1 H ∅) alg.1.coins j s →
      ∃ j' s', 0 ≤ s' ∧ s' ≤ s ∧
        ((j'.val ∉ F ∧ alg.1.γ (evacInst w₀.1 x F) alg.1.coins j' s' = !₂[x, 0]) ∨
          alg.1.γ (evacInst w₀.1 H ∅) alg.1.coins j' s' = !₂[H, 0]) := by
    intro s _ j hne
    obtain ⟨j', u, -, hus, hnews⟩ := hcomm _ _ hw hwref (evacInst_shape w₀.1 x H F ∅)
      alg.1.coins j s hne
    rcases hnews with ⟨-, hj', s', hs'0, hs'u, hs'⟩ | ⟨-, -, s', hs'0, hs'u, hs'⟩
    · exact ⟨j', s', hs'0, by linarith, Or.inl ⟨hj', hs'⟩⟩
    · exact ⟨j', s', hs'0, by linarith, Or.inr hs'⟩
  obtain ⟨i', hi', e, he0, het, hge⟩ := LinearSearch.CrashLower.follow_team
    (nf := fun j => j.val ∉ F)
    (hlipW _ hw) (hlipW _ hwref)
    (fun j => by rw [hstart _ hw alg.1.coins j]; exact hstart₀)
    (fun j => by rw [hstart _ hwref alg.1.coins j]; exact hstart₀)
    hx0 (P' := !₂[H, 0])
    (by rw [LinearSearch.CrashLower.dist_zero_line, abs_of_pos (by linarith)]) ht0 htH
    ⟨i, hiF, hγ⟩ hagree
  exact ⟨i', hi', e, he0, het.trans htR, hge⟩

/-- **Three robots, one crash: the evacuation ratio is at least `(8/3)·4^{1/3} + 1`.** -/
theorem T3_le_T (alg : Evacuation.Models.model_line_crash.Algo)
    (hsol : ∀ w : Evacuation.Models.model_line_crash.World,
      Evacuation.Models.model_line_crash.admits alg w →
        Evacuation.Models.model_line_crash.Solves alg w)
    (w₀ : Evacuation.Models.model_line_crash.World)
    (hw₀ : Evacuation.Models.model_line_crash.admits alg w₀)
    (hk : alg.1.k = 3) : LinearSearch.CrashLine.T3 ≤ alg.1.T := by
  apply LinearSearch.ByzantineLower.T3_le_of_reach hk
  intro R G hR hR0 hG
  obtain ⟨-, hstart, hspeed, -, -, -, -, -⟩ := alg.2
  have hwf₀ : WellFormed Evacuation.Models.parts_line_crash w₀.1 := w₀.2
  have hstart₀ : w₀.1.start = 0 := hwf₀.2.2.1.2.2.2.1
  have hH1 : 1 ≤ |R * G + 1| := by
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have hwref : WellFormed Evacuation.Models.parts_line_crash (evacInst w₀.1 (R * G + 1) ∅) :=
    evacInst_wellFormed hwf₀ hH1 (by simp)
  refine ⟨alg.1.γ (evacInst w₀.1 (R * G + 1) ∅) alg.1.coins, fun j => ?_,
    fun j s t hs hst => ?_, reach_on_ref alg hsol w₀ hw₀ hk hR hR0 hG⟩
  · rw [hstart _ hwref alg.1.coins j]; exact hstart₀
  · have := hspeed _ hwref j s t hs hst
    linarith

/-! ## The row -/

/-- **Row `obligation_lb_Kupavskii2018Lower_line_crash_0`** of the evacuation variant
`line-crash`, exactly as generated (per team, 11 Nov 2026): every algorithm of three robots that
evacuates every instance it admits, with one crash, has competitive ratio at least `5.232`. -/
theorem obligation_lb_Kupavskii2018Lower_line_crash_0 :
    Claims.evacuation.obligation_lb_Kupavskii2018Lower_line_crash_0
      Evacuation.Models.model_line_crash Evacuation.Models.model_line_crash_assumptions := by
  apply RNeedsAt.of_attained
  intro alg hsol w₀ hw₀ hD
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hcost : Evacuation.Models.model_line_crash.cost alg w₀ = alg.1.T := by
    show alg.1.dist.expect
        (fun _ => measureOf Evacuation.Models.parts_line_crash alg.1 w₀.1) = _
    have hmeasure : measureOf Evacuation.Models.parts_line_crash alg.1 w₀.1 =
        alg.1.T := rfl
    rw [hmeasure, SearchDistribution.expect_const]
  have hk : alg.1.k = 3 := by
    have h3 : w₀.1.k = 3 := hD
    have : w₀.1.k = alg.1.k := hw₀
    omega
  rw [hcost]
  exact le_trans LinearSearch.ByzantineLower.T3_ge_5232 (T3_le_T alg hsol w₀ hw₀ hk)

/-! ## A solver of the same model: three robots on the doubling path -/

/-- **Three robots that all walk the doubling path**: each reaches the exit within nine times
its distance, so every robot that has not crashed evacuates, with no message. -/
def evacTriple : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := doublingPlan
  T := 9
  reports := doublingReports

/-- The doubling triple `evacTriple` is an admissible strategy for `Evacuation.Models.parts_line_crash`: three robots at speed `1` that start at the origin, stay on the line axis, send no messages, and whose reports are reliable (`doublingReports_reliable`). Used to build `evacTripleAlg`. -/
theorem evacTriple_admissible : Admissible Evacuation.Models.parts_line_crash evacTriple := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 1 ≤ 3
    norm_num
  · intro w hw r i
    obtain ⟨-, -, hdom, -⟩ := hw
    obtain ⟨-, -, -, hstart, -⟩ := hdom
    show doublingPlan w r i 0 = w.start
    rw [doublingPlan_start, hstart]
  · intro w _ i
    exact doublingPlan_speed w evacTriple.coins i
  · intro w hw r i t _
    obtain ⟨-, -, hdom, -⟩ := hw
    obtain ⟨-, -, hdomaxis, -, -⟩ := hdom
    rw [hdomaxis]
    exact doublingPlan_domain w r i t
  · intro w w' _ _ _ r i s hne
    exact absurd rfl hne
  · intro w _
    exact ⟨fun i _ => doublingReports_reliable w i,
      fun i _ t y h => (doublingReports_reliable w i).2 t y h⟩
  · intro _ w r r' i t
    rfl
  · intro _ i
    rfl

def evacTripleAlg : Evacuation.Models.model_line_crash.Algo :=
  ⟨evacTriple, evacTriple_admissible⟩

/-- `evacTripleAlg` solves every instance of the `line-crash` model: each robot outside the crashed set reaches the exit within time `9 · dist start hidden`, by `doublingPlan_reaches`. Used in `crash_nonvacuous`. -/
theorem evacTriple_solves (w : Evacuation.Models.model_line_crash.World) :
    Evacuation.Models.model_line_crash.Solves evacTripleAlg w := by
  have hw : WellFormed Evacuation.Models.parts_line_crash w.1 := w.2
  obtain ⟨-, -, hdom, -⟩ := hw
  obtain ⟨hh1, hlex, -, hstart, hmem⟩ := hdom
  have hx : 1 ≤ |w.1.hidden 0| := hlex
  show ∀ i : Fin 3, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ evacTriple.T * dist w.1.start w.1.hidden ∧
    ∃ e ∈ w.1.exits, evacTriple.γ w.1 evacTriple.coins i t = e
  intro i _
  obtain ⟨t, ht0, ht1, ht2⟩ := doublingPlan_reaches (k := 3) w.1 i hstart hh1 hx
  exact ⟨t, ht0, ht1, w.1.hidden, hmem, ht2⟩

/-- **Non-vacuity**: the doubling triple solves every instance of the model, and the model has
an instance of three robots that it admits. -/
theorem crash_nonvacuous :
    (∀ w : Evacuation.Models.model_line_crash.World,
      Evacuation.Models.model_line_crash.admits evacTripleAlg w →
        Evacuation.Models.model_line_crash.Solves evacTripleAlg w) ∧
    ∃ w : Evacuation.Models.model_line_crash.World,
      Evacuation.Models.model_line_crash.admits evacTripleAlg w ∧
        Evacuation.Models.model_line_crash.team w = 3 := by
  refine ⟨fun w _ => evacTriple_solves w, ?_⟩
  obtain ⟨w, hw⟩ := admits_line_instance Evacuation.Models.axes_line_crash _
    evacTripleAlg (show Problems.RobotsAny 3 by simp [Problems.RobotsAny]) (show 1 ≤ 3 by norm_num)
    rfl rfl trivial (fun h => nomatch h)
  exact ⟨w, hw, hw⟩

end

end MobilityMatters.Survey.EvacuationRows.CrashLineLower
