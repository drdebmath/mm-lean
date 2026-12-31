module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHandOffClean
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHandOffCoRadial

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a radial hand-off outside Central and Half-disk ends frozen (Lemmas 5.3.4-5.3.6)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63. Subtask of hub #1230.

**Proof.** A robot on an `EarlyRadial` leg lies inside `SED/3`, so with a mover the set is neither
Regular (`coRadial_regular_onSEC`: every point on `SEC`) nor Pre-regular (`preRegular_not_inSED3`,
Theorem 5.2.5); without a mover the swarm is frozen (`pc_frozen_iff`). Co-radial: wait for the
radial movers (`handoff_coRadial_wait`, hub #1368), then `co_radial_freezes`. Otherwise the legs are
`LegsClean` (`handoff_legs_clean`, hub #1367) and `radial_interior_freezes` applies.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 63 (time t4) with Lemmas 5.3.4, 5.3.5 | `radial_handoff_freezes` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.6, hand-off at `t1`/`t4` (pp. 61, 63). A configuration that is not Central or
Half-disk, whose robots are frozen or on radial `EarlyRadial` legs, freezes in a Regular,
Pre-regular, Valid or Invalid configuration (Co-radial: wait for the radial movers, then
`co_radial_freezes`; otherwise `radial_interior_freezes`). -/
theorem radial_handoff_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t1 : ℕ}
    (hc : ¬ IsCentral (cfgAt r t1)) (hh : ¬ IsHalfDisk (cfgAt r t1))
    (htraj : ∀ i, pcPend r t1 i = r.posAt t1 i ∨
      (EarlyRadial (cfgAt r t1) (r.posAt t1 i) (pcPend r t1 i) ∧
        SameRay ℝ (pcPend r t1 i - center (cfgAt r t1)) (r.posAt t1 i - center (cfgAt r t1)))) :
    ∃ t, t1 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  classical
  have hn' : 5 ≤ (cfgAt r t1).card := by
    have : (cfgAt r t1).card = n := by
      simp [cfgAt, Finset.card_image_of_injective _ (hI t1)]
    omega
  have hmem : ∀ i, r.posAt t1 i ∈ cfgAt r t1 := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- a robot on an `EarlyRadial` leg lies inside `SED/3`, so the set is not Regular or Pre-regular
  have hmover : ∀ i, pcPend r t1 i ≠ r.posAt t1 i →
      ¬ IsRegular (cfgAt r t1) ∧ ¬ IsPreRegular (cfgAt r t1) := by
    intro i hi
    obtain ⟨⟨-, hint, -⟩, -⟩ := (htraj i).resolve_left hi
    unfold InInt3 at hint
    refine ⟨fun hreg => ?_, fun hpre => ?_⟩
    · have hon := coRadial_regular_onSEC hn' hreg _ (hmem i)
      unfold OnSEC at hon
      have := dist_nonneg (x := r.posAt t1 i) (y := center (cfgAt r t1))
      linarith
    · have h3 : InSED3 (cfgAt r t1) (r.posAt t1 i) := by
        unfold InSED3
        exact hint.le
      exact preRegular_not_inSED3 hn' hpre _ (hmem i) h3
  by_cases hco : IsCoRadial (cfgAt r t1)
  · obtain ⟨t, ht, hz, hct, hht, hcot⟩ := handoff_coRadial_wait hn hT r hI hF hc hh hco htraj
    obtain ⟨t', ht', hz', hcl⟩ := co_radial_freezes hn hR hC hT r hI hF hz hct hht hcot
    exact ⟨t', ht.trans ht', hz', hcl⟩
  · by_cases hrp : IsRegular (cfgAt r t1) ∨ IsPreRegular (cfgAt r t1)
    · have hall : ∀ i, pcPend r t1 i = r.posAt t1 i := by
        intro i
        by_contra hi
        rcases hrp with h | h
        · exact (hmover i hi).1 h
        · exact (hmover i hi).2 h
      exact ⟨t1, le_rfl, (pc_frozen_iff r t1).2 hall,
        hrp.elim Or.inl fun h => Or.inr (Or.inl h)⟩
    · obtain ⟨hreg, hpre⟩ := not_or.1 hrp
      have hclean : LegsClean (center (cfgAt r t1)) (r.posAt t1) (pcPend r t1) :=
        handoff_legs_clean hn (hI t1) hc hh hco htraj
      exact radial_interior_freezes hn hR hC hT r hI hF ⟨hreg, hpre, hc, hh, hco⟩
        (fun i => (htraj i).imp_right And.left) hclean

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
