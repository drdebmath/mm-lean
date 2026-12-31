module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCentralHalf

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the early phases (Central, Half-disk, Co-radial) end frozen

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.3.4-5.3.6 pp. 59-62 (procedures Central,
Half-disk and Co-radial). Subtask of #963.

Time 0 is frozen, because every robot is idle. A Regular or Pre-regular configuration, and any
configuration that is not Central, not Half-disk and not Co-radial, already discharges the
conclusion. A Central or Half-disk start is Lemma 5.3.6, and a Co-radial start that is neither is
Lemma 5.3.5. Both conclude a frozen Regular, Pre-regular, Valid or Invalid configuration; Valid or
Invalid is not Co-radial and not Half-disk, and a set of at least two points that is not Co-radial
is not Central.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4-5.3.6 pp. 59-62 | `early_phases_freeze` | PROVED (from #1229 `co_radial_freezes` and #1230 `central_or_half_freezes`, which use #1228 `radial_interior_freezes`) |
| §4.1, a Central set of two or more points is Co-radial | `not_central_of_not_coRadial` | PROVED |
| Valid or Invalid discharges the class trichotomy | `early_class_exit` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- A Central set of at least two points is Co-radial: the centre and any other point lie on one
ray, since `SameRay ℝ 0 v` holds. -/
theorem not_central_of_not_coRadial {S : Finset P} (h2 : 2 ≤ S.card) (hnco : ¬ IsCoRadial S) :
    ¬ IsCentral S := by
  intro hcent
  apply hnco
  have hlt : 1 < S.card := by omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hlt
  have hother : ∃ y ∈ S, y ≠ center S := by
    by_cases ha0 : a = center S
    · exact ⟨b, hb, fun h => hab (ha0.trans h.symm)⟩
    · exact ⟨a, ha, ha0⟩
  obtain ⟨y, hy, hyne⟩ := hother
  exact ⟨center S, hcent, y, hy, hyne.symm, Or.inl (sub_self _)⟩

/-- Valid or Invalid gives the third branch of `early_phases_freeze`; Regular and Pre-regular are
the first two. -/
theorem early_class_exit {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {t : ℕ}
    (h : IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
      IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) :
    IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
      (¬ IsCentral (cfgAt r t) ∧ ¬ IsHalfDisk (cfgAt r t) ∧ ¬ IsCoRadial (cfgAt r t)) := by
  rcases h with hreg | hpre | hval | hinv
  · exact Or.inl hreg
  · exact Or.inr (Or.inl hpre)
  · rcases hval with ⟨_h5, hco, hh, _⟩
    exact Or.inr (Or.inr ⟨not_central_of_not_coRadial (by omega) hco, hh, hco⟩)
  · rcases hinv with ⟨_h5, hco, hh, _⟩
    exact Or.inr (Or.inr ⟨not_central_of_not_coRadial (by omega) hco, hh, hco⟩)

/-- Lemmas 5.3.4-5.3.6: a fair collision-free run that never reaches the goal is frozen at some
time in a Regular or Pre-regular configuration, or in one that is not Central, not Half-disk and not
Co-radial (a Valid or Invalid configuration). -/
theorem early_phases_freeze {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) :
    ∃ t, FrozenAt r t ∧ (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
      (¬ IsCentral (cfgAt r t) ∧ ¬ IsHalfDisk (cfgAt r t) ∧ ¬ IsCoRadial (cfgAt r t))) := by
  -- Every robot starts idle, so the swarm is frozen. `h0` and `hG` are the phase-start hypotheses;
  -- the freeze does not case on the goal.
  have hF0 : FrozenAt r 0 := by
    intro i
    rw [show (r.state 0).phase i = .idle from rfl]
    trivial
  have _h0 : Function.Injective (r.posAt 0) := h0
  have _hG : ¬ UniformCircleFormation.Goal r.posAt := hG
  by_cases hreg : IsRegular (cfgAt r 0)
  · exact ⟨0, hF0, Or.inl hreg⟩
  by_cases hpre : IsPreRegular (cfgAt r 0)
  · exact ⟨0, hF0, Or.inr <| Or.inl hpre⟩
  by_cases hcen : IsCentral (cfgAt r 0)
  · obtain ⟨t, -, hFt, hcl⟩ :=
      central_or_half_freezes hn hR hC hT r hI hF hF0 (Or.inl hcen)
    exact ⟨t, hFt, early_class_exit hcl⟩
  by_cases hhalf : IsHalfDisk (cfgAt r 0)
  · obtain ⟨t, -, hFt, hcl⟩ :=
      central_or_half_freezes hn hR hC hT r hI hF hF0 (Or.inr hhalf)
    exact ⟨t, hFt, early_class_exit hcl⟩
  by_cases hco : IsCoRadial (cfgAt r 0)
  · obtain ⟨t, -, hFt, hcl⟩ :=
      co_radial_freezes hn hR hC hT r hI hF hF0 hcen hhalf hco
    exact ⟨t, hFt, early_class_exit hcl⟩
  exact ⟨0, hF0, Or.inr <| Or.inr ⟨hcen, hhalf, hco⟩⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
