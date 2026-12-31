module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.GeneralProofs
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Protocol

@[expose] public section

/-!
Phase 1 when the leftmost column holds two or more robots and some robot lies to its right ([Bose2021Opaque] §5.1 Alg 2, Thm 3 remaining case).

Subtask of hub task 932 ([Bose2021Opaque] Thm 7, sufficiency).  Status: PROVED (from the #2018 pieces in `GeneralProofs`; `hn` is unused but kept, as the stub fixes the statement).
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs

theorem phaseOne_general {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hn : F.card = n) (p : Config n) (hp : Function.Injective p)
    (hmir : ¬ MirrorPaired p) (hcase₁ : ¬ UniqueLeftmost p) (hcase₂ : ¬ SameColumn p)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun (runRule phaseTwo form F) g fr tr ev) (hax : OneAxis fr)
    (h0 : g 0 = initial p) :
    ∃ t, Boundary (runRule phaseTwo form F) (g t) := by
  obtain ⟨a, b, r, hl⟩ := generalLayout_exists p hp hcase₁ hcase₂
  let rule : Rule n := runRule phaseTwo form F
  have hr : GeneralRules p a b r rule :=
    generalRules hl phaseTwo form F hF (fun _ hs hf => generalSightFacts hl hs hf)
  by_contra hboundary
  have hnotFinished (t : ℕ) (hi : GeneralInvariant p a b r rule (g t)) :
      ¬ GeneralFinished a b (g t) := fun hf =>
    hboundary ⟨t, generalFinished_boundary hl hmir hi hf⟩
  have hinitial : GeneralInvariant p a b r rule (initial p) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i _ _
      exact ⟨rfl, rfl⟩
    · intro i he
      rcases he with ha | hb
      · subst i
        change p a 0 = p a 0 ∧ 2 * p a 1 - r ≤ p a 1 ∧ p a 1 ≤ p a 1
        exact ⟨rfl, by linarith [hl.gap], le_rfl⟩
      · subst i
        change p b 0 = p b 0 ∧ 2 * p a 1 - r ≤ p b 1 ∧ p b 1 ≤ p a 1
        exact ⟨rfl, by linarith [hl.gap, hl.sameColumn], hl.sameColumn.le⟩
    · intro i _
      exact Or.inl ⟨rfl, rfl⟩
    · intro i hc
      exact False.elim ((by decide : off ≠ terminal) hc)
  have hstep (t : ℕ) (hi : GeneralInvariant p a b r rule (g t)) :
      GeneralInvariant p a b r rule (g (t + 1)) ∧
        ∀ i, ((g t).lt i).val ≤ ((g (t + 1)).lt i).val := by
    rw [hrun.step t]
    exact generalStep hl hr (g t) (fr t) (tr t) (ev t) (hax t) hi (hnotFinished t hi)
  have hi (t : ℕ) : GeneralInvariant p a b r rule (g t) := by
    induction t with
    | zero => simpa only [h0] using hinitial
    | succ t ih => exact (hstep t ih).1
  obtain ⟨t, ht⟩ :=
    generalReach hl hr g fr tr ev hrun hax hi (fun s => (hstep s (hi s)).2)
  exact hnotFinished t (hi t) ht

end MobilityMatters.Survey.PatternFormation.BoseOpaque
