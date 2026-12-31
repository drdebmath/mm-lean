module

public import MobilityMatters.Assemble.PlaneEventModel

@[expose] public section

/-!
# Shared snapshot-step lemma

The single proof of the one-event snapshot invariant, shared by
`BhagatCrashOneAxisRule.br_step` and `Rows/LimitedOneAxis` (previously
`snapshot_step` there). The statement and proof are the ones formerly
proved twice, identically, in those files.
-/

namespace MobilityMatters.Survey.Gathering.Shared.DupBrStep

theorem br_step {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (Q : sys.Adv → Prop) (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos)
    (H : ∀ i a cf, s.phase i = .looked a cf → Q a ∧ (cf i).1 = (s.conf i).1.1)
    (hadv : Q adv) :
    ∀ i a cf, (s.run alg paths adv e).phase i = .looked a cf →
      Q a ∧ (cf i).1 = ((s.run alg paths adv e).conf i).1.1 := by
  intro i a cf h
  cases e with
  | idle => exact H i a cf h
  | look j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at h
        cases h
        exact ⟨hadv, rfl⟩
      · rw [Function.update_of_ne hij] at h
        exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
  | compute j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hij] at h
        obtain ⟨hq, he⟩ := H i a cf h
        exact ⟨hq, he.trans (congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.1)
          (Function.update_of_ne hij _ _).symm)⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
  | progress j q =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      split_ifs at h ⊢
      · try dsimp only at h ⊢
        have hij : i ≠ j := by
          rintro rfl
          rw [hj] at h
          cases h
        obtain ⟨hq, he⟩ := H i a cf h
        exact ⟨hq, he.trans (congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.1)
          (Function.update_of_ne hij _ _).symm)⟩
      · exact H i a cf h
  | arrive j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hij] at h
        obtain ⟨hq, he⟩ := H i a cf h
        exact ⟨hq, he.trans (congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.1)
          (Function.update_of_ne hij _ _).symm)⟩

end MobilityMatters.Survey.Gathering.Shared.DupBrStep
