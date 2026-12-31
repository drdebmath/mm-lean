module

public import MobilityMatters.Assemble.PlaneEventModel

@[expose] public section

/-!
# Shared fact (mutual visibility, plane event runs): the *Look* snapshot step and the *Compute* effect

Status: PROVED.  Replaces two identical copies each of `Bhagat2024Fat.Bridge.fb_step`/`fb_compute`
and `Poudel2021FaultTolerant.SafetyStep.ss_step`/`ss_compute`.  New helper, no survey claim.

| Lean name | content | status |
|---|---|---|
| `dup_fb_step` | one-step preservation of the *Look* snapshot invariant | PROVED |
| `dup_fb_compute` | effect of a *Compute* event | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters

/-- One-step preservation of the *Look* snapshot invariant of an event run. -/
theorem dup_fb_step {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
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

/-- Effect of a *Compute* event of robot `j` holding the snapshot `cf` (phase `looked a cf`). -/
theorem dup_fb_compute {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (j : Fin n) (a : sys.Adv)
    (cf : Fin n → sys.Pos × sys.Light) (h : s.phase j = .looked a cf) :
    ((s.run alg paths adv (.compute j)).conf j).1.2 =
        paths.write (sys.look a cf j) (s.conf j).1.2
          (alg.compute (s.conf j).2 (sys.look a cf j)).2.1 ∧
      (s.run alg paths adv (.compute j)).phase j =
        .moving (sys.move a cf j (alg.compute (s.conf j).2 (sys.look a cf j)).2.2) := by
  simp only [Assemble.PlaneEvents.EState.run, h]
  refine ⟨?_, Function.update_self _ _ _⟩
  have h1 := Function.update_apply s.conf j
    (((s.conf j).1.1, paths.write (sys.look a cf j) (s.conf j).1.2
        (alg.compute (s.conf j).2 (sys.look a cf j)).2.1),
      (alg.compute (s.conf j).2 (sys.look a cf j)).1) j
  rw [h1]
  split_ifs <;> first | rfl | exact absurd rfl ‹_›

end MobilityMatters.Survey.MutualVisibility.Shared
