module

public import MobilityMatters.Assemble.PlaneEventModel

@[expose] public section

/-!
# Shared fact (mutual visibility, plane event runs): how one event changes one robot

Status: PROVED.  Replaces the identical copies `Bhagat2024Fat.PivotsS1Inv.iv_cases` and
`Bhagat2024Fat.PivotsS2Vert.sv_cases` (both remain as thin applications).  New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| engine step case split | `dup_iv_upd`, `dup_iv_cases` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters MobilityMatters.Common

/-- Reading `Function.update s.conf i v` at `j`. -/
theorem dup_iv_upd {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    (s : Assemble.PlaneEvents.EState sys S) (i j : Fin n) (v : (sys.Pos × sys.Light) × S) :
    Function.update s.conf i v j = if j = i then v else s.conf j :=
  Function.update_apply _ _ _ _

/-- How one event changes one robot: nothing, its *Look*, its *Compute* (position kept), a
progress along its path, or its arrival. -/
theorem dup_iv_cases {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos) (j : Fin n) :
    (((s.run alg paths adv e).conf j).1 = (s.conf j).1 ∧
        (s.run alg paths adv e).phase j = s.phase j) ∨
    (s.phase j = .idle ∧ ((s.run alg paths adv e).conf j).1 = (s.conf j).1 ∧
        (s.run alg paths adv e).phase j = .looked adv s.seen) ∨
    (e = .compute j ∧ ∃ a cf, s.phase j = .looked a cf ∧
        ((s.run alg paths adv e).conf j).1.1 = (s.conf j).1.1) ∨
    (∃ y q, s.phase j = .moving y ∧ paths.on (s.conf j).1.1 y q ∧
        ((s.run alg paths adv e).conf j).1 = (q, (s.conf j).1.2) ∧
        (s.run alg paths adv e).phase j = s.phase j) ∨
    (e = .arrive j ∧ ∃ y, s.phase j = .moving y ∧
        ((s.run alg paths adv e).conf j).1 = (y, (s.conf j).1.2) ∧
        (s.run alg paths adv e).phase j = .idle) := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl ⟨rfl, rfl⟩
  · by_cases hji : j = i
    · subst hji
      rcases hph : s.phase j with _ | ⟨a, cf⟩ | y
      · right; left
        simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · left; simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · left; simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
    · left
      rcases hph : s.phase i with _ | ⟨a, cf⟩ | y
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph, hji]
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
  · by_cases hji : j = i
    · subst hji
      rcases hph : s.phase j with _ | ⟨a, cf⟩ | y
      · left; simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · right; right; left
        refine ⟨rfl, a, cf, rfl, ?_⟩
        simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · left; simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
    · left
      rcases hph : s.phase i with _ | ⟨a, cf⟩ | y
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph, hji]
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
  · by_cases hji : j = i
    · subst hji
      rcases hph : s.phase j with _ | ⟨a, cf⟩ | y
      · left; simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · left; simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · by_cases hon : paths.on (s.conf j).1.1 y q
        · right; right; right; left
          refine ⟨y, q, rfl, hon, ?_⟩
          simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph, hon]
        · left; simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph, hon]
    · left
      rcases hph : s.phase i with _ | ⟨a, cf⟩ | y
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · by_cases hon : paths.on (s.conf i).1.1 y q
        · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph, hon, hji]
        · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph, hon]
  · by_cases hji : j = i
    · subst hji
      rcases hph : s.phase j with _ | ⟨a, cf⟩ | y
      · left; simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · left; simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · right; right; right; right
        refine ⟨rfl, y, rfl, ?_⟩
        simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
    · left
      rcases hph : s.phase i with _ | ⟨a, cf⟩ | y
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph]
      · simp [Assemble.PlaneEvents.EState.run, dup_iv_upd, hph, hji]

end MobilityMatters.Survey.MutualVisibility.Shared
