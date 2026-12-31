module

public import MobilityMatters.Survey.Separation.Async.RevisedSeven

@[expose] public section

/-!
# Shared proof of `looks_of_change` / `looks_of_new` for the seventh revision

Hub task 7667.  `Async/SevenMixed.lean` (`looks_of_change`) and `Async/SevenSeen.lean`
(`looks_of_new`) proved the same lemma, word for word: a robot whose target changes looks.
This file proves it once; both files keep their old public names as thin applications with
unchanged statements.  The two files imported the same common modules, and the names in the
statement and proof (`EAdmitted`, `axesAt`, `SepERun`, `program`, `aimAt`, `Looks`, `Two`)
resolve to the same declarations in both, so the elaborated types agree.

| source | Lean name | status |
|---|---|---|
| ours, a *Look* of a robot whose target changes (p. 188) | `looks_of_change_of` | PROVED |
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- A robot whose target changes looks. -/
theorem looks_of_change_of (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} {i : Fin w.1.n}
    (h : aimAt r (t + 1) i ≠ aimAt r t i) : r.Looks t i := by
  by_contra hno
  obtain ⟨-, hcase⟩ := Two.run_casesBy program w.junk (r.state t) (coloured_at hr t) (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl
  rcases hcase with ⟨-, hg⟩ | ⟨j, q, -, -, hg⟩ | ⟨j, hph, hp, hg⟩
  · exact h (congrFun hg i)
  · exact h (congrFun hg i)
  · by_cases hj : i = j
    swap
    · refine h ((congrFun hg i).trans ?_)
      rw [Function.update_of_ne hj]; rfl
    subst hj
    have hs : (r.state (t + 1)).phase i = .idle := by
      show ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = .idle
      have key : ∀ j', r.ev t = .look j' → j' ≠ i := fun j' he hj' => hno ⟨hj' ▸ he, hph⟩
      cases he : r.ev t with
      | idle => simpa [EState.run] using hph
      | look j' =>
        have := key j' he
        cases hq : (r.state t).phase j' <;> simp [EState.run, hq, hph, Function.update_of_ne this.symm]
      | compute j' =>
        by_cases hj' : i = j'
        · subst hj'; simp [EState.run, hph]
        · cases hq : (r.state t).phase j' <;> simp [EState.run, hq, hph, Function.update_of_ne hj']
      | progress j' q =>
        by_cases hj' : i = j'
        · subst hj'; simp [EState.run, hph]
        · cases hq : (r.state t).phase j' <;> simp only [EState.run, hq, hph]
          split_ifs <;> simp [hph]
      | arrive j' =>
        by_cases hj' : i = j'
        · subst hj'; simp [EState.run, hph]
        · cases hq : (r.state t).phase j' <;> simp [EState.run, hq, hph, Function.update_of_ne hj']
    refine h ?_
    have e1 : aimAt r (t + 1) i = r.posAt (t + 1) i := by
      show Two.aimBy program (r.state (t + 1)) i = _
      unfold Two.aimBy; rw [hs]; rfl
    have e2 : aimAt r t i = r.posAt t i := by
      show Two.aimBy program (r.state t) i = _
      unfold Two.aimBy; rw [hph]; rfl
    rw [e1, e2]
    exact congrFun hp i
