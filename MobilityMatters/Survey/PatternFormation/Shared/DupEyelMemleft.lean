module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoRule

@[expose] public section

/-!
# Shared helpers: the columns of a `viewTwo` (hub task 7757)

The proofs common to `BoseFat/TwoPhaseTwoEyeLook` and `BoseFat/TwoPhaseTwoWalkLook`, which
each held a copy under the names `eyeL_memLeft` / `walkL_memLeft`, `eyeL_memOwn` /
`walkL_memOwn` and `eyeL_bReady` / `walkL_bReady`.  The statements and proofs are identical;
those files keep thin aliases with their old names.
-/

namespace MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft

open MobilityMatters.Survey.PatternFormation.BoseFat
open MobilityMatters.Survey.PatternFormation.BoseFat.Two
open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-- Membership in the left column of a view, by name. -/
theorem memLeft {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hg : FatConfig g.pos) {q : P × Fin 10} :
    q ∈ leftOf (viewTwo Fr g i) ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧
      g.pos j 1 < g.pos i 1 ∧ q = (Fr.toLocal (g.pos j), g.lt j) := by
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have e : (viewTwo Fr g i).own 1 = g.pos i 1 - Fr.origin 1 := ax _
  rw [leftOf, Finset.mem_filter, mem_viewTwo hg, e]
  constructor
  · rintro ⟨⟨j, h1, h2, rfl⟩, h3⟩
    have h3 : Fr.toLocal (g.pos j) 1 < _ := h3
    rw [ax] at h3
    exact ⟨j, h1, h2, by linarith, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    refine ⟨⟨j, h1, h2, rfl⟩, ?_⟩
    show Fr.toLocal (g.pos j) 1 < _
    rw [ax]; linarith

/-- Membership in the own column of a view, by name. -/
theorem memOwn {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hg : FatConfig g.pos) {q : P × Fin 10} :
    q ∈ ownCol (viewTwo Fr g i) ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧
      g.pos j 1 = g.pos i 1 ∧ q = (Fr.toLocal (g.pos j), g.lt j) := by
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have e : (viewTwo Fr g i).own 1 = g.pos i 1 - Fr.origin 1 := ax _
  rw [ownCol, Finset.mem_filter, mem_viewTwo hg, e]
  constructor
  · rintro ⟨⟨j, h1, h2, rfl⟩, h3⟩
    have h3 : Fr.toLocal (g.pos j) 1 = _ := h3
    rw [ax] at h3
    exact ⟨j, h1, h2, by linarith, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    refine ⟨⟨j, h1, h2, rfl⟩, ?_⟩
    show Fr.toLocal (g.pos j) 1 = _
    rw [ax]; linarith

/-- A `ready` robot seeing no `switchOff` runs `readyRule`. -/
theorem bReady {F : Multiset P} {v : FView 0}
    (hs : ¬ sees v switchOff) (h : light v = ready) :
    phaseTwoRule F v = readyRule F v := by
  unfold phaseTwoRule
  rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right hs, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl]

end

end MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft
