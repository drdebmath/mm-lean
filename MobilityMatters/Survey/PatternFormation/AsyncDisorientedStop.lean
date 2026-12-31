module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedGlobalRule

@[expose] public section

/-!
# Pattern formation without agreement: stationary configurations stop (split of hub task 1712)

[Cicerone2020Methodology] Def. 4–5 (stationary robot, stationary configuration), for the
disoriented model `model_async_disoriented`: if at time `T` every robot is idle, holds a snapshot
on which the rule leaves it in place, or is moving to its own position, and the rule fixes every
robot of the configuration at `T`, then no robot moves after `T`.  This gives the termination half
of `GoalTerminating`.  Disoriented analogue of `ChiralityRule.stopped_of_stationary`
(`ChiralityStop.lean`, hub task 1708).

Proof: an induction on the events after `T` (`stationary_step`).  The invariant is "every robot
stands where it stood at `T` and is stationary".  A *Look* takes the configuration at `T`, which
the rule fixes (`hfix`); a *Compute* on a held snapshot sends the robot, by `moving_target` and
`looked_snapshot` (the same *Look*), to `stopPoint p p τ 1 = p`, its own position; a *progress*
event of a robot moving to its own position stays on the segment `[p, p] = {p}`; an *arrive* puts
it at its own position and makes it idle.

The proof uses `looked_snapshot` and `moving_target` of `AsyncDisorientedGlobalRule.lean`
(sibling hub task 1730), which are still stubs when this file is written: the theorem below is
proved relative to those two statements, and is unconditional once they are proved.

| Statement | Lean name | Status |
| --- | --- | --- |
| [Cicerone2020Methodology] Def. 4–5: a stationary fixed configuration is final | `stopped_of_stationary` | PROVED (uses `looked_snapshot`, `moving_target` of hub task 1730, proved) |
| one event keeps a stationary fixed configuration stationary and in place | `stationary_step` | PROVED (same condition) |
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule

open MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.PatternFormation.Models

/-- Robot `i` is **stationary** at time `T` ([Cicerone2020Methodology] Def. 4): it is idle, or it
holds a snapshot on which the rule leaves it in place, or it is moving to its own position. -/
def StationaryAt {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (T : ℕ) (i : Fin k) : Prop :=
  (r.state T).phase i = .idle ∨
    (∃ (a : PlaneAdv k) (cf : Fin k → P × Unit), (r.state T).phase i = .looked a cf ∧
      D F (Finset.univ.val.map fun j => (cf j).1) (cf i).1 = (cf i).1) ∨
    (r.state T).phase i = .moving (r.posAt T i)

/-- Updating the configuration of a run at robot `i` and reading robot `i`. -/
theorem conf_update_self {k : ℕ} {D : GlobalRule} {F : Multiset P}
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (t : ℕ) (i : Fin k) (x) :
    Function.update (r.state t).conf i x i = x := Function.update_self _ _ _

/-- Updating the configuration of a run at robot `i` and reading another robot. -/
theorem conf_update_ne {k : ℕ} {D : GlobalRule} {F : Multiset P}
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (t : ℕ) {j i : Fin k}
    (h : j ≠ i) (x) :
    Function.update (r.state t).conf i x j = (r.state t).conf j := Function.update_of_ne h _ _

/-- One event step keeps a stationary fixed configuration stationary and in place. -/
theorem stationary_step {k : ℕ} (D : GlobalRule) (hD : IsSimEquivariant D) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F))
    (hfr : parts_async_disoriented.framesOkRun axes_async_disoriented (globalAlgo k D F) r.adv)
    (T : ℕ) (hfix : ∀ i, D F (strongSnapshot (r.posAt T)) (r.posAt T i) = r.posAt T i)
    (t : ℕ) (hpos : ∀ i, r.posAt t i = r.posAt T i) (hst : ∀ i, StationaryAt D F r t i) :
    (∀ i, r.posAt (t + 1) i = r.posAt T i) ∧ ∀ i, StationaryAt D F r (t + 1) i := by
  have hs : r.state (t + 1) = (r.state t).run
      (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F))
      (r.adv t) (r.ev t) := rfl
  have hP : ∀ u j, r.posAt u j = ((r.state u).conf j).1.1 := fun _ _ => rfl
  -- a robot whose position and phase do not change stays stationary and in place
  have keep : ∀ j, ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1 →
      (r.state (t + 1)).phase j = (r.state t).phase j →
      r.posAt (t + 1) j = r.posAt T j ∧ StationaryAt D F r (t + 1) j := by
    intro j h1 h2
    have h1' : r.posAt (t + 1) j = r.posAt t j := h1
    refine ⟨h1'.trans (hpos j), ?_⟩
    have := hst j
    unfold StationaryAt at this ⊢
    rw [h2, h1']
    exact this
  have key : ∀ j, r.posAt (t + 1) j = r.posAt T j ∧ StationaryAt D F r (t + 1) j := by
    intro j
    rcases hev : r.ev t with _ | i | i | ⟨i, q⟩ | i
    · rw [hev] at hs
      exact keep j (by rw [hs]; rfl) (by rw [hs]; rfl)
    · rw [hev] at hs
      rcases hph : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · by_cases hji : j = i
        · subst hji
          have hph1 : (r.state (t + 1)).phase j = .looked (r.adv t) (r.state t).seen := by
            rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph]
          have hc1 : ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1 := by
            rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph]
          have h1' : r.posAt (t + 1) j = r.posAt t j := hc1
          refine ⟨h1'.trans (hpos j), Or.inr (Or.inl ⟨r.adv t, (r.state t).seen, hph1, ?_⟩)⟩
          show D F (Finset.univ.val.map fun l => r.posAt t l) (r.posAt t j) = r.posAt t j
          simp only [hpos]
          exact hfix j
        · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
            (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph,
              Function.update_of_ne hji])
      · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
          (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
      · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
          (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
    · rw [hev] at hs
      rcases hph : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
          (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
      · by_cases hji : j = i
        · subst hji
          obtain ⟨y, hy⟩ : ∃ y, (r.state (t + 1)).phase j = .moving y :=
by
            rw [hs]; simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hph, Function.update_self]; exact ⟨_, rfl⟩
          have hc1 : ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1 := by
            rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph, conf_update_self]
          have h1' : r.posAt (t + 1) j = r.posAt t j := hc1
          obtain ⟨s, hst1, hLs, hyeq, hall⟩ := moving_target D hD F r hfr (t + 1) j y hy
          obtain ⟨s0, hs0t, hLs0, -, hcf, hsnap⟩ := looked_snapshot D F r t j a cf hph
          have hDc : D F (Finset.univ.val.map fun l => (cf l).1) (cf j).1 = (cf j).1 := by
            rcases hst j with h | ⟨a', cf', h', hD'⟩ | h
            · rw [hph] at h; cases h
            · rw [hph] at h'
              cases h'
              exact hD'
            · rw [hph] at h; cases h
          have hss0 : s = s0 := by
            rcases lt_trichotomy s s0 with hlt | heq | hgt
            · exact absurd hLs0.2 ((hall s0 hlt (by omega)).1)
            · exact heq
            · have := (hsnap s hgt (by omega)).1
              rw [hLs.2] at this
              cases this
          subst hss0
          have hDs : D F (strongSnapshot (r.posAt s)) (r.posAt s j) = r.posAt s j := by
            have e1 : r.posAt s j = (cf j).1 := (congrFun hcf j).symm
            have e2 : strongSnapshot (r.posAt s) = Finset.univ.val.map fun l => (cf l).1 := by
              show Finset.univ.val.map (r.posAt s) = _
              rw [← hcf]
              rfl
            rw [e2, e1]
            exact hDc
          rw [hDs, MobilityMatters.Assemble.Plane.Compose.stopPoint_self_eq] at hyeq
          have hpt : r.posAt t j = r.posAt s j := (hsnap t hs0t le_rfl).2
          refine ⟨h1'.trans (hpos j), Or.inr (Or.inr ?_)⟩
          rw [hy, hyeq, h1', hpt]
        · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph, conf_update_ne r t hji])
            (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph, Function.update_of_ne hji])
      · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
          (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
    · rw [hev] at hs
      rcases hph : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
          (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
      · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
          (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
      · have hyt : y = ((r.state t).conf i).1.1 := by
          rcases hst i with h | ⟨a', cf', h', -⟩ | h
          · rw [hph] at h; cases h
          · rw [hph] at h'; cases h'
          · rw [hph] at h
            cases h
            rfl
        by_cases hji : j = i
        · subst hji
          refine keep j ?_ ?_
          · rw [hs]
            simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hph]
            split_ifs with hon
            · have hon' : (show P from q) ∈ segment ℝ (show P from ((r.state t).conf j).1.1)
                  (show P from y) := hon
              rw [hyt, segment_same] at hon'
              show (Function.update (r.state t).conf j _ j).1.1 = _
              rw [conf_update_self]
              exact hon'
            · rfl
          · rw [hs]
            simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hph]
            split_ifs <;> exact hph
        · refine keep j ?_ ?_
          · rw [hs]
            simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hph]
            split_ifs
            · simp [conf_update_ne r t hji]
            · rfl
          · rw [hs]
            simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hph]
            split_ifs <;> rfl
    · rw [hev] at hs
      rcases hph : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
          (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
      · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
          (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph])
      · have hyt : y = ((r.state t).conf i).1.1 := by
          rcases hst i with h | ⟨a', cf', h', -⟩ | h
          · rw [hph] at h; cases h
          · rw [hph] at h'; cases h'
          · rw [hph] at h
            cases h
            rfl
        by_cases hji : j = i
        · subst hji
          have hc : ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1 := by
            rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph, conf_update_self, hyt]
          have hph1 : (r.state (t + 1)).phase j = .idle := by
            rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph]
          exact ⟨(show r.posAt (t + 1) j = r.posAt t j from hc).trans (hpos j), Or.inl hph1⟩
        · exact keep j (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph, conf_update_ne r t hji])
            (by rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph, Function.update_of_ne hji])
  exact ⟨fun j => (key j).1, fun j => (key j).2⟩

/-- **A stationary configuration that the rule fixes is final**: no robot moves after `T`. -/
theorem stopped_of_stationary {k : ℕ} (D : GlobalRule) (hD : IsSimEquivariant D) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F))
    (hfr : parts_async_disoriented.framesOkRun axes_async_disoriented (globalAlgo k D F) r.adv)
    (T : ℕ) (hst : ∀ i, StationaryAt D F r T i)
    (hfix : ∀ i, D F (strongSnapshot (r.posAt T)) (r.posAt T i) = r.posAt T i) :
    ∀ i, StoppedFrom r.posAt i T := by
  have hinv : ∀ m, (∀ i, r.posAt (T + m) i = r.posAt T i) ∧
      ∀ i, StationaryAt D F r (T + m) i := by
    intro m
    induction m with
    | zero => exact ⟨fun _ => rfl, hst⟩
    | succ m ih => exact stationary_step D hD F r hfr T hfix (T + m) ih.1 ih.2
  intro i t' ht'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
  exact (hinv m).1 i

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule
