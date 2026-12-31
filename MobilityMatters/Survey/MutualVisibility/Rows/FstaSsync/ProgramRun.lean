module

public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.PairSafety
public import MobilityMatters.Survey.MutualVisibility.Shared.StoppointEqAdd

@[expose] public section

/-!
# Run bridge, the perpendicular program's SSYNC non-rigid runs are PerpendicularRounds

Stub of hub task #1860 (split).  Status: STATED ONLY until proved.

Engine bridge: the program `perpendicularProgram move` solves every admitted world, given the local and geometric facts as hypotheses.

| Source | Lean declaration | Status |
| --- | --- | --- |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `perpendicularProgram_solves` | PROVED (CONDITIONAL: the hypotheses `hmove`, `hframe`, `hshorten`, `hinsert`, `hgoal`, proved in sibling tasks) |
| engine: non-rigid stop `stopPoint` | `stopPoint_eq_add'` | PROVED |
| engine: opaque unlimited Look of a point robot | `sightPositions_coe` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- A non-rigid stop is `p + θ (D - p)` with `0 < θ ≤ 1` (`δ > 0`).  Thin application of `Shared.stopPoint_eq_add_of_pos`. -/
theorem stopPoint_eq_add' (p D : P) (τ δ : ℝ) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ stopPoint p D τ δ = p + θ • (D - p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.stopPoint_eq_add_of_pos p D τ δ hδ

/-- The positions a point robot sees under unlimited opaque sight, as a set. -/
theorem sightPositions_coe {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) :
    ((Multiset.toFinset (sightPositions Visibility.unlimited (fun c i j => SeesOpaque c i j)
      F c i) : Finset P) : Set P) = F.toLocal '' insert (c i) (opaqueViewPoints c i) := by
  ext x
  simp only [sightPositions, sightRobots, visibleRobots, Finset.mem_coe, Multiset.mem_toFinset,
    Multiset.mem_cons, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
    true_and, Set.mem_image, Set.mem_insert_iff, opaqueViewPoints]
  constructor
  · rintro (h | ⟨j, ⟨⟨-, -⟩, hs⟩, rfl⟩)
    · exact ⟨c i, Or.inl rfl, h.symm⟩
    · exact ⟨c j, Or.inr ⟨j, hs, rfl⟩, rfl⟩
  · rintro ⟨y, (rfl | ⟨j, hs, rfl⟩), rfl⟩
    · exact Or.inl rfl
    · by_cases hj : j = i
      · subst hj; exact Or.inl rfl
      · exact Or.inr ⟨j, ⟨⟨hj, trivial⟩, hs⟩, rfl⟩

/-- **Run bridge**: given the local facts about the rule and the geometric dynamics theorem as
hypotheses, the program solves every admitted world of `model_fsta_ssync`. -/
theorem perpendicularProgram_solves (move : Set P → P → P)
    (hmove : ∀ (V : Set P) (p : P), V.Finite → LocalMove V p (move V p))
    (hframe : ∀ (F : Frame) (V : Set P) (p q : P),
      LocalMove (F.toLocal '' V) (F.toLocal p) q → LocalMove V p (F.toGlobal q))
    (hshorten : ∀ (V : Set P) (p q : P) (s : ℝ),
      LocalMove V p q → 0 < s → s ≤ 1 → LocalMove V p (p + s • (q - p)))
    (hinsert : ∀ (V : Set P) (p q : P), LocalMove (insert p V) p q ↔ LocalMove V p q)
    (hgoal : ∀ (n : ℕ) (pos : ℕ → Config n) (sched : RoundSchedule (Fin n)),
      sched.Fair → Function.Injective (pos 0) →
      (∀ t, Function.Injective (pos t) → PerpendicularRound (sched t) (pos t) (pos (t + 1))) →
      GoalTerminating pos)
    (hadm : ∀ k, TeamOk goal_fsta_ssync.team k →
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).admissible k
        ((perpendicularProgram move).run k))
    (w : model_fsta_ssync.World)
    (hw : model_fsta_ssync.admits ⟨perpendicularProgram move, hadm⟩ w) :
    model_fsta_ssync.Solves ⟨perpendicularProgram move, hadm⟩ w := by
  rcases w with ⟨⟨k, inst⟩, hwf⟩
  have hT : TeamOk goal_fsta_ssync.team k := hwf.1
  have hinj : Function.Injective inst.start := hwf.2.2
  have hne : ¬ (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).events :=
    fun h => Assumptions.Model.Scheduler.Ssync.eventGuard_iff.1 h.1
  have hrun : Compose.uniformRun axes_fsta_ssync goal_fsta_ssync
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)
      (parts_fsta_ssync.admitsIdle axes_fsta_ssync goal_fsta_ssync rfl)
      ⟨perpendicularProgram move, hadm⟩ () k =
      ⟨k, (perpendicularProgram move).run k, hadm k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  show (Compose.modelOf axes_fsta_ssync goal_fsta_ssync
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)).Solves
    (Compose.uniformRun axes_fsta_ssync goal_fsta_ssync
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)
      (parts_fsta_ssync.admitsIdle axes_fsta_ssync goal_fsta_ssync rfl)
      ⟨perpendicularProgram move, hadm⟩ () k) ⟨⟨k, inst⟩, hwf⟩
  rw [hrun]
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right hne]
  intro h e he0 hs _hf hfa
  show GoalTerminating (fun t i => (e.conf t i).1.1)
  apply hgoal k _ e.sched hs.2
  · intro i j hij
    have hi := congrArg (fun c => (c i).1.1) he0
    have hj := congrArg (fun c => (c j).1.1) he0
    simp only [PlaneInstance.initialConf] at hi hj
    have := hinj (hi.symm.trans (hij.trans hj))
    exact Fin.cast_injective _ this
  · intro t _ht
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hst := congrArg (fun c => c.1.1) (hfa t i)
      rw [MobilityMatters.Common.step_active_position _ _ _ _ _ hi] at hst
      set F := (e.adv t).frames i with hF
      set c : Config k := fun j => (e.conf t j).1.1 with hc
      change (e.conf (t + 1) i).1.1 = stopPoint (c i) (F.toGlobal (move
        ((Multiset.toFinset (sightPositions Visibility.unlimited (fun c i j => SeesOpaque c i j)
          F c i) : Finset P) : Set P) (F.toLocal (c i)))) ((e.adv t).travel i) 1 at hst
      have hfin : (F.toLocal '' insert (c i) (opaqueViewPoints c i)).Finite := by
        rw [← sightPositions_coe]
        exact Finset.finite_toSet _
      rw [sightPositions_coe] at hst
      obtain ⟨θ, hθ, hθ1, hθe⟩ := stopPoint_eq_add' (c i)
        (F.toGlobal (move (F.toLocal '' insert (c i) (opaqueViewPoints c i)) (F.toLocal (c i))))
        ((e.adv t).travel i) 1 one_pos
      show LocalMove (opaqueViewPoints c i) (c i) ((e.conf (t + 1) i).1.1)
      rw [hst, hθe]
      refine hshorten _ _ _ θ ?_ hθ hθ1
      rw [← hinsert]
      exact hframe F _ _ _ (hmove _ _ hfin)
    · have hst := hfa t i
      exact congrArg (fun c => c.1.1) (hst.trans (MobilityMatters.Common.step_inactive _ _ _ _ _ hi))

end MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver
