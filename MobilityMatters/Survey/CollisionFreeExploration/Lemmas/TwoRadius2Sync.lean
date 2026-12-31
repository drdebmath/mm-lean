module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2PreJoint
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2NoStop
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Live

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake ends in the synchronised phase (hub task 537)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 537, coverage and stop of `TwoRadius2Algo.r2Algo`). From the first round `T` at which some
agent is in a mode of the handshake or later (not `TwoRadius2PreJoint.Low`), the run reaches a
round in which both agents start the synchronised phase (`TwoRadius2Run.JointStart`).
`TwoRadius2PreJoint.first_approach` describes the configuration at `T`.

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] §4 synchronisation, own handshake of `r2Algo` (liveness) | `first_sees_joint` | PROVED (via subtasks 565, 566 and 563 `frozen_cycle`, all sorry-free) |

Proof: at `T` (`first_approach`) agent `B` has not stopped (`TwoRadius2NoStop.no_stopped_at_approach`,
subtask 565). If `B` observes too, or is asleep (then `TwoRadius2Frozen.frozen_cycle` keeps `A`
within distance 2 of `B`'s node, so `B` starts its observation in its wake-up round),
`TwoRadius2Live.handshake_live` (subtask 566) gives a `Settled` round `s > T`, and
`TwoRadius2Handshake.settled_tail` a `JointStart` at `s + 2`.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Sync

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2PreJoint

/-- **The handshake ends in the synchronised phase**: if `T` is the first round with an agent
`A` not in exploration, wait or done, some round `t1 ≥ T` is a `JointStart`. -/
theorem first_sees_joint (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (T : ℕ)
    (hmin : ∀ t' < T, ∀ i, Low w t' i) (A : Fin w.k) (hA : ¬ Low w T A) :
    ∃ t1, T ≤ t1 ∧ JointStart w t1 := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hp : w.g.PortsOk := hw.1
  obtain ⟨T0, rfl⟩ : ∃ T0, T = T0 + 1 := by
    rcases T with _ | T0
    · exact absurd (low_zero w A) hA
    · exact ⟨T0, rfl⟩
  have hA2 : A.val < 2 := hk ▸ A.2
  obtain ⟨B, hAB⟩ : ∃ B : Fin w.k, A ≠ B :=
    ⟨⟨1 - A.val, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨hd, hnear, hOA, hB⟩ := first_approach w hw T0 hmin A B hAB hA
  have finish : ∀ s, T0 + 1 < s →
      TwoRadius2Depart.Settled w s A B (st w (T0 + 1) A).pos (st w (T0 + 1) B).pos →
      ∃ t1, T0 + 1 ≤ t1 ∧ JointStart w t1 := fun s hs h =>
    ⟨s + 2, by omega, (TwoRadius2Handshake.settled_tail w hk s A B hAB _ _ h).2⟩
  rcases hB with hB | ⟨hwk, hinit⟩ | hB
  · obtain ⟨s, hs, h⟩ := TwoRadius2Live.handshake_live w hw (T0 + 1) (T0 + 1) (T0 + 1) A B hAB hd hnear
      hOA (Or.inl ⟨rfl, rfl⟩) (fun r h1 h2 => by rw [show r = T0 + 1 by omega]) hB
    exact finish s hs h
  · set T := T0 + 1 with hT
    have hpos : ∀ r, r ≤ w.wake B → (st w r B).pos = (st w T B).pos := by
      intro r hr
      rw [st_of_le_wake w B r hr, st_of_le_wake w B T hwk]
    set s := w.wake B with hs
    have hnS : Near w.g (st w s B).pos (st w s A).pos := by
      rw [hpos s le_rfl]
      apply near_symm w.g hp
      rcases TwoRadius2Frozen.frozen_cycle w hw T A B hAB hd hnear hOA s
          (fun r _ h2 => hpos r h2) with ⟨-, hr⟩ | ⟨p, -, hsf, hr⟩
      · rw [hr s hwk (by omega)]; exact hnear
      · rw [hr s hwk (by omega)]
        split
        · exact hsf.2.2.1
        · exact hnear
    have haB : Active w s B := ⟨le_rfl, by rw [st_of_le_wake w B s le_rfl]⟩
    have ho : (otherAt (viewOf w s B)).isSome = true :=
      (otherAt_viewOf_isSome_iff w s B A hk hAB).2 hnS
    have htr : tr w.bound (memAt w s B) (viewOf w s B) = startObs Mem.init (viewOf w s B) := by
      rw [memAt_of_le_wake w B s le_rfl]
      simp only [tr, upd, Mem.init, ho]
      rfl
    have hm1 : memAt w (s + 1) B = (startObs Mem.init (viewOf w s B)).1 := by
      rw [memAt_succ_active w s B haB, htr]
    have hp1 : (st w (s + 1) B).pos = (st w s B).pos := by
      rw [pos_succ_active w s B haB, htr]; rfl
    obtain ⟨s', hs', h⟩ := TwoRadius2Live.handshake_live w hw T (s + 1) s A B hAB hd hnear hOA
      (Or.inr ⟨hwk, rfl⟩)
      (fun r _ h2 => by
        rcases (show r ≤ s ∨ r = s + 1 by omega) with h | rfl
        · exact hpos r h
        · rw [hp1]; exact hpos s le_rfl)
      (by rw [hm1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact finish s' hs' h
  · exact absurd hB (TwoRadius2NoStop.no_stopped_at_approach w hw (T0 + 1) hmin A B hAB hA)

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Sync
