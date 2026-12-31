module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Depart
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2LiveBoth
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2LiveCycleA
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2LiveCycleB

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake reaches the settling (hub task 557)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 557, `TwoRadius2Sync.first_sees_joint`). The liveness counterpart of
`TwoRadius2Depart.handshake_settles`: from the start of the observations of the two agents of
`TwoRadius2Algo.r2Algo` (`A` at round `T` on `u`, `B` at round `TB` on `v`, in the same round as
`A` or one round after its approach round `r0 ≥ T`), some round `s > T` is
`TwoRadius2Depart.Settled`: both agents have just entered the settling (mode 4, counter 1), on
their bases `u`, `v`.

| source | Lean name | status |
|---|---|---|
| own handshake of `TwoRadius2Algo` (observe, signal, settle; [Papin2026Deterministic] Def. 4.1 safe nodes), liveness | `handshake_live` | PROVED (via subtasks 570, 571, 572 of hub task 566 and `TwoRadius2SafeSet.safeNode_exists`, subtask 552; all sorry-free) |

Proof (hub task 566): by cases on which bases have a safe node, as `TwoRadius2Depart.handshake_settles`
(hub task 564). Both: `TwoRadius2LiveBoth.live_both` (570); only `A`: `TwoRadius2LiveCycleA.live_cycleA`
(571); only `B`: `TwoRadius2LiveCycleB.live_cycleB` (572). Neither is impossible: on a connected
graph with at least three nodes one of two distinct bases within distance 2 has a safe node
(`TwoRadius2SafeSet.safeNode_exists`).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Live

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Depart

/-- **The handshake reaches the settling**: under the hypotheses of
`TwoRadius2Depart.handshake_settles` (without the round `t`), some round `s > T` is `Settled`
with the bases `u = pos A T`, `v = pos B T`. -/
theorem handshake_live (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
    (T TB r0 : ℕ) (A B : Fin w.k) (hAB : A ≠ B) (hd : (st w T A).pos ≠ (st w T B).pos)
    (hnear : Near w.g (st w T A).pos (st w T B).pos)
    (hA : (memAt w T A).mode = 2 ∧ (memAt w T A).cnt = 1 ∧
      (memAt w T A).seen = [otherAt (viewOf w T A)] ∧
      (memAt w T A).last = otherAt (viewOf w T A) ∧
      (memAt w T A).moved = false ∧ (memAt w T A).ox = none ∧ (memAt w T A).kind = .none)
    (hr0 : (r0 = T ∧ TB = T) ∨ (T ≤ r0 ∧ TB = r0 + 1))
    (hBpos : ∀ r, T ≤ r → r ≤ TB → (st w r B).pos = (st w T B).pos)
    (hB : (memAt w TB B).mode = 2 ∧ (memAt w TB B).cnt = 1 ∧
      (memAt w TB B).seen = [otherAt (viewOf w r0 B)] ∧
      (memAt w TB B).last = otherAt (viewOf w r0 B) ∧
      (memAt w TB B).moved = false ∧ (memAt w TB B).ox = none ∧ (memAt w TB B).kind = .none) :
    ∃ s, T < s ∧ Settled w s A B (st w T A).pos (st w T B).pos := by
  have hn : 3 ≤ w.g.n := hw.2.2.2.1.2
  by_cases hSA : ∃ x, TwoRadius2SafeSet.SafeNode w.g (st w T A).pos (st w T B).pos x
  · by_cases hSB : ∃ x, TwoRadius2SafeSet.SafeNode w.g (st w T B).pos (st w T A).pos x
    · exact TwoRadius2LiveBoth.live_both w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB hSA hSB
    · exact TwoRadius2LiveCycleA.live_cycleA w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB hSA
        (fun x hx => hSB ⟨x, hx⟩)
  · by_cases hSB : ∃ x, TwoRadius2SafeSet.SafeNode w.g (st w T B).pos (st w T A).pos x
    · exact TwoRadius2LiveCycleB.live_cycleB w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB
        (fun x hx => hSA ⟨x, hx⟩) hSB
    · exact absurd (TwoRadius2SafeSet.safeNode_exists w.g hw.1 hw.2.1 hn hd hnear)
        (fun h => h.elim hSA hSB)

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Live
