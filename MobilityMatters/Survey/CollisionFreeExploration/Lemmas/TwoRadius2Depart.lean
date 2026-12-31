module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Frozen
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2DepartBoth
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2DepartCycleA
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2DepartCycleB

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake settles safely (hub task 553)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 553, the handshake lemma `TwoRadius2Handshake.r2_handshake_safe`). Agent `A` of
`TwoRadius2Algo.r2Algo` starts the observation at round `T` on `u`; agent `B` stays on `v` until
round `TB` and starts its observation there, in the same round as `A` (`r0 = TB = T`) or one
round after its approach round `r0 ≥ T` (it woke up later and saw `A` at round `r0`). Until both
agents have been off their bases, at most one has left, and it moves only between its base and its
safe node (disjoint from the other side, not the other base); the second agent first leaves to a
safe node or by its single signal (`free`, `intoBase`, `intoX`), timed against the first agent's
cycle; at the round start `d` just after that, both agents see both departures and enter the
settling, so at round `d + 1` both are back on their bases in mode 4 with counter 1 (`Settled`).
`TwoRadius2Handshake` turns `Settled` into a `JointStart` two rounds later.

| source | Lean name | status |
|---|---|---|
| both agents just entered the settling, on their bases | `Settled` | DEFINED |
| own handshake of `TwoRadius2Algo` (signal and settle, [Papin2026Deterministic] Def. 4.1 safe nodes) | `handshake_settles` | PROVED (CONDITIONAL: subtasks 567, 568, 569 of hub task 564) |
| neither base has a safe node: both stay on their bases | `settles_neither` | PROVED |
| `otherAt` of the view depends only on the positions | `otherAt_congr` (`Shared/Helpers13`) | PROVED |

Proof (hub task 564): by cases on which bases have a safe node. Neither: `settles_neither`
(`TwoRadius2Frozen.frozen_cycle` for `A` and for `B` in alternation, by induction on the round).
Both: `TwoRadius2DepartBoth.settles_both` (subtask 567); only `A`:
`TwoRadius2DepartCycleA.settles_cycleA` (568); only `B`: `TwoRadius2DepartCycleB.settles_cycleB` (569).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Depart

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

/-- At round `s` **both agents have just entered the settling**: both act, both are in mode 4
with counter 1 and not away, and `A` is on `u`, `B` on `v`. -/
def Settled (w : CFInstance) (s : ℕ) (A B : Fin w.k) (u v : Fin w.g.n) : Prop :=
  Active w s A ∧ Active w s B ∧
    (memAt w s A).mode = 4 ∧ (memAt w s A).cnt = 1 ∧ (memAt w s A).away = false ∧
    (memAt w s B).mode = 4 ∧ (memAt w s B).cnt = 1 ∧ (memAt w s B).away = false ∧
    (st w s A).pos = u ∧ (st w s B).pos = v

/-- Neither base has a safe node: both agents stay on their bases. -/
theorem settles_neither (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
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
      (memAt w TB B).moved = false ∧ (memAt w TB B).ox = none ∧ (memAt w TB B).kind = .none)
    (hSA : ∀ x, ¬ SafeNode w.g (st w T A).pos (st w T B).pos x)
    (hSB : ∀ x, ¬ SafeNode w.g (st w T B).pos (st w T A).pos x) :
    ∀ t, T ≤ t → ∀ r, T ≤ r → r ≤ t →
      (st w r A).pos = (st w T A).pos ∧ (st w r B).pos = (st w T B).pos := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hp : w.g.PortsOk := hw.1
  have hTB : T ≤ TB := by omega
  intro t hTt
  induction t, hTt using Nat.le_induction with
  | base => intro r h1 h2; rw [show r = T by omega]; exact ⟨rfl, rfl⟩
  | succ t hTt ih =>
    intro r h1 h2
    rcases (show r ≤ t ∨ r = t + 1 by omega) with hr | rfl
    · exact ih r h1 hr
    refine ⟨?_, ?_⟩
    · rcases TwoRadius2Frozen.frozen_cycle w hw T A B hAB hd hnear hA t
          (fun r h1 h2 => (ih r h1 h2).2) with ⟨-, hr⟩ | ⟨p, -, hs, -⟩
      · exact hr (t + 1) h1 le_rfl
      · exact absurd hs (hSA _)
    · by_cases hle : t + 1 ≤ TB
      · exact hBpos (t + 1) h1 hle
      have hBv : (st w TB B).pos = (st w T B).pos := hBpos TB hTB le_rfl
      have hAu : (st w TB A).pos = (st w T A).pos := (ih TB hTB (by omega)).1
      have hdB : (st w TB B).pos ≠ (st w TB A).pos := by
        rw [hBv, hAu]; exact fun h => hd h.symm
      have hnB : Near w.g (st w TB B).pos (st w TB A).pos := by
        rw [hBv, hAu]; exact near_symm w.g hp hnear
      have hobs : otherAt (viewOf w r0 B) = otherAt (viewOf w TB B) := by
        rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · apply otherAt_congr
          intro j
          by_cases hjA : j = A
          · subst hjA
            rw [(ih r0 h1 (by omega)).1, hAu]
          · rw [other_eq w hk (Ne.symm hAB) hjA, hBpos r0 h1 (by omega), hBv]
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
      have hB' : (memAt w TB B).mode = 2 ∧ (memAt w TB B).cnt = 1 ∧
          (memAt w TB B).seen = [otherAt (viewOf w TB B)] ∧
          (memAt w TB B).last = otherAt (viewOf w TB B) ∧
          (memAt w TB B).moved = false ∧ (memAt w TB B).ox = none ∧
          (memAt w TB B).kind = .none :=
        ⟨b1, b2, hobs ▸ b3, hobs ▸ b4, b5, b6, b7⟩
      rcases TwoRadius2Frozen.frozen_cycle w hw TB B A (Ne.symm hAB) hdB hnB hB' t
          (fun r h1 h2 => by rw [(ih r (by omega) h2).1, hAu]) with
        ⟨-, hr⟩ | ⟨p, -, hs, -⟩
      · rw [hr (t + 1) (by omega) le_rfl, hBv]
      · rw [hBv, hAu] at hs; exact absurd hs (hSB _)


/-- **The handshake settles safely**: from the start of the observations (`A` at round `T`, `B`
at round `TB`, `B` on its node from `T` to `TB`), at every round `t ≥ T` the agents are on
distinct nodes, or some round `s ∈ (T, t]` is `Settled` with the bases `u = pos A T`,
`v = pos B T`. -/
theorem handshake_settles (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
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
      (memAt w TB B).moved = false ∧ (memAt w TB B).ox = none ∧ (memAt w TB B).kind = .none)
    (t : ℕ) (hTt : T ≤ t) :
    (st w t A).pos ≠ (st w t B).pos ∨
      ∃ s, T < s ∧ s ≤ t ∧ Settled w s A B (st w T A).pos (st w T B).pos := by
  by_cases hSA : ∃ x, SafeNode w.g (st w T A).pos (st w T B).pos x
  · by_cases hSB : ∃ x, SafeNode w.g (st w T B).pos (st w T A).pos x
    · exact TwoRadius2DepartBoth.settles_both w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB hSA hSB t hTt
    · exact TwoRadius2DepartCycleA.settles_cycleA w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB hSA
        (fun x hx => hSB ⟨x, hx⟩) t hTt
  · by_cases hSB : ∃ x, SafeNode w.g (st w T B).pos (st w T A).pos x
    · exact TwoRadius2DepartCycleB.settles_cycleB w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB
        (fun x hx => hSA ⟨x, hx⟩) hSB t hTt
    · left
      obtain ⟨h1, h2⟩ := settles_neither w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB
        (fun x hx => hSA ⟨x, hx⟩) (fun x hx => hSB ⟨x, hx⟩) t hTt t hTt le_rfl
      rw [h1, h2]; exact hd


end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Depart
