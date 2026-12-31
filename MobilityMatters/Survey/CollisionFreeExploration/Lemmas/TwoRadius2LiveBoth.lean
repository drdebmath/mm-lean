module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Frozen
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2BothCommon

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake reaches the settling, both bases have a safe node (hub task 566)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 566, `TwoRadius2Live.handshake_live`, split by which bases have a safe node; the liveness twin
of `TwoRadius2DepartBoth` of hub task 564). Agent `A` of `TwoRadius2Algo.r2Algo` starts the
observation at round `T` on `u` (hypotheses `hA`), agent `B` stays on `v` until round `TB` and
starts its observation there (`hB`: in the same round as `A`, `r0 = TB = T`, or one round after the
round `r0 ≥ T` in which it saw `A`). The conclusion is `TwoRadius2Live.handshake_live` with
`TwoRadius2Depart.Settled` unfolded (the parent file imports this one).

`A` has a safe node against `v` and `B` has one against `u` ([Papin2026Deterministic] Def. 4.1):
both agents repeat the excursion `stay, stay, go, stay, back`, `A` from round `T + 4`, `B` from round
`TB + 4`. Simultaneous start: both leave at `T + 6` and settle at `d = T + 7`. Late start: `B` sees
`A` off its base during its observation or its first three signal rounds (rounds `r0, …, r0 + 7`
contain a round at which `A` is on its safe node), leaves at `r0 + 7`, and at `d = r0 + 8` both have
been off their bases and see each other off, so round `d + 1` is settled.

| source | Lean name | status |
|---|---|---|
| own handshake of `TwoRadius2Algo` (observe, signal, settle; [Papin2026Deterministic] Def. 4.1 safe nodes), liveness, both bases have a safe node | `live_both` | PROVED (via `TwoRadius2BothCommon.both_safe_timeline`, witness round `TB + 8`) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2LiveBoth

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

/-- **The handshake reaches the settling, both bases have a safe node**: some round `s > T` is settled (both act,
both in mode 4 with counter 1 and not away, `A` on `u = pos A T`, `B` on `v = pos B T`). -/
theorem live_both (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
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
    (hSA : ∃ x, SafeNode w.g (st w T A).pos (st w T B).pos x)
    (hSB : ∃ x, SafeNode w.g (st w T B).pos (st w T A).pos x) :
    ∃ s, T < s ∧
      (Active w s A ∧ Active w s B ∧
        (memAt w s A).mode = 4 ∧ (memAt w s A).cnt = 1 ∧ (memAt w s A).away = false ∧
        (memAt w s B).mode = 4 ∧ (memAt w s B).cnt = 1 ∧ (memAt w s B).away = false ∧
        (st w s A).pos = (st w T A).pos ∧ (st w s B).pos = (st w T B).pos) := by
  have hsettled :=
    TwoRadius2BothCommon.both_safe_timeline w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB hSA hSB
  exact ⟨TB + 8, by omega, hsettled.2⟩

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2LiveBoth
