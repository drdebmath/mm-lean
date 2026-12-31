module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Frozen
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2BothCommon

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake settles, both bases have a safe node (hub task 564)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 564, `TwoRadius2Depart.handshake_settles`, split by which bases have a safe node). Agent `A` of
`TwoRadius2Algo.r2Algo` starts the observation at round `T` on `u` (hypotheses `hA`), agent `B`
stays on `v` until round `TB` and starts its observation there (`hB`: in the same round as `A`,
`r0 = TB = T`, or one round after the round `r0 ≥ T` in which it saw `A`). The conclusion is
`TwoRadius2Depart.handshake_settles` with `TwoRadius2Depart.Settled` unfolded (the parent file
imports this one).

`A` has a safe node against `v` and `B` has one against `u` ([Papin2026Deterministic] Def. 4.1):
both agents repeat the excursion `stay, stay, go, stay, back`, `A` from round `T + 4`, `B` from round
`TB + 4`; the round start `d = TB + 7` just after `B` first leaves is the first at which both have
been off their bases and have seen each other off, so both settle and round `d + 1` is `Settled`.

| source | Lean name | status |
|---|---|---|
| own handshake of `TwoRadius2Algo` (signal and settle, [Papin2026Deterministic] Def. 4.1 safe nodes), both bases have a safe node | `settles_both` | STATED (subtask) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartBoth

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

/-- **The handshake settles safely, both bases have a safe node**: at every round `t ≥ T` the agents are on distinct
nodes, or some round `s ∈ (T, t]` is `Settled` (both act, both in mode 4 with counter 1 and not
away, `A` on `u = pos A T`, `B` on `v = pos B T`). -/
theorem settles_both (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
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
    (hSB : ∃ x, SafeNode w.g (st w T B).pos (st w T A).pos x)
    (t : ℕ) (hTt : T ≤ t) :
    (st w t A).pos ≠ (st w t B).pos ∨
      ∃ s, T < s ∧ s ≤ t ∧
        (Active w s A ∧ Active w s B ∧
          (memAt w s A).mode = 4 ∧ (memAt w s A).cnt = 1 ∧ (memAt w s A).away = false ∧
          (memAt w s B).mode = 4 ∧ (memAt w s B).cnt = 1 ∧ (memAt w s B).away = false ∧
          (st w s A).pos = (st w T A).pos ∧ (st w s B).pos = (st w T B).pos) := by
  obtain ⟨hdistinct, hsettled⟩ :=
    TwoRadius2BothCommon.both_safe_timeline w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB hSA hSB
  by_cases ht : t ≤ TB + 7
  · exact Or.inl (hdistinct t hTt ht)
  · exact Or.inr ⟨TB + 8, by omega, by omega, hsettled⟩

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartBoth
