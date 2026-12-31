module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Reading
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLive

@[expose] public section

/-!
# Fair Set-Up runs keep moving

Subtask of hub task 2422, [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13, in atomic rounds.

Proof (liveness only, as in `setup_terminates`): if the run were constant from round `T` on, the
configuration `c T` (tower-free, not no-towers-final) has a Set-Up player (`setup_has_player`);
fairness activates that robot at some later round in the same configuration, and `moveOf_spec`
says an activated player does not stay, contradicting the constant tail.

| Source item | Lean | Status |
|---|---|---|
| Fair Set-Up runs keep moving | `fixed_setup_not_idle` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

theorem fixed_setup_not_idle (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : ℕ → Fin k → ZMod n) (hfair : FairSeq (program k) n c)
    (hsetup : ∀ t, (∀ x < n, cfgOf (c t) x ≤ 1) ∧ ¬ IsFinal n (cfgOf (c t)))
    (T : ℕ) : ∃ t ≥ T, c (t + 1) ≠ c t := by
  by_contra hcon
  push Not at hcon
  -- the run is constant from `T` on
  have hs : ∀ s ≥ T, c s = c T := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih => rw [hcon s hs, ih]
  obtain ⟨i, y, hy, hm⟩ := setup_has_player n k hk hkn hc (c T) (hsetup T).1 (hsetup T).2
  obtain ⟨s, hsT, b, hb⟩ := hfair i T
  rw [hs (s + 1) (by omega), hs s hsT] at hb
  apply (moveOf_spec n k hk hkn hc (c T)
    (fun x hx => le_trans ((hsetup T).1 x hx) one_le_two) i b).1.mp hb.symm y hy
  unfold PlaysAt
  rw [ite_eq_left (hsetup T).1]
  exact hm

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
