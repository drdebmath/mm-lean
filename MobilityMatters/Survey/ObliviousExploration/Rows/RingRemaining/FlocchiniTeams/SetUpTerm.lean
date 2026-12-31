module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Reading
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLive
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpDminMono
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpTypeC
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedDmin

@[expose] public section

/-!
# no fair run stays in Set-Up forever [Flocchini2013Ring Thm 3.1]

Subtask of hub task 2384 (FlocchiniTeams/Program.lean). See the brief.

[Flocchini2013Ring] Algorithmica 65(3) 2013,
Lemmas 3.1-3.6 and Theorem 3.1, pp.10-14, in the atomic-round dynamics of `Dynamics.lean`.

Proof (glue over the subtasks of hub task 2396): the interdistance `dmin` never increases in a
Set-Up round (`setup_dmin_mono`, task 2420), so it is constant from some round `T` on.  From `T` on no
configuration has type C: a type C round that moves a robot lowers `dmin` (`setup_typeC_lowers`, task
2421), so a type C configuration would stay forever, while it has a player (`setup_has_player`, task
2419) that moves when activated (`moveOf_spec`, Reading.lean) and fairness activates it.  The run from
`T` on contradicts `setup_fixed_dmin` (task 2422: types A, B1, B2 at a fixed interdistance).

| Item | Lean | Status |
|---|---|---|
| no fair run stays in Set-Up forever [Flocchini2013Ring Thm 3.1] | `setup_terminates` | PROVED (from tasks 2419-2422 and `moveOf_spec`, all sorry-free; atomic-round dynamics of `Dynamics.lean`) |

`#print axioms setup_terminates`: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

theorem setup_terminates (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : ℕ → Fin k → ZMod n) (hstep : ∀ t, Step (program k) n (c t) (c (t + 1)))
    (hfair : FairSeq (program k) n c)
    (hsetup : ∀ t, (∀ x < n, cfgOf (c t) x ≤ 1) ∧ ¬ IsFinal n (cfgOf (c t))) : False := by
  classical
  -- a player of `c t` that is activated moves
  have hplay : ∀ t (i : Fin k) (b : Bool) (y : ℕ), y < n →
      ((c t i).val, y) ∈ setupPlayers n (cfgOf (c t)) →
      moveOf (program k) n (c t) i b ≠ c t i := by
    intro t i b y hy hm heq
    apply (moveOf_spec n k hk hkn hc (c t) (fun x hx => le_trans ((hsetup t).1 x hx) one_le_two) i b).1.mp heq y hy
    unfold PlaysAt
    split_ifs with hf
    · exact hm
    · exact absurd (hsetup t).1 hf
  -- a fair run is not constant from some time on
  have hstuck : ∀ t, (∀ s ≥ t, c s = c t) → False := by
    intro t hs
    obtain ⟨i, y, hy, hm⟩ := setup_has_player n k hk hkn hc (c t) (hsetup t).1 (hsetup t).2
    obtain ⟨s, hst, b, hb⟩ := hfair i t
    rw [hs (s + 1) (by omega), hs s hst] at hb
    exact hplay t i b y hy hm hb.symm
  -- the interdistance is non-increasing, hence constant from some time `T` on
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ, ∀ t, D t = dmin n (cfgOf (c t)) := ⟨_, fun _ => rfl⟩
  have hmono : ∀ t, D (t + 1) ≤ D t := fun t => by
    rw [hD, hD]
    exact setup_dmin_mono n k hk hkn hc (c t) (c (t + 1)) (hsetup t).1 (hsetup t).2 (hstep t)
      (hsetup (t + 1)).1
  have hanti : ∀ t s, t ≤ s → D s ≤ D t := by
    intro t s hts
    induction s, hts using Nat.le_induction with
    | base => exact le_rfl
    | succ s _ ih => exact (hmono s).trans ih
  have hex : ∃ v, ∃ t, D t = v := ⟨D 0, 0, rfl⟩
  obtain ⟨T, hT⟩ := Nat.find_spec hex
  have hconst : ∀ t ≥ T, D t = D T := by
    intro t ht
    apply le_antisymm (hanti T t ht)
    rw [hT]
    exact Nat.find_min' hex ⟨t, rfl⟩
  -- from `T` on no configuration has type C: a type C configuration would stay forever
  have hnC : ∀ t, kind n (cfgOf (c (T + t))) ≠ .C := by
    intro t hK
    apply hstuck (T + t)
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      by_contra hne
      have hlt := setup_typeC_lowers n k hk hkn hc (c s) (c (s + 1)) (hsetup s).1 (hsetup s).2
        (by rw [ih]; exact hK) (hstep s) (by rw [ih]; exact hne) (hsetup (s + 1)).1
      rw [← hD, ← hD] at hlt
      have h1 := hconst (s + 1) (by omega)
      have h2 := hconst s (by omega)
      omega
  -- the run from `T` on contradicts `setup_fixed_dmin`
  refine setup_fixed_dmin n k hk hkn hc (fun t => c (T + t)) (fun t => hstep (T + t)) ?_
    (fun t => hsetup (T + t)) ?_ hnC
  · intro i T'
    obtain ⟨t, ht, b, hb⟩ := hfair i (T + T')
    refine ⟨t - T, by omega, b, ?_⟩
    show c (T + (t - T + 1)) i = moveOf (program k) n (c (T + (t - T))) i b
    have e1 : T + (t - T + 1) = t + 1 := by omega
    have e2 : T + (t - T) = t := by omega
    rw [e1, e2]
    exact hb
  · intro t
    show dmin n (cfgOf (c (T + t))) = dmin n (cfgOf (c (T + 0)))
    rw [← hD, ← hD, hconst (T + t) (by omega), hconst (T + 0) (by omega)]

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
