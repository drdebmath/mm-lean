module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Stable
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Progress
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Count

@[expose] public section

/-!
# Runs of `rootedRule`: every agent settles within `O(k)` epochs (hub task 3406 split)

The research core of [Pattanayak2025OptimalAsync] Thm 2 p. 19 (rooted starts, Alg. 5) for the
concrete rule `rootedRule`: barrier invariant, DFS macro-state, anchors, scout counting, time
per probe batch, Retrace (see the brief of the task). The start phase is the sibling
`Run/Init.lean` (`rootedRule_init`), which may be imported.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (time part), for `rootedRule` | `rootedRule_allSettled` | PROVED from `rootedRule_init` (Run/Init), `barrier_init` (Run/Barrier), `rootedRule_progress` (Run/Progress, #3446) and `rootedRule_entries_le` (Run/Count, #3447); graphs without self-loops (`hloop`, source p. 5 "simple, undirected, connected graph"; coordinator ruling 16 Dec 2026 on #3507); fair SSYNC atomic LCM (finding A1) |

Proof: one epoch ends the start phase (`rootedRule_init`, round `t0`); then the group is at a
barrier or all agents are settled (`barrier_init`). Each further `E` epochs enter a new barrier
or settle everyone (`rootedRule_progress`), and at most `B·k + B` barriers are entered
(`rootedRule_entries_le`), so `1 + E·(B·k + B + 1)` epochs suffice. Epochs after `t0` are read
on the shifted schedule `fun u => R.act (t0 + u)` (`epochsBy_split`, `epochsBy_start`).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **Liveness in `O(k)` epochs**: on every fair run from a rooted start, every agent is
settled after `C·k + C` epochs. -/
theorem rootedRule_allSettled : ∃ C : ℕ, ∀ (n D k : ℕ) (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) →
    (∀ i j, R.pos 0 i = R.pos 0 j) →
    ∀ r, EpochsBy R.act (C * k + C) r → ∃ t ≤ r, AllSettled R t := by
  obtain ⟨E, hE⟩ := rootedRule_progress
  obtain ⟨B, hB⟩ := rootedRule_entries_le
  refine ⟨E * B + E + 1, fun n D k R hloop hroot r hr => ?_⟩
  obtain ⟨t0, hinit, ht0⟩ := rootedRule_init R hroot
  -- `m` rounds of progress after `t0`
  have key : ∀ m r', EpochsBy (fun u => R.act (t0 + u)) (E * m) r' →
      (∃ t ≤ t0 + r', AllSettled R t) ∨
        ∃ t, t0 ≤ t ∧ t ≤ t0 + r' ∧ Barrier R t ∧ m ≤ entries R t0 t := by
    intro m
    induction m with
    | zero =>
      intro r' _
      rcases barrier_init R hroot hinit with h | h
      · exact Or.inl ⟨t0, by omega, h⟩
      · exact Or.inr ⟨t0, le_rfl, by omega, h, Nat.zero_le _⟩
    | succ m ih =>
      intro r' hr'
      obtain ⟨s, hs, hm, hrest⟩ := epochsBy_split (fun u => R.act (t0 + u)) (E * m) E r'
        (by rwa [Nat.mul_succ] at hr')
      rcases ih s hm with ⟨t, ht, hset⟩ | ⟨t, htl, htu, hbar, hcnt⟩
      · exact Or.inl ⟨t, by omega, hset⟩
      · have hrest' : EpochsBy (fun u => R.act ((t0 + s) + u)) E (r' - s) := by
          have : (fun u => (fun u => R.act (t0 + u)) (s + u)) = fun u => R.act ((t0 + s) + u) := by
            funext u; simp only [Nat.add_assoc]
          rwa [this] at hrest
        have hfrom := epochsBy_start R.act (a := t0 + s) (a' := t) htu E (r' - s) hrest'
        obtain ⟨t', hlt, hle, hcase⟩ := hE n D k R hroot t0 hinit t htl hbar _ hfrom
        rcases hcase with hset | ⟨hn, hb⟩
        · exact Or.inl ⟨t', by omega, hset⟩
        · refine Or.inr ⟨t', by omega, by omega, hb, ?_⟩
          rw [entries_add R htl hlt.le]
          have := entries_pos R hlt hn hb
          omega
  have hr1 : EpochsBy R.act (1 + E * (B * k + B + 1)) r := by
    refine epochsBy_le_j R.act hr ?_
    nlinarith
  obtain ⟨s, hs, h1, hrest⟩ := epochsBy_split R.act 1 _ r hr1
  have hts := ht0 s h1
  have hrest' := epochsBy_start R.act (a := s) (a' := t0) hts _ _ hrest
  rcases key _ _ hrest' with ⟨t, ht, hset⟩ | ⟨t, htl, -, -, hcnt⟩
  · exact ⟨t, by omega, hset⟩
  · have := hB n D k R hloop hroot t0 hinit t htl
    omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
