module

public import MobilityMatters.Survey.ObliviousExploration.Models.Ring
public import MobilityMatters.Formalization.RingSizeClasses
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Program

@[expose] public section

/-! Part B of hub task 905: [Flocchini2013Ring] Theorem 3.4. -/

/-!
[Flocchini2013Ring] Algorithmica 65(3) 2013, Thm 3.4 p.19 (OPODIS 2007 Theorem 2 p.13): `k >= 17`
robots explore, with stop, every ring of `n > k` nodes with `gcd(n, k) = 1`.

Progress (hub task 1894): the abstract dynamics of an arbitrary program in `model_ring` (strong
multiplicity, fair atomic rounds, adversarial orientation per robot and round) are
`FlocchiniTeams.view`, `moveOf`, `Step`, `FairSeq`, `Explores` in `FlocchiniTeams/Dynamics.lean`
(subtask 2382).  Here `solves_of_explores` turns `Explores p w.n` into
`Models.model_ring.Solves p w`, `teamSolvesAt_of_explores` gives `TeamSolvesAt`, and
`flocchini_teams` follows from `FlocchiniTeams.exists_explorer` (`FlocchiniTeams/Program.lean`,
subtask 2384, the algorithm of Section 3; it uses the aperiodicity lemmas of
`FlocchiniTeams/Aperiodic.lean`, subtask 2383).  All subtasks are done and sorry-free, so
`flocchini_teams` is proved unconditionally.

| Item | Lean | Status |
|---|---|---|
| abstract dynamics | `FlocchiniTeams.view`, `moveOf`, `Step`, `FairSeq`, `Explores` (Dynamics.lean) | DEFINITION |
| exploration in the dynamics gives `Solves` in `model_ring` | `FlocchiniTeams.solves_of_explores` | PROVED |
| ... gives `TeamSolvesAt` | `FlocchiniTeams.teamSolvesAt_of_explores` | PROVED |
| [Flocchini2013Ring] Thm 3.4 p.19 | `flocchini_teams` | PROVED (via `FlocchiniTeams.exists_explorer`, subtask 2384) |

`#print axioms flocchini_teams`: `propext`, `Classical.choice`, `Quot.sound` (hub build, 8 Dec 2026).
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphRobots

/-- **The glue**: a program that explores in the abstract dynamics solves the instance in
`model_ring`. -/
theorem FlocchiniTeams.solves_of_explores (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (hex : Explores p w.n) : Models.model_ring.Solves p w := by
  intro pos hp e hi henv hs
  have hnf : MobilityMatters.Common.NoFaults e := henv.2.2.1
  have hfair : e.sched.Fair := hs.1
  let c : ℕ → Fin p.robots → ZMod w.n := fun t i => (e.conf t i).1.1
  have hact : ∀ t i, i ∈ e.sched t →
      c (t + 1) i = moveOf p w.n (c t) i (e.adv t i) := by
    intro t i hit
    have h := hnf t i
    simp only [MobilityMatters.Common.RelaxedExecution.FollowsStep] at h
    show (e.conf (t + 1) i).1.1 = _
    rw [h, MobilityMatters.Common.step_active_position _ _ _ _ _ hit]
    rfl
  have hstep : ∀ t, Step p w.n (c t) (c (t + 1)) := by
    intro t i
    by_cases hit : i ∈ e.sched t
    · exact Or.inr ⟨e.adv t i, hact t i hit⟩
    · left
      have h := hnf t i
      simp only [MobilityMatters.Common.RelaxedExecution.FollowsStep] at h
      show (e.conf (t + 1) i).1.1 = (e.conf t i).1.1
      rw [h]
      simp only [MobilityMatters.Common.step]
      split_ifs
      rfl
  have hfs : FairSeq p w.n c := by
    intro i T
    obtain ⟨t', ht', hit'⟩ := hfair i T
    exact ⟨t', ht', e.adv t' i, hact t' i hit'⟩
  have h0 : c 0 = pos := by
    funext i
    show (e.conf 0 i).1.1 = pos i
    rw [hi]
    rfl
  have hinj : Function.Injective (c 0) := by rw [h0]; exact hp
  obtain ⟨hcov, T, hT⟩ := hex c hinj hstep hfs
  refine ⟨fun y => ?_, T, fun t ht => ?_⟩
  · obtain ⟨t, i, hti⟩ := hcov y
    exact ⟨t, i, hti⟩
  · funext i
    exact Prod.ext (Prod.ext (congrFun (hT t ht) i) rfl) rfl

/-- A program with `0 < k < n` robots that explores the ring of `n` nodes gives `TeamSolvesAt`. -/
theorem FlocchiniTeams.teamSolvesAt_of_explores {n k : ℕ} (p : ObliviousRingProgram) (hp : p.robots = k)
    (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) (hex : Explores p n) : TeamSolvesAt Models.model_ring n k := by
  refine ⟨p, hp, trivial, trivial, trivial, trivial, ⟨⟨n, hn⟩, ⟨?_, rfl⟩⟩, ?_⟩
  · show 0 < p.robots ∧ p.robots < n
    omega
  · rintro w ⟨-, hw⟩
    have hw' : w.n = n := hw
    rw [← hw'] at hex
    exact solves_of_explores p w hex

/-- **[Flocchini2013Ring] Theorem 3.4** (p.19): `k ≥ 17` robots explore, with stop, every ring of
`n > k` nodes with `gcd(n, k) = 1`, in the generated model `model_ring`. -/
theorem flocchini_teams : ∀ n k : ℕ, 17 ≤ k → k < n → Nat.Coprime n k →
    TeamSolvesAt Models.model_ring n k := by
  intro n k hk hkn hc
  obtain ⟨p, hp, hex⟩ := FlocchiniTeams.exists_explorer n k hk hkn hc
  exact FlocchiniTeams.teamSolvesAt_of_explores p hp (by omega) (by omega) hkn hex

end MobilityMatters.Survey.ObliviousExploration.RingRemaining
