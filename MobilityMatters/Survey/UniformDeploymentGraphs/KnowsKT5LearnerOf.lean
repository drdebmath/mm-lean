module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingAlmost
public import MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LCount
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LMoves
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LFinal

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost]: the clockwise tour, then the gathered phase

Subtask of hub task #3414 (the selection phase of Theorem 5, agents know `k` only,
`k ≥ 4`, `axes_dynamic_ring_almost`).

`learner_of_gathered`: from any gathered-phase protocol `G` with `GOk G C`
(`KnowsKT5Gathered.lean`, case (b) of the selection phase), there is a knows-`k` algorithm with
a read-out and a switch round satisfying the specification `LearnerOk` of
`KnowsKT5Learner.lean`, written out here with the read-out `(n, δ, β, ρ)` as a tuple (that file
imports this one, so it cannot be imported here). The algorithm is Algorithm 3 of
[Shibata2022Almost] (p. 13) with `G` for Algorithms 4-6: every agent walks clockwise,
recording the offsets of the tokens it meets, and learns `n` as the offset of the `k`-th token
after leaving its home; if all `k` agents are on one node (`View.agents = k`, seen by all in
the same round, at the latest in round `3n` by `DynamicSelection.coalesce_after_three_n`), they
run `G` with the ranks "tokens met mod `k`" and the base "gathering node"; otherwise every agent
has toured by round `3n` and decides as `dyn` does (`DynamicSolver.decision`, `token_dest`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithm 3, Lemma 3, proof of Theorem 5 (pp. 12-15) | `learner_of_gathered` | PROVED (for every gathered-phase protocol `G` with `GOk G C`, a hypothesis of the statement) |
| Algorithm 3 on top of `G` | `KnowsKT5LProtocol.lAlg`, `lOut`, `Tsw` | DEFINED (subtask #3483) |
| states, moves, read-out | `KnowsKT5LCount.learner_count`, `KnowsKT5LMoves.learner_moves`, `KnowsKT5LFinal.learner_final` | PROVED (subtasks #3487-#3489, on #3483-#3486) |

The witness is `lAlg G C` with `lOut`, `Tsw C n = 3n + C n² + C + 2` and the constant
`D₁ + D₂ + C + 5` (`D₁`, `D₂` from the state and move bounds).
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LearnerOf

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Models
open MobilityMatters.Survey.UniformDeploymentGraphs.Places
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered

/-- **The selection phase of Theorem 5 from a gathered-phase protocol** ([Shibata2022Almost]
§4.1, Algorithm 3, Lemma 3): `LearnerOk` of `KnowsKT5Learner.lean`, the read-out
`(n, δ, β, ρ)` written as a tuple. -/
theorem learner_of_gathered (G : GProto) (C : ℕ) (hG : GOk G C) :
    ∃ (alg : KAlgorithm) (out : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)) (Tsw : ℕ → ℕ) (C' : ℕ),
      (∀ k s, alg.halted k s = false) ∧ (∀ n, Tsw n ≤ C' * n ^ 2 + C') ∧
      ∀ w : UInstance, InstanceOk w → 4 ≤ w.k →
        {s | ∃ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
          SchedOk axes_dynamic_ring_almost sch ∧ AdvOkN axes_dynamic_ring_almost adv ∧
          ∃ t ≤ Tsw w.n, ∃ i,
            (runN alg axes_dynamic_ring_almost.direction w sch adv t).st i = s}.Finite ∧
        {s | ∃ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
          SchedOk axes_dynamic_ring_almost sch ∧ AdvOkN axes_dynamic_ring_almost adv ∧
          ∃ t ≤ Tsw w.n, ∃ i,
            (runN alg axes_dynamic_ring_almost.direction w sch adv t).st i = s}.ncard ≤
          2 ^ (C' * (w.k * Nat.log2 w.n) + C') ∧
        ∀ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
          SchedOk axes_dynamic_ring_almost sch → AdvOkN axes_dynamic_ring_almost adv →
          movesByN alg axes_dynamic_ring_almost.direction w sch adv (Tsw w.n) ≤
            C' * w.n ^ 2 + C' ∧
          (∀ t ≤ Tsw w.n, ∀ i (I : ℕ × ℕ × ℕ × ℕ),
            out w.k ((runN alg axes_dynamic_ring_almost.direction w sch adv t).st i) = some I →
              I.1 = w.n) ∧
          ∃ I : Fin w.k → ℕ × ℕ × ℕ × ℕ,
            (∀ i, out w.k ((runN alg axes_dynamic_ring_almost.direction w sch adv
              (Tsw w.n)).st i) = some (I i)) ∧
            (∀ i, (((I i).2.1 : ℕ) : ZMod w.n) =
              (runN alg axes_dynamic_ring_almost.direction w sch adv (Tsw w.n)).pos i -
                w.start i) ∧
            (∀ i, (I i).2.2.2 < w.k) ∧
            (∀ i j, Uset w.n w.k (w.start i + ((I i).2.2.1 : ZMod w.n)) =
              Uset w.n w.k (w.start j + ((I j).2.2.1 : ZMod w.n))) ∧
            Function.Injective fun i =>
              w.start i + ((I i).2.2.1 : ZMod w.n) + ((offs w.n w.k (I i).2.2.2 : ℕ) : ZMod w.n) := by
  obtain ⟨D1, hD1⟩ := KnowsKT5LCount.learner_count G C hG
  obtain ⟨D2, hD2⟩ := KnowsKT5LMoves.learner_moves G C hG
  refine ⟨KnowsKT5LProtocol.lAlg G C, KnowsKT5LProtocol.lOut, KnowsKT5LProtocol.Tsw C,
    D1 + D2 + C + 5, fun _ _ => rfl, fun n => ?_, fun w hw hk => ?_⟩
  · have h1 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    simp only [KnowsKT5LProtocol.Tsw]
    nlinarith
  · obtain ⟨hfin, hcard⟩ := hD1 w hw hk
    refine ⟨hfin, hcard.trans (Nat.pow_le_pow_right (by norm_num) ?_), fun sch adv hs ha => ?_⟩
    · exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
    · obtain ⟨hsound, hfinal⟩ := KnowsKT5LFinal.learner_final G C hG w hw hk sch adv hs ha
      exact ⟨(hD2 w hw hk sch adv hs ha).trans
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)), hsound, hfinal⟩


end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LearnerOf
