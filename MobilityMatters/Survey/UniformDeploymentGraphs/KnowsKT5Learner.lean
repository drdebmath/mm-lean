module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingAlmost
public import MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LearnerOf

@[expose] public section

/-!
# The selection phase of Theorem 5 of [Shibata2022Almost]: agents that know `k` learn `n`

Subtask of hub task #3402 (Theorem 5 of [Shibata2022Almost], agents know `k` only,
`k ≥ 4`, synchronous 1-interval connected ring, `axes_dynamic_ring_almost`).

A **learner** is a knows-`k` algorithm (`KAlgorithm`, never halted) with a read-out `out` of
its states and a switch round `Tsw n`. `LearnerOk L C` says: on every well-formed instance
with `k ≥ 4`, in every admissible run,

* the read-out never reports a wrong ring size up to the switch round;
* at the switch round `Tsw n` (at most `C n² + C`) every agent reads out `n`, its node minus
  its home (`δ`), a base minus its home (`β`) and a rank `ρ < k`, such that the evenly spread
  sets `Uset n k (home + β)` of all agents agree and the destinations
  `home + β + offs n k ρ` are distinct (the data `dyn` has right after its decision,
  `DynamicSolver.decided`);
* the run makes at most `C n² + C` moves up to the switch round;
* at most `2 ^ (C k log₂ n + C)` states occur up to the switch round.

`learner_exists`: some learner satisfies it. This is the selection phase of Theorem 5
(Algorithms 3-6, Lemma 3, proof of Theorem 5, pp. 12-15): the agents walk clockwise and learn
`n` when they have met `k` tokens; by `DynamicSelection.coalesce_after_three_n` all of them
have toured the ring by round `3n` (they know the token set and decide as `dyn`,
`DynamicSolver.decision`) or all `k` agents meet on one node, with distinct ranks (tokens met
mod `k`); then the minor agent (one rank) and the `k - 1` major agents learn `n` within
`O(n²)` rounds and moves (Algorithms 4-6), and the node of the last meeting of all `k` agents
(seen by every agent in the same round) serves as the common base. Any other protocol with
these bounds is acceptable (the statement is an existence claim).

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithms 3-6, Lemma 3, proof of Theorem 5 (pp. 12-15) | `learner_exists` | PROVED (from `KnowsKT5Gathered.gathered_exists` and `KnowsKT5LearnerOf.learner_of_gathered`) |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Learner

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Models
open MobilityMatters.Survey.UniformDeploymentGraphs.Places
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver

/-- What an agent reads out at the switch round: the ring size, its node minus its home, its
base minus its home, its rank. -/
structure LInfo where
  n : ℕ
  δ : ℕ
  β : ℕ
  ρ : ℕ

/-- A **learner**: a knows-`k` algorithm, the read-out of its states (from `k` and the state),
and the switch round (from `n`). -/
structure Learner where
  alg : KAlgorithm
  out : ℕ → ℕ → Option LInfo
  Tsw : ℕ → ℕ

/-- The state `s` occurs on the instance by time `T`. -/
def OccursBy (alg : KAlgorithm) (w : UInstance) (T s : ℕ) : Prop :=
  ∃ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
    SchedOk axes_dynamic_ring_almost sch ∧ AdvOkN axes_dynamic_ring_almost adv ∧
    ∃ t ≤ T, ∃ i, (runN alg axes_dynamic_ring_almost.direction w sch adv t).st i = s

/-- **The specification of a learner** with the constant `C` (see the module docstring). -/
def LearnerOk (L : Learner) (C : ℕ) : Prop :=
  (∀ k s, L.alg.halted k s = false) ∧ (∀ n, L.Tsw n ≤ C * n ^ 2 + C) ∧
  ∀ w : UInstance, InstanceOk w → 4 ≤ w.k →
    {s | OccursBy L.alg w (L.Tsw w.n) s}.Finite ∧
    {s | OccursBy L.alg w (L.Tsw w.n) s}.ncard ≤ 2 ^ (C * (w.k * Nat.log2 w.n) + C) ∧
    ∀ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
      SchedOk axes_dynamic_ring_almost sch → AdvOkN axes_dynamic_ring_almost adv →
      movesByN L.alg axes_dynamic_ring_almost.direction w sch adv (L.Tsw w.n) ≤
        C * w.n ^ 2 + C ∧
      (∀ t ≤ L.Tsw w.n, ∀ i I,
        L.out w.k ((runN L.alg axes_dynamic_ring_almost.direction w sch adv t).st i) = some I →
          I.n = w.n) ∧
      ∃ I : Fin w.k → LInfo,
        (∀ i, L.out w.k ((runN L.alg axes_dynamic_ring_almost.direction w sch adv
          (L.Tsw w.n)).st i) = some (I i)) ∧
        (∀ i, (((I i).δ : ℕ) : ZMod w.n) =
          (runN L.alg axes_dynamic_ring_almost.direction w sch adv (L.Tsw w.n)).pos i -
            w.start i) ∧
        (∀ i, (I i).ρ < w.k) ∧
        (∀ i j, Uset w.n w.k (w.start i + ((I i).β : ZMod w.n)) =
          Uset w.n w.k (w.start j + ((I j).β : ZMod w.n))) ∧
        Function.Injective fun i =>
          w.start i + ((I i).β : ZMod w.n) + ((offs w.n w.k (I i).ρ : ℕ) : ZMod w.n)

/-- **The selection phase of Theorem 5** ([Shibata2022Almost] §4.1, Lemma 3): agents that know
`k ≥ 4` learn `n`, a common evenly spread set and distinct destinations within `O(n²)` rounds
and moves, with `O(k log n)` bits. -/
theorem learner_exists : ∃ L : Learner, ∃ C : ℕ, LearnerOk L C := by
  obtain ⟨G, C, hG⟩ := KnowsKT5Gathered.gathered_exists
  obtain ⟨alg, out, Tsw, C', hhalt, htime, hok⟩ :=
    KnowsKT5LearnerOf.learner_of_gathered G C hG
  let toInfo (p : ℕ × ℕ × ℕ × ℕ) : LInfo := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  refine ⟨⟨alg, fun k s => (out k s).map toInfo, Tsw⟩, C', hhalt, htime, fun w hw hk => ?_⟩
  obtain ⟨hfinite, hcard, hrun⟩ := hok w hw hk
  refine ⟨hfinite, hcard, fun sch adv hs ha => ?_⟩
  obtain ⟨hmoves, hsound, I, hread, hpos, hrank, hbase, hinj⟩ := hrun sch adv hs ha
  refine ⟨hmoves, ?_, fun i => toInfo (I i), ?_, hpos, hrank, hbase, hinj⟩
  · intro t ht i J hJ
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hJ
    exact hsound t ht i p hp
  · intro i
    simp only [hread i, Option.map_some]

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Learner
