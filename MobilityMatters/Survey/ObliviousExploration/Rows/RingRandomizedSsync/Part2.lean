module

public import MobilityMatters.Formalization.Bound.ObliviousExploration.RingRandomizedSsync
public import MobilityMatters.Survey.ObliviousExploration.Rows.Shared.RandomizedFourSmall
public import MobilityMatters.Survey.ObliviousExploration.Rows.Shared.RandomizedFourLarge
public import MobilityMatters.Survey.ObliviousExploration.Rows.Shared.RandomizedThreeFail

@[expose] public section
/-!
# Row of `ring-randomized-ssync`: four probabilistic robots are optimal on the rings of more than 4 nodes

Hub task #6391; the row is stated over the generated model `Models.model_ring_randomized_ssync`
(audit #298, engine #829).

| Source | Lean | Status |
|---|---|---|
| Survey optimality, `agents` = 4 for `n > 4` | `obligation_optimal_agents_ring_randomized_ssync_at_model` | PROVED |
| upper half, `4 < n ≤ 8`: [Devismes2010Small] Theorem 5, p. 5 | `four_robots_explore` (from #6093) | PROVED |
| upper half, `n > 8`: [Devismes2013Probabilistic] (report RR-6838) Theorem 3, p. 23 | `four_robots_explore` (from #6390) | PROVED |
| lower half: [Devismes2013Probabilistic] RR-6838 Corollary 2, p. 15 | `four_le_robots` (from #6386) | PROVED (as the row states it, see below) |
| termination in finite *expected* time (both papers) | -- | NOT FORMALISED (the model's goal is termination with probability 1) |

**Declared deviations.**
* Neither paper states one algorithm for all `n > 4`.  `program` chooses by the ring size between the
  program for `n ≤ 8` and the program for `n > 8`; in this engine a program is given `n`.
* Both programs are variants of the papers' algorithms, not transcriptions; the module docstrings of
  `Rows/RingRandomizedSsync.lean` and `Rows/RingRandomizedSsyncUpper.lean` list the differences.
* The lower half is the row's uniform reading: a team that explores *every* ring of the class that
  admits it has at least four robots.  The proof uses the ring of nine nodes only.  That one to three
  robots fail on each single ring of 5 to 8 nodes (part of Corollary 2) is NOT FORMALISED here.

**Imports.**  The three results are used from the lemma files `Rows/Shared/RandomizedFourSmall.lean`,
`Rows/Shared/RandomizedFourLarge.lean` and `Rows/Shared/RandomizedThreeFail.lean`, which the variant's
three other rows use too; no proof file of another row is imported.

**Proof.**  `solves_congr`: a run on `n` nodes reads only `compute n`, so `program` solves a ring as
soon as the program chosen for its size does.

**Non-vacuity.**  The class is inhabited by `program` on the ring of five nodes (part of the row), and
the smaller teams that the lower half excludes are admitted (`RingRandomizedSsyncLower.small_teams_admitted`,
`Rows/RingRandomizedSsyncLower.lean`, not imported here).
-/

namespace MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync.Part2

open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.RingRandomized
open MobilityMatters.Survey.ObliviousExploration.Rows

/-- Whether a program solves a ring depends only on its *Compute* phase for that ring size. -/
theorem solves_congr {k : ℕ} {f g : ∀ n : ℕ, RingView n → Bits → RingStep}
    (hf : ∀ (n : ℕ) (v : RingView n) (s : RingStep), MeasurableSet {b : Bits | f n v b = s})
    (hg : ∀ (n : ℕ) (v : RingView n) (s : RingStep), MeasurableSet {b : Bits | g n v b = s})
    (w : ObliviousRingInstance) (h : f w.n = g w.n) (hs : Solves ⟨k, f, hf⟩ w) :
    Solves ⟨k, g, hg⟩ w := by
  intro c₀ hc₀ σ
  have hr : ∀ A o b c, RingRandomized.round ⟨k, g, hg⟩ w.n A o b c =
      RingRandomized.round ⟨k, f, hf⟩ w.n A o b c := by
    intro A o b c
    unfold RingRandomized.round
    simp only [h]
  have ht : ∀ ω t, trace ⟨k, g, hg⟩ w.n σ c₀ ω t = trace ⟨k, f, hf⟩ w.n σ c₀ ω t := by
    intro ω t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [trace, ih]
      exact congrArg₂ Prod.mk (hr _ _ _ _) rfl
  have hp : ∀ ω, pos ⟨k, g, hg⟩ w.n σ c₀ ω = pos ⟨k, f, hf⟩ w.n σ c₀ ω := fun ω =>
    funext fun t => congrArg Prod.fst (ht ω t)
  have hq : ∀ ω, sched ⟨k, g, hg⟩ w.n σ c₀ ω = sched ⟨k, f, hf⟩ w.n σ c₀ ω := fun ω =>
    funext fun t => congrArg (fun x : Placement w.n k × List (Placement w.n k) => σ.act t x.1 x.2) (ht ω t)
  have := hs c₀ hc₀ σ
  simpa only [hp, hq] using this

/-- The *Compute* phase of four robots for every ring size: the program for at most eight nodes, or
the program for more than eight nodes. -/
noncomputable def compute (n : ℕ) : RingView n → Bits → RingStep :=
  if n ≤ 8 then RowsRingRandomizedSsync.program.compute n
  else RingRandomizedSsyncUpper.program.compute n

/-- On at most eight nodes the robots follow the program of [Devismes2010Small]'s row. -/
theorem compute_small {n : ℕ} (h : n ≤ 8) :
    RowsRingRandomizedSsync.program.compute n = compute n := (ite_eq_left h).symm

/-- On more than eight nodes the robots follow the program of [Devismes2013Probabilistic]'s row. -/
theorem compute_large {n : ℕ} (h : ¬ n ≤ 8) :
    RingRandomizedSsyncUpper.program.compute n = compute n := (ite_eq_right h).symm

/-- **Four probabilistic robots for every ring of more than four nodes.** -/
noncomputable def program : RandRingProgram where
  robots := 4
  compute := compute
  measurableSet_compute n v s := by
    by_cases h : n ≤ 8
    · rw [← compute_small h]
      exact RowsRingRandomizedSsync.program.measurableSet_compute n v s
    · rw [← compute_large h]
      exact RingRandomizedSsyncUpper.program.measurableSet_compute n v s

/-- **Upper half** ([Devismes2010Small] Theorem 5, p. 5; [Devismes2013Probabilistic] RR-6838
Theorem 3, p. 23): `program` explores every ring of more than four nodes and stops, with
probability 1. -/
theorem four_robots_explore (w : ObliviousRingInstance) (hw : 4 < w.n) : Solves program w := by
  by_cases h : w.n ≤ 8
  · exact solves_congr RowsRingRandomizedSsync.program.measurableSet_compute
      program.measurableSet_compute w (compute_small h)
      (RowsRingRandomizedSsync.four_robots_explore w ⟨hw, h⟩)
  · exact solves_congr RingRandomizedSsyncUpper.program.measurableSet_compute
      program.measurableSet_compute w (compute_large h)
      (RingRandomizedSsyncUpper.four_robots_explore w (not_le.mp h))

/-- **Lower half** ([Devismes2013Probabilistic] RR-6838 Corollary 2, p. 15, uniform reading): a
non-empty team that explores every ring of more than four nodes that admits it has at least four
robots; at most three fail on the ring of nine nodes. -/
theorem four_le_robots (p : RandRingProgram) (hk : 0 < p.robots)
    (hall : ∀ w : ObliviousRingInstance, 4 < w.n → p.robots < w.n → Solves p w) :
    4 ≤ p.robots := by
  by_contra h
  have hk3 : p.robots ≤ 3 := by omega
  exact RingRandomizedSsyncLower.three_robots_fail p hk hk3 ⟨9, by norm_num⟩ le_rfl
    (hall ⟨9, by norm_num⟩ (by norm_num) (show p.robots < 9 by omega))

/-- **The survey row, over the generated model**: four probabilistic robots are necessary and
sufficient on the rings of more than four nodes. -/
theorem obligation_optimal_agents_ring_randomized_ssync_at_model :
    Claims.oblivious_exploration.obligation_optimal_agents_ring_randomized_ssync_at_model := by
  refine ⟨⟨program, le_refl 4, ⟨⟨5, by norm_num⟩, show 4 < 5 by norm_num, ?_⟩,
    fun w hw _ => four_robots_explore w hw⟩, ?_⟩
  · exact ⟨show 0 < 4 by norm_num, show 4 < 5 by norm_num⟩
  · rintro p ⟨w, -, hadm⟩ hall
    exact four_le_robots p hadm.1 fun w hw hlt => hall w hw ⟨hadm.1, hlt⟩

end MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync.Part2
