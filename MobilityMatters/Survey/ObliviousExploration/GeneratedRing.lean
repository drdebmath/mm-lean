module

public import MobilityMatters.Survey.ObliviousExploration.PeriodicObliviousTermination
public import MobilityMatters.Survey.ObliviousExploration.PeriodicBridge
public import MobilityMatters.Survey.ObliviousExploration.Bridge
public import MobilityMatters.Survey.ObliviousExploration.BatchRoundBridge
public import MobilityMatters.Variants.ObliviousExploration.FiveSixNative
public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeSource
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.Ring
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingSsync

@[expose] public section

/-!
# The agent lower bounds of `oblivious-exploration`, over the generated models

The rows below were proved before only in the papers' model `paperRingModel` on
**sub-families** of rings (`SixFamily`, `LcmFamily`), and bridged to the generated models
only as `..._generated_vacuous` (`Bridge.lean`); the two lower bounds of [Blin2010Exclusive]
were proved only vacuously, in models that fix the team (`Proofs.lean`).  Here they are
proved over the **exact generated models** `Models.model_ring`, `Models.model_ring_ssync` and
`Models.model_ring_exclusive_perpetual` -- every ring of `n ≥ 3` nodes, the adversary's
tower-free start, the papers' whole-ring view, the generated scheduler -- with no
restriction of the instances and no change of the generator.

| obligation (corrected shape of 24 Oct) | theorem |
|---|---|
| `lb_Devismes2013Probabilistic_ring_0`: no team of `≤ 3` explores every ring | `lb_devismes_ring` |
| `lb_Lamani2010Ring_ring_1`: no team of `≤ 4` explores every ring | `lb_lamani_ring` |
| `lb_Flocchini2013Ring_ring_3`: `Ω(log n)` agents on infinitely many rings | `lb_flocchini_ring` |
| the same three, `ring-ssync` | `lb_devismes_ring_ssync`, `lb_lamani_ring_ssync`, `lb_flocchini_ring_ssync` |
| `lb_Blin2010Exclusive_ring_exclusive_perpetual_0`: no team of `≤ 2` | `lb_blin_exclusive` |
| `lb_Blin2010Exclusive_ring_exclusive_perpetual_1`: three robots, rings of `< 10` nodes | `lb_blin_exclusive_small` |

**Why the uniform shapes need no sub-family.**  The obligations are uniform (`QuestionOn`:
no algorithm within the bound meets the goal on *every* ring it admits;
`NeedsOmegaOften`: on infinitely many rings), so one failing admitted ring per algorithm
suffices.  Every team of at most four robots divides `12`, so Lemma 2.1 of
[Flocchini2013Ring] (`k ∣ n`, `k < n`: the evenly spaced start, all robots sent the same
way under FSYNC; `PeriodicObliviousTermination.native_terminating_task_fails`, proved in the
generated model itself) defeats it on the ring of twelve nodes.  Lemma 1 of [Lamani2010Ring]
(four robots on the even rings) is **not** needed for the uniform shape; it remains the
content of the per-instance statement on `SixFamily` (`Proofs.lean`).  On the ring of
`lcm(1, …, m)` nodes a team with `8 k < log₂ n ≤ 8 m` has `k ≤ m`, so `k ∣ n`.  For the
exclusive perpetual goal, Ilcinkas' Lemma 1 (`k ∣ n`, `2k < n`;
`PeriodicBridge.native_task_fails_fixed`, in the generated model) defeats one or two robots
on six nodes and three robots on nine nodes.

**Not vacuous.**  In each model the smaller values exist (`small_teams_admitted`: the
one-robot program is admitted on every ring) and some admitted algorithm meets the goal:
* `ring_met`: five robots on the six-node ring (the tower and tower-chain modules of
  [Lamani2010Ring], `FiveSixNode.every_fair_execution`, which covers **every fair round
  schedule**, so the generated ASYNC run class too);
* `ring_ssync_met`: the same program under SSYNC (`FiveSixNative.admitted_solved_instance`);
* `exclusive_met`: the corrected three-robot algorithm of [Berard2016Formal] on every ring
  of `n ≥ 10`, `3 ∤ n` nodes (`CorrectedThree.correctedThree_sourceTask`, over every fair
  simultaneous phase schedule; transferred to fair round schedules by
  `correctedThree_fair_round`, with node and edge safety proved, not assumed);
* `blin_small_inhabited`: three robots are admitted on the ring of nine nodes, a ring of the
  class of row 19.

**Qualifiers.**  (1) The generated models carry `multiplicity := .strong` (exact counts);
the papers' robots have weak multiplicity.  An impossibility for robots that see exact
counts is an impossibility for robots that see less (`MultiplicityBridge`), so the lower
bounds are at least the survey's.  (2) The generated `async` value is a fair **round**
schedule (atomic rounds, `Scheduler.holdsRun`), a restriction of the papers' ASYNC: the
counterexecutions are FSYNC, which every ASYNC adversary may produce, so the impossibilities
hold in the papers' ASYNC too; the non-vacuity witnesses are for the model's run class.
(3) [Devismes2013Probabilistic]'s bound is also for probabilistic robots; the generated
models of `ring` and `ring-ssync` are deterministic, as the variants record.  (4) Row 19's
witness ring is the nine-node one (`3 ∣ 9`); the rings of four, five, seven and eight nodes
(Theorem 1 of [Blin2010Exclusive], from specific starts) are not needed by the uniform
shape and are not formalised.
-/

namespace MobilityMatters.Survey.ObliviousExploration.GeneratedRing

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

/-! ## Rings -/

/-- The ring of `n ≥ 3` nodes, as an instance. -/
def ring (n : ℕ) (hn : 3 ≤ n) : ObliviousRingInstance := ⟨n, hn⟩

/-- Every team of one to four robots divides `12`. -/
theorem dvd_twelve {k : ℕ} (h0 : 0 < k) (h4 : k ≤ 4) : k ∣ 12 := by
  interval_cases k <;> norm_num

/-! ## The failures, in the generated models -/

/-- **Lemma 2.1 of [Flocchini2013Ring] in `Models.model_ring`**: a team dividing the size of a
ring it is smaller than does not explore the ring and terminate. -/
theorem ring_fails_of_dvd (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (hk : 0 < p.robots) (hd : p.robots ∣ w.n) (hlt : p.robots < w.n) :
    ¬ Models.model_ring.Solves p w :=
  PeriodicObliviousTermination.native_terminating_task_fails
    Assumptions.Family.Scheduler.Async.meaning Assumptions.Family.Scheduler.Async.admitsFSync p w
    ⟨w.hn, hk, hd, hlt⟩

/-- **Lemma 2.1 of [Flocchini2013Ring] in `Models.model_ring_ssync`.** -/
theorem ring_ssync_fails_of_dvd (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (hk : 0 < p.robots) (hd : p.robots ∣ w.n) (hlt : p.robots < w.n) :
    ¬ Models.model_ring_ssync.Solves p w :=
  PeriodicObliviousTermination.native_terminating_task_fails
    Assumptions.Family.Scheduler.SSync.meaning Assumptions.Family.Scheduler.SSync.admitsFSync p w
    ⟨w.hn, hk, hd, hlt⟩

/-- **Lemma 1 of [Ilcinkas2019Exploration] in `Models.model_ring_exclusive_perpetual`**: a team
`k ∣ n` with `2 k < n` does not explore the ring exclusively and perpetually. -/
theorem exclusive_fails_of_dvd (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (hk : 0 < p.robots) (hd : p.robots ∣ w.n) (hlt : 2 * p.robots < w.n) :
    ¬ Models.model_ring_exclusive_perpetual.Solves p w :=
  PeriodicBridge.native_task_fails_fixed p w ⟨w.hn, hk, hd, hlt⟩

/-- On the ring of `lcm(1, …, m)` nodes, a team with `8 k < log₂ n` divides `n`. -/
theorem dvd_lcmUpto_of_log {m k : ℕ} (hk : 0 < k) (hlog : 8 * k < Nat.log2 (Nat.lcmUpto m)) :
    k ∣ Nat.lcmUpto m := by
  have hle := Proofs.log2_lcmUpto_le m
  exact Finset.dvd_lcm (s := Finset.Icc 1 m) (f := id)
    (Finset.mem_Icc.mpr ⟨hk, by omega⟩)

/-! ## The witnesses of non-vacuity -/

/-- **The smaller values exist**: the one-robot program is admitted on every ring, in each of
the three models. -/
theorem small_teams_admitted (w : ObliviousRingInstance) :
    Models.model_ring.admits Bridge.oneIdleProgram w ∧
      Models.model_ring_ssync.admits Bridge.oneIdleProgram w ∧
      Models.model_ring_exclusive_perpetual.admits Bridge.oneIdleProgram w := by
  have h : 0 < Bridge.oneIdleProgram.robots ∧ Bridge.oneIdleProgram.robots < w.n :=
    ⟨Nat.one_pos, by have := w.hn; show 1 < w.n; omega⟩
  exact ⟨h, h, h⟩

/-- The five-robot program of `FiveSixNode` solves the six-node ring under **every fair round
schedule** (weak multiplicity), the source round task. -/
theorem fiveSix_fair :
    SourceOperational.AlgorithmRoundTask (fun σ : RoundSchedule (Fin 5) => σ.Fair) .terminating
      (Variants.ObliviousExploration.FiveSixNode.program.toAlgorithm 6 .weak) := by
  intro pos hp e hi hf
  exact Variants.ObliviousExploration.FiveSixNode.every_fair_execution pos hp e hi hf

/-- **A solved admitted instance of the generated ASYNC terminating model**: five robots on
the six-node ring (the exact-count program `FiveSixNative.program`). -/
theorem fiveSix_async :
    Models.model_ring.Solves Variants.ObliviousExploration.FiveSixNative.program (ring 6 (by norm_num)) := by
  have hup := MultiplicityBridge.task_upgrade _ _ .terminating fiveSix_fair
  intro pos hp e hi henv hs
  have hinj : Function.Injective pos := hp
  have hnf : NoFaults e := henv.2.2.1
  have hfair : e.sched.Fair := hs.1
  exact hup pos hinj (e.toExecution hnf) hi hfair

/-- **The generated ASYNC terminating model is not degenerate.** -/
theorem ring_met : QuestionOn.Met Models.model_ring (fun _ => True) :=
  ⟨Variants.ObliviousExploration.FiveSixNative.program, ring 6 (by norm_num),
    ⟨by decide, by decide⟩, trivial, fiveSix_async⟩

/-- **The generated SSYNC terminating model is not degenerate.** -/
theorem ring_ssync_met : QuestionOn.Met Models.model_ring_ssync (fun _ => True) := by
  obtain ⟨p, w, hw, hs⟩ := Variants.ObliviousExploration.FiveSixNative.admitted_solved_instance
  exact ⟨p, w, hw, trivial, hs⟩

/-- The corrected three-robot algorithm solves the exclusive perpetual source task under
**every fair round schedule** (empty rounds allowed): each round is repeated as three
simultaneous Look, Compute and Move batches (`RingAsyncBatches.repeatRounds`), which is a fair
schedule of the batch task. -/
theorem correctedThree_fair_round {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n) (d : Multiplicity) :
    SourceOperational.AlgorithmRoundTask
      (fun σ : RoundSchedule (Fin 3) => σ.Fair) .exclusivePerpetual
      (Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm n d) := by
  intro pos hp e hi hf
  apply RingAsyncBatches.repeated_goal_implies_round_goal e
  have hfb := RingAsyncBatches.repeated_batch_fair
    (Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm n d) (e.conf 0) e.sched
    e.adv hf
  have ht := Variants.ObliviousExploration.CorrectedThree.correctedThree_sourceTask hn hdiv d pos hp
    (RingAsyncBatches.repeatRounds e.sched) (RingAsyncBatches.repeatFrames e.adv)
    (by simpa [hi] using hfb)
  simpa [hi] using ht

/-- **A solved admitted instance of the generated ASYNC exclusive perpetual model**: the
corrected three-robot algorithm on every ring of `n ≥ 10`, `3 ∤ n` nodes. -/
theorem correctedThree_solves {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n) :
    Models.model_ring_exclusive_perpetual.Solves
      Variants.ObliviousExploration.CorrectedThree.program (ring n (by omega)) := by
  intro pos hp e hi henv hs
  have hnf : NoFaults e := henv.2.2.1
  have hfair : e.sched.Fair := hs.1
  have hg := correctedThree_fair_round hn hdiv .strong pos hp (e.toExecution hnf) hi hfair
  refine ⟨hg.1, ?_⟩
  intro t i j hij heq
  exact hij (hg.2.1 t heq)

/-- **The generated exclusive perpetual model is not degenerate** (the ring of ten nodes). -/
theorem exclusive_met : QuestionOn.Met Models.model_ring_exclusive_perpetual (fun _ => True) :=
  ⟨Variants.ObliviousExploration.CorrectedThree.program, ring 10 (by norm_num),
    ⟨by decide, by decide⟩, trivial, correctedThree_solves le_rfl (by decide)⟩

/-- **The class of row 19 is inhabited**: three robots are admitted on the ring of nine nodes. -/
theorem blin_small_inhabited :
    QuestionOn.Inhabited Models.model_ring_exclusive_perpetual
      (fun w => Models.model_ring_exclusive_perpetual.size w < 10) :=
  ⟨Variants.ObliviousExploration.CorrectedThree.program, ring 9 (by norm_num),
    ⟨by decide, by decide⟩, by decide⟩

/-! ## The obligations -/

/-- **Row 3 — PROVED over the generated model `ring`**: no algorithm with at most three robots
explores every ring it admits and terminates (it fails on the ring of twelve nodes). -/
theorem lb_devismes_ring :
    Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_0
      Models.model_ring Models.model_ring_assumptions := by
  rintro ⟨alg, ha, -, -, -, ⟨w, hw, -⟩, hall⟩
  have hk : (alg : ObliviousRingProgram).robots ≤ 3 := ha w
  have hk0 : 0 < (alg : ObliviousRingProgram).robots := hw.1
  exact ring_fails_of_dvd alg (ring 12 (by norm_num)) hk0 (dvd_twelve hk0 (by omega))
    (by show _ < 12; omega)
    (hall (ring 12 (by norm_num)) ⟨hk0, by show _ < 12; omega⟩ trivial)

/-- **Row 4 — PROVED over the generated model `ring`**: no algorithm with at most four robots
explores every ring it admits and terminates (every such team divides `12`). -/
theorem lb_lamani_ring :
    Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_1
      Models.model_ring Models.model_ring_assumptions := by
  rintro ⟨alg, ha, -, -, -, ⟨w, hw, -⟩, hall⟩
  have hk : (alg : ObliviousRingProgram).robots ≤ 4 := ha w
  have hk0 : 0 < (alg : ObliviousRingProgram).robots := hw.1
  exact ring_fails_of_dvd alg (ring 12 (by norm_num)) hk0 (dvd_twelve hk0 hk)
    (by show _ < 12; omega)
    (hall (ring 12 (by norm_num)) ⟨hk0, by show _ < 12; omega⟩ trivial)

/-- **Row 9 — PROVED over the generated model `ring-ssync`**, as row 3. -/
theorem lb_devismes_ring_ssync :
    Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_ssync_0
      Models.model_ring_ssync Models.model_ring_ssync_assumptions := by
  rintro ⟨alg, ha, -, -, -, ⟨w, hw, -⟩, hall⟩
  have hk : (alg : ObliviousRingProgram).robots ≤ 3 := ha w
  have hk0 : 0 < (alg : ObliviousRingProgram).robots := hw.1
  exact ring_ssync_fails_of_dvd alg (ring 12 (by norm_num)) hk0 (dvd_twelve hk0 (by omega))
    (by show _ < 12; omega)
    (hall (ring 12 (by norm_num)) ⟨hk0, by show _ < 12; omega⟩ trivial)

/-- **Row 10 — PROVED over the generated model `ring-ssync`**, as row 4. -/
theorem lb_lamani_ring_ssync :
    Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_ssync_1
      Models.model_ring_ssync Models.model_ring_ssync_assumptions := by
  rintro ⟨alg, ha, -, -, -, ⟨w, hw, -⟩, hall⟩
  have hk : (alg : ObliviousRingProgram).robots ≤ 4 := ha w
  have hk0 : 0 < (alg : ObliviousRingProgram).robots := hw.1
  exact ring_ssync_fails_of_dvd alg (ring 12 (by norm_num)) hk0 (dvd_twelve hk0 hk)
    (by show _ < 12; omega)
    (hall (ring 12 (by norm_num)) ⟨hk0, by show _ < 12; omega⟩ trivial)

/-- The ring of `lcm(1, …, N + 512)` nodes. -/
noncomputable def lcmRing (N : ℕ) : ObliviousRingInstance :=
  ring (Nat.lcmUpto (N + 512)) (by have := (Bridge.lcmUpto_large N).1; omega)

/-- **Row 5 — PROVED over the generated model `ring`**: `Ω(log n)` agents on infinitely many
rings (`NeedsOmegaOften`), constant `8`: on the ring of `lcm(1, …, N + 512)` nodes the
one-robot program is admitted and below the bound, and every admitted team below the bound
divides the size (Lemma 2.1 of [Flocchini2013Ring], Theorem 4.1 part 2). -/
theorem lb_flocchini_ring :
    Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_3
      Models.model_ring Models.model_ring_assumptions := by
  refine ⟨8, by norm_num, fun N => ?_⟩
  obtain ⟨hle, hlog⟩ := Bridge.lcmUpto_large N
  refine ⟨lcmRing N, ?_, ⟨Bridge.oneIdleProgram, ⟨Nat.one_pos, ?_⟩, ?_⟩, ?_⟩
  · show N ≤ Nat.lcmUpto (N + 512)
    omega
  · show 1 < Nat.lcmUpto (N + 512)
    omega
  · show 8 * 1 < Nat.log2 (Nat.lcmUpto (N + 512))
    omega
  · intro alg hadm hlt
    have hadm' : 0 < (alg : ObliviousRingProgram).robots ∧
        (alg : ObliviousRingProgram).robots < Nat.lcmUpto (N + 512) := hadm
    have hlt' : 8 * (alg : ObliviousRingProgram).robots < Nat.log2 (Nat.lcmUpto (N + 512)) := hlt
    exact ring_fails_of_dvd alg (lcmRing N) hadm'.1 (dvd_lcmUpto_of_log hadm'.1 hlt') hadm'.2

/-- **Row 11 — PROVED over the generated model `ring-ssync`**, as row 5. -/
theorem lb_flocchini_ring_ssync :
    Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_ssync_3
      Models.model_ring_ssync Models.model_ring_ssync_assumptions := by
  refine ⟨8, by norm_num, fun N => ?_⟩
  obtain ⟨hle, hlog⟩ := Bridge.lcmUpto_large N
  refine ⟨lcmRing N, ?_, ⟨Bridge.oneIdleProgram, ⟨Nat.one_pos, ?_⟩, ?_⟩, ?_⟩
  · show N ≤ Nat.lcmUpto (N + 512)
    omega
  · show 1 < Nat.lcmUpto (N + 512)
    omega
  · show 8 * 1 < Nat.log2 (Nat.lcmUpto (N + 512))
    omega
  · intro alg hadm hlt
    have hadm' : 0 < (alg : ObliviousRingProgram).robots ∧
        (alg : ObliviousRingProgram).robots < Nat.lcmUpto (N + 512) := hadm
    have hlt' : 8 * (alg : ObliviousRingProgram).robots < Nat.log2 (Nat.lcmUpto (N + 512)) := hlt
    exact ring_ssync_fails_of_dvd alg (lcmRing N) hadm'.1 (dvd_lcmUpto_of_log hadm'.1 hlt')
      hadm'.2

/-- **Row 18 — PROVED over the generated model `ring-exclusive-perpetual`** (previously only
vacuously): no algorithm with at most two robots explores every ring it admits exclusively
and perpetually (one or two robots fail on the ring of six nodes). -/
theorem lb_blin_exclusive :
    Claims.oblivious_exploration.obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0
      Models.model_ring_exclusive_perpetual Models.model_ring_exclusive_perpetual_assumptions := by
  rintro ⟨alg, ha, -, -, -, ⟨w, hw, -⟩, hall⟩
  have hk : (alg : ObliviousRingProgram).robots ≤ 2 := ha w
  have hk0 : 0 < (alg : ObliviousRingProgram).robots := hw.1
  have hd : (alg : ObliviousRingProgram).robots ∣ 6 := by
    interval_cases h : (alg : ObliviousRingProgram).robots <;> norm_num
  exact exclusive_fails_of_dvd alg (ring 6 (by norm_num)) hk0 hd (by show _ < 6; omega)
    (hall (ring 6 (by norm_num)) ⟨hk0, by show _ < 6; omega⟩ trivial)

/-- **Row 19 — PROVED over the generated model `ring-exclusive-perpetual`** (previously only
vacuously, and only in the `k ∣ n` sub-family): no algorithm with three robots explores every
ring of fewer than ten nodes that it admits exclusively and perpetually (it fails on the ring
of nine nodes). -/
theorem lb_blin_exclusive_small :
    Claims.oblivious_exploration.obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1
      Models.model_ring_exclusive_perpetual Models.model_ring_exclusive_perpetual_assumptions := by
  rintro ⟨alg, ha, -, -, -, ⟨w, hw, -⟩, hall⟩
  have hk : (alg : ObliviousRingProgram).robots = 3 := ha w
  have hk0 : 0 < (alg : ObliviousRingProgram).robots := hw.1
  exact exclusive_fails_of_dvd alg (ring 9 (by norm_num)) hk0 (by rw [hk]; show 3 ∣ 9; norm_num)
    (by show 2 * _ < 9; omega)
    (hall (ring 9 (by norm_num)) ⟨hk0, by show _ < 9; omega⟩ (by show 9 < 10; norm_num))

end MobilityMatters.Survey.ObliviousExploration.GeneratedRing

#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.lb_devismes_ring
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.lb_lamani_ring
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.lb_flocchini_ring
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.lb_devismes_ring_ssync
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.lb_lamani_ring_ssync
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.lb_flocchini_ring_ssync
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.lb_blin_exclusive
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.lb_blin_exclusive_small
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.ring_met
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.ring_ssync_met
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.exclusive_met
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.blin_small_inhabited
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRing.small_teams_admitted
