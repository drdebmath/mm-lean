module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeSource
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingExclusivePerpetual
public import MobilityMatters.Formalization.TeamFromInstance.Admitted

@[expose] public section

/-!
# Three robots explore the ring exclusively and perpetually in full ASYNC

The generated model `Models.model_ring_exclusive_perpetual` reads `async` as fair **atomic
rounds**: a robot never moves on an outdated view there.  This file states the two upper-bound
rows of the variant over the sources' ASYNC, on the engine `RingAsyncBatches` (hub task 7306).
No engine is defined here.

## The model

`asyncModel d` is the generated model with **only the executions replaced**: `Solves` is
`RingAsyncBatches.Task .exclusivePerpetual`.  The assumptions, the instances, the programs, the
measures and the admission (`0 < k < n`) are the generated model's.

* At every event a set of robots acts, each performing its own next phase; Look, Compute and
  Move of a robot are three separate events, with any finite delay between them.
  [Berard2016Formal], §3.2, printed p. 6: "Any finite delay may elapse between LC and Move
  phases: During each phase a set Sched is chosen, and all robots in this set execute an action
  [...] Hence, a robot can move according to an outdated observation."  Fig. 3 of the same page
  has the separate Compute phase.
* A Move is instantaneous, so a Look sees robots on nodes only, and the scheduler is fair:
  [Blin2010Exclusive], report, §2, p. 3.  Fairness counts completed cycles.
* The orientation of a view is chosen by the adversary at every Look (no chirality).
* The run starts from any placement with at most one robot on a node (same page).
* The goal ([Blin2010Exclusive], report, p. 2): each robot visits each node infinitely often, no
  two robots are ever on one node, and no two robots cross the same edge.  Safety is part of the
  goal; no run is filtered out for being unsafe.

The program knows `n` (its views have length `n`).  `d` is the multiplicity detection; the
generated model has `.strong`, and the rows hold for every `d`.

## The program

`CorrectedThree.program` is the rule table of [Berard2016Formal], Table 7 (printed pp. 20–21),
with rule RC5 as corrected in §7.3 (printed p. 22).  It is the paper's, not ours.  The algorithm
of [Blin2010Exclusive] has the original RC5, for which model checking found a collision in ASYNC
([Berard2016Formal], §7.3, Fig. 12); row 0 asks for **some** algorithm and is proved with the corrected one.

## Status

| source statement | Lean name | status |
|---|---|---|
| [Berard2016Formal], Theorems 2 and 3: `n ≥ 10`, `3 ∤ n`, three robots, ASYNC | `berard_async` | PROVED over `asyncModel d`, every `d` |
| [Blin2010Exclusive], §3: `n ≥ 10`, three robots, ASYNC (`3 ∤ n` as the survey records) | `blin_async` | PROVED as an existence statement, with the corrected program |
| correctness of the original program of [Blin2010Exclusive] in ASYNC | none | NOT STATED: refuted by [Berard2016Formal] |
| the model's assumptions are the survey's | `asyncModel_assumptions` | PROVED |
| every program has a fair run from every start | `asyncModel_run_exists` | PROVED |
| a solver; a three-robot program that fails | `corrected_solves`, `idle_fails` | PROVED |

The mathematical content is `CorrectedThree.correctedThree_sourceTask` (accepted before); this
file supplies the model and states the rows over it.  Related results, not imported here (import
budget): `SerialBatchAdapter.correctedThree_algorithmAsyncTask` is the same program under one
event at a time, and `SerialAsyncScopedModel.small_impossible` says that one or two robots fail
there; `GeneratedRing.correctedThree_fair_round` transfers the program to the atomic rounds of
the generated model.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingThreeAsync

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

/-! ## The model -/

/-- The task in full ASYNC: from every tower-free start, every fair run of simultaneous or
separate Look, Compute and Move events meets the exclusive perpetual goal. -/
def AsyncSolves (d : Multiplicity) (p : ObliviousRingProgram) (w : ObliviousRingInstance) : Prop :=
  RingAsyncBatches.Task .exclusivePerpetual (p.toAlgorithm w.n d)

/-- **The full ASYNC model** of the variant "Rings, ASYNC, exclusive perpetual": the generated
model with its atomic rounds replaced by asynchronous events with possibly outdated views. -/
noncomputable def asyncModel (d : Multiplicity) : Model :=
  { Models.model_ring_exclusive_perpetual with
    goal := AsyncSolves d
    Solves := AsyncSolves d }

/-- The full ASYNC model with the multiplicity detection of the generated model. -/
noncomputable abbrev model_ring_exclusive_perpetual_async : Model := asyncModel .strong

/-- The assumptions are the ones the survey records for the variant. -/
theorem asyncModel_assumptions (d : Multiplicity) :
    (asyncModel d).assumptions =
      Claims.oblivious_exploration.assumptions_ring_exclusive_perpetual :=
  Models.model_ring_exclusive_perpetual_assumptions

theorem asyncModel_solves_iff (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) :
    (asyncModel d).Solves p w ↔
      RingAsyncBatches.Task .exclusivePerpetual (p.toAlgorithm w.n d) := Iff.rfl

theorem asyncModel_admits_iff (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) :
    (asyncModel d).admits p w ↔ 0 < p.robots ∧ p.robots < w.n := Iff.rfl

/-- **Runs exist**: every program has a fair asynchronous run from every placement, so
`Solves` is never true for lack of runs. -/
theorem asyncModel_run_exists (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) (pos : Fin p.robots → ZMod w.n) :
    ∃ active : RoundSchedule (Fin p.robots), ∃ frames : ℕ → Fin p.robots → Bool,
      RingAsyncBatches.Fair (p.toAlgorithm w.n d)
        (initialConfiguration (obliviousRingSystem w.n p.robots d) (p.toAlgorithm w.n d) pos)
        active frames := by
  exact ⟨fun _ => Set.univ, fun _ _ => true, RingAsyncBatches.fair_of_active _ _ _ _
    (fun i t => ⟨t, le_rfl, Set.mem_univ i⟩)⟩

/-! ## A solver -/

/-- **The corrected algorithm of [Berard2016Formal] explores every ring of `n ≥ 10` nodes,
`3 ∤ n`, perpetually and without collisions, in full ASYNC.** -/
theorem corrected_solves (d : Multiplicity) (w : ObliviousRingInstance)
    (hn : 10 ≤ w.n) (hdiv : ¬ 3 ∣ w.n) :
    (asyncModel d).Solves Variants.ObliviousExploration.CorrectedThree.program w :=
  Variants.ObliviousExploration.CorrectedThree.correctedThree_sourceTask hn hdiv d

/-! ## The rows -/

theorem corrected_claimOn (d : Multiplicity) :
    ClaimOn (asyncModel d)
      (fun w => 10 ≤ (asyncModel d).size w ∧ ¬ 3 ∣ (asyncModel d).size w)
      (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite := by
  refine ⟨Variants.ObliviousExploration.CorrectedThree.program, fun _ => ?_, trivial, trivial,
    trivial, ⟨(⟨10, by norm_num⟩ : ObliviousRingInstance), ?_, ?_⟩, ?_⟩
  · show Variants.ObliviousExploration.CorrectedThree.program.robots ≤ 3
    decide
  · show 0 < 3 ∧ 3 < 10
    decide
  · show 10 ≤ 10 ∧ ¬ 3 ∣ 10
    decide
  · rintro w - ⟨h10, h3⟩
    exact corrected_solves d w h10 h3

/-- **Row [Berard2016Formal] in full ASYNC — PROVED**, for every multiplicity detection. -/
theorem berard_async (d : Multiplicity) :
    Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1
      (asyncModel d) (asyncModel_assumptions d) :=
  ClaimOn.claimTOn_of_admitted (fun _ _ _ => rfl) (fun _ _ _ => rfl) (corrected_claimOn d)

/-- **Row [Blin2010Exclusive] in full ASYNC — PROVED** as the existence statement the row makes;
the witness is the corrected program, since the original one collides in ASYNC. -/
theorem blin_async (d : Multiplicity) :
    Claims.oblivious_exploration.obligation_Blin2010Exclusive_ring_exclusive_perpetual_0
      (asyncModel d) (asyncModel_assumptions d) :=
  ClaimOn.claimTOn_of_admitted (fun _ _ _ => rfl) (fun _ _ _ => rfl) (corrected_claimOn d)

/-! ## A program that fails -/

/-- The program of `k` robots that never move. -/
def idleProgram (k : ℕ) : ObliviousRingProgram where
  robots := k
  initPos := fun _ _ _ => 0
  compute := fun _ _ => .stay

/-- What stays true in every run of the program that never moves: nobody has left its node, and
every held action is `stay`, computed from a view with the robot on that node. -/
def Frozen {n k : ℕ} {d : Multiplicity} (pos : Fin k → ZMod n)
    (s : RingAsyncBatches.State n k d Unit) : Prop :=
  ∀ i, (s.core.conf i).1.1 = pos i ∧ (∀ a, s.core.act i = some a → a = RingStep.stay) ∧
    ∀ cf, s.core.seen i = some cf → (cf i).1 = pos i

theorem frozen_step {n k : ℕ} {d : Multiplicity} (pos : Fin k → ZMod n)
    (active : Set (Fin k)) (frames : Fin k → Bool) (s : RingAsyncBatches.State n k d Unit)
    (h : Frozen pos s) :
    Frozen pos (RingAsyncBatches.step
      ((idleProgram k).toAlgorithm n d) active frames s) := by
  classical
  intro i
  obtain ⟨hc, ha, hs⟩ := h i
  by_cases hi : i ∈ active
  · cases hp : s.phase i with
    | look =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
          RingAsyncBatches.Phase.event, Async.AState.run] using hc
      · simpa [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
          RingAsyncBatches.Phase.event, Async.AState.run] using ha
      · intro cf hcf
        simp [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
          RingAsyncBatches.Phase.event, Async.AState.run] at hcf
        rw [← hcf]
        exact hc
    | compute =>
      cases hq : s.core.snap i with
      | none =>
        simpa [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
          RingAsyncBatches.Phase.event, Async.AState.run, hq] using ⟨hc, ha, hs⟩
      | some v =>
        refine ⟨?_, ?_, ?_⟩
        · simpa [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
            RingAsyncBatches.Phase.event, Async.AState.run, hq, Function.update] using hc
        · intro a haa
          simp [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
            RingAsyncBatches.Phase.event, Async.AState.run, hq] at haa
          rw [← haa]
          rfl
        · simpa [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
            RingAsyncBatches.Phase.event, Async.AState.run, hq] using hs
    | move =>
      cases hq : s.core.act i with
      | none =>
        simpa [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
          RingAsyncBatches.Phase.event, Async.AState.run, hq] using ⟨hc, hs⟩
      | some a =>
        cases hr : s.core.seen i with
        | none =>
          simpa [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
            RingAsyncBatches.Phase.event, Async.AState.run, hq, hr] using ⟨hc, ha a hq⟩
        | some cf =>
          have hst := ha a hq
          subst hst
          have hcf := hs cf hr
          simp [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
            RingAsyncBatches.Phase.event, Async.AState.run, hq, hr, obliviousRingSystem,
            Function.update]
          refine ⟨hcf, fun cf' h' => ?_⟩
          cases h'
          exact hcf
  · simpa [RingAsyncBatches.step, hi] using ⟨hc, ha, hs⟩

/-- **A three-robot program that fails**: the program that never moves is admitted on the ring of
ten nodes, a ring of the rows' class, and does not solve it. -/
theorem idle_fails (d : Multiplicity) :
    (asyncModel d).admits (idleProgram 3)
        (⟨10, by norm_num⟩ : ObliviousRingInstance) ∧
      ¬ (asyncModel d).Solves (idleProgram 3)
        (⟨10, by norm_num⟩ : ObliviousRingInstance) := by
  refine ⟨show 0 < 3 ∧ 3 < 10 by decide, fun h => ?_⟩
  let pos : Fin 3 → ZMod 10 := fun i => (i.val : ZMod 10)
  have hinj : Function.Injective pos := by
    show Function.Injective (fun i : Fin 3 => ((i.val : ℕ) : ZMod 10))
    decide
  let alg := (idleProgram 3).toAlgorithm 10 d
  let cfg := initialConfiguration (obliviousRingSystem 10 3 d) alg pos
  have hg := h pos hinj (fun _ => Set.univ) (fun _ _ => true)
    (RingAsyncBatches.fair_of_active alg cfg _ _ (fun i t => ⟨t, le_rfl, Set.mem_univ i⟩))
  have hfr : ∀ t, Frozen pos
      (RingAsyncBatches.trace alg cfg (fun _ => Set.univ) (fun _ _ => true) t) := by
    intro t
    induction t with
    | zero =>
      intro i
      refine ⟨rfl, fun a ha => ?_, fun cf hcf => ?_⟩
      · cases ha
      · cases hcf
    | succ t ih => exact frozen_step pos _ _ _ ih
  obtain ⟨u, -, hu⟩ := hg.1 (0 : Fin 3) (1 : ZMod 10) 0
  have h0 := (hfr u 0).1
  have h1 : pos 0 = 1 := h0.symm.trans hu
  exact absurd h1 (by show ¬ (((0 : Fin 3).val : ℕ) : ZMod 10) = 1; decide)

end MobilityMatters.Survey.ObliviousExploration.RingThreeAsync

#print axioms MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.berard_async
#print axioms MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.blin_async
#print axioms MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.idle_fails
