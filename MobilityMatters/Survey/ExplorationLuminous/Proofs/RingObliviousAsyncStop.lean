module

public import MobilityMatters.Survey.ExplorationLuminous.Models.RingObliviousAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Goal

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of `exploration-luminous`: RingObliviousAsyncStop

Moved verbatim from `Survey/ExplorationLuminous/Proofs.lean` on 13 Nov 2026 (stage 3 of the
split of the graph-robot engine by assumption, `ownscratch/assumption-split-3/`), in the same
namespace, so every full name is unchanged; `Proofs.lean` imports this file.  This file holds
the rows and the lemmas of the variant `ring-oblivious-async-stop` (its model is composed from the files of its own assumptions; this file does not import the old engine).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Problems
open MobilityMatters.Schedule

/-- **The measure `agents` of the model of the variant "Rings, oblivious, ASYNC,
terminating, φ = 1"** is the team of the algorithm. -/
theorem model_ring_oblivious_async_stop_agents {alg : model_ring_oblivious_async_stop.Algo} :
    model_ring_oblivious_async_stop.agents alg = alg.1.program.robots := rfl

/-- **The size of an instance of the model of the variant "Rings, oblivious, ASYNC,
terminating, φ = 1"** is the number of nodes of the ring. -/
theorem model_ring_oblivious_async_stop_size {w : model_ring_oblivious_async_stop.World} :
    model_ring_oblivious_async_stop.size w = w.n := rfl

/-- **The number of colours of an algorithm of the model of the variant "Rings,
oblivious, ASYNC, terminating, φ = 1"** is the number of colours of its light. -/
theorem model_ring_oblivious_async_stop_colours {alg : model_ring_oblivious_async_stop.Algo} :
    model_ring_oblivious_async_stop.colours alg = alg.1.colours := rfl

/-! ## §2. A node that no robot of the team occupies -/

/-- **A node that no robot of a team of `k` occupies**, when the team is smaller than the
number of nodes. -/
theorem exists_unoccupied_node {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k < Fintype.card V) (pos : Fin k → V) :
    ∃ v : V, ∀ i : Fin k, pos i ≠ v := by
  have hcard : ((Finset.univ : Finset (Fin k)).image pos).card < Fintype.card V := by
    calc ((Finset.univ : Finset (Fin k)).image pos).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
      _ < Fintype.card V := hk
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨v, fun i => ?_⟩
  intro h
  exact hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)

/-! ## §3. The oblivious lemma

An **oblivious** program of the assembler has a single colour and a single state
(`GraphRobotAlgorithm.Admissible`), so the state of a robot never changes; and the *stopped*
predicate of the goal is read on the **state** (`GraphRobotProgram.stopped`).  Such a robot
either stops for good in the first round -- and then it never moves, because
`GraphRobotProgram.staysWhenStopped` says so -- or it never stops at all.

The lemmas below are stated for a program whose **states are all equal** (`hsingle`), which
is the case of an oblivious program, and for the single state `Fin 1` in particular. -/

/-- **The state of a robot of a program whose states are all equal never changes**. -/
theorem singletonState_state {c K : ℕ} (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) (e : GraphRobotProgram.Execution p n hn φ) (hsingle : ∀ x y : Fin K, x = y)
    (t : ℕ) (i : Fin p.robots) :
    (e.conf (t + 1) i).2 = (e.conf t i).2 := by
  rw [e.step_eq t]
  by_cases hi : i ∈ e.sched t
  · rw [Common.step_active _ _ _ _ _ hi]
    exact hsingle _ _
  · rw [Common.step_inactive _ _ _ _ _ hi]

/-- **The state of a robot of a program whose states are all equal is its initial
state**, in every round. -/
theorem singletonState_state₀ {c K : ℕ} (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) (e : GraphRobotProgram.Execution p n hn φ) (hsingle : ∀ x y : Fin K, x = y)
    (t : ℕ) (i : Fin p.robots) : (e.conf t i).2 = (e.conf 0 i).2 := by
  induction t with
  | zero => rfl
  | succ t ih => exact (singletonState_state p n hn φ e hsingle t i).trans ih

/-- **A stopped robot of a program whose states are all equal never moves**: its position
is the one the program prescribed, in every round. -/
theorem singletonState_position {c K : ℕ} (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) (e : GraphRobotProgram.Execution p n hn φ)
    (hconf0 : e.conf 0 = p.initialConfig n hn φ) (hsingle : ∀ x y : Fin K, x = y)
    (hstop : ∀ i, p.stopped (e.conf 0 i).2) :
    ∀ t i, (e.conf t i).1.1 = p.initPos n hn i := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [hconf0]
    rfl
  | succ t ih =>
    intro i
    rw [e.step_eq t]
    have hstate : (e.conf t i).2 = (e.conf 0 i).2 :=
      singletonState_state₀ p n hn φ e hsingle t i
    by_cases hi : i ∈ e.sched t
    · rw [Common.step_active_position _ _ _ _ _ hi]
      have hcomp : (p.toAlgorithm n hn φ).compute (e.conf t i).2
          ((graphSystem n hn φ (Fin c) p.robots).look (e.adv t) (fun j => (e.conf t j).1) i)
          = p.compute n (e.conf t i).2
            ((graphSystem n hn φ (Fin c) p.robots).look (e.adv t) (fun j => (e.conf t j).1) i) := rfl
      rw [hcomp, hstate]
      have hstay := p.staysWhenStopped n (e.conf 0 i).2
        ((graphSystem n hn φ (Fin c) p.robots).look (e.adv t) (fun j => (e.conf t j).1) i)
        (hstop i)
      rw [hstay.2]
      simp only [graphSystem]
      exact ih i
    · rw [Common.step_inactive _ _ _ _ _ hi]
      exact ih i

/-- **The terminating goal of the family fails on every execution of a program whose
states are all equal, when the team is smaller than the ring**: either the robots never
move, and a node of the ring is never visited, or one of them never stops. -/
theorem singletonState_terminating_fails {c K : ℕ} (p : GraphRobotProgram c K) (n : ℕ)
    (hn : 2 ≤ n) (φ : ℕ) (e : GraphRobotProgram.Execution p n hn φ)
    (hconf0 : e.conf 0 = p.initialConfig n hn φ) (hk : p.robots < n)
    (hsingle : ∀ x y : Fin K, x = y) :
    ¬ TerminatingGoal e.conf p.stopped := by
  by_cases hstop : ∀ i, p.stopped (e.conf 0 i).2
  · -- the robots never move: a node of the ring is never visited
    intro hgoal
    obtain ⟨v, hv⟩ := exists_unoccupied_node (V := Fin n) (by simpa using hk) (p.initPos n hn)
    obtain ⟨t, r, ht⟩ := hgoal.1 v
    simp only [nodeOf] at ht
    have hpos := singletonState_position p n hn φ e hconf0 hsingle hstop t r
    rw [hpos] at ht
    exact (hv r) ht
  · -- one of the robots never stops
    intro hgoal
    obtain ⟨j, hj⟩ := not_forall.mp hstop
    obtain ⟨T, hT⟩ := hgoal.2
    have h1 := hT T le_rfl j
    have h3 : stoppedIn p.stopped (e.conf T) j := not_not.mp h1
    have h2 : stoppedIn p.stopped (e.conf T) j = p.stopped (e.conf 0 j).2 := by
      show p.stopped (e.conf T j).2 = _
      rw [singletonState_state₀ p n hn φ e hsingle T j]
    rw [h2] at h3
    exact hj h3

/-! ## §4. The obligations discharged over the generated models -/

/-! ### The three rows of `ring-oblivious-async-stop` (retired 12 Nov 2026)

`model_ring_oblivious_async_stop_not_solves` and the three rows built on it
(`obligation_lb_Datta2013Local_ring_oblivious_async_stop_0`,
`obligation_optimal_agents_ring_oblivious_async_stop`,
`obligation_optimal_colours_ring_oblivious_async_stop`) were proved from the reading of
termination as a *stopped internal state*: a program with one state is either stopped from the
first round (and never moves) or never stopped, so no oblivious team smaller than the ring could
ever meet the goal — for the shape of the model, not for [Datta2013Local]'s reason.  Since defect
queue item 32 the generic engine reads termination on the configuration (every node visited, and
the configuration eventually constant), and the rows need [Datta2013Local]'s argument (Theorem 3.1,
Lemmas 3.1–3.8: the rules an oblivious robot with `φ = 1` may have, under SSYNC), which is not
formalised.  `singletonState_terminating_fails` stays: it is a fact about the old reading. -/

/-- **The program of the two oblivious robots that stand still on the two nodes of the
ring**: the two robots start on the two different nodes of the ring, they never move, and
they are stopped from the first round.

It is the program that shows that the model of the family is **not degenerate**: on the
two-node ring, it meets the terminating goal (`model_ring_oblivious_async_stop_not_degenerate`). -/
def twoNodeObliviousProgram : GraphRobotProgram 1 1 where
  robots := 2
  initPos := fun n hn i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ s _ => (s, ⟨0, by decide⟩, .stay)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ => ⟨rfl, rfl⟩

/-- **The algorithm of the two oblivious robots that stand still on the two nodes of the
ring**. -/
def twoNodeObliviousAlgorithm : GraphRobotAlgorithm where
  colours := 1
  states := 1
  program := twoNodeObliviousProgram

/-- **The model of the variant "Rings, oblivious, ASYNC, terminating, φ = 1" is not
degenerate**: the two-node ring is an instance of it, and the two oblivious robots that
stand still on its two nodes meet the terminating goal there.

This is what makes the three discharges of §4 **not vacuous**: the model has an algorithm
that meets the goal, so the lower bounds of the variant are statements about a
non-degenerate model, and not about a model in which nothing ever works. -/
theorem model_ring_oblivious_async_stop_not_degenerate :
    ∃ alg : model_ring_oblivious_async_stop.Algo, ∃ w : model_ring_oblivious_async_stop.World,
      model_ring_oblivious_async_stop.Solves alg w := by
  let alg : model_ring_oblivious_async_stop.Algo :=
    ⟨twoNodeObliviousAlgorithm, ⟨rfl, rfl⟩⟩
  -- the start is the instance's since 13 Nov 2026 (`towerFree`, defect queue item 34): robot `0`
  -- on node `0`, the others on node `1`, which for the two robots is the program's placement
  let w : model_ring_oblivious_async_stop.World :=
    ⟨2, by decide, fun _ i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩⟩
  refine ⟨alg, w, ?_⟩
  intro e₀ hconf0 henv hsched
  -- the variant is fault-free, so the run is an ordinary execution (S1)
  let e := e₀.toExecution henv.2.2.1
  have hsingle : ∀ x y : Fin 1, x = y := by
    intro x y
    refine Fin.ext_iff.mpr ?_
    have hx := x.isLt
    have hy := y.isLt
    omega
  have hstop : ∀ i : Fin alg.1.program.robots,
      twoNodeObliviousProgram.stopped (e.conf 0 i).2 := by
    intro i
    show True
    trivial
  have hpos : ∀ t (i : Fin alg.1.program.robots), (e.conf t i).1.1
      = twoNodeObliviousProgram.initPos 2 (by decide) i := by
    intro t i
    exact singletonState_position twoNodeObliviousProgram 2 (by decide)
      parts_ring_oblivious_async_stop.visibility.range e hconf0 hsingle hstop t i
  have hstate : ∀ t (i : Fin alg.1.program.robots), (e.conf t i).2 = (e.conf 0 i).2 := by
    intro t i
    exact singletonState_state₀ twoNodeObliviousProgram 2 (by decide)
      parts_ring_oblivious_async_stop.visibility.range e hsingle t i
  show Survey.ObliviousExploration.TerminatingGoal e.conf
  constructor
  · intro v
    have hwn : w.n = 2 := rfl
    have hv : v.val = 0 ∨ v.val = 1 := by
      have h := v.isLt
      omega
    rcases hv with hv | hv
    · refine ⟨0, (⟨0, by decide⟩ : Fin alg.1.program.robots), ?_⟩
      show (e.conf 0 (⟨0, by decide⟩ : Fin alg.1.program.robots)).1.1 = v
      have h1 := hpos 0 (⟨0, by decide⟩ : Fin alg.1.program.robots)
      rw [h1]
      show twoNodeObliviousProgram.initPos 2 (by decide)
        (⟨0, by decide⟩ : Fin alg.1.program.robots) = v
      simp [twoNodeObliviousProgram]; exact Fin.ext_iff.mpr hv.symm
    · refine ⟨0, (⟨1, by decide⟩ : Fin alg.1.program.robots), ?_⟩
      show (e.conf 0 (⟨1, by decide⟩ : Fin alg.1.program.robots)).1.1 = v
      have h1 := hpos 0 (⟨1, by decide⟩ : Fin alg.1.program.robots)
      rw [h1]
      show twoNodeObliviousProgram.initPos 2 (by decide)
        (⟨1, by decide⟩ : Fin alg.1.program.robots) = v
      simp [twoNodeObliviousProgram]; exact Fin.ext_iff.mpr hv.symm
  · refine ⟨0, fun t _ => ?_⟩
    funext i
    have hl : ∀ x y : Fin 1, x = y := fun x y => Subsingleton.elim x y
    refine Prod.ext (Prod.ext ?_ (hl _ _)) (hl _ _)
    rw [hpos t i, hpos 0 i]

end MobilityMatters.Survey.ExplorationLuminous.Proofs
