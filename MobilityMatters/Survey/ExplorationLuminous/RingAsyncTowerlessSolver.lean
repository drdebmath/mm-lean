module

public import MobilityMatters.Survey.ExplorationLuminous.Models.RingObliviousAsyncStop

@[expose] public section

/-!
# `ring-oblivious-async-stop`: the non-vacuity witness of the repaired rows

Since 13 Nov 2026 (defect queue item 34) the start of the model `model_ring_oblivious_async_stop`
is the **adversary's, without towers** (`Start.TowerFree`: the run starts from the instance's
placement `w.start k`, and the model admits an algorithm on an instance only when that placement
is injective), as [Datta2013Local] Definition 2.1 asks ("starting from any towerless
configuration").  The two rows on the number of robots are stated uniformly per ring size:

* `obligation_lb_Datta2013Local_ring_oblivious_async_stop_0`:
  `∀ n, 1 < n → QuestionOn M (fun w => M.size w = n) (Bound.atMost (fun _ => n - 1)) …`;
* `obligation_optimal_agents_ring_oblivious_async_stop`:
  `∀ n, QuestionOn M (fun w => M.size w = n) (Bound.atMost (fun _ => n - 1)) …`.

This file proves that these statements are **not vacuous** in the repaired model: for every ring
size `n ≥ 2`,
* the class of the rings of `n` nodes is **inhabited by the algorithms within the bound**: a team
  of `n - 1` robots is admitted on such a ring (`inhabited_below`);
* the class is **met**: the `n` oblivious robots that never move solve every admitted instance of
  `n` nodes (`stay_solves`, `met_at`, `solver_at`).

**The witness is degenerate, and says nothing about [Datta2013Local]'s Theorem 3.1.**  With
`k = n` robots on pairwise distinct nodes, every node is occupied in round 0, so the robots
that never move have explored the ring and the configuration is constant from round 0.  It shows
only that the class of each row is not empty for a reason of shape (towerless starts exist, and
the goal is reachable on the rings of the class), as the lower-bound rule asks.  The rows
themselves are not proved here: they need the source's Theorem 3.1 (Lemmas 3.1–3.10).

The file imports only the variant's model file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RingAsyncTowerlessSolver

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Common
open MobilityMatters.Graphs

/-- **The program of `k` oblivious robots that never move**: one colour, one state, every robot
stays on its node in every round.  Its own placement (`initPos`) is not read under the start
policy `towerFree`. -/
def stayProgram (k : ℕ) : GraphRobotProgram 1 1 where
  robots := k
  initPos := fun n hn i => ⟨i.val % n, Nat.mod_lt _ (by omega)⟩
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ s _ => (s, ⟨0, by decide⟩, .stay)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ => ⟨rfl, rfl⟩

/-- **The algorithm of `k` oblivious robots that never move**, in the model (one colour and one
state, as the *oblivious* memory requires). -/
def stayAlg (k : ℕ) : model_ring_oblivious_async_stop.Algo :=
  ⟨{ colours := 1, states := 1, program := stayProgram k }, ⟨rfl, rfl⟩⟩

/-- The team of `stayAlg k` is `k`. -/
theorem stayAlg_agents (k : ℕ) : model_ring_oblivious_async_stop.agents (stayAlg k) = k := rfl

/-- **The robots of `stayProgram k` never move**: on every execution, the node of every robot is
its node in round 0. -/
theorem stay_position (k n : ℕ) (hn : 2 ≤ n) (φ : ℕ)
    (e : GraphRobotProgram.Execution (stayProgram k) n hn φ) :
    ∀ t i, (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  intro t
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    rw [e.step_eq t]
    by_cases hi : i ∈ e.sched t
    · rw [Common.step_active_position _ _ _ _ _ hi]
      have hstay := (stayProgram k).staysWhenStopped n (e.conf t i).2
        ((graphSystem n hn φ (Fin 1) (stayProgram k).robots).look (e.adv t)
          (fun j => (e.conf t j).1) i) trivial
      have hcomp : ((stayProgram k).toAlgorithm n hn φ).compute (e.conf t i).2
          ((graphSystem n hn φ (Fin 1) (stayProgram k).robots).look (e.adv t)
            (fun j => (e.conf t j).1) i)
          = (stayProgram k).compute n (e.conf t i).2
            ((graphSystem n hn φ (Fin 1) (stayProgram k).robots).look (e.adv t)
              (fun j => (e.conf t j).1) i) := rfl
      rw [hcomp, hstay.2]
      simp only [graphSystem]
      exact ih i
    · rw [Common.step_inactive _ _ _ _ _ hi]
      exact ih i

/-- **The `n` robots that never move solve every admitted instance of `n` nodes** of the
repaired model: the start is towerless (admitted), so the `n` robots stand on the `n` nodes in
round 0, every node is visited, and the configuration never changes.  A degenerate solver
(`k = n`). -/
theorem stay_solves (n : ℕ) (w : model_ring_oblivious_async_stop.World)
    (hadm : model_ring_oblivious_async_stop.admits (stayAlg n) w)
    (hsize : model_ring_oblivious_async_stop.size w = n) :
    model_ring_oblivious_async_stop.Solves (stayAlg n) w := by
  intro e₀ hconf0 henv hsched
  -- the variant is fault-free, so the run is an ordinary execution (S1)
  let e := e₀.toExecution henv.2.2.1
  have hpos : ∀ t (i : Fin n), (e.conf t i).1.1 = (e.conf 0 i).1.1 :=
    stay_position n w.n w.hn parts_ring_oblivious_async_stop.visibility.range e
  have h0 : ∀ i : Fin n, (e.conf 0 i).1.1 = w.start n i := by
    intro i
    show (e₀.conf 0 i).1.1 = _
    rw [hconf0]
    rfl
  have hinj : Function.Injective (w.start n) := hadm
  have hsurj : Function.Surjective (w.start n) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by have h : w.n = n := hsize; simp [h]⟩).2
  show Survey.ObliviousExploration.TerminatingGoal e.conf
  constructor
  · intro v
    obtain ⟨i, hi⟩ := hsurj v
    refine ⟨0, i, ?_⟩
    show (e.conf 0 i).1.1 = v
    rw [h0 i, hi]
  · refine ⟨0, fun t _ => ?_⟩
    funext i
    have hl : ∀ x y : Fin 1, x = y := fun x y => Subsingleton.elim x y
    refine Prod.ext (Prod.ext ?_ (hl _ _)) (hl _ _)
    exact hpos t i

/-- A towerless placement of `k ≤ n` robots on the `n`-ring: robot `i` on node `i`. -/
def idStart (n : ℕ) (hn : 2 ≤ n) : model_ring_oblivious_async_stop.World :=
  ⟨n, hn, fun _ i => ⟨i.val % n, Nat.mod_lt _ (by omega)⟩⟩

/-- **A solver of the class**: for every ring size `n ≥ 2`, the `n` robots that never move are
admitted on a ring of `n` nodes and solve every admitted instance of `n` nodes. -/
theorem solver_at (n : ℕ) (hn : 2 ≤ n) :
    (∃ w, model_ring_oblivious_async_stop.admits (stayAlg n) w ∧
        model_ring_oblivious_async_stop.size w = n) ∧
      ∀ w, model_ring_oblivious_async_stop.admits (stayAlg n) w →
        model_ring_oblivious_async_stop.size w = n →
        model_ring_oblivious_async_stop.Solves (stayAlg n) w := by
  refine ⟨⟨idStart n hn, ?_, rfl⟩, fun w h hs => stay_solves n w h hs⟩
  intro i j hij
  have hval : i.val % n = j.val % n := congrArg Fin.val hij
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
  exact Fin.ext hval

/-- **The class of the rows is met** (`QuestionOn.Met`), for every ring size `n ≥ 2`. -/
theorem met_at (n : ℕ) (hn : 2 ≤ n) :
    QuestionOn.Met model_ring_oblivious_async_stop
      (fun w => model_ring_oblivious_async_stop.size w = n) := by
  obtain ⟨⟨w, hw, hs⟩, hsol⟩ := solver_at n hn
  exact ⟨stayAlg n, w, hw, hs, hsol w hw hs⟩

/-- **The class of the rows is inhabited by the algorithms within the bound**: for every ring size
`n ≥ 2`, the team of `n - 1` robots (at most `n - 1`, the bound of the rows) is admitted on a ring
of `n` nodes, so the rows do not hold because no algorithm within the bound has an instance. -/
theorem inhabited_below (n : ℕ) (hn : 2 ≤ n) :
    ∃ alg : model_ring_oblivious_async_stop.Algo,
      model_ring_oblivious_async_stop.agents alg ≤ n - 1 ∧
      ∃ w, model_ring_oblivious_async_stop.admits alg w ∧
        model_ring_oblivious_async_stop.size w = n := by
  refine ⟨stayAlg (n - 1), le_rfl, idStart n hn, ?_, rfl⟩
  intro i j hij
  have hval : i.val % n = j.val % n := congrArg Fin.val hij
  have hi : i.val < n := by have h := i.isLt; change i.val < n - 1 at h; omega
  have hj : j.val < n := by have h := j.isLt; change j.val < n - 1 at h; omega
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
  exact Fin.ext hval

end MobilityMatters.Survey.ExplorationLuminous.RingAsyncTowerlessSolver
