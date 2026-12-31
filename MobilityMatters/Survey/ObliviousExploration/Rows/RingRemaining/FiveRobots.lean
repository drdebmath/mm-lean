module

public import MobilityMatters.Survey.ObliviousExploration.Models.Ring
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.Termination
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.Coverage

@[expose] public section

/-! Part A of hub task 905: [Lamani2010Ring] five robots, rings of size coprime with 5.

[Lamani2010Ring] (arXiv 0910.0832v1, abstract p.1, main theorem p.11): five oblivious robots explore, with
stop, every ring of `n > 5` nodes with `gcd(n, 5) = 1`.  The row is existential in the program; the proof
uses the library's own five-robot program `FiveRobots.program` (rules P, S, S3, F, A1, A2, T3, D, hub task
905 notes; `FiveRobots/Rules.lean`), not the paper's Block Module.

The glue: a fault-free fair run of `model_ring` gives a sequence of atomic rounds `FiveRobots.Step` of the
positions from the tower-free start; `FiveRobots.eventually_constant` (subtask 1906) makes it constant
from some round `T`; fairness and the orientation lemma `moveOf_eq_self_of` make the configuration at `T`
terminal; `FiveRobots.covers_of_terminal` (subtask 1907) gives every node visited by round `T`.

| Item | Lean | Status |
|---|---|---|
| [Lamani2010Ring] abstract p.1 / thm p.11, five robots, `n > 5`, `gcd(n,5)=1` | `five_robots_explore` | PROVED in `model_ring` (model reading below; subtasks #1906, #1907 and its pieces #1912-#1915 proved) |
| the orientation lemma | `FiveRobots.moveOf_eq_self_of` | PROVED |

Model reading: strong multiplicity and fair atomic rounds as in `Models.model_ring` (declared deviations
from the paper's weak multiplicity and CORDA, see the model's docstring). Axioms of
`five_robots_explore` (hub axiom audit, 29 Nov 2026): only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphRobots

open FiveRobots in
/-- Reading the view in the other orientation is the mirror image. -/
theorem FiveRobots.view_flip (n : ℕ) (c : Fin 5 → ZMod n) (i : Fin 5) (b : Bool) :
    (fun x => view n c i b (-x)) = view n c i (!b) := by
  funext x
  simp only [view, ringSign_not]
  congr 1
  ring

open FiveRobots in
/-- A robot stays exactly when neither of its two readings is enabled. -/
theorem FiveRobots.moveOf_eq_self_iff {n : ℕ} (hn : 3 ≤ n) (c : Fin 5 → ZMod n) (i : Fin 5) (b : Bool) :
    moveOf n c i b = c i ↔
      (enabled (reading n (view n c i b)) = false ∧ enabled (reading n (view n c i (!b))) = false) := by
  have hs : ringSign n b ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    cases b <;> simp [ringSign]
  unfold moveOf rule
  rw [view_flip]
  cases h1 : enabled (reading n (view n c i b)) <;>
    cases h2 : enabled (reading n (view n c i (!b))) <;> simp [hs]

open FiveRobots in
/-- Staying does not depend on the orientation. -/
theorem FiveRobots.moveOf_eq_self_of {n : ℕ} (hn : 3 ≤ n) (c : Fin 5 → ZMod n) (i : Fin 5) {b : Bool}
    (h : moveOf n c i b = c i) (b' : Bool) : moveOf n c i b' = c i := by
  rw [moveOf_eq_self_iff hn] at h ⊢
  cases b <;> cases b' <;> simp_all

/-- **[Lamani2010Ring]** (arXiv v1, abstract p.1): five oblivious robots explore, with stop, every ring of
`n > 5` nodes with `gcd(n, 5) = 1`, in the generated model `model_ring`. -/
theorem five_robots_explore : ∃ p : ObliviousRingProgram, p.robots = 5 ∧
    ∀ w : ObliviousRingInstance, 5 < w.n → Nat.Coprime w.n 5 → Models.model_ring.Solves p w := by
  refine ⟨FiveRobots.program, rfl, fun w hn hc => ?_⟩
  intro pos hp e hi henv hs
  have hnf : MobilityMatters.Common.NoFaults e := henv.2.2.1
  have hfair : e.sched.Fair := hs.1
  let c : ℕ → Fin 5 → ZMod w.n := fun t i => (e.conf t i).1.1
  have hact : ∀ t i, i ∈ e.sched t → c (t + 1) i = FiveRobots.moveOf w.n (c t) i (e.adv t i) := by
    intro t i hit
    have h := hnf t i
    simp only [MobilityMatters.Common.RelaxedExecution.FollowsStep] at h
    show (e.conf (t + 1) i).1.1 = _
    rw [h, MobilityMatters.Common.step_active_position _ _ _ _ _ hit]
    rfl
  have hstep : ∀ t, FiveRobots.Step w.n (c t) (c (t + 1)) := by
    intro t i
    by_cases hit : i ∈ e.sched t
    · exact Or.inr ⟨e.adv t i, hact t i hit⟩
    · left
      have h := hnf t i
      simp only [MobilityMatters.Common.RelaxedExecution.FollowsStep] at h
      show (e.conf (t + 1) i).1.1 = (e.conf t i).1.1
      rw [h]
      simp only [MobilityMatters.Common.step]
      split_ifs with h'
      · exact (hit h').elim
      · rfl
  have h0 : c 0 = pos := by
    funext i
    show (e.conf 0 i).1.1 = pos i
    rw [hi]
    rfl
  have hinj : Function.Injective (c 0) := by rw [h0]; exact hp
  obtain ⟨T, hT⟩ := FiveRobots.eventually_constant hn hc c hinj hstep
  have hterm : FiveRobots.Terminal w.n (c T) := by
    intro i b
    by_contra hne
    obtain ⟨t', ht', hit'⟩ := hfair i T
    have h1 := hact t' i hit'
    rw [hT t' ht', hT (t' + 1) (by omega)] at h1
    exact hne (FiveRobots.moveOf_eq_self_of w.hn (c T) i h1.symm b)
  have hcov := FiveRobots.covers_of_terminal hn hc c hinj hstep T hterm
  refine ⟨fun y => ?_, T, fun t ht => ?_⟩
  · obtain ⟨t, -, i, hti⟩ := hcov y
    exact ⟨t, i, hti⟩
  · funext i
    exact Prod.ext (Prod.ext (congrFun (hT t ht) i) rfl) rfl

end MobilityMatters.Survey.ObliviousExploration.RingRemaining
