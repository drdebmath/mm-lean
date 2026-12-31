module

public import MobilityMatters.Survey.UniformDeploymentGraphs.MoveCertificate
public import MobilityMatters.Survey.UniformDeploymentGraphs.Solver

@[expose] public section

/-!
# The move rows of uniform deployment, on the move measure (6 Nov 2026)

The model of `Assemble/UniformDeployment.lean` has a **move measure** of its own (`moves`:
the least bound on the edge traversals of all agents over the admissible runs), separate
from the rounds (`time`).  The generator states the survey's move rows on `Model.onMoves`.
This file proves the two move upper bounds the library's algorithms meet:

* `dynN` (Theorem 4 of [Shibata2022Almost], agents that know `n` only): at most
  `11 k n + 11` traversals in every run (`MoveCertificate.dynN_moves_bound`), so `O(kn)`;
* `solver` (static rings, every fair schedule): every agent's position is its solo trajectory
  after as many activations as it has had (`Solver.run_eq_solo`), which is still after
  `2n + 1` activations (`Solver.solo_final`), so an agent traverses at most `2n + 1` edges and
  the team at most `k (2n + 1)`, `O(kn)`.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.MovesRows

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs

open scoped BigOperators

/-! ## A position that follows an activation counter -/

/-- **Changes of a trajectory read through a counter**: if the position at time `t` is
`f (c t)`, the counter starts at `0` and grows by at most one per step, and `f` is still from
`M` on, then the position changes at most `min (c t) M` times before `t`. -/
theorem changes_le {α : Type*} [DecidableEq α] (f : ℕ → α) (M : ℕ) (hf : ∀ m, M ≤ m → f (m + 1) = f m)
    (c : ℕ → ℕ) (hc0 : c 0 = 0) (hc : ∀ t, c (t + 1) = c t ∨ c (t + 1) = c t + 1) :
    ∀ t, (∑ s ∈ Finset.range t, if f (c (s + 1)) = f (c s) then 0 else 1) ≤ min (c t) M
  | 0 => by simp [hc0]
  | t + 1 => by
    rw [Finset.sum_range_succ]
    have ih := changes_le f M hf c hc0 hc t
    rcases hc t with h | h
    · rw [h]; simpa using ih
    · rw [h]
      by_cases hM : M ≤ c t
      · simp only [hf _ hM, ite_true, add_zero]
        have : min (c t) M ≤ min (c t + 1) M := min_le_min_right _ (Nat.le_succ _)
        omega
      · have : min (c t) M = c t := min_eq_left (by omega)
        have : min (c t + 1) M = c t + 1 := min_eq_left (by omega)
        have hle : (if f (c t + 1) = f (c t) then 0 else 1) ≤ 1 := by split_ifs <;> omega
        omega

/-- The number of activations grows by at most one per step. -/
theorem cnt_step {k : ℕ} (sch : USchedule k) (i : Fin k) (t : ℕ) :
    Solver.cnt sch i (t + 1) = Solver.cnt sch i t ∨
      Solver.cnt sch i (t + 1) = Solver.cnt sch i t + 1 := by
  rw [Solver.cnt_succ]; split_ifs <;> simp

/-! ## `solver`: at most `k (2n + 1)` traversals -/

/-- **Every run of `solver` on a static ring makes at most `k (2n + 1)` traversals.** -/
theorem solver_moveBound (ax : UDAxes) (hst : ax.dynamics = .static) (w : UInstance)
    (hw : InstanceOk w) : MoveBound ax Solver.solver w (w.k * (2 * w.n + 1)) := by
  intro sch adv _ hadv t
  obtain ⟨hn3, -, -, hinj⟩ := hw
  haveI : NeZero w.n := ⟨by omega⟩
  set H := Finset.univ.image w.start with hH
  have hHk : H.card ≤ w.k := by
    rw [hH, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hagent : ∀ i : Fin w.k,
      (∑ s ∈ Finset.range t,
        if (run Solver.solver ax.direction w sch adv (s + 1)).pos i =
          (run Solver.solver ax.direction w sch adv s).pos i then 0 else 1) ≤ 2 * w.n + 1 := by
    intro i
    let f : ℕ → ZMod w.n := fun m => (Solver.solo ax.direction w.n w.k H (w.start i) m).1
    have hf : ∀ m, 2 * w.n + 1 ≤ m → f (m + 1) = f m := by
      intro m hm
      simp only [f]
      rw [(Solver.solo_final ax.direction (w.start i) hHk (m + 1) (by omega)).1,
        (Solver.solo_final ax.direction (w.start i) hHk m hm).1]
    have hpos : ∀ s, (run Solver.solver ax.direction w sch adv s).pos i =
        f (Solver.cnt sch i s) := fun s => (Solver.run_eq_solo ax hst w sch adv hadv i s).1
    have h := changes_le f (2 * w.n + 1) hf (Solver.cnt sch i) (by simp [Solver.cnt])
      (cnt_step sch i) t
    simp only [hpos]
    exact h.trans (min_le_right _ _)
  unfold movesBy
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _i : Fin w.k, (2 * w.n + 1) := Finset.sum_le_sum fun i _ => hagent i
    _ = w.k * (2 * w.n + 1) := by simp

/-- **The moves of `solver` on a static ring are `O(kn)`**, on the generated model read on
its moves: memory `O(k log n)`, at most `k (2n + 1)` traversals. -/
theorem static_moves_claimT (ax : UDAxes) (hst : ax.dynamics = .static) (g : UDGoal) :
    ClaimT (assemble ax g).onMoves .finite .finite (.bigO fun w => w.k * Nat.log2 w.n)
      (.bigO fun w => w.k * w.n) := by
  classical
  refine ⟨Solver.solver, 0, ⟨Solver.lbInstance 0, Solver.lbInstance_ok 0, trivial⟩, trivial,
    ⟨3, fun w hw => ?_⟩, ⟨⟨3, fun w hw => ?_⟩, fun w hw =>
      ⟨_, solver_moveBound ax hst w hw.1⟩⟩, fun w hw => Solver.solver_solves ax hst w hw.1⟩
  · show (if InstanceOk w then Nat.clog 2 (Solver.solver.states w.n w.k) else 0) ≤ _
    have hw' : InstanceOk w := hw.1
    simp only [hw', ↓reduceIte]
    exact Solver.solver_bits_le _ _ hw'.1 hw'.2.1
  · show (if InstanceOk w then instanceMoves ax Solver.solver w else 0) ≤ _
    have hw' : InstanceOk w := hw.1
    simp only [hw', ↓reduceIte]
    refine (instanceMoves_le ax _ w (solver_moveBound ax hst w hw')).trans ?_
    have := hw'.1
    nlinarith

/-! ## `dynN`: at most `11 k n + 11` traversals -/

/-- The traversal count of the certificate is the model's. -/
theorem movesBy_dynN (w : UInstance) (sch : USchedule w.k)
    (adv : UAdversary DynamicSolverN.dynN w.n w.k) (t : ℕ) :
    movesBy DynamicSolverN.dynN .undirected w sch adv t =
      MoveCertificate.routeMovesN w sch adv 0 t := by
  unfold movesBy MoveCertificate.routeMovesN
  simp only [Nat.zero_add]

/-- **Every synchronous run of `dynN` makes at most `11 k n + 11` traversals.** -/
theorem dynN_moveBound (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (w : UInstance) (hw : InstanceOk w) (hk2 : 2 ≤ w.k) :
    MoveBound ax DynamicSolverN.dynN w (11 * w.k * w.n + 11) := by
  intro sch adv hsch _ t
  have hs : ∀ t i, sch t i = true := by
    unfold SchedOk at hsch; rw [hsync] at hsch; exact hsch
  rw [hdir, movesBy_dynN]
  exact MoveCertificate.dynN_moves_bound w sch adv hw hk2 hs t

/-- **Theorem 4 of [Shibata2022Almost], moves**: on synchronous 1-interval connected rings,
agents that know only `n` deploy almost uniformly with `O(k log n)` bits and `O(kn)` moves,
over the model read on its moves. -/
theorem dynN_moves_claimT (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (hgoal : ax.goal = .almost) (g : UDGoal) :
    ClaimT ((assembleK ax .size g).excluding (teamAtLeast 2)).onMoves .finite .finite
      (.bigO fun w => w.k * Nat.log2 w.n) (.bigO fun w => w.k * w.n) := by
  classical
  refine ⟨DynamicSolverN.dynN, 0, ⟨Solver.lbInstance 0, ⟨Solver.lbInstance_ok 0,
    by simp [teamAtLeast]⟩, trivial⟩, trivial, ⟨14, fun (w : UInstance) hw => ?_⟩,
    ⟨⟨11, fun (w : UInstance) hw => ?_⟩, fun (w : UInstance) hw =>
      ⟨_, dynN_moveBound ax hsync hdir w hw.1.1 hw.1.2⟩⟩, fun (w : UInstance) hw =>
      ⟨DynamicSolverN.dynN_solves ax hsync hdir hgoal w hw.1.1 hw.1.2, hw.1.2⟩⟩
  · obtain ⟨⟨hok, hk2⟩, -⟩ := hw
    have hok' : InstanceOk w := hok
    show (if InstanceOk w then Nat.clog 2 (usedStates ax DynamicSolverN.dynN w) else 0) ≤ _
    simp only [hok', ↓reduceIte]
    have := DynamicSolverN.dynN_bits_le ax hsync hdir w hok hk2
    omega
  · obtain ⟨⟨hok, hk2⟩, -⟩ := hw
    have hok' : InstanceOk w := hok
    show (if InstanceOk w then instanceMoves ax DynamicSolverN.dynN w else 0) ≤ _
    simp only [hok', ↓reduceIte]
    refine (instanceMoves_le ax _ w (dynN_moveBound ax hsync hdir w hok hk2)).trans ?_
    nlinarith

end MobilityMatters.Survey.UniformDeploymentGraphs.MovesRows
