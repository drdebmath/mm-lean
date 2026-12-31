module

public import MobilityMatters.Survey.UniformDeploymentGraphs.MovesLower
public import MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy.Rows

@[expose] public section

/-!
# `Ω(kn)` moves in the event model of [Shibata2018Uniform] (12 Nov 2026)

The moves lower bound of `MovesLower.lean` (the arc start; `spread_lower_general`), carried to
the **event model** `UniformDeploymentAsync` (FIFO links, one atomic action at a time), the model
of the variant `static-ring` since defect queue item 35:

* in the event model the ring is unidirectional, so an agent's position is its home plus the
  number of its **departures** (`pos_runA`), and the departures of all agents are the model's
  moves (`sum_departures`);
* under the round-robin schedule (fair, `rrSched_fair`) a solving algorithm reaches a deployed
  configuration, and the counting lemma `spread_lower_general` gives
  `k (n - k)² ≤ 16 n · moves + 40 n²` (`arc_moveBound_lower_event`);
* hence `Ω(kn)` moves for every team `80 r² ≤ k ≤ (1 - 1/r) n` (`everyTeam_event`), and
  row 7 of `verify/survey/uniform-deployment-graphs.md` over `model_static_ring_fifo`
  (`obligation_optimal_moves_static_ring_fifo`, with row 2 over the same model).
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.MovesLowerFifo

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeploymentAsync
open MobilityMatters.Assemble.UniformDeployment (UInstance InstanceOk UDAxes UDGoal Deployed)
open MobilityMatters.Survey.UniformDeploymentGraphs.MovesLower
  (arcInstance arcInstance_ok spread_lower_general deployed_almost_form ratioClass)

open scoped BigOperators

/-! ## The round-robin schedule -/

/-- The round-robin schedule of `k` agents. -/
def rrSched (k : ℕ) (hk : 0 < k) : ASchedule k := fun t => ⟨t % k, Nat.mod_lt _ hk⟩

theorem rrSched_fair (k : ℕ) (hk : 0 < k) : Fair (rrSched k hk) := by
  intro i t
  refine ⟨t * k + i.val, ?_, Fin.ext ?_⟩
  · have := Nat.le_mul_of_pos_right t hk; omega
  · show (t * k + i.val) % k = i.val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-! ## Positions and departures -/

open Classical in
/-- One event moves the scheduled agent one node forward exactly when it departs, and no other
agent. -/
theorem node_event (alg : AAlgorithm) {n k : ℕ} (home : Fin k → ZMod n)
    (c : Cfg alg n k) (j i : Fin k) :
    ((event alg home c j).loc i).node = (c.loc i).node +
      (if i = j ∧ Served c j ∧ ∃ p, (event alg home c j).loc j = .toward p then 1 else 0) := by
  by_cases hij : i = j
  · subst hij
    unfold event
    cases hc : c.loc i with
    | stays p =>
      simp only [hc]
      by_cases hh : alg.halted n k (c.st i) = true
      · simp [hh, hc, Where.node]
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]
        have hs : Served c i := by unfold Served; rw [hc]; trivial
        by_cases hg : goesAt alg home c i p = true
        · simp [actAt, hg, Where.node, hs]
        · simp [actAt, hg, Where.node]
    | toward p =>
      simp only [hc]
      by_cases hd : (c.queue p).head? = some i
      · have hs : Served c i := by unfold Served; rw [hc]; exact hd
        simp only [hd, ↓reduceIte]
        by_cases hg : goesAt alg home (arrive c i p) i p = true
        · simp [actAt, hg, Where.node, hs]
        · simp [actAt, hg, Where.node]
      · have hns : ¬ Served c i := by unfold Served; rw [hc]; exact hd
        simp [hd, hc, Where.node, hns]
  · have hloc : (event alg home c j).loc i = c.loc i := by
      unfold event
      cases c.loc j with
      | stays p =>
        simp only
        split_ifs
        · rfl
        · simp [actAt, Function.update_of_ne hij]
      | toward p =>
        simp only
        split_ifs
        · simp [actAt, arrive, Function.update_of_ne hij]
        · rfl
    rw [hloc]; simp [hij]

/-- The departures of agent `i` before event `t`. -/
noncomputable def departures (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k)
    (i : Fin w.k) (t : ℕ) : ℕ := by
  classical
  exact ∑ s ∈ Finset.range t, if Departs alg w sch s ∧ sch s = i then 1 else 0

/-- **The position is the home plus the departures** (the ring is unidirectional). -/
theorem pos_runA (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) (i : Fin w.k) :
    ∀ t, (runA alg w sch t).pos i = w.start i + (departures alg w sch i t : ZMod w.n)
  | 0 => by simp [runA, initA, AConf.pos, Where.node, departures]
  | t + 1 => by
    classical
    have ih := pos_runA alg w sch i t
    have hstep := node_event alg w.start (runA alg w sch t) (sch t) i
    show ((event alg w.start (runA alg w sch t) (sch t)).loc i).node = _
    rw [hstep]
    change (runA alg w sch t).pos i + _ = _
    rw [ih]
    unfold departures
    rw [Finset.sum_range_succ]
    have hiff : (i = sch t ∧ Served (runA alg w sch t) (sch t) ∧
        ∃ p, (event alg w.start (runA alg w sch t) (sch t)).loc (sch t) = .toward p) ↔
        (Departs alg w sch t ∧ sch t = i) := by
      unfold Departs
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h3⟩, h1.symm⟩
      · rintro ⟨⟨h2, h3⟩, h1⟩; exact ⟨h1.symm, h2, h3⟩
    by_cases h : Departs alg w sch t ∧ sch t = i
    · rw [if_pos (hiff.2 h), if_pos h]; push_cast; ring
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]; push_cast; ring

/-- **The departures of all agents are the moves.** -/
theorem sum_departures (alg : AAlgorithm) (w : UInstance) (sch : ASchedule w.k) (t : ℕ) :
    ∑ i, departures alg w sch i t = aMovesBy alg w sch t := by
  classical
  unfold departures aMovesBy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hd : Departs alg w sch s
  · simp [hd]
  · simp [hd]

/-! ## The bound -/

/-- **`Ω(kn)` moves in the event model, every team**: an algorithm that solves the arc start of
`k` agents on a ring of `n` nodes, with a move bound `m`, has `k (n - k)² ≤ 16 n m + 40 n²`. -/
theorem arc_moveBound_lower_event (ax : UDAxes) (alg : AAlgorithm) {n k : ℕ}
    (hsol : ASolves ax alg (arcInstance n k)) {m : ℕ}
    (hm : AMoveBound alg (arcInstance n k) m) : k * (n - k) ^ 2 ≤ 16 * n * m + 40 * n ^ 2 := by
  classical
  have hn3 : 3 ≤ n := hsol.1.1
  have hk1 : 1 ≤ k := hsol.1.2.1
  have hkn : k ≤ n := hsol.1.2.2.1
  have : NeZero n := ⟨by omega⟩
  set sch := rrSched k (by omega)
  obtain ⟨t, hdone⟩ := hsol.2 sch (rrSched_fair k _)
  obtain ⟨i₀, U, hU, hin, hinj⟩ := deployed_almost_form (show 1 ≤ k from hk1) hdone.2.1
  let z : Fin k → ℤ := fun i => (departures alg (arcInstance n k) sch i t : ℤ)
  have hp : ∀ i, (runA alg (arcInstance n k) sch t).pos i =
      ((i.val : ℕ) : ZMod n) + (z i : ZMod n) := by
    intro i
    rw [pos_runA]
    simp [z]
  have h := spread_lower_general (show 1 ≤ k from hk1) (show k ≤ n from hkn) _ z hp i₀ U hU hin
    hinj
  have hsum : ∑ i, (z i).natAbs ≤ m := by
    have : ∑ i, (z i).natAbs = aMovesBy alg (arcInstance n k) sch t := by
      rw [← sum_departures]; simp [z]
    rw [this]; exact hm sch (rrSched_fair k _) t
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _)

/-- The ratio form: when `n ≤ r (n - k)`, `k n ≤ 16 r² m + 40 r² n`. -/
theorem arc_moveBound_lower_event_ratio (ax : UDAxes) (alg : AAlgorithm) {n k : ℕ} (r : ℕ)
    (hr : n ≤ r * (n - k)) (hsol : ASolves ax alg (arcInstance n k)) {m : ℕ}
    (hm : AMoveBound alg (arcInstance n k) m) : k * n ≤ 16 * r ^ 2 * m + 40 * r ^ 2 * n := by
  have hn3 : 3 ≤ n := hsol.1.1
  have hn : 0 < n := by omega
  have h := arc_moveBound_lower_event ax alg hsol hm
  have h2 : n ^ 2 ≤ r ^ 2 * (n - k) ^ 2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left hr 2
  have h4 : n * (k * n) ≤ n * (16 * r ^ 2 * m + 40 * r ^ 2 * n) := by
    calc n * (k * n) = k * n ^ 2 := by ring
      _ ≤ k * (r ^ 2 * (n - k) ^ 2) := Nat.mul_le_mul_left _ h2
      _ = r ^ 2 * (k * (n - k) ^ 2) := by ring
      _ ≤ r ^ 2 * (16 * n * m + 40 * n ^ 2) := Nat.mul_le_mul_left _ h
      _ = n * (16 * r ^ 2 * m + 40 * r ^ 2 * n) := by ring
  exact Nat.le_of_mul_le_mul_left h4 hn

/-- **`Ω(kn)` moves for every team `80 r² ≤ k ≤ (1 - 1/r) n`**, on the event model read on its
moves. -/
theorem everyTeam_event (ax : UDAxes) (g : UDGoal) (r : ℕ) :
    NeedsOmegaTimeEveryTeam (assemble ax g).onMoves
      (fun w => (assemble ax g).team w * (assemble ax g).size w) (ratioClass r) := by
  classical
  intro alg hsol
  refine ⟨32 * r ^ 2 + 1, by omega, 80 * r ^ 2, fun n k hK ⟨w, hwn, hwk, hadm, hP⟩ => ?_⟩
  have hok : InstanceOk w := hadm
  have hn3 : 3 ≤ n := hwn ▸ hok.1
  have hk1 : 1 ≤ k := hwk ▸ hok.2.1
  have hkn : k ≤ n := hwn ▸ hwk ▸ hok.2.2.1
  have hr : n ≤ r * (n - k) := by
    have : w.n ≤ r * (w.n - w.k) := hP
    have hwn' : w.n = n := hwn
    have hwk' : w.k = k := hwk
    rwa [hwn', hwk'] at this
  have hadm' : InstanceOk (arcInstance n k) := arcInstance_ok hn3 hk1 hkn
  refine ⟨arcInstance n k, rfl, rfl, hadm', hr, ?_⟩
  have hs : ASolves ax alg (arcInstance n k) := hsol _ hadm' hr
  by_cases hb : ∃ m, AMoveBound alg (arcInstance n k) m
  · right
    have hmv : (assemble ax g).moves alg (arcInstance n k) = aMoves alg (arcInstance n k) := by
      show (if InstanceOk (arcInstance n k) then aMoves alg (arcInstance n k) else 0) = _
      rw [if_pos hadm']
    have hA : aMoves alg (arcInstance n k) = Nat.find hb := by
      unfold aMoves; rw [dif_pos hb]
    have h := arc_moveBound_lower_event_ratio ax alg r hr hs (Nat.find_spec hb)
    rw [← hA] at h
    show k * n ≤ (32 * r ^ 2 + 1) * (assemble ax g).moves alg (arcInstance n k) + _
    rw [hmv]
    have h2 : 80 * r ^ 2 * n ≤ k * n := Nat.mul_le_mul_right _ hK
    have h3 : 32 * r ^ 2 * aMoves alg (arcInstance n k) ≤
        (32 * r ^ 2 + 1) * aMoves alg (arcInstance n k) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · left; exact hb

/-! ## Row 7 over the event model -/

/-- **Row 7: the moves of `static-ring` are `Θ(kn)`**, over the generated event model
`model_static_ring_fifo`: row 2 over the same model (`LogDeploy.row_static_ring_0_moves_fifo`,
`O(kn)` moves) and `Ω(kn)` moves for every team (`everyTeam_event`). -/
theorem obligation_optimal_moves_static_ring_fifo :
    Claims.uniform_deployment_graphs.obligation_optimal_moves_static_ring
      Models.model_static_ring_fifo Models.model_static_ring_fifo_assumptions :=
  ⟨LogDeploy.row_static_ring_0_moves_fifo,
    fun r => everyTeam_event Models.axes_static_ring Models.familyGoal r⟩

/-- Row 5 over the event model as well (the lower half of row 7). -/
theorem obligation_lb_Shibata2018Uniform_static_ring_0_fifo :
    Claims.uniform_deployment_graphs.obligation_lb_Shibata2018Uniform_static_ring_0
      Models.model_static_ring_fifo Models.model_static_ring_fifo_assumptions :=
  fun r => everyTeam_event Models.axes_static_ring Models.familyGoal r

end MobilityMatters.Survey.UniformDeploymentGraphs.MovesLowerFifo

#print axioms MobilityMatters.Survey.UniformDeploymentGraphs.MovesLowerFifo.obligation_optimal_moves_static_ring_fifo
