module

public import MobilityMatters.Survey.ExplorationLuminous.PaperRing
public import MobilityMatters.Papers.Ooshita2022RingAsync
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingAsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingAsyncPerpetual

@[expose] public section

/-!
# The rows of the variant "Rings, ASYNC, perpetual, φ = 1" of `exploration-luminous`, over the generated model

Since 5 Nov 2026 the generated model `model_ring_async_perpetual` is assembled on the paper's
model with its **ASYNC** executions (`Assemble/LuminousRingAsync.lean`,
`Papers/Ooshita2022RingAsync.lean`): every ring `C_n` with `n ≥ 3`; robots whose only memory is
their light, which do not know `n`, see the paper's view and have no chirality; a designated
start; Look, end of Compute and Move are separate events and a robot may move on an outdated
snapshot; every robot Looks infinitely often.

| obligation | theorem |
|---|---|
| `Ooshita2022Ring_ring_async_perpetual_0`: 3 robots, 2 colours | `result_async_perpetual` (Algorithm 3, Theorem 13, ASYNC; `n = 3` by `theorem13_async_three`) |
| `lb_Ooshita2022Ring_ring_async_perpetual_0`: at least 3 robots (uniform) | `lb_async_perpetual` (one robot: the bounce; two robots: Theorem 12; both on `C_6`, SSYNC executions are ASYNC ones) |
| `optimal_agents_ring_async_perpetual`: three | `optimal_agents_async_perpetual` |

Non-vacuity of the lower bound: `lb_async_perpetual_met` (Algorithm 3 meets the goal on every
admitted ring, under ASYNC).

The lower bound needs one failing ring per algorithm (the uniform `QuestionOn`), and `C_6` is
admitted, so the restriction `n ≥ 6` of Theorem 12 is no obstacle.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedRingAsync

open MobilityMatters.Formalization
open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Assemble.LuminousRingAsync
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.PaperRing

/-! ## Renaming the colours of an ASYNC execution -/

section Transport

variable {Col Col' : Type} {G : Type} [CommRing G] [DecidableEq G] {k : ℕ}

/-- An ASYNC execution of the renamed algorithm, with its colours renamed back, is an ASYNC
execution of the original algorithm (same positions). -/
def mapAsync (e : Col ≃ Col') {A : Algo Col} {c₀ : Config G Col k}
    (x : AsyncExecution (mapAlgo e A) (mapConf e c₀)) : AsyncExecution A c₀ where
  conf := fun t => mapConf e.symm (x.conf t)
  stage := x.stage
  plan := fun t i => ((x.plan t i).1, e.symm (x.plan t i).2)
  phases := x.phases
  dir := x.dir
  start := by rw [x.start, mapConf_symm]
  stage_start := x.stage_start
  phases_le := x.phases_le
  step_plan := by
    intro t i
    have h := newPos_map e.symm (mapAlgo e A) (x.conf t) i (x.dir t i)
    rw [mapAlgo_symm] at h
    rw [x.step_plan]
    unfold asyncPlan
    split_ifs
    · exact h.symm
    · rfl
  step_conf := by
    intro t i
    show mapConf e.symm (x.conf (t + 1)) i = _
    simp only [mapConf]
    rw [x.step_conf]
    unfold asyncConf
    split_ifs <;> rfl
  step_stage := x.step_stage
  dir_range := x.dir_range
  nonempty := x.nonempty
  fair := x.fair

/-- Renaming the colours preserves "solves perpetual exploration" under ASYNC. -/
theorem solvesASYNC_perpetual_map (e : Col ≃ Col') {A : Algo Col} {c₀ : Config G Col k}
    (h : SolvesASYNC A c₀ ExploresPerpetuallyA) :
    SolvesASYNC (mapAlgo e A) (mapConf e c₀) ExploresPerpetuallyA := by
  intro x y t
  obtain ⟨t', ht', i, hi⟩ := h (mapAsync e x) y t
  exact ⟨t', ht', i, hi⟩

end Transport

/-! ## Algorithm 3 under ASYNC; the lower halves -/

/-- **Algorithm 3 explores every ring `C_n`, `n ≥ 3`, perpetually under ASYNC** (Theorem 13
of [Ooshita2022Ring], from `WWG`). -/
theorem algorithm3Ring_solves_async {n : ℕ} (hn : 3 ≤ n) : SolvesPerpAsync algorithm3Ring n := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    exact solvesASYNC_perpetual_map colourEquiv theorem13_async_three
  · exact solvesASYNC_perpetual_map colourEquiv (theorem13_async h 0)

/-- Fewer than three robots do not explore the ring of six nodes perpetually under ASYNC: one
robot bounces between two nodes (an FSYNC execution), two robots are confined by the scheduler
of Theorem 12 (an SSYNC execution); both are ASYNC executions. -/
theorem fewer_than_three_fail_async (alg : RingAlgo) (hk : alg.robots < 3) :
    ¬ SolvesPerpAsync alg 6 := by
  intro hs
  have hpos := alg.robots_pos
  have hcases : alg.robots = 1 ∨ alg.robots = 2 := by omega
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hcases
  have hss : SolvesSSYNC A (st 6) ExploresPerpetually := solvesSSYNC_of_solvesASYNC hs
  rcases hcases with rfl | rfl
  · obtain ⟨e, -, y, hy⟩ := one_robot_misses (n := 6) le_rfl A hA (st 6)
    exact not_perpetual_of_unvisited hy (hss e)
  · exact theorem12_unsolvable (n := 6) le_rfl hA.respectsSymmetry (st 6) hss

/-- The ring of six nodes, as an instance. -/
def ring6 : {n : ℕ // 3 ≤ n} := ⟨6, by norm_num⟩

/-! ## The obligations -/

/-- **[Ooshita2022Ring], Algorithm 3 (Theorem 13): three robots and two colours explore every
ring perpetually under ASYNC — PROVED over the generated model.** -/
theorem result_async_perpetual :
    Claims.exploration_luminous.obligation_Ooshita2022Ring_ring_async_perpetual_0
      model_ring_async_perpetual model_ring_async_perpetual_assumptions :=
  ⟨algorithm3Ring, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨ring6, trivial⟩,
    fun w _ => algorithm3Ring_solves_async w.2⟩

/-- **At least three robots for perpetual exploration under ASYNC (uniform) — PROVED over the
generated model**: an algorithm with at most two robots fails on the ring of six nodes. -/
theorem lb_async_perpetual :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_async_perpetual_0
      model_ring_async_perpetual model_ring_async_perpetual_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : (alg : RingAlgo).robots ≤ 2 := ha ring6
  exact fewer_than_three_fail_async alg (by omega) (hall ring6 trivial trivial)

/-- **The lower bound is not vacuous**: the class of the `QuestionOn` (every ring) is met,
Algorithm 3 meets the ASYNC goal on the ring of six nodes (and on every admitted ring). -/
theorem lb_async_perpetual_met :
    QuestionOn.Met model_ring_async_perpetual (fun _ => True) :=
  ⟨algorithm3Ring, ring6, trivial, trivial, algorithm3Ring_solves_async ring6.2⟩

/-- **The agent complexity of perpetual exploration under ASYNC is three — PROVED over the
generated model.** -/
theorem optimal_agents_async_perpetual :
    Claims.exploration_luminous.obligation_optimal_agents_ring_async_perpetual
      model_ring_async_perpetual model_ring_async_perpetual_assumptions := by
  refine ⟨⟨algorithm3Ring, le_rfl, ⟨ring6, trivial⟩, fun w _ => algorithm3Ring_solves_async w.2⟩,
    fun alg hall => ?_⟩
  by_contra hlt
  push Not at hlt
  exact fewer_than_three_fail_async alg hlt (hall ring6 trivial)

#print axioms result_async_perpetual
#print axioms lb_async_perpetual
#print axioms lb_async_perpetual_met
#print axioms optimal_agents_async_perpetual

end MobilityMatters.Survey.ExplorationLuminous.GeneratedRingAsync
