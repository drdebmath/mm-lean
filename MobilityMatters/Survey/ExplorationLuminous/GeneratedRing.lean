module

public import MobilityMatters.Survey.ExplorationLuminous.Ring3
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingFsyncPerpetual

@[expose] public section

/-!
# The luminous ring rows of `exploration-luminous`, over the generated models

Since 4 Nov 2026 the generated models of `ring-fsync-perpetual` and `ring-fsync-stop` are
assembled on the paper's model (`Assemble/LuminousRing.lean`, [Ooshita2022Ring]): every ring
`C_n` with `n ≥ 3`; robots whose only memory is their light, which do not know `n`, see the
paper's view and have no chirality; a designated start; FSYNC.  The rows below were proved
before in the paper's model over **sub-families** of rings (`PaperRing.lean`); over the
generated models they hold on every ring.

| obligation | theorem |
|---|---|
| `Ooshita2022Ring_ring_fsync_perpetual_0`: 2 robots, 2 colours | `result_perpetual` (Algorithm 1) |
| `lb_Ooshita2022Ring_ring_fsync_perpetual_0`: at least 2 robots (uniform) | `lb_perpetual` |
| `optimal_agents_ring_fsync_perpetual`: two | `optimal_agents_perpetual` |
| `Ooshita2022Ring_ring_fsync_stop_0`: 3 robots, 2 colours | `result_stop` (Algorithm 2; `n = 3` by `Ring3`) |
| `lb_Ooshita2022Ring_ring_fsync_stop_0`: at least 3 robots (uniform) | `lb_stop` (Theorem 8) |
| `optimal_agents_ring_fsync_stop`: three | `optimal_agents_stop` |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedRing

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.PaperRing

/-- Algorithm 2 explores every ring `C_n`, `n ≥ 3`, and terminates. -/
theorem algorithm2Ring_solves_all {n : ℕ} (hn : 3 ≤ n) : SolvesTerm algorithm2Ring n := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    exact Ring3.algorithm2Ring_solves_three
  · exact algorithm2Ring_solves h

/-- A ring of six nodes, as an instance. -/
def ring6 : {n : ℕ // 3 ≤ n} := ⟨6, by norm_num⟩

/-- **[Ooshita2022Ring], Algorithm 1: two robots and two colours explore every ring
perpetually — PROVED over the generated model.** -/
theorem result_perpetual :
    Claims.exploration_luminous.obligation_Ooshita2022Ring_ring_fsync_perpetual_0
      model_ring_fsync_perpetual model_ring_fsync_perpetual_assumptions :=
  ⟨algorithm1Ring, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨ring6, trivial⟩,
    fun w _ => algorithm1Ring_solves w.2⟩

/-- **At least two robots for perpetual exploration (uniform) — PROVED over the generated
model**: one robot misses a node of the ring of six nodes. -/
theorem lb_perpetual :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_0
      model_ring_fsync_perpetual model_ring_fsync_perpetual_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : (alg : RingAlgo).robots = 1 := by
    have h1 : (alg : RingAlgo).robots ≤ 1 := ha ring6
    have h0 := (alg : RingAlgo).robots_pos
    omega
  exact one_robot_not_perp alg hk (hall ring6 trivial trivial)

/-- **The agent complexity of perpetual exploration is two — PROVED over the generated
model.** -/
theorem optimal_agents_perpetual :
    Claims.exploration_luminous.obligation_optimal_agents_ring_fsync_perpetual
      model_ring_fsync_perpetual model_ring_fsync_perpetual_assumptions := by
  refine ⟨⟨algorithm1Ring, le_rfl, ⟨ring6, trivial⟩, fun w _ => algorithm1Ring_solves w.2⟩,
    fun alg hall => ?_⟩
  by_contra hlt
  push Not at hlt
  have hk : (alg : RingAlgo).robots = 1 := by
    have h0 := (alg : RingAlgo).robots_pos
    change (alg : RingAlgo).robots < 2 at hlt
    omega
  exact one_robot_not_perp alg hk (hall ring6 trivial)

/-- **[Ooshita2022Ring], Algorithm 2 (Theorem 9): three robots and two colours explore every
ring and terminate — PROVED over the generated model** (the ring of three nodes by `Ring3`). -/
theorem result_stop :
    Claims.exploration_luminous.obligation_Ooshita2022Ring_ring_fsync_stop_0
      model_ring_fsync_stop model_ring_fsync_stop_assumptions :=
  ⟨algorithm2Ring, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨ring6, trivial⟩,
    fun w _ => algorithm2Ring_solves_all w.2⟩

/-- Fewer than three robots do not explore every ring and terminate (one robot: a node is
missed on six nodes; two robots: Theorem 8 of [Ooshita2022Ring]). -/
theorem fewer_than_three_fail (alg : RingAlgo) (hk : alg.robots < 3)
    (hall : ∀ n, 3 ≤ n → SolvesTerm alg n) : False := by
  have h0 := alg.robots_pos
  rcases (by omega : alg.robots = 1 ∨ alg.robots = 2) with h1 | h2
  · exact one_robot_not_term alg h1 (hall 6 (by norm_num))
  · exact two_robots_not_term_all alg h2 (fun n hn => hall n (by omega))

/-- **At least three robots for terminating exploration (uniform) — PROVED over the generated
model** (previously only vacuously). -/
theorem lb_stop :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_stop_0
      model_ring_fsync_stop model_ring_fsync_stop_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : (alg : RingAlgo).robots ≤ 2 := ha ring6
  exact fewer_than_three_fail alg (by omega) (fun n hn => hall ⟨n, hn⟩ trivial trivial)

/-- **The agent complexity of terminating exploration is three — PROVED over the generated
model.** -/
theorem optimal_agents_stop :
    Claims.exploration_luminous.obligation_optimal_agents_ring_fsync_stop
      model_ring_fsync_stop model_ring_fsync_stop_assumptions := by
  refine ⟨⟨algorithm2Ring, le_rfl, ⟨ring6, trivial⟩, fun w _ => algorithm2Ring_solves_all w.2⟩,
    fun alg hall => ?_⟩
  by_contra hlt
  push Not at hlt
  exact fewer_than_three_fail alg hlt (fun n hn => hall ⟨n, hn⟩ trivial)

#print axioms result_perpetual
#print axioms lb_perpetual
#print axioms optimal_agents_perpetual
#print axioms result_stop
#print axioms lb_stop
#print axioms optimal_agents_stop

end MobilityMatters.Survey.ExplorationLuminous.GeneratedRing
