module

public import MobilityMatters.Papers.Nagahama2023RingPerpetual
public import MobilityMatters.Papers.Nagahama2023RingStop
public import MobilityMatters.Papers.Nagahama2023RingLower
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingAsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingAsyncStopPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingAsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingAsyncStopPhi2

@[expose] public section

/-!
# The rows of the variants "Rings, ASYNC, perpetual / terminating, φ ≥ 2" of `exploration-luminous`, over the generated models

Since 5 Nov 2026 the generated models `model_ring_async_perpetual_phi2` and
`model_ring_async_stop_phi2` are assembled on the model of [Nagahama2023Ring] with `φ = 2` and
its **ASYNC** executions (`Assemble/LuminousRingPhi2.lean`, `Papers/Nagahama2023Ring.lean`):
every ring `C_n` with `n ≥ 5` (perpetual, Theorem 1) or `n ≥ 4` (terminating, Theorem 4); robots whose only memory is their light, which do not
know `n`, see the multisets of colours within distance two and have no chirality; a designated
start; Look, end of Compute and Move are separate events, a robot may move on an outdated
snapshot, every robot Looks infinitely often; termination asks that no robot be enabled and no
robot have a pending action.

| obligation | status | theorem |
|---|---|---|
| `Nagahama2023Ring_ring_async_perpetual_phi2_0`: 2 robots, 2 colours | PROVED | `result_perp_phi2` (Algorithm 1, Theorem 1 under ASYNC, `theorem1_async`) |
| `lb_Nagahama2023Ring_ring_async_perpetual_phi2_0`: at least 2 robots (uniform) | PROVED | `lb_agents_perp_phi2` (one robot bounces, `one_robot_not_perp`) |
| `lb_Nagahama2023Ring_ring_async_perpetual_phi2_1`: two robots need 2 colours (uniform) | PROVED | `lb_colours_perp_phi2` (Lemma 3, `two_robots_one_colour_not_perp`, on `C_13`) |
| `optimal_agents_ring_async_perpetual_phi2`: two | PROVED | `optimal_agents_perp_phi2` |
| `optimal_colours_ring_async_perpetual_phi2`: two, for two robots | PROVED | `optimal_colours_perp_phi2` |
| `Nagahama2023Ring_ring_async_stop_phi2_0`: 3 robots, 2 colours | PROVED | `result_stop_phi2` (Algorithm 2, Theorem 4 under ASYNC, `theorem4_async_ge4`, every `n ≥ 4`) |
| `lb_Nagahama2023Ring_ring_async_stop_phi2_0`: at least 3 robots (uniform) | PROVED | `lb_agents_stop_phi2` (one robot bounces; two robots, Theorem 3, `two_robots_not_term`) |
| `optimal_agents_ring_async_stop_phi2`: three | PROVED | `optimal_agents_stop_phi2` |

Non-vacuity of the lower bounds: `perp_phi2_met` and `stop_phi2_met` (Algorithms 1 and 2 meet
the goal on every admitted ring); the smaller values exist in the model (any rule table over any
number of colours, any team).  The lower bounds are proved with FSYNC executions, which are
ASYNC executions (`fsExec`), so they hold under every synchrony.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedRingPhi2

open MobilityMatters.Formalization
open MobilityMatters.Papers.Ooshita2022Ring (Config Colour)
open MobilityMatters.Papers.Nagahama2023Ring
open MobilityMatters.Assemble.LuminousRingPhi2
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- The two colours of the paper, numbered. -/
def colourEquiv2 : Colour ≃ Fin 2 where
  toFun c := match c with
    | .W => 0
    | .G => 1
  invFun i := if i = 0 then .W else .G
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-! ## Algorithm 1 in the model -/

/-- **Algorithm 1** of [Nagahama2023Ring] in the model: two robots, two colours, start `G W`. -/
def algorithm1Ring : RingAlgo2 where
  colours := 2
  robots := 2
  robots_pos := by norm_num
  rule := mapAlgo2 colourEquiv2 algorithm1
  well := mapAlgo2_wellDefined colourEquiv2 algorithm1_wellDefined
  start n := mapConf2 colourEquiv2 (E1 (0 : ZMod n) 0)

/-- **Algorithm 1 explores every ring `C_n`, `n ≥ 5`, perpetually under ASYNC** (Theorem 1). -/
theorem algorithm1Ring_solves {n : ℕ} (hn : 5 ≤ n) : SolvesPerpPhi2 algorithm1Ring n :=
  solvesA_perp_map colourEquiv2 (theorem1_async hn 0)

/-- The ring of five nodes, as an instance. -/
def ring5 : {n : ℕ // 5 ≤ n} := ⟨5, le_rfl⟩

/-! ## The obligations -/

/-- **[Nagahama2023Ring], Algorithm 1 (Theorem 1): two robots and two colours explore every
ring perpetually under ASYNC, `φ = 2` — PROVED over the generated model.** -/
theorem result_perp_phi2 :
    Claims.exploration_luminous.obligation_Nagahama2023Ring_ring_async_perpetual_phi2_0
      model_ring_async_perpetual_phi2 model_ring_async_perpetual_phi2_assumptions :=
  ⟨algorithm1Ring, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨ring5, trivial⟩,
    fun w _ => algorithm1Ring_solves w.2⟩

/-- **The class of the lower bounds is met**: Algorithm 1 meets the goal on the ring of five
nodes (and on every admitted ring). -/
theorem perp_phi2_met : QuestionOn.Met model_ring_async_perpetual_phi2 (fun _ => True) :=
  ⟨algorithm1Ring, ring5, trivial, trivial, algorithm1Ring_solves ring5.2⟩

/-- One robot does not explore the ring of five nodes perpetually. -/
theorem one_robot_fails_perp (alg : RingAlgo2) (hk : alg.robots ≤ 1) :
    ¬ SolvesPerpPhi2 alg 5 := by
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hk
  obtain rfl : k = 1 := by omega
  exact one_robot_not_perp (by norm_num) hA (st 5)

/-- **At least two robots for perpetual exploration with `φ = 2` (uniform) — PROVED over the
generated model**: a single robot bounces between two nodes (§3). -/
theorem lb_agents_perp_phi2 :
    Claims.exploration_luminous.obligation_lb_Nagahama2023Ring_ring_async_perpetual_phi2_0
      model_ring_async_perpetual_phi2 model_ring_async_perpetual_phi2_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  exact one_robot_fails_perp alg (ha ring5) (hall ring5 trivial trivial)

/-- **The agent complexity of perpetual exploration with `φ = 2` is two — PROVED over the
generated model.** -/
theorem optimal_agents_perp_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_ring_async_perpetual_phi2
      model_ring_async_perpetual_phi2 model_ring_async_perpetual_phi2_assumptions := by
  refine ⟨⟨algorithm1Ring, le_rfl, ⟨ring5, trivial⟩, fun w _ => algorithm1Ring_solves w.2⟩,
    fun alg hall => ?_⟩
  by_contra hlt
  push Not at hlt
  exact one_robot_fails_perp alg (by
    show alg.robots ≤ 1
    have : alg.robots < 2 := hlt
    omega) (hall ring5 trivial)

/-- The ring of thirteen nodes, as an instance. -/
def ring13 : {n : ℕ // 5 ≤ n} := ⟨13, by norm_num⟩

/-- Two robots with at most one colour do not explore the ring of thirteen nodes perpetually
(Lemma 3). -/
theorem two_robots_one_colour_fails (alg : RingAlgo2) (hk : alg.robots = 2)
    (hc : alg.colours ≤ 1) : ¬ SolvesPerpPhi2 alg 13 := by
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hk hc
  subst hk
  exact two_robots_one_colour_not_perp hc A hA (st 13)

/-- **Two colours for two robots (uniform) — PROVED over the generated model**: no algorithm with
two robots and one colour explores every ring perpetually (Lemma 3; the symmetric scheduler keeps
the two robots mirror images of each other, and once they lose sight of each other Lemma 1
confines them). -/
theorem lb_colours_perp_phi2 :
    Claims.exploration_luminous.obligation_lb_Nagahama2023Ring_ring_async_perpetual_phi2_1
      model_ring_async_perpetual_phi2 model_ring_async_perpetual_phi2_assumptions := by
  rintro ⟨alg, ha, hc, -, -, -, hall⟩
  exact two_robots_one_colour_fails alg (ha ring13) (hc ring13) (hall ring13 trivial trivial)

/-- **The colour complexity of two robots is two — PROVED over the generated model**: Algorithm 1
(two robots, two colours) meets the goal on every admitted ring, and one colour does not
suffice. -/
theorem optimal_colours_perp_phi2 :
    Claims.exploration_luminous.obligation_optimal_colours_ring_async_perpetual_phi2
      model_ring_async_perpetual_phi2 model_ring_async_perpetual_phi2_assumptions :=
  ⟨⟨algorithm1Ring, fun _ => rfl, fun _ => le_rfl, trivial, trivial, ⟨ring5, trivial⟩,
    fun w _ => algorithm1Ring_solves w.2⟩, lb_colours_perp_phi2⟩

/-! ## The terminating variant -/

/-- **Algorithm 2** of [Nagahama2023Ring] in the model: three robots, two colours, start
`W W G`. -/
def algorithm2Ring : RingAlgo2 where
  colours := 2
  robots := 3
  robots_pos := by norm_num
  rule := mapAlgo2 colourEquiv2 algorithm2
  well := mapAlgo2_wellDefined colourEquiv2 algorithm2_wellDefined
  start n := mapConf2 colourEquiv2 (S0 (0 : ZMod n))

/-- **Algorithm 2 explores every ring `C_n`, `n ≥ 4`, and terminates under ASYNC**
(Theorem 4, the paper's range). -/
theorem algorithm2Ring_solves {n : ℕ} (hn : 4 ≤ n) : SolvesTermPhi2 algorithm2Ring n :=
  solvesA_term_map colourEquiv2 (theorem4_async_ge4 hn 0)

/-- The ring of four nodes, as an instance of the terminating variant. -/
def ring4 : {n : ℕ // 4 ≤ n} := ⟨4, le_rfl⟩

/-- The ring of five nodes, as an instance of the terminating variant. -/
def ring5s : {n : ℕ // 4 ≤ n} := ⟨5, by norm_num⟩

/-- **[Nagahama2023Ring], Algorithm 2 (Theorem 4): three robots and two colours explore every
ring and terminate under ASYNC, `φ = 2` — PROVED over the generated model.** -/
theorem result_stop_phi2 :
    Claims.exploration_luminous.obligation_Nagahama2023Ring_ring_async_stop_phi2_0
      model_ring_async_stop_phi2 model_ring_async_stop_phi2_assumptions :=
  ⟨algorithm2Ring, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨ring4, trivial⟩,
    fun w _ => algorithm2Ring_solves w.2⟩

/-- **The class of the lower bound of the terminating variant is met**: Algorithm 2 meets the
goal on the ring of four nodes (and on every admitted ring). -/
theorem stop_phi2_met : QuestionOn.Met model_ring_async_stop_phi2 (fun _ => True) :=
  ⟨algorithm2Ring, ring4, trivial, trivial, algorithm2Ring_solves ring4.2⟩

/-- **At most two robots fail** to explore every ring and terminate: one robot bounces
between two nodes, two robots fall under Theorem 3 (any number of colours, any start per ring). -/
theorem fewer_than_three_fail_stop (alg : RingAlgo2) (hk : alg.robots ≤ 2)
    (hall : ∀ n, 5 ≤ n → SolvesTermPhi2 alg n) : False := by
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hk
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact one_robot_not_term (n := 5) (by norm_num) hA (st 5) (hall 5 le_rfl)
  · obtain ⟨n, hn, hnot⟩ := two_robots_not_term A hA st
    exact hnot (hall n hn)

/-- **At least three robots for terminating exploration with `φ = 2` (uniform) — PROVED over
the generated model** (Theorem 3 and the bounce of one robot). -/
theorem lb_agents_stop_phi2 :
    Claims.exploration_luminous.obligation_lb_Nagahama2023Ring_ring_async_stop_phi2_0
      model_ring_async_stop_phi2 model_ring_async_stop_phi2_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  exact fewer_than_three_fail_stop alg (ha ring5s)
    (fun n hn => hall ⟨n, by omega⟩ trivial trivial)

/-- **The agent complexity of terminating exploration with `φ = 2` is three — PROVED over the
generated model.** -/
theorem optimal_agents_stop_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_ring_async_stop_phi2
      model_ring_async_stop_phi2 model_ring_async_stop_phi2_assumptions := by
  refine ⟨⟨algorithm2Ring, le_rfl, ⟨ring4, trivial⟩, fun w _ => algorithm2Ring_solves w.2⟩,
    fun alg hall => ?_⟩
  by_contra hlt
  push Not at hlt
  exact fewer_than_three_fail_stop alg (by
    show alg.robots ≤ 2
    have : alg.robots < 3 := hlt
    omega) (fun n hn => hall ⟨n, by omega⟩ trivial)

#print axioms result_perp_phi2
#print axioms perp_phi2_met
#print axioms lb_agents_perp_phi2
#print axioms optimal_agents_perp_phi2
#print axioms lb_colours_perp_phi2
#print axioms optimal_colours_perp_phi2
#print axioms result_stop_phi2
#print axioms stop_phi2_met
#print axioms lb_agents_stop_phi2
#print axioms optimal_agents_stop_phi2

end MobilityMatters.Survey.ExplorationLuminous.GeneratedRingPhi2
