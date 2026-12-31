module

public import MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy.Bounds
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Common
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.StaticRing
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.StaticRing

@[expose] public section

/-!
# `LogDeploy`: rows 3–4 of uniform deployment on static rings ([Shibata2018Uniform] §3.2)

The two survey rows of the `O(log n)`-memory algorithm of [Shibata2018Uniform], stated by the
generator over the **event model** of the variant `static-ring` (`model_static_ring_fifo`: FIFO
links, one atomic action at a time, messages to the agents staying at the node):

* `row_static_ring_1`: memory `O(log n)`, time `O(n log k)`;
* `row_static_ring_1_moves`: memory `O(log n)`, moves `O(kn)` (the model read on its moves).

The witness is `logDeploy` for every admitted instance (`InstanceOk`; the team class is
`finite`, so the covered instances are the admitted ones), with
* memory `≤ 9 log₂ n + 25` bits (`logDeploy_bits_le`),
* time `≤ (J + 4) n + 1 ≤ 5 n log₂ k + 5` rounds, `J = finalLap ≤ log₂ k`, one round for `k = 1`
  (`logDeploy_timeBound`, `logDeploy_aTime_le`),
* moves `≤ 4 k n` (`logDeploy_moveBound`),
and it solves every admitted instance (`logDeploy_solves`).  The inhabitation guard is the
instance `n = 3`, `k = 1`.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeploymentAsync
open MobilityMatters.Assemble.UniformDeployment (UInstance InstanceOk UDAxes UDGoal)

/-- One admitted instance: one agent on a ring of three nodes. -/
def w₀ : UInstance := ⟨3, 1, fun _ => 0⟩

theorem w₀_ok : InstanceOk w₀ :=
  ⟨le_rfl, le_rfl, by decide, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩

/-- The memory of `logDeploy` in the event model: at most `9 log₂ n + 25` bits. -/
theorem logDeploy_bits_model (ax : UDAxes) (g : UDGoal) (w : UInstance) (hw : InstanceOk w) :
    (assemble ax g).bits logDeploy w ≤ 25 * Nat.log2 w.n + 25 := by
  classical
  show (if InstanceOk w then
      Nat.clog 2 (logDeploy.states w.n w.k) + Nat.clog 2 (logDeploy.msgs w.n w.k) else 0) ≤ _
  simp only [hw, ↓reduceIte]
  have := logDeploy_bits_le (n := w.n) (by have := hw.1; omega) w.k
  omega

/-- **[Shibata2018Uniform] §3.2, time**: on the event model of a variant with the exact goal,
`logDeploy` solves every admitted instance with `O(log n)` bits in `O(n log k)` rounds. -/
theorem logDeploy_claimT (ax : UDAxes) (hax : ax.goal = .exact) (g : UDGoal) :
    ClaimT (assemble ax g) .finite .finite (.bigO fun w => Nat.log2 w.n)
      (.bigO fun w => w.n * Nat.log2 w.k) := by
  classical
  refine ⟨logDeploy, 0, ⟨w₀, w₀_ok, trivial⟩, trivial,
    ⟨25, fun w hw => logDeploy_bits_model ax g w hw.1⟩,
    ⟨⟨5, fun w hw => ?_⟩, fun w hw => ⟨_, logDeploy_timeBound hw.1 ax hax⟩⟩,
    fun w hw => logDeploy_solves hw.1 ax hax⟩
  have hw' : InstanceOk w := hw.1
  show (if InstanceOk w then aTime ax logDeploy w else 0) ≤ _
  simp only [hw', ↓reduceIte]
  exact logDeploy_aTime_le hw' ax hax

/-- **[Shibata2018Uniform] §3.2, moves**: on the event model read on its moves, `logDeploy`
solves every admitted instance with `O(log n)` bits and `O(kn)` moves. -/
theorem logDeploy_moves_claimT (ax : UDAxes) (hax : ax.goal = .exact) (g : UDGoal) :
    ClaimT (assemble ax g).onMoves .finite .finite (.bigO fun w => Nat.log2 w.n)
      (.bigO fun w => w.k * w.n) := by
  classical
  refine ⟨logDeploy, 0, ⟨w₀, w₀_ok, trivial⟩, trivial,
    ⟨25, fun w hw => logDeploy_bits_model ax g w hw.1⟩,
    ⟨⟨4, fun w hw => ?_⟩, fun w hw => ⟨_, logDeploy_moveBound hw.1⟩⟩,
    fun w hw => logDeploy_solves hw.1 ax hax⟩
  have hw' : InstanceOk w := hw.1
  show (if InstanceOk w then aMoves logDeploy w else 0) ≤ _
  simp only [hw', ↓reduceIte]
  have := logDeploy_aMoves_le hw'
  omega

/-- **Row 3** (`obligation_Shibata2018Uniform_static_ring_1`): memory `O(log n)`, time
`O(n log k)`, over the generated event model of `static-ring`. -/
theorem row_static_ring_1 :
    Claims.uniform_deployment_graphs.obligation_Shibata2018Uniform_static_ring_1
      Models.model_static_ring_fifo Models.model_static_ring_fifo_assumptions :=
  logDeploy_claimT Models.axes_static_ring rfl Models.familyGoal

/-- **Row 4** (`obligation_Shibata2018Uniform_static_ring_1_moves`): memory `O(log n)`, moves
`O(kn)`, over the generated event model of `static-ring` read on its moves. -/
theorem row_static_ring_1_moves :
    Claims.uniform_deployment_graphs.obligation_Shibata2018Uniform_static_ring_1_moves
      Models.model_static_ring_fifo Models.model_static_ring_fifo_assumptions :=
  logDeploy_moves_claimT Models.axes_static_ring rfl Models.familyGoal

/-- **Row 2 over the event model** (`obligation_Shibata2018Uniform_static_ring_0_moves`, 12 Nov
2026, audit item 2): memory `O(k log n)`, moves `O(kn)`, over the generated event model of
`static-ring` read on its moves.  The witness is `logDeploy`, whose `O(log n)` memory is within
`O(k log n)` (`k ≥ 1`); before, the row was proved on the atomic engine only. -/
theorem row_static_ring_0_moves_fifo :
    Claims.uniform_deployment_graphs.obligation_Shibata2018Uniform_static_ring_0_moves
      Models.model_static_ring_fifo Models.model_static_ring_fifo_assumptions := by
  classical
  refine ⟨logDeploy, 0, ⟨w₀, w₀_ok, trivial⟩, trivial,
    ⟨25, fun w hw => ?_⟩,
    ⟨⟨4, fun w hw => ?_⟩, fun w hw => ⟨_, logDeploy_moveBound hw.1⟩⟩,
    fun w hw => logDeploy_solves hw.1 Models.axes_static_ring rfl⟩
  · have hb := logDeploy_bits_model Models.axes_static_ring Models.familyGoal w hw.1
    have hk : 1 ≤ w.k := hw.1.2.1
    have hl : Nat.log2 w.n ≤ w.k * Nat.log2 w.n := Nat.le_mul_of_pos_left _ hk
    show _ ≤ 25 * (w.k * Nat.log2 w.n) + 25
    exact le_trans hb (by omega)
  · have hw' : InstanceOk w := hw.1
    show (if InstanceOk w then aMoves logDeploy w else 0) ≤ _
    simp only [hw', ↓reduceIte]
    have := logDeploy_aMoves_le hw'
    show _ ≤ 4 * (w.k * w.n) + 4
    omega

end MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy
