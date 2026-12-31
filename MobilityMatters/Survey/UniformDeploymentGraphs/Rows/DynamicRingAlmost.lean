module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKTheorem5
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.DynamicRingAlmost
public import MobilityMatters.Formalization.Claims.UniformDeploymentGraphs.DynamicRingAlmost

@[expose] public section

/-!
# Rows of Theorem 5 of [Shibata2022Almost] (agents know `k` only), hub task #717

The two survey rows of Theorem 5 ([Shibata2022Almost] §4, p. 15: agents that know `k` and not
`n`, `k ≥ 4`, solve almost uniform deployment on 1-interval connected rings with `O(k log n)`
memory, `O(n²)` rounds and `O(n²)` moves), over the sibling model
`model_dynamic_ring_almost_knows_k` (coordinator correction of 23 Nov 2026; audit #324 and the
ruling on #717): the knows-`k` engine `assembleKnowsK` with `ℕ` states (#722), without the
instances of fewer than 4 agents.

Both rows follow from `KnowsKTheorem5.theorem5_solver` (one `KAlgorithm` and one constant `C`:
solves every admitted instance, finitely many and at most `2 ^ (C k log₂ n + C)` occurring
states, time bound and move bound `C n² + C`): the memory is `⌈log₂⌉` of the occurring states
(`bits_le`), the time and the moves are the least bounds (`instanceTimeN_le`,
`instanceMovesN_le`), and the instance with four agents on a ring of four nodes is covered
(`w4_ok`).

Under audit #324 and the knows-`k` engine correction, tokens lie on the homes from the
start (the paper's agents release them at once). Memory counts the states occurring on
the instance (`usedStatesN`), with `OccursFinite` part of `Solves`.

The solver uses the gathered protocol in `KnowsKT5GProtocol`, an adaptation of §4.1,
Algorithms 4–6. The minor shuttles between meetings, and the majors learn `n` by token
sightings or by timing the minor's trip. Informed majors signal `n` to the minor by timed
changes in multiplicity. The learner switches to deployment at the common round
`3 * n + C * n ^ 2 + C + 2` (`KnowsKT5LProtocol.Tsw`), using the verified bound `C` for
the gathered phase. This replaces the paper's `7n + 4n²` wait and preserves the stated
asymptotic bounds.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Theorem 5, p. 15, rounds `O(n²)`, memory `O(k log n)` | `obligation_Shibata2022Almost_dynamic_ring_almost_1` | PROVED (SIBLING MODEL: `model_dynamic_ring_almost_knows_k`) |
| [Shibata2022Almost] §4.1, Theorem 5, p. 15, total moves `O(n²)`, memory `O(k log n)` | `obligation_Shibata2022Almost_dynamic_ring_almost_1_moves` | PROVED (SIBLING MODEL: `model_dynamic_ring_almost_knows_k`) |
| [Shibata2022Almost] §4.1, Theorem 5, p. 15 | `KnowsKTheorem5.theorem5_solver` | PROVED over the knows-`k` engine |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.RowsDynamicRingAlmost

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Models

/-- A covered instance: four agents on a ring of four nodes, one agent on each node
(`start i = i`). -/
def w4 : UInstance := ⟨4, 4, fun i => (i.val : ZMod 4)⟩

/-- **The witness instance is well formed and has `k ≥ 4`.** `w4` is an admissible instance
(`InstanceOk`: a ring of at least three nodes, `1 ≤ k ≤ n`, and a dispersed start, here the
injective map `i ↦ i` on `ZMod 4`) and it meets the side condition `k ≥ 4` of Theorem 5
([Shibata2022Almost] §4, p. 15, "when `k ≥ 4`").

This is the non-vacuity guard of the two rows below: `ClaimT` asks for a covered instance
(`MeetsOn`'s first component, `∃ w, Covers M a C alg w`), and `w4` is one. It also shows that the
hypothesis `4 ≤ w.k` of `KnowsKTheorem5.theorem5_solver` is not vacuous. -/
theorem w4_ok : InstanceOk w4 ∧ 4 ≤ w4.k := by
  refine ⟨⟨by decide, by decide, le_refl _, ?_⟩, le_refl _⟩
  intro i j h
  revert i j; decide

/-- **The time of an instance is at most any of its time bounds.** `instanceTimeN` is the least
`T` with `TimeBoundN ax alg w T` (and `0` when no such `T` exists), so a given bound `T` bounds it
(`Nat.find_min'`). Used in the rounds row to pass from the solver's bound `C * n ^ 2 + C` to the
model's `time` field. -/
theorem instanceTimeN_le {ax : UDAxes} {alg : KAlgorithm} {w : UInstance} {T : ℕ}
    (h : TimeBoundN ax alg w T) : instanceTimeN ax alg w ≤ T := by
  classical
  unfold instanceTimeN
  split
  · exact Nat.find_min' _ h
  · exact Nat.zero_le _

/-- **The moves of an instance are at most any of its move bounds.** `instanceMovesN` is the least
`m` with `MoveBoundN ax alg w m` (and `0` when no such `m` exists), so a given bound `m` bounds it
(`Nat.find_min'`). Used in the moves row to pass from the solver's bound `C * n ^ 2 + C` to the
model's move measure. -/
theorem instanceMovesN_le {ax : UDAxes} {alg : KAlgorithm} {w : UInstance} {m : ℕ}
    (h : MoveBoundN ax alg w m) : instanceMovesN ax alg w ≤ m := by
  classical
  unfold instanceMovesN
  split
  · exact Nat.find_min' _ h
  · exact Nat.zero_le _

/-- **Memory is bounded by the logarithm of the number of occurring states.** If at most `2 ^ E`
states occur on `w` (`usedStatesN axes_dynamic_ring_almost alg w ≤ 2 ^ E`), then the model's
`bits` at `w` — `⌈log₂⌉` of that number on a well-formed instance, `0` otherwise — is at most `E`,
by monotonicity of `Nat.clog` and `Nat.clog 2 (2 ^ E) = E`. This turns the state count
`2 ^ (C k log₂ n + C)` of `KnowsKTheorem5.theorem5_solver` into the `O(k log n)` memory bound of
the claim; on a non-well-formed instance both `bits` and the claim's contribution are `0`. -/
theorem bits_le {alg : KAlgorithm} {w : UInstance} {E : ℕ}
    (h : usedStatesN axes_dynamic_ring_almost alg w ≤ 2 ^ E) :
    model_dynamic_ring_almost_knows_k.bits alg w ≤ E := by
  classical
  show (if InstanceOk w then Nat.clog 2 (usedStatesN axes_dynamic_ring_almost alg w) else 0) ≤ E
  split
  · calc Nat.clog 2 (usedStatesN axes_dynamic_ring_almost alg w) ≤ Nat.clog 2 (2 ^ E) :=
          Nat.clog_mono_right 2 h
      _ = E := Nat.clog_pow 2 E (by norm_num)
  · exact Nat.zero_le _

/-- **Theorem 5 of [Shibata2022Almost] (§4, p. 15), rounds `O(n²)`.** The first survey row of
the variant in the knows-`k` sibling model (`model_dynamic_ring_almost_knows_k`): one algorithm
that, on every admitted instance — a 1-interval connected ring, almost uniform deployment goal,
`k ≥ 4` agents knowing `k` and not `n` — uses `O(k log n)` bits of memory and finishes within
`O(n²)` rounds.

Proved from `KnowsKTheorem5.theorem5_solver`: its algorithm and constant `C` are used unchanged,
the team-class offset is `0`, the inhabitation guard is discharged by `w4_ok`, the memory bound is
`bits_le` on the occurring-state count `2 ^ (C k log₂ n + C)`, and the round bound is
`instanceTimeN_le` on `C * n ^ 2 + C`. -/
theorem obligation_Shibata2022Almost_dynamic_ring_almost_1 :
    Claims.uniform_deployment_graphs.obligation_Shibata2022Almost_dynamic_ring_almost_1
      model_dynamic_ring_almost_knows_k model_dynamic_ring_almost_knows_k_assumptions := by
  classical
  obtain ⟨alg, C, hC⟩ := KnowsKTheorem5.theorem5_solver
  refine ⟨alg, 0, ⟨w4, w4_ok, trivial⟩, trivial, ⟨C, fun w hw => ?_⟩,
    ⟨⟨C, fun w hw => ?_⟩, fun w hw => ⟨_, (hC w hw.1.1 hw.1.2).2.2.2.1⟩⟩,
    fun w hw => ⟨⟨(hC w hw.1.1 hw.1.2).1, (hC w hw.1.1 hw.1.2).2.1⟩, hw.1.2⟩⟩
  · exact bits_le (hC w hw.1.1 hw.1.2).2.2.1
  · show (if InstanceOk w then instanceTimeN axes_dynamic_ring_almost alg w else 0) ≤ C * w.n ^ 2 + C
    split
    · exact instanceTimeN_le (hC w hw.1.1 hw.1.2).2.2.2.1
    · exact Nat.zero_le _

/-- **Theorem 5 of [Shibata2022Almost] (§4, p. 15), moves `O(n²)`.** The second survey row of
the variant in the knows-`k` sibling model (`model_dynamic_ring_almost_knows_k`): one algorithm
that, on every admitted instance (`k ≥ 4` agents knowing `k` and not `n`, 1-interval connected
ring, almost uniform deployment), uses `O(k log n)` bits of memory and makes at most `O(n²)`
moves.

It is the same proof as the rounds row, read on the move measure (`Model.onMoves`): the move
bound is `instanceMovesN_le` on `C * n ^ 2 + C` instead of `instanceTimeN_le`, and the memory
bound is again `bits_le` on the occurring-state count of `theorem5_solver`. -/
theorem obligation_Shibata2022Almost_dynamic_ring_almost_1_moves :
    Claims.uniform_deployment_graphs.obligation_Shibata2022Almost_dynamic_ring_almost_1_moves
      model_dynamic_ring_almost_knows_k model_dynamic_ring_almost_knows_k_assumptions := by
  classical
  obtain ⟨alg, C, hC⟩ := KnowsKTheorem5.theorem5_solver
  refine ⟨alg, 0, ⟨w4, w4_ok, trivial⟩, trivial, ⟨C, fun w hw => ?_⟩,
    ⟨⟨C, fun w hw => ?_⟩, fun w hw => ⟨_, (hC w hw.1.1 hw.1.2).2.2.2.2⟩⟩,
    fun w hw => ⟨⟨(hC w hw.1.1 hw.1.2).1, (hC w hw.1.1 hw.1.2).2.1⟩, hw.1.2⟩⟩
  · exact bits_le (hC w hw.1.1 hw.1.2).2.2.1
  · show (if InstanceOk w then instanceMovesN axes_dynamic_ring_almost alg w else 0) ≤ C * w.n ^ 2 + C
    split
    · exact instanceMovesN_le (hC w hw.1.1 hw.1.2).2.2.2.2
    · exact Nat.zero_le _

end MobilityMatters.Survey.UniformDeploymentGraphs.RowsDynamicRingAlmost
