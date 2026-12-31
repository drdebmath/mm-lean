module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Silent
public import MobilityMatters.Survey.Dispersion.SilentDFSSolver

@[expose] public section

/-!
# Silent dispersion: the [Gorain2022Silent] row over `model_silent` (hub task 422)

The variant `silent` of the family `dispersion` (audit: hub task 214, accepted at `3007e181`).
The row is proved **exactly as generated**, over the generated model `model_silent`
(`composeTCounted axes_silent familyGoal false parts_silent`), with its instance class bound to
the rooted starts:

| source | Lean name | status |
|---|---|---|
| [Gorain2022Silent] Thm 2.2 p. 33: rooted dispersion with silent robots, `O(log L + log Δ)` bits, `O(k log L + k² log Δ)` rounds | `obligation_Gorain2022Silent_silent_0` (instances `Graphs.Rooted w.start`) | PROVED (via `SilentDFSSolver.silent_rooted_solver`, hub subtask 506, and its subtask 513; rooted starts, labels `[0,k)`, exact count GA-silent-count, stabilisation time) |

**How it is proved.**  `SilentDFSSolver.silent_rooted_solver` gives one uniform program of
`axes_silent` (it is `Silent`: it reads the number of agents at its node, not their memories)
that disperses every admitted instance with a rooted start within
`8 (k log₂ k + k² log₂ D) + 8 k + 8` rounds, a uniform bound, with at most `64 log₂ (k + D) + 64`
bits before the identifier charge.  This file adds the identifier charge `⌈log₂ k⌉`
(`composeTCounted_bits_le`, `clog_le_log2_add`) and `log₂ (k + D) ≤ log₂ k + log₂ D + 1`
(`log2_add_le`): memory `≤ 65 (log₂ k + log₂ D + 1) + 65`; and `k ≤ k log₂ k + 1`
(`le_mul_log2_add_one`): time `≤ 16 (k log₂ k + k² log₂ D + 1) + 16`.  The class is inhabited
by the one-node instance with one agent (`GraphFacts.oneDispInst`, rooted).  The program is not
[Gorain2022Silent]'s: the design proposed for the subtask is a group DFS whose settled agents
send their parent ports by count signals (time `O(k² + k log D)`); the row's bound is met, not the
source's argument.  Subtasks 506 (the bridge) and 513 (the run `SilentDFS.SRun`) are proved,
so the row is PROVED without condition.

**Declared deviations of the audit (#214) the proof relies on.**
* *Rooted starts* (`INSTANCE_CLASS`): [Gorain2022Silent] §1.3 p. 3, "initially k ≤ n mobile
  robots are placed at s"; the model's start is arbitrary, the row is restricted to
  `Graphs.Rooted w.start`.
* *L = k − 1* (`VALUE_REWRITE`, engine finding GA-labelspace-default): the labels are `[0, k)`,
  so `log L` is read as `log k` (narrower label space, the row is easier than the source's).
  The suggested program uses that the labels are exactly `0, …, k − 1`.
* *Count sensing* (engine finding GA-silent-count): the view carries the exact number of agents
  at the node, more than the source's "alone / count increased / decreased" flags; the program
  may use the count (declared, the row is easier).
* *Stabilisation time*: the time is the least round from which the configuration is dispersed
  and frozen (`Specs.Disperses`), not the source's termination.
* *Degree bound D* (finding "degree bound D"): `M.degree w` is the adversary's port bound
  `D ≥ Δ`, so `log D ≥ log Δ`: the row is weaker than the source's in this respect.
* *Identifier charge*: the memory counts `⌈log₂ k⌉` bits for the label (`composeTCounted`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.RowsSilent

open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

/-! ## The one-node instance (`GraphFacts.oneDispInst`, dedup #4636) -/

open MobilityMatters.Survey.Dispersion.GraphFacts (oneDispInst oneDispInst_connected)

/-- The one-node, one-agent instance `oneDispInst` is admitted by the parts of `axes_silent` with `familyGoal`: it satisfies the agent-count, identifier, topology, team and graph-size/label-space conditions. It witnesses that the row's instance class is inhabited. -/
theorem oneInst_ok : (partsOf axes_silent familyGoal).instanceOk axes_silent oneDispInst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (countOf axes_silent.count).ok _ _
    simp [countOf, axes_silent, Assumptions.Model.Count.KLeN.meaning, oneDispInst,
      Graphs.AtMostNodes]
  · show (idsOf axes_silent.ids).admits _
    intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · show (initialOf axes_silent.initial).ok _
    trivial
  · show (topologyOf axes_silent.topology).ok _
    exact oneDispInst_connected
  · intro _; exact oneDispInst_connected
  · intro _ u v huv; exact huv.symm
  · show (teamOf axes_silent.team).ok _ _
    simp [teamOf, axes_silent, Assumptions.Family.Team.Any.meaning, oneDispInst]
  · exact ⟨partsOf_graphSize_ok _ _ _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-- The start of `oneDispInst` is rooted: all agents start at the same node (trivially, as there is one node). -/
theorem oneInst_rooted : Rooted oneDispInst.start := fun _ _ => rfl

/-! ## Arithmetic -/

/-- `k ≤ k log₂ k + 1`: `log₂ k ≥ 1` once `k ≥ 2`. -/
theorem le_mul_log2_add_one (k : ℕ) : k ≤ k * Nat.log2 k + 1 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · omega
  · have h1 : 1 ≤ Nat.log2 k := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by norm_num) (by simpa using h)
    have : k ≤ k * Nat.log2 k := Nat.le_mul_of_pos_right k h1
    omega

/-- `log₂ (a + b) ≤ log₂ a + log₂ b + 1`. -/
theorem log2_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have key : ∀ x y : ℕ, x ≤ y → Nat.log 2 (x + y) ≤ Nat.log 2 y + 1 := by
    intro x y hxy
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have : x = 0 := by omega
      subst this; simp
    · calc Nat.log 2 (x + y) ≤ Nat.log 2 (y * 2) := Nat.log_mono_right (by omega)
        _ = Nat.log 2 y + 1 := Nat.log_mul_base (by norm_num) (by omega)
  rcases le_total a b with h | h
  · have := key a b h; omega
  · have := key b a h; rw [Nat.add_comm] at this; omega

/-! ## The row -/

/-- **Row `silent_0`** ([Gorain2022Silent] Thm 2.2 p. 33), exactly as generated, over
`model_silent`, with the instance class `INSTANCE_CLASS` binds: the rooted starts.  One uniform
silent program disperses every admitted rooted instance with `O(log₂ k + log₂ D + 1)` bits
(identifier charge included) within `O(k log₂ k + k² log₂ D + 1)` rounds.  The program and its
bounds are `SilentDFSSolver.silent_rooted_solver` (hub subtask 506). -/
theorem obligation_Gorain2022Silent_silent_0 :
    Claims.dispersion.obligation_Gorain2022Silent_silent_0 model_silent model_silent_assumptions
      (fun w => MobilityMatters.Graphs.Rooted w.start) := by
  obtain ⟨alg, halg⟩ := SilentDFSSolver.silent_rooted_solver
  unfold Claims.dispersion.obligation_Gorain2022Silent_silent_0
  have hadm : ∀ w, Covers model_silent .finite 0 alg w →
      (partsOf axes_silent familyGoal).instanceOk axes_silent w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨alg, 0, ⟨⟨oneDispInst, ?_, oneInst_rooted⟩, trivial, ?_, ⟨⟨16, fun w hw => ?_⟩,
    fun w hw => (halg w (hadm w hw.1) hw.2).2.2.1⟩, fun w hw => (halg w (hadm w hw.1) hw.2).1⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2 oneInst_ok)
  · -- memory: the solver's bound plus the identifier charge `⌈log₂ k⌉`
    refine ⟨65, fun w hw => ?_⟩
    show (composeTCounted axes_silent familyGoal false (partsOf axes_silent familyGoal)).bits
      alg w ≤ 65 * (Nat.log2 w.team + Nat.log2 w.D + 1) + 65
    have h1 := (halg w (hadm w hw.1) hw.2).2.2.2
    have h2 := composeTCounted_bits_le axes_silent familyGoal false
      (partsOf axes_silent familyGoal) alg w
    have h3 := clog_le_log2_add w.team w.D
    have h4 := log2_add_le w.team w.D
    change _ ≤ (composeU axes_silent familyGoal false (partsOf axes_silent familyGoal)).bits
      alg w + Nat.clog 2 w.team at h2
    omega
  · -- time: `8 (k log₂ k + k² log₂ D) + 8 k + 8 ≤ 16 (k log₂ k + k² log₂ D + 1) + 16`
    show (composeU axes_silent familyGoal false (partsOf axes_silent familyGoal)).time alg w ≤
      16 * (w.team * Nat.log2 w.team + w.team ^ 2 * Nat.log2 w.D + 1) + 16
    have h1 := (halg w (hadm w hw.1) hw.2).2.1
    have h2 := le_mul_log2_add_one w.team
    generalize w.team * Nat.log2 w.team = a at h1 h2 ⊢
    generalize w.team ^ 2 * Nat.log2 w.D = b at h1 h2 ⊢
    omega

end MobilityMatters.Survey.Dispersion.RowsSilent
