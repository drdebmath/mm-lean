module

public import MobilityMatters.Survey.Dispersion.IDDFSSolver
public import MobilityMatters.Survey.Dispersion.UniformRotorUpper
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Base
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Crash

@[expose] public section

/-!
# The ID-DFS walker: rows `base_1` and `crash_2` (11 Nov 2026)

Over the generated models (`model_base`, `model_crash`: `composeTCounted`, the uniform model in
which a program that reads labels pays `⌈log₂ k⌉` bits for the identifier), exactly as generated:

* `obligation_Kshemkalyani2019Efficient_base_1` — every team, every start: memory
  `O(k log Δ)`, time `O(m)`;
* `obligation_Pattanayak2023Spite_crash_2` — at most one crash (the budget of the variant), every
  team, every start: memory `O(k log (k + Δ))`, time `O(min (m, k Δ))`.

The program is `IDDFS.idProgram`: every walker runs its own DFS of the settled region, with the
labels of the settled agents as node identifiers (a bitmask of visited labels and a stack of
parent ports in its register), and a parity bit so that a crashed agent is ignored in every other
round.  Time `≤ 3 + 4 (min (∑ deg + k) (k (D + 1)) + 1)`; memory
`≤ ⌈log₂ (D + 1)⌉ + 8 (k + 1) (size (D + 2) + 1) + ⌈log₂ k⌉ ≤ 100 k log₂ D + 100`.
-/

namespace MobilityMatters.Survey.Dispersion.IDDFSRows

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.IDDFSSolver

/-- `k log₂ D ≤ k log₂ (k + D)`. -/
theorem log_mono_add (k D : ℕ) : k * Nat.log2 D ≤ k * Nat.log2 (k + D) := by
  apply Nat.mul_le_mul_left
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right (by omega)

/-- **Row `base_1`** ([Kshemkalyani2019Efficient]): memory `O(k log Δ)`, time `O(m)`, over
`model_base`, exactly as generated. -/
theorem obligation_Kshemkalyani2019Efficient_base_1_iddfs :
    Claims.dispersion.obligation_Kshemkalyani2019Efficient_base_1 model_base
      model_base_assumptions := by
  have hcomm : axes_base.communication ≠ .none := by decide
  have hknow : axes_base.knowledge ≠ .boundN := by decide
  have hfault : axes_base.faults = .none ∨ (axes_base.faults = .crash ∧ axes_base.crashes ≤ 1) :=
    Or.inl rfl
  unfold Claims.dispersion.obligation_Kshemkalyani2019Efficient_base_1
  rw [show model_base = composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal)) .finite 0
      (idAlg axes_base hcomm) w → (partsOf axes_base familyGoal).instanceOk axes_base w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨idAlg axes_base hcomm, 0, ⟨⟨GraphFacts.oneDispInst, ?_⟩, trivial,
    ⟨100, fun w hw => ?_⟩, ⟨⟨12, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_base rfl (Or.inl rfl)))
  · have hw' := hadm w hw
    have hc : w.H.Connected := hw'.2.2.2.2.2.2.1 trivial
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h1 := composeTCounted_bits_le axes_base familyGoal false (partsOf axes_base familyGoal)
      (idAlg axes_base hcomm) w
    have h2 := id_bits_le axes_base hcomm hfault rfl rfl rfl rfl trivial hknow w hw'
    have h3 := mem_le w hc hkn
    show (composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal)).bits (idAlg axes_base hcomm) w ≤
      100 * (w.team * Nat.log2 w.D) + 100
    omega
  · have hw' := hadm w hw
    have hc : w.H.Connected := hw'.2.2.2.2.2.2.1 trivial
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h1 := (id_time_le axes_base hcomm hfault rfl rfl rfl rfl trivial w hw').1
    have h2 := tEnd_le_edges w hc hkn
    show (composeU axes_base familyGoal false (partsOf axes_base familyGoal)).time (idAlg axes_base hcomm) w ≤
      12 * instanceEdges w + 12
    omega
  · exact (id_time_le axes_base hcomm hfault rfl rfl rfl rfl trivial w (hadm w hw)).2
  · exact id_solves axes_base hcomm hfault rfl rfl rfl rfl trivial w (hadm w hw)

/-- **Row `crash_2`** ([Pattanayak2023Spite]): memory `O(k log (k + Δ))`, time
`O(min (m, k Δ))`, with at most one crash, over `model_crash`, exactly as generated. -/
theorem obligation_Pattanayak2023Spite_crash_2_iddfs :
    Claims.dispersion.obligation_Pattanayak2023Spite_crash_2 model_crash
      model_crash_assumptions := by
  have hcomm : axes_crash.communication ≠ .none := by decide
  have hknow : axes_crash.knowledge ≠ .boundN := by decide
  have hfault : axes_crash.faults = .none ∨ (axes_crash.faults = .crash ∧ axes_crash.crashes ≤ 1) :=
    Or.inr ⟨rfl, by decide⟩
  unfold Claims.dispersion.obligation_Pattanayak2023Spite_crash_2
  rw [show model_crash = composeTCounted axes_crash familyGoal false (partsOf axes_crash familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeTCounted axes_crash familyGoal false (partsOf axes_crash familyGoal)) .finite 0
      (idAlg axes_crash hcomm) w → (partsOf axes_crash familyGoal).instanceOk axes_crash w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨idAlg axes_crash hcomm, 0, ⟨⟨GraphFacts.oneDispInst, ?_⟩, trivial,
    ⟨100, fun w hw => ?_⟩, ⟨⟨19, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_crash rfl (Or.inl rfl)))
  · have hw' := hadm w hw
    have hc : w.H.Connected := hw'.2.2.2.2.2.2.1 trivial
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h1 := composeTCounted_bits_le axes_crash familyGoal false (partsOf axes_crash familyGoal)
      (idAlg axes_crash hcomm) w
    have h2 := id_bits_le axes_crash hcomm hfault rfl rfl rfl rfl trivial hknow w hw'
    have h3 := mem_le w hc hkn
    have h4 := log_mono_add w.team w.D
    show (composeTCounted axes_crash familyGoal false (partsOf axes_crash familyGoal)).bits (idAlg axes_crash hcomm) w ≤
      100 * (w.team * Nat.log2 (w.team + w.D)) + 100
    omega
  · have hw' := hadm w hw
    have hc : w.H.Connected := hw'.2.2.2.2.2.2.1 trivial
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h1 := (id_time_le axes_crash hcomm hfault rfl rfl rfl rfl trivial w hw').1
    have h2 := tEnd_le_min w hc hkn
    show (composeU axes_crash familyGoal false (partsOf axes_crash familyGoal)).time (idAlg axes_crash hcomm) w ≤
      19 * min (instanceEdges w) (w.team * w.D) + 19
    omega
  · exact (id_time_le axes_crash hcomm hfault rfl rfl rfl rfl trivial w (hadm w hw)).2
  · exact id_solves axes_crash hcomm hfault rfl rfl rfl rfl trivial w (hadm w hw)

#print axioms obligation_Kshemkalyani2019Efficient_base_1_iddfs
#print axioms obligation_Pattanayak2023Spite_crash_2_iddfs

end MobilityMatters.Survey.Dispersion.IDDFSRows
