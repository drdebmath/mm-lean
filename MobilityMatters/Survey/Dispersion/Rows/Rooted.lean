module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Rooted
public import MobilityMatters.Formalization.Claims.Dispersion.Rooted
public import MobilityMatters.Survey.Dispersion.CoverDFSBounds

@[expose] public section

/-!
# Rooted dispersion: the [Sudo2024NearLinear] row over `model_rooted` (hub task 421)

The variant `rooted` of the family `dispersion` (audit: hub task 213, accepted at `3d39697b`).
The row is proved **exactly as generated**, over the generated model `model_rooted`
(`composeTCounted axes_rooted familyGoal false parts_rooted`):

| source | Lean name | status |
|---|---|---|
| [Sudo2024NearLinear] Thm 1 p. 9: rooted dispersion, `O(log (k + Δ))` bits, `O(k log min (k, Δ))` rounds | `obligation_Sudo2024NearLinear_rooted_1` | PROVED (by a bridge, see below) |

**How it is proved.** The bound is met by a *faster* program than the source's: the cover DFS
`CoverDFS.coverProgram` (the program of the row `rooted_2`, [Kshemkalyani2025Almost] Thm 6.1,
whose bounds are in the lemma file `CoverDFSBounds`, namespace `CoverDFSRows`), which disperses
every admitted instance within `48 k + 12` rounds (`CoverDFSRows.cover_time`) with at most `65
log₂ (k + D) + 260` bits before the identifier charge (`CoverDFSRows.cover_bits`; with the charge
`⌈log₂ k⌉`, at most `261 log₂ (k + D) + 261`). Linear time is `O(k log min (k, D))`: when `min (k,
D) ≥ 2`, `k ≤ k log₂ min (k, D)`; when `k ≤ 2` the time is a constant; and when `D ≤ 1` a
connected instance has at most two nodes (`GraphFacts.n_le_two`), so `k ≤ n ≤ 2` (`team_le_log`).
Constant: time `≤ 120 · k log₂ min (k, D) + 120`. The file imports only the variant's model,
assumptions and claims files and the lemma files `CoverDFSBounds` and `GraphFacts` (`n_le_two`,
the one-node instance); it imports no row's proof file. [Sudo2024NearLinear]'s own algorithm (the
probing DFS) is **not** formalised; the row is proved because its bound is implied by the
linear-time bound, not by the source's argument.

**Declared readings of the audit (#213) the proof relies on.**
* *Degree bound D* (graph-agent finding "degree bound D"): `M.degree w` is the adversary's
  bound `D ≥ Δ`, so `min (k, D) ≥ min (k, Δ)` and the row is weaker than the source's; the
  value `log₂ min (k, D) = 0` at `k = 1` or `D = 1` is absorbed by the additive constant of
  `Bound.bigO` (`Framework/Core.lean`), as the model's docstring records.
* *Identifier charge*: the memory counts `⌈log₂ k⌉` bits for the label (`composeTCounted`),
  as [Sudo2024NearLinear] p. 6 counts `log₂ idmax`; the label space is `[0, k)`, narrower
  than the source's `poly(k)` (declared, upper rows easier).
* *Stabilisation time*: the time is the least round from which the configuration is
  dispersed and frozen, [Sudo2024NearLinear]'s legitimate configuration (Def. 1 p. 6); the
  source's termination (Appendix A p. 23) is not read.
* *Knowledge*: one uniform program without `n, m, k` or `idmax` (the source assumes
  `idmax = poly(k)`, used only to store the identifier): the row is stronger than its source
  in this respect.
* The cover DFS uses no write into a co-located agent's memory (finding N1); it reads the
  lights of co-located agents, as the engine's view allows (finding E4).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.RowsRooted

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.CoverDFSRows

/-- `k ≤ 2 (k · log₂ min (k, D)) + 2` whenever `k ≤ 2` or `min (k, D) ≥ 2`. -/
private theorem team_le_log (k D : ℕ) (h : k ≤ 2 ∨ 2 ≤ min k D) :
    k ≤ 2 * (k * Nat.log2 (min k D)) + 2 := by
  rcases h with h | h
  · omega
  · have h1 : 1 ≤ Nat.log2 (min k D) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by norm_num) (by simpa using h)
    have : k ≤ k * Nat.log2 (min k D) := Nat.le_mul_of_pos_right k h1
    omega

/-- **Row `rooted_1`** ([Sudo2024NearLinear] Thm 1 p. 9), exactly as generated: one uniform
program disperses every admitted instance of `model_rooted` with `O(log (k + D))` bits within
`O(k log min (k, D))` rounds.  The program is the cover DFS (time `48 k + 12`). -/
theorem obligation_Sudo2024NearLinear_rooted_1 :
    Claims.dispersion.obligation_Sudo2024NearLinear_rooted_1 model_rooted
      model_rooted_assumptions := by
  have hcomm : axes_rooted.communication ≠ .none := by decide
  unfold Claims.dispersion.obligation_Sudo2024NearLinear_rooted_1
  rw [show model_rooted = composeTCounted axes_rooted familyGoal false
    (partsOf axes_rooted familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeU axes_rooted familyGoal false (partsOf axes_rooted familyGoal))
      .finite 0
      (coverAlg axes_rooted hcomm) w → (partsOf axes_rooted familyGoal).instanceOk axes_rooted w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨coverAlg axes_rooted hcomm, 0, ⟨GraphFacts.oneDispInst, ?_⟩, trivial, ?_,
    ⟨⟨120, fun w hw => ?_⟩, fun w hw =>
      (cover_time axes_rooted hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)).2⟩, ?_⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_rooted rfl (Or.inl rfl)))
  · -- memory: the cover DFS's bound plus the identifier charge
    refine ⟨261, fun w hw => ?_⟩
    show (composeTCounted axes_rooted familyGoal false (partsOf axes_rooted familyGoal)).bits
      (coverAlg axes_rooted hcomm) w ≤
      261 * Nat.log2 (w.team + w.D) + 261
    have := cover_bits axes_rooted hcomm rfl rfl rfl rfl rfl trivial (by decide) w (hadm w hw)
    have h2 := composeTCounted_bits_le axes_rooted familyGoal false (partsOf axes_rooted familyGoal)
      (coverAlg axes_rooted hcomm) w
    have h3 := clog_le_log2_add w.team w.D
    omega
  · -- time: `48 k + 12 ≤ 120 k log₂ min (k, D) + 120`
    have hw' := hadm w hw
    have hc : w.H.Connected := hw'.2.2.2.2.2.2.1 trivial
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have ht := (cover_time axes_rooted hcomm rfl rfl rfl rfl rfl trivial w hw').1
    have hk : w.team ≤ 2 * (w.team * Nat.log2 (min w.team w.D)) + 2 := by
      apply team_le_log
      by_cases hD : w.D ≤ 1
      · have := GraphFacts.n_le_two w hc hD
        omega
      · by_cases h2 : w.team ≤ 2
        · exact Or.inl h2
        · exact Or.inr (le_min (by omega) (by omega))
    show (composeU axes_rooted familyGoal false (partsOf axes_rooted familyGoal)).time
      (coverAlg axes_rooted hcomm) w ≤ 120 * (w.team * Nat.log2 (min w.team w.D)) + 120
    omega
  · intro w hw
    exact cover_solves axes_rooted hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)

end MobilityMatters.Survey.Dispersion.RowsRooted
