module

public import MobilityMatters.Survey.Dispersion.Models.Directed
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Directed
public import MobilityMatters.Formalization.Claims.Dispersion.Directed
public import MobilityMatters.Survey.Dispersion.DirectedRows

@[expose] public section

/-!
# Directed dispersion (variant `directed`): the Ω(log k) memory row by the identifier charge

Hub task 419 (proof of the generated row; audit #204, accepted at commit `3441b343`, ruling R6;
task 360 extended to directed `lb_4`).

| Source | Lean name | Status |
|---|---|---|
| [Italiano2022Directed] Theorem 6 p. 5 (Ω(log k) bits for any deterministic algorithm; "k robots need k distinct IDs and at least log k bits"; memory counts the identifier) | `obligation_lb_Italiano2022Directed_directed_4` | PROVED (by the engine's identifier charge, see below) |
| non-vacuity: a program disperses on every admitted instance | `directed_4_not_vacuous` | PROVED |

**Where the bound comes from.**  The bound holds because the directed engine stores the
identifier: `dBits` (`Assemble/GraphAgents/DirectedCore.lean`, the memory definition, lines
170-172) adds `Nat.clog 2 (k + k²)` bits to the register bound of every program, with no
label-blind exemption (engine finding "identifier charge", #205 DM8; audit #204 M9 and R6).
Since `Nat.log2 k ≤ Nat.clog 2 k ≤ Nat.clog 2 (k + k²)`, every program, solving or not, is
charged at least `log₂ k` bits (`DirectedRows.log2_team_le_dBits`, the shared copy since
task 501).  This is the paper's own argument (Theorem 6, p. 5: k robots
need k distinct identifiers), read through the charge, and not a counting argument over the
registers.  The growth witnesses are the rooted directed cycles `cycleInst (2^N)`
(`Survey/Dispersion/DirectedRows.lean`), with team `2^N`, so they also lie in the paper's
class of rooted starts; the generated row carries no instance class.

**Declared deviations of audit #204 the proof relies on.**
* M9 / identifier charge (#205 DM8): the Ω(log k) bound is the charged identifier.
* GA-dir-mem: `Solves` carries a register guard (`∃ B, MemBound`, hub task 363); irrelevant to
  this lower bound (the charge applies to every program), and the non-vacuity witness `rotorProg`
  has a real `MemBound` (`rotor_solves_mem`).
* M2 (labels in `[0, k + k²)` for the paper's `[1, k^O(1)]`): fixes the size of the charge.

The obligation would hold vacuously if no program solved the problem; `directed_4_not_vacuous`
shows that the rotor program (`DirectedRows.rotorProg`, `rotor_solves`) disperses on every
admitted instance of `model_directed`.
-/

namespace MobilityMatters.Survey.Dispersion.RowsDirected

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedRows
open MobilityMatters.Survey.Dispersion.Models

/-- **Row `lb_directed_4`** ([Italiano2022Directed] Theorem 6): `Ω(log k)` bits, exactly as
generated, over `model_directed`.  By the identifier charge of the engine (see the module
docstring). -/
theorem obligation_lb_Italiano2022Directed_directed_4 :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_4 model_directed
      model_directed_assumptions := by
  intro alg _
  refine ⟨1, one_pos, fun N => ?_⟩
  have hk : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  refine ⟨cycleInst (2 ^ N) hk, cycleInst_ok _ hk, trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N)
    rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
  · have := log2_team_le_dBits parts_directed.communication.hHop alg (cycleInst (2 ^ N) hk)
    change Nat.log2 (cycleInst (2 ^ N) hk).team ≤
      1 * dBits parts_directed.communication.hHop alg (cycleInst (2 ^ N) hk) + 1
    omega

/-- **Non-vacuity**: the rotor program disperses on every admitted instance of
`model_directed`, so the hypothesis of the row is met by some program. -/
theorem directed_4_not_vacuous :
    ∃ u : model_directed.Algo, ∀ w, model_directed.admits u w → model_directed.Solves u w :=
  ⟨rotorProg, fun _ hw => rotor_solves_mem hw⟩

end MobilityMatters.Survey.Dispersion.RowsDirected
