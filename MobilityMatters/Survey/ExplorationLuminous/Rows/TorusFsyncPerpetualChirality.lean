module

public import MobilityMatters.Theorems.TorusPhi1Reduction
public import MobilityMatters.Theorems.TorusChiralPhi1Every
public import MobilityMatters.Theorems.TorusThreeOneColourFail
public import MobilityMatters.Survey.ExplorationLuminous.Models.TorusFsyncPerpetualChirality
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TorusFsyncPerpetualChirality
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualChirality

@[expose] public section

/-!
# `torus-fsync-perpetual-chirality`: the colour optimality row, over the generated model

The variant "Tori, FSYNC, perpetual, chirality, `φ = 1`" of the family `exploration-luminous`,
generated on the torus model of [Darwich2023Torus] with `φ = 1`
(`Assemble/LuminousTorusPhi1.lean`; the four rotations as frames, FSYNC, exclusivity, a
designated start; an algorithm of `k` robots admits the tori with sides `≥ k + 1`).

| source | Lean name | status |
|---|---|---|
| [Darwich2023Torus] Thm 2 and §6.1 ("by Theorem 2, A₁ is also optimal w.r.t. the number of colors"), §8: three robots, two colours are optimal with chirality | `obligation_optimal_colours_torus_fsync_perpetual_chirality` | PROVED (row RESTATED to the source's scope, see below) |

**Declared deviation the proof relies on (audit #251, coordinator ruling of 22 Nov 2026).**
The row was RESTATED to the source's scope before it was proved: three-robot teams,
`Claim M (exact 3) (atMost 2) ∧ QuestionOn M True (exact 3) (atMost 1)` (CHANGED_BY_DESIGN,
`NOTE_TEAM_OVERRIDE` of `scripts/formalize.py`). The all-teams `ColourComplexityIs M 2` is not
stated by the source; it is open in Lean, not refuted.

* **Upper half** (three robots, two colours explore every admitted torus): the witness is the
  search-found algorithm `c112` (three robots, two colours), not the paper's `A₁`; it explores
  every torus with sides `≥ 4 = 3 + 1`, which are exactly the tori it admits
  (`Theorems/TorusChiralPhi1Every.lean`, `c112_solves`).
* **Lower half** (no three one-colour robots explore every admitted torus): Theorem 2 of the
  paper at `φ = 2` (`Theorems/TorusThreeOneColourFail.lean`, `three_one_colour_fail`, the
  `bigN × bigN` torus, with chirality), carried to `φ = 1` by `Theorems/TorusPhi1Reduction.lean`
  (`solves_lift`: the `φ = 1` adversary can give every frame the `φ = 2` adversary can).
  The `bigN × bigN` torus is admitted by every three-robot algorithm.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsTorusFsyncPerpetualChirality

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousTorus (rotFrames TorusWorld)
open MobilityMatters.Assemble.LuminousTorusPhi1 (TorusAlgo SolvesTorus)
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Theorems.TorusPhi1Reduction (lift solves_lift compat_rot)
open MobilityMatters.Theorems.TorusThreeOneColourFail (bigN)
open MobilityMatters.Theorems.TorusChiralPhi1Local (c112Algo)
open MobilityMatters.Theorems.TorusChiralPhi1Every (c112_solves)

/-- The `bigN × bigN` torus. -/
def wBig : TorusWorld := ⟨(bigN, bigN), by unfold bigN; norm_num, by unfold bigN; norm_num⟩

/-- **c112 explores every torus it admits** (sides `≥ 4`), with chirality. -/
theorem c112_meets : ∀ w, model_torus_fsync_perpetual_chirality.admits c112Algo w →
    model_torus_fsync_perpetual_chirality.Solves c112Algo w := fun w hw =>
  c112_solves w.1.1 w.1.2 hw.1 hw.2

/-- **Three one-colour robots fail at `φ = 1` with chirality** (Theorem 2 of the paper, through
the `φ = 1 → φ = 2` reduction). -/
theorem three_one_colour_fail_phi1 (alg : TorusAlgo) (hr : alg.robots = 3)
    (hc : alg.colours ≤ 1) : ¬ SolvesTorus rotFrames alg bigN bigN := fun h =>
  MobilityMatters.Theorems.TorusThreeOneColourFail.three_one_colour_fail (lift rotFrames alg) hr
    hc (solves_lift compat_rot alg _ _ h)

/-- **[Darwich2023Torus] Thm 2, §6.1, `torus-fsync-perpetual-chirality`: for three robots, two
colours are optimal — PROVED over the generated model** (row restated to three-robot teams by
audit #251). -/
theorem obligation_optimal_colours_torus_fsync_perpetual_chirality :
    Claims.exploration_luminous.obligation_optimal_colours_torus_fsync_perpetual_chirality
      model_torus_fsync_perpetual_chirality model_torus_fsync_perpetual_chirality_assumptions := by
  refine ⟨⟨c112Algo, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, c112_meets⟩, ?_⟩
  rintro ⟨alg, ha, hc, -, -, -, hall⟩
  have hr : alg.robots = 3 := ha wBig
  have hk : alg.colours ≤ 1 := hc wBig
  have hadm : model_torus_fsync_perpetual_chirality.admits alg wBig := by
    show alg.robots + 1 ≤ bigN ∧ alg.robots + 1 ≤ bigN
    rw [hr]; unfold bigN; norm_num
  exact three_one_colour_fail_phi1 alg hr hk (hall wBig hadm trivial)

end MobilityMatters.Survey.ExplorationLuminous.RowsTorusFsyncPerpetualChirality
