module

public import MobilityMatters.Theorems.TorusChiralTwoEvery
public import MobilityMatters.Survey.ExplorationLuminous.Models.TorusFsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TorusFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# Three robots with two colours on the torus with chirality and `φ = 2`, over the generated model

The algorithm **c121** (three robots, two colours, chirality; `Theorems/TorusChiralTwoLocal.lean`)
explores every torus with sides at least `2 · 3 + 1 = 7` perpetually, with exclusivity, in the
torus model with `φ = 2` and the four rotations as frames (`Assemble/LuminousTorus.lean`,
`assembleChirality`; `Theorems/TorusChiralTwoEvery.lean`, `c121_solves`).

c121 is **not** the paper's `A₁` (three robots, two colours, chirality, designed for `φ = 1`):
it is an algorithm found by the exhaustive search of `search/torus` (`chiral_found.log`), whose
rule reads only the four neighbours of the canonical view.  The claim of the row asks for some
algorithm within the bounds, so any witness discharges it.

| obligation | theorem |
|---|---|
| `Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0` (at most 3 robots, at most 2 colours) | `result_A1_chirality_phi2` |
| `optimal_colours_torus_fsync_perpetual_chirality_phi2`, first conjunct (3 robots, at most 2 colours) | `optimal_colours_chirality_phi2_upper` |

The second conjunct of `optimal_colours_...` (three robots with one colour fail: the paper's
Theorem 2, the row `lb_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1`) is not proved
here.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusChiralTwo

open MobilityMatters.Formalization MobilityMatters.Assemble.LuminousTorus
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Theorems.TorusChiralTwoLocal MobilityMatters.Theorems.TorusChiralTwoEvery

lemma c121_admitted {C R : ℕ} (h : 2 * c121Algo.robots + 1 ≤ C ∧ 2 * c121Algo.robots + 1 ≤ R) :
    7 ≤ C ∧ 7 ≤ R := h

/-- **c121 explores every torus that it admits**, with chirality. -/
theorem c121_meets_chirality_phi2 :
    ∀ w, model_torus_fsync_perpetual_chirality_phi2.admits c121Algo w →
      model_torus_fsync_perpetual_chirality_phi2.Solves c121Algo w := fun w hw =>
  c121_solves w.1.1 w.1.2 (c121_admitted hw).1 (c121_admitted hw).2

/-- **[Darwich2023Torus], `torus-fsync-perpetual-chirality-phi2`: three robots with two colours
explore every torus perpetually with chirality — PROVED over the generated model.**  The
witness is c121 (search-found, not the paper's `A₁`), on every admitted torus (sides `≥ 7`). -/
theorem result_A1_chirality_phi2 :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0
      model_torus_fsync_perpetual_chirality_phi2
      model_torus_fsync_perpetual_chirality_phi2_assumptions :=
  ⟨c121Algo, fun _ => le_refl 3, fun _ => le_refl 2, trivial, trivial, ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, c121_meets_chirality_phi2⟩

/-- **The upper half of `optimal_colours_torus_fsync_perpetual_chirality_phi2`**: a team of
exactly three robots with at most two colours explores every admitted torus (c121). -/
theorem optimal_colours_chirality_phi2_upper :
    Claim model_torus_fsync_perpetual_chirality_phi2 (Bound.exact 3) (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite :=
  ⟨c121Algo, fun _ => rfl, fun _ => le_refl 2, trivial, trivial, ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, c121_meets_chirality_phi2⟩

end MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusChiralTwo

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusChiralTwo.result_A1_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusChiralTwo.optimal_colours_chirality_phi2_upper
