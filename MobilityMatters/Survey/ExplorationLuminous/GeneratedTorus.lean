module

public import MobilityMatters.Theorems.TorusQ4Every
public import MobilityMatters.Survey.ExplorationLuminous.Models.TorusFsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.TorusFsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TorusFsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TorusFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# The torus rows of `exploration-luminous` with `φ = 2`, over the generated models

Since 5 Nov 2026 the generated models of `torus-fsync-perpetual-phi2` and
`torus-fsync-perpetual-chirality-phi2` are the torus model of [Darwich2023Torus]
(`Assemble/LuminousTorus.lean`): every `C × R` torus (`C, R ≥ 3`; an algorithm of `k` robots
admits the tori whose sides are at least `2k + 1`), every team, every number of colours, every rule
table on the canonical `φ = 2` views (the colours on the twelve nodes within distance two, opacity),
no chirality (the eight frames, self-inconsistent) or chirality (the four rotations), FSYNC,
exclusivity (no collision, no swap), perpetual exploration, a designated start.

| obligation | theorem |
|---|---|
| `Darwich2023Torus_torus_fsync_perpetual_phi2_1`: at most 5 robots, 1 colour | `result_phi2` |
| `Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1`: at most 4 robots, 1 colour | `result_chirality_phi2` |
| `open_torus_fsync_perpetual_phi2_exploration_luminous_0` (four oblivious robots?) | `open_phi2_answered` (the answer is yes) |

The witness is the algorithm **Q4** of the report `proof/torus-four-oblivious-phi2.md` (four
oblivious robots), proved on every torus with sides at least nine
(`Theorems/TorusQ4Every.lean`, `q4_solves`); this replaces the machine check of the `9 × 9` torus
alone.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedTorus

open MobilityMatters.Survey.ExplorationLuminous.Models

/-- **[Darwich2023Torus], `torus-fsync-perpetual-phi2`: at most five oblivious robots explore
every torus perpetually without chirality — PROVED over the generated model** (four robots
suffice: Q4, on every admitted torus). -/
theorem result_phi2 :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_1
      model_torus_fsync_perpetual_phi2 model_torus_fsync_perpetual_phi2_assumptions :=
  MobilityMatters.Theorems.TorusQ4Every.result_torus_fsync_perpetual_phi2

/-- **[Darwich2023Torus], `torus-fsync-perpetual-chirality-phi2`: four oblivious robots explore
every torus perpetually with chirality — PROVED over the generated model** (Q4; the adversary's
frames are the four rotations). -/
theorem result_chirality_phi2 :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1
      model_torus_fsync_perpetual_chirality_phi2
      model_torus_fsync_perpetual_chirality_phi2_assumptions :=
  MobilityMatters.Theorems.TorusQ4Every.result_torus_fsync_perpetual_chirality_phi2

/-- **The open question of `torus-fsync-perpetual-phi2` is answered (yes)** over the generated
model: four oblivious robots explore every admitted torus perpetually without chirality, so its
formal statement (no algorithm with at most four robots does) is false. -/
theorem open_phi2_answered :
    ¬ Claims.exploration_luminous.open_torus_fsync_perpetual_phi2_exploration_luminous_0
      model_torus_fsync_perpetual_phi2 model_torus_fsync_perpetual_phi2_assumptions :=
  MobilityMatters.Theorems.TorusQ4Every.open_torus_fsync_perpetual_phi2_refuted

#print axioms result_phi2
#print axioms result_chirality_phi2
#print axioms open_phi2_answered

end MobilityMatters.Survey.ExplorationLuminous.GeneratedTorus
