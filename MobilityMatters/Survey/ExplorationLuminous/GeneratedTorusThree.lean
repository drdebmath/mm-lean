module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusLower
public import MobilityMatters.Theorems.TorusThreeEvery

@[expose] public section

/-!
# Three robots on the torus rows with `φ = 2`, over the generated models

The algorithm **A₂** of [Darwich2023Torus] (Section 6.2: three robots, three colours, no
chirality, designed for `φ = 1`; its rule reads only the four neighbours) explores every torus
with sides at least `2 · 3 + 1 = 7` perpetually, with exclusivity, in the torus model with
`φ = 2` (`Assemble/LuminousTorus.lean`), without chirality and with chirality
(`Theorems/TorusThreeEvery.lean`, `a2_solves`).  With the lower bound of
`GeneratedTorusLower` (two robots, any number of colours, fail on some admitted torus) this
settles the agent complexity of both variants.

| obligation | theorem |
|---|---|
| `optimal_agents_torus_fsync_perpetual_phi2` (`AgentComplexityIs M 3`) | `optimal_agents_phi2` |
| `optimal_agents_torus_fsync_perpetual_chirality_phi2` (`AgentComplexityIs M 3`) | `optimal_agents_chirality_phi2` |
| `Darwich2023Torus_torus_fsync_perpetual_phi2_0` (at most 3 robots, at most 3 colours) | `result_A2_phi2` |

Not covered here: `Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0` (three robots with
**two** colours, the paper's `A₁`) and the colour rows (`lb_..._chirality_phi2_1`,
`optimal_colours_..._chirality_phi2`: three oblivious robots fail, the paper's Theorem 2).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusThree

open MobilityMatters.Formalization MobilityMatters.Assemble.LuminousTorus
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Theorems.TorusThreeLocal MobilityMatters.Theorems.TorusThreeEvery

lemma a2_admitted {C R : ℕ} (h : 2 * a2Algo.robots + 1 ≤ C ∧ 2 * a2Algo.robots + 1 ≤ R) :
    7 ≤ C ∧ 7 ≤ R := h

/-- **A₂ explores every torus that it admits**, without chirality. -/
theorem a2_meets_phi2 : ∀ w, model_torus_fsync_perpetual_phi2.admits a2Algo w →
    model_torus_fsync_perpetual_phi2.Solves a2Algo w := fun w hw =>
  a2_solves allFrames (Or.inl rfl) w.1.1 w.1.2 (a2_admitted hw).1 (a2_admitted hw).2

/-- **A₂ explores every torus that it admits**, with chirality. -/
theorem a2_meets_chirality_phi2 : ∀ w, model_torus_fsync_perpetual_chirality_phi2.admits a2Algo w →
    model_torus_fsync_perpetual_chirality_phi2.Solves a2Algo w := fun w hw =>
  a2_solves rotFrames (Or.inr rfl) w.1.1 w.1.2 (a2_admitted hw).1 (a2_admitted hw).2

/-- **`torus-fsync-perpetual-phi2`: the agent complexity is three — PROVED over the generated
model.**  Upper half: A₂ (three robots) explores every admitted torus; lower half: two robots,
any number of colours, fail on some admitted torus (`GeneratedTorusLower.three_le_agents_phi2`). -/
theorem optimal_agents_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_torus_fsync_perpetual_phi2
      model_torus_fsync_perpetual_phi2 model_torus_fsync_perpetual_phi2_assumptions :=
  ⟨⟨a2Algo, le_refl 3, ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, a2_meets_phi2⟩, GeneratedTorusLower.three_le_agents_phi2⟩

/-- **`torus-fsync-perpetual-chirality-phi2`: the agent complexity is three — PROVED over the
generated model** (the adversary's frames are the four rotations). -/
theorem optimal_agents_chirality_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_torus_fsync_perpetual_chirality_phi2
      model_torus_fsync_perpetual_chirality_phi2
      model_torus_fsync_perpetual_chirality_phi2_assumptions :=
  ⟨⟨a2Algo, le_refl 3, ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, a2_meets_chirality_phi2⟩, GeneratedTorusLower.three_le_agents_chirality_phi2⟩

/-- **[Darwich2023Torus], `torus-fsync-perpetual-phi2`: three robots with three colours explore
every torus perpetually without chirality — PROVED over the generated model** (the paper's
`A₂`, designed for `φ = 1`, run in the model with `φ = 2`: its rule reads only the four
neighbours). -/
theorem result_A2_phi2 :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_0
      model_torus_fsync_perpetual_phi2 model_torus_fsync_perpetual_phi2_assumptions :=
  ⟨a2Algo, fun _ => le_refl 3, fun _ => le_refl 3, trivial, trivial, ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, a2_meets_phi2⟩

end MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusThree

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusThree.optimal_agents_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusThree.optimal_agents_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusThree.result_A2_phi2
