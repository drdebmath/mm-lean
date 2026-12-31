module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualPhi3
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridAsyncPerpetualPhi3
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncPerpetualPhi3
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.GridAsyncPerpetualPhi3
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3.A3FreeWide
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3.A3Uniform

@[expose] public section
/-!
# Perpetual grid exploration without chirality, visibility three (hub task 766)

Rows of the variant `grid_async_perpetual_phi3` of `exploration-luminous`, over
`model_grid_async_perpetual_phi3` (audit #241, accepted at `bbd064dc`).

| Source | Lean name | Status |
| --- | --- | --- |
| Bramas2026AsyncGrid, Table 1 p. 3, §4.3, Theorem 6 pp. 13-14 (A3) | `obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi3_0` | PROVED over the generated model by our own rule `A3U.merged` of `GridAsyncPhi3.a3Uniform` (hub task 3118), not the printed algorithm: one rule for every grid with both sides at least three; only the designated start reads the sides (GR3, hub task 1513). The older per-grid result is kept as `obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi3_0_perGrid`. |
| Rauch2021Chirality, contribution p. 97 (Thm 1 p. 103 proves φ = 1 only) | `obligation_lb_Rauch2021Chirality_grid_async_perpetual_phi3_0` | NOT FORMALISED. No source proves the two-robot impossibility for φ = 3 (audit #241, ruling I); the attempts posted on #766 (pipeline lane 1, 24 Nov; worker-9, 25 Nov) found no proof. |
| Survey colour optimality (Thm 6; lights need at least one colour) | `obligation_optimal_colours_grid_async_perpetual_phi3` | PROVED: the upper half is the row above; the lower half is `colours_lower` (the memory `lights` admits only `1 ≤ colours`, `Memory/Lights.lean` l. 21), so it holds by the definition of the model. |

Declared deviations of audit #241 that the proofs rely on: the ASYNC scheduler is read as fair
rounds of atomic subsets (GR-async), so the upper bound certifies fair SSYNC runs only. Towers
are allowed and edge exclusivity is not modelled (GR-excl). Since hub task 1513 Compute does not
read the sides (GR3 fixed). `stitchUniformA3` turns the one rule of `a3Uniform` into a program of
the model: the rule reads only the view (a tour on views that fit a 3 × 3 box, a train otherwise),
and the start reads the sides. The rows cover the grids with both sides at least three (GR4,
`fits`, hub task 375). The program is not the printed one of the source.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualPhi3

open MobilityMatters.Common MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3

noncomputable abbrev gridModel := model_grid_async_perpetual_phi3

/-- **Per-grid form of Bramas2026AsyncGrid Theorem 6** (not the row; GR3, hub task #1513): on
every grid with both sides at least three there are a designated start and a one-colour rule of
three robots that explores perpetually under every fair atomic scheduler and every choice of frames
(`GridAsyncPhi3.a3FreeWide`, subtask #1836).  The rule depends on the grid. -/
theorem obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi3_0_perGrid (a b : ℕ)
    (h : 3 ≤ a ∧ 3 ≤ b) :
    ∃ (start : Fin 3 → Fin a × Fin b) (rule : Rule1),
      ∀ e : Execution (egoSystem a b 3 (Fin 1) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (0 : Fin 1)), 0)) →
        e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v :=
  a3FreeWide a b h

/-- The lower half of the colour optimality row: every algorithm of the model has at least one
colour (the memory `lights`). -/
theorem colours_lower (alg : gridModel.Algo) : 1 ≤ alg.1.colours :=
  alg.2.1.1

/-- A `3 × 3` grid (the adversary's placement is not read: the start is designated). -/
def grid3 : GridRobotInstance :=
  ⟨3, 3, by decide, by decide, fun _ _ => (0, 0)⟩

/-- A team of three admits the `3 × 3` grid. -/
private theorem grid3_admits (alg : gridModel.Algo) (hk : alg.1.team = 3) : gridModel.admits alg grid3 :=
  ⟨⟨(Nat.le_of_eq hk).trans (by decide), (Nat.le_of_eq hk).trans (by decide)⟩, trivial⟩

/-- **One program for every grid** (GR3): the rule of `a3Uniform` on every grid, from its
designated start on the grids with both sides at least three (the corner elsewhere). -/
private theorem stitchUniformA3 :
    ∃ alg : gridModel.Algo, alg.1.team = 3 ∧ alg.1.colours = 1 ∧
      ∀ w : GridRobotInstance, gridModel.admits alg w → gridModel.Solves alg w := by
  classical
  obtain ⟨rule, cert⟩ := a3Uniform
  let start : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Fin 3 → Fin a × Fin b := fun a b ha hb =>
    if h : 3 ≤ a ∧ 3 ≤ b then Classical.choose (cert a b h.1 h.2) else fun _ => (⟨0, ha⟩, ⟨0, hb⟩)
  let prog : EgoProgram 1 1 :=
    { robots := 3
      initPos := start
      init := 0
      initLight := 0
      startLights := fun _ => 0
      compute := fun _ v => (0, rule v)
      stopped := fun _ => False
      staysWhenStopped := fun _ _ h => h.elim }
  let alg : gridModel.Algo :=
    ⟨⟨1, 1, prog⟩, ⟨⟨le_refl 1, rfl⟩, fun h => by cases h⟩⟩
  refine ⟨alg, rfl, rfl, ?_⟩
  intro w hw e hstart henv hs d hd v T
  have hfit : 3 ≤ w.a ∧ 3 ≤ w.b := hw.1
  have hgood : ∀ e : Execution (egoSystem w.a w.b 3 (Fin 1) 3)
      { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) },
      e.conf 0 = (fun i => ((start w.a w.b w.ha w.hb i, (0 : Fin 1)), 0)) →
      e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v := by
    simp only [start, dite_eq_left hfit]
    exact Classical.choose_spec (cert w.a w.b hfit.1 hfit.2)
  let localAlg : Algorithm (egoSystem w.a w.b 3 (Fin 1) 3) (Fin 1) :=
    { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) }
  let run : Execution _ localAlg :=
    { conf := e.conf
      sched := e.sched
      adv := e.adv
      step_eq := fun t => by
        funext i
        exact henv.2.2.1 t i }
  obtain ⟨t, ht, i, hi⟩ := hgood run hstart hs.1 v T
  change AtMostFaulty 0 d.crashed at hd
  have hempty := (Set.ncard_eq_zero hd.1).mp (Nat.le_zero.mp hd.2)
  exact ⟨t, ht, i, Or.inl (hempty ▸ Set.notMem_empty i), hi⟩

/-- **Bramas2026AsyncGrid Theorem 6**, the generated row: three robots, one colour, by our own
uniform rule. -/
theorem obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi3_0 :
    Claims.exploration_luminous.obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi3_0_at_model := by
  obtain ⟨alg, hk, hc, solves⟩ := stitchUniformA3
  exact ⟨alg, fun _ => hk.le, fun _ => hc.le, trivial, trivial, ⟨grid3, grid3_admits alg hk⟩, solves⟩

/-- The colour complexity is one: the rule above uses one colour, and the memory `lights` asks
for at least one. -/
theorem obligation_optimal_colours_grid_async_perpetual_phi3 :
    Claims.exploration_luminous.obligation_optimal_colours_grid_async_perpetual_phi3_at_model := by
  obtain ⟨alg, hk, hc, solves⟩ := stitchUniformA3
  exact ⟨⟨alg, hc.le, ⟨grid3, grid3_admits alg hk⟩, solves⟩, fun alg' _ => colours_lower alg'⟩

end MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualPhi3
