module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridAsyncPerpetualPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeOblivious
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A2FreeWide
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A2FreeThin

@[expose] public section
/-!
# Perpetual grid exploration without chirality, visibility two (hub task 765)

Rows of the variant `grid_async_perpetual_phi2` of `exploration-luminous`, over
`model_grid_async_perpetual_phi2` (audit #241, accepted at `bbd064dc`).

| Source | Lean name | Status |
| --- | --- | --- |
| Bramas2026AsyncGrid, Table 1 p. 3, §4.2, Theorem 5 p. 13 | `obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi2_0` | PROVED over the generated model, with one program for every grid since hub task 1513 (GR3 fixed): the rule `A2F.snake` of `a2FreeWide` (#1112: own chirality-free bent-train rule, not the paper's figures, which were not machine-readable) from the start `A2F.startPos` (`stitchFree`), proved on every admitted grid (both sides ≥ 3, GR4). The thin-grid certificate `a2FreeThin` (#1113) is no longer used. |
| Bramas2023Chirality via Rauch2021Chirality, contribution p. 97 (Thm 1 p. 103 proves φ = 1 only) | `obligation_lb_Rauch2021Chirality_grid_async_perpetual_phi2_0` | NOT FORMALISED. No source proves it for φ = 2 (audit #241, item B), and the attempts posted on #765 failed. |
| Bramas2026AsyncGrid §3, Theorem 3 p. 8 | `obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_phi2_1` | STATED ONLY for the paper's Theorem 3 (rulings #442, #604). The line-based Lean proof (witness `threeOblivious`, a `1 × n` line) was retired with GR4 (hub task 375, 25 Nov 2026): the model now asks `3 ≤ a ∧ 3 ≤ b` (`GRID_EGO_FITS`), which excludes the line. Not booked; the paper's argument on grids with large sides is not formalised. |
| Survey colour optimality (Thm 5 + Thm 3) | `obligation_optimal_colours_grid_async_perpetual_phi2` | STATED ONLY: its upper half is the Theorem 5 proof above (#1112, #1113); its lower half is the Theorem 3 row, whose line-based proof was retired with GR4 (hub task 375). |

Declared deviations of audit #241 that the proofs rely on: the ASYNC scheduler is read as
fair rounds of atomic subsets (GR-async). An ASYNC algorithm is correct a fortiori, so the
upper bound only uses that the rounds are fair. Towers are allowed and edge exclusivity is
not modelled (GR-excl). Since hub task 1513 Compute does not read the sides (GR3 fixed):
`stitchFree` runs the single rule `A2F.snake` of the hub’s own chirality-free witness
`a2FreeWide` on every grid, and only the designated start reads the sides. Since hub task 375
the model asks `3 ≤ a ∧ 3 ≤ b` (GR4, `GRID_EGO_FITS`), the grids on which the rule is proved;
the line-based Theorem 3 proof, whose witness was a `1 × n` line, was retired.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualPhi2

open MobilityMatters.Common MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

noncomputable abbrev gridModel := model_grid_async_perpetual_phi2

/-- A `3 × 3` grid (the adversary's placement is not read: the start is designated): it meets
every instance condition of the grid variants (engine finding GR4, hub task #375). -/
def grid3 : GridRobotInstance :=
  ⟨3, 3, by decide, by decide, fun _ _ => (0, 0)⟩

/-- A team of three admits the `3 × 3` grid, with or without the source's instance condition
(`k ≤ a ∧ k ≤ b`, [Bramas2026AsyncGrid] §2 p.3; engine finding GR4, hub task #375). -/
private theorem grid3_admits (alg : gridModel.Algo) (hk : alg.1.team = 3) :
    gridModel.admits alg grid3 := by
  refine And.intro ?_ trivial
  first
    | trivial
    | exact And.intro ((Nat.le_of_eq hk).trans (by decide)) ((Nat.le_of_eq hk).trans (by decide))

def pointGrid : GridRobotInstance :=
  ⟨1, 1, by decide, by decide, fun _ _ => (0, 0)⟩

/-- The rule explores from the start without oriented frames (chirality-free `Explores`). -/
def FreeExplores {a b : ℕ} (start : Fin 3 → Fin a × Fin b) (rule : Rule 2) : Prop :=
  ∀ e : Execution (egoSystem a b 2 (Fin 2) 3)
      { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, rule v) },
    e.conf 0 = (fun i => ((start i, a2Lights i), 0)) →
    e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v

/-- The certificate of `a2FreeWide` (#1112) with its rule `A2F.snake` and start `A2F.startPos`
named (the proof of `a2FreeWide`, verbatim). -/
private theorem a2FreeMain (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    FreeExplores (A2F.startPos a b ha hb) A2F.snake := by
  intro e h0 hfair v T
  have hR0 : A2F.Real a b (A2F.s0 a) (e.conf 0) := by
    refine ⟨A2F.inv_s0 a b ha hb, fun i => ?_⟩
    rw [h0]
    exact ⟨A2F.gAx_nodeAt _ (A2F.posS_inG (A2F.inv_s0 a b ha hb) i), (A2F.colS_s0 a i).symm⟩
  have hv := A2F.inG_gAx v
  obtain ⟨n, hn, i, hi⟩ := A2F.coverage a b ha hb (gAx v).1 (gAx v).2 ⟨hv.1, hv.2.1⟩
    ⟨hv.2.2.1, hv.2.2.2⟩ T
  obtain ⟨t, ht, hRt⟩ := A2F.run 0 e (A2F.s0 a) hR0 hfair n
  refine ⟨t, by omega, i, gAx_injective _ _ ?_⟩
  rw [(hRt.2 i).1, hi]

/-- **One program for every grid** (GR3 fixed, hub task #1513): the rule `A2F.snake` on every
grid, from `A2F.startPos` on the grids with both sides at least three (the corner elsewhere); it
solves the task on every grid with both sides at least three. -/
private theorem stitchFree :
    ∃ alg : gridModel.Algo, alg.1.team = 3 ∧ alg.1.colours = 2 ∧
      ∀ w : GridRobotInstance, 3 ≤ w.a → 3 ≤ w.b →
        Assumptions.Model.Topology.GridEgo.task parts_grid_async_perpetual_phi2 alg.1 w := by
  classical
  let start : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Fin 3 → Fin a × Fin b := fun a b ha hb =>
    if h : 3 ≤ a ∧ 3 ≤ b then A2F.startPos a b h.1 h.2 else fun _ => (⟨0, ha⟩, ⟨0, hb⟩)
  let prog : EgoProgram 2 1 :=
    { robots := 3
      initPos := start
      init := 0
      initLight := 0
      startLights := a2Lights
      compute := fun _ v => (0, A2F.snake v)
      stopped := fun _ => False
      staysWhenStopped := fun _ _ h => h.elim }
  let alg : gridModel.Algo :=
    ⟨⟨2, 1, prog⟩, ⟨⟨by norm_num, rfl⟩, fun h => by cases h⟩⟩
  refine ⟨alg, rfl, rfl, ?_⟩
  intro w h3a h3b e hstart henv hs d hd v T
  have hgood : FreeExplores (start w.a w.b w.ha w.hb) A2F.snake := by
    simp only [start, dif_pos (And.intro h3a h3b)]
    exact a2FreeMain w.a w.b h3a h3b
  let localAlg : Algorithm (egoSystem w.a w.b 2 (Fin 2) 3) (Fin 1) :=
    { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, A2F.snake v) }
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

private theorem twoColourSolver :
    ∃ alg : gridModel.Algo, alg.1.team = 3 ∧ alg.1.colours = 2 ∧
      ∀ w : GridRobotInstance, 3 ≤ w.a → 3 ≤ w.b → gridModel.Solves alg w := by
  obtain ⟨alg, hk, hc, solves⟩ := stitchFree
  exact ⟨alg, hk, hc, solves⟩

/-- Solving without chirality implies solving with it: the frames are less constrained. -/
private theorem task_of_free (alg : EgoAlgorithm) (w : GridRobotInstance)
    (h : Assumptions.Model.Topology.GridEgo.task parts_grid_async_perpetual_phi2 alg w) :
    Assumptions.Model.Topology.GridEgo.task parts_grid_async_perpetual_chirality_phi2 alg w :=
  fun e h0 henv hs => h e h0 ⟨fun _ _ hc => hc.elim, henv.2⟩ hs

/-- Bramas2026AsyncGrid Theorem 5 (A2), generated form: three robots, two colours. -/
theorem obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi2_0 :
    Claims.exploration_luminous.obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi2_0
      model_grid_async_perpetual_phi2 model_grid_async_perpetual_phi2_assumptions := by
  obtain ⟨alg, hk, hc, solves⟩ := twoColourSolver
  refine ⟨alg, fun _ => ?_, fun _ => ?_, trivial, trivial, ⟨grid3, grid3_admits alg hk⟩,
    fun w hw => solves w ?_ ?_⟩
  · show alg.1.team ≤ 3
    omega
  · show alg.1.colours ≤ 2
    omega
  · have h := hw.1
    change alg.1.team ≤ w.a ∧ alg.1.team ≤ w.b at h
    omega
  · have h := hw.1
    change alg.1.team ≤ w.a ∧ alg.1.team ≤ w.b at h
    omega

end MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualPhi2
