module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# An exploration certificate and the uniform program it gives
Shared interface for the sequential algorithms of Bramas2026AsyncGrid, §4.  `stitchUniform`
(hub task #1513, GR3) replaces the per-grid `stitch` of hub task #442: the program has one rule for
every grid, and only the designated start reads the sides.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-- The light is the robot's only memory. -/
abbrev Rule (c : ℕ) :=
  HopView (ℤ × ℤ) (Fin c) → Fin c × RobotAct (ℤ × ℤ)

/-- The rule works from the designated placement under every fair atomic
scheduler and every choice of rotational frames. -/
def Explores {a b k c : ℕ} (lights : Fin k → Fin c) (defaultLight : Fin c)
    (start : Fin k → Fin a × Fin b) (rule : Rule c) : Prop :=
  ∀ e : Execution (egoSystem a b 2 (Fin c) k)
      { init := (0 : Fin 1), initLight := defaultLight, compute := fun _ v => (0, rule v) },
    e.conf 0 = (fun i => ((start i, lights i), 0)) →
    e.sched.Fair → (∀ t i, (e.adv t i).Oriented) →
    ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v

/-- The designated start of A2 has two A-coloured robots and one B-coloured robot. -/
def a2Lights (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0

open MobilityMatters.Assemble.GridEgo MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- **One rule for every grid** (GR3 fixed, hub task #1513): a single rule `rule`, with a
designated start on each grid with both sides at least `k` (the instance condition of
[Bramas2026AsyncGrid] §2 p. 3, `GRID_EGO_FITS`) from which it explores, gives one algorithm of the
generated model whose compute is `rule` on every grid; it solves the task on every grid it admits.
Only the start (`initPos`) reads the sides; on the grids the model does not admit it is the corner. -/
theorem stitchUniform {k c : ℕ} (lights : Fin k → Fin c) (defaultLight : Fin c) (rule : Rule c)
    (cert : ∀ a b : ℕ, k ≤ a → k ≤ b →
      ∃ start : Fin k → Fin a × Fin b, Explores lights defaultLight start rule) :
    ∃ alg : model_grid_async_perpetual_chirality_phi2.Algo,
      alg.1.team = k ∧ alg.1.colours = c ∧
      ∀ w : GridRobotInstance, k ≤ w.a → k ≤ w.b →
        Assumptions.Model.Topology.GridEgo.task parts_grid_async_perpetual_chirality_phi2 alg.1 w := by
  classical
  let start : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Fin k → Fin a × Fin b := fun a b ha hb =>
    if h : k ≤ a ∧ k ≤ b then Classical.choose (cert a b h.1 h.2) else fun _ => (⟨0, ha⟩, ⟨0, hb⟩)
  let prog : EgoProgram c 1 :=
    { robots := k
      initPos := start
      init := 0
      initLight := defaultLight
      startLights := lights
      compute := fun _ v => (0, rule v)
      stopped := fun _ => False
      staysWhenStopped := fun _ _ h => h.elim }
  have hc : 1 ≤ c := by
    have hlt := defaultLight.isLt
    omega
  let alg : model_grid_async_perpetual_chirality_phi2.Algo :=
    ⟨⟨c, 1, prog⟩, ⟨⟨hc, rfl⟩, fun h => by cases h⟩⟩
  refine ⟨alg, rfl, rfl, ?_⟩
  intro w hka hkb e hstart henv hs d hd v T
  have hgood : Explores lights defaultLight (start w.a w.b w.ha w.hb) rule := by
    simp only [start, dif_pos (And.intro hka hkb)]
    exact Classical.choose_spec (cert w.a w.b hka hkb)
  let localAlg : Algorithm (egoSystem w.a w.b 2 (Fin c) k) (Fin 1) :=
    { init := 0, initLight := defaultLight, compute := fun _ v => (0, rule v) }
  let run : Execution _ localAlg :=
    { conf := e.conf
      sched := e.sched
      adv := e.adv
      step_eq := fun t => by
        funext i
        exact henv.2.2.1 t i }
  have hor : ∀ t i, (run.adv t i).Oriented := fun t i => henv.1 t i trivial
  obtain ⟨t, ht, i, hi⟩ := hgood run hstart hs.1 hor v T
  change AtMostFaulty 0 d.crashed at hd
  have hempty := (Set.ncard_eq_zero hd.1).mp (Nat.le_zero.mp hd.2)
  exact ⟨t, ht, i, Or.inl (hempty ▸ Set.notMem_empty i), hi⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
