module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchPeriod
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchExclusive
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncPerpetual
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncPerpetual

@[expose] public section

/-!
# [Rauch2021Chirality] Three robots with three colours explore every grid perpetually and exclusively

The row `Rauch2021Chirality_grid_fsync_perpetual_0` of the variant `grid-fsync-perpetual` (FSYNC,
`φ = 1`, no chirality: every robot gets any of the eight frames of the square in every round;
designated start; node-exclusive perpetual exploration, hub task #154 P1/P3).

**The witness** (`alg`, `GridRauchRules.lean`): three robots, three colours `L`, `F`, `X`, one state.
It runs `V^one_33` of [Rauch2021Chirality] (the 28 rules of the authors' animation, each up to the
eight symmetries; the two ambiguous rules T1 and I3 are decided by the robot's frame) on every grid,
without reading the sides (GR3, fixed by hub task #1513), from the start `L(0,0) L(0,1) F(1,1)` on
the periodic journey.  The variant admits the grids with `3 ≤ a, b` only (GR4, hub task #375), so
the thin-grid program of `GridRauchThin.lean` (a leader `F` and a tower `L L`, selected by the sides
before #1513) is no longer used by the row; the module is still imported so that it stays built.

**The proof.**
* One round of the engine, whatever the frames, is a step of the abstract relation `AStep` on the
  multiset of `(node, colour)` (`round_astep`).
* On a large grid every abstract run from the corner configuration `Kc` comes back to it after
  `P a b = 8(a − 1)(b − 1) − 2[a = 3] − 2[b = 3]` rounds and visits every node in between
  (`period`: four sweeps, the three later ones the first turned by the isometries of the
  rectangle), so every node is visited after every round (`visits_forever`); the designated start
  reaches `Kc` in one round (`start0`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauch

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo Cell

/-- A pair of natural numbers as a point of the plane. -/
def natPt (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

/-- The positions and colours of the designated start. -/
theorem start_ms (w : GridRobotInstance) :
    msOf (fun j => (Assumptions.Model.Topology.GridEgo.startConfig
        Assumptions.Engine.Start.Designated.meaning program w 1 j).1) =
      {(natPt (initNat w.a w.b 0), cL), (natPt (initNat w.a w.b 1), cL),
        (natPt (initNat w.a w.b 2), cF)} := by
  rfl

/-- **The algorithm explores every grid with `3 ≤ a, b` perpetually** (the grids the variant
admits), in the variant with no chirality and `φ = 1`: in every run the environment allows (any of
the eight frames for every robot in every round, FSYNC, no fault), every node is visited in
infinitely many rounds.  The size conditions are auto-parameters (`by assumption`), so a caller
with `ha`, `hb` in context may omit them. -/
theorem rauch_solves (w : GridRobotInstance) (ha : 3 ≤ w.a := by assumption)
    (hb : 3 ≤ w.b := by assumption) :
    Assumptions.Model.Topology.GridEgo.task Models.parts_grid_fsync_perpetual alg w := by
  intro e h0 henv hrun
  refine ⟨?_, GridRauchExclusive.rauch_exclusive w ha hb e h0 henv hrun⟩
  have hfs : ∀ t, e.sched t = Set.univ := hrun
  have hnf : NoFaults e := henv.2.2.1
  have hstep : ∀ t, e.conf (t + 1) =
      step (RSys w.a w.b) (RAlg w.a w.b) Set.univ (e.adv t) (e.conf t) := by
    intro t; funext i
    have := hnf t i
    rw [RelaxedExecution.FollowsStep, hfs t] at this
    exact this
  set π : ℕ → Multiset Ent := fun t => msOf (fun j => (e.conf t j).1) with hπdef
  have hπ : IsRun V w.a w.b π := by
    intro t
    simp only [hπdef]
    rw [hstep t]
    exact round_astep (e.adv t) (e.conf t)
  have hπ0 : π 0 = {(natPt (initNat w.a w.b 0), cL), (natPt (initNat w.a w.b 1), cL),
      (natPt (initNat w.a w.b 2), cF)} := by
    simp only [hπdef]
    rw [h0]
    exact start_ms w
  have hbig : 3 ≤ w.a ∧ 3 ≤ w.b := ⟨ha, hb⟩
  have hcov : ∀ v : Fin w.a × Fin w.b, ∀ T, ∃ t ≥ T, Occ (π t) (gAx v) := by
    intro v T
    have hS : π 0 = {((0, 0), cL), ((0, 1), cL), ((1, 1), cF)} := by
      rw [hπ0]; simp [initNat, natPt, hbig]
    have h1 := run_next hπ hS (fun S' h => start0 ha hb h)
    exact visits_forever hπ ha hb h1 _ (inG_gAx v) T
  intro d hd v t
  have hempty : d.crashed = ∅ := by
    obtain ⟨hfin, hcard⟩ := hd
    have hc0 : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (by omega)
  obtain ⟨t', ht', c, hc⟩ := hcov v t
  simp only [hπdef, msOf] at hc
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hc
  refine ⟨t', ht', j, Or.inl (by rw [hempty]; exact fun h => h), ?_⟩
  exact gAx_injective _ _ (congrArg Prod.fst hj)

/-! ## The row -/

theorem alg_admissible :
    Assumptions.Model.Topology.GridEgo.Admissible Models.parts_grid_fsync_perpetual true alg :=
  ⟨⟨by decide, rfl⟩, fun h => absurd h (by decide)⟩

/-- The `3 × 3` grid (the adversary's placement is not read: the start is designated): the
non-vacuity witness of the row, admitted under the variant's instance condition of
[Rauch2021Chirality] (at least three rows and three columns; engine finding GR4, hub task #375). -/
def grid3 : GridRobotInstance := ⟨3, 3, by decide, by decide, fun _ _ => (0, 0)⟩

open MobilityMatters.Formalization in
/-- **[Rauch2021Chirality] Theorem 2 (`V^one_33`), as generated**: an algorithm of at most three
robots and at most three colours explores every admitted grid (`k ≤ a, b`) perpetually and
node-exclusively (FSYNC, `φ = 1`, no chirality, self-inconsistent frames, designated start;
hub task #154 P1/P3).  The witness is `V^one_33`, one program for every grid (it does not read
the sides, GR3, hub task #1513): three robots, three colours, one state (the light is the only
memory), and tower-free on every admitted run (`GridRauchExclusive.rauch_exclusive`). -/
theorem Rauch2021Chirality_grid_fsync_perpetual_0 :
    Claims.exploration_luminous.obligation_Rauch2021Chirality_grid_fsync_perpetual_0
      Models.model_grid_fsync_perpetual Models.model_grid_fsync_perpetual_assumptions :=
  ⟨⟨alg, alg_admissible⟩, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial,
    ⟨grid3, by refine And.intro ?_ trivial; exact And.intro (by decide) (by decide)⟩,
    fun w hw => (fun h : 3 ≤ w.a ∧ 3 ≤ w.b => rauch_solves w h.1 h.2) hw.1⟩

end MobilityMatters.Survey.ExplorationLuminous.GridRauch

#print axioms MobilityMatters.Survey.ExplorationLuminous.GridRauch.Rauch2021Chirality_grid_fsync_perpetual_0
