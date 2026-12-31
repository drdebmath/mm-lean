module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridAsyncStopPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncStopPhi2
public import MobilityMatters.Survey.ExplorationLuminous.GridOneRobotCore
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2.Alg7Wide
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2.Alg7Thin
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2.Alg9Wide
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2.Alg9Thin

@[expose] public section

/-!
# Grids, ASYNC, terminating, no chirality, `φ = 2`: the rows of hub task #770

Variant `grid_async_stop_phi2` of `exploration-luminous`, over `model_grid_async_stop_phi2`
(audit hub task #243, accepted at `bbd064dc`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Nagahama2022Grid] §4.3.2, Algorithm 7 (3 robots, 3 colours) | `obligation_Nagahama2022Grid_grid_async_stop_phi2_0` | PROVED with one program for every grid since hub task #1513 (GR3 fixed): the rule `A7W.egoRule` of subtask #1116 (`alg7Wide`, proof restated as `alg7Main`) on every grid (`stitchStop`), proved on the admitted grids (`(2 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 2 ≤ b)`, the source's, GR4 since task 375); the thin-grid certificate #1117 `alg7Thin` is no longer used. **The witness is not Nagahama's Algorithm 7**: the program of #1116 (`alg7Wide`, rule `A7W.egoRule`) is the task's own 3-robot, 3-colour rule with Algorithm 7's resources and start colours G, W, B, proved verbatim against the #1116 stub; Algorithm 7 itself (its rules, Figs. 13-14) stays NOT FORMALISED (coordinator ruling on #1116, 24 Nov 2026). The row and the #1116 stub are existential, so the row stays PROVED. |
| [Nagahama2022Grid] §4.3.4, Algorithm 9 (4 robots, 2 colours) | `obligation_Nagahama2022Grid_grid_async_stop_phi2_1` | PROVED as above, with the rule `A9W.prog` of subtask #1118 (`alg9Wide`, restated as `alg9Main`); #1119 `alg9Thin` is no longer used. |
| [Bramas2023Chirality] Theorem 1 (PDF p. 16), applied to terminating exploration ([Nagahama2022Grid] p. 3) | `obligation_lb_Bramas2023Chirality_grid_async_stop_phi2_0` | PROVED from `GridOneRobot.not_explores_one` (hub task 442) on the `9 × 9` grid; non-vacuity `class_met` (solver7 on the `3 × 3` grid, #375). |

Declared readings of audit #243 that the proofs rely on: the scheduler `async` is fair rounds of
atomic subsets (GR-async): the lower bound uses that it admits the FSYNC bouncing run
(`Async.admitsFSync`), the upper bounds only that the rounds are fair; the compute phase does not
read the sides (GR3 fixed, hub task #1513): `stitchStop` runs one rule on every grid and only the
designated start reads the sides; the model admits the source's grids `(2 ≤ a ∧ 3 ≤ b) ∨
(3 ≤ a ∧ 2 ≤ b)` (GR4, hub task #375), on which the rules are proved; towers and strong multiplicity (FAITHFUL to the source's multisets); designated start (the
start colours are Nagahama's: Algorithm 7 `G, W, B`, Algorithm 9 `G, W, W, W`); no chirality
(every frame, reflections included); the goal is `ObliviousExploration.TerminatingGoal` (G1: every
node visited, configuration eventually constant).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopPhi2

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2

noncomputable abbrev gridModel := model_grid_async_stop_phi2

/-- The rule `rule` stops after exploring from the start `start` under every fair scheduler and
every choice of frames. -/
def StopGood {a b k c : ℕ} (lights : Fin k → Fin c) (dl : Fin c)
    (start : Fin k → Fin a × Fin b) (rule : HopView (ℤ × ℤ) (Fin c) → Fin c × RobotAct (ℤ × ℤ)) :
    Prop :=
  ∀ e : Execution (egoSystem a b 2 (Fin c) k)
      { init := (0 : Fin 1), initLight := dl, compute := fun _ v => (0, rule v) },
    e.conf 0 = (fun i => ((start i, lights i), 0)) →
    e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf

/-- **One rule for every grid** (GR3 fixed, hub task #1513): a single rule of `k` robots and `c`
colours, with a designated start on each grid the variant admits (`(2 ≤ a ∧ 3 ≤ b) ∨
(3 ≤ a ∧ 2 ≤ b)`, the source's grids) from which it explores and stops, gives one algorithm of the
generated model; only the start (`initPos`) reads the sides (the corner on the other grids). -/
private theorem stitchStop {k c : ℕ} (lights : Fin k → Fin c) (dl : Fin c)
    (rule : HopView (ℤ × ℤ) (Fin c) → Fin c × RobotAct (ℤ × ℤ))
    (cert : ∀ a b : ℕ, (2 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 2 ≤ b) →
      ∃ start : Fin k → Fin a × Fin b, StopGood lights dl start rule) :
    ∃ alg : gridModel.Algo, alg.1.team = k ∧ alg.1.colours = c ∧
      ∀ w : GridRobotInstance, (2 ≤ w.a ∧ 3 ≤ w.b) ∨ (3 ≤ w.a ∧ 2 ≤ w.b) →
        Assumptions.Model.Topology.GridEgo.task parts_grid_async_stop_phi2 alg.1 w := by
  classical
  let start : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Fin k → Fin a × Fin b := fun a b ha hb =>
    if h : (2 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 2 ≤ b) then Classical.choose (cert a b h)
    else fun _ => (⟨0, ha⟩, ⟨0, hb⟩)
  let prog : EgoProgram c 1 :=
    { robots := k
      initPos := start
      init := 0
      initLight := dl
      startLights := lights
      compute := fun _ v => (0, rule v)
      stopped := fun _ => False
      staysWhenStopped := fun _ _ h => h.elim }
  have hc : 1 ≤ c := by
    have hlt := dl.isLt
    omega
  let alg : gridModel.Algo :=
    ⟨⟨c, 1, prog⟩, ⟨⟨hc, rfl⟩, fun h => by cases h⟩⟩
  refine ⟨alg, rfl, rfl, ?_⟩
  intro w hfit e hstart henv hs
  have hgood : StopGood lights dl (start w.a w.b w.ha w.hb) rule := by
    simp only [start, dif_pos hfit]
    exact Classical.choose_spec (cert w.a w.b hfit)
  let localAlg : Algorithm (egoSystem w.a w.b 2 (Fin c) k) (Fin 1) :=
    { init := (0 : Fin 1), initLight := dl, compute := fun _ v => (0, rule v) }
  let run : Execution _ localAlg :=
    { conf := e.conf
      sched := e.sched
      adv := e.adv
      step_eq := fun t => by
        funext i
        exact henv.2.2.1 t i }
  exact hgood run hstart hs.1

/-- The certificate of `alg7Wide` (#1116) with its rule `A7W.egoRule` named (the proof of
`alg7Wide`, verbatim). -/
private theorem alg7Main (a b : ℕ) (hsize : (2 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 2 ≤ b)) :
    ∃ start : Fin 3 → Fin a × Fin b,
      StopGood (fun i : Fin 3 => (i : Fin 3)) 0 start A7W.egoRule := by
  classical
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  refine ⟨fun i => A7W.nodeAt (A7W.pos a A7W.s0 i) (A7W.start_in ha2 hb2 i), ?_⟩
  intro e h0 hfair
  have hround : ∀ (s : A7W.St) t, A7W.Real (A7W.Inv a b) (A7W.pos a) s (e.conf t) →
      A7W.Real (A7W.Inv a b) (A7W.pos a)
        (if A7W.en s.ph ∈ e.sched t then A7W.nxt a b s else s) (e.conf (t + 1)) := by
    intro s t h
    rw [e.step_eq]
    exact A7W.round _ (fun _ _ => rfl) _ h _ _
  have hs0 : A7W.Real (A7W.Inv a b) (A7W.pos a) A7W.s0 (e.conf 0) := by
    rw [h0]
    refine ⟨?_, fun j => ⟨?_, rfl⟩⟩
    · simp [A7W.Inv, A7W.s0]; omega
    · exact A7W.gAx_nodeAt _ (A7W.start_in ha2 hb2 j)
  refine A7W.goalG (A7W.Inv a b) (A7W.pos a) (fun s => A7W.en s.ph) (A7W.nxt a b) e.conf
    e.sched hround hfair A7W.s0 hs0 (fun v => ?_) _ (A7W.final ha2 hb2)
  obtain ⟨k, j, hk⟩ := A7W.visit ha2 hb2 v.1.val v.2.val v.1.isLt v.2.isLt
  exact ⟨k, j, hk⟩

/-- The certificate of `alg9Wide` (#1118) with its rule `A9W.prog` named (the proof of
`alg9Wide`, verbatim). -/
private theorem alg9Main (a b : ℕ) (hsize : (2 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 2 ≤ b)) :
    ∃ start : Fin 4 → Fin a × Fin b,
      StopGood (fun i : Fin 4 => (if i = 0 then 0 else 1 : Fin 2)) 0 start A9W.prog := by
  classical
  obtain ⟨geo, A, B, hgeo, hin, hinv2, hA, hB⟩ : ∃ (geo : A9W.Sym) (A B : ℕ), geo ∈ A9W.syms ∧
      (∀ z, A9W.InG a b (geo.ap z) ↔ A9W.InG A B z) ∧ (∀ z, geo.ap (geo.ap z) = z) ∧
      2 ≤ A ∧ 3 ≤ B := by
    by_cases hb3 : 3 ≤ b
    · refine ⟨⟨1, 0, 0, 1⟩, a, b, by decide, fun z => ?_, fun z => ?_, by omega, hb3⟩ <;>
        obtain ⟨x, y⟩ := z <;> simp [A9W.Sym.ap]
    · refine ⟨⟨0, 1, 1, 0⟩, b, a, by decide, fun z => ?_, fun z => ?_, by omega, by omega⟩ <;>
        obtain ⟨x, y⟩ := z <;> simp [A9W.Sym.ap] <;> tauto
  have hst : ∀ j : Fin 4, A9W.InG a b (geo.ap (A9W.apos B ⟨0, 0, 0⟩ j)) := fun j =>
    (hin _).2 (by fin_cases j <;> simp [A9W.apos, A9W.toA, A9W.lpos, A9W.off] <;> omega)
  refine ⟨fun j => A9W.nodeAt _ (hst j), ?_⟩
  intro e h0 hfair
  have hround : ∀ (s : A9W.St) t, A9W.Real geo A B s (e.conf t) →
      A9W.Real geo A B (if A9W.enR s ∈ e.sched t then A9W.nx A B s else s) (e.conf (t + 1)) := by
    intro s t h
    rw [e.step_eq]
    exact A9W.round geo hgeo hin
      { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, A9W.prog v) }
      (fun _ _ => rfl) h (e.sched t) (e.adv t)
  have hs0 : A9W.Real geo A B ⟨0, 0, 0⟩ (e.conf 0) := by
    rw [h0]
    refine ⟨⟨by omega, hB, fun _ => by omega, by simp, by simp, by simp⟩, fun j => ⟨?_, ?_⟩⟩
    · simp only [A9W.role_zero]
      exact A9W.gAx_nodeAt _ _
    · simp only [A9W.role_zero]
      fin_cases j <;> rfl
  refine A9W.goalG (A9W.Real geo A B) (fun s j => geo.ap (A9W.apos B s (A9W.role s.k j)))
    (fun s c h j => (h.2 j).1) (fun s c c' h h' => A9W.real_unique h h') A9W.enR (A9W.nx A B)
    e.conf e.sched hround hfair ⟨0, 0, 0⟩ hs0 ?_ _ (A9W.final hA hB)
  intro v
  obtain ⟨n, r, hr⟩ := A9W.cover hA hB (geo.ap (gAx v))
    ((hin _).1 (by rw [hinv2]; exact A9W.InG_gAx v))
  refine ⟨n, r - A9W.kf ((A9W.nx A B)^[n] ⟨0, 0, 0⟩).k, ?_⟩
  simp only [A9W.role, sub_add_cancel, hr, hinv2]

/-- A `3 × 3` grid (the adversary's placement is not read: the start is designated): it meets
every instance condition of the grid variants (engine finding GR4, hub task #375). -/
def grid3 : GridRobotInstance :=
  ⟨3, 3, by decide, by decide, fun _ _ => (0, 0)⟩

/-- Three robots, three colours: the rule `A7W.egoRule` on every grid (#1116, GR3 fixed). -/
private theorem solver7 :
    ∃ alg : gridModel.Algo, alg.1.team = 3 ∧ alg.1.colours = 3 ∧
      ∀ w : GridRobotInstance, (2 ≤ w.a ∧ 3 ≤ w.b) ∨ (3 ≤ w.a ∧ 2 ≤ w.b) →
        Assumptions.Model.Topology.GridEgo.task parts_grid_async_stop_phi2 alg.1 w := by
  obtain ⟨alg, hk, hc, solves⟩ :=
    stitchStop (fun i : Fin 3 => (i : Fin 3)) 0 A7W.egoRule alg7Main
  exact ⟨alg, hk, hc, solves⟩

/-- Four robots, two colours: the rule `A9W.prog` on every grid (#1118, GR3 fixed). -/
private theorem solver9 :
    ∃ alg : gridModel.Algo, alg.1.team = 4 ∧ alg.1.colours = 2 ∧
      ∀ w : GridRobotInstance, (2 ≤ w.a ∧ 3 ≤ w.b) ∨ (3 ≤ w.a ∧ 2 ≤ w.b) →
        Assumptions.Model.Topology.GridEgo.task parts_grid_async_stop_phi2 alg.1 w := by
  obtain ⟨alg, hk, hc, solves⟩ :=
    stitchStop (fun i : Fin 4 => (if i = 0 then 0 else 1 : Fin 2)) 0 A9W.prog alg9Main
  exact ⟨alg, hk, hc, solves⟩

/-- **[Nagahama2022Grid] §4.3.2**: three robots with three colours explore and stop. -/
theorem obligation_Nagahama2022Grid_grid_async_stop_phi2_0 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_async_stop_phi2_0
      model_grid_async_stop_phi2 model_grid_async_stop_phi2_assumptions := by
  obtain ⟨alg, hk, hc, solves⟩ := solver7
  refine ⟨alg, fun _ => ?_, fun _ => ?_, trivial, trivial, ⟨grid3, And.intro (Or.inl (And.intro (by decide) (by decide))) trivial⟩,
    fun w hw => solves w hw.1⟩
  · show alg.1.team ≤ 3
    omega
  · show alg.1.colours ≤ 3
    omega

/-- **[Nagahama2022Grid] §4.3.4**: four robots with two colours explore and stop. -/
theorem obligation_Nagahama2022Grid_grid_async_stop_phi2_1 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_async_stop_phi2_1
      model_grid_async_stop_phi2 model_grid_async_stop_phi2_assumptions := by
  obtain ⟨alg, hk, hc, solves⟩ := solver9
  refine ⟨alg, fun _ => ?_, fun _ => ?_, trivial, trivial, ⟨grid3, And.intro (Or.inl (And.intro (by decide) (by decide))) trivial⟩,
    fun w hw => solves w hw.1⟩
  · show alg.1.team ≤ 4
    omega
  · show alg.1.colours ≤ 2
    omega

/-- Non-vacuity of the lower row (`QuestionOn.Met`): the three-robot program of §4.3.2 (`solver7`)
meets the goal on the admitted `3 × 3` grid.  (Until 25 Nov 2026 the witness was one idle robot on
the grid of one node, which the source's instance condition excludes: engine finding GR4, hub
task #375.) -/
theorem class_met : QuestionOn.Met gridModel (fun _ => True) := by
  obtain ⟨alg, -, -, solves⟩ := solver7
  exact ⟨alg, grid3,
    And.intro (Or.inl (And.intro (by decide) (by decide))) trivial,
    trivial, solves grid3 (Or.inl (And.intro (by decide) (by decide)))⟩

/-- **[Bramas2023Chirality] Theorem 1** (one robot does not suffice), applied to terminating
exploration as in [Nagahama2022Grid] p. 3: the bouncing run of `GridOneRobot.not_explores_one` on
the `9 × 9` grid is an FSYNC run, which the async scheduler admits (`admitsFSync`). -/
theorem obligation_lb_Bramas2023Chirality_grid_async_stop_phi2_0 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_async_stop_phi2_0
      model_grid_async_stop_phi2 model_grid_async_stop_phi2_assumptions := by
  rintro ⟨alg, hteam, -, -, -, -, hsolves⟩
  let P := parts_grid_async_stop_phi2
  let Q : Assumptions.Model.Topology.GridEgo.Parts :=
    { P with scheduler := Assumptions.Family.Scheduler.FSync.meaning }
  have hk : alg.1.team ≤ 1 := hteam GridOneRobot.grid9
  obtain ⟨e, hstart, henv, hsched, hnf, D, hmiss⟩ :=
    GridOneRobot.not_explores_one Q rfl rfl rfl Assumptions.Engine.Exclusivity.Towers.admitsSolo
      (by decide) (by decide) alg.1 hk
  have hs : Assumptions.Family.Scheduler.Async.meaning.run e := by
    by_cases hzero : alg.1.team = 0
    · have noRobot (i : Fin alg.1.program.robots) : False := by
        have hi := i.isLt
        change alg.1.program.robots = 0 at hzero
        omega
      let ae : Async.AsyncExecution _
          (alg.1.program.toAlgorithm GridOneRobot.grid9.a GridOneRobot.grid9.b Q.visibility.range) :=
        ⟨e.conf 0, fun _ => .idle, e.adv⟩
      refine ⟨fun i => (noRobot i).elim, fun _ => ⟨ae, fun i => (noRobot i).elim, ?_⟩⟩
      intro t
      funext i
      exact (noRobot i).elim
    · have : Nonempty (Fin alg.1.program.robots) := ⟨⟨0, Nat.pos_of_ne_zero hzero⟩⟩
      exact Assumptions.Family.Scheduler.Async.admitsFSync (e.toExecution hnf) hsched
  have hgoal := hsolves GridOneRobot.grid9
    (And.intro (Or.inl (And.intro (by decide) (by decide))) trivial)
    trivial e hstart henv hs
  obtain ⟨t, r, hr⟩ := hgoal.1 D
  exact hmiss t r hr

end MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopPhi2

#print axioms MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopPhi2.obligation_Nagahama2022Grid_grid_async_stop_phi2_0
#print axioms MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopPhi2.obligation_Nagahama2022Grid_grid_async_stop_phi2_1
#print axioms MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopPhi2.class_met
#print axioms MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopPhi2.obligation_lb_Bramas2023Chirality_grid_async_stop_phi2_0
