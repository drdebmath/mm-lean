module

public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncPerpetualPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncPerpetualPhi3
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStop
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStopPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncStop
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncStopChiralityPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncStopPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetual

@[expose] public section

/-!
# Statement preview: grid/torus optimal team and colour counts of `exploration-luminous` (task #41, step 2a, 16 Nov 2026)

NOT GENERATED.  These are the eight definitions that `scripts/formalize.py`
(`emit_colour_order_optimality`, from the `COLOUR_ORDER_OPTIMALITY` entries the coordinator adds
in step 2b) is to emit into the owned files `Formalization/Claims/ExplorationLuminous/*.lean`,
namespace `Claims.exploration_luminous`, for the entries E2-E9 approved in APPROVAL #41.  They are
in the namespace `Previews.exploration_luminous` here, so they do not clash with the generated
names.  Each is a statement only: no proof is given (STATED ONLY).

Every definition is the conjunction ` ∧ ` of an existing, unchanged upper row and a lower half:
either an existing lower row or (E2, E3) the uniform lower half
`QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite`
(the `None` part of the entry).  The `*_parts` lemmas (`Iff.rfl`) tie each definition to those
rows.  The survey records an interval, not a number; the exact minimum stays open in every entry.

Transfers (APPROVAL #41, 1/2): the grid and torus models keep the default `frameConsistency`
`perRound`, the self-inconsistent adversary of [Bramas2023Chirality] (p. 10) and
[Darwich2023Torus]; common-chirality rotations are a subset of the no-chirality frames; FSYNC and
SSYNC schedules are ASYNC schedules; [Bramas2023Chirality]'s bounds hold without exclusiveness
(p. 8, l. 160), and the models allow towers; the perpetual bounds carry to terminating
exploration ([Nagahama2022Grid], p. 75, Table 1).

| entry | upper half | lower half | Lean | status |
|---|---|---|---|---|
| E2 grid-async-perpetual-phi2, agents [2, 3] | [Bramas2026AsyncGrid] Thm 5, p. 13 | [Bramas2023Chirality] Thm 1, p. 15 | `obligation_optimal_agents_grid_async_perpetual_phi2` | STATED ONLY |
| E3 grid-async-perpetual-phi3, agents [2, 3] | [Bramas2026AsyncGrid] Thm 6, p. 14 | [Bramas2023Chirality] Thm 1, p. 15 | `obligation_optimal_agents_grid_async_perpetual_phi3` | STATED ONLY |
| E4 grid-fsync-stop, agents [2, 4] | [Nagahama2022Grid] §4.2.6, p. 85 | [Bramas2023Chirality] Thm 1, p. 15 | `obligation_optimal_agents_grid_fsync_stop` | STATED ONLY |
| E5 grid-fsync-stop-phi2, agents [2, 3] | [Nagahama2022Grid] §4.2.2, p. 83 | [Bramas2023Chirality] Thm 1, p. 15 | `obligation_optimal_agents_grid_fsync_stop_phi2` | STATED ONLY |
| E6 grid-async-stop, agents [3, 6] | [Nagahama2022Grid] §4.3.6, p. 96 | [Nagahama2022Grid] Thm 1, p. 79 | `obligation_optimal_agents_grid_async_stop` | STATED ONLY |
| E7 grid-async-stop-chirality-phi2, colours [2, 3], two robots | [Nagahama2022Grid] §4.3.1, p. 88-89 | [Bramas2023Chirality] Thm 2, p. 17 | `obligation_optimal_colours_grid_async_stop_chirality_phi2` | STATED ONLY |
| E8 grid-async-stop-phi2, agents [2, 3] | [Nagahama2022Grid] §4.3.2, p. 90 | [Bramas2023Chirality] Thm 1, p. 15 | `obligation_optimal_agents_grid_async_stop_phi2` | STATED ONLY |
| E9 torus-fsync-perpetual, colours [2, 3], three robots | [Darwich2023Torus] Thm 5, p. 13 | [Darwich2023Torus] Thm 2, p. 7 | `obligation_optimal_colours_torus_fsync_perpetual` | STATED ONLY |

Pages are printed pages (the `paper` tool's page is one more for [Bramas2023Chirality],
[Bramas2026AsyncGrid] and [Darwich2023Torus]).

Not stated (REPORTED, each keeps its `emit_note`, APPROVAL #41 2/2):
* E1 grid-async-perpetual-chirality-phi2, agents: the survey record conflicts with its source
  ([Bramas2023Chirality] §7.2, p. 44, sketches `Vone32` with two robots and three colours in
  ASYNC at `Φ = 2`; the 3-robot, 2-colour row has only [Bramas2026AsyncGrid]'s Table 1 citation).
* E10 torus-fsync-perpetual-phi2, colours: [Darwich2023Torus] Thm 5 is for `Φ = 1`, and the
  torus class depends on `Φ` (`C, R ≥ nΦ + 1`, p. 4); no upper half at `Φ = 2`.
* E11 triangular-fsync-perpetual, colours: the halves of [Das2025Triangular] live in different
  robot models (consistent chirality for the algorithm, inconsistent robots for Thm 3.2).
-/

namespace Previews

open MobilityMatters.Formalization

namespace exploration_luminous

/-- **Survey optimality**: the measure `agents` of the variant "Grids, ASYNC, perpetual, no chirality, $\\varphi = 2$" is tight.  Three, if the two-robot impossibility holds for $\\varphi \\ge 2$ as [Rauch2021Chirality] and [Bramas2026AsyncGrid] state; the published proof covers $\\varphi = 1$, so the proved range is two to three.
Upper half: [Bramas2026AsyncGrid] Theorem 5, p. 13: algorithm `A_2` solves perpetual grid
exploration with three ASYNC robots, two colours, `Φ = 2`, no chirality.
Lower half: [Bramas2023Chirality] Theorem 1, p. 15: "not solvable with only one robot, for any
finite visibility range" (FSYNC, common chirality; ASYNC without chirality is a stronger
adversary). -/
-- The survey records an interval: three robots suffice and one does not; whether two suffice
-- is open (the variant's open question `_1`).  The row
-- `obligation_lb_Rauch2021Chirality_grid_async_perpetual_phi2_0` (two robots fail) is not used:
-- the proof of [Rauch2021Chirality] Theorem 1 assumes `φ = 1`.
-- The statement is the conjunction of: `obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi2_0`, the uniform lower half written here.
def obligation_optimal_agents_grid_async_perpetual_phi2 (M : Model) (hassumptions : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_perpetual_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) ∧ QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

theorem obligation_optimal_agents_grid_async_perpetual_phi2_parts (M : Model) (h : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_perpetual_phi2) :
    obligation_optimal_agents_grid_async_perpetual_phi2 M h ↔
      Claims.exploration_luminous.obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi2_0 M h ∧
        QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite :=
  Iff.rfl

/-- **Survey optimality**: the measure `agents` of the variant "Grids, ASYNC, perpetual, no chirality, $\\varphi = 3$" is tight.  Three, if the two-robot impossibility holds for $\\varphi \\ge 2$ as [Rauch2021Chirality] and [Bramas2026AsyncGrid] state; the published proof covers $\\varphi = 1$, so the proved range is two to three.
Upper half: [Bramas2026AsyncGrid] Theorem 6, p. 14: "Algorithm A3 solves the PGE problem using
three asynchronous oblivious robots with visibility range three" (no chirality).
Lower half: [Bramas2023Chirality] Theorem 1, p. 15 (one robot fails, any finite visibility
range). -/
-- The survey records an interval: three robots suffice and one does not; whether two suffice
-- is open (the variant's open question `_0`).  The row
-- `obligation_lb_Rauch2021Chirality_grid_async_perpetual_phi3_0` is not used, for the reason of
-- `phi2`.
-- The statement is the conjunction of: `obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi3_0`, the uniform lower half written here.
def obligation_optimal_agents_grid_async_perpetual_phi3 (M : Model) (hassumptions : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_perpetual_phi3) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite) ∧ QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

theorem obligation_optimal_agents_grid_async_perpetual_phi3_parts (M : Model) (h : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_perpetual_phi3) :
    obligation_optimal_agents_grid_async_perpetual_phi3 M h ↔
      Claims.exploration_luminous.obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi3_0 M h ∧
        QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite :=
  Iff.rfl

/-- **Survey optimality**: the measure `agents` of the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 1$" is tight.  Constant on both sides, so tight up to a constant: two against four; the two-robot impossibility of [Rauch2021Chirality] is proved for perpetual exploration (Theorem 1). The exact number is open.
Upper half: [Nagahama2022Grid] §4.2.6, p. 85, Algorithm 4: four robots, colours {G, W, B},
`φ = 1`, `m ≥ 2`, `n ≥ 3` (Table 1, p. 75).
Lower half: [Bramas2023Chirality] Theorem 1, p. 15 (one robot fails), carried to terminating
exploration by [Nagahama2022Grid], p. 75. -/
-- The survey records an interval: four robots suffice and one does not; the exact minimum is
-- open.  (Coordinator follow-up (a): the variant's open question should read "two, three or four".)
-- The statement is the conjunction of: `obligation_Nagahama2022Grid_grid_fsync_stop_0`, `obligation_lb_Bramas2023Chirality_grid_fsync_stop_0`.
def obligation_optimal_agents_grid_fsync_stop (M : Model) (hassumptions : M.assumptions = Claims.exploration_luminous.assumptions_grid_fsync_stop) : Prop :=
  Claim M (Bound.atMost (fun _ => 4)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) ∧ QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

theorem obligation_optimal_agents_grid_fsync_stop_parts (M : Model) (h : M.assumptions = Claims.exploration_luminous.assumptions_grid_fsync_stop) :
    obligation_optimal_agents_grid_fsync_stop M h ↔
      Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_0 M h ∧
        Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_0 M h :=
  Iff.rfl

/-- **Survey optimality**: the measure `agents` of the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 2$" is tight.  Constant on both sides, so tight up to a constant: two against three. The exact number is open.
Upper half: [Nagahama2022Grid] §4.2.2, p. 83, Algorithm 2: three robots, two colours, `φ = 2`.
Lower half: [Bramas2023Chirality] Theorem 1, p. 15 (one robot fails, any finite visibility
range), carried to terminating exploration by [Nagahama2022Grid], p. 75. -/
-- The survey records an interval: three robots suffice and one does not; whether two suffice
-- is open.
-- The statement is the conjunction of: `obligation_Nagahama2022Grid_grid_fsync_stop_phi2_0`, `obligation_lb_Bramas2023Chirality_grid_fsync_stop_phi2_0`.
def obligation_optimal_agents_grid_fsync_stop_phi2 (M : Model) (hassumptions : M.assumptions = Claims.exploration_luminous.assumptions_grid_fsync_stop_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) ∧ QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

theorem obligation_optimal_agents_grid_fsync_stop_phi2_parts (M : Model) (h : M.assumptions = Claims.exploration_luminous.assumptions_grid_fsync_stop_phi2) :
    obligation_optimal_agents_grid_fsync_stop_phi2 M h ↔
      Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_phi2_0 M h ∧
        Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_phi2_0 M h :=
  Iff.rfl

/-- **Survey optimality**: the measure `agents` of the variant "Grids, ASYNC, terminating, no chirality, $\\varphi = 1$" is tight.  Constant on both sides, so tight up to a constant: three against six. The exact number is open.
Upper half: [Nagahama2022Grid] §4.3.6, p. 96, Algorithm 11: six robots, three colours, `φ = 1`,
`m, n ≥ 3`.
Lower half: [Nagahama2022Grid] Theorem 1, p. 79: "In case of φ = 1 and k = 2, no algorithm
solves the terminating exploration of grids in the SSYNC model.  This holds regardless of the
number of colors and a common chirality"; on the same page, the impossibility also holds in the
ASYNC model (the proof uses `m, n ≥ 9`). -/
-- The survey records an interval: six robots suffice and two do not; whether three, four or
-- five suffice is open.
-- The statement is the conjunction of: `obligation_Nagahama2022Grid_grid_async_stop_0`, `obligation_lb_Nagahama2022Grid_grid_async_stop_0`.
def obligation_optimal_agents_grid_async_stop (M : Model) (hassumptions : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_stop) : Prop :=
  Claim M (Bound.atMost (fun _ => 6)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) ∧ QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

theorem obligation_optimal_agents_grid_async_stop_parts (M : Model) (h : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_stop) :
    obligation_optimal_agents_grid_async_stop M h ↔
      Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_async_stop_0 M h ∧
        Claims.exploration_luminous.obligation_lb_Nagahama2022Grid_grid_async_stop_0 M h :=
  Iff.rfl

/-- **Survey optimality**: the measure `colours` of the variant "Grids, ASYNC, terminating, chirality, $\\varphi = 2$" is tight.  Constant on both sides, so tight up to a constant: two against three, for two robots. The exact number is open.
Upper half: [Nagahama2022Grid] §4.3.1, p. 88-89, Algorithm 6: `k = 2`, colours {G, W, B},
`φ = 2`, common chirality, `m ≥ 2`, `n ≥ 3`.
Lower half: [Bramas2023Chirality] Theorem 2, p. 17: "not solvable with two robots and only one
color, for any finite visibility range" (FSYNC is a special ASYNC schedule; carried to
terminating exploration by [Nagahama2022Grid], p. 75). -/
-- The survey records an interval for the two-robot team: two robots with three colours suffice
-- (the upper row, team at most 2) and two robots with one colour do not (the lower row, team
-- exactly 2); whether two colours suffice for two robots is open.
-- The statement is the conjunction of: `obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_0`, `obligation_lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_1`.
def obligation_optimal_colours_grid_async_stop_chirality_phi2 (M : Model) (hassumptions : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_stop_chirality_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) ∧ QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

theorem obligation_optimal_colours_grid_async_stop_chirality_phi2_parts (M : Model) (h : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_stop_chirality_phi2) :
    obligation_optimal_colours_grid_async_stop_chirality_phi2 M h ↔
      Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_0 M h ∧
        Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_1 M h :=
  Iff.rfl

/-- **Survey optimality**: the measure `agents` of the variant "Grids, ASYNC, terminating, no chirality, $\\varphi = 2$" is tight.  Constant on both sides, so tight up to a constant: two against three. The exact number is open.
Upper half: [Nagahama2022Grid] §4.3.2, p. 90, Algorithm 7: `k = 3`, colours {G, W, B}, `φ = 2`,
no chirality, `m ≥ 2`, `n ≥ 3` (the §4.3.2 prose repeats "a common chirality, and k = 2" from
§4.3.1; its title and Table 1, p. 75, say no chirality, `k = 3`).
Lower half: [Bramas2023Chirality] Theorem 1, p. 15 (one robot fails, any finite visibility
range), carried to ASYNC and terminating exploration as above. -/
-- The survey records an interval: three robots suffice and one does not; whether two suffice
-- is open.
-- The statement is the conjunction of: `obligation_Nagahama2022Grid_grid_async_stop_phi2_0`, `obligation_lb_Bramas2023Chirality_grid_async_stop_phi2_0`.
def obligation_optimal_agents_grid_async_stop_phi2 (M : Model) (hassumptions : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_stop_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) ∧ QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

theorem obligation_optimal_agents_grid_async_stop_phi2_parts (M : Model) (h : M.assumptions = Claims.exploration_luminous.assumptions_grid_async_stop_phi2) :
    obligation_optimal_agents_grid_async_stop_phi2 M h ↔
      Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_async_stop_phi2_0 M h ∧
        Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_async_stop_phi2_0 M h :=
  Iff.rfl

/-- **Survey optimality**: the measure `colours` of the variant "Tori, FSYNC, perpetual, no chirality, $\\varphi = 1$" is tight.  Constant on both sides, so tight up to a constant: two against three. The exact number is open.
Upper half: [Darwich2023Torus] Theorem 5, p. 13: algorithm `A2`, three robots, three colours,
`Φ = 1`, no chirality.
Lower half: [Darwich2023Torus] Theorem 2, p. 7: three oblivious (one-colour) robots fail
(self-inconsistent, common chirality, any finite `Φ`; Table 2, p. 3); the model without
chirality is a stronger adversary. -/
-- The survey records an interval for the three-robot team: three robots with three colours
-- suffice (the upper row, team at most 3) and three robots with one colour do not (the lower
-- row, team exactly 3); whether two colours suffice for three robots is open.
-- The statement is the conjunction of: `obligation_Darwich2023Torus_torus_fsync_perpetual_0`, `obligation_lb_Darwich2023Torus_torus_fsync_perpetual_1`.
def obligation_optimal_colours_torus_fsync_perpetual (M : Model) (hassumptions : M.assumptions = Claims.exploration_luminous.assumptions_torus_fsync_perpetual) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) ∧ QuestionOn M (fun _ => True) (Bound.exact 3) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

theorem obligation_optimal_colours_torus_fsync_perpetual_parts (M : Model) (h : M.assumptions = Claims.exploration_luminous.assumptions_torus_fsync_perpetual) :
    obligation_optimal_colours_torus_fsync_perpetual M h ↔
      Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_0 M h ∧
        Claims.exploration_luminous.obligation_lb_Darwich2023Torus_torus_fsync_perpetual_1 M h :=
  Iff.rfl

end exploration_luminous

end Previews
