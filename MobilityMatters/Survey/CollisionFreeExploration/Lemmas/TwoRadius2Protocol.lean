module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoRadius2
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Safety
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Cover
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Time
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.BipartiteProtocol

@[expose] public section

/-!
# Collision-free exploration of anonymous graphs by two agents with vision of radius 2

Hub task 411 (split), lemma file of the family `collision-free-exploration`: the content of the
two result rows of the variant `two_radius_2`, `obligation_Bhagat2025Deterministic_two_radius_2_0`
([Bhagat2025Deterministic] Theorem 3.1, p. 15) and `obligation_Papin2026Deterministic_two_radius_2_1`
([Papin2026Deterministic] Theorem 9.1, PDF p. 12), which are the same statement, over the generated
model `Models.model_two_radius_2` (two identical agents on an anonymous connected port-labelled
graph with `n >= 3` nodes, told an upper bound `N >= n`, seeing the ball of radius 2 with the other
agent and the port by which they entered their node; adversarial wake-up; no pebbles).

The theorem is the generated statement of both rows with `M := model_two_radius_2`: some
admissible algorithm solves every admitted instance (no collision, each agent visits every node,
both stop) and every run settles after finitely many rounds (`SettledBy`). The times
`O(R(N) log N)` and `6R(N) + O(1)` are NOT STATED (audit #187: the model has no single-agent time).

**The algorithm** (hub task 495, split into 534-537): `TwoRadius2Algo.r2Algo`, a variant of
[Papin2026Deterministic] Alg. 1 with a simpler handshake (independent exploration, wait,
synchronisation at the first approach, a synchronised phase with Papin's priority rule Def. 4.1 and
procedure Progress, a common stop). It is not a formalisation of Papin's Algorithm 1 nor of
[Bhagat2025Deterministic] §3; the design and its validation by simulation are in
`Lemmas/TwoRadius2Algo.lean` and the notes on hub task 495.
Model readings relied on: those of audit #187 (vision radius 2, `View.entry`, `knowledge := .boundN`);
the time slot is `Bound.finite` (`TimeHoldsOn .finite = True`), so no time bound is claimed.

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] Thm 9.1 / [Bhagat2025Deterministic] Thm 3.1 (existence) | `two_radius_2_explore` | PROVED (subtasks 534-537 and their subtasks all sorry-free; standard axioms) |
| no collision | `TwoRadius2Safety.r2_noCollision` | PROVED (subtask 536) |
| each agent visits every node; both stop | `TwoRadius2Cover.r2_covers`, `r2_allStop` | PROVED (subtask 537) |
| every run settles in finite time (not needed by the row: time slot `Bound.finite`) | `TwoRadius2Time.r2_timeBounded` | PROVED (hub task 635) |
| an admitted instance exists (path of three nodes) | `p3Inst_wf` | PROVED |

The path of three nodes and its port and connectivity lemmas are those of
`BipartiteProtocol` (`p3`, `p3_portsOk`, `p3_connected`), a lemma file that imports no `Rows/`
file (hub task 635 removed the local copies).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Protocol

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

open BipartiteProtocol (p3 p3_portsOk p3_connected)

/-- The two agents on the ends of the path, woken together, told the bound `3`. -/
abbrev p3Inst : CFInstance where
  g := p3
  k := 2
  start := ![0, 2]
  wake := ![0, 0]
  bound := 3

theorem p3Inst_wf : WellFormed axes_two_radius_2 p3Inst := by
  refine ⟨p3_portsOk, p3_connected, ?_, (⟨rfl, le_refl _⟩ : 2 = 2 ∧ 3 ≤ 3),
    fun _ => le_refl _, fun h => absurd h (by decide), trivial⟩
  intro a b hab
  change Fin 2 at a b
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

/-- **[Papin2026Deterministic] Theorem 9.1** (and [Bhagat2025Deterministic] Theorem 3.1) over the
generated model: two agents with vision of radius 2 explore every anonymous connected graph
without collision and stop, in finite time. -/
theorem two_radius_2_explore :
    ClaimT model_two_radius_2 Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨⟨TwoRadius2Algo.r2Algo, TwoRadius2Algo.r2Algo_admissible⟩, 0,
    ⟨⟨p3Inst, p3Inst_wf⟩, trivial, trivial⟩, trivial, trivial, trivial, ?_⟩
  intro w _
  exact ⟨TwoRadius2Safety.r2_noCollision w.1 w.2, TwoRadius2Cover.r2_covers w.1 w.2,
    TwoRadius2Cover.r2_allStop w.1 w.2⟩

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Protocol
