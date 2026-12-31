module

public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.Alsaedi.Solver
public import MobilityMatters.Formalization.Bound.MutualVisibility.FatFsync

@[expose] public section

/-!
# Mutual visibility, variant "Fat robots, FSYNC, rigid": the rows (hub task #925)

Sources: [Alsaedi2022Fat] arXiv v3 (§1 p. 3: 2 colours, `O(n)` rounds, no collision; §2 pp. 4-5:
distance at least one diameter at all times, boundary sight), [Sharma2018Fat] ICDCN brief
(Thm 1.1 p. 1: 9 colours, `O(N)` rounds, no touching).  The two rows are over two different
models since hub #1482 (`model_fat_fsync_alsaedi`: touching start, boundary sight,
`.touchAllowed`; `model_fat_fsync_sharma`: strict start, centre sight, `.noTouch`).

The Alsaedi row is proved through the solver `FatFsync.Alsaedi.alsaedi_solver_exists`
(`Rows/FatFsync/Alsaedi/Solver.lean`) of an **own program** `alProg`
(`Rows/FatFsync/Alsaedi/Program.lean`), not the source's algorithm: the coordinator's ruling of
7 Dec 2026 accepts an own program; Contract A (approved 21 Dec 2026) gives the reasons (the
source's interior move, Alg. 2 l. 20/29/38 pp. 18-20, is not well defined, and convex position
does not give sight for discs, #925 findings).  The present program is `h2` (coordinator's ruling of
22 Dec 2026), whose hull move and exit rule are our own; its correctness says nothing about the
source's algorithm.  Its pieces are the subtasks of #925 (#5722-#5728), all PROVED.

The goal of the model asks for mutual boundary sight in some round, not for stillness or
termination, and the two rows ask for no more.

| source | row (`Claims.mutual_visibility.…`) | Lean | status |
|---|---|---|---|
| [Alsaedi2022Fat] §1 p. 3 (2 colours, O(n) FSYNC rounds, no collision) | `obligation_Alsaedi2022Fat_fat_fsync_1_at_model` | `obligation_Alsaedi2022Fat_fat_fsync_1_at_model_proof` | PROVED (own program `alProg`, not the source's algorithm) |
| survey colour optimality, upper half (2 colours) | `obligation_optimal_colours_fat_fsync_upper_at_model` | `obligation_optimal_colours_fat_fsync_upper_at_model_proof` | PROVED (upper half only; as `Readiness.optimal_colours_fat_fsync_upper_of`) |
| [Sharma2018Fat] Thm 1.1 p. 1 (9 colours, O(N) rounds, no touching) | `obligation_Sharma2018Fat_fat_fsync_0_at_model` | — | STATED ONLY, open (its own model `model_fat_fsync_sharma`: centre sight, `.noTouch`; no transfer from `alProg` is proved, so it needs its own solver; Contract S HELD by the coordinator, 21 Dec 2026) |
| survey colour lower bound (inherited from point robots) | `obligation_lb_Alsaedi2022Fat_fat_fsync_0` | — | NOT STATED (generated docstring: weak termination, [DiLuna2017Mutual] fn. 1 p. 55) |
-/

namespace MobilityMatters.Survey.MutualVisibility.FatFsyncRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- **[Alsaedi2022Fat] §1 p. 3**: 2 colours, `O(n)` FSYNC rounds, no collision, in the variant's
Alsaedi model (boundary sight, touching allowed), by the own program `alProg`. -/
theorem obligation_Alsaedi2022Fat_fat_fsync_1_at_model_proof :
    Claims.mutual_visibility.obligation_Alsaedi2022Fat_fat_fsync_1_at_model := by
  obtain ⟨u, C, ⟨w₀, hw₀⟩, hu⟩ := FatFsync.Alsaedi.alsaedi_solver_exists
  exact ⟨u, 0, ⟨⟨w₀, hw₀, trivial⟩, fun w hw => (hu w hw.1).1, trivial,
    ⟨⟨C, fun w hw => (hu w hw.1).2.2.1⟩, fun w hw => (hu w hw.1).2.1⟩,
    fun w hw => (hu w hw.1).2.2.2⟩⟩

/-- **Colour optimality, upper half** (`Readiness.optimal_colours_fat_fsync_upper_of`, repeated
here to keep the import closure small): the 2-colour row with the time bound forgotten. -/
theorem obligation_optimal_colours_fat_fsync_upper_at_model_proof :
    Claims.mutual_visibility.obligation_optimal_colours_fat_fsync_upper_at_model := by
  obtain ⟨alg, C, hm⟩ := obligation_Alsaedi2022Fat_fat_fsync_1_at_model_proof
  exact ⟨alg, C, hm.1, hm.2.1, hm.2.2.1, trivial, hm.2.2.2.2⟩

end MobilityMatters.Survey.MutualVisibility.FatFsyncRemaining
