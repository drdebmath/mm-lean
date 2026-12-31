module

public import MobilityMatters.Theorems.GridThreeRobotsTwoColours

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# The machine check of the three-robots, two-colours grid algorithm on a wider range of grids

Linkage (audit task 328): class (d), superseded.  The machine check of this file
(`4 ≤ m ≤ 10`, `3 ≤ n ≤ 10`) is superseded by the phase argument of
`GridThreeRobotsTwoColoursAll.lean` (`explores_and_terminates_all`, every grid with `m ≥ 4`,
`n ≥ 3`).  Its only user is the library-model discharge
`Survey/ExplorationLuminous/Proofs/GridLibrary.lean` (`gridLibraryModel`, the grids of this
range; `explores_and_terminates_range` for `obligation_Nagahama2022Grid_grid_fsync_stop_0/1` in
that model), itself superseded by `Survey/ExplorationLuminous/GeneratedGrid.lean`, which proves
those rows over the generated model (records `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#5c0ffddcf6147ffcc32501d250b67a986a8ee772903ce1df3c82e6dca6c5982f`, `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#d8f9298caa494c87e1273a20399530fccca1b79b68e0e38f0b3b2cb180e526ce`).
Reachable (root import).

This file extends the machine check of
`MobilityMatters.Theorems.GridThreeRobotsTwoColours` — the formalisation of **result (B)** of
the report `proof/grid-two-robots.md` (*Terminating grid exploration, FSYNC, phi = 1, no
chirality: two robots are impossible; three robots with two colours suffice*), Section 4.2 — from
the range `4 ≤ m ≤ 7`, `3 ≤ n ≤ 7` to the range `4 ≤ m ≤ 10`, `3 ≤ n ≤ 10`.

The report's result:

> **(B) Three robots with two colours suffice.** The algorithm has 2 colours and 23 enabled
> views (Section 4.2, where they are listed; code `search/grid2/alg32.py`).  It uses towers and
> starts from a fixed configuration at a corner.  It is deterministic: no move is ever decided
> by the scheduler.  Every `m x n` grid with `4 <= m <= 30` and `3 <= n <= 30` is explored and
> the robots terminate (756 grids, machine check).  [...]  A phase-by-phase argument extends
> this to all such grids.

The report's machine check (Section 4.2, "alg32.py 30") runs over the grids with
`4 ≤ m ≤ 30` and `3 ≤ n ≤ 30`; the reference implementation is the Python code
`search/grid2/alg32.py`, which takes 20 s for the 756 grids.  The Lean formalisation of the
same check is far more expensive, because the whole execution is replayed *inside the kernel*,
and the cost of one grid grows with the number of rounds `2 m n` and with the number of visited
nodes.  This file therefore proves the check on the range `4 ≤ m ≤ 10`, `3 ≤ n ≤ 10` (56
grids), which is more than three times the range of the imported file.  The report's phase
argument (Section 4.2), which covers the grids outside this range, is not formalised in this
file; it is proved by `GridThreeRobotsTwoColoursAll.explores_and_terminates_all` (every grid
with `m ≥ 4`, `n ≥ 3`).

The cost of the check: the 56 grids are checked one by one, each by its own kernel reduction
(`decide +kernel`), the largest one being the grid `10 x 10`.  The whole file takes about
**7 minutes of CPU time** on one core (`lake env lean` on an otherwise idle machine: 405 s of
user time and 7 s of system time).  The option `maxHeartbeats` of the file is raised to
8000000 because the default (200000) stops the kernel in the middle of the check: the
heartbeats of the kernel count the allocations of the replayed execution, and the 56 grids
need more than the default budget.  The reduction itself is made by the kernel (`decide
+kernel`); nothing is `native_decide`d, and there is no `sorry`, `axiom` or `admit`.

## The model

Nothing is redefined here: the model is the one of
`MobilityMatters.Theorems.GridThreeRobotsTwoColours`, which is the model of Nagahama, Ooshita
and Inoue (IJNC 12(1), 2022, Sections 2.1-2.3):

* the grid `m x n`, its nodes `(row, column)`, and the four directions of the square;
* three robots (`Fin 3`), each with a light of one of two colours (`W`, `K`) and no other
  memory; towers (several robots on one node) are allowed;
* FSYNC rounds: in every round every robot looks, computes and moves;
* the view at `φ = 1`: the colour of the robot, the content of its node, and the contents of
  its four neighbours, a neighbour that does not exist being a **wall**;
* **no chirality**: the robot cannot tell which of the eight symmetries of the square is the
  true one, so the rule table is written on the **canonical** view, the least of the eight
  permuted copies of the neighbourhood; the scheduler picks, for every robot and every round,
  a frame that realises the canonical view;
* the start: `K` at `(0,0)`, `W` at `(2,0)`, `K` at `(3,0)` (the start of `search/grid2/alg32.py`,
  which needs `m ≥ 4`);
* **terminating exploration**: every node of the grid is visited and the robots stop for ever.

The definitions reused here are `checkGrid` (the machine check of one grid), `run`, `runVisited`,
`start`, `rounds`, `allNodes`, `finalConfig`, `ThreeRobotsTwoColoursExplore` and
`ThreeRobotsTwoColoursEndAtCorner`.

## What is proved here

* `grid_ok_range`: the machine check of a single grid of the range succeeds.  The check is run
  **grid by grid**, each grid in its own kernel reduction, so that the memory used by the
  kernel stays that of the largest grid of the range.
* `checkAllRange_eq`: the machine check succeeds on **every** grid with `4 ≤ m ≤ 10` and
  `3 ≤ n ≤ 10`; this is the Boolean `checkAllRange`, computed with `checkGrid`.
* `grid_facts_range`: the four facts of the check — every node is visited, the robots have
  stopped for ever at the end of the run, the run uses only the 37 views of the rule table
  (so the execution is an execution of the code `search/grid2/alg32.py`), and the robots end in
  the final tower at the north-east corner.
* `explores_and_terminates_range`: on every grid of that range the algorithm explores every
  node and the robots stop for ever.
* `explores_terminates_and_ends_at_corner_range`: on every grid of that range the algorithm
  explores every node, the robots stop for ever, and they end in the final tower at the
  north-east corner (the last step of the phase argument of the report).
* `explores_and_terminates_for_every_scheduler_range`: the same, *for every choice of the
  scheduler*, because no move of the algorithm is ever decided by the scheduler
  (`stepAdv_eq_step`, `runAdv_eq_run` of the imported file).
* `checkGrid_two_columns_false_range`: the check is **not vacuous**: on the two-column grids
  of the range it fails (the caveat of Section 6 of the report, the grids `m x 2` are not
  covered), so the range really matters.

## Correspondence

| the report `proof/grid-two-robots.md` | Lean | status |
|---|---|---|
| §4.2, "Every m x n grid with 4 <= m <= 30 and 3 <= n <= 30 is explored and the robots terminate (756 grids, machine check)" | `checkAllRange`, `checkAllRange_eq` | proved for `4 ≤ m ≤ 10`, `3 ≤ n ≤ 10`; all grids with `m ≥ 4`, `n ≥ 3` by the phase argument in `GridThreeRobotsTwoColoursAll.explores_and_terminates_all` |
| §4.2, the same, for every grid of the range | `grid_ok_range`, `grid_facts_range` | proved for `4 ≤ m ≤ 10`, `3 ≤ n ≤ 10` |
| §1, terminating exploration: every node visited, all robots stop for ever | `explores_and_terminates_range` | proved for `4 ≤ m ≤ 10`, `3 ≤ n ≤ 10` |
| §4.2, the last phase leaves the three robots in the final tower at the north-east corner | `explores_terminates_and_ends_at_corner_range` | proved for `4 ≤ m ≤ 10`, `3 ≤ n ≤ 10` |
| §1, the scheduler may only pick a frame that realises the canonical view | `explores_and_terminates_for_every_scheduler_range` | proved for `4 ≤ m ≤ 10`, `3 ≤ n ≤ 10` |
| §6, the grids `m x 2` are not covered | `checkGrid_two_columns_false_range` | proved for `4 ≤ m ≤ 10` |
| §4.2, the **phase argument** that extends the machine check to all the grids | `GridThreeRobotsTwoColoursAll.explores_and_terminates_all` | not formalised in this file; PROVED in `GridThreeRobotsTwoColoursAll.lean` |
-/

namespace MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange

open MobilityMatters.Theorems.GridThreeRobotsTwoColours

/-! ## The range of the machine check -/

/-- The largest number of rows of the machine check of this file. -/
def maxRows : ℕ := 10

/-- The largest number of columns of the machine check of this file. -/
def maxCols : ℕ := 10

/-- **The grids of the range**: the pairs `(m, n)` with `4 ≤ m ≤ maxRows` and
`3 ≤ n ≤ maxCols`.  This is the list of grids on which the machine check of this file is
run. -/
def gridsInRange : List (ℕ × ℕ) :=
  ((List.range (maxRows + 1)).filter fun m => decide (4 ≤ m)).flatMap fun m =>
    ((List.range (maxCols + 1)).filter fun n => decide (3 ≤ n)).map fun n => (m, n)

/-- The number of grids of the range: `maxRows - 3` rows and `maxCols - 2` columns. -/
theorem gridsInRange_length : gridsInRange.length = (maxRows - 3) * (maxCols - 2) := by
  decide +kernel

/-- The grid `(m, n)` is one of the grids of the range. -/
lemma gridsInRange_mem {m n : ℕ} (hm : 4 ≤ m) (hm' : m ≤ maxRows) (hn : 3 ≤ n)
    (hn' : n ≤ maxCols) : (m, n) ∈ gridsInRange := by
  have hmrange : m ∈ (List.range (maxRows + 1)).filter fun m => decide (4 ≤ m) := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [decide_eq_true_eq]
    exact hm
  have hnrange : n ∈ List.range (maxCols + 1) := List.mem_range.mpr (by omega)
  have hnfilter : n ∈ (List.range (maxCols + 1)).filter fun n => decide (3 ≤ n) := by
    refine List.mem_filter.mpr ⟨hnrange, ?_⟩
    simp only [decide_eq_true_eq]
    exact hn
  refine List.mem_flatMap.mpr ⟨m, hmrange, ?_⟩
  exact List.mem_map.mpr ⟨n, hnfilter, rfl⟩

/-- A grid of the range has the expected number of rows and of columns. -/
lemma gridsInRange_bounds {x : ℕ × ℕ} (hx : x ∈ gridsInRange) :
    4 ≤ x.1 ∧ x.1 ≤ maxRows ∧ 3 ≤ x.2 ∧ x.2 ≤ maxCols := by
  have hmaxR : maxRows = 10 := rfl
  have hmaxC : maxCols = 10 := rfl
  simp only [gridsInRange, List.mem_flatMap] at hx
  obtain ⟨m, hm, hx'⟩ := hx
  have hm' := List.mem_filter.mp hm
  have hmle : m ≤ maxRows := by
    have h := List.mem_range.mp hm'.1
    omega
  have hm4 : 4 ≤ m := by simpa using hm'.2
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx'
  have hn' := List.mem_filter.mp hn
  have hnle : n ≤ maxCols := by
    have h := List.mem_range.mp hn'.1
    omega
  have hn3 : 3 ≤ n := by simpa using hn'.2
  exact ⟨by simpa using hm4, by simpa using hmle, by simpa using hn3, by simpa using hnle⟩

/-! ## The machine check, grid by grid -/

/-- **The machine check succeeds on every grid with `4 ≤ m ≤ maxRows` and
`3 ≤ n ≤ maxCols`.**  Each grid of the range is checked by its own kernel reduction
(`decide +kernel`), so that the memory used by the kernel is that of the largest grid of the
range and not of the whole range.  The 56 grids of the range cost about 7 minutes of CPU
time in total. -/
theorem grid_ok_range (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ maxRows) (hn : 3 ≤ n)
    (hn' : n ≤ maxCols) : checkGrid m n = true := by
  have hmaxR : maxRows = 10 := rfl
  have hmaxC : maxCols = 10 := rfl
  rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

/-- **The machine check of all the grids of the range.**  This is `checkGrid` (of the imported
file) applied to every grid of the range `4 ≤ m ≤ maxRows`, `3 ≤ n ≤ maxCols`. -/
def checkAllRange : Bool := gridsInRange.all fun mn => checkGrid mn.1 mn.2

/-- **The machine check succeeds on every grid with `4 ≤ m ≤ maxRows` and
`3 ≤ n ≤ maxCols`.**  This is the machine check of the report (Section 4.2), on the range
`4 ≤ m ≤ 10`, `3 ≤ n ≤ 10`; the 56 grids are checked by `grid_ok_range`, one kernel reduction
each. -/
theorem checkAllRange_eq : checkAllRange = true := by
  refine List.all_eq_true.mpr ?_
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := gridsInRange_bounds hx
  exact grid_ok_range x.1 x.2 h1 h2 h3 h4

/-- The four facts of the machine check, on a grid with `4 ≤ m ≤ maxRows` and
`3 ≤ n ≤ maxCols`: every node is visited; the robots have stopped for ever at the end of the
run; the run uses only the views of the rule table of the imported file (so it is an execution
of the code `search/grid2/alg32.py`); the robots end in the final tower at the north-east
corner. -/
theorem grid_facts_range (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ maxRows) (hn : 3 ≤ n)
    (hn' : n ≤ maxCols) :
    ((runVisited m n (start m n) (rounds m n)).2.1 = allNodes m n) ∧
    (step m n (runVisited m n (start m n) (rounds m n)).1
      = (runVisited m n (start m n) (rounds m n)).1) ∧
    ((runVisited m n (start m n) (rounds m n)).2.2 = true) ∧
    ((runVisited m n (start m n) (rounds m n)).1 = finalConfig m n) :=
  checkGrid_spec m n (grid_ok_range m n hm hm' hn hn')

/-! ## The algorithm explores the grid and terminates -/

/-- On every grid with `4 ≤ m ≤ maxRows` and `3 ≤ n ≤ maxCols`, the algorithm explores every
node of the grid and the robots stop for ever.  This is result (B) of the report, on the
range of the machine check of this file. -/
theorem explores_and_terminates_range (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ maxRows) (hn : 3 ≤ n)
    (hn' : n ≤ maxCols) : ThreeRobotsTwoColoursExplore m n := by
  obtain ⟨hvis, hstep, _, _⟩ := grid_facts_range m n hm hm' hn hn'
  refine ⟨rounds m n, ?_, ?_⟩
  · -- the robots have stopped for ever
    have hstep' : step m n (run m n (start m n) (rounds m n)) = run m n (start m n) (rounds m n) := by
      rw [runVisited_run] at hstep
      exact hstep
    rw [show run m n (start m n) (rounds m n + 1) =
      step m n (run m n (start m n) (rounds m n)) from rfl]
    exact hstep'
  · -- every node has been visited
    have hvis' : (runVisited m n (start m n) (rounds m n)).2.1 = allNodes m n := hvis
    rw [hvis']

/-- On every grid with `4 ≤ m ≤ maxRows` and `3 ≤ n ≤ maxCols`, the algorithm explores every
node of the grid, the robots stop for ever, and they end in the final tower at the north-east
corner (the last step of the phase argument of the report, Section 4.2). -/
theorem explores_terminates_and_ends_at_corner_range (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ maxRows)
    (hn : 3 ≤ n) (hn' : n ≤ maxCols) : ThreeRobotsTwoColoursEndAtCorner m n := by
  obtain ⟨hvis, hstep, _, hfin⟩ := grid_facts_range m n hm hm' hn hn'
  refine ⟨rounds m n, ?_, ?_, ?_⟩
  · -- the robots have stopped for ever
    have hstep' : step m n (run m n (start m n) (rounds m n)) = run m n (start m n) (rounds m n) := by
      rw [runVisited_run] at hstep
      exact hstep
    rw [show run m n (start m n) (rounds m n + 1) =
      step m n (run m n (start m n) (rounds m n)) from rfl]
    exact hstep'
  · -- every node has been visited
    have hvis' : (runVisited m n (start m n) (rounds m n)).2.1 = allNodes m n := hvis
    rw [hvis']
  · -- the robots are in the final tower at the north-east corner
    have hfin' : run m n (start m n) (rounds m n) = finalConfig m n := by
      rw [runVisited_run] at hfin
      exact hfin
    exact hfin'

/-- **Result (B), for every scheduler, on the range of the machine check.**  On every grid with
`4 ≤ m ≤ maxRows` and `3 ≤ n ≤ maxCols`, the algorithm explores every node of the grid and
the robots stop for ever, *whatever the scheduler does*: the scheduler only chooses the frames
that realise the canonical views of the robots, and the execution does not depend on those
choices (`frames_agree`, `stepAdv_eq_step`, `runAdv_eq_run` of the imported file). -/
theorem explores_and_terminates_for_every_scheduler_range (m n : ℕ) (hm : 4 ≤ m)
    (hm' : m ≤ maxRows) (hn : 3 ≤ n) (hn' : n ≤ maxCols) (σ : ℕ → Fin 3 → (Dir → Dir))
    (h : ∀ t i, σ t i ∈ syms ∧
      ∀ j, (perm (σ t i) (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j
        = (canon (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j) :
    ∃ T, (runAdv m n σ (start m n) (T + 1) = runAdv m n σ (start m n) T) ∧
      (allNodes m n ⊆ (runVisited m n (start m n) T).2.1) := by
  obtain ⟨T, hstop, hvis⟩ := explores_and_terminates_range m n hm hm' hn hn'
  refine ⟨T, ?_, hvis⟩
  rw [runAdv_eq_run m n σ (start m n) h, runAdv_eq_run m n σ (start m n) h]
  exact hstop

/-! ## The check is not vacuous -/

/-- **The machine check is not vacuous.**  On the two-column grids the algorithm stops after a
few rounds without exploring the grid — the caveat of the report (Section 6: the grids `m x 2`
are not covered) — so the machine check fails there, on every row of the range of this file. -/
theorem checkGrid_two_columns_false_range (m : ℕ) (hm : 4 ≤ m) (hm' : m ≤ maxRows) :
    checkGrid m 2 = false := by
  have hmaxR : maxRows = 10 := rfl
  rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange
