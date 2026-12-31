# Theorem 3 of [Bramas2023Chirality] with locally-defined initial configurations — and a Lean proof that two colours suffice

Model: two robots, two colours, FSYNC, φ = 1, common chirality (rotations), self-inconsistent
frames. Simulator: `sim.py`. Its views and codes are those of `../grid-perpetual/theorem3_thin.c`,
and it has R1 built in: a robot stays at a symmetric view, so every run is deterministic.

## Part 1: initial configurations

**(b) The paper's definitions.** `pdftotext` of `Bramas2023Chirality.pdf`:
- **§2.3 (l. 250–257).** An algorithm is `(Cl, Init, T)`, and `Init(G)` is *any* non-empty set
  of configurations of `G`.
- **§2.4 (l. 275–278).** PFGE asks for every grid with at least `n` lines and `n` columns, and
  for every `C0 ∈ Init(G)`.
- **§2.7 (l. 326–334).** A *locally-defined* set is "defined by colors and relative positions of
  the robots only": any two initial configurations differ by a translation of all robots, and the
  set is closed under such translations. So a local pattern **cannot mention walls**. The
  paper's corner starts are not local in this sense. The paper itself uses non-local starts
  (Fig. 33, l. 898–901) and says that adding configurations "may become no more
  locally-defined" (l. 282).
- **The impossibility results quantify over every algorithm, with any `Init`.** Lemma 1 even adds
  a non-local configuration to `Init`.

So **a designated start per grid is already inside the paper's model of Theorem 3.** The local
question below is a strengthening.

**(a) The 25-view table `NEW_EXCL` does not work from a locally-defined Init.** Its large-grid
pattern is colour 1 on `(0,0)` and colour 0 on `(0,3)`. Placed in the open, both robots are free
and freeze, and in every rotation most placements fail (`placements.py`, log
`placements_new_excl.log`; for example 8/40 on 8 × 8). With the adjacent pattern (0, then 1 to
the east), only the two placements next to the south-east corner fail on grids with sides ≥ 4,
but every placement fails on thin grids (`adj_check.py`, log `adj_check_new_excl.log`).

**Which patterns can work at all.** Place the pattern deep inside a large grid.
- **Robots that do not see each other.** Two free robots are frozen by the scheduler (Theorem 1
  argument).
- **Adjacent robots of the same colour.** By Lemma 2 their midpoint never moves.
- So the only candidate is **an adjacent pair of different colours.** By the quarter and half
  turns of the grid family, all four orientations are equivalent.

**(c) Search (`local_search.c`).** A lazy DFS asks that every placement of the pattern P =
{0 on (r,c), 1 on (r,c+1)} reach a covering cycle, with no tower and no edge swap.
- **Fixing the used views of `NEW_EXCL`** (`unfix_runs.sh`, `unfix2.sh`):
  - with all 20 fixed, the search is exhausted;
  - freeing one view works for sides 4..9;
  - freeing two works for every grid 2..9.
- **Five tables were found**, `found_*.txt`, after about 3 CPU-minutes for the whole of Part 1.
- **The table used, `found_6_10.txt`, has 30 views.** `validate_local.py found_6_10.txt 2 24`
  (log `validate_found_6_10.log`, independent Python) checks every m × n grid with
  2 ≤ m, n ≤ 24 and every placement of P and of its four rotations: **330 096 placements, 0
  failures**. Each one reaches a cycle that covers the grid, meets no tower and no edge swap, and
  meets no view outside the table. The table never moves at a symmetric view.

**Verdict (simulation, sides ≤ 24).** The paper's Theorem 3 fails in its own model even with a
locally-defined Init. It already fails with its general `Init`, and that case is proved in Lean
below.

## Part 2: the Lean proof (for every grid)

The table `found_6_10` is `tab` in `MobilityMatters/Theorems/GridPerpetualTwoColourTable.lean`,
printed by `gen_lean_table.py`. The generic proof was designed from simulation:
- `macro_check.py`, `special_check.py`: the macro lemmas hold for all sizes up to 29;
- `cover_claims.py`, `cover3.py`: the coverage claims suffice.

| file | content |
|---|---|
| `GridPerpetualTwoColourTable.lean` | the rule `Rw`; `Rw_rot` (`decide`, 10 000 cases); the step on states `nextS`; `nextS_sigma` (quarter turn), `nextS_swap`; tours; `often_of_tour` |
| `…Walk.lean` | one-round evaluation (`mvR_adj`, `mvR_far`); run, split, two walkers (`tour_walkers`), meeting; **`tour_V1`** (SR c → NR (n−3−c)); **`tour_T`**; **`tour_N`** (half turn of V1); **`chainS`**; wall run and **`tour_S4`**; **`tour_phase`** |
| `…Main.lean` | **`tour_sweep`**; **`tour_round`**; coverage (`LC_SwV`, `cover_one`, `cover_two`); **`tour_closed`** (m, n ≥ 4, not 5 × 5) |
| `…Thin.lean` | `tour_S3a`, `tour_S3b`, `cover3`, **`tour_closed3`** (3 × n, n ≥ 5) |
| `…Two.lean` | **`tour_closed2`** (2 × n, n ≥ 3) |
| `…Solves.lean` | designated starts `s0`; `small_ok` (the 16 grids with sides ≤ 5, by `decide +kernel`); `runC_iter`; **`twoColAlgo_solves : ∀ m n ≥ 2, PerpC twoColAlgo m n`** |
| `Survey/ExplorationLuminous/GeneratedGridPerpetualRefute.lean` | `two_colours_chirality` (Claim), **`not_lb_colours_chirality`**, **`not_optimal_colours_chirality`** |

`lake build MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualRefute` exits with
code 0. The axioms are `propext, Classical.choice, Quot.sound`. There is no `sorry` and no
`native_decide`.

## Caveats

- **Simulation only.** Exclusivity (no tower or swap) and the locally-defined Init are checked in
  simulation for sides ≤ 24, not in Lean. The Lean model allows towers and designates the start.
- **The model is otherwise the paper's.**
  - The rule is relational, so it is well-defined (it never depends on the frame).
  - At φ = 1, opacity is irrelevant.
