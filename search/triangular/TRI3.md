# Three robots, light only, φ = 1, self-inconsistent frames — `tri3.py` (12 Nov 2026)

Non-vacuity witness for `lb_Das2025Triangular_triangular_fsync_perpetual_0` (one robot cannot
explore; the variant has no chirality, so the adversary gives each robot any of the twelve frames,
mirrors included, in every round).  Not the paper's algorithm (AV123RL needs robots that keep
their chirality and has two robots; whether two self-inconsistent robots can do it is the
survey's open question).

* **Team**: a unit triangle — `A` (back) and `B` (front) on a column, `C` (marker) in the next
  column on the sweep side.  `t = B − A` (travel), `c = C − A`; every move is a combination of
  `t` and `c`, so the rule is the same in every frame (rotations and mirrors are linear).
* **Travel** in two rounds: check (`B` looks at `B + t`: `b1` go, or `bE1`/`bE2` end, telling
  whether `B + c` exists; `C` shows `cF`/`cN`: whether the column beyond it exists), then go (all
  three step `t`).  `C + t` exists whenever `B + t` does (checked by cases on the columns).
* **Turn** in one round, the roles reassigned, the pair moving into `C`'s column:

| B, C | A moves | B moves | C moves | new roles |
|---|---|---|---|---|
| `bE1`, `cF` | `c` | `c` | `c` | A→B', B→A', C→C' |
| `bE1`, `cN` | `t` | `c` | — | A→C', B→A', C→B' |
| `bE2`, `cF` | `c − t` | `c − t` | `c − t` | A→B', B→A', C→C' |
| `bE2`, `cN` | — | `c − t` | `−t` | A→C', B→A', C→B' |

* **Start**: `A (0,0)`, `B (0,1)`, `C (1,0)`, all coloured `ini`; round 0 assigns the roles (by the
  number of visible nodes: 2, 4, 5).  Colours: 8.

**Simulation** (`tri3.py lo hi`, φ = 1, random rotations and mirrors, three seeds per grid):
every grid `3 ≤ a, b ≤ 16`, no failure; period `4(a − 1)(b − 1)`, entered after 2 rounds.
