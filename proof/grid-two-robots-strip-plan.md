# Two-robot grid impossibility: the strip lemma is proved (5 Nov 2026)

**Status: done.** `StripNS alg` is proved for every two-robot algorithm
(`GridTwoRobotsStrip.stripNS`), and with it `TwoRobotsFail` and the agent complexity 3 of
`grid-fsync-stop` (`GridTwoRobotsTheorem.twoRobotsFail`, `agentComplexity_three_grid`).  No
`sorry`; every export depends only on `propext`, `Classical.choice`, `Quot.sound`;
`lake build MobilityMatters.Theorems.GridTwoRobotsTheorem` succeeds.

## The proof of `StripNS` (new files, about 2000 lines)

| file | content |
|---|---|
| `Theorems/GridTwoRobotsStripLine.lean` | Centre's line system under reversal of the axis (`negS`, `kap_negS`), towers (`kap_tower`), linearity and rebasing of the next pivot (`kap_lin`, `kap_relStep`), events now (`kap_now`). |
| `Theorems/GridTwoRobotsStripDepth.lean` | **Lemma 5, memoryless.** The canonical witness of a pair (`canonW`), the row of its next pivot (`NPR`, equal to that of any witness, `np_match`), the frames `Fr` = Centre's `F` with a reference point `ρC` chosen per round so that a turn sends the next pivot towards the nearer north/south wall; the invariant `Inv` (a horizontal pair and its next pivot are in the band of depth `Hm`), kept by a round (`inv_step`), true near a wall (`inv_entry`); columns change only in the band or at a separation (`cols_or_band`). |
| `Theorems/GridTwoRobotsStripNF.lean` | Normal forms (`nf`, `flipOf`), the relation `Rel c z o` (image by a column translation/reflection), one round of an image (`step_rel`, via `stepG_iso`/`frame_iso`), invariance of the pair predicates (`rel_inv`, `rel_dist`, ...). |
| `Theorems/GridTwoRobotsStripOrbit.lean` | The deterministic dynamics `Φ` of the normal forms (terminal configurations are fixed points), Lemma 5 along the orbit (`orbit_inv`, `asym_band`), the finite set `Bset` of band normal forms (`card ≤ card Param`, independent of `N`), and **Lemma 6** (`window_orbit`, the abstract `window` applied). |
| `Theorems/GridTwoRobotsStrip.lean` | The scheduler `σS` (frames `hOf o ∘ π0 z`, mirror bits from `traj`), its realisation in the grid (`real`, `adm_round`), safety (`safe`), the band at the end of the phase (`band_end`), the freezes (`freeze_from`), and **`stripNS`**. |
| `Theorems/GridTwoRobotsTheorem.lean` | `twoRobotsFail : TwoRobotsFail` and `agentComplexity_three_grid`. |

Constants: `K = card (St k) + 1`, `Hm = d0 + 6 + K`, `D = Hm + 4`, `W = card (Param k (Hm+1)) + 10`,
`N0 = 2 Hm + 20`.

### Simplifications against the plan below

* **No memory and no Wseq in the strip.**  The adversary uses Centre's frames with a *fresh*
  canonical witness every round; the side of a horizontal turn is fixed by choosing Centre's box
  centre `ρ` per round (`(P.1 ∓ K, P.2)`, `P` the pivot), so Centre's `sim_setup`, `sim_some`,
  `sim_none` and `choose_ok` are reused verbatim.  The depth invariant is a one-round statement
  about the next pivot's row; reversing the axis (`kap_negS`) and towers (`kap_tower`) make the
  canonical witness agree with any other.
* **Terminal configurations are fixed points of `Φ` and count as symmetric**, so the abstract
  `window` applies to the whole orbit unchanged; the real run is glued to the freeze at the first
  terminal round (`admF_glue'`: the first scheduler need only be admissible before the gluing).
* **Start orientation**: the run `traj` starts with orientation `false`; the configuration is
  the reflection of the run about the start column when the start has the second robot to the
  west (`col = r + sg o0 (traj − r)`), so no change of `GridTwoRobotsWindow` was needed.

Imports to add to `MobilityMatters.lean` (by the main session):
```
import MobilityMatters.Theorems.GridTwoRobotsStripLine
import MobilityMatters.Theorems.GridTwoRobotsStripDepth
import MobilityMatters.Theorems.GridTwoRobotsStripNF
import MobilityMatters.Theorems.GridTwoRobotsStripOrbit
import MobilityMatters.Theorems.GridTwoRobotsStrip
import MobilityMatters.Theorems.GridTwoRobotsTheorem
```
(and, if not yet there, the six imports listed in the next section).

---

# The earlier plan (kept for reference)


Status of the Lean proof of Theorem 1 of `proof/grid-two-robots.md` §4.1 (`TwoRobotsFail` of
`MobilityMatters/Survey/ExplorationLuminous/GridOpen.lean`).

## What is now proved (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

| file | content |
|---|---|
| `Theorems/GridTwoRobotsSym.lean` | `canonG_perm`: the canonical view is invariant under the 8 symmetries (for count lists of one length). `withStart`. Transposition of a square grid: `runG_tr`, `admissible_tr`. |
| `Theorems/GridTwoRobotsPhases.lean` | `runF`/`AdmF` (executions from any configuration), `glue` (`runF_glue_pre/post`, `admF_glue`), **`iterate_phases`** (phases that are safe for ever or until a good configuration give a scheduler that is safe for ever), `runF_tr`, `admF_tr`. |
| `Theorems/GridTwoRobotsFail.lean` | The modes (`Good`: separated / corner / NS / EW), `sep_phase` (Lemma 3), `corner_phase`, `ns_phase` and `ew_phase` (the latter by transposition), **`phases_ok`**, `start_good`, `pick` (the target), **`fails_of_strip : StripNS alg → ∃ N, 3 ≤ N ∧ ¬ SolvesGrid alg N N`** (uses Lemma 4 `centre` for a start far from the walls). |
| `Theorems/GridTwoRobotsFinal.lean` | **`twoRobotsFail_of_strip : (∀ alg, alg.robots = 2 → StripNS alg) → TwoRobotsFail`** and `agentComplexity_three_of_strip`. |
| `Theorems/GridTwoRobotsWindow.lean` | **The combinatorial core of Lemma 6, abstractly** (`window`): normal forms `z_t = Φ^[t] z0` evolve deterministically, the column moves by `± e z_t` (orientation flips by `fl`), the orientation is free at symmetric normal forms and chosen by look-ahead (`greedy`, towards the start column `r`). If the asymmetric normal forms of the orbit lie in a finite set `B`, every symmetric configuration of the run is within `card B + 1` of `r`. Pigeonhole `nsym_le`, greedy bound `greedy_ok`, `traj_between`. |
| `Theorems/GridTwoRobotsIso.lean` | One round is equivariant under any node map that respects what the robots see (`IsoAt`, `viewG_iso`, `frame_iso`, `stepG_iso`); instances: translations along the rows (`isoAt_shift`) and reflections in vertical lines (`isoAt_refl`) away from the east and west walls. |

Imports to add to `MobilityMatters.lean` (by the main session):
```
import MobilityMatters.Theorems.GridTwoRobotsSym
import MobilityMatters.Theorems.GridTwoRobotsPhases
import MobilityMatters.Theorems.GridTwoRobotsFail
import MobilityMatters.Theorems.GridTwoRobotsFinal
import MobilityMatters.Theorems.GridTwoRobotsIso
import MobilityMatters.Theorems.GridTwoRobotsWindow
```

## The one remaining statement: `StripNS` (Lemmas 5 and 6 of the report)

```
def StripNS (alg : GridAlgo) : Prop :=
  ∀ d0 : ℕ, ∃ D W N0 : ℕ, ∀ N, N0 ≤ N → ∀ (c : GConfig alg.colours alg.robots) (x y : ℕ),
    OnGrid N c → NSc N c → Close 5 c → RowBand N d0 c → ColFar W y c →
    D < x → x + D + 1 < N →
    ∃ σ, AdmF alg N N c σ ∧
      ((∀ t, Avoid (x, y) (runF alg N N c σ t)) ∨
        ∃ t1, 0 < t1 ∧ (∀ t < t1, Avoid (x, y) (runF alg N N c σ t)) ∧
          ¬ NSc N (runF alg N N c σ t1) ∧ RowBand N D (runF alg N N c σ t1) ∧
          Close 7 (runF alg N N c σ t1))
```
In words: an NS-phase (columns in `[3, N-4]`) that starts with the robots at distance ≤ 5,
within `d0` of the north or south wall, and with their columns at least `W` from the column `y`
of the target, never puts a robot on the target `(x, y)` (row deeper than `D`), for ever or
until the first round where a robot reaches column 2 or `N-3`; at that round the robots are
within `D` of the north/south wall and at distance ≤ 7.  `D`, `W`, `N0` may depend on the
algorithm and on `d0` (not on `N`).  This is true by the report's Lemmas 5–6 (with the
referee's corrections E2–E5).

## Plan for `StripNS`

Fix `alg` (two robots `i0`, `i1`), `d0`, the grid `N × N`.  "NS-config": columns in `[3, N-4]`.

1. **Terminal regimes** (already available).  If the robots are at distance ≥ 6:
   `separated_freeze` (each robot stays within 2 of its node).  If both are off the boundary at
   distance ≥ 2: `pair_freeze` (within 1; no inner-corner exception in NS-mode since columns
   ≥ 3).  The strip scheduler runs until the first such round and is then glued
   (`glue`, `admF_glue`) to the freeze; safety holds if that round is in the band (depth ≤ D),
   which is what Lemma 5 gives at choice points.

2. **Normal forms (makes the policy equivariant by construction).**  For an NS-config `c` with
   `δ = col(i1) − col(i0) ∈ [−7, 7]`: `nf c` puts robot `i0` in column `C0 = 3` by a translation
   (`δ ≥ 0`) or by the reflection `reflC (col(i0) + C0)` (`δ < 0`).  The adversary's frames at `c`
   are `h ∘ π0 (nf c)` (`h = id` or `rflD`), where `π0` is any frame choice on normalised
   configurations, admissible by `frame_iso`.  By `stepG_iso`:
   * `nf (c_{t+1}) = Φ (nf c_t)` for a fixed map `Φ` (**the normal forms are deterministic**,
     whatever the mirror bits);
   * `col_{i0}(c_{t+1}) = col_{i0}(c_t) + ε_t · e(nf c_t)`, `ε_t ∈ {±1}` the orientation;
   * at a configuration with `δ = 0` (both robots in one column `a`, fixed by the reflection in
     that column) both `id ∘ π0` and `rflD ∘ π0` are admissible: **the mirror bit**.  Its two
     futures have the same normal forms and mirror-image columns about `a`.

3. **Depth (Lemma 5)** — a statement about the deterministic orbit of `Φ` only.  `π0` on an
   off-boundary pair = Centre's frames (`F`, `sim_setup`, `sim_some`, `sim_none` of
   `GridTwoRobotsCentre.lean`, with a fresh witness `⟨toZ pos i0, v, s, 0, 0⟩` each round), but
   the side of a **horizontal turn** chosen by the row of the next pivot (`kap`): towards the
   nearer north/south wall (Centre's `chooseAx` with only the row coordinate; `choose_ok`
   becomes "|row − wall row| does not increase").  Iso: separate (then step 1).  On every
   other normalised configuration (a robot on row 0 or `N−1`): the canonical frames of the
   normal form.  Invariant (as Centre's `Inv`, row coordinate only): every pivot of an
   off-boundary stretch has depth ≤ `max(d0, 8) + K`, `K = card (St k) + 1`; positions in a
   finite stretch are within `K` of the pivot; an infinite stretch is a run (a vertical pair
   that drifts until a robot is on row 0 or `N−1`; Centre's `dsum_bounded`/`x_bound`), or a
   horizontal oscillation/drift in its (shallow) row.  Consequence: **every configuration with
   `δ ≠ 0`, and every configuration where a robot changes column, has depth ≤ D :=
   max(d0, 8) + 2K + 8**; deep configurations are vertical runs (`δ = 0`, no column change).

4. **Window (Lemma 6)** — a statement about the normal forms and the mirror bits.  The abstract
   argument is **done** (`GridTwoRobotsWindow.window`); what remains is to instantiate it: `Z` =
   normalised configurations, `Φ`, `e`, `fl` from step 2, `sym` = "δ = 0", `B` = the band
   normal forms (step 3 shows the asymmetric ones are in it), and to realise `traj`'s bits as
   frames (`id ∘ π0` or `rflD ∘ π0` at `δ = 0`).  `traj` starts with orientation `false`; for a
   start with `δ < 0`, reflect the phase first (`isoAt_refl`) or generalise `traj 0`.
   * Band normal forms: `δ ∈ [0, 7]`, rows within `D` of a wall, colours: at most
     `S = 2·(2D+2)²·8·k²` of them (a finite set independent of `N`).
   * Pigeonhole (as Centre's `repeat_`/`find_lt`, for `Φ` on this finite set): from any band
     normal form, the next normal form with `δ = 0` comes within `S` rounds or never (if never
     within `S`, a normal form repeats, the orbit is periodic, and contains no `δ = 0`).
     Hence between two symmetric configurations the column of `i0` changes by ≤ `S`.
   * Mirror bits by look-ahead (Centre's `kap`, on `Φ`): at a mirror bit in column `a`, the
     next symmetric configuration is in column `a + A` or `a − A` (`A` computed from the normal
     forms); choose the one nearer the start column `r` (attraction; repulsion from `y` works
     too).  Then every symmetric column is within `S + 8` of `r`.
   * A configuration with `δ ≠ 0` is in the band (step 3), so it is not the target; a deep
     configuration is symmetric, so its column is within `S + 8` of `r`, hence not `y` when
     `W > S + 8`.  So **D and W := S + 16 work**; the phase ends (column 2 or `N−3`) only
     at a column change, hence in the band, and the robots are then at distance ≤ 7 (a round
     after distance ≤ 5, or step 1 applies).

Estimated size: normal forms and their determinism (step 2) 400 lines; depth (step 3) 900
lines (reusing Centre's line system and its simulation lemmas); window (step 4) 500 lines;
gluing with the freezes and the final statement 300 lines.

## Changes from the report (all simplifications allowed by `TwoRobotsFail` needing one grid)

* Square grid `N × N` with `N` chosen after the algorithm; the target node is chosen after the
  start (one of three candidates per coordinate, `pick`), far from the start and the walls.
* The EW-mode is the NS-mode of the transposed configuration (`runF_tr`), so only one strip
  lemma is needed.
* Phases need no memory: the iteration (`iterate_phases`) restarts from any good
  configuration; the reference of a later phase is the start column of that phase.
* Lemma 4 (`centre`) is used only for a start far from all walls; afterwards every phase
  starts near a wall.
