# One colour, four robots: no terminating ring exploration under SSYNC (`OneColourGap` at `k = 4`)

Date: 6 November 2026. Lean: `MobilityMatters/Survey/ExplorationLuminous/OneColourFour.lean`.
Code: `search/ring-async-stop-one-colour/k4_lasso.py`, `k4_gen_lean.py`. Earlier work:
`proof/ring-async-stop-one-colour.md` (the gap) and `proof/ring-async-stop-search-results.md`
(the search, commit 15609f1).

## 0. Status

* **Proved, and formalised:** for every well-defined one-colour rule table for **four** robots
  (`φ = 1`, exact counts, towers allowed), either every start on `C_5` or every start on `C_6`
  has a fair SSYNC execution that is not a terminating exploration. Which ring depends on one
  entry. If an isolated robot (view `0(1)0`) has a moving rule, `C_5` fails. If it has none (or
  a `stay`), `C_6` fails.
* Consequences, in Lean:
  * `oneColourGap_four`: `OneColourGapSSYNC` holds for teams of exactly four robots;
  * `oneColourGap_four_async`: the ASYNC `OneColourGap` holds for teams of four robots.
* **Not proved:** `OneColourGap` for teams of `k ≥ 5`. The row
  `optimal_colours_ring_async_stop` stays **STATED ONLY**.
* **How short the proof is.** The proof is a case analysis on the start shape and on the
  rule entries, as planned. It is not short:
  * it has 26 start shapes and **247 leaves**: 105 on `C_5` and 142 on `C_6`;
  * each leaf is an explicit adversary schedule of a few count-level steps, which a reader can
    check by hand in under a minute.
  
  The structure (Sections 4.1–4.4) is short. The leaves are listed in the Appendix. The same
  run produces the Appendix and the Lean data, and the Lean kernel checks every leaf.
  Section 5.3 has a variant that uses one robot per step only. It also closes, but it needs
  about 5,100 leaves.

## 1. The model

The model is that of `Papers/Ooshita2022Ring.lean`, the one used by `OneColourGapSSYNC`:
* **Robots and views.** There are four robots on the ring `C_n` with one colour, so the light
  carries nothing. With `φ = 1` a robot sees the exact numbers `l, o, r` of robots on its left
  neighbour, its own node and its right neighbour. Write this view `l(o)r`. There is no
  chirality.
* **Rule tables.** A rule table is well-defined (`WellDefined`): the views `l(o)r` and `r(o)l`
  get mirrored rules, and a symmetric view `l(o)l` gets `none`, `stay` or `← ∨ →`.
* **Starts.** A start is any configuration (towers allowed), chosen by the algorithm on each
  ring.
* **Scheduler.** The scheduler is fair SSYNC (`Execution`): at each step any non-empty set of
  robots executes a full cycle, the scheduler picks the side of every `← ∨ →`, and every robot
  is active infinitely often.
* **Success** is `ExploresTerminating`: every node is visited, and from some time on no robot
  is enabled. A robot with a `stay` rule is enabled.

The ASYNC statement follows from the SSYNC one: an ASYNC solution is an SSYNC solution
(`solvesSSYNC_term_of_solvesASYNC`).

## 2. The literature

No new literature search was made for this note; the user asked for the hand proof first. The
check in `proof/ring-async-stop-one-colour.md` §3 stands:
* [Datta2013Local], Theorem 3.1, proves the SSYNC impossibility for oblivious robots with
  `φ = 1`, but only for protocols that must succeed from **every towerless** start.
* The survey's variant designates the start and allows towers.
* No paper found there treats one-colour terminating exploration from a designated start with
  towers.

So, as far as that check goes, the `k = 4` case of the gap was open before this note.
Confidence that it was not already settled in this exact model: moderate to high (the same as
that report's).

## 3. The method

The search (`proof/ring-async-stop-search-results.md`) showed four things:
* every table fails on `C_5` or on `C_6`;
* the 810 tables that survive `C_5` all have `0(1)0 = N`;
* the one-robot-per-step adversary already suffices;
* failures are early stops or livelocks.

That suggested a split on the single entry `0(1)0`. A small proof-tree builder tested it: on
partial tables, it branches lazily on the entries of the views that actually occur
(`k4_lasso.py`; about 3 CPU-seconds in total). The split works:
* every table with `0(1)0` moving fails from **every** start on `C_5`;
* every table with `0(1)0` not moving fails from every start on `C_6`.

The second claim is stronger than what the search established. The search only ran `C_6` on
the 810 survivors of `C_5`.

## 4. The result and its proof

**Theorem** (`four_fail_C5_or_C6`). Let `A` be a well-defined one-colour rule table for four
robots.
* If `A(0(1)0)` is `← ∨ →`, then from every start on `C_5` some fair SSYNC execution is not a
  terminating exploration.
* Otherwise (`A(0(1)0)` is `none` or `stay`), the same holds on `C_6`.

**Corollary** (`four_one_colour_fail`, `oneColourGap_four`, `oneColourGap_four_async`). No
one-colour algorithm with four robots explores every ring `C_n`, `n ≥ 3`, and terminates
under SSYNC, whatever start it designates on each ring. Hence it does not do so under ASYNC
either.

### 4.1 Count level and partial tables

**Count level.** With one colour, all the robots on a node see the same view and follow the
same rule (`view_fwd`). So the only things that matter are:
* the **count vector** of a configuration (written `c_0 c_1 … c_{n-1}`);
* the rule entries of the 13 canonical views `l(o)r` with `l ≤ r` and `l + o + r ≤ 4`.

**Partial tables.** A *partial table* assigns some canonical views one of these entries:
* `N`: no movement, that is `none` or `stay`;
* `S`: toward the neighbour with fewer robots. An asymmetric `← ∨ →` also counts as `S`, since
  the adversary may always choose that side;
* `B`: toward the neighbour with more robots;
* `E`: `← ∨ →` on a symmetric view.

Every well-defined table matches exactly one branch of every split:
* a symmetric view is `N` or `E`;
* an asymmetric view is `N`, `S` or `B`.

See `ent_sym`, `ent_asym`, `Consistent` and `Matches`.

The two reductions W1 (`stay` → `none`) and W2 (asymmetric `← ∨ →` → toward the smaller
side) of the search are not used as reductions. They are absorbed in the matching relation:
* a `stay` robot never moves, and it is only ever activated as a non-mover;
* an asymmetric `← ∨ →` robot is sent to the side that `S` names.

### 4.2 Adversary schedules (lassos)

**Steps.** A count-level **step** says, for every node `x`, how many of its robots move left
(`[x<j]`) and how many move right (`[x>j]`). Only sides that the entry of `x` allows may be
used. In the labelled configuration, the robots of `x` are ordered by index, and the first
ones move. Every robot whose entry is `N` is activated as well; it stays put. By `cnt_step`,
the counts afterwards are the predicted ones.

**Lassos.** A **lasso** is a prefix of steps followed by a cycle that returns to the count
vector where it began.

**Lemma (lasso; `lexec`, `lasso_fails`).** Suppose a lasso from the count vector of `c₀` has
these properties:
1. every step moves a robot or activates a known-`N` robot;
2. every node is, at some step of the cycle, **empty**, **known-`N`**, or **fully activated**
   (all its robots move);
3. some node is never occupied on the lasso, **or** the cycle moves a robot.

Then some fair SSYNC execution from `c₀` is not a terminating exploration.

*Proof.* Repeat the cycle for ever.
* *Fairness.* Suppose a robot is never activated after time `t`. Then it stays on one node `x`
  for ever, so `x` is never empty. By condition 2, within one period `x` is known-`N` or fully
  activated. In both cases the robot is activated, a contradiction.
* *Failure, first case.* If a node is never occupied, the execution is not an exploration.
* *Failure, second case.* If the cycle moves a robot, that robot is enabled once in every
  period, so no suffix of the execution is terminal. ∎

**Special case: early stop.** An *early stop* is the special case where the cycle is one idle
step at a **frozen** configuration (every occupied view known to be `N`) and some node was
never occupied. The search called this failure (b). It is written `stop:` in the Appendix,
and `loop:` marks the general case.

### 4.3 The split

The entry `0(1)0` (an isolated robot) is `N` or `E` (`split010`). The two parts of the proof
are:
* **Part A:** `0(1)0 = E` on `C_5`;
* **Part B:** `0(1)0 = N` on `C_6`.

Each part has one decision tree per **start shape** (count vectors up to rotation and
reflection): 10 shapes on `C_5` and 16 on `C_6`. A tree branches on the entry of a view that
occurs, and each leaf is a lasso. In Lean, `checkAll` maps the shape trees to every one of the
70 (respectively 126) count vectors of sum 4, by the 10 (respectively 12) symmetries, and
checks each leaf.

### 4.4 Worked cases

The following are taken from the Appendix and checked by hand. Steps are written in brackets;
for example, `[4<4]` means that the 4 robots of node 4 move left.

**Part A, `C_5`, isolated robots move.**
* **Start `00004`** (a tower of four).
  * If `0(4)0 = N`, the start is frozen and nodes 0–3 are never visited.
  * If `0(4)0 = E`, the scheduler moves the whole tower left and back for ever: `00004`,
    `[4<4]`, `00040`, `[3>4]`, `00004`. Every robot moves in every step.
* **Start `00103`** (a tower of three and a single robot).
  * The single robot is isolated, so it moves. The scheduler shuttles it: `00103`, `[2<]`,
    `01003`, `[1>]`, `00103`.
  * If `0(3)0 = N`, the tower is known-`N` and is activated at every step without moving, so
    the schedule is fair. It never terminates.
  * If `0(3)0 = E`, the tower also bounces, once per period.
* **Start `01111`** (towerless: the case of [Datta2013Local]).
  * If `0(1)1 = 1(1)1 = N`, the start is frozen and node 0 is never visited.
  * If `1(1)1 = E` (and `0(1)1 = N`), the two middle robots swap for ever (`[2>,3<]`). The
    end robots are known-`N`, and node 0 is empty.
  * If `0(1)1 = S`, an end robot steps into the hole and back, and then the hole is passed
    once round the ring, so every robot gets its turn.
  * If `0(1)1 = B`, the end robots join the middle ones: `[1>,4<]` gives `00220`. Then:
    * `0(2)2 = N` freezes it, and node 0 is never visited;
    * `0(2)2 = B` makes the two towers swap for ever;
    * `0(2)2 = S` leads to the longer cycles listed in the Appendix.

**Part B, `C_6`, isolated robots do not move.**
* **Start `011011`** (two pairs).
  * If `0(1)1 = N`, it is frozen and nodes 0 and 3 are never visited.
  * If `0(1)1 = B`, the two pairs swap internally for ever (`[4>,5<]`, `[1>,2<]`).
  * If `0(1)1 = S`, a longer fair cycle exists (Appendix).
* **Start `000121`** (a tower of two with one robot on each side). This is the shape that wins
  on `C_5` for the 810 survivors. Here, take `1(2)1 = N`, `0(1)2 = S`, `0(2)1 = N` and
  `0(2)0 = N`.
  * The two side robots step away: `[3<,5>]` gives `101020`.
  * The robot on node 0 and the robot on node 2 are now isolated, so they are frozen. The
    tower sees `0(2)0 = N`.
  * The configuration is frozen, and node 1 was never occupied.

  On `C_5` the same two steps cover the ring. On `C_6` they leave a hole. That is the whole
  reason why the 810 survivors die.

## 5. Computer checks

### 5.1 The Lean kernel

`OneColourFour.lean` checks every leaf with `decide +kernel`:
* `check5`: the 105 leaves, mapped to all 70 count vectors on `C_5`;
* `check6`: the 142 leaves, mapped to all 126 count vectors on `C_6`.

The checker is proved sound once (§2–§6 of the file), against the model's own `Execution`,
`ExploresTerminating`, `SolvesSSYNC` and `RingAlgo`. So **no step of the case analysis rests
on an unverified program**.

| command | exit | time |
|---|---|---|
| `lake build MobilityMatters.Survey.ExplorationLuminous.OneColourFour` | 0 | 35 s for the module (about 38 s wall clock) |

The module has no `sorry` and no warnings. `#print axioms` gives:
* `check5`, `check6`: `propext`;
* `four_fail_C5_or_C6`, `four_one_colour_fail`, `oneColourGap_four`,
  `oneColourGap_four_async`: `propext`, `Classical.choice`, `Quot.sound`.

### 5.2 Generation

`BD=2 .venv/bin/python k4_gen_lean.py out.lean out.md` takes about 3.3 CPU-seconds. It writes
the Lean data (`shapes5`, `shapes6`) and the Appendix from the same trees. A second run gave
identical data.

### 5.3 Agreement with the search

* Part A agrees with the search: all 810 tables that survive `C_5` have `0(1)0 = N`
  (`logs/stage4_mining.txt`).
* Part B agrees with the search: those 810 tables die on `C_6`. Part B also covers the tables
  with `0(1)0 = N` that already die on `C_5`.

**One robot per step.** The one-robot-per-step adversary also closes every case with these
certificates (`SINGLE=1 BD=2 python k4_lasso.py …`, 22 CPU-s). The trees grow to 1,818 leaves
on `C_5` and 3,297 on `C_6`, so the proof uses SSYNC steps that move several robots at once.

Total CPU for this note: about 1 CPU-minute of Python and about 5 CPU-minutes of Lean
elaboration.

## 6. Caveats

* **The hand proof is long.** It is short in structure, a lemma and a split, but it has 247
  leaves. Each leaf is checkable by hand, and all of them are checked by the kernel. I did not
  find a uniform argument that replaces the trees.
* **The Appendix is generated** by the same run as the Lean data, so it is a faithful listing.
  It is not a separately written proof.
* **Rings.** The theorem uses `C_5` and `C_6` only. A table that fails on `C_6` might succeed
  on `C_5`; that does not matter, because an algorithm must work on every ring.

## 7. What remains open

* `OneColourGap` for `k ≥ 5`, so the row stays STATED ONLY. The `k = 5` pilot of the search
  found no survivor, but it closed only 5.8 % of the table space.
* Whether the split on `0(1)0` generalises, with `C_{k+1}` and `C_{k+2}`, is untested.
* A uniform (Datta-style) argument for all `k` is not in hand.

## Appendix: the 247 leaves

**How to read the Appendix.**
* A start is a count vector `c_0 … c_{n-1}`.
* `[x<j]` (`[x>j]`) moves `j` robots of node `x` to `x − 1` (`x + 1`), and `j = 1` is omitted.
* `stop:` lists a path to a frozen configuration, with the nodes never occupied.
* `loop: P, then for ever C` is a prefix `P` followed by the cycle `C`, which returns to the
  last configuration of `P`.
* Entries are those of §4.1. Every cycle meets the fairness condition 2 of §4.2. The cycles are
  built from fairness witnesses, so they are not always the shortest ones.

### Part A: `C_5`, `0(1)0 = E`

**Start `00004`** (2 leaves)

- `0(4)0 = N`: stop: 00004 (frozen; nodes 0, 1, 2, 3 never occupied)
- `0(4)0 = E`: loop: 00004, then for ever [4<4] 00040 [3>4] 00004

**Start `00013`** (7 leaves)

- `0(1)3 = N`:
  - `0(3)1 = N`: stop: 00013 (frozen; nodes 0, 1, 2 never occupied)
  - `0(3)1 = S`: loop: 00013, then for ever [4>3] 30010 [3<] 30100 [2<] 31000 [0<3] 01003 [1>] 00103 [2>] 00013
  - `0(3)1 = B`: loop: 00013, then for ever [4<2] 00031 [3>2] 00013
- `0(1)3 = S`:
  - `0(3)0 = N`: loop: 00013, then for ever [3<] 00103 [2<] 01003 [1<] 10003 [0>] 01003 [1>] 00103 [2>] 00013
  - `0(3)0 = E`: loop: 00013, then for ever [3<] 00103 [4>3] 30100 [0>3] 03100 [2>] 03010 [1>3,3>] 00301 [2>3] 00031 [4>] 10030 [0<,3>2] 00013
- `0(1)3 = B`:
  - `0(4)0 = N`: stop: 00013 [3>] 00004 (frozen; nodes 0, 1, 2 never occupied)
  - `0(4)0 = E`: loop: 00013, then for ever [3>] 00004 [4>4] 40000 [0<,0>3] 03001 [4>] 13000 [0>] 04000 [1<3,1>] 30100 [2>] 30010 [3>] 30001 [4>] 40000 [0<4] 00004 [4<] 00013

**Start `00022`** (4 leaves)

- `0(2)2 = N`: stop: 00022 (frozen; nodes 0, 1, 2 never occupied)
- `0(2)2 = S`:
  - `0(2)0 = N`: stop: 00022 [4>2] 20020 (frozen; nodes 1, 2 never occupied)
  - `0(2)0 = E`: loop: 00022, then for ever [3<2] 00202 [4>2] 20200 [0<2] 00202 [2>2] 00022
- `0(2)2 = B`: loop: 00022, then for ever [3>,4<] 00022 [3>2,4<2] 00022

**Start `00103`** (2 leaves)

- `0(3)0 = N`: loop: 00103, then for ever [2<] 01003 [1>] 00103
- `0(3)0 = E`: loop: 00103, then for ever [2<] 01003 [4<3] 01030 [3>3] 01003 [1>] 00103

**Start `00112`** (43 leaves)

- `1(1)2 = N`:
  - `0(1)1 = N`:
    - `0(2)1 = N`: stop: 00112 (frozen; nodes 0, 1 never occupied)
    - `0(2)1 = S`:
      - `1(1)1 = N`: stop: 00112 [4>] 10111 (frozen; node 1 never occupied)
      - `1(1)1 = E`: loop: 00112, then for ever [4>] 10111 [4<] 10120 [0>,3>] 01111 [2>,3>] 01012 [4>] 11011 [0<] 01012 [1>] 00112 [4>] 10111 [4<] 10120 [0>,3>] 01111 [2>] 01021 [3<2] 01201 [2>] 01111 [2>,3>] 01012 [4>2] 21010 [0<2] 01012 [1>] 00112
    - `0(2)1 = B`:
      - `0(1)2 = N`:
        - `1(2)1 = N`: stop: 00112 [4<] 00121 (frozen; nodes 0, 1 never occupied)
        - `1(2)1 = E`: loop: 00112, then for ever [4<] 00121 [3<] 00211 [2>] 00121 [3>] 00112
      - `0(1)2 = S`: loop: 00112, then for ever [4<] 00121 [2<] 01021 [3>] 01012 [4<] 01021 [1>] 00121 [2<] 01021 [3>2,4>] 11002 [4>] 21001 [1>] 20101 [0<2,4<] 00112
      - `0(1)2 = B`:
        - `1(2)1 = N`:
          - `0(1)3 = N`:
            - `0(3)1 = N`: stop: 00112 [4<2] 00130 (frozen; nodes 0, 1 never occupied)
            - `0(3)1 = S`: loop: 00112, then for ever [4<2] 00130 [3>3] 00103 [2>] 00013 [4>2] 20011 [0<2] 00013 [4>2] 20011 [0<] 10012 [3>] 10003 [4<3] 10030 [0>] 01030 [1>] 00130 [3>2] 00112
            - `0(3)1 = B`: loop: 00112 [4<2] 00130, then for ever [3<2] 00310 [2>2] 00130
          - `0(1)3 = S`:
            - `0(3)1 = N`: loop: 00112 [4<2] 00130, then for ever [2<] 01030 [1<] 10030 [0<] 00031 [4>] 10030 [0>] 01030 [1>] 00130
            - `0(3)1 = S`: loop: 00112, then for ever [4<2] 00130 [2<,3>] 01021 [4<] 01030 [1>] 00130 [2<,3>] 01021 [1>] 00121 [4<] 00130 [2<,3>] 01021 [3>2] 01003 [1<] 10003 [0>,4<] 01012 [1>] 00112
            - `0(3)1 = B`: loop: 00112, then for ever [4<2] 00130 [2<,3<] 01120 [3<] 01210 [1>] 00310 [2>2] 00130 [2<,3<] 01120 [3<2] 01300 [1<,2<3] 13000 [0<,1<3] 30001 [0<3,4<] 00013 [3<,4<] 00112
          - `0(1)3 = B`:
            - `0(3)1 = N`:
              - `0(4)0 = N`: stop: 00112 [4<] 00121 [2>,4<] 00040 (frozen; nodes 0, 1 never occupied)
              - `0(4)0 = E`: loop: 00112, then for ever [4<] 00121 [2>,4<] 00040 [3<2,3>] 00211 [2>] 00121 [2>,4<] 00040 [3<2,3>] 00211 [2>2] 00031 [4<] 00040 [3<,3>2] 00112
            - `0(3)1 = S`: loop: 00112, then for ever [4<2] 00130 [2>,3>3] 00013 [4>2] 20011 [0<2] 00013 [4>2] 20011 [0<] 10012 [3>] 10003 [0<,4<3] 00031 [3<,4<] 00130 [3>2] 00112
            - `0(3)1 = B`: loop: 00112 [4<2] 00130, then for ever [3<2] 00310 [2>,3<] 00310 [2>3,3<] 00130
        - `1(2)1 = E`: loop: 00112, then for ever [4<] 00121 [3<] 00211 [2>] 00121 [2>,3<] 00121 [3>] 00112
  - `0(1)1 = S`:
    - `0(2)1 = N`: loop: 00112, then for ever [2<] 01012 [1>] 00112
    - `0(2)1 = S`: loop: 00112, then for ever [2<,4>] 11011 [1>,3<] 10201 [4<] 10210 [0<] 00211 [4>] 10210 [0<] 00211 [2<2] 02011 [3<] 02101 [1<,4>] 21100 [0<2,2>] 01012 [1>] 00112
    - `0(2)1 = B`: loop: 00112, then for ever [2<] 01012 [1<,4<] 10021 [0>] 01021 [1>,3>] 00112
  - `0(1)1 = B`:
    - `0(2)1 = N`:
      - `0(2)2 = N`: stop: 00112 [2>] 00022 (frozen; nodes 0, 1 never occupied)
      - `0(2)2 = S`: loop: 00112, then for ever [2>] 00022 [3<,4>] 10111 [0<] 00112 [2>] 00022 [3<,4>] 10111 [2>] 10021 [0<] 00022 [3<] 00112
      - `0(2)2 = B`: loop: 00112 [2>] 00022, then for ever [3>,4<] 00022 [3>2,4<2] 00022
    - `0(2)1 = S`: loop: 00112, then for ever [2>,4>] 10021 [0<,3<] 00112 [2>,4>] 10021 [3<] 10111 [0<] 00112 [4>] 10111 [0<] 00112
    - `0(2)1 = B`:
      - `0(1)2 = N`:
        - `1(2)1 = N`: stop: 00112 [4<] 00121 (frozen; nodes 0, 1 never occupied)
        - `1(2)1 = E`: loop: 00112, then for ever [4<] 00121 [3<] 00211 [2>] 00121 [3>] 00112
      - `0(1)2 = S`: loop: 00112, then for ever [4<] 00121 [2<] 01021 [3>] 01012 [4<] 01021 [1>] 00121 [2<] 01021 [3>2,4>] 11002 [4>] 21001 [1>] 20101 [0<2,2<,4<] 01012 [4<] 01021 [3>,4>] 11011 [3>] 11002 [4>] 21001 [1>] 20101 [0<2,4<] 00112
      - `0(1)2 = B`:
        - `1(2)1 = N`:
          - `0(1)3 = N`:
            - `0(3)1 = N`: stop: 00112 [4<2] 00130 (frozen; nodes 0, 1 never occupied)
            - `0(3)1 = S`: loop: 00112, then for ever [4<2] 00130 [3>3] 00103 [2>] 00013 [4>2] 20011 [0<2] 00013 [4>2] 20011 [0<] 10012 [0<] 00013 [4>2] 20011 [0<,3>] 10003 [4<3] 10030 [0>] 01030 [1>] 00130 [3>2] 00112
            - `0(3)1 = B`: loop: 00112 [4<2] 00130, then for ever [3<2] 00310 [2>2] 00130
          - `0(1)3 = S`:
            - `0(3)1 = N`: loop: 00112 [4<2] 00130, then for ever [2<] 01030 [1<] 10030 [0<] 00031 [4>] 10030 [0>] 01030 [1>] 00130
            - `0(3)1 = S`: loop: 00112, then for ever [4<2] 00130 [2<,3>] 01021 [4<] 01030 [1>] 00130 [2<,3>] 01021 [1>] 00121 [4<] 00130 [2<,3>] 01021 [3>2] 01003 [1<] 10003 [0>,4<] 01012 [1>] 00112
            - `0(3)1 = B`: loop: 00112, then for ever [4<2] 00130 [2<,3<] 01120 [3<] 01210 [1>] 00310 [2>2] 00130 [2<,3<] 01120 [1>,3<] 00310 [2>2] 00130 [2<,3<] 01120 [3<2] 01300 [1<,2<3] 13000 [0<,1<3] 30001 [0<3,4<] 00013 [3<,4<] 00112
          - `0(1)3 = B`:
            - `0(3)1 = N`:
              - `0(2)2 = N`: stop: 00112 [2>] 00022 (frozen; nodes 0, 1 never occupied)
              - `0(2)2 = S`: loop: 00112, then for ever [2>] 00022 [3<,4>] 10111 [0<] 00112 [2>] 00022 [3<,4>] 10111 [2>] 10021 [0<] 00022 [3<] 00112
              - `0(2)2 = B`: loop: 00112 [2>] 00022, then for ever [3>,4<] 00022 [3>2,4<2] 00022
            - `0(3)1 = S`: loop: 00112, then for ever [4<2] 00130 [2>,3>3] 00013 [4>2] 20011 [0<2] 00013 [4>2] 20011 [0<] 10012 [0<] 00013 [4>2] 20011 [0<,3>] 10003 [0<,4<3] 00031 [3<,4<] 00130 [3>2] 00112
            - `0(3)1 = B`: loop: 00112 [4<2] 00130, then for ever [3<2] 00310 [2>,3<] 00310 [2>3,3<] 00130
        - `1(2)1 = E`: loop: 00112, then for ever [4<] 00121 [3<] 00211 [2>] 00121 [2>,3<] 00121 [3>,4<] 00121 [3>] 00112
- `1(1)2 = S`:
  - `0(2)0 = N`: stop: 00112 [3<] 00202 (frozen; nodes 0, 1 never occupied)
  - `0(2)0 = E`: loop: 00112, then for ever [3<] 00202 [2>,4<,4>] 10120 [0>] 01120 [2<] 02020 [1<2,3<,3>] 20101 [2>] 20011 [4<] 20020 [0<2,3<] 00112
- `1(1)2 = B`:
  - `0(3)0 = N`: loop: 00112 [3>] 00103, then for ever [2<] 01003 [1>] 00103
  - `0(3)0 = E`: loop: 00112, then for ever [3>] 00103 [2>,4<2,4>] 10030 [0>] 01030 [3>3] 01003 [1<,4<,4>] 20011 [4>] 30010 [0<,3<] 20101 [2>] 20011 [4>] 30010 [0<2,0>] 01012 [1>] 00112

**Start `00121`** (14 leaves)

- `1(2)1 = N`:
  - `0(1)2 = N`: stop: 00121 (frozen; nodes 0, 1 never occupied)
  - `0(1)2 = S`: loop: 00121, then for ever [2<] 01021 [1>] 00121 [4>] 10120 [0<,2<] 01021 [1>,4>] 10120 [0<] 00121
  - `0(1)2 = B`:
    - `0(1)3 = N`:
      - `0(3)1 = N`: stop: 00121 [4<] 00130 (frozen; nodes 0, 1 never occupied)
      - `0(3)1 = S`: loop: 00121, then for ever [4<] 00130 [3>3] 00103 [2<] 01003 [1>] 00103 [2>] 00013 [4>3] 30010 [3<] 30100 [2<] 31000 [0<] 21001 [4>] 31000 [0<3] 01003 [1<] 10003 [4<3] 10030 [0<] 00031 [3<] 00121
      - `0(3)1 = B`: loop: 00121 [4<] 00130, then for ever [3<2] 00310 [2>2] 00130
    - `0(1)3 = S`:
      - `0(3)1 = N`: loop: 00121 [4<] 00130, then for ever [2<] 01030 [1<] 10030 [0<] 00031 [4>] 10030 [0>] 01030 [1>] 00130
      - `0(3)1 = S`: loop: 00121, then for ever [4<] 00130 [2<,3>] 01021 [4<] 01030 [1>] 00130 [2<,3>] 01021 [1>] 00121 [4<] 00130 [2<,3>2] 01012 [3>] 01003 [1<] 10003 [0>,4<2] 01021 [1>] 00121
      - `0(3)1 = B`: loop: 00121, then for ever [4<] 00130 [2<,3<2] 01210 [3<] 01300 [2<2] 03100 [1>2,2>] 01210 [1>] 00310 [2>2,3>] 00121
    - `0(1)3 = B`:
      - `0(3)1 = N`:
        - `0(4)0 = N`: stop: 00121 [2>,4<] 00040 (frozen; nodes 0, 1 never occupied)
        - `0(4)0 = E`: loop: 00121, then for ever [2>,4<] 00040 [3>4] 00004 [4<,4>] 10012 [0<] 00013 [3>] 00004 [4<,4>] 10012 [3>] 10003 [0<] 00004 [4<4] 00040 [3<,3>] 00121
      - `0(3)1 = S`: loop: 00121, then for ever [4<] 00130 [3>3] 00103 [2<] 01003 [1>] 00103 [2>] 00013 [3>,4>3] 30001 [0>,4>] 31000 [0<] 21001 [4>] 31000 [0<3,1<] 10003 [0<,4<3] 00031 [3<] 00121
      - `0(3)1 = B`: loop: 00121 [4<] 00130, then for ever [3<2] 00310 [2>,3<] 00310 [2>3,3<] 00130
- `1(2)1 = E`:
  - `0(3)0 = N`: loop: 00121 [3>2] 00103, then for ever [2<] 01003 [1>] 00103
  - `0(3)0 = E`: loop: 00121, then for ever [3<2] 00301 [4>] 10300 [2<2,2>] 12010 [3<] 12100 [1>2] 10300 [0<,2>2] 00121

**Start `00202`** (2 leaves)

- `0(2)0 = N`: stop: 00202 (frozen; nodes 0, 1, 3 never occupied)
- `0(2)0 = E`: loop: 00202, then for ever [2<2] 02002 [4<2] 02020 [3>2] 02002 [1>2] 00202

**Start `01012`** (9 leaves)

- `1(2)1 = N`:
  - `0(1)2 = N`: stop: 01012 [1<] 10012 (frozen; node 2 never occupied)
  - `0(1)2 = S`: loop: 01012, then for ever [1<,3<] 10102 [0>,2>] 01012 [1<,3<] 10102 [2>] 10012 [3<] 10102 [0>,2>] 01012
  - `0(1)2 = B`:
    - `0(2)1 = N`:
      - `0(3)0 = N`: loop: 01012 [3>] 01003, then for ever [1>] 00103 [2<] 01003
      - `0(3)0 = E`: loop: 01012, then for ever [3>] 01003 [4<3] 01030 [3>] 01021 [4<] 01030 [1>,3>3] 00103 [2<,4<3] 01030 [3>3] 01003 [4<] 01012
    - `0(2)1 = S`: loop: 01012, then for ever [1>,3>,4>] 10102 [0<,2<,4<] 01012 [1>,3>,4>] 10102 [4<2] 10120 [0>,2>,3>2] 01012
    - `0(2)1 = B`:
      - `0(3)0 = N`: loop: 01012 [4<2] 01030, then for ever [1<] 10030 [0>] 01030
      - `0(3)0 = E`: loop: 01012, then for ever [1>,3>] 00103 [4>] 10102 [0<] 00103 [2>,4>3] 30010 [0<3,3<] 00103 [4>3] 30100 [0<2,0>,2>] 01012
- `1(2)1 = E`:
  - `0(3)0 = N`: loop: 01012 [1<] 10012 [4>2] 30010, then for ever [3<] 30100 [2>] 30010
  - `0(3)0 = E`: loop: 01012, then for ever [1<] 10012 [4<2] 10030 [0<,3<3] 00301 [4>] 10300 [2<2,2>] 12010 [3<] 12100 [1<2] 30100 [0<2,0>,2>] 01012

**Start `01102`** (15 leaves)

- `0(1)1 = N`:
  - `0(2)0 = N`: stop: 01102 (frozen; nodes 0, 3 never occupied)
  - `0(2)0 = E`:
    - `1(1)1 = N`: stop: 01102 [4>] 11101 (frozen; node 3 never occupied)
    - `1(1)1 = E`: loop: 01102, then for ever [4<,4>] 11110 [1<,2>] 20020 [0>2] 02020 [1<2] 20020 [3<] 20110 [0>] 11110 [1<,2>] 20020 [3<2] 20200 [0<2,2<] 01102
- `0(1)1 = S`:
  - `0(2)0 = N`:
    - `0(1)2 = N`:
      - `0(2)1 = N`: loop: 01102 [2>] 01012, then for ever [1>] 00112 [2<] 01012
      - `0(2)1 = S`: loop: 01102, then for ever [2>] 01012 [1<,4>] 20011 [0>2] 02011 [3<] 02101 [1<2] 20101 [2>] 20011 [3<] 20101 [0>] 11101 [4<] 11110 [0<,3>] 01102
      - `0(2)1 = B`: loop: 01102 [2>] 01012, then for ever [1<,4<] 10021 [0>] 01021 [3>] 01012 [4<] 01021 [3>] 01012
    - `0(1)2 = S`: stop: 01102 [2>] 01012 [1>,3<] 00202 (frozen; node 0 never occupied)
    - `0(1)2 = B`:
      - `0(2)1 = N`:
        - `1(2)1 = N`:
          - `0(3)0 = N`: loop: 01102 [2>] 01012 [3>] 01003, then for ever [1>] 00103 [2<] 01003
          - `0(3)0 = E`: stop: 01102 [2>] 01012 [3>] 01003 [4<3] 01030 [1>,3<,3>2] 00202 (frozen; node 0 never occupied)
        - `1(2)1 = E`: loop: 01102 [2>] 01012, then for ever [1<] 10012 [4<] 10021 [0>] 01021 [1>] 00121 [3>] 00112 [2<] 01012 [1<] 10012 [4>] 20011 [3<] 20101 [2<] 21001 [0<] 11002 [1>] 10102 [2>] 10012 [4<] 10021 [0>] 01021 [1>] 00121 [3>] 00112 [2<] 01012
      - `0(2)1 = S`: loop: 01102, then for ever [2>] 01012 [4>2] 21010 [0<2] 01012 [4>2] 21010 [0<,1<] 20011 [3<] 20101 [0>,2>,4>] 21010 [3<] 21100 [0<2] 01102
      - `0(2)1 = B`: loop: 01102 [2>] 01012, then for ever [1<,4<] 10021 [0>] 01021 [3>2,4<] 01012 [4<] 01021 [3>,4<] 01021 [3>] 01012
  - `0(2)0 = E`: loop: 01102, then for ever [1<,2>,4<,4>] 20020 [0>2] 02020 [1<2] 20020 [3<] 20110 [0<,0>,3>] 01102 [1<,2>,4<,4>] 20020 [3<2] 20200 [0<2,2<] 01102
- `0(1)1 = B`:
  - `0(2)0 = N`: stop: 01102 [2<] 02002 (frozen; nodes 0, 3 never occupied)
  - `0(2)0 = E`: loop: 01102, then for ever [2<] 02002 [1<,4<2] 11020 [0>] 02020 [1<] 11020 [1<] 20020 [0>] 11020 [1<,3<2] 20200 [0<2,2<] 01102

**Start `01111`** (7 leaves)

- `0(1)1 = N`:
  - `1(1)1 = N`: stop: 01111 (frozen; node 0 never occupied)
  - `1(1)1 = E`: loop: 01111, then for ever [2>,3<] 01111
- `0(1)1 = S`: loop: 01111, then for ever [1<] 10111 [0>] 01111 [1<] 10111 [2<] 11011 [3<] 11101 [4<] 11110 [0<] 01111
- `0(1)1 = B`:
  - `0(2)2 = N`: stop: 01111 [1>,4<] 00220 (frozen; node 0 never occupied)
  - `0(2)2 = S`:
    - `1(1)1 = N`: loop: 01111, then for ever [1>] 00211 [4<] 00220 [2<,3>] 01111 [4<] 01120 [1>] 00220 [2<,3>] 01111
    - `1(1)1 = E`: loop: 01111, then for ever [2<,3<] 02101 [4<] 02110 [3<] 02200 [1<,2>] 11110 [0>,1>,2>] 01120 [1>] 00220 [2<,3>] 01111 [2>] 01021 [1<] 10021 [0<] 00022 [3<,4>] 10111 [0<,3<,4<] 00211 [4<] 00220 [2<,3>] 01111
  - `0(2)2 = B`: loop: 01111 [1>,4<] 00220, then for ever [2>,3<] 00220 [2>2,3<2] 00220

### Part B: `C_6`, `0(1)0 = N`

**Start `000004`** (2 leaves)

- `0(4)0 = N`: stop: 000004 (frozen; nodes 0, 1, 2, 3, 4 never occupied)
- `0(4)0 = E`: loop: 000004, then for ever [5<4] 000040 [4>4] 000004

**Start `000013`** (9 leaves)

- `0(3)1 = N`:
  - `0(1)3 = N`: stop: 000013 (frozen; nodes 0, 1, 2, 3 never occupied)
  - `0(1)3 = S`:
    - `0(3)0 = N`: stop: 000013 [4<] 000103 (frozen; nodes 0, 1, 2 never occupied)
    - `0(3)0 = E`: loop: 000013, then for ever [4<] 000103 [5<3] 000130 [3<] 001030 [4>3] 001003 [5>3] 301000 [0>3] 031000 [2>] 030100 [1>3] 003100 [3>] 003010 [2<3] 030010 [1<3] 300010 [0<3] 000013
  - `0(1)3 = B`:
    - `0(4)0 = N`: stop: 000013 [4>] 000004 (frozen; nodes 0, 1, 2, 3 never occupied)
    - `0(4)0 = E`: loop: 000013, then for ever [4>] 000004 [5<3] 000031 [5<] 000040 [4>3] 000013
- `0(3)1 = S`:
  - `0(3)0 = N`: stop: 000013 [5>3] 300010 (frozen; nodes 1, 2, 3 never occupied)
  - `0(3)0 = E`: loop: 000013, then for ever [5>3] 300010 [0>3] 030010 [1>3] 003010 [2>3] 000310 [3<3] 003010 [2<3] 030010 [1<3] 300010 [0<3] 000013
- `0(3)1 = B`:
  - `0(4)0 = N`: stop: 000013 [5<3] 000040 (frozen; nodes 0, 1, 2, 3 never occupied)
  - `0(4)0 = E`: loop: 000013, then for ever [5<3] 000040 [4>] 000031 [4>2] 000013 [5<3] 000040 [4>4] 000004 [5<] 000013

**Start `000022`** (4 leaves)

- `0(2)2 = N`: stop: 000022 (frozen; nodes 0, 1, 2, 3 never occupied)
- `0(2)2 = S`:
  - `0(2)0 = N`: stop: 000022 [5>2] 200020 (frozen; nodes 1, 2, 3 never occupied)
  - `0(2)0 = E`: loop: 000022, then for ever [4<2,5>2] 200200 [0>2,3<2] 022000 [2>2] 020200 [3<2] 022000 [1<2] 202000 [2>2] 200200 [0<2,3>2] 000022
- `0(2)2 = B`: loop: 000022, then for ever [4>,5<] 000022 [4>2,5<2] 000022

**Start `000103`** (2 leaves)

- `0(3)0 = N`: stop: 000103 (frozen; nodes 0, 1, 2, 4 never occupied)
- `0(3)0 = E`: loop: 000103, then for ever [5>3] 300100 [0>3] 030100 [1<3] 300100 [0<3] 000103

**Start `000112`** (51 leaves)

- `1(1)2 = N`:
  - `0(1)1 = N`:
    - `0(2)1 = N`: stop: 000112 (frozen; nodes 0, 1, 2 never occupied)
    - `0(2)1 = S`:
      - `1(1)1 = N`: stop: 000112 [5>] 100111 (frozen; nodes 1, 2 never occupied)
      - `1(1)1 = E`: loop: 000112 [5>] 100111, then for ever [5<] 100120 [4>] 100111 [4>] 100102 [5<] 100111 [4>] 100102 [5<2] 100120 [4>] 100111
    - `0(2)1 = B`:
      - `0(1)2 = N`:
        - `1(2)1 = N`: stop: 000112 [5<] 000121 (frozen; nodes 0, 1, 2 never occupied)
        - `1(2)1 = E`: loop: 000112, then for ever [5<] 000121 [4<] 000211 [3>] 000121 [4>] 000112
      - `0(1)2 = S`: loop: 000112, then for ever [5<] 000121 [5>] 100120 [3<,4<2] 101200 [2<,3<2] 112000 [2<] 121000 [2>] 120100 [0<,1<2] 200101 [0<2,5<] 000112
      - `0(1)2 = B`:
        - `1(2)1 = N`:
          - `0(1)3 = N`:
            - `0(3)1 = N`: stop: 000112 [5<2] 000130 (frozen; nodes 0, 1, 2 never occupied)
            - `0(3)1 = S`: loop: 000112, then for ever [5<] 000121 [3>] 000031 [4<2] 000211 [3>] 000121 [3>] 000031 [4<2] 000211 [3>2] 000031 [4<] 000121 [5<] 000130 [4>2] 000112
            - `0(3)1 = B`: loop: 000112 [5<2] 000130, then for ever [4<2] 000310 [3>2] 000130
          - `0(1)3 = S`:
            - `0(3)1 = N`:
              - `0(4)0 = N`: stop: 000112 [5<] 000121 [3>,5<] 000040 (frozen; nodes 0, 1, 2 never occupied)
              - `0(4)0 = E`: loop: 000112, then for ever [5<] 000121 [3>,5<] 000040 [4<2,4>] 000211 [3>] 000121 [3>,5<] 000040 [4>4] 000004 [5<2,5>] 100021 [4>] 100012 [0<,4>] 000004 [5<4] 000040 [4<,4>2] 000112
            - `0(3)1 = S`: loop: 000112 [5<2] 000130 [3<,4>] 001021, then for ever [4>] 001012 [5<] 001021 [4>] 001012 [4>,5<] 001012 [4>,5<2] 001021
            - `0(3)1 = B`: loop: 000112, then for ever [5<2] 000130 [3<,4<] 001120 [4<] 001210 [2>] 000310 [3>2] 000130 [3<,4<] 001120 [4<2] 001300 [3<2] 003100 [2>3,3>] 000310 [3>3,4>] 000031 [4>2] 000013 [4<,5<] 000112
          - `0(1)3 = B`:
            - `0(3)1 = N`:
              - `0(4)0 = N`: stop: 000112 [5<] 000121 [3>,5<] 000040 (frozen; nodes 0, 1, 2 never occupied)
              - `0(4)0 = E`: loop: 000112, then for ever [5<] 000121 [3>,5<] 000040 [4<2,4>] 000211 [3>] 000121 [3>,5<] 000040 [4<2,4>] 000211 [3>2] 000031 [5<] 000040 [4<,4>2] 000112
            - `0(3)1 = S`: loop: 000112, then for ever [5<2] 000130 [3>,4>3] 000013 [4>,5>] 100003 [5<2] 100021 [4>] 100012 [4>] 100003 [5<2] 100021 [4>2] 100003 [0<,5<3] 000031 [4<,5<] 000130 [4>2] 000112
            - `0(3)1 = B`: loop: 000112 [5<2] 000130, then for ever [4<2] 000310 [3>,4<] 000310 [3>3,4<] 000130
        - `1(2)1 = E`: loop: 000112, then for ever [5<] 000121 [4<] 000211 [3>] 000121 [3>,4<] 000121 [4>] 000112
  - `0(1)1 = S`:
    - `0(2)1 = N`:
      - `0(1)2 = N`: stop: 000112 [3<] 001012 (frozen; nodes 0, 1 never occupied)
      - `0(1)2 = S`: loop: 000112 [3<] 001012, then for ever [4<] 001102 [3>] 001012
      - `0(1)2 = B`:
        - `0(3)0 = N`: stop: 000112 [3<] 001012 [4>] 001003 (frozen; nodes 0, 1 never occupied)
        - `0(3)0 = E`: loop: 000112, then for ever [3<] 001012 [4>] 001003 [5>3] 301000 [0<,0>] 111001 [2>,5<] 110110 [0<,1>,3<] 002011 [4<,5>] 102100 [3<] 103000 [2<] 112000 [0<] 012001 [1>] 003001 [2>3] 000301 [3<,3>] 001111 [2<,5>] 110110 [0<,3<,4>] 011002 [1<,2>] 100102 [0<] 000103 [5<] 000112
    - `0(2)1 = S`: loop: 000112 [5>] 100111, then for ever [3<] 101011 [4<] 101101 [0>,2<,3>] 020011 [5>] 120010 [1>] 111010 [2>] 110110 [1>,4>] 101101 [0>,3>,5<] 011020 [2>] 010120 [4>] 010111 [3<] 011011 [1<,2>] 100111
    - `0(2)1 = B`:
      - `0(1)2 = N`: loop: 000112 [3<] 001012, then for ever [5<] 001021 [4>] 001012
      - `0(1)2 = S`: loop: 000112, then for ever [5<] 000121 [5>] 100120 [4<] 100210 [3>2,4>] 100021 [0>] 010021 [4>] 010012 [4<,5<] 010111 [3<] 011011 [1<,2>,4<] 100201 [5<] 100210 [3>2,4>] 100021 [4>] 100012 [0>] 010012 [4<,5<2] 010120 [3<,4<2] 011200 [3<] 012100 [3>] 012010 [1<,2<2] 120010 [0<,1<2] 200011 [4<] 200101 [0<2,5<] 000112
      - `0(1)2 = B`: loop: 000112 [3<] 001012, then for ever [5<] 001021 [4>] 001012 [5<] 001021 [4>2,5<] 001012 [5<] 001021 [4>,5<] 001021 [4>] 001012
  - `0(1)1 = B`:
    - `0(2)1 = N`:
      - `0(2)2 = N`: stop: 000112 [3>] 000022 (frozen; nodes 0, 1, 2 never occupied)
      - `0(2)2 = S`: loop: 000112, then for ever [3>] 000022 [4<,5>] 100111 [0<] 000112 [3>] 000022 [4<,5>] 100111 [3>] 100021 [0<] 000022 [4<] 000112
      - `0(2)2 = B`: loop: 000112 [3>] 000022, then for ever [4>,5<] 000022 [4>2,5<2] 000022
    - `0(2)1 = S`: loop: 000112, then for ever [3>,5>] 100021 [0<,4<] 000112 [3>,5>] 100021 [4<] 100111 [0<] 000112 [5>] 100111 [0<] 000112
    - `0(2)1 = B`:
      - `0(1)2 = N`:
        - `1(2)1 = N`: stop: 000112 [5<] 000121 (frozen; nodes 0, 1, 2 never occupied)
        - `1(2)1 = E`: loop: 000112, then for ever [5<] 000121 [4<] 000211 [3>] 000121 [4>] 000112
      - `0(1)2 = S`: loop: 000112, then for ever [5<] 000121 [5>] 100120 [3<,4<2] 101200 [2<,3<] 111100 [0>] 021100 [1>] 012100 [1<] 102100 [2>2,3>] 100210 [3>,4>] 100111 [0<] 000112 [5<] 000121 [3<] 001021 [4>] 001012 [5<] 001021 [4>2,5>] 101002 [0>,5>2] 211000 [0>] 121000 [2>] 120100 [0<,1<2] 200101 [0<2,5<] 000112
      - `0(1)2 = B`:
        - `1(2)1 = N`:
          - `0(1)3 = N`:
            - `0(3)1 = N`: stop: 000112 [5<2] 000130 (frozen; nodes 0, 1, 2 never occupied)
            - `0(3)1 = S`: loop: 000112, then for ever [3>,5<] 000031 [4<2] 000211 [3>] 000121 [3>] 000031 [4<2] 000211 [3>2] 000031 [4<2] 000211 [3>,5<] 000130 [4>2] 000112
            - `0(3)1 = B`: loop: 000112 [5<2] 000130, then for ever [4<2] 000310 [3>2] 000130
          - `0(1)3 = S`:
            - `0(3)1 = N`:
              - `0(2)2 = N`: stop: 000112 [3>] 000022 (frozen; nodes 0, 1, 2 never occupied)
              - `0(2)2 = S`: loop: 000112, then for ever [3>] 000022 [4<,5>] 100111 [0<] 000112 [3>] 000022 [4<,5>] 100111 [3>] 100021 [0<] 000022 [4<] 000112
              - `0(2)2 = B`: loop: 000112 [3>] 000022, then for ever [4>,5<] 000022 [4>2,5<2] 000022
            - `0(3)1 = S`: loop: 000112 [5<2] 000130 [3<,4>] 001021, then for ever [4>] 001012 [5<] 001021 [4>] 001012 [4>,5<] 001012 [4>,5<2] 001021
            - `0(3)1 = B`: loop: 000112, then for ever [5<2] 000130 [3<,4<] 001120 [4<] 001210 [2>] 000310 [3>2] 000130 [3<,4<] 001120 [2>,4<] 000310 [3>2] 000130 [3<,4<] 001120 [4<2] 001300 [3<2] 003100 [2>3,3>] 000310 [3>3,4>] 000031 [4>2] 000013 [4<,5<] 000112
          - `0(1)3 = B`:
            - `0(3)1 = N`:
              - `0(2)2 = N`: stop: 000112 [3>] 000022 (frozen; nodes 0, 1, 2 never occupied)
              - `0(2)2 = S`: loop: 000112, then for ever [3>] 000022 [4<,5>] 100111 [0<] 000112 [3>] 000022 [4<,5>] 100111 [3>] 100021 [0<] 000022 [4<] 000112
              - `0(2)2 = B`: loop: 000112 [3>] 000022, then for ever [4>,5<] 000022 [4>2,5<2] 000022
            - `0(3)1 = S`: loop: 000112, then for ever [5<2] 000130 [3>,4>3] 000013 [4>,5>] 100003 [5<2] 100021 [0<,4>] 000013 [4>,5>] 100003 [5<2] 100021 [4>] 100012 [4>] 100003 [5<2] 100021 [4>2] 100003 [0<,5<3] 000031 [4<,5<] 000130 [4>2] 000112
            - `0(3)1 = B`: loop: 000112 [5<2] 000130, then for ever [4<2] 000310 [3>,4<] 000310 [3>3,4<] 000130
        - `1(2)1 = E`: loop: 000112, then for ever [5<] 000121 [4<] 000211 [3>] 000121 [3>,4<] 000121 [4>,5<] 000121 [4>] 000112
- `1(1)2 = S`:
  - `0(2)0 = N`: stop: 000112 [4<] 000202 (frozen; nodes 0, 1, 2 never occupied)
  - `0(2)0 = E`: loop: 000112, then for ever [4<] 000202 [3>2,5>2] 200020 [0>,4>2] 110002 [0>] 020002 [1>2,5>2] 202000 [0>] 112000 [1<] 202000 [2>2] 200200 [0<2,3>] 000112
- `1(1)2 = B`:
  - `0(3)0 = N`: stop: 000112 [4>] 000103 (frozen; nodes 0, 1, 2 never occupied)
  - `0(3)0 = E`: loop: 000112, then for ever [4>] 000103 [5>3] 300100 [0>3] 030100 [1>] 021100 [2<] 030100 [1<3] 300100 [0<3] 000103 [5<] 000112

**Start `000121`** (20 leaves)

- `1(2)1 = N`:
  - `0(1)2 = N`: stop: 000121 (frozen; nodes 0, 1, 2 never occupied)
  - `0(1)2 = S`:
    - `0(2)1 = N`:
      - `0(2)0 = N`: stop: 000121 [3<,5>] 101020 (frozen; node 1 never occupied)
      - `0(2)0 = E`:
        - `0(1)1 = N`: stop: 000121 [3<,5>] 101020 [4<,4>] 101101 (frozen; node 1 never occupied)
        - `0(1)1 = S`: loop: 000121, then for ever [3<,5>] 101020 [4<,4>] 101101 [0>,2<,3>,5<] 020020 [1<2] 200020 [0<,4>] 100012 [0>] 010012 [4<] 010102 [5>] 110101 [1>] 101101 [0>,2<,3>,5<] 020020 [1<2] 200020 [0<,4>] 100012 [4<] 100102 [0>] 010102 [5<,5>] 110110 [0<,1>,3<,4>] 002002 [2>2] 000202 [3>,5<] 000121
        - `0(1)1 = B`: loop: 000121, then for ever [3<,5>] 101020 [4<,4>] 101101 [3<,5>] 202000 [0<,0>,2<] 021001 [2>] 020101 [1<,1>] 101101 [0<,2>] 000202 [3>,5<] 000121
    - `0(2)1 = S`: loop: 000121 [5>] 100120, then for ever [4>2] 100102 [5<2] 100120
    - `0(2)1 = B`: loop: 000121, then for ever [5>] 100120 [3<,4<2] 101200 [3<] 102100 [2>] 101200 [2<,3<2] 112000 [2<] 121000 [2>] 120100 [0<,1<2] 200101 [0<2,5<] 000112 [5<] 000121
  - `0(1)2 = B`:
    - `0(1)3 = N`:
      - `0(3)1 = N`: stop: 000121 [5<] 000130 (frozen; nodes 0, 1, 2 never occupied)
      - `0(3)1 = S`: loop: 000121, then for ever [3>] 000031 [4<] 000121 [5<] 000130 [4>] 000121
      - `0(3)1 = B`: loop: 000121 [5<] 000130, then for ever [4<2] 000310 [3>2] 000130
    - `0(1)3 = S`:
      - `0(3)1 = N`:
        - `0(4)0 = N`: stop: 000121 [3>,5<] 000040 (frozen; nodes 0, 1, 2 never occupied)
        - `0(4)0 = E`: loop: 000121, then for ever [3>,5<] 000040 [4>4] 000004 [5<,5>] 100012 [0<,4>] 000004 [5<4] 000040 [4<,4>] 000121
      - `0(3)1 = S`: loop: 000121, then for ever [3>] 000031 [4<] 000121 [5<] 000130 [4>] 000121
      - `0(3)1 = B`: loop: 000121, then for ever [5<] 000130 [3<,4<2] 001210 [4<] 001300 [3<2] 003100 [2>2,3>] 001210 [2>] 000310 [3>2,4>] 000121
    - `0(1)3 = B`:
      - `0(3)1 = N`:
        - `0(4)0 = N`: stop: 000121 [3>,5<] 000040 (frozen; nodes 0, 1, 2 never occupied)
        - `0(4)0 = E`: loop: 000121, then for ever [3>,5<] 000040 [4>4] 000004 [5<,5>] 100012 [0<] 000013 [4>] 000004 [5<,5>] 100012 [4>] 100003 [0<] 000004 [5<4] 000040 [4<,4>] 000121
      - `0(3)1 = S`: loop: 000121, then for ever [5<] 000130 [3>,4>3] 000013 [5>] 100012 [0<] 000013 [4>,5>] 100003 [0<,5<] 000013 [4>,5>3] 300001 [0>,5>] 310000 [0<3,1<] 100003 [0<,5<3] 000031 [4<] 000121
      - `0(3)1 = B`: loop: 000121 [5<] 000130, then for ever [4<2] 000310 [3>,4<] 000310 [3>3,4<] 000130
- `1(2)1 = E`:
  - `0(3)0 = N`: stop: 000121 [4>2] 000103 (frozen; nodes 0, 1, 2 never occupied)
  - `0(3)0 = E`: loop: 000121, then for ever [4<2] 000301 [3>2] 000121 [4<2] 000301 [3<3] 003001 [2>3] 000301 [3>2] 000121

**Start `000202`** (2 leaves)

- `0(2)0 = N`: stop: 000202 (frozen; nodes 0, 1, 2, 4 never occupied)
- `0(2)0 = E`: loop: 000202, then for ever [3<2,5<2] 002020 [4>2] 002002 [5<2] 002020 [2>2,4>2] 000202

**Start `001003`** (2 leaves)

- `0(3)0 = N`: stop: 001003 (frozen; nodes 0, 1, 3, 4 never occupied)
- `0(3)0 = E`: loop: 001003, then for ever [5<3] 001030 [4>3] 001003

**Start `001012`** (12 leaves)

- `0(2)1 = N`:
  - `0(1)2 = N`: stop: 001012 (frozen; nodes 0, 1, 3 never occupied)
  - `0(1)2 = S`:
    - `0(1)1 = N`:
      - `0(2)0 = N`: stop: 001012 [4<] 001102 (frozen; nodes 0, 1 never occupied)
      - `0(2)0 = E`: stop: 001012 [4<] 001102 [5>] 101101 (frozen; node 1 never occupied)
    - `0(1)1 = S`: loop: 001012, then for ever [4<] 001102 [3>] 001012
    - `0(1)1 = B`:
      - `0(2)0 = N`: stop: 001012 [4<] 001102 [3<] 002002 (frozen; nodes 0, 1 never occupied)
      - `0(2)0 = E`: loop: 001012, then for ever [4<] 001102 [3<,5>2] 202000 [0<,0>,2<] 021001 [2>] 020101 [1<,1>] 101101 [2>] 100201 [0<,3<,3>] 001012
  - `0(1)2 = B`:
    - `0(3)0 = N`: stop: 001012 [4>] 001003 (frozen; nodes 0, 1, 3 never occupied)
    - `0(3)0 = E`: loop: 001012, then for ever [4>] 001003 [5<3] 001030 [4>] 001021 [5<] 001030 [4>3] 001003 [5<] 001012
- `0(2)1 = S`:
  - `0(2)0 = N`: stop: 001012 [5>2] 201010 (frozen; nodes 1, 3 never occupied)
  - `0(2)0 = E`: loop: 001012, then for ever [5>2] 201010 [0>2] 021010 [1<2] 201010 [0<2] 001012
- `0(2)1 = B`:
  - `0(3)0 = N`: stop: 001012 [5<2] 001030 (frozen; nodes 0, 1, 3 never occupied)
  - `0(3)0 = E`: loop: 001012, then for ever [5<2] 001030 [4>] 001021 [4>] 001012 [5<2] 001030 [4>3] 001003 [5<] 001012

**Start `001021`** (10 leaves)

- `0(2)1 = N`:
  - `0(1)2 = N`: stop: 001021 (frozen; nodes 0, 1, 3 never occupied)
  - `0(1)2 = S`:
    - `0(2)0 = N`: stop: 001021 [5>] 101020 (frozen; nodes 1, 3 never occupied)
    - `0(2)0 = E`:
      - `0(1)1 = N`: stop: 001021 [5>] 101020 [4<,4>] 101101 (frozen; node 1 never occupied)
      - `0(1)1 = S`: loop: 001021, then for ever [5>] 101020 [4<,4>] 101101 [0>,2<,3>,5<] 020020 [1<2] 200020 [0<,4>] 100012 [0>] 010012 [4<] 010102 [5>] 110101 [1>] 101101 [0>,2<,3>,5<] 020020 [1<2] 200020 [0<,4>] 100012 [4<] 100102 [0>] 010102 [5<,5>] 110110 [0<,1>,3<,4>] 002002 [2<2] 020002 [1<,5>] 210001 [5<] 210010 [1>] 201010 [0<,0>] 011011 [2>,4<,5>] 110200 [0<,1>,3>2] 001021
      - `0(1)1 = B`: loop: 001021, then for ever [5>] 101020 [4<,4>] 101101 [3<,5>] 202000 [0<,0>,2<] 021001 [2>] 020101 [1<,1>] 101101 [0<,2>] 000202 [3<,3>,5<] 001021
  - `0(1)2 = B`:
    - `0(3)0 = N`: stop: 001021 [5<] 001030 (frozen; nodes 0, 1, 3 never occupied)
    - `0(3)0 = E`: loop: 001021, then for ever [5<] 001030 [4<2,4>] 001201 [2>] 000301 [3<] 001201 [2>] 000301 [3<,3>2] 001021
- `0(2)1 = S`: loop: 001021, then for ever [4<2] 001201 [3>2] 001021
- `0(2)1 = B`:
  - `0(3)0 = N`: stop: 001021 [4>2] 001003 (frozen; nodes 0, 1, 3 never occupied)
  - `0(3)0 = E`: loop: 001021, then for ever [4>] 001012 [5<2] 001030 [4<2,4>] 001201 [3<] 002101 [2>2] 000301 [3<] 001201 [3<] 002101 [2>2] 000301 [3<,3>2] 001021

**Start `001102`** (6 leaves)

- `0(1)1 = N`:
  - `0(2)0 = N`: stop: 001102 (frozen; nodes 0, 1, 4 never occupied)
  - `0(2)0 = E`: stop: 001102 [5>] 101101 (frozen; nodes 1, 4 never occupied)
- `0(1)1 = S`:
  - `0(2)0 = N`: stop: 001102 [2<] 010102 (frozen; nodes 0, 4 never occupied)
  - `0(2)0 = E`: loop: 001102, then for ever [2<,5<,5>] 110110 [0<,1>,3<,4>] 002002 [2>2] 000202 [5>] 100201 [0>,3<,3>] 011011 [1<,2>,4<,5>] 200200 [0<2] 000202 [3>2,5>2] 200020 [0<2,4<2] 000202 [5>2] 200200 [0<2,3<] 001102
- `0(1)1 = B`:
  - `0(2)0 = N`: stop: 001102 [3<] 002002 (frozen; nodes 0, 1, 4 never occupied)
  - `0(2)0 = E`: loop: 001102, then for ever [3<,5>2] 202000 [0<,0>,2<,2>] 020101 [1<,1>] 101101 [0<] 001102

**Start `001111`** (7 leaves)

- `0(1)1 = N`:
  - `1(1)1 = N`: stop: 001111 (frozen; nodes 0, 1 never occupied)
  - `1(1)1 = E`: loop: 001111, then for ever [3>,4<] 001111
- `0(1)1 = S`: loop: 001111, then for ever [5>] 101110 [4>] 101101 [0>,5<] 011110 [4>] 011101 [1<] 101101 [0>,5<] 011110 [1<] 101110 [4>] 101101 [2<,3>] 110011 [4<] 110101 [5<] 110110 [0<,1>] 001111
- `0(1)1 = B`:
  - `0(2)2 = N`: stop: 001111 [2>,5<] 000220 (frozen; nodes 0, 1 never occupied)
  - `0(2)2 = S`:
    - `1(1)1 = N`: loop: 001111, then for ever [2>] 000211 [5<] 000220 [3<,4>] 001111 [5<] 001120 [2>] 000220 [3<,4>] 001111
    - `1(1)1 = E`: loop: 001111, then for ever [2>,3>,4>] 000112 [3>] 000022 [4<,5>] 100111 [0<] 000112 [3>] 000022 [4<,5>] 100111 [4>,5<] 100111 [3>] 100021 [0<] 000022 [4<,5>] 100111 [0<,4<,5<] 000211 [5<] 000220 [3<,4>] 001111
  - `0(2)2 = B`: loop: 001111 [2>,5<] 000220, then for ever [3>,4<] 000220 [3>2,4<2] 000220

**Start `002002`** (2 leaves)

- `0(2)0 = N`: stop: 002002 (frozen; nodes 0, 1, 3, 4 never occupied)
- `0(2)0 = E`: loop: 002002, then for ever [5>2] 202000 [0>2,2>2] 020200 [3>2] 020020 [4<2] 020200 [1>2,3>2] 002020 [4>2] 002002

**Start `010102`** (4 leaves)

- `0(2)0 = N`: stop: 010102 (frozen; nodes 0, 2, 4 never occupied)
- `0(2)0 = E`:
  - `0(1)1 = N`: stop: 010102 [5<,5>] 110110 (frozen; node 2 never occupied)
  - `0(1)1 = S`: loop: 010102, then for ever [5<,5>] 110110 [0<,1>,3<,4>] 002002 [2>2] 000202 [5>] 100201 [0>,3<,3>] 011011 [1<,2>,4<,5>] 200200 [0<2] 000202 [3>2,5>2] 200020 [0<2,4<2] 000202 [5>2] 200200 [3>] 200110 [0<,0>,4>] 010102
  - `0(1)1 = B`: loop: 010102, then for ever [5<,5>] 110110 [0>] 020110 [1<,1>,3>] 101020 [4<,4>] 101101 [3<] 102001 [0<,2<,2>] 010102

**Start `010111`** (6 leaves)

- `0(1)1 = N`:
  - `1(1)1 = N`: stop: 010111 (frozen; nodes 0, 2 never occupied)
  - `1(1)1 = E`:
    - `0(2)0 = N`: stop: 010111 [4>] 010102 (frozen; nodes 0, 2 never occupied)
    - `0(2)0 = E`: stop: 010111 [4>] 010102 [5<,5>] 110110 (frozen; node 2 never occupied)
- `0(1)1 = S`: loop: 010111, then for ever [5>] 110110 [0<,1>] 001111 [5>] 101110 [2<] 110110 [0<,1>] 001111 [2<] 010111 [5>] 110110 [3<,4>] 111001 [5<] 111010 [0<,2>] 010111
- `0(1)1 = B`:
  - `0(3)0 = N`: stop: 010111 [3>,5<] 010030 (frozen; nodes 0, 2 never occupied)
  - `0(3)0 = E`: loop: 010111, then for ever [3>,5<] 010030 [4<3] 010300 [3>3] 010030 [4<,4>] 010111

**Start `011011`** (3 leaves)

- `0(1)1 = N`: stop: 011011 (frozen; nodes 0, 3 never occupied)
- `0(1)1 = S`: loop: 011011, then for ever [1<,2>] 100111 [0>] 010111 [3<] 011011 [1<,2>] 100111 [3<] 101011 [0>] 011011 [4<,5>] 111100 [3>] 111010 [0<] 011011
- `0(1)1 = B`: loop: 011011, then for ever [4>,5<] 011011 [1>,2<] 011011
