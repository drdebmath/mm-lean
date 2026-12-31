# Terminating grid exploration, FSYNC, phi = 1, no chirality: three robots suffice

Survey problem (variant `grid-fsync-stop` in `exploration-luminous.json`): "How many robots are needed for
terminating grid exploration under FSYNC with visibility phi = 1 and no chirality: three or four?"

**Result.** Three robots with three colours suffice. The algorithm below is deterministic: no rule is ever
ambiguous. It starts from a designated configuration at a corner, uses towers (as Nagahama et al. do), and
works on every m x n grid with max(m, n) >= 3. This improves the upper bound of Nagahama, Ooshita and Inoue
(four robots with three colours) to three robots with three colours.

The algorithm is a terminating adaptation of the landmark-and-pair idea from Rauch et al. (NETYS 2021). Their
algorithm is perpetual, exclusive and uses some ambiguous rules.

The exact answer is 3 if two robots cannot do it. That has not been published for terminating exploration in
the tower-allowing model, though Rauch et al.'s perpetual argument very likely adapts (see Section 5).

## 1. Model (Nagahama, Ooshita, Inoue, IJNC 12(1):73-102, 2022, Sections 2.1-2.3; checked against the PDF)

- **Grid.** An anonymous m x n grid. Robots do not know m or n.
- **Robots.** k identical robots. Each has a persistent light taking one of l colours, and no other memory.
- **Scheduler.** FSYNC: every robot performs Look-Compute-Move in every round.
- **View with phi = 1.** A robot sees:
  - its own colour;
  - the multiset of colours on its own node, so it sees towers and the colours inside them;
  - the multisets on its 4 neighbours;
  - the symbol "bottom" for a neighbour that does not exist, so a robot on the border sees the wall.
- **No chirality.** The robot receives all 8 rotated and reflected versions of its view and cannot tell
  which one is the true one.
- **Rules and the adversary.** A rule is a guard (a view) plus an action (new colour, and stay or move to a
  neighbour in the guard's frame). If several views or rules match, the scheduler picks one. So when a view is
  symmetric, the adversary chooses the frame, independently for each robot and in each round.
- **Towers.** Allowed; several robots may share a node.
- **Initial configuration.** "An algorithm solves P if there exists an initial configuration C0 from which
  every execution solves P." All their algorithms start in a fixed formation at a corner.
- **Terminating exploration.**
  1. Every node is visited.
  2. Eventually no robot is enabled. A robot is enabled if a rule changes its colour or position.

## 2. Literature check

**Coverage:**
- Forward citations, via Semantic Scholar and OpenAlex, of:
  - Nagahama et al. (IJNC 2022, APDCM 2021, arXiv 2102.06006);
  - Bramas-Lafourcade-Devismes (ICDCN 2021 and TCS 2023);
  - Rauch et al. (NETYS 2021);
  - Darwich et al. (SSS 2022 and TCS 2023).
- Searches of the HAL API, arXiv and author pages, up to October 2026.

**Not accessible:**
- DBLP (blocked by a bot check) and Google Scholar (not reachable).
- Semantic Scholar only partly (rate-limited).
- The Springer version of NETYS 2021. I used the author PDF at
  https://perso.limos.fr/~palafour/PAPERS/PDF/Netys2021.pdf.
- The IEICE General Conference 2026 abstract D-1-04 (Kondo, Kim, Katayama), on terminating exploration of a
  finite grid by three robots with visibility **2**. The page returned 403.
- Abstracts of Sardar, Das, Mukhopadhyaya (TCS 2022; SN CS 2025; AIS 2025).
- The SSRN triangular-grid preprint.
- Member-only IPSJ/IEICE technical reports.

| Paper | Model | Result | Answers or implies the question? | Why |
|---|---|---|---|---|
| Nagahama, Ooshita, Inoue, IJNC 2022 (APDCM 2021; arXiv 2102.06006) | Terminating; FSYNC/SSYNC/ASYNC; phi = 1, 2; towers; corner start | FSYNC, phi=1, no chirality: 4 robots/3 colours, 5 robots/2 colours. Lower bound 2 (only excludes 1 robot). SSYNC/ASYNC, phi = 1: at least 3 robots | No; source of the "4" | Conclusion lists closing the gaps as open. Does not cite Rauch et al. |
| Bramas, Lafourcade, Devismes, ICDCN 2021; TCS 2023 | Perpetual, FSYNC, exclusive, opaque, **common chirality** | phi = 1: 2 robots/3 colours, optimal | No | Assumes chirality |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 (LNCS 12754, 95-110); AlgoTel 2022 | Perpetual, FSYNC, **no chirality**, exclusive, self-inconsistent frames, ambiguous rules allowed | Thm 1: 2 robots cannot explore perpetually with phi = 1, for any bounded number of colours. Thm 2 (V^one_33): 3 robots, 3 colours, phi = 1, perpetual (landmark robot at a wall plus a leader/follower pair sweeping lines) | Partly | Perpetual only. Their algorithm has no termination mechanism. Thm 1 shows the centre is not visited *again* after a corner is reached, so it does not literally cover terminating exploration, and it assumes exclusivity |
| Darwich et al., SSS 2022; TCS 2023 | Perpetual, **torus**, FSYNC | No chirality, phi = 1: 3 robots/3 colours, among other results | No | Torus, perpetual |
| Bramas et al., "Beedroids", FUN 2022 | Perpetual 3D grid, chirality | 3 robots/5 colours | No | 3D, chirality |
| Bramas et al., SSS 2024; TCS 2026 (ASYNC perpetual grid) | Perpetual, ASYNC | phi = 1 impossible in the exclusive model | No | Different scheduler and goal |
| Bramas, Lafourcade, Devismes, DAM 2025 | Infinite grid, FSYNC, no chirality | 6 robots/2 colours or 5 robots/12 colours at phi = 1 | No | Infinite grid |
| Bramas et al., "77 Shades of Grey", FUN 2026 | Perpetual 3D grid, no chirality | 3 robots need ambiguous rules at phi = 1 (77 colours) | No | 3D, perpetual |
| Altisen et al., ICDCS 2026 | Perpetual, chirality, grid with one obstacle | Synthesised algorithms | No | Chirality |
| Das et al., ICDCN 2025 and others | Triangular grids | Various | No | Different topology |
| Kondo, Kim, Katayama, IEICE 2026 D-1-04 | Terminating, finite grid, **phi = 2** | Not read | Probably not | phi = 2 |

**Verdict.** No published work answers the 3-versus-4 question for FSYNC, phi = 1, no chirality,
terminating. Confidence is about 85%; the residual risk is unread Japanese domestic reports. The algorithm
below appears to be new. It is closely modelled on Rauch et al.'s V^one_33 and should be credited as an
adaptation of it: terminating instead of perpetual, deterministic instead of ambiguous, and towers allowed.

## 3. Why formations fail with 3 robots, and how a marker gets around it

Nagahama et al. sweep rows boustrophedon with a rigid formation that remembers which side is unexplored.

An exhaustive search shows that 3 robots cannot do this. The search is `search/grid/geogait.py`; it assumes
colours are generic, i.e. as many colours as wanted. Its result: in the interior, with any number of colours,
3 robots have **no** deterministic periodic motion with net translation unless all three lie on one line.
- Spread up to 7 was searched: 4802 shapes, 25 non-trivial SCCs, none translating.
- The reason: a robot whose visible neighbours all lie on one axis can only move along that axis, and an
  isolated robot can only stay.
- A collinear trio is mirror-symmetric about its line, so it cannot remember the side.
- The same search finds translating gaits for 4 robots, such as the 2x2 square of Nagahama's Algorithm 4.

So the side information cannot travel with the robots. A **marker** robot left on the north wall holds it
instead. The other two robots form a pair that shuttles along a column; motion along the pair's own axis is
deterministic despite the mirror symmetry. East-west symmetry is broken only at the north wall, where the pair
sees the marker.

## 4. The algorithm (3 robots, colours A, B, M)

Code: `search/grid/alg3c.py`. Rows are numbered 0..m-1 from north and columns
0..n-1 from west, for exposition only.

**Initial configuration:** M at (0,0), A at (1,0), B at (2,0). This needs m >= 3; for a 2 x n grid place it
along the long side (Section 4.3).

### 4.1 Rules

Each direction is defined by a feature of the view: the unique neighbour holding a given multiset, or a
unique suitable wall. So each move is fixed by every symmetry of the view and never ambiguous. Every view not
listed means "stay, keep colour".

1. **A, alone on its node, sees exactly one neighbour {B}.** Move towards it ("follow").
2. **B, alone on its node, whose only occupied neighbour is {A}.**
   - If the node opposite A is a wall: move towards A, which swaps the two robots ("turn at the far wall").
   - Otherwise: move to the node opposite A ("travel").
3. **B, alone on its node, sees {A} and {M} as its only two occupied neighbours.**
   - If M is opposite A: move onto M ("column 0, climb").
   - If the node opposite A is a wall: stay ("arrival").
4. **Tower {A,B} whose only occupied neighbour is {M}.**
   - If the node opposite M is a wall: stay ("done").
   - Otherwise both robots move to the node opposite M; A recolours to M, B stays B ("shift").
5. **M, alone on its node, whose only occupied neighbour is the tower {A,B}.** Move onto it.
6. **Tower {B,M} whose only occupied neighbour is {M}.** The robot coloured M recolours to A and stays. The
   robot coloured B moves to the node opposite the wall whose opposite is not M, i.e. south ("split").
7. **Tower {B,M} whose only occupied neighbour is {A} (column 0).** The robot coloured M stays. The robot
   coloured B recolours to A and moves to the node opposite the wall whose opposite is not A, i.e. east.
8. **A, alone on its node, whose only occupied neighbour is the tower {B,M} (column 0).** Recolour to B and
   move to the node opposite the wall whose opposite is not the tower, i.e. east.

### 4.2 Correctness for every m >= 3, n >= 2

Let D_x = {M(0,x-1), A(0,x), B(1,x)} for 1 <= x <= n-1, and D_0 = the initial configuration.

**Descent in column x (pair A above B).**
- B sees only A, so it travels south by rule 2; A follows by rule 1.
- M is at distance at least 2 from B. M sees A only in the first round, and then stays (no rule applies).
- When B reaches row m-1, it sees the wall ahead and swaps with A (rule 2). The pair now has B above A and
  moves north by rules 1 and 2.
- The column is then fully visited.

**Ascent, x >= 1.**
- B at (1,x) sees only A, because M at (0,x-1) is diagonal to it, so B moves to (0,x).
- There B sees wall N, M on one side and A below, so it stays (rule 3). A moves under it, forming the tower
  {A,B} at (0,x) (rule 1).
- If x = n-1, the tower sees the wall opposite M and stays (rule 4). M joins it (rule 5). Now every robot has
  a 3-robot own node, no rule applies, and the configuration is terminal.
- Otherwise the tower and M shift east (rules 4 and 5). This gives M(0,x) and tower {B,M}(0,x+1). The tower
  splits (rule 6) while M stays, because it now sees {B,M}, not {A,B}. The result is D_{x+1}.

**Column 0.**
- After the ascent, B at (1,0) sees M ahead, A behind and the west wall, and climbs onto M (rule 3). A
  follows to (1,0).
- In the next round, rules 7 and 8 produce exactly D_1: the B-robot of the tower goes to (0,1) as A, and A
  goes to (1,1) as B. The corner robot keeps colour M.
- If m = 3, the swap puts B at (1,0) directly, and the same rules apply.

**Exploration.** By induction every column is swept top to bottom and back, so every node is visited.
Termination happens at the NE corner after about 2mn + O(n) rounds.

**Determinism.** Every move points at a unique neighbour, at the node opposite a unique neighbour, or away
from a uniquely determined wall. Such a direction is invariant under every symmetry of the view. Hence no
adversarial frame choice can change any move, which is all an FSYNC adversary can do.

### 4.3 Machine check, and the 2 x n case

`sim.py` evaluates the rule on the canonical view and computes the real move under **every** frame that
realises that view. If two frames give different moves it reports `AMBIGUOUS`. It also flags moves off the
grid, loops, and stopping before all nodes are visited.

All m x n grids with 3 <= m <= 30 and 2 <= n <= 30 explore and terminate with no ambiguity. That is 812
grids, about 21 s, using 37 distinct views. Since robots have no orientation, a 2 x n grid with n >= 3 is the
transpose of an n x 2 grid, which is covered.

### 4.4 Colours

- An earlier 8-colour variant (`alg3.py`) also works on all grids from 2 x 2 up.
- Automatic colour merging (`merge.py`) reduced that variant to 4 colours.
- The hand redesign above reaches 3 colours, the same as Nagahama's 4-robot algorithm.
- Merging A, B, M down to 2 colours breaks the rule table (`merge2.py`).
- **Open:** is there a 3-robot, 2-colour algorithm?

## 5. Status of the exact number

- **Upper bound:** 3 (this note).
- **Published lower bound for terminating exploration in this model:** 2, i.e. one robot is impossible.
- **Two robots:**
  - Rauch et al. Thm 1 proves perpetual exploration with two robots impossible, at phi = 1, for any bounded
    number of colours, in the exclusive model.
  - Their mechanism is that away from walls, unambiguous moves keep two robots on the line through them, and
    every turn is adversarial. That should also stop a terminating algorithm from ever sweeping the centre of
    a large grid. It applies even more directly with a corner start, and with towers, since a 2-robot tower
    has a fully symmetric view.
  - This adaptation has not been written down or checked here. So "exactly 3" is very likely but not proved
    in this note.
- **Recommended survey wording:** "Three robots with three colours suffice (FSYNC, phi = 1, no chirality,
  towers, corner start). Two robots are impossible for perpetual exploration [Rauch2021Chirality]; the
  terminating case for two robots is open, though expected to be impossible."

## 6. Caveats

- **Towers are used** (shift and split phases, and the final tower), as in Nagahama's model. The algorithm is
  not exclusive.
- **The start is a designated configuration**, as in all of Nagahama's algorithms.
- **Grid sizes:** correctness is argued for all m >= 3, n >= 2 (and 2 x n, n >= 3, by transposition). It is
  machine-checked up to 30 x 30. The 2 x 2 grid is not covered by `alg3c`; the 8-colour `alg3` covers it.
- **Interior gait search:**
  - The no-translating-gait lemma (Section 3) is exhaustive only for shapes of spread at most 7.
  - It covers deterministic moves only; ambiguous moves (adversary-resolved) were not included.
  - It is not needed for the main result.
- **Compute:** about 2 CPU-minutes in total.

**Files** (all in `search/grid/`):
- `core.py`, `sim.py`: model and verifier.
- `alg3c.py`: the 3-robot, 3-colour algorithm.
- `alg3.py`: the 8-colour variant.
- `merge.py`, `merge2.py`: colour merging.
- `gait.py`, `geogait.py`: interior gait searches.
