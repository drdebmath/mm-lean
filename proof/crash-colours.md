# Crash-tolerant ring exploration: f + 2 robots need two colours

**Setting** (Ooshita et al., OPODIS 2024; the survey's *Rings, FSYNC, perpetual, up to f crashes*).
- $k$ robots on an anonymous, unoriented ring of $n$ nodes, under the FSYNC scheduler.
- Visibility $\varphi = 1$ with multiplicity detection, and lights with $c$ colours.
- At most $f$ robots crash. A crashed robot never moves again and looks exactly like a correct
  one.
- The algorithm chooses the initial positions and colours.
- **Perpetual exploration** means that every node is visited infinitely often in every execution.

What was known:
- $k \ge f+2$ is necessary for any number of colours [Ooshita2024Crash].
- Upper bounds: $(k, c) = (f+2,\ 3f+2)$ [Ooshita2024Crash], and $(2f+2,\ O(\log f))$, $(4f+2,\ 2)$,
  $(6f+3,\ 1)$ [Ooshita2025Colors].
- No lower bound on colours: both papers list it as open.

## Theorem

For every $f \ge 1$ and every ring of $n \ge 10(f+2)$ nodes, $f+2$ oblivious robots (one colour)
cannot explore the ring perpetually when up to $f$ robots may crash. For $f = 1$ this holds for
every $n \ge 6$.

**Corollary.**
- With the optimal number of robots, $f+2$, at least **two colours** are necessary.
- Equivalently, robots without lights need at least **$f+3$ robots**.

So the colour complexity at $k = f+2$ is between 2 and $3f+2$, and the robot complexity at $c = 1$
is between $f+3$ and $6f+3$.

## Proof

**The adversary.**
- It crashes any $f$ robots at time 0. They stay forever where the algorithm placed them.
- Two correct robots $a$ and $b$ remain.
- Let $I$ be the longest arc of nodes that is empty at time 0. There are at most $f+2$ occupied
  nodes, so $I$ has at least $(n-(f+2))/(f+2) \ge 9$ nodes.
- The **depth** of a node of $I$ is its distance to the nearer end of $I$, that is, to the
  nearest node outside $I$. Nodes outside $I$ have depth 0.
- **Rule:** when a correct robot's view is symmetric and its decision is to move, the adversary
  sends it one step shallower, toward the nearer end of $I$.

We show that no correct robot ever reaches depth 5. $I$ has at least 9 nodes, so its middle node
has depth at least 5 and is never visited.

**Two facts.**
1. A robot at depth $\ge 2$ sees no crashed robot, since crashed robots have depth 0. So its view
   is one of three:
   - `1·0·0`: it is alone and sees nobody;
   - `2·0·0`: the two correct robots share its node, and nothing is next to it;
   - `1·0·1`: the other correct robot is on one neighbour.

   If the two correct robots are near opposite ends of $I$, they are never adjacent, since $I$ has
   at least 9 nodes. Each then behaves as if it were alone.
2. The first two views are symmetric. By the rule, a robot with either view moves one step
   shallower or stays. So a robot at depth $\ge 2$ goes deeper **only** on view `1·0·1`:
   - with decision B (toward the other robot), when the other robot is deeper;
   - with decision A (away from it), when the other robot is shallower.

Write $p$ for the decision on `1·0·1`.

**Case $p \in \{S, B\}$: no robot ever goes deeper than 2.**
- A robot at depth $\ge 2$ goes deeper only by moving toward a deeper robot (B).
- That robot is then at depth $\ge 3$ and sees the mover on view `1·0·1`, so it moves toward it
  (B): the two swap places.
- So no robot exceeds the deeper one's depth. Depth 2 itself is reached only from depth 1.

**Case $p = A$: the invariant (J).**
- At most one correct robot has depth $\ge 3$.
- Every depth is $\le 4$.

(J) holds at time 0, when both robots are outside $I$. Suppose it holds at some time.

1. **How a robot gets deeper than 2.** A robot first reaches depth $\ge 3$ only by a *push*: it
   is at depth $d \ge 2$, the other robot is at $d-1$, and it moves away to $d+1$.
   - If $d - 1 \ge 2$, the other robot also has view `1·0·1`, so it moves away too, to $d-2$.
   - If $d - 1 = 1$, the other robot ends at depth $\le 2$.
   - $d \ge 4$ is impossible, because it would put both robots at depth $\ge 3$.

   So a push leaves the pusher at depth $\le 4$, and the other robot at depth $\le 2$.
2. **The shallower robot stays shallow.** While one robot is at depth $\ge 3$, the other, at depth
   $\le 2$, cannot get deeper than 2:
   - From depth 2 it would need a push, which needs the deeper robot on its shallower side.
   - Or it would need a B-move, but $p = A$.
3. **The deeper robot cannot be pushed further.** The robot at depth 3 or 4 is pushed only if the
   other robot is adjacent on its shallower side.
   - At depth 4 that would put the other robot at depth 3, which item 2 rules out.
   - At depth 3 the push leads to depth 4, which is allowed.
   - Otherwise this robot is alone, so it stays or moves shallower.
4. **No deep tower.** A tower at depth $\ge 3$ would put both robots at depth $\ge 3$.

So (J) holds again after the round. ∎

For $f = 1$ the bound $n \ge 6$ comes from an exhaustive search (below). On 5 nodes some algorithms
survive, a degenerate case where three robots occupy almost every node.

**Robustness.**
- The proof only uses the three views a correct robot can have deep inside $I$. So it also holds
  with weak multiplicity detection or none.
- Larger visibility $\varphi > 1$ is not covered; the case analysis would have to be redone.
- It does **not** hold for two or more colours. Then two robots can explore without faults
  [Ooshita2022Ring], so the proof's starting point fails.

## Checks by computer (`search/`)

- `crash.py` plays the full game for $f = 1$, $k = 3$, one colour. On every
  (algorithm, start) pair for $6 \le n \le 20$, the adversary wins: it needs to crash a robot only
  when the robots could explore without faults, and crashing a robot at time 0 is always enough.
  On $n = 5$, 54 algorithms survive.
- `crash_all.py` covers all $n \ge 6$:
  - exhaustively for $6 \le n \le 29$, crashing robot 0 at time 0;
  - for $n \ge 24$, by an adversary that keeps every robot within 3 of its start, checked on
    $n = 30$, where every pattern of small distances occurs.

  Result: `ALL BEATEN`.
- `depth.py` runs the adversary of the proof ($f = 1$, every table, start and crashed robot,
  $n = 40$). The deepest any robot gets into the longest empty arc is 3.
- `depth_abstract.py` checks the proof's case analysis for every $f$. It over-approximates robots
  at depth $\le 1$ (any move at all) and follows all 12 tables on the three views deep inside $I$.
  The deepest reachable depth is 4 when $p = A$ and 2 otherwise, matching the proof.

## Novelty

A literature search covered:
- both Ooshita et al. papers;
- Ooshita–Tixeuil, the Datta et al. papers, Nagahama et al., torus and grid exploration, and
  stand-up indulgent gathering;
- everything Semantic Scholar and OpenAlex list as citing these.

It found no colour lower bound for crash-tolerant exploration (confidence about 80–85%). The
closest result is Ooshita–Tixeuil's: two one-colour robots cannot explore a ring without faults
when $n \ge 6$. That result does not imply this one, because the crashed robots stay visible and
can push the correct robots, which is exactly what the depth argument handles.

## Four robots are not enough either ($f = 1$, one colour)

`search/c/crash4.c` is an exhaustive search in C. For each decision table it builds the whole game
graph and computes every state from which the adversary can avoid some node forever. A state is
the positions of the correct robots and of the crashed robot, if any.
- **Cross-checks against the Python code:** for 3 robots it finds the same 96 tables that explore
  without crashes ($n = 8$), and the same 54 tables that survive a crash on the degenerate ring
  $n = 5$.
- **Four robots, one colour, $f = 1$:** there are 139,968 decision tables, over 13 views.
  - 39,840 of them explore perpetually when nothing crashes.
  - **None** of them survives one crash, from any start, on rings of $n = 9$, 11 and 13 nodes.

So for $f = 1$ oblivious robots need **at least 5 robots** on these ring sizes, against 9 that
suffice. This goes beyond the general bound $f + 3$ of the theorem. Crashing a robot at time 0 no
longer suffices here, since three correct robots can walk as a caterpillar; the adversary has to
crash a robot later.

This is a computer result for three ring sizes, not yet a proof for all $n$.

## What is next

- **$f = 1$ with one colour:** are 5 robots enough? There are 816,293,376 tables; the search runs
  in parallel.
- **$f = 1$ with two colours:** are 3 robots enough? If yes, two colours are exactly right for
  $f = 1$. A lazy search (`search/c/lum3.c`) has not settled this. On $n = 8$, 114 of the 288
  starts are proved impossible; the rest stay open after 400,000 search nodes, and no algorithm
  has been found.
- **General $f$ with one colour:** the gap between $f+3$ and $6f+3$ robots. A natural guess is
  that one-colour robots must move in groups of at least 3 and that each crash can stop one group,
  which would point to about $3f+3$. Nothing is proved.
