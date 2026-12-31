# W2 design: coverage by the decision time, for every schedule and every arbitration

Coordinator's design, 10 November 2026. This is a paper proof of
`Assemble.DynamicRing.KnownNDecisionCoverage` for `knownNAlgorithm`, organised as lemmas to port.
It is not machine-checked. The finite checks of 6 November
(`scratch/dynamic-w2/*.py`, rings 3–6, slack 0–2) found no violation of the statement.

## 1. Setting and notation

Ring of `R = w.n + 3` nodes, bound `N = R + slack ≥ R`. Two agents `a`, `b`. `T1 = 2N − 4`,
`T2 = 3N − 6`. In each round at most one edge is missing. Engine facts used (all are in
`DynamicRing.lean` or already proved in the W2 files):

* E1. An agent whose request is granted moves in the same round if its edge is present;
  otherwise it stays, holds the port, and has `lastBlocked`.
* E2. A request for a port is refused only if another agent at the same node holds that port or
  wins the arbitration for it. Agents at different nodes, or asking for different physical
  ports, are both granted.
* E3. Phases `bounce` and `forward` are absorbing; an `init` agent asks for its own port 0.
* E4. Two agents asking for two **distinct** edges in one round: at least one moves
  (`snapshot_one_of_two_edges`).
* E5. An agent that did not move in a round in which it was at a node holds its port in the
  next configuration, unless its request was refused.

"Physical direction" is the reference direction: `+` is `p ↦ p + 1`. `m_a(t)`, `m_b(t)` are the
numbers of moves made up to configuration `t`.

**Face-to-face.** The two agents are at the two ends of one edge and each asks for that edge.
This is the only situation, with agents at distinct nodes moving in opposite physical
directions, in which a single missing edge stops both. If the edge is present both cross it in
the same round (a swap): the sum of moves increases by 2.

## 2. Three counting lemmas (no engine)

Let `a` start at `0` and `b` at `d`, `0 ≤ d ≤ R − 1`.

* **G1 (same direction).** Both move in direction `+`. The ring is covered as soon as
  `m_a ≥ R − 1`, or `m_b ≥ R − 1`, or (`m_a ≥ d − 1` and `m_b ≥ R − d − 1`). If moreover `a`
  has never stood on `b`'s node and conversely (`m_a ≤ d − 1 + m_b`, `m_b ≤ R − d − 1 + m_a`)
  and `m_a + m_b ≥ 2R − 4`, the ring is covered. (If not covered, either `m_a ≤ d − 2` and
  `m_b ≤ R − 2`, sum `≤ R + d − 4`, or `m_b ≤ R − d − 2` and `m_a ≤ R − 2`, sum
  `≤ 2R − d − 4`; both are `< 2R − 4` for `1 ≤ d ≤ R − 1`.) Largely in Lean already:
  `distinct_long_forward_arcs_cover`, `coverage_of_separated_forward_progress`.
* **G2 (towards each other).** `a` moves `+`, `b` moves `−`. The nodes strictly between
  (`1 … d − 1`) are covered iff `m_a + m_b ≥ d − 1`. The ring is covered iff that holds and
  (`d = R − 1`, or `m_a + m_b ≥ R + d − 1`, or `m_a ≥ R − 1`, or `m_b ≥ R − 1`).
  The agents are face-to-face exactly when `m_a + m_b = d − 1` (first approach, needs
  `d ≥ 1`) or `m_a + m_b = R + d − 1` (already covered). In Lean: `opposing_arc_covers`,
  `coverage_of_opposing_progress` cover part of this.
* **G3 (apart).** `a` at `y` moves `−`, `b` at `y` or `y + 1` moves `+`, and the nodes already
  visited are an arc `[y − e, y]` (or `[y − e, y + 1]`) with `e ≥ 0`. After `m'_a`, `m'_b`
  further moves the ring is covered if `m'_b + max(m'_a − e, 0) ≥ R − 1 − e` (minus one more
  when `b` starts at `y + 1`). In particular it is covered if `m'_a + m'_b ≥ R − 1`.
  Face-to-face on the far side occurs only when the ring is covered.

## 3. The four cases

Orientation is "same" if `w.reversed 0 = w.reversed 1`, "opposite" otherwise. By the symmetry
of the statement in the reference direction one may assume `a`'s port 0 is `+`.

### Case A: co-located, opposite — DONE
`knownN_colocated_opposite_coverage` (and the tail version `tail_opposite_coverage`).

### Case B: separated, opposite orientations

No phase change occurs before `T1`: the agents ask for different physical ports when at one
node, so no refusal; the catch test `ownPort = none ∧ onPort0 > 0` needs the other agent on
the observer's own port 0, impossible with opposite orientations; the caught test
`ownPort = some false ∧ atNode > 0` needs the other agent in the node without a port while
the observer is blocked on its port, and an agent can enter the observer's node only across
the observer's edge (then the observer was not blocked and has left) or from the other side
(then it moves in the observer's direction: same orientation). **Lemma B0**: both agents are
`init` at every `t ≤ T1`. (Existing: `knownN_step_init_no_event`, `knownN_separated_observation`.)

Let `S(t) = m_a(t) + m_b(t)`. If `b` is "behind" `a` (they move apart), G3 applies with
`e = 0`-type counting and no stall: use the orientation in which they approach, i.e. choose
`d` as the distance from `a` to `b` in `a`'s direction; then G2 applies.

* **B1.** In every round `t < T1` that is not face-to-face, `S` increases by at least 1 (E4).
* **B2.** Face-to-face rounds form one interval `[t0, t1)` with `S = d − 1` throughout; the
  round `t1`, if the interval ends, is a swap and adds 2.
* **B3 (stall ends before `T1`, or never starts).** After the swap there is no stall until
  the ring is covered. An agent's blocked streak can reach `N − 1` only if the other agent
  moved in each of those rounds, which gives `N − 1 ≥ R − 1` moves of one agent in one
  direction: covered. So no uncovered bounce at `T1`, both continue in their direction
  (`init` → `forward`), and `S(T2) ≥ (d − 1) + 2 + (T2 − t1 − 1) ≥ N + d − 1 ≥ R + d − 1`
  using `t1 ≤ T1 − 1`. With no stall at all, `S(T2) ≥ T2`, and `T2 ≥ R + d − 1` unless the
  ring is tiny; treat `d = R − 1` by G2's first alternative and check `R = 3` separately.
* **B4 (stall holds at `T1`).** Let `s = T1 − t0`. If `s ≤ N − 2` then `t0 ≥ N − 2`, and by B1
  `d − 1 = S(t0) ≥ t0 ≥ N − 2`, so `d = R − 1` and the ring is covered at `t0` by G2. If
  `s ≥ N − 1`, both agents have a blocked streak `≥ N − 1` and are `init` at `T1`, so both
  bounce in round `T1` (rule: `elapsed ≥ 2N − 4 ∧ blocked ≥ N − 1`), and by E1 each may move
  in that same round. They now move apart from adjacent nodes having covered the arc between
  their starts: G3 with total need `R − 2` moves, one per round at least (E4), and
  `T2 − T1 = N − 2 ≥ R − 2`.

### Case C: co-located, same orientation

Round 0: both ask for the same physical port; exactly one, `w`, is granted
(`two_contenders_one_winner`), the other, `ℓ`, has `lastFailed` and bounces in round 1.
`w` either moved (stays `init`) or is blocked on the port and in round 1 sees `atNode > 0`
with `ownPort = some false`, so becomes `forward`. In both sub-cases, from round 1 on `w`
asks for `+` and `ℓ` for `−` until a phase change of `w`; `ℓ` is `bounce` forever.
G3 with `e = 0` (or `b` at `y + 1` if `w` moved in round 0): covered once
`m'_w + m'_ℓ ≥ R − 1`, with one move per round at least. So the ring is covered by round
`R ≤ T2`. The only possible later change is `w` (still `init`) bouncing at `T1` after a
blocked streak `≥ N − 1`; during that streak `ℓ` moved `N − 1 ≥ R − 1` times: covered.
A catch of `w` by `ℓ` or conversely needs them at one node again, i.e. after they met on the
far side: covered. Check `R = 3`, `N = 3` (`T1 = 2`, `T2 = 3`) by hand or by `decide`.

### Case D: separated, same orientation

Before any phase change both ask for distinct edges in direction `+`: one move per round at
least (`separated_same_direction_one_moves`).

* **D1 (no agent stands on the other's node before `T1`).** Then `S(T1) ≥ 2N − 4 ≥ 2R − 4`
  and G1 gives coverage by `T1`. In Lean under explicit hypotheses:
  `knownN_separated_same_init_coverage`; what is missing is the discharge of the hypotheses
  "both `init`" and "separated" from "no catch", by the first-time argument below.
* **D2 (catch at `tc < T1`).** Let `tc` be the first configuration in which the agents share
  a node; say `a` arrived at `b`'s node `y`. Then `b` did not move in round `tc − 1` and
  holds its port (E5; at `tc − 1 = 0` it asked and was granted, uncontested). `a` has no
  port. In round `tc`: `a` sees `ownPort = none ∧ onPort0 > 0` and bounces; `b` sees
  `ownPort = some false ∧ atNode > 0` and becomes `forward`, **unless** `tc ≥ T1`, excluded
  here, so the `T1` clause does not fire first. From round `tc` on `a` asks for `−` and `b`
  for `+`, forever. The visited set contains the arc from `a`'s start to `y`, of length
  `e = m_a(tc)`. G3: covered once `m'_b + max(m'_a − e, 0) ≥ R − 1 − e`, and
  `m'_a + m'_b ≥ T2 − tc ≥ N − 1 ≥ R − 1`, so `m'_b + (m'_a − e) ≥ R − 1 − e`.
* **D3 (first shared node at `tc = T1` or later).** By D1's counting applied up to `T1`
  (no shared node before `T1`), the ring is covered by `T1`.

## 4. Assembly

`KnownNDecisionCoverage` follows by cases on orientation and on `start 0 = start 1`, after
reducing to `a`'s port 0 = `+` (reflection of the ring commutes with `run`; if that symmetry
lemma is expensive, prove both reference directions through one statement parameterised by
the direction, as `DynamicRingTailProgress` already does with physical displacement).

## 5. Points to check while porting

* The exact round in which a phase change takes effect: the rule reads the configuration at
  round `t` and the new request is made in round `t` itself (E1). Counts above use this.
* Tiny rings: `R = 3`, where `T2 = 3` when `N = 3`. If a general inequality fails there, close
  the finitely many cases separately; do not change the statement.
* If any step is false in the engine, the finite simulators in `scratch/dynamic-w2/` should
  show a concrete execution; record it and stop that case.
