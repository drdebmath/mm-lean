# Two robots with one colour cannot explore a grid and stop (FSYNC, φ = 2, common chirality)

*A note for the authors of [Bramas2023Chirality] and [Nagahama2022Grid], 12 Nov 2026.  Formalised
in Lean: `MobilityMatters/Survey/ExplorationLuminous/GridTwoOneColour.lean` (the combinatorial
argument) and `GridTwoOneColourRun.lean` (the adversary in the egocentric grid engine); no
`sorry`, standard axioms only.*

## 1. What is cited, and what the cited proof covers

[Nagahama2022Grid] (IJNC 12(1), Table 1) gives, for terminating exploration of grids under FSYNC
with visible distance φ = 2, one colour and a common chirality, the lower bound **3 robots**,
citing [5] = [Bramas2023Chirality].  The survey records this as the row
`lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1` (two robots with one colour cannot).

[Bramas2023Chirality] Theorem 2 ("The PFGE problem is not solvable with two robots and only one
color, for any finite visibility range") is about **perpetual** exploration (PFGE: every node is
visited infinitely often).  Its proof starts from Lemma 1:

> Lemma 1.  Let A be an algorithm that solves the PFGE problem using n robots.  For every grid G
> …, for every node u in G, there exists a configuration C such that a robot is located at u and
> the algorithm A′, where Init′ is identical to Init except that C ∈ Init′(G), solves the PFGE
> problem.

The proof of Lemma 1 takes a configuration C_k reached by an execution and observes that every
execution suffix from C_k still visits every node infinitely often.  This is a property of
perpetual exploration only.

## 2. Why the restart fails for terminating exploration

For terminating exploration, a suffix of a correct execution need not visit the nodes the prefix
has already visited.  A typical correct algorithm visits a corner first and never comes back.  So
adding C_k as an initial configuration does not give an algorithm that explores from C_k.

The robots cannot be moved to a centre of the grid "without loss of generality" either: the
initial configuration is the algorithm's choice ([Nagahama2022Grid] §2.3: "A solves P if there
exists an initial configuration C0 such that A solves P from C0").  The rest of the proof of
Theorem 2 (Lemma 3, and a robot "located at a center of the grid" initially) depends on this
restart.  So the cited proof does not cover the terminating case.  We do not claim the statement
is false; below is a proof of it for the terminating case.

## 3. The argument for terminating exploration

Take the 20 × 20 grid.  A robot is **deep** when it sees no wall, i.e. every node within distance
2 exists; with φ = 2 this means its row and column are in 2..17.  Let the **core** be rows and
columns 7..12 (36 nodes).  The adversary uses rotations only and chooses, in every round:

1. **Trap.**  A deep robot that does not see its partner has the same view in every frame (it
   sees only itself).  If it moves, the adversary sends it to its *trap partner*: the node of the
   same row whose column differs from its own in the last bit.  So it oscillates between two
   nodes, both deep.  This is the "freeze" of [Nagahama2022Grid] Theorem 1.
2. **Half turn.**  Two deep robots that see each other, or share a node, get frames a half turn
   apart.  Since the robots are identical (one colour, no other memory) and no wall is visible,
   their views are equal.  So they take the same local action and move in opposite global
   directions.  The **sum of their positions is constant** while this lasts.
3. Otherwise, the identity frame.

Consider the first round t* in which some robot r is in the core; before t* no core node is
visited.  At t*:

* **The other robot s sees no wall.**
  * *If s is close to r, or close after the next trap step* (distance ≤ 4 now or after it), the
    robots stay in the ball of radius 4 around their midpoint c / 2.  Deep pairs keep the sum c
    (step 2).  Two trapped robots that step in opposite directions keep it too.  Two trapped
    robots that step in the same direction never come into sight again and oscillate between four
    nodes.  The ball cannot contain both (7, 7) and (12, 12), so one of them is never visited.
  * *Otherwise* both are trapped forever, between four nodes, and a corner of the core is missed.
* **s sees a wall.**  Then r is trapped, between two nodes at depth ≥ 6.  As long as s is not
  deep it moves at most one step per round.  When it first becomes deep, it is at depth 2, too far
  to see r, and it is trapped in turn, at depth ≤ 3.  So s never enters the core, and r visits at
  most two core nodes.

In every case a corner of the core is never visited, so the robots do not explore the grid.  This
holds for every rule table, every designated start, and whatever the robots do near the walls.

**Remarks.**
* The same argument works for any finite φ on large enough grids.
* It also covers any number of colours if the two robots start with the same colour and never
  change it.  With two colours, the robots may break the symmetry of step 2, and indeed
  [Nagahama2022Grid] Algorithm 1 explores with two robots and two colours.
* The adversary uses rotations only, so the argument holds with a common chirality.

## 4. Checks

* **Relaxed game** (`search/grid-two-one-colour/relaxed.py`).  Every robot chooses freely in
  every round, except the opposite moves of a deep pair.  From every state with a robot in the
  core, the core nodes reachable afterwards never cover the core:
  * 20 × 20, core depth ≥ 7: at most 22 of 36;
  * 14 × 14, depth ≥ 5: 14 of 16;
  * 10 × 16, depth ≥ 4: 12 of 16.

  So a much smaller grid than 20 × 20 suffices for the argument.  10 × 10 and 12 × 12 do not.
* **Real views** (`search/grid-two-one-colour/simcheck.py`).  1500 random rule tables on the
  20 × 20 grid, 3000 rounds each.  The two views under half-turn frames were always equal, the sum
  of a deep pair's positions was kept, an isolated deep robot's view was the same in all four
  frames, and two isolated deep robots always acted alike.  At most 7 core nodes were visited.

## Literature

**The novelty check is still owed.**  We have read only the conference version of
[Bramas2023Chirality] and the IJNC version of [Nagahama2022Grid].  We have not checked the
journal versions or the papers that cite them for a terminating lower bound with two one-colour
robots.  So we do not claim that the result is new; the claim here is only that the cited proof
does not cover the terminating case.

## 5. Relation to our earlier result

`proof/grid-two-robots.md` (Lean: `Theorems/GridTwoRobots*.lean`) proves that two robots cannot
explore and stop with φ = 1, **no** chirality and **any** number of colours.  The two results are
independent:
* the earlier one allows more colours but weaker robots (φ = 1, reflections);
* this one has φ = 2 and a common chirality, but one colour.

The earlier proof needs its strip lemmas because two robots with colours can form a pair that
translates (its "runs").  For identical robots, the half turn of step 2 fixes the midpoint, so no
pair can translate and the argument is much shorter.  Its Lemma 2 ("freeze") is our trap.  The
two Lean developments share no lemma: they are on different engines (`LuminousGrid` and
`GridEgo`).
