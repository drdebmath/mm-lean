# Referee report: `proof/mutual-visibility-nonrigid.md`

Referee scripts: `search/mutual-visibility-nonrigid/review/`. They are
written from scratch in exact `Fraction` arithmetic and do not import `shrink_sim.py`.
- `replay.py`: Shrink transcribed from the paper, and the replay of Section 4.1.
- `aftermath.py`: what happens after the collision.
- `rigid_tie.py`: a side finding about line 19.

The total CPU time was under 2 seconds.

Sources read in full:
- Di Luna et al., Inf. Comput. 2017 (`papers/DiLuna2017Mutual.pdf`): Sections 1–3, 6.4, 6.5 and 7.
- Bhagat–Mukhopadhyaya, arXiv 1708.02825v1 (`papers/Bhagat2019Persistent.pdf`): the whole paper.
- The survey entry `data/problems/mutual-visibility.json`.

## Verdict per claim

| Claim | Verdict |
|---|---|
| (1) Bhagat–Mukhopadhyaya settle the colour question (2 colours, non-rigid SSYNC, $\delta$ and $n$ unknown) | **Accepted, with caveats.** The model matches and the reduction from bit to light is sound. Their proofs are sketchy, so "medium" is a fairer confidence than "medium–high". Corrections C1–C3. |
| (2) Shrink, unchanged, collides under non-rigid SSYNC (4-robot execution) | **Confirmed** by an independent exact replay. Every move is what the algorithm prescribes, under the stated resolution of "any edge". The scope must be stated more carefully (C4, C5). It can be strengthened to an outright failure of Mutual Visibility (C6). |
| (3) The patch is safe (sketch); liveness is open | **Sketch acceptable in outline, with one real gap** (C7, which comes from line 19 of the paper itself) and two smaller ones (C8, C9). |
| (d) The paper states the conjecture | **Confirmed**, verbatim (quoted below). |

## (d) The conjecture: quotation

Di Luna et al., Section 7 (p. 55 of the local copy):

> "We conjecture that Algorithm 1, which uses only 2 colors and has been designed and proven correct
> for Rigid SSynch robots, can be applied with no changes also to Non-Rigid SSynch robots (we could
> prove that 2 colors are sufficient in this model under the assumption that the robots know δ)."

Section 6.4 also asserts that "the invariants discussed in Section 3.2.1 keep holding" under
non-rigid moves. The counterexample shows that the invariant about line 22 does not.

## (b) Claim 2: independent check

### Transcription

My transcription of Algorithm 1 (paper p. 12) agrees with Section 1 of the report on lines 4–22,
including:
- $u=a/2$ and $\gamma=1/2$ at lines 12–13;
- the strict "<" at line 16;
- line 19: "else if α + β = γ and r.position is closer to b than u then u ← r.position";
- $v=\gamma b$ and the move to $(u+v)/2$;
- line 22: "Move to the midpoint of any edge of H".

### Replay (`replay.py`)

- **Round 0.** All three vertices make the default move. The result is the same under both
  handedness choices. The new positions are $C_1=(13/4,9/4)$, $A_1=(23/4,9/4)$ and $B_1=(4,9/2)$.
  $Q$ is strictly interior, it is seen by all three vertices, and all three show *Vertex*.
- **Round 1, $Q$.** Line 22 applies: $|V|=4$, $Q$ is not a vertex, and the others all show
  *Vertex*. The three edge midpoints are at squared distances $13/160$, $193/160$ and $13/10$. The
  report's "≈1.21" is $193/160$. So $M=(29/8,27/8)$ is the nearest one.
- **Round 1, $C_1$.** With $a=A_1-C_1$ and $b=B_1-C_1$, the levels are $A_1:1$, $B_1:1$, and
  $Q_1:(\alpha,\beta)=(1/10,2/5)$, so level $1/2$. Line 19 fires and the destination is
  $(297/80,261/80)$.
  - With the opposite handedness, $C$ goes to $(83/20,27/10)$, and $Q$ would have to head for
    $\mathrm{mid}(C_1A_1)$ instead. So the adversary needs the handedness stated in the report.
- **Interruption.** Stopping $Q$ halfway, at a travelled distance of $\sqrt{13/640}\approx0.1425$,
  puts it at the same point. `COLLISION` is confirmed.

### Line 19 under both readings

"Closer to b" can be read literally (Euclidean distance to $b$) or as intended (closer to $v$ along
the level-$\gamma$ line). Both readings give $u=Q_1$ here, because $Q_1$ lies between $a/2$ and
$b/2$ on the level-$1/2$ segment, at parameter $4/5$. So the counterexample does not depend on how
line 19 is read.

### Legality of the interruption

Legality is fine. The paper requires only that an interrupted robot moves at least $\delta$, and
that $\delta$ is fixed by the adversary (§2.1). The scaling argument for every $\delta$ is valid,
because every rule used is similarity-invariant.

Activations are also legal. $Q$ idles in round 0, and fairness only requires infinitely many
activations.

### "Collision in the paper's sense"

The report's Section 1 quotes §2.2 as "collision avoidance … is a requirement". The full sentence is:

> "collision avoidance **of robots with the same color** is a requirement for any solution
> protocol"

The colliding robots here have different colours (*Vertex* and *Off*). The title, the abstract and
Theorems 1.1/1.2 do say "without collisions", so the refutation stands on the paper's own standard.
But the ellipsis hides the qualifier (C5).

**Strengthening (C6).** The point can be made moot. `aftermath.py` continues the execution:
- Round 2 activates $Q$ alone. $Q$ is now at a hull vertex (it shares the point with $C$), so it
  sets *Vertex*. It then sees only *Vertex* lights, itself included, and **terminates**.
- Round 3 activates $C$, $A$ and $B$. Each of them sees only *Vertex* lights and **terminates**.

All four robots have terminated with two of them on one point. So Mutual Visibility, which requires
$n$ distinct positions, **is not solved**. This holds under both semantics for a co-located robot,
whether it is in the view or not. The paper's conjecture is therefore false even if collisions
between differently coloured robots were tolerated.

### "Any edge": adversarial or frame-dependent?

The paper's model is deterministic (§2.1: "executes a deterministic algorithm"). So "any edge" is
the designer's choice, made as a function of the snapshot in the robot's local frame. The rigid
proof (§3.2.1) is valid for every choice.

The counterexample therefore refutes the conjecture in the reading "Algorithm 1, with any
resolution of line 22". It also refutes two concrete resolutions:
- every frame-dependent resolution in which the adversary can make $C_1B_1$ the chosen edge;
- the nearest-midpoint rule. This rule is worth stressing: it is the rule the same paper uses for
  Algorithm 2 (line 41, and p. 26: "it always chooses the closest of such midpoints").

It does **not** refute the reading "some resolution of 'any edge' works". The report's "patch" is
itself such a resolution, so it is Algorithm 1 "with no changes" in that reading (C4).

## Corrections and gaps

**C1 (claim 1; §0, §2.1, §2.2): name the memory model in the survey's terms.**
- Bhagat–Mukhopadhyaya use the FSTATE model. The survey's terminology for this is an *internal
  light* (FSTA, `exploration-luminous.json` / `gathering.json`, after [Flocchini2016Constant]).
- The precise statement is: a 1-bit FSTATE algorithm is a 2-colour *internal-light* algorithm. Its
  initial bit is 0 for every robot, which matches all lights *Off*. Hence it is also a 2-colour
  full-light algorithm.
- The reduction is correct: in Di Luna's model a robot sees its own light. The answer is even
  slightly stronger than needed, because the other robots' lights are never read.
- Also say that $Q$-type issues do not arise. Their algorithm never moves a robot that is not
  between two collinear robots.

**C2 (claim 1; §2.1 table, §6): unresolved points in Bhagat–Mukhopadhyaya to disclose.**
- **Randomness.** Type-1 moves "randomly choose" a line of collinearity and a direction (§III.D,
  Algorithm 1). In the survey's deterministic model this must be read as an arbitrary choice made
  by the adversary or the frame. The proof of Lemma 2 does not use probability, so the reading is
  plausible, but say so.
- **Lemma 1, Case 1, is wrong as written.** It claims that the decrease of the distance $d^k_{ij}$
  is at most $\tfrac{3}{34}d^k_{ij}$. Moving $r_i$ pivots the line $L_{ij}$, so $d^k_{ij}$ can
  change by about $\varepsilon|jk|/|ij|$.
  - It is repairable through the area: $\sigma_i\le d^i_{jk}/34$, so each robot changes the area by
    at most $1/34$ of it. The quadratic term is at most $4/1156$ of the area.
- **Lemma 1, Case 2** (triples that are not mutually visible) argues through a "contained triangle".
  Containment is not preserved once the contained triangle's vertices move.
- **Lemma 2** (liveness, cycles of lines of collinearity) is informal.

So the result is published but thinly proved. Lower the confidence from "medium–high" to "medium",
and keep "not refereed". The report already says it is not refereed. The FAW 2019 version may
contain fuller proofs, but I could not access it, and I could not confirm the LNCS volume number
(11458) independently.

**C3 (claim 1; §6): termination matches the model.** Their termination is local (§III.E: "A robot
terminates … when it finds itself as a terminal robot"). Di Luna's definition (§2.1–2.2) allows
this:
- a terminated robot stays still forever;
- the protocol must reach a configuration with distinct positions and no three collinear, and then
  terminate.

This is consistent with the report. Worth adding: if all robots are terminal, no three are
collinear, because the middle robot of a collinear triple is non-terminal.

**C4 (claim 2; §0 first bullet, §4.1, §4.2 heading): scope of the refutation.**
- State that the refutation concerns Algorithm 1 under every admissible resolution of line 22, and
  in particular nearest-midpoint, the rule of the paper's own Algorithm 2.
- Call §4.2 a *refinement* of line 22, not a change. If the refinement's liveness were proved, the
  conjecture would hold in the existential reading.
- §0's sentence "This refutes, as literally stated, the conjecture" should read: "refutes the
  conjecture for Algorithm 1 as written, where 'any edge' is resolved by the robot's local view
  (adversarial frame) or by the nearest midpoint".

**C5 (§1, "Collisions are forbidden"; §4.1 Remarks): restore the qualifier.** Restore "of robots
with the same color" in the quotation from §2.2, and say that the paper's theorems claim freedom
from all collisions. Then add C6.

**C6 (§4.1): add the failure of Mutual Visibility.** Extend the execution by two rounds, as in
`aftermath.py`. All four robots terminate, and $C$ and $Q$ share a point. This turns "a collision"
into "Algorithm 1 does not solve Mutual Visibility", independently of which collisions count.

**C7 (§1 line 19; §4.3 items 2, 3 and 4, first case): line 19 read literally is unsafe even in rigid
SSYNC. The patch's safety sketch silently needs the intended reading.**
- `rigid_tie.py` builds the counterexample: $p=(0,0)$, $a=(10,0)$, $b=(4,4)$, with two internal
  robots at level $1/4$:
  - $u_1$ at the foot of the perpendicular from $b$, so $u_1$ is Euclidean-closest to $b$;
  - $w=(u_1+v)/2$.
- Activate only $p$, with a rigid move. Under the literal rule, $u=u_1$ and $p$ lands **on $w$**.
  This is a collision in the rigid model, and Theorem 3.1 fails as literally written.
- The cause: the triangle $pab$ is obtuse at $b$, so Euclidean distance to $b$ is not monotone
  along the level-$\gamma$ line.
- Under the intended reading (closest to $v=\gamma b$ along that line, as in Fig. 1(a)), there is no
  collision.
- Consequences for the report:
  - Section 1 transcribes line 19 literally. Add a footnote that the intended reading is
    "closest to $v$", and that the literal one is a typo-level flaw of the paper.
  - §4.3 item 4, first case, argues "$d_c\neq Q$ because $v\neq Q$". That suffices only when
    $u=Q$. When $u\neq Q$, one needs that no level-$\gamma$ robot lies strictly between $u$ and
    $v$. This holds under the intended reading only.
  - Items 2 and 3 ("the rigid argument applies", "regions are disjoint as in the rigid case")
    inherit the same dependence.
- The Section 4.1 counterexample is unaffected, as shown above.

**C8 (§4.4): mid-execution configurations.** "A suffix is a rigid SSYNC execution … the rigid proof
then gives termination" assumes that Theorem 3.1's proof applies from any configuration that
satisfies the invariants, with lights that are not all *Off*. The rigid proof is stated from a
start with all lights *Off*. Say that it uses only the invariants of §3.2.1, or check that it does.
Also, the potential calculation for default moves is correct; I re-derived the bound
$\Delta\Phi\le-\sum\lambda_i|g_i|^2/4$ including the cross terms.

**C9 (§4.3, minor).** State explicitly two facts the sketch uses:
- line 22 fires only for the unique internal robot, which is visible to every vertex. This follows
  from "Vertex ⇒ strict vertex": any second internal robot, or any robot on an edge, would show
  *Off* and be visible.
- in SSYNC only end-of-round positions matter (§2.1: "atomically and instantly"), so crossing paths
  are not collisions.

Both are true, and the level argument in item 4 is complete over its three cases. I checked every
combination of $\mathrm{level}_c(Q)$ and $\mathrm{level}_c(m)$ against $\gamma_c\le1/2$.

**C10 (§2.1 table, minor).** The search result for Springer DOI 10.1007/978-3-030-24922-9_24
appears to be Bhagat–Gan Chaudhuri–Mukhopadhyaya, SIROCCO 2019 (ASYNC, FSTATE). According to its
summary, it assumes **knowledge of $n$**. So it does not bear on the $n$-unknown question, and the
table can say so instead of "not read". This is not verified: the Springer page redirected to a
login.

**C11 (survey data, for the editor).** The variant `lights-ssync-nonrigid` lists no
`movement: non-rigid` assumption, unlike its siblings, which list `movement: rigid`. Worth adding
when the entry is updated.

## What I could not check

- The FAW 2019 text of Bhagat–Mukhopadhyaya. I read only arXiv v1.
- Sharma–Busch–Mukhopadhyay, ALGOSENSORS 2015, beyond what the report says.
- The simulations of §5 (`shrink_sim.py`, `hp_sweep.py`, `hiprec.py`). I did not re-run them. They
  bear only on the liveness evidence, which the report marks as open.

## Bottom line

- **Claim 2 holds:** an explicit, exactly verified execution. Accept it after C4–C6. With C6 it is a
  genuine failure of Mutual Visibility, not only a collision.
- **Claim 1 holds:** two colours suffice, through the 1-bit internal-light algorithm of
  Bhagat–Mukhopadhyaya. Their proofs are weak in places (C2), so give it medium confidence.
- **Claim 3, the patch's safety:** acceptable as a sketch once it adopts the intended line-19 rule
  (C7). Its liveness remains open, as the report says.
