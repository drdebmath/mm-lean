# Referee report: `proof/amoebot-stationary-leader.md`

Refereed: the report and `search/amoebot-stationary-leader/separated.py`. Referee scripts are in
`search/amoebot-stationary-leader/review/`: `reenum.py` (an independent enumeration), `checks.py`
(spot checks), and outputs `reenum9.out` and `reenum10.out`. Total CPU time was about 2 minutes on
one core.

## Overall verdict

**Accept with minor corrections.** The answer to the survey's question is correct: yes, a unique
leader is sometimes impossible. Theorem 1, Theorem 2, Lemma 3 and the enumeration are correct as
mathematics. There are no fatal errors. The corrections concern:
- the attribution of the scheduler reading;
- one literature row;
- the wording "at least $m$ leaders";
- a small imprecision in Lemma 3;
- the generality of Theorem 1's schedule, when one activation interleaves several reads and
  writes.

| Claim | Verdict |
|---|---|
| Settled by Bazzi–Briones in the survey's model | **Accepted, at the report's stated confidence.** The full text is still unavailable (see §1). The abstract, as I re-read it on ASU Pure, says that leader election is possible iff their protocol elects a unique leader, and that failure implies a $k$-symmetry preventing fewer than $k$ candidates. Theorem 1 independently gives the impossibility half, so the answer to "is a unique leader *ever* impossible" does not depend on the full text. |
| Theorem 1 (weak scheduler, free symmetry) | **Correct.** Two gaps are easily fixed (E2, E3). |
| Theorem 2 (strong sequential, separated symmetry) | **Correct.** Checked by hand on the 6-ring, the radius-2 ring and the radius-3 ring. |
| Lemma 3 | **Correct.** One minor imprecision (E5). |
| Enumeration, $n \le 10$ | **Reproduced exactly** by an independent implementation. |
| Strong scheduler: 2 and 3 particles can elect a unique leader | **Correct.** |

## 1. Model and literature

- **Bazzi–Briones full text.** Retried: ASU Pure (abstract only, Springer DOI, no PDF), web
  search for Briones's thesis (not found), and the SSS 2018 brief announcement (not found). The
  full text is still not accessed. Their definition of "$k$-symmetric" is still unchecked. The
  report states this honestly.
- **E1 (attribution of the scheduler reading; Section 0 and Section 1).** The report says
  "Briones et al. 2023 say it does", that is, that the weak scheduler lets reads and writes of
  different activations interleave. Briones et al. 2023 (p. 7–8) actually call Bazzi–Briones's
  scheduler a **weak *sequential*** scheduler: "reading, writing, and moving are each individually
  atomic but may not necessarily be combined into a single atomic action". Taken alone, "sequential"
  could be read as forbidding concurrency. The better sources are these three:
  - Emek et al. (ICALP 2019, l. 383–385): "when a scheduler is allowed to schedule such particles
    simultaneously [Bazzi–Briones, Di Luna], it becomes impossible to elect deterministically a
    unique leader in some cases";
  - Dufoulon et al.: "In 'weaker' schedulers [3,22,23], where activations are non-atomic, it
    becomes impossible…";
  - Daymude et al. 2023: "asynchronous adversary".

  **Fix:** cite these three, and note that Briones et al. use the word "sequential". Even under the
  sequential-action reading, Theorem 1 survives, because its schedule can be serialised (see E2).
- **E4 (literature table, the Briones 2023 row).** That paper is about **2D and 3D** (face-centred
  cubic lattice) amoebot systems that are *contractible*, with assorted orientations. **Fix:** say
  "2D/3D, contractible". The conclusion of the row ("no holes, so Lemma 3 applies") is unaffected
  in 2D.
- The other quotations were checked against the local PDFs and are accurate. These are:
  - Dufoulon et al., l. 75–78 and l. 139;
  - Di Luna et al.'s definition: "centre of $k$-fold rotational symmetry that does not coincide
    with any vertex"; only $k = 2, 3$;
  - Chalopin–Das–Kokkou: "explicit termination is always possible but the number of elected
    leaders depends on the symmetry".

  One nuance: Chalopin et al. state the triangle example for a **synchronous** system, and say
  only that existing algorithms do not give a unique leader. They do not claim an impossibility.
  The report's phrase "does not prove the chirality impossibility" is fair.
- **The model of Section 1 is right.** Stationary means no expansions. A particle reads and writes
  its own memory and its neighbours' memory. Chirality without a common direction means the
  adversary chooses port 0. The output is $k \in \{1,2,3,6\}$ leaders.

  A point the report could add: in the variants where communication goes through per-port flags,
  a particle reads the flag of the neighbour's port that faces it. Equivariant labelling also
  preserves the "which port of the neighbour faces me" relation, because $\tau$ is an isometry of
  the lattice. So the argument covers that variant too.

## 2. Theorem 1

- **Equivariant port labelling is legal under common chirality.** A rotation by $60j^\circ$ maps
  lattice directions to lattice directions and preserves clockwise order. Each particle's labels
  stay a clockwise numbering, and only port 0 differs. Since the action is free, transport from
  orbit representatives is well defined. **Correct.**
- **Invariance.** Under equivariant labelling, an invariant state means equal views, including
  occupancy, which is $\tau$-invariant because $\tau(P) = P$. **Correct.** Constant versus
  unbounded memory and implicit versus explicit termination play no role: a terminated particle
  is terminated together with its whole orbit. **Correct.**
- **E2 (gap, easily closed): serialisation.** The proof applies the writes "simultaneously, in
  per-target orders $\prec_r$". If the scheduler executes atomic actions one at a time (the
  "weak sequential" reading, E1), a single global order of the writes is needed instead. It
  exists: list each $\tau$-orbit of write actions (writer $w$, then $\tau w$, …,
  $\tau^{m-1} w$) as a consecutive block, in any order of blocks. The restriction of this order to
  the target $\tau r$ is the $\tau$-image of its restriction to $r$, which is exactly the
  transported order the proof needs. **Fix:** add this sentence.
- **E3 (gap, easily closed): interleaved actions inside one activation.** The proof assumes that an
  activation is "all reads, then writes". If an algorithm's activation is a longer sequence
  (read, write, read, …), run the particles in lockstep. In phase $k$, every particle still active
  performs its $k$-th atomic action: the phase's reads first, then its writes, serialised as in
  E2. Equivariance is kept phase by phase, because particles in one orbit have identical action
  sequences. **Fix:** add this remark.

  The conclusion holds: at the end of each step the leader set is $\tau$-invariant, so its size is
  a multiple of $m \ge 2$.

## 3. Theorem 2

- **Proof structure.** Separated implies free (trivial). The sets $N[\tau^i p] \cap P$ for
  $0 \le i < m$ are pairwise disjoint: apply the definition to the particle $\tau^a p$ and the
  power $b - a$. An atomic activation of $q$ reads and writes only $N[q] \cap P$; the occupancy of
  empty nodes is static. So the $i$-th activation of a block sees the untouched $\tau^i$-image of
  the view at the start of the block, and writes the $\tau^i$-image of $p$'s writes into
  disjoint sets. The state is invariant at each block end. **Correct.**
- **Fairness.** Each particle is activated once per sweep. **Correct.**
- **Hand checks** (axial coordinates; two closed neighbourhoods meet iff the two nodes are at hex
  distance $\le 2$):
  - **6-ring around $(0,0)$, $180^\circ$.** $N[(1,0)] \cap N[(-1,0)] = \{(0,0)\}$, which is
    empty. Separated. For $120^\circ$, $(1,0)$ and $(-1,1)$ share the particle $(0,1)$, so the
    6-ring is not separated for $m = 3$. **Matches.**
  - **Radius-2 ring, $120^\circ$.** For the corner $(2,0)$ and its image $(-2,2)$ the distance is
    4. For the side node $(1,1)$ and its image $(-2,1)$ the distance is 3. All distances are
    $\ge 3$, so the ring is separated. For $60^\circ$, $(2,0)$ and $(0,2)$ are at distance 2 and
    share the particle $(1,1)$, so not separated. **Matches.**
  - **Radius-3 ring, $60^\circ$.** For the corner $(3,0)$ and $(0,3)$ the distance is 3. For the
    side node $(2,1)$ and $(-1,3)$ the distance is 3. In general the $60^\circ$ image of a node of
    the radius-$r$ ring is at distance $r$. So the ring is separated, and 6 leaders are forced.
    **Matches.**

  The script confirms all of this, and radius 4 as well (`checks.py`).
- **E6 (wording; Theorem 2, Section 0 and Examples).** "At least $m$ particles are leaders at
  infinitely many times" is false for an algorithm that elects nobody. **Fix:** "the number of
  leaders is a multiple of $m$ (so 0 or $\ge m$) at infinitely many times". The same applies to
  "need $\ge 2, \ge 3, \ge 6$ leaders" in the Examples.
- **Locks caveat (Section 6).** Under a sequential schedule no two lock requests contend. In the
  canonical framework a lock can fail only through contention, so locks always succeed and the
  algorithm behaves as under the strong scheduler. Theorem 2 therefore applies; I am fairly
  confident of this. The open "check that locks cannot refuse an activation" can be closed with
  this sentence.
- **Novelty claim.** "Not stated in the amoebot literature in this form; standard technique" is
  fair. Dufoulon et al. explicitly hedge the strong case.

## 4. Lemma 3

- **The centre is empty.** An edge midpoint or a triangle centre has its two or three nodes in one
  orbit, pairwise adjacent. So they are empty, or else the symmetry is not separated (a particle
  $p$ lies in $N[p] \cap N[\tau p]$). **Correct.**
- **The closed curve.** $\gamma$ avoids $c$. The closed curve $\Gamma$ meets no empty node and no
  edge between empty nodes, since lattice edges meet only at nodes. The segment $cu$ lies inside
  an empty edge or triangle. **Correct.**
- **E5 (minor).** The winding number is $1 + mt$ only if $\tau$ is the rotation by $2\pi/m$. For
  example, $\tau$ could be the rotation by $240^\circ$, where the winding number is $2 + 3t$.
  **Fix:** "without loss of generality $\tau$ generates $\langle\tau\rangle$ with angle $2\pi/m$;
  separation is a property of the group". In general the number is $a + mt$ with
  $\gcd(a, m) = 1$, which is still non-zero.
- **A remark the report could add.** The proof uses separation only to make the central
  node, edge or triangle empty. So every free symmetry whose central cell is fully empty forces a
  hole. Hence, in a hole-free configuration, a free symmetry has its central edge or triangle fully
  occupied.

## 5. Enumeration

`reenum.py` is independent of the author's script. It uses:
- a different canonical form;
- the symmetry centre computed exactly from the centroid with fractions;
- holes counted as components of empty nodes in a padded window;
- the common-neighbour separation test.

The results are identical to `separated.py`:

| n | fixed polyhexes | hole-free, free sym. | hole-free, occupied centre | holed, separated | holed, symmetric not separated | holed, occupied centre |
|---|---|---|---|---|---|---|
| 6 | 814 | 57 | 0 | 1 (the 6-ring) | 0 | 0 |
| 7 | 3652 | 0 | 58 | 0 | 0 | 0 |
| 8 | 16689 | 228 | 0 | 9 | 0 | 0 |
| 9 | 77359 | 22 | 237 | 2 | 4 | 0 |
| 10 | 362671 | 1047 | 28 | 57 | 3 | 0 |

- 362,671 is the known number of fixed hexagonal polyominoes with 10 cells (OEIS A001207).
- The author's definitions are checked:
  - **connectivity:** growth by lattice neighbours;
  - **hole test:** a flood fill in a padded parallelogram, whose one-node frame is connected
    because axial unit steps are lattice edges;
  - **separation:** over all powers $\tau^i$.

  All are correct.
- **The residue at $n = 9$.** It includes the triangular 9-ring around an empty node (verified:
  1 hole, 3-fold, not separated). It also includes three similar 3-fold configurations.
- **New observation.** The two *separated* holed configurations at $n = 9$ are 3-fold, around a
  hole of three nodes forming a triangle. So, under the strong scheduler, 3 leaders are already
  forced at $n = 9$, smaller than the radius-2 ring ($n = 12$) of the report. This is optional to
  add.
- **"No holed configuration with $n \le 10$ has an occupied-centre symmetry."** Confirmed. The
  smallest is probably $n = 11$, two 6-rings sharing their common node, with a $180^\circ$
  symmetry about it (checked: 2 holes, the centre is occupied).
- **E7 (consistency).** Section 0(b) says "symmetric configurations whose centre is a particle"
  without the words "with holes". Section 7 item 2 has them. Hole-free configurations with an
  occupied centre exist at every $n \equiv 1 \pmod m$ (237 at $n = 9$). **Fix:** add "with holes"
  to Section 0(b), or discuss the hole-free case (Di Luna et al.'s synchronous algorithm elects one
  leader when the centre is a node).

## 6. Two and three particles under the strong scheduler

The rule: on activation, if no particle in my closed neighbourhood is a leader, become leader;
otherwise become non-leader and terminate.
- On two adjacent particles, or on a triangle, the first activated particle becomes leader.
- Every later particle sees it, because each is adjacent to all others, and becomes non-leader.

So there is exactly one leader and every other particle knows it, with explicit termination.
**Correct.** This shows that Theorem 1's examples need concurrency, as the report says.

## 7. Summary of required changes

- **E1:** re-source the scheduler reading (Emek et al., Dufoulon et al., Daymude et al.). Note
  that Briones et al. say "weak sequential".
- **E2:** add the serialisation of the writes by orbit blocks.
- **E3:** add the lockstep phases for activations that interleave reads and writes.
- **E4:** Briones et al. 2023 is 2D/3D and contractible.
- **E5:** in Lemma 3, take the generator with angle $2\pi/m$, or write $a + mt$.
- **E6:** "0 or at least $m$ leaders", not "at least $m$".
- **E7:** Section 0(b) needs "with holes".
- **Optional:** the 3-fold separated example at $n = 9$; closing the locks caveat.

None changes the answer or the confidence.
