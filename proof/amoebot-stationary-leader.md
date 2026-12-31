# Stationary deterministic leader election with chirality: when is a unique leader impossible?

Survey: `problems/leader-election-amoebots.json`, variant `stationary-chirality`
("Stationary, chirality, weak scheduler"; status `draft`). Triage: `verify/survey/OPEN-TRIAGE.md`, item [132].

> Open question (verbatim): "Is a unique leader ever impossible for stationary particles with
> chirality? Dufoulon et al. say this was shown in [Bazzi2019Stationary], at least for a weak
> scheduler [Dufoulon2021Efficient]; the theorem was not read."

**Corrections applied** (from the referee report `proof/amoebot-stationary-leader-review.md`, verdict:
accept with minor corrections; referee scripts in `search/amoebot-stationary-leader/review/`):
- E1: the reading of the weak scheduler as allowing overlapping activations is now sourced to Emek
  et al. (ICALP 2019), Dufoulon et al. and Daymude et al. Briones et al. 2023 call it "weak
  *sequential*".
- E2: Theorem 1's writes are serialised by orbit blocks.
- E3: activations that interleave reads and writes are run in lockstep phases.
- E4: Briones et al. 2023 covers contractible 2D and 3D systems.
- E5: Lemma 3's winding number is $a+mt$ with $\gcd(a,m)=1$.
- E6: "a multiple of $m$ (so 0 or at least $m$) leaders", not "at least $m$".
- E7: §0(b) now says "with holes".
- Additions:
  - two separated 3-fold configurations at $n=9$ (three leaders forced);
  - the probable smallest occupied-centre configuration with holes ($n=11$);
  - the locks caveat is closed.

## 0. Status

**Answered: yes, a unique leader is sometimes impossible. This holds in the survey's model (weak
scheduler) and also under the strong sequential scheduler.**

* **Weak scheduler (the survey's model).** The answer follows from Bazzi and Briones (SSS 2019),
  as their abstract states it and as Dufoulon–Kutten–Moses, Briones et al. and Chalopin–Das–Kokkou
  report it. I could not read their full text. Theorem 1 below is a self-contained proof that
  covers every configuration with a non-trivial rotational symmetry that fixes no particle. Such
  configurations include ones without holes (two adjacent particles; a triangle of three) and
  6-fold symmetric ones with a hole at the centre, which explains the "six leaders". Confidence:
  high (about 95%). The only doubt is whether Bazzi–Briones's weak scheduler really lets
  activations overlap. Emek et al. (ICALP 2019) say it may "schedule such particles
  simultaneously"; Dufoulon et al. call its activations "non-atomic"; Daymude et al. call it an
  "asynchronous adversary". Briones et al. 2023 call it "weak sequential". Theorem 1 holds even
  under that reading, since its schedule can be run one atomic action at a time (E2).
* **Strong (atomic, sequential, fair) scheduler.** Theorem 2 is, as far as I can find, new in this
  form, though it uses a standard technique. If a configuration has a rotational symmetry $\tau$
  whose orbits are *separated* (no particle lies in the closed neighbourhoods of two particles of
  the same orbit), then no deterministic stationary algorithm elects a unique leader, even with
  unbounded memory and full knowledge of the configuration. The number of leaders is then a multiple
  of the symmetry's order $m$ (so 0 or at least $m$) at infinitely many times.
  * Example: the 6-particle ring around an empty node (at least 2 leaders).
  * Two 9-particle 3-fold configurations, each around a 3-node triangular hole: at least 3 leaders.
  * The hexagonal ring of radius $3$ (18 particles): at least 6 leaders are forced, so the "up to six" of Bazzi–Briones is tight even under the strong scheduler.
  Lemma 3 shows that separated configurations always have a hole. This agrees with the
  unique-leader algorithms for hole-free configurations [Gastineau2019Leader; Briones2023Asynchronous].
  Confidence: high.
* **Not settled:**
  * (a) Under the strong scheduler: configurations with holes that are symmetric but not
    separated. The smallest are four configurations with 9 particles, among them the triangular
    ring around an empty node.
  * (b) Under the weak scheduler: symmetric configurations with holes whose centre is a particle.
    The smallest is probably at $n=11$. Hole-free ones are covered by the unique-leader algorithms
    for hole-free shapes.
  * (c) The converse, "not symmetric implies that a unique leader can be elected", in the weak
    model. Bazzi–Briones's abstract claims it; I have not checked it.

## 1. Model

From the survey's variant, Dufoulon et al. Table 1 and Briones et al. 2023 Table 1:

* **Space.** A connected configuration $P$ of $n$ contracted particles on the triangular lattice.
  Holes are allowed. The particles never move (*stationary*).
* **Particles.** Anonymous and deterministic, with constant memory. All start in the same state.
  A particle reads its own memory and its neighbours' memory. It writes its own memory and (in the
  amoebot model) its neighbours' memory. It knows which of its six adjacent nodes are occupied.
* **Orientation.** *Common chirality*: every particle numbers its ports $0,\dots,5$ clockwise.
  There is no common direction: each particle's port 0 points in an arbitrary direction, which the
  adversary chooses.
* **Scheduler.**
  * *Strong*: activations are atomic and sequential (one particle at a time, read–compute–write in
    one step), and fair (every particle is activated infinitely often).
  * *Weak*, as used by Bazzi–Briones. Briones et al. 2023 call it "weak sequential": "reading,
    writing, and moving are each individually atomic but may not necessarily be combined into a
    single atomic action". The other descriptions:
    * Emek et al. (ICALP 2019): a scheduler "allowed to schedule such particles simultaneously";
    * Dufoulon et al.: one "where activations are non-atomic";
    * the canonical-model paper [Daymude2023Canonical]: an *asynchronous* adversary.

    It has
    **no lock primitive**. The canonical model's concurrency-control framework *with locks* is a
    different model, in which locks break symmetry; see Caveats.
* **Leader election.** In the survey's statement, exactly one particle ends as leader and all
  others know they are not. The impossibility results below use the weakest form: *eventually,
  from some time on, exactly one particle is in a leader state forever*. They therefore also cover
  explicit termination and irrevocable decisions. The variant's statement "up to six leaders may be
  elected" refers to the relaxed output of Bazzi–Briones: $k\in\{1,2,3,6\}$ leaders in symmetric
  positions on the outer boundary.

**Symmetry.** A *rotation symmetry* of $P$ is a rotation $\tau$ of the plane by $60j^\circ$
($1\le j\le5$) about a point $c$ such that $\tau$ maps the lattice to itself and $\tau(P)=P$. The
point $c$ is a node (any $j$), the centre of a triangle ($j=2,4$), or the midpoint of an edge
($j=3$). Let $m\in\{2,3,6\}$ be the order of $\tau$.
* $\tau$ is **free** if no particle is fixed, that is, $c$ is not an occupied node. Then
  $\langle\tau\rangle$ acts freely on $P$, and every orbit has $m$ particles.
* $\tau$ is **separated** if for every particle $p$ and $0<i<m$, no particle lies in
  $N[p]\cap N[\tau^i p]$. Here $N[\cdot]$ is the closed lattice neighbourhood.

## 2. Literature

| Paper | Model | Result | Answers / implies the question? |
|---|---|---|---|
| Bazzi & Briones, SSS 2019, LNCS 11914, 22–37 (BA at SSS 2018, pp. 381–386) [Bazzi2019Stationary] | stationary, deterministic, constant memory, chirality, holes allowed, weak (asynchronous) scheduler | Abstract (ASU Pure record; paraphrased): the protocol fails to elect a unique leader only if the system is $k$-symmetric; it then outputs $k$ candidates, and the symmetry prevents fewer than $k$. $O(n^2)$ rounds, $k\in\{1,2,3,6\}$ | **Yes, in the survey's model**, as far as the abstract and secondary sources show. Full text not read |
| Dufoulon, Kutten, Moses, PODC 2021 [Dufoulon2021Efficient] | moving, chirality, strong scheduler | "without particle movement, it seems that no algorithm can guarantee the choice of a unique leader (this was shown in [3], at least for the case of a weak scheduler)"; and "it may be the case that it is impossible ... even under a strong scheduler [3]". Their stationary boundary-detection phase also ends with up to 6 leaders | Reports the answer for the weak scheduler; leaves the strong case hedged. Theorem 2 removes the hedge |
| Briones, Chhabra, Daymude, Richa, ICDCN 2023 [Briones2023Asynchronous] | stationary, no orientation, **contractible (no holes) systems in 2D and 3D** (face-centred cubic lattice), strong sequential; asynchronous with locks via [Daymude2023Canonical] | unique leader; Table 1 lists Bazzi–Briones as weak sequential, $k\le6$ for $k$-symmetric systems | Consistent: no holes means no separated symmetry (Lemma 3). Locks break symmetry |
| Gastineau et al., ALGOSENSORS 2018 [Gastineau2019Leader] | stationary, chirality, no holes, strong | unique leader, $O(n)$ | Consistent with Lemma 3 |
| Di Luna et al., Distrib. Comput. 2020 [DiLuna2020Shape] | no holes, synchronous (subsets activated), no chirality | elects $k\le3$ leaders; *unbreakably $k$-symmetric* (centre not a node) shapes cannot break symmetry | The analogue of Theorem 1 for hole-free shapes. With holes the centre can be an *empty* node, which adds $k=6$ |
| Emek, Kutten, Lavi, Moses, ICALP 2019 [Emek2019Deterministic] | moving, no chirality, strong | unique leader; "when a scheduler is allowed to schedule such particles simultaneously [2,15], it becomes impossible to elect deterministically a unique leader in some cases" | Supports the weak-scheduler answer |
| Chalopin, Das, Kokkou, SIROCCO 2024 / TCS 2026 [Chalopin2026Stationary] | stationary, common direction, no chirality | unique leader, implicit termination; explicit termination impossible. On chirality: "explicit termination is always possible but the number of elected leaders depends on the symmetry"; the 3-particle triangle example | Restates the Bazzi–Briones answer; does not prove the chirality impossibility |
| Chalopin, Das, Kokkou, DISC 2024 / Distrib. Comput. 2025; Holes 2025 [Chalopin2025SelfStab; Chalopin2026Holes] | self-stabilising; with movement | tables list Bazzi–Briones (6 leaders) and Dufoulon's stationary phase (6 leaders) | Do not address the question |
| Daymude, Richa, Scheideler, Distrib. Comput. 2023 [Daymude2023Canonical] | canonical amoebot | says Bazzi–Briones assume an asynchronous adversary and common chirality | Fixes the scheduler reading |
| Angluin 1980; Yamashita–Kameda; symmetry arguments for central-daemon rings | anonymous networks | symmetric executions with non-interfering processes | The technique used in Theorems 1–2 |

Forward citations of Bazzi–Briones (Semantic Scholar, 17 papers up to 2026) were checked by title.
The only leader-election papers are those in the table, plus the reconfigurable-circuit papers
(Feldmann et al.; a different model). None proves a strong-scheduler impossibility with chirality.

**Verdict.** In the survey's model (weak scheduler, chirality, holes allowed) the question is
answered by [Bazzi2019Stationary]: yes, impossible exactly for "k-symmetric" systems, by their
abstract. Theorem 1 independently proves the impossibility half for every free rotation symmetry.
Confidence 95%. The strong-scheduler extension (Theorem 2) is not stated in the literature I found.

**Not accessed:** the full texts of Bazzi–Briones 2019 and of the 2018 brief announcement (Springer
paywall; no arXiv version, no thesis found). So I could not check (i) their exact definition of
"$k$-symmetric": it may concern only the outer boundary's label sequence (cf. Theorem 36 of [3] as
quoted by Dufoulon et al.); (ii) their treatment of an occupied centre; (iii) their proof of the
converse.

## 3. Method

The adversary chooses the port offsets and the activation order so that the global state stays
invariant under a rotation $\tau$. The set of leaders is then a union of $\langle\tau\rangle$-orbits,
each of size $m\ge2$. A small Python enumeration (Section 5) classifies the symmetries of all
connected configurations with $n\le10$, to find the smallest separated and the smallest
non-separated examples.

## 4. Results

**Setup common to both theorems.** Let $\tau$ be a free rotation symmetry of $P$ of order $m$. The
adversary labels ports *equivariantly*: port $i$ of $\tau p$ points in the direction obtained by
rotating the direction of port $i$ of $p$ by $\tau$. This is well defined because
$\langle\tau\rangle$ acts freely: fix the offsets on one representative per orbit and transport
them. It is allowed because $\tau$ is a rotation and so preserves clockwise order (chirality).
Call a state assignment $s:P\to Q$ *invariant* if $s(\tau p)=s(p)$ for all $p$. If $s$ is
invariant, then the view of $\tau p$ equals the view of $p$: this covers its own state, the
occupancy of each port, and the state behind each port, since $\tau(P)=P$. The initial assignment
(all particles in $q_0$) is invariant.

**Theorem 1 (weak scheduler, no locks).** If $P$ has a free rotation symmetry $\tau$ of order $m$,
then no deterministic stationary algorithm elects a unique leader on $P$ under the weak scheduler,
whatever the memory size and knowledge. Moreover, at infinitely many times the set of leaders is
a union of orbits of size $m$, so its size is a multiple of $m$ (0 or at least $m$).

*Proof.* The adversary runs *steps*. In a step, every particle performs all its atomic reads; then
every particle performs its atomic writes. The writes into each particle $r$ (from $r$ itself and
from its neighbours) are applied in an order $\prec_r$ with $\prec_{\tau r}=\tau(\prec_r)$. Such
orders exist: choose $\prec_r$ arbitrarily for one representative $r$ of each orbit and transport
it. This is consistent because $\tau^i r=r$ only for $i\equiv0 \pmod m$. Each step activates every
particle once, so the schedule is fair. Suppose the state is invariant at the start of a step.
Then all views are equivariant, and the writes issued by $\tau p$ are the $\tau$-images of those
issued by $p$ (same values, targets $\tau r$). Applied in the transported order, they leave
$\tau r$ in the same state as $r$. So the state is invariant after every step. If from time $T$ on
exactly one particle were a leader, then at the end of the next step the leader set would be a
non-empty union of orbits of size $m\ge2$. Contradiction.

*Serialisation (E2).* If the scheduler executes atomic actions one at a time, list the writes of
the step in orbit blocks: a write action $w$, then $\tau w,\dots,\tau^{m-1}w$, with the blocks in
any order. Restricted to the target $\tau r$, this order is the $\tau$-image of its restriction to
$r$, which is exactly the transported order used above. The reads can be listed in any order, since
they all precede the writes.

*Interleaved activations (E3).* An activation may be a longer sequence of atomic actions (read,
write, read, …). The adversary then runs the particles in lockstep phases: in phase $k$, every
particle still in its activation performs its $k$-th atomic action. The phase's reads come first,
then its writes, serialised as in E2. Particles of one orbit have identical action sequences, so
invariance is kept phase by phase. $\square$

*Per-port flags.* In variants where a particle reads the flag of the neighbour's port that faces
it, equivariant labelling also keeps the relation "which port of the neighbour faces me", because
$\tau$ is an isometry of the lattice. The argument covers these variants too.

**Theorem 2 (strong sequential fair scheduler).** If $P$ has a separated rotation symmetry $\tau$
of order $m$, then no deterministic stationary algorithm elects a unique leader on $P$, even under
the strong scheduler, with unbounded memory, and with knowledge of $n$ and of $P$. At infinitely
many times the number of leaders is a multiple of $m$ (0 or at least $m$).

*Proof.* A separated $\tau$ is free: if $\tau p=p$, then $p\in N[p]\cap N[\tau p]$. The adversary
fixes orbit representatives $p_1,\dots,p_t$ and repeats *sweeps*. Sweep step $\ell$ activates
$p_\ell,\tau p_\ell,\dots,\tau^{m-1}p_\ell$ consecutively, each atomically. Every particle is
activated once per sweep, so the schedule is fair. An atomic activation of $q$ reads only particles
in $N[q]$ and writes only particles in $N[q]$. By separation, the sets $N[\tau^i p_\ell]\cap P$
($0\le i<m$) are pairwise disjoint. So the activation of $\tau^i p_\ell$ reads exactly what was
there at the start of the block. By invariance and equivariance, that is the view of $p_\ell$. It
therefore writes the $\tau^i$-image of what $p_\ell$ writes, into pairwise disjoint particles. The
state is invariant again after the block. As in Theorem 1, the leader set at block ends is a union
of orbits of size $m$. $\square$

**Lemma 3.** If a connected $P$ has a separated rotation symmetry with centre $c$, then $c$ lies in
a hole of $P$. Hence hole-free configurations have no separated symmetry.

*Proof.* $c$ is not a particle (separated implies free). If $c$ is an edge midpoint or a triangle
centre, the nodes of that edge or triangle form one orbit. They are pairwise adjacent, so either all
are empty or the symmetry is not separated. So some empty node $u$ is in $\{c\}$ or adjacent to $c$
inside that edge or triangle. Take a lattice path $\gamma$ through particles from a particle $p$ to
$\tau p$. The closed curve $\Gamma=\gamma\cup\tau\gamma\cup\dots\cup\tau^{m-1}\gamma$ winds
about $c$ a number of times equal to $a+mt$. Here $\tau$ rotates by $2\pi a/m$ with
$\gcd(a,m)=1$, and the angle swept by $\gamma$ is $2\pi a/m+2\pi t$. Since $\gcd(a,m)=1$ and
$m\ge2$, this number is non-zero. Separation is a property of the group $\langle\tau\rangle$, so one
may also take $a=1$. Lattice edges meet only at nodes, so no path of empty nodes starting at $u$ can cross
$\Gamma$. The segment $cu$ does not meet $\Gamma$ either. Hence the empty component of $u$ is
bounded: it is a hole. $\square$

*Remark.* The proof uses separation only to make the central node, edge or triangle empty. Hence
every free symmetry whose central cell is fully empty forces a hole. In a hole-free configuration,
a free symmetry has its central edge or triangle fully occupied.

**Examples.**
* *Weak scheduler (Theorem 1).* Two adjacent particles ($m=2$). The triangle of three particles
  ($m=3$, Chalopin et al.'s example). The 6-ring around an empty node ($m=6$). The hexagonal ring
  of radius $r$ ($m=6$). On these configurations, at infinitely many times the number of leaders
  is a multiple of 2, 3, 6 and 6 respectively (so 0 or at least that many). This
  matches $k\in\{1,2,3,6\}$ of Bazzi–Briones: 6-fold symmetry needs its centre on a node, and only
  with holes can that node be empty. For hole-free shapes this is Di Luna et al.'s "unbreakable
  $k$-symmetry", $k\in\{2,3\}$.
* *Strong scheduler (Theorem 2).*
  (Counts below are the number of leaders, 0 or a positive multiple of $m$, at infinitely many
  times.)
  * The 6-ring around an empty node, $n=6$: its $180^\circ$ symmetry is separated, so 0 or at
    least 2 leaders. This is the smallest separated configuration.
  * The two separated configurations at $n=9$: both 3-fold, around a hole of three nodes forming
    a triangle. So 0 or at least 3 leaders. This is the referee's finding, and the smallest case
    that forces three.
  * The hexagonal ring of radius 2 ($n=12$): the $120^\circ$ symmetry is separated, so 0 or at
    least 3 leaders.
  * The hexagonal ring of radius 3 ($n=18$): the $60^\circ$ symmetry is separated, so 0 or at
    least 6 leaders.

  So six leaders can be forced under the strong scheduler too. By contrast, the 2- and 3-particle
  examples admit a unique leader under the strong scheduler with the rule "if no particle in my
  closed neighbourhood is a leader, become leader". Hence the scheduler matters.

**Answer to the survey's question.** Yes. Under the weak scheduler, a unique leader is impossible
for every configuration with a fixed-point-free rotational symmetry (Theorem 1; [Bazzi2019Stationary]).
Under the strong scheduler, it is still impossible for configurations with a separated symmetry,
and these all have holes (Theorem 2, Lemma 3).

## 5. Computer checks

`search/amoebot-stationary-leader/separated.py` enumerates all fixed polyhexes (connected node sets)
with $n\le10$: 362,671 at $n=10$, in under a minute on one core. For each, it lists the rotation
symmetries and tests freeness, separation and holes.

* No hole-free configuration has a separated symmetry, in agreement with Lemma 3.
* The first separated configuration is the 6-ring ($n=6$).
* Holed configurations that are symmetric but not separated (the strong-scheduler residue):
  * none for $n\le8$;
  * 4 at $n=9$, including the triangular ring of 9 particles around an empty node;
  * 3 at $n=10$.
* The two separated configurations at $n=9$ are 3-fold, around a hole of three nodes forming a
  triangle.
* No holed configuration with $n\le10$ has a symmetry whose centre is an occupied node. The
  smallest is probably $n=11$: two 6-rings sharing one node, with a $180^\circ$ symmetry about that
  node (2 holes, occupied centre).
* All counts are reproduced exactly by the referee's independent enumeration
  (`search/amoebot-stationary-leader/review/reenum.py`). The count 362,671 at $n=10$ matches OEIS
  A001207.
* Hexagonal rings: radius 1 is separated only for $m=2$; radius 2 for $m\in\{2,3\}$; radius $\ge3$
  for all $m$.

## 6. Caveats

* Bazzi–Briones's full text was not read. The statement "impossible exactly for $k$-symmetric
  systems" is taken from their abstract and from three secondary sources. Their notion of symmetry
  may be that of the outer boundary's label sequence. In that case their "only if" would need
  holes to be symmetric too; I could not check this.
* Theorem 1 assumes that the weak scheduler may run all reads of a round before all writes, with
  no lock primitive. With the canonical model's locks (as in [Briones2023Asynchronous] + [8]), the
  lock grants break symmetry and Theorem 1 does not apply. Theorem 2 does apply there. The
  sequential schedule of its proof is a valid asynchronous schedule, and under it no two lock
  requests ever compete. In the canonical framework a lock fails only through contention, so every
  lock succeeds and the algorithm behaves as under the strong scheduler. (The referee is fairly
  confident of this.)
* The proofs use only equivariance. They hold for any deterministic rule and memory size, and for
  implicit as well as explicit termination. They do not cover randomised algorithms.

## 7. What remains open

1. **Strong scheduler, holes, symmetric but not separated.** Can a unique leader be elected? The
   smallest cases are four configurations with 9 particles, among them the triangular ring around an
   empty node. Conjecture: under the
   strong sequential fair scheduler with chirality, a unique leader can be elected iff $P$ has no
   separated rotation symmetry. The "if" direction needs an algorithm that brings the $k$ symmetric
   candidates of Bazzi–Briones / Dufoulon to an interfering orbit near the centre, where atomicity
   breaks the tie.
2. **Weak scheduler, occupied centre.** For a symmetric configuration with holes whose centre is a
   particle, can that particle be elected? Symmetry does not forbid it. None exists for $n\le10$.
   The smallest is probably the $n=11$ configuration of two 6-rings sharing a node.
3. **The converse in the weak model.** "Not symmetric implies a unique leader can be elected" is as
   claimed by Bazzi–Briones; it is unverified here.
