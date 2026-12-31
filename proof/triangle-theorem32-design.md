# Theorem 3.2 of Chuangpishit et al.: design of the remaining proof

Two unit-speed robots start at the centroid of the unit equilateral triangle, communicate face to
face, and must both leave through an unknown exit on the boundary. Theorem 3.2 of Chuangpishit,
Mehrabi, Narayanan and Opatrny says that this takes time at least `1 + 2/√3`. This report gives the
complete paper proof of everything that separates the repository from that theorem, and the Lean
interface for porting it. No Lean file was changed.

## 0. Verdict

**The design is complete for the whole theorem, with the bound `1 + 2/√3` unchanged.** Every case
of Theorem 3.2 has a full proof below against the `VertexRuns` interface. Lemma 3.3 is already in
Lean (`lemma33_lower`); this report supplies Lemmas 3.2, 3.4, 3.5, 3.6, the fifth-discovery
argument, Cases 1 and 2, all assignments of Case 3, and the symmetries.

What had to be repaired in the source:

| Part of the paper | Defect | Repair here |
|---|---|---|
| Lemma 3.2 | Uses "the closest unvisited point", which need not exist. | One fixed boundary point, `P = B + (A−B)/3`, is unvisited at its deadline (§4.7). No infimum, no limit. |
| Lemma 3.4 | The numerical claim for `P` at distance `0.3` from `B` is false: `O→P→B→F→E` has length `1.6512 < 1/2 + 4y = 1.6547`. The proof also needs whole segments to be visited by `R2`. | Two fixed points, at one third of `BA` and of `CA` (§4.8). The hypothesis "`R2` visits `D`" is not used. |
| Lemma 3.5 | The step "`t_D ≥ 1.13155`" does not follow from "`∣BQ∣ > 0.236`"; with the paper's own constants `R1` can visit `R` and still reach `E` before `1/2 + 4y` (§4.10, Remark 2). The step "`R2` visits `F` before `C`, as in Lemma 3.2" is not justified. | Three fixed points with corrected constants `23/100`, `3/40`, `3/100` (§4.10). The order of `F` and `C` is not needed. |
| Lemma 3.6 | "Analogous" to Lemma 3.4, but the analogy exchanges the robots and moves the fifth discovery to the other robot. | Lemma 3.4 is proved in a form that does not use the fifth discovery (§4.8), and Lemma 3.6 is its mirror image (§4.9). |
| Cases 1 and 2 | "The robots behave identically until …" is asserted, not proved. | One lemma on a vertex found late (§4.2), proved with the cone lemma, covers both cases. |

No lemma of the paper is false as a statement. I found no case in which the argument fails, so
there is no weakened bound to report.

**Verified in detail:** all proofs in §4 (every case, every order of visits, ties); all coordinate
identities and constants, by exact rational arithmetic (§6); the types of the proposed Lean
statements, by `#check` against the two existing files (§6).
**Only sketched:** the Lean proofs themselves (none is written); the two routine facts that the
reflections preserve the boundary of the triangle (§5.3, a proof plan is given).

Confidence: high in the mathematics (about 90%). It is not machine-verified. The tightest
inequalities have margins of `0.003` to `0.013`, and all of them are checked exactly.

## 1. The model, the statement, the notation

**Model.** Two deterministic robots of speed at most 1 start at the centroid `O` of a unit
equilateral triangle. The exit is one unknown point of the boundary. A robot learns where the exit
is by visiting it or by meeting, face to face, a robot that knows it. The evacuation time is the
time by which both robots have reached the exit, in the worst case over the exit.

**Formal statement.** The premise of the existing `triangle_two_row_of_boundary_lower`:

```
∀ {k} (V : VertexRuns {p : E // TriangleExit p} k), k = 2 →
  V.v = (fun p => p.val) → V.c = triangleCentroid → 1 + 2 / Real.sqrt 3 ≤ V.T
```

`V` is a family of runs, one for every exit `p` on the boundary. Its fields are: `V.run p i t`
(the position of robot `i` at time `t` when the exit is `p`), unit speed (`speed`), the common
start (`start`), face-to-face causality between any two runs (`causal`), and every robot reaching
the exit by the common deadline `V.T` (`reach`). `V.F p` is the first time a robot is at `p` **in
the run of `p`**. Nothing says that a robot stays inside the triangle, and nothing is assumed
about a robot after it has seen the exit; the proofs below do not need either.

**Coordinates and constants** (as in `proof/triangle-lemma33-repair.md` and the Lean file):

```
B = (0,0)   C = (1,0)   A = (1/2, √3/2)   O = (1/2, y)
D = (1/4, √3/4)   E = (3/4, √3/4)   F = (1/2, 0)
y = √3/6   h = 3y   L = 1 + 4y = 1 + 2/√3   U = 1/2 + 4y
```

`D`, `E`, `F` are the midpoints of `AB`, `AC`, `BC`. The six points `A … F` are the *marked
points*. In Lean they are `l33A … l33F`, and as boundary indices `a33 … f33`. Three
parametrisations of the sides are used, all existing:

```
base33 x = (x, 0)            side33 u = u·A            ce33 z = (1−z)·C + z·A
```

`|PQ|` is the Euclidean distance. (Inside tables the bars are typeset with the character `∣`,
so that they are not read as column separators.) Throughout, `T = V.T`, and `t_P = V.F p` for a marked point.
The robots are `R1` (index `0`) and `R2` (index `1`).

**Decimal values, for orientation only** (no proof uses a decimal): `y ≈ 0.2887`,
`2y ≈ 0.5774`, `h ≈ 0.8660`, `4y ≈ 1.1547`, `1 + y ≈ 1.2887`, `1 + 2y ≈ 1.5774`, `U ≈ 1.6547`,
`L ≈ 2.1547`.

## 2. Literature

This is a port of a published theorem, so the question is only whether the published proof has
been corrected or superseded.

| Source | Model and result | Relation to this report |
|---|---|---|
| Chuangpishit, Mehrabi, Narayanan, Opatrny, arXiv:1812.10162 (local `Chuangpishit2020Triangles.pdf`), Theorem 3.2, Lemmas 3.1–3.6 | Two face-to-face robots, centroid start, exit anywhere on the boundary: time at least `1 + 2/√3`. | The target. Read in full with `pdftotext`. The defects are listed in §0 and §4.12. |
| Same authors, OPODIS 2017 (LIPIcs 95, 11:1–11:16) | Same bound, shorter proofs. | Earlier version. No extra detail for the steps repaired here. |
| Same authors, Computational Geometry 89 (2020), 101624 | Journal version. | Same theorem with consecutive numbering. Not accessible in full; the arXiv text is the extended version. |
| Bagheri, Narayanan, Opatrny, arXiv:1908.07315 | Communication range `r`: bound `1 + 2/√3 − r`. | Follow-up that reuses the same case analysis. It does not repair the steps listed in §0. |
| `proof/triangle-lemma33-repair.md` (this project) | Repair of Lemma 3.3. | Used as is. Its fixed-witness method for the order `C, F, E` is the method of this whole report. |

**Verdict.** I found no erratum, corrigendum or later correction of this proof (web search for the
title with "erratum", "corrigendum", "correction", and for later papers on the same bound, on
10 November 2026). Confidence that none exists: moderate. The publisher's page, Google Scholar
and a full forward-citation list were not accessible, so a correction inside a later paper cannot
be excluded. This does not affect the proof below, which is self-contained.

## 3. The method

### 3.1 What changes with respect to the paper

The paper argues about which segments of the boundary each robot "explores". Such statements are
hard to make exact: the set of unvisited points need not be closed, a robot can visit a segment in
any order and with detours, and two robots can share a segment. This report never speaks about
segments. Each lemma is proved with a few **fixed boundary points** ("witnesses"). For a witness
`p` the argument is always the same:

1. `p` has a *deadline* `σ_p = L − |Ap|`. If neither `p` nor `A` has been visited through `σ_p` in
   the reference run, then `T ≥ L` (tool P3 below). So, if `T < L`, some robot visits `p` by
   `σ_p`.
2. One robot cannot do so, because the visit would make it late at a marked point it must reach.
3. So the other robot must, and it cannot reach all its witnesses and marked points in time.

Steps 2 and 3 are finite lists of path-length inequalities between fixed points. This is the
method of §4.2 of the Lemma 3.3 repair.

### 3.2 The tools

All tools are statements about `V`. P1, P3 and P5 exist in Lean; P2 and P4 are new one-step
corollaries of existing lemmas.

**P1 (hop).** If robot `i` is at `P` at time `s` and at `Q` at time `t`, with `0 ≤ s ≤ t`, in the
same run, then `|PQ| ≤ t − s`. If it is at `P` at time `t ≥ 0`, then `|OP| ≤ t`.
*(Existing: `hop33`, `V.gap`, `V.start`.)*

**P2 (two exits).** For any two boundary points `p`, `q`: `min(V.F p, V.F q) + |pq| ≤ T`.
*(Existing: `two_unvisited_lower`.)*

**P3 (forced visit).** Let `p` be a boundary point and `s ≥ 0` with `s + |Ap| ≥ L`. If `T < L`
and no robot is at `A` at any time in `[0, s]` in the run of `A`, then some robot is at `p` at
some time in `[0, s]` in the run of `A`.
*Proof.* Otherwise `two_unvisited_on_reference V a33 p` gives `s + |Ap| ≤ T < L`. ∎

**P4 (visit, then a far exit).** Let `a`, `q` be exits, `i` a robot, `t ≥ 0`, and suppose robot
`i` is at the point `P` at time `t` in the run of `a`. If

```
t < V.F a + |aP|     and     t < V.F q + |qP|,
```

then `t + |Pq| ≤ T`.
*Proof.* By `agree_through_visit_of_cone_gaps` (runs of `a` and of `q`, robot `i`), robot `i`
moves in the same way in both runs on `[0, t]`. So it is at `P` at time `t` in the run of `q`. By
`V.reach` it is at `q` at some time `t' ≤ T` in that run. If `t' ≤ t`, then `V.F q ≤ t'` (minimality
of `V.F q`) and P1 gives `|qP| ≤ t − t' ≤ t − V.F q`, against the second hypothesis. So `t' > t`
and P1 gives `|Pq| ≤ t' − t ≤ T − t`. ∎

This is the Meeting Lemma of the paper in the form in which it is used. It needs no statement
about meetings: the cone lemma already says that a robot can only move differently in two runs
after news of one of the two exits could have reached it. The case `q = a` is allowed (the two
hypotheses then coincide).

**P5 (the last-discovery run).** If `V.F b ≤ V.F a`, then in the run of `a` some robot is at `b`
at time `V.F b`, and no robot is at `b` before.
*(Existing: `earlier_discovery_on_last_run`.)* Such a robot is called a *finder* of `b`. If both
robots are at `b` at that time, either one can be chosen; no proof below depends on the choice.

**P6 (`A` is late).** In the run of `A`, a robot that is at `A` at time `t` has `t ≥ t_A`.
*(Existing: `V.F_spec a33`.)*

**Ties.** All orders of visits are compared with `≤`. Two different points cannot be visited by
the same robot at the same time, and this never has to be said: if `t_P ≤ t_Q` and the robot is at
`P` and at `Q` at these times, P1 gives `t_Q ≥ t_P + |PQ|`, which is what each proof uses.

## 4. The result, with full proofs

**Theorem 3.2.** For every `V : VertexRuns Boundary33 2` with `V.v = (fun p => p.val)` and
`V.c = triangleCentroid`: `L ≤ V.T`.

The proof is by contradiction in each branch: **assume `T < L` throughout §4.**

### 4.1 Geometry of the marked points

All values are exact (§6).

* `|OB| = |OC| = |OA| = 2y` and `|OD| = |OE| = |OF| = y`. So `|OP| ≥ y` for every marked `P`.
* Two different marked points are at distance at least `1/2`:
  vertex to vertex `1`; vertex to the midpoint of one of its sides `1/2`; vertex to the midpoint
  of the opposite side `h`; midpoint to midpoint `1/2`.
* For a vertex `w`, let `Opp(w)` be the three marked points of the opposite side:
  `Opp(A) = {B, F, C}`, `Opp(B) = {A, E, C}`, `Opp(C) = {A, D, B}`. Every point of `Opp(w)` is at
  distance at least `h` from `w`.
* Constants: `3y < 1`, `y > 1/5`, `1/2 > 3y/2`, `4y ≤ 7/6`. In Lean: `1/4 < y < 7/24`
  (`y33_bounds`); §4.10 needs the sharper `0.2886 < y < 0.2887`.

### 4.2 A vertex found late (Cases 1 and 2 of the paper)

Fix an exit `a` (later: the marked point found last).

**Lemma A (one of three is late).** Let `q₁, q₂, q₃` be three different marked points with
`V.F q_k ≤ V.F a`. Then `V.F q_k ≥ y + 1/2` for some `k`.

*Proof.* By P5 each `q_k` has a finder in the run of `a`. There are two robots, so two of the
three points, say `q` and `q'`, have the same finder `i`. Let `V.F q ≤ V.F q'`. Robot `i` is at `q`
at time `V.F q` and at `q'` at time `V.F q'`. By P1, `V.F q ≥ |Oq| ≥ y` and
`V.F q' ≥ V.F q + |qq'| ≥ y + 1/2`. ∎

**Lemma V (late vertex).** Let `w` be a vertex with `w ≠ a`, and suppose `V.F p ≤ V.F a` for all
six marked points `p`. If `1 + y ≤ V.F w < U`, then `L ≤ T`.

*Proof.* By P5 some robot `i` is at `w` at time `V.F w` in the run of `a`. By Lemma A applied to
`Opp(w)` there is `q ∈ Opp(w)` with `V.F q ≥ y + 1/2`. Apply P4 with `P = w`, `t = V.F w`:

* `V.F w < V.F a + |aw|`, because `V.F w ≤ V.F a` and `|aw| ≥ 1/2`;
* `V.F w < V.F q + |qw|`, because `V.F q + |qw| ≥ y + 1/2 + h = U`.

So `T ≥ V.F w + |wq| ≥ 1 + y + h = L`. ∎

Lemma A does not exclude `q_k = a`: P5 holds for `b = a` too. So Lemma V needs no case
distinction on whether `a ∈ Opp(w)`.

### 4.3 The fifth discovery

Among the six marked points choose `a` with `V.F a` maximal, and among the other five choose `e`
with `V.F e` maximal. Ties are broken arbitrarily. So

```
V.F b ≤ V.F e ≤ V.F a      for every marked b other than a.        (1)
```

By P5 every marked point has a finder in the run of `a`, at its own time `V.F b`. From now on
"`R_i` finds `b`" means: `R_i` is a chosen finder of `b`, that is, `V.run a i (V.F b) = b`.

**Lemma B (bounds on the fifth discovery).** `1 + y ≤ V.F e`, and `V.F e < U`.

*Proof.* The five marked points other than `a` have finders among two robots, so one robot `i`
finds three of them, `p₁, p₂, p₃`, named so that `V.F p₁ ≤ V.F p₂ ≤ V.F p₃`. By P1,
`V.F p₃ ≥ |Op₁| + |p₁p₂| + |p₂p₃| ≥ y + 1/2 + 1/2` (this is the existing `three_visits_time` with
`ρ = y`, `δ = 1/2`). By (1), `V.F e ≥ V.F p₃ ≥ 1 + y`.

For the upper bound, P2 for `e` and `a` gives `V.F e + |ea| ≤ T < L`, and `|ea| ≥ 1/2`. So
`V.F e < L − 1/2 = U`. ∎

### 4.4 The case reduction

**Case 1: `e` is a vertex.** Lemma V with `w = e` (Lemma B gives `1 + y ≤ V.F e < U`, and
`e ≠ a`). So `L ≤ T`, a contradiction.

**Case 2: `e` and `a` are midpoints.** The three vertices are different from `a`, so each has a
finder and `V.F w ≤ V.F e < U` by (1). Two vertices `w'`, `w` have the same finder; let
`V.F w' ≤ V.F w`. By P1, `V.F w ≥ |Ow'| + |w'w| = 2y + 1 ≥ 1 + y`. Lemma V for `w` gives `L ≤ T`.

**Case 3: `e` is a midpoint and `a` is a vertex.**

*3a: `a` is the vertex opposite to `e`* (the pairs `(e, a) = (D, C), (E, B), (F, A)`). Then
`|ea| = h`, and P2 gives `T ≥ V.F e + h ≥ 1 + y + h = L`.

*3b: `a` is an end of the side of `e`.* There are six such pairs:

```
(E, A)   (E, C)   (D, A)   (D, B)   (F, B)   (F, C).
```

The six symmetries of the triangle permute them simply transitively. §4.5 makes the symmetries act
on `V`, so it is enough to treat `(e, a) = (E, A)`. Exchanging the two robots (also §4.5), the
finder of `E` is `R1`. This is the *standard position*: with (1) and Lemma B it is exactly the
existing structure `MidpointVertex33 V`,

```
t_B, t_C, t_D, t_F ≤ t_E ≤ t_A,     1 + y ≤ t_E < U,     R1 is at E at time t_E.
```

§4.6 splits the standard position into the five lemmas.

The paper has the same three cases. Its Case 1 first removes `a ∈ Opp(e)` and then names the
robots; its Case 2 has three sub-cases by the second vertex found by `R2`. Lemma V does both
without naming a robot: in Case 2 the paper's sub-cases (i) and (ii) are also instances of Lemma V.

### 4.5 The symmetries act on the whole family of runs

A symmetry must be applied to `V`, not to the six marked points: the lemmas use other boundary
points as exits (the witnesses, and in Lemma 3.3 a whole segment).

**The maps.** Two reflections generate the symmetry group of the triangle:

```
ρ (x, y)  = (1 − x, y)                                  exchanges B↔C and D↔E; fixes A, F
ρ'(x, y)  = (x/2 + (√3/2)·y, (√3/2)·x − y/2)            exchanges A↔C and D↔F; fixes B, E
```

`ρ'` is the reflection in the line `BE`. Both are isometries of the plane, both are involutions,
both fix `O`, and both map the boundary of the triangle onto itself (§5.3 says how to prove the
last fact from the existing lemmas). Let `π` be the identity or the exchange of the two robots.

**The action.** For `σ ∈ {id, ρ, ρ'}` and `π` as above define the family `V' = V^{σ,π}` by

```
V'.run p i t = σ (V.run (σ p) (π i) t),     V'.v p = p,   V'.c = O,   V'.ρ = V.ρ,   V'.T = V.T.
```

In words: to run `V'` with the exit at `p`, run `V` with the exit at `σ p`, look at the picture
through `σ`, and rename the robots. Since `σ` is an involution, the exit of that run, `σ p`, is
seen at `σ(σ p) = p`.

**`V'` is again a family of runs** (a `VertexRuns Boundary33 2` with `V'.v = (fun p => p.val)` and
`V'.c = triangleCentroid`):

* *speed*: `σ` preserves distances.
* *start*: `σ (V.run (σ p) (π i) 0) = σ O = O`.
* *far*: `|O p| = |σO σ(σp)| = |O σp| ≥ V.ρ`.
* *causal*: suppose `V'.run p i s ≠ V'.run q i s`. As `σ` is injective,
  `V.run (σ p) (π i) s ≠ V.run (σ q) (π i) s`. `V.causal (σ p) (σ q)` gives a robot `j` and a time
  `u ≤ s` such that `j` could inform `π i` during `[u, s]` in the run of `σ p` (`FaceToFace`:
  `j = π i`, or the two robots are at the same point at some time of `[u, s]`), and `j` was at its
  exit before `u` in one of the two runs. Take `j' = π j`, so `π j' = j`. Being at the same point,
  and being at the exit, are preserved by `σ`; and `j = π i` gives `j' = i`. So `j'`, `u` witness
  causality for `V'`.
* *reach*: robot `π i` reaches `σ p` by `V.T` in the run of `σ p`; apply `σ`.

**First discoveries.** `V'.F p = V.F (σ p)`. Indeed a robot of `V'` is at `p` at time `t` in the
run of `p` exactly when a robot of `V` is at `σ p` at time `t` in the run of `σ p`; and `V.F` is
the least such time, which determines it (`V.F` is defined by a choice, so this needs the small
uniqueness lemma of §5.2).

**Use.** `V'.T = V.T`, so `L ≤ V'.T` is `L ≤ V.T`. A hypothesis about `V'` at the points
`p, q, …` is the same hypothesis about `V` at `σ p, σ q, …`, with robot `π i` in place of `i`.
For the position of a robot this needs the reference exit to be fixed by `σ`:
`V'.run a i (V'.F p) = p` is `V.run (σ a) (π i) (V.F (σ p)) = σ p`. This is used only with
`σ = ρ` and `a = A` (`ρ A = A`) and with `σ = id`. The reflection `ρ'` is used only on
inequalities between first-discovery times.

**The six pairs of Case 3b.** Write `Flag(V; a, b, c, d, e, f)` for:

```
V.F b, V.F c, V.F d, V.F f ≤ V.F e ≤ V.F a      and      1 + y ≤ V.F e < U.
```

The standard position is `Flag(V; A, B, C, D, E, F)` (with the first two arguments the last and
the fifth discovery). Since `V^σ.F p = V.F (σ p)`:

```
Flag(V^ρ ; a, b, c, d, e, f)  ⟺  Flag(V; ρa, ρb, ρc, ρd, ρe, ρf)
```

and the same for `ρ'`. The six pairs reduce to the standard one as follows (each line is checked
by applying the permutation to the six letters):

| `(e, a)` for `V` | statement about `V` | reduction |
|---|---|---|
| `(E, A)` | `Flag(V; A, B, C, D, E, F)` | standard |
| `(E, C)` | `Flag(V; C, B, A, F, E, D)` | `V^{ρ'}` is standard |
| `(D, A)` | `Flag(V; A, C, B, E, D, F)` | `V^{ρ}` is standard |
| `(D, B)` | `Flag(V; B, C, A, F, D, E)` | `V^{ρ}` is the case `(E, C)` |
| `(F, C)` | `Flag(V; C, A, B, E, F, D)` | `V^{ρ'}` is the case `(D, A)` |
| `(F, B)` | `Flag(V; B, A, C, D, F, E)` | `V^{ρ'}` is the case `(D, B)` |

In each `Flag` the four middle arguments are the four marked points other than `e` and `a`, so
every one of these statements is an instance of (1) and Lemma B.

**The robots.** In the standard position some robot is at `E` at time `t_E` in the run of `A`
(P5). If it is `R2`, replace `V` by `V^{id, swap}`: the `Flag` is unchanged and `R1` is now at `E`.

### 4.6 The standard position: the sixteen assignments

Assume `MidpointVertex33 V`. By P5 (and `t_B, t_C, t_D, t_F ≤ t_E ≤ t_A`) each of `B, C, D, F`
has a finder in the run of `A`. Fix one finder for each. There are `2⁴ = 16` assignments.

**(i) `B` and `C` have the same finder** (8 assignments). Let `w'` be the one found first and `w`
the other. By P1, `t_w ≥ |Ow'| + |w'w| = 2y + 1 ≥ 1 + y`; also `t_A ≥ t_E ≥ 1 + y`. P2 for `w` and
`A` gives `T ≥ 1 + y + |wA| = 2 + y ≥ L`, because `3y < 1`.

**(ii) `R1` finds `C`, `R2` finds `B`** (4 assignments).

* `R1` finds `D` (2 assignments): impossible. `R1` is at `C`, at `D` and then at `E` (at `t_E`,
  the latest of the three times). If `t_C ≤ t_D`: `t_E ≥ |OC| + |CD| + |DE| = 2y + h + 1/2 > U`.
  If `t_D ≤ t_C`: `t_E ≥ |OD| + |DC| + |CE| = y + h + 1/2 = U`. Both contradict `t_E < U`.
* `R2` finds `D` and `F`: **Lemma 3.2** (§4.7).
* `R2` finds `D`, `R1` finds `F`: **Lemma 3.3** (`lemma33_lower`, already in Lean; the hypothesis
  is exactly `Case33 V`).

**(iii) `R1` finds `B`, `R2` finds `C`** (4 assignments).

* `R1` finds `D` and `F`: impossible. `R1` is at three different marked points `B, D, F` and then
  at `E`. Let `X` be the one of the three with the latest time. As in Lemma B, `t_X ≥ 1 + y`. Then
  `t_E ≥ t_X + |XE| ≥ 1 + y + 1/2 > U` (`|BE| = h`, `|DE| = |FE| = 1/2`, and `3y < 1`).
* `R1` finds `F`, `R2` finds `D`: **Lemma 3.4** (§4.8).
* `R1` finds `D`, `R2` finds `F`: **Lemma 3.5** (§4.10).
* `R2` finds `D` and `F`: **Lemma 3.6** (§4.9).

These are all sixteen. The paper's reduction is the same, with one difference: it says "a robot
visits a point", which is ambiguous when both robots are at the point at the time of its first
discovery, or when a robot visits it again later. Here every statement is about a chosen finder,
and every lemma uses only where its robots are at the first-discovery times.

### 4.7 Lemma 3.2

**Lemma 3.2.** Assume `MidpointVertex33 V`, `R2` finds `B`, `D` and `F`, and `R1` finds `C`. Then
`L ≤ T`.

(In Lean: `Hit33 V 1 b33`, `Hit33 V 1 d33`, `Hit33 V 1 f33`, `Hit33 V 0 c33`.)

*Proof.* Assume `T < L`. All positions are in the run of `A`.

**Step 1: `t_B < y + 1/2`.** Otherwise apply P4 with `a = A`, `q = B`, robot `R1`, `P = E`,
`t = t_E`: `t_E < t_A + |AE|` because `t_E ≤ t_A`; and `t_E < U = y + 1/2 + h ≤ t_B + |BE|`. So
`T ≥ t_E + |EB| ≥ 1 + y + h = L`.

**Step 2: `t_B ≤ t_F ≤ t_D`.**
If `t_F ≤ t_B`: `R2` is at `F` and then at `B`, so `t_B ≥ |OF| + |FB| = y + 1/2`, against Step 1.
If `t_D ≤ t_B`: likewise `t_B ≥ |OD| + |DB| = y + 1/2`. So `t_B ≤ t_F` and `t_B ≤ t_D`.
If `t_D ≤ t_F`: `R2` is at `B`, `D`, `F` in this order, so `t_F ≥ 2y + 1/2 + 1/2 ≥ 1 + y`. Also
`t_A ≥ t_E ≥ 1 + y`. P2 for `F` and `A` gives `T ≥ 1 + y + |FA| = 1 + y + h = L`. So `t_F ≤ t_D`.

Consequently `R2` is at `B`, `F`, `D` in this order, and

```
t_B ≥ 2y,      t_F ≥ 2y + 1/2,      t_D ≥ 2y + 1,      t_C ≥ 2y.            (2)
```

**Step 3: the witness.** Let

```
P = side33 (1/3) = (1/6, y),        σ = 4y + 1/3.
```

`P` is on `BD`. Exact distances: `|OP| = |BP| = 1/3`, `|AP| = 2/3`, `|PD| = 1/6`. Because `P` is
on the line `AB`: `|PC| ≥ h`, `|PF| ≥ h/2`, `|PE| ≥ h/2` (the distances of `C`, `F`, `E` to that
line; the exact values are `|PC|² = 7/9`, `|PF|² = 7/36`, `|PE|² = 13/36`). And `σ + |AP| = L`.

`σ < 1 + 2y ≤ t_D ≤ t_E ≤ t_A` (because `2y < 2/3`). So by P6 no robot is at `A` during `[0, σ]`.

**`R2` is not at `P` during `[0, σ]`.** Suppose it is, at time `r ≤ σ`; then `r < t_D`.

| position of `r` | consequence | contradiction with `t_D ≤ t_E < U` |
|---|---|---|
| `r ≤ t_B` | `t_D ≥ ∣OP∣ + ∣PB∣ + ∣BF∣ + ∣FD∣ = 5/3` | `5/3 ≥ U`, since `4y ≤ 7/6` |
| `t_B ≤ r ≤ t_F` | `t_D ≥ 2y + ∣BP∣ + ∣PF∣ + ∣FD∣ ≥ 2y + 1/3 + h/2 + 1/2` | `≥ U`, since `y/2 ≤ 1/3` |
| `t_F ≤ r` | `t_D ≥ (2y + 1/2) + ∣FP∣ + ∣PD∣ ≥ 2y + 1/2 + h/2 + 1/6` | `≥ U`, since `y ≤ 1/3` |

**`R1` is not at `P` during `[0, σ]`.** Suppose it is, at time `r ≤ σ`; then `r < t_E`.

| position of `r` | consequence | contradiction with `t_E < U` |
|---|---|---|
| `r ≤ t_C` | `t_E ≥ ∣OP∣ + ∣PC∣ + ∣CE∣ ≥ 1/3 + h + 1/2` | `≥ U`, since `y ≤ 1/3` |
| `t_C ≤ r` | `t_E ≥ 2y + ∣CP∣ + ∣PE∣ ≥ 2y + h + h/2` | `≥ U`, since `y ≥ 1/5` |

**Conclusion.** Neither `A` nor `P` is visited during `[0, σ]`. By P3, `T ≥ σ + |AP| = L`. ∎

*Remarks.* The paper takes "the closest point to `B` on `BD` not visited by `R2` before `F`".
That point need not exist. A proof with the maximal progress of `R2` on `BD` and a small `ε` is
possible (I checked it), but the fixed point `P` makes it unnecessary: the existing lemmas
`strict_margin_approximate_minimiser` and `lemma32_distance_margin` are **not used**.
The hypothesis that `R1` finds `C` is used only in the last table. The only tight inequality is
`5/3 ≥ U`, with margin `≈ 0.012`; it is the existing bound `y < 7/24`.

### 4.8 Lemma 3.4, in a form that also gives Lemma 3.6

**Lemma 3.4′ (tour `B, F, E`).** Let `V` be as in the Theorem, with positions in the run of `A`.
Assume

* `R1` is at `B` at time `t_B`, at `F` at time `t_F` and at `E` at time `t_E`;
* `R2` is at `C` at time `t_C`;
* `t_B ≤ t_E`, `t_F ≤ t_E`, `t_E ≤ t_A`, and `t_E < U`.

Then `L ≤ T`.

Nothing is assumed about `D`, about `1 + y ≤ t_E`, or about `E` being the fifth discovery.

*Proof.* Assume `T < L`.

**Step 1: `t_B ≤ t_F`.** Otherwise `R1` is at `F`, then `B`, then `E`:
`t_E ≥ |OF| + |FB| + |BE| = y + 1/2 + h = U`. So `R1` is at `B`, `F`, `E` in this order and

```
t_B ≥ 2y,      t_F ≥ 2y + 1/2,      t_E ≥ 2y + 1,      t_A ≥ 2y + 1.          (3)
```

**Step 2: `t_C < 4y`.** Otherwise P2 for `C` and `A` gives `T ≥ 4y + |CA| = L`, because
`t_A ≥ 2y + 1 ≥ 4y`.

**Step 3: the witnesses.** Let

```
P = side33 (1/3) = (1/6, y),      Q = ce33 (1/3) = (5/6, y),      σ = 4y + 1/3.
```

`P` is on `BD` and `Q` is on `CE`; they are mirror images. Exact distances:
`|OP| = |BP| = |OQ| = |CQ| = 1/3`, `|AP| = |AQ| = 2/3`, `|PQ| = 2/3`, `|QE| = 1/6`. Distances to
the lines `AB` and `AC`: `|PC| ≥ h`, `|PF| ≥ h/2`, `|PE| ≥ h/2`, `|QB| ≥ h`, `|QF| ≥ h/2`. And
`σ + |AP| = σ + |AQ| = L`.

`σ < 1 + 2y ≤ t_E ≤ t_A`, so by P6 no robot is at `A` during `[0, σ]`.

**`R1` is at neither `P` nor `Q` during `[0, σ]`.** Suppose it is at one of them at time
`r ≤ σ`; then `r < t_E`.

| point | position of `r` | consequence | contradiction with `t_E < U` |
|---|---|---|---|
| `P` | `r ≤ t_B` | `t_E ≥ ∣OP∣ + ∣PB∣ + ∣BF∣ + ∣FE∣ = 5/3` | `5/3 ≥ U`, since `4y ≤ 7/6` |
| `P` | `t_B ≤ r ≤ t_F` | `t_E ≥ 2y + ∣BP∣ + ∣PF∣ + ∣FE∣ ≥ 2y + 1/3 + h/2 + 1/2` | `≥ U`, since `y/2 ≤ 1/3` |
| `P` | `t_F ≤ r` | `t_E ≥ (2y + 1/2) + ∣FP∣ + ∣PE∣ ≥ 2y + 1/2 + h/2 + h/2` | `> U` |
| `Q` | `r ≤ t_B` | `t_E ≥ ∣OQ∣ + ∣QB∣ + ∣BF∣ + ∣FE∣ ≥ 1/3 + h + 1` | `> U` |
| `Q` | `t_B ≤ r ≤ t_F` | `t_E ≥ 2y + ∣BQ∣ + ∣QF∣ + ∣FE∣ ≥ 2y + h + h/2 + 1/2` | `> U` |
| `Q` | `t_F ≤ r` | `t_E ≥ (2y + 1/2) + ∣FQ∣ + ∣QE∣ ≥ 2y + 1/2 + h/2 + 1/6` | `≥ U`, since `y ≤ 1/3` |

**So `R2` is at both.** By P3 (for `P`, and for `Q`) some robot is at `P` at a time `r_P ≤ σ` and
some robot is at `Q` at a time `r_Q ≤ σ`. By the table it is `R2` both times.

**`R2` cannot do this.** It is at `C` at `t_C < 4y`, at `P` at `r_P ≤ σ`, at `Q` at `r_Q ≤ σ`.

| order | consequence | contradiction |
|---|---|---|
| `r_P ≤ t_C` | `t_C ≥ ∣OP∣ + ∣PC∣ ≥ 1/3 + h` | `≥ 4y`, since `y ≤ 1/3` |
| `r_Q ≤ t_C ≤ r_P` | `r_P ≥ ∣OQ∣ + ∣QC∣ + ∣CP∣ ≥ 1/3 + 1/3 + h` | `> 4y + 1/3 = σ`, since `y < 1/3` |
| `t_C ≤ r_Q ≤ r_P` | `r_P ≥ 2y + ∣CQ∣ + ∣QP∣ = 2y + 1` | `> σ`, since `2y < 2/3` |
| `t_C ≤ r_P ≤ r_Q` | `r_Q ≥ 2y + ∣CP∣ + ∣PQ∣ ≥ 2y + h + 2/3` | `> σ` |

The four rows cover all orders of `t_C, r_P, r_Q`. This contradiction proves the lemma. ∎

**Lemma 3.4.** Assume `MidpointVertex33 V`, `R1` finds `B` and `F`, and `R2` finds `C` and `D`.
Then `L ≤ T`.

*Proof.* Lemma 3.4′: `R1` is at `E` at `t_E` (`hitE`), and `t_B, t_F ≤ t_E ≤ t_A`, `t_E < U` are
fields of `MidpointVertex33`. The hypothesis on `D` is not used. ∎

*Remarks on the source.* The paper takes `P` at distance `0.3` from `B` and claims that a visit
of `R1` to a point of `PD` before `B` gives `t_E ≥ 1/2 + 4y`. At `P` itself this is false:
`|OP|² = 37/300`, so `|OP| + |PB| + |BF| + |FE| < 0.3512 + 1.3 = 1.6512 < 1.6544 < 1/2 + 4y`
(checked exactly, §6). With one third instead of `0.3` the claim is true, with the margin
`5/3 − U ≈ 0.012`. The paper then needs every point of two segments to be visited by `R2` in a
suitable order; two points are enough.

### 4.9 Lemma 3.6

**Lemma 3.6.** Assume `MidpointVertex33 V`, `R1` finds `B`, and `R2` finds `C`, `F` and `D`. Then
`L ≤ T`.

*Proof.* Assume `T < L`.

**Step 1: `t_C < 4y`.** As in Step 2 of Lemma 3.4′: otherwise P2 for `C` and `A` gives
`T ≥ 4y + 1 = L`, because `t_A ≥ t_E ≥ 1 + y ≥ 4y`.

**Step 2: `t_C ≤ t_D`.** Otherwise `R2` is at `D` and then at `C`: `t_C ≥ |OD| + |DC| = y + h =
4y`, against Step 1.

**Step 3: `t_F ≤ t_D`.** Otherwise, with Step 2, `R2` is at `C`, `D`, `F` in this order:
`t_F ≥ 2y + h + 1/2 > U > t_E ≥ t_F`.

**Step 4: the mirror image.** Let `V' = V^{ρ, swap}` (§4.5): reflect in the axis through `A` and
exchange the robots. `ρ` fixes `A` and `F` and exchanges `B↔C`, `D↔E`, and `V'.F p = V.F (ρ p)`.
In the run of `A`:

| needed for Lemma 3.4′ on `V'` | it is, for `V` | reason |
|---|---|---|
| `R1` of `V'` at `B` at `V'.F B` | `R2` at `C` at `t_C` | `R2` finds `C` |
| `R1` of `V'` at `F` at `V'.F F` | `R2` at `F` at `t_F` | `R2` finds `F` |
| `R1` of `V'` at `E` at `V'.F E` | `R2` at `D` at `t_D` | `R2` finds `D` |
| `R2` of `V'` at `C` at `V'.F C` | `R1` at `B` at `t_B` | `R1` finds `B` |
| `V'.F B ≤ V'.F E` | `t_C ≤ t_D` | Step 2 |
| `V'.F F ≤ V'.F E` | `t_F ≤ t_D` | Step 3 |
| `V'.F E ≤ V'.F A` | `t_D ≤ t_A` | `t_D ≤ t_E ≤ t_A` |
| `V'.F E < U` | `t_D < U` | `t_D ≤ t_E < U` |

Lemma 3.4′ gives `L ≤ V'.T = V.T`. ∎

*Remark.* The paper says "the rest of the proof is analogous to the case when robot `R1` visits
`B, F, E`". This is right, but only because Lemma 3.4 does not use that `E` is the fifth
discovery found by the touring robot: in the mirror image the tour ends at `D`, which is not the
fifth discovery. That is why Lemma 3.4′ is stated without it. The paper's exclusion of "`C` last"
and "`F` last" is Steps 2 and 3.

### 4.10 Lemma 3.5

**Lemma 3.5.** Assume `MidpointVertex33 V`, `R1` finds `B` and `D`, and `R2` finds `C` and `F`.
Then `L ≤ T`.

*Idea.* `R1` must go `O → B → D → E` and has less than `2y − 1/2 ≈ 0.077` to spare. A point `W`
of the base near `B` can only be visited in time by `R1`, and this costs `R1` more than half of
what it can spare. Then `R1` can visit neither a point `R` just beyond `D` nor a point `S` just
before `E` in time, so `R2` must visit both, besides `C` and `F`; and that is too long.

*Proof.* Assume `T < L`. All positions are in the run of `A`.

**Step 1: the order of `R1`.** If `t_D ≤ t_B`, `R1` is at `D`, `B`, `E` in this order:
`t_E ≥ |OD| + |DB| + |BE| = y + 1/2 + h = U`. So `t_B ≤ t_D ≤ t_E` and

```
t_B ≥ 2y,      t_D ≥ t_B + 1/2 ≥ 2y + 1/2,      t_E ≥ t_D + 1/2 ≥ 2y + 1.     (4)
```

**Step 2: the deadlines of `C` and `F`.** `t_C < 4y`: otherwise P2 for `C`, `A` gives
`T ≥ 4y + 1 = L` (`t_A ≥ t_E ≥ 1 + y ≥ 4y`). `t_F < 1 + y`: otherwise P2 for `F`, `A` gives
`T ≥ 1 + y + h = L`.

**The three witnesses.**

```
W = base33 (23/100) = (23/100, 0)          deadline  s_W = 4y + 1/10
R = side33 (23/40)   (on DA, |DR| = 3/40)   deadline  σ_R = 4y + 23/40
S = ce33 (47/100)    (on CE, |SE| = 3/100)  deadline  σ_S = 4y + 47/100
λ = 9/200
```

Exact distances: `|BW| = 23/100`, `|CW| = 77/100`, `|BR| = 23/40`, `|RD| = 3/40`,
`|AR| = 17/40`, `|CS| = 47/100`, `|SE| = 3/100`, `|AS| = 53/100`. Rational lower bounds, each
checked by comparing squares (the squared distances are rational, §6):

| distance | square | bound used | | distance | square | bound used |
|---|---|---|---|---|---|---|
| `∣OW∣` | `4687/30000` | `≥ 79/200` | | `∣OS∣` | `2527/30000` | `≥ 29/100` |
| `∣AW∣` | `8229/10000` | `≥ 9/10` | | `∣FS∣` | `2359/10000` | `≥ 97/200` |
| `∣WD∣` | `1879/10000` | `≥ 43/100` | | `∣FR∣` | `469/1600` | `≥ 107/200` |
| `∣RE∣` | `349/1600` | `≥ 467/1000` | | `∣SR∣` | `9451/40000` | `≥ 121/250` |
| `∣DS∣` | `2659/10000` | `≥ 103/200` | | `∣CR∣` | `1209/1600` | `≥ 43/50` |
| `∣SB∣` | `7509/10000` | `≥ 43/50` | | | | |

Also `|OR| ≥ y` and `|CR| ≥ h` (`R` is on the line `AB`; existing `lemma33_centroid_side_lower`,
`dist_C_side33`). The deadlines satisfy `s_W + |AW| ≥ L`, `σ_R + |AR| = L`, `σ_S + |AS| = L`.

**Step 3: `R1` visits `W` early, and loses `λ`.**

*`A` is not visited during `[0, s_W]`*: `s_W < 1 + y ≤ t_E ≤ t_A` (as `3y < 9/10`), and P6.

*`R2` is not at `W` during `[0, s_W]`.* Suppose it is, at time `r`.
If `r ≤ t_C`: `t_C ≥ |OW| + |WC| ≥ 79/200 + 77/100 ≥ 4y`, against Step 2.
If `t_C ≤ r`: `r ≥ 2y + |CW| = 2y + 77/100 > 4y + 1/10 = s_W`.

*So `R1` is at `W` at some time `r ≤ s_W`* (P3). Compare `r` with `t_B` and `t_D`:

* `r ≤ t_B`: `t_B ≥ |OW| + |WB| ≥ 79/200 + 23/100 ≥ 2y + λ`, so `t_D ≥ 2y + 1/2 + λ`.
* `t_B ≤ r ≤ t_D`: `t_D ≥ 2y + |BW| + |WD| ≥ 2y + 23/100 + 43/100 ≥ 2y + 1/2 + λ`.
* `t_D ≤ r`: `r ≥ (2y + 1/2) + |DW| ≥ 2y + 1/2 + 43/100 > s_W`, impossible.

Hence

```
t_D ≥ 2y + 1/2 + λ,        t_E ≥ 2y + 1 + λ.                                  (5)
```

**Step 4: `R2` must visit `R`.**

*`A` is not visited during `[0, σ_R]`.* A visit to `A` at time `t` has `t ≥ t_A ≥ t_E, t_C, t_F`
(P6). For `R1`: `t ≥ t_E + |EA| ≥ 2y + 3/2 > σ_R`. For `R2`: if `t_C ≤ t_F`, then
`t ≥ t_F + |FA| ≥ (2y + 1/2) + h > σ_R`; if `t_F ≤ t_C`, then `t ≥ t_C + |CA| ≥ (y + 1/2) + 1 >
σ_R`, because `3y < 37/40`.

*`R1` is not at `R` during `[0, σ_R]`.* Suppose it is, at time `r`.

| position of `r` | consequence | contradiction |
|---|---|---|
| `r ≤ t_B` | `t_E ≥ ∣OR∣ + ∣RB∣ + ∣BD∣ + ∣DE∣ ≥ y + 23/40 + 1` | `> U` |
| `t_B ≤ r ≤ t_D` | `t_E ≥ 2y + ∣BR∣ + ∣RD∣ + ∣DE∣ = 2y + 23/20` | `≥ U`, since `2y ≤ 13/20` |
| `t_D ≤ r ≤ t_E` | `t_E ≥ (2y + 1/2 + λ) + ∣DR∣ + ∣RE∣ ≥ 2y + 1/2 + 9/200 + 3/40 + 467/1000` | `≥ U`, since `2y ≤ 587/1000` |
| `t_E ≤ r` | `r ≥ (2y + 1) + ∣ER∣ ≥ 2y + 1 + 467/1000` | `> σ_R` |

The third row is where (5) is needed, and it is the tightest inequality of the report: the margin
is `0.587 − 2y ≈ 0.0097`.

*So `R2` is at `R` at some time `r_R ≤ σ_R`* (P3).

**Step 5: `R2` must visit `S`.**

*`A` is not visited during `[0, σ_S]`*, since `σ_S < σ_R`.

*`R1` is not at `S` during `[0, σ_S]`.* Suppose it is, at time `r`.

| position of `r` | consequence | contradiction |
|---|---|---|
| `r ≤ t_B` | `t_E ≥ ∣OS∣ + ∣SB∣ + 1 ≥ 29/100 + 43/50 + 1` | `> U` |
| `t_B ≤ r ≤ t_D` | `t_E ≥ 2y + ∣BS∣ + ∣SD∣ + 1/2 ≥ 2y + 43/50 + 103/200 + 1/2` | `> U` |
| `t_D ≤ r ≤ t_E` | `t_E ≥ (2y + 1/2 + λ) + ∣DS∣ + ∣SE∣ ≥ 2y + 1/2 + 9/200 + 103/200 + 3/100` | `≥ U`, since `2y ≤ 59/100` |
| `t_E ≤ r` | `r ≥ (2y + 1 + λ) + ∣ES∣ = 2y + 1 + 9/200 + 3/100` | `> σ_S`, since `2y < 121/200` |

*So `R2` is at `S` at some time `r_S ≤ σ_S`* (P3).

**Step 6: `R2` cannot do all this.** `R2` is at `C` at `t_C < 4y`, at `F` at `t_F < 1 + y`, at
`S` at `r_S ≤ σ_S`, at `R` at `r_R ≤ σ_R`.

* If `r_R ≤ t_C`: `t_C ≥ |OR| + |RC| ≥ y + h = 4y`. Impossible.
* If `t_C ≤ r_R ≤ t_F`: `t_F ≥ 2y + |CR| + |RF| ≥ 2y + h + 107/200 > 1 + y`. Impossible.

So `r_R` is after both `t_C` and `t_F`. The remaining orders are listed by the order of `C` and
`F` and the place of `r_S`:

| | order of `R2` | consequence | contradiction |
|---|---|---|---|
| 1 | `S, C, F, R` | `r_R ≥ ∣OS∣ + ∣SC∣ + ∣CF∣ + ∣FR∣ ≥ 29/100 + 47/100 + 1/2 + 107/200` | `> σ_R` |
| 2 | `C, S, F` | `t_F ≥ 2y + ∣CS∣ + ∣SF∣ ≥ 2y + 47/100 + 97/200` | `≥ 1 + y` |
| 3 | `C, F, S, R` | `r_R ≥ 2y + 1/2 + ∣FS∣ + ∣SR∣ ≥ 2y + 1/2 + 97/200 + 121/250` | `> σ_R` |
| 4 | `C, F, R, S` | `r_S ≥ 2y + 1/2 + ∣FR∣ + ∣RS∣ ≥ 2y + 1/2 + 107/200 + 121/250` | `> σ_S` |
| 5 | `S, F, C` | `t_C ≥ ∣OS∣ + ∣SF∣ + ∣FC∣ ≥ 29/100 + 97/200 + 1/2` | `≥ 4y` |
| 6 | `F, S, C` | `t_C ≥ y + ∣FS∣ + ∣SC∣ ≥ y + 97/200 + 47/100` | `≥ 4y` |
| 7 | `F, C, S, R` | `r_R ≥ y + 1/2 + ∣CS∣ + ∣SR∣ ≥ y + 1/2 + 47/100 + 121/250` | `> σ_R`, since `3y < 879/1000` |
| 8 | `F, C, R, S` | `r_S ≥ y + 1/2 + ∣CR∣ + ∣RS∣ ≥ y + 1/2 + 43/50 + 121/250` | `> σ_S` |

Rows 1–4 are the orders with `t_C ≤ t_F`, by the place of `r_S` (before `t_C`; between `t_C` and
`t_F`; between `t_F` and `r_R`; after `r_R`). Rows 5–8 are the same with `t_F ≤ t_C`. Row 7 is
the paper's order `F, C, S, R`, with margin `0.879 − 3y ≈ 0.013`. Every row is a contradiction,
which proves the lemma. ∎

*Remarks on the source.*

1. The paper first claims that `R2` visits `F` before `C`, "as shown in the proof of Lemma 3.2".
   The argument of Lemma 3.2 does not transfer: there the other robot goes to `E` and cannot
   visit points of `BD`; here `R1` ends at `E`, on the side `CE` in question, and can visit the
   points of `CE` near `E`. The proof above does not need the order of `F` and `C`.
2. The paper's constants do not support its step. It takes `Q` with `|BQ| > 0.236` and concludes
   `t_D ≥ 1.13155`, then that `R1` cannot visit `R` (at `0.05` from `D`) before `1.657`. But
   `R1` can visit the base up to `x = 0.2363`, then `B`, `D`, `R`, and be at `E` at time
   `0.391 + 0.2363 + 0.5 + 0.05 + 0.477 = 1.6543 < 1.6544 < U`, with `t_D < 1.1273` (checked
   exactly, §6). So `|DR| = 0.05` is slightly too small. With `|DR| = 3/40` the step holds, and
   Step 6 still holds.
3. The paper says "the `SE` segment must be visited by `R2`". Only `S` is needed, and `R1` can in
   fact visit the points very close to `E`.

### 4.11 Assembly

Let `V` be as in the Theorem and assume `T < L`.

1. Choose `a` and `e` (§4.3). Lemma B: `1 + y ≤ V.F e < U`.
2. If `e` is a vertex: Case 1. If `e` and `a` are midpoints: Case 2. If `a` is the vertex opposite
   to the midpoint `e`: Case 3a. Each gives `L ≤ T`.
3. Otherwise `(e, a)` is one of the six pairs of Case 3b. Replace `V` by the family given in the
   table of §4.5, and then exchange the robots if needed. Now `MidpointVertex33 V` holds.
4. §4.6: of the sixteen assignments, eight give `L ≤ T` directly, three are impossible, and the
   other five are Lemmas 3.2, 3.3, 3.4, 3.5, 3.6, each giving `L ≤ T`.

So `L ≤ T` in every case, and `L = 1 + 2/√3` (`lemma33_exact_constant`). ∎

### 4.12 The defects of the source, in one place

| Where | What the paper says | Status |
|---|---|---|
| Theorem 3.2, Cases 1, 2 | Robots "behave identically" on two inputs until a meeting; the Meeting Lemma excludes the meeting. | True, but the identical behaviour is the cone lemma, which the paper does not state. Replaced by P4 and Lemma V. |
| Theorem 3.2, Case 3 | "A robot visits a point". | Ambiguous for ties and repeated visits. Replaced by chosen finders. |
| Lemma 3.2 | Closest unvisited point on `BD`. | Need not exist. Not needed (§4.7). |
| Lemma 3.3 | A local delay assertion. | False as a local statement; repaired earlier (`proof/triangle-lemma33-repair.md`), in Lean. |
| Lemma 3.4 | `P` at `0.3` from `B`; whole segments visited by `R2`. | The numerical claim is false at `P` (by `0.0035`). Two fixed points at one third suffice (§4.8). |
| Lemma 3.5 | `F` before `C` "as in Lemma 3.2"; `t_D ≥ 1.13155`; `R` at `0.05` from `D`. | First step unjustified and not needed; the constants are inconsistent (by `0.0004`). Repaired with `23/100`, `3/40`, `3/100` (§4.10). |
| Lemma 3.6 | "Analogous" to Lemma 3.4. | Correct after the mirror image and the exchange of the robots, with Lemma 3.4 in the form 3.4′ (§4.9). |

None of these defects is a counterexample to a lemma as stated, and none changes the bound.

## 5. The Lean interface

All names are **proposed** unless marked *existing*. Put the new declarations in a new file
`MobilityMatters/Survey/EvacuationRows/TriangleTheorem32.lean` that imports
`MobilityMatters.Survey.EvacuationRows.TriangleLemma33`, with the same namespace and `open`s as
that file, plus `open MobilityMatters.Survey.EvacuationRows.Polygons` (for `dist_pt`, `pt_eta`,
`sqrt3_sq`, `triangle_frontier_edges`, `isClosed_unitTriangle`). `E` is
`EuclideanSpace ℝ (Fin 2)`. Robots: `0` is `R1`, `1` is `R2`.

The types of the statements in §§5.1, 5.2, 5.5, 5.6 and the whole definition of `transport33`
(§5.3) were checked with `#check` against the existing files (§6). The lengths are estimates of
the Lean proofs, in lines.

### 5.1 Generic tools

```
theorem VertexRuns.F_eq_of_spec {ι : Type} {k : ℕ} (V : VertexRuns ι k) (a : ι) (F' : ℝ)
    (h0 : 0 ≤ F') (hi : ∃ i, V.run a i F' = V.v a)
    (hmin : ∀ i t, 0 ≤ t → V.run a i t = V.v a → F' ≤ t) : V.F a = F'
```
`le_antisymm`, with `V.F_spec a` in both directions. 10 lines.

```
theorem visit_then_far_exit {ι : Type} {k : ℕ} (V : VertexRuns ι k) (a q : ι) (i : Fin k)
    {t : ℝ} {P : E} (ht : 0 ≤ t) (hP : V.run a i t = P)
    (hA : t < V.F a + dist (V.v a) P) (hQ : t < V.F q + dist (V.v q) P) :
    t + dist P (V.v q) ≤ V.T
```
This is P4. Use *existing* `agree_through_visit_of_cone_gaps` with `γa := V.run a`,
`γb := V.run q`, `hsa := V.speed a`, `hsb := V.speed q`,
`h0 := fun i => (V.start a i).trans (V.start q i).symm`,
`hFa := fun j h hh hv => (V.F_spec a).2.2 j h hh hv` (same for `q`), `hc := V.causal a q`. Then
`V.reach q i`, and the two cases `t' ≤ t` / `t < t'` of the proof of P4, with `V.gap`. 25 lines.

```
theorem start33 (V : VertexRuns Boundary33 2) (hc : V.c = triangleCentroid)
    {a : Boundary33} {i : Fin 2} {t : ℝ} {P : E} (ht : 0 ≤ t) (hP : V.run a i t = P) :
    dist triangleCentroid P ≤ t
```
`hop33` (*existing*) from time `0`, with `V.start` and `hc`. 6 lines.

```
theorem A_unvisited_before (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    {s : ℝ} (hs : s < V.F a33) : ∀ i t, 0 ≤ t → t ≤ s → V.run a33 i t ≠ l33A

theorem forced_visit33 (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hT : V.T < L33) (p : Boundary33) {s : ℝ} (hs : 0 ≤ s)
    (hsum : L33 ≤ s + dist l33A p.val)
    (hA : ∀ i t, 0 ≤ t → t ≤ s → V.run a33 i t ≠ l33A) :
    ∃ i t, 0 ≤ t ∧ t ≤ s ∧ V.run a33 i t = p.val
```
P6 and P3. The first is `(V.F_spec a33).2.2`. The second is by contradiction from *existing*
`two_unvisited_on_reference V a33 p hs`, after rewriting `V.v` with `hex`. 20 lines together.
After `obtain ⟨i, t, …⟩ := forced_visit33 …` use `fin_cases i` to name the robot.

```
theorem y33_tight : (2886:ℝ)/10000 < y33 ∧ y33 < 2887/10000
```
As *existing* `y33_bounds` (`nlinarith` with `Real.sq_sqrt`). Needed only in `lemma35_lower`.

### 5.2 The marked points

```
noncomputable def m33 : Fin 6 → Boundary33 := ![a33, b33, c33, d33, e33, f33]

theorem marked_centroid (k : Fin 6) : y33 ≤ dist triangleCentroid (m33 k).val
theorem marked_sep (j k : Fin 6) (h : j ≠ k) : 1/2 ≤ dist (m33 j).val (m33 k).val
theorem m33_injective : Function.Injective m33
theorem opp_far_A : h33 ≤ dist l33B l33A ∧ h33 ≤ dist l33F l33A ∧ h33 ≤ dist l33C l33A
theorem opp_far_B : h33 ≤ dist l33A l33B ∧ h33 ≤ dist l33E l33B ∧ h33 ≤ dist l33C l33B
theorem opp_far_C : h33 ≤ dist l33A l33C ∧ h33 ≤ dist l33D l33C ∧ h33 ≤ dist l33B l33C
```
`fin_cases` and coordinates (`dist_pt`, `le_dist_pt33`, `dist_pt_eq33`, `sqrt3_sq`; several
values are in *existing* `lemma33_marked_distances`, `dist_O_B33`, `dist_O_C33`). `marked_sep`
has 30 ordered cases; prove the 15 unordered ones and use `dist_comm`. `m33_injective` follows
from `marked_sep` (`1/2 ≤ dist p p = 0` is false). 90 lines.

### 5.3 The symmetries

```
theorem triangleExit_iff (p : E) : TriangleExit p ↔
    (0 ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * p 0 ∧ p 1 ≤ Real.sqrt 3 * (1 - p 0)) ∧
    (p 1 = 0 ∨ p 1 = Real.sqrt 3 * p 0 ∨ p 1 = Real.sqrt 3 * (1 - p 0))
```
`→`: `isClosed_unitTriangle.frontier_subset` gives `p ∈ unitTriangle`, then
`unitTriangle_subset_above`, `_left`, `_right` (all *existing*); the disjunction comes from
*existing* `triangle_frontier_edges` (a point of the segment `triangleA triangleB` has `p 1 = 0`,
of `triangleB triangleC` has `p 1 = √3 (1 − p 0)`, of `triangleC triangleA` has
`p 1 = √3 · p 0`; write the point as `a • _ + b • _` with `a + b = 1`).
`←`: *existing* `triangle_frontier_of_support (mem_unitTriangle_of_halfplanes _ _ _) _`. 40 lines.

```
noncomputable def mirBC33 (p : E) : E := !₂[1 - p 0, p 1]
noncomputable def mirAC33 (p : E) : E :=
  !₂[p 0 / 2 + Real.sqrt 3 / 2 * p 1, Real.sqrt 3 / 2 * p 0 - p 1 / 2]

theorem mirBC33_dist (p q : E) : dist (mirBC33 p) (mirBC33 q) = dist p q
theorem mirAC33_dist (p q : E) : dist (mirAC33 p) (mirAC33 q) = dist p q
theorem mirBC33_invol (p : E) : mirBC33 (mirBC33 p) = p
theorem mirAC33_invol (p : E) : mirAC33 (mirAC33 p) = p
theorem mirBC33_centroid : mirBC33 triangleCentroid = triangleCentroid
theorem mirAC33_centroid : mirAC33 triangleCentroid = triangleCentroid
theorem mirBC33_exit {p : E} (h : TriangleExit p) : TriangleExit (mirBC33 p)
theorem mirAC33_exit {p : E} (h : TriangleExit p) : TriangleExit (mirAC33 p)
```
Distances: rewrite both points with `pt_eta`, use `dist_pt`, and compare the expressions under
the square root. For `mirAC33` the two expressions differ by
`((Δx)² + (Δy)²)/4 · ((√3)² − 3)`, so `linear_combination` with `sqrt3_sq` closes it. The
involutions and the centroid are `ext i; fin_cases i` and `sqrt3_sq`. The two `_exit` lemmas go
through `triangleExit_iff`: for `mirBC33` the conditions "left side" and "right side" are
exchanged; for `mirAC33` the new coordinates `(x', y')` satisfy
`y' ≥ 0 ⟺ y ≤ √3 x`, `y' ≤ √3 x' ⟺ 0 ≤ y`, `y' ≤ √3 (1 − x') ⟺ y ≤ √3 (1 − x)`
(multiply out with `(√3)² = 3`), and the same with equalities. 90 lines.

```
noncomputable def mirBCb (p : Boundary33) : Boundary33 := ⟨mirBC33 p.val, mirBC33_exit p.property⟩
noncomputable def mirACb (p : Boundary33) : Boundary33 := ⟨mirAC33 p.val, mirAC33_exit p.property⟩
```
with the twelve equalities (`Subtype.ext` and coordinates):
`mirBCb a33 = a33`, `b33 ↦ c33`, `c33 ↦ b33`, `d33 ↦ e33`, `e33 ↦ d33`, `f33 ↦ f33`;
`mirACb a33 = c33`, `b33 ↦ b33`, `c33 ↦ a33`, `d33 ↦ f33`, `e33 ↦ e33`, `f33 ↦ d33`. 40 lines.

**The transport.** This definition was compiled as written (inside a `#check`, §6):

```
noncomputable def transport33 (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (σ : E → E) (e : Boundary33 → Boundary33) (π : Fin 2 → Fin 2)
    (hσ : ∀ p q, dist (σ p) (σ q) = dist p q) (hσe : ∀ p, σ (e p).val = p.val)
    (hσc : σ triangleCentroid = triangleCentroid) (hπ : ∀ i, π (π i) = i) :
    VertexRuns Boundary33 2 where
  v := fun p => p.val
  c := triangleCentroid
  ρ := V.ρ
  T := V.T
  run := fun p i t => σ (V.run (e p) (π i) t)
  speed := fun p i s t hs hst => by
    rw [hσ]; exact V.speed (e p) (π i) s t hs hst
  start := fun p i => by
    show σ (V.run (e p) (π i) 0) = triangleCentroid
    rw [V.start, hc, hσc]
  far := fun p => by
    have h := V.far (e p)
    rw [hc, hex] at h
    rw [← hσc, ← hσe p, hσ]
    exact h
  ρ_pos := V.ρ_pos
  causal := fun p q i s hne => by
    have hne' : V.run (e p) (π i) s ≠ V.run (e q) (π i) s :=
      fun h => hne (by show σ _ = σ _; rw [h])
    obtain ⟨j, u, hu0, hus, hff, hdisc⟩ := V.causal (e p) (e q) (π i) s hne'
    refine ⟨π j, u, hu0, hus, ?_, ?_⟩
    · rcases hff with h | ⟨u', h1, h2, h3⟩
      · left; rw [h, hπ]
      · right; exact ⟨u', h1, h2, by show σ _ = σ _; rw [hπ, h3]⟩
    · rcases hdisc with ⟨h, h0, hu, hv⟩ | ⟨h, h0, hu, hv⟩
      · left; refine ⟨h, h0, hu, ?_⟩
        show σ (V.run (e p) (π (π j)) h) = p.val
        rw [hπ, hv, hex]; exact hσe p
      · right; refine ⟨h, h0, hu, ?_⟩
        show σ (V.run (e q) (π (π j)) h) = q.val
        rw [hπ, hv, hex]; exact hσe q
  reach := fun p i => by
    obtain ⟨t, ht0, htT, ht⟩ := V.reach (e p) (π i)
    refine ⟨t, ht0, htT, ?_⟩
    show σ (V.run (e p) (π i) t) = p.val
    rw [ht, hex]; exact hσe p
  k_pos := V.k_pos
```

Here `e` is the inverse of `σ` on the boundary; for the two reflections `e` is the reflection
itself (`hσe` is the involution lemma). Then, with `V' := transport33 V hex hc σ e π hσ hσe hσc hπ`:

```
theorem transport33_T   : V'.T = V.T                                   -- rfl
theorem transport33_v   : V'.v = fun p => p.val                        -- rfl
theorem transport33_c   : V'.c = triangleCentroid                      -- rfl
theorem transport33_run (p i t) : V'.run p i t = σ (V.run (e p) (π i) t)   -- rfl
theorem transport33_F (p : Boundary33) : V'.F p = V.F (e p)
theorem transport33_hit (he : e a33 = a33) {i : Fin 2} {p : Boundary33}
    (h : V.run a33 (π i) (V.F (e p)) = (e p).val) : Hit33 V' i p
```
`transport33_F`: `VertexRuns.F_eq_of_spec V' p (V.F (e p))`. The three conditions come from
`V.F_spec (e p)`: for "some robot is at `p`" take `π j` where `j` is the robot of `V` (then
`π (π j) = j`); for minimality use that `σ` is injective (from `hσ`: `dist (σ x) (σ y) = 0`).
`transport33_hit`: unfold `Hit33`, rewrite with `transport33_F`, `he`, `h`, `hσe`. 45 lines.

The four instances (abbreviations; `hex`, `hc` explicit):

```
V.mirBC      := transport33 V hex hc mirBC33 mirBCb id            …   -- V^ρ
V.mirAC      := transport33 V hex hc mirAC33 mirACb id            …   -- V^ρ'
V.mirBCswap  := transport33 V hex hc mirBC33 mirBCb (Equiv.swap 0 1) …   -- V^{ρ, swap}
V.swap33     := transport33 V hex hc id id (Equiv.swap 0 1)       …   -- V^{id, swap}
```

`hπ` for the swap is `Equiv.swap_apply_self` (or `fin_cases i <;> rfl`).

### 5.4 Flags

```
structure Flag33 (V : VertexRuns Boundary33 2) (pa pb pc pd pe pf : Boundary33) : Prop where
  b_le : V.F pb ≤ V.F pe
  c_le : V.F pc ≤ V.F pe
  d_le : V.F pd ≤ V.F pe
  f_le : V.F pf ≤ V.F pe
  e_le : V.F pe ≤ V.F pa
  e_lower : 1 + y33 ≤ V.F pe
  e_upper : V.F pe < U33

theorem Flag33.transport {pa pb pc pd pe pf : Boundary33}
    (H : Flag33 V (e pa) (e pb) (e pc) (e pd) (e pe) (e pf)) :
    Flag33 (transport33 V hex hc σ e π hσ hσe hσc hπ) pa pb pc pd pe pf
```
Every field is the field of `H` after `rw [transport33_F, transport33_F]`. 15 lines.
`MidpointVertex33 V` is `hex`, `hc`, `Flag33 V a33 b33 c33 d33 e33 f33` and `Hit33 V 0 e33`.

### 5.5 The lemmas of the standard position

Interfaces of `lemma32_lower`, `lemma34_lower`, `lemma35_lower`, `lemma36_lower` exactly as fixed
in §5.3 of `proof/triangle-lemma33-repair.md`.

Witnesses as boundary indices:

```
noncomputable def p33 : Boundary33 := ⟨side33 (1/3), side33_frontier (by norm_num)⟩
noncomputable def q33 : Boundary33 := ⟨ce33 (1/3), ce33_frontier (by norm_num)⟩
noncomputable def w35 : Boundary33 := ⟨base33 (23/100), base33_frontier (by norm_num)⟩
noncomputable def r35 : Boundary33 := ⟨side33 (23/40), side33_frontier (by norm_num)⟩
noncomputable def s35 : Boundary33 := ⟨ce33 (47/100), ce33_frontier (by norm_num)⟩
```

**Geometry for `p33`, `q33`.** *Existing*: `dist_O_P33`, `dist_C_P33`, `dist_A_P33`,
`dist_P_F33`, `dist_P_B33` (these are about `ce33 (1/3)`, which is `Q` here — in the Lean file
the name `P33` means this report's `Q`), `dist_C_side33`, `dist_side_E33`, `dist_A_side33`,
`lemma33_centroid_side_lower`. New:

```
theorem dist_O_p33 : dist triangleCentroid (side33 (1/3)) = 1/3
theorem dist_B_p33 : dist l33B (side33 (1/3)) = 1/3
theorem dist_p33_D : dist (side33 (1/3)) l33D = 1/6
theorem dist_F_side33 (u : ℝ) : h33 / 2 ≤ dist l33F (side33 u)
theorem dist_q33_E : dist (ce33 (1/3)) l33E = 1/6
theorem dist_p33_q33 : dist (side33 (1/3)) (ce33 (1/3)) = 2/3
```
(`side33_eq`, `ce33_third`, `dist_pt_eq33`, `le_dist_pt33` exist.) `dist_F_side33` is
`(u − 1/4)² ≥ 0`. 40 lines.

```
theorem lemma32_lower (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
    (hB : Hit33 V 1 b33) (hD : Hit33 V 1 d33) (hF : Hit33 V 1 f33)
    (hC : Hit33 V 0 c33) : L33 ≤ V.T
```
§4.7. `by_contra`, then Steps 1–3. Step 1: `visit_then_far_exit V a33 b33 0` at `t = V.F e33`
with `H.hitE`. Step 2: `hop33`, `start33`, and `two_unvisited_lower V f33 a33 (τ := 1 + y33)`.
Step 3: `forced_visit33 … p33` with `s = 4*y33 + 1/3`, `A_unvisited_before`, `fin_cases i`, and
in each case `rcases le_total` on the times, `hop33` along the path, `linarith` with
`y33_bounds`. Uses `H.e_upper`, `H.d_le`, `H.e_le`. 120 lines.

```
theorem lemma34_core (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid)
    (hB : Hit33 V 0 b33) (hF : Hit33 V 0 f33) (hE : Hit33 V 0 e33) (hC : Hit33 V 1 c33)
    (hBE : V.F b33 ≤ V.F e33) (hFE : V.F f33 ≤ V.F e33) (hEA : V.F e33 ≤ V.F a33)
    (hEU : V.F e33 < U33) : L33 ≤ V.T
```
Lemma 3.4′, §4.8. Two calls of `forced_visit33` (`p33`, `q33`), six rows for `R1`, four rows for
`R2`. Step 2 is `two_unvisited_lower V c33 a33 (τ := 4*y33)`. 170 lines.

```
theorem lemma34_lower (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
    (hB : Hit33 V 0 b33) (hF : Hit33 V 0 f33)
    (hC : Hit33 V 1 c33) (hD : Hit33 V 1 d33) : L33 ≤ V.T :=
  lemma34_core V H.exits H.centroid hB hF H.hitE hC H.b_le H.f_le H.e_le H.e_upper
```

```
theorem lemma36_lower (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
    (hB : Hit33 V 0 b33) (hC : Hit33 V 1 c33)
    (hF : Hit33 V 1 f33) (hD : Hit33 V 1 d33) : L33 ≤ V.T
```
§4.9. Steps 1–3 directly; then `lemma34_core (V.mirBCswap …) rfl rfl …`, the four hits by
`transport33_hit` (with `mirBCb a33 = a33` and the equalities of §5.3), the four inequalities by
`transport33_F`, and `transport33_T`. 70 lines.

**Geometry for `w35`, `r35`, `s35`.** One lemma per row of the table in §4.10, each by
`le_dist_pt33` or `dist_pt_eq33` after `side33_eq`, `ce33_eq`:

```
79/200 ≤ dist triangleCentroid (base33 (23/100))      9/10 ≤ dist l33A (base33 (23/100))
43/100 ≤ dist (base33 (23/100)) l33D                   dist l33B (base33 (23/100)) = 23/100
dist l33C (base33 (23/100)) = 77/100
dist l33B (side33 (23/40)) = 23/40                     dist (side33 (23/40)) l33D = 3/40
467/1000 ≤ dist (side33 (23/40)) l33E                  107/200 ≤ dist l33F (side33 (23/40))
43/50 ≤ dist l33C (side33 (23/40))
29/100 ≤ dist triangleCentroid (ce33 (47/100))         43/50 ≤ dist (ce33 (47/100)) l33B
103/200 ≤ dist l33D (ce33 (47/100))                    97/200 ≤ dist l33F (ce33 (47/100))
dist l33C (ce33 (47/100)) = 47/100                     dist (ce33 (47/100)) l33E = 3/100
dist l33A (ce33 (47/100)) = 53/100                     121/250 ≤ dist (ce33 (47/100)) (side33 (23/40))
```
(`dist l33A (side33 (23/40)) = 17/40` is *existing* `dist_A_side33`.) 90 lines.

```
theorem lemma35_lower (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
    (hB : Hit33 V 0 b33) (hD : Hit33 V 0 d33)
    (hC : Hit33 V 1 c33) (hF : Hit33 V 1 f33) : L33 ≤ V.T
```
§4.10. Split it into the six steps, as separate lemmas with the hypotheses `V H hB hD hC hF` and
`hT : V.T < L33`:

```
lemma35_order   : V.F b33 ≤ V.F d33
lemma35_CF      : V.F c33 < 4*y33 ∧ V.F f33 < 1 + y33
lemma35_delay   : 2*y33 + 1/2 + 9/200 ≤ V.F d33                         -- Step 3, uses w35
lemma35_R       : ∃ t, 0 ≤ t ∧ t ≤ 4*y33 + 23/40 ∧ V.run a33 1 t = side33 (23/40)   -- Step 4
lemma35_S       : ∃ t, 0 ≤ t ∧ t ≤ 4*y33 + 47/100 ∧ V.run a33 1 t = ce33 (47/100)   -- Step 5
lemma35_R2_impossible : False                                           -- Step 6
```
All arithmetic is `linarith` with `y33_tight`. 300 lines in total.

```
theorem case3_R1 (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V) : L33 ≤ V.T
```
§4.6. Get the four finders from *existing* `earlier_discovery_on_last_run V a33 p _` (rewrite
`V.v` with `H.exits`), as `Hit33 V iB b33` and so on; `fin_cases` on the four robots. Helper
lemmas, each with `H`:

```
same_finder_BC  (i) (hB : Hit33 V i b33) (hC : Hit33 V i c33) : L33 ≤ V.T
R1_CD_impossible (hC : Hit33 V 0 c33) (hD : Hit33 V 0 d33) : False
R1_BDF_impossible (hB : Hit33 V 0 b33) (hD : Hit33 V 0 d33) (hF : Hit33 V 0 f33) : False
```
and the five lemmas (`lemma33_lower V ⟨H, hB, hD, hC, hF⟩` for Lemma 3.3). 110 lines.

```
theorem case3_std (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (H : Flag33 V a33 b33 c33 d33 e33 f33) : L33 ≤ V.T
```
The finder `i` of `e33` from `earlier_discovery_on_last_run V a33 e33 H.e_le`. If `i = 0`:
`case3_R1 V ⟨hex, hc, …, hE⟩`. If `i = 1`: `case3_R1 (V.swap33 …)`, with `Flag33.transport` and
`transport33_hit`. 30 lines.

### 5.6 The top level

```
theorem late_among_three (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (a q₁ q₂ q₃ : Boundary33)
    (h₁ : V.F q₁ ≤ V.F a) (h₂ : V.F q₂ ≤ V.F a) (h₃ : V.F q₃ ≤ V.F a)
    (hO₁ : y33 ≤ dist triangleCentroid q₁.val) (hO₂ : y33 ≤ dist triangleCentroid q₂.val)
    (hO₃ : y33 ≤ dist triangleCentroid q₃.val)
    (h₁₂ : 1/2 ≤ dist q₁.val q₂.val) (h₁₃ : 1/2 ≤ dist q₁.val q₃.val)
    (h₂₃ : 1/2 ≤ dist q₂.val q₃.val) :
    y33 + 1/2 ≤ V.F q₁ ∨ y33 + 1/2 ≤ V.F q₂ ∨ y33 + 1/2 ≤ V.F q₃
```
Lemma A. Three finders `i₁ i₂ i₃ : Fin 2` from `earlier_discovery_on_last_run`; `fin_cases` on
them gives a pair with the same finder; `le_total` on the two times; `start33` and `hop33`.
45 lines.

```
theorem late_vertex_lower (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (a w q₁ q₂ q₃ : Boundary33)
    (hw : V.F w ≤ V.F a) (hwa : 0 < dist a.val w.val)
    (h₁ : V.F q₁ ≤ V.F a) (h₂ : V.F q₂ ≤ V.F a) (h₃ : V.F q₃ ≤ V.F a)
    (hO₁ : y33 ≤ dist triangleCentroid q₁.val) (hO₂ : y33 ≤ dist triangleCentroid q₂.val)
    (hO₃ : y33 ≤ dist triangleCentroid q₃.val)
    (h₁₂ : 1/2 ≤ dist q₁.val q₂.val) (h₁₃ : 1/2 ≤ dist q₁.val q₃.val)
    (h₂₃ : 1/2 ≤ dist q₂.val q₃.val)
    (hf₁ : h33 ≤ dist q₁.val w.val) (hf₂ : h33 ≤ dist q₂.val w.val)
    (hf₃ : h33 ≤ dist q₃.val w.val)
    (hlo : 1 + y33 ≤ V.F w) (hhi : V.F w < U33) : L33 ≤ V.T
```
Lemma V: finder of `w`, `late_among_three`, `visit_then_far_exit V a q i` at `t = V.F w`.
35 lines. Then three instances, with

```
def Last33 (V : VertexRuns Boundary33 2) (a : Boundary33) : Prop := ∀ k : Fin 6, V.F (m33 k) ≤ V.F a

theorem late_vertex_A (V) (hex) (hc) (a : Boundary33) (hL : Last33 V a) (hne : a ≠ a33)
    (hlo : 1 + y33 ≤ V.F a33) (hhi : V.F a33 < U33) : L33 ≤ V.T     -- q = b33, f33, c33
theorem late_vertex_B …  (hne : a ≠ b33) …                           -- q = a33, e33, c33
theorem late_vertex_C …  (hne : a ≠ c33) …                           -- q = a33, d33, b33
```
from `marked_centroid`, `marked_sep`, `opp_far_*` (`hL 0 … hL 5` are the six inequalities after
`simp [m33]`). 45 lines.

```
theorem three_same_finder_time (V : VertexRuns Boundary33 2) (hc : V.c = triangleCentroid)
    (a p q r : Boundary33) (i : Fin 2)
    (hp : V.run a i (V.F p) = p.val) (hq : V.run a i (V.F q) = q.val)
    (hr : V.run a i (V.F r) = r.val)
    (hOp : y33 ≤ dist triangleCentroid p.val) (hOq : y33 ≤ dist triangleCentroid q.val)
    (hOr : y33 ≤ dist triangleCentroid r.val)
    (hpq : 1/2 ≤ dist p.val q.val) (hpr : 1/2 ≤ dist p.val r.val)
    (hqr : 1/2 ≤ dist q.val r.val) :
    1 + y33 ≤ max (V.F p) (max (V.F q) (V.F r))
```
Six orders of the three times; in each, *existing* `three_visits_time (V.speed a i)` with
`ρ := y33`, `δ := 1/2` (`V.start` and `hc` give `γ 0 = triangleCentroid`). 45 lines.

```
theorem fifth_bounds (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (hT : V.T < L33) (ia ie : Fin 6) (hne : ie ≠ ia)
    (hmax : ∀ k, V.F (m33 k) ≤ V.F (m33 ia))
    (hfifth : ∀ k, k ≠ ia → V.F (m33 k) ≤ V.F (m33 ie)) :
    1 + y33 ≤ V.F (m33 ie) ∧ V.F (m33 ie) < U33
```
Lemma B. Lower bound: `choose φ hφ using fun k => (earlier_discovery_on_last_run V (m33 ia)
(m33 k) (hmax k)).1`; pigeonhole
`Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to` with `s := Finset.univ.erase ia` (card
5), `t := Finset.univ` (card 2), `n := 2`; `Finset.two_lt_card` gives three different indices
with the same finder; `three_same_finder_time`, `marked_centroid`, `marked_sep`, `hfifth`. Upper
bound: `two_unvisited_lower V (m33 ie) (m33 ia) (τ := V.F (m33 ie))` and `marked_sep`. 70 lines.

```
theorem midpoint_last_lower (V) (hex) (hc) (a : Boundary33) (hL : Last33 V a)
    (hA : a ≠ a33) (hB : a ≠ b33) (hC : a ≠ c33)
    (hUA : V.F a33 < U33) (hUB : V.F b33 < U33) (hUC : V.F c33 < U33) : L33 ≤ V.T
```
Case 2: three finders of the vertices, `fin_cases`, the later of two vertices with the same
finder has `V.F ≥ 2*y33 + 1`, then `late_vertex_*`. 60 lines.

The six pairs of Case 3b (§4.5), each 8 lines:

```
theorem case3_EC (V) (hex) (hc) (H : Flag33 V c33 b33 a33 f33 e33 d33) : L33 ≤ V.T
    -- case3_std (V.mirAC) rfl rfl (Flag33.transport _)
theorem case3_DA (V) (hex) (hc) (H : Flag33 V a33 c33 b33 e33 d33 f33) : L33 ≤ V.T
    -- case3_std (V.mirBC) …
theorem case3_DB (V) (hex) (hc) (H : Flag33 V b33 c33 a33 f33 d33 e33) : L33 ≤ V.T
    -- case3_EC (V.mirBC) …
theorem case3_FC (V) (hex) (hc) (H : Flag33 V c33 a33 b33 e33 f33 d33) : L33 ≤ V.T
    -- case3_DA (V.mirAC) …
theorem case3_FB (V) (hex) (hc) (H : Flag33 V b33 a33 c33 d33 f33 e33) : L33 ≤ V.T
    -- case3_DB (V.mirAC) …
```
In each, the argument of `Flag33.transport` is `H` after rewriting the six images with the
equalities of §5.3 (for example `mirACb a33 = c33`).

```
theorem theorem32_lower (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) : L33 ≤ V.T
```
§4.11. `by_contra`; `Finset.exists_max_image Finset.univ (fun k => V.F (m33 k))` gives `ia`;
the same on `Finset.univ.erase ia` gives `ie`; `fifth_bounds`. Then `fin_cases ie`:

* `ie = 0, 1, 2` (`a33`, `b33`, `c33`): `late_vertex_A/B/C` with `a := m33 ia`
  (`m33 ia ≠ m33 ie` from `m33_injective`).
* `ie = 3, 4, 5`: `fin_cases ia`. The index equal to `ie` is excluded. A midpoint:
  `midpoint_last_lower`. The opposite vertex (`(ie, ia) = (3, 2), (4, 1), (5, 0)`):
  `two_unvisited_lower` with `opp_far_*`. The two other vertices: `case3_std`, `case3_EC`,
  `case3_DA`, `case3_DB`, `case3_FB`, `case3_FC`, with the `Flag33` built from `hfifth` at the
  four other indices, `hmax ie` and `fifth_bounds`.

120 lines. *Existing* `finite_last_discovery` is not needed in this form: it would need the
restriction of `V` to a six-element index type and the equality of the two `F`'s; the direct
`Finset.exists_max_image` with `earlier_discovery_on_last_run` is shorter and also gives the
fifth discovery.

```
theorem triangle_boundary_lower :
    ∀ {k : ℕ} (V : VertexRuns {p : E // TriangleExit p} k), k = 2 →
      V.v = (fun p => p.val) → V.c = triangleCentroid → 1 + 2 / Real.sqrt 3 ≤ V.T := by
  intro k V hk hv hc
  subst hk
  rw [← lemma33_exact_constant]
  exact theorem32_lower V hv hc

theorem Chuangpishit2020Triangles_triangle_two_f2f_lower :
    Claims.evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0
      MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f
      MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f_assumptions :=
  triangle_two_row_of_boundary_lower triangle_boundary_lower
```

`triangle_boundary_lower` is exactly the premise of *existing*
`triangle_two_row_of_boundary_lower`. The non-vacuity witnesses `triangle_two_tour` and
`triangle_two_smaller_cost` exist already.

**Total.** About 1 700 lines of Lean. A sensible order of work: §5.1, §5.2; `lemma32_lower` and
`lemma34_core` (they need no symmetry); §5.3, §5.4; `lemma36_lower`; `lemma35_lower`;
`case3_R1`; §5.6.

**Existing lemmas that this design does not use:** `meeting_distance`,
`strict_margin_near_infimum`, `strict_margin_approximate_minimiser`, `lemma32_distance_margin`,
`finite_last_discovery`, `paperF`.

## 6. Computer checks

**Exact arithmetic.** A Python script (standard library, `fractions.Fraction`, run with the
project's `.venv`, well under one second) represents a point as `(a, b)` for `(a, b√3)`, so that
every squared distance between the points of this report is a rational number. It encloses
`y = √3/6` in `(0.2886, 0.2887)` (and, for Lemmas 3.2, 3.4′, 3.6 and §4.6, in the existing Lean
enclosure `(1/4, 7/24)`), and checks every inequality of the form `α + β·y ≥ 0` on the whole
enclosure. It asserts:

* the distances of §4.1: `|O·|` for the six marked points, all 15 distances between marked
  points `≥ 1/2`, the nine distances `≥ h` to the opposite sides;
* the witnesses `P = (1/6, y)`, `Q = (5/6, y)`: the ten exact distances, the five line-distance
  bounds, and every row of the tables of §§4.7, 4.8, 4.6, 4.9;
* Lemma 3.5: the eleven rational bounds of the table of §4.10 against the exact squares, the
  eight exact distances, the three deadlines, and every inequality of Steps 1–6;
* the two numerical slips of the source (§§4.8, 4.10);
* the action of `ρ` and `ρ'` on the six marked points and on `O`, that they are involutions, and
  the six permuted `Flag` statements of §4.5.

All 126 counted assertions pass, and so do the uncounted ones (slips, symmetries). The script
is reproduced in the Appendix; a copy is at
`(temporary folder)`
(a session scratch directory, not part of the repository).

The margins of the tight inequalities, from the script:

| inequality | where | margin |
|---|---|---|
| `∣OW∣ + ∣WB∣ ≥ 2y + λ` (with `79/200`) | §4.10 Step 3 | `0.0026` |
| `λ + ∣DR∣ + ∣RE∣ ≥ 2y` (with `467/1000`) | §4.10 Step 4 | `0.0096` |
| `∣OW∣ + ∣WC∣ ≥ 4y` (with `79/200`) | §4.10 Step 3 | `0.0102` |
| `5/3 ≥ U` | §§4.7, 4.8 | `0.012` |
| `λ + ∣DS∣ + ∣SE∣ ≥ 2y` | §4.10 Step 5 | `0.0126` |
| `0.879 > 3y` | §4.10 Step 6, row 7 | `0.0129` |

A numerical search (grid over `w`, `|DR|`, `|SE|`, a few seconds) was used only to choose the
constants `23/100`, `3/40`, `3/100`; the proof does not depend on it.

**Lean.** `LEAN_NUM_THREADS=1 lake env lean` on two scratch files of `#check` commands (4 seconds
each, no build). They confirmed:

* the types of the statements of §5.1, of `late_among_three`, `late_vertex_lower`,
  `three_same_finder_time`, `fifth_bounds` (with `m33` as a variable), `lemma32_lower`,
  `lemma34_core`, `lemma34_lower`, `lemma35_lower` and its five step statements,
  `lemma36_lower`, the three helpers of `case3_R1`, `triangleExit_iff`, `y33_tight`, `opp_far_*`,
  and all the distance statements of §5.5;
* that the five witnesses are boundary indices with the existing `_frontier` lemmas;
* the names and types of every existing lemma cited in §5;
* as one `#check` of an anonymous-constructor term, that the definition of `transport33` in §5.3,
  with all its proofs, elaborates as written;
* that the proof of `triangle_boundary_lower` from `theorem32_lower` (`subst`, `rw`, `exact`)
  elaborates, and that `triangle_two_row_of_boundary_lower` applied to a term of that type has
  the type of the generated row.

One name was wrong in my first draft and is corrected in §5: `mem_unitTriangle_of_halfplanes` is
in `MobilityMatters.Survey.EvacuationPolygons`. Not checked in Lean: the statements that mention
the new definitions `Flag33`, `mirBC33`, `mirAC33`, `mirBCb`, `mirACb`, `Last33` by name (a
`#check` cannot declare them), and no proof other than `transport33` and the last glue step.

No build was run and no repository file other than this report was written.

## 7. Caveats

* **Not machine-verified.** The proofs of §4 are complete on paper, but only `transport33` has
  been through Lean.
* **Tight constants in Lemma 3.5.** The smallest margin is `0.0026`. The inequalities are exact
  and checked with rational arithmetic, so this is not a rounding risk; but a porter must use the
  rational bounds of §4.10 exactly, and the enclosure `0.2886 < y < 0.2887`, not `y33_bounds`.
* **Lemma 3.5 is a new proof, not the paper's proof with footnotes.** The paper's constants do
  not work. I did not find a way to keep them.
* **`Hit33` and ties.** If both robots are at a marked point at its first-discovery time, the
  finder is a choice. The case analysis of §4.6 is over all choices, so nothing is lost; but
  "`R1` finds `B`" does not say that `R2` is not there.
* **The lemmas use less than their stated hypotheses.** Lemma 3.4 does not use `D`; Lemmas 3.2,
  3.4, 3.5, 3.6 do not use that a robot stays in the triangle. This is intended, and it is why
  Lemma 3.6 can be reduced to Lemma 3.4′.
* **Symmetries.** The reductions of §4.5 rest on `transport33` being a `VertexRuns` (checked in
  Lean) and on `V'.F p = V.F (σ p)` (proved on paper; needs `F_eq_of_spec`). The preservation of
  `TriangleExit` by the two reflections is routine but is only planned (§5.3).
* **Literature.** No erratum was found, but the publisher's page and a full list of citing papers
  were not accessible (§2).
* **Scope.** This is the theorem for the family `VertexRuns` produced by
  `triangle_boundary_runs`. Whether that interface is a faithful model of the paper is the
  question already discussed in `proof/triangle-two-f2f-lower-port.md`; this report does not
  change it.

## 8. What remains open

* **The Lean port** of §5 (about 1 700 lines), then the targeted build of the new file, the axiom
  audit, and changing the row `evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0`
  from STATED ONLY to PROVED.
* **A referee** for §4.10 (Lemma 3.5), the only part where the proof departs from the paper in
  substance, and for the uniform treatment of Cases 1 and 2 (§4.2).
* Nothing in the mathematics is left unproved. In particular no case of Theorem 3.2 fails, and
  the bound is `1 + 2/√3` throughout.

## Appendix: the check script

```python
"""Exact checks for proof/triangle-theorem32-design.md.
Points are (a, b) meaning (a, b*sqrt(3)); squared distances are rational.
y = sqrt(3)/6 is enclosed in (YLO, YHI); a linear form alpha + beta*y is checked on the
whole enclosure."""
from fractions import Fraction as Fr
YLO, YHI = Fr(2886, 10000), Fr(2887, 10000)
assert YLO**2 < Fr(1, 12) < YHI**2            # y^2 = 1/12
n = 0
def sq(p, q): return (p[0]-q[0])**2 + 3*(p[1]-q[1])**2
def lb(p, q, c, name):
    """c <= |pq| (c rational, c >= 0)"""
    global n; n += 1
    assert c >= 0 and c*c <= sq(p, q), name
def eq(p, q, c, name):
    global n; n += 1
    assert c >= 0 and c*c == sq(p, q), name
def lin(alpha, beta, name, strict=False):
    """alpha + beta*y >= 0 (or > 0) for all y in (YLO, YHI)"""
    global n; n += 1
    v = min(alpha + beta*YLO, alpha + beta*YHI)
    assert (v > 0) if strict else (v >= 0), (name, float(v))
    return float(v)
def lby(p, q, alpha, beta, name):
    """alpha + beta*y <= |pq| on the enclosure, via squares (alpha+beta*y >= 0 assumed checked)"""
    global n; n += 1
    hi = max(alpha + beta*YLO, alpha + beta*YHI); lo = min(alpha + beta*YLO, alpha + beta*YHI)
    assert lo >= 0 and hi*hi <= sq(p, q), name
H = Fr(1, 2)
O = (H, Fr(1, 6)); A = (H, H); B = (Fr(0), Fr(0)); C = (Fr(1), Fr(0))
D = (Fr(1, 4), Fr(1, 4)); E = (Fr(3, 4), Fr(1, 4)); F = (H, Fr(0))
side = lambda u: (Fr(u)/2, Fr(u)/2)          # u*A
ce = lambda z: (1 - Fr(z)/2, Fr(z)/2)        # (1-z)C + zA
base = lambda x: (Fr(x), Fr(0))
M = dict(A=A, B=B, C=C, D=D, E=E, F=F)
# --- marked points -------------------------------------------------------------
# |O vertex|^2 = 1/3 = (2y)^2, |O midpoint|^2 = 1/12 = y^2, heights^2 = 3/4 = (3y)^2
for v in (A, B, C): assert sq(O, v) == Fr(1, 3)
for m in (D, E, F): assert sq(O, m) == Fr(1, 12)
names = list(M)
for i in range(6):
    for j in range(i+1, 6):
        lb(M[names[i]], M[names[j]], H, 'sep '+names[i]+names[j])
for v, opp in ((A, (B, F, C)), (B, (A, E, C)), (C, (A, D, B))):
    for q in opp: assert sq(v, q) >= Fr(3, 4)   # >= h^2
for p, q in ((B, D), (C, E), (C, F), (F, E), (A, E), (D, E), (D, F), (A, D), (B, F)): eq(p, q, H, 'half')
assert sq(C, D) == sq(B, E) == sq(A, F) == Fr(3, 4)
# --- constants -------------------------------------------------------------------
lin(1, -3, '3y<1', True)                 # 1 > 3y
lin(-H, Fr(5, 2), 'y>1/5', True)         # 2.5y > 1/2
lin(H, -Fr(3, 2), 'delta0', True)        # 1/2 > 3y/2
lin(Fr(7, 6), -4, '5/3>=U')              # 5/3 >= 1/2 + 4y
lin(Fr(2, 3), -2, '2/3>2y', True)
# --- witness P = side(1/3) = (1/6, y), Q = ce(1/3) = (5/6, y) -------------------
P = side(Fr(1, 3)); Q = ce(Fr(1, 3))
assert P == (Fr(1, 6), Fr(1, 6)) and Q == (Fr(5, 6), Fr(1, 6))
eq(O, P, Fr(1, 3), 'OP'); eq(B, P, Fr(1, 3), 'BP'); eq(A, P, Fr(2, 3), 'AP'); eq(P, D, Fr(1, 6), 'PD')
eq(O, Q, Fr(1, 3), 'OQ'); eq(C, Q, Fr(1, 3), 'CQ'); eq(A, Q, Fr(2, 3), 'AQ'); eq(Q, E, Fr(1, 6), 'QE')
eq(P, Q, Fr(2, 3), 'PQ')
assert sq(P, F) == sq(Q, F) == Fr(7, 36) and sq(P, C) == sq(Q, B) == Fr(7, 9)
lb(P, F, Fr(11, 25), 'PF'); lb(Q, F, Fr(11, 25), 'QF')
lb(P, C, Fr(22, 25), 'PC'); lb(Q, B, Fr(22, 25), 'QB')
lb(P, E, Fr(7, 12), 'PE'); lb(Q, D, Fr(7, 12), 'QD')
sig = lambda: None
# Lemma 3.2 (sigma = 4y + 1/3)
lin(1 - Fr(1, 3), -2, '32: sigma < 1+2y', True)
lin(Fr(1, 3)+Fr(1, 3)+1 - H, -4, '32 R2 P before B')                       # 5/3 >= U
lin(Fr(1, 3)+Fr(11, 25)+H - H, 2-4, '32 R2 P between B,F')                 # 2y+1/3+|PF|+1/2 >= U
lin(H+Fr(11, 25)+Fr(1, 6) - H, 2-4, '32 R2 P between F,D')                 # 2y+1/2+|FP|+|PD| >= U
lin(Fr(1, 3)+Fr(22, 25)+H - H, -4, '32 R1 P before C')                     # |OP|+|PC|+|CE| >= U
lin(Fr(22, 25)+Fr(7, 12) - H, 2-4, '32 R1 P between C,E')
# Lemma 3.4 (sigma = 4y + 1/3)
lin(Fr(1, 3)+Fr(22, 25)+1 - H, -4, '34 R1 Q before B')                     # |OQ|+|QB|+1 >= U
lin(Fr(22, 25)+Fr(11, 25)+H - H, 2-4, '34 R1 Q between B,F')
lin(H+Fr(11, 25)+Fr(1, 6) - H, 2-4, '34 R1 Q between F,E')
lin(H+Fr(11, 25)+Fr(7, 12) - H, 2-4, '34 R1 P between F,E')
lin(Fr(1, 3)+Fr(22, 25), -4, '34 R2 P before C')                           # |OP|+|PC| >= 4y
lin(Fr(1, 3)+Fr(1, 3)+Fr(22, 25) - Fr(1, 3), -4, '34 R2 Q,C,P', True)       # > sigma
lin(Fr(1, 3)+Fr(2, 3) - Fr(1, 3), 2-4, '34 R2 C,Q,P', True)
lin(Fr(22, 25)+Fr(2, 3) - Fr(1, 3), 2-4, '34 R2 C,P,Q', True)
# --- Lemma 3.5: W = base(w), R = side(1/2+eta), S = ce(1/2-zeta) ----------------
w, lam, eta, zeta = Fr(23, 100), Fr(9, 200), Fr(3, 40), Fr(3, 100)
W = base(w); R = side(H+eta); S = ce(H-zeta)
OW = Fr(79, 200); lb(O, W, OW, 'OW')
AW = Fr(9, 10); lb(A, W, AW, 'AW>=9/10')
AWu = Fr(91, 100); assert sq(A, W) <= AWu**2            # |AW| <= 91/100
WD = Fr(43, 100); lb(W, D, WD, 'WD')
RE = Fr(467, 1000); lb(R, E, RE, 'RE')
DS = Fr(103, 200); lb(D, S, DS, 'DS')
OS_ = Fr(29, 100); lb(O, S, OS_, 'OS')
FS = Fr(97, 200); lb(F, S, FS, 'FS')
FR = Fr(107, 200); lb(F, R, FR, 'FR')
SR = Fr(121, 250); lb(S, R, SR, 'SR')
CR = Fr(43, 50); lb(C, R, CR, 'CR')
eq(B, R, H+eta, 'BR'); eq(R, D, eta, 'RD'); eq(A, R, H-eta, 'AR')
eq(S, E, zeta, 'SE'); eq(C, S, H-zeta, 'CS'); eq(A, S, H+zeta, 'AS')
eq(B, W, w, 'BW'); eq(C, W, 1-w, 'CW')
out = {}
out['C1'] = lin(OW + 1 - w, -4, '35 C1')                                   # |OW|+|WC| >= 4y
out['C2'] = lin(1 - w - 1 + AW, 2-4, '35 C2', True)                        # 2y+|CW| > L-|AW|
out['C3a'] = lin(OW + w - lam, -2, '35 C3a')                               # |OW|+w >= 2y+lam
out['C3b'] = lin(w + WD - H - lam, 0, '35 C3b')
out['C3c'] = lin(H + WD - 1 + AW, 2-4, '35 C3c', True)                     # 2y+1/2+|DW| > L-|AW|
out['sW'] = lin(1 - 1 + AW, 1-4, '35 sigmaW<1+y', True)                    # L-|AW| < 1+y
out['sW0'] = lin(1 - AWu, 4, '35 sigmaW>=0')
out['C4'] = lin(2*eta + H, -2, '35 C4')                                    # 2y+1+2eta >= U
out['C4a'] = lin(1, -3, '35 R1 R before B', True)
out['C5'] = lin(lam + eta + RE, -2, '35 C5')
out['C5d'] = lin(H + RE - eta, -2, '35 C5d', True)                         # 2y+1+|ER| > U+eta
out['C6'] = lin(lam + DS + zeta, -2, '35 C6')
out['C7'] = lin(H + lam + 2*zeta, -2, '35 C7', True)
out['C9'] = lin(1 - eta, -3, '35 C9', True)                                # y+3/2 > U+eta
out['81'] = lin(OS_ + (H-zeta) + H + FR - H - eta, -4, '35 [1]', True)
out['82'] = lin(OS_ + FS + H, -4, '35 [2]')
out['83'] = lin((H-zeta) + FS - 1, 2-1, '35 [3]')
out['84'] = lin(FS + (H-zeta), 1-4, '35 [4]')
out['85'] = lin(H + FS + SR - H - eta, 2-4, '35 [5]', True)
out['86'] = lin(H + (H-zeta) + SR - H - eta, 1-4, '35 [6]', True)
out['87'] = lin(H + FR + SR - H + zeta, 2-4, '35 [7]', True)
out['88'] = lin(H + CR + SR - H + zeta, 1-4, '35 [8]', True)
out['RF'] = lin(-1, 2+3+Fr(3, 2)-1, '35 C,R,F')                            # 2y+h+h/2 >= 1+y
print('assertions passed:', n)
print('Lemma 3.5 margins:', {k: round(v, 4) for k, v in out.items()})
# --- extra: Lemma 3.5 remaining bounds, and the squared distances quoted in the report ---
SB = Fr(43, 50); lb(S, B, SB, 'SB')
lin(OS_ + SB + 1 - H, -4, '35 R1 S before B', True)
lin(SB + DS + H - H, 2-4, '35 R1 S between B,D', True)
lin(Fr(1, 10) - 1 + AW, 0, '35 sW + |AW| >= L')            # s_W = 4y+1/10
lin(1 - w - Fr(1, 10), 2-4, '35 R2 W after C > s_W', True)
lin(H + WD - Fr(1, 10), 2-4, '35 R1 W after D > s_W', True)
lin(1 - Fr(1, 10), 1-4, '35 s_W < 1+y', True)
lin(Fr(3, 2) - Fr(23, 40), 2-4, '35 R1 at A > sigma_R', True)
lin(H - Fr(23, 40), 5-4, '35 R2 at A (C,F,A) > sigma_R', True)
lin(Fr(3, 2) - Fr(23, 40), 1-4, '35 R2 at A (F,C,A) > sigma_R', True)
print('sq:', {k: str(v) for k, v in dict(OW=sq(O, W), AW=sq(A, W), WD=sq(W, D), RE=sq(R, E), DS=sq(D, S),
      OS=sq(O, S), FS=sq(F, S), FR=sq(F, R), SR=sq(S, R), CR=sq(C, R), SB=sq(S, B), PE=sq(P, E)).items()})
# --- the two numerical slips of the source ---------------------------------------
P3 = side(Fr(3, 10)); assert sq(O, P3) == Fr(37, 300) and sq(O, P3) <= Fr(3512, 10000)**2
assert Fr(3512, 10000) + Fr(3, 10) + 1 < H + 4*YLO          # O-P-B-F-E shorter than U (Lemma 3.4)
X = base(Fr(2363, 10000)); R5 = side(H + Fr(1, 20))
assert sq(O, X) <= Fr(391, 1000)**2 and sq(R5, E) <= Fr(477, 1000)**2
assert Fr(391, 1000) + Fr(2363, 10000) + H + Fr(1, 20) + Fr(477, 1000) < H + 4*YLO   # Lemma 3.5
assert Fr(391, 1000) + Fr(2363, 10000) + H < Fr(113155, 100000)                       # t_D can be < 1.13155
# --- reflections on the marked points (rho' uses sqrt3: (a,b) -> (a/2 + 3b/2, a/2 - b/2)) ---
rho = lambda p: (1 - p[0], p[1])
rhop = lambda p: (p[0]/2 + 3*p[1]/2, p[0]/2 - p[1]/2)
assert [rho(M[k]) for k in 'ABCDEF'] == [M[k] for k in 'ACBEDF'] and rho(O) == O
assert [rhop(M[k]) for k in 'ABCDEF'] == [M[k] for k in 'CBAFED'] and rhop(O) == O
for p in (P, Q, W, R, S): assert rho(rho(p)) == p and rhop(rhop(p)) == p
perm = lambda f, s: ''.join({M[k]: k for k in M}[f(M[c])] for c in s)
assert perm(rhop, 'ABCDEF') == 'CBAFED' and perm(rho, 'ABCDEF') == 'ACBEDF'
assert perm(rho, 'CBAFED') == 'BCAFDE' and perm(rhop, 'ACBEDF') == 'CABEFD' and perm(rhop, 'BCAFDE') == 'BACDFE'
print('total assertions passed:', n, '+ slips and symmetry checks')
# --- Lemmas 3.2 and 3.4' with the line-distance bounds h, h/2 (the version in the report) ---
YL, YH = Fr(1, 4), Fr(7, 24)                    # the existing Lean bound y33_bounds
assert YL**2 < Fr(1, 12) < YH**2
def lin2(alpha, beta, name, strict=False):
    global n; n += 1
    v = min(alpha + beta*YL, alpha + beta*YH)
    assert (v > 0) if strict else (v >= 0), (name, float(v))
h2, h2half = Fr(3, 4), Fr(3, 16)                # h^2 and (h/2)^2
assert sq(P, C) >= h2 and sq(P, F) >= h2half and sq(P, E) >= h2half
assert sq(Q, B) >= h2 and sq(Q, F) >= h2half
assert sq(C, R) >= h2 and sq(O, R) >= Fr(1, 12) and sq(S, B) >= h2
lin2(Fr(7, 6), -4, '5/3 >= U')
lin2(Fr(1, 3), -H, '32/34: 2y+1/3+h/2+1/2 >= U')
lin2(Fr(1, 6), -H, '32/34: 2y+1/2+h/2+1/6 >= U')
lin2(Fr(1, 3), -1, '32: 1/3+h+1/2 >= U ; 34: 1/3+h >= 4y')
lin2(-H, Fr(5, 2), '32: 2y+h+h/2 >= U')
lin2(0, 1, '34: 2y+1/2+h/2+h/2 > U', True)
lin2(Fr(5, 6), -1, '34: 1/3+h+1 > U', True)
lin2(0, Fr(5, 2), '34: 2y+h+h/2+1/2 > U', True)
lin2(Fr(1, 3), -1, '34: 1/3+1/3+h > sigma', True)
lin2(Fr(2, 3), -2, '34: 2y+1 > sigma', True)
lin2(Fr(1, 3), 1, '34: 2y+h+2/3 > sigma', True)
lin2(Fr(2, 3), -2, 'sigma < 1+2y', True)
lin2(1, -2, '1+2y >= 4y')
lin2(1, -3, '1+y >= 4y ; 2+y >= L')
# sixteen assignments (4.6) and Lemma 3.6
lin2(0, 1, 'R1 C,D,E: 2y+h+1/2 > U', True)
lin2(1, -3, 'R1 B,D,F,E: 1+y+1/2 > U', True)
lin2(0, 1, '36: 2y+h+1/2 > U', True)
print('all checks passed; total counted assertions:', n)
```
