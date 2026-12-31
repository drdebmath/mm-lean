# Repair of the triangle lower bound, Lemma 3.3

## 0. Verdict

**Lemma 3.3 is true with the hypotheses inherited from Theorem 3.2.** The false local delay assertion identified in `triangle-two-f2f-lower-port.md` is unnecessary. A correct replacement uses the global evacuation bound to force coverage of `BC` before `1 + y`, obtains a common point of two closed traces on `BF`, and charges the distance of a useful information-transfer point from the **line** `AB`. It does not assume that either robot explores a contiguous boundary interval, that a closest unvisited point exists, or that every boundary point precedes `A` in the discovery order.

The proof below covers both orders `C,F,E` and `F,C,E`, including arbitrary detours and revisits. The conclusion remains exactly

\[
L=1+4y=1+2/\sqrt3.
\]

Confidence: high in this mathematical repair, following the case and causal checks below; **not Lean-verified**. This report does not discharge W7: the other cases of Theorem 3.2, notably Lemma 3.2, remain separate obligations in the existing port. No Lean file was changed and no build was run.

## 1. Model, statement, and role in Theorem 3.2

There are two deterministic robots of speed at most one, starting at the centroid `O` of a unit equilateral triangle. An exit is an arbitrary boundary point. Robots learn its location by visiting it or receiving information face to face. Evacuation time is the time by which both robots have reached that exit. All trajectories and all counterfactual exit placements belong to the same algorithm. A bound for one selected trajectory prefix is insufficient.

Use the following coordinates and constants throughout this report:

\[
\begin{gathered}
B=(0,0),\quad C=(1,0),\quad A=(1/2,\sqrt3/2),\quad O=(1/2,y),\\
D=(1/4,\sqrt3/4),\quad E=(3/4,\sqrt3/4),\quad F=(1/2,0),\\
y=\sqrt3/6,\qquad h=3y,\qquad x_0=2y,\\
L=1+4y,\quad U=1/2+4y,\quad \tau=1+y.
\end{gathered}
\]

`D,E,F` are the midpoints of `AB,AC,BC`. Write `|PQ|` for Euclidean distance.

Here is the precise embedded form of Lemma 3.3. Choose an exit run `I_A` in which the last of the six marked points `{A,B,C,D,E,F}` to be discovered is `A`. Ties can be ordered arbitrarily. Let `t_P` be the first discovery time of a marked point, and suppose:

* `t_B,t_C,t_D,t_F ≤ t_E ≤ t_A`;
* robot `R1` is at `C,F,E` at their respective first discovery times, and `R2` is at `B,D` at theirs;
* `1+y ≤ t_E < U`.

Then the algorithm's worst-case evacuation time is at least `L`. The words “visits” in the lemma concern these assigned discoveries by time `t_E`, not arbitrary visits after evacuation. The proof does not require that the other robot never revisits an assigned point.

Theorem 3.2 assumes a global worst-case bound `T<L`. Its fifth-discovery argument yields `1+y ≤ t_5<U`. In Case 3, the fifth point is a midpoint `E` and the sixth is a vertex `A`. The branch in which `R1` discovers `C,F,E` and `R2` discovers `B,D` is precisely Lemma 3.3. Proving that these hypotheses contradict `T<L` therefore supplies exactly the conclusion used by the theorem, with no weakened constant or stronger initial-trajectory assumption.

For the formal interface, use

```
V : FaceToFaceLower.VertexRuns {p : E // TriangleExit p} 2
V.v = (fun p => p.val)
V.c = triangleCentroid
```

and the **same** `V.T` for every exit. Its `speed`, `start`, `causal`, and `reach` fields suffice. In particular, the proof uses only distance estimates for arbitrary robot positions; it does not require adding a field that keeps trajectories inside the triangle.

## 2. Literature

The local PDFs were read with `pdftotext`, including the relevant proofs and related-work sections. Online searches checked arXiv, DBLP, Google Scholar, Semantic Scholar, the journal record, and possible corrections/forward references through 6 November 2026.

| Source | Model and result | Relevance to this repair |
|---|---|---|
| Chuangpishit–Mehrabi–Narayanan–Opatrny, [OPODIS 2017 paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.OPODIS.2017.11), local `Chuangpishit2020Triangles.opodis2017.pdf` | Two face-to-face robots, centroid start, arbitrary boundary exit; lower bound `L`. | Its Lemma 6 has the older, shorter argument for this branch. It does not justify the required exclusion of an information transfer after both relevant discoveries. |
| Same authors, [arXiv:1812.10162](https://arxiv.org/abs/1812.10162), local `Chuangpishit2020Triangles.pdf`, §§2, 3.1, pp. 7–10 | Theorem 3.2 and Lemma 3.3 in the numbering used by W7. | Exact source of the disputed assertion. The extended proof adds the interior-meeting case. This report replaces that proof, retaining the lemma's conclusion. |
| Same authors, [Computational Geometry 89 (2020), 101624](https://doi.org/10.1016/j.comgeo.2020.101624) | Journal version of the face-to-face triangle/square results. | The journal uses consecutive numbering: the target is Lemma 6 under Theorem 3. The accessible text retains the coverage/meeting argument; the numbering difference is not a different result. |
| Bagheri–Narayanan–Opatrny, [arXiv:1908.07315](https://arxiv.org/abs/1908.07315), local `Bagheri2019Triangles.pdf`, §3.3, especially Lemma 3.12 | Centroid start; communication range `r`; lower bound `L-r`, specialising to face-to-face at `r=0`. | Direct follow-up. Its proof uses a related claim about coverage of `BF`, followed by contiguous-coverage and infinitesimal-point reasoning. It is not an independent justification of the steps repaired here. No positive-range claim is proved in this report. |
| Georgiou–Jang, [arXiv:2209.08544](https://arxiv.org/abs/2209.08544), local file named `Georgiou2026Triangle.pdf`, abstract and §2 | Two **wireless** robots, general non-obtuse triangles, starts on the perimeter. | Cites the face-to-face work but changes both communication and starts. It does not resolve this lemma. The local filename does not determine the paper's date: the inspected PDF is the 2022 preprint. |

No separate published repair was located. That is a limited search verdict, not a novelty claim. Google Scholar and the Semantic Scholar search page were inaccessible through the web tool; the Semantic Scholar link from arXiv returned HTTP 429. Consequently a complete forward-citation audit was not possible. The source and the directly relevant follow-up were accessible locally. The proof below is independent of the disputed coverage inferences in both papers.

## 3. Method: causal comparison and elementary geometry

### 3.1 A reference run and counterfactual discoveries

Use `I_A` as the reference run. For an arbitrary boundary point `p`, write `F_p` for its first discovery **in its own exit run**, namely `V.F p`. For the six marked points, `F_P=t_P`: `earlier_discovery_on_last_run` justifies their first visits in `I_A`, since `F_P≤F_A`. This avoids assuming identical behaviour on different inputs after an exit has been found.

The existing `two_unvisited_lower` gives

\[
\min(F_p,F_q)+|pq|\le T. \tag{1}
\]

If `I_A` has visited neither `A` nor `p` through time `s≥0`, then `F_A>s` and `F_p>s`. For otherwise agreement through the earlier discovery (`V.agree`) transfers an own-run discovery of `p` to `I_A`. Thus (1) gives `s+|Ap|≤T`. This is the precise run-to-run form of Observation 3.1 needed below.

For `p∈BC`, `|Ap|≥h`, and

\[
L-|Ap|\le\tau\le t_E\le F_A.
\]

Under `T<L`, equation (1) and agreement imply that `p` is visited in `I_A` **strictly before** `L-|Ap|`, in particular before `τ`. Indeed, if `F_p≥L-|Ap|`, both own-run discoveries would be at least that time, contradicting (1). This is where the global hypothesis forces coverage. It does not assert coverage of `BC` at `t_D`.

For causal comparisons we repeatedly use the following consequence of the existing `divergence_before_visit`. If a robot reaches `P` in the reference run at time `t`, and

\[
t<F_A+|AP|,\qquad t<F_q+|qP|,
\]

then its paths in runs `I_A` and `I_q` agree throughout `[0,t]`. A divergence at any earlier time would violate one of these inequalities. Whenever we subsequently use a visit to the exit after `t`, an earlier visit is separately excluded by its own-run first-discovery time and the speed bound. No “remain at the exit forever” assumption is needed.

### 3.2 Geometry used in the proof

Parametrise the relevant sides by

\[
p(x)=(x,0)\quad(0\le x\le1/2),\qquad q(u)=uA\quad(0\le u\le1),
\]

and put

\[
r(x)=|Op(x)|=\sqrt{(1/2-x)^2+y^2},\qquad
d(M)=|hM_0-M_1/2|.
\]

Here `d(M)` is distance to the complete line `AB`, not to a selected contact point or necessarily to the segment. The following inequalities hold, even when `M` is outside the triangle:

\[
\begin{aligned}
r(x)&\ge y,& r(x)+x&\le y+1/2,& r(x)+x/2&\le x_0, \tag{2}\\
|p(x)q(u)|&\ge u-x/2, &|p(x)q(u)|&\ge h/2\quad(u\ge1/2), \tag{3}\\
|q(u)M|&\ge d(M),&& |CM|+d(M)\ge h. \tag{4}
\end{aligned}
\]

The middle bound in (2) follows by the path `O–F–p(x)`. For the last one, convexity of distance gives

`r(x) ≤ (1-2x)|OB|+2x|OF| = x_0(1-x)`;

since `x_0>1/2`, this is at most `x_0-x/2`. The first bound in (3) is projection onto the unit vector `BA`; the second uses the height `hu` of `q(u)` above `BC`. Equations (4) follow by projection onto the unit normal `(h,-1/2)` to `AB`.

Other distances used below are

\[
|BD|=|CE|=|CF|=|FE|=|AE|=1/2,\quad |CD|=|BE|=h.
\]

Every point on `AB` is at distance at least `y` from `O`, at least `h` from `C`, and at least `h/2` from `E`. Every point on `BC` is at distance at least `h/2` from `D`; every point on `CE` is at distance at least `h/2` from `F` and at least `1/2` from `D`.

## 4. Result and full proof

Assume throughout this section that a solver has a common deadline `T<L` and the hypotheses of §1. We obtain a contradiction.

### 4.1 First reduce to `B` before `D`

If `R2` discovers `D` before `B`, then `t_B≥y+1/2`. At the reference visit of `R1` to `E`, the two possible causal cones for runs `I_A,I_B` are excluded:

\[
F_A+|AE|\ge t_E+1/2>t_E,\qquad
t_B+|BE|\ge1/2+4y>t_E.
\]

Consequently `R1` also reaches `E` at `t_E` in `I_B`. It cannot have visited `B` earlier in that run, since then the speed bound and the own-run first discovery `t_B` would imply `t_E≥t_B+h`. Hence it must still reach `B` afterwards, and

\[
T\ge t_E+h\ge1+y+h=L,
\]

a contradiction. We may therefore assume `t_B<t_D`. In particular,

\[
t_D\ge x_0+1/2. \tag{5}
\]

### 4.2 The order `C,F,E`: a fixed witness replaces the limiting argument

Suppose `t_C<t_F`. Set

\[
P=C+\tfrac13(A-C)=(5/6,\sqrt3/6),\qquad
s=L-|AP|=1/3+4y.
\]

Then `|OP|=|CP|=1/3`, `|AP|=2/3`, and `P∈CE`. Also

\[
t_E\ge |OC|+|CF|+|FE|=1+2y>s.
\]

Thus `A` is unvisited through `s`. We show that neither robot can visit `P` by `s`.

For `R1`:

* A visit to `P` before `C` would give `t_E≥1/3+1/3+1/2+1/2=5/3>U`.
* A visit between `C` and `F` would give `t_E≥2y+1/3+h/2+1/2>U`.
* A visit after `F` would occur no earlier than `2y+1/2+h/2>s`.

For `R2`:

* A visit before `B` would give `t_E≥|OP|+|PB|+|BD|≥y+h+1/2=U`.
* A visit between `B` and `D` would give `t_E≥x_0+h+1/2>U`.
* A visit after `D` would occur no earlier than `x_0+1/2+|DP|≥1+2y>s`.

All comparisons are strict where required: `5/3>U` is equivalent to `sqrt(3)<7/4`; the last comparisons use `y<1/3`. These cases include visits after `E`, since `t_E>s`.

Both `A` and `P` are therefore unvisited through `s` in `I_A`. Section 3.1 gives `T≥s+|AP|=L`, a contradiction. No infimum or unvisited endpoint is needed for this order.

### 4.3 The order `F,C,E`: force early base coverage

It remains to consider `t_F<t_C`. Then

\[
t_C\ge y+1/2. \tag{6}
\]

Compare runs `I_A,I_C` on `R2` through its reference visit to `D`. The `A` cone cannot reach that visit, since `F_A+|AD|≥t_E+1/2>t_D`. The `C` cone cannot reach it either, since

\[
t_C+|CD|\ge y+1/2+h=U>t_D.
\]

The paths agree through `t_D`. In `I_C`, a visit to `C` before `D` would itself force `t_D≥t_C+h`, also impossible. Hence `R2` must still go from `D` to `C`, giving

\[
t_D+h\le T<L,\qquad t_D<\tau. \tag{7}
\]

By §3.1 the whole segment `BC` is covered before `τ`. Consider only `BF`. A visit by `R1` to a point of `BF` at or after `t_C` would take until at least

`t_C+1/2 ≥ τ`.

A visit by `R2` to any base point at or after `t_D` would take until at least

`t_D+h/2 ≥ x_0+1/2+h/2 > τ`.

Thus `BF` is covered by the union of the following two **closed** sets:

\[
K_1=BF\cap R1([0,t_C]),\qquad K_2=BF\cap R2([0,t_D]).
\]

They are compact by the speed-bound continuity. `F∈K_1` and `B∈K_2`; connectedness of the segment `BF` implies `K_1∩K_2≠∅`. Choose

\[
p=p(x)\in K_1\cap K_2,\qquad0\le x\le1/2.
\]

In particular, for actual visit times `s_p≤t_C` and `s'_p≤t_D`,

\[
R1(s_p)=R2(s'_p)=p,\qquad t_C\ge r(x)+1-x. \tag{8}
\]

This shared point is the needed replacement for a contiguous partition of `BC`. No claim is made about which other base points occur between these visits.

### 4.4 A useful common information point after `D`

In `I_C`, let `v≤T` be a time at which `R2` reaches `C`. Apply `Cone.agree_or_cone` to `R2` in `I_A,I_C` through `v`.

The paths cannot agree throughout: then the reference `R2` would visit both `A` and `C` by `T`, after its visit to `D`. A visit to `C` before `D` is already excluded above, and `A` cannot precede `D` because `F_A≥t_E≥t_D`. Either order of visits to `A,C` after `D` costs at least `3/2`; (5) would give `T≥x_0+2>L`.

Therefore there is a time `m≤v` and a common position `M` through which both paths agree, with a discovery cone reaching `M`. The `A` cone is impossible: together with the remaining path in `I_C` it would give

`T ≥ F_A+|AM|+|MC| ≥ t_E+1 ≥ 2+y > L`.

The `C` cone supplies

\[
b=|CM|,\qquad t_C+b\le m,\qquad m+b\le T. \tag{9}
\]

Also `m>t_D`: otherwise the reference continuation from `M` to `D` would give `t_D≥t_C+|CM|+|MD|≥t_C+h`, contrary to §4.3. Put `d=d(M)`. From (4) and (9),

\[
b+d\ge h,\qquad t_C+2b\le T. \tag{10}
\]

`M` need not be an actual meeting of the two **reference** trajectories. It is a common position at the onset of possible causal divergence on `R2`, justified by the already proved cone lemma. This is sufficient for every path-length estimate that follows.

### 4.5 Maximum progress on `AB` and a path-length charge

The reference `R2` cannot have visited `A` by `m`: such a visit followed by its common position `M` and the remaining distance to `C` would give `T≥F_A+1>L`.

Among all its visits to `AB` through time `m`, choose one with maximum coordinate `u`, so the point is `q=q(u)`. This maximum exists by compactness of the time/segment incidence set. The visit to `D` gives

\[
1/2\le u<1. \tag{11}
\]

Let `s_q≤m` be a visit attaining this maximum. Then `R2` has not visited any `q(w)` with `w>u` by `m`. We claim

\[
m\ge r(x)+x+u+d. \tag{12}
\]

Here is the complete ordering check, using a chosen visit `s'_p≤t_D` from §4.3:

| Order | Disjoint path portions giving a lower bound for `m` | Why it implies (12) |
|---|---|---|
| `s_q≤t_B` | `O–q–B–D–M`: at least `y+u+1/2+d` | `r(x)+x≤y+1/2`. |
| `s'_p≤t_B≤s_q` | `O–p–B–q–M`: at least `r(x)+x+u+d` | Direct. |
| `t_B≤s'_p≤s_q` | `O–B–p–q–M`: at least `x_0+x+|pq|+d` | `|pq|≥u-x/2` and `r(x)+x/2≤x_0`. |
| `t_B≤s_q≤s'_p` | `O–B–q–p–D–M`: at least `x_0+u+h/2+d` | Discard `|pD|≥0`; `x_0+h/2≥y+1/2≥r(x)+x`. |

Non-strict orderings cover ties; distinct-point ties cannot occur on one unit-speed trajectory. In the last row the final charge `d` is on `D–M`, not on `p–M`. Thus no distance-to-line charge is assigned to a point off `AB`.

Combining (8), (12), and `r(x)≥y` gives

\[
m+t_C\ge1+2y+u+d. \tag{13}
\]

This replaces the paper's unproved lower bounds for `t_B,t_C` derived from contiguous boundary segments. It includes boundary exploration performed by `R2` after `B`, and includes maximum progress on `AB` performed before `D`.

### 4.6 Produce two genuinely unvisited points at the required time

Equations (9), (10), and (13) imply two useful estimates:

\[
t_C>u+y, \tag{14}
\]

because `T+t_C≥1+2y+u+(b+d)≥1+5y+u` and `T<L`; and

\[
\begin{aligned}
m+d+1-u
&\ge2+2y+2d-t_C\\
&\ge2+2y+2(d+b)-T\\
&\ge2L-T>L. \tag{15}
\end{aligned}
\]

Set `δ_0=1/2-3y/2>0`, and choose an ordinary positive real number

\[
0<\varepsilon<\min\{1-u,\ L-T,\ \delta_0\}.
\]

Let

\[
Q=q(u+\varepsilon),\qquad s=L-|AQ|=4y+u+\varepsilon.
\]

Then `Q` is an actual boundary point strictly beyond all the reference `R2`'s visits on `AB` through `m`. Equation (15) and `ε<L-T` give `m+d>s`. Both `Q` and `A` are unvisited by `R2` through `m`, and their distance from `M` is at least `d`. Therefore neither is visited by `R2` through `s`.

For `R1`, first note that it cannot visit **any** point `Z∈AB` through `t_E`. A visit before `C` gives

`t_E ≥ |OZ|+|ZC|+|CE| ≥ y+h+1/2=U`.

A visit between `C` and `E` gives

`t_E ≥ t_C+|CZ|+|ZE| ≥ (y+1/2)+h+h/2>U`.

After `E`, its earliest possible visit to `Q` is at least

\[
t_E+|EQ|\ge t_C+1/2+h/2
>u+1/2+5y/2
>u+4y+\varepsilon=s, \tag{16}
\]

where the last inequality is exactly `ε<δ_0`. Its earliest possible visit to `A` is at least `t_C+1>u+y+1>s`, since `ε<δ_0<1-3y`.

Thus **both `A` and `Q` are unvisited by both robots through `s` in the reference run**. Section 3.1 now gives

\[
T\ge s+|AQ|=L,
\]

the final contradiction.

This proves Lemma 3.3. In particular, the argument does not apply Observation 3.1 to a point on `DA` merely because `A` was the last marked point: it proves that `A` is still unvisited at the specific later time `s`. That additional check is essential.

### 4.7 Consequence for Theorem 3.2

The lemma's statement needs no change once its inherited discovery-order and time-range hypotheses are made explicit. The invalid intermediate claim should be replaced by §§4.3–4.6, and the “similar argument” for `C,F,E` can be replaced by §4.2.

The proof gives the same `L≤T` in precisely the branch in which Theorem 3.2 invokes Lemma 3.3. Hence this repair causes **no weakening** of that theorem's bound. It does not rely on Lemma 3.2, so that lemma's unresolved infimum/trajectory issue is not imported into this branch. The other branches still require their own complete reconstruction before W7 can be marked proved.

## 5. Exact Lean interface and dependency order

All names below are **proposed**, except the explicitly identified existing lemmas. Signatures describe the obligations to implement, not declarations already checked by Lean. Work in namespace `MobilityMatters.Survey.EvacuationRows.TriangleTwoLower`, with the same opens as the existing file and `E := EuclideanSpace ℝ (Fin 2)`.

### 5.1 Coordinate and setup declarations

The report's relabelling must be explicit:

```
abbrev Boundary33 := {p : E // TriangleExit p}
noncomputable def l33A : E := triangleC
def l33B : E := triangleA
def l33C : E := triangleB
noncomputable def l33D : E := !₂[1/4, Real.sqrt 3/4]
noncomputable def l33E : E := paperF
noncomputable def l33F : E := !₂[1/2, 0]
noncomputable def y33 : ℝ := Real.sqrt 3/6
noncomputable def h33 : ℝ := 3*y33
noncomputable def L33 : ℝ := 1+4*y33
noncomputable def U33 : ℝ := 1/2+4*y33
noncomputable def tau33 : ℝ := 1+y33
noncomputable def base33 (x : ℝ) : E := !₂[x, 0]
noncomputable def side33 (u : ℝ) : E := u • l33A
noncomputable def ce33 (z : ℝ) : E := (1-z) • l33C + z • l33A
noncomputable def radius33 (x : ℝ) : ℝ := dist triangleCentroid (base33 x)
noncomputable def lineDistance33 (M : E) : ℝ := |h33*M 0 - M 1/2|
```

In the existing file `paperF=(3/4,sqrt(3)/4)`, so it equals **this report's `E`**, not this report's `F`. That is a relabelling of the triangle; do not use `paperF` as the base midpoint in this proof. Provide `Boundary33` constants `a33,b33,c33,d33,e33,f33` with these values, using proved boundary membership.

Use the following setup, with `0,1 : Fin 2` representing `R1,R2`:

```
def Hit33 (V : VertexRuns Boundary33 2) (i : Fin 2) (p : Boundary33) : Prop :=
  V.run a33 i (V.F p) = p.val

structure MidpointVertex33 (V : VertexRuns Boundary33 2) : Prop where
  exits : V.v = (fun p => p.val)
  centroid : V.c = triangleCentroid
  b_le : V.F b33 ≤ V.F e33
  c_le : V.F c33 ≤ V.F e33
  d_le : V.F d33 ≤ V.F e33
  f_le : V.F f33 ≤ V.F e33
  e_le : V.F e33 ≤ V.F a33
  e_lower : 1+y33 ≤ V.F e33
  e_upper : V.F e33 < U33
  hitE : Hit33 V 0 e33

structure Case33 (V : VertexRuns Boundary33 2) : Prop extends MidpointVertex33 V where
  hitB : Hit33 V 1 b33
  hitD : Hit33 V 1 d33
  hitC : Hit33 V 0 c33
  hitF : Hit33 V 0 f33
```

Every time denoted `t_P` below is literally `V.F p33`; every reference position is literally `V.run a33 i t`. The order assertions are allowed to be non-strict except when distinct points on the same robot force strictness.

### 5.2 Lemmas to implement, in dependency order

1. **`lemma33_geometry`** (split into small lemmas in code). Prove all coordinate identities and inequalities in §3.2, `L33=1+2/Real.sqrt 3`, `0<1/2-3*y33/2`, and boundary membership of `base33 x` for `x∈[0,1]`, `side33 u` for `u∈[0,1]`, and `ce33 z` for `z∈[0,1]`. Essential quantified signatures are:

   ```
   x ∈ Set.Icc (0:ℝ) (1/2) →
     y33 ≤ radius33 x ∧
     radius33 x+x ≤ y33+1/2 ∧
     radius33 x+x/2 ≤ 2*y33

   ∀ x u, u-x/2 ≤ dist (base33 x) (side33 u)
   ∀ M u, lineDistance33 M ≤ dist (side33 u) M
   ∀ M, h33 ≤ dist l33C M + lineDistance33 M
   ```

   Include the fixed witness `ce33 (1/3)`: its distances to `O,C,A` are `1/3,1/3,2/3`. Use `dist_pt`, `sqrt3_sq`, `le_dist_of_sq`, projection, and convexity; no numerical minimisation is needed.

2. **`unvisited_reference_to_own`**, generic over the existing `VertexRuns`:

   ```
   (V : VertexRuns ι k) (a p : ι) {s : ℝ}
   (hs : 0 ≤ s) (ha : s ≤ V.F a)
   (hp : ∀ i t, 0 ≤ t → t ≤ s → V.run a i t ≠ V.v p) :
   s ≤ V.F p
   ```

   Use `V.F_spec` and `V.agree`. Then **`two_unvisited_on_reference`** has the conclusion

   ```
   s + dist (V.v a) (V.v p) ≤ V.T
   ```

   under `hs` and the analogous non-visitation hypotheses for both `a,p` in reference run `a`. Derive `s≤V.F a` from `V.F_spec`, apply this transfer, then existing `two_unvisited_lower`.

3. **`agree_through_visit_of_cone_gaps`**, a direct corollary of existing `divergence_before_visit`: with that lemma's speed/start/first-discovery/causal data, `γa i t=P`, `0≤t`, `t<Fa+dist va P`, and `t<Fb+dist vb P`, conclude

   ```
   ∀ s, 0 ≤ s → s ≤ t → γa i s = γb i s
   ```

4. **`lemma33_B_before_D`**:

   ```
   (V : VertexRuns Boundary33 2) (H : Case33 V)
   (hT : V.T < L33) : V.F b33 < V.F d33
   ```

   This is §4.1; check the earlier-exit-visit exclusion before applying `V.reach` and `V.gap`.

5. **`lemma33_C_before_F_impossible`**:

   ```
   (V : VertexRuns Boundary33 2) (H : Case33 V)
   (hT : V.T < L33) (hBD : V.F b33 < V.F d33)
   (hCF : V.F c33 < V.F f33) : False
   ```

   Implement §4.2 with the fixed boundary point `ce33 (1/3)` and lemma 2. This order needs no approximate-minimiser lemma.

6. **`lemma33_base_covered_before_tau`**:

   ```
   (V : VertexRuns Boundary33 2) (H : MidpointVertex33 V)
   (hT : V.T < L33) :
   ∀ x ∈ Set.Icc (0:ℝ) 1,
     ∃ i t, 0 ≤ t ∧ t < tau33 ∧ V.run a33 i t = base33 x
   ```

   Use existing `two_unvisited_lower` and `earlier_discovery_on_last_run` for the arbitrary boundary index, as in §3.1. A stronger useful version replaces `tau33` by `L33-dist l33A (base33 x)`.

7. **`lemma33_C_run_at_D`** and **`lemma33_D_before_tau`**, under `V,H,hT,hBD,hFC` where `hFC : V.F f33 < V.F c33`:

   ```
   (∀ s, 0 ≤ s → s ≤ V.F d33 →
     V.run a33 1 s = V.run c33 1 s)

   V.F d33 + h33 ≤ V.T ∧ V.F d33 < tau33
   ```

   Their proofs are §4.3, using lemma 3. Also record `1/2+y33 ≤ V.F c33` and `2*y33+1/2 ≤ V.F d33` from the assigned visits and order.

8. **`lemma33_shared_base_point`**, with the same hypotheses:

   ```
   ∃ x ∈ Set.Icc (0:ℝ) (1/2),
     ∃ s₁ ∈ Set.Icc (0:ℝ) (V.F c33),
     ∃ s₂ ∈ Set.Icc (0:ℝ) (V.F d33),
       V.run a33 0 s₁ = base33 x ∧ V.run a33 1 s₂ = base33 x
   ```

   Use compact images of closed time intervals, lemma 6, the two late-visit exclusions in §4.3, and connectedness of `[0,1/2]`. This is a shared trace point, not an assertion that both traces are intervals. Also derive `radius33 x+1-x ≤ V.F c33` for that chosen visit.

9. **`lemma33_R1_avoids_AB_through_E`**, under `V,H,hT,hFC`:

   ```
   ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ s,
     0 ≤ s → s ≤ V.F e33 → V.run a33 0 s ≠ side33 u
   ```

   This is the before/after-`C` calculation in §4.6, using `e_upper` and geometry. It is not a consequence of opacity or a trajectory restriction.

10. **`lemma33_useful_C_divergence`**, under `V,H,hT,hBD,hFC`:

    ```
    ∃ m M, V.F d33 < m ∧
      V.run a33 1 m = M ∧ V.run c33 1 m = M ∧
      (∀ s, 0 ≤ s → s ≤ m → V.run a33 1 s = V.run c33 1 s) ∧
      V.F c33 + dist l33C M ≤ m ∧ m + dist M l33C ≤ V.T
    ```

    Use existing `Cone.agree_or_cone`, `V.reach`, and lemma 7, with the agreement and `A`-cone branches excluded exactly as in §4.4. This replaces a proposed lemma asserting an actual meeting in the reference run.

11. **`lemma33_max_AB_before`**, for a useful `m,M` from lemma 10:

    ```
    ∃ u ∈ Set.Icc (1/2:ℝ) 1, u < 1 ∧
      (∃ s ∈ Set.Icc (0:ℝ) m, V.run a33 1 s = side33 u) ∧
      (∀ w ∈ Set.Icc (0:ℝ) 1, ∀ s,
        0 ≤ s → s ≤ m → V.run a33 1 s = side33 w → w ≤ u)
    ```

    Use a compact maximum over `(s,u)∈[0,m]×[0,1]` satisfying the position equality. `D` gives nonemptiness. `m+dist M C≤T` and `F_A≥t_E` exclude `A` before `m`, hence give the strict endpoint `u<1`.

12. **`lemma33_path_charge`**, a purely single-trajectory lemma:

    ```
    {γ : ℝ → E} (hspeed : SpeedBounded 1 γ)
    (hstart : γ 0 = triangleCentroid)
    {x u b d s q m : ℝ} {M : E}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2))
    (hu : u ∈ Set.Icc (1/2:ℝ) 1)
    (hb : 0 ≤ b) (hbd : b ≤ d) (hdm : d ≤ m)
    (hs : 0 ≤ s) (hsd : s ≤ d)
    (hq : 0 ≤ q) (hqm : q ≤ m)
    (hitB : γ b = l33B) (hitD : γ d = l33D)
    (hitP : γ s = base33 x) (hitQ : γ q = side33 u)
    (hitM : γ m = M) :
    radius33 x + x + u + lineDistance33 M ≤ m
    ```

    Prove the four orderings in §4.5 using disjoint speed-bound intervals. No maximum-progress hypothesis is needed for this metric lemma. Combining it with lemma 8 gives **`lemma33_combined_charge`**:

    ```
    1+2*y33+u+lineDistance33 M ≤ m+V.F c33
    ```

13. **`lemma33_detour_arithmetic`**, pure real arithmetic with `c=V.F c33`, `b=dist l33C M`, and `d=lineDistance33 M`:

    ```
    {m c u b d T : ℝ}
    (hT : T < L33)
    (hcharge : 1+2*y33+u+d ≤ m+c)
    (hnews : c+b ≤ m) (htail : m+b ≤ T)
    (hheight : h33 ≤ b+d) :
    u+y33 < c ∧ 2*L33-T ≤ m+d+1-u
    ```

    This is (14)–(15); it is linear arithmetic after unfolding constants.

14. **`lemma33_two_unvisited_witness`**, under `V,H,hT,hFC`, useful `m,M`, maximum progress `u`, and the combined charge:

    ```
    ∃ ε s, 0 < ε ∧ u+ε < 1 ∧
      s = L33-dist l33A (side33 (u+ε)) ∧ 0 ≤ s ∧
      (∀ i t, 0 ≤ t → t ≤ s → V.run a33 i t ≠ l33A) ∧
      (∀ i t, 0 ≤ t → t ≤ s →
        V.run a33 i t ≠ side33 (u+ε))
    ```

    Choose `ε` below `1-u`, `L33-V.T`, and `1/2-3*y33/2`; use lemmas 9, 11, 13 and the speed bound. This explicitly proves the reference run has not discovered `A` at the later time `s`.

15. **`lemma33_F_before_C_impossible`**, under `V,H,hT,hBD,hFC`, conclude `False` from lemma 14 and `two_unvisited_on_reference` at the actual boundary index for `side33 (u+ε)`.

16. **`lemma33_lower`**, the replacement for the paper lemma:

    ```
    (V : VertexRuns Boundary33 2) (H : Case33 V) : L33 ≤ V.T
    ```

    Assume the strict opposite, apply lemma 4, split the distinct first visits of `C,F`, and apply lemma 5 or 15. No premise saying that `BC` is covered at `t_D` should occur in its interface.

### 5.3 Remaining W7 dependencies after this repair

These are still required; this report has not proved them. With `Hit33` and `MidpointVertex33` as above, the other Case-3 lemmas have precise interfaces:

```
lemma32_lower (V) (H : MidpointVertex33 V)
  (hB : Hit33 V 1 b33) (hD : Hit33 V 1 d33) (hF : Hit33 V 1 f33)
  (hC : Hit33 V 0 c33) : L33 ≤ V.T

lemma34_lower (V) (H : MidpointVertex33 V)
  (hB : Hit33 V 0 b33) (hF : Hit33 V 0 f33)
  (hC : Hit33 V 1 c33) (hD : Hit33 V 1 d33) : L33 ≤ V.T

lemma35_lower (V) (H : MidpointVertex33 V)
  (hB : Hit33 V 0 b33) (hD : Hit33 V 0 d33)
  (hC : Hit33 V 1 c33) (hF : Hit33 V 1 f33) : L33 ≤ V.T

lemma36_lower (V) (H : MidpointVertex33 V)
  (hB : Hit33 V 0 b33) (hC : Hit33 V 1 c33)
  (hF : Hit33 V 1 f33) (hD : Hit33 V 1 d33) : L33 ≤ V.T
```

Next: select a last-discovery run for the six-point restriction of `V` using existing `finite_last_discovery`; prove the fifth-discovery pigeonhole/order bound using existing `three_visits_time`; handle Theorem 3.2 Cases 1 and 2 and the remaining Case-3 assignments, including ties and triangle/robot relabellings. Triangle symmetries must act on the **whole boundary-indexed family** of runs, not only on the six distinguished positions.

The exact final mathematical premise to supply is already the premise of existing `triangle_two_row_of_boundary_lower`:

```
∀ {k : ℕ} (V : VertexRuns {p : E // TriangleExit p} k),
  k = 2 → V.v = (fun p => p.val) → V.c = triangleCentroid →
    1 + 2 / Real.sqrt 3 ≤ V.T
```

After proving it, invoke `triangle_two_row_of_boundary_lower`. Existing `triangle_boundary_runs` supplies the run data from an arbitrary solver. Existing `triangle_two_tour` and `triangle_two_smaller_cost` supply the same-model non-vacuity witnesses. They do not discharge the unproved mathematical premise.

## 6. Checks and caveats

* Read `AGENTS.md`, the W7 report, `TriangleTwoLower.lean`, the `VertexRuns` interface in `FaceToFaceLower.lean`, the relevant `Cone.lean` statements, and the existing triangle coordinates.
* Checked both `C/F` orders and the `B/D` reduction. The four path-charge orderings are exhaustive and their time portions do not overlap. The only uses of compact extrema concern **visited** closed traces, not complements of traces.
* Checked the transfer to counterfactual exit runs through `V.agree`, `divergence_before_visit`, and `agree_or_cone`. No arbitrary reference-run continuation after an earlier exit discovery is presumed to be a no-exit trajectory.
* Checked the actual time at which `A` is still unvisited for every application of Observation 3.1. The final witness has an ordinary positive `ε`; no infinitesimal is used.
* The proof allows repeated visits, tied first discoveries by different robots, and motion after a robot has once reached an exit. It uses no unproved boundary-contiguity claim or trajectory-domain field.
* A short standard-library Python calculation in the project's `.venv` checked 13 squared distances exactly with `fractions.Fraction`, representing points as `(a,b*sqrt(3))`. It checked `BD,CE,CF,FE,AE,CD,BE,OC,OP,CP,AP,FP,DP`, including the fixed witness `P`. It also checked the rational enclosure `3/2<sqrt(3)<7/4` through squared rational comparisons and the constant inequalities it implies. All assertions passed. This checks coordinate arithmetic, not the causal or topological proof.
* The new report passed a whitespace inspection. No numerical search, simulation, large experiment, or Lean build was run. The proof is not machine-verified; the existing W7 checks remain checks of its existing lemmas only.

The existing prefix counterexample remains a valid counterexample to the paper's local delay sentence. It does not satisfy the global conditions proved necessary here, and therefore does not contradict this repaired lemma. This report establishes the conditional branch mathematically; an independent referee and Lean implementation remain useful verification steps.

## 7. What remains open for this task and for W7

The requested design question is resolved: Lemma 3.3 survives, with the complete replacement proof and interfaces above; its branch retains `1+2/sqrt(3)`. The Lean implementation of these new lemmas is not part of this report. W7 still needs the other geometric/causal cases listed in §5.3 before it proves the generated lower-bound row. No tracker, script, existing Lean file, survey entry, or commit was changed by this task.
