module

public import MobilityMatters.Formalization.Framework.MetricPatrolQuantities
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Fault-tolerant patrolling of a metric graph (task #57, step 2a, 16 Nov 2026)

New, additive model (APPROVAL #57, decisions D3 and the CORRECTION on points, 15 Nov 2026) for
the graph bounds of [Czyzowicz2017Patrolmen] (Algorithmica 79 (2017) 925-940): §1.1, pp. 926-927
(the model), Lemma 1 p. 932, Theorem 3 p. 933, Corollary 1 p. 934.  The generated
`model_graph_faulty` (`Survey/Patrolling/Models/GraphFaulty.lean`) is a planar point set with a
fault-blind idle time and is **not changed** (D7); this file is beside it.

**Correction pass of 16 Nov 2026 (FOLLOW-UP #57).**  (1) `tourStrategy_solves`: for every team
`k`, the tour strategy (all robots follow one closed walk through every edge, `exists_covering_walk`)
meets the goal on **every** instance it admits, so the algorithms the lower-bound rows' `RNeedsAt`
ranges over exist and the rows are not true by vacuity.  Its declared idle time,
`(2m + 1)·|E|` for a walk of `m` edges, is a crude bound, not the paper's `(f+1)CPT(G)/k`.
(2) `triangleInstance k`: an Eulerian instance (`triangleInstance_eulerian`) of the rows' domain for
every `k ≥ 2`.

**Revision of 16 Nov 2026 (review of task #57, verdict reject).**  The first version admitted the
one-vertex graph without edges.  Its domain `D_G` is empty, so no strategy for `k ≥ 1` robots
existed for it, and since a `Strategy` gives a trajectory in **every** instance, every strategy had
team `0` and no strategy admitted any instance (`admits` pins the team `k ≥ 1`).  The instance now
carries an edge (`edge_nonempty`): the paper's robots walk in "the domain (the union of edges)"
`D_G` (§1.1, p. 927), and a trajectory `π_i : [0, ∞) → D_G` of a robot needs that domain to be
non-empty.  The non-vacuity is now proved: `sweepStrategy_admits` (every instance is admitted by a
strategy with its own team) and `witness_admitted_solves` (a strategy for the paper's `k = 2`,
`f = 1` is admitted by, and meets the goal on, a concrete instance of the rows' domain).

**The paper's model (§1.1).**  A connected geometric graph `G` with edge lengths `w(e) > 0`; `k`
robots move along the edges (the domain `D_G`, the union of the edges), each with a continuous
trajectory `π_i : [0, ∞) → D_G` of speed at most `1`, so that within `[t₁, t₂]` a robot travels a
distance at most `t₂ - t₁`.  Up to `f ≤ k - 1` robots are faulty; the adversary, knowing the
strategy, picks the faulty set `F` (`|F| ≤ f`), a point `p` and a time `t ≥ 0`.  The idleness of
the strategy is the supremum of the `T` such that no reliable robot visits `p` during `[t, t + T]`.

**This model.**
* Instance (`Instance`): a finite connected simple graph on `Fin n` **with at least one edge**, a
  positive length on each edge, a team `k ≥ 1` and a fault budget `f` with `f + 1 ≤ k` (D3).
  Loops and parallel edges are not modelled (the library's graphs are `SimpleGraph`s).
* Points (`Pt`): a point on the edge `{u, v}` at the fraction `t ∈ [0, 1]` of its length from
  `u`.  This representation is **not canonical** (`(u, v, t)` and `(v, u, 1 - t)` are the same
  point, and a vertex has a representation on each incident edge), so no statement compares
  representations: positions are compared by the **path metric** `pdist`, and a robot visits a
  point when its distance to it is `0` (CORRECTION on points).  `pdist` is `0` between the
  representations of one point (`pdist_self`, `pdist_eq_zero_of_swap`, `pdist_eq_zero_of_atVertex`)
  and symmetric (`pdist_comm`).
* `pdist` is the shortest-path distance in the metric graph: along the common edge when the two
  points share one, or out of an endpoint of each point's edge through the weighted vertex
  distance `vdist` (the least length of a walk between two vertices).
* A strategy (`Strategy`) fixes its team `k`, a trajectory of each robot in every instance, and a
  declared idle time `bound` on every instance.  It admits the instances with its team.
* It meets the goal on `w` (`Patrols`) when its robots are `1`-Lipschitz for `pdist` on
  `[0, ∞)` (unit maximal speed) and every point `p` is visited, in every window `[s, s + bound]`
  with `s ≥ 0`, by at least `f + 1` **distinct** robots.  This is the paper's fault-tolerant
  idleness: if at most `f` robots visit `p` in the window, the adversary makes all of them faulty;
  if `f + 1` do, one of them is reliable (Lemma 1's argument, p. 932).
* `goal` is the task without the declared bound (the strategy's team is the instance's and it
  patrols within **some** idle time), and `Solves` is the task within the declared bound: the
  convention of the composed search engine (`Assemble/Search/Compose.lean`, `modelOf`).
* The real measure (`cost`) is the declared idle time.  The natural measure `time` is its ceiling,
  as in `modelOf` (`time alg w := Nat.ceil (R.measure …)`); no row of this model reads `time`.

**Quantities** (`metricQuantities`, genuine values, not defaults): `|E|` is the sum of the edge
lengths; `CPT(G)` is the least length of a closed walk traversing every edge; `f` is the
instance's budget; `eulerian` is the existence of an Eulerian circuit (Mathlib's
`SimpleGraph.Walk.IsEulerian`).

**Not set.** `realParam` keeps its default: no row of this model reads it, and the quantities the
rows read are in `metricQuantities`.  `colours` and `bits` are `0` (the paper does not measure
them).

| definition / check | status |
|---|---|
| `Instance`, `Pt`, `vdist`, `pdist`, `Strategy`, `Patrols` | DEFINED |
| `edgesLength`, `cptLength`, `Eulerian` | DEFINED |
| `model_graph_faulty_metric`, `metricQuantities` | DEFINED |
| `vdist_nonneg`, `vdist_self`, `vdist_comm`, `pdist_nonneg`, `pdist_le_viaVertices` | PROVED |
| `pdist_self`, `pdist_comm`, `pdist_eq_zero_of_swap`, `pdist_eq_zero_of_atVertex` | PROVED |
| `Pt.nonempty`, `sweepStrategy_admits` (every instance is admitted by some strategy) | PROVED |
| `witness_admitted_solves` (`k = 2`, `f = 1`: admitted, in the rows' domain, goal met, cost `2π`) | PROVED |
| `exists_admitted_in_domain` (every strategy with `k ≥ 2` admits an instance of the rows' domain) | PROVED |
| `exists_covering_walk` (a closed walk through every edge), `tour_lipschitz`, `tour_visits` | PROVED |
| `tourStrategy_solves` (for every team `k`, a strategy meets the goal on **every** instance it admits: full non-vacuity of `RNeedsAt`) | PROVED |
| `triangleInstance`, `triangleInstance_eulerian` (an Eulerian instance of the rows' domain for every `k ≥ 2`) | PROVED |
| triangle inequality of `pdist` | NOT STATED (not read by any row) |
-/

namespace MobilityMatters.Assemble.Patrolling.MetricGraph

open MobilityMatters.Formalization

noncomputable section

open Classical

/-- **An instance of fault-tolerant graph patrolling** [Czyzowicz2017Patrolmen, §1.1, p. 926]:
a finite connected graph on `Fin n` with at least one edge and positive edge lengths, a team of
`k ≥ 1` robots and a fault budget `f ≤ k - 1`.  The edge: the robots walk in the domain `D_G`,
"the union of edges" (p. 927), which a trajectory needs to be non-empty. -/
structure Instance where
  /-- the number of vertices -/
  n : ℕ
  /-- the graph -/
  G : SimpleGraph (Fin n)
  /-- the graph is connected -/
  connected : G.Connected
  /-- the graph has an edge: the domain `D_G`, the union of the edges, is not empty -/
  edge_nonempty : G.edgeSet.Nonempty
  /-- the length `w(e)` of each edge (read only on the edges of `G`) -/
  len : Sym2 (Fin n) → ℝ
  /-- every edge has a positive length -/
  len_pos : ∀ e ∈ G.edgeSet, 0 < len e
  /-- the number of robots -/
  k : ℕ
  /-- at least one robot -/
  one_le_k : 1 ≤ k
  /-- the fault budget: at most `f` robots are faulty -/
  f : ℕ
  /-- `f ≤ k - 1` -/
  f_lt_k : f + 1 ≤ k

/-- **A point of the metric graph**, represented as the point of the edge `{u, v}` at the
fraction `t` of its length from `u`.  Not canonical: compare points with `pdist`. -/
structure Pt (w : Instance) where
  /-- one endpoint of the edge -/
  u : Fin w.n
  /-- the other endpoint of the edge -/
  v : Fin w.n
  /-- `{u, v}` is an edge -/
  adj : w.G.Adj u v
  /-- the fraction of the edge's length from `u` -/
  t : ℝ
  /-- `0 ≤ t ≤ 1` -/
  t_mem : t ∈ Set.Icc (0 : ℝ) 1

/-- The length of a walk: the sum of the lengths of its edges (with multiplicity). -/
def walkLength (w : Instance) {a b : Fin w.n} (c : w.G.Walk a b) : ℝ :=
  (c.edges.map w.len).sum

/-- **The weighted distance between two vertices**: the least length of a walk between them. -/
def vdist (w : Instance) (a b : Fin w.n) : ℝ :=
  sInf {L : ℝ | ∃ c : w.G.Walk a b, walkLength w c = L}

/-- The length of the edge of a point. -/
def Pt.edgeLen {w : Instance} (p : Pt w) : ℝ := w.len s(p.u, p.v)

/-- The distance from a point to the endpoint `u` of its edge, along the edge. -/
def Pt.offU {w : Instance} (p : Pt w) : ℝ := p.t * p.edgeLen

/-- The distance from a point to the endpoint `v` of its edge, along the edge. -/
def Pt.offV {w : Instance} (p : Pt w) : ℝ := (1 - p.t) * p.edgeLen

/-- The length of the shortest route from `p` to `q` that leaves `p`'s edge at an endpoint and
enters `q`'s edge at an endpoint. -/
def viaVertices {w : Instance} (p q : Pt w) : ℝ :=
  min (min (p.offU + vdist w p.u q.u + q.offU) (p.offU + vdist w p.u q.v + q.offV))
    (min (p.offV + vdist w p.v q.u + q.offU) (p.offV + vdist w p.v q.v + q.offV))

/-- **The path metric of the metric graph**: the shortest-path distance between two points.
When the two points lie on the same edge (in either orientation), the direct route along it is
also a candidate. -/
def pdist {w : Instance} (p q : Pt w) : ℝ :=
  if p.u = q.u ∧ p.v = q.v then min (|p.t - q.t| * p.edgeLen) (viaVertices p q)
  else if p.u = q.v ∧ p.v = q.u then min (|p.t - (1 - q.t)| * p.edgeLen) (viaVertices p q)
  else viaVertices p q

/-- **A patrolling strategy**: its team `k`, the trajectory of each robot in each instance (read
on `[0, ∞)`), and the idle time it declares on each instance. -/
structure Strategy where
  /-- the team the strategy is built for -/
  k : ℕ
  /-- the position of robot `i` at time `t` in the instance -/
  traj : (w : Instance) → Fin k → ℝ → Pt w
  /-- the declared idle time on the instance -/
  bound : Instance → ℝ

/-- **Robot `i` visits the point `p` during `[s, s + T]`**: at some time of the window its
distance to `p` is `0`. -/
def Visits (alg : Strategy) (w : Instance) (i : Fin alg.k) (p : Pt w) (s T : ℝ) : Prop :=
  ∃ t : ℝ, s ≤ t ∧ t ≤ s + T ∧ pdist (alg.traj w i t) p = 0

/-- **The strategy patrols the instance with fault-tolerant idle time `T`**
[Czyzowicz2017Patrolmen, §1.1, p. 927]: every robot moves at speed at most `1` (it is
`1`-Lipschitz for the path metric on `[0, ∞)`), and every point is visited in every window
`[s, s + T]`, `s ≥ 0`, by at least `f + 1` distinct robots -- so that whichever `f` robots the
adversary makes faulty, a reliable robot visits the point in the window. -/
def Patrols (alg : Strategy) (w : Instance) (T : ℝ) : Prop :=
  (∀ i : Fin alg.k, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → pdist (alg.traj w i s) (alg.traj w i t) ≤ |s - t|) ∧
  ∀ p : Pt w, ∀ s : ℝ, 0 ≤ s →
    w.f + 1 ≤ (Finset.univ.filter (fun i : Fin alg.k => Visits alg w i p s T)).card

/-- `|E|`: the total length of the edges. -/
def edgesLength (w : Instance) : ℝ := ∑ e ∈ w.G.edgeFinset, w.len e

/-- `CPT(G)`: the length of a Chinese postman tour, the least length of a closed walk that
traverses every edge [Czyzowicz2017Patrolmen, §1.1, p. 927]. -/
def cptLength (w : Instance) : ℝ :=
  sInf {L : ℝ | ∃ (a : Fin w.n) (c : w.G.Walk a a),
    (∀ e ∈ w.G.edgeSet, e ∈ c.edges) ∧ walkLength w c = L}

/-- The graph is **Eulerian**: it has a closed walk traversing every edge exactly once. -/
def Eulerian (w : Instance) : Prop :=
  ∃ (a : Fin w.n) (c : w.G.Walk a a), c.IsEulerian

/-- **The metric model of the variant `graph_faulty`** (task #57, D3), beside the generated
`model_graph_faulty`: instances are metric graphs with a fault budget, strategies are teams of
unit-speed trajectories, the goal is fault-tolerant patrolling (`goal`: with the instance's team,
within some idle time; `Solves`: within the declared idle time), and the real measure is that idle
time.  The assumptions are the variant's literal list
(`Claims.patrolling.assumptions_graph_faulty`; the `rfl` check is in the preview file). -/
def model_graph_faulty_metric : Model where
  assumptions := [("faults", "crash"), ("movement", "two-way"), ("speeds", "equal")]
  World := Instance
  Algo := Strategy
  goal alg w := alg.k = w.k ∧ ∃ T : ℝ, Patrols alg w T
  Solves alg w := Patrols alg w (alg.bound w)
  team w := w.k
  size w := w.n
  edges w := w.G.edgeFinset.card
  degree w := w.G.maxDegree
  agents alg := alg.k
  colours _ := 0
  bits _ _ := 0
  time alg w := ⌈alg.bound w⌉₊
  cost alg w := alg.bound w
  admits alg w := alg.k = w.k
  teamAt _ w := w.k

/-- **The genuine quantities of the metric model**: `|E|`, `CPT(G)`, the fault budget and the
Eulerian class of the instance. -/
def metricQuantities : MetricPatrolQuantities model_graph_faulty_metric where
  edgesLength := edgesLength
  cptLength := cptLength
  faultBudget w := w.f
  eulerian := Eulerian

/-! ## The path metric: non-negative, zero between representations of a point, symmetric -/

/-- A walk has a non-negative length. -/
theorem walkLength_nonneg (w : Instance) {a b : Fin w.n} (c : w.G.Walk a b) :
    0 ≤ walkLength w c := by
  unfold walkLength
  refine List.sum_nonneg ?_
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact (w.len_pos e (c.edges_subset_edgeSet he)).le

/-- The reversed walk has the same length. -/
theorem walkLength_reverse (w : Instance) {a b : Fin w.n} (c : w.G.Walk a b) :
    walkLength w c.reverse = walkLength w c := by
  simp [walkLength, SimpleGraph.Walk.edges_reverse, List.sum_reverse]

theorem vdist_nonneg (w : Instance) (a b : Fin w.n) : 0 ≤ vdist w a b := by
  refine Real.sInf_nonneg ?_
  rintro L ⟨c, rfl⟩
  exact walkLength_nonneg w c

theorem vdist_self (w : Instance) (a : Fin w.n) : vdist w a a = 0 := by
  refine le_antisymm ?_ (vdist_nonneg w a a)
  unfold vdist
  refine csInf_le ⟨0, ?_⟩ ⟨SimpleGraph.Walk.nil, ?_⟩
  · rintro L ⟨c, rfl⟩
    exact walkLength_nonneg w c
  · simp [walkLength]

theorem vdist_comm (w : Instance) (a b : Fin w.n) : vdist w a b = vdist w b a := by
  unfold vdist
  congr 1
  ext L
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.reverse, walkLength_reverse w c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c.reverse, walkLength_reverse w c⟩

theorem Pt.edgeLen_pos {w : Instance} (p : Pt w) : 0 < p.edgeLen :=
  w.len_pos s(p.u, p.v) ((SimpleGraph.mem_edgeSet _).2 p.adj)

theorem Pt.offU_nonneg {w : Instance} (p : Pt w) : 0 ≤ p.offU :=
  mul_nonneg p.t_mem.1 p.edgeLen_pos.le

theorem Pt.offV_nonneg {w : Instance} (p : Pt w) : 0 ≤ p.offV :=
  mul_nonneg (by linarith [p.t_mem.2]) p.edgeLen_pos.le

theorem viaVertices_nonneg {w : Instance} (p q : Pt w) : 0 ≤ viaVertices p q := by
  unfold viaVertices
  have h1 := p.offU_nonneg
  have h2 := p.offV_nonneg
  have h3 := q.offU_nonneg
  have h4 := q.offV_nonneg
  have h5 := vdist_nonneg w p.u q.u
  have h6 := vdist_nonneg w p.u q.v
  have h7 := vdist_nonneg w p.v q.u
  have h8 := vdist_nonneg w p.v q.v
  exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

/-- The route through the vertices bounds the distance. -/
theorem pdist_le_viaVertices {w : Instance} (p q : Pt w) : pdist p q ≤ viaVertices p q := by
  unfold pdist
  split_ifs
  · exact min_le_right _ _
  · exact min_le_right _ _
  · exact le_rfl

theorem pdist_nonneg {w : Instance} (p q : Pt w) : 0 ≤ pdist p q := by
  have hv := viaVertices_nonneg p q
  unfold pdist
  split_ifs
  · exact le_min (mul_nonneg (abs_nonneg _) p.edgeLen_pos.le) hv
  · exact le_min (mul_nonneg (abs_nonneg _) p.edgeLen_pos.le) hv
  · exact hv

/-- Two representations on the same edge, in the same orientation and at the same fraction, are at
distance `0`. -/
theorem pdist_eq_zero_of_direct {w : Instance} (q p : Pt w) (hu : q.u = p.u) (hv : q.v = p.v)
    (ht : q.t = p.t) : pdist q p = 0 := by
  unfold pdist
  rw [ite_eq_left (And.intro hu hv), ht, sub_self, abs_zero, zero_mul]
  exact min_eq_left (viaVertices_nonneg q p)

/-- On a common edge, in the same orientation, the distance is at most the direct route. -/
theorem pdist_le_of_same_edge {w : Instance} (q p : Pt w) (hu : q.u = p.u) (hv : q.v = p.v) :
    pdist q p ≤ |q.t - p.t| * q.edgeLen := by
  unfold pdist
  rw [ite_eq_left (And.intro hu hv)]
  exact min_le_left _ _

/-- **A point is at distance `0` from itself.** -/
theorem pdist_self {w : Instance} (p : Pt w) : pdist p p = 0 :=
  pdist_eq_zero_of_direct p p rfl rfl rfl

/-- **The two orientations of a point are at distance `0`**: `(u, v, t)` and `(v, u, 1 - t)`. -/
theorem pdist_eq_zero_of_swap {w : Instance} (q p : Pt w) (hu : q.u = p.v) (hv : q.v = p.u)
    (ht : q.t = 1 - p.t) : pdist q p = 0 := by
  unfold pdist
  by_cases h : q.u = p.u ∧ q.v = p.v
  · exact absurd (h.1.symm.trans hu) p.adj.ne
  · rw [ite_eq_right h, ite_eq_left (And.intro hu hv), ht, sub_self, abs_zero, zero_mul]
    exact min_eq_left (viaVertices_nonneg q p)

/-- The point `p` is (a representation of) the vertex `a`. -/
def Pt.AtVertex {w : Instance} (p : Pt w) (a : Fin w.n) : Prop :=
  (p.u = a ∧ p.t = 0) ∨ (p.v = a ∧ p.t = 1)

/-- **Two representations of one vertex are at distance `0`**, whichever incident edges carry
them. -/
theorem pdist_eq_zero_of_atVertex {w : Instance} {p q : Pt w} {a : Fin w.n}
    (hp : p.AtVertex a) (hq : q.AtVertex a) : pdist p q = 0 := by
  refine le_antisymm (le_trans (pdist_le_viaVertices p q) ?_) (pdist_nonneg p q)
  unfold viaVertices Pt.offU Pt.offV
  rcases hp with ⟨hpu, hpt⟩ | ⟨hpv, hpt⟩ <;> rcases hq with ⟨hqu, hqt⟩ | ⟨hqv, hqt⟩
  · refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
    rw [hpu, hqu, hpt, hqt, vdist_self]; simp
  · refine le_trans (min_le_left _ _) (le_trans (min_le_right _ _) ?_)
    rw [hpu, hqv, hpt, hqt, vdist_self]; simp
  · refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
    rw [hpv, hqu, hpt, hqt, vdist_self]; simp
  · refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
    rw [hpv, hqv, hpt, hqt, vdist_self]; simp

theorem viaVertices_comm {w : Instance} (p q : Pt w) : viaVertices p q = viaVertices q p := by
  unfold viaVertices
  rw [vdist_comm w q.u p.u, vdist_comm w q.u p.v, vdist_comm w q.v p.u, vdist_comm w q.v p.v]
  have e1 : q.offU + vdist w p.u q.u + p.offU = p.offU + vdist w p.u q.u + q.offU := by ring
  have e2 : q.offU + vdist w p.v q.u + p.offV = p.offV + vdist w p.v q.u + q.offU := by ring
  have e3 : q.offV + vdist w p.u q.v + p.offU = p.offU + vdist w p.u q.v + q.offV := by ring
  have e4 : q.offV + vdist w p.v q.v + p.offV = p.offV + vdist w p.v q.v + q.offV := by ring
  rw [e1, e2, e3, e4, min_min_min_comm]

/-- **The path metric is symmetric.** -/
theorem pdist_comm {w : Instance} (p q : Pt w) : pdist p q = pdist q p := by
  have hv := viaVertices_comm p q
  unfold pdist
  by_cases h1 : p.u = q.u ∧ p.v = q.v
  · have h1' : q.u = p.u ∧ q.v = p.v := ⟨h1.1.symm, h1.2.symm⟩
    have he : p.edgeLen = q.edgeLen := by
      unfold Pt.edgeLen
      rw [h1.1, h1.2]
    rw [ite_eq_left h1, ite_eq_left h1', hv, he, abs_sub_comm]
  · have h1' : ¬ (q.u = p.u ∧ q.v = p.v) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : p.u = q.v ∧ p.v = q.u
    · have h2' : q.u = p.v ∧ q.v = p.u := ⟨h2.2.symm, h2.1.symm⟩
      have he : p.edgeLen = q.edgeLen := by
        unfold Pt.edgeLen
        rw [h2.1, h2.2, Sym2.eq_swap]
      have ht : p.t - (1 - q.t) = q.t - (1 - p.t) := by ring
      rw [ite_eq_left h2, ite_eq_left h2', hv, he, ht]
    · have h2' : ¬ (q.u = p.v ∧ q.v = p.u) := fun h => h2 ⟨h.2.symm, h.1.symm⟩
      rw [ite_eq_right h2, ite_eq_right h2', hv]

/-! ## Non-vacuity: admitted strategies exist, and one meets the goal with the paper's `k` -/

/-- Every instance has an edge `{u, v}`. -/
theorem exists_adj (w : Instance) : ∃ u v : Fin w.n, w.G.Adj u v := by
  obtain ⟨e, he⟩ := w.edge_nonempty
  induction e using Sym2.ind with
  | h u v => exact ⟨u, v, (SimpleGraph.mem_edgeSet _).1 he⟩

/-- **Every instance has points**: the domain `D_G` is not empty. -/
theorem Pt.nonempty (w : Instance) : Nonempty (Pt w) := by
  obtain ⟨u, v, h⟩ := exists_adj w
  exact ⟨⟨u, v, h, 0, Set.left_mem_Icc.2 zero_le_one⟩⟩

/-- An endpoint of an edge of the instance, chosen once. -/
def edgeU (w : Instance) : Fin w.n := (exists_adj w).choose

/-- The other endpoint of that edge. -/
def edgeV (w : Instance) : Fin w.n := (exists_adj w).choose_spec.choose

theorem edge_adj (w : Instance) : w.G.Adj (edgeU w) (edgeV w) :=
  (exists_adj w).choose_spec.choose_spec

/-- The fraction of the sweep at time `t`: `(1 - cos t) / 2`, which runs over `[0, 1]` and back in
every period `2π`, at speed at most `1/2` (in fractions of the edge per unit of time). -/
def sweep (t : ℝ) : ℝ := (1 - Real.cos t) / 2

theorem sweep_mem (t : ℝ) : sweep t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sweep
  rw [Set.mem_Icc]
  constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]

/-- The sweep takes every value of `[0, 1]` in every window of length `2π`. -/
theorem exists_sweep_eq {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    ∃ t : ℝ, s ≤ t ∧ t ≤ s + 2 * Real.pi ∧ sweep t = τ := by
  have hy1 : -1 ≤ 1 - 2 * τ := by linarith [hτ.2]
  have hy2 : 1 - 2 * τ ≤ 1 := by linarith [hτ.1]
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = Real.arccos (1 - 2 * τ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈(s - a) / (2 * Real.pi)⌉ := ⟨_, rfl⟩
  have hm1 : (s - a) / (2 * Real.pi) ≤ m := by rw [hm]; exact Int.le_ceil _
  have hm2 : (m : ℝ) < (s - a) / (2 * Real.pi) + 1 := by rw [hm]; exact Int.ceil_lt_add_one _
  have hlo : s - a ≤ m * (2 * Real.pi) := (div_le_iff₀ hpi).1 hm1
  have hhi : (m : ℝ) * (2 * Real.pi) < s - a + 2 * Real.pi := by
    have h3 : (m : ℝ) - 1 < (s - a) / (2 * Real.pi) := by linarith
    have h4 := (lt_div_iff₀ hpi).1 h3
    rw [sub_mul, one_mul] at h4
    linarith
  refine ⟨a + m * (2 * Real.pi), by linarith, by linarith, ?_⟩
  unfold sweep
  rw [Real.cos_add_int_mul_two_pi, ha, Real.cos_arccos hy1 hy2]
  ring

/-- The sweep moves at most at half the speed of time. -/
theorem abs_sweep_sub_le (s t : ℝ) : |sweep s - sweep t| ≤ |s - t| := by
  have e : sweep s - sweep t = (Real.cos t - Real.cos s) / 2 := by unfold sweep; ring
  have h := Real.abs_cos_sub_cos_le t s
  rw [abs_sub_comm t s] at h
  rw [e, abs_div, abs_two]
  linarith [abs_nonneg (s - t)]

/-- The point of the chosen edge at the sweep's fraction at time `t`. -/
def sweepPt (w : Instance) (t : ℝ) : Pt w :=
  ⟨edgeU w, edgeV w, edge_adj w, sweep t, sweep_mem t⟩

/-- **The witness strategy** for a team of `k` robots: all robots sweep one edge of the instance
back and forth together; it declares the idle time `2π`. -/
def sweepStrategy (k : ℕ) : Strategy where
  k := k
  traj w _ t := sweepPt w t
  bound _ := 2 * Real.pi

/-- **Every instance is admitted by a strategy with its own team** (the review of 16 Nov 2026:
before the edge was required, no instance was admitted by any strategy). -/
theorem sweepStrategy_admits (w : Instance) :
    model_graph_faulty_metric.admits (sweepStrategy w.k) w :=
  rfl

/-- **The witness instance**: the two vertices of `Fin 2` joined by one edge of length `1`, with
the paper's `k = 2` robots and the largest budget `f = k - 1 = 1`. -/
def witnessInstance : Instance where
  n := 2
  G := ⊤
  connected := SimpleGraph.connected_top
  edge_nonempty := ⟨s(0, 1), by simp⟩
  len _ := 1
  len_pos _ _ := one_pos
  k := 2
  one_le_k := by norm_num
  f := 1
  f_lt_k := by norm_num

/-- **One edge, any team**: the two vertices of `Fin 2` joined by one edge of length `1`, with
`k` robots and the budget `f = k - 1`. -/
def oneEdgeInstance (k : ℕ) (hk : 1 ≤ k) : Instance where
  n := 2
  G := ⊤
  connected := SimpleGraph.connected_top
  edge_nonempty := ⟨s(0, 1), by simp⟩
  len _ := 1
  len_pos _ _ := one_pos
  k := k
  one_le_k := hk
  f := k - 1
  f_lt_k := by omega

/-- **Every strategy with a team `k ≥ 2` admits an instance of the graph-faulty rows' domain**
(`2 ≤ k`, `f + 1 ≤ k`): the domain clause `∃ w, M.admits alg w ∧ D w` of `RClaimAt` in the
upper-bound rows can be met for every team they quantify over. -/
theorem exists_admitted_in_domain (alg : Strategy) (hk : 2 ≤ alg.k) :
    ∃ w : Instance, model_graph_faulty_metric.admits alg w ∧
      (2 ≤ model_graph_faulty_metric.team w ∧
        metricQuantities.faultBudget w + 1 ≤ model_graph_faulty_metric.team w) := by
  refine ⟨oneEdgeInstance alg.k (by omega), rfl, ?_, ?_⟩
  · show 2 ≤ alg.k
    exact hk
  · show alg.k - 1 + 1 ≤ alg.k
    omega

theorem fin2_cases : ∀ a b c d : Fin 2, a ≠ b → c ≠ d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  decide

/-- **The witness strategy meets the goal on the witness instance**: the two robots are
`1`-Lipschitz for `pdist` (the edge has length `1`), and both visit every point of the edge in
every window of length `2π`, so `f + 1 = 2` distinct robots do. -/
theorem sweepStrategy_solves_witness :
    model_graph_faulty_metric.Solves (sweepStrategy 2) witnessInstance := by
  show Patrols (sweepStrategy 2) witnessInstance (2 * Real.pi)
  refine ⟨?_, ?_⟩
  · intro _ s t _ _
    show pdist (sweepPt witnessInstance s) (sweepPt witnessInstance t) ≤ |s - t|
    have h1 : pdist (sweepPt witnessInstance s) (sweepPt witnessInstance t) ≤
        |sweep s - sweep t| * 1 :=
      pdist_le_of_same_edge (sweepPt witnessInstance s) (sweepPt witnessInstance t) rfl rfl
    rw [mul_one] at h1
    exact le_trans h1 (abs_sweep_sub_le s t)
  · intro p s _
    have hall : ∀ i : Fin 2, Visits (sweepStrategy 2) witnessInstance i p s (2 * Real.pi) := by
      intro i
      rcases fin2_cases (edgeU witnessInstance) (edgeV witnessInstance) p.u p.v
          (edge_adj witnessInstance).ne p.adj.ne with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · obtain ⟨t, hs, ht, hsw⟩ := exists_sweep_eq p.t_mem s
        exact ⟨t, hs, ht, pdist_eq_zero_of_direct (sweepPt witnessInstance t) p hu hv hsw⟩
      · have hmem : 1 - p.t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [p.t_mem.2], by linarith [p.t_mem.1]⟩
        obtain ⟨t, hs, ht, hsw⟩ := exists_sweep_eq hmem s
        exact ⟨t, hs, ht, pdist_eq_zero_of_swap (sweepPt witnessInstance t) p hu hv hsw⟩
    have hfilter : (Finset.univ.filter
        (fun i : Fin 2 => Visits (sweepStrategy 2) witnessInstance i p s (2 * Real.pi))) =
        Finset.univ :=
      Finset.filter_true_of_mem (fun i _ => hall i)
    show witnessInstance.f + 1 ≤ (Finset.univ.filter
        (fun i : Fin 2 => Visits (sweepStrategy 2) witnessInstance i p s (2 * Real.pi))).card
    rw [hfilter, Finset.card_univ, Fintype.card_fin]
    show (1 : ℕ) + 1 ≤ 2
    norm_num

/-- **The admission and goal witness** (review of task #57, 16 Nov 2026): a strategy for the
paper's team `k = 2` is admitted by the witness instance, the instance is in the domain of the
graph-faulty rows (`2 ≤ k`, `f + 1 ≤ k`, here with `f = 1`), the strategy meets the goal there,
and its real measure is `2π`.  So the set of admitted, solving strategies that the lower-bound
rows quantify over is not empty on the rows' domain, and the strategies the upper-bound rows ask
for are not excluded by the model.  (It is **not** a strategy that meets the goal on **every**
instance of its team: that is Theorem 3's upper bound, a row of its own, STATED ONLY.) -/
theorem witness_admitted_solves :
    model_graph_faulty_metric.admits (sweepStrategy 2) witnessInstance ∧
      (2 ≤ model_graph_faulty_metric.team witnessInstance ∧
        metricQuantities.faultBudget witnessInstance + 1 ≤
          model_graph_faulty_metric.team witnessInstance) ∧
      model_graph_faulty_metric.Solves (sweepStrategy 2) witnessInstance ∧
      model_graph_faulty_metric.cost (sweepStrategy 2) witnessInstance = 2 * Real.pi :=
  ⟨rfl, ⟨show (2 : ℕ) ≤ 2 by norm_num, show (1 : ℕ) + 1 ≤ 2 by norm_num⟩,
    sweepStrategy_solves_witness, rfl⟩

/-! ## Full non-vacuity: a strategy meeting the goal on every instance of its team (16 Nov 2026)

FOLLOW-UP #57 (1): all robots follow, together, one closed walk through every edge of the
instance (it exists by connectedness, `exists_covering_walk`), one edge per slot of length `|E|`
(at least every edge's length, so the robots are `1`-Lipschitz for `pdist`). Every point lies on
an edge of the walk, so it is visited in every window of `(2m + 1)` slots, `m` the walk's length,
by all `k ≥ f + 1` robots. -/

theorem vdist_le_walkLength (w : Instance) {a b : Fin w.n} (c : w.G.Walk a b) :
    vdist w a b ≤ walkLength w c :=
  csInf_le ⟨0, by rintro L ⟨c', rfl⟩; exact walkLength_nonneg w c'⟩ ⟨c, rfl⟩

theorem walkLength_append (w : Instance) {a b d : Fin w.n} (p : w.G.Walk a b) (q : w.G.Walk b d) :
    walkLength w (p.append q) = walkLength w p + walkLength w q := by
  simp [walkLength, SimpleGraph.Walk.edges_append]

/-- Every connected instance has a closed walk through every edge. -/
theorem exists_covering_walk (w : Instance) (a : Fin w.n) :
    ∃ c : w.G.Walk a a, ∀ e ∈ w.G.edgeSet, e ∈ c.edges := by
  have key : ∀ L : List (Sym2 (Fin w.n)), (∀ e ∈ L, e ∈ w.G.edgeSet) →
      ∃ c : w.G.Walk a a, ∀ e ∈ L, e ∈ c.edges := by
    intro L
    induction L with
    | nil => intro _; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | cons e L ih =>
      intro hL
      obtain ⟨c, hc⟩ := ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))
      have he := hL e List.mem_cons_self
      induction e using Sym2.ind with
      | h x y =>
        have hxy : w.G.Adj x y := (SimpleGraph.mem_edgeSet _).1 he
        obtain ⟨p⟩ := w.connected.preconnected a x
        obtain ⟨q⟩ := w.connected.preconnected y a
        refine ⟨c.append (p.append (SimpleGraph.Walk.cons hxy q)), ?_⟩
        intro e' he'
        simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, List.mem_append,
          List.mem_cons]
        rcases List.mem_cons.1 he' with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (hc e' h)
  obtain ⟨c, hc⟩ := key w.G.edgeFinset.toList (fun e he => by simpa using he)
  exact ⟨c, fun e he => hc e (by simpa using he)⟩

/-- The closed walk the tour follows. -/
def tourWalk (w : Instance) : w.G.Walk (edgeU w) (edgeU w) :=
  (exists_covering_walk w (edgeU w)).choose

theorem tourWalk_covers (w : Instance) : ∀ e ∈ w.G.edgeSet, e ∈ (tourWalk w).edges :=
  (exists_covering_walk w (edgeU w)).choose_spec

/-- The number of edges of the tour. -/
def tourLen (w : Instance) : ℕ := (tourWalk w).length

theorem tourLen_pos (w : Instance) : 0 < tourLen w := by
  have h := tourWalk_covers w _ ((SimpleGraph.mem_edgeSet _).2 (edge_adj w))
  unfold tourLen
  rcases hl : (tourWalk w).length with _ | _
  · have h0 : (tourWalk w).edges = [] :=
      List.eq_nil_of_length_eq_zero (by rw [SimpleGraph.Walk.length_edges, hl])
    rw [h0] at h; simp at h
  · omega

/-- The `j`-th vertex of the periodic tour. -/
def tourVert (w : Instance) (j : ℕ) : Fin w.n := (tourWalk w).getVert (j % tourLen w)

theorem tourVert_succ (w : Instance) (j : ℕ) :
    tourVert w (j + 1) = (tourWalk w).getVert (j % tourLen w + 1) := by
  have hm := tourLen_pos w
  have hr := Nat.mod_lt j hm
  have hd := Nat.mod_add_div j (tourLen w)
  unfold tourVert
  by_cases h : j % tourLen w + 1 < tourLen w
  · have e : j + 1 = (j % tourLen w + 1) + tourLen w * (j / tourLen w) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · have he : j % tourLen w + 1 = tourLen w := by omega
    have e : j + 1 = tourLen w * (j / tourLen w + 1) := by rw [Nat.mul_add]; omega
    rw [e, Nat.mul_mod_right, he, SimpleGraph.Walk.getVert_zero]
    exact (SimpleGraph.Walk.getVert_length _).symm

theorem tourVert_adj (w : Instance) (j : ℕ) : w.G.Adj (tourVert w j) (tourVert w (j + 1)) := by
  rw [tourVert_succ]
  exact (tourWalk w).adj_getVert_succ (Nat.mod_lt j (tourLen_pos w))

/-- The length of one slot of the tour: `|E|`, at least the length of every edge. -/
def slot (w : Instance) : ℝ := edgesLength w

theorem len_le_slot (w : Instance) {e : Sym2 (Fin w.n)} (he : e ∈ w.G.edgeSet) :
    w.len e ≤ slot w := by
  unfold slot edgesLength
  exact Finset.single_le_sum (f := w.len) (fun e' he' => (w.len_pos e'
    ((SimpleGraph.mem_edgeFinset).1 he')).le) ((SimpleGraph.mem_edgeFinset).2 he)

theorem slot_pos (w : Instance) : 0 < slot w :=
  lt_of_lt_of_le (w.len_pos _ ((SimpleGraph.mem_edgeSet _).2 (edge_adj w)))
    (len_le_slot w ((SimpleGraph.mem_edgeSet _).2 (edge_adj w)))

theorem Pt.edgeLen_le_slot {w : Instance} (p : Pt w) : p.edgeLen ≤ slot w :=
  len_le_slot w ((SimpleGraph.mem_edgeSet _).2 p.adj)

/-- The slot of the tour at time `t`. -/
def tourIdx (w : Instance) (t : ℝ) : ℕ := ⌊t / slot w⌋₊

/-- The fraction of its slot's edge the tour has covered at time `t`. -/
def tourFrac (w : Instance) (t : ℝ) : ℝ := max 0 (t / slot w - tourIdx w t)

theorem tourFrac_mem (w : Instance) (t : ℝ) : tourFrac w t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  by_cases h : 0 ≤ t / slot w
  · have := Nat.lt_floor_add_one (t / slot w)
    unfold tourIdx; linarith
  · unfold tourIdx; rw [Nat.floor_eq_zero.2 (by linarith)]; push_cast; linarith

theorem tourFrac_eq (w : Instance) {t : ℝ} (ht : 0 ≤ t) :
    tourFrac w t = t / slot w - tourIdx w t :=
  max_eq_right (by unfold tourIdx; linarith [Nat.floor_le (div_nonneg ht (slot_pos w).le)])

/-- **The position of the tour at time `t`**: on the edge `{tourVert j, tourVert (j + 1)}` of
its slot `j`, at the fraction `tourFrac w t` of it. -/
def tourPt (w : Instance) (t : ℝ) : Pt w :=
  ⟨tourVert w (tourIdx w t), tourVert w (tourIdx w t + 1), tourVert_adj w _, tourFrac w t,
    tourFrac_mem w t⟩

theorem exists_tour_walk (w : Instance) (a : ℕ) :
    ∀ r : ℕ, ∃ c : w.G.Walk (tourVert w a) (tourVert w (a + r)), walkLength w c ≤ r * slot w := by
  intro r
  induction r with
  | zero => exact ⟨SimpleGraph.Walk.nil, by simp [walkLength]⟩
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    have hadj := tourVert_adj w (a + r)
    refine ⟨c.append hadj.toWalk, ?_⟩
    rw [walkLength_append]
    have : walkLength w hadj.toWalk ≤ slot w := by
      simp only [walkLength, SimpleGraph.Adj.toWalk, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      exact len_le_slot w ((SimpleGraph.mem_edgeSet _).2 hadj)
    push_cast; linarith

theorem tour_lipschitz_of_le (w : Instance) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    pdist (tourPt w s) (tourPt w t) ≤ t - s := by
  have hS := slot_pos w
  have ht : 0 ≤ t := hs.trans hst
  have hfs := tourFrac_eq w hs
  have hft := tourFrac_eq w ht
  have hjle : tourIdx w s ≤ tourIdx w t :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right hst hS.le)
  have hmems := tourFrac_mem w s
  have hmemt := tourFrac_mem w t
  have hts : t - s = slot w * ((tourIdx w t + tourFrac w t) - (tourIdx w s + tourFrac w s)) := by
    rw [hfs, hft]; field_simp; ring
  rcases Nat.lt_or_eq_of_le hjle with hlt | heq
  · -- leave `s`'s edge forward, follow the tour, enter `t`'s edge at its start
    refine le_trans (pdist_le_viaVertices _ _) ?_
    refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
    obtain ⟨r, hr⟩ : ∃ r, tourIdx w t = tourIdx w s + 1 + r := ⟨tourIdx w t - tourIdx w s - 1, by omega⟩
    obtain ⟨c, hc⟩ := exists_tour_walk w (tourIdx w s + 1) r
    have hv : vdist w (tourPt w s).v (tourPt w t).u ≤ r * slot w := by
      show vdist w (tourVert w (tourIdx w s + 1)) (tourVert w (tourIdx w t)) ≤ _
      rw [hr]; exact (vdist_le_walkLength w c).trans hc
    have h1 : (tourPt w s).offV ≤ (1 - tourFrac w s) * slot w :=
      mul_le_mul_of_nonneg_left (tourPt w s).edgeLen_le_slot (show 0 ≤ 1 - tourFrac w s by linarith [hmems.2])
    have h2 : (tourPt w t).offU ≤ tourFrac w t * slot w :=
      mul_le_mul_of_nonneg_left (tourPt w t).edgeLen_le_slot hmemt.1
    have hrr : (tourIdx w t : ℝ) = tourIdx w s + 1 + r := by rw [hr]; push_cast; ring
    rw [hts, hrr]; nlinarith
  · have hle := pdist_le_of_same_edge (tourPt w s) (tourPt w t)
      (show tourVert w _ = tourVert w _ by rw [heq]) (show tourVert w _ = tourVert w _ by rw [heq])
    refine hle.trans ?_
    have heq' : (tourIdx w s : ℝ) = tourIdx w t := by rw [heq]
    have hab : |(tourPt w s).t - (tourPt w t).t| = tourFrac w t - tourFrac w s := by
      show |tourFrac w s - tourFrac w t| = _
      rw [abs_sub_comm, abs_of_nonneg]
      rw [hfs, hft, heq']
      have : s / slot w ≤ t / slot w := div_le_div_of_nonneg_right hst hS.le
      linarith
    rw [hab, hts, heq']
    have h0 : 0 ≤ tourFrac w t - tourFrac w s := by rw [← hab]; exact abs_nonneg _
    have := (tourPt w s).edgeLen_le_slot
    nlinarith

theorem tour_lipschitz (w : Instance) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pdist (tourPt w s) (tourPt w t) ≤ |s - t| := by
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact tour_lipschitz_of_le w hs h
  · rw [pdist_comm, abs_of_nonneg (by linarith)]; exact tour_lipschitz_of_le w ht h

theorem tourIdx_of_lt (w : Instance) (j : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    tourIdx w ((j + x) * slot w) = j := by
  unfold tourIdx
  rw [mul_div_assoc, div_self (slot_pos w).ne', mul_one, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

theorem tourPt_of_lt (w : Instance) (j : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (tourPt w ((j + x) * slot w)).u = tourVert w j ∧ (tourPt w ((j + x) * slot w)).v = tourVert w (j + 1) ∧
      (tourPt w ((j + x) * slot w)).t = x := by
  have hidx := tourIdx_of_lt w j hx0 hx1
  refine ⟨by simp only [tourPt, hidx], by simp only [tourPt, hidx], ?_⟩
  show tourFrac w _ = x
  rw [tourFrac_eq w (by have := slot_pos w; positivity), hidx, mul_div_assoc,
    div_self (slot_pos w).ne', mul_one]
  ring

/-- **The tour visits every point in every window of length `(2m + 1)·|E|`** (`m` the length of
the closed walk). -/
theorem tour_visits (w : Instance) (p : Pt w) {s : ℝ} (hs : 0 ≤ s) :
    ∃ t : ℝ, s ≤ t ∧ t ≤ s + (2 * tourLen w + 1) * slot w ∧ pdist (tourPt w t) p = 0 := by
  have hS := slot_pos w
  have hm := tourLen_pos w
  obtain ⟨i, hi, hie⟩ := ((tourWalk w).mk_mem_edges_iff_exists).1
    (tourWalk_covers w _ ((SimpleGraph.mem_edgeSet _).2 p.adj))
  obtain ⟨m, hmdef⟩ : ∃ m, m = tourLen w := ⟨_, rfl⟩
  have hi' : i < m := by rw [hmdef]; exact hi
  rw [← hmdef] at hm ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈s / slot w⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = m * (K / m + 1) + i := ⟨_, rfl⟩
  have hNmod : N % m = i := by rw [hN, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
  have hvN : tourVert w N = (tourWalk w).getVert i := by unfold tourVert; rw [← hmdef, hNmod]
  have hvN1 : tourVert w (N + 1) = (tourWalk w).getVert (i + 1) := by
    rw [tourVert_succ, ← hmdef, hNmod]
  -- the window
  have hKlo : s / slot w ≤ K := by rw [hK]; exact Nat.le_ceil _
  have hKhi : (K : ℝ) < s / slot w + 1 := by rw [hK]; exact Nat.ceil_lt_add_one (div_nonneg hs hS.le)
  have hNlo : K ≤ N := by
    rw [hN]; exact (Nat.lt_mul_div_succ K hm).le.trans (Nat.le_add_right _ _)
  have hNhi : N + 1 ≤ K + 2 * m := by
    have h1 := Nat.mul_div_le K m
    have h2 : N = m * (K / m) + m + i := by rw [hN, Nat.mul_add, mul_one]
    omega
  have hNloR : s ≤ N * slot w := by
    have : (K : ℝ) ≤ N := by exact_mod_cast hNlo
    have h2 := (div_le_iff₀ hS).1 hKlo
    nlinarith
  have hNhiR : ((N : ℝ) + 1) * slot w ≤ s + (2 * m + 1) * slot w := by
    have : (N : ℝ) + 1 ≤ K + 2 * m := by exact_mod_cast hNhi
    have h2 : (K : ℝ) * slot w < s + slot w := by
      have := (lt_div_iff₀ hS).1 (show (K:ℝ) - 1 < s / slot w by linarith)
      nlinarith
    nlinarith
  -- the point at fraction `x` of the slot's edge, or the vertex at its end
  have hcase : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (∀ t : ℝ, s ≤ t → t ≤ s + (2 * m + 1) * slot w → x < 1 →
        (tourPt w t).u = tourVert w N → (tourPt w t).v = tourVert w (N + 1) → (tourPt w t).t = x →
        pdist (tourPt w t) p = 0) →
      (x = 1 → p.AtVertex (tourVert w (N + 1))) →
      ∃ t : ℝ, s ≤ t ∧ t ≤ s + (2 * m + 1) * slot w ∧ pdist (tourPt w t) p = 0 := by
    intro x hx0 hx1 hlt hone
    rcases lt_or_eq_of_le hx1 with hx | hx
    · obtain ⟨hu, hv, ht⟩ := tourPt_of_lt w N hx0 hx
      refine ⟨(N + x) * slot w, by nlinarith, by nlinarith, ?_⟩
      exact hlt _ (by nlinarith) (by nlinarith) hx hu hv ht
    · obtain ⟨hu, hv, ht⟩ := tourPt_of_lt w (N + 1) le_rfl zero_lt_one
      refine ⟨((N + 1 : ℕ) + (0 : ℝ)) * slot w, by push_cast; nlinarith, by push_cast; nlinarith, ?_⟩
      exact pdist_eq_zero_of_atVertex (Or.inl ⟨hu, ht⟩) (hone hx)
  rcases Sym2.eq_iff.1 hie with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine hcase p.t p.t_mem.1 p.t_mem.2 ?_ ?_
    · intro t _ _ _ hu hv ht
      exact pdist_eq_zero_of_direct _ p (hu.trans (hvN.trans h1)) (hv.trans (hvN1.trans h2)) ht
    · intro hx; exact Or.inr ⟨(hvN1.trans h2).symm, hx⟩
  · refine hcase (1 - p.t) (by linarith [p.t_mem.2]) (by linarith [p.t_mem.1]) ?_ ?_
    · intro t _ _ _ hu hv ht
      exact pdist_eq_zero_of_swap _ p (hu.trans (hvN.trans h1)) (hv.trans (hvN1.trans h2)) ht
    · intro hx; exact Or.inl ⟨(hvN1.trans h2).symm, by linarith⟩

/-- **The tour strategy** for a team of `k` robots: all robots follow, together and at unit
speed per slot, one closed walk through every edge of the instance, one edge per slot of length
`|E|`; it declares the idle time `(2m + 1)·|E|`, `m` the number of edges of the walk. -/
def tourStrategy (k : ℕ) : Strategy where
  k := k
  traj w _ t := tourPt w t
  bound w := (2 * tourLen w + 1) * slot w

/-- **The tour strategy meets the goal on every instance it admits**: every instance of its
team.  So the algorithms the lower bound `RNeedsAt` quantifies over (those meeting the goal on
every admitted instance) exist for every team. -/
theorem tourStrategy_solves (k : ℕ) (w : Instance)
    (hw : model_graph_faulty_metric.admits (tourStrategy k) w) :
    model_graph_faulty_metric.Solves (tourStrategy k) w := by
  have hk : k = w.k := hw
  refine ⟨fun _ s t hs ht => tour_lipschitz w hs ht, fun p s hs => ?_⟩
  obtain ⟨t, h1, h2, h3⟩ := tour_visits w p hs
  have hall : (Finset.univ.filter (fun i : Fin k =>
      Visits (tourStrategy k) w i p s ((tourStrategy k).bound w))) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => ⟨t, h1, h2, h3⟩)
  show w.f + 1 ≤ (Finset.univ.filter (fun i : Fin k =>
      Visits (tourStrategy k) w i p s ((tourStrategy k).bound w))).card
  rw [hall, Finset.card_univ, Fintype.card_fin, hk]
  exact w.f_lt_k

/-! ## An Eulerian instance of the rows' domain (FOLLOW-UP #57 (2)) -/

/-- **The triangle, any team `k ≥ 2`**: the three vertices of `Fin 3` pairwise joined by edges of
length `1`, with `k` robots and the budget `f = k - 1`.  It is Eulerian. -/
def triangleInstance (k : ℕ) (hk : 2 ≤ k) : Instance where
  n := 3
  G := ⊤
  connected := SimpleGraph.connected_top
  edge_nonempty := ⟨s(0, 1), by simp⟩
  len _ := 1
  len_pos _ _ := one_pos
  k := k
  one_le_k := by omega
  f := k - 1
  f_lt_k := by omega

/-- The closed walk `0 → 1 → 2 → 0` of the triangle. -/
def triangleWalk : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) .nil))

theorem triangleWalk_isEulerian : triangleWalk.IsEulerian := by
  rw [SimpleGraph.Walk.isEulerian_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]; decide
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa using he
      revert hab; revert a b; decide

/-- **The triangle is Eulerian.** -/
theorem triangleInstance_eulerian (k : ℕ) (hk : 2 ≤ k) : Eulerian (triangleInstance k hk) :=
  ⟨(0 : Fin 3), triangleWalk, triangleWalk_isEulerian⟩

end

end MobilityMatters.Assemble.Patrolling.MetricGraph
