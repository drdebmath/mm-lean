module

public import MobilityMatters.Formalization.Bound.Patrolling.GraphFaulty
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# Fault-tolerant patrolling of a graph: robots equally spaced on a Chinese postman tour

The upper half of [Czyzowicz2017Patrolmen] (Algorithmica 79 (2017) 925-940), Theorem 3, p. 933, and
the upper half of its Corollary 1, p. 934, over the metric model
`MetricGraph.model_graph_faulty_metric` (§1.1, pp. 926-927: a connected graph with edge lengths,
`k` robots of speed at most `1`, at most `f ≤ k - 1` of them faulty).

**The paper's algorithm** (p. 933): "1. Select any Chinese Postman Tour of G. 2. Have the robots
patrol the graph by placing them equidistant along the Chinese Postman Tour."  The distance between
consecutive robots is `CPT(G)/k`, and the worst case is `f` consecutive faulty robots.

**The proof here.**  A closed walk through every edge is parametrised by arc length (`Tour.point`,
one edge after the other, repeated with period the length `Λ` of the walk).  Robot `i` is at arc
length `Λ + iΛ/k + t` at time `t`.  A point `p` lies on the tour at an arc length `x₀` and at
`x₀ + NΛ` for every `N` (`Tour.exists_offset`), so some robot is at `p` at each time
`x₀ + MΛ/k ≥ 0`, `M` an integer, and `k` consecutive values of `M` belong to `k` distinct robots.  A window of
length `(f+1)Λ/k` contains `f + 1` consecutive values (`Tour.window_visitors`).  The infimum
`CPT(G)` is attained (`exists_tour_total_eq_cpt`): only finitely many edge lists have a bounded
length.

| Source | Lean | Status |
|---|---|---|
| Theorem 3, p. 933, the algorithm on any closed walk through every edge: `f + 1` distinct visitors of every point in every window of length `(f+1)Λ/k` | `Tour.window_visitors`, `spaced_solves` | PROVED |
| `CPT(G)` (§1.1, p. 927) is the length of some closed walk through every edge | `exists_tour_total_eq_cpt` | PROVED |
| Theorem 3, p. 933, upper half `(f+1)CPT(G)/k`: `Claims.patrolling.obligation_Czyzowicz2017Patrolmen_graph_faulty_0_at_model` | `obligation_Czyzowicz2017Patrolmen_graph_faulty_0` | PROVED |
| `CPT(G) = |E|` on Eulerian graphs (used for Corollary 1, p. 934) | `cptLength_eq_edgesLength` | PROVED |
| Corollary 1, p. 934, upper half `(f+1)|E|/k` on Eulerian graphs | `eulerian_upper` | PROVED |
| Theorem 3 and Corollary 1 together: `Claims.patrolling.obligation_optimal_time_graph_faulty_at_model` | `optimal_time_of_lower` | PROVED (CONDITIONAL: `hlower`, the lower row `Claims.patrolling.obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0_at_model`, Theorem 3's lower half) |

**Hypotheses.**  `2 ≤ k` is the paper's "k ≥ 2 robots" and `f + 1 ≤ k` its "f ≤ k − 1"; no other
case is excluded.  `optimal_time_of_lower` has the one further hypothesis `hlower`.

**Scope of the model.**  Simple graphs: loops and parallel edges are not modelled
(`Assemble/Patrolling/MetricGraph.lean`).
-/

namespace MobilityMatters.Survey.Patrolling.GraphFaultyUpper

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Patrolling.MetricGraph

noncomputable section

open Classical

/-- **A tour**: a closed walk through every edge of the instance's graph. -/
structure Tour (w : Instance) where
  /-- the vertex where the walk starts and ends -/
  base : Fin w.n
  /-- the closed walk -/
  walk : w.G.Walk base base
  /-- it traverses every edge -/
  covers : ∀ e ∈ w.G.edgeSet, e ∈ walk.edges

/-- The length of a walk is the sum of the lengths of its steps. -/
theorem walkLength_eq_sum (w : Instance) {a b : Fin w.n} (c : w.G.Walk a b) :
    walkLength w c = ∑ i ∈ Finset.range c.length, w.len s(c.getVert i, c.getVert (i + 1)) := by
  induction c with
  | nil => simp [walkLength]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, Finset.sum_range_succ']
    simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
    rw [← ih]
    simp [walkLength, add_comm]

namespace Tour

variable {w : Instance} (T : Tour w)

/-- The number of steps of the tour. -/
def steps : ℕ := T.walk.length

theorem steps_pos : 0 < T.steps := by
  have h := T.covers _ ((SimpleGraph.mem_edgeSet _).2 (edge_adj w))
  unfold steps
  rcases hl : T.walk.length with _ | _
  · have h0 : T.walk.edges = [] :=
      List.eq_nil_of_length_eq_zero (by rw [SimpleGraph.Walk.length_edges, hl])
    rw [h0] at h; simp at h
  · omega

/-- The `j`-th vertex of the tour, repeated for ever. -/
def vert (j : ℕ) : Fin w.n := T.walk.getVert (j % T.steps)

theorem vert_succ (j : ℕ) : T.vert (j + 1) = T.walk.getVert (j % T.steps + 1) := by
  have hm := T.steps_pos
  have hr := Nat.mod_lt j hm
  have hd := Nat.mod_add_div j T.steps
  unfold vert
  by_cases h : j % T.steps + 1 < T.steps
  · have e : j + 1 = (j % T.steps + 1) + T.steps * (j / T.steps) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · have he : j % T.steps + 1 = T.steps := by omega
    have e : j + 1 = T.steps * (j / T.steps + 1) := by rw [Nat.mul_add]; omega
    rw [e, Nat.mul_mod_right, he, SimpleGraph.Walk.getVert_zero]
    exact (SimpleGraph.Walk.getVert_length _).symm

theorem vert_adj (j : ℕ) : w.G.Adj (T.vert j) (T.vert (j + 1)) := by
  rw [vert_succ]
  exact T.walk.adj_getVert_succ (Nat.mod_lt j T.steps_pos)

/-- The length of the `j`-th step. -/
def stepLen (j : ℕ) : ℝ := w.len s(T.vert j, T.vert (j + 1))

theorem stepLen_pos (j : ℕ) : 0 < T.stepLen j :=
  w.len_pos _ ((SimpleGraph.mem_edgeSet _).2 (T.vert_adj j))

/-- The arc length at which the `j`-th step starts. -/
def arc (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, T.stepLen i

theorem arc_zero : T.arc 0 = 0 := by simp [arc]

theorem arc_succ (j : ℕ) : T.arc (j + 1) = T.arc j + T.stepLen j :=
  Finset.sum_range_succ _ _

theorem arc_mono : Monotone T.arc :=
  monotone_nat_of_le_succ (fun j => by rw [arc_succ]; linarith [T.stepLen_pos j])

/-- The length of the tour. -/
def total : ℝ := walkLength w T.walk

theorem arc_steps : T.arc T.steps = T.total := by
  unfold total arc
  rw [walkLength_eq_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i % T.steps = i := Nat.mod_eq_of_lt (Finset.mem_range.1 hi)
  unfold stepLen
  rw [vert_succ, vert, hi']

theorem total_pos : 0 < T.total := by
  rw [← arc_steps]
  have h1 : T.arc 1 ≤ T.arc T.steps := T.arc_mono T.steps_pos
  have h2 := T.arc_succ 0
  rw [arc_zero, zero_add, zero_add] at h2
  linarith [T.stepLen_pos 0]

theorem vert_add_mul (j N : ℕ) : T.vert (j + N * T.steps) = T.vert j := by
  unfold vert; rw [Nat.add_mul_mod_self_right]

theorem stepLen_add_mul (j N : ℕ) : T.stepLen (j + N * T.steps) = T.stepLen j := by
  unfold stepLen
  rw [show j + N * T.steps + 1 = (j + 1) + N * T.steps by omega, vert_add_mul, vert_add_mul]

theorem arc_add_steps (j : ℕ) : T.arc (j + T.steps) = T.arc j + T.total := by
  induction j with
  | zero => rw [zero_add, arc_steps, arc_zero, zero_add]
  | succ j ih =>
    have h := T.stepLen_add_mul j 1
    rw [one_mul] at h
    rw [show j + 1 + T.steps = (j + T.steps) + 1 by omega, arc_succ, arc_succ, ih, h]
    ring

/-- The tour is periodic: `N` rounds add `N` times its length. -/
theorem arc_add_mul (j N : ℕ) : T.arc (j + N * T.steps) = T.arc j + N * T.total := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show j + (N + 1) * T.steps = (j + N * T.steps) + T.steps by ring, arc_add_steps, ih]
    push_cast; ring

/-- Every arc length `x ≥ 0` lies in a step. -/
theorem exists_step {x : ℝ} (hx : 0 ≤ x) : ∃ j : ℕ, T.arc j ≤ x ∧ x < T.arc (j + 1) := by
  have hex : ∃ j : ℕ, x < T.arc j := by
    obtain ⟨N, hN⟩ := exists_nat_gt (x / T.total)
    refine ⟨0 + N * T.steps, ?_⟩
    rw [arc_add_mul, arc_zero, zero_add]
    exact (div_lt_iff₀ T.total_pos).1 hN
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have h1 := Nat.find_spec hex
    rw [h, arc_zero] at h1
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨j, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  have h1 := Nat.find_spec hex
  rwa [hj] at h1

/-- The step of the arc length `x` (`0` for `x < 0`, never read). -/
def idx (x : ℝ) : ℕ := if h : 0 ≤ x then (T.exists_step h).choose else 0

theorem idx_spec {x : ℝ} (hx : 0 ≤ x) : T.arc (T.idx x) ≤ x ∧ x < T.arc (T.idx x + 1) := by
  unfold idx
  rw [dite_eq_left hx]
  exact (T.exists_step hx).choose_spec

theorem idx_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : T.idx x ≤ T.idx y := by
  by_contra h
  have h1 : T.arc (T.idx y + 1) ≤ T.arc (T.idx x) := T.arc_mono (by omega)
  linarith [(T.idx_spec hx).1, (T.idx_spec (hx.trans hxy)).2]

theorem idx_eq {x : ℝ} {j : ℕ} (hx : 0 ≤ x) (h1 : T.arc j ≤ x) (h2 : x < T.arc (j + 1)) :
    T.idx x = j := by
  have hs := T.idx_spec hx
  rcases lt_trichotomy (T.idx x) j with h | h | h
  · have : T.arc (T.idx x + 1) ≤ T.arc j := T.arc_mono h
    linarith
  · exact h
  · have : T.arc (j + 1) ≤ T.arc (T.idx x) := T.arc_mono h
    linarith

/-- The fraction of its step covered at the arc length `x`. -/
def frac (x : ℝ) : ℝ := max 0 (min 1 ((x - T.arc (T.idx x)) / T.stepLen (T.idx x)))

theorem frac_mem (x : ℝ) : T.frac x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem frac_mul {x : ℝ} (hx : 0 ≤ x) :
    T.frac x * T.stepLen (T.idx x) = x - T.arc (T.idx x) := by
  have hl := T.stepLen_pos (T.idx x)
  have hs := T.idx_spec hx
  rw [arc_succ] at hs
  have h0 : 0 ≤ (x - T.arc (T.idx x)) / T.stepLen (T.idx x) :=
    div_nonneg (by linarith [hs.1]) hl.le
  have h1 : (x - T.arc (T.idx x)) / T.stepLen (T.idx x) ≤ 1 :=
    (div_le_one hl).2 (by linarith [hs.2])
  unfold frac
  rw [min_eq_right h1, max_eq_right h0, div_mul_cancel₀ _ hl.ne']

/-- **The point of the tour at the arc length `x`**. -/
def point (x : ℝ) : Pt w :=
  ⟨T.vert (T.idx x), T.vert (T.idx x + 1), T.vert_adj _, T.frac x, T.frac_mem x⟩

/-- The tour between two of its vertices. -/
theorem exists_walk (a r : ℕ) :
    ∃ c : w.G.Walk (T.vert a) (T.vert (a + r)), walkLength w c = T.arc (a + r) - T.arc a := by
  induction r with
  | zero => exact ⟨SimpleGraph.Walk.nil, by simp [walkLength]⟩
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c.append (T.vert_adj (a + r)).toWalk, ?_⟩
    have h1 : walkLength w (T.vert_adj (a + r)).toWalk = T.stepLen (a + r) := by
      simp [walkLength, SimpleGraph.Adj.toWalk, stepLen]
    have h2 := T.arc_succ (a + r)
    rw [walkLength_append, hc, h1, show a + (r + 1) = a + r + 1 by omega, h2]
    ring

theorem point_dist_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    pdist (T.point x) (T.point y) ≤ y - x := by
  have hy := hx.trans hxy
  have hfx := T.frac_mul hx
  have hfy := T.frac_mul hy
  rcases Nat.lt_or_eq_of_le (T.idx_mono hx hxy) with hlt | heq
  · refine (pdist_le_viaVertices _ _).trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
    obtain ⟨r, hr⟩ : ∃ r, T.idx y = T.idx x + 1 + r := ⟨T.idx y - T.idx x - 1, by omega⟩
    obtain ⟨c, hc⟩ := T.exists_walk (T.idx x + 1) r
    have hv : vdist w (T.point x).v (T.point y).u ≤ T.arc (T.idx y) - T.arc (T.idx x + 1) := by
      show vdist w (T.vert (T.idx x + 1)) (T.vert (T.idx y)) ≤ _
      rw [hr, ← hc]; exact vdist_le_walkLength w c
    have h1 : (T.point x).offV = (1 - T.frac x) * T.stepLen (T.idx x) := rfl
    have h2 : (T.point y).offU = T.frac y * T.stepLen (T.idx y) := rfl
    have h3 := T.arc_succ (T.idx x)
    rw [h1, h2, hfy]
    linarith
  · refine (pdist_le_of_same_edge (T.point x) (T.point y)
      (show T.vert _ = T.vert _ by rw [heq]) (show T.vert _ = T.vert _ by rw [heq])).trans ?_
    show |T.frac x - T.frac y| * T.stepLen (T.idx x) ≤ y - x
    rw [← heq] at hfy
    have hl := T.stepLen_pos (T.idx x)
    have he : |T.frac x - T.frac y| * T.stepLen (T.idx x) = |x - y| := by
      rw [← abs_of_pos hl, ← abs_mul, sub_mul, hfx, hfy]
      congr 1; ring
    rw [he, abs_sub_comm, abs_of_nonneg (by linarith)]

/-- **Following the tour is `1`-Lipschitz** for the path metric. -/
theorem point_dist {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pdist (T.point x) (T.point y) ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact T.point_dist_of_le hx h
  · rw [pdist_comm, abs_of_nonneg (by linarith)]; exact T.point_dist_of_le hy h

theorem arc_nonneg (j : ℕ) : 0 ≤ T.arc j := by
  rw [← T.arc_zero]; exact T.arc_mono (Nat.zero_le j)

/-- The point of the tour at the fraction `θ < 1` of its step `j`. -/
theorem point_at (j : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    (T.point (T.arc j + θ * T.stepLen j)).u = T.vert j ∧
      (T.point (T.arc j + θ * T.stepLen j)).v = T.vert (j + 1) ∧
      (T.point (T.arc j + θ * T.stepLen j)).t = θ := by
  have hl := T.stepLen_pos j
  have hx : 0 ≤ T.arc j + θ * T.stepLen j := add_nonneg (T.arc_nonneg j) (mul_nonneg h0 hl.le)
  have hi : T.idx (T.arc j + θ * T.stepLen j) = j := by
    refine T.idx_eq hx (by nlinarith) ?_
    rw [arc_succ]; nlinarith
  have hf := T.frac_mul hx
  rw [hi] at hf
  refine ⟨by simp only [point, hi], by simp only [point, hi], ?_⟩
  show T.frac _ = θ
  exact mul_right_cancel₀ hl.ne' (by rw [hf]; ring)

/-- A point on the step `j`, in either orientation, is met at its arc length. -/
theorem point_visits (j : ℕ) (p : Pt w) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (h : (T.vert j = p.u ∧ T.vert (j + 1) = p.v ∧ θ = p.t) ∨
      (T.vert j = p.v ∧ T.vert (j + 1) = p.u ∧ θ = 1 - p.t)) :
    pdist (T.point (T.arc j + θ * T.stepLen j)) p = 0 := by
  rcases lt_or_eq_of_le h1 with hlt | heq
  · obtain ⟨hu, hv, ht⟩ := T.point_at j h0 hlt
    rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact pdist_eq_zero_of_direct _ p (hu.trans a) (hv.trans b) (ht.trans c)
    · exact pdist_eq_zero_of_swap _ p (hu.trans a) (hv.trans b) (ht.trans c)
  · obtain ⟨hu, _, ht⟩ := T.point_at (j + 1) le_rfl zero_lt_one
    rw [zero_mul, add_zero] at hu ht
    rw [heq, one_mul, ← arc_succ]
    refine pdist_eq_zero_of_atVertex (Or.inl ⟨hu, ht⟩) ?_
    rcases h with ⟨_, b, c⟩ | ⟨_, b, c⟩
    · exact Or.inr ⟨b.symm, by linarith⟩
    · exact Or.inl ⟨b.symm, by linarith⟩

/-- **Every point lies on the tour**, at an arc length `x₀ ∈ [0, Λ]`, and is met again after
every full round. -/
theorem exists_offset (p : Pt w) : ∃ x₀ : ℝ, 0 ≤ x₀ ∧ x₀ ≤ T.total ∧
    ∀ N : ℕ, pdist (T.point (x₀ + N * T.total)) p = 0 := by
  obtain ⟨i, hi, hie⟩ := (T.walk.mk_mem_edges_iff_exists).1
    (T.covers _ ((SimpleGraph.mem_edgeSet _).2 p.adj))
  have hi' : i < T.steps := hi
  have hmod : i % T.steps = i := Nat.mod_eq_of_lt hi'
  have hv : T.vert i = T.walk.getVert i := by unfold vert; rw [hmod]
  have hv1 : T.vert (i + 1) = T.walk.getVert (i + 1) := by rw [vert_succ, hmod]
  have key : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ((T.vert i = p.u ∧ T.vert (i + 1) = p.v ∧ θ = p.t) ∨
        (T.vert i = p.v ∧ T.vert (i + 1) = p.u ∧ θ = 1 - p.t)) →
      ∃ x₀ : ℝ, 0 ≤ x₀ ∧ x₀ ≤ T.total ∧ ∀ N : ℕ, pdist (T.point (x₀ + N * T.total)) p = 0 := by
    intro θ h0 h1 h
    have hl := T.stepLen_pos i
    refine ⟨T.arc i + θ * T.stepLen i, add_nonneg (T.arc_nonneg i) (mul_nonneg h0 hl.le), ?_, ?_⟩
    · have h2 : T.arc (i + 1) ≤ T.arc T.steps := T.arc_mono hi'
      rw [arc_steps, arc_succ] at h2
      nlinarith
    · intro N
      have h3 := T.point_visits (i + N * T.steps) p h0 h1 (by
        rw [show i + N * T.steps + 1 = (i + 1) + N * T.steps by omega, vert_add_mul, vert_add_mul]
        exact h)
      rw [arc_add_mul, stepLen_add_mul] at h3
      rwa [show T.arc i + θ * T.stepLen i + N * T.total =
        T.arc i + N * T.total + θ * T.stepLen i by ring]
  rcases Sym2.eq_iff.1 hie with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key p.t p.t_mem.1 p.t_mem.2 (Or.inl ⟨hv.trans h1, hv1.trans h2, rfl⟩)
  · exact key (1 - p.t) (by linarith [p.t_mem.2]) (by linarith [p.t_mem.1])
      (Or.inr ⟨hv.trans h1, hv1.trans h2, rfl⟩)

/-- The arc length of robot `i` of `k` at time `t`: the robots are `Λ/k` apart on the tour. -/
def robotArc (k i : ℕ) (t : ℝ) : ℝ := T.total + i * (T.total / k) + t

/-- **`f + 1` distinct visitors** [Czyzowicz2017Patrolmen, Theorem 3, p. 933]: when `k ≥ f + 1`
robots are equally spaced on a tour of length `Λ`, every point is visited by `f + 1` distinct
robots in every window of length `(f+1)Λ/k`. -/
theorem window_visitors {k f : ℕ} (hfk : f + 1 ≤ k) (p : Pt w) {s : ℝ} (hs : 0 ≤ s) :
    ∃ g : Fin (f + 1) → Fin k, Function.Injective g ∧ ∀ a, ∃ t : ℝ,
      s ≤ t ∧ t ≤ s + ((f : ℝ) + 1) * T.total / k ∧
        pdist (T.point (T.robotArc k (g a) t)) p = 0 := by
  obtain ⟨x₀, _, hx1, hx⟩ := T.exists_offset p
  have hk : (0 : ℤ) < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hΛ := T.total_pos
  obtain ⟨h, hh⟩ : ∃ h, h = T.total / k := ⟨_, rfl⟩
  have hhpos : 0 < h := by rw [hh]; exact div_pos hΛ hkR
  have hkh : T.total = k * h := by rw [hh]; field_simp
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ⌈(s - x₀) / h⌉ := ⟨_, rfl⟩
  have hM1 : s - x₀ ≤ M * h := (div_le_iff₀ hhpos).1 (by rw [hM]; exact Int.le_ceil _)
  have hM2 : (M : ℝ) * h < s - x₀ + h := by
    have h1 : (M : ℝ) - 1 < (s - x₀) / h := by
      have := Int.ceil_lt_add_one ((s - x₀) / h)
      rw [hM]; linarith
    have h2 := (lt_div_iff₀ hhpos).1 h1
    linarith
  have hr0 : ∀ a : Fin (f + 1), 0 ≤ (-(M + (a : ℕ))) % (k : ℤ) := fun a => Int.emod_nonneg _ hk.ne'
  have hr1 : ∀ a : Fin (f + 1), (-(M + (a : ℕ))) % (k : ℤ) < k := fun a => Int.emod_lt_of_pos _ hk
  refine ⟨fun a => ⟨((-(M + (a : ℕ))) % (k : ℤ)).toNat, by have := hr0 a; have := hr1 a; omega⟩,
    ?_, ?_⟩
  · intro a b hab
    have h1 : ((-(M + (a : ℕ))) % (k : ℤ)).toNat = ((-(M + (b : ℕ))) % (k : ℤ)).toNat :=
      congrArg Fin.val hab
    have h2 : (-(M + (a : ℕ))) % (k : ℤ) = (-(M + (b : ℕ))) % (k : ℤ) := by
      have := hr0 a; have := hr0 b; omega
    have h3 : (k : ℤ) ∣ ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
      have h4 := Int.ModEq.dvd (show -(M + (b : ℕ)) ≡ -(M + (a : ℕ)) [ZMOD k] from h2.symm)
      rwa [show -(M + ((a : ℕ) : ℤ)) - -(M + ((b : ℕ) : ℤ)) = (b : ℕ) - (a : ℕ) by ring] at h4
    have h5 : ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd h3 ?_
      have := a.2; have := b.2
      rw [abs_lt]; constructor <;> omega
    exact Fin.ext (by omega)
  · intro a
    obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (-(M + (a : ℕ))) % (k : ℤ) := ⟨_, rfl⟩
    have hrn : 0 ≤ r := by rw [hr]; exact hr0 a
    obtain ⟨q, hq⟩ : ∃ q : ℤ, M + (a : ℕ) + r = k * q := by
      refine ⟨-((-(M + (a : ℕ))) / (k : ℤ)), ?_⟩
      have := Int.emod_add_mul_ediv (-(M + (a : ℕ))) (k : ℤ)
      rw [hr]; linarith
    have hqR : (M : ℝ) + (a : ℕ) + r = k * q := by exact_mod_cast hq
    have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha1 : ((a : ℕ) : ℝ) ≤ f := by exact_mod_cast Nat.le_of_lt_succ a.2
    have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hrn
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x₀ + (M + (a : ℕ)) * h := ⟨_, rfl⟩
    have hst : s ≤ t := by rw [ht]; nlinarith
    -- the number of full rounds is a natural number
    have harg : T.total + r * h + t = x₀ + ((q : ℝ) + 1) * T.total := by
      rw [ht, hkh]
      have : (M + (a : ℕ) + r) * h = k * q * h := by rw [hqR]
      linarith
    have hq0 : 0 ≤ q + 1 := by
      by_contra hneg
      have h1 : (q : ℝ) + 1 ≤ -1 := by
        have : q + 1 ≤ -1 := by omega
        exact_mod_cast this
      have h2 : 0 ≤ (r : ℝ) * h := mul_nonneg hrR hhpos.le
      nlinarith
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hq0
    have hNR : (q : ℝ) + 1 = N := by exact_mod_cast hN
    refine ⟨t, hst, ?_, ?_⟩
    · have e : ((f : ℝ) + 1) * T.total / k = (f + 1) * h := by rw [hh]; ring
      rw [e, ht]
      nlinarith
    · have e : T.robotArc k (r.toNat) t = x₀ + N * T.total := by
        have hc : ((r.toNat : ℕ) : ℝ) = r := by exact_mod_cast Int.toNat_of_nonneg hrn
        unfold robotArc
        rw [hc, ← hh, harg, hNR]
      show pdist (T.point (T.robotArc k ((-(M + (a : ℕ))) % (k : ℤ)).toNat t)) p = 0
      rw [← hr, e]
      exact hx N

end Tour

/-- **Robots equally spaced on a tour**: the strategy of a team of `k` robots that follows, on each
instance `w`, the tour `T w` with the robots `Λ/k` apart, and declares the idle time `(f+1)Λ/k`,
`Λ` the length of the tour. -/
def spaced (T : (w : Instance) → Tour w) (k : ℕ) : Strategy where
  k := k
  traj w i t := (T w).point ((T w).robotArc k i t)
  bound w := ((w.f : ℝ) + 1) * (T w).total / w.k

/-- **Equally spaced robots meet the goal within `(f+1)Λ/k`** on every instance of their team, for
any choice of tours. -/
theorem spaced_solves (T : (w : Instance) → Tour w) (k : ℕ) (w : Instance)
    (hw : model_graph_faulty_metric.admits (spaced T k) w) :
    model_graph_faulty_metric.Solves (spaced T k) w := by
  have hk : k = w.k := hw
  subst hk
  have hΛ := (T w).total_pos
  refine ⟨fun i s t hs ht => ?_, fun p s hs => ?_⟩
  · have h0 : 0 ≤ (T w).total + ((i : ℕ) : ℝ) * ((T w).total / w.k) := by positivity
    have h := (T w).point_dist (x := (T w).robotArc w.k i s) (y := (T w).robotArc w.k i t)
      (by unfold Tour.robotArc; linarith) (by unfold Tour.robotArc; linarith)
    have e : (T w).robotArc w.k i s - (T w).robotArc w.k i t = s - t := by
      unfold Tour.robotArc; ring
    rw [e] at h
    exact h
  · obtain ⟨g, hg, hv⟩ := (T w).window_visitors w.f_lt_k p hs
    have hcard : (Finset.univ.image g).card = w.f + 1 := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    rw [← hcard]
    refine Finset.card_le_card (fun i hi => ?_)
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv a⟩

/-! ## The Chinese postman tour -/

/-- The number of steps of a walk is bounded by its length over the least edge length. -/
theorem exists_min_len (w : Instance) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a b : Fin w.n} (c : w.G.Walk a b), c.length * δ ≤ walkLength w c := by
  have hne : w.G.edgeFinset.Nonempty := by
    obtain ⟨e, he⟩ := w.edge_nonempty
    exact ⟨e, SimpleGraph.mem_edgeFinset.2 he⟩
  obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image w.G.edgeFinset w.len hne
  refine ⟨w.len e₀, w.len_pos e₀ (SimpleGraph.mem_edgeFinset.1 he₀), fun {a b} c => ?_⟩
  have h := List.length_nsmul_le_sum (c.edges.map w.len) (w.len e₀) (by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hmin e (SimpleGraph.mem_edgeFinset.2 (c.edges_subset_edgeSet he)))
  rw [List.length_map, SimpleGraph.Walk.length_edges, nsmul_eq_mul] at h
  exact h

/-- **`CPT(G)` is attained**: some tour has the length `cptLength w`. -/
theorem exists_tour_total_eq_cpt (w : Instance) : ∃ T : Tour w, T.total = cptLength w := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {L : ℝ | ∃ (a : Fin w.n) (c : w.G.Walk a a),
    (∀ e ∈ w.G.edgeSet, e ∈ c.edges) ∧ walkLength w c = L} := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ := exists_covering_walk w (edgeU w)
  obtain ⟨B, hB⟩ : ∃ B, B = walkLength w c₀ := ⟨_, rfl⟩
  have hBS : B ∈ S := by rw [hS]; exact ⟨_, c₀, hc₀, hB.symm⟩
  obtain ⟨δ, hδ, hlen⟩ := exists_min_len w
  have hfin : (S ∩ Set.Iic B).Finite := by
    refine ((List.finite_length_le (Sym2 (Fin w.n)) ⌊B / δ⌋₊).image
      (fun L => (L.map w.len).sum)).subset ?_
    rintro L ⟨hL, hLB⟩
    rw [hS] at hL
    obtain ⟨a, c, _, rfl⟩ := hL
    refine ⟨c.edges, ?_, rfl⟩
    show c.edges.length ≤ _
    rw [SimpleGraph.Walk.length_edges]
    exact Nat.le_floor ((le_div_iff₀ hδ).2 ((hlen c).trans hLB))
  obtain ⟨L, ⟨hLS, hLB⟩, hLmin⟩ := Set.exists_min_image _ id hfin ⟨B, hBS, le_refl B⟩
  have hleast : IsLeast S L := by
    refine ⟨hLS, fun x hx => ?_⟩
    rcases le_total x B with h | h
    · exact hLmin x ⟨hx, h⟩
    · exact le_trans hLB h
  have hcpt : cptLength w = L := by
    unfold cptLength
    rw [← hS]
    exact hleast.csInf_eq
  rw [hS] at hLS
  obtain ⟨a, c, hc, hcL⟩ := hLS
  exact ⟨⟨a, c, hc⟩, hcL.trans hcpt.symm⟩

/-- A Chinese postman tour of the instance. -/
def postmanTour (w : Instance) : Tour w := (exists_tour_total_eq_cpt w).choose

theorem postmanTour_total (w : Instance) : (postmanTour w).total = cptLength w :=
  (exists_tour_total_eq_cpt w).choose_spec

/-- The idle time that robots equally spaced on Chinese postman tours declare: `(f+1)CPT(G)/k`. -/
theorem spaced_postman_bound (k : ℕ) (w : Instance) :
    (spaced postmanTour k).bound w = ((w.f : ℝ) + 1) * cptLength w / w.k := by
  show ((w.f : ℝ) + 1) * (postmanTour w).total / w.k = _
  rw [postmanTour_total]

/-- **[Czyzowicz2017Patrolmen] Theorem 3, p. 933, the upper half**: for every `k ≥ 2`, robots
equally spaced on a Chinese postman tour patrol every graph with idle time at most
`(f+1)CPT(G)/k`, for every `f ≤ k - 1`. -/
theorem obligation_Czyzowicz2017Patrolmen_graph_faulty_0 :
    Claims.patrolling.obligation_Czyzowicz2017Patrolmen_graph_faulty_0_at_model := by
  intro k hk
  exact ⟨spaced postmanTour k, fun _ => rfl, trivial, trivial,
    exists_admitted_in_domain (spaced postmanTour k) hk,
    fun w hw _ => ⟨spaced_solves postmanTour k w hw, (spaced_postman_bound k w).le⟩⟩

/-! ## Eulerian graphs -/

/-- A closed walk through every edge is at least as long as `|E|`. -/
theorem edgesLength_le_walkLength (w : Instance) {a : Fin w.n} (c : w.G.Walk a a)
    (hc : ∀ e ∈ w.G.edgeSet, e ∈ c.edges) : edgesLength w ≤ walkLength w c := by
  have hsub : w.G.edgeFinset ⊆ c.edges.toFinset := fun e he =>
    List.mem_toFinset.2 (hc e (SimpleGraph.mem_edgeFinset.1 he))
  have hpos : ∀ e ∈ c.edges.toFinset, 0 < w.len e := fun e he =>
    w.len_pos e (c.edges_subset_edgeSet (List.mem_toFinset.1 he))
  unfold edgesLength walkLength
  rw [Finset.sum_list_map_count]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => (hpos e he).le)).trans
    (Finset.sum_le_sum (fun e he => ?_))
  have h1 : (1 : ℝ) ≤ c.edges.count e := by
    exact_mod_cast List.count_pos_iff.2 (List.mem_toFinset.1 he)
  rw [nsmul_eq_mul]
  nlinarith [hpos e he]

/-- An Eulerian circuit has length `|E|`. -/
theorem walkLength_of_isEulerian (w : Instance) {a : Fin w.n} (c : w.G.Walk a a)
    (hc : c.IsEulerian) : walkLength w c = edgesLength w := by
  have hset : c.edges.toFinset = w.G.edgeFinset := by
    ext e
    rw [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
    exact hc.mem_edges_iff
  unfold edgesLength walkLength
  rw [← hset, List.sum_toFinset _ hc.isTrail.edges_nodup]

/-- **`CPT(G) = |E|` on Eulerian graphs** (the step from Theorem 3 to Corollary 1, p. 934). -/
theorem cptLength_eq_edgesLength (w : Instance) (hw : Eulerian w) :
    cptLength w = edgesLength w := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, c, hc⟩ := hw
    refine csInf_le ⟨0, ?_⟩ ⟨a, c, fun e he => hc.mem_edges_iff.2 he,
      walkLength_of_isEulerian w c hc⟩
    rintro L ⟨a', c', _, rfl⟩
    exact walkLength_nonneg w c'
  · rw [← postmanTour_total w]
    exact edgesLength_le_walkLength w (postmanTour w).walk (postmanTour w).covers

/-- **[Czyzowicz2017Patrolmen] Corollary 1, p. 934, the upper half**: for every `k ≥ 2`, a
strategy patrols every Eulerian graph with idle time at most `(f+1)|E|/k`, for every
`f ≤ k - 1`. -/
theorem eulerian_upper (k : ℕ) (hk : 2 ≤ k) :
    RClaimAt model_graph_faulty_metric (Bound.exact k) Bound.finite Bound.finite
      (fun w => (2 ≤ model_graph_faulty_metric.team w ∧
        metricQuantities.faultBudget w + 1 ≤ model_graph_faulty_metric.team w) ∧
          metricQuantities.eulerian w)
      (fun w => (((metricQuantities.faultBudget w : ℝ) + 1) * metricQuantities.edgesLength w) /
        (model_graph_faulty_metric.team w : ℝ)) := by
  refine ⟨spaced postmanTour k, fun _ => rfl, trivial, trivial,
    ⟨triangleInstance k hk, rfl, ⟨hk, (triangleInstance k hk).f_lt_k⟩,
      triangleInstance_eulerian k hk⟩,
    fun w hw hD => ⟨spaced_solves postmanTour k w hw, ?_⟩⟩
  have h := spaced_postman_bound k w
  rw [cptLength_eq_edgesLength w hD.2] at h
  exact h.le

/-- **[Czyzowicz2017Patrolmen] Theorem 3 and Corollary 1, given the lower half**: the optimality
row follows from the lower row `hlower` (Theorem 3's lower half `(f+1)|E|/k`, not proved here). -/
theorem optimal_time_of_lower
    (hlower : Claims.patrolling.obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0_at_model) :
    Claims.patrolling.obligation_optimal_time_graph_faulty_at_model :=
  ⟨obligation_Czyzowicz2017Patrolmen_graph_faulty_0, hlower, eulerian_upper⟩

end

end MobilityMatters.Survey.Patrolling.GraphFaultyUpper
