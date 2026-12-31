module

public import MobilityMatters.Formalization.Bound.Patrolling.GraphFaulty
public import MobilityMatters.Survey.Patrolling.CircleLower
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# Fault-tolerant patrolling of a graph: no strategy beats `(f+1)|E|/k`

The lower half of [Czyzowicz2017Patrolmen] (Algorithmica 79 (2017) 925-940), Theorem 3, p. 933, over
the metric model `MetricGraph.model_graph_faulty_metric` (§1.1, pp. 926-927: a connected graph with
edge lengths, `k` robots of speed at most `1`, at most `f ≤ k - 1` of them faulty).

**The paper's argument** (Lemma 1, p. 932, applied to the set of all edges).  In a time interval of
length `T`, the idle time, the `k` robots walk a total length of at most `kT`.  If this is less than
`(f+1)|E|`, some point is visited by at most `f` robots; the adversary makes them faulty, and no
reliable robot visits the point in the interval.

**The proof here.**  That every point has `f + 1` distinct visitors in every window of length `T` is
the model's goal (`MetricGraph.Patrols`), which contains the adversary's choice.  The length count
is made on a grid: for `c > 0`, the edge `e` carries the `⌊len e / c⌋` points at arc length
`c(j + 1/2)`.  Each is at least `c/2` from both ends of its edge, so two different grid points are at
least `c` apart in the path metric (`sep`), and a robot of speed `1` visits at most `1 + T/c` of them
in the window `[0, T]` (`robot_count`).  Counting the pairs (grid point, visitor) in two ways gives
`(f+1)(|E| - mc) ≤ k(c + T)` for a graph with `m` edges (`grid_ineq`), and `c → 0` gives
`(f+1)|E| ≤ kT` (`length_count`).

| Source | Lean | Status |
|---|---|---|
| Lemma 1, p. 932, for `E'` the set of all edges and `r = k` (the case Theorem 3 uses) | `length_count` | PROVED |
| Lemma 1, p. 932, for a set `E'` of segments of edges with at most `r < k` robots inside at each time | none | NOT STATED (used only for Theorem 2, p. 932, not a row of this variant) |
| Theorem 3, p. 933, lower half `(f+1)|E|/k`: `Claims.patrolling.obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0_at_model` | `obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0` | PROVED |

**Hypotheses.**  The row's domain is `2 ≤ k` (the paper's "k ≥ 2 robots") and `f + 1 ≤ k` (its
"f ≤ k − 1").  The proof uses neither: `length_count` holds for every instance and has the one
hypothesis `Patrols alg w T`, that the strategy meets the goal with idle time `T`.

**Not vacuous.**  For every team `k`, `MetricGraph.tourStrategy_solves` gives a strategy that meets the
goal on every instance it admits.

**Scope of the model.**  Simple graphs: loops and parallel edges are not modelled
(`Assemble/Patrolling/MetricGraph.lean`).
-/

namespace MobilityMatters.Survey.Patrolling.GraphFaultyLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Patrolling.MetricGraph

noncomputable section

open Classical

/-! ## Points inside an edge -/

/-- The route through the vertices is at least `a + b` long when the two points are at least `a` and
`b` away from the ends of their edges. -/
theorem le_viaVertices {w : Instance} {p q : Pt w} {a b : ℝ} (hpU : a ≤ p.offU) (hpV : a ≤ p.offV)
    (hqU : b ≤ q.offU) (hqV : b ≤ q.offV) : a + b ≤ viaVertices p q := by
  have h5 := vdist_nonneg w p.u q.u
  have h6 := vdist_nonneg w p.u q.v
  have h7 := vdist_nonneg w p.v q.u
  have h8 := vdist_nonneg w p.v q.v
  unfold viaVertices
  exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

/-- **A point inside an edge has only two representations**: a point at distance `0` from it is the
same point of the same edge, in one of the two orientations. -/
theorem rep_of_pdist_eq_zero {w : Instance} {q p : Pt w} (hU : 0 < p.offU) (hV : 0 < p.offV)
    (h : pdist q p = 0) :
    (q.u = p.u ∧ q.v = p.v ∧ q.t = p.t) ∨ (q.u = p.v ∧ q.v = p.u ∧ q.t = 1 - p.t) := by
  have hvia : 0 < viaVertices q p := by
    have h1 := le_viaVertices q.offU_nonneg q.offV_nonneg
      (min_le_left p.offU p.offV) (min_le_right p.offU p.offV)
    have h2 := lt_min hU hV
    linarith
  have hzero : ∀ x : ℝ, min (|x| * q.edgeLen) (viaVertices q p) = 0 → x = 0 := by
    intro x hx
    rcases min_choice (|x| * q.edgeLen) (viaVertices q p) with e | e
    · rw [e] at hx
      rcases mul_eq_zero.1 hx with h0 | h0
      · exact abs_eq_zero.1 h0
      · exact absurd h0 q.edgeLen_pos.ne'
    · rw [e] at hx
      exact absurd hx hvia.ne'
  unfold pdist at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1.1, h1.2, sub_eq_zero.1 (hzero _ h)⟩
  · exact Or.inr ⟨h2.1, h2.2, sub_eq_zero.1 (hzero _ h)⟩
  · exact absurd h hvia.ne'

/-- **Separation.**  Let `p` and `q` be at least `c/2` away from the ends of their edges and, if they
lie on one edge, at least `c` apart along it.  Then two robot positions at distance `0` from `p`
and from `q` are at least `c` apart. -/
theorem sep {w : Instance} {c : ℝ} (hc : 0 < c) {p q p' q' : Pt w}
    (hp : pdist p' p = 0) (hq : pdist q' q = 0)
    (hpU : c / 2 ≤ p.offU) (hpV : c / 2 ≤ p.offV) (hqU : c / 2 ≤ q.offU) (hqV : c / 2 ≤ q.offV)
    (hne : s(p.u, p.v) = s(q.u, q.v) → p.u = q.u ∧ p.v = q.v ∧ c ≤ |p.offU - q.offU|) :
    c ≤ pdist p' q' := by
  have hrep : ∀ {a b : Pt w}, c / 2 ≤ a.offU → c / 2 ≤ a.offV → pdist b a = 0 →
      s(b.u, b.v) = s(a.u, a.v) ∧ b.edgeLen = a.edgeLen ∧ c / 2 ≤ b.offU ∧ c / 2 ≤ b.offV ∧
      ((b.u = a.u ∧ b.v = a.v ∧ b.t = a.t) ∨ (b.u = a.v ∧ b.v = a.u ∧ b.t = 1 - a.t)) := by
    intro a b haU haV hab
    have hr := rep_of_pdist_eq_zero (by linarith) (by linarith) hab
    have hs : s(b.u, b.v) = s(a.u, a.v) := by
      rcases hr with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    have hl : b.edgeLen = a.edgeLen := by unfold Pt.edgeLen; rw [hs]
    refine ⟨hs, hl, ?_, ?_, hr⟩ <;> unfold Pt.offU Pt.offV at * <;> rw [hl] <;>
      rcases hr with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> rw [h3] <;> linarith
  obtain ⟨hps, hpl, hpU', hpV', hpr⟩ := hrep hpU hpV hp
  obtain ⟨hqs, hql, hqU', hqV', hqr⟩ := hrep hqU hqV hq
  have hvia : c ≤ viaVertices p' q' := by
    have := le_viaVertices hpU' hpV' hqU' hqV'
    linarith
  -- on one edge, the direct route
  have hdirect : s(p'.u, p'.v) = s(q'.u, q'.v) →
      p.u = q.u ∧ p.v = q.v ∧ c ≤ |p.t - q.t| * p'.edgeLen := by
    intro hs
    have hs' : s(p.u, p.v) = s(q.u, q.v) := hps.symm.trans (hs.trans hqs)
    obtain ⟨hu, hv, hd⟩ := hne hs'
    have hl : q.edgeLen = p.edgeLen := by unfold Pt.edgeLen; rw [hs']
    refine ⟨hu, hv, hd.trans (le_of_eq ?_)⟩
    unfold Pt.offU
    rw [hl, hpl, ← sub_mul, abs_mul, abs_of_pos p.edgeLen_pos]
  unfold pdist
  split_ifs with h1 h2
  · obtain ⟨hu, hv, hd⟩ := hdirect (by rw [h1.1, h1.2])
    refine le_min ?_ hvia
    rcases hpr with ⟨a1, _, a3⟩ | ⟨a1, _, a3⟩ <;> rcases hqr with ⟨b1, _, b3⟩ | ⟨b1, _, b3⟩
    · rw [a3, b3]; exact hd
    · exact absurd (hu.symm.trans (a1.symm.trans (h1.1.trans b1))) q.adj.ne
    · exact absurd (b1.symm.trans (h1.1.symm.trans (a1.trans hv))) q.adj.ne
    · rw [a3, b3, show 1 - p.t - (1 - q.t) = -(p.t - q.t) by ring, abs_neg]; exact hd
  · obtain ⟨hu, hv, hd⟩ := hdirect (by rw [h2.1, h2.2, Sym2.eq_swap])
    refine le_min ?_ hvia
    rcases hpr with ⟨a1, _, a3⟩ | ⟨a1, _, a3⟩ <;> rcases hqr with ⟨_, b2, b3⟩ | ⟨_, b2, b3⟩
    · exact absurd (hu.symm.trans (a1.symm.trans (h2.1.trans b2))) q.adj.ne
    · rw [a3, b3, show p.t - (1 - (1 - q.t)) = p.t - q.t by ring]; exact hd
    · rw [a3, b3, show 1 - p.t - (1 - q.t) = -(p.t - q.t) by ring, abs_neg]; exact hd
    · exact absurd (b2.symm.trans (h2.1.symm.trans (a1.trans hv))) q.adj.ne
  · exact hvia

/-! ## The grid -/

/-- One endpoint of each edge, chosen once. -/
def endU {n : ℕ} (e : Sym2 (Fin n)) : Fin n := (Quot.out e).1

/-- The other endpoint of each edge. -/
def endV {n : ℕ} (e : Sym2 (Fin n)) : Fin n := (Quot.out e).2

theorem mk_ends {n : ℕ} (e : Sym2 (Fin n)) : s(endU e, endV e) = e := Quot.out_eq e

/-- `p` is the grid point number `j` of the edge `e`: at arc length `c(j + 1/2)` from `endU e`, and
at least `c/2` from `endV e`. -/
def IsGrid {w : Instance} (c : ℝ) (p : Pt w) (x : (_ : Sym2 (Fin w.n)) × ℕ) : Prop :=
  p.u = endU x.1 ∧ p.v = endV x.1 ∧ p.offU = c * (x.2 + 1 / 2) ∧ c / 2 ≤ p.offV

/-- The indices of the grid: `⌊len e / c⌋` points on each edge `e`. -/
def grid (w : Instance) (c : ℝ) : Finset ((_ : Sym2 (Fin w.n)) × ℕ) :=
  w.G.edgeFinset.sigma fun e => Finset.range ⌊w.len e / c⌋₊

/-- Every index of the grid has its point. -/
theorem exists_isGrid (w : Instance) {c : ℝ} (hc : 0 < c) {x : (_ : Sym2 (Fin w.n)) × ℕ}
    (hx : x ∈ grid w c) : ∃ p : Pt w, IsGrid c p x := by
  obtain ⟨e, j⟩ := x
  obtain ⟨he, hj⟩ := Finset.mem_sigma.1 hx
  have he' : e ∈ w.G.edgeSet := SimpleGraph.mem_edgeFinset.1 he
  have hL := w.len_pos e he'
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ w.len e / c :=
    (Nat.le_floor_iff (div_nonneg hL.le hc.le)).1 (Finset.mem_range.1 hj)
  rw [le_div_iff₀ hc] at hj'
  push_cast at hj'
  have hadj : w.G.Adj (endU e) (endV e) := by
    rw [← SimpleGraph.mem_edgeSet, mk_ends]; exact he'
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx0 : 0 ≤ c * ((j : ℝ) + 1 / 2) := by positivity
  refine ⟨⟨endU e, endV e, hadj, c * (j + 1 / 2) / w.len e,
    div_nonneg hx0 hL.le, (div_le_one hL).2 (by nlinarith)⟩, rfl, rfl, ?_, ?_⟩
  · show c * ((j : ℝ) + 1 / 2) / w.len e * w.len s(endU e, endV e) = _
    rw [mk_ends, div_mul_cancel₀ _ hL.ne']
  · show c / 2 ≤ (1 - c * ((j : ℝ) + 1 / 2) / w.len e) * w.len s(endU e, endV e)
    rw [mk_ends, sub_mul, div_mul_cancel₀ _ hL.ne']
    nlinarith

/-- **Positions at two different grid points are at least `c` apart.** -/
theorem grid_sep {w : Instance} {c : ℝ} (hc : 0 < c) {x y : (_ : Sym2 (Fin w.n)) × ℕ} (hxy : x ≠ y)
    {p q p' q' : Pt w} (hpx : IsGrid c p x) (hqy : IsGrid c q y)
    (hp : pdist p' p = 0) (hq : pdist q' q = 0) : c ≤ pdist p' q' := by
  obtain ⟨e, i⟩ := x
  obtain ⟨e', j⟩ := y
  obtain ⟨p1, p2, p3, p4⟩ := hpx
  obtain ⟨q1, q2, q3, q4⟩ := hqy
  dsimp only at p1 p2 p3 q1 q2 q3
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine sep hc hp hq (by rw [p3]; nlinarith) p4 (by rw [q3]; nlinarith) q4 ?_
  intro hs
  rw [p1, p2, q1, q2, mk_ends, mk_ends] at hs
  subst hs
  refine ⟨p1.trans q1.symm, p2.trans q2.symm, ?_⟩
  have hij : (i : ℤ) - j ≠ 0 := fun h => hxy (by rw [show i = j by omega])
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast Int.one_le_abs hij
  rw [p3, q3, show c * ((i : ℝ) + 1 / 2) - c * (j + 1 / 2) = c * (i - j) by ring, abs_mul,
    abs_of_pos hc]
  nlinarith

/-- The grid has at least `(|E| - mc)/c` points, `m` the number of edges. -/
theorem le_grid_card (w : Instance) {c : ℝ} (hc : 0 < c) :
    edgesLength w - w.G.edgeFinset.card * c ≤ (grid w c).card * c := by
  unfold grid edgesLength
  rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Finset.card_range]
  have h := (div_lt_iff₀ hc).1 (Nat.lt_floor_add_one (w.len e / c))
  linarith

/-! ## The count -/

/-- **One robot visits few grid points**: a robot of speed at most `1` that visits the grid points of
`A` during `[0, T]` has `|A| c ≤ c + T`. -/
theorem robot_count {w : Instance} {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (γ : ℝ → Pt w)
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → pdist (γ s) (γ t) ≤ |s - t|)
    (A : Finset ((_ : Sym2 (Fin w.n)) × ℕ))
    (hA : ∀ x ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ∃ p : Pt w, IsGrid c p x ∧ pdist (γ t) p = 0) :
    (A.card : ℝ) * c ≤ c + T := by
  choose! τ h0 h1 p hp hv using hA
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c ≤ |τ x - τ y| := fun x hx y hy hxy =>
    (grid_sep hc hxy (hp x hx) (hp y hy) (hv x hx) (hv y hy)).trans
      (hγ _ _ (h0 x hx) (h0 y hy))
  have hinj : Set.InjOn τ A := by
    intro x hx y hy hxy
    by_contra hne
    have h := hsep x hx y hy hne
    rw [hxy, sub_self, abs_zero] at h
    linarith
  rw [← Finset.card_image_of_injOn hinj]
  refine CircleLower.card_mul_le_of_separated hc (A.image τ) T hT ?_ ?_
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨h0 x hx, h1 x hx⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact hsep x hx y hy fun h => hab (by rw [h])

/-- A strategy cannot patrol an instance with a negative idle time. -/
theorem idle_nonneg {alg : Strategy} {w : Instance} {T : ℝ} (h : Patrols alg w T) : 0 ≤ T := by
  obtain ⟨p⟩ := Pt.nonempty w
  have h1 := h.2 p 0 le_rfl
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) h1)
  obtain ⟨t, h2, h3, _⟩ := (Finset.mem_filter.1 hi).2
  linarith

/-- **The count on the grid of step `c`**: every grid point has `f + 1` visitors in the window
`[0, T]`, and each of the `k` robots visits at most `1 + T/c` grid points. -/
theorem grid_ineq {alg : Strategy} {w : Instance} {T : ℝ} (h : Patrols alg w T) {c : ℝ}
    (hc : 0 < c) :
    ((w.f : ℝ) + 1) * (edgesLength w - w.G.edgeFinset.card * c) ≤ alg.k * (c + T) := by
  have hT := idle_nonneg h
  let V : ((_ : Sym2 (Fin w.n)) × ℕ) → Fin alg.k → Prop := fun x i =>
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ∃ p : Pt w, IsGrid c p x ∧ pdist (alg.traj w i t) p = 0
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow V
    (s := grid w c) (t := (Finset.univ : Finset (Fin alg.k)))
  have hlow : (grid w c).card * (w.f + 1) ≤
      ∑ x ∈ grid w c, (Finset.univ.bipartiteAbove V x).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨p, hp⟩ := exists_isGrid w hc hx
    refine (h.2 p 0 le_rfl).trans (Finset.card_le_card fun i hi => ?_)
    obtain ⟨t, h1, h2, h3⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, t, h1, by linarith, p, hp, h3⟩
  have hup : ∀ i : Fin alg.k, (((grid w c).bipartiteBelow V i).card : ℝ) * c ≤ c + T := fun i =>
    robot_count hc hT (alg.traj w i) (h.1 i) _ fun x hx => (Finset.mem_filter.1 hx).2
  have hf : (0 : ℝ) ≤ (w.f : ℝ) + 1 := by positivity
  calc ((w.f : ℝ) + 1) * (edgesLength w - w.G.edgeFinset.card * c)
      ≤ ((w.f : ℝ) + 1) * ((grid w c).card * c) :=
        mul_le_mul_of_nonneg_left (le_grid_card w hc) hf
    _ = (((grid w c).card * (w.f + 1) : ℕ) : ℝ) * c := by push_cast; ring
    _ ≤ ((∑ i : Fin alg.k, ((grid w c).bipartiteBelow V i).card : ℕ) : ℝ) * c := by
        rw [← hdouble]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlow) hc.le
    _ = ∑ i : Fin alg.k, (((grid w c).bipartiteBelow V i).card : ℝ) * c := by
        rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ _i : Fin alg.k, (c + T) := Finset.sum_le_sum fun i _ => hup i
    _ = alg.k * (c + T) := by simp [mul_add]

/-- **[Czyzowicz2017Patrolmen] Lemma 1, p. 932, for the set of all edges**: if `k` robots patrol the
graph with fault-tolerant idle time `T`, then `(f+1)|E| ≤ kT`. -/
theorem length_count {alg : Strategy} {w : Instance} {T : ℝ} (h : Patrols alg w T) :
    ((w.f : ℝ) + 1) * edgesLength w ≤ alg.k * T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = alg.k + ((w.f : ℝ) + 1) * w.G.edgeFinset.card + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hc : 0 < ε / D := div_pos hε hD0
  have h1 := grid_ineq h hc
  have h2 : ε / D * D = ε := div_mul_cancel₀ _ hD0.ne'
  have h3 : ε / D * D = ε / D * alg.k + ((w.f : ℝ) + 1) * (w.G.edgeFinset.card * (ε / D)) + ε / D := by
    rw [hD]; ring
  nlinarith

/-- **[Czyzowicz2017Patrolmen] Theorem 3, p. 933, the lower half**: every strategy that patrols every
graph it admits has idle time at least `(f+1)|E|/k` on each of them, for every `k ≥ 2` and
`f ≤ k - 1`. -/
theorem obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0 :
    Claims.patrolling.obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0_at_model := by
  refine RNeedsAt.of_attained fun alg hsol w hw _ => ⟨w, hw, rfl, ?_⟩
  have hk : alg.k = w.k := hw
  have h : ((w.f : ℝ) + 1) * edgesLength w ≤ alg.k * alg.bound w := length_count (hsol w hw)
  have hpos : (0 : ℝ) < w.k := by exact_mod_cast w.one_le_k
  show ((w.f : ℝ) + 1) * edgesLength w / (w.k : ℝ) ≤ alg.bound w
  rw [div_le_iff₀ hpos, mul_comm (alg.bound w), ← hk]
  exact h

end

end MobilityMatters.Survey.Patrolling.GraphFaultyLower
