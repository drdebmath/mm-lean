module

public import MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush

@[expose] public section

/-!
# Energy delivery: a weighted path graph is a segment of the line

Hub task 903 (split). [Anaya2014Convergecast] works on "a line of length ℓ" (Section 2, PDF
p. 5). The model's instance is a graph on `Fin n` with positive edge weights; when it is a path
(`IsPath`), the prefix sums of the weights along the path give a coordinate `C` (an inner point
`inner u v t` of an edge sits at distance `t` from `u` towards `v`) and every coordinate in
`[lo, hi]` is a valid point (`pt`), so the model's distance `pdist` is the distance on the line.

| Source | Lean name | Status |
|---|---|---|
| A path with positive weights is a line segment (p. 5, standing assumption) | `exists_lineChart` | PROVED (helpers `coordX`, `chartC`, `chartPt`, `ndist_ge`, `ndist_lab_le`, `pdist_ge`, `pdist_pt_le`) |
-/

namespace MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformChart

open MobilityMatters.Assemble.EnergyDelivery
open MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush

/-- The weight of the edge between the path labels `m` and `m + 1` (`0` past the end). -/
noncomputable def gapW (w : EInstance) (f : Fin w.n ≃ Fin w.n) (m : ℕ) : ℝ :=
  if h : m + 1 < w.n then w.wt s(f.symm ⟨m, by omega⟩, f.symm ⟨m + 1, h⟩) else 0

/-- The coordinate of the path label `j`: the prefix sum of the edge weights. -/
noncomputable def coordX (w : EInstance) (f : Fin w.n ≃ Fin w.n) : ℕ → ℝ
  | 0 => 0
  | m + 1 => coordX w f m + gapW w f m

/-- The coordinate of a point of the graph. -/
noncomputable def chartC (w : EInstance) (f : Fin w.n ≃ Fin w.n) : Pt w.n → ℝ
  | .node v => coordX w f (f v)
  | .inner u v t =>
      if (f u).val < (f v).val then coordX w f (f u) + t else coordX w f (f u) - t

/-- The node with path label `m` (clamped to the last label). -/
noncomputable def lab (w : EInstance) (f : Fin w.n ≃ Fin w.n) (hn : 0 < w.n) (m : ℕ) : Fin w.n :=
  f.symm ⟨min m (w.n - 1), by omega⟩

/-- The largest path label whose coordinate is at most `r`. -/
noncomputable def idxJ (w : EInstance) (f : Fin w.n ≃ Fin w.n) (r : ℝ) : ℕ :=
  Nat.findGreatest (fun j => coordX w f j ≤ r) (w.n - 1)

/-- The point of the graph at coordinate `r`. -/
noncomputable def chartPt (w : EInstance) (f : Fin w.n ≃ Fin w.n) (hn : 0 < w.n) (r : ℝ) :
    Pt w.n :=
  if coordX w f (idxJ w f r) = r then .node (lab w f hn (idxJ w f r))
  else .inner (lab w f hn (idxJ w f r)) (lab w f hn (idxJ w f r + 1)) (r - coordX w f (idxJ w f r))

/-- The path label of `lab w f hn m` is `m` itself, provided `m < w.n`. Here `hn`
supplies the non-emptiness needed by `lab`, and `hm` makes the clamp
`min m (w.n - 1)` in the definition of `lab` inactive, so applying `f` to the
node with label `m` recovers `m`. -/
theorem lab_val (w : EInstance) (f : Fin w.n ≃ Fin w.n) (hn : 0 < w.n) {m : ℕ} (hm : m < w.n) :
    (f (lab w f hn m)).val = m := by
  simp only [lab, Equiv.apply_symm_apply]
  omega

/-- `lab` is inverse to taking the path label: for every node `v`, `lab w f hn`
at `(f v).val` is `v` itself. The hypothesis `hn` is the non-emptiness needed
by `lab`; no bound on `(f v).val` is needed since it is a label of a node. -/
theorem lab_f (w : EInstance) (f : Fin w.n ≃ Fin w.n) (hn : 0 < w.n) (v : Fin w.n) :
    lab w f hn (f v).val = v := by
  unfold lab
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by have := (f v).isLt; simp only; omega)

/-- If `u` and `v` have consecutive path labels `m` and `m + 1` under `f`, then
`gapW w f m` is the weight `w.wt s(u, v)` of the edge between them. The
hypotheses `hu` and `hv` identify the two nodes with the preimages used in the
definition of `gapW`; no positivity or adjacency hypothesis is needed. -/
theorem gapW_eq (w : EInstance) (f : Fin w.n ≃ Fin w.n) {m : ℕ} {u v : Fin w.n}
    (hu : (f u).val = m) (hv : (f v).val = m + 1) : gapW w f m = w.wt s(u, v) := by
  have hlt : m + 1 < w.n := by have := (f v).isLt; omega
  have h1 : f.symm ⟨m, by omega⟩ = u := (Equiv.symm_apply_eq f).2 (Fin.ext hu.symm)
  have h2 : f.symm ⟨m + 1, hlt⟩ = v := (Equiv.symm_apply_eq f).2 (Fin.ext hv.symm)
  simp only [gapW, dite_eq_left hlt, h1, h2]

/-- When `m + 1 < w.n`, the gap `gapW w f m` is positive. Here `hwt` says every
edge of `w.G` has positive weight, and `hf` says adjacency in `w.G` is exactly
that the `f`-labels differ by one; together they make the edge between the
nodes of labels `m` and `m + 1` an edge of `w.G`, so `gapW w f m` is its
positive weight. -/
theorem gapW_pos (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e) (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {m : ℕ} (hm : m + 1 < w.n) : 0 < gapW w f m := by
  have hadj : w.G.Adj (f.symm ⟨m, by omega⟩) (f.symm ⟨m + 1, hm⟩) :=
    (hf _ _).2 (Or.inl (by simp))
  simp only [gapW, dite_eq_left hm]
  exact hwt _ ((SimpleGraph.mem_edgeSet _).2 hadj)

/-- For every `m`, the gap `gapW w f m` is non-negative. Under `hwt` (every
edge of `w.G` has positive weight) and `hf` (adjacency is exactly consecutive
`f`-labels), this follows from `gapW_pos` when `m + 1 < w.n`; past the end,
`gapW` is `0` by definition. -/
theorem gapW_nonneg (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e) (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    (m : ℕ) : 0 ≤ gapW w f m := by
  by_cases hm : m + 1 < w.n
  · exact (gapW_pos w hwt f hf hm).le
  · simp [gapW, dite_eq_right hm]

/-- The coordinate `coordX w f` is monotone in the path label: `i ≤ j` implies
`coordX w f i ≤ coordX w f j`. The hypotheses `hwt` and `hf` give that every
step adds the non-negative gap `gapW`; no upper bound on `i` or `j` is needed. -/
theorem coordX_mono (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e) (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {i j : ℕ} (hij : i ≤ j) : coordX w f i ≤ coordX w f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := gapW_nonneg w hwt f hf j
    simp only [coordX]
    linarith

/-- The coordinate `coordX w f` is strictly monotone on the valid labels:
if `i < j` and `j ≤ w.n - 1`, then `coordX w f i < coordX w f j`. The
hypotheses `hwt` and `hf` give positivity of the last gap, from label `j - 1`
to `j`, and monotonicity for the earlier steps; `hj` ensures that last step is
a genuine edge of the path. -/
theorem coordX_strict (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e)
    (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {i j : ℕ} (hij : i < j) (hj : j ≤ w.n - 1) : coordX w f i < coordX w f j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h1 := coordX_mono w hwt f hf (show i ≤ k by omega)
  have h2 := gapW_pos w hwt f hf (show k + 1 < w.n by omega)
  simp only [coordX]
  linarith

/-- Order on path labels is reflected by the coordinate: if `i ≤ w.n - 1`
and `coordX w f i ≤ coordX w f j`, then `i ≤ j`. Under `hwt` and `hf`, the
conclusion is the contrapositive of `coordX_strict`: were `j < i`, the
coordinate at `j` would be strictly smaller than the coordinate at `i`. -/
theorem le_of_coordX_le (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e)
    (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {i j : ℕ} (hi : i ≤ w.n - 1) (h : coordX w f i ≤ coordX w f j) : i ≤ j := by
  by_contra hc
  have := coordX_strict w hwt f hf (show j < i by omega) hi
  linarith

/-- Adjacent nodes have consecutive path labels, and the coordinate of the
node with the larger label is the coordinate of the other plus the edge weight
`w.wt s(u, v)`. The hypothesis `hf` characterizes adjacency by `f`-labels
differing by one; `h` says `u` and `v` are adjacent. The two cases are the
two possible directions of the label step. No positivity hypothesis is used. -/
theorem adj_cases (w : EInstance) (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {u v : Fin w.n} (h : w.G.Adj u v) :
    ((f u).val + 1 = (f v).val ∧
        coordX w f (f v) = coordX w f (f u) + w.wt s(u, v)) ∨
      ((f v).val + 1 = (f u).val ∧
        coordX w f (f u) = coordX w f (f v) + w.wt s(u, v)) := by
  rcases (hf u v).1 h with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    rw [← h1, coordX, gapW_eq w f rfl h1.symm]
  · refine Or.inr ⟨h1, ?_⟩
    rw [← h1, coordX, gapW_eq w f rfl h1.symm, Sym2.eq_swap]

/-- Every walk weighs at least the coordinate gap of its ends. -/
theorem walk_sum_ge (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e) (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {u v : Fin w.n} (p : w.G.Walk u v) :
    |coordX w f (f u) - coordX w f (f v)| ≤ (p.edges.map w.wt).sum := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    have h3 := abs_sub_le (coordX w f (f a)) (coordX w f (f b)) (coordX w f (f c))
    have h4 : |coordX w f (f a) - coordX w f (f b)| ≤ w.wt s(a, b) := by
      have hw0 := hwt _ ((SimpleGraph.mem_edgeSet _).2 h)
      rw [abs_le]
      rcases adj_cases w f hf h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> constructor <;> linarith
    linarith

/-- The coordinate gap is a lower bound for the graph distance: for all nodes
`u v`, `|coordX w f (f u) - coordX w f (f v)| ≤ ndist w u v`. Here `hconn`
guarantees a walk between `u` and `v`, and `hwt` and `hf` give, via
`walk_sum_ge`, that every walk weighs at least the coordinate gap of its ends. -/
theorem ndist_ge (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e) (hconn : w.G.Connected) (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    (u v : Fin w.n) : |coordX w f (f u) - coordX w f (f v)| ≤ ndist w u v := by
  have : Nonempty (w.G.Walk u v) := hconn.preconnected u v
  exact le_ciInf fun p => walk_sum_ge w hwt f hf p

/-- The distance `ndist w u v` is at most the weight of any given walk `p`
from `u` to `v`: `ndist w u v ≤ (p.edges.map w.wt).sum`. The hypotheses `hwt`
and `hf` are those used to bound a walk's weight below by its coordinate gap;
no connectivity hypothesis is needed since `p` itself is a walk. -/
theorem ndist_le_walk (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e) (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {u v : Fin w.n} (p : w.G.Walk u v) : ndist w u v ≤ (p.edges.map w.wt).sum := by
  refine ciInf_le ⟨0, ?_⟩ p
  rintro _ ⟨q, rfl⟩
  exact (abs_nonneg _).trans (walk_sum_ge w hwt f hf q)

/-- The walk along the path from label `i` to label `j ≥ i`. -/
theorem exists_walk_lab (w : EInstance) (f : Fin w.n ≃ Fin w.n) (hn : 0 < w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.n - 1) :
    ∃ p : w.G.Walk (lab w f hn i) (lab w f hn j),
      (p.edges.map w.wt).sum = coordX w f j - coordX w f i := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ j hij ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    have hl1 := lab_val w f hn (show j < w.n by omega)
    have hl2 := lab_val w f hn (show j + 1 < w.n by omega)
    have hadj : w.G.Adj (lab w f hn j) (lab w f hn (j + 1)) :=
      (hf _ _).2 (Or.inl (by rw [hl1, hl2]))
    refine ⟨p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
    rw [SimpleGraph.Walk.edges_append, List.map_append, List.sum_append, hp,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, coordX, gapW_eq w f hl1 hl2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- Both graph distances between the nodes of labels `i` and `j` are at most
the coordinate difference `coordX w f j - coordX w f i`. The hypotheses `hij`
(`i ≤ j`) and `hj` (`j ≤ w.n - 1`) put the path segment from `i` to `j` inside
the graph; `hwt` and `hf` make the walk along that segment have exactly that
coordinate difference, and `hn` is the non-emptiness needed by `lab`. -/
theorem ndist_lab_le (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e) (f : Fin w.n ≃ Fin w.n) (hn : 0 < w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.n - 1) :
    ndist w (lab w f hn i) (lab w f hn j) ≤ coordX w f j - coordX w f i ∧
      ndist w (lab w f hn j) (lab w f hn i) ≤ coordX w f j - coordX w f i := by
  obtain ⟨p, hp⟩ := exists_walk_lab w f hn hf hij hj
  refine ⟨hp ▸ ndist_le_walk w hwt f hf p, ?_⟩
  have := ndist_le_walk w hwt f hf p.reverse
  rwa [SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse, hp] at this

/-! ## `minList` -/

theorem foldl_min_le (l : List ℝ) : ∀ a : ℝ, l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (min a b)
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hx

theorem minList_le_of_mem {l : List ℝ} {x : ℝ} (hx : x ∈ l) : minList l ≤ x := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    obtain ⟨h1, h2⟩ := foldl_min_le l a
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

theorem le_foldl_min (D : ℝ) (l : List ℝ) : ∀ a : ℝ, D ≤ a → (∀ x ∈ l, D ≤ x) → D ≤ l.foldl min a := by
  induction l with
  | nil => intro a ha _; simpa using ha
  | cons b l ih =>
    intro a ha hl
    exact ih (min a b) (le_min ha (hl b (List.mem_cons_self ..)))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem le_minList {D : ℝ} {l : List ℝ} (hne : l ≠ []) (h : ∀ x ∈ l, D ≤ x) : D ≤ minList l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l =>
    exact le_foldl_min D l a (h a (List.mem_cons_self ..)) (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## `pdist` -/

theorem pdist_le_cand (w : EInstance) {x y : Pt w.n} {a b : Fin w.n} {da db : ℝ}
    (ha : (a, da) ∈ ends w x) (hb : (b, db) ∈ ends w y) :
    pdist w x y ≤ da + ndist w a b + db := by
  unfold pdist
  apply minList_le_of_mem
  exact List.mem_append_left _ (List.mem_map.2 ⟨((a, da), (b, db)), List.mem_product.2 ⟨ha, hb⟩, rfl⟩)

theorem pdist_same_edge (w : EInstance) (u v : Fin w.n) (t t' : ℝ) :
    pdist w (.inner u v t) (.inner u v t') ≤ |t - t'| := by
  unfold pdist
  apply minList_le_of_mem
  simp

theorem ends_nonempty (w : EInstance) (x : Pt w.n) : ∃ e, e ∈ ends w x := by
  cases x <;> simp [ends]

theorem ends_bound (w : EInstance) (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {x : Pt w.n} (hx : x.Valid w) {a : Fin w.n} {da : ℝ} (h : (a, da) ∈ ends w x) :
    |chartC w f x - coordX w f (f a)| ≤ da := by
  cases x with
  | node v =>
    simp only [ends, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [chartC]
  | inner u v t =>
    obtain ⟨hadj, ht0, ht1⟩ := hx
    simp only [ends, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    simp only [chartC]
    rw [abs_le]
    rcases adj_cases w f hf hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left (by omega)]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
    · rw [ite_eq_right (by omega)]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith

theorem pdist_ge (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e) (hconn : w.G.Connected) (f : Fin w.n ≃ Fin w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    (x y : Pt w.n) (hx : x.Valid w) (hy : y.Valid w) :
    |chartC w f x - chartC w f y| ≤ pdist w x y := by
  unfold pdist
  obtain ⟨⟨a0, d0⟩, h0⟩ := ends_nonempty w x
  obtain ⟨⟨b0, e0⟩, h0'⟩ := ends_nonempty w y
  apply le_minList (List.ne_nil_of_mem (List.mem_append_left _
    (List.mem_map.2 ⟨((a0, d0), (b0, e0)), List.mem_product.2 ⟨h0, h0'⟩, rfl⟩)))
  intro z hz
  rcases List.mem_append.1 hz with hz1 | hz2
  · obtain ⟨⟨⟨a, da⟩, ⟨b, db⟩⟩, hab, rfl⟩ := List.mem_map.1 hz1
    obtain ⟨ha, hb⟩ := List.mem_product.1 hab
    have h1 := ends_bound w f hf hx ha
    have h2 := ends_bound w f hf hy hb
    have h3 := ndist_ge w hwt hconn f hf a b
    have h4 := abs_sub_le (chartC w f x) (coordX w f (f a)) (chartC w f y)
    have h5 := abs_sub_le (coordX w f (f a)) (coordX w f (f b)) (chartC w f y)
    have h6 := abs_sub_comm (chartC w f y) (coordX w f (f b))
    simp only
    linarith
  · clear hz
    cases x with
    | node v => simp at hz2
    | inner u v t =>
      cases y with
      | node v' => simp at hz2
      | inner u' v' t' =>
        obtain ⟨hadj, _, _⟩ := hx
        by_cases e1 : u = u' ∧ v = v'
        · obtain ⟨rfl, rfl⟩ := e1
          simp only [and_self, ite_true, List.mem_singleton] at hz2
          subst hz2
          simp only [chartC]
          split_ifs <;> [skip; rw [abs_sub_comm]] <;> exact le_of_eq (congrArg _ (by ring))
        · by_cases e2 : u = v' ∧ v = u'
          · obtain ⟨rfl, rfl⟩ := e2
            simp only [e1, and_self, ite_true, ite_false, List.mem_singleton] at hz2
            subst hz2
            simp only [chartC]
            rcases adj_cases w f hf hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
              exact le_of_eq (congrArg _ (by linarith))
            · rw [ite_eq_right (by omega), ite_eq_left (by omega), abs_sub_comm]
              exact le_of_eq (congrArg _ (by linarith))
          · simp [e1, e2] at hz2

/-! ## The section `chartPt` -/

theorem idxJ_le (w : EInstance) (f : Fin w.n ≃ Fin w.n) (r : ℝ) : idxJ w f r ≤ w.n - 1 :=
  Nat.findGreatest_le _

theorem idxJ_spec (w : EInstance) (f : Fin w.n ≃ Fin w.n) {r : ℝ} (hr : 0 ≤ r) :
    coordX w f (idxJ w f r) ≤ r :=
  Nat.findGreatest_spec (P := fun j => coordX w f j ≤ r) (Nat.zero_le _) (by simpa [coordX] using hr)

theorem le_idxJ (w : EInstance) (f : Fin w.n ≃ Fin w.n) {r : ℝ} {j : ℕ} (hj : j ≤ w.n - 1)
    (h : coordX w f j ≤ r) : j ≤ idxJ w f r :=
  Nat.le_findGreatest (P := fun j => coordX w f j ≤ r) hj h

theorem idxJ_mono (w : EInstance) (f : Fin w.n ≃ Fin w.n) {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') :
    idxJ w f r ≤ idxJ w f r' :=
  le_idxJ w f (idxJ_le w f r) ((idxJ_spec w f hr).trans h)

/-- The point at a coordinate that is not a node lies inside the edge after its label. -/
theorem idxJ_inner (w : EInstance) (f : Fin w.n ≃ Fin w.n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ coordX w f (w.n - 1)) (hne : coordX w f (idxJ w f r) ≠ r) :
    idxJ w f r + 1 ≤ w.n - 1 ∧ coordX w f (idxJ w f r) < r ∧ r < coordX w f (idxJ w f r + 1) := by
  have h1 := idxJ_spec w f hr0
  have h2 := idxJ_le w f r
  have hlt : idxJ w f r < w.n - 1 := by
    rcases Nat.lt_or_ge (idxJ w f r) (w.n - 1) with h | h
    · exact h
    · exact absurd (le_antisymm h1 (by rw [show idxJ w f r = w.n - 1 by omega]; exact hr1)) hne
  refine ⟨hlt, lt_of_le_of_ne h1 hne, ?_⟩
  exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => coordX w f j ≤ r)
    (Nat.lt_succ_self _) hlt)

theorem wt_lab (w : EInstance) (f : Fin w.n ≃ Fin w.n) (hn : 0 < w.n) {j : ℕ}
    (hj : j + 1 ≤ w.n - 1) :
    w.wt s(lab w f hn j, lab w f hn (j + 1)) = coordX w f (j + 1) - coordX w f j := by
  rw [coordX, gapW_eq w f (lab_val w f hn (show j < w.n by omega))
    (lab_val w f hn (show j + 1 < w.n by omega))]
  ring

/-- **The distance between two points of the section is at most the coordinate distance.** -/
theorem pdist_pt_le (w : EInstance) (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e)
    (f : Fin w.n ≃ Fin w.n) (hn : 0 < w.n)
    (hf : ∀ u v, w.G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r' ≤ coordX w f (w.n - 1)) (hrr : r ≤ r') :
    pdist w (chartPt w f hn r) (chartPt w f hn r') ≤ r' - r ∧
      pdist w (chartPt w f hn r') (chartPt w f hn r) ≤ r' - r := by
  have hr0' : 0 ≤ r' := hr0.trans hrr
  have hr1' : r ≤ coordX w f (w.n - 1) := hrr.trans hr1
  set J := idxJ w f r with hJ
  set J' := idxJ w f r' with hJ'
  have hJN : J ≤ w.n - 1 := idxJ_le w f r
  have hJN' : J' ≤ w.n - 1 := idxJ_le w f r'
  have hXJ : coordX w f J ≤ r := idxJ_spec w f hr0
  have hXJ' : coordX w f J' ≤ r' := idxJ_spec w f hr0'
  have hJJ : J ≤ J' := idxJ_mono w f hr0 hrr
  have hmono := fun {i j : ℕ} (h : i ≤ j) => coordX_mono w hwt f hf h
  unfold chartPt
  rw [← hJ, ← hJ']
  by_cases hA : coordX w f J = r <;> by_cases hB : coordX w f J' = r'
  · rw [ite_eq_left hA, ite_eq_left hB]
    obtain ⟨n1, n2⟩ := ndist_lab_le w hwt f hn hf hJJ hJN'
    have c1 := pdist_le_cand w (x := .node (lab w f hn J)) (y := .node (lab w f hn J'))
      (a := lab w f hn J) (da := 0) (b := lab w f hn J') (db := 0)
      (by simp [ends]) (by simp [ends])
    have c2 := pdist_le_cand w (x := .node (lab w f hn J')) (y := .node (lab w f hn J))
      (a := lab w f hn J') (da := 0) (b := lab w f hn J) (db := 0)
      (by simp [ends]) (by simp [ends])
    constructor <;> linarith
  · rw [ite_eq_left hA, ite_eq_right hB]
    obtain ⟨_, _, _⟩ := idxJ_inner w f hr0' hr1 hB
    obtain ⟨n1, n2⟩ := ndist_lab_le w hwt f hn hf hJJ hJN'
    have c1 := pdist_le_cand w (x := .node (lab w f hn J))
      (y := .inner (lab w f hn J') (lab w f hn (J' + 1)) (r' - coordX w f J'))
      (a := lab w f hn J) (da := 0) (b := lab w f hn J') (db := r' - coordX w f J')
      (by simp [ends]) (by simp [ends])
    have c2 := pdist_le_cand w (y := .node (lab w f hn J))
      (x := .inner (lab w f hn J') (lab w f hn (J' + 1)) (r' - coordX w f J'))
      (a := lab w f hn J') (da := r' - coordX w f J') (b := lab w f hn J) (db := 0)
      (by simp [ends]) (by simp [ends])
    constructor <;> linarith
  · rw [ite_eq_right hA, ite_eq_left hB]
    obtain ⟨hJ1, hlo, hhi⟩ := idxJ_inner w f hr0 hr1' hA
    have hJJ1 : J + 1 ≤ J' := by
      rcases Nat.lt_or_ge J J' with h | h
      · exact h
      · have : J' = J := le_antisymm h hJJ
        rw [this] at hB
        linarith
    obtain ⟨n1, n2⟩ := ndist_lab_le w hwt f hn hf hJJ1 hJN'
    have hw := wt_lab w f hn hJ1
    have c1 := pdist_le_cand w (y := .node (lab w f hn J'))
      (x := .inner (lab w f hn J) (lab w f hn (J + 1)) (r - coordX w f J))
      (a := lab w f hn (J + 1)) (da := (w.wt s(lab w f hn J, lab w f hn (J + 1)) - (r - coordX w f J))) (b := lab w f hn J') (db := 0)
      (by simp [ends]) (by simp [ends])
    have c2 := pdist_le_cand w (x := .node (lab w f hn J'))
      (y := .inner (lab w f hn J) (lab w f hn (J + 1)) (r - coordX w f J))
      (a := lab w f hn J') (da := 0) (b := lab w f hn (J + 1)) (db := (w.wt s(lab w f hn J, lab w f hn (J + 1)) - (r - coordX w f J)))
      (by simp [ends]) (by simp [ends])
    constructor <;> linarith
  · rw [ite_eq_right hA, ite_eq_right hB]
    obtain ⟨hJ1, hlo, hhi⟩ := idxJ_inner w f hr0 hr1' hA
    obtain ⟨_, _, _⟩ := idxJ_inner w f hr0' hr1 hB
    rcases Nat.lt_or_ge J J' with h | h
    · obtain ⟨n1, n2⟩ := ndist_lab_le w hwt f hn hf (show J + 1 ≤ J' by omega) hJN'
      have hw := wt_lab w f hn hJ1
      have c1 := pdist_le_cand w
        (x := .inner (lab w f hn J) (lab w f hn (J + 1)) (r - coordX w f J))
        (y := .inner (lab w f hn J') (lab w f hn (J' + 1)) (r' - coordX w f J'))
        (a := lab w f hn (J + 1)) (da := (w.wt s(lab w f hn J, lab w f hn (J + 1)) - (r - coordX w f J))) (b := lab w f hn J')
        (db := r' - coordX w f J')
        (by simp [ends]) (by simp [ends])
      have c2 := pdist_le_cand w
        (y := .inner (lab w f hn J) (lab w f hn (J + 1)) (r - coordX w f J))
        (x := .inner (lab w f hn J') (lab w f hn (J' + 1)) (r' - coordX w f J'))
        (a := lab w f hn J') (da := r' - coordX w f J') (b := lab w f hn (J + 1))
        (db := (w.wt s(lab w f hn J, lab w f hn (J + 1)) - (r - coordX w f J)))
        (by simp [ends]) (by simp [ends])
      constructor <;> linarith
    · have hJe : J' = J := le_antisymm h hJJ
      rw [hJe]
      have c1 := pdist_same_edge w (lab w f hn J) (lab w f hn (J + 1)) (r - coordX w f J)
        (r' - coordX w f J)
      have c2 := pdist_same_edge w (lab w f hn J) (lab w f hn (J + 1)) (r' - coordX w f J)
        (r - coordX w f J)
      rw [show r - coordX w f J - (r' - coordX w f J) = -(r' - r) by ring, abs_neg,
        abs_of_nonneg (by linarith)] at c1
      rw [show r' - coordX w f J - (r - coordX w f J) = r' - r by ring,
        abs_of_nonneg (by linarith)] at c2
      exact ⟨c1, c2⟩

/-- **A connected weighted path is a segment of the line.** -/
theorem exists_lineChart (w : EInstance) (hconn : w.G.Connected)
    (hwt : ∀ e ∈ w.G.edgeSet, 0 < w.wt e) (hpath : IsPath w.G) :
    ∃ (C : Pt w.n → ℝ) (pt : ℝ → Pt w.n) (lo hi : ℝ), LineChart w C pt lo hi := by
  obtain ⟨f, hf⟩ := hpath
  have hn : 0 < w.n := by
    obtain ⟨v⟩ := hconn.nonempty
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  refine ⟨chartC w f, chartPt w f hn, 0, coordX w f (w.n - 1), ?_⟩
  refine ⟨pdist_ge w hwt hconn f hf, ?_, ?_, ?_⟩
  · intro v
    have hv : (f v).val ≤ w.n - 1 := by have := (f v).isLt; omega
    have h0 : coordX w f 0 = 0 := rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 ≤ coordX w f (f v)
      rw [← h0]; exact coordX_mono w hwt f hf (Nat.zero_le _)
    · exact coordX_mono w hwt f hf hv
    · show chartPt w f hn (coordX w f (f v)) = .node v
      have hJ : idxJ w f (coordX w f (f v)) = (f v).val := by
        apply le_antisymm
        · exact le_of_coordX_le w hwt f hf (idxJ_le w f _)
            (idxJ_spec w f (by rw [← h0]; exact coordX_mono w hwt f hf (Nat.zero_le _)))
        · exact le_idxJ w f hv le_rfl
      unfold chartPt
      rw [hJ, ite_eq_left rfl, lab_f]
  · rintro r ⟨hr0, hr1⟩
    unfold chartPt
    by_cases hA : coordX w f (idxJ w f r) = r
    · rw [ite_eq_left hA]
      refine ⟨trivial, ?_⟩
      show coordX w f (f (lab w f hn (idxJ w f r))) = r
      rw [lab_val w f hn (by have := idxJ_le w f r; omega)]
      exact hA
    · rw [ite_eq_right hA]
      obtain ⟨hJ1, hlo, hhi⟩ := idxJ_inner w f hr0 hr1 hA
      have hl1 := lab_val w f hn (show idxJ w f r < w.n by omega)
      have hl2 := lab_val w f hn (show idxJ w f r + 1 < w.n by omega)
      have hw := wt_lab w f hn hJ1
      refine ⟨⟨(hf _ _).2 (Or.inl (by rw [hl1, hl2])), by linarith, by linarith⟩, ?_⟩
      show (if (f (lab w f hn (idxJ w f r))).val < (f (lab w f hn (idxJ w f r + 1))).val then _
        else _) = r
      rw [hl1, hl2, ite_eq_left (Nat.lt_succ_self _)]
      ring
  · rintro r ⟨hr0, hr1⟩ r' ⟨hr0', hr1'⟩
    rcases le_total r r' with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact (pdist_pt_le w hwt f hn hf hr0 hr1' h).1
    · rw [abs_of_nonneg (by linarith)]
      exact (pdist_pt_le w hwt f hn hf hr0' hr1 h).2

end MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformChart
