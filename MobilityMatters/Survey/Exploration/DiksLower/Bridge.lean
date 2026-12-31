module

public import MobilityMatters.Survey.Exploration.DiksLower.Abstract
public import MobilityMatters.Survey.Exploration.Models.TreesStop

@[expose] public section

/-!
# Proper trees as instances of `model_trees_stop`, and an agent with a bounded register as an abstract robot

The bridge between the abstract robots of `DiksLower/Abstract.lean` and the agents of the
generated model `model_trees_stop` ([Diks2004Tree], §3, used by `Survey/Exploration/DiksLower.lean`).

* **The instance of a proper tree.**  A proper tree `T` (`Abstract.ProperTree`) is the
  port-labelled tree on `Fin T.nodes.card` with degree bound `D = 3`: at a node of degree three the
  port `c` is the edge of colour `c` (symmetric labels: an edge between two nodes of degree three
  has the same port at both ends); a leaf has the port `0` (its invalid ports `1, 2` lead to its
  neighbour in `treePG`, but the engine reads a move through them as a stay and reports them as
  their own arrival ports, so the robot counts only moves through valid ports: `isLeave`); the
  agents start on the node `[]`.  It is admitted (`InstanceOk`), its degree
  bound is `3`, its size is `T.nodes.card`.
* **The agent with a register of at most `B` bits.**  The agent of `alg` reads, on a node of the
  instance, its own memory, the degree and the arrival ports — all functions of its memory and of
  `T.look` at its node.  While its register has at most `B` bits its memory ranges over a finite set
  of at most `2 ^ (B + C)` values (`C` depends on `alg` only: its states, its data, the entry port);
  the rounds in which it stays on its node are compressed by choosing the first `leave`
  with `Nat.find`, when one exists; if none exists, the abstract robot stops.  This is an abstract robot `R` (one more state for "the register
  has more than `B` bits").
* **The transfer.**  If `R` does not explore and stop `T`, then on the instance of `T` either `alg`
  fails, or its register exceeds `B` bits in the synchronous run, so its memory on the instance is
  more than `B` bits.
-/

namespace MobilityMatters.Survey.Exploration.DiksLower.Bridge

open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.DiksLower.Abstract

/-! ## §1. Words -/

/-- `mv g c` is never `g` itself: `mv` drops the head colour when it matches `c` and otherwise prepends `c`, so the result always differs in length or first letter. No hypothesis is needed. -/
theorem mv_ne (g : Node) (c : Fin 3) : mv g c ≠ g := by
  cases g with
  | nil => simp [mv]
  | cons c' t =>
    intro h
    have := congrArg List.length h
    by_cases hc : c' = c
    · simp [mv, hc] at this
    · simp [mv, hc] at this

/-- Moving along `c` twice returns to `g`, provided `hg : Reduced g`. The reducedness is needed when `g` starts with `c`: only then is the first move a tail-drop whose second move prepends `c` again; without it the second move would drop a further letter. -/
theorem mv_mv {g : Node} (hg : Reduced g) (c : Fin 3) : mv (mv g c) c = g := by
  cases g with
  | nil => simp [mv]
  | cons c' t =>
    by_cases hc : c' = c
    · subst hc
      cases t with
      | nil => simp [mv]
      | cons c'' t' =>
        have hne : c' ≠ c'' := by simp only [Reduced] at hg; exact hg.1
        simp [mv, Ne.symm hne]
    · simp [mv, hc]

/-- A move along any colour preserves reducedness: `mv g c` is reduced whenever `g` is. If the head matches `c`, the result is the tail, reduced by `hg`; otherwise `c` is prepended and differs from the head, so no equal neighbours are created. -/
theorem mv_reduced {g : Node} (hg : Reduced g) (c : Fin 3) : Reduced (mv g c) := by
  cases g with
  | nil => simp [mv, Reduced]
  | cons c' t =>
    by_cases hc : c' = c
    · simp only [mv, hc, ite_true]
      cases t with
      | nil => simp [Reduced]
      | cons c'' t' => simp only [Reduced] at hg; exact hg.2
    · simp only [mv, hc, ite_false, Reduced]
      exact ⟨Ne.symm hc, hg⟩

/-- A move along `c` either drops the first letter of `g` (when the head is `c`) or prepends `c`, in which case the tail of the result is `g`. No hypothesis is needed. -/
theorem mv_tail_or (g : Node) (c : Fin 3) : mv g c = g.tail ∨ (mv g c).tail = g := by
  cases g with
  | nil => right; simp [mv]
  | cons c' t =>
    by_cases hc : c' = c
    · left; simp [mv, hc]
    · right; simp [mv, hc]

/-- The colour is determined by the neighbour: if `mv g p = mv g q` then `p = q`. On the empty node both moves prepend, so the results' heads give `p = q`. On a nonempty node: if exactly one colour matches the head, one move drops it and the other prepends, so the lengths differ; if both match, `p = q` directly; if neither matches, both moves prepend and the heads `p` and `q` coincide. No hypothesis on `g` is needed. -/
theorem mv_colour_inj {g : Node} {p q : Fin 3} (h : mv g p = mv g q) : p = q := by
  cases g with
  | nil => simpa [mv] using h
  | cons c' t =>
    simp only [mv] at h
    split_ifs at h with hp hq hq
    · exact hp.symm.trans hq
    · have := congrArg List.length h
      simp only [List.length_cons] at this
      omega
    · have := congrArg List.length h
      simp only [List.length_cons] at this
      omega
    · exact (List.cons.inj h).1

/-- Moving from `t` along `c` prepends `c`, giving `c :: t`, provided `c :: t` is reduced, i.e. `c` differs from the head of `t` (when `t` is nonempty). That inequality is exactly what makes the move a prepend rather than dropping a head equal to `c`. -/
theorem mv_of_tail {c : Fin 3} {t : Node} (h : Reduced (c :: t)) : mv t c = c :: t := by
  cases t with
  | nil => simp [mv]
  | cons c'' t' =>
    have hne : c ≠ c'' := by simp only [Reduced] at h; exact h.1
    simp [mv, Ne.symm hne]

/-! ## §2. Proper trees -/

/-- The degree of any word `g` in `T` is at most three: `T.deg g` counts the colours `c` in the three-element type `Fin 3` with `mv g c ∈ T.nodes`, so it is at most the cardinality of `Finset.univ`. No membership hypothesis on `g` is needed. -/
theorem deg_le_three (T : ProperTree) (g : Node) : T.deg g ≤ 3 := by
  unfold ProperTree.deg
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- A word `g` that is a node of `T` has degree `1` or `3`, by `ProperTree.degree_one_or_three`. This is the defining one-or-three-neighbours property of a proper tree, restated through `T.deg`. -/
theorem deg_cases (T : ProperTree) {g : Node} (hg : g ∈ T.nodes) :
    T.deg g = 1 ∨ T.deg g = 3 :=
  T.degree_one_or_three g hg

/-- If `T.deg g = 3`, then every colour leads to a node of `T`: `mv g c ∈ T.nodes`. Since there are only three colours, degree three means all three neighbours are present; the proof is by counting, excluding `c` would leave at most two. -/
theorem mem_of_deg_three (T : ProperTree) {g : Node} (h : T.deg g = 3) (c : Fin 3) :
    mv g c ∈ T.nodes := by
  by_contra hc
  have hsub : Finset.univ.filter (fun c' : Fin 3 => mv g c' ∈ T.nodes) ⊆ Finset.univ.erase c := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro hxc
    subst hxc
    exact hc hx
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ c)] at hle
  unfold ProperTree.deg at h
  rw [h] at hle
  simp at hle

/-- A node `g` of `T` has at least one neighbour in `T`: some colour `c` has `mv g c ∈ T.nodes`. The degree is `1` or `3` by `deg_cases`, hence positive, so the filter defining `T.deg g` is nonempty. -/
theorem exists_mem (T : ProperTree) {g : Node} (hg : g ∈ T.nodes) : ∃ c, mv g c ∈ T.nodes := by
  have hpos : 0 < T.deg g := by rcases deg_cases T hg with h | h <;> omega
  unfold ProperTree.deg at hpos
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  exact ⟨c, (Finset.mem_filter.mp hc).2⟩

/-- The leaf colour of a node `g` of `T` leads back into `T`: `mv g (T.leafColour g) ∈ T.nodes`. `leafColour` picks the first of `0`, `1`, `2` whose move stays in `T`; if neither `0` nor `1` works, `exists_mem` forces `2` to work. -/
theorem leafColour_mem (T : ProperTree) {g : Node} (hg : g ∈ T.nodes) :
    mv g (T.leafColour g) ∈ T.nodes := by
  unfold ProperTree.leafColour
  by_cases h0 : mv g 0 ∈ T.nodes
  · simp [h0]
  · by_cases h1 : mv g 1 ∈ T.nodes
    · simp [h0, h1]
    · simp only [h0, h1, ite_false]
      obtain ⟨c, hc⟩ := exists_mem T hg
      fin_cases c
      · exact absurd hc h0
      · exact absurd hc h1
      · exact hc

/-- A node `g` of degree `1` has a unique colour leading into `T`: any two colours `c` and `d` with `mv g c ∈ T.nodes` and `mv g d ∈ T.nodes` are equal. This is because the filter counted by `T.deg g` is a singleton when the degree is `1`. -/
theorem leaf_unique (T : ProperTree) {g : Node} (hl : T.deg g = 1) {c d : Fin 3}
    (hc : mv g c ∈ T.nodes) (hd : mv g d ∈ T.nodes) : c = d := by
  unfold ProperTree.deg at hl
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hl
  have hc' : c ∈ Finset.univ.filter (fun c' : Fin 3 => mv g c' ∈ T.nodes) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
  have hd' : d ∈ Finset.univ.filter (fun c' : Fin 3 => mv g c' ∈ T.nodes) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
  rw [ha, Finset.mem_singleton] at hc' hd'
  rw [hc', hd']

/-- `T.isLeaf g` is `true` exactly when the degree of `g` in `T` is `1`: `isLeaf` is defined as the decision of `T.deg g = 1`, so this is that definition unfolded. No hypothesis on `g` is needed. -/
theorem isLeaf_iff (T : ProperTree) (g : Node) : T.isLeaf g = true ↔ T.deg g = 1 := by
  simp [ProperTree.isLeaf]

/-- What a robot on `g` sees along colour `c` is nonzero exactly when the move stays in the tree: `T.look g c` is `0` when `mv g c ∉ T.nodes`, and `1` or `2` (according as the neighbour is a leaf or has degree three) when `mv g c ∈ T.nodes`. No hypothesis on `g` is needed. -/
theorem look_ne_zero_iff (T : ProperTree) (g : Node) (c : Fin 3) :
    T.look g c ≠ 0 ↔ mv g c ∈ T.nodes := by
  unfold ProperTree.look
  by_cases h : mv g c ∈ T.nodes
  · simp only [h, ite_true, iff_true]
    split_ifs <;> decide
  · simp [h]

/-- Given `hc : mv g c ∈ T.nodes`, the robot on `g` sees `2` along `c` exactly when the neighbour `mv g c` has degree `3`: `2` is the value `look` returns for a non-leaf neighbour, and a neighbour in `T` has degree `1` or `3` by `deg_cases`, so non-leaf means degree `3`. -/
theorem look_eq_two_iff (T : ProperTree) {g : Node} {c : Fin 3} (hc : mv g c ∈ T.nodes) :
    T.look g c = 2 ↔ T.deg (mv g c) = 3 := by
  unfold ProperTree.look
  simp only [hc, ite_true]
  by_cases hl : T.isLeaf (mv g c) = true
  · have h1 := (isLeaf_iff T _).mp hl
    simp only [hl, ite_true]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · have h1 : T.deg (mv g c) ≠ 1 := fun h => hl ((isLeaf_iff T _).mpr h)
    simp only [hl, Bool.false_eq_true, ite_false, true_iff]
    rcases deg_cases T hc with h | h
    · exact absurd h h1
    · exact h

/-! ## §3. The instance of a proper tree -/

/-- `T.nodes` is nonempty, hence its cardinality is positive: the empty word `[]` is a node by `T.root_mem`. No other hypothesis is needed. -/
theorem card_pos (T : ProperTree) : 0 < T.nodes.card := Finset.card_pos.mpr ⟨[], T.root_mem⟩

/-- The word of a node of the instance. -/
noncomputable def wd (T : ProperTree) (v : Fin T.nodes.card) : Node := (T.nodes.equivFin.symm v).1

/-- The node of the instance of a word of the tree. -/
noncomputable def ix (T : ProperTree) (g : Node) : Fin T.nodes.card :=
  if h : g ∈ T.nodes then T.nodes.equivFin ⟨g, h⟩ else ⟨0, card_pos T⟩

/-- The word `wd T v` underlying the instance vertex `v` is a node of `T`: `wd` is the word component of `T.nodes.equivFin.symm v`, whose membership proof is exactly this. No hypothesis on `v` is needed. -/
theorem wd_mem (T : ProperTree) (v : Fin T.nodes.card) : wd T v ∈ T.nodes :=
  (T.nodes.equivFin.symm v).2

/-- For a word `g` that is a node of `T` (`hg`), the instance vertex `ix T g` decodes back to `g`: `ix` uses the equivalence `T.nodes.equivFin` on members, and `wd` inverts it. The hypothesis `hg` is what selects the member branch of `ix`. -/
theorem wd_ix (T : ProperTree) {g : Node} (hg : g ∈ T.nodes) : wd T (ix T g) = g := by
  unfold wd ix
  simp [hg]

/-- Every instance vertex `v` is the encoding of its own word: `ix T (wd T v) = v`. This is the other direction of the inverse pair `wd`/`ix`; it needs no hypothesis, since `wd T v` is a node of `T` by `wd_mem`. -/
theorem ix_wd (T : ProperTree) (v : Fin T.nodes.card) : ix T (wd T v) = v := by
  unfold ix
  simp only [wd_mem T v, dite_true]
  unfold wd
  simp

/-- The colour an agent takes on `g` when it leaves by the port `p`: `p` on a node of degree
three, the colour of the edge on a leaf. -/
noncomputable def stepCol (T : ProperTree) (g : Node) (p : Fin 3) : Fin 3 :=
  if T.deg g = 3 then p else T.leafColour g

/-- Moving along the colour chosen by `stepCol` always stays in the tree, provided `g ∈ T.nodes` (`hg`): at a node of degree `3` any colour works by `mem_of_deg_three`, and otherwise the leaf colour works by `leafColour_mem`. -/
theorem stepCol_mem (T : ProperTree) {g : Node} (hg : g ∈ T.nodes) (p : Fin 3) :
    mv g (stepCol T g p) ∈ T.nodes := by
  unfold stepCol
  split_ifs with h
  · exact mem_of_deg_three T h p
  · exact leafColour_mem T hg

/-- **The port-labelled tree of `T`**: ports are colours on nodes of degree three; every port of
a leaf leads to its neighbour. -/
noncomputable def treePG (T : ProperTree) : Graphs.AgentsRound.PortGraph (Fin T.nodes.card) 3 where
  degree v := T.deg (wd T v)
  degree_le v := deg_le_three T _
  nbr v p := ix T (mv (wd T v) (stepCol T (wd T v) p))
  nbr_inj := by
    intro v p q hp hq hpq heq
    have hdeg : T.deg (wd T v) = 3 := by
      rcases deg_cases T (wd_mem T v) with h | h
      · exact absurd (Fin.ext (by omega)) hpq
      · exact h
    have h1 := congrArg (wd T) heq
    rw [wd_ix T (stepCol_mem T (wd_mem T v) p), wd_ix T (stepCol_mem T (wd_mem T v) q)] at h1
    simp only [stepCol, hdeg, ite_true] at h1
    exact hpq (mv_colour_inj h1)
  rev v p := if T.deg (mv (wd T v) (stepCol T (wd T v) p)) = 3 then stepCol T (wd T v) p else 0
  rev_valid := by
    intro v p _
    rw [wd_ix T (stepCol_mem T (wd_mem T v) p)]
    split_ifs with h3
    · rw [h3]; exact (stepCol T (wd T v) p).isLt
    · rcases deg_cases T (stepCol_mem T (wd_mem T v) p) with h | h
      · show 0 < _; omega
      · exact absurd h h3
  rev_spec := by
    intro v p _
    have hmem := stepCol_mem T (wd_mem T v) p
    rw [wd_ix T hmem]
    have hred : Reduced (wd T v) := T.reduced _ (wd_mem T v)
    generalize stepCol T (wd T v) p = d at hmem ⊢
    have key : mv (mv (wd T v) d)
        (stepCol T (mv (wd T v) d) (if T.deg (mv (wd T v) d) = 3 then d else 0)) = wd T v := by
      by_cases h3 : T.deg (mv (wd T v) d) = 3
      · have hs : stepCol T (mv (wd T v) d) (if T.deg (mv (wd T v) d) = 3 then d else 0) = d := by
          unfold stepCol; simp [h3]
        rw [hs]
        exact mv_mv hred d
      · have h1 : T.deg (mv (wd T v) d) = 1 := by
          rcases deg_cases T hmem with h | h
          · exact h
          · exact absurd h h3
        have hback : mv (mv (wd T v) d) d ∈ T.nodes := by
          rw [mv_mv hred]; exact wd_mem T v
        have hlc := leaf_unique T h1 (leafColour_mem T hmem) hback
        have hs : stepCol T (mv (wd T v) d) (if T.deg (mv (wd T v) d) = 3 then d else 0) = d := by
          unfold stepCol; simp [h3, hlc]
        rw [hs]
        exact mv_mv hred d
    rw [key, ix_wd]

/-- The underlying simple graph of the port-labelled tree. -/
noncomputable def treeH (T : ProperTree) : SimpleGraph (Fin T.nodes.card) where
  Adj u v := ∃ p : Fin 3, p.val < (treePG T).degree u ∧ (treePG T).nbr u p = v
  symm := ⟨by
    rintro u v ⟨p, hp, hv⟩
    refine ⟨(treePG T).rev u p, ?_, ?_⟩
    · rw [← hv]; exact (treePG T).rev_valid u p hp
    · rw [← hv]; exact (treePG T).rev_spec u p hp⟩
  loopless := ⟨by
    rintro u ⟨p, _, hu⟩
    have h1 := congrArg (wd T) hu
    change wd T (ix T (mv (wd T u) (stepCol T (wd T u) p))) = wd T u at h1
    rw [wd_ix T (stepCol_mem T (wd_mem T u) p)] at h1
    exact mv_ne _ _ h1⟩

/-- Two instance vertices `u` and `v` are adjacent in the underlying graph `treeH T` exactly when the word of `v` is one move from the word of `u`: some colour `c` has `wd T v = mv (wd T u) c`. In one direction the port of an adjacency gives such a colour via `stepCol`; in the other, the colour gives a port, using `leaf_unique` at a leaf and the port itself at a node of degree `3`. No hypothesis on `u` or `v` is needed. -/
theorem treeH_adj_iff (T : ProperTree) (u v : Fin T.nodes.card) :
    (treeH T).Adj u v ↔ ∃ c, wd T v = mv (wd T u) c := by
  constructor
  · rintro ⟨p, _, hv⟩
    refine ⟨stepCol T (wd T u) p, ?_⟩
    rw [← hv]
    exact wd_ix T (stepCol_mem T (wd_mem T u) p)
  · rintro ⟨c, hc⟩
    have hcm : mv (wd T u) c ∈ T.nodes := hc ▸ wd_mem T v
    rcases deg_cases T (wd_mem T u) with h1 | h3
    · refine ⟨0, ?_, ?_⟩
      · show 0 < T.deg (wd T u); omega
      · have hl : T.leafColour (wd T u) = c := leaf_unique T h1 (leafColour_mem T (wd_mem T u)) hcm
        show ix T (mv (wd T u) (stepCol T (wd T u) 0)) = v
        have hs : stepCol T (wd T u) 0 = c := by
          unfold stepCol; rw [h1]; simp only [show (1 : ℕ) ≠ 3 by decide, ite_false]; exact hl
        rw [hs, ← hc, ix_wd]
    · refine ⟨c, ?_, ?_⟩
      · show c.val < T.deg (wd T u); rw [h3]; exact c.isLt
      · show ix T (mv (wd T u) (stepCol T (wd T u) c)) = v
        have hs : stepCol T (wd T u) c = c := by unfold stepCol; rw [h3]; simp
        rw [hs, ← hc, ix_wd]

/-- Every instance vertex `v` is reachable in `treeH T` from the root `ix T []`, by induction on the length of its word `wd T v`: the empty word is the root itself, and for `c :: t` the tail `t` is a node of `T` (`tail_mem`), is reached by the induction hypothesis, and is adjacent to `v` since `mv t c = c :: t` for a reduced word. -/
theorem treeH_reach_aux (T : ProperTree) :
    ∀ (k : ℕ) (v : Fin T.nodes.card), (wd T v).length = k → (treeH T).Reachable (ix T []) v
  | 0, v, h => by
    have h0 : wd T v = [] := List.eq_nil_of_length_eq_zero h
    have : v = ix T [] := by rw [← h0, ix_wd]
    rw [this]
  | k + 1, v, h => by
    obtain ⟨c, t, hct⟩ : ∃ c t, wd T v = c :: t := by
      cases hw : wd T v with
      | nil => rw [hw] at h; simp at h
      | cons c t => exact ⟨c, t, rfl⟩
    have htm : t ∈ T.nodes := by
      have := T.tail_mem _ (wd_mem T v); rw [hct] at this; exact this
    have hlen : (wd T (ix T t)).length = k := by
      rw [wd_ix T htm]; rw [hct] at h; simpa using h
    have hr := treeH_reach_aux T k (ix T t) hlen
    have hadj : (treeH T).Adj (ix T t) v := by
      rw [treeH_adj_iff]
      refine ⟨c, ?_⟩
      rw [wd_ix T htm, hct]
      have hred : Reduced (c :: t) := hct ▸ T.reduced _ (wd_mem T v)
      exact (mv_of_tail hred).symm
    exact hr.trans hadj.reachable

/-- `treeH T` is connected: any two vertices are reachable from the root `ix T []` by `treeH_reach_aux`, so they are reachable from each other through the root. -/
theorem treeH_connected (T : ProperTree) : (treeH T).Connected := by
  have : Nonempty (Fin T.nodes.card) := ⟨ix T []⟩
  refine ⟨fun u v => ?_⟩
  exact (treeH_reach_aux T _ u rfl).symm.trans (treeH_reach_aux T _ v rfl)

/-- A walk that avoids the edge from `x` to its parent and starts in the subtree of `x` stays
there. -/
theorem treeH_walk_suffix (T : ProperTree) (x : Node) (hx : x ≠ []) {a b : Fin T.nodes.card}
    (w : ((treeH T).deleteEdges {s(ix T x, ix T x.tail)}).Walk a b) :
    x <:+ wd T a → x <:+ wd T b := by
  induction w with
  | nil => exact id
  | @cons a' c' b' hadj _ ih =>
    intro ha
    apply ih
    rw [SimpleGraph.deleteEdges_adj] at hadj
    obtain ⟨hadj, hne⟩ := hadj
    obtain ⟨col, hcol⟩ := (treeH_adj_iff T a' c').mp hadj
    rcases mv_tail_or (wd T a') col with ht | ht
    · rw [hcol, ht]
      cases hwa : wd T a' with
      | nil => rw [hwa] at ha; exact absurd (List.eq_nil_of_suffix_nil ha) hx
      | cons h0 t0 =>
        rw [hwa] at ha
        rcases List.suffix_cons_iff.mp ha with he | hs
        · exfalso
          apply hne
          have h1 : a' = ix T x := by rw [he, ← hwa, ix_wd]
          have h2 : c' = ix T x.tail := by
            have : wd T c' = t0 := by rw [hcol, ht, hwa]; rfl
            rw [he, List.tail_cons, ← this, ix_wd]
          rw [h1, h2]
          exact Set.mem_singleton _
        · exact hs
    · rw [← hcol] at ht
      rw [← ht] at ha
      exact ha.trans (List.tail_suffix _)

/-- If `u` and `v` are adjacent in `treeH T` and the word of `v` is the tail of the word of `u` (`ht : wd T v = (wd T u).tail`), then the edge `s(u, v)` is a bridge: deleting it disconnects `u` from `v`, because any walk avoiding that edge starting in the subtree of `wd T u` stays in that subtree (`treeH_walk_suffix`), so it cannot end at its shorter tail. The adjacency `huv` rules out `wd T u = []`. -/
theorem treeH_isBridge_child (T : ProperTree) {u v : Fin T.nodes.card}
    (huv : (treeH T).Adj u v) (ht : wd T v = (wd T u).tail) : (treeH T).IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have hx : wd T u ≠ [] := by
    intro h
    have hvu : wd T v = wd T u := by simp [ht, h]
    have : v = u := by rw [← ix_wd T v, hvu, ix_wd]
    exact (treeH T).irrefl (this ▸ huv)
  have hu : ix T (wd T u) = u := ix_wd T u
  have hv : ix T (wd T u).tail = v := by rw [← ht, ix_wd]
  rw [← hu, ← hv] at w
  have hsuf := treeH_walk_suffix T (wd T u) hx (w.copy hu hv) (List.suffix_refl _)
  rw [ht] at hsuf
  have := hsuf.length_le
  cases hwu : wd T u with
  | nil => exact hx hwu
  | cons h0 t0 => rw [hwu] at this; simp at this

/-- The underlying simple graph `treeH T` is a tree: it is connected (`treeH_connected`) and
acyclic. Acyclicity is shown by exhibiting every edge as a bridge: an edge from `u` to `v`
moves along some colour `c` (`treeH_adj_iff`), and `mv_tail_or` puts the word of `v` either
as the tail of the word of `u` or vice versa, so `treeH_isBridge_child` applies in one
direction. No hypothesis on `T` beyond being a proper tree is needed. -/
theorem treeH_isTree (T : ProperTree) : (treeH T).IsTree := by
  refine ⟨treeH_connected T, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  obtain ⟨c, hc⟩ := (treeH_adj_iff T u v).mp huv
  rcases mv_tail_or (wd T u) c with ht | ht
  · exact treeH_isBridge_child T huv (hc.trans ht)
  · rw [Sym2.eq_swap]
    exact treeH_isBridge_child T huv.symm (by rw [← ht, hc])

/-- **The instance of a proper tree**, with a team of `k` agents, all on the node `[]`. -/
noncomputable def treeInst (T : ProperTree) (k : ℕ) (hk : 1 ≤ k) :
    Assemble.GraphAgents.GraphAgentInstance where
  n := T.nodes.card
  D := 3
  G := treePG T
  H := treeH T
  hAdj := by classical exact inferInstance
  compat := fun _ _ => Iff.rfl
  team := k
  hteam := hk
  start := fun _ => ix T []
  labels := fun _ => 0
  blackHole := ix T []
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := ix T []

/-- The instance `treeInst T k hk` of a proper tree `T` with a team of `k` agents is admitted
for the `trees_stop` axes: its graph is the port-labelled tree `treePG T` with underlying
graph `treeH T`, degree bound `3` and `T.nodes.card` vertices, all agents start at `ix T []`
(the empty word), and `hk : 1 ≤ k` makes the team nonempty, which the admission conditions
require. The proof reuses `treeH_isTree` for the tree property and connectivity. -/
theorem treeInst_ok (T : ProperTree) (k : ℕ) (hk : 1 ≤ k) :
    parts_trees_stop.instanceOk axes_trees_stop (treeInst T k hk) := by
  have htree : (treeH T).IsTree := treeH_isTree T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (inferInstance : Countable (Fin T.nodes.card)), rfl,
    Assemble.GraphAgents.LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · trivial
  · intro i; change 0 < k; omega
  · exact ⟨hk, le_rfl, fun h => by cases h⟩
  · trivial
  · exact htree
  · intro _; exact htree.connected
  · intro _ u v huv; exact huv.symm
  · exact hk

/-! ## §4. What an agent reads on a node of the instance -/

/-- The number of neighbours, read off what the robot sees. -/
def degOf (lk : Fin 3 → Fin 3) : ℕ := (Finset.univ.filter (fun c : Fin 3 => lk c ≠ 0)).card

/-- The colour of the edge of a leaf, read off what the robot sees. -/
def leafColOf (lk : Fin 3 → Fin 3) : Fin 3 := if lk 0 ≠ 0 then 0 else if lk 1 ≠ 0 then 1 else 2

/-- The colour taken through the port `p`, read off what the robot sees. -/
def stepColOf (lk : Fin 3 → Fin 3) (p : Fin 3) : Fin 3 := if degOf lk = 3 then p else leafColOf lk

/-- The arrival port of the port `p`, read off what the robot sees. -/
def revOf (lk : Fin 3 → Fin 3) (p : Fin 3) : Fin 3 :=
  if lk (stepColOf lk p) = 2 then stepColOf lk p else 0

/-- Reading the degree off the view agrees with the tree degree: `degOf (T.look g)` counts the
colours `c` with `T.look g c ≠ 0`, and by `look_ne_zero_iff` those are exactly the colours
with `mv g c ∈ T.nodes`, the filter counted by `T.deg g`. No hypothesis on `g` is needed. -/
theorem degOf_look (T : ProperTree) (g : Node) : degOf (T.look g) = T.deg g := by
  unfold degOf ProperTree.deg
  rw [Finset.filter_congr (fun c _ => look_ne_zero_iff T g c)]

/-- Reading the leaf colour off the view agrees with `T.leafColour`: both pick the first of
`0`, `1`, `2` whose move stays in the tree, the view version testing `T.look g c ≠ 0` and
`leafColour` testing `mv g c ∈ T.nodes`, which `look_ne_zero_iff` identifies. If neither `0`
nor `1` works, both fall through to `2`. No hypothesis on `g` is needed. -/
theorem leafColOf_look (T : ProperTree) (g : Node) : leafColOf (T.look g) = T.leafColour g := by
  unfold leafColOf ProperTree.leafColour
  have e0 := look_ne_zero_iff T g 0
  have e1 := look_ne_zero_iff T g 1
  by_cases h0 : mv g 0 ∈ T.nodes
  · simp [e0.mpr h0, h0]
  · have h0' : ¬ T.look g 0 ≠ 0 := fun h => h0 (e0.mp h)
    by_cases h1 : mv g 1 ∈ T.nodes
    · simp [h0', h0, e1.mpr h1, h1]
    · have h1' : ¬ T.look g 1 ≠ 0 := fun h => h1 (e1.mp h)
      simp [h0', h0, h1', h1]

/-- The colour taken through port `p` read off the view agrees with `stepCol T g p`: at degree
`3` both take `p`, and otherwise both take the leaf colour. This is `degOf_look` for the
degree test and `leafColOf_look` for the leaf-colour fallback. No hypothesis on `g` or `p`
is needed. -/
theorem stepColOf_look (T : ProperTree) (g : Node) (p : Fin 3) :
    stepColOf (T.look g) p = stepCol T g p := by
  unfold stepColOf stepCol
  rw [degOf_look, leafColOf_look]

/-- The arrival port read off the view agrees with the reverse port of `treePG T`: `revOf`
returns the step colour when the neighbour is seen as `2` (degree three) and `0` otherwise,
while `(treePG T).rev` tests `T.deg` of the neighbour directly. `look_eq_two_iff`, applied
through `stepColOf_look` and `stepCol_mem`, identifies the two tests. No hypothesis on `v`
or `p` is needed. -/
theorem revOf_look (T : ProperTree) (v : Fin T.nodes.card) (p : Fin 3) :
    revOf (T.look (wd T v)) p = (treePG T).rev v p := by
  unfold revOf
  rw [stepColOf_look]
  show _ = if T.deg (mv (wd T v) (stepCol T (wd T v) p)) = 3 then stepCol T (wd T v) p else 0
  have e := look_eq_two_iff T (stepCol_mem T (wd_mem T v) p)
  by_cases h3 : T.deg (mv (wd T v) (stepCol T (wd T v) p)) = 3
  · simp [e.mpr h3, h3]
  · have h2 : ¬ T.look (wd T v) (stepCol T (wd T v) p) = 2 := fun h => h3 (e.mp h)
    simp [h2, h3]

/-- For a node `g ∈ T.nodes` (`hg`), the colour taken through port `q` is the leaf colour
when `g` is a leaf and `q` otherwise: by `deg_cases`, `hg` gives degree `1` or `3`, and
`isLeaf_iff` identifies degree `1` with `T.isLeaf g = true`, so the degree test in `stepCol`
is the same as the leaf test. -/
theorem stepCol_eq_ite (T : ProperTree) {g : Node} (hg : g ∈ T.nodes) (q : Fin 3) :
    stepCol T g q = if T.isLeaf g = true then T.leafColour g else q := by
  unfold stepCol
  rcases deg_cases T hg with h1 | h3
  · have hl : T.isLeaf g = true := (isLeaf_iff T g).mpr h1
    simp [h1, hl]
  · have hl : ¬ T.isLeaf g = true := fun h => by
      rw [(isLeaf_iff T g).mp h] at h3; exact absurd h3 (by decide)
    simp [h3, hl]

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs.AgentsRound in
/-- What a lone agent reads on a node of the instance of a proper tree: its own memory and what
lies along each colour. -/
def snapOf (p : GraphAgentProgram) (m : p.Mem 3) (lk : Fin 3 → Fin 3) :
    AgentSnap (Fin p.agents) (p.Mem 3) (Fin 3) ℕ ℕ where
  entry := m.mem.entry
  degree := degOf lk
  arrival := fun q => if q.val < degOf lk then revOf lk q else q
  own := m
  others := fun _ => none
  board := 0
  extra := 1
  node := none

open MobilityMatters.Assemble.GraphAgents in
/-- The configurations of the agents on the instance of `T` with a team of one. -/
abbrev Conf1 (T : ProperTree) (p : GraphAgentProgram) : Type :=
  Common.Configuration (graphAgentSystem (treeInst T 1 le_rfl) p) p.stateType

open MobilityMatters.Assemble.GraphAgents in
/-- A synchronous round with empty whiteboards. -/
noncomputable def round1 (T : ProperTree) (p : GraphAgentProgram) (c : Conf1 T p) : Conf1 T p :=
  Common.step (graphAgentSystem (treeInst T 1 le_rfl) p) (p.toAlgorithm (treeInst T 1 le_rfl))
    Set.univ (⟨fun _ => 0, ()⟩ : (graphAgentSystem (treeInst T 1 le_rfl) p).Adv) c

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs.AgentsRound in
/-- What the lone agent sees in one synchronous round on the instance of `T` is the snapshot `snapOf p (c i).1.2 (T.look (wd T (c i).1.1))`: the degree and arrival ports of `snapOf`
are `degOf` and `revOf` of the view, identified with `T.deg` and `(treePG T).rev` by
`degOf_look` and `revOf_look`, and the own memory is `(c i).1.2` at position `(c i).1.1`.
The hypothesis `hp : p.agents = 1` makes every agent index equal to `i`, so there are no
other agents to report (`others = none`) and the agent count is `1`. The adversary is the
empty one. -/
theorem look_eq (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1)
    (c : Conf1 T p) (i : Fin p.agents) :
    (graphAgentSystem (treeInst T 1 le_rfl) p).look
      (⟨fun _ => 0, ()⟩ : (graphAgentSystem (treeInst T 1 le_rfl) p).Adv) (fun j => (c j).1) i =
      snapOf p (c i).1.2 (T.look (wd T (c i).1.1)) := by
  have hsub : ∀ a : Fin p.agents, a = i := fun a => Fin.ext (by omega)
  show AgentSnap.mk _ _ _ _ _ _ _ _ = AgentSnap.mk _ _ _ _ _ _ _ _
  congr 1
  all_goals first
    | rfl
    | exact (degOf_look T _).symm
    | (funext q; exact if_congr (by rw [degOf_look]; exact Iff.rfl) (revOf_look T _ q).symm rfl)
    | (funext a; rw [ite_eq_left (hsub a)]; rfl)
    | (show Finset.card _ = 1
       rw [Finset.card_eq_one]
       exact ⟨i, by ext a; simp [hsub a]⟩)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs.AgentsRound in
/-- One round of the agent's Compute on a node where it reads `lk`. -/
noncomputable def rnd (p : GraphAgentProgram) (lk : Fin 3 → Fin 3) (x : Fin p.states × p.Mem 3) :
    Fin p.states × p.Mem 3 × AgentAct (Fin 3) :=
  p.computeFixed 3 x.1 (snapOf p x.2 lk)

open MobilityMatters.Assemble.GraphAgents in
/-- One round (`round1`, a single `Common.step` with the empty adversary and all agents
active) updates agent `i`'s state to the first component of `rnd` applied to its current
state and memory, reading `T.look` at its node `wd T (c i).1.1`. This is the active-agent
state update, with `look_eq` identifying the view the program computes on. `hp : p.agents = 1`
is the hypothesis `look_eq` needs. -/
theorem round_state (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1)
    (c : Conf1 T p) (i : Fin p.agents) :
    (round1 T p c i).2 =
      (rnd p (T.look (wd T (c i).1.1)) ((c i).2, (c i).1.2)).1 := by
  exact (Common.step_active (graphAgentSystem (treeInst T 1 le_rfl) p)
    (p.toAlgorithm (treeInst T 1 le_rfl)) Set.univ _ c (Set.mem_univ i)).trans
    (congrArg (fun v => (p.computeFixed 3 (c i).2 v).1) (look_eq T p hp c i))

open MobilityMatters.Assemble.GraphAgents in
/-- One round (`round1`, a single `Common.step` with the empty adversary and all agents
active) updates agent `i`'s light to the memory component `(rnd …).2.1` of `rnd` applied to
its current state and memory, reading `T.look` at its node `wd T (c i).1.1`. This is the
active-agent light update, with `look_eq` identifying the view the program computes on.
`hp : p.agents = 1` is the hypothesis `look_eq` needs. -/
theorem round_light (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1)
    (c : Conf1 T p) (i : Fin p.agents) :
    (round1 T p c i).1.2 =
      (rnd p (T.look (wd T (c i).1.1)) ((c i).2, (c i).1.2)).2.1 := by
  exact (Common.step_active_light (graphAgentSystem (treeInst T 1 le_rfl) p)
    (p.toAlgorithm (treeInst T 1 le_rfl)) Set.univ _ c (Set.mem_univ i)).trans
    (congrArg (fun v => (p.computeFixed 3 (c i).2 v).2.1) (look_eq T p hp c i))

open MobilityMatters.Assemble.GraphAgents in
/-- One round (`round1`, a single `Common.step` with the empty adversary and all agents
active) moves agent `i` according to the action `(rnd …).2.2` computed from its current
state and memory, reading `T.look` at its node `wd T (c i).1.1`: the new position is the
system's `move` under the empty adversary and the current positions, applied to that action.
This is the active-agent position update, with `look_eq` identifying the view the program
computes on. `hp : p.agents = 1` is the hypothesis `look_eq` needs. -/
theorem round_pos_eq (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1)
    (c : Conf1 T p) (i : Fin p.agents) :
    (round1 T p c i).1.1 = (graphAgentSystem (treeInst T 1 le_rfl) p).move
      (⟨fun _ => 0, ()⟩ : (graphAgentSystem (treeInst T 1 le_rfl) p).Adv) (fun j => (c j).1) i
      (rnd p (T.look (wd T (c i).1.1)) ((c i).2, (c i).1.2)).2.2 := by
  exact (Common.step_active_position (graphAgentSystem (treeInst T 1 le_rfl) p)
    (p.toAlgorithm (treeInst T 1 le_rfl)) Set.univ _ c (Set.mem_univ i)).trans
    (congrArg (fun v => (graphAgentSystem (treeInst T 1 le_rfl) p).move
      (⟨fun _ => 0, ()⟩ : (graphAgentSystem (treeInst T 1 le_rfl) p).Adv) (fun j => (c j).1) i
      (p.computeFixed 3 (c i).2 v).2.2) (look_eq T p hp c i))

open MobilityMatters.Graphs.AgentsRound in
/-- The action is a move through a port of the node where the agent reads `lk` (a port below the
degree `degOf lk`; the engine reads a move through any other port as a stay). -/
def isLeave (lk : Fin 3 → Fin 3) : AgentAct (Fin 3) → Bool
  | .leave q => decide (q.val < degOf lk)
  | _ => false

open MobilityMatters.Graphs.AgentsRound in
/-- The port of a move. -/
def portOf : AgentAct (Fin 3) → Fin 3
  | .leave q => q
  | _ => 0

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs.AgentsRound in
/-- If the action computed in one round (`round1`) by agent `i` from its current state and
memory, reading `T.look` at its node `wd T (c i).1.1`, is `.leave q` (`hq`), then the agent's
new position is the neighbour `(treePG T).nbr (c i).1.1 q` in the port-labelled tree. This is
`round_pos_eq` specialised by `hq`, using that the system's `move` on a `leave q` is the
port graph's neighbour. `hp : p.agents = 1` is the hypothesis `round_pos_eq` needs. -/
theorem round_pos_leave (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1)
    (c : Conf1 T p) (i : Fin p.agents) (q : Fin 3)
    (hq : (rnd p (T.look (wd T (c i).1.1)) ((c i).2, (c i).1.2)).2.2 = .leave q)
    (hv : q.val < T.deg (wd T (c i).1.1)) :
    (round1 T p c i).1.1 = (treePG T).nbr (c i).1.1 q :=
  (round_pos_eq T p hp c i).trans
    ((congrArg (fun a => (graphAgentSystem (treeInst T 1 le_rfl) p).move
      (⟨fun _ => 0, ()⟩ : (graphAgentSystem (treeInst T 1 le_rfl) p).Adv) (fun j => (c j).1) i a)
      hq).trans (if_pos hv))

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs.AgentsRound in
/-- If the action `a` is not a leaving action at the view `T.look (wd T (cf i).1)` (`ha : isLeave ... a = false`), then the system `move` under `env` and current positions and lights `cf` leaves agent `i` at `(cf i).1`. For `stay` and `terminate` this is by definition; for `.leave q`, `ha` (via `degOf_look`) gives `q.val` not below the degree, so the engine's move condition fails and the agent stays. `env` plays no role in the conclusion. -/
theorem move_nonleave (T : ProperTree) (p : GraphAgentProgram)
    (env : (graphAgentSystem (treeInst T 1 le_rfl) p).Adv)
    (cf : Fin p.agents → (graphAgentSystem (treeInst T 1 le_rfl) p).Pos ×
      (graphAgentSystem (treeInst T 1 le_rfl) p).Light)
    (i : Fin p.agents) (a : AgentAct (Fin 3))
    (ha : isLeave (T.look (wd T (cf i).1)) a = false) :
    (graphAgentSystem (treeInst T 1 le_rfl) p).move env cf i a = (cf i).1 := by
  cases a with
  | stay => rfl
  | leave q =>
    have hq : ¬ q.val < T.deg (wd T (cf i).1) := by
      simpa [isLeave, degOf_look] using ha
    exact if_neg hq
  | terminate => rfl

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs.AgentsRound in
/-- If the action computed in one round (`round1`) by agent `i` from its current state and memory, reading `T.look` at its node `wd T (c i).1.1`, is not a leaving action (`hq : isLeave ... = false`), then the agent's position is unchanged: `(round1 T p c i).1.1 = (c i).1.1`. This is `round_pos_eq` specialised by `move_nonleave`. The hypothesis `hp : p.agents = 1` is the hypothesis `round_pos_eq` needs. -/
theorem round_pos_stay (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1)
    (c : Conf1 T p) (i : Fin p.agents)
    (hq : isLeave (T.look (wd T (c i).1.1))
      (rnd p (T.look (wd T (c i).1.1)) ((c i).2, (c i).1.2)).2.2 = false) :
    (round1 T p c i).1.1 = (c i).1.1 :=
  (round_pos_eq T p hp c i).trans (move_nonleave T p _ (fun j => (c j).1) i _ hq)

/-! ## §5. The rounds in which the agent stays, and the robot -/

open MobilityMatters.Assemble.GraphAgents in
/-- The memory after one round on a node where the agent reads `lk`. -/
noncomputable def nextOf (p : GraphAgentProgram) (lk : Fin 3 → Fin 3)
    (x : Fin p.states × p.Mem 3) : Fin p.states × p.Mem 3 :=
  ((rnd p lk x).1, (rnd p lk x).2.1)

open MobilityMatters.Assemble.GraphAgents in
/-- The memory after `n` rounds on a node where the agent reads `lk`. -/
noncomputable def iter (p : GraphAgentProgram) (lk : Fin 3 → Fin 3)
    (x : Fin p.states × p.Mem 3) (n : ℕ) : Fin p.states × p.Mem 3 :=
  (nextOf p lk)^[n] x

open MobilityMatters.Assemble.GraphAgents in
/-- One more iterate: `iter p lk x (n + 1) = nextOf p lk (iter p lk x n)`. This is `Function.iterate_succ_apply'` for the iteration `iter` defined as `(nextOf p lk)^[n] x`. No hypothesis on `p`, `lk`, `x` or `n` is needed. -/
theorem iter_succ (p : GraphAgentProgram) (lk : Fin 3 → Fin 3) (x : Fin p.states × p.Mem 3)
    (n : ℕ) : iter p lk x (n + 1) = nextOf p lk (iter p lk x n) :=
  Function.iterate_succ_apply' _ _ _

open MobilityMatters.Assemble.GraphAgents in
/-- The memory values of the agent while its register has at most `B` bits: state, data, entry
port, code of the register. -/
abbrev Ctrl (p : GraphAgentProgram) (B : ℕ) : Type :=
  Fin p.states × Fin p.dataStates × Option (Fin 3) × Fin (2 ^ B)

open MobilityMatters.Assemble.GraphAgents in
/-- The state and memory a memory value stands for (no label: the agents are anonymous). -/
def dec (p : GraphAgentProgram) (B : ℕ) (x : Ctrl p B) : Fin p.states × p.Mem 3 :=
  (x.1, ⟨⟨x.2.2.1, x.2.1⟩, none, regOf p.usesReg x.2.2.2.val⟩)

open MobilityMatters.Assemble.GraphAgents in
/-- The memory value of a state and a memory; `none` when the register has more than `B` bits. -/
def enc (p : GraphAgentProgram) (B : ℕ) (s : Fin p.states) (m : p.Mem 3) : Option (Ctrl p B) :=
  if h : regCode p.usesReg m.reg < 2 ^ B then
    some (s, m.mem.data, m.mem.entry, ⟨regCode p.usesReg m.reg, h⟩)
  else none

open MobilityMatters.Assemble.GraphAgents in
/-- When the memory `m` has no label (`hl : m.label = none`) and its register code fits in `B` bits (`hr : regCode p.usesReg m.reg < 2 ^ B`), `enc p B s m` is `some x` for the memory value `x` built from `s`, `m.mem.data`, `m.mem.entry` and the register code, and decoding that value recovers `(s, m)`: `dec p B x = (s, m)`. The two hypotheses are exactly the conditions `enc`'s `dite` needs and the label condition `dec`'s construction needs. -/
theorem enc_some (p : GraphAgentProgram) (B : ℕ) (s : Fin p.states) (m : p.Mem 3)
    (hl : m.label = none) (hr : regCode p.usesReg m.reg < 2 ^ B) :
    ∃ x, enc p B s m = some x ∧ dec p B x = (s, m) := by
  refine ⟨(s, m.mem.data, m.mem.entry, ⟨regCode p.usesReg m.reg, hr⟩), ?_, ?_⟩
  · unfold enc
    rw [dite_eq_left hr]
  · obtain ⟨⟨e, d⟩, l, r⟩ := m
    simp only at hl
    subst hl
    simp [dec]

open Classical MobilityMatters.Assemble.GraphAgents in
/-- **The robot of the agent with a register of at most `B` bits**: from a memory value and what
it sees, the agent stays until its first move (`act`: that move, or `none` if it never moves) and
its memory after that move is the new state (`upd`). -/
noncomputable def robotOf (p : GraphAgentProgram) (B : ℕ) : Robot (Option (Ctrl p B)) where
  init := enc p B p.init ⟨(p.initLight 3).mem, none, (p.initLight 3).reg⟩
  act x lk := match x with
    | none => none
    | some c =>
      if h : ∃ n, isLeave lk (rnd p lk (iter p lk (dec p B c) n)).2.2 = true then
        some (portOf (rnd p lk (iter p lk (dec p B c) (Nat.find h))).2.2)
      else none
  upd x lk _ := match x with
    | none => none
    | some c =>
      if h : ∃ n, isLeave lk (rnd p lk (iter p lk (dec p B c) n)).2.2 = true then
        enc p B (nextOf p lk (iter p lk (dec p B c) (Nat.find h))).1
          (nextOf p lk (iter p lk (dec p B c) (Nat.find h))).2
      else none

open Classical MobilityMatters.Assemble.GraphAgents in
/-- If, starting from `dec p B c`, some iterate of `nextOf p lk` on the view `lk` produces a leaving action (`h`), then `(robotOf p B).act (some c) lk` is `some` of the port of the action at the first such iterate, `Nat.find h`: `portOf (rnd p lk (iter p lk (dec p B c) (Nat.find h))).2.2`. This is the `dite_eq_left` branch of `robotOf`'s `act` definition. -/
theorem robot_act_pos (p : GraphAgentProgram) (B : ℕ) (c : Ctrl p B) (lk : Fin 3 → Fin 3)
    (h : ∃ n, isLeave lk (rnd p lk (iter p lk (dec p B c) n)).2.2 = true) :
    (robotOf p B).act (some c) lk =
      some (portOf (rnd p lk (iter p lk (dec p B c) (Nat.find h))).2.2) := by
  show (if h' : ∃ n, isLeave lk (rnd p lk (iter p lk (dec p B c) n)).2.2 = true then
      some (portOf (rnd p lk (iter p lk (dec p B c) (Nat.find h'))).2.2) else none) = _
  rw [dite_eq_left h]

open Classical MobilityMatters.Assemble.GraphAgents in
/-- If no iterate of `nextOf p lk` starting from `dec p B c` produces a leaving action on the view `lk` (`h`), then `(robotOf p B).act (some c) lk = none`: the robot does not move on this view. This is the `dite_eq_right` branch of `robotOf`'s `act` definition. -/
theorem robot_act_neg (p : GraphAgentProgram) (B : ℕ) (c : Ctrl p B) (lk : Fin 3 → Fin 3)
    (h : ¬ ∃ n, isLeave lk (rnd p lk (iter p lk (dec p B c) n)).2.2 = true) :
    (robotOf p B).act (some c) lk = none := by
  show (if h' : ∃ n, isLeave lk (rnd p lk (iter p lk (dec p B c) n)).2.2 = true then
      some (portOf (rnd p lk (iter p lk (dec p B c) (Nat.find h'))).2.2) else none) = _
  rw [dite_eq_right h]

open Classical MobilityMatters.Assemble.GraphAgents in
/-- If, starting from `dec p B c`, some iterate of `nextOf p lk` on the view `lk` produces a leaving action (`h`), then `(robotOf p B).upd (some c) lk d` encodes the state and memory after that first leaving round: `enc p B (nextOf p lk (iter p lk (dec p B c) (Nat.find h))).1 (nextOf p lk (iter p lk (dec p B c) (Nat.find h))).2`. The arrival port `d` is not used by `robotOf`'s `upd`. -/
theorem robot_upd_pos (p : GraphAgentProgram) (B : ℕ) (c : Ctrl p B) (lk : Fin 3 → Fin 3)
    (d : Fin 3) (h : ∃ n, isLeave lk (rnd p lk (iter p lk (dec p B c) n)).2.2 = true) :
    (robotOf p B).upd (some c) lk d =
      enc p B (nextOf p lk (iter p lk (dec p B c) (Nat.find h))).1
        (nextOf p lk (iter p lk (dec p B c) (Nat.find h))).2 := by
  show (if h' : ∃ n, isLeave lk (rnd p lk (iter p lk (dec p B c) n)).2.2 = true then
      enc p B (nextOf p lk (iter p lk (dec p B c) (Nat.find h'))).1
        (nextOf p lk (iter p lk (dec p B c) (Nat.find h'))).2 else none) = _
  rw [dite_eq_left h]

/-- If the robot `R` at state `x.2` on the node `x.1` chooses a port (`h : R.act x.2 (T.look x.1) = some q`), then `R.step T x` is `some` of the position obtained by moving along `T.leafColour x.1` when `x.1` is a leaf and along `q` otherwise, paired with `R.upd` applied at the same colour. This unfolds `Robot.step` and rewrites with `h`. -/
theorem step_some {S : Type} (R : Robot S) (T : ProperTree) (x : Node × S) {q : Fin 3}
    (h : R.act x.2 (T.look x.1) = some q) :
    R.step T x = some (mv x.1 (if T.isLeaf x.1 = true then T.leafColour x.1 else q),
      R.upd x.2 (T.look x.1) (if T.isLeaf x.1 = true then T.leafColour x.1 else q)) := by
  unfold Robot.step
  rw [h]

/-- If the robot `R` at state `x.2` on the node `x.1` chooses no port (`h : R.act x.2 (T.look x.1) = none`), then `R.step T x = none`: the robot stops. This unfolds `Robot.step` and rewrites with `h`. -/
theorem step_none {S : Type} (R : Robot S) (T : ProperTree) (x : Node × S)
    (h : R.act x.2 (T.look x.1) = none) : R.step T x = none := by
  unfold Robot.step
  rw [h]

/-- If `R.step T x = some z` (`h`), then the new node `z.1` differs from the current node `x.1`: a step always moves along some colour, and `mv_ne` says `mv x.1 c ≠ x.1` for every colour `c`. No hypothesis on `R`, `T` or `x` beyond `h` is needed. -/
theorem step_fst_ne {S : Type} (R : Robot S) (T : ProperTree) (x z : Node × S)
    (h : R.step T x = some z) : z.1 ≠ x.1 := by
  unfold Robot.step at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact mv_ne _ _

/-- If `R.step T x ≠ none` (`h`), then the robot `R` at state `x.2` on the node `x.1` chooses some port: `∃ q, R.act x.2 (T.look x.1) = some q`. This is the contrapositive of `step_none`: if `act` were `none`, the step would be `none`. -/
theorem act_some_of_step {S : Type} (R : Robot S) (T : ProperTree) (x : Node × S)
    (h : R.step T x ≠ none) : ∃ q, R.act x.2 (T.look x.1) = some q := by
  cases ha : R.act x.2 (T.look x.1) with
  | none => exact absurd (step_none R T x ha) h
  | some q => exact ⟨q, rfl⟩

/-! ## §6. The synchronous run of a lone agent on the instance -/

open MobilityMatters.Assemble.GraphAgents in
/-- The synchronous run of the program on the instance of `T`, one agent on `[]`. -/
noncomputable def syncRun (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) :
    ℕ → Conf1 T p
  | 0 => parts_trees_stop.initialConf (treeInst T 1 le_rfl) p hp
  | t + 1 => round1 T p (syncRun T p hp t)

open MobilityMatters.Assemble.GraphAgents in
/-- The synchronous execution: every agent in every round, empty whiteboards. -/
noncomputable def syncExec (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) :
    Common.Execution (graphAgentSystem (treeInst T 1 le_rfl) p)
      (p.toAlgorithm (treeInst T 1 le_rfl)) where
  conf := syncRun T p hp
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, ()⟩
  step_eq := fun _ => rfl

open MobilityMatters.Assemble.GraphAgents in
/-- The agent. -/
def i0 (p : GraphAgentProgram) (hp : p.agents = 1) : Fin p.agents := ⟨0, by omega⟩

open MobilityMatters.Assemble.GraphAgents in
/-- The node of the agent in the round `t`. -/
noncomputable def ps (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) (t : ℕ) :
    Fin T.nodes.card :=
  (syncRun T p hp t (i0 p hp)).1.1

open MobilityMatters.Assemble.GraphAgents in
/-- The state and the memory of the agent in the round `t`. -/
noncomputable def st (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) (t : ℕ) :
    Fin p.states × p.Mem 3 :=
  ((syncRun T p hp t (i0 p hp)).2, (syncRun T p hp t (i0 p hp)).1.2)

open MobilityMatters.Assemble.GraphAgents in
/-- The state and memory of the lone agent in round `t + 1` is one `nextOf` step from its state and memory in round `t`, reading `T.look` at its node `wd T (ps T p hp t)`. This combines `round_state` (the state component) and `round_light` (the memory component). The hypothesis `hp : p.agents = 1` is the hypothesis those two results need. -/
theorem st_succ (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) (t : ℕ) :
    st T p hp (t + 1) = nextOf p (T.look (wd T (ps T p hp t))) (st T p hp t) :=
  Prod.ext (round_state T p hp (syncRun T p hp t) (i0 p hp))
    (round_light T p hp (syncRun T p hp t) (i0 p hp))

open MobilityMatters.Assemble.GraphAgents in
theorem ps_succ_stay (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) (t : ℕ)
    (hq : isLeave (T.look (wd T (ps T p hp t)))
      (rnd p (T.look (wd T (ps T p hp t))) (st T p hp t)).2.2 = false) :
    ps T p hp (t + 1) = ps T p hp t :=
  round_pos_stay T p hp (syncRun T p hp t) (i0 p hp) hq

open MobilityMatters.Assemble.GraphAgents in
theorem ps_succ_leave (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) (t : ℕ)
    (q : Fin 3) (hq : (rnd p (T.look (wd T (ps T p hp t))) (st T p hp t)).2.2 = .leave q)
    (hv : q.val < T.deg (wd T (ps T p hp t))) :
    ps T p hp (t + 1) = (treePG T).nbr (ps T p hp t) q :=
  round_pos_leave T p hp (syncRun T p hp t) (i0 p hp) q hq hv

open MobilityMatters.Assemble.GraphAgents in
theorem label_none (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) :
    ∀ t, (st T p hp t).2.label = none := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [st_succ]
    exact ih

open MobilityMatters.Assemble.GraphAgents in
theorem stay_run (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) (t : ℕ)
    (lk : Fin 3 → Fin 3) (hlk : T.look (wd T (ps T p hp t)) = lk) :
    ∀ n, (∀ n' < n, isLeave lk (rnd p lk (iter p lk (st T p hp t) n')).2.2 = false) →
      ps T p hp (t + n) = ps T p hp t ∧ st T p hp (t + n) = iter p lk (st T p hp t) n := by
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨hpos, hst⟩ := ih (fun n' hn' => hn n' (by omega))
    have hl : T.look (wd T (ps T p hp (t + n))) = lk := by rw [hpos, hlk]
    have hq : isLeave (T.look (wd T (ps T p hp (t + n))))
        (rnd p (T.look (wd T (ps T p hp (t + n)))) (st T p hp (t + n))).2.2 = false := by
      rw [hl, hst]; exact hn n (by omega)
    refine ⟨?_, ?_⟩
    · rw [show t + (n + 1) = t + n + 1 from rfl, ps_succ_stay T p hp (t + n) hq, hpos]
    · rw [show t + (n + 1) = t + n + 1 from rfl, st_succ, hl, hst, iter_succ]

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs.AgentsRound in
theorem leave_run (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) (t : ℕ)
    (lk : Fin 3 → Fin 3) (hlk : T.look (wd T (ps T p hp t)) = lk) (n : ℕ)
    (hn : ∀ n' < n, isLeave lk (rnd p lk (iter p lk (st T p hp t) n')).2.2 = false) (q : Fin 3)
    (hq : (rnd p lk (iter p lk (st T p hp t) n)).2.2 = .leave q) (hv : q.val < degOf lk) :
    ps T p hp (t + n + 1) = (treePG T).nbr (ps T p hp t) q ∧
      st T p hp (t + n + 1) = nextOf p lk (iter p lk (st T p hp t) n) := by
  obtain ⟨hpos, hst⟩ := stay_run T p hp t lk hlk n hn
  have hl : T.look (wd T (ps T p hp (t + n))) = lk := by rw [hpos, hlk]
  have hq' : (rnd p (T.look (wd T (ps T p hp (t + n)))) (st T p hp (t + n))).2.2 = .leave q := by
    rw [hl, hst]; exact hq
  refine ⟨?_, ?_⟩
  · have hv' : q.val < T.deg (wd T (ps T p hp (t + n))) := by
      rw [← degOf_look, hl]; exact hv
    rw [ps_succ_leave T p hp (t + n) q hq' hv', hpos]
  · rw [st_succ, hl, hst]

/-! ## §7. The run of the agent is the run of the robot, with stuttering -/

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs.AgentsRound in
theorem sim (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) (B : ℕ)
    (hB : ∀ t, regCode p.usesReg (st T p hp t).2.reg < 2 ^ B) :
    ∀ j, (∀ j' < j, (robotOf p B).step T ((robotOf p B).conf T j') ≠ none) →
      ∃ τ, j ≤ τ ∧ wd T (ps T p hp τ) = ((robotOf p B).conf T j).1 ∧
        ((robotOf p B).conf T j).2 = enc p B (st T p hp τ).1 (st T p hp τ).2 ∧
        ∀ t ≤ τ, ∃ j' ≤ j, wd T (ps T p hp t) = ((robotOf p B).conf T j').1 := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : wd T (ps T p hp 0) = [] := by
      show wd T (ix T []) = []
      exact wd_ix T T.root_mem
    refine ⟨0, le_rfl, h0, rfl, ?_⟩
    intro t ht
    have : t = 0 := by omega
    subst this
    exact ⟨0, le_rfl, h0⟩
  | succ j ih =>
    intro hns
    obtain ⟨τ, hjτ, hpos, hstate, hprev⟩ := ih (fun j' hj' => hns j' (by omega))
    have hstep := hns j (by omega)
    obtain ⟨⟨g, y⟩, hcj⟩ : ∃ z, (robotOf p B).conf T j = z := ⟨_, rfl⟩
    rw [hcj] at hpos hstate hstep
    simp only at hpos hstate
    obtain ⟨x, hx, hdx⟩ := enc_some p B (st T p hp τ).1 (st T p hp τ).2 (label_none T p hp τ) (hB τ)
    rw [hx] at hstate
    subst hstate
    have hexists : ∃ n, isLeave (T.look g) (rnd p (T.look g) (iter p (T.look g) (dec p B x) n)).2.2 = true := by
      by_contra hne
      exact hstep (step_none _ _ _ (robot_act_neg p B x _ hne))
    have hn := Nat.find_spec hexists
    have hmin : ∀ n' < Nat.find hexists,
        isLeave (T.look g) (rnd p (T.look g) (iter p (T.look g) (dec p B x) n')).2.2 = false := by
      intro n' hn'
      have := Nat.find_min hexists hn'
      simpa using this
    obtain ⟨q, hq, hv⟩ : ∃ q, (rnd p (T.look g)
        (iter p (T.look g) (dec p B x) (Nat.find hexists))).2.2 = .leave q ∧
          q.val < degOf (T.look g) := by
      revert hn
      generalize (rnd p (T.look g) (iter p (T.look g) (dec p B x) (Nat.find hexists))).2.2 = a
      intro hn
      cases a with
      | leave q => exact ⟨q, rfl, by simpa [isLeave] using hn⟩
      | stay => simp [isLeave] at hn
      | terminate => simp [isLeave] at hn
    have hact : (robotOf p B).act (some x) (T.look g) = some q := by
      rw [robot_act_pos p B x _ hexists, hq]
      rfl
    have hupd := robot_upd_pos p B x (T.look g)
      (if T.isLeaf g = true then T.leafColour g else q) hexists
    generalize Nat.find hexists = N at hmin hq hupd
    rw [hdx] at hmin hq hupd
    have hstep' := step_some (robotOf p B) T (g, some x) hact
    have hg_mem : g ∈ T.nodes := hpos ▸ wd_mem T _
    have hlk : T.look (wd T (ps T p hp τ)) = T.look g := by rw [hpos]
    obtain ⟨hpsL, hstL⟩ := leave_run T p hp τ (T.look g) hlk N hmin q hq hv
    have hconf : (robotOf p B).conf T (j + 1) =
        (mv g (if T.isLeaf g = true then T.leafColour g else q),
          (robotOf p B).upd (some x) (T.look g)
            (if T.isLeaf g = true then T.leafColour g else q)) := by
      show ((robotOf p B).step T ((robotOf p B).conf T j)).getD _ = _
      rw [hcj, hstep']
      rfl
    have hnewpos : wd T (ps T p hp (τ + N + 1)) = ((robotOf p B).conf T (j + 1)).1 := by
      rw [hconf, hpsL]
      show wd T (ix T (mv (wd T (ps T p hp τ)) (stepCol T (wd T (ps T p hp τ)) q))) = _
      rw [hpos, wd_ix T (stepCol_mem T hg_mem q), stepCol_eq_ite T hg_mem q]
    refine ⟨τ + N + 1, by omega, hnewpos, ?_, ?_⟩
    · rw [hconf]
      show (robotOf p B).upd (some x) (T.look g)
        (if T.isLeaf g = true then T.leafColour g else q) = _
      rw [hupd, hstL]
    · intro t ht
      by_cases htτ : t ≤ τ
      · obtain ⟨j', hj', hw⟩ := hprev t htτ
        exact ⟨j', by omega, hw⟩
      · by_cases htl : t = τ + N + 1
        · exact ⟨j + 1, le_rfl, htl ▸ hnewpos⟩
        · obtain ⟨d, rfl⟩ : ∃ d, t = τ + d := ⟨t - τ, by omega⟩
          have hd := (stay_run T p hp τ (T.look g) hlk d (fun n' hn' => hmin n' (by omega))).1
          refine ⟨j, by omega, ?_⟩
          rw [hd, hpos, hcj]

open MobilityMatters.Assemble.GraphAgents in
theorem explores_of_run (T : ProperTree) (p : GraphAgentProgram) (hp : p.agents = 1) (B : ℕ)
    (hB : ∀ t, regCode p.usesReg (st T p hp t).2.reg < 2 ^ B)
    (hES : Problems.ExploreStop (fun s => ps T p hp s)) :
    (robotOf p B).ExploresStops T := by
  obtain ⟨Th, hcov, hhalt⟩ := hES
  have hsim := sim T p hp B hB
  by_cases hstop : ∃ j, (robotOf p B).step T ((robotOf p B).conf T j) = none
  · have hj := Nat.find_spec hstop
    have hbefore : ∀ j' < Nat.find hstop, (robotOf p B).step T ((robotOf p B).conf T j') ≠ none :=
      fun j' hj' => Nat.find_min hstop hj'
    obtain ⟨τ, -, hpos, hstate, hprev⟩ := hsim (Nat.find hstop) hbefore
    refine ⟨Nat.find hstop, hj, fun g hg => ?_⟩
    obtain ⟨t, ht, hpt0⟩ := hcov (ix T g)
    have hpt : ps T p hp t = ix T g := hpt0
    by_cases htτ : t ≤ τ
    · obtain ⟨j', hj', hw⟩ := hprev t htτ
      refine ⟨j', hj', ?_⟩
      rw [← hw, hpt, wd_ix T hg]
    · -- the agent never leaves its node after `τ`
      obtain ⟨x, hx, hdx⟩ :=
        enc_some p B (st T p hp τ).1 (st T p hp τ).2 (label_none T p hp τ) (hB τ)
      have hact : (robotOf p B).act ((robotOf p B).conf T (Nat.find hstop)).2
          (T.look ((robotOf p B).conf T (Nat.find hstop)).1) = none := by
        cases ha : (robotOf p B).act ((robotOf p B).conf T (Nat.find hstop)).2
            (T.look ((robotOf p B).conf T (Nat.find hstop)).1) with
        | none => rfl
        | some q => exact absurd hj (by rw [step_some _ _ _ ha]; simp)
      rw [hstate, hx] at hact
      have hnone : ∀ n, isLeave (T.look ((robotOf p B).conf T (Nat.find hstop)).1) (rnd p (T.look ((robotOf p B).conf T (Nat.find hstop)).1)
          (iter p (T.look ((robotOf p B).conf T (Nat.find hstop)).1) (dec p B x) n)).2.2 =
            false := by
        intro n
        by_contra hne
        have hex : ∃ n, isLeave (T.look ((robotOf p B).conf T (Nat.find hstop)).1) (rnd p (T.look ((robotOf p B).conf T (Nat.find hstop)).1)
            (iter p (T.look ((robotOf p B).conf T (Nat.find hstop)).1) (dec p B x) n)).2.2 =
              true := ⟨n, by simpa using hne⟩
        rw [robot_act_pos p B x _ hex] at hact
        cases hact
      rw [hdx] at hnone
      have hlk : T.look (wd T (ps T p hp τ)) =
          T.look ((robotOf p B).conf T (Nat.find hstop)).1 := by rw [hpos]
      obtain ⟨d, rfl⟩ : ∃ d, t = τ + d := ⟨t - τ, by omega⟩
      have hd := (stay_run T p hp τ _ hlk d (fun n' _ => hnone n')).1
      refine ⟨Nat.find hstop, le_rfl, ?_⟩
      rw [← hpos, ← hd, hpt, wd_ix T hg]
  · exfalso
    have hall : ∀ j, (robotOf p B).step T ((robotOf p B).conf T j) ≠ none :=
      fun j h => hstop ⟨j, h⟩
    obtain ⟨τ1, hτ1, hpos1, -, -⟩ := hsim Th (fun j' _ => hall j')
    obtain ⟨τ2, hτ2, hpos2, -, -⟩ := hsim (Th + 1) (fun j' _ => hall j')
    have e1 : ps T p hp τ1 = ps T p hp Th := hhalt τ1 hτ1
    have e2 : ps T p hp τ2 = ps T p hp Th := hhalt τ2 (by omega)
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp (hall Th)
    have hc1 : (robotOf p B).conf T (Th + 1) = z := by
      show ((robotOf p B).step T ((robotOf p B).conf T Th)).getD _ = _
      rw [hz]
      rfl
    apply step_fst_ne _ _ _ _ hz
    rw [← hc1, ← hpos1, ← hpos2, e1, e2]

/-! ## §8. The memory of the agent -/

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

open MobilityMatters.Assemble.GraphAgents in
theorem solves_or_bits (alg : model_trees_stop.Algo) (B : ℕ) (T : ProperTree)
    (hp : alg.1.program.agents = 1) (hfail : ¬ (robotOf alg.1.program B).ExploresStops T) :
    ¬ model_trees_stop.Solves alg (treeInst T 1 le_rfl) ∨
      B < model_trees_stop.bits alg (treeInst T 1 le_rfl) := by
  by_cases hsol : model_trees_stop.Solves alg (treeInst T 1 le_rfl)
  · right
    have h : alg.1.program.agents = (treeInst T 1 le_rfl).team := hp
    let E := (syncExec T alg.1.program hp).toRelaxed
    have hT : E.sched.Fair := fun a t => ⟨t, le_rfl, Set.mem_univ a⟩
    have hok : parts_trees_stop.execOk axes_trees_stop (treeInst T 1 le_rfl) h E := by
      refine ⟨⟨∅, Common.AtMostFaulty.empty _, fun t i _ => Common.Execution.noFaults _ t i,
        fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩,
      fun _ t v => rfl,
        (fun h => nomatch (h : MobilityMatters.Assemble.GraphAgents.Start.delay = .simultaneous)),
        (fun h => nomatch (h : MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.exploration =
          .blackHoleSearch))⟩
    have hread := hsol.2.2.2.2 h E hT rfl hok
    have hES : Problems.ExploreStop (fun s => ps T alg.1.program hp s) := hread
    rcases Nat.lt_or_ge B (model_trees_stop.bits alg (treeInst T 1 le_rfl)) with hlt | hge
    · exact hlt
    · exfalso
      apply hfail
      apply explores_of_run T alg.1.program hp B _ hES
      intro t
      by_contra hreg
      have hreg' : 2 ^ B ≤ regCode alg.1.program.usesReg (st T alg.1.program hp t).2.reg :=
        Nat.not_lt.mp hreg
      have hsize : B < alg.1.program.regBits (st T alg.1.program hp t).2.reg :=
        Nat.lt_size.mpr hreg'
      have hmem : (st T alg.1.program hp t).2.reg ∈
          parts_trees_stop.usedRegs axes_trees_stop (treeInst T 1 le_rfl) alg.1.program :=
        ⟨h, E, t, i0 alg.1.program hp, hT, rfl, hok,
          fun s _ => Common.Execution.noFaults _ s _,
          (fun hc => nomatch (hc.2 : Problems.Termination.stop = .perpetual)), rfl⟩
      have hle : alg.1.program.regBits (st T alg.1.program hp t).2.reg ≤
          parts_trees_stop.registerBits axes_trees_stop (treeInst T 1 le_rfl) alg.1.program :=
        le_csSup hsol.2.1.2 ⟨_, hmem, rfl⟩
      have hbits : parts_trees_stop.registerBits axes_trees_stop (treeInst T 1 le_rfl)
          alg.1.program ≤ model_trees_stop.bits alg (treeInst T 1 le_rfl) :=
        Nat.le_add_left _ _
      omega
  · left; exact hsol

/-- **The bridge**: for every algorithm of `model_trees_stop` there is a constant `C` such that,
for every budget `B`, an abstract robot with at most `2 ^ (B + C)` states stands for the agent of
the algorithm while its register has at most `B` bits: on every proper tree on which the robot,
started on the leaf `[]`, does not explore and stop, the instance of that tree (admitted, degree
bound at most `3`, size the size of the tree) is not solved by the algorithm, or the algorithm uses
more than `B` bits of memory on it. -/
theorem bridge (alg : model_trees_stop.Algo) :
    ∃ C : ℕ, ∀ B : ℕ, ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (R : Robot S),
      Fintype.card S ≤ 2 ^ (B + C) ∧
      ∀ T : ProperTree, T.isLeaf [] = true → ¬ R.ExploresStops T →
        ∃ w : model_trees_stop.World, model_trees_stop.admits alg w ∧
          model_trees_stop.degree w ≤ 3 ∧ model_trees_stop.size w = T.nodes.card ∧
          (¬ model_trees_stop.Solves alg w ∨ B < model_trees_stop.bits alg w) := by
  refine ⟨alg.1.program.states * alg.1.program.dataStates * 4, fun B => ?_⟩
  refine ⟨Option (Ctrl alg.1.program B), inferInstance, inferInstance, robotOf alg.1.program B,
    ?_, ?_⟩
  · simp only [Ctrl, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hX := succ_le_two_pow (alg.1.program.states * alg.1.program.dataStates * 4)
    have hB1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have hm := Nat.mul_le_mul_right (2 ^ B) hX
    rw [pow_add]
    nlinarith [hm, hB1]
  · intro T _ hfail
    by_cases hp : alg.1.program.agents = 1
    · exact ⟨treeInst T 1 le_rfl, ⟨hp.symm, treeInst_ok T 1 le_rfl⟩,
        (show (3 : ℕ) ≤ 3 from le_rfl), rfl, solves_or_bits alg B T hp hfail⟩
    · refine ⟨treeInst T alg.1.program.agents alg.1.program.hagents,
        ⟨rfl, treeInst_ok T _ _⟩, (show (3 : ℕ) ≤ 3 from le_rfl), rfl, Or.inl ?_⟩
      intro hsol
      exact hp (hsol.2.2.1 rfl)

end MobilityMatters.Survey.Exploration.DiksLower.Bridge
