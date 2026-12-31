module

public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Program

@[expose] public section

/-!
# Rooted trees, `k = n`: the rooted tree of an instance (subtask of hub task 529)

Depths, parent ports, children and the counts `cnt s v` (nodes of depth `s` in the subtree of `v`)
of a port-labelled tree `w.G` whose underlying simple graph `w.H` is a tree, rooted at `root`.
Used by the stage invariant of Rooted-Tree-LogN (`Stage.lean`) and by `absRun_disperses`
(`Abstract.lean`).  The depth of `v` is `w.H.dist root v`; `u` is in the subtree of `v` when
`dist root u = dist root v + dist v u` (`v` lies on the path from `root` to `u`).

| source | Lean name | status |
|---|---|---|
| port facts of `PortGraph` (no paper statement) | `rev_rev`, `adj_nbr` | PROVED |
| depths in a tree (no paper statement) | `dist_eq_zero_iff`, `dist_lt_n`, `exists_dist_eq`, `adj_dist` | PROVED |
| parent and child ports (Alg. 5-7 pp.11-13 of [Augustine2018Tradeoffs] use them) | `exists_upPort`, `upPort_unique`, `upPort_nbr`, `card_childPorts` | PROVED |
| subtree counts (Lemma 1 proof pp.13-14 of [Augustine2018Tradeoffs] counts them) | `cnt_self`, `cnt_eq_zero_of_lt`, `cnt_eq_sum`, `cnt_succ_eq_zero`, `cnt_root` | PROVED |

The helpers `tree_*` are general facts on Mathlib's `SimpleGraph` (shortest walks, path uniqueness
in a tree via `IsAcyclic.subsingleton_path`); only `adj_dist`, `upPort_unique`, `upPort_nbr`,
`card_childPorts` and `cnt_eq_sum` use acyclicity, the rest only connectivity.
-/

namespace MobilityMatters.Survey.Dispersion.TreeRootedLogN

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- The number of nodes of depth `s` in the subtree of `v` (the tree rooted at `root`). -/
noncomputable def cnt (w : GraphAgentInstance) (root : Fin w.n) (s : ℕ) (v : Fin w.n) : ℕ :=
  (Finset.univ.filter (fun u => w.H.dist root u = s ∧
    w.H.dist root u = w.H.dist root v + w.H.dist v u)).card

/-- The child ports of `v`: the valid ports leading one level down. -/
noncomputable def childPorts (w : GraphAgentInstance) (root : Fin w.n) (v : Fin w.n) :
    Finset (Fin w.D) :=
  Finset.univ.filter (fun p => p.val < w.G.degree v ∧
    w.H.dist root (w.G.nbr v p) = w.H.dist root v + 1)

/-! ### Helper lemmas on simple graphs (connected graphs and trees) -/

/-- A shortest walk from `r` to `u` does not visit a node `v ≠ u` that is not closer to `r`. -/
theorem tree_not_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r u v : V} (p : G.Walk r u)
    (hp : p.length = G.dist r u) (hv : v ≠ u) (hd : G.dist r u ≤ G.dist r v) :
    v ∉ p.support := by
  intro h
  have h1 := congrArg SimpleGraph.Walk.length (p.take_spec h)
  rw [SimpleGraph.Walk.length_append] at h1
  have h2 : (p.dropUntil v h).length ≠ 0 := fun h0 =>
    hv (SimpleGraph.Walk.eq_of_length_eq_zero h0)
  have h3 := SimpleGraph.dist_le (p.takeUntil v h)
  omega

/-- In a tree, a node has at most one neighbour one level closer to `r`. -/
theorem tree_parent_unique {V : Type*} [DecidableEq V] {G : SimpleGraph V} (ht : G.IsTree) {r v x y : V}
    (hx : G.Adj x v) (hy : G.Adj y v) (hdx : G.dist r x + 1 = G.dist r v)
    (hdy : G.dist r y + 1 = G.dist r v) : x = y := by
  obtain ⟨px, hpx, hlx⟩ := ht.connected.exists_path_of_dist r x
  obtain ⟨py, hpy, hly⟩ := ht.connected.exists_path_of_dist r y
  have nx : v ∉ px.support := tree_not_mem_support px hlx hx.ne.symm (by omega)
  have ny : v ∉ py.support := tree_not_mem_support py hly hy.ne.symm (by omega)
  have he := @Subsingleton.elim _ (ht.isAcyclic.subsingleton_path r v)
    ⟨px.concat hx, hpx.concat nx hx⟩ ⟨py.concat hy, hpy.concat ny hy⟩
  have he' := congrArg Subtype.val he
  obtain ⟨h, -⟩ := SimpleGraph.Walk.concat_inj he'
  exact h

/-- In a tree, adjacent nodes are on consecutive levels. -/
theorem tree_adj_dist {V : Type*} [DecidableEq V] {G : SimpleGraph V} (ht : G.IsTree) (r : V) {u v : V}
    (h : G.Adj u v) : G.dist r v = G.dist r u + 1 ∨ G.dist r u = G.dist r v + 1 := by
  have huv : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  have hvu : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
  have t1 : G.dist r v ≤ G.dist r u + G.dist u v := ht.connected.dist_triangle
  have t2 : G.dist r u ≤ G.dist r v + G.dist v u := ht.connected.dist_triangle
  by_cases heq : G.dist r u = G.dist r v
  · exfalso
    obtain ⟨pu, hpu, hlu⟩ := ht.connected.exists_path_of_dist r u
    obtain ⟨pv, hpv, hlv⟩ := ht.connected.exists_path_of_dist r v
    have nu : v ∉ pu.support := tree_not_mem_support pu hlu h.ne.symm (by omega)
    have he := @Subsingleton.elim _ (ht.isAcyclic.subsingleton_path r v)
      ⟨pu.concat h, hpu.concat nu h⟩ ⟨pv, hpv⟩
    have he' := congrArg (fun q => (Subtype.val q).length) he
    simp only [SimpleGraph.Walk.length_concat] at he'
    omega
  · omega

/-- The first step of a shortest walk from `v` down to a node `u` of its subtree. -/
theorem tree_first_step {V : Type*} {G : SimpleGraph V} (hc : G.Connected) {r v u : V}
    (hu : G.dist r u = G.dist r v + G.dist v u) (hne : u ≠ v) :
    ∃ c, G.Adj v c ∧ G.dist r c = G.dist r v + 1 ∧ G.dist r u = G.dist r c + G.dist c u := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist v u
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ c _ h w' =>
    refine ⟨c, h, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hw
    have h1 := SimpleGraph.dist_le w'
    have h2 : G.dist r c ≤ G.dist r v + G.dist v c := hc.dist_triangle
    have h3 : G.dist r u ≤ G.dist r c + G.dist c u := hc.dist_triangle
    have h4 : G.dist v c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
    omega

/-- The last step of a shortest walk from `v` down to a node `u ≠ v` of its subtree. -/
theorem tree_last_step {V : Type*} {G : SimpleGraph V} (hc : G.Connected) {r v u : V}
    (hu : G.dist r u = G.dist r v + G.dist v u) (hne : u ≠ v) :
    ∃ y, G.Adj y u ∧ G.dist r y + 1 = G.dist r u ∧ G.dist r y = G.dist r v + G.dist v y := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ y _ h w' =>
    refine ⟨y, h.symm, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hw
    have h1 := SimpleGraph.dist_le w'
    have h2 : G.dist r y ≤ G.dist r v + G.dist v y := hc.dist_triangle
    have h3 : G.dist r u ≤ G.dist r y + G.dist y u := hc.dist_triangle
    have h4 : G.dist y u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
    have h5 : G.dist v y = G.dist y v := SimpleGraph.dist_comm
    have h6 : G.dist u v = G.dist v u := SimpleGraph.dist_comm
    omega

/-- The subtree relation is transitive. -/
theorem tree_sub_trans {V : Type*} {G : SimpleGraph V} (hc : G.Connected) {r v c u : V}
    (hcv : G.dist r c = G.dist r v + G.dist v c) (huc : G.dist r u = G.dist r c + G.dist c u) :
    G.dist r u = G.dist r v + G.dist v u := by
  have h1 : G.dist r u ≤ G.dist r v + G.dist v u := hc.dist_triangle
  have h2 : G.dist v u ≤ G.dist v c + G.dist c u := hc.dist_triangle
  omega

/-- In a tree, two nodes of the same depth have disjoint subtrees. -/
theorem tree_sub_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V} (ht : G.IsTree) {r c₁ c₂ : V}
    (hd : G.dist r c₁ = G.dist r c₂) :
    ∀ n u, G.dist c₁ u = n → G.dist r u = G.dist r c₁ + G.dist c₁ u →
      G.dist r u = G.dist r c₂ + G.dist c₂ u → c₁ = c₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn h1 h2
    by_cases hu1 : u = c₁
    · subst hu1
      rw [SimpleGraph.dist_self] at h1
      have : G.dist c₂ u = 0 := by omega
      exact ((ht.connected.dist_eq_zero_iff).mp this).symm
    by_cases hu2 : u = c₂
    · subst hu2
      rw [SimpleGraph.dist_self] at h2
      have : G.dist c₁ u = 0 := by omega
      exact (ht.connected.dist_eq_zero_iff).mp this
    obtain ⟨y₁, a₁, d₁, s₁⟩ := tree_last_step ht.connected h1 hu1
    obtain ⟨y₂, a₂, d₂, s₂⟩ := tree_last_step ht.connected h2 hu2
    have hy : y₁ = y₂ := tree_parent_unique ht a₁ a₂ d₁ d₂
    subst hy
    exact ih (G.dist c₁ y₁) (by omega) y₁ rfl s₁ s₂

/-- The way back along a port: `rev` of the reverse port is the port. -/
theorem rev_rev (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D)
    (hp : p.val < w.G.degree v) : w.G.rev (w.G.nbr v p) (w.G.rev v p) = p := by
  have hq := w.G.rev_valid v p hp
  have hspec := w.G.rev_spec v p hp
  have h1 := w.G.rev_valid (w.G.nbr v p) (w.G.rev v p) hq
  have h2 := w.G.rev_spec (w.G.nbr v p) (w.G.rev v p) hq
  rw [hspec] at h1 h2
  by_contra hne
  exact w.G.nbr_inj v _ p h1 hp hne h2

/-- A valid port leads to an adjacent node. -/
theorem adj_nbr (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D)
    (hp : p.val < w.G.degree v) : w.H.Adj v (w.G.nbr v p) := by
  exact (w.compat v _).mpr ⟨p, hp, rfl⟩

/-- Only the root has depth `0`. -/
theorem dist_eq_zero_iff (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n) :
    w.H.dist root v = 0 ↔ v = root := by
  rw [htree.connected.dist_eq_zero_iff]
  exact eq_comm

/-- Depths are below the number of nodes. -/
theorem dist_lt_n (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n) :
    w.H.dist root v < w.n := by
  obtain ⟨p, hp, hl⟩ := htree.connected.exists_path_of_dist root v
  rw [← hl]
  simpa using hp.length_lt

/-- Every depth up to the depth of a node is attained. -/
theorem exists_dist_eq (w : GraphAgentInstance) (htree : w.H.IsTree) (root u : Fin w.n)
    (s : ℕ) (hs : s ≤ w.H.dist root u) : ∃ v, w.H.dist root v = s := by
  have key : ∀ k u, w.H.dist root u = s + k → ∃ v, w.H.dist root v = s := by
    intro k
    induction k with
    | zero => intro u hu; exact ⟨u, hu⟩
    | succ k ih =>
      intro u hu
      have hne : u ≠ root := by
        rintro rfl
        rw [SimpleGraph.dist_self] at hu
        omega
      have hs' : w.H.dist root u = w.H.dist root root + w.H.dist root u := by
        rw [SimpleGraph.dist_self, Nat.zero_add]
      obtain ⟨y, -, hy, -⟩ := tree_last_step htree.connected hs' hne
      exact ih y (by omega)
  exact key (w.H.dist root u - s) u (by omega)

/-- In a tree, the neighbours of `v` are one level above or one level below it. -/
theorem adj_dist (w : GraphAgentInstance) (htree : w.H.IsTree) (root u v : Fin w.n)
    (h : w.H.Adj u v) :
    w.H.dist root v = w.H.dist root u + 1 ∨ w.H.dist root u = w.H.dist root v + 1 := by
  exact tree_adj_dist htree root h

/-- A node other than the root has a parent port. -/
theorem exists_upPort (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n)
    (hv : v ≠ root) : ∃ p : Fin w.D, p.val < w.G.degree v ∧
      w.H.dist root (w.G.nbr v p) + 1 = w.H.dist root v := by
  have hs' : w.H.dist root v = w.H.dist root root + w.H.dist root v := by
    rw [SimpleGraph.dist_self, Nat.zero_add]
  obtain ⟨y, hy, hd, -⟩ := tree_last_step htree.connected hs' hv
  obtain ⟨p, hp, hpy⟩ := (w.compat v y).mp hy.symm
  exact ⟨p, hp, hpy ▸ hd⟩

/-- The parent port is unique. -/
theorem upPort_unique (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n)
    (p q : Fin w.D) (hp : p.val < w.G.degree v) (hq : q.val < w.G.degree v)
    (hp' : w.H.dist root (w.G.nbr v p) + 1 = w.H.dist root v)
    (hq' : w.H.dist root (w.G.nbr v q) + 1 = w.H.dist root v) : p = q := by
  have he : w.G.nbr v p = w.G.nbr v q :=
    tree_parent_unique htree (adj_nbr w v p hp).symm (adj_nbr w v q hq).symm hp' hq'
  by_contra hne
  exact w.G.nbr_inj v p q hp hq hne he

/-- The parent of a child is the node it hangs from: if `c` is one level below its neighbour
`v`, the parent port of `c` leads to `v`. -/
theorem upPort_nbr (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n)
    (p : Fin w.D) (hp : p.val < w.G.degree v)
    (hc : w.H.dist root (w.G.nbr v p) = w.H.dist root v + 1)
    (q : Fin w.D) (hq : q.val < w.G.degree (w.G.nbr v p))
    (hq' : w.H.dist root (w.G.nbr (w.G.nbr v p) q) + 1 = w.H.dist root (w.G.nbr v p)) :
    w.G.nbr (w.G.nbr v p) q = v := by
  exact tree_parent_unique htree (adj_nbr w _ q hq).symm (adj_nbr w v p hp) hq' hc.symm

/-- The number of children: all ports at the root, all but the parent port elsewhere. -/
theorem card_childPorts (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n) :
    (childPorts w root v).card = if v = root then w.G.degree v else w.G.degree v - 1 := by
  have hvalid : (Finset.univ.filter (fun p : Fin w.D => p.val < w.G.degree v)).card =
      w.G.degree v := by
    have := Fin.card_filter_val_lt (n := w.D) (m := w.G.degree v)
    rw [this]
    exact min_eq_right (w.G.degree_le v)
  split_ifs with hroot
  · subst hroot
    rw [← hvalid]
    unfold childPorts
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · exact fun h => h.1
    · intro hp
      refine ⟨hp, ?_⟩
      rcases adj_dist w htree v v _ (adj_nbr w v p hp) with h | h
      · exact h
      · rw [SimpleGraph.dist_self] at h
        omega
  · obtain ⟨p₀, hp₀, hd₀⟩ := exists_upPort w htree root v hroot
    have heq : childPorts w root v =
        (Finset.univ.filter (fun p : Fin w.D => p.val < w.G.degree v)).erase p₀ := by
      ext p
      simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hp, hd⟩
        refine ⟨?_, hp⟩
        rintro rfl
        omega
      · rintro ⟨hne, hp⟩
        refine ⟨hp, ?_⟩
        rcases adj_dist w htree root v _ (adj_nbr w v p hp) with h | h
        · exact h
        · exact absurd (upPort_unique w htree root v p p₀ hp hp₀ h.symm hd₀) hne
    rw [heq, Finset.card_erase_of_mem (by simpa using hp₀), hvalid]

/-- The node itself is the only node of its depth in its subtree. -/
theorem cnt_self (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n) :
    cnt w root (w.H.dist root v) v = 1 := by
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨v, ?_⟩
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have : w.H.dist v u = 0 := by omega
    exact ((htree.connected.dist_eq_zero_iff).mp this).symm
  · rintro rfl
    simp

/-- No node of a smaller depth is in the subtree. -/
theorem cnt_eq_zero_of_lt (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n)
    (s : ℕ) (hs : s < w.H.dist root v) : cnt w root s v = 0 := by
  have _ := htree
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - ⟨h1, h2⟩
  omega

/-- **The recursion**: above depth `s`, the count is the sum of the counts of the children. -/
theorem cnt_eq_sum (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n) (s : ℕ)
    (hs : w.H.dist root v < s) :
    cnt w root s v = ∑ p ∈ childPorts w root v, cnt w root s (w.G.nbr v p) := by
  unfold cnt
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, childPorts]
    constructor
    · rintro ⟨h1, h2⟩
      have hne : u ≠ v := by rintro rfl; omega
      obtain ⟨c, hc, hdc, huc⟩ := tree_first_step htree.connected h2 hne
      obtain ⟨p, hp, rfl⟩ := (w.compat v c).mp hc
      exact ⟨p, ⟨hp, hdc⟩, h1, huc⟩
    · rintro ⟨p, ⟨hp, hdc⟩, h1, huc⟩
      refine ⟨h1, tree_sub_trans htree.connected ?_ huc⟩
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr (adj_nbr w v p hp)]
      exact hdc
  · intro p hp q hq hpq
    simp only [childPorts, Finset.coe_filter, Finset.mem_univ, true_and] at hp hq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    have he := tree_sub_disjoint htree (by rw [hp.2, hq.2]) _ u rfl hu.2 hu'.2
    exact w.G.nbr_inj v p q hp.1 hq.1 hpq he

/-- An empty level stays empty one level further down. -/
theorem cnt_succ_eq_zero (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n)
    (s : ℕ) (hs : w.H.dist root v < s) (h0 : cnt w root s v = 0) : cnt w root (s + 1) v = 0 := by
  unfold cnt at h0 ⊢
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0 ⊢
  rintro u - ⟨h1, h2⟩
  have hne : u ≠ v := by rintro rfl; omega
  obtain ⟨y, -, hy, hsy⟩ := tree_last_step htree.connected h2 hne
  exact h0 (Finset.mem_univ y) ⟨by omega, hsy⟩

/-- At the root, the count is the number of nodes of the depth. -/
theorem cnt_root (w : GraphAgentInstance) (htree : w.H.IsTree) (root : Fin w.n) (s : ℕ) :
    cnt w root s root = (Finset.univ.filter (fun u => w.H.dist root u = s)).card := by
  have _ := htree
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro u _
  simp

end MobilityMatters.Survey.Dispersion.TreeRootedLogN
