module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.LayeredTree
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Phase traces of `k` robots on a layered instance and their transport cost (hub task #1180, P4b)

Cos25 v2 Lemma 5.2 (p.10, proof App. B.2 p.18), the accounting half: the positions of `k` robots at
the start of each phase, as a function of the history, define a fractional algorithm (mass `1/k` per
robot, `fracOf`); if each phase is a walk of `A t` single activations (one robot stays or crosses one
edge) and `Σ_t A t ≤ c (L + 1 + k (D + 1))`, the algorithm has overhead `(3c/k, 3c+3)`.
Each activation changes the configuration `x_u` by `1/k` at one node only
(`LayeredTree.OT_le_of_cfg_diff`, `OT_triangle`); an instance of depth `0` costs `0`.

| Lean | content | status |
|---|---|---|
| `AdjNode`, `OneStep`, `Walk` | one edge, one activation, a walk of activations | definition |
| `empirical`, `fracOf` | the robots' distribution, the fractional algorithm of a position map | definition |
| `IsTrace` | positions on the layers, phases are walks, total activations within a budget | definition |
| `overhead_of_trace` | a trace within `c (L + 1 + k (D + 1))` gives overhead `(3c/k, 3c+3)` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TraversalTrace

open MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- `u` and `v` are the two ends of one edge of the tree of nodes (`v` a child of `u` or `u` a
child of `v`). -/
def AdjNode (u v : Node) : Prop := (∃ p : ℕ, v = u ++ [p]) ∨ (∃ p : ℕ, u = v ++ [p])

/-- **One activation**: only the robot `i` may change its node, and it stays or crosses one edge. -/
def OneStep {k : ℕ} (P Q : Fin k → Node) : Prop :=
  ∃ i : Fin k, (∀ j, j ≠ i → Q j = P j) ∧ (Q i = P i ∨ AdjNode (P i) (Q i))

/-- `m` activations lead from the positions `P` to the positions `Q`. -/
def Walk {k : ℕ} (P Q : Fin k → Node) (m : ℕ) : Prop :=
  ∃ f : ℕ → Fin k → Node, f 0 = P ∧ f m = Q ∧ ∀ s < m, OneStep (f s) (f (s + 1))

/-- The **distribution of the robots**: mass `1/k` for each robot at the node. -/
noncomputable def empirical {k : ℕ} (P : Fin k → Node) (ℓ : Node) : ℝ :=
  ((Finset.univ.filter fun i => P i = ℓ).card : ℝ) / k

/-- The **fractional algorithm of a position map**: the robots' distribution at the history. -/
noncomputable def fracOf {k : ℕ} (pos : List (Finset Node) → Fin k → Node) : FracAlg :=
  ⟨fun h => empirical (pos h)⟩

/-- `pos` is a **phase trace** on width-`w` instances within the activation budget `B`: at the
history `L(≤ t)` the robots stand on `L t`, phase `t` is a walk of `A t` activations, and
`Σ_{t < len} A t ≤ B I`. -/
def IsTrace (w k : ℕ) (pos : List (Finset Node) → Fin k → Node) (B : Instance → ℝ) : Prop :=
  ∀ I : Instance, I.WidthLe w →
    (∀ t ≤ I.len, ∀ i, pos (I.hist t) i ∈ I.layer t) ∧
    ∃ A : ℕ → ℕ, (∀ t < I.len, Walk (pos (I.hist t)) (pos (I.hist (t + 1))) (A t)) ∧
      ((∑ t ∈ Finset.range I.len, A t : ℕ) : ℝ) ≤ B I

/-- The number of robots in the subtree of `u`. -/
noncomputable def cnt {k : ℕ} (P : Fin k → Node) (u : Node) : ℝ :=
  ∑ j : Fin k, if u <+: P j then (1 : ℝ) else 0

/-- The configuration `cfg L` of the distribution `empirical P` at a node `u` is the number of robots
in the subtree of `u` (`cnt P u`) divided by `k`, when every robot stands on a node of `L`. Used to
turn `OT` between two empirical distributions into a sum of count differences (`OT_le_of_walk`,
`overhead_of_trace`). -/
theorem cfg_empirical {k : ℕ} (L : Finset Node) (P : Fin k → Node) (hP : ∀ j, P j ∈ L)
    (u : Node) : cfg L (empirical P) u = cnt P u / k := by
  unfold cfg empirical cnt
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, hP j, true_and]

/-- One activation changes the subtree counts by at most `1` in total: for `OneStep P Q` and any finite
set `S` of nodes, `∑ u ∈ S, |cnt P u - cnt Q u| ≤ 1`. Only the moving robot contributes, and its
counts differ at one node only. Used in `sum_abs_cnt_walk`. -/
theorem sum_abs_cnt_le_one {k : ℕ} {P Q : Fin k → Node} (h : OneStep P Q) (S : Finset Node) :
    ∑ u ∈ S, |cnt P u - cnt Q u| ≤ 1 := by
  obtain ⟨i, hj, hi⟩ := h
  have hdiff : ∀ u, cnt P u - cnt Q u =
      (if u <+: P i then (1:ℝ) else 0) - (if u <+: Q i then (1:ℝ) else 0) := by
    intro u
    unfold cnt
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hji
      rw [hj j hji, sub_self]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨b, hb⟩ : ∃ b : Node, ∀ u, u ≠ b →
      (if u <+: P i then (1:ℝ) else 0) = (if u <+: Q i then (1:ℝ) else 0) := by
    rcases hi with hst | ⟨p, hp⟩ | ⟨p, hp⟩
    · exact ⟨[], fun u _ => by rw [hst]⟩
    · refine ⟨Q i, fun u hu => ?_⟩
      have : u <+: P i ↔ u <+: Q i := by
        rw [hp, List.prefix_concat_iff]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd (h.trans hp.symm) hu
          · exact h
      simp only [this]
    · refine ⟨P i, fun u hu => ?_⟩
      have : u <+: P i ↔ u <+: Q i := by
        rw [hp, List.prefix_concat_iff]
        constructor
        · rintro (h | h)
          · exact absurd (h.trans hp.symm) hu
          · exact h
        · exact Or.inr
      simp only [this]
  calc ∑ u ∈ S, |cnt P u - cnt Q u| ≤ ∑ u ∈ S, if u = b then (1:ℝ) else 0 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [hdiff u]
        by_cases hu : u = b
        · rw [show (if u = b then (1:ℝ) else 0) = 1 by simp [hu]]
          split_ifs <;> norm_num
        · rw [show (if u = b then (1:ℝ) else 0) = 0 by simp [hu], hb u hu, sub_self, abs_zero]
    _ ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num

/-- A walk of `m` activations changes the subtree counts by at most `m` in total:
`∑ u ∈ S, |cnt P u - cnt Q u| ≤ m`. Proved by induction on the walk with the triangle inequality and
`sum_abs_cnt_le_one`. Used in `OT_le_of_walk`. -/
theorem sum_abs_cnt_walk {k : ℕ} {P Q : Fin k → Node} {m : ℕ} (h : Walk P Q m)
    (S : Finset Node) : ∑ u ∈ S, |cnt P u - cnt Q u| ≤ m := by
  obtain ⟨f, h0, hm, hs⟩ := h
  subst h0; subst hm
  have key : ∀ n ≤ m, ∑ u ∈ S, |cnt (f 0) u - cnt (f n) u| ≤ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := sum_abs_cnt_le_one (hs n (by omega)) S
      calc ∑ u ∈ S, |cnt (f 0) u - cnt (f (n+1)) u|
          ≤ ∑ u ∈ S, (|cnt (f 0) u - cnt (f n) u| + |cnt (f n) u - cnt (f (n+1)) u|) :=
            Finset.sum_le_sum fun u _ => abs_sub_le _ _ _
        _ = ∑ u ∈ S, |cnt (f 0) u - cnt (f n) u| + ∑ u ∈ S, |cnt (f n) u - cnt (f (n+1)) u| :=
            Finset.sum_add_distrib
        _ ≤ (n:ℝ) + 1 := add_le_add h1 h2
        _ = ((n+1 : ℕ) : ℝ) := by push_cast; ring
  exact key m le_rfl

/-- Transport cost of one phase: if the robots move from `P` to `Q` by a walk of `m` activations (on
nodes of `L`, respectively `L'`), then `OT L (empirical P) L' (empirical Q) ≤ m / k`. Follows from
`cfg_empirical` and `sum_abs_cnt_walk`. Used in `overhead_of_trace` to bound the cost of `fracOf pos`. -/
theorem OT_le_of_walk {k : ℕ} (hk : 1 ≤ k) (L L' : Finset Node) (P Q : Fin k → Node)
    (hP : ∀ j, P j ∈ L) (hQ : ∀ j, Q j ∈ L') {m : ℕ} (h : Walk P Q m) :
    OT L (empirical P) L' (empirical Q) ≤ m / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold OT
  simp_rw [cfg_empirical L P hP, cfg_empirical L' Q hQ, ← sub_div, abs_div, abs_of_pos hk']
  rw [← Finset.sum_div]
  exact (div_le_div_iff_of_pos_right hk').mpr (sum_abs_cnt_walk h _)

/-- **The accounting of Cos25 Lemma 5.2**: a phase trace within `c (L + 1 + k (D + 1))` activations
gives a fractional algorithm with overhead `(3c/k, 3c+3)` on width-`w` instances. -/
theorem overhead_of_trace (w k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 0 ≤ c)
    (pos : List (Finset Node) → Fin k → Node)
    (htr : IsTrace w k pos fun I => c * ((I.length : ℝ) + 1 + (k : ℝ) * ((I.depth : ℝ) + 1))) :
    (fracOf pos).HasOverhead w (3 * c / k) (3 * c + 3) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · intro I hI t ht
    obtain ⟨hpos, -⟩ := htr I hI
    have hP := hpos t ht
    refine ⟨fun ℓ _ => ?_, ?_⟩
    · show 0 ≤ empirical _ ℓ
      unfold empirical; positivity
    · show ∑ ℓ ∈ I.layer t, empirical (pos (I.hist t)) ℓ = 1
      rw [← cfg_root, cfg_empirical _ _ hP]
      unfold cnt
      simp [hk'.ne']
  · intro I hI
    obtain ⟨hpos, A, hA, hsum⟩ := htr I hI
    push_cast at hsum
    have hcost : (fracOf pos).Cost I ≤ (∑ t ∈ Finset.range I.len, (A t : ℝ)) / k := by
      unfold FracAlg.Cost
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun t ht => ?_
      rw [Finset.mem_range] at ht
      exact OT_le_of_walk hk _ _ _ _ (hpos t ht.le) (hpos (t+1) ht) (hA t ht)
    have hL : 1 ≤ I.length := by
      unfold Instance.length
      apply Finset.card_pos.mpr
      refine ⟨[], ?_⟩
      unfold Instance.nodes
      rw [Finset.mem_biUnion]
      refine ⟨0, by simp, ?_⟩
      rw [I.layer_zero]
      unfold active
      simp
    by_cases hD : I.depth = 0
    · have hnil : ∀ t ≤ I.len, ∀ ℓ ∈ I.layer t, ℓ = [] := by
        intro t ht ℓ hℓ
        have h1 : ℓ.length ≤ (I.layer t).sup List.length := Finset.le_sup (f := List.length) hℓ
        have h2 : (I.layer t).sup List.length ≤ I.depth :=
          Finset.le_sup (f := fun t => (I.layer t).sup List.length)
            (Finset.mem_range.2 (by omega))
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hzero : (fracOf pos).Cost I ≤ 0 := by
        unfold FracAlg.Cost
        refine Finset.sum_nonpos fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hPQ : pos (I.hist t) = pos (I.hist (t+1)) := by
          funext j
          rw [hnil t ht.le _ (hpos t ht.le j), hnil (t+1) ht _ (hpos (t+1) ht j)]
        have := OT_le_of_walk hk _ _ (pos (I.hist t)) (pos (I.hist (t+1))) (hpos t ht.le)
          (hpos (t+1) ht) (m := 0)
          ⟨fun _ => pos (I.hist t), rfl, hPQ, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
        exact this.trans (by simp)
      rw [hD, Nat.cast_zero, mul_zero, add_zero]
      exact hzero.trans (by positivity)
    · have hD1 : (1:ℝ) ≤ I.depth := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD
      have hL1 : (1:ℝ) ≤ I.length := by exact_mod_cast hL
      have hB : (∑ t ∈ Finset.range I.len, (A t : ℝ)) / k
          ≤ c * ((I.length : ℝ) + 1) / k + c * ((I.depth : ℝ) + 1) := by
        calc (∑ t ∈ Finset.range I.len, (A t : ℝ)) / k
            ≤ c * ((I.length : ℝ) + 1 + k * ((I.depth : ℝ) + 1)) / k :=
              (div_le_div_iff_of_pos_right hk').mpr hsum
          _ = _ := by field_simp
      have h1 : c * ((I.length:ℝ) + 1) / k ≤ 3 * c / k * I.length := by
        rw [div_mul_eq_mul_div]
        exact (div_le_div_iff_of_pos_right hk').mpr (by nlinarith)
      have h2 : c * ((I.depth:ℝ) + 1) ≤ (3 * c + 3) * I.depth := by nlinarith
      linarith

end MobilityMatters.Survey.CollaborativeExploration.TraversalTrace
