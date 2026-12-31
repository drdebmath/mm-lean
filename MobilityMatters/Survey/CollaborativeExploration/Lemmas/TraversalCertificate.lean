module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.LayeredTree
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Certificates for lower bounds on fractional tree traversal (piece Q1, soundness)

Hub task #7528 (contract approved on #405, 28 Dec 2026). Source: [Cosson2025Asynchronous] v2 Thm 2.2 (p. 5),
which cites Bubeck, Coester, Rabani, arXiv 2211.05753v2, Sec. 3.6 (p. 11). The certificate is our own form of
the averaging argument there; it is not in the papers.

A certificate `LB W N L V` says: when the layer is `L`, an adversary restricted to width `W` and depth `N`
can still force a cost of `∑ p V`, where `p` is the distribution of the algorithm on `L`.

| Source | Lean | status |
|---|---|---|
| tree distance (own) | `ndist` | definition |
| its basic rules (own) | `ndist_comm`, `ndist_concat_le`, `ndist_le_concat`, `ndist_append`, `ndist_fork` | PROVED |
| easy half of Kantorovich duality for `OT` | `ot_dual` | PROVED |
| certificates: stop, step, coin (own) | `LB` | definition |
| a certificate gives an instance of that cost (own) | `LB.sound`, `LB.exists_instance` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-! ## Tree distance -/

/-- The **tree distance** of two nodes: the edges left after removing the common prefix. -/
def ndist : Node → Node → ℕ
  | [], v => v.length
  | a :: u, [] => (a :: u).length
  | a :: u, b :: v => if a = b then ndist u v else u.length + v.length + 2

theorem ndist_nil_left (v : Node) : ndist [] v = v.length := by cases v <;> rfl

theorem ndist_nil_right (u : Node) : ndist u [] = u.length := by cases u <;> rfl

theorem ndist_cons (a b : ℕ) (u v : Node) :
    ndist (a :: u) (b :: v) = if a = b then ndist u v else u.length + v.length + 2 := rfl

theorem ndist_self (u : Node) : ndist u u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [ndist_cons, ite_eq_left rfl]; exact ih

/-- Going down one edge increases the distance by at most one. -/
theorem ndist_concat_le (a : ℕ) (u v : Node) : ndist (u ++ [a]) v ≤ ndist u v + 1 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact le_rfl
    | cons b v =>
      rw [List.nil_append, ndist_cons, ndist_nil_left, ndist_nil_left]
      simp only [List.length_nil, List.length_cons]
      split_ifs <;> omega
  | cons c u ih =>
    cases v with
    | nil => rw [ndist_nil_right, ndist_nil_right, List.length_append, List.length_singleton]
    | cons b v =>
      rw [List.cons_append, ndist_cons, ndist_cons]
      split_ifs
      · exact ih v
      · rw [List.length_append, List.length_singleton]; omega

/-- Going up one edge increases the distance by at most one. -/
theorem ndist_le_concat (a : ℕ) (u v : Node) : ndist u v ≤ ndist (u ++ [a]) v + 1 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Nat.zero_le _
    | cons b v =>
      rw [List.nil_append, ndist_cons, ndist_nil_left, ndist_nil_left]
      simp only [List.length_nil, List.length_cons]
      split_ifs <;> omega
  | cons c u ih =>
    cases v with
    | nil => rw [ndist_nil_right, ndist_nil_right, List.length_append, List.length_singleton]; omega
    | cons b v =>
      rw [List.cons_append, ndist_cons, ndist_cons]
      split_ifs
      · exact ih v
      · rw [List.length_append, List.length_singleton]; omega

/-- The distance from a node `o` that is not below `a` grows by the full length below `a`
(used by Claim(w) to pass its hypotheses from `a` to the nodes below it). -/
theorem ndist_append (o a b : Node) (h : ¬ a <+: o) : ndist o (a ++ b) = ndist o a + b.length := by
  induction a generalizing o with
  | nil => exact absurd List.nil_prefix h
  | cons c a ih =>
    cases o with
    | nil => rw [ndist_nil_left, ndist_nil_left, List.length_append]
    | cons d o =>
      rw [List.cons_append, ndist_cons, ndist_cons]
      split_ifs with hdc
      · refine ih o fun hp => h ?_
        rw [hdc]
        exact List.cons_prefix_cons.2 ⟨rfl, hp⟩
      · rw [List.length_append]; omega

/-- The tree distance is symmetric. -/
theorem ndist_comm (u v : Node) : ndist u v = ndist v u := by
  induction u generalizing v with
  | nil => rw [ndist_nil_left, ndist_nil_right]
  | cons a u ih =>
    cases v with
    | nil => rw [ndist_nil_left, ndist_nil_right]
    | cons b v =>
      rw [ndist_cons, ndist_cons]
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left hab.symm]; exact ih v
      · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]; omega

/-- The distance from a node to a node below it. -/
theorem ndist_self_append (a t : Node) : ndist a (a ++ t) = t.length := by
  induction a with
  | nil => rw [List.nil_append, ndist_nil_left]
  | cons c a ih => rw [List.cons_append, ndist_cons, ite_eq_left rfl]; exact ih

/-- The distance of two nodes on different branches below `a`. -/
theorem ndist_fork (a p p' : Node) {i j : ℕ} (hij : i ≠ j) :
    ndist (a ++ i :: p) (a ++ j :: p') = p.length + p'.length + 2 := by
  induction a with
  | nil => rw [List.nil_append, List.nil_append, ndist_cons, ite_eq_right hij]
  | cons c a ih => rw [List.cons_append, List.cons_append, ndist_cons, ite_eq_left rfl]; exact ih

/-! ## The dual bound for the transport cost -/

theorem mem_active (L : Finset Node) (u : Node) : u ∈ active L ↔ ∃ ℓ ∈ L, u <+: ℓ := by
  unfold active
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

/-- The increment of `f` along the edge above `u`; at the root, `f` itself. -/
noncomputable def inc (f : Node → ℝ) (u : Node) : ℝ := if u = [] then f [] else f u - f u.dropLast

/-- The increments on the path from the root to `ℓ` add up to `f ℓ`. -/
theorem sum_inc (f : Node → ℝ) (ℓ : Node) : ∑ u ∈ ℓ.inits.toFinset, inc f u = f ℓ := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [inc]
  | append_singleton l a ih =>
    have hins : (l ++ [a]).inits.toFinset = insert (l ++ [a]) l.inits.toFinset := by
      ext u
      simp only [List.mem_toFinset, List.mem_inits, Finset.mem_insert]
      exact List.prefix_concat_iff
    have hnot : l ++ [a] ∉ l.inits.toFinset := by
      simp only [List.mem_toFinset, List.mem_inits]
      intro h
      have := h.length_le
      rw [List.length_append, List.length_singleton] at this
      omega
    have hinc : inc f (l ++ [a]) = f (l ++ [a]) - f l := by
      unfold inc
      rw [ite_eq_right (by simp), List.dropLast_concat]
    rw [hins, Finset.sum_insert hnot, ih, hinc]
    ring

/-- Summation by parts over the tree: `∑ p f = ∑_u x_u · inc f u`. -/
theorem sum_mul_eq_sum_cfg (f : Node → ℝ) (L S : Finset Node) (p : Node → ℝ) (hS : active L ⊆ S) :
    ∑ ℓ ∈ L, p ℓ * f ℓ = ∑ u ∈ S, cfg L p u * inc f u := by
  have h1 : ∀ ℓ ∈ L, p ℓ * f ℓ = ∑ u ∈ S, if u <+: ℓ then p ℓ * inc f u else 0 := by
    intro ℓ hℓ
    have hfil : S.filter (fun u => u <+: ℓ) = ℓ.inits.toFinset := by
      ext u
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_inits]
      exact ⟨fun h => h.2, fun h => ⟨hS ((mem_active L u).2 ⟨ℓ, hℓ, h⟩), h⟩⟩
    rw [← Finset.sum_filter, hfil, ← Finset.mul_sum, sum_inc]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold cfg
  rw [← Finset.sum_filter, Finset.sum_mul]

/-- **Easy half of Kantorovich duality.** If `V u ≤ dist u v + V' v` for all `u ∈ L`, `v ∈ L'`, moving
from `p` on `L` to `p'` on `L'` costs at least `∑ p V - ∑ p' V'`. -/
theorem ot_dual (L L' : Finset Node) (p p' V V' : Node → ℝ) (hp : IsDist L p) (hp' : IsDist L' p')
    (hL' : L'.Nonempty) (h : ∀ u ∈ L, ∀ v ∈ L', V u ≤ (ndist u v : ℝ) + V' v) :
    ∑ u ∈ L, p u * V u ≤ OT L p L' p' + ∑ v ∈ L', p' v * V' v := by
  -- `f u = min over v ∈ L' of dist u v + V' v`
  have hmin : ∀ u : Node, ∃ v ∈ L', ∀ v' ∈ L', (ndist u v : ℝ) + V' v ≤ (ndist u v' : ℝ) + V' v' :=
    fun u => Finset.exists_min_image L' (fun v => (ndist u v : ℝ) + V' v) hL'
  choose m hm hmle using hmin
  obtain ⟨f, hf⟩ : ∃ f : Node → ℝ, ∀ u, f u = (ndist u (m u) : ℝ) + V' (m u) := ⟨_, fun _ => rfl⟩
  have hVf : ∀ u ∈ L, V u ≤ f u := fun u hu => by rw [hf]; exact h u hu _ (hm u)
  have hfV : ∀ v ∈ L', f v ≤ V' v := by
    intro v hv
    have h1 := hmle v v hv
    rw [ndist_self, Nat.cast_zero, zero_add] at h1
    rw [hf]; exact h1
  have hinc : ∀ u : Node, u ≠ [] → |inc f u| ≤ 1 := by
    intro u hu
    obtain ⟨l, a, rfl⟩ : ∃ l a, u = l ++ [a] :=
      ⟨u.dropLast, u.getLast hu, (List.dropLast_concat_getLast hu).symm⟩
    unfold inc
    rw [ite_eq_right hu, List.dropLast_concat, hf, hf, abs_le]
    have h1 := hmle (l ++ [a]) (m l) (hm l)
    have h2 := hmle l (m (l ++ [a])) (hm (l ++ [a]))
    have h3 : (ndist (l ++ [a]) (m l) : ℝ) ≤ (ndist l (m l) : ℝ) + 1 := by
      exact_mod_cast ndist_concat_le a l (m l)
    have h4 : (ndist l (m (l ++ [a])) : ℝ) ≤ (ndist (l ++ [a]) (m (l ++ [a])) : ℝ) + 1 := by
      exact_mod_cast ndist_le_concat a l (m (l ++ [a]))
    constructor <;> linarith
  have hA : ∑ u ∈ L, p u * V u ≤ ∑ u ∈ L, p u * f u :=
    Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hVf u hu) (hp.1 u hu)
  have hB : ∑ v ∈ L', p' v * f v ≤ ∑ v ∈ L', p' v * V' v :=
    Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hfV v hv) (hp'.1 v hv)
  have hC : ∑ u ∈ L, p u * f u - ∑ v ∈ L', p' v * f v ≤ OT L p L' p' := by
    rw [sum_mul_eq_sum_cfg f L (active L ∪ active L') p Finset.subset_union_left,
      sum_mul_eq_sum_cfg f L' (active L ∪ active L') p' Finset.subset_union_right,
      ← Finset.sum_sub_distrib]
    unfold OT
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← sub_mul]
    by_cases hu : u = []
    · have h0 : cfg L p u - cfg L' p' u = 0 := by
        rw [hu, cfg_root, cfg_root, hp.2, hp'.2, sub_self]
      rw [h0, zero_mul, abs_zero]
    · calc (cfg L p u - cfg L' p' u) * inc f u
          ≤ |(cfg L p u - cfg L' p' u) * inc f u| := le_abs_self _
        _ = |cfg L p u - cfg L' p' u| * |inc f u| := abs_mul _ _
        _ ≤ |cfg L p u - cfg L' p' u| * 1 := mul_le_mul_of_nonneg_left (hinc u hu) (abs_nonneg _)
        _ = |cfg L p u - cfg L' p' u| := mul_one _
  linarith

/-! ## Extending an instance by one layer -/

/-- All layers of the instance have depth at most `N`. -/
def Instance.DepthLe (I : Instance) (N : ℕ) : Prop := ∀ t ≤ I.len, ∀ u ∈ I.layer t, u.length ≤ N

theorem Instance.DepthLe.depth_le {I : Instance} {N : ℕ} (h : I.DepthLe N) : I.depth ≤ N := by
  unfold Instance.depth
  refine Finset.sup_le fun t ht => Finset.sup_le fun u hu => ?_
  exact h t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)) u hu

/-- The instance `I` followed by one more layer. -/
def Instance.snoc (I : Instance) (L' : Finset Node) (hl : IsLayer L') (hne : L'.Nonempty)
    (hge : LayerGe (I.layer I.len) L') : Instance where
  len := I.len + 1
  layer t := if t ≤ I.len then I.layer t else L'
  layer_zero := by rw [ite_eq_left (Nat.zero_le _)]; exact I.layer_zero
  isLayer t _ := by
    split_ifs with h
    · exact I.isLayer t h
    · exact hl
  nonempty t _ := by
    split_ifs with h
    · exact I.nonempty t h
    · exact hne
  mono t ht := by
    rw [ite_eq_left (Nat.lt_succ_iff.1 ht)]
    split_ifs with h
    · exact I.mono t h
    · have : t = I.len := by omega
      rw [this]; exact hge

section Snoc
variable (I : Instance) (L' : Finset Node) (hl : IsLayer L') (hne : L'.Nonempty)
  (hge : LayerGe (I.layer I.len) L')

theorem snoc_layer_le (t : ℕ) (ht : t ≤ I.len) : (I.snoc L' hl hne hge).layer t = I.layer t :=
  ite_eq_left ht

theorem snoc_layer_last : (I.snoc L' hl hne hge).layer (I.len + 1) = L' :=
  ite_eq_right (Nat.not_succ_le_self _)

theorem snoc_hist (t : ℕ) (ht : t ≤ I.len) : (I.snoc L' hl hne hge).hist t = I.hist t := by
  unfold Instance.hist
  refine List.map_congr_left fun s hs => ?_
  have := List.mem_range.1 hs
  exact snoc_layer_le I L' hl hne hge s (by omega)

theorem snoc_widthLe (W : ℕ) (hI : I.WidthLe W) (hW : L'.card ≤ W) :
    (I.snoc L' hl hne hge).WidthLe W := by
  intro t _
  by_cases h : t ≤ I.len
  · rw [snoc_layer_le I L' hl hne hge t h]; exact hI t h
  · have : (I.snoc L' hl hne hge).layer t = L' := ite_eq_right h
    rw [this]; exact hW

theorem snoc_depthLe (N : ℕ) (hI : I.DepthLe N) (hN : ∀ v ∈ L', v.length ≤ N) :
    (I.snoc L' hl hne hge).DepthLe N := by
  intro t _
  by_cases h : t ≤ I.len
  · rw [snoc_layer_le I L' hl hne hge t h]; exact hI t h
  · have : (I.snoc L' hl hne hge).layer t = L' := ite_eq_right h
    rw [this]; exact hN

theorem snoc_cost (x : FracAlg) :
    x.Cost (I.snoc L' hl hne hge) = x.Cost I +
      OT (I.layer I.len) (x.dist (I.hist I.len)) L'
        (x.dist ((I.snoc L' hl hne hge).hist (I.len + 1))) := by
  have h0 : x.Cost (I.snoc L' hl hne hge) = ∑ t ∈ Finset.range (I.len + 1),
      OT ((I.snoc L' hl hne hge).layer t) (x.dist ((I.snoc L' hl hne hge).hist t))
        ((I.snoc L' hl hne hge).layer (t + 1)) (x.dist ((I.snoc L' hl hne hge).hist (t + 1))) := rfl
  rw [h0, Finset.sum_range_succ, snoc_layer_last, snoc_layer_le I L' hl hne hge _ le_rfl,
    snoc_hist I L' hl hne hge _ le_rfl]
  congr 1
  unfold FracAlg.Cost
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  rw [snoc_layer_le I L' hl hne hge t ht'.le, snoc_layer_le I L' hl hne hge (t + 1) ht',
    snoc_hist I L' hl hne hge t ht'.le, snoc_hist I L' hl hne hge (t + 1) ht']

end Snoc

/-! ## Certificates -/

/-- **Certificate** for a lower bound on the future cost, for width `W` and depth `N`. `V u` is the
value of mass at the node `u` of the current layer `L`. -/
inductive LB (W N : ℕ) : Finset Node → (Node → ℝ) → Prop
  | stop (L : Finset Node) (V : Node → ℝ) (h : ∀ u ∈ L, V u ≤ 0) : LB W N L V
  | step (L L' : Finset Node) (V V' : Node → ℝ) (hW : L'.card ≤ W) (hN : ∀ v ∈ L', v.length ≤ N)
      (hl : IsLayer L') (hne : L'.Nonempty) (hge : LayerGe L L')
      (hV : ∀ u ∈ L, ∀ v ∈ L', V u ≤ (ndist u v : ℝ) + V' v) (h : LB W N L' V') : LB W N L V
  | coin (L : Finset Node) (V V₁ V₂ : Node → ℝ) (hV : ∀ u ∈ L, V u ≤ (V₁ u + V₂ u) / 2)
      (h₁ : LB W N L V₁) (h₂ : LB W N L V₂) : LB W N L V

/-- Smaller values keep the certificate. -/
theorem LB.mono {W N : ℕ} {L : Finset Node} {V' : Node → ℝ} (H : LB W N L V') :
    ∀ V : Node → ℝ, (∀ u ∈ L, V u ≤ V' u) → LB W N L V := by
  induction H with
  | stop L V₀ h => exact fun V hV => LB.stop L V fun u hu => (hV u hu).trans (h u hu)
  | step L L' V₀ V' hW hN hl hne hge h h' _ =>
    exact fun V hV => LB.step L L' V V' hW hN hl hne hge
      (fun u hu v hv => (hV u hu).trans (h u hu v hv)) h'
  | coin L V₀ V₁ V₂ h h₁ h₂ _ _ =>
    exact fun V hV => LB.coin L V V₁ V₂ (fun u hu => (hV u hu).trans (h u hu)) h₁ h₂

/-- **Soundness.** Against a valid algorithm, every instance ending in `L` has a continuation whose
additional cost is at least `∑ p V`, with `p` the distribution of the algorithm on `L`. -/
theorem LB.sound {W N : ℕ} (x : FracAlg) (hx : x.ValidW W) {L : Finset Node} {V : Node → ℝ}
    (h : LB W N L V) : ∀ I : Instance, I.WidthLe W → I.DepthLe N → I.layer I.len = L →
      ∃ J : Instance, J.WidthLe W ∧ J.DepthLe N ∧
        ∑ u ∈ L, x.dist (I.hist I.len) u * V u ≤ x.Cost J - x.Cost I := by
  induction h with
  | stop L V h =>
    intro I hIW hIN hIL
    have hp := hx I hIW I.len le_rfl
    rw [hIL] at hp
    refine ⟨I, hIW, hIN, ?_⟩
    rw [sub_self]
    exact Finset.sum_nonpos fun u hu => mul_nonpos_of_nonneg_of_nonpos (hp.1 u hu) (h u hu)
  | step L L' V V' hW hN hl hne hge hV _ ih =>
    intro I hIW hIN hIL
    have hp := hx I hIW I.len le_rfl
    subst hIL
    have hJW := snoc_widthLe I L' hl hne hge W hIW hW
    have hJN := snoc_depthLe I L' hl hne hge N hIN hN
    have hlast := snoc_layer_last I L' hl hne hge
    have hp' := hx _ hJW (I.len + 1) le_rfl
    rw [hlast] at hp'
    obtain ⟨J, h1, h2, h3⟩ := ih (I.snoc L' hl hne hge) hJW hJN hlast
    have h3' : ∑ v ∈ L', x.dist ((I.snoc L' hl hne hge).hist (I.len + 1)) v * V' v
        ≤ x.Cost J - x.Cost (I.snoc L' hl hne hge) := h3
    have hOT := ot_dual (I.layer I.len) L' _ _ V V' hp hp' hne hV
    rw [snoc_cost I L' hl hne hge x] at h3'
    exact ⟨J, h1, h2, by linarith⟩
  | coin L V V₁ V₂ hV _ _ ih₁ ih₂ =>
    intro I hIW hIN hIL
    have hp := hx I hIW I.len le_rfl
    rw [hIL] at hp
    obtain ⟨J₁, a1, a2, a3⟩ := ih₁ I hIW hIN hIL
    obtain ⟨J₂, b1, b2, b3⟩ := ih₂ I hIW hIN hIL
    have havg : ∑ u ∈ L, x.dist (I.hist I.len) u * V u
        ≤ (∑ u ∈ L, x.dist (I.hist I.len) u * V₁ u + ∑ u ∈ L, x.dist (I.hist I.len) u * V₂ u) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun u hu => ?_
      calc x.dist (I.hist I.len) u * V u
          ≤ x.dist (I.hist I.len) u * ((V₁ u + V₂ u) / 2) :=
            mul_le_mul_of_nonneg_left (hV u hu) (hp.1 u hu)
        _ = _ := by ring
    rcases le_total (x.Cost J₁) (x.Cost J₂) with hle | hle
    · exact ⟨J₂, b1, b2, by linarith⟩
    · exact ⟨J₁, a1, a2, by linarith⟩

/-! ## From a certificate at the root to an instance -/

/-- The instance with the root layer only. -/
def rootInstance : Instance where
  len := 0
  layer _ := {[]}
  layer_zero := rfl
  isLayer _ _ := by
    intro u hu v hv _
    rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv]
  nonempty _ _ := Finset.singleton_nonempty _
  mono t ht := absurd ht (Nat.not_lt_zero t)

/-- An instance of depth `0` costs nothing. -/
theorem cost_eq_zero_of_depth {W : ℕ} (x : FracAlg) (hx : x.ValidW W) (I : Instance)
    (hW : I.WidthLe W) (hD : I.DepthLe 0) : x.Cost I = 0 := by
  have hL : ∀ t ≤ I.len, I.layer t = {[]} := by
    intro t ht
    refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨I.nonempty t ht, fun u hu => ?_⟩
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hD t ht u hu))
  unfold FracAlg.Cost
  refine Finset.sum_eq_zero fun t ht => le_antisymm ?_ (OT_nonneg _ _ _ _)
  have ht' := Finset.mem_range.1 ht
  have hp := hx I hW t ht'.le
  have hp' := hx I hW (t + 1) ht'
  refine (OT_le_of_cfg_diff _ _ _ _ ∅ fun u hu _ => ?_).trans (le_of_eq Finset.sum_empty)
  have hu0 : u = [] := by
    rcases Finset.mem_union.1 hu with h | h
    · obtain ⟨ℓ, hℓ, hpre⟩ := (mem_active _ _).1 h
      rw [hL t ht'.le, Finset.mem_singleton] at hℓ
      rw [hℓ] at hpre
      exact List.prefix_nil.1 hpre
    · obtain ⟨ℓ, hℓ, hpre⟩ := (mem_active _ _).1 h
      rw [hL (t + 1) ht', Finset.mem_singleton] at hℓ
      rw [hℓ] at hpre
      exact List.prefix_nil.1 hpre
  rw [hu0, cfg_root, cfg_root, hp.2, hp'.2]

/-- **A certificate at the root with value `B > 0` gives an instance of cost at least `B`**, of width at
most `W` and depth between `1` and `N`. -/
theorem LB.exists_instance {W N : ℕ} (hW : 1 ≤ W) (x : FracAlg) (hx : x.ValidW W) {V : Node → ℝ}
    (h : LB W N {[]} V) (hB : 0 < V []) :
    ∃ I : Instance, I.WidthLe W ∧ 1 ≤ I.depth ∧ I.depth ≤ N ∧ V [] ≤ x.Cost I := by
  have hrW : rootInstance.WidthLe W := fun _ _ => by
    change ({[]} : Finset Node).card ≤ W
    rw [Finset.card_singleton]; exact hW
  have hrN : rootInstance.DepthLe N := fun _ _ u hu => by
    rw [Finset.mem_singleton.1 hu]; exact Nat.zero_le _
  obtain ⟨J, h1, h2, h3⟩ := LB.sound x hx h rootInstance hrW hrN rfl
  have hp := hx rootInstance hrW rootInstance.len le_rfl
  have hmass : x.dist (rootInstance.hist rootInstance.len) [] = 1 := by
    have h4 : ∑ ℓ ∈ ({[]} : Finset Node), x.dist (rootInstance.hist rootInstance.len) ℓ = 1 := hp.2
    rwa [Finset.sum_singleton] at h4
  have h0 : x.Cost rootInstance = 0 := Finset.sum_range_zero _
  rw [Finset.sum_singleton, hmass, one_mul, h0, sub_zero] at h3
  refine ⟨J, h1, ?_, h2.depth_le, h3⟩
  by_contra hd
  have hD0 : J.DepthLe 0 := by
    intro t ht u hu
    have h5 : u.length ≤ (J.layer t).sup List.length := Finset.le_sup (f := List.length) hu
    have h6 : (J.layer t).sup List.length ≤ J.depth :=
      Finset.le_sup (f := fun t => (J.layer t).sup List.length) (Finset.mem_range.2 (by omega))
    omega
  have := cost_eq_zero_of_depth x hx J h1 hD0
  linarith

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
