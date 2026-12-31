module

public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.Tree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# The tree family `T(D, k)`: admission, tree, distance `D`, `D*k` edges (hub #3085 piece)

Every node `v ≠ 0` has the parent `tfPar x v = v_(mLvl k v)` (through its port `0`), with a smaller
index; the edges of `T x` are exactly the pairs `{v, tfPar x v}`, so `v ↦ {v, tfPar x v}` is a
bijection from the `D*k` non-root nodes to the edges, and the parents connect every node to the root:
`T x` is a tree. The depth `tfDep` (`0` at the root, `mLvl k v + 1` elsewhere) changes by one along
an edge and is `i` at the spine node `v_i`, so the treasure `v_D` is at distance exactly `D`.
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models

/-! ### Parents and depth (helpers) -/

/-- For a non-root node index `v < D*k + 1`, the index of its parent `mSpine x (mLvl k v)` is strictly smaller than `v`. This is the decreasing measure that makes the parent map well-founded on non-root nodes. -/
theorem tfParN_lt_self {D k : ℕ} (x : Fin D → Fin k) {v : ℕ} (hv0 : v ≠ 0) (hv : v < D * k + 1) :
    mSpine x (mLvl k v) < v := by
  obtain ⟨hl, -, hvd⟩ := decomp_node hv0 hv
  have := spine_lt x hl
  omega

/-- For every node index `v < D*k + 1` (including the root `0`), the parent index `mSpine x (mLvl k v)` is still below `D*k + 1`. This makes the parent map well-defined as a function into `Fin (D*k + 1)`. -/
theorem tfParN_lt {D k : ℕ} (x : Fin D → Fin k) {v : ℕ} (hv : v < D * k + 1) :
    mSpine x (mLvl k v) < D * k + 1 := by
  by_cases hv0 : v = 0
  · subst hv0; simp [mLvl, mSpine]
  · have := tfParN_lt_self x hv0 hv; omega

/-- The parent of a node (the root is its own parent). -/
def tfPar {D k : ℕ} (x : Fin D → Fin k) (v : Fin (D * k + 1)) : Fin (D * k + 1) :=
  ⟨mSpine x (mLvl k v.val), tfParN_lt x v.isLt⟩

/-- For a node `v : Fin (D*k + 1)` with `v.val ≠ 0`, its parent `tfPar x v` has strictly smaller index than `v`. It is the `Fin` form of `tfParN_lt_self`, used for induction along parents (`tf_reach`) and to show the edge bijection is injective (`tf_card_edges`). -/
theorem tfPar_lt {D k : ℕ} (x : Fin D → Fin k) {v : Fin (D * k + 1)} (hv0 : v.val ≠ 0) :
    (tfPar x v).val < v.val :=
  tfParN_lt_self x hv0 v.isLt

/-- The depth of a node. -/
def tfDep (k v : ℕ) : ℕ := if v = 0 then 0 else mLvl k v + 1

/-- For `l ≤ D`, the spine node `mSpine x l` has depth exactly `l`. In particular the treasure node `mSpine x D` has depth `D`, which together with the walk-length/depth bounds gives `millerTree_dist`. -/
theorem tfDep_spine {D k : ℕ} (x : Fin D → Fin k) {l : ℕ} (hl : l ≤ D) :
    tfDep k (mSpine x l) = l := by
  rcases l with _ | m
  · simp [mSpine, tfDep]
  · rw [spine_succ]
    have hx := xAt_lt x (show m < D by omega)
    have h1 := (lvl_of (l := m) hx).1
    simp [tfDep, show m * k + 1 + xAt x m ≠ 0 by omega, h1]

/-- For a non-root node `v < D * k + 1`, the depth `tfDep k` of its parent index `mSpine x (mLvl k v)` is one less than the depth of `v`. Here `hv0` excludes the root, where `tfDep` is `0` by definition, and `hv` keeps `v` a node index, so `mLvl k v` is its level. The statement is `tfDep k (mSpine x (mLvl k v)) + 1 = tfDep k v`; the parent side uses `tfDep_spine`. -/
theorem tfDep_par {D k : ℕ} (x : Fin D → Fin k) {v : ℕ} (hv0 : v ≠ 0) (hv : v < D * k + 1) :
    tfDep k (mSpine x (mLvl k v)) + 1 = tfDep k v := by
  obtain ⟨hl, -, -⟩ := decomp_node hv0 hv
  rw [tfDep_spine x (le_of_lt hl)]
  simp [tfDep, hv0]

/-- Every spine index `mSpine x i` with `i ≤ D` is below `D * k + 1`, i.e. it is a valid node index of `T x`. The bound `hi : i ≤ D` is what keeps the spine node in range; `i = 0` gives the root `0`. -/
theorem tfSpine_lt {D k : ℕ} (x : Fin D → Fin k) {i : ℕ} (hi : i ≤ D) :
    mSpine x i < D * k + 1 := by
  rcases i with _ | m
  · simp [mSpine]
  · rw [spine_succ]
    have hx := xAt_lt x (show m < D by omega)
    have hDk := le_Dk (k := k) (show m + 1 ≤ D by omega)
    rw [Nat.succ_mul] at hDk
    omega

/-- The child of an internal spine node through a child port has that node as its parent. -/
theorem tf_par_child {D k : ℕ} (x : Fin D → Fin k) {u p : ℕ} (hu0 : u ≠ 0) (hu : u < D * k + 1)
    (hi : mInternal x u = true) (hp0 : p ≠ 0) (hpk : p ≤ k) :
    (mLvl k u + 1) * k + p ≠ 0 ∧ mSpine x (mLvl k ((mLvl k u + 1) * k + p)) = u := by
  obtain ⟨-, -, hud⟩ := decomp_node hu0 hu
  rw [internal_iff] at hi
  obtain ⟨-, hjx, -⟩ := hi
  have e : (mLvl k u + 1) * k + p = (mLvl k u + 1) * k + 1 + (p - 1) := by omega
  have hlu := (lvl_of (k := k) (l := mLvl k u + 1) (j := p - 1) (by omega)).1
  rw [← e] at hlu
  refine ⟨by omega, ?_⟩
  rw [hlu, spine_succ]
  omega

/-- **The edges of `T x`** are the pairs `{v, tfPar x v}`, `v ≠ 0`. -/
theorem tf_adj_iff {D k : ℕ} (x : Fin D → Fin k) (u v : Fin (D * k + 1)) :
    (millerH x).Adj u v ↔
      (u.val ≠ 0 ∧ v = tfPar x u) ∨ (v.val ≠ 0 ∧ u = tfPar x v) := by
  have fwd : ∀ a b, millerAdj x a b →
      (a.val ≠ 0 ∧ b = tfPar x a) ∨ (b.val ≠ 0 ∧ a = tfPar x b) := by
    rintro a b ⟨p, hp, rfl⟩
    have hval := mNbr_val x a p hp
    by_cases ha0 : a.val = 0
    · right
      have hD : 0 < D := by
        by_contra hD; simp [mDeg, ha0, hD] at hp
      have hpk : p.val < k := by simpa [mDeg, ha0, hD] using hp
      have hn : mNbrN x a.val p.val = 1 + p.val := by simp [mNbrN, mDeg, ha0, hD, hpk]
      have hl := (lvl_of (l := 0) hpk).1
      simp only [zero_mul, zero_add] at hl
      refine ⟨by rw [hval, hn]; omega, Fin.ext ?_⟩
      show a.val = mSpine x (mLvl k (mNbr x a p).val)
      rw [hval, hn, hl]
      simp [mSpine, ha0]
    · rcases nbrN_cases x ha0 hp with ⟨-, hn⟩ | ⟨hp0, hpk, hi, hn⟩
      · left
        refine ⟨ha0, Fin.ext ?_⟩
        rw [hval, hn]
        rfl
      · right
        obtain ⟨hc0, hpar⟩ := tf_par_child x ha0 a.isLt hi hp0 hpk
        refine ⟨by rw [hval, hn]; exact hc0, Fin.ext ?_⟩
        show a.val = mSpine x (mLvl k (mNbr x a p).val)
        rw [hval, hn, hpar]
  have bwd : ∀ a : Fin (D * k + 1), a.val ≠ 0 → millerAdj x a (tfPar x a) := by
    intro a ha0
    have hd := deg_pos x ha0
    refine ⟨⟨0, Nat.succ_pos k⟩, hd, Fin.ext ?_⟩
    rw [mNbr_val x a _ hd]
    simp [mNbrN, ha0, tfPar]
  rw [millerH_adj]
  constructor
  · exact fwd u v
  · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact bwd u hu
    · exact (millerH_adj x _ _).1 ((millerH_adj x _ _).2 (bwd v hv)).symm

/-- Every node is reachable from the root, through its parents. -/
theorem tf_reach {D k : ℕ} (x : Fin D → Fin k) (v : Fin (D * k + 1)) :
    (millerH x).Reachable 0 v := by
  suffices H : ∀ N, ∀ v : Fin (D * k + 1), v.val < N → (millerH x).Reachable 0 v from
    H _ v (Nat.lt_succ_self _)
  intro N
  induction N with
  | zero => intro v h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro v hv
    by_cases hv0 : v.val = 0
    · obtain rfl : v = 0 := Fin.ext hv0
      exact SimpleGraph.Reachable.refl _
    · have hp := tfPar_lt x hv0
      exact (ih (tfPar x v) (by omega)).trans
        ((tf_adj_iff x _ _).2 (Or.inr ⟨hv0, rfl⟩)).reachable

/-- The graph `millerH x` of the tree family `T(D, k)` is connected: every node is reachable from the root `0`. This follows from `tf_reach`, which reaches each node by repeatedly passing to its parent `tfPar x v`. No hypothesis on `D`, `k` or `x` is needed. -/
theorem tf_connected {D k : ℕ} (x : Fin D → Fin k) : (millerH x).Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, tf_reach x⟩

/-- The edges are in bijection with the non-root nodes. -/
theorem tf_card_edges {D k : ℕ} (x : Fin D → Fin k) : Nat.card (millerH x).edgeSet = D * k := by
  let f : Fin (D * k) → (millerH x).edgeSet := fun i =>
    ⟨s(i.succ, tfPar x i.succ), (SimpleGraph.mem_edgeSet _).2
      ((tf_adj_iff x _ _).2 (Or.inl ⟨by simp, rfl⟩))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h := congrArg Subtype.val hij
      simp only [f, Sym2.eq_iff] at h
      rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
      · exact Fin.succ_inj.1 h
      · exfalso
        have a := tfPar_lt x (v := i.succ) (by simp)
        have b := tfPar_lt x (v := j.succ) (by simp)
        rw [← h1] at b
        rw [h2] at a
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases (tf_adj_iff x _ _).1 he with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · have hu' : u ≠ 0 := fun h => hu (by rw [h]; rfl)
          refine ⟨u.pred hu', Subtype.ext ?_⟩
          simp [f, Fin.succ_pred]
        · have hv' : v ≠ 0 := fun h => hv (by rw [h]; rfl)
          refine ⟨v.pred hv', Subtype.ext ?_⟩
          simp [f, Fin.succ_pred, Sym2.eq_swap]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The depth changes by at most one along a walk step. -/
theorem tf_walk_dep {D k : ℕ} (x : Fin D → Fin k) {u v : Fin (D * k + 1)}
    (p : (millerH x).Walk u v) : tfDep k v.val ≤ tfDep k u.val + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have hab : tfDep k b.val ≤ tfDep k a.val + 1 := by
      rcases (tf_adj_iff x _ _).1 h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · have := tfDep_par x ha a.isLt
        show tfDep k (mSpine x (mLvl k a.val)) ≤ _
        omega
      · have := tfDep_par x hb b.isLt
        show _ ≤ tfDep k (mSpine x (mLvl k b.val)) + 1
        omega
    omega

/-- The spine node `v_i` is reached from the root by a walk of length `i`. -/
theorem tf_spine_walk {D k : ℕ} (x : Fin D → Fin k) :
    ∀ i, i ≤ D → ∀ v : Fin (D * k + 1), v.val = mSpine x i →
      ∃ p : (millerH x).Walk 0 v, p.length = i := by
  intro i
  induction i with
  | zero =>
    intro _ v hv
    obtain rfl : v = 0 := Fin.ext (by rw [hv]; simp [mSpine])
    exact ⟨.nil, rfl⟩
  | succ i ih =>
    intro hi v hv
    obtain ⟨p, hp⟩ := ih (by omega) ⟨mSpine x i, tfSpine_lt x (by omega)⟩ rfl
    have hx := xAt_lt x (show i < D by omega)
    have hl := (lvl_of (l := i) hx).1
    have hadj : (millerH x).Adj ⟨mSpine x i, tfSpine_lt x (by omega)⟩ v := by
      rw [tf_adj_iff]
      right
      refine ⟨by rw [hv, spine_succ]; omega, Fin.ext ?_⟩
      show mSpine x i = mSpine x (mLvl k v.val)
      rw [hv, spine_succ, hl]
    exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp]⟩

/-! ### The facts -/

theorem millerTree_ok {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) :
    parts_labelled_firstHit.instanceOk axes_labelled (millerTree D k m hm x) :=
  ⟨hm, trivial, fun i => i.isLt, ⟨hm, le_rfl, fun _ => rfl⟩, trivial, tf_connected x,
    fun _ => tf_connected x, fun _ _ _ huv => huv.symm, hm,
    ⟨inferInstance, fun _ => Set.toFinite _⟩, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-- The underlying graph `(millerTree D k m hm x).H`, which is `millerH x`, is a tree. The hypotheses `hD : 1 ≤ D`, `hk : 1 ≤ k` and `hm : 1 ≤ m` are those of the instance `millerTree`; the proof uses connectedness (`tf_connected`) together with the edge count `D * k` (`tf_card_edges`). -/
theorem millerTree_isTree {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) : (millerTree D k m hm x).H.IsTree := by
  show (millerH x).IsTree
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨tf_connected x, ?_⟩
  rw [tf_card_edges, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The treasure of `millerTree D k m hm x` is at distance exactly `D` from the root, measured by `treasureDist` (the `SimpleGraph.dist` in `(millerH x)` from `0` to the treasure). The hypotheses `hD : 1 ≤ D`, `hk : 1 ≤ k` and `hm : 1 ≤ m` are those of the instance; the proof bounds the distance above by the spine walk `tf_spine_walk` of length `D` and below by `tf_walk_dep`, using that the treasure's index is `mSpine x D` (`millerTree_treasure`). -/
theorem millerTree_dist {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) : treasureDist (millerTree D k m hm x) = D := by
  have ht : (millerTree D k m hm x).treasure.val = mSpine x D :=
    Nat.mod_eq_of_lt (tfSpine_lt x le_rfl)
  show (millerH x).dist 0 (millerTree D k m hm x).treasure = D
  apply le_antisymm
  · obtain ⟨p, hp⟩ := tf_spine_walk x D le_rfl _ ht
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := (tf_connected x).exists_walk_length_eq_dist 0
      (millerTree D k m hm x).treasure
    have h := tf_walk_dep x p
    rw [ht, tfDep_spine x le_rfl, hp] at h
    simpa [tfDep] using h

/-- The instance `millerTree D k m hm x` has exactly `D * k` edges: `instanceEdges` counts the `edgeFinset` of `(millerTree D k m hm x).H`, which is `millerH x`. The hypotheses `hD : 1 ≤ D`, `hk : 1 ≤ k` and `hm : 1 ≤ m` are those of the instance; the count is `tf_card_edges`, via the bijection between edges and non-root nodes. -/
theorem millerTree_edges {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) : instanceEdges (millerTree D k m hm x) = D * k := by
  have h : ∀ _ : Fintype (millerH x).edgeSet, (millerH x).edgeFinset.card = D * k := by
    intro _
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
    exact tf_card_edges x
  unfold instanceEdges
  exact h _

/-- The treasure node of `millerTree D k m hm x` has index `mSpine x D`: the definition stores `mSpine x D % (D * k + 1)`, and `tfSpine_lt` shows this residue is `mSpine x D` itself. The hypotheses `hD : 1 ≤ D`, `hk : 1 ≤ k` and `hm : 1 ≤ m` are those of the instance. -/
theorem millerTree_treasure {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) : (millerTree D k m hm x).treasure.val = mSpine x D := by
  show mSpine x D % (D * k + 1) = mSpine x D
  exact Nat.mod_eq_of_lt (tfSpine_lt x le_rfl)

end MobilityMatters.Survey.TreasureHunt.AdviceLower
