module

public import MobilityMatters.Survey.TreasureHunt.BallEdgesModel

@[expose] public section

/-!
# The hard tree family `T(D, k)` of [Miller2015Tradeoffs] Thm 4.2 (p.15): the trees (hub #3085 piece)

Nodes `0 .. D*k` (index = node label). Root `v_0 = 0`; the children of `v_l` (level `l < D`) are the
nodes `l*k + 1 + j`, `j < k`; the child with `j = x l` is the spine node `v_(l+1)`, the others are
leaves. Port `0` of every non-root node leads to its parent; at the root port `j` leads to child `j`,
at an internal spine node port `j + 1` leads to child `j`. The port numbers at the far end (`mRevN`)
do not depend on `x`, so a node's view (label, degree, entry port, the `arrival` ports) is the same
in `T x` and `T y` wherever the trees agree (`millerSafe`).
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models

/-- `x i` as a number (`0` out of range). -/
def xAt {D k : ℕ} (x : Fin D → Fin k) (i : ℕ) : ℕ :=
  if h : i < D then (x ⟨i, h⟩).val else 0

/-- The level of a node `v ≠ 0`: it hangs from the spine node `v_(mLvl k v)`. -/
def mLvl (k v : ℕ) : ℕ := (v - 1) / k

/-- The forward slot of a node `v ≠ 0` at its spine node (`0 ≤ mPrt k v < k`). -/
def mPrt (k v : ℕ) : ℕ := (v - 1) % k

/-- The index of the spine node `v_i`: `v_0 = 0`, `v_(i+1) = i * k + 1 + x i`. -/
def mSpine {D k : ℕ} (x : Fin D → Fin k) (i : ℕ) : ℕ :=
  if i = 0 then 0 else (i - 1) * k + 1 + xAt x (i - 1)

/-- The node `v` is an internal spine node `v_(i+1)`, `i + 1 < D`. -/
def mInternal {D k : ℕ} (x : Fin D → Fin k) (v : ℕ) : Bool :=
  decide (v ≠ 0 ∧ mPrt k v = xAt x (mLvl k v) ∧ mLvl k v + 1 < D)

/-- The degree: `k` at the root, `k + 1` at an internal spine node, `1` elsewhere. -/
def mDeg {D k : ℕ} (x : Fin D → Fin k) (v : ℕ) : ℕ :=
  if v = 0 then (if 0 < D then k else 0) else if mInternal x v = true then k + 1 else 1

/-- The neighbour through port `p`: at the root port `p < k` leads to the child `1 + p`; at any
other node port `0` leads back to the parent and, at an internal spine node `v_(i+1)`, port
`1 ≤ p ≤ k` leads to the child `(i + 1) * k + p`; an invalid port leads to the node itself. -/
def mNbrN {D k : ℕ} (x : Fin D → Fin k) (v p : ℕ) : ℕ :=
  if v = 0 then (if p < mDeg x 0 then 1 + p else 0)
  else if p = 0 then mSpine x (mLvl k v)
  else if mInternal x v = true ∧ p ≤ k then (mLvl k v + 1) * k + p
  else v

/-- The port at the neighbour (independent of `x`): `0` from a parent to its child, the slot of
the child at its parent (shifted by one below the root) from a child to its parent. -/
def mRevN (k v p : ℕ) : ℕ :=
  if v ≠ 0 ∧ p = 0 then (if mLvl k v = 0 then mPrt k v else mPrt k v + 1) else 0

/-- `mNbrN` on the nodes. -/
def mNbr {D k : ℕ} (x : Fin D → Fin k) (v : Fin (D * k + 1)) (p : Fin (k + 1)) :
    Fin (D * k + 1) :=
  if h : mNbrN x v.val p.val < D * k + 1 then ⟨mNbrN x v.val p.val, h⟩ else v

/-- `mRevN` on the ports. -/
def mRev (k n : ℕ) (v : Fin n) (p : Fin (k + 1)) : Fin (k + 1) :=
  ⟨mRevN k v.val p.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

/-! ### Arithmetic of the node indices -/

/-- The in-range value `x i` of the spine choice is a valid slot: `xAt x i < k` whenever `i < D`. It is used to bound spine indices (`spine_lt`) and to show that spine nodes are valid children. -/
theorem xAt_lt {D k : ℕ} (x : Fin D → Fin k) {i : ℕ} (hi : i < D) : xAt x i < k := by
  unfold xAt; rw [dite_eq_left hi]; exact (x ⟨i, hi⟩).isLt

/-- Every node `v ≠ 0` of `T x` decomposes as `v = mLvl k v * k + 1 + mPrt k v` with level `< D` and slot `< k`. It is the inverse of the indexing used in `lvl_of`, and is used to bound levels in `nbrN_spec` and `nbrN_inj`. -/
theorem decomp_node {D k : ℕ} {v : ℕ} (hv0 : v ≠ 0) (hv : v < D * k + 1) :
    mLvl k v < D ∧ mPrt k v < k ∧ v = mLvl k v * k + 1 + mPrt k v := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hv; omega
    · exact h
  have h1 := Nat.div_add_mod (v - 1) k
  refine ⟨?_, Nat.mod_lt _ hk, ?_⟩
  · unfold mLvl
    rw [Nat.div_lt_iff_lt_mul hk]; omega
  · unfold mLvl mPrt; rw [Nat.mul_comm]; omega

/-- Index arithmetic: the node `l * k + 1 + j` with `j < k` has level `l` and slot `j` (`mLvl`, `mPrt`). It identifies children of `v_l` in the port computations of `nbrN_spec`. -/
theorem lvl_of {k l j : ℕ} (hj : j < k) :
    mLvl k (l * k + 1 + j) = l ∧ mPrt k (l * k + 1 + j) = j := by
  have hk : 0 < k := by omega
  have e : l * k + 1 + j - 1 = j + k * l := by rw [Nat.mul_comm]; omega
  unfold mLvl mPrt; rw [e]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hj]; simp
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- Unfolds the spine index: `v_(m+1) = m * k + 1 + x m`. Used to compute neighbours and degrees of spine nodes in `nbrN_spec` and `spine_lt`. -/
theorem spine_succ {D k : ℕ} (x : Fin D → Fin k) (m : ℕ) :
    mSpine x (m + 1) = m * k + 1 + xAt x m := by
  simp [mSpine]

/-- The spine node `v_l` (`l < D`) has index below `l * k + 1`, i.e. below the children of `v_l`. Used in `nbrN_inj` to separate the parent port from the child ports. -/
theorem spine_lt {D k : ℕ} (x : Fin D → Fin k) {l : ℕ} (hl : l < D) :
    mSpine x l < l * k + 1 := by
  rcases l with _ | m
  · simp [mSpine]
  · rw [spine_succ, Nat.succ_mul]; have := xAt_lt x (show m < D by omega); omega

/-- For a non-root node `v`, the degree `mDeg x v` is `k + 1` exactly when `v` is an internal spine node (`mInternal x v = true`), and `1` otherwise. The hypothesis `hv0` rules out the root case of `mDeg`, where the degree is `k` (or `0` when `D = 0`). -/
theorem deg_ne {D k : ℕ} (x : Fin D → Fin k) {v : ℕ} (hv0 : v ≠ 0) :
    mDeg x v = if mInternal x v = true then k + 1 else 1 := by
  simp [mDeg, hv0]

/-- Every non-root node `v` has positive degree: by `deg_ne`, `mDeg x v` is either `k + 1` or `1`, both strictly positive. -/
theorem deg_pos {D k : ℕ} (x : Fin D → Fin k) {v : ℕ} (hv0 : v ≠ 0) : 0 < mDeg x v := by
  rw [deg_ne x hv0]; split <;> omega

/-- The definition of `mInternal` unfolded: `v` is an internal spine node exactly when `v ≠ 0`, its slot `mPrt k v` is the spine choice `xAt x (mLvl k v)` at its level `mLvl k v`, and that level satisfies `mLvl k v + 1 < D`, so `v` has children below it. -/
theorem internal_iff {D k : ℕ} (x : Fin D → Fin k) (v : ℕ) :
    mInternal x v = true ↔ (v ≠ 0 ∧ mPrt k v = xAt x (mLvl k v) ∧ mLvl k v + 1 < D) := by
  simp [mInternal]

/-- Monotonicity of multiplication by `k`: from `a + 1 ≤ D` it follows that `(a + 1) * k ≤ D * k`. Used to bound indices below `D * k + 1`. -/
theorem le_Dk {D k a : ℕ} (h : a + 1 ≤ D) : (a + 1) * k ≤ D * k := Nat.mul_le_mul_right _ h

/-- The valid ports of a node `v ≠ 0`: port `0` to the parent, or a child port of an internal
spine node. -/
theorem nbrN_cases {D k : ℕ} (x : Fin D → Fin k) {v p : ℕ} (hv0 : v ≠ 0)
    (hp : p < mDeg x v) :
    (p = 0 ∧ mNbrN x v p = mSpine x (mLvl k v)) ∨
      (p ≠ 0 ∧ p ≤ k ∧ mInternal x v = true ∧ mNbrN x v p = (mLvl k v + 1) * k + p) := by
  rw [deg_ne x hv0] at hp
  by_cases hp0 : p = 0
  · left; subst hp0; simp [mNbrN, hv0]
  · right
    by_cases hi : mInternal x v = true
    · rw [ite_eq_left hi] at hp
      refine ⟨hp0, by omega, hi, ?_⟩
      simp [mNbrN, hv0, hp0, hi, show p ≤ k by omega]
    · rw [ite_eq_right hi] at hp; omega

/-- The port facts at the level of indices. -/
theorem nbrN_spec {D k : ℕ} (x : Fin D → Fin k) {v p : ℕ} (hv : v < D * k + 1)
    (hp : p < mDeg x v) :
    mNbrN x v p < D * k + 1 ∧ mNbrN x v p ≠ v ∧
      mRevN k v p % (k + 1) < mDeg x (mNbrN x v p) ∧
      mNbrN x (mNbrN x v p) (mRevN k v p % (k + 1)) = v := by
  by_cases hv0 : v = 0
  · subst hv0
    have hD : 0 < D := by
      by_contra hD; simp [mDeg, hD] at hp
    have hpk : p < k := by simpa [mDeg, hD] using hp
    have hn : mNbrN x 0 p = 1 + p := by simp [mNbrN, mDeg, hD, hpk]
    have hr : mRevN k 0 p = 0 := by simp [mRevN]
    have hl := (lvl_of (l := 0) hpk).1
    simp only [zero_mul, zero_add] at hl
    have hkD : 1 * k ≤ D * k := Nat.mul_le_mul_right _ hD
    rw [hn, hr, Nat.zero_mod]
    refine ⟨by omega, by omega, deg_pos x (by omega), ?_⟩
    simp [mNbrN, hl, mSpine]
  · obtain ⟨hl, hj, hvd⟩ := decomp_node hv0 hv
    rcases nbrN_cases x hv0 hp with ⟨hp0, hn⟩ | ⟨hp0, hpk, hi, hn⟩
    · subst hp0
      rw [hn]
      by_cases hl0 : mLvl k v = 0
      · have hr : mRevN k v 0 = mPrt k v := by simp [mRevN, hv0, hl0]
        rw [hr, Nat.mod_eq_of_lt (by omega), hl0]
        have hs : mSpine x 0 = 0 := by simp [mSpine]
        have hD : 0 < D := by omega
        rw [hs]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · simp [mDeg, hD, hj]
        · simp [mNbrN, mDeg, hD, hj]; rw [hl0] at hvd; omega
      · obtain ⟨m, hm⟩ : ∃ m, mLvl k v = m + 1 := ⟨mLvl k v - 1, by omega⟩
        have hr : mRevN k v 0 = mPrt k v + 1 := by simp [mRevN, hv0, hm]
        rw [hr, Nat.mod_eq_of_lt (by omega), hm, spine_succ]
        have hxm := xAt_lt x (show m < D by omega)
        obtain ⟨hlu, hpu⟩ := lvl_of (l := m) hxm
        have hiu : mInternal x (m * k + 1 + xAt x m) = true := by
          rw [internal_iff, hlu, hpu]; omega
        have hdu : mDeg x (m * k + 1 + xAt x m) = k + 1 := by
          rw [deg_ne x (by omega), ite_eq_left hiu]
        rw [hm] at hvd hl
        have hDk := le_Dk (k := k) (show m + 1 ≤ D by omega)
        rw [Nat.succ_mul] at hDk hvd
        refine ⟨by omega, by omega, by rw [hdu]; omega, ?_⟩
        simp only [mNbrN, hiu, hlu, true_and]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.succ_mul]; omega
    · rw [internal_iff] at hi
      obtain ⟨-, hjx, hlD⟩ := hi
      have hr : mRevN k v p = 0 := by simp [mRevN, hp0]
      rw [hn, hr, Nat.zero_mod]
      have e : (mLvl k v + 1) * k + p = (mLvl k v + 1) * k + 1 + (p - 1) := by omega
      have hlu := (lvl_of (k := k) (l := mLvl k v + 1) (j := p - 1) (by omega)).1
      rw [← e] at hlu
      have hDk := le_Dk (k := k) (show mLvl k v + 1 + 1 ≤ D by omega)
      have hs := spine_succ x (mLvl k v)
      have hm1 : (mLvl k v + 1) * k = mLvl k v * k + k := Nat.succ_mul _ _
      have hm2 : (mLvl k v + 1 + 1) * k = mLvl k v * k + k + k := by
        rw [Nat.succ_mul, hm1]
      refine ⟨by omega, by omega, deg_pos x (by omega), ?_⟩
      simp only [mNbrN, hlu]
      simp [hs]
      rw [ite_eq_right (by omega)]; omega

/-- Distinct valid ports lead to distinct neighbours: if `v < D * k + 1` and both `p` and `q` are valid ports of `v` (`p < mDeg x v` and `q < mDeg x v`) with `p ≠ q`, then `mNbrN x v p ≠ mNbrN x v q`. -/
theorem nbrN_inj {D k : ℕ} (x : Fin D → Fin k) {v p q : ℕ} (hv : v < D * k + 1)
    (hp : p < mDeg x v) (hq : q < mDeg x v) (hpq : p ≠ q) : mNbrN x v p ≠ mNbrN x v q := by
  by_cases hv0 : v = 0
  · subst hv0
    have hD : 0 < D := by
      by_contra hD; simp [mDeg, hD] at hp
    have hpk : p < k := by simpa [mDeg, hD] using hp
    have hqk : q < k := by simpa [mDeg, hD] using hq
    simp [mNbrN, mDeg, hD, hpk, hqk]; omega
  · obtain ⟨hl, -, -⟩ := decomp_node hv0 hv
    have hs := spine_lt x hl
    rcases nbrN_cases x hv0 hp with ⟨hp0, hnp⟩ | ⟨hp0, -, -, hnp⟩ <;>
      rcases nbrN_cases x hv0 hq with ⟨hq0, hnq⟩ | ⟨hq0, -, -, hnq⟩ <;>
      rw [hnp, hnq] <;> (try rw [Nat.succ_mul] at *) <;> omega

/-- When `p` is a valid port of `v` (`p.val < mDeg x v.val`), the `Fin`-valued neighbour `mNbr x v p` has value `mNbrN x v.val p.val`: the range bound from `nbrN_spec` selects the first branch of the definition of `mNbr`. -/
theorem mNbr_val {D k : ℕ} (x : Fin D → Fin k) (v : Fin (D * k + 1)) (p : Fin (k + 1))
    (hp : p.val < mDeg x v.val) : (mNbr x v p).val = mNbrN x v.val p.val := by
  unfold mNbr; rw [dite_eq_left (nbrN_spec x v.isLt hp).1]

/-- The degree of any node `v` is at most `k + 1`: by definition `mDeg x v.val` is `k`, `k + 1`, `1`, or `0` (at the root when `D = 0`). -/
theorem mDeg_le {D k : ℕ} (x : Fin D → Fin k) (v : Fin (D * k + 1)) : mDeg x v.val ≤ k + 1 := by
  unfold mDeg; split_ifs <;> omega

/-- The `Fin`-valued version of `nbrN_inj`: for valid ports `p` and `q` of `v` with `p ≠ q`, the neighbours `mNbr x v p` and `mNbr x v q` differ, via `mNbr_val` and `nbrN_inj`. -/
theorem mNbr_inj {D k : ℕ} (x : Fin D → Fin k) (v : Fin (D * k + 1)) (p q : Fin (k + 1)) :
    p.val < mDeg x v.val → q.val < mDeg x v.val → p ≠ q → mNbr x v p ≠ mNbr x v q := by
  intro hp hq hpq h
  apply nbrN_inj x v.isLt hp hq (fun e => hpq (Fin.ext e))
  rw [← mNbr_val x v p hp, ← mNbr_val x v q hq, h]

/-- The reverse port `mRev k (D * k + 1) v p` is a valid port of the neighbour `mNbr x v p` whenever `p` is a valid port of `v`: this is the third component of `nbrN_spec`, transferred through `mNbr_val`. -/
theorem mRev_valid {D k : ℕ} (x : Fin D → Fin k) (v : Fin (D * k + 1)) (p : Fin (k + 1)) :
    p.val < mDeg x v.val → (mRev k (D * k + 1) v p).val < mDeg x (mNbr x v p).val := by
  intro hp
  rw [mNbr_val x v p hp]
  exact (nbrN_spec x v.isLt hp).2.2.1

/-- Going out through a valid port `p` of `v` and back through the reverse port `mRev k (D * k + 1) v p` returns to `v`: the fourth component of `nbrN_spec`, transferred through `mNbr_val` and `mRev_valid`. -/
theorem mRev_spec {D k : ℕ} (x : Fin D → Fin k) (v : Fin (D * k + 1)) (p : Fin (k + 1)) :
    p.val < mDeg x v.val → mNbr x (mNbr x v p) (mRev k (D * k + 1) v p) = v := by
  intro hp
  apply Fin.ext
  rw [mNbr_val x _ _ (mRev_valid x v p hp)]
  show mNbrN x (mNbr x v p).val (mRevN k v.val p.val % (k + 1)) = v.val
  rw [mNbr_val x v p hp]
  exact (nbrN_spec x v.isLt hp).2.2.2

/-- The port graph of the tree `T x`. -/
def millerPortGraph {D k : ℕ} (x : Fin D → Fin k) :
    MobilityMatters.Graphs.AgentsRound.PortGraph (Fin (D * k + 1)) (k + 1) where
  degree v := mDeg x v.val
  degree_le := mDeg_le x
  nbr := mNbr x
  nbr_inj := mNbr_inj x
  rev := mRev k (D * k + 1)
  rev_valid := mRev_valid x
  rev_spec := mRev_spec x

/-- A valid port of `u` leads to `v`. -/
def millerAdj {D k : ℕ} (x : Fin D → Fin k) (u v : Fin (D * k + 1)) : Prop :=
  ∃ p : Fin (k + 1), p.val < mDeg x u.val ∧ mNbr x u p = v

/-- The underlying simple graph of `T x`. -/
def millerH {D k : ℕ} (x : Fin D → Fin k) : SimpleGraph (Fin (D * k + 1)) :=
  SimpleGraph.fromRel (millerAdj x)

/-- Adjacency in the underlying simple graph `millerH x` is exactly `millerAdj x`: `millerH` is `SimpleGraph.fromRel (millerAdj x)`, and adjacency is symmetric because `mRev_valid` and `mRev_spec` give a return port for every valid port, while irreflexivity follows from `nbrN_spec` (a valid port never leads back to the same node). -/
theorem millerH_adj {D k : ℕ} (x : Fin D → Fin k) (u v : Fin (D * k + 1)) :
    (millerH x).Adj u v ↔ millerAdj x u v := by
  have hsymm : ∀ a b, millerAdj x a b → millerAdj x b a := by
    rintro a b ⟨p, hp, rfl⟩
    exact ⟨mRev k _ a p, mRev_valid x a p hp, mRev_spec x a p hp⟩
  rw [millerH, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact hsymm _ _ h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    obtain ⟨p, hp, he⟩ := h
    have hne := (nbrN_spec x u.isLt hp).2.1
    rw [← mNbr_val x u p hp, he] at hne
    exact hne rfl

/-- **The tree `T x`** of the family `T(D, k)`: `m` agents at the root `v_0 = 0`, the treasure at
`v_D`, node labels visible (the node's index, `nodeLabel` by default). -/
noncomputable def millerTree (D k m : ℕ) (hm : 1 ≤ m) (x : Fin D → Fin k) : GraphAgentInstance where
  n := D * k + 1
  D := k + 1
  G := millerPortGraph x
  H := millerH x
  hAdj := Classical.decRel _
  compat := millerH_adj x
  team := m
  hteam := hm
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := m
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := ⟨mSpine x D % (D * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  labelsVisible := true

/-- A walk on `T x` from the root: each round it stays or moves through a valid port. -/
def MillerTreeWalk {D k : ℕ} (x : Fin D → Fin k) (W : ℕ → Fin (D * k + 1)) : Prop :=
  W 0 = 0 ∧ ∀ t, W (t + 1) = W t ∨ millerAdj x (W t) (W (t + 1))

/-- **The miss count** `g x i`: the exits of the walk from `v_i` to a leaf child of `v_i`
strictly before its first exit from `v_i` to `v_(i+1)` (`0` if there is none). -/
noncomputable def missCount {D k : ℕ} (x : Fin D → Fin k) (W : ℕ → Fin (D * k + 1))
    (i : Fin D) : ℕ := by
  classical
  exact if h : ∃ t, (W t).val = mSpine x i.val ∧ (W (t + 1)).val = mSpine x (i.val + 1) then
    ((Finset.range (Nat.find h)).filter (fun t => (W t).val = mSpine x i.val ∧
      (W (t + 1)).val ≠ 0 ∧ mLvl k (W (t + 1)).val = i.val ∧
      mPrt k (W (t + 1)).val ≠ xAt x i.val)).card
  else 0

/-- The nodes whose neighbourhood (degree, neighbours, ports) is the same in `T x` and `T y`, and
whose own index is reached the same way: the root, and every node `c` at level `l` with `x`, `y`
equal below `l` that is not the forward child of `v_l` in either tree when `x l ≠ y l`. -/
def millerSafe {D k : ℕ} (x y : Fin D → Fin k) (c : ℕ) : Prop :=
  c = 0 ∨ ((∀ i < mLvl k c, xAt x i = xAt y i) ∧
    (xAt x (mLvl k c) ≠ xAt y (mLvl k c) →
      mPrt k c ≠ xAt x (mLvl k c) ∧ mPrt k c ≠ xAt y (mLvl k c)))

end MobilityMatters.Survey.TreasureHunt.AdviceLower
