module

public import MobilityMatters.Assemble.CollaborativeExplorationCore

@[expose] public section

/-!
# Collaborative exploration, large teams: the hard trees `T(q)` of [Dereniowski2015Fast] Thm 4.1

Family lemma file (subtask of hub task 464; reusable by hub task 468, `large_local`).
[Dereniowski2015Fast] Thm 4.1, proof p.47 (Fig. 3): the tree `T(q)` has a root `r`, `D` levels
`V_1, …, V_D` of `Δ` nodes each, and `κ` extra leaves attached to the root; on every level
`i < D` exactly one node, the **heavy** node of column `q i`, is the parent of all `Δ` nodes of
level `i + 1`.  `n = D Δ + κ + 1` nodes.

Indices: the root is `0`; the node of level `i ≥ 1` and column `j < Δ` is `1 + (i - 1) Δ + j`
(`nodeAt`); the extra leaf `e < κ` is `D Δ + 1 + e`.

Ports (port bound `Δ + κ + 1`): at the root, port `p < Δ` leads to the level-1 node of column `p`
and port `Δ + e` to the extra leaf `e`; at every other node port `0` leads to the parent, and at
the heavy node of level `i` port `p ∈ [1, Δ]` leads to the level-`(i+1)` node of column `p - 1`.
An invalid port (`p ≥` degree) leads back to the node itself and its reverse port is `p`.  So the
degree, the ports and the reverse ports of a node of level `< i` (and of the root and the extra
leaves) do not depend on `q i, q (i+1), …`: the indistinguishability the adversary needs.

The instance: a team of `k` agents, all on the root, labels `0, …, k - 1`, visible node labels.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- The number of nodes: the root, `D` levels of `Δ` nodes, `κ` extra leaves. -/
def hN (D Δ κ : ℕ) : ℕ := D * Δ + κ + 1

/-- The level of a level node `x` (`1 ≤ x ≤ D Δ`). -/
def lvOf (Δ x : ℕ) : ℕ := (x - 1) / Δ + 1

/-- The column of a level node `x`. -/
def colOf (Δ x : ℕ) : ℕ := (x - 1) % Δ

/-- The node of level `i ≥ 1` and column `j`. -/
def nodeAt (Δ i j : ℕ) : ℕ := 1 + (i - 1) * Δ + j

/-- Whether `x` is the heavy node of its level (a level node of level `< D` in column `q`). -/
def isHeavy (D Δ : ℕ) (q : ℕ → Fin Δ) (x : ℕ) : Bool :=
  decide (1 ≤ x ∧ x ≤ D * Δ ∧ lvOf Δ x < D ∧ colOf Δ x = (q (lvOf Δ x)).val)

/-- The parent of a non-root node: the root for level 1 and the extra leaves, the heavy node of
the level above otherwise. -/
def hPar (D Δ : ℕ) (q : ℕ → Fin Δ) (x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ D * Δ ∧ 2 ≤ lvOf Δ x then nodeAt Δ (lvOf Δ x - 1) (q (lvOf Δ x - 1)).val
  else 0

/-- The degree. -/
def hDeg (D Δ κ : ℕ) (q : ℕ → Fin Δ) (x : ℕ) : ℕ :=
  if x = 0 then Δ + κ
  else if isHeavy D Δ q x then Δ + 1 else 1

/-- The neighbour behind the port `p` (`x` itself for an invalid port). -/
def hNbr (D Δ κ : ℕ) (q : ℕ → Fin Δ) (x p : ℕ) : ℕ :=
  if x = 0 then
    (if p < Δ then 1 + p else if p < Δ + κ then D * Δ + 1 + (p - Δ) else 0)
  else if p = 0 then hPar D Δ q x
  else if isHeavy D Δ q x ∧ p ≤ Δ then nodeAt Δ (lvOf Δ x + 1) (p - 1)
  else x

/-- The port of `hNbr x p` that leads back to `x` (`p` for an invalid port). -/
def hRev (D Δ κ : ℕ) (q : ℕ → Fin Δ) (x p : ℕ) : ℕ :=
  if p < hDeg D Δ κ q x then
    (if x = 0 then 0
     else if x ≤ D * Δ then
       (if p = 0 then (if lvOf Δ x = 1 then colOf Δ x else colOf Δ x + 1) else 0)
     else Δ + (x - (D * Δ + 1)))
  else p
/-! ### Helpers (hub task 482): the arithmetic of the level nodes `1 + m Δ + c`

Status of this file ([Dereniowski2015Fast] Thm 4.1, p.47, Fig. 3): `hDeg_le`, `hNbr_lt`,
`hNbr_inj`, `hRev_lt`, `hRev_valid`, `hRev_spec`, `hCompat`, `hNbr_cases`, `hardInst_isTree`
(connected, `n - 1` edges) and `hardInst_depth` are PROVED (standard axioms only).  The helpers
`htr_*`, `htLv*` adapt the parent-array arguments of `TreeNAgents/ParentTree.lean` (not imported:
closure budget of `LargeGlobal/TreeLower.lean`). -/

/-- The level of the level node `1 + m * Δ + c` is `m + 1`, provided `c < Δ`. The hypothesis `hc : c < Δ` puts `c` in one column, so the division in `lvOf` picks out exactly `m`. -/
theorem htr_lvOf {Δ m c : ℕ} (hc : c < Δ) : lvOf Δ (1 + m * Δ + c) = m + 1 := by
  unfold lvOf
  have h : 1 + m * Δ + c - 1 = c + Δ * m := by rw [Nat.mul_comm]; omega
  rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < Δ), Nat.div_eq_of_lt hc, Nat.zero_add]

/-- The column of the level node `1 + m * Δ + c` is `c`, provided `c < Δ`. The hypothesis `hc : c < Δ` puts `c` in one column, so the remainder in `colOf` recovers exactly `c`. -/
theorem htr_colOf {Δ m c : ℕ} (hc : c < Δ) : colOf Δ (1 + m * Δ + c) = c := by
  unfold colOf
  have h : 1 + m * Δ + c - 1 = c + Δ * m := by rw [Nat.mul_comm]; omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- For any node index `x`, the column `colOf Δ x` is below `Δ`, provided `hΔ : 1 ≤ Δ` makes `Δ` a positive modulus for the remainder in `colOf`. No restriction on `x` is needed. -/
theorem htr_colOf_lt {Δ : ℕ} (hΔ : 1 ≤ Δ) (x : ℕ) : colOf Δ x < Δ :=
  Nat.mod_lt _ (by omega)

/-- `nodeAt Δ (m + 1) c` is the level node `1 + m * Δ + c`: the inverse of the `lvOf`/`colOf` reading, with no hypothesis on `m` or `c`. -/
theorem htr_nodeAt (Δ m c : ℕ) : nodeAt Δ (m + 1) c = 1 + m * Δ + c := by
  unfold nodeAt; rw [Nat.add_sub_cancel]

/-- Every positive index `x` decomposes as `1 + m * Δ + c` with `c < Δ`, provided `hΔ : 1 ≤ Δ` and `hx : 1 ≤ x`. The witnesses are the quotient and remainder of `x - 1` upon division by `Δ`. -/
theorem htr_decomp {Δ x : ℕ} (hΔ : 1 ≤ Δ) (hx : 1 ≤ x) :
    ∃ m c, c < Δ ∧ x = 1 + m * Δ + c := by
  refine ⟨(x - 1) / Δ, (x - 1) % Δ, Nat.mod_lt _ (by omega), ?_⟩
  have := Nat.div_add_mod (x - 1) Δ
  rw [Nat.mul_comm] at this; omega

/-- For a column `c` with `hc : c < Δ`, the level node `1 + m * Δ + c` lies among the first `D` levels, i.e. `1 + m * Δ + c ≤ D * Δ`, exactly when `m < D`. -/
theorem htr_le_iff {D Δ m c : ℕ} (hc : c < Δ) : 1 + m * Δ + c ≤ D * Δ ↔ m < D := by
  constructor
  · intro h
    by_contra h'
    have : D * Δ ≤ m * Δ := Nat.mul_le_mul_right _ (by omega)
    omega
  · intro h
    have : (m + 1) * Δ ≤ D * Δ := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this; omega

/-- Every node is the root, a level node `1 + m Δ + c` (`c < Δ`, `m < D`) or an extra leaf. -/
theorem htr_cases {D Δ : ℕ} (hΔ : 1 ≤ Δ) (x : ℕ) :
    x = 0 ∨ (∃ m c, c < Δ ∧ m < D ∧ x = 1 + m * Δ + c) ∨ D * Δ < x := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  by_cases hl : x ≤ D * Δ
  · obtain ⟨m, c, hc, rfl⟩ := htr_decomp hΔ (by omega : 1 ≤ x)
    exact Or.inr (Or.inl ⟨m, c, hc, (htr_le_iff hc).1 hl, rfl⟩)
  · exact Or.inr (Or.inr (by omega))

/-- For `q : ℕ → Fin Δ` and a level node `1 + m * Δ + c` with `hc : c < Δ` and `hm : m < D`, `isHeavy D Δ q` is `decide (m + 1 < D ∧ c = (q (m + 1)).val)`: the node is heavy exactly when its level `m + 1` is below `D` and its column is the column `q` selects at that level. -/
theorem htr_isHeavy {D Δ m c : ℕ} (q : ℕ → Fin Δ) (hc : c < Δ) (hm : m < D) :
    isHeavy D Δ q (1 + m * Δ + c) = decide (m + 1 < D ∧ c = (q (m + 1)).val) := by
  unfold isHeavy
  rw [htr_lvOf hc, htr_colOf hc]
  have := (htr_le_iff (D := D) (m := m) hc).2 hm
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨-, -, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, this, h1, h2⟩

/-- For `q : ℕ → Fin Δ` and a level node `1 + m * Δ + c` with `hc : c < Δ` and `hm : m < D`, the parent `hPar D Δ q` is `0` (the root) when `m = 0`, i.e. on level `1`, and is the heavy node `nodeAt Δ m (q m).val` of level `m` when `1 ≤ m`. -/
theorem htr_hPar {D Δ m c : ℕ} (q : ℕ → Fin Δ) (hc : c < Δ) (hm : m < D) :
    hPar D Δ q (1 + m * Δ + c) = if 1 ≤ m then nodeAt Δ m (q m).val else 0 := by
  unfold hPar
  rw [htr_lvOf hc]
  have := (htr_le_iff (D := D) hc).2 hm
  by_cases h : 1 ≤ m
  · rw [ite_eq_left ⟨by omega, this, by omega⟩, ite_eq_left h, Nat.add_sub_cancel]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- An extra leaf, i.e. an index `x` with `hx : D * Δ < x` beyond all level nodes, is not heavy and its parent `hPar D Δ q x` is the root `0`. -/
theorem htr_leaf {D Δ x : ℕ} (q : ℕ → Fin Δ) (hx : D * Δ < x) :
    isHeavy D Δ q x = false ∧ hPar D Δ q x = 0 := by
  unfold isHeavy hPar
  refine ⟨?_, by rw [ite_eq_right (fun h => by omega)]⟩
  simp only [decide_eq_false_iff_not]
  exact fun h => by omega

/-- The root `0` is not heavy and its parent `hPar D Δ q 0` is `0` itself, by the definition of `hPar` for non-level nodes. -/
theorem htr_root {D Δ : ℕ} (q : ℕ → Fin Δ) : isHeavy D Δ q 0 = false ∧ hPar D Δ q 0 = 0 := by
  unfold isHeavy hPar
  refine ⟨?_, by rw [ite_eq_right (fun h => by omega)]⟩
  simp only [decide_eq_false_iff_not]
  exact fun h => by omega

/-- For `hΔ : 1 ≤ Δ` and any non-root index `x` (`hx : x ≠ 0`), the parent `hPar D Δ q x` is a strictly smaller index than `x`, so repeatedly taking parents decreases the index and reaches the root. -/
theorem htr_hPar_lt {D Δ : ℕ} (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x : ℕ} (hx : x ≠ 0) :
    hPar D Δ q x < x := by
  rcases htr_cases (D := D) hΔ x with h | ⟨m, c, hc, hm, rfl⟩ | hl
  · exact absurd h hx
  · rw [htr_hPar q hc hm]
    split_ifs with h1
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [htr_nodeAt, Nat.succ_mul]
      have := (q (m' + 1)).isLt
      omega
    · omega
  · rw [(htr_leaf q hl).2]; omega

/-- For any non-root index `x` (`hx : x ≠ 0`), the degree `hDeg D Δ κ q x` is positive: a non-root node has at least the port to its parent. -/
theorem htr_deg_pos {D Δ κ : ℕ} (q : ℕ → Fin Δ) {x : ℕ} (hx : x ≠ 0) : 0 < hDeg D Δ κ q x := by
  unfold hDeg; rw [ite_eq_right hx]; split_ifs <;> omega

theorem htr_nbr_zero {D Δ κ : ℕ} (q : ℕ → Fin Δ) {x : ℕ} (hx : x ≠ 0) :
    hNbr D Δ κ q x 0 = hPar D Δ q x := by
  unfold hNbr; rw [ite_eq_right hx, ite_eq_left rfl]

/-- An invalid port leads back to the node. -/
theorem htr_invalid {D Δ κ : ℕ} (q : ℕ → Fin Δ) {x p : ℕ} (hp : hDeg D Δ κ q x ≤ p) :
    hNbr D Δ κ q x p = x := by
  unfold hDeg at hp
  unfold hNbr
  split_ifs at hp ⊢ <;> simp_all <;> omega

theorem hDeg_le {D Δ κ : ℕ} (q : ℕ → Fin Δ) (x : ℕ) : hDeg D Δ κ q x ≤ Δ + κ + 1 := by
  unfold hDeg; split_ifs <;> omega

theorem hNbr_lt {D Δ κ : ℕ} (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x : ℕ}
    (hx : x < hN D Δ κ) (p : ℕ) : hNbr D Δ κ q x p < hN D Δ κ := by
  have hDD : Δ ≤ D * Δ := Nat.le_mul_of_pos_left _ hD
  unfold hN at hx ⊢
  rcases htr_cases (D := D) hΔ x with rfl | ⟨m, c, hc, hm, rfl⟩ | hl
  · unfold hNbr; rw [ite_eq_left rfl]; split_ifs <;> omega
  · have hle := (htr_le_iff (D := D) hc).2 hm
    unfold hNbr
    rw [ite_eq_right (by omega), htr_isHeavy q hc hm, htr_lvOf hc]
    split_ifs with h0 h1
    · have := htr_hPar_lt (D := D) hΔ q (x := 1 + m * Δ + c) (by omega); omega
    · simp only [decide_eq_true_eq] at h1
      obtain ⟨⟨h1, -⟩, h2⟩ := h1
      rw [htr_nodeAt]
      have := (htr_le_iff (D := D) (Δ := Δ) (m := m + 1) (c := p - 1) (by omega)).2 h1
      omega
    · omega
  · unfold hNbr
    rw [ite_eq_right (by omega), (htr_leaf q hl).1, (htr_leaf q hl).2]
    split_ifs <;> simp_all

theorem hNbr_inj {D Δ κ : ℕ} (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x p p' : ℕ}
    (hx : x < hN D Δ κ) (hp : p < hDeg D Δ κ q x) (hp' : p' < hDeg D Δ κ q x) (hpp : p ≠ p') :
    hNbr D Δ κ q x p ≠ hNbr D Δ κ q x p' := by
  have hDD : Δ ≤ D * Δ := Nat.le_mul_of_pos_left _ hD
  rcases htr_cases (D := D) hΔ x with rfl | ⟨m, c, hc, hm, rfl⟩ | hl
  · unfold hDeg at hp hp'
    unfold hNbr
    simp only [↓reduceIte] at hp hp' ⊢
    split_ifs <;> omega
  · have hpar := htr_hPar_lt (D := D) hΔ q (x := 1 + m * Δ + c) (by omega)
    unfold hDeg at hp hp'
    unfold hNbr
    rw [ite_eq_right (by omega)] at hp hp' ⊢
    rw [htr_isHeavy q hc hm] at hp hp' ⊢
    rw [htr_lvOf hc]
    have key : ∀ r, 1 ≤ r → r ≤ Δ → 1 + m * Δ + c < nodeAt Δ (m + 1 + 1) (r - 1) := by
      intro r _ _
      rw [htr_nodeAt, Nat.succ_mul]; omega
    split_ifs at hp hp' ⊢ with h1 h2 h3 h4 h5 h6 <;> simp only [decide_eq_true_eq] at * <;>
      first
      | omega
      | (have := key p' (by omega) (by omega); omega)
      | (have := key p (by omega) (by omega); omega)
      | (unfold nodeAt; omega)
  · unfold hDeg at hp hp'
    rw [ite_eq_right (by omega), (htr_leaf q hl).1] at hp hp'
    simp at hp hp'
    omega

theorem hRev_lt {D Δ κ : ℕ} (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x p : ℕ} (hx : x < hN D Δ κ)
    (hp : p < Δ + κ + 1) : hRev D Δ κ q x p < Δ + κ + 1 := by
  have := htr_colOf_lt hΔ x
  unfold hN at hx
  unfold hRev
  split_ifs <;> omega

theorem hRev_valid {D Δ κ : ℕ} (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x p : ℕ}
    (hx : x < hN D Δ κ) (hp : p < hDeg D Δ κ q x) :
    hRev D Δ κ q x p < hDeg D Δ κ q (hNbr D Δ κ q x p) := by
  have hDD : Δ ≤ D * Δ := Nat.le_mul_of_pos_left _ hD
  unfold hN at hx
  unfold hRev
  rw [ite_eq_left hp]
  rcases htr_cases (D := D) hΔ x with rfl | ⟨m, c, hc, hm, rfl⟩ | hl
  · rw [ite_eq_left rfl]
    apply htr_deg_pos
    unfold hNbr; rw [ite_eq_left rfl]
    unfold hDeg at hp; rw [ite_eq_left rfl] at hp
    split_ifs <;> omega
  · have hle := (htr_le_iff (D := D) hc).2 hm
    rw [ite_eq_right (by omega), ite_eq_left hle, htr_lvOf hc, htr_colOf hc]
    by_cases h0 : p = 0
    · subst h0
      rw [ite_eq_left rfl, htr_nbr_zero q (by omega), htr_hPar q hc hm]
      by_cases h1 : 1 ≤ m
      · rw [ite_eq_left h1, ite_eq_right (by omega)]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hq := (q (m' + 1)).isLt
        rw [htr_nodeAt]
        unfold hDeg
        rw [ite_eq_right (by omega), htr_isHeavy q hq (by omega)]
        simp only [decide_eq_true_eq]
        rw [ite_eq_left ⟨by omega, trivial⟩]
        omega
      · rw [ite_eq_right h1, ite_eq_left (by omega)]
        unfold hDeg; rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right h0]
      apply htr_deg_pos
      have := htr_hPar_lt (D := D) hΔ q (x := 1 + m * Δ + c) (by omega)
      unfold hNbr
      rw [ite_eq_right (by omega), ite_eq_right h0]
      split_ifs
      · unfold nodeAt; omega
      · omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold hDeg at hp
    rw [ite_eq_right (by omega), (htr_leaf q hl).1] at hp
    simp at hp
    subst hp
    rw [htr_nbr_zero q (by omega), (htr_leaf q hl).2]
    unfold hDeg; rw [ite_eq_left rfl]; omega

theorem hRev_spec {D Δ κ : ℕ} (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x p : ℕ}
    (hx : x < hN D Δ κ) (hp : p < hDeg D Δ κ q x) :
    hNbr D Δ κ q (hNbr D Δ κ q x p) (hRev D Δ κ q x p) = x := by
  have hDD : Δ ≤ D * Δ := Nat.le_mul_of_pos_left _ hD
  unfold hN at hx
  unfold hRev
  rw [ite_eq_left hp]
  rcases htr_cases (D := D) hΔ x with rfl | ⟨m, c, hc, hm, rfl⟩ | hl
  · rw [ite_eq_left rfl]
    unfold hDeg at hp; rw [ite_eq_left rfl] at hp
    by_cases h1 : p < Δ
    · have e : hNbr D Δ κ q 0 p = 1 + 0 * Δ + p := by
        unfold hNbr; rw [ite_eq_left rfl, ite_eq_left h1]; omega
      rw [e, htr_nbr_zero q (by omega), htr_hPar q h1 hD, ite_eq_right (by omega)]
    · have e : hNbr D Δ κ q 0 p = D * Δ + 1 + (p - Δ) := by
        unfold hNbr; rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_left hp]
      rw [e, htr_nbr_zero q (by omega), (htr_leaf q (by omega)).2]
  · have hle := (htr_le_iff (D := D) hc).2 hm
    rw [ite_eq_right (by omega), ite_eq_left hle, htr_lvOf hc, htr_colOf hc]
    by_cases h0 : p = 0
    · subst h0
      rw [ite_eq_left rfl, htr_nbr_zero q (by omega), htr_hPar q hc hm]
      by_cases h1 : 1 ≤ m
      · rw [ite_eq_left h1, ite_eq_right (by omega)]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hq := (q (m' + 1)).isLt
        rw [htr_nodeAt]
        unfold hNbr
        rw [ite_eq_right (by omega), ite_eq_right (by omega), htr_isHeavy q hq (by omega), htr_lvOf hq]
        simp only [decide_eq_true_eq]
        rw [ite_eq_left ⟨⟨by omega, trivial⟩, by omega⟩, Nat.add_sub_cancel, htr_nodeAt]
      · rw [ite_eq_right h1, ite_eq_left (by omega)]
        have hm0 : m = 0 := by omega
        subst hm0
        unfold hNbr; rw [ite_eq_left rfl, ite_eq_left hc]; omega
    · rw [ite_eq_right h0]
      unfold hDeg at hp
      rw [ite_eq_right (by omega), htr_isHeavy q hc hm] at hp
      split_ifs at hp with hh
      · simp only [decide_eq_true_eq] at hh
        obtain ⟨hh1, hh2⟩ := hh
        have e : hNbr D Δ κ q (1 + m * Δ + c) p = 1 + (m + 1) * Δ + (p - 1) := by
          unfold hNbr
          rw [ite_eq_right (by omega), ite_eq_right h0, htr_isHeavy q hc hm, htr_lvOf hc, htr_nodeAt]
          simp only [decide_eq_true_eq]
          rw [ite_eq_left ⟨⟨hh1, hh2⟩, by omega⟩]
        rw [e, htr_nbr_zero q (by omega), htr_hPar q (by omega) hh1, ite_eq_left (by omega),
          htr_nodeAt, ← hh2]
      · omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold hDeg at hp
    rw [ite_eq_right (by omega), (htr_leaf q hl).1] at hp
    simp at hp
    subst hp
    rw [htr_nbr_zero q (by omega), (htr_leaf q hl).2]
    unfold hNbr
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega)]
    omega

/-- A valid port leads to the parent (port `0` of a non-root node) or to a child. -/
theorem htr_valid {D Δ κ : ℕ} (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x p : ℕ}
    (hx : x < hN D Δ κ) (hp : p < hDeg D Δ κ q x) :
    (x ≠ 0 ∧ p = 0 ∧ hNbr D Δ κ q x p = hPar D Δ q x) ∨
      (hNbr D Δ κ q x p ≠ 0 ∧ hPar D Δ q (hNbr D Δ κ q x p) = x) := by
  have hDD : Δ ≤ D * Δ := Nat.le_mul_of_pos_left _ hD
  unfold hN at hx
  rcases htr_cases (D := D) hΔ x with rfl | ⟨m, c, hc, hm, rfl⟩ | hl
  · right
    unfold hDeg at hp; rw [ite_eq_left rfl] at hp
    by_cases h1 : p < Δ
    · have e : hNbr D Δ κ q 0 p = 1 + 0 * Δ + p := by
        unfold hNbr; rw [ite_eq_left rfl, ite_eq_left h1]; omega
      rw [e, htr_hPar q h1 hD, ite_eq_right (by omega)]
      exact ⟨by omega, rfl⟩
    · have e : hNbr D Δ κ q 0 p = D * Δ + 1 + (p - Δ) := by
        unfold hNbr; rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_left hp]
      rw [e, (htr_leaf q (by omega)).2]
      exact ⟨by omega, rfl⟩
  · by_cases h0 : p = 0
    · subst h0
      exact Or.inl ⟨by omega, rfl, htr_nbr_zero q (by omega)⟩
    · right
      unfold hDeg at hp
      rw [ite_eq_right (by omega), htr_isHeavy q hc hm] at hp
      split_ifs at hp with hh
      · simp only [decide_eq_true_eq] at hh
        obtain ⟨hh1, hh2⟩ := hh
        have e : hNbr D Δ κ q (1 + m * Δ + c) p = 1 + (m + 1) * Δ + (p - 1) := by
          unfold hNbr
          rw [ite_eq_right (by omega), ite_eq_right h0, htr_isHeavy q hc hm, htr_lvOf hc,
            htr_nodeAt]
          simp only [decide_eq_true_eq]
          rw [ite_eq_left ⟨⟨hh1, hh2⟩, by omega⟩]
        rw [e, htr_hPar q (by omega) hh1, ite_eq_left (by omega), htr_nodeAt, ← hh2]
        exact ⟨by omega, rfl⟩
      · omega
  · left
    unfold hDeg at hp
    rw [ite_eq_right (by omega), (htr_leaf q hl).1] at hp
    simp at hp
    subst hp
    exact ⟨by omega, rfl, htr_nbr_zero q (by omega)⟩


/-- The port-labelled hard tree. -/
def hGraph (D Δ κ : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) :
    PortGraph (Fin (hN D Δ κ)) (Δ + κ + 1) where
  degree x := hDeg D Δ κ q x.val
  degree_le x := hDeg_le q x.val
  nbr x p := ⟨hNbr D Δ κ q x.val p.val, hNbr_lt hD hΔ q x.isLt p.val⟩
  nbr_inj x _ _ hp hp' hpp h :=
    hNbr_inj hD hΔ q x.isLt hp hp' (fun e => hpp (Fin.ext e)) (congrArg Fin.val h)
  rev x p := ⟨hRev D Δ κ q x.val p.val, hRev_lt hΔ q x.isLt p.isLt⟩
  rev_valid x _ hp := hRev_valid hD hΔ q x.isLt hp
  rev_spec x _ hp := Fin.ext (hRev_spec hD hΔ q x.isLt hp)

/-- The underlying simple graph: the edges between a non-root node and its parent. -/
def hH (D Δ κ : ℕ) (q : ℕ → Fin Δ) : SimpleGraph (Fin (hN D Δ κ)) :=
  SimpleGraph.fromRel (fun a b : Fin (hN D Δ κ) => a.val ≠ 0 ∧ hPar D Δ q a.val = b.val)

/-- The adjacency of `hH` is decidable. -/
abbrev hH_decAdj (D Δ κ : ℕ) (q : ℕ → Fin Δ) : DecidableRel (hH D Δ κ q).Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ ((a.val ≠ 0 ∧ hPar D Δ q a.val = b.val) ∨
      (b.val ≠ 0 ∧ hPar D Δ q b.val = a.val)))
    (SimpleGraph.fromRel_adj
      (fun a b : Fin (hN D Δ κ) => a.val ≠ 0 ∧ hPar D Δ q a.val = b.val) a b).symm

theorem hCompat (D Δ κ : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ)
    (a b : Fin (hN D Δ κ)) :
    (hH D Δ κ q).Adj a b ↔
      ∃ p : Fin (Δ + κ + 1), p.val < (hGraph D Δ κ hD hΔ q).degree a ∧
        (hGraph D Δ κ hD hΔ q).nbr a p = b := by
  simp only [hH, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨⟨0, by omega⟩, htr_deg_pos q h1, Fin.ext ?_⟩
      show hNbr D Δ κ q a.val 0 = b.val
      rw [htr_nbr_zero q h1, h2]
    · have hp0 : 0 < hDeg D Δ κ q b.val := htr_deg_pos q h1
      have hv := hRev_valid hD hΔ q b.isLt hp0
      have hs := hRev_spec hD hΔ q b.isLt hp0
      rw [htr_nbr_zero q h1, h2] at hv hs
      exact ⟨⟨hRev D Δ κ q b.val 0, hRev_lt hΔ q b.isLt (by omega)⟩, hv, Fin.ext hs⟩
  · rintro ⟨p, hp, he⟩
    have he' : hNbr D Δ κ q a.val p.val = b.val := congrArg Fin.val he
    have hp' : p.val < hDeg D Δ κ q a.val := hp
    rcases htr_valid hD hΔ q a.isLt hp' with ⟨h0, -, h⟩ | ⟨h0, h⟩
    · rw [he'] at h
      have := htr_hPar_lt (D := D) hΔ q h0
      refine ⟨fun e => ?_, Or.inl ⟨h0, h.symm⟩⟩
      have := congrArg Fin.val e
      omega
    · rw [he'] at h0 h
      have := htr_hPar_lt (D := D) hΔ q h0
      refine ⟨fun e => ?_, Or.inr ⟨h0, h⟩⟩
      have := congrArg Fin.val e
      omega

/-- **The hard instance** `T(q)`: `k` agents on the root, labels `0, …, k - 1`, visible node
labels, port bound `Δ + κ + 1`. -/
noncomputable def hardInst (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k)
    (q : ℕ → Fin Δ) : GraphAgentInstance where
  n := hN D Δ κ
  D := Δ + κ + 1
  G := hGraph D Δ κ hD hΔ q
  H := hH D Δ κ q
  hAdj := hH_decAdj D Δ κ q
  compat := hCompat D Δ κ hD hΔ q
  team := k
  hteam := hk
  start := fun _ => ⟨0, by unfold hN; omega⟩
  labels := fun i => i.val
  blackHole := ⟨0, by unfold hN; omega⟩
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := ⟨0, by unfold hN; omega⟩
  labelsVisible := true

/-- **Locality on ℕ**: a port leads to the node itself, to the parent, or to a child. -/
theorem hNbr_cases {D Δ κ : ℕ} (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x : ℕ}
    (hx : x < hN D Δ κ) (p : ℕ) :
    hNbr D Δ κ q x p = x ∨ (x ≠ 0 ∧ hPar D Δ q x = hNbr D Δ κ q x p) ∨
      (hNbr D Δ κ q x p ≠ 0 ∧ hPar D Δ q (hNbr D Δ κ q x p) = x) := by
  by_cases hp : p < hDeg D Δ κ q x
  · rcases htr_valid hD hΔ q hx hp with ⟨h0, -, h⟩ | ⟨h0, h⟩
    · exact Or.inr (Or.inl ⟨h0, h.symm⟩)
    · exact Or.inr (Or.inr ⟨h0, h⟩)
  · exact Or.inl (htr_invalid q (by omega))

/-! ### Helpers (hub task 482): the tree and its levels -/

theorem htr_adj_parent {D Δ κ : ℕ} (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x : ℕ} (hx : x < hN D Δ κ)
    (h0 : x ≠ 0) :
    (hH D Δ κ q).Adj ⟨x, hx⟩ ⟨hPar D Δ q x, lt_trans (htr_hPar_lt hΔ q h0) hx⟩ := by
  have := htr_hPar_lt (D := D) hΔ q h0
  rw [hH, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl ⟨h0, rfl⟩⟩
  have h' : x = hPar D Δ q x := congrArg Fin.val h
  omega

/-- The level of a node: `0` at the root, `lvOf` on the level nodes, `1` on the extra leaves. -/
def htLv (D Δ x : ℕ) : ℕ := if x = 0 then 0 else if x ≤ D * Δ then lvOf Δ x else 1

theorem htLv_par {D Δ : ℕ} (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x : ℕ} (h0 : x ≠ 0) :
    htLv D Δ (hPar D Δ q x) + 1 = htLv D Δ x := by
  rcases htr_cases (D := D) hΔ x with h | ⟨m, c, hc, hm, rfl⟩ | hl
  · exact absurd h h0
  · have hle := (htr_le_iff (D := D) hc).2 hm
    rw [htr_hPar q hc hm]
    by_cases h1 : 1 ≤ m
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hq := (q (m' + 1)).isLt
      have hle' := (htr_le_iff (D := D) hq).2 (by omega : m' < D)
      rw [ite_eq_left h1, htr_nodeAt]
      unfold htLv
      rw [ite_eq_right (by omega : ¬ (1 + m' * Δ + (q (m' + 1)).val = 0)), ite_eq_left hle',
        htr_lvOf hq, ite_eq_right h0, ite_eq_left hle, htr_lvOf hc]
    · rw [ite_eq_right h1]
      unfold htLv
      rw [ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_right h0, ite_eq_left hle, htr_lvOf hc]
      omega
  · unfold htLv
    rw [(htr_leaf q hl).2, ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_right h0,
      ite_eq_right (by omega : ¬ x ≤ D * Δ)]

theorem htLv_le {D Δ : ℕ} (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (x : ℕ) : htLv D Δ x ≤ D := by
  unfold htLv
  split_ifs with h0 hl
  · omega
  · obtain ⟨m, c, hc, rfl⟩ := htr_decomp hΔ (by omega : 1 ≤ x)
    rw [htr_lvOf hc]
    have := (htr_le_iff hc).1 hl
    omega
  · omega

theorem htLv_top {D Δ : ℕ} (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) : htLv D Δ (D * Δ) = D := by
  have h1 : 1 ≤ D * Δ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold htLv
  rw [ite_eq_right (by omega), ite_eq_left le_rfl]
  obtain ⟨m, c, hc, he⟩ := htr_decomp hΔ h1
  rw [he, htr_lvOf hc]
  have hm := (htr_le_iff (D := D) hc).1 (le_of_eq he.symm)
  by_contra hne
  have : (m + 1 + 1) * Δ ≤ D * Δ := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul, Nat.succ_mul] at this
  omega

theorem htr_walk_to_root {D Δ κ : ℕ} (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) (hN1 : 0 < hN D Δ κ) :
    ∀ x (hx : x < hN D Δ κ), ∃ w : (hH D Δ κ q).Walk ⟨x, hx⟩ ⟨0, hN1⟩,
      w.length = htLv D Δ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · exact ⟨SimpleGraph.Walk.nil, by unfold htLv; rw [ite_eq_left rfl]; rfl⟩
  · have hp := htr_hPar_lt (D := D) hΔ q (x := x) (by omega)
    obtain ⟨w, hw⟩ := ih (hPar D Δ q x) hp (lt_trans hp hx)
    exact ⟨SimpleGraph.Walk.cons (htr_adj_parent hΔ q hx (by omega)) w,
      by rw [SimpleGraph.Walk.length_cons, hw, htLv_par hΔ q (by omega)]⟩

theorem htLv_adj {D Δ κ : ℕ} (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {a b : Fin (hN D Δ κ)}
    (h : (hH D Δ κ q).Adj a b) : htLv D Δ b.val ≤ htLv D Δ a.val + 1 := by
  simp only [hH, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := htLv_par (D := D) hΔ q h1; rw [h2] at this; omega
  · have := htLv_par (D := D) hΔ q h1; rw [h2] at this; omega

theorem htLv_walk {D Δ κ : ℕ} (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {u v : Fin (hN D Δ κ)}
    (w : (hH D Δ κ q).Walk u v) : htLv D Δ v.val ≤ htLv D Δ u.val + w.length := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := htLv_adj hΔ q h
    omega

/-- The distance from the root is the level. -/
theorem htr_dist {D Δ κ : ℕ} (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) (hN1 : 0 < hN D Δ κ)
    (v : Fin (hN D Δ κ)) : (hH D Δ κ q).dist ⟨0, hN1⟩ v = htLv D Δ v.val := by
  obtain ⟨w, hw⟩ := htr_walk_to_root hΔ q hN1 v.val v.isLt
  apply le_antisymm
  · have := SimpleGraph.dist_le w.reverse
    rw [SimpleGraph.Walk.length_reverse, hw] at this
    exact this
  · obtain ⟨p, hp⟩ := w.reverse.reachable.exists_walk_length_eq_dist
    have := htLv_walk hΔ q p
    rw [hp] at this
    have h0 : htLv D Δ 0 = 0 := by unfold htLv; rw [ite_eq_left rfl]
    simp only [h0, Nat.zero_add] at this
    exact this


/-- The hard instance is a tree. -/
theorem hardInst_isTree (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k)
    (q : ℕ → Fin Δ) : (hardInst D Δ κ k hD hΔ hk q).H.IsTree := by
  show (hH D Δ κ q).IsTree
  have hN1 : 0 < hN D Δ κ := by unfold hN; omega
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have hr : ∀ v : Fin (hN D Δ κ), (hH D Δ κ q).Reachable v ⟨0, hN1⟩ := fun v => by
      obtain ⟨w, -⟩ := htr_walk_to_root hΔ q hN1 v.val v.isLt
      exact ⟨w⟩
    have : Nonempty (Fin (hN D Δ κ)) := ⟨⟨0, hN1⟩⟩
    exact ⟨fun u v => (hr u).trans (hr v).symm⟩
  have hne : ∀ x : {x : Fin (hN D Δ κ) // x ≠ ⟨0, hN1⟩}, x.1.val ≠ 0 := fun x h =>
    x.2 (Fin.ext h)
  let f : {x : Fin (hN D Δ κ) // x ≠ ⟨0, hN1⟩} → (hH D Δ κ q).edgeSet := fun x =>
    ⟨s(x.1, ⟨hPar D Δ q x.1.val, lt_trans (htr_hPar_lt hΔ q (hne x)) x.1.isLt⟩),
      htr_adj_parent hΔ q x.1.isLt (hne x)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h := congrArg Subtype.val hxy
      simp only [f, Sym2.eq_iff, Fin.ext_iff] at h
      have hx := htr_hPar_lt (D := D) hΔ q (hne x)
      have hy := htr_hPar_lt (D := D) hΔ q (hne y)
      rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Fin.ext h)
      · omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        simp only [hH, SimpleGraph.fromRel_adj] at he
        rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨⟨a, fun h => h1 (by rw [h])⟩, Subtype.ext ?_⟩
          simp only [f]
          congr 1
          exact Fin.ext h2
        · refine ⟨⟨b, fun h => h1 (by rw [h])⟩, Subtype.ext ?_⟩
          simp only [f]
          rw [Sym2.eq_swap]
          congr 1
          exact Fin.ext h2
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  omega


/-- Its depth (the eccentricity of the root) is `D`. -/
theorem hardInst_depth (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k)
    (q : ℕ → Fin Δ) :
    MobilityMatters.Assemble.CollaborativeExploration.depth (hardInst D Δ κ k hD hΔ hk q) = D := by
  have hN1 : 0 < hN D Δ κ := by unfold hN; omega
  have hDΔ : D * Δ < hN D Δ κ := by unfold hN; omega
  unfold MobilityMatters.Assemble.CollaborativeExploration.depth
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    exact (le_of_eq (htr_dist hΔ q hN1 v)).trans (htLv_le hD hΔ v.val)
  · show D ≤ Finset.univ.sup (fun v : Fin (hN D Δ κ) => (hH D Δ κ q).dist ⟨0, hN1⟩ v)
    have h : (hH D Δ κ q).dist ⟨0, hN1⟩ (⟨D * Δ, hDΔ⟩ : Fin (hN D Δ κ)) ≤ _ :=
      Finset.le_sup (f := fun v : Fin (hN D Δ κ) => (hH D Δ κ q).dist ⟨0, hN1⟩ v)
        (Finset.mem_univ (⟨D * Δ, hDΔ⟩ : Fin (hN D Δ κ)))
    rw [htr_dist hΔ q hN1, htLv_top hD hΔ] at h
    exact h

end MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree
