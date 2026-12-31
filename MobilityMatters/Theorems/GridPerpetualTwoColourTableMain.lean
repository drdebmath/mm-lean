module

public import MobilityMatters.Theorems.GridPerpetualTwoColourTableWalk

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# The two-colour table explores every grid: the closed tours

Linkage (audit task 327): class (b), a supporting file for `twoColAlgo_solves`
(`GridPerpetualTwoColourTableSolves.lean`), which uses this file's `tour_closed` (both sides at
least four) and `onG_Zs` directly; `Solves` reaches this file through its import of
`GridPerpetualTwoColourTableThin.lean`, which imports it, not through a declaration of Thin.  `twoColAlgo_solves` serves the
bridge `Survey/ExplorationLuminous/GeneratedGridPerpetualRefute.lean` (`twoColAlgo_admitted`) that
refutes `obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` (record
`exploration-luminous/grid-fsync-perpetual-chirality/lower_bound/Bramas2023Chirality#eb751469b5cdc6163909a578db8e668cf8bc4af274725d0703ad183c37dad7e5`).

Companion of `GridPerpetualTwoColourTable.lean` and `GridPerpetualTwoColourTableWalk.lean`.

* **A sweep** (`tour_sweep`): from `NR (n - 4)` (the pair on row `m - 2`, columns `n - 4`,
  `n - 3`) the run sweeps the columns (`tour_phase`) and turns (`tour_T`), and ends at the pair
  `Zs (m - 4)` on column `1` (`n` even) or at its image by the half turn (`n` odd).
* **The quarter turn links the sweeps**: `Zs (m - 4)` of the `m × n` grid is, turned by a
  quarter, the start `NR (m - 4)` of the sweep of the `n × m` grid.  So, from `Zs (m - 4)`, a
  sweep of the rows (the sweep of the `n × m` grid, turned back) and a sweep of the columns bring
  the run back to `Zs (m - 4)`, or to its image by the half turn, after which the same two sweeps,
  turned by a half, bring it back (`tour_closed`, `m, n ≥ 4`).
-/

namespace MobilityMatters.Theorems.GridPerpetualTwoColourTable

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Theorems.GridPerpetualVTwo22 (sig nbr_sig sig_lt)

section sweep

variable {m n : ℕ}

/-- What a sweep occupies. -/
def SwV (m n k : ℕ) (v : ℕ × ℕ) : Prop :=
  PhC m n v ∨ (n % 2 = 0 ∧ (Cv m n (n - 3) v ∨ Ct k v)) ∨
    (n % 2 = 1 ∧ v.1 < m ∧ v.2 < n ∧
      (Cv m n (n - 3) (m - 1 - v.1, n - 1 - v.2) ∨ Ct k (m - 1 - v.1, n - 1 - v.2)))

/-- **A sweep of the columns**, on a grid with `m = k + 4 ≥ 4` rows and `n ≥ 4` columns. -/
lemma tour_sweep {k : ℕ} (hm : k + 4 = m) (hn : 4 ≤ n) :
    Tour m n ⟨(k + 2, n - 4), 1, (k + 2, n - 3), 0⟩
      (if n % 2 = 0 then Zs k else psiS m n (Zs k)) (SwV m n k) := by
  have h1 := tour_phase (m := m) (n := n) (r := k + 2) (by omega) (by omega) hn
  by_cases hp : n % 2 = 0
  · rw [if_pos hp] at h1 ⊢
    refine tour_mono (tour_trans h1 (tour_T (m := m) (n := n) (k := k) hm hn)) (fun v hv => ?_)
    rcases hv with hv | hv | ⟨hv, -⟩
    · exact Or.inl hv
    · exact Or.inr hv.2
    · omega
  · rw [if_neg hp] at h1 ⊢
    have h2 := tour_psi' (m := m) (n := n)
      (W := fun v => Cv m n (n - 3) (m - 1 - v.1, n - 1 - v.2) ∨ Ct k (m - 1 - v.1, n - 1 - v.2))
      (by unfold OnG; simp; omega) (tour_T (m := m) (n := n) (k := k) hm hn) (fun v _ _ h => h)
    refine tour_mono (tour_trans h1 h2) (fun v hv => ?_)
    rcases hv with hv | ⟨hv, -⟩ | ⟨-, hv⟩
    · exact Or.inl hv
    · omega
    · exact Or.inr hv

/-- A tour carried by the quarter turn from the `n × m` grid to the `m × n` grid, with its
occupied nodes read back. -/
lemma tour_sig' {s t : St} {V W : ℕ × ℕ → Prop} (hs : OnG n m s) (h : Tour n m s t V)
    (hW : ∀ v : ℕ × ℕ, v.1 < m → v.2 < n → W v → V (v.2, m - 1 - v.1)) :
    Tour m n (sigS n m s) (sigS n m t) (fun v => v.1 < m ∧ v.2 < n ∧ W v) := by
  refine tour_mono (tour_sigma hs h) (fun v ⟨h1, h2, h3⟩ => ⟨(v.2, m - 1 - v.1), hW v h1 h2 h3, ?_⟩)
  obtain ⟨x, y⟩ := v
  simp only at h1 h2
  show (m - 1 - (m - 1 - x), y) = (x, y)
  simp only [Prod.mk.injEq, and_true]; omega

/-- The pair `Zs k` (column `1`, rows `k`, `k + 1`) lies on the `m × n` grid when `m = k + 4` and
`n ≥ 2`.  Used by `tour_round` and `tour_closed`. -/
lemma onG_Zs {k : ℕ} (hm : k + 4 = m) (hn : 2 ≤ n) : OnG m n (Zs k) := by
  unfold OnG Zs; simp; omega

/-- The start `NR` of a sweep of the columns (rows `k + 2`, columns `n - 4`, `n - 3`) lies on the
`m × n` grid when `m = k + 4` and `n ≥ 4`.  Used by `tour_round`. -/
lemma onG_NR {k : ℕ} (hm : k + 4 = m) (hn : 4 ≤ n) :
    OnG m n ⟨(k + 2, n - 4), 1, (k + 2, n - 3), 0⟩ := by
  unfold OnG; simp; omega

/-- The quarter turn of `Zs (m - 4)` is the start of the sweep of the `n × m` grid. -/
lemma sig_Zs {k l : ℕ} (hm : k + 4 = m) (hn : l + 4 = n) :
    sigS m n (Zs k) = ⟨(l + 2, m - 4), 1, (l + 2, m - 3), 0⟩ := by
  unfold sigS Zs sig
  simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega

/-- The half turn `psiS m n` is an involution on states of the `m × n` grid (restatement of
`psiS_psiS`). -/
lemma psi_psi_eq {s : St} (h : OnG m n s) : psiS m n (psiS m n s) = s := psiS_psiS h

/-- What the closed tour occupies, before the half turn: a sweep of the rows (the sweep of the
`n × m` grid, turned back) and a sweep of the columns. -/
def C1 (m n k l : ℕ) (v : ℕ × ℕ) : Prop :=
  (m % 2 = 0 ∧ (SwV n m l ((m - 1 - v.1, n - 1 - v.2).2, m - 1 - (m - 1 - v.1, n - 1 - v.2).1) ∨
      SwV m n k (m - 1 - v.1, n - 1 - v.2))) ∨
  (m % 2 = 1 ∧ (SwV n m l ((m - 1 - v.1, n - 1 - v.2).2, m - 1 - (m - 1 - v.1, n - 1 - v.2).1) ∨
      SwV m n k v))

/-- **One round**: a sweep of the rows and a sweep of the columns, from `Zs (m - 4)` to
`Zs (m - 4)` or to its image by the half turn. -/
lemma tour_round {k l : ℕ} (hm : k + 4 = m) (hn : l + 4 = n) :
    Tour m n (Zs k) (if (1 + m % 2 + n % 2) % 2 = 0 then Zs k else psiS m n (Zs k))
      (fun v => v.1 < m ∧ v.2 < n ∧ C1 m n k l v) := by
  have hZ := onG_Zs (m := m) (n := n) hm (by omega)
  have hH0 := tour_sweep (m := n) (n := m) (k := l) hn (by omega)
  rw [← sig_Zs hm hn] at hH0
  have hH := tour_sig' (W := fun v => SwV n m l (v.2, m - 1 - v.1))
    (onG_sig hZ) hH0 (fun v _ _ h => h)
  -- `hH : Tour m n (ψ Z) (σ (end))`
  have hV := tour_sweep (m := m) (n := n) (k := k) hm (by omega)
  have eNR : sigS n m (Zs l) = ⟨(k + 2, n - 4), 1, (k + 2, n - 3), 0⟩ := by
    have := sig_Zs (m := n) (n := m) (k := l) (l := k) hn hm
    rw [this]
  have hNR := onG_NR (m := m) (n := n) hm (by omega)
  by_cases hpm : m % 2 = 0
  · rw [if_pos hpm, eNR] at hH
    -- `hH : Tour m n (ψ Z) NR`; turn it by a half
    have hH' := tour_psi' (W := fun v => SwV n m l ((m - 1 - v.1, n - 1 - v.2).2,
      m - 1 - (m - 1 - v.1, n - 1 - v.2).1)) (onG_psi hZ) hH (fun v h1 h2 h => ⟨by omega, by omega, h⟩)
    rw [psiS_psiS hZ] at hH'
    have hV' := tour_psi' (W := fun v => SwV m n k (m - 1 - v.1, n - 1 - v.2)) hNR hV
      (fun v _ _ h => h)
    by_cases hpn : n % 2 = 0
    · rw [if_pos hpn] at hV'
      rw [if_neg (by omega)]
      refine tour_mono (tour_trans hH' hV') (fun v ⟨h1, h2, h3⟩ => ?_)
      rcases h3 with ⟨-, h3⟩ | ⟨h, -⟩
      · rcases h3 with h3 | h3
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, h3⟩
      · omega
    · rw [if_neg hpn, psiS_psiS hZ] at hV'
      rw [if_pos (by omega)]
      refine tour_mono (tour_trans hH' hV') (fun v ⟨h1, h2, h3⟩ => ?_)
      rcases h3 with ⟨-, h3⟩ | ⟨h, -⟩
      · rcases h3 with h3 | h3
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, h3⟩
      · omega
  · rw [if_neg hpm] at hH
    have e2 : sigS n m (psiS n m (Zs l)) = psiS m n (sigS n m (Zs l)) := rfl
    rw [e2, eNR] at hH
    have hH' := tour_psi' (W := fun v => SwV n m l ((m - 1 - v.1, n - 1 - v.2).2,
      m - 1 - (m - 1 - v.1, n - 1 - v.2).1)) (onG_psi hZ) hH (fun v h1 h2 h => ⟨by omega, by omega, h⟩)
    rw [psiS_psiS hZ, psiS_psiS hNR] at hH'
    by_cases hpn : n % 2 = 0
    · rw [if_pos hpn] at hV
      rw [if_pos (by omega)]
      refine tour_mono (tour_trans hH' hV) (fun v ⟨h1, h2, h3⟩ => ?_)
      rcases h3 with ⟨h, -⟩ | ⟨-, h3⟩
      · omega
      · rcases h3 with h3 | h3
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr h3
    · rw [if_neg hpn] at hV
      rw [if_neg (by omega)]
      refine tour_mono (tour_trans hH' hV) (fun v ⟨h1, h2, h3⟩ => ?_)
      rcases h3 with ⟨h, -⟩ | ⟨-, h3⟩
      · omega
      · rcases h3 with h3 | h3
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr h3


/-! ## Every node of a grid with both sides at least four

The nodes a sweep occupies contain simpler sets (`LC`): whole columns, whole rows, and a few
nodes near a corner (`LC_SwV`).  The rows and the columns of the two sweeps, and of their images
by the half turn, cover the grid (`cover_*`; every `m × n` grid with `m, n ≥ 4` except `5 × 5`,
which is checked separately). -/

/-- Columns, rows and corner nodes that a sweep of the `A × B` grid occupies. -/
def LC (A B k : ℕ) (v : ℕ × ℕ) : Prop :=
  ((B % 2 = 0 ∧ 6 ≤ B ∧ 2 ≤ v.2 ∧ v.2 + 2 ≤ B) ∨ (B % 2 = 1 ∧ 7 ≤ B ∧ 1 ≤ v.2 ∧ v.2 + 3 ≤ B) ∨
    (B = 4 ∧ v.2 ≤ 2)) ∨
  ((6 ≤ B ∧ (v.1 = 0 ∨ v.1 + 1 = A)) ∨ (B = 4 ∧ v.1 + 1 = A) ∨ (B = 5 ∧ v.1 = 0)) ∨
  ((B % 2 = 0 ∧ k ≤ v.1 ∧ v.1 ≤ k + 2 ∧ v.2 ≤ 1) ∨
    (B % 2 = 1 ∧ k ≤ A - 1 - v.1 ∧ A - 1 - v.1 ≤ k + 2 ∧ B - 1 - v.2 ≤ 1) ∨
    (B = 4 ∧ ((v.2 ≤ 1 ∧ v.1 + 2 ≤ A) ∨ (v.1 ≤ 1 ∧ v.2 = 2))))

set_option maxHeartbeats 4000000 in
/-- A node `(x, y)` of the `A × B` grid (`A = k + 4`, `B ≥ 4`) in the simpler set `LC A B k` is
occupied by a sweep, `SwV A B k`.  Used by `C1_of_D1`. -/
lemma LC_SwV {A B k x y : ℕ} (hA : k + 4 = A) (hB : 4 ≤ B) (hx : x < A) (hy : y < B)
    (h : LC A B k (x, y)) : SwV A B k (x, y) := by
  unfold LC at h
  unfold SwV PhC CS Cv Ct
  simp only at h ⊢
  rcases h with (h | h | h) | (h | h | h) | (h | h | h) <;> omega

/-- `C1` with the simpler sets. -/
def D1 (m n k l : ℕ) (v : ℕ × ℕ) : Prop :=
  (m % 2 = 0 ∧ (LC n m l (n - 1 - v.2, v.1) ∨ LC m n k (m - 1 - v.1, n - 1 - v.2))) ∨
  (m % 2 = 1 ∧ (LC n m l (n - 1 - v.2, v.1) ∨ LC m n k v))

/-- On the `m × n` grid (`m = k + 4`, `n = l + 4`), a node in `D1` is in `C1`: each `LC` disjunct is
turned into a sweep by `LC_SwV`.  Used by `tour_closed`. -/
lemma C1_of_D1 {m n k l x y : ℕ} (hm : k + 4 = m) (hn : l + 4 = n) (hx : x < m) (hy : y < n)
    (h : D1 m n k l (x, y)) : C1 m n k l (x, y) := by
  unfold D1 at h
  unfold C1
  simp only at h ⊢
  have e1 : n - 1 - (n - 1 - y) = y := by omega
  have e2 : m - 1 - (m - 1 - x) = x := by omega
  rcases h with ⟨hp, h | h⟩ | ⟨hp, h | h⟩
  · exact Or.inl ⟨hp, Or.inl (by rw [e2]; exact LC_SwV hn (by omega) (by omega) (by omega) h)⟩
  · exact Or.inl ⟨hp, Or.inr (LC_SwV hm (by omega) (by omega) (by omega) h)⟩
  · exact Or.inr ⟨hp, Or.inl (by rw [e2]; exact LC_SwV hn (by omega) (by omega) (by omega) h)⟩
  · exact Or.inr ⟨hp, Or.inr (LC_SwV hm (by omega) hx hy h)⟩

set_option maxHeartbeats 8000000 in
/-- The cover, when one round closes the tour (exactly one side odd). -/
lemma cover_one {m n k l x y : ℕ} (hm : k + 4 = m) (hn : l + 4 = n) (hx : x < m) (hy : y < n)
    (hpq : (1 + m % 2 + n % 2) % 2 = 0) : D1 m n k l (x, y) := by
  unfold D1 LC
  simp only
  rcases (show m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0 by omega) with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
  simp only [hp, hq, Nat.one_ne_zero, zero_ne_one, false_and, false_or, true_and, or_false] <;>
  rcases (show m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with rfl | rfl | hm6 <;>
  rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | hn6 <;> omega

set_option maxHeartbeats 8000000 in
/-- The cover, when two rounds close the tour (both sides even or both odd). -/
lemma cover_two {m n k l x y : ℕ} (hm : k + 4 = m) (hn : l + 4 = n) (hx : x < m) (hy : y < n)
    (hpq : ¬ (1 + m % 2 + n % 2) % 2 = 0) (h55 : ¬ (m = 5 ∧ n = 5)) :
    D1 m n k l (x, y) ∨ D1 m n k l (m - 1 - x, n - 1 - y) := by
  unfold D1 LC
  simp only
  rcases (show m % 2 = 0 ∧ n % 2 = 0 ∨ m % 2 = 1 ∧ n % 2 = 1 by omega) with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
  simp only [hp, hq, Nat.one_ne_zero, zero_ne_one, false_and, false_or, true_and, or_false] <;>
  rcases (show m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with rfl | rfl | hm6 <;>
  rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | hn6 <;> omega

/-- **The closed tour of a grid with both sides at least four** (not `5 × 5`): from
`Zs (m - 4)` the run comes back to `Zs (m - 4)` and occupies every node on the way. -/
theorem tour_closed {k l : ℕ} (hm : k + 4 = m) (hn : l + 4 = n) (h55 : ¬ (m = 5 ∧ n = 5)) :
    Tour m n (Zs k) (Zs k) (fun v => v.1 < m ∧ v.2 < n) := by
  have hZ := onG_Zs (m := m) (n := n) hm (by omega)
  have hR := tour_round (m := m) (n := n) hm hn
  by_cases hpq : (1 + m % 2 + n % 2) % 2 = 0
  · rw [if_pos hpq] at hR
    refine tour_mono hR (fun v ⟨h1, h2⟩ => ⟨h1, h2, ?_⟩)
    obtain ⟨x, y⟩ := v
    exact C1_of_D1 hm hn h1 h2 (cover_one hm hn h1 h2 hpq)
  · rw [if_neg hpq] at hR
    have hR' := tour_psi' (W := fun v => C1 m n k l (m - 1 - v.1, n - 1 - v.2)) hZ hR
      (fun v h1 h2 h => ⟨by omega, by omega, h⟩)
    rw [psiS_psiS hZ] at hR'
    refine tour_mono (tour_trans hR hR') (fun v ⟨h1, h2⟩ => ?_)
    obtain ⟨x, y⟩ := v
    simp only at h1 h2
    rcases cover_two hm hn h1 h2 hpq h55 with h | h
    · exact Or.inl ⟨h1, h2, C1_of_D1 hm hn h1 h2 h⟩
    · exact Or.inr ⟨h1, h2, C1_of_D1 hm hn (by omega) (by omega) h⟩

end sweep

end MobilityMatters.Theorems.GridPerpetualTwoColourTable
