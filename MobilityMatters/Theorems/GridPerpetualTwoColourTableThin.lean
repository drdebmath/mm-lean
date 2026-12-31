module

public import MobilityMatters.Theorems.GridPerpetualTwoColourTableMain

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# The two-colour table on the thin grids: three rows

Linkage (audit task 327): class (b), a supporting file used by
`GridPerpetualTwoColourTableSolves.lean` (`twoColAlgo_solves`, the three-row case, through
`tour_closed3`), which serves the bridge `Survey/ExplorationLuminous/GeneratedGridPerpetualRefute.lean`
(`twoColAlgo_admitted`) that refutes
`obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` (record
`exploration-luminous/grid-fsync-perpetual-chirality/lower_bound/Bramas2023Chirality#eb751469b5cdc6163909a578db8e668cf8bc4af274725d0703ad183c37dad7e5`).

Companion of `GridPerpetualTwoColourTableWalk.lean`.

* **Three rows** (`tour_closed3`, `n ≥ 5` columns): from `Z3` (the pair on column `1`, rows `0`,
  `1`) the pair runs north along the west wall of the turned grid and turns at its top
  (`tour_S3b`, read through a quarter and a half turn), sweeps the columns (`tour_phase`), and
  turns back (`tour_S3a`), to `Z3` or its image by the half turn.
* **Two rows**: not in this file. The closed tour of the `2 × n` grid (`tour_closed2`,
  `n ≥ 3` columns) is in `GridPerpetualTwoColourTableTwo.lean`.
-/

namespace MobilityMatters.Theorems.GridPerpetualTwoColourTable

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGridVariants (moveG)
open MobilityMatters.Theorems.GridPerpetualVTwo22 (sig nbr_sig sig_lt)
open MobilityMatters.Theorems.GridPerpetualVOne32 (nb0 nb1 nb2 nb3 nbr_cases ex ex0 ex1 ex2 ex3)

section thin

variable {m n : ℕ}

/-! ## Three rows -/

lemma st_3a4 (hm : 3 ≤ m) (hn : 3 ≤ n) :
    nextS m n ⟨(0, 0), 1, (0, 1), 1⟩ = ⟨(0, 0), 0, (1, 1), 1⟩ :=
  nextS_mk (padjs 1 (nb1 (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

lemma st_3a5 (hm : 3 ≤ m) (hn : 3 ≤ n) :
    nextS m n ⟨(0, 0), 0, (1, 1), 1⟩ = ⟨(1, 0), 1, (1, 1), 1⟩ :=
  nextS_mk (pfar (nb2 (by omega) (by omega))) qfars

/-- **The turn of a grid with three rows**: from `SR (n - 3)` to `Z3`. -/
lemma tour_S3a (hm : m = 3) (hn : 5 ≤ n) :
    Tour m n ⟨(1, n - 3), 0, (1, n - 2), 1⟩ ⟨(0, 1), 1, (1, 1), 0⟩
      (fun v => Cv m n (n - 3) v ∨ (v.1 ≤ 1 ∧ v.2 ≤ 1)) := by
  subst hm
  have h1 := tour_runsplit (m := 3) (n := n) (r := 1) (c := n - 4) rfl (by omega)
  have e0 : (⟨(1, n - 4 + 1), 0, (1, n - 4 + 2), 1⟩ : St) = ⟨(1, n - 3), 0, (1, n - 2), 1⟩ := by
    simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  rw [e0] at h1
  have h2 := tour_cast (tour_walkers (m := 3) (n := n) (r := 1) (c := n - 4) rfl (by omega))
    (wst_zero (n := n) (by omega)) (wst_end (n := n) (by omega))
  have e1 : (⟨(1 + 1, n - 3 - (n - 4)), 1, (1 + 1, n - 2 - (n - 4)), 0⟩ : St) =
      ⟨(1 + 1, 0 + 1), 1, (1 + 1, 0 + 2), 0⟩ := by
    simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  rw [e1] at h2
  have h3 := tour_step (st_meet1 (m := 3) (n := n) (r := 1) (y := 0) rfl (by omega))
  have h4 := tour_step (st_t2 (m := 3) (n := n) (r := 1) rfl le_rfl (by omega))
  have h5 := tour_step (st_t3 (m := 3) (n := n) (k := 0) (by omega) (by omega))
  have h6 := tour_step (st_3a4 (m := 3) (n := n) le_rfl (by omega))
  have h7 := tour_step (st_3a5 (m := 3) (n := n) le_rfl (by omega))
  have h8 := tour_step (st_t4 (m := 3) (n := n) (k := 0) (by omega) (by omega))
  have h9 := tour_step (st_t5c (m := 3) (n := n) le_rfl (by omega))
  refine tour_mono (tour_trans h1 (tour_trans h2 (tour_trans h3 (tour_trans h4 (tour_trans h5
    (tour_trans h6 (tour_trans h7 (tour_trans h8 h9)))))))) (fun v hv => ?_)
  obtain ⟨x, z⟩ := v
  rcases hv with ⟨⟨hx, hz⟩ | ⟨hx1, hx2, hz⟩⟩ | ⟨hx, hz⟩
  · simp only at hx hz
    by_cases hz1 : z = n - 4 + 1
    · exact Or.inl ⟨by simp; omega, by simp; omega, by simp; omega⟩
    · by_cases hz2 : z = n - 4 + 2
      · exact Or.inl ⟨by simp; omega, by simp; omega, by simp; omega⟩
      · right; left
        have := walkers_cover (r := 1) (n := n) (c := n - 4) (y := z) (by omega) hz hz1 hz2
        rw [show x = 1 + 1 by omega]
        exact this
  · simp only at hx1 hx2 hz
    exact Or.inl ⟨hx1, hx2, by omega⟩
  · simp only at hx hz
    unfold Occ
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
      rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · right; right; right; right; right; left; simp
    · right; right; right; right; right; left; simp
    · right; right; right; left; simp
    · right; right; right; left; simp

lemma st_3b1 (hm : 3 ≤ m) (hn : 3 ≤ n) :
    nextS m n ⟨(0, 0), 1, (0, 1), 0⟩ = ⟨(0, 1), 0, (0, 2), 0⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb1 (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb1 (by omega) (by omega)))

lemma st_3b2 (hm : 3 ≤ m) (hn : n = 3) :
    nextS m n ⟨(0, 1), 0, (0, 2), 0⟩ = ⟨(1, 1), 0, (1, 2), 0⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb2 (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

lemma st_3b3 (hm : 3 ≤ m) (hn : n = 3) :
    nextS m n ⟨(1, 1), 0, (1, 2), 0⟩ = ⟨(2, 1), 1, (2, 2), 1⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb2 (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

lemma st_3b4 (hm : 4 ≤ m) (hn : n = 3) :
    nextS m n ⟨(2, 1), 1, (2, 2), 1⟩ = ⟨(2, 2), 1, (3, 2), 1⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb1 (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

lemma st_3b5 (hm : 5 ≤ m) (hn : n = 3) :
    nextS m n ⟨(2, 2), 1, (3, 2), 1⟩ = ⟨(2, 1), 0, (3, 1), 1⟩ :=
  nextS_mk (padj 2 (nb2 (by omega) (by omega)) (nb3 (by omega) (by omega) (by omega)))
    (qadj 0 (nb0 (by omega) (by omega) (by omega)) (nb3 (by omega) (by omega) (by omega)))

/-- **The turn of a grid with three columns**: from `NR 0` (columns `0`, `1`) the pair runs
north along the west wall and comes back south on columns `1`, `2`. -/
lemma tour_S3b {r : ℕ} (hm : r + 2 = m) (h5 : 5 ≤ m) (hn : n = 3) :
    Tour m n ⟨(r, 0), 1, (r, 1), 0⟩ ⟨(2, 1), 0, (3, 1), 1⟩
      (fun v => (v.2 ≤ 1 ∧ v.1 ≤ r) ∨ (v.1 ≤ 3 ∧ v.2 = 2) ∨ (1 ≤ v.1 ∧ v.1 ≤ 3 ∧ v.2 = 1)) := by
  have h1 := tour_iter (m := m) (n := n) r ⟨(r, 0), 1, (r, 1), 0⟩
  rw [iter_wr hm (by omega) r le_rfl, Nat.sub_self] at h1
  have h2 := tour_step (st_3b1 (m := m) (n := n) (by omega) (by omega))
  have h3 := tour_step (st_3b2 (m := m) (n := n) (by omega) hn)
  have h4 := tour_step (st_3b3 (m := m) (n := n) (by omega) hn)
  have h5 := tour_step (st_3b4 (m := m) (n := n) (by omega) hn)
  have h6 := tour_step (st_3b5 (m := m) (n := n) (by omega) hn)
  refine tour_mono (tour_trans h1 (tour_trans h2 (tour_trans h3 (tour_trans h4 (tour_trans h5
    h6))))) (fun v hv => ?_)
  obtain ⟨x, y⟩ := v
  rcases hv with ⟨hy, hx⟩ | ⟨hx, hy⟩ | ⟨hx1, hx, hy⟩
  · simp only at hy hx
    left
    refine ⟨r - x, by omega, ?_⟩
    rw [iter_wr hm (by omega) (r - x) (by omega)]
    unfold Occ
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
    · left; simp only [Prod.mk.injEq, and_true]; omega
    · right; simp only [Prod.mk.injEq, and_true]; omega
  · simp only at hx hy
    subst hy
    unfold Occ
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl
    · right; left; right; simp
    · right; right; left; right; simp
    · right; right; right; left; right; simp
    · right; right; right; right; left; right; simp
  · simp only at hx1 hx hy
    subst hy
    unfold Occ
    rcases (show x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl
    · right; right; left; right; simp
    · right; right; right; left; right; simp
    · right; right; right; right; right; right; simp

/-- What the closed tour of a grid with three rows occupies, before the half turn. -/
def C3 (n : ℕ) (v : ℕ × ℕ) : Prop :=
  (((2 - (2 - v.1) ≤ 1 ∧ n - 1 - v.2 ≤ n - 2) ∨ (n - 1 - v.2 ≤ 3 ∧ 2 - (2 - v.1) = 2) ∨
      (1 ≤ n - 1 - v.2 ∧ n - 1 - v.2 ≤ 3 ∧ 2 - (2 - v.1) = 1)) ∨
    PhC 3 n v) ∨
  ((n % 2 = 0 ∧ (Cv 3 n (n - 3) v ∨ (v.1 ≤ 1 ∧ v.2 ≤ 1))) ∨
    (n % 2 = 1 ∧ (Cv 3 n (n - 3) (2 - v.1, n - 1 - v.2) ∨ (2 - v.1 ≤ 1 ∧ n - 1 - v.2 ≤ 1))))

set_option maxHeartbeats 8000000 in
lemma cover3 {n x y : ℕ} (hn : 5 ≤ n) (hx : x < 3) (hy : y < n) :
    (n % 2 = 0 ∧ C3 n (x, y)) ∨ (n % 2 = 1 ∧ (C3 n (x, y) ∨ C3 n (2 - x, n - 1 - y))) := by
  unfold C3 PhC CS Cv
  simp only
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hq | hq <;>
  simp only [hq, Nat.one_ne_zero, zero_ne_one, false_and, false_or, true_and, or_false] <;>
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show n = 5 ∨ 6 ≤ n by omega) with rfl | hn6 <;> omega

/-- **The closed tour of a grid with three rows** (`n ≥ 5` columns), from `Z3`. -/
theorem tour_closed3 (hn : 5 ≤ n) :
    Tour 3 n ⟨(0, 1), 1, (1, 1), 0⟩ ⟨(0, 1), 1, (1, 1), 0⟩ (fun v => v.1 < 3 ∧ v.2 < n) := by
  have hZ : OnG 3 n ⟨(0, 1), 1, (1, 1), 0⟩ := by unfold OnG; simp; omega
  have hb := tour_S3b (m := n) (n := 3) (r := n - 2) (by omega) hn rfl
  have e : sigS 3 n ⟨(0, 1), 1, (1, 1), 0⟩ = ⟨(n - 2, 0), 1, (n - 2, 1), 0⟩ := by
    unfold sigS sig; simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  rw [← e] at hb
  have hH := tour_sig' (m := 3) (n := n)
    (W := fun v => (2 - v.1 ≤ 1 ∧ v.2 ≤ n - 2) ∨ (v.2 ≤ 3 ∧ 2 - v.1 = 2) ∨
      (1 ≤ v.2 ∧ v.2 ≤ 3 ∧ 2 - v.1 = 1))
    (onG_sig hZ) hb (fun v _ _ h => h)
  have e2 : sigS n 3 ⟨(2, 1), 0, (3, 1), 1⟩ = ⟨(1, 2), 0, (1, 3), 1⟩ := by
    unfold sigS sig; simp
  rw [e2] at hH
  have hH' := tour_psi' (m := 3) (n := n)
    (W := fun v => (2 - (2 - v.1) ≤ 1 ∧ n - 1 - v.2 ≤ n - 2) ∨ (n - 1 - v.2 ≤ 3 ∧ 2 - (2 - v.1) = 2) ∨
      (1 ≤ n - 1 - v.2 ∧ n - 1 - v.2 ≤ 3 ∧ 2 - (2 - v.1) = 1))
    (onG_psi hZ) hH (fun v h1 h2 h => ⟨by omega, by omega, h⟩)
  rw [psiS_psiS hZ, psiS_eq 3 n _ (by unfold OnG; simp; omega)] at hH'
  have e3 : (⟨(3 - 1 - 1, n - 1 - 2), 0, (3 - 1 - 1, n - 1 - 3), 1⟩ : St) =
      swap ⟨(1, n - 4), 1, (1, n - 3), 0⟩ := by
    simp only [swap, St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  simp only at hH'
  rw [e3] at hH'
  have hH2 := tour_swap_end hH'
  have hP := tour_phase (m := 3) (n := n) (r := 1) rfl le_rfl (by omega)
  have hA := tour_S3a (m := 3) (n := n) rfl hn
  by_cases hq : n % 2 = 0
  · rw [if_pos hq] at hP
    refine tour_mono (tour_trans hH2 (tour_trans hP hA)) (fun v ⟨h1, h2⟩ => ?_)
    obtain ⟨x, y⟩ := v
    simp only at h1 h2
    rcases cover3 hn h1 h2 with ⟨-, h⟩ | ⟨h, -⟩
    · unfold C3 at h
      rcases h with (h | h) | (⟨-, h⟩ | ⟨h', -⟩)
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · omega
    · omega
  · rw [if_neg hq] at hP
    have hA' := tour_psi' (m := 3) (n := n)
      (W := fun v => Cv 3 n (n - 3) (2 - v.1, n - 1 - v.2) ∨ (2 - v.1 ≤ 1 ∧ n - 1 - v.2 ≤ 1))
      (by unfold OnG; simp; omega) hA (fun v h1 h2 h => h)
    have hT := tour_trans hH2 (tour_trans hP hA')
    have hT' := tour_psi' (m := 3) (n := n) (W := fun v => C3 n (2 - v.1, n - 1 - v.2)) hZ hT
      (fun v h1 h2 h => by
        unfold C3 at h
        rcases h with (h | h) | (⟨h', -⟩ | ⟨-, h⟩)
        · exact Or.inl ⟨by simp; omega, by simp; omega, h⟩
        · exact Or.inr (Or.inl h)
        · omega
        · exact Or.inr (Or.inr ⟨by omega, by omega, h⟩))
    rw [psiS_psiS hZ] at hT'
    refine tour_mono (tour_trans hT hT') (fun v ⟨h1, h2⟩ => ?_)
    obtain ⟨x, y⟩ := v
    simp only at h1 h2
    rcases cover3 hn h1 h2 with ⟨h', -⟩ | ⟨-, h | h⟩
    · omega
    · left
      unfold C3 at h
      rcases h with (h | h) | (⟨h', -⟩ | ⟨-, h⟩)
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr (Or.inl h)
      · omega
      · exact Or.inr (Or.inr ⟨h1, h2, h⟩)
    · right
      exact ⟨h1, h2, h⟩

end thin


end MobilityMatters.Theorems.GridPerpetualTwoColourTable
