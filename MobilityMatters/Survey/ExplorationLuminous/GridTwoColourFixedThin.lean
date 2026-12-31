module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedWide

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# The fixed-start table on the grids with two rows and with two columns: Theorems T and C

Companion of `GridTwoColourFixedWide.lean`.  Section 4.6 of
`proof/grid-two-colour-fixed-start.md`:

* the last phase of two rows (`KK`, (T6)–(T8)), **Lemma Last2** (`halts_last2`) and its half turn;
* **Theorem T** (`halts_two`): for `m = 2`, `n ≥ 3`, from `SStar` the run stops and every node is
  occupied;
* **Theorem C** (`halts_cols`): for `n = 2`, `m ≥ 3`: (K0), then the quarter turn of Lemma Last2
  for the `2 × m` grid.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move)
open MobilityMatters.Theorems.GridPerpetualVOne32 (nb0 nb1 nb2 nb3 ex)
open MobilityMatters.Theorems.GridPerpetualVTwo22 (sig)
open MobilityMatters.Theorems.GridPerpetualTwoColourTable (St Occ swap OnG sigS psi psi_eq psiS
  psiS_eq far_of moveG_step moveG_stay e4 gW ex_e4')

section thin

variable {n : ℕ}

/-! ### Two rows: the last phase -/

/-- The first robot of the last phase: on `(1, 0)` with colour `1` at even times, on `(0, 0)`
with colour `0` at odd times. -/
def xK (t : ℕ) : (ℕ × ℕ) × Fin 2 := if t % 2 = 0 then ((1, 0), 1) else ((0, 0), 0)

/-- The second robot of the last phase, on the row `0`: east with colour `0`, back west with
colour `1`. -/
def yK (n t : ℕ) : ℕ × Fin 2 := if t + 2 ≤ n then (1 + t, 0) else (2 * n - 3 - t, 1)

/-- The state of the last phase of two rows, `t` rounds after (E5). -/
def KK (n t : ℕ) : St := ⟨(xK t).1, (xK t).2, (0, (yK n t).1), (yK n t).2⟩

lemma yK_ok {t : ℕ} (ht : t + 4 ≤ 2 * n) : LnOk n (yK n t) := by
  unfold yK LnOk
  by_cases h : t + 2 ≤ n
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

lemma yK_next {t : ℕ} (hn : 3 ≤ n) (ht : t + 5 ≤ 2 * n) : Ln n (yK n t) = yK n (t + 1) := by
  unfold yK Ln
  by_cases h1 : t + 2 ≤ n
  · rw [if_pos h1]
    simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ite_false, zero_ne_one]
    by_cases h2 : 1 + t + 1 = n
    · rw [if_pos h2, if_neg (show ¬ t + 1 + 2 ≤ n by omega)]
      simp only [Prod.mk.injEq, and_true]; omega
    · rw [if_neg h2, if_pos (show t + 1 + 2 ≤ n by omega)]
      simp only [Prod.mk.injEq, and_true]; omega
  · rw [if_neg h1, if_neg (show ¬ t + 1 + 2 ≤ n by omega)]
    simp only [ite_true]
    rw [if_neg (show 2 * n - 3 - t ≠ 0 by omega)]
    simp only [Prod.mk.injEq, and_true]; omega

lemma yK_one {t : ℕ} (ht : t + 4 ≤ 2 * n) : 1 ≤ (yK n t).1 := by
  unfold yK
  by_cases h : t + 2 ≤ n
  · rw [if_pos h]; simp only; omega
  · rw [if_neg h]; simp only; omega

lemma yK_two {t : ℕ} (ht : t + 5 ≤ 2 * n) (hodd : t % 2 = 1) : 2 ≤ (yK n t).1 := by
  unfold yK
  by_cases h : t + 2 ≤ n
  · rw [if_pos h]; simp only; omega
  · rw [if_neg h]; simp only; omega

/-- **(T6)** -/
lemma st_t6 {t : ℕ} (hn : 3 ≤ n) (ht : t + 5 ≤ 2 * n) : nextS 2 n (KK n t) = KK n (t + 1) := by
  have hy1 := yK_one (n := n) (t := t) (by omega)
  have hok := yK_ok (n := n) (t := t) (by omega)
  have hnx := yK_next (n := n) (t := t) hn ht
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have hx : xK t = ((1, 0), 1) := by simp [xK, h]
    have hx' : xK (t + 1) = ((0, 0), 0) := by
      have : (t + 1) % 2 ≠ 0 := by omega
      simp [xK, this]
    unfold KK
    rw [hx, hx', ← hnx]
    exact nextS_mk (lone_SW hn (Or.inl ⟨rfl, rfl, rfl⟩) (by simp <;> omega) (far_of (by simp <;> omega)))
      (lone_N le_rfl hn hok (Or.inr ⟨rfl, rfl, rfl⟩) (by simp <;> omega) (far_of (by simp <;> omega)))
  · have hy2 := yK_two (n := n) (t := t) ht h
    have hx : xK t = ((0, 0), 0) := by
      have : t % 2 ≠ 0 := by omega
      simp [xK, this]
    have hx' : xK (t + 1) = ((1, 0), 1) := by
      have : (t + 1) % 2 = 0 := by omega
      simp [xK, this]
    unfold KK
    rw [hx, hx', ← hnx]
    exact nextS_mk (lone_NW hn (Or.inl ⟨rfl, rfl, rfl⟩) (by simp <;> omega) (far_of (by simp <;> omega)))
      (lone_N le_rfl hn hok (Or.inr ⟨rfl, rfl, rfl⟩) (by simp <;> omega) (far_of (by simp <;> omega)))

/-- **(T7)** -/
lemma st_t7 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 0), 1, (0, 1), 1⟩ = ⟨(0, 0), 0, (0, 0), 1⟩ :=
  nextS_mk (xfar (nb0 (by omega) (by omega) (by omega))) (yfar (nb3 (by omega) (by omega) (by omega)))

lemma KK_zero (hn : 3 ≤ n) : KK n 0 = ⟨(1, 0), 1, (0, 1), 0⟩ := by
  simp [KK, xK, yK, show 2 ≤ n by omega]

lemma KK_end (hn : 3 ≤ n) : KK n (2 * n - 4) = ⟨(1, 0), 1, (0, 1), 1⟩ := by
  have h1 : (2 * n - 4) % 2 = 0 := by omega
  have h2 : ¬ 2 * n - 4 + 2 ≤ n := by omega
  simp only [KK, xK, yK, h1, h2, if_true, if_false, St.mk.injEq, Prod.mk.injEq, true_and,
    and_true]
  omega

/-- The last phase of two rows: from the state after (E5) to the tower in the north-west corner,
occupying the row `0`. -/
lemma tour_KK (hn : 3 ≤ n) :
    Tour 2 n ⟨(1, 0), 1, (0, 1), 0⟩ ⟨(0, 0), 0, (0, 0), 1⟩ (fun v => v.1 = 0 ∧ v.2 < n) := by
  have hw := tour_walk (m := 2) (n := n) (KK n) (2 * n - 4) (fun t ht => st_t6 hn (by omega))
  have hw' : Tour 2 n ⟨(1, 0), 1, (0, 1), 0⟩ ⟨(1, 0), 1, (0, 1), 1⟩
      (fun v => v.1 = 0 ∧ 1 ≤ v.2 ∧ v.2 < n) := by
    refine tour_mono (tour_cast hw (KK_zero hn) (KK_end hn)) (fun v hv => ⟨v.2 - 1, by omega, ?_⟩)
    right
    obtain ⟨a, b⟩ := v
    simp only at hv ⊢
    simp only [KK, yK, show b - 1 + 2 ≤ n by omega, if_true, Prod.mk.injEq]
    omega
  refine tour_mono (tour_trans hw' (tour_step (st_t7 hn))) (fun v hv => ?_)
  obtain ⟨a, b⟩ := v
  fxcov

/-- **Lemma Last2** (`m = 2`, `n ≥ 3`): from `Dn 1 (n − 2)` the run stops in the tower on
`(0, 0)` and occupies every node. -/
theorem halts_last2 (hn : 3 ≤ n) : Halts 2 n (Dn 1 (n - 2)) (fun v => v.1 < 2 ∧ v.2 < n) := by
  have h1 := tour_epi (m := 2) (n := n) le_rfl hn
  have e5 : nextS 2 n ⟨(2 - 1, 1), 1, (2 - 1, 1), 0⟩ = ⟨(1, 0), 1, (0, 1), 0⟩ :=
    st_e5 (m := 2) (n := n) (r := 0) rfl hn
  have h3 := tour_KK hn
  refine halts_mono (halts_of_fixed (tour_trans h1 (tour_trans (tour_step e5) h3))
    (st_t8 le_rfl (by omega))) (fun v hv => ?_)
  obtain ⟨a, b⟩ := v
  simp only at hv ⊢
  omega

/-- **Lemma Last2, half turn**: from `Up 0 0` the run stops and occupies every node. -/
theorem halts_last2_psi (hn : 3 ≤ n) : Halts 2 n (Up 0 0) (fun v => v.1 < 2 ∧ v.2 < n) := by
  have hon : OnG 2 n (Dn 1 (n - 2)) := by unfold OnG Dn; simp only; omega
  have h := halts_psi hon (halts_last2 hn)
  have e : psiS 2 n (Dn 1 (n - 2)) = swap (Up 0 0) := by
    rw [psiS_eq 2 n _ hon]; simp only [Dn]; fxsteq
  rw [e] at h
  refine halts_mono (halts_swap h) (fun v hv => ⟨(1 - v.1, n - 1 - v.2), ?_, ?_⟩)
  · obtain ⟨a, b⟩ := v
    simp only at hv ⊢
    omega
  · obtain ⟨a, b⟩ := v
    simp only at hv
    rw [psi_eq 2 n _ (by simp only; omega) (by simp only; omega)]
    simp only [Prod.mk.injEq]
    omega

/-- The claim of Theorem T: from `Dn 1 x` (`1 ≤ x ≤ n − 2`) the run stops and occupies every
node; by strong induction on `j = n − 2 − x`. -/
theorem halts_two_main : ∀ j x, x + 2 + j = n → 1 ≤ x →
    Halts 2 n (Dn 1 x) (fun v => v.1 < 2 ∧ v.2 < n) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro x hj hx
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
  · have h := halts_last2 (n := n) (by omega)
    rw [show n - 2 = x by omega] at h
    exact h
  · have h2 := tour_south (m := 2) (n := n) (x := x) le_rfl hx (by omega)
    rw [show n - 3 - x = 0 by omega] at h2
    have h3 := halts_last2_psi (n := n) (by omega)
    exact halts_mono (halts_of_tour h2 h3) (fun v hv => Or.inr hv)
  · have h2 := tour_south (m := 2) (n := n) (x := x) le_rfl hx (by omega)
    have h4 := tour_north (m := 2) (n := n) (x := n - 3 - x) le_rfl (by omega) (by omega)
    rw [show n - 1 - (n - 3 - x) = x + 2 by omega] at h4
    have h5 := ih (j - 2) (by omega) (x + 2) (by omega) (by omega)
    exact halts_mono (halts_of_tour (tour_trans h2 h4) h5) (fun v hv => Or.inr hv)

/-- **Theorem T** (two rows): for `m = 2` and `n ≥ 3`, from `SStar` the run stops and every node
is occupied. -/
theorem halts_two (hn : 3 ≤ n) : Halts 2 n SStar (fun v => v.1 < 2 ∧ v.2 < n) := by
  have e1 := st_start (m := 2) (n := n) le_rfl hn
  have e2 := st_leaveN (m := 2) (n := n) (z := 1) le_rfl (by omega) (by omega)
  have h := halts_two_main (n := n) (n - 3) 1 (by omega) le_rfl
  exact halts_mono (halts_of_tour (tour_trans (tour_step e1) (tour_step e2)) h)
    (fun v hv => Or.inr hv)

/-- **Theorem C** (two columns): for `n = 2` and `m ≥ 3`, from `SStar` the run stops and every
node is occupied: (K0), then the quarter turn of Lemma Last2 for the `2 × m` grid. -/
theorem halts_cols {m : ℕ} (hm : 3 ≤ m) : Halts m 2 SStar (fun v => v.1 < m ∧ v.2 < 2) := by
  have hon : OnG 2 m (Dn 1 (m - 2)) := by unfold OnG Dn; simp only; omega
  have h := halts_swap (halts_sigma hon (halts_last2 (n := m) hm))
  have e : swap (sigS 2 m (Dn 1 (m - 2))) = ⟨(0, 1), 1, (1, 1), 0⟩ := by
    simp only [sigS, sig, Dn, swap, St.mk.injEq, Prod.mk.injEq, true_and, and_true]
    omega
  rw [e] at h
  refine halts_mono (halts_of_tour (tour_step (st_k0 hm)) h)
    (fun v hv => Or.inr ⟨(v.2, m - 1 - v.1), ?_, ?_⟩)
  · obtain ⟨a, b⟩ := v
    simp only at hv ⊢
    omega
  · obtain ⟨a, b⟩ := v
    simp only at hv
    simp only [sig, Prod.mk.injEq, and_true]
    omega

end thin

end MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed
