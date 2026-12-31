module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedSteps

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# The fixed-start table: the walls, the main cycle, Theorem W

Companion of `GridTwoColourFixedSteps.lean`.  Sections 4.3–4.5 of
`proof/grid-two-colour-fixed-start.md`:

* `tour_north` (**Lemma North**, `m ≥ 2`): from `Up 0 x` to `Dn 1 (n−1−x)` in `n` rounds,
  occupying the row `0`; `tour_south` (**Lemma South**): its half turn;
* `tour_down`, `tour_up`: the pair crossing the grid (P1, Q; P2);
* `tour_epi` (E1–E4, `m ≥ 2`): from `Dn (m−1) (n−2)` to the tower on `(m−1, 1)`, occupying the
  row `m − 1`;
* `halts_last` (**Lemma Last**), `halts_last_psi` (its half turn);
* `halts_main` (**Lemma Main**), by strong induction on `n − 2 − x`;
* `halts_wide` (**Theorem W**): for `m ≥ 3` and `n ≥ 3`, from `SStar` the run stops and every
  node is occupied.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed

open MobilityMatters.Theorems.GridPerpetualTwoColourTable (St Occ swap OnG psi psi_eq psiS psiS_eq
  onG_psi)

/-- A one-round statement read at other names of the same states. -/
lemma next_eq {m n : ℕ} {s t s' t' : St} (h : nextS m n s = t) (hs : s = s') (ht : t = t') :
    nextS m n s' = t' := by
  subst hs ht; exact h

/-- Equality of two explicit states, by `omega` on the coordinates. -/
macro "fxsteq" : tactic => `(tactic| (simp only [Dn, Up, Rt, SStar, swap, St.mk.injEq,
  Prod.mk.injEq, true_and, and_true, and_self] <;> omega))

/-- Coverage: the node is in the union, by `omega` on the coordinates. -/
macro "fxcov" : tactic => `(tactic| (simp only [Occ, Dn, Up, Rt, SStar, Prod.mk.injEq] at * <;>
  omega))

section wide

variable {m n : ℕ}

/-! ### The north wall: Lemma North -/

lemma north_cover {x c : ℕ} (h4 : x + 3 ≤ n) (hc : c < n) (hcx : c ≠ x) (hcx' : c ≠ x + 1) :
    ∃ i, 1 ≤ i ∧ i ≤ n - 2 ∧ Occ (wN n x i) (0, c) := by
  by_cases h : c < x
  · refine ⟨x - c, by omega, by omega, Or.inl ?_⟩
    unfold wN pN
    simp only [show x - c ≤ x by omega, if_true, Prod.mk.injEq, true_and]
    omega
  · refine ⟨c - x - 1, by omega, by omega, Or.inr ?_⟩
    unfold wN qN
    simp only [show x + 1 + (c - x - 1) < n by omega, if_true, Prod.mk.injEq, true_and]
    omega

/-- **Lemma North** (`m ≥ 2`): from `Up 0 x` the run reaches `Dn 1 (n − 1 − x)` and occupies
every node of the row `0`. -/
theorem tour_north {x : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    Tour m n (Up 0 x) (Dn 1 (n - 1 - x)) (fun v => v.1 = 0 ∧ v.2 < n) := by
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  have h1 : Tour m n (Up 0 (x' + 1)) (wN n (x' + 1) 1) _ :=
    tour_step ((st_splitN (m := m) (n := n) (x := x') hm (by omega)).trans
      (wN_one (by omega)).symm)
  have h2 := tour_walk' (m := m) (n := n) (wN n (x' + 1)) 1 (n - 2)
    (fun i hi1 hi2 => st_walkN hm h3 h4 hi1 (by omega)) (by omega)
  have e3 : nextS m n (wN n (x' + 1) (n - 2)) =
      ⟨(0, n - 1 - (x' + 1)), 1, (0, n - 1 - (x' + 1) + 1), 1⟩ := by
    rw [wN_end h3 h4]
    exact next_eq (st_shiftN (m := m) (n := n) (y := n - 2 - (x' + 1)) hm (by omega) (by omega))
      (by fxsteq) (by fxsteq)
  have e4 := st_leaveN (m := m) (n := n) (z := n - 1 - (x' + 1)) hm (by omega) (by omega)
  refine tour_mono (tour_trans h1 (tour_trans h2 (tour_trans (tour_step e3) (tour_step e4))))
    (fun v hv => ?_)
  obtain ⟨a, c⟩ := v
  simp only at hv
  obtain ⟨rfl, hc⟩ := hv
  by_cases hcx : c = x' + 1
  · subst hcx; exact Or.inl (Or.inl (Or.inl rfl))
  · by_cases hcx' : c = x' + 1 + 1
    · subst hcx'; exact Or.inl (Or.inl (Or.inr rfl))
    · obtain ⟨i, hi1, hi2, ho⟩ := north_cover (x := x' + 1) h4 hc hcx hcx'
      exact Or.inr (Or.inl ⟨i, hi1, hi2, ho⟩)

/-- **Lemma South** (`m ≥ 2`): the half turn of Lemma North. -/
theorem tour_south {x : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    Tour m n (Dn (m - 1) x) (Up (m - 2) (n - 3 - x)) (fun v => v.1 + 1 = m ∧ v.2 < n) := by
  have hon : OnG m n (Up 0 (n - 2 - x)) := by unfold OnG Up; simp only; omega
  have hN := tour_north (m := m) (n := n) (x := n - 2 - x) hm (by omega) (by omega)
  have hP := tour_psi hon hN
  have e1 : psiS m n (Up 0 (n - 2 - x)) = swap (Dn (m - 1) x) := by
    rw [psiS_eq m n _ hon]; simp only [Up]; fxsteq
  have e2 : psiS m n (Dn 1 (n - 1 - (n - 2 - x))) = swap (Up (m - 2) (n - 3 - x)) := by
    rw [psiS_eq m n _ (by unfold OnG Dn; simp only; omega)]; simp only [Dn]; fxsteq
  rw [e1, e2] at hP
  refine tour_mono (tour_swap_end (tour_swap_start hP)) (fun v hv => ⟨(0, n - 1 - v.2), ⟨rfl, by omega⟩, ?_⟩)
  rw [psi_eq m n _ (by simp only; omega) (by simp only; omega)]
  obtain ⟨a, b⟩ := v
  simp only at hv ⊢
  simp only [Prod.mk.injEq]
  omega

/-! ### The pair crossing the grid -/

/-- (P1) and (Q) together. -/
lemma st_down' {r x : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (h3 : 1 ≤ x) (h4 : x + 2 ≤ n) :
    nextS m n (Dn r x) = Dn (r + 1) x := by
  rcases (show x + 2 < n ∨ x + 2 = n by omega) with h | h
  · exact st_down h1 h2 h3 h
  · exact st_slide h1 h2 h3 h

/-- The pair goes south from the row `1` to the row `m − 1`. -/
lemma tour_down {x : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ x) (h4 : x + 2 ≤ n) :
    Tour m n (Dn 1 x) (Dn (m - 1) x)
      (fun v => 1 ≤ v.1 ∧ v.1 < m ∧ (v.2 = x ∨ v.2 = x + 1)) := by
  have h := tour_walk (m := m) (n := n) (fun i => Dn (1 + i) x) (m - 2)
    (fun i hi => st_down' (by omega) (by omega) h3 h4)
  rw [show 1 + (m - 2) = m - 1 by omega] at h
  refine tour_mono h (fun v hv => ⟨v.1 - 1, by omega, ?_⟩)
  obtain ⟨a, b⟩ := v
  simp only [Occ, Dn, Prod.mk.injEq] at hv ⊢
  omega

/-- The pair goes north from the row `m − 2` to the row `0`. -/
lemma tour_up {y : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ y) (h4 : y + 3 ≤ n) :
    Tour m n (Up (m - 2) y) (Up 0 y) (fun _ => False) := by
  have h := tour_walk (m := m) (n := n) (fun i => Up (m - 2 - i) y) (m - 2)
    (fun i hi => next_eq (st_up (m := m) (n := n) (r := m - 3 - i) (x := y) (by omega) h3
      (by omega)) (by fxsteq) (by fxsteq))
  rw [show m - 2 - (m - 2) = 0 by omega] at h
  exact tour_mono h (fun v hv => hv.elim)

/-! ### The south wall: the epilogue -/

/-- (E1)–(E4) (`m ≥ 2`): from `Dn (m − 1) (n − 2)` to the tower on `(m − 1, 1)`, occupying the
row `m − 1`. -/
lemma tour_epi (hm : 2 ≤ m) (hn : 3 ≤ n) :
    Tour m n (Dn (m - 1) (n - 2)) ⟨(m - 1, 1), 1, (m - 1, 1), 0⟩
      (fun v => v.1 + 1 = m ∧ v.2 < n) := by
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | hn4
  · have e1 : nextS m 3 (Dn (m - 1) (3 - 2)) = ⟨(m - 1, 0), 0, (m - 1, 2), 1⟩ :=
      next_eq (st_e1 (R := m - 1) (c := 0) (by omega) (by omega) (by omega)) rfl rfl
    have e2 := st_e2' (m := m) (R := m - 1) (by omega) (by omega)
    refine tour_mono (tour_trans (tour_step e1) (tour_step e2)) (fun v hv => ?_)
    obtain ⟨a, b⟩ := v
    fxcov
  · have e1 : nextS m n (Dn (m - 1) (n - 2)) = ⟨(m - 1, n - 3), 0, (m - 1, n - 1), 1⟩ :=
      next_eq (st_e1 (R := m - 1) (c := n - 3) (by omega) (by omega) (by omega)) (by fxsteq)
        (by fxsteq)
    have e2 : nextS m n ⟨(m - 1, n - 3), 0, (m - 1, n - 1), 1⟩ =
        ⟨(m - 1, n - 4), 0, (m - 1, n - 2), 0⟩ :=
      next_eq (st_e2 (R := m - 1) (j := n - 4) (by omega) (by omega) (by omega)) (by fxsteq)
        (by fxsteq)
    have hw := tour_walk (m := m) (n := n)
      (fun i => ⟨(m - 1, n - 4 - i), 0, (m - 1, n - 2 - i), 0⟩) (n - 4)
      (fun i hi => next_eq (st_e3 (m := m) (n := n) (R := m - 1) (j := n - 5 - i) (by omega)
        (by omega) (by omega)) (by fxsteq) (by fxsteq))
    have hw' : Tour m n ⟨(m - 1, n - 4), 0, (m - 1, n - 2), 0⟩ ⟨(m - 1, 0), 0, (m - 1, 2), 0⟩
        (fun v => v.1 + 1 = m ∧ v.2 + 4 ≤ n) := by
      refine tour_mono (tour_cast hw (by fxsteq) (by fxsteq)) (fun v hv => ⟨n - 4 - v.2, by omega, ?_⟩)
      obtain ⟨a, b⟩ := v
      fxcov
    have e4 := st_e4 (m := m) (n := n) (R := m - 1) (by omega) (by omega) hn4
    refine tour_mono (tour_trans (tour_step e1) (tour_trans (tour_step e2)
      (tour_trans hw' (tour_step e4)))) (fun v hv => ?_)
    obtain ⟨a, b⟩ := v
    fxcov

/-- (E5)–(E7) (`m ≥ 3`): from the tower on `(m − 1, 1)` to `Rt 0`, occupying the columns `0` and
`1` in the rows `0 … m − 2` and the node `(m − 1, 0)`. -/
lemma tour_west (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Tour m n ⟨(m - 1, 1), 1, (m - 1, 1), 0⟩ (Rt 0)
      (fun v => (v.1 < m ∧ v.2 = 0) ∨ (v.1 + 1 < m ∧ v.2 = 1)) := by
  have e5 : nextS m n ⟨(m - 1, 1), 1, (m - 1, 1), 0⟩ = ⟨(m - 1, 0), 1, (m - 2, 1), 0⟩ :=
    next_eq (st_e5 (m := m) (n := n) (r := m - 2) (by omega) hn) (by fxsteq) (by fxsteq)
  have e6 : nextS m n ⟨(m - 1, 0), 1, (m - 2, 1), 0⟩ = Rt (m - 2) :=
    next_eq (st_e6 (m := m) (n := n) (r := m - 2) (by omega) (by omega) hn) (by fxsteq) rfl
  have hw := tour_walk (m := m) (n := n) (fun i => Rt (m - 2 - i)) (m - 2)
    (fun i hi => next_eq (st_e7 (m := m) (n := n) (r := m - 3 - i) (by omega) hn) (by fxsteq)
      (by fxsteq))
  have hw' : Tour m n (Rt (m - 2)) (Rt 0) (fun v => v.1 + 1 < m ∧ (v.2 = 0 ∨ v.2 = 1)) := by
    refine tour_mono (tour_cast hw (by fxsteq) (by fxsteq)) (fun v hv => ⟨m - 2 - v.1, by omega, ?_⟩)
    obtain ⟨a, b⟩ := v
    fxcov
  refine tour_mono (tour_trans (tour_step e5) (tour_trans (tour_step e6) hw')) (fun v hv => ?_)
  obtain ⟨a, b⟩ := v
  fxcov

/-- What Lemma Last occupies. -/
def VLast (m n : ℕ) (v : ℕ × ℕ) : Prop :=
  v.1 < m ∧ v.2 < n ∧
    ((1 ≤ v.1 ∧ (v.2 + 2 = n ∨ v.2 + 1 = n)) ∨ v.1 + 1 = m ∨ v.2 = 0 ∨ (v.2 = 1 ∧ v.1 + 1 < m))

/-- **Lemma Last** (`m ≥ 3`, `n ≥ 3`): from `Dn 1 (n − 2)` the run stops in `Rt 0`. -/
theorem halts_last (hm : 3 ≤ m) (hn : 3 ≤ n) : Halts m n (Dn 1 (n - 2)) (VLast m n) := by
  have h1 := tour_down (m := m) (n := n) (x := n - 2) (by omega) (by omega) (by omega)
  have h2 := tour_epi (m := m) (n := n) (by omega) hn
  have h3 := tour_west (m := m) (n := n) hm hn
  refine halts_mono (halts_of_fixed (tour_trans h1 (tour_trans h2 h3)) (st_e8 (by omega) hn))
    (fun v hv => ?_)
  obtain ⟨a, b⟩ := v
  unfold VLast at hv
  simp only at hv ⊢
  omega

/-- What the half turn of Lemma Last occupies. -/
def VLastPsi (m n : ℕ) (v : ℕ × ℕ) : Prop :=
  v.1 < m ∧ v.2 < n ∧
    ((v.1 + 2 ≤ m ∧ (v.2 = 1 ∨ v.2 = 0)) ∨ v.1 = 0 ∨ v.2 + 1 = n ∨ (v.2 + 2 = n ∧ 1 ≤ v.1))

/-- **Lemma Last, half turn**: from `Up (m − 2) 0` the run stops. -/
theorem halts_last_psi (hm : 3 ≤ m) (hn : 3 ≤ n) : Halts m n (Up (m - 2) 0) (VLastPsi m n) := by
  have hon : OnG m n (Dn 1 (n - 2)) := by unfold OnG Dn; simp only; omega
  have h := halts_psi hon (halts_last hm hn)
  have e : psiS m n (Dn 1 (n - 2)) = swap (Up (m - 2) 0) := by
    rw [psiS_eq m n _ hon]; simp only [Dn]; fxsteq
  rw [e] at h
  refine halts_mono (halts_swap h) (fun v hv => ⟨(m - 1 - v.1, n - 1 - v.2), ?_, ?_⟩)
  · obtain ⟨a, b⟩ := v
    unfold VLast; unfold VLastPsi at hv
    simp only at hv ⊢
    omega
  · obtain ⟨a, b⟩ := v
    unfold VLastPsi at hv
    simp only at hv
    rw [psi_eq m n _ (by simp only; omega) (by simp only; omega)]
    simp only [Prod.mk.injEq]
    omega

/-! ### Lemma Main and Theorem W -/

/-- What Lemma Main occupies from `Dn 1 x`. -/
def VMain (m n x : ℕ) (v : ℕ × ℕ) : Prop :=
  v.1 < m ∧ v.2 < n ∧
    ((1 ≤ v.1 ∧ x ≤ v.2) ∨ v.1 + 1 = m ∨ v.2 = 0 ∨ (x + 3 ≤ n ∧ v.1 = 0))

/-- **Lemma Main** (`m ≥ 3`): from `Dn 1 x`, `1 ≤ x ≤ n − 2`, the run stops; by strong
induction on `j = n − 2 − x`. -/
theorem halts_main (hm : 3 ≤ m) : ∀ j x, x + 2 + j = n → 1 ≤ x → Halts m n (Dn 1 x) (VMain m n x) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro x hj hx
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
  · have h := halts_last (m := m) (n := n) hm (by omega)
    rw [show n - 2 = x by omega] at h
    refine halts_mono h (fun v hv => ?_)
    obtain ⟨a, b⟩ := v
    unfold VLast; unfold VMain at hv
    simp only at hv ⊢
    omega
  · have h1 := tour_down (m := m) (n := n) (x := x) (by omega) hx (by omega)
    have h2 := tour_south (m := m) (n := n) (x := x) (by omega) hx (by omega)
    rw [show n - 3 - x = 0 by omega] at h2
    have h3 := halts_last_psi (m := m) (n := n) hm (by omega)
    refine halts_mono (halts_of_tour (tour_trans h1 h2) h3) (fun v hv => ?_)
    obtain ⟨a, b⟩ := v
    unfold VLastPsi; unfold VMain at hv
    simp only at hv ⊢
    omega
  · have h1 := tour_down (m := m) (n := n) (x := x) (by omega) hx (by omega)
    have h2 := tour_south (m := m) (n := n) (x := x) (by omega) hx (by omega)
    have h3 := tour_up (m := m) (n := n) (y := n - 3 - x) (by omega) (by omega) (by omega)
    have h4 := tour_north (m := m) (n := n) (x := n - 3 - x) (by omega) (by omega) (by omega)
    rw [show n - 1 - (n - 3 - x) = x + 2 by omega] at h4
    have h5 := ih (j - 2) (by omega) (x + 2) (by omega) (by omega)
    refine halts_mono (halts_of_tour (tour_trans h1 (tour_trans h2 (tour_trans h3 h4))) h5)
      (fun v hv => ?_)
    obtain ⟨a, b⟩ := v
    unfold VMain at hv h5 ⊢
    simp only at hv ⊢
    omega

/-- **Theorem W**: for `m ≥ 3` and `n ≥ 3`, from `SStar` the run stops and every node is
occupied. -/
theorem halts_wide (hm : 3 ≤ m) (hn : 3 ≤ n) : Halts m n SStar (fun v => v.1 < m ∧ v.2 < n) := by
  have e1 := st_start (m := m) (n := n) (by omega) hn
  have e2 := st_leaveN (m := m) (n := n) (z := 1) (by omega) (by omega) (by omega)
  have h := halts_main (m := m) (n := n) hm (n - 3) 1 (by omega) le_rfl
  refine halts_mono (halts_of_tour (tour_trans (tour_step e1) (tour_step e2)) h) (fun v hv => ?_)
  obtain ⟨a, b⟩ := v
  unfold VMain
  simp only [Occ, Dn, SStar, Prod.mk.injEq] at hv ⊢
  omega

end wide

end MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed
