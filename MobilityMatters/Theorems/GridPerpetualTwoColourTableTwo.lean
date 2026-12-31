module

public import MobilityMatters.Theorems.GridPerpetualTwoColourTableWalk

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# The two-colour table on the grids with two rows

Linkage (audit task 327): class (b), a supporting file used by
`GridPerpetualTwoColourTableSolves.lean` (`twoColAlgo_solves`, the two-row case, through
`tour_closed2`), which serves the bridge `Survey/ExplorationLuminous/GeneratedGridPerpetualRefute.lean`
(`twoColAlgo_admitted`) that refutes
`obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` (record
`exploration-luminous/grid-fsync-perpetual-chirality/lower_bound/Bramas2023Chirality#eb751469b5cdc6163909a578db8e668cf8bc4af274725d0703ad183c37dad7e5`).

Companion of `GridPerpetualTwoColourTableWalk.lean`.  On the `2 × n` grid (`n ≥ 3`), from
`E2 0` (colour `1` on `(1, 1)`, colour `0` on `(0, 2)`), each robot walks to and fro on its own
row, one column apart from the other, so that they never see each other; the run is periodic
with period `2 (n - 1)` and occupies every node (`tour_closed2`).
-/

namespace MobilityMatters.Theorems.GridPerpetualTwoColourTable

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGridVariants (moveG)
open MobilityMatters.Theorems.GridPerpetualVOne32 (nb0 nb1 nb2 nb3 nbr_cases ex ex0 ex1 ex2 ex3)

section two

variable {m n : ℕ}

/-- The walk of a robot alone on the north row: colour `0` walks east, colour `1` west; in a
corner it turns back and changes its colour. -/
def Ln (n : ℕ) (x : ℕ × Fin 2) : ℕ × Fin 2 :=
  if x.2 = 0 then (if x.1 + 1 = n then (x.1 - 1, 1) else (x.1 + 1, 0))
  else (if x.1 = 0 then (1, 0) else (x.1 - 1, 1))

def LnOk (n : ℕ) (x : ℕ × Fin 2) : Prop := x.1 < n ∧ (x.2 = 0 → 1 ≤ x.1) ∧ (x.2 = 1 → x.1 + 1 < n)

/-- **A robot alone on the north row** (row `0`, column `y`, colour `c`, `LnOk n (y, c)`) moves by
`Ln n`: `mvR` gives position `(0, (Ln n (y, c)).1)` and colour `(Ln n (y, c)).2`.  The other robot
(on `z`, colour `cz`, in either robot slot of `s`) is not a neighbour (`hfar`).  Needs `2 ≤ m`,
`3 ≤ n`.  Used by `st_two`. -/
lemma lone_N {y : ℕ} {s : St} {c : Fin 2} {z : ℕ × ℕ} {cz : Fin 2} (hm : 2 ≤ m)
    (hn : 3 ≤ n) (hv : LnOk n (y, c))
    (hs : (s.p = (0, y) ∧ s.q = z ∧ s.b = cz) ∨ (s.q = (0, y) ∧ s.p = z ∧ s.a = cz))
    (hz : (0, y) ≠ z) (hfar : ∀ d, nbrPos m n (0, y) d ≠ some z) :
    mvR m n s (0, y) c = ⟨(0, (Ln n (y, c)).1), (Ln n (y, c)).2⟩ := by
  obtain ⟨hy, h0, h1⟩ := hv
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · simp only at h0 h1 ⊢
    have hy1 : 1 ≤ y := by simpa using h0
    by_cases hyn : y + 1 = n
    · have hL : Ln n (y, 0) = (y - 1, 1) := by simp [Ln, hyn]
      rw [hL]
      exact Eq.trans (mvR_far hs hz hfar exs (by trule))
        (moveG_step (nb3 (by omega) (by omega) (by omega)) _)
    · have hL : Ln n (y, 0) = (y + 1, 0) := by simp [Ln, hyn]
      rw [hL]
      exact Eq.trans (mvR_far hs hz hfar exs (by trule)) (moveG_step (nb1 (by omega) (by omega)) _)
  · simp only at h0 h1 ⊢
    have hy' : y + 1 < n := by simpa using h1
    by_cases hy0 : y = 0
    · subst hy0
      have hL : Ln n (0, 1) = (1, 0) := by simp [Ln]
      rw [hL]
      exact Eq.trans (mvR_far hs hz hfar exs (by trule)) (moveG_step (nb1 (by omega) (by omega)) _)
    · obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have hL : Ln n (y' + 1, 1) = (y', 1) := by simp [Ln]
      rw [hL]
      exact Eq.trans (mvR_far hs hz hfar exs (by trule))
        (moveG_step (nb3 (by omega) (by omega) (by omega)) _)

/-- **Two robots alone on the two rows** of the `2 × n` grid, in different columns. -/
lemma st_two {a b : ℕ} {ca cb : Fin 2} (hn : 3 ≤ n) (ha : LsOk n (a, ca)) (hb : LnOk n (b, cb))
    (hab : a ≠ b) :
    nextS 2 n ⟨(1, a), ca, (0, b), cb⟩ =
      ⟨(1, (Ls n (a, ca)).1), (Ls n (a, ca)).2, (0, (Ln n (b, cb)).1), (Ln n (b, cb)).2⟩ :=
  nextS_mk (lone_S (r := 0) rfl hn ha (Or.inl ⟨rfl, rfl, rfl⟩) (by simp)
      (far_of (by simp; omega)))
    (lone_N le_rfl hn hb (Or.inr ⟨rfl, rfl, rfl⟩) (by simp) (far_of (by simp; omega)))

/-- Eastwards: colour `1` on `(1, 1 + t)`, colour `0` on `(0, 2 + t)`. -/
def E2 (t : ℕ) : St := ⟨(1, 1 + t), 1, (0, 2 + t), 0⟩

/-- Westwards: colour `0` on `(1, n - 1 - t)`, colour `1` on `(0, n - 2 - t)`. -/
def W2 (n t : ℕ) : St := ⟨(1, n - 1 - t), 0, (0, n - 2 - t), 1⟩

/-- **The eastward leg** of the `2 × n` grid (`3 ≤ n`): from `E2 0` the run reaches `E2 (n - 3)`,
occupying every node occupied by some `E2 i`, `i ≤ n - 3`.  Built with `tour_walk` and `st_two`;
used in `tour_closed2`. -/
lemma tour_E2 (hn : 3 ≤ n) :
    Tour 2 n (E2 0) (E2 (n - 3)) (fun v => ∃ i ≤ n - 3, Occ (E2 i) v) :=
  tour_walk E2 (n - 3) (fun i hi => by
    unfold E2
    rw [st_two hn (by unfold LsOk; simp; omega) (by unfold LnOk; simp; omega) (by omega)]
    have h1 : Ls n (1 + i, 1) = (1 + (i + 1), 1) := by
      simp [Ls, show ¬ 1 + i + 1 = n by omega]; omega
    have h2 : Ln n (2 + i, 0) = (2 + (i + 1), 0) := by
      simp [Ln, show ¬ 2 + i + 1 = n by omega]; omega
    rw [h1, h2])

/-- **The westward leg** of the `2 × n` grid (`3 ≤ n`): from `W2 n 1` the run reaches
`W2 n (n - 2)`, occupying every node occupied by some `W2 n (1 + i)`, `i ≤ n - 3`.  Built with
`tour_walk` and `st_two`; used in `tour_closed2`. -/
lemma tour_W2 (hn : 3 ≤ n) :
    Tour 2 n (W2 n 1) (W2 n (n - 2)) (fun v => ∃ i ≤ n - 3, Occ (W2 n (1 + i)) v) := by
  have := tour_walk (m := 2) (n := n) (fun i => W2 n (1 + i)) (n - 3) (fun i hi => by
    unfold W2
    rw [st_two hn (by unfold LsOk; simp; omega) (by unfold LnOk; simp; omega) (by omega)]
    have h1 : Ls n (n - 1 - (1 + i), 0) = (n - 1 - (1 + (i + 1)), 0) := by
      simp [Ls, show ¬ n - 1 - (1 + i) = 0 by omega]; omega
    have h2 : Ln n (n - 2 - (1 + i), 1) = (n - 2 - (1 + (i + 1)), 1) := by
      simp [Ln, show ¬ n - 2 - (1 + i) = 0 by omega]; omega
    rw [h1, h2])
  simp only [add_zero] at this
  rwa [show 1 + (n - 3) = n - 2 by omega] at this

/-- **`st_two` with the walks given as values**: under the hypotheses of `st_two`, if
`Ls n (a, ca) = (a', ca')` and `Ln n (b, cb) = (b', cb')`, then `nextS 2 n` sends
`⟨(1, a), ca, (0, b), cb⟩` to `⟨(1, a'), ca', (0, b'), cb'⟩`.  Used for the corner steps in
`tour_closed2`. -/
lemma st_two_ok {a b : ℕ} {ca cb : Fin 2} (hn : 3 ≤ n) (ha : LsOk n (a, ca)) (hb : LnOk n (b, cb))
    (hab : a ≠ b) {a' b' : ℕ} {ca' cb' : Fin 2} (h1 : Ls n (a, ca) = (a', ca'))
    (h2 : Ln n (b, cb) = (b', cb')) :
    nextS 2 n ⟨(1, a), ca, (0, b), cb⟩ = ⟨(1, a'), ca', (0, b'), cb'⟩ := by
  rw [st_two hn ha hb hab, h1, h2]

/-- **The closed tour of the `2 × n` grid** (`n ≥ 3`), from `E2 0`. -/
theorem tour_closed2 (hn : 3 ≤ n) : Tour 2 n (E2 0) (E2 0) (fun v => v.1 < 2 ∧ v.2 < n) := by
  have h1 := tour_E2 hn
  have h2 := tour_step (m := 2) (n := n) (st_two_ok (a := 1 + (n - 3)) (b := 2 + (n - 3)) (ca := 1)
    (cb := 0) hn (by unfold LsOk; simp; omega) (by unfold LnOk; simp; omega) (by omega)
    (show Ls n (1 + (n - 3), 1) = (n - 1, 1) by simp [Ls, show ¬ 1 + (n - 3) + 1 = n by omega]; omega)
    (show Ln n (2 + (n - 3), 0) = (n - 2, 1) by simp [Ln, show 2 + (n - 3) + 1 = n by omega]; omega))
  have h3 := tour_step (m := 2) (n := n) (st_two_ok (a := n - 1) (b := n - 2) (ca := 1) (cb := 1)
    hn (by unfold LsOk; simp; omega) (by unfold LnOk; simp; omega) (by omega)
    (show Ls n (n - 1, 1) = (n - 1 - 1, 0) by simp [Ls, show n - 1 + 1 = n by omega])
    (show Ln n (n - 2, 1) = (n - 2 - 1, 1) by simp [Ln, show ¬ n - 2 = 0 by omega]))
  have h4 := tour_W2 hn
  have h5 := tour_step (m := 2) (n := n) (st_two_ok (a := n - 1 - (n - 2)) (b := n - 2 - (n - 2))
    (ca := 0) (cb := 1) hn (by unfold LsOk; simp; omega) (by unfold LnOk; simp; omega) (by omega)
    (show Ls n (n - 1 - (n - 2), 0) = (0, 0) by simp [Ls, show ¬ n - 1 - (n - 2) = 0 by omega]; omega)
    (show Ln n (n - 2 - (n - 2), 1) = (1, 0) by simp [Ln]))
  have h6 := tour_step (m := 2) (n := n) (st_two_ok (a := 0) (b := 1) (ca := 0) (cb := 0)
    hn (by unfold LsOk; simp; omega) (by unfold LnOk; simp; omega) (by omega)
    (show Ls n (0, 0) = (1, 1) by simp [Ls])
    (show Ln n (1, 0) = (2, 0) by simp [Ln, show ¬ 1 + 1 = n by omega]))
  have e1 : E2 (n - 3) = ⟨(1, 1 + (n - 3)), 1, (0, 2 + (n - 3)), 0⟩ := rfl
  have e2 : (⟨(1, n - 1 - 1), 0, (0, n - 2 - 1), 1⟩ : St) = W2 n 1 := rfl
  rw [e1] at h1
  rw [e2] at h3
  have e3 : W2 n (n - 2) = ⟨(1, n - 1 - (n - 2)), 0, (0, n - 2 - (n - 2)), 1⟩ := rfl
  rw [e3] at h4
  have e4 : (⟨(1, 1), 1, (0, 2), 0⟩ : St) = E2 0 := rfl
  rw [e4] at h6
  refine tour_mono (tour_trans h1 (tour_trans h2 (tour_trans h3 (tour_trans h4 (tour_trans h5
    h6))))) (fun v hv => ?_)
  obtain ⟨x, y⟩ := v
  obtain ⟨hx, hy⟩ := hv
  simp only at hx hy
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
  · -- the north row
    by_cases hy2 : 2 ≤ y
    · left; exact ⟨y - 2, by omega, Or.inr (by unfold E2; simp; omega)⟩
    · rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
      · right; right; right; right; left; left; unfold Occ; right
        simp only [Prod.mk.injEq, true_and]; omega
      · right; right; right; right; left; right; unfold Occ; right; rfl
  · by_cases hy1 : 1 ≤ y ∧ y + 2 ≤ n
    · left; exact ⟨y - 1, by omega, Or.inl (by unfold E2; simp; omega)⟩
    · rcases (show y = 0 ∨ y + 1 = n by omega) with rfl | h
      · right; right; right; right; left; right; unfold Occ; left; rfl
      · right; left; right; unfold Occ; left; simp only [Prod.mk.injEq, true_and]; omega

end two

end MobilityMatters.Theorems.GridPerpetualTwoColourTable
