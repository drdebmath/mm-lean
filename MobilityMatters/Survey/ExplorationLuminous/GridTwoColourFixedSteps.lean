module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# The fixed-start table: the one-round statements of Section 4 of the report

Companion of `GridTwoColourFixed.lean`.  Rows grow southwards; directions `0` north, `1` east,
`2` south, `3` west.  Every statement is one round of the table, robot by robot: the walls
around each robot are decided by `omega`, the entry of the table by `decide`.

Named states (as in the report): `Dn r x = ⟨(r,x), 0; (r,x+1), 1⟩` (the pair going south),
`Up r x = ⟨(r,x), 1; (r,x+1), 0⟩` (the pair going north), `Rt r = ⟨(r,0), 0; (r,1), 0⟩`.

The statements are written with successor forms (`r + 1`, `x + 1`) where the report writes
`r − 1`, `x − 1`; the conditions on `m`, `n` are those of the report.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig)
open MobilityMatters.Theorems.GridPerpetualVOne32 (nb0 nb1 nb2 nb3 nbr_cases ex ex0 ex1 ex2 ex3)
open MobilityMatters.Theorems.GridPerpetualTwoColourTable (St Occ e4 gW ex_e4' far_of moveG_step
  moveG_stay)

/-- Robot `0` sees robot `1` on its neighbour in the direction `d`, then moves. -/
macro "xadj" d:term:max nb:term:max mvnb:term:max : term =>
  `(Eq.trans (mvR_adj (d0 := $d) (Or.inl ⟨rfl, rfl, rfl⟩) $nb exs (by trule)) (moveG_step $mvnb _))

/-- Robot `1` sees robot `0` on its neighbour in the direction `d`, then moves. -/
macro "yadj" d:term:max nb:term:max mvnb:term:max : term =>
  `(Eq.trans (mvR_adj (d0 := $d) (Or.inr ⟨rfl, rfl, rfl⟩) $nb exs (by trule)) (moveG_step $mvnb _))

/-- Robot `0` sees robot `1` on its neighbour in the direction `d`, and stays. -/
macro "xadjs" d:term:max nb:term:max : term =>
  `(Eq.trans (mvR_adj (d0 := $d) (Or.inl ⟨rfl, rfl, rfl⟩) $nb exs (by trule)) (moveG_stay _ _))

/-- Robot `1` sees robot `0` on its neighbour in the direction `d`, and stays. -/
macro "yadjs" d:term:max nb:term:max : term =>
  `(Eq.trans (mvR_adj (d0 := $d) (Or.inr ⟨rfl, rfl, rfl⟩) $nb exs (by trule)) (moveG_stay _ _))

/-- Robot `0` does not see robot `1`, then moves. -/
macro "xfar" mvnb:term:max : term =>
  `(Eq.trans (mvR_far (Or.inl ⟨rfl, rfl, rfl⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega) farr exs
    (by trule)) (moveG_step $mvnb _))

/-- Robot `1` does not see robot `0`, then moves. -/
macro "yfar" mvnb:term:max : term =>
  `(Eq.trans (mvR_far (Or.inr ⟨rfl, rfl, rfl⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega) farr exs
    (by trule)) (moveG_step $mvnb _))

/-- Robot `0` does not see robot `1`, and stays. -/
macro "xfars" : term =>
  `(Eq.trans (mvR_far (Or.inl ⟨rfl, rfl, rfl⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega) farr exs
    (by trule)) (moveG_stay _ _))

/-- Robot `1` does not see robot `0`, and stays. -/
macro "yfars" : term =>
  `(Eq.trans (mvR_far (Or.inr ⟨rfl, rfl, rfl⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega) farr exs
    (by trule)) (moveG_stay _ _))

/-- Robot `0` is in a tower, then moves. -/
macro "xtow" mvnb:term:max : term =>
  `(Eq.trans (mvR_tow ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩ exs (by trule)) (moveG_step $mvnb _))

/-- Robot `1` is in a tower, then moves. -/
macro "ytow" mvnb:term:max : term =>
  `(Eq.trans (mvR_tow ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩ exs (by trule)) (moveG_step $mvnb _))

/-- Robot `0` is in a tower, and stays. -/
macro "xtows" : term =>
  `(Eq.trans (mvR_tow ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩ exs (by trule)) (moveG_stay _ _))

/-- Robot `1` is in a tower, and stays. -/
macro "ytows" : term =>
  `(Eq.trans (mvR_tow ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩ exs (by trule)) (moveG_stay _ _))

def Dn (r x : ℕ) : St := ⟨(r, x), 0, (r, x + 1), 1⟩
def Up (r x : ℕ) : St := ⟨(r, x), 1, (r, x + 1), 0⟩
def Rt (r : ℕ) : St := ⟨(r, 0), 0, (r, 1), 0⟩

section steps

variable {m n : ℕ}

/-! ### The start -/

/-- **(S1)** -/
lemma st_start (hm : 2 ≤ m) (hn : 3 ≤ n) : nextS m n SStar = ⟨(0, 1), 1, (0, 2), 1⟩ :=
  nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb1 (by omega) (by omega)))
    (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb1 (by omega) (by omega)))

/-- **(K0)**, two columns. -/
lemma st_k0 (hm : 3 ≤ m) : nextS m 2 SStar = ⟨(0, 1), 1, (1, 1), 0⟩ :=
  nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb1 (by omega) (by omega)))
    (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

/-! ### The pair in the open -/

/-- **(P1)** -/
lemma st_down {r x : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    nextS m n (Dn r x) = Dn (r + 1) x :=
  nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb2 (by omega) (by omega)))
    (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

/-- **(P2)** -/
lemma st_up {r x : ℕ} (h2 : r + 2 < m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    nextS m n (Up (r + 1) x) = Up r x :=
  nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))
    (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))

/-! ### The north wall -/

/-- **(N1)** the split. -/
lemma st_splitN {x : ℕ} (hm : 2 ≤ m) (h4 : x + 4 ≤ n) :
    nextS m n (Up 0 (x + 1)) = ⟨(0, x), 1, (0, x + 3), 0⟩ :=
  nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb3 (by omega) (by omega) (by omega)))
    (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb1 (by omega) (by omega)))

/-- **(N3)** the shift. -/
lemma st_shiftN {y : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ y) (h4 : y + 3 ≤ n) :
    nextS m n ⟨(0, y), 0, (0, y + 1), 1⟩ = ⟨(0, y + 1), 1, (0, y + 2), 1⟩ :=
  nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb1 (by omega) (by omega)))
    (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb1 (by omega) (by omega)))

/-- **(N4)** the leave. -/
lemma st_leaveN {z : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ z) (h4 : z + 2 ≤ n) :
    nextS m n ⟨(0, z), 1, (0, z + 1), 1⟩ = Dn 1 z := by
  rcases (show z + 2 < n ∨ z + 2 = n by omega) with h | h
  · exact nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb2 (by omega) (by omega)))
      (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))
  · exact nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb2 (by omega) (by omega)))
      (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

/-! ### A robot alone on the north row, and the two walkers (N2) -/

/-- The walk of a robot alone on the row `0`: colour `1` walks west, colour `0` east; in a corner
it turns back and changes its colour. -/
def Ln (n : ℕ) (x : ℕ × Fin 2) : ℕ × Fin 2 :=
  if x.2 = 1 then (if x.1 = 0 then (1, 0) else (x.1 - 1, 1))
  else (if x.1 + 1 = n then (x.1 - 1, 1) else (x.1 + 1, 0))

/-- The states of the walk that occur: colour `0` never in the north-west corner, colour `1`
never in the north-east corner. -/
def LnOk (n : ℕ) (x : ℕ × Fin 2) : Prop := x.1 < n ∧ (x.2 = 0 → 1 ≤ x.1) ∧ (x.2 = 1 → x.1 + 1 < n)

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

/-- **Two robots alone on the north row** walk independently. -/
lemma st_lone2N {y z : ℕ} {a b : Fin 2} (hm : 2 ≤ m) (hn : 3 ≤ n) (hy : LnOk n (y, a))
    (hz : LnOk n (z, b)) (hyz : y + 2 ≤ z ∨ z + 2 ≤ y) :
    nextS m n ⟨(0, y), a, (0, z), b⟩ =
      ⟨(0, (Ln n (y, a)).1), (Ln n (y, a)).2, (0, (Ln n (z, b)).1), (Ln n (z, b)).2⟩ :=
  nextS_mk (lone_N hm hn hy (Or.inl ⟨rfl, rfl, rfl⟩) (by simp; omega) (far_of (by simp; omega)))
    (lone_N hm hn hz (Or.inr ⟨rfl, rfl, rfl⟩) (by simp; omega) (far_of (by simp; omega)))

/-- The west walker after `k` rounds of the walk, from the split of `Up 0 x`. -/
def pN (x k : ℕ) : ℕ × Fin 2 := if k ≤ x then (x - k, 1) else (k - x, 0)

/-- The east walker after `k` rounds of the walk, from the split of `Up 0 x`. -/
def qN (n x k : ℕ) : ℕ × Fin 2 := if x + 1 + k < n then (x + 1 + k, 0) else (2 * n - 3 - x - k, 1)

/-- The walkers' state. -/
def wN (n x k : ℕ) : St := ⟨(0, (pN x k).1), (pN x k).2, (0, (qN n x k).1), (qN n x k).2⟩

lemma pN_ok {n x k : ℕ} (hx : x + 3 ≤ n) (hk : k + 2 ≤ n) : LnOk n (pN x k) := by
  unfold pN LnOk
  by_cases h : k ≤ x
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

lemma qN_ok {n x k : ℕ} (hx : x + 3 ≤ n) (hk : k + 3 ≤ n) : LnOk n (qN n x k) := by
  unfold qN LnOk
  by_cases h : x + 1 + k < n
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

lemma pN_next {n x k : ℕ} (hx : x + 3 ≤ n) (hk : k + 3 ≤ n) : Ln n (pN x k) = pN x (k + 1) := by
  unfold pN Ln
  rcases lt_trichotomy k x with h | h | h
  · rw [if_pos (le_of_lt h), if_pos (show k + 1 ≤ x by omega)]
    simp only [ite_true]
    rw [if_neg (show x - k ≠ 0 by omega)]
    simp only [Prod.mk.injEq, and_true]; omega
  · subst h
    rw [if_pos le_rfl, if_neg (show ¬ k + 1 ≤ k by omega)]
    simp
  · rw [if_neg (show ¬ k ≤ x by omega), if_neg (show ¬ k + 1 ≤ x by omega)]
    simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ite_false, zero_ne_one]
    rw [if_neg (show ¬ k - x + 1 = n by omega)]
    simp only [Prod.mk.injEq, and_true]; omega

lemma qN_next {n x k : ℕ} (hx1 : 1 ≤ x) (hx : x + 3 ≤ n) (hk : k + 3 ≤ n) :
    Ln n (qN n x k) = qN n x (k + 1) := by
  unfold qN Ln
  by_cases h1 : x + 1 + k < n
  · rw [if_pos h1]
    simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ite_false, zero_ne_one]
    by_cases h2 : x + 1 + k + 1 = n
    · rw [if_pos h2, if_neg (show ¬ x + 1 + (k + 1) < n by omega)]
      simp only [Prod.mk.injEq, and_true]; omega
    · rw [if_neg h2, if_pos (show x + 1 + (k + 1) < n by omega)]
      simp only [Prod.mk.injEq, and_true]; omega
  · rw [if_neg h1, if_neg (show ¬ x + 1 + (k + 1) < n by omega)]
    simp only [ite_true]
    rw [if_neg (show 2 * n - 3 - x - k ≠ 0 by omega)]
    simp only [Prod.mk.injEq, and_true]; omega

lemma pN_qN_far {n x k : ℕ} (hx1 : 1 ≤ x) (hx : x + 3 ≤ n) (hk1 : 1 ≤ k) (hk : k + 3 ≤ n) :
    (pN x k).1 + 2 ≤ (qN n x k).1 := by
  unfold pN qN
  by_cases h1 : k ≤ x <;> by_cases h2 : x + 1 + k < n <;> simp only [h1, h2, if_true, if_false] <;>
    omega

/-- **(N2)** the walk. -/
lemma st_walkN {x k : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) (hk1 : 1 ≤ k)
    (hk : k + 3 ≤ n) : nextS m n (wN n x k) = wN n x (k + 1) := by
  have e := st_lone2N (m := m) (y := (pN x k).1) (a := (pN x k).2) (z := (qN n x k).1)
    (b := (qN n x k).2) hm (by omega) (pN_ok h4 (by omega)) (qN_ok h4 hk)
    (Or.inl (pN_qN_far h3 h4 hk1 hk))
  rw [pN_next h4 hk, qN_next h3 h4 hk] at e
  exact e

lemma wN_one {x : ℕ} (h4 : x + 4 ≤ n) : wN n (x + 1) 1 = ⟨(0, x), 1, (0, x + 3), 0⟩ := by
  simp only [wN, pN, qN, show 1 ≤ x + 1 by omega, show x + 1 + 1 + 1 < n by omega, if_true,
    St.mk.injEq, Prod.mk.injEq, true_and, and_true]
  omega

lemma wN_end {x : ℕ} (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    wN n x (n - 2) = ⟨(0, n - 2 - x), 0, (0, n - 1 - x), 1⟩ := by
  unfold wN pN qN
  have h1 : ¬ n - 2 ≤ x := by omega
  have h2 : ¬ x + 1 + (n - 2) < n := by omega
  simp only [h1, h2, if_false, St.mk.injEq, Prod.mk.injEq, true_and, and_true]
  omega

/-! ### The last wall: the slide and the epilogue -/

/-- **(Q)** the slide along the east wall. -/
lemma st_slide {r c : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (hc : 1 ≤ c) (hn : c + 2 = n) :
    nextS m n (Dn r c) = Dn (r + 1) c :=
  nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb2 (by omega) (by omega)))
    (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

/-- **(E1)** -/
lemma st_e1 {R c : ℕ} (hR : R + 1 = m) (h1 : 1 ≤ R) (hc : c + 3 = n) :
    nextS m n (Dn R (c + 1)) = ⟨(R, c), 0, (R, c + 2), 1⟩ :=
  nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb3 (by omega) (by omega) (by omega)))
    (yadjs 3 (nb3 (by omega) (by omega) (by omega)))

/-- **(E2)**, `n ≥ 4`. -/
lemma st_e2 {R j : ℕ} (hR : R + 1 = m) (h1 : 1 ≤ R) (hj : j + 4 = n) :
    nextS m n ⟨(R, j + 1), 0, (R, j + 3), 1⟩ = ⟨(R, j), 0, (R, j + 2), 0⟩ :=
  nextS_mk (xfar (nb3 (by omega) (by omega) (by omega)))
    (yfar (nb3 (by omega) (by omega) (by omega)))

/-- **(E2)**, `n = 3`. -/
lemma st_e2' {R : ℕ} (hR : R + 1 = m) (h1 : 1 ≤ R) :
    nextS m 3 ⟨(R, 0), 0, (R, 2), 1⟩ = ⟨(R, 1), 1, (R, 1), 0⟩ :=
  nextS_mk (xfar (nb1 (by omega) (by omega)))
    (yfar (nb3 (by omega) (by omega) (by omega)))

/-- **(E3)** -/
lemma st_e3 {R j : ℕ} (hR : R + 1 = m) (h1 : 1 ≤ R) (hj : j + 5 ≤ n) :
    nextS m n ⟨(R, j + 1), 0, (R, j + 3), 0⟩ = ⟨(R, j), 0, (R, j + 2), 0⟩ :=
  nextS_mk (xfar (nb3 (by omega) (by omega) (by omega)))
    (yfar (nb3 (by omega) (by omega) (by omega)))

/-- **(E4)** -/
lemma st_e4 {R : ℕ} (hR : R + 1 = m) (h1 : 1 ≤ R) (hn : 4 ≤ n) :
    nextS m n ⟨(R, 0), 0, (R, 2), 0⟩ = ⟨(R, 1), 1, (R, 1), 0⟩ :=
  nextS_mk (xfar (nb1 (by omega) (by omega)))
    (yfar (nb3 (by omega) (by omega) (by omega)))

/-- **(E5)** the tower on the south wall. -/
lemma st_e5 {r : ℕ} (hR : r + 2 = m) (hn : 3 ≤ n) :
    nextS m n ⟨(r + 1, 1), 1, (r + 1, 1), 0⟩ = ⟨(r + 1, 0), 1, (r, 1), 0⟩ :=
  nextS_mk (xtow (nb3 (by omega) (by omega) (by omega)))
    (ytow (nb0 (by omega) (by omega) (by omega)))

/-- **(E6)** -/
lemma st_e6 {r : ℕ} (hR : r + 2 = m) (h1 : 1 ≤ r) (hn : 3 ≤ n) :
    nextS m n ⟨(r + 1, 0), 1, (r, 1), 0⟩ = Rt r :=
  nextS_mk (xfar (nb0 (by omega) (by omega) (by omega))) yfars

/-- **(E7)** -/
lemma st_e7 {r : ℕ} (h2 : r + 2 < m) (hn : 3 ≤ n) : nextS m n (Rt (r + 1)) = Rt r :=
  nextS_mk (xadj 1 (nb1 (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))
    (yadj 3 (nb3 (by omega) (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))

/-- **(E8)** `Rt 0` is terminal. -/
lemma st_e8 (hm : 2 ≤ m) (hn : 3 ≤ n) : nextS m n (Rt 0) = Rt 0 :=
  nextS_mk (xadjs 1 (nb1 (by omega) (by omega))) (yadjs 3 (nb3 (by omega) (by omega) (by omega)))

/-! ### Two rows: the last phase -/

/-- The robot in the south-west corner of a grid of two rows, alone, colour `1`. -/
lemma lone_SW {s : St} {z : ℕ × ℕ} {cz : Fin 2} (hn : 3 ≤ n)
    (hs : (s.p = (1, 0) ∧ s.q = z ∧ s.b = cz) ∨ (s.q = (1, 0) ∧ s.p = z ∧ s.a = cz))
    (hz : (1, 0) ≠ z) (hfar : ∀ d, nbrPos 2 n (1, 0) d ≠ some z) :
    mvR 2 n s (1, 0) 1 = ⟨(0, 0), 0⟩ :=
  Eq.trans (mvR_far hs hz hfar exs (by trule)) (moveG_step (nb0 (by omega) (by omega) (by omega)) _)

/-- The robot in the north-west corner of a grid of two rows, alone, colour `0`. -/
lemma lone_NW {s : St} {z : ℕ × ℕ} {cz : Fin 2} (hn : 3 ≤ n)
    (hs : (s.p = (0, 0) ∧ s.q = z ∧ s.b = cz) ∨ (s.q = (0, 0) ∧ s.p = z ∧ s.a = cz))
    (hz : (0, 0) ≠ z) (hfar : ∀ d, nbrPos 2 n (0, 0) d ≠ some z) :
    mvR 2 n s (0, 0) 0 = ⟨(1, 0), 1⟩ :=
  Eq.trans (mvR_far hs hz hfar exs (by trule)) (moveG_step (nb2 (by omega) (by omega)) _)

/-- **(T8)** the tower in the north-west corner is terminal. -/
lemma st_t8 (hm : 2 ≤ m) (hn : 2 ≤ n) :
    nextS m n ⟨(0, 0), 0, (0, 0), 1⟩ = ⟨(0, 0), 0, (0, 0), 1⟩ :=
  nextS_mk xtows ytows

end steps

end MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed
