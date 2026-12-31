module

public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: three robots below two resting ends stay in the disc

Hub task #7373, a lemma file for `Opaque/FiveEndMoves.lean`.  It is about real numbers only: no robot program, no scheduler.  It belongs to **our revised program** (fifth revision,
`Opaque/RevisedFive.lean`, #7046), never to the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; Lemma 3, pp. 18-19).

The two ends are at the columns `0` and `1` on one level.  Robot `j` of the three others has the column `X j` and the depth `D j` below the ends, in units of the distance of the ends.
The disc is the one over the ends: `D² ≤ X (1 - X)`.  `FiveSettledMv` lists what a robot may do in a round; that the program does nothing else is not proved in this file.
Any set of the three may move in one round (SSYNC).

| source | Lean name | status |
|---|---|---|
| a robot on the circle, a short move, three robots in the disc, the moves of a round | `FiveSettledRim`, `FiveSettledShort`, `FiveSettledOk`, `FiveSettledMv` | DEFINED |
| the invariant, by the number of robots on the circle | `FiveSettledSoft`, `FiveSettledOne`, `FiveSettledTwo`, `FiveSettledInv` | DEFINED |
| every landing is in the disc | `fiveSettled_land` | PROVED, hypotheses: `FiveSettledOk`, `FiveSettledInv`, the move is in the list, the new place is below the ends |
| **one round keeps the disc and the invariant, also with two or three movers** | `fiveSettled_round` | PROVED, the same hypotheses for all three, distinct new places |
| the invariant holds if nobody is on the circle and all are shallow and close to each other | `fiveSettled_start` | PROVED |

This is no survey row and no statement of the paper; it is a step for Lemma 3 of our revised program.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveSettled

noncomputable section

section Three

variable {X D X' D' : Fin 3 → ℝ} {i j k l m r s u v w : Fin 3}

theorem fiveSettled_third : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide

theorem fiveSettled_other : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide

theorem fiveSettled_all {Q : Fin 3 → Prop} (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m) (a : Q i) (b : Q j) (c : Q m) : ∀ v, Q v := fun v => by
  rcases fiveSettled_third i j m v ij im jm with h | h | h <;> rw [h] <;> assumption

/-! ### Numbers -/

theorem fiveSettled_half {x d : ℝ} (h : d ^ 2 ≤ x * (1 - x)) : d ≤ 1 / 2 := by
  nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (d - 1 / 2)]

/-- A short move down in a column with a robot below stays in the disc, if it starts at a depth of at most a third. -/
theorem fiveSettled_sinkR {x x' d d' g : ℝ} (d0 : 0 < d') (hd : d ≤ 1 / 3) (hg : g ^ 2 ≤ x * (1 - x)) (dg : d < g)
    (hk : 3 * (d' - d) ≤ g - d) (c1 : x ≤ x' ∨ 1 / 3 ≤ x') (c2 : x' ≤ x ∨ x' ≤ 2 / 3) : d' ^ 2 ≤ x' * (1 - x') := by
  have g1 := fiveSettled_half hg
  have e1 : d' ≤ 7 / 18 := by linarith
  have e2 : d' ≤ g := by linarith
  have e3 : d' ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ d0.le e2 2
  have mid : 1 / 3 ≤ x' → x' ≤ 2 / 3 → d' ^ 2 ≤ x' * (1 - x') := fun a b => by
    have h1 := mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)
    have h2 := mul_nonneg (sub_nonneg.2 e1) (show 0 ≤ d' + 7 / 18 by linarith)
    nlinarith
  rcases le_total (1 / 3) x' with a | a
  · rcases le_total x' (2 / 3) with b | b
    · exact mid a b
    · rcases c2 with c | c
      · have h1 := mul_nonneg (sub_nonneg.2 c) (show 0 ≤ x + x' - 1 by linarith)
        nlinarith
      · exact mid a c
  · rcases c1 with c | c
    · have h1 := mul_nonneg (sub_nonneg.2 c) (show 0 ≤ 1 - x - x' by linarith)
      nlinarith
    · exact mid c (by linarith)

theorem fiveSettled_flankS {y x x' d d' : ℝ} (hy : 0 < y) (d0 : 0 < d) (hd : d ≤ 1 / 3) (hyd : d ^ 2 ≤ y * (1 - y)) (_yx : y < x)
    (dn : d < d') (b1 : 3 * (d' - d) ≤ x - y) (s1 : 3 * |x' - x| ≤ x - y) (hx : x' ≤ 1 / 3) : d' ^ 2 ≤ x' * (1 - x') := by
  obtain ⟨a, ha⟩ : ∃ a, a = x - y := ⟨_, rfl⟩
  rw [← ha] at b1 s1
  have a0 : 0 < a := by linarith
  have v : y + 2 * a / 3 ≤ x' := by have := neg_abs_le (x' - x); linarith
  have e : d' ^ 2 ≤ (d + a / 3) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e1 : 0 ≤ (x' - (y + 2 * a / 3)) * (1 - x' - (y + 2 * a / 3)) := mul_nonneg (by linarith) (by linarith)
  have e2 : 0 ≤ a * (1 - 2 * y - 2 * a / 3 - d - a / 6) := mul_nonneg a0.le (by linarith)
  nlinarith

/-- A short move down of a robot between two others on its level stays in the disc, if it starts at a depth of at most a third. -/
theorem fiveSettled_flankR {y z x x' d d' : ℝ} (hy : 0 < y) (hz : z < 1) (d0 : 0 < d) (hd : d ≤ 1 / 3) (hyd : d ^ 2 ≤ y * (1 - y))
    (hzd : d ^ 2 ≤ z * (1 - z)) (yx : y < x) (_xz : x < z) (dn : d < d') (b1 : 3 * (d' - d) ≤ x - y) (b2 : 3 * (d' - d) ≤ z - x)
    (s1 : 3 * |x' - x| ≤ x - y) (s2 : 3 * |x' - x| ≤ z - x) : d' ^ 2 ≤ x' * (1 - x') := by
  rcases le_total x' (1 / 3) with a | a
  · exact fiveSettled_flankS hy d0 hd hyd yx dn b1 s1 a
  rcases le_total (2 / 3) x' with b | b
  · have := fiveSettled_flankS (y := 1 - z) (x := 1 - x) (x' := 1 - x') (d := d) (d' := d') (by linarith) d0 hd
      (by rw [show (1 - z) * (1 - (1 - z)) = z * (1 - z) by ring]; exact hzd) (by linarith) dn (by linarith)
      (by rw [show 1 - x' - (1 - x) = -(x' - x) by ring, abs_neg]; linarith) (by linarith)
    linarith
  · have h1 : d ^ 2 ≤ y := by nlinarith [sq_nonneg y]
    have h2 : d ^ 2 ≤ 1 - z := by nlinarith [sq_nonneg (1 - z)]
    have h3 := mul_nonneg (sub_nonneg.2 hd) (show 0 ≤ 8 / 9 - d / 3 by linarith)
    have h4 : d' ≤ 25 / 54 := by nlinarith
    have h5 := mul_nonneg (sub_nonneg.2 h4) (show 0 ≤ d' + 25 / 54 by linarith)
    have h6 := mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)
    nlinarith

/-- Two level places of the circle that are not far from each other are deep. -/
theorem fiveSettled_far {x y d : ℝ} (d0 : 0 < d) (h1 : d ^ 2 = x * (1 - x)) (h2 : d ^ 2 = y * (1 - y)) (ne : x ≠ y) (q : |y - x| ≤ 16 / 27) :
    2 / 5 < d := by
  have s : x + y = 1 := by
    have : (x - y) * (1 - x - y) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) ne
    · linarith
  obtain ⟨q1, q2⟩ := abs_le.1 q
  have y1 : y = 1 - x := by linarith
  rw [y1] at q1 q2
  by_contra h
  have h := not_lt.1 h
  have e1 := mul_nonneg (show 0 ≤ 1 - x - x + 16 / 27 by linarith) (show 0 ≤ 16 / 27 - (1 - x - x) by linarith)
  have e2 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ d + 2 / 5 by linarith)
  nlinarith

theorem fiveSettled_homL {x d t y e : ℝ} (x0 : 0 < x) (t1 : t < 1) (h : d ^ 2 = x * (1 - x)) (hy : y = (1 - t) * x) (he : e = (1 - t) * d)
    (n : 3 * e ^ 2 < y) : 3 * ((1 - t) * (1 - x)) < 1 := by
  have p : 0 < (1 - t) * x := mul_pos (by linarith) x0
  have e1 : 3 * e ^ 2 = (1 - t) * x * (3 * ((1 - t) * (1 - x))) := by rw [he, mul_pow, h]; ring
  have : (1 - t) * x * (3 * ((1 - t) * (1 - x))) < (1 - t) * x * 1 := by rw [← e1, mul_one, ← hy]; exact n
  exact lt_of_mul_lt_mul_left this p.le

theorem fiveSettled_homR {x d t y e : ℝ} (x1 : x < 1) (t1 : t < 1) (h : d ^ 2 = x * (1 - x)) (hy : y = x + t * (1 - x)) (he : e = (1 - t) * d)
    (n : 3 * e ^ 2 < 1 - y) : 3 * ((1 - t) * x) < 1 := by
  have := fiveSettled_homL (x := 1 - x) (d := d) (t := t) (y := 1 - y) (e := e) (by linarith) t1 (by rw [h]; ring) (by rw [hy]; ring) he n
  rw [sub_sub_cancel] at this
  exact this

/-! ### States and moves -/

/-- Robot `j` is on the circle.  The ends are at `0` and `1`, `X` is the column and `D` the depth below them. -/
def FiveSettledRim (X D : Fin 3 → ℝ) (j : Fin 3) : Prop := D j ^ 2 = X j * (1 - X j)

/-- A short move to a new column. -/
structure FiveSettledShort (X X' : Fin 3 → ℝ) (j : Fin 3) : Prop where
  ne : X' j ≠ X j
  left : 3 * |X' j - X j| < X j
  right : 3 * |X' j - X j| < 1 - X j
  col : ∀ i, X i ≠ X j → 3 * |X' j - X j| < |X i - X j|

/-- Three robots at distinct places below the ends, in the closed disc. -/
structure FiveSettledOk (X D : Fin 3 → ℝ) : Prop where
  pos : ∀ j, 0 < X j
  lt : ∀ j, X j < 1
  dep : ∀ j, 0 < D j
  disc : ∀ j, D j ^ 2 ≤ X j * (1 - X j)
  inj : ∀ i j, X i = X j → D i = D j → i = j

/-- **What a robot does in a round**: it rests; it goes to the circle, if nobody is below it in its column; it sinks above the nearest robot `k` below it in its
column; it sinks between `k` and `l` on its level; or it sees neither end and lands in the disc over `u` and `w`. -/
inductive FiveSettledMv (X D X' D' : Fin 3 → ℝ) (j : Fin 3) : Prop
  | rest (h0 : X' j = X j) (h1 : D' j = D j)
  | circ (n : ¬ FiveSettledRim X D j) (s : FiveSettledShort X X' j) (f : FiveSettledRim X' D' j) (nb : ∀ k, X k = X j → D k ≤ D j)
  | sink (k : Fin 3) (n : ¬ FiveSettledRim X D j) (s : FiveSettledShort X X' j) (dn : D j < D' j) (kx : X k = X j) (kd : D j < D k)
      (kn : 3 * (D' j - D j) ≤ D k - D j) (near : ∀ l, X l = X j → D j < D l → D k ≤ D l) (c1 : X j ≤ X' j ∨ 1 / 3 ≤ X' j) (c2 : X' j ≤ X j ∨ X' j ≤ 2 / 3)
  | flank (k l : Fin 3) (n : ¬ FiveSettledRim X D j) (s : FiveSettledShort X X' j) (dn : D j < D' j) (k1 : X k < X j) (l1 : X j < X l) (dk : D k = D j)
      (dl : D l = D j) (b1 : 3 * (D' j - D j) ≤ X j - X k) (b2 : 3 * (D' j - D j) ≤ X l - X j)
  | blind (u w : Fin 3) (n : ¬ FiveSettledRim X D j) (nu : ¬ FiveSettledRim X D u) (nw : ¬ FiveSettledRim X D w) (u1 : X u < X j) (w1 : X j < X w)
      (du : D u = D w) (x1 : X u < X' j) (x2 : X' j < X w) (dd : D u < D' j) (b : (D' j - D u) ^ 2 ≤ (X' j - X u) * (X w - X' j))
      (ds : D' j ^ 2 < X' j * (1 - X' j))

/-- Nobody on the circle: all shallow and close to each other, or three columns within a third with shallow outer robots. -/
def FiveSettledSoft (X D : Fin 3 → ℝ) : Prop :=
  ((∀ j, D j ≤ 1 / 6 ∧ 3 * D j ^ 2 < X j ∧ 3 * D j ^ 2 < 1 - X j) ∧ ∀ i j, X i - X j ≤ 1 / 4) ∨
    ∃ u k w, X u < X k ∧ X k < X w ∧ X w - X u < 1 / 3 ∧ D u ≤ 1 / 6 ∧ D w ≤ 1 / 6 ∧ D k ≤ 1 / 3 ∧ 3 * D u ^ 2 < X u ∧ 3 * D w ^ 2 < 1 - X w

/-- Only `m` is on the circle.  The last field says that `m` sees an end. -/
structure FiveSettledOne (X D : Fin 3 → ℝ) (i j m : Fin 3) : Prop where
  col : X j = X m → D i ≤ 1 / 3 ∧ (D j ≤ 1 / 4 ∨ (D j ≤ 1 / 3 ∧ |X i - X m| ≤ 4 / 9)) ∧ (X i = X j → D j ≤ 1 / 6) ∧
    (X i < X m → 3 * D i ^ 2 < X i) ∧ (X m < X i → 3 * D i ^ 2 < 1 - X i)
  same : X i = X j → D j < D i → D j ≤ 1 / 6 ∧ D i ≤ 5 / 18
  level : X i ≠ X j → X i ≠ X m → X j ≠ X m → D j = D m → D j ≤ 1 / 3 ∨ (D j ≤ 2 / 5 ∧ |X i - X m| ≤ 4 / 9 ∧ D i ≤ 1 / 3)
  hom : ∀ t : ℝ, 0 < t → t < 1 → X i = (1 - t) * X m → D i = (1 - t) * D m → X j = X m + t * (1 - X m) → D j = (1 - t) * D m → False

/-- `i` and `m` are on the circle, `j` is not. -/
structure FiveSettledTwo (X D : Fin 3 → ℝ) (i j m : Fin 3) : Prop where
  col : X j = X m → D j ≤ 1 / 3 ∧ (D i = D m → D j ≤ 1 / 4 ∨ 2 / 5 < D m)
  level : X j ≠ X m → X j ≠ X i → D i = D m → D j = D m → D j ≤ 1 / 3

/-- **The invariant**, by the number of robots on the circle. -/
structure FiveSettledInv (X D : Fin 3 → ℝ) : Prop where
  none : (∀ j, ¬ FiveSettledRim X D j) → FiveSettledSoft X D
  one : ∀ i j m, i ≠ j → i ≠ m → j ≠ m → ¬ FiveSettledRim X D i → ¬ FiveSettledRim X D j → FiveSettledRim X D m → FiveSettledOne X D i j m
  two : ∀ i j m, i ≠ j → i ≠ m → j ≠ m → FiveSettledRim X D i → ¬ FiveSettledRim X D j → FiveSettledRim X D m → FiveSettledTwo X D i j m

theorem fiveSettled_apart (h1 : X u < X k) (h2 : X k < X w) {a b : Fin 3} (hab : a ≠ b) : X a ≠ X b := by
  have uk : u ≠ k := ne_of_apply_ne X h1.ne
  have kw : k ≠ w := ne_of_apply_ne X h2.ne
  have uw : u ≠ w := ne_of_apply_ne X (h1.trans h2).ne
  intro e
  rcases fiveSettled_third u k w a uk uw kw with h | h | h <;> rcases fiveSettled_third u k w b uk uw kw with h' | h' | h' <;>
    first
    | exact hab (h.trans h'.symm)
    | (rw [h, h'] at e; linarith)

theorem fiveSettled_sort (X : Fin 3 → ℝ) : (∃ a b, a ≠ b ∧ X a = X b) ∨ ∃ u k w, X u < X k ∧ X k < X w := by
  rcases lt_trichotomy (X 0) (X 1) with a | a | a
  · rcases lt_trichotomy (X 0) (X 2) with b | b | b
    · rcases lt_trichotomy (X 1) (X 2) with c | c | c
      · exact Or.inr ⟨0, 1, 2, a, c⟩
      · exact Or.inl ⟨1, 2, by decide, c⟩
      · exact Or.inr ⟨0, 2, 1, b, c⟩
    · exact Or.inl ⟨0, 2, by decide, b⟩
    · exact Or.inr ⟨2, 0, 1, b, a⟩
  · exact Or.inl ⟨0, 1, by decide, a⟩
  · rcases lt_trichotomy (X 0) (X 2) with b | b | b
    · exact Or.inr ⟨1, 0, 2, a, b⟩
    · exact Or.inl ⟨0, 2, by decide, b⟩
    · rcases lt_trichotomy (X 1) (X 2) with c | c | c
      · exact Or.inr ⟨1, 2, 0, c, b⟩
      · exact Or.inl ⟨1, 2, by decide, c⟩
      · exact Or.inr ⟨2, 1, 0, c, a⟩

theorem fiveSettled_step (h : X' i = X i ∨ FiveSettledShort X X' i) (hne : X i ≠ X j) : 3 * |X' i - X i| < |X i - X j| := by
  rcases h with h | h
  · rw [h, sub_self, abs_zero, mul_zero]; exact abs_pos.2 (sub_ne_zero.2 hne)
  · have := h.col j (Ne.symm hne); rwa [abs_sub_comm (X j)] at this

/-- Robots in different columns do not come into one. -/
theorem fiveSettled_sep (hi : X' i = X i ∨ FiveSettledShort X X' i) (hj : X' j = X j ∨ FiveSettledShort X X' j) (h : X' i = X' j) : X i = X j := by
  by_contra hne
  have a := fiveSettled_step hi hne
  have b := fiveSettled_step hj (Ne.symm hne)
  rw [abs_sub_comm (X j) (X i)] at b
  have c : 0 < |X i - X j| := abs_pos.2 (sub_ne_zero.2 hne)
  have d : |X i - X j| ≤ |X' i - X i| + |X' j - X j| := by
    have e : X i - X j = -(X' i - X i) + (X' j - X j) := by rw [h]; ring
    calc |X i - X j| = |-(X' i - X i) + (X' j - X j)| := by rw [← e]
      _ ≤ |-(X' i - X i)| + |X' j - X j| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  linarith

/-! ### Every landing is in the disc -/

theorem fiveSettled_deep (I : FiveSettledInv X D) (nj : ¬ FiveSettledRim X D j) (kx : X k = X j) (kd : D j < D k) : D j ≤ 1 / 3 := by
  have kj : k ≠ j := fun h => by rw [h] at kd; exact lt_irrefl _ kd
  obtain ⟨m, mk, mj⟩ := fiveSettled_other k j
  by_cases rk : FiveSettledRim X D k <;> by_cases rm : FiveSettledRim X D m
  · exact ((I.two m j k mj mk kj.symm rm nj rk).col kx.symm).1
  · obtain ⟨-, h, -⟩ := (I.one m j k mj mk kj.symm rm nj rk).col kx.symm
    rcases h with h | ⟨h, -⟩ <;> linarith
  · linarith [((I.one k j m kj mk.symm mj.symm rk nj rm).same kx kd).1]
  · rcases I.none (fiveSettled_all kj mk.symm mj.symm rk nj rm) with ⟨h, -⟩ | ⟨u, v, w, h1, h2, -⟩
    · linarith [(h j).1]
    · exact absurd kx (fiveSettled_apart h1 h2 kj)

theorem fiveSettled_deepF (I : FiveSettledInv X D) (nj : ¬ FiveSettledRim X D j) (k1 : X k < X j) (l1 : X j < X l) (dk : D k = D j) (dl : D l = D j) :
    D j ≤ 1 / 3 := by
  have kj : k ≠ j := ne_of_apply_ne X k1.ne
  have lj : l ≠ j := ne_of_apply_ne X l1.ne'
  have kl : k ≠ l := ne_of_apply_ne X (k1.trans l1).ne
  by_cases rk : FiveSettledRim X D k <;> by_cases rl : FiveSettledRim X D l
  · exact (I.two k j l kj kl lj.symm rk nj rl).level l1.ne k1.ne' (dk.trans dl.symm) dl.symm
  · rcases (I.one l j k lj kl.symm kj.symm rl nj rk).level l1.ne' (k1.trans l1).ne' k1.ne' dk.symm with h | ⟨-, -, h⟩
    · exact h
    · rwa [dl] at h
  · rcases (I.one k j l kj kl lj.symm rk nj rl).level k1.ne (k1.trans l1).ne l1.ne dl.symm with h | ⟨-, -, h⟩
    · exact h
    · rwa [dk] at h
  · rcases I.none (fiveSettled_all kj kl lj.symm rk nj rl) with ⟨h, -⟩ | ⟨u, v, w, h1, h2, -, h3, h4, h5, -⟩
    · linarith [(h j).1]
    · rcases fiveSettled_third u v w j (ne_of_apply_ne X h1.ne) (ne_of_apply_ne X (h1.trans h2).ne) (ne_of_apply_ne X h2.ne) with e | e | e <;>
        rw [e] <;> linarith

/-- **Every landing is in the disc**, also if two or three robots move in one round. -/
theorem fiveSettled_land (O : FiveSettledOk X D) (I : FiveSettledInv X D) (M : FiveSettledMv X D X' D' j) (d0 : 0 < D' j) :
    0 < X' j ∧ X' j < 1 ∧ D' j ^ 2 ≤ X' j * (1 - X' j) := by
  have sh : FiveSettledShort X X' j → 0 < X' j ∧ X' j < 1 := fun s => by
    constructor <;> linarith [neg_abs_le (X' j - X j), le_abs_self (X' j - X j), s.left, s.right, O.pos j, O.lt j]
  cases M with
  | rest h0 h1 => rw [h0, h1]; exact ⟨O.pos j, O.lt j, O.disc j⟩
  | circ n s f nb => exact ⟨(sh s).1, (sh s).2, le_of_eq f⟩
  | sink k n s dn kx kd kn near c1 c2 =>
    exact ⟨(sh s).1, (sh s).2, fiveSettled_sinkR d0 (fiveSettled_deep I n kx kd) (by rw [← kx]; exact O.disc k) kd kn c1 c2⟩
  | flank k l n s dn k1 l1 dk dl b1 b2 =>
    have s1 := s.col k k1.ne
    have s2 := s.col l l1.ne'
    rw [abs_of_neg (show X k - X j < 0 by linarith)] at s1
    rw [abs_of_pos (show 0 < X l - X j by linarith)] at s2
    exact ⟨(sh s).1, (sh s).2, fiveSettled_flankR (O.pos k) (O.lt l) (O.dep j) (fiveSettled_deepF I n k1 l1 dk dl) (by rw [← dk]; exact O.disc k)
      (by rw [← dl]; exact O.disc l) k1 l1 dn b1 b2 (by linarith) s2.le⟩
  | blind u w n nu nw u1 w1 du x1 x2 dd b ds => exact ⟨(O.pos u).trans x1, x2.trans (O.lt w), ds.le⟩

/-! ### The first robots on the circle -/

/-- What holds after a round in which nobody was on the circle before. -/
structure FiveSettledFirst (X D : Fin 3 → ℝ) : Prop where
  deep : ∀ v, ¬ FiveSettledRim X D v → D v ≤ 1 / 3
  dist : ∀ v t, |X v - X t| ≤ 4 / 9
  same : ∀ v t, v ≠ t → X v = X t → ¬ FiveSettledRim X D v → ¬ FiveSettledRim X D t → D v ≤ 1 / 6
  side : ∀ i j m, i ≠ j → i ≠ m → j ≠ m → ¬ FiveSettledRim X D i → ¬ FiveSettledRim X D j → X j = X m →
    (X i < X m → 3 * D i ^ 2 < X i) ∧ (X m < X i → 3 * D i ^ 2 < 1 - X i)
  hom : ∀ i j m, i ≠ j → i ≠ m → j ≠ m → ¬ FiveSettledRim X D i → ¬ FiveSettledRim X D j → FiveSettledRim X D m →
    ∀ t : ℝ, 0 < t → t < 1 → X i = (1 - t) * X m → D i = (1 - t) * D m → X j = X m + t * (1 - X m) → D j = (1 - t) * D m → False

/-- Three robots in three columns, nobody on the circle: the outer two rest or go to the circle, the middle one stays between their old columns. -/
theorem fiveSettled_row (M : ∀ v, FiveSettledMv X D X' D' v) (a1 : X u < X k) (a2 : X k < X w) (a3 : X w - X u < 1 / 3) (a4 : D u ≤ 1 / 6) (a6 : D k ≤ 1 / 3) :
    ((X' u = X u ∧ D' u = D u) ∨ (FiveSettledRim X' D' u ∧ 3 * |X' u - X u| < X k - X u)) ∧
    ((X' w = X w ∧ D' w = D w) ∨ (FiveSettledRim X' D' w ∧ 3 * |X' w - X w| < X w - X k)) ∧
    X u < X' k ∧ X' k < X w ∧ (¬ FiveSettledRim X' D' k → D' k ≤ 1 / 3) ∧
    ((3 * |X' k - X k| < X k - X u ∧ 3 * |X' k - X k| < X w - X k) ∨ (D u < D' k ∧ D w < D' k)) := by
  have uk : u ≠ k := ne_of_apply_ne X a1.ne
  have kw : k ≠ w := ne_of_apply_ne X a2.ne
  have uw : u ≠ w := ne_of_apply_ne X (a1.trans a2).ne
  have hx : ∀ v, v = u ∨ v = k ∨ v = w := fun v => fiveSettled_third u k w v uk uw kw
  have no : ∀ {v y : Fin 3}, X y = X v → D v < D y → False := fun {v y} h h' =>
    fiveSettled_apart a1 a2 (fun e => by rw [e] at h'; exact lt_irrefl _ h') h
  have nl : ∀ y, ¬ X y < X u := fun y h => by rcases hx y with e | e | e <;> rw [e] at h <;> linarith
  have nr : ∀ y, ¬ X w < X y := fun y h => by rcases hx y with e | e | e <;> rw [e] at h <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · cases M u with
    | rest h0 h1 => exact Or.inl ⟨h0, h1⟩
    | circ n s f nb =>
      have := s.col k a1.ne'
      rw [abs_of_pos (show 0 < X k - X u by linarith)] at this
      exact Or.inr ⟨f, this⟩
    | sink y n s dn kx kd => exact (no kx kd).elim
    | flank y l n s dn k1 => exact absurd k1 (nl y)
    | blind y l n nu nw u1 => exact absurd u1 (nl y)
  · cases M w with
    | rest h0 h1 => exact Or.inl ⟨h0, h1⟩
    | circ n s f nb =>
      have := s.col k a2.ne
      rw [abs_of_neg (show X k - X w < 0 by linarith)] at this
      exact Or.inr ⟨f, by linarith⟩
    | sink y n s dn kx kd => exact (no kx kd).elim
    | flank y l n s dn k1 l1 => exact absurd l1 (nr l)
    | blind y l n nu nw u1 w1 => exact absurd w1 (nr l)
  · have sh : FiveSettledShort X X' k → (3 * |X' k - X k| < X k - X u ∧ 3 * |X' k - X k| < X w - X k) ∧ X u < X' k ∧ X' k < X w := fun s => by
      have h1 := s.col u a1.ne
      have h2 := s.col w a2.ne'
      rw [abs_of_neg (show X u - X k < 0 by linarith)] at h1
      rw [abs_of_pos (show 0 < X w - X k by linarith)] at h2
      refine ⟨⟨by linarith, h2⟩, ?_, ?_⟩ <;> linarith [neg_abs_le (X' k - X k), le_abs_self (X' k - X k)]
    cases M k with
    | rest h0 h1 =>
      rw [h0, h1, sub_self, abs_zero]
      exact ⟨a1, a2, fun _ => a6, Or.inl ⟨by linarith, by linarith⟩⟩
    | circ n s f nb => exact ⟨(sh s).2.1, (sh s).2.2, fun h => absurd f h, Or.inl (sh s).1⟩
    | sink y n s dn kx kd => exact (no kx kd).elim
    | flank y l n s dn k1 l1 dk dl b1 b2 =>
      have yu : y = u := by
        rcases hx y with e | e | e
        · exact e
        · rw [e] at k1; exact absurd k1 (lt_irrefl _)
        · rw [e] at k1; linarith
      rw [yu] at dk b1
      exact ⟨(sh s).2.1, (sh s).2.2, fun _ => by linarith, Or.inl (sh s).1⟩
    | blind y l n nu nw u1 w1 du x1 x2 dd b ds =>
      have yu : y = u := by
        rcases hx y with e | e | e
        · exact e
        · rw [e] at u1; exact absurd u1 (lt_irrefl _)
        · rw [e] at u1; linarith
      have lw : l = w := by
        rcases hx l with e | e | e
        · rw [e] at w1; linarith
        · rw [e] at w1; exact absurd w1 (lt_irrefl _)
        · exact e
      rw [yu, lw] at du
      rw [yu] at x1 dd b
      rw [lw] at x2 b
      have h2 : (D' k - D u) ^ 2 ≤ ((X w - X u) / 2) ^ 2 := by nlinarith [sq_nonneg ((X' k - X u) - (X w - X' k))]
      have h3 := (abs_le_of_sq_le_sq' h2 (by linarith)).2
      exact ⟨x1, x2, fun _ => by linarith, Or.inr ⟨dd, by rw [← du]; exact dd⟩⟩

/-- Nobody on the circle, all shallow, two in one column: whoever moves goes to the circle or sinks above another one, and stays shallow. -/
theorem fiveSettled_shared (O : FiveSettledOk X D) (h1 : ∀ j, D j ≤ 1 / 6 ∧ 3 * D j ^ 2 < X j ∧ 3 * D j ^ 2 < 1 - X j) (M : ∀ v, FiveSettledMv X D X' D' v)
    (ab : u ≠ w) (e : X u = X w) (v : Fin 3) : (X' v = X v ∨ FiveSettledShort X X' v) ∧
      (¬ FiveSettledRim X' D' v → D' v ≤ 1 / 6 ∧ 3 * D' v ^ 2 < X' v ∧ 3 * D' v ^ 2 < 1 - X' v) ∧
      (¬ FiveSettledRim X' D' v → X' v = X v ∨ ∃ y, y ≠ v ∧ X y = X v ∧ D v < D y) := by
  cases M v with
  | rest h0 h3 => rw [h0, h3]; exact ⟨Or.inl rfl, fun _ => h1 v, fun _ => Or.inl rfl⟩
  | circ n s f nb => exact ⟨Or.inr s, fun h => absurd f h, fun h => absurd f h⟩
  | sink k n s dn kx kd kn near c1 c2 =>
    have d0 : 0 ≤ D' v := by linarith [O.dep v]
    have a1 : D' v ^ 2 ≤ D k ^ 2 := pow_le_pow_left₀ d0 (by linarith) 2
    have a2 : D' v ≤ 1 / 6 := by linarith [(h1 k).1]
    have a3 : D' v ^ 2 ≤ (1 / 6) ^ 2 := pow_le_pow_left₀ d0 a2 2
    obtain ⟨-, k1, k2⟩ := h1 k
    rw [kx] at k1 k2
    refine ⟨Or.inr s, fun _ => ⟨a2, ?_, ?_⟩, fun _ => Or.inr ⟨k, fun h => by rw [h] at kd; exact lt_irrefl _ kd, kx, kd⟩⟩
    · rcases c1 with c | c <;> linarith
    · rcases c2 with c | c <;> linarith
  | flank k l n s dn k1 l1 => exact absurd e (fiveSettled_apart k1 l1 ab)
  | blind y l n nu nw u1 w1 => exact absurd e (fiveSettled_apart u1 w1 ab)

theorem fiveSettled_first (O : FiveSettledOk X D) (I : FiveSettledInv X D) (N : ∀ v, ¬ FiveSettledRim X D v) (M : ∀ v, FiveSettledMv X D X' D' v)
    (O' : FiveSettledOk X' D') : FiveSettledFirst X' D' := by
  have H : ∀ i j m, FiveSettledRim X' D' m → 3 * D' i ^ 2 < X' i → 3 * D' j ^ 2 < 1 - X' j → X' j - X' i < 1 / 3 →
      ∀ t : ℝ, t < 1 → X' i = (1 - t) * X' m → D' i = (1 - t) * D' m → X' j = X' m + t * (1 - X' m) → D' j = (1 - t) * D' m → False :=
    fun i j m hm ni nj sp t t1 e1 e2 e3 e4 => by
      have h1 := fiveSettled_homL (O'.pos m) t1 hm e1 e2 ni
      have h2 := fiveSettled_homR (O'.lt m) t1 hm e3 e4 nj
      nlinarith
  have key : ∀ u k w, X u < X k → X k < X w → X w - X u < 1 / 3 → D u ≤ 1 / 6 → D w ≤ 1 / 6 → D k ≤ 1 / 3 → 3 * D u ^ 2 < X u → 3 * D w ^ 2 < 1 - X w →
      FiveSettledFirst X' D' := by
    intro u k w a1 a2 a3 a4 a5 a6 a7 a8
    have uk : u ≠ k := ne_of_apply_ne X a1.ne
    have kw : k ≠ w := ne_of_apply_ne X a2.ne
    have uw : u ≠ w := ne_of_apply_ne X (a1.trans a2).ne
    have hx : ∀ v, v = u ∨ v = k ∨ v = w := fun v => fiveSettled_third u k w v uk uw kw
    obtain ⟨ru, rw', x1, x2, dk, sk⟩ := fiveSettled_row M a1 a2 a3 a4 a6
    have eu : 3 * |X' u - X u| < X k - X u := by
      rcases ru with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h, sub_self, abs_zero]; linarith
      · exact h
    have ew : 3 * |X' w - X w| < X w - X k := by
      rcases rw' with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h, sub_self, abs_zero]; linarith
      · exact h
    have u1 := neg_abs_le (X' u - X u)
    have u2 := le_abs_self (X' u - X u)
    have w1 := neg_abs_le (X' w - X w)
    have w2 := le_abs_self (X' w - X w)
    have k1 := neg_abs_le (X' k - X k)
    have k2 := le_abs_self (X' k - X k)
    have Ru : ¬ FiveSettledRim X' D' u → X' u = X u ∧ D' u = D u := fun h => ru.resolve_right fun h' => h h'.1
    have Rw : ¬ FiveSettledRim X' D' w → X' w = X w ∧ D' w = D w := fun h => rw'.resolve_right fun h' => h h'.1
    refine ⟨fun v h => ?_, fun v t => ?_, fun v t vt e hv ht => ?_, fun i j m ij im jm hi hj e => ?_, fun i j m ij im jm hi hj hm t t0 t1 e1 e2 e3 e4 => ?_⟩
    · rcases hx v with e | e | e <;> rw [e] at h ⊢
      · rw [(Ru h).2]; linarith
      · exact dk h
      · rw [(Rw h).2]; linarith
    · rw [abs_le]
      rcases hx v with e | e | e <;> rcases hx t with e' | e' | e' <;> rw [e, e'] <;> constructor <;> linarith
    · exfalso
      rcases hx v with p | p | p <;> rcases hx t with q | q | q <;> first | exact vt (p.trans q.symm) | skip
      all_goals rw [p] at e hv; rw [q] at e ht
      · linarith [(Ru hv).1]
      · linarith [(Ru hv).1, (Rw ht).1]
      · linarith [(Ru ht).1]
      · linarith [(Rw ht).1]
      · linarith [(Rw hv).1, (Ru ht).1]
      · linarith [(Rw hv).1]
    · rcases hx i with p | p | p <;> rcases hx j with q | q | q <;> first | exact absurd (p.trans q.symm) ij | skip
      all_goals rcases hx m with r | r | r <;> first | exact absurd (p.trans r.symm) im | exact absurd (q.trans r.symm) jm | skip
      all_goals rw [p] at hi ⊢; rw [q] at hj e; rw [r] at e ⊢
      · exact ⟨fun _ => by rw [(Ru hi).1, (Ru hi).2]; exact a7, fun h => by linarith [(Ru hi).1]⟩
      · exfalso; linarith [(Rw hj).1]
      · exfalso; linarith [(Ru hj).1]
      · exfalso; linarith [(Rw hj).1]
      · exfalso; linarith [(Ru hj).1]
      · exact ⟨fun h => by linarith [(Rw hi).1], fun _ => by rw [(Rw hi).1, (Rw hi).2]; exact a8⟩
    · have tx := mul_pos t0 (O'.pos m)
      have ty := mul_pos t0 (sub_pos.2 (O'.lt m))
      have o1 : X' i < X' m := by linarith
      have o2 : X' m < X' j := by linarith
      have o3 : D' i = D' j := e2.trans e4.symm
      rcases hx i with p | p | p <;> rcases hx j with q | q | q <;> first | exact absurd (p.trans q.symm) ij | skip
      all_goals rcases hx m with r | r | r <;> first | exact absurd (p.trans r.symm) im | exact absurd (q.trans r.symm) jm | skip
      · rw [p] at hi o1 o3; rw [q] at hj o3 o2; rw [r] at o1 o2
        rcases sk with s | s
        · linarith [(Ru hi).1]
        · linarith [(Ru hi).2]
      · have hi' := hi; have hj' := hj
        rw [p] at hi'; rw [q] at hj'
        exact H i j m hm (by rw [p, (Ru hi').1, (Ru hi').2]; exact a7) (by rw [q, (Rw hj').1, (Rw hj').2]; exact a8)
          (by rw [p, q, (Ru hi').1, (Rw hj').1]; exact a3) t t1 e1 e2 e3 e4
      · rw [p] at hi o1; rw [q] at hj o2; rw [r] at o1 o2
        linarith [(Ru hj).1]
      · rw [p] at hi o1 o3; rw [q] at hj o3 o2; rw [r] at o1 o2
        rcases sk with s | s
        · linarith
        · linarith [(Rw hj).2]
      · rw [p] at hi o1; rw [q] at hj o2
        linarith [(Rw hi).1, (Ru hj).1]
      · rw [p] at hi o1; rw [r] at o1
        linarith [(Rw hi).1]
  rcases I.none N with ⟨h1, h2⟩ | ⟨u, k, w, a1, a2, a3, a4, a5, a6, a7, a8⟩
  swap
  · exact key u k w a1 a2 a3 a4 a5 a6 a7 a8
  rcases fiveSettled_sort X with ⟨a, b, ab, e⟩ | ⟨u, k, w, a1, a2⟩
  swap
  · exact key u k w a1 a2 (by linarith [h2 w u]) (h1 u).1 (h1 w).1 (by linarith [(h1 k).1]) (h1 u).2.1 (h1 w).2.2
  have F := fiveSettled_shared O h1 M ab e
  have st : ∀ v, |X' v - X v| < 1 / 6 := fun v => by
    rcases (F v).1 with h | h
    · rw [h, sub_self, abs_zero]; norm_num
    · linarith [h.left, h.right]
  have tri : ∀ v t, |X' v - X' t| ≤ |X' v - X v| + |X v - X t| + |X' t - X t| := fun v t => by
    have := abs_sub_le (X' v) (X v) (X' t)
    have h' := abs_sub_le (X v) (X t) (X' t)
    rw [abs_sub_comm (X t) (X' t)] at h'
    linarith
  have q4 : ∀ v t, |X v - X t| ≤ 1 / 4 := fun v t => abs_le.2 ⟨by linarith [h2 t v], h2 v t⟩
  refine ⟨fun v h => by linarith [((F v).2.1 h).1], fun v t => ?_, fun v t _ _ h _ => ((F v).2.1 h).1, fun i j m _ _ _ hi _ _ => ⟨fun _ => ((F i).2.1 hi).2.1, fun _ => ((F i).2.1 hi).2.2⟩,
    fun i j m ij im jm hi hj hm t t0 t1 e1 e2 e3 e4 => ?_⟩
  · by_cases h : X v = X t
    · have h0 : |X v - X t| = 0 := by rw [h, sub_self, abs_zero]
      linarith [st v, st t, tri v t]
    · have s1 := fiveSettled_step (F v).1 h
      have s2 := fiveSettled_step (F t).1 (Ne.symm h)
      rw [abs_sub_comm (X t) (X v)] at s2
      linarith [tri v t, q4 v t]
  · refine H i j m hm ((F i).2.1 hi).2.1 ((F j).2.1 hj).2.2 ?_ t t1 e1 e2 e3 e4
    have h3 := le_abs_self (X' j - X' i)
    by_cases h : X j = X i
    · have h0 : |X j - X i| = 0 := by rw [h, sub_self, abs_zero]
      linarith [st j, st i, tri j i]
    · have s1 := fiveSettled_step (F j).1 h
      have s2 := fiveSettled_step (F i).1 (Ne.symm h)
      rw [abs_sub_comm (X i) (X j)] at s2
      have z : ∀ {y : ℝ}, |y - y| = 0 := fun {y} => by rw [sub_self, abs_zero]
      rcases (F i).2.2 hi with r | ⟨y, yi, r, -⟩
      · have h0 : |X' i - X i| = 0 := by rw [r]; exact z
        linarith [tri j i, q4 j i]
      · rcases (F j).2.2 hj with r' | ⟨y', yj, r', -⟩
        · have h0 : |X' j - X j| = 0 := by rw [r']; exact z
          linarith [tri j i, q4 j i]
        · exfalso
          rcases fiveSettled_third i j m y ij im jm with q | q | q
          · exact yi q
          · rw [q] at r; exact h r
          · rcases fiveSettled_third i j m y' ij im jm with q' | q' | q'
            · rw [q'] at r'; exact h r'.symm
            · exact yj q'
            · rw [q] at r; rw [q'] at r'; exact h (r'.symm.trans r)

/-! ### The invariant after a round -/

theorem fiveSettled_rests (M : FiveSettledMv X D X' D' v) (h : FiveSettledRim X D v) : X' v = X v ∧ D' v = D v := by
  cases M with
  | rest h0 h1 => exact ⟨h0, h1⟩
  | circ n => exact absurd h n
  | sink k n => exact absurd h n
  | flank k l n => exact absurd h n
  | blind u w n => exact absurd h n

theorem fiveSettled_back (M : FiveSettledMv X D X' D' v) (h : ¬ FiveSettledRim X' D' v) : ¬ FiveSettledRim X D v := fun r => h (by
  obtain ⟨a, b⟩ := fiveSettled_rests M r
  unfold FiveSettledRim at r ⊢
  rw [a, b]; exact r)

theorem fiveSettled_ne (O : FiveSettledOk X D) (e : X i = X j) (ij : i ≠ j) : D i < D j ∨ D j < D i := lt_or_gt_of_ne fun h => ij (O.inj i j e h)

/-- A move down above another robot of the column. -/
structure FiveSettledSinks (X D X' D' : Fin 3 → ℝ) (v : Fin 3) : Prop where
  s : FiveSettledShort X X' v
  dn : D v < D' v
  c1 : X v ≤ X' v ∨ 1 / 3 ≤ X' v
  c2 : X' v ≤ X v ∨ X' v ≤ 2 / 3
  ex : ∃ k, X k = X v ∧ D v < D k
  all : ∀ l, X l = X v → D v < D l → 3 * (D' v - D v) ≤ D l - D v

theorem fiveSettled_noBlind (hr : FiveSettledRim X D r) (n : ¬ FiveSettledRim X D v) (nu : ¬ FiveSettledRim X D u) (nw : ¬ FiveSettledRim X D w)
    (u1 : X u < X v) (w1 : X v < X w) : False := by
  rcases fiveSettled_third u v w r (ne_of_apply_ne X u1.ne) (ne_of_apply_ne X (u1.trans w1).ne) (ne_of_apply_ne X w1.ne) with e | e | e <;> rw [e] at hr
  · exact nu hr
  · exact n hr
  · exact nw hr

/-- With a robot on the circle nobody is hidden from both ends, so whoever moves makes a short move. -/
theorem fiveSettled_short (M : FiveSettledMv X D X' D' v) (hr : FiveSettledRim X D r) : (X' v = X v ∧ D' v = D v) ∨ FiveSettledShort X X' v := by
  cases M with
  | rest h0 h1 => exact Or.inl ⟨h0, h1⟩
  | circ n s => exact Or.inr s
  | sink k n s => exact Or.inr s
  | flank k l n s => exact Or.inr s
  | blind u w n nu nw u1 w1 => exact (fiveSettled_noBlind hr n nu nw u1 w1).elim

theorem fiveSettled_quiet (M : FiveSettledMv X D X' D' v) (n' : ¬ FiveSettledRim X' D' v) (hr : FiveSettledRim X D r) (sr : s ≠ r) (vs : v ≠ s) (vr : v ≠ r) :
    (X' v = X v ∧ D' v = D v) ∨ FiveSettledSinks X D X' D' v ∨ (D v < D' v ∧ D s = D v ∧ D r = D v ∧ X s ≠ X v ∧ X r ≠ X v ∧ X s ≠ X r) := by
  cases M with
  | rest h0 h1 => exact Or.inl ⟨h0, h1⟩
  | circ n s f => exact absurd f n'
  | sink k n s dn kx kd kn near c1 c2 =>
    exact Or.inr (Or.inl ⟨s, dn, c1, c2, ⟨k, kx, kd⟩, fun l lx ld => kn.trans (sub_le_sub_right (near l lx ld) _)⟩)
  | flank k l n _ dn k1 l1 dk dl b1 b2 =>
    refine Or.inr (Or.inr ⟨dn, ?_⟩)
    rcases fiveSettled_third v s r k vs vr sr with e | e | e
    · rw [e] at k1; exact absurd k1 (lt_irrefl _)
    · rcases fiveSettled_third v s r l vs vr sr with e' | e' | e'
      · rw [e'] at l1; exact absurd l1 (lt_irrefl _)
      · rw [e] at k1; rw [e'] at l1; exact absurd k1 l1.not_gt
      · rw [e] at k1 dk; rw [e'] at l1 dl; exact ⟨dk, dl, k1.ne, l1.ne', (k1.trans l1).ne⟩
    · rcases fiveSettled_third v s r l vs vr sr with e' | e' | e'
      · rw [e'] at l1; exact absurd l1 (lt_irrefl _)
      · rw [e] at k1 dk; rw [e'] at l1 dl; exact ⟨dl, dk, l1.ne', k1.ne, (k1.trans l1).ne'⟩
      · rw [e] at k1; rw [e'] at l1; exact absurd k1 l1.not_gt
  | blind u w n nu nw u1 w1 => exact (fiveSettled_noBlind hr n nu nw u1 w1).elim

theorem fiveSettled_which (S : FiveSettledSinks X D X' D' v) (vs : v ≠ s) (vr : v ≠ r) (sr : s ≠ r) : (X s = X v ∧ D v < D s) ∨ (X r = X v ∧ D v < D r) := by
  obtain ⟨k, kx, kd⟩ := S.ex
  rcases fiveSettled_third v s r k vs vr sr with e | e | e <;> rw [e] at kx kd
  · exact absurd kd (lt_irrefl _)
  · exact Or.inl ⟨kx, kd⟩
  · exact Or.inr ⟨kx, kd⟩

theorem fiveSettled_sunk (O : FiveSettledOk X D) (S : FiveSettledSinks X D X' D' v) (h : D v ≤ 1 / 6) : D' v ≤ 5 / 18 := by
  obtain ⟨k, kx, kd⟩ := S.ex
  linarith [S.all k kx kd, fiveSettled_half (O.disc k)]

/-- Who is in the column of a robot of the circle after the round was there before, and rested. -/
theorem fiveSettled_stay (M : ∀ v, FiveSettledMv X D X' D' v) (hr : FiveSettledRim X D r) (h : X' v = X' r) : X v = X r ∧ X' v = X v ∧ D' v = D v := by
  have a := fiveSettled_rests (M r) hr
  have b := fiveSettled_sep ((fiveSettled_short (M v) hr).imp_left And.left) (Or.inl a.1) h
  exact ⟨b, (fiveSettled_short (M v) hr).resolve_right fun s => s.ne (h.trans (a.1.trans b.symm))⟩

theorem fiveSettled_soft (O : FiveSettledOk X D) (I : FiveSettledInv X D) (M : ∀ v, FiveSettledMv X D X' D' v) (N' : ∀ v, ¬ FiveSettledRim X' D' v) :
    FiveSettledSoft X' D' := by
  have N : ∀ v, ¬ FiveSettledRim X D v := fun v => fiveSettled_back (M v) (N' v)
  have key : ∀ u k w, X u < X k → X k < X w → X w - X u < 1 / 3 → D u ≤ 1 / 6 → D w ≤ 1 / 6 → D k ≤ 1 / 3 → 3 * D u ^ 2 < X u → 3 * D w ^ 2 < 1 - X w →
      FiveSettledSoft X' D' := by
    intro u k w a1 a2 a3 a4 a5 a6 a7 a8
    obtain ⟨ru, rw', x1, x2, dk, -⟩ := fiveSettled_row M a1 a2 a3 a4 a6
    obtain ⟨u1, u2⟩ := ru.resolve_right fun h => N' u h.1
    obtain ⟨w1, w2⟩ := rw'.resolve_right fun h => N' w h.1
    refine Or.inr ⟨u, k, w, ?_⟩
    rw [u1, u2, w1, w2]
    exact ⟨x1, x2, a3, a4, a5, dk (N' k), a7, a8⟩
  rcases I.none N with ⟨h1, h2⟩ | ⟨u, k, w, a1, a2, a3, a4, a5, a6, a7, a8⟩
  swap
  · exact key u k w a1 a2 a3 a4 a5 a6 a7 a8
  rcases fiveSettled_sort X with ⟨a, b, ab, e⟩ | ⟨u, k, w, a1, a2⟩
  swap
  · exact key u k w a1 a2 (by linarith [h2 w u]) (h1 u).1 (h1 w).1 (by linarith [(h1 k).1]) (h1 u).2.1 (h1 w).2.2
  have F := fiveSettled_shared O h1 M ab e
  have h3 := fun v => (F v).2.1 (N' v)
  have mv := fun v => (F v).2.2 (N' v)
  have st : ∀ v, |X' v - X v| < 1 / 6 := fun v => by
    rcases (F v).1 with h | h
    · rw [h, sub_self, abs_zero]; norm_num
    · linarith [h.left, h.right]
  have tri : ∀ v t, |X' v - X' t| ≤ |X' v - X v| + |X v - X t| + |X' t - X t| := fun v t => by
    have := abs_sub_le (X' v) (X v) (X' t)
    have h' := abs_sub_le (X v) (X t) (X' t)
    rw [abs_sub_comm (X t) (X' t)] at h'
    linarith
  have q4 : ∀ v t, |X v - X t| ≤ 1 / 4 := fun v t => abs_le.2 ⟨by linarith [h2 t v], h2 v t⟩
  have z : ∀ {x y : ℝ}, x = y → |x - y| = 0 := fun h => by rw [h, sub_self, abs_zero]
  have Q : ∀ i j, |X' i - X' j| < 1 / 3 := fun i j => by
    by_cases h : X i = X j
    · linarith [tri i j, z h, st i, st j]
    · have s1 := fiveSettled_step (F i).1 h
      have s2 := fiveSettled_step (F j).1 (Ne.symm h)
      rw [abs_sub_comm (X j) (X i)] at s2
      have ij : i ≠ j := fun e => h (by rw [e])
      obtain ⟨m, mi, mj⟩ := fiveSettled_other i j
      have : X' i = X i ∨ X' j = X j := by
        rcases mv i with r | ⟨y, yi, r, -⟩
        · exact Or.inl r
        rcases mv j with r' | ⟨y', yj, r', -⟩
        · exact Or.inr r'
        exfalso
        rcases fiveSettled_third i j m y ij mi.symm mj.symm with q | q | q
        · exact yi q
        · rw [q] at r; exact h r.symm
        · rcases fiveSettled_third i j m y' ij mi.symm mj.symm with q' | q' | q'
          · rw [q'] at r'; exact h r'
          · exact yj q'
          · rw [q] at r; rw [q'] at r'; exact h (r.symm.trans r')
      rcases this with r | r <;> linarith [tri i j, q4 i j, z r]
  rcases fiveSettled_sort X' with ⟨a', b', ab', e'⟩ | ⟨u, k, w, b1, b2⟩
  swap
  · exact Or.inr ⟨u, k, w, b1, b2, lt_of_le_of_lt (le_abs_self _) (Q w u), (h3 u).1, (h3 w).1, by linarith [(h3 k).1], (h3 u).2.1, (h3 w).2.2⟩
  refine Or.inl ⟨h3, ?_⟩
  have e1 := fiveSettled_sep (F a').1 (F b').1 e'
  obtain ⟨c, ca, cb⟩ := fiveSettled_other a' b'
  have H : |X' c - X' a'| ≤ 1 / 4 := by
    by_cases h : X c = X a'
    · obtain ⟨y, hy⟩ := Finite.exists_max D
      have ry : X' y = X y := (mv y).resolve_right fun ⟨t, _, _, h'⟩ => absurd (hy t) h'.not_ge
      rcases fiveSettled_third a' b' c y ab' ca.symm cb.symm with q | q | q <;> rw [q] at ry
      · rw [ry, ← h]; linarith [st c]
      · rw [e', ry, ← e1, ← h]; linarith [st c]
      · rw [ry, h, abs_sub_comm]; linarith [st a']
    · have rc : X' c = X c := (mv c).resolve_right fun ⟨t, tc, ht, _⟩ => by
        rcases fiveSettled_third a' b' c t ab' ca.symm cb.symm with q | q | q
        · rw [q] at ht; exact h ht.symm
        · rw [q] at ht; exact h (ht.symm.trans e1.symm)
        · exact tc q
      have ra : X' a' = X a' := by
        rcases mv a' with r | ⟨t, ta, ht, dt⟩
        · exact r
        rcases mv b' with r | ⟨t', tb, ht', dt'⟩
        · rw [e', r, e1]
        exfalso
        have q : t = b' := by
          rcases fiveSettled_third a' b' c t ab' ca.symm cb.symm with q | q | q
          · exact absurd q ta
          · exact q
          · rw [q] at ht; exact absurd ht h
        have q' : t' = a' := by
          rcases fiveSettled_third a' b' c t' ab' ca.symm cb.symm with q | q | q
          · exact q
          · exact absurd q tb
          · rw [q] at ht'; exact absurd (ht'.trans e1.symm) h
        rw [q] at dt; rw [q'] at dt'
        exact lt_asymm dt dt'
      rw [rc, ra]; exact q4 c a'
  obtain ⟨H1, H2⟩ := abs_le.1 H
  intro i j
  rcases fiveSettled_third a' b' c i ab' ca.symm cb.symm with q | q | q <;> rcases fiveSettled_third a' b' c j ab' ca.symm cb.symm with q' | q' | q' <;>
    rw [q, q'] <;> linarith

/-- Two robots in one column, away from the robot of the circle: if they are in one column after the round, both rested. -/
theorem fiveSettled_mates (M : ∀ v, FiveSettledMv X D X' D' v) (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m) (hj : ¬ FiveSettledRim X' D' j)
    (rm : FiveSettledRim X D m) (e0 : X i = X j) (cm : X i ≠ X m) (lt : D i < D j) (e : X' i = X' j) : (X' i = X i ∧ D' i = D i) ∧ X' j = X j ∧ D' j = D j := by
  have rj : X' j = X j ∧ D' j = D j := by
    rcases fiveSettled_quiet (M j) hj rm im ij.symm jm with h | S | F
    · exact h
    · rcases fiveSettled_which S ij.symm jm im with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h lt.not_gt
      · exact absurd (e0.trans h.symm) cm
    · exact absurd e0 F.2.2.2.1
  refine ⟨(fiveSettled_short (M i) rm).resolve_right fun s => s.ne ?_, rj⟩
  rw [e, rj.1, e0]

theorem fiveSettled_side (hi : X' i = X i ∨ FiveSettledShort X X' i) (hj : X' j = X j ∨ FiveSettledShort X X' j) (e : X i = X j) (ne : X i ≠ X m)
    (o1 : X' i < X m) (o2 : X m < X' j) : False := by
  have a := fiveSettled_step hi ne
  have b := fiveSettled_step hj (fun h => ne (e.trans h))
  rw [← e] at b
  rcases lt_or_gt_of_ne ne with h | h
  · rw [abs_of_neg (show X i - X m < 0 by linarith)] at b
    linarith [le_abs_self (X' j - X i)]
  · rw [abs_of_pos (show 0 < X i - X m by linarith)] at a
    linarith [neg_abs_le (X' i - X i)]

theorem fiveSettled_sq {d : ℝ} (d0 : 0 < d) (h : d ≤ 5 / 18) : 3 * d ^ 2 < 1 / 3 := by
  have := pow_le_pow_left₀ d0.le h 2
  linarith

/-- One robot was on the circle and rests. -/
theorem fiveSettled_one (O : FiveSettledOk X D) (I : FiveSettledInv X D) (M : ∀ v, FiveSettledMv X D X' D' v) (O' : FiveSettledOk X' D')
    (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m) (hi : ¬ FiveSettledRim X' D' i) (hj : ¬ FiveSettledRim X' D' j) (rm : FiveSettledRim X D m) :
    FiveSettledOne X' D' i j m := by
  obtain ⟨xm, dm⟩ := fiveSettled_rests (M m) rm
  have ni := fiveSettled_back (M i) hi
  have nj := fiveSettled_back (M j) hj
  have J := I.one i j m ij im jm ni nj rm
  have K := I.one j i m ij.symm jm im nj ni rm
  have Qi := fiveSettled_quiet (M i) hi rm jm ij im
  have Qj := fiveSettled_quiet (M j) hj rm im ij.symm jm
  have si := (fiveSettled_short (M i) rm).imp_left And.left
  have sj := (fiveSettled_short (M j) rm).imp_left And.left
  refine ⟨fun e => ?_, fun e lt => ?_, fun n1 n2 n3 e => ?_, fun t t0 t1 e1 e2 e3 e4 => ?_⟩
  · obtain ⟨cj, xj, dj⟩ := fiveSettled_stay M rm e
    rcases Qi with ⟨xi, di⟩ | S | F
    · rw [xi, di, dj, xj, xm]; exact J.col cj
    · have cim : X i = X m := by
        rcases fiveSettled_which S ij im jm with ⟨h, -⟩ | ⟨h, -⟩
        · exact h.symm.trans cj
        · exact h.symm
      have a := (J.col cj).2.2.1 (cim.trans cj.symm)
      have b := (K.col cim).2.2.1 (cj.trans cim.symm)
      have d := fiveSettled_sunk O S b
      have q := fiveSettled_sq (O'.dep i) d
      refine ⟨by linarith, Or.inl (by linarith), fun _ => by linarith, fun h => ?_, fun h => ?_⟩
      · rcases S.c1 with c | c <;> linarith
      · rcases S.c2 with c | c <;> linarith
    · exact absurd cj F.2.2.2.2.2
  · have e0 := fiveSettled_sep si sj e
    by_cases cm : X i = X m
    · have a := (J.col (e0.symm.trans cm)).2.2.1 e0
      have b := (K.col cm).2.2.1 e0.symm
      constructor
      · rcases Qj with ⟨xj, dj⟩ | S | F
        · linarith
        · rcases fiveSettled_ne O e0 ij with l0 | l0
          · rcases Qi with ⟨xi, di⟩ | S' | F
            · exact absurd (e.symm.trans (xi.trans e0)) S.s.ne
            · linarith [S'.all j e0.symm l0, S.dn]
            · exact absurd e0.symm F.2.2.2.1
          · linarith [S.all i e0 l0]
        · exact absurd e0 F.2.2.2.1
      · rcases Qi with ⟨xi, di⟩ | S | F
        · linarith
        · exact fiveSettled_sunk O S b
        · exact absurd e0.symm F.2.2.2.1
    · rcases fiveSettled_ne O e0 ij with l0 | l0
      · obtain ⟨⟨-, di⟩, -, dj⟩ := fiveSettled_mates M ij im jm hj rm e0 cm l0 e
        linarith
      · obtain ⟨⟨-, dj⟩, -, di⟩ := fiveSettled_mates M ij.symm jm im hi rm e0.symm (fun h => cm (e0.trans h)) l0 e.symm
        rw [di, dj]; exact J.same e0 l0
  · rw [dm] at e
    rcases Qj with ⟨xj, dj⟩ | S | F
    · have ej : D j = D m := dj.symm.trans e
      have c3 : X j ≠ X m := fun h => jm (O.inj _ _ h ej)
      rw [dj]
      by_cases c1 : X i = X j
      · rcases fiveSettled_ne O c1 ij with l0 | l0
        · exact Or.inl (by linarith [(K.same c1.symm l0).2])
        · exact Or.inl (by linarith [(J.same c1 l0).1])
      by_cases c2 : X i = X m
      · exact Or.inl (K.col c2).1
      rcases J.level c1 c2 c3 ej with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      rcases Qi with ⟨xi, di⟩ | S | F
      · rw [xi, di, xm]; exact Or.inr ⟨h1, h2, h3⟩
      · rcases fiveSettled_which S ij im jm with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h.symm c1
        · exact absurd h.symm c2
      · exact Or.inl (by linarith [F.2.1])
    · rcases fiveSettled_which S ij.symm jm im with ⟨h, l0⟩ | ⟨h, l0⟩
      · exact Or.inl (by linarith [S.all i h l0, (J.same h l0).2])
      · linarith [S.all m h l0]
    · linarith [F.1, F.2.2.1]
  · rw [xm] at e1 e3
    rw [dm] at e2 e4
    have tx := mul_pos t0 (O.pos m)
    have ty := mul_pos t0 (sub_pos.2 (O.lt m))
    have td := mul_pos t0 (O.dep m)
    have o1 : X' i < X m := by linarith
    have o2 : X m < X' j := by linarith
    have lv : D' i < D m := by linarith
    have lj : D' j < D m := by linarith
    have L := fiveSettled_homL (O.pos m) t1 rm e1 e2
    have R := fiveSettled_homR (O.lt m) t1 rm e3 e4
    by_cases c1 : X i = X j
    · by_cases c2 : X i = X m
      swap
      · exact fiveSettled_side si sj c1 c2 o1 o2
      have a := (J.col (c1.symm.trans c2)).2.2.1 c1
      have b := (K.col c2).2.2.1 c1.symm
      rcases Qi with ⟨xi, -⟩ | S | F
      · linarith
      swap
      · exact F.2.2.2.1 c1.symm
      rcases Qj with ⟨xj, -⟩ | S' | F
      · linarith
      swap
      · exact F.2.2.2.1 c1
      have x1 : 1 / 3 ≤ X' i := S.c1.resolve_left fun h => by linarith
      have x2 : X' j ≤ 2 / 3 := S'.c2.resolve_left fun h => by linarith
      have L' := L (by linarith [fiveSettled_sq (O'.dep i) (fiveSettled_sunk O S b)])
      have R' := R (by linarith [fiveSettled_sq (O'.dep j) (fiveSettled_sunk O S' a)])
      linarith
    rcases Qi with ⟨xi, di⟩ | S | F
    · rcases Qj with ⟨xj, dj⟩ | S | F
      · rw [xi] at e1; rw [di] at e2; rw [xj] at e3; rw [dj] at e4
        exact J.hom t t0 t1 e1 e2 e3 e4
      · rcases fiveSettled_which S ij.symm jm im with ⟨h, -⟩ | ⟨h, -⟩
        · exact c1 h
        have x2 : X' j ≤ 2 / 3 := S.c2.resolve_left fun h => by linarith
        have L' := L (by rw [xi, di]; exact (J.col h.symm).2.2.2.1 (by linarith))
        linarith
      · linarith [F.1, F.2.2.1]
    · rcases fiveSettled_which S ij im jm with ⟨h, -⟩ | ⟨h, -⟩
      · exact c1 h.symm
      have x1 : 1 / 3 ≤ X' i := S.c1.resolve_left fun h => by linarith
      rcases Qj with ⟨xj, dj⟩ | S' | F
      · have R' := R (by rw [xj, dj]; exact (K.col h.symm).2.2.2.2 (by linarith))
        linarith
      · rcases fiveSettled_which S' ij.symm jm im with ⟨h', -⟩ | ⟨h', -⟩
        · exact c1 h'
        · exact c1 (h.symm.trans h')
      · exact F.2.2.2.2.2 h.symm
    · linarith [F.1, F.2.2.1]

/-- One robot `r` was on the circle and rests, and `o` comes to it. -/
theorem fiveSettled_come {o : Fin 3} (O : FiveSettledOk X D) (I : FiveSettledInv X D) (M : ∀ v, FiveSettledMv X D X' D' v)
    (oj : o ≠ j) (or' : o ≠ r) (jr : j ≠ r) (rr : FiveSettledRim X D r) (no : ¬ FiveSettledRim X D o) (ho : FiveSettledRim X' D' o) (hj : ¬ FiveSettledRim X' D' j) :
    (X' j = X' r → D' j ≤ 1 / 3 ∧ (D' o = D' r → D' j ≤ 1 / 4 ∨ 2 / 5 < D' r)) ∧
    (X' j = X' o → D' j ≤ 1 / 3 ∧ (D' r = D' o → D' j ≤ 1 / 4 ∨ 2 / 5 < D' o)) ∧
    (X' j ≠ X' r → X' j ≠ X' o → D' o = D' r → D' j = D' r → D' j ≤ 1 / 3) := by
  obtain ⟨xr, dr⟩ := fiveSettled_rests (M r) rr
  have nj := fiveSettled_back (M j) hj
  have J := I.one o j r oj or' jr no nj rr
  have K := I.one j o r oj.symm jr or' nj no rr
  have Qj := fiveSettled_quiet (M j) hj rr or' oj.symm jr
  have sj := (fiveSettled_short (M j) rr).imp_left And.left
  have mo : FiveSettledShort X X' o := (fiveSettled_short (M o) rr).resolve_left fun ⟨a, b⟩ => no (by
    unfold FiveSettledRim at ho ⊢; rwa [a, b] at ho)
  have W : |X o - X r| ≤ 4 / 9 → X o ≠ X r → D' o = D r → 2 / 5 < D r := fun h ne e => by
    have s1 := fiveSettled_step (Or.inr mo) ne
    have s2 := abs_sub_le (X' o) (X o) (X r)
    refine fiveSettled_far (x := X r) (y := X' o) (O.dep r) rr (by rw [← e]; exact ho) (fun h' => ne ?_) (by linarith)
    exact fiveSettled_sep (Or.inr mo) (Or.inl xr) (h'.symm.trans xr.symm)
  refine ⟨fun e => ?_, fun e => ?_, fun n1 n2 e1 e2 => ?_⟩
  · obtain ⟨cj, xj, dj⟩ := fiveSettled_stay M rr e
    rcases (J.col cj).2.1 with h | ⟨h, h4⟩
    · exact ⟨by linarith, fun _ => Or.inl (by linarith)⟩
    · refine ⟨by linarith, fun eo => ?_⟩
      by_cases c : X o = X r
      · exact Or.inl (by linarith [(J.col cj).2.2.1 (c.trans cj.symm)])
      · exact Or.inr (by rw [dr]; exact W h4 c (eo.trans dr))
  · have e0 := fiveSettled_sep sj (Or.inr mo) e
    by_cases c : X j = X r
    · have a := (J.col c).2.2.1 e0.symm
      have b := (K.col (e0.symm.trans c)).2.2.1 e0
      rcases Qj with ⟨xj, dj⟩ | S | F
      · exact ⟨by linarith, fun _ => Or.inl (by linarith)⟩
      · refine ⟨by linarith [fiveSettled_sunk O S a], fun er => ?_⟩
        rcases fiveSettled_which S oj.symm jr or' with ⟨h, l0⟩ | ⟨h, l0⟩
        · exact Or.inl (by linarith [S.all o h l0])
        · rcases le_or_gt (D r) (2 / 5) with q | q
          · exact Or.inl (by linarith [S.all r h l0])
          · exact Or.inr (by rw [← er, dr]; exact q)
      · exact absurd e0.symm F.2.2.2.1
    · rcases fiveSettled_ne O e0 oj.symm with l0 | l0
      · obtain ⟨a, b⟩ := J.same e0.symm l0
        have : D' j ≤ 1 / 4 := by
          rcases Qj with ⟨xj, dj⟩ | S | F
          · linarith
          · linarith [S.all o e0.symm l0]
          · exact absurd e0.symm F.2.2.2.1
        exact ⟨by linarith, fun _ => Or.inl this⟩
      · exfalso
        rcases Qj with ⟨xj, dj⟩ | S | F
        · exact mo.ne (e.symm.trans (xj.trans e0))
        · rcases fiveSettled_which S oj.symm jr or' with ⟨-, h⟩ | ⟨h, -⟩
          · exact lt_asymm h l0
          · exact c h.symm
        · exact F.2.2.2.1 e0.symm
  · rw [dr] at e1 e2
    rcases Qj with ⟨xj, dj⟩ | S | F
    · have ej : D j = D r := dj.symm.trans e2
      have c3 : X j ≠ X r := fun h => jr (O.inj _ _ h ej)
      rw [dj]
      by_cases c1 : X o = X j
      · rcases fiveSettled_ne O c1 oj with l0 | l0
        · linarith [(K.same c1.symm l0).2]
        · linarith [(J.same c1 l0).1]
      by_cases c2 : X o = X r
      · exact (K.col c2).1
      rcases J.level c1 c2 c3 ej with h | ⟨h1, h2, -⟩
      · exact h
      · linarith [W h2 c2 e1]
    · rcases fiveSettled_which S oj.symm jr or' with ⟨h, l0⟩ | ⟨h, l0⟩
      · linarith [S.all o h l0, (J.same h l0).2]
      · linarith [S.all r h l0]
    · linarith [F.1, F.2.2.1]

/-- **The invariant holds after every round.** -/
theorem fiveSettled_keep (O : FiveSettledOk X D) (I : FiveSettledInv X D) (M : ∀ v, FiveSettledMv X D X' D' v) (O' : FiveSettledOk X' D') : FiveSettledInv X' D' := by
  have B := fun v => fiveSettled_back (M v)
  refine ⟨fiveSettled_soft O I M, fun i j m ij im jm hi hj hm => ?_, fun i j m ij im jm hi hj hm => ?_⟩
  · by_cases rm : FiveSettledRim X D m
    · exact fiveSettled_one O I M O' ij im jm hi hj rm
    have F := fiveSettled_first O I (fiveSettled_all ij im jm (B i hi) (B j hj) rm) M O'
    exact ⟨fun e => ⟨F.deep i hi, Or.inr ⟨F.deep j hj, F.dist i m⟩, fun h => F.same j i ij.symm h.symm hj hi, F.side i j m ij im jm hi hj e⟩,
      fun e _ => ⟨F.same j i ij.symm e.symm hj hi, (F.same i j ij e hi hj).trans (by norm_num)⟩, fun _ _ _ _ => Or.inl (F.deep j hj),
      F.hom i j m ij im jm hi hj hm⟩
  · have nj := B j hj
    by_cases ri : FiveSettledRim X D i <;> by_cases rm : FiveSettledRim X D m
    · obtain ⟨xi, di⟩ := fiveSettled_rests (M i) ri
      obtain ⟨xm, dm⟩ := fiveSettled_rests (M m) rm
      have J := I.two i j m ij im jm ri nj rm
      refine ⟨fun e => ?_, fun n1 n2 e1 e2 => ?_⟩
      · obtain ⟨cj, xj, dj⟩ := fiveSettled_stay M rm e
        rw [dj, di, dm]; exact J.col cj
      · rcases fiveSettled_quiet (M j) hj rm im ij.symm jm with ⟨xj, dj⟩ | S | F
        · rw [xj, xm] at n1; rw [xj, xi] at n2; rw [di, dm] at e1; rw [dj, dm] at e2; rw [dj]
          exact J.level n1 n2 e1 e2
        · rcases fiveSettled_which S ij.symm jm im with ⟨h, l0⟩ | ⟨h, l0⟩
          · linarith [S.all i h l0]
          · linarith [S.all m h l0]
        · linarith [F.1, F.2.2.1]
    · obtain ⟨-, h2, h3⟩ := fiveSettled_come O I M jm.symm im.symm ij.symm ri rm hm hj
      exact ⟨h2, fun n1 n2 e1 e2 => h3 n2 n1 e1.symm (e2.trans e1.symm)⟩
    · obtain ⟨h1, -, h3⟩ := fiveSettled_come O I M ij im jm rm ri hi hj
      exact ⟨h1, h3⟩
    · have F := fiveSettled_first O I (fiveSettled_all ij im jm ri nj rm) M O'
      refine ⟨fun _ => ⟨F.deep j hj, fun e => Or.inr ?_⟩, fun _ _ _ _ => F.deep j hj⟩
      refine fiveSettled_far (x := X' m) (y := X' i) (O'.dep m) hm (by rw [← e]; exact hi) (fun h => im (O'.inj _ _ h.symm e)) ?_
      linarith [F.dist i m]

/-- **One round**: everybody lands in the disc, below the ends, and the invariant holds again. -/
theorem fiveSettled_round (O : FiveSettledOk X D) (I : FiveSettledInv X D) (M : ∀ v, FiveSettledMv X D X' D' v) (d0 : ∀ v, 0 < D' v)
    (inj : ∀ i j, X' i = X' j → D' i = D' j → i = j) : FiveSettledOk X' D' ∧ FiveSettledInv X' D' := by
  have L := fun v => fiveSettled_land O I (M v) (d0 v)
  have O' : FiveSettledOk X' D' := ⟨fun v => (L v).1, fun v => (L v).2.1, d0, fun v => (L v).2.2, inj⟩
  exact ⟨O', fiveSettled_keep O I M O'⟩

/-- **The start**: nobody on the circle, all shallow and close to each other. -/
theorem fiveSettled_start (h : ∀ j, D j ≤ 1 / 6 ∧ 3 * D j ^ 2 < X j ∧ 3 * D j ^ 2 < 1 - X j) (h' : ∀ i j, X i - X j ≤ 1 / 4) : FiveSettledInv X D := by
  have N : ∀ j, ¬ FiveSettledRim X D j := fun j r => by
    unfold FiveSettledRim at r
    obtain ⟨-, a, b⟩ := h j
    have x0 : 0 < X j := by nlinarith [sq_nonneg (D j)]
    have x1 : 0 < 1 - X j := by nlinarith [sq_nonneg (D j)]
    rw [r] at a b
    have a' : 3 * (1 - X j) < 1 := by
      by_contra hh; nlinarith [mul_nonneg x0.le (sub_nonneg.2 (not_lt.1 hh))]
    have b' : 3 * X j < 1 := by
      by_contra hh; nlinarith [mul_nonneg x1.le (sub_nonneg.2 (not_lt.1 hh))]
    linarith
  exact ⟨fun _ => Or.inl ⟨h, h'⟩, fun i j m _ _ _ _ _ r => absurd r (N m), fun i j m _ _ _ r _ _ => absurd r (N i)⟩

end Three

end

end MobilityMatters.Survey.Separation.Opaque.FiveSettled
