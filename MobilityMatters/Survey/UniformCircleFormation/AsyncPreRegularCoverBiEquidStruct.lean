module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular case (c): the polar structure of `S`

Source: [Flocchini2017Uniform] (arXiv version), §4.1 (angle sequences, Biangular sets) and
Thm 5.2.19 case (c) p. 46. Subtask of #1288 (#1128, #1108).

In case (c) the points of `S` on `SEC` are one strong class `A = strongClass S e`. A Biangular set
has clockwise angle sequence `a, b, a, b, ...` (period 2), so `A` is every other point in the
cyclic order, the consecutive points of `A` are `a + b = 2π/m` apart (`|S| = 2m`), and every
other point lies at the angle `α` (`0 < α < 2π/m`) after a point of `A`, strictly inside `SEC`.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 Biangular sets, Thm 5.2.19 case (c) p. 46 | `bce_struct` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- For a set `S` that is not Co-radial, the first `|S|` points of the clockwise sequence from
`e ∈ S` are all of `S`: `cwSeq S e` is injective on `range |S|` (by `fc_seq_rank`) and stays in
`S`. Used to turn a statement about every point of `S` into one about the indices of `cwSeq`. -/
theorem bce_cycle_image {S : Finset P} (hC : ¬ IsCoRadial S) {e : P} (he : e ∈ S) :
    (Finset.range S.card).image (cwSeq S e) = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact fc_seq_mem he i
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h := fc_seq_rank hC he i hi
    rw [hij, fc_seq_rank hC he j hj] at h
    exact h.symm

/-- Two points with the same clockwise angle sequence have the same `i`-th angle
`theta S (cwSeq · i) (cwSeq · (i + 1))`, for `i < |S|`: entry `i` of the equal lists. -/
theorem bce_word_entry {S : Finset P} {x y : P} (h : alphaSeq S x = alphaSeq S y)
    {i : ℕ} (hi : i < S.card) :
    theta S (cwSeq S x i) (cwSeq S x (i + 1)) =
      theta S (cwSeq S y i) (cwSeq S y (i + 1)) := by
  have h' := congrArg (fun L : List ℝ => L[i]?) h
  simpa [alphaSeq, List.getElem?_ofFn, hi] using h'

/-- The clockwise sequence started at the clockwise successor `cwNext S x` is the sequence from
`x` shifted by one step. -/
theorem bce_seq_from_next (S : Finset P) (x : P) (i : ℕ) :
    cwSeq S (cwNext S x) i = cwSeq S x (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fc_seq_succ S (cwNext S x) i, fc_seq_succ S x (i + 1), ih]

/-- In a set that is not Co-radial, equal clockwise angle sequences at `x` and `y` give equal
sequences at their clockwise successors: the shifted word is the old word rotated by one place,
the last entry closing up through `fc_seq_card`. This drives the induction along `cwSeq` in
`bce_word_structure`. -/
theorem bce_word_step {S : Finset P} (hC : ¬ IsCoRadial S) {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) (h : alphaSeq S x = alphaSeq S y) :
    alphaSeq S (cwNext S x) = alphaSeq S (cwNext S y) := by
  apply List.ext_getElem
  · simp [alphaSeq]
  · intro i hi hj
    have hlt : i < S.card := by simpa [alphaSeq] using hi
    simp only [alphaSeq, List.getElem_ofFn, bce_seq_from_next]
    by_cases hi' : i + 1 < S.card
    · exact bce_word_entry h hi'
    · have heq : i + 1 = S.card := by omega
      rw [heq, fc_seq_succ S x S.card, fc_seq_succ S y S.card,
        fc_seq_card hC hx, fc_seq_card hC hy]
      exact bce_word_entry h (i := 0) (Finset.card_pos.2 ⟨x, hx⟩)

/-- §4.1, Biangular sets: if `S` is Biangular and not Co-radial, then `|S| = 2m`, the angle
sequences at `e` and at `cwNext S e` differ, and along the clockwise sequence from `e` the angle
sequence alternates between these two, by parity of the index. The proof propagates equalities
with `bce_word_step`, uses that `S` has exactly two angle sequences and that the sequence closes
up after `|S|` steps (an odd `|S|` would force the two to coincide). -/
theorem bce_word_structure {S : Finset P} (hC : ¬ IsCoRadial S) (hB : IsBiangular S)
    {e : P} (he : e ∈ S) :
    ∃ m : ℕ, S.card = 2 * m ∧ alphaSeq S e ≠ alphaSeq S (cwNext S e) ∧
      ∀ i : ℕ, alphaSeq S (cwSeq S e i) =
        if i % 2 = 0 then alphaSeq S e else alphaSeq S (cwNext S e) := by
  let A : ℕ → List ℝ := fun i => alphaSeq S (cwSeq S e i)
  have hper : (S.image (alphaSeq S)).card = 2 := hB
  have hmem (i : ℕ) : A i ∈ S.image (alphaSeq S) :=
    Finset.mem_image_of_mem _ (fc_seq_mem he i)
  have hforward (i j : ℕ) (h : A i = A j) : A (i + 1) = A (j + 1) := by
    simpa only [A, fc_seq_succ] using
      bce_word_step hC (fc_seq_mem he i) (fc_seq_mem he j) h
  have hcycle : A S.card = A 0 := by
    change alphaSeq S (cwSeq S e S.card) = alphaSeq S e
    rw [fc_seq_card hC he]
  have h01 : A 0 ≠ A 1 := by
    intro h
    have hall (i : ℕ) : A i = A 0 := by
      induction i with
      | zero => rfl
      | succ i ih => exact (hforward i 0 ih).trans h.symm
    have hsingle : S.image (alphaSeq S) = {A 0} := by
      ext L
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← bce_cycle_image hC he] at hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
        exact hall i
      · rintro rfl
        exact ⟨e, he, rfl⟩
    rw [hsingle] at hper
    simp at hper
  have hset : ({A 0, A 1} : Finset (List ℝ)) = S.image (alphaSeq S) := by
    apply Finset.eq_of_subset_of_card_le
    · intro L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact hmem 0
      · exact hmem 1
    · have htwo : ({A 0, A 1} : Finset (List ℝ)).card = 2 :=
        Finset.card_eq_two.2 ⟨A 0, A 1, h01, rfl⟩
      rw [hper, htwo]
  have h20 : A 2 = A 0 := by
    have h2 := hmem 2
    rw [← hset] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h
    · exact h
    · exfalso
      have hfixed (i : ℕ) : A (i + 1) = A 1 := by
        induction i with
        | zero => rfl
        | succ i ih => exact (hforward (i + 1) 1 ih).trans h
      have hlast := hfixed (S.card - 1)
      have hpos := Finset.card_pos.2 ⟨e, he⟩
      rw [show S.card - 1 + 1 = S.card by omega, hcycle] at hlast
      exact h01 hlast
  have halt (i : ℕ) : A (2 * i) = A 0 ∧ A (2 * i + 1) = A 1 := by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      have hEven : A (2 * (i + 1)) = A 0 := by
        rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
        exact (hforward (2 * i + 1) 1 ih.2).trans h20
      exact ⟨hEven, hforward (2 * (i + 1)) 0 hEven⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = 2 * m := by
    obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' S.card
    · exact ⟨i, by omega⟩
    · exfalso
      have h := hcycle
      rw [show S.card = 2 * i + 1 by omega, (halt i).2] at h
      exact h01 h.symm
  refine ⟨m, hm, h01, ?_⟩
  intro i
  change A i = if i % 2 = 0 then A 0 else A 1
  by_cases hi : i % 2 = 0
  · rw [if_pos hi, show i = 2 * (i / 2) by omega]
    exact (halt (i / 2)).1
  · rw [if_neg hi, show i = 2 * (i / 2) + 1 by omega]
    exact (halt (i / 2)).2

/-- For `n > 5`, every index `i` has two further indices `j`, `k` below `n`, all three distinct
and of the same parity as `i`. Used in `bce_clockwise_gaps` to bound a gap by `π`. -/
theorem bce_same_parity_indices {n : ℕ} (hn : 5 < n) (i : ℕ) :
    ∃ j k : ℕ, j < n ∧ k < n ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      j % 2 = i % 2 ∧ k % 2 = i % 2 := by
  let r := i % 2
  have hr : r = i % 2 := rfl
  by_cases h₀ : i = r
  · exact ⟨r + 2, r + 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h₄ : i = r + 4
    · exact ⟨r, r + 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨r, r + 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Three values at distinct indices below `n` of a nonnegative sequence sum to at most its sum
over `range n`. -/
theorem bce_three_sum_le {w : ℕ → ℝ} (hw : ∀ l, 0 ≤ w l) {n i j k : ℕ}
    (hi : i < n) (hj : j < n) (hk : k < n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    w i + w j + w k ≤ ∑ l ∈ Finset.range n, w l := by
  have hsub : ({i, j, k} : Finset ℕ) ⊆ Finset.range n := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact Finset.mem_range.2 hi
    · exact Finset.mem_range.2 hj
    · exact Finset.mem_range.2 hk
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun l _ _ => hw l)
  have hi' : i ∉ ({j, k} : Finset ℕ) := by simp [hij, hik]
  have hj' : j ∉ ({k} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hjk
  rw [Finset.sum_insert hi', Finset.sum_insert hj', Finset.sum_singleton] at hle
  linarith only [hle]

/-- If `w` alternates `a, b, a, b, ...` on indices below `n`, the sum of its first `2k` values
(`2k ≤ n`) is `k (a + b)`. -/
theorem bce_pair_sum {w : ℕ → ℝ} {a b : ℝ} {n : ℕ}
    (hw : ∀ i < n, w i = if i % 2 = 0 then a else b) (k : ℕ) (hk : 2 * k ≤ n) :
    ∑ l ∈ Finset.range (2 * k), w l = (k : ℝ) * (a + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega),
      hw (2 * k) (by omega), hw (2 * k + 1) (by omega),
      if_pos (by omega), if_neg (by omega)]
    push_cast
    ring

/-- The clockwise gaps of an alternating word: if `|S| = 2m > 5`, `S` is not Co-radial, the
centre is not in `S`, and the angle sequences alternate along `cwSeq S e` (the conclusion of
`bce_word_structure`), then the clockwise gaps `cw c (x i) (x (i + 1))` alternate between two
positive values `a`, `b` with `a + b = 2π/m`. Equal angle sequences give gaps with equal cosines;
every gap is at most `π` (otherwise two more gaps of the same parity would add up to more than
the total `2π`, via `bce_same_parity_indices` and `bce_three_sum_le`), so `cos` is injective on
them; `bce_pair_sum` and `eqc_sum` give `m (a + b) = 2π`. -/
theorem bce_clockwise_gaps {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hc : center S ∉ S) {e : P} (he : e ∈ S) {m : ℕ} (hm : S.card = 2 * m)
    (hword : ∀ i : ℕ, alphaSeq S (cwSeq S e i) =
      if i % 2 = 0 then alphaSeq S e else alphaSeq S (cwNext S e)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 2 * Real.pi / m ∧
      ∀ i < S.card, cw (center S) (cwSeq S e i) (cwSeq S e (i + 1)) =
        if i % 2 = 0 then a else b := by
  let x := cwSeq S e
  let w : ℕ → ℝ := fun i => cw (center S) (x i) (x (i + 1))
  have hx (i : ℕ) : x i ∈ S := fc_seq_mem he i
  have hnext (i : ℕ) : x (i + 1) = cwNext S (x i) := fc_seq_succ S e i
  have hxc (i : ℕ) : x i ≠ center S := fun h => hc (h ▸ hx i)
  have hwpos (i : ℕ) : 0 < w i := by
    have hEr : (S.erase (x i)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hx i)]
      omega
    have hne := Finset.ne_of_mem_erase (fc_next_spec hEr).1
    refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hne ?_)
    rw [← hnext i]
    exact (fc_inj hC (hx i) (hx (i + 1)) h0.symm).symm
  have hcos (i : ℕ) :
      Real.cos (theta S (x i) (x (i + 1))) = Real.cos (w i) :=
    eqc_cos_cw (hxc i) (hxc (i + 1))
  have hcosEq (i j : ℕ) (hij : i % 2 = j % 2) : Real.cos (w i) = Real.cos (w j) := by
    have hA : alphaSeq S (x i) = alphaSeq S (x j) := by
      change alphaSeq S (cwSeq S e i) = alphaSeq S (cwSeq S e j)
      rw [hword i, hword j, hij]
    have hθ := bce_word_entry hA (i := 0) (by omega)
    change theta S (x i) (cwNext S (x i)) = theta S (x j) (cwNext S (x j)) at hθ
    rw [← hnext i, ← hnext j] at hθ
    rw [← hcos i, ← hcos j, hθ]
  have hsum : ∑ l ∈ Finset.range S.card, w l = 2 * Real.pi := eqc_sum hC he (by omega)
  have hwle (i : ℕ) (hi : i < S.card) : w i ≤ Real.pi := by
    by_contra h
    have hbig : Real.pi < w i := lt_of_not_ge h
    have hi₂ : w i < 2 * Real.pi := (fc_cw_mem _ _ _).2
    obtain ⟨j, k, hj, hk, hij, hik, hjk, hjr, hkr⟩ := bce_same_parity_indices h5 i
    have hcmp := bce_three_sum_le (fun l => (hwpos l).le) hi hj hk hij hik hjk
    rw [hsum] at hcmp
    have hrest : 2 * Real.pi - w i ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith only [hi₂], by linarith only [hbig]⟩
    have hjs : w j = 2 * Real.pi - w i := by
      apply Real.injOn_cos ⟨(hwpos j).le, by linarith only [hcmp, hbig, hwpos k]⟩ hrest
      rw [Real.cos_two_pi_sub]
      exact hcosEq j i hjr
    have hks : w k = 2 * Real.pi - w i := by
      apply Real.injOn_cos ⟨(hwpos k).le, by linarith only [hcmp, hbig, hwpos j]⟩ hrest
      rw [Real.cos_two_pi_sub]
      exact hcosEq k i hkr
    linarith only [hcmp, hjs, hks, hi₂]
  let a := w 0
  let b := w 1
  have hform (i : ℕ) (hi : i < S.card) : w i = if i % 2 = 0 then a else b := by
    by_cases hp : i % 2 = 0
    · rw [if_pos hp]
      exact Real.injOn_cos ⟨(hwpos i).le, hwle i hi⟩ ⟨(hwpos 0).le, hwle 0 (by omega)⟩
        (hcosEq i 0 (by omega))
    · rw [if_neg hp]
      exact Real.injOn_cos ⟨(hwpos i).le, hwle i hi⟩ ⟨(hwpos 1).le, hwle 1 (by omega)⟩
        (hcosEq i 1 (by omega))
  have hpairs := bce_pair_sum hform m (by omega)
  rw [← hm, hsum] at hpairs
  refine ⟨a, b, hwpos 0, hwpos 1, ?_, hform⟩
  have hm₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  apply (eq_div_iff hm₀).2
  rw [mul_comm (a + b)]
  exact hpairs.symm

/-- The argument of `x` about `c` is the argument of `e` minus the clockwise angle from `e` to
`x`, up to a multiple of `2π`. -/
theorem bce_arg_from_cw (c e x : P) :
    ∃ k : ℤ, argAt c e - cw c e x = argAt c x - (k : ℝ) * (2 * Real.pi) := by
  let k := toIcoDiv Real.two_pi_pos 0 (argAt c e - argAt c x)
  refine ⟨-k, ?_⟩
  unfold cw
  rw [toIcoMod]
  simp only [zsmul_eq_mul, Int.cast_neg, k]
  ring

/-- A point `x ≠ c` whose angle `argAt c e - cw c e x` equals `φ + 2πj/m` modulo `2π` is the
vertex `j` of the regular `m`-gon about `c` of radius `dist x c` and phase `φ`. This converts the
clockwise positions found in `bce_struct` into `polyVertex` form. -/
theorem bce_vertex_of_cw {c e x : P} (hx : x ≠ c) {φ : ℝ} {m j : ℕ} {t : ℤ}
    (hφ : φ + 2 * Real.pi * j / m =
      argAt c e - cw c e x + (t : ℝ) * (2 * Real.pi)) :
    x = polyVertex c (dist x c) φ m j := by
  obtain ⟨k, hk⟩ := bce_arg_from_cw c e x
  have hangle : φ + 2 * Real.pi * j / m = argAt c x - ((k - t : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hφ, hk, Int.cast_sub]
    ring
  have hz : (⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ : ℂ) ≠ 0 := by
    intro h
    apply hx
    apply sub_eq_zero.1
    apply norm_eq_zero.1
    rw [← eqc_cnorm, h, norm_zero]
  have hcos : Real.cos (argAt c x) = (x - c).ofLp 0 / dist x c := by
    unfold argAt
    rw [Complex.cos_arg hz, eqc_cnorm, ← dist_eq_norm]
  have hsin : Real.sin (argAt c x) = (x - c).ofLp 1 / dist x c := by
    unfold argAt
    rw [Complex.sin_arg, eqc_cnorm, ← dist_eq_norm]
  have hsin_period (u : ℝ) (l : ℤ) :
      Real.sin (u - (l : ℝ) * (2 * Real.pi)) = Real.sin u := by
    rw [← Real.cos_sub_pi_div_two (u - (l : ℝ) * (2 * Real.pi)),
      ← Real.cos_sub_pi_div_two u,
      show u - (l : ℝ) * (2 * Real.pi) - Real.pi / 2 =
        (u - Real.pi / 2) - (l : ℝ) * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  have hd : dist x c ≠ 0 := (dist_pos.2 hx).ne'
  apply sub_left_inj.1
  ext i
  fin_cases i
  · change (x - c).ofLp 0 = (polyVertex c (dist x c) φ m j - c).ofLp 0
    rw [eqc_pv0, hangle, Real.cos_sub_int_mul_two_pi, hcos,
      mul_comm (dist x c), div_mul_cancel₀ _ hd]
  · change (x - c).ofLp 1 = (polyVertex c (dist x c) φ m j - c).ofLp 1
    rw [eqc_pv1, hangle, hsin_period, hsin, mul_comm (dist x c), div_mul_cancel₀ _ hd]

/-- Thm 5.2.19 case (c), p. 46, polar structure: if `|S| > 5`, `S` is Biangular (`ucfClass S = 1`),
neither Co-radial nor Half-disk, the centre is not in `S`, and the points of `S` on `SEC` are the
strong class of `e` (on `SEC`), then `|S| = 2m` and there are a phase `θ0` and an angle
`0 < α < 2π/m` such that the regular `m`-gon of phase `θ0` on `SEC` lies in `S`, every ray of
phase `θ0 + α + 2πj/m` (`j < m`) carries a point of `S` strictly inside `SEC`, and every point of
`S` strictly inside `SEC` lies on one of these rays. Even indices of `cwSeq S e` are on `SEC` and
odd ones inside; `α` is the gap `b` of `bce_clockwise_gaps`. -/
theorem bce_struct {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h1 : ucfClass S = 1) (hH : ¬ IsHalfDisk S) (hc : center S ∉ S) {e : P} (he : e ∈ S)
    (heS : OnSEC S e) (hE : extPts S = strongClass S e) :
    ∃ (m : ℕ) (θ0 α : ℝ), S.card = 2 * m ∧ 0 < α ∧ α < 2 * Real.pi / m ∧
      (∀ j < m, polyVertex (center S) (radius S) θ0 m j ∈ S) ∧
      (∀ j < m, ∃ d : ℝ, 0 < d ∧ d < radius S ∧ polyVertex (center S) d (θ0 + α) m j ∈ S) ∧
      ∀ x ∈ S, dist x (center S) < radius S →
        ∃ (j : ℕ) (d : ℝ), 0 < d ∧ x = polyVertex (center S) d (θ0 + α) m j := by
  have hB : IsBiangular S := by
    by_contra hb
    unfold ucfClass at h1
    rw [if_neg hb] at h1
    split_ifs at h1 <;> omega
  obtain ⟨m, hm, hdiff, hword⟩ := bce_word_structure hC hB he
  obtain ⟨a, b, ha, hb, hab, hgap⟩ := bce_clockwise_gaps h5 hC hc he hm hword
  let c := center S
  let θ0 := argAt c e
  let x := cwSeq S e
  let w : ℕ → ℝ := fun i => cw c (x i) (x (i + 1))
  let g : ℝ := 2 * Real.pi / m
  have hx (i : ℕ) : x i ∈ S := fc_seq_mem he i
  have hxc (i : ℕ) : x i ≠ c := by
    intro h
    have hmem := hx i
    rw [h] at hmem
    exact hc hmem
  have hpos (i : ℕ) : 0 < dist (x i) c := dist_pos.2 (hxc i)
  have hsec (i : ℕ) : OnSEC S (x i) ↔ i % 2 = 0 := by
    have hstrong : x i ∈ strongClass S e ↔ i % 2 = 0 := by
      change x i ∈ S.filter (fun y => alphaSeq S y = alphaSeq S e) ↔ _
      rw [Finset.mem_filter, hword i]
      by_cases hi : i % 2 = 0 <;> simp [hi, hx i, hdiff.symm]
    calc
      OnSEC S (x i) ↔ x i ∈ extPts S := by simp [extPts, hx i]
      _ ↔ i % 2 = 0 := by rw [hE]; exact hstrong
  have hinner (i : ℕ) : dist (x (2 * i + 1)) c < radius S := by
    apply lt_of_le_of_ne ((isSED_center ⟨e, he⟩).1 _ (hx (2 * i + 1)))
    intro h
    have hv := (hsec (2 * i + 1)).1 (show OnSEC S (x (2 * i + 1)) from h)
    omega
  have hw : ∀ i < S.card, w i = if i % 2 = 0 then a else b := hgap
  have hpairs (i : ℕ) (hi : 2 * i ≤ S.card) :
      ∑ l ∈ Finset.range (2 * i), w l = (i : ℝ) * g := by
    rw [bce_pair_sum hw i hi, hab]
  have hpartial (i : ℕ) (hi : i < S.card) :
      cw c e (x i) = ∑ l ∈ Finset.range i, w l := eqc_partial hC he i hi
  have heven_cw (i : ℕ) (hi : i < m) : cw c e (x (2 * i)) = (i : ℝ) * g := by
    rw [hpartial (2 * i) (by omega), hpairs i (by omega)]
  have hodd_cw (i : ℕ) (hi : i < m) : cw c e (x (2 * i + 1)) = (i : ℝ) * g + a := by
    rw [hpartial (2 * i + 1) (by omega), Finset.sum_range_succ, hpairs i (by omega),
      hw (2 * i) (by omega), if_pos (by omega)]
  have hm₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmg : (m : ℝ) * g = 2 * Real.pi := by
    change (m : ℝ) * (2 * Real.pi / m) = 2 * Real.pi
    rw [mul_comm (m : ℝ), div_mul_cancel₀ _ hm₀]
  have hshift (i j : ℕ) (hij : i + j = m) :
      2 * Real.pi * j / m = 2 * Real.pi - (i : ℝ) * g := by
    have hcast : (i : ℝ) + (j : ℝ) = (m : ℝ) := by exact_mod_cast hij
    calc
      _ = (j : ℝ) * g := by dsimp [g]; ring
      _ = _ := by rw [← hmg, ← hcast]; ring
  have hodd_vertex (i : ℕ) (hi : i < m) :
      x (2 * i + 1) =
        polyVertex c (dist (x (2 * i + 1)) c) (θ0 + b) m (m - (i + 1)) := by
    apply bce_vertex_of_cw (e := e) (t := 1) (hxc (2 * i + 1))
    change θ0 + b + 2 * Real.pi * ((m - (i + 1) : ℕ) : ℝ) / m =
      θ0 - cw c e (x (2 * i + 1)) + ((1 : ℤ) : ℝ) * (2 * Real.pi)
    rw [hshift (i + 1) (m - (i + 1)) (by omega), hodd_cw i hi,
      show g = a + b from hab.symm]
    push_cast
    ring
  refine ⟨m, θ0, b, hm, hb, by linarith only [ha, hab], ?_, ?_, ?_⟩
  · intro j hj
    by_cases hj₀ : j = 0
    · subst j
      have hvertex : e = polyVertex c (dist e c) θ0 m 0 := by
        apply bce_vertex_of_cw (e := e) (t := 0) (show e ≠ c from hxc 0)
        simp [θ0, fc_cw_self]
      have hd : dist e c = radius S := heS
      rw [hd] at hvertex
      rw [← hvertex]
      exact he
    · let i := m - j
      have hi : i < m := by dsimp [i]; omega
      have hij : i + j = m := by dsimp [i]; omega
      have hvertex : x (2 * i) = polyVertex c (dist (x (2 * i)) c) θ0 m j := by
        apply bce_vertex_of_cw (e := e) (t := 1) (hxc (2 * i))
        change θ0 + 2 * Real.pi * (j : ℝ) / m =
          θ0 - cw c e (x (2 * i)) + ((1 : ℤ) : ℝ) * (2 * Real.pi)
        rw [hshift i j hij, heven_cw i hi, Int.cast_one]
        ring
      have hd : dist (x (2 * i)) c = radius S := (hsec (2 * i)).2 (by omega)
      rw [hd] at hvertex
      rw [← hvertex]
      exact hx (2 * i)
  · intro j hj
    let i := m - (j + 1)
    have hi : i < m := by dsimp [i]; omega
    have hij : m - (i + 1) = j := by dsimp [i]; omega
    have hvertex := hodd_vertex i hi
    rw [hij] at hvertex
    refine ⟨dist (x (2 * i + 1)) c, hpos (2 * i + 1), hinner i, ?_⟩
    rw [← hvertex]
    exact hx (2 * i + 1)
  · intro y hy hylt
    rw [← bce_cycle_image hC he] at hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    have hklt := Finset.mem_range.1 hk
    have hkodd : k % 2 ≠ 0 := by
      intro h
      have hd : dist (x k) c = radius S := (hsec k).2 h
      exact (ne_of_lt hylt) hd
    let i := k / 2
    have hki : k = 2 * i + 1 := by dsimp [i]; omega
    have hi : i < m := by omega
    refine ⟨m - (i + 1), dist (x (2 * i + 1)) c, hpos (2 * i + 1), ?_⟩
    change x k = _
    rw [hki]
    exact hodd_vertex i hi

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
