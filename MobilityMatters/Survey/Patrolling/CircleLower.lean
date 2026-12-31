module

public import MobilityMatters.Survey.Patrolling.Circle

@[expose] public section

/-!
# The counting lower bound on the circle

[Czyzowicz2011Patrolling, Proposition 2]: on a circle of circumference `L`, robots of
maximum speeds `v₁, …, v_k` have idle time at least `L / (v₁ + ⋯ + v_k)`.

The paper's argument: in a window of length `T` robot `i` covers an arc of length at most
`v_i T`, and the arcs must cover the circle.  The proof here avoids the length of an arc and
counts points instead.  Put `N` points equally spaced on the circle; two of them are at
least the chord `c_N = 2ρ sin(π/N)` apart (`ρ = L/2π`).  A robot of speed `v` that visits
`m` of them in a window of length `T` visits them at `m` times that are pairwise at least
`c_N / v` apart, so `(m - 1) c_N ≤ v T`.  Every point is visited in the window, so
`N c_N ≤ k c_N + T Σ v_i`, and `N c_N → L` as `N → ∞`.

The argument reads only the speed bound and the idle condition, so it holds for robots that
move in either direction (`lb_circle_two_way`), as the paper says.

The bound is attained by the one-robot cyclic strategy of `Circle.lean` (`cyclic_cost_eq`),
which solves every instance of `model_circle` it admits: the lower bound is not vacuous.
-/

noncomputable section

namespace MobilityMatters.Survey.Patrolling.CircleLower

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Techniques.Geometry.UnitCircle
open MobilityMatters.Survey.Patrolling.Models
open MobilityMatters.Survey.Patrolling.Circle
open Classical

/-! ## Separated times in a window -/

/-- `m` reals in `[0, M]`, pairwise at least `δ` apart, have `m δ ≤ δ + M`. -/
lemma card_mul_le_of_separated {δ : ℝ} (hδ : 0 < δ) (A : Finset ℝ) :
    ∀ M : ℝ, 0 ≤ M → (∀ a ∈ A, 0 ≤ a ∧ a ≤ M) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ |a - b|) → (A.card : ℝ) * δ ≤ δ + M := by
  induction A using Finset.induction_on_max with
  | empty =>
    intro M hM _ _
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith
  | insert a s hlt ih =>
    intro M hM hbd hsep
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    have haM := (hbd a (Finset.mem_insert_self a s)).2
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · subst hs
      simp only [Finset.card_empty, Nat.cast_zero, zero_add, one_mul]
      linarith
    · have hya : ∀ y ∈ s, y ≤ a - δ := by
        intro y hy
        have h1 := hsep a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy)
          (ne_of_gt (hlt y hy))
        have h2 : 0 < a - y := sub_pos.mpr (hlt y hy)
        rw [abs_of_pos h2] at h1
        linarith
      have h0x := (hbd x (Finset.mem_insert_of_mem hx)).1
      have hM' : 0 ≤ a - δ := le_trans h0x (hya x hx)
      have := ih (a - δ) hM'
        (fun y hy => ⟨(hbd y (Finset.mem_insert_of_mem hy)).1, hya y hy⟩)
        (fun y hy z hz hyz =>
          hsep y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hyz)
      linarith

/-! ## One robot visits few separated points -/

/-- A robot of speed `v` visits, in the window `[0, T]`, at most `1 + vT/c` points of a set
whose points are pairwise at least `c` apart. -/
lemma visits_card {E : Type*} [PseudoMetricSpace E] {v c T : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hT : 0 ≤ T) {γ : ℝ → E} (hγ : SpeedBounded v γ) (S : Finset E)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → c ≤ dist p q)
    (hvis : ∀ p ∈ S, ∃ t ∈ Set.Icc 0 T, γ t = p) :
    (S.card : ℝ) * c ≤ c + v * T := by
  let τ : E → ℝ := fun p => if h : p ∈ S then Classical.choose (hvis p h) else 0
  have hτ : ∀ p ∈ S, τ p ∈ Set.Icc 0 T ∧ γ (τ p) = p := by
    intro p hp
    have := Classical.choose_spec (hvis p hp)
    simpa [τ, hp] using this
  have hinj : Set.InjOn τ S := by
    intro p hp q hq hpq
    have h1 := (hτ p hp).2
    have h2 := (hτ q hq).2
    rw [← h1, ← h2, hpq]
  have hcard : (S.image τ).card = S.card := Finset.card_image_of_injOn hinj
  have hdist : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → dist (γ a) (γ b) ≤ v * |a - b| := by
    intro a b ha hb
    rcases le_total a b with hab | hab
    · have := hγ a b ha hab
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith
    · have := hγ b a hb hab
      rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact this
  have hsepτ : ∀ a ∈ S.image τ, ∀ b ∈ S.image τ, a ≠ b → c / v ≤ |a - b| := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    have hpq : p ≠ q := fun h => hab (by rw [h])
    have h1 := hsep p hp q hq hpq
    have h2 := hdist (τ p) (τ q) (hτ p hp).1.1 (hτ q hq).1.1
    rw [(hτ p hp).2, (hτ q hq).2] at h2
    rw [div_le_iff₀ hv]
    linarith
  have hbd : ∀ a ∈ S.image τ, 0 ≤ a ∧ a ≤ T := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact (hτ p hp).1
  have key := card_mul_le_of_separated (div_pos hc hv) (S.image τ) T hT hbd hsepτ
  rw [hcard] at key
  have hv' : v ≠ 0 := hv.ne'
  have : (S.card : ℝ) * (c / v) * v ≤ (c / v + T) * v :=
    mul_le_mul_of_nonneg_right key hv.le
  field_simp at this
  linarith

/-- **The counting step**: `k` robots of speeds `v i` that visit every point of a `c`-separated
set `P` in the window `[0, T]` have `|P| c ≤ k c + T Σ v_i`. -/
lemma grid_count {E : Type*} [PseudoMetricSpace E] {k : ℕ} (γ : Fin k → ℝ → E)
    (v : Fin k → ℝ) (hv : ∀ i, 0 < v i) (hγ : ∀ i, SpeedBounded (v i) (γ i)) {c T : ℝ}
    (hc : 0 < c) (hT : 0 ≤ T) (P : Finset E)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → c ≤ dist p q)
    (hvis : ∀ p ∈ P, ∃ i, ∃ t ∈ Set.Icc 0 T, γ i t = p) :
    (P.card : ℝ) * c ≤ k * c + T * ∑ i, v i := by
  let Q : Fin k → Finset E := fun i => P.filter fun p => ∃ t ∈ Set.Icc 0 T, γ i t = p
  have hsub : P ⊆ Finset.univ.biUnion Q := by
    intro p hp
    obtain ⟨i, t, ht, hpt⟩ := hvis p hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨hp, t, ht, hpt⟩⟩
  have hcardP : (P.card : ℝ) ≤ ∑ i, ((Q i).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.univ) (t := Q)
    exact_mod_cast h1.trans h2
  have hQ : ∀ i, ((Q i).card : ℝ) * c ≤ c + v i * T := by
    intro i
    apply visits_card (hv i) hc hT (hγ i) (Q i)
    · intro p hp q hq hpq
      exact hsep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  calc (P.card : ℝ) * c ≤ (∑ i, ((Q i).card : ℝ)) * c :=
        mul_le_mul_of_nonneg_right hcardP hc.le
    _ = ∑ i, ((Q i).card : ℝ) * c := Finset.sum_mul _ _ _
    _ ≤ ∑ i, (c + v i * T) := Finset.sum_le_sum fun i _ => hQ i
    _ = k * c + T * ∑ i, v i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]

/-! ## Equally spaced points of the circle -/

/-- The squared distance between the points of the unit circle at angles `a` and `b` is `4 sin² ((a - b)/2)`: the chord formula, obtained from `dist_circlePoint_sq` and the double-angle identity for the cosine. No hypothesis on `a`, `b`. -/
lemma dist_circlePoint_sq_sin (a b : ℝ) :
    dist (circlePoint a) (circlePoint b) ^ 2 = 4 * Real.sin ((a - b) / 2) ^ 2 := by
  rw [dist_circlePoint_sq]
  have h := Real.sin_sq ((a - b) / 2)
  have hcos := Real.cos_two_mul ((a - b) / 2)
  have h2 : 2 * ((a - b) / 2) = a - b := by ring
  rw [h2] at hcos
  have hc2 := Real.cos_sq_add_sin_sq ((a - b) / 2)
  nlinarith

/-- `sin (π/N) ≤ sin (π j / N)` for `1 ≤ j ≤ N - 1`. -/
lemma sin_pi_div_le {N j : ℕ} (hN : 2 ≤ N) (hj1 : 1 ≤ j) (hjN : j + 1 ≤ N) :
    Real.sin (Real.pi / N) ≤ Real.sin (Real.pi * j / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have hpi := Real.pi_pos
  have hlo : Real.pi / N ≤ Real.pi * j / N := by
    apply div_le_div_of_nonneg_right _ hNpos.le
    nlinarith
  have hhalf : Real.pi / N ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left hpi.le (by norm_num) hN2
  have hnn : -(Real.pi / 2) ≤ Real.pi / N := by
    have : 0 ≤ Real.pi / N := div_nonneg hpi.le hNpos.le
    linarith
  by_cases hx : Real.pi * j / N ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two hnn hx hlo
  · rw [← Real.sin_pi_sub (Real.pi * j / N)]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two hnn (by linarith)
    rw [le_sub_iff_add_le]
    rw [← add_div, div_le_iff₀ hNpos]
    nlinarith

/-- The `m`-th of `N` equally spaced points of the circle of circumference `L`. -/
def gridPoint (L : ℝ) (N m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  fencePoint L (2 * Real.pi * m / N)

/-- Two of the `N` equally spaced points are at least `2ρ sin (π/N)` apart. -/
lemma gridPoint_sep {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 2 ≤ N) {m m' : ℕ} (hm : m < N)
    (hm' : m' < N) (hne : m ≠ m') :
    L / (2 * Real.pi) * (2 * Real.sin (Real.pi / N)) ≤ dist (gridPoint L N m) (gridPoint L N m') := by
  have hρ : 0 ≤ L / (2 * Real.pi) := div_nonneg hL (by positivity)
  -- reduce to `m' < m`
  wlog hlt : m' < m generalizing m m'
  · have hlt' : m < m' := lt_of_le_of_ne (not_lt.mp hlt) hne
    rw [dist_comm]
    exact this hm' hm hne.symm hlt'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold gridPoint
  rw [fencePoint_eq_smul, fencePoint_eq_smul, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hρ]
  apply mul_le_mul_of_nonneg_left _ hρ
  set j := m - m' with hj
  have hj1 : 1 ≤ j := by omega
  have hjN : j + 1 ≤ N := by omega
  have hsinj := sin_pi_div_le hN hj1 hjN
  have hhalf : (2 * Real.pi * m / N - 2 * Real.pi * m' / N) / 2 = Real.pi * j / N := by
    have : (j : ℝ) = (m : ℝ) - m' := by
      rw [hj, Nat.cast_sub hlt.le]
    rw [this]
    field_simp
  have hsq := dist_circlePoint_sq_sin (2 * Real.pi * m / N) (2 * Real.pi * m' / N)
  rw [hhalf] at hsq
  have hs0 : 0 ≤ Real.sin (Real.pi / N) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hNpos.le)
    apply div_le_self Real.pi_pos.le
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    exact this
  have hd0 := dist_nonneg (x := circlePoint (2 * Real.pi * m / N))
    (y := circlePoint (2 * Real.pi * m' / N))
  nlinarith

/-- For `0 ≤ L`, every grid point `gridPoint L N m` lies on the circle `circlePlane L` of circumference `L`, for all `N` and `m` (no bound `m < N` is needed; it is a point `fencePoint L θ` of the circle). -/
lemma gridPoint_mem {L : ℝ} (hL : 0 ≤ L) (N m : ℕ) : gridPoint L N m ∈ circlePlane L :=
  fencePoint_mem_circlePlane hL _

/-! ## The bound -/

/-- **[Czyzowicz2011Patrolling, Proposition 2], the core**: if `k` robots of speeds `v i`
visit every point of the circle of circumference `L > 0` in the window `[0, T]`, then
`L ≤ T Σ v_i`. -/
theorem circle_counting {k : ℕ} {L : ℝ} (hL : 0 < L)
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (v : Fin k → ℝ) (hv : ∀ i, 0 < v i)
    (hγ : ∀ i, SpeedBounded (v i) (γ i)) {T : ℝ} (hT : 0 ≤ T)
    (hvis : ∀ y ∈ circlePlane L, ∃ i, ∃ t ∈ Set.Icc 0 T, γ i t = y) :
    L ≤ T * ∑ i, v i := by
  set S := T * ∑ i, v i with hS
  have hpi := Real.pi_pos
  set C : ℝ := L * (Real.pi ^ 2 / 6 + k) with hC
  -- for every `N ≥ 2`, `L - C / N ≤ S`
  have hN : ∀ N : ℕ, 2 ≤ N → L - C / N ≤ S := by
    intro N hN2
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    set x : ℝ := Real.pi / N with hx
    have hxpos : 0 < x := div_pos hpi hNpos
    have hxN : x * N = Real.pi := by rw [hx]; field_simp
    have hxlt : x < Real.pi := by
      rw [hx, div_lt_iff₀ hNpos]
      have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      nlinarith
    set ρ : ℝ := L / (2 * Real.pi) with hρ
    have hρpos : 0 < ρ := by positivity
    have hρL : 2 * ρ * Real.pi = L := by rw [hρ]; field_simp
    set c : ℝ := ρ * (2 * Real.sin x) with hc
    have hsinpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos hxlt
    have hcpos : 0 < c := by positivity
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range N).image (gridPoint L N)
    have hsepP : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → c ≤ dist p q := by
      intro p hp q hq hpq
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hq
      have hne : m ≠ m' := fun h => hpq (by rw [h])
      exact gridPoint_sep hL.le hN2 (Finset.mem_range.mp hm) (Finset.mem_range.mp hm') hne
    have hcardP : P.card = N := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro m hm m' hm' hmm
      by_contra hne
      have := gridPoint_sep hL.le hN2 (Finset.mem_range.mp hm) (Finset.mem_range.mp hm') hne
      rw [hmm, dist_self] at this
      linarith
    have hvisP : ∀ p ∈ P, ∃ i, ∃ t ∈ Set.Icc 0 T, γ i t = p := by
      intro p hp
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hp
      exact hvis _ (gridPoint_mem hL.le N m)
    have hcount := grid_count γ v hv hγ hcpos hT P hsepP hvisP
    rw [hcardP] at hcount
    -- `N c ≥ L (1 - x²/6)` and `k c ≤ k L / N`
    have hlo := Real.sin_gt_sub_cube hxpos
    have hhi := Real.sin_le hxpos.le
    have h1 : L - L * x ^ 2 / 6 ≤ (N : ℝ) * c := by
      have : (N : ℝ) * c = 2 * ρ * (x * N) * (Real.sin x / x) := by
        rw [hc]; field_simp
      have hratio : 1 - x ^ 2 / 6 ≤ Real.sin x / x := by
        rw [le_div_iff₀ hxpos]
        nlinarith
      rw [this, hxN, hρL]
      nlinarith
    have h2 : (k : ℝ) * c ≤ k * L / N := by
      have hcL : c ≤ L / N := by
        rw [hc]
        have : ρ * (2 * x) = L / N := by
          rw [← hρL, hx]; field_simp
        nlinarith
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc (k : ℝ) * c ≤ k * (L / N) := mul_le_mul_of_nonneg_left hcL hk0
        _ = k * L / N := by ring
    have h3 : L * x ^ 2 / 6 ≤ L * Real.pi ^ 2 / 6 / N := by
      have hx2 : x ^ 2 = Real.pi ^ 2 / N / N := by rw [hx]; field_simp
      rw [hx2]
      have : Real.pi ^ 2 / N / N ≤ Real.pi ^ 2 / N := div_le_self (by positivity) hN1
      have hL6 : 0 ≤ L / 6 := by positivity
      calc L * (Real.pi ^ 2 / N / N) / 6 = L / 6 * (Real.pi ^ 2 / N / N) := by ring
        _ ≤ L / 6 * (Real.pi ^ 2 / N) := mul_le_mul_of_nonneg_left this hL6
        _ = L * Real.pi ^ 2 / 6 / N := by ring
    have hCN : C / N = L * Real.pi ^ 2 / 6 / N + k * L / N := by
      rw [hC]; ring
    rw [hCN]
    linarith
  by_contra hlt
  rw [not_le] at hlt
  have hε : 0 < L - S := by linarith
  obtain ⟨N, hN'⟩ := exists_nat_gt (max 2 (C / (L - S)))
  have hN2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN'
  have hNC : C / (L - S) < N := lt_of_le_of_lt (le_max_right _ _) hN'
  have hN2' : 2 ≤ N := by exact_mod_cast hN2.le
  have hNpos : (0 : ℝ) < N := by linarith
  have := hN N hN2'
  have hCN : C / N < L - S := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hNC
    linarith
  linarith

/-- **The idle time on a circle**: robots of speeds `v i` patrolling the circle of
circumference `L` with idle time `T` have `L / Σ v_i ≤ T`. -/
theorem idle_lower {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L)
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (v : Fin k → ℝ) (hv : ∀ i, 0 < v i)
    (hγ : ∀ i, SpeedBounded (v i) (γ i)) {T : ℝ} (hidle : Idle γ (circlePlane L) T) :
    L / ∑ i, v i ≤ T := by
  have hT : 0 ≤ T := by
    have hmem : fencePoint L 0 ∈ circlePlane L := fencePoint_mem_circlePlane hL 0
    obtain ⟨_, t, ht, _⟩ := hidle _ hmem 0 le_rfl
    have := ht.1.trans ht.2
    linarith
  have hsum : 0 < ∑ i, v i :=
    Finset.sum_pos (fun i _ => hv i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  rcases hL.lt_or_eq with hLpos | hL0
  · rw [div_le_iff₀ hsum]
    have hvis : ∀ y ∈ circlePlane L, ∃ i, ∃ t ∈ Set.Icc 0 T, γ i t = y := by
      intro y hy
      obtain ⟨i, t, ht, hy'⟩ := hidle y hy 0 le_rfl
      exact ⟨i, t, by simpa using ht, hy'⟩
    have := circle_counting hLpos γ v hv hγ hT hvis
    linarith
  · rw [← hL0, zero_div]
    exact hT

/-! ## The generated row -/

/-- The data a world of a circle model gives about a solving algorithm: it reads the speeds
and the idle condition off `Admissible` and `Solves`. -/
lemma lower_of_solves (P : Compose.Parts) (hdomain : P.domain = Family.Domain.Circle.meaning)
    (hspeeds : P.speeds = Model.Speeds.Distinct.meaning) (alg : SearchStrategy)
    (hadm : Compose.Admissible P alg)
    (w : SearchInstance) (hw : Compose.WellFormed P w) (hk : w.k = alg.k)
    (hidle : Idle (alg.γ w alg.coins) w.fence (alg.fenceBound w.len w.k w.speeds)) :
    w.len / ∑ i ∈ Finset.range w.k, w.speeds i ≤ alg.fenceBound w.len w.k w.speeds := by
  have hdom := circle_domain hdomain hw
  have hL : 0 ≤ w.len := len_nonneg_of_mem_circlePlane hdom.2.2
  have hfence : w.fence = circlePlane w.len := by rw [hdom.2.1, hdom.1]
  have hsp : P.speeds.ok alg w := hadm.2.2.1 w hw
  rw [hspeeds] at hsp
  obtain ⟨hpos, hγ⟩ := hsp
  have hkpos : 0 < alg.k := by
    have := hw.2.2.2.1
    omega
  rw [hfence] at hidle
  have := idle_lower hkpos hL (alg.γ w alg.coins) (fun i : Fin alg.k => w.speeds i.val) hpos hγ
    hidle
  rw [hk, ← Fin.sum_univ_eq_sum_range]
  rw [hk] at hidle
  simpa [hk] using this

/-- **Row `obligation_lb_Czyzowicz2011Patrolling_circle_0`**, exactly as generated:
[Czyzowicz2011Patrolling, Proposition 2], on `model_circle`, for every fence length `L`,
team `k` and speed vector `v`: every algorithm that patrols every circle it admits has idle
time at least `L / Σ_{i<k} v_i` on each of them. -/
theorem obligation_lb_Czyzowicz2011Patrolling_circle_0 :
    Claims.patrolling.obligation_lb_Czyzowicz2011Patrolling_circle_0 model_circle
      model_circle_assumptions := by
  apply RNeedsAt.of_attained
  intro alg hsol w₀ hw₀ _
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hS := hsol w₀ hw₀
  have hidle : Idle (alg.1.γ w₀.1 alg.1.coins) w₀.1.fence
      (alg.1.fenceBound w₀.1.len w₀.1.k w₀.1.speeds) := hS.2
  have hcost : model_circle.cost alg w₀ = alg.1.fenceBound w₀.1.len w₀.1.k w₀.1.speeds :=
    SearchDistribution.expect_const _ _
  rw [hcost]
  exact lower_of_solves parts_circle rfl rfl alg.1 alg.2 w₀.1 w₀.2 hw₀ hidle

/-! ## Non-vacuity and tightness at one robot -/

/-- The cyclic strategy of `Circle.lean` patrols every circle it admits. -/
theorem cyclic_solves_admitted :
    ∀ w : model_circle.World, model_circle.admits cyclicAlg w → model_circle.Solves cyclicAlg w :=
  fun w _ => circle_solves w

/-- **The bound is attained with one robot**: on every circle it admits (one robot), the idle
time of the cyclic strategy is exactly `L / Σ_{i<1} v_i = L / v₀`. -/
theorem cyclic_cost_eq (w : model_circle.World) (hw : model_circle.admits cyclicAlg w) :
    model_circle.cost cyclicAlg w =
      model_circle.realParam .fenceLength w /
        ∑ i ∈ Finset.range (model_circle.team w), model_circle.realParam (.speedOf i) w := by
  have hk : w.1.k = 1 := hw
  have hcost : model_circle.cost cyclicAlg w = idleBound w.1.len w.1.k w.1.speeds :=
    SearchDistribution.expect_const _ _
  rw [hcost]
  change idleBound w.1.len w.1.k w.1.speeds = w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i
  rw [hk, Finset.sum_range_one]
  have hpos := speeds_pos (P := parts_circle) rfl w.2 0
  by_cases hL : 0 < w.1.len
  · simp [idleBound, hL, hpos]
  · have hL0 : w.1.len = 0 := le_antisymm (not_lt.mp hL)
      (len_nonneg_of_mem_circlePlane (circle_domain (P := parts_circle) rfl w.2).2.2)
    simp [idleBound, hL0]

/-! ## The same bound with two-way motion (not a generated row) -/

/-- [Czyzowicz2011Patrolling, Proposition 2] on the two-way circle: the argument does not
read the direction of motion. Stated in the shape of the one-way row; the generator emits no
such row for `circle_two_way`. -/
theorem lb_circle_two_way :
    RNeedsAt model_circle_two_way
      (fun w => (model_circle_two_way.realParam .fenceLength w, model_circle_two_way.team w,
        fun i : ℕ => model_circle_two_way.realParam (.speedOf i) w))
      (fun _ => True)
      (fun w => model_circle_two_way.realParam .fenceLength w /
        ∑ i ∈ Finset.range (model_circle_two_way.team w),
          model_circle_two_way.realParam (.speedOf i) w) := by
  apply RNeedsAt.of_attained
  intro alg hsol w₀ hw₀ _
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hS := hsol w₀ hw₀
  have hidle : Idle (alg.1.γ w₀.1 alg.1.coins) w₀.1.fence
      (alg.1.fenceBound w₀.1.len w₀.1.k w₀.1.speeds) := hS.2
  have hcost : model_circle_two_way.cost alg w₀ =
      alg.1.fenceBound w₀.1.len w₀.1.k w₀.1.speeds :=
    SearchDistribution.expect_const _ _
  rw [hcost]
  exact lower_of_solves parts_circle_two_way rfl rfl alg.1 alg.2 w₀.1 w₀.2 hw₀ hidle

end MobilityMatters.Survey.Patrolling.CircleLower
