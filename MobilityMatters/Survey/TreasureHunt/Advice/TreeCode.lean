module

public import MobilityMatters.Survey.TreasureHunt.Advice.Scheme
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# A short family of colorings with few pairwise collisions

Part of the shared coloring proof for hub task #3180.

| Source | Lean | Status |
|---|---|---|
| [Miller2015Tradeoffs] Thm 4.1 p.14, alternative argument | `port_colorings` | PROVED |
| a distinct pair collides on a `1/q` fraction of the colourings (`Equiv.piSplitAt`) | `collide_count` | PROVED |
| potential `Σ_{x≠y} 4^agree`: an average row multiplies it by `1 + 3/q`; a row no worse than average | `sum_potential_update`, `exists_row`, `exists_table` | PROVED |
| integer Bernoulli `(q+3)^j (q-3j) ≤ q^(j+1)`, hence `5 (8r+3)^r ≤ 8 (8r)^r` | `bernoulli_step`, `ratio_le` | PROVED |
| for each `m, b`: `2^b (2m+1)` rows, every distinct pair agrees on at most `2m+1` | `table_ok` | PROVED |

With `r = 2^b`, `q = 8r`, `k = 2m+1`: the final potential is at most `4^m (1+3/q)^{rk} < 4^m (8/5)^k`,
while a pair agreeing on `k+1` rows contributes `4^{k+1}`; `4·20^k > 16^k/2` gives the contradiction.
The table is chosen (classical choice) per `(m, b)` and extended by `0` for ports `≥ 2^m`.
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceTreeCore

/-- A distinct pair of ports gets one colour under a `1/q` fraction of the colourings. -/
theorem collide_count {N q : ℕ} {x y : Fin N} (hxy : x ≠ y) :
    q * ∑ f : Fin N → Fin q, (if f x = f y then 1 else 0) = ∑ _f : Fin N → Fin q, (1 : ℕ) := by
  let e := Equiv.piSplitAt y (fun _ : Fin N => Fin q)
  rw [Fintype.sum_equiv e (fun f : Fin N → Fin q => if f x = f y then (1 : ℕ) else 0)
      (fun p => if p.2 ⟨x, hxy⟩ = p.1 then 1 else 0) (fun f => rfl),
    Fintype.sum_equiv e (fun _ : Fin N → Fin q => (1 : ℕ)) (fun _ => 1) (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- The number of the rows below `n` on which `x` and `y` get one colour. -/
def agree {N q : ℕ} (t : ℕ → Fin N → Fin q) (n : ℕ) (x y : Fin N) : ℕ :=
  ∑ i ∈ Finset.range n, if t i x = t i y then 1 else 0

/-- The potential `Σ_{x ≠ y} 4 ^ agree`. -/
def potential {N q : ℕ} (t : ℕ → Fin N → Fin q) (n : ℕ) : ℕ :=
  ∑ x : Fin N, ∑ y : Fin N, if x = y then 0 else 4 ^ agree t n x y

/-- Setting the row at index `n` to the colouring `f` adds exactly one agreement to the pair of
ports `x y` when the new row gives them one colour, and changes nothing otherwise; `t` is only
read below `n`, and no distinctness of `x` and `y` is assumed (for `x = y` the count grows by
one too, which the diagonal `0` of `potential` discards). This is the single-row step that
turns into the multiplicative form `potential_update`. -/
theorem agree_update {N q : ℕ} (t : ℕ → Fin N → Fin q) (n : ℕ) (f : Fin N → Fin q)
    (x y : Fin N) :
    agree (Function.update t n f) (n + 1) x y = agree t n x y + (if f x = f y then 1 else 0) := by
  unfold agree
  rw [Finset.sum_range_succ, Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]

/-- One row of the potential: after setting the row at index `n` to `f`, every off-diagonal term
`4 ^ agree t n x y` is multiplied by `4` when the new row colours `x` and `y` alike and by `1`
otherwise, and the diagonal terms stay `0`. Read off `agree_update`; the factored form is what
allows the average of `sum_potential_update` over all rows `f` (with `collide_count`) to give the
row of `exists_row`. -/
theorem potential_update {N q : ℕ} (t : ℕ → Fin N → Fin q) (n : ℕ) (f : Fin N → Fin q) :
    potential (Function.update t n f) (n + 1) =
      ∑ x : Fin N, ∑ y : Fin N,
        (if x = y then 0 else 4 ^ agree t n x y) * (if f x = f y then 4 else 1) := by
  unfold potential
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [agree_update]
  split_ifs <;> simp [pow_succ]

/-- An average new row multiplies the potential by `1 + 3/q`. -/
theorem sum_potential_update {N q : ℕ} (t : ℕ → Fin N → Fin q) (n : ℕ) :
    q * ∑ f : Fin N → Fin q, potential (Function.update t n f) (n + 1) =
      (q + 3) * (∑ _f : Fin N → Fin q, (1 : ℕ)) * potential t n := by
  have hS : ∀ x y : Fin N, (if x = y then 0 else 4 ^ agree t n x y) *
      (q * ∑ f : Fin N → Fin q, (if f x = f y then 4 else 1)) =
      (if x = y then 0 else 4 ^ agree t n x y) * ((q + 3) * ∑ _f : Fin N → Fin q, (1 : ℕ)) := by
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      congr 1
      have hc := collide_count (q := q) hxy
      have h4 : ∑ f : Fin N → Fin q, (if f x = f y then 4 else 1 : ℕ) =
          ∑ _f : Fin N → Fin q, (1 : ℕ) +
            3 * ∑ f : Fin N → Fin q, (if f x = f y then 1 else 0 : ℕ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro f _
        split_ifs <;> rfl
      rw [h4, ← hc]; ring
  calc q * ∑ f : Fin N → Fin q, potential (Function.update t n f) (n + 1)
      = ∑ x : Fin N, ∑ y : Fin N, (if x = y then 0 else 4 ^ agree t n x y) *
          (q * ∑ f : Fin N → Fin q, (if f x = f y then 4 else 1)) := by
        simp only [potential_update]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro f _
        ring
    _ = ∑ x : Fin N, ∑ y : Fin N, (if x = y then 0 else 4 ^ agree t n x y) *
          ((q + 3) * ∑ _f : Fin N → Fin q, (1 : ℕ)) := by
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        exact hS x y
    _ = (q + 3) * (∑ _f : Fin N → Fin q, (1 : ℕ)) * potential t n := by
        generalize (∑ _f : Fin N → Fin q, (1 : ℕ)) = S
        rw [potential, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        ring

/-- Some new row is no worse than the average. -/
theorem exists_row {N q : ℕ} (hq : 0 < q) (t : ℕ → Fin N → Fin q) (n : ℕ) :
    ∃ f : Fin N → Fin q, q * potential (Function.update t n f) (n + 1) ≤ (q + 3) * potential t n := by
  have hne : (Finset.univ : Finset (Fin N → Fin q)).Nonempty :=
    ⟨fun _ => ⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le hne
    (f := fun f => q * potential (Function.update t n f) (n + 1))
    (g := fun _ => (q + 3) * potential t n) (by
      refine le_of_eq ?_
      rw [← Finset.mul_sum, sum_potential_update, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul]
      ring)
  exact ⟨f, hf⟩

/-- A table of `n` rows with potential at most `(1 + 3/q)^n N²`. -/
theorem exists_table {N q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∃ t : ℕ → Fin N → Fin q, q ^ n * potential t n ≤ (q + 3) ^ n * (N * N) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => ⟨0, hq⟩, ?_⟩
    simp only [pow_zero, one_mul]
    unfold potential
    calc _ ≤ ∑ x : Fin N, ∑ y : Fin N, (1 : ℕ) := by
          apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _
          split_ifs <;> simp [agree]
      _ = N * N := by simp
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨f, hf⟩ := exists_row hq t n
    refine ⟨Function.update t n f, ?_⟩
    calc q ^ (n + 1) * potential (Function.update t n f) (n + 1)
        = q ^ n * (q * potential (Function.update t n f) (n + 1)) := by ring
      _ ≤ q ^ n * ((q + 3) * potential t n) := Nat.mul_le_mul_left _ hf
      _ = (q + 3) * (q ^ n * potential t n) := by ring
      _ ≤ (q + 3) * ((q + 3) ^ n * (N * N)) := Nat.mul_le_mul_left _ ht
      _ = (q + 3) ^ (n + 1) * (N * N) := by ring

/-- Bernoulli in integers: `(q + 3)^j (q - 3j) ≤ q^(j+1)`. -/
theorem bernoulli_step (q : ℕ) : ∀ j, 3 * j ≤ q → (q + 3) ^ j * (q - 3 * j) ≤ q ^ (j + 1)
  | 0, _ => by simp
  | j + 1, h => by
    have ih := bernoulli_step q j (by omega)
    obtain ⟨c, hc⟩ : ∃ c, q = 3 * (j + 1) + c := ⟨q - 3 * (j + 1), by omega⟩
    have e1 : q - 3 * (j + 1) = c := by omega
    have e2 : q - 3 * j = c + 3 := by omega
    rw [e2] at ih
    rw [e1]
    have key : (q + 3) * c ≤ q * (c + 3) := by rw [hc]; nlinarith
    calc (q + 3) ^ (j + 1) * c = (q + 3) ^ j * ((q + 3) * c) := by ring
      _ ≤ (q + 3) ^ j * (q * (c + 3)) := Nat.mul_le_mul_left _ key
      _ = q * ((q + 3) ^ j * (c + 3)) := by ring
      _ ≤ q * q ^ (j + 1) := Nat.mul_le_mul_left _ ih
      _ = q ^ (j + 1 + 1) := by ring

/-- For `q = 8r`: `5 (q + 3)^r ≤ 8 q^r`. -/
theorem ratio_le (r : ℕ) (hr : 0 < r) : (8 * r + 3) ^ r * 5 ≤ (8 * r) ^ r * 8 := by
  have h := bernoulli_step (8 * r) r (by omega)
  have e : 8 * r - 3 * r = 5 * r := by omega
  rw [e, pow_succ] at h
  have : ((8 * r + 3) ^ r * 5) * r ≤ ((8 * r) ^ r * 8) * r := by
    calc ((8 * r + 3) ^ r * 5) * r = (8 * r + 3) ^ r * (5 * r) := by ring
      _ ≤ (8 * r) ^ r * (8 * r) := h
      _ = ((8 * r) ^ r * 8) * r := by ring
  exact Nat.le_of_mul_le_mul_right this hr

/-- For fixed `m, b` a table of `2^b (2m+1)` rows in which every distinct pair collides on at
most `2m+1` rows. -/
theorem table_ok (m b : ℕ) : ∃ t : ℕ → Fin (2 ^ m) → Fin (2 ^ (b + 3)),
    ∀ x y : Fin (2 ^ m), x ≠ y → agree t (2 ^ b * (2 * m + 1)) x y ≤ 2 * m + 1 := by
  have hr0 : 0 < 2 ^ b := by positivity
  have hq : 2 ^ (b + 3) = 8 * 2 ^ b := by rw [pow_add]; ring
  obtain ⟨t, ht⟩ := exists_table (N := 2 ^ m) (q := 2 ^ (b + 3)) (by positivity)
    (2 ^ b * (2 * m + 1))
  refine ⟨t, fun x y hxy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hlow : 4 ^ (2 * m + 1 + 1) ≤ potential t (2 ^ b * (2 * m + 1)) := by
    calc 4 ^ (2 * m + 1 + 1) ≤ 4 ^ (agree t (2 ^ b * (2 * m + 1)) x y) :=
          Nat.pow_le_pow_right (by norm_num) hcon
      _ = (if x = y then 0 else 4 ^ agree t (2 ^ b * (2 * m + 1)) x y) := by simp [hxy]
      _ ≤ ∑ y' : Fin (2 ^ m), (if x = y' then 0 else 4 ^ agree t (2 ^ b * (2 * m + 1)) x y') :=
          Finset.single_le_sum
            (f := fun y' => if x = y' then 0 else 4 ^ agree t (2 ^ b * (2 * m + 1)) x y')
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
      _ ≤ potential t (2 ^ b * (2 * m + 1)) :=
          Finset.single_le_sum
            (f := fun x' => ∑ y' : Fin (2 ^ m),
              (if x' = y' then 0 else 4 ^ agree t (2 ^ b * (2 * m + 1)) x' y'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have h1 : (2 ^ (b + 3)) ^ (2 ^ b * (2 * m + 1)) * 4 ^ (2 * m + 1 + 1) ≤
      (2 ^ (b + 3) + 3) ^ (2 ^ b * (2 * m + 1)) * (2 ^ m * 2 ^ m) :=
    le_trans (Nat.mul_le_mul_left _ hlow) ht
  clear ht hlow hcon
  rw [hq] at h1
  set r := 2 ^ b with hr
  set k := 2 * m + 1 with hk
  set Q := 8 * r with hQ
  have hrat := ratio_le r hr0
  have hratk : ((Q + 3) ^ r) ^ k * 5 ^ k ≤ (Q ^ r) ^ k * 8 ^ k := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hrat k
  rw [← pow_mul, ← pow_mul] at hratk
  have hNN : 2 ^ m * 2 ^ m * 2 = 2 ^ k := by
    rw [hk, ← pow_add, pow_succ]; ring_nf
  -- Q^(rk) 4^(k+1) ≤ (Q+3)^(rk) (2^m 2^m)
  have h2 : Q ^ (r * k) * (4 ^ (k + 1) * 5 ^ k * 2) ≤ Q ^ (r * k) * (8 ^ k * 2 ^ k) := by
    calc Q ^ (r * k) * (4 ^ (k + 1) * 5 ^ k * 2)
        = (Q ^ (r * k) * 4 ^ (k + 1)) * 5 ^ k * 2 := by ring
      _ ≤ ((Q + 3) ^ (r * k) * (2 ^ m * 2 ^ m)) * 5 ^ k * 2 := by gcongr
      _ = ((Q + 3) ^ (r * k) * 5 ^ k) * (2 ^ m * 2 ^ m * 2) := by ring
      _ ≤ (Q ^ (r * k) * 8 ^ k) * (2 ^ m * 2 ^ m * 2) := by gcongr
      _ = Q ^ (r * k) * (8 ^ k * 2 ^ k) := by rw [hNN]; ring
  have hQpos : 0 < Q ^ (r * k) := by positivity
  have h3 := Nat.le_of_mul_le_mul_left h2 hQpos
  have h4 : 8 ^ k * 2 ^ k ≤ 4 ^ k * 5 ^ k := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) k
  have hA : 0 < 4 ^ k * 5 ^ k := by positivity
  have h5 : 4 ^ (k + 1) * 5 ^ k * 2 = 8 * (4 ^ k * 5 ^ k) := by rw [pow_succ]; ring
  omega

/-- For ports below `2^m`, at most one row in `2^b` identifies any given distinct pair.
The port universe and index are sent once per walk. -/
theorem port_colorings :
    ∃ h : ℕ → ℕ → ℕ → ℕ → ℕ,
      (∀ m b s x, h m b s x < 2 ^ (b + 3)) ∧
      ∀ m b x y : ℕ, x < 2 ^ m → y < 2 ^ m → x ≠ y →
        ((Finset.range (2 ^ b * (2 * m + 1))).filter
          (fun s => h m b s x = h m b s y)).card ≤ 2 * m + 1 := by
  choose t ht using table_ok
  refine ⟨fun m b s x => if hx : x < 2 ^ m then (t m b s ⟨x, hx⟩).val else 0, ?_, ?_⟩
  · intro m b s x
    dsimp only
    split_ifs
    · exact (t m b s _).isLt
    · positivity
  · intro m b x y hx hy hxy
    have hle := ht m b ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hxy (congrArg Fin.val h))
    rw [Finset.card_filter]
    refine le_trans (le_of_eq ?_) hle
    unfold agree
    apply Finset.sum_congr rfl
    intro s _
    simp [hx, hy, Fin.ext_iff]

end MobilityMatters.Survey.TreasureHunt.AdviceTreeCore
