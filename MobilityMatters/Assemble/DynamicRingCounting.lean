module

public import MobilityMatters.Assemble.DynamicRingTailProgress

@[expose] public section

/-! # Counting lemmas for the known-bound dynamic ring (G1–G3)

Engine-free statements about two position sequences on the ring `Fin (m + 3)`.
A sequence that moves by `0` or `+1` (or `0` or `-1`) in every round is its
start plus (or minus) its number of moves (`stepsOf`). On top of this:

* `apart_cover` (G3): two sequences moving apart cover the ring once their
  joint number of moves reaches `R - 1 - g`;
* `same_cover`, `same_cover_minus` (G1): two sequences from distinct nodes
  moving in one direction cover the ring after `2 (R - 2)` joint moves;
* `approach_counts`, `forward_counts`, `approach_cover` (G2 and the timing of
  Case B): two sequences approaching each other, stopped only when face to
  face, cover the ring by `3N - 6` under the late-bounce rule at `2N - 4`.

Here `R = m + 3`. No statement refers to the execution engine. -/

namespace MobilityMatters.Assemble.DynamicRing

open Fin.NatCast Fin.CommRing

section Counting

variable {m : ℕ}

/-- Number of rounds before `t` in which the sequence changes. -/
def stepsOf (p : ℕ → Fin (m + 3)) : ℕ → ℕ
  | 0 => 0
  | t + 1 => stepsOf p t + if p (t + 1) = p t then 0 else 1

theorem stepsOf_zero (p : ℕ → Fin (m + 3)) : stepsOf p 0 = 0 := rfl

theorem stepsOf_succ (p : ℕ → Fin (m + 3)) (t : ℕ) :
    stepsOf p (t + 1) = stepsOf p t + if p (t + 1) = p t then 0 else 1 := rfl

theorem stepsOf_unit (p : ℕ → Fin (m + 3)) (t : ℕ) :
    stepsOf p (t + 1) = stepsOf p t ∨ stepsOf p (t + 1) = stepsOf p t + 1 := by
  rw [stepsOf_succ]
  split <;> simp

theorem stepsOf_stay (p : ℕ → Fin (m + 3)) (t : ℕ) (h : p (t + 1) = p t) :
    stepsOf p (t + 1) = stepsOf p t := by
  simp [stepsOf_succ, h]

theorem stepsOf_move (p : ℕ → Fin (m + 3)) (t : ℕ) (h : p (t + 1) ≠ p t) :
    stepsOf p (t + 1) = stepsOf p t + 1 := by
  simp [stepsOf_succ, h]

theorem stepsOf_stay_iff (p : ℕ → Fin (m + 3)) (t : ℕ) :
    stepsOf p (t + 1) = stepsOf p t ↔ p (t + 1) = p t := by
  constructor
  · intro h
    by_contra hne
    have := stepsOf_move p t hne
    omega
  · exact stepsOf_stay p t

theorem stepsOf_mono (p : ℕ → Fin (m + 3)) {s t : ℕ} (h : s ≤ t) :
    stepsOf p s ≤ stepsOf p t := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    subst this
    exact le_rfl
  | succ t ih =>
    by_cases hs : s = t + 1
    · subst hs
      exact le_rfl
    · have := ih (by omega)
      rcases stepsOf_unit p t with h' | h' <;> omega

theorem stepsOf_attain (p : ℕ → Fin (m + 3)) (t x : ℕ) (hx : x ≤ stepsOf p t) :
    ∃ s ≤ t, stepsOf p s = x :=
  unit_progress_attains (stepsOf p) rfl (stepsOf_unit p) t x hx

theorem fin_add_one_ne (u : Fin (m + 3)) : u + 1 ≠ u := add_ne_left.mpr one_ne_zero

theorem fin_sub_one_ne (u : Fin (m + 3)) : u - 1 ≠ u :=
  fun hx => one_ne_zero (sub_eq_self.mp hx)

theorem fin_add_one_ne_sub_one (u : Fin (m + 3)) : u + 1 ≠ u - 1 := by
  intro h
  have h2 : ((2 : ℕ) : Fin (m + 3)) = 0 := by
    push_cast
    linear_combination h
  rw [Fin.natCast_eq_zero] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- A sequence moving by `0` or `+1` is its start plus its number of moves. -/
theorem plus_track (p : ℕ → Fin (m + 3)) (U : ℕ)
    (hp : ∀ s < U, p (s + 1) = p s ∨ p (s + 1) = p s + 1) :
    ∀ t ≤ U, p t = p 0 + (stepsOf p t : Fin (m + 3)) := by
  intro t ht
  induction t with
  | zero => simp [stepsOf_zero]
  | succ t ih =>
    have ih := ih (by omega)
    rcases hp t (by omega) with h | h
    · rw [stepsOf_stay p t h, h, ih]
    · have hne : p (t + 1) ≠ p t := by
        rw [h]
        exact fin_add_one_ne _
      rw [stepsOf_move p t hne, h, ih]
      push_cast
      ring

/-- A sequence moving by `0` or `-1` is its start minus its number of moves. -/
theorem minus_track (p : ℕ → Fin (m + 3)) (U : ℕ)
    (hp : ∀ s < U, p (s + 1) = p s ∨ p (s + 1) = p s - 1) :
    ∀ t ≤ U, p t = p 0 - (stepsOf p t : Fin (m + 3)) := by
  intro t ht
  induction t with
  | zero => simp [stepsOf_zero]
  | succ t ih =>
    have ih := ih (by omega)
    rcases hp t (by omega) with h | h
    · rw [stepsOf_stay p t h, h, ih]
    · have hne : p (t + 1) ≠ p t := by
        rw [h]
        exact fin_sub_one_ne _
      rw [stepsOf_move p t hne, h, ih]
      push_cast
      ring

theorem fin_eq_add_val (v q : Fin (m + 3)) :
    v = q + (((v - q).val : ℕ) : Fin (m + 3)) := by
  rw [Fin.cast_val_eq_self]
  ring

theorem fin_sub_complement (q : Fin (m + 3)) (k : ℕ) (hk : k ≤ m + 3) :
    q - ((m + 3 - k : ℕ) : Fin (m + 3)) = q + (k : Fin (m + 3)) := by
  have h : ((m + 3 - k : ℕ) : Fin (m + 3)) + (k : Fin (m + 3)) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hk]
    exact Fin.natCast_self (m + 3)
  linear_combination (-1 : Fin (m + 3)) * h

theorem natCast_ne_zero_of_lt (x : ℕ) (h1 : 0 < x) (h2 : x < m + 3) :
    ((x : ℕ) : Fin (m + 3)) ≠ 0 := by
  intro hx
  rw [Fin.natCast_eq_zero] at hx
  have := Nat.eq_zero_of_dvd_of_lt hx h2
  omega

/-- Two casts that agree, with the second below the modulus and the first
below the modulus plus the second, are equal numbers. -/
theorem natCast_eq_small (x d : ℕ) (hd : d < m + 3) (hx : x < m + 3 + d)
    (h : ((x : ℕ) : Fin (m + 3)) = (d : Fin (m + 3))) : x = d := by
  have hv := congrArg Fin.val h
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hd] at hv
  by_cases hlt : x < m + 3
  · rw [Nat.mod_eq_of_lt hlt] at hv
    exact hv
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

/-! ## G3: two sequences moving apart -/

/-- **G3.** `p` moves by `+1`, `q` by `-1`, `p 0 = q 0 + g` with `g ≤ 1`; in
every round in which they are not face to face (`p + 1 = q`) at least one
moves. After `R - 1 - g` rounds every node has been visited. -/
theorem apart_cover (p q : ℕ → Fin (m + 3)) (U g : ℕ) (hg : g ≤ 1) (hU : m + 2 ≤ U + g)
    (h0 : p 0 = q 0 + (g : Fin (m + 3)))
    (hp : ∀ s < U, p (s + 1) = p s ∨ p (s + 1) = p s + 1)
    (hq : ∀ s < U, q (s + 1) = q s ∨ q (s + 1) = q s - 1)
    (hprog : ∀ s < U, p s + 1 ≠ q s → p (s + 1) = p s + 1 ∨ q (s + 1) = q s - 1) :
    ∀ v, ∃ s ≤ U, p s = v ∨ q s = v := by
  have hpt := plus_track p U hp
  have hqt := minus_track q U hq
  have hcount : ∀ t ≤ U, min t (m + 2 - g) ≤ stepsOf p t + stepsOf q t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      have hmp := stepsOf_mono p (show t ≤ t + 1 by omega)
      have hmq := stepsOf_mono q (show t ≤ t + 1 by omega)
      by_cases hbig : m + 2 - g ≤ stepsOf p t + stepsOf q t
      · omega
      · have hnf : p t + 1 ≠ q t := by
          intro he
          rw [hpt t (by omega), hqt t (by omega), h0] at he
          have hz : ((g + stepsOf p t + stepsOf q t + 1 : ℕ) : Fin (m + 3)) = 0 := by
            push_cast
            linear_combination he
          exact natCast_ne_zero_of_lt _ (by omega) (by omega) hz
        rcases hprog t (by omega) hnf with hm | hm
        · have hne : p (t + 1) ≠ p t := by
            rw [hm]
            exact fin_add_one_ne _
          have := stepsOf_move p t hne
          omega
        · have hne : q (t + 1) ≠ q t := by
            rw [hm]
            exact fin_sub_one_ne _
          have := stepsOf_move q t hne
          omega
  have hUc := hcount U le_rfl
  intro v
  have hv := fin_eq_add_val v (q 0)
  have hk : (v - q 0).val < m + 3 := (v - q 0).isLt
  generalize (v - q 0).val = k at hv hk
  by_cases hkg : k ≤ g
  · rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · refine ⟨0, Nat.zero_le _, Or.inr ?_⟩
      rw [hv, hk0, Nat.cast_zero, add_zero]
    · have hk1 : k = 1 := by omega
      have hg1 : g = 1 := by omega
      refine ⟨0, Nat.zero_le _, Or.inl ?_⟩
      rw [hv, h0, hk1, hg1]
  · by_cases hka : k - g ≤ stepsOf p U
    · obtain ⟨s, hs, hse⟩ := stepsOf_attain p U (k - g) hka
      refine ⟨s, hs, Or.inl ?_⟩
      rw [hpt s hs, hse, h0, hv, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
    · have hb : m + 3 - k ≤ stepsOf q U := by omega
      obtain ⟨s, hs, hse⟩ := stepsOf_attain q U (m + 3 - k) hb
      refine ⟨s, hs, Or.inr ?_⟩
      rw [hqt s hs, hse, hv, fin_sub_complement _ _ hk.le]

/-! ## G1: two sequences moving in one direction -/

/-- **G1.** Two sequences from distinct nodes, each moving by `0` or `+1`,
with at least one moving in every round, cover the ring after `2 (R - 2)`
rounds. -/
theorem same_cover (p q : ℕ → Fin (m + 3)) (U : ℕ) (hU : 2 * (m + 1) ≤ U)
    (hpq : p 0 ≠ q 0)
    (hp : ∀ s < U, p (s + 1) = p s ∨ p (s + 1) = p s + 1)
    (hq : ∀ s < U, q (s + 1) = q s ∨ q (s + 1) = q s + 1)
    (hprog : ∀ s < U, p (s + 1) = p s + 1 ∨ q (s + 1) = q s + 1) :
    ∀ v, ∃ s ≤ U, p s = v ∨ q s = v := by
  have hpt := plus_track p U hp
  have hqt := plus_track q U hq
  have hcount : ∀ t ≤ U, t ≤ stepsOf p t + stepsOf q t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      have hmp := stepsOf_mono p (show t ≤ t + 1 by omega)
      have hmq := stepsOf_mono q (show t ≤ t + 1 by omega)
      rcases hprog t (by omega) with hm | hm
      · have hne : p (t + 1) ≠ p t := by
          rw [hm]
          exact fin_add_one_ne _
        have := stepsOf_move p t hne
        omega
      · have hne : q (t + 1) ≠ q t := by
          rw [hm]
          exact fin_add_one_ne _
        have := stepsOf_move q t hne
        omega
  have hUc := hcount U le_rfl
  intro v
  have hvp := fin_eq_add_val v (p 0)
  have hvq := fin_eq_add_val v (q 0)
  have hxy : (v - p 0).val ≠ (v - q 0).val := by
    intro he
    apply hpq
    have := Fin.ext he
    have h2 : v - p 0 = v - q 0 := this
    exact sub_right_inj.mp h2
  have hx : (v - p 0).val < m + 3 := (v - p 0).isLt
  have hy : (v - q 0).val < m + 3 := (v - q 0).isLt
  generalize (v - p 0).val = x at hvp hx hxy
  generalize (v - q 0).val = y at hvq hy hxy
  by_cases hxs : x ≤ stepsOf p U
  · obtain ⟨s, hs, hse⟩ := stepsOf_attain p U x hxs
    exact ⟨s, hs, Or.inl (by rw [hpt s hs, hse, ← hvp])⟩
  · have hys : y ≤ stepsOf q U := by omega
    obtain ⟨s, hs, hse⟩ := stepsOf_attain q U y hys
    exact ⟨s, hs, Or.inr (by rw [hqt s hs, hse, ← hvq])⟩

/-- The mirror image of `same_cover`: both sequences move by `0` or `-1`. -/
theorem same_cover_minus (p q : ℕ → Fin (m + 3)) (U : ℕ) (hU : 2 * (m + 1) ≤ U)
    (hpq : p 0 ≠ q 0)
    (hp : ∀ s < U, p (s + 1) = p s ∨ p (s + 1) = p s - 1)
    (hq : ∀ s < U, q (s + 1) = q s ∨ q (s + 1) = q s - 1)
    (hprog : ∀ s < U, p (s + 1) = p s - 1 ∨ q (s + 1) = q s - 1) :
    ∀ v, ∃ s ≤ U, p s = v ∨ q s = v := by
  have hneg : ∀ (r : ℕ → Fin (m + 3)) (s : ℕ), r (s + 1) = r s - 1 →
      -r (s + 1) = -r s + 1 := by
    intro r s h
    rw [h]
    ring
  have hc := same_cover (fun s => -p s) (fun s => -q s) U hU
    (by intro he; exact hpq (neg_inj.mp he))
    (by
      intro s hs
      rcases hp s hs with h | h
      · left; simp only [h]
      · right; exact hneg p s h)
    (by
      intro s hs
      rcases hq s hs with h | h
      · left; simp only [h]
      · right; exact hneg q s h)
    (by
      intro s hs
      rcases hprog s hs with h | h
      · left; exact hneg p s h
      · right; exact hneg q s h)
  intro v
  obtain ⟨s, hs, hv⟩ := hc (-v)
  refine ⟨s, hs, ?_⟩
  rcases hv with hv | hv
  · left; exact neg_inj.mp hv
  · right; exact neg_inj.mp hv

/-! ## G2 and Case B: two sequences approaching each other -/

/-- Coverage of an approaching pair in terms of its move counts `x` (from `p`,
moving `+`) and `y` (from `q = p + d`, moving `-`). -/
def ApproachCov (R d x y : ℕ) : Prop :=
  ∀ k < R, k ≤ x ∨ (k ≤ d ∧ d ≤ k + y) ∨ (d < k ∧ d + R ≤ k + y)

/-- `a` does not change on the rounds `lo, …, hi - 1`. -/
def StayWindow (a : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s < hi → a (s + 1) = a s

/-- Phase 1 of Case B in counts. `a`, `b` count the moves of the two
approaching sequences; they are face to face exactly when
`a + b + 1 ≡ d (mod R)`. At the late threshold `T1 = 2N - 4` either the ring is
covered, or both have stayed for the last `N - 1` rounds and are face to face,
or neither has, the pair has met, and enough moves have been made. -/
theorem approach_counts (R N d : ℕ) (hR : 3 ≤ R) (hN : R ≤ N) (hd1 : 1 ≤ d) (hdR : d < R)
    (a b : ℕ → ℕ) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : ∀ s < 2 * N - 4, a (s + 1) = a s ∨ a (s + 1) = a s + 1)
    (hb : ∀ s < 2 * N - 4, b (s + 1) = b s ∨ b (s + 1) = b s + 1)
    (hprog : ∀ s < 2 * N - 4, a s + b s + 1 ≠ d → a s + b s + 1 < R + d →
      a s + b s + 1 ≤ a (s + 1) + b (s + 1))
    (hboth : ∀ s < 2 * N - 4, a s + b s + 1 = d →
      (a (s + 1) = a s + 1 ↔ b (s + 1) = b s + 1)) :
    ApproachCov R d (a (2 * N - 4)) (b (2 * N - 4)) ∨
    (StayWindow a (N - 3) (2 * N - 4) ∧ StayWindow b (N - 3) (2 * N - 4) ∧
      a (2 * N - 4) + b (2 * N - 4) + 1 = d) ∨
    (¬ StayWindow a (N - 3) (2 * N - 4) ∧ ¬ StayWindow b (N - 3) (2 * N - 4) ∧
      d ≤ a (2 * N - 4) + b (2 * N - 4) ∧
      R + d + 1 ≤ a (2 * N - 4) + b (2 * N - 4) + N) := by
  have inv : ∀ t ≤ 2 * N - 4, R + d ≤ a t + b t + 1 ∨
      (t ≤ a t + b t ∧ a t + b t + 1 ≤ d) ∨
      (a t + b t + 1 = d ∧ ∀ s, d ≤ s + 1 → s < t → a (s + 1) = a s ∧ b (s + 1) = b s) ∨
      (d ≤ a t + b t ∧ (t ≤ a t + b t ∨ d + 1 ≤ a t + b t)) := by
    intro t ht
    induction t with
    | zero =>
      right; left
      rw [ha0, hb0]
      omega
    | succ t ih =>
      have ih := ih (by omega)
      have has := ha t (by omega)
      have hbs := hb t (by omega)
      rcases ih with hc | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        omega
      · by_cases hf : a t + b t + 1 = d
        · have hbo := hboth t (by omega) hf
          rcases has with ha' | ha' <;> rcases hbs with hb' | hb'
          · right; right; left
            refine ⟨by omega, ?_⟩
            intro s hs1 hs2
            have hst : s = t := by omega
            subst hst
            exact ⟨ha', hb'⟩
          · exfalso
            have := hbo.mpr hb'
            omega
          · exfalso
            have := hbo.mp ha'
            omega
          · right; right; right
            omega
        · have hp := hprog t (by omega) hf (by omega)
          by_cases hle : a (t + 1) + b (t + 1) + 1 ≤ d
          · right; left
            omega
          · right; right; right
            omega
      · have hbo := hboth t (by omega) h1
        rcases has with ha' | ha' <;> rcases hbs with hb' | hb'
        · right; right; left
          refine ⟨by omega, ?_⟩
          intro s hs1 hs2
          by_cases hst : s = t
          · subst hst
            exact ⟨ha', hb'⟩
          · exact h2 s hs1 (by omega)
        · exfalso
          have := hbo.mpr hb'
          omega
        · exfalso
          have := hbo.mp ha'
          omega
        · right; right; right
          omega
      · by_cases hc : R + d ≤ a t + b t + 1
        · left
          rcases has with ha' | ha' <;> rcases hbs with hb' | hb' <;> omega
        · have hp := hprog t (by omega) (by omega) (by omega)
          right; right; right
          omega
  -- monotonicity of the sum
  have hmono : ∀ s t, s ≤ t → t ≤ 2 * N - 4 → a s + b s ≤ a t + b t := by
    intro s t hst ht
    induction t with
    | zero =>
      have : s = 0 := by omega
      subst this
      exact le_rfl
    | succ t ih =>
      by_cases he : s = t + 1
      · subst he
        exact le_rfl
      · have := ih (by omega) (by omega)
        rcases ha t (by omega) with h1 | h1 <;> rcases hb t (by omega) with h2 | h2 <;> omega
  -- once face to face, a stay of one sequence freezes the sum
  have hfreezeA : StayWindow a (N - 3) (2 * N - 4) → ∀ s₀, N - 3 ≤ s₀ → s₀ ≤ 2 * N - 4 →
      a s₀ + b s₀ + 1 = d → ∀ j, s₀ + j ≤ 2 * N - 4 → a (s₀ + j) + b (s₀ + j) = a s₀ + b s₀ := by
    intro hst s₀ hs₀ hs₀' hf j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have has := hst (s₀ + j) (by omega) (by omega)
      have hbo := hboth (s₀ + j) (by omega) (by omega)
      have hbs := hb (s₀ + j) (by omega)
      have hb' : b (s₀ + j + 1) = b (s₀ + j) := by
        rcases hbs with h | h
        · exact h
        · have := hbo.mpr h
          omega
      rw [show s₀ + (j + 1) = s₀ + j + 1 by omega, has, hb']
      exact ih
  have hfreezeB : StayWindow b (N - 3) (2 * N - 4) → ∀ s₀, N - 3 ≤ s₀ → s₀ ≤ 2 * N - 4 →
      a s₀ + b s₀ + 1 = d → ∀ j, s₀ + j ≤ 2 * N - 4 → a (s₀ + j) + b (s₀ + j) = a s₀ + b s₀ := by
    intro hst s₀ hs₀ hs₀' hf j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hbs := hst (s₀ + j) (by omega) (by omega)
      have hbo := hboth (s₀ + j) (by omega) (by omega)
      have has := ha (s₀ + j) (by omega)
      have ha' : a (s₀ + j + 1) = a (s₀ + j) := by
        rcases has with h | h
        · exact h
        · have := hbo.mp h
          omega
      rw [show s₀ + (j + 1) = s₀ + j + 1 by omega, hbs, ha']
      exact ih
  rcases inv (2 * N - 4) le_rfl with hc | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    intro k hk
    omega
  · exfalso
    omega
  · by_cases hdR1 : d + 1 = R
    · left
      intro k hk
      omega
    · right; left
      exact ⟨fun s hs1 hs2 => (h2 s (by omega) hs2).1,
        fun s hs1 hs2 => (h2 s (by omega) hs2).2, h1⟩
  · by_cases hcov : R + d ≤ a (2 * N - 4) + b (2 * N - 4) + 1
    · left
      intro k hk
      omega
    · by_cases hdR1 : d + 1 = R
      · left
        intro k hk
        omega
      by_cases hsa : StayWindow a (N - 3) (2 * N - 4)
      · -- `q` moves in every round of the window
        left
        have hmove : ∀ s, N - 3 ≤ s → s < 2 * N - 4 → b (s + 1) = b s + 1 := by
          intro s hs1 hs2
          rcases hb s hs2 with hbs | hbs
          · exfalso
            have has := hsa s hs1 hs2
            have hsT := hmono (s + 1) (2 * N - 4) (by omega) le_rfl
            have hf : a s + b s + 1 = d := by
              by_contra hf
              have := hprog s hs2 hf (by omega)
              omega
            have hfr := hfreezeA hsa s hs1 (by omega) hf (2 * N - 4 - s) (by omega)
            rw [show s + (2 * N - 4 - s) = 2 * N - 4 by omega] at hfr
            omega
          · exact hbs
        have hwin : ∀ j, N - 3 + j ≤ 2 * N - 4 → b (N - 3) + j ≤ b (N - 3 + j) := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ih =>
            have ih := ih (by omega)
            have := hmove (N - 3 + j) (by omega) (by omega)
            rw [show N - 3 + (j + 1) = N - 3 + j + 1 by omega]
            omega
        have hw := hwin (N - 1) (by omega)
        rw [show N - 3 + (N - 1) = 2 * N - 4 by omega] at hw
        intro k hk
        omega
      by_cases hsb : StayWindow b (N - 3) (2 * N - 4)
      · left
        have hmove : ∀ s, N - 3 ≤ s → s < 2 * N - 4 → a (s + 1) = a s + 1 := by
          intro s hs1 hs2
          rcases ha s hs2 with has | has
          · exfalso
            have hbs := hsb s hs1 hs2
            have hsT := hmono (s + 1) (2 * N - 4) (by omega) le_rfl
            have hf : a s + b s + 1 = d := by
              by_contra hf
              have := hprog s hs2 hf (by omega)
              omega
            have hfr := hfreezeB hsb s hs1 (by omega) hf (2 * N - 4 - s) (by omega)
            rw [show s + (2 * N - 4 - s) = 2 * N - 4 by omega] at hfr
            omega
          · exact has
        have hwin : ∀ j, N - 3 + j ≤ 2 * N - 4 → a (N - 3) + j ≤ a (N - 3 + j) := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ih =>
            have ih := ih (by omega)
            have := hmove (N - 3 + j) (by omega) (by omega)
            rw [show N - 3 + (j + 1) = N - 3 + j + 1 by omega]
            omega
        have hw := hwin (N - 1) (by omega)
        rw [show N - 3 + (N - 1) = 2 * N - 4 by omega] at hw
        intro k hk
        omega
      right; right
      refine ⟨hsa, hsb, h1, ?_⟩
      omega

/-- Phase 2 of Case B when neither sequence bounced: after the pair has met,
every round makes progress until the far side is reached. -/
theorem forward_counts (R d T1 T2 : ℕ) (hT : T1 ≤ T2) (a b : ℕ → ℕ)
    (ha : ∀ s, T1 ≤ s → s < T2 → a (s + 1) = a s ∨ a (s + 1) = a s + 1)
    (hb : ∀ s, T1 ≤ s → s < T2 → b (s + 1) = b s ∨ b (s + 1) = b s + 1)
    (hprog : ∀ s, T1 ≤ s → s < T2 → a s + b s + 1 ≠ d → a s + b s + 1 < R + d →
      a s + b s + 1 ≤ a (s + 1) + b (s + 1))
    (hd : d ≤ a T1 + b T1) :
    min (R + d - 1) (a T1 + b T1 + (T2 - T1)) ≤ a T2 + b T2 := by
  have key : ∀ j, T1 + j ≤ T2 →
      min (R + d - 1) (a T1 + b T1 + j) ≤ a (T1 + j) + b (T1 + j) ∧
        a T1 + b T1 ≤ a (T1 + j) + b (T1 + j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have has := ha (T1 + j) (by omega) (by omega)
      have hbs := hb (T1 + j) (by omega) (by omega)
      rw [show T1 + (j + 1) = T1 + j + 1 by omega]
      by_cases hc : R + d ≤ a (T1 + j) + b (T1 + j) + 1
      · constructor <;> rcases has with h1 | h1 <;> rcases hbs with h2 | h2 <;> omega
      · have hp := hprog (T1 + j) (by omega) (by omega) (by omega) (by omega)
        constructor <;> omega
  have := (key (T2 - T1) (by omega)).1
  rw [show T1 + (T2 - T1) = T2 by omega] at this
  exact this

/-- Turning the count condition `ApproachCov` into visits. -/
theorem approach_geom (p q : ℕ → Fin (m + 3)) (d t : ℕ)
    (hq0 : q 0 = p 0 + (d : Fin (m + 3)))
    (hpx : ∀ s ≤ t, p s = p 0 + (stepsOf p s : Fin (m + 3)))
    (hqx : ∀ s ≤ t, q s = q 0 - (stepsOf q s : Fin (m + 3)))
    (hcov : ApproachCov (m + 3) d (stepsOf p t) (stepsOf q t)) :
    ∀ v, ∃ s ≤ t, p s = v ∨ q s = v := by
  intro v
  have hv := fin_eq_add_val v (p 0)
  have hk : (v - p 0).val < m + 3 := (v - p 0).isLt
  generalize (v - p 0).val = k at hv hk
  rcases hcov k hk with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨s, hs, hse⟩ := stepsOf_attain p t k h
    exact ⟨s, hs, Or.inl (by rw [hpx s hs, hse, ← hv])⟩
  · obtain ⟨s, hs, hse⟩ := stepsOf_attain q t (d - k) (by omega)
    refine ⟨s, hs, Or.inr ?_⟩
    rw [hqx s hs, hse, hq0, hv]
    have : ((d : ℕ) : Fin (m + 3)) = ((d - k : ℕ) : Fin (m + 3)) + (k : Fin (m + 3)) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel h1]
    rw [this]
    ring
  · obtain ⟨s, hs, hse⟩ := stepsOf_attain q t (d + (m + 3) - k) (by omega)
    refine ⟨s, hs, Or.inr ?_⟩
    rw [hqx s hs, hse, hq0, hv]
    have : ((d + (m + 3) - k : ℕ) : Fin (m + 3)) =
        ((d : ℕ) : Fin (m + 3)) - (k : Fin (m + 3)) := by
      have h3 : ((d + (m + 3) - k : ℕ) : Fin (m + 3)) + (k : Fin (m + 3)) =
          ((d : ℕ) : Fin (m + 3)) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_add, Fin.natCast_self,
          add_zero]
      linear_combination h3
    rw [this]
    ring

theorem face_iff (p0 : Fin (m + 3)) (a b d : ℕ) :
    p0 + (a : Fin (m + 3)) + 1 = p0 + (d : Fin (m + 3)) - (b : Fin (m + 3)) ↔
      ((a + b + 1 : ℕ) : Fin (m + 3)) = (d : Fin (m + 3)) := by
  constructor
  · intro h
    push_cast
    linear_combination h
  · intro h
    push_cast at h
    linear_combination h

theorem stepsOf_move_iff_plus (p : ℕ → Fin (m + 3)) (s : ℕ)
    (h : p (s + 1) = p s ∨ p (s + 1) = p s + 1) :
    stepsOf p (s + 1) = stepsOf p s + 1 ↔ p (s + 1) = p s + 1 := by
  rcases h with h | h
  · rw [stepsOf_stay p s h, h]
    constructor
    · intro h'; omega
    · intro h'; exact absurd h'.symm (fin_add_one_ne _)
  · have hne : p (s + 1) ≠ p s := by rw [h]; exact fin_add_one_ne _
    exact ⟨fun _ => h, fun _ => stepsOf_move p s hne⟩

theorem stepsOf_move_iff_minus (p : ℕ → Fin (m + 3)) (s : ℕ)
    (h : p (s + 1) = p s ∨ p (s + 1) = p s - 1) :
    stepsOf p (s + 1) = stepsOf p s + 1 ↔ p (s + 1) = p s - 1 := by
  rcases h with h | h
  · rw [stepsOf_stay p s h, h]
    constructor
    · intro h'; omega
    · intro h'; exact absurd h'.symm (fin_sub_one_ne _)
  · have hne : p (s + 1) ≠ p s := by rw [h]; exact fin_sub_one_ne _
    exact ⟨fun _ => h, fun _ => stepsOf_move p s hne⟩

theorem stayWindow_stepsOf_iff (p : ℕ → Fin (m + 3)) (lo hi : ℕ) :
    StayWindow (stepsOf p) lo hi ↔ ∀ s, lo ≤ s → s < hi → p (s + 1) = p s := by
  constructor
  · intro h s h1 h2
    exact (stepsOf_stay_iff p s).mp (h s h1 h2)
  · intro h s h1 h2
    exact (stepsOf_stay_iff p s).mpr (h s h1 h2)

/-- **Case B, engine-free.** `p` moves `+` and `q = p + d` (`d ≠ 0`) moves `-`
until the late threshold `T1 = 2N - 4`: at least one moves unless they are face
to face, and face to face they move together or not at all. At `T1` each has
either stayed in the last `N - 1` rounds (and then reverses) or not (and then
continues). In both consistent cases the motion after `T1` is described by
`hfwd` and `hbnc`. Then every node is visited by `3N - 6`. -/
theorem approach_cover (N : ℕ) (hN : m + 3 ≤ N) (p q : ℕ → Fin (m + 3)) (hpq : p 0 ≠ q 0)
    (hp1 : ∀ s < 2 * N - 4, p (s + 1) = p s ∨ p (s + 1) = p s + 1)
    (hq1 : ∀ s < 2 * N - 4, q (s + 1) = q s ∨ q (s + 1) = q s - 1)
    (hprog1 : ∀ s < 2 * N - 4, p s + 1 ≠ q s → p (s + 1) = p s + 1 ∨ q (s + 1) = q s - 1)
    (hboth1 : ∀ s < 2 * N - 4, p s + 1 = q s → (p (s + 1) = p s + 1 ↔ q (s + 1) = q s - 1))
    (hfwd : ¬ (∀ s, N - 3 ≤ s → s < 2 * N - 4 → p (s + 1) = p s) →
      ¬ (∀ s, N - 3 ≤ s → s < 2 * N - 4 → q (s + 1) = q s) →
      ∀ s, 2 * N - 4 ≤ s → s < 3 * N - 6 →
        (p (s + 1) = p s ∨ p (s + 1) = p s + 1) ∧ (q (s + 1) = q s ∨ q (s + 1) = q s - 1) ∧
        (p s + 1 ≠ q s → p (s + 1) = p s + 1 ∨ q (s + 1) = q s - 1))
    (hbnc : (∀ s, N - 3 ≤ s → s < 2 * N - 4 → p (s + 1) = p s) →
      (∀ s, N - 3 ≤ s → s < 2 * N - 4 → q (s + 1) = q s) →
      ∀ s, 2 * N - 4 ≤ s → s < 3 * N - 6 →
        (q (s + 1) = q s ∨ q (s + 1) = q s + 1) ∧ (p (s + 1) = p s ∨ p (s + 1) = p s - 1) ∧
        (q s + 1 ≠ p s → q (s + 1) = q s + 1 ∨ p (s + 1) = p s - 1)) :
    ∀ v, ∃ s ≤ 3 * N - 6, p s = v ∨ q s = v := by
  have hdR : (q 0 - p 0).val < m + 3 := (q 0 - p 0).isLt
  have hq0' := fin_eq_add_val (q 0) (p 0)
  generalize (q 0 - p 0).val = d at hdR hq0'
  have hq0 : q 0 = p 0 + (d : Fin (m + 3)) := hq0'
  have hd1 : 1 ≤ d := by
    by_contra h0
    apply hpq
    have : d = 0 := by omega
    rw [hq0, this, Nat.cast_zero, add_zero]
  have hpt := plus_track p (2 * N - 4) hp1
  have hqt := minus_track q (2 * N - 4) hq1
  -- the counting hypotheses of phase 1
  have hprogC : ∀ s < 2 * N - 4, stepsOf p s + stepsOf q s + 1 ≠ d →
      stepsOf p s + stepsOf q s + 1 < m + 3 + d →
      stepsOf p s + stepsOf q s + 1 ≤ stepsOf p (s + 1) + stepsOf q (s + 1) := by
    intro s hs hne hlt
    have hnf : p s + 1 ≠ q s := by
      rw [hpt s hs.le, hqt s hs.le, hq0, Ne, face_iff]
      intro h
      exact hne (natCast_eq_small _ _ hdR hlt h)
    have hmp := stepsOf_unit p s
    have hmq := stepsOf_unit q s
    rcases hprog1 s hs hnf with hm | hm
    · have := (stepsOf_move_iff_plus p s (hp1 s hs)).mpr hm
      omega
    · have := (stepsOf_move_iff_minus q s (hq1 s hs)).mpr hm
      omega
  have hbothC : ∀ s < 2 * N - 4, stepsOf p s + stepsOf q s + 1 = d →
      (stepsOf p (s + 1) = stepsOf p s + 1 ↔ stepsOf q (s + 1) = stepsOf q s + 1) := by
    intro s hs he
    have hf : p s + 1 = q s := by
      rw [hpt s hs.le, hqt s hs.le, hq0, face_iff, he]
    rw [stepsOf_move_iff_plus p s (hp1 s hs), stepsOf_move_iff_minus q s (hq1 s hs)]
    exact hboth1 s hs hf
  rcases approach_counts (m + 3) N d (by omega) hN hd1 hdR (stepsOf p) (stepsOf q) rfl rfl
      (fun s _ => stepsOf_unit p s) (fun s _ => stepsOf_unit q s) hprogC hbothC with
    hcov | ⟨hsa, hsb, hf⟩ | ⟨hsa, hsb, hmet, hbig⟩
  · intro v
    obtain ⟨s, hs, hv⟩ := approach_geom p q d (2 * N - 4) hq0 hpt hqt hcov v
    exact ⟨s, by omega, hv⟩
  · -- both stayed: face to face at `T1`, then they move apart
    rw [stayWindow_stepsOf_iff] at hsa hsb
    have hph := hbnc hsa hsb
    have hface : p (2 * N - 4) + 1 = q (2 * N - 4) := by
      rw [hpt _ le_rfl, hqt _ le_rfl, hq0, face_iff, hf]
    have hc := apart_cover (fun s => q (2 * N - 4 + s)) (fun s => p (2 * N - 4 + s))
      (N - 2) 1 le_rfl (by omega)
      (by simp only [Nat.add_zero, Nat.cast_one]; exact hface.symm)
      (fun s hs => by
        simpa only [Nat.add_assoc] using (hph (2 * N - 4 + s) (by omega) (by omega)).1)
      (fun s hs => by
        simpa only [Nat.add_assoc] using (hph (2 * N - 4 + s) (by omega) (by omega)).2.1)
      (fun s hs => by
        simpa only [Nat.add_assoc] using (hph (2 * N - 4 + s) (by omega) (by omega)).2.2)
    intro v
    obtain ⟨s, hs, hv⟩ := hc v
    refine ⟨2 * N - 4 + s, by omega, ?_⟩
    rcases hv with hv | hv
    · exact Or.inr hv
    · exact Or.inl hv
  · -- neither stayed: they keep their directions until `3N - 6`
    rw [stayWindow_stepsOf_iff] at hsa hsb
    have hph := hfwd hsa hsb
    have hp2 : ∀ s < 3 * N - 6, p (s + 1) = p s ∨ p (s + 1) = p s + 1 := by
      intro s hs
      by_cases h1 : s < 2 * N - 4
      · exact hp1 s h1
      · exact (hph s (by omega) hs).1
    have hq2 : ∀ s < 3 * N - 6, q (s + 1) = q s ∨ q (s + 1) = q s - 1 := by
      intro s hs
      by_cases h1 : s < 2 * N - 4
      · exact hq1 s h1
      · exact (hph s (by omega) hs).2.1
    have hpt2 := plus_track p (3 * N - 6) hp2
    have hqt2 := minus_track q (3 * N - 6) hq2
    have hfc := forward_counts (m + 3) d (2 * N - 4) (3 * N - 6) (by omega)
      (stepsOf p) (stepsOf q) (fun s _ _ => stepsOf_unit p s) (fun s _ _ => stepsOf_unit q s)
      (by
        intro s hs1 hs2 hne hlt
        have hnf : p s + 1 ≠ q s := by
          rw [hpt2 s hs2.le, hqt2 s hs2.le, hq0, Ne, face_iff]
          intro h
          exact hne (natCast_eq_small _ _ hdR hlt h)
        have hmp := stepsOf_unit p s
        have hmq := stepsOf_unit q s
        rcases (hph s hs1 hs2).2.2 hnf with hm | hm
        · have := (stepsOf_move_iff_plus p s (hp2 s hs2)).mpr hm
          omega
        · have := (stepsOf_move_iff_minus q s (hq2 s hs2)).mpr hm
          omega)
      hmet
    have hcov : ApproachCov (m + 3) d (stepsOf p (3 * N - 6)) (stepsOf q (3 * N - 6)) := by
      intro k hk
      omega
    exact approach_geom p q d (3 * N - 6) hq0 hpt2 hqt2 hcov

end Counting

end MobilityMatters.Assemble.DynamicRing
