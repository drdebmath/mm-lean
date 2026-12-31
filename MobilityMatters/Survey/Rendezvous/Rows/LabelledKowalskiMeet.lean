module

public import MobilityMatters.Theorems.UniversalExploration.Definitions
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Hub task #2136 piece: the solo runs of `kStep` meet within `kB c n λ` own rounds under every pair of wake-up rounds.

| source | Lean name | status |
|---|---|---|
| [Kowalski2008Meet] polynomial meeting of the solo runs (any delay), with a UXS of length `C (N+1)^6` | `solo_meet_poly` | PROVED (from `IsUXS U C` and `ScheduleFacts U`, the hypotheses of the stub) |
| prefix code: distinct positive labels differ at an index `< 2 size(min) + 2` | `codeW_differ` | PROVED |

Argument: `A` wakes first, `τ = wB - wA`. If `τ ≥ P i0 + bl i0` (`n < 2^i0`), the walking segment `0`
of phase `i0` of `A` visits `sB` while `B` is still dormant there. Otherwise, at phase
`k ≥ k1, k2` with `bl k ≥ P (i0 + 1) > τ` and `m + 1 ≤ 8^k`, in segment `m + 1` (where the codes
differ) one agent walks a half that lies inside the other's waiting segment. The arithmetic gives
`P (k + 1) ≤ 2^50 C ((log₂ λ + 1)^3 + n^15 (log₂ n)^12 + 1)`.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.KowalskiMeet

open MobilityMatters.Survey.Rendezvous.Rows.KowalskiDefs

/-- Odd positions of the code word of label `ℓ`: position `2t+1` is a marker bit, true exactly when `t < size ℓ`. It marks the length of the label, and is used in `codeW_differ` when the sizes of the two labels differ. -/
theorem codeW_odd (ℓ t : ℕ) : codeW ℓ (2 * t + 1) = decide (t < Nat.size ℓ) := by
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  unfold codeW
  simp only [h1, h2, ↓reduceIte]

/-- Even positions of the code word of label `ℓ`: position `2t` carries the binary digit of `ℓ` at index `size ℓ - 1 - t` (most significant first), and is false for `t ≥ size ℓ`. Used in `codeW_differ` when the two labels have equal size and differ in some bit. -/
theorem codeW_even (ℓ t : ℕ) :
    codeW ℓ (2 * t) = (decide (t < Nat.size ℓ) && Nat.testBit ℓ (Nat.size ℓ - 1 - t)) := by
  have h1 : ¬ (2 * t) % 2 = 1 := by omega
  have h2 : (2 * t) / 2 = t := by omega
  unfold codeW
  simp only [h1, h2, ↓reduceIte]

/-- **Distinct positive labels have different code words at an index `< 2 size(min) + 2`.** -/
theorem codeW_differ (a b : ℕ) (hab : a ≠ b) :
    ∃ m, m + 1 ≤ 2 * (Nat.log2 (min a b) + 1) + 2 ∧ codeW a m ≠ codeW b m := by
  have hs : Nat.size (min a b) ≤ Nat.log2 (min a b) + 1 := Nat.size_le.2 Nat.lt_log2_self
  have hsm : Nat.size (min a b) = min (Nat.size a) (Nat.size b) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (Nat.size_le_size h)]
    · rw [min_eq_right h, min_eq_right (Nat.size_le_size h)]
  rcases lt_trichotomy (Nat.size a) (Nat.size b) with h | h | h
  · rw [hsm, min_eq_left h.le] at hs
    refine ⟨2 * Nat.size a + 1, by omega, ?_⟩
    rw [codeW_odd, codeW_odd]
    simp [h]
  · rw [hsm, ← h, min_self] at hs
    obtain ⟨i, hi⟩ : ∃ i, Nat.testBit a i ≠ Nat.testBit b i := by
      by_contra hc
      push Not at hc
      exact hab (Nat.eq_of_testBit_eq hc)
    have his : i < Nat.size a := by
      by_contra hc
      push Not at hc
      have hc' : Nat.size b ≤ i := by rw [← h]; exact hc
      apply hi
      rw [Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) hc)),
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) hc'))]
    refine ⟨2 * (Nat.size a - 1 - i), by omega, ?_⟩
    rw [codeW_even, codeW_even, ← h, show Nat.size a - 1 - (Nat.size a - 1 - i) = i by omega]
    simp [show Nat.size a - 1 - i < Nat.size a by omega, hi]
  · rw [hsm, min_eq_right h.le] at hs
    refine ⟨2 * Nat.size b + 1, by omega, ?_⟩
    rw [codeW_odd, codeW_odd]
    simp [h]

/-- The number of segments per phase is a cube: `M k = (2 ^ k) ^ 3`. Used in the phase-cost bounds `term_le` and `P_le`. -/
theorem M_eq (k : ℕ) : M k = (2 ^ k) ^ 3 := by
  rw [M, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- The number of segments per phase as a power of two: `M k = 2 ^ (3 * k)`. Used in `dir` to compare `m + 1` with `M k` through exponents. -/
theorem M_eq' (k : ℕ) : M k = 2 ^ (3 * k) := by
  rw [M, pow_mul]
  norm_num

/-- One phase costs at most `2^10 C 2^(9k)` rounds. -/
theorem term_le (U : ℕ → List ℕ) (C : ℕ) (hC : 1 ≤ C)
    (hlen : ∀ N, (U N).length = C * (N + 1) ^ 6) (k : ℕ) :
    (M k + 1) * (2 * bl U k) ≤ 2 ^ 10 * C * (2 ^ k) ^ 9 := by
  have hb : bl U k = 1 + 2 * (C * (2 ^ k + 1) ^ 6) := by rw [bl, hlen]
  rw [M_eq, hb]
  have hX : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  generalize 2 ^ k = X at hX ⊢
  have h1 : (X + 1) ^ 6 ≤ 64 * X ^ 6 := by
    calc (X + 1) ^ 6 ≤ (2 * X) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      _ = 64 * X ^ 6 := by ring
  have h2 : 1 ≤ C * X ^ 6 := by
    simpa using Nat.mul_le_mul hC (Nat.one_le_pow 6 X hX)
  have h3 : C * (X + 1) ^ 6 ≤ C * (64 * X ^ 6) := Nat.mul_le_mul_left C h1
  have hbl : 1 + 2 * (C * (X + 1) ^ 6) ≤ 256 * (C * X ^ 6) := by nlinarith
  have h4 : X ^ 3 + 1 ≤ 2 * X ^ 3 := by
    have := Nat.one_le_pow 3 X hX
    omega
  calc (X ^ 3 + 1) * (2 * (1 + 2 * (C * (X + 1) ^ 6)))
      ≤ (2 * X ^ 3) * (2 * (256 * (C * X ^ 6))) := Nat.mul_le_mul h4 (by omega)
    _ = 2 ^ 10 * C * X ^ 9 := by ring

/-- The start of phase `k + 1` is at most `2^11 C 2^(9k)`. -/
theorem P_le (U : ℕ → List ℕ) (C : ℕ) (hC : 1 ≤ C)
    (hlen : ∀ N, (U N).length = C * (N + 1) ^ 6) : ∀ k, P U (k + 1) ≤ 2 ^ 11 * C * (2 ^ k) ^ 9
  | 0 => by
    have ht := term_le U C hC hlen 0
    have h0 : P U 0 = 0 := rfl
    show P U 0 + (M 0 + 1) * (2 * bl U 0) ≤ _
    rw [h0]
    rw [pow_zero, one_pow, mul_one] at ht ⊢
    linarith
  | k + 1 => by
    have ih := P_le U C hC hlen k
    have ht := term_le U C hC hlen (k + 1)
    have e : (2 ^ (k + 1)) ^ 9 = 512 * (2 ^ k) ^ 9 := by rw [pow_succ]; ring
    rw [e] at ht ⊢
    show P U (k + 1) + (M (k + 1) + 1) * (2 * bl U (k + 1)) ≤ _
    nlinarith [Nat.zero_le (C * (2 ^ k) ^ 9)]

/-- Elementary arithmetic bound `n ^ 15 ≤ n ^ 15 * (log₂ n) ^ 12 + 1`: for `n ≥ 2` the logarithm is at least `1`, and for `n < 2` the case is checked directly. Used in `dir` to bound the meeting time by the `kB` expression. -/
theorem pow15_le (n : ℕ) : n ^ 15 ≤ n ^ 15 * Nat.log2 n ^ 12 + 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h1 : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 (by simpa using h)
    have h2 := Nat.mul_le_mul_left (n ^ 15) (Nat.one_le_pow 12 _ h1)
    omega

open MobilityMatters.Graphs.AgentsRound in
/-- **One direction**: `A` wakes no later than `B`. -/
theorem dir (U : ℕ → List ℕ) (C : ℕ) (hU : IsUXS U C) (hS : ScheduleFacts U)
    {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (la lb : ℕ) (hab : la ≠ lb)
    (sA sB : V) (wA wB : ℕ) (hw : wA ≤ wB) :
    ∃ r, r - wA ≤ kB (2 ^ 50 * C) (Fintype.card V) (min la lb) ∧
      r - wB ≤ kB (2 ^ 50 * C) (Fintype.card V) (min la lb) ∧
      posAt G U la sA wA r = posAt G U lb sB wB r := by
  obtain ⟨hC, hlen, hexp⟩ := hU
  obtain ⟨n, hn_def⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  have hn : 1 ≤ n := by rw [← hn_def]; exact Fintype.card_pos_iff.2 ⟨sA⟩
  have hP : ∀ k, P U (k + 1) = P U k + (M k + 1) * (2 * bl U k) := fun k => rfl
  have hbl : ∀ k, bl U k = 1 + 2 * (C * (2 ^ k + 1) ^ 6) := fun k => by rw [bl, hlen]
  have hlenk : ∀ k, (U (2 ^ k)).length < bl U k := fun k => by unfold bl; omega
  have hPge : ∀ k, P U k + bl U k ≤ P U (k + 1) := fun k => by
    rw [hP]
    have : bl U k ≤ (M k + 1) * (2 * bl U k) := by nlinarith [Nat.zero_le (M k * bl U k)]
    omega
  have Pmono : Monotone (P U) :=
    monotone_nat_of_le_succ fun j => by rw [hP]; exact Nat.le_add_right _ _
  obtain ⟨i0, hi0, hi0'⟩ : ∃ i0, n < 2 ^ i0 ∧ 2 ^ i0 ≤ 2 * n :=
    ⟨Nat.log2 n + 1, Nat.lt_log2_self, by
      rw [pow_succ]; have := Nat.log2_self_le (by omega : n ≠ 0); omega⟩
  obtain ⟨m, hm, hcode⟩ := codeW_differ la lb hab
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 (min la lb) + 1 = L := ⟨_, rfl⟩
  rw [hL] at hm
  have hL1 : 1 ≤ L := by omega
  obtain ⟨k1, hk1a, hk1b⟩ : ∃ k1, 9 * i0 + 10 ≤ 6 * k1 ∧ 9 * k1 ≤ 15 * i0 + 24 :=
    ⟨(5 * i0 + 8) / 3, by omega, by omega⟩
  obtain ⟨k2, hk2a, hk2b⟩ : ∃ k2, 2 * L + 2 < 2 ^ (3 * k2) ∧ 2 ^ (3 * k2) ≤ 8 * (2 * L + 2) := by
    refine ⟨Nat.log2 (2 * L + 2) / 3 + 1, ?_, ?_⟩
    · have h1 := Nat.lt_log2_self (n := 2 * L + 2)
      have h2 : 2 ^ (Nat.log2 (2 * L + 2) + 1) ≤ 2 ^ (3 * (Nat.log2 (2 * L + 2) / 3 + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have h1 : 2 ^ (3 * (Nat.log2 (2 * L + 2) / 3 + 1)) ≤ 2 ^ (Nat.log2 (2 * L + 2) + 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.log2_self_le (by omega : 2 * L + 2 ≠ 0)
      rw [pow_add, show (2 : ℕ) ^ 3 = 8 from rfl] at h1
      omega
  obtain ⟨k, hkk1, hkk2, hk⟩ : ∃ k, k1 ≤ k ∧ k2 ≤ k ∧ (k = k1 ∨ k = k2) :=
    ⟨max k1 k2, le_max_left _ _, le_max_right _ _, max_choice k1 k2⟩
  have hmk : m + 1 ≤ M k := by
    have : 2 ^ (3 * k2) ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [M_eq']
    omega
  have hnk : n ≤ 2 ^ k := by
    have : 2 ^ i0 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbig : P U (i0 + 1) ≤ bl U k := by
    have h1 := P_le U C hC hlen i0
    have h2 : (2 ^ i0) ^ 9 * 2 ^ 10 ≤ (2 ^ k) ^ 6 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 ^ k) ^ 6 ≤ (2 ^ k + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h4 := Nat.mul_le_mul_left C (h2.trans h3)
    rw [hbl k]
    nlinarith [h1, h4]
  have hseg : segStart U k (m + 1) 0 + 2 * bl U k ≤ P U (k + 1) := by
    have := Nat.mul_le_mul_right (2 * bl U k) (show m + 1 + 1 ≤ M k + 1 by omega)
    rw [hP]
    simp only [segStart]
    nlinarith [this]
  have hfin : P U (k + 1) ≤ kB (2 ^ 50 * C) n (min la lb) := by
    have h1 := P_le U C hC hlen k
    have hA : (2 ^ k1) ^ 9 ≤ 2 ^ 39 * n ^ 15 := by
      calc (2 ^ k1) ^ 9 = 2 ^ (9 * k1) := by rw [← pow_mul, Nat.mul_comm k1 9]
        _ ≤ 2 ^ (15 * i0 + 24) := Nat.pow_le_pow_right (by norm_num) hk1b
        _ = (2 ^ i0) ^ 15 * 2 ^ 24 := by rw [pow_add, Nat.mul_comm 15 i0, pow_mul]
        _ ≤ (2 * n) ^ 15 * 2 ^ 24 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi0' 15)
        _ = 2 ^ 39 * n ^ 15 := by ring
    have hB : (2 ^ k2) ^ 9 ≤ 2 ^ 15 * L ^ 3 := by
      have e : (2 ^ k2) ^ 9 = (2 ^ (3 * k2)) ^ 3 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      calc (2 ^ k2) ^ 9 = (2 ^ (3 * k2)) ^ 3 := e
        _ ≤ (8 * (2 * L + 2)) ^ 3 := Nat.pow_le_pow_left hk2b 3
        _ ≤ (8 * (4 * L)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 2 ^ 15 * L ^ 3 := by ring
    have hK : (2 ^ k) ^ 9 ≤ (2 ^ k1) ^ 9 + (2 ^ k2) ^ 9 := by
      rcases hk with rfl | rfl
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_left _ _
    have hCK := Nat.mul_le_mul_left C (hK.trans (Nat.add_le_add hA hB))
    have hCN := Nat.mul_le_mul_left C (pow15_le n)
    unfold kB
    rw [hL]
    nlinarith [Nat.zero_le (C * L ^ 3), Nat.zero_le (C * n ^ 15)]
  rw [hn_def]
  have hcard : ∀ N, n ≤ N → Fintype.card V ≤ N := fun N h => by rw [hn_def]; exact h
  by_cases hτ : P U i0 + bl U i0 ≤ wB - wA
  · obtain ⟨j, hj, hjv⟩ := hexp (2 ^ i0) G H compat hconn (hcard _ hi0.le) sA sB
    have hpos := hS.1 G la sA i0 0 0 j (Nat.zero_le _) (Nat.zero_le _) (by simp [walks]) hj
    have hs0 : segStart U i0 0 0 = P U i0 := by simp [segStart]
    rw [hs0] at hpos
    have hl := hlenk i0
    have hstep := hPge i0
    have hmono : P U (i0 + 1) ≤ P U (k + 1) := Pmono (by omega)
    refine ⟨wA + (P U i0 + j), by omega, by omega, ?_⟩
    unfold posAt
    rw [show wA + (P U i0 + j) - wA = P U i0 + j by omega,
      show wA + (P U i0 + j) - wB = 0 by omega, hpos, hjv]
    rfl
  · push Not at hτ
    have hstep := hPge i0
    have hτk : wB - wA < bl U k := by omega
    have hs1 : segStart U k (m + 1) 1 = segStart U k (m + 1) 0 + bl U k := by
      simp only [segStart]; ring
    have hl := hlenk k
    have hwk : ∀ ℓ, walks ℓ (m + 1) = codeW ℓ m := fun ℓ => by simp [walks]
    have hck := hcard _ hnk
    cases ha' : codeW la m <;> cases hb' : codeW lb m
    · exact absurd (ha'.trans hb'.symm) hcode
    · obtain ⟨j, hj, hjv⟩ := hexp (2 ^ k) G H compat hconn hck sB sA
      have hpos := hS.1 G lb sB k (m + 1) 0 j hmk (Nat.zero_le _) (by rw [hwk, hb']) hj
      have hstay := hS.2 G la sA k (m + 1) (wB - wA + j) hmk (by rw [hwk, ha']) (by omega)
      refine ⟨wB + (segStart U k (m + 1) 0 + j), by omega, by omega, ?_⟩
      unfold posAt
      rw [show wB + (segStart U k (m + 1) 0 + j) - wA =
          segStart U k (m + 1) 0 + (wB - wA + j) by omega,
        show wB + (segStart U k (m + 1) 0 + j) - wB = segStart U k (m + 1) 0 + j by omega,
        hstay, hpos, hjv]
    · obtain ⟨j, hj, hjv⟩ := hexp (2 ^ k) G H compat hconn hck sA sB
      have hpos := hS.1 G la sA k (m + 1) 1 j hmk le_rfl (by rw [hwk, ha']) hj
      have hstay := hS.2 G lb sB k (m + 1) (bl U k + j - (wB - wA)) hmk (by rw [hwk, hb'])
        (by omega)
      refine ⟨wA + (segStart U k (m + 1) 1 + j), by omega, by omega, ?_⟩
      unfold posAt
      rw [show wA + (segStart U k (m + 1) 1 + j) - wA = segStart U k (m + 1) 1 + j by omega,
        show wA + (segStart U k (m + 1) 1 + j) - wB =
          segStart U k (m + 1) 0 + (bl U k + j - (wB - wA)) by omega,
        hstay, hpos, hjv]
    · exact absurd (ha'.trans hb'.symm) hcode

/-- **The solo runs meet in polynomial time, whatever the delay.** -/
theorem solo_meet_poly (U : ℕ → List ℕ) (C : ℕ) (hU : IsUXS U C) (hS : ScheduleFacts U) :
    ∃ c, SoloMeetBound U c := by
  refine ⟨2 ^ 50 * C, ?_⟩
  unfold SoloMeetBound
  intro V _ D G H compat hconn la lb _ _ hab sA sB wA wB
  rcases le_total wA wB with h | h
  · exact dir U C hU hS G H compat hconn la lb hab sA sB wA wB h
  · obtain ⟨r, h1, h2, h3⟩ := dir U C hU hS G H compat hconn lb la (Ne.symm hab) sB sA wB wA h
    exact ⟨r, by rw [min_comm]; exact h2, by rw [min_comm]; exact h1, h3.symm⟩

end MobilityMatters.Survey.Rendezvous.Rows.KowalskiMeet
