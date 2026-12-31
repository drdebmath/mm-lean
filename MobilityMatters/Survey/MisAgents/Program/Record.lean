module

public import MobilityMatters.Survey.MisAgents.Program.Defs
public import MobilityMatters.Survey.Dispersion.IDDFSCodeFacts

@[expose] public section

/-!
# The register of the program `disperseMIS`: decoding and size (hub task 2007)
-/

namespace MobilityMatters.Survey.MisAgents.Program

open MobilityMatters.Survey.Dispersion.IDDFSCode (stEnc stDec)

/-- The code of a colour decodes. -/
theorem colD_colE (c : Col) : colD (colE c) = c := by cases c <;> rfl

/-- **The record decodes.** -/
theorem dec_enc (s : MSt) : dec (enc s) = s := by
  cases s
  simp only [dec, enc, Nat.unpair_pair, MobilityMatters.Survey.Dispersion.IDDFSCode.stDec_stEnc,
    Dispersion.CoverDFS.bd_be, colD_colE]

/-- A number below `2 ^ X` has at most `X` bits. -/
theorem size_lt_le {y X : ℕ} (h : y < 2 ^ X) : Nat.size y ≤ X := Nat.size_le.mpr h

/-- Monotonicity of a size bound. -/
theorem size_mono {x B C : ℕ} (h : Nat.size x ≤ B) (hBC : B ≤ C) : Nat.size x ≤ C := h.trans hBC

/-- **The size of the register**: every field below `2 ^ X` and the walker's code of at most `X`
bits give at most `64 X` bits. -/
theorem size_enc_le (s : MSt) (X : ℕ) (hX : 2 ≤ X) (hdd : Nat.size (stEnc s.dd) ≤ X)
    (hslot : s.slot < 2 ^ X) (hrb : s.rb < 2 ^ X) (hrj : s.rj < 2 ^ X) (hback : s.back < 2 ^ X)
    (hptr : s.ptr < 2 ^ X) (hkn : s.known < 2 ^ X) (hok : s.ok < 2 ^ X) :
    Nat.size (enc s) ≤ 64 * X := by
  have h4 : 4 ≤ 2 ^ X := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have hbe : ∀ b : Bool, Nat.size (Dispersion.CoverDFS.be b) ≤ X := fun b =>
    size_lt_le (by cases b <;> simp only [Dispersion.CoverDFS.be] <;> omega)
  have hcol : Nat.size (colE s.col) ≤ X :=
    size_lt_le (by cases s.col <;> simp [colE] <;> omega)
  -- the first block
  have q1 : Nat.size (Nat.pair s.rj (Dispersion.CoverDFS.be s.ph)) ≤ 2 * X := Dispersion.CoverDFS.size_pair_le (size_lt_le hrj) (hbe _)
  have q2 : Nat.size (Nat.pair s.rb (Nat.pair s.rj (Dispersion.CoverDFS.be s.ph))) ≤ 4 * X :=
    size_mono (Dispersion.CoverDFS.size_pair_le (size_mono (size_lt_le hrb) (by omega)) q1) (by omega)
  have q3 : Nat.size (Nat.pair s.slot (Nat.pair s.rb (Nat.pair s.rj (Dispersion.CoverDFS.be s.ph)))) ≤ 8 * X :=
    size_mono (Dispersion.CoverDFS.size_pair_le (size_mono (size_lt_le hslot) (by omega)) q2) (by omega)
  -- the second block
  have r1 : Nat.size (Nat.pair s.known s.ok) ≤ 2 * X :=
    Dispersion.CoverDFS.size_pair_le (size_lt_le hkn) (size_lt_le hok)
  have r2 : Nat.size (Nat.pair s.ptr (Nat.pair s.known s.ok)) ≤ 4 * X :=
    size_mono (Dispersion.CoverDFS.size_pair_le (size_mono (size_lt_le hptr) (by omega)) r1) (by omega)
  have r3 : Nat.size (Nat.pair s.back (Nat.pair s.ptr (Nat.pair s.known s.ok))) ≤ 8 * X :=
    size_mono (Dispersion.CoverDFS.size_pair_le (size_mono (size_lt_le hback) (by omega)) r2) (by omega)
  have r4 : Nat.size (Nat.pair (colE s.col) (Dispersion.CoverDFS.be s.away)) ≤ 8 * X :=
    size_mono (Dispersion.CoverDFS.size_pair_le hcol (hbe _)) (by omega)
  have r5 := Dispersion.CoverDFS.size_pair_le r4 r3
  have t1 := Dispersion.CoverDFS.size_pair_le (size_mono q3 (show 8 * X ≤ 2 * (8 * X) by omega)) r5
  have t2 := Dispersion.CoverDFS.size_pair_le (size_mono hdd (show X ≤ 2 * (2 * (8 * X)) by omega)) t1
  unfold enc
  exact size_mono t2 (by omega)

/-- `(s + 2) ^ 2 ≤ 8 * 2 ^ s + 8`. -/
theorem sq_le_pow (s : ℕ) : (s + 2) ^ 2 ≤ 8 * 2 ^ s + 8 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    have hs : s < 2 ^ s := Nat.lt_two_pow_self
    have e : (s + 1 + 2) ^ 2 = (s + 2) ^ 2 + 2 * s + 5 := by ring
    rw [e, pow_succ 2 s]
    omega

/-- The square of the size of `k`, plus two, is linear in `k`. -/
theorem size_sq_le (k : ℕ) : (Nat.size k + 2) ^ 2 ≤ 16 * k + 16 := by
  have h1 := sq_le_pow (Nat.size k)
  have h2 : 2 ^ Nat.size k ≤ 2 * k + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.size k) with h | h
    · rw [h]; omega
    · have hn : ¬ Nat.size k ≤ Nat.size k - 1 := by omega
      rw [Nat.size_le] at hn
      have : 2 ^ Nat.size k = 2 * 2 ^ (Nat.size k - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  omega

end MobilityMatters.Survey.MisAgents.Program
