module

public import MobilityMatters.Techniques.LinearDispersion.IDDFSCode
public import Mathlib.Data.Nat.BitIndices

@[expose] public section

/-!
# The code of the walker's record without the degree bound: the facts (hub task 2007, shared with 2006)

Decoding (`lDec_lEnc`, `bDec_bEnc`, `stDec_stEnc`) and sizes (`size_lEnc_le`, `size_stEnc_le`) of the
codes of `IDDFSCode.lean`.

Moved from `Survey/Dispersion/IDDFSCodeFacts.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.IDDFSCode

open MobilityMatters.Survey.Dispersion.IDDFS (St stkEnc stkDec)

/-- Every entry of a list is at most its largest entry. -/
theorem le_lmax : ∀ (l : List ℕ), ∀ p ∈ l, p ≤ lmax l
  | [], p, hp => by simp at hp
  | a :: l, p, hp => by
    have ih := le_lmax l
    simp only [lmax, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hp with h | h
    · subst h; exact le_max_left _ _
    · exact (ih p h).trans (le_max_right _ _)

/-- The largest entry of a list whose entries are at most `M` is at most `M`. -/
theorem lmax_le : ∀ (l : List ℕ) (M : ℕ), (∀ p ∈ l, p ≤ M) → lmax l ≤ M
  | [], _, _ => by simp [lmax]
  | a :: l, M, h => by
    have ih := lmax_le l M (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [lmax, List.foldr_cons] at ih ⊢
    exact max_le (h a List.mem_cons_self) ih

/-- **A list decodes.** -/
theorem lDec_lEnc (l : List ℕ) : lDec (lEnc l) = l := by
  simp only [lDec, lEnc, Nat.unpair_pair]
  exact IDDFS.stkDec_stkEnc _ l (le_lmax l)

/-- **A bitmask decodes.** -/
theorem bDec_bEnc (v : ℕ) : bDec (bEnc v) = v := by
  simp only [bDec, bEnc, lDec_lEnc]
  exact Nat.sum_map_two_pow_bitIndices v

/-- **The record of the walker decodes.** -/
theorem stDec_stEnc (s : St) : stDec (stEnc s) = s := by
  cases s
  simp only [stDec, stEnc, Nat.unpair_pair, CoverDFS.bd_be, CoverDFS.od_oe, bDec_bEnc,
    lDec_lEnc]

/-- **The size of the code of a list** with entries at most `M`. -/
theorem size_lEnc_le (l : List ℕ) (M : ℕ) (h : ∀ p ∈ l, p ≤ M) :
    Nat.size (lEnc l) ≤ 2 * ((l.length + 1) * (Nat.size (M + 2) + 1)) := by
  set B := (l.length + 1) * (Nat.size (M + 2) + 1) with hB
  have hm : lmax l ≤ M := lmax_le l M h
  have hM2 : M + 2 < 2 ^ Nat.size (M + 2) := Nat.lt_size_self _
  have hBge : Nat.size (M + 2) ≤ B := by rw [hB]; nlinarith
  have h1 : Nat.size (lmax l) ≤ B := (Nat.size_le_size (by omega : lmax l ≤ M + 2)).trans hBge
  have h2 : Nat.size (stkEnc (lmax l) l) ≤ B := by
    apply Nat.size_le.mpr
    calc stkEnc (lmax l) l < (lmax l + 2) ^ l.length := IDDFS.stkEnc_lt _ l (le_lmax l)
      _ ≤ (2 ^ Nat.size (M + 2)) ^ l.length := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (Nat.size (M + 2) * l.length) := by rw [← pow_mul]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by rw [hB]; nlinarith)
  exact CoverDFS.size_pair_le h1 h2

/-- **The size of the code of the record of the walker**: ports at most `P`, visited labels at
most `N`, at most `c` visited labels and stack entries. -/
theorem size_stEnc_le (s : St) (P N c : ℕ) (hstk : ∀ p ∈ s.stk, p ≤ P)
    (hrp : ∀ p, s.rp = some p → p ≤ P) (hnx : s.nx ≤ P + 1)
    (hvis : ∀ i, s.vis.testBit i = true → i ≤ N) (hc : s.vis.bitIndices.length ≤ c)
    (hlen : s.stk.length ≤ c) :
    Nat.size (stEnc s) ≤ 64 * ((c + 1) * (Nat.size (P + N + 2) + 1)) := by
  set B := (c + 1) * (Nat.size (P + N + 2) + 1) with hB
  have hs : Nat.size (P + N + 2) ≤ B := by rw [hB]; nlinarith
  have small : ∀ x, x ≤ P + N + 2 → Nat.size x ≤ B := fun x hx =>
    (Nat.size_le_size hx).trans hs
  have hbe : ∀ b : Bool, Nat.size (CoverDFS.be b) ≤ B := fun b =>
    small _ (by cases b <;> simp [CoverDFS.be])
  have hoe : Nat.size (CoverDFS.oe s.rp) ≤ B := small _ (by
    cases hr : s.rp with
    | none => simp [CoverDFS.oe]
    | some p => have := hrp p hr; simp [CoverDFS.oe]; omega)
  have hnx' : Nat.size s.nx ≤ B := small _ (by omega)
  have hsN : Nat.size (N + 2) ≤ Nat.size (P + N + 2) := Nat.size_le_size (by omega)
  have hsP : Nat.size (P + 2) ≤ Nat.size (P + N + 2) := Nat.size_le_size (by omega)
  have hb : Nat.size (bEnc s.vis) ≤ 2 * B := by
    have := size_lEnc_le s.vis.bitIndices N
      (fun i hi => hvis i (Nat.mem_bitIndices.mp hi))
    refine this.trans ?_
    rw [hB]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hl : Nat.size (lEnc s.stk) ≤ 2 * B := by
    refine (size_lEnc_le s.stk P hstk).trans ?_
    rw [hB]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  unfold stEnc
  have p := @CoverDFS.size_pair_le
  have a1 := p (hbe s.set) (hbe s.par)
  have a2 := p (hbe s.md) hoe
  have a3 := p a1 a2
  have b1 := p (hnx'.trans (by omega : B ≤ 2 * B)) hb
  have b2 := p b1 (hl.trans (by omega : 2 * B ≤ 2 * (2 * B)))
  have := p (a3.trans (by omega : 2 * (2 * B) ≤ 2 * (2 * (2 * B)))) b2
  omega

end MobilityMatters.Survey.Dispersion.IDDFSCode
