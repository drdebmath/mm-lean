module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.CoverDefs

@[expose] public section

/-!
# Five robots on rings of size coprime with 5: the shapes ShF1 and ShF1m are kept

Part of hub task 1907 (coverage for hub task 1893, [Lamani2010Ring] arXiv 0910.0832v1, main
theorem p.11).  Rounds from the tower-of-two shapes `ShF1` (gaps `(0,1,b,c,d)`) and its mirror `ShF1m`.  The definitions (`CovInv`, the shapes, `loStep`, `hiStep`, `Clean`) are in
`CoverDefs.lean`; `Allowed`, `zeros`, `fwdReading`, `bwdReading` in `Termination.lean`.  Evidence:
`ownscratch/lane7/lean_inv.py` (same definitions, every gap tuple and allowed round, worst-case
windows `(1,1)`, `(2,1)`, `(1,2)` or clean) finds no failure for `n = 6..18`.

| Item | Lean | Status |
|---|---|---|
| round from `ShF1` | `covInv_step_f1` | PROVED |
| round from `ShF1m` | `covInv_step_f1m` | PROVED |

Proof (hub task 1914). The two tower robots read a reading starting with the zero gap and never
move (`cs_tw_off`). In `ShF1` (gaps `(0,1,b,c,d)` from `k`) only rule F at robot `k+2`
(`b ≥ 2, c = 1, d = 2`), A2 at `k+3` (`c ≥ 2`) and A1 at `k+4` (`d ≥ 3`) can fire, all forward;
the result is `ShF2` at `k` if robot `k+2` moved, else `ShF1` at `k`. In `ShF1m` (gaps
`(0,a,b,c,1)`) only A1 at `k+2` (`a ≥ 3`), A2 at `k+3` (`b ≥ 2`) and F at `k+4`
(`c ≥ 2, b = 1, a = 2`) can fire, all backward; the result is `ShF2m` at `k` if robot `k+4`
moved, else `ShF1m` at `k`. Windows only need the lower bounds `loStep ≥ lo - m`,
`hiStep ≥ hi + m`, `≥ 1`. Axioms (hub audit): only `propext`, `Classical.choice`, `Quot.sound`.
Imports: `CoverDefs.lean` only (closure = CoverDefs' + 1).
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots

/-- Index arithmetic in `Fin 5`: `(k + 1) - 2 = k + 4`, checked for all five values of `k`. -/
theorem cs_n (k : Fin 5) : k + 1 - 2 = k + 4 := by revert k; decide

/-- A reading whose first gap is `0` (`[0, t1, t2, t3, t4]`) is never enabled, for any `t1 .. t4`. -/
theorem cs_en0 {t1 t2 t3 t4 : ℕ} : enabled [0, t1, t2, t3, t4] = false := by simp [enabled]

/-- The two robots of a tower of two at indices `k, k+1` never move. -/
theorem cs_tw_off {g : Fin 5 → ℕ} {k : Fin 5} (h0 : g k = 0) (h1 : g (k + 1) ≠ 0)
    (h4 : g (k + 4) ≠ 0) (m : Fin 5 → ℤ) (hm : Allowed g m) : m k = 0 ∧ m (k + 1) = 0 := by
  have e1 := (cd_n1 k).1
  have e0 := (cd_n0 k).1
  have bs0 : blockStart g k = k := by
    unfold blockStart
    rw [e0]
    simp [h4]
  have be0 : blockEnd g k = k + 1 := by
    unfold blockEnd
    simp [h0, h1]
  have bs1 : blockStart g (k + 1) = k := by
    unfold blockStart
    rw [e1, cs_n k]
    simp [h0, h4]
  have be1 : blockEnd g (k + 1) = k + 1 := by
    unfold blockEnd
    simp [h1]
  have f0 : enabled (fwdReading g k) = false := by
    simp only [fwdReading, bs0, h0]
    exact cs_en0
  have b0 : enabled (bwdReading g k) = false := by
    simp only [bwdReading, be0, e1, h0]
    exact cs_en0
  have f1 : enabled (fwdReading g (k + 1)) = false := by
    simp only [fwdReading, bs1, h0]
    exact cs_en0
  have b1 : enabled (bwdReading g (k + 1)) = false := by
    simp only [bwdReading, be1, e1, h0]
    exact cs_en0
  have M0 := hm k
  have M1 := hm (k + 1)
  rw [f0, b0] at M0
  rw [f1, b1] at M1
  simp at M0 M1
  exact ⟨M0, M1⟩

/-- round from `ShF1`: keeps `CovInv` -/
theorem covInv_step_f1 {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) {g g' lo hi : Fin 5 → ℕ}
    {m : Fin 5 → ℤ} (hs : ∑ k, g k = n) (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k)
    {k : Fin 5} (h : ShF1 g lo hi k) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have _hn := hn
  have _hco := hco
  have _hs := hs
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, ha, hd, c3, c4⟩ := h
  simp only [Clean] at c3 c4
  obtain ⟨Z0, Z1⟩ := cs_tw_off t0 (by omega) (by omega) m hm
  have R2 : m (k + 2) = 0 ∨ (m (k + 2) = 1 ∧ 2 ≤ g (k + 2) ∧ g (k + 3) = 1 ∧ g (k + 4) = 2) := by
    have M := hm (k + 2)
    rw [cd_f2 g k (by omega), cd_b2 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R3 : m (k + 3) = 0 ∨ (m (k + 3) = 1 ∧ 2 ≤ g (k + 3)) := by
    have M := hm (k + 3)
    rw [cd_f3 g k (by omega), cd_b3 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R4 : m (k + 4) = 0 ∨ (m (k + 4) = 1 ∧ 3 ≤ g (k + 4)) := by
    have M := hm (k + 4)
    rw [cd_f4 g k (by omega), cd_b4 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have G0 := hg' k
  have G1 := hg' (k + 1)
  rw [(cd_n1 k).2.1] at G1
  have G2 := hg' (k + 2)
  rw [(cd_n2 k).2.1] at G2
  have G3 := hg' (k + 3)
  rw [(cd_n3 k).2.1] at G3
  have G4 := hg' (k + 4)
  rw [(cd_n4 k).2.1] at G4
  have L : ∀ j, (lo j : ℤ) - m j ≤ (loStep m lo j : ℤ) ∧ 1 ≤ loStep m lo j := fun j => by
    have h1 := le_max_left (((lo j : ℤ) - m j).toNat) 1
    have h2 := le_max_right (((lo j : ℤ) - m j).toNat) 1
    unfold loStep
    omega
  have H : ∀ j, (hi j : ℤ) + m (j + 1) ≤ (hiStep m hi j : ℤ) ∧ 1 ≤ hiStep m hi j := fun j => by
    have h1 := le_max_left (((hi j : ℤ) + m (j + 1)).toNat) 1
    have h2 := le_max_right (((hi j : ℤ) + m (j + 1)).toNat) 1
    unfold hiStep
    omega
  have L0 := L k
  have L1 := L (k + 1)
  have L2 := L (k + 2)
  have L3 := L (k + 3)
  have L4 := L (k + 4)
  have H0 := H k
  have H1 := H (k + 1)
  rw [(cd_n1 k).2.1] at H1
  have H2 := H (k + 2)
  rw [(cd_n2 k).2.1] at H2
  have H3 := H (k + 3)
  rw [(cd_n3 k).2.1] at H3
  have H4 := H (k + 4)
  rw [(cd_n4 k).2.1] at H4
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  clear L H
  unfold CovInv
  rcases R2 with e2 | ⟨e2, f2⟩
  · refine Or.inr ⟨k, Or.inr (Or.inl ?_)⟩
    simp only [ShF1, Tw1, Clean]
    rcases R3 with e3 | ⟨e3, f3⟩ <;> rcases R4 with e4 | ⟨e4, f4⟩ <;> omega
  · refine Or.inr ⟨k, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    simp only [ShF2, Tw1, Clean]
    rcases R3 with e3 | ⟨e3, f3⟩ <;> rcases R4 with e4 | ⟨e4, f4⟩ <;> omega

/-- round from `ShF1m`: keeps `CovInv` -/
theorem covInv_step_f1m {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) {g g' lo hi : Fin 5 → ℕ}
    {m : Fin 5 → ℤ} (hs : ∑ k, g k = n) (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k)
    {k : Fin 5} (h : ShF1m g lo hi k) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have _hn := hn
  have _hco := hco
  have _hs := hs
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hd, ha, c2, c1⟩ := h
  simp only [Clean] at c1 c2
  obtain ⟨Z0, Z1⟩ := cs_tw_off t0 (by omega) (by omega) m hm
  have R2 : m (k + 2) = 0 ∨ (m (k + 2) = -1 ∧ 3 ≤ g (k + 1)) := by
    have M := hm (k + 2)
    rw [cd_f2 g k (by omega), cd_b2 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R3 : m (k + 3) = 0 ∨ (m (k + 3) = -1 ∧ 2 ≤ g (k + 2)) := by
    have M := hm (k + 3)
    rw [cd_f3 g k (by omega), cd_b3 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R4 : m (k + 4) = 0 ∨
      (m (k + 4) = -1 ∧ 2 ≤ g (k + 3) ∧ g (k + 2) = 1 ∧ g (k + 1) = 2) := by
    have M := hm (k + 4)
    rw [cd_f4 g k (by omega), cd_b4 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have G0 := hg' k
  have G1 := hg' (k + 1)
  rw [(cd_n1 k).2.1] at G1
  have G2 := hg' (k + 2)
  rw [(cd_n2 k).2.1] at G2
  have G3 := hg' (k + 3)
  rw [(cd_n3 k).2.1] at G3
  have G4 := hg' (k + 4)
  rw [(cd_n4 k).2.1] at G4
  have L : ∀ j, (lo j : ℤ) - m j ≤ (loStep m lo j : ℤ) ∧ 1 ≤ loStep m lo j := fun j => by
    have h1 := le_max_left (((lo j : ℤ) - m j).toNat) 1
    have h2 := le_max_right (((lo j : ℤ) - m j).toNat) 1
    unfold loStep
    omega
  have H : ∀ j, (hi j : ℤ) + m (j + 1) ≤ (hiStep m hi j : ℤ) ∧ 1 ≤ hiStep m hi j := fun j => by
    have h1 := le_max_left (((hi j : ℤ) + m (j + 1)).toNat) 1
    have h2 := le_max_right (((hi j : ℤ) + m (j + 1)).toNat) 1
    unfold hiStep
    omega
  have L0 := L k
  have L1 := L (k + 1)
  have L2 := L (k + 2)
  have L3 := L (k + 3)
  have L4 := L (k + 4)
  have H0 := H k
  have H1 := H (k + 1)
  rw [(cd_n1 k).2.1] at H1
  have H2 := H (k + 2)
  rw [(cd_n2 k).2.1] at H2
  have H3 := H (k + 3)
  rw [(cd_n3 k).2.1] at H3
  have H4 := H (k + 4)
  rw [(cd_n4 k).2.1] at H4
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  clear L H
  unfold CovInv
  rcases R4 with e4 | ⟨e4, f4⟩
  · refine Or.inr ⟨k, Or.inr (Or.inr (Or.inl ?_))⟩
    simp only [ShF1m, Tw1, Clean]
    rcases R2 with e2 | ⟨e2, f2⟩ <;> rcases R3 with e3 | ⟨e3, f3⟩ <;> omega
  · refine Or.inr ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
    simp only [ShF2m, Tw1, Clean]
    rcases R2 with e2 | ⟨e2, f2⟩ <;> rcases R3 with e3 | ⟨e3, f3⟩ <;> omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots
