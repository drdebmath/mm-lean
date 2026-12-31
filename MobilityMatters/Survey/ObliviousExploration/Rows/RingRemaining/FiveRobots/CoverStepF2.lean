module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.CoverDefs
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.CoverStepF1

@[expose] public section

/-!
# Five robots on rings of size coprime with 5: the shapes ShF2, ShF2m and ShG are kept

Part of hub task 1907 (coverage for hub task 1893, [Lamani2010Ring] arXiv 0910.0832v1, main
theorem p.11).  Rounds from the tower-of-two shapes `ShF2` (gaps `(0,a,b,1,2)`) and its mirror `ShF2m`, and from the symmetric shape `ShG` (gaps `(0,a,b,c,d)`, `a + b = c + d`, rule D).  The definitions (`CovInv`, the shapes, `loStep`, `hiStep`, `Clean`) are in
`CoverDefs.lean`; `Allowed`, `zeros`, `fwdReading`, `bwdReading` in `Termination.lean`.  Evidence:
`ownscratch/lane7/lean_inv.py` (same definitions, every gap tuple and allowed round, worst-case
windows `(1,1)`, `(2,1)`, `(1,2)` or clean) finds no failure for `n = 6..18`.

| Item | Lean | Status |
|---|---|---|
| round from `ShF2` | `covInv_step_f2` | PROVED |
| round from `ShF2m` | `covInv_step_f2m` | PROVED |
| round from `ShG` | `covInv_step_g` | PROVED |

Proof (hub task 1915). The tower robots never move (`cs_tw_off`, CoverStepF1.lean). Gaps
`(0,a,b,c,d)` from `k`; robot `k+2` reads F forward (`b ≥ 2, c = 1, d = 2`) or A1/D backward
(`a ≥ 3`), robot `k+3` reads A2 forward (`c, d ≥ 2, a = 1`) or backward (`a, b ≥ 2, d = 1`),
robot `k+4` reads A1/D forward (`d ≥ 3`) or F backward (`c ≥ 2, b = 1, a = 2`). `ShF2`: only
robot `k+2` may move (forward), result `ShF2` at `k`. `ShF2m`: only robot `k+4` may move
(backward), result `ShF2m` at `k`. `ShG`: result `ShG` at `k` if robot `k+3` stays, `ShF1` at `k`
if it moves forward, `ShF1m` at `k` if it moves backward. Windows only need the lower bounds
`loStep ≥ lo - m`, `hiStep ≥ hi + m`, `≥ 1`. Axioms (hub audit): only `propext`,
`Classical.choice`, `Quot.sound`. Imports: CoverDefs and its sibling CoverStepF1 (closure =
CoverDefs' + 2).
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots

/-- Window lower bounds after a round. -/
theorem cf2_win (m : Fin 5 → ℤ) (lo hi : Fin 5 → ℕ) (j : Fin 5) :
    ((lo j : ℤ) - m j ≤ (loStep m lo j : ℤ) ∧ 1 ≤ loStep m lo j) ∧
      ((hi j : ℤ) + m (j + 1) ≤ (hiStep m hi j : ℤ) ∧ 1 ≤ hiStep m hi j) := by
  have h1 := le_max_left (((lo j : ℤ) - m j).toNat) 1
  have h2 := le_max_right (((lo j : ℤ) - m j).toNat) 1
  have h3 := le_max_left (((hi j : ℤ) + m (j + 1)).toNat) 1
  have h4 := le_max_right (((hi j : ℤ) + m (j + 1)).toNat) 1
  unfold loStep hiStep
  omega

/-- round from `ShF2`: keeps `CovInv` -/
theorem covInv_step_f2 {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) {g g' lo hi : Fin 5 → ℕ}
    {m : Fin 5 → ℤ} (hs : ∑ k, g k = n) (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k)
    {k : Fin 5} (h : ShF2 g lo hi k) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have _hn := hn
  have _hco := hco
  have _hs := hs
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hc, hd, c1, c4⟩ := h
  simp only [Clean] at c1 c4
  obtain ⟨Z0, Z1⟩ := cs_tw_off t0 (by omega) (by omega) m hm
  have R2 : m (k + 2) = 0 ∨ (m (k + 2) = 1 ∧ 2 ≤ g (k + 2)) := by
    have M := hm (k + 2)
    rw [cd_f2 g k (by omega), cd_b2 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R3 : m (k + 3) = 0 := by
    have M := hm (k + 3)
    rw [cd_f3 g k (by omega), cd_b3 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R4 : m (k + 4) = 0 := by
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
  have W0 := cf2_win m lo hi k
  have W1 := cf2_win m lo hi (k + 1)
  rw [(cd_n1 k).2.1] at W1
  have W2 := cf2_win m lo hi (k + 2)
  rw [(cd_n2 k).2.1] at W2
  have W3 := cf2_win m lo hi (k + 3)
  rw [(cd_n3 k).2.1] at W3
  have W4 := cf2_win m lo hi (k + 4)
  rw [(cd_n4 k).2.1] at W4
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  unfold CovInv
  refine Or.inr ⟨k, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
  simp only [ShF2, Tw1, Clean]
  rcases R2 with e2 | ⟨e2, f2⟩ <;> omega

/-- round from `ShF2m`: keeps `CovInv` -/
theorem covInv_step_f2m {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) {g g' lo hi : Fin 5 → ℕ}
    {m : Fin 5 → ℤ} (hs : ∑ k, g k = n) (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k)
    {k : Fin 5} (h : ShF2m g lo hi k) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have _hn := hn
  have _hco := hco
  have _hs := hs
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hb, ha, c1, c4⟩ := h
  simp only [Clean] at c1 c4
  obtain ⟨Z0, Z1⟩ := cs_tw_off t0 (by omega) (by omega) m hm
  have R2 : m (k + 2) = 0 := by
    have M := hm (k + 2)
    rw [cd_f2 g k (by omega), cd_b2 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R3 : m (k + 3) = 0 := by
    have M := hm (k + 3)
    rw [cd_f3 g k (by omega), cd_b3 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R4 : m (k + 4) = 0 ∨ (m (k + 4) = -1 ∧ 2 ≤ g (k + 3)) := by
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
  have W0 := cf2_win m lo hi k
  have W1 := cf2_win m lo hi (k + 1)
  rw [(cd_n1 k).2.1] at W1
  have W2 := cf2_win m lo hi (k + 2)
  rw [(cd_n2 k).2.1] at W2
  have W3 := cf2_win m lo hi (k + 3)
  rw [(cd_n3 k).2.1] at W3
  have W4 := cf2_win m lo hi (k + 4)
  rw [(cd_n4 k).2.1] at W4
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  unfold CovInv
  refine Or.inr ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
  simp only [ShF2m, Tw1, Clean]
  rcases R4 with e4 | ⟨e4, f4⟩ <;> omega

/-- round from `ShG`: keeps `CovInv` -/
theorem covInv_step_g {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) {g g' lo hi : Fin 5 → ℕ}
    {m : Fin 5 → ℤ} (hs : ∑ k, g k = n) (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k)
    {k : Fin 5} (h : ShG g lo hi k) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have _hn := hn
  have _hco := hco
  have _hs := hs
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hsum, c2, c3, c1, c4⟩ := h
  simp only [Clean] at c1 c2 c3 c4
  obtain ⟨Z0, Z1⟩ := cs_tw_off t0 (by omega) (by omega) m hm
  have R2 : m (k + 2) = 0 ∨ (m (k + 2) = 1 ∧ 2 ≤ g (k + 2) ∧ g (k + 3) = 1 ∧ g (k + 4) = 2) ∨
      (m (k + 2) = -1 ∧ 3 ≤ g (k + 1)) := by
    have M := hm (k + 2)
    rw [cd_f2 g k (by omega), cd_b2 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R3 : m (k + 3) = 0 ∨
      (m (k + 3) = 1 ∧ 2 ≤ g (k + 3) ∧ 2 ≤ g (k + 4) ∧ g (k + 1) = 1) ∨
      (m (k + 3) = -1 ∧ 2 ≤ g (k + 2) ∧ 2 ≤ g (k + 1) ∧ g (k + 4) = 1) := by
    have M := hm (k + 3)
    rw [cd_f3 g k (by omega), cd_b3 g k (by omega)] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R4 : m (k + 4) = 0 ∨ (m (k + 4) = 1 ∧ 3 ≤ g (k + 4)) ∨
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
  have W0 := cf2_win m lo hi k
  have W1 := cf2_win m lo hi (k + 1)
  rw [(cd_n1 k).2.1] at W1
  have W2 := cf2_win m lo hi (k + 2)
  rw [(cd_n2 k).2.1] at W2
  have W3 := cf2_win m lo hi (k + 3)
  rw [(cd_n3 k).2.1] at W3
  have W4 := cf2_win m lo hi (k + 4)
  rw [(cd_n4 k).2.1] at W4
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  unfold CovInv
  rcases R3 with e3 | ⟨e3, f3⟩ | ⟨e3, f3⟩
  · refine Or.inr ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
    simp only [ShG, Tw1, Clean]
    rcases R2 with e2 | ⟨e2, f2⟩ | ⟨e2, f2⟩ <;> rcases R4 with e4 | ⟨e4, f4⟩ | ⟨e4, f4⟩ <;> omega
  · refine Or.inr ⟨k, Or.inr (Or.inl ?_)⟩
    simp only [ShF1, Tw1, Clean]
    rcases R2 with e2 | ⟨e2, f2⟩ | ⟨e2, f2⟩ <;> rcases R4 with e4 | ⟨e4, f4⟩ | ⟨e4, f4⟩ <;> omega
  · refine Or.inr ⟨k, Or.inr (Or.inr (Or.inl ?_))⟩
    simp only [ShF1m, Tw1, Clean]
    rcases R2 with e2 | ⟨e2, f2⟩ | ⟨e2, f2⟩ <;> rcases R4 with e4 | ⟨e4, f4⟩ | ⟨e4, f4⟩ <;> omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots
