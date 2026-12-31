module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.CoverDefs

@[expose] public section

/-!
# Five robots on rings of size coprime with 5: rounds from a tower-free tuple or a tower of three keep the coverage invariant

Part of hub task 1907 (coverage for hub task 1893, [Lamani2010Ring] arXiv 0910.0832v1, main
theorem p.11).  A round from a tower-free gap tuple gives a tower-free tuple or one of the shapes of `CovInv` (the merge rules S, S3 and simultaneous moves create the tower next to gaps of length `≤ 1`, and the robot's old node, now next to the tower, is visited).  With a tower of three (`Sh3`) only rule T3 moves: a single at distance `≥ 3` steps towards the tower; the tower never moves.  The definitions (`CovInv`, the shapes, `loStep`, `hiStep`, `Clean`) are in
`CoverDefs.lean`; `Allowed`, `zeros`, `fwdReading`, `bwdReading` in `Termination.lean`.  Evidence:
`ownscratch/lane7/lean_inv.py` (same definitions, every gap tuple and allowed round, worst-case
windows `(1,1)`, `(2,1)`, `(1,2)` or clean) finds no failure for `n = 6..18`.

| Item | Lean | Status |
|---|---|---|
| round from a tower-free tuple | `covInv_step_free` | PROVED |
| round from `Sh3` | `covInv_step_sh3` | PROVED |

Proof (hub task 1913). Tower-free: if no new gap is `0` the result is tower-free. Otherwise
take `j` with `g' j = 0` and gaps `x_r = g (j + r)`; then either (A, `c5_A`) robot `j` applies S
forward (`x = (1,1,b,1,d)`, `b ≥ 2`), giving `ShF1` at `j`, or `Sh3` at `j` if robot `j+2` also
applies S backward (`d ≥ 2`); or (B, `c5_B`) robot `j+1` applies S backward
(`x = (1,a,1,c,1)`, `c ≥ 2`), giving `ShF1m` at `j`, or `Sh3` at `j+4` if robot `j+4` also
applies S forward (`a ≥ 2`); or (C, `c5_C`) robots `j`, `j+1` both apply S3 (`x = (2,y,1,1,y)`),
giving `ShG` at `j`. All other robots are idle in each case. `Sh3`: the three tower robots read
a reading starting with `0` (`c5_off`), robot `k+3` may apply T3 backward (`g (k+2) ≥ 3`),
robot `k+4` T3 forward (`g (k+4) ≥ 3`); the result is `Sh3` at `k`. Windows only need
`loStep ≥ lo - m`, `hiStep ≥ hi + m`, `≥ 1` (`c5_win`). Axioms (hub audit): only `propext`,
`Classical.choice`, `Quot.sound`. Imports: CoverDefs only (closure = CoverDefs' + 1).
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots

/-- A reading starting with `0` is not enabled: a robot whose reading begins with a zero gap (a tower) has no move. -/
theorem c5_en0 {t1 t2 t3 t4 : ℕ} : enabled [0, t1, t2, t3, t4] = false := by simp [enabled]

/-- Window lower bounds after a round. -/
theorem c5_win (m : Fin 5 → ℤ) (lo hi : Fin 5 → ℕ) (j : Fin 5) :
    ((lo j : ℤ) - m j ≤ (loStep m lo j : ℤ) ∧ 1 ≤ loStep m lo j) ∧
      ((hi j : ℤ) + m (j + 1) ≤ (hiStep m hi j : ℤ) ∧ 1 ≤ hiStep m hi j) := by
  have h1 := le_max_left (((lo j : ℤ) - m j).toNat) 1
  have h2 := le_max_right (((lo j : ℤ) - m j).toNat) 1
  have h3 := le_max_left (((hi j : ℤ) + m (j + 1)).toNat) 1
  have h4 := le_max_right (((hi j : ℤ) + m (j + 1)).toNat) 1
  unfold loStep hiStep
  omega

/-- Index arithmetic in `Fin 5`: `k + 1 - 2 = k + 4`, `k + 1 - 3 = k + 3` and `k + 1 - 4 = k + 2`. -/
theorem c5_n (k : Fin 5) : k + 1 - 2 = k + 4 ∧ k + 1 - 3 = k + 3 ∧ k + 1 - 4 = k + 2 := by
  revert k; decide

/-- Index arithmetic in `Fin 5`: `r + i - 1 = r + (i - 1)` for `i = 1, 2, 3, 4`. -/
theorem c5_m (r : Fin 5) :
    r + 1 - 1 = r ∧ r + 2 - 1 = r + 1 ∧ r + 3 - 1 = r + 2 ∧ r + 4 - 1 = r + 3 := by
  revert r; decide

/-- If the gap `g (k + 4)` behind robot `k` is nonzero, its forward reading is the five gaps `g k, ..., g (k + 4)` in order. -/
theorem c5_f0 (g : Fin 5 → ℕ) (k : Fin 5) (h : g (k + 4) ≠ 0) :
    fwdReading g k = [g k, g (k + 1), g (k + 2), g (k + 3), g (k + 4)] := by
  rw [cd_fwd_gen g k (by rw [(cd_n0 k).1]; exact h)]

/-- If the gap `g (k + 1)` is nonzero, the backward reading of robot `k + 1` is `[g k, g (k + 4), g (k + 3), g (k + 2), g (k + 1)]`. -/
theorem c5_b1 (g : Fin 5 → ℕ) (k : Fin 5) (h : g (k + 1) ≠ 0) :
    bwdReading g (k + 1) = [g k, g (k + 4), g (k + 3), g (k + 2), g (k + 1)] := by
  obtain ⟨e1, e2, e3⟩ := c5_n k
  rw [cd_bwd_gen g (k + 1) h, (cd_n1 k).1, e1, e2, e3]

/-- The forward reading of a robot whose node has a zero gap behind or ahead starts with `0`. -/
theorem c5_bs0 (g : Fin 5 → ℕ) (r : Fin 5) (h : g (r - 1) = 0 ∨ g r = 0) :
    g (blockStart g r) = 0 := by
  unfold blockStart
  split_ifs <;> omega

/-- The backward reading of a robot whose node has a zero gap behind or ahead starts with `0`. -/
theorem c5_be0 (g : Fin 5 → ℕ) (r : Fin 5) (h : g (r - 1) = 0 ∨ g r = 0) :
    g (blockEnd g r - 1) = 0 := by
  obtain ⟨e1, e2, e3, e4⟩ := c5_m r
  unfold blockEnd
  split_ifs <;> (try simp only [e1, e2, e3, e4]) <;> omega

/-- A robot in a tower (both readings start with `0`) does not move. -/
theorem c5_off {g : Fin 5 → ℕ} {r : Fin 5} (hb : g (blockStart g r) = 0)
    (he : g (blockEnd g r - 1) = 0) (m : Fin 5 → ℤ) (hm : Allowed g m) : m r = 0 := by
  have f : enabled (fwdReading g r) = false := by
    simp only [fwdReading]
    rw [hb]
    exact c5_en0
  have b : enabled (bwdReading g r) = false := by
    simp only [bwdReading]
    rw [he]
    exact c5_en0
  have M := hm r
  rw [f, b] at M
  simpa using M

/-- Case (A): robot `j` applies S forward into gap `j = 1`, robot `j + 1` stays. -/
theorem c5_A {g g' lo hi : Fin 5 → ℕ} {m : Fin 5 → ℤ} (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) (hnz : ∀ k, g k ≠ 0) (j : Fin 5)
    (x0 : g j = 1) (e0 : m j = 1) (e1 : m (j + 1) = 0) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have q0 := hnz j
  have q1 := hnz (j + 1)
  have q2 := hnz (j + 2)
  have q3 := hnz (j + 3)
  have q4 := hnz (j + 4)
  have A : g (j + 1) = 1 ∧ 2 ≤ g (j + 2) ∧ g (j + 3) = 1 := by
    have M := hm j
    rw [c5_f0 g j q4, cd_b0 g j q0] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  obtain ⟨x1, x2, x3⟩ := A
  have R2 : m (j + 2) = 0 ∨ (m (j + 2) = -1 ∧ 2 ≤ g (j + 4)) := by
    have M := hm (j + 2)
    rw [cd_f2 g j q1, cd_b2 g j q2] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R3 : m (j + 3) = 0 := by
    have M := hm (j + 3)
    rw [cd_f3 g j q2, cd_b3 g j q3] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R4 : m (j + 4) = 0 := by
    have M := hm (j + 4)
    rw [cd_f4 g j q3, cd_b4 g j q4] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have G0 := hg' j
  have G1 := hg' (j + 1)
  rw [(cd_n1 j).2.1] at G1
  have G2 := hg' (j + 2)
  rw [(cd_n2 j).2.1] at G2
  have G3 := hg' (j + 3)
  rw [(cd_n3 j).2.1] at G3
  have G4 := hg' (j + 4)
  rw [(cd_n4 j).2.1] at G4
  have W0 := c5_win m lo hi j
  have W1 := c5_win m lo hi (j + 1)
  rw [(cd_n1 j).2.1] at W1
  have W2 := c5_win m lo hi (j + 2)
  rw [(cd_n2 j).2.1] at W2
  have W3 := c5_win m lo hi (j + 3)
  rw [(cd_n3 j).2.1] at W3
  have W4 := c5_win m lo hi (j + 4)
  rw [(cd_n4 j).2.1] at W4
  have p0 := hp j
  have p1 := hp (j + 1)
  have p2 := hp (j + 2)
  have p3 := hp (j + 3)
  have p4 := hp (j + 4)
  unfold CovInv
  rcases R2 with e2 | ⟨e2, f2⟩
  · refine Or.inr ⟨j, Or.inr (Or.inl ?_)⟩
    simp only [ShF1, Tw1, Clean]
    omega
  · refine Or.inr ⟨j, Or.inl ?_⟩
    simp only [Sh3, Clean]
    omega

/-- Case (B): robot `j + 1` applies S backward into gap `j = 1`, robot `j` stays. -/
theorem c5_B {g g' lo hi : Fin 5 → ℕ} {m : Fin 5 → ℤ} (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) (hnz : ∀ k, g k ≠ 0) (j : Fin 5)
    (x0 : g j = 1) (e0 : m j = 0) (e1 : m (j + 1) = -1) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have q0 := hnz j
  have q1 := hnz (j + 1)
  have q2 := hnz (j + 2)
  have q3 := hnz (j + 3)
  have q4 := hnz (j + 4)
  have B : g (j + 4) = 1 ∧ 2 ≤ g (j + 3) ∧ g (j + 2) = 1 := by
    have M := hm (j + 1)
    rw [cd_f1 g j q0, c5_b1 g j q1] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  obtain ⟨x4, x3, x2⟩ := B
  have R2 : m (j + 2) = 0 := by
    have M := hm (j + 2)
    rw [cd_f2 g j q1, cd_b2 g j q2] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R3 : m (j + 3) = 0 := by
    have M := hm (j + 3)
    rw [cd_f3 g j q2, cd_b3 g j q3] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R4 : m (j + 4) = 0 ∨ (m (j + 4) = 1 ∧ 2 ≤ g (j + 1)) := by
    have M := hm (j + 4)
    rw [cd_f4 g j q3, cd_b4 g j q4] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have G0 := hg' j
  have G1 := hg' (j + 1)
  rw [(cd_n1 j).2.1] at G1
  have G2 := hg' (j + 2)
  rw [(cd_n2 j).2.1] at G2
  have G3 := hg' (j + 3)
  rw [(cd_n3 j).2.1] at G3
  have G4 := hg' (j + 4)
  rw [(cd_n4 j).2.1] at G4
  have W0 := c5_win m lo hi j
  have W1 := c5_win m lo hi (j + 1)
  rw [(cd_n1 j).2.1] at W1
  have W2 := c5_win m lo hi (j + 2)
  rw [(cd_n2 j).2.1] at W2
  have W3 := c5_win m lo hi (j + 3)
  rw [(cd_n3 j).2.1] at W3
  have W4 := c5_win m lo hi (j + 4)
  rw [(cd_n4 j).2.1] at W4
  have p0 := hp j
  have p1 := hp (j + 1)
  have p2 := hp (j + 2)
  have p3 := hp (j + 3)
  have p4 := hp (j + 4)
  unfold CovInv
  rcases R4 with e4 | ⟨e4, f4⟩
  · refine Or.inr ⟨j, Or.inr (Or.inr (Or.inl ?_))⟩
    simp only [ShF1m, Tw1, Clean]
    omega
  · refine Or.inr ⟨j + 4, Or.inl ?_⟩
    simp only [Sh3, Clean, (cd_n4 j).2.1, (cd_n4 j).2.2.1, (cd_n4 j).2.2.2.1,
      (cd_n4 j).2.2.2.2.1]
    omega

/-- Case (C): robots `j` and `j + 1` both move into gap `j = 2` (rule S3 on both sides). -/
theorem c5_C {g g' lo hi : Fin 5 → ℕ} {m : Fin 5 → ℤ} (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) (hnz : ∀ k, g k ≠ 0) (j : Fin 5)
    (x0 : g j = 2) (e0 : m j = 1) (e1 : m (j + 1) = -1) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have q0 := hnz j
  have q1 := hnz (j + 1)
  have q2 := hnz (j + 2)
  have q3 := hnz (j + 3)
  have q4 := hnz (j + 4)
  have CF : (2 ≤ g (j + 4) ∧ (g (j + 1) = 1 ∨ g (j + 1) < g (j + 4))) ∨
      (2 ≤ g (j + 1) ∧ g (j + 2) = 1 ∧ g (j + 3) = 1 ∧ g (j + 4) = g (j + 1)) := by
    have M := hm j
    rw [c5_f0 g j q4, cd_b0 g j q0] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have CB : (2 ≤ g (j + 1) ∧ (g (j + 4) = 1 ∨ g (j + 4) < g (j + 1))) ∨
      (2 ≤ g (j + 4) ∧ g (j + 3) = 1 ∧ g (j + 2) = 1 ∧ g (j + 1) = g (j + 4)) := by
    have M := hm (j + 1)
    rw [cd_f1 g j q0, c5_b1 g j q1] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    clear CF
    omega
  have C : g (j + 2) = 1 ∧ g (j + 3) = 1 ∧ 2 ≤ g (j + 1) ∧ g (j + 4) = g (j + 1) := by
    clear q0 q1 q2 q3 q4 hnz hg' hm hp
    rcases CF with ⟨f1, f2 | f2⟩ | ⟨f1, f2, f3, f4⟩ <;>
      rcases CB with ⟨b1, b2 | b2⟩ | ⟨b1, b2, b3, b4⟩ <;> omega
  clear CF CB
  obtain ⟨x2, x3, x1, x4⟩ := C
  have R2 : m (j + 2) = 0 := by
    have M := hm (j + 2)
    rw [cd_f2 g j q1, cd_b2 g j q2] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R3 : m (j + 3) = 0 := by
    have M := hm (j + 3)
    rw [cd_f3 g j q2, cd_b3 g j q3] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have R4 : m (j + 4) = 0 := by
    have M := hm (j + 4)
    rw [cd_f4 g j q3, cd_b4 g j q4] at M
    simp only [enabled, Bool.or_eq_true, decide_eq_true_eq] at M
    omega
  have G0 := hg' j
  have G1 := hg' (j + 1)
  rw [(cd_n1 j).2.1] at G1
  have G2 := hg' (j + 2)
  rw [(cd_n2 j).2.1] at G2
  have G3 := hg' (j + 3)
  rw [(cd_n3 j).2.1] at G3
  have G4 := hg' (j + 4)
  rw [(cd_n4 j).2.1] at G4
  have W0 := c5_win m lo hi j
  have W1 := c5_win m lo hi (j + 1)
  rw [(cd_n1 j).2.1] at W1
  have W2 := c5_win m lo hi (j + 2)
  rw [(cd_n2 j).2.1] at W2
  have W3 := c5_win m lo hi (j + 3)
  rw [(cd_n3 j).2.1] at W3
  have W4 := c5_win m lo hi (j + 4)
  rw [(cd_n4 j).2.1] at W4
  have p0 := hp j
  have p1 := hp (j + 1)
  have p2 := hp (j + 2)
  have p3 := hp (j + 3)
  have p4 := hp (j + 4)
  unfold CovInv
  refine Or.inr ⟨j, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
  simp only [ShG, Tw1, Clean]
  omega

/-- round from a tower-free tuple: keeps `CovInv` -/
theorem covInv_step_free {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) {g g' lo hi : Fin 5 → ℕ}
    {m : Fin 5 → ℤ} (hs : ∑ k, g k = n) (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k)
    (h : zeros g = 0) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have _hn := hn
  have _hco := hco
  have _hs := hs
  have hnz := nz_of_zeros h
  by_cases hz' : ∃ j, g' j = 0
  swap
  · left
    unfold zeros
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hz' ⟨x, hx⟩
  obtain ⟨j, hj⟩ := hz'
  have q0 := hnz j
  have G0 := hg' j
  have mr : ∀ r, m r = 0 ∨ m r = 1 ∨ m r = -1 := fun r => by
    rcases hm r with e | ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  have mj := mr j
  have mj1 := mr (j + 1)
  have O : (g j = 1 ∧ m j = 1 ∧ m (j + 1) = 0) ∨ (g j = 1 ∧ m j = 0 ∧ m (j + 1) = -1) ∨
      (g j = 2 ∧ m j = 1 ∧ m (j + 1) = -1) := by omega
  rcases O with ⟨x0, e0, e1⟩ | ⟨x0, e0, e1⟩ | ⟨x0, e0, e1⟩
  · exact c5_A hp hm hg' hnz j x0 e0 e1
  · exact c5_B hp hm hg' hnz j x0 e0 e1
  · exact c5_C hp hm hg' hnz j x0 e0 e1

/-- round from `Sh3`: keeps `CovInv` -/
theorem covInv_step_sh3 {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) {g g' lo hi : Fin 5 → ℕ}
    {m : Fin 5 → ℤ} (hs : ∑ k, g k = n) (hp : LoHiPos lo hi) (hm : Allowed g m)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k)
    {k : Fin 5} (h : Sh3 g lo hi k) :
    CovInv g' (loStep m lo) (hiStep m hi) := by
  have _hn := hn
  have _hco := hco
  have _hs := hs
  obtain ⟨h0, h1, h2, h3, h4, c3, c2, c4⟩ := h
  simp only [Clean] at c2 c3 c4
  have Z0 : m k = 0 := c5_off (c5_bs0 g k (Or.inr h0)) (c5_be0 g k (Or.inr h0)) m hm
  have Z1 : m (k + 1) = 0 :=
    c5_off (c5_bs0 g (k + 1) (Or.inr h1)) (c5_be0 g (k + 1) (Or.inr h1)) m hm
  have Z2 : m (k + 2) = 0 := by
    have e : g (k + 2 - 1) = 0 := by rw [(cd_n2 k).1]; exact h1
    exact c5_off (c5_bs0 g (k + 2) (Or.inl e)) (c5_be0 g (k + 2) (Or.inl e)) m hm
  have R3 : m (k + 3) = 0 ∨ (m (k + 3) = -1 ∧ 3 ≤ g (k + 2)) := by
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
  have W2 := c5_win m lo hi (k + 2)
  rw [(cd_n2 k).2.1] at W2
  have W3 := c5_win m lo hi (k + 3)
  rw [(cd_n3 k).2.1] at W3
  have W4 := c5_win m lo hi (k + 4)
  rw [(cd_n4 k).2.1] at W4
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  unfold CovInv
  refine Or.inr ⟨k, Or.inl ?_⟩
  simp only [Sh3, Clean]
  rcases R3 with e3 | ⟨e3, f3⟩ <;> rcases R4 with e4 | ⟨e4, f4⟩ <;> omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots
