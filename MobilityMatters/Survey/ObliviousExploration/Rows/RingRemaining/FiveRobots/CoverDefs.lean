module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.Termination

@[expose] public section

/-!
# Five robots on rings of size coprime with 5: unvisited windows

Part of hub task 1907 (coverage for hub task 1893, [Lamani2010Ring] arXiv 0910.0832v1, main
theorem p.11).  In the gap form `place n p g` of `Termination.lean`, the nodes of gap `k` not yet
visited form one window: the offsets `lo k ≤ j ≤ g k - hi k` from robot index `k`.  A round `m`
(`Allowed`) moves the window ends by `loStep`/`hiStep`; the gap is `Clean` (no unvisited node)
when `g k < lo k + hi k`, and a clean gap stays clean.  `CovInv` is the coverage invariant:
tower-free, or one of six shapes around the tower (`Sh3`: tower of three; `ShF1`, `ShF1m`, `ShF2`,
`ShF2m`, `ShG`: tower of two), each with the gaps that must already be clean.  Evidence:
`ownscratch/lane7/lean_inv.py` checks these exact definitions (every gap tuple, every allowed
round, worst-case windows) for `n = 6..18`: `CovInv` is closed under rounds, and a terminal
`CovInv` tuple has every gap clean, except the tower-free `(2,2,2,2,2)` at `n = 10`.

| Item | Lean | Status |
|---|---|---|
| windows start | `winSound_start` | PROVED |
| windows follow a round | `winSound_step` | PROVED |
| terminal tuples are clean | `covInv_terminal` | PROVED |

Proof notes (hub task 1912). `winSound_start`: node `y = p + d`, `d < n`, lies in the gap whose
prefix sums bracket `d`. `winSound_step`: `place_shift`; offset `j - m k` is `0` or `g' k` (a new
robot node, `cd_place_succ`) or lies in the new window. `covInv_terminal`: tower-free case
(`cd_free_core`, a maximal gap `x0`): rule P at the robots next to it, then S or S3, unless all
gaps are equal (excluded by `Nat.Coprime n 5`); tower shapes: rules T3 (`Sh3`), F/A1/A2
(`ShF1`, `ShF1m`, `ShF2`, `ShF2m`), A1/D (`ShG`) bound the gaps next to unclean windows by 2.
Helpers: `cd_en` (a disabled reading), `cd_f1`..`cd_b4` (readings at robots `k + c`), `cd_all`.
Axioms (hub axiom audit): only `propext`, `Classical.choice`, `Quot.sound`. Import closure: this
file imports only `Termination.lean` (closure = Termination's + 1).
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots

/-- The lower window end of gap `k` after the round `m`. -/
def loStep (m : Fin 5 → ℤ) (lo : Fin 5 → ℕ) (k : Fin 5) : ℕ := max ((lo k : ℤ) - m k).toNat 1

/-- The upper window end (distance from robot index `k + 1`) of gap `k` after the round `m`. -/
def hiStep (m : Fin 5 → ℤ) (hi : Fin 5 → ℕ) (k : Fin 5) : ℕ := max ((hi k : ℤ) + m (k + 1)).toNat 1

/-- Gap `k` has no unvisited node. -/
def Clean (g lo hi : Fin 5 → ℕ) (k : Fin 5) : Prop := g k < lo k + hi k

/-- Window ends are at least `1`. -/
def LoHiPos (lo hi : Fin 5 → ℕ) : Prop := ∀ k, 1 ≤ lo k ∧ 1 ≤ hi k

/-- Every node outside `V` lies in the window of some gap. -/
def WinSound (n : ℕ) (V : ZMod n → Prop) (p : ZMod n) (g lo hi : Fin 5 → ℕ) : Prop :=
  ∀ y, ¬ V y → ∃ k : Fin 5, ∃ j : ℕ, lo k ≤ j ∧ j + hi k ≤ g k ∧ y = place n p g k + (j : ZMod n)

/-- A tower of three at indices `k, k+1, k+2`, singles at distance `≥ 2`, the middle gap clean,
the node next to the tower on each side visited. -/
def Sh3 (g lo hi : Fin 5 → ℕ) (k : Fin 5) : Prop :=
  g k = 0 ∧ g (k + 1) = 0 ∧ 2 ≤ g (k + 2) ∧ 1 ≤ g (k + 3) ∧ 2 ≤ g (k + 4) ∧
    Clean g lo hi (k + 3) ∧ (Clean g lo hi (k + 2) ∨ 2 ≤ lo (k + 2)) ∧
    (Clean g lo hi (k + 4) ∨ 2 ≤ hi (k + 4))

/-- A tower of two at indices `k, k+1` and three singles. -/
def Tw1 (g : Fin 5 → ℕ) (k : Fin 5) : Prop :=
  g k = 0 ∧ 1 ≤ g (k + 1) ∧ 1 ≤ g (k + 2) ∧ 1 ≤ g (k + 3) ∧ 1 ≤ g (k + 4)

/-- Gaps `(0, 1, b, c, d)`, `d ≥ 2`: gap `c` clean, the node before the tower visited. -/
def ShF1 (g lo hi : Fin 5 → ℕ) (k : Fin 5) : Prop :=
  Tw1 g k ∧ g (k + 1) = 1 ∧ 2 ≤ g (k + 4) ∧ Clean g lo hi (k + 3) ∧
    (Clean g lo hi (k + 4) ∨ 2 ≤ hi (k + 4))

/-- The mirror of `ShF1`: gaps `(0, d, c, b, 1)`, `d ≥ 2`. -/
def ShF1m (g lo hi : Fin 5 → ℕ) (k : Fin 5) : Prop :=
  Tw1 g k ∧ g (k + 4) = 1 ∧ 2 ≤ g (k + 1) ∧ Clean g lo hi (k + 2) ∧
    (Clean g lo hi (k + 1) ∨ 2 ≤ lo (k + 1))

/-- Gaps `(0, a, b, 1, 2)`: only gap `b` may hold unvisited nodes. -/
def ShF2 (g lo hi : Fin 5 → ℕ) (k : Fin 5) : Prop :=
  Tw1 g k ∧ g (k + 3) = 1 ∧ g (k + 4) = 2 ∧ Clean g lo hi (k + 1) ∧ Clean g lo hi (k + 4)

/-- The mirror of `ShF2`: gaps `(0, 2, 1, b, a)`. -/
def ShF2m (g lo hi : Fin 5 → ℕ) (k : Fin 5) : Prop :=
  Tw1 g k ∧ g (k + 2) = 1 ∧ g (k + 1) = 2 ∧ Clean g lo hi (k + 1) ∧ Clean g lo hi (k + 4)

/-- Gaps `(0, a, b, c, d)` with `a + b = c + d`: gaps `b`, `c` clean, the nodes next to the tower
visited. -/
def ShG (g lo hi : Fin 5 → ℕ) (k : Fin 5) : Prop :=
  Tw1 g k ∧ g (k + 1) + g (k + 2) = g (k + 3) + g (k + 4) ∧ Clean g lo hi (k + 2) ∧
    Clean g lo hi (k + 3) ∧ (Clean g lo hi (k + 1) ∨ 2 ≤ lo (k + 1)) ∧
    (Clean g lo hi (k + 4) ∨ 2 ≤ hi (k + 4))

/-- The **coverage invariant**. -/
def CovInv (g lo hi : Fin 5 → ℕ) : Prop :=
  zeros g = 0 ∨ ∃ k, Sh3 g lo hi k ∨ ShF1 g lo hi k ∨ ShF1m g lo hi k ∨ ShF2 g lo hi k ∨
    ShF2m g lo hi k ∨ ShG g lo hi k

/-! ### Helpers (hub task 1912) -/

/-- The prefix sum `pre g 0` is empty, since no index `j : Fin 5` satisfies `j < 0`; hence it is `0` for every gap function `g`. -/
theorem cd_pre0 (g : Fin 5 → ℕ) : pre g 0 = 0 := by simp [pre]

/-- The prefix sum `pre g 1` sums only the gap `g 0` before index `1`, for every gap function `g`. -/
theorem cd_pre1 (g : Fin 5 → ℕ) : pre g 1 = g 0 := by simp [pre]

/-- The prefix sum `pre g 2` sums the gaps `g 0` and `g 1` before index `2`, for every gap function `g`. -/
theorem cd_pre2 (g : Fin 5 → ℕ) : pre g 2 = g 0 + g 1 := by
  simp [pre, Fin.sum_univ_five]

/-- The prefix sum `pre g 3` sums the gaps `g 0`, `g 1` and `g 2` before index `3`, for every gap function `g`. -/
theorem cd_pre3 (g : Fin 5 → ℕ) : pre g 3 = g 0 + g 1 + g 2 := by
  simp [pre, Fin.sum_univ_five, add_assoc]

/-- The prefix sum `pre g 4` sums the gaps `g 0`, `g 1`, `g 2` and `g 3` before index `4`, for every gap function `g`. -/
theorem cd_pre4 (g : Fin 5 → ℕ) : pre g 4 = g 0 + g 1 + g 2 + g 3 := by
  simp [pre, Fin.sum_univ_five, add_assoc]

/-- A node `y = p + d` with `d = pre g k + j` is `place n p g k + j`. -/
theorem cd_repr {n : ℕ} (p y : ZMod n) (g : Fin 5 → ℕ) (k : Fin 5) (d j : ℕ)
    (hd : (d : ZMod n) = y - p) (h : pre g k + j = d) : y = place n p g k + (j : ZMod n) := by
  have h2 : ((pre g k + j : ℕ) : ZMod n) = y - p := by rw [h, hd]
  push_cast at h2
  simp only [place]
  linear_combination -h2

/-- The node after gap `k` is the robot node of index `k + 1`. -/
theorem cd_place_succ {n : ℕ} (p : ZMod n) (g : Fin 5 → ℕ) (hs : ∑ k, g k = n) (k : Fin 5) :
    place n p g (k + 1) = place n p g k + (g k : ZMod n) := by
  have hs5 := hs
  rw [Fin.sum_univ_five] at hs5
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : Fin 5) + 1 = 1 from rfl]
    simp only [place, cd_pre0, cd_pre1, Nat.cast_zero]
    ring
  · rw [show (1 : Fin 5) + 1 = 2 from rfl]
    simp only [place, cd_pre1, cd_pre2, Nat.cast_add]
    ring
  · rw [show (2 : Fin 5) + 1 = 3 from rfl]
    simp only [place, cd_pre2, cd_pre3, Nat.cast_add]
    ring
  · rw [show (3 : Fin 5) + 1 = 4 from rfl]
    simp only [place, cd_pre3, cd_pre4, Nat.cast_add]
    ring
  · rw [show (4 : Fin 5) + 1 = 0 from rfl]
    simp only [place, cd_pre0, cd_pre4, Nat.cast_add, Nat.cast_zero]
    have h5 : ((g 0 + g 1 + g 2 + g 3 + g 4 : ℕ) : ZMod n) = 0 := by
      rw [hs5]; exact ZMod.natCast_self n
    simp only [Nat.cast_add] at h5
    linear_combination -h5

/-- Casting the integer equation `h : (a : ℤ) = b - c` to `ZMod n` gives the corresponding equation in `ZMod n`, with `c` cast from `ℤ`. No hypothesis on `n`, `a`, `b` or `c` is needed beyond `h`. -/
theorem cd_cast {n : ℕ} (a b : ℕ) (c : ℤ) (h : (a : ℤ) = b - c) :
    (a : ZMod n) = (b : ZMod n) - (c : ZMod n) := by
  have h2 := congrArg (Int.cast : ℤ → ZMod n) h
  push_cast at h2
  exact h2

/-- Five properties at `k, …, k + 4` give the property everywhere. -/
theorem cd_all (k : Fin 5) (P : Fin 5 → Prop) (h0 : P k) (h1 : P (k + 1)) (h2 : P (k + 2))
    (h3 : P (k + 3)) (h4 : P (k + 4)) : ∀ j, P j := by
  intro j
  have : j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 ∨ j = k + 4 := by
    clear h0 h1 h2 h3 h4
    revert j k
    decide
  rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- A disabled reading: none of the rules P, S, S3, F, A1, A2, T3, D applies. -/
theorem cd_en {t0 t1 t2 t3 t4 : ℕ} (h : enabled [t0, t1, t2, t3, t4] = false) :
    ¬ (1 ≤ t0 ∧ 1 ≤ t1 ∧ 1 ≤ t2 ∧ 1 ≤ t3 ∧ 1 ≤ t4 ∧ t0 ≤ t4 ∧ 2 ≤ t0 ∧
        (t0 = 2 → t1 = 1 ∨ t1 < t4)) ∧
    ¬ (t0 = 1 ∧ t1 = 1 ∧ 2 ≤ t2 ∧ t3 = 1 ∧ 1 ≤ t4) ∧
    ¬ (t0 = 2 ∧ 2 ≤ t1 ∧ t2 = 1 ∧ t3 = 1 ∧ t4 = t1) ∧
    ¬ (2 ≤ t0 ∧ t1 = 1 ∧ t2 = 2 ∧ t3 = 0 ∧ 1 ≤ t4) ∧
    ¬ (3 ≤ t0 ∧ t1 = 0 ∧ t2 = 1) ∧
    ¬ (2 ≤ t0 ∧ 2 ≤ t1 ∧ t2 = 0 ∧ t3 = 1) ∧
    ¬ (3 ≤ t0 ∧ t1 = 0 ∧ t2 = 0) ∧
    ¬ (3 ≤ t0 ∧ t1 = 0 ∧ 2 ≤ t2 ∧ t2 + t3 = t0 + t4) := by
  simp only [enabled, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    h.1.2, h.2⟩

/-- If the gap preceding `r` is nonzero (`h : g (r - 1) ≠ 0`), then `r` is a block start, so the forward reading `fwdReading g r` lists the five gaps starting at `r`, namely `g r`, `g (r + 1)`, `g (r + 2)`, `g (r + 3)` and `g (r + 4)`. -/
theorem cd_fwd_gen (g : Fin 5 → ℕ) (r : Fin 5) (h : g (r - 1) ≠ 0) :
    fwdReading g r = [g r, g (r + 1), g (r + 2), g (r + 3), g (r + 4)] := by
  simp [fwdReading, blockStart, h]

/-- If the gap at `r` itself is nonzero (`h : g r ≠ 0`), then `r` is a block end, so the backward reading `bwdReading g r` lists the five gaps ending at `r`, namely `g (r - 1)`, `g (r - 2)`, `g (r - 3)`, `g (r - 4)` and `g r`. -/
theorem cd_bwd_gen (g : Fin 5 → ℕ) (r : Fin 5) (h : g r ≠ 0) :
    bwdReading g r = [g (r - 1), g (r - 2), g (r - 3), g (r - 4), g r] := by
  simp [bwdReading, blockEnd, h]

/-- In `Fin 5`, stepping backward from `k` by `1`, `2`, `3` or `4` lands on `k + 4`, `k + 3`, `k + 2` or `k + 1` respectively, for every `k`. -/
theorem cd_n0 (k : Fin 5) : k - 1 = k + 4 ∧ k - 2 = k + 3 ∧ k - 3 = k + 2 ∧ k - 4 = k + 1 := by
  revert k; decide

/-- In `Fin 5`, stepping back one from `k + 1` gives `k`, and stepping forward one, two, three or four gives `k + 2`, `k + 3`, `k + 4` and `k` respectively, for every `k`. -/
theorem cd_n1 (k : Fin 5) :
    k + 1 - 1 = k ∧ k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k + 3 ∧ k + 1 + 3 = k + 4 ∧ k + 1 + 4 = k := by
  revert k; decide

/-- In `Fin 5`, the neighbours of `k + 2` wrap around the cycle: stepping back one or two gives `k + 1` and `k`, stepping forward one, two, three or four gives `k + 3`, `k + 4`, `k` and `k + 1`, and stepping back three or four gives `k + 4` and `k + 3`, for every `k`. -/
theorem cd_n2 (k : Fin 5) :
    k + 2 - 1 = k + 1 ∧ k + 2 + 1 = k + 3 ∧ k + 2 + 2 = k + 4 ∧ k + 2 + 3 = k ∧
      k + 2 + 4 = k + 1 ∧ k + 2 - 2 = k ∧ k + 2 - 3 = k + 4 ∧ k + 2 - 4 = k + 3 := by
  revert k; decide

theorem cd_n3 (k : Fin 5) :
    k + 3 - 1 = k + 2 ∧ k + 3 + 1 = k + 4 ∧ k + 3 + 2 = k ∧ k + 3 + 3 = k + 1 ∧
      k + 3 + 4 = k + 2 ∧ k + 3 - 2 = k + 1 ∧ k + 3 - 3 = k ∧ k + 3 - 4 = k + 4 := by
  revert k; decide

theorem cd_n4 (k : Fin 5) :
    k + 4 - 1 = k + 3 ∧ k + 4 + 1 = k ∧ k + 4 + 2 = k + 1 ∧ k + 4 + 3 = k + 2 ∧
      k + 4 + 4 = k + 3 ∧ k + 4 - 2 = k + 2 ∧ k + 4 - 3 = k + 1 ∧ k + 4 - 4 = k := by
  revert k; decide

theorem cd_f1 (g : Fin 5 → ℕ) (k : Fin 5) (h : g k ≠ 0) :
    fwdReading g (k + 1) = [g (k + 1), g (k + 2), g (k + 3), g (k + 4), g k] := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := cd_n1 k
  rw [cd_fwd_gen g (k + 1) (by rw [e0]; exact h), e1, e2, e3, e4]

theorem cd_f2 (g : Fin 5 → ℕ) (k : Fin 5) (h : g (k + 1) ≠ 0) :
    fwdReading g (k + 2) = [g (k + 2), g (k + 3), g (k + 4), g k, g (k + 1)] := by
  obtain ⟨e0, e1, e2, e3, e4, -, -, -⟩ := cd_n2 k
  rw [cd_fwd_gen g (k + 2) (by rw [e0]; exact h), e1, e2, e3, e4]

theorem cd_f3 (g : Fin 5 → ℕ) (k : Fin 5) (h : g (k + 2) ≠ 0) :
    fwdReading g (k + 3) = [g (k + 3), g (k + 4), g k, g (k + 1), g (k + 2)] := by
  obtain ⟨e0, e1, e2, e3, e4, -, -, -⟩ := cd_n3 k
  rw [cd_fwd_gen g (k + 3) (by rw [e0]; exact h), e1, e2, e3, e4]

theorem cd_f4 (g : Fin 5 → ℕ) (k : Fin 5) (h : g (k + 3) ≠ 0) :
    fwdReading g (k + 4) = [g (k + 4), g k, g (k + 1), g (k + 2), g (k + 3)] := by
  obtain ⟨e0, e1, e2, e3, e4, -, -, -⟩ := cd_n4 k
  rw [cd_fwd_gen g (k + 4) (by rw [e0]; exact h), e1, e2, e3, e4]

theorem cd_b0 (g : Fin 5 → ℕ) (k : Fin 5) (h : g k ≠ 0) :
    bwdReading g k = [g (k + 4), g (k + 3), g (k + 2), g (k + 1), g k] := by
  obtain ⟨e1, e2, e3, e4⟩ := cd_n0 k
  rw [cd_bwd_gen g k h, e1, e2, e3, e4]

theorem cd_b2 (g : Fin 5 → ℕ) (k : Fin 5) (h : g (k + 2) ≠ 0) :
    bwdReading g (k + 2) = [g (k + 1), g k, g (k + 4), g (k + 3), g (k + 2)] := by
  obtain ⟨e1, -, -, -, -, e2, e3, e4⟩ := cd_n2 k
  rw [cd_bwd_gen g (k + 2) h, e1, e2, e3, e4]

theorem cd_b3 (g : Fin 5 → ℕ) (k : Fin 5) (h : g (k + 3) ≠ 0) :
    bwdReading g (k + 3) = [g (k + 2), g (k + 1), g k, g (k + 4), g (k + 3)] := by
  obtain ⟨e1, -, -, -, -, e2, e3, e4⟩ := cd_n3 k
  rw [cd_bwd_gen g (k + 3) h, e1, e2, e3, e4]

theorem cd_b4 (g : Fin 5 → ℕ) (k : Fin 5) (h : g (k + 4) ≠ 0) :
    bwdReading g (k + 4) = [g (k + 3), g (k + 2), g (k + 1), g k, g (k + 4)] := by
  obtain ⟨e1, -, -, -, -, e2, e3, e4⟩ := cd_n4 k
  rw [cd_bwd_gen g (k + 4) h, e1, e2, e3, e4]

/-- Tower-free core: with a maximal gap `x0` and not all gaps equal, some robot next to it has
rule P, S or S3 enabled. -/
theorem cd_free_core {x0 x1 x2 x3 x4 : ℕ} (p0 : 1 ≤ x0) (p1 : 1 ≤ x1) (p2 : 1 ≤ x2)
    (p3 : 1 ≤ x3) (p4 : 1 ≤ x4) (m1 : x1 ≤ x0) (m2 : x2 ≤ x0) (m3 : x3 ≤ x0) (m4 : x4 ≤ x0)
    (hne : ¬ (x0 = x1 ∧ x1 = x2 ∧ x2 = x3 ∧ x3 = x4))
    (F1 : enabled [x1, x2, x3, x4, x0] = false) (F3 : enabled [x3, x4, x0, x1, x2] = false)
    (F4 : enabled [x4, x0, x1, x2, x3] = false) (B0 : enabled [x4, x3, x2, x1, x0] = false)
    (B3 : enabled [x2, x1, x0, x4, x3] = false) : False := by
  have M2 : 2 ≤ x0 := by omega
  have A : x1 = 1 ∨ (x1 = 2 ∧ x2 = x0) := by have := (cd_en F1).1; omega
  have B : x4 = 1 ∨ (x4 = 2 ∧ x3 = x0) := by have := (cd_en B0).1; omega
  rcases A with hA | ⟨hA1, hA2⟩
  · rcases B with hB | ⟨hB1, hB2⟩
    · have C : x2 = 1 ∨ x3 = 1 := by
        have := (cd_en F3).1
        have := (cd_en B3).1
        omega
      rcases C with hC | hC
      · exact (cd_en B3).2.1 (by omega)
      · exact (cd_en F3).2.1 (by omega)
    · have hx2 : x2 = 1 := by have := (cd_en B3).1; omega
      exact (cd_en F4).2.2.1 (by omega)
  · have D : x3 = 1 ∨ (x3 = 2 ∧ x4 = x0) := by have := (cd_en F3).1; omega
    rcases D with hD | ⟨hD1, hD2⟩
    · exact (cd_en F1).2.2.1 (by omega)
    · exact hne (by omega)

/-- No tower-free gap tuple of a ring of size coprime with 5 is terminal. -/
theorem cd_free {n : ℕ} (hco : Nat.Coprime n 5) {g : Fin 5 → ℕ} (hs : ∑ k, g k = n)
    (hz : zeros g = 0)
    (hT : ∀ k, enabled (fwdReading g k) = false ∧ enabled (bwdReading g k) = false) : False := by
  have hnz := nz_of_zeros hz
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have hne : ¬ (g i = g (i + 1) ∧ g (i + 1) = g (i + 2) ∧ g (i + 2) = g (i + 3) ∧
      g (i + 3) = g (i + 4)) := by
    rintro ⟨e1, e2, e3, e4⟩
    have hall : ∀ j, g j = g i := by apply cd_all i <;> omega
    have h5 : ∑ k, g k = ∑ _k : Fin 5, g i := Finset.sum_congr rfl (fun j _ => hall j)
    rw [hs] at h5
    simp at h5
    rw [h5] at hco
    have : Nat.gcd (5 * g i) 5 = 5 := by simp [Nat.gcd_comm]
    rw [Nat.Coprime] at hco
    omega
  have F1 := (hT (i + 1)).1
  rw [cd_f1 g i (hnz i)] at F1
  have F3 := (hT (i + 3)).1
  rw [cd_f3 g i (hnz (i + 2))] at F3
  have F4 := (hT (i + 4)).1
  rw [cd_f4 g i (hnz (i + 3))] at F4
  have B0 := (hT i).2
  rw [cd_b0 g i (hnz i)] at B0
  have B3 := (hT (i + 3)).2
  rw [cd_b3 g i (hnz (i + 3))] at B3
  exact cd_free_core (Nat.one_le_iff_ne_zero.mpr (hnz i)) (Nat.one_le_iff_ne_zero.mpr (hnz _))
    (Nat.one_le_iff_ne_zero.mpr (hnz _)) (Nat.one_le_iff_ne_zero.mpr (hnz _))
    (Nat.one_le_iff_ne_zero.mpr (hnz _)) (hi _ (Finset.mem_univ _)) (hi _ (Finset.mem_univ _))
    (hi _ (Finset.mem_univ _)) (hi _ (Finset.mem_univ _)) hne F1 F3 F4 B0 B3

theorem cd_sh3 {g lo hi : Fin 5 → ℕ} {k : Fin 5} (hp : LoHiPos lo hi) (h : Sh3 g lo hi k)
    (hT : ∀ k, enabled (fwdReading g k) = false ∧ enabled (bwdReading g k) = false) :
    ∀ j, Clean g lo hi j := by
  obtain ⟨h0, h1, h2, h3, h4, c3, c2, c4⟩ := h
  have B3 := (hT (k + 3)).2
  rw [cd_b3 g k (by omega)] at B3
  have F4 := (hT (k + 4)).1
  rw [cd_f4 g k (by omega)] at F4
  have q1 := (cd_en B3).2.2.2.2.2.2.1
  have q2 := (cd_en F4).2.2.2.2.2.2.1
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  simp only [Clean] at c2 c3 c4
  apply cd_all k <;> simp only [Clean] <;> omega

theorem cd_shF1 {g lo hi : Fin 5 → ℕ} {k : Fin 5} (hp : LoHiPos lo hi) (h : ShF1 g lo hi k)
    (hT : ∀ k, enabled (fwdReading g k) = false ∧ enabled (bwdReading g k) = false) :
    ∀ j, Clean g lo hi j := by
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, ha, hd, c3, c4⟩ := h
  have F2 := (hT (k + 2)).1
  rw [cd_f2 g k (by omega)] at F2
  have F3 := (hT (k + 3)).1
  rw [cd_f3 g k (by omega)] at F3
  have F4 := (hT (k + 4)).1
  rw [cd_f4 g k (by omega)] at F4
  have q1 := (cd_en F2).2.2.2.1
  have q2 := (cd_en F3).2.2.2.2.2.1
  have q3 := (cd_en F4).2.2.2.2.1
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  simp only [Clean] at c3 c4
  apply cd_all k <;> simp only [Clean] <;> omega

theorem cd_shF1m {g lo hi : Fin 5 → ℕ} {k : Fin 5} (hp : LoHiPos lo hi) (h : ShF1m g lo hi k)
    (hT : ∀ k, enabled (fwdReading g k) = false ∧ enabled (bwdReading g k) = false) :
    ∀ j, Clean g lo hi j := by
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hd, ha, c2, c1⟩ := h
  have B2 := (hT (k + 2)).2
  rw [cd_b2 g k (by omega)] at B2
  have B3 := (hT (k + 3)).2
  rw [cd_b3 g k (by omega)] at B3
  have B4 := (hT (k + 4)).2
  rw [cd_b4 g k (by omega)] at B4
  have q1 := (cd_en B2).2.2.2.2.1
  have q2 := (cd_en B3).2.2.2.2.2.1
  have q3 := (cd_en B4).2.2.2.1
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  simp only [Clean] at c1 c2
  apply cd_all k <;> simp only [Clean] <;> omega

theorem cd_shF2 {g lo hi : Fin 5 → ℕ} {k : Fin 5} (hp : LoHiPos lo hi) (h : ShF2 g lo hi k)
    (hT : ∀ k, enabled (fwdReading g k) = false ∧ enabled (bwdReading g k) = false) :
    ∀ j, Clean g lo hi j := by
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hc, hd, c1, c4⟩ := h
  have F2 := (hT (k + 2)).1
  rw [cd_f2 g k (by omega)] at F2
  have q1 := (cd_en F2).2.2.2.1
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  simp only [Clean] at c1 c4
  apply cd_all k <;> simp only [Clean] <;> omega

theorem cd_shF2m {g lo hi : Fin 5 → ℕ} {k : Fin 5} (hp : LoHiPos lo hi) (h : ShF2m g lo hi k)
    (hT : ∀ k, enabled (fwdReading g k) = false ∧ enabled (bwdReading g k) = false) :
    ∀ j, Clean g lo hi j := by
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hb, ha, c1, c4⟩ := h
  have B4 := (hT (k + 4)).2
  rw [cd_b4 g k (by omega)] at B4
  have q1 := (cd_en B4).2.2.2.1
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  simp only [Clean] at c1 c4
  apply cd_all k <;> simp only [Clean] <;> omega

theorem cd_shG {g lo hi : Fin 5 → ℕ} {k : Fin 5} (hp : LoHiPos lo hi) (h : ShG g lo hi k)
    (hT : ∀ k, enabled (fwdReading g k) = false ∧ enabled (bwdReading g k) = false) :
    ∀ j, Clean g lo hi j := by
  obtain ⟨⟨t0, t1, t2, t3, t4⟩, hsum, c2, c3, c1, c4⟩ := h
  have B2 := (hT (k + 2)).2
  rw [cd_b2 g k (by omega)] at B2
  have F4 := (hT (k + 4)).1
  rw [cd_f4 g k (by omega)] at F4
  have q1 := (cd_en B2).2.2.2.2.1
  have q2 := (cd_en B2).2.2.2.2.2.2.2
  have q3 := (cd_en F4).2.2.2.2.1
  have q4 := (cd_en F4).2.2.2.2.2.2.2
  have p0 := hp k
  have p1 := hp (k + 1)
  have p2 := hp (k + 2)
  have p3 := hp (k + 3)
  have p4 := hp (k + 4)
  simp only [Clean] at c1 c2 c3 c4
  apply cd_all k <;> simp only [Clean] <;> omega

/-- At the start (all robots' nodes in `V`) every other node is in a window `lo = hi = 1`. -/
theorem winSound_start {n : ℕ} (hn : 5 < n) (p : ZMod n) (g : Fin 5 → ℕ) (hs : ∑ k, g k = n)
    (V : ZMod n → Prop) (hV : ∀ k, V (place n p g k)) :
    WinSound n V p g (fun _ => 1) (fun _ => 1) := by
  intro y hy
  show ∃ k : Fin 5, ∃ j : ℕ, 1 ≤ j ∧ j + 1 ≤ g k ∧ y = place n p g k + (j : ZMod n)
  have : NeZero n := ⟨by omega⟩
  have hs5 := hs
  rw [Fin.sum_univ_five] at hs5
  have hd : (y - p).val < n := ZMod.val_lt _
  have hdc : (((y - p).val : ℕ) : ZMod n) = y - p := ZMod.natCast_zmod_val _
  generalize (y - p).val = d at hd hdc
  have key : ∀ (k : Fin 5) (j : ℕ), j < g k → pre g k + j = d →
      ∃ k : Fin 5, ∃ j : ℕ, 1 ≤ j ∧ j + 1 ≤ g k ∧ y = place n p g k + (j : ZMod n) := by
    intro k j hj hpj
    have hyk := cd_repr p y g k d j hdc hpj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exfalso
      apply hy
      rw [hyk, h0, Nat.cast_zero, add_zero]
      exact hV k
    · exact ⟨k, j, h0, by omega, hyk⟩
  by_cases c0 : d < g 0
  · exact key 0 d c0 (by rw [cd_pre0]; omega)
  by_cases c1 : d < g 0 + g 1
  · exact key 1 (d - g 0) (by omega) (by rw [cd_pre1]; omega)
  by_cases c2 : d < g 0 + g 1 + g 2
  · exact key 2 (d - (g 0 + g 1)) (by omega) (by rw [cd_pre2]; omega)
  by_cases c3 : d < g 0 + g 1 + g 2 + g 3
  · exact key 3 (d - (g 0 + g 1 + g 2)) (by omega) (by rw [cd_pre3]; omega)
  · exact key 4 (d - (g 0 + g 1 + g 2 + g 3)) (by omega) (by rw [cd_pre4]; omega)

/-- A round `m` (`m k ∈ {-1, 0, 1}`, new gaps `g'`, new base `p + m 0`) keeps the windows sound once
`V'` contains `V` and the new robot nodes. -/
theorem winSound_step {n : ℕ} (hn : 5 < n) (p : ZMod n) (g g' lo hi : Fin 5 → ℕ) (m : Fin 5 → ℤ)
    (hs : ∑ k, g k = n) (hm : ∀ k, m k = -1 ∨ m k = 0 ∨ m k = 1)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) (hp : LoHiPos lo hi)
    (V V' : ZMod n → Prop) (hVV : ∀ y, V y → V' y)
    (hV' : ∀ k, V' (place n (p + ((m 0 : ℤ) : ZMod n)) g' k))
    (h : WinSound n V p g lo hi) :
    WinSound n V' (p + ((m 0 : ℤ) : ZMod n)) g' (loStep m lo) (hiStep m hi) := by
  have _hn := hn
  intro y hy
  have hs' : ∑ k, g' k = n := by
    have hs5 := hs
    rw [Fin.sum_univ_five] at hs5
    rw [Fin.sum_univ_five]
    have c0 := hg' 0
    have c1 := hg' 1
    have c2 := hg' 2
    have c3 := hg' 3
    have c4 := hg' 4
    simp only [show ((0 : Fin 5) + 1) = 1 from rfl, show ((1 : Fin 5) + 1) = 2 from rfl,
      show ((2 : Fin 5) + 1) = 3 from rfl, show ((3 : Fin 5) + 1) = 4 from rfl,
      show ((4 : Fin 5) + 1) = 0 from rfl] at c0 c1 c2 c3 c4
    omega
  have hyV : ¬ V y := fun hv => hy (hVV y hv)
  obtain ⟨k, j, hlo, hhi, hyk⟩ := h y hyV
  have hsh := place_shift p g g' m hg' k
  have hmk := hm k
  have hmk1 := hm (k + 1)
  have hgk := hg' k
  have hpk := hp k
  obtain ⟨j', hj'⟩ : ∃ j' : ℕ, (j' : ℤ) = j - m k := ⟨((j : ℤ) - m k).toNat, by omega⟩
  have hyk' : y = place n (p + ((m 0 : ℤ) : ZMod n)) g' k + (j' : ZMod n) := by
    rw [hsh, cd_cast j' j (m k) hj', hyk]
    ring
  rcases Nat.eq_zero_or_pos j' with h0 | hpos
  · exfalso
    apply hy
    rw [hyk', h0, Nat.cast_zero, add_zero]
    exact hV' k
  by_cases hjg : j' = g' k
  · exfalso
    apply hy
    rw [hyk', hjg, ← cd_place_succ (p + ((m 0 : ℤ) : ZMod n)) g' hs' k]
    exact hV' (k + 1)
  · refine ⟨k, j', ?_, ?_, hyk'⟩
    · simp only [loStep]
      rw [max_le_iff]
      constructor <;> omega
    · simp only [hiStep]
      rcases max_cases (((hi k : ℤ) + m (k + 1)).toNat) 1 with ⟨he, _⟩ | ⟨he, _⟩ <;>
        rw [he] <;> omega

/-- A `CovInv` gap tuple with no enabled reading has every gap clean. -/
theorem covInv_terminal {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) {g lo hi : Fin 5 → ℕ}
    (hs : ∑ k, g k = n) (hp : LoHiPos lo hi) (h : CovInv g lo hi)
    (hT : ∀ k, enabled (fwdReading g k) = false ∧ enabled (bwdReading g k) = false) :
    ∀ k, Clean g lo hi k := by
  have _hn := hn
  rcases h with hz | ⟨k, hk | hk | hk | hk | hk | hk⟩
  · exact (cd_free hco hs hz hT).elim
  · exact cd_sh3 hp hk hT
  · exact cd_shF1 hp hk hT
  · exact cd_shF1m hp hk hT
  · exact cd_shF2 hp hk hT
  · exact cd_shF2m hp hk hT
  · exact cd_shG hp hk hT

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots
