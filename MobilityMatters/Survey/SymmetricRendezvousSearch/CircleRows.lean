module

public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Survey.SymmetricRendezvousSearch.CircleModel

@[expose] public section

/-!
# Symmetric rendezvous on the circle: coin-half-tour, better strategies, and the row (hub task #7294)

The model is `model_circle` (`CircleModel.lean`).  All times are expected meeting times in units of the
circumference `C`, the unit of the survey; they are exact, and the integers are checked by the kernel.

| Source | Lean | Status |
|---|---|---|
| [Du2026Circle] Theorem 3.1, p. 6: coin-half-tour has the mean `3C/4` | `coinHalfTour_expectedTime`, `coinHalfTour_claim` | PROVED (both robots use it; the first assertion, against any opponent, is NOT STATED) |
| [Du2026Circle] Theorem 3.3, p. 8, at `ε = 1/4`: mean `(3/4 - 5/1024) C = 763/1024 C` | `theorem33_expectedTime` | PROVED for `ε = 1/4`, without the total-variation clause; other `ε` NOT STATED |
| coin-half-tour is not optimal (p. 1; Proposition 4.4, p. 13, by another strategy) | `coinHalfTour_not_optimal` | PROVED |
| [Du2026Circle] Theorem 4.6, p. 14, and Theorem 1.1, p. 2: `R_sym(C) ≤ U C`, `U = 0.72363451734108450191...` | `du2026_theorem46_bound` (the proposition), `du2026_theorem46_bound_proved`, `optimalTime_le_du` | PROVED, with another strategy than the paper's (see below) |
| the survey's bound `0.723635 C` | `du2026_circle_time_bound` | PROVED |
| [Du2026Circle], the survey's row, with `0.723635 C` | `du2026_circle_row` | PROVED |
| [Du2026Circle] Theorem 4.6: the exact mean of the paper's own 8615 words | none | NOT STATED |
| [Du2026Circle] Proposition 4.4, p. 13: mean `979/1336` of the eight-word renewal strategy | none | NOT STATED |
| [Du2026Circle] Theorem 7.4 (lower bound `0.657242 C`), Theorem 3.2 (`3C/4` is best for one repeated trajectory) | none | NOT STATED |
| an admitted instance, a solver, a failing algorithm | `model_circle_distinguishes` | PROVED |

**The strategy for the constant of Theorem 4.6 is ours, not the paper's.**  The paper repeats a law on 8615
words of 768 letters (step `C/128`), which is an external data file.  `familyT4` has 820 words of 32
letters (step `C/8`, so a word lasts `4C`), found by our own numerical search, with integer weights of sum
10012.  A robot draws one word and a fair direction, walks the word, and then walks half-tours in fresh
fair directions.  Its exact mean is
`580276139 / 801921152 = 0.723607473818...` in units of `C`, which is smaller than the
paper's `U`.  The check visits about 120 000 pairs of prefixes with the same open offsets.
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.Circle

open MeasureTheory MobilityMatters.Formalization
open scoped ENNReal NNReal

/-- A family of value at most `r` proves the survey's claim with the time bound `r C`. -/
theorem claim_of_family (A : Family) {r : ℝ} (h : A.value ≤ r) :
    RClaim model_circle .finite .finite .finite (.atMost r) :=
  ⟨A.algo, trivial, trivial, trivial, fun w => (A.cost_eq w).trans_le h,
    ⟨⟨1, one_pos⟩, trivial⟩, fun w _ => A.solves w⟩

/-- A family of value at most `r` bounds the symmetric rendezvous value. -/
theorem optimalTime_le_of_family (A : Family) {r : ℝ} (h : A.value ≤ r) {C : ℝ} (hC : 0 < C) :
    optimalTime C ≤ ENNReal.ofReal (r * C) := by
  refine (iInf_le _ (A.algo C)).trans ?_
  rw [A.expectedTime_eq hC, mul_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hC.le)

/-! ### Coin-half-tour -/

/-- The family of the empty word: the strategy is coin-half-tour from the start. -/
def cohato : Family where
  m := 1
  words := .leaf 1
  len := 0
  hm := one_pos
  wf := rfl
  pos := one_pos
  unif := rfl
  symm := (law_mirror (.leaf 1)).symm

theorem cohato_value : cohato.value = 3 / 4 := by
  have h1 : cohato.total = 3 := by decide +kernel
  have h2 : cohato.words.wt = 1 := rfl
  have h3 : cohato.m = 1 := rfl
  rw [Family.value, h1, h2, h3]
  norm_num

/-- **Coin-half-tour has the expected meeting time `3C/4`** ([Du2026Circle] Theorem 3.1, p. 6): choose
a fair direction, walk half the circumference, and repeat with fresh choices. -/
theorem coinHalfTour_expectedTime {C : ℝ} (hC : 0 < C) :
    expectedTime C (cohato.algo C) = ENNReal.ofReal (3 / 4 * C) := by
  rw [cohato.expectedTime_eq hC, cohato_value, mul_comm]

/-- The bound `3C/4` over the model. -/
theorem coinHalfTour_claim : RClaim model_circle .finite .finite .finite (.atMost (3 / 4)) :=
  claim_of_family cohato cohato_value.le

/-! ### Theorem 3.3 at `ε = 1/4` -/

open Trie in
/-- The words `++----`, `++++--`, `++++++` (weight 2) and `+--++-`, `+--+-+` (weight 1), without their
first letter: the masses `1/4, 1/4, 1/4, 0, 1/8, 1/8` of the table on p. 8 at `ε = 1/4`. -/
def wordsThm33 : Trie :=
  node 8 (node 6 (node 4 (node 4 (node 2 (leaf 2) nil) (node 2 nil (leaf 2))) nil) (node 2 nil
  (node 2 nil (node 2 nil (leaf 2))))) (node 2 nil (node 2 (node 2 (node 1 nil (leaf 1)) (node 1
  (leaf 1) nil)) nil))

/-- The strategy of Theorem 3.3 at `ε = 1/4`: six quarter-steps, and then fresh coin-half-tours. -/
def familyThm33 : Family :=
  .ofHalf 2 wordsThm33 5 two_pos (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem familyThm33_value : familyThm33.value = 763 / 1024 := by
  have h1 : familyThm33.total = 3052 := by decide +kernel
  have h2 : familyThm33.words.wt = 16 := by decide +kernel
  have h3 : familyThm33.m = 2 := rfl
  rw [Family.value, h1, h2, h3]
  norm_num

/-- **[Du2026Circle] Theorem 3.3 at `ε = 1/4`** (p. 8): the mean is `(3/4 - 5 ε² / 64) C`. -/
theorem theorem33_expectedTime {C : ℝ} (hC : 0 < C) :
    expectedTime C (familyThm33.algo C) =
      ENNReal.ofReal ((3 / 4 - 5 * (1 / 4) ^ 2 / 64) * C) := by
  rw [familyThm33.expectedTime_eq hC, familyThm33_value, mul_comm]
  norm_num

/-- **Coin-half-tour is not optimal** (p. 1), on any circle. -/
theorem coinHalfTour_not_optimal {C : ℝ} (hC : 0 < C) :
    optimalTime C < expectedTime C (cohato.algo C) := by
  refine (optimalTime_le_of_family familyThm33 familyThm33_value.le hC).trans_lt ?_
  rw [coinHalfTour_expectedTime hC]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-! ### The constant of Theorem 4.6 -/

open Trie in
/-- Our 820 words of 32 letters, without the first letter `+`, with their weights. -/
def wordsT4 : Trie :=
  node 10012 (node 10012 (node 7520 (node 6638 (node 5132 (node 4824 (node 3830 (node 3453 (node
  1598 (node 1598 (node 1598 (node 1598 (node 1248 (node 1186 (node 670 (node 575 (node 575 (node
  575 (node 327 (node 321 (node 257 (node 257 (node 168 (node 159 (node 109 (node 109 (node 109
  (node 88 (node 44 (node 37 (node 37 (leaf 37) nil) nil) (node 7 nil (node 7 nil (leaf 7))))
  (node 44 (node 4 nil (node 4 nil (leaf 4))) (node 40 (node 3 nil (leaf 3)) (node 37 (leaf 7)
  (leaf 30))))) (node 21 (node 21 (node 21 (node 21 (leaf 15) (leaf 6)) nil) nil) nil)) nil) nil)
  (node 50 nil (node 50 nil (node 50 nil (node 50 nil (node 50 nil (node 50 (node 3 (leaf 3) nil)
  (node 47 nil (leaf 47))))))))) (node 9 (node 9 nil (node 9 nil (node 9 nil (node 9 nil (node 9
  nil (node 9 (node 9 (leaf 9) nil) nil)))))) nil)) (node 89 (node 2 (node 2 nil (node 2 nil (node
  2 nil (node 2 nil (node 2 nil (node 2 (node 2 (leaf 2) nil) nil)))))) nil) (node 87 (node 33
  (node 33 nil (node 33 nil (node 33 nil (node 33 nil (node 33 (node 33 (leaf 33) nil) nil)))))
  nil) (node 54 nil (node 54 (node 54 (node 54 (node 54 (node 54 (node 27 (leaf 27) nil) (node 27
  nil (leaf 27))) nil) nil) nil) nil))))) nil) (node 64 nil (node 64 (node 14 (node 14 (node 14
  (node 14 nil (node 14 nil (node 14 (node 14 (node 14 nil (node 14 nil (leaf 14))) nil) nil)))
  nil) nil) nil) (node 50 nil (node 50 nil (node 50 nil (node 50 nil (node 50 nil (node 50 nil
  (node 50 (node 3 nil (node 3 nil (leaf 3))) (node 47 (node 39 (leaf 25) (leaf 14)) (node 8 nil
  (leaf 8))))))))))))) (node 6 (node 6 nil (node 6 (node 6 (node 6 (node 6 (node 6 nil (node 6 nil
  (node 6 (node 6 (node 6 nil (node 6 nil (leaf 6))) nil) nil))) nil) nil) nil) nil)) nil)) (node
  248 nil (node 248 (node 48 (node 48 (node 10 (node 10 (node 10 (node 10 nil (node 10 nil (node
  10 (node 10 (node 10 nil (node 10 nil (leaf 10))) nil) nil))) nil) nil) nil) (node 38 nil (node
  38 nil (node 38 nil (node 38 nil (node 38 nil (node 38 (node 37 (node 37 nil (node 37 nil (leaf
  37))) nil) (node 1 nil (node 1 (node 1 (leaf 1) nil) nil))))))))) nil) (node 200 nil (node 200
  (node 159 (node 159 (node 96 (node 90 (node 49 (node 49 (node 49 (node 49 (node 49 (leaf 49)
  nil) nil) nil) nil) nil) (node 41 nil (node 41 nil (node 41 nil (node 41 nil (node 41 nil (leaf
  41))))))) (node 6 (node 6 nil (node 6 nil (node 6 nil (node 6 nil (node 6 nil (leaf 6))))))
  nil)) (node 63 nil (node 63 (node 36 (node 36 nil (node 36 nil (node 36 (node 28 (leaf 28) nil)
  (node 8 nil (leaf 8))))) nil) (node 27 nil (node 27 (node 27 (node 27 (node 27 (leaf 27) nil)
  nil) nil) nil))))) nil) (node 41 nil (node 41 (node 41 (node 41 (node 41 (node 41 (node 41 (node
  41 nil (node 41 nil (leaf 41))) nil) nil) nil) nil) nil) nil))))))) nil) nil) (node 95 nil (node
  95 (node 21 (node 21 (node 21 (node 21 (node 21 nil (node 21 nil (node 21 nil (node 21 nil (node
  21 (node 21 (node 21 nil (node 21 nil (node 21 (node 4 (leaf 4) nil) (node 17 nil (leaf 17)))))
  nil) nil))))) nil) nil) nil) nil) (node 74 (node 74 (node 74 (node 74 (node 74 (node 74 (node 74
  (node 74 (node 74 (node 32 (node 29 nil (node 29 nil (node 29 nil (node 29 nil (leaf 29)))))
  (node 3 (node 3 (node 3 (node 3 nil (leaf 3)) nil) nil) nil)) (node 42 (node 27 (node 27 (node
  27 (node 27 (leaf 27) nil) nil) nil) nil) (node 15 (node 15 (node 15 (node 15 (leaf 15) nil)
  nil) nil) nil))) nil) nil) nil) nil) nil) nil) nil) nil)))) (node 516 (node 9 nil (node 9 (node
  9 (node 9 (node 9 (node 9 (node 9 nil (node 9 nil (node 9 nil (node 9 nil (node 9 (node 9 (node
  9 nil (node 9 nil (node 9 (node 9 (leaf 9) nil) nil))) nil) nil))))) nil) nil) nil) nil) nil))
  (node 507 nil (node 507 nil (node 507 (node 118 (node 64 nil (node 64 nil (node 64 nil (node 64
  nil (node 64 (node 64 (node 48 (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2 nil (leaf
  2)))))) (node 46 (node 28 (node 14 nil (node 14 nil (node 14 nil (leaf 14)))) (node 14 nil (node
  14 (node 3 nil (leaf 3)) (node 11 (leaf 10) (leaf 1))))) (node 18 (node 18 (node 18 nil (node 18
  nil (leaf 18))) nil) nil))) (node 16 (node 16 (node 16 (node 16 (node 16 (node 16 (leaf 16) nil)
  nil) nil) nil) nil) nil)) nil))))) (node 54 nil (node 54 nil (node 54 nil (node 54 nil (node 54
  nil (node 54 (node 27 (node 19 (node 19 (node 19 (node 19 (node 19 (leaf 19) nil) nil) nil) nil)
  nil) (node 8 nil (node 8 nil (node 8 nil (node 8 nil (node 8 nil (leaf 8))))))) (node 27 nil
  (node 27 nil (node 27 (node 12 nil (node 12 (node 12 (leaf 12) nil) nil)) (node 15 (node 15
  (node 15 (leaf 15) nil) nil) nil))))))))))) (node 389 (node 61 nil (node 61 nil (node 61 nil
  (node 61 nil (node 61 (node 36 (node 10 nil (node 10 nil (node 10 nil (node 10 nil (node 10
  (node 10 (leaf 9) (leaf 1)) nil))))) (node 26 (node 12 (node 12 (node 12 (node 12 (node 12 (leaf
  12) nil) nil) nil) nil) nil) (node 14 nil (node 14 nil (node 14 nil (node 14 (node 14 (leaf 14)
  nil) nil)))))) (node 25 (node 25 (node 18 (node 18 (node 18 (node 18 (node 18 (leaf 18) nil)
  nil) nil) nil) nil) (node 7 nil (node 7 nil (node 7 nil (node 7 (node 7 (leaf 7) nil) nil)))))
  nil)))))) (node 328 (node 210 (node 177 (node 145 (node 107 nil (node 107 nil (node 107 nil
  (node 107 (node 19 nil (node 19 nil (node 19 nil (node 19 nil (leaf 19))))) (node 88 (node 52
  (node 52 (node 52 (leaf 52) nil) nil) nil) (node 36 nil (node 36 nil (node 36 nil (leaf
  36))))))))) (node 38 (node 38 (node 38 (node 37 (node 19 nil (node 19 nil (node 19 nil (node 19
  (leaf 19) nil)))) (node 18 nil (node 18 nil (node 18 (node 1 (leaf 1) nil) (node 17 nil (leaf
  17)))))) (node 1 (node 1 nil (node 1 (node 1 (node 1 nil (leaf 1)) nil) nil)) nil)) nil) nil))
  (node 32 (node 32 (node 32 (node 32 (node 32 (node 32 (node 6 nil (node 6 nil (node 6 nil (leaf
  6)))) (node 26 (node 5 nil (node 5 nil (leaf 5))) (node 21 (node 19 nil (leaf 19)) (node 2 (leaf
  2) nil)))) nil) nil) nil) nil) nil)) (node 33 (node 33 (node 33 (node 33 (node 33 (node 33 (node
  33 (node 33 (node 32 (node 16 (leaf 15) (leaf 1)) (node 16 nil (leaf 16))) (node 1 nil (node 1
  nil (leaf 1)))) nil) nil) nil) nil) nil) nil) nil)) (node 118 (node 33 (node 33 (node 33 (node
  33 (node 33 (node 33 (node 33 (node 33 (node 33 (node 33 (leaf 33) nil) nil) nil) nil) nil) nil)
  nil) nil) nil) nil) (node 85 nil (node 85 nil (node 85 nil (node 85 nil (node 85 (node 37 (node
  37 (node 37 (node 37 nil (node 37 nil (leaf 37))) nil) nil) nil) (node 48 nil (node 48 nil (node
  48 nil (node 48 nil (node 48 nil (leaf 48))))))))))))))))))) (node 62 (node 62 (node 62 (node 62
  (node 26 nil (node 26 nil (node 26 nil (node 26 nil (node 26 nil (node 26 nil (node 26 nil (node
  26 nil (node 26 nil (node 26 nil (node 26 nil (node 26 nil (node 26 nil (node 26 (leaf 10) (leaf
  16))))))))))))))) (node 36 (node 36 (node 36 (node 36 (node 36 nil (node 36 nil (node 36 nil
  (node 36 nil (node 36 (node 17 (node 17 nil (node 17 nil (node 17 nil (node 17 nil (leaf 17)))))
  nil) (node 19 nil (node 19 (node 19 (node 19 (node 19 (leaf 19) nil) nil) nil) nil))))))) nil)
  nil) nil) nil)) nil) nil) nil)) (node 350 (node 39 (node 39 (node 39 (node 39 (node 20 nil (node
  20 nil (node 20 nil (node 20 nil (node 20 nil (node 20 (node 12 nil (node 12 nil (node 12 nil
  (node 12 nil (node 12 nil (node 12 nil (node 12 (node 12 (leaf 12) nil) nil))))))) (node 8 nil
  (node 8 nil (node 8 nil (node 8 nil (node 8 nil (node 8 nil (node 8 (node 2 (leaf 2) nil) (node
  6 (leaf 6) nil)))))))))))))) (node 19 (node 19 (node 19 (node 19 (node 19 nil (node 19 nil (node
  19 nil (node 19 (node 7 (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil (leaf
  7)))))) nil) (node 12 (node 12 (node 12 nil (node 12 nil (node 12 (node 12 (leaf 12) nil) nil)))
  nil) nil))))) nil) nil) nil) nil)) nil) nil) nil) (node 311 (node 311 (node 311 (node 126 (node
  126 nil (node 126 nil (node 126 nil (node 126 nil (node 126 nil (node 126 nil (node 126 (node 55
  (node 55 (node 29 (node 4 nil (node 4 nil (node 4 nil (node 4 nil (leaf 4))))) (node 25 (node 4
  nil (node 4 nil (node 4 nil (leaf 4)))) (node 21 (node 21 nil (node 21 nil (leaf 21))) nil)))
  (node 26 (node 22 (node 21 nil (node 21 nil (node 21 nil (leaf 21)))) (node 1 (node 1 (node 1
  (leaf 1) nil) nil) nil)) (node 4 (node 4 (node 4 (node 4 (leaf 4) nil) nil) nil) nil))) nil)
  (node 71 (node 6 nil (node 6 (node 6 (node 6 (node 6 (node 6 (leaf 6) nil) nil) nil) nil) nil))
  (node 65 (node 35 (node 35 (node 35 (node 35 (node 35 (leaf 35) nil) nil) nil) nil) nil) (node
  30 nil (node 30 nil (node 30 nil (node 30 (node 8 (leaf 8) nil) (node 22 nil (leaf
  22))))))))))))))) nil) (node 185 nil (node 185 (node 185 (node 185 (node 45 (node 45 nil (node
  45 nil (node 45 nil (node 45 nil (node 45 nil (node 45 nil (node 45 (node 6 (node 5 nil (node 5
  nil (leaf 5))) (node 1 nil (node 1 nil (leaf 1)))) (node 39 (node 6 nil (node 6 nil (leaf 6)))
  (node 33 (node 18 (leaf 18) nil) (node 15 nil (leaf 15))))))))))) nil) (node 140 nil (node 140
  (node 113 (node 79 (node 6 nil (node 6 nil (node 6 (node 6 nil (node 6 nil (node 6 nil (node 6
  nil (leaf 6))))) nil))) (node 73 (node 28 (node 18 nil (node 18 nil (node 18 nil (node 18 nil
  (node 18 nil (leaf 18)))))) (node 10 (node 10 nil (node 10 nil (node 10 nil (node 10 nil (leaf
  10))))) nil)) (node 45 (node 9 (node 9 nil (node 9 nil (node 9 nil (node 9 nil (leaf 9))))) nil)
  (node 36 nil (node 36 (node 36 (node 36 (node 36 (leaf 36) nil) nil) nil) nil))))) (node 34
  (node 34 (node 34 (node 34 (node 34 (node 19 (node 16 nil (node 16 nil (leaf 16))) (node 3 (node
  3 nil (leaf 3)) nil)) (node 15 nil (node 15 (node 15 (leaf 15) nil) nil))) nil) nil) nil) nil))
  (node 27 (node 27 (node 27 (node 27 (node 27 (node 27 (node 27 (node 27 (node 22 (leaf 22) nil)
  (node 5 nil (leaf 5))) nil) nil) nil) nil) nil) nil) nil)))) nil) nil))) nil) nil))) nil) nil)
  nil) (node 1855 nil (node 1855 nil (node 1855 nil (node 1855 (node 715 (node 711 (node 410 (node
  384 nil (node 384 nil (node 384 (node 66 (node 59 nil (node 59 nil (node 59 nil (node 59 nil
  (node 59 (node 59 (node 59 (node 29 nil (node 29 (node 3 (node 3 (node 3 (leaf 3) nil) nil) nil)
  (node 26 nil (node 26 nil (node 26 (leaf 9) (leaf 17)))))) (node 30 (node 30 (node 30 (node 30
  (node 30 (leaf 15) (leaf 15)) nil) nil) nil) nil)) nil) nil))))) (node 7 nil (node 7 nil (node 7
  nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 (node 7
  (node 7 (leaf 7) nil) nil) nil))))))))))) (node 318 (node 35 nil (node 35 nil (node 35 nil (node
  35 nil (node 35 nil (node 35 nil (node 35 (node 6 (node 6 (node 6 (node 6 (node 6 (leaf 6) nil)
  nil) nil) nil) nil) (node 29 nil (node 29 (node 16 nil (node 16 (node 16 (leaf 16) nil) nil))
  (node 13 (node 13 (node 13 (leaf 13) nil) nil) nil)))))))))) (node 283 (node 211 (node 211 (node
  184 (node 151 (node 54 (node 47 (node 47 (node 47 (node 47 (node 47 (node 47 (leaf 47) nil) nil)
  nil) nil) nil) nil) (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil
  (leaf 7)))))))) (node 97 (node 6 nil (node 6 nil (node 6 nil (node 6 nil (node 6 nil (node 6 nil
  (leaf 6))))))) (node 91 (node 8 nil (node 8 nil (node 8 nil (node 8 nil (node 8 nil (leaf
  8)))))) (node 83 (node 11 nil (node 11 nil (node 11 nil (node 11 nil (leaf 11))))) (node 72
  (node 47 (node 47 (node 47 (leaf 47) nil) nil) nil) (node 25 nil (node 25 nil (node 25 nil (leaf
  25))))))))) (node 33 (node 33 (node 33 (node 33 (node 33 nil (node 33 (node 3 nil (node 3 nil
  (leaf 3))) (node 30 (node 14 nil (leaf 14)) (node 16 (leaf 16) nil)))) nil) nil) nil) nil))
  (node 27 (node 27 (node 27 (node 27 (node 27 (node 27 (node 16 nil (node 16 nil (node 16 nil
  (leaf 16)))) (node 11 (node 11 nil (node 11 nil (leaf 11))) nil)) nil) nil) nil) nil) nil)) nil)
  (node 72 nil (node 72 nil (node 72 nil (node 72 nil (node 72 nil (node 72 (node 20 (node 20
  (node 20 (node 10 nil (node 10 nil (leaf 10))) (node 10 (node 6 nil (leaf 6)) (node 4 (leaf 4)
  nil))) nil) nil) (node 52 nil (node 52 nil (node 52 (node 8 (node 8 (leaf 8) nil) nil) (node 44
  nil (node 44 nil (leaf 44))))))))))))))))) (node 26 nil (node 26 nil (node 26 nil (node 26 nil
  (node 26 (node 13 nil (node 13 nil (node 13 nil (node 13 nil (node 13 nil (node 13 (node 13
  (node 13 (node 13 (node 13 nil (node 13 nil (leaf 13))) nil) nil) nil) nil)))))) (node 13 (node
  13 nil (node 13 nil (node 13 nil (node 13 nil (node 13 (node 13 (node 13 (node 13 (node 13 (node
  13 (leaf 13) nil) nil) nil) nil) nil) nil))))) nil))))))) (node 301 (node 14 nil (node 14 nil
  (node 14 nil (node 14 nil (node 14 (node 14 nil (node 14 nil (node 14 nil (node 14 nil (node 14
  nil (node 14 (node 14 (node 14 (node 14 (node 14 (node 14 (leaf 14) nil) nil) nil) nil) nil)
  nil)))))) nil))))) (node 287 (node 230 (node 230 (node 230 (node 206 (node 55 (node 36 nil (node
  36 nil (node 36 nil (node 36 nil (node 36 nil (node 36 (node 13 nil (node 13 (node 13 (node 13
  (leaf 13) nil) nil) nil)) (node 23 (node 23 (node 23 (node 23 (leaf 23) nil) nil) nil)
  nil))))))) (node 19 nil (node 19 (node 19 nil (node 19 nil (node 19 nil (node 19 nil (node 19
  nil (node 19 nil (node 19 nil (node 19 nil (leaf 19))))))))) nil))) (node 151 (node 24 (node 15
  nil (node 15 nil (node 15 nil (node 15 nil (node 15 nil (node 15 nil (node 15 nil (node 15 nil
  (node 15 nil (leaf 15)))))))))) (node 9 (node 9 nil (node 9 nil (node 9 nil (node 9 nil (node 9
  nil (node 9 nil (node 9 nil (node 9 nil (leaf 9))))))))) nil)) (node 127 (node 105 (node 86
  (node 38 (node 33 nil (node 33 nil (node 33 nil (node 33 nil (node 33 (node 18 nil (leaf 18))
  (node 15 (leaf 15) nil)))))) (node 5 (node 5 nil (node 5 nil (node 5 nil (node 5 (node 5 (leaf
  5) nil) nil)))) nil)) (node 48 (node 8 (node 8 nil (node 8 nil (node 8 nil (node 8 (node 8 (leaf
  8) nil) nil)))) nil) (node 40 (node 40 (node 40 (node 40 (node 33 nil (node 33 nil (leaf 33)))
  (node 7 (node 7 (leaf 7) nil) nil)) nil) nil) nil))) (node 19 (node 19 (node 19 (node 19 (node
  19 (node 19 (node 19 (node 19 (leaf 19) nil) nil) nil) nil) nil) nil) nil) nil)) (node 22 (node
  22 (node 22 (node 22 (node 22 (node 22 (node 22 (node 22 (node 22 (leaf 22) nil) nil) nil) nil)
  nil) nil) nil) nil) nil)))) (node 24 (node 24 (node 24 (node 24 (node 24 (node 24 (node 24 nil
  (node 24 nil (node 24 (node 24 (node 24 nil (node 24 nil (leaf 24))) nil) nil))) nil) nil) nil)
  nil) nil) nil)) nil) nil) (node 57 nil (node 57 nil (node 57 nil (node 57 nil (node 57 nil (node
  57 (node 57 (node 57 (node 57 (node 57 (node 30 (node 28 nil (node 28 nil (node 28 nil (node 28
  nil (leaf 28))))) (node 2 (node 2 nil (node 2 nil (node 2 nil (leaf 2)))) nil)) (node 27 nil
  (node 27 (node 27 (node 27 (node 27 (leaf 27) nil) nil) nil) nil))) nil) nil) nil) nil)))))))))
  (node 4 nil (node 4 (node 4 nil (node 4 nil (node 4 nil (node 4 nil (node 4 nil (node 4 nil
  (node 4 (node 4 (node 4 (node 4 (node 4 (node 4 (node 4 nil (node 4 (node 1 (node 1 (leaf 1)
  nil) nil) (node 3 nil (node 3 nil (leaf 3))))) nil) nil) nil) nil) nil) nil))))))) nil))) (node
  1140 (node 21 nil (node 21 (node 21 (node 9 (node 9 (node 9 (node 9 nil (node 9 (node 9 (node 9
  (node 9 (node 9 (node 9 (node 9 (node 9 nil (node 9 nil (node 9 nil (node 9 nil (leaf 9)))))
  nil) nil) nil) nil) nil) nil) nil)) nil) nil) nil) (node 12 nil (node 12 nil (node 12 nil (node
  12 (node 5 (node 5 nil (node 5 nil (node 5 (node 5 (node 5 nil (node 5 nil (node 5 nil (node 5
  nil (node 5 nil (node 5 nil (leaf 5))))))) nil) nil))) nil) (node 7 nil (node 7 (node 7 (node 7
  (node 7 (node 7 (node 7 (node 7 (node 2 nil (node 2 (node 2 (leaf 2) nil) nil)) (node 5 (node 5
  (node 5 (leaf 5) nil) nil) nil)) nil) nil) nil) nil) nil) nil))))))) nil)) (node 1119 (node 333
  (node 333 (node 272 (node 272 (node 272 (node 272 (node 234 (node 168 (node 44 (node 17 (node 17
  (node 17 (node 17 (node 17 (node 17 (node 17 (node 17 (leaf 15) (leaf 2)) nil) nil) nil) nil)
  nil) nil) nil) (node 27 nil (node 27 nil (node 27 nil (node 27 nil (node 27 nil (node 27 nil
  (node 27 nil (node 27 nil (leaf 27)))))))))) (node 124 (node 33 (node 14 nil (node 14 nil (node
  14 nil (node 14 nil (node 14 nil (node 14 nil (node 14 nil (leaf 14)))))))) (node 19 (node 19
  nil (node 19 nil (node 19 nil (node 19 nil (node 19 (node 19 (leaf 19) nil) nil))))) nil)) (node
  91 (node 22 (node 22 nil (node 22 nil (node 22 nil (node 22 nil (node 22 (node 22 (leaf 22) nil)
  nil))))) nil) (node 69 nil (node 69 (node 64 (node 64 (node 64 (node 64 (node 32 (leaf 32) nil)
  (node 32 nil (leaf 32))) nil) nil) nil) (node 5 nil (node 5 nil (node 5 nil (node 5 nil (node 5
  nil (leaf 5))))))))))) (node 66 (node 66 (node 66 (node 66 (node 66 (node 39 (node 39 nil (node
  39 nil (node 39 nil (node 39 nil (leaf 39))))) nil) (node 27 nil (node 27 (node 27 (node 27
  (node 27 (leaf 27) nil) nil) nil) nil))) nil) nil) nil) nil)) (node 38 (node 38 (node 38 (node
  38 (node 38 (node 38 (node 38 (node 38 (node 31 (node 23 (node 13 nil (leaf 13)) (node 10 (leaf
  10) nil)) (node 8 (node 8 (leaf 8) nil) nil)) (node 7 (node 7 (node 7 (leaf 7) nil) nil) nil))
  nil) nil) nil) nil) nil) nil) nil)) nil) nil) nil) (node 61 nil (node 61 nil (node 61 nil (node
  61 (node 30 (node 30 nil (node 30 nil (node 30 (node 30 (node 30 nil (node 30 nil (node 30 (node
  16 (node 16 (node 16 (leaf 16) nil) nil) nil) (node 14 (node 2 (node 2 (leaf 2) nil) nil) (node
  12 nil (node 12 nil (leaf 12))))))) nil) nil))) nil) (node 31 nil (node 31 (node 31 (node 31
  (node 31 (node 31 (node 31 (node 31 (node 29 (node 24 (node 12 (leaf 12) nil) (node 12 nil (leaf
  12))) (node 5 (node 5 (leaf 5) nil) nil)) (node 2 nil (node 2 (node 2 (leaf 2) nil) nil))) nil)
  nil) nil) nil) nil) nil))))))) nil) (node 786 nil (node 786 (node 266 (node 235 (node 135 (node
  135 nil (node 135 nil (node 135 nil (node 135 nil (node 135 (node 37 (node 37 nil (node 37 nil
  (node 37 (node 20 (node 20 nil (node 20 nil (leaf 20))) nil) (node 17 nil (node 17 (node 17
  (leaf 17) nil) nil))))) nil) (node 98 (node 5 nil (node 5 nil (node 5 nil (node 5 nil (node 5
  (node 5 (leaf 5) nil) nil))))) (node 93 (node 48 (node 48 (node 48 (node 48 (node 34 (leaf 34)
  nil) (node 14 nil (leaf 14))) nil) nil) nil) (node 45 nil (node 45 nil (node 45 nil (node 45
  (node 11 (leaf 11) nil) (node 34 nil (leaf 34))))))))))))) nil) (node 100 nil (node 100 (node
  100 (node 100 (node 22 (node 22 nil (node 22 nil (node 22 nil (node 22 nil (node 22 (node 22
  (node 22 (node 22 (leaf 22) nil) nil) nil) nil))))) nil) (node 78 nil (node 78 (node 78 (node 78
  (node 78 (node 78 (node 39 (node 39 (node 39 (leaf 39) nil) nil) nil) (node 39 nil (node 39 nil
  (node 39 nil (leaf 39))))) nil) nil) nil) nil))) nil) nil))) (node 31 nil (node 31 (node 31
  (node 31 (node 31 (node 31 (node 31 nil (node 31 nil (node 31 nil (node 31 nil (node 31 nil
  (node 31 nil (node 31 nil (node 31 nil (leaf 31))))))))) nil) nil) nil) nil) nil))) (node 520
  (node 54 (node 25 nil (node 25 (node 25 (node 25 (node 25 (node 25 nil (node 25 nil (node 25 nil
  (node 25 nil (node 25 nil (node 25 nil (node 25 nil (node 25 nil (leaf 25))))))))) nil) nil)
  nil) nil)) (node 29 (node 29 (node 29 (node 29 (node 29 (node 29 nil (node 29 nil (node 29 nil
  (node 29 nil (node 29 (node 5 nil (node 5 nil (node 5 nil (leaf 5)))) (node 24 (node 24 (node 24
  (leaf 24) nil) nil) nil)))))) nil) nil) nil) nil) nil)) (node 466 (node 152 (node 152 (node 152
  (node 152 (node 152 (node 152 (node 115 (node 108 (node 77 (node 48 (node 48 (node 48 (node 48
  (leaf 34) (leaf 14)) nil) nil) nil) (node 29 nil (node 29 nil (node 29 nil (node 29 nil (leaf
  29)))))) (node 31 (node 13 nil (node 13 nil (node 13 nil (node 13 nil (leaf 13))))) (node 18
  (node 7 nil (node 7 nil (node 7 (leaf 7) nil))) (node 11 nil (node 11 (node 11 (leaf 11) nil)
  nil))))) (node 7 nil (node 7 (node 7 (node 7 nil (node 7 nil (node 7 (leaf 7) nil))) nil) nil)))
  (node 37 (node 5 (node 2 (node 2 (node 2 (node 2 (node 2 nil (leaf 2)) nil) nil) nil) nil) (node
  3 (node 3 (node 3 nil (node 3 nil (node 3 (leaf 3) nil))) nil) nil)) (node 32 (node 32 (node 32
  (node 32 (node 27 (node 17 nil (leaf 17)) (node 10 (leaf 9) (leaf 1))) (node 5 nil (node 5 (leaf
  5) nil))) nil) nil) nil))) nil) nil) nil) nil) nil) (node 314 nil (node 314 (node 32 (node 32
  nil (node 32 nil (node 32 nil (node 32 nil (node 32 (node 32 (node 32 nil (node 32 nil (node 32
  (node 27 (leaf 27) nil) (node 5 nil (leaf 5))))) nil) nil))))) nil) (node 282 (node 18 nil (node
  18 nil (node 18 nil (node 18 nil (node 18 (node 11 (node 9 nil (node 9 nil (node 9 nil (node 9
  nil (leaf 9))))) (node 2 nil (node 2 nil (node 2 nil (node 2 nil (leaf 2)))))) (node 7 (node 2
  nil (node 2 nil (node 2 nil (node 2 nil (leaf 2))))) (node 5 (node 5 (node 5 (node 5 (leaf 5)
  nil) nil) nil) nil))))))) (node 264 (node 108 (node 108 (node 66 (node 66 nil (node 66 nil (node
  66 nil (node 66 nil (node 66 (node 33 (leaf 33) nil) (node 33 nil (leaf 33))))))) nil) (node 42
  nil (node 42 (node 42 (node 42 (node 42 (node 42 nil (node 42 nil (leaf 42))) nil) nil) nil)
  nil))) nil) (node 156 (node 3 nil (node 3 (node 3 (node 3 (node 3 (node 3 (node 3 nil (node 3
  nil (leaf 3))) nil) nil) nil) nil) nil)) (node 153 (node 49 (node 49 (node 49 (node 49 (node 49
  (node 49 (node 47 (leaf 47) nil) (node 2 nil (leaf 2))) nil) nil) nil) nil) nil) (node 104 nil
  (node 104 (node 8 (node 8 nil (node 8 nil (node 8 nil (node 8 nil (leaf 8))))) nil) (node 96
  (node 5 nil (node 5 nil (node 5 nil (node 5 nil (leaf 5))))) (node 91 (node 49 (node 49 (node 49
  (leaf 49) nil) nil) nil) (node 42 nil (node 42 nil (node 42 nil (leaf
  42))))))))))))))))))))))))) (node 377 (node 343 (node 210 (node 210 (node 210 nil (node 210 nil
  (node 210 nil (node 210 nil (node 210 (node 121 (node 121 (node 121 (node 121 (node 121 (node
  121 (node 47 nil (node 47 nil (node 47 nil (node 47 nil (node 47 (node 23 nil (node 23 nil (node
  23 nil (node 23 nil (leaf 23))))) (node 24 (node 24 (node 24 (node 24 (leaf 24) nil) nil) nil)
  nil)))))) (node 74 (node 33 nil (node 33 (node 17 (node 17 nil (node 17 nil (node 17 nil (node
  17 nil (node 17 nil (leaf 17)))))) nil) (node 16 nil (node 16 (node 16 (node 7 nil (node 7 (node
  7 (leaf 7) nil) nil)) (node 9 (node 9 (node 9 (leaf 9) nil) nil) nil)) nil)))) (node 41 (node 41
  (node 41 (node 41 (node 41 (node 41 (node 41 (node 20 (leaf 20) nil) (node 21 nil (leaf 21)))
  nil) nil) nil) nil) nil) nil))) nil) nil) nil) nil) nil) (node 89 nil (node 89 nil (node 89 nil
  (node 89 nil (node 89 (node 41 (node 41 nil (node 41 nil (node 41 nil (node 41 nil (node 41
  (node 21 nil (node 21 nil (node 21 (node 5 nil (leaf 5)) (node 16 (leaf 16) nil)))) (node 20
  (node 14 nil (node 14 (node 14 nil (leaf 14)) nil)) (node 6 (node 6 (node 6 (leaf 6) nil) nil)
  nil))))))) nil) (node 48 nil (node 48 (node 48 (node 48 (node 48 (node 48 (node 46 (node 46
  (node 46 (node 46 (leaf 23) (leaf 23)) nil) nil) nil) (node 2 nil (node 2 nil (node 2 nil (node
  2 nil (leaf 2)))))) nil) nil) nil) nil)))))))))))) nil) nil) (node 133 nil (node 133 nil (node
  133 (node 133 (node 133 (node 133 (node 133 (node 112 (node 112 (node 112 (node 112 (node 112
  (node 112 (node 70 (node 42 nil (node 42 nil (node 42 nil (node 42 nil (node 42 nil (node 42
  (node 1 nil (node 1 nil (leaf 1))) (node 41 (node 11 nil (leaf 11)) (node 30 (leaf 15) (leaf
  15))))))))) (node 28 (node 10 nil (node 10 nil (node 10 nil (node 10 (node 10 (node 10 (node 2
  (leaf 2) nil) (node 8 nil (leaf 8))) nil) nil)))) (node 18 (node 18 nil (node 18 nil (node 18
  (node 18 (node 18 (node 18 (leaf 18) nil) nil) nil) nil))) nil))) (node 42 (node 13 (node 13
  (node 5 (node 5 (node 5 (node 5 (node 5 nil (node 5 (leaf 5) nil)) nil) nil) nil) nil) (node 8
  nil (node 8 nil (node 8 (node 8 (node 8 (node 8 (leaf 8) nil) nil) nil) nil)))) nil) (node 29
  (node 29 (node 29 (node 29 (node 29 nil (node 29 (node 9 (node 9 (leaf 9) nil) nil) (node 20 nil
  (node 20 nil (leaf 20))))) nil) nil) nil) nil))) nil) nil) nil) nil) nil) (node 21 nil (node 21
  (node 17 nil (node 17 nil (node 17 nil (node 17 nil (node 17 nil (node 17 (node 17 (node 17 nil
  (node 17 (node 17 nil (node 17 (node 1 (node 1 (leaf 1) nil) nil) (node 16 nil (node 16 (leaf 5)
  (leaf 11))))) nil)) nil) nil)))))) (node 4 (node 4 nil (node 4 nil (node 4 nil (node 4 nil (node
  4 (node 4 (node 4 nil (node 4 (node 4 nil (node 4 (node 4 (node 4 (leaf 4) nil) nil) nil)) nil))
  nil) nil))))) nil)))) nil) nil) nil) nil)))) (node 34 (node 34 nil (node 34 nil (node 34 (node
  34 (node 34 (node 34 (node 34 (node 34 (node 34 (node 34 (node 34 (node 34 (node 34 (node 34
  (node 29 (node 5 nil (node 5 (node 5 (node 5 nil (node 5 nil (node 5 nil (node 5 nil (leaf
  5))))) nil) nil)) (node 24 (node 7 (node 7 (node 7 nil (node 7 nil (node 7 nil (node 7 nil (leaf
  7))))) nil) nil) (node 17 nil (node 17 nil (node 17 (node 17 (node 15 (node 15 (leaf 15) nil)
  nil) (node 2 nil (node 2 nil (leaf 2)))) nil))))) (node 5 (node 5 (node 5 (node 5 (node 5 (node
  5 (node 5 nil (node 5 (leaf 5) nil)) nil) nil) nil) nil) nil) nil)) nil) nil) nil) nil) nil)
  nil) nil) nil) nil) nil) nil))) nil))) (node 994 (node 37 (node 37 (node 37 (node 37 (node 37
  nil (node 37 nil (node 37 nil (node 37 nil (node 37 (node 37 (node 37 (node 37 (node 37 (node 37
  (node 37 (node 37 (node 37 (node 20 (node 20 nil (node 20 nil (node 20 nil (node 20 nil (node 20
  (node 20 (leaf 20) nil) nil))))) nil) (node 17 nil (node 17 (node 17 (node 17 (node 17 (node 17
  nil (node 17 nil (leaf 17))) nil) nil) nil) nil))) nil) nil) nil) nil) nil) nil) nil) nil)))))
  nil) nil) nil) nil) (node 957 (node 957 (node 957 (node 510 (node 510 nil (node 510 nil (node
  510 nil (node 510 nil (node 510 (node 166 (node 143 (node 64 (node 38 nil (node 38 nil (node 38
  nil (node 38 nil (node 38 nil (node 38 nil (node 38 nil (node 38 nil (node 38 (node 4 nil (node
  4 nil (node 4 nil (leaf 4)))) (node 34 (node 5 nil (node 5 nil (leaf 5))) (node 29 (node 7 nil
  (leaf 7)) (node 22 (leaf 11) (leaf 11))))))))))))) (node 26 (node 26 nil (node 26 nil (node 26
  nil (node 26 nil (node 26 (node 4 nil (node 4 (node 4 nil (node 4 nil (node 4 nil (node 4 nil
  (leaf 4))))) nil)) (node 22 (node 5 (node 5 nil (node 5 nil (node 5 nil (node 5 nil (leaf 5)))))
  nil) (node 17 nil (node 17 (node 17 (node 17 (node 17 (leaf 17) nil) nil) nil) nil)))))))) nil))
  (node 79 (node 2 (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2
  nil (node 2 (node 2 (node 2 (node 2 (leaf 2) nil) nil) nil) nil)))))))) nil) (node 77 (node 11
  (node 11 nil (node 11 nil (node 11 nil (node 11 (node 11 (node 11 nil (node 11 nil (node 11 nil
  (node 11 nil (node 11 nil (leaf 11)))))) nil) nil)))) nil) (node 66 (node 66 (node 66 (node 38
  (node 38 nil (node 38 nil (node 38 nil (node 38 nil (node 38 (node 21 (node 21 (leaf 21) nil)
  nil) (node 17 nil (node 17 nil (leaf 17)))))))) nil) (node 28 nil (node 28 (node 28 (node 28
  (node 28 (node 28 (node 25 (node 18 (leaf 18) nil) (node 7 nil (leaf 7))) (node 3 nil (node 3
  nil (leaf 3)))) nil) nil) nil) nil))) nil) nil)))) (node 23 (node 23 (node 23 (node 23 nil (node
  23 nil (node 23 nil (node 23 nil (node 23 (node 23 (node 23 (node 23 (node 1 (node 1 nil (node 1
  nil (leaf 1))) nil) (node 22 nil (node 22 (node 19 (leaf 14) (leaf 5)) (node 3 (leaf 3) nil))))
  nil) nil) nil))))) nil) nil) nil)) (node 344 (node 32 (node 32 (node 32 (node 32 nil (node 32
  nil (node 32 nil (node 32 nil (node 32 (node 32 (node 32 (node 32 (node 32 (node 32 (node 15
  (leaf 15) nil) (node 17 nil (leaf 17))) nil) nil) nil) nil) nil))))) nil) nil) nil) (node 312
  (node 76 (node 27 (node 18 nil (node 18 (node 18 (node 18 (node 18 nil (node 18 nil (node 18 nil
  (node 18 nil (node 18 nil (node 18 nil (node 18 nil (leaf 18)))))))) nil) nil) nil)) (node 9
  (node 9 (node 9 (node 9 (node 9 nil (node 9 nil (node 9 nil (node 9 (node 9 nil (node 9 nil
  (node 9 (leaf 9) nil))) nil)))) nil) nil) nil) nil)) (node 49 (node 49 (node 49 (node 49 (node
  49 (node 49 (node 18 (node 11 nil (node 11 nil (node 11 nil (node 11 nil (node 11 (leaf 11)
  nil))))) (node 7 nil (node 7 (node 7 nil (node 7 (node 7 nil (leaf 7)) nil)) nil))) (node 31
  (node 6 nil (node 6 (node 6 (node 3 nil (node 3 nil (leaf 3))) (node 3 (node 3 nil (leaf 3))
  nil)) nil)) (node 25 (node 21 (node 21 (node 21 (node 17 (leaf 17) nil) (node 4 nil (leaf 4)))
  nil) nil) (node 4 (node 4 (node 4 (node 4 nil (leaf 4)) nil) nil) nil)))) nil) nil) nil) nil)
  nil)) (node 236 (node 69 (node 69 (node 69 (node 69 (node 69 (node 69 (node 69 (node 69 (node 54
  (node 25 (node 25 (node 25 (leaf 25) nil) nil) nil) (node 29 nil (node 29 nil (node 29 nil (leaf
  29))))) (node 15 (node 15 (node 15 (node 15 (leaf 15) nil) nil) nil) nil)) nil) nil) nil) nil)
  nil) nil) nil) (node 167 nil (node 167 nil (node 167 nil (node 167 (node 66 (node 66 (node 38
  (node 38 nil (node 38 nil (node 38 nil (node 38 (node 2 (leaf 2) nil) (node 36 nil (leaf
  36)))))) nil) (node 28 nil (node 28 (node 28 (node 28 (node 7 nil (node 7 nil (leaf 7))) (node
  21 (node 21 (leaf 21) nil) nil)) nil) nil))) nil) (node 101 nil (node 101 (node 29 (node 29
  (node 29 (node 29 (node 29 nil (node 29 (leaf 29) nil)) nil) nil) nil) nil) (node 72 nil (node
  72 (node 6 nil (node 6 nil (node 6 nil (node 6 nil (leaf 6))))) (node 66 (node 14 nil (node 14
  nil (node 14 (leaf 7) (leaf 7)))) (node 52 (node 29 (node 29 (leaf 29) nil) nil) (node 23 nil
  (node 23 nil (leaf 23))))))))))))))))))))) nil) (node 447 nil (node 447 (node 447 (node 447
  (node 447 (node 447 (node 312 (node 303 (node 104 (node 102 (node 88 (node 88 (node 88 (node 88
  (node 78 (node 68 (node 56 (node 38 (node 38 (node 38 (node 38 (leaf 19) (leaf 19)) nil) nil)
  nil) (node 18 nil (node 18 nil (node 18 nil (node 18 nil (leaf 18)))))) (node 12 (node 12 nil
  (node 12 nil (node 12 nil (node 12 nil (leaf 12))))) nil)) (node 10 (node 10 (node 10 (node 2
  (node 2 nil (node 2 (leaf 2) nil)) nil) (node 8 nil (node 8 (node 8 (leaf 8) nil) nil))) nil)
  nil)) (node 10 (node 6 (node 6 (node 6 (node 6 (node 6 nil (node 6 (leaf 6) nil)) nil) nil) nil)
  nil) (node 4 nil (node 4 nil (node 4 (node 4 (node 4 (node 4 (leaf 4) nil) nil) nil) nil)))))
  nil) nil) nil) (node 14 nil (node 14 nil (node 14 nil (node 14 nil (node 14 nil (node 14 (node
  14 (node 14 nil (node 14 nil (node 14 (node 14 (leaf 14) nil) nil))) nil) nil))))))) (node 2
  (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2 (node 2 (node 2 nil (node 2
  nil (node 2 (node 2 (leaf 2) nil) nil))) nil) nil)))))) nil)) (node 199 nil (node 199 (node 3
  (node 3 nil (node 3 nil (node 3 nil (node 3 nil (node 3 nil (node 3 (node 3 nil (node 3 (node 3
  (node 3 (leaf 3) nil) nil) nil)) nil)))))) nil) (node 196 nil (node 196 (node 84 (node 84 (node
  52 (node 52 (node 2 (node 2 (node 2 (node 2 (node 2 (leaf 2) nil) nil) nil) nil) nil) (node 50
  nil (node 50 nil (node 50 nil (node 50 (node 25 (leaf 25) nil) (node 25 nil (leaf 25))))))) nil)
  (node 32 nil (node 32 (node 32 (node 32 (node 32 (node 32 nil (node 32 (leaf 1) (leaf 31))) nil)
  nil) nil) nil))) nil) (node 112 nil (node 112 (node 32 (node 32 (node 32 (node 32 (node 32 (node
  32 (node 29 (leaf 26) (leaf 3)) (node 3 (leaf 3) nil)) nil) nil) nil) nil) nil) (node 80 nil
  (node 80 (node 12 (node 12 nil (node 12 nil (node 12 nil (node 12 nil (leaf 12))))) nil) (node
  68 nil (node 68 (node 36 (node 36 (node 36 (leaf 36) nil) nil) nil) (node 32 nil (node 32 nil
  (node 32 nil (leaf 32))))))))))))))) (node 9 (node 9 nil (node 9 (node 2 (node 2 nil (node 2 nil
  (node 2 nil (node 2 nil (node 2 (node 2 nil (node 2 nil (node 2 nil (node 2 (node 2 (leaf 2)
  nil) nil)))) nil))))) nil) (node 7 nil (node 7 (node 7 (node 7 (node 7 (node 7 (node 7 (node 7
  (node 7 (node 7 (node 7 (leaf 7) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil)))) nil))
  (node 135 nil (node 135 (node 135 (node 135 (node 86 (node 83 nil (node 83 nil (node 83 (node 20
  (node 20 nil (node 20 nil (node 20 nil (node 20 nil (node 20 (node 20 (leaf 20) nil) nil)))))
  nil) (node 63 (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2 nil (leaf
  2))))))) (node 61 (node 37 (node 37 (node 37 (node 37 (node 19 (leaf 19) nil) (node 18 nil (leaf
  18))) nil) nil) nil) (node 24 nil (node 24 nil (node 24 nil (node 24 nil (node 24 nil (leaf
  24))))))))))) (node 3 nil (node 3 (node 3 (node 3 (node 3 nil (node 3 nil (node 3 (node 3 (node
  3 nil (node 3 nil (leaf 3))) nil) nil))) nil) nil) nil))) (node 49 nil (node 49 (node 49 (node
  49 (node 49 (node 49 (node 41 (node 36 (node 17 (node 17 (node 17 (leaf 17) nil) nil) nil) (node
  19 nil (node 19 nil (node 19 nil (leaf 19))))) (node 5 (node 5 nil (node 5 nil (node 5 nil (leaf
  5)))) nil)) (node 8 (node 2 (node 2 nil (node 2 nil (node 2 nil (leaf 2)))) nil) (node 6 (node 6
  (node 6 (node 6 (leaf 6) nil) nil) nil) nil))) nil) nil) nil) nil))) nil) nil))) nil) nil) nil)
  nil))) nil) nil))) (node 308 (node 112 (node 112 (node 112 (node 112 (node 112 (node 112 nil
  (node 112 nil (node 112 (node 33 (node 30 nil (node 30 (node 30 (node 30 (node 30 (node 30 (node
  30 (node 30 (node 30 (node 30 nil (node 30 nil (node 30 nil (node 30 nil (node 30 nil (node 30
  (node 10 (leaf 10) nil) (node 20 nil (leaf 20)))))))) nil) nil) nil) nil) nil) nil) nil) nil))
  (node 3 (node 3 (node 3 (node 3 (node 3 (node 3 (node 3 (node 3 (node 3 (node 3 nil (node 3 nil
  (node 3 nil (node 3 nil (node 3 nil (node 3 (node 3 (leaf 3) nil) nil)))))) nil) nil) nil) nil)
  nil) nil) nil) nil) nil)) (node 79 (node 79 (node 79 (node 79 (node 79 (node 79 (node 79 (node
  79 (node 79 (node 79 (node 79 (node 65 (node 58 (node 43 (node 24 (node 24 (node 24 (leaf 24)
  nil) nil) nil) (node 19 nil (node 19 nil (node 19 nil (leaf 19))))) (node 15 (node 10 (node 2
  (node 2 (leaf 2) nil) nil) (node 8 nil (node 8 nil (leaf 8)))) (node 5 (node 5 nil (node 5 nil
  (leaf 5))) nil))) (node 7 nil (node 7 (node 7 (node 7 nil (node 7 nil (leaf 7))) nil) nil)))
  (node 14 nil (node 14 (node 14 (node 14 (node 14 (node 14 (leaf 14) nil) nil) nil) nil) nil)))
  nil) nil) nil) nil) nil) nil) nil) nil) nil) nil)))) nil) nil) nil) nil) nil) (node 196 (node
  196 (node 196 (node 196 (node 196 (node 196 nil (node 196 nil (node 196 (node 91 (node 91 nil
  (node 91 nil (node 91 nil (node 91 nil (node 91 (node 24 nil (node 24 nil (node 24 nil (node 24
  nil (node 24 nil (node 24 nil (node 24 nil (node 24 nil (node 24 (node 3 (node 3 (leaf 3) nil)
  nil) (node 21 nil (node 21 nil (leaf 21)))))))))))) (node 67 (node 33 nil (node 33 nil (node 33
  (node 5 nil (node 5 nil (node 5 (node 5 (node 5 nil (node 5 nil (node 5 nil (leaf 5)))) nil)
  nil))) (node 28 (node 8 nil (node 8 (node 8 (node 8 nil (node 8 nil (node 8 nil (leaf 8)))) nil)
  nil)) (node 20 (node 20 (node 20 (node 20 (node 18 (node 18 (leaf 17) (leaf 1)) nil) (node 2 nil
  (node 2 nil (leaf 2)))) nil) nil) nil))))) (node 34 (node 34 nil (node 34 (node 34 (node 34
  (node 17 nil (node 17 nil (node 17 nil (node 17 nil (node 17 nil (leaf 17)))))) (node 17 (node 1
  nil (node 1 nil (node 1 nil (node 1 (leaf 1) nil)))) (node 16 (node 16 (node 16 (node 16 (leaf
  16) nil) nil) nil) nil))) nil) nil)) nil))))))) nil) (node 105 nil (node 105 (node 105 (node 105
  (node 105 (node 105 (node 32 (node 22 (node 14 nil (node 14 nil (node 14 nil (node 14 nil (node
  14 (node 5 nil (node 5 (node 5 (node 5 (leaf 5) nil) nil) nil)) (node 9 nil (node 9 nil (node 9
  nil (node 9 nil (leaf 9)))))))))) (node 8 (node 3 nil (node 3 nil (node 3 nil (node 3 nil (node
  3 nil (node 3 nil (node 3 nil (node 3 nil (leaf 3))))))))) (node 5 (node 5 nil (node 5 nil (node
  5 nil (node 5 nil (node 5 nil (node 5 nil (node 5 nil (leaf 5)))))))) nil))) (node 10 nil (node
  10 (node 10 (node 10 nil (node 10 nil (node 10 (node 10 (node 5 nil (node 5 (node 5 (leaf 5)
  nil) nil)) (node 5 (node 5 (node 5 (leaf 5) nil) nil) nil)) nil))) nil) nil))) (node 73 nil
  (node 73 (node 49 (node 49 (node 49 (node 47 (node 47 (node 22 (node 22 (node 22 (node 22 (leaf
  22) nil) nil) nil) nil) (node 25 nil (node 25 nil (node 25 (node 4 (leaf 4) nil) (node 21 nil
  (leaf 21)))))) nil) (node 2 (node 2 (node 2 (node 2 (node 2 nil (node 2 nil (leaf 2))) nil) nil)
  nil) nil)) nil) nil) (node 24 nil (node 24 nil (node 24 (node 2 nil (node 2 (node 2 nil (node 2
  nil (node 2 nil (node 2 nil (leaf 2))))) nil)) (node 22 (node 1 (node 1 nil (node 1 nil (node 1
  nil (node 1 nil (leaf 1))))) nil) (node 21 nil (node 21 (node 21 (node 21 (node 21 (leaf 21)
  nil) nil) nil) nil))))))))) nil) nil) nil) nil))))) nil) nil) nil) nil) nil))) (node 1506 nil
  (node 1506 (node 125 (node 125 (node 125 (node 125 (node 125 (node 125 nil (node 125 (node 6
  (node 6 (node 6 nil (node 6 (node 6 (node 6 (node 6 (node 6 (node 6 nil (node 6 nil (node 6 nil
  (node 6 (node 6 (node 6 (node 6 (node 6 (node 6 (node 3 (leaf 3) nil) (node 3 nil (leaf 3)))
  nil) nil) nil) nil) nil)))) nil) nil) nil) nil) nil)) nil) nil) (node 119 (node 119 (node 119
  nil (node 119 nil (node 119 nil (node 119 nil (node 119 (node 103 (node 85 (node 60 (node 60
  (node 16 (node 16 (node 16 (node 16 (node 16 (node 16 (node 16 (leaf 16) nil) nil) nil) nil)
  nil) nil) nil) (node 44 nil (node 44 (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil
  (leaf 7)))))) (node 37 (node 13 nil (node 13 nil (node 13 nil (node 13 nil (leaf 13))))) (node
  24 (node 22 (node 22 (node 22 (leaf 22) nil) nil) nil) (node 2 nil (node 2 nil (node 2 nil (leaf
  2))))))))) nil) (node 25 nil (node 25 (node 25 (node 25 (node 25 (node 25 (node 7 nil (node 7
  nil (node 7 nil (leaf 7)))) (node 18 (node 6 nil (node 6 nil (leaf 6))) (node 12 (node 12 (leaf
  12) nil) nil))) nil) nil) nil) nil))) (node 18 nil (node 18 nil (node 18 nil (node 18 nil (node
  18 nil (node 18 nil (node 18 (node 1 nil (node 1 (node 1 (leaf 1) nil) nil)) (node 17 (node 17
  (node 17 (leaf 17) nil) nil) nil))))))))) (node 16 nil (node 16 (node 16 (node 16 (node 16 (node
  16 (node 16 (node 16 (node 16 (node 14 (node 6 nil (leaf 6)) (node 8 (leaf 3) (leaf 5))) (node 2
  nil (node 2 (leaf 2) nil))) nil) nil) nil) nil) nil) nil) nil))))))) nil) nil))) nil) nil) nil)
  nil) nil) (node 1381 nil (node 1381 nil (node 1381 nil (node 1381 nil (node 1381 nil (node 1381
  (node 493 (node 470 (node 470 (node 470 (node 92 nil (node 92 nil (node 92 nil (node 92 nil
  (node 92 nil (node 92 nil (node 92 nil (node 92 nil (node 92 (node 4 nil (node 4 nil (node 4 nil
  (node 4 nil (node 4 (node 4 nil (leaf 4)) nil))))) (node 88 (node 9 nil (node 9 nil (node 9
  (node 6 nil (node 6 nil (leaf 6))) (node 3 (node 3 nil (leaf 3)) nil)))) (node 79 (node 42 (node
  42 (node 42 (node 42 (leaf 42) nil) nil) nil) nil) (node 37 nil (node 37 nil (node 37 nil (node
  37 (leaf 22) (leaf 15)))))))))))))))) (node 378 (node 79 nil (node 79 nil (node 79 nil (node 79
  nil (node 79 nil (node 79 nil (node 79 (node 59 (node 44 (node 34 (node 13 (node 10 (node 10
  (node 10 (leaf 8) (leaf 2)) nil) nil) (node 3 nil (node 3 nil (node 3 nil (leaf 3))))) (node 21
  (node 21 (node 21 (node 21 (leaf 21) nil) nil) nil) nil)) (node 10 nil (node 10 nil (node 10
  (node 10 nil (node 10 nil (leaf 10))) nil)))) (node 15 (node 2 nil (node 2 nil (node 2 (node 2
  nil (node 2 nil (leaf 2))) nil))) (node 13 nil (node 13 nil (node 13 nil (node 13 (node 13 nil
  (leaf 13)) nil)))))) (node 20 (node 19 (node 19 nil (node 19 (node 19 nil (node 19 nil (node 19
  nil (leaf 19)))) nil)) nil) (node 1 nil (node 1 (node 1 (node 1 (node 1 (node 1 (leaf 1) nil)
  nil) nil) nil) nil)))))))))) (node 299 (node 85 nil (node 85 nil (node 85 (node 28 (node 28
  (node 28 nil (node 28 nil (node 28 nil (node 28 nil (node 28 nil (node 28 nil (node 28 (node 10
  (leaf 10) nil) (node 18 nil (leaf 18))))))))) nil) nil) (node 57 (node 9 (node 9 (node 8 nil
  (node 8 nil (node 8 nil (node 8 nil (node 8 nil (node 8 (node 8 (leaf 8) nil) nil)))))) (node 1
  nil (node 1 (node 1 (node 1 (node 1 (node 1 (node 1 (leaf 1) nil) nil) nil) nil) nil) nil)))
  nil) (node 48 nil (node 48 (node 48 (node 48 (node 48 (node 48 (node 23 (node 23 (node 23 (leaf
  23) nil) nil) nil) (node 25 nil (node 25 nil (node 25 nil (leaf 25))))) nil) nil) nil) nil))))))
  (node 214 (node 174 (node 125 (node 62 (node 24 nil (node 24 nil (node 24 nil (node 24 nil (node
  24 nil (node 24 nil (node 24 nil (node 24 (node 6 (leaf 6) nil) (node 18 nil (leaf 18))))))))))
  (node 38 (node 38 nil (node 38 nil (node 38 nil (node 38 (node 26 (node 26 (node 26 nil (node 26
  nil (leaf 26))) nil) nil) (node 12 nil (node 12 nil (node 12 (node 12 (leaf 12) nil) nil)))))))
  nil)) (node 63 (node 63 (node 63 (node 31 (node 31 (node 31 nil (node 31 nil (node 31 nil (node
  31 nil (node 31 (leaf 1) (leaf 30)))))) nil) nil) (node 32 nil (node 32 nil (node 32 (node 32
  (node 32 (node 32 (node 32 (leaf 29) (leaf 3)) nil) nil) nil) nil)))) nil) nil)) (node 49 (node
  49 (node 49 (node 49 (node 49 (node 49 (node 49 (node 20 (node 20 (node 20 nil (node 20 nil
  (leaf 20))) nil) nil) (node 29 nil (node 29 nil (node 29 (node 29 (leaf 29) nil) nil)))) nil)
  nil) nil) nil) nil) nil)) (node 40 (node 40 (node 40 (node 40 (node 40 (node 40 (node 40 (node
  40 (node 40 (node 40 (node 40 (node 30 (leaf 30) nil) (node 10 nil (leaf 10))) nil) nil) nil)
  nil) nil) nil) nil) nil) nil) nil))))) nil) nil) (node 23 nil (node 23 nil (node 23 (node 23
  (node 23 (node 23 (node 23 (node 23 (node 23 (node 23 nil (node 23 nil (node 23 nil (node 23
  (node 23 (node 23 (node 6 (node 6 nil (node 6 nil (leaf 6))) nil) (node 17 nil (node 17 (node 7
  (leaf 7) nil) (node 10 nil (leaf 10))))) nil) nil)))) nil) nil) nil) nil) nil) nil) nil))))
  (node 888 (node 27 nil (node 27 nil (node 27 (node 27 (node 27 (node 27 (node 27 (node 27 (node
  27 (node 27 nil (node 27 (node 6 (node 6 nil (node 6 nil (node 6 nil (node 6 nil (node 6 nil
  (node 6 nil (leaf 6))))))) nil) (node 21 nil (node 21 (node 21 (node 21 (node 21 (node 21 (node
  8 (leaf 3) (leaf 5)) (node 13 (leaf 5) (leaf 8))) nil) nil) nil) nil)))) nil) nil) nil) nil)
  nil) nil) nil))) (node 861 (node 33 nil (node 33 (node 33 (node 33 (node 33 (node 33 (node 33
  (node 33 (node 33 (node 5 nil (node 5 (node 5 nil (node 5 nil (node 5 nil (node 5 nil (node 5
  nil (node 5 nil (leaf 5))))))) nil)) (node 28 (node 12 (node 12 nil (node 12 nil (node 12 (node
  12 (node 12 (node 7 nil (leaf 7)) (node 5 (leaf 5) nil)) nil) nil))) nil) (node 16 nil (node 16
  (node 16 (node 16 (node 16 (node 16 (node 16 (leaf 16) nil) nil) nil) nil) nil) nil)))) nil)
  nil) nil) nil) nil) nil) nil)) (node 828 (node 178 (node 129 (node 129 (node 129 (node 129 (node
  129 (node 129 (node 129 (node 124 (node 105 (node 76 (node 68 (node 58 (node 40 (node 21 (node
  21 (leaf 21) nil) nil) (node 19 nil (node 19 nil (leaf 19)))) (node 18 (node 15 (node 7 nil
  (leaf 7)) (node 8 nil (leaf 8))) (node 3 nil (node 3 nil (leaf 3))))) (node 10 (node 10 (node 10
  (node 10 (leaf 10) nil) nil) nil) nil)) (node 8 (node 8 (node 8 (node 8 (node 8 (leaf 8) nil)
  nil) nil) nil) nil)) (node 29 nil (node 29 nil (node 29 nil (node 29 nil (node 29 (node 1 (leaf
  1) nil) (node 28 nil (leaf 28)))))))) (node 19 (node 19 nil (node 19 nil (node 19 nil (node 19
  nil (node 19 (node 19 (leaf 19) nil) nil))))) nil)) (node 5 (node 5 (node 5 nil (node 5 nil
  (node 5 nil (node 5 nil (node 5 (node 5 (leaf 5) nil) nil))))) nil) nil)) nil) nil) nil) nil)
  nil) nil) (node 49 nil (node 49 nil (node 49 nil (node 49 nil (node 49 nil (node 49 (node 13 nil
  (node 13 (node 13 (node 13 nil (node 13 nil (node 13 (node 13 (node 13 nil (node 13 nil (leaf
  13))) nil) nil))) nil) nil)) (node 36 (node 36 (node 36 (node 36 (node 23 (node 23 nil (node 23
  nil (node 23 nil (node 23 nil (leaf 23))))) nil) (node 13 nil (node 13 (node 13 (node 13 (node
  13 (leaf 13) nil) nil) nil) nil))) nil) nil) nil)))))))) (node 650 (node 157 (node 157 nil (node
  157 nil (node 157 nil (node 157 nil (node 157 (node 121 (node 74 nil (node 74 nil (node 74 nil
  (node 74 nil (node 74 (node 30 (node 30 (node 30 (leaf 30) nil) nil) nil) (node 44 nil (node 44
  (node 7 (leaf 7) nil) (node 37 nil (leaf 37))))))))) (node 47 (node 47 (node 47 (node 47 (node
  47 (node 10 (node 10 (node 2 (leaf 2) nil) (node 8 (leaf 6) (leaf 2))) nil) (node 37 nil (node
  37 (node 13 (leaf 13) nil) (node 24 nil (leaf 24))))) nil) nil) nil) nil)) (node 36 (node 36
  (node 36 (node 36 (node 36 (node 36 (node 36 (node 36 (node 30 (leaf 16) (leaf 14)) (node 6
  (leaf 6) nil)) nil) nil) nil) nil) nil) nil) nil)))))) nil) (node 493 (node 4 nil (node 4 nil
  (node 4 nil (node 4 nil (node 4 nil (node 4 (node 4 (node 4 (node 4 (node 4 (node 4 nil (node 4
  nil (node 4 nil (node 4 nil (leaf 4))))) nil) nil) nil) nil) nil)))))) (node 489 (node 253 (node
  209 (node 172 (node 123 nil (node 123 nil (node 123 nil (node 123 (node 5 nil (node 5 (node 5
  (node 5 nil (node 5 nil (node 5 nil (leaf 5)))) nil) nil)) (node 118 (node 52 (node 52 (node 52
  (node 52 (node 40 (leaf 22) (leaf 18)) (node 12 (leaf 12) nil)) nil) nil) nil) (node 66 nil
  (node 66 nil (node 66 (node 17 nil (node 17 nil (leaf 17))) (node 49 (node 28 (leaf 28) nil)
  (node 21 nil (leaf 21))))))))))) (node 49 (node 49 (node 49 (node 27 nil (node 27 nil (node 27
  (node 12 nil (node 12 nil (node 12 nil (node 12 nil (leaf 12))))) (node 15 (node 15 (node 2
  (node 2 (leaf 2) nil) nil) (node 13 nil (node 13 nil (leaf 13)))) nil)))) (node 22 (node 22
  (node 16 nil (node 16 nil (node 16 nil (node 16 nil (node 16 nil (leaf 16)))))) (node 6 (node 3
  nil (node 3 (node 3 (node 3 (leaf 3) nil) nil) nil)) (node 3 (node 3 (node 3 (node 3 (leaf 3)
  nil) nil) nil) nil))) nil)) nil) nil)) (node 37 (node 37 (node 37 (node 37 (node 37 (node 37 nil
  (node 37 nil (node 37 nil (node 37 (node 22 (node 22 (leaf 22) nil) nil) (node 15 nil (node 15
  nil (leaf 15))))))) nil) nil) nil) nil) nil)) (node 44 (node 44 (node 44 (node 44 (node 44 (node
  44 (node 44 (node 33 (node 30 (node 26 nil (node 26 nil (node 26 nil (leaf 26)))) (node 4 (node
  3 nil (node 3 nil (leaf 3))) (node 1 nil (node 1 (leaf 1) nil)))) (node 3 nil (node 3 nil (node
  3 (node 3 (leaf 3) nil) nil)))) (node 11 nil (node 11 nil (node 11 (node 11 (node 11 (leaf 11)
  nil) nil) nil)))) nil) nil) nil) nil) nil) nil)) (node 236 (node 57 (node 57 (node 57 (node 57
  (node 57 (node 57 (node 57 (node 57 (node 57 (node 57 (node 43 (node 43 (leaf 43) nil) nil)
  (node 14 nil (node 14 nil (leaf 14)))) nil) nil) nil) nil) nil) nil) nil) nil) nil) (node 179
  nil (node 179 nil (node 179 nil (node 179 (node 4 (node 4 (node 4 nil (node 4 nil (node 4 (node
  4 (node 4 nil (node 4 nil (leaf 4))) nil) nil))) nil) nil) (node 175 (node 53 (node 36 nil (node
  36 nil (node 36 nil (node 36 nil (node 36 (node 36 (leaf 36) nil) nil))))) (node 17 (node 17
  (node 17 (node 17 (node 17 (node 17 (leaf 17) nil) nil) nil) nil) nil) nil)) (node 122 (node 23
  (node 23 (node 23 (node 23 (node 23 (node 23 (leaf 23) nil) nil) nil) nil) nil) nil) (node 99
  (node 37 (node 36 (node 36 (node 36 nil (node 36 nil (leaf 36))) nil) nil) (node 1 nil (node 1
  nil (node 1 (node 1 (leaf 1) nil) nil)))) (node 62 (node 2 nil (node 2 nil (node 2 (node 2 (leaf
  2) nil) nil))) (node 60 (node 4 nil (node 4 (node 4 (leaf 4) nil) nil)) (node 56 (node 8 (node 8
  (leaf 8) nil) nil) (node 48 nil (node 48 nil (leaf 48))))))))))))))))))))))))))))) (node 882
  (node 502 nil (node 502 nil (node 502 nil (node 502 nil (node 502 nil (node 502 (node 73 (node
  14 nil (node 14 nil (node 14 nil (node 14 (node 14 nil (node 14 nil (node 14 nil (node 14 nil
  (node 14 nil (node 14 nil (node 14 (node 14 (node 14 (node 14 (node 6 (node 6 (node 6 (node 6
  (node 2 (node 2 (leaf 2) nil) nil) (node 4 nil (node 4 nil (leaf 4)))) nil) nil) nil) (node 8
  nil (node 8 nil (node 8 nil (node 8 nil (node 8 (node 1 (leaf 1) nil) (node 7 nil (leaf
  7)))))))) nil) nil) nil))))))) nil)))) (node 59 nil (node 59 nil (node 59 nil (node 59 nil (node
  59 (node 59 (node 59 (node 9 (node 9 nil (node 9 nil (node 9 nil (node 9 nil (node 9 nil (node 9
  nil (node 9 nil (node 9 nil (node 9 nil (node 9 (node 7 (node 7 (leaf 7) nil) nil) (node 2 nil
  (node 2 nil (leaf 2))))))))))))) nil) (node 50 nil (node 50 (node 50 (node 50 nil (node 50 (node
  11 (node 11 (node 1 (node 1 (node 1 nil (node 1 nil (node 1 nil (node 1 nil (leaf 1))))) nil)
  nil) (node 10 nil (node 10 nil (node 10 (node 10 (node 10 (node 10 (leaf 10) nil) nil) nil)
  nil)))) nil) (node 39 (node 26 (node 26 (node 16 (node 16 nil (node 16 nil (node 16 nil (node 16
  nil (leaf 16))))) nil) (node 10 nil (node 10 (node 10 (node 10 (node 10 (leaf 10) nil) nil) nil)
  nil))) nil) (node 13 nil (node 13 nil (node 13 nil (node 13 nil (node 13 nil (node 13 nil (node
  13 nil (leaf 13))))))))))) nil) nil))) nil) nil)))))) (node 429 (node 135 nil (node 135 nil
  (node 135 nil (node 135 nil (node 135 (node 135 (node 135 (node 66 (node 66 nil (node 66 nil
  (node 66 nil (node 66 nil (node 66 (node 11 nil (node 11 nil (node 11 nil (node 11 nil (node 11
  nil (node 11 (node 11 (leaf 11) nil) nil)))))) (node 55 (node 22 (node 9 nil (node 9 (node 5 nil
  (node 5 nil (node 5 nil (leaf 5)))) (node 4 (node 4 nil (node 4 nil (leaf 4))) nil))) (node 13
  (node 13 (node 13 (node 6 nil (node 6 nil (leaf 6))) (node 7 nil (node 7 nil (leaf 7)))) nil)
  nil)) (node 33 (node 24 (node 24 (node 24 (node 24 (node 23 (leaf 23) nil) (node 1 nil (leaf
  1))) nil) nil) nil) (node 9 nil (node 9 nil (node 9 nil (node 9 nil (node 9 nil (leaf
  9))))))))))))) nil) (node 69 nil (node 69 (node 69 (node 69 (node 32 (node 32 nil (node 32 nil
  (node 32 nil (node 32 nil (node 32 (node 15 (node 8 (node 8 (leaf 8) nil) nil) (node 7 nil (node
  7 nil (leaf 7)))) (node 17 (node 5 nil (node 5 nil (leaf 5))) (node 12 (node 6 nil (leaf 6))
  (node 6 (leaf 6) nil)))))))) nil) (node 37 (node 37 (node 37 (node 37 (node 37 (node 37 (node 27
  (node 26 (node 13 (leaf 13) nil) (node 13 nil (leaf 13))) (node 1 (node 1 nil (leaf 1)) nil))
  (node 10 (node 1 (node 1 (leaf 1) nil) nil) (node 9 (node 9 (leaf 9) nil) nil))) nil) nil) nil)
  nil) nil)) nil) nil))) nil) nil))))) (node 294 (node 294 (node 294 (node 294 (node 287 (node 284
  (node 255 (node 210 (node 61 (node 8 (node 8 (node 8 (node 8 nil (node 8 nil (node 8 nil (node 8
  nil (node 8 nil (node 8 nil (node 8 nil (node 8 nil (leaf 8))))))))) nil) nil) nil) (node 53 nil
  (node 53 nil (node 53 nil (node 53 nil (node 53 nil (node 53 nil (node 53 nil (node 53 nil (node
  53 (node 20 (node 20 (leaf 20) nil) nil) (node 33 nil (node 33 nil (leaf 33))))))))))))) (node
  149 (node 44 nil (node 44 nil (node 44 nil (node 44 nil (node 44 nil (node 44 (node 31 (node 31
  (node 31 (node 4 (node 4 (leaf 4) nil) nil) (node 27 nil (node 27 nil (leaf 27)))) nil) nil)
  (node 13 nil (node 13 nil (node 13 (node 13 (node 13 (leaf 13) nil) nil) nil))))))))) (node 105
  (node 23 nil (node 23 nil (node 23 nil (node 23 nil (node 23 (node 23 (node 23 (node 23 (node 23
  (node 23 (leaf 23) nil) nil) nil) nil) nil) nil))))) (node 82 (node 82 (node 82 (node 82 (node
  82 (node 48 (node 48 (node 42 (node 40 (node 40 (leaf 24) (leaf 16)) nil) (node 2 nil (node 2
  nil (leaf 2)))) (node 6 nil (node 6 nil (node 6 nil (leaf 6))))) nil) (node 34 nil (node 34 nil
  (node 34 (node 8 nil (node 8 (leaf 8) nil)) (node 26 (node 17 (leaf 17) nil) (node 9 nil (leaf
  9))))))) nil) nil) nil) nil)))) (node 45 (node 45 (node 45 (node 45 nil (node 45 nil (node 45
  (node 45 (node 45 (node 9 (node 9 (node 4 nil (node 4 nil (node 4 nil (leaf 4)))) (node 5 (node
  5 nil (node 5 (leaf 5) nil)) nil)) nil) (node 36 nil (node 36 (node 8 (node 8 (node 8 (leaf 8)
  nil) nil) nil) (node 28 (node 6 (node 6 (leaf 6) nil) nil) (node 22 nil (node 22 nil (leaf
  22))))))) nil) nil))) nil) nil) nil)) (node 29 (node 29 (node 29 (node 29 (node 29 (node 10
  (node 10 nil (node 10 nil (node 10 nil (node 10 nil (node 10 nil (node 10 nil (node 10 nil (node
  10 nil (leaf 10))))))))) nil) (node 19 nil (node 19 (node 19 (node 19 (node 19 (node 19 (node 19
  nil (node 19 nil (node 19 (leaf 10) (leaf 9)))) nil) nil) nil) nil) nil))) nil) nil) nil) nil))
  (node 3 (node 3 (node 3 (node 3 (node 3 (node 3 nil (node 3 nil (node 3 (node 3 (node 3 (node 3
  (node 3 (node 3 (node 2 (node 2 (leaf 2) nil) nil) (node 1 nil (node 1 (leaf 1) nil))) nil) nil)
  nil) nil) nil))) nil) nil) nil) nil) nil)) (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node
  7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node 7 nil (node
  7 nil (node 7 nil (node 7 nil (node 7 nil (leaf 7)))))))))))))))))) nil) nil) nil)))))))) (node
  380 (node 380 nil (node 380 nil (node 380 nil (node 380 nil (node 380 (node 330 (node 330 nil
  (node 330 nil (node 330 (node 221 (node 80 (node 80 (node 80 (node 80 (node 80 (node 80 (node 80
  (node 46 (node 46 (node 15 (node 15 (node 15 nil (node 15 nil (node 15 nil (node 15 nil (node 15
  (leaf 15) nil))))) nil) nil) (node 31 nil (node 31 (node 12 (node 12 (node 12 (node 12 (node 12
  nil (leaf 12)) nil) nil) nil) nil) (node 19 nil (node 19 nil (node 19 nil (node 19 nil (node 19
  nil (leaf 19))))))))) nil) (node 34 nil (node 34 (node 29 (node 16 (node 16 (node 16 (node 16
  (node 16 (node 16 (leaf 12) (leaf 4)) nil) nil) nil) nil) nil) (node 13 nil (node 13 nil (node
  13 (node 1 nil (node 1 nil (node 1 nil (leaf 1)))) (node 12 (node 12 (node 12 (leaf 12) nil)
  nil) nil))))) (node 5 (node 5 nil (node 5 nil (node 5 (node 5 nil (node 5 (node 5 (leaf 5) nil)
  nil)) nil))) nil)))) nil) nil) nil) nil) nil) nil) (node 141 nil (node 141 nil (node 141 nil
  (node 141 nil (node 141 (node 27 (node 27 nil (node 27 nil (node 27 (node 6 (node 6 nil (node 6
  nil (node 6 nil (node 6 nil (node 6 (node 6 (leaf 6) nil) nil))))) nil) (node 21 nil (node 21
  (node 21 (node 21 (node 21 (node 21 (node 4 (leaf 4) nil) (node 17 nil (leaf 17))) nil) nil)
  nil) nil))))) nil) (node 114 nil (node 114 (node 53 (node 53 (node 53 (node 53 (node 22 (node 22
  (node 20 (node 20 (node 20 (leaf 20) nil) nil) nil) (node 2 nil (node 2 nil (node 2 nil (leaf
  2))))) nil) (node 31 nil (node 31 (node 6 nil (node 6 nil (node 6 (leaf 6) nil))) (node 25 (node
  25 (node 15 nil (leaf 15)) (node 10 (leaf 10) nil)) nil)))) nil) nil) nil) (node 61 nil (node 61
  nil (node 61 (node 10 (node 10 (node 10 (node 10 (node 10 (node 10 (leaf 10) nil) nil) nil) nil)
  nil) nil) (node 51 (node 4 (node 4 nil (node 4 nil (node 4 nil (node 4 nil (leaf 4))))) nil)
  (node 47 (node 1 nil (node 1 nil (node 1 nil (node 1 nil (leaf 1))))) (node 46 (node 25 (node 24
  (node 23 (leaf 19) (leaf 4)) (node 1 (leaf 1) nil)) (node 1 (node 1 (leaf 1) nil) nil)) (node 21
  (node 2 (node 2 (leaf 2) nil) nil) (node 19 nil (node 19 nil (leaf 19)))))))))))))))))) (node
  109 (node 22 nil (node 22 nil (node 22 nil (node 22 nil (node 22 (node 22 (node 22 (node 6 nil
  (node 6 (node 6 (node 6 (node 6 (node 6 nil (node 6 nil (node 6 nil (node 6 nil (leaf 6)))))
  nil) nil) nil) nil)) (node 16 (node 2 (node 2 (node 2 (node 2 (node 2 nil (node 2 nil (node 2
  nil (node 2 nil (leaf 2))))) nil) nil) nil) nil) (node 14 (node 12 (node 4 nil (node 4 nil (node
  4 (node 4 (node 4 nil (node 4 nil (leaf 4))) nil) nil))) (node 8 nil (node 8 nil (node 8 nil
  (node 8 nil (node 8 (node 4 (leaf 4) nil) (node 4 nil (leaf 4)))))))) (node 2 nil (node 2 (node
  2 (node 2 (node 2 (node 2 (node 2 (leaf 2) nil) nil) nil) nil) nil) nil))))) nil) nil))))) (node
  87 (node 87 (node 87 (node 87 (node 87 (node 30 (node 30 (node 3 nil (node 3 (node 3 (node 3
  (node 3 (node 3 nil (node 3 nil (node 3 nil (node 3 (leaf 3) nil)))) nil) nil) nil) nil)) (node
  27 nil (node 27 nil (node 27 nil (node 27 nil (node 27 nil (node 27 (node 6 (node 6 nil (node 6
  nil (leaf 6))) nil) (node 21 nil (node 21 (node 10 (leaf 10) nil) (node 11 nil (leaf
  11))))))))))) nil) (node 57 nil (node 57 (node 14 (node 14 nil (node 14 nil (node 14 nil (node
  14 nil (node 14 (node 14 (node 14 (node 14 (leaf 14) nil) nil) nil) nil))))) nil) (node 43 (node
  43 (node 43 (node 43 (node 39 (node 27 (node 22 (node 20 (node 20 (leaf 10) (leaf 10)) nil)
  (node 2 nil (node 2 (leaf 2) nil))) (node 5 nil (node 5 nil (node 5 (leaf 5) nil)))) (node 12
  nil (node 12 nil (node 12 nil (node 12 nil (leaf 12)))))) (node 4 (node 4 nil (node 4 nil (node
  4 nil (node 4 nil (leaf 4))))) nil)) nil) nil) nil)))) nil) nil) nil) nil))))) nil) (node 50 nil
  (node 50 (node 50 (node 50 (node 50 (node 50 (node 50 (node 50 (node 50 (node 50 (node 50 (node
  50 (node 50 (node 44 (node 42 (node 42 (node 42 (node 28 (node 27 (node 7 (node 7 (leaf 7) nil)
  nil) (node 20 nil (node 20 nil (leaf 20)))) (node 1 (node 1 nil (node 1 nil (leaf 1))) nil))
  (node 14 nil (node 14 (node 14 (node 14 nil (leaf 14)) nil) nil))) nil) nil) (node 2 nil (node 2
  nil (node 2 nil (node 2 nil (node 2 nil (node 2 (node 2 (leaf 2) nil) nil))))))) (node 6 nil
  (node 6 nil (node 6 nil (node 6 nil (node 6 (node 6 nil (node 6 (node 6 (leaf 6) nil) nil))
  nil)))))) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil))))))) nil))) (node 2492 (node
  413 (node 413 nil (node 413 nil (node 413 nil (node 413 nil (node 413 nil (node 413 (node 304
  (node 304 nil (node 304 nil (node 304 (node 182 (node 47 (node 47 (node 47 (node 47 (node 47
  (node 47 (node 47 (node 28 (node 28 nil (node 28 nil (node 28 nil (node 28 nil (node 28 (node 10
  (node 3 nil (node 3 (leaf 3) nil)) (node 7 (node 7 (leaf 7) nil) nil)) (node 18 (node 11 (node
  11 (leaf 11) nil) nil) (node 7 nil (node 7 nil (leaf 7))))))))) nil) (node 19 nil (node 19 (node
  19 (node 19 (node 19 (node 19 (node 12 (node 12 (node 12 (leaf 5) (leaf 7)) nil) nil) (node 7
  nil (node 7 nil (node 7 (leaf 1) (leaf 6))))) nil) nil) nil) nil))) nil) nil) nil) nil) nil)
  nil) (node 135 nil (node 135 nil (node 135 nil (node 135 nil (node 135 (node 23 (node 23 nil
  (node 23 (node 5 (node 5 (node 5 (node 5 (node 5 nil (node 5 nil (node 5 nil (node 5 nil (leaf
  5))))) nil) nil) nil) nil) (node 18 nil (node 18 nil (node 18 (node 18 (node 18 (node 18 (node
  18 (node 18 (leaf 18) nil) nil) nil) nil) nil) nil))))) nil) (node 112 nil (node 112 (node 50
  (node 50 (node 50 (node 36 (node 33 (node 33 (node 33 (node 17 (node 17 (leaf 17) nil) nil)
  (node 16 nil (node 16 nil (leaf 16)))) nil) nil) (node 3 nil (node 3 (node 3 (node 3 (node 3
  (leaf 3) nil) nil) nil) nil))) (node 14 nil (node 14 nil (node 14 nil (node 14 nil (node 14 nil
  (node 14 nil (leaf 14)))))))) nil) nil) (node 62 nil (node 62 nil (node 62 (node 31 (node 31
  (node 31 nil (node 31 (node 1 nil (node 1 nil (leaf 1))) (node 30 (node 15 nil (leaf 15)) (node
  15 (leaf 15) nil)))) nil) nil) (node 31 nil (node 31 nil (node 31 (node 13 (node 13 (node 13
  (leaf 13) nil) nil) nil) (node 18 nil (node 18 nil (node 18 nil (leaf 18)))))))))))))))))) (node
  122 (node 24 nil (node 24 nil (node 24 nil (node 24 nil (node 24 (node 24 (node 24 (node 10 nil
  (node 10 (node 8 (node 8 (node 8 (node 8 nil (node 8 nil (node 8 nil (node 8 nil (leaf 8)))))
  nil) nil) nil) (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2 nil (node 2
  nil (leaf 2)))))))))) (node 14 (node 1 (node 1 (node 1 (node 1 (node 1 nil (node 1 nil (node 1
  nil (node 1 (leaf 1) nil)))) nil) nil) nil) nil) (node 13 (node 13 nil (node 13 nil (node 13 nil
  (node 13 nil (node 13 nil (node 13 (node 8 (leaf 8) nil) (node 5 nil (leaf 5)))))))) nil))) nil)
  nil))))) (node 98 (node 98 (node 98 (node 98 (node 98 (node 52 (node 52 (node 17 (node 4 (node 4
  (node 4 (node 4 (node 4 (node 4 (node 4 (node 4 (leaf 4) nil) nil) nil) nil) nil) nil) nil) nil)
  (node 13 (node 13 (node 13 (node 13 (node 13 nil (node 13 nil (node 13 nil (node 13 (leaf 13)
  nil)))) nil) nil) nil) nil)) (node 35 nil (node 35 nil (node 35 nil (node 35 nil (node 35 nil
  (node 35 (node 16 (node 16 (node 13 (leaf 13) nil) (node 3 nil (leaf 3))) nil) (node 19 nil
  (node 19 (node 3 (leaf 3) nil) (node 16 nil (leaf 16))))))))))) nil) (node 46 nil (node 46 (node
  8 (node 8 nil (node 8 nil (node 8 nil (node 8 nil (node 8 (node 8 (node 8 (node 8 (leaf 8) nil)
  nil) nil) nil))))) nil) (node 38 (node 38 (node 38 (node 38 (node 33 (node 20 (node 20 (node 20
  (node 20 (leaf 8) (leaf 12)) nil) nil) nil) (node 13 nil (node 13 nil (node 13 nil (node 13 nil
  (leaf 13)))))) (node 5 (node 5 nil (node 5 nil (node 5 nil (node 5 nil (leaf 5))))) nil)) nil)
  nil) nil)))) nil) nil) nil) nil))))) nil) (node 109 nil (node 109 (node 109 (node 109 (node 109
  (node 109 (node 109 (node 109 (node 109 (node 109 (node 91 (node 91 (node 91 (node 91 (node 56
  (node 48 (node 28 (node 28 (node 28 (node 28 (node 28 (leaf 28) nil) nil) nil) nil) nil) (node
  20 nil (node 20 nil (node 20 nil (node 20 nil (node 20 (leaf 5) (leaf 15))))))) (node 8 (node 8
  nil (node 8 nil (node 8 nil (node 8 nil (node 8 (leaf 8) nil))))) nil)) (node 35 (node 6 (node 6
  nil (node 6 nil (node 6 nil (node 6 nil (node 6 (leaf 6) nil))))) nil) (node 29 (node 1 (node 1
  nil (node 1 nil (node 1 nil (node 1 (leaf 1) nil)))) nil) (node 28 (node 28 (node 28 (node 28
  (node 25 nil (leaf 25)) (node 3 (leaf 3) nil)) nil) nil) nil)))) nil) nil) nil) (node 18 nil
  (node 18 nil (node 18 nil (node 18 nil (node 18 nil (node 18 (node 18 (node 18 (node 18 (node 9
  (node 9 (leaf 9) nil) nil) (node 9 nil (node 9 nil (leaf 9)))) nil) nil) nil))))))) nil) nil)
  nil) nil) nil) nil) nil) nil)))))))) nil) (node 2079 (node 210 (node 210 nil (node 210 nil (node
  210 nil (node 210 nil (node 210 (node 210 (node 210 nil (node 210 nil (node 210 (node 210 (node
  210 (node 83 (node 72 (node 4 (node 4 (node 4 (node 4 (node 4 (node 4 (node 4 (node 4 (node 4
  (node 4 (node 4 (node 4 (node 4 (leaf 4) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil) nil)
  nil) nil) (node 68 nil (node 68 nil (node 68 nil (node 68 nil (node 68 nil (node 68 (node 6 nil
  (node 6 (node 6 nil (node 6 nil (node 6 nil (node 6 nil (node 6 nil (leaf 6)))))) nil)) (node 62
  (node 15 (node 15 (node 11 (node 11 (node 11 nil (node 11 nil (leaf 11))) nil) nil) (node 4 nil
  (node 4 nil (node 4 nil (node 4 nil (leaf 4)))))) nil) (node 47 (node 5 nil (node 5 nil (node 5
  (node 2 (node 2 (leaf 2) nil) nil) (node 3 nil (node 3 nil (leaf 3)))))) (node 42 (node 15 (node
  8 nil (node 8 (node 8 (leaf 8) nil) nil)) (node 7 (node 7 (node 7 (leaf 7) nil) nil) nil)) (node
  27 (node 9 (node 9 (node 9 (leaf 9) nil) nil) nil) (node 18 nil (node 18 nil (node 18 nil (leaf
  18))))))))))))))) (node 11 nil (node 11 (node 11 nil (node 11 nil (node 11 nil (node 11 nil
  (node 11 nil (node 11 (node 11 (node 11 (node 11 (node 11 (node 11 (node 11 (leaf 11) nil) nil)
  nil) nil) nil) nil) nil)))))) nil))) (node 127 nil (node 127 (node 67 (node 67 nil (node 67 nil
  (node 67 (node 27 (node 27 (node 9 (node 9 (node 9 (node 9 nil (node 9 nil (node 9 nil (node 9
  (leaf 9) nil)))) nil) nil) nil) (node 18 nil (node 18 nil (node 18 nil (node 18 nil (node 18 nil
  (node 18 nil (node 18 nil (leaf 18))))))))) nil) (node 40 nil (node 40 (node 34 (node 15 nil
  (node 15 nil (node 15 nil (node 15 nil (node 15 (node 15 (leaf 15) nil) nil))))) (node 19 (node
  16 (node 9 (node 9 (node 5 (node 5 (leaf 5) nil) nil) (node 4 nil (node 4 nil (leaf 4)))) nil)
  (node 7 (node 7 (node 7 nil (node 7 nil (leaf 7))) nil) nil)) (node 3 (node 3 (node 3 (node 3
  nil (node 3 nil (leaf 3))) nil) nil) nil))) (node 6 (node 6 (node 6 (node 6 (node 6 (node 6
  (node 6 (leaf 6) nil) nil) nil) nil) nil) nil) nil)))))) nil) (node 60 nil (node 60 (node 60
  (node 60 (node 60 (node 60 (node 32 (node 32 (node 31 (node 31 (node 23 (node 13 (node 12 (leaf
  12) nil) (node 1 nil (leaf 1))) (node 10 nil (node 10 nil (leaf 10)))) (node 8 (node 8 (node 8
  (leaf 4) (leaf 4)) nil) nil)) nil) (node 1 nil (node 1 nil (node 1 nil (node 1 nil (node 1 nil
  (leaf 1))))))) nil) (node 28 nil (node 28 nil (node 28 nil (node 28 (node 20 (node 19 (node 10
  (leaf 10) nil) (node 9 nil (leaf 9))) (node 1 (node 1 nil (leaf 1)) nil)) (node 8 (node 1 (node
  1 (leaf 1) nil) nil) (node 7 (node 7 (leaf 7) nil) nil))))))) nil) nil) nil) nil))))) nil)
  nil))) nil) nil))))) nil) (node 1869 nil (node 1869 (node 1869 (node 1869 (node 1038 (node 1038
  nil (node 1038 nil (node 1038 nil (node 1038 nil (node 1038 (node 520 (node 520 (node 393 (node
  362 (node 257 (node 251 (node 195 (node 158 (node 88 (node 88 (node 88 (node 88 (node 68 (node
  66 (node 28 (node 28 (node 28 (leaf 28) nil) nil) nil) (node 38 nil (node 38 nil (node 38 nil
  (leaf 38))))) (node 2 (node 2 (node 2 (node 2 (leaf 2) nil) nil) nil) nil)) (node 20 nil (node
  20 (node 20 (node 20 (node 20 (leaf 20) nil) nil) nil) nil))) nil) nil) nil) (node 70 nil (node
  70 nil (node 70 nil (node 70 (node 10 (node 1 nil (node 1 nil (node 1 (node 1 (leaf 1) nil)
  nil))) (node 9 nil (node 9 nil (node 9 nil (node 9 nil (leaf 9)))))) (node 60 (node 10 nil (node
  10 nil (node 10 (node 2 (leaf 2) nil) (node 8 nil (leaf 8))))) (node 50 (node 14 nil (node 14
  (node 14 (leaf 14) nil) nil)) (node 36 (node 18 (node 18 (leaf 18) nil) nil) (node 18 nil (node
  18 nil (leaf 18))))))))))) (node 37 (node 16 nil (node 16 nil (node 16 nil (node 16 (node 16
  (node 16 (node 16 (node 16 nil (node 16 nil (leaf 16))) nil) nil) nil) nil)))) (node 21 (node 21
  nil (node 21 nil (node 21 (node 21 (node 21 (node 21 (node 21 (node 16 (leaf 16) nil) (node 5
  nil (leaf 5))) nil) nil) nil) nil))) nil))) (node 56 (node 21 (node 21 nil (node 21 nil (node 21
  nil (node 21 (node 21 (node 21 (node 21 (node 21 (node 16 (leaf 16) nil) (node 5 nil (leaf 5)))
  nil) nil) nil) nil)))) nil) (node 35 (node 35 (node 35 (node 35 (node 35 nil (node 35 nil (node
  35 nil (node 35 nil (node 35 (node 15 (leaf 15) nil) (node 20 nil (leaf 20))))))) nil) nil) nil)
  nil))) (node 6 nil (node 6 (node 6 (node 6 (node 6 (node 6 (node 6 nil (node 6 nil (node 6 nil
  (node 6 nil (node 6 (node 6 (leaf 6) nil) nil))))) nil) nil) nil) nil) nil))) (node 105 nil
  (node 105 (node 19 (node 19 (node 19 (node 19 (node 19 (node 19 nil (node 19 nil (node 19 (node
  19 (node 19 nil (node 19 nil (leaf 19))) nil) nil))) nil) nil) nil) nil) nil) (node 86 nil (node
  86 nil (node 86 nil (node 86 nil (node 86 nil (node 86 (node 37 (node 37 (node 37 (node 37 (node
  25 (leaf 9) (leaf 16)) (node 12 (leaf 12) nil)) nil) nil) nil) (node 49 nil (node 49 nil (node
  49 (node 6 nil (node 6 nil (leaf 6))) (node 43 (node 23 (leaf 23) nil) (node 20 nil (leaf
  20))))))))))))))) (node 31 (node 17 nil (node 17 nil (node 17 nil (node 17 nil (node 17 nil
  (node 17 (node 10 (node 10 nil (node 10 nil (node 10 nil (node 10 (node 10 nil (node 10 nil
  (leaf 10))) nil)))) nil) (node 7 nil (node 7 (node 7 (node 7 (node 7 (node 7 (node 7 (leaf 7)
  nil) nil) nil) nil) nil) nil)))))))) (node 14 (node 14 nil (node 14 nil (node 14 nil (node 14
  nil (node 14 (node 14 (node 14 nil (node 14 nil (node 14 (node 14 nil (node 14 nil (node 14 nil
  (leaf 14)))) nil))) nil) nil))))) nil))) (node 127 (node 13 (node 13 nil (node 13 nil (node 13
  nil (node 13 nil (node 13 nil (node 13 (node 13 (node 13 nil (node 13 nil (node 13 (node 13 nil
  (node 13 nil (node 13 nil (leaf 13)))) nil))) nil) nil)))))) nil) (node 114 (node 18 (node 18
  nil (node 18 nil (node 18 nil (node 18 nil (node 18 (node 18 (node 18 nil (node 18 nil (node 18
  (node 18 (node 18 (node 18 (leaf 18) nil) nil) nil) nil))) nil) nil))))) nil) (node 96 nil (node
  96 (node 96 (node 96 (node 54 (node 54 nil (node 54 nil (node 54 nil (node 54 nil (node 54 (node
  27 (node 27 (node 27 (leaf 27) nil) nil) nil) (node 27 nil (node 27 nil (node 27 nil (leaf
  27))))))))) nil) (node 42 nil (node 42 (node 42 (node 42 (node 42 (node 42 (node 21 (node 21
  (node 21 (leaf 21) nil) nil) nil) (node 21 nil (node 21 nil (node 21 nil (leaf 21))))) nil) nil)
  nil) nil))) nil) nil))))) nil) (node 518 nil (node 518 (node 128 (node 115 (node 94 (node 94 nil
  (node 94 nil (node 94 (node 42 (node 42 nil (node 42 nil (node 42 nil (node 42 nil (node 42
  (node 21 (node 21 (node 21 (leaf 21) nil) nil) nil) (node 21 nil (node 21 nil (node 21 nil (leaf
  21))))))))) nil) (node 52 nil (node 52 (node 52 (node 52 (node 52 (node 52 (node 26 (node 26
  (node 26 (leaf 26) nil) nil) nil) (node 26 nil (node 26 nil (node 26 nil (leaf 26))))) nil) nil)
  nil) nil))))) nil) (node 21 nil (node 21 (node 21 (node 21 (node 21 (node 21 nil (node 21 nil
  (node 21 (node 21 (node 21 nil (node 21 nil (node 21 (node 5 (leaf 5) nil) (node 16 nil (leaf
  16))))) nil) nil))) nil) nil) nil) nil))) (node 13 nil (node 13 (node 13 (node 13 (node 13 (node
  13 (node 13 nil (node 13 nil (node 13 (node 13 (node 13 (node 13 (node 13 nil (node 13 (leaf 13)
  nil)) nil) nil) nil) nil))) nil) nil) nil) nil) nil))) (node 390 (node 31 (node 14 nil (node 14
  (node 14 (node 14 (node 14 (node 14 nil (node 14 nil (node 14 (node 14 (node 14 (node 14 (node
  14 nil (node 14 (leaf 14) nil)) nil) nil) nil) nil))) nil) nil) nil) nil)) (node 17 (node 17
  (node 17 (node 17 (node 17 (node 17 (node 11 (node 11 (node 1 (node 1 (node 1 (node 1 (node 1
  nil (leaf 1)) nil) nil) nil) nil) (node 10 nil (node 10 nil (node 10 nil (node 10 nil (node 10
  nil (leaf 10))))))) nil) (node 6 nil (node 6 (node 6 (node 6 (node 6 (node 6 (node 6 nil (leaf
  6)) nil) nil) nil) nil) nil))) nil) nil) nil) nil) nil)) (node 359 (node 103 (node 103 (node 83
  (node 83 (node 83 (node 83 (node 83 (node 83 (node 44 (node 39 (node 39 (node 39 (node 39 (leaf
  23) (leaf 16)) nil) nil) nil) (node 5 nil (node 5 nil (node 5 nil (node 5 nil (leaf 5))))))
  (node 39 (node 4 nil (node 4 nil (node 4 nil (node 4 nil (leaf 4))))) (node 35 (node 4 nil (node
  4 nil (node 4 nil (leaf 4)))) (node 31 (node 5 nil (node 5 nil (leaf 5))) (node 26 (node 22
  (leaf 22) nil) (node 4 nil (leaf 4))))))) nil) nil) nil) nil) nil) (node 20 nil (node 20 nil
  (node 20 nil (node 20 nil (node 20 nil (node 20 (node 20 (node 20 nil (node 20 nil (node 20
  (node 20 (leaf 20) nil) nil))) nil) nil))))))) nil) (node 256 (node 6 (node 6 nil (node 6 nil
  (node 6 nil (node 6 nil (node 6 nil (node 6 (node 6 (node 6 (node 6 (node 6 nil (node 6 nil
  (leaf 6))) nil) nil) nil) nil)))))) nil) (node 250 (node 55 (node 34 nil (node 34 nil (node 34
  nil (node 34 nil (node 34 (node 34 (node 34 (node 34 (node 34 (node 20 (leaf 20) nil) (node 14
  nil (leaf 14))) nil) nil) nil) nil))))) (node 21 nil (node 21 (node 21 (node 21 (node 21 nil
  (node 21 nil (node 21 nil (node 21 nil (node 21 (node 5 (leaf 5) nil) (node 16 nil (leaf
  16))))))) nil) nil) nil))) (node 195 (node 37 (node 21 nil (node 21 (node 21 (node 21 nil (node
  21 nil (node 21 nil (node 21 nil (node 21 (node 5 (leaf 5) nil) (node 16 nil (leaf 16)))))))
  nil) nil)) (node 16 (node 16 (node 16 (node 16 nil (node 16 nil (node 16 nil (node 16 nil (node
  16 (node 16 (leaf 16) nil) nil))))) nil) nil) nil)) (node 158 (node 70 (node 70 (node 70 (node
  70 (node 60 (node 50 (node 36 (node 18 (node 18 (leaf 18) nil) nil) (node 18 nil (node 18 nil
  (leaf 18)))) (node 14 (node 14 nil (node 14 nil (leaf 14))) nil)) (node 10 (node 10 (node 10
  (node 8 (leaf 8) nil) (node 2 nil (leaf 2))) nil) nil)) (node 10 (node 9 (node 9 (node 9 (node 9
  (leaf 9) nil) nil) nil) nil) (node 1 (node 1 (node 1 nil (node 1 nil (leaf 1))) nil) nil))) nil)
  nil) nil) (node 88 nil (node 88 nil (node 88 nil (node 88 (node 20 (node 20 nil (node 20 nil
  (node 20 nil (node 20 nil (leaf 20))))) nil) (node 68 (node 2 nil (node 2 nil (node 2 nil (node
  2 nil (leaf 2))))) (node 66 (node 38 (node 38 (node 38 (leaf 38) nil) nil) nil) (node 28 nil
  (node 28 nil (node 28 nil (leaf 28))))))))))))))))))))))) nil) (node 831 nil (node 831 (node 831
  (node 831 (node 831 (node 831 (node 417 (node 417 (node 312 (node 287 (node 213 (node 195 (node
  159 (node 126 (node 67 (node 67 (node 67 (node 67 (node 54 (node 48 (node 20 (node 20 (node 20
  (leaf 20) nil) nil) nil) (node 28 nil (node 28 nil (node 28 nil (leaf 28))))) (node 6 (node 6
  (node 6 (node 6 (leaf 6) nil) nil) nil) nil)) (node 13 (node 5 (node 5 (node 5 (node 5 (leaf 5)
  nil) nil) nil) nil) (node 8 (node 8 (node 8 (node 8 (leaf 8) nil) nil) nil) nil))) nil) nil)
  nil) (node 59 nil (node 59 nil (node 59 nil (node 59 (node 10 (node 3 nil (node 3 nil (node 3
  (node 3 (leaf 3) nil) nil))) (node 7 nil (node 7 nil (node 7 nil (node 7 nil (leaf 7)))))) (node
  49 (node 7 nil (node 7 nil (node 7 nil (node 7 nil (leaf 7))))) (node 42 (node 12 nil (node 12
  (node 12 (leaf 12) nil) nil)) (node 30 (node 15 (node 15 (leaf 15) nil) nil) (node 15 nil (node
  15 nil (leaf 15))))))))))) (node 33 (node 16 nil (node 16 nil (node 16 nil (node 16 (node 16
  (node 16 (node 16 (node 16 nil (node 16 nil (leaf 16))) nil) nil) nil) nil)))) (node 17 (node 17
  nil (node 17 nil (node 17 (node 17 (node 17 (node 17 (node 17 (node 14 (leaf 14) nil) (node 3
  nil (leaf 3))) nil) nil) nil) nil))) nil))) (node 36 (node 12 (node 12 nil (node 12 nil (node 12
  nil (node 12 (node 12 (node 12 (node 12 (node 12 (node 12 (leaf 12) nil) nil) nil) nil) nil)
  nil)))) nil) (node 24 (node 24 (node 24 (node 24 (node 24 nil (node 24 nil (node 24 nil (node 24
  nil (node 24 (node 6 (leaf 6) nil) (node 18 nil (leaf 18))))))) nil) nil) nil) nil))) (node 18
  (node 3 (node 3 (node 3 (node 3 (node 3 (node 3 nil (node 3 nil (node 3 (node 2 nil (node 2 nil
  (node 2 (leaf 2) nil))) (node 1 (node 1 (node 1 nil (leaf 1)) nil) nil)))) nil) nil) nil) nil)
  nil) (node 15 (node 15 (node 15 (node 15 (node 15 (node 15 nil (node 15 nil (node 15 (node 6
  (node 5 (node 5 nil (leaf 5)) nil) (node 1 nil (node 1 (leaf 1) nil))) (node 9 (node 3 nil (node
  3 (leaf 3) nil)) (node 6 (node 6 (leaf 6) nil) nil))))) nil) nil) nil) nil) nil))) (node 74
  (node 8 (node 8 (node 8 (node 8 (node 8 (node 8 (node 8 nil (node 8 nil (node 8 (node 8 (node 8
  nil (node 8 nil (leaf 8))) nil) nil))) nil) nil) nil) nil) nil) nil) (node 66 nil (node 66 nil
  (node 66 nil (node 66 nil (node 66 nil (node 66 nil (node 66 (node 31 (node 28 (node 25 (node 21
  (node 3 (leaf 3) nil) (node 18 nil (leaf 18))) (node 4 (node 4 (leaf 4) nil) nil)) (node 3 (node
  3 (node 3 (leaf 3) nil) nil) nil)) (node 3 (node 3 (node 3 (node 3 (leaf 3) nil) nil) nil) nil))
  (node 35 (node 4 (node 4 (node 4 (node 4 (leaf 4) nil) nil) nil) nil) (node 31 nil (node 31 nil
  (node 31 nil (node 31 (leaf 13) (leaf 18))))))))))))))) (node 25 (node 13 nil (node 13 nil (node
  13 nil (node 13 nil (node 13 nil (node 13 (node 4 (node 4 nil (node 4 nil (node 4 nil (node 4
  nil (node 4 nil (node 4 (leaf 4) nil)))))) nil) (node 9 nil (node 9 (node 8 (node 8 (node 8
  (node 8 (node 8 (leaf 8) nil) nil) nil) nil) nil) (node 1 nil (node 1 nil (node 1 nil (node 1
  nil (node 1 (leaf 1) nil))))))))))))) (node 12 (node 12 nil (node 12 nil (node 12 nil (node 12
  nil (node 12 (node 12 (node 12 nil (node 12 nil (node 12 nil (node 12 nil (node 12 (node 12 nil
  (leaf 12)) nil))))) nil) nil))))) nil))) (node 105 (node 10 (node 10 nil (node 10 nil (node 10
  nil (node 10 nil (node 10 nil (node 10 (node 10 (node 10 nil (node 10 nil (node 10 nil (node 10
  nil (node 10 (node 10 nil (leaf 10)) nil))))) nil) nil)))))) nil) (node 95 (node 17 (node 17 nil
  (node 17 nil (node 17 nil (node 17 nil (node 17 (node 17 (node 17 nil (node 17 nil (node 17
  (node 17 (node 17 (node 13 (leaf 13) nil) (node 4 nil (leaf 4))) nil) nil))) nil) nil))))) nil)
  (node 78 nil (node 78 (node 78 (node 78 (node 44 (node 44 nil (node 44 nil (node 44 nil (node 44
  nil (node 44 (node 22 (node 22 (node 22 (leaf 22) nil) nil) nil) (node 22 nil (node 22 nil (node
  22 nil (leaf 22))))))))) nil) (node 34 nil (node 34 (node 34 (node 34 (node 34 (node 34 (node 17
  (node 17 (node 17 (leaf 17) nil) nil) nil) (node 17 nil (node 17 nil (node 17 nil (leaf 17)))))
  nil) nil) nil) nil))) nil) nil))))) nil) (node 414 nil (node 414 (node 102 (node 91 (node 76
  (node 76 nil (node 76 nil (node 76 (node 34 (node 34 nil (node 34 nil (node 34 nil (node 34 nil
  (node 34 (node 17 (node 17 (node 17 (leaf 17) nil) nil) nil) (node 17 nil (node 17 nil (node 17
  nil (leaf 17))))))))) nil) (node 42 nil (node 42 (node 42 (node 42 (node 42 (node 42 (node 21
  (node 21 (node 21 (leaf 21) nil) nil) nil) (node 21 nil (node 21 nil (node 21 nil (leaf 21)))))
  nil) nil) nil) nil))))) nil) (node 15 nil (node 15 (node 15 (node 15 (node 15 (node 15 nil (node
  15 nil (node 15 (node 15 (node 15 nil (node 15 nil (node 15 nil (node 15 nil (leaf 15))))) nil)
  nil))) nil) nil) nil) nil))) (node 11 nil (node 11 (node 11 (node 11 (node 11 (node 11 (node 11
  nil (node 11 nil (node 11 (node 11 (node 11 nil (node 11 (node 11 (node 11 (leaf 11) nil) nil)
  nil)) nil) nil))) nil) nil) nil) nil) nil))) (node 312 (node 29 (node 10 nil (node 10 (node 10
  (node 10 (node 10 (node 10 nil (node 10 nil (node 10 (node 10 (node 10 nil (node 10 (node 10
  (node 10 (leaf 10) nil) nil) nil)) nil) nil))) nil) nil) nil) nil)) (node 19 (node 19 (node 19
  (node 19 (node 19 (node 19 (node 15 (node 8 nil (node 8 nil (node 8 nil (node 8 (node 6 (node 6
  (leaf 6) nil) nil) (node 2 nil (node 2 nil (leaf 2))))))) (node 7 (node 7 (node 7 (node 7 nil
  (node 7 (node 7 nil (leaf 7)) nil)) nil) nil) nil)) (node 4 (node 4 (node 4 (node 4 (node 4 nil
  (node 4 (node 4 nil (leaf 4)) nil)) nil) nil) nil) nil)) nil) nil) nil) nil) nil)) (node 283
  (node 79 (node 79 (node 64 (node 64 (node 64 (node 64 (node 64 (node 64 (node 36 (node 36 (node
  36 (node 31 (node 17 (leaf 17) nil) (node 14 nil (leaf 14))) (node 5 (node 5 (leaf 5) nil) nil))
  nil) nil) (node 28 nil (node 28 nil (node 28 nil (node 28 nil (node 28 (leaf 12) (leaf 16)))))))
  nil) nil) nil) nil) nil) (node 15 nil (node 15 nil (node 15 nil (node 15 nil (node 15 nil (node
  15 (node 15 (node 15 nil (node 15 nil (node 15 (node 15 (leaf 15) nil) nil))) nil) nil)))))))
  nil) (node 204 (node 4 (node 4 nil (node 4 nil (node 4 nil (node 4 nil (node 4 nil (node 4 (node
  4 (node 4 (node 4 (node 4 nil (node 4 nil (leaf 4))) nil) nil) nil) nil)))))) nil) (node 200
  (node 45 (node 28 nil (node 28 nil (node 28 nil (node 28 nil (node 28 (node 28 (node 28 (node 28
  (node 28 (node 16 (leaf 16) nil) (node 12 nil (leaf 12))) nil) nil) nil) nil))))) (node 17 nil
  (node 17 (node 17 (node 17 (node 17 nil (node 17 nil (node 17 nil (node 17 nil (node 17 (node 4
  (leaf 4) nil) (node 13 nil (leaf 13))))))) nil) nil) nil))) (node 155 (node 30 (node 17 nil
  (node 17 (node 17 (node 17 nil (node 17 nil (node 17 nil (node 17 nil (node 17 (node 4 (leaf 4)
  nil) (node 13 nil (leaf 13))))))) nil) nil)) (node 13 (node 13 (node 13 (node 13 nil (node 13
  nil (node 13 nil (node 13 nil (node 13 (node 13 (leaf 13) nil) nil))))) nil) nil) nil)) (node
  125 (node 56 (node 56 (node 56 (node 56 (node 48 (node 39 (node 28 (node 14 (node 14 (leaf 14)
  nil) nil) (node 14 nil (node 14 nil (leaf 14)))) (node 11 (node 11 nil (node 11 nil (leaf 11)))
  nil)) (node 9 (node 9 (node 9 (node 7 (leaf 7) nil) (node 2 nil (leaf 2))) nil) nil)) (node 8
  (node 7 (node 7 (node 7 (node 7 (leaf 7) nil) nil) nil) nil) (node 1 (node 1 (node 1 nil (node 1
  nil (leaf 1))) nil) nil))) nil) nil) nil) (node 69 nil (node 69 nil (node 69 nil (node 69 (node
  16 (node 16 nil (node 16 nil (node 16 nil (node 16 nil (leaf 16))))) nil) (node 53 (node 1 nil
  (node 1 nil (node 1 nil (node 1 nil (leaf 1))))) (node 52 (node 30 (node 30 (node 30 (leaf 30)
  nil) nil) nil) (node 22 nil (node 22 nil (node 22 nil (leaf 22))))))))))))))))))) nil) nil) nil)
  nil))) nil) nil))))) nil

/-- The strategy of `wordsT4`: 32 steps of length `C/8`, and then fresh coin-half-tours. -/
def familyT4 : Family :=
  .ofHalf 4 wordsT4 31 four_pos (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The integer sum of the meeting times over all pairs of words and all offsets. -/
theorem familyT4_total : familyT4.total = 18568836448 := by decide +kernel

theorem familyT4_wt : familyT4.words.wt = 20024 := by decide +kernel

theorem familyT4_value : familyT4.value = 580276139 / 801921152 := by
  have h3 : familyT4.m = 4 := rfl
  rw [Family.value, familyT4_total, familyT4_wt, h3]
  norm_num

/-- **The exact expected meeting time of our strategy**, `0.7236074738... C`. -/
theorem familyT4_expectedTime {C : ℝ} (hC : 0 < C) :
    expectedTime C (familyT4.algo C) =
      ENNReal.ofReal (580276139 / 801921152 * C) := by
  rw [familyT4.expectedTime_eq hC, familyT4_value, mul_comm]

/-- **The upper bound of [Du2026Circle] Theorem 4.6** (p. 14; Theorem 1.1, p. 2), over the model: some
common strategy has the expected meeting time at most `U C` on every circle.  The decimal is the source's
`U`, cut after 31 places, so this proposition is not weaker than the source's bound. -/
def du2026_theorem46_bound : Prop :=
  RClaim model_circle .finite .finite .finite (.atMost 0.7236345173410845019147627177185)

/-- The bound of Theorem 4.6, proved with our strategy `familyT4`. -/
theorem du2026_theorem46_bound_proved : du2026_theorem46_bound :=
  claim_of_family familyT4 (by rw [familyT4_value]; norm_num)

/-- **The survey's bound for [Du2026Circle]**: a common strategy meets in expected time at most
`0.723635 C` on every circle of circumference `C`. -/
theorem du2026_circle_time_bound :
    RClaim model_circle .finite .finite .finite (.atMost 0.723635) :=
  claim_of_family familyT4 (by rw [familyT4_value]; norm_num)

/-- The same bound for the symmetric rendezvous value: `R_sym(C) ≤ U C` (Theorem 1.1, p. 2). -/
theorem optimalTime_le_du {C : ℝ} (hC : 0 < C) :
    optimalTime C ≤ ENNReal.ofReal (0.7236345173410845019147627177185 * C) :=
  optimalTime_le_of_family familyT4 (by rw [familyT4_value]; norm_num) hC

/-! ### The survey's row -/

/-- **The survey's row [Du2026Circle]**, with its bound `0.723635 C` since 26 Dec 2026. -/
theorem du2026_circle_row :
    Claims.symmetric_rendezvous_search.obligation_Du2026Circle_circle_0
      model_circle model_circle_assumptions :=
  du2026_circle_time_bound

/-! ### A failing algorithm -/

/-- The movement that stays at the start. -/
def stay : Movement := ⟨fun _ => 0, rfl, fun t u => by simp⟩

/-- Both robots stay where they are. -/
noncomputable def stayStrategy : Strategy where
  law := Measure.dirac stay
  prob := inferInstance
  symm := by
    rw [Measure.map_dirac' measurable_reflect]
    congr 1
    refine Subtype.ext (funext fun t => ?_)
    change -(0 : ℝ) = 0
    simp

theorem stayStrategy_expectedTime {C : ℝ} (hC : 0 < C) : expectedTime C stayStrategy = ∞ := by
  have := uniformStart_prob hC
  let F : ℝ → ℝ≥0∞ := fun z => meetTime C z 0 stay stay
  have hF : Measurable F := by
    have hg : Measurable fun z : ℝ => ((z, (0 : ℝ)), (stay, stay)) :=
      (measurable_id.prodMk measurable_const).prodMk measurable_const
    have h := (measurable_meetTime hC).comp hg
    simpa only [Function.comp_def] using h
  have e1 : ∀ x y : ℝ, meetTime C x y stay stay = F (x - y) := by
    intro x y
    have e : x + (0 : ℝ) - (y + 0) = x - y + 0 - (0 + 0) := by ring
    change (⨅ t : ℝ≥0, ⨅ _ : ∃ k : ℤ, x + (0 : ℝ) - (y + 0) = k * C, (t : ℝ≥0∞)) =
      ⨅ t : ℝ≥0, ⨅ _ : ∃ k : ℤ, x - y + (0 : ℝ) - (0 + 0) = k * C, (t : ℝ≥0∞)
    rw [e]
  have hp : Function.Periodic F C := by
    intro z
    have e : (∃ k : ℤ, z + C + (0 : ℝ) - (0 + 0) = k * C) ↔
        ∃ k : ℤ, z + (0 : ℝ) - (0 + 0) = k * C := by
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k - 1, by push_cast; linarith⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by push_cast; linarith⟩
    change (⨅ t : ℝ≥0, ⨅ _ : ∃ k : ℤ, z + C + (0 : ℝ) - (0 + 0) = k * C, (t : ℝ≥0∞)) =
      ⨅ t : ℝ≥0, ⨅ _ : ∃ k : ℤ, z + (0 : ℝ) - (0 + 0) = k * C, (t : ℝ≥0∞)
    simp only [e]
  have htop : ∀ z ∈ Set.Ioo 0 C, F z = ∞ := by
    intro z hz
    change (⨅ t : ℝ≥0, ⨅ _ : ∃ k : ℤ, z + (0 : ℝ) - (0 + 0) = k * C, (t : ℝ≥0∞)) = ∞
    simp only [iInf_eq_top]
    rintro t ⟨k, hk⟩
    exact absurd (by linarith) (not_multiple hz.1 hz.2 k)
  rw [expectedTime, lintegral_prod _ (measurable_meetTime hC).aemeasurable]
  have e2 : ∀ q : ℝ × ℝ, ∫⁻ p : Movement × Movement, meetTime C q.1 q.2 p.1 p.2
      ∂(stayStrategy.law.prod stayStrategy.law) = F (q.1 - q.2) := by
    intro q
    change ∫⁻ p, _ ∂((Measure.dirac stay).prod (Measure.dirac stay)) = _
    rw [Measure.dirac_prod_dirac, lintegral_dirac' _ (measurable_meetTime_from hC q.1 q.2)]
    exact e1 _ _
  simp_rw [e2]
  rw [lintegral_offset hC hF hp, setLIntegral_congr_fun measurableSet_Ioo htop,
    setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.top_mul (by simpa using hC),
    ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]

/-- The model separates algorithms: one solves every instance, another solves none. -/
theorem model_circle_distinguishes :
    (∃ w, model_circle.admits cohato.algo w) ∧ (∀ w, model_circle.Solves cohato.algo w) ∧
      ∀ w, ¬ model_circle.Solves (fun _ => stayStrategy) w := by
  refine ⟨⟨⟨1, one_pos⟩, trivial⟩, cohato.solves, fun w h => ?_⟩
  have h' : expectedTime w.length stayStrategy < ∞ := h
  rw [stayStrategy_expectedTime w.pos] at h'
  exact lt_irrefl _ h'

end MobilityMatters.Survey.SymmetricRendezvousSearch.Circle
