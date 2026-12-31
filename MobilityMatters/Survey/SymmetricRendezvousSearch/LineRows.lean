module

public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Survey.SymmetricRendezvousSearch.LineModel

@[expose] public section

/-!
# Symmetric rendezvous on the line at a known distance: finite strategies and rows (hub task #7288)

The model is `model_line` (`LineModel.lean`).  All times below are expected meeting times in units of
half the initial distance `L/2`, which is the unit of the survey.

| Source | Lean | Status |
|---|---|---|
| Alpern's strategy of value 5 (1995; [Georgiou2026New] Table 1, p. 5): one step forward, two back | `oneForwardTwoBack_expectedTime` (`E[T] = 5` at `L = 2`), `oneForwardTwoBack_claim` | PROVED |
| [Han2008Improved], time `4.2574 L/2` (as reported in [Georgiou2026New], pp. 4-5, 7) | `han2008_time_bound`; at every distance `optimalTime_le_han` | PROVED, with another family than Han's (see below) |
| [Han2008Improved], the survey's row, with `4.2574 L/2` | `han2008_line_row` | PROVED |
| [Alpern2026Line] v4 Theorem 1.1, p. 2, and Proposition 4.1, p. 6: `4.250668911110043857 L/2` | `alpern2026_theorem11_upper_statement` | STATED ONLY |
| [Alpern2026Line], the row as generated | `alpern2026_line_row` | PROVED ONLY IN THE WEAKENED FORM: the time is finite |
| [Georgiou2026New] Theorem 2.2, p. 7 (Theorem 3.1, p. 10): `4.25066844159893079283 L/2` | `georgiou2026New_theorem22_upper_statement` | STATED ONLY |
| [Georgiou2026New], the row as generated | `georgiou2026New_line_row` | PROVED ONLY IN THE WEAKENED FORM: the time is finite |
| the lower bounds `4.1520`, `4.25054104`, `4.250666578` and the conjecture `17/4` | none | NOT STATED |
| an admitted instance, a solver, a failing algorithm | `model_line_distinguishes` | PROVED |

**The strategy for the constant of [Han2008Improved].**  That paper was not available, and its family
(128 pairs of movements of length 15, [Georgiou2026New] p. 17) is not used.  `familyD14` has the words
of the hitting family of [Georgiou2026New], Table 2, p. 16, row `d = 14` (137 pairs of movements,
14 to 20 steps; the source's data file is `upper-bound/systematic-001/data/14.xz` in the repository
named on p. 17).  The weights are ours: the source's final weights rounded to a total of 9998.  The
exact value is `423586006 / 99518631 = 4.25634880…`; the source's weights give `4.25634792`.

**Why the two best bounds are only stated.**  Their strategies are not printed in the papers.
[Alpern2026Line] (p. 6) needs a table of 2 265 925 states with 7 922 727 live pairs of states;
[Georgiou2026New] (p. 19) needs 1 623 843 (or 760 002) initial movements and a large table of rules.
`restart_expectedTime` covers every finite family of this kind, but a check of that size is out of
reach of the kernel.  The check for `familyD14` visits 5 144 pairs of live prefixes.
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.Line

open MeasureTheory MobilityMatters.Formalization
open scoped ENNReal NNReal

/-! ### From distance 2 to every distance -/

/-- The algorithm that uses the strategy `S`, made for distance 2, at every known distance. -/
noncomputable def algoOf (S : Strategy) : ℝ → Strategy := fun L => S.scale (L / 2).toNNReal

theorem algoOf_expectedTime (S : Strategy) {L : ℝ} (hL : 0 < L) :
    expectedTime L (algoOf S L) = ENNReal.ofReal (L / 2) * expectedTime 2 S := by
  have h2 : 0 < L / 2 := by linarith
  have h := expectedTime_scale (c := (L / 2).toNNReal) (Real.toNNReal_pos.mpr h2).ne' two_pos S
  rw [Real.coe_toNNReal _ h2.le, div_mul_cancel₀ L two_ne_zero] at h
  exact h

theorem algoOf_solves {S : Strategy} {r : ℝ} (h : expectedTime 2 S = ENNReal.ofReal r)
    (w : LineWorld) : model_line.Solves (algoOf S) w := by
  change expectedTime w.dist (algoOf S w.dist) < ∞
  rw [algoOf_expectedTime S w.pos, h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The measure `cost` of the model is the time at distance 2. -/
theorem algoOf_cost {S : Strategy} {r : ℝ} (hr : 0 ≤ r) (h : expectedTime 2 S = ENNReal.ofReal r)
    (w : LineWorld) : model_line.cost (algoOf S) w = r := by
  have h2 : 0 < w.dist / 2 := by linarith [w.pos]
  change (expectedTime w.dist (algoOf S w.dist)).toReal / (w.dist / 2) = r
  rw [algoOf_expectedTime S w.pos, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal h2.le,
    ENNReal.toReal_ofReal hr, mul_div_cancel_left₀ _ h2.ne']

/-- A strategy of value at most `r` proves the survey's claim with the time bound `r L/2`. -/
theorem claim_of_strategy {S : Strategy} {q r : ℝ} (hq : 0 ≤ q)
    (h : expectedTime 2 S = ENNReal.ofReal q) (hqr : q ≤ r) :
    RClaim model_line .finite .finite .finite (.atMost r) :=
  ⟨algoOf S, trivial, trivial, trivial, fun w => (algoOf_cost hq h w).trans_le hqr,
    ⟨⟨1, one_pos⟩, trivial⟩, fun w _ => algoOf_solves h w⟩

/-! ### One step forward, two steps back -/

/-- The word `+--` (without its first letter); the family is `+--` and `-++`. -/
def oneForwardTwoBack : Trie := .node 1 .nil (.node 1 .nil (.leaf 1))

/-- Alpern's strategy: walk one step in a random direction and two steps back, and repeat. -/
noncomputable def oneForwardTwoBackStrategy : Strategy :=
  restart oneForwardTwoBack (by decide +kernel) (by decide +kernel)

/-- **Its expected meeting time at distance 2 is exactly 5.** -/
theorem oneForwardTwoBack_expectedTime : expectedTime 2 oneForwardTwoBackStrategy = 5 := by
  have hw : (full oneForwardTwoBack).wt = 2 := rfl
  have hc : (full oneForwardTwoBack).cost (full oneForwardTwoBack) 1 = 10 := by decide +kernel
  have hf : (full oneForwardTwoBack).fail (full oneForwardTwoBack) 1 = 2 := by decide +kernel
  unfold oneForwardTwoBackStrategy
  rw [restart_expectedTime _ _ _ (by decide +kernel) (by rw [hw, hf]; norm_num), hw, hc, hf]
  norm_num

/-- The bound `5 L/2` over the model. -/
theorem oneForwardTwoBack_claim : RClaim model_line .finite .finite .finite (.atMost 5) :=
  claim_of_strategy (q := 5) (by norm_num) (by rw [oneForwardTwoBack_expectedTime]; norm_num) le_rfl

/-! ### The constant of [Han2008Improved] -/

open Trie in
/-- The words of [Georgiou2026New], Table 2, row `d = 14`, that begin with `+1`, without this first
letter; the weights are rounded (see the module docstring). -/
def familyD14 : Trie :=
  node 9998 (node 2314 nil (node 2314 nil (node 2314 nil (node 2314 nil (node 2314 (node 710 nil
  (node 710 nil (node 710 (node 160 nil (node 160 nil (node 160 nil (node 160 (node 75 nil (node
  75 nil (leaf 75))) (node 85 (node 85 (leaf 85) nil) nil))))) (node 550 (node 319 (node 127 nil
  (node 127 nil (node 127 nil (leaf 127)))) (node 192 (node 87 nil (node 87 (node 87 nil (leaf
  87)) nil)) (node 105 (node 105 (node 105 (leaf 105) nil) nil) nil))) (node 231 (node 231 (node
  231 (node 130 nil (node 130 nil (leaf 130))) (node 101 (node 101 (leaf 101) nil) nil)) nil)
  nil))))) (node 1604 (node 1019 (node 447 nil (node 447 nil (node 447 (node 126 nil (node 126 nil
  (node 126 nil (node 126 nil (leaf 126))))) (node 321 (node 194 (node 112 nil (node 112 nil (node
  112 nil (leaf 112)))) (node 82 (node 82 (node 82 nil (node 82 nil (leaf 82))) nil) nil)) (node
  127 (node 75 (node 75 (node 75 (node 75 nil (node 75 nil (leaf 75))) nil) nil) nil) (node 52
  (node 52 (node 52 (node 52 (node 52 (leaf 52) nil) nil) nil) nil) nil)))))) (node 572 (node 383
  (node 166 nil (node 166 nil (node 166 (node 73 nil (node 73 nil (leaf 73))) (node 93 (node 93
  (leaf 93) nil) nil)))) (node 217 (node 171 (node 94 nil (node 94 nil (leaf 94))) (node 77 (node
  77 (node 77 nil (leaf 77)) nil) nil)) (node 46 (node 46 (node 46 (node 46 (leaf 46) nil) nil)
  nil) nil))) (node 189 (node 189 (node 189 (node 189 (node 99 nil (node 99 nil (leaf 99))) (node
  90 (node 90 (leaf 90) nil) nil)) nil) nil) nil))) (node 585 (node 585 (node 585 (node 468 (node
  188 nil (node 188 nil (node 188 nil (leaf 188)))) (node 280 (node 197 (node 114 nil (node 114
  nil (leaf 114))) (node 83 (node 83 (node 83 nil (leaf 83)) nil) nil)) (node 83 (node 83 (node 83
  (node 83 (leaf 83) nil) nil) nil) nil))) (node 117 (node 117 (node 117 (node 117 (leaf 117) nil)
  nil) nil) nil)) nil) nil))))))) (node 7684 (node 1882 nil (node 1882 nil (node 1882 (node 614
  nil (node 614 nil (node 614 (node 168 nil (node 168 nil (node 168 (node 42 nil (node 42 nil
  (node 42 nil (node 42 nil (leaf 42))))) (node 126 (node 73 (node 41 nil (node 41 nil (node 41
  nil (leaf 41)))) (node 32 (node 32 (node 32 nil (node 32 nil (leaf 32))) nil) nil)) (node 53
  (node 31 (node 31 (node 31 (node 31 nil (node 31 nil (leaf 31))) nil) nil) nil) (node 22 (node
  22 (node 22 (node 22 (node 22 (leaf 22) nil) nil) nil) nil) nil)))))) (node 446 (node 302 (node
  140 nil (node 140 nil (node 140 (node 65 nil (node 65 nil (leaf 65))) (node 75 (node 75 (leaf
  75) nil) nil)))) (node 162 (node 115 (node 66 nil (node 66 nil (leaf 66))) (node 49 (node 49
  (node 49 nil (leaf 49)) nil) nil)) (node 47 (node 47 (node 47 (node 47 (leaf 47) nil) nil) nil)
  nil))) (node 144 (node 144 (node 144 (node 144 (node 75 nil (node 75 nil (leaf 75))) (node 69
  (node 69 (leaf 69) nil) nil)) nil) nil) nil))))) (node 1268 (node 1079 (node 642 (node 95 nil
  (node 95 nil (node 95 nil (node 95 nil (node 95 (node 43 nil (node 43 nil (node 43 nil (leaf
  43)))) (node 52 nil (node 52 (node 52 (leaf 52) nil) nil))))))) (node 547 (node 154 nil (node
  154 nil (node 154 (node 53 nil (node 53 nil (node 53 nil (leaf 53)))) (node 101 (node 57 (node
  57 nil (node 57 nil (leaf 57))) nil) (node 44 (node 44 (node 44 (leaf 44) nil) nil) nil)))))
  (node 393 (node 264 (node 125 nil (node 125 nil (node 125 nil (leaf 125)))) (node 139 (node 139
  (node 72 nil (node 72 nil (leaf 72))) (node 67 (node 67 (leaf 67) nil) nil)) nil)) (node 129
  (node 129 (node 129 (node 129 (leaf 129) nil) nil) nil) nil)))) (node 437 (node 437 (node 329
  (node 120 nil (node 120 nil (node 120 (node 54 nil (node 54 nil (node 54 nil (leaf 54)))) (node
  66 nil (node 66 (node 66 (leaf 66) nil) nil))))) (node 209 (node 151 (node 65 nil (node 65 nil
  (node 65 nil (leaf 65)))) (node 86 (node 46 (node 46 nil (node 46 nil (leaf 46))) nil) (node 40
  (node 40 (node 40 (leaf 40) nil) nil) nil))) (node 58 (node 58 (node 58 (node 58 (leaf 58) nil)
  nil) nil) nil))) (node 108 (node 108 (node 108 (node 108 (node 57 nil (node 57 nil (leaf 57)))
  (node 51 (node 51 (leaf 51) nil) nil)) nil) nil) nil)) nil)) (node 189 (node 189 (node 189 (node
  189 (node 189 (node 127 (node 63 (node 27 nil (node 27 nil (node 27 nil (node 27 nil (node 27
  nil (leaf 27)))))) (node 36 nil (node 36 nil (node 36 nil (node 36 (node 36 (leaf 36) nil)
  nil))))) (node 64 (node 30 (node 30 (node 30 nil (node 30 nil (node 30 nil (leaf 30)))) nil)
  nil) (node 34 nil (node 34 (node 34 (node 34 (node 34 (leaf 34) nil) nil) nil) nil)))) (node 62
  (node 62 (node 36 (node 36 (node 36 (node 36 nil (node 36 nil (leaf 36))) nil) nil) nil) (node
  26 (node 26 (node 26 (node 26 (node 26 (leaf 26) nil) nil) nil) nil) nil)) nil)) nil) nil) nil)
  nil))))) (node 5802 (node 3313 (node 1410 nil (node 1410 nil (node 1410 (node 348 nil (node 348
  nil (node 348 (node 59 nil (node 59 nil (node 59 nil (node 59 nil (node 59 nil (leaf 59))))))
  (node 289 (node 165 (node 65 nil (node 65 nil (node 65 nil (node 65 nil (leaf 65))))) (node 100
  (node 55 (node 55 nil (node 55 nil (node 55 nil (leaf 55)))) nil) (node 45 (node 45 (node 45
  (node 45 nil (node 45 nil (leaf 45))) nil) nil) nil))) (node 124 (node 68 (node 68 (node 68
  (node 68 nil (node 68 nil (node 68 nil (leaf 68)))) nil) nil) nil) (node 56 (node 38 (node 38
  (node 38 (node 38 (node 38 nil (node 38 nil (leaf 38))) nil) nil) nil) nil) (node 18 (node 18
  (node 18 (node 18 (node 18 (node 18 (leaf 18) nil) nil) nil) nil) nil) nil))))))) (node 1062
  (node 665 (node 245 nil (node 245 nil (node 245 nil (node 245 (node 119 nil (node 119 nil (leaf
  119))) (node 126 (node 126 (leaf 126) nil) nil))))) (node 420 (node 244 (node 91 nil (node 91
  nil (node 91 nil (leaf 91)))) (node 153 (node 77 nil (node 77 (node 77 nil (leaf 77)) nil))
  (node 76 (node 76 (node 76 (leaf 76) nil) nil) nil))) (node 176 (node 176 (node 176 (node 103
  nil (node 103 nil (leaf 103))) (node 73 (node 73 (leaf 73) nil) nil)) nil) nil))) (node 397
  (node 397 (node 397 (node 308 (node 161 (node 71 nil (node 71 nil (node 71 nil (node 71 nil
  (leaf 71))))) (node 90 nil (node 90 nil (node 90 (node 90 (leaf 90) nil) nil)))) (node 147 (node
  73 (node 73 (node 73 nil (node 73 nil (leaf 73))) nil) nil) (node 74 (node 74 (node 74 (node 74
  (leaf 74) nil) nil) nil) nil))) (node 89 (node 89 (node 89 (node 89 (node 89 (leaf 89) nil) nil)
  nil) nil) nil)) nil) nil))))) (node 1903 (node 1388 (node 539 nil (node 539 nil (node 539 (node
  126 nil (node 126 nil (node 126 nil (node 126 (node 60 nil (node 60 nil (leaf 60))) (node 66
  (node 66 (leaf 66) nil) nil))))) (node 413 (node 273 (node 110 nil (node 110 nil (node 110 nil
  (leaf 110)))) (node 163 (node 106 (node 64 nil (node 64 nil (leaf 64))) (node 42 (node 42 (node
  42 nil (leaf 42)) nil) nil)) (node 57 (node 57 (node 57 (node 57 (leaf 57) nil) nil) nil) nil)))
  (node 140 (node 140 (node 140 (node 83 (node 83 nil (node 83 nil (leaf 83))) nil) (node 57 (node
  57 (node 57 (leaf 57) nil) nil) nil)) nil) nil))))) (node 849 (node 652 (node 259 nil (node 259
  nil (node 259 (node 92 nil (node 92 (node 37 nil (node 37 nil (node 37 nil (node 37 nil (leaf
  37))))) (node 55 nil (node 55 nil (node 55 (node 55 (leaf 55) nil) nil))))) (node 167 (node 104
  (node 61 (node 61 nil (node 61 nil (node 61 nil (leaf 61)))) nil) (node 43 (node 43 (node 43
  (node 43 nil (node 43 nil (leaf 43))) nil) nil) nil)) (node 63 (node 38 (node 38 (node 38 (node
  38 (node 38 nil (node 38 nil (leaf 38))) nil) nil) nil) nil) (node 25 (node 25 (node 25 (node 25
  (node 25 (node 25 (leaf 25) nil) nil) nil) nil) nil) nil)))))) (node 393 (node 334 (node 169 nil
  (node 169 nil (node 169 (node 82 nil (node 82 nil (leaf 82))) (node 87 (node 87 (leaf 87) nil)
  nil)))) (node 165 (node 165 (node 112 (node 51 nil (node 51 nil (node 51 nil (leaf 51)))) (node
  61 nil (node 61 (node 61 (leaf 61) nil) nil))) (node 53 (node 53 (node 53 (leaf 53) nil) nil)
  nil)) nil)) (node 59 (node 59 (node 59 (node 59 (node 59 (leaf 59) nil) nil) nil) nil) nil)))
  (node 197 (node 197 (node 197 (node 197 (node 135 (node 67 (node 29 nil (node 29 nil (node 29
  nil (node 29 nil (node 29 nil (leaf 29)))))) (node 38 nil (node 38 nil (node 38 nil (node 38
  (node 38 (leaf 38) nil) nil))))) (node 68 (node 32 (node 32 (node 32 nil (node 32 nil (node 32
  nil (leaf 32)))) nil) nil) (node 36 nil (node 36 (node 36 (node 36 (node 36 (leaf 36) nil) nil)
  nil) nil)))) (node 62 (node 62 (node 36 (node 36 (node 36 (node 36 nil (node 36 nil (leaf 36)))
  nil) nil) nil) (node 26 (node 26 (node 26 (node 26 (node 26 (leaf 26) nil) nil) nil) nil) nil))
  nil)) nil) nil) nil))) (node 515 (node 515 (node 515 (node 515 (node 312 (node 83 nil (node 83
  nil (node 83 nil (node 83 nil (node 83 nil (leaf 83)))))) (node 229 (node 63 nil (node 63 nil
  (node 63 (node 63 nil (node 63 nil (leaf 63))) nil))) (node 166 (node 80 (node 80 nil (node 80
  nil (node 80 nil (leaf 80)))) nil) (node 86 (node 52 (node 52 (node 52 nil (node 52 nil (leaf
  52))) nil) nil) (node 34 (node 34 (node 34 (node 34 (leaf 34) nil) nil) nil) nil))))) (node 203
  (node 203 (node 203 (node 127 (node 60 nil (node 60 nil (node 60 nil (leaf 60)))) (node 67 nil
  (node 67 (node 67 (leaf 67) nil) nil))) (node 76 (node 76 (node 76 (leaf 76) nil) nil) nil))
  nil) nil)) nil) nil) nil))) (node 2489 (node 2391 (node 2391 (node 1881 (node 837 (node 118 nil
  (node 118 nil (node 118 nil (node 118 nil (node 118 nil (node 118 nil (leaf 118))))))) (node 719
  (node 57 nil (node 57 nil (node 57 nil (node 57 nil (node 57 (node 57 nil (leaf 57)) nil)))))
  (node 662 (node 220 nil (node 220 nil (node 220 (node 111 nil (node 111 nil (leaf 111))) (node
  109 (node 109 (leaf 109) nil) nil)))) (node 442 (node 324 (node 229 (node 102 nil (node 102 nil
  (node 102 nil (leaf 102)))) (node 127 nil (node 127 (node 127 (leaf 127) nil) nil))) (node 95
  (node 95 (node 95 (node 95 nil (leaf 95)) nil) nil) nil)) (node 118 (node 118 (node 118 (node
  118 (node 118 (leaf 118) nil) nil) nil) nil) nil))))) (node 1044 (node 691 (node 306 nil (node
  306 nil (node 306 (node 152 nil (node 152 nil (leaf 152))) (node 154 (node 154 (leaf 154) nil)
  nil)))) (node 385 (node 308 (node 187 nil (node 187 nil (leaf 187))) (node 121 (node 121 (node
  121 nil (leaf 121)) nil) nil)) (node 77 (node 77 (node 77 (node 77 (leaf 77) nil) nil) nil)
  nil))) (node 353 (node 353 (node 353 (node 353 (node 218 (node 103 nil (node 103 nil (node 103
  nil (leaf 103)))) (node 115 nil (node 115 (node 115 (leaf 115) nil) nil))) (node 135 (node 135
  (node 135 (leaf 135) nil) nil) nil)) nil) nil) nil))) (node 510 (node 510 (node 510 (node 510
  (node 320 (node 102 nil (node 102 nil (node 102 nil (node 102 nil (leaf 102))))) (node 218 (node
  74 nil (node 74 (node 74 nil (node 74 nil (leaf 74))) nil)) (node 144 (node 79 (node 79 (node 79
  nil (node 79 nil (leaf 79))) nil) nil) (node 65 (node 65 (node 65 (node 65 (leaf 65) nil) nil)
  nil) nil)))) (node 190 (node 190 (node 190 (node 107 nil (node 107 nil (leaf 107))) (node 83
  (node 83 (leaf 83) nil) nil)) nil) nil)) nil) nil) nil)) nil) (node 98 (node 98 (node 98 (node
  98 (node 98 (node 98 (node 98 (node 98 (node 63 (node 30 nil (node 30 nil (node 30 nil (leaf
  30)))) (node 33 nil (node 33 (node 33 (leaf 33) nil) nil))) (node 35 (node 35 (node 35 (leaf 35)
  nil) nil) nil)) nil) nil) nil) nil) nil) nil) nil))))

/-- The restart strategy of `familyD14`. -/
noncomputable def d14Strategy : Strategy :=
  restart familyD14 (by decide +kernel) (by decide +kernel)

/-- **The exact expected meeting time at distance 2**: `423586006 / 99518631 = 4.25634880…`. -/
theorem d14_expectedTime :
    expectedTime 2 d14Strategy = ENNReal.ofReal (423586006 / 99518631) := by
  have hw : (full familyD14).wt = 19996 := by decide +kernel
  have hc : (full familyD14).cost (full familyD14) 1 = 1694344024 := by decide +kernel
  have hf : (full familyD14).fail (full familyD14) 1 = 1765492 := by decide +kernel
  unfold d14Strategy
  rw [restart_expectedTime _ _ _ (by decide +kernel) (by rw [hw, hf]; norm_num), hw, hc, hf]
  congr 1
  norm_num

/-- The bound `4.25635 L/2` over the model. -/
theorem d14_claim : RClaim model_line .finite .finite .finite (.atMost 4.25635) :=
  claim_of_strategy (by norm_num) d14_expectedTime (by norm_num)

/-- **The upper bound of [Han2008Improved] over the model**: a common strategy meets in expected time
at most `4.2574 L/2` at every known distance `L`. -/
theorem han2008_time_bound : RClaim model_line .finite .finite .finite (.atMost 4.2574) :=
  claim_of_strategy (by norm_num) d14_expectedTime (by norm_num)

/-- The same bound for the symmetric rendezvous value at distance `L`. -/
theorem optimalTime_le_han {L : ℝ} (hL : 0 < L) :
    optimalTime L ≤ ENNReal.ofReal (4.2574 * (L / 2)) := by
  refine (iInf_le _ (algoOf d14Strategy L)).trans ?_
  rw [algoOf_expectedTime _ hL, d14_expectedTime, ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith)

/-! ### The two best upper bounds, stated only -/

/-- [Alpern2026Line] v4, Theorem 1.1 (p. 2), the upper bound.  NOT PROVED here. -/
def alpern2026_theorem11_upper_statement : Prop :=
  RClaim model_line .finite .finite .finite (.atMost 4.250668911110043857)

/-- [Georgiou2026New], Theorem 2.2 (p. 7), the upper bound; the source has a strict inequality for the
value, and its strategy has exactly this bound (p. 17).  NOT PROVED here. -/
def georgiou2026New_theorem22_upper_statement : Prop :=
  RClaim model_line .finite .finite .finite (.atMost 4.25066844159893079283)

/-! ### The survey's rows as generated (the bound of the last two is `finite`) -/

/-- **The survey's row [Han2008Improved]**, with its bound `4.2574 L/2` since 26 Dec 2026. -/
theorem han2008_line_row :
    Claims.symmetric_rendezvous_search.obligation_Han2008Improved_line_0
      model_line model_line_assumptions :=
  han2008_time_bound

/-- The row [Alpern2026Line] as generated: WEAKENED, it says only that the time is finite.  The bound
of the source is `alpern2026_theorem11_upper_statement`, which is not proved. -/
theorem alpern2026_line_row :
    Claims.symmetric_rendezvous_search.obligation_Alpern2026Line_line_1
      model_line model_line_assumptions :=
  ⟨algoOf d14Strategy, trivial, trivial, trivial, trivial, ⟨⟨1, one_pos⟩, trivial⟩,
    fun w _ => algoOf_solves d14_expectedTime w⟩

/-- The row [Georgiou2026New] as generated: WEAKENED, it says only that the time is finite.  The
bound of the source is `georgiou2026New_theorem22_upper_statement`, which is not proved. -/
theorem georgiou2026New_line_row :
    Claims.symmetric_rendezvous_search.obligation_Georgiou2026New_line_2
      model_line model_line_assumptions :=
  ⟨algoOf d14Strategy, trivial, trivial, trivial, trivial, ⟨⟨1, one_pos⟩, trivial⟩,
    fun w _ => algoOf_solves d14_expectedTime w⟩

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

theorem stayStrategy_expectedTime {L : ℝ} (hL : 0 < L) : expectedTime L stayStrategy = ∞ := by
  change ∫⁻ p, _ ∂((Measure.dirac stay).prod (Measure.dirac stay)) = _
  rw [Measure.dirac_prod_dirac, lintegral_dirac' _ (measurable_meetTime hL)]
  unfold meetTime
  simp only [iInf_eq_top]
  intro t ht
  have h0 : (0 : ℝ) - 0 = L := ht
  linarith

/-- The model separates algorithms: one solves every instance, another solves none. -/
theorem model_line_distinguishes :
    (∃ w, model_line.admits (algoOf d14Strategy) w) ∧
      (∀ w, model_line.Solves (algoOf d14Strategy) w) ∧
      ∀ w, ¬ model_line.Solves (fun _ => stayStrategy) w := by
  refine ⟨⟨⟨1, one_pos⟩, trivial⟩, algoOf_solves d14_expectedTime, fun w h => ?_⟩
  have h' : expectedTime w.dist stayStrategy < ∞ := h
  rw [stayStrategy_expectedTime w.pos] at h'
  exact lt_irrefl _ h'

end MobilityMatters.Survey.SymmetricRendezvousSearch.Line
