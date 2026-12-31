module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.LayeredTree
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Core
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Simulation
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Length
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Support
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# [Cosson2025Asynchronous] Proposition 5.3: small overhead gives a competitive width-`w` algorithm

Hub task #1180, piece P3 (contract approved 7 Dec 2026). Cos25 v2 §5.1 p.10, proof §5.2 pp.10-13
with Lemma B.1 (App. B, p.18): if a fractional tree traversal algorithm has `(a, b)` overhead with
`a < 1 / (w · 2^(w+1))`, then some width-`w` fractional algorithm is `(16 b + 3)`-competitive. The statement below
gives `16 b + 16`: the paper's count `2^(-w) L_z ≤ Cost x` charges the root, which `x` never moves
(`x_r = 1`), so the honest count `2^(-w) (L_z - 1) ≤ Cost x` adds `8 · 2^(-w) ≤ 4` to the ratio when
`D ≥ 1`; the slack covers it and the use in Thm 3.2 needs only an affine bound in `b`.
The proof (paper): restrict to elementary updates (leaf deletions and forks, refining an instance
without exceeding width `w`); the random-DFS configuration `δ(t)` with `δ_ℓ(t) ≥ 2^(1-w)` (Lemma B.1);
the algorithm `z(t) ∈ argmin_{z ∈ X(t)} OT↑(z(t-1), z) + Σ_u (z_u + δ_u - 2 x_u)_+` (a minimum over a
compact polytope), with (5) `z_ℓ ≤ (2 x_ℓ - δ_ℓ)_+` and (4) `Cost z ≤ 8 Cost x + 3 D`; leaves with
`z_ℓ = 0` are not expanded without loss of generality, so `L ≤ w L_z`.

Assembly (this file): `prop53_core` (#3000, (4) and (5) on elementary instances), `prop53_simulation`
(#3001, footnote 10's pruning and the elementary refinement as a construction), `length_le_of_forksPositive`
(#3002, `L ≤ 1 + w L_z`), `support_le_cost` and `cost_eq_zero_of_depth_eq_zero` (#3003), vocabulary
`Prop53Defs` (#2999). With `c = Cost x J`: `c ≤ 2a + 2^(-w) + 2bD ≤ 1 + 2bD`, so
`Cost z ≤ 8c + 3D ≤ (16b + 11) D` when `D ≥ 1` (`prop53_arith`).

| Lean | content | status |
|---|---|---|
| `prop53_arith` | the arithmetic of p.11 with the root charged | PROVED |
| `prop53` | Cos25 Prop. 5.3 on width-`w` instances, ratio `16 b + 16` | PROVED (with #2999-#3003, all sorry-free) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- The arithmetic of Cos25 p.11, with the root charged: from `q (n - 1) ≤ c`,
`c ≤ a (1 + w n) + b D'` and `a w < q / 2` follows `c ≤ 2 a + q + 2 b D`. -/
theorem prop53_arith (w : ℕ) (hw : 1 ≤ w) (a b c n D D' : ℝ) (ha0 : 0 ≤ a)
    (ha : a < 1 / ((w : ℝ) * 2 ^ (w + 1))) (hb : 0 ≤ b) (hn : 0 ≤ n) (hD' : D' ≤ D)
    (hcount : 1 / (2 : ℝ) ^ w * (n - 1) ≤ c) (hover : c ≤ a * (1 + w * n) + b * D') :
    c ≤ 1 + 2 * b * D := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have h2 : (2 : ℝ) ≤ 2 ^ w := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw
  have hpos : (0 : ℝ) < 2 ^ w := by positivity
  set q : ℝ := 1 / (2 : ℝ) ^ w with hq
  have hq0 : 0 < q := by positivity
  have hq2 : q ≤ 1 / 2 := by
    rw [hq, div_le_div_iff₀ hpos (by norm_num)]; linarith
  have hprod : (w : ℝ) * 2 ^ (w + 1) = 2 * w * 2 ^ w := by rw [pow_succ]; ring
  have haw : a * w ≤ q / 2 := by
    have h1 : a * ((w : ℝ) * 2 ^ (w + 1)) < 1 := by
      have hp : 0 < (w : ℝ) * 2 ^ (w + 1) := by positivity
      calc a * ((w : ℝ) * 2 ^ (w + 1)) < 1 / ((w : ℝ) * 2 ^ (w + 1)) * ((w : ℝ) * 2 ^ (w + 1)) :=
            mul_lt_mul_of_pos_right ha hp
        _ = 1 := by field_simp
    rw [hprod] at h1
    rw [hq, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hpos]
    nlinarith
  have ha4 : a ≤ 1 / 4 := by
    have : a * w ≤ 1 / 4 := by linarith
    nlinarith
  have hbD : b * D' ≤ b * D := mul_le_mul_of_nonneg_left hD' hb
  have hawn : a * w * n ≤ q / 2 * n := mul_le_mul_of_nonneg_right haw hn
  have hqn : q * n ≤ c + q := by nlinarith
  nlinarith

/-- **Cos25 Proposition 5.3.** The overhead is required only on width-`w` instances, which is all the
paper's proof uses (it runs `x` on the instances of `z`, refined into elementary updates). -/
theorem prop53 (w : ℕ) (hw : 1 ≤ w) (a b : ℝ) (ha0 : 0 ≤ a)
    (ha : a < 1 / ((w : ℝ) * 2 ^ (w + 1))) (hb : 0 ≤ b) (x : FracAlg)
    (hx : x.HasOverhead w a b) : ∃ z : FracAlg, z.Competitive w (16 * b + 16) := by
  obtain ⟨zE, hzE, hcore⟩ := prop53_core w hw x hx.1
  obtain ⟨y, hy, hsim⟩ := prop53_simulation w zE hzE
  refine ⟨y, hy, fun I hI => ?_⟩
  rcases Nat.eq_zero_or_pos I.depth with hd | hd
  · rw [cost_eq_zero_of_depth_eq_zero w y hy I hI hd, hd]; simp
  obtain ⟨J, hJe, hJw, hJd, hJf, hyJ⟩ := hsim I hI
  obtain ⟨hcost, h5⟩ := hcore J hJe hJw
  have hlen := length_le_of_forksPositive w zE J hJe hJw hJf
  have hsupp := support_le_cost w x zE hx.1 J hJw h5
  have hover := hx.2 J hJw
  have hD' : (J.depth : ℝ) ≤ I.depth := by exact_mod_cast hJd
  have hD1 : (1 : ℝ) ≤ I.depth := by exact_mod_cast hd
  have hover' : x.Cost J ≤ a * (1 + w * ((zE.support J).card : ℝ)) + b * J.depth := by
    have := mul_le_mul_of_nonneg_left hlen ha0
    linarith
  have hc := prop53_arith w hw a b (x.Cost J) ((zE.support J).card) I.depth J.depth ha0 ha hb
    (by positivity) hD' hsupp hover'
  have hbD : 0 ≤ b * I.depth := by positivity
  nlinarith


end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
