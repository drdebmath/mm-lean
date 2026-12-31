module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The value of cyclic strategies on `w` rays (Kao, Ma, Sipser, Yin, Theorem 3.4)

Source: M.-Y. Kao, Y. Ma, M. Sipser, Y. Yin, *Optimal constructions of hybrid algorithms*
(arXiv cs/0101028v1; J. Algorithms 29, 1998), `papers/Kao1998Hybrid.pdf`.
Page 9 defines the set `S_w` of positive sequences with `s 0 = 1`, `s i → ∞`, `s i < s (i + w)`,
and `G_w(ε, s) = ε ∑ i, (s i + ⋯ + s (i + w - 1)) / (s i)^(1 + ε)`.
Theorem 3.4 (page 10): `sup_ε inf_s G_w(ε, s) ≥ C_w = inf_{g > 1} (g^w - 1) / ((g - 1) ln g)`.

## The proof (not the paper's: no near-optimal sequence and no recursion)

Let `L > 0` be a root of `∑ j < w, e^(jL) (1 - jL)` (`exists_root`) and `V = ∑ j < w, j e^(jL)`.
* **The constant.** Convexity of `exp` at the points `jL` gives
  `∑ j < w, e^(y j) ≥ ∑ j < w, e^(jL) y j` (`tangent`). Hence `V` is the infimum over `g > 1`,
  attained at `g = e^L` (`iInf_eq`).
* **The sum.** Put `u i = (s i)^(-ε)`. With `y j = ln (s (i + j) / s i)` the tangent bound and
  `ε u_i y_j ≥ u_i - u_(i+j)` make the sum telescope: `G_w(ε, s) ≥ ∑ j < w, e^(jL) ∑ i < j, u i`
  (`telescope`).
* **The start.** If some `s i` with `i ≤ w - 2` exceeds `V / ε`, one term of the sum is already
  at least `V`. Otherwise `u i ≥ (V / ε)^(-ε)` for those `i`, and `G_w(ε, s) ≥ V (V / ε)^(-ε)`, which
  tends to `V` as `ε → 0`, uniformly in `s` (`uniform`).

So the bound holds for **all** small `ε > 0`, not only for some of them.

## Status

| Source | Lean name | Status |
|---|---|---|
| Theorem 3.4, p. 10 (some `ε` in `(0, d)`, every `s` in `S_w`) | `kao1998_theorem_3_4` | PROVED; hypotheses `2 ≤ w`, `c < C_w`, `0 < d` |
| the same for all small `ε` | `eventually_le_cyclicSum` | PROVED; hypotheses `2 ≤ w`, `c < C_w`; for each sequence: positive, `s 0 = 1`, `s → ∞` (`s i < s (i + w)` is not needed) |
| the bound for the cost of cyclic sweeps (`P t = t mod w`), used with [Ma2026Cyclic], pp. 2-3 | `eventually_le_cyclicSweeps` | PROVED; hypotheses `2 ≤ w`, `c < C_w`; for each strategy: the frontier recursion, `F t (P t) < l t`, unbounded frontiers |
| `C_w` is attained (the paper's `r_w`, p. 10) | `iInf_eq` | PROVED; hypotheses `0 < L` and `L` a root of `∑ j < w, e^(jL) (1 - jL)`; `exists_root` gives such an `L` for `2 ≤ w` |
| the infimum in the form of the survey row | `row_iInf_eq` | PROVED; hypothesis `2 ≤ w` |

NOT FORMALISED here: Fact 3 and Fact 4 (p. 9), that is the step from randomised strategies to these
sums, and the step from arbitrary to cyclic strategies.
-/

namespace MobilityMatters.Survey.LinearSearch.RaysCyclicValue

open Filter Topology Finset

/-! ### The constant -/

/-- The stationarity equation of `(g^w - 1) / ((g - 1) ln g)` in `L = ln g` has a positive root. -/
theorem exists_root {w : ℕ} (hw : 2 ≤ w) :
    ∃ L : ℝ, 0 < L ∧ ∑ j ∈ range w, Real.exp (j * L) * (1 - j * L) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hw
  let h : ℝ → ℝ := fun L => ∑ j ∈ range (n + 2), Real.exp (j * L) * (1 - j * L)
  have hc : Continuous h := by unfold h; fun_prop
  have h0 : h 0 = (n + 2 : ℕ) := by simp [h]
  have h2 : h 2 ≤ 0 := by
    have hrest : ∑ j ∈ range n, Real.exp (((j + 1 + 1 : ℕ) : ℝ) * 2) *
        (1 - ((j + 1 + 1 : ℕ) : ℝ) * 2) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have he : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    simp only [h]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    norm_num at hrest ⊢
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (h 2) (h 0) := ⟨h2, by rw [h0]; positivity⟩
  obtain ⟨L, hL, hroot⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) hc.continuousOn hmem
  refine ⟨L, lt_of_le_of_ne hL.1 ?_, hroot⟩
  rintro rfl
  rw [h0] at hroot
  exact absurd hroot (by positivity)

/-- The tangent bound: at a root `L`, `∑ e^(y j) ≥ ∑ e^(jL) y j` for all reals `y j`. -/
theorem tangent {w : ℕ} {L : ℝ} (hroot : ∑ j ∈ range w, Real.exp (j * L) * (1 - j * L) = 0)
    (y : ℕ → ℝ) : ∑ j ∈ range w, Real.exp (j * L) * y j ≤ ∑ j ∈ range w, Real.exp (y j) := by
  have h : ∑ j ∈ range w, Real.exp (j * L) * y j
      = ∑ j ∈ range w, Real.exp (j * L) * (y j - j * L + 1) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← hroot]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  refine Finset.sum_le_sum fun j _ => ?_
  calc Real.exp (j * L) * (y j - j * L + 1)
      ≤ Real.exp (j * L) * Real.exp (y j - j * L) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = Real.exp (y j) := by rw [← Real.exp_add]; congr 1; ring

/-- The quotient of the row is a geometric sum over `ln g`. -/
theorem quotient_eq (w : ℕ) {g : ℝ} (hg : 1 < g) :
    ((g ^ (w : ℝ) - 1) / (g - 1)) / Real.log g
      = (∑ j ∈ range w, Real.exp (j * Real.log g)) / Real.log g := by
  rw [Real.rpow_natCast, ← geom_sum_eq hg.ne']
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

/-- At a positive root `L` the value `∑ j e^(jL)` is the quotient at `g = e^L`. -/
theorem quotient_root {w : ℕ} {L : ℝ} (hL : 0 < L)
    (hroot : ∑ j ∈ range w, Real.exp (j * L) * (1 - j * L) = 0) :
    ((Real.exp L ^ (w : ℝ) - 1) / (Real.exp L - 1)) / Real.log (Real.exp L)
      = ∑ j ∈ range w, Real.exp (j * L) * j := by
  rw [quotient_eq w (Real.one_lt_exp_iff.2 hL), Real.log_exp, div_eq_iff hL.ne', Finset.sum_mul,
    ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hroot]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- At a root `L` the value `∑ j e^(jL)` is at most every quotient. -/
theorem le_quotient {w : ℕ} {L : ℝ}
    (hroot : ∑ j ∈ range w, Real.exp (j * L) * (1 - j * L) = 0) {g : ℝ} (hg : 1 < g) :
    ∑ j ∈ range w, Real.exp (j * L) * j ≤ ((g ^ (w : ℝ) - 1) / (g - 1)) / Real.log g := by
  rw [quotient_eq w hg, le_div_iff₀ (Real.log_pos hg), Finset.sum_mul]
  refine le_trans (le_of_eq ?_) (tangent hroot fun j => j * Real.log g)
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The constant `C_w` is attained**: at a positive root `L` of the stationarity equation, the
infimum over `g > 1` is `∑ j < w, j e^(jL)`, the quotient at `g = e^L`. -/
theorem iInf_eq {w : ℕ} {L : ℝ} (hL : 0 < L)
    (hroot : ∑ j ∈ range w, Real.exp (j * L) * (1 - j * L) = 0) :
    (⨅ g : Set.Ioi (1 : ℝ), (((g : ℝ) ^ (w : ℝ) - 1) / ((g : ℝ) - 1)) / Real.log (g : ℝ))
      = ∑ j ∈ range w, Real.exp (j * L) * j := by
  have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, by norm_num⟩⟩
  refine le_antisymm ?_ (le_ciInf fun g => le_quotient hroot g.2)
  rw [← quotient_root hL hroot]
  exact ciInf_le ⟨_, by rintro _ ⟨g, rfl⟩; exact le_quotient hroot g.2⟩
    (⟨Real.exp L, Real.one_lt_exp_iff.2 hL⟩ : Set.Ioi (1 : ℝ))

/-- The infimum of the survey row is `1 + (2 / w) C_w`. -/
theorem row_iInf_eq {w : ℕ} (hw : 2 ≤ w) :
    (⨅ g : Set.Ioi (1 : ℝ), ((1 : ℝ) + (((2 : ℝ) / (w : ℝ)) *
        (((((g : ℝ) ^ (w : ℝ)) - (1 : ℝ)) / ((g : ℝ) - (1 : ℝ))) / Real.log (g : ℝ)))))
      = 1 + 2 / (w : ℝ) *
        ⨅ g : Set.Ioi (1 : ℝ), (((g : ℝ) ^ (w : ℝ) - 1) / ((g : ℝ) - 1)) / Real.log (g : ℝ) := by
  obtain ⟨L, hL, hroot⟩ := exists_root hw
  have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, by norm_num⟩⟩
  have hlow : ∀ g : Set.Ioi (1 : ℝ), 1 + 2 / (w : ℝ) * (∑ j ∈ range w, Real.exp (j * L) * j)
      ≤ 1 + 2 / (w : ℝ) * ((((g : ℝ) ^ (w : ℝ) - 1) / ((g : ℝ) - 1)) / Real.log (g : ℝ)) :=
    fun g => add_le_add_right (mul_le_mul_of_nonneg_left (le_quotient hroot g.2) (by positivity)) 1
  rw [iInf_eq hL hroot]
  refine le_antisymm ?_ (le_ciInf hlow)
  rw [← quotient_root hL hroot]
  exact ciInf_le (f := fun g : Set.Ioi (1 : ℝ) => 1 + 2 / (w : ℝ) *
    ((((g : ℝ) ^ (w : ℝ) - 1) / ((g : ℝ) - 1)) / Real.log (g : ℝ)))
    ⟨_, by rintro _ ⟨g, rfl⟩; exact hlow g⟩
    (⟨Real.exp L, Real.one_lt_exp_iff.2 hL⟩ : Set.Ioi (1 : ℝ))

/-! ### The telescoping sum -/

/-- One term of the sum against the potential `(a i)^(-ε)`. -/
theorem term_ge {w : ℕ} {L : ℝ} (hroot : ∑ j ∈ range w, Real.exp (j * L) * (1 - j * L) = 0)
    {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    ∑ j ∈ range w, Real.exp (j * L) * (a i ^ (-ε) - a (i + j) ^ (-ε))
      ≤ ε * ((∑ j ∈ range w, a (i + j)) / a i ^ (1 + ε)) := by
  have hu : 0 < a i ^ (-ε) := Real.rpow_pos_of_pos (ha i) _
  have hterm : (∑ j ∈ range w, a (i + j)) / a i ^ (1 + ε)
      = a i ^ (-ε) * ∑ j ∈ range w, Real.exp (Real.log (a (i + j)) - Real.log (a i)) := by
    rw [Real.rpow_add (ha i), Real.rpow_one, Real.rpow_neg (ha i).le, Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.exp_sub, Real.exp_log (ha _), Real.exp_log (ha _)]
    have h1 := (ha i).ne'
    have h2 := (Real.rpow_pos_of_pos (ha i) ε).ne'
    field_simp
  have hpot : ∀ j, a i ^ (-ε) - a (i + j) ^ (-ε)
      ≤ ε * a i ^ (-ε) * (Real.log (a (i + j)) - Real.log (a i)) := by
    intro j
    have he : a (i + j) ^ (-ε)
        = a i ^ (-ε) * Real.exp (-ε * (Real.log (a (i + j)) - Real.log (a i))) := by
      rw [Real.rpow_def_of_pos (ha _), Real.rpow_def_of_pos (ha _), ← Real.exp_add]
      congr 1; ring
    have := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-ε * (Real.log (a (i + j)) - Real.log (a i)))) hu.le
    rw [he]
    linarith
  calc ∑ j ∈ range w, Real.exp (j * L) * (a i ^ (-ε) - a (i + j) ^ (-ε))
      ≤ ∑ j ∈ range w, Real.exp (j * L) *
          (ε * a i ^ (-ε) * (Real.log (a (i + j)) - Real.log (a i))) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpot j) (Real.exp_pos _).le
    _ = ε * a i ^ (-ε) *
          ∑ j ∈ range w, Real.exp (j * L) * (Real.log (a (i + j)) - Real.log (a i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ε * a i ^ (-ε) *
          ∑ j ∈ range w, Real.exp (Real.log (a (i + j)) - Real.log (a i)) :=
        mul_le_mul_of_nonneg_left
          (tangent hroot fun j => Real.log (a (i + j)) - Real.log (a i)) (by positivity)
    _ = _ := by rw [hterm]; ring

/-- The sum of the differences `u i - u (i + j)` over `i < N` telescopes. -/
theorem sum_shift (u : ℕ → ℝ) (N j : ℕ) :
    ∑ i ∈ range N, (u i - u (i + j)) = ∑ i ∈ range j, u i - ∑ i ∈ range j, u (N + i) := by
  have h1 := Finset.sum_range_add u N j
  have h2 := Finset.sum_range_add u j N
  rw [Nat.add_comm j N] at h2
  have h3 : ∑ i ∈ range N, u (i + j) = ∑ i ∈ range N, u (j + i) :=
    Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]
  rw [Finset.sum_sub_distrib, h3]
  linarith

/-- **The telescoped bound**: `ε ∑ i, (a i + ⋯ + a (i+w-1)) / (a i)^(1+ε)` is at least
`∑ j < w, e^(jL) ∑ i < j, (a i)^(-ε)`, for every positive sequence tending to infinity. -/
theorem telescope {w : ℕ} {L : ℝ} (hroot : ∑ j ∈ range w, Real.exp (j * L) * (1 - j * L) = 0)
    {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hlim : Tendsto a atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (∑ j ∈ range w, Real.exp (j * L) * ∑ i ∈ range j, a i ^ (-ε))
      ≤ ENNReal.ofReal ε *
        ∑' i, ENNReal.ofReal ((∑ j ∈ range w, a (i + j)) / a i ^ (1 + ε)) := by
  have hu : Tendsto (fun n => a n ^ (-ε)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hε).comp hlim
  have hT : ∀ i, 0 ≤ (∑ j ∈ range w, a (i + j)) / a i ^ (1 + ε) := fun i =>
    div_nonneg (Finset.sum_nonneg fun j _ => (ha _).le) (Real.rpow_nonneg (ha i).le _)
  have hN : ∀ N : ℕ, ENNReal.ofReal (∑ j ∈ range w, Real.exp (j * L) *
      (∑ i ∈ range j, a i ^ (-ε) - ∑ i ∈ range j, a (N + i) ^ (-ε)))
      ≤ ENNReal.ofReal ε *
        ∑' i, ENNReal.ofReal ((∑ j ∈ range w, a (i + j)) / a i ^ (1 + ε)) := by
    intro N
    calc _ ≤ ENNReal.ofReal
          (ε * ∑ i ∈ range N, (∑ j ∈ range w, a (i + j)) / a i ^ (1 + ε)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.mul_sum]
          refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => term_ge hroot ha hε i)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, sum_shift (fun n => a n ^ (-ε)) N j]
      _ = ENNReal.ofReal ε *
          ∑ i ∈ range N, ENNReal.ofReal ((∑ j ∈ range w, a (i + j)) / a i ^ (1 + ε)) := by
          rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_sum_of_nonneg fun i _ => hT i]
      _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum _
  suffices hsub : Tendsto (fun N : ℕ => ∑ j ∈ range w, Real.exp (j * L) *
      (∑ i ∈ range j, a i ^ (-ε) - ∑ i ∈ range j, a (N + i) ^ (-ε))) atTop
      (𝓝 (∑ j ∈ range w, Real.exp (j * L) * ∑ i ∈ range j, a i ^ (-ε))) from
    le_of_tendsto' (ENNReal.tendsto_ofReal hsub) hN
  refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
  have h0 : Tendsto (fun N : ℕ => ∑ i ∈ range j, a (N + i) ^ (-ε)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := range j)]
    exact tendsto_finsetSum _ fun i _ => hu.comp (tendsto_add_atTop_nat i)
  simpa using tendsto_const_nhds.sub h0

/-! ### Small `ε`, uniformly in the sequence -/

/-- `(V / ε)^(-ε) → 1` as `ε → 0` from above. -/
theorem tendsto_start {V : ℝ} (hV : 0 < V) :
    Tendsto (fun ε : ℝ => V * (V / ε) ^ (-ε)) (𝓝[>] 0) (𝓝 V) := by
  have hc : Continuous fun ε : ℝ => V * Real.exp (ε * Real.log ε - ε * Real.log V) :=
    continuous_const.mul (Real.continuous_exp.comp
      (Real.continuous_mul_log.sub (continuous_id.mul continuous_const)))
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_mul, sub_zero, Real.exp_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  rw [Real.rpow_def_of_pos (div_pos hV hε'), Real.log_div hV.ne' hε'.ne']
  congr 2; ring

/-- The common step of the two main theorems: for all small `ε`, a quantity `X` that bounds the sum
of the sequence `a` and the first `w - 1` values `ε * a i` is at least `c`. -/
theorem uniform {w : ℕ} (hw : 2 ≤ w) {c : ℝ}
    (hc : c < ⨅ g : Set.Ioi (1 : ℝ), (((g : ℝ) ^ (w : ℝ) - 1) / ((g : ℝ) - 1)) / Real.log (g : ℝ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → Tendsto a atTop atTop → ∀ X : ENNReal,
      ENNReal.ofReal ε * ∑' i, ENNReal.ofReal ((∑ j ∈ range w, a (i + j)) / a i ^ (1 + ε)) ≤ X →
      (∀ i, i + 1 < w → ENNReal.ofReal (ε * a i) ≤ X) → ENNReal.ofReal c ≤ X := by
  obtain ⟨L, hL, hroot⟩ := exists_root hw
  rw [iInf_eq hL hroot] at hc
  set V : ℝ := ∑ j ∈ range w, Real.exp (j * L) * j with hVdef
  have hV : 0 < V := by
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨1, Finset.mem_range.2 (by omega), ?_⟩
    positivity
  filter_upwards [(tendsto_start hV).eventually (lt_mem_nhds hc), self_mem_nhdsWithin]
    with ε hcε hε a ha hlim X hsum hstart
  have hε' : (0 : ℝ) < ε := hε
  by_cases hbig : ∃ i, i + 1 < w ∧ V < ε * a i
  · obtain ⟨i, hi, hVi⟩ := hbig
    exact (ENNReal.ofReal_le_ofReal (hc.trans hVi).le).trans (hstart i hi)
  · push Not at hbig
    refine le_trans (ENNReal.ofReal_le_ofReal (hcε.le.trans ?_))
      ((telescope hroot ha hlim hε').trans hsum)
    rw [hVdef, Finset.sum_mul, ← hVdef]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hle : ∀ i ∈ range j, (V / ε) ^ (-ε) ≤ a i ^ (-ε) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hj' := Finset.mem_range.1 hj
      refine Real.rpow_le_rpow_of_nonpos (ha i) ?_ (by linarith)
      rw [le_div_iff₀ hε', mul_comm]
      exact hbig i (by omega)
    simpa using Finset.sum_le_sum hle

/-- **Theorem 3.4 of [Kao, Ma, Sipser, Yin 1998], for all small `ε`**: if `c < C_w`, then for all
sufficiently small `ε > 0` every positive sequence with `s 0 = 1` and `s i → ∞` has
`G_w(ε, s) ≥ c`. The condition `s i < s (i + w)` of the paper is not needed. -/
theorem eventually_le_cyclicSum {w : ℕ} (hw : 2 ≤ w) {c : ℝ}
    (hc : c < ⨅ g : Set.Ioi (1 : ℝ), (((g : ℝ) ^ (w : ℝ) - 1) / ((g : ℝ) - 1)) / Real.log (g : ℝ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s : ℕ → ℝ, (∀ i, 0 < s i) → s 0 = 1 → Tendsto s atTop atTop →
      ENNReal.ofReal c ≤ ENNReal.ofReal ε *
        ∑' i, ENNReal.ofReal ((∑ j ∈ range w, s (i + j)) / s i ^ (1 + ε)) := by
  filter_upwards [uniform hw hc, self_mem_nhdsWithin] with ε h hε s hs h0 hlim
  have hε' : (0 : ℝ) < ε := hε
  refine h s hs hlim _ le_rfl fun i hi => ?_
  rw [ENNReal.ofReal_mul hε'.le]
  refine mul_le_mul' le_rfl ((ENNReal.le_tsum 0).trans' (ENNReal.ofReal_le_ofReal ?_))
  simp only [h0, Real.one_rpow, div_one, Nat.zero_add]
  exact Finset.single_le_sum (f := s) (fun j _ => (hs j).le) (Finset.mem_range.2 (by omega))

/-- **Theorem 3.4 of [Kao, Ma, Sipser, Yin 1998]** (p. 10), with the small `ε` its proof provides:
for `w ≥ 2`, every `c < C_w = inf_{g > 1} (g^w - 1) / ((g - 1) ln g)` and every `d > 0` there is
`ε` in `(0, d)` with `G_w(ε, s) ≥ c` for all `s` in `S_w`. -/
theorem kao1998_theorem_3_4 {w : ℕ} (hw : 2 ≤ w) {c : ℝ}
    (hc : c < ⨅ g : Set.Ioi (1 : ℝ), (((g : ℝ) ^ (w : ℝ) - 1) / ((g : ℝ) - 1)) / Real.log (g : ℝ))
    {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε < d ∧ ∀ s : ℕ → ℝ, (∀ i, 0 < s i) → s 0 = 1 → Tendsto s atTop atTop →
      (∀ i, s i < s (i + w)) →
      ENNReal.ofReal c ≤ ENNReal.ofReal ε *
        ∑' i, ENNReal.ofReal ((∑ j ∈ range w, s (i + j)) / s i ^ (1 + ε)) := by
  obtain ⟨ε, h, hε⟩ := ((eventually_le_cyclicSum hw hc).and (Ioo_mem_nhdsGT hd)).exists
  exact ⟨ε, hε.1, hε.2, fun s hs h0 hlim _ => h s hs h0 hlim⟩

/-! ### Cyclic sweeps -/

/-- Two times less than `w` apart are different modulo `w`. -/
theorem mod_ne {w a b : ℕ} (h : a < b) (hb : b < a + w) : a % w ≠ b % w := by
  intro he
  have hd : w ∣ b - a := (Nat.modEq_iff_dvd' h.le).1 he
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- **The bound for cyclic sweeps.** `P t = t mod w` is the ray and `l t` the length of sweep `t`;
`F t i` is the frontier of ray `i` before sweep `t`, with `F 0 i = 1`. Every sweep passes the
frontier of its ray and every frontier is unbounded. If `c < C_w`, then for all sufficiently small
`ε > 0` all such sweeps have `ε K ≥ c`, where `K = ∑ t, l t ∑ i, (F (t+1) i)^(-(1+ε))`. The first
sweeps, whose other frontiers are still 1, are included, and `l 0` is any number above 1. -/
theorem eventually_le_cyclicSweeps {w : ℕ} (hw : 2 ≤ w) {c : ℝ}
    (hc : c < ⨅ g : Set.Ioi (1 : ℝ), (((g : ℝ) ^ (w : ℝ) - 1) / ((g : ℝ) - 1)) / Real.log (g : ℝ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (P : ℕ → Fin w) (l : ℕ → ℝ) (F : ℕ → Fin w → ℝ),
      (∀ t, (P t : ℕ) = t % w) → (∀ i, F 0 i = 1) →
      (∀ t, F (t + 1) = Function.update (F t) (P t) (l t)) →
      (∀ t, F t (P t) < l t) → (∀ i M, ∃ t, M < F t i) →
      ENNReal.ofReal c ≤ ENNReal.ofReal ε *
        ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε))) := by
  filter_upwards [uniform hw hc, self_mem_nhdsWithin] with ε h hε P l F hP hF0 hF hadm hunb
  have hε' : (0 : ℝ) < ε := hε
  have hF1 : ∀ t i, 1 ≤ F t i := by
    intro t
    induction t with
    | zero => intro i; rw [hF0]
    | succ t ih =>
      intro i
      rw [hF]
      by_cases hi : i = P t
      · subst hi; rw [Function.update_self]; exact (ih _).trans (hadm t).le
      · rw [Function.update_of_ne hi]; exact ih i
  have hl : ∀ t, 0 < l t := fun t => by linarith [hF1 t (P t), hadm t]
  have hmono : ∀ i, Monotone fun t => F t i := by
    refine fun i => monotone_nat_of_le_succ fun t => ?_
    rw [hF]
    by_cases hi : i = P t
    · subst hi; rw [Function.update_self]; exact (hadm t).le
    · rw [Function.update_of_ne hi]
  have hlim : Tendsto l atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    choose T hT using fun i => hunb i M
    filter_upwards [eventually_ge_atTop (Finset.univ.sup T)] with t ht
    exact ((hT (P t)).le.trans
      (hmono (P t) ((Finset.le_sup (Finset.mem_univ (P t))).trans ht))).trans (hadm t).le
  -- the frontier set by sweep `t` stays for the next `w - 1` sweeps
  have hvis : ∀ t j, j < w → F (t + j + 1) (P t) = l t := by
    intro t j
    induction j with
    | zero => intro _; rw [Nat.add_zero, hF, Function.update_self]
    | succ j ih =>
      intro hj
      have hne : P t ≠ P (t + (j + 1)) := fun he =>
        mod_ne (w := w) (a := t) (b := t + (j + 1)) (by omega) (by omega)
          (by rw [← hP, ← hP, he])
      rw [hF, Function.update_of_ne hne]
      exact ih (by omega)
  -- a ray not yet swept has frontier 1
  have hnew : ∀ (t : ℕ) (i : Fin w), t ≤ (i : ℕ) → F t i = 1 := by
    intro t
    induction t with
    | zero => intro i _; exact hF0 i
    | succ t ih =>
      intro i hi
      have hne : i ≠ P t := by
        intro he
        have h1 := hP t
        rw [← he, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      rw [hF, Function.update_of_ne hne]
      exact ih i (by omega)
  have hpow : ∀ t i, 0 ≤ F t i ^ (-(1 + ε)) := fun t i =>
    Real.rpow_nonneg (by linarith [hF1 t i]) _
  refine h l hl hlim _ ?_ ?_
  · refine mul_le_mul' le_rfl ?_
    -- the term of the pair of sweeps `t - j`, `t`
    let q : ℕ → ℕ → ENNReal := fun j t =>
      if j ≤ t then ENNReal.ofReal (l t * l (t - j) ^ (-(1 + ε))) else 0
    calc ∑' i, ENNReal.ofReal ((∑ j ∈ range w, l (i + j)) / l i ^ (1 + ε))
        = ∑' i, ∑ j ∈ range w, q j (i + j) := by
          refine tsum_congr fun i => ?_
          rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun j _ =>
            div_nonneg (hl _).le (Real.rpow_nonneg (hl i).le _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [q, ite_eq_left (Nat.le_add_left j i), Nat.add_sub_cancel]
          rw [Real.rpow_neg (hl i).le, div_eq_mul_inv]
      _ = ∑ j ∈ range w, ∑' i, q j (i + j) :=
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ ≤ ∑ j ∈ range w, ∑' t, q j t :=
          Finset.sum_le_sum fun j _ =>
            ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective j) (q j)
      _ = ∑' t, ∑ j ∈ range w, q j t :=
          (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
      _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun t => ?_
          simp only [q]
          rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun j _ =>
            mul_nonneg (hl t).le (Real.rpow_nonneg (hl _).le _), ← Finset.mul_sum]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hl t).le)
          have hinj : Set.InjOn (fun j => P (t - j)) ((range w).filter (· ≤ t) : Finset ℕ) := by
            intro x hx y hy hxy
            simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy
            have hxy' : (t - x) % w = (t - y) % w := by
              rw [← hP, ← hP]; exact congrArg Fin.val hxy
            rcases lt_trichotomy x y with hlt | heq | hlt
            · exact absurd hxy'.symm (mod_ne (by omega) (by omega))
            · exact heq
            · exact absurd hxy' (mod_ne (by omega) (by omega))
          calc ∑ j ∈ (range w).filter (· ≤ t), l (t - j) ^ (-(1 + ε))
              = ∑ j ∈ (range w).filter (· ≤ t), F (t + 1) (P (t - j)) ^ (-(1 + ε)) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                obtain ⟨hjw, hjt⟩ := Finset.mem_filter.1 hj
                have := hvis (t - j) j (Finset.mem_range.1 hjw)
                rw [Nat.sub_add_cancel hjt] at this
                rw [this]
            _ = ∑ i ∈ ((range w).filter (· ≤ t)).image (fun j => P (t - j)),
                  F (t + 1) i ^ (-(1 + ε)) :=
                (Finset.sum_image (f := fun i => F (t + 1) i ^ (-(1 + ε))) hinj).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun i _ _ => hpow _ i
  · intro t ht
    rw [ENNReal.ofReal_mul hε'.le]
    refine mul_le_mul' le_rfl ((ENNReal.le_tsum t).trans' (ENNReal.ofReal_le_ofReal ?_))
    refine le_mul_of_one_le_right (hl t).le ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun i => F (t + 1) i ^ (-(1 + ε))) (fun i _ => hpow _ i)
      (Finset.mem_univ (⟨t + 1, ht⟩ : Fin w)))
    simp only [hnew (t + 1) ⟨t + 1, ht⟩ le_rfl, Real.one_rpow]

end MobilityMatters.Survey.LinearSearch.RaysCyclicValue
