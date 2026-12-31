module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Every sweep strategy on `w` rays is as good as a cyclic one

Source: [Ma2026Cyclic] (Ma, Yin, *On the Cyclic Assumption of the Cow-Path Search Algorithm*, a
preprint), Section 6, Theorem, p. 9, with Section 2 (pp. 2-4), Propositions 1-3, Lemmas 1-2
(pp. 4-8) and Appendix A (pp. 10-12).

One robot sweeps ray `P t` up to distance `l t` and returns, `t = 0, 1, ...`. The frontier of a ray is
the distance to which it has been swept, `1` at the start. A strategy is admissible if every sweep goes
beyond the frontier of its ray and every frontier is unbounded. With `α = 1 + ε` the cost is
`K = ∑ t, l t * ∑ i, F (t+1) i ^ (-α)`; the expected ratio under the uniform ray and the density
`ε x ^ (-(1+ε))`, `x ≥ 1`, is `1 + (2 ε / (w (1+ε))) K` (pp. 2-4, eq. (2)-(10); this identity is
**not** proved here).

## Route

The value `V F` is the least cost from the frontiers `F` over a relaxed class of sweep sequences: every
length is at least `1`, and a sweep that is too short leaves the frontier as it is. The relaxed class has
no other constraint, so a tail, a relabelling or a prefixed step of a member is again a member, and the
paper's modifications of an optimal algorithm become inequalities between values of `V`. The
minimum exists by compactness (Appendix A) from every frontier vector. The cyclic strategy takes optimal
steps greedily, and a tie between least frontiers goes to the ray whose turn it is.

## Status

| Source | Lean name | Status |
|---|---|---|
| App. A, pp. 10-12, an optimal algorithm exists | `exists_min` | PROVED for the relaxed class, for every start (hypotheses `0 < α`, at least two rays) |
| Prop. 1, p. 4, least frontier first | `opt_least` | PROVED for an optimal step (`0 < α`, frontiers `≥ 1`, `V F ≠ ⊤`) |
| Lemma 1, p. 5, stationarity | inside `opt_beta` | PROVED for an optimal step |
| Prop. 2, p. 6, `l > β f` | `opt_beta` | PROVED for an optimal step (same hypotheses), as `(1+α) φ(l) < φ(f)` |
| Lemma 2 and Prop. 3, pp. 7-8, lengths do not decrease | `opt_mono` | PROVED for two consecutive optimal steps (same hypotheses) |
| Section 6, Theorem, p. 9 | `exists_optimal_cyclic` | PROVED (`2 ≤ w`, `0 < ε`): one admissible cyclic strategy is at least as good as every strategy whose sweeps pass the frontier |
| The same, strategy by strategy | `cyclic_reduction`, `cyclic_reduction_add` | PROVED (`2 ≤ w`, `0 < ε`, admissible input); no loss `d` is needed |
| Eq. (2)-(10), pp. 2-4, ratio `= 1 + (2 ε / (w (1+ε))) K` | none | NOT STATED here |

In the last three theorems the input need not have unbounded frontiers; the output has them.
-/

@[expose] public section

namespace MobilityMatters.Survey.LinearSearch.RaysCyclicReduction

open Function
open scoped ENNReal Topology

/-! ## The remaining weight -/

/-- Remaining weight of a ray with frontier `x ≥ 1`, without the constant factor: `x ^ (-α)`.
It is constant below `1`, which makes it continuous. -/
noncomputable def phi (α x : ℝ) : ℝ := (max x 1) ^ (-α)

theorem phi_pos (α x : ℝ) : 0 < phi α x :=
  Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _

theorem phi_eq (α : ℝ) {x : ℝ} (hx : 1 ≤ x) : phi α x = x ^ (-α) := by
  rw [phi, max_eq_left hx]

theorem phi_anti {α : ℝ} (hα : 0 < α) {x y : ℝ} (h : x ≤ y) : phi α y ≤ phi α x :=
  Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_right one_pos) (max_le_max_right 1 h)
    (neg_nonpos.2 hα.le)

theorem phi_strict {α : ℝ} (hα : 0 < α) {x y : ℝ} (hx : 1 ≤ x) (h : x < y) :
    phi α y < phi α x := by
  rw [phi_eq α hx, phi_eq α (hx.trans h.le)]
  exact Real.rpow_lt_rpow_of_neg (by linarith) h (neg_neg_of_pos hα)

theorem phi_cont (α : ℝ) : Continuous (phi α) :=
  (continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inl (ne_of_gt (lt_max_of_lt_right one_pos)))

variable {ι : Type*} [Fintype ι]

/-- Total remaining weight of the frontiers `F`. -/
noncomputable def Phi (α : ℝ) (F : ι → ℝ) : ℝ := ∑ i, phi α (F i)

theorem Phi_nonneg (α : ℝ) (F : ι → ℝ) : 0 ≤ Phi α F :=
  Finset.sum_nonneg fun _ _ => (phi_pos _ _).le

theorem phi_le_Phi (α : ℝ) (F : ι → ℝ) (i : ι) : phi α (F i) ≤ Phi α F :=
  Finset.single_le_sum (f := fun i => phi α (F i)) (fun _ _ => (phi_pos _ _).le)
    (Finset.mem_univ i)

theorem Phi_pos [Nonempty ι] (α : ℝ) (F : ι → ℝ) : 0 < Phi α F :=
  (phi_pos _ _).trans_le (phi_le_Phi α F (Classical.arbitrary ι))

theorem Phi_anti {α : ℝ} (hα : 0 < α) {F G : ι → ℝ} (h : F ≤ G) : Phi α G ≤ Phi α F :=
  Finset.sum_le_sum fun i _ => phi_anti hα (h i)

theorem Phi_perm (α : ℝ) (F : ι → ℝ) (σ : Equiv.Perm ι) : Phi α (F ∘ σ) = Phi α F :=
  Equiv.sum_comp σ fun i => phi α (F i)

variable [DecidableEq ι]

theorem Phi_update (α : ℝ) (F : ι → ℝ) (i : ι) (z : ℝ) :
    Phi α (update F i z) + phi α (F i) = Phi α F + phi α z := by
  have h : ∑ j ∈ Finset.univ.erase i, phi α (update F i z j)
      = ∑ j ∈ Finset.univ.erase i, phi α (F j) :=
    Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  have h1 := Finset.add_sum_erase Finset.univ (fun j => phi α (update F i z j)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => phi α (F j)) (Finset.mem_univ i)
  simp only [update_self] at h1
  unfold Phi
  linarith

/-! ## Sweeps, cost and value -/

omit [Fintype ι] in
/-- A sweep of ray `i` to distance `y`: the frontier becomes `y` if that is farther. -/
noncomputable def upd (F : ι → ℝ) (i : ι) (y : ℝ) : ι → ℝ := update F i (max (F i) y)

omit [Fintype ι] in
theorem upd_eq {F : ι → ℝ} {i : ι} {y : ℝ} (h : F i ≤ y) : upd F i y = update F i y := by
  rw [upd, max_eq_right h]

omit [Fintype ι] in
theorem upd_of_le {F : ι → ℝ} {i : ι} {y : ℝ} (h : y ≤ F i) : upd F i y = F := by
  rw [upd, max_eq_left h, update_eq_self]

omit [Fintype ι] in
theorem upd_ge (F : ι → ℝ) (i : ι) (y : ℝ) : F ≤ upd F i y := by
  intro j
  by_cases h : j = i
  · subst h; simp [upd]
  · simp [upd, h]

omit [Fintype ι] in
theorem upd_mono {F G : ι → ℝ} (h : F ≤ G) (i : ι) (y : ℝ) : upd F i y ≤ upd G i y := by
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [upd, update_self]
    exact max_le_max_right y (h j)
  · simpa [upd, hj] using h j

omit [Fintype ι] in
theorem upd_perm (F : ι → ℝ) (σ : Equiv.Perm ι) (i : ι) (y : ℝ) :
    upd (F ∘ σ) (σ.symm i) y = upd F i y ∘ σ := by
  ext j
  by_cases h : j = σ.symm i
  · subst h; simp [upd]
  · have h' : σ j ≠ i := fun e => h (by rw [← e, Equiv.symm_apply_apply])
    simp [upd, h, h']

omit [Fintype ι] in
/-- Frontiers before step `t` of the sweeps `A` (ray and length) started from `F`. -/
noncomputable def st (F : ι → ℝ) (A : ℕ → ι × ℝ) : ℕ → ι → ℝ
  | 0 => F
  | t + 1 => upd (st F A t) (A t).1 (A t).2

omit [Fintype ι] in
theorem st_succ' (F : ι → ℝ) (A : ℕ → ι × ℝ) (t : ℕ) :
    st F A (t + 1) = st (upd F (A 0).1 (A 0).2) (fun n => A (n + 1)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change upd (st F A (t + 1)) _ _ = upd (st _ _ t) _ _
    rw [ih]

omit [Fintype ι] in
theorem st_mono {F G : ι → ℝ} (h : F ≤ G) (A : ℕ → ι × ℝ) (t : ℕ) : st F A t ≤ st G A t := by
  induction t with
  | zero => exact h
  | succ t ih => exact upd_mono ih _ _

omit [Fintype ι] in
theorem st_perm (F : ι → ℝ) (σ : Equiv.Perm ι) (A : ℕ → ι × ℝ) (t : ℕ) :
    st (F ∘ σ) (fun n => (σ.symm (A n).1, (A n).2)) t = st F A t ∘ σ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change upd (st (F ∘ σ) _ t) _ _ = _
    rw [ih]
    exact upd_perm _ _ _ _

/-- Cost of the sweeps `A` from the frontiers `F` ([Ma2026Cyclic], eq. (9), without `2 κ`). -/
noncomputable def J (α : ℝ) (F : ι → ℝ) (A : ℕ → ι × ℝ) : ℝ≥0∞ :=
  ∑' t, ENNReal.ofReal ((A t).2 * Phi α (st F A (t + 1)))

theorem J_cons (α : ℝ) (F : ι → ℝ) (A : ℕ → ι × ℝ) :
    J α F A = ENNReal.ofReal ((A 0).2 * Phi α (upd F (A 0).1 (A 0).2))
      + J α (upd F (A 0).1 (A 0).2) (fun n => A (n + 1)) := by
  have h : ∀ t, st F A (t + 1 + 1) = st (upd F (A 0).1 (A 0).2) (fun n => A (n + 1)) (t + 1) :=
    fun t => st_succ' F A (t + 1)
  have e := tsum_eq_zero_add'
    (f := fun t => ENNReal.ofReal ((A t).2 * Phi α (st F A (t + 1)))) ENNReal.summable
  simp only [h] at e
  exact e

theorem J_anti {α : ℝ} (hα : 0 < α) {F G : ι → ℝ} (h : F ≤ G) {A : ℕ → ι × ℝ}
    (hA : ∀ t, 1 ≤ (A t).2) : J α G A ≤ J α F A :=
  ENNReal.tsum_le_tsum fun t => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Phi_anti hα (st_mono h A _)) (zero_le_one.trans (hA t)))

/-- Least cost from the frontiers `F`, over all sweeps of length at least `1`. -/
noncomputable def V (α : ℝ) (F : ι → ℝ) : ℝ≥0∞ :=
  ⨅ A : {A : ℕ → ι × ℝ // ∀ t, 1 ≤ (A t).2}, J α F A.1

theorem V_le (α : ℝ) (F : ι → ℝ) {A : ℕ → ι × ℝ} (hA : ∀ t, 1 ≤ (A t).2) : V α F ≤ J α F A :=
  iInf_le (fun A : {A : ℕ → ι × ℝ // ∀ t, 1 ≤ (A t).2} => J α F A.1) ⟨A, hA⟩

/-! ## An optimal sweep sequence exists (Appendix A) -/

omit [Fintype ι] in
theorem st_cont [TopologicalSpace ι] [DiscreteTopology ι] (F : ι → ℝ) (t : ℕ) (i : ι) :
    Continuous fun A : ℕ → ι × ℝ => st F A t i := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    have e : (fun A : ℕ → ι × ℝ => st F A (t + 1) i) = fun A =>
        (if i = (A t).1 then (1 : ℝ) else 0) * max (st F A t i) (A t).2
          + (1 - if i = (A t).1 then (1 : ℝ) else 0) * st F A t i := by
      funext A
      change upd (st F A t) (A t).1 (A t).2 i = _
      by_cases h : i = (A t).1
      · rw [ite_eq_left h, upd, h]; simp
      · simp [upd, h]
    rw [e]
    have hc : Continuous fun A : ℕ → ι × ℝ => (if i = (A t).1 then (1 : ℝ) else 0) :=
      (continuous_of_discreteTopology (f := fun j : ι => if i = j then (1 : ℝ) else 0)).comp
        (continuous_fst.comp (continuous_apply t))
    exact (hc.mul (ih.max (continuous_snd.comp (continuous_apply t)))).add
      ((continuous_const.sub hc).mul ih)

/-- Bounds on the frontiers after `t` steps of sweeps of cost at most `K` (the `B_t` of p. 11). -/
noncomputable def bnd (α K M : ℝ) : ℕ → ℝ
  | 0 => max M 1
  | t + 1 => max (bnd α K M t) (K * bnd α K M t ^ α)

theorem one_le_bnd (α K M : ℝ) (t : ℕ) : 1 ≤ bnd α K M t := by
  induction t with
  | zero => exact le_max_right _ _
  | succ t ih => exact ih.trans (le_max_left _ _)

theorem le_bnd [Nontrivial ι] {α K M : ℝ} (hα : 0 < α) (hK : 0 ≤ K) {F : ι → ℝ}
    (hM : ∀ i, F i ≤ M) {A : ℕ → ι × ℝ} (hA : ∀ t, 1 ≤ (A t).2)
    (hJ : J α F A ≤ ENNReal.ofReal K) (t : ℕ) :
    (∀ i, st F A t i ≤ bnd α K M t) ∧ (A t).2 ≤ bnd α K M (t + 1) := by
  have len : ∀ t, (∀ i, st F A t i ≤ bnd α K M t) → (A t).2 ≤ bnd α K M (t + 1) := by
    intro t h
    have h1 : (A t).2 * Phi α (st F A (t + 1)) ≤ K :=
      (ENNReal.ofReal_le_ofReal_iff hK).1 ((ENNReal.le_tsum t).trans hJ)
    obtain ⟨j, hj⟩ := exists_ne (A t).1
    have h2 : st F A (t + 1) j = st F A t j := by
      change upd _ _ _ j = _
      simp [upd, hj]
    have hb := one_le_bnd α K M t
    have h3 : bnd α K M t ^ (-α) ≤ Phi α (st F A (t + 1)) := by
      rw [← phi_eq α hb]
      exact (phi_anti hα (by rw [h2]; exact h j)).trans (phi_le_Phi α _ j)
    have hbp : 0 < bnd α K M t ^ α := Real.rpow_pos_of_pos (by linarith) _
    have h4 : (A t).2 * bnd α K M t ^ (-α) ≤ K :=
      (mul_le_mul_of_nonneg_left h3 (zero_le_one.trans (hA t))).trans h1
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_iff₀ hbp] at h4
    exact h4.trans (le_max_right _ _)
  have fr : ∀ i, st F A t i ≤ bnd α K M t := by
    induction t with
    | zero => exact fun i => (hM i).trans (le_max_left _ _)
    | succ t ih =>
      intro i
      change upd _ _ _ i ≤ _
      by_cases h : i = (A t).1
      · rw [h, upd, update_self]
        exact max_le ((ih _).trans (le_max_left _ _)) (len t ih)
      · rw [upd, update_of_ne h]
        exact (ih i).trans (le_max_left _ _)
  exact ⟨fr, len t fr⟩

/-- [Ma2026Cyclic], Appendix A, for the relaxed class: the least cost is attained. -/
theorem exists_min [Nontrivial ι] {α : ℝ} (hα : 0 < α) (F : ι → ℝ) :
    ∃ A : ℕ → ι × ℝ, (∀ t, 1 ≤ (A t).2) ∧ J α F A = V α F := by
  by_cases h : V α F = ⊤
  · have hA : ∀ t : ℕ, 1 ≤ ((fun _ => (Classical.arbitrary ι, 1) : ℕ → ι × ℝ) t).2 :=
      fun _ => le_rfl
    exact ⟨_, hA, by rw [h]; exact top_unique (h ▸ V_le α F hA)⟩
  · obtain ⟨⟨A0, h0⟩, hA0⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 h)
    change J α F A0 < ⊤ at hA0
    obtain ⟨M, hM⟩ := (Set.finite_range F).bddAbove
    have hM' : ∀ i, F i ≤ M := fun i => hM ⟨i, rfl⟩
    have hK : J α F A0 = ENNReal.ofReal (J α F A0).toReal := (ENNReal.ofReal_toReal hA0.ne).symm
    let _ : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    let S : Set (ℕ → ι × ℝ) := Set.pi Set.univ fun t =>
      Set.univ ×ˢ Set.Icc 1 (bnd α (J α F A0).toReal M (t + 1))
    have hS : IsCompact S := isCompact_univ_pi fun t => isCompact_univ.prod isCompact_Icc
    have mem : ∀ A : ℕ → ι × ℝ, (∀ t, 1 ≤ (A t).2) → J α F A ≤ J α F A0 → A ∈ S :=
      fun A hA hJ t _ => ⟨trivial, hA t,
        (le_bnd hα ENNReal.toReal_nonneg hM' hA (hJ.trans hK.le) t).2⟩
    have lsc : LowerSemicontinuous (J α F) := by
      refine lowerSemicontinuous_tsum fun t => Continuous.lowerSemicontinuous ?_
      refine ENNReal.continuous_ofReal.comp ((continuous_snd.comp (continuous_apply t)).mul ?_)
      exact continuous_finsetSum _ fun i _ => (phi_cont α).comp (st_cont F (t + 1) i)
    obtain ⟨A, hAS, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨A0, mem A0 h0 le_rfl⟩ hS
      (lsc.lowerSemicontinuousOn S)
    have hA : ∀ t, 1 ≤ (A t).2 := fun t => (hAS t trivial).2.1
    refine ⟨A, hA, le_antisymm (le_iInf fun B => ?_) (V_le α F hA)⟩
    by_cases hB : J α F B.1 ≤ J α F A0
    · exact hmin (mem B.1 B.2 hB)
    · exact (show J α F A ≤ J α F A0 from hmin (mem A0 h0 le_rfl)).trans (not_le.1 hB).le

/-! ## Properties of the value -/

theorem V_step [Nontrivial ι] {α : ℝ} (hα : 0 < α) (F : ι → ℝ) (i : ι) {y : ℝ} (hy : 1 ≤ y) :
    V α F ≤ ENNReal.ofReal (y * Phi α (upd F i y)) + V α (upd F i y) := by
  obtain ⟨A, hA, e⟩ := exists_min hα (upd F i y)
  let B : ℕ → ι × ℝ := fun n => Nat.casesOn n (i, y) A
  have hB : ∀ t, 1 ≤ (B t).2 := by
    intro t
    cases t with
    | zero => exact hy
    | succ t => exact hA t
  have h := V_le α F hB
  rw [J_cons] at h
  rw [← e]
  exact h

theorem V_anti {α : ℝ} (hα : 0 < α) {F G : ι → ℝ} (h : F ≤ G) : V α G ≤ V α F :=
  le_iInf fun A => (V_le α G A.2).trans (J_anti hα h A.2)

theorem V_perm_le (α : ℝ) (F : ι → ℝ) (σ : Equiv.Perm ι) : V α (F ∘ σ) ≤ V α F := by
  refine le_iInf fun A => ?_
  refine (V_le α (F ∘ σ) (A := fun n => (σ.symm (A.1 n).1, (A.1 n).2)) A.2).trans (le_of_eq ?_)
  refine tsum_congr fun t => ?_
  rw [st_perm, Phi_perm]

theorem V_perm (α : ℝ) (F : ι → ℝ) (σ : Equiv.Perm ι) : V α (F ∘ σ) = V α F := by
  refine le_antisymm (V_perm_le α F σ) ?_
  have h := V_perm_le α (F ∘ σ) σ.symm
  have e : (F ∘ σ) ∘ σ.symm = F := by ext j; simp
  rwa [e] at h

/-- Finite cost forces every ray to be swept without bound (p. 12, Part 3). -/
theorem unbounded {α : ℝ} (hα : 0 < α) {F : ι → ℝ} {A : ℕ → ι × ℝ} (hA : ∀ t, 1 ≤ (A t).2)
    (hJ : J α F A ≠ ⊤) (i : ι) (M : ℝ) : ∃ t, M < st F A t i := by
  by_contra hcon
  push Not at hcon
  apply hJ
  refine top_unique ?_
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
    (ENNReal.ofReal_pos.2 (phi_pos α M)).ne']
  refine ENNReal.tsum_le_tsum fun t => ENNReal.ofReal_le_ofReal ?_
  have h1 : phi α M ≤ Phi α (st F A (t + 1)) :=
    (phi_anti hα (hcon (t + 1))).trans (phi_le_Phi α _ i)
  have h2 := mul_le_mul_of_nonneg_right (hA t) (Phi_nonneg α (st F A (t + 1)))
  linarith

/-- The same sweeps after a change of one frontier, up to the first sweep `n` beyond it. -/
theorem perturb {α : ℝ} (hα : 0 < α) (i : ι) : ∀ (n : ℕ) (G : ι → ℝ) (A : ℕ → ι × ℝ),
    (∀ t, 1 ≤ (A t).2) → (A n).1 = i → G i < (A n).2 →
    (∀ s < n, (A s).1 = i → (A s).2 ≤ G i) →
    ∃ W : ℝ, 0 ≤ W ∧ ∀ z < (A n).2,
      J α (update G i z) A + ENNReal.ofReal (W * phi α (G i))
        ≤ J α G A + ENNReal.ofReal (W * phi α z) := by
  intro n
  induction n with
  | zero =>
    intro G A _ hi hl _
    refine ⟨0, le_rfl, fun z hz => ?_⟩
    have e : upd (update G i z) (A 0).1 (A 0).2 = upd G (A 0).1 (A 0).2 := by
      rw [hi, upd_eq (by simpa using hz.le), upd_eq hl.le, update_idem]
    rw [J_cons, J_cons α G, e]
    simp
  | succ n ih =>
    intro G A hA hi hl hs
    have hG1 : upd G (A 0).1 (A 0).2 i = G i := by
      by_cases h : (A 0).1 = i
      · rw [h, upd_of_le (hs 0 n.succ_pos h)]
      · rw [upd, update_of_ne (Ne.symm h)]
    obtain ⟨W, hW, hz⟩ := ih (upd G (A 0).1 (A 0).2) (fun n => A (n + 1)) (fun t => hA _) hi
      (by rw [hG1]; exact hl) (fun s h h' => by rw [hG1]; exact hs (s + 1) (by omega) h')
    have hl0 : 0 ≤ (A 0).2 := zero_le_one.trans (hA 0)
    refine ⟨(A 0).2 + W, by positivity, fun z hzl => ?_⟩
    obtain ⟨z1, h1, h2, h3⟩ : ∃ z1, z ≤ z1 ∧ z1 < (A (n + 1)).2 ∧
        upd (update G i z) (A 0).1 (A 0).2 = update (upd G (A 0).1 (A 0).2) i z1 := by
      by_cases h : (A 0).1 = i
      · have h0 := hs 0 n.succ_pos h
        refine ⟨max z (A 0).2, le_max_left _ _, max_lt hzl (h0.trans_lt hl), ?_⟩
        rw [h, upd_of_le h0, upd, update_self, update_idem]
      · refine ⟨z, le_rfl, hzl, ?_⟩
        rw [upd, upd, update_of_ne h, update_comm h]
    have a := Phi_update α (upd G (A 0).1 (A 0).2) i z1
    have b := hz z1 h2
    rw [hG1] at a b
    have p1 := phi_anti hα h1
    have a' : ENNReal.ofReal ((A 0).2 * Phi α (update (upd G (A 0).1 (A 0).2) i z1))
          + ENNReal.ofReal ((A 0).2 * phi α (G i))
        ≤ ENNReal.ofReal ((A 0).2 * Phi α (upd G (A 0).1 (A 0).2))
          + ENNReal.ofReal ((A 0).2 * phi α z) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hl0 (Phi_nonneg _ _))
          (mul_nonneg hl0 (phi_pos _ _).le),
        ← ENNReal.ofReal_add (mul_nonneg hl0 (Phi_nonneg _ _)) (mul_nonneg hl0 (phi_pos _ _).le),
        ← mul_add, ← mul_add, a]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hl0)
    have b' := b.trans (add_le_add_right
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left p1 hW)) _)
    rw [J_cons, J_cons α G, h3, add_mul, add_mul,
      ENNReal.ofReal_add (mul_nonneg hl0 (phi_pos _ _).le) (mul_nonneg hW (phi_pos _ _).le),
      ENNReal.ofReal_add (mul_nonneg hl0 (phi_pos _ _).le) (mul_nonneg hW (phi_pos _ _).le)]
    exact (add_add_add_comm _ _ _ _).le.trans
      ((add_le_add a' b').trans (add_add_add_comm _ _ _ _).le)

/-- Real form of the value. -/
noncomputable def v (α : ℝ) (F : ι → ℝ) : ℝ := (V α F).toReal

theorem v_perturb [Nontrivial ι] {α : ℝ} (hα : 0 < α) {G : ι → ℝ} (hG : V α G ≠ ⊤) (i : ι) :
    ∃ W : ℝ, 0 ≤ W ∧ ∃ L, G i < L ∧ ∀ z < L,
      v α (update G i z) + W * phi α (G i) ≤ v α G + W * phi α z := by
  obtain ⟨A, hA, e⟩ := exists_min hα G
  have ex : ∃ n, (A n).1 = i ∧ G i < (A n).2 := by
    by_contra hcon
    push Not at hcon
    have h : ∀ t, st G A t i ≤ G i := by
      intro t
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        change upd _ _ _ i ≤ _
        by_cases h : (A t).1 = i
        · rw [h, upd, update_self]; exact max_le ih (hcon t h)
        · rw [upd, update_of_ne (Ne.symm h)]; exact ih
    obtain ⟨t, ht⟩ := unbounded hα hA (e ▸ hG) i (G i)
    exact absurd (h t) (not_le.2 ht)
  classical
  obtain ⟨h1, h2⟩ := Nat.find_spec ex
  obtain ⟨W, hW, hz⟩ := perturb hα i (Nat.find ex) G A hA h1 h2
    (fun s hs h => not_lt.1 fun h' => Nat.find_min ex hs ⟨h, h'⟩)
  refine ⟨W, hW, _, h2, fun z hzl => ?_⟩
  have h := (add_le_add_left (V_le α (update G i z) hA) _).trans (hz z hzl)
  rw [e] at h
  have hr : V α G + ENNReal.ofReal (W * phi α z) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hG, by simp⟩
  have hl : V α (update G i z) ≠ ⊤ := fun ht => hr (top_unique (by rw [ht] at h; simpa using h))
  have h' := ENNReal.toReal_mono hr h
  rwa [ENNReal.toReal_add hl (by simp), ENNReal.toReal_add hG (by simp),
    ENNReal.toReal_ofReal (mul_nonneg hW (phi_pos _ _).le),
    ENNReal.toReal_ofReal (mul_nonneg hW (phi_pos _ _).le)] at h'

theorem V_upd_ne_top {α : ℝ} (hα : 0 < α) {F : ι → ℝ} (hF : V α F ≠ ⊤) (i : ι) (y : ℝ) :
    V α (upd F i y) ≠ ⊤ :=
  ne_top_of_le_ne_top hF (V_anti hα (upd_ge F i y))

theorem v_step [Nontrivial ι] {α : ℝ} (hα : 0 < α) {F : ι → ℝ} (hF : V α F ≠ ⊤) (i : ι) {y : ℝ}
    (hy : 1 ≤ y) : v α F ≤ y * Phi α (upd F i y) + v α (upd F i y) := by
  have hu := V_upd_ne_top hα hF i y
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨by simp, hu⟩) (V_step hα F i hy)
  rwa [ENNReal.toReal_add (by simp) hu, ENNReal.toReal_ofReal
    (mul_nonneg (zero_le_one.trans hy) (Phi_nonneg _ _))] at h

/-! ## Optimal steps (Propositions 1-3) -/

/-- Sweeping ray `i` to `y` is an optimal first step from the frontiers `F`. -/
def Opt (α : ℝ) (F : ι → ℝ) (i : ι) (y : ℝ) : Prop :=
  1 ≤ y ∧ V α F = ENNReal.ofReal (y * Phi α (upd F i y)) + V α (upd F i y)

theorem Opt.real {α : ℝ} (hα : 0 < α) {F : ι → ℝ} (hF : V α F ≠ ⊤) {i : ι} {y : ℝ}
    (h : Opt α F i y) : v α F = y * Phi α (upd F i y) + v α (upd F i y) := by
  have e := congrArg ENNReal.toReal h.2
  rwa [ENNReal.toReal_add (by simp) (V_upd_ne_top hα hF i y), ENNReal.toReal_ofReal
    (mul_nonneg (zero_le_one.trans h.1) (Phi_nonneg _ _))] at e

theorem exists_opt [Nontrivial ι] {α : ℝ} (hα : 0 < α) (F : ι → ℝ) : ∃ i y, Opt α F i y := by
  obtain ⟨A, hA, e⟩ := exists_min hα F
  refine ⟨(A 0).1, (A 0).2, hA 0, le_antisymm (V_step hα F _ (hA 0)) ?_⟩
  rw [← e, J_cons]
  exact add_le_add_right (V_le α _ fun t => hA (t + 1)) _

/-- An optimal sweep goes beyond the frontier (condition (1), p. 2). -/
theorem opt_adv [Nontrivial ι] {α : ℝ} (hα : 0 < α) {F : ι → ℝ} (hF : V α F ≠ ⊤) {i : ι} {y : ℝ}
    (h : Opt α F i y) : F i < y := by
  by_contra hcon
  have e := h.real hα hF
  rw [upd_of_le (not_lt.1 hcon)] at e
  have := mul_pos (zero_lt_one.trans_le h.1) (Phi_pos α F)
  linarith

/-- [Ma2026Cyclic], Proposition 1: an optimal step sweeps a ray of least frontier. -/
theorem opt_least [Nontrivial ι] {α : ℝ} (hα : 0 < α) {F : ι → ℝ} (h1 : ∀ i, 1 ≤ F i)
    (hF : V α F ≠ ⊤) {i : ι} {y : ℝ} (h : Opt α F i y) (j : ι) : F i ≤ F j := by
  by_contra hcon
  push Not at hcon
  have hy := opt_adv hα hF h
  have hij : i ≠ j := fun e => by rw [e] at hcon; exact lt_irrefl _ hcon
  have e := h.real hα hF
  have s := v_step hα hF j h.1
  have hu := V_upd_ne_top hα hF i y
  rw [upd_eq hy.le] at e hu
  rw [upd_eq (hcon.trans hy).le] at s
  have a := Phi_update α F i y
  have b := Phi_update α F j y
  have c := phi_strict hα (h1 j) hcon
  have d : v α (update F j y) ≤ v α (update F i y) := by
    refine ENNReal.toReal_mono hu ?_
    rw [← V_perm α (update F j y) (Equiv.swap i j)]
    refine V_anti hα fun k => ?_
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hij, hki, hcon.le]
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have := mul_lt_mul_of_pos_left (show Phi α (update F j y) < Phi α (update F i y) by linarith)
    (zero_lt_one.trans_le h.1)
  linarith

/-- Tied frontiers can be interchanged (p. 9). -/
theorem opt_tie {α : ℝ} {F : ι → ℝ} {i j : ι} {y : ℝ} (h : Opt α F i y) (e : F j = F i) :
    Opt α F j y := by
  have e' : upd F j y = upd F i y ∘ Equiv.swap i j := by
    have hs : F ∘ Equiv.swap i j = F := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [e]
      · by_cases hkj : k = j
        · subst hkj; simp [e]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have := upd_perm F (Equiv.swap i j) i y
    rwa [hs, Equiv.symm_swap, Equiv.swap_apply_left] at this
  exact ⟨h.1, by rw [e', Phi_perm, V_perm]; exact h.2⟩

/-- [Ma2026Cyclic], Lemma 1 and Proposition 2: an optimal sweep from frontier `f` to `y` has
`y ^ α > (1 + α) f ^ α`. -/
theorem opt_beta [Nontrivial ι] {α : ℝ} (hα : 0 < α) {F : ι → ℝ} (h1 : ∀ i, 1 ≤ F i)
    (hF : V α F ≠ ⊤) {i : ι} {y : ℝ} (h : Opt α F i y) : (1 + α) * phi α y < phi α (F i) := by
  have hy := opt_adv hα hF h
  have hy0 : 0 < y := zero_lt_one.trans_le h.1
  have e := h.real hα hF
  have hu := V_upd_ne_top hα hF i y
  rw [upd_eq hy.le] at e hu
  obtain ⟨W, hW, L, hL, hz⟩ := v_perturb hα hu i
  simp only [update_self, update_idem] at hL hz
  have del := hz (F i) (hy.trans hL)
  rw [update_eq_self] at del
  have pos := mul_pos hy0 (Phi_pos α (update F i y))
  have hPy := Phi_update α F i y
  have lm : IsLocalMin (fun z : ℝ => z * ((Phi α F - phi α (F i)) + z ^ (-α)) + W * z ^ (-α)) y := by
    filter_upwards [Ioo_mem_nhds hy hL] with z hzz
    have a := hz z hzz.2
    have hz1 : 1 ≤ z := (h1 i).trans hzz.1.le
    have b := v_step hα hF i hz1
    rw [upd_eq hzz.1.le] at b
    have c := Phi_update α F i z
    rw [← phi_eq α hz1, ← phi_eq α h.1]
    have c1 : Phi α F - phi α (F i) + phi α z = Phi α (update F i z) := by linarith
    have c2 : Phi α F - phi α (F i) + phi α y = Phi α (update F i y) := by linarith
    rw [c1, c2]
    linarith
  have dr : HasDerivAt (fun z : ℝ => z ^ (-α)) (-α * y ^ (-α - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
  have d := ((hasDerivAt_id y).mul (dr.const_add (Phi α F - phi α (F i)))).add (dr.const_mul W)
  have z0 := lm.hasDerivAt_eq_zero d
  simp only [id_eq] at z0
  have q : y ^ (-α - 1) * y = phi α y := by
    rw [phi_eq α h.1, Real.rpow_sub_one hy0.ne', div_mul_cancel₀ _ hy0.ne']
  rw [← phi_eq α h.1] at z0
  have z1 : y * Phi α (update F i y) = α * y * phi α y + α * W * phi α y := by
    have c2 : Phi α (update F i y) = Phi α F - phi α (F i) + phi α y := by linarith
    rw [c2]
    linear_combination y * z0 + (α * y + α * W) * q
  have p := mul_pos (mul_pos hα hy0) (phi_pos α y)
  have fin : W * (α * phi α y) < W * (phi α (F i) - phi α y) := by nlinarith
  have := lt_of_mul_lt_mul_left fin hW
  linarith

/-- The inequality (21) of p. 8 at the threshold of Proposition 2. -/
theorem exchange_ineq {α : ℝ} (hα : 0 < α) {u x : ℝ} (hx : 0 < x) (hu : x < u) :
    0 ≤ (u - x) * ((1 + α) * x ^ (-α)) + x * u ^ (-α) - u * x ^ (-α) := by
  obtain ⟨r, rfl⟩ : ∃ r, u = x * r := ⟨u / x, by field_simp⟩
  have hr : 1 < r := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have hr0 : 0 < r := by linarith
  have hb : 1 - α * (r - 1) ≤ r ^ (-α) := by
    rw [Real.rpow_def_of_pos hr0]
    have a := Real.add_one_le_exp (Real.log r * -α)
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr0) hα.le
    linarith
  rw [Real.mul_rpow hx.le hr0.le]
  have hp : 0 < x * x ^ (-α) := mul_pos hx (Real.rpow_pos_of_pos hx _)
  have := mul_nonneg hp.le (show 0 ≤ (r - 1) * (1 + α) + r ^ (-α) - r by linarith)
  linarith

/-- [Ma2026Cyclic], Lemma 2 and Proposition 3: two consecutive optimal sweeps do not get shorter. -/
theorem opt_mono [Nontrivial ι] {α : ℝ} (hα : 0 < α) {F : ι → ℝ} (h1 : ∀ i, 1 ≤ F i)
    (hF : V α F ≠ ⊤) {i j : ι} {y x : ℝ} (h : Opt α F i y) (h' : Opt α (upd F i y) j x) :
    y ≤ x := by
  by_contra hcon
  push Not at hcon
  have hG := V_upd_ne_top hα hF i y
  have hy := opt_adv hα hF h
  have hx := opt_adv hα hG h'
  have beta := opt_beta hα (fun k => (h1 k).trans (upd_ge F i y k)) hG h'
  have e := h.real hα hF
  have e' := h'.real hα hG
  have hij : j ≠ i := by
    rintro rfl
    rw [upd_eq hy.le, update_self] at hx
    linarith
  have hGj : upd F i y j = F j := by rw [upd, update_of_ne hij]
  rw [hGj] at beta hx
  have hab := opt_least hα h1 hF h j
  have s := v_step hα hF i h'.1
  have s' := v_step hα (V_upd_ne_top hα hF i x) j h.1
  have hix : F i ≤ x := (hab.trans_lt hx).le
  have hH : update F i x j = F j := update_of_ne hij _ _
  rw [upd_eq (F := upd F i y) (by rw [hGj]; exact hx.le), upd_eq hy.le] at e'
  rw [upd_eq hy.le] at e
  rw [upd_eq (F := upd F i x) (by rw [upd_eq hix, hH]; linarith), upd_eq hix] at s'
  rw [upd_eq hix] at s
  have sw : update (update F i x) j y = update (update F i y) j x ∘ Equiv.swap i j := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [Ne.symm hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hij]
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have p1 := Phi_update α F i y
  have p2 := Phi_update α (update F i y) j x
  have p3 := Phi_update α F i x
  have p4 : Phi α (update (update F i x) j y) = Phi α (update (update F i y) j x) := by
    rw [sw, Phi_perm]
  have p5 : v α (update (update F i x) j y) = v α (update (update F i y) j x) := by
    rw [v, v, sw, V_perm]
  rw [update_of_ne hij] at p2
  rw [p4, p5] at s'
  have ex := exchange_ineq hα (zero_lt_one.trans_le h'.1) hcon
  rw [← phi_eq α h'.1, ← phi_eq α h.1] at ex
  have m := mul_lt_mul_of_pos_left beta (sub_pos.2 hcon)
  have q1 : Phi α (update F i y) = Phi α (update (update F i y) j x) + phi α (F j) - phi α x := by
    linarith
  have q2 : Phi α (update F i x) = Phi α (update (update F i y) j x) + phi α (F j) - phi α y := by
    linarith
  rw [q1] at e
  rw [q2] at s
  nlinarith

/-- One length is optimal for every ray of least frontier. -/
theorem exists_len [Nontrivial ι] {α : ℝ} (hα : 0 < α) {F : ι → ℝ} (h1 : ∀ i, 1 ≤ F i)
    (hF : V α F ≠ ⊤) : ∃ y, ∀ i, (∀ j, F i ≤ F j) → Opt α F i y := by
  obtain ⟨i, y, h⟩ := exists_opt hα F
  exact ⟨y, fun j hj => opt_tie h (le_antisymm (hj i) (opt_least hα h1 hF h j))⟩

/-! ## The cyclic strategy (Section 6) -/

open Classical in
/-- A length that is optimal for every ray of least frontier, if there is one. -/
noncomputable def len (α : ℝ) (F : ι → ℝ) : ℝ :=
  if h : ∃ y, ∀ i, (∀ j, F i ≤ F j) → Opt α F i y then h.choose else 1

theorem len_spec [Nontrivial ι] {α : ℝ} (hα : 0 < α) {F : ι → ℝ} (h1 : ∀ i, 1 ≤ F i)
    (hF : V α F ≠ ⊤) {i : ι} (hi : ∀ j, F i ≤ F j) : Opt α F i (len α F) := by
  have h := exists_len hα h1 hF
  rw [len, dite_eq_left h]
  exact h.choose_spec i hi

/-- The ray of step `t` in the cyclic order. -/
def ray {w : ℕ} (hw : 2 ≤ w) (t : ℕ) : Fin w := ⟨t % w, Nat.mod_lt _ (by omega)⟩

theorem ray_add {w : ℕ} (hw : 2 ≤ w) (t : ℕ) : ray hw (t + w) = ray hw t :=
  Fin.ext (Nat.add_mod_right t w)

theorem ray_ne {w : ℕ} (hw : 2 ≤ w) {t a : ℕ} (h1 : t < a) (h2 : a < t + w) :
    ray hw a ≠ ray hw t := by
  intro h
  have h3 := Nat.sub_mod_eq_zero_of_mod_eq (congrArg Fin.val h : a % w = t % w)
  rw [Nat.mod_eq_of_lt (by omega)] at h3
  omega

theorem ray_surj {w : ℕ} (hw : 2 ≤ w) (t : ℕ) (j : Fin w) :
    ∃ b, t ≤ b ∧ b < t + w ∧ ray hw b = j := by
  refine ⟨t + (j.val + (w - t % w)) % w, by omega,
    Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) _, Fin.ext ?_⟩
  change (t + (j.val + (w - t % w)) % w) % w = j.val
  have h1 := Nat.mod_lt t (show 0 < w by omega)
  have h2 := Nat.div_add_mod t w
  have h3 : t + (j.val + (w - t % w)) = j.val + w * (t / w + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [Nat.add_mod_mod, h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]

/-- Frontiers of the greedy cyclic strategy. -/
noncomputable def cyc (α : ℝ) {w : ℕ} (hw : 2 ≤ w) : ℕ → Fin w → ℝ
  | 0 => fun _ => 1
  | t + 1 => upd (cyc α hw t) (ray hw t) (len α (cyc α hw t))

theorem cyc_inv {α : ℝ} (hα : 0 < α) {w : ℕ} (hw : 2 ≤ w)
    (h0 : V α (fun _ : Fin w => (1 : ℝ)) ≠ ⊤) (t : ℕ) :
    (∀ i, 1 ≤ cyc α hw t i) ∧ V α (cyc α hw t) ≠ ⊤ ∧
      Opt α (cyc α hw t) (ray hw t) (len α (cyc α hw t)) ∧
      (∀ a b, t ≤ a → a ≤ b → b < t + w → cyc α hw t (ray hw a) ≤ cyc α hw t (ray hw b)) ∧
      ∀ i, cyc α hw t i ≤ len α (cyc α hw t) := by
  have : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  induction t with
  | zero =>
    have o : Opt α (cyc α hw 0) (ray hw 0) (len α (cyc α hw 0)) :=
      len_spec hα (fun _ => le_rfl) h0 fun _ => le_rfl
    exact ⟨fun _ => le_rfl, h0, o, fun _ _ _ _ _ => le_rfl, fun _ => o.1⟩
  | succ t ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    have g1 : ∀ i, 1 ≤ cyc α hw (t + 1) i := fun i => (i1 i).trans (upd_ge _ _ _ i)
    have g2 : V α (cyc α hw (t + 1)) ≠ ⊤ := V_upd_ne_top hα i2 _ _
    have same : cyc α hw (t + 1) (ray hw t) = len α (cyc α hw t) := by
      rw [cyc, upd, update_self, max_eq_right (i5 _)]
    have other : ∀ i, i ≠ ray hw t → cyc α hw (t + 1) i = cyc α hw t i := fun i hi => by
      rw [cyc, upd, update_of_ne hi]
    have up : ∀ i, cyc α hw (t + 1) i ≤ len α (cyc α hw t) := by
      intro i
      by_cases hi : i = ray hw t
      · rw [hi, same]
      · rw [other i hi]; exact i5 i
    have g4 : ∀ a b, t + 1 ≤ a → a ≤ b → b < t + 1 + w →
        cyc α hw (t + 1) (ray hw a) ≤ cyc α hw (t + 1) (ray hw b) := by
      intro a b ha hab hb
      by_cases hbt : b = t + w
      · rw [hbt, ray_add, same]; exact up _
      · rw [other _ (ray_ne hw (by omega) (by omega)), other _ (ray_ne hw (by omega) (by omega))]
        exact i4 a b (by omega) hab (by omega)
    have g3 : Opt α (cyc α hw (t + 1)) (ray hw (t + 1)) (len α (cyc α hw (t + 1))) := by
      refine len_spec hα g1 g2 fun j => ?_
      obtain ⟨b, hb1, hb2, rfl⟩ := ray_surj hw (t + 1) j
      exact g4 _ b le_rfl hb1 hb2
    exact ⟨g1, g2, g3, g4, fun i => (up i).trans (opt_mono hα i1 i2 i3 g3)⟩

/-- The sweeps of the greedy cyclic strategy cost no more than the least cost. -/
theorem cyc_cost {α : ℝ} (hα : 0 < α) {w : ℕ} (hw : 2 ≤ w)
    (h0 : V α (fun _ : Fin w => (1 : ℝ)) ≠ ⊤) :
    ∑' t, ENNReal.ofReal (len α (cyc α hw t) * Phi α (cyc α hw (t + 1)))
      ≤ V α (fun _ : Fin w => (1 : ℝ)) := by
  refine ENNReal.tsum_le_of_sum_range_le fun T => ?_
  have h : ∑ t ∈ Finset.range T, ENNReal.ofReal (len α (cyc α hw t) * Phi α (cyc α hw (t + 1)))
      + V α (cyc α hw T) = V α (fun _ : Fin w => (1 : ℝ)) := by
    induction T with
    | zero => simp [cyc]
    | succ T ih =>
      rw [Finset.sum_range_succ, add_assoc, ← ih]
      congr 1
      exact (cyc_inv hα hw h0 T).2.2.1.2.symm
  rw [← h]
  exact le_self_add

/-- Admissible sweeps from frontiers `1` are sweeps of the relaxed class. -/
theorem st_of_admissible {w : ℕ} {P : ℕ → Fin w} {l : ℕ → ℝ} {F : ℕ → Fin w → ℝ}
    (hF0 : F 0 = fun _ => 1) (hF : ∀ t, F (t + 1) = update (F t) (P t) (l t))
    (hadm : ∀ t, F t (P t) < l t) (t : ℕ) :
    st (fun _ => 1) (fun n => (P n, l n)) t = F t ∧ ∀ i, 1 ≤ F t i := by
  induction t with
  | zero => exact ⟨hF0.symm, fun i => by rw [hF0]⟩
  | succ t ih =>
    have e : upd (F t) (P t) (l t) = F (t + 1) := by rw [upd_eq (hadm t).le, hF]
    refine ⟨?_, fun i => (ih.2 i).trans (by rw [← e]; exact upd_ge _ _ _ i)⟩
    change upd (st _ _ t) (P t) (l t) = _
    rw [ih.1, e]

theorem cost_eq {w : ℕ} {ε : ℝ} {l : ℕ → ℝ} {F : ℕ → Fin w → ℝ} (h1 : ∀ t i, 1 ≤ F t i) :
    ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε)))
      = ∑' t, ENNReal.ofReal (l t * Phi (1 + ε) (F (t + 1))) := by
  refine tsum_congr fun t => ?_
  rw [Phi, Finset.sum_congr rfl fun i _ => phi_eq (1 + ε) (h1 (t + 1) i)]

/-- Some admissible cyclic strategy: step `t` sweeps to `t + 2`. -/
theorem exists_cyclic {w : ℕ} (hw : 2 ≤ w) : ∃ (l : ℕ → ℝ) (F : ℕ → Fin w → ℝ),
    F 0 = (fun _ => 1) ∧ (∀ t, F (t + 1) = update (F t) (ray hw t) (l t)) ∧
    (∀ t, F t (ray hw t) < l t) ∧ ∀ i M, ∃ t, M < F t i := by
  let F : ℕ → Fin w → ℝ := fun t => Nat.rec (fun _ => 1) (fun t G => update G (ray hw t) (t + 2)) t
  have hF : ∀ t, F (t + 1) = update (F t) (ray hw t) ((t : ℝ) + 2) := fun _ => rfl
  have hle : ∀ t i, F t i ≤ (t : ℝ) + 1 := by
    intro t
    induction t with
    | zero => intro i; simp [F]
    | succ t ih =>
      intro i
      rw [hF]
      push_cast
      by_cases h : i = ray hw t
      · rw [h, update_self]; linarith
      · rw [update_of_ne h]; linarith [ih i]
  refine ⟨fun t => (t : ℝ) + 2, F, rfl, hF, fun t => by linarith [hle t (ray hw t)], fun i M => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt M
  obtain ⟨b, hb, -, rfl⟩ := ray_surj hw N i
  refine ⟨b + 1, ?_⟩
  rw [hF, update_self]
  have : (N : ℝ) ≤ b := by exact_mod_cast hb
  linarith

/-- **[Ma2026Cyclic], Section 6, Theorem (p. 9).** For `w ≥ 2` rays and `ε > 0` one admissible cyclic
strategy costs at most as much as every strategy whose sweeps go beyond the frontier. -/
theorem exists_optimal_cyclic {w : ℕ} (hw : 2 ≤ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (l' : ℕ → ℝ) (F' : ℕ → Fin w → ℝ),
      F' 0 = (fun _ => 1) ∧
      (∀ t, F' (t + 1) = update (F' t) ⟨t % w, Nat.mod_lt _ (by omega)⟩ (l' t)) ∧
      (∀ t, F' t ⟨t % w, Nat.mod_lt _ (by omega)⟩ < l' t) ∧
      (∀ i M, ∃ t, M < F' t i) ∧
      ∀ (P : ℕ → Fin w) (l : ℕ → ℝ) (F : ℕ → Fin w → ℝ), F 0 = (fun _ => 1) →
        (∀ t, F (t + 1) = update (F t) (P t) (l t)) → (∀ t, F t (P t) < l t) →
        ∑' t, ENNReal.ofReal (l' t * ∑ i, F' (t + 1) i ^ (-(1 + ε)))
          ≤ ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε))) := by
  have hα : 0 < 1 + ε := by linarith
  have low : ∀ (P : ℕ → Fin w) (l : ℕ → ℝ) (F : ℕ → Fin w → ℝ), F 0 = (fun _ => 1) →
      (∀ t, F (t + 1) = update (F t) (P t) (l t)) → (∀ t, F t (P t) < l t) →
      V (1 + ε) (fun _ : Fin w => (1 : ℝ))
        ≤ ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε))) := by
    intro P l F hF0 hF hadm
    have hs := st_of_admissible hF0 hF hadm
    rw [cost_eq fun t => (hs t).2]
    refine (V_le (1 + ε) _ (A := fun n => (P n, l n))
      fun t => ((hs t).2 (P t)).trans (hadm t).le).trans (le_of_eq ?_)
    exact tsum_congr fun t => by rw [(hs (t + 1)).1]
  by_cases h0 : V (1 + ε) (fun _ : Fin w => (1 : ℝ)) = ⊤
  · obtain ⟨l', F', a, b, c, d⟩ := exists_cyclic hw
    refine ⟨l', F', a, b, c, d, fun P l F hF0 hF hadm => ?_⟩
    have h := low P l F hF0 hF hadm
    rw [h0] at h
    exact le_top.trans h
  · have : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
    have inv := cyc_inv hα hw h0
    have adm : ∀ t, cyc (1 + ε) hw t (ray hw t) < len (1 + ε) (cyc (1 + ε) hw t) :=
      fun t => opt_adv hα (inv t).2.1 (inv t).2.2.1
    have stp : ∀ t, cyc (1 + ε) hw (t + 1)
        = update (cyc (1 + ε) hw t) (ray hw t) (len (1 + ε) (cyc (1 + ε) hw t)) :=
      fun t => by rw [cyc, upd_eq (adm t).le]
    have cost := cyc_cost hα hw h0
    refine ⟨fun t => len (1 + ε) (cyc (1 + ε) hw t), cyc (1 + ε) hw, rfl, stp, adm, ?_, ?_⟩
    · intro i M
      have hs := st_of_admissible (F := cyc (1 + ε) hw) rfl stp adm
      have hJ : J (1 + ε) (fun _ => 1)
          (fun n => (ray hw n, len (1 + ε) (cyc (1 + ε) hw n))) ≠ ⊤ := by
        refine ne_top_of_le_ne_top h0 (le_trans (le_of_eq ?_) cost)
        exact tsum_congr fun t => by rw [(hs (t + 1)).1]
      obtain ⟨t, ht⟩ := unbounded hα (fun t => (inv t).2.2.1.1) hJ i M
      exact ⟨t, by rwa [(hs t).1] at ht⟩
    · intro P l F hF0 hF hadm
      rw [cost_eq fun t => (inv t).1]
      exact cost.trans (low P l F hF0 hF hadm)

/-- Every admissible sweep strategy is matched by an admissible cyclic one of no larger cost. The
unboundedness of the input's frontiers is not needed; the output has it. -/
theorem cyclic_reduction {w : ℕ} (hw : 2 ≤ w) {ε : ℝ} (hε : 0 < ε) {P : ℕ → Fin w} {l : ℕ → ℝ}
    {F : ℕ → Fin w → ℝ} (hF0 : F 0 = fun _ => 1)
    (hF : ∀ t, F (t + 1) = update (F t) (P t) (l t)) (hadm : ∀ t, F t (P t) < l t) :
    ∃ (l' : ℕ → ℝ) (F' : ℕ → Fin w → ℝ),
      F' 0 = (fun _ => 1) ∧
      (∀ t, F' (t + 1) = update (F' t) ⟨t % w, Nat.mod_lt _ (by omega)⟩ (l' t)) ∧
      (∀ t, F' t ⟨t % w, Nat.mod_lt _ (by omega)⟩ < l' t) ∧
      (∀ i M, ∃ t, M < F' t i) ∧
      ∑' t, ENNReal.ofReal (l' t * ∑ i, F' (t + 1) i ^ (-(1 + ε)))
        ≤ ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε))) := by
  obtain ⟨l', F', a, b, c, d, e⟩ := exists_optimal_cyclic hw hε
  exact ⟨l', F', a, b, c, d, e P l F hF0 hF hadm⟩

/-- The form asked for by the assembly of hub task #952, with a loss `d`. -/
theorem cyclic_reduction_add {w : ℕ} (hw : 2 ≤ w) {ε : ℝ} (hε : 0 < ε) {P : ℕ → Fin w}
    {l : ℕ → ℝ} {F : ℕ → Fin w → ℝ} (hF0 : F 0 = fun _ => 1)
    (hF : ∀ t, F (t + 1) = update (F t) (P t) (l t)) (hadm : ∀ t, F t (P t) < l t)
    (d : ℝ≥0∞) :
    ∃ (l' : ℕ → ℝ) (F' : ℕ → Fin w → ℝ),
      F' 0 = (fun _ => 1) ∧
      (∀ t, F' (t + 1) = update (F' t) ⟨t % w, Nat.mod_lt _ (by omega)⟩ (l' t)) ∧
      (∀ t, F' t ⟨t % w, Nat.mod_lt _ (by omega)⟩ < l' t) ∧
      (∀ i M, ∃ t, M < F' t i) ∧
      ∑' t, ENNReal.ofReal (l' t * ∑ i, F' (t + 1) i ^ (-(1 + ε)))
        ≤ (∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε)))) + d := by
  obtain ⟨l', F', a, b, c, e, f⟩ := cyclic_reduction hw hε hF0 hF hadm
  exact ⟨l', F', a, b, c, e, f.trans le_self_add⟩

end MobilityMatters.Survey.LinearSearch.RaysCyclicReduction
