module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Defs
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Pot
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Delta
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53DeltaMono
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Argmin
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Prop5
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53StepDelete
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53StepFork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3, core: the argmin algorithm `z` and properties (4), (5)

Hub task #2996 piece. Cos25 v2 §5.2 pp.10-13 and Lemma B.1 p.18, on elementary instances
(batch leaf deletions and one-level batch forks, `Prop53Defs`). `(5)` is used through its consequence
`z_ℓ > 0 → x_ℓ ≥ 2^(-w)` (from `δ_ℓ ≥ 2^(1-w)`).

Hub task #3000: `z = zAlg x` runs the tie-broken argmin step `zstep` (Cos25 (7), `Prop53Pot`) along the
history. The proof assembles the pieces split off as #3028-#3034: (5) from `tieMin_le` and `delta_lower`
(Lemma B.1); (9) per step from `step_delete` / `step_fork`, the forked mass bounded by
`z_ℓ ≤ 2 x_ℓ` and `sum_diff_le_OT`; telescoping with `Pot ≥ 0`, `Pot(0) = 0`, `Σ δ ≤ 1 + D`, giving
`Cost↑ z ≤ 4 Cost x + D`; and `Cost z = 2 Cost↑ z + Σ z(T) - Σ z(0) ≤ 2 Cost↑ z + D` (`OT_eq_OTup`).

| Lean | content | status |
|---|---|---|
| `prop53_core` | (4) `Cost z ≤ 8 Cost x + 3 D` and (5) on elementary width-`w` instances | PROVED (over pieces #3028-#3034) |
| `zrev`, `zAlg` | the algorithm `z` | definition |
| `zAlg_succ`, `zAlg_spec`, `zAlg_isDistOn`, `zAlg_le_two`, `zAlg_pos`, `cfgSum_le_depth`, `dsum_le_depth` | helpers | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- The algorithm `z` on reversed histories: `z(0)` is the root, `z(t)` is the step (7) from `z(t-1)`. -/
noncomputable def zrev (x : FracAlg) : List (Finset Node) → Node → ℝ
  | [] => rootDist
  | [_] => rootDist
  | L :: L' :: rest => zstep L' (zrev x (L' :: rest)) L (x.dist (L :: L' :: rest).reverse)

/-- The algorithm `z` of Cos25 (7), a function of the history. -/
noncomputable def zAlg (x : FracAlg) : FracAlg := ⟨fun h => zrev x h.reverse⟩

/-- The history up to step `t + 1` is the history up to `t` followed by the layer `I.layer (t + 1)`. Used in `zAlg_succ` to reverse the history one step at a time. -/
theorem hist_succ_eq (I : Instance) (t : ℕ) : I.hist (t + 1) = I.hist t ++ [I.layer (t + 1)] := by
  simp [Instance.hist, List.range_succ]

/-- The reversed history at step `t` has the current layer `I.layer t` at its head, followed by the reversed list of the earlier layers. This is the shape on which `zrev` unfolds; used in `zAlg_zero` and `zAlg_succ`. -/
theorem hist_reverse_eq (I : Instance) (t : ℕ) :
    (I.hist t).reverse = I.layer t :: ((List.range t).map I.layer).reverse := by
  simp [Instance.hist, List.range_succ]

/-- At step 0 the algorithm `z` is the root distribution `rootDist`, for every instance `I` and every `x`. Used in `zAlg_isDistOn`, `zAlg_le_two`, and for `P 0 = 0` and `S 0 = 1` in `prop53_core`. -/
theorem zAlg_zero (x : FracAlg) (I : Instance) : (zAlg x).dist (I.hist 0) = rootDist := by
  show zrev x (I.hist 0).reverse = rootDist
  rw [hist_reverse_eq]
  rfl

/-- Recursion of `z` along the history (Cos25 (7)): the distribution at step `t + 1` is the step `zstep` applied to the previous layer `I.layer t`, the previous distribution of `z`, the new layer `I.layer (t + 1)` and the distribution of `x` at step `t + 1`. No hypothesis on `x` or `I` is needed. Used in `zAlg_spec`. -/
theorem zAlg_succ (x : FracAlg) (I : Instance) (t : ℕ) :
    (zAlg x).dist (I.hist (t + 1)) =
      zstep (I.layer t) ((zAlg x).dist (I.hist t)) (I.layer (t + 1)) (x.dist (I.hist (t + 1))) := by
  have h1 : (I.hist (t + 1)).reverse = I.layer (t + 1) :: (I.hist t).reverse := by
    rw [hist_succ_eq, List.reverse_append]; rfl
  have h2 := hist_reverse_eq I t
  show zrev x (I.hist (t + 1)).reverse = zstep (I.layer t) (zrev x (I.hist t).reverse) _ _
  rw [h1, h2]
  simp only [zrev]
  rw [← h2, ← h1, List.reverse_reverse]

/-- For `t + 1 ≤ I.len`, the distribution of `z` at step `t + 1` is a tie-broken argmin (`IsTieMin`) for the step from `z` at step `t`, with `x` at step `t + 1` as target; this holds because `I.nonempty (t + 1) ht` makes the argmin set non-empty (`tieMin_exists`). Used in `zAlg_isDistOn`, `zAlg_le_succ` and in the per-step inequality (9) of `prop53_core`. -/
theorem zAlg_spec (x : FracAlg) (I : Instance) (t : ℕ) (ht : t + 1 ≤ I.len) :
    IsTieMin (I.layer t) ((zAlg x).dist (I.hist t)) (I.layer (t + 1)) (I.layer (t + 1))
      (x.dist (I.hist (t + 1))) ((zAlg x).dist (I.hist (t + 1))) := by
  rw [zAlg_succ]
  exact Classical.epsilon_spec (tieMin_exists _ _ (I.nonempty (t + 1) ht) _ _)

theorem zAlg_isDistOn (x : FracAlg) (I : Instance) (t : ℕ) (ht : t ≤ I.len) :
    IsDistOn (I.layer t) ((zAlg x).dist (I.hist t)) := by
  cases t with
  | zero => rw [zAlg_zero, I.layer_zero]; exact isDistOn_rootDist
  | succ s => exact (zAlg_spec x I s ht).1.1

theorem dist_root_eq_one {q : Node → ℝ} (hq : IsDist {[]} q) : q [] = 1 := by
  simpa using hq.2

/-- (5) at a leaf, in the form `z_ℓ ≤ (2 x_ℓ - δ_ℓ)_+` for `t ≥ 1`. -/
theorem zAlg_le_succ (x : FracAlg) (I : Instance)
    (hx : ∀ t ≤ I.len, IsDist (I.layer t) (x.dist (I.hist t))) (s : ℕ) (ht : s + 1 ≤ I.len)
    (ℓ : Node) (hℓ : ℓ ∈ I.layer (s + 1)) :
    (zAlg x).dist (I.hist (s + 1)) ℓ ≤
      max (2 * x.dist (I.hist (s + 1)) ℓ - delta (I.layer (s + 1)) ℓ) 0 := by
  have h5 := tieMin_le (I.isLayer _ ht) (I.isLayer _ ht) (I.nonempty _ ht) (Finset.Subset.refl _)
    (hx _ ht) (zAlg_spec x I s ht) ℓ hℓ
  rwa [cfg_of_mem_layer (I.isLayer _ ht) _ hℓ] at h5

theorem zAlg_le_two (x : FracAlg) (I : Instance)
    (hx : ∀ t ≤ I.len, IsDist (I.layer t) (x.dist (I.hist t))) (t : ℕ) (ht : t ≤ I.len)
    (ℓ : Node) (hℓ : ℓ ∈ I.layer t) :
    (zAlg x).dist (I.hist t) ℓ ≤ 2 * x.dist (I.hist t) ℓ := by
  cases t with
  | zero =>
    have h := hx 0 (Nat.zero_le _)
    rw [I.layer_zero] at h hℓ
    rw [Finset.mem_singleton] at hℓ
    subst hℓ
    rw [zAlg_zero, dist_root_eq_one h]
    simp [rootDist]
  | succ s =>
    have h5 := zAlg_le_succ x I hx s ht ℓ hℓ
    have h6 := delta_nonneg (I.layer (s + 1)) ℓ
    have h7 := (hx _ ht).1 ℓ hℓ
    exact h5.trans (max_le (by linarith) (by linarith))

theorem zAlg_pos (x : FracAlg) (I : Instance) (w : ℕ) (hI : I.WidthLe w)
    (hx : ∀ t ≤ I.len, IsDist (I.layer t) (x.dist (I.hist t))) (t : ℕ) (ht : t ≤ I.len)
    (ℓ : Node) (hℓ : ℓ ∈ I.layer t) (hz : 0 < (zAlg x).dist (I.hist t) ℓ) :
    1 / (2 : ℝ) ^ w ≤ x.dist (I.hist t) ℓ := by
  cases t with
  | zero =>
    have h := hx 0 (Nat.zero_le _)
    rw [I.layer_zero] at h hℓ
    rw [Finset.mem_singleton] at hℓ
    subst hℓ
    rw [dist_root_eq_one h, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  | succ s =>
    have h5 := zAlg_le_succ x I hx s ht ℓ hℓ
    have hd := delta_lower (I.isLayer _ ht) hℓ
    set c := (I.layer (s + 1)).card with hc
    have hcw : c ≤ w := hI _ ht
    have hc1 : 1 ≤ c := Finset.card_pos.2 ⟨ℓ, hℓ⟩
    have hpos : 0 < 2 * x.dist (I.hist (s + 1)) ℓ - delta (I.layer (s + 1)) ℓ := by
      by_contra hneg
      rw [max_eq_right (not_lt.1 hneg)] at h5
      linarith
    have hpow : (2 : ℝ) ^ (c - 1) * 2 ≤ 2 ^ w := by
      rw [← pow_succ, Nat.sub_add_cancel hc1]
      exact pow_le_pow_right₀ (by norm_num) hcw
    have hA : (2 : ℝ) / 2 ^ w ≤ 1 / 2 ^ (c - 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hB : (2 : ℝ) / 2 ^ w = 2 * (1 / 2 ^ w) := by ring
    linarith

/-- `Σ_u z_u ≤ 1 + D` for a distribution on a layer of the instance. -/
theorem cfgSum_le_depth (I : Instance) (t : ℕ) (ht : t ≤ I.len) (p : Node → ℝ)
    (hp : IsDist (I.layer t) p) : cfgSum (I.layer t) p ≤ 1 + (I.depth : ℝ) := by
  have hM : (I.layer t).sup List.length ≤ I.depth :=
    Finset.le_sup (f := fun t => (I.layer t).sup List.length)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ht))
  rw [cfgSum_eq]
  calc ∑ ℓ ∈ I.layer t, p ℓ * ((ℓ.length : ℝ) + 1)
      ≤ ∑ ℓ ∈ I.layer t, p ℓ * ((I.depth : ℝ) + 1) := by
        refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (hp.1 ℓ hℓ)
        have : ℓ.length ≤ I.depth := (Finset.le_sup (f := List.length) hℓ).trans hM
        have : (ℓ.length : ℝ) ≤ I.depth := by exact_mod_cast this
        linarith
    _ = 1 + (I.depth : ℝ) := by rw [← Finset.sum_mul, hp.2]; ring

theorem dsum_le_depth (I : Instance) (t : ℕ) (ht : t ≤ I.len) :
    dsum (I.layer t) ≤ 1 + (I.depth : ℝ) := by
  have hM : (I.layer t).sup List.length ≤ I.depth :=
    Finset.le_sup (f := fun t => (I.layer t).sup List.length)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ht))
  have := dsum_le (I.isLayer t ht) (I.nonempty t ht)
  have : (((I.layer t).sup List.length : ℕ) : ℝ) ≤ I.depth := by exact_mod_cast hM
  linarith

theorem prop53_core (w : ℕ) (hw : 1 ≤ w) (x : FracAlg) (hx : x.ValidW w) :
    ∃ z : FracAlg, z.ValidElem w ∧
      ∀ I : Instance, I.Elementary → I.WidthLe w →
        z.Cost I ≤ 8 * x.Cost I + 3 * I.depth ∧
        ∀ t ≤ I.len, ∀ ℓ ∈ I.layer t, 0 < z.dist (I.hist t) ℓ →
          1 / (2 : ℝ) ^ w ≤ x.dist (I.hist t) ℓ := by
  refine ⟨zAlg x, fun I _ _ t ht => (zAlg_isDistOn x I t ht).1, fun I hE hI => ?_⟩
  have hxI : ∀ t ≤ I.len, IsDist (I.layer t) (x.dist (I.hist t)) := hx I hI
  refine ⟨?_, fun t ht ℓ hℓ hz => zAlg_pos x I w hI hxI t ht ℓ hℓ hz⟩
  set zs : ℕ → Node → ℝ := fun t => (zAlg x).dist (I.hist t) with hzs
  set xs : ℕ → Node → ℝ := fun t => x.dist (I.hist t) with hxs
  set U : ℕ → ℝ := fun t => OTup (I.layer t) (zs t) (I.layer (t + 1)) (zs (t + 1)) with hU
  set P : ℕ → ℝ := fun t => Pot (I.layer t) (zs t) (I.layer t) (xs t) with hP
  set X : ℕ → ℝ := fun t => OT (I.layer t) (xs t) (I.layer (t + 1)) (xs (t + 1)) with hX
  set Dd : ℕ → ℝ := fun t => dsum (I.layer t) with hDd
  set S : ℕ → ℝ := fun t => cfgSum (I.layer t) (zs t) with hS
  -- the per-step inequality (9), with the forked mass bounded through (5)
  have hstep : ∀ t ∈ Finset.range I.len,
      U t ≤ (P t - P (t + 1)) + 4 * X t + (Dd (t + 1) - Dd t) := by
    intro t htr
    have ht : t < I.len := Finset.mem_range.1 htr
    have hL := I.isLayer t ht.le
    have hL' := I.isLayer (t + 1) ht
    have hp0 := zAlg_isDistOn x I t ht.le
    have hq0 := hxI t ht.le
    have hq := hxI (t + 1) ht
    have hp := (zAlg_spec x I t ht).1
    have hX0 : 0 ≤ X t := OT_nonneg _ _ _ _
    rcases hE t ht with hsub | ⟨F, hF, h1, h2, h3, h4⟩
    · have := step_delete hL hL' (I.nonempty _ ht) hsub hp0 hq0 hq hp
      simp only [hU, hP, hX, hDd]
      linarith
    · have := step_fork hL hL' ⟨hF, h1, h2, h3, h4⟩ hp0 hq0 hq hp
      have hM : ∑ ℓ ∈ I.layer t \ I.layer (t + 1), zs t ℓ ≤ 2 * X t := by
        calc ∑ ℓ ∈ I.layer t \ I.layer (t + 1), zs t ℓ
            ≤ ∑ ℓ ∈ I.layer t \ I.layer (t + 1), 2 * xs t ℓ :=
              Finset.sum_le_sum fun ℓ hℓ =>
                zAlg_le_two x I hxI t ht.le ℓ (Finset.mem_sdiff.1 hℓ).1
          _ = 2 * ∑ ℓ ∈ I.layer t \ I.layer (t + 1), xs t ℓ := by rw [Finset.mul_sum]
          _ ≤ 2 * X t := by
              have := sum_diff_le_OT hL hL' (hE t ht) (xs t) (xs (t + 1)) hq0 hq
              linarith
      simp only [hU, hP, hX, hDd] at hM ⊢
      linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub' P,
    Finset.sum_range_sub Dd, ← Finset.mul_sum] at hsum
  have hCx : x.Cost I = ∑ t ∈ Finset.range I.len, X t := rfl
  have hCz : (zAlg x).Cost I = ∑ t ∈ Finset.range I.len, (2 * U t + (S (t + 1) - S t)) := by
    unfold FracAlg.Cost
    refine Finset.sum_congr rfl fun t _ => ?_
    exact OT_eq_OTup _ _ _ _
  rw [hCz, Finset.sum_add_distrib, Finset.sum_range_sub S, ← Finset.mul_sum]
  rw [← hCx] at hsum
  have hP0 : P 0 = 0 := by
    have h := hxI 0 (Nat.zero_le _)
    simp only [hP, hzs, hxs]
    rw [zAlg_zero, I.layer_zero] at *
    exact Pot_rootDist _ h
  have hPn : 0 ≤ P I.len := Pot_nonneg _ _ _ _
  have hD0 : Dd 0 = 1 := by simp only [hDd]; rw [I.layer_zero]; exact dsum_root
  have hDn : Dd I.len ≤ 1 + (I.depth : ℝ) := dsum_le_depth I I.len le_rfl
  have hS0 : S 0 = 1 := by
    simp only [hS, hzs]; rw [zAlg_zero, I.layer_zero]; exact cfgSum_rootDist
  have hSn : S I.len ≤ 1 + (I.depth : ℝ) :=
    cfgSum_le_depth I I.len le_rfl _ (zAlg_isDistOn x I I.len le_rfl).1
  linarith

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
