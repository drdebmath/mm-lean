module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeSED

@[expose] public section

/-!
# Uniform circle formation in ASYNC: normal form of a six-point period-3 completion

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.26 p. 51 (n = 6), Obs. 5.2.25 p. 50. Subtask of #1173 (`pt3_six`).

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 5.2.25 p. 50 (n = 6) | `p6_normal` | PROVED |

Proof notes. `p3s_class` gives a point `y` whose angle sequence is fixed by the shift by 3 and
whose analogy class has `n/3 = 2` points; `hF` puts it and `y' = cwSeq S y 3` outside `M` and on
`SEC(S)`, and `p3s_gap` makes them antipodal. All clockwise gaps are below `π`, so they equal the
angles `t 0, t 1, t 2` (period 3). Since `|S \ M| = 2`, the class of position 1 cannot have two
points, so it merges with position 2 (`α^(2) = β^(1)`), i.e. `t 0 = t 2 =: α`, `t 1 = π - 2α`;
period 3 forbids `t 0 = t 1`, so `α ≠ π/3`. The four points of `M` keep their rays
(`pcd_argAt`), which gives the polar normal form with `θ = argAt c y`. Helpers `p6n_*`.
Hypotheses `h3`, `hcT`, `hrT`, `hCT`, `hα` are not needed. Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Helpers: six-term lists, polar coordinates around the centre -/

/-- Rotating the six-term real list `[a, b, c, d, e, f]` by one moves `a` to the end and shifts the other five terms one place to the left. -/
theorem p6n_rot1 (a b c d e f : ℝ) : [a, b, c, d, e, f].rotate 1 = [b, c, d, e, f, a] := by
  rfl

/-- Rotating a real list `L` by `k + 1` is the same as first rotating `L` by `k` and then rotating the result by one. -/
theorem p6n_rot_succ (L : List ℝ) (k : ℕ) : L.rotate (k + 1) = (L.rotate k).rotate 1 := by
  rw [List.rotate_rotate]

/-- Rotating the six-term real list `[a, b, c, d, e, f]` by two moves `a` and `b` to the end, preserving their order, and shifts `c, d, e, f` two places to the left. -/
theorem p6n_rot2 (a b c d e f : ℝ) : [a, b, c, d, e, f].rotate 2 = [c, d, e, f, a, b] := by
  rw [p6n_rot_succ, p6n_rot1, p6n_rot1]

/-- Rotating the six-term real list `[a, b, c, d, e, f]` by three swaps its first three terms with its last three terms. -/
theorem p6n_rot3 (a b c d e f : ℝ) : [a, b, c, d, e, f].rotate 3 = [d, e, f, a, b, c] := by
  rw [p6n_rot_succ, p6n_rot2, p6n_rot1]

/-- Rotating the six-term real list `[a, b, c, d, e, f]` by four moves `a, b, c, d` to the end, preserving their order, so that `e, f` come first. -/
theorem p6n_rot4 (a b c d e f : ℝ) : [a, b, c, d, e, f].rotate 4 = [e, f, a, b, c, d] := by
  rw [p6n_rot_succ, p6n_rot3, p6n_rot1]

/-- Rotating the six-term real list `[a, b, c, d, e, f]` by five moves `f` to the front and shifts `a, b, c, d, e` one place to the right. -/
theorem p6n_rot5 (a b c d e f : ℝ) : [a, b, c, d, e, f].rotate 5 = [f, a, b, c, d, e] := by
  rw [p6n_rot_succ, p6n_rot4, p6n_rot1]

/-- Reversing the six-term real list `[a, b, c, d, e, f]` gives `[f, e, d, c, b, a]`. -/
theorem p6n_rev (a b c d e f : ℝ) : [a, b, c, d, e, f].reverse = [f, e, d, c, b, a] := by
  rfl

/-- If two six-term real lists are equal, their first three entries are equal componentwise: `a = a'`, `b = b'` and `c = c'`. -/
theorem p6n_head3 {a b c d e f a' b' c' d' e' f' : ℝ}
    (h : [a, b, c, d, e, f] = [a', b', c', d', e', f']) : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h⟩ := List.cons.inj h
  obtain ⟨h2, h⟩ := List.cons.inj h
  obtain ⟨h3, -⟩ := List.cons.inj h
  exact ⟨h1, h2, h3⟩

/-- Polar form of a point around `c` with any representative of its argument. -/
theorem p6n_polar (c x : P) (ψ : ℝ) (k : ℤ) (h : argAt c x = ψ + k * (2 * Real.pi)) :
    x = c + !₂[dist x c * Real.cos ψ, dist x c * Real.sin ψ] := by
  have hc : Real.cos ψ = Real.cos (argAt c x) := by rw [h, Real.cos_add_int_mul_two_pi]
  have hs : Real.sin ψ = Real.sin (argAt c x) := by rw [h, Real.sin_add_int_mul_two_pi]
  rw [hc, hs, dist_eq_norm, ← p3s_cnorm]
  unfold argAt
  rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  ext i
  fin_cases i <;> simp

/-- The argument of `z` is that of `y` minus the clockwise angle from `y` to `z`, mod `2π`. -/
theorem p6n_arg (c y z : P) :
    ∃ k : ℤ, argAt c z = (argAt c y - cw c y z) + k * (2 * Real.pi) := by
  refine ⟨-(toIcoDiv Real.two_pi_pos 0 (argAt c y - argAt c z)), ?_⟩
  unfold cw
  rw [toIcoMod, zsmul_eq_mul]
  push_cast
  ring

/-- A point `w` on the ray of `z`, with `z` at clockwise angle `v` from `y`, in polar form. -/
theorem p6n_at {c y z w : P} {v ψ : ℝ} (j : ℤ) (harg : argAt c w = argAt c z)
    (hv : cw c y z = v) (hψ : ψ = argAt c y - v + j * (2 * Real.pi)) :
    w = c + !₂[dist w c * Real.cos ψ, dist w c * Real.sin ψ] := by
  obtain ⟨k, hk⟩ := p6n_arg c y z
  apply p6n_polar c w ψ (k - j)
  rw [harg, hk, hv, hψ]
  push_cast
  ring

/-- Normal form for a six-point periodic completion. Let `S` have six points (`h6`, and the redundant `h5`), be non-co-radial (`hC`), have `ucfClass S = 3` (`h3`) and `period S = 3` (`hp`), and let `M ⊆ S` (`hMS`) satisfy `3 * M.card = 2 * S.card` (`hM`), so `M` has four points. Hypothesis `hF` says that every `x ∈ S` whose `mu S`-class has cardinality `S.card / 3` lies outside `M` and on `SEC S`. The map `g` is injective on `S` (`hinj`), its image is `T` (`hT`), it fixes every point of `S` outside `M` (`hfix`), and for `x ∈ M` it moves `x` along the ray from `center S` through `x` by a positive factor, keeping `g x` at distance between `radius S / 3` and `radius S` from `center S` (`hray`). Then `T` has the polar normal form around some centre `c` with radius `R`, base angle `θ` and half-gap `α`: the six points are at angles `θ - α`, `θ`, `θ + α`, `θ + π - α`, `θ + π` and `θ + π + α`, with radii `r4`, `R`, `r1`, `r2`, `R` and `r3` respectively, where `0 < R`, `0 < α < π / 2`, `α ≠ π / 3`, each `ri` lies between `R / 3` and `R`, `T = {xa, xb, xc, xd, xe, xf}` and `T.card = 6`. The hypotheses `h3`, `hcT`, `hrT`, `hCT` and `hα` are part of the stated interface but are not used in the proof. -/
theorem p6_normal {S M T : Finset P} {g : P → P} (h6 : S.card = 6) (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 3)
    (hM : 3 * M.card = 2 * S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hcT : center T = center S) (hrT : radius T = radius S) (hCT : ¬ IsCoRadial T)
    (hα : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x) :
    ∃ (c : P) (R θ α r1 r2 r3 r4 : ℝ) (xa xb xc xd xe xf : P),
      0 < R ∧ 0 < α ∧ α < Real.pi / 2 ∧ α ≠ Real.pi / 3 ∧
      R / 3 ≤ r1 ∧ r1 ≤ R ∧ R / 3 ≤ r2 ∧ r2 ≤ R ∧ R / 3 ≤ r3 ∧ r3 ≤ R ∧ R / 3 ≤ r4 ∧ r4 ≤ R ∧
      xa = c + !₂[r4 * Real.cos (θ - α), r4 * Real.sin (θ - α)] ∧
      xb = c + !₂[R * Real.cos θ, R * Real.sin θ] ∧
      xc = c + !₂[r1 * Real.cos (θ + α), r1 * Real.sin (θ + α)] ∧
      xd = c + !₂[r2 * Real.cos (θ + Real.pi - α), r2 * Real.sin (θ + Real.pi - α)] ∧
      xe = c + !₂[R * Real.cos (θ + Real.pi), R * Real.sin (θ + Real.pi)] ∧
      xf = c + !₂[r3 * Real.cos (θ + Real.pi + α), r3 * Real.sin (θ + Real.pi + α)] ∧
      T = {xa, xb, xc, xd, xe, xf} ∧ T.card = 6 := by
  obtain ⟨_hn3, y, hy, hB3, hcl⟩ := p3s_class h5 hC hp
  have hzS : ∀ l, cwSeq S y l ∈ S := fun l => fc_seq_mem hy l
  have hne : ∀ i j, i < 6 → j < 6 → i ≠ j → cwSeq S y i ≠ cwSeq S y j := by
    intro i j hi hj hij h
    have e1 := fc_seq_rank hC hy i (by omega)
    have e2 := fc_seq_rank hC hy j (by omega)
    rw [h] at e1
    exact hij (e1.symm.trans e2)
  have hnext : ∀ l, cwSeq S y (l + 1) ≠ cwSeq S y l := by
    intro l
    have he : (S.erase (cwSeq S y l)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hzS l)]; omega
    rw [fc_seq_succ S y l]
    exact Finset.ne_of_mem_erase (fc_next_spec he).1
  have hzc : ∀ l, cwSeq S y l ≠ center S := fun l =>
    fc_ne_center hC (hzS l) (hzS (l + 1)) (hnext l).symm
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ l, w l = cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = theta S (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hwpos : ∀ l, 0 < w l := by
    intro l
    rw [hw]
    refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hnext l ?_)
    exact (fc_inj hC (hzS l) (hzS (l + 1)) h0.symm).symm
  have ht0 : ∀ l, 0 ≤ t l := fun l => by rw [ht]; exact EuclideanGeometry.angle_nonneg _ _ _
  have htpi : ∀ l, t l ≤ Real.pi := fun l => by
    rw [ht]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hcos : ∀ l, Real.cos (w l) = Real.cos (t l) := by
    intro l
    rw [hw, ht]
    exact (p3s_cos_cw (hzc l) (hzc (l + 1))).symm
  have hwt : ∀ l, w l < Real.pi → w l = t l := fun l h =>
    Real.injOn_cos ⟨(hwpos l).le, h.le⟩ ⟨ht0 l, htpi l⟩ (hcos l)
  -- the angle sequence of `y`
  have hA : alphaSeq S y = [t 0, t 1, t 2, t 3, t 4, t 5] := by
    apply List.ext_getElem
    · simp [alphaSeq, h6]
    · intro i h1 h2
      have hi : i < 6 := by simpa using h2
      simp only [alphaSeq, List.getElem_ofFn]
      interval_cases i <;> simp [ht]
  have hB := hB3
  rw [hA, p6n_rot3] at hB
  obtain ⟨h30, h41, h52⟩ := p6n_head3 hB
  have hA' : alphaSeq S y = [t 0, t 1, t 2, t 0, t 1, t 2] := by rw [hA, h30, h41, h52]
  have halpha : ∀ i, alphaSeq S (cwSeq S y i) = (alphaSeq S y).rotate i :=
    fun i => p3s_alpha_rot hC hy i
  have hal0 : alphaSeq S (cwSeq S y 0) = [t 0, t 1, t 2, t 0, t 1, t 2] := by
    rw [halpha, List.rotate_zero, hA']
  have hal1 : alphaSeq S (cwSeq S y 1) = [t 1, t 2, t 0, t 1, t 2, t 0] := by
    rw [halpha, hA', p6n_rot1]
  have hal2 : alphaSeq S (cwSeq S y 2) = [t 2, t 0, t 1, t 2, t 0, t 1] := by
    rw [halpha, hA', p6n_rot2]
  have hal3 : alphaSeq S (cwSeq S y 3) = [t 0, t 1, t 2, t 0, t 1, t 2] := by
    rw [halpha, hA', p6n_rot3]
  have hal4 : alphaSeq S (cwSeq S y 4) = [t 1, t 2, t 0, t 1, t 2, t 0] := by
    rw [halpha, hA', p6n_rot4]
  have hal5 : alphaSeq S (cwSeq S y 5) = [t 2, t 0, t 1, t 2, t 0, t 1] := by
    rw [halpha, hA', p6n_rot5]
  have hmuiff : ∀ z x : P, mu S z = mu S x ↔
      alphaSeq S z = alphaSeq S x ∨ alphaSeq S z = (alphaSeq S x).reverse :=
    fun z x => p3s_mu_iff S x z
  -- the class of `y` is `{y, cwSeq S y 3}`, outside `M` and on SEC
  obtain ⟨hyM, hyR⟩ := hF y hy hcl
  have hmu3 : mu S (cwSeq S y 3) = mu S y := by
    unfold mu betaSeq; rw [hal3, hA']
  have hc3 : 3 * (S.filter fun z => mu S z = mu S (cwSeq S y 3)).card = S.card := by
    rw [hmu3]; exact hcl
  obtain ⟨h3M, h3R⟩ := hF _ (hzS 3) hc3
  have hy3 : y ≠ cwSeq S y 3 := hne 0 3 (by norm_num) (by norm_num) (by norm_num)
  have hout : ∀ z ∈ S, z ∉ M → z ≠ y → z ≠ cwSeq S y 3 → False := by
    intro z hz hzM hzy hz3
    have hsub : ({z, y, cwSeq S y 3} : Finset P) ⊆ S \ M := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> rw [h]
      · exact Finset.mem_sdiff.2 ⟨hz, hzM⟩
      · exact Finset.mem_sdiff.2 ⟨hy, hyM⟩
      · exact Finset.mem_sdiff.2 ⟨hzS 3, h3M⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨z, y, _, hzy, hz3, hy3, rfl⟩] at hc
    have := Finset.card_sdiff_add_card_eq_card hMS
    omega
  -- period 3: the three gaps are not all equal
  have hall : t 0 = t 1 → t 1 = t 2 → False := by
    intro h01 h12'
    have hrot1 : (alphaSeq S y).rotate 1 = alphaSeq S y := by
      rw [hA', p6n_rot1, ← h12', ← h01]
    have hsub : S.image (alphaSeq S) ⊆ {alphaSeq S y} := by
      intro L hL
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨i, -, rfl⟩ := p3s_seq_surj hC hy hz
      rw [halpha, p3s_rot_mod hrot1 i, Nat.mod_one, List.rotate_zero]
      exact Finset.mem_singleton_self _
    have := Finset.card_le_card hsub
    unfold period at hp
    rw [hp, Finset.card_singleton] at this
    omega
  -- the class of `y` has two points, so `t 1 ≠ t 2`
  have h12 : t 1 ≠ t 2 := by
    intro h
    have hsub : ({y, cwSeq S y 3, cwSeq S y 1} : Finset P) ⊆
        S.filter fun z => mu S z = mu S y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with hz | hz | hz <;> rw [hz]
      · exact ⟨hy, rfl⟩
      · exact ⟨hzS 3, hmu3⟩
      · refine ⟨hzS 1, (hmuiff _ _).2 (Or.inr ?_)⟩
        rw [hal1, hA', p6n_rev, h]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨y, _, _, hy3, hne 0 1 (by norm_num) (by norm_num) (by norm_num),
      hne 3 1 (by norm_num) (by norm_num) (by norm_num), rfl⟩] at hc
    omega
  have hmu4 : mu S (cwSeq S y 4) = mu S (cwSeq S y 1) := by
    unfold mu betaSeq; rw [hal4, hal1]
  -- positions 1 and 2 form one analogy class (|M| = 4), hence `t 0 = t 2`
  have h02 : t 0 = t 2 := by
    by_contra h02
    have hcls : (S.filter fun z => mu S z = mu S (cwSeq S y 1)) =
        {cwSeq S y 1, cwSeq S y 4} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hmu⟩
        obtain ⟨i, hi, rfl⟩ := p3s_seq_surj hC hy hz
        rw [h6] at hi
        rw [hmuiff, hal1, p6n_rev] at hmu
        interval_cases i
        · rw [hal0] at hmu
          exfalso
          rcases hmu with h | h
          · obtain ⟨h1, h2, -⟩ := p6n_head3 h; exact hall h1 h2
          · obtain ⟨-, h2, -⟩ := p6n_head3 h; exact h12 h2
        · exact Or.inl rfl
        · rw [hal2] at hmu
          exfalso
          rcases hmu with h | h
          · obtain ⟨h1, h2, -⟩ := p6n_head3 h; exact hall (h2.trans h1) h1.symm
          · obtain ⟨h1, -, -⟩ := p6n_head3 h; exact h02 h1.symm
        · rw [hal3] at hmu
          exfalso
          rcases hmu with h | h
          · obtain ⟨h1, h2, -⟩ := p6n_head3 h; exact hall h1 h2
          · obtain ⟨-, h2, -⟩ := p6n_head3 h; exact h12 h2
        · exact Or.inr rfl
        · rw [hal5] at hmu
          exfalso
          rcases hmu with h | h
          · obtain ⟨h1, h2, -⟩ := p6n_head3 h; exact hall (h2.trans h1) h1.symm
          · obtain ⟨h1, -, -⟩ := p6n_head3 h; exact h02 h1.symm
      · rintro (h | h) <;> rw [h]
        · exact ⟨hzS 1, rfl⟩
        · exact ⟨hzS 4, hmu4⟩
    have hc2 : 3 * (S.filter fun z => mu S z = mu S (cwSeq S y 1)).card = S.card := by
      rw [hcls, Finset.card_pair (hne 1 4 (by norm_num) (by norm_num) (by norm_num))]
      omega
    exact hout _ (hzS 1) (hF _ (hzS 1) hc2).1 (hne 1 0 (by norm_num) (by norm_num) (by norm_num))
      (hne 1 3 (by norm_num) (by norm_num) (by norm_num))
  -- the other four points are in `M`
  have hinM : ∀ i, i < 6 → i ≠ 0 → i ≠ 3 → cwSeq S y i ∈ M := by
    intro i hi h0 h3'
    by_contra hiM
    exact hout _ (hzS i) hiM (hne i 0 hi (by norm_num) h0) (hne i 3 hi (by norm_num) h3')
  -- clockwise angles from `y`
  have hcwp : ∀ i, i < 6 → cw (center S) y (cwSeq S y i) = ∑ l ∈ Finset.range i, w l := by
    intro i hi
    rw [p3s_partial hC hy i (by omega)]
    exact Finset.sum_congr rfl (fun l _ => (hw l).symm)
  have hsum : ∑ l ∈ Finset.range 6, w l = 2 * Real.pi := by
    rw [← h6, ← p3s_sum hC hy (by omega)]
    exact Finset.sum_congr rfl (fun l _ => hw l)
  have hg : cw (center S) y (cwSeq S y 3) = Real.pi := by
    have h1 := p3s_gap h5 hC (m := 2) (by omega) hy hB3 1 (by omega)
    have h2 : ((1 : ℕ) : ℝ) * (2 * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi := by push_cast; ring
    exact h1.trans h2
  have e1 := hcwp 1 (by norm_num)
  have e2 := hcwp 2 (by norm_num)
  have e3 := hcwp 3 (by norm_num)
  have e4 := hcwp 4 (by norm_num)
  have e5 := hcwp 5 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at e1 e2 e3 e4 e5 hsum
  have p0 := hwpos 0
  have p1 := hwpos 1
  have p2 := hwpos 2
  have p3 := hwpos 3
  have p4 := hwpos 4
  have p5 := hwpos 5
  have hw0 := hwt 0 (by linarith)
  have hw1 := hwt 1 (by linarith)
  have hw2 := hwt 2 (by linarith)
  have hw3 := hwt 3 (by linarith)
  have hw4 := hwt 4 (by linarith)
  have hαβ : 2 * t 0 + t 1 = Real.pi := by linarith
  have hv1 : cw (center S) y (cwSeq S y 1) = t 0 := by linarith
  have hv2 : cw (center S) y (cwSeq S y 2) = t 0 + t 1 := by linarith
  have hv4 : cw (center S) y (cwSeq S y 4) = Real.pi + t 0 := by linarith
  have hv5 : cw (center S) y (cwSeq S y 5) = Real.pi + t 0 + t 1 := by linarith
  -- the moved points
  obtain ⟨k1, hk1, he1, hl1, hu1⟩ := hray _ (hinM 1 (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨k2, hk2, he2, hl2, hu2⟩ := hray _ (hinM 2 (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨k4, hk4, he4, hl4, hu4⟩ := hray _ (hinM 4 (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨k5, hk5, he5, hl5, hu5⟩ := hray _ (hinM 5 (by norm_num) (by norm_num) (by norm_num))
  have hyR' : dist y (center S) = radius S := hyR
  have h3R' : dist (cwSeq S y 3) (center S) = radius S := h3R
  have hR : 0 < radius S := by rw [← hyR']; exact dist_pos.2 (hzc 0)
  have hS6 : S = {cwSeq S y 1, y, cwSeq S y 5, cwSeq S y 4, cwSeq S y 3, cwSeq S y 2} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := p3s_seq_surj hC hy hz
      rw [h6] at hi
      interval_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (h | h | h | h | h | h) <;> rw [h]
      exacts [hzS 1, hy, hzS 5, hzS 4, hzS 3, hzS 2]
  have hTe : T = {g (cwSeq S y 1), y, g (cwSeq S y 5), g (cwSeq S y 4), cwSeq S y 3,
      g (cwSeq S y 2)} := by
    rw [hT]
    conv_lhs => rw [hS6]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [hfix y hy hyM, hfix _ (hzS 3) h3M]
  have hTc : T.card = 6 := by rw [hT, Finset.card_image_of_injOn hinj, h6]
  refine ⟨center S, radius S, argAt (center S) y, t 0,
    dist (g (cwSeq S y 5)) (center S), dist (g (cwSeq S y 4)) (center S),
    dist (g (cwSeq S y 2)) (center S), dist (g (cwSeq S y 1)) (center S),
    g (cwSeq S y 1), y, g (cwSeq S y 5), g (cwSeq S y 4), cwSeq S y 3, g (cwSeq S y 2),
    hR, by linarith, by linarith, ?_, hl5, hu5, hl4, hu4, hl2, hu2, hl1, hu1,
    ?_, ?_, ?_, ?_, ?_, ?_, hTe, hTc⟩
  · intro h
    exact hall (by linarith) (by linarith)
  · exact p6n_at 0 (pcd_argAt hk1 he1) hv1 (by simp)
  · have := p6n_at (c := center S) (y := y) (z := y) (w := y) (v := 0)
      (ψ := argAt (center S) y) 0 rfl (fc_cw_self _ _) (by simp)
    rw [hyR'] at this
    exact this
  · exact p6n_at 1 (pcd_argAt hk5 he5) hv5 (by push_cast; linarith)
  · exact p6n_at 1 (pcd_argAt hk4 he4) hv4 (by push_cast; linarith)
  · have := p6n_at (c := center S) (y := y) (z := cwSeq S y 3) (w := cwSeq S y 3)
      (ψ := argAt (center S) y + Real.pi) 1 rfl hg (by push_cast; ring)
    rw [h3R'] at this
    exact this
  · exact p6n_at 1 (pcd_argAt hk2 he2) hv2 (by push_cast; linarith)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
