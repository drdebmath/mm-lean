module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Techniques.Search.Star
public import MobilityMatters.Techniques.LineSearch.DoublingPlans

@[expose] public section

/-!
# Three robots on the line, one faulty: every point twice needs `(8/3)·4^{1/3} + 1`

[Kupavskii2018Lower], Theorem 3 at `k = 3`, `s = 1`, over plain trajectories.

* `CrashLine.q3`, `CrashLine.T3`: the constants `4^{1/3}` and `(8/3)·4^{1/3} + 1`;
* `CrashLower.cover_struct`, `load_first`, `load_step`: the cover time, depth and load of one path;
* `CrashLower.potential_core`, `pure_three`: the potential argument and the bound for three paths;
* `CrashLower.follow_team`: a team follows its reference run until a robot that has not crashed
  reaches the target;
* `ByzantineLower.T3_le_of_reach`: three reference paths that reach every point twice have the ratio
  `≥ T3`; `T3_ge_5232`, `T3_ge_522`: its decimal value.

No model of a family is used.  Moved verbatim from `CrashLine.lean`, `CrashLower.lean` and
`ByzantineLower.lean` of `Survey/LinearSearch/` (hub task #4672; the three namespaces are unchanged),
which keep the rows.
-/

namespace MobilityMatters.Survey.LinearSearch.CrashLine

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Search

noncomputable section

/-- `q = 4^{1/3}`. -/
def q3 : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3)

lemma q3_cube : q3 ^ 3 = 4 := by
  unfold q3
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma q3_gt_one : 1 < q3 := Real.one_lt_rpow (by norm_num) (by norm_num)

/-- The ratio of three robots with one crash fault, `(8/3)·4^{1/3} + 1`. -/
def T3 : ℝ := 8 / 3 * q3 + 1

end

end MobilityMatters.Survey.LinearSearch.CrashLine

namespace MobilityMatters.Survey.LinearSearch.CrashLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Search

noncomputable section

/-! ## One path of the line -/

section path

variable {p : ℝ → ℝ}

/-- A path `p` that is `1`-Lipschitz on `[0, ∞)` (`|p t - p s| ≤ t - s` for `0 ≤ s ≤ t`, the unit speed of a robot) is continuous on `Set.Ici 0`.  Used by `cover_struct`. -/
lemma lip_cont (hlip : ∀ s t, 0 ≤ s → s ≤ t → |p t - p s| ≤ t - s) :
    ContinuousOn p (Set.Ici 0) := by
  have hl : LipschitzOnWith 1 p (Set.Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm (p x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 h)]
      exact hlip x y hx h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact hlip y x hy h
  exact hl.continuousOn

/-- **The first visit** of a point that the path reaches. -/
lemma first_visit (hlip : ∀ s t, 0 ≤ s → s ≤ t → |p t - p s| ≤ t - s) {x u : ℝ}
    (hu : 0 ≤ u) (hpu : p u = x) :
    ∃ F, 0 ≤ F ∧ F ≤ u ∧ p F = x ∧ ∀ t, 0 ≤ t → t < F → p t ≠ x := by
  set S : Set ℝ := {s | 0 ≤ s ∧ s ≤ u ∧ p s = x} with hS
  have hne : S.Nonempty := ⟨u, hu, le_rfl, hpu⟩
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  have hle : ∀ s ∈ S, sInf S ≤ s := fun s hs => csInf_le hbdd hs
  refine ⟨sInf S, le_csInf hne (fun s hs => hs.1), hle u ⟨hu, le_rfl, hpu⟩, ?_, ?_⟩
  · have h0 : 0 ≤ sInf S := le_csInf hne (fun s hs => hs.1)
    have : |p (sInf S) - x| ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro δ hδ
      obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S + δ by linarith)
      have := hlip (sInf S) s h0 (hle s hs)
      rw [hs.2.2] at this
      rw [abs_sub_comm]; linarith
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · intro t ht0 htF hpt
    have := hle t ⟨ht0, by linarith [hle u ⟨hu, le_rfl, hpu⟩], hpt⟩
    linarith

/-- The maximum of a continuous function on `[0, T]` is attained. -/
lemma exists_max {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, f t ≤ f s := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT)
    (hf.mono Set.Icc_subset_Ici_self)
  exact ⟨s, hs, fun t ht => hmax ht⟩

/-- **The structure of a `±`-cover** of `y` by one path: the cover time `T` (the later first
visit of `±y`, at `σ y`), the path has not gone beyond `y` on the side `σ` before `T`, and `c`
is the deepest point reached on the other side by `T`. -/
lemma cover_struct (h0 : p 0 = 0) (hlip : ∀ s t, 0 ≤ s → s ≤ t → |p t - p s| ≤ t - s)
    {y u v : ℝ} (hy : 0 < y) (hu : 0 ≤ u) (hpu : p u = y) (hv : 0 ≤ v) (hpv : p v = -y) :
    ∃ T σ c s₁, (σ = 1 ∨ σ = -1) ∧ 0 ≤ T ∧ T ≤ max u v ∧ p T = σ * y ∧
      (∀ t ∈ Set.Icc 0 T, σ * p t ≤ y) ∧ y ≤ c ∧ s₁ ∈ Set.Icc 0 T ∧ -σ * p s₁ = c ∧
      (∀ t ∈ Set.Icc 0 T, -σ * p t ≤ c) := by
  have hc := lip_cont hlip
  obtain ⟨Fp, hFp0, hFpu, hpFp, hFpmin⟩ := first_visit hlip hu hpu
  obtain ⟨Fm, hFm0, hFmv, hpFm, hFmmin⟩ := first_visit hlip hv hpv
  -- the path does not pass beyond `σ y` before its first visit
  have hbelow : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ F, 0 ≤ F → p F = σ * y →
      (∀ t, 0 ≤ t → t < F → p t ≠ σ * y) → ∀ t ∈ Set.Icc 0 F, σ * p t ≤ y := by
    intro σ hσ F hF0 hpF hmin t ht
    by_contra hgt
    push Not at hgt
    have htF : t < F := by
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h, hpF] at hgt; rcases hσ with h1 | h1 <;> rw [h1] at hgt <;> linarith
      · exact h
    have hct : ContinuousOn p (Set.Icc 0 t) := hc.mono Set.Icc_subset_Ici_self
    rcases hσ with h1 | h1
    · rw [h1] at hgt hmin
      obtain ⟨t', ht', hpt'⟩ := intermediate_value_Icc ht.1 hct
        (show (1 : ℝ) * y ∈ Set.Icc (p 0) (p t) from ⟨by rw [h0]; linarith, by linarith⟩)
      exact hmin t' ht'.1 (lt_of_le_of_lt ht'.2 htF) hpt'
    · rw [h1] at hgt hmin
      obtain ⟨t', ht', hpt'⟩ := intermediate_value_Icc' ht.1 hct
        (show (-1 : ℝ) * y ∈ Set.Icc (p t) (p 0) from ⟨by linarith, by rw [h0]; linarith⟩)
      exact hmin t' ht'.1 (lt_of_le_of_lt ht'.2 htF) hpt'
  rcases le_total Fm Fp with h | h
  · -- the last first visit is `+y`
    obtain ⟨s₁, hs₁, hmax⟩ := exists_max (f := fun t => -1 * p t) (continuousOn_const.mul hc) hFp0
    refine ⟨Fp, 1, -1 * p s₁, s₁, Or.inl rfl, hFp0, le_trans hFpu (le_max_left u v),
      by rw [hpFp]; ring, hbelow 1 (Or.inl rfl) Fp hFp0 (by rw [hpFp]; ring)
        (fun t h1 h2 h3 => hFpmin t h1 h2 (by rw [h3]; ring)), ?_, hs₁, by ring, ?_⟩
    · have := hmax Fm ⟨hFm0, h⟩
      rw [hpFm] at this; linarith
    · intro t ht; have := hmax t ht; linarith
  · obtain ⟨s₁, hs₁, hmax⟩ := exists_max (f := fun t => 1 * p t) (continuousOn_const.mul hc) hFm0
    refine ⟨Fm, -1, 1 * p s₁, s₁, Or.inr rfl, hFm0, le_trans hFmv (le_max_right u v),
      by rw [hpFm]; ring, hbelow (-1) (Or.inr rfl) Fm hFm0 (by rw [hpFm]; ring)
        (fun t h1 h2 h3 => hFmmin t h1 h2 (by rw [h3]; ring)), ?_, hs₁, by ring, ?_⟩
    · have := hmax Fp ⟨hFp0, h⟩
      rw [hpFp] at this; linarith
    · intro t ht; have := hmax t ht; linarith

/-- **The load is at least the far depth**: `2c ≤ T − y`. -/
lemma load_first (h0 : p 0 = 0) (hlip : ∀ s t, 0 ≤ s → s ≤ t → |p t - p s| ≤ t - s)
    {y T σ c s₁ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpT : p T = σ * y) (hs₁ : s₁ ∈ Set.Icc 0 T)
    (hps₁ : -σ * p s₁ = c) : 2 * c ≤ T - y := by
  have h1 := abs_le.1 (hlip 0 s₁ le_rfl hs₁.1)
  have h2 := abs_le.1 (hlip s₁ T hs₁.1 hs₁.2)
  rw [h0] at h1
  rcases hσ with rfl | rfl
  · rw [hpT] at h2; linarith
  · rw [hpT] at h2; linarith

/-- **The step of the load**: if the path covers `y` (cover time `T`, side `σ`, far depth `c`)
and later covers `z > c` (cover time `T'`, side `σ'`, far depth `c'`), then
`(T − y) + 2c' ≤ T' − z`. -/
lemma load_step (hlip : ∀ s t, 0 ≤ s → s ≤ t → |p t - p s| ≤ t - s)
    {y T σ c z T' σ' c' s₁' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hy0 : 0 ≤ y) (hT0 : 0 ≤ T) (hpT : p T = σ * y) (hside : ∀ t ∈ Set.Icc 0 T, σ * p t ≤ y)
    (hyc : y ≤ c) (hfar : ∀ t ∈ Set.Icc 0 T, -σ * p t ≤ c)
    (hpT' : p T' = σ' * z) (hzc' : z ≤ c') (hs₁' : s₁' ∈ Set.Icc 0 T') (hps₁' : -σ' * p s₁' = c')
    (hcz : c < z) : T - y + 2 * c' ≤ T' - z := by
  -- the far point of the second cover is reached after the first cover
  have hafter : T < s₁' := by
    by_contra hle
    push Not at hle
    have hmem : s₁' ∈ Set.Icc 0 T := ⟨hs₁'.1, hle⟩
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · have := hfar s₁' hmem; linarith
    · have := hside s₁' hmem; linarith
    · have := hside s₁' hmem; linarith
    · have := hfar s₁' hmem; linarith
  have h1 := abs_le.1 (hlip T s₁' hT0 hafter.le)
  have h2 := abs_le.1 (hlip s₁' T' hs₁'.1 hs₁'.2)
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  · rw [hpT] at h1; rw [hpT'] at h2; linarith
  · rw [hpT] at h1; rw [hpT'] at h2; linarith
  · rw [hpT] at h1; rw [hpT'] at h2; linarith
  · rw [hpT] at h1; rw [hpT'] at h2; linarith

end path

/-! ## The potential argument of Kupavskii and Welzl -/

/-- **The ratio of one step.**  `δ L F'^k ≤ L' F^k` when `F' ≤ L' − L`, `L' ≤ ν F`. -/
lemma step_ratio {k : ℕ} {Kk ν L L' F F' : ℝ}
    (hK : ∀ a b : ℝ, 0 < a → a < b → a * (b - a) ^ k * Kk ≤ b ^ (k + 1))
    (hKk : 0 ≤ Kk) (hν : 0 < ν) (hL : 0 < L) (hLL : L < L') (hF' : 0 < F') (hF'L : F' ≤ L' - L)
    (_hF : 0 < F) (hL'F : L' ≤ ν * F) :
    Kk / ν ^ k * L * F' ^ k ≤ L' * F ^ k := by
  have h1 := hK L L' hL hLL
  have hpow : F' ^ k ≤ (L' - L) ^ k := pow_le_pow_left₀ hF'.le hF'L k
  have h2 : L * F' ^ k * Kk ≤ L' ^ (k + 1) := by
    calc L * F' ^ k * Kk ≤ L * (L' - L) ^ k * Kk := by
          apply mul_le_mul_of_nonneg_right _ hKk
          exact mul_le_mul_of_nonneg_left hpow hL.le
      _ ≤ L' ^ (k + 1) := h1
  have h3 : L' ^ (k + 1) ≤ L' * (ν * F) ^ k := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hL'F k) (by linarith)
  have hνk : 0 < ν ^ k := pow_pos hν k
  rw [mul_pow] at h3
  have h4 : Kk * L * F' ^ k ≤ L' * F ^ k * ν ^ k := by
    calc Kk * L * F' ^ k = L * F' ^ k * Kk := by ring
      _ ≤ L' ^ (k + 1) := h2
      _ ≤ L' * (ν ^ k * F ^ k) := h3
      _ = L' * F ^ k * ν ^ k := by ring
  rw [show Kk / ν ^ k * L * F' ^ k = (Kk * L * F' ^ k) / ν ^ k by ring, div_le_iff₀ hνk]
  exact h4

/-- **The potential argument** [Kupavskii2018Lower, §2], on the data it reads: a robot `ρ y`,
a load `ℓ y` and a far depth `c y` for every `y ∈ [1, G]`, with `ℓ y ≤ μ y`, `y ≤ c y ≤ ℓ y`,
and `ℓ y + c z ≤ ℓ z` for two points of the same robot with `c y < z`.  If
`ν^k < K` for some `ν > μ ≥ 1`, then for `G` large no such data exist. -/
theorem potential_core {k : ℕ} {Kk μ ν : ℝ}
    (hK : ∀ a b : ℝ, 0 < a → a < b → a * (b - a) ^ k * Kk ≤ b ^ (k + 1))
    (hμ1 : 1 ≤ μ) (hμν : μ < ν) (hνK : ν ^ k < Kk) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (ρ : ℝ → ℕ) (ℓ c : ℝ → ℝ),
      (∀ y, 1 ≤ y → y ≤ G → ρ y < k ∧ ℓ y ≤ μ * y ∧ y ≤ c y ∧ c y ≤ ℓ y) →
      (∀ y z, 1 ≤ y → y ≤ G → 1 ≤ z → z ≤ G → ρ y = ρ z → c y < z → ℓ y + c z ≤ ℓ z) →
      False := by
  set ε := (ν - μ) / 2 with hε_def
  set η := (ν - μ) / (2 * μ) with hη_def
  have hμ0 : 0 < μ := by linarith
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hη : 0 < η := by rw [hη_def]; apply div_pos <;> linarith
  have hεη : ε + μ * (1 + η) = ν := by rw [hε_def, hη_def]; field_simp; ring
  have hν0 : 0 < ν := by linarith
  set δ := Kk / ν ^ k with hδ_def
  have hδ : 1 < δ := by rw [hδ_def, lt_div_iff₀ (pow_pos hν0 k)]; linarith
  set θ := (1 + η) * μ with hθ_def
  have hθ1 : 1 ≤ θ := by rw [hθ_def]; nlinarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((ε + μ) ^ k / (ε / μ) ^ k) hδ
  refine ⟨θ ^ N, one_le_pow₀ hθ1, ?_⟩
  intro ρ ℓ c hprop hstep
  -- the frontier
  let a : ℕ → ℝ := fun n => Nat.rec 1 (fun _ an => (1 + η) * c an) n
  have ha0 : a 0 = 1 := rfl
  have has : ∀ n, a (n + 1) = (1 + η) * c (a n) := fun n => rfl
  have hrange : ∀ n, n ≤ N → 1 ≤ a n ∧ a n ≤ θ ^ n := by
    intro n
    induction n with
    | zero => intro _; simp [ha0]
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hG : a n ≤ θ ^ N := h2.trans (pow_le_pow_right₀ hθ1 (by omega))
      obtain ⟨-, hlμ, hyc, hcl⟩ := hprop (a n) h1 hG
      rw [has]
      constructor
      · nlinarith
      · rw [pow_succ, hθ_def]
        have : c (a n) ≤ μ * θ ^ n := by nlinarith
        nlinarith
  have hinG : ∀ n, n ≤ N → 1 ≤ a n ∧ a n ≤ θ ^ N := fun n hn =>
    ⟨(hrange n hn).1, (hrange n hn).2.trans (pow_le_pow_right₀ hθ1 hn)⟩
  have hP : ∀ n, n ≤ N → ρ (a n) < k ∧ ℓ (a n) ≤ μ * a n ∧ a n ≤ c (a n) ∧ c (a n) ≤ ℓ (a n) :=
    fun n hn => hprop (a n) (hinG n hn).1 (hinG n hn).2
  have hcmono : ∀ m n, m ≤ n → n ≤ N → c (a m) ≤ c (a n) := by
    intro m n hmn hn
    induction n with
    | zero => have : m = 0 := by omega
              subst this; exact le_rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with h | h
      · rw [h]
      · have := ih (by omega) (by omega)
        have h1 := (hP (n + 1) hn).2.2.1
        have h2 := (hP n (by omega)).2.2.1
        have h3 := (hinG n (by omega)).1
        rw [has] at h1
        nlinarith
  -- the loads
  let L : ℕ → ℕ → ℝ := fun n => Nat.rec
    (fun r => if ρ (a 0) = r then ε + ℓ (a 0) else ε)
    (fun m Lm r => if ρ (a (m + 1)) = r then ε + ℓ (a (m + 1)) else Lm r) n
  have hL0 : ∀ r, L 0 r = if ρ (a 0) = r then ε + ℓ (a 0) else ε := fun r => rfl
  have hLs : ∀ n r, L (n + 1) r = if ρ (a (n + 1)) = r then ε + ℓ (a (n + 1)) else L n r :=
    fun n r => rfl
  have hLinv : ∀ n, n ≤ N → ∀ r, L n r = ε ∨ ∃ m ≤ n, ρ (a m) = r ∧ L n r = ε + ℓ (a m) := by
    intro n
    induction n with
    | zero =>
      intro _ r
      rw [hL0]
      split_ifs with h
      · exact Or.inr ⟨0, le_rfl, h, rfl⟩
      · exact Or.inl rfl
    | succ n ih =>
      intro hn r
      rw [hLs]
      split_ifs with h
      · exact Or.inr ⟨n + 1, le_rfl, h, rfl⟩
      · rcases ih (by omega) r with h1 | ⟨m, hm, hρ, hL⟩
        · exact Or.inl h1
        · exact Or.inr ⟨m, by omega, hρ, hL⟩
  have hLbd : ∀ n, n ≤ N → ∀ r, ε ≤ L n r ∧ L n r ≤ (ε + μ) * c (a n) := by
    intro n hn r
    have hc1 : 1 ≤ c (a n) := le_trans (hinG n hn).1 (hP n hn).2.2.1
    rcases hLinv n hn r with h | ⟨m, hm, -, h⟩
    · rw [h]; constructor
      · exact le_rfl
      · nlinarith
    · obtain ⟨-, hlμ, hyc, hcl⟩ := hP m (by omega)
      have h1 := (hinG m (by omega)).1
      have hcm := hcmono m n hm hn
      rw [h]
      constructor
      · linarith
      · nlinarith
  -- the potential
  let Φ : ℕ → ℝ := fun n => (∏ r ∈ Finset.range k, L n r) / c (a n) ^ k
  have hc_pos : ∀ n, n ≤ N → 0 < c (a n) := fun n hn => by
    linarith [(hP n hn).2.2.1, (hinG n hn).1]
  have hprod_pos : ∀ n, n ≤ N → 0 < ∏ r ∈ Finset.range k, L n r := fun n hn =>
    Finset.prod_pos (fun r _ => lt_of_lt_of_le hε (hLbd n hn r).1)
  have hupper : ∀ n, n ≤ N → Φ n ≤ (ε + μ) ^ k := by
    intro n hn
    have hcpos := hc_pos n hn
    show (∏ r ∈ Finset.range k, L n r) / c (a n) ^ k ≤ _
    rw [div_le_iff₀ (pow_pos hcpos k)]
    calc ∏ r ∈ Finset.range k, L n r ≤ ∏ _r ∈ Finset.range k, (ε + μ) * c (a n) :=
          Finset.prod_le_prod₀ (fun r _ => by linarith [(hLbd n hn r).1])
            (fun r _ => (hLbd n hn r).2)
      _ = (ε + μ) ^ k * c (a n) ^ k := by
          rw [Finset.prod_const, Finset.card_range, mul_pow]
  have hlower0 : (ε / μ) ^ k ≤ Φ 0 := by
    have hcpos := hc_pos 0 (Nat.zero_le _)
    have hc0 : c (a 0) ≤ μ := by
      have := hP 0 (Nat.zero_le _); rw [ha0] at this ⊢; linarith [this.2.1, this.2.2.2]
    show (ε / μ) ^ k ≤ (∏ r ∈ Finset.range k, L 0 r) / c (a 0) ^ k
    rw [le_div_iff₀ (pow_pos hcpos k), div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hμ0 k)]
    have h1 : ε ^ k ≤ ∏ r ∈ Finset.range k, L 0 r := by
      calc ε ^ k = ∏ _r ∈ Finset.range k, ε := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hε.le) (fun r _ => (hLbd 0 (Nat.zero_le _) r).1)
    have h2 : c (a 0) ^ k ≤ μ ^ k := pow_le_pow_left₀ hcpos.le hc0 k
    have h3 : 0 ≤ ε ^ k := pow_nonneg hε.le k
    have h4 : 0 ≤ ∏ r ∈ Finset.range k, L 0 r := (hprod_pos 0 (Nat.zero_le _)).le
    calc ε ^ k * c (a 0) ^ k ≤ ε ^ k * μ ^ k := mul_le_mul_of_nonneg_left h2 h3
      _ ≤ (∏ r ∈ Finset.range k, L 0 r) * μ ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hμ0.le k)
  have hstepΦ : ∀ n, n + 1 ≤ N → δ * Φ n ≤ Φ (n + 1) := by
    intro n hn
    set r := ρ (a (n + 1)) with hr
    have hrk : r < k := (hP (n + 1) hn).1
    set Lold := L n r
    set L' := L (n + 1) r
    have hL' : L' = ε + ℓ (a (n + 1)) := by
      show L (n + 1) r = _; rw [hLs, ite_eq_left rfl]
    have hsame : ∀ r', r' ≠ r → L (n + 1) r' = L n r' := by
      intro r' hr'
      rw [hLs, ite_eq_right (fun h => hr' h.symm)]
    have hLold : 0 < Lold := lt_of_lt_of_le hε (hLbd n (by omega) r).1
    have hF := hc_pos n (by omega)
    have hF' := hc_pos (n + 1) hn
    obtain ⟨-, hlμ', hyc', hcl'⟩ := hP (n + 1) hn
    -- the load grows by at least the new frontier
    have hgrow : Lold + c (a (n + 1)) ≤ L' := by
      rw [hL']
      rcases hLinv n (by omega) r with h | ⟨m, hm, hρm, hLm⟩
      · show L n r + _ ≤ _
        rw [h]; linarith
      · show L n r + _ ≤ _
        rw [hLm]
        have hcm := hcmono m n hm (by omega)
        have hlt : c (a m) < a (n + 1) := by
          rw [has]
          have := hF
          nlinarith
        have := hstep (a m) (a (n + 1)) (hinG m (by omega)).1 (hinG m (by omega)).2
          (hinG (n + 1) hn).1 (hinG (n + 1) hn).2 hρm (by linarith)
        linarith
    have hL'ν : L' ≤ ν * c (a n) := by
      rw [hL', has] at *
      rw [← hεη]
      have hc1 : 1 ≤ c (a n) := by linarith [(hP n (by omega)).2.2.1, (hinG n (by omega)).1]
      nlinarith
    have hrat := step_ratio hK (by linarith [pow_pos hν0 k]) hν0 hLold (by linarith) hF' (by linarith) hF hL'ν
    -- the products
    have hupd : (∏ i ∈ Finset.range k, L (n + 1) i) * Lold =
        (∏ i ∈ Finset.range k, L n i) * L' := by
      classical
      have hmem : r ∈ Finset.range k := Finset.mem_range.2 hrk
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ (fun i => L n i) hmem]
      have : ∏ i ∈ (Finset.range k).erase r, L (n + 1) i =
          ∏ i ∈ (Finset.range k).erase r, L n i :=
        Finset.prod_congr rfl (fun i hi => hsame i (Finset.mem_erase.1 hi).1)
      rw [this]
      ring
    have hP0 := hprod_pos n (by omega)
    have hP1 := hprod_pos (n + 1) hn
    have hδ' : δ = Kk / ν ^ k := rfl
    have hkey : δ * Lold * c (a (n + 1)) ^ k ≤ L' * c (a n) ^ k := by rw [hδ']; exact hrat
    have hPn : (∏ i ∈ Finset.range k, L (n + 1) i) =
        (∏ i ∈ Finset.range k, L n i) * L' / Lold := by
      rw [← hupd]; field_simp
    show δ * ((∏ r ∈ Finset.range k, L n r) / c (a n) ^ k) ≤
      (∏ r ∈ Finset.range k, L (n + 1) r) / c (a (n + 1)) ^ k
    rw [hPn, div_div, le_div_iff₀ (mul_pos hLold (pow_pos hF' k))]
    have hFk : 0 < c (a n) ^ k := pow_pos hF k
    calc δ * ((∏ r ∈ Finset.range k, L n r) / c (a n) ^ k) * (Lold * c (a (n + 1)) ^ k)
        = ((∏ r ∈ Finset.range k, L n r) / c (a n) ^ k) * (δ * Lold * c (a (n + 1)) ^ k) := by
          ring
      _ ≤ ((∏ r ∈ Finset.range k, L n r) / c (a n) ^ k) * (L' * c (a n) ^ k) :=
          mul_le_mul_of_nonneg_left hkey (div_nonneg hP0.le hFk.le)
      _ = (∏ r ∈ Finset.range k, L n r) * L' := by field_simp
  have hlowN : ∀ n, n ≤ N → δ ^ n * (ε / μ) ^ k ≤ Φ n := by
    intro n
    induction n with
    | zero => intro _; simpa using hlower0
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstepΦ n hn
      rw [pow_succ]
      have hδ0 : 0 ≤ δ := by linarith
      nlinarith
  have hfin := (hlowN N le_rfl).trans (hupper N le_rfl)
  have hεμ : 0 < (ε / μ) ^ k := pow_pos (div_pos hε hμ0) k
  rw [div_lt_iff₀ hεμ] at hN
  linarith

/-! ## Three robots: the pure lower bound -/

/-- `27 b⁴ − 256 a (b − a)³ = (4a − b)² ((4a − 5b)² + 2b²) ≥ 0`: the maximum of `a(b−a)³` is
at `a = b/4` (Kupavskii–Welzl, Lemma 4 at `k = 3`, `s = 1`). -/
lemma amgm_three (a b : ℝ) (_ha : 0 < a) (_hab : a < b) :
    a * (b - a) ^ 3 * (256 / 27) ≤ b ^ (3 + 1) := by
  have hid : 27 * b ^ 4 - 256 * (a * (b - a) ^ 3) =
      (4 * a - b) ^ 2 * ((4 * a - 5 * b) ^ 2 + 2 * b ^ 2) := by ring
  have hnn : 0 ≤ (4 * a - b) ^ 2 * ((4 * a - 5 * b) ^ 2 + 2 * b ^ 2) := by positivity
  nlinarith

/-- **Three robots, one `±`-cover** [Kupavskii2018Lower, Theorem 3 at `k = 3`, `s = 1`]: if
`3 ≤ λ < (8/3)·4^{1/3} + 1`, no three `1`-Lipschitz paths of the line from the origin can,
for every `y ∈ [1, G]`, have one path reach both `y` and `−y` by the time `λ y`. -/
theorem pure_three {lam : ℝ} (hl3 : 3 ≤ lam) (hlT : lam < CrashLine.T3) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ p : ℕ → ℝ → ℝ, (∀ r, p r 0 = 0) →
      (∀ r s t, 0 ≤ s → s ≤ t → |p r t - p r s| ≤ t - s) →
      (∀ y, 1 ≤ y → y ≤ G → ∃ r < 3, (∃ u, 0 ≤ u ∧ u ≤ lam * y ∧ p r u = y) ∧
        (∃ v, 0 ≤ v ∧ v ≤ lam * y ∧ p r v = -y)) → False := by
  set μ := (lam - 1) / 2 with hμ_def
  have hμ1 : 1 ≤ μ := by rw [hμ_def]; linarith
  have hq := CrashLine.q3_gt_one
  have hq3 := CrashLine.q3_cube
  have hμq : μ < 4 / 3 * CrashLine.q3 := by
    rw [hμ_def]; unfold CrashLine.T3 at hlT; linarith
  set ν := (μ + 4 / 3 * CrashLine.q3) / 2 with hν_def
  have hμν : μ < ν := by rw [hν_def]; linarith
  have hνq : ν < 4 / 3 * CrashLine.q3 := by rw [hν_def]; linarith
  have hνK : ν ^ 3 < 256 / 27 := by
    have h := pow_lt_pow_left₀ hνq (by linarith) (by norm_num : (3 : ℕ) ≠ 0)
    have : (4 / 3 * CrashLine.q3) ^ 3 = 256 / 27 := by rw [mul_pow, hq3]; norm_num
    linarith
  obtain ⟨G, hG1, hcore⟩ := potential_core (k := 3) amgm_three hμ1 hμν hνK
  refine ⟨G, hG1, ?_⟩
  intro p h0 hlip hcov
  have hch : ∀ y : ℝ, ∃ (r : ℕ) (T σ c s₁ : ℝ), 1 ≤ y → y ≤ G →
      r < 3 ∧ (σ = 1 ∨ σ = -1) ∧ 0 ≤ T ∧ T ≤ lam * y ∧ p r T = σ * y ∧
      (∀ t ∈ Set.Icc 0 T, σ * p r t ≤ y) ∧ y ≤ c ∧ s₁ ∈ Set.Icc 0 T ∧ -σ * p r s₁ = c ∧
      (∀ t ∈ Set.Icc 0 T, -σ * p r t ≤ c) := by
    intro y
    by_cases hy : 1 ≤ y ∧ y ≤ G
    · obtain ⟨r, hr, ⟨u, hu0, hul, hpu⟩, ⟨v, hv0, hvl, hpv⟩⟩ := hcov y hy.1 hy.2
      obtain ⟨T, σ, c, s₁, hσ, hT0, hTuv, hpT, hside, hyc, hs₁, hps₁, hfar⟩ :=
        cover_struct (h0 r) (hlip r) (by linarith) hu0 hpu hv0 hpv
      exact ⟨r, T, σ, c, s₁, fun _ _ => ⟨hr, hσ, hT0, hTuv.trans (max_le hul hvl), hpT, hside,
        hyc, hs₁, hps₁, hfar⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hy⟩
  choose ρ T σ c s₁ hspec using hch
  apply hcore ρ (fun y => (T y - y) / 2) c
  · intro y h1 h2
    obtain ⟨hr, hσ, -, hTl, hpT, -, hyc, hs₁, hps₁, -⟩ := hspec y h1 h2
    have hlf := load_first (h0 (ρ y)) (hlip (ρ y)) hσ hpT hs₁ hps₁
    refine ⟨hr, ?_, hyc, by linarith⟩
    rw [hμ_def]; nlinarith
  · intro y z hy1 hyG hz1 hzG hρ hcz
    obtain ⟨-, hσ, hT0, -, hpT, hside, hyc, -, -, hfar⟩ := hspec y hy1 hyG
    obtain ⟨-, hσ', -, -, hpT', -, hzc', hs₁', hps₁', -⟩ := hspec z hz1 hzG
    rw [← hρ] at hpT' hps₁'
    have := load_step (hlip (ρ y)) hσ hσ' (by linarith) hT0 hpT hside hyc hfar hpT' hzc' hs₁'
      hps₁' hcz
    linarith

/-! ## The common trajectories of a team -/

/-- **Following the reference run, for a team.**  The robots of the run `γ` follow the
reference run `γ'` until a robot of `nf` (one that has not crashed) reaches `P`, or a
robot of the reference run reaches `P'` (not before the time `H`).  If a robot of `nf`
reaches `P` by the time `t < H`, so does a robot of `nf` on the reference run. -/
lemma follow_team {k : ℕ} {γ γ' : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {nf : Fin k → Prop}
    {P P' : EuclideanSpace ℝ (Fin 2)} {t H : ℝ}
    (hlip : ∀ i s u, 0 ≤ s → s ≤ u → dist (γ i s) (γ i u) ≤ u - s)
    (hlip' : ∀ i s u, 0 ≤ s → s ≤ u → dist (γ' i s) (γ' i u) ≤ u - s)
    (h0 : ∀ i, γ i 0 = 0) (h0' : ∀ i, γ' i 0 = 0) (hP : P ≠ 0)
    (hP' : dist (0 : EuclideanSpace ℝ (Fin 2)) P' = H) (ht0 : 0 ≤ t) (htH : t < H)
    (hsol : ∃ i, nf i ∧ γ i t = P)
    (hagree : ∀ s, 0 ≤ s → ∀ i, γ i s ≠ γ' i s →
      ∃ j s', 0 ≤ s' ∧ s' ≤ s ∧ ((nf j ∧ γ j s' = P) ∨ γ' j s' = P')) :
    ∃ i, nf i ∧ ∃ e, 0 ≤ e ∧ e ≤ t ∧ γ' i e = P := by
  set S : Set ℝ := {s | 0 ≤ s ∧ s ≤ t ∧ ∃ j, nf j ∧ γ j s = P} with hS
  have hSeq : S = ⋃ j ∈ {j | nf j}, (Set.Icc 0 t ∩ γ j ⁻¹' {P}) := by
    ext s
    simp only [hS, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc,
      Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨h1, h2, j, hj, hγ⟩; exact ⟨j, hj, ⟨h1, h2⟩, hγ⟩
    · rintro ⟨j, hj, ⟨h1, h2⟩, hγ⟩; exact ⟨h1, h2, j, hj, hγ⟩
  have hclosed : IsClosed S := by
    rw [hSeq]
    apply Set.Finite.isClosed_biUnion (Set.toFinite _)
    intro j _
    exact ((MobilityMatters.Techniques.Search.Star.continuousOn_of_lip (hlip j)).mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  obtain ⟨i₁, hi₁, hγt⟩ := hsol
  have hne : S.Nonempty := ⟨t, ht0, le_rfl, i₁, hi₁, hγt⟩
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  have hle : ∀ s ∈ S, sInf S ≤ s := fun s hs => csInf_le hbdd hs
  obtain ⟨he0, het, i₀, hnf, hγe⟩ := hclosed.csInf_mem hne hbdd
  set e := sInf S with he
  have hpos : 0 < e := by
    rcases eq_or_lt_of_le he0 with h | h
    · exfalso; apply hP; rw [← hγe, ← h, h0]
    · exact h
  have hsame : ∀ s, 0 ≤ s → s < e → ∀ i, γ i s = γ' i s := by
    intro s hs hse i
    by_contra hne'
    obtain ⟨j, s', hs'0, hs's, hcase⟩ := hagree s hs i hne'
    rcases hcase with ⟨hj, h⟩ | h
    · have := hle s' ⟨hs'0, by linarith, j, hj, h⟩
      linarith
    · have := hlip' j 0 s' le_rfl hs'0
      rw [h0', h, hP'] at this
      linarith
  refine ⟨i₀, hnf, e, he0, het, ?_⟩
  apply dist_le_zero.1
  apply le_of_forall_pos_le_add
  intro δ hδ
  set s := max 0 (e - δ / 2) with hs_def
  have hs0 : 0 ≤ s := le_max_left _ _
  have hse : s < e := max_lt hpos (by linarith)
  have hes : e - s ≤ δ / 2 := by have := le_max_right 0 (e - δ / 2); linarith
  have h1 := hlip' i₀ s e hs0 hse.le
  have h2 := hlip i₀ s e hs0 hse.le
  rw [hγe] at h2
  have h3 := dist_triangle (γ' i₀ e) (γ' i₀ s) P
  rw [dist_comm] at h1
  rw [hsame s hs0 hse i₀] at h2
  linarith

/-- The distance from the origin to the point `(x, 0)` of the line is `|x|`.  Used in `reach_on_ref` (target distance and the reference target), and in `ByzantineLower` and `EvacuationRows.CrashLineLower` (as `CrashLower.dist_zero_line`). -/
lemma dist_zero_line (x : ℝ) : dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[x, 0] = |x| := by
  rw [zero_eq_linePoint, dist_line]
  simp

end

end MobilityMatters.Survey.LinearSearch.CrashLower

namespace MobilityMatters.Survey.LinearSearch.ByzantineLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Search
open MobilityMatters.Survey.LinearSearch

noncomputable section

/-! ## The pigeonhole step, for any model -/

/-- **Three reference paths that reach every point twice** (two distinct robots, so one outside
any faulty set of size one) bound the ratio from below by `(8/3)·4^{1/3} + 1`. -/
theorem T3_le_of_reach {k : ℕ} (hk : k = 3) {T : ℝ}
    (href : ∀ R G : ℝ, T ≤ R → 0 ≤ R → 1 ≤ G → ∃ γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ j, γ j 0 = 0) ∧ (∀ j s t, 0 ≤ s → s ≤ t → dist (γ j s) (γ j t) ≤ t - s) ∧
      ∀ x : ℝ, 1 ≤ |x| → |x| ≤ G → ∀ F : Finset ℕ, F.card ≤ 1 →
        ∃ i : Fin k, i.val ∉ F ∧ ∃ e, 0 ≤ e ∧ e ≤ R * |x| ∧ γ i e = !₂[x, 0]) :
    CrashLine.T3 ≤ T := by
  by_contra hlt
  push Not at hlt
  set lam := max T 3 with hlam_def
  have hT3 : 3 < CrashLine.T3 := by
    have := CrashLine.q3_gt_one; unfold CrashLine.T3; linarith
  obtain ⟨G, hG1, hpure⟩ := CrashLower.pure_three (le_max_right _ _) (max_lt hlt hT3)
  have hl0 : 0 ≤ lam := le_trans (by norm_num) (le_max_right _ _)
  obtain ⟨γ, hstart, hspeed, hreach⟩ := href lam G (le_max_left _ _) hl0 hG1
  let p : ℕ → ℝ → ℝ := fun r t => if h : r < k then (γ ⟨r, h⟩ t) 0 else 0
  have hp : ∀ (j : Fin k) t, p j.val t = (γ j t) 0 := by
    intro j t; simp [p, j.isLt]
  apply hpure p
  · intro r
    by_cases h : r < k
    · show (if h : r < k then _ else _) = _
      rw [dite_eq_left h, hstart ⟨r, h⟩]
      rfl
    · show (if h : r < k then _ else _) = _
      rw [dite_eq_right h]
  · intro r s t hs hst
    by_cases h : r < k
    · rw [hp ⟨r, h⟩ t, hp ⟨r, h⟩ s]
      have h1 := Proofs.coord_dist_le (γ ⟨r, h⟩ t) (γ ⟨r, h⟩ s)
      have h2 := hspeed ⟨r, h⟩ s t hs hst
      rw [Real.dist_eq, dist_comm] at h1
      linarith
    · show |(if h : r < k then _ else _) - (if h : r < k then _ else _)| ≤ _
      rw [dite_eq_right h, dite_eq_right h]
      simp; linarith
  · intro y hy1 hyG
    have hy0 : 0 < y := by linarith
    have habs : |y| = y := abs_of_pos hy0
    have habs' : |-y| = y := by rw [abs_neg, habs]
    obtain ⟨a, -, e₁, he₁, he₁R, ha⟩ := hreach y (by rw [habs]; exact hy1) (by rw [habs]; exact hyG)
      ∅ (by simp)
    obtain ⟨b, hb, e₂, he₂, he₂R, hb'⟩ := hreach y (by rw [habs]; exact hy1)
      (by rw [habs]; exact hyG) {a.val} (by simp)
    obtain ⟨c, -, e₃, he₃, he₃R, hc⟩ := hreach (-y) (by rw [habs']; exact hy1)
      (by rw [habs']; exact hyG) ∅ (by simp)
    obtain ⟨d, hd, e₄, he₄, he₄R, hd'⟩ := hreach (-y) (by rw [habs']; exact hy1)
      (by rw [habs']; exact hyG) {c.val} (by simp)
    rw [habs] at he₁R he₂R
    rw [habs'] at he₃R he₄R
    have hab : b.val ≠ a.val := by simpa using hb
    have hcd : d.val ≠ c.val := by simpa using hd
    have hcoord : ∀ (j : Fin k) (e x : ℝ), γ j e = !₂[x, 0] → p j.val e = x := by
      intro j e x h
      rw [hp j e, h]
      simp
    have ha3 : a.val < 3 := by have := a.isLt; omega
    have hb3 : b.val < 3 := by have := b.isLt; omega
    have hc3 : c.val < 3 := by have := c.isLt; omega
    have hd3 : d.val < 3 := by have := d.isLt; omega
    have hpig : a.val = c.val ∨ a.val = d.val ∨ b.val = c.val ∨ b.val = d.val := by omega
    rcases hpig with h | h | h | h
    · refine ⟨a.val, ha3, ⟨e₁, he₁, he₁R, hcoord a e₁ y ha⟩, ⟨e₃, he₃, he₃R, ?_⟩⟩
      rw [h]; exact hcoord c e₃ (-y) hc
    · refine ⟨a.val, ha3, ⟨e₁, he₁, he₁R, hcoord a e₁ y ha⟩, ⟨e₄, he₄, he₄R, ?_⟩⟩
      rw [h]; exact hcoord d e₄ (-y) hd'
    · refine ⟨b.val, hb3, ⟨e₂, he₂, he₂R, hcoord b e₂ y hb'⟩, ⟨e₃, he₃, he₃R, ?_⟩⟩
      rw [h]; exact hcoord c e₃ (-y) hc
    · refine ⟨b.val, hb3, ⟨e₂, he₂, he₂R, hcoord b e₂ y hb'⟩, ⟨e₄, he₄, he₄R, ?_⟩⟩
      rw [h]; exact hcoord d e₄ (-y) hd'

/-- `(8/3)·4^{1/3} + 1 ≥ 5.232` (`4^{1/3} ≥ 1.587`, since `1.587³ < 4`). -/
theorem T3_ge_5232 : (5232 : ℝ) / 1000 ≤ CrashLine.T3 := by
  have hq := CrashLine.q3_gt_one
  have hq3 := CrashLine.q3_cube
  unfold CrashLine.T3
  by_contra h
  push Not at h
  have hlt : CrashLine.q3 < 1587 / 1000 := by linarith
  have : CrashLine.q3 ^ 3 < (1587 / 1000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
  rw [hq3] at this
  norm_num at this

/-- **The rounded constant of the row**: `5.22 ≤ (8/3)·4^{1/3} + 1`, weakened from `T3_ge_5232`. Used in `obligation_lb_Kupavskii2018Lower_line_byzantine_0` to turn `CrashLine.T3 ≤ alg.1.T` (from `T3_le_T`) into the stated bound `5.22 ≤ T`. -/
theorem T3_ge_522 : (522 : ℝ) / 100 ≤ CrashLine.T3 :=
  le_trans (by norm_num) T3_ge_5232

end

end MobilityMatters.Survey.LinearSearch.ByzantineLower
