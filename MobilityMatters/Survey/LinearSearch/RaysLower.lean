module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.LinearSearch.Rays
public import MobilityMatters.Techniques.Search.Star

@[expose] public section

/-!
# One robot on `m` rays: the lower bound `1 + 2 m^m/(m−1)^{m−1}` [BaezaYates1993Searching]

[BaezaYates1993Searching, Theorem 2.3] (Gal's theorem): no deterministic strategy for one
robot on `m ≥ 2` rays, the target at an unknown distance `≥ 1` on an unknown ray, has a
competitive ratio below `1 + 2 m^m/(m−1)^{m−1}`.  With the cyclic strategy of `Rays.lean`
this is the optimality of the variant.

The proof does not normalise the strategy (no reduction to cyclic, monotone strategies).

1. **The common trajectory.**  Take a reference instance whose target is so far away
   (distance `H`) that the robot cannot reach it for a long time.  The robot of any other
   instance with the same shape follows the reference trajectory `g` until it finds its own
   target (the communication condition `CommOk`), so `g` passes through every point at
   distance `D ≤ G` of every ray by the time `R·D`, where `R` is the claimed ratio
   (`follow`).
2. **The crossing lemma.**  A path of the star that goes from one ray to another passes
   through the junction (`crossing`; the intermediate value theorem for the function
   `sep`, positive on one ray and negative on the others; both in the shared module
   `Techniques/Search/Star.lean`, hub task 447, re-exported here).
3. **Probes and a potential.**  Put probes at the depths `β^j` (`j ≤ J`) of every ray and fix
   a time `F i j` at which `g` stands on the probe `j` of ray `i`.  At an instant `t` at which
   the robot is at the junction, `Ê_i(t)` is the deepest probe of ray `i` already reached
   (`1/β` if none).  The next probe of ray `i` is reached after `t`, at distance `β Ê_i`, so
   `t ≤ 2c Ê_i` with `c = (R−1)β/2` (`constraint`).  Between two consecutive junction
   instants `t < t'` of the construction (`step`) only one ray `r` gets new probes, and
   `t' ≥ t + 2X` with `X = Ê_r(t')`.  The potential `Ψ(t) = (t/2)^m / ∏ Ê_i(t)` is at most
   `c^m`, and every step multiplies it by at least `K/c`, where
   `K = m^m/(m−1)^{m−1} = min_{y>0} (1+y)^m / y` (Bernoulli, `galK_bernoulli`).  When
   `c < K` there are too many steps.
At each generated variant used here, the migrated helper statements over
parts are definitionally equal to the reference-engine statements. Generated
survey row statements and their statuses are unchanged.
-/

namespace MobilityMatters.Survey.LinearSearch.RaysLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Search
open MobilityMatters.Survey.LinearSearch.Rays

noncomputable section

/-! ## The constant `K = m^m/(m−1)^{m−1}` -/

/-- `K = α^m/(α − 1)`, `α = m/(m−1)`: the survey's `m^m/(m−1)^{m−1}` (`expansion_ratio`). -/
def galK (m : ℕ) : ℝ := expansion m ^ m / (expansion m - 1)

/-- For `m ≥ 2`, `K = α^m (m−1)` with `α = m/(m−1)`, using `α − 1 = 1/(m−1)`. -/
lemma galK_eq {m : ℕ} (hm : 2 ≤ m) : galK m = expansion m ^ m * ((m : ℝ) - 1) := by
  unfold galK
  rw [expansion_sub_one hm]
  have : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  field_simp

/-- **Bernoulli**: `K y ≤ (1 + y)^m` for `y ≥ 0`, that is `min (1+y)^m / y = K`. -/
lemma galK_bernoulli {m : ℕ} (hm : 2 ≤ m) {y : ℝ} (hy : 0 ≤ y) :
    galK m * y ≤ (1 + y) ^ m := by
  have hα := expansion_gt_one hm
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm10 : (m : ℝ) - 1 ≠ 0 := by linarith
  set α := expansion m with hα_def
  set a := (1 + y) / α - 1 with ha_def
  have ha : -2 ≤ a := by
    have : 0 ≤ (1 + y) / α := div_nonneg (by linarith) (by linarith)
    linarith
  have hb := one_add_mul_le_pow ha m
  have h1 : 1 + a = (1 + y) / α := by rw [ha_def]; ring
  rw [h1, div_pow] at hb
  have hαm : 0 < α ^ m := pow_pos (by linarith) m
  rw [le_div_iff₀ hαm] at hb
  have hmα : (m : ℝ) / α = (m : ℝ) - 1 := by
    rw [hα_def, expansion]; field_simp
  have hkey : 1 + (m : ℝ) * a = ((m : ℝ) - 1) * y := by
    have : (m : ℝ) * a = (m / α) * (1 + y) - m := by
      rw [ha_def]; field_simp
    rw [this, hmα]; ring
  rw [hkey] at hb
  rw [galK_eq hm]
  calc α ^ m * ((m : ℝ) - 1) * y = ((m : ℝ) - 1) * y * α ^ m := by ring
    _ ≤ (1 + y) ^ m := hb

/-- For `m ≥ 2`, `K ≥ m`: since `α (m−1) = m` and `α^{m−1} ≥ 1`. -/
lemma galK_ge {m : ℕ} (hm : 2 ≤ m) : (m : ℝ) ≤ galK m := by
  have hα := expansion_gt_one hm
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hprod : expansion m * ((m : ℝ) - 1) = m := by
    have : (m : ℝ) - 1 ≠ 0 := by linarith
    rw [expansion]; field_simp
  rw [galK_eq hm]
  have hpow : expansion m ^ m = expansion m ^ (m - 1) * expansion m := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [hpow, mul_assoc, hprod]
  have : 1 ≤ expansion m ^ (m - 1) := one_le_pow₀ hα.le
  nlinarith

/-- The survey's ratio is `1 + 2K`. -/
lemma rayRatio_eq_galK {m : ℕ} (hm : 2 ≤ m) : rayRatio m = 1 + 2 * galK m := by
  rw [rayRatio_eq hm, galK, mul_div_assoc]

/-! ## The separating function of a ray, continuity and the crossing lemma

These names remain available for existing clients. The crash and moving-target
proofs now use the shared lemmas in `Techniques/Search/Star.lean` directly. -/
export MobilityMatters.Techniques.Search.Star (kap kap' kap_lt_one kap_lt_kap' kap'_lt_one cos_dich
  cos_other sep sep_continuous norm_rayPoint sep_rayPoint sep_self sep_zero eq_zero_of_sep
  sep_other_neg sep_self_pos rayPoint_ne rayPoint_ne_zero continuousOn_of_lip crossing)


/-! ## The probes -/

/-- `lev J F i t`: one more than the deepest probe `j ≤ J` of ray `i` reached by the time `t`
(according to the chosen hitting times `F`), and `0` if none is. -/
def lev (J : ℕ) (F : ℕ → ℕ → ℝ) (i : ℕ) (t : ℝ) : ℕ :=
  (Finset.range (J + 1)).sup (fun j => if F i j ≤ t then j + 1 else 0)

/-- If probe `j ≤ J` of ray `i` is reached by the time `t` (`F i j ≤ t`), then `lev J F i t ≥ j + 1`. -/
lemma le_lev {J : ℕ} {F : ℕ → ℕ → ℝ} {i j : ℕ} {t : ℝ} (hj : j ≤ J) (hF : F i j ≤ t) :
    j + 1 ≤ lev J F i t := by
  have h := Finset.le_sup (f := fun j => if F i j ≤ t then j + 1 else 0)
    (Finset.mem_range.2 (show j < J + 1 by omega))
  simp only [hF, ↓reduceIte] at h
  exact h

/-- Contrapositive of `le_lev`: if `j ≤ J` and `lev J F i t ≤ j`, then probe `j` of ray `i` is reached strictly after `t` (`t < F i j`). -/
lemma lt_F_of_lev_le {J : ℕ} {F : ℕ → ℕ → ℝ} {i j : ℕ} {t : ℝ} (hj : j ≤ J)
    (hl : lev J F i t ≤ j) : t < F i j := by
  by_contra h
  push Not at h
  have := le_lev hj h
  omega

/-- If `lev J F i t > 0`, the probe `lev − 1` of ray `i` is a valid probe index (`≤ J`) and is reached by the time `t` (`F i (lev − 1) ≤ t`). -/
lemma lev_spec {J : ℕ} {F : ℕ → ℕ → ℝ} {i : ℕ} {t : ℝ} (hpos : 0 < lev J F i t) :
    F i (lev J F i t - 1) ≤ t ∧ lev J F i t - 1 ≤ J := by
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup (Finset.range (J + 1))
    ⟨0, Finset.mem_range.2 (by omega)⟩ (fun j => if F i j ≤ t then j + 1 else 0)
  have hl : lev J F i t = if F i j ≤ t then j + 1 else 0 := heq
  have hj' : j ≤ J := by have := Finset.mem_range.1 hj; omega
  by_cases hF : F i j ≤ t
  · simp only [hF, ↓reduceIte] at hl
    rw [hl, Nat.add_sub_cancel]
    exact ⟨hF, hj'⟩
  · simp only [hF, ↓reduceIte] at hl
    omega

/-- `lev J F i` is monotone in the time: `t ≤ t'` implies `lev J F i t ≤ lev J F i t'`. -/
lemma lev_mono {J : ℕ} {F : ℕ → ℕ → ℝ} {i : ℕ} {t t' : ℝ} (h : t ≤ t') :
    lev J F i t ≤ lev J F i t' := by
  apply Finset.sup_mono_fun
  intro j _
  by_cases hF : F i j ≤ t
  · simp only [hF, hF.trans h, ↓reduceIte, le_refl]
  · simp only [hF, ↓reduceIte]; exact Nat.zero_le _

/-- The data of the probe argument: a `1`-Lipschitz path of the star from the junction, and a
time `F i j` at which it stands on the probe `j ≤ J` of ray `i < m`, at depth `β^j`, within the
ratio `R`. -/
structure Probes (m J : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin 2)) (β R : ℝ)
    (F : ℕ → ℕ → ℝ) : Prop where
  hm : 2 ≤ m
  hβ : 1 < β
  g0 : g 0 = 0
  lip : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s
  star : ∀ t, 0 ≤ t → g t ∈ starPlane m
  hit : ∀ i < m, ∀ j ≤ J, 0 ≤ F i j ∧ F i j ≤ R * β ^ j ∧ g (F i j) = rayPoint m i (β ^ j)

section probes

variable {m J : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin 2)} {β R : ℝ} {F : ℕ → ℕ → ℝ}

/-- From the junction to a point at depth `a` takes the time `a`. -/
lemma Probes.depth_from (P : Probes m J g β R F) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    {i : ℕ} {a : ℝ} (ha : 0 ≤ a) (hgt : g t = 0) (hgu : g u = rayPoint m i a) :
    a ≤ u - t := by
  have h := P.lip t u ht htu
  rw [hgt, hgu, dist_comm, dist_rayPoint_zero, abs_of_nonneg ha] at h
  exact h

/-- From a point at depth `a` to the junction takes the time `a`. -/
lemma Probes.depth_to (P : Probes m J g β R F) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    {i : ℕ} {a : ℝ} (ha : 0 ≤ a) (hgt : g t = rayPoint m i a) (hgu : g u = 0) :
    a ≤ u - t := by
  have h := P.lip t u ht htu
  rw [hgt, hgu, dist_rayPoint_zero, abs_of_nonneg ha] at h
  exact h

/-- Every probe time is at least the probe depth: for `i < m`, `j ≤ J`, `β^j ≤ F i j`, because the path is `1`-Lipschitz and starts at the junction. -/
lemma Probes.F_ge (P : Probes m J g β R F) {i j : ℕ} (hi : i < m) (hj : j ≤ J) :
    β ^ j ≤ F i j := by
  obtain ⟨h0, -, hg⟩ := P.hit i hi j hj
  have := P.depth_from le_rfl h0 (pow_nonneg (by linarith [P.hβ]) j) P.g0 hg
  linarith

/-- At time `0` no probe of a ray `i < m` has been reached: `lev J F i 0 = 0`, since every probe time is at least `β^j > 0`. -/
lemma Probes.lev_zero (P : Probes m J g β R F) {i : ℕ} (hi : i < m) : lev J F i 0 = 0 := by
  by_contra h
  obtain ⟨hF, hj⟩ := lev_spec (Nat.pos_of_ne_zero h)
  have := P.F_ge hi hj
  have : 0 < β ^ (lev J F i 0 - 1) := pow_pos (by linarith [P.hβ]) _
  linarith

/-- **The constraint at the junction**: the next probe of ray `i` is reached after `t`, at
distance `β^{lev}` from the junction, and within the ratio `R`. -/
lemma Probes.constraint (P : Probes m J g β R F) {t : ℝ} (ht : 0 ≤ t) (hgt : g t = 0)
    {i : ℕ} (hi : i < m) (hinc : lev J F i t ≤ J) :
    t ≤ (R - 1) * β ^ lev J F i t := by
  set j := lev J F i t
  have hlt : t < F i j := lt_F_of_lev_le hinc le_rfl
  obtain ⟨-, hFR, hg⟩ := P.hit i hi j hinc
  have := P.depth_from ht hlt.le (pow_nonneg (by linarith [P.hβ]) j) hgt hg
  nlinarith

/-- **One step**: from an instant `t` at the junction, before every ray is complete, the
robot gets new probes of one ray `r` only, and is back at the junction at a time `t'` with
`t' ≥ t + 2 X`, `X` the depth of the deepest probe of `r` reached by `t'`. -/
lemma Probes.step (P : Probes m J g β R F) {t : ℝ} (ht0 : 0 ≤ t) (hgt : g t = 0)
    (hinc : ∀ i < m, lev J F i t ≤ J) :
    ∃ t' r, t < t' ∧ g t' = 0 ∧ r < m ∧ lev J F r t < lev J F r t' ∧
      (∀ i < m, i ≠ r → lev J F i t' = lev J F i t) ∧
      t + 2 * β ^ (lev J F r t' - 1) ≤ t' := by
  classical
  have hm := P.hm
  have hβ0 : 0 < β := by linarith [P.hβ]
  set U := (Finset.range m ×ˢ Finset.range (J + 1)).filter (fun p => lev J F p.1 t ≤ p.2)
    with hU_def
  have hmemU : ∀ i j, (i, j) ∈ U ↔ i < m ∧ j ≤ J ∧ lev J F i t ≤ j := by
    intro i j
    simp only [hU_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hU : U.Nonempty := ⟨(0, lev J F 0 t), (hmemU _ _).2 ⟨by omega, hinc 0 (by omega), le_rfl⟩⟩
  obtain ⟨⟨r, j₀⟩, hp₀, hmin₀⟩ := U.exists_min_image (fun p => F p.1 p.2) hU
  obtain ⟨hr, hj₀, hlj₀⟩ := (hmemU r j₀).1 hp₀
  set U' := U.filter (fun p => p.1 ≠ r) with hU'_def
  have hmemU' : ∀ i j, (i, j) ∈ U' ↔ (i, j) ∈ U ∧ i ≠ r := by
    intro i j; simp only [hU'_def, Finset.mem_filter]
  set i₀ := if r = 0 then 1 else 0 with hi₀
  have hi₀m : i₀ < m := by rw [hi₀]; split_ifs <;> omega
  have hi₀r : i₀ ≠ r := by rw [hi₀]; split_ifs <;> omega
  have hU' : U'.Nonempty :=
    ⟨(i₀, lev J F i₀ t), (hmemU' _ _).2 ⟨(hmemU _ _).2 ⟨hi₀m, hinc i₀ hi₀m, le_rfl⟩, hi₀r⟩⟩
  obtain ⟨⟨r', j₁⟩, hp₁, hmin₁⟩ := U'.exists_min_image (fun p => F p.1 p.2) hU'
  obtain ⟨hp₁U, hr'r⟩ := (hmemU' r' j₁).1 hp₁
  obtain ⟨hr', hj₁, -⟩ := (hmemU r' j₁).1 hp₁U
  obtain ⟨hF0, -, hg0⟩ := P.hit r hr j₀ hj₀
  obtain ⟨-, -, hg1⟩ := P.hit r' hr' j₁ hj₁
  have hts : t < F r j₀ := lt_F_of_lev_le hj₀ hlj₀
  have hss : F r j₀ ≤ F r' j₁ := hmin₀ _ hp₁U
  obtain ⟨u, hsu, hus, hgu⟩ := crossing hm P.lip P.star hF0 hss hr hr' (Ne.symm hr'r)
    (pow_pos hβ0 j₀) (pow_pos hβ0 j₁) hg0 hg1
  have hlevr : lev J F r t < lev J F r u := by
    have := le_lev (i := r) hj₀ hsu.le
    omega
  refine ⟨u, r, by linarith, hgu, hr, hlevr, ?_, ?_⟩
  · intro i hi hir
    apply le_antisymm _ (lev_mono (by linarith))
    by_contra hgt'
    push Not at hgt'
    obtain ⟨hF, hj⟩ := lev_spec (show 0 < lev J F i u by omega)
    have hmem : (i, lev J F i u - 1) ∈ U' :=
      (hmemU' _ _).2 ⟨(hmemU _ _).2 ⟨hi, hj, by omega⟩, hir⟩
    have := hmin₁ _ hmem
    simp only at this
    linarith
  · obtain ⟨hF, hj⟩ := lev_spec (show 0 < lev J F r u by omega)
    set j := lev J F r u - 1
    have htj : t < F r j := lt_F_of_lev_le hj (by omega)
    obtain ⟨-, -, hgj⟩ := P.hit r hr j hj
    have h1 := P.depth_from ht0 htj.le (pow_nonneg hβ0.le j) hgt hgj
    have h2 := P.depth_to (le_trans ht0 htj.le) hF (pow_nonneg hβ0.le j) hgj hgu
    linarith

/-! ## The potential -/

/-- `Ê_i(t) = β^{lev − 1}`: the depth of the deepest probe of ray `i` reached, `1/β` if none. -/
def Ehat (J : ℕ) (F : ℕ → ℕ → ℝ) (β : ℝ) (i : ℕ) (t : ℝ) : ℝ := β ^ lev J F i t / β

/-- The potential `Ψ(t) = (t/2)^m / ∏_{i<m} Ê_i(t)`. -/
def Psi (m J : ℕ) (F : ℕ → ℕ → ℝ) (β : ℝ) (t : ℝ) : ℝ :=
  (t / 2) ^ m / ∏ i ∈ Finset.range m, Ehat J F β i t

/-- For `β > 0`, `Ê_i(t)` is positive. -/
lemma Ehat_pos {J : ℕ} {F : ℕ → ℕ → ℝ} {β : ℝ} (hβ : 0 < β) (i : ℕ) (t : ℝ) :
    0 < Ehat J F β i t := by
  unfold Ehat; positivity

/-- For `β > 0`, the product of `Ê_i(t)` over the rays `i < m` is positive. -/
lemma prod_Ehat_pos {m J : ℕ} {F : ℕ → ℕ → ℝ} {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    0 < ∏ i ∈ Finset.range m, Ehat J F β i t :=
  Finset.prod_pos (fun i _ => Ehat_pos hβ i t)

/-- If `β > 0` and some probe of ray `i` is reached by `t` (`lev > 0`), then `Ê_i(t) = β^{lev − 1}`, the depth of the deepest probe reached. -/
lemma Ehat_eq_pow {J : ℕ} {F : ℕ → ℕ → ℝ} {β : ℝ} (hβ : 0 < β) {i : ℕ} {t : ℝ}
    (hpos : 0 < lev J F i t) : Ehat J F β i t = β ^ (lev J F i t - 1) := by
  unfold Ehat
  conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
  field_simp

/-- At the junction, every incomplete ray has `t/2 ≤ c Ê_i(t)`. -/
lemma Probes.half_le (P : Probes m J g β R F) {c : ℝ} (hc : (R - 1) * β / 2 = c) {t : ℝ}
    (ht : 0 ≤ t) (hgt : g t = 0) {i : ℕ} (hi : i < m) (hinc : lev J F i t ≤ J) :
    t / 2 ≤ c * Ehat J F β i t := by
  have hβ0 : 0 < β := by linarith [P.hβ]
  have h := P.constraint ht hgt hi hinc
  rw [← hc]
  unfold Ehat
  have : (R - 1) * β / 2 * (β ^ lev J F i t / β) = (R - 1) * β ^ lev J F i t / 2 := by
    field_simp
  rw [this]
  linarith

/-- **The potential is at most `c^m`** at the junction, while no ray is complete. -/
lemma Probes.Psi_le (P : Probes m J g β R F) {c : ℝ} (hc : (R - 1) * β / 2 = c) {t : ℝ}
    (ht : 0 ≤ t) (hgt : g t = 0) (hinc : ∀ i < m, lev J F i t ≤ J) :
    Psi m J F β t ≤ c ^ m := by
  have hβ0 : 0 < β := by linarith [P.hβ]
  have hprod : ∏ _i ∈ Finset.range m, (t / 2) ≤ ∏ i ∈ Finset.range m, (c * Ehat J F β i t) :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i hi => P.half_le hc ht hgt (Finset.mem_range.1 hi) (hinc i (Finset.mem_range.1 hi)))
  rw [Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range] at hprod
  unfold Psi
  rw [div_le_iff₀ (prod_Ehat_pos hβ0 t)]
  exact hprod

/-- Only the coordinate `r` of the product changes. -/
lemma prod_update {m J : ℕ} {F : ℕ → ℕ → ℝ} {β : ℝ} {t t' : ℝ} {r : ℕ} (hr : r < m)
    (hsame : ∀ i < m, i ≠ r → lev J F i t' = lev J F i t) :
    (∏ i ∈ Finset.range m, Ehat J F β i t') * Ehat J F β r t =
      (∏ i ∈ Finset.range m, Ehat J F β i t) * Ehat J F β r t' := by
  classical
  have hmem : r ∈ Finset.range m := Finset.mem_range.2 hr
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ (fun i => Ehat J F β i t) hmem]
  have : ∏ i ∈ (Finset.range m).erase r, Ehat J F β i t' =
      ∏ i ∈ (Finset.range m).erase r, Ehat J F β i t := by
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨hir, him⟩ := Finset.mem_erase.1 hi
    unfold Ehat
    rw [hsame i (Finset.mem_range.1 him) hir]
  rw [this]
  ring

/-- The real inequality of one step: `(S + X)^m · (S/c) ≥ (K/c) S^m X`. -/
lemma ratio_ineq {m : ℕ} (hm : 2 ≤ m) {S S' X v c : ℝ} (hS : 0 < S) (hX : 0 < X) (hc : 0 < c)
    (hv : S ≤ c * v) (hS' : S + X ≤ S') : galK m / c * S ^ m * X ≤ S' ^ m * v := by
  have h1 := galK_bernoulli hm (div_nonneg hX.le hS.le)
  have e1 : (1 + X / S) ^ m * S ^ m = (S + X) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  have h2 : galK m * (X / S) * S ^ m ≤ (S + X) ^ m := by
    rw [← e1]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : (S + X) ^ m ≤ S' ^ m := pow_le_pow_left₀ (by positivity) hS' m
  have h4 : S / c ≤ v := by rw [div_le_iff₀ hc]; linarith
  calc galK m / c * S ^ m * X = (galK m * (X / S) * S ^ m) * (S / c) := by
        field_simp
    _ ≤ (S + X) ^ m * (S / c) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ S' ^ m * v := mul_le_mul h3 h4 (by positivity) (pow_nonneg (by linarith) m)

/-- **Each step multiplies the potential by at least `K/c`.** -/
lemma Probes.Psi_step (P : Probes m J g β R F) {c : ℝ} (hc : (R - 1) * β / 2 = c)
    (hc0 : 0 < c) {t t' : ℝ} {r : ℕ} (ht : 0 < t) (hgt : g t = 0)
    (hinc : ∀ i < m, lev J F i t ≤ J) (hr : r < m) (hlt : lev J F r t < lev J F r t')
    (hsame : ∀ i < m, i ≠ r → lev J F i t' = lev J F i t)
    (htrav : t + 2 * β ^ (lev J F r t' - 1) ≤ t') :
    galK m / c * Psi m J F β t ≤ Psi m J F β t' := by
  have hβ0 : 0 < β := by linarith [P.hβ]
  unfold Psi
  have hX : Ehat J F β r t' = β ^ (lev J F r t' - 1) := Ehat_eq_pow hβ0 (by omega)
  have hXpos : 0 < Ehat J F β r t' := Ehat_pos hβ0 r t'
  have hvpos : 0 < Ehat J F β r t := Ehat_pos hβ0 r t
  have hPt : 0 < ∏ i ∈ Finset.range m, Ehat J F β i t := prod_Ehat_pos hβ0 t
  have hPt' : 0 < ∏ i ∈ Finset.range m, Ehat J F β i t' := prod_Ehat_pos hβ0 t'
  have hupd := prod_update (F := F) (β := β) hr hsame
  have hv : t / 2 ≤ c * Ehat J F β r t := P.half_le hc ht.le hgt hr (hinc r hr)
  have hS' : t / 2 + Ehat J F β r t' ≤ t' / 2 := by rw [hX]; linarith
  have key := ratio_ineq P.hm (by linarith : 0 < t / 2) hXpos hc0 hv hS'
  set Pt := ∏ i ∈ Finset.range m, Ehat J F β i t
  set Pt' := ∏ i ∈ Finset.range m, Ehat J F β i t'
  set v := Ehat J F β r t
  set X := Ehat J F β r t'
  have e : galK m / c * ((t / 2) ^ m / Pt) = (galK m / c * (t / 2) ^ m * X) / (Pt' * v) := by
    rw [hupd]; field_simp
  rw [e, div_le_div_iff₀ (mul_pos hPt' hvpos) hPt']
  calc galK m / c * (t / 2) ^ m * X * Pt' ≤ (t' / 2) ^ m * v * Pt' :=
        mul_le_mul_of_nonneg_right key hPt'.le
    _ = (t' / 2) ^ m * (Pt' * v) := by ring

/-- **The first step** (from the time `0`): the potential is at least `1`. -/
lemma Probes.Psi_base (P : Probes m J g β R F) {t' : ℝ} {r : ℕ} (hr : r < m)
    (hlt : lev J F r 0 < lev J F r t')
    (hsame : ∀ i < m, i ≠ r → lev J F i t' = lev J F i 0)
    (htrav : 0 + 2 * β ^ (lev J F r t' - 1) ≤ t') :
    1 ≤ Psi m J F β t' := by
  have hβ0 : 0 < β := by linarith [P.hβ]
  have hβ1 := P.hβ
  unfold Psi
  have hX : Ehat J F β r t' = β ^ (lev J F r t' - 1) := Ehat_eq_pow hβ0 (by omega)
  have hX1 : 1 ≤ Ehat J F β r t' := by rw [hX]; exact one_le_pow₀ hβ1.le
  have hPt' : 0 < ∏ i ∈ Finset.range m, Ehat J F β i t' := prod_Ehat_pos hβ0 t'
  have hupd := prod_update (F := F) (β := β) hr hsame
  have h0 : ∀ i ∈ Finset.range m, Ehat J F β i 0 = 1 / β := by
    intro i hi
    unfold Ehat
    rw [P.lev_zero (Finset.mem_range.1 hi), pow_zero]
  rw [Finset.prod_congr rfl h0, Finset.prod_const, Finset.card_range,
    show Ehat J F β r 0 = 1 / β by exact h0 r (Finset.mem_range.2 hr)] at hupd
  set Pt' := ∏ i ∈ Finset.range m, Ehat J F β i t'
  set X := Ehat J F β r t'
  -- `Pt' = (1/β)^m · X · β ≤ X`
  have hpow : (1 / β) ^ m ≤ 1 / β := by
    have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / β)
      (by rw [div_le_one hβ0]; exact hβ1.le) (show 1 ≤ m by have := P.hm; omega)
    simpa using this
  have hP : Pt' ≤ X := by
    have e : Pt' = (1 / β) ^ m * X * β := by
      have : Pt' = Pt' * (1 / β) * β := by field_simp
      rw [this, hupd]
    rw [e]
    have : (1 / β) ^ m * β ≤ 1 := by
      calc (1 / β) ^ m * β ≤ 1 / β * β := mul_le_mul_of_nonneg_right hpow hβ0.le
        _ = 1 := by field_simp
    nlinarith
  have hXm : X ≤ X ^ m := le_self_pow₀ hX1 (by have := P.hm; omega)
  have hS : X ≤ t' / 2 := by rw [hX]; linarith
  have hSm : X ^ m ≤ (t' / 2) ^ m := pow_le_pow_left₀ (by linarith) hS m
  rw [le_div_iff₀ hPt']
  linarith

/-- **The growth of the probes in one step**: the deepest new probe is at most `c` times an
older depth, because the robot returns to the junction within the constraint of another ray. -/
lemma Probes.grow (P : Probes m J g β R F) {c : ℝ} (hc : (R - 1) * β / 2 = c) (hc1 : 1 ≤ c)
    {t t' : ℝ} {r n : ℕ} (ht0 : 0 ≤ t) (htt' : t < t') (hgt' : g t' = 0) (hr : r < m)
    (hlt : lev J F r t < lev J F r t')
    (hsame : ∀ i < m, i ≠ r → lev J F i t' = lev J F i t)
    (htrav : t + 2 * β ^ (lev J F r t' - 1) ≤ t')
    (hinc : ∀ i < m, lev J F i t ≤ J) (hlev : ∀ i < m, β ^ lev J F i t ≤ c ^ n) :
    ∀ i < m, β ^ lev J F i t' ≤ c ^ (n + 1) := by
  have hβ0 : 0 < β := by linarith [P.hβ]
  have hm := P.hm
  have hcn : c ^ n ≤ c ^ (n + 1) := pow_le_pow_right₀ hc1 (by omega)
  intro i hi
  by_cases hir : i = r
  · subst hir
    set i₀ := if i = 0 then 1 else 0 with hi₀
    have hi₀m : i₀ < m := by rw [hi₀]; split_ifs <;> omega
    have hi₀r : i₀ ≠ i := by rw [hi₀]; split_ifs <;> omega
    have hsame₀ := hsame i₀ hi₀m hi₀r
    have hcon := P.constraint (le_trans ht0 htt'.le) hgt' hi₀m (by rw [hsame₀]; exact hinc i₀ hi₀m)
    rw [hsame₀] at hcon
    have hpow : β ^ lev J F i t' = β * β ^ (lev J F i t' - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpow]
    have h1 : β * β ^ (lev J F i t' - 1) ≤ β * (t' / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0.le
    have h2 : β * (t' / 2) ≤ c * β ^ lev J F i₀ t := by
      rw [← hc]; nlinarith
    have h3 : c * β ^ lev J F i₀ t ≤ c * c ^ n :=
      mul_le_mul_of_nonneg_left (hlev i₀ hi₀m) (by linarith)
    rw [pow_succ']
    linarith
  · rw [hsame i hi hir]
    exact (hlev i hi).trans hcn

end probes

/-! ## The pure lower bound -/

/-- **The lower bound for one path of the star**: if `3 ≤ R < 1 + 2K`, there is a depth `G`
such that no `1`-Lipschitz path of the star from the junction reaches every point of every
ray at a distance `D ∈ [1, G]` by the time `R·D`. -/
theorem pure_rays {m : ℕ} (hm : 2 ≤ m) {R : ℝ} (hR3 : 3 ≤ R) (hRK : R < 1 + 2 * galK m) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ g : ℝ → EuclideanSpace ℝ (Fin 2), g 0 = 0 →
      (∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s) →
      (∀ t, 0 ≤ t → g t ∈ starPlane m) →
      (∀ i < m, ∀ D, 1 ≤ D → D ≤ G → ∃ t, 0 ≤ t ∧ t ≤ R * D ∧ g t = rayPoint m i D) →
      False := by
  set K := galK m with hK_def
  have hKm : (m : ℝ) ≤ K := galK_ge hm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (2 * K + R - 1) / 4 with hc_def
  have hR1 : 0 < R - 1 := by linarith
  set β := 2 * c / (R - 1) with hβ_def
  have hcβ : (R - 1) * β / 2 = c := by rw [hβ_def]; field_simp
  have hβ : 1 < β := by rw [hβ_def, lt_div_iff₀ hR1, hc_def]; linarith
  have hcK : c < K := by rw [hc_def]; linarith
  have hc1 : 1 ≤ c := by rw [hc_def]; linarith
  have hc0 : 0 < c := by linarith
  have hKc : 1 < K / c := by rw [lt_div_iff₀ hc0]; linarith
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (c ^ m) hKc
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (c ^ (N₁ + 1)) hβ
  refine ⟨β ^ J, one_le_pow₀ hβ.le, ?_⟩
  intro g hg0 hlip hstar hhit
  have hex : ∀ i j : ℕ, ∃ t : ℝ, i < m → j ≤ J →
      0 ≤ t ∧ t ≤ R * β ^ j ∧ g t = rayPoint m i (β ^ j) := by
    intro i j
    by_cases h : i < m ∧ j ≤ J
    · obtain ⟨t, h1, h2, h3⟩ := hhit i h.1 (β ^ j) (one_le_pow₀ hβ.le)
        (pow_le_pow_right₀ hβ.le h.2)
      exact ⟨t, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose F hF using hex
  have P : Probes m J g β R F := ⟨hm, hβ, hg0, hlip, hstar, fun i hi j hj => hF i j hi hj⟩
  have hinc_of : ∀ t n, n ≤ N₁ + 1 → (∀ i < m, β ^ lev J F i t ≤ c ^ n) →
      ∀ i < m, lev J F i t ≤ J := by
    intro t n hn h i hi
    have h1 : β ^ lev J F i t < β ^ J :=
      lt_of_le_of_lt ((h i hi).trans (pow_le_pow_right₀ hc1 hn)) hJ
    exact ((pow_lt_pow_iff_right₀ hβ).1 h1).le
  have hI : ∀ n, 1 ≤ n → n ≤ N₁ + 1 → ∃ t, 0 < t ∧ g t = 0 ∧
      (∀ i < m, β ^ lev J F i t ≤ c ^ n) ∧ (K / c) ^ (n - 1) ≤ Psi m J F β t := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hnN
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have hlev0 : ∀ i < m, β ^ lev J F i 0 ≤ c ^ 0 := by
          intro i hi; rw [P.lev_zero hi]; simp
        have hinc0 : ∀ i < m, lev J F i 0 ≤ J := by
          intro i hi; rw [P.lev_zero hi]; omega
        obtain ⟨t', r, htt', hgt', hr, hlt, hsame, htrav⟩ := P.step le_rfl hg0 hinc0
        refine ⟨t', htt', hgt', P.grow hcβ hc1 le_rfl htt' hgt' hr hlt hsame htrav hinc0 hlev0,
          ?_⟩
        simpa using P.Psi_base hr hlt hsame htrav
      · obtain ⟨t, ht, hgt, hlev, hpsi⟩ := ih hpos (by omega)
        have hinc := hinc_of t n (by omega) hlev
        obtain ⟨t', r, htt', hgt', hr, hlt, hsame, htrav⟩ := P.step ht.le hgt hinc
        refine ⟨t', by linarith, hgt',
          P.grow hcβ hc1 ht.le htt' hgt' hr hlt hsame htrav hinc hlev, ?_⟩
        have hstep := P.Psi_step hcβ hc0 ht hgt hinc hr hlt hsame htrav
        have e : n + 1 - 1 = (n - 1) + 1 := by omega
        rw [e, pow_succ']
        calc K / c * (K / c) ^ (n - 1) ≤ K / c * Psi m J F β t :=
              mul_le_mul_of_nonneg_left hpsi (by positivity)
          _ ≤ Psi m J F β t' := hstep
  obtain ⟨t, ht, hgt, hlev, hpsi⟩ := hI (N₁ + 1) (by omega) le_rfl
  have hinc := hinc_of t (N₁ + 1) le_rfl hlev
  have hup := P.Psi_le hcβ ht.le hgt hinc
  rw [Nat.add_sub_cancel] at hpsi
  linarith

/-! ## The common trajectory -/

/-- **Following the reference run.**  Two paths agree until the first one has reached `P` or
the second one has reached `P'`; the second one cannot reach `P'` before the time `H`.  If the
first path reaches `P` by the time `t < H`, so does the second one. -/
lemma follow {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)} {P P' : EuclideanSpace ℝ (Fin 2)} {t H : ℝ}
    (hlip : ∀ s u, 0 ≤ s → s ≤ u → dist (γ s) (γ u) ≤ u - s)
    (hlip' : ∀ s u, 0 ≤ s → s ≤ u → dist (γ' s) (γ' u) ≤ u - s)
    (h0 : γ 0 = 0) (h0' : γ' 0 = 0) (hP : P ≠ 0)
    (hP' : dist (0 : EuclideanSpace ℝ (Fin 2)) P' = H)
    (ht0 : 0 ≤ t) (htH : t < H) (hγt : γ t = P)
    (hagree : ∀ s, 0 ≤ s → γ s ≠ γ' s →
      ∃ s', 0 ≤ s' ∧ s' ≤ s ∧ (γ s' = P ∨ γ' s' = P')) :
    ∃ e, 0 ≤ e ∧ e ≤ t ∧ γ' e = P := by
  set S : Set ℝ := {s | 0 ≤ s ∧ s ≤ t ∧ γ s = P} with hS
  have hne : S.Nonempty := ⟨t, ht0, le_rfl, hγt⟩
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  have hle : ∀ s ∈ S, sInf S ≤ s := fun s hs => csInf_le hbdd hs
  set e := sInf S with he
  have he0 : 0 ≤ e := le_csInf hne (fun s hs => hs.1)
  have het : e ≤ t := hle t ⟨ht0, le_rfl, hγt⟩
  have hγe : γ e = P := by
    apply dist_le_zero.1
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne (show sInf S < e + δ by linarith)
    have := hlip e s he0 (hle s hs)
    rw [hs.2.2] at this
    linarith
  have hpos : 0 < e := by
    rcases eq_or_lt_of_le he0 with h | h
    · exfalso; apply hP; rw [← hγe, ← h, h0]
    · exact h
  have hsame : ∀ s, 0 ≤ s → s < e → γ s = γ' s := by
    intro s hs hse
    by_contra hne'
    obtain ⟨s', hs'0, hs's, hcase⟩ := hagree s hs hne'
    rcases hcase with h | h
    · have := hle s' ⟨hs'0, by linarith, h⟩
      linarith
    · have := hlip' 0 s' le_rfl hs'0
      rw [h0', h, hP'] at this
      linarith
  refine ⟨e, he0, het, ?_⟩
  apply dist_le_zero.1
  apply le_of_forall_pos_le_add
  intro δ hδ
  set s := max 0 (e - δ / 2) with hs_def
  have hs0 : 0 ≤ s := le_max_left _ _
  have hse : s < e := max_lt hpos (by linarith)
  have hes : e - s ≤ δ / 2 := by have := le_max_right 0 (e - δ / 2); linarith
  have h1 := hlip' s e hs0 hse.le
  have h2 := hlip s e hs0 hse.le
  rw [hγe] at h2
  have h3 := dist_triangle (γ' e) (γ' s) P
  rw [dist_comm] at h1
  rw [hsame s hs0 hse] at h2
  linarith

/-! ## The instances of the model -/

/-- The instance with the shape of `w` whose target is at distance `D` on ray `i`. -/
def rayInst (w : SearchInstance) (i : ℕ) (D : ℝ) : SearchInstance :=
  { w with hidden := rayPoint w.rays i D, exits := {rayPoint w.rays i D}, ray := i, radius := D }

/-- If `w` is a well-formed instance of the rays model and `i < w.rays`, `1 ≤ D`, then `rayInst w i D` is well formed: it has a single exit, and the ray domain condition holds with the target on ray `i` at distance `D`. -/
lemma rayInst_wellFormed {w : SearchInstance} (hw : Compose.WellFormed Models.parts_rays w) {i : ℕ}
    {D : ℝ} (hi : i < w.rays) (hD : 1 ≤ D) :
    Compose.WellFormed Models.parts_rays (rayInst w i D) := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := hw
  have hdom : Assumptions.Family.Domain.Rays.meaning.ok w := h3
  refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8⟩
  · show ({rayPoint w.rays i D} : Finset _).card = 1
    simp
  · show Assumptions.Family.Domain.Rays.meaning.ok (rayInst w i D)
    exact ⟨hdom.1, hi, hD, rfl, hdom.2.2.2.2.1, hdom.2.2.2.2.2.1, Finset.mem_singleton_self _⟩

/-- Any two instances `rayInst w i D` and `rayInst w i₂ D₂` have the same shape (`SameShape`): they differ only in the ray and distance of the target. -/
lemma rayInst_shape (w : SearchInstance) (i i' : ℕ) (D D' : ℝ) :
    SameShape (rayInst w i D) (rayInst w i' D') := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rayInst]

/-! ## The lower bound in the model -/

/-- **[BaezaYates1993Searching, Theorem 2.3], in the generated model**: every strategy that
finds the target in every instance it admits claims, on the star of `m` rays, a ratio of at
least `1 + 2 m^m/(m−1)^{m−1}`. -/
theorem rayRatio_le_raysBound (alg : Models.model_rays.Algo)
    (hsol : ∀ w : Models.model_rays.World, Models.model_rays.admits alg w →
      Models.model_rays.Solves alg w)
    (w₀ : Models.model_rays.World) (hw₀ : Models.model_rays.admits alg w₀) :
    rayRatio w₀.1.rays ≤ alg.1.raysBound w₀.1.rays := by
  have hadm : Compose.Admissible Models.parts_rays alg.1 := alg.2
  obtain ⟨hk, hstart, hspeed, hdomain, hcomm, -, -, -⟩ := hadm
  have hk1 : alg.1.k = 1 := hk
  have hwf₀ : Compose.WellFormed Models.parts_rays w₀.1 := w₀.2
  have hdom₀ : Assumptions.Family.Domain.Rays.meaning.ok w₀.1 := hwf₀.2.2.1
  set m := w₀.1.rays with hm_def
  have hm : 2 ≤ m := hdom₀.1
  have hstart₀ : w₀.1.start = 0 := hdom₀.2.2.2.2.2.1
  have hdomain₀ : w₀.1.domain = starPlane m := hdom₀.2.2.2.2.1
  by_contra hlt
  push Not at hlt
  set R := alg.1.raysBound m with hR_def
  rw [rayRatio_eq_galK hm] at hlt
  set R' := max R 3 with hR'_def
  have hKm := galK_ge hm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hR'K : R' < 1 + 2 * galK m := max_lt hlt (by linarith)
  obtain ⟨G, hG1, hpure⟩ := pure_rays hm (le_max_right R 3) hR'K
  have hR'0 : 0 ≤ R' := le_trans (by norm_num) (le_max_right R 3)
  set H := R' * G + 1 with hH_def
  have hH1 : 1 ≤ H := by
    have := mul_nonneg hR'0 (by linarith : (0 : ℝ) ≤ G); linarith
  have hwfI : ∀ i D, i < m → 1 ≤ D → Compose.WellFormed Models.parts_rays (rayInst w₀.1 i D) :=
    fun i D hi hD => rayInst_wellFormed hwf₀ hi hD
  have hwref := hwfI 0 H (by omega) hH1
  let j0 : Fin alg.1.k := ⟨0, by omega⟩
  have hj0 : ∀ j : Fin alg.1.k, j = j0 := fun j => Fin.ext (by have := j.2; simp [j0]; omega)
  have hlipW : ∀ w, Compose.WellFormed Models.parts_rays w → ∀ s u, 0 ≤ s → s ≤ u →
      dist (alg.1.γ w alg.1.coins j0 s) (alg.1.γ w alg.1.coins j0 u) ≤ u - s := by
    intro w hw s u hs hsu
    have := hspeed w hw j0 s u hs hsu
    linarith
  have hstartI : ∀ i D (hi : i < m) (hD : 1 ≤ D),
      alg.1.γ (rayInst w₀.1 i D) alg.1.coins j0 0 = 0 := by
    intro i D hi hD
    rw [hstart _ (hwfI i D hi hD) alg.1.coins j0]
    exact hstart₀
  apply hpure (fun t => alg.1.γ (rayInst w₀.1 0 H) alg.1.coins j0 t)
  · exact hstartI 0 H (by omega) hH1
  · exact hlipW _ hwref
  · intro t ht
    have := hdomain _ hwref alg.1.coins j0 t ht
    have hd : (rayInst w₀.1 0 H).domain = starPlane m := hdomain₀
    rwa [hd] at this
  · intro i hi D hD1 hDG
    have hw := hwfI i D hi hD1
    have hsolv := hsol ⟨rayInst w₀.1 i D, hw⟩ hw₀
    change Models.parts_rays.goal.within Models.parts_rays.algorithm
      (raysTaskStrategy alg.1 (rayInst w₀.1 i D))
      (rayInst w₀.1 i D) at hsolv
    obtain ⟨i', t, -, ht0, htT, hγ⟩ := hsolv
    have hγ' : alg.1.γ (rayInst w₀.1 i D) alg.1.coins j0 t = rayPoint m i D := by
      rw [← hj0 i']; exact hγ
    have hT : (raysTaskStrategy alg.1 (rayInst w₀.1 i D)).T = R :=
      rfl
    have hdist : dist (rayInst w₀.1 i D).start (rayInst w₀.1 i D).hidden = D := by
      show dist w₀.1.start (rayPoint m i D) = D
      rw [hstart₀, dist_comm, dist_rayPoint_zero, abs_of_nonneg (by linarith)]
    rw [hT, hdist] at htT
    have htR' : t ≤ R' * D :=
      htT.trans (mul_le_mul_of_nonneg_right (le_max_left R 3) (by linarith))
    have htH : t < H := by
      have : R' * D ≤ R' * G := mul_le_mul_of_nonneg_left hDG hR'0
      linarith
    have hagree : ∀ s, 0 ≤ s →
        alg.1.γ (rayInst w₀.1 i D) alg.1.coins j0 s ≠
          alg.1.γ (rayInst w₀.1 0 H) alg.1.coins j0 s →
        ∃ s', 0 ≤ s' ∧ s' ≤ s ∧ (alg.1.γ (rayInst w₀.1 i D) alg.1.coins j0 s' = rayPoint m i D ∨
          alg.1.γ (rayInst w₀.1 0 H) alg.1.coins j0 s' = rayPoint m 0 H) := by
      intro s _ hne
      obtain ⟨j, u, -, hus, hf⟩ := CommOk.found (c := .f2f) (hcomm _ _ hw hwref)
        (rayInst_shape w₀.1 i 0 D H) alg.1.coins j0 s hne
      rw [hj0 j] at hf
      rcases hf with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
      · exact ⟨s', hs'0, by linarith, Or.inl hs'⟩
      · exact ⟨s', hs'0, by linarith, Or.inr hs'⟩
    obtain ⟨e, he0, het, hge⟩ := follow (hlipW _ hw) (hlipW _ hwref) (hstartI i D hi hD1)
      (hstartI 0 H (by omega) hH1) (rayPoint_ne_zero m i (by linarith))
      (by rw [dist_comm, dist_rayPoint_zero, abs_of_nonneg (by linarith)]) ht0 htH hγ' hagree
    exact ⟨e, he0, het.trans htR', hge⟩

/-! ## The rows -/

/-- **[BaezaYates1993Searching, Theorem 2.3]** (the lower bound): on the star of `m` rays no
strategy has a ratio below `1 + 2 m^m/(m−1)^{m−1}`; the bound is attained at every instance
(the claimed ratio of the model depends only on `m`). -/
theorem obligation_lb_BaezaYates1993Searching_rays_0 :
    Claims.linear_search.obligation_lb_BaezaYates1993Searching_rays_0
      Models.model_rays rfl := by
  apply RNeedsAt.of_attained
  intro alg hsol w₀ hw₀ _
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hwf₀ : Compose.WellFormed Models.parts_rays w₀.1 := w₀.2
  have hdom₀ : Assumptions.Family.Domain.Rays.meaning.ok w₀.1 := hwf₀.2.2.1
  have hm : 2 ≤ w₀.1.rays := hdom₀.1
  have hcost : Models.model_rays.cost alg w₀ = alg.1.raysBound w₀.1.rays := by
    show alg.1.dist.expect
        (fun _ => Models.parts_rays.goal.measure Models.parts_rays.domain Models.parts_rays.speeds alg.1 w₀.1) = _
    have hmeasure : Models.parts_rays.goal.measure Models.parts_rays.domain Models.parts_rays.speeds alg.1 w₀.1 =
        alg.1.raysBound w₀.1.rays := rfl
    rw [hmeasure, SearchDistribution.expect_const]
  rw [hcost]
  have h := rayRatio_le_raysBound alg hsol w₀ hw₀
  rw [rayRatio, ite_eq_right (by omega : ¬ w₀.1.rays ≤ 1)] at h
  exact h

/-- **The optimality of `1 + 2 m^m/(m−1)^{m−1}`** on `m` rays: the cyclic strategy of
`Rays.lean` and the lower bound. -/
theorem obligation_optimal_time_rays :
    Claims.linear_search.obligation_optimal_time_rays Models.model_rays rfl :=
  ⟨Rays.obligation_BaezaYates1993Searching_rays_0, obligation_lb_BaezaYates1993Searching_rays_0⟩

end

end MobilityMatters.Survey.LinearSearch.RaysLower
