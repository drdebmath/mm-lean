module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Formalization.Bound.LinearSearch.RaysRandomized
public import MobilityMatters.Techniques.Search.Star
public import MobilityMatters.Techniques.Trajectories.Hits
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Hit times and Yao's averaging for one randomized robot on `m` rays (hub task #7564)

The model side of the lower bound of `linear-search/rays-randomized` (hub task #952, piece (A) and
the truncation of piece (E)). It generalises section 5 and section 6 of `KaoLower.lean` from the
two sides of the line to `m ≥ 2` rays.

**Setting.** `alg` is an algorithm of `Models.model_rays_randomized`, `w₀` an instance it admits,
`m = w₀.1.rays`. `inst w₀.1 i D` is `w₀` with the target at distance `D` on ray `i`,
`run alg w₀.1 i D r` the walk of the robot there when the coins give `r`, and `hit alg w₀.1 r i D`
the first time this walk is at the target. The ratio that the algorithm claims on `m` rays is
`alg.1.raysBound m`, which is also its cost in the model.

**Method.** Two walks with the same coins agree until one of the two targets is found
(`agree`, from `RandomCausal`), so the hit times of one outcome behave as those of one walk.
The separating function of a ray (`Techniques/Search/Star.lean`) and the intermediate value theorem
give the visit of `D` before `D' ≥ D`; the crossing lemma gives the visit of the centre between two
rays. The expected ratio is then averaged over the targets. All integrals are in `ℝ≥0∞`, so neither
measurability nor integrability of the hit times is assumed.

**Distances.** The targets of the model are at distance `D ≥ 1`. The three properties are proved for
all such `D`; the density `ε D^(-(1+ε))` lives on `D > 1`, which differs by one point.

| source | Lean name | hypotheses | status |
|---|---|---|---|
| (glue) a target may be moved to any ray and any distance `≥ 1` | `inst_wf`, `inst_shape` | `w₀` well formed, `i < m`, `1 ≤ D` | PROVED |
| (glue) one outcome of the coins is one deterministic walk until the target is found, as [Kao1996Randomized] p. 8 and [Ma2026Cyclic] p. 2 assume of a deterministic algorithm; (1) of the brief | `agree` | `alg` solves every admitted instance with `m` rays (`hsol`), `alg` admits `w₀` (`hw₀`), `p` in the support, both distances `≥ 1`, `t` at most both hit times | PROVED |
| [Ma2026Cyclic] p. 2 (unit speed, start at the centre); (1) of the brief | `hit_ge`, `hit_mono`, `hit_opp` | `hsol`, `hw₀`, `p` in the support, distances `≥ 1`; `D ≤ D'` for `hit_mono`; `i ≠ j` and the order of the two hits for `hit_opp` | PROVED |
| [Kao1996Randomized] eq. (1), p. 4, with `d = 0` | `expect_hit_le`, `raysBound_nonneg` | `hsol`, `hw₀`, `1 ≤ D` | PROVED |
| Yao's averaging for `m` rays, used in [Kao1996Randomized] Lemma 4.1, p. 8, and [Ma2026Cyclic] Section 2.2, p. 2, with their density | `list_yao` | finitely many weights `≥ 0`, hit times `≥ 0`, average hit time at most `T D` for all `D > 1`, `0 < m`, `0 < ε` | PROVED |
| the same in the model; (2) of the brief | `yao` | `hsol`, `hw₀`, `0 < ε` | PROVED |
| (3) of the brief, first half | `le_raysBound` | `hsol`, `hw₀`, and `hB`: `B` is at most the average ratio of every `h` with the three properties | PROVED |
| [Ma2026Cyclic] Section 6, p. 9 with [Kao1998Hybrid] Theorem 3.4, p. 10: the row `obligation_lb_Ma2026Cyclic_rays_randomized_0_at_model`; (3) of the brief, second half | `row_of_hit_bound` | `H`: for every `m ≥ 2` and every `b` below the value there is `ε > 0` such that `b` is at most the average ratio of every `h` with the three properties | PROVED (CONDITIONAL: `H`, which pieces (B), (C), (D) of #952 supply) |

`row_of_hit_bound` books no row: `H` is a statement about real functions `h` only, with no algorithm
in it, and it is not proved here.
-/

namespace MobilityMatters.Survey.LinearSearch.RaysModelHits

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Formalization
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Techniques.Search.Star
open MeasureTheory Set
open scoped ENNReal

/-! ## 1. The star -/

/-- A point of the star lies on one of the rays `0, …, m − 1`. -/
theorem star_cases {m : ℕ} (hm : 0 < m) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ starPlane m) :
    ∃ i, i < m ∧ ∃ a, 0 ≤ a ∧ p = rayPoint m i a := by
  obtain ⟨i, a, rfl, ha⟩ := hp
  refine ⟨i % m, Nat.mod_lt _ hm, a, ha, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : (i : ℝ) = ((i % m : ℕ) : ℝ) + m * ((i / m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div i m).symm
  have e : 2 * Real.pi * (i : ℝ) / m =
      2 * Real.pi * ((i % m : ℕ) : ℝ) / m + ((i / m : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [h]; field_simp
  unfold rayPoint
  rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- **Passing a nearer point.** A unit-speed walk in the star from the centre that is at distance
`D'` on ray `i` at the time `τ` was at distance `D ≤ D'` on ray `i` before. -/
theorem pass {m : ℕ} (hm : 2 ≤ m) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s)
    (hstar : ∀ t, 0 ≤ t → g t ∈ starPlane m) (h0 : g 0 = 0) {i : ℕ} (hi : i < m) {D D' τ : ℝ}
    (hD : 0 < D) (hDD' : D ≤ D') (hτ : 0 ≤ τ) (hg : g τ = rayPoint m i D') :
    ∃ u, 0 ≤ u ∧ u ≤ τ ∧ g u = rayPoint m i D := by
  have hk : 0 < 1 - kap' m := by linarith [kap'_lt_one hm]
  have hc : ContinuousOn (fun u => sep m i (g u)) (Icc 0 τ) :=
    (sep_continuous m i).comp_continuousOn ((continuousOn_of_lip hlip).mono fun u hu => hu.1)
  have hmem : D * (1 - kap' m) ∈ Icc (sep m i (g 0)) (sep m i (g τ)) := by
    rw [h0, hg, sep_zero, sep_self m i (by linarith)]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right hDD' hk.le⟩
  obtain ⟨u, hu, hsep⟩ := intermediate_value_Icc hτ hc hmem
  have hsep' : sep m i (g u) = D * (1 - kap' m) := hsep
  refine ⟨u, hu.1, hu.2, ?_⟩
  obtain ⟨r, hr, a, ha, hp⟩ := star_cases (by omega) (hstar u hu.1)
  have hpos : 0 < D * (1 - kap' m) := mul_pos hD hk
  have ha0 : 0 < a := by
    rcases ha.eq_or_lt with h | h
    · rw [hp, ← h, rayPoint_zero, sep_zero] at hsep'; linarith
    · exact h
  have hri : r = i := by
    by_contra hne
    have := sep_other_neg hm hr hi hne ha0
    rw [hp] at hsep'; linarith
  rw [hp, hri, sep_self m i ha] at hsep'
  rw [hp, hri, mul_right_cancel₀ hk.ne' hsep']

/-! ## 2. The instances and the walks -/

/-- The instance `w` with its target at distance `D` on ray `i`. -/
noncomputable def inst (w : SearchInstance) (i : ℕ) (D : ℝ) : SearchInstance :=
  { w with hidden := rayPoint w.rays i D, exits := {rayPoint w.rays i D}, ray := i, radius := D }

/-- Moving the target to a ray `i < m` and a distance `D ≥ 1` keeps the instance well formed. -/
theorem inst_wf {w : SearchInstance} (hw : WellFormed Models.parts_rays_randomized w) {i : ℕ}
    {D : ℝ} (hi : i < w.rays) (hD : 1 ≤ D) :
    WellFormed Models.parts_rays_randomized (inst w i D) := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := hw
  have hdom : Family.Domain.Rays.meaning.ok w := h3
  refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8⟩
  · show ({rayPoint w.rays i D} : Finset _).card = 1
    simp
  · show Family.Domain.Rays.meaning.ok (inst w i D)
    exact ⟨hdom.1, hi, hD, rfl, hdom.2.2.2.2.1, hdom.2.2.2.2.2.1, Finset.mem_singleton_self _⟩

/-- Two instances that differ in the target only have the same shape. -/
theorem inst_shape (w : SearchInstance) (i j : ℕ) (D D' : ℝ) :
    SameShape (inst w i D) (inst w j D') := by
  simp [SameShape, inst]

variable (alg : Models.model_rays_randomized.Algo)

/-- The team of the variant is one robot. -/
theorem k_one : alg.1.k = 1 := alg.2.1

/-- The robot. -/
def robot : Fin alg.1.k := ⟨0, by rw [k_one]; omega⟩

/-- There is no other robot. -/
theorem eq_robot (i : Fin alg.1.k) : i = robot alg :=
  Fin.ext (by have := i.isLt; have := k_one alg; simp only [robot]; omega)

/-- The walk of the robot for the coins `r` when the target is at distance `D` on ray `i`. -/
noncomputable def run (w : SearchInstance) (i : ℕ) (D : ℝ) (r : Fin alg.1.k → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) := alg.1.γ (inst w i D) r (robot alg)

/-- The **first hit time** of the target at distance `D` on ray `i`, for the coins `r`. -/
noncomputable def hit (w : SearchInstance) (r : Fin alg.1.k → ℝ) (i : ℕ) (D : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ run alg w i D r t = rayPoint w.rays i D}

variable {alg} {w₀ : Models.model_rays_randomized.World}

/-- The variant has at least two rays. -/
theorem two_le_rays (w₀ : Models.model_rays_randomized.World) : 2 ≤ w₀.1.rays :=
  (show Family.Domain.Rays.meaning.ok w₀.1 from w₀.2.2.2.1).1

theorem run_zero {i : ℕ} (hi : i < w₀.1.rays) {D : ℝ} (hD : 1 ≤ D) (r) :
    run alg w₀.1 i D r 0 = 0 := by
  have h := alg.2.2.1 (inst w₀.1 i D) (inst_wf w₀.2 hi hD) r (robot alg)
  have hs : w₀.1.start = 0 := (show Family.Domain.Rays.meaning.ok w₀.1 from
    w₀.2.2.2.1).2.2.2.2.2.1
  exact h.trans hs

theorem run_star {i : ℕ} (hi : i < w₀.1.rays) {D : ℝ} (hD : 1 ≤ D) (r) {t : ℝ} (ht : 0 ≤ t) :
    run alg w₀.1 i D r t ∈ starPlane w₀.1.rays := by
  have h := alg.2.2.2.2.1 (inst w₀.1 i D) (inst_wf w₀.2 hi hD) r (robot alg) t ht
  have hs : (inst w₀.1 i D).domain = starPlane w₀.1.rays :=
    (show Family.Domain.Rays.meaning.ok w₀.1 from w₀.2.2.2.1).2.2.2.2.1
  rw [hs] at h
  exact h

section solving

variable (hsol : ∀ w : Models.model_rays_randomized.World,
    Models.model_rays_randomized.admits alg w → w.1.rays = w₀.1.rays →
      Models.model_rays_randomized.Solves alg w)
  (hw₀ : Models.model_rays_randomized.admits alg w₀)

include hsol hw₀

/-- What `Solves` says for the target at distance `D` on ray `i`. -/
theorem solves_inst {i : ℕ} (hi : i < w₀.1.rays) {D : ℝ} (hD : 1 ≤ D) :
    LinearSearchRandomWithin (withDeadline alg.1 (alg.1.raysBound w₀.1.rays)) (inst w₀.1 i D) :=
  hsol ⟨inst w₀.1 i D, inst_wf w₀.2 hi hD⟩ hw₀ rfl

theorem run_speed {i : ℕ} (hi : i < w₀.1.rays) {D : ℝ} (hD : 1 ≤ D)
    {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) :
    SpeedBounded 1 (run alg w₀.1 i D p.1) := by
  have h : SpeedBounded (alg.1.speed (robot alg)) (run alg w₀.1 i D p.1) :=
    (solves_inst hsol hw₀ hi hD).1 p hp (robot alg)
  have h1 : alg.1.speed (robot alg) = 1 := alg.2.2.2.2.2.2.2.2 rfl (robot alg)
  rwa [h1] at h

theorem run_lip {i : ℕ} (hi : i < w₀.1.rays) {D : ℝ} (hD : 1 ≤ D)
    {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) (s t : ℝ) (hs : 0 ≤ s)
    (hst : s ≤ t) : dist (run alg w₀.1 i D p.1 s) (run alg w₀.1 i D p.1 t) ≤ t - s := by
  have := run_speed hsol hw₀ hi hD hp s t hs hst
  rwa [one_mul] at this

/-- **The first hit exists**, for every outcome in the support. -/
theorem hit_spec {i : ℕ} (hi : i < w₀.1.rays) {D : ℝ} (hD : 1 ≤ D)
    {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) :
    0 ≤ hit alg w₀.1 p.1 i D ∧
      run alg w₀.1 i D p.1 (hit alg w₀.1 p.1 i D) = rayPoint w₀.1.rays i D ∧
      ∀ t, 0 ≤ t → run alg w₀.1 i D p.1 t = rayPoint w₀.1.rays i D →
        hit alg w₀.1 p.1 i D ≤ t := by
  obtain ⟨-, -, tt, hreach, -⟩ := solves_inst hsol hw₀ hi hD
  obtain ⟨j, ht0, htj⟩ := hreach p hp
  have hj : j = robot alg := eq_robot alg j
  subst hj
  obtain ⟨a, ha0, ha, hmin⟩ := MobilityMatters.Survey.EvacuationDisk.WirelessLower.hit_spec
    (run_speed hsol hw₀ hi hD hp) ⟨tt p.1, ht0, htj⟩
  have he : hit alg w₀.1 p.1 i D = a :=
    IsLeast.csInf_eq ⟨⟨ha0, ha⟩, fun t ht => hmin t ht.1 ht.2⟩
  rw [he]
  exact ⟨ha0, ha, hmin⟩

/-- **(1), first property**: the target at distance `D` is not reached before the time `D`. -/
theorem hit_ge {i : ℕ} (hi : i < w₀.1.rays) {D : ℝ} (hD : 1 ≤ D)
    {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) : D ≤ hit alg w₀.1 p.1 i D := by
  obtain ⟨h0, hr, -⟩ := hit_spec hsol hw₀ hi hD hp
  have := run_lip hsol hw₀ hi hD hp 0 _ le_rfl h0
  rw [run_zero hi hD, hr, dist_comm, dist_rayPoint_zero, abs_of_nonneg (by linarith)] at this
  linarith

/-- **(1): the walks for two targets agree until one of the targets is found**, for the same
outcome of the coins. -/
theorem agree {i j : ℕ} (hi : i < w₀.1.rays) (hj : j < w₀.1.rays) {D D' : ℝ} (hD : 1 ≤ D)
    (hD' : 1 ≤ D') {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ hit alg w₀.1 p.1 i D) (ht' : t ≤ hit alg w₀.1 p.1 j D') :
    run alg w₀.1 i D p.1 t = run alg w₀.1 j D' p.1 t := by
  have hcaus := (solves_inst hsol hw₀ hi hD).2.1 p hp (inst w₀.1 j D') (inst_shape _ _ _ _ _)
  have hlt : ∀ s, 0 ≤ s → s < t → run alg w₀.1 i D p.1 s = run alg w₀.1 j D' p.1 s := by
    intro s hs0 hs
    by_contra hne
    obtain ⟨l, u, hu0, hus, hf⟩ := hcaus (robot alg) s hne
    have hl : l = robot alg := eq_robot alg l
    subst hl
    rcases hf with hf | hf
    · have := (hit_spec hsol hw₀ hi hD hp).2.2 u hu0 hf; linarith
    · have := (hit_spec hsol hw₀ hj hD' hp).2.2 u hu0 hf; linarith
  rcases ht0.eq_or_lt with h | h
  · rw [← h, run_zero hi hD, run_zero hj hD']
  · exact MobilityMatters.Survey.EvacuationDisk.WirelessLower.agree_at_limit
      (run_speed hsol hw₀ hi hD hp) (run_speed hsol hw₀ hj hD' hp) h hlt

/-- **(1), second property**: `h i D + (D' − D) ≤ h i D'` for `D ≤ D'`. -/
theorem hit_mono {i : ℕ} (hi : i < w₀.1.rays) {D D' : ℝ} (hD : 1 ≤ D) (hDD' : D ≤ D')
    {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support) :
    hit alg w₀.1 p.1 i D + (D' - D) ≤ hit alg w₀.1 p.1 i D' := by
  have hD' : 1 ≤ D' := hD.trans hDD'
  obtain ⟨h0, hr, -⟩ := hit_spec hsol hw₀ hi hD' hp
  obtain ⟨u, hu0, hu, hgu⟩ := pass (two_le_rays w₀) (run_lip hsol hw₀ hi hD' hp)
    (fun t ht => run_star hi hD' p.1 ht) (run_zero hi hD' p.1) hi (by linarith) hDD' h0 hr
  have hle : hit alg w₀.1 p.1 i D ≤ u := by
    by_contra hlt
    push Not at hlt
    have hag := agree hsol hw₀ hi hi hD hD' hp hu0 hlt.le hu
    exact absurd ((hit_spec hsol hw₀ hi hD hp).2.2 u hu0 (hag.trans hgu)) (not_le.mpr hlt)
  have hd := run_lip hsol hw₀ hi hD' hp u _ hu0 hu
  rw [hgu, hr, dist_rayPoint_same, abs_sub_comm, abs_of_nonneg (by linarith)] at hd
  linarith

/-- **(1), third property**: for two rays `i ≠ j`, if `D'` on ray `j` is found first, then the
robot returns to the centre before it goes to `D` on ray `i`. -/
theorem hit_opp {i j : ℕ} (hi : i < w₀.1.rays) (hj : j < w₀.1.rays) (hij : i ≠ j) {D D' : ℝ}
    (hD : 1 ≤ D) (hD' : 1 ≤ D') {p : (Fin alg.1.k → ℝ) × ℝ} (hp : p ∈ alg.1.dist.support)
    (hle : hit alg w₀.1 p.1 j D' ≤ hit alg w₀.1 p.1 i D) :
    hit alg w₀.1 p.1 j D' + D' + D ≤ hit alg w₀.1 p.1 i D := by
  obtain ⟨h0', hr', -⟩ := hit_spec hsol hw₀ hj hD' hp
  obtain ⟨-, hr, -⟩ := hit_spec hsol hw₀ hi hD hp
  have hag := (agree hsol hw₀ hi hj hD hD' hp h0' hle le_rfl).trans hr'
  have hlip := run_lip hsol hw₀ hi hD hp
  obtain ⟨u, hu1, hu2, hgu⟩ := crossing (two_le_rays w₀) hlip
    (fun t ht => run_star hi hD p.1 ht) h0' hle hj hi hij.symm (by linarith) (by linarith) hag hr
  have h1 := hlip _ u h0' hu1.le
  have h2 := hlip u _ (h0'.trans hu1.le) hu2.le
  rw [hag, hgu, dist_rayPoint_zero, abs_of_nonneg (by linarith)] at h1
  rw [hr, hgu, dist_comm, dist_rayPoint_zero, abs_of_nonneg (by linarith)] at h2
  linarith

/-- **The expected hit time** of a target at distance `D` is at most the claimed ratio times
`D`. -/
theorem expect_hit_le {i : ℕ} (hi : i < w₀.1.rays) {D : ℝ} (hD : 1 ≤ D) :
    (alg.1.dist.support.map fun p => p.2 * hit alg w₀.1 p.1 i D).sum ≤
      alg.1.raysBound w₀.1.rays * D := by
  obtain ⟨-, -, tt, hreach, hexp⟩ := solves_inst hsol hw₀ hi hD
  have hs : w₀.1.start = 0 := (show Family.Domain.Rays.meaning.ok w₀.1 from
    w₀.2.2.2.1).2.2.2.2.2.1
  have hdist : dist (inst w₀.1 i D).start (inst w₀.1 i D).hidden = D := by
    show dist w₀.1.start (rayPoint w₀.1.rays i D) = D
    rw [hs, dist_comm, dist_rayPoint_zero, abs_of_nonneg (by linarith)]
  rw [hdist] at hexp
  refine le_trans (List.sum_le_sum fun p hp => ?_) hexp
  obtain ⟨j, ht0, htj⟩ := hreach p hp
  have hj : j = robot alg := eq_robot alg j
  subst hj
  exact mul_le_mul_of_nonneg_left ((hit_spec hsol hw₀ hi hD hp).2.2 (tt p.1) ht0 htj)
    (alg.1.dist.prob_nonneg p hp)

/-- The claimed ratio is not negative. -/
theorem raysBound_nonneg : 0 ≤ alg.1.raysBound w₀.1.rays := by
  have hi : 0 < w₀.1.rays := by have := two_le_rays w₀; omega
  have h := expect_hit_le hsol hw₀ hi le_rfl
  rw [mul_one] at h
  refine le_trans (List.sum_nonneg fun x hx => ?_) h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (alg.1.dist.prob_nonneg p hp) (hit_spec hsol hw₀ hi le_rfl hp).1

end solving

/-! ## 3. Yao's averaging -/

/-- A finite sum of integrals is at most the integral of the sum, for any functions. -/
theorem sum_lintegral_le {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ≥0∞) (S : Set ℝ) :
    ∑ k ∈ s, ∫⁻ x in S, f k x ≤ ∫⁻ x in S, ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- The density `ε D^(-(1+ε))` on `D > 1` has mass `1`. -/
theorem density_one {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ D in Ioi (1 : ℝ), ENNReal.ofReal (ε * D ^ (-(1 + ε))) = 1 := by
  have hlt : -(1 + ε) < -1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Ioi_rpow_of_lt hlt one_pos).const_mul ε)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
        mul_nonneg hε.le (Real.rpow_nonneg (one_pos.trans ht).le _))),
    integral_const_mul, integral_Ioi_rpow_of_lt hlt one_pos, Real.one_rpow,
    show -(1 + ε) + 1 = -ε by ring, neg_div_neg_eq, mul_one_div_cancel hε.ne', ENNReal.ofReal_one]

/-- **Yao's averaging for finitely many outcomes.** If for every ray and every distance `D > 1` the
average of the hit times is at most `T D`, then the average over the outcomes of the mean ratio
under the uniform ray and the density `ε D^(-(1+ε))` is at most `T`. -/
theorem list_yao {β : Type*} (l : List β) (π : β → ℝ) (hπ : ∀ a ∈ l, 0 ≤ π a) {m : ℕ} (hm : 0 < m)
    (h : β → Fin m → ℝ → ℝ) (hh : ∀ a ∈ l, ∀ i D, 1 < D → 0 ≤ h a i D) {T : ℝ}
    (hT : ∀ i D, 1 < D → (l.map fun a => π a * h a i D).sum ≤ T * D) {ε : ℝ} (hε : 0 < ε) :
    (l.map fun a => ENNReal.ofReal (π a) * (ENNReal.ofReal (1 / (m : ℝ)) *
      ∑ i, ∫⁻ D in Ioi (1 : ℝ), ENNReal.ofReal (h a i D / D * ε * D ^ (-(1 + ε))))).sum ≤
      ENNReal.ofReal T := by
  have hray : ∀ i, ∑ k : Fin l.length, ENNReal.ofReal (π l[k.1]) *
      ∫⁻ D in Ioi (1 : ℝ), ENNReal.ofReal (h l[k.1] i D / D * ε * D ^ (-(1 + ε))) ≤
      ENNReal.ofReal T := by
    intro i
    calc _ = ∑ k : Fin l.length, ∫⁻ D in Ioi (1 : ℝ), ENNReal.ofReal (π l[k.1]) *
          ENNReal.ofReal (h l[k.1] i D / D * ε * D ^ (-(1 + ε))) :=
          Finset.sum_congr rfl fun k _ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := sum_lintegral_le _ _ _
      _ ≤ ∫⁻ D in Ioi (1 : ℝ), ENNReal.ofReal T * ENNReal.ofReal (ε * D ^ (-(1 + ε))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun D hD => ?_
          have hD1 : (1 : ℝ) < D := hD
          have hD0 : 0 < D := by linarith
          have hρ : 0 ≤ ε * D ^ (-(1 + ε)) := mul_nonneg hε.le (Real.rpow_nonneg hD0.le _)
          have e : ∀ k : Fin l.length, ENNReal.ofReal (π l[k.1]) *
              ENNReal.ofReal (h l[k.1] i D / D * ε * D ^ (-(1 + ε))) =
              ENNReal.ofReal (π l[k.1] * h l[k.1] i D * (ε * D ^ (-(1 + ε)) / D)) := fun k => by
            rw [← ENNReal.ofReal_mul (hπ _ (List.getElem_mem _))]
            congr 1; ring
          rw [Finset.sum_congr rfl fun k _ => e k, ← ENNReal.ofReal_sum_of_nonneg fun k _ =>
            mul_nonneg (mul_nonneg (hπ _ (List.getElem_mem _)) (hh _ (List.getElem_mem _) i D hD1))
              (div_nonneg hρ hD0.le), ← ENNReal.ofReal_mul' hρ, ← Finset.sum_mul,
            Fin.sum_univ_fun_getElem l fun a => π a * h a i D]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ T * D * (ε * D ^ (-(1 + ε)) / D) :=
                mul_le_mul_of_nonneg_right (hT i D hD1) (div_nonneg hρ hD0.le)
            _ = _ := by field_simp
      _ = ENNReal.ofReal T := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, density_one hε, mul_one]
  rw [← Fin.sum_univ_fun_getElem]
  calc _ = ENNReal.ofReal (1 / (m : ℝ)) * ∑ i, ∑ k : Fin l.length, ENNReal.ofReal (π l[k.1]) *
        ∫⁻ D in Ioi (1 : ℝ), ENNReal.ofReal (h l[k.1] i D / D * ε * D ^ (-(1 + ε))) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ ENNReal.ofReal (1 / (m : ℝ)) * ∑ _i : Fin m, ENNReal.ofReal T := by
        gcongr with i _
        exact hray i
    _ = ENNReal.ofReal T := by
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (by positivity),
          one_div_mul_cancel hm'.ne', ENNReal.ofReal_one, one_mul]

section solving

variable (hsol : ∀ w : Models.model_rays_randomized.World,
    Models.model_rays_randomized.admits alg w → w.1.rays = w₀.1.rays →
      Models.model_rays_randomized.Solves alg w)
  (hw₀ : Models.model_rays_randomized.admits alg w₀)

include hsol hw₀

/-- **(2), Yao's averaging in the model**: the average over the outcomes of the mean ratio of the
hit times, under the uniform ray and the density `ε D^(-(1+ε))`, is at most the claimed ratio. -/
theorem yao {ε : ℝ} (hε : 0 < ε) :
    (alg.1.dist.support.map fun p => ENNReal.ofReal p.2 *
      (ENNReal.ofReal (1 / (w₀.1.rays : ℝ)) * ∑ i : Fin w₀.1.rays, ∫⁻ D in Ioi (1 : ℝ),
        ENNReal.ofReal (hit alg w₀.1 p.1 i D / D * ε * D ^ (-(1 + ε))))).sum ≤
      ENNReal.ofReal (alg.1.raysBound w₀.1.rays) :=
  list_yao alg.1.dist.support Prod.snd (fun p hp => alg.1.dist.prob_nonneg p hp)
    (by have := two_le_rays w₀; omega) (fun p i D => hit alg w₀.1 p.1 i D)
    (fun _ hp i _ hD => (hit_spec hsol hw₀ i.2 hD.le hp).1)
    (fun i _ hD => expect_hit_le hsol hw₀ i.2 hD.le) hε

/-- **(3), first half**: a lower bound `B` of the mean ratio of every `h` with the three properties
of (1) is a lower bound of the claimed ratio. -/
theorem le_raysBound {ε : ℝ} (hε : 0 < ε) {B : ℝ≥0∞}
    (hB : ∀ h : Fin w₀.1.rays → ℝ → ℝ,
      (∀ i D, 1 ≤ D → D ≤ h i D) →
      (∀ i D D', 1 ≤ D → D ≤ D' → h i D + (D' - D) ≤ h i D') →
      (∀ i j D D', i ≠ j → 1 ≤ D → 1 ≤ D' → h j D' ≤ h i D → h j D' + D' + D ≤ h i D) →
      B ≤ ENNReal.ofReal (1 / (w₀.1.rays : ℝ)) * ∑ i, ∫⁻ D in Ioi (1 : ℝ),
        ENNReal.ofReal (h i D / D * ε * D ^ (-(1 + ε)))) :
    B ≤ ENNReal.ofReal (alg.1.raysBound w₀.1.rays) := by
  refine le_trans ?_ (yao hsol hw₀ hε)
  have hone : (alg.1.dist.support.map fun p => ENNReal.ofReal p.2).sum = 1 := by
    rw [← Fin.sum_univ_fun_getElem, ← ENNReal.ofReal_sum_of_nonneg fun k _ =>
      alg.1.dist.prob_nonneg _ (List.getElem_mem _),
      Fin.sum_univ_fun_getElem alg.1.dist.support Prod.snd, alg.1.dist.prob_sum,
      ENNReal.ofReal_one]
  calc B = (alg.1.dist.support.map fun p => ENNReal.ofReal p.2 * B).sum := by
        rw [List.sum_map_mul_right, hone, one_mul]
    _ ≤ _ := List.sum_le_sum fun p hp => mul_le_mul' le_rfl
        (hB (fun i D => hit alg w₀.1 p.1 i D) (fun i _ hD => hit_ge hsol hw₀ i.2 hD hp)
          (fun i _ _ hD hDD' => hit_mono hsol hw₀ i.2 hD hDD' hp)
          (fun i j _ _ hij hD hD' => hit_opp hsol hw₀ i.2 j.2 (Fin.val_ne_of_ne hij) hD hD' hp))

end solving

/-! ## 4. The row, from a bound on hit functions -/

/-- **(3), second half**: the row `obligation_lb_Ma2026Cyclic_rays_randomized_0_at_model` follows
if, for every `m ≥ 2` and every `b` below its value, some `ε > 0` makes `b` a lower bound of the
mean ratio of every `h` with the three properties of (1). Conditional on `H`; it books no row. -/
theorem row_of_hit_bound
    (H : ∀ m : ℕ, 2 ≤ m → ∀ b : ℝ,
      b < (⨅ g : Ioi (1 : ℝ), (1 : ℝ) + 2 / (m : ℝ) *
        (((g : ℝ) ^ (m : ℝ) - 1) / ((g : ℝ) - 1) / Real.log (g : ℝ))) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ h : Fin m → ℝ → ℝ,
        (∀ i D, 1 ≤ D → D ≤ h i D) →
        (∀ i D D', 1 ≤ D → D ≤ D' → h i D + (D' - D) ≤ h i D') →
        (∀ i j D D', i ≠ j → 1 ≤ D → 1 ≤ D' → h j D' ≤ h i D → h j D' + D' + D ≤ h i D) →
        ENNReal.ofReal b ≤ ENNReal.ofReal (1 / (m : ℝ)) * ∑ i, ∫⁻ D in Ioi (1 : ℝ),
          ENNReal.ofReal (h i D / D * ε * D ^ (-(1 + ε)))) :
    Claims.linear_search.obligation_lb_Ma2026Cyclic_rays_randomized_0_at_model := by
  intro alg hsol w₀ hw₀ _ δ hδ
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hcost : Models.model_rays_randomized.cost alg w₀ = alg.1.raysBound w₀.1.rays := by
    show alg.1.dist.expect (fun _ => alg.1.raysBound w₀.1.rays) = _
    rw [SearchDistribution.expect_const]
  rw [hcost]
  have hsol' : ∀ w : Models.model_rays_randomized.World,
      Models.model_rays_randomized.admits alg w → w.1.rays = w₀.1.rays →
        Models.model_rays_randomized.Solves alg w := fun w hw _ => hsol w hw
  obtain ⟨ε, hε, hB⟩ := H w₀.1.rays (two_le_rays w₀) _ (sub_lt_self _ hδ)
  exact (ENNReal.ofReal_le_ofReal_iff (raysBound_nonneg hsol' hw₀)).mp
    (le_raysBound hsol' hw₀ hε hB)

end MobilityMatters.Survey.LinearSearch.RaysModelHits
