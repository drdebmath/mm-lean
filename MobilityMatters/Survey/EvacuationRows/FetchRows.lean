module

public import MobilityMatters.Survey.EvacuationRows.FetchLemmas
public import MobilityMatters.Formalization.Bound.Evacuation.FetchTwoWireless
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Search-and-fetch with two wireless robots: Theorem 2.1 of [Georgiou2019SearchFetch]

Theorem 2.1 (p. 6) claims the time `1 + π - α + 4 sin (α / 2)` for every known arc distance
`α ∈ [0, π]` between the treasure and the exit.

**It is false at `α = π`**, where it claims time `5` (`wireless_antipodal_lower`). For `α > 2π/3`
Algorithm 1 (p. 8) sends the robots to antipodal points in the same direction, and the analysis
uses that the first point of interest is found within `π - α` (p. 8, "`x ≤ π - α`"). That is not
so: with `α = 2.5` and the two points at the angles `3.1` and `5.6` the first find is after `2.46`.

**The lower bound.** Take `α = π` and a deadline of at most `5`. The adversary labels the point
that is found first, at time `Y`, as the exit `e`, so the treasure is at `-e`; carrying it takes
`2`, so some robot is at `-e` by time `3`. Reflect the positions of robot `1` through the centre:
then the points found first on any two lines, at times `Y ≤ Y'`, are within `3 - Y` of each other,
and within `Y' - Y` if the same robot finds both (`Find.dist_le`). Of three lines at mutual angles
`π/3`, two of the found points are at distance at least `√3`, so one of the lines is searched
before time `1.3`. Three such triples, turned by `π/9`, give two lines searched before `1.3` by the
same robot, at distance less than `0.3`; but any two of the nine lines are further apart.

**The upper bound for `α ≤ 2π/3`** (`wireless_upTo`). The robots search in opposite directions from
one point, as in Algorithm 1. The moves after the first find, `x` after reaching the circle, are
**ours** and simpler: no robot reacts to a second find. With `I` the point found, `B` and `C` the
points at arc distance `α` from `I`, ahead of and behind the finder:
* the treasure is found: the finder carries it to `B` and then to `C`;
* the exit is found and `x ≤ π - α`: the finder goes to `B` and back to `I`; if `x ≤ α / 2`, the
  other robot goes to `C` and then to `I`;
* the exit is found and `x > π - α`: the other robot goes to `B` and then to `I`.

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] Theorem 2.1, p. 6, `α ∈ [0, π]` (row `fetch_two_wireless_0`) | `not_wirelessRow` | FALSE (refuted at `α = π`) |
| a lower bound at `α = π`: every algorithm needs time more than `5` | `wireless_antipodal_lower` | PROVED (ours) |
| Theorem 2.1, p. 6, for `α ∈ [0, 2π/3]` | `wireless_upTo` | PROVED (our moves after the first find) |
| Theorem 2.1 for `2π/3 < α < π` | — | NOT STATED: the source's proof fails there |
| Theorem 3.1, p. 11, face-to-face (row `fetch_two_f2f_0`) | `f2fRow` | PROVED in `FetchF2f.lean` |
-/

namespace MobilityMatters.Survey.EvacuationRows.Fetch

open MobilityMatters.Formalization
open MobilityMatters.Search (SpeedBounded)
open MobilityMatters.Assemble.Search.Fetch
open MobilityMatters.Survey.EvacuationDisk
  (circlePoint circlePoint_mem_sphere dist_circlePoint_sq dist_circlePoint_le)
open MobilityMatters.Techniques.Geometry.UnitCircle (exists_angle)
open MobilityMatters.Survey.EvacuationDisk.WirelessLower (agree_at_limit)
open MobilityMatters.Survey.EvacuationDisk.TwoWireless (sign baseline travel)
open MobilityMatters.Survey.EvacuationDisk.TwoWireless.Motion
open MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion (norm_circlePoint speedBounded_concat)

local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-! ## First finds -/

/-- Two robots of speed `1` that ever visit `p` or `q` have a first time at which one does. -/
theorem exists_first_visit {γ : Fin 2 → ℝ → Point} (hγ : ∀ j, SpeedBounded 1 (γ j)) {p q : Point}
    (h : ∃ t, 0 ≤ t ∧ ∃ j, γ j t = p ∨ γ j t = q) :
    ∃ Y, 0 ≤ Y ∧ (∃ j, γ j Y = p ∨ γ j Y = q) ∧
      ∀ j v, 0 ≤ v → v < Y → γ j v ≠ p ∧ γ j v ≠ q := by
  have hc : ∀ j, Continuous (fun t : ℝ => γ j (max t 0)) := by
    intro j
    refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro s t
    have key : ∀ a b : ℝ, a ≤ b → dist (γ j (max a 0)) (γ j (max b 0)) ≤ |a - b| := by
      intro a b hab
      have h1 := hγ j (max a 0) (max b 0) (le_max_right _ _) (max_le_max hab le_rfl)
      have h2 := abs_max_sub_max_le_abs a b 0
      have h3 := neg_abs_le (max a 0 - max b 0)
      linarith
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total s t with hst | hst
    · exact key s t hst
    · rw [dist_comm, abs_sub_comm]
      exact key t s hst
  let S : Set ℝ := {t | 0 ≤ t ∧ ∃ j, γ j (max t 0) = p ∨ γ j (max t 0) = q}
  have hS : IsClosed S := by
    have hE : S = Set.Ici 0 ∩ ⋃ j : Fin 2, ({t | γ j (max t 0) = p} ∪ {t | γ j (max t 0) = q}) := by
      ext t
      simp [S]
    rw [hE]
    refine isClosed_Ici.inter (isClosed_iUnion_of_finite fun j => ?_)
    exact (isClosed_eq (hc j) continuous_const).union (isClosed_eq (hc j) continuous_const)
  have hne : S.Nonempty := by
    obtain ⟨t, ht, j, hj⟩ := h
    exact ⟨t, ht, j, by rwa [max_eq_left ht]⟩
  have hb : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hm := hS.csInf_mem hne hb
  obtain ⟨h0, j, hj⟩ := hm
  rw [max_eq_left h0] at hj
  refine ⟨sInf S, h0, ⟨j, hj⟩, fun i v hv hlt => ?_⟩
  have hn : v ∉ S := fun hvS => absurd (csInf_le hb hvS) (not_le.mpr hlt)
  constructor
  · intro he
    exact hn ⟨hv, i, Or.inl (by rwa [max_eq_left hv])⟩
  · intro he
    exact hn ⟨hv, i, Or.inr (by rwa [max_eq_left hv])⟩

/-- No robot visits the treasure or the exit before time `u`. -/
def Clear (A : FetchStrategy) (w : FetchInstance) (u : ℝ) : Prop :=
  ∀ j v, 0 ≤ v → v < u → A.γ w j v ≠ w.treasure ∧ A.γ w j v ≠ w.exit

/-- While nothing is found, the runs of two placements with the same arc distance agree. -/
theorem agree_of_clear {A : FetchStrategy} (hA : A.Admissible .wireless) {w w' : FetchInstance}
    (hw : w.WellFormed) (hw' : w'.WellFormed) (hα : w.α = w'.α) {u : ℝ} (hu : 0 ≤ u)
    (h : Clear A w u) (h' : Clear A w' u) (j : Fin 2) : A.Agree w w' j u := by
  have hlt : ∀ s, 0 ≤ s → s < u → A.γ w j s = A.γ w' j s := by
    intro s hs hsu
    by_contra hne
    obtain ⟨i, r, hr0, hrs, -, hobs⟩ := hA.information w w' hw hw' hα j s hs hne
    have h1 := h i r hr0 (hrs.trans_lt hsu)
    have h2 := h' i r hr0 (hrs.trans_lt hsu)
    exact hobs (by simp [FetchStrategy.observe, h1.1, h1.2, h2.1, h2.2])
  intro v hv hvu
  rcases hvu.lt_or_eq with hvu | rfl
  · exact hlt v hv hvu
  · rcases hv.eq_or_lt with h0 | h0
    · rw [← h0, hA.start w hw j, hA.start w' hw' j]
    · exact agree_at_limit (hA.speedBounded hw j) (hA.speedBounded hw' j) h0 hlt

/-! ## The lower bound at `α = π` -/

/-- The placement with the exit at `e` and the treasure at the antipodal point. -/
noncomputable def antipodal (e : Point) : FetchInstance := ⟨-e, e, Real.pi⟩

/-- The antipodal placement of a unit vector is a placement at arc distance `π`. -/
theorem antipodal_wellFormed {e : Point} (he : ‖e‖ = 1) : (antipodal e).WellFormed := by
  refine ⟨by simpa [antipodal] using he, he, Real.pi_nonneg, le_rfl, ?_⟩
  change dist e (-e) = 2 * Real.sin (Real.pi / 2)
  rw [Real.sin_pi_div_two, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e, norm_smul, he]
  norm_num

/-- The point `e` is found by robot `i` at time `Y`, before any visit to `e` or `-e`, in the run
in which `e` is the exit; and some robot is at the treasure `-e` by time `3`. -/
structure Find (A : FetchStrategy) (e : Point) (i : Fin 2) (Y : ℝ) : Prop where
  unit : ‖e‖ = 1
  nonneg : 0 ≤ Y
  hit : A.γ (antipodal e) i Y = e
  clear : Clear A (antipodal e) Y
  carrier : ∃ r t, Y ≤ t ∧ t ≤ 3 ∧ A.γ (antipodal e) r t = -e

/-- A deadline of at most `5` at the arc distance `π` gives a find on every line. -/
theorem exists_find {A : FetchStrategy} (hA : A.Admissible .wireless) (hT : A.T Real.pi ≤ 5)
    (hS : ∀ w : FetchInstance, w.WellFormed → w.α = Real.pi → A.Delivers w (A.T Real.pi))
    {e : Point} (he : ‖e‖ = 1) :
    ∃ i Y, Find A e i Y ∨ Find A (-e) i Y := by
  have hdist : ∀ x : Point, ‖x‖ = 1 → dist (-x) x = 2 := by
    intro x hx
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]
    norm_num
  have main : ∀ x : Point, ‖x‖ = 1 → ∃ Y, 0 ≤ Y ∧
      (∃ j, A.γ (antipodal x) j Y = -x ∨ A.γ (antipodal x) j Y = x) ∧
      Clear A (antipodal x) Y ∧ ∃ r t, Y ≤ t ∧ t ≤ 3 ∧ A.γ (antipodal x) r t = -x := by
    intro x hx
    have hw := antipodal_wellFormed hx
    obtain ⟨r, t₁, t₂, h0, h12, h2, hp, -, hq⟩ := hS _ hw rfl
    change A.γ (antipodal x) r t₁ = -x at hp
    change A.γ (antipodal x) r t₂ = x at hq
    obtain ⟨Y, hY0, hYhit, hYmin⟩ := exists_first_visit (γ := A.γ (antipodal x))
      (fun j => hA.speedBounded hw j) (p := -x) (q := x) ⟨t₁, h0, r, Or.inl hp⟩
    refine ⟨Y, hY0, hYhit, hYmin, r, t₁, ?_, ?_, hp⟩
    · by_contra hlt
      exact (hYmin r t₁ h0 (not_le.mp hlt)).1 hp
    · have h := hA.speedBounded hw r t₁ t₂ h0 h12
      rw [hp, hq, hdist x hx] at h
      linarith
  have hne : ‖-e‖ = 1 := by rwa [norm_neg]
  obtain ⟨Y, hY0, ⟨j, hj⟩, hC, hcar⟩ := main e he
  rcases hj with hj | hj
  · obtain ⟨Y', hY0', ⟨j', hj'⟩, hC', hcar'⟩ := main (-e) hne
    rw [neg_neg] at hj' hcar'
    have hw := antipodal_wellFormed he
    have hw' := antipodal_wellFormed hne
    have hYY : Y ≤ Y' := by
      by_contra hlt
      have hlt := not_le.mp hlt
      have hag := agree_of_clear hA hw hw' rfl hY0' (fun i v hv hvY => hC i v hv (hvY.trans hlt))
        hC' j' Y' hY0' le_rfl
      have hc := hC j' Y' hY0' hlt
      rw [hag] at hc
      rcases hj' with h | h
      · exact hc.2 h
      · exact hc.1 h
    have hCY : Clear A (antipodal (-e)) Y := fun i v hv hvY => hC' i v hv (hvY.trans_le hYY)
    have hag := agree_of_clear hA hw hw' rfl hY0 hC hCY j Y hY0 le_rfl
    obtain ⟨r, t, ht, ht3, hr⟩ := hcar'
    exact ⟨j, Y, Or.inr ⟨hne, hY0, by rw [← hag]; exact hj, hCY, r, t, hYY.trans ht, ht3,
      by rw [neg_neg]; exact hr⟩⟩
  · exact ⟨j, Y, Or.inl ⟨he, hY0, hj, hC, hcar⟩⟩

/-- A find is not before time `1`, and not after time `3`. -/
theorem Find.time {A : FetchStrategy} (hA : A.Admissible .wireless) {e : Point} {i : Fin 2} {Y : ℝ}
    (h : Find A e i Y) : 1 ≤ Y ∧ Y ≤ 3 := by
  constructor
  · have hs := hA.speedBounded (antipodal_wellFormed h.unit) i 0 Y le_rfl h.nonneg
    rw [h.hit, hA.start _ (antipodal_wellFormed h.unit) i, dist_zero_left, h.unit] at hs
    linarith
  · obtain ⟨r, t, ht, ht3, -⟩ := h.carrier
    exact ht.trans ht3

/-- The found point, reflected through the centre if robot `1` finds it. -/
noncomputable def refl (i : Fin 2) (e : Point) : Point := sign i • e

/-- **Found points are close.** Of two finds, at times `Y ≤ Y'`, the reflected points are within
`3 - Y` of each other, and within `Y' - Y` if the same robot makes both. -/
theorem Find.dist_le {A : FetchStrategy} (hA : A.Admissible .wireless) {e e' : Point}
    {i i' : Fin 2} {Y Y' : ℝ} (h : Find A e i Y) (h' : Find A e' i' Y') (hYY : Y ≤ Y') :
    dist (refl i e) (refl i' e') ≤ 3 - Y ∧
      (i = i' → dist (refl i e) (refl i' e') ≤ Y' - Y) := by
  have hw := antipodal_wellFormed h.unit
  have hw' := antipodal_wellFormed h'.unit
  have hY3 := (h'.time hA).2
  have hag := agree_of_clear hA hw hw' rfl h.nonneg h.clear
    (fun j v hv hvY => h'.clear j v hv (hvY.trans_le hYY)) i Y h.nonneg le_rfl
  have hi : A.γ (antipodal e') i Y = e := by rw [← hag]; exact h.hit
  have hsign : ∀ (k : Fin 2) (x y : Point), dist (refl k x) (refl k y) = dist x y := by
    intro k x y
    rw [refl, refl, dist_smul₀, Real.norm_eq_abs, abs_sign, one_mul]
  have hsame : i = i' → dist (refl i e) (refl i' e') ≤ Y' - Y := by
    rintro rfl
    have hs := hA.speedBounded hw' i Y Y' h.nonneg hYY
    rw [hi, h'.hit] at hs
    rw [hsign]
    linarith
  refine ⟨?_, hsame⟩
  by_cases hii : i = i'
  · linarith [hsame hii]
  have hflip : refl i' e' = refl i (-e') := by
    have hs : sign i' = - sign i := by
      fin_cases i <;> fin_cases i' <;> simp_all [sign]
    rw [refl, refl, hs, neg_smul, smul_neg]
  rw [hflip, hsign]
  obtain ⟨r, t, ht, ht3, hr⟩ := h'.carrier
  by_cases hri : r = i
  · subst hri
    have hs := hA.speedBounded hw' r Y t h.nonneg (hYY.trans ht)
    rw [hi, hr] at hs
    linarith
  · have hri' : r = i' := by omega
    subst hri'
    have hs := hA.speedBounded hw' r Y' t h'.nonneg ht
    have h2 : dist e' (-e') = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e', norm_smul, h'.unit]
      norm_num
    rw [h'.hit, hr, h2] at hs
    have h3 : dist e (-e') ≤ 2 := by
      calc dist e (-e') ≤ dist e 0 + dist 0 (-e') := dist_triangle _ _ _
        _ = 2 := by rw [dist_zero_right, dist_zero_left, norm_neg, h.unit, h'.unit]; norm_num
    linarith

/-- The squared chord between two signed points of the circle. -/
theorem dist_signed_sq {c d : ℝ} (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (a b : ℝ) :
    dist (c • circlePoint a) (d • circlePoint b) ^ 2 = 2 - 2 * (c * d) * Real.cos (a - b) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, EvacuationDisk.circlePoint_zero,
    EvacuationDisk.circlePoint_one, sq_abs]
  have h1 := Real.cos_sq_add_sin_sq a
  have h2 := Real.cos_sq_add_sin_sq b
  have h3 := Real.cos_sub a b
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> nlinarith

/-- The cosine of `k π / 3` is `± 1/2` when `3` does not divide `k`. -/
theorem cos_sq_third {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) :
    Real.cos (k * Real.pi / 3) ^ 2 = 1 / 4 := by
  have h3 := Real.sin_three_mul (k * Real.pi / 3)
  rw [show 3 * ((k : ℝ) * Real.pi / 3) = k * Real.pi by ring, Real.sin_int_mul_pi] at h3
  have hs : Real.sin (k * Real.pi / 3) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
    have hr : (3 * n : ℝ) = k := by
      have hp := Real.pi_pos.ne'
      field_simp at hn
      linarith
    exact hk ⟨n, by exact_mod_cast hr.symm⟩
  have hq : Real.sin (k * Real.pi / 3) * (3 - 4 * Real.sin (k * Real.pi / 3) ^ 2) = 0 := by
    linarith [h3, show Real.sin (k * Real.pi / 3) * (3 - 4 * Real.sin (k * Real.pi / 3) ^ 2) =
      3 * Real.sin (k * Real.pi / 3) - 4 * Real.sin (k * Real.pi / 3) ^ 3 by ring]
  have h0 := (mul_eq_zero.mp hq).resolve_left hs
  linarith [Real.sin_sq_add_cos_sq (k * Real.pi / 3)]

/-- An angle whose triple has cosine `± 1/2` has a cosine of absolute value at most `0.955`. -/
theorem cos_le_of_third {x s : ℝ} (hs : s = 1 ∨ s = -1) (h : Real.cos (3 * x) ^ 2 = 1 / 4) :
    s * Real.cos x ≤ 955 / 1000 := by
  by_contra hlt
  have hlt := not_le.mp hlt
  rw [Real.cos_three_mul] at h
  set C := Real.cos x
  have hz : (955 / 1000 : ℝ) ^ 2 < C ^ 2 := by
    rcases hs with rfl | rfl <;> nlinarith
  have h1 : (648 / 1000 : ℝ) < 4 * C ^ 2 - 3 := by nlinarith
  have h2 : (4 * C ^ 3 - 3 * C) ^ 2 = C ^ 2 * (4 * C ^ 2 - 3) ^ 2 := by ring
  have h3 : (648 / 1000 : ℝ) ^ 2 < (4 * C ^ 2 - 3) ^ 2 := by nlinarith
  rw [h2] at h
  nlinarith

/-- **At `α = π` two wireless robots need more than time `5`**: Theorem 2.1 of
[Georgiou2019SearchFetch] (p. 6) claims exactly `1 + π - π + 4 sin (π / 2) = 5`. -/
theorem wireless_antipodal_lower {A : FetchStrategy} (hA : A.Admissible .wireless)
    (hS : ∀ w : FetchInstance, w.WellFormed → w.α = Real.pi → A.Delivers w (A.T Real.pi)) :
    5 < A.T Real.pi := by
  by_contra hT
  have hT := not_lt.mp hT
  -- one find on the line at the angle `θ`
  have hfind : ∀ θ : ℝ, ∃ (i : Fin 2) (Y c : ℝ) (e : Point), Find A e i Y ∧
      (c = 1 ∨ c = -1) ∧ refl i e = c • circlePoint θ := by
    intro θ
    obtain ⟨i, Y, h⟩ := exists_find hA hT hS (norm_circlePoint θ)
    have hsi := sign_eq_one_or_neg_one i
    rcases h with h | h
    · exact ⟨i, Y, sign i, _, h, hsi, rfl⟩
    · refine ⟨i, Y, -sign i, _, h, ?_, ?_⟩
      · rcases hsi with h | h <;> rw [h] <;> norm_num
      · rw [refl, smul_neg, neg_smul]
  choose f Y c e hF hc he using hfind
  have hY : ∀ θ, 1 ≤ Y θ := fun θ => ((hF θ).time hA).1
  -- two finds in terms of the angles
  have hfar : ∀ a b, (13 / 10 : ℝ) ≤ Y a → (13 / 10 : ℝ) ≤ Y b →
      2 - 2 * (c a * c b) * Real.cos (a - b) ≤ (17 / 10) ^ 2 := by
    intro a b ha hb
    rw [← dist_signed_sq (hc a) (hc b), ← he a, ← he b]
    have hd : dist (refl (f a) (e a)) (refl (f b) (e b)) ≤ 17 / 10 := by
      rcases le_total (Y a) (Y b) with h | h
      · linarith [((hF a).dist_le hA (hF b) h).1]
      · rw [dist_comm]
        linarith [((hF b).dist_le hA (hF a) h).1]
    exact pow_le_pow_left₀ dist_nonneg hd 2
  have hnear : ∀ a b, Y a < 13 / 10 → Y b < 13 / 10 → f a = f b →
      2 - 2 * (c a * c b) * Real.cos (a - b) < (3 / 10) ^ 2 := by
    intro a b ha hb hab
    rw [← dist_signed_sq (hc a) (hc b), ← he a, ← he b]
    have hd : dist (refl (f a) (e a)) (refl (f b) (e b)) < 3 / 10 := by
      rcases le_total (Y a) (Y b) with h | h
      · linarith [((hF a).dist_le hA (hF b) h).2 hab, hY a]
      · rw [dist_comm]
        linarith [((hF b).dist_le hA (hF a) h).2 hab.symm, hY b]
    exact pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
  -- one line of each triple is searched early
  have hearly : ∀ a : ℝ, ∃ m : Fin 3, Y (a + (m : ℕ) * (Real.pi / 3)) < 13 / 10 := by
    intro a
    by_contra hno
    have hno : ∀ m : Fin 3, (13 / 10 : ℝ) ≤ Y (a + (m : ℕ) * (Real.pi / 3)) := by
      intro m
      by_contra hm
      exact hno ⟨m, not_le.mp hm⟩
    have h10 := hfar _ _ (hno 1) (hno 0)
    have h21 := hfar _ _ (hno 2) (hno 1)
    have h20 := hfar _ _ (hno 2) (hno 0)
    have c1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have c2 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
      rw [Real.cos_two_mul, c1]
      norm_num
    rw [show a + ((1 : Fin 3) : ℕ) * (Real.pi / 3) - (a + ((0 : Fin 3) : ℕ) * (Real.pi / 3)) =
      Real.pi / 3 by simp, c1] at h10
    rw [show a + ((2 : Fin 3) : ℕ) * (Real.pi / 3) - (a + ((1 : Fin 3) : ℕ) * (Real.pi / 3)) =
      Real.pi / 3 by simp; ring, c1] at h21
    rw [show a + ((2 : Fin 3) : ℕ) * (Real.pi / 3) - (a + ((0 : Fin 3) : ℕ) * (Real.pi / 3)) =
      2 * (Real.pi / 3) by simp, c2] at h20
    rcases hc (a + ((0 : Fin 3) : ℕ) * (Real.pi / 3)) with h0 | h0 <;>
    rcases hc (a + ((1 : Fin 3) : ℕ) * (Real.pi / 3)) with h1 | h1 <;>
    rcases hc (a + ((2 : Fin 3) : ℕ) * (Real.pi / 3)) with h2 | h2 <;>
    rw [h0, h1] at h10 <;> rw [h1, h2] at h21 <;> rw [h0, h2] at h20 <;>
    linarith
  -- three triples, two robots
  choose m hm using fun j : Fin 3 => hearly ((j : ℕ) * (Real.pi / 9))
  obtain ⟨j, j', hjj, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin 3 => f ((j : ℕ) * (Real.pi / 9) + (m j : ℕ) * (Real.pi / 3))) (by simp)
  have hn := hnear _ _ (hm j) (hm j') hf
  let k : ℤ := ((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ) + 3 * (((m j : ℕ) : ℤ) - ((m j' : ℕ) : ℤ))
  have hk : ¬ (3 : ℤ) ∣ k := by
    have h1 := j.isLt
    have h2 := j'.isLt
    have h3 : (j : ℕ) ≠ (j' : ℕ) := fun h => hjj (Fin.ext h)
    simp only [k]
    omega
  have hcos := cos_sq_third hk
  have hang : (k : ℝ) * Real.pi / 3 = 3 * ((j : ℕ) * (Real.pi / 9) + (m j : ℕ) * (Real.pi / 3) -
      ((j' : ℕ) * (Real.pi / 9) + (m j' : ℕ) * (Real.pi / 3))) := by
    simp only [k]
    push_cast
    ring
  rw [hang] at hcos
  have hsgn : c ((j : ℕ) * (Real.pi / 9) + (m j : ℕ) * (Real.pi / 3)) *
      c ((j' : ℕ) * (Real.pi / 9) + (m j' : ℕ) * (Real.pi / 3)) = 1 ∨
      c ((j : ℕ) * (Real.pi / 9) + (m j : ℕ) * (Real.pi / 3)) *
      c ((j' : ℕ) * (Real.pi / 9) + (m j' : ℕ) * (Real.pi / 3)) = -1 := by
    rcases hc ((j : ℕ) * (Real.pi / 9) + (m j : ℕ) * (Real.pi / 3)) with h | h <;>
    rcases hc ((j' : ℕ) * (Real.pi / 9) + (m j' : ℕ) * (Real.pi / 3)) with h' | h' <;>
    rw [h, h'] <;> norm_num
  have hle := cos_le_of_third hsgn hcos
  linarith

/-- **The wireless row as the source states it is false**: Theorem 2.1 of
[Georgiou2019SearchFetch] (p. 6) does not hold for every `α ∈ [0, π]`. -/
theorem not_wirelessRow : ¬ WirelessRowUpTo Real.pi := by
  intro h
  obtain ⟨⟨A, hA⟩, -, -, -, -, hsol⟩ := h Real.pi Real.pi_nonneg le_rfl
  have hS : ∀ w : FetchInstance, w.WellFormed → w.α = Real.pi → A.Delivers w (A.T Real.pi) := by
    intro w hw hα
    have hd : A.Delivers w (A.T w.α) := (hsol ⟨w, hw⟩ trivial hα).1
    rwa [hα] at hd
  have hw := antipodal_wellFormed (norm_circlePoint 0)
  have hcost : A.T Real.pi ≤ 1 + Real.pi - Real.pi + 4 * Real.sin (Real.pi / 2) :=
    (hsol ⟨_, hw⟩ trivial rfl).2
  rw [Real.sin_pi_div_two] at hcost
  linarith [wireless_antipodal_lower hA hS]

/-! ## The upper bound for `α ≤ 2π/3`: the algorithm -/

/-- The time of the first find: some robot of the opposite search is at the treasure or the exit. -/
noncomputable def findTime (w : FetchInstance) : ℝ :=
  sInf {t | 0 ≤ t ∧ ∃ j, baseline j t = w.treasure ∨ baseline j t = w.exit}

/-- The treasure is found at the first find. -/
def TreasureFirst (w : FetchInstance) : Prop := ∃ j, baseline j (findTime w) = w.treasure

open Classical in
/-- The robot that makes the first find: at the treasure if one is there, else at the exit. -/
noncomputable def finder (w : FetchInstance) : Fin 2 :=
  if TreasureFirst w then (if baseline 0 (findTime w) = w.treasure then 0 else 1)
  else (if baseline 0 (findTime w) = w.exit then 0 else 1)

open Classical in
/-- The two targets of robot `i` after the first find, made by robot `f` after the search time `x`,
of the treasure (`tr`) or of the exit. The found point is at the angle `sign f * x`; the points at
arc distance `α` from it are at `sign f * (x + α)` and `sign f * (x - α)`. -/
noncomputable def targets (α x : ℝ) (tr : Prop) (f i : Fin 2) : Point × Point :=
  if tr then
    if i = f then (circlePoint (sign f * (x + α)), circlePoint (sign f * (x - α)))
    else (circlePoint (sign i * x), circlePoint (sign i * x))
  else if i = f then
    if x ≤ Real.pi - α then (circlePoint (sign f * (x + α)), circlePoint (sign f * x))
    else (circlePoint (sign i * x), circlePoint (sign i * x))
  else if x ≤ α / 2 then (circlePoint (sign f * (x - α)), circlePoint (sign f * x))
  else if Real.pi - α < x then (circlePoint (sign f * (x + α)), circlePoint (sign f * x))
  else (circlePoint (sign i * x), circlePoint (sign i * x))

/-- Both targets are points of the circle. -/
theorem norm_targets (α x : ℝ) (tr : Prop) (f i : Fin 2) :
    ‖(targets α x tr f i).1‖ ≤ 1 ∧ ‖(targets α x tr f i).2‖ ≤ 1 := by
  unfold targets
  split_ifs <;> exact ⟨(norm_circlePoint _).le, (norm_circlePoint _).le⟩

/-- The path of robot `i`: the opposite search until the first find at time `F`, then its route. -/
noncomputable def walk (α F : ℝ) (tr : Prop) (f i : Fin 2) (t : ℝ) : Point :=
  if t ≤ F then baseline i t
  else route (baseline i F) (targets α (F - 1) tr f i).1 (targets α (F - 1) tr f i).2 (t - F)

/-- **The algorithm**: opposite search from one point, then the routes chosen at the first find.
The deadline is the bound of Theorem 2.1. -/
noncomputable def oppositeFetch : FetchStrategy where
  γ w i t := walk w.α (findTime w) (TreasureFirst w) (finder w) i t
  T α := 1 + Real.pi - α + 4 * Real.sin (α / 2)

/-- The opposite search visits every point of the circle by time `1 + π`. -/
theorem baseline_visits {p : Point} (hp : ‖p‖ = 1) :
    ∃ j t, 0 ≤ t ∧ t ≤ 1 + Real.pi ∧ baseline j t = p := by
  have hp' : p ∈ Metric.sphere (0 : Point) 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hp
  obtain ⟨θ, h0, h2, hθ⟩ := exists_angle p hp'
  change circlePoint θ = p at hθ
  by_cases h : θ ≤ Real.pi
  · refine ⟨0, 1 + θ, by linarith, by linarith, ?_⟩
    rw [baseline_add 0 h0, ← hθ]
    simp [sign]
  · have h := not_le.mp h
    refine ⟨1, 1 + (2 * Real.pi - θ), by linarith, by linarith, ?_⟩
    rw [baseline_add 1 (by linarith), ← hθ, ← circlePoint_period θ (-1)]
    congr 1
    simp [sign]
    ring

/-- The first find: when it is, and that nothing is found before it. -/
theorem findTime_spec {w : FetchInstance} (hw : w.WellFormed) :
    0 ≤ findTime w ∧ findTime w ≤ 1 + Real.pi ∧
      (∃ j, baseline j (findTime w) = w.treasure ∨ baseline j (findTime w) = w.exit) ∧
      ∀ j v, 0 ≤ v → v < findTime w → baseline j v ≠ w.treasure ∧ baseline j v ≠ w.exit := by
  obtain ⟨j₀, t₀, h0, hπ, hj₀⟩ := baseline_visits hw.1
  obtain ⟨Y, hY0, hY, hmin⟩ := exists_first_visit (γ := baseline) baseline_speedBounded
    (p := w.treasure) (q := w.exit) ⟨t₀, h0, j₀, Or.inl hj₀⟩
  have hl : IsLeast {t | 0 ≤ t ∧ ∃ j, baseline j t = w.treasure ∨ baseline j t = w.exit} Y := by
    refine ⟨⟨hY0, hY⟩, ?_⟩
    rintro t ⟨ht0, j, hj⟩
    by_contra hlt
    have h := hmin j t ht0 (not_le.mp hlt)
    exact hj.elim h.1 h.2
  have he : findTime w = Y := hl.csInf_eq
  rw [he]
  exact ⟨hY0, (hl.2 ⟨h0, j₀, Or.inl hj₀⟩).trans hπ, hY, hmin⟩

/-- Until the first find the robots follow the opposite search. -/
theorem fetch_before {w : FetchInstance} (i : Fin 2) {t : ℝ} (ht : t ≤ findTime w) :
    oppositeFetch.γ w i t = baseline i t := by
  change walk _ _ _ _ i t = _
  rw [walk, ite_eq_left ht]

/-- From the first find on the robots follow their routes. -/
theorem fetch_after {w : FetchInstance} (i : Fin 2) {u : ℝ} (hu : 0 ≤ u) :
    oppositeFetch.γ w i (findTime w + u) = route (baseline i (findTime w))
      (targets w.α (findTime w - 1) (TreasureFirst w) (finder w) i).1
      (targets w.α (findTime w - 1) (TreasureFirst w) (finder w) i).2 u := by
  change walk _ _ _ _ i _ = _
  rcases hu.eq_or_lt with rfl | hu
  · rw [walk, add_zero, ite_eq_left le_rfl, route_zero]
  · rw [walk, ite_eq_right (by linarith), add_sub_cancel_left]

/-- Nobody is at the treasure before the first find. -/
theorem fetch_available {w : FetchInstance} (hw : w.WellFormed) {u : ℝ} (hu : u ≤ findTime w) :
    oppositeFetch.TreasureAvailable w u := by
  intro j v hv hvu
  rw [fetch_before j (hvu.le.trans hu)]
  exact ((findTime_spec hw).2.2.2 j v hv (hvu.trans_le hu)).1

/-- If the runs of two placements differ by time `s`, there was news by then (the placement with
the earlier find first). -/
theorem fetch_news {w w' : FetchInstance} (hw : w.WellFormed) (hw' : w'.WellFormed)
    (hα : w.α = w'.α) (hF : findTime w ≤ findTime w') {i : Fin 2} {s : ℝ}
    (hne : oppositeFetch.γ w i s ≠ oppositeFetch.γ w' i s) : oppositeFetch.WirelessNews w w' s := by
  obtain ⟨h0, -, ⟨j₀, hj₀⟩, -⟩ := findTime_spec hw
  have hs : findTime w < s := by
    by_contra hle
    have hle := not_lt.mp hle
    exact hne (by rw [fetch_before i hle, fetch_before i (hle.trans hF)])
  by_contra hno
  have hobs : ∀ j, oppositeFetch.observe w j (findTime w) =
      oppositeFetch.observe w' j (findTime w) := by
    intro j
    by_contra hd
    refine hno ⟨j, findTime w, h0, hs.le, fun v _ hv => ?_, hd⟩
    rw [fetch_before j hv, fetch_before j (hv.trans hF)]
  have hav := fetch_available hw le_rfl
  have hav' := fetch_available hw' hF
  have hT : ∀ j, (baseline j (findTime w) = w.treasure) = (baseline j (findTime w) = w'.treasure) := by
    intro j
    have h := congrArg Prod.fst (hobs j)
    simp only [FetchStrategy.observe, fetch_before j le_rfl, fetch_before j hF, hav, hav', and_true,
      decide_eq_decide] at h
    exact propext h
  have hE : ∀ j, (baseline j (findTime w) = w.exit) = (baseline j (findTime w) = w'.exit) := by
    intro j
    have h := congrArg Prod.snd (hobs j)
    simp only [FetchStrategy.observe, fetch_before j le_rfl, fetch_before j hF,
      decide_eq_decide] at h
    exact propext h
  have hFF : findTime w' = findTime w := by
    refine le_antisymm ?_ hF
    by_contra hlt
    have h := (findTime_spec hw').2.2.2 j₀ _ h0 (not_le.mp hlt)
    rw [hT, hE] at hj₀
    exact hj₀.elim h.1 h.2
  have htr : TreasureFirst w' = TreasureFirst w := by
    unfold TreasureFirst
    rw [hFF]
    simp only [hT]
  have hf : finder w' = finder w := by
    unfold finder
    rw [htr, hFF]
    simp only [hT, hE]
  apply hne
  change walk _ _ _ _ i s = walk _ _ _ _ i s
  rw [hFF, htr, hf, hα]

/-- **The algorithm is admissible** for two wireless robots. -/
theorem oppositeFetch_admissible : oppositeFetch.Admissible .wireless := by
  have hsp : ∀ w : FetchInstance, w.WellFormed → ∀ i, SpeedBounded 1 (oppositeFetch.γ w i) := by
    intro w hw i
    have h0 := (findTime_spec hw).1
    exact speedBounded_concat h0 (baseline_speedBounded i) (route_speed _ _ _ h0)
      (by rw [sub_self, route_zero])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw i
    rw [fetch_before i (findTime_spec hw).1, baseline_origin]
  · intro w hw i s t hs ht
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      simpa using hsp w hw i s t hs hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hst), dist_comm]
      simpa using hsp w hw i t s ht hst
  · intro w hw i t ht
    change ‖walk _ _ _ _ i t‖ ≤ 1
    rw [walk]
    split_ifs
    · exact norm_baseline_le i ht
    · exact norm_route_le (norm_baseline_le i (findTime_spec hw).1) (norm_targets _ _ _ _ _).1
        (norm_targets _ _ _ _ _).2 _
  · intro w w' hw hw' hα i s _ hne
    rcases le_total (findTime w) (findTime w') with h | h
    · exact fetch_news hw hw' hα h hne
    · obtain ⟨j, u, hu0, hus, hag, hobs⟩ := fetch_news hw' hw hα.symm h (Ne.symm hne)
      exact ⟨j, u, hu0, hus, fun v hv hvu => (hag v hv hvu).symm, Ne.symm hobs⟩

/-! ## Geometry and the four inequalities -/

/-- **Where the other point is.** The search finds a point after `x`, and has not seen the other
point `q` before. Then `q` is ahead of the finder and `x ≤ π - α/2`, or behind it and `x ≤ α/2`. -/
theorem other_place {f : Fin 2} {x α : ℝ} {q : Point} (hxπ : x ≤ Real.pi)
    (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (hq : ‖q‖ = 1)
    (hd : dist (circlePoint (sign f * x)) q = 2 * Real.sin (α / 2))
    (hmin : ∀ j v, 0 ≤ v → v < 1 + x → baseline j v ≠ q) :
    (q = circlePoint (sign f * (x + α)) ∧ x ≤ Real.pi - α / 2) ∨
      (q = circlePoint (sign f * (x - α)) ∧ x ≤ α / 2) := by
  have hunseen : ∀ j y, 0 ≤ y → y < x → circlePoint (sign j * y) ≠ q := by
    intro j y hy hyx
    rw [← baseline_add j hy]
    exact hmin j _ (by linarith) (by linarith)
  obtain ⟨g, hg⟩ : ∃ g : Fin 2, sign g = -sign f :=
    ⟨if f = 0 then 1 else 0, by fin_cases f <;> simp [sign]⟩
  have hor : q = circlePoint (sign f * (x + α)) ∨ q = circlePoint (sign f * (x - α)) := by
    have h := other_point hq hd
    rcases sign_eq_one_or_neg_one f with hs | hs <;> rw [hs] at h ⊢
    · simpa only [one_mul] using h
    · rcases h with h | h
      · right
        rw [h]
        congr 1
        ring
      · left
        rw [h]
        congr 1
        ring
  rcases hor with h | h
  · left
    refine ⟨h, ?_⟩
    by_contra hlt
    have hlt := not_le.mp hlt
    apply hunseen g (2 * Real.pi - x - α) (by linarith) (by linarith)
    rw [h, hg]
    rcases sign_eq_one_or_neg_one f with hs | hs <;> rw [hs]
    · rw [← circlePoint_period (1 * (x + α)) (-1)]
      congr 1
      push_cast
      ring
    · rw [← circlePoint_period (-1 * (x + α)) 1]
      congr 1
      push_cast
      ring
  · by_cases hx : x ≤ α / 2
    · exact Or.inr ⟨h, hx⟩
    · have hx := not_le.mp hx
      rcases hα0.eq_or_lt with ha | ha
      · left
        subst ha
        exact ⟨by rw [h, sub_zero, add_zero], by linarith⟩
      · exfalso
        rcases le_total α x with hax | hax
        · exact hunseen f (x - α) (by linarith) (by linarith) h.symm
        · apply hunseen g (α - x) (by linarith) (by linarith)
          rw [h, hg]
          congr 1
          ring

/-- `cos u ≥ 1/2` on `[0, π/3]`. -/
theorem half_le_cos {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos u := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1

/-- `2 sin u - u` increases on `[0, π/3]`. -/
theorem two_sin_sub_mono {v b : ℝ} (h0 : 0 ≤ v) (hvb : v ≤ b) (hb : b ≤ Real.pi / 3) :
    2 * Real.sin v - v ≤ 2 * Real.sin b - b := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => 2 * Real.sin u - u) (2 * Real.cos u - 1) u := fun u =>
    ((Real.hasDerivAt_sin u).const_mul 2).sub (hasDerivAt_id' u)
  have hm : MonotoneOn (fun u => 2 * Real.sin u - u) (Set.Icc 0 (Real.pi / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    linarith [half_le_cos hu.1.le hu.2.le]
  exact hm ⟨h0, hvb.trans hb⟩ ⟨h0.trans hvb, hb⟩ hvb

/-- `3 b + 2 sin (2 b) - 2 sin b ≤ π` on `[0, π/3]`, with equality at `π/3`. -/
theorem carry_both_le {b : ℝ} (h0 : 0 ≤ b) (hb : b ≤ Real.pi / 3) :
    3 * b + 2 * Real.sin (2 * b) - 2 * Real.sin b ≤ Real.pi := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => 3 * u + 2 * Real.sin (2 * u) - 2 * Real.sin u)
      (3 + 2 * (Real.cos (2 * u) * 2) - 2 * Real.cos u) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => 3 * u) 3 u := by
      simpa using (hasDerivAt_id' u).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    exact (h1.add (h2.sin.const_mul 2)).sub ((Real.hasDerivAt_sin u).const_mul 2)
  have hm : MonotoneOn (fun u => 3 * u + 2 * Real.sin (2 * u) - 2 * Real.sin u)
      (Set.Icc 0 (Real.pi / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hd u).deriv, Real.cos_two_mul]
    nlinarith [half_le_cos hu.1.le hu.2.le]
  have h := hm ⟨h0, hb⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hb
  have he : 3 * (Real.pi / 3) + 2 * Real.sin (2 * (Real.pi / 3)) - 2 * Real.sin (Real.pi / 3) =
      Real.pi := by
    rw [Real.sin_two_mul, Real.cos_pi_div_three]
    ring
  exact h.trans he.le

/-! ## Delivery -/

/-- If a robot is at the treasure by the deadline `D`, and every robot that is ever at the treasure
is at the exit at time `D`, then the first robot at the treasure delivers it. -/
theorem delivers_of_all {A : FetchStrategy} {w : FetchInstance}
    (hsp : ∀ j, SpeedBounded 1 (A.γ w j)) {D : ℝ} (hv : ∃ j t, 0 ≤ t ∧ t ≤ D ∧ A.γ w j t = w.treasure)
    (hall : ∀ j, (∀ t, 0 ≤ t → A.γ w j t ≠ w.treasure) ∨ A.γ w j D = w.exit) : A.Delivers w D := by
  obtain ⟨j₀, t₀, h0, hD, hj₀⟩ := hv
  obtain ⟨Y, hY0, ⟨i, hi⟩, hmin⟩ := exists_first_visit hsp (p := w.treasure) (q := w.treasure)
    ⟨t₀, h0, j₀, Or.inl hj₀⟩
  have hi : A.γ w i Y = w.treasure := hi.elim id id
  have hYD : Y ≤ D := by
    by_contra hlt
    exact (hmin j₀ t₀ h0 (hD.trans_lt (not_le.mp hlt))).1 hj₀
  exact ⟨i, Y, D, hY0, hYD, le_rfl, hi, fun j v hv hvY => (hmin j v hv hvY).1,
    (hall i).resolve_left (fun h => h Y hY0 hi)⟩

/-- **Every placement at arc distance `α ≤ 2π/3` is solved by the bound of Theorem 2.1.** -/
theorem oppositeFetch_delivers {w : FetchInstance} (hw : w.WellFormed)
    (hα : w.α ≤ 2 * Real.pi / 3) : oppositeFetch.Delivers w (oppositeFetch.T w.α) := by
  obtain ⟨hF0, hFπ, ⟨j₀, hj₀⟩, hmin⟩ := findTime_spec hw
  have hπ := Real.pi_pos
  have hα0 := hw.2.2.1
  have hαπ := hw.2.2.2.1
  have hsp : ∀ j, SpeedBounded 1 (oppositeFetch.γ w j) := fun j =>
    oppositeFetch_admissible.speedBounded hw j
  -- the search time `x`
  obtain ⟨x, hx⟩ : ∃ x, findTime w = 1 + x := ⟨findTime w - 1, by ring⟩
  have hx0 : 0 ≤ x := by
    have h := baseline_speedBounded j₀ 0 _ le_rfl hF0
    have hn : ‖baseline j₀ (findTime w)‖ = 1 := by
      rcases hj₀ with h | h <;> rw [h]
      exacts [hw.1, hw.2.1]
    rw [baseline_origin, dist_zero_left, hn] at h
    linarith
  have hxπ : x ≤ Real.pi := by linarith
  have hx1 : findTime w - 1 = x := by linarith
  have hb : ∀ i, baseline i (findTime w) = circlePoint (sign i * x) := by
    intro i
    rw [hx, baseline_add i hx0]
  have hT : oppositeFetch.T w.α = findTime w + (Real.pi - w.α - x + 4 * Real.sin (w.α / 2)) := by
    rw [hx]
    change 1 + Real.pi - w.α + 4 * Real.sin (w.α / 2) = _
    ring
  have hch0 : 0 ≤ Real.sin (w.α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- the chords from the found point
  have hsf := sign_eq_one_or_neg_one (finder w)
  have dIB : dist (circlePoint (sign (finder w) * x)) (circlePoint (sign (finder w) * (x + w.α))) =
      2 * Real.sin (w.α / 2) := by
    apply chord_eq _ (by linarith) (by linarith)
    rcases hsf with h | h <;> rw [h]
    · right; ring
    · left; ring
  have dIC : dist (circlePoint (sign (finder w) * x)) (circlePoint (sign (finder w) * (x - w.α))) =
      2 * Real.sin (w.α / 2) := by
    apply chord_eq _ (by linarith) (by linarith)
    rcases hsf with h | h <;> rw [h]
    · left; ring
    · right; ring
  by_cases htr : TreasureFirst w
  · -- the treasure is found first
    have hfT : baseline (finder w) (findTime w) = w.treasure := by
      unfold finder
      rw [ite_eq_left htr]
      split_ifs with h
      · exact h
      · obtain ⟨j, hj⟩ := htr
        have : j = 1 := by
          fin_cases j
          · exact absurd hj h
          · rfl
        rwa [this] at hj
    have hTx : w.treasure = circlePoint (sign (finder w) * x) := by rw [← hfT, hb]
    have hplace := other_place (f := finder w) hxπ hα0 hαπ hw.2.1
      (by rw [← hTx, dist_comm]; exact hw.2.2.2.2)
      (fun j v hv hvx => (hmin j v hv (by rwa [hx])).2)
    have hrun : ∀ u, 0 ≤ u → oppositeFetch.γ w (finder w) (findTime w + u) =
        route (circlePoint (sign (finder w) * x)) (circlePoint (sign (finder w) * (x + w.α)))
          (circlePoint (sign (finder w) * (x - w.α))) u := by
      intro u hu
      rw [fetch_after _ hu, hb, hx1]
      simp only [targets, ite_eq_left htr, ite_true]
    rcases hplace with ⟨hE, hxB⟩ | ⟨hE, hxC⟩
    · refine ⟨finder w, findTime w, findTime w + 2 * Real.sin (w.α / 2), hF0, by linarith, ?_,
        by rw [fetch_before _ le_rfl, hfT], fetch_available hw le_rfl, ?_⟩
      · have h := two_sin_sub_mono le_rfl (by linarith : 0 ≤ w.α / 2) (by linarith)
        rw [Real.sin_zero] at h
        rw [hT]
        linarith
      · rw [hrun _ (by linarith), ← dIB, route_mid, hE]
    · have dBC : dist (circlePoint (sign (finder w) * (x + w.α)))
          (circlePoint (sign (finder w) * (x - w.α))) = 2 * Real.sin w.α := by
        apply chord_eq _ hα0 hαπ
        rcases hsf with h | h <;> rw [h]
        · left; ring
        · right; ring
      have hsα : 0 ≤ Real.sin w.α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ
      refine ⟨finder w, findTime w, findTime w + (2 * Real.sin (w.α / 2) + 2 * Real.sin w.α), hF0,
        by linarith, ?_, by rw [fetch_before _ le_rfl, hfT], fetch_available hw le_rfl, ?_⟩
      · have h := carry_both_le (by linarith : 0 ≤ w.α / 2) (by linarith)
        rw [show 2 * (w.α / 2) = w.α by ring] at h
        rw [hT]
        linarith
      · rw [hrun _ (by linarith), route_end _ _ _ (by rw [dIB, dBC]), hE]
  · -- only the exit is found
    have hnoT : ∀ j, baseline j (findTime w) ≠ w.treasure := fun j h => htr ⟨j, h⟩
    have hfE : baseline (finder w) (findTime w) = w.exit := by
      unfold finder
      rw [ite_eq_right htr]
      split_ifs with h
      · exact h
      · have hj := hj₀.resolve_left (hnoT j₀)
        have : j₀ = 1 := by
          fin_cases j₀
          · exact absurd hj h
          · rfl
        rwa [this] at hj
    have hEx : w.exit = circlePoint (sign (finder w) * x) := by rw [← hfE, hb]
    have hplace := other_place (f := finder w) hxπ hα0 hαπ hw.1
      (by rw [← hEx]; exact hw.2.2.2.2)
      (fun j v hv hvx => (hmin j v hv (by rwa [hx])).1)
    have hxB : x ≤ Real.pi - w.α / 2 := by
      rcases hplace with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
    have hstay : ∀ i, (∀ u, 0 ≤ u → oppositeFetch.γ w i (findTime w + u) =
        baseline i (findTime w)) → ∀ t, 0 ≤ t → oppositeFetch.γ w i t ≠ w.treasure := by
      intro i h t ht
      rcases lt_or_ge t (findTime w) with htF | htF
      · rw [fetch_before i htF.le]
        exact (hmin i t ht htF).1
      · have h' := h (t - findTime w) (by linarith)
        rw [add_sub_cancel] at h'
        rw [h']
        exact hnoT i
    -- the finder
    have hf1 : x ≤ Real.pi - w.α → ∀ u, 0 ≤ u → oppositeFetch.γ w (finder w) (findTime w + u) =
        route (circlePoint (sign (finder w) * x)) (circlePoint (sign (finder w) * (x + w.α)))
          (circlePoint (sign (finder w) * x)) u := by
      intro hxa u hu
      rw [fetch_after _ hu, hb, hx1]
      simp only [targets, ite_eq_right htr, ite_true, ite_eq_left hxa]
    have hf2 : ¬ x ≤ Real.pi - w.α → ∀ u, 0 ≤ u → oppositeFetch.γ w (finder w) (findTime w + u) =
        baseline (finder w) (findTime w) := by
      intro hxa u hu
      rw [fetch_after _ hu, hb, hx1]
      simp only [targets, ite_eq_right htr, ite_true, ite_eq_right hxa]
      exact route_stay _ _
    -- the other robot
    have hg1 : ∀ i, i ≠ finder w → x ≤ w.α / 2 → ∀ u, 0 ≤ u →
        oppositeFetch.γ w i (findTime w + u) =
        route (circlePoint (sign i * x)) (circlePoint (sign (finder w) * (x - w.α)))
          (circlePoint (sign (finder w) * x)) u := by
      intro i hi hxa u hu
      rw [fetch_after _ hu, hb, hx1]
      simp only [targets, ite_eq_right htr, ite_eq_right hi, ite_eq_left hxa]
    have hg2 : ∀ i, i ≠ finder w → ¬ x ≤ w.α / 2 → Real.pi - w.α < x → ∀ u, 0 ≤ u →
        oppositeFetch.γ w i (findTime w + u) =
        route (circlePoint (sign i * x)) (circlePoint (sign (finder w) * (x + w.α)))
          (circlePoint (sign (finder w) * x)) u := by
      intro i hi hxa hxb u hu
      rw [fetch_after _ hu, hb, hx1]
      simp only [targets, ite_eq_right htr, ite_eq_right hi, ite_eq_right hxa, ite_eq_left hxb]
    have hg3 : ∀ i, i ≠ finder w → ¬ x ≤ w.α / 2 → ¬ Real.pi - w.α < x → ∀ u, 0 ≤ u →
        oppositeFetch.γ w i (findTime w + u) = baseline i (findTime w) := by
      intro i hi hxa hxb u hu
      rw [fetch_after _ hu, hb, hx1]
      simp only [targets, ite_eq_right htr, ite_eq_right hi, ite_eq_right hxa, ite_eq_right hxb]
      exact route_stay _ _
    -- the chords of the other robot
    have dDC : ∀ i, i ≠ finder w → x ≤ w.α / 2 → dist (circlePoint (sign i * x))
        (circlePoint (sign (finder w) * (x - w.α))) = 2 * Real.sin (w.α / 2 - x) := by
      intro i hi hxa
      apply chord_eq _ (by linarith) (by linarith)
      rw [sign_of_ne hi]
      rcases hsf with h | h <;> rw [h]
      · left; ring
      · right; ring
    have dDB : ∀ i, i ≠ finder w → dist (circlePoint (sign i * x))
        (circlePoint (sign (finder w) * (x + w.α))) = 2 * Real.sin (x + w.α / 2) := by
      intro i hi
      apply chord_eq _ (by linarith) (by linarith)
      rw [sign_of_ne hi]
      rcases hsf with h | h <;> rw [h]
      · right; ring
      · left; ring
    have costC : x ≤ w.α / 2 → 2 * Real.sin (w.α / 2 - x) ≤ 2 * Real.sin (w.α / 2) := by
      intro _
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := w.α / 2 - x) (y := w.α / 2)
        (by linarith) (by linarith) (by linarith)
      linarith
    have costB : Real.pi - w.α < x →
        2 * Real.sin (x + w.α / 2) ≤ Real.pi - w.α - x + 2 * Real.sin (w.α / 2) := by
      intro hxa
      have h := two_sin_sub_mono (v := Real.pi - (x + w.α / 2)) (b := w.α / 2) (by linarith)
        (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at h
      linarith
    obtain ⟨g, hg⟩ : ∃ g : Fin 2, g ≠ finder w := exists_ne _
    rw [hT]
    refine delivers_of_all hsp ?_ ?_
    · rcases hplace with ⟨hP, -⟩ | ⟨hP, hxC⟩
      · by_cases hxa : x ≤ Real.pi - w.α
        · refine ⟨finder w, findTime w + 2 * Real.sin (w.α / 2), by linarith, by linarith, ?_⟩
          rw [hf1 hxa _ (by linarith), ← dIB, route_mid, hP]
        · have hxa' := not_le.mp hxa
          have hs0 : 0 ≤ Real.sin (x + w.α / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          refine ⟨g, findTime w + 2 * Real.sin (x + w.α / 2), by linarith,
            by linarith [costB hxa'], ?_⟩
          rw [hg2 g hg (by intro h; linarith) hxa' _ (by linarith), ← dDB g hg, route_mid, hP]
      · have hs0 : 0 ≤ Real.sin (w.α / 2 - x) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        refine ⟨g, findTime w + 2 * Real.sin (w.α / 2 - x), by linarith,
          by linarith [costC hxC], ?_⟩
        rw [hg1 g hg hxC _ (by linarith), ← dDC g hg hxC, route_mid, hP]
    · intro i
      by_cases hi : i = finder w
      · subst hi
        by_cases hxa : x ≤ Real.pi - w.α
        · right
          rw [hf1 hxa _ (by linarith), route_end _ _ _ (by
            rw [dist_comm (circlePoint (sign (finder w) * (x + w.α))), dIB]; linarith), hEx]
        · left
          exact hstay _ (hf2 hxa)
      · by_cases hxa : x ≤ w.α / 2
        · right
          rw [hg1 i hi hxa _ (by linarith), route_end _ _ _ (by
            rw [dist_comm (circlePoint (sign (finder w) * (x - w.α))), dIC, dDC i hi hxa]
            linarith [costC hxa]), hEx]
        · by_cases hxb : Real.pi - w.α < x
          · right
            have hs0 : 0 ≤ Real.sin (x + w.α / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            rw [hg2 i hi hxa hxb _ (by linarith [costB hxb]), route_end _ _ _ (by
              rw [dist_comm (circlePoint (sign (finder w) * (x + w.α))), dIB, dDB i hi]
              linarith [costB hxb]), hEx]
          · left
            exact hstay _ (hg3 i hi hxa hxb)

/-- **Theorem 2.1 of [Georgiou2019SearchFetch] (p. 6) for every `α ∈ [0, 2π/3]`**: two wireless
robots bring the treasure to the exit by time `1 + π - α + 4 sin (α / 2)`. -/
theorem wireless_upTo : WirelessRowUpTo (2 * Real.pi / 3) := by
  intro α h0 h1
  obtain ⟨w₀, hw₀⟩ := slice_nonempty α h0 (by linarith [Real.pi_pos])
  refine ⟨⟨oppositeFetch, oppositeFetch_admissible⟩, trivial, trivial, trivial,
    ⟨w₀, trivial, hw₀⟩, ?_⟩
  intro w _ hw
  have hw : w.1.α = α := hw
  refine ⟨oppositeFetch_delivers w.2 (by rw [hw]; exact h1), ?_⟩
  change 1 + Real.pi - w.1.α + 4 * Real.sin (w.1.α / 2) ≤ _
  rw [hw]

/-- The bound row `fetch_two_wireless_0` is false. -/
theorem not_obligation_Georgiou2019SearchFetch_fetch_two_wireless_0_at_model :
    ¬ Claims.evacuation.obligation_Georgiou2019SearchFetch_fetch_two_wireless_0_at_model :=
  not_wirelessRow

end MobilityMatters.Survey.EvacuationRows.Fetch
