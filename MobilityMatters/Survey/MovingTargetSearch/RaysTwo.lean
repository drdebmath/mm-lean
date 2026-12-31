module

public import MobilityMatters.Techniques.Excursions.Ends
public import MobilityMatters.Techniques.Excursions.Rays
public import MobilityMatters.Survey.MovingTargetSearch.RaysLowerM
public import MobilityMatters.Survey.MovingTargetSearch.Strategies
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoF2fAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoSrAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoF2fAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoF2fAwaySpeed

@[expose] public section

/-!
# Moving-target search on `m` rays: two robots with paired excursions

Two robots on the star of `m` rays, a target moving away from the origin.  The robots make
**paired excursions**: excursion `j` lasts from `E_j` to `E_{j+1}` (`E_0 = 0`, increasing);
during it robot `i ∈ {0, 1}` goes out on ray `(2j + i) mod m` to the depth
`(E_{j+1} - E_j)/2` and back (`basePt`: the depth is the distance `ePos` from the time to the
nearest end).  Any `⌈m/2⌉` consecutive excursions visit every ray (`kVisit_spec`).  Let `K` be
an excursion on the target's ray in which the robot there reaches the target on its way out
(`hcatch`); at the end `E_{K+1}` of that excursion both robots are at the origin, where they
meet (so the other robot learns the ray), and both run down the target: capture at
`(E_{K+1} + d)/(1-u)`, ratio `(E_{K+1} + d)/d` (`raysTwo_claim`).  The strategy needs only
face-to-face communication, so it works for every communication model.

* **`d` known** (`E_j = d (a_j - 2)`, `a_j = 2^(2^j)`, `a_{j+1} = a_j²`): `K` is the first
  excursion on the target's ray from the first `k₀` with `a_{k₀} ≥ 2M + 2`, `M = 1/(1-u)`;
  `a_{k₀} ≤ 16 M²` and `K + 1 ≤ k₀ + ⌈m/2⌉`, so the ratio is at most
  `a_{k₀}^(2^⌈m/2⌉) ≤ 16^(2^⌈m/2⌉) M^(2^(⌈m/2⌉+1))`: for even `m` the survey's
  `1 + O(M^(2^((m+2)/2)) log² M)` ([Jawhar2026Capturing, Theorem 2.2], row 37).
* **nothing known** (`E_j = a_j - 2`): `k₀` the first with `a_{k₀} ≥ 4 max(d, M) + 1`; the
  ratio is at most `1 + 25^(2^⌈m/2⌉) N^(2^(⌈m/2⌉+1)) / d`, `N = max(d, M)`: for even `m`
  within `1 + O(N^(2^((m+4)/2)) log² N log log N)` ([Jawhar2026Capturing, Theorem 2.3],
  row 38), and for odd `m` within
  `O(M) + O((log log N / (d(1-u))) log² N N^(2^((m+3)/2)))` ([Jawhar2026Capturing,
  Theorem 3.5], row 44).

These are not the sources' algorithms (they guess the speed round by round); the rows are
O-bounds whose constant may depend on `m`, which these strategies meet.

* **`u` known, `m = 2n` even** (`E_j = 2(q^j - 1)/(q - 1)`, `q = (n+1)(1+u)/(n(1-u))`): this
  is [Jawhar2026Capturing, Algorithm 1], and the ratio is exactly the survey's
  `1 + (m+2)^((m+2)/2)(1+u)^(m/2)/(m^(m/2)(1-u)^((m+2)/2))` (`rays_speed_upper`, row 36).
-/

namespace MobilityMatters.Survey.MovingTargetSearch.RaysTwo

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (Communication Learns rayPoint starPlane)
open MobilityMatters.Survey.MovingTargetSearch.Models
open MobilityMatters.Survey.MovingTargetSearch.Proofs
open MobilityMatters.Techniques.Excursions
/-! ## Excursions with general ends (`exIdx`, `ePos`: `Techniques/Excursions/Ends.lean`)

The common walk `basePt`, its unit speed `basePt_lip`, `dist_rayPoint_le`, the ray schedule
`kVisit`/`kVisit_spec` and the growth bounds (`pow_le_log_bound`, `pow_le_loglog_bound`, …) moved
verbatim to `Techniques/Excursions/Rays.lean` (hub task 4675); they are re-exported at the end of
this file. -/


/-! ## The strategy -/

/-- **Paired excursions on `m` rays**, with the ends `E w`, the last excursion `K w`, and the
claimed ratio `T`.  After the end of excursion `K w`, both robots run along the target's
ray. -/
noncomputable def raysTwo (E : MTInstance → ℕ → ℝ) (K : MTInstance → ℕ)
    (T : MTInstance → ℝ) : MTStrategy where
  k := 2
  senders := ∅
  γ w i t := if t ≤ E w (K w + 1) then basePt w.m (E w) i t
    else rayPoint w.m w.ray (t - E w (K w + 1))
  T := T

/-- The ratio the strategy claims. -/
noncomputable def raysRatio (E : MTInstance → ℕ → ℝ) (K : MTInstance → ℕ) (w : MTInstance) :
    ℝ := (E w (K w + 1) + w.d) / w.d

/-- For a target moving away from the origin (`w.toward = false`), its position at time `t` is the point on its ray at distance `w.d + w.u * t` from the origin: `targetPos w t = rayPoint w.m w.ray (w.d + w.u * t)`. -/
lemma targetPos_away {w : MTInstance} (h : w.toward = false) (t : ℝ) :
    targetPos w t = rayPoint w.m w.ray (w.d + w.u * t) := by
  simp [targetPos, targetDist, h]

/-- **Paired excursions capture every target moving away within `raysRatio`**, as soon as,
in excursion `K w`, a robot is on the target's ray and reaches the target on its way out. -/
theorem raysTwo_claim (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .rays) (hdir : axes.direction = .away)
    (E : MTInstance → ℕ → ℝ) (K : MTInstance → ℕ)
    (hE0 : ∀ w, WellFormed axes w → E w 0 = 0)
    (hEm : ∀ w, WellFormed axes w → StrictMono (E w))
    (hEu : ∀ w, WellFormed axes w → ∀ t, ∃ j, t < E w (j + 1))
    (hknown : ∀ w w', WellFormed axes w → WellFormed axes w' →
      SameKnown axes.knowledge w w' → E w = E w')
    (hray : ∀ w, WellFormed axes w → ∃ i : Fin 2, (2 * K w + (i : ℕ)) % w.m = w.ray)
    (hcatch : ∀ w, WellFormed axes w →
      w.d + w.u * E w (K w) ≤ (1 - w.u) * ((E w (K w + 1) - E w (K w)) / 2))
    (D : (assemble axes goal).World → Prop) (f : (assemble axes goal).World → ℝ)
    (hex : ∃ w : (assemble axes goal).World, D w)
    (hT : ∀ w : (assemble axes goal).World, D w → raysRatio E K w.1 ≤ f w) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite D f := by
  have hwf : ∀ w, WellFormed axes w → 2 ≤ w.m ∧ w.ray < w.m ∧ 1 ≤ w.d ∧ 0 ≤ w.u ∧
      w.u < 1 ∧ w.toward = false ∧ w.k = 2 := by
    intro w hw
    have hdm := hw.2.1
    rw [hdom] at hdm
    have ht := away_of_wf hdir hw
    have hk := hw.1
    rw [hrob] at hk
    exact ⟨hdm.1, hdm.2, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2 ht, ht, hk⟩
  have hEnn : ∀ w, WellFormed axes w → ∀ j, 0 ≤ E w j := fun w hw j => by
    rw [← hE0 w hw]; exact (hEm w hw).monotone (Nat.zero_le j)
  set alg := raysTwo E K (raysRatio E K) with halg
  -- the meeting on the way out of excursion `K`
  have hmeet : ∀ w, WellFormed axes w →
      ∃ (j : Fin 2) (v : ℝ), 0 ≤ v ∧ v ≤ E w (K w + 1) ∧ Met alg w j v := by
    intro w hw
    obtain ⟨-, -, hd, hu, hu1, ht, -⟩ := hwf w hw
    obtain ⟨i, hi⟩ := hray w hw
    have hv : 0 < 1 - w.u := by linarith
    have hc := hcatch w hw
    have hE := hEnn w hw (K w)
    have hlt := (hEm w hw) (Nat.lt_succ_self (K w))
    set t₁ := (w.d + E w (K w)) / (1 - w.u) with ht₁
    have h1 : E w (K w) ≤ t₁ := by rw [ht₁, le_div_iff₀ hv]; nlinarith
    have h2 : t₁ ≤ E w (K w) + (E w (K w + 1) - E w (K w)) / 2 := by
      rw [ht₁, div_le_iff₀ hv]; nlinarith
    have h3 : t₁ < E w (K w + 1) := by linarith
    refine ⟨i, t₁, hE.trans h1, h3.le, ?_⟩
    show (if t₁ ≤ E w (K w + 1) then basePt w.m (E w) i t₁
      else rayPoint w.m w.ray (t₁ - E w (K w + 1))) = targetPos w t₁
    rw [ite_eq_left h3.le, basePt, exIdx_eq (hE0 w hw) (hEm w hw) (hEu w hw) (hE.trans h1) h1 h3, hi,
      ePos_leg (hEm w hw).monotone (K w) h1 h2, targetPos_away ht]
    congr 1
    rw [ht₁]
    field_simp
    ring
  have hlearn : ∀ w, WellFormed axes w → ∀ (i : Fin 2) (s : ℝ), E w (K w + 1) < s →
      ∃ (j : Fin 2) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧
        (Learns axes.communication alg.senders (alg.γ w) j i v s ∧ Met alg w j v) := by
    intro w hw i s hs
    obtain ⟨j, v, hv0, hva, hm⟩ := hmeet w hw
    refine ⟨j, v, hv0, hva.trans hs.le, learns_of_faceToFace _
      (Or.inr ⟨E w (K w + 1), hva, hs.le, ?_⟩) (hva.trans hs.le), hm⟩
    show (if E w (K w + 1) ≤ E w (K w + 1) then basePt w.m (E w) j (E w (K w + 1))
      else _) = (if E w (K w + 1) ≤ E w (K w + 1) then basePt w.m (E w) i (E w (K w + 1))
      else _)
    rw [ite_eq_left le_rfl, ite_eq_left le_rfl, basePt_at, basePt_at]
  have hadm : Admissible axes alg := by
    refine ⟨by rw [hrob]; rfl, ?_, ?_, ?_, ?_⟩
    · intro w hw i
      show (if (0 : ℝ) ≤ E w (K w + 1) then basePt w.m (E w) i 0 else _) = 0
      rw [ite_eq_left (hEnn w hw _), ← hE0 w hw, basePt_at]
    · intro w hw i s t hs hst
      show dist (if s ≤ E w (K w + 1) then basePt w.m (E w) i s
          else rayPoint w.m w.ray (s - E w (K w + 1)))
        (if t ≤ E w (K w + 1) then basePt w.m (E w) i t
          else rayPoint w.m w.ray (t - E w (K w + 1))) ≤ 1 * (t - s)
      rw [one_mul]
      have hl := fun {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) =>
        basePt_lip (E := E w) w.m (hE0 w hw) (hEm w hw) (hEu w hw) i ha hab
      by_cases ht : t ≤ E w (K w + 1)
      · rw [ite_eq_left (hst.trans ht), ite_eq_left ht]; exact hl hs hst
      · rw [ite_eq_right ht]
        by_cases hs' : s ≤ E w (K w + 1)
        · rw [ite_eq_left hs']
          have h1 := hl hs hs'
          rw [basePt_at] at h1
          have h2 := dist_triangle (basePt w.m (E w) i s) 0
            (rayPoint w.m w.ray (t - E w (K w + 1)))
          rw [dist_comm 0, dist_rayPoint_zero, abs_of_nonneg (by linarith)] at h2
          linarith
        · rw [ite_eq_right hs', dist_rayPoint_same, abs_sub_comm]
          rw [abs_of_nonneg (by linarith)]; linarith
    · intro w hw i t _
      show (if t ≤ E w (K w + 1) then basePt w.m (E w) i t
          else rayPoint w.m w.ray (t - E w (K w + 1))) ∈ starPlane w.m
      split_ifs with h
      · exact ⟨_, _, rfl, ePos_nonneg _ _⟩
      · exact ⟨_, _, rfl, by linarith⟩
    · intro w w' hw hw' hsame i s _ hne
      by_cases h1 : E w (K w + 1) < s
      · obtain ⟨j, v, hv0, hvs, hl, hm⟩ := hlearn w hw i s h1
        exact ⟨j, v, hv0, hvs, Or.inl ⟨hl, hm⟩⟩
      by_cases h2 : E w' (K w' + 1) < s
      · obtain ⟨j, v, hv0, hvs, hl, hm⟩ := hlearn w' hw' i s h2
        exact ⟨j, v, hv0, hvs, Or.inr ⟨hl, hm⟩⟩
      exfalso
      push Not at h1 h2
      apply hne
      show (if s ≤ E w (K w + 1) then basePt w.m (E w) i s else _) =
        (if s ≤ E w' (K w' + 1) then basePt w'.m (E w') i s else _)
      rw [ite_eq_left h1, ite_eq_left h2, hsame.2.1, hknown w w' hw hw' hsame]
  refine ⟨⟨alg, hadm⟩, trivial, trivial, trivial, ?_, ?_⟩
  · obtain ⟨w, hD⟩ := hex
    exact ⟨w, (hwf w.1 w.2).2.2.2.2.2.2, hD⟩
  rintro ⟨w, hw⟩ _ hD
  obtain ⟨-, -, hd, hu, hu1, ht, -⟩ := hwf w hw
  have hv : 0 < 1 - w.u := by linarith
  have hE := hEnn w hw (K w + 1)
  have hgt : E w (K w + 1) < (E w (K w + 1) + w.d) / (1 - w.u) := by
    rw [lt_div_iff₀ hv]; nlinarith
  refine ⟨⟨(E w (K w + 1) + w.d) / (1 - w.u), by positivity, ?_, fun i => ?_⟩, hT ⟨w, hw⟩ hD⟩
  · show (E w (K w + 1) + w.d) / (1 - w.u) ≤ raysRatio E K w * optTime w
    rw [raysRatio, optTime_away ht]
    apply le_of_eq
    field_simp
  · show (if (E w (K w + 1) + w.d) / (1 - w.u) ≤ E w (K w + 1) then _ else
      rayPoint w.m w.ray ((E w (K w + 1) + w.d) / (1 - w.u) - E w (K w + 1))) = _
    rw [ite_eq_right (not_le.2 hgt), targetPos_away ht]
    congr 1
    field_simp
    ring

/-! ## The doubly exponential ends

The lemmas `aSeq_add`, `aSeq_strictMono`, `exEnd_strictMono`, `exEnd_unbounded` and
`aSeq_visit_le` moved verbatim to `Techniques/Excursions/Rays.lean` (hub task 4699); they are
re-exported at the end of this file. -/

/-- The facts of a well-formed instance of a variant with two robots on rays, away. -/
lemma wf_rays {axes : MTAxes} (hrob : axes.robots = .two) (hdom : axes.domain = .rays)
    (hdir : axes.direction = .away) {w : MTInstance} (hw : WellFormed axes w) :
    2 ≤ w.m ∧ w.ray < w.m ∧ 1 ≤ w.d ∧ 0 ≤ w.u ∧ w.u < 1 ∧ w.k = 2 := by
  have hdm := hw.2.1
  rw [hdom] at hdm
  have hk := hw.1
  rw [hrob] at hk
  exact ⟨hdm.1, hdm.2, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2 (away_of_wf hdir hw), hk⟩

/-- A well-formed instance on `m ≥ 2` rays. -/
lemma rays_instance {axes : MTAxes} (hrob : axes.robots = .two) (hdom : axes.domain = .rays)
    (hdir : axes.direction = .away) {m : ℕ} (hm : 2 ≤ m) :
    WellFormed axes ⟨2, m, 0, false, 1, 0⟩ := by
  refine ⟨?_, ?_, ?_, le_rfl, le_rfl, fun _ => by norm_num⟩
  · rw [hrob]; rfl
  · rw [hdom]; exact ⟨hm, by show 0 < m; omega⟩
  · rw [hdir]; rfl

/-- The common hypotheses of the doubly exponential ends `c (a_j - 2)`. -/
lemma exEnd_hyps {axes : MTAxes} (hrob : axes.robots = .two) (hdom : axes.domain = .rays)
    (hdir : axes.direction = .away) (c : MTInstance → ℝ) (hc : ∀ w, WellFormed axes w → 0 < c w)
    (k₀ : MTInstance → ℕ) :
    (∀ w, WellFormed axes w → (fun w => exEnd (c w)) w 0 = 0) ∧
    (∀ w, WellFormed axes w → StrictMono ((fun w => exEnd (c w)) w)) ∧
    (∀ w, WellFormed axes w → ∀ t, ∃ j, t < (fun w => exEnd (c w)) w (j + 1)) ∧
    (∀ w, WellFormed axes w → ∃ i : Fin 2,
      (2 * (fun w => kVisit w.m w.ray (k₀ w)) w + (i : ℕ)) % w.m = w.ray) := by
  refine ⟨fun w _ => exEnd_zero _, fun w hw => exEnd_strictMono (hc w hw),
    fun w hw t => exEnd_unbounded (hc w hw) t, fun w hw => ?_⟩
  obtain ⟨hm, hr, -⟩ := wf_rays hrob hdom hdir hw
  exact (kVisit_spec (by omega) hr (k₀ w)).2.2

/-- **Two robots that know `d`, on an even number of rays** (any communication): the ratio
`1 + C(m) max(1, M^(2^((m+2)/2)) log² M)`, `M = 1/(1-u)` ([Jawhar2026Capturing, Theorem 2.2]
for the bound; the strategy gives `16^(2^(m/2)) M^(2^(m/2+1))`). -/
theorem rays_distance_upper (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .rays) (hdir : axes.direction = .away)
    (hkn : knowsDistance axes.knowledge = true) :
    ∃ C : ℕ → ℝ, RClaimAt (assemble axes goal) (Bound.finite) (Bound.finite) (Bound.finite) (fun w => Even ((assemble axes goal).edges w)) (fun w => (1 : ℝ) + C ((assemble axes goal).edges w) * max 1 ((((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w))) ^ (((2 : ℝ) ^ ((((((assemble axes goal).edges w : ℕ) : ℝ) + (2 : ℝ)) / (2 : ℝ)) : ℝ)) : ℝ)) * (Real.log (((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)))) ^ 2))) := by
  have hc : ∀ w, WellFormed axes w → 0 < w.d := fun w hw => by
    linarith [(wf_rays hrob hdom hdir hw).2.2.1]
  obtain ⟨h0, hsm, hub, hray⟩ := exEnd_hyps hrob hdom hdir (fun w => w.d) hc kDist
  refine ⟨fun m => 16 ^ (2 ^ ((m + 1) / 2)) * 3 ^ (2 ^ ((m + 1) / 2 + 1)),
    raysTwo_claim axes goal hrob hdom hdir (fun w => exEnd w.d)
      (fun w => kVisit w.m w.ray (kDist w)) h0 hsm hub ?_ hray ?_ _ _ ?_ ?_⟩
  · intro w w' _ _ hsame
    show exEnd w.d = exEnd w'.d
    rw [hsame.2.2.1 hkn]
  · intro w hw
    obtain ⟨hm, hr, hd, hu, hu1, -⟩ := wf_rays hrob hdom hdir hw
    have hK := (kVisit_spec (by omega) hr (kDist w)).1
    have ha := Nat.find_spec (exists_aSeq_ge (2 * (1 / (1 - w.u)) + 2))
    show w.d + w.u * exEnd w.d (kVisit w.m w.ray (kDist w)) ≤
      (1 - w.u) * ((exEnd w.d (kVisit w.m w.ray (kDist w) + 1) -
        exEnd w.d (kVisit w.m w.ray (kDist w))) / 2)
    simp only [exEnd, aSeq_succ]
    exact catch_dist (by linarith) hu hu1 (ha.trans (aSeq_mono hK))
  · exact ⟨⟨_, rays_instance hrob hdom hdir (le_refl 2)⟩, ⟨1, rfl⟩⟩
  · rintro ⟨w, hw⟩ hD
    change Even w.m at hD
    obtain ⟨hm, hr, hd, hu, hu1, -⟩ := wf_rays hrob hdom hdir hw
    have hv : 0 < 1 - w.u := by linarith
    have hM : 1 ≤ 1 / (1 - w.u) := by rw [le_div_iff₀ hv]; linarith
    set M := 1 / (1 - w.u) with hMdef
    set H := (w.m + 1) / 2 with hH
    set K := kVisit w.m w.ray (kDist w) with hKdef
    have hK := (kVisit_spec (by omega) hr (kDist w)).2.1
    have hA := aSeq_visit_le (x := 2 * M + 2) (by linarith) (H := H) (K := K) hK
    have hx : (2 * M + 2) ^ (2 ^ (H + 1)) ≤ (4 * M) ^ (2 ^ (H + 1)) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h4 : (4 * M) ^ (2 ^ (H + 1)) = 16 ^ (2 ^ H) * M ^ (2 ^ (H + 1)) := by
      rw [mul_pow, show (2 : ℕ) ^ (H + 1) = 2 * 2 ^ H by ring, pow_mul]; norm_num
    have hP := pow_le_log_bound (2 ^ (H + 1)) hM
    have hexp : ((((w.m : ℕ) : ℝ) + 2) / 2) = ((H + 1 : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := hD
      have : H = j := by rw [hH, hj]; omega
      rw [this, hj]; push_cast; ring
    show raysRatio (fun w => exEnd w.d) (fun w => kVisit w.m w.ray (kDist w)) w ≤
      1 + 16 ^ (2 ^ ((w.m + 1) / 2)) * 3 ^ (2 ^ ((w.m + 1) / 2 + 1)) *
        max 1 ((1 / (1 - w.u)) ^ ((2 : ℝ) ^ ((((w.m : ℕ) : ℝ) + 2) / 2)) *
          Real.log (1 / (1 - w.u)) ^ 2)
    rw [two_rpow_half hexp, Real.rpow_natCast, ← hMdef, ← hH]
    have hr' : raysRatio (fun w => exEnd w.d) (fun w => kVisit w.m w.ray (kDist w)) w =
        aSeq (K + 1) - 1 := by
      simp only [raysRatio, exEnd]; rw [← hKdef]; field_simp; ring
    rw [hr']
    have h16 : (0 : ℝ) ≤ 16 ^ (2 ^ H) := by positivity
    have := mul_le_mul_of_nonneg_left hP h16
    nlinarith

/-- **Two robots that know nothing, on an even number of rays** (any communication): the ratio
`1 + C(m) max(1, N^(2^((m+4)/2)) log² N log log N)`, `N = max(d, 1/(1-u))`
([Jawhar2026Capturing, Theorem 2.3] for the bound). -/
theorem rays_none_even_upper (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .rays) (hdir : axes.direction = .away) :
    ∃ C : ℕ → ℝ, RClaimAt (assemble axes goal) (Bound.finite) (Bound.finite) (Bound.finite) (fun w => Even ((assemble axes goal).edges w)) (fun w => (1 : ℝ) + C ((assemble axes goal).edges w) * max 1 ((((max ((assemble axes goal).realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)))) ^ (((2 : ℝ) ^ ((((((assemble axes goal).edges w : ℕ) : ℝ) + (4 : ℝ)) / (2 : ℝ)) : ℝ)) : ℝ)) * (Real.log ((max ((assemble axes goal).realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w))))) ^ 2)) * Real.log (Real.log ((max ((assemble axes goal).realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)))))))) := by
  obtain ⟨h0, hsm, hub, hray⟩ := exEnd_hyps hrob hdom hdir (fun _ => 1) (fun _ _ => one_pos)
    kNone
  refine ⟨fun m => 25 ^ (2 ^ ((m + 1) / 2)) * 27 ^ (2 ^ ((m + 1) / 2 + 2)),
    raysTwo_claim axes goal hrob hdom hdir (fun _ => exEnd 1)
      (fun w => kVisit w.m w.ray (kNone w)) h0 hsm hub (fun _ _ _ _ _ => rfl) hray ?_ _ _ ?_ ?_⟩
  · intro w hw
    obtain ⟨hm, hr, hd, hu, hu1, -⟩ := wf_rays hrob hdom hdir hw
    have hK := (kVisit_spec (by omega) hr (kNone w)).1
    have ha := Nat.find_spec (exists_aSeq_ge (4 * max w.d (1 / (1 - w.u)) + 1))
    show w.d + w.u * exEnd 1 (kVisit w.m w.ray (kNone w)) ≤
      (1 - w.u) * ((exEnd 1 (kVisit w.m w.ray (kNone w) + 1) -
        exEnd 1 (kVisit w.m w.ray (kNone w))) / 2)
    simp only [exEnd, aSeq_succ]
    exact catch_none hd hu hu1 (ha.trans (aSeq_mono hK))
  · exact ⟨⟨_, rays_instance hrob hdom hdir (le_refl 2)⟩, ⟨1, rfl⟩⟩
  · rintro ⟨w, hw⟩ hD
    change Even w.m at hD
    obtain ⟨hm, hr, hd, hu, hu1, -⟩ := wf_rays hrob hdom hdir hw
    have hv : 0 < 1 - w.u := by linarith
    set N := max w.d (1 / (1 - w.u)) with hNdef
    have hN : 1 ≤ N := hd.trans (le_max_left _ _)
    set H := (w.m + 1) / 2 with hH
    set K := kVisit w.m w.ray (kNone w) with hKdef
    have hK := (kVisit_spec (by omega) hr (kNone w)).2.1
    have hA := aSeq_visit_le (x := 4 * N + 1) (by linarith) (H := H) (K := K) hK
    have hx : (4 * N + 1) ^ (2 ^ (H + 1)) ≤ (5 * N) ^ (2 ^ (H + 1)) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h4 : (5 * N) ^ (2 ^ (H + 1)) = 25 ^ (2 ^ H) * N ^ (2 ^ (H + 1)) := by
      rw [mul_pow, show (2 : ℕ) ^ (H + 1) = 2 * 2 ^ H by ring, pow_mul]; norm_num
    have hNN : N ^ (2 ^ (H + 1)) ≤ N ^ (2 ^ (H + 2)) :=
      pow_le_pow_right₀ hN (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hP := pow_le_loglog_bound (2 ^ (H + 2)) hN
    have hexp : ((((w.m : ℕ) : ℝ) + 4) / 2) = ((H + 2 : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := hD
      have : H = j := by rw [hH, hj]; omega
      rw [this, hj]; push_cast; ring
    show raysRatio (fun _ => exEnd 1) (fun w => kVisit w.m w.ray (kNone w)) w ≤
      1 + 25 ^ (2 ^ ((w.m + 1) / 2)) * 27 ^ (2 ^ ((w.m + 1) / 2 + 2)) *
        max 1 (max w.d (1 / (1 - w.u)) ^ ((2 : ℝ) ^ ((((w.m : ℕ) : ℝ) + 4) / 2)) *
          Real.log (max w.d (1 / (1 - w.u))) ^ 2 * Real.log (Real.log (max w.d (1 / (1 - w.u)))))
    rw [two_rpow_half hexp, Real.rpow_natCast, ← hNdef, ← hH]
    have h2 := two_le_aSeq (K + 1)
    have hr' : raysRatio (fun _ => exEnd 1) (fun w => kVisit w.m w.ray (kNone w)) w =
        (aSeq (K + 1) - 2) / w.d + 1 := by
      simp only [raysRatio, exEnd]; rw [← hKdef]; field_simp
    have hdiv : (aSeq (K + 1) - 2) / w.d ≤ aSeq (K + 1) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [hr']
    have h25 : (0 : ℝ) ≤ 25 ^ (2 ^ H) := by positivity
    have := mul_le_mul_of_nonneg_left hP h25
    have := mul_le_mul_of_nonneg_left hNN h25
    nlinarith

/-- **Two robots that know nothing, on an odd number of rays** (any communication): the
ratio `C(m) max(1, M) + C(m) max(1, (log log N / (d(1-u))) log² N N^(2^((m+3)/2)))`
([Jawhar2026Capturing, Theorem 3.5] for the bound; the strategy gives
`1 + 25^(2^((m+1)/2)) N^(2^((m+3)/2)) / d`). -/
theorem rays_none_odd_upper (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .rays) (hdir : axes.direction = .away) :
    ∃ C : ℕ → ℝ, RClaimAt (assemble axes goal) (Bound.finite) (Bound.finite) (Bound.finite) (fun w => Odd ((assemble axes goal).edges w)) (fun w => C ((assemble axes goal).edges w) * max 1 ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w))) + C ((assemble axes goal).edges w) * max 1 (((Real.log (Real.log ((max ((assemble axes goal).realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)))))) / (((assemble axes goal).realParam .targetDist w) * ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)))) * (Real.log ((max ((assemble axes goal).realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w))))) ^ 2)) * ((max ((assemble axes goal).realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)))) ^ (((2 : ℝ) ^ ((((((assemble axes goal).edges w : ℕ) : ℝ) + (3 : ℝ)) / (2 : ℝ)) : ℝ)) : ℝ)))) := by
  obtain ⟨h0, hsm, hub, hray⟩ := exEnd_hyps hrob hdom hdir (fun _ => 1) (fun _ _ => one_pos)
    kNone
  refine ⟨fun m => 1 + 25 ^ (2 ^ ((m + 1) / 2)) * 27 ^ (2 ^ ((m + 1) / 2 + 1)),
    raysTwo_claim axes goal hrob hdom hdir (fun _ => exEnd 1)
      (fun w => kVisit w.m w.ray (kNone w)) h0 hsm hub (fun _ _ _ _ _ => rfl) hray ?_ _ _ ?_ ?_⟩
  · intro w hw
    obtain ⟨hm, hr, hd, hu, hu1, -⟩ := wf_rays hrob hdom hdir hw
    have hK := (kVisit_spec (by omega) hr (kNone w)).1
    have ha := Nat.find_spec (exists_aSeq_ge (4 * max w.d (1 / (1 - w.u)) + 1))
    show w.d + w.u * exEnd 1 (kVisit w.m w.ray (kNone w)) ≤
      (1 - w.u) * ((exEnd 1 (kVisit w.m w.ray (kNone w) + 1) -
        exEnd 1 (kVisit w.m w.ray (kNone w))) / 2)
    simp only [exEnd, aSeq_succ]
    exact catch_none hd hu hu1 (ha.trans (aSeq_mono hK))
  · exact ⟨⟨_, rays_instance hrob hdom hdir (show 2 ≤ 3 by norm_num)⟩, ⟨1, rfl⟩⟩
  · rintro ⟨w, hw⟩ hD
    change Odd w.m at hD
    obtain ⟨hm, hr, hd, hu, hu1, -⟩ := wf_rays hrob hdom hdir hw
    have hv : 0 < 1 - w.u := by linarith
    set N := max w.d (1 / (1 - w.u)) with hNdef
    have hN : 1 ≤ N := hd.trans (le_max_left _ _)
    have hM1 : 1 ≤ 1 / (1 - w.u) := by rw [le_div_iff₀ hv]; linarith
    set H := (w.m + 1) / 2 with hH
    set K := kVisit w.m w.ray (kNone w) with hKdef
    set n := 2 ^ (H + 1) with hn
    have hK := (kVisit_spec (by omega) hr (kNone w)).2.1
    have hA := aSeq_visit_le (x := 4 * N + 1) (by linarith) (H := H) (K := K) hK
    have hx : (4 * N + 1) ^ n ≤ (5 * N) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h4 : (5 * N) ^ n = 25 ^ (2 ^ H) * N ^ n := by
      rw [hn, mul_pow, show (2 : ℕ) ^ (H + 1) = 2 * 2 ^ H by ring, pow_mul]; norm_num
    have hexp : ((((w.m : ℕ) : ℝ) + 3) / 2) = ((H + 1 : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := hD
      have : H = j + 1 := by rw [hH, hj]; omega
      rw [this, hj]; push_cast; ring
    show raysRatio (fun _ => exEnd 1) (fun w => kVisit w.m w.ray (kNone w)) w ≤
      (1 + 25 ^ (2 ^ ((w.m + 1) / 2)) * 27 ^ (2 ^ ((w.m + 1) / 2 + 1))) * max 1 (1 / (1 - w.u)) +
      (1 + 25 ^ (2 ^ ((w.m + 1) / 2)) * 27 ^ (2 ^ ((w.m + 1) / 2 + 1))) *
        max 1 (Real.log (Real.log (max w.d (1 / (1 - w.u)))) / (w.d * (1 - w.u)) *
          Real.log (max w.d (1 / (1 - w.u))) ^ 2 *
            max w.d (1 / (1 - w.u)) ^ ((2 : ℝ) ^ ((((w.m : ℕ) : ℝ) + 3) / 2)))
    rw [two_rpow_half hexp, Real.rpow_natCast, ← hNdef, ← hH, ← hn]
    have h2 := two_le_aSeq (K + 1)
    have hr' : raysRatio (fun _ => exEnd 1) (fun w => kVisit w.m w.ray (kNone w)) w =
        (aSeq (K + 1) - 2) / w.d + 1 := by
      simp only [raysRatio, exEnd]; rw [← hKdef]; field_simp
    rw [hr']
    set B : ℝ := 25 ^ (2 ^ H) with hB
    have hB0 : 0 ≤ B := by positivity
    have h27 : (1 : ℝ) ≤ 27 ^ n := one_le_pow₀ (by norm_num)
    set C : ℝ := 1 + B * 27 ^ n with hC
    have hBC : B ≤ C := by nlinarith
    have hmaxM := le_max_left 1 (1 / (1 - w.u))
    set X := Real.log (Real.log N) / (w.d * (1 - w.u)) * Real.log N ^ 2 * N ^ n with hX
    have hmaxX := le_max_left 1 X
    have hmaxX' := le_max_right 1 X
    have hd0 : 0 < w.d := by linarith
    -- `(a - 2)/d ≤ B N^n / d`
    have hAd : (aSeq (K + 1) - 2) / w.d ≤ B * N ^ n / w.d :=
      div_le_div_of_nonneg_right (by linarith) hd0.le
    by_cases hN27 : N ≤ 27
    · have hNn : N ^ n ≤ 27 ^ n := pow_le_pow_left₀ (by linarith) hN27 n
      have hBd : B * N ^ n / w.d ≤ B * 27 ^ n := by
        rw [div_le_iff₀ hd0]
        have : B * N ^ n ≤ B * 27 ^ n := mul_le_mul_of_nonneg_left hNn hB0
        have : 0 ≤ B * 27 ^ n := by positivity
        nlinarith
      have hC0 : 0 ≤ C := by positivity
      have : C ≤ C * max 1 (1 / (1 - w.u)) := le_mul_of_one_le_right hC0 hmaxM
      have : 0 ≤ C * max 1 X := mul_nonneg hC0 (by linarith)
      linarith
    · push Not at hN27
      obtain ⟨hl, hll⟩ := log_loglog_ge hN27
      have hNn : 0 < N ^ n := pow_pos (by linarith) n
      -- `N^n / d ≤ X`
      have hdu : w.d * (1 - w.u) ≤ w.d := by nlinarith
      have hdu0 : 0 < w.d * (1 - w.u) := by positivity
      have hq : 1 / w.d ≤ Real.log (Real.log N) / (w.d * (1 - w.u)) := by
        rw [div_le_div_iff₀ hd0 hdu0]; nlinarith
      have hl2 : 1 ≤ Real.log N ^ 2 := by nlinarith
      have hq2 : 1 / w.d ≤ Real.log (Real.log N) / (w.d * (1 - w.u)) * Real.log N ^ 2 := by
        have : 0 ≤ Real.log (Real.log N) / (w.d * (1 - w.u)) := le_trans (by positivity) hq
        nlinarith
      have hNX : N ^ n / w.d ≤ X := by
        rw [hX, div_eq_mul_one_div, mul_comm (N ^ n)]
        exact mul_le_mul_of_nonneg_right hq2 hNn.le
      have : B * N ^ n / w.d ≤ C * max 1 X := by
        rw [mul_div_assoc]
        have := mul_le_mul_of_nonneg_left (hNX.trans hmaxX') hB0
        have : B * max 1 X ≤ C * max 1 X :=
          mul_le_mul_of_nonneg_right hBC (by linarith)
        linarith
      have : 1 ≤ C * max 1 (1 / (1 - w.u)) := by
        have h1C : (1 : ℝ) ≤ C := by
          have : 0 ≤ B * 27 ^ n := by positivity
          linarith
        exact h1C.trans (le_mul_of_one_le_right (by linarith) hmaxM)
      linarith

/-! ## The rows -/

namespace Rows

/-- **[Jawhar2026Capturing, Theorem 2.2] (bound)**: two face-to-face robots knowing `d`, `m`
even: `1 + O_m(M^(2^((m+2)/2)) log² M)`. -/
theorem obligation_Jawhar2026Capturing_rays_two_f2f_away_distance_0 :
    Claims.moving_target_search.obligation_Jawhar2026Capturing_rays_two_f2f_away_distance_0
      model_rays_two_f2f_away_distance model_rays_two_f2f_away_distance_assumptions := by
  unfold Claims.moving_target_search.obligation_Jawhar2026Capturing_rays_two_f2f_away_distance_0
  exact rays_distance_upper axes_rays_two_f2f_away_distance familyGoal rfl rfl rfl rfl

/-- **[Jawhar2026Capturing, Theorem 2.3] (bound)**: two face-to-face robots knowing nothing,
`m` even: `1 + O_m(N^(2^((m+4)/2)) log² N log log N)`. -/
theorem obligation_Jawhar2026Capturing_rays_two_f2f_away_none_0 :
    Claims.moving_target_search.obligation_Jawhar2026Capturing_rays_two_f2f_away_none_0
      model_rays_two_f2f_away_none model_rays_two_f2f_away_none_assumptions := by
  unfold Claims.moving_target_search.obligation_Jawhar2026Capturing_rays_two_f2f_away_none_0
  exact rays_none_even_upper axes_rays_two_f2f_away_none familyGoal rfl rfl rfl

/-- **[Jawhar2026Capturing, Theorem 3.5] (bound)**: a sender and a receiver knowing nothing,
`m` odd. -/
theorem obligation_Jawhar2026Capturing_rays_two_sr_away_none_0 :
    Claims.moving_target_search.obligation_Jawhar2026Capturing_rays_two_sr_away_none_0
      model_rays_two_sr_away_none model_rays_two_sr_away_none_assumptions := by
  unfold Claims.moving_target_search.obligation_Jawhar2026Capturing_rays_two_sr_away_none_0
  exact rays_none_odd_upper axes_rays_two_sr_away_none familyGoal rfl rfl rfl

end Rows

/-! ## A known speed, an even number of rays: the exact ratio [Jawhar2026Capturing, Theorem 2.1]

With `m = 2n` rays and `u` known, the excursion `j` goes out to `q^j`,
`q = (n+1)(1+u)/(n(1-u))` (the ends are `E_j = 2(q^j - 1)/(q - 1)`).  `K` is the first
excursion on the target's ray in which the robot there reaches it on its way out
(`d + u E_K ≤ (1-u) q^K`).  Since `(1-u) q^j - u E_j = (q^j (1+u)/n + 2u)/(q - 1)`, when
`K ≥ n` the previous visit of the ray, at `K - n`, missed: `d > q^(K-n) (1+u)/(n (q-1))`, and
`E_{K+1} ≤ 2 q^(K+1)/(q-1)` gives the ratio `1 + E_{K+1}/d ≤ 1 + 2n q^(n+1)/(1+u)`, which is
the survey's `1 + (m+2)^((m+2)/2) (1+u)^(m/2) / (m^(m/2) (1-u)^((m+2)/2))`; when `K < n`,
`E_{K+1} ≤ E_n ≤ 2n q^n ≤ 2n q^(n+1)/(1+u)` and `d ≥ 1`. -/

section geometric

variable {n : ℕ} {u q : ℝ}

/-- The expansion factor `q = (n+1)(1+u)/(n(1-u))`. -/
noncomputable def gq (w : MTInstance) : ℝ :=
  (((w.m / 2 : ℕ) : ℝ) + 1) * (1 + w.u) / (((w.m / 2 : ℕ) : ℝ) * (1 - w.u))

/-- For the expansion factor `q = (n + 1)(1 + u) / (n (1 - u))`, with `n ≥ 1` and speed `0 ≤ u < 1`, we have `1 < q`. -/
lemma gq_gt_one (hn : 1 ≤ n) (hu : 0 ≤ u) (hu1 : u < 1)
    (hq : q = ((n : ℝ) + 1) * (1 + u) / ((n : ℝ) * (1 - u))) : 1 < q := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hq, lt_div_iff₀ (by apply mul_pos <;> linarith)]; nlinarith

/-- For the expansion factor `q = (n + 1)(1 + u) / (n (1 - u))`, with `n ≥ 1` and speed `0 ≤ u < 1`, we have `1 + u ≤ q` (since `q - (1 + u) = (1 + u)(1 + n u) / (n (1 - u)) ≥ 0`). -/
lemma gq_ge (hn : 1 ≤ n) (hu : 0 ≤ u) (hu1 : u < 1)
    (hq : q = ((n : ℝ) + 1) * (1 + u) / ((n : ℝ) * (1 - u))) : 1 + u ≤ q := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ (1 + u) * (1 + n * u) := by positivity
  rw [hq, le_div_iff₀ (by apply mul_pos <;> linarith)]; nlinarith

/-- The margin of the catch condition: `(1-u) q^j - u E_j = (q^j (1+u)/n + 2u)/(q - 1)`. -/
lemma gEnd_margin (hn : 1 ≤ n) (hu : 0 ≤ u) (hu1 : u < 1)
    (hq : q = ((n : ℝ) + 1) * (1 + u) / ((n : ℝ) * (1 - u))) (j : ℕ) :
    (1 - u) * q ^ j - u * gEnd q j = (q ^ j * (1 + u) / n + 2 * u) / (q - 1) := by
  have hq1 := gq_gt_one hn hu hu1 hq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu0 : (1 : ℝ) - u ≠ 0 := by linarith
  have hq0 : q - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hkey : (1 - u) * q * n = ((n : ℝ) + 1) * (1 + u) := by
    rw [hq]; field_simp
  unfold gEnd
  rw [eq_div_iff hq0]
  field_simp
  linear_combination (q ^ j) * hkey

/-- A sufficient catch condition. -/
lemma gEnd_catch (hn : 1 ≤ n) (hu : 0 ≤ u) (hu1 : u < 1)
    (hq : q = ((n : ℝ) + 1) * (1 + u) / ((n : ℝ) * (1 - u))) {d : ℝ} {j : ℕ}
    (h : d ≤ q ^ j * (1 + u) / n / (q - 1)) : d + u * gEnd q j ≤ (1 - u) * q ^ j := by
  have hq1 := gq_gt_one hn hu hu1 hq
  have hm := gEnd_margin hn hu hu1 hq j
  have : q ^ j * (1 + u) / n / (q - 1) ≤ (q ^ j * (1 + u) / n + 2 * u) / (q - 1) := by
    rw [div_le_div_iff_of_pos_right (by linarith)]; linarith
  linarith

/-- The catch condition fails: `d > q^j (1+u)/(n (q - 1))`. -/
lemma gEnd_miss (hn : 1 ≤ n) (hu : 0 ≤ u) (hu1 : u < 1)
    (hq : q = ((n : ℝ) + 1) * (1 + u) / ((n : ℝ) * (1 - u))) {d : ℝ} {j : ℕ}
    (h : ¬ d + u * gEnd q j ≤ (1 - u) * q ^ j) : q ^ j * (1 + u) / n / (q - 1) < d := by
  have hq1 := gq_gt_one hn hu hu1 hq
  have hm := gEnd_margin hn hu hu1 hq j
  have : q ^ j * (1 + u) / n / (q - 1) ≤ (q ^ j * (1 + u) / n + 2 * u) / (q - 1) := by
    rw [div_le_div_iff_of_pos_right (by linarith)]; linarith
  push Not at h
  linarith

/-- `E_n ≤ 2n q^(n+1)/(1+u)`. -/
lemma gEnd_first (hn : 1 ≤ n) (hu : 0 ≤ u) (hu1 : u < 1)
    (hq : q = ((n : ℝ) + 1) * (1 + u) / ((n : ℝ) * (1 - u))) :
    gEnd q n ≤ 2 * n * q ^ (n + 1) / (1 + u) := by
  have hq1 := gq_gt_one hn hu hu1 hq
  have hqu := gq_ge hn hu hu1 hq
  have hgeom : gEnd q n = 2 * ∑ i ∈ Finset.range n, q ^ i := by
    rw [gEnd, mul_div_assoc, geom_sum_eq (by linarith)]
  have hsum : ∑ i ∈ Finset.range n, q ^ i ≤ n * q ^ n := by
    have := Finset.sum_le_card_nsmul (Finset.range n) (fun i => q ^ i) (q ^ n)
      (fun i hi => pow_le_pow_right₀ hq1.le (Finset.mem_range.1 hi).le)
    simpa using this
  rw [hgeom, le_div_iff₀ (by linarith)]
  have hqn : 0 < q ^ n := pow_pos (by linarith) n
  have : (n : ℝ) * q ^ n * (1 + u) ≤ n * q ^ (n + 1) := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ n * q ^ n := by positivity
    nlinarith
  nlinarith

/-- The survey's ratio, minus one, is `2n q^(n+1)/(1+u)`. -/
lemma gq_ratio (hn : 1 ≤ n) (hu : 0 ≤ u) (hu1 : u < 1)
    (hq : q = ((n : ℝ) + 1) * (1 + u) / ((n : ℝ) * (1 - u))) :
    2 * n * q ^ (n + 1) / (1 + u) =
      (2 * (n : ℝ) + 2) ^ (n + 1) * (1 + u) ^ n / ((2 * (n : ℝ)) ^ n * (1 - u) ^ (n + 1)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) - u ≠ 0 := by linarith
  have h2 : (1 : ℝ) + u ≠ 0 := by linarith
  have h3 : (n : ℝ) ≠ 0 := by linarith
  rw [hq, div_pow, mul_pow, mul_pow, show 2 * (n : ℝ) + 2 = 2 * ((n : ℝ) + 1) by ring, mul_pow,
    mul_pow, pow_succ (1 + u), pow_succ (n : ℝ), pow_succ (2 : ℝ)]
  field_simp

end geometric

/-- **Two robots that know `u`, on an even number `m` of rays** (any communication): exactly the
ratio `1 + (m+2)^((m+2)/2) (1+u)^(m/2) / (m^(m/2) (1-u)^((m+2)/2))` of [Jawhar2026Capturing,
Algorithm 1, Theorem 2.1]. -/
theorem rays_speed_upper (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .rays) (hdir : axes.direction = .away)
    (hkn : knowsSpeed axes.knowledge = true) :
    RClaimAt (assemble axes goal) (Bound.finite) (Bound.finite) (Bound.finite) (fun w => Even ((assemble axes goal).edges w)) (fun w => (1 : ℝ) + (((((((assemble axes goal).edges w : ℕ) : ℝ) + (2 : ℝ)) ^ ((((((assemble axes goal).edges w : ℕ) : ℝ) + (2 : ℝ)) / (2 : ℝ)) : ℝ)) * (((1 : ℝ) + ((assemble axes goal).realParam .targetSpeed w)) ^ (((((assemble axes goal).edges w : ℕ) : ℝ) / (2 : ℝ)) : ℝ))) / (((((assemble axes goal).edges w : ℕ) : ℝ) ^ (((((assemble axes goal).edges w : ℕ) : ℝ) / (2 : ℝ)) : ℝ)) * (((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)) ^ ((((((assemble axes goal).edges w : ℕ) : ℝ) + (2 : ℝ)) / (2 : ℝ)) : ℝ))))) := by
  classical
  -- the facts of an instance
  have hfacts : ∀ w, WellFormed axes w → 1 ≤ w.m / 2 ∧ 0 ≤ w.u ∧ w.u < 1 ∧
      gq w = (((w.m / 2 : ℕ) : ℝ) + 1) * (1 + w.u) / (((w.m / 2 : ℕ) : ℝ) * (1 - w.u)) := by
    intro w hw
    obtain ⟨hm, -, -, hu, hu1, -⟩ := wf_rays hrob hdom hdir hw
    exact ⟨by omega, hu, hu1, rfl⟩
  have hq1 : ∀ w, WellFormed axes w → 1 < gq w := fun w hw => by
    obtain ⟨hn, hu, hu1, hq⟩ := hfacts w hw
    exact gq_gt_one hn hu hu1 hq
  -- the excursion of the capture
  have hexK : ∀ w, ∃ j, WellFormed axes w → (∃ i : Fin 2, (2 * j + (i : ℕ)) % w.m = w.ray) ∧
      w.d + w.u * gEnd (gq w) j ≤ (1 - w.u) * gq w ^ j := by
    intro w
    by_cases hw : WellFormed axes w
    · obtain ⟨hn, hu, hu1, hq⟩ := hfacts w hw
      obtain ⟨hm, hr, hd, -⟩ := wf_rays hrob hdom hdir hw
      have hq1' := hq1 w hw
      have hn' : (1 : ℝ) ≤ ((w.m / 2 : ℕ) : ℝ) := by exact_mod_cast hn
      obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt
        (w.d * ((w.m / 2 : ℕ) : ℝ) * (gq w - 1) / (1 + w.u)) hq1'
      obtain ⟨-, -, hvis⟩ := kVisit_spec (m := w.m) (by omega) hr j₀
      refine ⟨kVisit w.m w.ray j₀, fun _ => ⟨hvis, gEnd_catch hn hu hu1 hq ?_⟩⟩
      have hle : gq w ^ j₀ ≤ gq w ^ kVisit w.m w.ray j₀ :=
        pow_le_pow_right₀ hq1'.le (kVisit_spec (m := w.m) (by omega) hr j₀).1
      rw [div_lt_iff₀ (by linarith)] at hj₀
      rw [le_div_iff₀ (by linarith), le_div_iff₀ (by linarith)]
      nlinarith
    · exact ⟨0, fun h => absurd h hw⟩
  set K : MTInstance → ℕ := fun w => Nat.find (hexK w) with hK
  refine raysTwo_claim axes goal hrob hdom hdir (fun w => gEnd (gq w)) K
    (fun w _ => gEnd_zero _) (fun w hw => gEnd_strictMono (hq1 w hw))
    (fun w hw => gEnd_unbounded (hq1 w hw)) ?_ ?_ ?_ _ _ ?_ ?_
  · intro w w' _ _ hsame
    show gEnd (gq w) = gEnd (gq w')
    unfold gq
    rw [hsame.2.1, hsame.2.2.2 hkn]
  · intro w hw
    exact (Nat.find_spec (hexK w) hw).1
  · intro w hw
    have := (Nat.find_spec (hexK w) hw).2
    show w.d + w.u * gEnd (gq w) (K w) ≤
      (1 - w.u) * ((gEnd (gq w) (K w + 1) - gEnd (gq w) (K w)) / 2)
    rw [gEnd_succ (hq1 w hw)]
    linarith
  · exact ⟨⟨_, rays_instance hrob hdom hdir (le_refl 2)⟩, ⟨1, rfl⟩⟩
  · rintro ⟨w, hw⟩ hD
    change Even w.m at hD
    obtain ⟨hn, hu, hu1, hq⟩ := hfacts w hw
    obtain ⟨hm, hr, hd, -⟩ := wf_rays hrob hdom hdir hw
    set n := w.m / 2 with hndef
    set q := gq w with hqdef
    have hq1' : 1 < q := hq1 w hw
    have hqu := gq_ge hn hu hu1 hq
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmn : w.m = 2 * n := by obtain ⟨j, hj⟩ := hD; omega
    -- the survey's ratio
    have he1 : ((((w.m : ℕ) : ℝ) + 2) / 2) = ((n + 1 : ℕ) : ℝ) := by
      rw [hmn]; push_cast; ring
    have he2 : (((w.m : ℕ) : ℝ) / 2) = ((n : ℕ) : ℝ) := by
      rw [hmn]; push_cast; ring
    have hmR : ((w.m : ℕ) : ℝ) = 2 * (n : ℝ) := by rw [hmn]; push_cast; ring
    show raysRatio (fun w => gEnd (gq w)) K w ≤
      1 + (((w.m : ℕ) : ℝ) + 2) ^ ((((w.m : ℕ) : ℝ) + 2) / 2) *
        (1 + w.u) ^ (((w.m : ℕ) : ℝ) / 2) /
        (((w.m : ℕ) : ℝ) ^ (((w.m : ℕ) : ℝ) / 2) * (1 - w.u) ^ ((((w.m : ℕ) : ℝ) + 2) / 2))
    rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      hmR, ← gq_ratio hn hu hu1 hq]
    set R := 2 * (n : ℝ) * q ^ (n + 1) / (1 + w.u) with hR
    have hR0 : 0 ≤ R := by positivity
    have hd0 : 0 < w.d := by linarith
    -- `E_{K+1} ≤ R d`
    have hER : gEnd q (K w + 1) ≤ R * w.d := by
      by_cases hKn : K w < n
      · have h1 := (gEnd_strictMono hq1').monotone (show K w + 1 ≤ n by omega)
        have h2 := gEnd_first hn hu hu1 hq
        have : R ≤ R * w.d := le_mul_of_one_le_right hR0 hd
        linarith
      · push Not at hKn
        -- the previous visit of the ray missed
        have hmiss : ¬ w.d + w.u * gEnd q (K w - n) ≤ (1 - w.u) * q ^ (K w - n) := by
          intro hc
          have hlt : K w - n < K w := by omega
          apply Nat.find_min (hexK w) hlt
          intro _
          refine ⟨?_, hc⟩
          obtain ⟨i, hi⟩ := (Nat.find_spec (hexK w) hw).1
          refine ⟨i, ?_⟩
          rw [← hi]
          show (2 * (K w - n) + (i : ℕ)) % w.m = (2 * K w + (i : ℕ)) % w.m
          rw [show 2 * K w + (i : ℕ) = 2 * (K w - n) + (i : ℕ) + w.m by omega,
            Nat.add_mod_right]
        have hgt := gEnd_miss hn hu hu1 hq hmiss
        have hE : gEnd q (K w + 1) ≤ 2 * q ^ (K w + 1) / (q - 1) := by
          unfold gEnd
          rw [div_le_div_iff_of_pos_right (by linarith)]; linarith
        have hpow : q ^ (K w + 1) = q ^ (K w - n) * q ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        have hRg : R * (q ^ (K w - n) * (1 + w.u) / n / (q - 1)) = 2 * q ^ (K w + 1) / (q - 1) := by
          rw [hR, hpow]
          have : (1 : ℝ) + w.u ≠ 0 := by linarith
          have : (n : ℝ) ≠ 0 := by linarith
          have : q - 1 ≠ 0 := by linarith
          field_simp
        have := mul_le_mul_of_nonneg_left hgt.le hR0
        linarith
    show (gEnd q (K w + 1) + w.d) / w.d ≤ 1 + R
    rw [div_le_iff₀ hd0]
    linarith

namespace Rows

/-- **[Jawhar2026Capturing, Algorithm 1, Theorem 2.1]**: two face-to-face robots knowing `u`,
`m` even: exactly `1 + (m+2)^((m+2)/2) (1+u)^(m/2) / (m^(m/2) (1-u)^((m+2)/2))`. -/
theorem obligation_Jawhar2026Capturing_rays_two_f2f_away_speed_0 :
    Claims.moving_target_search.obligation_Jawhar2026Capturing_rays_two_f2f_away_speed_0
      model_rays_two_f2f_away_speed model_rays_two_f2f_away_speed_assumptions := by
  unfold Claims.moving_target_search.obligation_Jawhar2026Capturing_rays_two_f2f_away_speed_0
  exact rays_speed_upper axes_rays_two_f2f_away_speed familyGoal rfl rfl rfl rfl

end Rows

export MobilityMatters.Techniques.Excursions
  (basePt basePt_at dist_rayPoint_le basePt_lip kVisit kVisit_spec two_rpow_half
   pow_le_log_bound exp_exp_le log_loglog_ge pow_le_loglog_bound
   aSeq_add aSeq_strictMono exEnd_strictMono exEnd_unbounded aSeq_visit_le)

end MobilityMatters.Survey.MovingTargetSearch.RaysTwo
