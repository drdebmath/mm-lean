module

public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Abstract
public import MobilityMatters.Survey.EvacuationRows.DiskSrStrictArc
public import MobilityMatters.Survey.EvacuationRows.DiskSrStrictCover

@[expose] public section

/-!
# The configuration at time `1 + 2π/3` when the deadline is exactly `1 + 2π/3 + √3`

Piece of the strict sender/receiver lower bound of [Georgiou2022Asymmetric] Theorem 12
(pp. 12-15; hub task 1481).  "The proof is based on the fact that if the evacuation time is
exactly `1 + 2π/3 + √3` then the robots must follow specific trajectories" (p. 12): at time
`1 + 2π/3` the two robots stand at the two ends `X`, `Y` of the unexplored arc, whose chord is
`√3` (Lemma 13 and Cases 1-3, pp. 13-14).  The statement uses only the hypotheses of the
wireless adversary (`WirelessLower.RunFamily`): it holds for wireless robots as well.  The
sender/receiver restriction enters after it (`DiskSrStrictLower.lean`).

| Source | Lean name | Status |
|---|---|---|
| "no robot has reached the exit `p` by time `s`, in the run of `p`" | `Unfound` | definition |
| [Georgiou2022Asymmetric] Thm 12, Lemma 13 and Cases 1-3, pp. 12-14 | `rigid` | PROVED (uses `cover_rigid`, sibling task 1870) |

Proof (the plan of hub task 1481): `U` is the set of exits not reached by `τ = 1 + 2π/3` in
their own runs.  `U` is nonempty (else a 12-point grid and `counting_bound` give
`12 · 2 sin (π/12) ≤ 2 (2π/3 + 2 sin (π/12))`, false); two points of `U` have chord below `√3`
(the adversary step); `arc_hull` puts `U` in an arc `[lo, hi]` accumulating at both ends; every
circle point outside that arc is reached by `τ` in the run of a fixed `q₀ ∈ U` (agreement up to
the first hit), so `cover_rigid` applies; every robot is within `√3` of every point of `U` at
`τ`, which leaves only the two ends, and `cover_rigid` puts the robots at different ends.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSrStrict

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

/-- In the run whose exit is `p`, no robot has reached `p` by time `s`. -/
def Unfound {k : ℕ} (run : EuclideanSpace ℝ (Fin 2) → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  ∀ (j : Fin k) (u : ℝ), 0 ≤ u → u ≤ s → run p j u ≠ p

/-- On `(2π/3, 4π/3)` the cosine is below `-1/2`. -/
theorem cos_lt_neg_half_of_mem {x : ℝ} (h1 : 2 * Real.pi / 3 < x) (h2 : x < 4 * Real.pi / 3) :
    Real.cos x < -(1 / 2 : ℝ) := by
  have hpi := Real.pi_pos
  have hy : |x - Real.pi| < Real.pi / 3 := by rw [abs_lt]; constructor <;> linarith
  have hc : Real.cos (Real.pi / 3) < Real.cos |x - Real.pi| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hy
  rw [Real.cos_abs, Real.cos_pi_div_three, Real.cos_sub_pi] at hc
  linarith

/-- A chord at most `√3` means the cosine of the angle difference is at least `-1/2`. -/
theorem neg_half_le_cos_of_dist_le {a b : ℝ}
    (h : dist (circlePoint a) (circlePoint b) ≤ Real.sqrt 3) :
    -(1 / 2 : ℝ) ≤ Real.cos (a - b) := by
  have hsq := dist_circlePoint_sq a b
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hd := dist_nonneg (x := circlePoint a) (y := circlePoint b)
  have : dist (circlePoint a) (circlePoint b) ^ 2 ≤ 3 := by nlinarith
  linarith

/-- Two circle points `2π/3` apart have chord `√3`. -/
theorem dist_circlePoint_add_two_pi_third (a : ℝ) :
    dist (circlePoint a) (circlePoint (a + 2 * Real.pi / 3)) = Real.sqrt 3 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_circlePoint_sq]
  congr 1
  have : a - (a + 2 * Real.pi / 3) = -(Real.pi - Real.pi / 3) := by ring
  rw [this, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

/-- Angles that differ by a number strictly between `0` and `2π` give different points. -/
theorem circlePoint_ne_of_lt {θ θ' : ℝ} (h1 : θ' < θ) (h2 : θ < θ' + 2 * Real.pi) :
    circlePoint θ ≠ circlePoint θ' := by
  intro heq
  have hsq := dist_circlePoint_sq θ θ'
  rw [heq, dist_self] at hsq
  have hc : Real.cos (θ - θ') = 1 := by nlinarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (θ - θ')).mp hc
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < n := by nlinarith
  have h4 : (n : ℝ) < 1 := by nlinarith
  have h5 : (0 : ℤ) < n := by exact_mod_cast h3
  have h6 : n < (1 : ℤ) := by exact_mod_cast h4
  omega

/-- **The configuration at time `1 + 2π/3`.**  A family of runs of two robots that evacuates
every exit of the unit circle by the deadline `1 + 2π/3 + √3` exactly: there are two points
`X`, `Y` of the circle with chord at least `√3` and a labelling `a ≠ b` of the robots such
that, in the run of every exit not reached by time `1 + 2π/3`, robot `a` is at `X` and robot
`b` is at `Y` at time `1 + 2π/3`; and exits not reached by that time exist arbitrarily close
to `X` and arbitrarily close to `Y`. -/
theorem rigid {k : ℕ} (hk : k = 2)
    {run : EuclideanSpace ℝ (Fin 2) → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : RunFamily k run (1 + 2 * Real.pi / 3 + Real.sqrt 3)) :
    ∃ (X Y : EuclideanSpace ℝ (Fin 2)) (a b : Fin k),
      X ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      Y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      Real.sqrt 3 ≤ dist X Y ∧ a ≠ b ∧
      (∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Unfound run p (1 + 2 * Real.pi / 3) →
          run p a (1 + 2 * Real.pi / 3) = X ∧ run p b (1 + 2 * Real.pi / 3) = Y) ∧
      (∀ ε : ℝ, 0 < ε → ∃ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        dist p X < ε ∧ Unfound run p (1 + 2 * Real.pi / 3)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        dist p Y < ε ∧ Unfound run p (1 + 2 * Real.pi / 3)) := by
  classical
  subst hk
  set τ : ℝ := 1 + 2 * Real.pi / 3 with hτ
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs31 : 1 < Real.sqrt 3 := by nlinarith
  -- first hits
  have hex : ∀ p : EuclideanSpace ℝ (Fin 2), ∃ F : ℝ,
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      0 ≤ F ∧ (∃ i, run p i F = p) ∧ ∀ i t, 0 ≤ t → run p i t = p → F ≤ t := by
    intro p
    by_cases hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    · obtain ⟨F, h1, h2, h3⟩ := team_hit_spec (by norm_num) (h.speed p hp) (fun i => by
        obtain ⟨t, ht0, -, ht⟩ := h.solve p hp i
        exact ⟨t, ht0, ht⟩)
      exact ⟨F, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' hp⟩
  choose F hF using hex
  have hunf : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Unfound run p τ ↔ τ < F p := by
    intro p hp
    obtain ⟨hF0, ⟨i, hi⟩, hmin⟩ := hF p hp
    constructor
    · intro hu
      by_contra hle
      exact hu i (F p) hF0 (not_lt.mp hle) hi
    · intro hlt j u hu0 hus hu
      have := hmin j u hu0 hu
      linarith
  -- agreement up to the earlier first hit
  have hagree : ∀ p q, p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ∀ s, 0 ≤ s → s ≤ F p → s ≤ F q →
      ∀ i, run p i s = run q i s := by
    intro p q hp hq s hs0 hsp hsq i
    rcases eq_or_lt_of_le hs0 with hs | hs
    · subst hs
      rw [h.start p hp, h.start q hq]
    · apply agree_at_limit (h.speed p hp i) (h.speed q hq i) hs
      intro u hu0 hus
      apply h.agree p q hp hq u hu0
      · intro j v hv0 hvu hv
        have := (hF p hp).2.2 j v hv0 hv
        linarith
      · intro j v hv0 hvu hv
        have := (hF q hq).2.2 j v hv0 hv
        linarith
  -- the adversary step
  have hadv : ∀ p q, p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → F p ≤ F q →
      F p + dist p q ≤ 1 + 2 * Real.pi / 3 + Real.sqrt 3 := by
    intro p q hp hq hle
    obtain ⟨hF0, ⟨i, hi⟩, -⟩ := hF p hp
    have hag := hagree p q hp hq (F p) hF0 le_rfl hle i
    rw [hi] at hag
    obtain ⟨t, ht0, htT, ht⟩ := h.solve q hq i
    have hFt := (hF q hq).2.2 i t ht0 ht
    have hsp := h.speed q hq i (F p) t hF0 (by linarith)
    rw [← hag, ht, one_mul] at hsp
    linarith
  -- the unexplored exits
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ τ < F p} with hUdef
  have hUsub : U ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p hp => hp.1
  -- (1) `U` is nonempty
  have hUne : U.Nonempty := by
    by_contra hne
    have hall : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F p ≤ τ := by
      intro p hp
      by_contra hlt
      exact hne ⟨p, hp, lt_of_not_ge hlt⟩
    let pt : ℕ → EuclideanSpace ℝ (Fin 2) := gridPt 12
    have hpt : ∀ l, pt l ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun l => gridPt_mem 12 l
    obtain ⟨q, hqM, hqmax⟩ := Finset.exists_max_image (Finset.range 12) (fun l => F (pt l))
      ⟨0, Finset.mem_range.mpr (by norm_num)⟩
    set d : ℝ := 2 * Real.sin (Real.pi / ((12 : ℕ) : ℝ)) with hd
    set x : ℝ := Real.pi / 12 with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x < 0.27 := by rw [hx]; linarith
    have hx2 : x ^ 2 < 0.073 := by nlinarith
    have hx3 : x ^ 3 < 0.073 * x := by nlinarith
    have hsin := Real.sin_gt_sub_cube hx0
    have hd12 : d = 2 * Real.sin x := by rw [hd, hx]; norm_num
    have hdx : 1.9 * x < d := by rw [hd12]; nlinarith
    have hdpos : 0 < d := by linarith
    let toExit : ℕ → Exit := fun l => ⟨pt l, hpt l⟩
    let P : Finset Exit := (Finset.range 12).image toExit
    have hinj : Set.InjOn toExit (Finset.range 12) := by
      intro a ha b hb hab
      by_contra hne'
      have hs := gridPt_sep (by norm_num : 2 ≤ 12) (Finset.mem_range.mp ha)
        (Finset.mem_range.mp hb) hne'
      have : pt a = pt b := congrArg Exit.pos hab
      change gridPt 12 a = gridPt 12 b at this
      rw [this, dist_self] at hs
      linarith
    have hPcard : P.card = 12 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hb := counting_bound (by norm_num) (run (pt q)) (h.start _ (hpt q))
      (h.speed _ (hpt q)) P ((Finset.nonempty_range_iff.mpr (by norm_num)).image _) d hdpos
      (by
        intro e₁ he₁ e₂ he₂ hne'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
        have hab : a ≠ b := fun h' => hne' (by rw [h'])
        exact gridPt_sep (by norm_num) (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab)
      τ (by linarith)
      (by
        intro e he
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hF0, ⟨i, hi⟩, -⟩ := hF (pt l) (hpt l)
        have hag := hagree (pt l) (pt q) (hpt l) (hpt q) (F (pt l)) hF0 le_rfl (hqmax l hl) i
        rw [hi] at hag
        exact ⟨i, F (pt l), hF0, hall _ (hpt l), hag.symm⟩)
    rw [hPcard] at hb
    push_cast at hb
    linarith
  -- (2) pairwise chords below `√3`
  have hpair : ∀ p ∈ U, ∀ q ∈ U, dist p q < Real.sqrt 3 := by
    intro p hp q hq
    rcases le_total (F p) (F q) with hle | hle
    · have := hadv p q hp.1 hq.1 hle
      linarith [hp.2]
    · have := hadv q p hq.1 hp.1 hle
      rw [dist_comm] at this
      linarith [hq.2]
  -- (3) the arc
  obtain ⟨lo, hi, hlohi, hw, hUarc, hacclo, hacchi⟩ := arc_hull U hUsub hUne hpair
  -- (4) the covering by the run of a fixed unexplored exit
  obtain ⟨q0, hq0⟩ := hUne
  have hq0S := hq0.1
  have hcov : ∀ θ : ℝ, hi < θ → θ < lo + 2 * Real.pi →
      ∃ (i : Fin 2) (t : ℝ), 0 ≤ t ∧ t ≤ 1 + 2 * Real.pi / 3 ∧ run q0 i t = circlePoint θ := by
    intro θ h1 h2
    have hpS := circlePoint_mem_sphere θ
    have hle : F (circlePoint θ) ≤ τ := by
      by_contra hlt
      obtain ⟨θ', hlo', hhi', heq⟩ := hUarc _ ⟨hpS, lt_of_not_ge hlt⟩
      exact circlePoint_ne_of_lt (by linarith) (by linarith) heq
    obtain ⟨hF0, ⟨i, hi'⟩, -⟩ := hF _ hpS
    have hag := hagree _ q0 hpS hq0S _ hF0 le_rfl (by linarith [hq0.2]) i
    rw [hi'] at hag
    exact ⟨i, _, hF0, hle, hag.symm⟩
  obtain ⟨hw', hpos, hnlo, hnhi⟩ :=
    cover_rigid rfl (h.start q0 hq0S) (h.speed q0 hq0S) hlohi hw hcov
  -- (5) every robot is within `√3` of every unexplored exit
  have hagU : ∀ p ∈ U, ∀ i, run p i τ = run q0 i τ := fun p hp i =>
    hagree p q0 hp.1 hq0S τ (by linarith) hp.2.le hq0.2.le i
  have hnear : ∀ p ∈ U, ∀ i, dist (run q0 i τ) p ≤ Real.sqrt 3 := by
    intro p hp i
    obtain ⟨t, ht0, htB, ht⟩ := h.solve p hp.1 i
    have hFt := (hF p hp.1).2.2 i t ht0 ht
    have hsp := h.speed p hp.1 i τ t (by linarith) (by linarith [hp.2])
    rw [hagU p hp i, ht, one_mul] at hsp
    linarith
  have hnear_end : ∀ (z : EuclideanSpace ℝ (Fin 2)),
      (∀ ε : ℝ, 0 < ε → ∃ p ∈ U, dist p z < ε) → ∀ i, dist (run q0 i τ) z ≤ Real.sqrt 3 := by
    intro z hz i
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨p, hpU, hpz⟩ := hz ε hε
    have := dist_triangle (run q0 i τ) p z
    linarith [hnear p hpU i]
  have hhi : hi = lo + 2 * Real.pi / 3 := by linarith
  have hends : dist (circlePoint lo) (circlePoint hi) = Real.sqrt 3 := by
    rw [hhi]; exact dist_circlePoint_add_two_pi_third lo
  -- an unexplored exit strictly inside the arc
  rw [← hτ] at hpos hnlo hnhi
  have hmid : ∃ θ₀, lo < θ₀ ∧ θ₀ < hi ∧ circlePoint θ₀ ∈ U := by
    have hnot : circlePoint lo ∉ U ∨ circlePoint hi ∉ U := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      have := hpair _ hc.1 _ hc.2
      rw [hends] at this
      exact lt_irrefl _ this
    rcases hnot with hn | hn
    · obtain ⟨p, hpU, hpd⟩ := hacclo 1 one_pos
      obtain ⟨θ₀, h1, h2, rfl⟩ := hUarc p hpU
      refine ⟨θ₀, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, hpU⟩
      · rintro rfl; exact hn hpU
      · rintro rfl; rw [dist_comm, hends] at hpd; linarith
    · obtain ⟨p, hpU, hpd⟩ := hacchi 1 one_pos
      obtain ⟨θ₀, h1, h2, rfl⟩ := hUarc p hpU
      refine ⟨θ₀, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, hpU⟩
      · rintro rfl; rw [hends] at hpd; linarith
      · rintro rfl; exact hn hpU
  -- each robot stands at one end of the arc
  have hpos' : ∀ i, run q0 i τ = circlePoint lo ∨ run q0 i τ = circlePoint hi := by
    intro i
    obtain ⟨ψ, h1, h2, hψ⟩ := hpos i
    obtain ⟨θ₀, hθ1, hθ2, hθU⟩ := hmid
    have clo := neg_half_le_cos_of_dist_le (a := ψ) (b := lo)
      (by rw [← hψ]; exact hnear_end _ hacclo i)
    have chi := neg_half_le_cos_of_dist_le (a := ψ) (b := hi)
      (by rw [← hψ]; exact hnear_end _ hacchi i)
    have cmid := neg_half_le_cos_of_dist_le (a := ψ) (b := θ₀)
      (by rw [← hψ]; exact hnear _ hθU i)
    rcases eq_or_lt_of_le h1 with he | hlt
    · right; rw [hψ, he]
    rcases eq_or_lt_of_le h2 with he' | hlt'
    · left
      rw [hψ, he']
      unfold circlePoint
      rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    exfalso
    rcases lt_trichotomy ψ (hi + 2 * Real.pi / 3) with hc | hc | hc
    · have := cos_lt_neg_half_of_mem (x := ψ - lo) (by linarith) (by linarith); linarith
    · have := cos_lt_neg_half_of_mem (x := ψ - θ₀) (by linarith) (by linarith); linarith
    · have := cos_lt_neg_half_of_mem (x := ψ - hi) (by linarith) (by linarith); linarith
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : Fin 2, a ≠ b ∧ run q0 a τ = circlePoint lo ∧
      run q0 b τ = circlePoint hi := by
    rcases hpos' 0 with h0 | h0 <;> rcases hpos' 1 with h1 | h1
    · exact absurd ⟨h0, h1⟩ (hnlo 0 1 (by decide))
    · exact ⟨0, 1, by decide, h0, h1⟩
    · exact ⟨1, 0, by decide, h1, h0⟩
    · exact absurd ⟨h0, h1⟩ (hnhi 0 1 (by decide))
  refine ⟨circlePoint lo, circlePoint hi, a, b, circlePoint_mem_sphere _,
    circlePoint_mem_sphere _, hends.ge, hab, ?_, ?_, ?_⟩
  · intro p hp hu
    have hpU : p ∈ U := ⟨hp, (hunf p hp).mp hu⟩
    rw [hagU p hpU a, hagU p hpU b]
    exact ⟨ha, hb⟩
  · intro ε hε
    obtain ⟨p, hpU, hpd⟩ := hacclo ε hε
    exact ⟨p, hpU.1, hpd, (hunf p hpU.1).mpr hpU.2⟩
  · intro ε hε
    obtain ⟨p, hpU, hpd⟩ := hacchi ε hε
    exact ⟨p, hpU.1, hpd, (hunf p hpU.1).mpr hpU.2⟩

end MobilityMatters.Survey.EvacuationRows.DiskSrStrict
