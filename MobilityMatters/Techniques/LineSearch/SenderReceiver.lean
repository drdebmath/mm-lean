module

public import MobilityMatters.Techniques.LineSearch.FaceToFace

@[expose] public section

/-!
# Sender/receiver runs on the line: the ratio `3 + 2√2`

[Czyzowicz2021GroupEvacuation] Theorem 14, in a finite form.  `SRRuns k` is a family of runs on the
line in which a robot is of type *F* (it learns only face to face) or not, and the partner of a robot
that is not *F* is *F*; `SRRuns.ratio_ge` is `3 + 2√2 ≤ T`.  `phi_gain`, `psiphi_gain` and
`gain_lemma` are the gains of one step, on real numbers only.

No model of a family is used.  Moved verbatim from `Survey/EvacuationRows/LineSRLower.lean`
(hub task #4672; the namespace is unchanged), which keeps the rows.
-/

namespace MobilityMatters.Survey.EvacuationRows.LineSRLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.LineF2FLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The numbers -/

/-- The face-to-face gain, for `5 ≤ c ≤ 6`: `φ θ ≥ θ + 1/8`. -/
theorem phi_gain (c θ : ℝ) (hc5 : 5 ≤ c) (hc6 : c ≤ 6) (_hθ : 0 ≤ θ) :
    (θ + 1 / 8) * (c - 2 - c * θ) ≤ 1 + θ := by
  have hc : 0 < c := by linarith
  have key : 4 * c * ((1 + θ) - (θ + 1 / 8) * (c - 2 - c * θ)) =
      (2 * c * θ - (7 * c / 8 - 3)) ^ 2 + (41 * c / 4 - 81 * c ^ 2 / 64 - 9) := by ring
  have h1 : 0 ≤ (2 * c * θ - (7 * c / 8 - 3)) ^ 2 := sq_nonneg _
  have h2 : 0 < 41 * c / 4 - 81 * c ^ 2 / 64 - 9 := by nlinarith
  have : 0 ≤ 4 * c * ((1 + θ) - (θ + 1 / 8) * (c - 2 - c * θ)) := by rw [key]; linarith
  have := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 4 * c)).mp this
  linarith

/-- The gain of the sender–receiver cycle. -/
noncomputable def dl2 (c : ℝ) : ℝ := -(c ^ 2 - 6 * c + 1) / (4 * c * (c - 2))

/-- For `5 ≤ c < 3 + 2√2` the discriminant `c² − 6c + 1` of `cθ² − (c−1)θ + 1 = 0` is negative: `c − 3 < 2√2` is squared (both sides nonnegative) and compared with `(2√2)² = 8`. -/
theorem disc_neg {c : ℝ} (hc5 : 5 ≤ c) (hc : c < 3 + 2 * Real.sqrt 2) : c ^ 2 - 6 * c + 1 < 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have h1 : c - 3 < 2 * Real.sqrt 2 := by linarith
  have h2 : 0 ≤ c - 3 := by linarith
  have : (c - 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    apply pow_lt_pow_left₀ h1 h2 (by norm_num)
  nlinarith

/-- For `5 ≤ c < 3 + 2√2` the sender–receiver gain `dl2 c = −(c² − 6c + 1)/(4c(c−2))` is positive: the numerator is positive by `disc_neg` and the denominator since `c > 2`. -/
theorem dl2_pos {c : ℝ} (hc5 : 5 ≤ c) (hc : c < 3 + 2 * Real.sqrt 2) : 0 < dl2 c := by
  have := disc_neg hc5 hc
  unfold dl2
  apply div_pos (by linarith)
  have : 0 < c - 2 := by linarith
  positivity

/-- **The sender–receiver gain**: `(1 + φ θ)/(c−1) ≥ θ + δ₂`, in linear form. -/
theorem psiphi_gain {c : ℝ} (hc5 : 5 ≤ c) (hδ : 0 ≤ dl2 c) (θ : ℝ) (hθ : 0 ≤ θ) :
    ((c - 1) * (θ + dl2 c) - 1) * (c - 2 - c * θ) ≤ 1 + θ := by
  have hc : 0 < c := by linarith
  have hc2 : c - 2 ≠ 0 := by intro h; linarith
  have e4 : 4 * c * (dl2 c * (c - 2)) = -(c ^ 2 - 6 * c + 1) := by
    unfold dl2; field_simp
  have key : 4 * c * ((1 + θ) - ((c - 1) * (θ + dl2 c) - 1) * (c - 2 - c * θ)) =
      (c - 1) * ((2 * c * θ - (c - 1)) ^ 2 + 4 * c ^ 2 * dl2 c * θ) +
        (c - 1) * (-(c ^ 2 - 6 * c + 1) - 4 * c * (dl2 c * (c - 2))) := by ring
  rw [e4, sub_self, mul_zero, add_zero] at key
  have h1 : 0 ≤ (c - 1) * ((2 * c * θ - (c - 1)) ^ 2 + 4 * c ^ 2 * dl2 c * θ) := by
    apply mul_nonneg (by linarith)
    have : 0 ≤ 4 * c ^ 2 * dl2 c * θ := by
      have := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * c ^ 2) hδ) hθ
      linarith
    nlinarith [sq_nonneg (2 * c * θ - (c - 1))]
  have : 0 ≤ 4 * c * ((1 + θ) - ((c - 1) * (θ + dl2 c) - 1) * (c - 2 - c * θ)) := by
    rw [key]; exact h1
  have := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 4 * c)).mp this
  linarith

/-- **The gain of one backward step**: if `u(c−2−cθ) ≤ 1+θ`, `d ≥ θh` and the new time `h'` is at
most `h − d − m`, `m = (h+d)/(c−1)`, then `u h' ≤ m`. -/
theorem gain_lemma {c u θ h d h' : ℝ} (hc : 2 < c) (hu : 0 ≤ u)
    (hineq : u * (c - 2 - c * θ) ≤ 1 + θ) (hh : 0 ≤ h) (hd : θ * h ≤ d)
    (hle : h' ≤ h - d - (h + d) / (c - 1)) : u * h' ≤ (h + d) / (c - 1) := by
  set m := (h + d) / (c - 1) with hm
  have hc1 : 0 < c - 1 := by linarith
  have hmul : m * (c - 1) = h + d := by rw [hm]; field_simp
  have hf : (c - 1) * u * (h - d) ≤ (1 + u) * (h + d) := by
    have key : (1 + u) * (h + d) - (c - 1) * u * (h - d) =
        h * ((1 + θ) - u * (c - 2 - c * θ)) + (d - θ * h) * ((1 + u) + (c - 1) * u) := by ring
    have h1 : 0 ≤ h * ((1 + θ) - u * (c - 2 - c * θ)) := mul_nonneg hh (by linarith)
    have h2 : 0 ≤ (d - θ * h) * ((1 + u) + (c - 1) * u) := by
      apply mul_nonneg (by linarith)
      have := mul_nonneg hc1.le hu
      linarith
    linarith
  have e1 : u * h' ≤ u * (h - d - m) := mul_le_mul_of_nonneg_left hle hu
  have e2 : u * (h - d - m) ≤ m := by
    have : (c - 1) * (u * (h - d - m)) ≤ (c - 1) * m := by
      have e : (c - 1) * (u * (h - d - m)) = (c - 1) * u * (h - d) - u * (m * (c - 1)) := by ring
      rw [e, hmul, mul_comm (c - 1) m, hmul]
      linarith
    exact le_of_mul_le_mul_left this hc1
  linarith

/-! ## 2. The runs of a sender/receiver strategy -/

open MobilityMatters.Survey.EvacuationDisk.WirelessLower in
/-- The runs of a strategy of `k` unit-speed robots on the line, one per exit `(x, 0)`,
`|x| ≥ 1`: every robot reaches the exit by `T·|x|`; a robot moves differently in two runs only
after a discovery in one of them (`weak`); an *F* robot only after it met the discoverer, in the
discoverer's run (`fcausal`); the partner of an *N* robot is *F* (`partner`). -/
structure SRRuns (k : ℕ) where
  γ : ℝ → Fin k → ℝ → E
  T : ℝ
  F : Fin k → Prop
  pos : 0 < k
  start : ∀ x, 1 ≤ |x| → ∀ i, γ x i 0 = 0
  speed : ∀ x, 1 ≤ |x| → ∀ i, SpeedBounded 1 (γ x i)
  line : ∀ x, 1 ≤ |x| → ∀ i t, 0 ≤ t → γ x i t 1 = 0
  solve : ∀ x, 1 ≤ |x| → ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T * |x| ∧ γ x i t = !₂[x, 0]
  weak : ∀ x y, 1 ≤ |x| → 1 ≤ |y| → ∀ i s, 0 ≤ s → γ x i s ≠ γ y i s →
    ∃ j h, 0 ≤ h ∧ h ≤ s ∧ (γ x j h = !₂[x, 0] ∨ γ y j h = !₂[y, 0])
  fcausal : ∀ x y, 1 ≤ |x| → 1 ≤ |y| → ∀ i, F i → ∀ s, 0 ≤ s → γ x i s ≠ γ y i s →
    ∃ j h, 0 ≤ h ∧ h ≤ s ∧
      ((γ x j h = !₂[x, 0] ∧ (j = i ∨ ∃ v, h ≤ v ∧ v ≤ s ∧ γ x j v = γ x i v)) ∨
        (γ y j h = !₂[y, 0] ∧ (j = i ∨ ∃ v, h ≤ v ∧ v ≤ s ∧ γ y j v = γ y i v)))
  partner : ∀ i j, ¬ F i → j ≠ i → F j

namespace SRRuns

open MobilityMatters.Survey.EvacuationDisk.WirelessLower

variable {k : ℕ} (R : SRRuns k)

/-- The distance of a robot from the origin on the line is at most the elapsed time: for an exit `x` with `1 ≤ |x|`, a robot `i` and `t ≥ 0`, `|γ x i t 0| ≤ t`. It follows from unit speed, the start at `0` and the robot staying on the line. -/
theorem coord_le {x : ℝ} (hx : 1 ≤ |x|) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    |R.γ x i t 0| ≤ t := by
  have h := lip_le (R.speed x hx i) le_rfl ht
  rw [R.start x hx i, dist_on_line (R.line x hx i t ht) (by simp)] at h
  simpa using h

/-- **The runs agree up to the first discoveries.** -/
theorem agree_min {x y : ℝ} (hx : 1 ≤ |x|) (hy : 1 ≤ |y|) {Fa Fb : ℝ}
    (hFa : ∀ j h, 0 ≤ h → R.γ x j h = !₂[x, 0] → Fa ≤ h)
    (hFb : ∀ j h, 0 ≤ h → R.γ y j h = !₂[y, 0] → Fb ≤ h) (hpos : 0 < min Fa Fb)
    (i : Fin k) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ min Fa Fb) : R.γ x i t = R.γ y i t := by
  have key : ∀ s, 0 ≤ s → s < min Fa Fb → R.γ x i s = R.γ y i s := by
    intro s hs0 hs
    by_contra hne
    obtain ⟨j, h, hh0, hhs, hv | hv⟩ := R.weak x y hx hy i s hs0 hne
    · have := hFa j h hh0 hv; have := min_le_left Fa Fb; linarith
    · have := hFb j h hh0 hv; have := min_le_right Fa Fb; linarith
  rcases ht.lt_or_eq with hlt | heq
  · exact key t ht0 hlt
  · rw [heq]
    exact agree_at_limit (R.speed x hx i) (R.speed y hy i) hpos key

/-- **The cone of an *F* robot**: at its first divergence `D`, its position is within
`D − F_b` of the exit of the second run (the first run finds nothing before `F_a > D`). -/
theorem f_cone {x y : ℝ} (hx : 1 ≤ |x|) (hy : 1 ≤ |y|) {Fa Fb : ℝ}
    (hFa : ∀ j h, 0 ≤ h → R.γ x j h = !₂[x, 0] → Fa ≤ h)
    (hFb : ∀ j h, 0 ≤ h → R.γ y j h = !₂[y, 0] → Fb ≤ h)
    (i : Fin k) (hF : R.F i) {s' : ℝ} (hs'0 : 0 ≤ s') (hs'F : s' < Fa)
    (hne : R.γ x i s' ≠ R.γ y i s') :
    divTime (R.γ x) (R.γ y) i ≤ s' ∧
      dist (R.γ x i (divTime (R.γ x) (R.γ y) i)) (!₂[y, 0]) ≤
        divTime (R.γ x) (R.γ y) i - Fb := by
  set D := divTime (R.γ x) (R.γ y) i with hD
  have hmem : s' ∈ divSet (R.γ x) (R.γ y) i := ⟨hs'0, hne⟩
  have hDs : D ≤ s' := divTime_le hmem
  have hD0 : 0 ≤ D := divTime_nonneg i
  have h0 : ∀ j, R.γ x j 0 = R.γ y j 0 := fun j => by rw [R.start x hx, R.start y hy]
  have hagD : R.γ x i D = R.γ y i D := agree_at (R.speed x hx) (R.speed y hy) h0 i
  refine ⟨hDs, ?_⟩
  rw [hagD]
  apply le_of_forall_pos_lt_add
  intro ε hε
  set ε' := min (ε / 3) ((Fa - s') / 2) with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) (by linarith)
  have hε'1 : ε' ≤ ε / 3 := min_le_left _ _
  have hε'2 : ε' ≤ (Fa - s') / 2 := min_le_right _ _
  obtain ⟨s'', hs''mem, hs''lt⟩ := exists_lt_of_csInf_lt ⟨s', hmem⟩
    (show sInf (divSet (R.γ x) (R.γ y) i) < D + ε' by rw [hD]; unfold divTime; linarith)
  obtain ⟨hs''0, hne''⟩ := hs''mem
  have hDs'' : D ≤ s'' := divTime_le ⟨hs''0, hne''⟩
  obtain ⟨j, h, hh0, hhs, hcase⟩ := R.fcausal x y hx hy i hF s'' hs''0 hne''
  rcases hcase with ⟨hv, -⟩ | ⟨hv, hji⟩
  · exfalso
    have := hFa j h hh0 hv
    linarith
  · have hFbh := hFb j h hh0 hv
    rcases hji with rfl | ⟨v, hhv, hvs, hmeet⟩
    · have hl := lip_abs (R.speed y hy j) hD0 hh0
      rw [hv] at hl
      rcases le_total h D with hle | hle
      · rw [abs_of_nonneg (by linarith)] at hl; linarith
      · rw [abs_of_nonpos (by linarith)] at hl; linarith
    · have h1 := lip_abs (R.speed y hy j) (le_trans hh0 hhv) hh0
      rw [hmeet, hv, abs_of_nonneg (by linarith)] at h1
      have h2 := lip_abs (R.speed y hy i) hD0 (le_trans hh0 hhv)
      have htri := dist_triangle (R.γ y i D) (R.γ y i v) (!₂[y, 0])
      rcases le_total v D with hle | hle
      · rw [abs_of_nonneg (by linarith)] at h2; linarith
      · rw [abs_of_nonpos (by linarith)] at h2; linarith

/-- **The step.**  In the run of the far exit `X`, robot `i` is at distance `d` at time `s < X`;
`m = (s+d)/(c−1) ≥ 1`.  Then some robot `j` is at distance `m` at a time `h` with
`h ≤ s − d − m` (and `j = i` unless `i` is *F*), or `i` is *N*, `j` is its partner and `h ≤ s`. -/
theorem step {c X : ℝ} (hc : 1 < c) (hT : R.T < c) (hX : 1 ≤ X)
    (i : Fin k) {s : ℝ} (hs0 : 0 ≤ s) (hsX : s < X)
    (hm : 1 ≤ (s + |R.γ X i s 0|) / (c - 1)) :
    ∃ j h, 0 ≤ h ∧ |R.γ X j h 0| = (s + |R.γ X i s 0|) / (c - 1) ∧
      ((h ≤ s - |R.γ X i s 0| - (s + |R.γ X i s 0|) / (c - 1) ∧ (R.F i ∨ j = i)) ∨
        (¬ R.F i ∧ j ≠ i ∧ h ≤ s)) := by
  set a := R.γ X i s 0 with ha
  set d := |a| with hd
  set m := (s + d) / (c - 1) with hmdef
  have hd0 : 0 ≤ d := abs_nonneg a
  have hc1 : 0 < c - 1 := by linarith
  have hmc : c * m = s + d + m := by
    have : m * (c - 1) = s + d := by rw [hmdef]; field_simp
    linarith
  set y : ℝ := if 0 ≤ a then -m else m with hy
  have hm0 : 0 < m := by linarith
  have hyabs : |y| = m := by
    rw [hy]; split_ifs <;> simp [abs_of_pos hm0]
  have hy1 : 1 ≤ |y| := by rw [hyabs]; exact hm
  have hX1 : 1 ≤ |X| := by rw [abs_of_nonneg (by linarith)]; exact hX
  have hpy : |a - y| = d + m := by
    rw [hy, hd]
    split_ifs with h
    · rw [abs_of_nonneg h, sub_neg_eq_add, abs_of_nonneg (by linarith)]
    · rw [not_le] at h
      rw [abs_of_neg h, abs_of_neg (by linarith)]
      ring
  have hdist_p : dist (R.γ X i s) (!₂[y, 0]) = d + m := by
    rw [dist_on_line (R.line X hX1 i s hs0) (by simp), lp_zero]
    exact hpy
  have hFa : ∀ j h, 0 ≤ h → R.γ X j h = !₂[X, 0] → X ≤ h := by
    intro j h hh hv
    have := R.coord_le hX1 j hh
    rw [hv, lp_zero, abs_of_nonneg (by linarith)] at this
    exact this
  obtain ⟨Fb, hFb0, ⟨jb, hjb⟩, hFb⟩ := first_hit (R.γ y) (R.speed y hy1) (!₂[y, 0])
    (by obtain ⟨t, ht0, -, ht⟩ := R.solve y hy1 i; exact ⟨i, t, ht0, ht⟩)
  have hFb1 : m ≤ Fb := by
    have := R.coord_le hy1 jb hFb0
    rw [hjb, lp_zero, hyabs] at this
    exact this
  -- the discoverer is at the exit in the far run as well, once `F_b ≤ s`
  have htrans : Fb ≤ s → R.γ X jb Fb = !₂[y, 0] := by
    intro hFs
    have hpos : 0 < min X Fb := lt_min (by linarith) (by linarith)
    rw [R.agree_min hX1 hy1 hFa hFb hpos jb hFb0 (le_min (by linarith) le_rfl), hjb]
  have hsa := R.speed X hX1
  have hsb := R.speed y hy1
  by_cases hdiv : ∃ s', 0 ≤ s' ∧ s' ≤ s ∧ R.γ X i s' ≠ R.γ y i s'
  · obtain ⟨s', hs'0, hs's, hne⟩ := hdiv
    by_cases hF : R.F i
    · obtain ⟨hDs, hcone⟩ := R.f_cone hX1 hy1 hFa hFb i hF hs'0 (by linarith) hne
      have h1 := lip_le (hsa i) (divTime_nonneg i) (hDs.trans hs's)
      have htri := dist_triangle (R.γ X i s) (R.γ X i (divTime (R.γ X) (R.γ y) i)) (!₂[y, 0])
      rw [hdist_p] at htri
      have hFbs : Fb ≤ s - d - m := by linarith
      refine ⟨jb, Fb, hFb0, ?_, Or.inl ⟨hFbs, Or.inl hF⟩⟩
      rw [htrans (by linarith), lp_zero, hyabs]
    · obtain ⟨j, h, hh0, hhs, hv | hv⟩ := R.weak X y hX1 hy1 i s' hs'0 hne
      · exfalso; have := hFa j h hh0 hv; linarith
      · have hFbs : Fb ≤ s := le_trans (hFb j h hh0 hv) (hhs.trans hs's)
        have hXjb := htrans hFbs
        by_cases hji : jb = i
        · subst hji
          have h1 := lip_le (hsa jb) hFb0 hFbs
          rw [hXjb, hdist_p] at h1
          refine ⟨jb, Fb, hFb0, ?_, Or.inl ⟨by linarith, Or.inr rfl⟩⟩
          rw [hXjb, lp_zero, hyabs]
        · refine ⟨jb, Fb, hFb0, ?_, Or.inr ⟨hF, hji, hFbs⟩⟩
          rw [hXjb, lp_zero, hyabs]
  · -- robot `i` moves as in the far run up to `s`
    push Not at hdiv
    obtain ⟨t, ht0, htT, hty⟩ := R.solve y hy1 i
    rw [hyabs] at htT
    have hTm : R.T * m < c * m := mul_lt_mul_of_pos_right hT hm0
    by_cases hts : s ≤ t
    · exfalso
      have h1 := lip_le (hsb i) hs0 hts
      rw [hty, ← hdiv s hs0 le_rfl, dist_comm, hdist_p] at h1
      linarith
    · rw [not_le] at hts
      have hXt : R.γ X i t = !₂[y, 0] := (hdiv t ht0 hts.le).trans hty
      have h1 := lip_le (hsa i) ht0 hts.le
      rw [hXt, hdist_p] at h1
      refine ⟨i, t, ht0, ?_, Or.inl ⟨by linarith, Or.inr rfl⟩⟩
      rw [hXt, lp_zero, hyabs]

/-- **No ratio below `3 + 2√2`**: the potential iteration. -/
theorem ratio_ge : 3 + 2 * Real.sqrt 2 ≤ R.T := by
  by_contra hT
  rw [not_le] at hT
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨c, hcdef⟩ : ∃ c, c = (max R.T 5 + (3 + 2 * Real.sqrt 2)) / 2 := ⟨_, rfl⟩
  have hm5 := le_max_right R.T 5
  have hmT := le_max_left R.T 5
  have hmlt : max R.T 5 < 3 + 2 * Real.sqrt 2 := max_lt hT (by linarith)
  have hc5 : 5 ≤ c := by rw [hcdef]; linarith
  have hcs : c < 3 + 2 * Real.sqrt 2 := by rw [hcdef]; linarith
  have hc6 : c ≤ 6 := by linarith
  have hTc : R.T < c := by rw [hcdef]; linarith
  have hc1 : 0 < c - 1 := by linarith
  have hcc : 1 ≤ c - 1 := by linarith
  have hδ2 := dl2_pos hc5 hcs
  have hps : ∀ θ : ℝ, 0 ≤ θ → ((c - 1) * (θ + dl2 c) - 1) * (c - 2 - c * θ) ≤ 1 + θ :=
    fun θ hθ => psiphi_gain hc5 hδ2.le θ hθ
  obtain ⟨δ2, hδ2def⟩ : ∃ δ2, δ2 = dl2 c := ⟨_, rfl⟩
  rw [← hδ2def] at hδ2 hps
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = δ2 / 2 := ⟨_, rfl⟩
  obtain ⟨δs, hδsdef⟩ : ∃ δs, δs = min (δ2 / 2) (1 / (8 * (c - 1))) := ⟨_, rfl⟩
  have hδs0 : 0 < δs := by rw [hδsdef]; exact lt_min (by linarith) (by positivity)
  have hδsκ : δs ≤ κ := by rw [hδsdef, hκ]; exact min_le_left _ _
  have hδs8 : (c - 1) * δs ≤ 1 / 8 := by
    have h := min_le_right (δ2 / 2) (1 / (8 * (c - 1)))
    rw [← hδsdef] at h
    have e : (c - 1) * (1 / (8 * (c - 1))) = 1 / 8 := by field_simp
    have := mul_le_mul_of_nonneg_left h hc1.le
    linarith
  have hδs18 : δs ≤ 1 / 8 := by
    have : 4 * δs ≤ (c - 1) * δs := mul_le_mul_of_nonneg_right (by linarith) hδs0.le
    linarith
  have hκδ : δs + κ ≤ δ2 := by linarith
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈(1 + κ) / δs⌉₊ + 1 := ⟨_, rfl⟩
  have hN : 1 + κ < (N : ℝ) * δs := by
    have hc := Nat.le_ceil ((1 + κ) / δs)
    have : (N : ℝ) = (⌈(1 + κ) / δs⌉₊ : ℝ) + 1 := by rw [hNdef]; push_cast; ring
    have hgt : (1 + κ) / δs < N := by linarith
    rwa [div_lt_iff₀ hδs0] at hgt
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (c - 1) ^ (N + 1) := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = H + 1 := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by rw [hH]; exact pow_nonneg hc1.le _
  have hX1' : 1 ≤ X := by linarith
  have hX1 : 1 ≤ |X| := by rw [abs_of_nonneg (by linarith)]; exact hX1'
  have claim : ∀ n : ℕ, n ≤ N → ∃ j h d, 0 ≤ h ∧ h ≤ H ∧ (c - 1) ^ (N + 1 - n) ≤ h ∧
      |R.γ X j h 0| = d ∧ (R.F j → (-κ + n * δs) * h ≤ d) ∧
        (¬ R.F j → (c - 1) * (n * δs) * h ≤ h + d) := by
    intro n
    induction n with
    | zero =>
      intro _
      have ha : 0 ≤ |R.γ X ⟨0, R.pos⟩ H 0| := abs_nonneg _
      refine ⟨⟨0, R.pos⟩, H, _, hH0, le_rfl, by rw [hH]; simp, rfl, fun _ => ?_, fun _ => ?_⟩
      · have : 0 ≤ κ * H := mul_nonneg (by linarith) hH0
        simp only [CharP.cast_eq_zero, zero_mul, add_zero]
        linarith
      · simp only [CharP.cast_eq_zero, zero_mul, mul_zero]
        linarith
    | succ n ih =>
      intro hn
      obtain ⟨j, h, d, hh0, hhH, hhL, hd, hInvF, hInvN⟩ := ih (by omega)
      have hd0 : 0 ≤ d := hd ▸ abs_nonneg _
      have hdh : d ≤ h := hd ▸ R.coord_le hX1 j hh0
      have hexp : N + 1 - n = (N - n) + 1 := by omega
      have hpow1 : c - 1 ≤ (c - 1) ^ (N + 1 - n) := by
        rw [hexp]
        calc c - 1 = (c - 1) ^ 1 := (pow_one _).symm
          _ ≤ (c - 1) ^ (N - n + 1) := pow_le_pow_right₀ hcc (by omega)
      have hch : c - 1 ≤ h := hpow1.trans hhL
      have hm1' : 1 ≤ (h + d) / (c - 1) := by
        rw [le_div_iff₀ hc1]; linarith
      obtain ⟨j', h', hh'0, hd', hcase⟩ := R.step (by linarith) hTc hX1' j hh0 (by linarith)
        (by rw [hd]; exact hm1')
      rw [hd] at hd' hcase
      obtain ⟨m, hmdef⟩ : ∃ m, m = (h + d) / (c - 1) := ⟨_, rfl⟩
      rw [← hmdef] at hd' hcase hm1'
      have hmul : m * (c - 1) = h + d := by rw [hmdef]; field_simp
      have hle' : h' ≤ h - d - m → h' ≤ h - d - (h + d) / (c - 1) := fun hl => by
        rw [← hmdef]; exact hl
      have hmh : h / (c - 1) ≤ m := by
        rw [hmdef]; exact div_le_div_of_nonneg_right (by linarith) hc1.le
      have hmh' : m ≤ h' := by
        have := R.coord_le hX1 j' hh'0
        rw [hd'] at this; exact this
      have hh'h : h' ≤ h := by
        rcases hcase with ⟨hle, -⟩ | ⟨-, -, hle⟩ <;> linarith
      have hcast : ((n + 1 : ℕ) : ℝ) * δs = (n : ℝ) * δs + δs := by push_cast; ring
      -- `nδs·h ≤ m` from the *N* invariant
      have hNm : ¬ R.F j → (n : ℝ) * δs * h ≤ m := by
        intro hNj
        have h1 := hInvN hNj
        have : ((n : ℝ) * δs * h) * (c - 1) ≤ m * (c - 1) := by
          rw [hmul]
          have e : ((n : ℝ) * δs * h) * (c - 1) = (c - 1) * ((n : ℝ) * δs) * h := by ring
          linarith
        exact le_of_mul_le_mul_right this hc1
      -- the *F* lower bound `θ h ≤ d`, `θ = max p 0`
      have hFθ : R.F j → ∃ θ, 0 ≤ θ ∧ -κ + (n : ℝ) * δs ≤ θ ∧ θ * h ≤ d := by
        intro hFj
        rcases le_total (-κ + (n : ℝ) * δs) 0 with h0 | h0
        · exact ⟨0, le_rfl, h0, by rw [zero_mul]; exact hd0⟩
        · exact ⟨_, h0, le_rfl, hInvF hFj⟩
      refine ⟨j', h', m, hh'0, by linarith, ?_, hd', ?_, ?_⟩
      · -- the time
        have e : N + 1 - (n + 1) = N - n := by omega
        rw [e]
        have : (c - 1) ^ (N - n) = (c - 1) ^ (N + 1 - n) / (c - 1) := by
          rw [hexp, pow_succ, mul_div_assoc, div_self (ne_of_gt hc1), mul_one]
        rw [this]
        calc (c - 1) ^ (N + 1 - n) / (c - 1) ≤ h / (c - 1) :=
              div_le_div_of_nonneg_right hhL hc1.le
          _ ≤ m := hmh
          _ ≤ h' := hmh'
      · -- the new robot is *F*
        intro hFj'
        rw [hcast]
        rcases hcase with ⟨hle, hor⟩ | ⟨hNj, hne, hle⟩
        · by_cases hFj : R.F j
          · obtain ⟨θ, hθ0, hpθ, hθd⟩ := hFθ hFj
            have hineq : (θ + δs) * (c - 2 - c * θ) ≤ 1 + θ := by
              by_cases hX : 0 ≤ c - 2 - c * θ
              · have := phi_gain c θ hc5 hc6 hθ0
                have : (θ + δs) * (c - 2 - c * θ) ≤ (θ + 1 / 8) * (c - 2 - c * θ) :=
                  mul_le_mul_of_nonneg_right (by linarith) hX
                linarith
              · have : (θ + δs) * (c - 2 - c * θ) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
                linarith
            have g := gain_lemma (by linarith) (by linarith) hineq hh0 hθd (hle' hle)
            rw [← hmdef] at g
            have : (-κ + (n : ℝ) * δs + δs) * h' ≤ (θ + δs) * h' :=
              mul_le_mul_of_nonneg_right (by linarith) hh'0
            linarith
          · exfalso
            rcases hor with h1 | h1
            · exact hFj h1
            · exact hFj (h1 ▸ hFj')
        · -- the partner of an *N* robot
          have hm' := hNm hNj
          rcases le_total 0 (-κ + (n : ℝ) * δs + δs) with h0 | h0
          · have e1 : (-κ + (n : ℝ) * δs + δs) * h' ≤ (-κ + (n : ℝ) * δs + δs) * h :=
              mul_le_mul_of_nonneg_left hle h0
            have e2 : (-κ + (n : ℝ) * δs + δs) * h ≤ (n : ℝ) * δs * h :=
              mul_le_mul_of_nonneg_right (by linarith) hh0
            linarith
          · have : (-κ + (n : ℝ) * δs + δs) * h' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hh'0
            linarith
      · -- the new robot is *N*
        intro hNj'
        rw [hcast]
        have e0 : ((c - 1) * ((n : ℝ) * δs + δs) - 1) * h' =
            (c - 1) * ((n : ℝ) * δs + δs) * h' - h' := by ring
        rcases hcase with ⟨hle, hor⟩ | ⟨hNj, hne, hle⟩
        · by_cases hFj : R.F j
          · obtain ⟨θ, hθ0, hpθ, hθd⟩ := hFθ hFj
            obtain ⟨u, hu⟩ : ∃ u, u = (c - 1) * (θ + δs + κ) - 1 := ⟨_, rfl⟩
            have hbound : ((c - 1) * ((n : ℝ) * δs + δs) - 1) * h' ≤ u * h' := by
              apply mul_le_mul_of_nonneg_right _ hh'0
              have : (n : ℝ) * δs + δs ≤ θ + δs + κ := by linarith
              have := mul_le_mul_of_nonneg_left this hc1.le
              rw [hu]; linarith
            rcases le_total u 0 with hu0 | hu0
            · have : u * h' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu0 hh'0
              linarith
            · have hineq : u * (c - 2 - c * θ) ≤ 1 + θ := by
                by_cases hX : 0 ≤ c - 2 - c * θ
                · have hp := hps θ hθ0
                  have hle2 : u ≤ (c - 1) * (θ + δ2) - 1 := by
                    rw [hu]
                    have := mul_le_mul_of_nonneg_left (by linarith : θ + δs + κ ≤ θ + δ2) hc1.le
                    linarith
                  have : u * (c - 2 - c * θ) ≤ ((c - 1) * (θ + δ2) - 1) * (c - 2 - c * θ) :=
                    mul_le_mul_of_nonneg_right hle2 hX
                  linarith
                · have : u * (c - 2 - c * θ) ≤ 0 :=
                    mul_nonpos_of_nonneg_of_nonpos hu0 (by linarith)
                  linarith
              have g := gain_lemma (by linarith) hu0 hineq hh0 hθd (hle' hle)
              rw [← hmdef] at g
              linarith
          · -- the same *N* robot
            have hjj : j' = j := by
              rcases hor with h1 | h1
              · exact absurd h1 hFj
              · exact h1
            have hInv := hInvN hFj
            obtain ⟨r0, hr0⟩ : ∃ r0, r0 = (c - 1) * ((n : ℝ) * δs) - 1 := ⟨_, rfl⟩
            have hr0d : r0 * h ≤ d := by
              have e : r0 * h = (c - 1) * ((n : ℝ) * δs) * h - h := by rw [hr0]; ring
              linarith
            have hθ : ∃ θ, 0 ≤ θ ∧ r0 ≤ θ ∧ θ * h ≤ d := by
              rcases le_total r0 0 with h0 | h0
              · exact ⟨0, le_rfl, h0, by rw [zero_mul]; exact hd0⟩
              · exact ⟨r0, h0, le_rfl, hr0d⟩
            obtain ⟨θ, hθ0, hrθ, hθd⟩ := hθ
            have g := gain_lemma (u := θ + 1 / 8) (by linarith) (by linarith)
              (phi_gain c θ hc5 hc6 hθ0) hh0 hθd (hle' hle)
            rw [← hmdef] at g
            have e : (c - 1) * ((n : ℝ) * δs + δs) ≤ 1 + θ + 1 / 8 := by
              have : (c - 1) * ((n : ℝ) * δs + δs) = r0 + 1 + (c - 1) * δs := by rw [hr0]; ring
              linarith
            have h3 : (c - 1) * ((n : ℝ) * δs + δs) * h' ≤ (1 + θ + 1 / 8) * h' :=
              mul_le_mul_of_nonneg_right e hh'0
            have e4 : (1 + θ + 1 / 8) * h' = h' + (θ + 1 / 8) * h' := by ring
            linarith
        · exact absurd (R.partner j j' hNj hne) hNj'
  obtain ⟨j, h, d, hh0, -, hhL, hd, hInvF, hInvN⟩ := claim N le_rfl
  have hdh : d ≤ h := hd ▸ R.coord_le hX1 j hh0
  have hd0 : 0 ≤ d := hd ▸ abs_nonneg _
  have hhpos : 0 < h := by
    have : (c - 1) ^ (N + 1 - N) = c - 1 := by rw [show N + 1 - N = 1 by omega, pow_one]
    rw [this] at hhL; linarith
  by_cases hF : R.F j
  · have := hInvF hF
    have : h < (-κ + N * δs) * h := by
      calc h = 1 * h := (one_mul h).symm
        _ < (-κ + N * δs) * h := mul_lt_mul_of_pos_right (by linarith) hhpos
    linarith
  · have h1 := hInvN hF
    have hNδ0 : 0 ≤ (N : ℝ) * δs := mul_nonneg (Nat.cast_nonneg N) hδs0.le
    have h4 : 4 * ((N : ℝ) * δs) ≤ (c - 1) * ((N : ℝ) * δs) :=
      mul_le_mul_of_nonneg_right (by linarith) hNδ0
    have h2 : 2 < (c - 1) * ((N : ℝ) * δs) := by linarith
    have : 2 * h < (c - 1) * ((N : ℝ) * δs) * h := mul_lt_mul_of_pos_right h2 hhpos
    linarith

end SRRuns

end MobilityMatters.Survey.EvacuationRows.LineSRLower
