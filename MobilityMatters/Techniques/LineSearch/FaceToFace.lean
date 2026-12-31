module

public import MobilityMatters.Techniques.Trajectories.LightCone
public import MobilityMatters.Assemble.Search.ComposeFacts

@[expose] public section

/-!
# Face-to-face runs on the line: every team needs the ratio `9`

[Bampas2019Speeds] §3.2, Lemma 3.3 and Corollary 3.4, in a finite form.  `LineRuns k` is a family of
runs of `k` unit-speed robots on the line, one for every exit `(x, 0)` with `|x| ≥ 1`, with the
face-to-face causality of `Cone` and the deadline `T·|x|`; `LineRuns.nine_le` is `9 ≤ T`.

* `key_ineq`, `iterate_false`: the iteration, on real numbers only;
* `dist_on_line`, `lp_zero`, `lp_one`, `contOn`, `first_hit`: points of the line and the first visit;
* `LineRuns`, `LineRuns.step`, `LineRuns.nine_le`: the runs and the bound.

No model of a family is used.  Moved verbatim from `Survey/EvacuationRows/LineF2FLower.lean`
(hub task #4672; the namespace is unchanged), which keeps the rows.
-/

namespace MobilityMatters.Survey.EvacuationRows.LineF2FLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationRows.Cone

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The iteration (real numbers only) -/

/-- **The quadratic inequality**: for `8 < c < 9`, `δ = (9−c)/36` and `θ ≥ 0`,
`(θ + δ)(c − 2 − cθ) ≤ 1 + θ`: the map `θ ↦ (1+θ)/(c−2−cθ)` gains at least `δ`. -/
theorem key_ineq (c θ : ℝ) (hc8 : 8 < c) (hc9 : c < 9) (hθ : 0 ≤ θ) :
    (θ + (9 - c) / 36) * (c - 2 - c * θ) ≤ 1 + θ := by
  have h1 : 0 ≤ (2 * c * θ - (c - 3)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (9 - c) * c * θ := by
    have : 0 ≤ 9 - c := by linarith
    positivity
  have h3 : 0 < (9 - c) * (11 * c - c ^ 2 - 9) := by
    apply mul_pos <;> nlinarith
  have hc : 0 < c := by linarith
  -- `4c · (1 + θ − (θ+δ)(c−2−cθ)) = h1 + (9−c)·c·θ·4c/36 + (9−c)(11c−c²−9)/9`
  have key : 4 * c * ((1 + θ) - (θ + (9 - c) / 36) * (c - 2 - c * θ)) =
      (2 * c * θ - (c - 3)) ^ 2 + (c / 9) * ((9 - c) * c * θ) +
        (9 - c) * (11 * c - c ^ 2 - 9) / 9 := by ring
  have : 0 ≤ 4 * c * ((1 + θ) - (θ + (9 - c) / 36) * (c - 2 - c * θ)) := by
    rw [key]
    have : 0 ≤ (c / 9) * ((9 - c) * c * θ) := mul_nonneg (by positivity) h2
    linarith
  have h4c : 0 < 4 * c := by linarith
  have := (mul_nonneg_iff_of_pos_left h4c).mp this
  linarith

/-- **The iteration.**  A relation `R h d` ("some robot is at distance `d` at time `h`") with
`d ≤ h` and the step of [Bampas2019Speeds] Lemma 3.3 cannot hold at a large time. -/
theorem iterate_false (c H : ℝ) (hc8 : 8 < c) (hc9 : c < 9) (R : ℝ → ℝ → Prop)
    (hspeed : ∀ h d, R h d → 0 ≤ d ∧ d ≤ h)
    (hstep : ∀ h d, R h d → c - 1 ≤ h → h ≤ H →
      ∃ h', R h' ((h + d) / (c - 1)) ∧ h' ≤ h - d - (h + d) / (c - 1))
    (N : ℕ) (hN : 1 < N * ((9 - c) / 36)) (hH : (c - 1) ^ (N + 1) ≤ H)
    (hstart : ∃ d, R H d) : False := by
  set δ := (9 - c) / 36 with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hc1 : 1 ≤ c - 1 := by linarith
  have hc1' : 0 < c - 1 := by linarith
  have claim : ∀ n : ℕ, n ≤ N → ∃ h d, R h d ∧ h ≤ H ∧ (c - 1) ^ (N + 1 - n) ≤ h ∧
      (n : ℝ) * δ * h ≤ d := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨d, hd⟩ := hstart
      exact ⟨H, d, hd, le_rfl, by simpa using hH, by simp [(hspeed _ _ hd).1]⟩
    | succ n ih =>
      intro hn
      obtain ⟨h, d, hR, hhH, hhp, hθ⟩ := ih (by omega)
      have hsp := hspeed h d hR
      have hexp : N + 1 - n = (N - n) + 1 := by omega
      have hpow1 : c - 1 ≤ (c - 1) ^ (N + 1 - n) := by
        rw [hexp]
        calc c - 1 = (c - 1) ^ 1 := (pow_one _).symm
          _ ≤ (c - 1) ^ (N - n + 1) := pow_le_pow_right₀ hc1 (by omega)
      have hch : c - 1 ≤ h := hpow1.trans hhp
      obtain ⟨h', hR', hh'⟩ := hstep h d hR hch hhH
      set m := (h + d) / (c - 1) with hm
      have hsp' := hspeed h' m hR'
      have hmh : h / (c - 1) ≤ m := by
        rw [hm]; apply div_le_div_of_nonneg_right _ hc1'.le; linarith
      have hh0 : 0 < h := lt_of_lt_of_le (by linarith) hch
      refine ⟨h', m, hR', by linarith, ?_, ?_⟩
      · -- the time shrinks by at most the factor `c − 1`
        have e : N + 1 - (n + 1) = N - n := by omega
        rw [e]
        have : (c - 1) ^ (N - n) = (c - 1) ^ (N + 1 - n) / (c - 1) := by
          rw [hexp, pow_succ, mul_div_assoc, div_self (ne_of_gt hc1'), mul_one]
        rw [this]
        calc (c - 1) ^ (N + 1 - n) / (c - 1) ≤ h / (c - 1) :=
              div_le_div_of_nonneg_right hhp hc1'.le
          _ ≤ m := hmh
          _ ≤ h' := hsp'.2
      · -- the ratio gains `δ`
        set θ := (n : ℝ) * δ with hθdef
        have hθ0 : 0 ≤ θ := by positivity
        have hk := key_ineq c θ hc8 hc9 hθ0
        have hmul : m * (c - 1) = h + d := by
          rw [hm]; field_simp
        set u := θ + δ with hu
        have hu0 : 0 ≤ u := by linarith
        -- `f(d) ≥ f(θh) ≥ 0`, `f(d) = (1+u)(h+d) − (c−1)u(h−d)`
        have hf : (c - 1) * u * (h - d) ≤ (1 + u) * (h + d) := by
          have h1 : (c - 1) * u * (h - θ * h) ≤ (1 + u) * (h + θ * h) := by
            have : u * (c - 2 - c * θ) ≤ 1 + θ := by rw [hu]; linarith
            nlinarith
          have h2 : 0 ≤ ((1 + u) + (c - 1) * u) * (d - θ * h) := by
            apply mul_nonneg
            · nlinarith
            · linarith
          nlinarith
        have hgoal : u * h' ≤ m := by
          have e1 : u * h' ≤ u * (h - d - m) := mul_le_mul_of_nonneg_left hh' hu0
          have e2 : u * (h - d - m) ≤ m := by
            have : (c - 1) * (u * (h - d - m)) ≤ (c - 1) * m := by
              have : (c - 1) * (u * (h - d - m)) = (c - 1) * u * (h - d) - u * (h + d) := by
                rw [← hmul]; ring
              rw [this, mul_comm (c - 1) m, hmul]
              linarith
            exact le_of_mul_le_mul_left this hc1'
          linarith
        have : ((n + 1 : ℕ) : ℝ) * δ = u := by push_cast; rw [hu, hθdef]; ring
        rw [this]
        exact hgoal
  obtain ⟨h, d, hR, -, hhp, hθ⟩ := claim N le_rfl
  have hsp := hspeed h d hR
  have hpos : 0 < h := by
    have : (c - 1) ^ (N + 1 - N) = c - 1 := by
      rw [show N + 1 - N = 1 by omega, pow_one]
    rw [this] at hhp
    linarith
  have : h < (N : ℝ) * δ * h := by
    calc h = 1 * h := (one_mul h).symm
      _ < (N : ℝ) * δ * h := mul_lt_mul_of_pos_right hN hpos
  linarith

/-! ## 2. Points of the line, first discoveries -/

/-- The distance of two points of the line is the distance of their coordinates. -/
theorem dist_on_line {p q : E} (hp : p 1 = 0) (hq : q 1 = 0) : dist p q = |p 0 - q 0| := by
  have := dist_line (p 0) (q 0)
  rwa [← linePoint_eq hp, ← linePoint_eq hq] at this

/-- The first coordinate of the point `(x, 0)` of the plane is `x`. -/
@[simp] theorem lp_zero (x : ℝ) : (!₂[x, 0] : E) 0 = x := by simp
/-- The second coordinate of the point `(x, 0)` of the plane is `0`: it lies on the line. -/
@[simp] theorem lp_one (x : ℝ) : (!₂[x, 0] : E) 1 = 0 := by simp

/-- A unit-speed trajectory is continuous on the times `t ≥ 0`. -/
theorem contOn {g : ℝ → E} (h : SpeedBounded 1 g) : ContinuousOn g (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  have := lip_abs h (Set.mem_Ici.mp ha) (Set.mem_Ici.mp hb)
  rw [Real.dist_eq] at hab
  linarith

/-- **The first discovery is attained**: if some robot reaches `v`, there is a first time at
which a robot is at `v`. -/
theorem first_hit {k : ℕ} (γ : Fin k → ℝ → E) (hsp : ∀ i, SpeedBounded 1 (γ i)) (v : E)
    (hex : ∃ i t, 0 ≤ t ∧ γ i t = v) :
    ∃ F, 0 ≤ F ∧ (∃ j, γ j F = v) ∧ ∀ j h, 0 ≤ h → γ j h = v → F ≤ h := by
  set S : Set ℝ := ⋃ j, (Set.Ici 0 ∩ γ j ⁻¹' {v}) with hS
  have hclosed : IsClosed S :=
    isClosed_iUnion_of_finite fun j =>
      (contOn (hsp j)).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hne : S.Nonempty := by
    obtain ⟨i, t, ht0, ht⟩ := hex
    exact ⟨t, Set.mem_iUnion.mpr ⟨i, Set.mem_Ici.mpr ht0, ht⟩⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact hj.1⟩
  have hmem := hclosed.csInf_mem hne hbdd
  obtain ⟨j, hj0, hjv⟩ := Set.mem_iUnion.mp hmem
  refine ⟨sInf S, hj0, ⟨j, hjv⟩, fun j' h hh hv => ?_⟩
  exact csInf_le hbdd (Set.mem_iUnion.mpr ⟨j', Set.mem_Ici.mpr hh, hv⟩)

/-! ## 3. The runs of a strategy on the line, and the step -/

/-- The runs of a face-to-face strategy of `k` unit-speed robots on the line, one for every
exit `(x, 0)`, `|x| ≥ 1`, that evacuates every exit by `T·|x|`. -/
structure LineRuns (k : ℕ) where
  γ : ℝ → Fin k → ℝ → E
  T : ℝ
  start : ∀ x, 1 ≤ |x| → ∀ i, γ x i 0 = 0
  speed : ∀ x, 1 ≤ |x| → ∀ i, SpeedBounded 1 (γ x i)
  line : ∀ x, 1 ≤ |x| → ∀ i t, 0 ≤ t → γ x i t 1 = 0
  causal : ∀ x y, 1 ≤ |x| → 1 ≤ |y| → F2FCausal (γ x) (γ y) !₂[x, 0] !₂[y, 0]
  solve : ∀ x, 1 ≤ |x| → ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T * |x| ∧ γ x i t = !₂[x, 0]

namespace LineRuns

variable {k : ℕ} (R : LineRuns k)

/-- A robot is never farther from the origin than the time. -/
theorem coord_le {x : ℝ} (hx : 1 ≤ |x|) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    |R.γ x i t 0| ≤ t := by
  have h := lip_le (R.speed x hx i) le_rfl ht
  rw [R.start x hx i, dist_on_line (R.line x hx i t ht) (by simp)] at h
  simpa using h

/-- **The step** ([Bampas2019Speeds] Lemma 3.3, one instance).  In the run of the far exit
`X`, let robot `i` be at distance `d` at time `s < X`, and `m = (s+d)/(c−1) ≥ 1`.  Then some
robot is at distance `m` at a time `≤ s − d − m` in the same run: the exit `m` on the other
side was found by then, since robot `i` could not reach it by its deadline `< c·m` from where
it is at `s`. -/
theorem step {c X : ℝ} (hc : 1 < c) (hT : R.T < c) (hX : 1 ≤ X)
    (i : Fin k) {s : ℝ} (hs0 : 0 ≤ s) (hsX : s < X)
    (hm : 1 ≤ (s + |R.γ X i s 0|) / (c - 1)) :
    ∃ j h, 0 ≤ h ∧ h ≤ s - |R.γ X i s 0| - (s + |R.γ X i s 0|) / (c - 1) ∧
      |R.γ X j h 0| = (s + |R.γ X i s 0|) / (c - 1) := by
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
  have hon : ∀ x, 1 ≤ |x| → ∀ j t, 0 ≤ t →
      R.γ x j t = !₂[R.γ x j t 0, 0] := fun x hx j t ht => linePoint_eq (R.line x hx j t ht)
  -- distance from the robot at `s` to the exit `y`
  have hdist_p : dist (R.γ X i s) (!₂[y, 0]) = d + m := by
    rw [dist_on_line (R.line X hX1 i s hs0) (by simp), lp_zero]
    exact hpy
  -- the first discovery in the run of `X` is not before `X`
  have hFa : ∀ j h, 0 ≤ h → R.γ X j h = !₂[X, 0] → X ≤ h := by
    intro j h hh hv
    have := R.coord_le hX1 j hh
    rw [hv, lp_zero, abs_of_nonneg (by linarith)] at this
    exact this
  -- the first discovery in the run of `y`
  obtain ⟨Fb, hFb0, ⟨jb, hjb⟩, hFb⟩ := first_hit (R.γ y) (R.speed y hy1) (!₂[y, 0])
    (by obtain ⟨t, ht0, -, ht⟩ := R.solve y hy1 i; exact ⟨i, t, ht0, ht⟩)
  have h0 : ∀ j, R.γ X j 0 = R.γ y j 0 := fun j => by rw [R.start X hX1, R.start y hy1]
  have hc' := R.causal X y hX1 hy1
  have hsa := R.speed X hX1
  have hsb := R.speed y hy1
  rcases agree_or_cone hsa hsb h0 hFa hFb hc' i s with hagree | ⟨D, hD0, hDs, -, hcone⟩
  · -- robot `i` moves as in the run of `X` up to `s`
    obtain ⟨t, ht0, htT, hty⟩ := R.solve y hy1 i
    rw [hyabs] at htT
    have hTm : R.T * m < c * m := mul_lt_mul_of_pos_right hT hm0
    by_cases hts : s ≤ t
    · exfalso
      have h1 := lip_le (hsb i) hs0 hts
      rw [hty, ← hagree s hs0 le_rfl, dist_comm, hdist_p] at h1
      linarith
    · rw [not_le] at hts
      have hXt : R.γ X i t = !₂[y, 0] := (hagree t ht0 hts.le).trans hty
      have h1 := lip_le (hsa i) ht0 hts.le
      rw [hXt, hdist_p] at h1
      refine ⟨i, t, ht0, by linarith, ?_⟩
      rw [hXt, lp_zero, hyabs]
  · rcases hcone with hcX | hcy
    · exfalso
      have := dist_nonneg (x := R.γ X i D) (y := !₂[X, 0])
      linarith
    · have h1 := lip_le (hsa i) hD0 hDs
      have htri := dist_triangle (R.γ X i s) (R.γ X i D) (!₂[y, 0])
      rw [hdist_p] at htri
      have hFbs : Fb ≤ s - d - m := by linarith
      have hFb1 : m ≤ Fb := by
        have := lip_le (hsb jb) le_rfl hFb0
        rw [hjb, R.start y hy1, dist_on_line (by simp) (by simp)] at this
        simpa [hyabs] using this
      have hpos : 0 < min X Fb := lt_min (by linarith) (by linarith)
      have hagb := agree_before hsa hsb h0 hFa hFb hc' hpos jb hFb0
        (le_min (by linarith) le_rfl)
      refine ⟨jb, Fb, hFb0, hFbs, ?_⟩
      rw [hagb, hjb, lp_zero, hyabs]

/-- **No ratio below `9`** for the runs on the line. -/
theorem nine_le (hk : 0 < k) : 9 ≤ R.T := by
  by_contra hT
  rw [not_le] at hT
  set c := (max R.T 8 + 9) / 2 with hcdef
  have hc8 : 8 < c := by have := le_max_right R.T 8; rw [hcdef]; linarith
  have hc9 : c < 9 := by
    have : max R.T 8 < 9 := max_lt hT (by norm_num)
    rw [hcdef]; linarith
  have hTc : R.T < c := by
    have := le_max_left R.T 8
    have : max R.T 8 < 9 := max_lt hT (by norm_num)
    rw [hcdef]; linarith
  set N : ℕ := ⌈36 / (9 - c)⌉₊ + 1 with hNdef
  have hN : 1 < (N : ℝ) * ((9 - c) / 36) := by
    have h9 : 0 < 9 - c := by linarith
    have hceil := Nat.le_ceil (36 / (9 - c))
    have : (N : ℝ) = (⌈36 / (9 - c)⌉₊ : ℝ) + 1 := by rw [hNdef]; push_cast; ring
    have hgt : 36 / (9 - c) < N := by linarith
    rw [div_lt_iff₀ h9] at hgt
    nlinarith
  have hc1 : 0 < c - 1 := by linarith
  set H : ℝ := (c - 1) ^ (N + 1) with hH
  set X : ℝ := H + 1 with hX
  have hH0 : 0 ≤ H := pow_nonneg hc1.le _
  have hX1 : 1 ≤ |X| := by rw [abs_of_nonneg (by linarith)]; linarith
  apply iterate_false c H hc8 hc9 (fun h d => 0 ≤ h ∧ ∃ j, |R.γ X j h 0| = d)
  · rintro h d ⟨hh, j, hj⟩
    exact ⟨hj ▸ abs_nonneg _, hj ▸ R.coord_le hX1 j hh⟩
  · rintro h d ⟨hh, j, hj⟩ hch hhH
    have hm : 1 ≤ (h + |R.γ X j h 0|) / (c - 1) := by
      rw [hj, le_div_iff₀ hc1]
      have : 0 ≤ d := hj ▸ abs_nonneg _
      linarith
    obtain ⟨j', h', hh', hle, hj'⟩ := R.step (by linarith) hTc (by linarith) j hh
      (by linarith) hm
    rw [hj] at hle hj'
    exact ⟨h', ⟨hh', j', hj'⟩, hle⟩
  · exact hN
  · exact le_rfl
  · exact ⟨_, hH0, ⟨0, hk⟩, rfl⟩

end LineRuns

end MobilityMatters.Survey.EvacuationRows.LineF2FLower
