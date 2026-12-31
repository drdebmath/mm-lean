module

public import MobilityMatters.Survey.EvacuationDisk

@[expose] public section

/-!
# Two robots that cover an arc of length `4π/3` by time `1 + 2π/3`: the equality case

Piece of the strict sender/receiver lower bound of [Georgiou2022Asymmetric] Theorem 12
(pp. 12-15; hub task 1481).  Two robots of speed at most `1` that start at the centre of the
unit disk visit, by time `1 + 2π/3`, a part of the circle of length at most `4π/3` ("together
the robots can cover a length of at most `4π/3` on the perimeter", p. 12).  If they visit every
point of an open arc of angular length at least `4π/3`, the length is exactly `4π/3`, both
robots are on the closed arc at time `1 + 2π/3`, and they are not both at the same end of it
(Cases 1-3 of the proof, pp. 13-14, read as the equality case of the covering bound).

Proof (a grid count, no measure theory).  `cover_arc_bound`: if robots of speed `1` visit every
point of an open arc `(a, b)` (`b - a ≤ 2π`), robot `i` only during `[s i, t i]`, then
`b - a ≤ ∑ (t i - s i)`.  Put `n` equally spaced points in the arc (spacing `δ = (b-a)/n`);
their chords are at least `δ - δ³/8`, so robot `i` visits at most `(t i - s i)/(δ - δ³/8) + 1`
of them (`packing_le` of `Survey/EvacuationDisk.lean`); let `n → ∞`.  Then:
* the whole arc, both robots in `[1, τ]` (`τ = 1 + 2π/3`): `2π - (hi - lo) ≤ 4π/3`;
* a robot at time `τ` off the closed arc, at distance `r > 0` from it, visits the arc only during
  `[1, τ - min r 1]`, so the arc would be `≤ 4π/3 - min r 1`;
* both robots at one end `P`: the points of the arc at chord `≥ 1` from `P` (an arc of length `π`)
  are visited only during `[1, τ - 1]`, so `π ≤ 2 (2π/3 - 1)`, false.

| Source | Lean name | Status |
|---|---|---|
| [Georgiou2022Asymmetric] Thm 12, proof pp. 12-14 (covering `4π/3` by time `1 + 2π/3`, equality case) | `cover_rigid` | PROVED |
| covering bound for an arc by unit-speed robots (helper) | `cover_arc_bound` | PROVED |
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSrStrict

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk

/-- A unit-speed trajectory moves at most `|x - y|` between the times `x, y ≥ 0`. -/
theorem cover_dist_le_abs {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hs : SpeedBounded 1 γ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : dist (γ x) (γ y) ≤ |x - y| := by
  rcases le_total x y with h | h
  · have h' := hs x y hx h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h' := hs y x hy h
    rw [dist_comm, abs_of_nonneg (by linarith)]
    linarith

/-- `cos x ≤ cos δ` when `|x|` is between `δ` and `2π - δ`. -/
theorem cover_cos_le {x δ : ℝ} (hδ0 : 0 ≤ δ) (_hδπ : δ ≤ Real.pi) (h1 : δ ≤ |x|)
    (h2 : |x| ≤ 2 * Real.pi - δ) : Real.cos x ≤ Real.cos δ := by
  rw [← Real.cos_abs x]
  rcases le_total |x| Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 h h1
  · rw [← Real.cos_two_pi_sub |x|]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith) (by linarith)

/-- The chord between two points of the circle whose angles differ by between `δ` and
`2π - δ` (with `0 < δ ≤ 1`) is at least `δ - δ³/8`. -/
theorem cover_chord_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {a b : ℝ} (h1 : δ ≤ |a - b|)
    (h2 : |a - b| ≤ 2 * Real.pi - δ) :
    δ - δ ^ 3 / 8 ≤ dist (circlePoint a) (circlePoint b) := by
  have hc := cover_cos_le hδ0.le (by linarith [Real.two_le_pi]) h1 h2
  have hb := Real.cos_bound (x := δ) (by rw [abs_of_pos hδ0]; exact hδ1)
  rw [abs_of_pos hδ0] at hb
  have hcb := (abs_le.mp hb).2
  have hsq := dist_circlePoint_sq a b
  have hD : 0 ≤ dist (circlePoint a) (circlePoint b) := dist_nonneg
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have h4 : 0 ≤ δ ^ 4 := by positivity
  have h6 : δ ^ 6 ≤ δ ^ 4 := by
    have e : δ ^ 6 = δ ^ 4 * δ ^ 2 := by ring
    rw [e]; nlinarith
  have h3 : δ ^ 3 ≤ δ := by
    have e : δ ^ 3 = δ * δ ^ 2 := by ring
    rw [e]; nlinarith
  have hpos : 0 ≤ δ - δ ^ 3 / 8 := by linarith
  have hsq2 : (δ - δ ^ 3 / 8) ^ 2 ≤ dist (circlePoint a) (circlePoint b) ^ 2 := by
    have e1 : (δ - δ ^ 3 / 8) ^ 2 = δ ^ 2 - δ ^ 4 / 4 + δ ^ 6 / 64 := by ring
    rw [e1, hsq]
    linarith
  by_contra hlt
  push Not at hlt
  nlinarith [mul_self_lt_mul_self hD hlt]

/-- A robot that starts at the centre reaches the circle no earlier than time `1`. -/
theorem cover_visit_ge_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h0 : γ 0 = 0)
    (hs : SpeedBounded 1 γ) {u θ : ℝ} (hu : 0 ≤ u) (hv : γ u = circlePoint θ) : 1 ≤ u := by
  have h1 : dist (γ 0) (γ u) = 1 := by
    rw [h0, hv, dist_comm]
    exact Metric.mem_sphere.mp (circlePoint_mem_sphere θ)
  have h2 := hs 0 u le_rfl hu
  linarith

/-- A robot that is at `P` at time `τ` visits a point at distance at least `r` from `P` no
later than time `τ - r`. -/
theorem cover_late_le {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hs : SpeedBounded 1 γ)
    {u τ r θ : ℝ} {P : EuclideanSpace ℝ (Fin 2)} (hu : 0 ≤ u) (huτ : u ≤ τ) (hP : γ τ = P)
    (hv : γ u = circlePoint θ) (hfar : r ≤ dist (circlePoint θ) P) : u ≤ τ - r := by
  have h := hs u τ hu huτ
  rw [hv, hP] at h
  linarith

/-- Two points of the circle whose angles differ by between `π/3` and `5π/3` are at distance
at least `1`. -/
theorem cover_chord_ge_one {x y : ℝ} (h1 : Real.pi / 3 ≤ |x - y|)
    (h2 : |x - y| ≤ 5 * Real.pi / 3) : 1 ≤ dist (circlePoint x) (circlePoint y) := by
  have hc := cover_cos_le (δ := Real.pi / 3) (x := x - y) (by positivity)
    (by linarith [Real.pi_pos]) h1 (by linarith)
  rw [Real.cos_pi_div_three] at hc
  have hsq := dist_circlePoint_sq x y
  have hd : 0 ≤ dist (circlePoint x) (circlePoint y) := dist_nonneg
  nlinarith

/-- **The covering bound for an arc.**  If robots of speed at most `1` visit every point of
the open arc `(a, b)` of the circle (`b - a ≤ 2π`), robot `i` only during the time interval
`[s i, t i]`, then the arc is no longer than the total time: `b - a ≤ ∑ (t i - s i)`. -/
theorem cover_arc_bound {k : ℕ} (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (hspeed : ∀ i, SpeedBounded 1 (γ i)) (s t : Fin k → ℝ) (hs0 : ∀ i, 0 ≤ s i)
    (hst : ∀ i, s i ≤ t i) {a b : ℝ} (hab : a < b) (hb2 : b - a ≤ 2 * Real.pi)
    (hcov : ∀ θ : ℝ, a < θ → θ < b →
      ∃ (i : Fin k) (u : ℝ), s i ≤ u ∧ u ≤ t i ∧ γ i u = circlePoint θ) :
    b - a ≤ ∑ i, (t i - s i) := by
  classical
  have hD : 0 < b - a := by linarith
  by_contra hlt
  push Not at hlt
  have hDS : 0 < (b - a) - ∑ i, (t i - s i) := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnum : 0 ≤ (b - a) ^ 2 / 8 + (k : ℝ) * (b - a) := by
    nlinarith [sq_nonneg (b - a), mul_nonneg hk0 hD.le]
  have hq := div_nonneg hnum hDS.le
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((b - a) ^ 2 / 8 + (k : ℝ) * (b - a)) / ((b - a) - ∑ i, (t i - s i)) + (b - a) + 1)
  have hnpos : (0 : ℝ) < n := by linarith
  have hnlt : (b - a) ^ 2 / 8 + (k : ℝ) * (b - a) < n * ((b - a) - ∑ i, (t i - s i)) := by
    have h := (div_lt_iff₀ hDS).mp (show ((b - a) ^ 2 / 8 + (k : ℝ) * (b - a)) /
      ((b - a) - ∑ i, (t i - s i)) < n by linarith)
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (b - a) / n := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact div_pos hD hnpos
  have hnδ : (n : ℝ) * δ = b - a := by rw [hδdef]; field_simp
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_one hnpos]; linarith
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hδ3 : δ ^ 3 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_left hδ2 hδ0.le]
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = δ - δ ^ 3 / 8 := ⟨_, rfl⟩
  have he : 0 < e := by rw [hedef]; linarith
  have heδ : e ≤ δ := by rw [hedef]; nlinarith [pow_pos hδ0 3]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, ∀ j, θ j = a + ((j : ℝ) + 1 / 2) * δ := ⟨_, fun _ => rfl⟩
  have hθin : ∀ j : Fin n, a < θ j ∧ θ j < b := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.add_one_le_iff.mpr j.2
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hθ]
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hj hδ0.le]
  have habs : ∀ j l : Fin n, j ≠ l →
      1 ≤ |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)| ∧ |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)| ≤ n - 1 := by
    intro j l hjl
    have hjl' : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.add_one_le_iff.mpr j.2
    have hl : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.add_one_le_iff.mpr l.2
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases Nat.lt_or_gt_of_ne hjl' with h | h
    · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((l : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_le_iff.mpr h
      rw [abs_of_neg (by linarith)]
      constructor <;> linarith
    · have h' : ((l : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_le_iff.mpr h
      rw [abs_of_pos (by linarith)]
      constructor <;> linarith
  have hsep : ∀ j l : Fin n, j ≠ l → e ≤ dist (circlePoint (θ j)) (circlePoint (θ l)) := by
    intro j l hjl
    have hdiff : θ j - θ l = (((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * δ := by rw [hθ, hθ]; ring
    obtain ⟨h1, h2⟩ := habs j l hjl
    rw [hedef]
    apply cover_chord_lower hδ0 hδ1
    · rw [hdiff, abs_mul, abs_of_pos hδ0]; nlinarith
    · rw [hdiff, abs_mul, abs_of_pos hδ0]
      nlinarith [mul_le_mul_of_nonneg_right h2 hδ0.le]
  have hc : ∀ j : Fin n, ∃ (i : Fin k) (u : ℝ), s i ≤ u ∧ u ≤ t i ∧
      γ i u = circlePoint (θ j) := fun j => hcov _ (hθin j).1 (hθin j).2
  choose I U hU1 hU2 hU3 using hc
  have hpack : ∀ i : Fin k,
      ((Finset.univ.filter (fun j : Fin n => I j = i)).card : ℝ) * e ≤ t i - s i + e := by
    intro i
    have hinj : Set.InjOn U ↑(Finset.univ.filter (fun j : Fin n => I j = i)) := by
      intro j hj l hl hjl
      have hj' : I j = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      have hl' : I l = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
      by_contra hne
      have hd := hsep j l hne
      have hpt : circlePoint (θ j) = circlePoint (θ l) := by
        rw [← hU3 j, ← hU3 l, hjl, hj', hl']
      rw [hpt, dist_self] at hd
      linarith
    have hcard := Finset.card_image_of_injOn hinj
    have hb : ∀ x ∈ (Finset.univ.filter (fun j : Fin n => I j = i)).image U,
        s i ≤ x ∧ x ≤ t i := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' : I j = i := (Finset.mem_filter.mp hj).2
      have h1 := hU1 j
      have h2 := hU2 j
      rw [hj'] at h1 h2
      exact ⟨h1, h2⟩
    have hsp : ∀ x ∈ (Finset.univ.filter (fun j : Fin n => I j = i)).image U,
        ∀ y ∈ (Finset.univ.filter (fun j : Fin n => I j = i)).image U, x ≠ y →
          e ≤ |x - y| := by
      intro x hx y hy hxy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
      have hj' : I j = i := (Finset.mem_filter.mp hj).2
      have hl' : I l = i := (Finset.mem_filter.mp hl).2
      have hne : j ≠ l := fun h => hxy (by rw [h])
      have hd := hsep j l hne
      have h1 := hU1 j
      have h3 := hU3 j
      have h1' := hU1 l
      have h3' := hU3 l
      rw [hj'] at h1 h3
      rw [hl'] at h1' h3'
      have hlip := cover_dist_le_abs (hspeed i) (le_trans (hs0 i) h1) (le_trans (hs0 i) h1')
      rw [h3, h3'] at hlip
      linarith
    have hp := packing_le _ ((Finset.univ.filter (fun j : Fin n => I j = i)).image U) e
      (s i) (t i) rfl he (hst i) hb hsp
    rw [hcard] at hp
    exact hp
  have hfib : (n : ℝ) =
      ∑ i : Fin k, ((Finset.univ.filter (fun j : Fin n => I j = i)).card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := I) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin k))) (fun j _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have htot : (n : ℝ) * e ≤ ∑ i, (t i - s i) + k * e := by
    calc (n : ℝ) * e
        = ∑ i : Fin k, ((Finset.univ.filter (fun j : Fin n => I j = i)).card : ℝ) * e := by
          rw [hfib, Finset.sum_mul]
      _ ≤ ∑ i : Fin k, (t i - s i + e) := Finset.sum_le_sum (fun i _ => hpack i)
      _ = ∑ i, (t i - s i) + k * e := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hne : (n : ℝ) * e = (b - a) - (b - a) * δ ^ 2 / 8 := by
    rw [hedef]
    have e2 : (n : ℝ) * (δ - δ ^ 3 / 8) = n * δ - (n * δ) * δ ^ 2 / 8 := by ring
    rw [e2, hnδ]
  have hke : (k : ℝ) * e ≤ k * δ := mul_le_mul_of_nonneg_left heδ hk0
  have hbd : (b - a) * δ ^ 2 ≤ (b - a) * δ := mul_le_mul_of_nonneg_left hδ2 hD.le
  have hfin : (b - a) - ∑ i, (t i - s i) ≤ ((b - a) / 8 + k) * δ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfin hnpos.le
  have e3 : (n : ℝ) * (((b - a) / 8 + k) * δ) = (b - a) ^ 2 / 8 + k * (b - a) := by
    calc (n : ℝ) * (((b - a) / 8 + k) * δ) = ((b - a) / 8 + k) * (n * δ) := by ring
      _ = (b - a) ^ 2 / 8 + k * (b - a) := by rw [hnδ]; ring
  linarith

/-- **The equality case of the covering bound.**  Two robots of speed at most `1` start at the
centre.  If, by time `1 + 2π/3`, they have visited every point `circlePoint θ` with
`hi < θ < lo + 2π`, where `0 ≤ hi - lo ≤ 2π/3` (an open arc of angular length at least `4π/3`),
then `hi - lo = 2π/3`, each robot is on the closed arc `circlePoint '' [hi, lo + 2π]` at time
`1 + 2π/3`, and the two robots are neither both at `circlePoint lo` nor both at
`circlePoint hi` at that time. -/
theorem cover_rigid {k : ℕ} (hk : k = 2) {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hstart : ∀ i, γ i 0 = 0) (hspeed : ∀ i, SpeedBounded 1 (γ i))
    {lo hi : ℝ} (hlohi : lo ≤ hi) (hw : hi - lo ≤ 2 * Real.pi / 3)
    (hcov : ∀ θ : ℝ, hi < θ → θ < lo + 2 * Real.pi →
      ∃ (i : Fin k) (t : ℝ), 0 ≤ t ∧ t ≤ 1 + 2 * Real.pi / 3 ∧ γ i t = circlePoint θ) :
    hi - lo = 2 * Real.pi / 3 ∧
      (∀ i, ∃ ψ : ℝ, hi ≤ ψ ∧ ψ ≤ lo + 2 * Real.pi ∧
        γ i (1 + 2 * Real.pi / 3) = circlePoint ψ) ∧
      (∀ i j, i ≠ j → ¬ (γ i (1 + 2 * Real.pi / 3) = circlePoint lo ∧
        γ j (1 + 2 * Real.pi / 3) = circlePoint lo)) ∧
      (∀ i j, i ≠ j → ¬ (γ i (1 + 2 * Real.pi / 3) = circlePoint hi ∧
        γ j (1 + 2 * Real.pi / 3) = circlePoint hi)) := by
  subst hk
  have hpi3 := Real.two_le_pi
  have hpi4 := Real.pi_le_four
  set τ : ℝ := 1 + 2 * Real.pi / 3 with hτ
  have key : ∀ (T : Fin 2 → ℝ) (a b : ℝ), (∀ j, 1 ≤ T j) → a < b → b - a ≤ 2 * Real.pi →
      (∀ θ : ℝ, a < θ → θ < b →
        ∃ (j : Fin 2) (u : ℝ), 1 ≤ u ∧ u ≤ T j ∧ γ j u = circlePoint θ) →
      b - a ≤ (T 0 - 1) + (T 1 - 1) := by
    intro T a b hT hab hb2 hc
    have h := cover_arc_bound γ hspeed (fun _ => 1) T (fun _ => zero_le_one) hT hab hb2 hc
    rw [Fin.sum_univ_two] at h
    exact h
  -- the length of the arc
  have hP1 := key (fun _ => τ) hi (lo + 2 * Real.pi) (fun _ => by linarith) (by linarith)
    (by linarith)
    (by
      intro θ h1 h2
      obtain ⟨j, u, hu0, huτ, hv⟩ := hcov θ h1 h2
      exact ⟨j, u, cover_visit_ge_one (hstart j) (hspeed j) hu0 hv, huτ, hv⟩)
  have hEq : hi - lo = 2 * Real.pi / 3 := by linarith
  -- the robots are on the closed arc at time `τ`
  have hcont : Continuous circlePoint :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact dist_circlePoint_le x y).continuous
  have hpos : ∀ i, ∃ ψ : ℝ, hi ≤ ψ ∧ ψ ≤ lo + 2 * Real.pi ∧ γ i τ = circlePoint ψ := by
    intro i
    by_contra hnot
    have hclosed : IsClosed (circlePoint '' Set.Icc hi (lo + 2 * Real.pi)) :=
      (isCompact_Icc.image hcont).isClosed
    have hpC : γ i τ ∉ circlePoint '' Set.Icc hi (lo + 2 * Real.pi) := by
      rintro ⟨ψ, ⟨h1, h2⟩, hψ⟩
      exact hnot ⟨ψ, h1, h2, hψ.symm⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl _ hpC
    have hfar : ∀ ψ, hi ≤ ψ → ψ ≤ lo + 2 * Real.pi →
        min r 1 ≤ dist (circlePoint ψ) (γ i τ) := by
      intro ψ h1 h2
      by_contra hlt
      push Not at hlt
      have hm : circlePoint ψ ∈ Metric.ball (γ i τ) r :=
        Metric.mem_ball.mpr (lt_of_lt_of_le hlt (min_le_left _ _))
      exact hball hm ⟨ψ, ⟨h1, h2⟩, rfl⟩
    have hr' : 0 < min r 1 := lt_min hr one_pos
    have hr1 : min r 1 ≤ 1 := min_le_right r 1
    have h := key (fun j => if j = i then τ - min r 1 else τ) hi (lo + 2 * Real.pi)
      (fun j => by
        split_ifs
        · linarith
        · linarith)
      (by linarith) (by linarith)
      (by
        intro θ h1 h2
        obtain ⟨j, u, hu0, huτ, hv⟩ := hcov θ h1 h2
        refine ⟨j, u, cover_visit_ge_one (hstart j) (hspeed j) hu0 hv, ?_, hv⟩
        split_ifs with hji
        · subst hji
          exact cover_late_le (hspeed j) hu0 huτ rfl hv (hfar θ h1.le h2.le)
        · exact huτ)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | m, hm⟩
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr (Fin.ext rfl)
      · omega
    · have e0 : (if (0 : Fin 2) = 0 then τ - min r 1 else τ) = τ - min r 1 := by simp
      have e1 : (if (1 : Fin 2) = 0 then τ - min r 1 else τ) = τ := by simp
      linarith
    · have e0 : (if (0 : Fin 2) = 1 then τ - min r 1 else τ) = τ := by simp
      have e1 : (if (1 : Fin 2) = 1 then τ - min r 1 else τ) = τ - min r 1 := by simp
      linarith
  -- two robots at the same point at time `τ` means every robot is there
  have hboth : ∀ (P : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2), i ≠ j → γ i τ = P →
      γ j τ = P → ∀ m, γ m τ = P := by
    intro P i j hij hiP hjP m
    by_cases hm : m = i
    · rw [hm]; exact hiP
    · have hmj : m = j := by
        have h1 : (m : ℕ) ≠ i := fun h => hm (Fin.ext h)
        have h2 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        have := m.isLt
        have := i.isLt
        have := j.isLt
        exact Fin.ext (by omega)
      rw [hmj]; exact hjP
  refine ⟨hEq, hpos, ?_, ?_⟩
  · rintro i j hij ⟨hiP, hjP⟩
    have hall := hboth _ i j hij hiP hjP
    have h := key (fun _ => τ - 1) hi (lo + 5 * Real.pi / 3) (fun _ => by linarith)
      (by linarith) (by linarith)
      (by
        intro θ h1 h2
        obtain ⟨m, u, hu0, huτ, hv⟩ := hcov θ h1 (by linarith)
        refine ⟨m, u, cover_visit_ge_one (hstart m) (hspeed m) hu0 hv, ?_, hv⟩
        refine cover_late_le (hspeed m) hu0 huτ (hall m) hv ?_
        apply cover_chord_ge_one
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith)
    linarith
  · rintro i j hij ⟨hiP, hjP⟩
    have hall := hboth _ i j hij hiP hjP
    have h := key (fun _ => τ - 1) (hi + Real.pi / 3) (lo + 2 * Real.pi)
      (fun _ => by linarith) (by linarith) (by linarith)
      (by
        intro θ h1 h2
        obtain ⟨m, u, hu0, huτ, hv⟩ := hcov θ (by linarith) h2
        refine ⟨m, u, cover_visit_ge_one (hstart m) (hspeed m) hu0 hv, ?_, hv⟩
        refine cover_late_le (hspeed m) hu0 huτ (hall m) hv ?_
        apply cover_chord_ge_one
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith)
    linarith

end MobilityMatters.Survey.EvacuationRows.DiskSrStrict
