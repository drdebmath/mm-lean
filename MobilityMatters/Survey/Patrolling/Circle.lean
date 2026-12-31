module

public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Techniques.Geometry.UnitCircle
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Patrolling.Models.Circle
public import MobilityMatters.Survey.Patrolling.Models.CircleTwoWay
public import MobilityMatters.Survey.Patrolling.Models.Common
public import MobilityMatters.Formalization.Claims.Patrolling.Circle
public import MobilityMatters.Formalization.Claims.Patrolling.CircleTwoWay
public import MobilityMatters.Survey.Patrolling.Models.Assumptions.CircleTwoWay
public import MobilityMatters.Survey.Patrolling.Models.Assumptions.Circle

@[expose] public section

/-!
# One robot circling a closed fence

The generated circle obligations of `patrolling` are either `Claim` with every
bound `finite`, or the real lower bound `L / Σ v_i`. This file supplies the
solver those claims need: one robot walks around the circle of circumference `L`
at its own speed `v₀`, so the idle time is `L / v₀` when both are positive, and
`0` on the degenerate circle of length `0`.

The same motion is one-way and stays on the circle, so it is a strategy of both
`model_circle` and `model_circle_two_way`.
-/

noncomputable section

namespace MobilityMatters.Survey.Patrolling.Circle

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Techniques.Geometry.UnitCircle
open MobilityMatters.Survey.Patrolling.Models
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-! ## Points of the circle -/

/-- The point of the fence circle of circumference `ℓ` at angle `θ` is the unit-circle point at `θ` scaled by the radius `ℓ / (2π)`. -/
lemma fencePoint_eq_smul (ℓ θ : ℝ) :
    fencePoint ℓ θ = (ℓ / (2 * Real.pi)) • circlePoint θ := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [fencePoint, circlePoint_zero, circlePoint_one]

/-- `fencePoint ℓ` is `2π`-periodic in the angle: adding any integer multiple of `2π` does not move the point. -/
lemma fencePoint_add_period (ℓ θ : ℝ) (n : ℤ) :
    fencePoint ℓ (θ + n * (2 * Real.pi)) = fencePoint ℓ θ := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [fencePoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- On the degenerate circle of circumference `0`, every angle gives the origin. -/
lemma fencePoint_zero (θ : ℝ) : fencePoint 0 θ = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [fencePoint]

/-- If some point lies on the circle of circumference `ℓ` (a sphere of radius `ℓ / (2π)`), then `ℓ` is nonnegative. -/
lemma len_nonneg_of_mem_circlePlane {ℓ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ circlePlane ℓ) : 0 ≤ ℓ := by
  rw [circlePlane, Metric.mem_sphere, dist_eq_norm, sub_zero] at hp
  have hρ : 0 ≤ ℓ / (2 * Real.pi) := by linarith [norm_nonneg p]
  have h2 : 0 < 2 * Real.pi := by positivity
  have hmul : 0 ≤ ℓ / (2 * Real.pi) * (2 * Real.pi) := mul_nonneg hρ h2.le
  have hcancel : ℓ / (2 * Real.pi) * (2 * Real.pi) = ℓ := by field_simp
  rwa [hcancel] at hmul

/-- The only point of the circle of circumference `0` is the origin. -/
lemma eq_zero_of_mem_circlePlane_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ circlePlane 0) : p = 0 := by
  rw [circlePlane, Metric.mem_sphere, dist_eq_norm, sub_zero] at hp
  simpa using hp

/-- For `0 ≤ ℓ`, every `fencePoint ℓ θ` lies on the circle of circumference `ℓ`. -/
lemma fencePoint_mem_circlePlane {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (θ : ℝ) :
    fencePoint ℓ θ ∈ circlePlane ℓ := by
  rw [circlePlane, Metric.mem_sphere, dist_eq_norm, sub_zero, fencePoint_eq_smul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hℓ (by positivity : 0 ≤ 2 * Real.pi))]
  have h1 : ‖circlePoint θ‖ = 1 := by
    have hmem := circlePoint_mem_sphere θ
    rwa [Metric.mem_sphere, dist_eq_norm, sub_zero] at hmem
  rw [h1, mul_one]

/-- For `0 ≤ ℓ`, the Euclidean distance between two fence points is at most the radius `ℓ / (2π)` times the angle difference `|a - b|`. -/
lemma dist_fencePoint_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a b : ℝ) :
    dist (fencePoint ℓ a) (fencePoint ℓ b) ≤ (ℓ / (2 * Real.pi)) * |a - b| := by
  rw [fencePoint_eq_smul, fencePoint_eq_smul, dist_smul₀, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hℓ (by positivity : 0 ≤ 2 * Real.pi))]
  gcongr
  exact dist_circlePoint_le a b

/-- An angle of a point of the circle of circumference `ℓ`. Any angle works; the
witness is the one `exists_angle_of_mem_sphere` chooses. -/
lemma angle_exists {ℓ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (h : p ∈ circlePlane ℓ) :
    ∃ θ, p = fencePoint ℓ θ :=
  exists_angle_of_mem_sphere (by simpa [circlePlane] using h)

/-- An angle of a point `p` of the circle of circumference `ℓ`, chosen with `Classical.choose`; it is `0` when `p` is not on that circle. -/
noncomputable def circleAngle (ℓ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h : p ∈ circlePlane ℓ then Classical.choose (angle_exists h) else 0

/-- A point `p` on the circle of circumference `ℓ` equals the fence point at its chosen angle `circleAngle ℓ p`. -/
lemma circleAngle_spec {ℓ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ circlePlane ℓ) :
    p = fencePoint ℓ (circleAngle ℓ p) := by
  simpa [circleAngle, hp] using Classical.choose_spec (angle_exists hp)

/-! ## The cyclic trajectory -/

/-- Walk counterclockwise at speed `v` from `start`, once `ℓ` and `v` are positive.
Otherwise stay at `start`. -/
def spin (ℓ v : ℝ) (start : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if 0 < ℓ ∧ 0 < v then
    fencePoint ℓ (circleAngle ℓ start + (v / (ℓ / (2 * Real.pi))) * t)
  else
    start

/-- Idle time claimed for fence length `ℓ` and speed `spd 0`. The team is not read:
one robot patrols the circle. -/
def idleBound (ℓ : ℝ) (_k : ℕ) (spd : ℕ → ℝ) : ℝ :=
  if 0 < ℓ ∧ 0 < spd 0 then ℓ / spd 0 else 0

/-- For `0 ≤ v`, the trajectory `spin ℓ v start` never moves faster than speed `v` (`SpeedBounded v`); in the degenerate case it is constant. -/
lemma spin_speed {ℓ v : ℝ} (hv : 0 ≤ v) (start : EuclideanSpace ℝ (Fin 2)) :
    SpeedBounded v (spin ℓ v start) := by
  intro s t hs hst
  unfold spin
  split_ifs with h
  · set ρ : ℝ := ℓ / (2 * Real.pi)
    set ω : ℝ := v / ρ
    have hρ : 0 < ρ := by
      have hℓ : 0 < ℓ := h.1
      positivity
    have hω : 0 ≤ ω := div_nonneg hv hρ.le
    have hdist :=
      dist_fencePoint_le (le_of_lt h.1) (circleAngle ℓ start + ω * s)
        (circleAngle ℓ start + ω * t)
    have habs :
        |(circleAngle ℓ start + ω * s) - (circleAngle ℓ start + ω * t)| = ω * (t - s) := by
      have :
          (circleAngle ℓ start + ω * s) - (circleAngle ℓ start + ω * t) = ω * (s - t) := by
        ring
      rw [this, abs_mul, abs_of_nonneg hω]
      have hs_t : s - t ≤ 0 := sub_nonpos.mpr hst
      rw [abs_of_nonpos hs_t]
      ring
    calc
      dist (fencePoint ℓ (circleAngle ℓ start + (v / (ℓ / (2 * Real.pi))) * s))
          (fencePoint ℓ (circleAngle ℓ start + (v / (ℓ / (2 * Real.pi))) * t))
        ≤ ρ * |(circleAngle ℓ start + ω * s) - (circleAngle ℓ start + ω * t)| := by
          simpa [ρ, ω] using hdist
      _ = ρ * (ω * (t - s)) := by rw [habs]
      _ = v * (t - s) := by
        have hρ0 : ρ ≠ 0 := hρ.ne'
        simp only [ω]
        field_simp [hρ0]
  · rw [dist_self]
    exact mul_nonneg hv (sub_nonneg.mpr hst)

/-- If the start lies on the circle of circumference `ℓ`, the trajectory `spin ℓ v start` stays on that circle at all times. -/
lemma spin_mem {ℓ v : ℝ} {start : EuclideanSpace ℝ (Fin 2)} (hstart : start ∈ circlePlane ℓ)
    (t : ℝ) : spin ℓ v start t ∈ circlePlane ℓ := by
  unfold spin
  split_ifs with h
  · exact fencePoint_mem_circlePlane (le_of_lt h.1) _
  · exact hstart

/-- For positive `ℓ` and `v` and a start on the circle, `spin ℓ v start` is at `start` at time `0`. -/
lemma spin_zero {ℓ v : ℝ} {start : EuclideanSpace ℝ (Fin 2)} (hℓ : 0 < ℓ) (hv : 0 < v)
    (hstart : start ∈ circlePlane ℓ) : spin ℓ v start 0 = start := by
  have h : 0 < ℓ ∧ 0 < v := ⟨hℓ, hv⟩
  simp only [spin, h, mul_zero, add_zero]
  exact (circleAngle_spec hstart).symm

/-- For `0 < v` and a start on the circle, `spin ℓ v start` is a one-way movement along the circle: it is a nondecreasing angle function composed with `fencePoint ℓ`. The degenerate circle `ℓ = 0` is handled separately. -/
lemma spin_oneWay {ℓ v : ℝ} {start : EuclideanSpace ℝ (Fin 2)} (hstart : start ∈ circlePlane ℓ)
    (hv : 0 < v) : OneWayMovement ℓ (spin ℓ v start) := by
  by_cases hℓ : 0 < ℓ
  · refine ⟨fun t => circleAngle ℓ start + (v / (ℓ / (2 * Real.pi))) * t, ?_, ?_⟩
    · intro a _ b _ hab
      have hω : 0 ≤ v / (ℓ / (2 * Real.pi)) := by positivity
      have := mul_le_mul_of_nonneg_left hab hω
      linarith
    · intro t _
      have h : 0 < ℓ ∧ 0 < v := ⟨hℓ, hv⟩
      simp [spin, h]
  · have hℓ0 : ℓ = 0 := by
      have hle : ℓ ≤ 0 := le_of_not_gt hℓ
      have hge : 0 ≤ ℓ := len_nonneg_of_mem_circlePlane hstart
      linarith
    subst hℓ0
    refine ⟨fun _ => 0, fun _ _ _ _ _ => le_rfl, ?_⟩
    intro t _
    have hnot : ¬ (0 < (0 : ℝ) ∧ 0 < v) := by simp
    simp only [spin, hnot, ↓reduceIte]
    rw [eq_zero_of_mem_circlePlane_zero hstart, fencePoint_zero]

/-- For `0 < v` and a start on the circle, the single robot following `spin ℓ v start` visits every point of the circle within every time window of length `idleBound ℓ 1 (fun _ => v)`, i.e. `ℓ / v` (or `0` when `ℓ = 0`). The proof uses the fractional part of the remaining angle divided by `2π` and the periodicity of `fencePoint`. -/
lemma spin_idle {ℓ v : ℝ} {start : EuclideanSpace ℝ (Fin 2)} (hstart : start ∈ circlePlane ℓ)
    (hv : 0 < v) :
    Idle (fun _ : Fin 1 => spin ℓ v start) (circlePlane ℓ) (idleBound ℓ 1 (fun _ => v)) := by
  by_cases hℓ : 0 < ℓ
  · have hcond : 0 < ℓ ∧ 0 < v := ⟨hℓ, hv⟩
    have hbound : idleBound ℓ 1 (fun _ => v) = ℓ / v := by simp [idleBound, hcond]
    rw [hbound]
    intro y hy s hs
    obtain ⟨α, hα⟩ := angle_exists hy
    set ρ : ℝ := ℓ / (2 * Real.pi)
    set ω : ℝ := v / ρ
    set T : ℝ := ℓ / v
    set θ0 : ℝ := circleAngle ℓ start
    set θs : ℝ := θ0 + ω * s
    set q : ℝ := (α - θs) / (2 * Real.pi)
    set fr : ℝ := Int.fract q
    refine ⟨0, s + fr * T, ?_, ?_⟩
    · have hfr0 : 0 ≤ fr := Int.fract_nonneg q
      have hfr1 : fr < 1 := Int.fract_lt_one q
      have hT : 0 < T := div_pos hℓ hv
      constructor
      · have : 0 ≤ fr * T := mul_nonneg hfr0 hT.le
        linarith
      · have : fr * T ≤ T := by
          have hle : fr * T ≤ 1 * T := mul_le_mul_of_nonneg_right (le_of_lt hfr1) hT.le
          simpa using hle
        linarith
    · have hρ : 0 < ρ := by positivity
      have hωT : ω * T = 2 * Real.pi := by
        have hρ0 : ρ ≠ 0 := hρ.ne'
        simp only [ω, T, ρ]
        field_simp [hρ0]
      have hspin : spin ℓ v start (s + fr * T) =
          fencePoint ℓ (θ0 + ω * (s + fr * T)) := by
        simp [spin, hcond, θ0, ω, ρ]
      change spin ℓ v start (s + fr * T) = y
      rw [hspin]
      have hangle : θ0 + ω * (s + fr * T) = α + (-⌊q⌋) * (2 * Real.pi) := by
        have hq : q = fr + (⌊q⌋ : ℝ) := by
          simp only [fr, Int.fract]
          ring
        have hδ : α - θs = (2 * Real.pi) * q := by
          simp only [q]
          field_simp
        calc
          θ0 + ω * (s + fr * T) = θs + ω * (fr * T) := by
            simp only [θs]
            ring
          _ = θs + fr * (ω * T) := by ring
          _ = θs + fr * (2 * Real.pi) := by rw [hωT]
          _ = θs + (2 * Real.pi) * fr := by ring
          _ = θs + (α - θs) - (2 * Real.pi) * (⌊q⌋ : ℝ) := by
            have hfr : (2 * Real.pi) * fr = (α - θs) - (2 * Real.pi) * (⌊q⌋ : ℝ) := by
              calc
                (2 * Real.pi) * fr = (2 * Real.pi) * (q - (⌊q⌋ : ℝ)) := by
                  have : fr = q - (⌊q⌋ : ℝ) := by simp only [fr, Int.fract]
                  rw [this]
                _ = (2 * Real.pi) * q - (2 * Real.pi) * (⌊q⌋ : ℝ) := by ring
                _ = (α - θs) - (2 * Real.pi) * (⌊q⌋ : ℝ) := by rw [← hδ]
            linarith
          _ = α + (-⌊q⌋) * (2 * Real.pi) := by ring
      rw [hangle]
      have hper : fencePoint ℓ (α + (-⌊q⌋) * (2 * Real.pi)) = fencePoint ℓ α := by
        simpa [Int.cast_neg] using fencePoint_add_period ℓ α (-⌊q⌋)
      rw [hper, ← hα]
  · have hℓ0 : ℓ = 0 := le_antisymm (le_of_not_gt hℓ) (len_nonneg_of_mem_circlePlane hstart)
    subst hℓ0
    have hnot : ¬ (0 < (0 : ℝ) ∧ 0 < v) := by simp
    have hbound : idleBound 0 1 (fun _ => v) = 0 := by simp [idleBound]
    rw [hbound]
    intro y hy s hs
    refine ⟨0, s, ⟨le_rfl, (add_zero s).symm.le⟩, ?_⟩
    · have hy0 : y = 0 := eq_zero_of_mem_circlePlane_zero hy
      have hs0 : start = 0 := eq_zero_of_mem_circlePlane_zero hstart
      simp [spin, hy0, hs0]

/-! ## The strategy -/

/-- The search strategy with one robot of speed `1` and no senders or coins that follows `spin` with the instance's length, the speed `w.speeds 0` and the start `w.start`. Its fence bound is `idleBound`, and it reports the hidden point when it stands on it. -/
def cyclicStrategy : SearchStrategy where
  k := 1
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ w _ _ t := spin w.len (w.speeds 0) w.start t
  T := 0
  fenceBound := idleBound
  reports w _ t :=
    if spin w.len (w.speeds 0) w.start t = w.hidden then some w.hidden else none

/-- A well-formed circle: the domain is the circle of circumference `w.len`, the fence is
that circle, and the robots start on it. -/
lemma circle_domain {P : Compose.Parts} {w : SearchInstance}
    (hdomain : P.domain = Family.Domain.Circle.meaning) (hw : Compose.WellFormed P w) :
    w.domain = circlePlane w.len ∧ w.fence = w.domain ∧ w.start ∈ circlePlane w.len := by
  have hdom : w.domain = circlePlane w.len ∧ w.fence = w.domain ∧ w.start ∈ w.domain := by
    have h := hw.2.2.1
    rw [hdomain] at h
    exact h
  refine ⟨hdom.1, hdom.2.1, ?_⟩
  simpa [hdom.1] using hdom.2.2

/-- Distinct speeds on a well-formed instance are positive. -/
lemma speeds_pos {P : Compose.Parts} {w : SearchInstance}
    (hspeeds : P.speeds = Model.Speeds.Distinct.meaning) (hw : Compose.WellFormed P w) :
    ∀ i, 0 < w.speeds i := by
  have h := hw.2.2.2.2.2.2.1
  rw [hspeeds] at h
  exact h.1

/-- `cyclicStrategy` is admissible for any composition whose robots are `Any`, faults `None`, algorithm admits coin-free strategies, speeds `Distinct`, domain `Circle` and whose goal accepts a common start. The proof checks the start position, speed bound, staying on the domain, communication, fault-free reporting and coin independence. -/
theorem cyclic_admissible (P : Compose.Parts) (hrobots : P.robots = Family.Robots.Any.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning) (hcoins : P.algorithm.AdmitsCoinFree)
    (hspeeds : P.speeds = Model.Speeds.Distinct.meaning)
    (hdomain : P.domain = Family.Domain.Circle.meaning) (hcommon : P.goal.AcceptsCommonStart) :
    Compose.Admissible P cyclicStrategy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrobots]
    exact le_rfl
  · intro w hw
    have hdom := circle_domain hdomain hw
    refine hcommon _ w (by rw [hdom.2.1, hdom.1]; exact hdom.2.2) ?_
    intro _ _
    have hpos := speeds_pos hspeeds hw
    have hstart := (circle_domain hdomain hw).2.2
    by_cases hℓ : 0 < w.len
    · simpa [cyclicStrategy] using spin_zero hℓ (hpos 0) hstart
    · have hnot : ¬ (0 < w.len ∧ 0 < w.speeds 0) := by simp [hℓ]
      simp only [cyclicStrategy, spin, hnot, ↓reduceIte]
  · intro w hw
    have hpos := speeds_pos hspeeds hw
    rw [hspeeds]
    refine ⟨fun i => hpos i.val, fun i => ?_⟩
    fin_cases i
    simpa [cyclicStrategy] using spin_speed (hpos 0).le w.start
  · intro w hw _ _ t _
    have hdom := circle_domain hdomain hw
    rw [hdom.1]
    simpa [cyclicStrategy] using spin_mem (start := w.start) hdom.2.2 t
  · intro w w' _ _
    unfold Compose.CommOk
    rw [hfaults]
    intro hshape r i s hne
    exfalso
    apply hne
    -- `SameShape` is fifteen equalities; the motion reads the length, the start and the speeds.
    rcases hshape with ⟨_, _, _, _, hstart, _, _, _, _, hlen, _, _, _, _, hspeeds_eq⟩
    simp only [cyclicStrategy]
    rw [hlen, hstart, hspeeds_eq]
  · intro w _
    rw [hfaults]
    intro i
    refine ⟨fun t ht => ?_, fun t y hy => ?_⟩
    · change spin w.len (w.speeds 0) w.start t = w.hidden at ht
      simp only [cyclicStrategy, ht, ↓reduceIte]
    · simp only [cyclicStrategy] at hy
      split_ifs at hy with hcond
      exact (Option.some_injective _ hy).symm
  · exact hcoins _ fun _ _ _ _ _ => rfl
  · rw [hspeeds]
    exact (Model.Speeds.Distinct.nominal_iff _).2 trivial

/-- `cyclicStrategy` is admissible for `parts_circle`. -/
theorem cyclic_admissible_circle : Compose.Admissible parts_circle cyclicStrategy :=
  cyclic_admissible parts_circle rfl rfl Model.Algorithm.Deterministic.admitsCoinFree rfl rfl
    Family.Patrolling.Goal.acceptsCommonStart

/-- `cyclicStrategy` is admissible for `parts_circle_two_way`. -/
theorem cyclic_admissible_two_way : Compose.Admissible parts_circle_two_way cyclicStrategy :=
  cyclic_admissible parts_circle_two_way rfl rfl Model.Algorithm.Deterministic.admitsCoinFree rfl
    rfl Family.Patrolling.Goal.acceptsCommonStart

/-- The start of a circle instance is on its fence, so the common-start strategy is admissible
for patrolling (the start chosen on the fence, `Family.Patrolling.Goal.acceptsCommonStart`). -/
def cyclicAlg : model_circle.Algo :=
  ⟨cyclicStrategy, cyclic_admissible_circle⟩

/-- `cyclicStrategy` packaged as an algorithm of `model_circle_two_way`, using `cyclic_admissible_two_way`. -/
def cyclicAlgTwoWay : model_circle_two_way.Algo :=
  ⟨cyclicStrategy, cyclic_admissible_two_way⟩

/-! ## A unit circle, patrolled by one robot of speed 1 -/

/-- A concrete instance: a unit circle (`len = 1`), one robot of speed `1` starting at `fencePoint 1 0`, with that point as the single exit and hidden point. It witnesses that the circle models have a well-formed world. -/
def unitWorld : SearchInstance where
  k := 1
  carrySpeed := 0
  hidden := fencePoint 1 0
  exits := {fencePoint 1 0}
  domain := circlePlane 1
  start := fencePoint 1 0
  fence := circlePlane 1
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := 1
  faulty := ∅
  crashed := 0
  weight := 1
  speeds := fun _ => 1

/-- `unitWorld` is well-formed for `parts_circle`. -/
theorem unitWorld_wellFormed_circle : Compose.WellFormed parts_circle unitWorld := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_rfl
  · show Problems.OneExit unitWorld.exits
    simp [unitWorld, Problems.OneExit]
  · exact ⟨rfl, rfl, fencePoint_mem_circlePlane (by norm_num) 0⟩
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one
  · simp [unitWorld, parts_circle]
  · exact Model.Speeds.Distinct.admitsUnit _ trivial
  · exact (Family.Patrolling.Goal.weightOk_iff _).2 trivial

/-- `unitWorld` is well-formed for `parts_circle_two_way`. -/
theorem unitWorld_wellFormed_two_way : Compose.WellFormed parts_circle_two_way unitWorld := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_rfl
  · show Problems.OneExit unitWorld.exits
    simp [unitWorld, Problems.OneExit]
  · exact ⟨rfl, rfl, fencePoint_mem_circlePlane (by norm_num) 0⟩
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one
  · simp [unitWorld, parts_circle_two_way]
  · exact Model.Speeds.Distinct.admitsUnit _ trivial
  · exact (Family.Patrolling.Goal.weightOk_iff _).2 trivial

/-- On every well-formed `parts_circle` instance, each robot trajectory of `cyclicStrategy` is a one-way movement along the circle, and the team satisfies the idle-time bound `idleBound w.len w.k w.speeds` on the fence. -/
theorem circle_movement_idle (w : SearchInstance) (hw : Compose.WellFormed parts_circle w) :
    (∀ (r : Fin 1 → ℝ) (i : Fin 1),
        OneWayMovement w.len (cyclicStrategy.γ w r i)) ∧
      Idle (cyclicStrategy.γ w cyclicStrategy.coins) w.fence
        (idleBound w.len w.k w.speeds) := by
  have hpos := speeds_pos (P := parts_circle) rfl hw
  have hdom := circle_domain (P := parts_circle) rfl hw
  refine ⟨?_, ?_⟩
  · intro r i
    simpa [cyclicStrategy] using spin_oneWay hdom.2.2 (hpos 0)
  · have hidle := spin_idle hdom.2.2 (hpos 0)
    have hfence : w.fence = circlePlane w.len := by rw [hdom.2.1, hdom.1]
    simpa [cyclicStrategy, hfence, idleBound] using hidle

/-- `cyclicAlg` solves every world of `model_circle`, by `circle_movement_idle`. -/
theorem circle_solves (w : model_circle.World) : model_circle.Solves cyclicAlg w := by
  have h := circle_movement_idle w.1 w.2
  exact h

/-- `cyclicAlgTwoWay` solves every world of `model_circle_two_way`: the trajectory stays on the domain (two-way movement) and meets the idle-time bound. -/
theorem two_way_solves (w : model_circle_two_way.World) :
    model_circle_two_way.Solves cyclicAlgTwoWay w := by
  have hpos := speeds_pos (P := parts_circle_two_way) rfl w.2
  have hdom := circle_domain (P := parts_circle_two_way) rfl w.2
  have htwo : ∀ (r : Fin 1 → ℝ) (i : Fin 1),
      TwoWayMovement w.1.domain (cyclicStrategy.γ w.1 r i) := by
    intro r i t _ht
    have hmem := spin_mem (v := w.1.speeds 0) (start := w.1.start) hdom.2.2 t
    simpa [cyclicStrategy, hdom.1] using hmem
  have hidle := spin_idle hdom.2.2 (hpos 0)
  have hfence : w.1.fence = circlePlane w.1.len := by rw [hdom.2.1, hdom.1]
  have hboth :
      (∀ (r : Fin 1 → ℝ) (i : Fin 1),
          TwoWayMovement w.1.domain (cyclicStrategy.γ w.1 r i)) ∧
        Idle (cyclicStrategy.γ w.1 cyclicStrategy.coins) w.1.fence
          (idleBound w.1.len w.1.k w.1.speeds) :=
    ⟨htwo, by simpa [cyclicStrategy, hfence, idleBound] using hidle⟩
  exact hboth

/-! ## The generated finite claims

Each of these is the same `Claim` with every bound `finite`: some schedule patrols
every circle it is written for. The survey's ratios are not in the statement.  (The row
`obligation_Czyzowicz2011Patrolling_circle_0` carries the cyclic idle time since G-P2, 12 Nov
2026; it is proved in `CircleCyclic.lean`.)
-/

/-- Some strategy patrols every one-way circle (`cyclicAlg`); no bound on the idle time.  The bounds of
the rows [Dumitrescu2014Fence], [Kawamura2020Simple] and [Haeupler2019Optimal] are proved in
`CircleBounds.lean`. -/
theorem circle_finite :
    Claim model_circle (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite) := by
  refine ⟨cyclicAlg, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · exact ⟨⟨unitWorld, unitWorld_wellFormed_circle⟩, rfl⟩
  · intro w _
    exact circle_solves w

/-- Some strategy patrols every two-way circle (`cyclicAlgTwoWay`); no bound on the idle time.  The
bounds of the rows [Czyzowicz2011Patrolling] and [Dumitrescu2014Fence] are proved in
`CircleBounds.lean`. -/
theorem circle_two_way_finite :
    Claim model_circle_two_way (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite) := by
  refine ⟨cyclicAlgTwoWay, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · exact ⟨⟨unitWorld, unitWorld_wellFormed_two_way⟩, rfl⟩
  · intro w _
    exact two_way_solves w

end MobilityMatters.Survey.Patrolling.Circle
