module

public import MobilityMatters.Survey.Patrolling.CircleCyclic
public import MobilityMatters.Survey.Patrolling.Models.Assumptions.CircleTwoWay
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Log.Base
@[expose] public section

/-!
# Patrolling the circle: the bounds of the survey's schedules

The bound of each source is stated over a model as a proposition and proved at the generated model;
since 26 Dec 2026 the generated rows carry these bounds, and the last section proves them.  `L` is the length of the fence, `v_1, v_2, …`
the speeds (`speedOf 0, speedOf 1, …`); `L / max_r r v_r` is the idle time of the cyclic strategy and
`2L / Σ v_i` the one of the partition.

| Row | Source | Proposition | Proof | Status |
|---|---|---|---|---|
| `obligation_Dumitrescu2014Fence_circle_1` | Theorem 1, p. 6 | `Dumitrescu2014FenceTheorem1` | `dumitrescu2014Fence_theorem1` | PROVED, with `c = 83/84` |
| `obligation_Kawamura2020Simple_circle_2` | Theorem 10, p. 12 | `Kawamura2020SimpleTheorem10` | `kawamura2020Simple_theorem10` | PROVED, with `k = 64` |
| `obligation_Haeupler2019Optimal_circle_3` | Theorem 2.4, p. 6 | `Haeupler2019OptimalTheorem24` | `haeupler2019Optimal_theorem24` | PROVED |
| `obligation_Czyzowicz2011Patrolling_circle_two_way_0` | Theorem 5, p. 710, Figure 1, p. 711 | `Czyzowicz2011PatrollingTheorem5` | `czyzowicz2011Patrolling_theorem5` | PROVED (the idle time `35/36`) |
| `obligation_Dumitrescu2014Fence_circle_two_way_1` | Proposition 1, p. 9 | `Dumitrescu2014FenceProposition1` | `dumitrescu2014Fence_proposition1` | PROVED for `k ≥ 5`; for `k = 4` the train bound of the paper does not beat the cyclic strategy (`train_four`), and no other schedule is excluded |

**Whose schedules.**
* Theorems 1 and 10: the schedules are **ours**, not those of the papers.  All robots move at
  constant speeds `1/2^j`, and a finite table (`cells32`, `cells64`) checked by the kernel shows that
  every point is visited strictly between two visits of the fastest robot.  Dumitrescu, Ghosh and
  Tóth use a schedule in which three robots stop at times; Kawamura and Soejima use a
  computer-found family of 122 robots.  The speeds are the harmonic ones, `v_i = v_1/i`, on a circle
  of any length.
* Theorem 5: the schedule read off Figure 1 of the paper, whose analysis the paper omits.
* Proposition 1: the train algorithm `A₃` of the paper, with its idle time (`train_good`, for every
  `k ≥ 2` and `v_1 > v_2 = … = v_k`).
* Theorem 2.4: the construction of the paper (rounding, random offsets, cutting out the bad points).
  The offsets are chosen group by group by averaging instead of all at once.

**A discrepancy.**  [Dumitrescu2014Fence, Proposition 1] is stated for `k ≥ 4`.  Its proof needs
`v_1/v_2 ≥ 2 + √5` and `v_1 ≤ k v_2`, hence `k ≥ 5`; for `k = 4` the train algorithm is never
faster than the cyclic strategy (`train_four`).

**Not formalised** (named in the survey's text of these rows, but not a bound of the model's idle
time for these schedules): Theorem 2 of [Dumitrescu2014Fence] (patrolling during a finite time) and its
Proposition 2 (useless robots); Theorem 4 of [Czyzowicz2011Patrolling] (two robots) and the half of
its Theorem 5 that uses the optimality of the cyclic strategy for one-way movement (Theorem 3); the
consequence of [Haeupler2019Optimal] for the speeds `1/i`.
-/

noncomputable section

namespace MobilityMatters.Survey.Patrolling.CircleBounds

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.Patrolling.Models
open MobilityMatters.Survey.Patrolling.Circle
open MobilityMatters.Survey.Patrolling.CircleLower
open MobilityMatters.Survey.Patrolling.CircleCyclic
open Classical

/-! ## 1. Schedules in laps, and the strategies of the generated models -/

/-- `p i t` is the number of laps robot `i` has made at time `t` (the lifted position on the
circle of circumference `L`, in units of `L`).  The schedule is **good** for the idle time `T`: it
goes one way if `mono`, robot `i` moves at speed at most `spd i`, and every point is visited in
every closed window of length `T`. -/
def Good (mono : Prop) (k : ℕ) (L : ℝ) (spd : ℕ → ℝ) (T : ℝ) (p : Fin k → ℝ → ℝ) : Prop :=
  (mono → ∀ i, MonotoneOn (p i) (Set.Ici 0)) ∧
  (∀ (i : Fin k) (s t : ℝ), 0 ≤ s → s ≤ t → L * |p i t - p i s| ≤ spd i * (t - s)) ∧
  ∀ y s : ℝ, 0 ≤ s → ∃ (i : Fin k) (t : ℝ), s ≤ t ∧ t ≤ s + T ∧ ∃ z : ℤ, p i t = y + z

/-- Rescaling of time and of the circumference. -/
lemma Good.scale {mono : Prop} {k : ℕ} {u spd : ℕ → ℝ} {T L σ : ℝ} {p : Fin k → ℝ → ℝ}
    (h : Good mono k 1 u T p) (hL : 0 < L) (hσ : 0 < σ) (hspd : ∀ i < k, L * σ * u i ≤ spd i) :
    Good mono k L spd (T / σ) (fun i t => p i (σ * t)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hm i a ha b hb hab => ?_, fun i s t hs hst => ?_, fun y s hs => ?_⟩
  · exact h1 hm i (mul_nonneg hσ.le ha) (mul_nonneg hσ.le hb) (mul_le_mul_of_nonneg_left hab hσ.le)
  · have h := h2 i (σ * s) (σ * t) (mul_nonneg hσ.le hs) (mul_le_mul_of_nonneg_left hst hσ.le)
    have h' := mul_le_mul_of_nonneg_right (hspd i i.2) (sub_nonneg.mpr hst)
    calc L * |p i (σ * t) - p i (σ * s)| ≤ L * (u i * (σ * t - σ * s)) := by
          apply mul_le_mul_of_nonneg_left _ hL.le; linarith
      _ = L * σ * u i * (t - s) := by ring
      _ ≤ _ := h'
  · obtain ⟨i, t, h1, h2, z, hz⟩ := h3 y (σ * s) (mul_nonneg hσ.le hs)
    refine ⟨i, t / σ, ?_, ?_, z, ?_⟩
    · rw [le_div_iff₀ hσ]; linarith
    · rw [div_le_iff₀ hσ, add_mul, div_mul_cancel₀ _ hσ.ne']; linarith
    · simp only
      rw [mul_div_cancel₀ _ hσ.ne']; exact hz

/-- Robot `i` follows a good schedule for the idle time `F L v` if there is one (on a circle of
positive length), and the cyclic strategy otherwise. -/
def lapPos (mono : Prop) (k : ℕ) (F : ℝ → (ℕ → ℝ) → ℝ) (w : SearchInstance) (i : Fin k) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if h : 0 < w.len ∧ ∃ p, Good mono k w.len w.speeds (F w.len w.speeds) p then
    fencePoint w.len (2 * Real.pi * h.2.choose i t)
  else cycPos k w i t

/-- The idle time the strategy claims. -/
def lapBound (mono : Prop) (k : ℕ) (F : ℝ → (ℕ → ℝ) → ℝ) (L : ℝ) (k' : ℕ) (spd : ℕ → ℝ) : ℝ :=
  if 0 < L ∧ ∃ p, Good mono k L spd (F L spd) p then F L spd else cycBound k L k' spd

/-- The strategy of `k` robots that follows `lapPos`. -/
def lapStrategy (mono : Prop) (k : ℕ) (F : ℝ → (ℕ → ℝ) → ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ w _ i t := lapPos mono k F w i t
  T := 0
  fenceBound := lapBound mono k F
  reports w i t := if lapPos mono k F w i t = w.hidden then some w.hidden else none

variable {mono : Prop} {k : ℕ} {F : ℝ → (ℕ → ℝ) → ℝ}

/-- The robots stay on the circle. -/
lemma lapPos_mem {w : SearchInstance} (hs : w.start ∈ circlePlane w.len) (i : Fin k) (t : ℝ) :
    lapPos mono k F w i t ∈ circlePlane w.len := by
  unfold lapPos
  split_ifs with h
  · exact fencePoint_mem_circlePlane h.1.le _
  · exact cycPos_mem hs i t

/-- The robots respect their speeds. -/
lemma lapPos_speed (hk : 0 < k) {w : SearchInstance} (hpos : ∀ i, 0 < w.speeds i) (i : Fin k) :
    SpeedBounded (w.speeds i) (lapPos mono k F w i) := by
  intro s t hs hst
  by_cases h : 0 < w.len ∧ ∃ p, Good mono k w.len w.speeds (F w.len w.speeds) p
  · simp only [lapPos, h, dite_true, and_self]
    have hsp := h.2.choose_spec.2.1 i s t hs hst
    refine (dist_fencePoint_le h.1.le _ _).trans ?_
    have hpi := Real.pi_pos
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_sub_comm]
    refine le_trans (le_of_eq ?_) hsp
    field_simp
  · simp only [lapPos, h, dite_false]
    exact cycPos_speed hk hpos i s t hs hst

/-- The motion reads the length, the start and the speeds only. -/
lemma lapPos_congr {w w' : SearchInstance} (h1 : w.len = w'.len) (h2 : w.start = w'.start)
    (h3 : w.speeds = w'.speeds) : lapPos mono k F w = lapPos mono k F w' := by
  cases w
  cases w'
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- `lapStrategy` is admissible in both circle variants. -/
theorem lap_admissible {P : Compose.Parts} (hP : P = parts_circle ∨ P = parts_circle_two_way)
    (hk : 1 ≤ k) : Compose.Admissible P (lapStrategy mono k F) := by
  have hdomain : P.domain = Family.Domain.Circle.meaning := by rcases hP with rfl | rfl <;> rfl
  have hspeeds : P.speeds = Model.Speeds.Distinct.meaning := by rcases hP with rfl | rfl <;> rfl
  have hgoal : P.goal = Family.Patrolling.Goal.meaning := by rcases hP with rfl | rfl <;> rfl
  have hrobots : P.robots = Family.Robots.Any.meaning := by rcases hP with rfl | rfl <;> rfl
  have hfaults : P.faults = Model.Faults.None.meaning := by rcases hP with rfl | rfl <;> rfl
  have hcoins : P.algorithm.AdmitsCoinFree := by
    rcases hP with rfl | rfl <;> exact Model.Algorithm.Deterministic.admitsCoinFree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrobots]; exact hk
  · intro w hw
    rw [hgoal]
    intro _ i
    have hdom := circle_domain hdomain hw
    rw [hdom.2.1, hdom.1]
    exact lapPos_mem hdom.2.2 i 0
  · intro w hw
    have hpos := speeds_pos hspeeds hw
    rw [hspeeds]
    exact ⟨fun i => hpos i.val, fun i => lapPos_speed hk hpos i⟩
  · intro w hw _ i t _
    have hdom := circle_domain hdomain hw
    rw [hdom.1]
    exact lapPos_mem hdom.2.2 i t
  · intro w w' _ _
    unfold Compose.CommOk
    rw [hfaults]
    intro hshape r i s hne
    exfalso
    apply hne
    rcases hshape with ⟨_, _, _, _, hstart, _, _, _, _, hlen, _, _, _, _, hspeeds_eq⟩
    exact congrFun (congrFun (lapPos_congr hlen hstart hspeeds_eq) i) s
  · intro w _
    rw [hfaults]
    intro i
    refine ⟨fun t ht => ?_, fun t y hy => ?_⟩
    · change lapPos mono k F w i t = w.hidden at ht
      simp only [lapStrategy, ht, ↓reduceIte]
    · simp only [lapStrategy] at hy
      split_ifs at hy with hcond
      exact (Option.some_injective _ hy).symm
  · exact hcoins _ fun _ _ _ _ _ => rfl
  · rw [hspeeds]
    exact (Model.Speeds.Distinct.nominal_iff _).2 trivial

/-- **The strategy patrols every circle** within the idle time it claims, one way if `mono`. -/
theorem lap_motion (hk : 1 ≤ k) (w : SearchInstance) (hw : Compose.WellFormed parts_circle w) :
    (mono → ∀ i, OneWayMovement w.len (lapPos mono k F w i)) ∧
      Idle (lapPos mono k F w) w.fence (lapBound mono k F w.len w.k w.speeds) := by
  have hdom := circle_domain (P := parts_circle) rfl hw
  have hfence : w.fence = circlePlane w.len := by rw [hdom.2.1, hdom.1]
  by_cases h : 0 < w.len ∧ ∃ p, Good mono k w.len w.speeds (F w.len w.speeds) p
  · have hp : lapPos mono k F w =
        fun i t => fencePoint w.len (2 * Real.pi * h.2.choose i t) := by
      funext i t; simp only [lapPos, h, dite_true, and_self]
    have hb : lapBound mono k F w.len w.k w.speeds = F w.len w.speeds := ite_eq_left h
    obtain ⟨g1, -, g3⟩ := h.2.choose_spec
    rw [hp, hb, hfence]
    refine ⟨fun hm i => ⟨fun t => 2 * Real.pi * h.2.choose i t, ?_, fun _ _ => rfl⟩, ?_⟩
    · intro a ha b hb hab
      exact mul_le_mul_of_nonneg_left (g1 hm i ha hb hab) (by positivity)
    · intro y hy s hs
      obtain ⟨α, hα⟩ := angle_exists hy
      obtain ⟨i, t, h1, h2, z, hz⟩ := g3 (α / (2 * Real.pi)) s hs
      refine ⟨i, t, ⟨h1, h2⟩, ?_⟩
      simp only
      rw [hz, hα, ← fencePoint_add_period w.len α z]
      congr 1
      field_simp
  · have hp : lapPos mono k F w = cycPos k w := by
      funext i t; simp only [lapPos, h, dite_false]
    have hb : lapBound mono k F w.len w.k w.speeds = cycBound k w.len w.k w.speeds := ite_eq_right h
    have hc : (∀ (r : Fin k → ℝ) (i : Fin k), OneWayMovement w.len (cycPos k w i)) ∧
        Idle (fun i : Fin k => cycPos k w i) w.fence (cycBound k w.len w.k w.speeds) :=
      cyclicK_solves hk ⟨w, hw⟩
    rw [hp, hb]
    exact ⟨fun _ i => hc.1 (fun _ => 0) i, hc.2⟩

/-- A circle of circumference `L` with `k` robots of the speeds `spd`. -/
def worldOf (k : ℕ) (L : ℝ) (spd : ℕ → ℝ) : SearchInstance where
  k := k
  carrySpeed := 0
  hidden := fencePoint L 0
  exits := {fencePoint L 0}
  domain := circlePlane L
  start := fencePoint L 0
  fence := circlePlane L
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := L
  faulty := ∅
  crashed := 0
  weight := 1
  speeds := spd

/-- `worldOf` is a well-formed instance of both circle variants. -/
theorem worldOf_wellFormed {P : Compose.Parts} (hP : P = parts_circle ∨ P = parts_circle_two_way)
    (hk : 1 ≤ k) {L : ℝ} (hL : 0 ≤ L) {spd : ℕ → ℝ} (hspd : ∀ i, 0 < spd i) :
    Compose.WellFormed P (worldOf k L spd) := by
  rcases hP with rfl | rfl <;>
  · refine ⟨hk, ?_, ⟨rfl, rfl, fencePoint_mem_circlePlane hL 0⟩, hk, hk, ?_, ⟨hspd, trivial⟩,
      (Family.Patrolling.Goal.weightOk_iff _).2 trivial⟩
    · show Problems.OneExit (worldOf k L spd).exits
      simp [worldOf, Problems.OneExit]
    · simp [worldOf]

/-- The claimed idle time is within `f` whenever a good schedule is. -/
lemma lapBound_le {w : SearchInstance} (hw : Compose.WellFormed parts_circle w) {f : ℝ}
    (h1 : 0 < w.len → (∃ p, Good mono k w.len w.speeds (F w.len w.speeds) p) ∧
      F w.len w.speeds ≤ f)
    (h0 : w.len = 0 → 0 ≤ f) : lapBound mono k F w.len w.k w.speeds ≤ f := by
  have hdom := circle_domain (P := parts_circle) rfl hw
  rcases (len_nonneg_of_mem_circlePlane hdom.2.2).lt_or_eq with hL | hL
  · rw [lapBound, ite_eq_left ⟨hL, (h1 hL).1⟩]; exact (h1 hL).2
  · have hnot : ¬ (0 < w.len) := by rw [← hL]; exact lt_irrefl 0
    rw [lapBound, ite_eq_right (fun h => hnot h.1), cycBound, ite_eq_right hnot]
    exact h0 hL.symm

/-- **From schedules to rows, one-way circle.** -/
theorem claim_circle (hk : 1 ≤ k) (F : ℝ → (ℕ → ℝ) → ℝ) {D : model_circle.World → Prop}
    {f : model_circle.World → ℝ}
    (h1 : ∀ w : model_circle.World, w.1.k = k → (∀ i, 0 < w.1.speeds i) → D w → 0 < w.1.len →
      (∃ p, Good True k w.1.len w.1.speeds (F w.1.len w.1.speeds) p) ∧
        F w.1.len w.1.speeds ≤ f w)
    (h0 : ∀ w : model_circle.World, w.1.k = k → D w → w.1.len = 0 → 0 ≤ f w)
    (hne : ∃ w : model_circle.World, w.1.k = k ∧ D w) :
    RClaimAt model_circle (Bound.exact k) (Bound.finite) (Bound.finite) D f := by
  refine ⟨⟨lapStrategy True k F, lap_admissible (Or.inl rfl) hk⟩, fun _ => rfl, trivial, trivial,
    hne, fun w hadm hD => ?_⟩
  have hwk : w.1.k = k := hadm
  have hm := lap_motion (mono := True) (F := F) hk w.1 w.2
  refine ⟨?_, ?_⟩
  · have hboth : (∀ (_ : Fin k → ℝ) (i : Fin k), OneWayMovement w.1.len (lapPos True k F w.1 i)) ∧
        Idle (lapPos True k F w.1) w.1.fence (lapBound True k F w.1.len w.1.k w.1.speeds) :=
      ⟨fun _ i => hm.1 trivial i, hm.2⟩
    exact hboth
  · have hcost : model_circle.cost ⟨lapStrategy True k F, lap_admissible (Or.inl rfl) hk⟩ w =
        lapBound True k F w.1.len w.1.k w.1.speeds := SearchDistribution.expect_const _ _
    rw [hcost]
    exact lapBound_le w.2 (h1 w hwk (speeds_pos (P := parts_circle) rfl w.2) hD) (h0 w hwk hD)

/-- **From schedules to rows, two-way circle.** -/
theorem claim_two_way (hk : 1 ≤ k) (F : ℝ → (ℕ → ℝ) → ℝ) {D : model_circle_two_way.World → Prop}
    {f : model_circle_two_way.World → ℝ}
    (h1 : ∀ w : model_circle_two_way.World, w.1.k = k → (∀ i, 0 < w.1.speeds i) → D w →
      0 < w.1.len → (∃ p, Good False k w.1.len w.1.speeds (F w.1.len w.1.speeds) p) ∧
        F w.1.len w.1.speeds ≤ f w)
    (h0 : ∀ w : model_circle_two_way.World, w.1.k = k → D w → w.1.len = 0 → 0 ≤ f w)
    (hne : ∃ w : model_circle_two_way.World, w.1.k = k ∧ D w) :
    RClaimAt model_circle_two_way (Bound.exact k) (Bound.finite) (Bound.finite) D f := by
  refine ⟨⟨lapStrategy False k F, lap_admissible (Or.inr rfl) hk⟩, fun _ => rfl, trivial, trivial,
    hne, fun w hadm hD => ?_⟩
  have hwk : w.1.k = k := hadm
  have hw : Compose.WellFormed parts_circle w.1 := w.2
  have hm := lap_motion (mono := False) (F := F) hk w.1 hw
  have hdom := circle_domain (P := parts_circle) rfl hw
  refine ⟨?_, ?_⟩
  · have hboth : (∀ (_ : Fin k → ℝ) (i : Fin k),
          TwoWayMovement w.1.domain (lapPos False k F w.1 i)) ∧
        Idle (lapPos False k F w.1) w.1.fence (lapBound False k F w.1.len w.1.k w.1.speeds) :=
      ⟨fun _ i t _ => by rw [hdom.1]; exact lapPos_mem hdom.2.2 i t, hm.2⟩
    exact hboth
  · have hcost : model_circle_two_way.cost
        ⟨lapStrategy False k F, lap_admissible (Or.inr rfl) hk⟩ w =
        lapBound False k F w.1.len w.1.k w.1.speeds := SearchDistribution.expect_const _ _
    rw [hcost]
    exact lapBound_le hw (h1 w hwk (speeds_pos (P := parts_circle) rfl hw) hD) (h0 w hwk hD)

/-! ## 2. Constant speeds `1/m` and a finite certificate

Robot `i` moves at the constant speed `1/m_i`, robot `0` at speed `1`; robot `i` is at the point `0`
at time `r_i/420`.  A group of `q` robots with `m = d q` and offsets `r, r + 420 d, …` visits every
point once every `d` time units, `d ∣ 4`.  For the visit of robot `0` at time `Y` at the point
`Y mod 1`, some robot must visit the same point at a time of `[Y + E/420, Y + 1 - E/420]`; this has
the period `4` in `Y`, and a `Cell` proves it for the `Y` of an interval. -/

/-- `(B, d, q, b, N)`: up to `Y = B/420` the group of the `q` robots `b, …, b + q - 1`, with
`m = d q`, makes the visit; `N` counts its periods. -/
abbrev Cell := ℤ × ℕ × ℕ × ℕ × ℤ

/-- The check of a cell that starts at `Y = A/420`. -/
def cellOk (k : ℕ) (ms : List ℕ) (rs : List ℤ) (E A : ℤ) (c : Cell) : Bool :=
  decide (0 < c.2.2.1 ∧ 0 < c.2.1 ∧ 4 % c.2.1 = 0 ∧ c.2.2.2.1 + c.2.2.1 ≤ k ∧
    (∀ l < c.2.2.1, ms.getD (c.2.2.2.1 + l) 1 = c.2.1 * c.2.2.1 ∧
      rs.getD (c.2.2.2.1 + l) 0 = rs.getD c.2.2.2.1 0 + 420 * (c.2.1 : ℤ) * (l : ℤ)) ∧
    E ≤ ((c.2.1 : ℤ) * (c.2.2.1 : ℤ) - 1) * A + rs.getD c.2.2.2.1 0 +
      420 * (c.2.1 : ℤ) * c.2.2.2.2 ∧
    ((c.2.1 : ℤ) * (c.2.2.1 : ℤ) - 1) * c.1 + rs.getD c.2.2.2.1 0 +
      420 * (c.2.1 : ℤ) * c.2.2.2.2 ≤ 420 - E)

/-- The cells follow each other from `A/420` to `4`. -/
def chain (k : ℕ) (ms : List ℕ) (rs : List ℤ) (E : ℤ) : ℤ → List Cell → Bool
  | A, [] => decide (A = 1680)
  | A, c :: l => cellOk k ms rs E A c && chain k ms rs E c.1 l

/-- Every `Y` is in a checked cell. -/
lemma chain_cover {ms : List ℕ} {rs : List ℤ} {E : ℤ} : ∀ (l : List Cell) (A : ℤ),
    chain k ms rs E A l = true → ∀ y : ℝ, (A : ℝ) ≤ y → y < 1680 →
      ∃ (A' : ℤ) (c : Cell), cellOk k ms rs E A' c = true ∧ (A' : ℝ) ≤ y ∧ y ≤ (c.1 : ℝ)
  | [], A, h, y, hA, hy => by
      have hA' : A = 1680 := of_decide_eq_true h
      rw [hA'] at hA
      push_cast at hA
      linarith
  | c :: l, A, h, y, hA, hy => by
      rw [chain, Bool.and_eq_true] at h
      rcases le_or_gt y (c.1 : ℝ) with hc | hc
      · exact ⟨A, c, h.1, hA, hc⟩
      · exact chain_cover l c.1 h.2 y hc.le hy

/-- **A checked table gives a schedule** of the speeds `1, 1/2, …, 1/k` with idle time
`1 - E/420` on the circle of circumference `1`; every robot moves one way at constant speed. -/
theorem const_good (mono : Prop) {ms : List ℕ} {rs : List ℤ} {E : ℤ} {l : List Cell} (hk : 0 < k)
    (hm0 : ms.getD 0 1 = 1) (hr0 : rs.getD 0 0 = 0)
    (hms : ∀ i < k, i + 1 ≤ ms.getD i 1) (hc : chain k ms rs E 0 l = true) :
    Good mono k 1 (fun i => 1 / ((i : ℝ) + 1)) (1 - (E : ℝ) / 420)
      (fun i t => (t - ((rs.getD i 0 : ℤ) : ℝ) / 420) / ((ms.getD i 1 : ℕ) : ℝ)) := by
  have hmR : ∀ i < k, (i : ℝ) + 1 ≤ ((ms.getD i 1 : ℕ) : ℝ) := fun i hi => by
    exact_mod_cast hms i hi
  have hmpos : ∀ i < k, (0 : ℝ) < ((ms.getD i 1 : ℕ) : ℝ) := fun i hi => by
    have := hmR i hi; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
  refine ⟨fun _ i a _ b _ hab => ?_, fun i s t _ hst => ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) (hmpos i i.2).le
  · have h1 := hmpos i i.2
    have h2 := hmR i i.2
    have h3 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [one_mul, ← sub_div, sub_sub_sub_cancel_right, abs_of_nonneg
      (div_nonneg (sub_nonneg.mpr hst) h1.le), div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le h3 h2) (sub_nonneg.mpr hst)
  · have key : ∀ Y : ℝ, ∃ (i : Fin k) (t : ℝ), Y + (E : ℝ) / 420 ≤ t ∧ t ≤ Y + 1 - (E : ℝ) / 420 ∧
        ∃ z : ℤ, (t - ((rs.getD i 0 : ℤ) : ℝ) / 420) / ((ms.getD i 1 : ℕ) : ℝ) = Y + z := by
      intro Y
      obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌊Y / 4⌋ := ⟨_, rfl⟩
      obtain ⟨Y0, hY⟩ : ∃ Y0 : ℝ, Y = Y0 + 4 * j := ⟨Y - 4 * j, by ring⟩
      have hj1 : (j : ℝ) ≤ Y / 4 := by rw [hj]; exact Int.floor_le _
      have hj2 : Y / 4 < j + 1 := by rw [hj]; exact Int.lt_floor_add_one _
      obtain ⟨A, ⟨B, d, q, b, N⟩, hcell, hA, hB⟩ := chain_cover l 0 hc (420 * Y0)
        (by push_cast; linarith) (by linarith)
      have h := of_decide_eq_true hcell
      simp only at h hB
      obtain ⟨hq, hd, h4, hbk, htab, hlo, hhi⟩ := h
      obtain ⟨e, he⟩ : d ∣ 4 := Nat.dvd_of_mod_eq_zero h4
      have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (e * j + N) % (q : ℤ) :=
        ⟨((e * j + N) % (q : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')⟩
      have hnq : n < q := by
        have := Int.emod_lt_of_pos (e * j + N) hqZ
        rw [← hn] at this; exact_mod_cast this
      have hdiv : (n : ℤ) + (q : ℤ) * ((e * j + N) / (q : ℤ)) = e * j + N := by
        rw [hn]; exact Int.emod_add_mul_ediv _ _
      obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (e * j + N) / (q : ℤ) := ⟨_, rfl⟩
      rw [← hz] at hdiv
      have hdivR : (n : ℝ) + q * z = e * j + N := by exact_mod_cast hdiv
      have h4R : (4 : ℝ) = d * e := by exact_mod_cast he
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      have hdq : (0 : ℝ) ≤ (d : ℝ) * q - 1 := by
        have : (1 : ℝ) ≤ d * q := by exact_mod_cast Nat.mul_pos hd hq
        linarith
      obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ((rs.getD b 0 : ℤ) : ℝ) := ⟨_, rfl⟩
      have hloR : (E : ℝ) ≤ ((d : ℝ) * q - 1) * A + R + 420 * d * N := by
        rw [hR]; exact_mod_cast hlo
      have hhiR : ((d : ℝ) * q - 1) * B + R + 420 * d * N ≤ 420 - E := by
        rw [hR]; exact_mod_cast hhi
      have m1 := mul_le_mul_of_nonneg_left hA hdq
      have m2 := mul_le_mul_of_nonneg_left hB hdq
      refine ⟨⟨b + n, by omega⟩, d * q * Y0 + 4 * j + R / 420 + d * N, ?_, ?_, z - 4 * j, ?_⟩
      · rw [hY]; linarith
      · rw [hY]; linarith
      · obtain ⟨t1, t2⟩ := htab n hnq
        simp only
        rw [t1, t2]
        push_cast
        rw [← hR, div_eq_iff (by positivity)]
        linear_combination (j : ℝ) * h4R - (d : ℝ) * hdivR - ((d : ℝ) * q) * hY
    intro y s hs
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌈s - y⌉ := ⟨_, rfl⟩
    have hn1 : s - y ≤ n := by rw [hn]; exact Int.le_ceil _
    have hn2 : (n : ℝ) < s - y + 1 := by rw [hn]; exact Int.ceil_lt_add_one _
    rcases le_or_gt (y + n) (s + (1 - (E : ℝ) / 420)) with h | h
    · refine ⟨⟨0, hk⟩, y + n, by linarith, h, n, ?_⟩
      simp only
      rw [hm0, hr0]; simp
    · obtain ⟨i, t, h1, h2, z, hz⟩ := key (y + n - 1)
      refine ⟨i, t, by linarith, by linarith, n - 1 + z, ?_⟩
      simp only at hz ⊢
      rw [hz]; push_cast; ring

/-- The slownesses `m_i` of the 32 robots. -/
def slow32 : List ℕ :=
  [1, 2, 4, 4, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  32, 32, 32, 32, 32, 32, 32]

/-- The offsets `r_i` of the 32 robots, in units of `1/420`. -/
def offset32 : List ℤ :=
  [0, 0, 332, 1248, 932, 2612, 1493, 3173, 638, 2318, 3998, 5678, 234, 1914, 3594, 5274, 643,
  2323, 4003, 5683, 7363, 9043, 10723, 12403, 258, 1938, 3618, 5298, 6978, 8658, 10338, 12018]

/-- The cells of the 32 robots. -/
def cells32 : List Cell :=
  [(27, 4, 1, 2, 0), (415, 2, 1, 1, 0), (433, 4, 4, 8, -4), (460, 4, 4, 12, -4),
  (587, 4, 1, 2, -1), (588, 4, 8, 16, -11), (646, 4, 2, 4, -3), (657, 4, 4, 8, -6),
  (684, 4, 4, 12, -6), (697, 4, 8, 16, -13), (709, 4, 8, 24, -13), (842, 4, 1, 3, -2),
  (886, 4, 2, 4, -4), (1255, 2, 1, 1, -1), (1286, 4, 2, 6, -6), (1402, 4, 1, 3, -3),
  (1414, 4, 8, 24, -26), (1441, 4, 4, 8, -13), (1468, 4, 4, 12, -13), (1526, 4, 2, 6, -7),
  (1553, 4, 4, 8, -14), (1606, 4, 2, 4, -7), (1680, 4, 1, 2, -3)]

/-- **32 robots of speeds `1, 1/2, …, 1/32`** patrol the circle of circumference `1` one way with idle
time `1 - 5/420` (for [Dumitrescu2014Fence, Theorem 1]; the schedule is ours). -/
theorem harmonic32_good : Good True 32 1 (fun i => 1 / ((i : ℝ) + 1)) (1 - ((5 : ℤ) : ℝ) / 420)
    (fun i t => (t - ((offset32.getD i 0 : ℤ) : ℝ) / 420) / ((slow32.getD i 1 : ℕ) : ℝ)) :=
  const_good True (by norm_num) rfl rfl (by decide +kernel)
    (l := cells32) (by decide +kernel)

/-- The slownesses `m_i` of the 64 robots. -/
def slow64 : List ℕ :=
  [1, 2, 4, 4, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64]

/-- The offsets `r_i` of the 64 robots, in units of `1/420`. -/
def offset64 : List ℤ :=
  [0, 0, 615, 1254, 282, 1962, 1084, 2764, 37, 1717, 3397, 5077, 803, 2483, 4163, 5843, 1432,
  3112, 4792, 6472, 8152, 9832, 11512, 13192, 312, 1992, 3672, 5352, 7032, 8712, 10392, 12072,
  882, 2562, 4242, 5922, 7602, 9282, 10962, 12642, 14322, 16002, 17682, 19362, 21042, 22722,
  24402, 26082, 1200, 2880, 4560, 6240, 7920, 9600, 11280, 12960, 14640, 16320, 18000, 19680,
  21360, 23040, 24720, 26400]

/-- The cells of the 64 robots. -/
def cells64 : List Cell :=
  [(24, 4, 4, 8, 0), (400, 2, 1, 1, 0), (488, 4, 1, 2, -1), (496, 4, 2, 4, -2),
  (499, 4, 16, 32, -19), (508, 4, 8, 16, -10), (533, 4, 4, 12, -5), (544, 4, 8, 24, -10),
  (547, 4, 16, 48, -21), (552, 4, 16, 32, -21), (562, 4, 8, 16, -11), (584, 4, 4, 8, -5),
  (622, 4, 2, 6, -3), (645, 4, 4, 12, -6), (653, 4, 8, 24, -12), (659, 4, 16, 32, -25),
  (671, 4, 8, 16, -13), (696, 4, 4, 8, -6), (736, 4, 2, 4, -3), (835, 4, 1, 3, -2),
  (862, 4, 2, 6, -4), (1240, 2, 1, 1, -1), (1256, 4, 4, 8, -11), (1267, 4, 8, 16, -24),
  (1272, 4, 16, 32, -48), (1395, 4, 1, 3, -3), (1400, 4, 16, 48, -53), (1411, 4, 8, 24, -26),
  (1456, 4, 2, 4, -6), (1480, 4, 4, 8, -13), (1485, 4, 16, 32, -56), (1608, 4, 1, 2, -3),
  (1613, 4, 16, 48, -61), (1619, 4, 16, 32, -61), (1628, 4, 8, 24, -30), (1653, 4, 4, 12, -15),
  (1680, 4, 2, 4, -7)]

/-- **64 robots of speeds `1, 1/2, …, 1/64`** patrol the circle of circumference `1` one way with idle
time `1 - 20/420` (for [Kawamura2020Simple, Theorem 10]; the schedule is ours). -/
theorem harmonic64_good : Good True 64 1 (fun i => 1 / ((i : ℝ) + 1)) (1 - ((20 : ℤ) : ℝ) / 420)
    (fun i t => (t - ((offset64.getD i 0 : ℤ) : ℝ) / 420) / ((slow64.getD i 1 : ℕ) : ℝ)) :=
  const_good True (by norm_num) rfl rfl (by decide +kernel)
    (l := cells64) (by decide +kernel)


/-! ## 3. Periodic lifts -/

/-- The motion that repeats `g` on `[0, T]` and advances by `c` in every period. -/
def lift (g : ℝ → ℝ) (T c t : ℝ) : ℝ := g (T * Int.fract (t / T)) + c * ⌊t / T⌋

/-- The value of the lift in its `n`-th period. -/
lemma lift_eq {g : ℝ → ℝ} {T c σ : ℝ} (hT : 0 < T) (hc : g T = g 0 + c) (h0 : 0 ≤ σ) (h1 : σ ≤ T)
    (n : ℤ) : lift g T c (σ + n * T) = g σ + c * n := by
  have main : ∀ (σ : ℝ) (n : ℤ), 0 ≤ σ → σ < T → lift g T c (σ + n * T) = g σ + c * n := by
    intro σ n h0 h1
    have e : (σ + n * T) / T = σ / T + n := by field_simp
    have h2 : 0 ≤ σ / T := div_nonneg h0 hT.le
    have h3 : σ / T < 1 := by rwa [div_lt_one hT]
    have h4 : ⌊σ / T⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h2, h3⟩
    rw [lift, e, Int.fract_add_intCast, Int.floor_add_intCast, Int.fract_eq_self.2 ⟨h2, h3⟩, h4,
      mul_div_cancel₀ _ hT.ne', zero_add]
  rcases h1.lt_or_eq with h | h
  · exact main σ n h0 h
  · have h2 := main 0 (n + 1) le_rfl hT
    rw [h, hc]
    rw [show T + n * T = 0 + ((n + 1 : ℤ) : ℝ) * T by push_cast; ring, h2]
    push_cast; ring

/-- The lift keeps a speed bound. -/
lemma lift_lip {g : ℝ → ℝ} {T c A : ℝ} (hT : 0 < T) (hc : g T = g 0 + c)
    (hg : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → |g t - g s| ≤ A * (t - s)) (s t : ℝ) (hst : s ≤ t) :
    |lift g T c t - lift g T c s| ≤ A * (t - s) := by
  have dec : ∀ x : ℝ, ∃ (σ : ℝ), 0 ≤ σ ∧ σ < T ∧ x = σ + (⌊x / T⌋ : ℤ) * T := by
    intro x
    refine ⟨x - (⌊x / T⌋ : ℤ) * T, ?_, ?_, by ring⟩
    · have := (le_div_iff₀ hT).1 (Int.floor_le (x / T)); linarith
    · have := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (x / T)); linarith
  have hnm : ⌊s / T⌋ ≤ ⌊t / T⌋ := Int.floor_mono (div_le_div_of_nonneg_right hst hT.le)
  obtain ⟨σ, a1, a2, a3⟩ := dec s
  obtain ⟨σ', b1, b2, b3⟩ := dec t
  generalize ⌊s / T⌋ = n at *
  generalize ⌊t / T⌋ = m at *
  subst a3 b3
  rw [lift_eq hT hc a1 a2.le, lift_eq hT hc b1 b2.le]
  rcases hnm.eq_or_lt with h | h
  · subst h
    have := hg σ σ' a1 (by linarith) b2.le
    rw [show g σ' + c * n - (g σ + c * n) = g σ' - g σ by ring]
    linarith
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have e1 := abs_le.1 (hg 0 σ' le_rfl b1 b2.le)
    have e2 := abs_le.1 (hg σ T a1 a2.le le_rfl)
    have e3 := abs_le.1 (hg 0 T le_rfl hT.le le_rfl)
    rw [hc] at e2 e3
    have hz : (0 : ℝ) ≤ m - n - 1 := by linarith
    have f1 := mul_le_mul_of_nonneg_right e3.1 hz
    have f2 := mul_le_mul_of_nonneg_right e3.2 hz
    rw [abs_le]
    constructor <;> nlinarith

/-! ## 4. Three robots on the two-way circle ([Czyzowicz2011Patrolling, Theorem 5]) -/

/-- One time unit of the robot of speed `1`: up `1/3`, down `1/3`, up `1/3`. -/
def zig1 (t : ℝ) : ℝ := max (min t (2 / 3 - t)) (t - 2 / 3)

/-- One time unit of the robot of speed `1/2`: up `1/12`, down `1/12`, up `1/3`. -/
def zig2 (t : ℝ) : ℝ := max (min (t / 2) (1 / 6 - t / 2)) (t / 2 - 1 / 6)

/-- The schedule of [Czyzowicz2011Patrolling, Figure 1]: `a₁` starts a zigzag lap at
`t₁ = 73/36`, `a₂` at `t₂ = 13/18`, `a₃` goes round at speed `1/3`. -/
def threePos : Fin 3 → ℝ → ℝ :=
  ![fun t => lift zig1 1 (1 / 3) (t - 73 / 36), fun t => lift zig2 1 (1 / 3) (t - 13 / 18),
    fun t => t / 3]

/-- **[Czyzowicz2011Patrolling, Theorem 5 and Figure 1], p. 710-711**: robots of speeds
`1, 1/2, 1/3` patrol the circle of circumference `1` in both directions with idle time `35/36`. -/
theorem three_good : Good False 3 1 (fun i => 1 / ((i : ℝ) + 1)) (35 / 36) threePos := by
  have c1 : zig1 1 = zig1 0 + 1 / 3 := by
    simp only [zig1, max_def, min_def]; norm_num
  have c2 : zig2 1 = zig2 0 + 1 / 3 := by
    simp only [zig2, max_def, min_def]; norm_num
  refine ⟨False.elim, fun i s t _ hst => ?_, fun y s _ => ?_⟩
  · fin_cases i
    · have h := lift_lip (A := 1) one_pos c1 (fun s t _ hst _ => by
        simp only [zig1, max_def, min_def]
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith) (s - 73 / 36) (t - 73 / 36)
        (by linarith)
      simp only [threePos]
      norm_num
      norm_num at h
      exact h
    · have h := lift_lip (A := 1 / 2) one_pos c2 (fun s t _ hst _ => by
        simp only [zig2, max_def, min_def]
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith) (s - 13 / 18) (t - 13 / 18)
        (by linarith)
      simp only [threePos]
      norm_num
      norm_num at h
      exact h
    · simp only [threePos]
      norm_num
      rw [← sub_div, abs_of_nonneg (by linarith)]
      linarith
  · obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ⌊3 * y⌋ := ⟨_, rfl⟩
    have hM1 : (M : ℝ) ≤ 3 * y := by rw [hM]; exact Int.floor_le _
    have hM2 : 3 * y < M + 1 := by rw [hM]; exact Int.lt_floor_add_one _
    obtain ⟨x, hx⟩ : ∃ x : ℝ, y = x + M / 3 := ⟨y - M / 3, by ring⟩
    obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊(s - M - 3 * x) / 3⌋ := ⟨_, rfl⟩
    have hN1 : (N : ℝ) ≤ (s - M - 3 * x) / 3 := by rw [hN]; exact Int.floor_le _
    have hN2 : (s - M - 3 * x) / 3 < N + 1 := by rw [hN]; exact Int.lt_floor_add_one _
    have x0 : 0 ≤ x := by linarith
    have x1 : x ≤ 1 / 3 := by linarith
    -- the visits, in a period that starts with a visit of the slowest robot
    have v3 : ∃ z : ℤ, threePos 2 (3 * x + 3 + M + 3 * N) = y + z :=
      ⟨N + 1, by simp only [threePos]; rw [hx]; simp; ring⟩
    have v2 : ∀ σ, 0 ≤ σ → σ ≤ 1 → zig2 σ = x →
        ∃ z : ℤ, threePos 1 (13 / 18 + σ + M + 3 * N) = y + z := by
      intro σ h0 h1 h
      refine ⟨N, ?_⟩
      have := lift_eq one_pos c2 h0 h1 (M + 3 * N)
      simp only [threePos]
      rw [hx, ← h]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show 13 / 18 + σ + M + 3 * N - 13 / 18 = σ + ((M + 3 * N : ℤ) : ℝ) * 1 by
        push_cast; ring, this]
      push_cast; ring
    have v1 : ∀ σ, 0 ≤ σ → σ ≤ 1 → zig1 σ = x →
        ∃ z : ℤ, threePos 0 (73 / 36 + σ + M + 3 * N) = y + z := by
      intro σ h0 h1 h
      refine ⟨N, ?_⟩
      have := lift_eq one_pos c1 h0 h1 (M + 3 * N)
      simp only [threePos]
      rw [hx, ← h]
      simp only [Matrix.cons_val_zero]
      rw [show 73 / 36 + σ + M + 3 * N - 73 / 36 = σ + ((M + 3 * N : ℤ) : ℝ) * 1 by
        push_cast; ring, this]
      push_cast; ring
    have z1a : zig1 x = x := by
      rw [zig1, min_eq_left (by linarith), max_eq_left (by linarith)]
    have z1b : zig1 (2 / 3 + x) = x := by
      rw [zig1, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    have z2b : zig2 (1 / 3 + 2 * x) = x := by
      rw [zig2, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rcases le_or_gt s (13 / 18 + (1 / 3 + 2 * x) + M + 3 * N) with h1 | h1
    · rcases le_or_gt (13 / 18 + (1 / 3 + 2 * x) + M + 3 * N) (s + 35 / 36) with h2 | h2
      · exact ⟨1, _, h1, h2, v2 _ (by linarith) (by linarith) z2b⟩
      · have hx12 : x ≤ 1 / 12 := by linarith
        have z2a : zig2 (2 * x) = x := by
          rw [zig2, min_eq_left (by linarith), max_eq_left (by linarith)]; ring
        exact ⟨1, 13 / 18 + 2 * x + M + 3 * N, by linarith, by linarith,
          v2 _ (by linarith) (by linarith) z2a⟩
    · rcases le_or_gt s (73 / 36 + x + M + 3 * N) with h2 | h2
      · exact ⟨0, _, h2, by linarith, v1 _ x0 (by linarith) z1a⟩
      · rcases le_or_gt s (73 / 36 + (2 / 3 + x) + M + 3 * N) with h3 | h3
        · exact ⟨0, _, h3, by linarith, v1 _ (by linarith) (by linarith) z1b⟩
        · exact ⟨2, _, by linarith, by linarith, v3⟩

/-! ## 5. The train algorithm ([Dumitrescu2014Fence, Proposition 1]) -/

/-- The idle time of the train algorithm for `v₁ = 1`, `v₂ = … = v_k = b` on the circle of
circumference `1` ([Dumitrescu2014Fence, p. 9], `2a / (a² - b² + 2(k - 2)ab)` with `a = 1`). -/
def trainT (k : ℕ) (b : ℝ) : ℝ := 2 / (1 - b ^ 2 + 2 * ((k : ℝ) - 2) * b)

/-- One period of the shuttling robot: it runs with the front of the train to the end of the
train, and back. -/
def shuttle (k : ℕ) (b t : ℝ) : ℝ :=
  ((k : ℝ) - 2) * (b * trainT k b) + min t (trainT k b * (1 + b) - t)

/-- The train algorithm: robot `0` shuttles between the front and the end of the train of the
robots `1, …, k - 1`, which follow each other at the distance `b T`. -/
def trainPos (k : ℕ) (b : ℝ) (i : Fin k) (t : ℝ) : ℝ :=
  if (i : ℕ) = 0 then lift (shuttle k b) (trainT k b) (b * trainT k b) t
  else b * t + ((i : ℝ) - 1) * (b * trainT k b)

/-- **The train algorithm patrols** with the idle time of [Dumitrescu2014Fence, p. 9]. -/
theorem train_good {b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hb1 : b < 1) :
    Good False k 1 (fun i => if i = 0 then 1 else b) (trainT k b) (trainPos k b) := by
  have hkR : (0 : ℝ) ≤ (k : ℝ) - 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hden : 0 < 1 - b ^ 2 + 2 * ((k : ℝ) - 2) * b := by
    have : 0 ≤ ((k : ℝ) - 2) * b := mul_nonneg hkR hb.le
    nlinarith
  obtain ⟨T, hTdef⟩ : ∃ T, T = trainT k b := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hTdef]; exact div_pos two_pos hden
  have hTeq : T * (1 - b ^ 2 + 2 * ((k : ℝ) - 2) * b) = 2 := by
    rw [hTdef, trainT, div_mul_cancel₀ _ hden.ne']
  have hbT : 0 < b * T := mul_pos hb hT
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = lift (shuttle k b) T (b * T) := ⟨_, rfl⟩
  have hsh : ∀ t, shuttle k b t = ((k : ℝ) - 2) * (b * T) + min t (T * (1 + b) - t) := by
    intro t; rw [hTdef]; rfl
  have hc : shuttle k b T = shuttle k b 0 + b * T := by
    rw [hsh, hsh, min_eq_right (by nlinarith), min_eq_left (by nlinarith)]; ring
  have hlip : ∀ s t, s ≤ t → |p t - p s| ≤ 1 * (t - s) := by
    intro s t hst
    rw [hp]
    refine lift_lip hT hc (fun s t _ hst _ => ?_) s t hst
    rw [hsh, hsh]
    simp only [min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hcont : Continuous p := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a c => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one]
    rcases le_total a c with h | h
    · have := hlip a c h
      rw [abs_sub_comm (p a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 h)]; exact this
    · have := hlip c a h
      rw [abs_of_nonneg (sub_nonneg.2 h)]; exact this
  have hp0 : ∀ i : Fin k, (i : ℕ) = 0 → trainPos k b i = p := by
    intro i hi; funext t; rw [trainPos, ite_eq_left hi, hp, hTdef]
  have hpi : ∀ (i : Fin k) (t : ℝ), (i : ℕ) ≠ 0 →
      trainPos k b i t = b * t + ((i : ℝ) - 1) * (b * T) := by
    intro i t hi; rw [trainPos, ite_eq_right hi, hTdef]
  rw [← hTdef]
  refine ⟨False.elim, fun i s t _ hst => ?_, fun y s _ => ?_⟩
  · by_cases hi : (i : ℕ) = 0
    · rw [hp0 i hi, one_mul]; simp only [hi, ite_true]; exact hlip s t hst
    · rw [hpi i t hi, hpi i s hi, one_mul]
      simp only [hi, ite_false]
      rw [show b * t + ((i : ℝ) - 1) * (b * T) - (b * s + ((i : ℝ) - 1) * (b * T)) =
        b * (t - s) by ring, abs_of_nonneg (mul_nonneg hb.le (sub_nonneg.2 hst))]
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊y - b * s⌋ := ⟨_, rfl⟩
    have hn1 : (n : ℝ) ≤ y - b * s := by rw [hn]; exact Int.floor_le _
    have hn2 : y - b * s < n + 1 := by rw [hn]; exact Int.lt_floor_add_one _
    obtain ⟨U, hU⟩ : ∃ U : ℝ, y = b * s + U + n := ⟨y - b * s - n, by ring⟩
    have U0 : 0 ≤ U := by linarith
    have U1 : U < 1 := by linarith
    rcases lt_or_ge U (((k : ℝ) - 1) * (b * T)) with h | h
    · -- a robot of the train passes
      obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊U / (b * T)⌋₊ := ⟨_, rfl⟩
      have j1 : (j : ℝ) * (b * T) ≤ U := by
        rw [← le_div_iff₀ hbT, hj]; exact Nat.floor_le (div_nonneg U0 hbT.le)
      have j2 : U < ((j : ℝ) + 1) * (b * T) := by
        rw [← div_lt_iff₀ hbT, hj]; exact Nat.lt_floor_add_one _
      have j3 : j + 1 < k := by
        have : (j : ℝ) * (b * T) < ((k : ℝ) - 1) * (b * T) := lt_of_le_of_lt j1 h
        have := lt_of_mul_lt_mul_right this hbT.le
        have : (j : ℝ) + 1 < k := by linarith
        exact_mod_cast this
      refine ⟨⟨j + 1, j3⟩, s + (U - j * (b * T)) / b, ?_, ?_, -n, ?_⟩
      · have : 0 ≤ (U - j * (b * T)) / b := div_nonneg (by linarith) hb.le
        linarith
      · have : (U - j * (b * T)) / b ≤ T := by rw [div_le_iff₀ hb]; linarith
        linarith
      · rw [hpi _ _ (Nat.succ_ne_zero j), hU]
        push_cast
        have : b * ((U - j * (b * T)) / b) = U - j * (b * T) := mul_div_cancel₀ _ hb.ne'
        rw [mul_add, this]; ring
    · -- the shuttling robot passes
      obtain ⟨n0, hn0⟩ : ∃ n0 : ℤ, n0 = ⌈s / T⌉ := ⟨_, rfl⟩
      have a1 : s ≤ n0 * T := by rw [← div_le_iff₀ hT, hn0]; exact Int.le_ceil _
      have a2 : n0 * T < s + T := by
        have : (n0 : ℝ) < s / T + 1 := by rw [hn0]; exact Int.ceil_lt_add_one _
        have := mul_lt_mul_of_pos_right this hT
        rwa [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at this
      obtain ⟨H, hH⟩ : ∃ H : ℝ, H = T * (1 + b) / 2 := ⟨_, rfl⟩
      have H0 : 0 ≤ H := by rw [hH]; positivity
      have H1 : H ≤ T := by rw [hH]; nlinarith
      obtain ⟨n1, hn1'⟩ : ∃ n1 : ℤ, n1 = ⌈(s - H) / T⌉ := ⟨_, rfl⟩
      have b1 : s ≤ H + n1 * T := by
        have : s - H ≤ n1 * T := by rw [← div_le_iff₀ hT, hn1']; exact Int.le_ceil _
        linarith
      have b2 : H + n1 * T < s + T := by
        have : (n1 : ℝ) < (s - H) / T + 1 := by rw [hn1']; exact Int.ceil_lt_add_one _
        have := mul_lt_mul_of_pos_right this hT
        rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at this
        linarith
      have e0 : p (n0 * T) ≤ b * s + U := by
        have := lift_eq hT hc le_rfl hT.le n0
        rw [zero_add, hsh, min_eq_left (by nlinarith)] at this
        rw [hp, this]
        have := mul_lt_mul_of_pos_left a2 hb
        nlinarith
      have e1 : b * s + U ≤ p (H + n1 * T) := by
        have := lift_eq hT hc H0 H1 n1
        rw [hsh, min_eq_left (by rw [hH]; linarith)] at this
        rw [hp, this]
        have h3 := mul_le_mul_of_nonneg_left b1 hb.le
        have h4 : ((k : ℝ) - 2) * (b * T) + H - b * H = 1 := by
          rw [hH]; linear_combination hTeq / 2
        nlinarith
      obtain ⟨t, ht, hpt⟩ := intermediate_value_uIcc
        (hcont.continuousOn (s := Set.uIcc (n0 * T : ℝ) (H + n1 * T)))
        (Set.mem_uIcc_of_le e0 e1)
      have ht' : s ≤ t ∧ t ≤ s + T := by
        rcases Set.mem_uIcc.1 ht with h | h <;> constructor <;> linarith [h.1, h.2]
      refine ⟨⟨0, by omega⟩, t, ht'.1, ht'.2, -n, ?_⟩
      rw [hp0 _ rfl, hpt, hU]; push_cast; ring

/-! ## 6. The benchmark: the simple strategies -/

/-- If the first robot is the fastest and `r v_r ≤ v₁`, the cyclic strategy has the idle time
`L/v₁`. -/
lemma sup_eq (hk : 0 < k) {v : ℕ → ℝ} (h : ∀ r < k, ((r : ℝ) + 1) * v r ≤ v 0) :
    ⨆ r : Fin k, ((r : ℝ) + 1) * v r = v 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine le_antisymm (ciSup_le fun r : Fin k => h r r.2) ?_
  have := le_ciSup (f := fun r : Fin k => ((r : ℝ) + 1) * v r) (Set.finite_range _).bddAbove
    ⟨0, hk⟩
  simpa using this

/-- If moreover `Σ v_i ≤ 2 v₁`, the cyclic strategy is the better simple strategy. -/
lemma simple_eq (hk : 0 < k) {v : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hv : ∀ i, 0 < v i)
    (h : ∀ r < k, ((r : ℝ) + 1) * v r ≤ v 0) (hsum : ∑ i ∈ Finset.range k, v i ≤ 2 * v 0) :
    min (L / ⨆ r : Fin k, ((r : ℝ) + 1) * v r) (2 * L / ∑ i ∈ Finset.range k, v i) = L / v 0 := by
  rw [sup_eq hk h]
  apply min_eq_left
  have hpos : 0 < ∑ i ∈ Finset.range k, v i :=
    Finset.sum_pos (fun i _ => hv i) ⟨0, Finset.mem_range.2 hk⟩
  rw [div_le_div_iff₀ (hv 0) hpos]
  nlinarith

/-- Harmonic speeds satisfy `r v_r = v₁`. -/
lemma harmonic_le {v : ℕ → ℝ} (h : ∀ i < k, v i = v 0 / ((i : ℝ) + 1)) :
    ∀ r < k, ((r : ℝ) + 1) * v r ≤ v 0 := fun r hr => by
  rw [h r hr, mul_div_cancel₀ _ (by positivity)]

/-- The witness of the harmonic rows. -/
lemma harmonicSpeeds_pos : ∀ i : ℕ, (0 : ℝ) < 1 / ((i : ℝ) + 1) := fun i => by positivity

/-! ## 7. The restated rows -/

/-- **[Dumitrescu2014Fence, Theorem 1, p. 6]** over a model: there are 32-robot schedules that patrol every
circle with robots of speeds `v, v/2, …, v/32` within `c` times the idle time `L / max_r r v_r` of
the cyclic strategy, for a constant `c < 1`. -/
def Dumitrescu2014FenceTheorem1 (M : Model) : Prop :=
  ∃ c : ℝ, c < 1 ∧ RClaimAt M (Bound.exact 32) (Bound.finite) (Bound.finite)
    (fun w => ∀ i < M.team w, M.realParam (.speedOf i) w =
      M.realParam (.speedOf 0) w / ((i : ℝ) + 1))
    (fun w => c * (M.realParam .fenceLength w /
      ⨆ r : Fin (M.team w), ((r : ℝ) + 1) * M.realParam (.speedOf r) w))

/-- **[Kawamura2020Simple, Theorem 10, p. 12]** over a model: for some team size `k`, robots of speeds
`v, v/2, …, v/k` patrol every circle within the idle time `L / (1.05 max_r r v_r)`, that is a
circle of length `1.05 max_r r v_r` with idle time `1`. -/
def Kawamura2020SimpleTheorem10 (M : Model) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
    (fun w => ∀ i < M.team w, M.realParam (.speedOf i) w =
      M.realParam (.speedOf 0) w / ((i : ℝ) + 1))
    (fun w => M.realParam .fenceLength w /
      (21 / 20 * ⨆ r : Fin (M.team w), ((r : ℝ) + 1) * M.realParam (.speedOf r) w))

/-- **[Czyzowicz2011Patrolling, Theorem 5, p. 710]** over a model: three robots of speeds
`v, v/2, v/3` patrol every circle within `35/36` of the better simple strategy, the cyclic
strategy (`L / max_r r v_r`) or the partition (`2L / Σ v_i`). -/
def Czyzowicz2011PatrollingTheorem5 (M : Model) : Prop :=
  RClaimAt M (Bound.exact 3) (Bound.finite) (Bound.finite)
    (fun w => ∀ i < M.team w, M.realParam (.speedOf i) w =
      M.realParam (.speedOf 0) w / ((i : ℝ) + 1))
    (fun w => 35 / 36 * min (M.realParam .fenceLength w /
        ⨆ r : Fin (M.team w), ((r : ℝ) + 1) * M.realParam (.speedOf r) w)
      (2 * M.realParam .fenceLength w / ∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w))

/-- **[Dumitrescu2014Fence, Proposition 1, p. 9]** over a model: for the speeds `v, v/k, …, v/k` the `k`
robots patrol every circle within `c k` times the better simple strategy, where `c k → 2/3` and
`c k < 1` for `k ≥ 5`.  (For `k = 4` the train algorithm never beats both, `train_four`.) -/
def Dumitrescu2014FenceProposition1 (M : Model) : Prop :=
  ∃ c : ℕ → ℝ, (∀ k, 5 ≤ k → c k < 1) ∧ Filter.Tendsto c Filter.atTop (nhds (2 / 3)) ∧
    ∀ k, 5 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
      (fun w => ∀ i < M.team w, 1 ≤ i → M.realParam (.speedOf i) w =
        M.realParam (.speedOf 0) w / k)
      (fun w => c k * min (M.realParam .fenceLength w /
          ⨆ r : Fin (M.team w), ((r : ℝ) + 1) * M.realParam (.speedOf r) w)
        (2 * M.realParam .fenceLength w /
          ∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w))

/-- A schedule of the harmonic speeds on the unit circle patrols every circle of the one-way
model. -/
theorem harmonic_claim (hk : 1 ≤ k) {T : ℝ} {p : Fin k → ℝ → ℝ}
    (hp : Good True k 1 (fun i => 1 / ((i : ℝ) + 1)) T p) :
    RClaimAt model_circle (Bound.exact k) (Bound.finite) (Bound.finite)
      (fun w => ∀ i < model_circle.team w, model_circle.realParam (.speedOf i) w =
        model_circle.realParam (.speedOf 0) w / ((i : ℝ) + 1))
      (fun w => T * (model_circle.realParam .fenceLength w / ⨆ r : Fin (model_circle.team w),
        ((r : ℝ) + 1) * model_circle.realParam (.speedOf r) w)) := by
  have hf : ∀ w : model_circle.World, w.1.k = k →
      (∀ i < w.1.k, w.1.speeds i = w.1.speeds 0 / ((i : ℝ) + 1)) →
      ⨆ r : Fin w.1.k, ((r : ℝ) + 1) * w.1.speeds r = w.1.speeds 0 := fun w hw hD =>
    sup_eq (by omega) (harmonic_le hD)
  refine claim_circle hk (fun L spd => T / (spd 0 / L)) ?_ ?_ ?_
  · intro w hwk hpos hD hL
    have hD' : ∀ i < w.1.k, w.1.speeds i = w.1.speeds 0 / ((i : ℝ) + 1) := hD
    have h0 := hpos 0
    refine ⟨⟨_, hp.scale (σ := w.1.speeds 0 / w.1.len) hL (div_pos h0 hL) fun i hi => ?_⟩, ?_⟩
    · rw [hD' i (by omega)]
      apply le_of_eq; field_simp
    · change T / (w.1.speeds 0 / w.1.len) ≤
        T * (w.1.len / ⨆ r : Fin w.1.k, ((r : ℝ) + 1) * w.1.speeds r)
      rw [hf w hwk hD']
      apply le_of_eq; field_simp
  · intro w _ _ hL
    change 0 ≤ T * (w.1.len / ⨆ r : Fin w.1.k, ((r : ℝ) + 1) * w.1.speeds r)
    rw [hL]; simp
  · refine ⟨⟨worldOf k 1 (fun i => 1 / ((i : ℝ) + 1)),
      worldOf_wellFormed (Or.inl rfl) hk zero_le_one harmonicSpeeds_pos⟩, rfl, ?_⟩
    change ∀ i : ℕ, i < k → (1 : ℝ) / ((i : ℝ) + 1) = 1 / (((0 : ℕ) : ℝ) + 1) / ((i : ℝ) + 1)
    intro i _; simp

/-- **[Dumitrescu2014Fence, Theorem 1]**, PROVED at the generated model, with `c = 83/84`. -/
theorem dumitrescu2014Fence_theorem1 : Dumitrescu2014FenceTheorem1 model_circle :=
  ⟨1 - ((5 : ℤ) : ℝ) / 420, by norm_num, harmonic_claim (by norm_num) harmonic32_good⟩

/-- **[Kawamura2020Simple, Theorem 10]**, PROVED at the generated model, with `k = 64`. -/
theorem kawamura2020Simple_theorem10 : Kawamura2020SimpleTheorem10 model_circle := by
  refine ⟨64, by norm_num, ?_⟩
  have h := harmonic_claim (by norm_num) harmonic64_good
  have e : ∀ L S : ℝ, L / (21 / 20 * S) = (1 - ((20 : ℤ) : ℝ) / 420) * (L / S) := by
    intro L S
    rw [div_mul_eq_div_div]
    push_cast
    ring
  simp only [e]
  exact h

/-- **[Czyzowicz2011Patrolling, Theorem 5]**, PROVED at the generated model. -/
theorem czyzowicz2011Patrolling_theorem5 :
    Czyzowicz2011PatrollingTheorem5 model_circle_two_way := by
  have hf : ∀ w : model_circle_two_way.World, w.1.k = 3 → (∀ i, 0 < w.1.speeds i) →
      0 ≤ w.1.len → (∀ i < w.1.k, w.1.speeds i = w.1.speeds 0 / ((i : ℝ) + 1)) →
      min (w.1.len / ⨆ r : Fin w.1.k, ((r : ℝ) + 1) * w.1.speeds r)
        (2 * w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i) = w.1.len / w.1.speeds 0 := by
    intro w hw hpos hL hD
    refine simple_eq (by omega) hL hpos (harmonic_le hD) ?_
    have h0 := hpos 0
    have e1 := hD 1 (by omega)
    have e2 := hD 2 (by omega)
    rw [hw, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, e1, e2]
    push_cast
    linarith
  refine claim_two_way (by norm_num) (fun L spd => 35 / 36 / (spd 0 / L)) ?_ ?_ ?_
  · intro w hwk hpos hD hL
    have hD' : ∀ i < w.1.k, w.1.speeds i = w.1.speeds 0 / ((i : ℝ) + 1) := hD
    have h0 := hpos 0
    refine ⟨⟨_, three_good.scale (σ := w.1.speeds 0 / w.1.len) hL (div_pos h0 hL)
      fun i hi => ?_⟩, ?_⟩
    · rw [hD' i (by omega)]
      apply le_of_eq; field_simp
    · change 35 / 36 / (w.1.speeds 0 / w.1.len) ≤ 35 / 36 *
        min (w.1.len / ⨆ r : Fin w.1.k, ((r : ℝ) + 1) * w.1.speeds r)
          (2 * w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i)
      rw [hf w hwk hpos hL.le hD']
      apply le_of_eq; field_simp
  · intro w _ _ hL
    change 0 ≤ 35 / 36 * min (w.1.len / ⨆ r : Fin w.1.k, ((r : ℝ) + 1) * w.1.speeds r)
          (2 * w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i)
    rw [hL]; simp
  · refine ⟨⟨worldOf 3 1 (fun i => 1 / ((i : ℝ) + 1)),
      worldOf_wellFormed (Or.inr rfl) (by norm_num) zero_le_one harmonicSpeeds_pos⟩, rfl, ?_⟩
    change ∀ i : ℕ, i < 3 → (1 : ℝ) / ((i : ℝ) + 1) = 1 / (((0 : ℕ) : ℝ) + 1) / ((i : ℝ) + 1)
    intro i _; simp

/-- **[Dumitrescu2014Fence, Proposition 1]**, PROVED at the generated model for `k ≥ 5`, with
`c k = 2 / (1 - 1/k² + 2(k - 2)/k)`. -/
theorem dumitrescu2014Fence_proposition1 :
    Dumitrescu2014FenceProposition1 model_circle_two_way := by
  refine ⟨fun k => trainT k (1 / k), fun k hk => ?_, ?_, fun k hk => ?_⟩
  · have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hi : 1 / (k : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hkR
    have hi0 : 0 < 1 / (k : ℝ) := by positivity
    have e : 1 - (1 / (k : ℝ)) ^ 2 + 2 * ((k : ℝ) - 2) * (1 / k) =
        3 - (1 / (k : ℝ)) ^ 2 - 4 * (1 / k) := by field_simp; ring
    simp only [trainT]
    rw [e, div_lt_one (by nlinarith)]
    nlinarith
  · have hlim : Filter.Tendsto (fun k : ℕ => 1 / (k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun k : ℕ => 2 / (3 - (1 / (k : ℝ)) ^ 2 - 4 * (1 / (k : ℝ))))
        Filter.atTop (nhds (2 / (3 - 0 ^ 2 - 4 * 0))) :=
      (tendsto_const_nhds).div (((tendsto_const_nhds).sub (hlim.pow 2)).sub
        (hlim.const_mul 4)) (by norm_num)
    rw [show (2 : ℝ) / (3 - 0 ^ 2 - 4 * 0) = 2 / 3 by norm_num] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [trainT]
    congr 1
    field_simp; ring
  · have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hb0 : 0 < 1 / (k : ℝ) := by positivity
    have hb1 : 1 / (k : ℝ) < 1 := by rw [div_lt_one hk0]; linarith
    have hf : ∀ w : model_circle_two_way.World, w.1.k = k → (∀ i, 0 < w.1.speeds i) →
        0 ≤ w.1.len → (∀ i < w.1.k, 1 ≤ i → w.1.speeds i = w.1.speeds 0 / k) →
        min (w.1.len / ⨆ r : Fin w.1.k, ((r : ℝ) + 1) * w.1.speeds r)
          (2 * w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i) =
            w.1.len / w.1.speeds 0 := by
      intro w hw hpos hL hD
      have h0 := hpos 0
      refine simple_eq (by omega) hL hpos (fun r hr => ?_) ?_
      · rcases Nat.eq_zero_or_pos r with rfl | hr0
        · simp
        · rw [hD r hr hr0, mul_div_assoc', div_le_iff₀ hk0, mul_comm]
          apply mul_le_mul_of_nonneg_left _ h0.le
          have : r + 1 ≤ k := by omega
          exact_mod_cast this
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [hw, Finset.sum_range_succ', Finset.sum_congr rfl fun i hi =>
          hD (i + 1) (by rw [hw]; have := Finset.mem_range.1 hi; omega) (by omega),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc']
        have : (m : ℝ) * w.1.speeds 0 / ((m + 1 : ℕ) : ℝ) ≤ w.1.speeds 0 := by
          rw [div_le_iff₀ hk0]; push_cast; nlinarith
        linarith
    have hT0 : 0 ≤ trainT k (1 / k) := by
      apply div_nonneg two_pos.le
      have : 0 ≤ ((k : ℝ) - 2) * (1 / k) := mul_nonneg (by linarith) hb0.le
      nlinarith
    refine claim_two_way (by omega) (fun L spd => trainT k (1 / k) / (spd 0 / L)) ?_ ?_ ?_
    · intro w hwk hpos hD hL
      have hD' : ∀ i < w.1.k, 1 ≤ i → w.1.speeds i = w.1.speeds 0 / k := hD
      have h0 := hpos 0
      refine ⟨⟨_, (train_good (by omega) hb0 hb1).scale (σ := w.1.speeds 0 / w.1.len) hL
        (div_pos h0 hL) fun i hi => ?_⟩, ?_⟩
      · by_cases h : i = 0
        · subst h
          simp only [ite_true]
          apply le_of_eq; field_simp
        · rw [ite_eq_right h, hD' i (by omega) (by omega)]
          apply le_of_eq; field_simp
      · change trainT k (1 / k) / (w.1.speeds 0 / w.1.len) ≤ trainT k (1 / k) *
          min (w.1.len / ⨆ r : Fin w.1.k, ((r : ℝ) + 1) * w.1.speeds r)
            (2 * w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i)
        rw [hf w hwk hpos hL.le hD', div_div_eq_mul_div, mul_div_assoc]
    · intro w _ _ hL
      change 0 ≤ trainT k (1 / k) *
        min (w.1.len / ⨆ r : Fin w.1.k, ((r : ℝ) + 1) * w.1.speeds r)
          (2 * w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i)
      rw [hL]; simp
    · refine ⟨⟨worldOf k 1 (fun i => if i = 0 then 1 else 1 / k),
        worldOf_wellFormed (Or.inr rfl) (by omega) zero_le_one fun i => ?_⟩, rfl, ?_⟩
      · split_ifs
        · exact one_pos
        · exact hb0
      · change ∀ i : ℕ, i < k → 1 ≤ i → (if i = 0 then (1 : ℝ) else 1 / k) =
          (if (0 : ℕ) = 0 then (1 : ℝ) else 1 / k) / k
        intro i _ hi
        rw [ite_eq_right (by omega), ite_eq_left rfl]

/-- **Discrepancy with [Dumitrescu2014Fence, Proposition 1]**, which states `k ≥ 4`: with four
robots of speeds `1 > b = b = b` the idle time of the train algorithm is never below both the idle time
`1 / max(1, 4b)` of the cyclic strategy and the idle time `2 / (1 + 3b)` of the partition. -/
theorem train_four {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    1 / max 1 (4 * b) ≤ trainT 4 b := by
  have hden : 0 < 1 - b ^ 2 + 2 * (((4 : ℕ) : ℝ) - 2) * b := by push_cast; nlinarith
  rw [trainT, div_le_div_iff₀ (lt_max_of_lt_left one_pos) hden]
  push_cast
  rcases le_total 1 (4 * b) with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (b - 1 / 4), sq_nonneg (b - 2 / 5)]
  · rw [max_eq_left h]; nlinarith

/-! ## 8. Offsets on the circle by averaging ([Haeupler2019Optimal, Section 6]) -/

section offsets

open MeasureTheory

/-- The total measure of the circle of circumference `1`. -/
lemma volume_univ_one : (volume : Measure UnitAddCircle) Set.univ = 1 := UnitAddCircle.measure_univ

/-- The pairs (offset, point) of the averaging argument form a measurable set. -/
lemma pairs_measurable {U B : Set UnitAddCircle} (hU : MeasurableSet U) (hB : MeasurableSet B)
    (s : UnitAddCircle) :
    MeasurableSet {p : UnitAddCircle × UnitAddCircle | p.2 ∈ U ∧ p.2 + p.1 + s ∈ B} := by
  have h1 : Measurable fun p : UnitAddCircle × UnitAddCircle => p.2 + p.1 + s :=
    (measurable_snd.add measurable_fst).add_const s
  exact (measurable_snd hU).inter (h1 hB)

/-- **Averaging one offset**: over a uniform offset `r`, the expected measure of the points of
`U` that `x ↦ x + r + s` sends to `B` is `|U| |B|`. -/
lemma lintegral_offset {U B : Set UnitAddCircle} (hU : MeasurableSet U) (hB : MeasurableSet B)
    (s : UnitAddCircle) :
    ∫⁻ r : UnitAddCircle, volume {x : UnitAddCircle | x ∈ U ∧ x + r + s ∈ B} =
      volume U * volume B := by
  have hS := pairs_measurable hU hB s
  have h1 : ∫⁻ r : UnitAddCircle, volume {x : UnitAddCircle | x ∈ U ∧ x + r + s ∈ B} =
      ((volume : Measure UnitAddCircle).prod volume)
        {p : UnitAddCircle × UnitAddCircle | p.2 ∈ U ∧ p.2 + p.1 + s ∈ B} :=
    (Measure.prod_apply hS).symm
  have h2 : ∀ x : UnitAddCircle, volume ((fun r : UnitAddCircle => (r, x)) ⁻¹'
      {p : UnitAddCircle × UnitAddCircle | p.2 ∈ U ∧ p.2 + p.1 + s ∈ B}) =
      U.indicator (fun _ => volume B) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have : (fun r : UnitAddCircle => (r, x)) ⁻¹'
          {p : UnitAddCircle × UnitAddCircle | p.2 ∈ U ∧ p.2 + p.1 + s ∈ B} =
          (fun r => (x + s) + r) ⁻¹' B := by
        ext r
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hx, true_and]
        rw [add_right_comm]
      rw [this, measure_preimage_add]
    · rw [Set.indicator_of_notMem hx]
      have : (fun r : UnitAddCircle => (r, x)) ⁻¹'
          {p : UnitAddCircle × UnitAddCircle | p.2 ∈ U ∧ p.2 + p.1 + s ∈ B} = ∅ := by
        ext r; simp [hx]
      rw [this, measure_empty]
  rw [h1, Measure.prod_apply_symm hS]
  simp only [h2]
  rw [lintegral_indicator_const hU, mul_comm]

/-- **Choosing the offsets group by group**: for the groups `j ∈ J`, whose missed sets are
translates of `B j`, some offsets `r j` leave in all windows together at most `m ∏ |B j|`. -/
lemma offsets_exist {m : ℕ} (B : ℕ → Set UnitAddCircle) (hB : ∀ j, MeasurableSet (B j))
    (s : ℕ → Fin m → UnitAddCircle) (J : Finset ℕ) :
    ∃ r : ℕ → UnitAddCircle,
      ∑ i : Fin m, volume {x : UnitAddCircle | ∀ j ∈ J, x + r j + s j i ∈ B j} ≤
        (∏ j ∈ J, volume (B j)) * m := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp
  | insert a J ha ih =>
    obtain ⟨r, hr⟩ := ih
    have hU : ∀ i : Fin m, MeasurableSet {x : UnitAddCircle | ∀ j ∈ J, x + r j + s j i ∈ B j} := by
      intro i
      have : {x : UnitAddCircle | ∀ j ∈ J, x + r j + s j i ∈ B j} =
          ⋂ j ∈ J, (fun x => x + r j + s j i) ⁻¹' (B j) := by ext x; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ =>
        ((measurable_id.add_const (r j)).add_const (s j i)) (hB j)
    have hmeas : ∀ i : Fin m, Measurable fun ra : UnitAddCircle =>
        volume {x : UnitAddCircle | x ∈ {x : UnitAddCircle | ∀ j ∈ J, x + r j + s j i ∈ B j} ∧
          x + ra + s a i ∈ B a} := fun i =>
      measurable_measure_prodMk_left (pairs_measurable (hU i) (hB a) (s a i))
    have hint : ∫⁻ ra : UnitAddCircle, ∑ i : Fin m,
        volume {x : UnitAddCircle | x ∈ {x : UnitAddCircle | ∀ j ∈ J, x + r j + s j i ∈ B j} ∧
          x + ra + s a i ∈ B a} =
        (∑ i : Fin m, volume {x : UnitAddCircle | ∀ j ∈ J, x + r j + s j i ∈ B j}) *
          volume (B a) := by
      rw [lintegral_finsetSum _ fun i _ => hmeas i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => lintegral_offset (hU i) (hB a) (s a i)
    have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨volume_univ_one⟩
    obtain ⟨ra, hra⟩ := exists_le_lintegral
      (Finset.measurable_sum _ fun i _ => hmeas i).aemeasurable (μ := (volume : Measure UnitAddCircle))
    refine ⟨Function.update r a ra, ?_⟩
    have hset : ∀ i : Fin m,
        {x : UnitAddCircle | ∀ j ∈ insert a J, x + Function.update r a ra j + s j i ∈ B j} =
        {x : UnitAddCircle | x ∈ {x : UnitAddCircle | ∀ j ∈ J, x + r j + s j i ∈ B j} ∧
          x + ra + s a i ∈ B a} := by
      intro i
      ext x
      simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert, Function.update_self]
      rw [and_comm]
      refine and_congr_left fun _ => forall₂_congr fun j hj => ?_
      have hja : j ≠ a := by
        rintro rfl
        exact ha hj
      rw [Function.update_of_ne hja]
    simp only [hset]
    calc _ ≤ _ := hra
      _ = _ := hint
      _ ≤ (∏ j ∈ J, volume (B j)) * m * volume (B a) := by gcongr
      _ = _ := by rw [Finset.prod_insert ha]; ring

/-- The points a group of `q` equidistant robots misses in a window in which each robot covers
`a/q` of the circle. -/
def missed (q : ℕ) (a : ℝ) : Set UnitAddCircle :=
  {x | q • x ∉ Metric.closedBall ((a / 2 : ℝ) : UnitAddCircle) (a / 2)}

/-- `missed` is open. -/
lemma missed_isOpen (q : ℕ) (a : ℝ) : IsOpen (missed q a) :=
  (Metric.isClosed_closedBall.isOpen_compl).preimage (continuous_nsmul q)

/-- A group of mass `a` misses at most `exp (-a)` of the circle. -/
lemma volume_missed {q : ℕ} (hq : 0 < q) (a : ℝ) :
    volume (missed q a) ≤ ENNReal.ofReal (Real.exp (-a)) := by
  have hmp : MeasurePreserving (fun y : UnitAddCircle => q • y) volume volume := by
    rcases Nat.lt_or_ge 1 q with h | h
    · exact (AddCircle.ergodic_nsmul h).toMeasurePreserving
    · obtain rfl : q = 1 := by omega
      have : (fun y : UnitAddCircle => 1 • y) = id := by
        funext y; exact one_nsmul y
      rw [this]; exact MeasurePreserving.id _
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨volume_univ_one⟩
  obtain ⟨S, hS⟩ : ∃ S : Set UnitAddCircle,
      S = (Metric.closedBall ((a / 2 : ℝ) : UnitAddCircle) (a / 2))ᶜ := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hS]; exact Metric.isClosed_closedBall.measurableSet.compl
  have hpre : missed q a = (fun y : UnitAddCircle => q • y) ⁻¹' S := by rw [hS]; rfl
  have h1 : volume (missed q a) = volume S := by
    rw [hpre]; exact hmp.measure_preimage hSm.nullMeasurableSet
  rw [h1, hS, prob_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet,
    AddCircle.volume_closedBall]
  rw [show 2 * (a / 2) = a by ring]
  rcases le_total 1 a with h | h
  · rw [min_eq_left h]; simp
  · rw [min_eq_right h, tsub_le_iff_right]
    rcases le_total 0 a with h0 | h0
    · rw [← ENNReal.ofReal_add (Real.exp_pos _).le h0, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      linarith [Real.add_one_le_exp (-a)]
    · rw [ENNReal.ofReal_of_nonpos h0, add_zero, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      linarith [Real.add_one_le_exp (-a)]

/-- What it means for a point not to be missed. -/
lemma of_not_missed {q : ℕ} {a x : ℝ} (h : (x : UnitAddCircle) ∉ missed q a) :
    ∃ (w : ℝ) (z : ℤ), 0 ≤ w ∧ w ≤ a ∧ q * x = w + z := by
  have h' : q • (x : UnitAddCircle) ∈
      Metric.closedBall ((a / 2 : ℝ) : UnitAddCircle) (a / 2) := not_not.1 h
  have e : q • (x : UnitAddCircle) = ((q * x : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [e, Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq,
    abs_le] at h'
  exact ⟨q * x - round (q * x - a / 2), round (q * x - a / 2), by linarith [h'.1],
    by linarith [h'.2], by ring⟩

/-- **Cutting out the bad points** ([Haeupler2019Optimal, p. 18]): for an open bad set of measure
less than `1`, a map `φ` of slope at most `1` contracts the circle to the circle of circumference
`l = 1 - |bad|`, and every point of the smaller circle is the image of a good point. -/
lemma cut_out {Bad : Set UnitAddCircle} (hopen : IsOpen Bad) (hlt : volume Bad < 1) :
    ∃ (φ : ℝ → ℝ) (l : ℝ), l = 1 - (volume Bad).toReal ∧ (∀ s t, s ≤ t → φ s ≤ φ t) ∧
      (∀ s t, s ≤ t → φ t - φ s ≤ t - s) ∧ (∀ (x : ℝ) (n : ℤ), φ (x + n) = φ x + n * l) ∧
      ∀ y, ∃ x : ℝ, (x : UnitAddCircle) ∉ Bad ∧ φ x = y := by
  have hprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨volume_univ_one⟩
  obtain ⟨g, hg⟩ : ∃ g : UnitAddCircle → ℝ, g = Badᶜ.indicator (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have gm : Measurable g := by
    rw [hg]; exact measurable_const.indicator hopen.measurableSet.compl
  have g0 : ∀ x, 0 ≤ g x := fun x => by
    rw [hg]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have g1 : ∀ x, g x ≤ 1 := fun x => by
    rw [hg]; exact Set.indicator_le_self' (fun _ _ => zero_le_one) x
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => g (t : UnitAddCircle)) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (gm.comp AddCircle.measurable_mk').aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    change ‖g (x : UnitAddCircle)‖ ≤ ‖(1 : ℝ)‖
    rw [norm_one, Real.norm_eq_abs, abs_of_nonneg (g0 _)]
    exact g1 _
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun x => ∫ t in (0 : ℝ)..x, g (t : UnitAddCircle) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - (volume Bad).toReal := ⟨_, rfl⟩
  have hdiff : ∀ s t, φ t - φ s = ∫ x in s..t, g (x : UnitAddCircle) := fun s t => by
    rw [hφ]; exact intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 s)
  have hmono : ∀ s t, s ≤ t → φ s ≤ φ t := fun s t hst => by
    have := intervalIntegral.integral_nonneg (μ := volume) hst
      (fun x _ => g0 (x : UnitAddCircle))
    rw [← hdiff] at this; linarith
  have hlip : ∀ s t, s ≤ t → φ t - φ s ≤ t - s := fun s t hst => by
    have := intervalIntegral.integral_mono_on (μ := volume) hst (hint s t)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => g1 (x : UnitAddCircle))
    rw [← hdiff] at this
    simpa using this
  have hl0 : 0 < l := by
    have : (volume Bad).toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hlt.ne_top ENNReal.one_ne_top).2 hlt
      simpa using this
    rw [hl]; linarith
  have hper : Function.Periodic (fun t : ℝ => g (t : UnitAddCircle)) 1 := fun t => by
    simp only
    rw [AddCircle.coe_add_period]
  have hone : ∀ x : ℝ, ∫ t in x..x + 1, g (t : UnitAddCircle) = l := by
    intro x
    rw [UnitAddCircle.intervalIntegral_preimage x g, hg,
      integral_indicator_const _ hopen.measurableSet.compl, hl, smul_eq_mul, mul_one,
      measureReal_def, prob_compl_eq_one_sub hopen.measurableSet,
      ENNReal.toReal_sub_of_le hlt.le ENNReal.one_ne_top, ENNReal.toReal_one]
  have hshift : ∀ (x : ℝ) (n : ℤ), φ (x + n) = φ x + n * l := by
    intro x n
    have h1 := hper.intervalIntegral_add_zsmul_eq n x hint
    rw [hone x, zsmul_eq_mul, zsmul_eq_mul, mul_one, ← hdiff] at h1
    linarith
  have hcont : Continuous φ := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a c => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total a c with h | h
    · rw [abs_sub_comm (φ a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 h),
        abs_of_nonneg (sub_nonneg.2 (hmono a c h))]
      exact hlip a c h
    · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (hmono c a h))]
      exact hlip c a h
  refine ⟨φ, l, hl, hmono, hlip, hshift, fun y => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {x | φ x ≤ y} := ⟨_, rfl⟩
  have hne : S.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((φ 0 - y) / l)
    refine ⟨0 + ((-(n : ℤ) : ℤ) : ℝ), ?_⟩
    rw [hS, Set.mem_ofPred_eq, hshift]
    have := (div_lt_iff₀ hl0).1 hn
    push_cast; linarith
  have hbdd : BddAbove S := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((y - φ 0) / l)
    refine ⟨0 + ((n : ℤ) : ℝ), fun x hx => ?_⟩
    rw [hS, Set.mem_ofPred_eq] at hx
    by_contra hlt'
    have h1 := hmono _ _ (not_le.1 hlt').le
    rw [hshift] at h1
    have := (div_lt_iff₀ hl0).1 hn
    push_cast at h1; linarith
  have hclosed : IsClosed S := by rw [hS]; exact isClosed_le hcont continuous_const
  have hmem : φ (sSup S) ≤ y := by
    have := hclosed.csSup_mem hne hbdd
    rw [hS] at this ⊢; exact this
  have hup : ∀ x, φ x ≤ y → x ≤ sSup S := fun x hx => le_csSup hbdd (by rw [hS]; exact hx)
  refine ⟨sSup S, fun hbad => ?_, ?_⟩
  · have hpre : IsOpen ((fun x : ℝ => (x : UnitAddCircle)) ⁻¹' Bad) :=
      hopen.preimage (AddCircle.continuous_mk' 1)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hpre _ hbad
    have hz : φ (sSup S + δ / 2) - φ (sSup S) = 0 := by
      rw [hdiff]
      have : ∀ x ∈ Set.uIcc (sSup S) (sSup S + δ / 2), g (x : UnitAddCircle) = (fun _ => (0 : ℝ)) x := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hxb : (x : UnitAddCircle) ∈ Bad := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.2])
        rw [hg, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hxb)]
      rw [intervalIntegral.integral_congr this]
      simp
    have := hup (sSup S + δ / 2) (by linarith)
    linarith
  · apply le_antisymm hmem
    by_contra hlt'
    have h1 := hlip (sSup S) (sSup S + (y - φ (sSup S))) (by linarith)
    have := hup (sSup S + (y - φ (sSup S))) (by linarith)
    linarith

/-- **The circle schedule** ([Haeupler2019Optimal, Section 6]).  The robots of class `j` have
speed at least `2^{-j}`; for `j ∈ J` the class contains `q j` robots that walk equidistantly
(`idx` numbers them), and the pattern of all these classes repeats after `T` time units.  With `m`
windows in the period and total mass at least `M`, at most the fraction `δ` of the points is bad, and
after cutting them out the idle time is at most `2 (T/m) / (1 - δ)`. -/
theorem circle_schedule {k m T : ℕ} {u : ℕ → ℝ} {c idx : Fin k → ℕ} {q : ℕ → ℕ} {J : Finset ℕ}
    {M δ : ℝ} (hm : 0 < m) (hT : 0 < T) (hu : ∀ i : Fin k, (1 / 2 : ℝ) ^ c i ≤ u i)
    (hq : ∀ j, 0 < q j) (hidx : ∀ j ∈ J, ∀ a < q j, ∃ i, c i = j ∧ idx i = a)
    (hper : ∀ j ∈ J, ∃ n : ℕ, (q j : ℝ) * (1 / 2) ^ j * T = n)
    (hM : M ≤ ∑ j ∈ J, (q j : ℝ) * (1 / 2) ^ j) (hδ : δ < 1)
    (hbad : Real.exp (-((T : ℝ) / m * M)) * m ≤ δ) :
    ∃ p, Good True k 1 u (2 * ((T : ℝ) / m) / (1 - δ)) p := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (T : ℝ) / m := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτm : τ * m = T := by rw [hτ, div_mul_cancel₀ _ hmR.ne']
  rw [← hτ] at hbad ⊢
  have hs0 : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
  have hqR : ∀ j, (0 : ℝ) < q j := fun j => by exact_mod_cast hq j
  obtain ⟨r, hr⟩ := offsets_exist (m := m)
    (fun j => missed (q j) ((q j : ℝ) * (1 / 2) ^ j * τ))
    (fun j => (missed_isOpen _ _).measurableSet)
    (fun j i => ((-((1 / 2) ^ j * ((i : ℕ) * τ)) : ℝ) : UnitAddCircle)) J
  have hR : ∀ j, ∃ x : ℝ, (x : UnitAddCircle) = r j := fun j => QuotientAddGroup.mk_surjective (r j)
  choose R hR using hR
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set UnitAddCircle, Bad = ⋃ i : Fin m, {x : UnitAddCircle | ∀ j ∈ J,
      x + r j + ((-((1 / 2) ^ j * ((i : ℕ) * τ)) : ℝ) : UnitAddCircle) ∈
        missed (q j) ((q j : ℝ) * (1 / 2) ^ j * τ)} := ⟨_, rfl⟩
  have hopen : IsOpen Bad := by
    rw [hBad]
    refine isOpen_iUnion fun i => ?_
    have : {x : UnitAddCircle | ∀ j ∈ J,
        x + r j + ((-((1 / 2) ^ j * ((i : ℕ) * τ)) : ℝ) : UnitAddCircle) ∈
          missed (q j) ((q j : ℝ) * (1 / 2) ^ j * τ)} =
        ⋂ j ∈ J, (fun x : UnitAddCircle =>
          x + r j + ((-((1 / 2) ^ j * ((i : ℕ) * τ)) : ℝ) : UnitAddCircle)) ⁻¹'
          missed (q j) ((q j : ℝ) * (1 / 2) ^ j * τ) := by ext x; simp
    rw [this]
    exact isOpen_biInter_finset fun j _ => (missed_isOpen _ _).preimage (by fun_prop)
  have hvol : volume Bad ≤ ENNReal.ofReal δ := by
    have hprod : ∏ j ∈ J, volume (missed (q j) ((q j : ℝ) * (1 / 2) ^ j * τ)) ≤
        ENNReal.ofReal (Real.exp (-(τ * M))) := by
      calc _ ≤ ∏ j ∈ J, ENNReal.ofReal (Real.exp (-((q j : ℝ) * (1 / 2) ^ j * τ))) :=
            Finset.prod_le_prod fun j _ => volume_missed (hq j) _
        _ = ENNReal.ofReal (∏ j ∈ J, Real.exp (-((q j : ℝ) * (1 / 2) ^ j * τ))) :=
            (ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le).symm
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, ← Finset.sum_mul]
            have := mul_le_mul_of_nonneg_right hM hτ0.le
            linarith
    calc volume Bad ≤ _ := by rw [hBad]; exact measure_iUnion_fintype_le _ _
      _ ≤ _ := hr
      _ ≤ ENNReal.ofReal (Real.exp (-(τ * M))) * m := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(τ * M)) * m) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbad
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hbad
  have hlt : volume Bad < 1 := lt_of_le_of_lt hvol (by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hδ)
  obtain ⟨φ, l, hl, hmono, hlip, hshift, hsurj⟩ := cut_out hopen hlt
  have hlδ : 1 - δ ≤ l := by
    have := ENNReal.toReal_le_of_le_ofReal hδ0 hvol
    rw [hl]; linarith
  have hl0 : 0 < l := by linarith
  obtain ⟨P, hP⟩ : ∃ P : Fin k → ℝ → ℝ,
      P = fun i t => -R (c i) + (1 / 2) ^ c i * t + (idx i : ℝ) / q (c i) := ⟨_, rfl⟩
  have hPd : ∀ i s t, P i t - P i s = (1 / 2) ^ c i * (t - s) := fun i s t => by rw [hP]; ring
  have hPm : ∀ i s t, s ≤ t → P i s ≤ P i t := fun i s t hst => by
    have := mul_nonneg (hs0 (c i)).le (sub_nonneg.2 hst)
    rw [← hPd] at this; linarith
  refine ⟨fun i t => φ (P i (l * t)) / l, fun _ i a _ b _ hab => ?_, fun i s t _ hst => ?_,
    fun y s hs => ?_⟩
  · exact div_le_div_of_nonneg_right
      (hmono _ _ (hPm i _ _ (mul_le_mul_of_nonneg_left hab hl0.le))) hl0.le
  · have h1 := hPm i _ _ (mul_le_mul_of_nonneg_left hst hl0.le)
    have h2 := hmono _ _ h1
    have h3 := hlip _ _ h1
    rw [hPd] at h3
    have h4 := mul_le_mul_of_nonneg_right (hu i) (sub_nonneg.2 hst)
    rw [one_mul, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.2 h2) hl0.le),
      div_le_iff₀ hl0]
    calc _ ≤ _ := h3
      _ = (1 / 2) ^ c i * (t - s) * l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 hl0.le
  · obtain ⟨x, hx, hφx⟩ := hsurj (l * y)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈l * s / τ⌉₊ := ⟨_, rfl⟩
    have n1 : l * s ≤ n * τ := by rw [← div_le_iff₀ hτ0, hn]; exact Nat.le_ceil _
    have n2 : n * τ < l * s + τ := by
      have : (n : ℝ) < l * s / τ + 1 := by
        rw [hn]; exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hl0.le hs) hτ0.le)
      have := mul_lt_mul_of_pos_right this hτ0
      rwa [add_mul, div_mul_cancel₀ _ hτ0.ne', one_mul] at this
    have hx' : (x : UnitAddCircle) ∉ {x : UnitAddCircle | ∀ j ∈ J,
        x + r j + ((-((1 / 2) ^ j * (((⟨n % m, Nat.mod_lt _ hm⟩ : Fin m) : ℕ) * τ)) : ℝ) :
          UnitAddCircle) ∈ missed (q j) ((q j : ℝ) * (1 / 2) ^ j * τ)} := fun h =>
      hx (by rw [hBad]; exact Set.mem_iUnion.2 ⟨_, h⟩)
    rw [Set.mem_ofPred_eq] at hx'
    push Not at hx'
    obtain ⟨j, hj, hjx⟩ := hx'
    rw [← hR j, ← AddCircle.coe_add, ← AddCircle.coe_add] at hjx
    obtain ⟨w, z, w0, w1, hw⟩ := of_not_missed hjx
    obtain ⟨N, hN⟩ := hper j hj
    have hsj := hs0 j
    have hqj := hqR j
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = n / m := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℕ, e = n % m := ⟨_, rfl⟩
    have hnm : (n : ℝ) = m * d + e := by
      rw [hd, he]; exact_mod_cast (Nat.div_add_mod n m).symm
    simp only at hw
    rw [← he] at hw
    obtain ⟨t1, ht1⟩ : ∃ t1 : ℝ, t1 = n * τ + w / (q j * (1 / 2) ^ j) := ⟨_, rfl⟩
    have hqs : (0 : ℝ) < q j * (1 / 2) ^ j := mul_pos hqj hsj
    have hw2 : q j * (1 / 2) ^ j * (w / (q j * (1 / 2) ^ j)) = w := mul_div_cancel₀ _ hqs.ne'
    have hw3 : 0 ≤ w / (q j * (1 / 2) ^ j) := div_nonneg w0 hqs.le
    have hw4 : w / (q j * (1 / 2) ^ j) ≤ τ := by rw [div_le_iff₀ hqs]; linarith
    -- the group visits `x` at the time `t1`
    have hvis : (q j : ℝ) * (x + R j - (1 / 2) ^ j * t1) = ((z - d * N : ℤ) : ℝ) := by
      push_cast
      rw [ht1, hnm]
      linear_combination hw - hw2 - (d : ℝ) * hN - (q j : ℝ) * (1 / 2) ^ j * d * hτm
    obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = z - d * N := ⟨_, rfl⟩
    rw [← hZ] at hvis
    have hqZ : (0 : ℤ) < q j := by exact_mod_cast hq j
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = Z % (q j : ℤ) :=
      ⟨(Z % (q j : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')⟩
    have haq : a < q j := by
      have := Int.emod_lt_of_pos Z hqZ
      rw [← ha] at this; exact_mod_cast this
    have hdiv : (a : ℤ) + (q j : ℤ) * (Z / (q j : ℤ)) = Z := by
      rw [ha]; exact Int.emod_add_mul_ediv _ _
    obtain ⟨b, hb⟩ : ∃ b : ℤ, b = Z / (q j : ℤ) := ⟨_, rfl⟩
    rw [← hb] at hdiv
    have hdivR : (a : ℝ) + q j * b = Z := by exact_mod_cast hdiv
    obtain ⟨i, hci, hii⟩ := hidx j hj a haq
    have hPx : P i t1 = x + ((-b : ℤ) : ℝ) := by
      rw [hP]
      simp only
      rw [hci, hii]
      push_cast
      have : (a : ℝ) / q j = x + R j - (1 / 2) ^ j * t1 - b := by
        rw [div_eq_iff hqj.ne']; linear_combination hdivR - hvis
      rw [this]; ring
    refine ⟨i, t1 / l, ?_, ?_, -b, ?_⟩
    · rw [le_div_iff₀ hl0, ht1]; linarith
    · have h1 : t1 / l ≤ s + 2 * τ / l := by
        rw [div_le_iff₀ hl0, add_mul, div_mul_cancel₀ _ hl0.ne', ht1]; linarith
      have h2 : 2 * τ / l ≤ 2 * τ / (1 - δ) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hlδ
      linarith
    · simp only
      rw [mul_div_cancel₀ _ hl0.ne', hPx, hshift, hφx]
      field_simp

end offsets

/-! ## 9. The classes of the robots, and the parameters -/

/-- **Rounding the speeds** ([Haeupler2019Optimal, p. 16, steps 1-4]): the speeds `u` of `k` robots, of sum `1`,
are rounded down to powers of two, each class is reduced to a power of two, and the slow robots and the
classes of small mass are dropped; at least `1/8` of the speed is left. -/
theorem classes_exist {k K : ℕ} (hK0 : 0 < K) (hK : 8 * k ≤ 2 ^ K) {u : ℕ → ℝ}
    (hu : ∀ i, 0 < u i) (hsum : ∑ i ∈ Finset.range k, u i = 1) :
    ∃ (c idx : Fin k → ℕ) (h : ℕ → ℕ) (J : Finset ℕ),
      (∀ i : Fin k, (1 / 2 : ℝ) ^ c i ≤ u i) ∧
      (∀ j ∈ J, ∀ a < 2 ^ h j, ∃ i, c i = j ∧ idx i = a) ∧
      (∀ j ∈ J, 1 / (16 * (K : ℝ)) ≤ ((2 ^ h j : ℕ) : ℝ) * (1 / 2) ^ j) ∧
      1 / 8 ≤ ∑ j ∈ J, ((2 ^ h j : ℕ) : ℝ) * (1 / 2) ^ j := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
  have hsumF : ∑ i : Fin k, u i = 1 := by rw [← hsum, Finset.sum_range]
  have hu1 : ∀ i : Fin k, u i ≤ 1 := fun i => by
    rw [← hsumF]
    exact Finset.single_le_sum (f := fun i : Fin k => u i) (fun i _ => (hu i).le)
      (Finset.mem_univ i)
  have hc : ∀ i : Fin k, ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ u i ∧ u i ≤ 2 * (1 / 2) ^ n := by
    intro i
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one (hu i) (hu1 i)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    refine ⟨n + 1, h1.le, ?_⟩
    rw [pow_succ]; linarith
  choose c hc1 hc2 using hc
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Finset (Fin k), G = fun j => Finset.univ.filter fun i => c i = j :=
    ⟨_, rfl⟩
  have hGm : ∀ i j, i ∈ G j ↔ c i = j := fun i j => by rw [hG]; simp
  have key : ∀ (i : Fin k) (j : ℕ) (hij : c i = j),
      (((G (c i)).equivFin ⟨i, (hGm i _).2 rfl⟩ : Fin _) : ℕ) =
        ((G j).equivFin ⟨i, (hGm i j).2 hij⟩ : Fin _) := by
    intro i j hij
    subst hij
    rfl
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℕ, h = fun j => Nat.log 2 (G j).card := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = (Finset.range K).filter fun j => (G j).card ≠ 0 ∧
      1 / (16 * (K : ℝ)) ≤ ((2 ^ h j : ℕ) : ℝ) * (1 / 2) ^ j := ⟨_, rfl⟩
  refine ⟨c, fun i => ((G (c i)).equivFin ⟨i, (hGm i _).2 rfl⟩ : ℕ), h, J, hc1, ?_, ?_, ?_⟩
  · intro j hj a ha
    rw [hJ, Finset.mem_filter] at hj
    have ha' : a < (G j).card := lt_of_lt_of_le ha (by
      rw [hh]; exact Nat.pow_log_le_self 2 hj.2.1)
    obtain ⟨i, hi⟩ : ∃ i, i = (G j).equivFin.symm ⟨a, ha'⟩ := ⟨_, rfl⟩
    have hij : c i = j := (hGm _ _).1 i.2
    refine ⟨i, hij, ?_⟩
    simp only
    rw [key i j hij]
    have : (⟨(i : Fin k), (hGm i j).2 hij⟩ : {x // x ∈ G j}) = i := rfl
    rw [this, hi, Equiv.apply_symm_apply]
  · intro j hj
    rw [hJ, Finset.mem_filter] at hj
    exact hj.2.2
  · -- the mass that is left
    have hs0 : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
    have a1 : 1 / 2 ≤ ∑ i : Fin k, (1 / 2 : ℝ) ^ c i := by
      have : ∑ i : Fin k, u i ≤ ∑ i : Fin k, 2 * (1 / 2 : ℝ) ^ c i :=
        Finset.sum_le_sum fun i _ => hc2 i
      rw [hsumF, ← Finset.mul_sum] at this
      linarith
    have a2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ c i < K), (1 / 2 : ℝ) ^ c i ≤ 1 / 8 := by
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ c i < K), (1 / 2 : ℝ) ^ K :=
            Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (not_lt.1 (Finset.mem_filter.1 hi).2)
        _ ≤ ∑ _i : Fin k, (1 / 2 : ℝ) ^ K :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => (hs0 K).le
        _ = k * (1 / 2 : ℝ) ^ K := by simp
        _ ≤ 1 / 8 := by
            have : (8 : ℝ) * k ≤ 2 ^ K := by exact_mod_cast hK
            rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            linarith
    have a3 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => c i < K), (1 / 2 : ℝ) ^ c i =
        ∑ j ∈ Finset.range K, ((G j).card : ℝ) * (1 / 2) ^ j := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.range K)
        (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : (Finset.univ.filter (fun i : Fin k => c i < K)).filter (fun i => c i = j) = G j := by
        ext i
        rw [hGm]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_range.1 hj, h⟩⟩
      rw [this, Finset.sum_congr rfl fun i hi => by rw [(hGm i j).1 hi], Finset.sum_const,
        nsmul_eq_mul]
    have a4 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun i => c i < K) (fun i => (1 / 2 : ℝ) ^ c i)
    have a5 : ∑ j ∈ Finset.range K, ((G j).card : ℝ) * (1 / 2) ^ j ≤
        ∑ j ∈ Finset.range K, (2 * (if j ∈ J then ((2 ^ h j : ℕ) : ℝ) * (1 / 2) ^ j else 0) +
          1 / (8 * (K : ℝ))) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hpos : (0 : ℝ) < 1 / (8 * (K : ℝ)) := by positivity
      by_cases h0 : (G j).card = 0
      · rw [h0, Nat.cast_zero, zero_mul]
        have : (0 : ℝ) ≤ if j ∈ J then ((2 ^ h j : ℕ) : ℝ) * (1 / 2) ^ j else 0 := by
          split_ifs
          · positivity
          · exact le_rfl
        linarith
      · have b1 : ((G j).card : ℝ) ≤ 2 * ((2 ^ h j : ℕ) : ℝ) := by
          have : (G j).card < 2 ^ (Nat.log 2 (G j).card + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) _
          have : (G j).card ≤ 2 * 2 ^ h j := by
            rw [hh]; simp only; rw [pow_succ] at this; omega
          exact_mod_cast this
        have b2 := mul_le_mul_of_nonneg_right b1 (hs0 j).le
        by_cases hjJ : j ∈ J
        · rw [ite_eq_left hjJ]; linarith
        · rw [ite_eq_right hjJ]
          have b3 : ((2 ^ h j : ℕ) : ℝ) * (1 / 2) ^ j < 1 / (16 * (K : ℝ)) := by
            by_contra hcon
            exact hjJ (by rw [hJ, Finset.mem_filter]; exact ⟨hj, h0, not_lt.1 hcon⟩)
          have b4 : 1 / (8 * (K : ℝ)) = 2 * (1 / (16 * (K : ℝ))) := by field_simp; norm_num
          rw [b4]; linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_filter] at a5
    have a6 : (Finset.range K).filter (fun j => j ∈ J) = J := by
      ext j
      rw [Finset.mem_filter]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [hJ, Finset.mem_filter] at h
      exact h.1
    rw [a6, show (K : ℝ) * (1 / (8 * (K : ℝ))) = 1 / 8 by field_simp] at a5
    rw [a3] at a4
    linarith

/-- **[Haeupler2019Optimal, Theorem 2.4]** for speeds of sum `1` on the circle of circumference `1`. -/
theorem haeupler_good : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ u : ℕ → ℝ, (∀ i, 0 < u i) →
    ∑ i ∈ Finset.range k, u i = 1 →
      ∃ p, Good True k 1 u (33 * Real.log (Real.logb 2 k)) p := by
  have hlim : Filter.Tendsto (fun k : ℕ => Real.log (Real.logb 2 (k : ℝ))) Filter.atTop
      Filter.atTop :=
    Real.tendsto_log_atTop.comp ((Real.tendsto_logb_atTop one_lt_two).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 (hlim.eventually_ge_atTop 264)
  refine ⟨max 1 k₁, le_max_left _ _, fun k hk u hu hsum => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hX := hk₁ k (le_trans (le_max_right _ _) hk)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.logb 2 k := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = Real.log ℓ := ⟨_, rfl⟩
  rw [← hℓ, ← hXd] at hX ⊢
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hℓ0 : 0 < ℓ := by
    have h0 : 0 ≤ ℓ := by rw [hℓ]; exact Real.logb_nonneg one_lt_two hkR
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [hXd, ← h, Real.log_zero] at hX; norm_num at hX
  have hXℓ : X ≤ ℓ := by rw [hXd]; exact (Real.log_le_sub_one_of_pos hℓ0).trans (by linarith)
  have hexp : Real.exp (-X) = 1 / ℓ := by rw [hXd, Real.exp_neg, Real.exp_log hℓ0, one_div]
  obtain ⟨K, hKd⟩ : ∃ K : ℕ, K = Nat.log 2 k + 4 := ⟨_, rfl⟩
  have hK0 : 0 < K := by omega
  have hK8 : 8 * k ≤ 2 ^ K := by
    have : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have e : 2 ^ K = 8 * 2 ^ (Nat.log 2 k + 1) := by rw [hKd]; ring
    omega
  have hKup : (K : ℝ) ≤ 2 * ℓ := by
    have : ((Nat.log 2 k : ℕ) : ℝ) ≤ ℓ := by rw [hℓ]; exact_mod_cast Real.natLog_le_logb k 2
    rw [hKd]; push_cast; linarith
  have hKlow : ℓ ≤ K := by
    have h1 : (k : ℝ) ≤ 2 ^ (Nat.log 2 k + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) k).le
    have h2 : ℓ ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
      rw [hℓ, Real.logb_le_iff_le_rpow one_lt_two (by linarith), Real.rpow_natCast]
      exact h1
    rw [hKd]; push_cast at h2 ⊢; linarith
  obtain ⟨c, idx, h, J, c1, c2, c3, c4⟩ := classes_exist hK0 hK8 hu hsum
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = Nat.log 2 (16 * K) + 1 := ⟨_, rfl⟩
  have hE1 : 16 * K < 2 ^ E := by rw [hE]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hE2 : 2 ^ E ≤ 32 * K := by
    have : 2 ^ Nat.log 2 (16 * K) ≤ 16 * K := Nat.pow_log_le_self 2 (by omega)
    rw [hE, pow_succ]; omega
  have hE1R : 16 * (K : ℝ) < ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hE1
  have hE2R : ((2 ^ E : ℕ) : ℝ) ≤ 32 * K := by exact_mod_cast hE2
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
  have hX0 : 0 < X := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊((2 ^ E : ℕ) : ℝ) / (8 * X)⌋₊ := ⟨_, rfl⟩
  have m1 : (m : ℝ) * (8 * X) ≤ ((2 ^ E : ℕ) : ℝ) := by
    rw [← le_div_iff₀ (by positivity), hm]; exact Nat.floor_le (by positivity)
  have m2 : ((2 ^ E : ℕ) : ℝ) < (m + 1) * (8 * X) := by
    rw [← div_lt_iff₀ (by positivity), hm]; exact Nat.lt_floor_add_one _
  have m0 : 1 ≤ m := by
    rw [hm]; apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    push_cast at hE1R ⊢
    linarith
  have mR : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have mpos : (0 : ℝ) < m := by linarith
  have t1 : 8 * X ≤ ((2 ^ E : ℕ) : ℝ) / m := by rw [le_div_iff₀ mpos]; linarith
  have t2 : ((2 ^ E : ℕ) : ℝ) / m ≤ 16 * X := by
    rw [div_le_iff₀ mpos]; nlinarith
  have hper : ∀ j ∈ J, ∃ n : ℕ, ((2 ^ h j : ℕ) : ℝ) * (1 / 2) ^ j * ((2 ^ E : ℕ) : ℝ) = n := by
    intro j hj
    have h1 := c3 j hj
    have h2 : j ≤ h j + E := by
      by_contra hcon
      have h3 : ((2 ^ h j : ℕ) : ℝ) * (1 / 2) ^ j * ((2 ^ E : ℕ) : ℝ) ≤ 1 := by
        push_cast
        rw [one_div, inv_pow, mul_right_comm, ← pow_add, ← div_eq_mul_inv,
          div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : 1 < ((2 ^ h j : ℕ) : ℝ) * (1 / 2) ^ j * ((2 ^ E : ℕ) : ℝ) := by
        calc (1 : ℝ) = 1 / (16 * (K : ℝ)) * (16 * K) := by field_simp
          _ < 1 / (16 * (K : ℝ)) * ((2 ^ E : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_left hE1R (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    refine ⟨2 ^ (h j + E - j), ?_⟩
    have e : (2 : ℝ) ^ (h j + E) = 2 ^ (h j + E - j) * 2 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel h2]
    push_cast
    rw [one_div, inv_pow, mul_right_comm, ← pow_add, e, mul_assoc,
      mul_inv_cancel₀ (by positivity), mul_one]
  have hbad : Real.exp (-(((2 ^ E : ℕ) : ℝ) / m * (1 / 8))) * m ≤ 1 / 33 := by
    have h1 : Real.exp (-(((2 ^ E : ℕ) : ℝ) / m * (1 / 8))) ≤ 1 / ℓ := by
      rw [← hexp, Real.exp_le_exp]; linarith
    calc _ ≤ 1 / ℓ * (m : ℝ) := mul_le_mul_of_nonneg_right h1 mpos.le
      _ ≤ 1 / 33 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hℓ0]
        have h2 : (m : ℝ) * (8 * X) ≤ 64 * ℓ := by linarith
        have h3 : (m : ℝ) * (8 * 264) ≤ m * (8 * X) :=
          mul_le_mul_of_nonneg_left (by linarith) mpos.le
        linarith
  obtain ⟨p, hp⟩ := circle_schedule (M := 1 / 8) (δ := 1 / 33) (T := 2 ^ E) (m := m)
    (q := fun j => 2 ^ h j) (by omega) (by positivity) c1 (fun j => by positivity) c2 hper c4
    (by norm_num) hbad
  refine ⟨p, hp.1, hp.2.1, fun y s hs => ?_⟩
  obtain ⟨i, t, h1, h2, h3⟩ := hp.2.2 y s hs
  refine ⟨i, t, h1, h2.trans ?_, h3⟩
  have : 2 * (((2 ^ E : ℕ) : ℝ) / m) / (1 - 1 / 33) ≤ 33 * X := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

/-- **[Haeupler2019Optimal, Theorem 2.4, p. 6]** over a model: for every large enough team size `k`, `k`
robots of any speeds `v_i` patrol every circle within the idle time `33 ln(log₂ k) L / Σ v_i`, that is
a circle of length `Σ v_i / (33 ln log₂ k)` with idle time `1`. -/
def Haeupler2019OptimalTheorem24 (M : Model) : Prop :=
  ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
    (fun _ => True)
    (fun w => 33 * Real.log (Real.logb 2 (M.team w)) * (M.realParam .fenceLength w /
      ∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w))

/-- **[Haeupler2019Optimal, Theorem 2.4]**, PROVED at the generated model. -/
theorem haeupler2019Optimal_theorem24 : Haeupler2019OptimalTheorem24 model_circle := by
  obtain ⟨k₀, h1, h⟩ := haeupler_good
  refine ⟨k₀, h1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans h1 hk
  refine claim_circle hk1 (fun L spd => 33 * Real.log (Real.logb 2 k) /
    ((∑ i ∈ Finset.range k, spd i) / L)) ?_ ?_ ?_
  · intro w hwk hpos _ hL
    have hS : 0 < ∑ i ∈ Finset.range k, w.1.speeds i :=
      Finset.sum_pos (fun i _ => hpos i) ⟨0, Finset.mem_range.2 hk1⟩
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∑ i ∈ Finset.range k, w.1.speeds i := ⟨_, rfl⟩
    rw [← hV] at hS
    obtain ⟨p, hp⟩ := h k hk (fun i => w.1.speeds i / V) (fun i => div_pos (hpos i) hS) (by
      rw [← Finset.sum_div, ← hV, div_self hS.ne'])
    refine ⟨⟨fun i t => p i (V / w.1.len * t), ?_⟩, ?_⟩
    · rw [← hV]
      exact hp.scale hL (div_pos hS hL) fun i _ => le_of_eq (by field_simp)
    · change 33 * Real.log (Real.logb 2 k) / ((∑ i ∈ Finset.range k, w.1.speeds i) / w.1.len) ≤
        33 * Real.log (Real.logb 2 (w.1.k : ℝ)) *
          (w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i)
      rw [hwk, div_div_eq_mul_div, mul_div_assoc]
  · intro w _ _ hL
    change 0 ≤ 33 * Real.log (Real.logb 2 (w.1.k : ℝ)) *
      (w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i)
    rw [hL]; simp
  · exact ⟨⟨worldOf k 1 (fun i => 1 / ((i : ℝ) + 1)),
      worldOf_wellFormed (Or.inl rfl) hk1 zero_le_one harmonicSpeeds_pos⟩, rfl, trivial⟩

/-! ## The survey's rows, with the bounds of the sources since 26 Dec 2026 -/

/-- The survey's row [Dumitrescu2014Fence], Theorem 1. -/
theorem obligation_Dumitrescu2014Fence_circle_1 :
    Claims.patrolling.obligation_Dumitrescu2014Fence_circle_1 model_circle
      model_circle_assumptions :=
  dumitrescu2014Fence_theorem1

/-- The survey's row [Kawamura2020Simple], Theorem 10. -/
theorem obligation_Kawamura2020Simple_circle_2 :
    Claims.patrolling.obligation_Kawamura2020Simple_circle_2 model_circle
      model_circle_assumptions :=
  kawamura2020Simple_theorem10

/-- The survey's row [Haeupler2019Optimal], Theorem 2.4. -/
theorem obligation_Haeupler2019Optimal_circle_3 :
    Claims.patrolling.obligation_Haeupler2019Optimal_circle_3 model_circle
      model_circle_assumptions :=
  haeupler2019Optimal_theorem24

/-- The survey's row [Czyzowicz2011Patrolling], Theorem 5. -/
theorem obligation_Czyzowicz2011Patrolling_circle_two_way_0 :
    Claims.patrolling.obligation_Czyzowicz2011Patrolling_circle_two_way_0 model_circle_two_way
      model_circle_two_way_assumptions :=
  czyzowicz2011Patrolling_theorem5

/-- The survey's row [Dumitrescu2014Fence], Proposition 1 for `k ≥ 5`. -/
theorem obligation_Dumitrescu2014Fence_circle_two_way_1 :
    Claims.patrolling.obligation_Dumitrescu2014Fence_circle_two_way_1 model_circle_two_way
      model_circle_two_way_assumptions :=
  dumitrescu2014Fence_proposition1

end MobilityMatters.Survey.Patrolling.CircleBounds
