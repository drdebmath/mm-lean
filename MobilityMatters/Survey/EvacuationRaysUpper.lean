module

public import MobilityMatters.Survey.EvacuationLine

@[expose] public section

/-!
# The existing rays trajectory has upper bound three

Only `EvacuationLine.raysPos` is used; no replacement trajectory is introduced.
There are exactly `m` robots on `m` rays. Junctions retain their ray labels:
`junctionOn i` and `junctionOn j` have distance zero, not necessarily equal
representations. The switch of ray just after time `2*d` therefore respects the
star pseudo-metric speed bound.

Physicality and causality hold for ALL exits, including radius zero, and the
history comparison includes negative real times (using `max t 0`). The arrival
claims concern legal exits of radius at least one. In particular they do not
assert permanent occupancy: the existing `raysRadius` grows again after `3*d`.

The source wrapper explicitly requires `2 ≤ m`. This team precondition does not
follow from the four entries in `assumptions_rays_junction`. Exact cost below
means the witness's real model cost, not a lower bound or an optimality proof.

This is the existing source trajectory, with its physicality and numerical
bound proved explicitly. Verification and source scope are recorded separately.
-/

namespace MobilityMatters.Survey.EvacuationLine.RaysUpper

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Formalization

variable {m : ℕ}

/-- The labelled junctions are at distance zero in the existing pseudo-metric. -/
theorem junctions_dist_zero (i j : Fin m) :
    dist (junctionOn i) (junctionOn j) = 0 := by
  change starDist (junctionOn i) (junctionOn j) = 0
  simp [starDist, junctionOn]

/-- The exit-independent initial history, also at negative real times. -/
theorem rays_initial (e : StarPoint m) (i : Fin m) (t : ℝ)
    (h : max t 0 ≤ (e.2 : ℝ)) :
    raysPos e i t = (i, ⟨max t 0, le_max_right t 0⟩) := by
  apply Prod.ext
  · simp [raysPos, raysRay, h]
  · apply Subtype.ext
    simp [raysPos, raysRadius, h]

/-- Each robot starts at its own labelled representation of the junction. -/
theorem rays_zero (e : StarPoint m) (i : Fin m) :
    raysPos e i 0 = junctionOn i := by
  apply Prod.ext
  · change raysRay e i 0 = i
    simp [raysRay, NNReal.coe_nonneg e.2]
  · apply Subtype.ext
    change raysRadius e i 0 = 0
    simp [raysRadius, NNReal.coe_nonneg e.2]

/-- In particular every robot is at distance zero from every junction label. -/
theorem rays_origin_dist (e : StarPoint m) (i j : Fin m) :
    dist (raysPos e i 0) (junctionOn j) = 0 := by
  rw [rays_zero]
  exact junctions_dist_zero i j

/-- A useful expansion on the time domain of `SpeedBounded`. It deliberately
retains the unbounded late part of the original radius function. -/
theorem raysRadius_of_nonneg (e : StarPoint m) (i : Fin m) (t : ℝ)
    (ht : 0 ≤ t) :
    raysRadius e i t =
      if t ≤ (e.2 : ℝ) then t
      else if i = e.1 then (e.2 : ℝ) else |2 * (e.2 : ℝ) - t| := by
  dsimp only [raysRadius]
  rw [max_eq_left ht]
  by_cases htime : t ≤ (e.2 : ℝ)
  · simp only [ite_eq_left htime]
  · by_cases hi : i = e.1
    · simp only [ite_eq_right htime, ite_eq_left hi]
    · simp only [ite_eq_right htime, ite_eq_right hi]
      rw [abs_of_nonneg (by linarith : 0 ≤ t - (e.2 : ℝ))]
      congr 1
      ring

/-- At the crossing time itself the robot still has its original ray label;
only after that time does its label change to the exit ray. -/
theorem raysRay_of_nonneg (e : StarPoint m) (i : Fin m) (t : ℝ)
    (ht : 0 ≤ t) :
    raysRay e i t =
      if i = e.1 then i else if t ≤ 2 * (e.2 : ℝ) then i else e.1 := by
  have hd : 0 ≤ (e.2 : ℝ) := NNReal.coe_nonneg e.2
  by_cases hi : i = e.1
  · subst i
    simp [raysRay, max_eq_left ht]
  · by_cases htime : t ≤ (e.2 : ℝ)
    · have htwo : t ≤ 2 * (e.2 : ℝ) := by linarith
      simp [raysRay, max_eq_left ht, hi, htime, htwo]
    · simp [raysRay, max_eq_left ht, hi, htime]

/-- A returning robot is exactly at its own labelled junction at `2*d`.
This includes `d = 0`; it does not identify different junction labels. -/
theorem rays_crossing (e : StarPoint m) (i : Fin m) (hi : i ≠ e.1) :
    raysPos e i (2 * (e.2 : ℝ)) = junctionOn i := by
  have hd : 0 ≤ (e.2 : ℝ) := NNReal.coe_nonneg e.2
  have ht : 0 ≤ 2 * (e.2 : ℝ) := by linarith
  apply Prod.ext
  · change raysRay e i (2 * (e.2 : ℝ)) = i
    rw [raysRay_of_nonneg e i _ ht]
    simp only [ite_eq_right hi, le_refl, ite_true]
  · apply Subtype.ext
    change raysRadius e i (2 * (e.2 : ℝ)) = 0
    rw [raysRadius_of_nonneg e i _ ht]
    by_cases h : 2 * (e.2 : ℝ) ≤ (e.2 : ℝ)
    · simp only [ite_eq_left h]
      linarith
    · simp only [ite_eq_right h, ite_eq_right hi, sub_self, abs_zero]

private theorem abs_two_sub (d t : ℝ) :
    |2 * d - t| = if t ≤ 2 * d then 2 * d - t else t - 2 * d := by
  split_ifs with h
  · exact abs_of_nonneg (by linarith)
  · rw [abs_of_neg (by linarith : 2 * d - t < 0)]
    ring

/-- Unit speed in the star pseudo-metric, including intervals which cross the
junction at `2*d`, and including all nonnegative real (not just integer) times. -/
theorem rays_speed (e : StarPoint m) (i : Fin m) :
    SpeedBounded 1 (raysPos e i) := by
  intro s t hs hst
  have ht : 0 ≤ t := le_trans hs hst
  have hd : 0 ≤ (e.2 : ℝ) := NNReal.coe_nonneg e.2
  change (if raysRay e i s = raysRay e i t then
      |raysRadius e i s - raysRadius e i t| else
      raysRadius e i s + raysRadius e i t) ≤ 1 * (t - s)
  simp only [one_mul,
    raysRay_of_nonneg e i s hs, raysRay_of_nonneg e i t ht,
    raysRadius_of_nonneg e i s hs, raysRadius_of_nonneg e i t ht,
    abs_two_sub]
  by_cases hi : i = e.1 <;>
    by_cases hsd : s ≤ (e.2 : ℝ) <;>
    by_cases htd : t ≤ (e.2 : ℝ) <;>
    by_cases hs2 : s ≤ 2 * (e.2 : ℝ) <;>
    by_cases ht2 : t ≤ 2 * (e.2 : ℝ)
  all_goals
    simp [hi, hsd, htd, hs2, ht2, eq_comm]
  all_goals
    first
    | linarith
    | (rw [abs_le]; constructor <;> linarith)

/-- The robot assigned to the exit ray discovers it at time equal to its
radius. This also holds at radius zero, with the correct junction label. -/
theorem rays_discovery (e : StarPoint m) :
    raysPos e e.1 (e.2 : ℝ) = e := by
  have hd : 0 ≤ (e.2 : ℝ) := NNReal.coe_nonneg e.2
  apply Prod.ext
  · simp [raysPos, raysRay]
  · apply Subtype.ext
    simp [raysPos, raysRadius]

/-- No restriction to legal exits is made here. For negative history times,
`max s 0` rather than `s` gives the common initial history. -/
theorem rays_causal : Causal (@raysPos m) := by
  intro e e' t he he' i s hst
  have hd : 0 ≤ (e.2 : ℝ) := NNReal.coe_nonneg e.2
  have hd' : 0 ≤ (e'.2 : ℝ) := NNReal.coe_nonneg e'.2
  have ht : t < (e.2 : ℝ) := by
    by_contra h
    exact he ⟨e.1, (e.2 : ℝ), hd, le_of_not_gt h, rays_discovery e⟩
  have ht' : t < (e'.2 : ℝ) := by
    by_contra h
    exact he' ⟨e'.1, (e'.2 : ℝ), hd', le_of_not_gt h, rays_discovery e'⟩
  have hs : max s 0 ≤ (e.2 : ℝ) :=
    max_le (le_of_lt (lt_of_le_of_lt hst ht)) hd
  have hs' : max s 0 ≤ (e'.2 : ℝ) :=
    max_le (le_of_lt (lt_of_le_of_lt hst ht')) hd'
  rw [rays_initial e i s hs, rays_initial e' i s hs']

/-- Physicality uses the existing labelled-origin specification. -/
theorem rays_physical : RaysPhysical (@raysPos m) :=
  ⟨rays_zero, fun e i => rays_speed e i, rays_causal⟩

theorem rays_wireless : WirelessComm (@raysPos m) := rays_causal

/-- The ratio-three wireless strategy consists of the existing trajectories. -/
noncomputable def upper3 (m : ℕ) : RaysWirelessStrategy m where
  γ := raysPos
  T := 3
  physical := rays_physical
  comm := rays_wireless

/-- All robots are simultaneously at the exit at `3*d` for a legal radius.
This is arrival, not a statement about remaining there after that time. -/
theorem rays_all_at_three (e : StarPoint m) (hd : 1 ≤ (e.2 : ℝ))
    (i : Fin m) : raysPos e i (3 * (e.2 : ℝ)) = e := by
  have hd0 : 0 ≤ (e.2 : ℝ) := NNReal.coe_nonneg e.2
  have ht : 0 ≤ 3 * (e.2 : ℝ) := by linarith
  have hafter : ¬3 * (e.2 : ℝ) ≤ (e.2 : ℝ) := by linarith
  have hafter2 : ¬3 * (e.2 : ℝ) ≤ 2 * (e.2 : ℝ) := by linarith
  apply Prod.ext
  · change raysRay e i (3 * (e.2 : ℝ)) = e.1
    rw [raysRay_of_nonneg e i _ ht]
    by_cases hi : i = e.1
    · simpa only [ite_eq_left hi] using hi
    · simp only [ite_eq_right hi, ite_eq_right hafter2]
  · apply Subtype.ext
    change raysRadius e i (3 * (e.2 : ℝ)) = (e.2 : ℝ)
    rw [raysRadius_of_nonneg e i _ ht]
    by_cases hi : i = e.1
    · simp only [ite_eq_right hafter, ite_eq_left hi]
    · simp only [ite_eq_right hafter, ite_eq_right hi]
      rw [show 2 * (e.2 : ℝ) - 3 * (e.2 : ℝ) = -(e.2 : ℝ) by ring,
        abs_neg, abs_of_nonneg hd0]

/-- `GoalAll` with an explicit common arrival-time witness for every robot. -/
theorem rays_goal (e : StarPoint m) (hd : 1 ≤ (e.2 : ℝ)) :
    GoalAll raysPos 3 (e.2 : ℝ) e := by
  intro i
  exact ⟨3 * (e.2 : ℝ), by linarith, le_rfl, rays_all_at_three e hd i⟩

/-- The model cost is exactly the real number three, not merely its ceiling. -/
theorem upper3_cost (m : ℕ) (w : RaysInstance m) :
    (model_rays_junction m).cost (upper3 m) w = (3 : ℝ) := rfl

/-- One strategy solves every admitted world with exact real model cost three.
The source team precondition is explicit, not inferred from the assumptions. -/
theorem upper3_real_exact (m : ℕ) (_hm : 2 ≤ m) :
    RClaim (model_rays_junction m) Bound.finite Bound.finite Bound.finite
      (RBound.exact 3) := by
  refine ⟨upper3 m, trivial, trivial, trivial, ?_, ⟨(⟨(⟨0, by omega⟩, 1), _hm, by simp⟩ : RaysInstance m), trivial⟩, ?_⟩
  · intro w
    exact upper3_cost m w
  · intro w _
    exact rays_goal w.val w.property.2

/-- The natural-time `Claim` is also available, but is not a substitute for the
real-cost assertion above. -/
theorem upper3_claim (m : ℕ) (_hm : 2 ≤ m) :
    Claim (model_rays_junction m) Bound.finite Bound.finite Bound.finite
      (Bound.exact 3) := by
  refine ⟨upper3 m, trivial, trivial, trivial, TimeHolds.of_holds ?_ (fun _ => trivial),
    ⟨(⟨(⟨0, by omega⟩, 1), _hm, by simp⟩ : RaysInstance m), trivial⟩, ?_⟩
  · intro w
    change Nat.ceil (3 : ℝ) = 3
    norm_num
  · intro w _
    exact rays_goal w.val w.property.2

/-- [Brandt2020Rays], Observation 1, on the hand-written per-`m` model: the real cost is at
most three.  Retired as a row proof (hub task 228, ruling of 20 Nov 2026, option (A)): the generated rays rows
are restated (deadline `raysBound(m)·d`, upper on the slice `m = k`, lower on `k ≤ m`), and this
per-`m` hand-written model leaves `realParam` at `0` and fixes the team at `m`, so it cannot carry
them.  Kept as a remark on the hand-written model; it claims no generated row. -/
theorem Brandt2020Rays_rays_junction_0_perM (m : ℕ) (hm : 2 ≤ m) :
    RClaim (model_rays_junction m) Bound.finite Bound.finite Bound.finite
      (RBound.atMost 3) := by
  obtain ⟨A, ha, hc, hb, ht, hsol⟩ := upper3_real_exact m hm
  exact ⟨A, ha, hc, hb, RBound.exact_atMost ht, hsol⟩

end MobilityMatters.Survey.EvacuationLine.RaysUpper
