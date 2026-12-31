module

public import MobilityMatters.Survey.PatternFormation.BoseFat.ProtocolTwo
public import MobilityMatters.Survey.PatternFormation.Shared.DistSqCoordinates
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# [Bose2020Fat] Phase 1 repaired: the two sight facts

Hub task 6926 (obligations 1 and 2 of the design 6920).  **These are facts about our own repaired
program `BoseFat/ProtocolTwo`, not printed statements of the paper**; no survey row is booked here.
The sight relation is `SeesFatBoundary` (closed unit discs block): some segment between the two
boundary circles misses the disc of every third robot.

*Argument* (first blocker).  The observer aims from its extreme point on the side `d` at a point of
the disc of a wanted robot.  The first disc that the segment meets belongs to a wanted robot,
because the discs of the other robots do not reach the part of the plane that the segment crosses.
The first point may lie on two tangent discs; it is then the midpoint of two centres, and only
finitely many aims pass through such a midpoint, so another aim avoids them all.

| Source | Lean declarations | Status |
| --- | --- | --- |
| first blocker argument (ours) | `sees_first_blocker` | PROVED (hypotheses in the statement: `FatConfig`; a wanted robot `j` whose disc meets the aim line at offset `X > 1`; every robot that is not wanted has offset at most `0` or more than `X + 1`) |
| obligation 1 of design 6920 (ours; used for the repair of Bose2020Fat Algorithms 1, 2, pp. 4-5, and Thms 3-5, pp. 11-13) | `seesSomeLeft : SeesSomeLeft` | PROVED (no hypothesis beyond those in `SeesSomeLeft`: `FatConfig`, some robot strictly to the left) |
| obligation 2 of design 6920 (ours; used for the repaired line 5 of Bose2020Fat Algorithm 1, p. 4, and Thms 4, 5, pp. 11-13) | `seesNearRight : SeesNearRight` | PROVED (no hypothesis beyond those in `SeesNearRight`: `FatConfig`, `2 < G`, first batch `{a, b}`, some robot at distance less than `G` to its right) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

private theorem dist_le_one {x y : P} : dist x y ≤ 1 ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1 := by
  rw [← Shared.dist_sq_coordinates]
  exact ⟨fun h => by nlinarith [dist_nonneg (x := x) (y := y)], fun h => by
    nlinarith [dist_nonneg (x := x) (y := y)]⟩

/-- A point of two unit discs whose centres are at distance at least `2` is their midpoint. -/
private theorem eq_mid {p a b : P} (hab : 2 ≤ dist a b) (ha : dist p a ≤ 1) (hb : dist p b ≤ 1) :
    p 0 = (a 0 + b 0) / 2 ∧ p 1 = (a 1 + b 1) / 2 := by
  have h : 4 ≤ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by rw [← Shared.dist_sq_coordinates]; nlinarith
  rw [dist_le_one] at ha hb
  have e : (2 * p 0 - a 0 - b 0) ^ 2 + (2 * p 1 - a 1 - b 1) ^ 2 ≤ 0 := by nlinarith
  have e0 : 2 * p 0 - a 0 - b 0 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith [sq_nonneg (2 * p 1 - a 1 - b 1)])
      (sq_nonneg _))
  have e1 : 2 * p 1 - a 1 - b 1 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith [sq_nonneg (2 * p 0 - a 0 - b 0)])
      (sq_nonneg _))
  constructor <;> linarith

/-- **First blocker.**  `K` marks the wanted robots; offsets are horizontal, measured from `i`
towards the side `d`.  If the disc of some wanted `j` meets the line at offset `X > 1` in more than
a point, and every robot that is not wanted has offset at most `0` or more than `X + 1`, then `i`
sees a wanted robot. -/
theorem sees_first_blocker {n : ℕ} {c : Config n} (hc : FatConfig c) {i j : Fin n} {d X : ℝ}
    (hd : d = 1 ∨ d = -1) (K : Fin n → Prop) (hX : 1 < X) (hji : j ≠ i)
    (hj : |d * (c j 1 - c i 1) - X| < 1)
    (hK : ∀ l, l ≠ i → ¬ K l → d * (c l 1 - c i 1) ≤ 0 ∨ X + 1 < d * (c l 1 - c i 1)) :
    ∃ m, K m ∧ SeesFatBoundary c i m := by
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  -- squared distances with the offset towards `d`
  have hoff : ∀ (o z : ℝ), (c i 1 + d * o - z) ^ 2 = (o - d * (z - c i 1)) ^ 2 := fun o z => by
    rcases hd with rfl | rfl <;> ring
  have hsep : ∀ l, l ≠ i → 4 ≤ (c l 0 - c i 0) ^ 2 + (d * (c l 1 - c i 1)) ^ 2 := fun l hl => by
    have h1 := hc l i hl
    have h2 := Shared.dist_sq_coordinates (c l) (c i)
    have h3 : (d * (c l 1 - c i 1)) ^ 2 = (c l 1 - c i 1) ^ 2 := by
      rcases hd with rfl | rfl <;> ring
    rw [h3]; nlinarith
  set D := c j 0 - c i 0 with hD
  -- the path from the extreme point of `i`, for the aim `τ`
  let f : ℝ → ℝ → P := fun τ t => pt2 (c i 0 + t * (D + τ)) (c i 1 + d * (1 + t * (X - 1)))
  have f0 : ∀ τ t, f τ t 0 = c i 0 + t * (D + τ) := fun _ _ => rfl
  have f1 : ∀ τ t, f τ t 1 = c i 1 + d * (1 + t * (X - 1)) := fun _ _ => rfl
  have hfd : ∀ τ t l, dist (f τ t) (c l) ≤ 1 ↔
      (c i 0 + t * (D + τ) - c l 0) ^ 2 + (1 + t * (X - 1) - d * (c l 1 - c i 1)) ^ 2 ≤ 1 :=
    fun τ t l => by rw [dist_le_one, f0, f1, hoff]
  have hsi : ∀ τ, f τ 0 ∈ Metric.sphere (c i) 1 := fun τ => by
    have h := Shared.dist_sq_coordinates (f τ 0) (c i)
    rw [f0, f1, hoff] at h
    have : dist (f τ 0) (c i) ^ 2 = 1 := by rw [h]; ring
    rw [Metric.mem_sphere]
    nlinarith [dist_nonneg (x := f τ 0) (y := c i)]
  by_cases hA : ∃ l, l ≠ i ∧ dist (f 0 0) (c l) ≤ 1
  · -- a disc touches the extreme point of `i`
    have hkey : ∀ l, l ≠ i → dist (f 0 0) (c l) ≤ 1 →
        c l 0 = c i 0 ∧ d * (c l 1 - c i 1) = 2 := fun l hl h => by
      have h1 := (hfd 0 0 l).1 h
      have h2 := hsep l hl
      set w := d * (c l 1 - c i 1)
      have hw : 2 ≤ w := by nlinarith
      have hw2 : w = 2 := by nlinarith [sq_nonneg (c i 0 - c l 0)]
      refine ⟨?_, hw2⟩
      rw [hw2] at h1
      have : (c i 0 - c l 0) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have := pow_eq_zero_iff two_ne_zero |>.1 this
      linarith
    obtain ⟨l, hl, hle⟩ := hA
    obtain ⟨hl0, hl1⟩ := hkey l hl hle
    refine ⟨l, ?_, f 0 0, hsi 0, f 0 0, ?_, fun m hmi hml => ?_⟩
    · by_contra hn
      rcases hK l hl hn with h | h <;> linarith
    · have h := Shared.dist_sq_coordinates (f 0 0) (c l)
      rw [f0, f1, hoff, hl0, hl1] at h
      have : dist (f 0 0) (c l) ^ 2 = 1 := by rw [h]; ring
      rw [Metric.mem_sphere]
      nlinarith [dist_nonneg (x := f 0 0) (y := c l)]
    · refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro x ⟨hx, hxm⟩
      rw [segment_same, Set.mem_singleton_iff] at hx
      subst hx
      obtain ⟨hm0, hm1⟩ := hkey m hmi (Metric.mem_closedBall.1 hxm)
      have he : c m = c l := ext2 (by rw [hm0, hl0]) (by
        have : d * (d * (c m 1 - c i 1)) = d * (d * (c l 1 - c i 1)) := by rw [hm1, hl1]
        rw [← mul_assoc, ← mul_assoc, hd2] at this; linarith)
      have := hc m l hml
      rw [he, dist_self] at this
      norm_num at this
  · push Not at hA
    -- an aim that avoids all midpoints
    set δ := 1 - |d * (c j 1 - c i 1) - X| with hδ
    have hδ0 : 0 < δ := by linarith
    let β : Fin n × Fin n → ℝ := fun q => ((c q.1 0 + c q.2 0) / 2 - c i 0) /
      ((d * ((c q.1 1 + c q.2 1) / 2 - c i 1) - 1) / (X - 1)) - D
    obtain ⟨τ, ⟨hτ0, hτ1⟩, hτ⟩ :=
      (Set.Icc_infinite hδ0).exists_notMem_finite (Set.finite_range β)
    have hz : ∀ l, l ≠ i → 1 < dist (f τ 0) (c l) := fun l hl => by
      have e : f τ 0 = f 0 0 := ext2 (by rw [f0, f0]; ring) (by rw [f1, f1])
      rw [e]; exact hA l hl
    have hcont : Continuous (f τ) := by
      have : f τ = fun t => f τ 0 + t • pt2 (D + τ) (d * (X - 1)) := by
        funext t
        refine ext2 ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, f0, smul_eq_mul]; simp [pt2]
        · simp only [PiLp.add_apply, PiLp.smul_apply, f1, smul_eq_mul]; simp [pt2]; ring
      rw [this]; fun_prop
    -- the first time the path meets a disc
    let T : Set ℝ := Set.Icc 0 1 ∩ ⋃ l : {l : Fin n // l ≠ i}, {t | dist (f τ t) (c l) ≤ 1}
    have hTc : IsCompact T := isCompact_Icc.inter_right
      (isClosed_iUnion_of_finite fun l => isClosed_le (hcont.dist continuous_const) continuous_const)
    have hT1 : (1 : ℝ) ∈ T := by
      refine ⟨⟨zero_le_one, le_rfl⟩, Set.mem_iUnion.2 ⟨⟨j, hji⟩, (hfd τ 1 j).2 ?_⟩⟩
      have e1 : c i 0 + 1 * (D + τ) - c j 0 = τ := by rw [hD]; ring
      have e2 : (1 + 1 * (X - 1) - d * (c j 1 - c i 1)) ^ 2 = (1 - δ) ^ 2 := by
        rw [hδ, sub_sub_cancel, sq_abs]; ring
      have hδ1 : δ ≤ 1 := by rw [hδ]; linarith [abs_nonneg (d * (c j 1 - c i 1) - X)]
      rw [e1, e2]; nlinarith
    obtain ⟨t, ⟨⟨ht0, ht1⟩, htU⟩, hmin⟩ := hTc.exists_isLeast ⟨1, hT1⟩
    obtain ⟨⟨m, hmi⟩, hm⟩ := Set.mem_iUnion.1 htU
    replace hm : dist (f τ t) (c m) ≤ 1 := hm
    have hT : ∀ r l, 0 ≤ r → r ≤ t → l ≠ i → dist (f τ r) (c l) ≤ 1 → r = t :=
      fun r l h0 h1 hl h => le_antisymm h1
        (hmin ⟨⟨h0, h1.trans ht1⟩, Set.mem_iUnion.2 ⟨⟨l, hl⟩, h⟩⟩)
    have htpos : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hm; exact absurd hm (not_le.2 (hz m hmi))
    have hs1 : dist (f τ t) (c m) = 1 := by
      obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := intermediate_value_Icc' ht0
        ((hcont.dist continuous_const).continuousOn (f := fun r => dist (f τ r) (c m)))
        ⟨hm, (hz m hmi).le⟩
      have := hT r m hr0 hr1 hmi (le_of_eq hr)
      rw [← this]; exact hr
    refine ⟨m, ?_, f τ 0, hsi τ, f τ t, hs1, fun l hli hlm => ?_⟩
    · by_contra hn
      have h := (hfd τ t m).1 hm
      have h1 : (1 + t * (X - 1) - d * (c m 1 - c i 1)) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (c i 0 + t * (D + τ) - c m 0)]
      have h2 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)
      have h3 : 0 < t * (X - 1) := mul_pos htpos (by linarith)
      have h4 : t * (X - 1) ≤ X - 1 := by nlinarith
      rcases hK m hmi hn with h | h <;> linarith [h2.1, h2.2]
    · refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro x ⟨hx, hxl⟩
      obtain ⟨s, hs0, hs1', hxs⟩ := mem_segment_coord hx
      have hxe : x = f τ (s * t) := ext2
        (by rw [hxs 0, f0, f0, f0]; ring) (by rw [hxs 1, f1, f1, f1]; ring)
      have hxl' := Metric.mem_closedBall.1 hxl
      rw [hxe] at hxl'
      have hst := hT (s * t) l (mul_nonneg hs0 ht0) (by nlinarith) hli hxl'
      rw [hst] at hxl'
      obtain ⟨g0, g1⟩ := eq_mid (hc m l (Ne.symm hlm)) hm hxl'
      rw [f0] at g0
      rw [f1] at g1
      have hX1 : X - 1 ≠ 0 := by linarith
      refine hτ ⟨(m, l), ?_⟩
      have e0 : (c m 0 + c l 0) / 2 - c i 0 = t * (D + τ) := by linarith
      have e1 : d * ((c m 1 + c l 1) / 2 - c i 1) - 1 = t * (X - 1) := by
        rw [← g1]
        calc _ = d * d * (1 + t * (X - 1)) - 1 := by ring
          _ = _ := by rw [hd2]; ring
      simp only [β]
      rw [e0, e1, mul_div_cancel_right₀ _ hX1, mul_div_cancel_left₀ _ htpos.ne']
      ring

/-- **Obligation 1 of design 6920** (our repaired program): a robot with some robot strictly to its
left sees one. -/
theorem seesSomeLeft : SeesSomeLeft := by
  rintro n c i hc ⟨j, hj⟩
  obtain ⟨X, h1, h2⟩ := exists_between
    (show max 1 (c i 1 - c j 1 - 1) < c i 1 - c j 1 + 1 from max_lt (by linarith) (by linarith))
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  refine sees_first_blocker hc (j := j) (d := -1) (X := X) (Or.inr rfl) (fun l => c l 1 < c i 1) h3
    (fun h => by rw [h] at hj; exact lt_irrefl _ hj) (abs_lt.2 ⟨by linarith, by linarith⟩)
    fun l _ hl => Or.inl (by linarith [not_lt.1 hl])

/-- **Obligation 2 of design 6920** (our repaired program): a robot `a` of the first batch `{a, b}`
sees a robot at horizontal distance less than `G` to its right, if there is one (`G > 2`). -/
theorem seesNearRight : SeesNearRight := by
  rintro n c a b G hc hG - - hmin - ⟨j, hj, hjG⟩
  obtain ⟨X, h1, h2⟩ := exists_between
    (show max 1 (c j 1 - c a 1 - 1) < min (G - 1) (c j 1 - c a 1 + 1) from
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  obtain ⟨h5, h6⟩ := lt_min_iff.1 h2
  obtain ⟨m, ⟨hm1, hm2⟩, hm⟩ := sees_first_blocker hc (i := a) (j := j) (d := 1) (X := X)
    (Or.inl rfl) (fun l => c a 1 < c l 1 ∧ c l 1 < c a 1 + G) h3
    (fun h => by rw [h] at hj; exact lt_irrefl _ hj) (abs_lt.2 ⟨by linarith, by linarith⟩)
    fun l _ hl => by
      rcases (hmin l).lt_or_eq with h | h
      · exact Or.inr (by linarith [not_lt.1 fun h' => hl ⟨h, h'⟩])
      · exact Or.inl (by linarith)
  exact ⟨m, hm1, hm2, hm⟩

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
