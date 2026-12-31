module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeDefs
public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeGeom
public import MobilityMatters.Survey.PatternFormation.Shared.SnapshotEqTriple
public import MobilityMatters.Survey.PatternFormation.Shared.ThreeTypeCommon
public import MobilityMatters.Survey.PatternFormation.Shared.TwosimCommon

@[expose] public section

/-!
# Pattern formation without agreement: three robots, patterns of types II and III (split of hub task 1744)

`F` has three distinct points and its two longest sides are equal (`0 < aF`, `bF = cF`;
equilateral `F` is type III).  The rule is `ruleII` (`AsyncDisorientedThreeDefs.lean`); design
in the hub task 1744 notes (lane 2, 3 Dec 2026, approved by the coordinator 4 Dec 2026).

| Statement | Lean name | Status |
| --- | --- | --- |
| [Cicerone2019Asynchronous] Thm 2, types II and III: nonempty target sets with a certificate | `certII` | PROVED |

Certificate.  `Good c` (`GoodII`): `c` injective, and equilateral only when `F` is equilateral.
`measure` (`measII`): `0` when every robot stays, else `1`.  Helper lemmas in this file:
* plane geometry: two points equidistant from `p ≠ q` at the same distance are equal or mirror
  images through the midpoint (`mirror_cases`); a similarity sends any two distinct points to any
  two distinct points (`twoSim`); SSS for isosceles triangles (`sss`);
* `F` is an isosceles triangle with base `aF` and legs `cF` (`fshape`); for `p ≠ q`,
  `t ∈ Cand F p q` iff `{dist t p, dist t q} = {|pq|, |pq| aF / cF}` (`cand_iff`), so `Cand` is
  nonempty, compact, and has nearest points (`nearest_nonempty`), and lies on the boundary of
  the open lens (`lens_not_cand`);
* a strictly longest side `pq` (`Lens x p q`): the open segment from `x` to a candidate stays in
  the open lens (`lens_segment`); with `nearest_persist` the mover keeps its target and the base
  robots stay (`keep_tri`);
* isosceles with legs longer than the base (`Apex x p q`): `ray_path` with
  `ℓ = rho F * dist p q` (`ray_single`, `keep_tri`);
* arrival is an isosceles triangle with legs/base `rho F`, where every robot stays
  (`final_stays`, `arrive`); a good configuration where every robot stays is similar to `F`
  (`final_tri`); the non-movers get `{own}` (`lens_others`, `apex_others`); `start`:
  `leader_not_equilateral`.
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three

open MobilityMatters.Plane

/-- Two real vectors `e = (e0, e1)` and `d = (d0, d1)` orthogonal to the nonzero vector `u = (u0, u1)` (`hu`, `he`, `hd`) and of equal squared norm (`hn`) are either equal or negatives of each other, coordinate by coordinate. -/
private theorem mirror_vec (e0 e1 d0 d1 u0 u1 : ℝ) (hu : u0 ≠ 0 ∨ u1 ≠ 0)
    (he : e0 * u0 + e1 * u1 = 0) (hd : d0 * u0 + d1 * u1 = 0)
    (hn : e0 ^ 2 + e1 ^ 2 = d0 ^ 2 + d1 ^ 2) :
    (e0 = d0 ∧ e1 = d1) ∨ (e0 = -d0 ∧ e1 = -d1) := by
  have hc0 : u0 * (e0 * d1 - e1 * d0) = 0 := by linear_combination d1 * he - e1 * hd
  have hc1 : u1 * (e0 * d1 - e1 * d0) = 0 := by linear_combination (-d0) * he + e0 * hd
  have hc : e0 * d1 - e1 * d0 = 0 := by
    rcases hu with h | h
    · exact (mul_eq_zero.mp hc0).resolve_left h
    · exact (mul_eq_zero.mp hc1).resolve_left h
  have hprod : ((e0 - d0) ^ 2 + (e1 - d1) ^ 2) * ((e0 + d0) ^ 2 + (e1 + d1) ^ 2) = 0 := by
    linear_combination (e0 ^ 2 + e1 ^ 2 - d0 ^ 2 - d1 ^ 2) * hn + 4 * (e0 * d1 - e1 * d0) * hc
  rcases mul_eq_zero.mp hprod with h | h
  · left
    have h0 : (e0 - d0) ^ 2 = 0 := by nlinarith [sq_nonneg (e0 - d0), sq_nonneg (e1 - d1)]
    have h1 : (e1 - d1) ^ 2 = 0 := by nlinarith [sq_nonneg (e0 - d0), sq_nonneg (e1 - d1)]
    exact ⟨by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0],
      by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1]⟩
  · right
    have h0 : (e0 + d0) ^ 2 = 0 := by nlinarith [sq_nonneg (e0 + d0), sq_nonneg (e1 + d1)]
    have h1 : (e1 + d1) ^ 2 = 0 := by nlinarith [sq_nonneg (e0 + d0), sq_nonneg (e1 + d1)]
    exact ⟨by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0],
      by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1]⟩

/-- Two points equidistant from `p ≠ q` at the same distance: equal or mirror through the
midpoint. -/
private theorem mirror_cases {p q x y : P} (hpq : p ≠ q) (hy : dist y p = dist y q)
    (hx : dist x p = dist x q) (hyx : dist y p = dist x p) : y = x ∨ y = p + q - x := by
  have hy2 := congrArg (· ^ 2) hy
  have hx2 := congrArg (· ^ 2) hx
  have hyx2 := congrArg (· ^ 2) hyx
  simp only [dsq] at hy2 hx2 hyx2
  have hu : (q.ofLp 0 - p.ofLp 0) ≠ 0 ∨ (q.ofLp 1 - p.ofLp 1) ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hpq (pt_ext (by linarith [h.1]) (by linarith [h.2]))
  have he : (y.ofLp 0 - (p.ofLp 0 + q.ofLp 0) / 2) * (q.ofLp 0 - p.ofLp 0) +
      (y.ofLp 1 - (p.ofLp 1 + q.ofLp 1) / 2) * (q.ofLp 1 - p.ofLp 1) = 0 := by
    linear_combination hy2 / 2
  have hd : (x.ofLp 0 - (p.ofLp 0 + q.ofLp 0) / 2) * (q.ofLp 0 - p.ofLp 0) +
      (x.ofLp 1 - (p.ofLp 1 + q.ofLp 1) / 2) * (q.ofLp 1 - p.ofLp 1) = 0 := by
    linear_combination hx2 / 2
  have hn : (y.ofLp 0 - (p.ofLp 0 + q.ofLp 0) / 2) ^ 2 + (y.ofLp 1 - (p.ofLp 1 + q.ofLp 1) / 2) ^ 2 =
      (x.ofLp 0 - (p.ofLp 0 + q.ofLp 0) / 2) ^ 2 + (x.ofLp 1 - (p.ofLp 1 + q.ofLp 1) / 2) ^ 2 := by
    linear_combination hyx2 - he + hd
  rcases mirror_vec _ _ _ _ _ _ hu he hd hn with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    exact pt_ext (by linarith) (by linarith)
  · right
    refine pt_ext ?_ ?_
    · simp only [PiLp.sub_apply, PiLp.add_apply]; linarith
    · simp only [PiLp.sub_apply, PiLp.add_apply]; linarith

/-- Given distinct source points `u ≠ v` and distinct target points `p ≠ q`, there is a similarity `σ` (an `IsSimilarity`) sending `u ↦ p` and `v ↦ q`. -/
private theorem twoSim {u v p q : P} (huv : u ≠ v) (hpq : p ≠ q) :
    ∃ σ : P → P, MobilityMatters.Specs.IsSimilarity σ ∧ σ u = p ∧ σ v = q :=
  twoSim_common huv hpq

/-- SSS for isosceles triangles: apex `x` over the base `pq`, apex `w` over the base `uv`, the
same ratio legs/base. -/
private theorem sss {x p q w u v : P} (hpq : p ≠ q) (hx : dist x p = dist x q) (huv : u ≠ v)
    (hw : dist w u = dist w v) (hr : dist x p * dist u v = dist w u * dist p q) :
    ∃ σ : P → P, MobilityMatters.Specs.IsSimilarity σ ∧
      ({σ w, σ u, σ v} : Multiset P) = {x, p, q} := by
  obtain ⟨σ, ⟨r, hr0, hσ⟩, hu, hv⟩ := twoSim huv hpq
  have hrr : r * dist u v = dist p q := by rw [← hσ, hu, hv]
  have hduv : 0 < dist u v := dist_pos.mpr huv
  have hyp : dist (σ w) p = dist x p := by
    rw [show dist (σ w) p = r * dist w u by rw [← hu, hσ]]
    have : dist x p * dist u v = r * dist w u * dist u v := by rw [hr, ← hrr]; ring
    exact (mul_right_cancel₀ hduv.ne' this).symm
  have hy : dist (σ w) p = dist (σ w) q := by rw [← hu, ← hv, hσ, hσ, hw]
  rcases mirror_cases hpq hy hx hyp with h | h
  · exact ⟨σ, ⟨r, hr0, hσ⟩, by rw [h, hu, hv]⟩
  · refine ⟨fun z => p + q - σ z, ⟨r, hr0, fun a b => ?_⟩, ?_⟩
    · simp only
      rw [dist_sub_left, hσ]
    · simp only [h, hu, hv]
      rw [show p + q - (p + q - x) = x by abel, show p + q - p = q by abel,
        show p + q - q = p by abel]
      exact swap23 x q p

/-- The three distances of a triple depend only on its multiset. -/
private theorem perm3 {x y z x' y' z' : P} (h : ({x, y, z} : Multiset P) = {x', y', z'})
    (S : Set ℝ) (h1 : dist x' y' ∈ S) (h2 : dist x' z' ∈ S) (h3 : dist y' z' ∈ S) :
    (dist x y ∈ S ∧ dist x z ∈ S ∧ dist y z ∈ S) ∧
      dist x y + dist x z + dist y z = dist x' y' + dist x' z' + dist y' z' := by
  have hx : x ∈ ({x', y', z'} : Multiset P) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with hx | hx | hx <;> simp only [← hx] at h h1 h2 h3 ⊢
  · rcases pair_cases (cancel_head h) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp only [ha, hb] at h1 h2 h3 ⊢ <;>
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
      first
      | trivial | exact h1 | exact h2 | exact h3
      | (rw [dist_comm]; first | exact h1 | exact h2 | exact h3)
      | linarith [dist_comm x y, dist_comm x z, dist_comm y z]
  · rw [swap12 x' x z'] at h
    rcases pair_cases (cancel_head h) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp only [ha, hb] at h1 h2 h3 ⊢ <;>
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
      first
      | trivial | exact h1 | exact h2 | exact h3
      | (rw [dist_comm]; first | exact h1 | exact h2 | exact h3)
      | linarith [dist_comm x y, dist_comm x z, dist_comm y z]
  · rw [← rot3 x x' y'] at h
    rcases pair_cases (cancel_head h) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp only [ha, hb] at h1 h2 h3 ⊢ <;>
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
      first
      | trivial | exact h1 | exact h2 | exact h3
      | (rw [dist_comm]; first | exact h1 | exact h2 | exact h3)
      | linarith [dist_comm x y, dist_comm x z, dist_comm y z]

/-- The shortest side `aF F` is at most the longest side `cF F`. -/
private theorem aF_le_cF (F : Multiset P) : aF F ≤ cF F :=
  (aF_le F).1.trans (le_cF F).1

/-- A pattern of type II is an isosceles triangle: base `uv` of length `aF`, apex `w` with legs
`cF`. -/
private theorem fshape (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) :
    ∃ u v w : P, F = {u, v, w} ∧ dist u v = aF F ∧ dist w u = cF F ∧ dist w v = cF F := by
  have hb := hII.2
  unfold bF at hb
  obtain ⟨h1, h2, h3⟩ := aF_le F
  obtain ⟨k1, k2, k3⟩ := le_cF F
  have hFe := F_eq F hF
  have hmin : aF F = fd01 F ∨ aF F = fd02 F ∨ aF F = fd12 F := by
    unfold aF
    rcases min_choice (min (fd01 F) (fd02 F)) (fd12 F) with h | h <;> rw [h]
    · rcases min_choice (fd01 F) (fd02 F) with h' | h' <;> rw [h'] <;> simp
    · simp
  rcases hmin with h | h | h
  · refine ⟨fpt F 0, fpt F 1, fpt F 2, hFe, h.symm, ?_, ?_⟩
    · rw [dist_comm]; change fd02 F = cF F; linarith
    · rw [dist_comm]; change fd12 F = cF F; linarith
  · refine ⟨fpt F 0, fpt F 2, fpt F 1, ?_, h.symm, ?_, ?_⟩
    · exact hFe.trans (swap23 _ _ _)
    · rw [dist_comm]; change fd01 F = cF F; linarith
    · change fd12 F = cF F; linarith
  · refine ⟨fpt F 1, fpt F 2, fpt F 0, ?_, h.symm, ?_, ?_⟩
    · exact hFe.trans (rot3 _ _ _)
    · change fd01 F = cF F; linarith
    · change fd02 F = cF F; linarith

/-- For a type-II pattern `F` (`hII : IsTypeII F`, so `0 < aF F`), the longest side `cF F` is positive. -/
private theorem cF_pos (F : Multiset P) (hII : IsTypeII F) : 0 < cF F :=
  hII.1.trans_le (aF_le_cF F)

/-- For a type-II pattern `F` (`hII : IsTypeII F`), the legs/base ratio `rho F = cF F / aF F` is at least `1`. -/
private theorem one_le_rho (F : Multiset P) (hII : IsTypeII F) : 1 ≤ rho F := by
  unfold rho
  rw [le_div_iff₀ hII.1]
  linarith [aF_le_cF F]

/-- **The candidates** of a type-II pattern on the base `pq`. -/
private theorem cand_iff (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) {p q : P}
    (hpq : p ≠ q) (t : P) :
    t ∈ Cand F p q ↔ (dist t p = dist p q ∧ dist t q = dist p q * aF F / cF F) ∨
      (dist t p = dist p q * aF F / cF F ∧ dist t q = dist p q) := by
  obtain ⟨u, v, w, hFe, huv, hwu, hwv⟩ := fshape F hF hII
  have ha := hII.1
  have hac := aF_le_cF F
  have hc := cF_pos F hII
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  have hβ : dist p q * aF F / cF F ≤ dist p q := by
    rw [div_le_iff₀ hc]; exact mul_le_mul_of_nonneg_left hac hpq0.le
  have hβ0 : 0 < dist p q * aF F / cF F := by positivity
  constructor
  · rintro ⟨⟨σ, ⟨r, hr, hσ⟩, hS⟩, htp, htq⟩
    rw [snapshot_tuple, hFe] at hS
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hS
    obtain ⟨⟨m1, m2, m3⟩, hsum⟩ := perm3 (x := p) (y := q) (z := t)
      (by simpa only [Multiset.insert_eq_cons] using hS)
      {d | d = r * aF F ∨ d = r * cF F}
      (by rw [hσ, huv]; exact Or.inl rfl)
      (by rw [hσ, dist_comm, hwu]; exact Or.inr rfl)
      (by rw [hσ, dist_comm, hwv]; exact Or.inr rfl)
    rw [hσ, hσ, hσ, huv, dist_comm u w, hwu, dist_comm v w, hwv] at hsum
    simp only [Set.mem_ofPred_eq] at m1 m2 m3
    have hA : r * aF F ≤ r * cF F := mul_le_mul_of_nonneg_left hac hr.le
    rw [dist_comm] at htp htq
    have key : dist p q = r * cF F ∧ ((dist p t = r * cF F ∧ dist q t = r * aF F) ∨
        (dist p t = r * aF F ∧ dist q t = r * cF F)) := by
      rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;> rcases m3 with h3 | h3 <;>
        first
        | exact ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
        | exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    obtain ⟨hpqr, hk⟩ := key
    have hra : r * aF F = dist p q * aF F / cF F := by
      rw [hpqr]; field_simp
    rw [dist_comm t p, dist_comm t q, ← hra]
    rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Or.inl ⟨by rw [k1, hpqr], k2⟩
    · exact Or.inr ⟨k1, by rw [k2, hpqr]⟩
  · intro h
    have hratio : dist p q * aF F = cF F * (dist p q * aF F / cF F) := by field_simp
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, h1.le, by rw [h2]; exact hβ⟩
      have hqt : q ≠ t := by
        have h0 : 0 < dist t q := by rw [h2]; exact hβ0
        intro h; rw [h, dist_self] at h0; exact lt_irrefl _ h0
      obtain ⟨σ, hσ, hm⟩ := sss (x := p) (p := q) (q := t) hqt
        (by rw [dist_comm p t, h1]) (u := u) (v := v) (w := w)
        (by intro h; rw [h, dist_self] at huv; linarith) (by rw [hwu, hwv])
        (by rw [huv, hwu, dist_comm q t, h2]; exact hratio)
      refine ⟨σ, hσ, ?_⟩
      rw [snapshot_tuple, hFe, ← hm]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      have := rot3 (σ w) (σ u) (σ v)
      simpa only [Multiset.insert_eq_cons] using this
    · refine ⟨?_, by rw [h1]; exact hβ, h2.le⟩
      have hpt : p ≠ t := by
        have h0 : 0 < dist t p := by rw [h1]; exact hβ0
        intro h; rw [h, dist_self] at h0; exact lt_irrefl _ h0
      obtain ⟨σ, hσ, hm⟩ := sss (x := q) (p := p) (q := t) hpt
        (by rw [dist_comm q p, dist_comm q t, h2]) (u := u) (v := v) (w := w)
        (by intro h; rw [h, dist_self] at huv; linarith) (by rw [hwu, hwv])
        (by rw [huv, hwu, dist_comm q p, dist_comm p t, h1]; exact hratio)
      refine ⟨σ, hσ, ?_⟩
      rw [snapshot_tuple, hFe, swap12, ← hm]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      have := rot3 (σ w) (σ u) (σ v)
      simpa only [Multiset.insert_eq_cons] using this

/-- For a three-element type-II pattern `F` (`hF`, `hII`) and distinct base points `p ≠ q` (`hpq`), the candidate set `Cand F p q` is nonempty. -/
private theorem cand_nonempty (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) {p q : P}
    (hpq : p ≠ q) : (Cand F p q).Nonempty := by
  obtain ⟨u, v, w, hFe, huv, hwu, hwv⟩ := fshape F hF hII
  have hc := cF_pos F hII
  have hwu' : w ≠ u := by intro h; rw [h, dist_self] at hwu; linarith
  obtain ⟨σ, ⟨r, hr, hσ⟩, hw, hu⟩ := twoSim hwu' hpq
  have hrr : r * cF F = dist p q := by rw [← hwu, ← hσ, hw, hu]
  refine ⟨σ v, ⟨σ, ⟨r, hr, hσ⟩, ?_⟩, ?_, ?_⟩
  · rw [snapshot_tuple, hFe, ← hw, ← hu]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    have := rot3 (σ w) (σ u) (σ v)
    simpa only [Multiset.insert_eq_cons] using this
  · rw [show dist (σ v) p = r * dist v w by rw [← hw, hσ], dist_comm v w, hwv, hrr]
  · rw [show dist (σ v) q = r * dist v u by rw [← hu, hσ], dist_comm v u, huv, ← hrr]
    exact mul_le_mul_of_nonneg_left (aF_le_cF F) hr.le

/-- For a three-element type-II pattern `F` (`hF`, `hII`), distinct `p ≠ q` (`hpq`) and any reference point `x`, the points of `Cand F p q` nearest to `x` form a nonempty set. -/
private theorem nearest_nonempty (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F)
    {p q : P} (hpq : p ≠ q) (x : P) : (nearest (Cand F p q) x).Nonempty := by
  have hclosed : IsClosed (Cand F p q) := by
    have he : Cand F p q =
        {t | dist t p = dist p q ∧ dist t q = dist p q * aF F / cF F} ∪
          {t | dist t p = dist p q * aF F / cF F ∧ dist t q = dist p q} := by
      ext t; exact cand_iff F hF hII hpq t
    rw [he]
    exact ((isClosed_eq (continuous_id.dist continuous_const) continuous_const).inter
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const)).union
      ((isClosed_eq (continuous_id.dist continuous_const) continuous_const).inter
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const))
  have hsub : Cand F p q ⊆ Metric.closedBall p (dist p q) := fun t ht => by
    rw [Metric.mem_closedBall]; exact ht.2.1
  have hcomp : IsCompact (Cand F p q) :=
    (isCompact_closedBall p _).of_isClosed_subset hclosed hsub
  obtain ⟨t, ht, hmin⟩ := hcomp.exists_isMinOn (cand_nonempty F hF hII hpq)
    (continuous_const.dist continuous_id).continuousOn
  exact ⟨t, ht, fun t' ht' => by simpa using hmin ht'⟩




/-- If `x = p`, `x = q` or `p = q` (`h`), the robot at `x` facing the other two at `p` and `q` stays: `Rule F x p q = {x}`. -/
private theorem rule_dist (F : Multiset P) {x p q : P} (h : x = p ∨ x = q ∨ p = q) : Rule F x p q = {x} := by
  unfold Rule; rw [ite_eq_left h]

/-- For a type-II pattern `F` (`hII`), with `x` distinct from `p` and `q` and `p ≠ q` (`hd`) and `x` in the open lens `Lens x p q` (both distances to `p` and `q` below `dist p q`), the rule sends `x` to the nearest points of `Cand F p q`. -/
private theorem rule_lens (F : Multiset P) (hII : IsTypeII F) {x p q : P} (hd : ¬ (x = p ∨ x = q ∨ p = q)) (h : Lens x p q) :
    Rule F x p q = nearest (Cand F p q) x := by
  unfold Rule ruleII; rw [ite_eq_right hd, ite_eq_left hII, ite_eq_left h]

/-- For a type-II pattern `F` (`hII`), with `x` distinct from `p` and `q` and `p ≠ q` (`hd`), `x` not in the lens (`hn`) and `x` an apex (`h : Apex x p q`, equidistant from `p` and `q` with legs longer than `dist p q`), the rule sends `x` along the ray from the midpoint of `p` and `q` through `x` to the points at distance `rho F * dist p q` from `p` and `q` (`rayTargets`). -/
private theorem rule_apex (F : Multiset P) (hII : IsTypeII F) {x p q : P} (hd : ¬ (x = p ∨ x = q ∨ p = q)) (hn : ¬ Lens x p q)
    (h : Apex x p q) : Rule F x p q = rayTargets (rho F * dist p q) x p q := by
  unfold Rule ruleII; rw [ite_eq_right hd, ite_eq_left hII, ite_eq_right hn, ite_eq_left h]

/-- For a type-II pattern `F` (`hII`), when `x` is neither in the lens (`hn`) nor an apex (`ha`) over `p` and `q`, the robot at `x` stays: `Rule F x p q = {x}`. -/
private theorem rule_other (F : Multiset P) (hII : IsTypeII F) {x p q : P} (hn : ¬ Lens x p q) (ha : ¬ Apex x p q) :
    Rule F x p q = {x} := by
  by_cases hd : x = p ∨ x = q ∨ p = q
  · exact rule_dist F hd
  · unfold Rule ruleII; rw [ite_eq_right hd, ite_eq_left hII, ite_eq_right hn, ite_eq_right ha]

private theorem ray_single (F : Multiset P) (hII : IsTypeII F) {x p q : P} (hpq : p ≠ q) (ha : Apex x p q) :
    ∃ g, rayTargets (rho F * dist p q) x p q = {g} ∧ dist g p = rho F * dist p q ∧
      dist g q = rho F * dist p q ∧
      ∀ z ∈ segment ℝ x g, dist z p = dist z q ∧ z ≠ midpoint ℝ p q ∧
        rayTargets (rho F * dist p q) z p q = {g} ∧
        min (dist x p) (rho F * dist p q) ≤ dist z p ∧
        dist z p ≤ max (dist x p) (rho F * dist p q) ∧
        (z ≠ x → dist z p ≠ dist x p) ∧ (z ≠ g → dist z p ≠ rho F * dist p q) := by
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  have hρ := one_le_rho F hII
  apply ray_path _ x p q hpq ha.1
  · intro h
    have hm : dist x p = dist p q / 2 := by
      rw [h, dist_midpoint_left]; norm_num; ring
    linarith [ha.2]
  · nlinarith

private theorem mover_cases (F : Multiset P) (hII : IsTypeII F) {x p q : P} (hm : x ∉ Rule F x p q) :
    ¬ (x = p ∨ x = q ∨ p = q) ∧ (Lens x p q ∨ (¬ Lens x p q ∧ Apex x p q)) := by
  by_cases hd : x = p ∨ x = q ∨ p = q
  · exact (hm (by rw [rule_dist F hd]; rfl)).elim
  refine ⟨hd, ?_⟩
  by_cases hl : Lens x p q
  · exact Or.inl hl
  by_cases ha : Apex x p q
  · exact Or.inr ⟨hl, ha⟩
  · exact (hm (by rw [rule_other F hII hl ha]; rfl)).elim

private theorem lens_not_cand (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) {x p q : P} (hpq : p ≠ q) (h : Lens x p q) : x ∉ Cand F p q := by
  intro hx
  rcases (cand_iff F hF hII hpq x).mp hx with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact absurd h1 (ne_of_lt h.1)
  · exact absurd h2 (ne_of_lt h.2)

private theorem rule_nonempty (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) (x p q : P) : (Rule F x p q).Nonempty := by
  by_cases hd : x = p ∨ x = q ∨ p = q
  · rw [rule_dist F hd]; exact ⟨x, rfl⟩
  have hpq : p ≠ q := fun h => hd (Or.inr (Or.inr h))
  by_cases hl : Lens x p q
  · rw [rule_lens F hII hd hl]; exact nearest_nonempty F hF hII hpq x
  by_cases ha : Apex x p q
  · rw [rule_apex F hII hd hl ha]
    obtain ⟨g, hg, -⟩ := ray_single F hII hpq ha
    rw [hg]; exact ⟨g, rfl⟩
  · rw [rule_other F hII hl ha]; exact ⟨x, rfl⟩

/-- A robot that lies in its own target set has no other target. -/
private theorem self_single (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) {x p q : P} (hx : x ∈ Rule F x p q) : Rule F x p q = {x} := by
  by_contra hne
  have hm : x ∉ Rule F x p q := by
    intro _
    by_cases hd : x = p ∨ x = q ∨ p = q
    · exact hne (rule_dist F hd)
    have hpq : p ≠ q := fun h => hd (Or.inr (Or.inr h))
    by_cases hl : Lens x p q
    · rw [rule_lens F hII hd hl] at hx
      exact lens_not_cand F hF hII hpq hl hx.1
    by_cases ha : Apex x p q
    · rw [rule_apex F hII hd hl ha] at hx hne
      obtain ⟨g, hg, -⟩ := ray_single F hII hpq ha
      rw [hg] at hx hne
      rw [Set.mem_singleton_iff.mp hx] at hne
      exact hne rfl
    · exact hne (rule_other F hII hl ha)
  exact hm hx

private theorem lens_others (F : Multiset P) (hII : IsTypeII F) {x p q : P} (h : Lens x p q) :
    Rule F p x q = {p} ∧ Rule F q x p = {q} := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨rule_other F hII (fun ⟨a1, a2⟩ => ?_) (fun ⟨a1, a2⟩ => ?_),
    rule_other F hII (fun ⟨a1, a2⟩ => ?_) (fun ⟨a1, a2⟩ => ?_)⟩
  · linarith
  · linarith [dist_comm p x]
  · linarith [dist_comm q p]
  · linarith [dist_comm q x, dist_comm q p]

private theorem apex_others (F : Multiset P) (hII : IsTypeII F) {x p q : P} (h : Apex x p q) :
    Rule F p x q = {p} ∧ Rule F q x p = {q} := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨rule_other F hII (fun ⟨a1, a2⟩ => ?_) (fun ⟨a1, a2⟩ => ?_),
    rule_other F hII (fun ⟨a1, a2⟩ => ?_) (fun ⟨a1, a2⟩ => ?_)⟩
  · linarith [dist_comm p x]
  · linarith [dist_comm p x]
  · linarith [dist_comm q x]
  · linarith [dist_comm q x, dist_comm q p]

/-- An isosceles triangle with legs/base `rho F`: every robot stays. -/
private theorem final_stays (F : Multiset P) (hII : IsTypeII F) {x p q : P} (hpq : p ≠ q) (hx : dist x p = dist x q)
    (hr : dist x p = rho F * dist p q) :
    Rule F x p q = {x} ∧ Rule F p x q = {p} ∧ Rule F q x p = {q} := by
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  have hρ := one_le_rho F hII
  have hxp0 : 0 < dist x p := by rw [hr]; nlinarith
  refine ⟨?_, rule_other F hII (fun ⟨a1, a2⟩ => ?_) (fun ⟨a1, a2⟩ => ?_),
    rule_other F hII (fun ⟨a1, a2⟩ => ?_) (fun ⟨a1, a2⟩ => ?_)⟩
  · have hnl : ¬ Lens x p q := fun h => by nlinarith [h.1]
    by_cases ha : Apex x p q
    · have hd : ¬ (x = p ∨ x = q ∨ p = q) := by
        rintro (h | h | h)
        · rw [h, dist_self] at hxp0; exact lt_irrefl _ hxp0
        · rw [h] at hx hxp0; rw [hx, dist_self] at hxp0; exact lt_irrefl _ hxp0
        · exact hpq h
      rw [rule_apex F hII hd hnl ha]
      obtain ⟨g, hg, -⟩ := ray_single F hII hpq ha
      have hxm : x ∈ rayTargets (rho F * dist p q) x p q :=
        ⟨1, one_pos, by rw [one_smul]; abel, hr⟩
      rw [hg] at hxm ⊢
      rw [Set.mem_singleton_iff.mp hxm]
    · exact rule_other F hII hnl ha
  · linarith [dist_comm p x]
  · linarith [dist_comm p x]
  · linarith [dist_comm q x]
  · linarith [dist_comm q x]

/-- **Arrival**: after the mover reaches a target, every robot stays. -/
private theorem arrive (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) {x p q g : P} (hm : x ∉ Rule F x p q) (hg : g ∈ Rule F x p q) :
    (Rule F g p q = {g} ∧ Rule F p g q = {p} ∧ Rule F q g p = {q}) ∧ g ≠ p ∧ g ≠ q ∧
      p ≠ q ∧ (dist g p = dist g q ∧ dist g p = dist p q → aF F = cF F) := by
  obtain ⟨hd, hcase⟩ := mover_cases F hII hm
  have hpq : p ≠ q := fun h => hd (Or.inr (Or.inr h))
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  have ha := hII.1
  have hc := cF_pos F hII
  have hβ0 : 0 < dist p q * aF F / cF F := by positivity
  have hρβ : rho F * (dist p q * aF F / cF F) = dist p q := by
    unfold rho; field_simp
  rcases hcase with hl | ⟨hl, hA⟩
  · rw [rule_lens F hII hd hl] at hg
    rcases (cand_iff F hF hII hpq g).mp hg.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hgq : g ≠ q := by
        intro h; rw [h, dist_self] at h2; linarith
      obtain ⟨s1, s2, s3⟩ := final_stays F hII (x := p) (p := g) (q := q) hgq
        (by rw [dist_comm, h1]) (by rw [dist_comm, h1, h2, hρβ])
      refine ⟨⟨s2, s1, by rw [rule_symm]; exact s3⟩, ?_, hgq, hpq, ?_⟩
      · intro h; rw [h, dist_self] at h1; linarith
      · rintro ⟨e1, -⟩
        have e3 : dist p q * aF F / cF F = dist p q := by rw [← h2, ← e1, h1]
        field_simp at e3; linarith
    · have hgp : g ≠ p := by
        intro h; rw [h, dist_self] at h1; linarith
      obtain ⟨s1, s2, s3⟩ := final_stays F hII (x := q) (p := g) (q := p) hgp
        (by rw [dist_comm, h2, dist_comm]) (by rw [dist_comm, h2, h1, hρβ])
      refine ⟨⟨by rw [rule_symm]; exact s2, by rw [rule_symm]; exact s3, s1⟩, hgp, ?_, hpq, ?_⟩
      · intro h; rw [h, dist_self] at h2; linarith
      · rintro ⟨e1, -⟩
        have e3 : dist p q * aF F / cF F = dist p q := by rw [← h1, e1, h2]
        field_simp at e3; linarith
  · rw [rule_apex F hII hd hl hA] at hg
    obtain ⟨g0, hg0, hd1, hd2, -⟩ := ray_single F hII hpq hA
    rw [hg0, Set.mem_singleton_iff] at hg
    subst hg
    have hρ := one_le_rho F hII
    have hgp0 : 0 < dist g p := by rw [hd1]; nlinarith
    refine ⟨final_stays F hII hpq (by rw [hd1, hd2]) hd1, ?_, ?_, hpq, ?_⟩
    · intro h; rw [h, dist_self] at hgp0; exact lt_irrefl _ hgp0
    · intro h; rw [hd1] at hgp0; rw [h, dist_self] at hd2; linarith
    · rintro ⟨-, e2⟩
      rw [hd1] at e2
      have hρ1 : rho F = 1 := by
        have := mul_right_cancel₀ hpq0.ne' (e2.trans (one_mul _).symm)
        exact this
      unfold rho at hρ1
      rw [div_eq_one_iff_eq ha.ne'] at hρ1
      exact hρ1.symm

private theorem seg_param {x y z : P} (hz : z ∈ segment ℝ x y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = x + s • (y - x) := by
  rw [segment_eq_image] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  refine ⟨s, hs.1, hs.2, ?_⟩
  module

private theorem lens_segment {x p q g z : P} (hx : Lens x p q) (hgp : dist g p ≤ dist p q)
    (hgq : dist g q ≤ dist p q) (hz : z ∈ segment ℝ x g) (hzg : z ≠ g) : Lens z p q := by
  obtain ⟨s, hs0, hs1, rfl⟩ := seg_param hz
  have hs : s < 1 := by
    rcases lt_or_eq_of_le hs1 with h | h
    · exact h
    · exfalso; apply hzg; rw [h, one_smul]; abel
  have key : ∀ a : P, dist (x + s • (g - x)) a ≤ (1 - s) * dist x a + s * dist g a := by
    intro a
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have : x + s • (g - x) - a = (1 - s) • (x - a) + s • (g - a) := by module
    rw [this]
    calc _ ≤ ‖(1 - s) • (x - a)‖ + ‖s • (g - a)‖ := norm_add_le _ _
      _ = (1 - s) * ‖x - a‖ + s * ‖g - a‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
  constructor
  · have := key p
    nlinarith [mul_pos (sub_pos.2 hs) (sub_pos.2 hx.1), mul_nonneg hs0 (sub_nonneg.2 hgp)]
  · have := key q
    nlinarith [mul_pos (sub_pos.2 hs) (sub_pos.2 hx.2), mul_nonneg hs0 (sub_nonneg.2 hgq)]

/-- **Interrupted move**: the mover keeps its target, the others stay. -/
private theorem keep_tri (F : Multiset P) (hII : IsTypeII F) {x p q g z : P} (hm : x ∉ Rule F x p q) (hg : g ∈ Rule F x p q)
    (hz : z ∈ segment ℝ x g) (hzx : z ≠ x) (hzg : z ≠ g) :
    Rule F z p q = {g} ∧ Rule F p z q = {p} ∧ Rule F q z p = {q} := by
  obtain ⟨hd, hcase⟩ := mover_cases F hII hm
  have hpq : p ≠ q := fun h => hd (Or.inr (Or.inr h))
  rcases hcase with hl | ⟨hl, hA⟩
  · rw [rule_lens F hII hd hl] at hg
    have hzl : Lens z p q := lens_segment hl hg.1.2.1 hg.1.2.2 hz hzg
    have hzd : ¬ (z = p ∨ z = q ∨ p = q) := by
      obtain ⟨l1, l2⟩ := hzl
      rintro (h | h | h)
      · rw [h] at l2; exact lt_irrefl _ l2
      · rw [h, dist_comm] at l1; exact lt_irrefl _ l1
      · exact hpq h
    refine ⟨?_, lens_others F hII hzl⟩
    rw [rule_lens F hII hzd hzl]
    exact nearest_persist _ x g z hg hz hzx
  · rw [rule_apex F hII hd hl hA] at hg
    obtain ⟨g0, hg0, -, -, hpath⟩ := ray_single F hII hpq hA
    rw [hg0, Set.mem_singleton_iff] at hg
    subst hg
    obtain ⟨he, -, hray, hmin, -, -, hne⟩ := hpath z hz
    have hρ := one_le_rho F hII
    have hpq0 : 0 < dist p q := dist_pos.mpr hpq
    have hzp : dist p q < dist z p := by
      rcases le_total (dist x p) (rho F * dist p q) with h | h
      · rw [min_eq_left h] at hmin; linarith [hA.2]
      · rw [min_eq_right h] at hmin
        have := lt_of_le_of_ne hmin (Ne.symm (hne hzg))
        nlinarith
    have hzA : Apex z p q := ⟨he, hzp⟩
    have hzl : ¬ Lens z p q := fun h => by linarith [h.1]
    have hzd : ¬ (z = p ∨ z = q ∨ p = q) := by
      rintro (h | h | h)
      · rw [h, dist_self] at hzp; linarith
      · rw [he, h, dist_self] at hzp; linarith
      · exact hpq h
    refine ⟨?_, apex_others F hII hzA⟩
    rw [rule_apex F hII hzd hzl hzA, hray]

private theorem sim_of_iso (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) {y a b : P} (hab : a ≠ b) (hy : dist y a = dist y b)
    (hr : dist y a = rho F * dist a b) :
    ∃ σ : P → P, MobilityMatters.Specs.IsSimilarity σ ∧ ({y, a, b} : Multiset P) = F.map σ := by
  obtain ⟨u, v, w, hFe, huv, hwu, hwv⟩ := fshape F hF hII
  have ha := hII.1
  have huv' : u ≠ v := by intro h; rw [h, dist_self] at huv; linarith
  obtain ⟨σ, hσ, hm⟩ := sss (x := y) (p := a) (q := b) hab hy huv' (by rw [hwu, hwv])
    (by rw [hr, huv, hwu]; unfold rho; field_simp)
  refine ⟨σ, hσ, ?_⟩
  rw [← hm, hFe]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  have := rot3 (σ w) (σ u) (σ v)
  simpa only [Multiset.insert_eq_cons] using this

private theorem lens_moves (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) {y a b : P} (hab : a ≠ b) (hl : Lens y a b) :
    Rule F y a b ≠ {y} := by
  have hd : ¬ (y = a ∨ y = b ∨ a = b) := by
    obtain ⟨l1, l2⟩ := hl
    rintro (h | h | h)
    · rw [h] at l2; exact lt_irrefl _ l2
    · rw [h, dist_comm] at l1; exact lt_irrefl _ l1
    · exact hab h
  rw [rule_lens F hII hd hl]
  intro h
  have hy : y ∈ nearest (Cand F a b) y := by rw [h]; rfl
  exact lens_not_cand F hF hII hab hl hy.1

private theorem apex_ratio (F : Multiset P) (hII : IsTypeII F) {y a b : P} (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hA : Apex y a b) (hs : Rule F y a b = {y}) : dist y a = rho F * dist a b := by
  have hl : ¬ Lens y a b := fun h => by linarith [h.1, hA.2]
  have hd : ¬ (y = a ∨ y = b ∨ a = b) := by tauto
  rw [rule_apex F hII hd hl hA] at hs
  obtain ⟨g, hg, hga, -⟩ := ray_single F hII hab hA
  rw [hg] at hs
  rw [← Set.singleton_eq_singleton_iff.mp hs, hga]

/-- **Final shapes**: a good configuration in which every robot stays is similar to `F`. -/
private theorem final_tri (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) {x p q : P} (hxp : x ≠ p) (hxq : x ≠ q) (hpq : p ≠ q)
    (sx : Rule F x p q = {x}) (sp : Rule F p x q = {p}) (sq : Rule F q x p = {q})
    (heq : dist x p = dist x q ∧ dist x p = dist p q → aF F = cF F) :
    ∃ σ : P → P, MobilityMatters.Specs.IsSimilarity σ ∧ ({x, p, q} : Multiset P) = F.map σ := by
  have hρ1 : aF F = cF F → rho F = 1 := fun h => by
    unfold rho; rw [h]; exact div_self (cF_pos F hII).ne'
  by_cases h1 : dist x p < dist p q ∧ dist x q < dist p q
  · exact (lens_moves F hF hII hpq h1 sx).elim
  by_cases h2 : dist x p < dist x q ∧ dist p q < dist x q
  · exact (lens_moves F hF hII hxq (y := p) ⟨by rw [dist_comm]; exact h2.1, h2.2⟩ sp).elim
  by_cases h3 : dist x q < dist x p ∧ dist p q < dist x p
  · exact (lens_moves F hF hII hxp (y := q)
      ⟨by rw [dist_comm]; exact h3.1, by rw [dist_comm]; exact h3.2⟩ sq).elim
  rcases lt_trichotomy (dist x p) (dist x q) with hab | hab | hab
  · -- apex `q`, base `x p`
    have hC : dist p q = dist x q := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact h2 ⟨hab, h⟩
      · exact h1 ⟨by linarith, h⟩
    have hA : Apex q x p := ⟨by rw [dist_comm q x, dist_comm q p, hC], by
      rw [dist_comm q x]; exact hab⟩
    have hr := apex_ratio F hII (Ne.symm hxq) (fun h => hpq h.symm) hxp hA sq
    obtain ⟨σ, hσ, hm⟩ := sim_of_iso F hF hII hxp hA.1 hr
    exact ⟨σ, hσ, by rw [← hm]; exact (rot3 q x p).symm⟩
  · -- apex `x`, base `p q`
    have hC : dist p q ≤ dist x p := by
      by_contra h; push Not at h; exact h1 ⟨h, by linarith⟩
    rcases lt_or_eq_of_le hC with h | h
    · have hA : Apex x p q := ⟨hab, h⟩
      exact sim_of_iso F hF hII hpq hab (apex_ratio F hII hxp hxq hpq hA sx)
    · have := hρ1 (heq ⟨hab, h.symm⟩)
      exact sim_of_iso F hF hII hpq hab (by rw [this, one_mul, h])
  · -- apex `p`, base `x q`
    have hC : dist p q = dist x p := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact h3 ⟨hab, h⟩
      · exact h1 ⟨h, by linarith⟩
    have hA : Apex p x q := ⟨by rw [dist_comm p x, hC], by rw [dist_comm p x]; exact hab⟩
    have hr := apex_ratio F hII (Ne.symm hxp) (fun h => hpq h) hxq hA sp
    obtain ⟨σ, hσ, hm⟩ := sim_of_iso F hF hII hxq hA.1 hr
    exact ⟨σ, hσ, by rw [← hm]; exact swap12 x p q⟩



/-- Good configurations: injective, and equilateral only for an equilateral pattern. -/
def GoodII (F : Multiset P) (c : Config 3) : Prop :=
  Function.Injective c ∧
    ((∀ i j : Fin 3, i ≠ j → dist (c i) (c j) = dist (c 0) (c 1)) → aF F = cF F)

open Classical in
/-- `0` when every robot stays, else `1`. -/
noncomputable def measII (F : Multiset P) (c : Config 3) : ℕ :=
  if ∀ i, threeT F (strongSnapshot c) (c i) = {c i} then 0 else 1

private theorem goodII_start (F : Multiset P) (c : Config 3) (hc : Function.Injective c)
    (hL : IsLeaderConfig c) : GoodII F c :=
  ⟨hc, fun hE => (leader_not_equilateral c hc hL
    ⟨(hE 0 2 (by decide)).symm, (hE 1 2 (by decide)).symm⟩).elim⟩



private theorem stayII (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) (c : Config 3) (i : Fin 3)
    (h : c i ∈ threeT F (strongSnapshot c) (c i)) :
    threeT F (strongSnapshot c) (c i) = {c i} := by
  obtain ⟨j, k, hij, hik, hjk, -⟩ := others3 i
  rw [threeT_snapshot F c i j k hij hik hjk] at h ⊢
  exact self_single F hF hII h

private theorem finalII (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) (c : Config 3) (hG : GoodII F c)
    (hs : ∀ i, threeT F (strongSnapshot c) (c i) = {c i}) :
    MobilityMatters.Specs.SimilarTo c F := by
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  rw [threeT_snapshot F c 0 1 2 (by decide) (by decide) (by decide)] at s0
  rw [threeT_snapshot F c 1 0 2 (by decide) (by decide) (by decide)] at s1
  rw [threeT_snapshot F c 2 0 1 (by decide) (by decide) (by decide)] at s2
  have hinj := hG.1
  have h01 : c 0 ≠ c 1 := fun h => absurd (hinj h) (by decide)
  have h02 : c 0 ≠ c 2 := fun h => absurd (hinj h) (by decide)
  have h12 : c 1 ≠ c 2 := fun h => absurd (hinj h) (by decide)
  have hfin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  obtain ⟨σ, hσ, hm⟩ := final_tri F hF hII h01 h02 h12 s0 s1 s2 (fun ⟨e1, e2⟩ => hG.2 (by
    intro i j hij
    rcases hfin i with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | rfl | exact e1.symm | exact e2.symm
      | (rw [dist_comm] <;> first | exact e1.symm | exact e2.symm)))
  exact ⟨σ, hσ, by rw [snapshot_triple c 0 1 2 (by decide) (by decide) (by decide)]; exact hm⟩

private theorem singleII (F : Multiset P) (hII : IsTypeII F) (c : Config 3) (m : Fin 3)
    (hm : c m ∉ threeT F (strongSnapshot c) (c m)) (j : Fin 3) (hjm : j ≠ m) :
    threeT F (strongSnapshot c) (c j) = {c j} := by
  obtain ⟨k, hmk, hjk, -⟩ := third3 m j (Ne.symm hjm)
  rw [threeT_snapshot F c m j k (Ne.symm hjm) hmk hjk] at hm
  rw [threeT_snapshot F c j m k hjm hjk hmk]
  obtain ⟨-, hcase⟩ := mover_cases F hII hm
  rcases hcase with hl | ⟨-, hA⟩
  · exact (lens_others F hII hl).1
  · exact (apex_others F hII hA).1

private theorem keepII (F : Multiset P) (hII : IsTypeII F) (c : Config 3) (m : Fin 3)
    (hm : c m ∉ threeT F (strongSnapshot c) (c m)) (g : P)
    (hg : g ∈ threeT F (strongSnapshot c) (c m)) (z : P) (hz : z ∈ segment ℝ (c m) g)
    (hzm : z ≠ c m) (hzg : z ≠ g) :
    threeT F (strongSnapshot (Function.update c m z)) z = {g} ∧
      ∀ j, j ≠ m → threeT F (strongSnapshot (Function.update c m z)) (c j) = {c j} := by
  obtain ⟨j, k, hmj, hmk, hjk, hcov⟩ := others3 m
  rw [threeT_snapshot F c m j k hmj hmk hjk] at hm hg
  obtain ⟨k1, k2, k3⟩ := keep_tri F hII hm hg hz hzm hzg
  have em : Function.update c m z m = z := Function.update_self m z c
  have ej : Function.update c m z j = c j := Function.update_of_ne (Ne.symm hmj) z c
  have ek : Function.update c m z k = c k := Function.update_of_ne (Ne.symm hmk) z c
  refine ⟨?_, fun i hi => ?_⟩
  · have := threeT_snapshot F (Function.update c m z) m j k hmj hmk hjk
    rw [em, ej, ek] at this
    rw [this, k1]
  · rcases hcov i with h | h | h
    · exact absurd h hi
    · rw [h]
      have := threeT_snapshot F (Function.update c m z) j m k (Ne.symm hmj) hjk hmk
      rw [em, ej, ek] at this
      rw [this, k2]
    · rw [h]
      have := threeT_snapshot F (Function.update c m z) k m j (Ne.symm hmk) (Ne.symm hjk) hmj
      rw [em, ej, ek] at this
      rw [this, k3]

private theorem nextII (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) (c : Config 3) (m : Fin 3)
    (hm : c m ∉ threeT F (strongSnapshot c) (c m)) (g : P)
    (hg : g ∈ threeT F (strongSnapshot c) (c m)) :
    GoodII F (Function.update c m g) ∧ measII F (Function.update c m g) < measII F c := by
  obtain ⟨j, k, hmj, hmk, hjk, hcov⟩ := others3 m
  have hm' := hm
  have hg' := hg
  rw [threeT_snapshot F c m j k hmj hmk hjk] at hm' hg'
  obtain ⟨⟨a1, a2, a3⟩, hgj, hgk, hjk', heq⟩ := arrive F hF hII hm' hg'
  have em : Function.update c m g m = g := Function.update_self m g c
  have ej : Function.update c m g j = c j := Function.update_of_ne (Ne.symm hmj) g c
  have ek : Function.update c m g k = c k := Function.update_of_ne (Ne.symm hmk) g c
  have hall : ∀ i, threeT F (strongSnapshot (Function.update c m g)) (Function.update c m g i) =
      {Function.update c m g i} := by
    intro i
    rcases hcov i with h | h | h <;> rw [h]
    · rw [threeT_snapshot F _ m j k hmj hmk hjk, em, ej, ek]; exact a1
    · rw [threeT_snapshot F _ j m k (Ne.symm hmj) hjk hmk, em, ej, ek]; exact a2
    · rw [threeT_snapshot F _ k m j (Ne.symm hmk) (Ne.symm hjk) hmj, em, ej, ek]; exact a3
  refine ⟨⟨inj3 _ hcov (by rw [em, ej]; exact hgj) (by rw [em, ek]; exact hgk)
    (by rw [ej, ek]; exact hjk'), fun hE => heq ?_⟩, ?_⟩
  · have e1 := hE m j hmj
    have e2 := hE m k hmk
    have e3 := hE j k hjk
    rw [em, ej] at e1
    rw [em, ek] at e2
    rw [ej, ek] at e3
    exact ⟨by rw [e1, e2], by rw [e1, e3]⟩
  · unfold measII
    rw [ite_eq_left hall, ite_eq_right]
    · exact one_pos
    · intro h
      exact hm (by rw [h m]; exact Set.mem_singleton _)


/-- **Types II and III**: patterns of three distinct points whose two longest sides are equal
(equilateral included).  The target sets are nonempty and have a certificate. -/
theorem certII (F : Multiset P) (hF : F.card = 3) (hII : IsTypeII F) :
    (∀ S x, (threeT F S x).Nonempty) ∧ Nonempty (ThreeCert F) := by
  refine ⟨fun S x => ?_, ⟨{
    Good := GoodII F
    measure := measII F
    start := goodII_start F
    stay := fun c _ i h => stayII F hF hII c i h
    final := finalII F hF hII
    single := fun c _ m hm j hj => singleII F hII c m hm j hj
    keep := fun c _ m hm g hg z hz h1 h2 => keepII F hII c m hm g hg z hz h1 h2
    next := fun c _ m hm g hg => nextII F hF hII c m hm g hg }⟩⟩
  by_cases h : ∃ p q : P, S = {x, p, q}
  · obtain ⟨p, q, hS⟩ := h
    obtain ⟨t, ht⟩ := rule_nonempty F hF hII x p q
    exact ⟨t, Or.inl ⟨p, q, hS, ht⟩⟩
  · exact ⟨x, Or.inr ⟨h, rfl⟩⟩

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three
