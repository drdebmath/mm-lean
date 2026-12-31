module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChxDotPos
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFlsEvent
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, exit

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #1080: `centralHalf_inv_exit_core` is `centralHalf_inv_exit` stated for `CentralHalfInvCore`
(a definitional copy of `CentralHalfInv`, see AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, first exit | `centralHalf_inv_exit_core` | PROVED |
| event engine (one mover per event) | `chx_moved`, `chx_other`, `chx_event` | PROVED |
| plane geometry (rays, lines, segments, angles at the centre) | `chx_*` | PROVED |

Proof. The event is not a fresh *Look* (some robot moved), so every path shrinks and every new
position lies on its old path; the paths stay in `SED(S)` and the antipodal anchors stay put, so the
centre and the radius are unchanged. A principal line of a Half-disk set with antipodal anchors is
their line, so all robots lie on one closed side `cross u ≤ 0`; leaving Half-disk puts the only
mover `m` strictly on the other side and some robot strictly on this side. A mover off the line
would cross it inside its path at a point of an anchor ray, which the ray clause forbids; on the
line, classes 1–4 cannot leave the closed side, so `m` is a class-5 turn to the side `u`. Its K1
clause rules out every case-B transfer (theta-min fails against `m` or the K1 witness). At `s + 1`:
`m` is in class 1 or 2; classes 1–3 keep their class (class 3 becomes the radial fourth class of
`CentralHalfExit`); a pending turn on the other ray is the unique `CentralHalfWaitingTurn`, its side
robot being `m` (angle bound from `m`'s own sixty-degree chord) or the robot already on the other
side (theta clause of class 5 with `laws.pos_mem`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Event engine -/

/-- A robot that changes its position is the robot of a *progress* or *arrive* event. -/
theorem chx_moved {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (w : ℕ) (k : Fin n) (hk : r.posAt (w + 1) k ≠ r.posAt w k) :
    (∃ q, r.ev w = .progress k q) ∨ r.ev w = .arrive k := by
  have hs : r.state (w + 1) = (r.state w).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv w) (r.ev w) := rfl
  unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos at hk
  rw [hs] at hk
  revert hk
  generalize r.ev w = e
  cases e with
  | idle => intro hk; exact absurd rfl hk
  | look j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split <;> intro hk <;> exact absurd rfl hk
  | compute j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · intro hk; exfalso; apply hk
      delta Function.update
      dsimp only
      split
      · rename_i h
        subst h
        rfl
      · rfl
    · intro hk; exact absurd rfl hk
  | progress j q =>
    intro hk
    by_cases hkj : k = j
    · subst hkj; exact Or.inl ⟨q, rfl⟩
    · exfalso; apply hk
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · split
        · delta Function.update
          dsimp only
          split
          · rename_i h
            exact absurd h hkj
          · rfl
        · rfl
      · rfl
  | arrive j =>
    intro hk
    by_cases hkj : k = j
    · subst hkj; exact Or.inr rfl
    · exfalso; apply hk
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · delta Function.update
        dsimp only
        split
        · rename_i h
          exact absurd h hkj
        · rfl
      · rfl

/-- At most one robot changes its position in one event. -/
theorem chx_other {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (w : ℕ) {i j : Fin n} (hij : i ≠ j) (hi : r.posAt (w + 1) i ≠ r.posAt w i) :
    r.posAt (w + 1) j = r.posAt w j := by
  by_contra hj
  rcases chx_moved r w i hi with ⟨q, h1⟩ | h1 <;>
    rcases chx_moved r w j hj with ⟨q', h2⟩ | h2 <;> rw [h1] at h2 <;> cases h2 <;> exact hij rfl

/-- A robot that changes its position was moving to some `y`; it advances on `[pos, y]` and then
keeps moving to `y` or becomes idle (application of `dup_fls_event`). -/
theorem chx_event {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (w : ℕ) (i : Fin n) :
    r.posAt (w + 1) i = r.posAt w i ∨ ∃ y : P, (r.state w).phase i = .moving y ∧
      ((r.state (w + 1)).phase i = .idle ∨ (r.state (w + 1)).phase i = .moving y) ∧
      r.posAt (w + 1) i ∈ segment ℝ (r.posAt w i) y := dup_fls_event r w i

/-- Scaling the second argument of `cross u ·` by `c` scales the cross product by `c`. -/
theorem chx_cross_smul (u p : P) (c : ℝ) : cross u (c • p) = c * cross u p := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-- Negating the first argument `u` of `cross · p` negates the cross product. -/
theorem chx_cross_neg (u p : P) : cross (-u) p = - cross u p := by
  simp only [cross, PiLp.neg_apply]; ring

/-- Negating the second argument `p` of `cross u ·` negates the cross product. -/
theorem chx_cross_negr (u p : P) : cross u (-p) = - cross u p := by
  simp only [cross, PiLp.neg_apply]; ring

/-- The cross product of a vector `u` with itself is `0`. -/
theorem chx_cross_self (u : P) : cross u u = 0 := by
  simp only [cross]; ring

/-- Points of a ray from the centre have cross products of the same sign. -/
theorem chx_sr {u p q : P} (h : SameRay ℝ p q) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ r₁ * cross u p = r₂ * cross u q := by
  obtain ⟨r₁, r₂, h1, h2, he⟩ := h.exists_pos hp hq
  exact ⟨r₁, r₂, h1, h2, by rw [← chx_cross_smul, ← chx_cross_smul, he]⟩

/-- If `p` and `q` lie on the same ray (`SameRay ℝ p q`) and both are nonzero, a positive `cross u p` forces a positive `cross u q`: the sign of the cross product with `u` is preserved along a ray. -/
theorem chx_sr_pos {u p q : P} (h : SameRay ℝ p q) (hp : p ≠ 0) (hq : q ≠ 0)
    (hc : 0 < cross u p) : 0 < cross u q := by
  obtain ⟨r₁, r₂, h1, h2, he⟩ := chx_sr (u := u) h hp hq
  by_contra hn
  have hn := not_lt.1 hn
  nlinarith [mul_pos h1 hc, mul_nonpos_iff.2 (Or.inl ⟨h2.le, hn⟩)]

/-- If `p` and `q` lie on the same ray (`SameRay ℝ p q`) and both are nonzero, then `cross u p = 0` forces `cross u q = 0`: lying on the line through `u` is preserved along a ray. -/
theorem chx_sr_zero {u p q : P} (h : SameRay ℝ p q) (hp : p ≠ 0) (hq : q ≠ 0)
    (hc : cross u p = 0) : cross u q = 0 := by
  obtain ⟨r₁, r₂, h1, h2, he⟩ := chx_sr (u := u) h hp hq
  rw [hc, mul_zero] at he
  rcases mul_eq_zero.1 he.symm with h | h
  · linarith
  · exact h

/-- If `p` and `q` lie on the same ray (`SameRay ℝ p q`) and both are nonzero, then `cross u p ≤ 0` forces `cross u q ≤ 0`: the non-positive side of the line through `u` is preserved along a ray. -/
theorem chx_sr_nonpos {u p q : P} (h : SameRay ℝ p q) (hp : p ≠ 0) (hq : q ≠ 0)
    (hc : cross u p ≤ 0) : cross u q ≤ 0 := by
  by_contra hn
  have hn := lt_of_not_ge hn
  have := chx_sr_pos h.symm hq hp hn
  linarith

/-- A segment as `x + β (z - x)`, with the cross product of its points. -/
theorem chx_seg {u o x z q : P} (hq : q ∈ segment ℝ x z) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      cross u (q - o) = (1 - β) * cross u (x - o) + β * cross u (z - o) ∧ (q ≠ x → 0 < β) := by
  rw [segment_eq_image'] at hq
  obtain ⟨β, ⟨h0, h1⟩, rfl⟩ := hq
  refine ⟨β, h0, h1, ?_, fun hne => ?_⟩
  · simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rcases eq_or_lt_of_le h0 with h | h
    · exfalso; apply hne; simp [← h]
    · exact h

/-- A segment whose ends are on the closed non-positive side stays there. -/
theorem chx_seg_nonpos {u o x z q : P} (hq : q ∈ segment ℝ x z) (hx : cross u (x - o) ≤ 0)
    (hz : cross u (z - o) ≤ 0) : cross u (q - o) ≤ 0 := by
  obtain ⟨β, h0, h1, he, -⟩ := chx_seg (u := u) (o := o) hq
  rw [he]
  nlinarith

/-- A segment from the non-positive to the positive side crosses the line. -/
theorem chx_ivt {u o x z : P} (hx : cross u (x - o) < 0) (hz : 0 < cross u (z - o)) :
    ∃ q ∈ segment ℝ x z, cross u (q - o) = 0 := by
  set c0 := cross u (x - o)
  set c1 := cross u (z - o)
  have hd : 0 < c1 - c0 := by linarith
  refine ⟨x + (-c0 / (c1 - c0)) • (z - x), ?_, ?_⟩
  · rw [segment_eq_image']
    refine ⟨-c0 / (c1 - c0), ⟨div_nonneg (by linarith) hd.le, ?_⟩, rfl⟩
    rw [div_le_one hd]; linarith
  · have : cross u (x + (-c0 / (c1 - c0)) • (z - x) - o) =
        c0 + (-c0 / (c1 - c0)) * (c1 - c0) := by
      simp only [c0, c1, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, div_mul_cancel₀ _ hd.ne']; ring

/-- For a nonzero vector `v`, `dot v v` is strictly positive. -/
theorem chx_dot_pos {v : P} (hv : v ≠ 0) : 0 < dot v v :=
  ucf_dot_pos hv

/-- A vector on the line of `v` is a multiple of `v`. -/
theorem chx_line {v p : P} (hv : v ≠ 0) (hp : cross v p = 0) : p = (dot v p / dot v v) • v := by
  have hd := chx_dot_pos hv
  have hz := chg_zero_of hv (p := p - (dot v p / dot v v) • v)
    (by simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hp ⊢; linear_combination hp)
    (by
      have : dot v (p - (dot v p / dot v v) • v) = dot v p - dot v p / dot v v * dot v v := by
        simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, div_mul_cancel₀ _ hd.ne']; ring)
  exact sub_eq_zero.1 hz

/-- Two multiples of `v` with the same sign are on one ray. -/
theorem chx_sameRay_mul {v : P} {t t' : ℝ} (h : 0 < t * t') : SameRay ℝ (t • v) (t' • v) := by
  rcases lt_or_gt_of_ne (show t ≠ 0 by rintro rfl; simp at h) with ht | ht
  · have ht' : t' < 0 := by nlinarith
    have e1 : t • v = (-t) • (-v) := by rw [smul_neg, neg_smul, neg_neg]
    have e2 : t' • v = (-t') • (-v) := by rw [smul_neg, neg_smul, neg_neg]
    rw [e1, e2]
    exact ((SameRay.refl (-v)).pos_smul_left (by linarith)).pos_smul_right (by linarith)
  · have ht' : 0 < t' := by nlinarith
    exact ((SameRay.refl v).pos_smul_left ht).pos_smul_right ht'

/-! ## Angles at the centre -/

/-- If the angle at the centre, `theta S e z`, is `0`, then `z - center S` is a positive multiple of `e - center S`: `e` and `z` lie on the same ray from `center S`. -/
theorem chx_theta_eq_zero {S : Finset P} {e z : P} (h : theta S e z = 0) :
    ∃ r : ℝ, 0 < r ∧ z - center S = r • (e - center S) := by
  unfold theta EuclideanGeometry.angle at h
  obtain ⟨-, r, hr, he⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h
  exact ⟨r, hr, by simpa [vsub_eq_sub] using he⟩

/-- If `e - center S` and `z - center S` lie on the same ray and both `e` and `z` differ from `center S`, then the angle at the centre, `theta S e z`, is `0`. -/
theorem chx_theta_zero {S : Finset P} {e z : P} (h : SameRay ℝ (e - center S) (z - center S))
    (he : e ≠ center S) (hz : z ≠ center S) : theta S e z = 0 := by
  unfold theta EuclideanGeometry.angle
  obtain ⟨r, hr, hre⟩ := h.exists_pos_left (sub_ne_zero.2 he) (sub_ne_zero.2 hz)
  exact InnerProductGeometry.angle_eq_zero_iff.2
    ⟨by simpa [vsub_eq_sub] using sub_ne_zero.2 he, r, hr, by simpa [vsub_eq_sub] using hre.symm⟩

/-- The angle at the centre from `x` grows along a segment from `x`. -/
theorem chx_theta_seg {S : Finset P} {x y q : P} (hx : x ≠ center S) (hy : y ≠ center S)
    (hq : q ∈ segment ℝ x y) : theta S x q ≤ theta S x y := by
  unfold theta
  have h := EuclideanGeometry.angle_add_of_ne_of_ne (Ne.symm hx) (Ne.symm hy)
    (mem_segment_iff_wbtw.1 hq)
  linarith [EuclideanGeometry.angle_nonneg q (center S) y]

/-- `theta` only depends on the rays. -/
theorem chx_theta_ray {S : Finset P} {x x' z : P} {c : ℝ} (hc : 0 < c)
    (h : x' - center S = c • (x - center S)) : theta S x' z = theta S x z := by
  unfold theta
  exact EuclideanGeometry.angle_smul_left_of_pos z hc (by simpa [vsub_eq_sub] using h.symm)

/-! ## Distances -/

/-- For a set `S` with positive `radius S`, the anti-footprint `antiFoot S x` of a point `x ≠ center S` lies at distance `radius S / 3` from `center S`. -/
theorem chx_antiFoot_dist {S : Finset P} (hr : 0 < radius S) {x : P} (hx : x ≠ center S) :
    dist (antiFoot S x) (center S) = radius S / 3 := by
  have hd : 0 < dist x (center S) := dist_pos.2 hx
  rw [antiFoot, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm,
    Real.norm_of_nonneg (by positivity)]
  field_simp

/-- For a set `S` with positive `radius S`, the anti-footprint `antiFoot S x` of a point `x ≠ center S` lies on the same ray from `center S` as `x`: `antiFoot S x - center S` is a positive multiple of `x - center S`. -/
theorem chx_antiFoot_ray {S : Finset P} (hr : 0 < radius S) {x : P} (hx : x ≠ center S) :
    ∃ c : ℝ, 0 < c ∧ antiFoot S x - center S = c • (x - center S) := by
  have hd : 0 < dist x (center S) := dist_pos.2 hx
  exact ⟨radius S / 3 / dist x (center S), by positivity, by rw [antiFoot, add_sub_cancel_left]⟩

theorem chx_ball_seg {o x z q : P} {ρ : ℝ} (hx : dist x o ≤ ρ) (hz : dist z o ≤ ρ)
    (hq : q ∈ segment ℝ x z) : dist q o ≤ ρ :=
  (convex_closedBall o ρ).segment_subset (Metric.mem_closedBall.2 hx)
    (Metric.mem_closedBall.2 hz) hq

theorem chx_ball_open {o x z q : P} {ρ : ℝ} (hρ : 0 < ρ) (hx : dist x o ≤ ρ) (hz : dist z o ≤ ρ)
    (hq : q ∈ segment ℝ x z) (hqx : q ≠ x) (hqz : q ≠ z) : dist q o < ρ := by
  have hxz : x ≠ z := by
    rintro rfl
    rw [segment_same] at hq
    exact hqx hq
  have h := (strictConvex_closedBall ℝ o ρ).openSegment_subset (Metric.mem_closedBall.2 hx)
    (Metric.mem_closedBall.2 hz) hxz (mem_openSegment_of_ne_left_right (Ne.symm hqx) (Ne.symm hqz) hq)
  rw [interior_closedBall _ hρ.ne'] at h
  exact Metric.mem_ball.1 h

theorem chx_cross_anti (u v : P) : cross v u = - cross u v := by
  simp only [cross]; ring

theorem chx_seg_pos {u o x z q : P} (hq : q ∈ segment ℝ x z) (hx : 0 < cross u (x - o))
    (hz : 0 < cross u (z - o)) : 0 < cross u (q - o) := by
  obtain ⟨β, h0, h1, he, -⟩ := chx_seg (u := u) (o := o) hq
  rw [he]
  rcases le_total (cross u (x - o)) (cross u (z - o)) with hle | hle
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hle)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hle)]

/-- Opposite multiples of `v`: the reflection of the first is a positive multiple of the second. -/
theorem chx_opp {v : P} {t t' : ℝ} (h : t * t' < 0) :
    0 < -t / t' ∧ -(t • v) = (-t / t') • (t' • v) := by
  have ht' : t' ≠ 0 := by rintro rfl; simp at h
  refine ⟨?_, ?_⟩
  · have e : -t / t' = -(t * t') / t' ^ 2 := by field_simp
    rw [e]
    exact div_pos (by linarith) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ht')))
  · rw [smul_smul, div_mul_cancel₀ _ ht', neg_smul]


theorem chx_three {p q r : ℝ} (h1 : p * q < 0) (h2 : p * r < 0) (h3 : q * r < 0) : False := by
  nlinarith [mul_pos_of_neg_of_neg h1 h2, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) h3.le]

theorem chx_two {e k m : ℝ} (h1 : e * m < 0) (h2 : k * m < 0) : 0 < e * k := by
  by_contra hc
  have hc := not_lt.1 hc
  nlinarith [mul_pos_of_neg_of_neg h1 h2, mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg m)]

/-- The event that leaves Half-disk gives the certified first exit. -/
theorem centralHalf_inv_exit_core {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start s : ℕ)
    (hD : ∀ u, s ≤ u → u ≤ s + 1 → ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hinv : CentralHalfInvCore r path start s) (hhalf : ¬ IsHalfDisk (cfgAt r (s + 1))) :
    CentralHalfExit r path (s + 1) := by
  classical
  dsimp only [CentralHalfInvCore] at hinv
  obtain ⟨-, hH, -, hr, -, -, -, hno, a, b, hab, hPa, hPb, hray, hcls⟩ := hinv
  set S := cfgAt r s with hSdef
  set x := r.posAt s with hxdef
  set o := center S with hodef
  set ρ := radius S with hρdef
  set S' := cfgAt r (s + 1) with hS'def
  set x' := r.posAt (s + 1) with hx'def
  set v := x a - o with hvdef
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hSne : S.Nonempty := Finset.image_nonempty.2 Finset.univ_nonempty
  have hS'ne : S'.Nonempty := Finset.image_nonempty.2 Finset.univ_nonempty
  have hxin : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hxin' : ∀ k, x' k ∈ S' := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hsed : IsSED S o ρ := isSED_center hSne
  have hxle : ∀ k, dist (x k) o ≤ ρ := fun k => hsed.1 _ (hxin k)
  obtain ⟨haS, hbS, habv⟩ := hab
  have hρ3 : 0 < ρ / 3 := by positivity
  have hv0 : v ≠ 0 := by
    intro h
    have : dist (x a) o = 0 := by rw [dist_eq_norm]; exact norm_eq_zero.2 h
    have h' : dist (x a) o = ρ := haS
    linarith
  have hvb : x b - o = -v := by
    have h : v = -(x b - o) := habv
    rw [h, neg_neg]
  -- a robot moves
  have hmv : ∃ m, x' m ≠ x m := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hhalf
    have hSS : S' = S := by
      show cfgAt r (s + 1) = cfgAt r s
      unfold cfgAt
      rw [show r.posAt (s + 1) = r.posAt s from funext h]
    rw [hSS]; exact hH
  obtain ⟨m, hm⟩ := hmv
  have hfix : ∀ j, j ≠ m → x' j = x j := fun j hj => chx_other r s (Ne.symm hj) hm
  have hnolook : ∀ i, ¬ (r.ev s = .look i ∧ (r.state s).phase i = .idle) := by
    rintro i ⟨h, -⟩
    rcases chx_moved r s m hm with ⟨q, h'⟩ | h' <;> rw [h'] at h <;> cases h
  have hshr : ∀ i, path (s + 1) i ⊆ path s i := fun i => laws.shrink s i (hnolook i)
  have hpos0 : ∀ i, x i ∈ path s i := laws.pos_mem s
  have hpos : ∀ i, x' i ∈ path s i := fun i => hshr i (laws.pos_mem (s + 1) i)
  have hxo : ∀ i, x i ≠ o := fun i => hno i _ (hpos0 i)
  have hx'o : ∀ i, x' i ≠ o := fun i => hno i _ (hpos i)
  have hxne : ∀ i j, i ≠ j → x i ≠ x j := fun i j hij h =>
    Set.disjoint_left.1 (hD s le_rfl (Nat.le_succ s) i j hij) (hpos0 i) (by rw [h]; exact hpos0 j)
  have hxa' : x' a = x a := by
    have := hpos a; rw [hPa] at this; exact this
  have hxb' : x' b = x b := by
    have := hpos b; rw [hPb] at this; exact this
  have hma : m ≠ a := fun h => hm (by rw [h]; exact hxa')
  have hmb : m ≠ b := fun h => hm (by rw [h]; exact hxb')
  -- every path lies in the disk
  have hPball : ∀ i, ∀ q ∈ path s i, dist q o ≤ ρ := by
    intro i q hq
    rcases hcls i with h1 | ⟨-, -, h2⟩ | ⟨-, -, h3, -⟩ | ⟨e, he⟩ |
        ⟨-, -, -, -, y, hy, -, h5, -⟩
    · rw [h1] at hq; rw [Set.mem_singleton_iff.1 hq]; exact hxle i
    · have : dist q o ≤ ρ / 3 := h2 hq
      linarith
    · exact chx_ball_seg (hxle i) (by rw [chx_antiFoot_dist hr (hxo i)]; linarith) (h3 hq)
    · have heo : e ≠ o := by
        intro h; have h' : dist e o = ρ := he.2.1; rw [h, dist_self] at h'; linarith
      exact chx_ball_seg (hxle i) (by rw [chx_antiFoot_dist hr heo]; linarith) (he.2.2.2.2.1 hq)
    · have h' : dist y o = ρ / 3 := hy
      exact chx_ball_seg (hxle i) (by linarith) (h5 hq)
  -- the disk is unchanged
  have hsed' : IsSED S' o ρ := by
    refine ⟨fun z hz => ?_, fun c' ρ' hc' => ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      exact hPball k _ (hpos k)
    · have ha' : x a ∈ S' := hxa' ▸ hxin' a
      have hb' : x b ∈ S' := hxb' ▸ hxin' b
      have hab2 : x a - x b = (2 : ℝ) • v := by
        rw [show x a - x b = (x a - o) - (x b - o) by abel, hvb]; module
      have hd : dist (x a) (x b) = 2 * ρ := by
        have hvn : ‖v‖ = ρ := by
          show ‖x a - o‖ = ρ
          rw [← dist_eq_norm]; exact haS
        rw [dist_eq_norm, hab2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hvn]
      have h := dist_triangle_right (x a) (x b) c'
      rw [hd] at h
      linarith [hc' _ ha', hc' _ hb']
  obtain ⟨hcS', hrS'⟩ := isSED_unique (isSED_center hS'ne) hsed'
  have hcen : center S' = o := hcS'
  have hrad : radius S' = ρ := hrS'
  have hInSED3' : ∀ q, InSED3 S' q ↔ InSED3 S q := by
    intro q; unfold InSED3; rw [hcen, hrad]
  have hInInt3' : ∀ q, InInt3 S' q ↔ InInt3 S q := by
    intro q; unfold InInt3; rw [hcen, hrad]
  have hantiFoot' : antiFoot S' = antiFoot S := by
    funext q; unfold antiFoot; rw [hcen, hrad]
  have htheta' : theta S' = theta S := by
    funext p q; unfold theta; rw [hcen]
  have hantipode' : antipode S' = antipode S := by
    funext q; unfold antipode; rw [hcen]
  -- the principal line is the line of the anchors
  obtain ⟨u0, hu0, hu0S⟩ := hH
  have hdv := chx_dot_pos hv0
  have hcu0 : cross u0 v = 0 := by
    have h1 : cross u0 (x a - o) ≤ 0 := hu0S _ (hxin a)
    have h2 : cross u0 (x b - o) ≤ 0 := hu0S _ (hxin b)
    rw [hvb, chx_cross_negr] at h2
    have h1' : cross u0 v ≤ 0 := h1
    linarith
  have hid : ∀ z, dot v v * cross u0 z = dot v u0 * cross v z := by
    intro z
    have h := hcu0
    simp only [cross, dot] at h ⊢
    linear_combination (v.ofLp 0 * z.ofLp 0 + v.ofLp 1 * z.ofLp 1) * h
  have hkk : dot v u0 ≠ 0 := by
    intro hk
    exact hu0 (chg_zero_of hv0 (by rw [chx_cross_anti, hcu0, neg_zero]) hk)
  have hu : ∃ u : P, (u = v ∨ u = -v) ∧ ∀ k, cross u (x k - o) ≤ 0 := by
    rcases lt_or_gt_of_ne hkk with hk | hk
    · refine ⟨-v, Or.inr rfl, fun k => ?_⟩
      rw [chx_cross_neg]
      have h1 := hid (x k - o)
      have h2 : cross u0 (x k - o) ≤ 0 := hu0S _ (hxin k)
      by_contra hc
      have hc' : cross v (x k - o) < 0 := by linarith
      nlinarith [mul_pos_of_neg_of_neg hk hc', mul_le_mul_of_nonneg_left h2 hdv.le]
    · refine ⟨v, Or.inl rfl, fun k => ?_⟩
      have h1 := hid (x k - o)
      have h2 : cross u0 (x k - o) ≤ 0 := hu0S _ (hxin k)
      by_contra hc
      have hc' : 0 < cross v (x k - o) := lt_of_not_ge hc
      nlinarith [mul_pos hk hc', mul_le_mul_of_nonneg_left h2 hdv.le]
  obtain ⟨u, hu, hux⟩ := hu
  have hu0' : u ≠ 0 := by
    rcases hu with h | h <;> rw [h]
    · exact hv0
    · exact neg_ne_zero.2 hv0
  have hcvu : ∀ p, cross v p = 0 → cross u p = 0 := by
    intro p hp; rcases hu with h | h <;> rw [h]
    · exact hp
    · rw [chx_cross_neg, hp, neg_zero]
  have hcuv : ∀ p, cross u p = 0 → cross v p = 0 := by
    intro p hp; rcases hu with h | h <;> rw [h] at hp
    · exact hp
    · rw [chx_cross_neg] at hp; linarith
  -- both open sides are occupied after the event
  have hex : ∀ u', u' ≠ 0 → ∃ k, 0 < cross u' (x' k - o) := by
    intro u' hu'
    by_contra hne'
    simp only [not_exists, not_lt] at hne'
    apply hhalf
    refine ⟨u', ?_⟩
    unfold IsPrincipalDir
    refine ⟨hu', fun z hz => ?_⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    rw [hcen]; exact hne' k
  have hm_pos : 0 < cross u (x' m - o) := by
    obtain ⟨k1, hk1⟩ := hex u hu0'
    by_cases hk : k1 = m
    · rw [← hk]; exact hk1
    · rw [hfix k1 hk] at hk1; linarith [hux k1]
  obtain ⟨k2, hk2⟩ := hex (-u) (neg_ne_zero.2 hu0')
  rw [chx_cross_neg] at hk2
  have hk2m : k2 ≠ m := by rintro rfl; linarith
  have hk2' : cross u (x k2 - o) < 0 := by rw [← hfix k2 hk2m]; linarith
  -- points of the line
  set T : P → ℝ := fun p => dot v p / dot v v with hTdef
  have hline : ∀ p, cross v p = 0 → p = T p • v := fun p hp => chx_line hv0 hp
  have hT0 : ∀ p, cross v p = 0 → p ≠ 0 → T p ≠ 0 := by
    intro p hp hp0 h
    apply hp0; rw [hline p hp, h, zero_smul]
  have hTsr : ∀ p q, cross v p = 0 → cross v q = 0 → 0 < T p * T q → SameRay ℝ p q := by
    intro p q hp hq h
    rw [hline p hp, hline q hq]
    exact chx_sameRay_mul h
  have hanchor : ∀ p, cross v p = 0 → p ≠ 0 →
      SameRay ℝ p (x a - o) ∨ SameRay ℝ p (x b - o) := by
    intro p hp hp0
    have ht := hT0 p hp hp0
    rw [hline p hp, hvb]
    rcases lt_or_gt_of_ne ht with h | h
    · right
      have := chx_sameRay_mul (v := v) (t := T p) (t' := -1) (by linarith)
      rwa [neg_one_smul] at this
    · left
      have := chx_sameRay_mul (v := v) (t := T p) (t' := 1) (by linarith)
      rwa [one_smul] at this
  have hsub0 : ∀ i, x i - o ≠ 0 := fun i => sub_ne_zero.2 (hxo i)
  have hsub0' : ∀ i, x' i - o ≠ 0 := fun i => sub_ne_zero.2 (hx'o i)
  -- the mover was moving
  rcases chx_event r s m with h | ⟨y, hphs, hph1, hmy⟩
  · exact absurd h hm
  have hPm : path s m = segment ℝ (x m) y := laws.moving s m y hphs
  have hseg_m : ∀ z, cross u (z - o) = 0 → path s m ⊆ segment ℝ (x m) z → False := by
    intro z hz hsub
    have := chx_seg_nonpos (hsub (hpos m)) (hux m) hz.le
    linarith
  have hcaseB_m : ∀ e, ¬ CentralHalfCaseBCore S x (path s) v m e := by
    intro e he
    have heo : e ≠ o := by
      intro h; have h' : dist e o = ρ := he.2.1; rw [h, dist_self] at h'; linarith
    obtain ⟨c, -, hc⟩ := chx_antiFoot_ray hr heo
    refine hseg_m (antiFoot S e) ?_ he.2.2.2.2.1
    rw [hc, chx_cross_smul, hcvu _ he.2.2.1, mul_zero]
  have hxm_line : cross u (x m - o) = 0 := by
    by_contra hne'
    have hlt : cross u (x m - o) < 0 := lt_of_le_of_ne (hux m) hne'
    obtain ⟨q, hq, hq0⟩ := chx_ivt hlt hm_pos
    have hqP : q ∈ path s m := by
      rw [hPm]; exact (convex_segment (x m) y).segment_subset (left_mem_segment ℝ _ _) hmy hq
    have hq0' : q - o ≠ 0 := sub_ne_zero.2 (hno m q hqP)
    have hfin : SameRay ℝ (x m - o) (q - o) := by
      rcases hanchor (q - o) (hcuv _ hq0) hq0' with h | h
      · rcases (hray m a hma q hqP (x a) (by rw [hPa]; rfl) h).1 with h' | ⟨e, he, -⟩
        · exact h'
        · exact absurd he (hcaseB_m e)
      · rcases (hray m b hmb q hqP (x b) (by rw [hPb]; rfl) h).1 with h' | ⟨e, he, -⟩
        · exact h'
        · exact absurd he (hcaseB_m e)
    exact hne' (chx_sr_zero hfin.symm hq0' (hsub0 m) hq0)
  have hxm_v : cross v (x m - o) = 0 := hcuv _ hxm_line
  -- the mover is a class-5 turn
  rcases hcls m with h1 | ⟨h2c, -, -⟩ | ⟨-, -, h3, -⟩ | ⟨e, he⟩ |
      ⟨-, hmin, hmcl, hmK1, y5, hy5, hth5, hm5seg, w, hw, hwy5, -, -, -⟩
  · have := hpos m; rw [h1] at this; exact absurd this hm
  · exfalso; apply h2c
    rcases hanchor _ hxm_v (hsub0 m) with h | h
    · exact ⟨x a, hxin a, hxne m a hma, h⟩
    · exact ⟨x b, hxin b, hxne m b hmb, h⟩
  · exfalso
    obtain ⟨c, -, hc⟩ := chx_antiFoot_ray hr (hxo m)
    exact hseg_m _ (by rw [hc, chx_cross_smul, hxm_line, mul_zero]) h3
  · exact absurd he (hcaseB_m e)
  have hy5d : dist y5 o = ρ / 3 := hy5
  have hy5o : y5 ≠ o := by intro h; rw [h, dist_self] at hy5d; linarith
  have hmin' : dist (x m) o ≤ ρ / 3 := hmin
  have hx'm_seg : x' m ∈ segment ℝ (x m) y5 := hm5seg (hpos m)
  have hwu : w = u := by
    obtain ⟨β, h0, -, hc, -⟩ := chx_seg (u := u) (o := o) hx'm_seg
    rw [hxm_line, mul_zero, zero_add] at hc
    have hyu : 0 < cross u (y5 - o) := by
      by_contra hn; have hn := not_lt.1 hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hn]
    rcases hw with h | h <;> rcases hu with h' | h'
    · rw [h, h']
    · exfalso; rw [h] at hwy5; rw [h', chx_cross_neg] at hyu; linarith
    · exfalso; rw [h, chx_cross_neg] at hwy5; rw [h'] at hyu; linarith
    · rw [h, h']
  have hdm : ∀ k, InSED3 S (x k) → ¬ OnSEC S (x k) := by
    intro k hk hk'
    have h1 : dist (x k) o ≤ ρ / 3 := hk
    have h2 : dist (x k) o = ρ := hk'
    linarith
  -- no case-B transfer coexists with the turn of `m` (K1)
  have hnoB : ∀ i e, ¬ CentralHalfCaseBCore S x (path s) v i e := by
    rintro i e ⟨-, heC, hev, hiv, -, hmin2⟩
    have heC' : dist e o = ρ := heC
    have heo : e ≠ o := by intro h; rw [h, dist_self] at heC'; linarith
    have him : i ≠ m := by rintro rfl; exact hiv hxm_v
    have hbad : ∀ j, j ≠ i → x j ≠ e → SameRay ℝ (e - o) (x j - o) → False := by
      intro j hji hje hsr
      have h0 : theta S e (x j) = 0 := chx_theta_zero hsr heo (hxo j)
      have h1 := (hmin2 j hji hje).1
      rw [h0] at h1
      have h2 : theta S e (x i) = 0 :=
        le_antisymm h1 (EuclideanGeometry.angle_nonneg _ _ _)
      obtain ⟨c, -, hc⟩ := chx_theta_eq_zero h2
      apply hiv
      show cross v (x i - o) = 0
      rw [hc, chx_cross_smul, hev, mul_zero]
    have hxme : x m ≠ e := by
      intro h; apply hdm m hmin; show dist (x m) o = ρ; rw [h]; exact heC'
    have hTe := hT0 _ hev (sub_ne_zero.2 heo)
    have hTm := hT0 _ hxm_v (hsub0 m)
    rcases lt_or_ge 0 (T (e - o) * T (x m - o)) with hp | hp
    · exact hbad m (Ne.symm him) hxme (hTsr _ _ hev hxm_v hp)
    have hp' : T (e - o) * T (x m - o) < 0 :=
      lt_of_le_of_ne hp (mul_ne_zero hTe hTm)
    rcases hmK1 with ⟨k, hkv, hkS, hknr⟩ | hall
    · have hTk := hT0 _ hkv (hsub0 k)
      have hq : T (x k - o) * T (x m - o) < 0 := by
        rcases lt_or_ge 0 (T (x k - o) * T (x m - o)) with h | h
        · exact absurd (hTsr _ _ hkv hxm_v h) hknr
        · exact lt_of_le_of_ne h (mul_ne_zero hTk hTm)
      have hek : 0 < T (e - o) * T (x k - o) := chx_two hp' hq
      have hki : k ≠ i := by rintro rfl; exact hiv hkv
      have hke : x k ≠ e := by intro h; apply hkS; show dist (x k) o = ρ; rw [h]; exact heC'
      exact hbad k hki hke (hTsr _ _ hev hkv hek)
    · exact hiv (hall i him).1
  -- the remaining turns: at most one besides `m`
  have hmut : ∀ i j, i ≠ j →
      (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) →
      (∀ k, k ≠ j → SameRay ℝ (x k - o) (x j - o) → dist (x j) o < dist (x k) o) →
      SameRay ℝ (x i - o) (x j - o) → False := by
    intro i j hij hi hj hs
    have h1 := hi j (Ne.symm hij) hs.symm
    have h2 := hj i hij hs
    linarith
  have hpair : ∀ i j, i ≠ j →
      (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) →
      (∀ k, k ≠ j → SameRay ℝ (x k - o) (x j - o) → dist (x j) o < dist (x k) o) →
      cross v (x i - o) = 0 → cross v (x j - o) = 0 → T (x i - o) * T (x j - o) < 0 := by
    intro i j hij hi hj hiv hjv
    rcases lt_or_ge 0 (T (x i - o) * T (x j - o)) with h | h
    · exact absurd (hTsr _ _ hiv hjv h) (fun hs => hmut i j hij hi hj hs)
    · exact lt_of_le_of_ne h (mul_ne_zero (hT0 _ hiv (hsub0 i)) (hT0 _ hjv (hsub0 j)))
  have hQcl : ∀ i, i ≠ m → path s i ≠ {x i} → cross v (x i - o) = 0 → InSED3 S (x i) →
      ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o := by
    intro i him hne' hiv hin
    rcases hcls i with h1 | ⟨h2c, -, -⟩ | ⟨-, h3n, -⟩ | ⟨e, he⟩ | ⟨-, -, h5cl, -⟩
    · exact absurd h1 hne'
    · exfalso; apply h2c
      have hia : i ≠ a := by rintro rfl; exact hne' hPa
      have hib : i ≠ b := by rintro rfl; exact hne' hPb
      rcases hanchor _ hiv (hsub0 i) with h | h
      · exact ⟨x a, hxin a, hxne i a hia, h⟩
      · exact ⟨x b, hxin b, hxne i b hib, h⟩
    · exact absurd hin h3n
    · exact absurd he (hnoB i e)
    · exact h5cl
  have hsx : ∃ sx : Fin n, ∀ i, i ≠ m → path s i ≠ {x i} → cross v (x i - o) = 0 →
      InSED3 S (x i) → i = sx := by
    by_cases h : ∃ i, i ≠ m ∧ path s i ≠ {x i} ∧ cross v (x i - o) = 0 ∧ InSED3 S (x i)
    · obtain ⟨i0, h0m, h0n, h0v, h0s⟩ := h
      refine ⟨i0, fun i him hne' hiv hin => ?_⟩
      by_contra hii
      have c1 := hpair m i (Ne.symm him) hmcl (hQcl i him hne' hiv hin) hxm_v hiv
      have c2 := hpair m i0 (Ne.symm h0m) hmcl (hQcl i0 h0m h0n h0v h0s) hxm_v h0v
      have c3 := hpair i i0 hii (hQcl i him hne' hiv hin) (hQcl i0 h0m h0n h0v h0s) hiv h0v
      exact chx_three c1 c2 c3
    · exact ⟨m, fun i him hne' hiv hin => absurd ⟨i, him, hne', hiv, hin⟩ h⟩
  obtain ⟨sx, hsx⟩ := hsx
  -- the path of the mover after the event
  have hy_pos : 0 < cross u (y - o) := by
    obtain ⟨β, h0, -, hc, -⟩ := chx_seg (u := u) (o := o) hmy
    rw [hxm_line, mul_zero, zero_add] at hc
    by_contra hn; have hn := not_lt.1 hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hn]
  have hP'm_pos : ∀ q ∈ path (s + 1) m, 0 < cross u (q - o) := by
    intro q hq
    rcases hph1 with hidle | hmov
    · rw [laws.idle (s + 1) m hidle] at hq
      rw [Set.mem_singleton_iff.1 hq]; exact hm_pos
    · rw [laws.moving (s + 1) m y hmov] at hq
      exact chx_seg_pos hq hm_pos hy_pos
  have hfinal : ∀ i q, q ∈ path (s + 1) i → SameRay ℝ (x i - o) (q - o) →
      SameRay ℝ (x' i - o) (q - o) := by
    intro i q hq h
    by_cases him : i = m
    · exfalso
      rw [him] at hq h
      have hqp := hP'm_pos q hq
      have hq0 : q - o ≠ 0 := by intro h0; rw [h0] at hqp; simp [cross] at hqp
      have := chx_sr_zero h (hsub0 m) hq0 hxm_line
      linarith
    · rw [hfix i him]; exact h
  have hClosest : ∀ i, i ≠ m → path s i ≠ {x i} → cross v (x i - o) = 0 →
      (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) →
      ClosestCoRadial S' (x i) := by
    intro i him hne' hiv hcl
    have hia : i ≠ a := by rintro rfl; exact hne' hPa
    have hib : i ≠ b := by rintro rfl; exact hne' hPb
    refine ⟨?_, fun z hz ⟨hzne, hsr⟩ => ?_⟩
    · rcases hanchor _ hiv (hsub0 i) with h | h
      · exact ⟨x a, hxa' ▸ hxin' a, hxne i a hia, by rw [hcen]; exact h⟩
      · exact ⟨x b, hxb' ▸ hxin' b, hxne i b hib, by rw [hcen]; exact h⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hcen] at hsr ⊢
      by_cases hk : k = m
      · exfalso
        rw [hk] at hsr
        have := chx_sr_zero hsr (hsub0 i) (hsub0' m) (hcvu _ hiv)
        linarith
      · have hxk : r.posAt (s + 1) k = x k := hfix k hk
        rw [hxk] at hzne hsr ⊢
        exact hcl k (fun h => hzne (by rw [h])) hsr.symm
  -- the exit certificate
  have hx'm_in : dist (x' m) o ≤ ρ / 3 := chx_ball_seg hmin' hy5d.le hx'm_seg
  show CentralHalfExit r path (s + 1)
  dsimp only [CentralHalfExit]
  rw [← hS'def, ← hx'def]
  refine ⟨hhalf, ?_, by rw [hrad]; exact hr, ⟨m, (hInSED3' _).2 hx'm_in⟩, ?_, ?_, a, b, sx, ?_, ?_⟩
  · intro h
    unfold IsCentral at h
    rw [hcen] at h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    exact hx'o k hk
  · intro i j hij q hq q' hq' hsr
    rw [hcen] at hsr ⊢
    obtain ⟨h1, h2⟩ := hray i j hij q (hshr i hq) q' (hshr j hq') hsr
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | ⟨e, he, -⟩
      · exact hfinal i q hq h1
      · exact absurd he (hnoB i e)
    · rcases h2 with h2 | ⟨e, he, -⟩
      · exact hfinal j q' hq' h2
      · exact absurd he (hnoB j e)
  · intro i q hq
    rw [hcen]; exact hno i q (hshr i hq)
  · unfold Antipodal OnSEC
    rw [hcen, hrad, hxa', hxb']
    exact ⟨haS, hbS, habv⟩
  · intro i
    by_cases him : i = m
    · rw [him]
      rcases hph1 with hidle | hmov
      · left; exact laws.idle (s + 1) m hidle
      have hP'm : path (s + 1) m = segment ℝ (x' m) y := laws.moving (s + 1) m y hmov
      by_cases hxy : x' m = y
      · left; rw [hP'm, hxy, segment_same]
      right; left
      refine ⟨?_, ?_, fun q hq => (hInSED3' q).2 (chx_ball_seg hmin' hy5d.le (hm5seg (hshr m hq)))⟩
      · rintro ⟨z, hz, hzne, hsr⟩
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        rw [hcen] at hsr
        by_cases hk : k = m
        · rw [hk] at hzne; exact hzne rfl
        · rw [show r.posAt (s + 1) k = x k from hfix k hk] at hsr
          have := chx_sr_pos hsr (hsub0' m) (hsub0 k) hm_pos
          linarith [hux k]
      · have hyP : y ∈ path s m := by rw [hPm]; exact right_mem_segment ℝ _ _
        have hyd : dist y o ≤ ρ / 3 := chx_ball_seg hmin' hy5d.le (hm5seg hyP)
        exact (hInInt3' _).2 (chx_ball_open hρ3 hmin' hyd hmy hm hxy)
    have hxi : x' i = x i := hfix i him
    by_cases hsing : path (s + 1) i = {x' i}
    · left; exact hsing
    have hPi : path s i ≠ {x i} := by
      intro h
      apply hsing
      apply Set.Subset.antisymm
      · rw [hxi, ← h]; exact hshr i
      · rw [Set.singleton_subset_iff]; exact laws.pos_mem _ _
    rcases hcls i with h1 | ⟨h2c, h2i, h2s⟩ | ⟨h3v, h3n, h3s, h3cl⟩ | ⟨e, he⟩ |
        ⟨h5v, h5in, h5cl, -, y', hy', hth', h5s, w', hw', hwy', -, h5uniq, h5th⟩
    · exact absurd h1 hPi
    · right; left
      refine ⟨?_, (hInInt3' _).2 (by rw [hxi]; exact h2i), fun q hq => (hInSED3' q).2 (h2s (hshr i hq))⟩
      rw [hxi]
      rintro ⟨z, hz, hzne, hsr⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hcen] at hsr
      by_cases hk : k = m
      · rw [hk] at hsr
        have := chx_sr_nonpos hsr (hsub0 i) (hsub0' m) (hux i)
        linarith
      · rw [show r.posAt (s + 1) k = x k from hfix k hk] at hzne hsr
        exact h2c ⟨x k, hxin k, hzne, hsr⟩
    · right; right; right
      rw [hxi, hxa', hcen, hantiFoot']
      exact ⟨hClosest i him hPi h3v h3cl, h3v, fun h => h3n ((hInSED3' _).1 h),
        (hshr i).trans h3s⟩
    · exact absurd he (hnoB i e)
    · right; right; left
      have hisx : i = sx := hsx i him hPi h5v h5in
      refine ⟨hisx, ?_⟩
      rw [← hisx]
      have hy'd : dist y' o = ρ / 3 := hy'
      have hy'o : y' ≠ o := by intro h; rw [h, dist_self] at hy'd; linarith
      have hin' : dist (x i) o ≤ ρ / 3 := h5in
      have hw'u : w' = u ∨ w' = -u := by
        rcases hw' with h | h <;> rcases hu with h' | h'
        · left; rw [h, h']
        · right; rw [h, h', neg_neg]
        · right; rw [h, h']
        · left; rw [h, h']
      refine ⟨?_, ?_, ?_, w', ?_, ?_, ?_⟩
      · rw [hxa', hcen, hxi]; exact h5v
      · rw [hxi]; exact hClosest i him hPi h5v h5cl
      · intro q hq
        exact (hInSED3' q).2 (chx_ball_seg hin' hy'd.le (h5s (hshr i hq)))
      · rw [hxa', hcen]; exact hw'
      · intro q hq hqx
        rw [hxi] at hqx ⊢
        rw [hcen, htheta']
        have hqs := h5s (hshr i hq)
        obtain ⟨β, h0, -, hc, hβ⟩ := chx_seg (u := w') (o := o) hqs
        have hw'i : cross w' (x i - o) = 0 := by
          rcases hw' with h | h <;> rw [h]
          · exact h5v
          · rw [chx_cross_neg, h5v, neg_zero]
        refine ⟨?_, (chx_theta_seg (hxo i) hy'o hqs).trans hth'.le⟩
        rw [hc, hw'i, mul_zero, zero_add]
        exact mul_pos (hβ hqx) hwy'
      · rw [hcen, htheta', hantipode', hxi]
        rcases hw'u with hwu' | hwu'
        · refine ⟨m, by rw [hwu']; exact hm_pos, fun j hj => ?_, ?_⟩
          · by_contra hjm
            rw [hwu', hfix j hjm] at hj
            linarith [hux j]
          · have hp := hpair m i (Ne.symm him) hmcl h5cl hxm_v h5v
            obtain ⟨hc0, hce⟩ := chx_opp (v := v) (mul_comm (T (x m - o)) _ ▸ hp)
            have hant : antipode S (x i) - o = (-T (x i - o) / T (x m - o)) • (x m - o) := by
              have e1 : antipode S (x i) - o = -(x i - o) := by
                show center S - (x i - center S) - center S = -(x i - center S)
                abel
              rw [e1]
              conv_lhs => rw [hline _ h5v]
              rw [hce, ← hline _ hxm_v]
            rw [chx_theta_ray hc0 hant]
            exact (chx_theta_seg (hxo m) hy5o hx'm_seg).trans hth5.le
        · refine ⟨k2, ?_, fun j hj => ?_, ?_⟩
          · rw [hwu', chx_cross_neg]; linarith
          · have hjm : j ≠ m := by
              rintro rfl
              rw [hwu', chx_cross_neg] at hj
              linarith
            rw [hfix j hjm] at hj
            exact h5uniq j k2 hj (by rw [hwu', chx_cross_neg]; linarith)
          · rw [hfix k2 hk2m]
            exact h5th k2 (by rw [hwu', chx_cross_neg]; linarith) (x k2) (hpos0 k2)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
