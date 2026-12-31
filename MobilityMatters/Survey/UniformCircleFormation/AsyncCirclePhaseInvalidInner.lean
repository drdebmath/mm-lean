module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSub
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrMove
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrDistSq
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CoradialRegularOnsecCommon

@[expose] public section

/-!
# Uniform circle formation in ASYNC: emptying the interior of SED/3

Source: [Flocchini2017Uniform], Theorem 5.2.5 and Lemma 5.3.3, pp. 57–58.

While some robot lies strictly inside `SED/3`, Algorithm UCF (Move All to SEC, or the identical
first test of Valid and Ready; Waiting is impossible) sends exactly the robots strictly inside
`SED/3` radially to their anti-footprints on `SEC/3` and keeps every other robot still. Over the
event run every robot stays on its radial track and its pending *Move* ends on it, so the smallest
enclosing disk is kept (all points of `SEC` stay), and the positions are positive radial scalings
of the start, which keep noncentral, non-Half-disk and non-Co-radial. Regular and Pre-regular sets
(Theorem 5.2.5, `preRegular_not_inSED3`) have nobody inside `SED/3`, so every *Look* commands the
fixed anti-footprint. The non-rigid motion (`delta = 1`) and fairness bring every track to its end
(`cautious_reaches_endpoints` with the single stop `0`); at the first state with nobody strictly
inside, every pending *Move* ends at the robot's position (frozen). The stub's hypotheses
`hr` and `hp` (not Regular, not Pre-regular at the start) are not needed by the proof.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.3, inner-disk phase | `invalid_inner_finishes` | PROVED |
| procedure Move All to SEC p. 35 during the phase | `iif_genDest` | PROVED |
| §4.1 p. 19: the SED is kept when the points of SEC stay | `iif_sed_keep` | PROVED |
| radial tracks: disk, scalings, anti-footprints | `iif_track`, `iif_cfg` | PROVED |
| positive radial scalings keep the classes | `iif_classes` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-! ## Helpers (copies of `chg_*` from `AsyncCircleLookCentralHalfGeometry`, kept local for the
closure) -/

/-- Squared distance from `x` to the point `c + t • d`, expanded about `c`: the term `dist x c ^ 2` is the distance at `t = 0`, `- 2 * t * dot d (x - c)` is the linear term in `t`, and `t ^ 2 * dot d d` is the quadratic term. No hypothesis is needed beyond the types of the arguments. -/
theorem iif_dist_sq (x c d : P) (t : ℝ) :
    dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d := by
  exact ucf_dist_sq_add_smul x c d t

/-- The dot product of a point `d` with itself is nonnegative, since `dot d d` is the sum of the squares of its coordinates. No hypothesis is needed. -/
theorem iif_dot_self_nonneg (d : P) : 0 ≤ dot d d := by
  unfold dot; nlinarith [mul_self_nonneg (d.ofLp 0), mul_self_nonneg (d.ofLp 1)]

/-- No direction is strictly outward from every boundary point of a smallest enclosing disk. If `h : IsSED S c r` and `hd` says `0 < dot d (e - c)` for every `e ∈ S` with `dist e c = r` (that is, `d` points strictly outward from `c` at each point of the disk on its boundary), then this is impossible. -/
theorem iif_move {S : Finset P} {c d : P} {r : ℝ} (h : IsSED S c r)
    (hd : ∀ e ∈ S, dist e c = r → 0 < dot d (e - c)) : False := by
  exact ucf_move h hd

/-- A subset of a set with a smallest enclosing disk keeps that disk, provided it keeps every boundary point. If `h : IsSED S c r`, `hE : E ⊆ S`, and `hEall` puts every `x ∈ S` with `dist x c = r` into `E`, then `IsSED E c r`. -/
theorem iif_sed_sub {S E : Finset P} {c : P} {r : ℝ} (h : IsSED S c r) (hE : E ⊆ S)
    (hEall : ∀ x ∈ S, dist x c = r → x ∈ E) : IsSED E c r :=
  ucf_sed_sub h hE hEall

/-- The smallest enclosing disk is kept when the points of `SEC` stay and no point leaves the
disk (thin application of `dupCoradial_sed_keep`). -/
theorem iif_sed_keep {S S' : Finset P} (hS : S.Nonempty)
    (hin : ∀ y ∈ S', dist y (center S) ≤ radius S) (hsec : ∀ y ∈ S, OnSEC S y → y ∈ S') :
    center S' = center S ∧ radius S' = radius S := by
  exact dupCoradial_sed_keep hS hin hsec

/-- Every vertex of a Regular configuration is on its SEC (thin application of `dupCoradial_regular_onSEC`). -/
theorem iif_regular_onSEC {S : Finset P} (hn : 5 ≤ S.card) (h : IsRegular S) :
    ∀ q ∈ S, OnSEC S q := by
  exact dupCoradial_regular_onSEC hn h

/-- Algorithm UCF while someone is strictly inside `SED/3` (copy of
`innerDisk_genDest_at_entry`). -/
theorem iif_genDest {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {S : Finset P} (hr : ¬ IsRegular S) (hp : ¬ IsPreRegular S)
    (hc : ¬ IsCentral S) (hh : ¬ IsHalfDisk S) (hco : ¬ IsCoRadial S)
    (hi : ∃ x ∈ S, InInt3 S x) (x : P) :
    genDest W Fs Cr S x = {if InInt3 S x then antiFoot S x else x} := by
  have hw : ¬ IsWaiting S := fun h => by
    obtain ⟨y, hy, hi⟩ := hi
    exact h.1 y hy hi
  have hs : genStep W Fs Cr S x = {if InInt3 S x then antiFoot S x else x} := by
    by_cases hv : IsValid S ∧ IsReady S <;> by_cases hx : InInt3 S x <;>
      simp [genStep, readyDest, moveAllToSEC, hr, hp, hc, hh, hco, hi, hw, hv, hx]
  simp [genDest, hs, orStay]

/-! ## Radial tracks -/

/-- A point `y` on the segment from `x` to the ray point `E = c + k • (x - c)` is a radial rescaling of `x` about `c`. There is an `s` with `0 ≤ s ≤ 1` such that `y - c = (1 + s * (k - 1)) • (x - c)`: the factor interpolates from `1` at `y = x` to `k` at `y = E`. -/
theorem iif_seg_ray {c x E y : P} {k : ℝ} (hE : E = c + k • (x - c)) (hy : y ∈ segment ℝ x E) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y - c = (1 + s * (k - 1)) • (x - c) := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hy
  refine ⟨q, hq, by linarith, ?_⟩
  obtain rfl : p = 1 - q := by linarith
  rw [hE]
  module

/-- Segments towards a common endpoint `E` are nested. If `y` lies on the segment from `x` to `E`, `p` lies on the segment from `y` to `E`, and `y'` lies on the segment from `y` to `p`, then `y'` also lies on the segment from `x` to `E`, and `p` lies on the segment from `y'` to `E`. -/
theorem iif_seg_step {x y p y' E : P} (hy : y ∈ segment ℝ x E) (hp : p ∈ segment ℝ y E)
    (hy' : y' ∈ segment ℝ y p) : y' ∈ segment ℝ x E ∧ p ∈ segment ℝ y' E := by
  rw [mem_segment_iff_wbtw] at hy hp hy' ⊢
  rw [mem_segment_iff_wbtw]
  have h1 : Wbtw ℝ y y' E := hp.trans_left hy'
  exact ⟨hy.trans_right h1, hp.trans_left_right hy'⟩

/-- Distance to the endpoint `E` does not increase along a segment towards `E`. If `y'` lies on the segment from `y` to `E`, then `dist y' E ≤ dist y E`. -/
theorem iif_dist_le {y y' E : P} (h : y' ∈ segment ℝ y E) : dist y' E ≤ dist y E := by
  have := (convex_closedBall E (dist y E)).segment_subset (Metric.mem_closedBall.2 le_rfl)
    (Metric.mem_closedBall_self dist_nonneg) h
  exact Metric.mem_closedBall.1 this

/-- The cross product is linear in its second argument: `cross v (k • w) = k * cross v w` for a scalar `k` and points `v w`. No hypothesis is needed. -/
theorem iif_cross_smul (k : ℝ) (v w : P) : cross v (k • w) = k * cross v w := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-- The radial point at distance `ρ` from `c` on the ray through a point is independent of which point on the ray is used. If `0 < α` and `y - c = α • (x - c)`, so `y` is a positive rescaling of `x` about `c`, then `c + (ρ / dist y c) • (y - c)` equals `c + (ρ / dist x c) • (x - c)`. -/
theorem iif_af_scale {c x y : P} {α ρ : ℝ} (hα : 0 < α)
    (h : y - c = α • (x - c)) :
    c + (ρ / dist y c) • (y - c) = c + (ρ / dist x c) • (x - c) := by
  have hdy : dist y c = α * dist x c := by
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_pos hα, ← dist_eq_norm]
  rw [hdy, h, smul_smul, mul_comm α (dist x c), ← div_div, div_mul_cancel₀ _ hα.ne']

/-- A point on the track from a point strictly inside `SED/3` to its anti-footprint. -/
theorem iif_track {I : Finset P} {x y : P} (hx : x ≠ center I) (hin : InInt3 I x)
    (hy : y ∈ segment ℝ x (antiFoot I x)) :
    ∃ α : ℝ, 1 ≤ α ∧ y - center I = α • (x - center I) ∧
      dist y (center I) ≤ radius I / 3 ∧
      (dist y (center I) < radius I / 3 ↔ y ≠ antiFoot I x) := by
  have hd : 0 < dist x (center I) := dist_pos.2 hx
  have hin' : dist x (center I) < radius I / 3 := hin
  obtain ⟨k, hkdef⟩ : ∃ k, k = radius I / 3 / dist x (center I) := ⟨_, rfl⟩
  have hAF : antiFoot I x = center I + k • (x - center I) := by rw [hkdef]; rfl
  have hk : 1 < k := by rw [hkdef, lt_div_iff₀ hd]; linarith
  have hkd : k * dist x (center I) = radius I / 3 := by rw [hkdef]; exact div_mul_cancel₀ _ hd.ne'
  obtain ⟨s, hs0, hs1, hys⟩ := iif_seg_ray hAF hy
  have hs' : 0 ≤ s * (k - 1) := mul_nonneg hs0 (by linarith)
  have hdy : dist y (center I) = (1 + s * (k - 1)) * dist x (center I) := by
    rw [dist_eq_norm, hys, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
      ← dist_eq_norm]
  have hαk : 1 + s * (k - 1) ≤ k := by
    nlinarith [mul_le_mul_of_nonneg_right hs1 (by linarith : (0 : ℝ) ≤ k - 1)]
  have hρ : 0 ≤ radius I / 3 := by linarith [dist_nonneg (x := x) (y := center I)]
  refine ⟨1 + s * (k - 1), by linarith, hys, ?_, ?_⟩
  · rw [hdy, ← hkd]; exact mul_le_mul_of_nonneg_right hαk hd.le
  · constructor
    · intro hlt heq
      have h3 : dist (antiFoot I x) (center I) = radius I / 3 := pc_radial_dist hd hρ
      rw [heq] at hlt
      linarith
    · intro hne
      by_contra hge
      push Not at hge
      apply hne
      have hα : 1 + s * (k - 1) = k := by
        apply le_antisymm hαk
        have : k * dist x (center I) ≤ (1 + s * (k - 1)) * dist x (center I) := by
          rw [← hdy, hkd]; exact hge
        exact le_of_mul_le_mul_right this hd
      have : y - center I = antiFoot I x - center I := by
        rw [hys, hα, hAF, add_sub_cancel_left]
      exact sub_left_inj.mp this

/-- Positions on the radial tracks keep the disk; they are positive scalings of the start, and a
robot is strictly inside `SED/3` exactly when it is short of the end of its track. -/
theorem iif_cfg {n : ℕ} {S T : Finset P} {a b E : Fin n → P}
    (hS : S = Finset.univ.image a) (hT : T = Finset.univ.image b) (hSne : S.Nonempty)
    (hne : ∀ i, a i ≠ center S)
    (hE : ∀ i, E i = if InInt3 S (a i) then antiFoot S (a i) else a i)
    (hb : ∀ i, b i ∈ segment ℝ (a i) (E i)) :
    center T = center S ∧ radius T = radius S ∧
      (∀ i, ∃ α : ℝ, 0 < α ∧ b i - center S = α • (a i - center S)) ∧
      ∀ i, (InInt3 T (b i) ↔ b i ≠ E i) ∧ (InInt3 T (b i) → antiFoot T (b i) = E i) := by
  have hsed := isSED_center hSne
  have hpt : ∀ i, (InInt3 S (a i) → ∃ α : ℝ, 1 ≤ α ∧ b i - center S = α • (a i - center S) ∧
      dist (b i) (center S) ≤ radius S / 3 ∧
      (dist (b i) (center S) < radius S / 3 ↔ b i ≠ antiFoot S (a i))) ∧
      (¬ InInt3 S (a i) → b i = a i) := by
    intro i
    constructor
    · intro h
      have := hb i
      rw [hE i, ite_eq_left h] at this
      exact iif_track (hne i) h this
    · intro h
      have := hb i
      rw [hE i, ite_eq_right h, segment_same] at this
      exact this
  have hR0 : 0 ≤ radius S := by
    obtain ⟨x, hx⟩ := hSne
    linarith [hsed.1 x hx, dist_nonneg (x := x) (y := center S)]
  have hin : ∀ y ∈ T, dist y (center S) ≤ radius S := by
    intro y hy
    rw [hT] at hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    by_cases h : InInt3 S (a i)
    · obtain ⟨α, -, -, hd, -⟩ := (hpt i).1 h
      linarith
    · rw [(hpt i).2 h]
      exact hsed.1 _ (by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hsec : ∀ y ∈ S, OnSEC S y → y ∈ T := by
    intro y hy hon
    rw [hS] at hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have h : ¬ InInt3 S (a i) := by
      unfold InInt3
      unfold OnSEC at hon
      linarith
    rw [hT, ← (hpt i).2 h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hcT, hrT⟩ := iif_sed_keep hSne hin hsec
  refine ⟨hcT, hrT, ?_, ?_⟩
  · intro i
    by_cases h : InInt3 S (a i)
    · obtain ⟨α, hα, he, -⟩ := (hpt i).1 h
      exact ⟨α, by linarith, he⟩
    · exact ⟨1, one_pos, by rw [(hpt i).2 h, one_smul]⟩
  · intro i
    have hT3 : InInt3 T (b i) ↔ dist (b i) (center S) < radius S / 3 := by
      unfold InInt3; rw [hcT, hrT]
    by_cases h : InInt3 S (a i)
    · obtain ⟨α, hα, he, -, hiff⟩ := (hpt i).1 h
      rw [hE i, ite_eq_left h, hT3]
      refine ⟨hiff, fun _ => ?_⟩
      unfold antiFoot
      rw [hcT, hrT]
      exact iif_af_scale (by linarith) he
    · have hbi := (hpt i).2 h
      have hn3 : ¬ InInt3 T (b i) := by rw [hT3, hbi]; exact h
      rw [hE i, ite_eq_right h]
      exact ⟨iff_of_false hn3 (fun h' => h' hbi), fun h' => (hn3 h').elim⟩

/-- Positive radial scalings about the kept centre keep noncentral, non-Half-disk and
non-Co-radial. -/
theorem iif_classes {n : ℕ} {S T : Finset P} {a b : Fin n → P}
    (hS : S = Finset.univ.image a) (hT : T = Finset.univ.image b) (ha : Function.Injective a)
    (hcT : center T = center S)
    (hα : ∀ i, ∃ α : ℝ, 0 < α ∧ b i - center S = α • (a i - center S))
    (hc : ¬ IsCentral S) (hh : ¬ IsHalfDisk S) (hco : ¬ IsCoRadial S) :
    ¬ IsCentral T ∧ ¬ IsHalfDisk T ∧ ¬ IsCoRadial T := by
  have memS : ∀ i, a i ∈ S := fun i => by
    rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have memT : ∀ i, b i ∈ T := fun i => by
    rw [hT]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold IsCentral at h
    rw [hcT, hT] at h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    obtain ⟨α, hα0, he⟩ := hα i
    rw [hi, sub_self] at he
    have hai : a i = center S := by
      rcases smul_eq_zero.1 he.symm with h0 | h0
      · exact absurd h0 hα0.ne'
      · exact sub_eq_zero.1 h0
    apply hc
    unfold IsCentral
    rw [← hai]
    exact memS i
  · intro h
    unfold IsHalfDisk IsPrincipalDir at h
    obtain ⟨v, hv0, hv⟩ := h
    apply hh
    unfold IsHalfDisk IsPrincipalDir
    refine ⟨v, hv0, fun x hx => ?_⟩
    rw [hS] at hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨α, hα0, he⟩ := hα i
    have h1 := hv (b i) (memT i)
    rw [hcT, he, iif_cross_smul] at h1
    by_contra hpos
    push Not at hpos
    exact absurd h1 (not_le.2 (mul_pos hα0 hpos))
  · intro h
    unfold IsCoRadial IsCoRadialPt CoRadialWith at h
    obtain ⟨x, hx, y, hy, hxy, hray⟩ := h
    rw [hT] at hx hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    apply hco
    unfold IsCoRadial IsCoRadialPt CoRadialWith
    obtain ⟨α, hα0, hi⟩ := hα i
    obtain ⟨β, hβ0, hj⟩ := hα j
    refine ⟨a i, memS i, a j, memS j, fun he => hxy (by rw [ha he]), ?_⟩
    rw [hcT, hi, hj] at hray
    have := (hray.pos_smul_left (inv_pos.2 hα0)).pos_smul_right (inv_pos.2 hβ0)
    rwa [smul_smul, inv_mul_cancel₀ hα0.ne', one_smul, smul_smul, inv_mul_cancel₀ hβ0.ne',
      one_smul] at this

/-- From a frozen Invalid set, the inner-disk phase reaches a frozen noncentral set
with nobody strictly inside SED/3. -/
theorem invalid_inner_finishes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg))
    (hI : ∀ s, Function.Injective (r.posAt s)) (hF : r.Fair) {u : ℕ}
    (hz : FrozenAt r u) (hi : IsInvalid (cfgAt r u)) (hr : ¬ IsRegular (cfgAt r u))
    (hp : ¬ IsPreRegular (cfgAt r u)) (hc : ¬ IsCentral (cfgAt r u)) :
    ∃ v, u ≤ v ∧ FrozenAt r v ∧ ¬ IsCentral (cfgAt r v) ∧
      (IsRegular (cfgAt r v) ∨ IsPreRegular (cfgAt r v) ∨ IsValid (cfgAt r v) ∨
        (IsInvalid (cfgAt r v) ∧ ¬ ∃ x ∈ cfgAt r v, InInt3 (cfgAt r v) x)) := by
  have _hrp := And.intro hr hp
  by_cases hin0 : ∃ x ∈ cfgAt r u, InInt3 (cfgAt r u) x
  swap
  · exact ⟨u, le_rfl, hz, hc, Or.inr (Or.inr (Or.inr ⟨hi, hin0⟩))⟩
  have hmem : ∀ t i, r.posAt t i ∈ cfgAt r t := fun t i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcard : ∀ t, 5 ≤ (cfgAt r t).card := by
    intro t
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hI t), Finset.card_univ, Fintype.card_fin]
    exact hn
  have hne0 : (cfgAt r u).Nonempty := ⟨_, hmem u ⟨0, by omega⟩⟩
  have hne : ∀ i, r.posAt u i ≠ center (cfgAt r u) := by
    intro i h
    apply hc
    show center (cfgAt r u) ∈ cfgAt r u
    rw [← h]
    exact hmem u i
  obtain ⟨E, hE⟩ : ∃ E : Fin n → P, E = fun i => if InInt3 (cfgAt r u) (r.posAt u i) then
      antiFoot (cfgAt r u) (r.posAt u i) else r.posAt u i := ⟨_, rfl⟩
  have hEi : ∀ i, E i = if InInt3 (cfgAt r u) (r.posAt u i) then
      antiFoot (cfgAt r u) (r.posAt u i) else r.posAt u i := fun i => by rw [hE]
  have hcfg := fun t (h : ∀ i, r.posAt t i ∈ segment ℝ (r.posAt u i) (E i)) =>
    iif_cfg (S := cfgAt r u) (T := cfgAt r t) rfl rfl hne0 hne hEi h
  have hcls := fun t (h : ∀ i, r.posAt t i ∈ segment ℝ (r.posAt u i) (E i)) =>
    iif_classes (S := cfgAt r u) (T := cfgAt r t) rfl rfl (hI u) (hcfg t h).1 (hcfg t h).2.2.1
      hc hi.2.2.1 hi.2.1
  -- the command of every robot while someone is strictly inside
  have hcmd : ∀ t, (∀ i, r.posAt t i ∈ segment ℝ (r.posAt u i) (E i)) →
      (∃ x ∈ cfgAt r t, InInt3 (cfgAt r t) x) →
      ∀ i, genDest W Fs Cr (cfgAt r t) (r.posAt t i) = {E i} := by
    intro t h hin i
    obtain ⟨-, -, -, hpt⟩ := hcfg t h
    obtain ⟨hcen, hhalf, hco⟩ := hcls t h
    have hreg : ¬ IsRegular (cfgAt r t) := by
      intro hg
      obtain ⟨x, hx, hxi⟩ := hin
      have h1 : dist x (center (cfgAt r t)) = radius (cfgAt r t) :=
        iif_regular_onSEC (hcard t) hg x hx
      have h2 : dist x (center (cfgAt r t)) < radius (cfgAt r t) / 3 := hxi
      linarith [dist_nonneg (x := x) (y := center (cfgAt r t))]
    have hpre : ¬ IsPreRegular (cfgAt r t) := by
      intro hg
      obtain ⟨x, hx, hxi⟩ := hin
      have h2 : dist x (center (cfgAt r t)) < radius (cfgAt r t) / 3 := hxi
      exact preRegular_not_inSED3 (hcard t) hg x hx h2.le
    rw [iif_genDest hreg hpre hcen hhalf hco hin]
    by_cases hti : InInt3 (cfgAt r t) (r.posAt t i)
    · rw [ite_eq_left hti, (hpt i).2 hti]
    · rw [ite_eq_right hti]
      have : r.posAt t i = E i := by
        by_contra hne'
        exact hti ((hpt i).1.2 hne')
      rw [this]
  -- one event
  have hstep : ∀ t, (∀ i, r.posAt t i ∈ segment ℝ (r.posAt u i) (E i) ∧
        pcPend r t i ∈ segment ℝ (r.posAt t i) (E i)) →
      (∃ x ∈ cfgAt r t, InInt3 (cfgAt r t) x) →
      ∀ i, r.posAt (t + 1) i ∈ segment ℝ (r.posAt u i) (E i) ∧
        pcPend r (t + 1) i ∈ segment ℝ (r.posAt (t + 1) i) (E i) := by
    intro t hinv hin k
    by_cases hk : r.ev t = .look k ∧ (r.state t).phase k = .idle
    · obtain ⟨hpos, -, D, hD, τ, hpend⟩ := pc_look hT r t k hk.2 hk.1
      rw [hcmd t (fun i => (hinv i).1) hin k, Set.mem_singleton_iff] at hD
      rw [hpend, hpos, hD]
      exact ⟨(hinv k).1, stopPoint_mem_segment _ _ _ _⟩
    · obtain ⟨hpe, hs⟩ := pc_other r t k hk
      rw [hpe]
      exact iif_seg_step (hinv k).1 (hinv k).2 hs
  have hadv : ∀ t, (∀ i, r.posAt t i ∈ segment ℝ (r.posAt u i) (E i) ∧
        pcPend r t i ∈ segment ℝ (r.posAt t i) (E i)) →
      ∀ i, r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (E i) := by
    intro t hinv k
    by_cases hk : r.ev t = .look k ∧ (r.state t).phase k = .idle
    · rw [(pc_look hT r t k hk.2 hk.1).1]
      exact left_mem_segment _ _ _
    · obtain ⟨-, hs⟩ := pc_other r t k hk
      exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _) (hinv k).2 hs
  have hinv0 : ∀ i, r.posAt u i ∈ segment ℝ (r.posAt u i) (E i) ∧
      pcPend r u i ∈ segment ℝ (r.posAt u i) (E i) := by
    intro i
    rw [(pc_frozen_iff r u).1 hz i]
    exact ⟨left_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have hinvAll : ∀ k, (∀ s, u ≤ s → s < u + k → ∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x) →
      ∀ i, r.posAt (u + k) i ∈ segment ℝ (r.posAt u i) (E i) ∧
        pcPend r (u + k) i ∈ segment ℝ (r.posAt (u + k) i) (E i) := by
    intro k
    induction k with
    | zero => intro _; exact hinv0
    | succ k ih =>
      intro H
      exact hstep (u + k) (ih fun s h1 h2 => H s h1 (by omega)) (H (u + k) (by omega) (by omega))
  -- some time has nobody strictly inside
  have hex : ∃ s, u ≤ s ∧ ¬ ∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x := by
    by_contra hno
    push Not at hno
    have HI := fun k => hinvAll k (fun s h1 _ => hno s h1)
    have hmono : ∀ i, Antitone (fun k => dist (r.posAt (u + k) i) (E i)) := fun i =>
      antitone_nat_of_succ_le fun k => iif_dist_le (hadv (u + k) (HI k) i)
    obtain ⟨k, hk⟩ := cautious_reaches_endpoints (fun _ => ({0} : Finset ℝ))
      (fun k i => dist (r.posAt (u + k) i) (E i)) (fun _ _ => dist_nonneg) hmono (by
        rintro k ⟨i, hpos⟩
        have hpos' : 0 < dist (r.posAt (u + k) i) (E i) := hpos
        obtain ⟨L, hTL, hev, hidle⟩ := pc_look_after r hF i (u + k)
        have hIL := HI (L - u)
        rw [show u + (L - u) = L by omega] at hIL
        obtain ⟨-, hph, D, hD, τ, hpend⟩ := pc_look hT r L i hidle hev
        rw [hcmd L (fun j => (hIL j).1) (hno L (by omega)) i, Set.mem_singleton_iff] at hD
        obtain ⟨cc, hcc, hcpos⟩ := pc_arrives r hF L i hph
        have hmL : dist (r.posAt L i) (E i) ≤ dist (r.posAt (u + k) i) (E i) := by
          have := hmono i (show k ≤ L - u by omega)
          dsimp only at this
          rwa [show u + (L - u) = L by omega] at this
        refine ⟨cc + 1 - u, by omega, i, ?_⟩
        show dist (r.posAt (u + (cc + 1 - u)) i) (E i) < dist (r.posAt (u + k) i) (E i) ∧
          (dist (r.posAt (u + (cc + 1 - u)) i) (E i) + 1 ≤ dist (r.posAt (u + k) i) (E i) ∨
            dist (r.posAt (u + (cc + 1 - u)) i) (E i) ∈ ({0} : Finset ℝ))
        rw [show u + (cc + 1 - u) = cc + 1 by omega, hcpos, hpend, hD]
        rcases stopPoint_reaches_or_far (r.posAt L i) (E i) τ 1 with h | h
        · rw [h, dist_self]
          exact ⟨hpos', Or.inr (Finset.mem_singleton_self 0)⟩
        · have hsum := dist_add_dist_of_mem_segment
            (stopPoint_mem_segment (r.posAt L i) (E i) τ 1)
          exact ⟨by linarith, Or.inl (by linarith)⟩)
    obtain ⟨x, hx, hxi⟩ := hno (u + k) (by omega)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have h0 : dist (r.posAt (u + k) i) (E i) = 0 := hk i
    exact ((hcfg (u + k) (fun j => (HI k j).1)).2.2.2 i).1.1 hxi (dist_eq_zero.1 h0)
  -- the first such time
  obtain ⟨hv1, hv2⟩ := Nat.find_spec hex
  have hbefore : ∀ s, u ≤ s → s < Nat.find hex → ∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x := by
    intro s h1 h2
    by_contra h3
    exact Nat.find_min hex h2 ⟨h1, h3⟩
  have hIv := hinvAll (Nat.find hex - u)
    (by rw [show u + (Nat.find hex - u) = Nat.find hex by omega]; exact hbefore)
  rw [show u + (Nat.find hex - u) = Nat.find hex by omega] at hIv
  obtain ⟨-, -, -, hpt⟩ := hcfg _ (fun j => (hIv j).1)
  obtain ⟨hcen, hhalf, hco⟩ := hcls _ (fun j => (hIv j).1)
  refine ⟨Nat.find hex, hv1, ?_, hcen, ?_⟩
  · rw [pc_frozen_iff]
    intro i
    have hEq : r.posAt (Nat.find hex) i = E i := by
      by_contra h'
      exact hv2 ⟨_, hmem _ i, (hpt i).1.2 h'⟩
    have h2 := (hIv i).2
    rw [hEq, segment_same, Set.mem_singleton_iff] at h2
    rw [h2, hEq]
  · by_cases hg : IsRegular (cfgAt r (Nat.find hex))
    · exact Or.inl hg
    by_cases hp' : IsPreRegular (cfgAt r (Nat.find hex))
    · exact Or.inr (Or.inl hp')
    by_cases hV : IsValid (cfgAt r (Nat.find hex))
    · exact Or.inr (Or.inr (Or.inl hV))
    exact Or.inr (Or.inr (Or.inr ⟨⟨hcard _, hco, hhalf, hV⟩, hv2⟩))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
