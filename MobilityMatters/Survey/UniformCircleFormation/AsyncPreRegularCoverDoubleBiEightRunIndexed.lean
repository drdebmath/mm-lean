module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicCrit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularIntercept

@[expose] public section

/-!
# Indexed completions and residual distances for eight robots

Flocchini2017Uniform (arXiv), §4.2.1 pp. 33–34 and Lemma 5.2.21 pp. 48–49.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 | `d8Along` | DEFINITION |
| §4.2.1 | `d8_seg_index` | PROVED |
| Lemma 5.2.21 | `d8_index_stats` | PROVED |
| §4.2.1 | `d8_segment_residual` | PROVED |
| §4.2.1 | `d8_residual_level` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Indexed completion of eight robots labelled by `a`: the new positions `b` are pairwise
distinct, every robot outside `movers` keeps its position `a i`, and every mover `i` lies on the
closed segment from `a i` to its trajectory endpoint `E i`. This is `d8_seg` read on robot indices
(`d8_seg_index`). -/
def d8Along (a b : Fin 8 → P) (movers : Finset (Fin 8)) (E : Fin 8 → P) : Prop :=
  Function.Injective b ∧
    (∀ i ∉ movers, b i = a i) ∧
    (∀ i ∈ movers, b i ∈ segment ℝ (a i) (E i))

/-! ## Helpers: radial geometry of a cautious job -/

/-- When `S` has a selected cautious job, every robot `x ∈ S` is at positive distance from the
centre of `SED(S)`, lies in `SED(S)` (`dist ≤ radius S`) and not strictly inside `SED/3`
(`radius S / 3 ≤ dist`). From `icv_job_facts` (no robot at the centre, none in the open `SED/3`)
and `isSED_center`. These bounds give each robot a ray from the centre and keep the levels used
by `d8_ray_param`, `d8_level_pos` and `d8_residual_level` in range. -/
theorem d8_job_dist {S M : Finset P} {dir : Bool}
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) {x : P} (hx : x ∈ S) :
    0 < dist x (center S) ∧ dist x (center S) ≤ radius S ∧ radius S / 3 ≤ dist x (center S) := by
  obtain ⟨hc, hi⟩ := icv_job_facts hjob
  refine ⟨dist_pos.2 fun h => hc (show center S ∈ S from h ▸ hx),
    (isSED_center ⟨x, hx⟩).1 x hx, ?_⟩
  have h3 := hi x hx
  unfold InInt3 at h3
  exact not_lt.1 h3

/-- The trajectory endpoint `d8_end S dir x` is the point of the ray from the centre through `x`
at level `radius S` (`dir = true`, Move All to SEC) or `radius S / 3` (`dir = false`, Move
Walkers to SEC/3): `icv_endpoint_eq` written with `icvRay`. -/
theorem d8_end_ray (S : Finset P) (dir : Bool) (x : P) :
    d8_end S dir x = icvRay (center S) x (if dir then radius S else radius S / 3) := by
  rw [show d8_end S dir x = icvEndpoint S dir x from rfl]
  exact icv_endpoint_eq S dir x

/-- Under a selected cautious job, a point `y` of the segment from a robot `x ∈ S` to its endpoint
is the point of the ray of `x` at the level `(1 - θ) * dist x (center S) + θ * R'` for some
`θ ∈ [0, 1]`, where `R'` is `radius S` or `radius S / 3` according to `dir` (`icv_ray_seg`,
with `x` itself at its own level by `icv_ray_self`). -/
theorem d8_ray_param {S M : Finset P} {dir : Bool}
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) {x y : P} (hx : x ∈ S)
    (hy : y ∈ segment ℝ x (d8_end S dir x)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      y = icvRay (center S) x ((1 - θ) * dist x (center S) +
        θ * (if dir then radius S else radius S / 3)) := by
  obtain ⟨h0, -, -⟩ := d8_job_dist hjob hx
  exact icv_ray_seg (icv_ray_self (dist_pos.1 h0)).symm (d8_end_ray S dir x) hy

/-- The levels of `d8_ray_param` are positive: for `θ ∈ [0, 1]` the convex combination of
`dist x (center S) > 0` and `R' > 0` (both from `d8_job_dist`) is positive. Needed to apply
`icv_ray_dist_c` and `icv_ray_tr`, which ask for a nonnegative or positive level. -/
theorem d8_level_pos {S M : Finset P} {dir : Bool}
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) {x : P} (hx : x ∈ S)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 < (1 - θ) * dist x (center S) + θ * (if dir then radius S else radius S / 3) := by
  obtain ⟨hd, hdr, hr3⟩ := d8_job_dist hjob hx
  have hR : 0 < (if dir then radius S else radius S / 3) := by
    split_ifs <;> linarith
  rcases h0.eq_or_lt with h | h
  · subst h
    simpa using hd
  · have h2 := mul_pos h hR
    have h3 := mul_nonneg (sub_nonneg.2 h1) hd.le
    linarith

/-- A point `y` on the segment from a robot `x ∈ S` to its endpoint is not the centre and has the
same trajectory endpoint as `x`: the endpoint is constant along a trajectory. `d8_index_stats`
uses it to read the residual of a moved robot against the endpoint `E i` of its start. -/
theorem d8_end_on_seg {S M : Finset P} {dir : Bool}
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) {x y : P} (hx : x ∈ S)
    (hy : y ∈ segment ℝ x (d8_end S dir x)) :
    0 < dist y (center S) ∧ d8_end S dir y = d8_end S dir x := by
  obtain ⟨hd0, -, -⟩ := d8_job_dist hjob hx
  obtain ⟨θ, h0, h1, hy'⟩ := d8_ray_param hjob hx hy
  have hxc : x ≠ center S := dist_pos.1 hd0
  have hL := d8_level_pos hjob hx h0 h1
  refine ⟨?_, ?_⟩
  · rw [hy', icv_ray_dist_c hxc hL.le]
    exact hL
  · rw [d8_end_ray, d8_end_ray, hy']
    exact icv_ray_tr hxc hL (if dir then radius S else radius S / 3)

/-- A point `y` of the segment `[x, e]` satisfies `y - e = s • (x - e)` for some `s ∈ [0, 1]`
(the coordinate of `y` measured from the endpoint `e`). -/
theorem d8_seg_vec {x e y : P} (h : y ∈ segment ℝ x e) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y - e = s • (x - e) := by
  obtain ⟨p, r, hp, hr, hpr, rfl⟩ := h
  refine ⟨p, hp, by linarith, ?_⟩
  rw [show r = 1 - p by linarith]
  module

/-- Converse of `d8_seg_vec`: if `q - e = t • (x - e)` with `t ∈ [0, 1]`, then `q` lies on the
segment `[x, e]`. -/
theorem d8_seg_of_vec {x e q : P} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : q - e = t • (x - e)) : q ∈ segment ℝ x e := by
  refine ⟨t, 1 - t, ht0, by linarith, by ring, ?_⟩
  calc t • x + (1 - t) • e = e + t • (x - e) := by module
    _ = q := by rw [← h]; abel

/-- §4.2.1: `d8_seg` on indices. For an injective labelling `a` of the robots and endpoints `E i`
equal to the trajectory endpoints of the movers, a set `T` is a trajectory completion of
`Finset.univ.image a` with moving set `movers.image a` iff `T` is Pre-regular and
`T = Finset.univ.image b` for an indexed completion `b` (`d8Along a b movers E`). The map `g`
of `d8_seg` becomes `i ↦ g (a i)`; conversely `pcritRe a b` relabels `a i ↦ b i`. -/
theorem d8_seg_index {a : Fin 8 → P} (ha : Function.Injective a)
    {movers : Finset (Fin 8)} {dir : Bool} {E : Fin 8 → P}
    (hE : ∀ i ∈ movers, E i = d8_end (Finset.univ.image a) dir (a i))
    {T : Finset P} :
    T ∈ d8_seg (Finset.univ.image a) (movers.image a) dir ↔
      IsPreRegular T ∧ ∃ b : Fin 8 → P, T = Finset.univ.image b ∧ d8Along a b movers E := by
  have hmem : ∀ i, a i ∈ movers.image a ↔ i ∈ movers := fun i => by
    constructor
    · intro h
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
      rw [← ha hji]
      exact hj
    · intro h
      exact Finset.mem_image_of_mem a h
  simp only [d8_seg, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hpre, g, hinj, hT, hoff, hon⟩
    refine ⟨hpre, fun i => g (a i), ?_, ?_⟩
    · rw [hT, Finset.image_image]
      rfl
    · unfold d8Along
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        exact ha (hinj (Finset.mem_coe.2 (Finset.mem_image_of_mem a (Finset.mem_univ i)))
          (Finset.mem_coe.2 (Finset.mem_image_of_mem a (Finset.mem_univ j))) hij)
      · intro i hi
        exact hoff (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
          (fun h => hi ((hmem i).1 h))
      · intro i hi
        have h := hon (a i) (Finset.mem_image_of_mem a hi)
        rw [hE i hi]
        exact h
  · rintro ⟨hpre, b, hT, hb⟩
    obtain ⟨hbinj, hst, hmv⟩ := hb
    refine ⟨hpre, pcritRe a b, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      rw [pcritRe_apply ha, pcritRe_apply ha] at hxy
      rw [hbinj hxy]
    · rw [hT, Finset.image_image]
      congr 1
      funext i
      exact (pcritRe_apply ha b i).symm
    · intro x hx hxM
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      rw [pcritRe_apply ha]
      exact hst i (fun hi => hxM (Finset.mem_image_of_mem a hi))
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [pcritRe_apply ha]
      have h := hmv i hi
      rw [hE i hi] at h
      exact h

/-- Lemma 5.2.21 statistics on indices. For an indexed completion `b` of the cautious job
`(dir, movers.image a)` of `Finset.univ.image a`, the lead `d8_lead` of `Finset.univ.image b` is
the least residual `dist (b i) (E i)` over the movers, and `d8_flat` holds iff all movers have the
same residual. The moving points of `Finset.univ.image b` (those outside the still set) are
exactly `movers.image b`, and each `b i` keeps the endpoint `E i` (`d8_end_on_seg`). -/
theorem d8_index_stats {a b : Fin 8 → P} (ha : Function.Injective a)
    {movers : Finset (Fin 8)} {dir : Bool} {E : Fin 8 → P}
    (hjob : cautiousJob stdWalker stdFinish (Finset.univ.image a) = some (dir, movers.image a))
    (hE : ∀ i ∈ movers, E i = d8_end (Finset.univ.image a) dir (a i))
    (hb : d8Along a b movers E) :
    d8_lead (Finset.univ.image a) (movers.image a) dir (Finset.univ.image b) =
        (movers.image fun i => dist (b i) (E i)).min ∧
      (d8_flat (Finset.univ.image a) (movers.image a) dir (Finset.univ.image b) ↔
        ∀ i ∈ movers, ∀ j ∈ movers, dist (b i) (E i) = dist (b j) (E j)) := by
  obtain ⟨hbinj, hst, hmv⟩ := hb
  have hmem : ∀ i, a i ∈ movers.image a ↔ i ∈ movers := fun i => by
    constructor
    · intro h
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
      rw [← ha hji]
      exact hj
    · intro h
      exact Finset.mem_image_of_mem a h
  have hend : ∀ i ∈ movers, d8_end (Finset.univ.image a) dir (b i) = E i := by
    intro i hi
    have hy : b i ∈ segment ℝ (a i) (d8_end (Finset.univ.image a) dir (a i)) := by
      rw [← hE i hi]
      exact hmv i hi
    rw [(d8_end_on_seg hjob (Finset.mem_image_of_mem a (Finset.mem_univ i)) hy).2, hE i hi]
  have hset : Finset.univ.image b \ (Finset.univ.image a \ movers.image a) =
      movers.image b := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hn⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hi
      refine hn ⟨⟨i, (hst i hi).symm⟩, ?_⟩
      rintro ⟨j, hj, hji⟩
      have hji' := ha (hji.trans (hst i hi))
      exact hi (hji' ▸ hj)
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rintro ⟨⟨j, hj⟩, hnm⟩
      by_cases hjm : j ∈ movers
      · exact hnm ⟨j, hjm, hj⟩
      · have hji := hbinj ((hst j hjm).trans hj)
        exact hjm (hji ▸ hi)
  have hlead : Finset.image (fun y => dist y (d8_end (Finset.univ.image a) dir y))
      (movers.image b) = movers.image fun i => dist (b i) (E i) := by
    rw [Finset.image_image]
    refine Finset.image_congr (fun i hi => ?_)
    show dist (b i) (d8_end (Finset.univ.image a) dir (b i)) = dist (b i) (E i)
    rw [hend i (Finset.mem_coe.1 hi)]
  refine ⟨?_, ?_⟩
  · unfold d8_lead
    rw [hset, hlead]
  · unfold d8_flat
    constructor
    · intro h i hi j hj
      have h2 := h (b i) (by rw [hset]; exact Finset.mem_image_of_mem b hi) (b j)
        (by rw [hset]; exact Finset.mem_image_of_mem b hj)
      rwa [hend i hi, hend j hj] at h2
    · intro h y hy z hz
      rw [hset] at hy hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      rw [hend i hi, hend j hj]
      exact h i hi j hj

/-- On a segment `[a, e]`, a point `q` lies on the residual segment `[x, e]` of a point `x` of
`[a, e]` iff `dist q e ≤ dist x e`: along a trajectory, a smaller residual distance to the
endpoint means a point farther along the trajectory. -/
theorem d8_segment_residual {a e x q : P} (hx : x ∈ segment ℝ a e)
    (hq : q ∈ segment ℝ a e) :
    q ∈ segment ℝ x e ↔ dist q e ≤ dist x e := by
  obtain ⟨s, hs0, hs1, hxs⟩ := d8_seg_vec hx
  obtain ⟨u, hu0, hu1, hqu⟩ := d8_seg_vec hq
  have hdx : dist x e = s * ‖a - e‖ := by
    rw [dist_eq_norm, hxs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hdq : dist q e = u * ‖a - e‖ := by
    rw [dist_eq_norm, hqu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0]
  constructor
  · intro h
    obtain ⟨t, ht0, ht1, hqt⟩ := d8_seg_vec h
    rw [dist_eq_norm, dist_eq_norm, hqt, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  · intro h
    by_cases hae : a = e
    · subst hae
      have hx0 : x = a := by simpa [sub_eq_zero] using hxs
      have hq0 : q = a := by simpa [sub_eq_zero] using hqu
      rw [hx0, hq0]
      exact left_mem_segment ℝ a a
    · have hn : 0 < ‖a - e‖ := norm_pos_iff.2 (sub_ne_zero.2 hae)
      rw [hdx, hdq] at h
      have hus : u ≤ s := le_of_mul_le_mul_right h hn
      rcases hs0.eq_or_lt with hs | hs
      · have hu : u = 0 := le_antisymm (by rw [← hs] at hus; exact hus) hu0
        have hqe : q - e = 0 := by rw [hqu, hu, zero_smul]
        rw [sub_eq_zero.1 hqe]
        exact right_mem_segment ℝ x e
      · refine d8_seg_of_vec (div_nonneg hu0 hs0) ((div_le_one hs).2 hus) ?_
        rw [hxs, smul_smul, div_mul_cancel₀ u hs.ne', hqu]

/-- §4.2.1: under a selected cautious job, a point `y` on the segment from a robot `x ∈ S` to its
endpoint has distance to the centre `radius S - r` (`dir = true`, moving outwards to `SEC`) or
`radius S / 3 + r` (`dir = false`, moving inwards to `SEC/3`), where `r` is the residual distance
`dist y (d8_end S dir x)`. So the residual fixes the position of `y` on its ray. -/
theorem d8_residual_level {S M : Finset P} {dir : Bool}
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) {x y : P} (hx : x ∈ S)
    (hy : y ∈ segment ℝ x (d8_end S dir x)) :
    dist y (center S) = if dir then radius S - dist y (d8_end S dir x)
      else radius S / 3 + dist y (d8_end S dir x) := by
  obtain ⟨hd0, hdr, hr3⟩ := d8_job_dist hjob hx
  obtain ⟨θ, h0, h1, hy'⟩ := d8_ray_param hjob hx hy
  have hxc : x ≠ center S := dist_pos.1 hd0
  have hL := d8_level_pos hjob hx h0 h1
  have hdy : dist y (center S) = (1 - θ) * dist x (center S) +
      θ * (if dir then radius S else radius S / 3) := by
    rw [hy']
    exact icv_ray_dist_c hxc hL.le
  have hye : dist y (d8_end S dir x) = |(1 - θ) * dist x (center S) +
      θ * (if dir then radius S else radius S / 3) - (if dir then radius S else radius S / 3)| := by
    rw [d8_end_ray, hy']
    exact icv_ray_dist hxc _ _
  rw [hdy, hye]
  split_ifs with hdir
  · have h : (1 - θ) * dist x (center S) + θ * radius S - radius S ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hdr)]
    rw [abs_of_nonpos h]
    ring
  · have h : 0 ≤ (1 - θ) * dist x (center S) + θ * (radius S / 3) - radius S / 3 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hr3)]
    rw [abs_of_nonneg h]
    ring

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
