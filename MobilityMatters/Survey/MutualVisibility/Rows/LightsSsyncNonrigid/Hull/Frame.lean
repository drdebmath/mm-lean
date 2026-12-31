module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program

@[expose] public section

/-!
# hullProg (hub task #1844): the rules are invariant under similarities

The program `hullProg` (`Rows/LightsAsyncTime/Sharma2015Optimal/Program.lean`, a new two-colour
program for `model_lights_ssync_nonrigid`) reads its snapshot in the local frame the adversary
gives it at every *Look*: a similarity, possibly a reflection, with any unit.  This file proves
that the relation `Allowed` between a view and the outputs the rules R1-R3 permit is kept by every
similarity `g` (`g x - g y = s • L (x - y)`, `s > 0`, `L` a linear isometry): the image of an
output permitted on a view is permitted on the image view.  So the program uses nothing a frame
of the model can change: no handedness, no unit, no direction.

| source | Lean name | status |
|---|---|---|
| a similarity of the plane | `Sim` | DEFINED |
| extreme points, the boundary case, the outward destination, the foot, candidate edges and nearest candidates under a similarity | `Sim.isExt_iff`, `Sim.bdry_fwd`, `Sim.bdry_bwd`, `Sim.outDest_eq`, `Sim.foot_eq`, `Sim.cand_iff`, `Sim.target_fwd`, `Sim.target_bwd` | PROVED |
| frame invariance of the rules R1-R3 of `hullProg` | `allowed_sim` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Frame

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- `g` is a **similarity** of ratio `s > 0` with linear part `s • L`. -/
structure Sim (g : P → P) (L : P ≃ₗᵢ[ℝ] P) (s : ℝ) : Prop where
  pos : 0 < s
  diff : ∀ x y, g x - g y = s • L (x - y)

/-- The seen points of the image view are the images of the seen points. -/
theorem pts_image (g : P → P) (O : Finset (P × Fin 2)) :
    pts (O.image (fun x => (g x.1, x.2))) = (pts O).image g := by
  unfold pts
  rw [Finset.image_image, Finset.image_image]
  rfl

/-- The ends of a candidate edge of the image view are images. -/
theorem cand_image {g : P → P} {p c' d' : P} {O : Finset (P × Fin 2)}
    (hc : Cand (g p) (O.image (fun x => (g x.1, x.2))) c' d') : ∃ c d, c' = g c ∧ d' = g d := by
  obtain ⟨h1, h2, -⟩ := hc
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h1
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h2
  exact ⟨x.1, y.1, (congrArg Prod.fst hx).symm, (congrArg Prod.fst hy).symm⟩

namespace Sim

variable {g : P → P} {L : P ≃ₗᵢ[ℝ] P} {s : ℝ}

theorem inj (h : Sim g L s) : Function.Injective g := by
  intro x y hxy
  have h1 := h.diff x y
  rw [hxy, sub_self] at h1
  have h2 : L (x - y) = 0 := by
    rcases smul_eq_zero.1 h1.symm with h3 | h3
    · exact absurd h3 h.pos.ne'
    · exact h3
  have h3 : x - y = 0 := L.injective (h2.trans (map_zero L).symm)
  exact sub_eq_zero.1 h3

/-- The similarity as an affine map. -/
noncomputable def aff (h : Sim g L s) : P →ᵃ[ℝ] P where
  toFun := g
  linear := s • (L.toLinearEquiv : P →ₗ[ℝ] P)
  map_vadd' := by
    intro p v
    have h1 := h.diff (v + p) p
    rw [add_sub_cancel_right] at h1
    show g (v + p) = s • L v + g p
    rw [← h1, sub_add_cancel]

/-- For a similarity `g` of ratio `s` with linear part `s • L`, the inner product of a difference `g x - g y` with the rotated vector `L n` equals `s` times the inner product of `x - y` with `n`. Uses `h.diff` and that the linear isometry `L` preserves inner products. -/
theorem inner_L (h : Sim g L s) (x y n : P) :
    inner ℝ (g x - g y) (L n) = s * inner ℝ (x - y) n := by
  rw [h.diff, real_inner_smul_left, L.inner_map_map]

/-- For a similarity `g` of ratio `s`, the inner product of two image differences `g x - g y` and `g z - g w` equals `s * (s * inner (x - y) (z - w))`, i.e. it is scaled by `s^2`. -/
theorem inner_gg (h : Sim g L s) (x y z w : P) :
    inner ℝ (g x - g y) (g z - g w) = s * (s * inner ℝ (x - y) (z - w)) := by
  rw [h.diff z w, real_inner_smul_right, h.inner_L]

/-- For a similarity `g`, the inner product of the image differences `g x - g y` and `g z - g w` is nonpositive if and only if the inner product of `x - y` and `z - w` is nonpositive (the sign is kept because the scale `s^2` is positive). -/
theorem inner_gg_nonpos (h : Sim g L s) (x y z w : P) :
    inner ℝ (g x - g y) (g z - g w) ≤ 0 ↔ inner ℝ (x - y) (z - w) ≤ 0 := by
  rw [h.inner_gg]
  constructor
  · intro h1
    by_contra h2
    have h3 := mul_pos h.pos (mul_pos h.pos (not_le.1 h2))
    linarith
  · intro h1
    have h3 := mul_nonneg h.pos.le (mul_nonneg h.pos.le (neg_nonneg.2 h1))
    linarith

/-- For a similarity `g` of ratio `s`, the norm of an image difference is `s` times the norm of the original difference: `‖g x - g y‖ = s * ‖x - y‖`. -/
theorem norm_gg (h : Sim g L s) (x y : P) : ‖g x - g y‖ = s * ‖x - y‖ := by
  rw [h.diff, norm_smul, Real.norm_of_nonneg h.pos.le, L.norm_map]

/-- For a similarity `g` of ratio `s`, distances are scaled by `s`: `dist (g x) (g y) = s * dist x y`. -/
theorem dist_gg (h : Sim g L s) (x y : P) : dist (g x) (g y) = s * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, h.norm_gg]

theorem map_add_smul (h : Sim g L s) (p v : P) (t : ℝ) :
    g (p + t • v) = g p + (s * t) • L v := by
  have h1 := h.diff (p + t • v) p
  rw [add_sub_cancel_left, map_smul] at h1
  rw [mul_smul]
  exact eq_add_of_sub_eq' h1

theorem mem_openSegment (h : Sim g L s) (q a b : P) :
    g q ∈ openSegment ℝ (g a) (g b) ↔ q ∈ openSegment ℝ a b := by
  have h1 : openSegment ℝ (g a) (g b) = g '' openSegment ℝ a b :=
    (image_openSegment ℝ h.aff a b).symm
  rw [h1]
  exact h.inj.mem_set_image

theorem mem_convexHull (h : Sim g L s) (q : P) (S : Set P) :
    g q ∈ convexHull ℝ (g '' S) ↔ q ∈ convexHull ℝ S := by
  have h1 : convexHull ℝ (g '' S) = g '' convexHull ℝ S :=
    (AffineMap.image_convexHull h.aff S).symm
  rw [h1]
  exact h.inj.mem_set_image

theorem coe_erase_image (h : Sim g L s) (p : P) (V : Finset P) :
    (((V.image g).erase (g p) : Finset P) : Set P) = g '' ((V.erase p : Finset P) : Set P) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hne, hy'⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy'
    exact ⟨x, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h0 => hne (by rw [h0]), hx⟩), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hne, hx'⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
    exact Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨fun h0 => hne (h.inj h0), Finset.mem_image_of_mem g hx'⟩)

/-- **Extreme points** are kept, both ways. -/
theorem isExt_iff (h : Sim g L s) (p : P) (V : Finset P) :
    IsExt (g p) (V.image g) ↔ IsExt p V := by
  unfold IsExt
  rw [h.coe_erase_image, h.mem_convexHull]

/-- **The boundary case** is kept. -/
theorem bdry_fwd (h : Sim g L s) {p a b n : P} {V : Finset P} (hb : Bdry p V a b n) :
    Bdry (g p) (V.image g) (g a) (g b) (L n) := by
  obtain ⟨ha, hb', hab, hp, hn, horth, hside⟩ := hb
  refine ⟨Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb', h.inj.ne hab,
    (h.mem_openSegment p a b).2 hp, (L.norm_map n).trans hn, ?_, ?_⟩
  · rw [h.inner_L, horth, mul_zero]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [h.inner_L]
    have h3 := mul_nonneg h.pos.le (neg_nonneg.2 (hside x hx))
    linarith

/-- **The boundary case** comes from the original view. -/
theorem bdry_bwd (h : Sim g L s) {p a' b' n' : P} {V : Finset P}
    (hb : Bdry (g p) (V.image g) a' b' n') : ∃ a b n, Bdry p V a b n := by
  obtain ⟨ha, hb', hab, hp, hn, horth, hside⟩ := hb
  obtain ⟨a, ha2, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b, hb2, rfl⟩ := Finset.mem_image.1 hb'
  have hn' : L (L.symm n') = n' := L.apply_symm_apply n'
  refine ⟨a, b, L.symm n', ha2, hb2, fun h0 => hab (by rw [h0]), (h.mem_openSegment p a b).1 hp,
    (L.symm.norm_map n').trans hn, ?_, ?_⟩
  · have h1 := h.inner_L b a (L.symm n')
    rw [hn', horth] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact absurd h2 h.pos.ne'
    · exact h2
  · intro x hx
    have h1 := h.inner_L x p (L.symm n')
    rw [hn'] at h1
    have h2 := hside (g x) (Finset.mem_image_of_mem g hx)
    rw [h1] at h2
    by_contra h3
    have h4 := mul_pos h.pos (not_le.1 h3)
    linarith

theorem sineTo_eq (h : Sim g L s) (p n x : P) : sineTo (g p) (L n) (g x) = sineTo p n x := by
  unfold sineTo
  rw [h.inner_L, h.norm_gg]
  by_cases h0 : inner ℝ (x - p) n = 0
  · have h1 : s * inner ℝ (x - p) n = 0 := by rw [h0, mul_zero]
    rw [ite_eq_left h1, ite_eq_left h0]
  · have h1 : ¬ s * inner ℝ (x - p) n = 0 := mul_ne_zero h.pos.ne' h0
    rw [ite_eq_right h1, ite_eq_right h0, abs_mul, abs_of_pos h.pos,
      mul_div_mul_left _ _ h.pos.ne']

theorem stepLen_eq (h : Sim g L s) (p a b n : P) (V : Finset P) :
    stepLen (g p) (g a) (g b) (L n) (V.image g) = s * stepLen p a b n V := by
  unfold stepLen
  have hmin : min (s * dist p a) (s * dist p b) = s * min (dist p a) (dist p b) := by
    rcases le_total (dist p a) (dist p b) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (mul_le_mul_of_nonneg_left h1 h.pos.le)]
    · rw [min_eq_right h1, min_eq_right (mul_le_mul_of_nonneg_left h1 h.pos.le)]
  have hprod : ∏ x ∈ V, sineTo (g p) (L n) (g x) = ∏ x ∈ V, sineTo p n x :=
    Finset.prod_congr rfl (fun x _ => h.sineTo_eq p n x)
  rw [h.dist_gg, h.dist_gg, hmin, Finset.prod_image (fun x _ y _ hxy => h.inj hxy), hprod]
  ring

/-- **The outward destination** is mapped to the outward destination. -/
theorem outDest_eq (h : Sim g L s) (p a b n : P) (V : Finset P) :
    g (outDest p a b n V) = outDest (g p) (g a) (g b) (L n) (V.image g) := by
  unfold outDest
  rw [h.stepLen_eq, h.map_add_smul]

/-- **The foot** is mapped to the foot. -/
theorem foot_eq (h : Sim g L s) (p c d : P) : foot (g p) (g c) (g d) = g (foot p c d) := by
  unfold foot
  rw [h.inner_gg, h.inner_gg, h.map_add_smul, h.diff d c, smul_smul,
    mul_div_mul_left _ _ h.pos.ne', mul_div_mul_left _ _ h.pos.ne', mul_comm]

theorem mem_image_iff (h : Sim g L s) (O : Finset (P × Fin 2)) (c : P) (col : Fin 2) :
    (g c, col) ∈ O.image (fun x => (g x.1, x.2)) ↔ (c, col) ∈ O := by
  constructor
  · intro hc
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hc
    have h1 : g x.1 = g c := congrArg Prod.fst hxe
    have h2 : x.2 = col := congrArg Prod.snd hxe
    have h3 : x = (c, col) := Prod.ext (h.inj h1) h2
    rw [← h3]
    exact hx
  · intro hc
    exact Finset.mem_image.2 ⟨(c, col), hc, rfl⟩

/-- **Candidate edges** are kept, both ways. -/
theorem cand_iff (h : Sim g L s) (p c d : P) (O : Finset (P × Fin 2)) :
    Cand (g p) (O.image (fun x => (g x.1, x.2))) (g c) (g d) ↔ Cand p O c d := by
  unfold Cand
  rw [h.foot_eq, h.mem_image_iff, h.mem_image_iff, h.inj.ne_iff, h.mem_openSegment,
    h.inj.ne_iff, pts_image]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr ?_ ?_)))))
  · constructor
    · intro h1 x hx
      exact (h.inner_gg_nonpos _ _ _ _).1 (h1 (g x) (Finset.mem_image_of_mem g hx))
    · intro h1 y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (h.inner_gg_nonpos _ _ _ _).2 (h1 x hx)
  · constructor
    · intro h1 x hx hc
      exact (h.inner_gg_nonpos x.1 p (foot p c d) p).1
        (h1 (g x.1, x.2) (Finset.mem_image.2 ⟨x, hx, rfl⟩) hc)
    · intro h1 y hy hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (h.inner_gg_nonpos x.1 p (foot p c d) p).2 (h1 x hx hc)

/-- **A nearest candidate** is mapped to a nearest candidate. -/
theorem target_fwd (h : Sim g L s) {p f : P} {O : Finset (P × Fin 2)} (ht : Target p O f) :
    Target (g p) (O.image (fun x => (g x.1, x.2))) (g f) := by
  obtain ⟨c, d, hc, hf, hmin⟩ := ht
  refine ⟨g c, g d, (h.cand_iff p c d O).2 hc, by rw [h.foot_eq, hf], fun c' d' hc' => ?_⟩
  obtain ⟨c2, d2, rfl, rfl⟩ := cand_image hc'
  rw [h.foot_eq, h.dist_gg, h.dist_gg]
  exact mul_le_mul_of_nonneg_left (hmin c2 d2 ((h.cand_iff p c2 d2 O).1 hc')) h.pos.le

/-- **A nearest candidate** of the image view comes from one of the original view. -/
theorem target_bwd (h : Sim g L s) {p f' : P} {O : Finset (P × Fin 2)}
    (ht : Target (g p) (O.image (fun x => (g x.1, x.2))) f') : ∃ f, Target p O f := by
  obtain ⟨c', d', hc, hf, hmin⟩ := ht
  obtain ⟨c, d, rfl, rfl⟩ := cand_image hc
  refine ⟨foot p c d, c, d, (h.cand_iff p c d O).1 hc, rfl, fun c2 d2 h2 => ?_⟩
  have h3 := hmin (g c2) (g d2) ((h.cand_iff p c2 d2 O).2 h2)
  rw [hf, h.foot_eq, h.foot_eq, h.dist_gg, h.dist_gg] at h3
  exact le_of_mul_le_mul_left h3 h.pos

end Sim

/-- **The rules are invariant under similarities**: a similarity `g` (ratio `s`, linear part
`s • L`) maps a view and an output the rules permit to a view and an output the rules permit. -/
theorem allowed_sim (g : P → P) (L : P ≃ₗᵢ[ℝ] P) (s : ℝ) (hs : 0 < s)
    (hg : ∀ x y, g x - g y = s • L (x - y)) (p : P) (O : Finset (P × Fin 2))
    (out : Fin 2 × P) (h : Allowed p O out) :
    Allowed (g p) (O.image (fun x => (g x.1, x.2))) (out.1, g out.2) := by
  have hS : Sim g L s := ⟨hs, hg⟩
  have hE : IsExt (g p) (pts (O.image (fun x => (g x.1, x.2)))) ↔ IsExt p (pts O) := by
    rw [pts_image]
    exact hS.isExt_iff p (pts O)
  have hB : (∃ a b n, Bdry (g p) (pts (O.image (fun x => (g x.1, x.2)))) a b n) →
      ∃ a b n, Bdry p (pts O) a b n := by
    rintro ⟨a, b, n, hb⟩
    rw [pts_image] at hb
    exact hS.bdry_bwd hb
  rcases h with h | h | h | h
  · obtain ⟨h1, h2⟩ := h
    refine Or.inl ⟨hE.2 h1, ?_⟩
    rw [h2]
  · obtain ⟨h1, a, b, n, hb, h2⟩ := h
    refine Or.inr (Or.inl ⟨fun h0 => h1 (hE.1 h0), g a, g b, L n, ?_, ?_⟩)
    · rw [pts_image]
      exact hS.bdry_fwd hb
    · rw [h2, pts_image]
      show (cOff, g (outDest p a b n (pts O))) = _
      rw [hS.outDest_eq]
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨fun h0 => h1 (hE.1 h0), fun h0 => h2 (hB h0),
      hS.target_fwd h3, h4⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h
    refine Or.inr (Or.inr (Or.inr ⟨fun h0 => h1 (hE.1 h0), fun h0 => h2 (hB h0),
      fun ⟨f, hf⟩ => h3 (hS.target_bwd hf), ?_⟩))
    rw [h4]

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Frame
