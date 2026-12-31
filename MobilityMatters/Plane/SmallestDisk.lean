module

public import MobilityMatters.Plane.LCM
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-!
# The smallest enclosing disk of a finite set, and frames as affine maps

The part of the plane geometry of [Flocchini2017Uniform] §4.1 (p. 19) that several survey families
use: the smallest enclosing disk of a finite set of points exists and is unique, and its centre and
radius commute with a robot's frame.  Moved here on 23 Dec 2026 from
`Survey/UniformCircleFormation/AsyncCircleClasses.lean`, `AsyncCircleFrameGeom.lean` and
`Shared/Issed{Nonempty,Unique}.lean`, so that gathering and convergence need not import circle
formation.  The declarations keep their full names and namespace.

| source | Lean name | status |
|---|---|---|
| §4.1, smallest enclosing disk | `IsSED`, `center`, `radius` | DEFINITION |
| frames are similarities | `linF`, `affF`, `frame_dist`, `frame_segment`, `frame_midpoint` | PROVED |
| the disk exists and is unique | `exists_isSED`, `isSED_unique`, `isSED_center` | PROVED |
| the disk commutes with a frame | `isSED_frame`, `center_frame`, `radius_frame` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-! ## Frames as affine maps -/

/-- The linear part of a frame: `linF F v = F.scale • F.R.mulVec v`, viewed as a point.
It drops the frame's origin, so `F.toLocal x = linF F (x - F.origin)`; the scale and
the orthogonal matrix `F.R` (rotation or reflection) are the only ingredients. -/
noncomputable def linF (F : Frame) : P →ₗ[ℝ] P where
  toFun v := WithLp.toLp 2 (F.scale • F.R.mulVec v.ofLp)
  map_add' u v := by
    apply WithLp.ofLp_injective
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_toLp, Matrix.mulVec_add, smul_add]
  map_smul' r v := by
    apply WithLp.ofLp_injective
    ext i
    simp only [WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec_smul, RingHom.id_apply]
    rw [smul_comm]

/-- A point's local coordinates are the linear part `linF` applied to its displacement
from the frame's origin: translation first, then scale and orthogonal map. Holds by
definition of `F.toLocal`. -/
theorem toLocal_eq_linF (F : Frame) (x : P) : F.toLocal x = linF F (x - F.origin) := rfl

/-- A frame scales distances by exactly its scale: the orthogonal part `F.R` preserves
distance and `F.scale` (positive, from `F.scale_pos`) multiplies it. No hypothesis on
`x` or `y` beyond being points. -/
theorem frame_dist (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := by
  have h00 := congrFun (congrFun F.orthogonal 0) 0
  have h01 := congrFun (congrFun F.orthogonal 0) 1
  have h11 := congrFun (congrFun F.orthogonal 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at h00 h01 h11
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    ← Real.sqrt_sq F.scale_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Frame.toLocal, Real.dist_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq_abs]
  linear_combination (F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 2) * h00 +
    (2 * F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) * (x.ofLp 1 - y.ofLp 1)) * h01 +
    (F.scale ^ 2 * (x.ofLp 1 - y.ofLp 1) ^ 2) * h11

/-- The frame as an affine map: `affF F` sends a point to its local
coordinates (`F.toLocal`), with linear part `linF F`. The `map_vadd'` field
records that translating by a vector and then taking local coordinates agrees
with applying `linF F` to that vector, which is what `toLocal_eq_linF` gives. -/
noncomputable def affF (F : Frame) : P →ᵃ[ℝ] P where
  toFun := F.toLocal
  linear := linF F
  map_vadd' p v := by
    rw [vadd_eq_add, vadd_eq_add, toLocal_eq_linF, toLocal_eq_linF, ← map_add]
    congr 1
    abel

/-- Applying `affF F` to a point is just taking local coordinates, by the
definition of `affF`. -/
theorem affF_apply (F : Frame) (x : P) : affF F x = F.toLocal x := rfl

/-- A frame sends the segment from `a` to `b` onto the segment from the local
coordinates of `a` to those of `b`: the image of `segment ℝ a b` under
`F.toLocal` is `segment ℝ (F.toLocal a) (F.toLocal b)`. This is the affine
map `affF` at work (`image_segment`). -/
theorem frame_segment (F : Frame) (a b : P) :
    segment ℝ (F.toLocal a) (F.toLocal b) = F.toLocal '' segment ℝ a b := by
  have h := image_segment ℝ (affF F) a b
  exact h.symm

/-- A frame sends the midpoint of `a` and `b` to the midpoint of their local
coordinates: affine maps commute with `midpoint`, applied to `affF F`. -/
theorem frame_midpoint (F : Frame) (a b : P) :
    F.toLocal (midpoint ℝ a b) = midpoint ℝ (F.toLocal a) (F.toLocal b) := by
  exact (affF F).apply_lineMap a b _

/-! ## The smallest enclosing disk -/

/-- `c, ρ` is the centre and radius of a smallest enclosing disk of `S` (§4.1, p. 19). -/
def IsSED (S : Finset P) (c : P) (ρ : ℝ) : Prop :=
  (∀ x ∈ S, dist x c ≤ ρ) ∧ ∀ (c' : P) (ρ' : ℝ), (∀ x ∈ S, dist x c' ≤ ρ') → ρ ≤ ρ'

open Classical in
/-- The centre of `SED(S)`. -/
noncomputable def center (S : Finset P) : P :=
  if h : ∃ c ρ, IsSED S c ρ then Classical.choose h else 0

open Classical in
/-- The radius of `SED(S)`. -/
noncomputable def radius (S : Finset P) : ℝ :=
  if h : ∃ c ρ, IsSED S c ρ then Classical.choose (Classical.choose_spec h) else 0

/-- A set with a smallest enclosing disk is nonempty: for the empty set every radius, hence
`ρ - 1`, would also enclose it, contradicting minimality. -/
theorem ucf_isSED_nonempty {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) : S.Nonempty := by
  by_contra hS
  rw [Finset.not_nonempty_iff_eq_empty] at hS
  subst hS
  have := h.2 c (ρ - 1) (by simp)
  linarith

/-- Two smallest enclosing disks of `S` have the same centre and radius (otherwise the disk about
the midpoint of the centres, of radius `√(ρ² - |c c'|²/4)`, would be smaller, by the
parallelogram law). -/
theorem ucf_isSED_unique {S : Finset P} {c c' : P} {ρ ρ' : ℝ} (h : IsSED S c ρ)
    (h' : IsSED S c' ρ') : c = c' ∧ ρ = ρ' := by
  have hρ : ρ = ρ' := le_antisymm (h.2 c' ρ' h'.1) (h'.2 c ρ h.1)
  subst hρ
  refine ⟨?_, rfl⟩
  by_contra hne
  obtain ⟨x0, hx0⟩ := ucf_isSED_nonempty h
  have hd : 0 < dist c c' := dist_pos.2 hne
  have key : ∀ x ∈ S, dist x ((2⁻¹ : ℝ) • (c + c')) ^ 2 ≤ ρ ^ 2 - dist c c' ^ 2 / 4 := by
    intro x hx
    have h1 := h.1 x hx
    have h2 := h'.1 x hx
    have hpl := parallelogram_law_with_norm ℝ (x - c) (x - c')
    have e1 : x - (2⁻¹ : ℝ) • (c + c') = (2⁻¹ : ℝ) • ((x - c) + (x - c')) := by module
    have e2 : (x - c) - (x - c') = c' - c := by abel
    rw [e2, ← dist_eq_norm c' c, dist_comm c' c, ← dist_eq_norm x c, ← dist_eq_norm x c'] at hpl
    rw [dist_eq_norm, e1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have n1 : 0 ≤ dist x c := dist_nonneg
    have n2 : 0 ≤ dist x c' := dist_nonneg
    nlinarith [mul_le_mul h1 h1 n1 (le_trans n1 h1), mul_le_mul h2 h2 n2 (le_trans n2 h2)]
  have hX : 0 ≤ ρ ^ 2 - dist c c' ^ 2 / 4 := le_trans (sq_nonneg _) (key x0 hx0)
  have hmin := h.2 ((2⁻¹ : ℝ) • (c + c')) (Real.sqrt (ρ ^ 2 - dist c c' ^ 2 / 4))
    (fun x hx => by
      rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist x ((2⁻¹ : ℝ) • (c + c')))]
      exact Real.sqrt_le_sqrt (key x hx))
  have hρ0 : 0 ≤ ρ := le_trans dist_nonneg (h.1 x0 hx0)
  have hsq := Real.sq_sqrt hX
  nlinarith [mul_le_mul hmin hmin hρ0 (Real.sqrt_nonneg _)]

/-- A finite set S that admits a smallest enclosing disk (IsSED S c rho, i.e. every point of S is within rho of c and no smaller radius encloses S) is nonempty: minimality would fail for the empty set, since rho - 1 would also enclose it. This is the shared lemma ucf_isSED_nonempty. -/
theorem isSED_nonempty {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) : S.Nonempty :=
  ucf_isSED_nonempty h

/-- The smallest enclosing disk of a finite set S is unique: if IsSED S c rho and IsSED S c' rho', then the centres agree (c = c') and the radii agree (rho = rho'). This is the shared lemma ucf_isSED_unique. -/
theorem isSED_unique {S : Finset P} {c c' : P} {ρ ρ' : ℝ} (h : IsSED S c ρ)
    (h' : IsSED S c' ρ') : c = c' ∧ ρ = ρ' :=
  ucf_isSED_unique h h'

/-- Every nonempty finite set S has a smallest enclosing disk: some centre c and radius rho satisfy IsSED S c rho. The proof minimises, over centres, the largest distance to a point of S; the minimiser exists by compactness. -/
theorem exists_isSED {S : Finset P} (hS : S.Nonempty) : ∃ c ρ, IsSED S c ρ := by
  obtain ⟨x0, hx0⟩ := hS
  let f : P → ℝ := fun c => S.sup' ⟨x0, hx0⟩ (fun x => dist x c)
  have hf : Continuous f :=
    Continuous.finset_sup'_apply _ (fun x _ => continuous_const.dist continuous_id)
  have hf0 : 0 ≤ f x0 := le_trans dist_nonneg (Finset.le_sup' (fun x => dist x x0) hx0)
  obtain ⟨c, -, hmin⟩ := (isCompact_closedBall x0 (f x0)).exists_isMinOn
    ⟨x0, Metric.mem_closedBall_self hf0⟩ hf.continuousOn
  have glob : ∀ c', f c ≤ f c' := by
    intro c'
    by_cases hc' : c' ∈ Metric.closedBall x0 (f x0)
    · exact isMinOn_iff.1 hmin c' hc'
    · have h0 : f x0 < dist x0 c' := by
        rw [Metric.mem_closedBall, not_le, dist_comm] at hc'
        exact hc'
      have h1 : f c ≤ f x0 := isMinOn_iff.1 hmin x0 (Metric.mem_closedBall_self hf0)
      have h2 : dist x0 c' ≤ f c' := Finset.le_sup' (fun x => dist x c') hx0
      linarith
  exact ⟨c, f c, fun x hx => Finset.le_sup' (fun x => dist x c) hx,
    fun c' ρ' h' => le_trans (glob c') (Finset.sup'_le _ _ h')⟩

/-- For a nonempty finite set S, the centre and radius chosen by center S and radius S (defined by classical choice from exists_isSED) do form a smallest enclosing disk: IsSED S (center S) (radius S). Nonemptiness is needed for existence. -/
theorem isSED_center {S : Finset P} (hS : S.Nonempty) : IsSED S (center S) (radius S) := by
  have h := exists_isSED hS
  unfold center radius
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- Smallest-enclosing-disk data transfer along a frame in both directions: c, rho is SED data for S if and only if F.toLocal c, F.scale * rho is SED data for the image S.image F.toLocal. The radius scales by F.scale (via frame_dist) and containment and minimality are preserved because F.toLocal is a bijection with inverse F.toGlobal. -/
theorem isSED_frame (F : Frame) (S : Finset P) (c : P) (ρ : ℝ) :
    IsSED (S.image F.toLocal) (F.toLocal c) (F.scale * ρ) ↔ IsSED S c ρ := by
  have hs := F.scale_pos
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun c' ρ' h' => ?_⟩
    · have := h1 _ (Finset.mem_image_of_mem _ hx)
      rw [frame_dist] at this
      exact le_of_mul_le_mul_left this hs
    · have := h2 (F.toLocal c') (F.scale * ρ') (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rw [frame_dist]
        exact mul_le_mul_of_nonneg_left (h' x hx) hs.le)
      exact le_of_mul_le_mul_left this hs
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy => ?_, fun c' ρ' h' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [frame_dist]
      exact mul_le_mul_of_nonneg_left (h1 x hx) hs.le
    · have := h2 (F.toGlobal c') (ρ' / F.scale) (by
        intro x hx
        rw [le_div_iff₀ hs]
        have := h' _ (Finset.mem_image_of_mem _ hx)
        rw [← Frame.toLocal_toGlobal F c', frame_dist] at this
        linarith)
      rwa [le_div_iff₀ hs, mul_comm] at this

/-- The centre commutes with a frame: for a nonempty finite set S, the centre of the image S.image F.toLocal is the local coordinate F.toLocal (center S) of the centre of S. Follows from isSED_frame, isSED_center and isSED_unique. -/
theorem center_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    center (S.image F.toLocal) = F.toLocal (center S) := by
  have h1 := (isSED_frame F S _ _).2 (isSED_center hS)
  exact (isSED_unique (isSED_center (hS.image F.toLocal)) h1).1

/-- The radius scales with a frame: for a nonempty finite set `S`, the radius of the image `S.image F.toLocal` is `F.scale` times the radius of `S`. -/
theorem radius_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    radius (S.image F.toLocal) = F.scale * radius S := by
  have h1 := (isSED_frame F S _ _).2 (isSED_center hS)
  exact (isSED_unique (isSED_center (hS.image F.toLocal)) h1).2

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
