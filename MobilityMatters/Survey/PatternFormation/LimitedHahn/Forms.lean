module

public import MobilityMatters.Survey.PatternFormation.Goal
public import MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre
public import MobilityMatters.Plane.LCM
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Pattern formation with limited visibility: Hahn's algorithm on the abstract FSYNC rounds

Piece of hub task 933 ([Hahn2024Large] Thm 1.1, sufficiency; arXiv 2404.02771v2 p.2, restated
p.17; model §1-2 pp.2-4).  This file states, on an abstract model of the rounds, what the engine
bridge of `Rows/LimitedRemaining.lean` needs: one destination rule that forms every connected
pattern from every near-gathering whose symmetricity divides the pattern's.

**The abstract round** (`fsyncStep`), as the engine's FSYNC round of `model_limited` reads it
(`LimitedRemaining.step_eq`, by definition): every robot `i` is activated; the adversary gives it
a frame `fr i` without reflection and with the global unit (`UnitChiralFrame`: Hahn p.2, frames
"arbitrarily rotated and translated", "the viewing range is normalized to 1"; re-chosen every
round, "and even vary over time"); the robot sees its own local position and the **set** of local
positions of itself and the robots at distance at most `1` (`seenSet`, `visiblePositions` with
`Visibility.limited 1`; no multiplicity detection); the rule returns a destination in local
coordinates, reached exactly (rigid moves, p.2).  The pattern `F` is handed to every robot
unchanged, so each robot reads it in its own frame.

**The class** (`HahnClass`): `|F| = n` distinct points (§2 p.4), distinct start positions, a
near-gathering start (diameter at most `1`, §2 p.4), `ρ(I) ∣ ρ(F)` (Def. 2.1), and `F` connected in
the unit-disc graph (§2 p.4).

**The goal** (`GoalTerminating`): from some round on no robot moves, and the configuration is
similar to `F` (any similarity: weaker than Hahn's formation without down-scaling).

| Source | Lean | Status |
|---|---|---|
| [Hahn2024Large] Thm 1.1 (sufficiency), §3-5 + App. | `hahn_forms` | PROVED (of the statement above; not by Hahn's algorithm, see below) |
| `ρ(I) = k` for a start with rotational symmetry of order `k` about a free centroid | `sym_good` (with `secUnique`, `orbit_partition`) | PROVED |
| uniqueness of the SEC centre (parallelogram law) | `secUnique` | PROVED |

**How the proof goes, and what it does not cover.**  `GoalTerminating` asks for a configuration
*similar* to `F`, with any scale, so the pattern may be formed scaled down.  Hahn's theorem is about
forming the pattern at its own scale ("large patterns", no down-scaling), which is what §3-5 and the
appendix are for.  This file does not formalise that algorithm.  It proves the stated theorem with a
simpler rule that keeps the swarm within diameter `1`, so that every robot sees every robot.  The rule
works in complex coordinates (`toC`); a frame is `z ↦ u (z - w)` with `|u| = 1` (`toC_toLocal`):
1. if the observed set is directly similar to `F`, stay (`SimC`);
2. if the observed set has a nontrivial rotational symmetry about its centroid and a robot stands
   on the centroid, that robot moves by `1/8` of its least distance to the others, along its own
   `x`-axis, and the other robots halve their distance to the centroid (`stepC_break`).  The result
   has no rotational symmetry and diameter at most `1`;
3. otherwise every robot moves to the image of its position under a formation map (`Good`), chosen
   once per rotation class of the centred observed set (`rep`, `rotA`).  The map is equivariant under
   the rotations that fix the set, so all robots agree whatever their frames (`ruleC_equiv`).  It is
   injective, onto a copy of `F` of radius at most `1/2` (`stepC_form`).
A formation map exists when the set is asymmetric (`good_trivial`), and for a symmetric start with a
free centroid by `ρ(I) ∣ ρ(F)` (`sym_good`): the rotations fixing the start are the `k`-th roots of
unity with `k = ρ(I)` (the centroid is the SEC centre, by `secUnique`), so `F` is invariant under the
rotation by `2π/k` about its SEC centre, which is not a point of `F`.  The robots stop after at most
two rounds (`run_forms`).  The direction of the break move is the only frame-dependent choice, and
every direction works.
-/

namespace MobilityMatters.Survey.PatternFormation.LimitedHahn

open MobilityMatters.Plane

/-- A frame the adversary may choose: no reflection (chirality) and the global unit. -/
def UnitChiralFrame (F : Frame) : Prop := F.R.det = 1 ∧ F.scale = 1

open Classical in
/-- What robot `i` observes in the frame `F`: the set of local positions of itself and of the
robots at distance at most `1`. -/
noncomputable def seenSet {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) : Finset P :=
  MobilityMatters.Common.Multiplicity.observe .none (visiblePositions (.limited 1) F c i)

/-- One FSYNC round with rigid moves: every robot goes to the global point of the destination
the rule computes from the pattern, its own local position and its observed set. -/
noncomputable def fsyncStep {n : ℕ} (rule : Multiset P → P → Finset P → P) (F : Multiset P)
    (fr : Fin n → Frame) (c : Config n) : Config n :=
  fun i => (fr i).toGlobal (rule F ((fr i).toLocal (c i)) (seenSet (fr i) c i))

/-- The instances of [Hahn2024Large] Thm 1.1 (sufficiency half). -/
def HahnClass {n : ℕ} (start : Config n) (F : Multiset P) : Prop :=
  F.card = n ∧ F.Nodup ∧ Function.Injective start ∧ (∀ i j, dist (start i) (start j) ≤ 1) ∧
    SymmetricityDivides start F ∧ UnitDiscConnected F

/-- The rule forms every pattern of the class: every FSYNC run of the rule from an instance of
the class stops on a configuration similar to the pattern. -/
def Forms (rule : Multiset P → P → Finset P → P) : Prop :=
  ∀ {n : ℕ} (F : Multiset P) (pos : ℕ → Config n) (fr : ℕ → Fin n → Frame),
    HahnClass (pos 0) F → (∀ t i, UnitChiralFrame (fr t i)) →
    (∀ t, pos (t + 1) = fsyncStep rule F (fr t) (pos t)) →
    GoalTerminating pos F

/-- The complex coordinate of a point of the plane. -/
def toC (x : P) : ℂ := ⟨x 0, x 1⟩

/-- The point of the plane with a given complex coordinate. -/
noncomputable def ofC (z : ℂ) : P := pt z.re z.im

/-- `toC` undoes `ofC`: the complex coordinate of the point `ofC z` built from `z` is `z` again. No hypotheses. -/
theorem toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC, ofC, pt]

/-- `ofC` undoes `toC`: rebuilding the point from the complex coordinate `toC x` of a point `x` of the plane recovers `x`. No hypotheses. -/
theorem ofC_toC (x : P) : ofC (toC x) = x := by
  ext i; fin_cases i <;> simp [toC, ofC, pt]

/-- `toC` is injective: two points of the plane with the same complex coordinate are the same point, via `ofC_toC`. -/
theorem toC_injective : Function.Injective toC := fun x y h => by
  rw [← ofC_toC x, ← ofC_toC y, h]

/-- Squared complex norm in coordinates: for `w : ℂ`, `‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2`. -/
theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Euclidean distance in complex coordinates: `dist x y = ‖toC x - toC y‖`, the complex norm of the difference of the coordinates. -/
theorem dist_eq_toC (x y : P) : dist x y = ‖toC x - toC y‖ := by
  rw [EuclideanSpace.dist_eq, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
  simp [toC, Real.dist_eq, sq_abs]
  ring_nf

/-- `toC` preserves subtraction: the complex coordinate of `x - y` is the difference of the complex coordinates of `x` and `y`. -/
theorem toC_sub (x y : P) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

/-- `toC` preserves addition: the complex coordinate of `x + y` is the sum of the complex coordinates of `x` and `y`. -/
theorem toC_add (x y : P) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

/-- The rotation of a frame as a complex number. -/
def frU (F : Frame) : ℂ := ⟨F.R 0 0, F.R 1 0⟩

/-- For a frame `F` with `hdet : F.R.det = 1` (no reflection; `F.R` is orthogonal), the second column is forced by the first: `F.R 0 1 = - F.R 1 0`, `F.R 1 1 = F.R 0 0`, and the first column is a unit vector, `F.R 0 0 ^ 2 + F.R 1 0 ^ 2 = 1`. -/
theorem rot_entries (F : Frame) (hdet : F.R.det = 1) :
    F.R 0 1 = - F.R 1 0 ∧ F.R 1 1 = F.R 0 0 ∧ F.R 0 0 ^ 2 + F.R 1 0 ^ 2 = 1 := by
  have h := F.orthogonal
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01
  rw [Matrix.det_fin_two] at hdet
  have hs : (F.R 0 1 + F.R 1 0) ^ 2 + (F.R 1 1 - F.R 0 0) ^ 2 = 0 := by nlinarith
  have h1 : F.R 0 1 + F.R 1 0 = 0 := by nlinarith [sq_nonneg (F.R 0 1 + F.R 1 0), sq_nonneg (F.R 1 1 - F.R 0 0)]
  have h2 : F.R 1 1 - F.R 0 0 = 0 := by nlinarith [sq_nonneg (F.R 0 1 + F.R 1 0), sq_nonneg (F.R 1 1 - F.R 0 0)]
  refine ⟨by linarith, by linarith, by nlinarith⟩

/-- With `hdet : F.R.det = 1`, the rotation `frU F` (the first column of `F.R` read as a complex number) is a unit: `‖frU F‖ = 1`. -/
theorem norm_frU (F : Frame) (hdet : F.R.det = 1) : ‖frU F‖ = 1 := by
  obtain ⟨-, -, h⟩ := rot_entries F hdet
  have : ‖frU F‖ ^ 2 = 1 := by rw [norm_sq_eq]; simpa [frU] using h
  have h0 : 0 ≤ ‖frU F‖ := norm_nonneg _
  nlinarith

/-- For a frame `F` with `hdet : F.R.det = 1` and global unit `hs : F.scale = 1`, `toC` sends the local coordinates `F.toLocal x` to `frU F * (toC x - toC F.origin)`: translate by the frame origin, then rotate by `frU F`. -/
theorem toC_toLocal (F : Frame) (hdet : F.R.det = 1) (hs : F.scale = 1) (x : P) :
    toC (F.toLocal x) = frU F * (toC x - toC F.origin) := by
  obtain ⟨h1, h2, -⟩ := rot_entries F hdet
  apply Complex.ext <;>
    simp [toC, frU, Frame.toLocal, hs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2] <;> ring

/-- Inverse of `toC_toLocal`: for a frame `F` with `hdet : F.R.det = 1` and `hs : F.scale = 1`, `toC (F.toGlobal u) = toC F.origin + (starRingEnd ℂ) (frU F) * toC u`, i.e. rotate the local coordinate `u` by the conjugate of `frU F` and translate by the frame origin. -/
theorem toC_toGlobal (F : Frame) (hdet : F.R.det = 1) (hs : F.scale = 1) (u : P) :
    toC (F.toGlobal u) = toC F.origin + (starRingEnd ℂ) (frU F) * toC u := by
  have h := toC_toLocal F hdet hs (F.toGlobal u)
  rw [Frame.toLocal_toGlobal] at h
  have hn := norm_frU F hdet
  have hc : (starRingEnd ℂ) (frU F) * frU F = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  rw [h, ← mul_assoc, hc]; ring

/-- `rotAbout c θ x` rotates `x` about `c` by the angle `θ` (in the cos/sin form); in complex coordinates this is `toC c + Complex.exp (θ * Complex.I) * (toC x - toC c)`. No hypotheses. -/
theorem toC_rotAbout (c : P) (θ : ℝ) (x : P) :
    toC (rotAbout c θ x) = toC c + Complex.exp (θ * Complex.I) * (toC x - toC c) := by
  apply Complex.ext <;> simp [toC, rotAbout, pt, Complex.exp_re, Complex.exp_im] <;> ring

/-! ## The rule in complex coordinates -/

/-- The centroid of a finite set of points. -/
noncomputable def cen (S : Finset ℂ) : ℂ := (∑ x ∈ S, x) / (S.card : ℂ)

/-- The set translated so that its centroid is `0`. -/
noncomputable def ctr (S : Finset ℂ) : Finset ℂ := S.image (fun x => x - cen S)

/-- Multiplication by `a` maps the set `R` onto itself. -/
def Stabl (R : Finset ℂ) (a : ℂ) : Prop := R.image (fun x => a * x) = R

/-- The set has a nontrivial rotational symmetry about its centroid. -/
def Nontriv (S : Finset ℂ) : Prop := ∃ a : ℂ, a ≠ 1 ∧ Stabl (ctr S) a

/-- The set is the image of the pattern under a direct similarity. -/
def SimC (S : Finset ℂ) (G : Multiset ℂ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ S.val = G.map (fun g => a * g + b)

/-- The least element of a finite set of reals (`1` for the empty set). -/
noncomputable def mnd (T : Finset ℝ) : ℝ := if h : T.Nonempty then T.min' h else 1

/-- The least distance from `x` to the other points of `S`. -/
noncomputable def minD (S : Finset ℂ) (x : ℂ) : ℝ := mnd ((S.erase x).image (fun y => ‖y - x‖))

/-- Two sets differ by a rotation about `0`. -/
def rotRel (T T' : Finset ℂ) : Prop := ∃ a : ℂ, ‖a‖ = 1 ∧ T' = T.image (fun x => a * x)

/-- `rotRel` is reflexive: every set `T` is related to itself, witnessed by the rotation `a = 1`, whose norm is `1` and which sends every point `x` to `x`, so `T.image (fun x => 1 * x) = T`. No hypotheses. -/
theorem rotRel_refl (T : Finset ℂ) : rotRel T T := ⟨1, by simp, by simp⟩

/-- `rotRel` is symmetric. If `h : rotRel T T'`, witnessed by a unit `a` with `T' = T.image (fun x => a * x)`, then `T` is obtained from `T'` by the inverse rotation `a⁻¹`, which is again a unit (as `‖a‖ = 1`, so `a ≠ 0`); applying it to each `a * x` recovers `x`. The conclusion is `rotRel T' T`. -/
theorem rotRel_symm {T T' : Finset ℂ} (h : rotRel T T') : rotRel T' T := by
  obtain ⟨a, ha, rfl⟩ := h
  have ha0 : a ≠ 0 := by intro h0; rw [h0] at ha; simp at ha
  refine ⟨a⁻¹, by rw [norm_inv, ha, inv_one], ?_⟩
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := T)]
  apply Finset.image_congr
  intro x _
  simp [Function.comp, ← mul_assoc, inv_mul_cancel₀ ha0]

/-- `rotRel` is transitive. If `h : rotRel T T'` is witnessed by a unit `a` and `h' : rotRel T' T''` by a unit `b`, then `T''` is the image of `T` under the composite rotation `b * a`, a unit since `‖b * a‖ = ‖b‖ * ‖a‖ = 1`; applying `b` after `a` to each `x` gives `(b * a) * x`. -/
theorem rotRel_trans {T T' T'' : Finset ℂ} (h : rotRel T T') (h' : rotRel T' T'') :
    rotRel T T'' := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨b * a, by rw [norm_mul, ha, hb, one_mul], ?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp [Function.comp, mul_assoc]

/-- The setoid of sets up to rotation about `0`. -/
def rotSetoid : Setoid (Finset ℂ) where
  r := rotRel
  iseqv := ⟨rotRel_refl, rotRel_symm, rotRel_trans⟩

/-- A chosen representative of the rotation class of a set. -/
noncomputable def rep (T : Finset ℂ) : Finset ℂ := (Quotient.mk rotSetoid T).out

/-- The chosen representative `rep T` of the rotation class of `T` (`rotSetoid`, the setoid from `rotRel`) is related to `T` itself: `rotRel (rep T) T`. This is the exactness of the quotient at `Quotient.mk rotSetoid T`, whose chosen representative is `rep T` by definition. No hypotheses. -/
theorem rep_rel (T : Finset ℂ) : rotRel (rep T) T :=
  Quotient.exact (Quotient.out_eq (Quotient.mk rotSetoid T))

/-- Rotationally related sets have the same chosen representative: if `h : rotRel T T'`, then `rep T = rep T'`. Both are the chosen representatives of the same quotient class, since `h` identifies `T` and `T'` in `rotSetoid`. -/
theorem rep_eq {T T' : Finset ℂ} (h : rotRel T T') : rep T = rep T' :=
  congrArg Quotient.out (Quotient.sound (s := rotSetoid) h)

/-- The rotation that takes the representative to the set. -/
noncomputable def rotA (T : Finset ℂ) : ℂ := Classical.choose (rep_rel T)

/-- The specification of `rotA T`, the rotation chosen from `rep_rel T` by `Classical.choose`. It is a unit, `‖rotA T‖ = 1`, and applying it to the representative gives `T`: `T = (rep T).image (fun x => rotA T * x)`. No hypotheses. -/
theorem rotA_spec (T : Finset ℂ) :
    ‖rotA T‖ = 1 ∧ T = (rep T).image (fun x => rotA T * x) :=
  Classical.choose_spec (rep_rel T)

/-- `rotA T` is nonzero. Indeed `rotA_spec T` gives `‖rotA T‖ = 1`, which is impossible if `rotA T = 0`, whose norm is `0`. No hypotheses. -/
theorem rotA_ne (T : Finset ℂ) : rotA T ≠ 0 := by
  intro h; have := (rotA_spec T).1; rw [h] at this; simp at this

/-- A formation map for the representative `R`: equivariant under the rotations that fix `R`,
injective on `R`, onto a direct-similar copy of the pattern of radius at most `1/2`. -/
def Good (G : Multiset ℂ) (R : Finset ℂ) (β : ℂ → ℂ) : Prop :=
  (∀ a, Stabl R a → ∀ y ∈ R, β (a * y) = a * β y) ∧ Set.InjOn β R ∧
    (∃ a b : ℂ, a ≠ 0 ∧ R.val.map β = G.map (fun g => a * g + b)) ∧ ∀ y ∈ R, ‖β y‖ ≤ 1 / 2

open Classical in
/-- The chosen formation map (the identity if none exists). -/
noncomputable def formMap (G : Multiset ℂ) (R : Finset ℂ) : ℂ → ℂ :=
  if h : ∃ β, Good G R β then Classical.choose h else id

/-- If a formation map for the pattern `G` and representative `R` exists, i.e. `h : ∃ β, Good G R β`, then the chosen map `formMap G R` is such a map: `Good G R (formMap G R)`. The map is defined as the chosen witness when `h` holds, and this is its specification; `Good` packages equivariance under stabilising rotations, injectivity on `R`, mapping `R.val` onto a direct-similar copy of `G`, and values of norm at most `1 / 2`. -/
theorem formMap_good {G : Multiset ℂ} {R : Finset ℂ} (h : ∃ β, Good G R β) :
    Good G R (formMap G R) := by
  unfold formMap; rw [dif_pos h]; exact Classical.choose_spec h

/-- `formMap` is equivariant under rotations fixing its representative. Given the pattern `G`, representative `R`, a rotation `a` with `ha : Stabl R a` (so `R.image (fun x => a * x) = R`), and a point `y ∈ R`, the conclusion is `formMap G R (a * y) = a * formMap G R y`. If some `β` satisfies `Good G R β`, this is the equivariance clause of `Good` for `formMap G R`; otherwise `formMap G R` is the identity, for which the equation is immediate. -/
theorem formMap_equiv (G : Multiset ℂ) (R : Finset ℂ) (a : ℂ) (ha : Stabl R a) (y : ℂ)
    (hy : y ∈ R) : formMap G R (a * y) = a * formMap G R y := by
  by_cases h : ∃ β, Good G R β
  · exact (formMap_good h).1 a ha y hy
  · unfold formMap; rw [dif_neg h]; rfl

open Classical in
/-- **The rule** in complex coordinates, with the direction `v` of the symmetry-breaking move. -/
noncomputable def ruleC (G : Multiset ℂ) (v x : ℂ) (S : Finset ℂ) : ℂ :=
  if SimC S G then x
  else if Nontriv S ∧ cen S ∈ S then
    (if x = cen S then x + ((minD S x / 8 : ℝ) : ℂ) * v else (x + cen S) / 2)
  else cen S + rotA (ctr S) * formMap G (rep (ctr S)) ((rotA (ctr S))⁻¹ * (x - cen S))

/-! ## Equivariance of the rule under the frames -/

/-- For an injective map `f` (hypothesis `hf`), the underlying multiset of the image of a finite set `S` is the image of the underlying multiset: `(S.image f).val = S.val.map f`. Injectivity makes `S.image f` deduplication-free, so `Finset.image_val` needs no deduplication. No other hypotheses. -/
theorem image_val_inj {f : ℂ → ℂ} (hf : Function.Injective f) (S : Finset ℂ) :
    (S.image f).val = S.val.map f := by
  rw [Finset.image_val, Multiset.dedup_eq_self.2 (S.nodup.map hf)]

/-- The affine map `w ↦ u * (w - w0)` is injective whenever the multiplier `hu : u ≠ 0` holds (the shift `w0` is arbitrary). Equality of two values gives, after cancelling the nonzero factor `u`, equality of the shifted arguments, hence of the original points. -/
theorem laff_inj {u : ℂ} (hu : u ≠ 0) (w0 : ℂ) : Function.Injective (fun w => u * (w - w0)) := by
  intro x y h
  have := mul_left_cancel₀ hu h
  simpa using this

/-- The centroid `cen` commutes with the affine map `w ↦ u * (w - w0)`, provided `hu : u ≠ 0` (so the map is injective and cardinalities are preserved) and `hS : S.Nonempty` (so `S.card ≠ 0` and the division defining `cen` is by a nonzero scalar). The conclusion is `cen (S.image (fun w => u * (w - w0))) = u * (cen S - w0)`: the centroid of the image is the image of the centroid. -/
theorem cen_image {u : ℂ} (hu : u ≠ 0) (w0 : ℂ) {S : Finset ℂ} (hS : S.Nonempty) :
    cen (S.image (fun w => u * (w - w0))) = u * (cen S - w0) := by
  unfold cen
  rw [Finset.sum_image (fun x _ y _ h => laff_inj hu w0 h),
    Finset.card_image_of_injective _ (laff_inj hu w0)]
  have hc : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hS)
  have : ∑ x ∈ S, u * (x - w0) = u * (∑ x ∈ S, x) - u * S.card * w0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [this]
  field_simp

/-- Centring commutes with the affine map `w ↦ u * (w - w0)`. The hypothesis `hu : u ≠ 0` makes the map injective, and `hS : S.Nonempty` makes the centroid `cen S` well behaved (its defining division is by the nonzero cardinality). Since `ctr` shifts a set by its centroid, the centred image is the image of the centred set under the scaling `x ↦ u * x` about `0`. -/
theorem ctr_image {u : ℂ} (hu : u ≠ 0) (w0 : ℂ) {S : Finset ℂ} (hS : S.Nonempty) :
    ctr (S.image (fun w => u * (w - w0))) = (ctr S).image (fun x => u * x) := by
  unfold ctr
  rw [cen_image hu w0 hS, Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp only [Function.comp]
  ring

/-- Scaling a set by `u` (the map `x ↦ u * x`) preserves stabilisation, for `hu : u ≠ 0`. `Stabl R a` means `R.image (fun x => a * x) = R`; scaling commutes with multiplication by `a`, and the scaling map is injective, so `a` stabilises the scaled set exactly when it stabilises `R`. -/
theorem stabl_image {u : ℂ} (hu : u ≠ 0) (R : Finset ℂ) (a : ℂ) :
    Stabl (R.image (fun x => u * x)) a ↔ Stabl R a := by
  unfold Stabl
  have e : (R.image (fun x => u * x)).image (fun x => a * x)
      = (R.image (fun x => a * x)).image (fun x => u * x) := by
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr; intro x _; simp only [Function.comp]; ring
  rw [e]
  exact (Finset.image_injective (mul_right_injective₀ hu)).eq_iff

/-- Nontrivial rotational symmetry about the centroid is preserved by the affine map `w ↦ u * (w - w0)`. `Nontriv S` means some `a ≠ 1` stabilises `ctr S`; the hypotheses `hu : u ≠ 0` and `hS : S.Nonempty` let `ctr_image` and `stabl_image` transfer such an `a` between `S` and its image, in both directions. -/
theorem nontriv_image {u : ℂ} (hu : u ≠ 0) (w0 : ℂ) {S : Finset ℂ} (hS : S.Nonempty) :
    Nontriv (S.image (fun w => u * (w - w0))) ↔ Nontriv S := by
  unfold Nontriv
  rw [ctr_image hu w0 hS]
  simp only [stabl_image hu]

/-- A direct similarity sends a `SimC` set to a `SimC` set. From `h : SimC S G`, witnessed by `a ≠ 0` with `S.val = G.map (fun g => a * g + b)`, the image under `w ↦ p * w + q` is witnessed by `p * a ≠ 0` (using `hp : p ≠ 0`) and `p * b + q`: composing the two similarities. -/
theorem simC_affine {S : Finset ℂ} {G : Multiset ℂ} (h : SimC S G) {p q : ℂ} (hp : p ≠ 0) :
    SimC (S.image (fun w => p * w + q)) G := by
  obtain ⟨a, b, ha, hS⟩ := h
  have hinj : Function.Injective (fun w => p * w + q) := by
    intro x y hxy; exact mul_left_cancel₀ hp (by simpa using hxy)
  refine ⟨p * a, p * b + q, mul_ne_zero hp ha, ?_⟩
  rw [image_val_inj hinj, hS, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro g _; simp only [Function.comp]; ring

/-- The special case of `simC_affine` for the affine map `w ↦ u * (w - w0) = u * w + (-(u * w0))`, as an equivalence: with `hu : u ≠ 0`, `SimC` of the image holds exactly when `SimC S G` holds, applying `simC_affine` forwards with `p = u` and backwards with `p = u⁻¹`, `q = w0`. -/
theorem simC_image {u : ℂ} (hu : u ≠ 0) (w0 : ℂ) (S : Finset ℂ) (G : Multiset ℂ) :
    SimC (S.image (fun w => u * (w - w0))) G ↔ SimC S G := by
  constructor
  · intro h
    have := simC_affine h (p := u⁻¹) (q := w0) (inv_ne_zero hu)
    rwa [Finset.image_image, show ((fun w => u⁻¹ * w + w0) ∘ fun w => u * (w - w0)) = id by
      funext w; simp [Function.comp, ← mul_assoc, inv_mul_cancel₀ hu], Finset.image_id] at this
  · intro h
    have := simC_affine h (p := u) (q := -(u * w0)) hu
    rwa [show (fun w => u * w + -(u * w0)) = (fun w => u * (w - w0)) by funext w; ring] at this

/-- The least distance `minD` to the other points is unchanged by the rigid motion `w ↦ u * (w - w0)`, where `hu : ‖u‖ = 1` says `u` is a rotation (unit) and `w0` is a translation. The map sends `x` to `u * (x - w0)` and preserves all distances, so the set of distances from `x` in `S` is the same as the set of distances from its image in the image set. -/
theorem minD_image {u : ℂ} (hu : ‖u‖ = 1) (w0 : ℂ) (S : Finset ℂ) (x : ℂ) :
    minD (S.image (fun w => u * (w - w0))) (u * (x - w0)) = minD S x := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  unfold minD
  rw [← Finset.image_erase (laff_inj hu0 w0), Finset.image_image]
  congr 2
  funext y
  simp only [Function.comp]
  rw [← mul_sub, norm_mul, hu, one_mul]; congr 1; ring

/-- The chosen representative `rep` depends only on the rotation class `rotSetoid` of a set. Scaling `T` by a unit `u` (`hu : ‖u‖ = 1`) is a `rotRel` rotation about `0`, so `T.image (fun x => u * x)` lies in the same class and has the same chosen representative as `T`. -/
theorem rep_image {u : ℂ} (hu : ‖u‖ = 1) (T : Finset ℂ) :
    rep (T.image (fun x => u * x)) = rep T :=
  (rep_eq ⟨u, hu, rfl⟩).symm

/-- Equivariance of the generic (formation-map) branch of `ruleC` under the rigid motion `w ↦ u * (w - w0)`, with `hu : ‖u‖ = 1` and `hx : x ∈ S`. The left side applies the branch to the image set at the image point, using `cen` and `ctr` of the image and `rotA`/`rep`/`formMap` computed there; the right side applies the branch to `S` at `x` and then applies the affine map. The two agree because `cen_image`, `ctr_image` and `rep_image` transport the data, and `formMap_equiv` absorbs the change of `rotA`. -/
theorem form_equiv (G : Multiset ℂ) {u : ℂ} (hu : ‖u‖ = 1) (w0 : ℂ) {S : Finset ℂ} {x : ℂ}
    (hx : x ∈ S) :
    cen (S.image (fun w => u * (w - w0))) + rotA (ctr (S.image (fun w => u * (w - w0)))) *
      formMap G (rep (ctr (S.image (fun w => u * (w - w0)))))
        ((rotA (ctr (S.image (fun w => u * (w - w0)))))⁻¹ *
          (u * (x - w0) - cen (S.image (fun w => u * (w - w0)))))
      = u * ((cen S + rotA (ctr S) * formMap G (rep (ctr S)) ((rotA (ctr S))⁻¹ * (x - cen S)))
          - w0) := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hS : S.Nonempty := ⟨x, hx⟩
  rw [cen_image hu0 w0 hS, ctr_image hu0 w0 hS, rep_image hu]
  have ha := rotA_spec (ctr S)
  have ha' := rotA_spec ((ctr S).image (fun x => u * x))
  rw [rep_image hu] at ha'
  set T := ctr S
  set R0 := rep T
  set a := rotA T
  set a' := rotA (T.image (fun x => u * x))
  have ha0 : a ≠ 0 := rotA_ne T
  have ha0' : a' ≠ 0 := rotA_ne _
  have hxT : x - cen S ∈ T := Finset.mem_image_of_mem _ hx
  rw [ha.2] at hxT
  obtain ⟨r, hr, hrx⟩ := Finset.mem_image.1 hxT
  have hstab : Stabl R0 (a'⁻¹ * u * a) := by
    unfold Stabl
    have e1 : R0.image (fun y => a'⁻¹ * u * a * y)
        = ((R0.image (fun y => a * y)).image (fun y => u * y)).image (fun y => a'⁻¹ * y) := by
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr; intro y _; simp only [Function.comp]; ring
    rw [e1, ← ha.2, ha'.2, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := R0)]
    apply Finset.image_congr; intro y _
    simp [Function.comp, ← mul_assoc, inv_mul_cancel₀ ha0']
  have e2 : a'⁻¹ * (u * (x - w0) - u * (cen S - w0)) = (a'⁻¹ * u * a) * r := by
    rw [show x = a * r + cen S by rw [hrx]; ring]; ring
  have e3 : a⁻¹ * (x - cen S) = r := by
    rw [← hrx, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  rw [e2, e3, formMap_equiv G R0 _ hstab r hr]
  field_simp
  ring

/-- The whole rule `ruleC` is equivariant under the rigid motion `w ↦ u * (w - w0)`, with `hu : ‖u‖ = 1` and `hx : x ∈ S`. The symmetry-breaking direction transforms as `v ↦ u⁻¹ * v`, so the move at the image point is the image of the move at `x`. Each branch is handled separately: the `SimC` branch by `simC_image`, the `Nontriv`-and-centroid branch by `nontriv_image` and `minD_image`, and the generic branch by `form_equiv`. -/
theorem ruleC_equiv (G : Multiset ℂ) {u : ℂ} (hu : ‖u‖ = 1) (w0 v : ℂ) {S : Finset ℂ} {x : ℂ}
    (hx : x ∈ S) :
    ruleC G v (u * (x - w0)) (S.image (fun w => u * (w - w0)))
      = u * (ruleC G (u⁻¹ * v) x S - w0) := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hS : S.Nonempty := ⟨x, hx⟩
  have hmem : cen (S.image (fun w => u * (w - w0))) ∈ S.image (fun w => u * (w - w0))
      ↔ cen S ∈ S := by
    rw [cen_image hu0 w0 hS]; exact (laff_inj hu0 w0).mem_finset_image
  have hxe : u * (x - w0) = cen (S.image (fun w => u * (w - w0))) ↔ x = cen S := by
    rw [cen_image hu0 w0 hS]; exact (laff_inj hu0 w0).eq_iff
  unfold ruleC
  rw [simC_image hu0 w0, nontriv_image hu0 w0 hS]
  by_cases h1 : SimC S G
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : Nontriv S ∧ cen S ∈ S
  · rw [if_pos (by rw [hmem]; exact h2), if_pos h2]
    by_cases h3 : x = cen S
    · rw [if_pos (hxe.2 h3), if_pos h3]
      have hm := minD_image hu w0 S x
      rw [hm]
      field_simp
      ring
    · rw [if_neg (fun h => h3 (hxe.1 h)), if_neg h3, cen_image hu0 w0 hS]
      ring
  · rw [if_neg (by rw [hmem]; exact h2), if_neg h2]
    exact form_equiv G hu w0 hx

/-! ## The rotations that fix a set -/

/-- The rotations about `0` (units of `ℂ`) that map `R` onto itself. -/
def stabG (R : Finset ℂ) : Subgroup ℂˣ where
  carrier := {a | Stabl R (a : ℂ)}
  one_mem' := by
    show Stabl R ((1 : ℂˣ) : ℂ)
    unfold Stabl; simp
  mul_mem' := by
    intro a b (ha : Stabl R (a : ℂ)) (hb : Stabl R (b : ℂ))
    show Stabl R ((a * b : ℂˣ) : ℂ)
    unfold Stabl at *
    rw [Units.val_mul]
    calc R.image (fun x => (a : ℂ) * b * x)
        = (R.image (fun x => (b : ℂ) * x)).image (fun x => (a : ℂ) * x) := by
          rw [Finset.image_image]; apply Finset.image_congr; intro x _
          simp [Function.comp, mul_assoc]
      _ = R := by rw [hb, ha]
  inv_mem' := by
    intro a (ha : Stabl R (a : ℂ))
    show Stabl R ((a⁻¹ : ℂˣ) : ℂ)
    unfold Stabl at *
    calc R.image (fun x => ((a⁻¹ : ℂˣ) : ℂ) * x)
        = (R.image (fun x => (a : ℂ) * x)).image (fun x => ((a⁻¹ : ℂˣ) : ℂ) * x) := by rw [ha]
      _ = R := by
          rw [Finset.image_image]
          conv_rhs => rw [← Finset.image_id (s := R)]
          apply Finset.image_congr; intro x _
          simp [Function.comp]

/-- Membership in the stabiliser subgroup `stabG R` of units is exactly `Stabl R (a : ℂ)` for the underlying complex number `a`: the subgroup's carrier is defined that way, so this is definitional. -/
theorem mem_stabG {R : Finset ℂ} {a : ℂˣ} : a ∈ stabG R ↔ Stabl R (a : ℂ) := Iff.rfl

/-- A stabiliser of a set containing a nonzero point is nonzero. If `ht : t ∈ R`, `ht0 : t ≠ 0` and `h : Stabl R a` (so `R.image (fun x => a * x) = R`), then `a = 0` would send every preimage of `t` to `0`, forcing `t = 0`. No hypotheses on `a` beyond `h` are needed. -/
theorem stabl_ne_zero {R : Finset ℂ} {t a : ℂ} (ht : t ∈ R) (ht0 : t ≠ 0) (h : Stabl R a) :
    a ≠ 0 := by
  intro ha0
  unfold Stabl at h
  rw [← h] at ht
  obtain ⟨y, _, hy⟩ := Finset.mem_image.1 ht
  rw [ha0, zero_mul] at hy
  exact ht0 hy.symm

/-- Stabilising a set maps its points into itself: if `h : Stabl R a`, i.e. `R.image (fun x => a * x) = R`, then for `hy : y ∈ R` the point `a * y` lies in the image, hence in `R`. -/
theorem stabl_mem {R : Finset ℂ} {a y : ℂ} (h : Stabl R a) (hy : y ∈ R) : a * y ∈ R := by
  unfold Stabl at h; rw [← h]; exact Finset.mem_image_of_mem _ hy

/-- The stabiliser subgroup `stabG R` of the units is finite when `R` contains a nonzero point `t` (`ht : t ∈ R`, `ht0 : t ≠ 0`). Membership in `stabG R` means `Stabl R (a : ℂ)`, i.e. multiplication by `a` maps `R` onto itself, and such an `a` is recovered from `a * t`, which lies in the finite set `R`; hence `stabG R` injects into `R`. -/
theorem stabG_finite {R : Finset ℂ} {t : ℂ} (ht : t ∈ R) (ht0 : t ≠ 0) : Finite (stabG R) := by
  refine Finite.of_injective (β := {x // x ∈ R})
    (fun a : stabG R => ⟨((a : ℂˣ) : ℂ) * t, stabl_mem a.2 ht⟩) ?_
  intro a b hab
  have : ((a : ℂˣ) : ℂ) * t = ((b : ℂˣ) : ℂ) * t := congrArg Subtype.val hab
  exact Subtype.ext (Units.ext (mul_right_cancel₀ ht0 this))

/-- A stabiliser of a set containing a nonzero point is a unit: if `ht : t ∈ R`, `ht0 : t ≠ 0` and `h : Stabl R a` (multiplication by `a` maps `R` onto itself), then `‖a‖ = 1`. Finiteness of `stabG R` (`stabG_finite`) forces a positive power of `a` to be `1`, and taking norms gives `‖a‖ = 1`. -/
theorem stabl_norm {R : Finset ℂ} {t a : ℂ} (ht : t ∈ R) (ht0 : t ≠ 0) (h : Stabl R a) :
    ‖a‖ = 1 := by
  have ha0 := stabl_ne_zero ht ht0 h
  have hfin := stabG_finite ht ht0
  set u : ℂˣ := Units.mk0 a ha0
  have hu : u ∈ stabG R := by rw [mem_stabG]; simpa [u] using h
  have hN : Nat.card (stabG R) ≠ 0 := Nat.card_pos.ne'
  have hp : (⟨u, hu⟩ : stabG R) ^ Nat.card (stabG R) = 1 := pow_card_eq_one'
  have h1 : u ^ Nat.card (stabG R) = 1 := by
    have := congrArg (stabG R).subtype hp
    rwa [map_pow, map_one] at this
  have hp' : a ^ Nat.card (stabG R) = 1 := by
    have h2 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
    exact h2
  have : ‖a‖ ^ Nat.card (stabG R) = 1 := by rw [← norm_pow, hp', norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this

/-! ## One round of the rule on the global positions -/

/-- The invariant of the run: distinct positions, all within distance `1` of each other. -/
def Inv {n : ℕ} (z : Fin n → ℂ) : Prop := Function.Injective z ∧ ∀ i j, ‖z i - z j‖ ≤ 1

/-- One round in global complex coordinates, with the break directions `v`. -/
noncomputable def stepC {n : ℕ} (G : Multiset ℂ) (v : Fin n → ℂ) (z : Fin n → ℂ) :
    Fin n → ℂ :=
  fun i => ruleC G (v i) (z i) (Finset.univ.image z)

/-- For an injective position function `z`, the underlying multiset of the image finset `Finset.univ.image z` is the image of `Finset.univ.val` under `z`, with no duplication: injectivity makes `Finset.univ.val.map z` nodup, so `dedup` removes nothing. -/
theorem univ_image_val {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    (Finset.univ.image z).val = Finset.univ.val.map z := by
  rw [Finset.image_val, Multiset.dedup_eq_self.2 (Finset.univ.nodup.map hz)]

/-- For an injective position function `z`, the image `Finset.univ.image z` has cardinality `n`: injectivity makes the image as large as `Finset.univ`, whose cardinality is `Fintype.card (Fin n) = n`. -/
theorem card_univ_image {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    (Finset.univ.image z).card = n := by
  rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]

/-- The centroid `cen` of the image of an injective position function `z` is the ordinary average `(∑ i, z i) / n`. Injectivity makes the sum over the image finset equal the sum over `Fin n`, and `card_univ_image` gives the denominator `n`. -/
theorem cen_univ {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    cen (Finset.univ.image z) = (∑ i, z i) / (n : ℂ) := by
  unfold cen
  rw [Finset.sum_image (fun x _ y _ h => hz h), card_univ_image hz]

/-- A configuration already forming the pattern is fixed by one round of the rule: if `h : SimC (Finset.univ.image z) G` (the positions form a direct-similar copy of the pattern `G`), then `stepC G v z = z` for every break direction `v`. The first branch of `ruleC` leaves each robot in place. -/
theorem stepC_formed {n : ℕ} (G : Multiset ℂ) (v z : Fin n → ℂ)
    (h : SimC (Finset.univ.image z) G) : stepC G v z = z := by
  funext i; unfold stepC ruleC; rw [if_pos h]

/-- One round of `stepC` forms the pattern from a non-similar configuration that is not in the break case. The hypotheses are `hinv : Inv z` (distinct positions, pairwise distance at most `1`); `h1 : ¬ SimC (Finset.univ.image z) G` (the configuration does not already form the pattern); `h2 : ¬ (Nontriv (Finset.univ.image z) ∧ cen (Finset.univ.image z) ∈ Finset.univ.image z)` (the centroid is not an occupied point of a configuration with a nontrivial rotational symmetry); and `hg`, existence of a formation map `β` with `Good G (rep (ctr (Finset.univ.image z))) β` for the representative of the centroid-translated configuration. The conclusion is `Inv (stepC G v z)` (distinct positions, pairwise distance at most `1`, since `β` has norm at most `1/2`) and `SimC (Finset.univ.image (stepC G v z)) G`. -/
theorem stepC_form {n : ℕ} (G : Multiset ℂ) (v z : Fin n → ℂ) (hinv : Inv z)
    (h1 : ¬ SimC (Finset.univ.image z) G)
    (h2 : ¬ (Nontriv (Finset.univ.image z) ∧ cen (Finset.univ.image z) ∈ Finset.univ.image z))
    (hg : ∃ β, Good G (rep (ctr (Finset.univ.image z))) β) :
    Inv (stepC G v z) ∧ SimC (Finset.univ.image (stepC G v z)) G := by
  set S := Finset.univ.image z
  set μ := cen S
  set T := ctr S
  set R0 := rep T
  set a := rotA T
  set β := formMap G R0
  have hgood : Good G R0 β := formMap_good hg
  have ha := rotA_spec T
  have ha0 : a ≠ 0 := rotA_ne T
  have hstep : ∀ i, stepC G v z i = μ + a * β (a⁻¹ * (z i - μ)) := by
    intro i; unfold stepC ruleC; rw [if_neg h1, if_neg h2]
  set y : Fin n → ℂ := fun i => a⁻¹ * (z i - μ)
  have hy : ∀ i, y i ∈ R0 := by
    intro i
    have hT : z i - μ ∈ T := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [ha.2] at hT
    obtain ⟨r, hr, hrx⟩ := Finset.mem_image.1 hT
    have : y i = r := by
      simp only [y]; rw [← hrx, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
    rw [this]; exact hr
  have hyinj : Function.Injective y := by
    intro i j hij
    have := mul_left_cancel₀ (inv_ne_zero ha0) hij
    exact hinv.1 (by simpa using this)
  have hyval : Finset.univ.val.map y = R0.val := by
    rw [Multiset.Nodup.ext (Finset.univ.nodup.map hyinj) R0.nodup]
    intro r
    constructor
    · intro hr; obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hr; exact hy i
    · intro hr
      have hT : a * r ∈ T := by rw [ha.2]; exact Finset.mem_image_of_mem _ hr
      obtain ⟨w, hw, hwr⟩ := Finset.mem_image.1 hT
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      refine Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _, ?_⟩
      simp only [y]; rw [hwr, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  obtain ⟨hequiv, hinjβ, ⟨a0, b0, ha00, hmap⟩, hnorm⟩ := hgood
  have hinj' : Function.Injective (stepC G v z) := by
    intro i j hij
    rw [hstep, hstep] at hij
    have h' : β (y i) = β (y j) := mul_left_cancel₀ ha0 (add_left_cancel hij)
    exact hyinj (hinjβ (hy i) (hy j) h')
  refine ⟨⟨hinj', ?_⟩, ?_⟩
  · intro i j
    rw [hstep, hstep]
    have e : μ + a * β (y i) - (μ + a * β (y j)) = a * (β (y i) - β (y j)) := by ring
    rw [e, norm_mul, ha.1, one_mul]
    calc ‖β (y i) - β (y j)‖ ≤ ‖β (y i)‖ + ‖β (y j)‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (hnorm _ (hy i)) (hnorm _ (hy j))
      _ = 1 := by norm_num
  · refine ⟨a * a0, a * b0 + μ, mul_ne_zero ha0 ha00, ?_⟩
    rw [univ_image_val hinj']
    have e : Finset.univ.val.map (stepC G v z)
        = (Finset.univ.val.map y).map (fun w => μ + a * β w) := by
      rw [Multiset.map_map]; apply Multiset.map_congr rfl; intro i _; exact hstep i
    rw [e, hyval, show (fun w => μ + a * β w) = (fun w => μ + a * w) ∘ β from rfl,
      ← Multiset.map_map, hmap, Multiset.map_map]
    apply Multiset.map_congr rfl; intro g _; simp only [Function.comp]; ring

/-- The specification of `minD S x`, the least distance from `x` to the other points of `S`. If `hne : (S.erase x).Nonempty` (some point of `S` differs from `x`), then `minD S x` is positive, it is at most `‖y - x‖` for every `y ∈ S` with `y ≠ x`, and it is attained: some `y ∈ S` with `y ≠ x` satisfies `minD S x = ‖y - x‖`. -/
theorem minD_spec {S : Finset ℂ} {x : ℂ} (hne : (S.erase x).Nonempty) :
    0 < minD S x ∧ (∀ y ∈ S, y ≠ x → minD S x ≤ ‖y - x‖) ∧
      ∃ y ∈ S, y ≠ x ∧ minD S x = ‖y - x‖ := by
  have hne' : ((S.erase x).image (fun y => ‖y - x‖)).Nonempty := hne.image _
  have hm : minD S x = ((S.erase x).image (fun y => ‖y - x‖)).min' hne' := by
    unfold minD mnd; rw [dif_pos hne']
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne')
  have hy' := Finset.mem_erase.1 hy
  refine ⟨?_, ?_, ⟨y, hy'.2, hy'.1, by rw [hm, hyx]⟩⟩
  · rw [hm, ← hyx]; exact norm_pos_iff.2 (sub_ne_zero.2 hy'.1)
  · intro w hw hwx
    rw [hm]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hwx, hw⟩))

/-- The break round: when a configuration has a nontrivial rotational symmetry about its centroid and the centroid is itself occupied (`h2 : Nontriv (Finset.univ.image z) ∧ cen (Finset.univ.image z) ∈ Finset.univ.image z`), one round of `stepC` moves the robot at the centroid a small distance `δ = minD S μ / 8` in the unit direction `v i0` (`hv : ∀ i, ‖v i‖ = 1`) and halves every other robot's distance to the centroid. Under `hinv : Inv z` (distinct positions, pairwise distance at most `1`), `hn : 2 ≤ n`, and `h1 : ¬ SimC (Finset.univ.image z) G`, the conclusion is `Inv (stepC G v z)` and `¬ Nontriv (Finset.univ.image (stepC G v z))`: the new configuration has no nontrivial rotational symmetry about its own centroid. -/
theorem stepC_break {n : ℕ} (G : Multiset ℂ) (v z : Fin n → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    (hinv : Inv z) (hn : 2 ≤ n)
    (h1 : ¬ SimC (Finset.univ.image z) G)
    (h2 : Nontriv (Finset.univ.image z) ∧ cen (Finset.univ.image z) ∈ Finset.univ.image z) :
    Inv (stepC G v z) ∧ ¬ Nontriv (Finset.univ.image (stepC G v z)) := by
  set S := Finset.univ.image z
  set μ := cen S
  obtain ⟨i0, -, hi0⟩ := Finset.mem_image.1 h2.2
  have hother : ∃ j, j ≠ i0 := by
    by_cases h : i0 = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; intro h'; simp [Fin.ext_iff] at h'⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
  obtain ⟨j1, hj1⟩ := hother
  have hne : (S.erase μ).Nonempty :=
    ⟨z j1, Finset.mem_erase.2 ⟨fun h => hj1 (hinv.1 (h.trans hi0.symm)),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  obtain ⟨hm0, hmle, ⟨y1, hy1, -, hy1e⟩⟩ := minD_spec hne
  set m := minD S μ with hmdef
  have hm1 : m ≤ 1 := by
    rw [hy1e]; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy1; rw [← hi0]; exact hinv.2 _ _
  set δ : ℝ := m / 8 with hδdef
  have hδ : 0 < δ := by positivity
  have hstep : ∀ i, stepC G v z i
      = (z i + μ) / 2 + (if i = i0 then ((δ : ℝ) : ℂ) * v i0 else 0) := by
    intro i
    unfold stepC ruleC
    rw [if_neg h1, if_pos h2]
    by_cases hi : i = i0
    · subst hi; rw [if_pos hi0, if_pos rfl, hi0, ← hmdef, ← hδdef]; ring
    · have : z i ≠ μ := fun h => hi (hinv.1 (h.trans hi0.symm))
      rw [if_neg this, if_neg hi, add_zero]
  have hfar : ∀ i, i ≠ i0 → m ≤ ‖z i - μ‖ := by
    intro i hi
    exact hmle _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun h => hi (hinv.1 (h.trans hi0.symm)))
  have hnear : ∀ i, ‖z i - μ‖ ≤ 1 := by intro i; rw [← hi0]; exact hinv.2 _ _
  have hv0 := hv i0
  have hd0 : stepC G v z i0 - μ = ((δ : ℝ) : ℂ) * v i0 := by
    rw [hstep, if_pos rfl, ← hi0]; ring
  have hd : ∀ i, i ≠ i0 → stepC G v z i - μ = (z i - μ) / 2 := by
    intro i hi; rw [hstep, if_neg hi]; ring
  have hnd0 : ‖stepC G v z i0 - μ‖ = δ := by
    rw [hd0, norm_mul, hv0, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hnd : ∀ i, i ≠ i0 → ‖stepC G v z i - μ‖ = ‖z i - μ‖ / 2 := by
    intro i hi; rw [hd i hi, norm_div]; simp
  have hhalf : ∀ i, ‖stepC G v z i - μ‖ ≤ 1 / 2 := by
    intro i
    by_cases hi : i = i0
    · subst hi; rw [hnd0]; linarith
    · rw [hnd i hi]; linarith [hnear i]
  have hinj' : Function.Injective (stepC G v z) := by
    intro i j hij
    by_cases hi : i = i0
    · by_cases hj : j = i0
      · rw [hi, hj]
      · exfalso
        have h1' := hnd0; rw [hi] at hij; rw [hij, hnd j hj] at h1'
        have := hfar j hj; linarith
    · by_cases hj : j = i0
      · exfalso
        have h1' := hnd0; rw [hj] at hij; rw [← hij, hnd i hi] at h1'
        have := hfar i hi; linarith
      · have := congrArg (fun w => w - μ) hij
        rw [hd i hi, hd j hj] at this
        have : z i = z j := by linear_combination 2 * this
        exact hinv.1 this
  refine ⟨⟨hinj', ?_⟩, ?_⟩
  · intro i j
    calc ‖stepC G v z i - stepC G v z j‖
        = ‖(stepC G v z i - μ) - (stepC G v z j - μ)‖ := by ring_nf
      _ ≤ ‖stepC G v z i - μ‖ + ‖stepC G v z j - μ‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (hhalf i) (hhalf j)
      _ = 1 := by norm_num
  · -- the new configuration has no nontrivial rotational symmetry
    rintro ⟨a, ha1, ha⟩
    have hn0 : (n : ℂ) ≠ 0 := by norm_cast; omega
    have hsum : ∑ i, z i = (n : ℂ) * μ := by
      simp only [μ, S]; rw [cen_univ hinv.1]; field_simp
    have hcen' : cen (Finset.univ.image (stepC G v z))
        = μ + ((δ : ℝ) : ℂ) * v i0 / (n : ℂ) := by
      rw [cen_univ hinj']
      simp only [hstep]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0, if_pos (Finset.mem_univ _),
        ← Finset.sum_div, Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    obtain ⟨μ', hμ'⟩ : ∃ μ', cen (Finset.univ.image (stepC G v z)) = μ' := ⟨_, rfl⟩
    rw [hμ'] at hcen'
    have hctr : ctr (Finset.univ.image (stepC G v z))
        = (Finset.univ.image (stepC G v z)).image (fun x => x - μ') := by
      unfold ctr; rw [hμ']
    rw [hctr] at ha
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hdn : δ / n ≤ δ / 2 := div_le_div_of_nonneg_left hδ.le (by norm_num) hnr
    obtain ⟨p, hpdef⟩ : ∃ p, p = stepC G v z i0 - μ' := ⟨_, rfl⟩
    have hp : p = (((δ - δ / n : ℝ)) : ℂ) * v i0 := by
      have : stepC G v z i0 = z i0 + ((δ : ℝ) : ℂ) * v i0 := by
        rw [hstep, if_pos rfl, hi0]; ring
      rw [hpdef, hcen', this, hi0]; push_cast; field_simp; ring
    have hpn : ‖p‖ = δ - δ / n := by
      rw [hp, norm_mul, hv0, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      linarith
    have hppos : 0 < ‖p‖ := by rw [hpn]; linarith
    have hpmem : p ∈ (Finset.univ.image (stepC G v z)).image (fun x => x - μ') := by
      rw [hpdef]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hp0 : p ≠ 0 := norm_pos_iff.1 hppos
    have han := stabl_norm hpmem hp0 ha
    have hap := stabl_mem ha hpmem
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 hap
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    have hnj : ‖stepC G v z j - μ'‖ = ‖p‖ := by rw [hwe, norm_mul, han, one_mul]
    by_cases hj : j = i0
    · apply ha1
      rw [hj, ← hpdef] at hwe
      have : a * p = 1 * p := by rw [one_mul]; exact hwe.symm
      exact mul_right_cancel₀ hp0 this
    · exfalso
      have hmu : ‖μ' - μ‖ = δ / n := by
        rw [hcen', add_sub_cancel_left, norm_div, norm_mul, hv0, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hδ, Complex.norm_natCast]
      have htri : ‖stepC G v z j - μ‖ ≤ ‖stepC G v z j - μ'‖ + ‖μ' - μ‖ := by
        calc ‖stepC G v z j - μ‖ = ‖(stepC G v z j - μ') + (μ' - μ)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [hnd j hj, hnj, hpn, hmu] at htri
      have := hfar j hj
      linarith

/-! ## An equivariant bijection between two free invariant sets -/

/-- Cancellation for the free action of `H` on `A`. If `fA` says that no non-identity element of `H` fixes any point of `A` (as a complex number), and `g1, g2 ∈ H` satisfy `(g1 : ℂ) * x = (g2 : ℂ) * x` for some `x ∈ A`, then `g1 = g2`: the element `g2⁻¹ * g1` fixes `x`, so freeness forces it to be `1`. -/
theorem free_cancel {H : Subgroup ℂˣ} {A : Finset ℂ}
    (fA : ∀ h ∈ H, ∀ x ∈ A, (h : ℂ) * x = x → h = 1) {x : ℂ} (hx : x ∈ A)
    {g1 g2 : ℂˣ} (hg1 : g1 ∈ H) (hg2 : g2 ∈ H) (h : (g1 : ℂ) * x = g2 * x) : g1 = g2 := by
  have e : ((g2⁻¹ * g1 : ℂˣ) : ℂ) * x = x := by
    rw [Units.val_mul, mul_assoc, h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul]
  have := fA _ (H.mul_mem (H.inv_mem hg2) hg1) x hx e
  exact (inv_mul_eq_one.1 this).symm

open Classical in
/-- The part of the `H`-orbit of `x` lying in `A` is no larger than the `H`-orbit of `y ∈ B` (`hy`), provided `B` is invariant under `H` (`hB`) and `H` acts freely on `B` (`fB`: no non-identity element of `H` fixes a point of `B`). No hypothesis is placed on `A` or `x`. The conclusion compares the filtered orbit sets: the number of `z ∈ A` of the form `(h : ℂ) * x` for some `h ∈ H` is at most the number of `z ∈ B` of the form `(h : ℂ) * y` for some `h ∈ H`. The map sending a point of the `A`-orbit to the corresponding point of the `B`-orbit is well-defined by freeness (`free_cancel`). -/
theorem orbit_card_le (H : Subgroup ℂˣ) (A B : Finset ℂ) {x y : ℂ} (hy : y ∈ B)
    (hB : ∀ h ∈ H, ∀ y ∈ B, (h : ℂ) * y ∈ B)
    (fB : ∀ h ∈ H, ∀ y ∈ B, (h : ℂ) * y = y → h = 1) :
    (A.filter (fun z => ∃ h ∈ H, z = (h : ℂ) * x)).card
      ≤ (B.filter (fun z => ∃ h ∈ H, z = (h : ℂ) * y)).card := by
  let f : ℂ → ℂ := fun z => if hz : ∃ h ∈ H, z = (h : ℂ) * x then
    ((Classical.choose hz : ℂˣ) : ℂ) * y else 0
  apply Finset.card_le_card_of_injOn f
  · intro z hz
    have hz' := (Finset.mem_filter.1 hz).2
    have hs := Classical.choose_spec hz'
    simp only [Finset.coe_filter, Set.mem_setOf_eq, f, dif_pos hz']
    exact ⟨hB _ hs.1 y hy, _, hs.1, rfl⟩
  · intro z1 hz1 z2 hz2 he
    have h1 := (Finset.mem_filter.1 hz1).2
    have h2 := (Finset.mem_filter.1 hz2).2
    simp only [f, dif_pos h1, dif_pos h2] at he
    have hs1 := Classical.choose_spec h1
    have hs2 := Classical.choose_spec h2
    have := free_cancel fB hy hs1.1 hs2.1 he
    rw [hs1.2, hs2.2, this]

/-- Any two finite `H`-invariant sets of the same cardinality on which `H` acts freely admit an `H`-equivariant bijection. The hypotheses are `A.card = N` and `A.card = B.card`; invariance of `A` and `B` under multiplication by every element of `H`; and freeness on both sets (no non-identity element of `H` fixes a point of `A`, resp. of `B`). The conclusion gives a map `β : ℂ → ℂ` sending `A` into `B`, injective on `A`, and equivariant: `β ((h : ℂ) * x) = (h : ℂ) * β x` for all `h ∈ H` and `x ∈ A`. The proof proceeds by induction on `N`, removing one orbit from each set at a time (`orbit_card_le` shows the orbits have the same size). -/
theorem exists_equivariant (H : Subgroup ℂˣ) : ∀ (N : ℕ) (A B : Finset ℂ), A.card = N →
    A.card = B.card → (∀ h ∈ H, ∀ x ∈ A, (h : ℂ) * x ∈ A) →
    (∀ h ∈ H, ∀ y ∈ B, (h : ℂ) * y ∈ B) → (∀ h ∈ H, ∀ x ∈ A, (h : ℂ) * x = x → h = 1) →
    (∀ h ∈ H, ∀ y ∈ B, (h : ℂ) * y = y → h = 1) →
    ∃ β : ℂ → ℂ, (∀ x ∈ A, β x ∈ B) ∧ Set.InjOn β A ∧
      (∀ h ∈ H, ∀ x ∈ A, β ((h : ℂ) * x) = (h : ℂ) * β x) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A B hN hcard hA hB fA fB
  rcases A.eq_empty_or_nonempty with hAe | ⟨x, hx⟩
  · refine ⟨id, ?_, ?_, ?_⟩ <;> simp [hAe]
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, ← hcard]; exact Finset.card_pos.2 ⟨x, hx⟩
  obtain ⟨y, hy⟩ := hBne
  set Ox := A.filter (fun z => ∃ h ∈ H, z = (h : ℂ) * x) with hOx
  set Oy := B.filter (fun z => ∃ h ∈ H, z = (h : ℂ) * y) with hOy
  have hcardO : Ox.card = Oy.card :=
    le_antisymm (orbit_card_le H A B hy hB fB) (orbit_card_le H B A hx hA fA)
  have hxO : x ∈ Ox := Finset.mem_filter.2 ⟨hx, 1, H.one_mem, by simp⟩
  have hOxA : Ox ⊆ A := Finset.filter_subset _ _
  have hOyB : Oy ⊆ B := Finset.filter_subset _ _
  set A' := A \ Ox
  set B' := B \ Oy
  have hA'lt : A'.card < N := by
    rw [Finset.card_sdiff_of_subset hOxA, ← hN]
    have := Finset.card_pos.2 ⟨x, hxO⟩
    have := Finset.card_le_card hOxA
    omega
  have hA'B' : A'.card = B'.card := by
    rw [Finset.card_sdiff_of_subset hOxA, Finset.card_sdiff_of_subset hOyB, hcard, hcardO]
  have inv' : ∀ (X : Finset ℂ) (w : ℂ), (∀ h ∈ H, ∀ x ∈ X, (h : ℂ) * x ∈ X) →
      ∀ h ∈ H, ∀ z ∈ X \ X.filter (fun z => ∃ h ∈ H, z = (h : ℂ) * w),
        (h : ℂ) * z ∈ X \ X.filter (fun z => ∃ h ∈ H, z = (h : ℂ) * w) := by
    intro X w hX h hh z hz
    rw [Finset.mem_sdiff, Finset.mem_filter] at hz ⊢
    refine ⟨hX h hh z hz.1, ?_⟩
    rintro ⟨-, g, hg, hgz⟩
    apply hz.2
    refine ⟨hz.1, h⁻¹ * g, H.mul_mem (H.inv_mem hh) hg, ?_⟩
    rw [Units.val_mul, mul_assoc, ← hgz, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  obtain ⟨β', hβ'B, hβ'inj, hβ'eq⟩ := ih A'.card hA'lt A' B' rfl hA'B' (inv' A x hA)
    (inv' B y hB) (fun h hh z hz => fA h hh z (Finset.mem_sdiff.1 hz).1)
    (fun h hh z hz => fB h hh z (Finset.mem_sdiff.1 hz).1)
  let β : ℂ → ℂ := fun z => if hz : ∃ h ∈ H, z = (h : ℂ) * x then
    ((Classical.choose hz : ℂˣ) : ℂ) * y else β' z
  have hA'mem : ∀ z ∈ A, ¬ (∃ h ∈ H, z = (h : ℂ) * x) → z ∈ A' := by
    intro z hz hn
    rw [Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨hz, fun h => hn h.2⟩
  refine ⟨β, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hz' : ∃ h ∈ H, z = (h : ℂ) * x
    · simp only [β, dif_pos hz']
      exact hB _ (Classical.choose_spec hz').1 y hy
    · simp only [β, dif_neg hz']
      exact (Finset.mem_sdiff.1 (hβ'B z (hA'mem z hz hz'))).1
  · intro z1 hz1 z2 hz2 he
    by_cases h1 : ∃ h ∈ H, z1 = (h : ℂ) * x
    · by_cases h2 : ∃ h ∈ H, z2 = (h : ℂ) * x
      · simp only [β, dif_pos h1, dif_pos h2] at he
        have hs1 := Classical.choose_spec h1
        have hs2 := Classical.choose_spec h2
        have := free_cancel fB hy hs1.1 hs2.1 he
        rw [hs1.2, hs2.2, this]
      · exfalso
        simp only [β, dif_pos h1, dif_neg h2] at he
        have hm := hβ'B z2 (hA'mem z2 hz2 h2)
        rw [← he, Finset.mem_sdiff] at hm
        apply hm.2
        have hs1 := Classical.choose_spec h1
        exact Finset.mem_filter.2 ⟨hB _ hs1.1 y hy, _, hs1.1, rfl⟩
    · by_cases h2 : ∃ h ∈ H, z2 = (h : ℂ) * x
      · exfalso
        simp only [β, dif_neg h1, dif_pos h2] at he
        have hm := hβ'B z1 (hA'mem z1 hz1 h1)
        rw [he, Finset.mem_sdiff] at hm
        apply hm.2
        have hs2 := Classical.choose_spec h2
        exact Finset.mem_filter.2 ⟨hB _ hs2.1 y hy, _, hs2.1, rfl⟩
      · simp only [β, dif_neg h1, dif_neg h2] at he
        exact hβ'inj (hA'mem z1 hz1 h1) (hA'mem z2 hz2 h2) he
  · intro h hh z hz
    by_cases hz' : ∃ g ∈ H, z = (g : ℂ) * x
    · have hs := Classical.choose_spec hz'
      have hz'' : ∃ g ∈ H, (h : ℂ) * z = (g : ℂ) * x :=
        ⟨h * Classical.choose hz', H.mul_mem hh hs.1, by rw [Units.val_mul, mul_assoc, ← hs.2]⟩
      have hs' := Classical.choose_spec hz''
      simp only [β, dif_pos hz', dif_pos hz'']
      have e : Classical.choose hz'' = h * Classical.choose hz' := by
        apply free_cancel fA hx hs'.1 (H.mul_mem hh hs.1)
        rw [← hs'.2, Units.val_mul, mul_assoc, ← hs.2]
      rw [e, Units.val_mul, mul_assoc]
    · have hzA' := hA'mem z hz hz'
      have hhz := inv' A x hA h hh z hzA'
      have hn : ¬ ∃ g ∈ H, (h : ℂ) * z = (g : ℂ) * x := by
        intro hc; exact (Finset.mem_sdiff.1 hhz).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hhz).1, hc⟩)
      simp only [β, dif_neg hz', dif_neg hn]
      exact hβ'eq h hh z hzA'

/-! ## Formation maps exist -/

/-- A formation map exists under the stated symmetry and freeness hypotheses. Given the pattern `G` and the representative `R0` with `hG : G.Nodup` and `hcard : Multiset.card G = R0.card`, a distinguished point `t ∈ R0` with `ht0 : t ≠ 0`, and a centre `cF` for `G`, the hypotheses say: `hinv` says `G` is invariant under every rotation in `stabG R0` about `cF`; `hfreeR` and `hfreeG` say that no nontrivial rotation in `stabG R0` fixes a point of `R0`, resp. a point of `G` relative to `cF`. The conclusion is `∃ β, Good G R0 β`: a map equivariant under the rotations fixing `R0`, injective on `R0`, mapping `R0` onto a direct-similar copy of `G`, with values of norm at most `1 / 2`. -/
theorem good_of (G : Multiset ℂ) (R0 : Finset ℂ) (hG : G.Nodup)
    (hcard : Multiset.card G = R0.card) {t : ℂ} (ht : t ∈ R0) (ht0 : t ≠ 0) (cF : ℂ)
    (hinv : ∀ h ∈ stabG R0, ∀ g ∈ G, cF + (h : ℂ) * (g - cF) ∈ G)
    (hfreeR : ∀ h ∈ stabG R0, ∀ r ∈ R0, (h : ℂ) * r = r → h = 1)
    (hfreeG : ∀ h ∈ stabG R0, ∀ g ∈ G, (h : ℂ) * (g - cF) = g - cF → h = 1) :
    ∃ β, Good G R0 β := by
  classical
  set s : ℝ := ∑ g ∈ G.toFinset, ‖g - cF‖
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set lam : ℝ := 1 / (2 * (1 + s))
  have hlam : 0 < lam := by positivity
  have hlam0 : ((lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  set f : ℂ → ℂ := fun g => (lam : ℂ) * (g - cF)
  have hf : Function.Injective f := laff_inj hlam0 cF
  set B := (G.map f).toFinset
  have hBval : B.val = G.map f := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 (hG.map hf)]
  have hBcard : B.card = R0.card := by
    rw [← hcard, Finset.card_def, hBval, Multiset.card_map]
  have hmemB : ∀ w, w ∈ B ↔ ∃ g ∈ G, f g = w := by
    intro w; rw [Multiset.mem_toFinset, Multiset.mem_map]
  obtain ⟨β, hβB, hβinj, hβeq⟩ := exists_equivariant (stabG R0) R0.card R0 B rfl hBcard.symm
    (fun h hh x hx => stabl_mem hh hx)
    (fun h hh y hy => by
      obtain ⟨g, hg, rfl⟩ := (hmemB y).1 hy
      refine (hmemB _).2 ⟨_, hinv h hh g hg, ?_⟩
      simp only [f]; ring)
    hfreeR
    (fun h hh y hy hfix => by
      obtain ⟨g, hg, rfl⟩ := (hmemB y).1 hy
      apply hfreeG h hh g hg
      simp only [f] at hfix
      have : (lam : ℂ) * ((h : ℂ) * (g - cF)) = (lam : ℂ) * (g - cF) := by
        rw [← hfix]; ring
      exact mul_left_cancel₀ hlam0 this)
  refine ⟨β, ?_, hβinj, ⟨lam, -(lam * cF), hlam0, ?_⟩, ?_⟩
  · intro a ha y hy
    have ha0 := stabl_ne_zero ht ht0 ha
    have hu : Units.mk0 a ha0 ∈ stabG R0 := by rw [mem_stabG]; simpa using ha
    simpa using hβeq _ hu y hy
  · have himg : R0.image β = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw; exact hβB r hr
      · rw [Finset.card_image_of_injOn hβinj, hBcard]
    have e : R0.val.map β = B.val := by
      rw [← himg, Finset.image_val, Multiset.dedup_eq_self.2 (R0.nodup.map_on
        (fun x hx y hy h => hβinj hx hy h))]
    rw [e, hBval]
    apply Multiset.map_congr rfl; intro g _; simp only [f]; ring
  · intro y hy
    obtain ⟨g, hg, hgy⟩ := (hmemB _).1 (hβB y hy)
    rw [← hgy]
    simp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
    have hle : ‖g - cF‖ ≤ s :=
      Finset.single_le_sum (f := fun g => ‖g - cF‖) (fun _ _ => norm_nonneg _)
        (Multiset.mem_toFinset.2 hg)
    calc lam * ‖g - cF‖ ≤ lam * s := mul_le_mul_of_nonneg_left hle hlam.le
      _ ≤ 1 / 2 := by
        simp only [lam]; rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

/-- The chosen representative `rep T` has the same rotational symmetries as `T` itself: multiplication by `b` maps `rep T` onto itself (`Stabl (rep T) b`) exactly when it maps `T` onto itself (`Stabl T b`). No hypotheses. -/
theorem stabl_rep (T : Finset ℂ) (b : ℂ) : Stabl (rep T) b ↔ Stabl T b := by
  have := stabl_image (rotA_ne T) (rep T) b
  rw [← (rotA_spec T).2] at this
  exact this.symm

/-- The chosen representative `rep T` of the rotation class of `T` has the same cardinality as `T`, since `T` is the image of `rep T` under multiplication by `rotA T`. No hypotheses. -/
theorem card_rep (T : Finset ℂ) : (rep T).card = T.card := by
  conv_rhs => rw [(rotA_spec T).2]
  rw [Finset.card_image_of_injective _ (mul_right_injective₀ (rotA_ne T))]

/-- If `T` contains a nonzero point `t` (`ht : t ∈ T`, `ht0 : t ≠ 0`), then the representative `rep T` also contains a nonzero point: `t` is the image of some `r ∈ rep T` under multiplication by `rotA T`, and `rotA T` is nonzero. -/
theorem rep_nonzero {T : Finset ℂ} {t : ℂ} (ht : t ∈ T) (ht0 : t ≠ 0) : ∃ r ∈ rep T, r ≠ 0 := by
  rw [(rotA_spec T).2] at ht
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ht
  exact ⟨r, hr, fun h => ht0 (by rw [h, mul_zero])⟩

/-- The centred set `ctr (Finset.univ.image z)` contains a nonzero point when `z` is injective (`hz`) and there are at least two indices (`hn : 2 ≤ n`): the images of the first two indices cannot both be the centroid `cen (Finset.univ.image z)`. -/
theorem ctr_nonzero {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) (hn : 2 ≤ n) :
    ∃ t ∈ ctr (Finset.univ.image z), t ≠ 0 := by
  set μ := cen (Finset.univ.image z)
  have m0 : z ⟨0, by omega⟩ - μ ∈ ctr (Finset.univ.image z) :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have m1 : z ⟨1, by omega⟩ - μ ∈ ctr (Finset.univ.image z) :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  by_cases h : z ⟨0, by omega⟩ - μ = 0
  · refine ⟨_, m1, fun h1 => ?_⟩
    have := hz (sub_left_injective (h.trans h1.symm))
    simp [Fin.ext_iff] at this
  · exact ⟨_, m0, h⟩

/-- The centred set `ctr (Finset.univ.image z)` has cardinality `n` when `z` is injective (`hz`): subtracting the centroid `cen (Finset.univ.image z)` is injective, so `ctr` does not collapse points of `Finset.univ.image z`. -/
theorem card_ctr {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    (ctr (Finset.univ.image z)).card = n := by
  unfold ctr
  rw [Finset.card_image_of_injective _ (sub_left_injective), card_univ_image hz]

/-- In the asymmetric case a formation map exists. -/
theorem good_trivial {n : ℕ} (G : Multiset ℂ) (hG : G.Nodup) (hGc : Multiset.card G = n)
    (hn : 2 ≤ n) {z : Fin n → ℂ} (hz : Function.Injective z)
    (hnt : ¬ Nontriv (Finset.univ.image z)) :
    ∃ β, Good G (rep (ctr (Finset.univ.image z))) β := by
  obtain ⟨t, ht, ht0⟩ := ctr_nonzero hz hn
  obtain ⟨r, hr, hr0⟩ := rep_nonzero ht ht0
  have hone : ∀ h ∈ stabG (rep (ctr (Finset.univ.image z))), h = 1 := by
    intro h hh
    by_contra hne
    apply hnt
    refine ⟨h, fun h1 => hne (Units.ext h1), ?_⟩
    exact (stabl_rep _ _).1 hh
  refine good_of G _ hG ?_ hr hr0 0 ?_ ?_ ?_
  · rw [card_rep, card_ctr hz, hGc]
  · intro h hh g hg; rw [hone h hh]; simpa using hg
  · intro h hh _ _ _; exact hone h hh
  · intro h hh _ _ _; exact hone h hh

/-! ## The symmetric start: `ρ(I) ∣ ρ(F)` gives a symmetric formation map -/

/-- The first coordinate of the point `pt a b` is `a`. No hypotheses. -/
theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.pt_apply_zero a b
/-- The second coordinate of the point `pt a b` is `b`. No hypotheses. -/
theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.pt_apply_one a b

/-- Two points `pt a b` and `pt a' b'` of the plane are equal exactly when their coordinates agree: `a = a'` and `b = b'`. No hypotheses. -/
theorem pt_eq_pt {a b a' b' : ℝ} : pt a b = pt a' b' ↔ a = a' ∧ b = b' := MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.pt_eq_pt

/-- Rotations about the same centre `c` compose by adding angles: rotating `p` by `b` about `c` and then by `a` about `c` is the same as rotating `p` by `a + b` about `c`. No hypotheses. -/
theorem rotAbout_add (c : P) (a b : ℝ) (p : P) :
    rotAbout c a (rotAbout c b p) = rotAbout c (a + b) p := by
  simp only [rotAbout, pt_apply_zero, pt_apply_one, Real.cos_add, Real.sin_add, pt_eq_pt]
  constructor <;> ring

/-- Rotating `p` about `c` by `a` and by `b` gives the same point when `h` says the angles agree: either `a = b`, or `b = a + 2 * Real.pi`, a full extra turn. -/
theorem rotAbout_angle_eq {c p : P} {a b : ℝ} (h : a = b ∨ b = a + 2 * Real.pi) :
    rotAbout c a p = rotAbout c b p := by
  rcases h with rfl | rfl
  · rfl
  · unfold rotAbout; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **SEC-centre existence** (shared proof in `Shared.DupExistsIsseccentre`). -/
theorem exists_isSECCentre (F : Multiset P) (hF : F ≠ 0) : ∃ c, IsSECCentre F c :=
  MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.exists_isSECCentre F hF

/-- If `h : HasRegularPartition F c m`, i.e. `F` is the sum of parts each of which is a regular `m`-gon with centre `c`, then `m` divides the cardinality of `F`: each part has `m` points, so the total cardinality is a sum of multiples of `m`. -/
theorem dvd_card_of_hasRegularPartition {F : Multiset P} {c : P} {m : ℕ}
    (h : HasRegularPartition F c m) : m ∣ Multiset.card F :=
  MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre.dvd_card_of_hasRegularPartition h

theorem hasRegularPartition_one (F : Multiset P) (c : P) : HasRegularPartition F c 1 :=
  ⟨F.map (fun p => {p}), Multiset.sum_map_singleton F, fun Q hQ => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hQ
    exact isRegularGon_one c p⟩

theorem sum_map_map {α β : Type*} (f : α → β) (parts : Multiset (Multiset α)) :
    (parts.map (Multiset.map f)).sum = parts.sum.map f := by
  induction parts using Multiset.induction_on with
  | empty => simp
  | cons Q ps ih => simp [ih]

theorem sum_map_fix (f : P → P) (parts : Multiset (Multiset P))
    (h : ∀ Q ∈ parts, Q.map f = Q) : parts.sum.map f = parts.sum := by
  rw [← sum_map_map]
  congr 1
  conv_rhs => rw [← Multiset.map_id parts]
  exact Multiset.map_congr rfl h

/-- The regular gon of `IsRegularGon`, indexed by `Fin m`. -/
theorem gon_eq (c p : P) (m : ℕ) :
    (Finset.univ : Finset (Fin m)).val.map
      (fun j => rotAbout c (2 * Real.pi * ((j : ℕ) : ℝ) / (m : ℝ)) p)
    = (Finset.univ : Finset (Fin m)).val.map
      (fun j : Fin m => rotAbout c (2 * Real.pi * ((j : ℕ) : ℝ) / (m : ℝ)) p) := by
  simp [Multiset.bind_singleton]
  exact List.Perm.refl _

theorem gon_rot {c : P} {m : ℕ} (hm : 0 < m) {Q : Multiset P} (hQ : IsRegularGon c m Q) :
    Q.map (rotAbout c (2 * Real.pi / m)) = Q := by
  obtain ⟨p, rfl⟩ := hQ
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm0 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [gon_eq, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_univ_val_equiv (finRotate (m' + 1)), Multiset.map_map]
  apply Multiset.map_congr rfl
  intro j _
  simp only [Function.comp]
  rw [rotAbout_add]
  by_cases hj : j = Fin.last m'
  · subst hj
    rw [finRotate_last]
    symm
    apply rotAbout_angle_eq
    right
    simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero]
    field_simp
    push_cast
    ring
  · rw [coe_finRotate_of_ne_last hj]
    apply rotAbout_angle_eq
    left
    push_cast
    ring

theorem partition_rot {M : Multiset P} {c : P} {m : ℕ} (hm : 0 < m)
    (h : HasRegularPartition M c m) : M.map (rotAbout c (2 * Real.pi / m)) = M := by
  obtain ⟨parts, rfl, hQ⟩ := h
  exact sum_map_fix _ parts (fun Q hQm => gon_rot hm (hQ Q hQm))

theorem mid_norm (q w1 w2 : ℂ) :
    ‖q - (w1 + w2) / 2‖ ^ 2 = (‖q - w1‖ ^ 2 + ‖q - w2‖ ^ 2) / 2 - ‖w1 - w2‖ ^ 2 / 4 := by
  simp only [norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

/-- The SEC centre is unique (parallelogram law). -/
theorem secUnique {M : Multiset P} (hM : M ≠ 0) {c1 c2 : P} (h1 : IsSECCentre M c1)
    (h2 : IsSECCentre M c2) : c1 = c2 := by
  obtain ⟨r1, hr1, hm1⟩ := h1
  obtain ⟨r2, hr2, hm2⟩ := h2
  have e12 := hm1 c2 r2 hr2
  obtain ⟨p0, hp0⟩ := Multiset.exists_mem_of_ne_zero hM
  have hr0 : 0 ≤ r1 := le_trans dist_nonneg (hr1 p0 hp0)
  set w1 := toC c1
  set w2 := toC c2
  set d := ‖w1 - w2‖
  set X := r1 ^ 2 - d ^ 2 / 4 with hXdef
  have hbound : ∀ p ∈ M, ‖toC p - (w1 + w2) / 2‖ ^ 2 ≤ X := by
    intro p hp
    have a1 := hr1 p hp
    have a2 := hr2 p hp
    rw [dist_eq_toC] at a1 a2
    rw [mid_norm]
    have b1 : ‖toC p - w1‖ ^ 2 ≤ r1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    have b2 : ‖toC p - w2‖ ^ 2 ≤ r1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_trans a2 (hm2 c1 r1 hr1)) 2
    rw [hXdef]; linarith
  have hX : 0 ≤ X := le_trans (sq_nonneg _) (hbound p0 hp0)
  have key := hm1 (ofC ((w1 + w2) / 2)) (Real.sqrt X) (by
    intro p hp
    rw [dist_eq_toC, toC_ofC, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hbound p hp))
  have hle : r1 ^ 2 ≤ X := by
    have := pow_le_pow_left₀ hr0 key 2
    rwa [Real.sq_sqrt hX] at this
  have hd0 : d = 0 := by
    rw [hXdef] at hle
    nlinarith [norm_nonneg (w1 - w2)]
  apply toC_injective
  exact sub_eq_zero.1 (norm_eq_zero.1 hd0)

theorem exp_angle (j k : ℕ) :
    Complex.exp (((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I)
      = Complex.exp (2 * Real.pi * Complex.I / k) ^ j := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- A set invariant under a rotation of order `k` about a point outside it is a disjoint union of
regular `k`-gons about that point. -/
theorem orbit_partition (k : ℕ) (hk : 0 < k) (ζ μ : ℂ) (hζ : IsPrimitiveRoot ζ k) :
    ∀ (N : ℕ) (A : Finset ℂ), A.card = N → μ ∉ A → (∀ s ∈ A, μ + ζ * (s - μ) ∈ A) →
      ∃ parts : Multiset (Multiset ℂ), parts.sum = A.val ∧ ∀ Q ∈ parts, ∃ x : ℂ,
        Q = (Finset.univ : Finset (Fin k)).val.map (fun j : Fin k => μ + ζ ^ (j : ℕ) * (x - μ)) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A hN hμ hcl
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, by simp, by simp⟩
  have hxμ : x ≠ μ := fun h => hμ (h ▸ hx)
  have horb : ∀ j : ℕ, μ + ζ ^ j * (x - μ) ∈ A := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j ihj =>
      have := hcl _ ihj
      rw [show μ + ζ ^ (j + 1) * (x - μ) = μ + ζ * ((μ + ζ ^ j * (x - μ)) - μ) by ring]
      exact this
  set f : Fin k → ℂ := fun j => μ + ζ ^ (j : ℕ) * (x - μ)
  have hf : Function.Injective f := by
    intro i j hij
    have h1 : ζ ^ (i : ℕ) * (x - μ) = ζ ^ (j : ℕ) * (x - μ) := add_left_cancel hij
    have h2 := mul_right_cancel₀ (sub_ne_zero.2 hxμ) h1
    exact Fin.ext (hζ.pow_inj i.2 j.2 h2)
  set O := (Finset.univ : Finset (Fin k)).val.map f
  have hOnd : O.Nodup := Finset.univ.nodup.map hf
  have hOA : ∀ w ∈ O, w ∈ A := by
    intro w hw; obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hw; exact horb j
  set A' := A \ O.toFinset
  have hxO : x ∈ O.toFinset :=
    Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨⟨0, hk⟩, Finset.mem_univ_val _, by simp [f]⟩)
  have hOsub : O.toFinset ⊆ A := fun w hw => hOA w (Multiset.mem_toFinset.1 hw)
  have hlt : A'.card < N := by
    rw [Finset.card_sdiff_of_subset hOsub, ← hN]
    have := Finset.card_pos.2 ⟨x, hxO⟩
    have := Finset.card_le_card hOsub
    omega
  have hcl' : ∀ s ∈ A', μ + ζ * (s - μ) ∈ A' := by
    intro s hs
    rw [Finset.mem_sdiff] at hs ⊢
    refine ⟨hcl s hs.1, fun hO => hs.2 ?_⟩
    rw [Multiset.mem_toFinset] at hO ⊢
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hO
    refine Multiset.mem_map.2 ⟨⟨(k - 1 + j) % k, Nat.mod_lt _ hk⟩, Finset.mem_univ_val _, ?_⟩
    simp only [f] at hj ⊢
    have hζk : ζ ^ k = 1 := hζ.pow_eq_one
    have e1 : ζ ^ ((k - 1 + j) % k) = ζ ^ (k - 1 + (j : ℕ)) := by
      conv_rhs => rw [← Nat.mod_add_div (k - 1 + (j : ℕ)) k, pow_add, pow_mul, hζk, one_pow,
        mul_one]
    rw [e1]
    have e2 : ζ * (s - μ) = ζ ^ (j : ℕ) * (x - μ) := by linear_combination -hj
    have e3 : ζ ^ (k - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hk, hζk]
    calc μ + ζ ^ (k - 1 + (j : ℕ)) * (x - μ) = μ + ζ ^ (k - 1) * (ζ ^ (j : ℕ) * (x - μ)) := by
          rw [pow_add]; ring
      _ = μ + ζ ^ (k - 1) * (ζ * (s - μ)) := by rw [e2]
      _ = s := by rw [← mul_assoc, e3]; ring
  obtain ⟨parts, hsum, hparts⟩ :=
    ih A'.card hlt A' rfl (fun h => hμ (Finset.mem_sdiff.1 h).1) hcl'
  refine ⟨O ::ₘ parts, ?_, ?_⟩
  · rw [Multiset.sum_cons, hsum]
    have hdisj : Disjoint O A'.val := Multiset.disjoint_left.2 (fun hwO hwA' =>
      (Finset.mem_sdiff.1 hwA').2 (Multiset.mem_toFinset.2 hwO))
    apply (Multiset.Nodup.ext (Multiset.nodup_add.2 ⟨hOnd, A'.nodup, hdisj⟩) A.nodup).2
    intro w
    rw [Multiset.mem_add, Finset.mem_val, Finset.mem_val, Finset.mem_sdiff, Multiset.mem_toFinset]
    constructor
    · rintro (h | h)
      · exact hOA w h
      · exact h.1
    · intro h
      by_cases hw : w ∈ O
      · left; exact hw
      · right; exact ⟨h, hw⟩
  · intro Q hQ
    rcases Multiset.mem_cons.1 hQ with rfl | hQ
    · exact ⟨x, rfl⟩
    · exact hparts Q hQ

/-- **The symmetric start.**  If the start has a nontrivial rotational symmetry of order `k` about
its centroid and no robot on the centroid, then `ρ(I) = k`, so `k ∣ ρ(F)`, the pattern is
invariant under the rotation by `2π/k` about its SEC centre, which it does not contain, and an
equivariant formation map exists. -/
theorem sym_good {n : ℕ} (F : Multiset P) (hF : F.Nodup) (hcard : Multiset.card F = n)
    (hF0 : F ≠ 0) (c0 : Config n) (hinj : Function.Injective c0)
    (hdiv : SymmetricityDivides c0 F)
    (hnt : Nontriv (Finset.univ.image (fun i => toC (c0 i))))
    (hcen : cen (Finset.univ.image (fun i => toC (c0 i))) ∉
      Finset.univ.image (fun i => toC (c0 i))) :
    ∃ β, Good (F.map toC) (rep (ctr (Finset.univ.image (fun i => toC (c0 i))))) β := by
  classical
  set z : Fin n → ℂ := fun i => toC (c0 i) with hzdef
  have hz : Function.Injective z := fun i j h => hinj (toC_injective h)
  set S := Finset.univ.image z
  set μ := cen S
  set T := ctr S
  have hn : 0 < n := by rw [← hcard]; exact Multiset.card_pos.2 hF0
  have hT0 : (0 : ℂ) ∉ T := by
    intro h
    obtain ⟨s, hs, hs0⟩ := Finset.mem_image.1 h
    rw [sub_eq_zero] at hs0
    exact hcen (by rw [show μ = s from hs0.symm]; exact hs)
  have ht : z ⟨0, hn⟩ - μ ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have ht0 : z ⟨0, hn⟩ - μ ≠ 0 := fun h => hT0 (h ▸ ht)
  set H := stabG T
  have : Finite H := stabG_finite ht ht0
  set k := Nat.card H
  have hk0 : 0 < k := Nat.card_pos
  have : NeZero k := ⟨hk0.ne'⟩
  have hle : H ≤ rootsOfUnity k ℂ := by
    intro h hh
    rw [_root_.mem_rootsOfUnity]
    have hp : (⟨h, hh⟩ : H) ^ k = 1 := pow_card_eq_one'
    have := congrArg H.subtype hp
    rwa [map_pow, map_one] at this
  have hHeq : H = rootsOfUnity k ℂ :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [Complex.card_rootsOfUnity])
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with hζdef
  have hprim : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk0.ne'
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζH : Units.mk0 ζ hζ0 ∈ H := by
    rw [hHeq, _root_.mem_rootsOfUnity]; ext; simp [hprim.pow_eq_one]
  have hstabζ : Stabl T ζ := by simpa using (mem_stabG.1 hζH)
  have hpowH : ∀ h ∈ H, ∃ j : ℕ, (h : ℂ) = ζ ^ j := by
    intro h hh
    rw [hHeq, Complex.mem_rootsOfUnity] at hh
    obtain ⟨i, -, hi⟩ := hh
    refine ⟨i, ?_⟩
    rw [← hi, hζdef, ← Complex.exp_nat_mul]; congr 1; ring
  have hk2 : 2 ≤ k := by
    obtain ⟨a, ha1, ha⟩ := hnt
    have ha0 := stabl_ne_zero ht ht0 ha
    have hu : Units.mk0 a ha0 ∈ H := by rw [mem_stabG]; simpa using ha
    obtain ⟨j, hj⟩ := hpowH _ hu
    by_contra hlt
    have hk1 : k = 1 := by omega
    apply ha1
    have h1 : ζ = 1 := by
      rw [hζdef, hk1, Nat.cast_one, div_one]; exact Complex.exp_two_pi_mul_I
    simpa [h1] using hj
  have hζ1 : ζ ≠ 1 := hprim.ne_one (by omega)
  have hζn : ‖ζ‖ = 1 := stabl_norm ht ht0 hstabζ
  have hSrot : ∀ w : ℂ, Stabl T w → ∀ s ∈ S, μ + w * (s - μ) ∈ S := by
    intro w hw s hs
    have h1 : w * (s - μ) ∈ T := stabl_mem hw (Finset.mem_image_of_mem _ hs)
    obtain ⟨s', hs', he⟩ := Finset.mem_image.1 h1
    rw [← he]
    have e : μ + (s' - cen S) = s' := by show cen S + (s' - cen S) = s'; ring
    rw [e]; exact hs'
  set M := strongSnapshot c0 with hMdef
  have hmemM : ∀ p, p ∈ M ↔ toC p ∈ S := by
    intro p
    simp only [hMdef, strongSnapshot, Multiset.mem_map, Finset.mem_univ_val, true_and, S,
      Finset.mem_image, Finset.mem_univ, hzdef]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, toC_injective hi⟩
  have hM0 : M ≠ 0 := by
    intro h
    have := (hmemM (c0 ⟨0, hn⟩)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [h] at this; simp at this
  have hSM : S.val = M.map toC := by
    simp only [S, hMdef, strongSnapshot]; rw [univ_image_val hz, Multiset.map_map]; rfl
  -- the centroid is the SEC centre
  have hsec : IsSECCentre M (ofC μ) := by
    obtain ⟨c', r, hr, hmin⟩ := exists_isSECCentre M hM0
    have hstabinv : Stabl T ζ⁻¹ := by
      have := H.inv_mem hζH; rw [mem_stabG] at this; simpa using this
    have hc'' : IsSECCentre M (ofC (μ + ζ * (toC c' - μ))) := by
      refine ⟨r, ?_, hmin⟩
      intro p hp
      have hp' : ofC (μ + ζ⁻¹ * (toC p - μ)) ∈ M := by
        rw [hmemM, toC_ofC]
        exact hSrot _ hstabinv _ ((hmemM p).1 hp)
      have h3 := hr _ hp'
      rw [dist_eq_toC, toC_ofC] at h3
      rw [dist_eq_toC, toC_ofC]
      calc ‖toC p - (μ + ζ * (toC c' - μ))‖
          = ‖ζ‖ * ‖μ + ζ⁻¹ * (toC p - μ) - toC c'‖ := by
            rw [← norm_mul]; congr 1
            have e : ζ * (μ + ζ⁻¹ * (toC p - μ) - toC c')
                = ζ * μ + (ζ * ζ⁻¹) * (toC p - μ) - ζ * toC c' := by ring
            rw [e, mul_inv_cancel₀ hζ0]; ring
        _ ≤ r := by rw [hζn, one_mul]; exact h3
    have heq := secUnique hM0 hc'' ⟨r, hr, hmin⟩
    have hcμ : toC c' = μ := by
      have h1 := congrArg toC heq
      rw [toC_ofC] at h1
      have h2 : (ζ - 1) * (toC c' - μ) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd (sub_eq_zero.1 h) hζ1
      · exact sub_eq_zero.1 h
    rw [← hcμ, ofC_toC]; exact ⟨r, hr, hmin⟩
  -- the start is a union of regular k-gons about the centroid
  have hpart : HasRegularPartition M (ofC μ) k := by
    obtain ⟨parts, hsum, hparts⟩ :=
      orbit_partition k hk0 ζ μ hprim S.card S rfl hcen (hSrot ζ hstabζ)
    refine ⟨parts.map (Multiset.map ofC), ?_, ?_⟩
    · rw [sum_map_map, hsum, hSM, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id M]
      apply Multiset.map_congr rfl; intro p _; simp [ofC_toC]
    · intro Q hQ
      obtain ⟨Q0, hQ0, rfl⟩ := Multiset.mem_map.1 hQ
      obtain ⟨x, rfl⟩ := hparts Q0 hQ0
      refine ⟨ofC x, ?_⟩
      rw [gon_eq, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro j _
      apply toC_injective
      simp only [Function.comp]
      rw [toC_ofC, toC_rotAbout, toC_ofC, toC_ofC, exp_angle]
  -- every symmetricity of the start divides k
  have hdivk : ∀ m, 0 < m → ∀ c, HasRegularPartition M c m → m ∣ k := by
    intro m hm c hp
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have : m = 1 := by omega
      rw [this]; exact one_dvd _
    have hrot := partition_rot hm hp
    set ω := Complex.exp (2 * Real.pi * Complex.I / m) with hωdef
    have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm.ne'
    have hω1 : ω ≠ 1 := hω.ne_one (by omega)
    have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    set cc := toC c
    have hφ : ∀ p, toC (rotAbout c (2 * Real.pi / m) p) = cc + ω * (toC p - cc) := by
      intro p; rw [toC_rotAbout, hωdef]; congr 3; push_cast; ring
    have hSmap : S.val.map (fun w => cc + ω * (w - cc)) = S.val := by
      have h1 := congrArg (Multiset.map toC) hrot
      rw [Multiset.map_map] at h1
      rw [hSM, Multiset.map_map]
      rw [← h1]
      apply Multiset.map_congr rfl; intro p _; simp only [Function.comp]; rw [hφ]
    have hcardS : (S.card : ℂ) ≠ 0 := by rw [card_univ_image hz]; exact_mod_cast hn.ne'
    have hcen' : μ = cc := by
      have hsum : ∑ s ∈ S, (cc + ω * (s - cc)) = ∑ s ∈ S, s := by
        rw [Finset.sum_eq_multiset_sum, hSmap, Finset.sum_eq_multiset_sum, Multiset.map_id']
      have e : ∑ s ∈ S, (cc + ω * (s - cc)) = S.card * cc + ω * (∑ s ∈ S, s - S.card * cc) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul]
      rw [e] at hsum
      have h2 : (ω - 1) * (∑ s ∈ S, s - S.card * cc) = 0 := by linear_combination hsum
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd (sub_eq_zero.1 h) hω1
      · show cen S = cc
        unfold cen; rw [sub_eq_zero.1 h]; field_simp
    have hstabω : Stabl T ω := by
      have hSimg : S.image (fun w => cc + ω * (w - cc)) = S := by
        apply Finset.val_injective
        rw [Finset.image_val, hSmap, Multiset.dedup_eq_self.2 S.nodup]
      unfold Stabl
      show (S.image (fun x => x - μ)).image (fun x => ω * x) = S.image (fun x => x - μ)
      rw [Finset.image_image]
      conv_rhs => rw [← hSimg, Finset.image_image]
      apply Finset.image_congr; intro w _; simp only [Function.comp]; rw [hcen']; ring
    have hu : Units.mk0 ω hω0 ∈ H := by rw [mem_stabG]; simpa using hstabω
    have h3 := orderOf_dvd_natCard (⟨Units.mk0 ω hω0, hu⟩ : H)
    have e1 : orderOf (⟨Units.mk0 ω hω0, hu⟩ : H) = orderOf (Units.mk0 ω hω0) :=
      (Subgroup.orderOf_coe _).symm
    rw [e1, ← orderOf_units, Units.val_mk0, ← hω.eq_orderOf] at h3
    exact h3
  have hsymM : symmetricity M = k := by
    unfold symmetricity
    apply IsGreatest.csSup_eq
    refine ⟨⟨hk0, ofC μ, hsec, hpart⟩, ?_⟩
    rintro m ⟨hm, c, -, hp⟩
    exact Nat.le_of_dvd hk0 (hdivk m hm c hp)
  -- the pattern side
  have hFcard : 0 < Multiset.card F := Multiset.card_pos.2 hF0
  have hρF : symmetricity F ∈
      {m : ℕ | 0 < m ∧ ∃ c, IsSECCentre F c ∧ HasRegularPartition F c m} := by
    apply Nat.sSup_mem
    · obtain ⟨c, hc⟩ := exists_isSECCentre F hF0
      exact ⟨1, one_pos, c, hc, hasRegularPartition_one F c⟩
    · refine ⟨Multiset.card F, ?_⟩
      rintro m ⟨-, c, -, hp⟩
      exact Nat.le_of_dvd hFcard (dvd_card_of_hasRegularPartition hp)
  obtain ⟨hρpos, cF, -, hpF⟩ := hρF
  set ρF := symmetricity F with hρFdef
  have hkρ : k ∣ ρF := by
    unfold SymmetricityDivides at hdiv; rw [← hsymM]; exact hdiv
  have hρ2 : 2 ≤ ρF := le_trans hk2 (Nat.le_of_dvd hρpos hkρ)
  have hrotF := partition_rot hρpos hpF
  set ω := Complex.exp (2 * Real.pi * Complex.I / ρF) with hωdef
  set cc := toC cF
  set G := F.map toC
  have hGrot : ∀ g ∈ G, cc + ω * (g - cc) ∈ G := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 hg
    have : rotAbout cF (2 * Real.pi / ρF) f ∈ F := by
      rw [← hrotF]; exact Multiset.mem_map_of_mem _ hf
    refine Multiset.mem_map.2 ⟨_, this, ?_⟩
    rw [toC_rotAbout, hωdef]; congr 3; push_cast; ring
  have hGpow : ∀ j : ℕ, ∀ g ∈ G, cc + ω ^ j * (g - cc) ∈ G := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      have := hGrot _ (ih g hg)
      rw [show cc + ω ^ (j + 1) * (g - cc) = cc + ω * ((cc + ω ^ j * (g - cc)) - cc) by ring]
      exact this
  obtain ⟨q, hq⟩ := hkρ
  have hq0 : (q : ℂ) ≠ 0 := by
    intro h; norm_cast at h; rw [h, mul_zero] at hq; omega
  have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hζω : ζ = ω ^ q := by
    rw [hζdef, hωdef, ← Complex.exp_nat_mul]; congr 1; rw [hq]; push_cast; field_simp
  have hcFF : cF ∉ F := by
    intro hmem
    obtain ⟨parts, hsumF, hQ⟩ := hpF
    rw [← hsumF] at hmem
    obtain ⟨Q, hQp, hcQ⟩ := Multiset.mem_join.1 hmem
    obtain ⟨p, rfl⟩ := hQ Q hQp
    rw [gon_eq] at hcQ hQp
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hcQ
    have hp : p = cF := by
      apply toC_injective
      have h1 := congrArg toC hj
      rw [toC_rotAbout] at h1
      have h2 : Complex.exp (((2 * Real.pi * ((j : ℕ) : ℝ) / (ρF : ℝ) : ℝ) : ℂ) * Complex.I)
          * (toC p - toC cF) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (Complex.exp_ne_zero _)
      · exact sub_eq_zero.1 h
    subst hp
    have hfix : ∀ j : Fin ρF, rotAbout p (2 * Real.pi * ((j : ℕ) : ℝ) / (ρF : ℝ)) p = p :=
      fun j => toC_injective (by rw [toC_rotAbout]; ring)
    have hcount : 2 ≤ Multiset.count p ((Finset.univ : Finset (Fin ρF)).val.map
        (fun j : Fin ρF => rotAbout p (2 * Real.pi * ((j : ℕ) : ℝ) / (ρF : ℝ)) p)) := by
      simp only [hfix, Multiset.map_const', Multiset.count_replicate_self, Finset.card_val,
        Finset.card_univ, Fintype.card_fin]
      exact hρ2
    have hle := Multiset.le_sum_of_mem hQp
    rw [hsumF] at hle
    have h4 := Multiset.count_le_of_le p hle
    have h5 := Multiset.nodup_iff_count_le_one.1 hF p
    omega
  -- the formation map
  obtain ⟨tR, htR, htR0⟩ := rep_nonzero ht ht0
  have h0R : (0 : ℂ) ∉ rep T := by
    intro h; apply hT0; rw [(rotA_spec T).2]; exact Finset.mem_image.2 ⟨0, h, mul_zero _⟩
  have hstabR : ∀ h ∈ stabG (rep T), h ∈ H := fun h hh => by
    rw [mem_stabG] at hh ⊢; exact (stabl_rep T _).1 hh
  refine good_of G (rep T) (hF.map toC_injective) ?_ htR htR0 cc ?_ ?_ ?_
  · rw [card_rep, Multiset.card_map, hcard]; exact (card_ctr hz).symm
  · intro h hh g hg
    obtain ⟨j, hj⟩ := hpowH h (hstabR h hh)
    rw [hj, hζω, ← pow_mul]; exact hGpow _ g hg
  · intro h hh r hr hfix
    by_contra hne
    have h1 : ((h : ℂ) - 1) * r = 0 := by linear_combination hfix
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hne (Units.ext (by simpa using sub_eq_zero.1 h2))
    · exact h0R (h2 ▸ hr)
  · intro h hh g hg hfix
    by_contra hne
    have h1 : ((h : ℂ) - 1) * (g - cc) = 0 := by linear_combination hfix
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hne (Units.ext (by simpa using sub_eq_zero.1 h2))
    · apply hcFF
      obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 hg
      have : f = cF := toC_injective (sub_eq_zero.1 h2)
      rw [← this]; exact hf

/-! ## The run in global complex coordinates -/

theorem simC_one {n : ℕ} (G : Multiset ℂ) (hGc : Multiset.card G = n) (hn : n = 1)
    (z : Fin n → ℂ) : SimC (Finset.univ.image z) G := by
  subst hn
  obtain ⟨g, rfl⟩ := Multiset.card_eq_one.1 hGc
  refine ⟨1, z 0 - g, one_ne_zero, ?_⟩
  have : Finset.univ.image z = {z 0} := by
    ext w; simp [Fin.eq_zero]
  rw [this]; simp

theorem stays {n : ℕ} (G : Multiset ℂ) (z : ℕ → Fin n → ℂ) (v : ℕ → Fin n → ℂ)
    (hstep : ∀ t, Inv (z t) → z (t + 1) = stepC G (v t) (z t)) (T : ℕ) (hT : Inv (z T))
    (hs : SimC (Finset.univ.image (z T)) G) : ∀ t ≥ T, z t = z T := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [hstep t (ih ▸ hT), ih, stepC_formed G _ _ hs]

theorem run_forms {n : ℕ} (G : Multiset ℂ) (hG : G.Nodup) (hGc : Multiset.card G = n)
    (z : ℕ → Fin n → ℂ) (v : ℕ → Fin n → ℂ) (hv : ∀ t i, ‖v t i‖ = 1)
    (hstep : ∀ t, Inv (z t) → z (t + 1) = stepC G (v t) (z t)) (h0 : Inv (z 0))
    (hsym : Nontriv (Finset.univ.image (z 0)) → cen (Finset.univ.image (z 0)) ∉
      Finset.univ.image (z 0) → ∃ β, Good G (rep (ctr (Finset.univ.image (z 0)))) β) :
    ∃ T, Inv (z T) ∧ (∀ t ≥ T, z t = z T) ∧ SimC (Finset.univ.image (z T)) G := by
  have fin : ∀ T, Inv (z T) → SimC (Finset.univ.image (z T)) G →
      ∃ T, Inv (z T) ∧ (∀ t ≥ T, z t = z T) ∧ SimC (Finset.univ.image (z T)) G :=
    fun T hT hs => ⟨T, hT, stays G z v hstep T hT hs, hs⟩
  by_cases hF0 : SimC (Finset.univ.image (z 0)) G
  · exact fin 0 h0 hF0
  have hn : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with h | h
    · exfalso
      rcases Nat.lt_or_ge n 1 with h' | h'
      · have : n = 0 := by omega
        subst this
        apply hF0
        refine ⟨1, 0, one_ne_zero, ?_⟩
        rw [Multiset.card_eq_zero.1 hGc]; simp
      · exact hF0 (simC_one G hGc (by omega) _)
    · exact h
  by_cases hB0 : Nontriv (Finset.univ.image (z 0)) ∧
      cen (Finset.univ.image (z 0)) ∈ Finset.univ.image (z 0)
  · obtain ⟨hI1, hN1⟩ := stepC_break G (v 0) (z 0) (hv 0) h0 hn hF0 hB0
    rw [← hstep 0 h0] at hI1 hN1
    by_cases hF1 : SimC (Finset.univ.image (z 1)) G
    · exact fin 1 hI1 hF1
    obtain ⟨hI2, hF2⟩ := stepC_form G (v 1) (z 1) hI1 hF1 (fun h => hN1 h.1)
      (good_trivial G hG hGc hn hI1.1 hN1)
    rw [← hstep 1 hI1] at hI2 hF2
    exact fin 2 hI2 hF2
  · have hg : ∃ β, Good G (rep (ctr (Finset.univ.image (z 0)))) β := by
      by_cases hN : Nontriv (Finset.univ.image (z 0))
      · exact hsym hN (fun h => hB0 ⟨hN, h⟩)
      · exact good_trivial G hG hGc hn h0.1 hN
    obtain ⟨hI1, hF1⟩ := stepC_form G (v 0) (z 0) h0 hF0 hB0 hg
    rw [← hstep 0 h0] at hI1 hF1
    exact fin 1 hI1 hF1

/-! ## The bridge to the abstract rounds -/

open Classical in
/-- **The rule**: the complex rule read in the robot's own coordinates, breaking a symmetry along
its own local `x`-axis. -/
noncomputable def hahnRule (F : Multiset P) (own : P) (seen : Finset P) : P :=
  ofC (ruleC (F.map toC) 1 (toC own) (seen.image toC))

theorem seenSet_eq {n : ℕ} (F : Frame) (c : Config n) (i : Fin n)
    (h : ∀ j, dist (c i) (c j) ≤ 1) :
    seenSet F c i = Finset.univ.image (fun j => F.toLocal (c j)) := by
  unfold seenSet
  ext p
  rw [MobilityMatters.Common.Multiplicity.observe_none_mem, Finset.mem_image]
  simp only [visiblePositions, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨j, -, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · left; rw [hji]
    · right; exact ⟨j, ⟨hji, h j⟩, rfl⟩

theorem step_toC {n : ℕ} (F : Multiset P) (fr : Fin n → Frame) (hfr : ∀ i, UnitChiralFrame (fr i))
    (c : Config n) (hc : Inv (fun i => toC (c i))) (i : Fin n) :
    toC (fsyncStep hahnRule F fr c i)
      = stepC (F.map toC) (fun i => (frU (fr i))⁻¹) (fun i => toC (c i)) i := by
  obtain ⟨hdet, hs⟩ := hfr i
  have hu : ‖frU (fr i)‖ = 1 := norm_frU _ hdet
  have hd : ∀ j, dist (c i) (c j) ≤ 1 := by intro j; rw [dist_eq_toC]; exact hc.2 i j
  unfold fsyncStep hahnRule
  rw [toC_toGlobal _ hdet hs, toC_ofC, seenSet_eq _ _ _ hd, Finset.image_image,
    toC_toLocal _ hdet hs]
  have e : (Finset.univ.image (toC ∘ fun j => (fr i).toLocal (c j)))
      = (Finset.univ.image (fun j => toC (c j))).image (fun w => frU (fr i) * (w - toC (fr i).origin)) := by
    rw [Finset.image_image]
    apply Finset.image_congr; intro j _
    simp only [Function.comp]; rw [toC_toLocal _ hdet hs]
  rw [e, ruleC_equiv _ hu _ _ (Finset.mem_image_of_mem (fun j => toC (c j)) (Finset.mem_univ i)),
    mul_one]
  have hc' : (starRingEnd ℂ) (frU (fr i)) * frU (fr i) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  unfold stepC
  rw [← mul_assoc, hc']; ring

theorem similarTo_of_simC {n : ℕ} (F : Multiset P) (c : Config n)
    (hc : Function.Injective (fun i => toC (c i)))
    (h : SimC (Finset.univ.image (fun i => toC (c i))) (F.map toC)) : Specs.SimilarTo c F := by
  obtain ⟨a, b, ha, hS⟩ := h
  refine ⟨fun x => ofC (a * toC x + b), ⟨‖a‖, norm_pos_iff.2 ha, ?_⟩, ?_⟩
  · intro x y
    rw [dist_eq_toC, dist_eq_toC, toC_ofC, toC_ofC, ← norm_mul]; congr 1; ring
  · rw [univ_image_val hc, Multiset.map_map] at hS
    have := congrArg (Multiset.map ofC) hS
    rw [Multiset.map_map, Multiset.map_map] at this
    unfold strongSnapshot
    convert this using 1
    · apply Multiset.map_congr rfl; intro i _; simp [Function.comp, ofC_toC]
    · rfl

/-- **[Hahn2024Large] Thm 1.1, sufficiency**: one rule forms every connected pattern from every
near-gathering `I` with `ρ(I) ∣ ρ(P)`. -/
theorem hahn_forms : ∃ rule : Multiset P → P → Finset P → P, Forms rule := by
  refine ⟨hahnRule, ?_⟩
  intro n F pos fr hcl hfr hstep
  obtain ⟨hcard, hnodup, hinj, hdiam, hsymdiv, hconn⟩ := hcl
  have hF0 : F ≠ 0 := by
    intro h
    obtain ⟨⟨p, hp⟩⟩ := hconn.nonempty
    rw [h] at hp; simp at hp
  set G := F.map toC
  have hG : G.Nodup := hnodup.map toC_injective
  have hGc : Multiset.card G = n := by rw [Multiset.card_map, hcard]
  set z : ℕ → Fin n → ℂ := fun t i => toC (pos t i)
  have h0 : Inv (z 0) := ⟨fun i j h => hinj (toC_injective h), fun i j => by
    simp only [z]; rw [← dist_eq_toC]; exact hdiam i j⟩
  have hz : ∀ t, Inv (z t) → z (t + 1) = stepC G (fun i => (frU (fr t i))⁻¹) (z t) := by
    intro t ht
    funext i
    simp only [z]
    rw [hstep t]
    exact step_toC F (fr t) (hfr t) (pos t) ht i
  obtain ⟨T, hIT, hT, hsim⟩ := run_forms G hG hGc z (fun t i => (frU (fr t i))⁻¹)
    (fun t i => by rw [norm_inv, norm_frU _ (hfr t i).1, inv_one]) hz h0
    (fun hnt hcen => sym_good F hnodup hcard hF0 (pos 0) hinj hsymdiv hnt hcen)
  refine ⟨T, fun i t ht => toC_injective (congrFun (hT t ht) i), ?_⟩
  exact similarTo_of_simC F (pos T) hIT.1 hsim

end MobilityMatters.Survey.PatternFormation.LimitedHahn
