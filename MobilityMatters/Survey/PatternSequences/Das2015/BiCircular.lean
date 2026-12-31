module

public import MobilityMatters.Plane.GoToCentre
public import MobilityMatters.Survey.PatternSequences.GoalBridge
public import MobilityMatters.Survey.PatternSequences.Shared.DirectsimTrans

@[expose] public section

/-!
# The bi-circular configuration: Lemma 6 of [Das2015Sequences], with the repair of G1

Hub task 6847, step S4 of the plan G in the Step-1 contract of #6841.  Pure plane geometry and an
abstract semi-synchronous run: neither the model nor the engine is imported, and no survey row is
proved here.

Source: [Das2015Sequences] (Das, Flocchini, Santoro, Yamashita), Definition 3 and the paragraphs
after it (p. 136), the case `q = 1` of Lemma 4 (p. 136), Lemma 6 (p. 137) and its proof (p. 138).

| source | Lean name | status |
|---|---|---|
| Def. 3, p. 136: bi-circular configuration (BCC), pivot, base point | `IsBCC`, `BCC` | DEFINED |
| p. 136: stretch, frontier point FP | `stretch`, `frontier` | DEFINED |
| Def. 3: "a unique location" (automatic for `n ≥ 3`); BP is occupied | `IsBCC.pivot_unique`, `IsBCC.unique`, `bcc_iff`, `IsBCC.data` | PROVED |
| p. 136: one robot moves to the pivot position and forms a BCC (Fig. 2; Lemma 4, `q = 1`), any stretch above 3, abstract leader | `isBCC_insert`, `bcc_of_leader`, `exists_base` | PROVED (the election of the leader is step S3) |
| Lemma 6 (i), pp. 137-138: the robots agree on a coordinate system | `lemma6_i`, `IsBCC.image`, `place_dirSim`, `bcc_dirSim` | PROVED |
| Gap G1 in the proof of Lemma 6 (ii), p. 138 | `printed_choice_gap` | PROVED (an instance with `n = 4`) |
| Repair of G1: a point `x`, not the base point, with `SEC(P ∖ x) = SEC(P)`, for `n ≥ 4` | `exists_support`, `exists_spare`, `exists_target` | PROVED |
| p. 138: at most three points on the circle, `r_n` gets an interior point | `isSED_erase_interior` | PROVED |
| Lemma 6 (ii), pp. 137-138: from a BCC of `n ≥ 4` robots any pattern of size `n` can be formed | `lemma6_ii` (rule `bccRule`, frame-free by `bccRule_dirSim`) | PROVED for the abstract semi-synchronous run below; the bridge to the engine is step S1 |

## The gap G1 and its repair

With more than three points of the pattern on its bounding circle the paper reserves the
second-largest one for the pivot robot `r_n`, and says that the configuration stays bi-circular
"since there are at least three robots on the C2" (p. 138).  Three points on a circle need not have it
as their smallest enclosing circle.  `printed_choice_gap` gives four points on the unit circle that
have a smaller enclosing circle without the second-largest one, and then no pivot on the axis makes
them bi-circular over the base point.  This is a gap in the written proof, not an error in the lemma.
Repair: for every base point `b` on the circle there is a support set of at most three points that
contains `b` (`exists_support`); for `n ≥ 4` a point outside it is given to `r_n` (`exists_spare`).

## Where the rule differs from the printed one

* `r_n` gets the point `x` of the repair, in all cases.
* The paper moves `r_2, …, r_{n-2}` "in such a way as to maintain the relative order" and does not say
  how when only some of them are active.  Here one robot moves at a time (`move`): a middle robot that
  is not on a place of the pattern goes to a free place.  So no two robots meet, under any activation.
* Where the paper takes the lexicographically largest or smallest robot, `pick` takes an agreed one: the
  choice is made in the common coordinates, so it is the same for all robots.
* The base point of the pattern is any point on its bounding circle in `exists_target`; the
  lexicographically smallest one is an instance.

## The run

`lemma6_ii` speaks about a sequence of configurations `c` and active sets `A`, each robot active
infinitely often: an active robot at `q` goes to `bccRule Γ x y V q`, where `V` is the set of the
occupied points, and the others stay (rigid moves, atomic rounds).  The hypothesis is needed only
while the configuration is bi-circular with the first pivot, base point and stretch, so a program may
do something else at any other stretch.  At time `T` the pattern may itself be bi-circular; to
tell the two apart by the stretch is step S6.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Das2015.BiCircular

open MobilityMatters.Plane
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open MobilityMatters.Survey.NearGathering.Contracting (center_mem_contact_hull)
open Classical

noncomputable section

/-! ## Coordinates and distances -/

/-- Two points with the same coordinates are equal. -/
theorem pext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- `dist x y ≤ r` in coordinates. -/
theorem dist_le_iff {x y : P} {r : ℝ} (hr : 0 ≤ r) :
    dist x y ≤ r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ r ^ 2 := by
  rw [← dist_sq_coord]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).symm

/-- `dist x y = r` in coordinates. -/
theorem dist_eq_iff {x y : P} {r : ℝ} (hr : 0 ≤ r) :
    dist x y = r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2 := by
  rw [← dist_sq_coord]
  exact (pow_left_inj₀ dist_nonneg hr two_ne_zero).symm

/-! ## Direct similarities -/

/-- A direct similarity multiplies every distance by its ratio. -/
theorem dist_dirSim {r : ℝ} (hr : 0 < r) (θ : ℝ) (a x y : P) :
    dist (dirSim r θ a x) (dirSim r θ a y) = r * dist x y := by
  rw [dist_eq_iff (by positivity), mul_pow, dist_sq_coord]
  simp only [dirSim, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * Real.sin_sq_add_cos_sq θ

/-- A direct similarity is injective. -/
theorem dirSim_injective {r : ℝ} (hr : 0 < r) (θ : ℝ) (a : P) :
    Function.Injective (dirSim r θ a) := fun x y h => by
  have := dist_dirSim hr θ a x y
  rw [h, dist_self] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact absurd h hr.ne'
  · exact dist_eq_zero.1 h

/-- The inverse of a direct similarity is a direct similarity. -/
theorem dirSim_inv {r : ℝ} (hr : 0 < r) (θ : ℝ) (a : P) :
    ∃ r' > 0, ∃ (θ' : ℝ) (a' : P), (∀ x, dirSim r' θ' a' (dirSim r θ a x) = x) ∧
      ∀ x, dirSim r θ a (dirSim r' θ' a' x) = x := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have key : ∀ x, dirSim r⁻¹ (-θ) (!₂[-(Real.cos θ * a 0 + Real.sin θ * a 1) * r⁻¹,
      -(-Real.sin θ * a 0 + Real.cos θ * a 1) * r⁻¹]) (dirSim r θ a x) = x := by
    intro x
    have hi : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
    apply pext <;>
      simp only [dirSim, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg,
        Real.sin_neg]
    · linear_combination (r⁻¹ * r * x 0) * h1 + x 0 * hi
    · linear_combination (r⁻¹ * r * x 1) * h1 + x 1 * hi
  refine ⟨r⁻¹, inv_pos.2 hr, -θ, _, key, fun x => ?_⟩
  exact dirSim_injective (inv_pos.2 hr) _ _ (key _)

/-- `DirectSim` is transitive (shared lemma `Shared.directSim_trans`, hub task #7049). -/
theorem directSim_trans {U V W : Finset P} (h : DirectSim U V) (h' : DirectSim V W) :
    DirectSim U W :=
  MobilityMatters.Survey.PatternSequences.Shared.directSim_trans h h'

/-- A direct similarity maps the smallest enclosing circle to the smallest enclosing circle. -/
theorem isSED_dirSim {r : ℝ} (hr : 0 < r) (θ : ℝ) (a : P) {S : Finset P} {c : P} {ρ : ℝ}
    (h : IsSED S c ρ) : IsSED (S.image (dirSim r θ a)) (dirSim r θ a c) (r * ρ) := by
  obtain ⟨r', _, θ', a', -, hi⟩ := dirSim_inv hr θ a
  refine ⟨fun y hy => ?_, fun c' ρ' h' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [dist_dirSim hr]
    exact mul_le_mul_of_nonneg_left (h.1 x hx) hr.le
  · have := h.2 (dirSim r' θ' a' c') (ρ' / r) fun x hx => by
      have := h' _ (Finset.mem_image_of_mem _ hx)
      rw [← hi c', dist_dirSim hr] at this
      rwa [le_div_iff₀ hr, mul_comm]
    rwa [le_div_iff₀ hr, mul_comm] at this

/-- Centre and radius from `IsSED`. -/
theorem center_eq {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) : center S = c ∧ radius S = ρ :=
  isSED_unique (isSED_center (isSED_nonempty h)) h

/-- Centre and radius commute with a direct similarity. -/
theorem center_dirSim {r : ℝ} (hr : 0 < r) (θ : ℝ) (a : P) {S : Finset P} (hS : S.Nonempty) :
    center (S.image (dirSim r θ a)) = dirSim r θ a (center S) ∧
      radius (S.image (dirSim r θ a)) = r * radius S :=
  center_eq (isSED_dirSim hr θ a (isSED_center hS))

/-! ## Support sets, and the repair of G1 -/

/-- A disk whose centre is in the hull of the points of `S` on its circle is `SED(S)`. -/
theorem isSED_of_hull {S T : Finset P} {c : P} {ρ : ℝ} (hS : ∀ x ∈ S, dist x c ≤ ρ) (hT : T ⊆ S)
    (hd : ∀ x ∈ T, dist x c = ρ) (hc : c ∈ convexHull ℝ (T : Set P)) : IsSED S c ρ := by
  refine ⟨hS, fun c' ρ' h' => ?_⟩
  obtain ⟨x, hx, h0⟩ : ∃ x ∈ T, 0 ≤ (c 0 - c' 0) * (x 0 - c 0) + (c 1 - c' 1) * (x 1 - c 1) := by
    by_contra hn
    push Not at hn
    have hconv : Convex ℝ {x : P | (c 0 - c' 0) * x 0 + (c 1 - c' 1) * x 1 <
        (c 0 - c' 0) * c 0 + (c 1 - c' 1) * c 1} :=
      convex_halfSpace_lt (f := fun x : P => (c 0 - c' 0) * x 0 + (c 1 - c' 1) * x 1)
        ⟨fun x y => by simp only [PiLp.add_apply]; ring,
          fun s x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩ _
    have := convexHull_min (fun x hx => by
      have := hn x hx
      rw [Set.mem_ofPred_eq]; linarith) hconv hc
    rw [Set.mem_ofPred_eq] at this
    exact lt_irrefl _ this
  have hρ : 0 ≤ ρ := (hd x hx) ▸ dist_nonneg
  have h1 := (dist_eq_iff hρ).1 (hd x hx)
  have h2 := h' x (hT hx)
  have hρ' : 0 ≤ ρ' := dist_nonneg.trans h2
  have h3 := (dist_le_iff hρ').1 h2
  refine (pow_le_pow_iff_left₀ hρ hρ' two_ne_zero).1 ?_
  nlinarith [sq_nonneg (c 0 - c' 0), sq_nonneg (c 1 - c' 1)]

/-- Every closed half-plane bounded by a line through the centre has a point of `S` that is on the
circle. -/
theorem contact_dir {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) (a0 a1 : ℝ) :
    ∃ x ∈ S, dist x c = ρ ∧ 0 ≤ a0 * (x 0 - c 0) + a1 * (x 1 - c 1) := by
  by_contra hn
  push Not at hn
  have hconv : Convex ℝ {x : P | a0 * x 0 + a1 * x 1 < a0 * c 0 + a1 * c 1} :=
    convex_halfSpace_lt (f := fun x : P => a0 * x 0 + a1 * x 1)
      ⟨fun x y => by simp only [PiLp.add_apply]; ring,
        fun s x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩ _
  have := convexHull_min (fun x hx => by
    have := hn x hx.1 hx.2
    rw [Set.mem_ofPred_eq]; linarith) hconv (center_mem_contact_hull h)
  rw [Set.mem_ofPred_eq] at this
  exact lt_irrefl _ this

/-- **A support set through a given point.**  For every point `b` of `S` on the smallest enclosing
circle there are at most three points of `S` on the circle, `b` among them, whose hull contains the
centre. -/
theorem exists_support {S : Finset P} {c b : P} {ρ : ℝ} (h : IsSED S c ρ) (hb : b ∈ S)
    (hbd : dist b c = ρ) :
    ∃ T ⊆ S, b ∈ T ∧ T.card ≤ 3 ∧ (∀ x ∈ T, dist x c = ρ) ∧ c ∈ convexHull ℝ (T : Set P) := by
  obtain ⟨ι, _, z, w, hz, hai, hw0, hw1, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (center_mem_contact_hull h)
  have hz' : ∀ i, z i ∈ S ∧ dist (z i) c = ρ := fun i => hz ⟨i, rfl⟩
  have h3 : Module.finrank ℝ P = 2 := by simp
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    omega
  rcases hcard.lt_or_eq with hlt | heq
  · refine ⟨insert b (Finset.univ.image z), ?_, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hz' i).1
    · have h1 := Finset.card_insert_le b (Finset.univ.image z)
      have h2 : (Finset.univ.image z).card ≤ Fintype.card ι := Finset.card_image_le
      omega
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hbd
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hz' i).2
    · rw [← hwz]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hw0 i).le) hw1
        fun i _ => subset_convexHull ℝ _ (by simp)
  · have htop : affineSpan ℝ (Set.range z) = ⊤ :=
      hai.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by rw [heq, h3])
    obtain ⟨β, hβ1, hβ⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (show b ∈ affineSpan ℝ (Set.range z) by rw [htop]; exact AffineSubspace.mem_top _ _ _)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hβ1] at hβ
    obtain ⟨i1, hi1⟩ : ∃ i, 0 < β i := by
      by_contra hn
      push Not at hn
      have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hn i
      linarith
    obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun i => 0 < β i).exists_min_image
      (fun i => w i / β i) ⟨i1, by simpa using hi1⟩
    have hk0 : 0 < β k := by simpa using hk
    have hs : 0 < w k / β k := div_pos (hw0 k) hk0
    have hco : ∀ i, 0 ≤ w i - w k / β k * β i := by
      intro i
      rcases lt_or_ge 0 (β i) with hi | hi
      · have := hmin i (by simpa using hi)
        rw [le_div_iff₀ hi] at this
        linarith
      · have := mul_nonneg hs.le (neg_nonneg.2 hi)
        have := hw0 i
        linarith
    have hkk : w k - w k / β k * β k = 0 := by field_simp; ring
    refine ⟨insert b ((Finset.univ.erase k).image z), ?_, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hz' i).1
    · have h1 := Finset.card_insert_le b ((Finset.univ.erase k).image z)
      have h2 : ((Finset.univ.erase k).image z).card ≤ (Finset.univ.erase k).card :=
        Finset.card_image_le
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ] at h2
      omega
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hbd
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hz' i).2
    · have hsum : ∑ i, (w i - w k / β k * β i) = 1 - w k / β k := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hβ1, mul_one]
      have hc : c = (w k / β k) • b + ∑ i ∈ Finset.univ.erase k, (w i - w k / β k * β i) • z i := by
        have e : ∑ i ∈ Finset.univ.erase k, (w i - w k / β k * β i) • z i =
            ∑ i, (w i - w k / β k * β i) • z i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hkk, zero_smul, zero_add]
        rw [e]
        simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
        rw [hwz, ← hβ]
        abel
      have hsum' : ∑ i ∈ Finset.univ.erase k, (w i - w k / β k * β i) = 1 - w k / β k := by
        rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hkk, zero_add]
      set T : Finset P := insert b ((Finset.univ.erase k).image z) with hT
      have hbT : b ∈ convexHull ℝ (T : Set P) := subset_convexHull ℝ _ (by simp [hT])
      have hzT : ∀ i ∈ Finset.univ.erase k, z i ∈ convexHull ℝ (T : Set P) := fun i hi =>
        subset_convexHull ℝ _ (Finset.mem_coe.2
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem z hi)))
      have hco' : 0 ≤ 1 - w k / β k := hsum' ▸ Finset.sum_nonneg fun i _ => hco i
      rcases hco'.eq_or_lt with h0 | hpos
      · have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hco i).1 (hsum'.trans h0.symm)
        rw [Finset.sum_eq_zero fun i hi => by rw [hz0 i hi, zero_smul], add_zero,
          show w k / β k = 1 by linarith, one_smul] at hc
        rw [hc]; exact hbT
      · have hq := (convex_convexHull ℝ (T : Set P)).centerMass_mem (fun i _ => hco i)
          (by rw [hsum']; exact hpos) hzT
        have := convex_convexHull ℝ (T : Set P) hbT hq hs.le hco' (by ring)
        rw [Finset.centerMass, hsum', smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, ← hc] at this
        exact this

/-- **The repair of G1.**  For `n ≥ 4` and any point `b` of the pattern on its bounding circle, some
other point `x` of the pattern can be left out without changing the smallest enclosing circle. -/
theorem exists_spare {S : Finset P} (h4 : 4 ≤ S.card) {c b : P} {ρ : ℝ} (h : IsSED S c ρ)
    (hb : b ∈ S) (hbd : dist b c = ρ) : ∃ x ∈ S, x ≠ b ∧ IsSED (S.erase x) c ρ := by
  obtain ⟨T, hTS, hbT, hT3, hTd, hTc⟩ := exists_support h hb hbd
  obtain ⟨x, hx, hxT⟩ := Finset.exists_mem_notMem_of_card_lt_card (show T.card < S.card by omega)
  refine ⟨x, hx, fun e => hxT (e ▸ hbT), isSED_of_hull
    (fun y hy => h.1 y (Finset.mem_of_mem_erase hy))
    (fun y hy => Finset.mem_erase.2 ⟨fun e => hxT (e ▸ hy), hTS hy⟩) hTd hTc⟩

/-- A point inside the bounding circle can always be left out (the printed choice for `r_n` when at
most three points of the pattern are on the circle). -/
theorem isSED_erase_interior {S : Finset P} {c x : P} {ρ : ℝ} (h : IsSED S c ρ)
    (hx : dist x c < ρ) : IsSED (S.erase x) c ρ := by
  refine isSED_of_hull (T := S.filter fun y => dist y c = ρ)
    (fun y hy => h.1 y (Finset.mem_of_mem_erase hy)) (fun y hy => ?_)
    (fun y hy => (Finset.mem_filter.1 hy).2) ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_erase.2 ⟨fun e => by rw [e] at h2; exact hx.ne h2, h1⟩
  · have := center_mem_contact_hull h
    rwa [show {y : P | y ∈ S ∧ dist y c = ρ} = ((S.filter fun y => dist y c = ρ : Finset P) :
      Set P) by ext y; simp] at this

/-- A disk with two points of `S` at the ends of a diameter is `SED(S)`. -/
theorem isSED_of_diameter {S : Finset P} {c a b : P} {ρ : ℝ} (hS : ∀ x ∈ S, dist x c ≤ ρ)
    (ha : a ∈ S) (hb : b ∈ S) (hab : dist a b = 2 * ρ) : IsSED S c ρ := by
  refine ⟨hS, fun c' ρ' h' => ?_⟩
  have := dist_triangle_right a b c'
  have := h' a ha
  have := h' b hb
  linarith

/-! ## Definition 3: the bi-circular configuration -/

/-- `V` is bi-circular with pivot `p` and base point `b` (Def. 3, p. 136): the smallest enclosing
circle `C1` of `V` has more than three times the diameter of the circle `C2` that encloses the
points other than `p`; `C1` and `C2` meet in exactly one point `b`; and `b` is opposite `p` on
`C1`. -/
structure IsBCC (V : Finset P) (p b : P) : Prop where
  mem : p ∈ V
  big : 3 * radius (V.erase p) < radius V
  tangent : {z : P | dist z (center V) = radius V ∧
    dist z (center (V.erase p)) = radius (V.erase p)} = {b}
  opposite : midpoint ℝ p b = center V

/-- **Definition 3** (p. 136), with the word "unique": no other point of `V` can be the pivot. -/
def BCC (V : Finset P) : Prop :=
  ∃ p b, IsBCC V p b ∧ ∀ q ∈ V, 3 * radius (V.erase q) < radius V → q = p

/-- The **stretch** (p. 136): the diameter of `C1` over the diameter of `C2`. -/
def stretch (V : Finset P) (p : P) : ℝ := radius V / radius (V.erase p)

/-- The **frontier point** `FP` (p. 136): the point of `C2` opposite the base point. -/
def frontier (V : Finset P) (p b : P) : P := (2 : ℝ) • center (V.erase p) - b

/-- A point whose squared distance to `b` is not positive is `b`. -/
theorem eq_of_sq_nonpos {x b : P} (h : (x 0 - b 0) ^ 2 + (x 1 - b 1) ^ 2 ≤ 0) : x = b := by
  have h0 := sq_nonneg (x 0 - b 0)
  have h1 := sq_nonneg (x 1 - b 1)
  exact pext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
    (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))

/-- Two circles that meet only in `b` have their centres on one line with `b`. -/
theorem tangent_cross {b c1 c2 : P} {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 ≤ r2)
    (hlt : r2 ^ 2 * 9 < r1 ^ 2) (e1 : (b 0 - c1 0) ^ 2 + (b 1 - c1 1) ^ 2 = r1 ^ 2)
    (e2 : (b 0 - c2 0) ^ 2 + (b 1 - c2 1) ^ 2 = r2 ^ 2)
    (huniq : ∀ z : P, dist z c1 = r1 → dist z c2 = r2 → z = b) :
    (c1 0 - b 0) * (c2 1 - b 1) - (c1 1 - b 1) * (c2 0 - b 0) = 0 := by
  set d0 := c1 0 - c2 0 with hd0
  set d1 := c1 1 - c2 1 with hd1
  have hD : 0 < d0 ^ 2 + d1 ^ 2 := by
    by_contra hn
    have z0 : d0 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
    have z1 : d1 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
    have : c1 0 = c2 0 := by linarith
    have h' : c1 1 = c2 1 := by linarith
    rw [this, h'] at e1
    nlinarith
  set k := 2 * (-d1 * (c2 0 - b 0) + d0 * (c2 1 - b 1)) / (d0 ^ 2 + d1 ^ 2) with hk
  have hkD : k * (d0 ^ 2 + d1 ^ 2) = 2 * (-d1 * (c2 0 - b 0) + d0 * (c2 1 - b 1)) :=
    div_mul_cancel₀ _ hD.ne'
  have hz := huniq !₂[b 0 - k * d1, b 1 + k * d0]
    ((dist_eq_iff hr1.le).2 (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← e1]
      have t0 : c1 0 = c2 0 + d0 := by ring
      have t1 : c1 1 = c2 1 + d1 := by ring
      rw [t0, t1]
      linear_combination k * hkD))
    ((dist_eq_iff hr2).2 (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← e2]
      linear_combination k * hkD))
  have q0 := congrArg (fun z : P => z 0) hz
  have q1 := congrArg (fun z : P => z 1) hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at q0 q1
  have hk0 : k * (d0 ^ 2 + d1 ^ 2) = 0 := by linear_combination d0 * q1 - d1 * q0
  rw [hkD] at hk0
  have t0 : c1 0 = c2 0 + d0 := by ring
  have t1 : c1 1 = c2 1 + d1 := by ring
  rw [t0, t1]
  linarith

/-- What Def. 3 gives for at least three points: the base point is occupied, `C2` is a proper
circle, and the centres lie on the axis from the base point to the pivot. -/
theorem IsBCC.data {V : Finset P} {p b : P} (h3 : 3 ≤ V.card) (h : IsBCC V p b) :
    b ∈ V.erase p ∧ 0 < radius (V.erase p) ∧
      dist b (center (V.erase p)) = radius (V.erase p) ∧ 3 < stretch V p ∧
      radius V = stretch V p * radius (V.erase p) ∧
      p = b + (2 * stretch V p) • (center (V.erase p) - b) := by
  have hWc : (V.erase p).card = V.card - 1 := Finset.card_erase_of_mem h.mem
  have hWn : (V.erase p).Nonempty := Finset.card_pos.1 (by omega)
  have hS2 := isSED_center hWn
  have hS1 := isSED_center ⟨p, h.mem⟩
  have hbt : b ∈ ({b} : Set P) := rfl
  rw [← h.tangent] at hbt
  obtain ⟨hb1, hb2⟩ := hbt
  have huniq : ∀ z : P, dist z (center V) = radius V →
      dist z (center (V.erase p)) = radius (V.erase p) → z = b := by
    intro z hz1 hz2
    have : z ∈ ({b} : Set P) := by rw [← h.tangent]; exact ⟨hz1, hz2⟩
    exact this
  have hbig := h.big
  have hmid := h.opposite
  unfold stretch
  set W := V.erase p with hW
  set c1 := center V
  set c2 := center W
  set r1 := radius V
  set r2 := radius W
  have hr2 : 0 ≤ r2 := hb2 ▸ dist_nonneg
  have hr1 : 0 < r1 := by linarith
  have hp0 : p 0 = 2 * c1 0 - b 0 := by
    rw [← hmid, midpoint_eq_smul_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have hp1 : p 1 = 2 * c1 1 - b 1 := by
    rw [← hmid, midpoint_eq_smul_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have e1 := (dist_eq_iff hr1.le).1 hb1
  have e2 := (dist_eq_iff hr2).1 hb2
  have hlt : r2 ^ 2 * 9 < r1 ^ 2 := by nlinarith
  -- the centres and the base point are on one line
  have hcross : (c1 0 - b 0) * (c2 1 - b 1) - (c1 1 - b 1) * (c2 0 - b 0) = 0 :=
    tangent_cross hr1 hr2 hlt e1 e2 huniq
  -- `c2 - b = s (c1 - b)`
  obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, c2 0 - b 0 = s * (c1 0 - b 0) ∧ c2 1 - b 1 = s * (c1 1 - b 1) := by
    refine ⟨((c2 0 - b 0) * (c1 0 - b 0) + (c2 1 - b 1) * (c1 1 - b 1)) / r1 ^ 2, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← e1]
      linear_combination -(c1 1 - b 1) * hcross
    · rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← e1]
      linear_combination (c1 0 - b 0) * hcross
  have hsr : s ^ 2 * r1 ^ 2 = r2 ^ 2 := by
    rw [← e1, ← e2]
    linear_combination -(c2 0 - b 0 + s * (c1 0 - b 0)) * hs0 -
      (c2 1 - b 1 + s * (c1 1 - b 1)) * hs1
  have hs9 : s < 1 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul hn hn zero_le_one (zero_le_one.trans hn), sq_nonneg r1]
  -- the base point is occupied
  have hbW : b ∈ W := by
    obtain ⟨x, hx, hxd, hx0⟩ := contact_dir hS1 (b 0 - c1 0) (b 1 - c1 1)
    have hxp : x ≠ p := by
      rintro rfl
      rw [hp0, hp1] at hx0
      nlinarith
    have hxW : x ∈ W := Finset.mem_erase.2 ⟨hxp, hx⟩
    have f1 := (dist_eq_iff hr1.le).1 hxd
    have f2 := (dist_le_iff hr2).1 (hS2.1 x hxW)
    have g : ((x 0 - b 0) ^ 2 + (x 1 - b 1) ^ 2) * (1 - s) ≤ 0 := by
      have g1 : (x 0 - b 0) ^ 2 + (x 1 - b 1) ^ 2 =
          2 * ((x 0 - b 0) * (c1 0 - b 0) + (x 1 - b 1) * (c1 1 - b 1)) := by
        linear_combination f1 - e1
      have g2 : (x 0 - b 0) ^ 2 + (x 1 - b 1) ^ 2 ≤
          2 * ((x 0 - b 0) * (c2 0 - b 0) + (x 1 - b 1) * (c2 1 - b 1)) := by
        linarith [f2, e2]
      rw [hs0, hs1] at g2
      have g3 := congrArg (fun t => s * t) g1
      simp only at g3
      linarith
    have g' : (x 0 - b 0) ^ 2 + (x 1 - b 1) ^ 2 ≤ 0 := by
      by_contra hn
      push Not at hn
      nlinarith [mul_pos hn (sub_pos.2 hs9)]
    exact eq_of_sq_nonpos g' ▸ hxW
  -- the circles touch from inside
  obtain ⟨z, hz, hzb⟩ := Finset.exists_mem_ne (show 1 < W.card by omega) b
  have hs : 0 < s := by
    by_contra hn
    push Not at hn
    have f1 := (dist_le_iff hr1.le).1 (hS1.1 z (Finset.mem_of_mem_erase hz))
    have f2 := (dist_le_iff hr2).1 (hS2.1 z hz)
    set m := (z 0 - b 0) * (c1 0 - b 0) + (z 1 - b 1) * (c1 1 - b 1) with hm
    have g1 : (z 0 - b 0) ^ 2 + (z 1 - b 1) ^ 2 ≤ 2 * m := by rw [hm]; linarith
    have g2 : (z 0 - b 0) ^ 2 + (z 1 - b 1) ^ 2 ≤
        2 * ((z 0 - b 0) * (c2 0 - b 0) + (z 1 - b 1) * (c2 1 - b 1)) := by linarith
    rw [hs0, hs1] at g2
    have g3 : (z 0 - b 0) ^ 2 + (z 1 - b 1) ^ 2 ≤ 2 * (s * m) := by rw [hm]; linarith
    have hm0 : 0 ≤ m := by linarith [sq_nonneg (z 0 - b 0), sq_nonneg (z 1 - b 1)]
    have := mul_nonpos_of_nonpos_of_nonneg hn hm0
    exact hzb (eq_of_sq_nonpos (by linarith))
  have hsr' : s * r1 = r2 :=
    (pow_left_inj₀ (by positivity) hr2 two_ne_zero).1 (by rw [mul_pow]; exact hsr)
  have hr2' : 0 < r2 := hsr' ▸ mul_pos hs hr1
  have hq : r1 / r2 * s = 1 := by rw [div_mul_eq_mul_div, mul_comm, hsr', div_self hr2'.ne']
  refine ⟨hbW, hr2', hb2, (lt_div_iff₀ hr2').2 hbig, (div_mul_cancel₀ _ hr2'.ne').symm, ?_⟩
  apply pext <;> simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  · rw [hp0, hs0]; linear_combination -2 * (c1 0 - b 0) * hq
  · rw [hp1, hs1]; linear_combination -2 * (c1 1 - b 1) * hq

/-- **Building a bi-circular configuration.**  Take any set `W` whose smallest enclosing circle has
centre `c` and radius `r > 0`, a point `b` of `W` on it, and any `κ > 3`.  One more point `p` on the
ray from `b` through `c`, at distance `2κr` from `b`, makes it bi-circular with stretch `κ`. -/
theorem isBCC_insert {W : Finset P} {c b p : P} {r κ : ℝ} (hW : IsSED W c r) (hr : 0 < r)
    (hb : b ∈ W) (hbd : dist b c = r) (hκ : 3 < κ) (hp : p = b + (2 * κ) • (c - b)) :
    p ∉ W ∧ IsBCC (insert p W) p b ∧ (insert p W).erase p = W ∧ stretch (insert p W) p = κ := by
  have hp0 : p 0 = b 0 + 2 * κ * (c 0 - b 0) := by rw [hp]; simp
  have hp1 : p 1 = b 1 + 2 * κ * (c 1 - b 1) := by rw [hp]; simp
  have e := (dist_eq_iff hr.le).1 hbd
  have hκr : 0 < κ * r := by positivity
  have hpW : p ∉ W := fun h => by
    have := (dist_le_iff hr.le).1 (hW.1 p h)
    rw [hp0, hp1] at this
    have h' : (2 * κ - 1) ^ 2 * r ^ 2 ≤ 1 * r ^ 2 := by
      calc _ = _ := by rw [← e]; ring
        _ ≤ _ := this
        _ = _ := by ring
    have := le_of_mul_le_mul_right h' (by positivity)
    nlinarith
  have her : (insert p W).erase p = W := Finset.erase_insert hpW
  set c1 : P := b + κ • (c - b) with hc1
  have c10 : c1 0 = b 0 + κ * (c 0 - b 0) := by rw [hc1]; simp
  have c11 : c1 1 = b 1 + κ * (c 1 - b 1) := by rw [hc1]; simp
  have hpd : dist p c1 = κ * r := (dist_eq_iff hκr.le).2 (by
    rw [hp0, hp1, c10, c11, mul_pow, ← e]; ring)
  have hcc : dist c c1 = (κ - 1) * r := (dist_eq_iff (by nlinarith)).2 (by
    rw [c10, c11, mul_pow, ← e]; ring)
  have hpb : dist p b = 2 * (κ * r) := (dist_eq_iff (by positivity)).2 (by
    rw [hp0, hp1, mul_pow, mul_pow, ← e]; ring)
  have hV : IsSED (insert p W) c1 (κ * r) := by
    refine isSED_of_diameter (fun x hx => ?_) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem hb) hpb
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hpd.le
    · have := dist_triangle x c c1
      have := hW.1 x hx
      linarith
  obtain ⟨hC, hR⟩ := center_eq hV
  obtain ⟨hC2, hR2⟩ := center_eq hW
  refine ⟨hpW, ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_⟩, her, ?_⟩
  · rw [her, hR, hR2]; nlinarith
  · rw [her, hC, hR, hC2, hR2]
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have f1 := (dist_eq_iff hκr.le).1 h1
      have f2 := (dist_eq_iff hr.le).1 h2
      rw [c10, c11, mul_pow, ← e] at f1
      rw [← e] at f2
      have g : (κ - 1) * ((z 0 - b 0) ^ 2 + (z 1 - b 1) ^ 2) = 0 := by
        linear_combination κ * f2 - f1
      have g' := (mul_eq_zero.1 g).resolve_left (by linarith)
      exact eq_of_sq_nonpos g'.le
    · rintro rfl
      exact ⟨(dist_eq_iff hκr.le).2 (by rw [c10, c11, mul_pow, ← e]; ring), hbd⟩
  · rw [hC, midpoint_eq_smul_add]
    apply pext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    · rw [hp0, c10]; ring
    · rw [hp1, c11]; ring
  · unfold stretch
    rw [her, hR, hR2, mul_div_cancel_right₀ _ hr.ne']

/-- **The pivot is unique**, so the clause "unique" of Def. 3 holds by itself for `n ≥ 3`. -/
theorem IsBCC.pivot_unique {V : Finset P} {p b q : P} (h3 : 3 ≤ V.card) (h : IsBCC V p b)
    (hq : q ∈ V) (hqb : 3 * radius (V.erase q) < radius V) : q = p := by
  by_contra hne
  obtain ⟨hb, hr, hbd, -, -, -⟩ := h.data h3
  have hWn : (V.erase p).Nonempty := ⟨b, hb⟩
  have hpq : p ∈ V.erase q := Finset.mem_erase.2 ⟨Ne.symm hne, h.mem⟩
  obtain ⟨z, hz⟩ : ((V.erase p).erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hq⟩),
      Finset.card_erase_of_mem h.mem]
    omega
  obtain ⟨hzq, hzW⟩ := Finset.mem_erase.1 hz
  have hzV := Finset.mem_of_mem_erase hzW
  have h1 := (isSED_center hWn).1 z hzW
  have h2 := (isSED_center ⟨p, hpq⟩).1 p hpq
  have h2' := (isSED_center ⟨p, hpq⟩).1 z (Finset.mem_erase.2 ⟨hzq, hzV⟩)
  have h4 := dist_triangle_right p z (center (V.erase q))
  have h5 := dist_triangle_right b z (center (V.erase p))
  have h6 := dist_triangle p z b
  have hbt : b ∈ ({b} : Set P) := rfl
  rw [← h.tangent] at hbt
  have h7 : dist p b = 2 * radius V := by
    have := dist_left_midpoint (𝕜 := ℝ) p b
    have h8 := dist_midpoint_right (𝕜 := ℝ) p b
    rw [h.opposite, dist_comm, hbt.1] at h8
    rw [Real.norm_of_nonneg (by norm_num)] at h8
    linarith
  rw [dist_comm z b] at h6
  have := h.big
  linarith

/-- The base point is unique. -/
theorem IsBCC.unique {V : Finset P} {p b p' b' : P} (h3 : 3 ≤ V.card) (h : IsBCC V p b)
    (h' : IsBCC V p' b') : p' = p ∧ b' = b := by
  have hp := h.pivot_unique h3 h'.mem h'.big
  subst hp
  exact ⟨rfl, Set.singleton_injective (h'.tangent.symm.trans h.tangent)⟩

/-- For at least three points Def. 3 is `IsBCC` for some pivot and base point. -/
theorem bcc_iff {V : Finset P} (h3 : 3 ≤ V.card) : BCC V ↔ ∃ p b, IsBCC V p b :=
  ⟨fun ⟨p, b, h, _⟩ => ⟨p, b, h⟩, fun ⟨p, b, h⟩ => ⟨p, b, h, fun _ hq => h.pivot_unique h3 hq⟩⟩

/-- **One move of a leader makes the configuration bi-circular** (p. 136 and Fig. 2; the case `q = 1`
of Lemma 4).  The leader `l` is abstract: any point of `V`.  It goes to the pivot position over any
point `b` of the others that is on their smallest enclosing circle, for any stretch `κ > 3`. -/
theorem bcc_of_leader {V : Finset P} (h3 : 3 ≤ V.card) {l b : P} (hl : l ∈ V) (hb : b ∈ V.erase l)
    (hbd : dist b (center (V.erase l)) = radius (V.erase l)) {κ : ℝ} (hκ : 3 < κ) {p : P}
    (hp : p = b + (2 * κ) • (center (V.erase l) - b)) :
    p ∉ V.erase l ∧ (insert p (V.erase l)).card = V.card ∧ BCC (insert p (V.erase l)) ∧
      IsBCC (insert p (V.erase l)) p b ∧ stretch (insert p (V.erase l)) p = κ := by
  have hS := isSED_center ⟨b, hb⟩
  have hc := Finset.card_erase_of_mem hl
  have hr : 0 < radius (V.erase l) := by
    obtain ⟨z, hz, hzb⟩ := Finset.exists_mem_ne (show 1 < (V.erase l).card by omega) b
    have h1 := hS.1 z hz
    have h2 := dist_triangle_right z b (center (V.erase l))
    have := dist_pos.2 hzb
    linarith
  obtain ⟨h1, h2, -, h4⟩ := isBCC_insert hS hr hb hbd hκ hp
  have hcard : (insert p (V.erase l)).card = V.card := by
    rw [Finset.card_insert_of_notMem h1]; omega
  exact ⟨h1, hcard, (bcc_iff (by omega)).2 ⟨p, b, h2⟩, h2, h4⟩

/-- Some point `b` as in `bcc_of_leader` exists. -/
theorem exists_base {W : Finset P} (hW : W.Nonempty) :
    ∃ b ∈ W, dist b (center W) = radius W := by
  obtain ⟨x, hx, hd, -⟩ := contact_dir (isSED_center hW) 0 0
  exact ⟨x, hx, hd⟩

/-! ## Lemma 6 (i): the common coordinate system -/

/-- The point `(s, 0)` of the common coordinate system: `ax 0` is the base point, `ax 1` the frontier
point, `ax (1/2)` the centre of `C2`, and `ax κ` the pivot at stretch `κ`. -/
def ax (s : ℝ) : P := !₂[s, 0]

/-- The first coordinate of `ax s`. -/
@[simp] theorem ax_zero (s : ℝ) : ax s 0 = s := rfl
/-- The second coordinate of `ax s`. -/
@[simp] theorem ax_one (s : ℝ) : ax s 1 = 0 := rfl

/-- From the common coordinates to the plane: the direct similarity with `(0,0) ↦ b`, `(1,0) ↦ f`. -/
def place (b f z : P) : P :=
  !₂[b 0 + (f 0 - b 0) * z 0 - (f 1 - b 1) * z 1, b 1 + (f 1 - b 1) * z 0 + (f 0 - b 0) * z 1]

/-- From the plane to the common coordinates: the inverse of `place b f`. -/
def unplace (b f x : P) : P :=
  !₂[((f 0 - b 0) * (x 0 - b 0) + (f 1 - b 1) * (x 1 - b 1)) / dist f b ^ 2,
     ((f 0 - b 0) * (x 1 - b 1) - (f 1 - b 1) * (x 0 - b 0)) / dist f b ^ 2]

/-- First coordinate of `place`. -/
theorem place_zero (b f z : P) :
    place b f z 0 = b 0 + (f 0 - b 0) * z 0 - (f 1 - b 1) * z 1 := rfl
/-- Second coordinate of `place`. -/
theorem place_one (b f z : P) :
    place b f z 1 = b 1 + (f 1 - b 1) * z 0 + (f 0 - b 0) * z 1 := rfl
/-- First coordinate of `unplace`. -/
theorem unplace_zero (b f x : P) : unplace b f x 0 =
    ((f 0 - b 0) * (x 0 - b 0) + (f 1 - b 1) * (x 1 - b 1)) / dist f b ^ 2 := rfl
/-- Second coordinate of `unplace`. -/
theorem unplace_one (b f x : P) : unplace b f x 1 =
    ((f 0 - b 0) * (x 1 - b 1) - (f 1 - b 1) * (x 0 - b 0)) / dist f b ^ 2 := rfl

/-- `place b f` maps the first axis to the line through `b` and `f`. -/
theorem place_ax (b f : P) (s : ℝ) : place b f (ax s) = b + s • (f - b) := by
  apply pext <;> simp only [place_zero, place_one, ax_zero, ax_one, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul] <;> ring

/-- `place b f` is a direct similarity. -/
theorem place_eq_dirSim {b f : P} (h : f ≠ b) :
    ∃ θ, ∀ z, place b f z = dirSim (dist f b) θ b z := by
  have hD : 0 < dist f b := dist_pos.2 h
  have e := dist_sq_coord f b
  obtain ⟨θ, h1, h2⟩ := exists_cos_sin_eq ((f 0 - b 0) / dist f b) ((f 1 - b 1) / dist f b) (by
    rw [div_pow, div_pow, ← add_div, ← e, div_self (by positivity)])
  have c1 : dist f b * Real.cos θ = f 0 - b 0 := by
    rw [h1]
    exact mul_div_cancel₀ _ hD.ne'
  have c2 : dist f b * Real.sin θ = f 1 - b 1 := by
    rw [h2]
    exact mul_div_cancel₀ _ hD.ne'
  refine ⟨θ, fun z => pext ?_ ?_⟩ <;>
    simp only [place_zero, place_one, dirSim, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← c1, ← c2] <;> ring

/-- `unplace b f` is a left inverse of `place b f`. -/
theorem unplace_place {b f : P} (h : f ≠ b) (z : P) : unplace b f (place b f z) = z := by
  have hD : dist f b ^ 2 ≠ 0 := pow_ne_zero 2 (dist_pos.2 h).ne'
  have e := dist_sq_coord f b
  apply pext
  · rw [unplace_zero, place_zero, place_one, div_eq_iff hD, e]; ring
  · rw [unplace_one, place_zero, place_one, div_eq_iff hD, e]; ring

/-- `place b f` is injective. -/
theorem place_injective {b f : P} (h : f ≠ b) : Function.Injective (place b f) :=
  Function.LeftInverse.injective (unplace_place h)

/-- `unplace b f` is a right inverse of `place b f`. -/
theorem place_unplace {b f : P} (h : f ≠ b) (x : P) : place b f (unplace b f x) = x := by
  have hD : dist f b ^ 2 ≠ 0 := pow_ne_zero 2 (dist_pos.2 h).ne'
  have e := dist_sq_coord f b
  have hi := mul_inv_cancel₀ hD
  apply pext
  · rw [place_zero, unplace_zero, unplace_one, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (x 0 - b 0) * hi - (x 0 - b 0) * (dist f b ^ 2)⁻¹ * e
  · rw [place_one, unplace_zero, unplace_one, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (x 1 - b 1) * hi - (x 1 - b 1) * (dist f b ^ 2)⁻¹ * e

/-- `unplace b f` is a direct similarity. -/
theorem unplace_eq_dirSim {b f : P} (h : f ≠ b) :
    ∃ r > 0, ∃ θ a, ∀ x, unplace b f x = dirSim r θ a x := by
  obtain ⟨θ, hθ⟩ := place_eq_dirSim h
  obtain ⟨r', hr', θ', a', h1, -⟩ := dirSim_inv (dist_pos.2 h) θ b
  refine ⟨r', hr', θ', a', fun x => ?_⟩
  conv_rhs => rw [← place_unplace h x, hθ, h1]

/-- `place` commutes with direct similarities: the coordinate system moves with the points. -/
theorem place_dirSim (r θ : ℝ) (a b f z : P) :
    place (dirSim r θ a b) (dirSim r θ a f) z = dirSim r θ a (place b f z) := by
  apply pext <;>
    simp only [place_zero, place_one, dirSim, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- The common coordinates of a point do not depend on the frame. -/
theorem unplace_dirSim {r : ℝ} (hr : 0 < r) (θ : ℝ) (a : P) {b f : P} (h : f ≠ b) (x : P) :
    unplace (dirSim r θ a b) (dirSim r θ a f) (dirSim r θ a x) = unplace b f x := by
  have h' : dirSim r θ a f ≠ dirSim r θ a b := fun e => h (dirSim_injective hr θ a e)
  apply place_injective h'
  rw [place_unplace h', place_dirSim, place_unplace h]

/-- The frontier point is the end of the diameter of `C2` that starts at the base point. -/
theorem IsBCC.frontier_spec {V : Finset P} {p b : P} (h3 : 3 ≤ V.card) (h : IsBCC V p b) :
    frontier V p b ≠ b ∧ dist (frontier V p b) b = 2 * radius (V.erase p) ∧
      place b (frontier V p b) (ax 0) = b ∧
      place b (frontier V p b) (ax 1) = frontier V p b ∧
      place b (frontier V p b) (ax (1 / 2)) = center (V.erase p) ∧
      place b (frontier V p b) (ax (stretch V p)) = p := by
  obtain ⟨-, hr, hbd, -, -, hp⟩ := h.data h3
  have hd : dist (frontier V p b) b = 2 * radius (V.erase p) := by
    rw [frontier, dist_eq_norm, ← hbd, dist_comm b, dist_eq_norm,
      show (2 : ℝ) • center (V.erase p) - b - b = (2 : ℝ) • (center (V.erase p) - b) by module,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨fun e => ?_, hd, ?_, ?_, ?_, ?_⟩
  · rw [e, dist_self] at hd; linarith
  · rw [place_ax]; module
  · rw [place_ax]; module
  · rw [place_ax, frontier]; module
  · rw [place_ax]
    conv_rhs => rw [hp]
    rw [frontier]; module

/-- The image of a bi-circular configuration under a direct similarity is bi-circular, with the
image pivot, base point and frontier point, and the same stretch. -/
theorem IsBCC.image {V : Finset P} {p b : P} (h3 : 3 ≤ V.card) (h : IsBCC V p b) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) (a : P) :
    IsBCC (V.image (dirSim r θ a)) (dirSim r θ a p) (dirSim r θ a b) ∧
      (V.image (dirSim r θ a)).erase (dirSim r θ a p) = (V.erase p).image (dirSim r θ a) ∧
      frontier (V.image (dirSim r θ a)) (dirSim r θ a p) (dirSim r θ a b) =
        dirSim r θ a (frontier V p b) ∧
      stretch (V.image (dirSim r θ a)) (dirSim r θ a p) = stretch V p := by
  obtain ⟨hb, hr2, hbd, hκ, -, hp⟩ := h.data h3
  have hinj := dirSim_injective hr θ a
  have hS := isSED_dirSim hr θ a (isSED_center (S := V.erase p) ⟨b, hb⟩)
  have key := isBCC_insert (κ := stretch V p) (p := dirSim r θ a p) hS (mul_pos hr hr2)
    (Finset.mem_image_of_mem _ hb) (by rw [dist_dirSim hr, hbd]) hκ (by
      have e0 := congrArg (fun z : P => z 0) hp
      have e1 := congrArg (fun z : P => z 1) hp
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
      apply pext <;> simp only [dirSim, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      · linear_combination r * Real.cos θ * e0 - r * Real.sin θ * e1
      · linear_combination r * Real.sin θ * e0 + r * Real.cos θ * e1)
  have hV : insert (dirSim r θ a p) ((V.erase p).image (dirSim r θ a)) = V.image (dirSim r θ a) := by
    rw [← Finset.image_insert, Finset.insert_erase h.mem]
  rw [hV] at key
  refine ⟨key.2.1, key.2.2.1, ?_, key.2.2.2⟩
  rw [frontier, key.2.2.1, (center_eq hS).1, frontier]
  apply pext <;> simp only [dirSim, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring

/-- Bi-circularity does not depend on the frame. -/
theorem bcc_dirSim {V : Finset P} (h3 : 3 ≤ V.card) {r : ℝ} (hr : 0 < r) (θ : ℝ) (a : P) :
    BCC (V.image (dirSim r θ a)) ↔ BCC V := by
  have hc : (V.image (dirSim r θ a)).card = V.card :=
    Finset.card_image_of_injective _ (dirSim_injective hr θ a)
  rw [bcc_iff h3, bcc_iff (hc ▸ h3)]
  constructor
  · rintro ⟨p, b, h⟩
    obtain ⟨r', hr', θ', a', h1, -⟩ := dirSim_inv hr θ a
    refine ⟨dirSim r' θ' a' p, dirSim r' θ' a' b, ?_⟩
    have := (h.image (hc ▸ h3) hr' θ' a').1
    rwa [Finset.image_image, show dirSim r' θ' a' ∘ dirSim r θ a = id from funext h1,
      Finset.image_id] at this
  · rintro ⟨p, b, h⟩
    exact ⟨_, _, (h.image h3 hr θ a).1⟩

/-- **Lemma 6 (i)** (p. 137, proof p. 138).  A bi-circular configuration of at least three points has
exactly one pivot and base point, and exactly one direct similarity `φ` (a coordinate system with the
common chirality) with the origin at the base point and `(1, 0)` at the frontier point: the unit is
the diameter of `C2`, and the pivot is on the positive first axis, at the stretch.  By
`IsBCC.image` and `place_dirSim` every robot computes the same system, whatever its frame. -/
theorem lemma6_i {V : Finset P} (h3 : 3 ≤ V.card) (h : BCC V) :
    ∃! pb : P × P, IsBCC V pb.1 pb.2 ∧
      ∃! φ : P → P, (∃ r > 0, ∃ θ a, φ = dirSim r θ a) ∧ φ (ax 0) = pb.2 ∧
        φ (ax 1) = frontier V pb.1 pb.2 ∧ dist (φ (ax 0)) (φ (ax 1)) = 2 * radius (V.erase pb.1) ∧
        3 < stretch V pb.1 ∧ φ (ax (stretch V pb.1)) = pb.1 := by
  obtain ⟨p, b, h⟩ := (bcc_iff h3).1 h
  obtain ⟨hf, hd, p0, p1, -, pκ⟩ := h.frontier_spec h3
  refine ⟨(p, b), ⟨h, place b (frontier V p b), ⟨?_, p0, p1, ?_, (h.data h3).2.2.2.1, pκ⟩, ?_⟩, ?_⟩
  · obtain ⟨θ, hθ⟩ := place_eq_dirSim hf
    exact ⟨_, dist_pos.2 hf, θ, b, funext hθ⟩
  · rw [p0, p1, dist_comm, hd]
  · rintro φ ⟨⟨r, hr, θ, a, rfl⟩, h0, h1, -⟩
    funext z
    simp only at h0 h1
    rw [← h1, ← h0, place_dirSim]
    congr 1
    apply pext <;> simp [place_zero, place_one]
  · rintro ⟨p', b'⟩ ⟨h', -⟩
    obtain ⟨rfl, rfl⟩ := h.unique h3 h'
    rfl

/-! ## The pattern in the common coordinates -/

/-- The unit-diameter circle `C2` in the common coordinates encloses `N` tightly, and the base point
is occupied. -/
def Good (N : Finset P) : Prop := ax 0 ∈ N ∧ IsSED N (ax (1 / 2)) (1 / 2)

/-- The pattern `Γ` in the common coordinates (`Γ(P)`, p. 138), the place `x` of the pivot robot with
the repair of G1, and the place `y` of the robot that waits at the frontier point. -/
structure IsTarget (Γ : Finset P) (x y : P) : Prop where
  good : Good Γ
  hx : x ∈ Γ
  hx0 : x ≠ ax 0
  spare : IsSED (Γ.erase x) (ax (1 / 2)) (1 / 2)
  hy : y ∈ Γ
  hyx : y ≠ x
  hy0 : y ≠ ax 0
  circle : dist y (ax (1 / 2)) = 1 / 2
  front : ax 1 ∈ Γ → ax 1 = x ∨ ax 1 = y

/-- Distances on the first axis. -/
theorem dist_ax (s t : ℝ) : dist (ax s) (ax t) = |s - t| := by
  rw [dist_eq_iff (abs_nonneg _), sq_abs]; simp

/-- Some point of `N` other than the base point is on `C2`. -/
theorem exists_on_circle {N : Finset P} (h : IsSED N (ax (1 / 2)) (1 / 2)) :
    ∃ y ∈ N, y ≠ ax 0 ∧ dist y (ax (1 / 2)) = 1 / 2 := by
  obtain ⟨y, hy, hd, h0⟩ := contact_dir h 1 0
  refine ⟨y, hy, ?_, hd⟩
  rintro rfl
  simp only [ax_zero, ax_one] at h0
  norm_num at h0

/-- **Every pattern of at least four points has such data**, for every choice of the point `b₀` of the
pattern on its bounding circle that goes to the base point (the paper takes the lexicographically
smallest one). -/
theorem exists_target {S : Finset P} (h4 : 4 ≤ S.card) {b₀ : P} (hb : b₀ ∈ S)
    (hbd : dist b₀ (center S) = radius S) :
    ∃ x y, IsTarget (S.image (unplace b₀ ((2 : ℝ) • center S - b₀))) x y ∧
      DirectSim S (S.image (unplace b₀ ((2 : ℝ) • center S - b₀))) ∧
      (S.image (unplace b₀ ((2 : ℝ) • center S - b₀))).card = S.card := by
  have hS := isSED_center (S := S) ⟨b₀, hb⟩
  have hr : 0 < radius S := by
    obtain ⟨z, hz, hzb⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) b₀
    have h1 := hS.1 z hz
    have h2 := dist_triangle_right z b₀ (center S)
    have := dist_pos.2 hzb
    linarith
  set f := (2 : ℝ) • center S - b₀ with hf
  have hd : dist f b₀ = 2 * radius S := by
    rw [hf, dist_eq_norm, ← hbd, dist_comm b₀, dist_eq_norm,
      show (2 : ℝ) • center S - b₀ - b₀ = (2 : ℝ) • (center S - b₀) by module,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hne : f ≠ b₀ := fun e => by rw [e, dist_self] at hd; linarith
  obtain ⟨r, hr', θ, a, hu⟩ := unplace_eq_dirSim hne
  have hu' : unplace b₀ f = dirSim r θ a := funext hu
  have u0 : unplace b₀ f b₀ = ax 0 := by
    apply place_injective hne
    rw [place_unplace hne, place_ax]; module
  have uc : unplace b₀ f (center S) = ax (1 / 2) := by
    apply place_injective hne
    rw [place_unplace hne, place_ax, hf]; module
  have hrr : r * radius S = 1 / 2 := by
    rw [← hbd, ← dist_dirSim hr' θ a, ← hu, ← hu, u0, uc, dist_ax]; norm_num
  have hinj : Function.Injective (unplace b₀ f) := hu' ▸ dirSim_injective hr' θ a
  have hcard := Finset.card_image_of_injective S hinj
  have hG : IsSED (S.image (unplace b₀ f)) (ax (1 / 2)) (1 / 2) := by
    have := isSED_dirSim hr' θ a hS
    rwa [← hu', uc, hrr] at this
  have h0 : ax 0 ∈ S.image (unplace b₀ f) := u0 ▸ Finset.mem_image_of_mem _ hb
  obtain ⟨x, hx, hxb, hxs⟩ := exists_spare (hcard ▸ h4) hG h0 (by rw [dist_ax]; norm_num)
  refine ⟨x, if ax 1 ∈ (S.image (unplace b₀ f)).erase x then ax 1 else
    (exists_on_circle hxs).choose, ?_, ⟨r, hr', θ, a, by rw [hu']⟩, hcard⟩
  split_ifs with h1
  · refine ⟨⟨h0, hG⟩, hx, hxb, hxs, Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1, ?_,
      by rw [dist_ax]; norm_num, fun _ => Or.inr rfl⟩
    intro e
    have := congrArg (fun z : P => z 0) e
    simp at this
  · obtain ⟨hy, hy0, hyd⟩ := (exists_on_circle hxs).choose_spec
    refine ⟨⟨h0, hG⟩, hx, hxb, hxs, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy, hy0, hyd,
      fun h => Or.inl ?_⟩
    by_contra hne
    exact h1 (Finset.mem_erase.2 ⟨hne, h⟩)

/-! ## The rule of Lemma 6 (ii), one robot at a time -/

/-- An agreed point of a set of the common coordinate system (any choice function will do: all robots
apply it to the same set). -/
def pick (s : Finset P) : P := if h : s.Nonempty then h.choose else ax 0

/-- `pick` takes a point of a nonempty set. -/
theorem pick_mem {s : Finset P} (h : s.Nonempty) : pick s ∈ s := by
  rw [pick, dite_eq_left h]; exact h.choose_spec

/-- The places of the middle robots `r_2, …, r_{n-2}`. -/
def mids (Γ : Finset P) (x y : P) : Finset P := ((Γ.erase (ax 0)).erase x).erase y

/-- The middle robots: neither at the base point nor at the frontier point. -/
def midOcc (N : Finset P) : Finset P := (N.erase (ax 0)).erase (ax 1)

/-- The next move (robot, target) while the points `N` other than the pivot are not yet `Γ ∖ {x}`,
in the common coordinates.  First a robot goes to the frontier point.  Then the middle robots that
are not on a place of `mids Γ x y` go to free places, one at a time.  Last, the robot at the frontier
point goes to `y`. -/
def move (Γ : Finset P) (x y : P) (N : Finset P) : P × P :=
  if ax 1 ∉ N then (pick (N.erase (ax 0)), ax 1)
  else if (midOcc N \ mids Γ x y).Nonempty then
    (pick (midOcc N \ mids Γ x y), pick (mids Γ x y \ midOcc N))
  else (ax 1, y)

/-- A bound on the number of moves before only the pivot robot is missing. -/
def mu (Γ : Finset P) (x y : P) (N : Finset P) : ℕ :=
  if N = Γ.erase x then 0 else if ax 1 ∉ N then N.card + 2 else (midOcc N \ mids Γ x y).card + 1

/-- The frontier point is not the base point. -/
theorem ax01 : ax 1 ≠ ax 0 := fun e => by
  have := congrArg (fun z : P => z 0) e
  simp at this

/-- The value of `mu` once the frontier point is occupied. -/
theorem mu_le {Γ : Finset P} {x y : P} {N : Finset P} (h : ax 1 ∈ N) :
    mu Γ x y N ≤ (midOcc N \ mids Γ x y).card + 1 := by
  unfold mu
  split_ifs <;> omega

/-- With the base point and the frontier point occupied and all points in `C2`, `C2` stays the
smallest enclosing circle. -/
theorem good_of_ends {N : Finset P} (h0 : ax 0 ∈ N) (h1 : ax 1 ∈ N)
    (h : ∀ z ∈ N, dist z (ax (1 / 2)) ≤ 1 / 2) : Good N :=
  ⟨h0, isSED_of_diameter h h0 h1 (by rw [dist_ax]; norm_num)⟩

/-- **One move keeps `C2` and makes progress.**  The moving robot is not at the base point, its target
is free, `C2` is still the smallest enclosing circle with the base point occupied, and `mu`
decreases. -/
theorem move_spec {Γ : Finset P} {x y : P} (hT : IsTarget Γ x y) {N : Finset P} (hN : Good N)
    (hc : N.card + 1 = Γ.card) (h3 : 3 ≤ N.card) (hne : N ≠ Γ.erase x) :
    (move Γ x y N).1 ∈ N ∧ (move Γ x y N).2 ∉ N ∧
      Good (insert (move Γ x y N).2 (N.erase (move Γ x y N).1)) ∧
      (insert (move Γ x y N).2 (N.erase (move Γ x y N).1)).card = N.card ∧
      mu Γ x y (insert (move Γ x y N).2 (N.erase (move Γ x y N).1)) < mu Γ x y N := by
  have hcard : ∀ {s t : P}, s ∈ N → t ∉ N → (insert t (N.erase s)).card = N.card := by
    intro s t hs ht
    rw [Finset.card_insert_of_notMem fun h => ht (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem hs]
    omega
  have hdisk : ∀ {s t : P}, dist t (ax (1 / 2)) ≤ 1 / 2 →
      ∀ z ∈ insert t (N.erase s), dist z (ax (1 / 2)) ≤ 1 / 2 := by
    intro s t ht z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ht
    · exact hN.2.1 z (Finset.mem_of_mem_erase hz)
  have hTc : (mids Γ x y).card = Γ.card - 3 := by
    unfold mids
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem hT.good.1]
    · omega
    · exact Finset.mem_erase.2 ⟨hT.hx0, hT.hx⟩
    · exact Finset.mem_erase.2 ⟨hT.hyx, Finset.mem_erase.2 ⟨hT.hy0, hT.hy⟩⟩
  by_cases h1 : ax 1 ∈ N
  swap
  · -- a robot goes to the frontier point
    have hm : move Γ x y N = (pick (N.erase (ax 0)), ax 1) := by
      unfold move; exact ite_eq_left h1
    have hp : pick (N.erase (ax 0)) ∈ N.erase (ax 0) := pick_mem (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hN.1]; omega)
    obtain ⟨hp0, hpN⟩ := Finset.mem_erase.1 hp
    rw [hm]
    dsimp only
    refine ⟨hpN, h1, good_of_ends
      (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hp0, hN.1⟩))
      (Finset.mem_insert_self _ _) (hdisk (by rw [dist_ax]; norm_num)), hcard hpN h1, ?_⟩
    refine (mu_le (Finset.mem_insert_self _ _)).trans_lt ?_
    have e : mu Γ x y N = N.card + 2 := by
      unfold mu; rw [ite_eq_right hne]; exact ite_eq_left h1
    rw [e]
    have a1 := Finset.card_le_card (Finset.sdiff_subset (s := midOcc (insert (ax 1)
      (N.erase (pick (N.erase (ax 0)))))) (t := mids Γ x y))
    have a2 : (midOcc (insert (ax 1) (N.erase (pick (N.erase (ax 0)))))).card ≤ N.card := by
      rw [← hcard hpN h1]
      exact Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    omega
  have hMc : (midOcc N).card = N.card - 2 := by
    unfold midOcc
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ax01, h1⟩), Finset.card_erase_of_mem hN.1]
    omega
  have hmu : mu Γ x y N = (midOcc N \ mids Γ x y).card + 1 := by
    unfold mu; rw [ite_eq_right hne, ite_eq_right (not_not.2 h1)]
  by_cases h2 : (midOcc N \ mids Γ x y).Nonempty
  · -- a middle robot goes to a free place
    have hm : move Γ x y N =
        (pick (midOcc N \ mids Γ x y), pick (mids Γ x y \ midOcc N)) := by
      unfold move; rw [ite_eq_right (not_not.2 h1), ite_eq_left h2]
    have h2' : (mids Γ x y \ midOcc N).Nonempty := by
      rw [← Finset.card_pos] at h2 ⊢
      have := Finset.card_sdiff_add_card_inter (midOcc N) (mids Γ x y)
      have h5 := Finset.card_sdiff_add_card_inter (mids Γ x y) (midOcc N)
      rw [Finset.inter_comm] at h5
      omega
    have hs := pick_mem h2
    have ht := pick_mem h2'
    rw [hm]
    dsimp only
    set s := pick (midOcc N \ mids Γ x y)
    set t := pick (mids Γ x y \ midOcc N)
    obtain ⟨hs1, hs2⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨ht1, ht2⟩ := Finset.mem_sdiff.1 ht
    have hs1' := hs1
    have ht1' := ht1
    unfold midOcc at hs1'
    unfold mids at ht1'
    simp only [Finset.mem_erase] at hs1' ht1'
    obtain ⟨hse, hs0, hsN⟩ := hs1'
    obtain ⟨hty, htx, ht0, htΓ⟩ := ht1'
    have hte : t ≠ ax 1 := fun e => by
      rcases hT.front (e ▸ htΓ) with h | h
      · exact htx (e.trans h)
      · exact hty (e.trans h)
    have htN : t ∉ N := fun h =>
      ht2 (Finset.mem_erase.2 ⟨hte, Finset.mem_erase.2 ⟨ht0, h⟩⟩)
    have he : ax 1 ∈ insert t (N.erase s) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hse, h1⟩)
    refine ⟨hsN, htN, good_of_ends
      (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hs0, hN.1⟩)) he
      (hdisk (hT.good.2.1 t htΓ)), hcard hsN htN, ?_⟩
    refine (mu_le he).trans_lt ?_
    rw [hmu]
    refine Nat.add_lt_add_right (Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩) 1
    · obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
      unfold midOcc at hz1
      simp only [Finset.mem_erase, Finset.mem_insert] at hz1
      obtain ⟨z1, z0, rfl | ⟨-, zN⟩⟩ := hz1
      · exact absurd ht1 hz2
      · exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨z1, Finset.mem_erase.2 ⟨z0, zN⟩⟩, hz2⟩
    · have := (Finset.mem_sdiff.1 (h hs)).1
      unfold midOcc at this
      simp only [Finset.mem_erase, Finset.mem_insert] at this
      rcases this.2.2 with e | e
      · exact htN (e ▸ hsN)
      · exact e.1 rfl
  · -- the robot at the frontier point goes to `y`
    have hm : move Γ x y N = (ax 1, y) := by
      unfold move; rw [ite_eq_right (not_not.2 h1), ite_eq_right h2]
    have hsub : midOcc N ⊆ mids Γ x y := by
      rwa [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h2
    have heq : midOcc N = mids Γ x y := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hNe : ∀ z, z ∈ N ↔ z = ax 0 ∨ z = ax 1 ∨ z ∈ mids Γ x y := by
      intro z
      rw [← heq]
      unfold midOcc
      simp only [Finset.mem_erase]
      constructor
      · intro h; tauto
      · rintro (rfl | rfl | h)
        · exact hN.1
        · exact h1
        · exact h.2.2
    have hΓe : ∀ z, z ∈ Γ.erase x ↔ z = ax 0 ∨ z = y ∨ z ∈ mids Γ x y := by
      intro z
      unfold mids
      simp only [Finset.mem_erase]
      constructor
      · intro h; tauto
      · rintro (rfl | rfl | h)
        · exact ⟨Ne.symm hT.hx0, hT.good.1⟩
        · exact ⟨hT.hyx, hT.hy⟩
        · exact ⟨h.2.1, h.2.2.2⟩
    have hy1 : y ≠ ax 1 := fun e => hne (by ext z; rw [hNe, hΓe, e])
    have hyT : y ∉ mids Γ x y := Finset.notMem_erase _ _
    have hyN : y ∉ N := fun h => by
      rcases (hNe y).1 h with h | h | h
      · exact hT.hy0 h
      · exact hy1 h
      · exact hyT h
    have h1T : ax 1 ∉ mids Γ x y := by
      rw [← heq]; exact Finset.notMem_erase _ _
    have hfin : insert y (N.erase (ax 1)) = Γ.erase x := by
      ext z
      rw [hΓe, Finset.mem_insert, Finset.mem_erase, hNe]
      constructor
      · rintro (h | ⟨h, h' | h' | h'⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h'
        · exact absurd h' h
        · exact Or.inr (Or.inr h')
      · rintro (h | h | h)
        · exact Or.inr ⟨h ▸ Ne.symm ax01, Or.inl h⟩
        · exact Or.inl h
        · exact Or.inr ⟨fun e => h1T (e ▸ h), Or.inr (Or.inr h)⟩
    rw [hm]
    refine ⟨h1, hyN, ?_, hcard h1 hyN, ?_⟩
    · dsimp only
      rw [hfin]
      exact ⟨Finset.mem_erase.2 ⟨Ne.symm hT.hx0, hT.good.1⟩, hT.spare⟩
    · dsimp only
      rw [hfin, hmu]
      unfold mu
      rw [ite_eq_left rfl]
      omega

/-! ## The gap G1 in the printed proof -/

/-- The four points of the instance for G1, on the unit circle: the base point `(-1, 0)`, and three
more in the lexicographic order `(0, 1)`, `(3/5, -4/5)`, `(12/13, 5/13)`. -/
def gapPattern : Finset P := {!₂[-1, 0], !₂[0, 1], !₂[3 / 5, -4 / 5], !₂[12 / 13, 5 / 13]}

/-- The pattern without its second-largest point `(3/5, -4/5)`, the printed place of `r_n`. -/
def gapRest : Finset P := {!₂[-1, 0], !₂[0, 1], !₂[12 / 13, 5 / 13]}

/-- `gapRest` is `gapPattern` without `(3/5, -4/5)`. -/
theorem gapRest_eq : gapRest = gapPattern.erase !₂[3 / 5, -4 / 5] := by
  have n1 : (!₂[-1, 0] : P) ≠ !₂[3 / 5, -4 / 5] := fun e => by
    have := congrArg (fun z : P => z 0) e; norm_num at this
  have n2 : (!₂[0, 1] : P) ≠ !₂[3 / 5, -4 / 5] := fun e => by
    have := congrArg (fun z : P => z 0) e; norm_num at this
  have n3 : (!₂[12 / 13, 5 / 13] : P) ≠ !₂[3 / 5, -4 / 5] := fun e => by
    have := congrArg (fun z : P => z 0) e; norm_num at this
  ext z
  simp only [gapRest, gapPattern, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨n1, Or.inl rfl⟩
    · exact ⟨n2, Or.inr (Or.inl rfl)⟩
    · exact ⟨n3, Or.inr (Or.inr (Or.inr rfl))⟩
  · tauto

/-- **G1: the printed proof of Lemma 6 (ii) has a gap** (p. 138: "after this move the BCC
configuration is still maintained since there are at least three robots on the C2").  All four points
of `gapPattern` are on its smallest enclosing circle, the unit circle.  Without the second-largest
point, which the paper reserves for the pivot robot, the smallest enclosing circle has radius less
than `1`, and with a pivot at any `(t, 0)`, `t > 1`, the points are not bi-circular over the base
point.  This is a gap in the written proof, not in Lemma 6: see `exists_spare` and `lemma6_ii`. -/
theorem printed_choice_gap :
    IsSED gapPattern (ax 0) 1 ∧ (∀ z ∈ gapPattern, dist z (ax 0) = 1) ∧
      radius (gapPattern.erase !₂[3 / 5, -4 / 5]) < 1 ∧
      ∀ t : ℝ, 1 < t →
        ¬ IsBCC (insert (ax t) (gapPattern.erase !₂[3 / 5, -4 / 5])) (ax t) !₂[-1, 0] := by
  have hon : ∀ z ∈ gapPattern, dist z (ax 0) = 1 := by
    intro z hz
    simp only [gapPattern, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [dist_eq_iff zero_le_one]
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp only [ax_zero, ax_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have m1 : (!₂[-1, 0] : P) ∈ gapRest := by simp [gapRest]
  have m2 : (!₂[0, 1] : P) ∈ gapRest := by simp [gapRest]
  have hS := isSED_center ⟨_, m1⟩
  have hlt : radius gapRest < 1 := by
    have h1 := hS.2 !₂[-1 / 50, 3 / 50] (999 / 1000) (by
      intro z hz
      simp only [gapRest, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [dist_le_iff (by norm_num)]
      rcases hz with rfl | rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num)
    linarith
  rw [← gapRest_eq]
  refine ⟨⟨fun z hz => (hon z hz).le, fun c' ρ' h' => ?_⟩, hon, hlt, fun t ht h => ?_⟩
  · have a1 := h' !₂[-1, 0] (by simp [gapPattern])
    have a2 := h' !₂[3 / 5, -4 / 5] (by simp [gapPattern])
    have a3 := h' !₂[12 / 13, 5 / 13] (by simp [gapPattern])
    have hρ : 0 ≤ ρ' := dist_nonneg.trans a1
    rw [dist_le_iff hρ] at a1 a2 a3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a1 a2 a3
    refine (pow_le_pow_iff_left₀ zero_le_one hρ two_ne_zero).1 ?_
    nlinarith [sq_nonneg (c' 0), sq_nonneg (c' 1)]
  · have hr : 0 ≤ radius gapRest := dist_nonneg.trans (hS.1 _ m1)
    have hnot : ax t ∉ gapRest := fun hm => by
      have := hon (ax t) (Finset.mem_of_mem_erase (gapRest_eq ▸ hm))
      rw [dist_eq_iff zero_le_one] at this
      simp only [ax_zero, ax_one] at this
      nlinarith
    have her : (insert (ax t) gapRest).erase (ax t) = gapRest := Finset.erase_insert hnot
    have hc3 : 3 ≤ (insert (ax t) gapRest).card := by
      rw [Finset.card_insert_of_notMem hnot]
      have : ({!₂[-1, 0], !₂[0, 1]} : Finset P).card = 2 := Finset.card_pair fun e => by
        have := congrArg (fun z : P => z 0) e; norm_num at this
      have h2 : ({!₂[-1, 0], !₂[0, 1]} : Finset P) ⊆ gapRest := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact m1
        · exact m2
      have := Finset.card_le_card h2
      omega
    obtain ⟨-, -, hbd, hκ, -, hp⟩ := h.data hc3
    rw [her] at hbd hp
    have hp1 := congrArg (fun z : P => z 1) hp
    simp only [ax_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, sub_zero] at hp1
    have hc1 : center gapRest 1 = 0 := by
      rcases mul_eq_zero.1 hp1.symm with h | h
      · linarith
      · exact h
    have b1 := (dist_eq_iff hr).1 hbd
    have b2 := (dist_le_iff hr).1 (hS.1 _ m2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc1] at b1 b2
    nlinarith

/-- **The rule of Lemma 6 (ii)** as one move (robot, target) of a bi-circular configuration with pivot
`p` and base point `b`.  If the other points are `Γ ∖ {x}`, the pivot robot goes to `x`; otherwise
`move` says which robot goes where. -/
def nextMove (Γ : Finset P) (x y : P) (V : Finset P) (p b : P) : P × P :=
  if (V.erase p).image (unplace b (frontier V p b)) = Γ.erase x then
    (p, place b (frontier V p b) x)
  else (place b (frontier V p b) (move Γ x y ((V.erase p).image (unplace b (frontier V p b)))).1,
    place b (frontier V p b) (move Γ x y ((V.erase p).image (unplace b (frontier V p b)))).2)

/-- The rule of a robot at `q` that sees the points `V`: in a bi-circular configuration the robot
that `nextMove` names goes to its target; every other robot stays. -/
def bccRule (Γ : Finset P) (x y : P) (V : Finset P) (q : P) : P :=
  if h : ∃ pb : P × P, IsBCC V pb.1 pb.2 then
    if q = (nextMove Γ x y V h.choose.1 h.choose.2).1 then
      (nextMove Γ x y V h.choose.1 h.choose.2).2 else q
  else q

/-- `bccRule` for the pivot and base point of `V`. -/
theorem bccRule_eq (Γ : Finset P) (x y : P) {V : Finset P} {p b : P} (h3 : 3 ≤ V.card)
    (h : IsBCC V p b) (q : P) :
    bccRule Γ x y V q =
      if q = (nextMove Γ x y V p b).1 then (nextMove Γ x y V p b).2 else q := by
  have hex : ∃ pb : P × P, IsBCC V pb.1 pb.2 := ⟨(p, b), h⟩
  obtain ⟨e1, e2⟩ := h.unique h3 hex.choose_spec
  unfold bccRule
  rw [dite_eq_left hex, e1, e2]

/-- **The rule does not depend on the frame**: it commutes with every direct similarity, so a robot
computes the same global target in any frame of the common chirality. -/
theorem bccRule_dirSim (Γ : Finset P) (x y : P) {V : Finset P} (h3 : 3 ≤ V.card) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) (a q : P) :
    bccRule Γ x y (V.image (dirSim r θ a)) (dirSim r θ a q) =
      dirSim r θ a (bccRule Γ x y V q) := by
  have hinj := dirSim_injective hr θ a
  have hc : (V.image (dirSim r θ a)).card = V.card := Finset.card_image_of_injective _ hinj
  by_cases hex : ∃ pb : P × P, IsBCC V pb.1 pb.2
  · obtain ⟨⟨p, b⟩, h⟩ := hex
    have h : IsBCC V p b := h
    obtain ⟨h', her, hfr, -⟩ := h.image h3 hr θ a
    have hf := (h.frontier_spec h3).1
    have hN : ((V.image (dirSim r θ a)).erase (dirSim r θ a p)).image
        (unplace (dirSim r θ a b) (dirSim r θ a (frontier V p b))) =
        (V.erase p).image (unplace b (frontier V p b)) := by
      rw [her, Finset.image_image]
      exact Finset.image_congr fun z _ => unplace_dirSim hr θ a hf z
    have hm : nextMove Γ x y (V.image (dirSim r θ a)) (dirSim r θ a p) (dirSim r θ a b) =
        (dirSim r θ a (nextMove Γ x y V p b).1, dirSim r θ a (nextMove Γ x y V p b).2) := by
      unfold nextMove
      rw [hfr, hN]
      split_ifs <;> simp only [place_dirSim]
    rw [bccRule_eq Γ x y (hc ▸ h3) h', bccRule_eq Γ x y h3 h, hm]
    dsimp only
    by_cases hq : q = (nextMove Γ x y V p b).1
    · rw [ite_eq_left (congrArg _ hq), ite_eq_left hq]
    · rw [ite_eq_right fun e => hq (hinj e), ite_eq_right hq]
  · have hex' : ¬ ∃ pb : P × P, IsBCC (V.image (dirSim r θ a)) pb.1 pb.2 := by
      rintro ⟨⟨p, b⟩, h⟩
      obtain ⟨p', b', h'⟩ := (bcc_iff h3).1
        ((bcc_dirSim h3 hr θ a).1 ((bcc_iff (hc ▸ h3)).2 ⟨p, b, h⟩))
      exact hex ⟨(p', b'), h'⟩
    unfold bccRule
    rw [dite_eq_right hex, dite_eq_right hex']

/-! ## The runs of Lemma 6 (ii) -/

/-- The occupied points of a configuration. -/
def occ {n : ℕ} (c : Config n) : Finset P := Finset.univ.image c

/-- Robots at distinct points occupy `n` points. -/
theorem occ_card {n : ℕ} {c : Config n} (h : Function.Injective c) : (occ c).card = n := by
  rw [occ, Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

/-- The configurations with base point `b`, frontier point `f` and stretch `κ` whose points on or in
`C2` are `N` in the common coordinates. -/
theorem state_spec {b f : P} (hf : f ≠ b) {κ : ℝ} (hκ : 3 < κ) {N : Finset P} (hN : Good N)
    {V : Finset P} (hV : V = insert (place b f (ax κ)) (N.image (place b f))) :
    place b f (ax κ) ∉ N.image (place b f) ∧ IsBCC V (place b f (ax κ)) b ∧
      V.erase (place b f (ax κ)) = N.image (place b f) ∧
      center (V.erase (place b f (ax κ))) = place b f (ax (1 / 2)) ∧
      radius (V.erase (place b f (ax κ))) = dist f b * (1 / 2) ∧
      stretch V (place b f (ax κ)) = κ ∧ frontier V (place b f (ax κ)) b = f ∧
      (V.erase (place b f (ax κ))).image (unplace b (frontier V (place b f (ax κ)) b)) = N := by
  obtain ⟨θ, hθ⟩ := place_eq_dirSim hf
  have hD := dist_pos.2 hf
  have hS : IsSED (N.image (place b f)) (place b f (ax (1 / 2))) (dist f b * (1 / 2)) := by
    rw [show place b f = dirSim (dist f b) θ b from funext hθ]
    exact isSED_dirSim hD θ b hN.2
  have h0 : place b f (ax 0) = b := by rw [place_ax]; module
  have hb : b ∈ N.image (place b f) := by
    have := Finset.mem_image_of_mem (place b f) hN.1
    rwa [h0] at this
  have hbd : dist b (place b f (ax (1 / 2))) = dist f b * (1 / 2) := by
    calc dist b (place b f (ax (1 / 2))) = dist (place b f (ax 0)) (place b f (ax (1 / 2))) := by
          rw [h0]
      _ = dist f b * dist (ax 0) (ax (1 / 2)) := by rw [hθ, hθ, dist_dirSim hD]
      _ = dist f b * (1 / 2) := by rw [dist_ax]; norm_num
  obtain ⟨h1, h2, h3, h4⟩ := isBCC_insert (κ := κ) (p := place b f (ax κ)) hS (by positivity) hb hbd
    hκ (by rw [place_ax, place_ax]; module)
  subst hV
  have hfr : frontier (insert (place b f (ax κ)) (N.image (place b f))) (place b f (ax κ)) b = f := by
    rw [frontier, h3, (center_eq hS).1, place_ax]; module
  refine ⟨h1, h2, h3, by rw [h3, (center_eq hS).1], by rw [h3, (center_eq hS).2], h4, hfr, ?_⟩
  rw [hfr, h3, Finset.image_image, show unplace b f ∘ place b f = id from funext (unplace_place hf),
    Finset.image_id]

/-- One robot moves to a free point: the configuration waits until that robot is active, and then the
set of occupied points changes by this move only. -/
theorem wait_move {n : ℕ} {c : ℕ → Config n} {A : ℕ → Finset (Fin n)}
    (hfair : ∀ i t, ∃ s ≥ t, i ∈ A s) {t : ℕ} (hinj : Function.Injective (c t)) {s₀ g : P}
    (hs : s₀ ∈ occ (c t)) (hg : g ∉ occ (c t))
    (hstep : ∀ s, c s = c t → ∀ i, c (s + 1) i =
      if i ∈ A s then (if c t i = s₀ then g else c t i) else c t i) :
    ∃ s ≥ t, (∀ s', t ≤ s' → s' ≤ s → c s' = c t) ∧ Function.Injective (c (s + 1)) ∧
      occ (c (s + 1)) = insert g ((occ (c t)).erase s₀) := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.1 hs
  have hex : ∃ k, i₀ ∈ A (t + k) := by
    obtain ⟨s, hs, h⟩ := hfair i₀ t
    exact ⟨s - t, by rwa [Nat.add_sub_cancel' hs]⟩
  have hcon : ∀ j, j ≤ Nat.find hex → c (t + j) = c t := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hc := ih (by omega)
      funext i
      rw [← add_assoc, hstep _ hc i]
      split_ifs with h1 h2
      · have : i = i₀ := hinj (h2.trans hi₀.symm)
        exact absurd (this ▸ h1) (Nat.find_min hex (by omega))
      · rfl
      · rfl
  have hnew : ∀ i, c (t + Nat.find hex + 1) i = if i = i₀ then g else c t i := by
    intro i
    rw [hstep _ (hcon _ le_rfl) i]
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left (Nat.find_spec hex), ite_eq_left hi₀, ite_eq_left rfl]
    · have : c t i ≠ s₀ := fun e => hi (hinj (e.trans hi₀.symm))
      rw [ite_eq_right this, ite_eq_right hi, ite_self]
  have hgn : ∀ i, c t i ≠ g := fun i e => hg (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨t + Nat.find hex, Nat.le_add_right _ _, fun s' h1 h2 => ?_, fun i j hij => ?_, ?_⟩
  · have := hcon (s' - t) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  · rw [hnew, hnew] at hij
    split_ifs at hij with h1 h2 h2
    · exact h1.trans h2.symm
    · exact absurd hij.symm (hgn j)
    · exact absurd hij (hgn i)
    · exact hinj hij
  · ext z
    simp only [occ, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, hnew]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = i₀
      · left; rw [ite_eq_left hi]
      · right
        rw [ite_eq_right hi]
        exact ⟨fun e => hi (hinj (e.trans hi₀.symm)), i, rfl⟩
    · rintro (rfl | ⟨hz, i, rfl⟩)
      · exact ⟨i₀, ite_eq_left rfl⟩
      · exact ⟨i, ite_eq_right fun e : i = i₀ => hz (by rw [e]; exact hi₀)⟩

/-- One step of the induction in `run_from`: the named robot moves, and either the pattern is complete
or the run goes on from a state with a smaller `mu`. -/
theorem run_aux {n : ℕ} (h4 : 4 ≤ n) {Γ : Finset P} {x y : P} (hT : IsTarget Γ x y)
    (hΓ : Γ.card = n) {b f : P} (hf : f ≠ b) {κ : ℝ} (hκ : 3 < κ) {c : ℕ → Config n}
    {A : ℕ → Finset (Fin n)} (hfair : ∀ i t, ∃ s ≥ t, i ∈ A s)
    (hstep : ∀ t, IsBCC (occ (c t)) (place b f (ax κ)) b →
      stretch (occ (c t)) (place b f (ax κ)) = κ → ∀ i, c (t + 1) i =
        if i ∈ A t then bccRule Γ x y (occ (c t)) (c t i) else c t i)
    (t : ℕ) (N : Finset P) (hinj : Function.Injective (c t)) (hN : Good N)
    (hV : occ (c t) = insert (place b f (ax κ)) (N.image (place b f)))
    (ih : 0 < mu Γ x y N → ∀ (t' : ℕ) (N' : Finset P), mu Γ x y N' < mu Γ x y N →
      Function.Injective (c t') → Good N' →
      occ (c t') = insert (place b f (ax κ)) (N'.image (place b f)) →
      ∃ T > t', Function.Injective (c T) ∧ occ (c T) = Γ.image (place b f) ∧
        ∀ s, t' ≤ s → s < T → Function.Injective (c s) ∧ ∃ N', Good N' ∧
          occ (c s) = insert (place b f (ax κ)) (N'.image (place b f))) :
    ∃ T > t, Function.Injective (c T) ∧ occ (c T) = Γ.image (place b f) ∧
      ∀ s, t ≤ s → s < T → Function.Injective (c s) ∧ ∃ N', Good N' ∧
        occ (c s) = insert (place b f (ax κ)) (N'.image (place b f)) := by
  have hπ := place_injective hf
  obtain ⟨hpN, hB, her, -, -, hst, hfr, hNN⟩ := state_spec hf hκ hN hV
  have h3 : 3 ≤ (occ (c t)).card := by rw [occ_card hinj]; omega
  have hNc : N.card + 1 = n := by
    have := occ_card hinj
    rwa [hV, Finset.card_insert_of_notMem hpN, Finset.card_image_of_injective _ hπ] at this
  have hfar : ∀ z, dist z (ax (1 / 2)) ≤ 1 / 2 → z ≠ ax κ := by
    rintro z hz rfl
    rw [dist_ax, abs_of_pos (by linarith)] at hz
    linarith
  have hrule : ∀ s, c s = c t → ∀ i, c (s + 1) i =
      if i ∈ A s then (if c t i = (nextMove Γ x y (occ (c t)) (place b f (ax κ)) b).1 then
        (nextMove Γ x y (occ (c t)) (place b f (ax κ)) b).2 else c t i) else c t i := by
    intro s hs i
    rw [hstep s (hs ▸ hB) (hs ▸ hst) i, hs, bccRule_eq Γ x y h3 hB]
  by_cases hfin : N = Γ.erase x
  · -- the pivot robot completes the pattern
    have hm : nextMove Γ x y (occ (c t)) (place b f (ax κ)) b =
        (place b f (ax κ), place b f x) := by
      unfold nextMove
      rw [hNN, hfr, ite_eq_left hfin]
    rw [hm] at hrule
    have hxo : place b f x ∉ occ (c t) := by
      rw [hV, Finset.mem_insert, not_or]
      refine ⟨fun e => hfar x (hT.good.2.1 x hT.hx) (hπ e), fun h => ?_⟩
      obtain ⟨z, hz, e⟩ := Finset.mem_image.1 h
      rw [hfin, hπ e] at hz
      exact Finset.notMem_erase _ _ hz
    obtain ⟨s, hs, hcon, hi, ho⟩ := wait_move hfair hinj (hB.mem) hxo hrule
    refine ⟨s + 1, by omega, hi, ?_, fun s' h1 h2 => ?_⟩
    · rw [ho, her, ← Finset.image_insert, hfin, Finset.insert_erase hT.hx]
    · rw [hcon s' h1 (by omega)]
      exact ⟨hinj, N, hN, hV⟩
  · obtain ⟨m1, m2, m3, -, m5⟩ := move_spec hT hN (by omega) (by omega) hfin
    have hm : nextMove Γ x y (occ (c t)) (place b f (ax κ)) b =
        (place b f (move Γ x y N).1, place b f (move Γ x y N).2) := by
      unfold nextMove
      rw [hNN, hfr, ite_eq_right hfin]
    rw [hm] at hrule
    have hgo : place b f (move Γ x y N).2 ∉ occ (c t) := by
      rw [hV, Finset.mem_insert, not_or]
      refine ⟨fun e => hfar _ (m3.2.1 _ (Finset.mem_insert_self _ _)) (hπ e), fun h => ?_⟩
      obtain ⟨z, hz, e⟩ := Finset.mem_image.1 h
      exact m2 (hπ e ▸ hz)
    have hso : place b f (move Γ x y N).1 ∈ occ (c t) := by
      rw [hV]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m1)
    obtain ⟨s, hs, hcon, hi, ho⟩ := wait_move hfair hinj hso hgo hrule
    have hne : place b f (ax κ) ≠ place b f (move Γ x y N).1 := fun e =>
      hfar _ (hN.2.1 _ m1) (hπ e).symm
    have ho' : occ (c (s + 1)) = insert (place b f (ax κ))
        ((insert (move Γ x y N).2 (N.erase (move Γ x y N).1)).image (place b f)) := by
      rw [ho, hV, Finset.erase_insert_of_ne hne, Finset.image_insert, Finset.image_erase hπ,
        Finset.insert_comm]
    obtain ⟨T, hT1, hT2, hT3, hT4⟩ := ih (by omega) (s + 1) _ m5 hi m3 ho'
    refine ⟨T, by omega, hT2, hT3, fun s' h1 h2 => ?_⟩
    rcases Nat.lt_or_ge s' (s + 1) with h | h
    · rw [hcon s' h1 (by omega)]
      exact ⟨hinj, N, hN, hV⟩
    · exact hT4 s' h h2

/-- The run from any state with `N` on or in `C2`: it reaches the pattern, and until then only the
part `N` changes. -/
theorem run_from {n : ℕ} (h4 : 4 ≤ n) {Γ : Finset P} {x y : P} (hT : IsTarget Γ x y)
    (hΓ : Γ.card = n) {b f : P} (hf : f ≠ b) {κ : ℝ} (hκ : 3 < κ) {c : ℕ → Config n}
    {A : ℕ → Finset (Fin n)} (hfair : ∀ i t, ∃ s ≥ t, i ∈ A s)
    (hstep : ∀ t, IsBCC (occ (c t)) (place b f (ax κ)) b →
      stretch (occ (c t)) (place b f (ax κ)) = κ → ∀ i, c (t + 1) i =
        if i ∈ A t then bccRule Γ x y (occ (c t)) (c t i) else c t i) :
    ∀ (m t : ℕ) (N : Finset P), mu Γ x y N ≤ m → Function.Injective (c t) → Good N →
      occ (c t) = insert (place b f (ax κ)) (N.image (place b f)) →
      ∃ T > t, Function.Injective (c T) ∧ occ (c T) = Γ.image (place b f) ∧
        ∀ s, t ≤ s → s < T → Function.Injective (c s) ∧ ∃ N', Good N' ∧
          occ (c s) = insert (place b f (ax κ)) (N'.image (place b f)) := by
  intro m
  induction m with
  | zero =>
    intro t N hm hinj hN hV
    exact run_aux h4 hT hΓ hf hκ hfair hstep t N hinj hN hV (fun h => absurd hm (by omega))
  | succ m ih =>
    intro t N hm hinj hN hV
    exact run_aux h4 hT hΓ hf hκ hfair hstep t N hinj hN hV
      (fun h t' N' h' => ih t' N' (by omega))

/-- **Lemma 6 (ii)** (p. 137, proof p. 138), with the repair of G1.  Let `S` be a pattern of `n ≥ 4`
points.  There is one rule (`bccRule Γ x y`, the same in every frame by `bccRule_dirSim`) such that
every semi-synchronous run that starts in a bi-circular configuration of `n` robots at distinct
points, with every robot active infinitely often and rigid moves, forms `S` (up to a direct
similarity).  Until then the robots are at distinct points and the configuration stays bi-circular
with the same pivot, base point, circle `C2` and stretch.  The robots need to follow the rule only
while this is so. -/
theorem lemma6_ii {n : ℕ} (h4 : 4 ≤ n) {S : Finset P} (hS : S.card = n) :
    ∃ (Γ : Finset P) (x y : P), IsTarget Γ x y ∧ DirectSim S Γ ∧ Γ.card = n ∧
      ∀ (c : ℕ → Config n) (A : ℕ → Finset (Fin n)) (p b : P), Function.Injective (c 0) →
        IsBCC (occ (c 0)) p b → (∀ i t, ∃ s ≥ t, i ∈ A s) →
        (∀ t, IsBCC (occ (c t)) p b → stretch (occ (c t)) p = stretch (occ (c 0)) p →
          ∀ i, c (t + 1) i = if i ∈ A t then bccRule Γ x y (occ (c t)) (c t i) else c t i) →
        ∃ T > 0, DirectSim S (occ (c T)) ∧ Function.Injective (c T) ∧
          ∀ t < T, Function.Injective (c t) ∧ IsBCC (occ (c t)) p b ∧
            stretch (occ (c t)) p = stretch (occ (c 0)) p ∧
            center ((occ (c t)).erase p) = center ((occ (c 0)).erase p) ∧
            radius ((occ (c t)).erase p) = radius ((occ (c 0)).erase p) := by
  obtain ⟨b₀, hb₀, hbd₀⟩ := exists_base (W := S) (Finset.card_pos.1 (by omega))
  obtain ⟨x, y, hT, hsim, hcΓ⟩ := exists_target (by omega) hb₀ hbd₀
  refine ⟨_, x, y, hT, hsim, hcΓ.trans hS, fun c A p b hinj hB hfair hstep => ?_⟩
  set Γ := S.image (unplace b₀ ((2 : ℝ) • center S - b₀))
  have h3 : 3 ≤ (occ (c 0)).card := by rw [occ_card hinj]; omega
  obtain ⟨hf, hd, h0, h1, hc, hp⟩ := hB.frontier_spec h3
  have hdat := hB.data h3
  have hκ := hdat.2.2.2.1
  set f := frontier (occ (c 0)) p b with hfdef
  set κ := stretch (occ (c 0)) p with hκdef
  -- the start in the common coordinates
  have hN : Good (((occ (c 0)).erase p).image (unplace b f)) := by
    obtain ⟨r, hr, θ, a, hu⟩ := unplace_eq_dirSim hf
    have u0 : unplace b f b = ax 0 := by
      apply place_injective hf
      rw [place_unplace hf, h0]
    have uc : unplace b f (center ((occ (c 0)).erase p)) = ax (1 / 2) := by
      apply place_injective hf
      rw [place_unplace hf, hc]
    refine ⟨u0 ▸ Finset.mem_image_of_mem _ hdat.1, ?_⟩
    have := isSED_dirSim hr θ a (isSED_center ⟨b, hdat.1⟩)
    have hrr : r * radius ((occ (c 0)).erase p) = 1 / 2 := by
      rw [← hdat.2.2.1, ← dist_dirSim hr θ a, ← hu, ← hu, u0, uc, dist_ax]; norm_num
    rwa [← show unplace b f = dirSim r θ a from funext hu, uc, hrr] at this
  have hV : occ (c 0) = insert (place b f (ax κ))
      ((((occ (c 0)).erase p).image (unplace b f)).image (place b f)) := by
    rw [hp, Finset.image_image, show place b f ∘ unplace b f = id from funext (place_unplace hf),
      Finset.image_id, Finset.insert_erase hB.mem]
  rw [← hp] at hstep
  obtain ⟨T, hT0, hTi, hTo, hTs⟩ := run_from h4 hT (hcΓ.trans hS) hf hκ hfair hstep _ 0 _ le_rfl
    hinj hN hV
  obtain ⟨-, -, -, z4, z5, -, -, -⟩ := state_spec hf hκ hN hV
  refine ⟨T, hT0, ?_, hTi, fun t ht => ?_⟩
  · obtain ⟨θ, hθ⟩ := place_eq_dirSim hf
    exact directSim_trans hsim ⟨_, dist_pos.2 hf, θ, b, by
      rw [hTo, show place b f = dirSim (dist f b) θ b from funext hθ]⟩
  · obtain ⟨hi, N', hN', hV'⟩ := hTs t (Nat.zero_le _) ht
    obtain ⟨-, w2, -, w4, w5, w6, -, -⟩ := state_spec hf hκ hN' hV'
    rw [hp] at w2 w4 w5 w6 z4 z5
    exact ⟨hi, w2, w6, w4.trans z4.symm, w5.trans z5.symm⟩

end

end MobilityMatters.Survey.PatternSequences.Das2015.BiCircular
